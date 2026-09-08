param([switch]$RecheckSources)

$ErrorActionPreference = 'Stop'
$taskRoot = (Resolve-Path -LiteralPath $PSScriptRoot).Path
$taskLogs = Join-Path $taskRoot 'verification'
New-Item -ItemType Directory -Path $taskLogs -Force | Out-Null

Push-Location -LiteralPath $taskRoot
try {
    # Preserve the previous certificate, but never leave it labeled as the
    # current result while a later verification attempt is incomplete.
    $taskManifestPath = Join-Path $taskLogs 'manifest.json'
    if (Test-Path -LiteralPath $taskManifestPath) {
        Copy-Item -LiteralPath $taskManifestPath -Destination (Join-Path $taskLogs 'manifest_previous.json') -Force
    }
    [ordered]@{ checked_at=(Get-Date).ToUniversalTime().ToString('o'); build='checking' } |
        ConvertTo-Json | Set-Content -LiteralPath $taskManifestPath -Encoding utf8
    $taskSources = @(Get-ChildItem -LiteralPath (Join-Path $taskRoot 'GraphMatrices') -Filter '*.lean' -File -Recurse)
    $taskSources += Get-Item -LiteralPath (Join-Path $taskRoot 'GraphMatrices.lean')
    $taskForbidden = '\b(sorry|admit|native_decide|sorryAx|unsafe)\b|(?m)^\s*(axiom|constant)\s|debug\.skipKernelTC|Lean\.ofReduceBool'
    foreach ($taskFile in $taskSources) {
        $taskText = [IO.File]::ReadAllText($taskFile.FullName)
        if ([regex]::IsMatch($taskText, $taskForbidden)) {
            throw "Disallowed proof shortcut found in $($taskFile.FullName)."
        }
    }

    & lake build 2>&1 | Tee-Object -FilePath (Join-Path $taskLogs 'build.log')
    if ($LASTEXITCODE -ne 0) { throw 'Lean build failed.' }

    if ($RecheckSources) {
        $taskRecheckLog = Join-Path $taskLogs 'source_recheck.log'
        Set-Content -LiteralPath $taskRecheckLog -Value '' -Encoding utf8
        foreach ($taskFile in $taskSources) {
            Add-Content -LiteralPath $taskRecheckLog -Value $taskFile.FullName
            & lake env lean $taskFile.FullName 2>&1 |
                Tee-Object -FilePath $taskRecheckLog -Append
            if ($LASTEXITCODE -ne 0) { throw "Source recheck failed: $($taskFile.Name)" }
        }
    }

    & lake env lean Audit.lean 2>&1 | Tee-Object -FilePath (Join-Path $taskLogs 'axioms.log')
    if ($LASTEXITCODE -ne 0) { throw 'Transitive axiom audit failed.' }
    $taskAuditText = [IO.File]::ReadAllText((Join-Path $taskLogs 'axioms.log'))
    if ($taskAuditText -notmatch 'AXIOM_AUDIT_OK: (\d+) project theorems') {
        throw 'Axiom audit did not report successful completion.'
    }
    $taskAuditCount = [int]$Matches[1]

    $taskFiles = @($taskSources)
    foreach ($taskName in @('Audit.lean', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain', 'verify.ps1')) {
        $taskFiles += Get-Item -LiteralPath (Join-Path $taskRoot $taskName)
    }
    $taskEntries = foreach ($taskFile in $taskFiles | Sort-Object FullName) {
        [ordered]@{
            path = [IO.Path]::GetRelativePath($taskRoot, $taskFile.FullName).Replace('\', '/')
            sha256 = (Get-FileHash -LiteralPath $taskFile.FullName -Algorithm SHA256).Hash.ToLower()
            bytes = $taskFile.Length
        }
    }
    $taskManifest = [ordered]@{
        checked_at = (Get-Date).ToUniversalTime().ToString('o')
        lean_version = (& lake env lean --version | Out-String).Trim()
        mathlib_revision = (& git -C '.lake/packages/mathlib' rev-parse HEAD | Out-String).Trim()
        build = 'passed'
        source_shortcut_scan = 'passed'
        transitive_axiom_audit = 'passed'
        allowed_axioms = @('propext', 'Classical.choice', 'Quot.sound')
        theorem_declarations_including_generated_auxiliaries = $taskAuditCount
        full_source_recheck = [bool]$RecheckSources
        scope = 'All exported GraphMatrices statements. The exact unconditional classification endpoint is checked separately by verify_full.ps1.'
        files = @($taskEntries)
    }
    $taskManifest | ConvertTo-Json -Depth 10 |
        Set-Content -LiteralPath (Join-Path $taskLogs 'manifest.json') -Encoding utf8
    Write-Output "VERIFICATION PASSED. See verification/manifest.json and verification/axioms.log."
} catch {
    [ordered]@{
        checked_at=(Get-Date).ToUniversalTime().ToString('o')
        build='failed'
        error=$_.Exception.Message
    } | ConvertTo-Json | Set-Content -LiteralPath (Join-Path $taskLogs 'manifest.json') -Encoding utf8
    throw
} finally {
    Pop-Location
}
