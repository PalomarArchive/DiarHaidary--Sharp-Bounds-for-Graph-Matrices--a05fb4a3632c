param([switch]$RecheckSources)

$ErrorActionPreference = 'Stop'
$taskRoot = (Resolve-Path -LiteralPath $PSScriptRoot).Path
$taskLogs = Join-Path $taskRoot 'verification'
$taskFullManifest = Join-Path $taskLogs 'full_classification.json'
New-Item -ItemType Directory -Path $taskLogs -Force | Out-Null
Push-Location -LiteralPath $taskRoot
try {
    [ordered]@{
        checked_at = (Get-Date).ToUniversalTime().ToString('o')
        status = 'checking'
        target = 'GraphMatrices.Classification.full_dense_sign_classification'
    } | ConvertTo-Json | Set-Content -LiteralPath $taskFullManifest -Encoding utf8

    & (Join-Path $taskRoot 'verify.ps1') -RecheckSources:$RecheckSources
    if ($LASTEXITCODE -ne 0) { throw 'Project verification failed.' }
    & lake build GraphMatrices.ClassificationTarget 2>&1 |
        Tee-Object -FilePath (Join-Path $taskLogs 'classification_target.log')
    if ($LASTEXITCODE -ne 0) { throw 'Main statement failed to elaborate.' }
    & lake env lean FullClassificationAudit.lean 2>&1 |
        Tee-Object -FilePath (Join-Path $taskLogs 'full_classification.log')
    if ($LASTEXITCODE -ne 0) { throw 'Unconditional main-theorem verification did not pass.' }
    $taskAuditOutput = [IO.File]::ReadAllText((Join-Path $taskLogs 'full_classification.log'))
    if ($taskAuditOutput -notmatch 'FULL_CLASSIFICATION_VERIFIED:') {
        throw 'The endpoint checker did not confirm the full theorem.'
    }
    $taskSourceManifest = Get-Content -LiteralPath (Join-Path $taskLogs 'manifest.json') -Raw |
        ConvertFrom-Json
    [ordered]@{
        checked_at = (Get-Date).ToUniversalTime().ToString('o')
        status = 'complete'
        target = 'GraphMatrices.Classification.full_dense_sign_classification'
        statement = 'GraphMatrices.Classification.FullClassificationStatement'
        lean_version = $taskSourceManifest.lean_version
        standard_axioms_only = $true
        no_extra_estimate_hypotheses = $true
        project_files = $taskSourceManifest.files
        endpoint_audit_sha256 = (Get-FileHash -LiteralPath 'FullClassificationAudit.lean' -Algorithm SHA256).Hash.ToLower()
        verification_script_sha256 = (Get-FileHash -LiteralPath 'verify_full.ps1' -Algorithm SHA256).Hash.ToLower()
    } | ConvertTo-Json -Depth 10 | Set-Content -LiteralPath $taskFullManifest -Encoding utf8
    Write-Output 'FULL CLASSIFICATION VERIFIED.'
} catch {
    [ordered]@{
        checked_at = (Get-Date).ToUniversalTime().ToString('o')
        status = 'incomplete'
        target = 'GraphMatrices.Classification.full_dense_sign_classification'
        error = $_.Exception.Message
    } | ConvertTo-Json | Set-Content -LiteralPath $taskFullManifest -Encoding utf8
    throw
} finally {
    Pop-Location
}
