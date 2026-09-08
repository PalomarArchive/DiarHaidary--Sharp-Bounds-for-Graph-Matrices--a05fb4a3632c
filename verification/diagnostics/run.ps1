param()

$ErrorActionPreference = 'Stop'
$diagnosticRoot = $PSScriptRoot
$projectRoot = [System.IO.Path]::GetFullPath((Join-Path $diagnosticRoot '..\..'))
$statusFile = Join-Path $diagnosticRoot 'run-status.txt'
$diagnosticFiles = @('signature_body_review', 'proof_constant_equalities')

Push-Location -LiteralPath $projectRoot
try {
    "Local diagnostics only; not Comparator or an independent checker." | Set-Content -LiteralPath $statusFile -Encoding utf8
    foreach ($diagnosticName in $diagnosticFiles) {
        $sourcePath = "verification/diagnostics/$diagnosticName.lean"
        $logPath = Join-Path $diagnosticRoot "$diagnosticName.log"
        & lake env lean $sourcePath 2>&1 | Tee-Object -FilePath $logPath
        $leanExit = $LASTEXITCODE
        "$diagnosticName exit=$leanExit" | Add-Content -LiteralPath $statusFile -Encoding utf8
        if ($leanExit -ne 0) {
            throw "Lean diagnostic $diagnosticName failed with exit code $leanExit."
        }
    }
} finally {
    Pop-Location
}
