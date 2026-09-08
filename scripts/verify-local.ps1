[CmdletBinding()]
param([switch]$Comparator, [string]$WslDistribution = 'Ubuntu')
$ErrorActionPreference = 'Stop'
$packageRoot = Split-Path -Parent $PSScriptRoot
Push-Location -LiteralPath $packageRoot
try {
    python scripts/validate_comparator.py --output verification/config-check.json
    if ($LASTEXITCODE -ne 0) { throw 'Comparator configuration check failed.' }
    lake build Challenge Solution
    if ($LASTEXITCODE -ne 0) { throw 'Challenge/Solution Lean build failed.' }
    lake env lean FullClassificationAudit.lean
    if ($LASTEXITCODE -ne 0) { throw 'Full classification audit failed.' }
    if ($Comparator) {
        $linuxScript = (& wsl.exe -d $WslDistribution -- wslpath -a ($packageRoot + '\scripts\verify-comparator.sh')).Trim()
        if ($LASTEXITCODE -ne 0) { throw 'Could not resolve the package path in WSL.' }
        & wsl.exe -d $WslDistribution -- bash $linuxScript
        if ($LASTEXITCODE -ne 0) { throw 'Strict Comparator did not pass. See verification/comparator-run.json.' }
    } else {
        Write-Output 'Native Lean build and axiom audit passed. Comparator/NanoDa were not run.'
    }
} finally {
    Pop-Location
}
