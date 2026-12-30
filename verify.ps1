$ErrorActionPreference = 'Stop'
$here = Split-Path -Parent $MyInvocation.MyCommand.Path
Set-Location $here

Write-Host "=== [1/3] SHA-256 Integrity Check (SHA256SUMS.txt) ==="
$lines = Get-Content 'SHA256SUMS.txt' | Where-Object { $_.Trim() -ne '' }
$ok = 0; $fail = 0
foreach ($line in $lines) {
  if ($line -match '^([0-9a-fA-F]{64})\s+\*?(.+)$') {
    $exp = $matches[1].ToLower()
    $rel = $matches[2].Trim()
    if (!(Test-Path $rel)) { Write-Host "MISSING: $rel"; $fail++; continue }
    $act = (Get-FileHash -Algorithm SHA256 $rel).Hash.ToLower()
    if ($act -eq $exp) { $ok++ } else { Write-Host "MISMATCH: $rel (exp=$exp act=$act)"; $fail++ }
  }
}
Write-Host "SHA256SUMS.txt: $ok/$($ok+$fail) OK (fail=$fail)"
if ($fail -ne 0) { exit 1 }

Write-Host "`n=== [2/3] Live Native Win64 DLL Verification (9 Suites: RFC 8439, Tamper, CPUID, Ovf/NULL/Overlap, RtlVirtualUnwind, ZMM==0) ==="
& '.\bin\tant_aead_cli.exe' --lib 'dist\tant_chacha20_poly1305.dll' --verify --bench --tamper-demo
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Host "`n=== [3/3] Independent Zero-Axiom Proof Receipt Replay (if nanoda_bin / lean4lean installed) ==="
$nanoda = if ($env:NANODA_BIN) { $env:NANODA_BIN } else {
  $cmd = Get-Command nanoda_bin -ErrorAction SilentlyContinue
  if ($cmd) { $cmd.Source } else { $null }
}
$lean4lean = if ($env:LEAN4LEAN_BIN) { $env:LEAN4LEAN_BIN } else {
  $cmd = Get-Command lean4lean -ErrorAction SilentlyContinue
  if ($cmd) { $cmd.Source } else { $null }
}

if ($nanoda -and (Test-Path $nanoda)) {
  Write-Host "Replaying 14/14 zero-axiom crypto roots with nanoda_bin (permitted_axioms=[])..."
  & $nanoda 'receipt\nanoda_092_relative.json'
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
  Write-Host "nanoda_bin: PASS (0 axioms, permitted_axioms=[])"
} elseif ($lean4lean -and (Test-Path $lean4lean)) {
  Write-Host "Replaying 14/14 zero-axiom crypto roots with lean4lean..."
  & $lean4lean --import 'receipt\tant_092_chacha20_poly1305_14roots.ndjson'
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
} else {
  Write-Host "nanoda_bin / lean4lean not found on PATH (or via NANODA_BIN / LEAN4LEAN_BIN)."
  Write-Host "To replay locally: nanoda_bin receipt/nanoda_092_relative.json"
  Write-Host "Committed 6-checker transcript: receipt/checkers_092_crypto14.log"
}
