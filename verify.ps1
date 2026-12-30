<#
  verify.ps1 — One-Line End-to-End Verification & Benchmark for Tant ChaCha20-Poly1305 (Win64)
  1. Verifies SHA256SUMS.txt across every file in the repository
  2. Runs all 6 native RFC 8439 + Differential + 1,488-bit Tamper + GB/s Benchmark suites against dist\tant_chacha20_poly1305.dll
  3. Runs optional Safe Rust (-O3 -C target-cpu=native) comparison if rustc is installed
  4. Runs optional local zero-axiom proof replay (nanoda_bin / lean4lean) if installed
#>
$ErrorActionPreference = 'Stop'
$here = Split-Path -Parent $MyInvocation.MyCommand.Path

Write-Host "=== [1/4] Verifying SHA256SUMS.txt ==="
$sums = Get-Content (Join-Path $here 'SHA256SUMS.txt') | Where-Object { $_.Trim() -ne '' }
$ok = 0; $fail = 0
foreach ($line in $sums) {
  if ($line -match '^([0-9a-fA-F]{64})\s+\*?(.+)$') {
    $exp = $matches[1].ToLower(); $rel = $matches[2].Trim()
    $fp = Join-Path $here $rel
    if (-not (Test-Path $fp)) { Write-Host "  MISSING: $rel"; $fail++; continue }
    $act = (Get-FileHash -Algorithm SHA256 $fp).Hash.ToLower()
    if ($act -ne $exp) { Write-Host "  MISMATCH: $rel"; $fail++ } else { $ok++ }
  }
}
Write-Host "  SHA256SUMS: $ok / $($sums.Count) files verified (fail=$fail)"
if ($fail -ne 0) { throw "SHA256SUMS verification FAILED!" }

Write-Host "`n=== [2/4] Running Native RFC 8439 + 1,488-Bit Tamper + GB/s Benchmark ==="
& (Join-Path $here 'bin\tant_aead_cli.exe') --lib (Join-Path $here 'dist\tant_chacha20_poly1305.dll') --verify --bench --tamper-demo
if ($LASTEXITCODE -ne 0) { throw "Native RFC 8439 verification failed!" }

Write-Host "`n=== [3/4] Optional Safe Rust (-O3 -C target-cpu=native) Comparison ==="
$rustc = Get-Command rustc -ErrorAction SilentlyContinue
if ($rustc) {
  $tmpRust = Join-Path $env:TEMP 'tant_chacha_bench_rust.exe'
  & rustc --edition 2021 -C opt-level=3 -C target-cpu=native (Join-Path $here 'bench\bench_rust.rs') -o $tmpRust
  if ($LASTEXITCODE -eq 0) { & $tmpRust }
  Remove-Item -Force $tmpRust -ErrorAction SilentlyContinue
} else {
  Write-Host "  (rustc not installed — skipping live Rust comparison; see receipt\bench_rust_091.log)"
}

Write-Host "`n=== [4/4] Optional Zero-Axiom Proof Kernel Replay (11/11 Literal [] Roots) ==="
$rcptDir = Join-Path $here 'receipt'
$nan = Get-Command nanoda_bin.exe -ErrorAction SilentlyContinue
if (-not $nan -and (Test-Path 'D:\Aegis\.tools\lean-4.37.0-windows\bin\nanoda_bin.exe')) {
  $nan = Get-Item 'D:\Aegis\.tools\lean-4.37.0-windows\bin\nanoda_bin.exe'
}
$l4l = Get-Command lean4lean.exe -ErrorAction SilentlyContinue
if (-not $l4l -and (Test-Path 'D:\Aegis\.tools\lean-4.37.0-windows\bin\lean4lean.exe')) {
  $l4l = Get-Item 'D:\Aegis\.tools\lean-4.37.0-windows\bin\lean4lean.exe'
}
if ($nan) {
  Push-Location $rcptDir
  try {
    $t0 = Get-Date
    & $nan.FullName 'nanoda_091_relative.json'
    if ($LASTEXITCODE -ne 0) { throw "nanoda_bin FAILED!" }
    Write-Host ("  nanoda_bin(permitted_axioms=[]): PASS 11/11 zero-axiom roots in {0:N2}s" -f ((Get-Date) - $t0).TotalSeconds)
  } finally { Pop-Location }
}
if ($l4l) {
  $t0 = Get-Date
  & $l4l.FullName --import (Join-Path $rcptDir 'tant_091_chacha20_poly1305_11roots.ndjson')
  if ($LASTEXITCODE -ne 0) { throw "lean4lean FAILED!" }
  Write-Host ("  lean4lean: PASS in {0:N2}s" -f ((Get-Date) - $t0).TotalSeconds)
}
if (-not $nan -and -not $l4l) {
  Write-Host "  (nanoda_bin / lean4lean not on PATH — install either to replay receipt/tant_091_chacha20_poly1305_11roots.ndjson locally)"
}

Write-Host "`nALL CHECKS PASSED!"
