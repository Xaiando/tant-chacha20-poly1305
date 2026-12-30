#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

echo "=== [1/3] SHA-256 Integrity Check (SHA256SUMS.txt) ==="
sha256sum -c SHA256SUMS.txt

echo ""
echo "=== [2/3] Live Native Linux ELF64 .so Verification ==="
if command -v cc >/dev/null 2>&1; then
  cc -O2 -Wall -Wextra -Wpedantic -Wshadow -Wconversion -Werror -Iinclude src/tant_aead_cli.c -ldl -o /tmp/tant_aead_cli
  /tmp/tant_aead_cli --lib ./dist/tant_chacha20_poly1305.so --verify --bench --tamper-demo
  rm -f /tmp/tant_aead_cli
elif command -v python3 >/dev/null 2>&1; then
  echo "(No C compiler found; running live ctypes.CDLL audit on dist/tant_chacha20_poly1305.so)"
  python3 - <<'PY'
import ctypes
lib = ctypes.CDLL("./dist/tant_chacha20_poly1305.so")
for fn in ("tant_cpu_features", "tant_chacha20_block", "tant_chacha20_xor", "tant_poly1305_mac", "tant_aead_seal", "tant_aead_open"):
    getattr(lib, fn).restype = ctypes.c_uint64

feats = lib.tant_cpu_features()
print(f"  tant_cpu_features() = {feats} (BMI2={bool(feats&1)}, AVX512F={bool(feats&2)}, AVX512IFMA={bool(feats&4)})")
assert (feats & ~7) == 0

key = bytes(range(0x80, 0xa0))
nonce = bytes([0x07,0x00,0x00,0x00,0x40,0x41,0x42,0x43,0x44,0x45,0x46,0x47])
aad = bytes([0x50,0x51,0x52,0x53,0xc0,0xc1,0xc2,0xc3,0xc4,0xc5,0xc6,0xc7])
pt = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it."
exp_tag = bytes([0x1a,0xe1,0x0b,0x59,0x4f,0x09,0xe2,0x6a,0x7e,0x90,0x2e,0xcb,0xd0,0x60,0x06,0x91])

ct = (ctypes.c_uint8 * len(pt))()
tag = (ctypes.c_uint8 * 16)()
dec = (ctypes.c_uint8 * len(pt))()
assert lib.tant_aead_seal(key, nonce, aad, len(aad), pt, len(pt), ct, tag) == 0
assert bytes(tag) == exp_tag
assert lib.tant_aead_open(key, nonce, aad, len(aad), ct, len(pt), tag, dec) == 0
assert bytes(dec) == pt

# 2500 B AVX-512 + IFMA roundtrip + fail-closed tamper zeroize
pt2 = bytes([(i*53+9)&0xff for i in range(2500)])
ct2 = (ctypes.c_uint8 * 2500)()
dec2 = (ctypes.c_uint8 * 2500)(*([0xCC]*2500))
tag2 = (ctypes.c_uint8 * 16)()
assert lib.tant_aead_seal(key, nonce, aad, len(aad), pt2, 2500, ct2, tag2) == 0
assert lib.tant_aead_open(key, nonce, aad, len(aad), ct2, 2500, tag2, dec2) == 0
assert bytes(dec2) == pt2
bad_tag = bytearray(tag2); bad_tag[0] ^= 1
dec2 = (ctypes.c_uint8 * 2500)(*([0xCC]*2500))
assert lib.tant_aead_open(key, nonce, aad, len(aad), ct2, 2500, bytes(bad_tag), dec2) == 1
assert bytes(dec2) == b"\x00" * 2500

# Counter overflow (rc=2), NULL (rc=3), overlap contracts including R1/R2/R3 (rc=4)
buf = (ctypes.c_uint8 * 2048)()
src = (ctypes.c_uint8 * 2048)()
assert lib.tant_chacha20_xor(key, ctypes.c_uint32(0xFFFFFFF0), nonce, buf, buf, ctypes.c_uint64(2113)) == 2
assert lib.tant_aead_seal(None, nonce, None, 0, None, 0, None, tag2) == 3
assert lib.tant_aead_seal(key, nonce, None, 0, None, 0, None, tag2) == 0
addr = ctypes.addressof(buf)
assert lib.tant_chacha20_xor(key, ctypes.c_uint32(1), nonce, ctypes.c_void_p(addr), ctypes.c_void_p(addr + 1), ctypes.c_uint64(1024)) == 4
assert lib.tant_chacha20_xor(ctypes.c_void_p(addr), ctypes.c_uint32(1), nonce, src, ctypes.c_void_p(addr), ctypes.c_uint64(1088)) == 4
assert lib.tant_chacha20_xor(key, ctypes.c_uint32(1), ctypes.c_void_p(addr), src, ctypes.c_void_p(addr), ctypes.c_uint64(1088)) == 4
assert lib.tant_aead_seal(ctypes.c_void_p(addr), nonce, aad, 12, src, 114, ctypes.c_void_p(addr + 512), ctypes.c_void_p(addr)) == 4
assert lib.tant_aead_seal(key, nonce, aad, 12, ctypes.c_void_p(addr), 114, ctypes.c_void_p(addr + 512), ctypes.c_void_p(addr)) == 4
assert lib.tant_aead_open(key, nonce, aad, len(aad), ct, len(pt), ctypes.c_void_p(addr), ctypes.c_void_p(addr + 1)) == 4
print("  RFC 8439 + 2500 B AVX-512/IFMA Tamper + Counter/NULL/Overlap (R1-R3) Contracts: PASS")
PY
else
  echo "ERROR: Neither cc nor python3 found" >&2
  exit 1
fi

echo ""
echo "=== [3/3] Independent Zero-Axiom Proof Receipt Replay (if nanoda_bin / con-ron / lean4lean installed) ==="
NANODA="${NANODA_BIN:-$(command -v nanoda_bin || true)}"
CONRON="${CON_RON_BIN:-$(command -v con-ron || true)}"
LEAN4LEAN="${LEAN4LEAN_BIN:-$(command -v lean4lean || true)}"
if [ -n "$NANODA" ] && [ -x "$NANODA" ]; then
  echo "Replaying 22/22 zero-axiom crypto roots with nanoda_bin (permitted_axioms=[], string_extension=false)..."
  "$NANODA" receipt/nanoda_093_relative.json
  echo "nanoda_bin: PASS (0 axioms, permitted_axioms=[], string_extension=false)"
elif [ -n "$CONRON" ] && [ -x "$CONRON" ]; then
  echo "Replaying 22/22 zero-axiom crypto roots with con-ron --verified..."
  "$CONRON" --verified receipt/tant_093_chacha20_poly1305_22roots.ndjson
elif [ -n "$LEAN4LEAN" ] && [ -x "$LEAN4LEAN" ]; then
  echo "Replaying 22/22 zero-axiom crypto roots with lean4lean..."
  "$LEAN4LEAN" --import receipt/tant_093_chacha20_poly1305_22roots.ndjson
else
  echo "nanoda_bin / con-ron / lean4lean not found on PATH (or via NANODA_BIN / CON_RON_BIN / LEAN4LEAN_BIN)."
  echo "To replay locally: nanoda_bin receipt/nanoda_093_relative.json"
  echo "               or: con-ron --verified receipt/tant_093_chacha20_poly1305_22roots.ndjson"
  echo "Committed 6-checker transcript: receipt/checkers_093_crypto22.log"
fi
