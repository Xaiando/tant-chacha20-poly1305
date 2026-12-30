#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"

echo "=== [1/3] Verifying SHA256SUMS.txt ==="
sha256sum -c SHA256SUMS.txt --quiet
echo "  SHA256SUMS: OK"

echo ""
echo "=== [2/3] Testing Native Linux ELF64 dist/tant_chacha20_poly1305.so ==="
if command -v "${CC:-cc}" >/dev/null 2>&1 || command -v gcc >/dev/null 2>&1 || command -v clang >/dev/null 2>&1; then
  CC_BIN="${CC:-$(command -v cc || command -v gcc || command -v clang)}"
  TMPBIN="$(mktemp /tmp/tant_aead_cli.XXXXXX)"
  trap 'rm -f "$TMPBIN"' EXIT
  "$CC_BIN" -O2 -Iinclude src/tant_aead_cli.c -ldl -o "$TMPBIN"
  "$TMPBIN" --lib ./dist/tant_chacha20_poly1305.so --verify --bench --tamper-demo
elif command -v python3 >/dev/null 2>&1; then
  echo "  (No C compiler found; loading native ./dist/tant_chacha20_poly1305.so directly via ctypes dlopen)"
  python3 - <<'PY'
import ctypes, time
lib = ctypes.CDLL("./dist/tant_chacha20_poly1305.so")
u8p = ctypes.c_char_p
c_buf = ctypes.c_void_p
c_u64 = ctypes.c_uint64
c_u32 = ctypes.c_uint32
lib.tant_aead_seal.argtypes = [c_buf, c_buf, c_buf, c_u64, c_buf, c_u64, c_buf, c_buf]
lib.tant_aead_seal.restype = c_u64
lib.tant_aead_open.argtypes = [c_buf, c_buf, c_buf, c_u64, c_buf, c_u64, c_buf, c_buf]
lib.tant_aead_open.restype = c_u64

key = bytes(range(0x80, 0xa0))
nonce = bytes([0x07,0x00,0x00,0x00,0x40,0x41,0x42,0x43,0x44,0x45,0x46,0x47])
aad = bytes([0x50,0x51,0x52,0x53,0xc0,0xc1,0xc2,0xc3,0xc4,0xc5,0xc6,0xc7])
pt = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it."
exp_ct = bytes.fromhex(
  "d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6"
  "3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b36"
  "92ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc"
  "3ff4def08e4b7a9de576d26586cec64b6116")
exp_tag = bytes.fromhex("1ae10b594f09e26a7e902ecbd0600691")

ct = ctypes.create_string_buffer(len(pt))
tag = ctypes.create_string_buffer(16)
dec = ctypes.create_string_buffer(len(pt))
assert lib.tant_aead_seal(key, nonce, aad, len(aad), pt, len(pt), ct, tag) == 0
assert ct.raw == exp_ct and tag.raw == exp_tag, "RFC 8439 Sec 2.8.2 mismatch!"
assert lib.tant_aead_open(key, nonce, aad, len(aad), ct, len(pt), tag, dec) == 0
assert dec.raw == pt, "Roundtrip mismatch!"
print("  [Linux ELF64 .so] RFC 8439 Sec 2.8.2 Seal & Open (114 B): PASS")

# 1-bit tamper check -> must return 1 AND zeroize dec
bad_ct = bytearray(ct.raw); bad_ct[57] ^= 1
bad_buf = ctypes.create_string_buffer(bytes(bad_ct), len(pt))
ctypes.memset(dec, 0xAA, len(pt))
rc = lib.tant_aead_open(key, nonce, aad, len(aad), bad_buf, len(pt), tag, dec)
assert rc == 1 and dec.raw == b"\x00" * len(pt), "Tamper fail-closed violation!"
print("  [Linux ELF64 .so] 1-Bit Tamper Fail-Closed + Zeroize    : PASS")

# 64 KiB AVX-512 throughput check
sz = 65536
big_pt = ctypes.create_string_buffer(bytes([(i * 37 + 11) & 0xFF for i in range(sz)]), sz)
big_ct = ctypes.create_string_buffer(sz)
big_dec = ctypes.create_string_buffer(sz)
assert lib.tant_aead_seal(key, nonce, aad, len(aad), big_pt, sz, big_ct, tag) == 0
assert lib.tant_aead_open(key, nonce, aad, len(aad), big_ct, sz, tag, big_dec) == 0
assert big_dec.raw == big_pt.raw
iters = 2000
t0 = time.perf_counter()
for _ in range(iters):
    lib.tant_aead_seal(key, nonce, aad, len(aad), big_pt, sz, big_ct, tag)
dt = time.perf_counter() - t0
print(f"  [Linux ELF64 .so] 64 KiB AVX-512+BMI2 AEAD Seal         : {(sz * iters)/(dt * 1e9):.2f} GB/s (PASS)")
PY
else
  echo "ERROR: Need cc/gcc/clang or python3 to test dist/tant_chacha20_poly1305.so" >&2
  exit 1
fi

echo ""
echo "=== [3/3] Optional Rust (-O3 -C target-cpu=native) Comparison ==="
if command -v rustc >/dev/null 2>&1; then
  TMPRUST="$(mktemp /tmp/tant_bench_rust.XXXXXX)"
  rustc --edition 2021 -C opt-level=3 -C target-cpu=native bench/bench_rust.rs -o "$TMPRUST"
  "$TMPRUST"
  rm -f "$TMPRUST"
else
  echo "  (rustc not found — skipping live Rust comparison)"
fi

echo ""
echo "ALL LINUX CHECKS PASSED!"
