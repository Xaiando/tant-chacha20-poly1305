// bench_rust.rs — Strong Safe Rust RFC 8439 ChaCha20-Poly1305 Baseline
// Compile: rustc --edition 2021 -C opt-level=3 -C target-cpu=native bench_rust.rs -o bench_rust.exe
// Uses wrapping u32 ARX ChaCha20 + u128 Radix-2^64 Poly1305 with std::hint::black_box barriers.
use std::hint::black_box;
use std::time::Instant;

#[inline(always)]
fn qr(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
    s[a] = s[a].wrapping_add(s[b]); s[d] ^= s[a]; s[d] = s[d].rotate_left(16);
    s[c] = s[c].wrapping_add(s[d]); s[b] ^= s[c]; s[b] = s[b].rotate_left(12);
    s[a] = s[a].wrapping_add(s[b]); s[d] ^= s[a]; s[d] = s[d].rotate_left(8);
    s[c] = s[c].wrapping_add(s[d]); s[b] ^= s[c]; s[b] = s[b].rotate_left(7);
}

fn chacha20_block(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> [u8; 64] {
    let mut s = [0u32; 16];
    s[0] = 0x61707865; s[1] = 0x3320646e; s[2] = 0x79622d32; s[3] = 0x6b206574;
    for i in 0..8 {
        s[4 + i] = u32::from_le_bytes(key[i*4..i*4+4].try_into().unwrap());
    }
    s[12] = counter;
    for i in 0..3 {
        s[13 + i] = u32::from_le_bytes(nonce[i*4..i*4+4].try_into().unwrap());
    }
    let mut x = s;
    for _ in 0..10 {
        qr(&mut x, 0, 4,  8, 12); qr(&mut x, 1, 5,  9, 13);
        qr(&mut x, 2, 6, 10, 14); qr(&mut x, 3, 7, 11, 15);
        qr(&mut x, 0, 5, 10, 15); qr(&mut x, 1, 6, 11, 12);
        qr(&mut x, 2, 7,  8, 13); qr(&mut x, 3, 4,  9, 14);
    }
    let mut out = [0u8; 64];
    for i in 0..16 {
        out[i*4..i*4+4].copy_from_slice(&x[i].wrapping_add(s[i]).to_le_bytes());
    }
    out
}

fn chacha20_xor(key: &[u8; 32], mut counter: u32, nonce: &[u8; 12], src: &[u8], dst: &mut [u8]) {
    let mut off = 0;
    while off < src.len() {
        let blk = chacha20_block(key, counter, nonce);
        counter = counter.wrapping_add(1);
        let n = (src.len() - off).min(64);
        for i in 0..n { dst[off + i] = src[off + i] ^ blk[i]; }
        off += n;
    }
}

struct Poly1305 { r0: u64, r1: u64, s1: u64, h0: u64, h1: u64, h2: u64, pad0: u64, pad1: u64 }

impl Poly1305 {
    fn new(key: &[u8; 32]) -> Self {
        let r0 = u64::from_le_bytes(key[0..8].try_into().unwrap()) & 0x0ffffffc0fffffff;
        let r1 = u64::from_le_bytes(key[8..16].try_into().unwrap()) & 0x0ffffffc0ffffffc;
        let s1 = r1 + (r1 >> 2);
        let pad0 = u64::from_le_bytes(key[16..24].try_into().unwrap());
        let pad1 = u64::from_le_bytes(key[24..32].try_into().unwrap());
        Self { r0, r1, s1, h0: 0, h1: 0, h2: 0, pad0, pad1 }
    }

    #[inline(always)]
    fn block(&mut self, m0: u64, m1: u64, hibit: u64) {
        let (h0, c0) = self.h0.overflowing_add(m0);
        let (h1a, c1a) = self.h1.overflowing_add(m1);
        let (h1, c1b) = h1a.overflowing_add(c0 as u64);
        let h2 = self.h2 + hibit + ((c1a || c1b) as u64);

        let t0 = (h0 as u128) * (self.r0 as u128) + (h1 as u128) * (self.s1 as u128);
        let t1 = (h0 as u128) * (self.r1 as u128) + (h1 as u128) * (self.r0 as u128)
                 + ((h2 * self.s1) as u128) + (t0 >> 64);
        let d0 = t0 as u64;
        let d1 = t1 as u64;
        let d2 = ((t1 >> 64) as u64) + h2 * self.r0;

        let c = d2 >> 2;
        let mut nh2 = d2 & 3;
        let (nh0, k0) = d0.overflowing_add(c + (c << 2));
        let (nh1, k1) = d1.overflowing_add(k0 as u64);
        nh2 += k1 as u64;
        self.h0 = nh0; self.h1 = nh1; self.h2 = nh2;
    }

    fn update(&mut self, data: &[u8], is_aead_pad: bool) {
        let mut off = 0;
        while off + 16 <= data.len() {
            let m0 = u64::from_le_bytes(data[off..off+8].try_into().unwrap());
            let m1 = u64::from_le_bytes(data[off+8..off+16].try_into().unwrap());
            self.block(m0, m1, 1);
            off += 16;
        }
        if off < data.len() {
            let mut blk = [0u8; 16];
            let rem = data.len() - off;
            blk[..rem].copy_from_slice(&data[off..]);
            let hibit = if is_aead_pad { 1 } else { blk[rem] = 1; 0 };
            let m0 = u64::from_le_bytes(blk[0..8].try_into().unwrap());
            let m1 = u64::from_le_bytes(blk[8..16].try_into().unwrap());
            self.block(m0, m1, hibit);
        }
    }

    fn finish(self) -> [u8; 16] {
        let (g0, c0) = self.h0.overflowing_add(5);
        let (g1, c1) = self.h1.overflowing_add(c0 as u64);
        let g2 = self.h2 + (c1 as u64);
        let mask = (g2 >> 2).wrapping_neg();
        let h0 = self.h0 ^ ((self.h0 ^ g0) & mask);
        let h1 = self.h1 ^ ((self.h1 ^ g1) & mask);
        let (t0, c) = h0.overflowing_add(self.pad0);
        let t1 = h1.wrapping_add(self.pad1).wrapping_add(c as u64);
        let mut out = [0u8; 16];
        out[0..8].copy_from_slice(&t0.to_le_bytes());
        out[8..16].copy_from_slice(&t1.to_le_bytes());
        out
    }
}

fn aead_seal(key: &[u8; 32], nonce: &[u8; 12], aad: &[u8], pt: &[u8], ct: &mut [u8]) -> [u8; 16] {
    let otk = chacha20_block(key, 0, nonce);
    chacha20_xor(key, 1, nonce, pt, ct);
    let mut p = Poly1305::new(otk[..32].try_into().unwrap());
    p.update(aad, true);
    p.update(ct, true);
    p.block(aad.len() as u64, pt.len() as u64, 1);
    p.finish()
}

fn main() {
    // Verify RFC 8439 Sec 2.8.2 vector
    let key: [u8; 32] = core::array::from_fn(|i| (0x80 + i) as u8);
    let nonce: [u8; 12] = [0x07,0x00,0x00,0x00,0x40,0x41,0x42,0x43,0x44,0x45,0x46,0x47];
    let aad: [u8; 12] = [0x50,0x51,0x52,0x53,0xc0,0xc1,0xc2,0xc3,0xc4,0xc5,0xc6,0xc7];
    let pt_v = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    let mut ct_v = [0u8; 114];
    let tag_v = aead_seal(&key, &nonce, &aad, pt_v, &mut ct_v);
    let exp_tag: [u8; 16] = [0x1a,0xe1,0x0b,0x59,0x4f,0x09,0xe2,0x6a,0x7e,0x90,0x2e,0xcb,0xd0,0x60,0x06,0x91];
    assert_eq!(tag_v, exp_tag, "Rust RFC 8439 tag mismatch!");

    let max_sz = 1_048_576usize;
    let pt: Vec<u8> = (0..max_sz).map(|i| ((i * 37 + 11) & 0xFF) as u8).collect();
    let mut ct = vec![0u8; max_sz];
    let aad16 = [0xA0u8; 16];

    println!("=== Safe Rust Baseline (rustc -C opt-level=3 -C target-cpu=native, u128 Radix-2^64 Poly1305) ===");
    println!("{:<8} | {:>11} | {:>11} | {:>11}", "Payload", "ChaCha20", "Poly1305", "AEAD Seal");
    println!("---------|-------------|-------------|------------");
    for &(sz, name, iters) in &[
        (64usize, "64 B", 40000usize),
        (1024, "1 KiB", 40000),
        (16384, "16 KiB", 4000),
        (65536, "64 KiB", 4000),
        (1_048_576, "1 MiB", 250),
    ] {
        let _ = black_box(aead_seal(&key, &nonce, &aad16, &pt[..sz], &mut ct[..sz]));
        let t0 = Instant::now();
        for _ in 0..iters {
            chacha20_xor(black_box(&key), 1, black_box(&nonce), black_box(&pt[..sz]), &mut ct[..sz]);
            black_box(ct[0]);
        }
        let dt_xor = t0.elapsed().as_secs_f64();

        let t0 = Instant::now();
        for _ in 0..iters {
            let mut p = Poly1305::new(black_box(&key));
            p.update(black_box(&ct[..sz]), false);
            black_box(p.finish());
        }
        let dt_poly = t0.elapsed().as_secs_f64();

        let t0 = Instant::now();
        for _ in 0..iters {
            let t = aead_seal(black_box(&key), black_box(&nonce), black_box(&aad16), black_box(&pt[..sz]), &mut ct[..sz]);
            black_box(t);
        }
        let dt_seal = t0.elapsed().as_secs_f64();

        let gb_xor  = (sz as f64 * iters as f64) / (dt_xor * 1e9);
        let gb_poly = (sz as f64 * iters as f64) / (dt_poly * 1e9);
        let gb_seal = (sz as f64 * iters as f64) / (dt_seal * 1e9);
        println!("{:<8} | {:>7.2} GB/s | {:>7.2} GB/s | {:>7.2} GB/s", name, gb_xor, gb_poly, gb_seal);
    }
}
