"""Entropy, keys, primitives and what they may sign: H-07, H-18, M-11, M-12.

Most tests call the image's own functions in Unicorn (cryptolib.Bare), with canaries around every buffer.
"""
from __future__ import annotations

import hashlib
import random
import struct
import subprocess
import tempfile
from pathlib import Path

from cryptolib import *
from cryptolib import Bare, Halted
from harness import *

H = bytes.fromhex
RFC6979_D = 0xC9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721


def data(n: int, seed: int = 1) -> bytes:
    return random.Random(seed * 1000003 + n).randbytes(n)


# --- published vectors ---
def test_m12_vectors_hash_hmac_hkdf():
    b = Bare()

    def digest(name, msg, n):
        b.reset()
        out = b.buf(n)
        b.call(name, b.data(msg), len(msg), out.addr)
        out.intact()
        return out.get().hex()

    two56 = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
    for msg, want in ((b"abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
                      (b"", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
                      (two56, "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
                      (b"0123456701234567012345670123456701234567012345670123456701234567" * 10,
                       "594847328451bdfa85056225462cc1d867d877fb388df0ce35f25ab5562bfbb5")):
        check(digest("crypto_sha256", msg, 32) == want, f"RFC 6234 SHA-256 of {msg[:8]!r}")
    for msg, want in ((b"abc", "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a"
                               "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"),
                      (b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
                       "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018"
                       "501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909")):
        check(digest("crypto_sha512", msg, 64) == want, "RFC 6234 SHA-512")

    def mac(key, msg):
        b.reset()
        out = b.buf(32)
        b.call("crypto_hmac_sha256", b.data(key), len(key), b.data(msg), len(msg), out.addr)
        out.intact()
        return out.get()

    for key, msg, want in (  # RFC 4231 1, 2, 3, 6, 7
        (b"\x0b" * 20, b"Hi There", "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"),
        (b"Jefe", b"what do ya want for nothing?", "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"),
        (b"\xaa" * 20, b"\xdd" * 50, "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe"),
        (b"\xaa" * 131, b"Test Using Larger Than Block-Size Key - Hash Key First",
         "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"),
        (b"\xaa" * 131, b"This is a test using a larger than block-size key and a larger than block-size data. The key needs to "
         b"be hashed before being used by the HMAC algorithm.", "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2")):
        check(mac(key, msg).hex() == want, "RFC 4231")
    # RFC 5869 A.1 (salt shorter than a hash, so through HMAC) and A.3 (no salt)
    check(mac(H("000102030405060708090a0b0c"), b"\x0b" * 22).hex() == "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5", "A.1")
    b.reset()
    out = b.buf(32)
    b.call("crypto_hkdf_extract", 0, b.data(b"\x0b" * 22), 22, out.addr)
    check(out.get().hex() == "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04", "RFC 5869 A.3")


def poly1305_mac(b, key: int, msg: int, n: int, tag: int, call="call") -> list:
    ctx, go = b.buf(128), getattr(b, call)
    out = [go("poly1305_init", ctx.addr, key), go("poly1305_update", ctx.addr, msg, n, 1), go("poly1305_final", ctx.addr, tag)]
    ctx.intact()
    check(ctx.get() == bytes(128), "the key is left in the context")
    return out


def test_m12_vectors_chacha20_poly1305():
    b = Bare()
    key, nonce = bytes(range(32)), H("000000090000004a00000000")
    out = b.buf(64)
    b.call("crypto_chacha20_block", b.data(key), 1, b.data(nonce), out.addr)
    out.intact()
    check(out.get().hex() == "10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4e"
          "d2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e", "RFC 8439 2.3.2")

    def mac(k, m):
        b.reset()
        t = b.buf(16)
        poly1305_mac(b, b.data(k), b.data(m), len(m), t.addr)
        t.intact()
        return t.get().hex()

    check(mac(H("85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b"), b"Cryptographic Forum Research Group")
          == "a8061dc1305136c6c22b8baf0c0127a9", "RFC 8439 2.5.2")
    ff, z = b"\xff" * 16, bytes(15)
    for k, m, want in (  # RFC 8439 A.3 #7 - #11: carries and the final reduction
        (b"\2" + bytes(31), ff, "03" + "00" * 15),
        (b"\2" + bytes(15) + ff, b"\2" + z, "03" + "00" * 15),
        (b"\1" + bytes(31), ff + b"\xf0" + b"\xff" * 15 + b"\x11" + z, "05" + "00" * 15),
        (b"\1" + bytes(31), ff + b"\xfb" + b"\xfe" * 15 + b"\1" * 16, "00" * 16),
        (b"\2" + bytes(31), b"\xfd" + b"\xff" * 15, "fa" + "ff" * 15),
        (H("0100000000000000040000000000000000000000000000000000000000000000"),
         H("e33594d7505e43b900000000000000003394d7505e4379cd01000000000000000000000000000000000000000000000001000000000000000000000000000000"),
         "14000000000000005500000000000000")):
        check(poly1305(k, m).hex() == want, "the reference itself")
        check(mac(k, m) == want, f"Poly1305 edge vector {want}")

    key, nonce, aad = bytes(range(0x80, 0xA0)), H("070000004041424344454647"), H("50515253c0c1c2c3c4c5c6c7")
    text = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it."
    want = H("d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d63dbea45e8ca9671282fafb69da92728b1a71de0a9e06"
             "0b2905d6a5b67ecd3b3692ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc3ff4def08e4b7a9de576d26586cec64b6116"
             "1ae10b594f09e26a7e902ecbd0600691")
    check(aead_seal(key, nonce, aad, text) == want, "the reference itself")
    b.reset()
    out = b.buf(len(want))
    check(b.call("crypto_aead_seal", b.data(key), b.data(nonce), b.data(aad), 12, b.data(text), len(text), out.addr) == len(want), "length")
    out.intact()
    check(out.get() == want, "RFC 8439 2.8.2")


def test_m12_vectors_x25519_ed25519():
    b = Bare()

    def x(k, u):
        b.reset()
        out = b.buf(32)
        b.call("crypto_x25519", out.addr, b.data(k), b.data(u))
        out.intact()
        return out.get()

    for k, u, want in (  # RFC 7748 5.2 and 6.1
        ("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4", "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c",
         "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552"),
        ("4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d", "e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493",
         "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957"),
        ("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb", "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a",
         "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742")):
        check(x25519(H(k), H(u)).hex() == want and x(H(k), H(u)).hex() == want, "RFC 7748")
    p = P25519
    for u in (0, 1, p - 1, p, p + 1, 2**255 - 1, 325606250916557431795983626356110631294008115727848805560023387167927233504):
        k = data(32, u & 7)
        check(x(k, u.to_bytes(32, "little")) == x25519(k, u.to_bytes(32, "little")), f"edge u-coordinate {u:x}")

    for seed, msg, pub, sig in (  # RFC 8032 7.1: tests 1, 2, 3
        ("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60", "",
         "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
         "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"),
        ("4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb", "72",
         "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
         "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"),
        ("c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7", "af82",
         "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
         "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a")):
        check(ed25519_sign(H(seed), H(msg)) == (H(pub), H(sig)), "the reference itself")
        b.reset()
        e, q, s = b.buf(64), b.buf(32), b.buf(64)
        b.call("crypto_ed25519_keypair", b.data(H(seed)), e.addr, q.addr)
        b.call("crypto_ed25519_sign", e.addr, q.addr, b.data(H(msg)), len(msg) // 2, s.addr)
        for z in (e, q, s):
            z.intact()
        check((q.get(), s.get()) == (H(pub), H(sig)), "RFC 8032")


def test_m11_vectors_p256_rfc6979():
    b = Bare()
    q = b.buf(65)
    check(b.call("crypto_p256_pubkey", b.data(RFC6979_D.to_bytes(32, "big")), q.addr) == 1, "a valid key")
    check(q.get().hex() == "0460fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6"
          "7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299", "RFC 6979 A.2.5 public key")
    for msg, r, s in ((b"sample", "efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716",
                       "f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8"),
                      (b"test", "f1abb023518351cd71d881567b1ea663ed3efcf6c5132b354f28d3b0b7d38367",
                       "019f4113742a2b14bd25926b49c649155f267e60d3814b4c0cc84250e46f0083")):
        s = min(int(s, 16), P256_N - int(s, 16))  # this machine always takes the low one
        check(rfc6979(RFC6979_D, msg) == (int(r, 16), s), "the reference itself")
        out = b.buf(72)
        n = b.call("ecdsa_p256_sign", b.data(RFC6979_D.to_bytes(32, "big")), b.data(msg), len(msg), out.addr, 0, 0)
        out.intact()
        check(der_rs(out.get(n)) == (int(r, 16), s), f"RFC 6979 A.2.5, SHA-256, {msg!r}")
    # NIST point multiplication vectors: small and near-order scalars
    for k in (1, 2, 3, 4, 15, 16, 17, 2**64 - 1, 2**64, 2**64 + 1, 2**128, 2**192, 112233445566778899, P256_N - 1, P256_N - 2, P256_N // 2):
        b.reset()
        q = b.buf(65)
        check(b.call("crypto_p256_pubkey", b.data(k.to_bytes(32, "big")), q.addr) == 1, f"k = {k:x}")
        q.intact()
        check(q.get() == p256_pub(k), f"[k]G for k = {k:x}")
    for k in (0, P256_N, P256_N + 1, 2**256 - 1):
        b.reset()
        q, sig = b.buf(65), b.buf(72)
        key = b.data(k.to_bytes(32, "big"))
        check(b.call("crypto_p256_pubkey", key, q.addr) & 0xFFFFFFFF == 0, f"accepted the private key {k:x}")
        check(b.call("crypto_p256_sign_der", key, b.data(b"m"), 1, sig.addr) & 0xFFFFFFFF == 0, f"signed with the private key {k:x}")


def test_m11_p256_matches_the_reference_on_random_and_edge_inputs():
    b, rnd = Bare(), random.Random(6979)
    comb = b.syms["tbl_p256_comb"] - 0
    for d in range(1, 16):  # the comb table is what it claims to be
        x, y = p256_mul(sum((d >> t & 1) << 64 * t for t in range(4)))
        raw = b.efi[comb + (d - 1) * 64:comb + d * 64]
        check(raw == b"".join((v * 2**256 % P256_P).to_bytes(32, "little") for v in (x, y)), f"comb entry {d}")
    lengths = set()
    for i in range(24):
        d = rnd.randrange(1, P256_N) if i else 1
        msg, extra = rnd.randbytes(i * 7), rnd.randbytes(32)
        b.reset()
        out = b.buf(72)
        n = b.call("ecdsa_p256_sign", b.data(d.to_bytes(32, "big")), b.data(msg), len(msg), out.addr, b.data(extra), 32)
        out.intact()
        check(der_rs(out.get(n)) == rfc6979(d, msg, extra), f"signature {i}")
        lengths.add(n)
    check(len(lengths) > 1, "both encodings of r were seen")


def test_h18_ecdsa_nonce_is_fresh_and_verifies_elsewhere():
    b = Bare()
    key, pub = b.data(RFC6979_D.to_bytes(32, "big")), p256_pub(RFC6979_D)
    seen = set()
    for _ in range(4):
        out = b.buf(72)
        n = b.call("crypto_p256_sign_der", key, b.data(b"same message"), 12, out.addr)
        out.intact()
        r, s = der_rs(out.get(n))
        check(s <= P256_N // 2, "high s")
        check(p256_verify(pub, b"same message", out.get(n)), "does not verify")
        seen.add(r)
    check(len(seen) == 4, "the same message was signed twice with one nonce")
    with tempfile.TemporaryDirectory() as t:
        d = Path(t)
        (d / "k.der").write_bytes(spki(pub)), (d / "s").write_bytes(out.get(n)), (d / "m").write_bytes(b"same message")
        r = subprocess.run(["openssl", "dgst", "-sha256", "-verify", d / "k.der", "-keyform", "DER", "-signature", d / "s", d / "m"],
                           capture_output=True, text=True)
        check("Verified OK" in r.stdout, r.stdout + r.stderr)


# --- lengths and scratch ---
def test_m12_every_length_around_every_block_boundary():
    b = Bare()
    for n in [*range(0, 200), 255, 256, 257, 1000, 4095, 4096, 4097]:
        m = data(n)
        b.reset()
        o32, o64, mac = b.buf(32), b.buf(64), b.buf(32)
        p = b.data(m)
        b.call("crypto_sha256", p, n, o32.addr)
        b.call("crypto_sha512", p, n, o64.addr)
        b.call("crypto_hmac_sha256", p, n, p, n, mac.addr)
        for z in (o32, o64, mac):
            z.intact()
        check(o32.get() == hashlib.sha256(m).digest(), f"SHA-256 of {n} bytes")
        check(o64.get() == hashlib.sha512(m).digest(), f"SHA-512 of {n} bytes")
        check(mac.get() == hmac256(m, m), f"HMAC with key and message of {n} bytes")
    k, nonce = data(32, 5), data(12, 5)
    for n in [*range(0, 131), 1023, 1024, 1025, 16383, 16384, 16385, 16640]:
        aad, m = data(n % 37, 2), data(n, 3)
        want = aead_seal(k, nonce, aad, m)
        b.reset()
        kp, np, ap = b.data(k), b.data(nonce), b.data(aad)
        out = b.buf(n + 16)
        check(b.call("crypto_aead_seal", kp, np, ap, len(aad), b.data(m), n, out.addr) == n + 16, "sealed length")
        out.intact()
        check(out.get() == want, f"AEAD of {n} bytes with {len(aad)} of aad")
        inplace = b.buf(n + 16, m + bytes(16))
        b.call("crypto_aead_seal", kp, np, ap, len(aad), inplace.addr, n, inplace.addr)
        check(inplace.get() == want, f"AEAD of {n} bytes in place")
        check(b.call("crypto_aead_open", kp, np, ap, len(aad), inplace.addr, n + 16, inplace.addr) == 1, "does not open")
        inplace.intact()
        check(inplace.get(n) == m, f"opening {n} bytes in place")


def test_m12_aead_refuses_changes_and_absurd_lengths_without_writing():
    b, rnd = Bare(), random.Random(8439)
    k, nonce, aad, m = data(32), data(12), data(13), data(100)
    sealed = aead_seal(k, nonce, aad, m)
    kp, np, ap = b.data(k), b.data(nonce), b.data(aad)
    base = b.brk
    for i in range(60):
        b.brk = base
        bad = bytearray(sealed)
        bad[i if i < 16 else len(sealed) - 1 - rnd.randrange(16) if i < 32 else rnd.randrange(len(sealed))] ^= 1 << rnd.randrange(8)
        out = b.buf(100)
        check(b.call("crypto_aead_open", kp, np, ap, 13, b.data(bytes(bad)), len(bad), out.addr) == 0, "forgery accepted")
        check(out.get() == b"\xee" * 100, "wrote plaintext of a forgery")
    out = b.buf(100)
    for n in range(16):
        check(b.call("crypto_aead_open", kp, np, ap, 13, b.data(sealed), n, out.addr) == 0, f"opened {n} bytes")
    for alen, n in ((13, 1 << 31), (1 << 31, 100), (13, 1 << 63), (13, (1 << 64) - 1), ((1 << 64) - 1, 16)):
        check(b.call("crypto_aead_seal", kp, np, ap, alen, b.data(m), n, out.addr) == 0, f"sealed {n:x} bytes with {alen:x} of aad")
        check(b.call("crypto_aead_open", kp, np, ap, alen, b.data(sealed), n, out.addr) == 0, f"opened {n:x} bytes")
    check(out.get() == b"\xee" * 100, "wrote output for a refused length")


def test_m12_hkdf_label_bounds():
    b = Bare()
    secret = data(32)
    for ll in (0, 1, 8, 12, 17, 18, 19, 40, 200, 0xFFFFFFFF):
        for cl in (0, 1, 32, 63, 64, 65, 255):
            for n in (0, 1, 12, 31, 32, 33, 48):
                label, ctx = data(min(ll, 200), 1), data(cl, 2)
                b.reset()
                out = b.buf(64)
                r = b.call("crypto_hkdf_expand_label", b.data(secret), b.data(label), ll, b.data(ctx), cl, n, out.addr) & 0xFFFFFFFF
                out.intact()
                if ll <= 18 and cl <= 64 and 1 <= n <= 32:
                    check(r == 1 and out.get(n) == expand_label(secret, label, ctx, n), f"label {ll}, context {cl}, output {n}")
                    check(out.get()[n:] == b"\xee" * (64 - n), "wrote more than asked")
                else:
                    check(r == 0 and out.get() == b"\xee" * 64, f"accepted label {ll}, context {cl}, output {n}")


def test_m12_ed25519_message_lengths():
    """993 bytes and more used to run out of the signer's frame into its caller's."""
    b = Bare()
    seed = data(32, 9)
    e, q = b.buf(64), b.buf(32)
    b.call("crypto_ed25519_keypair", b.data(seed), e.addr, q.addr)
    base = b.brk
    for n in (0, 63, 64, 65, 95, 96, 111, 112, 127, 128, 991, 992, 993, 1000, 1023, 1024, 1025, 4096):
        b.brk = base
        m, s = data(n), b.buf(64)
        b.call("crypto_ed25519_sign", e.addr, q.addr, b.data(m), n, s.addr)
        s.intact()
        check((q.get(), s.get()) == ed25519_sign(seed, m), f"signature over {n} bytes")


def test_m12_secrets_stay_on_the_stack():
    """No primitive uses the shared scratch arena, which overlaps the volume's in-memory banks."""
    b = Bare()
    k, n12, m = b.data(data(32)), b.data(data(12)), b.data(data(16400))
    stack = (b.sp - 0x4000, b.sp)
    drbg = b.state + EQU["ST_DRBG_KEY"]
    for name, make in (("crypto_aead_seal", lambda o: (k, n12, m, 5, m, 16384, o)), ("crypto_hmac_sha256", lambda o: (m, 99, m, 4096, o)),
                       ("crypto_ed25519_sign", lambda o: (m, k, m, 1024, o)), ("crypto_p256_sign_der", lambda o: (k, m, 4096, o)),
                       ("crypto_random", lambda o: (o, 16400))):
        out = b.buf(16400)
        for lo, hi in b.written(name, *make(out.addr)):
            ok = stack[0] <= lo and hi <= stack[1] or out.addr <= lo and hi <= out.addr + 16400 or drbg <= lo and hi <= drbg + 32
            check(ok, f"{name} wrote {lo - (b.state - EQU['WS_STATE_OFF']):#x}..{hi - (b.state - EQU['WS_STATE_OFF']):#x} of the workspace")


# --- constant time ---
# Bare.trace hashes every executed block address and every data address and size, in order.
def test_m11_data_independent_timing_survives_a_service():
    """PSTATE.DIT comes back clear from EL0; the next signature must not run without it."""
    m = Machine()
    has = subprocess.run(["sysctl", "-n", "hw.optional.arm.FEAT_DIT"], capture_output=True, text=True).stdout.strip() == "1"
    if m.sim.backend != "hvf" or not has:
        raise Skip("needs a real processor with FEAT_DIT")

    def dit() -> bool:
        return bool(m.sim.cpu.regs[34] >> 24 & 1)       # CPSR as the kernel idles

    check(dit(), "off after boot, where the EL0 self-test has run")
    # Services answer over TLS only, and the TLS code sets the bit too: look at the state right behind the return from EL0.
    if PROGRAM:                     # it may use floating point at EL0, which the self-test wants refused, as at the start
        m.sim.cpu.set_sysreg("CPACR_EL1", 1 << 20)
    check(m.sim.call("el0_self_test") == 1, "EL0 did not run")
    check(dit(), "off after EL0 code ran")


def test_m11_p256_public_key_is_constant_time():
    b = Bare()
    k, out = b.buf(32), b.buf(65)
    base = None
    # Extremes and random: long runs of zero and one bits, small, near n, comb digits that are all 0 or all 15
    for v in (1, 2, P256_N - 1, 2**255, (1 << 128) - 1, int("5" * 64, 16), 1 << 200 | 1, random.Random(3).randrange(P256_N)):
        k.put(v.to_bytes(32, "big"))
        t = b.trace("crypto_p256_pubkey", k.addr, out.addr)
        check(out.get() == p256_pub(v), "wrong public key")
        base = base or t
        check(t == base, f"the trace of the scalar {v:x} differs from that of 1 ({t[1]}/{base[1]} blocks, {t[2]}/{base[2]} accesses)")


def test_m11_ecdsa_is_constant_time():
    b, rnd = Bare(), random.Random(11)
    k, m, extra, out = b.buf(32), b.buf(40), b.buf(32), b.buf(72)
    base, n = None, 0
    while n < 5:
        d, msg, x = rnd.randrange(1, P256_N), rnd.randbytes(40), rnd.randbytes(32)
        r, s = rfc6979(d, msg, x)
        if r.bit_length() != 256 or not 248 < s.bit_length() < 256:
            continue  # the public signature's own encoding has another length
        k.put(d.to_bytes(32, "big")), m.put(msg), extra.put(x)
        t = b.trace("ecdsa_p256_sign", k.addr, m.addr, 40, out.addr, extra.addr, 32)
        check(der_rs(out.get(71)) == (r, s), "wrong signature")
        base = base or t
        check(t == base, f"signature {n}: {t[1]}/{base[1]} blocks, {t[2]}/{base[2]} accesses")
        n += 1


def test_m11_x25519_is_constant_time():
    b = Bare()
    k, u, out = b.buf(32), b.buf(32), b.buf(32)
    base = None
    for kv, uv in ((bytes(32), b"\x09" + bytes(31)), (b"\xff" * 32, data(32))):
        k.put(kv), u.put(uv)
        t = b.trace("crypto_x25519", out.addr, k.addr, u.addr)
        check(out.get() == x25519(kv, uv), "wrong result")
        base = base or t
        check(t == base, "the X25519 trace depends on its inputs")


def test_m11_ed25519_is_constant_time():
    b = Bare()
    k, out = b.buf(32), b.buf(32)
    base = None
    for kv in (bytes(32), b"\xff" * 31 + b"\x0f"):
        k.put(kv)
        t = b.trace("ed25519_scalarbase", out.addr, k.addr)
        base = base or t
        check(t == base, "the Ed25519 trace depends on the scalar")
    # Everything of a signature besides [r]B: the hashes and the arithmetic mod L
    limbs, res = b.buf(512), b.buf(32)
    base = None
    for v in (0, 1, 255):
        limbs.put(struct.pack("<Q", v) * 64)
        t = b.trace("ed25519_modL", res.addr, limbs.addr)
        check(int.from_bytes(res.get(), "little") == sum(v << 8 * i for i in range(64)) % ((1 << 252) + 27742317777372353535851937790883648493), "mod L")
        base = base or t
        check(t == base, "the reduction mod L depends on its input")


def test_m11_symmetric_primitives_and_tag_checks_are_constant_time():
    b = Bare()
    k, n12, m, out = b.buf(32), b.buf(12, bytes(12)), b.buf(200), b.buf(216)
    for name, args in (("crypto_aead_seal", (k.addr, n12.addr, m.addr, 13, m.addr, 200, out.addr)), ("crypto_hmac_sha256", (k.addr, 32, m.addr, 200, out.addr)),
                       ("crypto_sha512", (m.addr, 200, out.addr))):
        base = None
        for kv, mv in ((bytes(32), bytes(200)), (b"\xff" * 32, b"\xff" * 200), (data(32), data(200))):
            k.put(kv), m.put(mv)
            t = b.trace(name, *args)
            base = base or t
            check(t == base, f"{name} depends on its data")
    base = None
    for kv, mv in ((bytes(32), bytes(200)), (b"\xff" * 32, b"\xff" * 200), (data(32), data(200))):
        k.put(kv), m.put(mv)
        brk = b.brk
        t = poly1305_mac(b, k.addr, m.addr, 200, out.addr, "trace")
        b.brk, base = brk, base or t
        check(t == base, "Poly1305 depends on its data")
    for name, n in (("crypto_eq32", 32), ("crypto_eq16", 16)):
        base = None
        x, y = b.buf(n), b.buf(n)
        for at in (None, 0, n // 2, n - 1):
            v = bytearray(data(n))
            x.put(bytes(v))
            if at is not None:
                v[at] ^= 1
            y.put(bytes(v))
            t = b.trace(name, x.addr, y.addr)
            check((b.call(name, x.addr, y.addr) & 0xFFFFFFFF == 1) == (at is None), f"{name} is wrong")
            base = base or t
            check(t == base, f"{name} depends on where the inputs differ")


# --- entropy ---
def collect(rng, rndr=None) -> tuple[int, Bare]:
    b = Bare(seed=None, rndr=rndr)
    b.poke("ST_ENTROPY_POOL", b"\xcc" * 64)
    regs = b.firmware(rng)
    return b.call("uefi_collect_entropy", regs=regs), b


def counting(seed: int):
    return random.Random(seed).randbytes


def words(seed: int, fail: int = 0):
    """An RNDR that fails `fail` times before every number."""
    rnd, n = random.Random(seed), [0]

    def rndr():
        n[0] += 1
        return None if n[0] % (fail + 1) else rnd.getrandbits(64)
    return rndr


def test_h18_no_usable_source_means_no_boot():
    stuck = 0x0123456789ABCDEF
    replay = random.Random(1).randbytes(64)
    for what, rng, rndr in (
            ("no protocol, no instruction", None, None),
            ("firmware error", lambda n: 0x8000_0000_0000_0007, None),
            ("firmware never ready", lambda n: 0x8000_0000_0000_0006, None),
            ("firmware gives zeros", lambda n: bytes(n), None),
            ("firmware gives ones", lambda n: b"\xff" * n, None),
            ("firmware claims success and writes nothing", lambda n: b"", None),
            ("firmware repeats 8 bytes", lambda n: random.Random(2).randbytes(8) * (n // 8), None),
            ("firmware repeats 32 bytes", lambda n: random.Random(2).randbytes(32) * (n // 32), None),
            ("firmware gives the same 64 bytes on every call", lambda n: replay, None),
            ("RNDR always fails", None, lambda: None),
            ("RNDR is stuck", None, lambda: stuck),
            ("RNDR gives zero", None, lambda: 0),
            ("both broken", lambda n: bytes(n), lambda: MASK64)):
        ok, b = collect(rng, rndr)
        check(ok == 0, f"{what}: went on to boot")
        check(b.peek("ST_DRBG_READY", 4) == bytes(4) and b.peek("ST_ENTROPY_SRC", 4) == bytes(4), f"{what}: generator marked seeded")
        check("refusing to boot" in b.console, f"{what}: no message")
        out = b.buf(32)
        try:
            b.call("crypto_random", out.addr, 32, limit=200_000)
        except Halted:
            pass
        else:
            raise AssertionError(f"{what}: crypto_random returned")
        check(out.get() == b"\xee" * 32, f"{what}: crypto_random wrote output")


def test_h18_either_source_seeds_and_nothing_is_left_behind():
    calls = [0]

    def slow(n):  # not ready three times
        calls[0] += 1
        return 0x8000_0000_0000_0006 if calls[0] < 4 else random.Random(calls[0]).randbytes(n)

    keys = set()
    for what, rng, rndr, src in (("firmware", counting(1), None, 1), ("firmware, slow", slow, None, 1), ("RNDR", None, words(1), 2),
                                 ("RNDR failing now and then", None, words(2, 5), 2), ("both", counting(3), words(3), 3),
                                 ("firmware broken, RNDR good", lambda n: bytes(n), words(4), 2), ("firmware good, RNDR stuck", counting(5), lambda: 7, 1)):
        ok, b = collect(rng, rndr)
        check(ok == 1 and b.peek("ST_DRBG_READY", 4) == b"\1\0\0\0", f"{what}: refused")
        check(struct.unpack("<I", b.peek("ST_ENTROPY_SRC", 4))[0] == src, f"{what}: sources {b.peek('ST_ENTROPY_SRC', 4)!r}, expected {src}")
        check(b.peek("ST_ENTROPY_POOL", 64) == bytes(64), f"{what}: pool not wiped")
        keys.add(b.peek("ST_DRBG_KEY", 32))
        stack = bytes(b.uc.mem_read(b.sp - 0x2000, 0x2000))
        check(b.peek("ST_DRBG_KEY", 32) not in stack, f"{what}: the key is still on the stack")
        raw = random.Random(1).randbytes(128)
        check(not any(raw[i:i + 16] in stack for i in range(0, 128, 16)), f"{what}: firmware bytes are still on the stack")
    check(len(keys) == 7, "two seeds gave one key")


def test_h18_generator_erases_its_key_and_matches_its_definition():
    b = Bare(seed=data(32))
    key = data(32)
    for n in (1, 31, 32, 33, 64, 95, 96, 97, 160, 161, 1000):
        b.reset()
        out = b.buf(n)
        b.call("crypto_random", out.addr, n)
        out.intact()
        ks = chacha20(key, 0, bytes(12), bytes(32 + n))
        check(out.get() == ks[32:], f"{n} bytes are not the keystream after the new key")
        check(b.peek("ST_DRBG_KEY", 32) == ks[:32], "the key was not replaced")
        stack = bytes(b.uc.mem_read(b.sp - 0x2000, 0x2000))
        check(key not in stack, "the old key is still on the stack")
        key = ks[:32]
    # With RNDR every call also mixes in 32 fresh bytes; without it working, the generator still runs on its key
    b = Bare(seed=key, rndr=words(9))
    out = b.buf(32)
    b.call("crypto_random", out.addr, 32)
    rnd = random.Random(9)
    mixed = hmac256(key, b"".join(struct.pack("<Q", rnd.getrandbits(64)) for _ in range(4)))
    check(out.get() == chacha20(mixed, 0, bytes(12), bytes(64))[32:], "RNDR is not mixed in")
    b = Bare(seed=key, rndr=lambda: None)
    b.call("crypto_random", out.addr, 32)
    check(bytes(b.uc.mem_read(out.addr, 32)) == chacha20(key, 0, bytes(12), bytes(64))[32:], "a failing RNDR changed the output")
    # Labels separate purposes even for one draw
    seen = set()
    for label in (b"ADAMANT-CAPS-v1", b"ADAMANT-ATT-v1", b"ADAMANT-TLS-P256"):
        b = Bare(seed=key)
        out = b.buf(32)
        b.call("crypto_random_key", b.data(label), len(label), out.addr)
        out.intact()
        check(out.get() == hmac256(chacha20(key, 0, bytes(12), bytes(64))[32:], label), "derivation")
        seen.add(out.get())
    check(len(seen) == 3, "labels do not separate")


# --- H-07: what each key may sign ---
# The program does all of this (wasm/x509.bfc, wasm/crypto.bfc). The kernel makes the signatures for it, because their time must not depend on the key.
def keys() -> Bare:
    if not PROGRAM:
        return Bare()
    import program
    return program.keys()


def with_key() -> tuple[Bare, int, bytes]:
    """A machine whose TLS key is known to the test."""
    b, d = keys(), random.Random(256).randrange(1, P256_N)
    pub = p256_pub(d)
    b.poke("ST_TLS_P256_PRIV", d.to_bytes(32, "big")), b.poke("ST_TLS_P256_PUB", pub)
    return b, d, pub


def csr(b: Bare, info: bytes) -> bytes | None:
    b.reset()
    src, out = b.buf(len(info), info), b.buf(72)
    n = b.call("crypto_csr_sign", src.addr, len(info), out.addr) & 0xFFFFFFFF
    src.intact(), out.intact()
    if n == 0:
        check(out.get() == b"\xee" * 72, "wrote a signature it refused")
        return None
    return out.get(n)


def test_h07_csr_accepts_only_whole_requests_for_this_key():
    b, d, pub = with_key()
    good = csr_info(pub)
    empty_name, multi = seq(), seq(tlv(0x31, seq(OID_CN, tlv(0x0C, b"a")) + seq(OID_CN, tlv(0x13, b"b"))), tlv(0x31, seq(OID_CN, tlv(0x16, b"c"))))
    for what, info in (("SAN request", good), ("no attributes", csr_info(pub, attrs=b"")), ("empty subject", csr_info(pub, empty_name)),
                       ("multi-valued subject", csr_info(pub, multi)),
                       ("two extensions", csr_info(pub, attrs=seq(OID_EXT_REQ, tlv(0x31, seq(SAN, ext(OID_KU, b"\3\2\7\x80", True)))))),
                       ("long SAN", csr_info(pub, attrs=seq(OID_EXT_REQ, tlv(0x31, seq(ext(OID_SAN, seq(*(tlv(0x82, b"h%d.example" % i) for i in range(200)))))))))):
        sig = csr(b, info)
        check(sig is not None, f"refused a good request: {what}")
        check(p256_verify(pub, info, sig), f"{what}: signature does not verify")

    other = p256_pub(7)
    cv = b"\x20" * 64 + b"TLS 1.3, server CertificateVerify\0" + bytes(32)
    one = tlv(0x31, seq(SAN))
    bad = {
        "nothing": b"", "one byte": b"\x30", "CertificateVerify content": cv,
        "CertificateVerify content inside an element": seq(cv), "CertificateVerify after a request": good + cv,
        "a name and nothing else": seq(b"\2\1\0", x501("a")), "text": b"CertificationRequestInfo-zero-key-export-test",
        "trailing zero": good + b"\0", "trailing element inside": seq(good[4 if good[1] == 0x82 else 3:], b"\5\0"),
        "another key": csr_info(other), "same x, other y": csr_info(pub[:33] + ((P256_P - int.from_bytes(pub[33:], "big")).to_bytes(32, "big"))),
        "compressed point": csr_info(bytes([2 + (pub[64] & 1)]) + pub[1:33]),
        "version 1": csr_info(pub, version=b"\2\1\1"), "long version": csr_info(pub, version=b"\2\2\0\0"), "no version": csr_info(pub, version=b""),
        "wrong curve": seq(b"\2\1\0", x501("a"), spki(pub, curve=bytes.fromhex("06052b81040022")), tlv(0xA0, b"")),
        "wrong algorithm": seq(b"\2\1\0", x501("a"), spki(pub, alg=bytes.fromhex("06092a864886f70d010101")), tlv(0xA0, b"")),
        "no attributes field": seq(b"\2\1\0", x501("a"), spki(pub)), "two attribute fields": seq(b"\2\1\0", x501("a"), spki(pub), b"\xa0\0\xa0\0"),
        "unknown attribute": csr_info(pub, attrs=seq(bytes.fromhex("06092a864886f70d010907"), tlv(0x31, tlv(0x0C, b"pw")))),
        "attribute twice": csr_info(pub, attrs=seq(OID_EXT_REQ, one) * 2), "two values": csr_info(pub, attrs=seq(OID_EXT_REQ, tlv(0x31, seq(SAN) * 2))),
        "no value": csr_info(pub, attrs=seq(OID_EXT_REQ, tlv(0x31, b""))), "no extension": csr_info(pub, attrs=seq(OID_EXT_REQ, tlv(0x31, seq()))),
        "extension twice": csr_info(pub, attrs=seq(OID_EXT_REQ, tlv(0x31, seq(SAN, SAN)))),
        "extension value is not DER": csr_info(pub, attrs=seq(OID_EXT_REQ, tlv(0x31, seq(ext(OID_SAN, cv))))),
        "critical FALSE": csr_info(pub, attrs=seq(OID_EXT_REQ, tlv(0x31, seq(seq(OID_SAN, b"\1\1\0", tlv(4, seq())))))),
        "junk after the value": csr_info(pub, attrs=seq(OID_EXT_REQ, tlv(0x31, seq(seq(OID_SAN, tlv(4, seq()), b"\5\0"))))),
        "junk in the attribute": csr_info(pub, attrs=seq(OID_EXT_REQ, one, b"\5\0")),
        "name is a string": csr_info(pub, tlv(0x0C, b"x")), "empty SET in the name": csr_info(pub, seq(tlv(0x31, b""))),
        "name value missing": csr_info(pub, seq(tlv(0x31, seq(OID_CN)))), "name value is a number": csr_info(pub, seq(tlv(0x31, seq(OID_CN, b"\2\1\0")))),
        "OID cut in an arc": csr_info(pub, seq(tlv(0x31, seq(b"\6\2\x55\x84", tlv(0x0C, b"a"))))),
        "OID with a padded arc": csr_info(pub, seq(tlv(0x31, seq(b"\6\4\x55\x80\4\3", tlv(0x0C, b"a"))))),
        "4 GiB length": b"\x30\x84\xff\xff\xff\xff" + good[4:], "indefinite length": b"\x30\x80" + good[4:] + b"\0\0",
        "too long to be a request": csr_info(pub, seq(*(tlv(0x31, seq(OID_CN, tlv(0x0C, b"n" * 100))) for _ in range(40)))),
    }
    body = good[4:]
    check(good[:2] == b"\x30\x82" or good[:2] == b"\x30\x81", "layout of the sample")
    hdr = 4 if good[1] == 0x82 else 3
    n = len(good) - hdr
    bad["length with a leading zero"] = b"\x30\x83\0" + n.to_bytes(2, "big") + good[hdr:]
    bad["three-byte form of a short length"] = b"\x30\x82" + n.to_bytes(2, "big") + good[hdr:] if hdr == 3 else b"\x30\x83\0" + n.to_bytes(2, "big") + good[hdr:]
    bad["version length not minimal"] = seq(b"\2\x81\1\0" + good[hdr + 3:])
    for what, info in bad.items():
        check(csr(b, info) is None, f"signed: {what}")
    for i in range(len(good)):
        check(csr(b, good[:i]) is None, f"signed the first {i} bytes of a request")


def test_h07_csr_mutations_never_sign_anything_but_a_request():
    """Whatever a mutated request parses as, it still starts as one and holds this key."""
    b, d, pub = with_key()
    rnd, good, signed = random.Random(7), csr_info(pub), 0
    want = spki(pub)
    # Signing itself is tested above; here a stub that returns 1 keeps the search fast.
    b.uc.mem_write(EFI_LOAD_BASE + b.syms["crypto_p256_sign_der"], struct.pack("<II", 0x52800020, 0xD65F03C0))
    for i in range(6000):
        m = bytearray(good)
        for _ in range(rnd.randrange(1, 4)):
            k = rnd.randrange(5)
            at = rnd.randrange(len(m))
            if k == 0:
                m[at] = rnd.randrange(256)
            elif k == 1:
                m[at] ^= 1 << rnd.randrange(8)
            elif k == 2:
                del m[at:at + rnd.randrange(1, 9)]
            elif k == 3:
                m[at:at] = rnd.randbytes(rnd.randrange(1, 9))
            else:
                m[at] = rnd.choice((0, 1, 0x7F, 0x80, 0x81, 0x82, 0xFF, 0x30, 0xA0))
        m = bytes(m) or b"\0"
        b.reset()
        src = b.buf(len(m), m)
        if b.call("crypto_csr_sign", src.addr, len(m), src.addr) & 0xFFFFFFFF:
            signed += 1
            check(want in m and m[0] == 0x30 and strict_der(m), f"signed {m.hex()}")
        src.intact()
    check(signed > 100, f"only {signed} mutants parsed: the search is not reaching the parser's inside")


def strict_der(x: bytes) -> bool:
    """One element, minimal definite length, constructed content valid all the way down."""
    try:
        def walk(at: int, end: int) -> int:
            tag, n, at = x[at], x[at + 1], at + 2
            if n >= 128:
                k = n - 128
                n = int.from_bytes(x[at:at + k], "big")
                if k == 0 or x[at] == 0 or n < 128:
                    raise ValueError
                at += k
            if at + n > end or tag & 31 == 31:
                raise ValueError
            if tag & 0x20:
                here = at
                while here < at + n:
                    here = walk(here, at + n)
            return at + n
        return walk(0, len(x)) == len(x)
    except (IndexError, ValueError):
        return False


def test_h07_leaf_certificate_must_be_for_this_key():
    b, d, pub = with_key()

    def match(der: bytes) -> bool:
        b.reset()
        src = b.buf(len(der), der)
        r = b.call("crypto_x509_leaf_match", src.addr, len(der)) & 0xFFFFFFFF
        src.intact()
        check(r in (0, 1), "result")
        return r == 1

    key = spki(pub)
    kp, eku = (lambda bits: tlv(0xA3, seq(ext(OID_KU, bits, True), SAN))), (lambda *o: tlv(0xA3, seq(ext(OID_EKU, seq(*o)), SAN)))
    server, client, anyuse = (bytes.fromhex(x) for x in ("06082b06010505070301", "06082b06010505070302", "0604551d2500"))
    rsa = seq(bytes.fromhex("06092a864886f70d01010b"), b"\5\0")
    good = {"typical leaf": leaf(key), "no extensions": leaf(key, b""), "issued by an RSA CA": leaf(key, alg=rsa),
            "digitalSignature and keyAgreement": leaf(key, kp(b"\3\2\3\x88")), "server and client": leaf(key, eku(client, server)),
            "any use": leaf(key, eku(anyuse)), "20-byte serial": leaf(key, serial=b"\2\x14" + b"\x7f" * 20),
            "serial with a sign byte": leaf(key, serial=b"\2\2\0\x80"),
            "generalized time": leaf(key, validity=seq(tlv(0x17, b"260101000000Z"), tlv(0x18, b"20600101000000Z")))}
    for what, der in good.items():
        check(match(der), f"refused: {what}")
    b.call("crypto_p256_build_selfsigned_cert")
    n = struct.unpack("<I", b.peek("ST_TLS_CERT_LEN", 4))[0]
    check(match(b.peek("ST_TLS_CERT_DER", n)), "refused the machine's own certificate")
    other = p256_pub(7)
    whole = leaf(key)
    bad = {
        "another key": leaf(spki(other)), "one bit of the key": leaf(spki(pub[:64] + bytes([pub[64] ^ 1]))),
        "our key only inside an extension": leaf(spki(other), tlv(0xA3, seq(SAN, ext(bytes.fromhex("06032a0304"), key)))),
        "our key only in the subject": leaf(spki(other), extra=tlv(0x82, b"\0" + key)),
        "P-384 curve": leaf(spki(pub, curve=bytes.fromhex("06052b81040022"))), "RSA algorithm": leaf(spki(pub, alg=bytes.fromhex("06092a864886f70d010101"))),
        "Ed25519 key": leaf(seq(seq(bytes.fromhex("06032b6570")), tlv(3, b"\0" + pub[1:33]))),
        "algorithms differ": leaf(key, outer=rsa), "v1": leaf(key, version=b""), "v2": leaf(key, version=b"\xa0\3\2\1\1"),
        "unique identifier": leaf(key, extra=tlv(0x81, b"\0\1")), "negative serial": leaf(key, serial=b"\2\1\x80"),
        "21-byte serial": leaf(key, serial=b"\2\x15" + b"\1" * 21), "padded serial": leaf(key, serial=b"\2\2\0\1"),
        "keyUsage without digitalSignature": leaf(key, kp(b"\3\2\5\x20")), "keyUsage empty": leaf(key, kp(b"\3\1\0")),
        "client only": leaf(key, eku(client)), "empty EKU": leaf(key, eku()), "EKU of junk": leaf(key, eku(server, b"\5\0")),
        "extension twice": leaf(key, tlv(0xA3, seq(SAN, SAN))), "extensions empty": leaf(key, tlv(0xA3, seq())),
        "bad month text": leaf(key, validity=seq(tlv(0x17, b"26O101000000Z"), tlv(0x17, b"360101000000Z"))),
        "one time": leaf(key, validity=seq(tlv(0x17, b"260101000000Z"))), "local time": leaf(key, validity=seq(tlv(0x17, b"2601010000+01"), tlv(0x17, b"360101000000Z"))),
        "trailing byte": whole + b"\0", "two certificates": whole + whole, "nothing": b"",
    }
    for what, der in bad.items():
        check(not match(der), f"accepted: {what}")
    for i in range(0, len(whole)):
        check(not match(whole[:i]), f"accepted the first {i} bytes")

    def listed(raw: bytes, count: int) -> bool:
        b.reset()
        src = b.buf(max(len(raw), 1), raw)
        return b.call("crypto_cert_list_check", src.addr, len(raw), count) & 0xFFFFFFFF == 1

    entry = lambda der, e=b"\0\0": len(der).to_bytes(3, "big") + der + e
    ca = leaf(spki(other))
    check(listed(entry(whole), 1) and listed(entry(whole) + entry(ca), 2), "refused a good chain")
    for what, raw, count in (("leaf second", entry(ca) + entry(whole), 2), ("count too high", entry(whole), 2), ("count too low", entry(whole) + entry(ca), 1),
                             ("no entry", b"", 0), ("entry extensions", entry(whole, b"\0\1x"), 1), ("cut", entry(whole)[:-1], 1), ("tail", entry(whole) + b"\0", 1),
                             ("second entry is junk", entry(whole) + entry(b"junk"), 2), ("second entry is padded", entry(whole) + entry(ca + b"\0"), 2),
                             ("longer than its room", entry(whole) + entry(tlv(0x30, bytes(6000))), 2)):
        check(not listed(raw, count), f"accepted a chain: {what}")


def test_h07_attestation_is_domain_separated_and_bounded():
    b, seed = keys(), data(32, 77)
    exp, pub = b.buf(64), b.buf(32)
    b.call("crypto_ed25519_keypair", b.data(seed), exp.addr, pub.addr)
    named = lambda name, *a: b.rpc("bytes", name, *a)  # noqa: E731
    cv = b"\x20" * 64 + b"TLS 1.3, server CertificateVerify\0" + data(32)
    for m in (b"", b"x", cv, csr_info(p256_pub(5)), data(993), data(1024), data(4096)):
        text = named("attest_msg", m)
        check(text == b"ADAMANT-ATTEST-v1\0" + struct.pack("<I", len(m)) + m, f"not the prefixed message ({len(m)} bytes)")
        sig = named("ed_sign", exp.get(), pub.get(), text)
        check(sig == ed25519_sign(seed, text)[1], f"signature over {len(m)} bytes")
        check(sig != ed25519_sign(seed, m)[1], "signs the bare message")


def test_m11_the_program_signs_like_the_references():
    """Public keys and signatures with keys of the program: over every length around a block, and at both ends of the scalars."""
    b, rnd = keys(), random.Random(18)
    named = lambda name, *a: b.rpc("bytes", name, *a)  # noqa: E731
    for d in (1, 2, P256_N - 1, 1 << 255, (1 << 128) - 1, rnd.randrange(1, P256_N)):
        key, msg = d.to_bytes(32, "big"), rnd.randbytes(d % 200)
        check(named("p256_pub", key) == p256_pub(d), f"public key of {d:x}")
        check(der_rs(named("p256_sign", key, msg)) == rfc6979(d, msg), f"signature with {d:x}")
    for n in (0, 1, 55, 56, 63, 64, 111, 112, 127, 128, 1000, 4096):
        seed, msg = rnd.randbytes(32), rnd.randbytes(n)
        exp = named("ed_expand", seed)
        pub = named("ed_base", exp[:32])
        check((pub, named("ed_sign", exp, pub, msg)) == ed25519_sign(seed, msg), f"Ed25519 over {n} bytes")
    d, msg = rnd.randrange(1, P256_N), rnd.randbytes(3000)
    check(der_rs(named("p256_sign", d.to_bytes(32, "big"), msg)) == rfc6979(d, msg), "a long message")


def test_h07_every_key_is_its_own():
    names, seen = ("ST_CAP_KEY", "ST_ATT_EXP", "ST_ATT_PUB", "ST_TLS_P256_PRIV", "ST_SEAL_KMAC", "ST_SEAL_KENC", "ST_SEAL_KAUD"), set()
    for _ in range(2):
        m = Machine()
        found = [m.state_bytes(n, 32) for n in names]
        check(all(map(any, found)) and not seen & set(found), "a key is missing or shared")
        seen |= set(found)
        check(len(seen) % len(names) == 0, "two keys are the same")
        d = int.from_bytes(m.state_bytes("ST_TLS_P256_PRIV", 32), "big")
        check(0 < d < P256_N and p256_pub(d) == m.state_bytes("ST_TLS_P256_PUB", 65), "TLS key pair")
        check(hashlib.sha256(spki(p256_pub(d))).hexdigest() in m.uart, "SPKI pin on the console")
        stack = bytes(m.sim.cpu.mem_read(WS_ALLOC_BASE + EQU["WS_STACK_TOP"] - 0x4000, 0x4000))
        check(not any(v in stack for v in found), "a key is still on the stack")
        n = struct.unpack("<I", m.state_bytes("ST_TLS_CERT_LEN", 4))[0]
        r = subprocess.run(["openssl", "x509", "-inform", "DER", "-noout", "-text"], input=m.state_bytes("ST_TLS_CERT_DER", n), capture_output=True)
        check(r.returncode == 0 and b"ecdsa-with-SHA256" in r.stdout, r.stderr.decode())
