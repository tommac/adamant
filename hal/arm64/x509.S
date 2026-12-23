// What the two signing keys may sign, and which certificates the machine will serve.
//
// The TLS P-256 key signs exactly three things: a CertificateVerify (tls13.S), its own self-signed certificate
// (p256.S), and a PKCS#10 CertificationRequestInfo that crypto_csr_sign has parsed to the last byte. The attestation
// key signs only crypto_attest_sign's prefixed messages. No request reaches either key any other way.

.equ CSR_INFO_MAX,          4096
.equ ATTEST_MSG_MAX,        4096
.equ SPKI_P256_LEN,         91              // 26-byte header || 04 || x || y

// --- Strict DER reader ---
// One element at x0, which must end at or before x1. w2 = expected tag, 0 = any.
// Returns w3 = 1 with x0 = content, x1 = end of content (= the next element) and w2 = tag; w3 = 0 for a wrong tag, a
// multi-byte tag, an indefinite, over-long or non-minimal length (at most 65535), or an element that does not fit.
der_next:
    mov  w3, #0
    sub  x9, x1, x0
    cmp  x9, #2
    b.lt 9f
    ldrb w10, [x0], #1
    and  w11, w10, #31
    cmp  w11, #31
    b.eq 9f
    cbz  w2, 1f
    cmp  w2, w10
    b.ne 9f
1:  ldrb w11, [x0], #1
    sub  x9, x9, #2             // bytes after a short header
    tbz  w11, #7, 4f
    cmp  w11, #0x82
    b.hi 9f
    b.eq 2f
    cmp  w11, #0x81
    b.ne 9f
    subs x9, x9, #1
    b.lt 9f
    ldrb w11, [x0], #1
    cmp  w11, #128              // shorter form exists
    b.lo 9f
    b    4f
2:  subs x9, x9, #2
    b.lt 9f
    ldrb w11, [x0], #1
    ldrb w12, [x0], #1
    orr  w11, w12, w11, lsl #8
    cmp  w11, #256
    b.lo 9f
4:  cmp  x11, x9
    b.hi 9f
    add  x1, x0, x11
    mov  w2, w10
    mov  w3, #1
9:  ret

// One OBJECT IDENTIFIER at x0 (limit x1): non-empty, last arc complete, no padded arc. Returns as der_next.
der_oid:
    stp  x29, x30, [sp, #-16]!
    mov  w2, #0x06
    bl   der_next
    cbz  w3, 9f
    cmp  x0, x1
    b.eq 8f
    ldurb w9, [x1, #-1]
    tbnz w9, #7, 8f
    mov  x10, x0
    mov  w11, #0                // previous byte's continuation bit
1:  ldrb w9, [x10], #1
    cbnz w11, 2f
    cmp  w9, #0x80
    b.eq 8f
2:  and  w11, w9, #0x80
    cmp  x10, x1
    b.lo 1b
    b    9f
8:  mov  w3, #0
9:  ldp  x29, x30, [sp], #16
    ret

// AlgorithmIdentifier at x0 (limit x1): SEQUENCE { OID, at most one parameter element }. Returns as der_next.
der_algorithm:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  w2, #0x30
    bl   der_next
    cbz  w3, 9f
    mov  x22, x0
    mov  x23, x1
    bl   der_oid
    cbz  w3, 9f
    cmp  x1, x23
    b.eq 8f
    mov  x0, x1
    mov  x1, x23
    mov  w2, #0
    bl   der_next
    cbz  w3, 9f
    cmp  x1, x23
    cset w3, eq
8:  mov  x0, x22
    mov  x1, x23
9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Name at x0 (limit x1): SEQUENCE OF non-empty SET OF SEQUENCE { OID, one string }. Returns as der_next.
der_name:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  w2, #0x30
    bl   der_next
    cbz  w3, 9f
    mov  x22, x1                // end of the Name
    mov  x24, x0                // cursor over the SETs
1:  cmp  x24, x22
    b.eq 7f
    mov  x0, x24
    mov  x1, x22
    mov  w2, #0x31
    bl   der_next
    cbz  w3, 9f
    cmp  x0, x1
    b.eq 8f
    mov  x24, x1
    mov  x23, x0                // cursor over the attributes of this SET
2:  mov  x0, x23
    mov  x1, x24
    mov  w2, #0x30
    bl   der_next
    cbz  w3, 9f
    mov  x23, x1
    bl   der_oid
    cbz  w3, 9f
    mov  x0, x1
    mov  x1, x23
    mov  w2, #0
    bl   der_next
    cbz  w3, 9f
    cmp  x1, x23
    b.ne 8f
    // UTF8String, PrintableString, TeletexString, IA5String, UniversalString, BMPString
    cmp  w2, #0x1e
    b.hi 8f
    movz w9, #0x1000            // bit 12
    movk w9, #0x5058, lsl #16   // bits 19, 20, 22, 28, 30
    lsr  w9, w9, w2
    tbz  w9, #0, 8f
    cmp  x23, x24
    b.lo 2b
    b    1b
7:  mov  x1, x22
    mov  w3, #1
    b    9f
8:  mov  w3, #0
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Extensions at x0 (limit x1): non-empty SEQUENCE OF SEQUENCE { OID, [BOOLEAN TRUE], OCTET STRING holding one element },
// no OID twice. keyUsage must allow digitalSignature and extendedKeyUsage must allow serverAuth or any use, if present.
// Returns as der_next.
der_extensions:
    sub  sp, sp, #96
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    // [sp + 64] value, [sp + 72] end of value
    mov  w2, #0x30
    bl   der_next
    cbz  w3, 9f
    cmp  x0, x1
    b.eq 8f
    mov  x22, x0                // first extension
    mov  x23, x1                // end of the list
    mov  x24, x0                // cursor
1:  mov  x0, x24
    mov  x1, x23
    mov  w2, #0x30
    bl   der_next
    cbz  w3, 9f
    mov  x25, x1                // end of this extension
    bl   der_oid
    cbz  w3, 9f
    mov  x26, x0                // OID
    sub  x27, x1, x0            // its length
    mov  x0, x1
    mov  x1, x25
    mov  w2, #0
    bl   der_next
    cbz  w3, 9f
    cmp  w2, #0x01
    b.ne 2f
    sub  x9, x1, x0             // critical: DEFAULT FALSE is never encoded, TRUE is FF
    cmp  x9, #1
    b.ne 8f
    ldrb w9, [x0]
    cmp  w9, #0xff
    b.ne 8f
    mov  x0, x1
    mov  x1, x25
    mov  w2, #0
    bl   der_next
    cbz  w3, 9f
2:  cmp  w2, #0x04
    b.ne 8f
    cmp  x1, x25
    b.ne 8f
    mov  w2, #0                 // the value is one whole element
    bl   der_next
    cbz  w3, 9f
    cmp  x1, x25
    b.ne 8f
    stp  x0, x1, [sp, #64]
    str  w2, [sp, #80]

    // Same OID earlier in the list?
    mov  x10, x22
3:  cmp  x10, x24
    b.hs 4f
    mov  x0, x10
    mov  x1, x23
    mov  w2, #0x30
    bl   der_next
    str  x1, [sp, #88]
    bl   der_oid
    sub  x9, x1, x0
    cmp  x9, x27
    b.ne 31f
    mov  x1, x26
    mov  x2, x27
    bl   mem_eq
    cbnz w0, 8f
31: ldr  x10, [sp, #88]
    b    3b

4:  cmp  x27, #3
    b.ne 6f
    ldrb w9, [x26, #0]
    ldrb w10, [x26, #1]
    ldrb w11, [x26, #2]
    cmp  w9, #0x55
    b.ne 6f
    cmp  w10, #0x1d
    b.ne 6f
    ldp  x0, x1, [sp, #64]
    ldr  w2, [sp, #80]
    cmp  w11, #0x0f
    b.ne 5f
    // keyUsage: BIT STRING, unused bits 0..7, digitalSignature is the first bit
    cmp  w2, #0x03
    b.ne 8f
    sub  x9, x1, x0
    cmp  x9, #2
    b.lo 8f
    ldrb w9, [x0, #0]
    cmp  w9, #7
    b.hi 8f
    ldrb w9, [x0, #1]
    tbz  w9, #7, 8f
    b    6f
5:  cmp  w11, #0x25
    b.ne 6f
    // extendedKeyUsage: SEQUENCE OF OID
    cmp  w2, #0x30
    b.ne 8f
51: ldp  x0, x1, [sp, #64]
    cmp  x0, x1
    b.eq 8f                     // nothing in the list allows a TLS server
    bl   der_oid
    cbz  w3, 9f
    str  x1, [sp, #64]
    sub  x9, x1, x0
    addr x1, tbl_oid_server_auth
    mov  x2, #8
    cmp  x9, #8
    b.eq 52f
    addr x1, tbl_oid_any_eku
    mov  x2, #4
    cmp  x9, #4
    b.ne 51b
52: bl   mem_eq
    cbz  w0, 51b
53: ldp  x0, x1, [sp, #64]      // the rest of the list must parse too
    cmp  x0, x1
    b.eq 6f
    bl   der_oid
    cbz  w3, 9f
    str  x1, [sp, #64]
    b    53b

6:  mov  x24, x25
    cmp  x24, x23
    b.lo 1b
    mov  x0, x22
    mov  x1, x23
    mov  w3, #1
    b    9f
8:  mov  w3, #0
9:  ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #96
    ret

// w0 = 1 when x0[0..x2) equals x1[0..x2). For public data only.
mem_eq:
    mov  x9, #0
1:  cmp  x9, x2
    b.eq 2f
    ldrb w10, [x0, x9]
    ldrb w11, [x1, x9]
    add  x9, x9, #1
    cmp  w10, w11
    b.eq 1b
    mov  w0, #0
    ret
2:  mov  w0, #1
    ret

// SubjectPublicKeyInfo at x0 (limit x1) must be this machine's TLS key, byte for byte: id-ecPublicKey, prime256v1,
// uncompressed point. Returns w3 = 1 and x1 = its end, or w3 = 0.
der_own_spki:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  x22, x0
    mov  w3, #0
    sub  x9, x1, x0
    cmp  x9, #SPKI_P256_LEN
    b.lt 9f
    addr x1, tbl_spki_p256_hdr
    mov  x2, #26
    bl   mem_eq
    mov  w3, w0
    cbz  w3, 9f
    add  x0, x22, #26
    mov  x1, #ST_TLS_P256_PUB
    add  x1, x19, x1
    mov  x2, #65
    bl   mem_eq
    mov  w3, w0
    add  x1, x22, #SPKI_P256_LEN
9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// --- CSR ---
// x0 = CertificationRequestInfo DER, x1 = length, x2 = signature out (at most 72 bytes). Returns w0 = length of the DER
// ECDSA signature, or 0 with nothing written unless the input is, to the last byte, SEQUENCE { INTEGER 0, Name, our own
// SubjectPublicKeyInfo, [0] { } or [0] { one extensionRequest } }. A CertificateVerify starts with 0x20 and a
// TBSCertificate with [0] or a serial number followed by an algorithm, so neither can pass.
crypto_csr_sign:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    str  x26, [sp, #48]
    mov  x22, x0
    mov  x23, x1
    mov  x24, x2
    cmp  x1, #CSR_INFO_MAX
    b.hi 8f
    add  x26, x22, x23          // end of input
    mov  x1, x26
    mov  w2, #0x30
    bl   der_next
    cbz  w3, 8f
    cmp  x1, x26
    b.ne 8f
    // version 0
    mov  w2, #0x02
    bl   der_next
    cbz  w3, 8f
    sub  x9, x1, x0
    cmp  x9, #1
    b.ne 8f
    ldrb w9, [x0]
    cbnz w9, 8f
    mov  x0, x1
    mov  x1, x26
    bl   der_name
    cbz  w3, 8f
    mov  x0, x1
    mov  x1, x26
    bl   der_own_spki
    cbz  w3, 8f
    mov  x0, x1
    mov  x1, x26
    mov  w2, #0xa0
    bl   der_next
    cbz  w3, 8f
    cmp  x1, x26
    b.ne 8f
    cmp  x0, x1
    b.eq 1f
    // Attribute { extensionRequest, SET { Extensions } }, once
    mov  w2, #0x30
    bl   der_next
    cbz  w3, 8f
    cmp  x1, x26
    b.ne 8f
    bl   der_oid
    cbz  w3, 8f
    mov  x25, x1
    sub  x9, x1, x0
    cmp  x9, #9
    b.ne 8f
    addr x1, tbl_oid_ext_request
    mov  x2, #9
    bl   mem_eq
    cbz  w0, 8f
    mov  x0, x25
    mov  x1, x26
    mov  w2, #0x31
    bl   der_next
    cbz  w3, 8f
    cmp  x1, x26
    b.ne 8f
    bl   der_extensions
    cbz  w3, 8f
    cmp  x1, x26
    b.ne 8f
1:  mov  x0, #ST_TLS_P256_PRIV
    add  x0, x19, x0
    mov  x1, x22
    mov  x2, x23
    mov  x3, x24
    bl   crypto_p256_sign_der
    b    9f
8:  mov  w0, #0
9:  ldr  x26, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// --- Certificates ---
// Time at x0 (limit x1): UTCTime YYMMDDHHMMSSZ or GeneralizedTime YYYYMMDDHHMMSSZ. Returns as der_next.
der_time:
    stp  x29, x30, [sp, #-16]!
    mov  w2, #0
    bl   der_next
    cbz  w3, 9f
    sub  x9, x1, x0
    cmp  w2, #0x17
    mov  w10, #13
    b.eq 1f
    cmp  w2, #0x18
    mov  w10, #15
    b.ne 8f
1:  cmp  x9, x10
    b.ne 8f
    ldurb w9, [x1, #-1]
    cmp  w9, #'Z'
    b.ne 8f
    sub  x10, x1, #1
    mov  x11, x0
2:  ldrb w9, [x11], #1
    sub  w9, w9, #'0'
    cmp  w9, #9
    b.hi 8f
    cmp  x11, x10
    b.lo 2b
    b    9f
8:  mov  w3, #0
9:  ldp  x29, x30, [sp], #16
    ret

// x0 = certificate DER, x1 = length. Returns w0 = 1 only for one whole, strictly parsed X.509 v3 certificate whose key
// is this machine's TLS key and whose keyUsage and extendedKeyUsage, where present, allow a TLS server. The issuer's
// signature is the client's to check.
crypto_x509_leaf_match:
    stp  x29, x30, [sp, #-80]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    add  x22, x0, x1            // end of input
    mov  x1, x22
    mov  w2, #0x30
    bl   der_next
    cbz  w3, 8f
    cmp  x1, x22
    b.ne 8f
    mov  w2, #0x30              // TBSCertificate
    bl   der_next
    cbz  w3, 8f
    mov  x23, x0
    mov  x24, x1

    // signatureAlgorithm, signatureValue
    mov  x0, x1
    mov  x1, x22
    mov  x25, x0
    bl   der_algorithm
    cbz  w3, 8f
    sub  x26, x1, x25           // its encoding, compared with the inner copy below
    mov  x0, x1
    mov  x1, x22
    mov  w2, #0x03
    bl   der_next
    cbz  w3, 8f
    cmp  x1, x22
    b.ne 8f
    sub  x9, x1, x0
    cmp  x9, #2
    b.lo 8f
    ldrb w9, [x0]               // no unused bits
    cbnz w9, 8f

    // [0] { INTEGER 2 }
    mov  x0, x23
    mov  x1, x24
    mov  w2, #0xa0
    bl   der_next
    cbz  w3, 8f
    mov  x27, x1
    mov  w2, #0x02
    bl   der_next
    cbz  w3, 8f
    cmp  x1, x27
    b.ne 8f
    sub  x9, x1, x0
    cmp  x9, #1
    b.ne 8f
    ldrb w9, [x0]
    cmp  w9, #2
    b.ne 8f

    // serialNumber: 1..20 bytes, minimal, not negative
    mov  x0, x1
    mov  x1, x24
    mov  w2, #0x02
    bl   der_next
    cbz  w3, 8f
    sub  x9, x1, x0
    sub  x10, x9, #1
    cmp  x10, #19
    b.hi 8f
    ldrb w10, [x0]
    tbnz w10, #7, 8f
    cbnz w10, 1f
    cmp  x9, #1
    b.eq 1f
    ldrb w10, [x0, #1]
    tbz  w10, #7, 8f

1:  mov  x27, x1                // inner signature algorithm == outer
    mov  x0, x1
    mov  x1, x24
    bl   der_algorithm
    cbz  w3, 8f
    str  x1, [sp, #64]
    sub  x9, x1, x27
    cmp  x9, x26
    b.ne 8f
    mov  x0, x27
    mov  x1, x25
    mov  x2, x26
    bl   mem_eq
    cbz  w0, 8f

    ldr  x0, [sp, #64]          // issuer
    mov  x1, x24
    bl   der_name
    cbz  w3, 8f
    mov  x0, x1                 // validity
    mov  x1, x24
    mov  w2, #0x30
    bl   der_next
    cbz  w3, 8f
    mov  x27, x1
    bl   der_time
    cbz  w3, 8f
    mov  x0, x1
    mov  x1, x27
    bl   der_time
    cbz  w3, 8f
    cmp  x1, x27
    b.ne 8f
    mov  x0, x1                 // subject
    mov  x1, x24
    bl   der_name
    cbz  w3, 8f
    mov  x0, x1
    mov  x1, x24
    bl   der_own_spki
    cbz  w3, 8f

    cmp  x1, x24                // [3] { Extensions }, optional; the unique identifiers of v2 are refused
    b.eq 7f
    mov  x0, x1
    mov  x1, x24
    mov  w2, #0xa3
    bl   der_next
    cbz  w3, 8f
    cmp  x1, x24
    b.ne 8f
    bl   der_extensions
    cbz  w3, 8f
    cmp  x1, x24
    b.ne 8f
7:  mov  w0, #1
    b    9f
8:  mov  w0, #0
9:  ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #80
    ret

// x0 = RFC 8446 certificate_list (u24 length || DER || u16 extensions, per entry), w1 = its length, w2 = entries.
// Returns w0 = 1 when it fits ST_TLS_CERT_LIST, holds exactly w2 entries, each one whole SEQUENCE without entry
// extensions, and starts with a certificate crypto_x509_leaf_match accepts.
crypto_cert_list_check:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    uxtw x9, w1
    add  x23, x0, x9
    mov  w24, w2
    mov  w25, #0
    mov  w9, #COW_TLS_MAX_LIST
    cmp  w1, w9
    b.hi 8f
    cbz  w2, 8f
1:  sub  x9, x23, x22
    cmp  x9, #5
    b.lt 8f
    ldrb w10, [x22, #0]
    cbnz w10, 8f
    ldrb w10, [x22, #1]
    ldrb w11, [x22, #2]
    orr  w10, w11, w10, lsl #8
    sub  x9, x9, #5
    cmp  x10, x9
    b.hi 8f
    add  x0, x22, #3
    add  x22, x0, x10           // the entry's extensions
    ldrb w11, [x22], #1
    ldrb w12, [x22], #1
    orr  w11, w11, w12
    cbnz w11, 8f
    cbnz w25, 2f
    mov  x1, x10
    bl   crypto_x509_leaf_match
    cbz  w0, 8f
    b    3f
2:  sub  x1, x22, #2
    mov  w2, #0x30
    bl   der_next
    cbz  w3, 8f
    sub  x9, x22, #2
    cmp  x1, x9
    b.ne 8f
3:  add  w25, w25, #1
    cmp  x22, x23
    b.lo 1b
    cmp  w25, w24
    cset w0, eq
    b    9f
8:  mov  w0, #0
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// x0 = out32: SHA-256 of the TLS key's DER SubjectPublicKeyInfo, the value HPKP-style pins use.
crypto_spki_sha256:
    sub  sp, sp, #128
    stp  x29, x30, [sp, #0]
    str  x22, [sp, #16]
    mov  x22, x0
    add  x0, sp, #32
    addr x1, tbl_spki_p256_hdr
    mov  x2, #26
    bl   mem_copy_bytes
    add  x0, sp, #(32 + 26)
    mov  x1, #ST_TLS_P256_PUB
    add  x1, x19, x1
    mov  x2, #65
    bl   mem_copy_bytes
    add  x0, sp, #32
    mov  x1, #SPKI_P256_LEN
    mov  x2, x22
    bl   crypto_sha256
    ldr  x22, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #128
    ret

// --- Attestation ---
// Ed25519 over "ADAMANT-ATTEST-v1" || 00 || u32le(length) || message with the attestation key, which signs nothing else.
// x0 = message, x1 = length (at most ATTEST_MSG_MAX), x2 = signature out (64 bytes). Returns x0 = 1, or 0 when refused.
crypto_attest_sign:
    cmp  x1, #ATTEST_MSG_MAX
    b.hi 8f
    sub  sp, sp, #48
    stp  x29, x30, [sp, #0]
    mov  x4, x0
    mov  x5, x1
    mov  x6, x2
    addr x9, str_attest_domain
    ldp  x10, x11, [x9]
    stp  x10, x11, [sp, #16]
    ldrh w10, [x9, #16]
    strh w10, [sp, #32]
    stur w1, [sp, #34]
    mov  x0, #ST_ATT_EXP
    add  x0, x19, x0
    mov  x1, #ST_ATT_PUB
    add  x1, x19, x1
    add  x2, sp, #16
    mov  x3, #22
    bl   ed25519_sign_parts
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #48
    mov  x0, #1
    ret
8:  mov  x0, #0
    ret

.section .rodata.boot,"a"
.balign 8
str_attest_domain:
    .asciz "ADAMANT-ATTEST-v1"
tbl_spki_p256_hdr:              // SEQUENCE { SEQUENCE { id-ecPublicKey, prime256v1 }, BIT STRING, 0 unused bits
    .byte 0x30,0x59,0x30,0x13,0x06,0x07,0x2a,0x86,0x48,0xce,0x3d,0x02,0x01
    .byte 0x06,0x08,0x2a,0x86,0x48,0xce,0x3d,0x03,0x01,0x07,0x03,0x42,0x00
tbl_oid_ext_request:            // 1.2.840.113549.1.9.14
    .byte 0x2a,0x86,0x48,0x86,0xf7,0x0d,0x01,0x09,0x0e
tbl_oid_server_auth:            // 1.3.6.1.5.5.7.3.1
    .byte 0x2b,0x06,0x01,0x05,0x05,0x07,0x03,0x01
tbl_oid_any_eku:                // 2.5.29.37.0
    .byte 0x55,0x1d,0x25,0x00
.section .text.boot,"ax"
