// Replay recorded ARM64 exchanges on the wasm build and compare bytes: replay.mjs MODULE.wasm OUT_DIR RECORD.json...
//
// The root key, the boot keys, the clock and the image digest of the recording are loaded first. Then every response, the state fields
// listed in record_arm64.py, the file and KV extents, both volumes and the drafts after every request must match, except:
//   * the scheduler slot (bits 16-19 of the status word), which follows the ARM64 network loop;
//   * smp_cores, mmu_wx_active and the PTE counters, which describe hardware;
//   * P-256 signatures: ARM64 mixes its generator into the nonce, so both are verified instead;
//   * the sealed block, which starts with a random salt, and the digest and MAC that cover it: where an answer shows the
//     digest, each build has to show that of its own live volume.
// At the end every bank on both disks must match in the same way. The disk of the port is written to OUT_DIR, where check.py
// lets tools/cow_format.py verify and unseal the banks of both builds.
//   * differences listed in KNOWN, counted separately.
import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { Os } from './host.mjs';
const [, , wasm, dir, ...files] = process.argv;
const bin = s => new Uint8Array(Buffer.from(s, 'base64')), lat = b => Buffer.from(b).toString('latin1');
const total = { scenarios: 0, exchanges: 0, unanswered: 0, different: 0, signatures: 0, known: {}, fields: 0, volumes: 0, banks: 0 };
const HW = [[/(\\?"(?:smp_cores|mmu_ptes_verified)\\?":)\d+/g, '$1N'], [/(\\?"mmu_wx_active\\?":)(true|false)/g, '$1N'], [/(\nadamant_mmu\w* )\d+/g, '$1N']];
const HEAD = /^HEAD \/(metrics|_adamant\/|_baifai\/)/;
const KNOWN = {};
const SLOT = ~(15n << 16n);

function norm(b, req, root) {
  b = Uint8Array.from(b);
  const acp = lat(b).indexOf('\r\n\r\nADMNTACP');
  if (acp >= 0) {
    b[acp + 22] &= 0xf0;
    if (Buffer.compare(b.subarray(acp + 36, acp + 68), root) === 0) b.fill(82, acp + 36, acp + 68);
  }
  let s = lat(b).replaceAll(Buffer.from(root).toString('hex'), 'ROOT OF THE LIVE VOLUME'), t = s;
  for (const [re, to] of HW) t = t.replace(re, to);
  return t !== s || HEAD.test(req) ? t.replace(/Content-Length: \d+/, 'Content-Length: N') : t;
}
function signed(resp, req) {
  try {
    const body = s => s.slice(s.indexOf('\r\n\r\n') + 4), t = JSON.parse(JSON.parse(body(resp)).result.content[0].text);
    const pub = Object.values(t).find(v => /^04[0-9a-f]{128}$/.test(v)), q = Buffer.from(pub, 'hex');
    const key = crypto.createPublicKey({ format: 'jwk', key: { kty: 'EC', crv: 'P-256', x: q.subarray(1, 33).toString('base64url'), y: q.subarray(33).toString('base64url') } });
    return crypto.verify('sha256', Buffer.from(JSON.parse(body(req)).params.arguments.data_hex, 'hex'), key, Buffer.from(t.signature_der, 'hex')) && pub;
  } catch { return false; }
}
function extents(v) {
  const d = new DataView(v.buffer, v.byteOffset), out = [];
  for (const [base, stride, slots, len] of [[256, 192, 128, 24], [24832, 256, 64, 16]])
    for (let p = base; p < base + stride * slots; p += stride)
      if (d.getUint32(p, true)) out.push([lat(v.slice(p + 32, p + 32 + d.getUint32(p + len, true))), d.getUint32(p + 8, true), d.getUint32(p + 12, true)]);
  return out;
}
const HDR = 80;   // of the packed state, see pack in hal.bfc
function parts(os) {
  const s = os.bytes(), d = new DataView(s.buffer); let at = HDR;
  return Array.from({ length: 18 }, (_, i) => { const n = d.getUint32(8 + 4 * i, true); at += n; return s.slice(at - n, at); });
}
// The port has the live volume and the drafts. The staged volume of ARM64 is what a commit starts from: the live one, in which the
// call and fault counters of the services have not moved. A volume without drafts is not kept in the port.
const NAMES = ['live', 'staged', 'drafts'];
function volumes(os) {
  const [, live, drafts] = parts(os), staged = Uint8Array.from(live);
  for (let i = 0; i < 16; i++) staged.fill(0, 41224 + 256 * i, 41236 + 256 * i);
  return [live, staged, drafts.length ? drafts : new Uint8Array(0xf100)];
}
// Without what follows from the random salt: digest, MAC and sealed block.
const plain = v => { v = Uint8Array.from(v); v.fill(0, 0x80, 0xa0); v.fill(0, 0xe0, 0x100); v.fill(0, 0xeb00, 0xebc0); return v.slice(0, 0xf100 + new DataView(v.buffer).getUint32(16, true)); };
let diverged;
const fail = (file, n, what, want, got) => {
  total.different++;
  if (diverged) return; // later differences follow from the first one
  diverged = true;
  let i = 0; while (i < want.length && want[i] === got[i]) i++;
  console.log(`${file} #${n} ${what} at ${i}\n   arm64 ${JSON.stringify(want.slice(Math.max(0, i - 60), i + 130))}\n   wasm  ${JSON.stringify(got.slice(Math.max(0, i - 60), i + 130))}`);
};
function fields(os, want, file, n, what, x21) {
  const s = os.bytes(), bad = [];
  for (const [off, v] of Object.entries(want)) {
    const w = Buffer.from(v, 'base64'), g = Buffer.from(s.subarray(HDR + Number(off), HDR + Number(off) + w.length));
    total.fields++;
    if (w.compare(g)) bad.push(`${off}: arm64 ${w.toString('hex')} wasm ${g.toString('hex')}`);
  }
  if ((BigInt.asUintN(64, BigInt(x21)) & SLOT) !== (BigInt.asUintN(64, os.reg(0)) & SLOT)) bad.push(`x21: arm64 ${BigInt.asUintN(64, BigInt(x21)).toString(16)} wasm ${BigInt.asUintN(64, os.reg(0)).toString(16)}`);
  if (bad.length) fail(file, n, what + ' (state fields)', bad.join('; '), '');
}
for (const f of files) {
  const R = JSON.parse(fs.readFileSync(f)), file = path.basename(f, '.json'), os = new Os(wasm);
  diverged = false; total.scenarios++;
  const nv = Buffer.concat([Buffer.from(R.root, 'base64'), Buffer.alloc(40)]);
  os.boot(new Uint8Array(0), new Uint8Array(48).fill(7), R.iid, BigInt(R.tick), nv, bin(R.image));
  const s = os.bytes();
  for (const [off, v] of Object.entries(R.load)) s.set(bin(v), HDR + Number(off));
  R.handlers.forEach((h, i) => s.set(Buffer.from(h, 'hex'), HDR + 1296 + 32 * i));
  new DataView(s.buffer).setBigUint64(HDR, BigInt.asUintN(64, BigInt(R.x21)), true);
  os.load(s);
  // The new instance as ARM64 has it. The volume of the first commit differs in the salt and in what it seals.
  const live = lat(plain(volumes(os)[0])), arm = lat(plain(bin(R.live)));
  if (live !== arm) fail(file, 0, 'volume after boot', arm, live);
  fields(os, R.same, file, 0, 'after boot', R.x21);
  R.ex.forEach((e, k) => {
    const req = lat(bin(e.req)), head = req.split('\r\n')[0].slice(0, 70) + (req.match(/"name": ?"\w+", "arguments": .{0,90}/)?.[0] ?? '');
    total.exchanges++;
    if (e.resp === '') { total.unanswered++; return; }   // the machine waits for the rest of this request
    if (Object.keys(e.poke).length) { const s = os.bytes(); for (const [off, v] of Object.entries(e.poke)) s.set(bin(v), HDR + Number(off)); os.load(s); }
    let got; try { got = os.handle(bin(e.req), BigInt(e.tick), BigInt(e.tls)); } catch (x) { return fail(file, k + 1, head, 'no trap', x.message); }
    const vols = volumes(os), a = norm(bin(e.resp), req, bin(e.root)), b = norm(got, req, vols[0].subarray(0x80, 0xa0));
    if (a !== b) {
      const pub = /"sign_p256/.test(req) && signed(a, req), why = Object.keys(KNOWN).find(n => KNOWN[n](req, a, b));
      if (pub && pub === signed(b, req)) total.signatures++;
      else if (why) total.known[why] = (total.known[why] ?? 0) + 1;
      else fail(file, k + 1, head, a, b);
    }
    fields(os, e.same, file, k + 1, head, e.x21);
    vols.forEach((v, i) => { const x = JSON.stringify(e.ext[i]), y = JSON.stringify(extents(v)); if (x !== y) fail(file, k + 1, `${head} (${NAMES[i]} extents)`, x, y); else if (e.vol[i] !== crypto.createHash('sha256').update(plain(v)).digest('hex')) fail(file, k + 1, `${head} (${NAMES[i]} volume)`, e.vol[i], ''); });
  });
  volumes(os).forEach((v, i) => {
    const w = bin(R.end[i]), a = lat(plain(w)), b = lat(plain(v));
    total.volumes++;
    if (a !== b) fail(file, R.ex.length, NAMES[i] + ' volume bytes', a, b);
  });
  const disk = parts(os).slice(7, 17);
  if (disk.filter(b => b.length).length !== Object.keys(R.banks).length) fail(file, R.ex.length, 'banks in use', Object.keys(R.banks).join(), disk.map(b => b.length).join());
  for (const [bank, v] of Object.entries(R.banks)) {
    // A snapshot holds no salt: digest and MAC have to be the same too.
    const g = disk[bank < 16 ? bank - 1 : bank - 14], see = bank < 16 ? plain : v => v.slice(0, g.length), a = lat(see(bin(v))), b = lat(see(g));
    total.banks++;
    if (a !== b) fail(file, R.ex.length, `bank ${bank} on the disk`, a, b);
  }
  fs.writeFileSync(path.join(dir, file + '.wasm.disk'), os.disk());
}
console.log(JSON.stringify(total));
process.exit(total.different ? 1 : 0);
