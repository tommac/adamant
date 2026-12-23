// Minimal Node host for the module, equivalent to the byte handling in loader.html.
import fs from 'node:fs';
const PTR = 0x7fffffffn, LEN = 0xffffffffn;
export class Os {
  constructor(path) { this.ex = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(path)), {}).exports; }
  span(h) { h = BigInt.asUintN(64, h); return [Number(h >> 32n & PTR), Number(h & LEN)]; }
  get(h) { const [p, n] = this.span(h); return new Uint8Array(this.ex.memory.buffer).slice(p, p + n); }
  put(b) {
    if (typeof b === 'string') b = new TextEncoder().encode(b);
    const h = this.ex.rt_alloc_bytes(BigInt(b.length));
    new Uint8Array(this.ex.memory.buffer).set(b, this.span(h)[0]);
    return h;
  }
  boot(disk, seed, iid, now = 0n) { this.state = this.ex.rt_compact(this.ex.os_boot(this.put(disk), this.put(seed), this.put(iid), now)); }
  handle(req, now = 0n) {
    const [p, n] = this.span(this.ex.os_handle(this.state, this.put(req), 0n, now));
    const size = new DataView(this.ex.memory.buffer).getUint32(p, true);
    const resp = new Uint8Array(this.ex.memory.buffer).slice(p + 4 + size, p + n);
    this.state = this.ex.rt_compact(BigInt(p + 4) << 32n | BigInt(size));
    return resp;
  }
  bytes() { return this.get(this.state); }
  load(b) { this.state = this.ex.rt_compact(this.put(b)); }
}
