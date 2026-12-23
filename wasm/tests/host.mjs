// Minimal Node host for the module, equivalent to the byte handling in loader.html.
import fs from 'node:fs';
import { createHash, randomBytes } from 'node:crypto';
const PTR = 0x7fffffffn, LEN = 0xffffffffn;
export const TLS = 1n, FULL = 2n;   // flags of os_handle: trusted channel, storage writes fail
export class Os {
  constructor(path) {
    const code = fs.readFileSync(path);
    this.image = createHash('sha256').update(code).digest();
    this.ex = new WebAssembly.Instance(new WebAssembly.Module(code), {}).exports;
  }
  span(h) { h = BigInt.asUintN(64, h); return [Number(h >> 32n & PTR), Number(h & LEN)]; }
  get(h) { const [p, n] = this.span(h); return new Uint8Array(this.ex.memory.buffer).slice(p, p + n); }
  put(b) {
    if (typeof b === 'string') b = new TextEncoder().encode(b);
    const h = this.ex.rt_alloc_bytes(BigInt(b.length));
    new Uint8Array(this.ex.memory.buffer).set(b, this.span(h)[0]);
    return h;
  }
  boot(disk, seed, iid, now = 0n, nvram = new Uint8Array(0), image = this.image) {
    this.state = this.ex.rt_compact(this.ex.os_boot(this.put(disk), this.put(seed), this.put(iid), now, this.put(nvram), this.put(image)));
  }
  handle(req, now = 0n, flags = TLS) {
    const [p, n] = this.span(this.ex.os_handle(this.state, this.put(req), flags, now));
    const size = new DataView(this.ex.memory.buffer).getUint32(p, true);
    const resp = new Uint8Array(this.ex.memory.buffer).slice(p + 4 + size, p + n);
    this.state = this.ex.rt_compact(BigInt(p + 4) << 32n | BigInt(size));
    return resp;
  }
  reg(off) { return this.ex.os_reg(this.state, BigInt(off)); }
  floorNow() { return Buffer.from(this.get(this.ex.os_floor(this.state))); }
  disk() { return this.get(this.ex.os_disk(this.state)); }
  uart() { return Buffer.from(this.get(this.ex.os_uart(this.state))).toString(); }
  bytes() { return this.get(this.state); }
  load(b) { this.state = this.ex.rt_compact(this.put(b)); }
}

// A machine with stored root key and floor, as the page keeps them, and clients for its three interfaces.
export class Machine extends Os {
  constructor(path, { key = randomBytes(32), iid = 'i-' + randomBytes(9).toString('hex').slice(1), disk = Buffer.alloc(0), floor = Buffer.alloc(40) } = {}) {
    super(path);
    Object.assign(this, { key: Buffer.from(key), iid, stored: Buffer.from(disk), floor, now: 0n, token: null });
    this.start();
  }
  nvram() { return Buffer.concat([this.key, this.floor]); }
  start() { this.boot(this.stored, randomBytes(48), this.iid, this.now, this.nvram()); return this; }
  // What the page does when the disk has changed: store it with the new floor, or run the request again as failed.
  send(raw, { flags = TLS, storageFails = false } = {}) {
    const before = this.bytes();
    this.now += 1000n;
    let out = this.handle(raw, this.now, flags);
    if (this.floor.compare(this.floorNow())) {
      if (storageFails) { this.load(before); out = this.handle(raw, this.now, flags | FULL); }
      else { this.stored = Buffer.from(this.disk()); this.floor = this.floorNow(); }
    }
    return Buffer.from(out);
  }
  http(method, path, body = '', token = this.token, o = {}) {
    const b = Buffer.from(typeof body === 'string' || Buffer.isBuffer(body) ? body : JSON.stringify(body));
    const head = `${method} ${path} HTTP/1.1\r\nHost: adamant.local\r\n` + (token ? `Authorization: Bearer ${token}\r\n` : '') + (b.length || method !== 'GET' ? `Content-Length: ${b.length}\r\n` : '') + (o.head ?? '') + '\r\n';
    const r = this.send(Buffer.concat([Buffer.from(head), b]), o), i = r.indexOf('\r\n\r\n'), text = r.subarray(i + 4);
    const res = { status: Number(r.subarray(9, 12)), head: r.subarray(0, i).toString(), body: text };
    try { res.json = JSON.parse(text); } catch {}
    return res;
  }
  mcp(name, args = {}, token = this.token, o = {}) {
    const r = this.http('POST', '/mcp', { jsonrpc: '2.0', id: 1, method: 'tools/call', params: { name: 'adamant_' + name, arguments: args } }, token, o);
    const text = r.json?.result?.content?.[0]?.text;
    let data; try { data = JSON.parse(text); } catch { data = text; }
    return { status: data?.ok === false ? data.status ?? r.status : r.status, error: !!r.json?.error || !!r.json?.result?.isError || r.status >= 400, data: data ?? r.json?.error, json: r.json };
  }
  bootstrap() { return this.uart().match(/token=(\S+)/)?.[1]; }
  claim(token = randomBytes(24).toString('hex')) {
    const r = this.http('POST', '/_adamant/config', { rotate_token: token, rotate_token_confirm: token }, this.bootstrap());
    if (r.status === 200) this.token = token;
    return r;
  }
}
