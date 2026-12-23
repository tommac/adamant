// Relay between an MCP client and an Adamant OS that runs in a browser tab.
//
//   GET  /              the page: the whole OS, started by the visitor's own browser
//   GET  /poster.png    the image that social media shows for a link to the page
//   GET  /os/<id>/tab   WebSocket from that page
//   any  /os/<id>/mcp   one MCP request, answered by the OS in the tab
//
// The relay stores nothing and does not check the bearer token; the OS does.
// The tab proves that it owns <id> with a key: <id> is the start of the key's
// SHA-256, so knowing the MCP address is not enough to receive its requests.
import { DurableObject } from 'cloudflare:workers';
import os from '../../../target/wasm/index.html?raw';
import agent from './agent.html?raw';
import poster from './poster.png?inline';

const MAX_REQUEST = 256 * 1024, MAX_RESPONSE = 4 * 1024 * 1024, MAX_HEADER = 512;
const MAX_PENDING = 8, MAX_PER_MINUTE = 240, TIMEOUT_MS = 20_000;
const FORWARD = ['authorization', 'content-type', 'mcp-protocol-version'];
const CORS = {
  'Access-Control-Allow-Origin': '*',
  'Access-Control-Allow-Methods': 'POST, GET, DELETE, OPTIONS',
  'Access-Control-Allow-Headers': 'authorization, content-type, accept, mcp-protocol-version, mcp-session-id',
};
const enc = new TextEncoder(), dec = new TextDecoder();

// Every reply under /os/ is JSON, so a tab cannot use this host to serve pages.
const reply = (status, body, extra = {}) => new Response(body, {
  status, headers: { ...CORS, 'Content-Type': 'application/json', 'X-Content-Type-Options': 'nosniff', 'Cache-Control': 'no-store', ...extra },
});
const refuse = (status, message, extra) =>
  reply(status, JSON.stringify({ jsonrpc: '2.0', id: null, error: { code: -32000, message } }), extra);

// The standalone page plus the social preview and the agent control. Only its own two scripts may run.
const HOME = 'https://adamant-wasm.baifai.dev/';
const ABOUT = 'Adamant OS is compiled by BAIFAI to WebAssembly and runs in your own browser tab. Connect an AI agent over MCP and watch it work. Experimental.';
const preview = `<meta name="description" content="${ABOUT}">
<link rel="canonical" href="${HOME}">
<meta property="og:type" content="website">
<meta property="og:site_name" content="Adamant OS">
<meta property="og:url" content="${HOME}">
<meta property="og:title" content="Adamant OS in a browser tab">
<meta property="og:description" content="${ABOUT}">
<meta property="og:image" content="${HOME}poster.png">
<meta property="og:image:type" content="image/png">
<meta property="og:image:width" content="1200">
<meta property="og:image:height" content="630">
<meta property="og:image:alt" content="Adamant OS. An operating system in a browser tab. Connect your AI agent to it.">
<meta name="twitter:card" content="summary_large_image">
`;
const page = os.replace('<style id="css">', () => preview + '<style id="css">').replace('</body>', () => agent + '</body>');
const posterBytes = Uint8Array.from(atob(poster.split(',')[1]), c => c.charCodeAt(0));
let headers;
async function pageHeaders() {
  const hashes = await Promise.all([...page.matchAll(/<script>([^]*?)<\/script>/g)].map(async m =>
    `'sha256-${btoa(String.fromCharCode(...new Uint8Array(await crypto.subtle.digest('SHA-256', enc.encode(m[1])))))}'`));
  return {
    'Content-Type': 'text/html; charset=utf-8',
    'Content-Security-Policy': `default-src 'none'; script-src ${hashes.join(' ')} 'wasm-unsafe-eval'; style-src 'unsafe-inline'; img-src data:; connect-src 'self'; frame-ancestors 'none'; base-uri 'none'; form-action 'none'`,
    'X-Content-Type-Options': 'nosniff',
    'Referrer-Policy': 'no-referrer',
    'X-Robots-Tag': 'noindex',
    'Cache-Control': 'no-cache, no-transform',   // no-transform: Cloudflare must not add scripts
  };
}

async function ownsId(key, id) {
  const h = new Uint8Array(await crypto.subtle.digest('SHA-256', enc.encode(key)));
  return [...h.subarray(0, 16)].map(b => b.toString(16).padStart(2, '0')).join('') === id;
}

async function readBody(request) {
  const parts = [];
  let size = 0;
  for await (const part of request.body ?? []) {
    if ((size += part.length) > MAX_REQUEST) return null;
    parts.push(part);
  }
  return new Uint8Array(await new Blob(parts).arrayBuffer());
}

function rawRequest(request, body) {
  let head = `${request.method} /mcp HTTP/1.1\r\nHost: adamant.local\r\nContent-Length: ${body.length}\r\n`;
  for (const name of FORWARD) {
    const value = request.headers.get(name);
    if (value === null) continue;
    if (value.length > MAX_HEADER) return null;
    head += `${name}: ${value}\r\n`;
  }
  const h = enc.encode(head + '\r\n'), raw = new Uint8Array(h.length + body.length);
  raw.set(h);
  raw.set(body, h.length);
  return raw;
}

function fromRaw(raw, method) {
  const text = dec.decode(raw.subarray(0, 4096)), end = text.indexOf('\r\n\r\n');
  const status = Number(/^HTTP\/1\.1 ([2-5]\d\d) /.exec(text)?.[1]);
  if (!status || end < 0) return refuse(502, 'The browser tab sent a malformed response.');
  const auth = /\r\nWWW-Authenticate: ([^\r\n]*)/i.exec(text.slice(0, end))?.[1];
  // Response heads from the OS are ASCII, so string and byte offsets agree.
  const body = method === 'HEAD' || status === 204 || status === 304 ? null : raw.subarray(end + 4);
  return reply(status, body, auth ? { 'WWW-Authenticate': auth } : {});
}

export default {
  async fetch(request, env, ctx) {
    const url = new URL(request.url), { method } = request;
    // A bearer token must not travel unencrypted. Local tests are the exception.
    if (url.protocol === 'http:' && !/^(127\.0\.0\.1|localhost)$/.test(url.hostname)) {
      if (url.pathname.startsWith('/os/')) return refuse(403, 'Use the https address.');
      return new Response(null, { status: 301, headers: { Location: `https://${url.host}${url.pathname}` } });
    }
    if (url.pathname === '/') {
      if (method !== 'GET' && method !== 'HEAD') return new Response(null, { status: 405, headers: { Allow: 'GET, HEAD' } });
      return new Response(method === 'HEAD' ? null : page, { headers: headers ??= await pageHeaders() });
    }
    if (url.pathname === '/poster.png' && (method === 'GET' || method === 'HEAD')) {
      return new Response(method === 'HEAD' ? null : posterBytes, { headers: { 'Content-Type': 'image/png', 'Content-Length': String(posterBytes.length), 'Cache-Control': 'public, max-age=86400', 'X-Content-Type-Options': 'nosniff' } });
    }
    const [, id, end] = /^\/os\/([0-9a-f]{32})\/(mcp|tab)$/.exec(url.pathname) ?? [];
    if (!id) return refuse(404, 'Not found.');
    if (method === 'OPTIONS') return new Response(null, { status: 204, headers: CORS });

    // Slows a flood from one visitor. It is approximate; each Tab also counts exactly.
    const { success } = await env.LIMIT.limit({ key: request.headers.get('CF-Connecting-IP') ?? 'local' });
    if (!success) return refuse(429, 'Too many requests. Try again in a minute.', { 'Retry-After': '60' });

    if (end === 'tab') {
      const [name, key] = (request.headers.get('Sec-WebSocket-Protocol') ?? '').split(',').map(s => s.trim());
      if (request.headers.get('Upgrade') !== 'websocket') return refuse(426, 'This address is for the Adamant OS page.', { Upgrade: 'websocket' });
      if (request.headers.get('Origin') !== url.origin || name !== 'adamant' || !key || !await ownsId(key, id)) return refuse(403, 'This tab does not own that address.');
      return ctx.exports.Tab.getByName(id).fetch(request);
    }

    if (!['GET', 'HEAD', 'POST', 'DELETE'].includes(method)) return refuse(405, 'Method not allowed.', { Allow: 'POST' });
    const body = await readBody(request);
    if (!body) return refuse(413, `Requests are limited to ${MAX_REQUEST / 1024} KB.`);
    const raw = rawRequest(request, body);
    if (!raw) return refuse(431, 'A request header is too long.');
    const out = await ctx.exports.Tab.getByName(id).ask(raw);
    return out.raw ? fromRaw(new Uint8Array(out.raw), method) : refuse(out.status, out.message);
  },
};

const NO_TAB = { status: 503, message: 'No Adamant OS tab is connected to this address. Open the page in a browser, choose "Connect an agent", and keep the tab open.' };

// One object per address. It holds the tab's socket and the requests waiting for an answer.
export class Tab extends DurableObject {
  waiting = new Map();
  minute = 0;
  count = 0;

  constructor(ctx, env) {
    super(ctx, env);
    ctx.setWebSocketAutoResponse(new WebSocketRequestResponsePair('ping', 'pong'));
  }

  // The Worker has already checked the key. The newest tab wins.
  fetch() {
    for (const old of this.ctx.getWebSockets()) {
      if (old.readyState !== WebSocket.OPEN) continue;
      old.send('replaced');   // a close alone can reach the page late
      old.close(4001, 'opened in another tab');
    }
    const { 0: client, 1: server } = new WebSocketPair();
    this.ctx.acceptWebSocket(server);
    return new Response(null, { status: 101, webSocket: client, headers: { 'Sec-WebSocket-Protocol': 'adamant' } });
  }

  // One frame each way: 8 random bytes to match the answer, then the raw HTTP message.
  ask(raw) {
    const tab = this.ctx.getWebSockets().find(ws => ws.readyState === WebSocket.OPEN);
    if (!tab) return NO_TAB;
    const minute = Math.floor(Date.now() / 60_000);
    if (minute !== this.minute) { this.minute = minute; this.count = 0; }
    if (++this.count > MAX_PER_MINUTE) return { status: 429, message: `This OS accepts ${MAX_PER_MINUTE} requests a minute. Try again in a minute.` };
    if (this.waiting.size >= MAX_PENDING) return { status: 429, message: 'Too many requests are waiting for this tab.' };
    const frame = new Uint8Array(8 + raw.length);
    crypto.getRandomValues(frame.subarray(0, 8));
    frame.set(raw, 8);
    const key = String(new DataView(frame.buffer).getBigUint64(0));
    return new Promise(done => {
      const timer = setTimeout(() => this.settle(key, { status: 504, message: 'The Adamant OS tab did not answer in time.' }), TIMEOUT_MS);
      this.waiting.set(key, { done, timer, tab });
      tab.send(frame);
    });
  }

  settle(key, result) {
    const w = this.waiting.get(key);
    if (!w) return;
    this.waiting.delete(key);
    clearTimeout(w.timer);
    w.done(result);
  }

  webSocketMessage(ws, data) {
    if (typeof data === 'string' || data.byteLength < 8) return;
    const key = String(new DataView(data).getBigUint64(0));
    if (this.waiting.get(key)?.tab !== ws) return;
    this.settle(key, data.byteLength > MAX_RESPONSE ? { status: 502, message: 'The response is too large for the relay.' } : { raw: data.slice(8) });
  }

  webSocketClose(ws, code) {
    for (const [key, w] of this.waiting) if (w.tab === ws) this.settle(key, NO_TAB);
    if (ws.readyState !== WebSocket.CLOSED) ws.close(code === 1005 || code === 1006 ? 1000 : code);
  }

  webSocketError(ws) { this.webSocketClose(ws, 1011); }
}
