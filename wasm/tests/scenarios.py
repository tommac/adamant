"""Request scenarios for the ARM64 comparison. Each generator yields raw HTTP requests and
receives the raw response, so later requests can depend on earlier answers."""
import json, random, struct
OWN = "owner-token-for-the-comparison-01"
HANDLERS, PUB = [], b""        # digests of the built-in handlers, and the P-256 key of the machine being recorded
NOSEAL = "cap_" + "0" * 32 + "_" + "0" * 32
class Clear(bytes): "A request that arrives over cleartext HTTP."
class Later(bytes): after = 3600.0      # seconds since the request before
class Soon(bytes): after = 0.5
class UsedUp(bytes): "Before this request all reserved record versions have been issued."
def http(m,p,body=b'',tok=None,h=(),host='adamant.local',cl=True):
    if isinstance(body,str): body=body.encode()
    s=f"{m} {p} HTTP/1.1\r\nHost: {host}\r\n"
    if tok: s+=f"Authorization: Bearer {tok}\r\n"
    for x in h: s+=x+"\r\n"
    if cl and (body or m in('POST','PUT')): s+=f"Content-Length: {len(body)}\r\n"
    return s.encode()+b"\r\n"+body
_id=[100]
def rpc(method,params=None,tok=OWN,id=None):
    _id[0]+=1; o={"jsonrpc":"2.0","id":_id[0] if id is None else id,"method":method}
    if params is not None: o["params"]=params
    return http('POST','/mcp',json.dumps(o),tok,["Content-Type: application/json"])
def tool(n,a=None,tok=OWN,pre='adamant_'): return rpc('tools/call',{"name":pre+n,"arguments":a or {}},tok)
def acp(op,fl=0,a0=0,a1=0,pl=b'',tok=OWN,seal=None,flip=0,magic=0x504341544E4D4441,plen=None):
    w,e,tag=(int(seal[4:20],16),int(seal[20:36],16),bytes([int(seal[37:39],16)^flip])+bytes.fromhex(seal[39:])) if seal else (0,0,b'')
    f=struct.pack('<QIIQQQQQQ',magic,op,fl,w,e,a0,a1,0,len(pl) if plen is None else plen)+pl+tag
    return http('POST','/_acp',f,tok,["Content-Type: application/octet-stream"])
def body(r): return r.split(b"\r\n\r\n",1)[1]
def data(r): return json.loads(json.loads(body(r))["result"]["content"][0]["text"])
def st(r): return int(r.split(b' ',2)[1])
def isok(r): return st(r)<400 and not json.loads(body(r)).get("result",{}).get("isError",False)
def rotate(new,tok,again=None,path='/_adamant/config',**more): return http('POST',path,json.dumps({"rotate_token":new,"rotate_token_confirm":new if again is None else again,**more}),tok)
def dep(route,op,tok=OWN,**a): return tool('service_deploy',{"route":route,"handler_op":op,"module_sha256":HANDLERS[(op-1)%7],**a},tok)
def seal(ns,rt,tok=OWN,**a):
    return data((yield tool('factotum',{"op":"mint_cap","ns_mask":ns,"rights":rt,**a},tok)))["token"]
# DER of a certificate request and of a certificate for a P-256 key. Neither is signed: the machine compares the key.
def tlv(t,v): return bytes([t])+(bytes([len(v)]) if len(v)<128 else bytes([0x81,len(v)]) if len(v)<256 else b"\x82"+len(v).to_bytes(2,'big'))+v
NAME=tlv(0x30,tlv(0x31,tlv(0x30,bytes.fromhex("0603550403")+tlv(0x0C,b"adamant.test"))))
SAN=tlv(0x30,bytes.fromhex("0603551d11")+tlv(4,tlv(0x30,tlv(0x82,b"adamant.test"))))
ECDSA=tlv(0x30,bytes.fromhex("06082a8648ce3d040302"))
def spki(pub): return bytes.fromhex("3059301306072a8648ce3d020106082a8648ce3d030107034200")+pub
def csr(pub): return tlv(0x30,b"\2\1\0"+NAME+spki(pub)+tlv(0xA0,tlv(0x30,bytes.fromhex("06092a864886f70d01090e")+tlv(0x31,tlv(0x30,SAN)))))
def cert(pub):
    tbs=tlv(0x30,tlv(0xA0,b"\2\1\2")+b"\2\1\x11"+ECDSA+NAME+tlv(0x30,tlv(0x17,b"260101000000Z")+tlv(0x17,b"360101000000Z"))+NAME+spki(pub)+tlv(0xA3,tlv(0x30,SAN)))
    return tlv(0x30,tbs+ECDSA+tlv(3,b"\0"+tlv(0x30,b"\2\1\1\2\1\1")))
def entry(der): return len(der).to_bytes(3,'big')+der+b"\0\0"
def play(kind,part,boot,handlers,pub):
    """Scenario `kind` on a new machine. Except for `boot`, an owner token is set first."""
    global HANDLERS,PUB,BOOT
    HANDLERS,PUB,BOOT=handlers,pub,boot
    if kind!='boot': assert st((yield rotate(OWN,boot)))==200
    yield from S[kind](part)
def web(seed):
    for m in ('GET','HEAD','OPTIONS','POST','PUT','DELETE','PATCH'):
        for p in ('/','/docs','/docs/','/nope'): yield http(m,p)
    for p in ('/index.html','/404.html','/assets/adamant.css','/.well-known/adamant.json','/.well-known/baifai.json','/llms.txt','/metrics','/api/x','/api/','/api','/docs?x=1','/?a=b','/docs/?q','/.well-known/acme-challenge/abcdefgh','//','/%20','/a/b/c','/_adamant','/_adamant/','/_baifai/health','/mcp','/_acp','/'+'x'*139,'/'+'x'*140,'/docs?'+'y'*90):
        yield http('GET',p)
        yield http('HEAD',p)
    r=yield http('GET','/')
    tag=[l for l in r.split(b"\r\n") if l.lower().startswith(b'etag')][0].split(b' ')[1].decode()
    for v in (tag,'W/'+tag,'*','"0000000000000000"',tag.strip('"'),tag+', "x"'):
        yield http('GET','/',h=['If-None-Match: '+v]); yield http('HEAD','/',h=['if-none-match:'+v])
    for v in ('bytes=0-9','bytes=5-','bytes=-7','bytes=0-99999','bytes=99999-','bytes=9-3','bytes=a-b','bytes=','bytes=-','bytes=-0','bytes=0-0','items=0-3','bytes=0-3,5-9','BYTES=1-2','bytes= 1-2','bytes=2046-','bytes=2065-2065','bytes=2066-','bytes=-99999'):
        yield http('GET','/',h=['Range: '+v]); yield http('HEAD','/index.html',h=['range:\t'+v])
    for ho in ('baifai.dev','www.baifai.dev','BAIFAI.dev:80','WWW.baifai.dev:443','x.baifai.dev','a'*61,'a'*60,''):
        for p in ('/','/docs?z=1','/.well-known/acme-challenge/tokentoken','/mcp','/_adamant/status'): yield http('GET',p,host=ho)
    yield b"GARBAGE\r\n\r\n"; yield b"GET\r\n\r\n"; yield b"GET x HTTP/1.1\r\n\r\n"; yield b"GET / HTTP/1.1\r\n\r\n"; yield b"get / HTTP/1.1\r\n\r\n"; yield b"\r\n\r\n"; yield b"DELETED / x\r\n\r\n"; yield b"POSTER / x\r\n\r\n"; yield b"HEAL / x\r\n\r\n"
def admin(seed):
    for t in (None,OWN,'wrong',NOSEAL):
        for m in ('GET','POST','PUT','DELETE','HEAD','OPTIONS'):
            for s in ('health','status','config','commit','rollback','power?','kv/a','site/x.txt','zzz',''):
                if s.startswith('power') and t==OWN: continue
                if t in('wrong',NOSEAL) and m not in('GET','PUT'): continue
                yield http(m,'/_adamant/'+s.rstrip('?'),b'',t)
    P=lambda m,p,b=b'': http(m,'/_adamant/'+p,b,OWN)
    for p in ('site/a.txt','site/b/index.html','site/c.JS','site/mcp','site/mcp/x','site/mcpx','site/api/q','site/_adamant/x','site/_x','site/x/','site/x//y','site/x..y','site/'+'q'*122,'site/'+'q'*123,'site/a"b','site/a\\b','site/ü','site/k.woff2','site/k.','site/.png','site/z.wasm','site/a.txt'): yield P('PUT',p,('body of '+p)*3)
    yield P('PUT','site/empty.txt',b''); yield P('GET','site/a.txt'); yield http('GET','/a.txt'); yield P('GET','status'); yield P('POST','commit'); yield http('GET','/a.txt'); yield http('GET','/b'); yield http('GET','/b/'); yield P('DELETE','site/a.txt'); yield P('DELETE','site/a.txt'); yield http('GET','/a.txt'); yield P('POST','rollback'); yield P('GET','site/a.txt'); yield P('DELETE','site/index.html'); yield P('POST','commit'); yield http('GET','/'); yield P('GET','status')
    for k,v in (('a',b'1'),('a',b'2'),('b/c',b'x'*300),('k'*64,b'z'),('k'*65,b'z'),('q"',b'1'),('',b'1'),('big',b'q'*17000),('a',b''),('a',b'\xff'),('u',b'\xc3'),('u','\u00e9'.encode())): yield P('PUT','kv/'+k,v); yield P('GET','kv/'+k)
    for b in ('{"csp_strict":false}','{"cache_mode":2}','{"csp_strict":true,"cache_mode":7,"firewall_enabled":false}','{"cache_mode": 1 }','{}','{"rotate_token":"short"}','{"rotate_token":"short","rotate_token_confirm":"short"}','{"disk_enc":true}','{"disk_enc":false}','{"csp_strict":"yes"}','{"cache_mode":-1}','{"csp_strict":true,"csp_strict":false}','{"unknown":1}','{"csp_strict":1}','{"acme_token":"tok_abcdef"}','{"acme_token":"a b","acme_key_auth":"a b.c"}','{"acme_token":"tok_abcdef","acme_key_auth":"other.thumb"}','{"acme_token":"tok_abcdef","acme_key_auth":"tok_abcdef.thumb"}','{"cache_mode":1,"commit":true}','{"commit":true}','{"commit":1}','{"firewall_enabled":true}'): yield P('POST','config',b); yield http('GET','/')
    yield http('GET','/.well-known/acme-challenge/tok_abcdef'); yield http('GET','/.well-known/acme-challenge/tok_abcdeg'); yield http('GET','/.well-known/acme-challenge/tok_abcdef',host='baifai.dev')
    new='a-new-owner-token-for-this-machine'
    for a in ((new,OWN,new+'x'),(new,OWN,''),('x'*31,OWN),('x'*32,OWN+'y'),('x'*96,OWN),('cap_'+'x'*40,OWN),('with a blank '+'x'*30,OWN),('with"quote'+'x'*30,OWN),(OWN,OWN)): yield rotate(*a)
    yield P('POST','config',json.dumps({"rotate_token":new})); yield rotate(new,OWN,cache_mode=2); yield P('GET','status'); yield rotate(new,OWN); yield P('GET','status'); yield http('GET','/_adamant/status',b'',new); yield http('POST','/_adamant/commit',b'',new); yield http('GET','/_baifai/status',b'',new)
    yield http('POST','/_adamant/power','',new); yield http('POST','/_adamant/power','{"action":"dance"}',new); yield http('POST','/_adamant/power','{"action":"shutdown","commit":"no"}',new); yield http('POST','/_adamant/power','{"action":"shutdown"}',new)
def mcp1(part):
    ro=[]; on=False; i=0
    for req in mcp1_all(0):
        if b't/\\u00fc.txt' in req: on=True
        if part==9:
            if on: yield req
        elif not on:
            if i%3==part: yield req
            i+=1
def mcp1_all(seed):
    for t in (None,OWN):
        for m in ('initialize','notifications/initialized','ping','tools/list','resources/list','resources/read','nope'): yield rpc(m,{},t)
        for u in ('adamant://aws','adamant://architecture','adamant://security','adamant://protocols','adamant://overview','x','adamant:x','y'*96,'y'*97): yield rpc('resources/read',{"uri":u},t)
        for n in ('status','list_files','get_file','commit','about','nothing'): yield tool(n,{},t); yield tool(n,{},t,'baifai_')
    for i in ('"abc"','"a very long identifier that is cut"','7','-3','null','[1]','  12 ','1.5e3','{"a":1}'): yield http('POST','/mcp','{"jsonrpc":"2.0","id":'+i+',"method":"ping"}')
    for b in ('','{}','{"method":"ping"}','{"id":','{"id":"unterminated','{"method":ping}','{"method":"ping'): yield http('POST','/mcp',b)
    for m in ('GET','HEAD','OPTIONS','PUT','DELETE'): yield http(m,'/mcp')
    for t in ('aws','Arch','security','protocols','overview','a','ar','','zz','s'*48,'s'*49): yield tool('about',{"topic":t},None)
    yield tool('put_file',{"path":"/t/ü.txt","content":"x"}); yield tool('put_file',{"path":"/t/a.html","content":"<b>é \u2192 \"q\" \\ \n\t\r end\u0001</b>"}); yield tool('get_file',{"path":"/t/a.html","source":"staged"}); yield tool('get_file',{"path":"/t/a.html"}); yield tool('put_file',{"path":"/t/b.css","content":"b{}","commit":True}); yield tool('get_file',{"path":"/t/a.html"}); yield http('GET','/t/a.html'); yield http('GET','/t/b.css')
    yield tool('put_file',{"path":"/t/a.html"}); yield tool('put_file',{"content":"x"}); yield tool('put_file',{"path":"bad","content":"x"}); yield tool('put_file',{"path":"/big.txt","content":"0123456789"*900}); yield tool('delete_file',{"path":"/t/b.css"}); yield tool('delete_file',{"path":"/none"}); yield tool('delete_file',{}); yield tool('list_files'); yield tool('rollback'); yield tool('list_files'); yield tool('configure',{"csp_strict":False,"cache_mode":3,"commit":True}); yield http('GET','/')
    yield tool('snapshot_create'); yield tool('delete_file',{"path":"/index.html","commit":True}); yield http('GET','/'); yield tool('snapshot_restore',{"slot":5}); yield tool('snapshot_restore',{}); yield tool('snapshot_restore',{"slot":0}); yield http('GET','/'); yield tool('snapshot_create')
    yield tool('ns_walk',{"path":"/dump/0/web/index.html"}); yield tool('audit_logs')
    for i in range(8): yield tool('snapshot_create')
def mcp2(seed):
    for a in ({"key":"n","value":"5"},{"key":"n","value":"6","cas_mode":1},{"key":"n","value":"7","cas_mode":2,"expected_version":2},{"key":"n","value":"7","cas_mode":2,"expected_version":1},{"key":"n2","value":"7","cas_mode":1},{"key":"n3","value":"7","cas_mode":2,"expected_version":0},{"key":"","value":"x"},{"key":"n"},{"value":"n"},{"key":"m","value":"q"*16384},{"key":"m2","value":"q"*16385},{"key":"n","value":"41","commit":True},{"key":"n","value":"41","cas_mode":9}): yield tool('kv_put',a); yield tool('kv_get',{"key":a.get("key","n")})
    for p in ('','n','n2','zz'): yield tool('kv_scan',{"prefix":p}) if p!='' or True else None
    yield tool('kv_scan',{}); yield tool('kv_get',{})
    for op in range(0,9): yield dep(f"/api/s{op}",op,kv_key=f"c{op}",kv_read=True,kv_write=op!=4,public=True,plumb=op%2==1)
    for a in ({"route":"/api/u"},{"route":"/api/u","handler_op":1},{"route":"/api/u","module_sha256":HANDLERS[0]},{"route":"/api/u","handler_op":1,"module_sha256":HANDLERS[1]},{"route":"/api/u","handler_op":1,"module_sha256":HANDLERS[0].upper()},{"route":"/api/u","handler_op":1,"module_sha256":HANDLERS[0][:-1]},{"route":"/api/u","handler_op":300,"module_sha256":HANDLERS[0]},{"route":"/api/u","handler_op":1,"module_sha256":HANDLERS[0],"proven_total":True},{"route":"/api/u","handler_op":1,"module_sha256":HANDLERS[0],"sig_valid":False},{"route":"/api/u","handler_op":1,"module_sha256":HANDLERS[0],"public":"yes"},{"route":"/x/u","handler_op":1,"module_sha256":HANDLERS[0]},{"route":"/api/","handler_op":1,"module_sha256":HANDLERS[0]},{"route":"/api/q r","handler_op":1,"module_sha256":HANDLERS[0]}): yield tool('service_deploy',a)
    yield dep('/api/nokv',1,public=True,commit=True); yield dep('/api/shut',3,kv_key='n'); yield dep('/api/wo',1,kv_key='n',public=True); yield dep('/api/ro',1,kv_key='n',kv_read=True,public=True)
    for t in (None,OWN): yield http('GET','/api/shut?param=3',b'',t); yield http('GET','/api/wo?param=3',b'',t); yield http('GET','/api/ro?param=3',b'',t); yield http('GET','/api/nokv?param=3&fault=1',b'',t)
    for q in ('/api/s1?param=5','/api/s1?param=7','/api/s2?param=3','/api/s3?param=9','/api/s4?param=4','/api/s5?param=6','/api/s6?param=2','/api/s7?param=8','/api/s1?fault=1','/api/s1?param=x','/api/s1?z=1','/api/nokv?param=12','/api/none?param=1','/api/s1'):
        yield http('GET',q)
    for b in ('{"param":11}','{"param":true}','{"x":1}','','{"param":-4}','{"param":"5"}','{"param":99999999999999999999}'): yield http('POST','/api/s2',b)
    yield http('HEAD','/api/s1?param=1'); yield http('DELETE','/api/s1'); yield http('GET','/metrics'); yield tool('status')
    for p,o in (('/web',None),('/web/',None),('/web/index.html',None),('/web/none',None),('/www',None),('/webx',None),('/plumb',None),('/dump/0/web',None),('/dump/0/web/index.html',None),('/dump/0/kv',None),('/kv',None),('/kv/',None),('/kv/n',None),('/kv/c',None),('/dump',None),('/dump/0/kv/n',None),('/dump/9/kv/n',None),('/dump/0/x',None),('/factotum',None),('/factotum/priv',None),('/factotum/pub','export_secret'),('/net',None),('/net/tcp',None),('/srv',None),('/srv/0',None),('/sys',None),('/sys/x','write'),('/proc',None),('/zzz',None),('zzz',None),('/',None),('/kv/n','write'),('/web/x','write'),('/dump/0','write'),('/dump/0/kv/n','write')):
        a={"path":p}; 
        if o: a["op"]=o
        yield tool('ns_walk',a)
    yield tool('ns_walk',{}); yield tool('firewall_rule',{"deny_ipv4":3405803776,"deny_mask":4294967040,"syn_burst_cap":300}); yield tool('firewall_rule',{})
    for a in ({"deny_ipv4":0,"deny_mask":0},{"deny_ipv4":3405803776},{"deny_mask":4294967040},{"deny_ipv4":1,"deny_mask":0},{"deny_ipv4":167772160,"deny_mask":255},{"syn_burst_cap":0},{"syn_burst_cap":5},{"syn_burst_cap":99999999},{"deny_ipv4":4294967296,"deny_mask":1},{"deny_ipv4":-1,"deny_mask":1},{"syn_burst_cap":200,"commit":True}): yield tool('firewall_rule',a)
    for a in ({"dst_port":0,"param":3},{"dst_port":1},{"dst_port":2,"param":1},{"dst_port":9},{"dst_port":15},{"dst_port":99},{"dst_port":70000},{}): yield tool('plumb',a)
    for a in ({},{"proven_total":True},{"handler_op":1,"param":4,"kv_key":"n"},{"handler_op":3,"param":4,"kv_key":"n"},{"handler_op":2,"param":4,"kv_key":"fresh"},{"ns_mask":1,"kv_key":"n"},{"ns_mask":3,"kv_key":"n","param":1},{"handler_op":4,"param":6,"module_sha256":HANDLERS[3]},{"handler_op":4,"param":6,"module_sha256":HANDLERS[2]},{"handler_op":0},{"handler_op":8},{"param":"x"},{"handler_op":3,"param":5}): yield tool('rcpu_eval',a)
    yield tool('audit_logs'); yield tool('commit'); yield tool('system_power',{}); yield tool('system_power',{"action":"dance"}); yield tool('system_power',{"action":"ab_upgrade"}); yield tool('status'); yield tool('system_power',{"action":"ab_upgrade","version":7,"sig_valid":1}); yield tool('status'); yield tool('kv_put',{"key":"last","value":"1"}); yield tool('system_power',{"action":"reboot","commit":False})
def fac(seed):
    yield tool('factotum'); yield tool('factotum',{"op":"pubkeys"}); yield tool('factotum',{"op":"export_private_key"}); yield tool('factotum',{"op":"sign"}); yield tool('factotum',{"op":"sign","challenge":"hello"}); yield tool('factotum',{"op":"sign","challenge":""}); yield tool('factotum',{"op":"sign","challenge":"c"*512}); yield tool('factotum',{"op":"sign","challenge":"c"*513})
    good=csr(PUB).hex(); other=csr(PUB[:-1]+bytes([PUB[-1]^1])).hex()
    for o in ('sign_p256','sign_p256_csr'):
        for h in ('00','abcdef','','abc','zz','11'*32,'22'*1024,'22'*1025,good,good.upper(),other,good[:-2],good+'00','30'+good[2:4]+'020101'+good[10:]): yield tool('factotum',{"op":o,"data_hex":h})
    yield tool('factotum',{"op":"sign_p256"})
    for a in ({"ttl_s":0},{"ttl_s":-1},{"ttl_s":2147483649},{"ttl_s":"1"},{"ns_mask":256},{"rights":512},{"ns_mask":-1},{"rights":"1"}): yield tool('factotum',{"op":"mint_cap",**a})
    for a in ({"prefix":"/kv/orders/"},{"ttl":60},{"challenge":"","data_hex":""},{"commit":False},{"ns_mask":2,"rights":1,"path":"/kv"}): yield tool('factotum',{"op":"mint_cap",**a})
    seals=[]
    for a in ({},{"ns_mask":255,"rights":511},{"ns_mask":2,"rights":1},{"ns_mask":3,"rights":3},{"ns_mask":8,"rights":320},{"ns_mask":63,"rights":15,"ttl_s":1000}):
        r=yield tool('factotum',dict(a,op="mint_cap")); seals.append(data(r)["token"])
    for s in seals+[seals[0][:-1]+('0' if seals[0][-1]!='0' else '1'),seals[0].upper(),seals[0]+'0']:
        for n,a in (('status',{}),('list_files',{}),('kv_put',{"key":"sealed","value":"1"}),('kv_get',{"key":"sealed"}),('kv_scan',{}),('commit',{}),('factotum',{"op":"mint_cap","ns_mask":255,"rights":511}),('factotum',{"op":"mint_cap","ns_mask":255,"rights":511,"ttl_s":9000}),('factotum',{"op":"revoke_all"}) if s==seals[2] else ('status',{}),('factotum',{"op":"sign","challenge":"x"}),('ns_walk',{"path":"/srv"}),('ns_walk',{"path":"/web/index.html"}),('rcpu_eval',{"handler_op":1,"param":1,"kv_key":"sealed"}),('snapshot_create',{}),('audit_logs',{})): 
            if n=='snapshot_create' and s!=seals[2]: continue
            yield tool(n,a,s)
        yield http('GET','/_adamant/status',b'',s); yield rpc('tools/list',None,s)
        for p in ('/kv/none','/web/none','/srv/none','/nowhere','/dump/0/none','/dump/0/kv/none','/dump/0/web/none','/dump/8/web','/dump/10/kv/x','/dump','/dump/0','/dump/0/'): yield tool('ns_walk',{"path":p},s)
    for s in seals[2:5]:
        for op in range(0,8): yield acp(op,pl=b'sealed',tok=None,seal=s)
        yield acp(2,pl=b'sealed',tok=None,seal=s,flip=1)
    yield Later(tool('status',{},seals[5])); yield tool('list_files',{},seals[5]); yield tool('list_files',{},seals[1])
    yield tool('factotum',{"op":"revoke_all"}); yield tool('status',{},seals[1]); yield tool('list_files',{},seals[1]); yield tool('factotum'); yield tool('tls_cert',{})
    bad=b'\x30'+bytes(range(1,200)); mine=cert(PUB); ent=entry(mine)
    for a in ({"cert_list_hex":entry(bad).hex()},{"cert_list_hex":entry(cert(b"\4"+bytes(range(64)))).hex()},{"cert_list_hex":ent.hex()},{"cert_list_hex":(ent+entry(mine)).hex(),"cert_count":2,"alg":1,"commit":True},{"cert_list_hex":(ent+entry(mine)).hex(),"cert_count":2,"commit":True},{"cert_list_hex":(ent*2).hex(),"cert_count":3},{"cert_list_hex":(ent*2).hex(),"cert_count":1},{"cert_list_hex":ent.hex()[:-2]},{"cert_list_hex":ent.hex()+"00"}): yield tool('tls_cert',a)
    yield tool('status'); yield tool('factotum'); yield tool('commit'); yield tool('audit_logs')
def acps(seed):
    yield http('POST','/_acp',b'short',OWN); yield http('GET','/_acp',b'',OWN); yield acp(1,magic=5); yield acp(1,tok=None); yield acp(1,plen=9); yield acp(9); yield acp(0)
    for op in range(1,8): yield acp(op); yield acp(op,pl=b'0123456789')
    yield acp(3,a0=3,pl=b'abc42'); yield acp(2,pl=b'abc'); yield acp(3,a0=3,pl=b'abc43',fl=2); yield acp(3,a0=3,pl=b'abc43',fl=4,a1=1); yield acp(3,a0=3,pl=b'abc44',fl=4,a1=1); yield acp(3,a0=9,pl=b'abc'); yield acp(3,a0=3,pl=b'abc45',fl=1); yield acp(1)
    for o in range(0,9): yield acp(4,a0=o,a1=17,pl=struct.pack('<Q',5))
    yield acp(4,a0=1,a1=2); yield acp(4,a0=1,a1=7,pl=b'abc'); yield acp(5,pl=b'm'); yield acp(5,pl=b'm'*600); yield acp(3,a0=3,pl=b'abc45',fl=8); yield acp(1,tok='wrong'); yield acp(2,pl=b'abc'+b'z'*9,plen=3); yield acp(6); yield acp(1); yield tool('audit_logs'); yield tool('status')
def who(t): return int(t[20:28],16)
def etag(r): return data(r).get("etag","")
def drafts(part):
    """Several agents and their drafts, in four parts."""
    a=yield from seal(3,11); b=yield from seal(1,11); keeper=yield from seal(1,75); r=yield from seal(1,1); k=yield from seal(2,11)
    def all_():
        for t in (OWN,a,r): yield tool('list_files',{"source":"staged"},t)
    if part==0:
        yield tool('put_file',{"path":"/f.txt","content":"zero","commit":True})
        for t,c in ((a,"from a"),(b,"from b"),(OWN,"from the owner")): yield tool('put_file',{"path":"/f.txt","content":c},t); yield tool('put_file',{"path":"/only-%d.html"%who(t+' '*9) if t!=OWN else "/only-owner.html","content":c},t)
        yield tool('delete_file',{"path":"/index.html"},b); yield tool('delete_file',{"path":"/404.html"},a); yield tool('delete_file',{"path":"/404.html"},a); yield tool('put_file',{"path":"/404.html","content":"again"},a); yield from all_()
        for t in (OWN,a,b,r,k):
            yield tool('status',{},t); yield http('GET','/_adamant/status',b'',t); yield http('GET','/_adamant/site/f.txt',b'',t); yield http('GET','/_adamant/site/index.html',b'',t); yield tool('list_files',{},t); yield tool('list_files',{"source":"live"},t)
            for x in ({},{"source":"live"},{"source":"staged"},{"source":"staged","principal":who(a)},{"source":"staged","principal":who(b)},{"source":"staged","principal":1},{"source":"staged","principal":99},{"principal":1},{"source":"live","principal":1},{"source":"other"},{"source":5},{"source":"staged","principal":"1"},{"source":"staged","principal":-1}): yield tool('get_file',{"path":"/f.txt",**x},t)
            yield tool('get_file',{"path":"/index.html","source":"staged","principal":who(b)},t)
        yield http('GET','/f.txt'); yield tool('commit',{},b); yield http('GET','/f.txt'); yield http('GET','/'); yield from all_(); yield tool('commit',{},a); yield tool('commit'); yield tool('status',{},a)
        yield tool('rollback',{"path":"/f.txt"},a); yield tool('rollback',{"path":"/f.txt"},a); yield tool('commit',{},a); yield tool('commit',{},a); yield tool('rollback'); yield tool('rollback'); yield from all_(); yield tool('status')
        # A file that appears, goes, or comes back with the same bytes in the meantime.
        for mine,theirs in ((("put_file",{"content":"m"}),("put_file",{"content":"t"})),(("put_file",{"content":"m"}),("put_file",{"content":"m"})),(("put_file",{"content":"m"}),("delete_file",{})),(("delete_file",{}),("delete_file",{})),(("delete_file",{}),("put_file",{"content":"u"})),(("put_file",{"content":"m"}),("put_file",{"content":"u"}))):
            for x,t in ((mine,a),(theirs,b)): yield tool(x[0],{"path":"/g.txt",**x[1]},t); yield tool(x[0],{"path":"/f.txt",**x[1]},t)
            yield tool('commit',{},b); yield from all_(); yield tool('commit',{},a); yield tool('rollback',{},a); yield tool('rollback',{},b)
        yield tool('audit_logs')
    if part==1:
        yield tool('put_file',{"path":"/e.txt","content":"one two two é three","commit":True}); live=etag((yield tool('get_file',{"path":"/e.txt"})))
        for g in (live,live.upper(),live[:15],live+'0','','0'*16,'x'*16,5,None,True):
            for n,x in (('put_file',{"content":"new"}),('edit_file',{"old":"one","new":"1"}),('delete_file',{})): yield tool(n,{"path":"/e.txt","if_etag":g,**x},a); yield tool('rollback',{},a)
        first=etag((yield tool('put_file',{"path":"/e.txt","content":"one two two","if_etag":live},a))); yield tool('put_file',{"path":"/e.txt","content":"theirs","commit":True},b); now=etag((yield tool('get_file',{"path":"/e.txt"},a)))
        yield tool('put_file',{"path":"/e.txt","content":"not seen"},a); yield tool('commit',{},a); yield tool('put_file',{"path":"/e.txt","content":"stale","if_etag":first},a); yield tool('put_file',{"path":"/e.txt","content":"seen","if_etag":now},a); yield tool('list_files',{"source":"staged"}); yield tool('commit',{},a)
        yield tool('put_file',{"path":"/none.txt","content":"x","if_etag":now},a); yield tool('delete_file',{"path":"/none.txt","if_etag":now},a)
        text="one two two \u00e9 \U0001f642 \\ \"q\" three\n\tone"; yield tool('put_file',{"path":"/t.txt","content":text},a)
        for x in ({"old":"two","new":"2"},{"old":"two","new":"2","all":True},{"old":"2","new":"two","all":True},{"old":"three","new":""},{"old":"\u00e9","new":"e"},{"old":"\U0001f642 \\ \"q\"","new":"\n\t\"\\"},{"old":"none","new":"x"},{"old":"none","new":"x","all":True},{"old":"","new":"x"},{"old":"x"},{"new":"x"},{"old":"o","new":"oo","all":True},{"old":"oo","new":"o","all":False},{"old":"oo","new":"o","all":True},{"old":"one","new":"1","all":"yes"},{"old":"one","new":"1","all":1},{"old":7,"new":"1"},{"old":"o","new":7},{"old":"wo","new":"wo"}): yield tool('edit_file',{"path":"/t.txt",**x},a); yield tool('get_file',{"path":"/t.txt","source":"staged"},a)
        for n,o,w in ((94208,'a','b'),(94209,'a','b'),(1,'b'*94208,'c'*94208),(1,'c'*94209,'d'),(1,'c','d'*94209)): yield tool('put_file',{"path":"/w.txt","content":"a"*94208},a); yield tool('edit_file',{"path":"/w.txt","old":o*(n if o=='a' else 1),"new":w},a)
        for x in ({"path":"/no.txt"},{"path":"bad"},{},{"path":5}): yield tool('edit_file',{"old":"a","new":"b",**x},a)
        for t in (r,k,None,NOSEAL): yield tool('edit_file',{"path":"/t.txt","old":"one","new":"1"},t)
        yield tool('edit_file',{"path":"/t.txt","old":"wo","new":"w","all":True,"commit":True},a); yield http('GET','/t.txt'); yield http('PUT','/_adamant/site/bin.dat',b'a\xffb\0a',a); yield tool('edit_file',{"path":"/bin.dat","old":"a","new":"aa","all":True},a); yield http('GET','/_adamant/site/bin.dat',b'',a); yield tool('get_file',{"path":"/bin.dat","source":"staged"},a); yield tool('commit',{},a); yield http('GET','/bin.dat'); yield tool('audit_logs')
    if part==2:
        J=json.dumps; P=lambda p,b,t: http('POST','/_adamant/'+p,b if isinstance(b,(bytes,str)) else J(b),t)
        for t in (a,b): yield http('PUT','/_adamant/site/r.txt',b'by '+t[20:28].encode(),t); yield http('PUT','/_adamant/site/s%d.txt'%who(t),b'x',t); yield http('DELETE','/_adamant/site/docs/index.html',b'',t)
        yield P('commit',{},'wrong'); yield tool('rollback',{"path":"/r.txt"},'wrong')
        for t in (OWN,a,b,keeper,r,k,None):
            for q in ({"principal":who(a)},{"principal":7},{"principal":"1"},{"principal":-1},{"path":"/none"},{"path":7},{"path":"/s1.txt","principal":who(a)},{"other":1},{"path":"/r.txt","path2":1}):
                yield P('rollback',q,t); yield tool('rollback',q,t)
                if 'principal' in q and q["principal"]!=who(a) or 'path' in q: yield P('commit',q,t); yield tool('commit',q,t)
            for q in (b'x',b'[]',b'{}x',b'{',b'{"path":"/none","path":"/x"}',b' {} '): yield P('rollback',q,k); yield P('commit',q,r)
        yield http('PUT','/_adamant/site/r.txt',b'mine',a); yield http('PUT','/_adamant/site/s16.txt',b'mine',a); yield tool('list_files',{"source":"staged"})
        yield P('commit',{"principal":who(a)},keeper); yield http('GET','/r.txt'); yield P('commit',b'',b); yield http('GET','/r.txt'); yield P('commit',{},OWN); yield P('rollback',{"principal":who(b),"path":"/r.txt"},OWN); yield P('commit',{"principal":who(b)},OWN); yield tool('list_files',{"source":"staged"}); yield tool('audit_logs')
        # A commit that is part of another operation publishes the drafts of the caller; a snapshot or a new owner token publishes none.
        for t,n,x in ((a,'kv_put',{"key":"n","value":"1"}),(OWN,'configure',{"cache_mode":1}),(OWN,'firewall_rule',{"syn_burst_cap":200}),(OWN,'service_deploy',{"route":"/api/d","handler_op":1,"module_sha256":HANDLERS[0]})):
            yield tool('put_file',{"path":"/c-%s.txt"%n,"content":n},t); yield tool('put_file',{"path":"/z.txt","content":n},b); yield tool(n,{**x,"commit":True},t); yield http('GET','/c-%s.txt'%n)
        yield tool('put_file',{"path":"/s.txt","content":"draft"}); yield tool('snapshot_create'); yield tool('list_files',{"source":"staged"}); yield tool('put_file',{"path":"/y.txt","content":"y","commit":True}); yield tool('put_file',{"path":"/y.txt","content":"yy"},b); yield tool('snapshot_restore',{"slot":0}); yield tool('list_files',{"source":"staged"}); yield tool('commit',{},b); yield tool('status'); yield tool('rollback')
        yield tool('put_file',{"path":"/s.txt","content":"draft"}); yield rotate(OWN+"-next",OWN); yield tool('list_files',{"source":"staged"},OWN+"-next"); yield tool('commit',{},OWN+"-next"); yield tool('audit_logs',{},OWN+"-next")
    if part==3:
        for i in range(64): yield tool('put_file',{"path":"/m%d.txt"%i,"content":"x"*(i%9)},a)
        yield tool('put_file',{"path":"/m64.txt","content":"x"},a); yield tool('put_file',{"path":"/m3.txt","content":"y"},a); yield tool('delete_file',{"path":"/index.html"},a); yield tool('delete_file',{"path":"/m3.txt"},a); yield tool('delete_file',{"path":"/index.html"},a); yield tool('delete_file',{"path":"/404.html"},a)
        for i in range(60): yield tool('put_file',{"path":"/o%d.txt"%i,"content":"y"})
        for i in range(8): yield tool('put_file',{"path":"/b%d.txt"%i,"content":"z"},b)
        yield tool('commit',{},a); yield tool('commit'); yield tool('delete_file',{"path":"/m5.txt"}); yield tool('commit'); yield tool('commit',{},b); yield tool('rollback',{},b); yield tool('list_files',{"source":"staged"}); yield tool('commit'); yield tool('status')
        yield tool('rollback')
        for i in range(4): yield http('PUT','/_adamant/site/big%d.bin'%i,bytes([65+i])*(190000),b)
        for n in (5,6,16,17): yield tool('edit_file',{"path":"/big0.bin","old":"A"*1000,"new":"A"*1000*n,"all":True},b); yield tool('status',{},b)
        yield tool('edit_file',{"path":"/big1.bin","old":"B","new":"b"*23,"all":True}); yield tool('list_files',{"source":"staged"})
        yield tool('edit_file',{"path":"/big1.bin","old":"B","new":"b"*16,"all":True},b); yield tool('get_file',{"path":"/big1.bin","source":"staged"},b); yield tool('commit',{},b); yield tool('list_files')
def power(part):
    a=yield from seal(1,11); up=yield from seal(129,136); full=yield from seal(255,511); no=yield from seal(2,1)
    yield tool('put_file',{"path":"/own.txt","content":"own"}); J=lambda b,t: http('POST','/_adamant/power',b if isinstance(b,(bytes,str)) else json.dumps(b),t)
    yield tool('put_file',{"path":"/other.txt","content":"other"},a)
    for t in (OWN,up,full,a,no,None):
        for x in ({"action":"dance"},{"action":"ab_upgrade"},{"action":"reboot","discard_drafts":1},{"action":"reboot","discard_drafts":"yes"},{"action":"reboot","commit":1},{"action":"reboot","force":True},{"action":"reboot","total_proven":True},{"commit":True},{"action":"ab_upgrade","version":2},{"action":"reboot","version":2,"proven":True},{}): yield tool('system_power',x,t); yield J(x,t)
        for x in (b'',b'x',b'[]',b'{"action":"reboot"}{}'): yield J(x,t)
        for x in ({"action":"reboot"},{"action":"shutdown","commit":False},{"action":"reboot","discard_drafts":False}): yield tool('system_power',x,t); yield J(x,t)
    for t in (up,): yield tool('system_power',{"action":"reboot","discard_drafts":True},t); yield J({"action":"reboot","commit":False,"discard_drafts":True},t)
    yield tool('list_files',{"source":"staged"}); yield tool('audit_logs')
    if part==0: yield tool('system_power',{"action":"reboot","discard_drafts":True})
    if part==1: yield J({"action":"shutdown","commit":False,"discard_drafts":True},full)
    if part==2: yield tool('rollback',{"principal":who(a)}); yield tool('put_file',{"path":"/own.txt","content":"up"},up); yield tool('rollback'); yield tool('system_power',{"action":"reboot"},up)
def limited(part):
    """Seals for one part of /web or /kv."""
    L=lambda p,rt=511,tok=OWN,**x: tool('factotum',{"op":"mint_cap","path":p,"rights":rt,**x},tok)
    for i in ("/area/in.txt","/area/b/in.html","/areas.txt","/area.txt"): yield tool('put_file',{"path":i,"content":"in "+i})
    for i in ("orders/1","orders/2","orders","order-9","other","o\"q"): yield tool('kv_put',{"key":i,"value":"v "+i})
    yield tool('commit'); yield tool('snapshot_create'); yield tool('put_file',{"path":"/area/draft.txt","content":"d"}); yield tool('put_file',{"path":"/outside.txt","content":"d"})
    if part==0:
        for p in ("","/","/web","/web/","/kv/","/kv/*","/web/*","/webx/","/dump/0/","/kv/a b","/kv/a\"b","/kv/a\\b","/kv/\u00e9","/kv/\t","/kv/"+"k"*43,"/kv/"+"k"*44,"/kv/"+"k"*45,"/web//","kv/x",5,None,True,"/kv/~!","/KV/x"):
            yield L(p); yield L(p,1,ns_mask=1); yield L(p,1,ns_mask=2)
        full=yield from seal(255,511); web=yield from seal(9,75); kv=yield from seal(10,67)
        for t in (OWN,full,web,kv):
            for x in ({},{"ns_mask":3},{"ns_mask":"1"},{"ns_mask":256},{"ns_mask":0},{"ttl_s":0},{"ttl_s":5},{"ttl_s":2147483648},{"ttl_s":2147483649},{"rights":512},{"rights":0},{"rights":"1"},{"scope":1}): yield L("/web/area/",511,t,**x); yield L("/kv/orders/",511,t,**x)
        yield tool('audit_logs')
        lim=data((yield L("/web/area/",3)))["token"]; plain=yield from seal(1,3); w=int(lim[4:20],16)
        for t in (lim,lim+"x",lim+"*",lim[:-1],lim[:69],lim[:69]+"/web/area",lim[:69]+"/kv/area/",lim[:69]+"/web/",plain+"/web/area/",plain+"/",f"cap_{w^(1<<57):016x}"+lim[20:],f"cap_{w^(1<<57):016x}"+lim[20:69],lim.replace('_','-'),lim[:69]+"/web/"+"a"*43,lim[:69]+"/web/"+"a"*44,lim[:69]+"a"*300,"x"*95,"x"*96,"cap_"+"x"*91,"cap_"+"x"*92,"cap_"+"0"*64):
            yield Later(tool('status',{},t)); yield tool('list_files',{},t); yield http('GET','/_adamant/status',b'',t); yield acp(1,tok=t)
        return
    path,rt=[("/web/area/",511),("/kv/orders/",511),("/web/area/*",11),("/kv/orde*",11),("/web/area.txt",3),("/kv/orders",1)][part-1]
    m=yield L(path,rt); t=data(m)["token"]
    if path[1]=='w': yield tool('put_file',{"path":"/area/mine.txt","content":"m"},t); yield tool('put_file',{"path":"/area.txt","content":"m"},t)
    for n,x in (('status',{}),('list_files',{}),('list_files',{"source":"staged"}),('kv_scan',{}),('kv_scan',{"prefix":"orders/"}),('kv_scan',{"prefix":"oth"}),('kv_scan',{"prefix":"o"}),('search',{"text":"in"}),('search',{"text":"d","source":"staged"}),('search',{"text":"w","prefix":"/area/"}),('status',{"full":True}),('commit',{}),('commit',{"principal":1}),('rollback',{}),('rollback',{"principal":1}),('rollback',{"path":"/outside.txt","principal":1}),('snapshot_create',{}),('snapshot_restore',{"slot":0}),('configure',{"cache_mode":1}),('audit_logs',{}),('factotum',{}),('factotum',{"op":"mint_cap"}),('factotum',{"op":"mint_cap","path":path,"rights":1}),('service_deploy',{"route":"/api/l","handler_op":1,"module_sha256":HANDLERS[0]}),('rcpu_eval',{"handler_op":1,"kv_key":"orders/1"}),('plumb',{"dst_port":0}),('firewall_rule',{"syn_burst_cap":9}),('system_power',{"action":"reboot"}),('system_power',{"action":"reboot","discard_drafts":True}),('tls_cert',{"cert_list_hex":"00","cert_count":1}),('about',{})): yield tool(n,x,t)
    for f in ("/area/in.txt","/area/b/in.html","/areas.txt","/area.txt","/area","/area/","/area/none","/area/draft.txt","/outside.txt","/index.html","/"):
        yield tool('get_file',{"path":f},t); yield tool('get_file',{"path":f,"source":"staged"},t); yield tool('get_file',{"path":f,"source":"staged","principal":1},t); yield http('GET','/_adamant/site'+f,b'',t); yield tool('ns_walk',{"path":"/web"+f},t); yield tool('ns_walk',{"path":"/dump/0/web"+f},t); yield tool('put_file',{"path":f,"content":"w"},t); yield tool('edit_file',{"path":f,"old":"w","new":"ww"},t); yield http('PUT','/_adamant/site'+f,b'rest',t); yield http('DELETE','/_adamant/site'+f,b'',t); yield tool('delete_file',{"path":f},t); yield tool('rollback',{"path":f},t)
    for q in ("orders/1","orders/2","orders","order-9","other","orders/none","none","orde","orders/","o\"q",""):
        yield tool('kv_get',{"key":q},t); yield http('GET','/_adamant/kv/'+q.replace('"','%22'),b'',t); yield tool('ns_walk',{"path":"/kv/"+q},t); yield tool('ns_walk',{"path":"/dump/0/kv/"+q},t); yield tool('kv_put',{"key":q,"value":"w"},t); yield http('PUT','/_adamant/kv/'+q.replace('"','%22'),b'7',t)
    for q in ("/","/web","/web/","/kv","/kv/","/dump","/dump/0","/dump/0/web","/dump/0/kv","/srv","/sys","/factotum/pub","/none"): yield tool('ns_walk',{"path":q},t)
    for m,q in (('GET','health'),('GET','status'),('POST','commit'),('POST','rollback'),('POST','config'),('POST','power')): yield http(m,'/_adamant/'+q,b'{}' if m=='POST' else b'',t)
    for op in range(0,9): yield acp(op,pl=b'orders/1',tok=t); yield acp(op,pl=b'orders/1',tok=None,seal=t[:69])
    yield rpc('initialize',{},t); yield rpc('tools/list',None,t); yield tool('put_file',{"path":"/area/in.txt","content":"last","commit":True},t); yield tool('kv_put',{"key":"orders/1","value":"last","commit":True},t); yield tool('commit',{},t); yield tool('list_files',{"source":"staged"}); yield tool('audit_logs'); yield tool('factotum',{"op":"revoke_all"}); yield tool('list_files',{},t)
def args(part):
    """Arguments that no tool has."""
    names=['about','status','list_files','get_file','search','put_file','delete_file','edit_file','configure','commit','rollback','snapshot_create','snapshot_restore','kv_get','kv_put','service_deploy','firewall_rule','audit_logs','system_power','ns_walk','factotum','rcpu_eval','plumb','kv_scan','tls_cert']
    s=yield from seal(3,1); long=lambda n:'n'*n
    for i,n in enumerate(names):
        if i%3!=part%3: continue
        for x in ({"nobody":1},{"proven":True},{"total_proven":True,"nobody":1},{"sig_valid":1},{"commit":"yes"},{"commit":1},{"commit":None},{"path":"/x","nobody":{"path":1}},{"nobody":[{"a":1},"}"],"path":"/x"},{long(62):1},{long(63):1},{"\u00e9":1},{"a\"b":1},{"a\\":1},{"":1},{"Path":"/x"},{"path ":"/x"},{"type":1},{"properties":{}},{"prin":1}): yield tool(n,x)
        for t in (s,None): yield tool(n,{"nobody":1},t)
        for raw in ('{"a\\u0062":1}','{ "nobody" : 1 }','{"path":"/x" , "nobody":2}','{"path":{"nobody":1},"zz":1}','{}',' { } ','null','[]','5','{"nobody":1','{"nobody":1,"nobody":1}'): yield http('POST','/mcp','{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"adamant_'+n+'","arguments":'+raw+'}}',OWN)
    if part==0:
        for p in ('config','commit','rollback','power'):
            for t in (OWN,s,None):
                for b in ('{"nobody":1}','{"proven":true}','{"disk_enc":true}','{"csp_strict":true,"nobody":1}','{"principal":1,"nobody":1}','{"action":"dance","nobody":1}','{"action":"dance","proven_total":true}','{"commit":1}','{"path":"/x","slot":1}','','x','[]','null','"x"','{} {}','{"a":1,"a":1}',' ','{"nobody":1}'+' '*9): yield http('POST','/_adamant/'+p,b,t); yield http('POST','/_baifai/'+p,b,t)
        yield tool('audit_logs')
def walks(part):
    yield tool('put_file',{"path":"/w.txt","content":"w"}); yield tool('kv_put',{"key":"k/1","value":"1"}); yield dep('/api/w',1,commit=True); yield tool('snapshot_create'); yield tool('put_file',{"path":"/w.txt","content":"ww"}); yield tool('kv_put',{"key":"k/2","value":"2"}); yield tool('commit'); yield tool('snapshot_create'); yield tool('put_file',{"path":"/w.txt","content":"draft"})
    who_=[OWN]
    for ns,rt in ((255,1),(1,1),(4,1),(5,1),(6,3),(128,1),(208,1),(255,510)): who_.append((yield from seal(ns,rt)))
    P=['/','','//','/x','web','/web','/web/','/web/w.txt','/web//w.txt','/web/index.html','/webs','/web?','/kv','/kv/','/kv/k','/kv/k/1','/kvx','/dump','/dump/','/dump/0','/dump/0/','/dump/1','/dump/2','/dump/7/','/dump/8','/dump/9/','/dump/00','/dump/0x','/dump/x','/dump/0/w','/dump/0/web','/dump/0/web/','/dump/0/web/w.txt','/dump/1/web/w.txt','/dump/2/web','/dump/0/web/none','/dump/0/kv','/dump/0/kv/','/dump/0/kv/k','/dump/0/kv/k/1','/dump/0/kv/k/2','/dump/1/kv/k/2','/dump/0/srv','/dump/0/dump','/dump/0/webx','/dump/:/web','/dump/a/kv/x','/dump/0//web','/factotum','/factotum/','/factotum/pub','/factotum/pub/','/factotum/priv','/factotum/private/x','/factotum/x','/srv','/srv/','/srv/api','/net','/net/','/net/status','/net/status/','/net/x','/plumb','/plumb/','/plumb/1','/sys','/sys/','/sys/status','/sys/audit','/sys/audit/','/sys/x','/Web','/w']
    for i,t in enumerate(who_):
        if i%3!=part: continue
        for p in P: yield tool('ns_walk',{"path":p},t)
        for p in ('/','/web','/web/w.txt','/kv/k/1','/dump/0/web/w.txt','/dump','/srv','/net','/sys/audit','/factotum/pub','/factotum/priv','/plumb','/x'):
            for o in ('read','write','export_secret','other',5): yield tool('ns_walk',{"path":p,"op":o},t)
    yield tool('ns_walk',{"path":"/"},None); yield tool('ns_walk',{"path":"/web"},None)
def says(part):
    """Texts that depend on who asks, and names in the audit log."""
    who_=[None,OWN,BOOT]
    for ns,rt,x in ((255,511,{}),(1,3,{"ttl_s":600}),(2,1,{}),(0,0,{}),(128,1,{}),(130,1,{}),(129,1,{})): who_.append((yield from seal(ns,rt,**x)))
    for t in who_:
        for m in ('initialize','tools/list','resources/list'): yield rpc(m,{},t)
        for x in ({},{"full":True},{"full":False},{"full":None},{"full":1},{"full":"true"},{"full":True,"x":1})[:2 if t is BOOT else 7]: yield tool('status',x,t)
        yield http('GET','/_adamant/health',b'',t); yield http('GET','/_baifai/status',b'',t)
    for q in ('','overview','changes','rights','architecture','plan9','security','security-proofs','protocols','mcp','acp','aws','aws-quickstart','Overview','overvie','overviews','change','right','none','a'*48,5,None):
        yield tool('about',{"topic":q},None); yield rpc('resources/read',{"uri":"adamant://%s"%q},None); yield rpc('resources/read',{"uri":q},OWN)
    for n in (1,2,40,44,45,46,47,48,49,50,51,52,53,54,55,120,121,122,123,124):
        for c in ('n','\u00e9','\U0001f642'): f='/'+(c*n)[:138]; yield tool('put_file',{"path":f,"content":"x"}); yield tool('delete_file',{"path":f}); yield tool('kv_put',{"key":f[1:],"value":"x"})
        if n%3==0: yield tool('audit_logs')
    for f in ('/a b /kv/x','/a /web','/ /x','/q"\\/z'): yield tool('put_file',{"path":f,"content":"x"}); yield tool('delete_file',{"path":f}); yield tool('kv_put',{"key":f,"value":"x"}); yield tool('kv_put',{"key":f[1:],"value":"x"}); yield http('PUT','/_adamant/site'+f.replace(' ','%20'),b'x',OWN)
    yield tool('put_file',{"path":"/last.txt","content":"x"}); yield tool('rollback',{"path":"/last.txt"}); yield tool('rollback',{"path":"/last.txt"}); yield tool('rollback')
    for t in who_: yield tool('audit_logs',{},t); yield tool('ns_walk',{"path":"/sys/audit"},t)
def finds(part):
    """Search, and who wrote what is not durable yet, in three parts."""
    a=yield from seal(3,11); b=yield from seal(3,11); web=yield from seal(1,1); kv=yield from seal(2,11); blind=yield from seal(3,10); w=yield from seal(1,1,path="/web/area/"); k_=yield from seal(3,1); r=yield from seal(2,1)
    find=lambda text,t=OWN,**x: tool('search',{"text":text,**x},t)
    if part==0:
        long="é"*70+"needle"+"é"*150; files={"/area/a.txt":"one needle\nno\nneedle needle\n\nlast needle","/area/b.txt":"needle","/c.txt":"\n\n\nneedle\n","/long.txt":"x"*300+"needle"+"y"*300+"\n"+"needle"+"z"*250+"\n"+"q"*250+"needle\n"+long,
            "/cut.txt":"\n".join("a"*i+"\U0001f642"*60+"needle"+"é€"*40 for i in range(8)),"/tab.txt":"a\tneedle\r\nb\"\\needle\r\n","/many.txt":"needle\n"*99,"/z.txt":"aaaaab\naaab\naab\n","/e.txt":""}
        for p,c in files.items(): yield http('PUT','/_adamant/site'+p,c.encode(),OWN)
        yield http('PUT','/_adamant/site/bin.dat',b'needle\0needle',OWN); yield http('PUT','/_adamant/site/bad.txt',b'needle \xff',OWN); yield tool('commit')
        for t in ("needle","needle\n","\n","\nneedle","e\nn","\n\n","é","\U0001f642","needleé","aab","ab\na","aaa","x"*128,"needle needle","Needle","\"","\\","\r\n","\t","<",">"," ","html","nothing"):
            for x in ({},{"source":"staged"},{"prefix":"/long"},{"prefix":"/area/"},{"prefix":"/none"},{"prefix":""},{"prefix":"area"}): yield find(t,**x)
        for x in ({},{"text":""},{"text":5},{"text":None},{"text":"x"*129},{"text":"é"*64},{"text":"é"*65},{"text":"a","source":"both"},{"text":"a","source":1},{"text":"a","prefix":1},{"text":"needle","prefix":"/"+"p"*139},{"text":"needle","prefix":"/"+"p"*140},{"text":"a","commit":True},{"text":"a","path":"/c.txt"},{"text":"\\u0000"},{"text":"\0"}): yield tool('search',x)
        yield tool('put_file',{"path":"/c.txt","content":"needle of a"},a); yield tool('delete_file',{"path":"/area/b.txt"},a); yield tool('put_file',{"path":"/area/new.txt","content":"needle\nneedle"},a); yield tool('put_file',{"path":"/area/b.txt","content":"needle of b"},b); yield tool('put_file',{"path":"/area/o.txt","content":"needle of the owner"})
        for t in (OWN,a,b,web,kv,blind,w,k_,None,NOSEAL):
            for x in ({},{"source":"staged"},{"source":"staged","prefix":"/area/"},{"prefix":"/c"}): yield find("needle",t,**x)
        yield http('PUT','/_adamant/site/big.txt',b'ab'*60000,a); yield tool('edit_file',{"path":"/big.txt","old":"b","new":"a"*9,"all":True},a); yield find("a"*127+"b",a,source="staged"); yield find("a"*128,a,source="staged",prefix="/big"); yield tool('edit_file',{"path":"/big.txt","old":"a"*50000+"b","new":"x"},a); yield tool('edit_file',{"path":"/big.txt","old":"a"*50000,"new":"x"},a); yield tool('edit_file',{"path":"/big.txt","old":"a"*50000,"new":"\nneedle","all":True},a); yield find("needle",a,source="staged",prefix="/big"); yield tool('get_file',{"path":"/big.txt","source":"staged"},a)
        yield tool('audit_logs')
    if part==1:
        who_=(OWN,a,b,web,kv,blind,r); see=lambda: [tool('kv_scan'),tool('kv_get',{"key":"k1"},a),http('GET','/_adamant/kv/k1',b'',kv),tool('ns_walk',{"path":"/kv/k"}),tool('kv_scan',{"prefix":"k"},b)]
        def seen():
            for q in see(): yield q
        for i,t in enumerate((OWN,a,b,kv,blind)): yield tool('kv_put',{"key":"k%d"%i,"value":"v"},t); yield http('PUT','/_adamant/kv/r%d'%i,b'v',t); yield acp(3,a0=2,pl=b'a%dv'%i,tok=t)
        yield from seen(); yield tool('kv_put',{"key":"k1","value":"w"},b); yield tool('kv_put',{"key":"k1","value":"w","cas_mode":2},a); yield tool('kv_put',{"key":"k1","value":"w","cas_mode":1,"expected_version":9999},a); yield tool('kv_put',{"key":"k1","value":"w"},r); yield from seen()
        for t in who_:
            yield tool('put_file',{"path":"/f%d.txt"%who_.index(t),"content":"f"},t); yield tool('put_file',{"path":"/both.txt","content":"x%d"%who_.index(t)},t); yield tool('commit',{},t); yield from seen(); yield tool('kv_put',{"key":"k%d"%who_.index(t),"value":"again"},b); yield tool('rollback',{},t)
        yield tool('put_file',{"path":"/p.txt","content":"p"},a); yield tool('kv_put',{"key":"p","value":"p"},a); yield tool('commit',{"principal":who(a)},b); yield tool('commit',{"principal":who(a)}); yield tool('commit',{"principal":who(a)}); yield from seen()
        yield tool('kv_put',{"key":"k1","value":"s"},a); yield tool('put_file',{"path":"/s.txt","content":"s"},a); yield tool('snapshot_create'); yield from seen(); yield tool('kv_put',{"key":"k1","value":"s2"},a); yield tool('ns_walk',{"path":"/dump/0/kv"}); yield tool('ns_walk',{"path":"/dump/0/kv/k1"}); yield tool('ns_walk',{"path":"/dump/0/kv/k"}); yield from seen()
        dump=yield from seal(7,75); yield tool('snapshot_create',{},dump); dump=yield from seal(4,75); yield tool('kv_put',{"key":"k1","value":"s3"},a); yield tool('snapshot_create',{},dump); yield tool('snapshot_restore',{"slot":0}); yield from seen(); yield tool('snapshot_restore',{"slot":0},a); yield tool('rollback',{},a); yield tool('put_file',{"path":"/own.txt","content":"o"}); yield tool('kv_put',{"key":"k3","value":"s4"},b); yield tool('snapshot_restore',{"slot":1}); yield from seen()
        for i in range(70): yield tool('kv_put',{"key":"n%d"%i,"value":"n"},(a,b,OWN)[i%3])
        yield tool('kv_scan'); yield tool('commit',{},kv); yield tool('kv_scan')
        yield dep('/api/count',2,public=True,kv_key="n1",kv_read=True,kv_write=True,plumb=True,commit=True); yield http('GET','/api/count?param=3'); yield from seen(); yield tool('kv_scan',{"prefix":"n1"}); yield tool('commit',{},web); yield tool('kv_scan',{"prefix":"n1"}); yield tool('rcpu_eval',{"handler_op":2,"kv_key":"n2"},OWN); yield tool('kv_get',{"key":"n2"})
        for i in range(3): yield tool('plumb',{"dst_port":i,"param":2}); yield tool('kv_get',{"key":"n1"})
        for n,x in (('kv_put',{"key":"k1","value":"z"}),('configure',{"cache_mode":2}),('put_file',{"path":"/y.txt","content":"y"})): yield tool('kv_put',{"key":"k2","value":"z"},b); yield tool(n,{**x,"commit":True}); yield from seen(); yield tool('kv_get',{"key":"k2"})
        yield tool('kv_put',{"key":"k2","value":"z"},b); yield http('POST','/_adamant/commit',b'',OWN); yield tool('kv_get',{"key":"k2"}); yield tool('kv_put',{"key":"k2","value":"z"},b); yield acp(6); yield tool('kv_get',{"key":"k2"}); yield tool('kv_put',{"key":"k2","value":"z"},b); yield tool('rollback',{},b); yield tool('kv_get',{"key":"k2"}); yield rotate(OWN+"-next",OWN); yield tool('kv_scan',{},OWN+"-next")
        kvs=yield from seal(2,11,tok=OWN+"-next",path="/kv/k*"); yield tool('kv_put',{"key":"k5","value":"l"},kvs); yield tool('kv_put',{"key":"n5","value":"l"},b); yield tool('kv_scan',{},kvs); yield tool('commit',{},kvs); yield tool('kv_scan',{},kvs)
    if part==2:
        R=random.Random(5)
        for n in range(45):
            ab=R.choice(["ab\n","abc \n","aé€\U0001f600\n",'a"\\/\n\r\t',"aab"]); rand=lambda lo,hi: "".join(R.choice(ab) for _ in range(R.randint(lo,hi)))
            for i in range(3): yield http('PUT','/_adamant/site/%s%d.txt'%(R.choice(['x','y','docs/']),i),rand(0,R.choice([5,60,900])).encode(),R.choice([OWN,a]))
            for _ in range(3): yield find(rand(1,R.choice([1,2,4,30])),R.choice([OWN,a]),source=R.choice(["live","staged"]),**R.choice([{},{"prefix":"/x"},{"prefix":"/docs/"}])); yield tool('edit_file',{"path":"/x%d.txt"%R.randrange(3),"old":rand(1,3),"new":rand(0,4),"all":R.random()<.7},R.choice([OWN,a]))
            if n%4==3: yield tool(R.choice(['commit','rollback']),{},R.choice([OWN,a]))
        yield tool('audit_logs')
def fuzz(seed):
    R=random.Random(seed); paths=['/f%d.%s'%(i,e) for i,e in enumerate(['txt','html','js','css','json','svg','bin','xml'])]+['/index.html','/docs/index.html','/404.html','/d/e/index.html']; keys=['k%d'%i for i in range(7)]+['deep/key/9','c1']; bl=[True,False]
    def txt(n): return ''.join(R.choice('ab \n"\\é→01{}<') for _ in range(n))
    seals=[]
    for ns,rt in ((3,11),(33,3),(255,511)): seals.append((yield from seal(ns,rt)))
    for p,rt in (("/web/d/*",11),("/kv/k*",11),("/web/f1.html",3)): seals.append((yield from seal(1 if p[1]=='w' else 2,rt,path=p)))
    ids=[1]+[who(t) for t in seals]; tags=[]
    any_=lambda: R.choice([OWN]*5+seals)
    while True:
        k=R.randrange(26)
        if k<4: yield tool('put_file',{"path":R.choice(paths),"content":txt(R.choice([0,1,7,8,9,40,300,1500])),"commit":R.choice([True,False,False])},any_())
        elif k<5: yield tool('delete_file',{"path":R.choice(paths),"commit":R.choice(bl)},any_())
        elif k<8: yield tool('kv_put',{"key":R.choice(keys),"value":txt(R.choice([0,1,3,16,90])) if R.random()<.6 else str(R.randrange(10**R.randrange(1,20))),"cas_mode":R.choice([0,0,0,1,2]),"expected_version":R.randrange(4),"commit":R.random()<.2},any_())
        elif k<9: yield tool(R.choice(['commit','rollback','snapshot_create','commit']),{},any_())
        elif k<10: yield tool('snapshot_restore',{"slot":R.randrange(4)})
        elif k<11: yield tool('service_deploy',{"route":"/api/r%d"%R.randrange(5),"kv_key":R.choice(keys+['']),"handler_op":(h:=R.randrange(1,8)),"module_sha256":HANDLERS[h-1],"public":R.choice(bl),"plumb":R.choice(bl),"kv_read":R.choice(bl),"kv_write":R.choice(bl),"commit":R.random()<.3},any_())
        elif k<14: yield http(R.choice(['GET','POST']),"/api/r%d?param=%d"%(R.randrange(6),R.randrange(10**R.randrange(1,19))))
        elif k<16: yield http(R.choice(['GET','HEAD']),R.choice(paths+['/','/docs','/d/e']),h=R.choice([[],['Range: bytes=%d-%d'%(R.randrange(50),R.randrange(90))]]))
        elif k<17: yield http('PUT','/_adamant/site'+R.choice(paths),txt(R.randrange(200)),OWN)
        elif k<18: yield tool('rcpu_eval',{"handler_op":R.randrange(1,8),"param":R.randrange(1000),"kv_key":R.choice(keys)})
        elif k<19: yield tool(R.choice(['list_files','kv_scan','audit_logs']))
        elif k<21: yield tool('edit_file',{"path":R.choice(paths),"old":R.choice(['a','b ','01','é','<','{<']),"new":txt(R.choice([0,1,5])),"all":R.choice(bl),**({"if_etag":R.choice(tags)} if tags and R.random()<.4 else {}),"commit":R.random()<.2},any_())
        elif k<22:
            r=yield tool('get_file',{"path":R.choice(paths),"source":R.choice(['live','staged'])},any_())
            if isok(r): tags=(tags+[etag(r)])[-4:]
        elif k<23: yield tool('list_files',{"source":"staged"},any_()); yield tool('status',{},any_())
        elif k<24 and R.random()<.5: yield tool('search',{"text":R.choice(['a','b ','01','é','<','\n','0\n']),"prefix":R.choice(['','/f','/d/']),"source":R.choice(['live','staged'])},any_()); yield tool('kv_scan',{},any_()); yield tool('status',{"full":R.choice([True,False])},any_())
        elif k<24: yield tool(R.choice(['commit','rollback']),{"principal":R.choice(ids)},any_())
        elif k<25: yield tool('rollback',{"path":R.choice(paths)},any_())
        elif tags and R.random()<.5: yield tool('put_file',{"path":R.choice(paths),"content":txt(9),"if_etag":R.choice(tags)},any_())
        elif R.random()<.3: yield tool('plumb',{"dst_port":R.randrange(6),"param":R.randrange(99)},any_())
        else: yield tool('ns_walk',{"path":R.choice(['/kv/','/srv','/dump/0/www'+R.choice(paths),'/dump/1/kv/'+R.choice(keys),'/web'+R.choice(paths)])})
def web_part(part,n=5):
    g=web(0); req=next(g); i=0; tag=None
    tag=yield http('GET','/')
    while True:
        need = req==http('GET','/')
        if i%n==part: r=yield req
        else: r=tag
        i+=1
        try: req=g.send(r)
        except StopIteration: return
def admin_ro(part,n=3):
    g=admin(0); i=0; first=[]
    for req in g:
        if b'site/a.txt HTTP' in req and req.startswith(b'PUT'): return
        if i%n==part: yield req
        i+=1
def admin_rw(seed):
    on=False
    for req in admin(0):
        if b'site/a.txt HTTP' in req and req.startswith(b'PUT'): on=True
        if on: yield req
def snapx(seed):
    yield tool('commit')
    for i in range(9): yield tool('snapshot_create')
    yield tool('status')
def second(seed):
    """What the second review of the fixes changed (docs/REVIEW_STATUS.md, R-1 to R-7)."""
    web=yield from seal(1,10); kv=yield from seal(2,10); dump=yield from seal(4,8); power=yield from seal(128,128); both=yield from seal(255,136)
    # R-3: results of services are uncommitted and block nobody.
    yield dep('/api/count',2,public=True,kv_key="hits",kv_read=True,kv_write=True); yield tool('commit'); yield tool('status')
    yield http('GET','/api/count'); yield tool('status'); yield tool('rollback',{},web); yield tool('status'); yield tool('kv_get',{"key":"hits"})
    yield tool('commit',{},web); yield tool('status'); yield http('GET','/api/count'); yield tool('kv_put',{"key":"x","value":"1"}); yield tool('commit',{},web); yield tool('commit',{},kv)
    # R-1: a snapshot commits what is staged and keeps it.
    yield http('PUT','/_adamant/site/page.html',b'first',OWN); yield tool('snapshot_create',{},dump); yield tool('snapshot_create'); yield tool('status'); yield tool('ns_walk',{"path":"/dump/0/web/page.html"}); yield http('GET','/page.html')
    # R-2: more versions are reserved and nothing else is committed, into either ring.
    yield tool('put_file',{"path":"/page.html","content":"draft"}); yield tool('configure',{"csp_strict":False}); yield tool('firewall_rule',{"deny_ipv4":3405803785,"deny_mask":4294967295})
    for n in range(3): yield UsedUp(tool('kv_put',{"key":"n","value":str(n)},kv)); yield tool('status')
    yield UsedUp(http('GET','/api/count')); yield tool('status'); yield http('GET','/page.html'); yield tool('snapshot_create'); yield UsedUp(tool('kv_put',{"key":"n","value":"last","commit":True})); yield tool('status')
    # R-5: text only.
    for name,b in (('t.txt','tab\t, line\r\n, "quoted" \\ \u00e9 \U0001f642 \x7f'.encode()),('nul.bin',b'a\0b'),('esc.bin',b'\x1b[0m'),('ff.bin',b'\xff'),('cut.bin',b'\xf0\x9f\x99'),('none.txt',b'')):
        yield http('PUT','/_adamant/site/'+name,b,OWN); yield tool('get_file',{"path":"/"+name,"source":"staged"}); yield tool('commit'); yield tool('get_file',{"path":"/"+name}); yield tool('ns_walk',{"path":"/web/"+name}); yield http('GET','/'+name)
    for b,k in ((b'a\xff',1),(b'a\xc3',1),(b'a\xed\xa0\x80',1),(b'\xffv',1),(b'a\xc3\xa9',2),('a\u00e9\U0001f642'.encode(),1),(b'ab',3),(b'\xffb',3)): yield acp(3,a0=k,pl=b); yield acp(3,fl=1,a0=k,a1=1<<32,pl=b)
    yield tool('kv_scan',{"prefix":""})
    # R-7: numbers in a range do not wrap.
    big=1<<64
    for r in (f"{big}-",f"{big+5}-{big+9}",f"{10*big}-","9"*60+"-",f"0-{big+3}",f"5-{big}",f"-{big+3}",f"-{big}","0-3","-3",f"{1<<56}-",f"{(1<<56)-1}-",f"0-{1<<56}","-0","3-2"): yield http('GET','/index.html',h=['Range: bytes='+r])
    # R-6: a restart without a commit drops what is uncommitted.
    yield tool('put_file',{"path":"/draft.html","content":"x"})
    for t in (power,(yield from seal(128,136))):
        for c in (False,True): yield tool('system_power',{"action":"reboot","commit":c},t); yield http('POST','/_adamant/power',json.dumps({"action":"reboot","commit":c}),t)
    yield tool('system_power',{"action":"reboot","commit":False},both)
def tail9(seed):
    yield tool('configure',{"csp_strict":False,"cache_mode":3,"commit":True}); yield tool('snapshot_create'); yield tool('ns_walk',{"path":"/dump/0/web/index.html"}); yield tool('ns_walk',{"path":"/dump/0/web/none"}); yield tool('ns_walk',{"path":"/dump/1/web/index.html"}); yield tool('audit_logs'); yield tool('kv_put',{"key":"s","value":"9","commit":True}); yield tool('snapshot_create'); yield tool('ns_walk',{"path":"/dump/1/kv/s"}); yield tool('snapshot_restore',{"slot":0}); yield tool('kv_get',{"key":"s"}); yield tool('status')
def seals(part,n=4):
    # Delegated seals of different strength on every REST route, and on the MCP tools that print status.
    caps=[]
    for ns,rt in ((1,1),(1,11),(255,1),(255,511),(128,64),(2,3),(128,128),(163,8))[part::n]: caps.append((yield from seal(ns,rt)))
    for c in caps:
        for m,p,b in (('GET','health',b''),('GET','status',b''),('PUT','site/s.html',b'<p>s</p>'),('GET','site/s.html',b''),('GET','site/index.html',b''),('DELETE','site/s.html',b''),('PUT','kv/s',b'1'),('GET','kv/s',b''),('POST','commit',b'{}'),('POST','rollback',b'{}'),('POST','nope',b'{}'),('POST','config',b'{"csp_strict":true}'),('POST','config',b'{"firewall_enabled":true}'),('POST','config',b'{"cache_mode":1,"commit":true}')):
            yield http(m,'/_adamant/'+p,b,c)
        for n_,a in (('status',{}),('list_files',{}),('configure',{"csp_strict":True}),('commit',{}),('ns_walk',{"path":"/web"}),('ns_walk',{"path":"/sys"}),('put_file',{"path":"/q.txt","content":"q","commit":True}),('kv_put',{"key":"q","value":"q","commit":True})): yield tool(n_,a,c)
        yield tool('kv_put',{"key":"staged-by-the-owner","value":"1"}); yield http('PUT','/_adamant/site/o.txt',b'o',OWN)
        yield tool('commit',{},c); yield tool('rollback',{},c); yield tool('snapshot_create',{},c); yield tool('commit')
    for c in caps:
        yield rotate("delegated-takeover-of-this-machine",c,path='/_baifai/config')
        yield http('GET','/_adamant/status',b'',OWN)
        yield http('GET','/_adamant/status',b'',"delegated-takeover-of-this-machine")
    for c in caps: yield http('POST','/_adamant/power',b'{"action":"reboot"}',c)
def owner(seed):
    # Only the owner token may replace the owner token. The outcome is asserted here as well, because
    # comparing two builds cannot show a rule that both of them miss.
    new,second,third="delegated-takeover-of-this-machine","second-owner-token-of-this-machine","third-owner-token-of-this-machine"
    two=lambda t:{"rotate_token":t,"rotate_token_confirm":t}
    full=yield from seal(255,511); adm=yield from seal(144,72); snap=yield from seal(47,72)
    yield tool('commit'); yield tool('snapshot_create')
    # The status names the uptime of the machine, and a second may pass between the two.
    keep=lambda r:{k:{x:y for x,y in v.items() if x!='uptime_s'} if k=='you' else v for k,v in json.loads(body(r)).items() if k!='http_requests' and not k.startswith('audit')}
    before=keep((yield http('GET','/_adamant/health',b'',OWN)))
    for c in (full,adm):
        for a in (two(new),{"csp_strict":True,"cache_mode":2,"firewall_enabled":False,"acme_token":"t","acme_key_auth":"t.v",**two(new)},two("short"),two(""),{"rotate_token":new}):
            for pre in ('_adamant','_baifai'): assert st((yield http('POST',f'/{pre}/config',json.dumps(a).encode(),c)))==403,a
            r=yield tool('configure',dict(a,commit=True),c); assert not isok(r) and data(r)["status"]==403,a
        assert st((yield http('GET','/_adamant/status',b'',new)))==401
        now=keep((yield http('GET','/_adamant/health',b'',OWN))); assert now==before,(before,now)
    for c in (full,adm):
        assert st((yield http('POST','/_adamant/config',b'{"csp_strict":true,"cache_mode":1}',c)))==200
        assert isok((yield tool('configure',{"firewall_enabled":True},c)))
    assert isok((yield tool('configure',two(second))))
    for tok,want in ((OWN,401),(second,200)): assert st((yield http('GET','/_adamant/status',b'',tok)))==want
    # Restoring a snapshot taken under the first token must not bring that token back.
    assert isok((yield tool('snapshot_restore',{"slot":0},snap)))
    for tok,want in ((OWN,401),(second,200)): assert st((yield http('GET','/_adamant/status',b'',tok)))==want
    assert st((yield rotate(third,second)))==200
    for tok,want in ((second,401),(third,200)): assert st((yield http('GET','/_adamant/status',b'',tok)))==want
def boot(seed):
    # The one-time token of the console sets the owner token and does nothing else.
    for m,p in (('GET','/_adamant/status'),('PUT','/_adamant/site/x.txt'),('POST','/_adamant/commit'),('POST','/_adamant/power'),('GET','/_adamant/kv/x'),('GET','/'),('GET','/_adamant/health')): yield http(m,p,b'',BOOT)
    for n,a in (('status',{}),('list_files',{}),('put_file',{"path":"/x.txt","content":"x"}),('commit',{}),('factotum',{"op":"mint_cap"}),('configure',{"csp_strict":True}),('audit_logs',{}),('about',{})): yield tool(n,a,BOOT)
    for op in range(0,8): yield acp(op,tok=BOOT)
    yield http('POST','/_adamant/config','{"csp_strict":true}',BOOT); yield rotate(OWN,BOOT,OWN+'x'); yield rotate('short',BOOT); yield rotate(BOOT,BOOT); yield rotate(OWN,None); yield rotate(OWN,'wrong'); yield Clear(rotate(OWN,BOOT)); yield http('GET','/_adamant/status',b'',BOOT)
    assert st((yield rotate(OWN,BOOT)))==200
    assert st((yield rotate(OWN+'2',BOOT)))==401
    yield http('GET','/_adamant/status',b'',BOOT); yield http('GET','/_adamant/status',b'',OWN); yield tool('audit_logs')
def clear(seed):
    # Over cleartext nothing but public content is served, whatever credential comes along.
    s=yield from seal(255,511); yield dep('/api/pub',3,public=True); yield dep('/api/priv',3); yield tool('commit')
    for t in (None,OWN,s,'wrong'):
        for m,p in (('GET','/'),('GET','/docs'),('GET','/none'),('GET','/api/pub?param=2'),('GET','/api/priv?param=2'),('GET','/api/pub?param=2&fault=1'),('GET','/metrics'),('GET','/_adamant/health'),('GET','/_adamant/status'),('PUT','/_adamant/site/x.txt'),('GET','/_adamant/kv/x'),('POST','/_adamant/commit'),('POST','/_adamant/power'),('GET','/mcp'),('GET','/.well-known/adamant.json'),('GET','/llms.txt')): yield Clear(http(m,p,b'',t))
        for n,a in (('about',{}),('status',{}),('list_files',{}),('put_file',{"path":"/x.txt","content":"x"})): yield Clear(tool(n,a,t))
        yield Clear(rpc('tools/list',{},t)); yield Clear(rpc('initialize',{},t)); yield Clear(acp(1,tok=t)); yield Clear(acp(2,pl=b'x',tok=t)); yield Clear(rotate('x'*40,t))
    yield Clear(acp(1,tok=None,seal=s)); yield acp(1,tok=None,seal=s); yield http('GET','/_adamant/status',b'',OWN); yield tool('audit_logs')
def wrong(seed):
    # Wrong credentials are limited; the right one is still accepted, and time gives new attempts.
    for i in range(14): yield http('GET','/_adamant/status',b'','wrong-%d'%i)
    for i in range(80): yield Soon(http('GET','/_adamant/status',b'',OWN if i%8==5 else 'wrong'))
    yield Later(http('GET','/_adamant/status',b'',OWN))
    for i in range(14): yield http('GET','/_adamant/status',b'','wrong-%d'%i)
    yield http('GET','/_adamant/status',b'',OWN); yield tool('status',{},'wrong'); yield tool('list_files',{},'wrong'); yield acp(1,tok='wrong'); yield http('GET','/',b'','wrong')
    yield Later(http('GET','/_adamant/status',b'','wrong-again')); yield http('GET','/_adamant/status',b'',OWN)
    for i in range(30): yield http('PUT','/_adamant/site/x.txt',b'x',None)
    yield tool('audit_logs')
    for i in range(3): yield Later(http('PUT','/_adamant/site/x.txt',b'x',None))
    for i in range(70): yield tool('configure',{"cache_mode":i%4})
    for i in range(20): yield http('POST','/_adamant/commit',b'','wrong')
    yield tool('audit_logs'); yield tool('snapshot_create'); yield tool('commit'); yield tool('snapshot_restore',{"slot":0}); yield tool('audit_logs')
S=dict(finds=finds,drafts=drafts,power=power,limited=limited,args=args,walks=walks,says=says,boot=boot,second=second,clear=clear,wrong=wrong,owner=owner,seals=seals,snapx=snapx,tail9=tail9,web=web_part,admro=admin_ro,admrw=admin_rw,admin=admin,mcp1=mcp1,mcp2=mcp2,fac=fac,acp=acps,fuzz=fuzz)
