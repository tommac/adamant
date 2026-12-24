"""Request scenarios for the ARM64 comparison. Each generator yields raw HTTP requests and
receives the raw response, so later requests can depend on earlier answers."""
import json, random, struct
OWN = "owner-token-for-the-comparison-01"
HANDLERS, PUB = [], b""        # digests of the built-in handlers, and the P-256 key of the machine being recorded
NOSEAL = "cap_" + "0" * 32 + "_" + "0" * 32
class Clear(bytes): "A request that arrives over cleartext HTTP."
class Later(bytes): after = 3600.0      # seconds since the request before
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
def fuzz(seed):
    R=random.Random(seed); paths=['/f%d.%s'%(i,e) for i,e in enumerate(['txt','html','js','css','json','svg','bin','xml'])]+['/index.html','/docs/index.html','/404.html','/d/e/index.html']; keys=['k%d'%i for i in range(7)]+['deep/key/9','c1']; bl=[True,False]
    def txt(n): return ''.join(R.choice('ab \n"\\é→01{}<') for _ in range(n))
    seals=[]
    for ns,rt in ((3,11),(33,3),(255,511)): seals.append((yield from seal(ns,rt)))
    who=lambda: R.choice([OWN]*6+seals)
    while True:
        k=R.randrange(20)
        if k<4: yield tool('put_file',{"path":R.choice(paths),"content":txt(R.choice([0,1,7,8,9,40,300,1500])),"commit":R.choice([True,False,False])},who())
        elif k<5: yield tool('delete_file',{"path":R.choice(paths),"commit":R.choice(bl)},who())
        elif k<8: yield tool('kv_put',{"key":R.choice(keys),"value":txt(R.choice([0,1,3,16,90])) if R.random()<.6 else str(R.randrange(10**R.randrange(1,20))),"cas_mode":R.choice([0,0,0,1,2]),"expected_version":R.randrange(4),"commit":R.random()<.2},who())
        elif k<9: yield tool(R.choice(['commit','rollback','snapshot_create','commit']),{},who())
        elif k<10: yield tool('snapshot_restore',{"slot":R.randrange(4)})
        elif k<11: yield tool('service_deploy',{"route":"/api/r%d"%R.randrange(5),"kv_key":R.choice(keys+['']),"handler_op":(h:=R.randrange(1,8)),"module_sha256":HANDLERS[h-1],"public":R.choice(bl),"plumb":R.choice(bl),"kv_read":R.choice(bl),"kv_write":R.choice(bl),"commit":R.random()<.3},who())
        elif k<14: yield http(R.choice(['GET','POST']),"/api/r%d?param=%d"%(R.randrange(6),R.randrange(10**R.randrange(1,19))))
        elif k<16: yield http(R.choice(['GET','HEAD']),R.choice(paths+['/','/docs','/d/e']),h=R.choice([[],['Range: bytes=%d-%d'%(R.randrange(50),R.randrange(90))]]))
        elif k<17: yield http('PUT','/_adamant/site'+R.choice(paths),txt(R.randrange(200)),OWN)
        elif k<18: yield tool('rcpu_eval',{"handler_op":R.randrange(1,8),"param":R.randrange(1000),"kv_key":R.choice(keys)})
        elif k<19: yield tool(R.choice(['list_files','kv_scan','audit_logs']))
        elif R.random()<.3: yield tool('plumb',{"dst_port":R.randrange(6),"param":R.randrange(99)},who())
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
    keep=lambda r:{k:v for k,v in json.loads(body(r)).items() if k!='http_requests' and not k.startswith('audit')}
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
    yield http('GET','/_adamant/status',b'',OWN); yield tool('status',{},'wrong'); yield tool('list_files',{},'wrong'); yield acp(1,tok='wrong'); yield http('GET','/',b'','wrong')
    yield Later(http('GET','/_adamant/status',b'','wrong-again')); yield http('GET','/_adamant/status',b'',OWN)
    for i in range(30): yield http('PUT','/_adamant/site/x.txt',b'x',None)
    yield tool('audit_logs')
    for i in range(3): yield Later(http('PUT','/_adamant/site/x.txt',b'x',None))
    for i in range(70): yield tool('configure',{"cache_mode":i%4})
    for i in range(20): yield http('POST','/_adamant/commit',b'','wrong')
    yield tool('audit_logs'); yield tool('snapshot_create'); yield tool('commit'); yield tool('snapshot_restore',{"slot":0}); yield tool('audit_logs')
S=dict(boot=boot,second=second,clear=clear,wrong=wrong,owner=owner,seals=seals,snapx=snapx,tail9=tail9,web=web_part,admro=admin_ro,admrw=admin_rw,admin=admin,mcp1=mcp1,mcp2=mcp2,fac=fac,acp=acps,fuzz=fuzz)
