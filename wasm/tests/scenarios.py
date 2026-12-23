"""Request scenarios for the ARM64 comparison. Each generator yields raw HTTP requests and
receives the raw response, so later requests can depend on earlier answers."""
import json, random, struct
IID="i-0ad4a2027beac0ef1"
def http(m,p,body=b'',tok=None,h=(),host='adamant.local',cl=True):
    if isinstance(body,str): body=body.encode()
    s=f"{m} {p} HTTP/1.1\r\nHost: {host}\r\n"
    if tok: s+=f"Authorization: Bearer {tok}\r\n"
    for x in h: s+=x+"\r\n"
    if cl and (body or m in('POST','PUT')): s+=f"Content-Length: {len(body)}\r\n"
    return s.encode()+b"\r\n"+body
_id=[100]
def rpc(method,params=None,tok=IID,id=None):
    _id[0]+=1; o={"jsonrpc":"2.0","id":_id[0] if id is None else id,"method":method}
    if params is not None: o["params"]=params
    return http('POST','/mcp',json.dumps(o),tok,["Content-Type: application/json"])
def tool(n,a=None,tok=IID,pre='adamant_'): return rpc('tools/call',{"name":pre+n,"arguments":a or {}},tok)
def acp(op,fl=0,a0=0,a1=0,pl=b'',tok=IID,meta=0,mac=0,magic=0x504341544E4D4441,plen=None):
    f=struct.pack('<QIIQQQQQQ',magic,op,fl,meta,mac,a0,a1,0,len(pl) if plen is None else plen)+pl
    return http('POST','/_acp',f,tok,["Content-Type: application/octet-stream"])
def body(r): return r.split(b"\r\n\r\n",1)[1]
def data(r): return json.loads(json.loads(body(r))["result"]["content"][0]["text"])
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
    for t in (None,IID,'wrong','cap_0000000000000000_0000000000000000'):
        for m in ('GET','POST','PUT','DELETE','HEAD','OPTIONS'):
            for s in ('health','status','config','commit','rollback','power?','kv/a','site/x.txt','zzz',''):
                if s.startswith('power') and t==IID: continue
                if t in('wrong','cap_0000000000000000_0000000000000000') and m not in('GET','PUT'): continue
                yield http(m,'/_adamant/'+s.rstrip('?'),b'',t)
    P=lambda m,p,b=b'': http(m,'/_adamant/'+p,b,IID)
    for p in ('site/a.txt','site/b/index.html','site/c.JS','site/mcp','site/mcp/x','site/mcpx','site/api/q','site/_adamant/x','site/_x','site/x/','site/x//y','site/x..y','site/'+'q'*122,'site/'+'q'*123,'site/a"b','site/a\\b','site/ü','site/k.woff2','site/k.','site/.png','site/z.wasm','site/a.txt'): yield P('PUT',p,('body of '+p)*3)
    yield P('PUT','site/empty.txt',b''); yield P('GET','site/a.txt'); yield http('GET','/a.txt'); yield P('GET','status'); yield P('POST','commit'); yield http('GET','/a.txt'); yield http('GET','/b'); yield http('GET','/b/'); yield P('DELETE','site/a.txt'); yield P('DELETE','site/a.txt'); yield http('GET','/a.txt'); yield P('POST','rollback'); yield P('GET','site/a.txt'); yield P('DELETE','site/index.html'); yield P('POST','commit'); yield http('GET','/'); yield P('GET','status')
    for k,v in (('a',b'1'),('a',b'2'),('b/c',b'x'*300),('k'*64,b'z'),('k'*65,b'z'),('q"',b'1'),('',b'1'),('big',b'q'*17000),('a',b'')): yield P('PUT','kv/'+k,v); yield P('GET','kv/'+k)
    for b in ('{"csp_strict":false}','{"cache_mode":2}','{"csp_strict":true,"cache_mode":7,"firewall_enabled":false}','{"cache_mode": 1 }','{}','{"rotate_token":"short"}','{"acme_token":"tok_abcdef","acme_key_auth":"tok_abcdef.thumb"}'): yield P('POST','config',b); yield http('GET','/')
    yield http('GET','/.well-known/acme-challenge/tok_abcdef'); yield http('GET','/.well-known/acme-challenge/tok_abcdeg'); yield http('GET','/.well-known/acme-challenge/tok_abcdef',host='baifai.dev')
    yield P('POST','config','{"rotate_token":"a-new-owner-token"}'); yield P('GET','status'); yield http('GET','/_adamant/status',b'','a-new-owner-token'); yield http('POST','/_adamant/commit',b'','a-new-owner-token'); yield http('GET','/_baifai/status',b'','a-new-owner-token')
    yield http('POST','/_adamant/power','{"action":"shutdown"}','a-new-owner-token')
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
    for t in (None,IID):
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
    yield tool('ns_walk',{"path":"/dump/0/www/index.html"}); yield tool('audit_logs')
    for i in range(8): yield tool('snapshot_create')
def mcp2(seed):
    for a in ({"key":"n","value":"5"},{"key":"n","value":"6","cas_mode":1},{"key":"n","value":"7","cas_mode":2,"expected_version":2},{"key":"n","value":"7","cas_mode":2,"expected_version":1},{"key":"n2","value":"7","cas_mode":1},{"key":"n3","value":"7","cas_mode":2,"expected_version":0},{"key":"","value":"x"},{"key":"n"},{"value":"n"},{"key":"m","value":"q"*16384},{"key":"m2","value":"q"*16385},{"key":"n","value":"41","commit":True},{"key":"n","value":"41","cas_mode":9}): yield tool('kv_put',a); yield tool('kv_get',{"key":a.get("key","n")})
    for p in ('','n','n2','zz'): yield tool('kv_scan',{"prefix":p}) if p!='' or True else None
    yield tool('kv_scan',{}); yield tool('kv_get',{})
    for op in range(0,9): yield tool('service_deploy',{"route":f"/api/s{op}","kv_key":f"c{op}","handler_op":op,"proven_total":True})
    yield tool('service_deploy',{"route":"/api/u","proven_total":False}); yield tool('service_deploy',{"route":"/api/u"}); yield tool('service_deploy',{"route":"/x/u","proven_total":True}); yield tool('service_deploy',{"route":"/api/","proven_total":True}); yield tool('service_deploy',{"route":"/api/f","proven_total":True,"forbidden_effect":1}); yield tool('service_deploy',{"route":"/api/f","proven_total":True,"bf2_header_ok":0}); yield tool('service_deploy',{"route":"/api/nokv","proven_total":True,"commit":True})
    for q in ('/api/s1?param=5','/api/s1?param=7','/api/s2?param=3','/api/s3?param=9','/api/s4?param=4','/api/s5?param=6','/api/s6?param=2','/api/s7?param=8','/api/s1?fault=1','/api/s1?param=x','/api/s1?z=1','/api/nokv?param=12','/api/none?param=1','/api/s1'):
        yield http('GET',q)
    for b in ('{"param":11}','{"param":true}','{"x":1}','','{"param":-4}','{"param":"5"}','{"param":99999999999999999999}'): yield http('POST','/api/s2',b)
    yield http('HEAD','/api/s1?param=1'); yield http('DELETE','/api/s1'); yield http('GET','/metrics'); yield tool('status')
    for p,o in (('/www',None),('/www/',None),('/www/index.html',None),('/www/none',None),('/kv',None),('/kv/',None),('/kv/n',None),('/kv/c',None),('/dump',None),('/dump/0/kv/n',None),('/dump/9/kv/n',None),('/dump/0/x',None),('/factotum',None),('/factotum/priv',None),('/factotum/pub','export_secret'),('/net',None),('/net/tcp',None),('/srv',None),('/srv/0',None),('/sys',None),('/sys/x','write'),('/proc',None),('/zzz',None),('zzz',None),('/',None),('/kv/n','write'),('/www/x','write'),('/dump/0','write'),('/dump/0/kv/n','write')):
        a={"path":p}; 
        if o: a["op"]=o
        yield tool('ns_walk',a)
    yield tool('ns_walk',{}); yield tool('firewall_rule',{"deny_ipv4":3405803776,"deny_mask":4294967040,"syn_burst_cap":300}); yield tool('firewall_rule',{}); yield tool('plumb',{"dst_port":0,"param":3}); yield tool('plumb',{"dst_port":1}); yield tool('plumb',{"dst_port":15}); yield tool('plumb',{"dst_port":99}); yield tool('plumb',{})
    for a in ({"proven_total":True},{"proven_total":False},{},{"proven_total":True,"handler_op":1,"param":4,"kv_key":"n"},{"proven_total":True,"handler_op":3,"param":4,"kv_key":"n"},{"proven_total":True,"handler_op":2,"param":4,"kv_key":"fresh"},{"proven_total":True,"ns_mask":1,"kv_key":"n"},{"proven_total":True,"ns_mask":3,"kv_key":"n","param":1}): yield tool('rcpu_eval',a)
    yield tool('audit_logs'); yield tool('commit'); yield tool('system_power',{}); yield tool('system_power',{"action":"dance"}); yield tool('system_power',{"action":"ab_upgrade"}); yield tool('status'); yield tool('system_power',{"action":"ab_upgrade","version":7,"sig_valid":1}); yield tool('status'); yield tool('system_power',{"action":"reboot"})
def fac(seed):
    yield tool('factotum'); yield tool('factotum',{"op":"pubkeys"}); yield tool('factotum',{"op":"export_private_key"}); yield tool('factotum',{"op":"sign"}); yield tool('factotum',{"op":"sign","challenge":"hello"}); yield tool('factotum',{"op":"sign","challenge":""}); yield tool('factotum',{"op":"sign","challenge":"c"*512}); yield tool('factotum',{"op":"sign","challenge":"c"*513})
    for h in ('00','abcdef','','abc','zz','11'*32,'22'*1024,'22'*1025): yield tool('factotum',{"op":"sign_p256","data_hex":h})
    yield tool('factotum',{"op":"sign_p256"})
    seals=[]
    for a in ({},{"ns_mask":255,"rights":65535},{"ns_mask":2,"rights":1},{"ns_mask":3,"rights":3},{"ns_mask":8,"rights":64},{"ns_mask":63,"rights":15}):
        r=yield tool('factotum',dict(a,op="mint_cap")); d=data(r); seals.append([v for v in d.values() if isinstance(v,str) and v.startswith('cap_')][0])
    for s in seals+[seals[0][:-1]+('0' if seals[0][-1]!='0' else '1'),seals[0].upper(),seals[0]+'0']:
        for n,a in (('status',{}),('list_files',{}),('kv_put',{"key":"sealed","value":"1"}),('kv_get',{"key":"sealed"}),('kv_scan',{}),('commit',{}),('factotum',{"op":"mint_cap","ns_mask":255,"rights":65535}),('factotum',{"op":"sign","challenge":"x"}),('ns_walk',{"path":"/srv"}),('ns_walk',{"path":"/www/x"}),('rcpu_eval',{"proven_total":True,"kv_key":"sealed"}),('snapshot_create',{}),('audit_logs',{})): 
            if n=='snapshot_create' and s!=seals[2]: continue
            yield tool(n,a,s)
        yield http('GET','/_adamant/status',b'',s)
    for s in seals[2:5]:
        m,k=int(s[4:20],16),int(s[21:],16)
        for op in range(0,8): yield acp(op,pl=b'sealed',tok=None,meta=m,mac=k); 
        yield acp(2,pl=b'sealed',tok=None,meta=m,mac=k^1)
    yield tool('factotum',{"op":"revoke_all"}); yield tool('status',{},seals[1]); yield tool('list_files',{},seals[1]); yield tool('factotum'); yield tool('tls_cert',{}); 
    der=b'\x30'+bytes(range(1,200)); ent=len(der).to_bytes(3,'big')+der+b'\0\0'
    yield tool('tls_cert',{"cert_list_hex":ent.hex()}); yield tool('tls_cert',{"cert_list_hex":(ent*2).hex(),"cert_count":2,"alg":1,"commit":True}); yield tool('tls_cert',{"cert_list_hex":(ent*2).hex(),"cert_count":3}); yield tool('tls_cert',{"cert_list_hex":ent.hex()[:-2]}); yield tool('status'); yield tool('factotum'); yield tool('audit_logs')
def acps(seed):
    yield http('POST','/_acp',b'short',IID); yield http('GET','/_acp',b'',IID); yield acp(1,magic=5); yield acp(1,tok=None); yield acp(1,plen=9); yield acp(9); yield acp(0)
    for op in range(1,8): yield acp(op); yield acp(op,pl=b'0123456789')
    yield acp(3,a0=3,pl=b'abc42'); yield acp(2,pl=b'abc'); yield acp(3,a0=3,pl=b'abc43',fl=2); yield acp(3,a0=3,pl=b'abc43',fl=4,a1=1); yield acp(3,a0=3,pl=b'abc44',fl=4,a1=1); yield acp(3,a0=9,pl=b'abc'); yield acp(3,a0=3,pl=b'abc45',fl=1); yield acp(1)
    for o in range(0,9): yield acp(4,a0=o,a1=17,pl=struct.pack('<Q',5))
    yield acp(4,a0=1,a1=2); yield acp(5,pl=b'm'); yield acp(5,pl=b'm'*600); yield acp(6); yield acp(1); yield tool('audit_logs'); yield tool('status')
def fuzz(seed):
    R=random.Random(seed); paths=['/f%d.%s'%(i,e) for i,e in enumerate(['txt','html','js','css','json','svg','bin','xml'])]+['/index.html','/docs/index.html','/404.html','/d/e/index.html']; keys=['k%d'%i for i in range(7)]+['deep/key/9','c1']; bl=[True,False]
    def txt(n): return ''.join(R.choice('ab \n"\\é→01{}<') for _ in range(n))
    # On a never-committed disk the ARM64 build refuses snapshots: cow_check_magic expects
    # ADMNCTOW and the factory volume says ADMNTCOW. Start from a committed volume.
    yield tool('commit')
    while True:
        k=R.randrange(20)
        if k<4: yield tool('put_file',{"path":R.choice(paths),"content":txt(R.choice([0,1,7,8,9,40,300,1500])),"commit":R.choice([True,False,False])})
        elif k<5: yield tool('delete_file',{"path":R.choice(paths),"commit":R.choice(bl)})
        elif k<8: yield tool('kv_put',{"key":R.choice(keys),"value":txt(R.choice([0,1,3,16,90])) if R.random()<.6 else str(R.randrange(10**R.randrange(1,20))),"cas_mode":R.choice([0,0,0,1,2]),"expected_version":R.randrange(4),"commit":R.random()<.2})
        elif k<9: yield tool(R.choice(['commit','rollback','snapshot_create','commit']))
        elif k<10: yield tool('snapshot_restore',{"slot":R.randrange(4)})
        elif k<11: yield tool('service_deploy',{"route":"/api/r%d"%R.randrange(5),"kv_key":R.choice(keys+['']),"handler_op":R.randrange(1,8),"proven_total":True,"commit":R.random()<.3})
        elif k<14: yield http(R.choice(['GET','POST']),"/api/r%d?param=%d"%(R.randrange(6),R.randrange(10**R.randrange(1,19))))
        elif k<16: yield http(R.choice(['GET','HEAD']),R.choice(paths+['/','/docs','/d/e']),h=R.choice([[],['Range: bytes=%d-%d'%(R.randrange(50),R.randrange(90))]]))
        elif k<17: yield http('PUT','/_adamant/site'+R.choice(paths),txt(R.randrange(200)),IID)
        elif k<18: yield tool('rcpu_eval',{"proven_total":True,"handler_op":R.randrange(1,8),"param":R.randrange(1000),"kv_key":R.choice(keys)})
        elif k<19: yield tool(R.choice(['list_files','kv_scan','audit_logs']))
        else: yield tool('ns_walk',{"path":R.choice(['/kv/','/srv','/dump/0/www'+R.choice(paths),'/dump/1/kv/'+R.choice(keys),'/www'+R.choice(paths)])})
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
def tail9(seed):
    yield tool('configure',{"csp_strict":False,"cache_mode":3,"commit":True}); yield tool('snapshot_create'); yield tool('ns_walk',{"path":"/dump/0/www/index.html"}); yield tool('ns_walk',{"path":"/dump/0/www/none"}); yield tool('ns_walk',{"path":"/dump/1/www/index.html"}); yield tool('audit_logs'); yield tool('kv_put',{"key":"s","value":"9","commit":True}); yield tool('snapshot_create'); yield tool('ns_walk',{"path":"/dump/1/kv/s"}); yield tool('snapshot_restore',{"slot":0}); yield tool('kv_get',{"key":"s"}); yield tool('status')
def seals(part,n=4):
    # Delegated seals of different strength on every REST route, and on the MCP tools that print status.
    caps=[]
    for ns,rt in ((1,0),(1,11),(255,1),(255,65535),(128,64),(2,3),(128,128),(163,8))[part::n]:
        d=data((yield tool('factotum',{"op":"mint_cap","ns_mask":ns,"rights":rt})))
        caps.append([v for v in d.values() if isinstance(v,str) and v.startswith('cap_')][0])
    for c in caps:
        for m,p,b in (('GET','health',b''),('GET','status',b''),('PUT','site/s.html',b'<p>s</p>'),('GET','site/s.html',b''),('GET','site/index.html',b''),('DELETE','site/s.html',b''),('PUT','kv/s',b'1'),('GET','kv/s',b''),('POST','commit',b'{}'),('POST','rollback',b'{}'),('POST','nope',b'{}'),('POST','config',b'{"csp_strict":true}')):
            yield http(m,'/_adamant/'+p,b,c)
        for n_,a in (('status',{}),('list_files',{}),('configure',{"csp_strict":True}),('commit',{}),('ns_walk',{"path":"/web"}),('ns_walk',{"path":"/sys"})): yield tool(n_,a,c)
    for c in caps:
        yield http('POST','/_baifai/config',b'{"rotate_token":"delegated-takeover"}',c)
        yield http('GET','/_adamant/status',b'',IID)
        yield http('GET','/_adamant/status',b'','delegated-takeover')
    for c in caps: yield http('POST','/_adamant/power',b'{"action":"reboot"}',c)
def owner(seed):
    # Only the owner token may replace the owner token. The outcome is asserted here as well, because
    # comparing two builds cannot show a rule that both of them miss.
    st=lambda r:int(r.split(b' ',2)[1]); caps=[]
    def seal(ns,rt):
        d=data((yield tool('factotum',{"op":"mint_cap","ns_mask":ns,"rights":rt})))
        return [v for v in d.values() if isinstance(v,str) and v.startswith('cap_')][0]
    full=yield from seal(255,65535); adm=yield from seal(128,64); snap=yield from seal(4,72)
    yield tool('commit'); yield tool('snapshot_create')
    before=body((yield http('GET','/_adamant/health',b'',IID)))
    for c in (full,adm):
        for a in ({"rotate_token":"delegated-takeover"},{"csp_strict":True,"cache_mode":2,"firewall_enabled":False,"acme_token":"t","acme_key_auth":"v","rotate_token":"delegated-takeover"},{"rotate_token":"short"},{"rotate_token":""}):
            for pre in ('_adamant','_baifai'): assert st((yield http('POST',f'/{pre}/config',json.dumps(a).encode(),c)))==403,a
            r=yield tool('configure',dict(a,commit=True),c); assert json.loads(body(r))["result"]["isError"] and data(r)["status"]==403,a
        assert st((yield http('GET','/_adamant/status',b'','delegated-takeover')))==401
        now=json.loads(body((yield http('GET','/_adamant/health',b'',IID))))
        old=json.loads(before); assert {k:v for k,v in now.items() if k!='http_requests'}=={k:v for k,v in old.items() if k!='http_requests'},(old,now)
    for c in (full,adm):
        assert st((yield http('POST','/_adamant/config',b'{"csp_strict":true,"cache_mode":1}',c)))==200
        assert not json.loads(body((yield tool('configure',{"firewall_enabled":True},c))))["result"]["isError"]
    assert not json.loads(body((yield tool('configure',{"rotate_token":"second-owner-token","commit":True}))))["result"]["isError"]
    for tok,want in ((IID,401),('second-owner-token',200)): assert st((yield http('GET','/_adamant/status',b'',tok)))==want
    # Restoring a snapshot taken under the first token must not bring that token back.
    assert not json.loads(body((yield tool('snapshot_restore',{"slot":0},snap))))["result"]["isError"]
    for tok,want in ((IID,401),('second-owner-token',200)): assert st((yield http('GET','/_adamant/status',b'',tok)))==want
    assert st((yield http('POST','/_adamant/config',b'{"rotate_token":"third-owner-token"}','second-owner-token')))==200
    for tok,want in (('second-owner-token',401),('third-owner-token',200)): assert st((yield http('GET','/_adamant/status',b'',tok)))==want
S=dict(owner=owner,seals=seals,snapx=snapx,tail9=tail9,web=web_part,admro=admin_ro,admrw=admin_rw,admin=admin,mcp1=mcp1,mcp2=mcp2,fac=fac,acp=acps,fuzz=fuzz)
