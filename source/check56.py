#!/usr/bin/env python3
"""Executable smoke and mutation checks, not evidence for universal claims."""
import copy, json, subprocess, sys
from pathlib import Path
here=Path(__file__).resolve().parent
new,old,out=map(Path,sys.argv[1:])
out.mkdir(exist_ok=True)
def run(tool,*args,success=True):
    r=subprocess.run(['lean','--run',str(tool),*map(str,args)],capture_output=True,text=True,timeout=90)
    if success and r.returncode: raise RuntimeError(r.stderr or r.stdout)
    return r
def want(cond,msg):
    if not cond: raise ValueError(msg)
def dump(name,result):
    p=out/name
    p.write_text(json.dumps(result,separators=(',',':'))+'\n')
    return p
def checked(raw,path):
    return run(new,'verify',raw,path,success=False).returncode == 0
for stem in ('graph_edge_raw','path4_raw'):
    raw=here/(stem+'.json')
    legacy=here/(stem+'_optimum54.json')
    fresh=out/(stem+'_optimized56.json')
    txt=run(new,'optimize',raw).stdout
    fresh.write_text(txt)
    packed=out/(stem+'_packed56.json')
    packed.write_text(run(new,'pack',legacy).stdout)
    expanded=out/(stem+'_expanded56.json')
    expanded.write_text(run(new,'expand',packed).stdout)
    v=json.loads(packed.read_bytes())
    u=json.loads(legacy.read_bytes())
    want(json.loads(expanded.read_bytes())==u,'ordered proofs or plan changed')
    want(checked(raw,packed) and checked(raw,fresh) and checked(raw,legacy),'valid result rejected')
    want(run(old,'verify-optimum',raw,expanded).stdout.strip()=='ACCEPTED','independent legacy replay')
    want(packed.stat().st_size<=legacy.stat().st_size,'grew selected output')
    if stem=='path4_raw':
        want(len(v['proofRefs'])==816 and len(v['proofs'])==14,'unexpected sharing count')
        print(f"path4_raw: {len(v['proofRefs'])} references, {len(v['proofs'])} unique proof trees; {legacy.stat().st_size-1} -> {packed.stat().st_size-1} JSON bytes (newline excluded)",flush=True)
        tests={
          'past_pool': lambda q:q['proofRefs'].__setitem__(0,len(q['proofs'])),
          'negative': lambda q:q['proofRefs'].__setitem__(0,-1),
          'truncated': lambda q:q['proofRefs'].pop(),
          'one_tree_for_all': lambda q:q.__setitem__('proofRefs',[0]*len(q['proofRefs'])),
          'bad_depth': lambda q:q.__setitem__('depth',0),
          'wrong_type': lambda q:q.__setitem__('proofRefs','0'),
        }
        for k,test in tests.items():
            q=copy.deepcopy(v);test(q)
            p=dump('invalid_'+k+'.json',q)
            want(not checked(raw,p),f'mutant {k} accepted')
        print(f'{len(tests)} proof-index / context mutations rejected',flush=True)
    else:
        print('graph_edge_raw: old/new accept; selected shortest wire form',flush=True)
