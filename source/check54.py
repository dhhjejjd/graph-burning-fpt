#!/usr/bin/env python3
"""Adversarial runtime diagnostics. General coverage comes from Lean theorems."""
import json, subprocess, sys
from pathlib import Path

new, old = map(Path, sys.argv[1:3])
here = Path(__file__).resolve().parent
out = Path(sys.argv[-1])
out.mkdir(exist_ok=True)

def run(tool, *args):
    return subprocess.run(["lean", "--run", str(tool), *map(str,args)],
        capture_output=True, text=True, timeout=90, check=True).stdout.strip()

def require(cond, why):
    if not cond: raise ValueError(why)

def tree(p):
    if p[0]==0:
        return 1
    require(p[0]==2 and len(p)==5, "expected a pure certificate")
    return 1+tree(p[3])+tree(p[4])

def presolve(mode, name, cap, positive):
    mat = here/(name+'.json')
    proof = out/(name+'_answer54.json')
    result = json.loads(run(new, mode, mat))
    proof.write_text(json.dumps(result)+'\n')
    require(run(old, 'verify', mat, proof, 256)=='ACCEPTED', f'independent replay: {name}')
    require('model' in result if positive else 'certificate' in result, f'branch: {name}')
    n = tree(result['certificate']) if not positive else 0
    require(n <= cap, f'cap: {name}')
    if positive:
        rows=json.loads(mat.read_text())['rows']
        xs=result['model']
        require(all(sum(c*xs[i] for i,c in row['terms'])<=row['rhs'] for row in rows), "model row mismatch")
    print(f'{name}: {"model" if positive else str(n)+" nodes"}', flush=True)
    return result

for case, positive, cap in [
    ('large_feasible_box',True,0),('window_triangle',False,35),
    ('skew_huge',False,35),('point_integral',True,0),
    ('point_fractional',False,3),('line_fractional_level',False,3),
    ('line_integer_level_no_model',False,7),('line_integer_level_model',True,0),
    ('rational_empty',False,1)]:
    presolve('plane',case,cap,positive)
for case, positive, cap in [
    ('coarse_cube',True,0),('empty3',False,1),('flat3',False,63),
    ('huge_prism',False,831),('small_positive_cube',True,0),('inner_plane',False,831)]:
    result=presolve('elementary',case,cap,positive)
    if case=='inner_plane':
        require(tree(result['certificate'])>3, "nested splitting was not exercised")
for name, count in [('graph_edge_raw',2),('path4_raw',2)]:
    raw=here/(name+'.json')
    sol=out/(name+'_optimum54.json')
    sol.write_text(run(new,'optimize',raw)+'\n')
    require(json.loads(sol.read_text())['rounds']==count,"wrong graph optimum")
    require(run(old,'verify-optimum',raw,sol)=='ACCEPTED',"graph replay failed")
    print(f'{name}: optimum {count}, replay accepted',flush=True)
# A result from a different matrix is never trusted.
for name, other in [('flat3','small_positive_cube'),('point_fractional','point_integral')]:
    bit=subprocess.run(['lean','--run',str(old),'verify',str(here/(other+'.json')),
        str(out/(name+'_answer54.json')),'256'],capture_output=True,text=True,timeout=90)
    require(bit.returncode != 0 and 'ACCEPTED' not in bit.stdout, "wrong-instance proof accepted")
print('wrong-instance proofs rejected',flush=True)
