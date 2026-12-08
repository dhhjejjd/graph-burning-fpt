#!/usr/bin/env python3
"""Diagnostics only; the general implication is in FastMatrixOptimize.lean and FourierSmoke.lean."""
from __future__ import annotations
import copy
import json
import pathlib
import subprocess
import sys
import tempfile

here = pathlib.Path(__file__).resolve().parent
cli = pathlib.Path(sys.argv[1]).resolve()

def read(path):
    return json.loads((here / path).read_text())

def verify(raw, opt, want, label):
    with tempfile.TemporaryDirectory() as work:
        g = pathlib.Path(work) / 'g.json'
        c = pathlib.Path(work) / 'c.json'
        g.write_text(json.dumps(raw, separators=(',', ':')))
        c.write_text(json.dumps(opt, separators=(',', ':')))
        p = subprocess.run(['lean', '--run', str(cli), 'verify', str(g), str(c)],
                           capture_output=True, text=True, timeout=150)
        observed = (p.returncode, p.stdout.strip())
        expected = (0, 'ACCEPTED') if want else (1, 'REJECTED')
        if observed != expected:
            raise RuntimeError(f'{label}: {observed!r} != {expected!r}; {p.stderr}')
        print(f'{label}: {observed[1]}', flush=True)

for sample, rounds in [('edge',2), ('path4',2),('isolates3',3), ('empty',0)]:
    raw, opt = read(sample+'_raw.json'),read(sample+'_optimum.json')
    if opt['rounds'] != rounds:
        raise ValueError((sample, opt['rounds'], rounds))
    verify(raw,opt,True,sample)

raw,opt=read('edge_raw.json'),read('edge_optimum.json')
if not opt['proofs']:
    raise ValueError('expected edge fixture to carry a nonempty proof list')

wrong_raw = dict(raw,edges=[])
verify(wrong_raw,opt,False,'changed topology')

wrong_raw = dict(raw,m=0)
verify(wrong_raw,opt,True,'untrusted input budget is not the certified optimum')

for label, change in [
        ('dropped branch proof',lambda b: b['proofs'].pop()),
        ('extra branch proof',lambda b: b['proofs'].append(b['proofs'][0])),
        ('counterfeit contradiction leaf',lambda b: b['proofs'].__setitem__(0,[0,[]])),
        ('depth bound too small',lambda b: b.__setitem__('depth',0)),
        ('claimed optimum one too high',lambda b: b.__setitem__('rounds',3)),
        ('cover radius outside the budget',lambda b: b['positive']['plan']['specials'][0].__setitem__('radius',2)),
        ('mismatched compression header',lambda b: b['positive'].__setitem__('compression',{})),
    ]:
    bad=copy.deepcopy(opt)
    change(bad)
    verify(raw,bad,False,label)

raw,opt=read('empty_raw.json'),read('empty_optimum.json')
opt['positive']={}
verify(raw,opt,False,'empty certificate must have a null positive document')
