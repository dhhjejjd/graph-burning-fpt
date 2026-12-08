import shutil
import sys
import subprocess
import json
from pathlib import Path
from collections import deque

cli,tmp=sys.argv[1:]
tmp=Path(tmp)

def case(name,h,edges,points,random_budget=100):
    # points in JSON: a marker index, or h + long-corridor index and a coordinate.
    J=dict(h=h,edges=edges,m=random_budget,branch=dict(homes=[k for k,x in points]),
           radii=[0]*len(points),positions=[x for k,x in points],blocks=[])
    path=tmp/(name+".json")
    path.write_text(json.dumps(J))
    r=subprocess.run(["lake","env","lean","--run",cli,str(path)],capture_output=True,text=True,check=True)
    actual=[list(map(int,row.split())) for row in r.stdout.strip().splitlines()]

    A={("m",i):set() for i in range(h)}
    c=0
    for a,b,L in edges:
        ks=[("m",a)]
        if L>1:
            ks+= [("p",c,x) for x in range(1,L)]
            c+=1
        ks.append(("m",b))
        for v,w in zip(ks,ks[1:]):
            A.setdefault(v,set()).add(w)
            A.setdefault(w,set()).add(v)
    P=[("m",k) if k<h else ("p",k-h,x) for k,x in points]
    expected=[]
    for a in P:
        D={a:0}; q=deque([a])
        while q:
            v=q.popleft()
            for w in A[v]:
                if w not in D:
                    D[w]=D[v]+1
                    q.append(w)
        expected.append([min(1000,D.get(v,1000)) for v in P])
    if actual!=expected:
        raise RuntimeError((name,actual,expected))
    print(f"{name}: {len(P)**2} pairs matched expanded-graph BFS")

case("same-corridor-shortcut",2,[[0,1,11],[0,1,1]],
     [(0,0),(1,0),(2,1),(2,2),(2,9),(2,10)])
case("parallel-and-loop",3,[[0,0,8],[0,1,9],[0,1,4],[1,2,7],[0,2,1]],
     [(0,0),(1,0),(2,0),(3,1),(3,5),(4,3),(4,8),(5,2),(6,5)])
case("disconnected",3,[[0,0,6],[1,2,5]],[(0,0),(1,0),(2,0),(3,2),(4,2)])
