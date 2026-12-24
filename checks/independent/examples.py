"""Explicit simple hosts for problems 20 and 21 in arXiv:1903.10031v1."""
from check import *
import json
from pathlib import Path
result={}
for name,H in [('F1',set(product(range(3),repeat=2))-{(0,2)}),
               ('F4',eq|{(0,1),(1,0),(1,2)}),
               ('F5',eq|{(0,1),(1,0),(1,2),(2,1)})]:
    # order: left bottom, top, right bottom (F1 mirrored).
    g=Host(H)
    s=g.new()
    P=[g.new() for _ in range(3)]
    Y=[g.new() for _ in P]
    C=[g.new() for _ in P]
    for i in range(3):
        j=(i+1)%3
        g.add(P[i],Y[i],0)
        g.add(Y[i],s,2)
        g.add(Y[i],C[i],1)
        if name=='F1':
            d=g.new()
            g.add(C[i],P[i],0)
            g.add(C[i],d,2)
            g.add(d,Y[i],2)
            g.add(d,C[j],0)
        else:
            g.add(C[i],P[j],2)
            g.add(C[i],Y[i],2)
    assert g.kernels()==[]
    rows=[sorted(g.row(u)) for u in range(len(g.A))]
    arcs=[(u,v,c) for u,adj in enumerate(g.A) for v,c in adj]
    brute=[S for S in subsets(range(len(g.A))) if all((u in S)==S.isdisjoint(r) for u,r in enumerate(rows))]
    assert not brute
    print(name,len(g.A),'vertices',len(arcs),'arcs; simple rows',rows,'kernels',brute)
    result[name]=dict(pattern=sorted(H),ports=P,sink=s,arcs_uvcolour=arcs,simple_rows=rows)
Path(__file__).with_name('examples.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print('PASS')
