"""One recolouring on the two-input XOR circuit from Paper IV, Revision 3."""
from itertools import product
from collections import Counter
from test import make, cases
from circuit import J, yes, no
from independent.check import Host, gap
assert __debug__

def sample(H,shape,x,y):
    mode,a,b,w=shape
    g=make(shape,J,{0:yes if x else no,1:yes if y else no})
    u,v,z,s=7,8,9,len(J)
    assert J[u]==[6,v] and J[v]==[z] and J[z]==[u]
    assert s not in g.reach(H,u)
    r=g.fresh()
    incoming=[(i,row[u]) for i,row in enumerate(g.g) if u in row]
    if mode in ('L','S'):
        assert all((c,a) not in H for i,c in incoming)
        d=w[a,a][0]
        assert (a,d) in H and (a,b) not in H
        g.edge(u,r,a)
        g.edge(r,s,d)
        change=(r,s,b)
    else:
        assert mode=='R' and len(incoming)==1 and incoming[0][1]==a
        c=incoming[0][0]
        g.edge(c,r,a)
        g.edge(u,r,b)
        g.edge(r,s,b)
        change=(u,r,a)
    def inspect():
        h=Host(H)
        for _ in g.g: h.new()
        edges={}
        for i,row in enumerate(g.g):
            for j,col in row.items():
                h.add(i,j,col)
                edges[i,j]=col
        pairs={(i,j) for i in range(len(h.A)) for j in h.row(i)}
        return edges,pairs,h.kernels()
    E0,P0,K0=inspect()
    i,j,c=change
    g.g[i][j]=c
    E1,P1,K1=inspect()
    assert E0.keys()==E1.keys() and sum(E0[e]!=E1[e] for e in E0)==1
    assert P0-P1=={(u,s)} and not P1-P0
    assert len(K0)==1 and s in K0[0] and r not in K0[0]
    assert K1==(K0 if x!=y else [])
    return len(K1)

counts=Counter()
patterns=0
for n in (1,2,3):
    pairs=list(product(range(n),repeat=2))
    for mask in range(1<<len(pairs)):
        H={e for i,e in enumerate(pairs) if mask>>i&1}
        shape=cases(n,H)
        assert bool(gap(n,H))==(shape[0] in ('L','S','R'))
        if not gap(n,H):continue
        patterns+=1
        for x,y in product((0,1),repeat=2):
            counts[shape[0],sample(H,shape,x,y)]+=1
print('Gap patterns through three colours:',patterns)
print('All instances passed:',sum(counts.values()))
for mode in 'LSR':print(mode,'unchanged:',counts[mode,1],'lost:',counts[mode,0])
