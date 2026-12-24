"""Test the two-port DP construction using both projects, with no forced bits."""
from itertools import product
from test import cases, make
from independent.check import Host
queries=[(5,{(0,4),(4,1),(2,4),(4,3)}), (4,{(0,1),(2,3)})]
total=accepted=0
for n in (2,3):
    pairs=list(product(range(n),repeat=2))
    for mask in range(1<<len(pairs)):
        H={p for i,p in enumerate(pairs) if mask>>i&1}
        sh=cases(n,H)
        if sh[0] not in 'LSR':continue
        for a,b in product(range(2),repeat=2):
            g=make(sh,[[],[]],{0:queries[a],1:queries[b]})
            h=Host(H)
            for _ in g.g:h.new()
            for u,row in enumerate(g.g):
                for v,c in row.items():h.add(u,v,c)
            kernels=h.kernels()
            assert kernels==[frozenset({2}|({0} if not a else set())|({1} if not b else set()))]
            match=kernels[0]=={1,2}
            assert match==(a==1 and b==0)
            total+=1
            accepted+=match
assert (total,accepted)==(1184,296)
print('Two-port instances with exactly one kernel:',total,'matching the proposed pair:',accepted)
