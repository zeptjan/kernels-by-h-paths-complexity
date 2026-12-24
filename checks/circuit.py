"""End-to-end test without supplying the kernel finder with a port partition."""
from itertools import product
from test import cases, make, linked
from colour import kernels
yes=(4,{(0,1),(2,3)})
no=(5,{(0,4),(4,1),(2,4),(4,3)})
assert linked(yes) and not linked(no)
# Inputs negate linkage. Gates 2..6 compute XOR, then output drives a triangle.
J=[[],[],[0,1],[0,2],[1,2],[3,4],[5],[6,8],[9],[7]]
def oracle(u,v):
    bits=[int(not u),int(not v)]
    for out in J[2:7]:
        bits.append(int(not any(bits[j] for j in out)))
    assert bits[6]==(u!=v)
    if not bits[6]: return []
    return [frozenset(i for i,b in enumerate(bits+[0,0,1,1]) if b)]
if __name__=='__main__':
    samples=0
    by={}
    for n in (2,3):
        P=list(product(range(n),repeat=2))
        for mask in range(1<<len(P)):
            H={p for i,p in enumerate(P) if (mask>>i)&1}
            sh=cases(n,H)
            if sh[0] not in 'LSR': continue
            for u,v in product([False,True],repeat=2):
                g=make(sh,J,{0:yes if u else no,1:yes if v else no})
                result=kernels(g,H)
                assert result==oracle(u,v),(sh,H,u,v,result)
                samples+=1
                by[sh[0]]=by.get(sh[0],0)+1
    print('Two-query XOR circuit, checked whole-host kernel sets',samples,by)
