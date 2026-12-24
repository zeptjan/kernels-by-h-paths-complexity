"""Test the two constructions on concrete hosts using Paper IV's independent path search."""
from itertools import product
from collections import Counter
from test import cases, make
from independent.check import Host, gap

if not __debug__:
    raise RuntimeError('Assertions must be enabled')

def build(A,B,short):
    assert 0 <= B <= A
    n = max(1, A.bit_length()) if not short else A.bit_length()-1
    assert not short or (B==1 and A==2**n and n>0)
    J = [[i^1] for i in range(2*n)]
    def nor(*targets):
        J.append(sorted(set(targets)))
        return len(J)-1
    def triangle(o):
        p = len(J)
        J.extend([[p+1,o],[p+2],[p]])
        return p
    def less(t):
        lt = nor(nor())
        for i in range(n):
            x,y = 2*i,2*i+1
            if t>>i & 1:
                lt = nor(nor(y,lt))
            else:
                lt = nor(x,nor(lt))
        return lt
    if short:
        o = nor(*range(0,2*n,2))
    else:
        triangle(less(A))
        o = less(B)
    p = triangle(o)
    return J,p,o,n

def kernels(rows):
    # Each vertex is selected iff no selected vertex occurs in its row.
    N=len(rows)
    full=(1<<N)-1
    rules=[(1<<i,sum(1<<j for j in row)) for i,row in enumerate(rows)]
    def visit(yes,no):
        while True:
            old = yes,no
            for i,r in rules:
                if yes & r: no |= i
                if yes & i: no |= r
                if not (r & ~no): yes |= i
            if yes & no: return
            if old==(yes,no): break
        rest=full & ~(yes|no)
        if not rest:
            assert all(bool(i&yes)==(not (r&yes)) for i,r in rules)
            yield yes
        else:
            first=rest & -rest
            yield from visit(yes|first,no)
            yield from visit(yes,no|first)
    return set(visit(0,0))

def test(H,shape,A,B,short=False):
    mode,a,b,w=shape
    J,p,o,n=build(A,B,short)
    g=make(shape,J,{})
    s=len(J)
    r=g.fresh()
    if mode in ('L','S'):
        g.edge(p,r,a)
        g.edge(r,s,w[a,a][0])
        edit=(r,s,b)
    else:
        assert mode=='R'
        c,=[i for i,row in enumerate(g.g) if p in row]
        g.edge(c,r,a)
        g.edge(p,r,b)
        g.edge(r,s,b)
        edit=(p,r,a)
    def inspect():
        host=Host(H)
        for row in g.g: host.new()
        E={}
        for i,row in enumerate(g.g):
            for j,d in row.items():
                E[i,j]=d
                host.add(i,j,d)
        rows=[host.row(i) for i in range(len(g.g))]
        return E,rows,kernels(rows)
    E,R,K=inspect()
    i,j,d=edit
    g.g[i][j]=d
    F,S,L=inspect()
    assert E.keys()==F.keys() and sum(E[e]!=F[e] for e in E)==1
    assert s in R[p] and s not in S[p]
    assert all(y==(x-{s} if i==p else x) for i,(x,y) in enumerate(zip(R,S)))
    assert len(K)==A and len(L)==B
    assert L=={k for k in K if k>>o&1}
    for family,T in [(K,A),(L,B)]:
        assert {sum(((k>>(2*i))&1)<<i for i in range(n)) for k in family}==set(range(T))
    return len(R)

if __name__=='__main__':
    runs=Counter()
    maxV=0
    for d in (1,2,3):
        pairs=list(product(range(d),repeat=2))
        for mask in range(1<<len(pairs)):
            H={e for i,e in enumerate(pairs) if mask>>i&1}
            if not gap(d,H):continue
            shape=cases(d,H)
            for n in range(1,5):
                maxV=max(maxV,test(H,shape,2**n,1,True))
                runs['short',shape[0]]+=1
    print('Exponential examples',sum(runs.values()),flush=True)
    reps=[(2,{(0,1),(1,0)}),
          (3,{(0,0),(1,1),(2,2),(0,1),(1,2)}),
          (3,set(product(range(3),repeat=2))-{(0,2)})]
    for d,H in reps:
        shape=cases(d,H)
        for A in range(16):
            for B in range(A+1):
                maxV=max(maxV,test(H,shape,A,B))
                runs['general',shape[0]]+=1
        print('Prescribed counts',shape[0],runs['general',shape[0]],flush=True)
    assert sum(runs.values())==1184+408
    print('By construction and mode',dict(runs))
    print('Maximum host order',maxV)
    print('All checks passed',sum(runs.values()))
