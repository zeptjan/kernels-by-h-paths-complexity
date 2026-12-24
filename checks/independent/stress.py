"""Adversarial host construction, independent of Paper IV."""
from check import *
def linked(n,D):
    # Assign the ordinary vertices to one of two induced graphs, no route enumeration.
    for S in subsets(range(4,n)):
        A=S|{0,1}; B=set(range(n))-A
        if (0,1) in closure(n,D&set(product(A,A))) and (2,3) in closure(n,D&set(product(B,B))):
            return True
    return False
def shortest(n,H,x,y):
    todo=[(x,[])]
    done=set()
    for i,l in todo:
        for j in range(n):
            if (i,j) in H:
                if j==y:return l+[j]
                if j not in done:todo.append((j,l+[j]));done.add(j)
    raise ValueError
def instance(n,H,a,b,D,J,N,power):
    path=lambda x,y:shortest(n,H,x,y)
    A=path(a,a)
    temp=path(b,b)
    B=[b]+temp[:-1]
    M=A*(power-1)+path(a,b)[:-1]
    assert M
    mode='L' if a==b else 'R' if (b,a) in H else 'S'
    g=Host(H)
    s=g.new()
    P=[g.new() for _ in range(3)]
    Y=[g.new() for _ in P]
    C=[g.new() for _ in P] if mode=='R' else []
    for i in range(3):
        y=Y[i]
        g.add(P[i],y,a)
        g.add(y,s,b)
        out=[j for u,j in J if i==u]
        start=y
        if mode=='R':
            d=start=g.new()
            g.add(d,y,b)
            g.add(C[i],P[i],a)
            g.add(C[i],d,b)
            for j in out:g.add(d,C[j],a)
        guard=len(g.A)
        if mode=='R':g.chain(y,C[i],M)
        if mode=='L':
            for j in out:g.add(P[i],P[j],a)
        if mode=='S':
            for j in out:g.chain(y,P[j],M+[b])
        if i==0:
            T=[g.new() for _ in range(N)]
            g.chain(start,T[0],A)
            g.chain(T[1],T[2],M)
            g.add(T[3],s,b)
            for u,v in sorted(D):
                g.chain(T[u],T[v],A*2)
                g.chain(T[u],T[v],B*2)
        for z in range(guard,len(g.A)):g.add(z,y,B[-1])
    return mode,g,s,P

def verify(g,s,P,J,q,whole):
    for i,p in enumerate(P):
        assert g.row(p)&set(P+[s])=={P[j] for u,j in J if i==u}|({s} if q[i] else set())
    for v in set(range(len(g.A)))-set(P+[s]):assert s in g.row(v,stop=s)
    assert not g.A[s]
    if whole:
        expect={frozenset([s]+[P[i] for i in S]) for S in subsets(range(len(P)))
            if all((i in S)==(not q[i] and not any(a==i and b in S for a,b in J)) for i in range(len(P)))}
        assert set(g.kernels())==expect

def checks():
    tally=Counter()
    def trial(n,H,a,b,D,N,J,power=1,whole=False):
        mode,g,s,P=instance(n,H,a,b,D,J,N,power)
        verify(g,s,P,J,[linked(N,D),False,False],whole)
        tally[mode]+=1;tally['whole']+=whole
        if not linked(N,D) and s in g.row(P[0],True):tally['walk false positive']+=1
    wires=set(permutations(range(3),2))
    trap={(0,4),(4,1),(2,4),(4,3)}
    yes={(0,1),(2,3)}
    for n in (2,3):
        for H in subsets(product(range(n),repeat=2)):
            G=gap(n,H)
            for a,b in G:
                if a!=b and ((a,a) not in H or (b,b) not in H):continue
                for D in (trap,yes):trial(n,H,a,b,D,5,wires,3,True)
    print('all eligible endpoint choices through 3, padded M, complete wires',tally,flush=True)
    tally.clear()
    for n in [5,8]:
        path={(i,i+1) for i in range(n-1)}
        for H,b in [(path|{(n-1,0)},0),(path|{(0,0),(n-1,n-1)},n-1),
                    (path|{(0,0),(n-1,n-1),(n-1,0)},n-1)]:
            for J in subsets(wires):
                for D in (trap,yes):trial(n,H,0,b,D,5,J,1,True)
    print('all 3-index wire sets, long words',tally,flush=True)
    tally.clear()
    for _ in range(1200):
        n=rng.randrange(3,9)
        H={e for e in product(range(n),repeat=2) if rng.random()<.28}
        if rng.randrange(2):H|={(i,i) for i in range(n)}
        G=[(x,y) for x,y in gap(n,H) if x==y or ((x,x) in H and (y,y) in H)]
        if not G:continue
        a,b=rng.choice(G)
        D={e for e in permutations(range(7),2) if rng.random()<.28}
        trial(n,H,a,b,D,7,{e for e in sorted(wires) if rng.randrange(2)},2)
    print('random terminals with unrestricted incidence',tally,flush=True)

def variable():
    n=4
    H={(x,x+1) for x in range(2*n+2)}
    assert not gap(2*n+3,H)
    count=Counter()
    for D in subsets(permutations(range(n),2)):
        q=any(all(e in D for e in zip([0]+list(t),list(t)+[n-1])) for t in permutations(range(1,n-1)))
        g=Host(H)
        s=g.new()
        P=[g.new() for _ in range(4)]
        J={(1,2),(2,3),(3,1),(1,0)}
        for i,j in J:g.add(P[i],P[j],0)
        for i,p in enumerate(P):
            y=g.new()
            g.add(p,y,0);g.add(y,s,2*n+2)
            if i:continue
            first=len(g.A)
            W=[g.new() for _ in range(n)]
            g.add(y,W[0],1);g.add(W[-1],s,2*n)
            for u,v in sorted(D):
                for r in range(1,n):g.chain(W[u],W[v],[2*r,2*r+1])
            for v in range(first,len(g.A)):g.add(v,y,2*n+1)
        verify(g,s,P,J,[q,False,False,False],True)
        count[q]+=1
    print('variable directed-path pattern; input port negates Hamiltonicity',count,flush=True)
if __name__=='__main__':
    checks();variable()
    print('PASS')
