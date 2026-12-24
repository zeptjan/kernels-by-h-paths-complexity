"""Exhaust all H on 0..4 colours, checking the pattern classification.
Cache tests on identical restricted turn tables. Only used colours affect a host.
"""
from verify import product,permutations,bits,Counter,build,Graph
from stronger import compact,diff,clause_host
assert __debug__
def classify(n,H):
    C=range(n)
    if not H:return 'none',()
    for a in C:
        if (a,a) in H:continue
        for c in C:
            if (a,c) in H:return 'L',(a,c)
    for a in C:
        if (a,a) not in H:
            c,d=min(H)
            return 'row',(a,c,d)
    for a,m,b in product(C,repeat=3):
        if (a,m) in H and (m,b) in H and (a,b) not in H:
            return ('R' if (b,a) in H else 'S'),(a,m,b)
    reps=[]
    for a in C:
        if all((a,b) not in H or (b,a) not in H for b in reps):reps.append(a)
    if len(reps)<3:return 'universal',()
    for a,b,c in permutations(reps,3):
        if (a,b) in H and (a,c) not in H:return 'order',(a,b,c)
    for a,b,c in permutations(reps,3):
        if (a,b) in H and (a,c) in H:return 'fork',(b,c,a)
    return 'anti',tuple(reps[:3])

def check(mode,T,A,B):
    if mode in ['fork','anti']:
        assert T==frozenset([(0,0),(1,1),(2,2)]+([(2,0),(2,1)] if mode=='fork' else []))
        clause_host(A,B,mode=='fork')
        return
    J,p,o,V=build(A,B,False)
    if mode in ['L','S','R']:
        g,ed=compact(J,T,mode,[p])
        assert g.n<=24*max(1,A.bit_length())+42
        assert max(Counter(u for u,v in g.e).values())<=4
    else:
        s=len(J)
        g=Graph(s+1)
        for i,row in enumerate(J):
            for j in row:
                if mode=='row':g.arc(i,j,0)
                else:
                    h=g.new()
                    g.arc(i,h,0);g.arc(h,j,1);g.arc(h,s,2)
        r=g.new()
        if mode=='row':
            g.arc(p,r,1);g.arc(r,s,2)
            ed=[(p,s,(p,r),0)]
        else:
            g.arc(p,r,0);g.arc(r,s,1)
            ed=[(p,s,(r,s),2)]
    assert list(diff(g,T,ed))==[set(V),set(V[:B])]

seen=set()
total=0
for n in range(5):
    pairs=list(product(range(n),repeat=2))
    counts=Counter()
    for mask in range(1<<len(pairs)):
        H={pairs[i] for i in bits(mask)}
        mode,C=classify(n,H)
        counts[mode]+=1
        # Independent test: is there a partition into at most two classes
        # inducing one universal block, equality, or the two-element order?
        universal=any(all(((i,j) in H)==(f[i]==f[j] or (le and f[i]<f[j]))
                          for i,j in pairs) for f in product([0,1],repeat=n) for le in [0,1])
        assert (mode in ['universal','none'])==(universal or not H)
        if not C:continue
        T=frozenset((i,j) for i,j in product(range(len(C)),repeat=2) if (C[i],C[j]) in H)
        # In row mode c=d may denote the same colour, preserving all turns.
        if (mode,T) in seen:continue
        seen.add((mode,T))
        for A in range(4):
            for B in range(A+1):check(mode,T,A,B)
    total+=sum(counts.values())
    print(n,dict(counts),flush=True)
print('PASS',total,'tables',len(seen),'distinct positive signatures,',10*len(seen),'host tests')

