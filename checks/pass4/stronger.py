"""Constructions in the stronger analysis. No imported manuscript code."""
from verify import Graph,build,kernels,bits,Counter,product,permutations
assert __debug__
def diff(g,H,steps):
    X=g.rows(H)
    yield kernels(X)
    for p,s,ij,col in steps:
        assert g.e[ij]!=col
        g.e[ij]=col
        Y=g.rows(H)
        assert X[p]>>s&1 and not Y[p]>>s&1
        assert X==[y|(1<<s if i==p else 0) for i,y in enumerate(Y)]
        X=Y
        yield kernels(Y)

def compact(J,H,mode,ps,tree=False):
    # fixed representatives alpha=0, middle=1, beta=2
    m=len(J)
    g=Graph(m+1)
    s=m
    steps=[]
    if mode=='L':
        for i,row in enumerate(J):
            for j in row:g.arc(i,j,0)
        for p in ps:
            r=g.new()
            g.arc(p,r,0);g.arc(r,s,1)
            steps.append((p,s,(r,s),0))
        return g,steps
    y,c,d=[[g.new() for i in J] for _ in range(3)]
    root=y[0]
    for i,row in enumerate(J):
        g.arc(i,y[i],0)
        if tree:
            if i:
                f=g.new()
                g.arc(root,f,2);g.arc(y[i],f,2)
                root=f
        else:g.arc(y[i],s,2)
        g.arc(y[i],c[i],1);g.arc(c[i],d[i],2);g.arc(d[i],y[i],2)
        if mode=='R':g.arc(c[i],i,0)
        for j in row:
            if mode=='R':g.arc(d[i],c[j],0)
            else:g.arc(d[i],j,2)
    if tree:g.arc(root,s,2)
    for p in ps:
        r=g.new()
        if mode=='R':
            g.arc(c[p],r,0);g.arc(p,r,2);g.arc(r,s,2)
            steps.append((p,s,(p,r),0))
        else:
            g.arc(p,r,0);g.arc(r,s,0)
            steps.append((p,s,(r,s),2))
    return g,steps

def oriented(A,B,mode,H):
    J,p,o,expect=build(A,B,False)
    if mode=='L':
        n=max(1,A.bit_length())
        for i in range(n):
            a=len(J)
            J[n+i]=(a,)
            J.extend([(a+1,),(i,)])
            expect=[k|1<<(a+int(not (k>>i&1))) for k in expect]
        # Moving the sink shifts the old sink bit. Rebuild labels instead below.
        orig=6*n+10
        expect=[(k&((1<<orig)-1))|(1<<len(J))|sum(1<<(orig+2*i+int(not(k>>i&1))) for i in range(n)) for k in expect]
    g,steps=compact(J,H,mode,[p],True)
    assert not any((v,u) in g.e for u,v in g.e)
    assert max(Counter(x for e in g.e for x in e).values())<=6
    assert list(diff(g,H,steps))==[set(expect),set(expect[:B])]

def subnet(A,F):
    # Encode sets using equality minterms. All filters share the bit vector.
    n=max(1,A.bit_length())
    J=[(i^1,) for i in range(2*n)]
    def nor(*w):
        J.append(w)
        return len(J)-1
    def tri(o):
        j=len(J)
        J.extend([(o,j+1),(j+2,),(j,)])
        return j
    terms=[nor(*(2*i+(x>>i&1) for i in range(n))) for x in range(A)]
    def gate(S):return tri(nor(nor(*(terms[j] for j in sorted(S)))))
    gate(range(A))
    return J,[gate(S) for S in F],n

def multi(A,F,mode,H):
    J,ps,n=subnet(A,F)
    g,steps=compact(J,H,mode,ps)
    current=set(range(A))
    for i,L in enumerate(diff(g,H,steps)):
        if i:current.intersection_update(F[i-1])
        def label(k):return sum(((k>>(2*j))&1)<<j for j in range(n))
        assert len(L)==len(current) and {label(k) for k in L}==current
        if i:assert L=={k for k in old if label(k) in current}
        old=L

def clause_host(A,B,fork):
    # Binary comparators encoded by clauses for their local truth tables.
    # 0=G, 1=B, 2=R or third incomparable colour
    H={(0,0),(1,1),(2,2)}
    if fork:H|={(2,0),(2,1)}
    g=Graph(0)
    def block():
        V=[g.new() for _ in range(7 if fork else 3)]
        arcs=[(0,1,2),(1,2,2),(2,0,2),(0,3,1),(3,4,0),(4,1,1),(4,2,1),
              (1,5,0),(5,6,1),(6,0,0)] if fork else [(0,1,0),(1,2,1),(2,0,2)]
        for i,j,c in arcs:g.arc(V[i],V[j],c)
        return V
    def var():
        u,v=g.new(),g.new()
        g.arc(u,v,0);g.arc(v,u,0)
        return (u,v)
    def clause(bad):
        vs=[g.new() for _ in bad]
        for i,m in enumerate(vs):
            g.arc(m,bad[i],1)
            if i:g.arc(vs[i-1],m,0)
        for x in block():
            for v in vs:g.arc(x,v,0)
    n=max(1,A.bit_length())
    X=[var() for i in range(n)]
    for t in [A,B]:
        z=var()
        clause([z[1]])
        for i,x in enumerate(X):
            new=var()
            for j,k in product(range(2),repeat=2):
                good=(not j or k) if t>>i&1 else (not j and k)
                clause([x[j],z[k],new[int(not good)]])
            z=new
        if t==A and 'first_done' not in locals():
            first_done=True
            clause([z[0]])
    q,p,r,s=[g.new() for _ in range(4)]
    for m in block():g.arc(m,q,1)
    g.arc(q,p,0);g.arc(p,z[1],1);g.arc(p,r,1);g.arc(r,s,1)
    K,L=diff(g,H,[(p,s,(r,s),0)])
    def label(k):return sum(((k>>x[1])&1)<<i for i,x in enumerate(X))
    assert len(K)==A and {label(k) for k in K}==set(range(A))
    assert len(L)==B and L=={k for k in K if label(k)<B}
    return g.n

def other(A,B,H,kind):
    J,p,o,V=build(A,B,False)
    g=Graph(len(J)+1)
    s=len(J)
    for i,row in enumerate(J):
        for j in row:
            if kind=='order':
                z=g.new()
                g.arc(i,z,0);g.arc(z,j,1);g.arc(z,s,2)
            else:g.arc(i,j,0)
    r=g.new()
    if kind=='order':
        g.arc(p,r,0);g.arc(r,s,1)
        st=(p,s,(r,s),2)
    else:
        g.arc(p,r,1);g.arc(r,s,1)
        st=(p,s,(p,r),0)
    assert list(diff(g,H,[st]))==[set(V),set(V[:B])]

def ternary(n,mode,H):
    # Output NOR against the two nonzero places in each raw three-way choice.
    J=[(1,3),(2,),(0,),()]
    g,ed=compact(J,H,mode,[0])
    # Find the driver of port 3; c,d arrays in compact follow y.
    driver={'L':3,'S':5+2*4+3,'R':5+2*4+3}[mode]
    base=g.n
    for _ in range(n):
        a,b,c=g.new(),g.new(),g.new()
        for i,j in [(a,b),(b,c),(c,a)]:
            g.arc(i,j,2 if mode=='R' else 0)
            if mode=='L':g.arc(j,i,0)
        for j in (b,c):g.arc(driver,j,2 if mode=='S' else 0)
    K,L=diff(g,H,ed)
    full={(1<<2)|(1<<4)|((all(i==0 for i in x))<<3)|
          sum(1<<(base+3*j+i) for j,i in enumerate(x)) for x in product(range(3),repeat=n)}
    assert K==full and len(L)==1 and L=={k for k in K if k>>3&1}

if __name__=='__main__':
    S={(0,0),(0,1),(1,2),(2,2),(1,1)}
    for mode,H in [('L',{(0,1),(1,0)}),('S',S),('R',set(product(range(3),repeat=2))-{(0,2)})]:
        for A in range(17):
            for B in range(A+1):oriented(A,B,mode,H)
        for mask in range(128):
            multi(7,[set(bits(mask)),{0,1,4,5},{1,5},{1,5},set()],mode,H)
        for n in range(1,8):ternary(n,mode,H)
        print(mode,'153 oriented degree<=6, 128 five-edit chains, 7 ternary PASS',flush=True)
    for A in range(16):
        for B in range(A+1):
            other(A,B,{(1,1)},'emptyrow')
            other(A,B,{(0,0),(1,1),(2,2),(0,1)},'order')
    print('136 empty-row and 136 order cases PASS',flush=True)
    for fork in [False,True]:
        print('fork',fork,flush=True)
        for A in range(8):
            for B in range(A+1):
                size=clause_host(A,B,fork)
            print('through A=',A,'V=',size,flush=True)
    print('PASS')

