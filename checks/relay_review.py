"""Stand-alone finite challenges. No imports from the review kit."""
from collections import Counter
from itertools import product, permutations
import sys
if not __debug__: sys.exit("Enable assertions")
stats=Counter()
# Shape holds literal words L,D,M. A final palette symbol can stay unused.
def shapes():
    for n in (2,3,4,5):
        H={(i,(i+1)%n) for i in range(n)}
        for a in range(n):
            ring=tuple((a+i)%n for i in range(n))
            for power in (1,2):
                yield 'L',H,a,a,ring[1:]+(a,),ring,ring[1:]+ring* (power-1)
    for reverse in (False,True):
        for n in (3,4,6):
            H={(i,i) for i in range(n)}|{(i,i+1) for i in range(n-1)}
            if reverse: H.add((n-1,0))
            for a,b in sorted(permutations(range(n),2)):
                if (a,b) in H or (not reverse and b<a): continue
                mid=tuple((a+i)%n for i in range(1,(b-a)%n))
                for w in (mid,(a,)+mid+(b,)):
                    yield ('R' if (b,a) in H else 'S'),H,a,b,(a,),(b,),w
    # Same missing loop, different cycles for L and D, and two choices of bridge.
    H={(0,1),(1,0),(0,2),(2,3),(3,0),(1,1),(3,3),(4,4)}
    for mid in ((1,),(2,3)):
        yield 'L',H,0,0,(1,0),(0,2,3),mid
    # Looped colours with a choice of an S and an R witness in the same palette.
    H={(i,i) for i in range(5)}|{(0,1),(1,2),(2,0),(1,3),(3,4)}
    yield 'R',H,0,2,(0,),(2,),(1,)
    yield 'S',H,0,4,(0,),(4,),(1,3)

yes=(5,((0,4),(4,1),(2,3),(1,2),(1,0),(3,2)))
trap=(5,((0,4),(4,1),(2,4),(4,3),(1,2)))
empty=(4,())
def linked(q):
    # Disjointness via partitions, using ordinary reachability on the two parts.
    n,arcs=q
    def path(block,i,j):
        used={i}
        for _ in range(n):
            used |= {v for u,v in arcs if u in used and v in block}
        return j in used
    for mask in range(1<<(n-4)):
        A={0,1}|{i for i in range(4,n) if mask>>(i-4)&1}
        if path(A,0,1) and path(set(range(n))-A,2,3): return True
    return False
assert linked(yes) and not linked(trap) and not linked(empty)

def build(shape,J,Q,redirect=None):
    mode,H,a,b,L,D,M=shape
    assert (a,b) not in H and L[-1]==a and D[0]==b and M
    for seq in ((a,)+L*2, D*2+(b,), (a,)+M+(b,)):
        assert set(zip(seq,seq[1:]))<=H
    n=len(J)
    s=n
    ids=iter(range(n+1,10**7))
    E={}
    def put(u,v,c):
        assert u!=v and (u,v) not in E
        E[u,v]=c
    def guard(v,y): put(v,y,D[-1])
    def chain(u,v,w,y):
        for k in w[:-1]:
            f=next(ids)
            put(u,f,k)
            guard(f,y)
            u=f
        put(u,v,w[-1])
    C=[next(ids) for _ in J] if mode=='R' else []
    for i,out in enumerate(J):
        y=next(ids)
        put(i,y,a)
        put(y,s,b)
        h=y
        if mode=='R':
            h=next(ids)
            chain(y,C[i],M,y)
            put(C[i],i,a)
            put(C[i],h,b)
            put(h,y,b)
        for j in out:
            assert j!=i
            if mode=='L': put(i,j,a)
            elif mode=='S': chain(y,j,M+(b,),y)
            else: put(h,C[j],a)
        if i in Q:
            size,arcs=Q[i]
            W=[next(ids) for _ in range(size)]
            for v in W: guard(v,y)
            chain(h,W[0],L,y)
            for u,v in sorted(set(arcs)):
                for w in (L,D): chain(W[u],W[v],w*2,y)
            chain(W[1],W[2],M,y)
            put(W[3],s if redirect is None else redirect,b)
    return E,next(ids),C

def rows(E,H,n):
    # Extend concrete paths, retaining the entire used set. No walk shortcut.
    adj=[[] for _ in range(n)]
    for (u,v),k in E.items(): adj[u].append((v,k))
    out=[0]*n
    def extend(i,u,last,seen):
        for v,k in adj[u]:
            if v in seen or (last is not None and (last,k) not in H): continue
            out[i]|=1<<v
            extend(i,v,k,seen|{v})
    for i in range(n):
        extend(i,i,None,{i})
        assert not out[i]>>i&1
    stats['rows']+=n
    return out

def kernels(R):
    # Exhaustive NOR search on ALL vertices. Propagate a forced value when
    # a successor is true, or all successors are false. Otherwise split.
    n=len(R)
    full=(1<<n)-1
    def search(t,f):
        while True:
            t1,f1=t,f
            for i,r in enumerate(R):
                if r&t: f1|=1<<i
                elif r&~f==0: t1|=1<<i
            if t1&f1: return set()
            if (t,f)==(t1,f1): break
            t,f=t1,f1
        rest=full^(t|f)
        if rest==0: return {t}
        q=rest&-rest
        return search(t|q,f)|search(t,f|q)
    ans=search(0,0)
    if n<=13:
        brute={k for k in range(1<<n) if all(bool(k>>i&1)!=bool(k&r) for i,r in enumerate(R))}
        assert ans==brute
        stats['brute tables']+=1
    stats['kernel families']+=1
    return ans

def audit(shape,J,Q,p,kind,redirect=None):
    global current
    current=repr((shape,J,Q,p,kind,redirect))
    mode,H,a,b,L,D,M=shape
    E,r,C=build(shape,J,Q,redirect)
    s=len(J)
    old=rows(E,H,r)
    assert old[s]==0 and all(row>>s&1 for row in old[s+1:])
    for i,line in enumerate(J):
        expect=set(line)
        if i in Q and linked(Q[i]): expect.add(s if redirect is None else redirect)
        assert {j for j in range(s+1) if old[i]>>j&1}==expect
    assert not old[p]>>s&1
    B=E.copy()
    B[r,s]=b
    B[p,r]=a
    if mode=='R':
        B[C[p],r]=a
        change=(p,r)
        initial=b
    else:
        change=(r,s)
        initial=L[0]
    A={**B,change:initial}
    assert A.keys()==B.keys() and [e for e in A if A[e]!=B[e]]==[change]
    pre,post=(rows(F,H,r+1) for F in (A,B))
    assert [v&((1<<r)-1) for v in post[:-1]]==old
    assert pre==[v|(1<<s if i==p else 0) for i,v in enumerate(post)] and not post[p]>>s&1
    assert post[r]==1<<s
    X,Y,Z=kernels(pre),kernels(post),kernels(old)
    assert Y==Z
    assert {k for k in Y if not k>>p&1}=={k for k in X if post[p]&k}
    # Separate physical deletion version on the unextended base.
    assert (p,s) not in E
    W=rows({**E,(p,s):b if mode=='R' else a},H,r)
    assert W==[v|(1<<s if i==p else 0) for i,v in enumerate(old)]
    assert kernels(W)==X
    stats['edits '+mode]+=1
    stats[kind]+=1
    stats['max vertices']=max(stats['max vertices'],r+1)
    return X,Y

def run():
    pool=list(shapes())
    stats['word choices']=len(pool)
    for h in pool:
        # All 64 loopless three-port graphs, no circuit restriction, p=0.
        arcs=list(permutations(range(3),2))
        for mask in range(64):
            J=[{j for k,(i,j) in enumerate(arcs) if i==v and mask>>k&1} for v in range(3)]
            X,Y=audit(h,J,{},0,'arbitrary')
            stats['replacement possible']+=bool(Y-X)
            stats['multiple before']+=len(X)>1
        for a,b in product((0,1),repeat=2):
            # q-negations at 0 and 1, AND at 2, constant at 3, negation at 4.
            Q={0:yes if a else trap,1:yes if b else empty}
            J=[set(),set(),{0,1},set(),{2},{2,6},{7},{5}]
            X,Y=audit(h,J,Q,5,'AND')
            assert len(X)==1 and Y==(X if a and b else set())
            stats['AND survived']+=bool(Y)
            # Same circuit with no triangle. Only p may join.
            J=J[:5]+[{4}]
            X,Y=audit(h,J,Q,5,'both unique')
            assert len(X)==len(Y)==1 and next(iter(Y))==next(iter(X))|((a&b)<<5)
        for m in range(4):
            J=[{4}|set(range(i)) for i in range(4)]+[{1,3,5},set(range(4))]
            X,Y=audit(h,J,{i:yes if i<m else trap for i in range(4)},4,'score')
            assert X=={(1<<6)|(1<<m)} and Y==(X if m%2 else set())
        for bit in (0,1):
            X,Y=audit(h,[{1},{2},{0}],{0:yes if bit else trap},0,'given',2)
            assert X=={12} and Y==(X if bit else set())
            # t=1, p=0. Gate trio 3,4,5 listens to output 2 = NOT query.
            J=[{1},{0},{1},{1,2,4},{1,5},{1,3}]
            X,Y=audit(h,J,{2:yes if bit else trap},0,'given total')
            assert X=={66} and X<=Y and len(Y)==2-bit
    # Exhaust all Boolean postprocessors through three questions.
    for n in range(4):
        for truth,ans in product(range(1<<(1<<n)),range(1<<n)):
            score=max(2*x.bit_count()+((truth>>x)&1) for x in range(1<<n) if x&~ans==0)
            assert score==2*ans.bit_count()+((truth>>ans)&1)
            stats['scores']+=1
    print('PASS')
    for k,v in sorted(stats.items()): print(k,v)
if __name__=='__main__':
    current=None
    try: run()
    except Exception:
        print('Last case (shape,J,Q,p,kind,redirect):',current)
        raise
