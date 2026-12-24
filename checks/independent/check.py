"""Independent deterministic tests. No manuscript imports. Python >=3.10."""
from itertools import product,permutations,combinations
from random import Random
from collections import Counter
import sys
assert __debug__
rng=Random(74161)
def bits(n):
    return [i for i in range(n.bit_length()) if n>>i&1]
def subsets(seq):
    seq=list(seq)
    for i in range(1<<len(seq)):
        yield {seq[j] for j in bits(i)}
def closure(n,edges):
    a=[0]*n
    for i,j in edges:a[i]|=1<<j
    for k in range(n):
        for i in range(n):
            if a[i]>>k&1:a[i]|=a[k]
    return {(i,j) for i in range(n) for j in bits(a[i])}
def gap(n,H):
    t=closure(n,H)
    return sorted((i,j) for i,j in t-H if (i,i) in t and (j,j) in t)
def bundle(n,H,two):
    A=[s for s in subsets(range(n)) if s and (not two or len(s)<=2)]
    R=[{j for i,j in H if i in x} for x in A]
    T={(i,j) for i,r in enumerate(R) for j,y in enumerate(A) if r&y}
    return bool(gap(len(A),T))
def census():
    for n in range(5):
        count=Counter()
        for H in subsets(product(range(n),repeat=2)):
            G=gap(n,H)
            t=closure(n,H)
            if G:
                cat='L' if any(x==y for x,y in G) else ('R' if G[0][::-1] in H else 'S')
            elif all((i,i) in H for i in range(n)) and len({frozenset(j for a,j in H if i==a) for i in range(n)})<=2:cat='Y'
            else:cat='N'
            count[cat]+=1
            # minimal live sets: core singletons and source-sink pairs
            A={i for i,j in H}; B={j for i,j in H}
            M=[{x} for x in A&B]+[{x,y} for x in A-B for y in B-A]
            hard=any(H.isdisjoint(product(x,y)) for x in M for y in M)
            assert hard==bundle(n,H,True)==bundle(n,H,False)
            count['dynamic hard']+=hard
        print('palette',n,dict(count),flush=True)

class Host:
    def __init__(self,H):
        self.H=H
        self.A=[]
    def new(self):
        self.A.append([])
        return len(self.A)-1
    def add(self,u,v,c,parallel=False):
        assert u!=v and (parallel or all(w!=v for w,d in self.A[u]))
        self.A[u].append((v,c))
    def chain(self,u,v,word):
        assert word
        for c in word[:-1]:
            w=self.new()
            self.add(u,w,c)
            u=w
        self.add(u,v,word[-1])
    def row(self,s,walk=False,stop=None,marks=None,cyc=None):
        # finite state exploration, with bitset of protected vertices
        if marks is None:marks=0 if walk else (1<<len(self.A))-1
        todo=[(s,None,marks&1<<s)]
        states=set(todo)
        out=set()
        for i,h,used in todo:
            for j,c in self.A[i]:
                if used>>j&1 or (h!=None and (h,c) not in self.H):continue
                if cyc!=None and c not in cyc and not (marks>>i&marks>>j&1):continue
                out.add(j)
                if j==stop:return out
                st=(j,c,used|(marks&1<<j))
                if st not in states:
                    states.add(st);todo.append(st)
        return out-{s}
    def kernels(self,mono=False):
        n=len(self.A)
        if mono:
            R=set()
            for c in range(3):
                R|=closure(n,[(u,v) for u,adj in enumerate(self.A) for v,b in adj if c==b])
            rows=[{v for a,v in R if u==a and u!=v} for u in range(n)]
        else: rows=[self.row(i) for i in range(n)]
        # CNF absorption clauses and pairwise exclusion. Signed IDs start at 1.
        cnf={frozenset(x+1 for x in S|{i}) for i,S in enumerate(rows)}
        cnf.update(frozenset((-i-1,-j-1)) for i,S in enumerate(rows) for j in S)
        def sat(cs,a):
            if not cs:
                assert len(a)==n
                yield frozenset(x-1 for x in a if x>0)
                return
            small=min(cs,key=len)
            if not small:return
            x=next(iter(small))
            for y in ([x] if len(small)==1 else [x,-x]):
                yield from sat({c-{-y} for c in cs if y not in c},a|{y})
        return list(sat(cnf,set()))

def safe():
    total=diff=0
    for H in subsets(product(range(2),repeat=2)):
        if gap(2,H):continue
        t=closure(2,H)
        cyc={x for x,y in t if x==y}
        for arcs in subsets((i,j,c) for i,j in permutations(range(3),2) for c in range(2)):
            g=Host(H)
            for i in range(3):g.new()
            for u,v,c in arcs:g.add(u,v,c,True)
            for i in range(3):
                real=g.row(i)
                # endpoints marked, budget of 2 per noncyclic colour
                approx=set()
                for M in range(8):
                    if M>>i&1 and M.bit_count()<=2+2*(2-len(cyc)):
                        approx.update(j for j in g.row(i,marks=M,cyc=cyc) if M>>j&1)
                assert real==approx
                total+=1; diff+=real!=g.row(i,True)
    print('safe rows / walk disagreements on 3 vertices',total,diff)
    g=Host({(0,1),(1,2),(2,3)})
    for i in range(4):g.new()
    for c,(i,j) in enumerate([(0,1),(1,2),(2,1),(1,3)]):g.add(i,j,c)
    assert 3 in g.row(0,True)-g.row(0)
    print("acyclic walk-only example passed",flush=True)

eq={(i,i) for i in range(3)}
fork=eq|{(0,1),(0,2)}
def block(g,L):
    P={i:g.new() for i in L}
    for i,j in zip(L,L[1:]+L[:1]):g.add(P[i],P[j],1)
    F=[g.new() for i in range(3 if g.H==eq else 7)]
    if len(F)==3:
        for i in range(3):g.add(F[i],F[(i+1)%3],i)
    else:
        for i,j,c in [(0,1,0),(1,2,0),(2,0,0),(0,3,2),(3,5,1),(5,1,2),(5,2,2),(1,4,1),(4,6,2),(6,0,1)]:g.add(F[i],F[j],c)
    for i,j in product(F,P.values()):g.add(i,j,1)
    return P
def project(K,P):
    return tuple(next(c for c,x in p.items() if x in K) for p in P)
def old():
    for n in [2,3,4]:
        cases=0
        for D in subsets(combinations(range(n),2)):
            g=Host(eq)
            P=[block(g,[0,1,2]) for _ in range(n)]
            for i,j in sorted(D):
                for a in range(3):
                    x,y,z,w=[g.new() for _ in range(4)]
                    for u,v,c in [(P[i][a],x,2),(x,y,1),(y,z,2),(z,w,1),(w,x,2),(w,P[j][a],2)]:g.add(u,v,c)
            reach=closure(n,D)
            expect={p for p in product(range(3),repeat=n) if all(p[i]!=p[j] for i,j in reach)}
            K=g.kernels(True)
            assert expect=={project(k,P) for k in K}
            if D==set(zip(range(n-1),range(1,n))):
                print('old path',n,'V,E,K,choices',len(g.A),sum(map(len,g.A)),len(K),len(expect))
                if n==2:
                    print("extensions of 01",sorted(sorted(k) for k in K if project(k,P)==(0,1)))
                    assert not any(z0.issubset(k) for z0 in [{P[0][0],P[1][1],14}] for k in K)
                if n==4:assert not K
            cases+=1
        print('all forward DAGs',n,cases,flush=True)
def lists():
    # For each base assignment the six independent filters multiply.
    for i,j in permutations(range(3),2):
        h=3-i-j
        for u,v in product(range(3),repeat=2):
            assert any(u!=x and x!=y and y!=v for x,y in product([i,h],[h,j]))==((u,v)!=(i,j))
    for H in [eq,fork]:
        # Enumerate all labelled bipartite 2+2 graphs with lists of size 2/3.
        pool=[[0,1],[0,2],[1,2],[0,1,2]]
        count=0
        for D in subsets(product([0,1],[2,3])):
            for L in product(pool,repeat=4):
                g=Host(H)
                P=[block(g,l) for l in L]
                for i,j in D:
                    for a in P[i].keys()&P[j].keys():g.add(P[i][a],P[j][a],2)
                K=g.kernels()
                exp={frozenset(p[a] for p,a in zip(P,A)) for A in product(*L) if all(A[i]!=A[j] for i,j in D)}
                assert len(K)==len(exp) and set(K)==exp
                count+=1
        print('bipartite lists',len(H),'turns',count,flush=True)
if __name__=='__main__':
    old();safe();census();lists()
    print('PASS')
