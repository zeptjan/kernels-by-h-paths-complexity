"""Independent finite tests, standard library Python 3.10+. No archive imports."""
from itertools import combinations, permutations, product
from collections import defaultdict
if not __debug__:
    raise SystemExit("Assertions are required")

def subsets(items):
    items = list(items)
    for i in range(len(items)+1):
        for x in combinations(items, i):
            yield frozenset(x)

def ker(V, R, K):
    return all((i in K) == (not (R[i] & K)) for i in V)

def preorders():
    V = frozenset(range(4))
    subsets4 = tuple(subsets(V))
    orders = []
    for E in subsets(permutations(V, 2)):
        R = [frozenset({i} | {j for u,j in E if i == u}) for i in V]
        if all(R[j] <= R[i] for i in V for j in R[i]):
            orders.append(R)
    assert len(orders) == 355
    def solve(P,Q,R,A):
        if not A:
            return frozenset()
        d = next(i for i in A if all(i not in Q[j] or j in Q[i] for j in A))
        D = {i for i in A if d in Q[i]}
        U = {i for i in A if P[i] & D}
        T = A-U
        assert all((P[i] & A) <= T for i in T)
        S = solve(P,Q,R,T)
        missing = [i for i in D if not (R[i] & S)]
        K = S | set(missing[:1])
        assert ker(A,R,K)
        return K
    for P,Q in product(orders, repeat=2):
        R = [frozenset.union(*(Q[j] for j in P[i]))-{i} for i in V]
        solve(P,Q,R,V)
        union = [(P[i] | Q[i])-{i} for i in V]
        assert any(ker(V,union,K) for K in subsets4)
    print('A: ordered products and incomparable unions on 4 points:',len(orders)**2,'pairs')

def tables():
    V = range(4)
    arcs = list(permutations(V,2))
    sets = list(subsets(V))
    counts = {}
    for E in subsets(arcs):
        rows = [{v for u,v in E if u==i} for i in V]
        counts[E] = sum(ker(V,rows,K) for K in sets)
    total = 0
    for T,c in counts.items():
        best = defaultdict(int)
        for G in subsets(T):
            best[len(G)] = max(best[len(G)], counts[G])
            total += 1
        k = max(best)
        assert k == len(T)
        for r in range(1,6):
            assert (best[k] >= r) == (c >= r)
            assert (best[k] >= r and best[k] < r+1) == (c == r)
    tri = frozenset([(0,1),(1,2),(2,0)])
    assert counts[tri] == 0 and counts[tri|{(0,3)}] == 1
    # Three vertices, T a triangle plus a reverse arc. At size 3 the
    # maximum can be positive even though a particular table has no kernel.
    assert any(counts[e] for e in subsets(tri|{(1,0)}) if len(e)==3)
    print('A: true tables, certified subtables, thresholds:',len(counts),total,'r=1..5')

class Graph:
    def __init__(self,H):
        self.H = H
        self.adj = []
    def vertex(self):
        self.adj.append({})
        return len(self.adj)-1
    def vertices(self,n):
        return [self.vertex() for _ in range(n)]
    def put(self,x,y,c,bit=None):
        assert x!=y and y not in self.adj[x]
        self.adj[x][y] = (c,bit)
    def chain(self,u,v,word,guard=None,bit=None):
        assert word
        for j,c in enumerate(word):
            w = v if j+1==len(word) else self.vertex()
            self.put(u,w,c,bit if j==0 else None)
            if guard and w!=v:
                self.put(w,*guard)
            u = w
    def row(self,x,mask=0,simple=True,stop=None):
        out = set()
        todo = [(x,None,1<<x if simple else 0)]
        seen = set()
        while todo:
            u,h,z = todo.pop()
            if (u,h,z) in seen: continue
            seen.add((u,h,z))
            for v,(c,i) in self.adj[u].items():
                if i is not None and not (mask>>i)&1: continue
                if h is not None and (h,c) not in self.H: continue
                if (z>>v)&1: continue
                out.add(v)
                if v==stop: return out-{x}
                todo.append((v,c,z | (1<<v) if simple else 0))
        return out-{x}

# L uses *different* positive cycles for L and D. M may coincide in
# endpoints with an installed W edge. The last two modes allow reverse
# joins on some words. No graph, reachability or SAT code is imported.
def words():
    yield 'L',{(0,1),(1,0),(0,2),(2,3),(3,0)},0,0,[1,0],[0,2,3],[1,0,2,3]
    for mode in ('S','R'):
        a,b = 0,2
        H = set(product(range(3),repeat=2))-{(0,2)}
        if mode=='S': H.remove((2,0))
        for M in ([1],[0,1,2,1,2]):
            yield mode,H,a,b,[a],[b],M

def interface(g,P,s,J,q):
    assert not g.adj[s]
    for i,p in enumerate(P):
        assert g.row(p)&set(P+[s]) == ({P[j] for u,j in J if i==u} | ({s} if q[i] else set()))
    for v in set(range(len(g.adj)))-set(P+[s]):
        assert s in g.row(v,stop=s)
    return [S for S in subsets(range(len(P))) if all(
        (i in S)==(not q[i] and not any(u==i and j in S for u,j in J)) for i in range(len(P)))]

def ports():
    # Four fixed terminals 0,1,2,3. False instance has shared 4.
    # A separate path from 2 to 3 must avoid 0 and 1 as well as 4.
    bad = [(0,4),(4,1),(2,4),(4,3),(1,2),(2,0),(3,0),(0,3)]
    good = bad+[(2,3)]
    cnt = 0
    for mode,H,a,b,L,D,M in words():
        for J in subsets(permutations(range(3),2)):
            g = Graph(H)
            s = g.vertex()
            P,Y,C,T = (g.vertices(3) for _ in range(4)) if mode=='R' else (g.vertices(3),g.vertices(3),[],[])
            for i,y in enumerate(Y):
                g.put(P[i],y,a)
                g.put(y,s,b)
                h = y
                guard = (y,D[-1])
                if mode=='R':
                    g.chain(y,C[i],M,guard)
                    g.put(C[i],P[i],a)
                    g.put(C[i],T[i],b)
                    g.put(T[i],y,b)
                    h = T[i]
                for u,j in J:
                    if u!=i: continue
                    if mode=='L': g.put(P[i],P[j],a)
                    if mode=='S': g.chain(y,P[j],M+[b],guard)
                    if mode=='R': g.put(T[i],C[j],a)
                if i==2: continue
                A = g.vertices(5)
                for v in A: g.put(v,*guard)
                g.chain(h,A[0],L,guard)
                for u,v in (bad if i==0 else good):
                    for w in (L+L,D+D): g.chain(A[u],A[v],w,guard)
                g.chain(A[1],A[2],M,guard)
                g.put(A[3],s,b)
            interface(g,P,s,J,[False,True,False])
            assert s in g.row(P[0],simple=False)
            cnt += 1
    print('A: literal mixed queries including shared terminal-edge endpoints:',cnt)

def variable():
    N = 5
    end = 2*N+2
    J = {(2,0),(2,1),(3,2),(4,5),(5,6),(6,4),(4,3)}
    count = 0
    for n,m in product(range(2,6),repeat=2):
        for x,y in product([0,1],repeat=2):
            g = Graph({(c,c+1) for c in range(end)})
            P,Y,s = g.vertices(7),g.vertices(7),g.vertex()
            for i,j in J: g.put(P[i],P[j],0)
            for i,p in enumerate(P):
                g.put(p,Y[i],0)
                g.put(Y[i],s,end)
            for i,(k,ans) in enumerate([(n,x),(m,y)]):
                A = g.vertices(k)
                g.put(Y[i],A[0],1)
                g.put(A[-1],s,2*k)
                for v in A: g.put(v,Y[i],end-1)
                for u,v in permutations(A,2):
                    if not ans and v==A[1]: continue
                    for j in range(1,k):
                        g.chain(u,v,[2*j,2*j+1],(Y[i],end-1))
            sol = interface(g,P,s,J,[x,y]+[0]*5)
            # Gate 2 is AND, gate 3 is NAND. Test output polarity.
            assert len(sol)==int(not (x and y))
            count+=1
    print('A: mixed sizes, fixed global bound 5, NAND with output triangle:',count)

def dynamic():
    count = disagreements = 0
    alphabet = (frozenset([0]),frozenset([1]),frozenset([0,1]))
    for H in subsets(product(range(2),repeat=2)):
        for W in product(alphabet,repeat=4):
            local = all(any(e in H for e in product(A,B)) for A,B in zip(W,W[1:]))
            global_choice = any(all(e in H for e in zip(z,z[1:])) for z in product(*W))
            assert not global_choice or local
            disagreements += local!=global_choice
            count+=1
    assert disagreements
    print('A: dynamic length-four bundle words and disagreements with fixed choices:',count,disagreements)

def square():
    # A branching diamond, k=4. Compute kernels by generic positive
    # monochromatic transitive closure and independent-set search.
    g=Graph({(i,i) for i in range(3)})
    E=[(0,1),(0,2),(1,3),(2,3)]
    P=[]
    for i in range(4):
        p=g.vertices(4); P.append(p)
        f=g.vertices(3)
        for c in range(4): g.put(p[c],p[(c+1)%4],0)
        for j in range(3):
            g.put(f[j],f[(j+1)%3],j)
            for v in p: g.put(f[j],v,0)
    for u,v in E:
        for c in range(4):
            x,y,z,w=g.vertices(4)
            for a,b,h in [(P[u][c],x,1),(x,y,0),(y,z,1),(z,w,0),(w,x,1),(w,P[v][c],1)]:
                g.put(a,b,h)
    V=set(range(len(g.adj)))
    R=[g.row(v,simple=False) for v in range(len(V))]
    forbid=[R[v]|{i for i in V if v in R[i]} for v in range(len(V))]
    def branch(unresolved,selected):
        # A selected member covers itself and all predecessors.
        options=[(R[i]|{i})&unresolved for i in V-selected if not R[i]&selected]
        if not options:
            assert ker(V,R,selected)
            yield tuple(next(j for j,v in enumerate(p) if v in selected) for p in P)
            return
        for v in sorted(min(options,key=len)):
            yield from branch(unresolved-forbid[v]-{v},selected|{v})
            unresolved=unresolved-{v}
    from collections import Counter
    got=Counter(branch(V,set()))
    expected=Counter()
    for f in product(range(4),repeat=4):
        ways=1
        for c in range(4):
            ways*=sum(all((f[u]!=c or w[j]) and (f[v]!=c or not w[j]) for j,(u,v) in enumerate(E))
                     and w[0]<=w[2] and w[1]<=w[3] for w in product(range(2),repeat=4))
        if ways: expected[f]=ways
    assert got==expected and len(got)==48
    print('A: k=4 diamond, vertices, projections, kernels, multiplicities:',len(V),len(got),sum(got.values()),sorted(set(got.values())))

if __name__=='__main__':
    preorders()
    tables()
    ports()
    variable()
    dynamic()
    square()
