"""Small falsification tests for the paper. Python 3.10+, standard library."""
from itertools import product, combinations
from collections import deque,Counter
from random import Random
rng=Random(1605)

def paths(n,H):
    # Words strictly after the start colour, including the end colour.
    w={(a,b):[b] for a,b in H}
    for k in range(n):
        for a,b in product(range(n), repeat=2):
            if (a,k) in w and (k,b) in w:
                z=w[a,k]+w[k,b]
                if (a,b) not in w or len(z)<len(w[a,b]): w[a,b]=z
    return w

def cases(n,H):
    w=paths(n,H)
    for i in range(n):
        if (i,i) in w and (i,i) not in H: return 'L',i,i,w
    for a,b in sorted(w):
        if (a,a) in w and (b,b) in w and (a,b) not in H:
            return ('R' if (b,a) in H else 'S'),a,b,w
    if all((i,i) in H for i in range(n)):
        reps={tuple(j for j in range(n) if (i,j) in H and (j,i) in H) for i in range(n)}
        if len(reps)<=2: return 'Y',None,None,w
    return 'N',None,None,w

class Graph:
    def __init__(self,n):
        self.g=[{} for _ in range(n)]
    def fresh(self):
        self.g.append({})
        return len(self.g)-1
    def edge(self,u,v,c):
        assert u!=v and v not in self.g[u]
        self.g[u][v]=c
    def chain(self,u,v,word):
        assert word
        for c in word[:-1]:
            t=self.fresh()
            self.edge(u,t,c)
            u=t
        self.edge(u,v,word[-1])
    def reach(self,H,x,stop=None):
        seen=set()
        def dfs(u,prev,used):
            for v,c in self.g[u].items():
                if v in used or (prev is not None and (prev,c) not in H): continue
                seen.add(v)
                if v==stop: return True
                if dfs(v,c,used|{v}): return True
            return False
        dfs(x,None,{x})
        return seen

def linked(inst):
    n,e=inst
    g=Graph(n)
    for u,v in e: g.edge(u,v,0)
    def simple(s,t,used):
        if s==t:
            yield used
        else:
            for v in g.g[s]:
                if v not in used: yield from simple(v,t,used|{v})
    return any(x.isdisjoint(y) for x in simple(0,1,{0}) for y in simple(2,3,{2}))

def make(shape,J,queries):
    kind,a,b,w=shape
    m=len(J)
    g=Graph(m+1)
    sink=m
    Y=[g.fresh() for _ in J]
    C=[g.fresh() for _ in J] if kind=='R' else []
    def guard(v,y): g.edge(v,y,w[b,b][-2] if kind=='L' else b)
    for i,outs in enumerate(J):
        y=Y[i]
        g.edge(i,y,a)
        g.edge(y,sink,b)
        first=len(g.g)
        if kind=='L':
            for j in outs: g.edge(i,j,a)
            start=y
        elif kind=='S':
            for j in outs: g.chain(y,j,w[a,b])
            start=y
        else:
            assert kind=='R'
            c=C[i]
            g.chain(y,c,w[a,b][:-1])
            d=g.fresh()
            g.edge(c,i,a); g.edge(c,d,b)
            for j in outs: g.edge(d,C[j],a)
            start=d
        if i in queries:
            n,e=queries[i]
            V=[g.fresh() for _ in range(n)]
            g.chain(start,V[0],w[a,a])
            left=w[a,a]
            right=[b]+w[b,b][:-1]
            for u,v in sorted(e):
                g.chain(V[u],V[v],left*2)
                g.chain(V[u],V[v],right*2)
            g.chain(V[1],V[2],w[a,b][:-1])
            g.edge(V[3],sink,b)
        for v in range(first,len(g.g)): guard(v,y)
    return g

def check(shape,H,J,qs):
    g=make(shape,J,qs)
    m=len(J)
    for i,out in enumerate(J):
        actual=g.reach(H,i)&set(range(m+1))
        expected=set(out)
        if i in qs and linked(qs[i]): expected.add(m)
        assert actual==expected,(H,shape,i,J,qs,actual,expected)
    assert not g.g[m]
    for v in range(m+1,len(g.g)):
        assert m in g.reach(H,v,m),(shape,H,v)
    return len(g.g)

def relaxed(g,H,C,x):
    # Track only protected vertices. A noncyclic step must have both ends protected.
    V=range(len(g.g))
    out=set()
    for k in range(1,len(g.g)+1):
        for rest in combinations([v for v in V if v!=x],k-1):
            S={x,*rest}
            todo=deque([(x,None,frozenset({x}))])
            seen=set(todo)
            while todo:
                u,p,used=todo.popleft()
                if u in S and u!=x: out.add(u)
                for v,c in g.g[u].items():
                    if v in used or (p!=None and (p,c) not in H): continue
                    if c not in C and (u not in S or v not in S): continue
                    state=v,c,used|({v} if v in S else set())
                    if state not in seen: seen.add(state);todo.append(state)
    return out

def power(n,H):
    P=[{a for a in range(n) if (i>>a)&1} for i in range(1,1<<n)]
    T={(i,j) for i,A in enumerate(P) for j,B in enumerate(P) if any(e in H for e in product(A,B))}
    return len(P),T

def dynamic(n,H):
    if len(H)==n*n: return 'Y'
    inc={b for a,b in H}
    out={a for a,b in H}
    pairs=[{x,y} for x in inc for y in out]
    return 'hard' if any(all(e not in H for e in product(A,B)) for A in pairs for B in pairs) else 'N'

def census():
    seen=Counter()
    yes=(4,{(0,1),(2,3)})
    trap=(5,{(0,4),(4,1),(2,4),(4,3)})
    no=(4,{(0,3),(2,1)})
    assert linked(yes) and not linked(trap) and not linked(no)
    # NOR circuit with directed triangle, fan-out, and both answer polarities.
    J=[[],[],[],[0,1],[2,3],[4,6],[7],[5],[0,1,3,4,7]]
    for n in range(1,5):
        pairs=list(product(range(n),repeat=2))
        for mask in range(1<<len(pairs)):
            H={p for i,p in enumerate(pairs) if (mask>>i)&1}
            shape=cases(n,H)
            cat=shape[0]
            seen[n,cat]+=1
            if n==4: continue
            d=cases(*power(n,H))[0]
            assert dynamic(n,H)==(d if d in 'YN' else 'hard')
            if cat in 'LSR':
                check(shape,H,J,{0:yes,1:trap,2:no})
                seen['full']+=1
            else:
                C={i for i in range(n) if (i,i) in shape[3]}
                g=Graph(5)
                for u,v in product(range(5),repeat=2):
                    if u!=v and rng.random()<.43: g.edge(u,v,rng.randrange(n))
                for u in range(5):
                    assert relaxed(g,H,C,u)==g.reach(H,u)
                    seen['relaxed']+=1
        print(n,'colour patterns', {k:seen[n,k] for k in 'YNLSR'})
    print('Full gate and query tests',seen['full'],'protected-walk source rows',seen['relaxed'])
    print('Dynamic expansion comparisons',2+16+512)
    # Two-specified-path instances with all arcs possible on four terminals.
    pairs=[e for e in product(range(4),repeat=2) if e[0]!=e[1]]
    for n,H in [(2,{(1,0),(0,1)}),(3,{(0,0),(0,1),(1,2),(2,2)}),
                (3,set(product(range(3),repeat=2))-{(0,2)})]:
        shape=cases(n,H)
        for mask in range(1<<len(pairs)):
            e={p for i,p in enumerate(pairs) if (mask>>i)&1}
            check(shape,H,[[],[0]],{0:(4,e)})
        print('Branch',shape[0],'all 4096 directed graphs on four terminals passed')
    tally=Counter()
    for _ in range(450):
        n=rng.randint(3,7)
        H={(i,j) for i,j in product(range(n),repeat=2) if rng.random()<.29}
        if rng.random()<.7: H.update((i,i) for i in range(n))
        sh=cases(n,H)
        if sh[0] not in 'LSR':continue
        N=rng.randint(5,8)
        E={(i,j) for i,j in product(range(N),repeat=2) if i!=j and rng.random()<.23}
        check(sh,H,[[],[0,2],[3,4],[1],[0]],{0:(N,E)})
        tally[sh[0]]+=1
    print('Additional random linkage tests',dict(tally))
if __name__=='__main__':
    assert __debug__
    census()
