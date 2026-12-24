"""Independent check of the classification and the bounded-path counting reduction.
No imports from the other verification suites. Python >=3.10, assertions enabled.
"""
from collections import Counter
from itertools import combinations, permutations, product
if not __debug__:
    raise SystemExit("Use assertions")

def signature(n,H):
    if len(H)==0:return 'empty',()
    for a in range(n):
        if (a,a) not in H:
            successors=[d for d in range(n) if (a,d) in H]
            if successors:return 'L',(a,min(successors))
    for a in range(n):
        if (a,a) not in H:
            c,d=min(H)
            return 'row',(a,c,d)
    for a,h,b in permutations(range(n),3):
        if {(a,h),(h,b)}<=H and (a,b) not in H:
            return ('R' if (b,a) in H else 'S'),(a,h,b)
    # Search all triples of mutually inequivalent representatives directly.
    for a,b,c in permutations(range(n),3):
        if any((i,j) in H and (j,i) in H for i,j in combinations((a,b,c),2)):continue
        if (a,b) in H and (a,c) not in H:return 'order',(a,b,c)
        if all((i,j) not in H for i,j in permutations((a,b,c),2)):return 'anti',(a,b,c)
        if (c,a) in H and (c,b) in H and (a,b) not in H and (b,a) not in H:
            return 'fork',(a,b,c)
    return 'universal',()

def criterion(n,H):
    # Reflexive transitive tables have one distinct row per mutual class.
    rows=[frozenset(j for j in range(n) if (i,j) in H) for i in range(n)]
    return bool(H) and (any(i not in rows[i] for i in range(n)) or
            any(not rows[j]<=rows[i] for i,j in H) or len(set(rows))>2)

def signatures():
    groups={}
    counts=Counter()
    for n in range(5):
        pairs=list(product(range(n),repeat=2))
        for mask in range(1<<len(pairs)):
            H={edge for i,edge in enumerate(pairs) if mask>>i&1}
            mode,C=signature(n,H)
            assert bool(C)==criterion(n,H)
            counts[mode]+=1
            if C:
                restricted=tuple((i,j) for i in range(len(C)) for j in range(len(C))
                                 if (C[i],C[j]) in H)
                # Record when two role names denote the very same colour.
                groups.setdefault((mode,restricted,tuple(C.index(x) for x in C)),(mode,H,C))
    assert sum(counts.values())==66067
    print('Tables',sum(counts.values()),sorted(counts.items()),'signatures',len(groups),flush=True)
    return list(groups.values())

class Host:
    def __init__(self):
        self.adj=[]
    def node(self):
        self.adj.append({})
        return len(self.adj)-1
    def edge(self,x,y,t):
        assert x!=y and y not in self.adj[x]
        self.adj[x][y]=t
    def paths(self,H):
        # Recurse over all simple paths, not just paths from gate vertices.
        rows=[set() for _ in self.adj]
        high=0
        def search(path,prev):
            nonlocal high
            for v,t in self.adj[path[-1]].items():
                if v in path or (prev is not None and (prev,t) not in H):continue
                rows[path[0]].add(v)
                high=max(high,len(path))
                assert high<=9,(path,v)
                search(path+(v,),t)
        for v in range(len(rows)):search((v,),None)
        return rows,high

def families(rows):
    # Solve all rows without assuming a unique extension or a prescribed kernel.
    # A partial assignment branches on the first undecided vertex if no row forces it.
    N=len(rows)
    def search(K,D):
        while True:
            old=len(K)+len(D)
            for i,out in enumerate(rows):
                if out & K:D.add(i)
                if out <= D:K.add(i)
                if i in K:D.update(out)
            if K & D:return
            if len(K)+len(D)==old:break
        if old==N:
            assert all((i in K)==out.isdisjoint(K) for i,out in enumerate(rows))
            yield frozenset(K)
        else:
            v=next(i for i in range(N) if i not in K and i not in D)
            yield from search(K|{v},D.copy())
            yield from search(K.copy(),D|{v})
    return set(search(set(),set()))

def circuit(n,table,invert):
    # Build a sum of minterms via binary NOR. The two truth-table runs share no
    # predicted gate values with the kernel search. A unit NOR gives negation.
    ops=[None]*n
    def gate(*args):
        ops.append(tuple(dict.fromkeys(args)))
        return len(ops)-1
    def union(x,y):return gate(gate(x,y))
    neg=[gate(i) for i in range(n)]
    acc=gate(gate())
    for word in range(1<<n):
        if not table>>word&1:continue
        term=gate()
        for i in range(n):
            wrong=neg[i] if word>>i&1 else i
            term=gate(gate(term),wrong)
        acc=union(acc,term)
    return ops,gate(acc) if invert else acc

def wired(ops,o,mode,C):
    # Each gate reads the selected true ports of its inputs.
    J=[[] for _ in ops]
    def add(*row):
        J.append(list(row))
        return len(J)-1
    for i,row in enumerate(ops):
        if row is None:J[i]=[add(i)]
        else:J[i]=list(row)
    p=len(J)
    add(o,p+1);add(p+2);add(p)
    g=Host()
    nodes=[g.node() for _ in J]
    s,r=g.node(),g.node()
    if mode in ('L','row'):
        for x,row in enumerate(J):
            for j in row:g.edge(x,j,C[0])
        if mode=='L':
            a,d=C
            g.edge(p,r,a);g.edge(r,s,d)
            edit=(r,s,a)
        else:
            a,c,d=C
            g.edge(p,r,c);g.edge(r,s,d)
            edit=(p,r,a)
    elif mode=='order':
        a,b,c=C
        for x,row in enumerate(J):
            for j in row:
                t=g.node()
                g.edge(x,t,a);g.edge(t,j,b);g.edge(t,s,c)
        g.edge(p,r,a);g.edge(r,s,b)
        edit=(r,s,c)
    else:
        a,h,b=C
        parts=[(g.node(),g.node(),g.node()) for _ in J]
        for i,(y,c,d) in enumerate(parts):
            g.edge(i,y,a);g.edge(y,s,b);g.edge(y,c,h)
            g.edge(c,d,b);g.edge(d,y,b)
            if mode=='R':g.edge(c,i,a)
            for j in J[i]:
                if mode=='R':g.edge(d,parts[j][1],a)
                else:g.edge(d,j,b)
        if mode=='R':
            g.edge(parts[p][1],r,a);g.edge(p,r,b);g.edge(r,s,b)
            edit=(p,r,a)
        else:
            g.edge(p,r,a);g.edge(r,s,a)
            edit=(r,s,b)
    return g,nodes[:len(ops)],p,s,edit

def clauses(ops,o,mode,C):
    G,B,R=C
    g=Host()
    # Pair index 1 means true.
    vals=[]
    def obstruction():
        if mode=='anti':
            a,b,c=[g.node() for _ in range(3)]
            g.edge(a,b,R);g.edge(b,c,G);g.edge(c,a,B)
            return (a,b,c)
        x,y,z,p,r,q,t=block=[g.node() for _ in range(7)]
        g.edge(x,y,R);g.edge(y,z,R);g.edge(z,x,R)
        g.edge(x,p,B);g.edge(p,r,G);g.edge(r,y,B);g.edge(r,z,B)
        g.edge(y,q,G);g.edge(q,t,B);g.edge(t,x,G)
        return block
    for i,row in enumerate(ops):
        # Interleave gates and clauses so a contradiction can be detected early.
        u,v=g.node(),g.node()
        vals.append((u,v))
        g.edge(u,v,G);g.edge(v,u,G)
        if row is None:continue
        for values in product((0,1),repeat=len(row)):
            wrong=tuple(int(v) for v in values)+(int(any(values)),)
            f=obstruction()
            prev=None
            for name,bit in zip(row+(i,),wrong):
                pos=g.node()
                if prev is not None:g.edge(prev,pos,G)
                g.edge(pos,vals[name][bit],B)
                for x in f:g.edge(x,pos,G)
                prev=pos
    q,p,r,s=[g.node() for _ in range(4)]
    for x in obstruction():g.edge(x,q,B)
    g.edge(q,p,G);g.edge(p,vals[o][1],B);g.edge(p,r,B);g.edge(r,s,B)
    return g,[v[1] for v in vals],p,s,(r,s,G)

def test(mode,H,C,n,table,inv):
    ops,o=circuit(n,table,inv)
    make=clauses if mode in ('anti','fork') else wired
    g,nodes,p,s,(i,j,new)=make(ops,o,mode,C)
    before,d=g.paths(H)
    assert new!=g.adj[i][j] and not g.adj[s]
    g.adj[i][j]=new
    after,e=g.paths(H)
    assert s in before[p] and after==[row-{s} if v==p else row for v,row in enumerate(before)]
    old,post=families(before),families(after)
    assert len(old)==1<<n and post<=old
    accepted=set()
    labels=set()
    for K in old:
        word=sum(int(nodes[i] in K)<<i for i in range(n))
        assert word not in labels
        labels.add(word)
        truth=[bool(word>>i&1) for i in range(n)]
        for row in ops[n:]:truth.append(not any(truth[t] for t in row))
        assert truth==[v in K for v in nodes]
        assert truth[o]==(bool(table>>word&1)!=inv)
        if (K in post)!=inv:accepted.add(word)
    assert sum(1<<w for w in accepted)==table
    return max(d,e),len(before)

def main():
    # Exhaustively check the search against subset enumeration on three vertices.
    pairs=list(permutations(range(3),2))
    for mask in range(64):
        rows=[{j for t,(u,j) in enumerate(pairs) if u==i and mask>>t&1} for i in range(3)]
        brute={frozenset(i for i in range(3) if x>>i&1) for x in range(8)
               if all(bool(x>>i&1)==(not any(x>>j&1 for j in rows[i])) for i in range(3))}
        assert families(rows)==brute
    print('Enumeration controls 64 PASS')
    reps=signatures()
    cases=[(n,f) for n in range(3) for f in range(1<<(1<<n))]+[(3,0x96),(3,0x80),(3,0x17)]
    summary=Counter()
    maximum=0
    lengths=Counter()
    for mode,H,C in reps:
        for n,f in cases:
            for inv in [False,True]:
                d,N=test(mode,H,C,n,f,inv)
                lengths[mode]=max(lengths[mode],d)
                maximum=max(maximum,N)
                summary[mode]+=1
    print('Edits',sum(summary.values()),sorted(summary.items()))
    print('Longest path observed by case (arcs)',sorted(lengths.items()))
    print('Largest host (vertices)',maximum)
    print('PASS labelled survival and destruction, full relations, path cap and uniqueness')
if __name__=='__main__':main()
