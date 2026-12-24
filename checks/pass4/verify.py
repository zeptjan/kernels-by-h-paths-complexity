"""Independent, no supplied imports. Python >=3.10, assertions ON."""
from itertools import product,permutations
from collections import Counter
import sys
assert __debug__
stats=Counter()
def bits(m):
    while m:
        b=m & -m
        yield b.bit_length()-1
        m-=b

class Graph:
    def __init__(self,n):
        self.n=n
        self.e={}
    def new(self):
        self.n+=1
        return self.n-1
    def arc(self,i,j,c):
        assert i!=j and (i,j) not in self.e and 0<=min(i,j)<=max(i,j)<self.n
        self.e[i,j]=c
    def rows(self,H):
        # Each active prefix remembers ALL used vertices, not just colour and end.
        out=[[] for i in range(self.n)]
        for (i,j),c in self.e.items(): out[i].append((j,c,1<<j))
        R=[]
        for i in range(self.n):
            row=0
            todo=[(i,None,1<<i)]
            while todo:
                u,a,mask=todo.pop()
                for v,c,b in out[u]:
                    if b&mask or (a!=None and (a,c) not in H): continue
                    row|=b
                    todo.append((v,c,mask|b))
            assert not row>>i&1
            R.append(row)
        return R

def kernels(R):
    # Independent dominating sets via a disjoint cover search. Each vertex
    # must be covered by itself or by a reachable selected endpoint.
    allv=(1<<len(R))-1
    cover=[1<<i for i in range(len(R))]
    choices=[]
    for i,row in enumerate(R):
        choices.append(row|1<<i)
        for j in bits(row): cover[j]|=1<<i
    ban=[a|b for a,b in zip(cover,choices)]
    order=sorted(range(len(R)),key=lambda i:choices[i].bit_count())
    family=set()
    def go(k,left,can):
        while left:
            few=len(R)+2
            for i in order:
                if left>>i&1:
                    d=choices[i]&can
                    size=d.bit_count()
                    if not size:return
                    if size<few:
                        few=size
                        opts=d
                        if few==1:break
            if few==1:
                j=opts.bit_length()-1
                k|=opts
                left&=~cover[j]
                can&=~ban[j]
            else:
                for j in bits(opts):
                    can ^= 1<<j
                    go(k|1<<j,left&~cover[j],can&~ban[j])
                return
        assert k not in family and all(bool(k>>i&1)==(not (k&r)) for i,r in enumerate(R))
        family.add(k)
    go(0,allv,allv)
    return family

def shapes(n,H):
    # BFS positive words, with start initially unmarked.
    paths={}
    for a in range(n):
        todo=[(a,())]
        for v,w in todo:
            for b in range(n):
                if (v,b) in H and (a,b) not in paths:
                    paths[a,b]=w+(b,)
                    todo.append((b,w+(b,)))
    cyc=[i for i in range(n) if (i,i) in paths]
    for i in cyc:
        if (i,i) not in H:return ('L',i,i,paths[i,i][0],())
    for a,b in product(cyc,repeat=2):
        if (a,b) in paths and (a,b) not in H:
            return ('R' if (b,a) in H else 'S',a,b,a,paths[a,b][:-1])

def compile_ports(J,H,shape,p,tree=False):
    mode,a,b,d,M=shape
    m=len(J)
    g=Graph(m+1)
    s=m
    Y=[g.new() for _ in J]
    C=[g.new() for _ in J] if mode=='R' else []
    exits=list(Y)
    if tree:
        assert mode!='L' and (b,b) in H
        while len(exits)>1:
            u=g.new()
            for _ in range(2):g.arc(exits.pop(),u,b)
            exits.insert(0,u)
    for j in exits:g.arc(j,s,b)
    for i,row in enumerate(J):
        assert i not in row and len(row)==len(set(row))
        y=Y[i]
        g.arc(i,y,a)
        def chain(target,word):
            u=y
            for h in word[:-1]:
                z=g.new()
                g.arc(u,z,h)
                g.arc(z,y,b)
                u=z
            g.arc(u,target,word[-1])
        if mode=='R':
            chain(C[i],M)
            z=g.new()
            g.arc(C[i],i,a)
            g.arc(C[i],z,b)
            g.arc(z,y,b)
            for j in row:g.arc(z,C[j],a)
        elif mode=='S':
            for j in row:chain(j,M+(b,))
        else:
            for j in row:g.arc(i,j,a)
    r=g.new()
    g.arc(p,r,b if mode=='R' else a)
    g.arc(r,s,b if mode=='R' else d)
    if mode=='R':
        g.arc(C[p],r,a)
        return g,(p,r),a
    return g,(r,s),b

def build(A,B,short):
    n=max(1,A.bit_length()) if not short else A.bit_length()-1
    J=[(i+n,) for i in range(n)]+[(i,) for i in range(n)]
    def node(*args):
        J.append(args)
        return len(J)-1
    def tri(o):
        q=len(J)
        node(o,q+1)
        node(q+2)
        node(q)
        return q
    if short:
        o=node(*range(n))
        p=tri(o)
    else:
        for t in [A,B]:
            z=node(node())
            for i in range(n):
                z=node(node(z,i+n)) if t&(1<<i) else node(node(z),i)
            o=z
            p=tri(o)
        assert (len(J),sum(map(len,J)))==(6*n+10,8*n+10)
    # Direct arithmetic oracle for every auxiliary gate, independent of wires.
    expected=[]
    for x in range(A):
        val=[(x>>i)&1 for i in range(n)]+[1-(x>>i&1) for i in range(n)]
        if short:val.extend([x==0,0,0,1])
        else:
            for t in [A,B]:
                val.extend([1,0])
                for i in range(n):
                    lo=1<<i
                    less=x%(2*lo)<t%(2*lo)
                    mid=not (less if t&lo else x%lo<t%lo)
                    val.extend([mid,less])
                val.extend([0,0,1])
        assert len(val)==len(J)
        expected.append(sum(int(bit)<<i for i,bit in enumerate(val))|1<<len(J))
    return J,p,o,expected

def check(H,sh,A,B,short=False,tree=False):
    J,p,o,expected=build(A,B,short)
    g,edit,col=compile_ports(J,H,sh,p,tree)
    s=len(J)
    R=g.rows(H)
    E=g.e.copy()
    assert E[edit]!=col
    g.e[edit]=col
    assert g.e.keys()==E.keys() and [k for k in E if E[k]!=g.e[k]]==[edit]
    S=g.rows(H)
    assert not S[s] and not S[p]>>s&1 and R==[r|(1<<s if i==p else 0) for i,r in enumerate(S)]
    assert all((S[i]&((2<<s)-1))==sum(1<<j for j in row) for i,row in enumerate(J))
    assert all(row>>s&1 for row in S[s+1:])
    K,L=map(kernels,[R,S])
    assert len(K)==A and len(L)==B and K==set(expected) and L==set(expected[:B])
    assert L=={k for k in K if k>>o&1} and all(not k>>p&1 for k in L)
    if tree:
        deg=Counter(v for e in E for v in e)
        stats['max_degree']=max(stats['max_degree'],max(deg.values()))
    stats[sh[0]]+=1
    stats['rows']+=2*g.n
    stats['maxV']=max(stats['maxV'],g.n)
    stats['maxE']=max(stats['maxE'],len(E))
    stats['kernels']+=len(K)+len(L)
    stats['edits']+=1

def census(n):
    P=list(product(range(n),repeat=2))
    for m in range(1<<(n*n)):
        H={P[i] for i in bits(m)}
        sh=shapes(n,H)
        if sh:yield H,sh

def run(task):
    L={(0,1),(1,0)}
    S={(0,0),(0,1),(1,1),(1,2),(2,2)}
    R=set(product(range(3),repeat=2))-{(0,2)}
    if task=='small':
        # Cross-check search on every loopless four-vertex relation.
        edges=list(permutations(range(4),2))
        for m in range(4096):
            rows=[0]*4
            for i in bits(m):
                u,v=edges[i]; rows[u]|=1<<v
            assert kernels(rows)=={k for k in range(16) if all(bool(k>>i&1)==(not(k&r)) for i,r in enumerate(rows))}
        print('4096 solver controls OK',flush=True)
        for d in range(1,4):
            for H,sh in census(d):
                stats['patterns']+=1
                for n in range(1,5):check(H,sh,2**n,1,True)
                for a in range(16):
                    for b in range(a+1):check(H,sh,a,b)
        assert stats['patterns']==296
    elif task=='four':
        for H,sh in census(4):
            stats['patterns']+=1
            check(H,sh,5,3)
    elif task=='large':
        for H in [L,S,R]:
            sh=shapes(3,H)
            for a in range(16,49):
                for b in range(a+1):check(H,sh,a,b)
            for a in [63,64,65,127,128,129,255,256,257,1023,1024,1025]:
                for b in [0,a//2,a-1,a]:check(H,sh,a,b)
            check(H,sh,4096,1,True)
            print('completed',sh[0],dict(stats),flush=True)
    elif task=='words':
        for k in range(1,12):
            for H in [{(i,(i+1)%(k+1)) for i in range(k+1)},
                      {(i,i+1) for i in range(k+1)}|{(0,0),(k+1,k+1)},
                      {(i,i+1) for i in range(k+1)}|{(i,i) for i in range(k+2)}|{(k+1,0)}]:
                mode,a,b,d,M=shapes(k+2,H) if (0,0) not in H else ('R' if (k+1,0) in H else 'S',0,k+1,0,())
                sh=(mode,a,b,d,tuple(range(1,k+1)) if mode!='L' else ())
                assert b==k+1 or mode=='L'
                for A,B in [(0,0),(1,0),(5,5),(16,7),(31,12)]:
                    check(H,sh,A,B)
                    if mode!='L':check(H,sh,A,B,tree=True)
    else:raise ValueError(task)
    print('PASS',task,dict(stats),flush=True)
if __name__=='__main__':
    for task in sys.argv[1:] or ['small','four','large','words']:
        stats.clear()
        run(task)


