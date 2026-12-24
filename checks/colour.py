"""Replay the preprint's four-cycle construction and the bipartite replacement."""
from itertools import product,combinations,permutations
from test import Graph

R,G,B=0,1,2
col=range(3)
eq={(i,i) for i in col}
fork=eq|{(R,G),(R,B)}

def kernels(g,H):
    # K_i = NOR of all the reachable K_j. Propagate until a branch is needed.
    r=[g.reach(H,x) for x in range(len(g.g))]
    def search(k):
        while True:
            old=len(k)
            for i,row in enumerate(r):
                if any(k.get(t)==1 for t in row): ans=0
                elif all(t in k for t in row): ans=1
                else:
                    if k.get(i)==1:
                        for t in row:
                            if t not in k:k[t]=0
                    continue
                if i in k and k[i]!=ans:return
                k[i]=ans
            if len(k)==old:break
        if len(k)==len(r):
            assert all(bool(k[i])==(not any(k[t] for t in row)) for i,row in enumerate(r))
            yield frozenset(i for i in k if k[i]);return
        i=next(v for v in range(len(r)) if v not in k)
        for b in [1,0]: yield from search(k|{i:b})
    return list(search({}))

def block(g,H,L):
    ports={c:g.fresh() for c in L}
    for i,j in zip(L,L[1:]+L[:1]):g.edge(ports[i],ports[j],G)
    if H==eq:
        x,y,z=f=[g.fresh() for _ in range(3)]
        g.edge(x,y,R);g.edge(y,z,G);g.edge(z,x,B)
    else:
        x,y,z,p,q,r,t=f=[g.fresh() for _ in range(7)]
        for u,v,c in ((x,y,R),(y,z,R),(z,x,R),(x,p,B),(p,r,G),(r,y,B),(r,z,B),(y,q,G),(q,t,B),(t,x,G)):
            g.edge(u,v,c)
    for u in f:
        for v in ports.values():g.edge(u,v,G)
    return ports

def old(n):
    g=Graph(0)
    P=[block(g,eq,[0,1,2]) for _ in range(n)]
    for i in range(n-1):
        for c in col:
            x,y,z,w=[g.fresh() for _ in range(4)]
            for u,v,t in ((x,y,G),(y,z,B),(z,w,G),(w,x,B),(P[i][c],x,B),(w,P[i+1][c],B)):
                g.edge(u,v,t)
    K=kernels(g,eq)
    choices={tuple(next(i for i,v in p.items() if v in k) for p in P) for k in K}
    assert choices==set(permutations(col,n))
    print('Preprint path on',n,'vertices:',len(g.g),'host vertices,',sum(map(len,g.g)),'arcs,',len(K),'kernels,',len(choices),'extendible choices')
    if n==3: assert (0,1,0) not in choices
    if n==4: assert not K

def new(n,edges,H):
    g=Graph(0)
    def connect(l,r):
        for c in l.keys()&r.keys(): g.edge(l[c],r[c],B)
    def full():return block(g,H,[0,1,2])
    # Use one right copy per vertex with an outgoing constraint.
    P=[full() for _ in range(n)]
    for i in sorted({u for u,v in edges}):
        D=full()
        for j,k in permutations(col,2):
            h=3-j-k
            X=block(g,H,[j,h]); Y=block(g,H,[h,k])
            connect(P[i],X); connect(Y,X); connect(Y,D)
        for u,v in edges:
            if u==i:connect(P[v],D)
    return g,P

if __name__=='__main__':
    for n in [2,3,4]:old(n)
    for name,H in [('antichain',eq),('fork',fork)]:
        for n in (1,2,3,4):
            E=list(combinations(range(n),2))
            g,P=new(n,E,H)
            K=kernels(g,H)
            choices={tuple(next(i for i,v in p.items() if v in k) for p in P) for k in K}
            assert choices==set(permutations(col,n))
            print(name,'K'+str(n),len(g.g),'vertices,',len(choices),'projected colourings')
