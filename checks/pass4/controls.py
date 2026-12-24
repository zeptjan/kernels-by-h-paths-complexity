from verify import *
from stronger import compact,diff
assert __debug__
L={(0,1),(1,0)}
S={(0,0),(0,1),(1,1),(1,2),(2,2)}
R=set(product(range(3),repeat=2))-{(0,2)}
def threshold(mode,H,h,m):
    t=2*h+2
    p,z=t,t+1
    J=[list(range(i))+[p] for i in range(t)]+[[z]+list(range(1,t,2)),list(range(t))]
    g,ed=compact(J,H,mode,[p])
    s=len(J)
    for i in range(t):
        # Add literal entry, two routes per arc and one bridge. In L a private
        # y is needed because compact omitted all guards for the wire-only ports.
        if mode=='L':
            y=g.new()
            g.arc(i,y,0);g.arc(y,s,0)
            left,right,beta,b=[1,0],[0,1],1,0
        else:
            y=s+1+i
            left,right,beta,b=[0],[2],2,2
        driver=s+1+2*s+i if mode=='R' else y
        # The normalized S host also has d. Entry is at y. In R arrival is b.
        nodes=[g.new() for _ in range(5)]
        def path(u,v,word):
            for c in word[:-1]:
                w=g.new()
                g.arc(u,w,c)
                g.arc(w,y,beta)
                u=w
            g.arc(u,v,word[-1])
        path(driver,nodes[0],left)
        edges=[(0,1),(2,3)] if i<m else [(0,4),(4,1),(2,4),(4,3)]
        for a,d in edges:
            for word in (left,right):path(nodes[a],nodes[d],word*2)
        g.arc(nodes[1],nodes[2],1)
        g.arc(nodes[3],s,b)
        for v in nodes:g.arc(v,y,beta)
    rows=g.rows(H)
    assert all(row>>s&1 for row in rows[s+1:])
    for i,row in enumerate(J):
        expect=set(row)|({s} if i==p or i<m else set())
        assert set(bits(rows[i]&((2<<s)-1)))==expect
    K,A=diff(g,H,ed)
    assert K=={1<<s|1<<m} and A==(K if m%2 else set())
    return g.n

if __name__=='__main__':
    g,ed=compact([()],R,'R',[0])
    p,s,(p,r),col=ed[0]
    c=next(u for u,v in g.e if v==p)
    del g.e[c,r]
    X=g.rows(R)
    g.e[p,r]=col
    Y=g.rows(R)
    assert (Y[c]&~X[c])>>r&1
    print('R shortcut removed, extra gain c->r detected')
    g,ed=compact([()],L,'L',[0])
    K,A=diff(g,L,ed)
    assert K=={2} and A=={3}
    print('no triangle, {s} replaced by {p,s} despite sole pair loss')
    # Negative control on vertex simplicity: ordinary colour-state reach
    # by walks can cross the return to the source guard.
    g,ed=compact([(),()],R,'R',[0])
    def walkrow(i):
        seen={(i,None)}
        q=list(seen)
        for u,a in q:
            for (v,w),b in g.e.items():
                if u==v and (a is None or (a,b) in R) and (w,b) not in seen:
                    seen.add((w,b));q.append((w,b))
        return {w for w,b in seen if w!=i}
    assert 2 in walkrow(1) and 2 not in bits(g.rows(R)[1])
    print('walk-only false positive to sink detected')
    for mode,H in [('L',L),('S',S),('R',R)]:
        v=[threshold(mode,H,h,m) for h in range(7) for m in range(2*h+2)]
        print('hidden pair threshold',mode,len(v),'maxV',max(v),'PASS',flush=True)

