"""Independent numerical check of the ordinary arc-deletion precedent."""
from verify import kernels
assert __debug__
n=43
steps=(1,7,8)
R=[sum(1<<((i+d)%n) for d in steps) for i in range(n)]
assert not kernels(R)
print('C43(1,7,8) empty family')
for d in steps:
    S=R.copy()
    S[0]^=1<<d
    K=kernels(S)
    assert K
    print('deleted (0,%d), count %d, witness'%(d,len(K)),[i for i in range(n) if min(K)>>i&1])
print('PASS (translations cover all arcs)')

