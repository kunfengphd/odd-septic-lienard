"""Exact polynomial arithmetic for the degree-nine boundary calculation."""
from fractions import Fraction as Q
from math import comb

def add(*ps):
    return [sum((a[i] for a in ps if i < len(a)), Q(0)) for i in range(max(map(len,ps)))]
def mul(p,q):
    return [sum((p[j]*q[i-j] for j in range(max(0,i+1-len(q)),min(len(p),i+1))), Q(0))
            for i in range(len(p)+len(q)-1)]
def der(p):
    return [i*p[i] for i in range(1,len(p))]
def mean(p):
    return sum((c*Q(comb(i,i//2),2**i) for i,c in enumerate(p) if i%2==0),Q(0))
def integrate(p):
    return [Q(0)]+[Q(c,i+1) for i,c in enumerate(p)]
f = [0,0,0,Q(21,16),0,-Q(189,80),0,0,0,1]
x = [0,1]
rhs=mul([0,2],f)
P=[Q(0)]*len(f)
for i in range(len(P)-1,0,-2):
    P[i]=Q((i+2)*(P[i+2] if i+2<len(P) else 0)-rhs[i+1],i+1)
assert add(mul([1,0,-1],der(P)),mul([0,-1],P))==rhs
q=integrate(mul(der(P),add(f,P)))
q[0]=-sum(q)-sum(f)*(sum(f)+sum(P))
assert [int(t*25600) for t in q[::2]]==[-315,0,0,0,11025,-17640,-126,10536,-1368,-2048]
W=[0,Q(3,4)*f[3],Q(5,8)*f[5],0,Q(63,128)]
assert sum(W)==sum(der(W))==0 and sum(der(der(W)))==Q(189,64)
D=-mean(add(mul(f,der(q)),mul(der(P),q)))
assert D==Q(-3692871,6710886400) and D*Q(4,3)==Q(-1230957,1677721600)
print('P times 40:', [int(t*40) for t in P])
print('Q times 25600:', [str(t*25600) for t in q])
print('D =', D, 'B correction =',D*Q(4,3))
