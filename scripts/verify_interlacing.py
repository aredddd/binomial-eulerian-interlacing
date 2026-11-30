"""Exact verification (integer/rational arithmetic only) that the binomial Eulerian polynomials
A~_n(t) = sum_{sigma in S_n} (1+t)^fix t^exc have simple negative real roots and that the roots
of A~_{n-1} strictly interlace those of A~_n, for all n <= N.

Usage: python3 verify_interlacing.py 60

Uses the recurrence A~_{n+1} = (1+(n+1)t) A~_n + t(1-t) A~_n' - n t A~_{n-1}, checked against the
definition by brute force for n <= 7. Sign evaluations at rational points certify one root in each
gap, so no floating point is involved.
"""
import itertools, sys
from fractions import Fraction as F
# polynomials as integer coefficient lists, low degree first
def add(a,b):
    n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def der(a): return [i*a[i] for i in range(1,len(a))] or [0]
def trim(a):
    while len(a)>1 and a[-1]==0: a=a[:-1]
    return a
def sgn(a,x):
    v=F(0)
    for c in reversed(a): v=v*x+c
    return (v>0)-(v<0)
def brute(n):
    s=[0]
    for p in itertools.permutations(range(n)):
        fx=sum(1 for i in range(n) if p[i]==i); ex=sum(1 for i in range(n) if p[i]>i)
        q=[0]*ex+[1]
        for _ in range(fx): q=mul(q,[1,1])
        s=add(s,q)
    return trim(s)
N=int(sys.argv[1])
A=[[1],[1,1]]
for n in range(1,N):
    p=add(mul([1,1+n],A[n]), mul([0,1,-1],der(A[n])))
    p=add(p,[-c for c in mul([0,n],A[n-1])])
    A.append(trim(p))
for n in range(8): assert A[n]==brute(n),n
print("recurrence matches definition for n<=7; A_4 =",A[4])
# isolating intervals (lo,hi) for roots, listed from largest root to smallest
iv=[(F(-2),F(-1,2))]  # A_1 root -1
assert sgn(A[1],iv[0][0])*sgn(A[1],iv[0][1])<0
def refine(p,lo,hi):
    m=(lo+hi)/2; s=sgn(p,m)
    if s==0: m=(lo+m)/2; s=sgn(p,m)
    return (lo,m) if sgn(p,lo)*s<0 else (m,hi)
for n in range(2,N+1):
    p=A[n]; q=A[n-1]
    # refine old intervals until p has no sign change across them
    for i in range(len(iv)):
        lo,hi=iv[i]
        while not (sgn(p,lo)==sgn(p,hi)!=0 and sgn(p,hi)==(-1)**(i+1)):
            lo,hi=refine(q,lo,hi)
            assert hi-lo>F(1,10**400), ("FAIL interlacing",n,i)
        iv[i]=(lo,hi)
    # p(0)=1>0, p(hi_1)<0, ..., sign alternates => one root in each of n gaps
    B=2*iv[-1][0]-1
    while sgn(p,B)!=(-1)**n: B*=2
    pts=[F(0)]+[x for (lo,hi) in iv for x in (hi,lo)]+[B]
    new=[(pts[2*k+1],pts[2*k]) for k in range(n)]
    for lo,hi in new: assert sgn(p,lo)*sgn(p,hi)<0
    iv=new
print("exact check: A_n real-rooted with simple negative roots, strictly interlaced by A_{n-1}, for all n <=",N)
