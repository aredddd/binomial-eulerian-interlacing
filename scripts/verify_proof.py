"""Exact (rational arithmetic) sanity checks of every step of the proof."""
import itertools, random, math
from fractions import Fraction as F

def padd(a,b):
    n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
def pmul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def psc(c,a): return [c*x for x in a]
def pder(a): return [i*a[i] for i in range(1,len(a))] or [0]
def trim(a):
    a=list(a)
    while len(a)>1 and a[-1]==0: a.pop()
    return a
def ppow(b,e):
    r=[1]
    for _ in range(e): r=pmul(r,b)
    return r
def num_real_roots_distinct(p):
    """(number of distinct real roots, degree of gcd(p,p')) via Sturm, exact."""
    p=trim([F(x) for x in p]); n=len(p)-1
    if n==0: return 0,0
    def prem(a,b):
        a=list(a)
        while len(a)>=len(b) and any(a):
            c=a[-1]/b[-1]; d=len(a)-len(b)
            for i in range(len(b)): a[i+d]-=c*b[i]
            a.pop()
            a=trim(a) if a else [F(0)]
        return a if a else [F(0)]
    seq=[p,trim(pder(p))]
    while any(seq[-1]) and len(seq[-1])>1:
        seq.append([-x for x in prem(seq[-2],seq[-1])])
    if not any(seq[-1]): seq.pop()
    g=len(seq[-1])-1
    lead=lambda q:(q[-1]>0)-(q[-1]<0)
    def var(f):
        s=[x for x in map(f,seq) if x]; return sum(1 for a,b in zip(s,s[1:]) if a!=b)
    return var(lambda q:lead(q)*(-1)**(len(q)-1))-var(lead), g
def real_rooted(p):
    """True iff all roots real (multiplicities allowed), exact."""
    p=trim([F(x) for x in p])
    # make squarefree: divide by gcd(p,p')
    def gcd(a,b):
        a,b=trim(a),trim(b)
        while any(b):
            # a mod b
            a=list(a)
            while len(a)>=len(b) and any(a):
                c=a[-1]/b[-1]; d=len(a)-len(b)
                for i in range(len(b)): a[i+d]-=c*b[i]
                a.pop(); a=trim(a) if a else [F(0)]
            a,b=b,(a if a else [F(0)])
        return a
    def div(a,b):
        a=list(a); q=[F(0)]*(len(a)-len(b)+1)
        while len(a)>=len(b) and any(a):
            c=a[-1]/b[-1]; d=len(a)-len(b); q[d]=c
            for i in range(len(b)): a[i+d]-=c*b[i]
            a.pop()
        return q
    g=gcd(p,pder(p))
    # all roots of p real  <=>  squarefree part real-rooted (same root set)
    sq=div(p,g) if len(g)>1 else p
    r,_=num_real_roots_distinct(sq)
    return r==len(trim(sq))-1

# ---------- Step 0: definitions and recurrences ----------
def G_brute(n):
    """G_n(t,s)=sum_sigma (t+s)^exc (1+s)^aexc (1+t+s)^fix as dict {(i,k):coef of t^i s^k}"""
    def mul2(A,B):
        R={}
        for (i,k),x in A.items():
            for (j,l),y in B.items(): R[(i+j,k+l)]=R.get((i+j,k+l),0)+x*y
        return R
    tot={}
    for p in itertools.permutations(range(n)):
        m={(0,0):1}
        for i in range(n):
            fac={(1,0):1,(0,1):1} if p[i]>i else ({(0,0):1,(0,1):1} if p[i]<i else {(0,0):1,(1,0):1,(0,1):1})
            m=mul2(m,fac)
        for key,v in m.items(): tot[key]=tot.get(key,0)+v
    return tot
def c_rec(N):
    """c_{n,k}(t) (b=1) via c'_k=(k+1)[t c_{k+1}+(1+t)c_k]+k c_{k-1}"""
    c=[[1]]; out=[c]
    for n in range(N):
        m=len(c); get=lambda k:(c[k] if 0<=k<m else [0]); new=[]
        for k in range(m+1):
            p=psc(k+1,padd(pmul([0,1],get(k+1)),pmul([1,1],get(k)))); p=padd(p,psc(k,get(k-1))); new.append(trim(p))
        c=new; out.append(c)
    return out
C=c_rec(40)
for n in range(1,7):
    g=G_brute(n)
    for k in range(n+1):
        brute=trim([g.get((i,k),0) for i in range(n+1)])
        assert brute==C[n][k],(n,k)
    assert C[n][n]==[math.factorial(n)]
print("Step 0 ok: recurrence for c_{n,k} matches the definition of G_n for n<=6; c_{n,n}=n!")
# binomial Eulerian = c_{n,0}
def binom_eulerian(n):
    tot=[0]
    for p in itertools.permutations(range(n)):
        fx=sum(p[i]==i for i in range(n)); ex=sum(p[i]>i for i in range(n))
        tot=padd(tot,pmul([0]*ex+[1],ppow([1,1],fx)))
    return trim(tot)
for n in range(8): assert binom_eulerian(n)==C[n][0]
for n in range(39): assert C[n+1][0]==trim(padd(pmul([1,1],C[n][0]),pmul([0,1],C[n][1] if n>=1 else [0])))
print("Step 0 ok: c_{n,0} is the binomial Eulerian polynomial (n<=7); A~_{n+1}=(1+t)c_{n,0}+t c_{n,1}")

# ---------- Lemmas A and B: T f real-rooted ----------
def T(f,a,b):
    f1=pder(f); f2=pder(f1)
    g=padd(padd(f,psc(a+b,f1)),psc(a*b,f2))
    return trim(padd(padd([0]+g,psc(a+b,f)),psc(a*b,f1)))
random.seed(2026)
rq=lambda lo,hi:F(random.randint(lo*12,hi*12),12)
cntA=cntB=0
for _ in range(4000):
    n=random.randint(0,9)
    a,b=rq(0,6),rq(0,6)                      # Lemma A: a,b>=0, roots <=0
    f=[F(1)]
    for _ in range(n): f=pmul(f,[rq(0,8),1])  # root -r, r>=0 (repeats and zeros allowed)
    assert real_rooted(T(f,a,b)); cntA+=1
    a,b=rq(0,6),-rq(0,6)                     # Lemma B: ab<=0, arbitrary real roots
    if random.random()<.5: a,b=b,a
    f=[F(1)]
    for _ in range(n): f=pmul(f,[rq(-8,8),1])
    assert real_rooted(T(f,a,b)); cntB+=1
print(f"Lemma A ok on {cntA} random instances, Lemma B ok on {cntB} random instances (exact Sturm test)")
# Lemma A genuinely needs nonpositive roots when a,b>0:
bad=T(ppow([F(-7,2),1],5),F(1),F(1))
print("  (sanity) a=b=1, f=(w-7/2)^5: T f real-rooted?",real_rooted(bad))

# ---------- Proposition 1: P_n(a,b;w) real-rooted in w for all real a,b ----------
def P(n,a,b):
    p=[F(1)]
    for _ in range(n): p=T(p,a,b)
    return p
cnt=0
for n in range(1,13):
    for _ in range(40):
        a,b=rq(-6,6),rq(-6,6)
        p=P(n,a,b); assert len(p)==n+1 and p[-1]==1
        assert real_rooted(p); cnt+=1
# P_n(t,1;w) coefficients are c_{n,k}(t)/k!
for n in range(1,10):
    t=rq(-5,5); p=P(n,t,F(1))
    for k in range(n+1):
        assert p[k]==sum(F(co)*t**i for i,co in enumerate(C[n][k]))/math.factorial(k)
print(f"Proposition 1 ok on {cnt} random real (a,b), n<=12; P_n(t,1;w)=sum c_{{n,k}}(t) w^k/k! confirmed")

# ---------- Consequence: alpha*c_0+beta*c_1 real-rooted, and the final interlacing ----------
for n in range(1,31):
    for _ in range(6):
        al,be=rq(-9,9),rq(-9,9)
        if al==0 and be==0: continue
        assert real_rooted(trim(padd(psc(al,C[n][0]),psc(be,C[n][1]))))
    for _ in range(6):
        al,be=rq(-9,9),rq(-9,9)
        if al==0 and be==0: continue
        assert real_rooted(trim(padd(psc(al,C[n][0]),psc(be,C[n+1][0]))))
print("Obreschkoff pencils ok: alpha*c_{n,0}+beta*c_{n,1} and alpha*A~_n+beta*A~_{n+1} real-rooted, n<=30 (random alpha,beta)")
print("ALL CHECKS PASSED")
