#!/usr/bin/env python3
"""Natural density of single powers that suffice with M. Standard library.
Two cutoffs, both powers of two. Try 10 16 first. No floating point
is used in the enumeration or certified bounds. Leave assertions on.
"""
from math import isqrt, gcd, lcm
from itertools import combinations
from fractions import Fraction as F
from collections import Counter
from sys import argv
from twist_rule import exponent
from twist_rows import row

def cyclic(B):
    """p^2 = 2(n^2+7), p=2h. Two positive Pell orbits."""
    for n,h in [(1,2),(5,4)]:
        while n<=B:
            assert n*n+7==2*h*h
            if n>=2 and h%4==2:
                yield ('C',2*h),('D',1,n)
            n,h=3*n+4*h,2*n+3*h

def odd_primes(A):
    z=bytearray(b'\1')*(A+1)
    for i in range(2,isqrt(A)+1):
        if z[i]:
            z[i*i::i]=bytes((A-i*i)//i+1)
    return [p for p in range(3,A+1,2) if z[p]]

def squarepart(t,primes):
    """Largest odd u with u^2 dividing t. Here sqrt(t)<A+1 for A>=4."""
    u=1
    while t%2==0:t//=2
    for p in primes:
        if p*p>t:break
        if t%p==0:
            while t%(p*p)==0:
                u*=p;t//=p*p
            if t%p==0:t//=p
    return u

def dihedral(A,B,stats):
    primes=odd_primes(A)
    for n in range(2,A+1):
        if n%4==0:continue
        u=squarepart(n*n+7,primes)
        J=(n*n+7)//(u*u)
        # v/u = sqrt((x^2+7)/(n^2+7)), x>n. The positive even
        # determinant k=u*x-v*n is strictly below 7*u*B/(2*n^2).
        end=(7*u*B)//(2*n*n)
        stats['even determinants']+=end//2
        for k in range(2,end+1,2):
            w2=J*k*k+49
            w=isqrt(w2)
            if w*w!=w2:continue
            stats['squares']+=1
            x,xrem=divmod(n*w+J*u*k,7)
            v,vrem=divmod(u*w+n*k,7)
            if xrem or vrem or not n<x<=B or v%2==0:continue
            assert J*v*v==x*x+7 and (x-n)%2==0 and x>2*n
            g=gcd(u,v)
            r=u//g;s=v//g
            assert s>r and 7*s>4*n and gcd(r,s)==1
            if gcd(n,s)>1 or gcd(x,r)>1 or x%4==0:continue
            yield ('D',s,n),('D',r,x)

def height(a,b):
    h=lcm(5,exponent(a),exponent(b))
    assert h%40==20
    assert row(a,0)==row(b,0)==row(a,h)==row(b,h)
    if a[0]=='D':
        n=a[2];s=a[1];x=b[2]
        r=b[1];g=gcd(n,x);d=r*x-s*n
        assert (h*g)%(2*r*s*n*x)==0 and h>2*n*s*s
        assert d>=2 and d%g==0 and 2*n*d<7*s
        assert 7*h>4*r*n*n*x and 7*r*x>4*n*n
    else:
        assert h>b[2]**2
    return h

def minimal(vals):
    ret=[]
    for x in sorted(set(vals)):
        if all(x%y for y in ret):ret.append(x)
    return ret

def finite_density(H,terms=12):
    """Split according to first hit. Exact rational inclusion-exclusion
    for the smallest 'terms' reduced factors, a union bound for the rest.
    """
    lo=hi=F(0)
    for j,b in enumerate(H):
        factors=minimal(a//gcd(a,b) for a in H[:j])
        assert all(v>1 and v%2==1 for v in factors)
        head=factors[:terms]
        L=lcm(*head)
        good=sum((-1)**i*sum(L//lcm(*S) for S in combinations(head,i))
                 for i in range(len(head)+1))
        free=F(good,L)
        assert 0<=free<=1
        err=sum(F(1,v) for v in factors[terms:])
        hi+=free/(2*b)
        lo+=max(F(0),free-err)/(2*b)
    return lo,hi

def interval(x,y,places=14):
    def out(n):
        d,r=divmod(n,10**places)
        return f'{d}.{r:0{places}d}'
    assert x<=y
    return out(x*10**places//1),out(-((-y*10**places)//1))

def tails(K,B):
    A=1<<K
    C=min(A,1<<((B.bit_length()+1)//3))
    return (F(2,3*B*B),F(2*(K+2),3*A**3),
        F(C*(C+8),6*B*B)+F(7,4*C*B))

def audit(K,P,terms=12,verbose=False):
    assert __debug__ and P>=K>=2 and terms>=2
    A=1<<K;B=1<<P
    print('bounds',A,B,'prior factors per union',terms,flush=True)
    stats=Counter()
    pairs=[*cyclic(B),*dihedral(A,B,stats)]
    assert len(set(pairs))==len(pairs)
    H=minimal(height(a,b) for a,b in pairs)
    print('counts',dict(stats),'pairs',len(pairs),'minimal',len(H))
    print('first bases',H[:12])
    if verbose:
        for h in H:
            a,b=next((a,b) for a,b in pairs if height(a,b)==h)
            print(h,a,b)
    if K>=10 and P>=12:
        assert [h for h in H if h<=1000000]==[5980,6820,125860,206980,363860,507860,881980]
    lo,hi=finite_density(H,terms)
    T=tails(K,B)
    print('union of finite portion, outward',*interval(lo,hi))
    print('upper tails CD, DD small parameter > A, DD large parameter > B')
    for t in T:print(t,interval(t,t,16)[1])
    L=F(7,40)-hi-sum(T);U=F(7,40)-lo
    print('adequate single powers, outward',*interval(L,U))
    print('width at most',interval(U-L,U-L,14)[1])
    assert lo<=hi and L<=U
    return H,L,U

if __name__=='__main__':
    args=[int(v) for v in argv[1:] if v!='--verbose']
    audit(*(args or [15,26]),verbose='--verbose' in argv)
