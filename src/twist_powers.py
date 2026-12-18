#!/usr/bin/env python3
"""Exact decision for the pair (M,tau_q) on all spherical rows, q>0.
Python 3.10+, standard library, keep assertions enabled.
A collision is returned as two actual row tuples ('D',m,n), ('C',p), etc.
No search bound on m,n. See Note 41, appendix.
"""
from itertools import combinations
from math import gcd, isqrt
from functools import lru_cache
from collections import Counter
from twist_rows import row
import sys

@lru_cache(None)
def divs(n):
    assert n>0
    lo=[d for d in range(1,isqrt(n)+1) if n%d==0]
    return tuple(lo+[n//d for d in lo[::-1] if n//d!=d])

def valid(z):
    h,m,*rest=z
    if m<1:return False
    if h=='D':
        n,=rest
        return n>=2 and gcd(m,n)==1
    return gcd(m,{'C':1,'T':2,'O':6,'I':30}[h])==1

def same(q,u,v):
    return (u!=v and valid(u) and valid(v) and row(u,0)==row(v,0)
            and row(u,q)==row(v,q))

def roots(a,b,c):
    """All strictly positive integral roots, empty for the zero polynomial.
    Identically equal quadratics encode no distinct rows, as in the proof.
    """
    if not a:
        if b and c%b==0 and -c//b>0:yield -c//b
        return
    d=b*b-4*a*c
    if d<0:return
    v=isqrt(d)
    if v*v!=d:return
    for t in {-b+v,-b-v}:
        if t%(2*a)==0 and t//(2*a)>0:yield t//(2*a)

def offsets(q,Q):
    # Permissive list. In the even case eps cannot be 1 for an even n,
    # and u can be even only if Q is even.
    return (3,6) if q%2 else ((3,7) if Q%2==0 else (3,))

def mixed(q,w,Q,counters):
    for A in divs(Q):
        for a in offsets(q,Q):
            for r in divs(2*(7*A*A+a*a)):
                counters['mixed']+=1
                if r%2 or r*r<22:continue
                N=r*r//2-7
                n=isqrt(N)
                if n*n!=N or gcd(n,Q)!=A:continue
                u=('D',w,n);v=('C',r*w)
                if same(q,u,v):yield u,v

def dihedral(q,w,Q,counters):
    choices=[]
    for A in divs(Q):
        for a in offsets(q,Q):
            h=7*A*A+a*a
            for r in divs(h):
                R=r*gcd(Q,r)
                if h%R:continue
                choices.append((A,a,r,R))
    for (A,a,r,R),(B,b,s,S) in combinations(choices,2):
        if gcd(r,s)!=1 or gcd(A,s)!=1 or gcd(B,r)!=1:continue
        counters['quadratics']+=1
        X=(B*s)**2;Y=(A*r)**2
        x=X*R*R-Y*S*S
        y=2*(Y*S*b-X*R*a)
        z=X*(a*a+7*A*A)-Y*(b*b+7*B*B)
        if x==y==z==0:
            # All three coefficients would force r=s, A=B and a=b.
            raise AssertionError('distinct choices gave the zero polynomial')
        for k in roots(x,y,z):
            counters['roots']+=1
            n,rem=divmod(R*k-a,A);m,rem2=divmod(S*k-b,B)
            if rem or rem2 or n<2 or m<2:continue
            u=('D',s*w,n);v=('D',r*w,m)
            if same(q,u,v):yield u,v

def search(q,counters):
    assert q>=1
    for w in divs(q):
        Q=q//gcd(q,2*w)
        yield from mixed(q,w,Q,counters)
        yield from dihedral(q,w,Q,counters)

def decide(q,counters):
    if q%5:
        m=q  # choosing m=q makes F=q and u=1
        pair=(('C',8*m),('D',m,5))
    elif q%40==0:
        pair=(('C',8),('D',1,5))
    else:
        pair=next(search(q,counters),None)
    if pair:assert same(q,*pair)
    return pair

def scan(bound):
    assert __debug__ and bound>=1
    good=[];counter=Counter()
    for q in range(1,bound+1):
        pair=decide(q,counter)
        if not pair:good.append(q)
        elif q%5==0 and q%40:print("additional obstruction",q,pair,flush=True)
    print("range 1..",bound,"good",len(good),dict(counter))
    print("exceptions to 5|q and 40 does not divide q:",
          [q for q in range(5,bound+1,5) if q%40 and q not in good])

if __name__=='__main__':scan(int(sys.argv[1]) if len(sys.argv)>1 else 100)

