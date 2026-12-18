#!/usr/bin/env python3
"""Closed finite-list criterion, independent of the quadratic search.
Rows denote spherical group types. Compare M and all the positive
specified traces. Python 3.10+, assertions on.
"""
from itertools import combinations
from math import gcd,isqrt,lcm
from functools import lru_cache
import sys

from twist_rows import row

def divisors(n):
    vals=[1];p=2
    while p*p<=n:
        j=1;f=list(vals)
        while n%p==0:
            n//=p;j*=p
            f.extend(x*j for x in vals)
        vals=f
        p=3 if p==2 else p+2
    if n>1: vals=vals+[n*x for x in vals]
    return vals

def val(x):return (x&-x).bit_length()-1
def exponent(g):
    typ,m,*rest=g
    if typ=='C':return m
    if typ=='D':return 2*m*lcm(2,rest[0])
    return m*{'T':12,'O':24,'I':60}[typ]

@lru_cache(8192)
def ds(v):return sorted(divisors(v))

def full(g):
    if g%4:return
    # Every possible equal-M pair has a dihedral row. Enumerate
    # the dihedral ones of exponent dividing g, testing squares as we go.
    seen={}
    for m in ds(g//4):
        for n in ds(g//(2*m)):
            if n<2 or gcd(m,n)!=1:continue
            a=('D',m,n)
            M=2*m*m*(n*n+7)
            p=isqrt(M)
            if p*p==M and g%p==0:
                yield ('C',p),a
            if M in seen:
                for prev in seen[M]:yield prev,a
            seen.setdefault(M,[]).append(a)

def ambiguity(S):
    """One pair of distinct rows with the same answers, or None."""
    assert S and min(S)>=1
    low=max([0]+[val(q)-1 for q in S if q%5])
    highs=[val(q)-3 for q in S if q%5==0]
    if not highs or low<=min(highs):
        m=1<<low
        pair=(('C',8*m),('D',m,5))
    else:pair=next(full(gcd(*S)),None)
    if pair:
        a,b=pair
        assert a!=b and all(row(a,q)==row(b,q) for q in (0,*S))
    return pair

def pair_rule(a,b,q):
    """The pairwise form for equal M, independent of row trace formula."""
    if a[0]=='D' and b[0]=='C':a,b=b,a
    if a[0]=='C' and b[2]==5:
        assert a[1]==8*b[1]
        if q%5 and val(q)<=val(b[1])+1:return True
    w=gcd(a[1],b[1])
    x=(a[0],a[1]//w,*a[2:]);y=(b[0],b[1]//w,*b[2:])
    t=q//gcd(w,q)
    return t%exponent(x)==0 and t%exponent(y)==0

def main(limit):
    assert __debug__ and limit>=10000
    failed=[];initial=0;records=[];seen=[]
    for u in range(20,limit+1,40):
        bad=ambiguity([u])
        if bad:
            failed.append(u)
            if all(u%v for v in seen):
                seen.append(u);records.append((u,bad))
    for q in range(1,10001):
        result=ambiguity([q])
        if result is None:initial+=1
        assert (result is None)==(q%5==0 and q%8!=0 and q not in (5980,6820))
    print('all q through 10000 agree with independent quadratic method, sufficient',initial)
    print('cap',limit,'sufficient',limit//5-limit//40-len(failed),
          'extra failures among multiples of 20 outside multiples of 40',len(failed))
    for v,pair in records:print('minimal such failure under divisibility',v,pair,'exponents',list(map(exponent,pair)))
    for S in ([4],[40],[4,40],[8,40],[5980,6820],[125860],[5,5980],[11],[10],[20]):
        print('powers',S,'witness',ambiguity(S))
    # A genuinely mixed list of queries. Each power fails individually.
    for h in range(1,4):
        for s in combinations(range(1,60),h):
            w=ambiguity(s)
            if w:assert all(pair_rule(*w,q) for q in s)
    print('PASS')

if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 1000000)

