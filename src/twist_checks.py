#!/usr/bin/env python3
"""Tests for the appendices to Note 41. Python 3.10+, no packages.
Checks first-trace fibers, the query rule, late separation, an infinite
family sampled at large indices, and the general search without shortcuts.
Keep assertions enabled.
"""
from collections import Counter
from math import gcd,lcm
from itertools import combinations
from twist_rows import row,stream
from twist_powers import divs,search,same,decide

def b(x):return (x&-x).bit_length()-1

def unresolved(S):
    lo=max([0]+[b(q)-1 for q in S if q%5])
    hi=min([b(q)-3 for q in S if q%5==0],default=10**9)
    return lo if lo<=hi else None

def by_order():
    # Independent of the power decision procedure. Group legal rows by M,
    # then compare all actual coincidences with M fixed. We can scan these
    # candidate pairs directly without solving any quadratics.
    by={}
    for g in stream(20000):by.setdefault(row(g,0),[]).append(g)
    candidates=[p for gs in by.values() for p in combinations(gs,2)]
    failed={}
    for q in range(5,10001,5):
        if q%8==0:continue
        for a,b0 in candidates:
            if row(a,q)==row(b0,q):
                failed[q]=a,b0
                break
    assert set(failed)=={5980,6820},failed
    print('Direct search through group order 20000,',len(candidates),'equal-M pairs, 1750 powers',failed)

def main():
    assert __debug__
    by_order()
    seen={};orders=set();extra=set()
    for g in stream(100000):
        t,m,*rest=g
        order={'C':m,'T':24*m,'O':48*m,'I':120*m,'D':4*m*(rest or [0])[0]}[t]
        M=row(g,0); first=row(g,1)
        assert order<=5*row(g,5)
        assert (M,order) not in orders
        orders.add((M,order))
        if (M,first) in seen:
            assert t=='D' and rest==[5] and m%5 and seen[M,first]==('C',8*m)
            extra.add(m)
        else:seen[M,first]=g
    assert extra=={m for m in range(1,5001) if m%5}
    print(len(orders),'rows through order 100000,',len(extra),'nontrivial first-trace fibers, distinct (M,order)')
    for m in range(1,257):
        if m%5==0:continue
        k=b(m)
        for q in range(1,2049):
            eq=row(('D',m,5),q)==row(('C',8*m),q)
            assert eq==(b(q)<=k+1 if q%5 else b(q)>=k+3)
    for h in range(4):
        for xs in combinations(range(2,46),h):
            S=(1,*xs)
            direct=next((k for k in range(8) if all(same(q,('C',8<<k),('D',1<<k,5)) for q in S)),None)
            assert unresolved(S)==direct
    print('Equality table and every list including 1 of length at most 4 through power 45 PASS')
    for p in [11,13,17,19,23,31,89,211,1009]:
        m=lcm(*range(1,p)); k=(p+3)*m
        d=('D',m,p);c=('C',k)
        assert all(row(d,q)==row(c,q)==q*k for q in range(1,p))
        assert row(d,p)==m*(p*p+3) and row(c,p)==k and row(d,p)!=k
    print('Late raw separation examples through prime 1009 PASS')
    n,x=65,46
    for j in range(128):
        assert n*n-2*x*x==-7 and n%2==1 and x%4==2
        q=lcm(4*n,2*x,5)
        assert q%5==0 and q%8 and row(('D',1,n),q)==row(('C',2*x),q)==4*x*x
        if j<3:print('Pell example n, p, q, M',n,2*x,q,4*x*x)
        n,x=17*n+24*x,12*n+17*x
    print('First 128 Pell witnesses PASS')
    c=Counter()
    for q in range(1,161):
        witness=next(search(q,c),None)
        assert (witness is None)==(decide(q,c) is None)
        if witness:assert same(q,*witness)
    print('General decision agrees with the shortcut witnesses through power 160 PASS')
    N=0
    for q in range(1,1001):
        # The condition on odd primes can also be tested directly mod l.
        ok=all(p==7 or all((x*x+7)%p for x in range(p))
               for p in divs(q) if p%2 and len(divs(p))==2)
        if ok:
            assert (decide(q,c) is None)==(q%5==0 and q%8!=0)
            N+=1
    print('Prime-restricted theorem cross-check',N,'powers through 1000 PASS')
if __name__=='__main__': main()

