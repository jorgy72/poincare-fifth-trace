#!/usr/bin/env python3
"""Finite certificate for all powers. No bound on q or group order.
All operations use integers. Python 3.10+ without -O. See Note 41.
A,a,r,c belong to n in the dihedral row whose scale is s.
B,b,s,d belong to n' in the row whose scale is r.
"""
from math import gcd, isqrt
from collections import Counter


def divisors(h):
    for j in range(1,isqrt(h)+1):
        if h%j==0:
            yield j
            if j*j!=h:yield h//j

def candidates(bound):
    for A in range(1,bound+1):
        for a in (3,6,7):
            f=7*A*A+a*a
            for r in divisors(f):
                if gcd(r,A)!=1 or r%7==0:continue
                for c in divisors(gcd(r,f//r)):
                    yield A,a,r,c

def proof(bound=98):
    opts=list(candidates(bound))
    stats=Counter()
    for k in opts:
        A,a,r,c=k
        for l in opts:
            B,b,s,d=l
            if d*A<=c*B:continue
            if A*s>98 and B*r>7:continue
            if gcd(r,s)!=1 or gcd(s,A)!=1 or gcd(r,B)!=1:continue
            stats['pairs']+=1
            R=r*c;S=s*d
            X=(B*s)**2;Y=(A*r)**2
            x=X*R**2-Y*S**2
            assert x<0
            y=2*(Y*S*b-X*R*a)
            z=X*(a*a+7*A*A)-Y*(b*b+7*B*B)
            delta=y*y-4*x*z
            if delta<0:continue
            root=isqrt(delta)
            if root*root!=delta:continue
            stats['square']+=1
            for p in {-y-root,-y+root}:
                t,rem=divmod(p,2*x)
                if rem or t<=0:continue
                stats['integers']+=1
                n,i=divmod(R*t-a,A);m,j=divmod(S*t-b,B)
                if i or j or min(n,m)<2:continue
                if n==m or a*(n//A)==7 or b*(m//B)==7:continue
                assert s*s*(n*n+7)==r*r*(m*m+7)
                assert s*d*(A*n+a)==r*c*(B*m+b)
                stats['pretest']+=1
                if n%A or m%B:continue
                stats['divisible']+=1
                print('surviving divisibility',k,l,'n,n2',n,m,'t',t)
                assert (a==6 and n%2==1) or (b==6 and m%2==1)
    print('bound',bound,'options',len(opts),dict(stats))
    assert stats['divisible']==1
    # The nine columns in the hand proof.
    for A in range(1,18,2):
        for f in [7*A*A+9,7*A*A+36,A*A+7]:
            assert all(f%(p*p) for p in range(11,isqrt(f)+1) if gcd(p,210)==1)
    for r,expect in [(2,[(11,5)]),(4,[(53,13)])]:
        F=7*(r*r-1);found=[]
        for i in divisors(F):
            n=(i+F//i)//2;j,u=divmod(F//i-i,2*r)
            if not u and j>=3 and n%2 and j%2:found.append((n,j))
        assert found==expect
    # Check the mixed case of (10) with L odd, L>1. The bounds
    # force B<7, L | 7B^2+b^2 and 1<=K<L.
    for B in range(1,7):
        for b in (3,7):
            for L in divisors(7*B*B+b*b):
                if L%2==0 or L<=1:continue
                for K in range(1,L):
                    if gcd(K,L)!=1:continue
                    D=B*B*L*L+4*K*(b*L-7*K)
                    if D<0 or isqrt(D)**2!=D:continue
                    for x in {B*L+isqrt(D),B*L-isqrt(D)}:
                        n,i=divmod(x,2*K)
                        assert i or n<2 or n%B or b*(n//B)==7
    print('small square table, factor pairs and mixed case PASS')
    print('PASS')
if __name__=='__main__':
    assert __debug__
    proof()
