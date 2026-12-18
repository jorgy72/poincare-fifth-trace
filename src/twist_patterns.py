#!/usr/bin/env python3
"""The window giving a full language test through length 383.
For a custom word run python3 -B src/twist_patterns.py 101001.
The general finite decision is deliberately literal and can be extremely slow
for long words. The command-line interface uses the short test up to 383.
No floats and no network. Python 3.10+, assertions enabled.
"""
from pathlib import Path
from math import gcd, lcm
from itertools import product
import sys
from twist_rule import ambiguity

def direct_heights():
    """Use the other search from twist_direct.cpp, independent of the divisor test."""
    H=[]
    for line in (Path(__file__).resolve().parents[1]/'logs/twist_pairs.tsv').read_text().splitlines():
        t,*p=line.split()
        if t=='C':
            z,n=map(int,p)
            assert 2*(n*n+7)==z*z
            h=lcm(5,4*n,z)
        else:
            n,s,x,r=map(int,p)
            assert (n*n+7)*s*s==(x*x+7)*r*r
            h=lcm(5,2*n*s,4*s,2*x*r,4*r)
        assert h%40==20
        H.append(h)
    assert len(H)==160
    return H

def attainable_short(word):
    assert word and len(word)<=383 and set(word)<=set("01")
    return len({j%299 for j,c in enumerate(word) if c=="1"})<299

def modulus(k):
    assert k>0
    U=1
    for p in range(3,k+1,2):
        if any(p%i==0 for i in range(2,p) if i*i<=p):continue
        d=p
        while d<k:d*=p
        U*=d
    return U

def attainable_general(word):
    """Equation (16). Finite for all word lengths. Avoid large brute-force tests."""
    assert word and set(word)<=set("01")
    U=modulus(len(word))
    F=[j for j,c in enumerate(word) if c=="1"]
    memo={}
    def power(d):
        if d not in memo:memo[d]=ambiguity([20*d]) is None
        return memo[d]
    return any(all(power(gcd(a+2*j,U)) for j in F) for a in range(U))

def check():
    assert __debug__
    H=direct_heights()
    A=2**15;B=2**26
    center=20*299*341
    cap=center+340*40
    assert cap<2100000<min(B*B,32*A**3//49,B*B//(2*A))
    print('Relevant bases',sorted(h for h in H if h<=cap))
    missing=[]
    for j in range(-340,341):
        q=center+40*j
        test=ambiguity([q])
        direct=any(q%h==0 for h in H)
        assert (test is not None)==direct
        if direct:missing.append(j)
    assert missing==[-299,0,299]
    print('Direct and divisor methods agree for 681 positions. Center',center,'failing offsets',missing)
    for i in range(42,341):
        assert 0<=i<=340 and 0<=382-i<=340
        for j in range(383):
            assert ((j-i) in missing)==(j%299==i%299)
    print('All 299 choices of a zero class give a length-383 template')
    bad=''.join('0' if j in [42,341] else '1' for j in range(384))
    assert len({j%299 for j,c in enumerate(bad) if c=='1'})==298
    assert len({j%341 for j,c in enumerate(bad) if c=='1'})==341
    print('Failure of the 299-only rule at length 384 verified')
    assert not attainable_short('1'*299)
    assert attainable_short('1'*298)
    for k in range(1,11):
        for z in product('01',repeat=k):
            w=''.join(z)
            assert attainable_short(w)==attainable_general(w)
    print('Literal modulus test agrees on all words of lengths 1..10')
    # Independent count by class choices versus small analogues.
    for p in range(2,7):
        for k in range(p,2*p):
            total=sum(len({j%p for j,c in enumerate(z) if c})<p
                      for z in product((0,1),repeat=k))
            assert total==2**k-3**(k-p)
    print('Class count formula verified on small analogues')
    print('PASS')

if __name__=='__main__':
    if len(sys.argv)==1:check()
    else:
        word=sys.argv[1]
        if not 1<=len(word)<=383 or set(word)-set('01'):
            sys.exit('Supply 1 to 383 binary digits. For general lengths see the paper.')
        print('occurs with positive density' if attainable_short(word) else 'cannot occur')

