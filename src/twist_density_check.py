#!/usr/bin/env python3
"""Check the independent finite enumeration and count its union differently.
python3 -B src/twist_density_check.py pairs.txt
If no file is provided, read the saved direct output in logs/twist_pairs.tsv.
"""
from sys import argv
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
from math import gcd,lcm
from itertools import combinations
import twist_density as td

def verify(path):
    assert __debug__
    heights=set()
    direct=set()
    for line in path.read_text().splitlines():
        t,*args=line.split()
        if t=='C':
            p,n=map(int,args)
            assert p*p==2*(n*n+7)
            h=lcm(5,p,4*n)
            pair=(('C',p),('D',1,n))
        else:
            assert t=='D'
            n,s,x,r=map(int,args)
            assert gcd(r,s)==gcd(n,s)==gcd(x,r)==1
            assert (n*n+7)*s*s==(x*x+7)*r*r
            h=lcm(5,4*s,4*r,2*n*s,2*x*r)
            pair=(('D',s,n),('D',r,x))
        assert h%40==20 and pair not in direct
        heights.add(h);direct.add(pair)
    H=sorted(h for h in heights if not any(h>d and h%d==0 for d in heights))
    assert len(direct)==160 and len(H)==112
    print('Direct pairs',len(direct),'distinct bases',len(heights),'minimal in rectangle',len(H))
    # Among multiples of 20 with odd multiplier, exclude the first 12
    # bases exactly. Count each remaining base outside these first 12.
    # The pair intersection bound pays for all overcounting.
    D=lcm(*H)
    coeff=Counter({20:1})
    for x in H[:12]:
        for y,v in list(coeff.items()):
            coeff[lcm(x,y)]-=v
    def avoid(b):
        return sum(v*(D//lcm(y,b)) for y,v in coeff.items())
    a=avoid(20)
    extra=sum(avoid(b) for b in H[12:])
    correction=sum(D//lcm(y,z) for y,z in combinations(H[12:],2))
    good=F(3,20)+F(a-extra,2*D)
    err=F(correction,2*D)
    bad0=F(7,40)-good-err
    bad1=F(7,40)-good
    print('Finite bad density, head of 12 and pair bound',*td.interval(bad0,bad1,15))
    print('Finite overcount <=',td.interval(err,err,16)[1])
    # Independent expression for the infinite tail with A=2^15,B=2^26,C=512.
    A=32768;B=67108864;C=512
    T=F(2,3*B*B)+F(34,3*A**3)+F(C*(C+8),6*B*B)+F(7,4*C*B)
    assert T==sum(td.tails(15,B))
    lower=good-T;upper=good+err
    print('Full sufficient density, outward',*td.interval(lower,upper,14))
    assert F('0.1748338680')<lower<upper<F('0.1748338682')
    # Only after the direct count, compare the determinant method and
    # its different inclusion-exclusion partition.
    stats=Counter()
    p=list(td.cyclic(B))+list(td.dihedral(A,B,stats))
    assert len(p)==len(direct) and set(p)==direct
    assert H==td.minimal(td.height(u,v) for u,v in p)
    a,b=td.finite_density(H)
    assert max(a,bad0)<=min(b,bad1)
    print('PASS identical 160 pairs and 112 minimal bases, intervals intersect')
    print('Direct and determinant counts agree. Density depends on the written proof.')

if __name__=='__main__':
    verify(Path(argv[1]) if len(argv)>1 else Path(__file__).resolve().parents[1]/'logs/twist_pairs.tsv')

