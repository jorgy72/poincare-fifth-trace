#!/usr/bin/env python3
"""Enumerate all relevant powers for every equal-M pair at bounded order.
This reverses the quantifiers of the fixed-power decision procedure.
"""
from twist_rows import row,stream
from itertools import combinations
from math import gcd,lcm
from collections import Counter
import sys

from twist_rule import divisors,pair_rule

def order(z):
    if z[0]=='C':return z[1]
    assert z[0]=='D'
    return 4*z[1]*z[2]

def check(limit):
    by={}
    for g in stream(limit):
        M=row(g,0)
        by.setdefault(M,[]).append(g)
    count=Counter();primitive={}
    for M,V in by.items():
        for u,v in combinations(V,2):
            if v[0]=='C':u,v=v,u
            P=lcm(5,order(u),order(v))
            count['pairs']+=1
            count[u[0]+v[0]]+=1
            for d in divisors(P):
                count['settings']+=1
                same=row(u,d)==row(v,d)
                assert same==pair_rule(u,v,d),(u,v,d)
                if not same:continue
                count['collisions']+=1
                if d%5 or d%8==0:continue
                count['divisible by 5 but not 8']+=1
                w=gcd(u[1],v[1])
                z=d//gcd(d,w)
                a=(u[0],u[1]//w,*u[2:])
                b=(v[0],v[1]//w,*v[2:])
                assert row(a,z)==row(b,z)
                assert row(a,z)==row(a,0),(u,v,d)
                k=(a,b) if a[0]=='C' or a[1]<b[1] else (b,a)
                if k not in primitive or d<primitive[k][0]:
                    primitive[k]=(d,u,v,z)
    print('order cap',limit,dict(count))
    print('primitive collisions',len(primitive))
    for d,u,v,z in sorted(primitive.values()):
        print('least tested q',d,u,v,'M',row(u,0),'raw',row(u,d),'reduced power',z)
if __name__=='__main__':
    assert __debug__
    check(int(sys.argv[1]) if len(sys.argv)>1 else 1000000)

