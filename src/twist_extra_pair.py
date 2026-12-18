#!/usr/bin/env python3
"""Verify the noncyclic ambiguity from explicit multiplication.
D(217,1) is binary dihedral. D(7,29) is the direct product of
the binary dihedral group of order 28 with the group of order 29.
"""
from group_tables import dicyclic,table
from itertools import product
from math import lcm
from twist_tables import torus

def audit(n,m):
    A=dicyclic(n)
    if m>1:
        A=table(product(range(4*n),range(m)),(0,0),lambda x,y:(A[x[0]][y[0]],(x[1]+y[1])%m))
    H=torus(A)
    exp=lcm(*H)
    assert exp==len(A)
    def trace(q):return sum(k*c for k,c in H.items() if q%k==0)
    print('D',n,m,'order',len(A),'period',exp,'states',trace(0),'traces at 1, 5, 125860',*(trace(q) for q in (1,5,125860)),flush=True)
    assert trace(0)==trace(125860)==94192
    return trace(5)

if __name__=='__main__':
    assert __debug__
    assert audit(217,1)!=audit(7,29)
    print('Noncyclic collision PASS')
