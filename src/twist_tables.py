#!/usr/bin/env python3
"""Build spherical group tables independently. Compare each twist trace
from the conjugacy orbits of commuting pairs to the closed formula.
Exact, standard Python 3 only.
"""
from group_tables import sl25,dicyclic,linked_dihedral,binary,linked_tetrahedral,cyclic
from collections import Counter
from math import lcm
from twist_rows import row

def torus(A):
    n=len(A)
    inv=[u.index(0) for u in A]
    def classes(S):
        ids={};reps=[]
        for x in S:
            if x in ids:continue
            for y in S:ids[A[A[y][x]][inv[y]]]=len(reps)
            reps.append(x)
        assert len(ids)==len(S)
        return ids,reps
    _,C=classes(range(n))
    cycles=Counter()
    for g in C:
        ids,e=classes([k for k in range(n) if A[k][g]==A[g][k]])
        p=[ids[A[g][h]] for h in e]
        assert sorted(p)==list(range(len(e)))
        seen=set()
        for i in range(len(e)):
            if i not in seen:
                j=i;length=0
                while j not in seen:
                    seen.add(j)
                    j=p[j];length+=1
                assert j==i
                cycles[length]+=1
    return cycles

def run(name,table):
    cycles=torus(table)
    per=lcm(*cycles)
    # Group order is a common period for the direct and symbolic formulas.
    n=len(table)
    assert n%per==0
    for q in range(n+1):
        trace=sum(a*c for a,c in cycles.items() if q%a==0)
        assert trace==row(name,q),(name,q,trace,row(name,q))
    print(*name,'order',n,'M, t1, t10, t11, t20',
          *(row(name,q) for q in [0,1,10,11,20]),'cycles',dict(sorted(cycles.items())))
if __name__=='__main__':
    for m in [1,2,5,11,128]:run(('C',m),cyclic(m))
    for n in [2,3,4,5,6,7,8,11,15,22,33]:run(('D',1,n),dicyclic(n))
    for n,m in [(3,2),(5,2),(5,4),(7,6),(11,8)]:run(('D',m,n),linked_dihedral(n,m))
    run(('T',1),binary(False))
    for m in [3,9]:run(('T',m),linked_tetrahedral(m))
    run(('O',1),binary(True))
    run(('I',1),sl25())
    print('PASS')
