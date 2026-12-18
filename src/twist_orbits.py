#!/usr/bin/env python3
"""Orbit check independent of the centralizer decomposition.
Construct every ordered commuting pair, quotient by the full simultaneous
conjugation action, then apply the permutation itself. Count actual
solutions of the three-generator presentation as a cross-check.
"""
from collections import Counter
from math import gcd, lcm
from group_tables import cyclic, dicyclic, linked_dihedral, linked_tetrahedral, binary, sl25
from twist_rows import row

def from_pairs(G):
    n=len(G)
    inv=[r.index(0) for r in G]
    conj=[[G[G[t][x]][inv[t]] for x in range(n)] for t in range(n)]
    pairs=[(x,y) for x in range(n) for y in range(n) if G[x][y]==G[y][x]]
    labels={}
    reps=[]
    for x,y in pairs:
        if (x,y) in labels:continue
        orbit={(c[x],c[y]) for c in conj}
        for z in orbit:
            assert z not in labels
            labels[z]=len(reps)
        reps.append((x,y))
    assert len(labels)==len(pairs)
    T=[labels[x,G[x][y]] for (x,y) in reps]
    assert sorted(T)==list(range(len(T)))
    assert all(T[labels[x,y]]==labels[x,G[x][y]] for x,y in pairs)
    H=Counter()
    seen=set()
    for u in range(len(T)):
        if u in seen:continue
        t=u;j=0
        while t not in seen:
            seen.add(t);t=T[t];j+=1
        assert t==u
        H[j]+=1
    period=lcm(*H)
    assert n%period==0
    values=[sum(j*c for j,c in H.items() if k%j==0) for k in range(n+1)]
    assert values[0]==len(T)
    # Count all triples (x,y,t) by the value [t,y], with x central.
    # This part uses neither the quotient labels nor the theoretical row.
    by_x=[Counter() for _ in range(n)]
    for x,y in pairs:
        for c in conj:
            if c[x]==x:by_x[x][G[c[y]][inv[y]]]+=1
    powers=[0]*n
    for q,total in enumerate(values):
        assert sum(by_x[x][powers[x]] for x in range(n))==total*n
        powers=[G[x][z] for x,z in enumerate(powers)]
    return len(pairs),period,values

def check(tag,G):
    count,p,v=from_pairs(G)
    assert v==[row(tag,q) for q in range(len(G)+1)]
    print(tag,'order',len(G),'commuting pairs',count,'period',p,'traces 0..5',v[:6])
    return lambda q:v[q%p]

def main():
    assert __debug__
    t={}
    for p in (8,16,44,92):t['C',p]=check(('C',p),cyclic(p))
    for n in (3,5,6,31,65):t['D',1,n]=check(('D',1,n),dicyclic(n))
    t['D',2,5]=check(('D',2,5),linked_dihedral(5,2))
    check(('T',3),linked_tetrahedral(3))
    check(('T',1),binary(False))
    check(('O',1),binary(True))
    p=check(('I',1),sl25())
    assert (p(0),p(5),p(10),p(20))==(74,30,58,62)
    assert t['D',1,3](1)==6
    for q,m,n,r in [(11,2,5,16),(40,1,5,8),(5980,1,65,92),(6820,1,31,44)]:
        d=t['D',m,n];c=t['C',r]
        assert d(0)==c(0) and d(q)==c(q) and d(5)!=c(5)
        print('same M, tau_'+str(q), d(0),d(q),'distinct fifth traces',d(5),c(5))
    print('Full orbits, triple counts, all traces over a complete period PASS')

if __name__=='__main__':main()

