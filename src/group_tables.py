#!/usr/bin/env python3
"""Reconstruct the (13)|(24) Gram spectra directly from multiplication.

Only the Python standard library is used. Class sums cut memory from p^4
to at most k^4 where k is the number of conjugacy classes. No character
table, numerical rank threshold, or eigenvalue routine is used. The
predicted nonzero eigenvalues are verified by a polynomial identity.
Run with Python 3.10+ without -O.
"""
from collections import Counter
from fractions import Fraction
from itertools import product, combinations
from math import isqrt
import sys

def table(items, unit, mul):
    items=list(items)
    assert len(set(items)) == len(items)
    items.remove(unit)
    items.insert(0, unit)
    key={a:j for j,a in enumerate(items)}
    G=[[key[mul(a,b)] for b in items] for a in items]
    n=len(G)
    # Identity, permutations and associativity by exhaustive multiplication.
    assert G[0] == [r[0] for r in G] == list(range(n))
    assert all(len(set(r)) == n for r in G)
    assert all(len(set(c)) == n for c in zip(*G))
    for a in range(n):
        for b in range(n):
            assert G[G[a][b]] == [G[a][x] for x in G[b]]
    return G

def sl25():
    def mult(x,y):
        a,b,c,d=x
        e,f,g,h=y
        return ((a*e+b*g)%5,(a*f+b*h)%5,(c*e+d*g)%5,(c*f+d*h)%5)
    return table(((a,b,c,d) for a,b,c,d in product(range(5),repeat=4)
                           if (a*d-b*c)%5==1),(1,0,0,1),mult)

def cyclic(n):
    return table(range(n),0,lambda x,y:(x+y)%n)

def dicyclic(n):
    # <a,b | a^(2n)=1, b^2=a^n, b a b^-1=a^-1>
    def mul(x,y):
        a,b=x
        c,d=y
        return ((a+(-1)**b*c+n*b*d)%(2*n),(b+d)%2)
    return table(product(range(2*n),range(2)),(0,0),mul)

def linked_dihedral(n,m):
    assert n%2 and m%2==0
    def mul(x,y):
        a,b=x
        c,d=y
        return ((a+(-1)**b*c)%n,(b+d)%(4*m))
    return table(product(range(n),range(4*m)),(0,0),mul)

def quat(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
             a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)

basis=[tuple((1 if j==i else 0)*s for j in range(4)) for i in range(4) for s in [1,-1]]

def binary(octahedral):
    # Elements sqrt(2)^e * x / 2, e=0 or 1, x integral.
    L=[(0,tuple(2*z for z in b)) for b in basis]
    L.extend((0,x) for x in product((-1,1),repeat=4))
    if octahedral:
        for i,j in combinations(range(4),2):
            for s,t in product((-1,1),repeat=2):
                L.append((1, tuple(s*(k==i)+t*(k==j) for k in range(4))))
    def mul(a,b):
        (e,x),(f,y)=a,b
        den=1 if e+f==2 else 2
        z=quat(x,y)
        assert all(u%den==0 for u in z)
        return ((e+f)%2,tuple(u//den for u in z))
    return table(L,(0,(2,0,0,0)),mul)

def linked_tetrahedral(m):
    assert m%3==0 and m%2
    def mul(a,b):
        (x,i),(y,j)=a,b
        for _ in range(i%3):
            y=(y[0],y[3],y[1],y[2])
        return (quat(x,y),(i+j)%(3*m))
    return table(product(basis,range(3*m)),((1,0,0,0),0),mul)

def class_algebra(G):
    n=len(G)
    inv=[r.index(0) for r in G]
    classes=[]
    ix=[-1]*n
    for z in range(n):
        if ix[z]>=0: continue
        orb=sorted({G[G[x][z]][inv[x]] for x in range(n)})
        for i in orb:
            assert ix[i]<0
            ix[i]=len(classes)
        classes.append(orb)
    assert sum(map(len,classes))==n
    # coeff[a][b][c] is the coefficient of *each* group element
    # of class c in the product of the class sums a,b.
    coeff={}
    for a,A in enumerate(classes):
        for b,B in enumerate(classes):
            counts=Counter(G[x][y] for x in A for y in B)
            assert all(counts[z]==counts[C[0]] for C in classes for z in C)
            coeff[a,b]=[(j,counts[C[0]]) for j,C in enumerate(classes) if counts[C[0]]]
    return inv,classes,ix,coeff

def gram(G, expected):
    # Relabel the row (a,c) as (a,c^-1) and the column (b,d) as (b,d^-1).
    # The row is the permutation graph b -> a b (c^-1)^-1.
    # Its scalar product against the identity row counts b with a b = b c^-1.
    # Hence K on G x G is sum_A (p/|A|) [A] x [A].
    p=len(G)
    inv,classes,ix,coeff=class_algebra(G)
    k=len(classes)
    assert k==sum(expected)
    for a in range(p):
        for c in range(p):
            assert sum(G[a][b]==G[b][c] for b in range(p)) == \
               (p//len(classes[ix[a]]) if ix[a]==ix[c] else 0)

    def K(v):
        out=Counter()
        for h,A in enumerate(classes):
            r=p//len(A)
            for (i,j),w in v.items():
                if not w: continue
                for a,s in coeff[h,i]:
                    for b,t in coeff[h,j]:
                        out[a,b]+=w*r*s*t
        return out

    def poly(roots):
        # Compute product (K-lambda·Id) as an element of the group ring.
        v={(0,0):1}
        for t in roots:
            u=K(v)
            for ij,x in v.items(): u[ij]-=x*t
            v={ij:x for ij,x in u.items() if x}
        return v

    eig=[0]+[(p//d)**2 for d,f in enumerate(expected,1) if f]
    assert not poly(eig), "K failed the proposed annihilating polynomial"
    # Central convolution: trace of the regular representation is p^2
    # times the identity coefficient. Lagrange projectors give multiplicities.
    mult={}
    for v in eig:
        roots=[x for x in eig if x!=v]
        denom=1
        for u in roots: denom*=v-u
        x=Fraction(p*p*poly(roots).get((0,0),0),denom)
        assert x.denominator==1 and x>=0
        mult[v]=int(x)
    assert sum(mult.values())==p*p
    assert sum(e*m for e,m in mult.items())==p**3
    degree_counts=Counter()
    for e,m in mult.items():
        if e:
            d=p//isqrt(e)
            assert e*d*d==p*p and m%d**4==0
            degree_counts[d]=m//d**4
    assert tuple(degree_counts[d] for d in range(1,len(expected)+1))==expected
    assert p*p-mult[0]==sum(f*d**4 for d,f in enumerate(expected,1))
    return p,k,p*p-mult[0],mult

def main():
    tests=[
        ("cyclic C12",cyclic(12),(12,)),
        ("D(4,1)",dicyclic(4),(4,3)),
        ("D(3,2) linked",linked_dihedral(3,2),(8,4)),
        ("T(1)",binary(False),(3,3,1)),
        ("T(3) linked",linked_tetrahedral(3),(9,9,3)),
        ("O(1)",binary(True),(2,3,2,1)),
        ("I(1) as SL(2,5)",sl25(),(1,2,2,2,1,1)),
    ]
    for name,G,deg in tests:
        p,k,r,mu=gram(G,deg)
        print(f"{name}  p={p}  classes={k}  rank={r}")
        print("  eigenvalue:multiplicity  "+'  '.join(f"{x}:{mu[x]}" for x in sorted(mu)))
    print("PASS: multiplication, class algebra, Gram polynomials and projector traces.")

if __name__=='__main__':
    if not __debug__:sys.exit("Run without -O.")
    main()
