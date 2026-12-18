#!/usr/bin/env python3
"""Checks for the progression q=20 mod 40. Assertions on.
The finite run test uses the criterion of Appendix D.
The very large Chinese-remainder example instead checks explicit pairs.
"""
from math import gcd, lcm
from pathlib import Path
from twist_rule import ambiguity, exponent
from twist_rows import row

def greedy_pairs():
    arr=[]
    for line in (Path(__file__).resolve().parents[1]/'logs/twist_pairs.tsv').read_text().splitlines():
        t,*p=line.split()
        if t=='C':
            z,n=map(int,p)
            a,b=('C',z),('D',1,n)
        else:
            n,s,x,r=map(int,p)
            a,b=('D',s,n),('D',r,x)
        h=lcm(5,exponent(a),exponent(b))
        assert h%40==20
        arr.append((h//20,a,b))
    modulus=2
    residue=1
    taken=[]
    for t,a,b in sorted(arr):
        if gcd(modulus,t)!=1:continue
        # Require the jth odd multiplier to be divisible by t.
        j=len(taken)
        residue+=modulus*(((-2*j-residue)*pow(modulus,-1,t))%t)
        modulus*=t
        taken.append((t,a,b))
    print('Selected',len(taken),'pairwise coprime multipliers')
    print('First power of explicit failure run',20*residue)
    for j,(t,a,b) in enumerate(taken):
        q=20*(residue+2*j)
        assert q%40==20 and q%(20*t)==0
        assert a!=b and row(a,q)==row(b,q)==row(a,0)==row(b,0)
        assert row(a,5)!=row(b,5)
        print('step',j,'multiplier divisor',t,'competitors',a,b)
    assert len(taken)>=15

def matrix_order_test(P):
    n,y=1,1
    for j in range(1,P**2+1):
        n,y=(17*n+48*y)%P,(6*n+17*y)%P
        if n==1%P and y==1%P:return j
    raise ArithmeticError(P)

def check():
    assert __debug__
    answers=[bool(ambiguity([q])) for q in range(20,1000001,40)]
    runs=[];i=0
    while i<len(answers):
        j=i+1
        while j<len(answers) and answers[j]==answers[i]:j+=1
        runs.append((j-i,20+40*i,20+40*(j-1),answers[i]));i=j
    best=max(r[0] for r in runs if not r[3])
    first=next(r for r in runs if r[0]==best and not r[3])
    assert best==298 and first[1:3]==(89740,101620)
    assert all(ambiguity([q]) for q in [89700,101660,388700,388740])
    assert sum(answers)==166
    print('25,000 eligible slots, failures',sum(answers))
    print('longest success length, first start, end',*first[:3])
    print('first two consecutive failures',next(r[1] for r in runs if r[0]>=2 and r[3]))
    for p in range(7,500):
        if any(p%z==0 for z in range(2,p)):
            continue
        j=1
        while 20*p**j<=1000000:
            assert not answers[(20*p**j-20)//40]
            j+=1
    for P in range(1,501):
        j=matrix_order_test(P)
        assert j>0
    n=y=1
    for j in range(1,81):
        n,y=17*n+48*y,6*n+17*y
        assert n*n+7==8*y*y and n%2==y%2==1
        a,b=('D',1,n),('C',4*y)
        q=20*n*y
        assert row(a,q)==row(b,q)==row(a,0)==row(b,0)
    print('Prime powers, modular returns through modulus 500, 80 explicit Pell pairs PASS')
    greedy_pairs()
    print('PASS')
if __name__=='__main__':check()

