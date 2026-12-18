#!/usr/bin/env python3
"""Note 41. Exact formulas, divisor certificate and endpoint checks.

Run with ordinary Python 3.10+ (assertions on). Uses only the standard
library. A separate table-based implementation is in twist_tables.py.
"""
from fractions import Fraction as F
from math import gcd,lcm
from itertools import combinations_with_replacement
from collections import Counter

def row(name,q):
    typ,m,*rest=name
    if typ=='C':return m*gcd(q,m)
    f=gcd(q,2*m);z=q//f
    eps=int(m%f==0)
    if typ=='D':
        n,=rest
        r=n*gcd(n,z)+3+eps*3*(n%2==0)+4*(z%2==0)
    elif typ=='T':r=7+eps+2*(z%2==0)+12*(z%3==0)
    elif typ=='O':r=8+2*eps+6*(z%2==0)+6*(z%3==0)+8*(z%4==0)
    elif typ=='I':r=9+eps+2*(z%2==0)+6*(z%3==0)+20*(z%5==0)
    else:raise ValueError(name)
    return m*f*r

def normalized(name,q):return F(row(name,q),row(name,0))
P=('I',1)
rival=('D',1,5)
def divisors(d):return [i for i in range(1,d+1) if d%i==0]
def ratio_proof():
    types=[(3,7),(6,7),(3,175),(6,175)]
    for a,d in types:print((a,d),a*a+d,divisors(a*a+d))
    count=keep=0
    for i,j in combinations_with_replacement(range(4),2):
        (a,d),(b,e)=types[i],types[j]
        f=a*a+d
        g=b*b+e
        for r in divisors(f):
            for s in divisors(g):
                if i==j and r<=s:continue
                if gcd(r,s)!=1:continue
                count+=1
                num=f*s*s-g*r*r
                den=2*r*s*(a*s-b*r)
                if den==0:
                    assert num!=0
                    continue
                t,rem=divmod(num,den)
                if t<=0 or rem:continue
                x=r*t-a
                y=s*t-b
                keep+=1
                print('candidate',a,d,b,e,r,s,t,x,y)
                assert (x*x+d)*(y+b)**2==(y*y+e)*(x+a)**2
                assert x<2 or y<2 or (d>7 and x%25!=0) or (e>7 and y%25!=0)
    print(count,'coprime cases',keep,'positive integral scales, zero admissible off-diagonal collisions')
    assert keep==15
    extra={F(1):'C',F(21,32):'T',F(14,25):'O',F(37,50):'I'}
    for n in range(2,15):
        h=F(2*(n*n+7),(n+3+3*(n%2==0))**2)
        if h in extra:assert n==5 and extra[h]=='C'
        print('D',n,h,extra.get(h,''))
        if n>=13:assert h>1
    print('D5 and C equality at one',[(row(x,0),row(x,1),row(x,5)) for x in [('D',2,5),('C',16)]])
    a=('D',2,5);b=('C',16)
    assert [q for q in range(6) if row(a,q)!=row(b,q)]==[5]
    assert row(a,5)==56 and row(b,5)==16
    print('divisor and finite checks PASS')
def margins():
    gap=F(27,296);full=F(6,37)
    assert normalized(rival,10)-normalized(P,10)==gap
    assert normalized(rival,20)-normalized(P,20)==full
    print('q','target','D5','abs difference','one-setting upper example')
    caps={1:7,2:4,3:5,4:3,5:3,6:3,12:2,15:2,30:1,60:1}
    for q in divisors(60):
        tar=normalized(P,q);D=normalized(rival,q)
        assert abs(tar-D)<=full
        if q in caps:
            v=F(1,caps[q]);who='C'
        else:
            assert q==20 or q==10
            v=F(7,8);who='D5'
        assert (abs(tar-v)==gap) if q==10 else (abs(tar-v)<gap)
        print(q,tar,D,abs(tar-D),who,v)
    for j in range(1,20):
        q=2*5**j
        assert normalized(rival,q)==F(7,8) and normalized(P,q)==F(29,37)
        u=2**j*10
        assert normalized(('D',2**j,5),u)==F(7,8)
    assert normalized(('D',1,6),1)-normalized(P,1)==F(7,1591)
    print('one optimum',gap,'two and all optimum',full)
def stream(limit):
    for p in range(1,limit+1):yield ('C',p)
    for m in range(1,limit//8+1):
        for n in range(2,limit//(4*m)+1):
            if gcd(n,m)==1:yield ('D',m,n)
        if m%2 and 24*m<=limit:yield ('T',m)
        if gcd(m,6)==1 and 48*m<=limit:yield ('O',m)
        if gcd(m,30)==1 and 120*m<=limit:yield ('I',m)
def finite(limit=100000):
    seen=set(); by=Counter()
    gaps=[(F(1),None)]*3
    for name in stream(limit):
        code=(row(name,0),row(name,5))
        assert code not in seen,(name,code)
        seen.add(code);by[name[0]]+=1
        if name==P:continue
        ds=[abs(normalized(name,j)-normalized(P,j)) for j in [1,10,20]]
        for i,x in enumerate([ds[0],ds[1],max(ds[1:])]):
            if x<gaps[i][0]:gaps[i]=(x,name)
    assert [d[0] for d in gaps]==[F(7,1591),F(27,296),F(6,37)]
    print('order cap',limit,'row counts',dict(by),'total',len(seen))
    print('minima',gaps)
def late():
    for P0 in (11,13,17,19,23,29,31,37,43,101,151,199,307,401,601,1009):
        K=lcm(*range(1,P0))
        m=(P0+3)*K; p=2*(P0**2+7)*K
        assert gcd(m,P0)==1
        a=('D',m,P0);b=('C',p)
        assert all(normalized(a,q)==normalized(b,q) for q in range(1,P0))
        assert normalized(a,P0)>normalized(b,P0)
    print('arbitrarily late normalized separation examples through prime 1009 PASS')
if __name__=='__main__':
    ratio_proof()
    margins()
    finite()
    late()
    print('PASS')
