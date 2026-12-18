#!/usr/bin/env python3
"""Note 41. Two exact normalized traces, with the second queried adaptively."""
from twist_rows import F,row,normalized,stream

def v2part(x):
    assert x>0
    return x&-x

def setting(y):
    k=1
    while k*y<17:k*=2
    return k

def decode(y,w):
    ratio=w/y
    opts=[]
    def keep(code,m):
        if m.denominator!=1 or m<=0:return
        m=int(m)
        if code=='C':
            opts.append(('C',m));return
        if code=='T' and m%2==1:opts.append(('T',m))
        if code=='O' and gcd(6,m)==1:opts.append(('O',m))
        if code=='I' and gcd(30,m)==1:opts.append(('I',m))
    from math import gcd
    d=1
    while 2*d<=ratio:d*=2
    if ratio==d:keep('C',1/y)
    if ratio==F(9,4):keep('T',F(4,21)/y)
    if ratio==F(22,5):keep('O',F(5,28)/y)
    if ratio==F(11,5):keep('I',F(5,37)/y)
    if d<ratio<2*d and d>=2:
        for odd,n in [(True,4*d/(ratio-d)-3),(False,(6*ratio-14)/(2*d-ratio))]:
            if n.denominator>1 or n<2 or n%2!=int(odd):continue
            n=int(n)
            m=F(n+(3 if odd else 6),2*(n*n+7))/y
            if m.denominator>1 or m<1 or gcd(n,m.numerator)!=1:continue
            m=int(m)
            if v2part(2*m if odd else n)==d:opts.append(('D',m,n))
    assert len(opts)==1,(y,ratio,opts)
    return opts[0]
def main():
    for v in range(2,30,2):
        d=v2part(v)
        u=1+F(48*d-56,d*(v-6)+14)
        assert u.denominator>1 or u<3 or u%2==0
        print('even',v,'d',d,'would require odd',u)
    count=0
    for code in stream(50000):
        a=normalized(code,1)
        q=setting(a)
        b=normalized(code,q)
        assert code==decode(a,b)
        assert b==normalized(code,q*2)
        count+=1
    print(count,'rows decoded through order 50000. PASS')
if __name__=='__main__':main()
