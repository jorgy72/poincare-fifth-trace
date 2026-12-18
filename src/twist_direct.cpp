// A second search for the finite part of the single-power density.
// g++ -O3 -std=c++17 src/twist_direct.cpp -o direct
// ./direct > pairs.txt
// The output uses mathematical parameter order. C p n or D n s x r.
// Uses neither a Pell recurrence nor the determinant or spacing bounds.
#include <iostream>
#include <cmath>
#include <numeric>
#include <cstdint>
#include <cassert>
using namespace std;
using I=int64_t;
I isqrt(I z) {
    I y=I(sqrt(double(z)));
    while (y*y>z) --y;
    while ((y+1)*(y+1)<=z) ++y;
    return y;
}
int main(){
    constexpr I A=I(1)<<15,B=I(1)<<26;
    I cd=0,dd=0,tried=0;
    for (I n=2;n<=B;++n){
        if ((2*lcm(n,I(2)))%8==0) continue;
        I m=2*(n*n+7),p=isqrt(m);
        if (p*p==m && p%8!=0) {
            cout<<"C "<<p<<" "<<n<<"\n";
            ++cd;
        }
    }
    // n < x and s,r are odd, relatively prime. State equality is
    // (n^2+7)s^2 = (x^2+7)r^2, hence r^2 | n^2+7.
    for (I n=2;n<=A;++n) {
        if (n%4==0) continue;
        I c=n*n+7;
        for (I r=1;r*r<=c;r+=2) {
            if (c%(r*r)) continue;
            I J=c/(r*r);
            I limit=isqrt((B*B+7)/J);
            for (I s=r+2;s<=limit;s+=2) {
                ++tried;
                I z=J*s*s-7;
                // The squares mod 16 are 0,1,4,9.
                if (!((0x213>>(z&15))&1)) continue;
                I x=isqrt(z);
                if (x*x!=z || x%4==0) continue;
                if (gcd(r,s)>1 || gcd(n,s)>1 || gcd(x,r)>1) continue;
                assert(n<x && x<=B && J*r*r==c && J*s*s==x*x+7);
                cout<<"D "<<n<<" "<<s<<" "<<x<<" "<<r<<"\n";
                ++dd;
            }
        }
    }
    cerr<<"Direct D scale trials "<<tried<<", CD pairs "<<cd<<", DD pairs "<<dd<<"\n";
}

