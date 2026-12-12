// Local entropy and tangent inequalities for the sparse six-generator lemma.
// Compile with g++ -std=c++17 -O3. All bounds use signed integers.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>

using Int = std::int64_t;
using Wide = __int128_t;
constexpr Int S = 9000000000LL;     // scale
constexpr Int CAP = 1000*S;
constexpr Int LN_LO = 69314710LL*(S/100000000);
constexpr Int B_LO  = 144269500LL*(S/100000000);
constexpr Int B_HI  = 144269510LL*(S/100000000);
constexpr Int GAP = S/50000;
using Row = std::array<Int,6>;

void require(bool pass) {
    if (!pass) {
        std::cerr << "verification failure\n";
        std::exit(1);
    }
}
Int checked(Wide x) {
    require(-CAP <= x && x <= CAP);
    return static_cast<Int>(x);
}
Int floor_ratio(Wide x, Wide y) {
    require(y>0);
    return checked(x/y - (x%y < 0));
}
Int ceil_ratio(Wide x, Wide y) { return -floor_ratio(-x,y); }
Int down(Int x, Int y) { return floor_ratio(Wide(x)*y,S); }
Int up(Int x, Int y) { return ceil_ratio(Wide(x)*y,S); }

// Bounds on ln(u) via 2 atanh(z), z=(u-1)/(u+1).
// For 1 <= u <= 2 and exact scaled u, the unused positive tail
// after z^19 / 19 is bounded by 2 z^21 / (21 (1-z^2)) <= z^21.
Int ln_bound(Int u, bool upper) {
    require(S<=u && u<=2*S);
    auto div = upper ? ceil_ratio : floor_ratio;
    auto mul = upper ? up : down;
    Int z=div(Wide(u-S)*S,u+S);
    Int term=z, square=mul(z,z), result=0;
    for(int j=1;j<=19;j+=2) {
        result+=div(2*term,j);
        term=mul(term,square);
    }
    return result+(upper?term:0);
}

// log2(t) lower bound. Upward versions are needed only at 1<=t<=2
// or at an integer, where we scale without error.
Int log_bound(Int t,bool upper) {
    require(t>0 && t<=CAP);
    int k=0;
    while(t<S) {t*=2; --k;}
    while(t>2*S) {
        if(upper) require(t%2==0);
        t/=2;
        ++k;
    }
    return k*S+(upper ? up(B_HI,ln_bound(t,true))
                      : down(B_LO,ln_bound(t,false)));
}

// d log2((1+2^(C/d))/2) = max(C,0) - d
//                                + d log2(1+2^(-abs(C)/d)).
Int bonus(Int C,Int d) {
    require(d>0 && d<=S);
    Int n=std::abs(C)/d;
    Int v=1; // one unit of scale when n >= 34
    if(n<34) {
        Int x=floor_ratio(Wide(LN_LO)*(std::abs(C)%d),d);
        Int term=S, sum=S;
        for(Int j=1;j<=10;++j) {
            term=floor_ratio(Wide(x)*term,j*S);
            sum+=term;
        }
        v=ceil_ratio(Wide(S)*S,Wide(sum)<<n);
    }
    return checked(std::max(C,Int(0))-d+up(d,log_bound(S+v,true)));
}

Int patterns[7]={}, cases[7]={};
void verify(int k, const Row &n) {
    ++patterns[k];
    int full=0;
    Row q{},d{},alo{},ahi{},clo{},chi{},w{};
    Int base=S/2-GAP;
    if(k==6) {
        base-=S/2500; // K >= .9997
        base-=ceil_ratio(Wide(S)*3*1058,4*1000*90*90); // alpha error
    }
    for(int i=0;i<k;++i) {
        Int m=n[i];
        if(k==5) {
            q[i]=193*m*(S/6000);
            base-=ceil_ratio(Wide(S)*501*7*193*6000,
                     Wide(1000)*5*std::max(Int(1),4*m)
                          *(6000-193*m)*(6000-193*(m+1)));
            if(m==0) continue;
            d[i]=q[i]*7/5;
            Int fac=4*S/5+7*q[i]/2;
            clo[i]=down(d[i],fac);
            chi[i]=up(d[i],fac);
        } else {
            q[i]=m*(S/90);
            base-=ceil_ratio(Wide(S)*501*1058*90,
                     Wide(1000)*1000*4*m*(90-m)*(89-m));
            d[i]=q[i]+58*(S/1000);
            Int z=q[i]-S/6;
            Int fac=65*S/100+382*q[i]/100;
            clo[i]=down(d[i],fac+floor_ratio(5*Wide(z)*z,4*S));
            chi[i]=up(d[i],fac+ceil_ratio(5*Wide(z)*z,4*S));
        }
        full|=1<<i;
        alo[i]=floor_ratio(Wide(d[i])*q[i],S-q[i]);
        ahi[i]=ceil_ratio(Wide(d[i])*q[i],S-q[i]);
        w[i]=clo[i]-(k==6 ? 246*ahi[i]/100 : 0);
        require(0<w[i] && w[i]<=2*S && 0<alo[i] && ahi[i]<=S
                && 0<clo[i] && chi[i]<=2*S && 0<d[i] && d[i]<=S);
        base+=clo[i]/2;
    }
    Int budget[64]={};
    for(int x=1;x<64;++x)
        budget[x]=budget[x&(x-1)]+w[__builtin_ctz(x)];

    for(int H=full;;H=(H-1)&full) {
        int J=full^H;
        Int b0=base;
        for(int i=0;i<k;++i) if((J>>i)&1) b0-=d[i];
        Int alpha=0, dlow=0,dhigh=0;
        int l=__builtin_popcount(J);
        if(k==6 && l) {
            Int t=0;
            for(int i=0;i<k;++i) if((H>>i)&1) t+=q[i];
            alpha=S;
            for(int i=0;i<k;++i) if((J>>i)&1) {
                alpha=std::min({alpha,3*d[i]/4,
                         floor_ratio(Wide(d[i])*(S-q[i]-t),S-q[i])});
            }
            require(alpha>=0);
            Int count=((1<<l)-1)*S;
            dlow=down(alpha,log_bound(count,false));
            dhigh=up(alpha,log_bound(count,true));
        }
        Int C=S-dlow;
        for(int i=0;i<k;++i) if((J>>i)&1) C=bonus(C,d[i]-alpha);
        C+=dhigh-l*alpha;

        Int incoming[64]={};
        for(int Q=0;;Q=(Q+64-H)&H) {
            ++cases[k];
            Int M=checked(b0+incoming[Q]);
            require(M>0);
            if(Q==H) {
                require(M>=C);
                break;
            }
            for(int rest=H^Q;rest;rest&=rest-1) {
                int i=__builtin_ctz(rest);
                Int t=floor_ratio(Wide(M)*w[i]*S,
                             Wide(up(B_HI,ahi[i]))*budget[H^Q]);
                require(t>0 && t<=CAP); // in particular <= 2^14
                Int cost=log_bound(t,false)+B_LO;
                incoming[Q|(1<<i)]+=down(cost>=0 ? alo[i] : ahi[i],cost)-chi[i];
            }
        }
        if(!H) break;
    }
}

void build(int k, int i, int lo, int sum, Row n={}) {
    if(i==k) {
        if(sum==0) verify(k,n);
        return;
    }
    int hi=(k==6?37:13);
    for(int a=lo;a<=std::min(hi,sum/(k-i));++a) {
        n[i]=a;
        build(k,i+1,a,sum-a,n);
    }
}

int main() {
    Int lo=ln_bound(2*S,false),hi=ln_bound(2*S,true);
    require(lo>=LN_LO && Wide(B_LO)*hi<=Wide(S)*S
                      && Wide(B_HI)*lo>=Wide(S)*S);
    build(5,0,0,30);
    build(6,0,3,90);
    for(int k:{5,6})
        std::cout << k << ": " << patterns[k] << " patterns, "
                  << cases[k] << " cases\n";
}
