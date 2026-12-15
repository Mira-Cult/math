// Exact interval checks for the entropy bound at inclusion probability 1/10.
// No floating point or external dependencies.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <iterator>
#include <vector>

namespace {
using Integer = std::int64_t;
using Wide = __int128;
using std::size_t;
using std::min;
using std::max;
using std::array;

constexpr Integer denominator = 100000000;
constexpr Integer scale = Integer(1) << 45;

void require(bool ok, const char* message) {
    if (!ok) {
        std::cerr << "verification failed at " << message << '\n';
        std::exit(1);
    }
}

// Every fixed-point endpoint is an integer in units of 2^(-45).
Integer narrow(Wide a) {
    constexpr Wide bound = Wide(1) << 60;
    require(-bound < a && a < bound, "fixed point range");
    return static_cast<Integer>(a);
}

Integer down(Wide a, Wide b) {
    require(b > 0, "positive divisor");
    return narrow(a / b - (a % b < 0));
}

Integer up(Wide a, Wide b) {
    return -down(-a, b);
}

struct Interval {
    Integer lo, hi;
};

Interval point(Integer value) {
    return {value, value};
}

Interval fraction(Integer a, Integer b = denominator) {
    return {down(Wide(a) * scale, b), up(Wide(a) * scale, b)};
}

constexpr Interval zero{0, 0}, one{scale, scale};
Interval operator+(Interval a, Interval b) {
    return {narrow(Wide(a.lo) + b.lo), narrow(Wide(a.hi) + b.hi)};
}
Interval operator-(Interval a, Interval b) {
    return {narrow(Wide(a.lo) - b.hi), narrow(Wide(a.hi) - b.lo)};
}
Interval operator*(Interval a, Interval b) {
    Wide p = Wide(a.lo) * b.lo, q = Wide(a.lo) * b.hi;
    Wide r = Wide(a.hi) * b.lo, s = Wide(a.hi) * b.hi;
    return {down(min({p, q, r, s}), scale), up(max({p, q, r, s}), scale)};
}
Interval operator*(Integer a, Interval b) {
    return point(narrow(Wide(a) * scale)) * b;
}
Interval operator/(Interval a, Integer b) {
    return {down(a.lo, b), up(a.hi, b)};
}

// Logarithm on [1,2]. Set t=(x-1)/(x+1) <= 1/3. The omitted terms
// after t^31 are at most 2 (1/3)^33 / (33 (1-1/9)) < 2^(-45).
Interval log_center(Integer x) {
    require(scale <= x && x <= 2 * scale, "log range reduction");
    Interval t = fraction(x - scale, x + scale);
    Interval t2 = t * t, p = t, result = zero;
    for (int j = 1; j <= 31; j += 2) {
        result = result + p / j;
        p = p * t2;
    }
    return 2 * result + Interval{0, 1};
}

Interval log_exact(Integer x) {
    require(0 < x && x <= 4 * scale, "positive log argument");
    static const Interval log_two = log_center(2 * scale);
    if (x > 2 * scale) {
        return Interval{log_center(x / 2).lo, log_center((x + 1) / 2).hi} + log_two;
    }
    int power = 0;
    while (x < scale) {
        x *= 2;
        ++power;
    }
    return log_center(x) - power * log_two;
}

Interval logarithm(Interval x) {
    return {log_exact(x.lo).lo, log_exact(x.hi).hi};
}
Interval operator/(Interval a, Interval b) {
    require(b.lo>0, "interval division by positive number");
    return {down(Wide(a.lo)*scale, a.lo>=0 ? b.hi : b.lo),
            up(Wide(a.hi)*scale, a.hi>=0 ? b.lo : b.hi)};
}
Interval hull(Interval a,Interval b) { return {min(a.lo,b.lo),max(a.hi,b.hi)}; }
Interval minimum(Interval a,Interval b) { return {min(a.lo,b.lo),min(a.hi,b.hi)}; }
Interval maximum(Interval a,Interval b) { return {max(a.lo,b.lo),max(a.hi,b.hi)}; }
Interval square(Interval a) {
    if (a.lo>=0 || a.hi<=0) return a*a;
    return {0,max((a*a).hi, Integer(0))};
}

const Interval two=2*one, half=one/2, C=logarithm(two);
const Interval threshold=fraction(9,10), W=half;

// exp(-t). After halving, the exponential series through degree 17
// has absolute remainder at most 1/18! < 2^-45.
Interval decay(Interval t) {
    require(t.lo>=0 && t.hi<=2*scale, "exponent range");
    Interval x=t/2, result=one;
    for (int j=17; j>=1; --j) result=one-(x*result)/j;
    return square(result+Interval{-1,1});
}

Interval entropy(Interval x) {
    if (x.lo==x.hi && (x.lo==0 || x.lo==scale)) return zero;
    return zero-x*logarithm(x)-(one-x)*logarithm(one-x);
}
Interval information(Interval x) { return zero-logarithm(one-x); }
Interval canonical(Interval x) { // h(x)/x = A(-log(x))
    if (x.lo==scale && x.hi==scale) return zero;
    return (zero-logarithm(x)) + (one-x)*(information(x)/x);
}
Interval A(Interval t) { return canonical(decay(t)); }
Interval Ap(Interval t) {
    Interval x=decay(t);
    return information(x)/x;
}
// A''(t) = A'(t) - 1/(1-exp(-t)).
Interval App(Interval t) {
    Interval x=decay(t);
    return (information(x)/x) - one/(one-x);
}
Interval elasticity(Interval x) {
    return x*(logarithm(x)+information(x))/entropy(x);
}
struct Dual {
    Integer b, g;
};
constexpr Dual duals[8][16] = {
    {
        {42910, 163780},
        {62260, 202566},
        {89853, 242612},
        {131698, 296180},
        {187544, 359329},
        {259741, 423329},
        {357276, 492669},
        {490349, 568983},
        {715699, 729517},
        {993189, 882510},
        {1271039, 965825},
        {1527180, 1004893},
        {1823814, 1076637},
        {2058087, 1069679},
        {2203849, 1065154},
        {2272127, 1064269},
    },
    {
        {44839, 167791},
        {65035, 207588},
        {93853, 248640},
        {137530, 303647},
        {195767, 367679},
        {271058, 432896},
        {372763, 503894},
        {511552, 581592},
        {694046, 667679},
        {944125, 790872},
        {1222204, 878039},
        {1531218, 967377},
        {1862953, 1037727},
        {2099270, 1028242},
        {2247639, 1023750},
        {2317341, 1022729},
    },
    {
        {46340, 170938},
        {67194, 211531},
        {96969, 253386},
        {142075, 309023},
        {202177, 374191},
        {279887, 440440},
        {384858, 512590},
        {528148, 591400},
        {716699, 678786},
        {949392, 771667},
        {1239391, 867169},
        {1591918, 990204},
        {1892950, 1003343},
        {2132977, 993734},
        {2281305, 989723},
        {2352112, 988629},
    },
    {
        {47543, 173479},
        {68924, 214631},
        {99468, 257051},
        {145723, 313383},
        {207323, 379486},
        {286980, 446593},
        {394589, 519561},
        {541528, 599294},
        {735020, 687787},
        {974271, 782220},
        {1273917, 880418},
        {1628784, 986546},
        {1918223, 974655},
        {2160756, 964019},
        {2308198, 960193},
        {2379911, 959061},
    },
    {
        {48530, 175578},
        {70343, 217041},
        {101520, 259961},
        {148721, 317002},
        {211552, 383887},
        {292814, 451722},
        {402602, 525295},
        {552569, 605817},
        {750184, 695270},
        {994956, 791071},
        {1302922, 891737},
        {1647253, 962705},
        {1939160, 949292},
        {2181588, 938871},
        {2329915, 935362},
        {2402482, 933601},
    },
    {
        {49354, 177343},
        {71528, 219069},
        {103236, 262415},
        {151230, 320061},
        {215094, 387613},
        {297704, 456074},
        {409327, 530111},
        {561853, 611316},
        {762969, 701616},
        {1012472, 798642},
        {1327737, 901592},
        {1662887, 941454},
        {1957194, 927209},
        {2198409, 917003},
        {2348050, 912824},
        {2421095, 911666},
    },
    {
        {50054, 178739},
        {72535, 220802},
        {104694, 264517},
        {153363, 322686},
        {218107, 390814},
        {301868, 459803},
        {415059, 534226},
        {569781, 616032},
        {773917, 707087},
        {1027531, 805219},
        {1349291, 910302},
        {1676750, 923218},
        {1973243, 908359},
        {2212615, 897595},
        {2363271, 893387},
        {2436901, 891555},
    },
    {
        {50656, 179935},
        {73401, 222301},
        {105950, 266340},
        {155202, 324966},
        {220703, 393482},
        {305458, 462756},
        {420009, 537790},
        {576640, 620131},
        {783411, 711865},
        {1040642, 811008},
        {1368247, 918095},
        {1688469, 905967},
        {1986566, 890081},
        {2224702, 880293},
        {2376203, 876067},
        {2450257, 874221},
    },
};
constexpr Integer cuts[] = {5,8,12,19,30,45,67,100,150,220,310,430,560,690,800,880,920};

// Binary divergence normalized by its value at zero.
Interval F(Interval p, Interval x) {
    return one-(entropy(p*x)+p*x*(information(p)+logarithm(p)))/information(p);
}
Interval Fp(Interval p, Interval x) {
    return (p/information(p))*(logarithm(x)-information(p)+information(p*x));
}
Interval G(Interval x) {
    return (F(threshold,x)-F(W,x))/(x*square(one-x));
}
Interval Gp(Interval x) {
    return (Fp(threshold,x)-Fp(W,x))/(x*square(one-x))
         - G(x)*(one-3*x)/(x*(one-x));
}

void divergence_checks() {
    Interval x=fraction(415,1000);
    require(G(x).lo>fraction(656,1000).hi && Gp(x).lo>fraction(-2,1000).hi
            && Gp(x).hi<0 && Gp(fraction(42,100)).lo>0, "G tangent");
    Interval r=fraction(65,100), L=information(threshold);
    Interval p=threshold*decay(r*L/threshold);
    require(p.lo>(one-threshold).hi &&
            (r+logarithm(one-threshold+p)/L).hi<(square(r)/5).lo, "Gibbs bound");
    require((threshold/(L*(one-threshold))).lo>fraction(39,10).hi &&
            (W/(C*(one/square(threshold))*(one-W/square(threshold)))).hi
              <fraction(154,100).lo, "quadratic comparison");
    Interval x0=fraction(1,20);
    Interval s=(zero-logarithm(W*x0*x0))/(one-square(x0));
    require((square(s)*x0).hi<square(fraction(151,100)).lo, "small x");
    for (Integer i=5; i<100; ++i) {
        Interval a=fraction(i,100), b=fraction(i+1,100);
        Interval g=i<42 ? fraction(65,100) : G(a);
        Interval K=(logarithm(two-square(a))-2*logarithm(a))/(one-square(a));
        Interval t=W*K*(one+b/2)/C;
        require((t*b*(one-a)).hi<r.lo && (square(t)*b).hi<(5*g).lo,
                "divergence subdivision");
    }
}

struct Slice {
    Interval s, B, gamma, constant, d;
    bool endpoint;
};
void positive_check(const Slice& a,Integer left,Integer right) {
    Interval x=point(right);
    if (!left) {
        if (x.hi<=scale/2 && (a.B*x+a.gamma*entropy(x)).hi<(threshold*a.constant).lo) return;
    } else {
        Interval y=point(left);
        if (a.endpoint && (zero-logarithm(x)).lo>=(a.d/2).hi
                       && (zero-logarithm(y)).hi<=(2*a.d).lo) return;
        Interval P=canonical(a.s*x*x), Q=a.B+a.gamma*canonical(y);
        Interval cap=x/threshold;
        Interval w=minimum(cap,Q/(2*P));
        if ((w*(w*P-Q)+a.constant).lo>0) {
            return;
        }
    }
    Integer middle=(left+right)/2;
    if (left==middle) {
        std::cerr<<"unresolved positive slice at scaled x="<<left<<"\n";
        require(false,"positive interval");
    }
    positive_check(a,left,middle);
    positive_check(a,middle,right);
}

void positive_checks() {
    require(std::size(cuts)==17 && cuts[0]==5 && cuts[16]==920, "positive cut range");
    for (int j=0;j<16;++j) require(cuts[j]<cuts[j+1],"positive cut order");
    for (int k=6; k<=13; ++k) {
        Interval lower=(k==6 ? threshold : k==7 ? fraction(91055,100000)
             : k==8 ? fraction(91965,100000) : k==9 ? fraction(92705,100000)
             : decay(C/k));
        require(elasticity(lower).lo>k*scale, "elasticity threshold");
        Interval d=C/(k+1), R=(2*C)/A(d);
        Interval small=d*fraction(cuts[0],1000);
        require(A((k-1)*small).lo>(R*A(small)).hi,"tiny entropy");
        for (int j=0;j<16;++j) {
            auto pair=duals[k-6][j];
            Interval B=fraction(pair.b,1000000), gamma=fraction(pair.g,1000000);
            require(B.lo>0 && gamma.lo>0 && gamma.hi<R.lo,"dual signs");
            Interval mid=d*fraction(cuts[j]+cuts[j+1],2000);
            for (int i : {j,j+1}) {
                Interval t=d*fraction(cuts[i],1000);
                Interval U=A(mid)+(t-mid)*Ap(mid);
                Slice slice{decay((k-1)*t),B,gamma,B-(R-gamma)*U,d,false};
                positive_check(slice,0,scale);
            }
        }
        Interval gamma=2*Ap(C)/Ap(d), B=4*C-gamma*A(d), c0=(k-1)*d;
        require(B.lo>0 && gamma.lo>0 && gamma.hi<R.lo, "endpoint signs");
        Interval t=d*fraction(cuts[16],1000), U=A(d)+(t-d)*Ap(d);
        positive_check({decay((k-1)*t),B,gamma,B-(R-gamma)*U,d,false},0,scale);
        // Convexity of 4 A(C) A(c0+2v) - [B+gamma A(v)]^2 near v=d.
        for (int j=50;j<200;++j) {
            Interval v=d*hull(fraction(j,100),fraction(j+1,100));
            Interval curvature=16*A(C)*App(c0+2*v)-2*square(gamma*Ap(v))
                         -2*gamma*(B+gamma*A(v))*App(v);
            require(curvature.lo>0,"endpoint curvature");
        }
        positive_check({decay(c0),B,gamma,2*C,d,true},0,scale);
    }
}
// For x=0,1 the logarithm is avoided in entropy(). A piecewise
// linear interpolant from below accelerates the frequent entropy calls.
struct EntropyTable {
    static constexpr Integer width=scale/32768;
    std::array<Integer,16385> lower{};
    EntropyTable() {
        for (Integer i=0;i<=16384;++i) lower[i]=entropy(point(i*width)).lo;
    }
    Integer value(Integer p) const {
        require(p>=0 && p<=scale/2,"entropy table range");
        if (p==scale/2) return lower.back();
        Integer i=p/width, r=p%width;
        return lower[i]+down(Wide(r)*(lower[i+1]-lower[i]),width);
    }
};

using List=std::vector<Integer>;
const EntropyTable table;

struct Triple {
    Integer low, high;
    // The input nodes are scaled integers in [0,scale], sorted increasingly.
    Triple(Integer a,Integer b,Integer c) {
        Interval x=point(a), y=point(b), z=point(c);
        low=max(Integer(0),(x*(y+z-one)).hi);
        high=max(Integer(0),minimum(x*y,(one-x)*(one-y)*(one-z)+x*y*z).lo);
    }
    Integer bound(Interval s) const {
        Integer left=up(Wide(s.hi)*low,scale);
        Integer right=down(Wide(s.lo)*high,scale);
        return table.value(min({scale/2,right,scale-left}));
    }
};

// A node's allowance bounds the entropy minus its linear interpolant
// on either adjacent interval.
struct Grid {
    List nodes, error;
    std::vector<Interval> ent;
    explicit Grid(List v):nodes(v),error(v.size(),0) {
        require(v.front()==0 && v.back()==scale,"triple grid endpoints");
        for (size_t i=0;i<v.size();++i) {
            ent.push_back(entropy(point(v[i])));
            if (!i) continue;
            require(v[i-1]<v[i],"triple grid order");
            Interval a=point(v[i-1]),b=point(v[i]);
            Interval w=b-a;
            Integer bound;
            if (a.lo==0 || b.hi==scale) {
                require(w.hi<=scale/4,"short end interval");
                bound=(w/2).hi;
            } else {
                bound=(square(w)/(8*minimum(a*(one-a),b*(one-b)))).hi;
            }
            require(0 <= bound && bound <= scale, "interpolation allowance");
            error[i]=bound;
            error[i-1]=max(error[i-1],bound);
        }
    }
};

struct TripleParameters {
    Integer l, q0, q1;
    Integer a,b,c,d,extra;
};

struct Values {
    Interval a,b,c,d,extra;
    explicit Values(TripleParameters p): a(fraction(p.a)), b(fraction(p.b)),
       c(fraction(p.c)), d(fraction(p.d)), extra(fraction(p.extra)) {}
};

struct Terms {
    std::vector<Integer> single, paired;
    Interval s;
    explicit Terms(size_t n):single(n),paired(n*n) {}
    Integer value(size_t i,size_t j,size_t k) const {
        size_t n=single.size();
        return single[i]+single[j]+single[k]+paired[i*n+j]+paired[j*n+k]+paired[i*n+k];
    }
};

// The three entries are interval enclosures of a value and its first
// two derivatives in s.
struct Derivatives {
    Interval value, first, second;
};

Derivatives operator+(Derivatives a,Derivatives b) {
    return {a.value+b.value,a.first+b.first,a.second+b.second};
}
Derivatives operator*(Derivatives a,Derivatives b) {
    return {a.value*b.value,a.first*b.value+a.value*b.first,
            a.second*b.value+2*a.first*b.first+a.value*b.second};
}
Derivatives operator*(Interval a,Derivatives b) {
    return {a*b.value,a*b.first,a*b.second};
}

struct TripleHigh {
    Grid const& grid;
    TripleParameters p;
    Values w;
    Interval q0,q1,s0,s1,power;
    bool end;
    size_t n;
    Terms curvature;
    std::vector<Terms> slices;
    static constexpr Integer divisions=64;
    std::vector<bool> central;
    TripleHigh(Grid const& g,TripleParameters par,bool at_one)
       :grid(g),p(par),w(p),q0(fraction(p.q0)),q1(fraction(p.q1)),
        power(fraction((at_one?100:85)*p.l,100)),
        end(at_one),n(grid.nodes.size()),curvature(n),central(n,false) {
        s0=decay(power*(zero-logarithm(q0)));
        s1=decay(power*(zero-logarithm(q1)));
        require(s0.hi<s1.lo && s1.hi<scale,"positive s interval");
        Interval q=hull(q0,q1),t=square(q);
        require(w.a.lo>0 && w.b.lo>0 && w.c.lo>0 && w.d.lo>0 && w.extra.lo>0,
                "positive triple coefficients");
        // Maximum in x of c(x-t)+d D(x||t) attained at an endpoint.
        Interval top=maximum(w.d*(zero-logarithm(t))+w.c*(one-t),
                             w.d*information(t)-w.c*t);
        require((w.a+2*top).hi<fraction(9,10).lo, "entropy coefficient cap");
        if (end) check_center(t);
        curvature=terms(hull(s0,s1),true);
        for (Integer i=0;i<=divisions;++i) {
            Interval s=s0+(s1-s0)*fraction(i,divisions);
            slices.push_back(terms(s,false));
        }
    }
    void check_center(Interval t) {
        Integer a=t.lo-fraction(1,1000).hi, b=t.hi+fraction(1,1000).hi;
        Interval x=point(a),y=point(b);
        require(a>scale/2 && b<scale,"center in upper half");
        require((s0*(x*x*x+(one-x)*(one-x)*(one-x))).lo>half.hi
            && (s1*y*(2*y-one)).hi<half.lo,"flat center");
        require((w.a+2*w.c*(x-t)-w.b*x*(one-x)).lo>0,"central quadratic form");
        for (size_t i=1;i+1<n;++i)
            central[i]=grid.nodes[i-1]>=a && grid.nodes[i+1]<=b;
    }
    Terms terms(Interval s,bool second) const {
        Terms ret(n);
        ret.s=s;
        Interval e=two/power;
        // t=s^(2/power)=q^2.
        Interval t=decay(e*(zero-logarithm(s)));
        Interval dt=e*t/s, dd=e*(e-one)*t/square(s);
        std::vector<Derivatives> v(n),d(n);
        auto extract=[&](Derivatives a) { return second ? a.second.hi : a.value.lo; };
        Interval L=information(t), r=zero-L-logarithm(t);
        for (size_t i=0;i<n;++i) {
            Interval x=point(grid.nodes[i]);
            v[i]={x-t,zero-dt,zero-dd};
            Interval slope=(t-x)/(t*(one-t));
            d[i]={L+r*x-grid.ent[i],slope*dt,
                  slope*dd+square(dt)*(x/square(t)+(one-x)/square(one-t))};
            ret.single[i]=extract(w.a*d[i]);
            if (!second) ret.single[i]-=up(Wide(9)*grid.error[i],10);
            for (size_t j=0;j<=i;++j) {
                if (second) {
                    Derivatives term=w.b*(v[i]*v[j])+w.c*(d[i]*v[j]+v[i]*d[j])
                                    +w.d*(d[i]*d[j]);
                    ret.paired[j*n+i]=term.second.hi;
                } else {
                    Interval a=v[i].value,b=v[j].value,c=d[i].value,r=d[j].value;
                    ret.paired[j*n+i]=(w.b*(a*b)+w.c*(c*b+a*r)+w.d*(c*r)).lo;
                }
            }
        }
        return ret;
    }
    bool check_segment(const Triple& abc,size_t i,size_t j,size_t k,Integer m,
                       Integer l,Integer r,Integer left,Integer right) {
        if (left<0 || right<0) return false;
        Integer delta=slices[r].s.hi-slices[l].s.lo;
        Integer error=up(Wide(m)*up(Wide(delta)*delta,scale),8*scale);
        if (min(left,right)>error) return true;
        if (r==l+1) return false;
        Integer b=(l+r)/2;
        const Terms& ts=slices[b];
        Integer center=ts.value(i,j,k)+abc.bound(ts.s)-C.hi+(end?0:w.extra.lo);
        return check_segment(abc,i,j,k,m,l,b,left,center)
            && check_segment(abc,i,j,k,m,b,r,center,right);
    }
    void check() {
        for (size_t i=0;i<n;++i) for (size_t j=i;j<n;++j) for (size_t k=j;k<n;++k) {
            if (central[i] && central[j] && central[k]) continue;
            Triple abc(grid.nodes[i],grid.nodes[j],grid.nodes[k]);
            Integer m=max(Integer(0),curvature.value(i,j,k));
            const Terms& l=slices.front();
            const Terms& r=slices.back();
            Integer left=l.value(i,j,k)+abc.bound(l.s)-C.hi+(end?0:w.extra.lo);
            Integer right=r.value(i,j,k)+abc.bound(r.s)-C.hi+(end?0:w.extra.lo);
            require(check_segment(abc,i,j,k,m,0,divisions,left,right),
                    "upper-range triple grid");
        }
    }
};
constexpr TripleParameters triple_parameters[]={
    {1, 90572000, 91055000, 41700000, 169400000, 77700000, 27450000, 110000},
    {2, 91700000, 91965000, 39750000, 179400000, 78800000, 27600000, 110000},
    {3, 92587000, 92705000, 38300000, 166800000, 70300000, 22300000, 130000},
};

List make_grid(int l) {
 List v;
 switch (l) {
 case 1: v={
    0, 12090, 145017, 605084, 1542680, 3032687, 5105942, 7767180, 11003123,
    14786430, 19077962, 23828313, 28979054, 34463865, 40209641, 46137625, 51990545, 56729462,
    60724488, 64092395, 66931624, 69325165, 71342981, 73044049, 74478093, 75687027, 76706189,
    77565368, 78289678, 78900288, 79415049, 79849005, 80214840, 80523249, 80783245, 81002428,
    81187205, 81342976, 81474296, 81585001, 81678329, 81757006, 81823333, 81879248, 81926387,
    81966125, 81999626, 82028226, 82056826, 82085426, 82114026, 82142626, 82171226, 82199826,
    82228426, 82257026, 82285626, 82314226, 82342826, 82371426, 82400026, 82428626, 82457226,
    82485826, 82514426, 82543026, 82571626, 82600226, 82628826, 82657426, 82686026, 82714626,
    82743226, 82771826, 82800426, 82829026, 82857626, 82886226, 82914826, 82944341, 82979612,
    83021761, 83072129, 83132319, 83204246, 83290199, 83392912, 83515655, 83662332, 83837611,
    84047070, 84297373, 84596486, 84953925, 85381065, 85891497, 86501463, 87230373, 88101421,
    89142323, 90386200, 91872634, 93648922, 95771586, 97376975, 98378358, 98750018, 100000000,
 }; break;
 case 2: v={
    0, 12090, 145017, 605084, 1542680, 3032687, 5105942, 7767180, 11003123,
    14786430, 19077962, 23828313, 28979054, 34463865, 40209641, 46137625, 52164562, 57240738,
    61478251, 65050581, 68062144, 70600967, 72741258, 74545577, 76066663, 77348977, 78429999,
    79341328, 80109601, 80757275, 81303280, 81763575, 82151616, 82478744, 82754522, 82987009,
    83183001, 83348227, 83487518, 83604943, 83703935, 83787388, 83857741, 83917050, 83967049,
    84009200, 84044734, 84074690, 84103290, 84131890, 84160490, 84189090, 84217690, 84246290,
    84274890, 84303490, 84332090, 84360690, 84389290, 84417890, 84446490, 84475090, 84503690,
    84532290, 84560890, 84589490, 84620796, 84658206, 84702912, 84756336, 84820177, 84896467,
    84987634, 85096578, 85226766, 85382341, 85568253, 85790418, 86055905, 86373163, 86752285,
    87205336, 87746732, 88393701, 89166828, 90090715, 91194760, 92514094, 94090698, 95974739,
    97570604, 98479198, 98724649, 100000000,
 }; break;
 case 3: v={
    0, 12090, 145017, 605084, 1542680, 3032687, 5105942, 7767180, 11003123,
    14786430, 19077962, 23828313, 28979054, 34463865, 40209641, 46137625, 52164562, 57559490,
    62003562, 65750027, 68908390, 71570969, 73815589, 75707861, 77303093, 78647913, 79781630,
    80737382, 81543105, 82222350, 82794970, 83277703, 83684659, 84027733, 84316953, 84560773,
    84766319, 84939599, 85085679, 85208828, 85312646, 85400167, 85473949, 85536149, 85588586,
    85632791, 85670057, 85701473, 85730073, 85758673, 85787273, 85815873, 85844473, 85873073,
    85901673, 85930273, 85958873, 85990730, 86028800, 86074292, 86128656, 86193621, 86271254,
    86364025, 86474887, 86607366, 86765679, 86954864, 87180939, 87451099, 87773940, 88159735,
    88620760, 89171685, 89830041, 90616776, 91556924, 92680400, 94022955, 95627308, 97498407,
    98442429, 98739722, 100000000,
 }; break;
 }
 for (auto& x : v) x=fraction(x).lo;
 return v;
}
struct LowDual {
    Integer index;
    Integer coefficient[6];
};
constexpr LowDual lower[3][16] = {
    {
        {5, {-120921, -124319, -82785954, 248604, 82806068, -46685863}},
        {8, {-169793, -189343, -81487594, 378507, 81523795, -32445983}},
        {12, {-224529, -272032, -80198688, 543807, 80250698, -22892098}},
        {20, {-311612, -415910, -78926666, 830905, 79017762, -18024880}},
        {30, {-396044, -589618, -77442121, 1176797, 77587063, -12695110}},
        {45, {-490799, -835876, -75598836, 1668294, 75804315, -7183880}},
        {67, {-588605, -1162550, -73820768, 2312708, 74168748, -4553299}},
        {100, {-679834, -1619568, -71571382, 3213922, 72100808, -1672955}},
        {150, {-749405, -2279019, -68645620, 4490454, 69523344, 877065}},
        {220, {-775313, -3170927, -65004392, 6179941, 66428495, 3051887}},
        {310, {-750207, -4346162, -60689195, 8262747, 63092205, 4027561}},
        {420, {-681725, -5805007, -55813378, 10710344, 59571013, 4137262}},
        {550, {-51854403, 19321634, -13999728, 3191489, 40426235, -11069223}},
        {670, {-56179180, 18932635, -4903638, 5276188, 36865415, -16315554}},
        {770, {-54083839, 15290130, -431952, 8377592, 35412823, -19656565}},
        {850, {-54796627, 13224202, 4940081, 10266740, 34524468, -24784591}},
    },
    {
        {5, {-146207, -207747, -80789349, 415441, 80822749, -24721537}},
        {8, {-206262, -315578, -79122307, 631047, 79174297, -15395031}},
        {12, {-274084, -452515, -77429237, 904602, 77515755, -9013134}},
        {20, {-383759, -710831, -74938494, 1420100, 75094186, -2873692}},
        {30, {-491425, -966222, -74321487, 1930322, 74533117, -3406634}},
        {45, {-615354, -1370567, -71822515, 2735463, 72159434, 524551}},
        {67, {-746552, -1873596, -69933125, 3734251, 70443533, 1643926}},
        {100, {-875865, -2587893, -67131388, 5135498, 67977353, 3222352}},
        {150, {-984614, -3565918, -63668776, 7054005, 64936148, 4703653}},
        {220, {-1040095, -4862953, -59192279, 9534769, 61216667, 5659031}},
        {310, {-1028184, -6383363, -54466556, 12350171, 57555122, 5472561}},
        {420, {-946882, -8415026, -48054068, 15764900, 53121231, 4445750}},
        {550, {-37697840, 10623769, -20568271, 10226128, 39440012, -4464285}},
        {670, {-33799152, 4511335, -11995419, 16004132, 35114231, -8296164}},
        {770, {-29054662, -311277, -9203055, 19852772, 33826894, -10672162}},
        {850, {-32108415, -25150, -4481192, 20691119, 32376589, -14619782}},
    },
    {
        {5, {-167627, -298876, -74851553, 597676, 74899551, 448373}},
        {8, {-236905, -410870, -77438980, 821609, 77506219, -8255543}},
        {12, {-315582, -587620, -75477056, 1174685, 75589405, -3263345}},
        {20, {-443983, -917501, -72708535, 1834135, 72883955, 1615478}},
        {30, {-570310, -1247647, -72134005, 2492552, 72407276, 805671}},
        {45, {-717503, -1762269, -69271429, 3517247, 69704639, 3954175}},
        {67, {-874498, -2400131, -67203572, 4783685, 67857419, 4616485}},
        {100, {-1031811, -3279261, -64261878, 6523568, 65243443, 5618891}},
        {150, {-1165593, -4480474, -60483881, 8863154, 62076298, 6023357}},
        {220, {-1237513, -6103909, -54850719, 12026805, 57201531, 7476420}},
        {310, {-1225058, -8053378, -48707193, 15581222, 52603789, 6862762}},
        {420, {-1127851, -10259592, -42073280, 19467182, 47819470, 5798144}},
        {550, {-15134117, -4320589, -27472853, 19859873, 39594176, 1468508}},
        {670, {-22911048, -2516704, -15985586, 21536904, 34360079, -4897702}},
        {770, {-16369175, -8500555, -13204219, 26269621, 32444874, -6194659}},
        {850, {-5396022, -16652000, -13474824, 31730704, 31532269, -5347054}},
    },
};
List make_low_grid() {
 List v={
    0, 10, 80, 300, 1200, 4500, 16000, 40550, 52000,
    162135, 364556, 647487, 1010467, 1452909, 1974094, 2573178, 3249188, 4001028,
    4827478, 5727199, 6698730, 7740496, 8850807, 10027862, 11269752, 12574463, 13939878,
    15363782, 16843867, 18377731, 19962887, 21596763, 23276709, 25000000, 26763841, 28565372,
    30401670, 32269756, 34166600, 36089127, 38034217, 39998715, 41979436, 43973166, 45976672,
    47986703, 50000000, 52013297, 54023328, 56026834, 58020564, 60001285, 61965783, 63910873,
    65833400, 67730244, 69598330, 71434628, 73236159, 75000000, 76723291, 78403237, 80037113,
    81622269, 83156133, 84636218, 86060122, 87425537, 88730248, 89972138, 91149193, 92259504,
    93301270, 94272801, 95172522, 95998972, 96750812, 97426822, 98025906, 98547091, 98989533,
    99352513, 99635444, 99837865, 99948000, 99959450, 99984000, 99995500, 99998800, 99999700,
    99999920, 99999990, 100000000,
 };
 for (auto& x : v) x=fraction(x).lo;
 return v;
}
using Coeff=std::array<Interval,6>;
Coeff coefficients(const LowDual& a) {
    Coeff p{};
    for (size_t i=0;i<6;++i) p[i]=fraction(a.coefficient[i]);
    return p;
}
Terms low_terms(const Grid& g, Coeff p, Interval s) {
    require((p[2]+2*(maximum(p[4],zero)+maximum(p[5],zero)*C)).hi
            < fraction(9,10).lo, "low entropy coefficient");
    size_t n=g.nodes.size();
    Terms ret(n);
    ret.s=s;
    for (size_t i=0;i<n;++i) {
        Interval x=point(g.nodes[i]),u=g.ent[i];
        ret.single[i]=(p[0]/3+p[1]*x+p[2]*u).hi+up(Wide(9)*g.error[i],10);
        for (size_t j=0;j<=i;++j) {
            Interval y=point(g.nodes[j]),v=g.ent[j];
            ret.paired[j*n+i]=(p[3]*x*y+p[4]*(x*v+y*u)+p[5]*u*v).hi;
        }
    }
    return ret;
}

Interval power(Interval q,Integer l) {
    return l==1?q:l==2?q*q:q*q*q;
}
Interval increasing_A(Interval t) { return hull(A(point(t.lo)),A(point(t.hi))); }
Interval decreasing_Ap(Interval t) { return hull(Ap(point(t.lo)),Ap(point(t.hi))); }

struct LowInterval {
    Integer l;
    Interval s0,s1;
    Coeff a,b;
    Interval evaluate(Interval q, Interval u, Interval *dq=nullptr,Interval *du=nullptr) const {
        Interval s=s0+u*(s1-s0);
        Interval v=(zero-logarithm(s))/l, d=zero-logarithm(q),t=q*q;
        Interval e=t*increasing_A(2*v);
        Interval G=C*s*increasing_A(v)/(power(q,l)*increasing_A(d));
        Coeff p{},slope{};
        for (size_t i=0;i<6;++i) {
            slope[i]=b[i]-a[i];
            p[i]=a[i]+u*slope[i];
        }
        auto eval=[&](const Coeff& c) {
            return c[0]+3*(c[1]*t+c[2]*e+c[3]*t*t+2*c[4]*t*e+c[5]*e*e);
        };
        if (dq && du) {
            Interval pt=3*(p[1]+2*t*p[3]+2*e*p[4]);
            Interval pe=3*(p[2]+2*t*p[4]+2*e*p[5]);
            *dq=2*q*pt+2*e*pe/q-G*(decreasing_Ap(d)/increasing_A(d)-l*one)/q;
            *du=eval(slope)-2*t*pe*decreasing_Ap(2*v)*(s1-s0)/(l*s)
                -G*(s1-s0)/s*(one-decreasing_Ap(v)/(l*increasing_A(v)));
        }
        return eval(p)-G;
    }
    void check(Interval q,Interval u,int depth=0) const {
        Interval dq,du;
        if (evaluate(q,u,&dq,&du).lo>0) return;
        Integer qm=(q.lo+q.hi)/2,um=(u.lo+u.hi)/2;
        Interval eq=dq*(q-point(qm)),eu=du*(u-point(um));
        if ((evaluate(point(qm),point(um))+eq+eu).lo>0) return;
        require(depth<25,"low scalar subdivision");
        if (eq.lo<eu.lo) {
            check({q.lo,qm},u,depth+1);
            check({qm,q.hi},u,depth+1);
        } else {
            check(q,{u.lo,um},depth+1);
            check(q,{um,u.hi},depth+1);
        }
    }
};

void check_low(const Grid& grid,const TripleParameters& p) {
    Interval q0=fraction(p.q0), q1=fraction(p.q1);
    Integer l=p.l;
    const auto& rows=lower[l-1];
    require(rows[0].index==5 && rows[15].index==850,"low s range");
    std::vector<Terms> terms;
    for (const auto& row:rows) {
        Interval s=decay(l*fraction(row.index,1000)*(zero-logarithm(q0)));
        terms.push_back(low_terms(grid,coefficients(row),s));
    }
    for (size_t i=1;i<terms.size();++i) {
        require(terms[i-1].s.lo>terms[i].s.hi,"ordered low s slices");
        LowInterval{l,terms[i-1].s,terms[i].s,coefficients(rows[i-1]),coefficients(rows[i])}
            .check(hull(q0,q1),{0,scale});
    }
    size_t n=grid.nodes.size();
    for (size_t i=0;i<n;++i) for (size_t j=i;j<n;++j) for (size_t k=j;k<n;++k) {
        Triple abc(grid.nodes[i],grid.nodes[j],grid.nodes[k]);
        for (const auto& t:terms)
            require(abc.bound(t.s)>=t.value(i,j,k),"lower-range triple grid");
    }
}

void high_derivative(const TripleParameters& p,Interval q,Interval alpha,int depth=0) {
    Values w(p);
    Interval d=zero-logarithm(q),t=square(q),v=alpha*d,y=(one-alpha)*d;
    Interval E=one/decay(p.l*y);
    Interval delta=t*(increasing_A(2*d)-increasing_A(2*v));
    Interval T=C*E*(decreasing_Ap(v)-p.l*increasing_A(v))/increasing_A(d)
        -6*t*(w.a+2*w.d*delta)*decreasing_Ap(2*v)
        -p.l*w.extra*E/(one/decay(p.l*fraction(15,100)*d)-one);
    if (T.lo>0) return;
    require(depth<24,"high derivative subdivision");
    if (depth%2==0) {
        Integer m=(alpha.lo+alpha.hi)/2;
        high_derivative(p,q,{alpha.lo,m},depth+1);
        high_derivative(p,q,{m,alpha.hi},depth+1);
    } else {
        Integer m=(q.lo+q.hi)/2;
        high_derivative(p,{q.lo,m},alpha,depth+1);
        high_derivative(p,{m,q.hi},alpha,depth+1);
    }
}

void check_tiny(const TripleParameters& p) {
    Interval q0=fraction(p.q0),q1=fraction(p.q1);
    Interval t0=square(q0),t1=square(q1);
    Integer l=p.l;
    require(q0.hi<decay(C/(l+6)).lo && q1.lo>q0.hi,"dyadic lower threshold");
    Interval v=fraction(5,1000)*(zero-logarithm(q0)),D=one-logarithm(v);
    Interval log_factor=l==3?C+logarithm(fraction(5,2)):logarithm((l+2)*one);
    Interval lower_bound=t0*(2*t0-one)*((l+6)*one-3*(l+2)*log_factor/D)
                        -12*t1*t1*C/D;
    require(lower_bound.lo>(C/(power(q0,l)*canonical(q1))).hi,"tiny triple range");
}
void triple_checks() {
    Grid low_grid(make_low_grid());
    require(std::size(triple_parameters)==3,"number of exceptional intervals");
    for (Integer i=0;i<3;++i) {
        const auto& p=triple_parameters[i];
        require(p.l==i+1 && p.q1==(i==0 ? 91055000 : i==1 ? 91965000 : 92705000),
                "exceptional interval");
        check_tiny(p);
        high_derivative(p,hull(fraction(p.q0),fraction(p.q1)),hull(fraction(85,100),one));
        check_low(low_grid,p);
        Grid high_grid(make_grid(p.l));
        for (bool end : {true,false}) TripleHigh(high_grid,p,end).check();
    }
}
} // namespace

int main() {
    divergence_checks();
    positive_checks();
    triple_checks();
    std::cout<<"Verified all positive-pair and three-block inequalities.\n";
}
