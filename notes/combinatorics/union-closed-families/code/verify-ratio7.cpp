// At most seven occurrences and small local intersections.
// Build as C++17 with signed 128-bit integers. No external libraries.
//
// The first part only proposes nonnegative coefficients. The second part
// checks every inequality using integer arithmetic, including the validity
// of the coefficients proposed for each group of equal weights.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>

using J = std::array<int,7>;
using Vec = std::array<double,8>;

namespace trial {
using std::max;
using std::min;
using std::vector;
using Values = std::array<double,7>;
constexpr double b = 1.4426950408889634, threshold = .705;

double combine(double x, double y, double w) {
    if (w <= 1e-9) return max(x,y);
    return max(x,y)+w*std::log2(1+std::exp2(-std::abs(x-y)/w));
}
double soft(double x) { return combine(x,0,1); }

// A trial margin and its gradient in (c_1,...,c_n,B).
struct Cut {
    double m;
    Vec g;
};

// Solve a small linear program by pivoting with an initial slack basis.
// Maximize a common lower bound for cuts[i].m + cuts[i].g dot displacement,
// restricting the displacement to a box of the given radius.
struct LinearProgram {
    int n;
    vector<std::array<double,10>> a;
    explicit LinearProgram(int n): n(n) {}

    double step(Vec& displacement, const vector<Cut>& cuts, double radius) {
        int k=n+1, m=static_cast<int>(cuts.size())+n;
        a.assign(m+1,{});
        double offset=-.001;
        for (const auto& c:cuts) {
            double t=c.m;
            for (int i=0;i<n;i++) t-=radius*c.g[i];
            offset=min(offset,t-.001);
        }
        for (int j=0;j<m-n;j++) {
            double t=cuts[j].m;
            for (int i=0;i<n;i++) {
                t-=radius*cuts[j].g[i];
                a[j][i]=-cuts[j].g[i];
            }
            a[j][n]=1;
            a[j][k]=t-offset;
        }
        for (int i=0;i<n;i++) {
            a[m-n+i][i]=1;
            a[m-n+i][k]=2*radius;
        }
        a[m][n]=-1;
        vector<int> basic(m),cols(k);
        std::iota(basic.begin(),basic.end(),k);
        std::iota(cols.begin(),cols.end(),0);
        for (int it=0;it<140;it++) {
            int p=-1,h=-1;
            for (int j=0;j<k;j++) {
                if (a[m][j]<-1e-8 && (p<0 || a[m][j]<a[m][p])) p=j;
            }
            if (p<0) break;
            for (int j=0;j<m;j++) {
                if (a[j][p]>1e-8 && (h<0 || a[j][k]/a[j][p]<a[h][k]/a[h][p])) h=j;
            }
            if (h<0) break;
            double v=a[h][p];
            a[h][p]=1;
            for (int j=0;j<=k;j++) a[h][j]/=v;
            for (int j=0;j<=m;j++) if (j!=h && a[j][p]!=0) {
                double scale=a[j][p];
                a[j][p]=0;
                for (int i=0;i<=k;i++) a[j][i]-=scale*a[h][i];
            }
            std::swap(basic[h],cols[p]);
        }
        for (int i=0;i<n;i++) displacement[i]=-radius;
        for (int j=0;j<m;j++) {
            if (basic[j]<n) displacement[basic[j]]=a[j][k]-radius;
        }
        return offset+a[m][k];
    }
};

struct Search {
    int n,full;
    Values u{},a{},d{},g{};
    double D=0,penalty=.001;
    std::array<bool,128> use{};

    bool canonical(int A, int universe) const {
        int prev=-1;
        for (int h=universe;h;h&=h-1) {
            int i=__builtin_ctz(h);
            if (prev>=0 && u[prev]==u[i] && !(A>>prev&1) && (A>>i&1)) return false;
            prev=i;
        }
        return true;
    }
    Search(int n, J js): n(n), full((1<<n)-1) {
        double maxD=0;
        for (int i=0;i<n;i++) {
            double x=js[i];
            u[i]=x/72;
            d[i]=1+(.5*min(0.,x-11)+4*max(0.,x-11)+2*max(0.,x-14))/72;
            g[i]=d[i]/(1-u[i]);
            a[i]=u[i]*g[i];
            D+=d[i];
            double slope=x>=14?6:(x>=11?4:.5);
            double linear=d[i]+(1-u[i])*slope;
            penalty+=linear*.501*72/(4*x*(72-x)*(71-x));
            maxD=max(maxD,linear/((72-x)*(72-x)));
        }
        penalty+=maxD/4;
        for (int h=0;h<=full;h++) use[h]=canonical(h,full);
    }

    // Minimize the upper bound for one low pattern over its two scalar
    // fields. Numerical derivatives are used only for choosing proposals.
    struct Low {
        Search* s;
        J order{};
        Values v{};
        int len=0;
        double alpha=1e9,total=0,grad=0,bestX=0,bestY=0;
        int low,active;

        Low(Search* s, int low, int active): s(s), low(low), active(active) {
            double mass=0;
            for (int j=low^active;j;j&=j-1) mass+=s->u[__builtin_ctz(j)];
            for (int j=low;j;j&=j-1) {
                int i=__builtin_ctz(j);
                bool extra=(active>>i)&1;
                v[i]=s->d[i]+(extra?s->a[i]:0);
                total+=s->d[i];
                double discount=s->g[i]*(mass-(extra?0:s->u[i]));
                alpha=min(alpha,min(.98*s->d[i],discount));
                int pos=len++;
                while (pos && v[order[pos-1]]>v[i]) {
                    order[pos]=order[pos-1];
                    --pos;
                }
                order[pos]=i;
            }
            alpha=max(0.,alpha);
        }

        double eval(double B, double x, double y, bool derivative=false) {
            double point=max(threshold,1.-1/max(1.,x));
            double offset=b*x*point+std::log2(1-point);
            Values logz{},terms{};
            double sum=0,ent=0,constant=0;
            for (int j=0;j<len;j++) {
                int i=order[j];
                bool extra=(active>>i)&1;
                double z=extra?-b*s->u[i]*x:-y;
                constant+=(extra?s->a[i]*offset:s->d[i]*y*threshold);
                sum+=z;
                logz[i]=z;
                terms[i]=soft(z);
                ent+=terms[i];
            }
            double other=s->n<7?ent:std::log2(std::exp2(ent)-std::exp2(sum));
            double M=B+alpha*(sum-other);
            grad=(s->n<7 && M<0)?0:1;
            if (s->n<7) M=max(0.,M);
            constant+=alpha*other;
            for (int j=0;j<len;j++) {
                int i=order[j];
                double w=v[i]-alpha;
                if (derivative) grad*=1./(1.+std::exp2(-M/w-logz[i]));
                M=combine(M+w*logz[i],0.,w)-w*terms[i];
                constant+=w*terms[i];
            }
            return M+constant-total;
        }

        double fit(double B, bool refine, double target) {
            constexpr double levels[8]={0.,12.,6.,4.,3.5,1.7,.5,0.};
            constexpr double levelsY[8]={0.,5.,3.,1.9,1.,.55,.25,0.};
            double x=active?levels[len]:0;
            double y=(active==low)?0:levelsY[len];
            double best=eval(B,x,y);
            for (double step=1.;step>(refine?.002:.03) && best>=target;step*=.5) {
                for (int k=0;k<(refine?4:2);k++) {
                    bool better=false;
                    if (active) for (double dx:{-step*4.,step*4.}) {
                        double q=max(0.,x+dx);
                        if (q==x) continue;
                        double z=eval(B,q,y);
                        if (z<best) { best=z; x=q; better=true; }
                    }
                    if (low^active) for (double dy:{-step*.8,step*.8}) {
                        double q=max(0.,y+dy);
                        if (q==y) continue;
                        double z=eval(B,x,q);
                        if (z<best) { best=z; y=q; better=true; }
                    }
                    if (best<target || !better) break;
                }
            }
            bestX=x;
            bestY=y;
            return eval(B,x,y,true);
        }
    };

    Cut high(int H, const Vec& c) const {
        Cut state[128];
        Cut base{-penalty,{}};
        for (int i=0;i<=n;i++) {
            base.m+=.5*c[i];
            base.g[i]=.5;
        }
        for (int i=0;i<n;i++) if (!((H>>i)&1)) base.m-=d[i];
        for (int Q=0;;Q=(Q-H)&H) {
            Cut& z=state[Q];
            z=base;
            for (int j=Q;j;j&=j-1) {
                int i=__builtin_ctz(j);
                const Cut& t=state[Q^(1<<i)];
                double rate=a[i]*b/t.m;
                z.m+=a[i]*(std::log2(t.m/(a[i]*b*(__builtin_popcount(H^Q)+1)))+b)-c[i];
                z.g[i]-=1;
                for (int l=0;l<=n;l++) z.g[l]+=rate*t.g[l];
            }
            if (Q==H) return z;
            if (z.m<1e-5) { z.m-=1e-4; return z; }
        }
    }

    Cut cut(int H, const Vec& c, double need, bool refine) {
        Cut z=high(H,c);
        if (z.m<0) return z;
        if (H==full) { z.m-=c[n]; z.g[n]-=1.; return z; }
        int L=full^H;
        double best=-1e9,der=0;
        for (int X=0;;X=(X-L)&L) {
            if (canonical(X,L)) {
                Low helper(this,L,X);
                double v=helper.fit(c[n],refine,max(best,z.m-need-1e-8));
                if (v>=z.m-need-1e-8 && v>best) {
                    best=v;
                    der=helper.grad;
                }
            }
            if (X==L) break;
        }
        z.m-=best;
        z.g[n]-=der;
        return z;
    }

    void symmetrize(Vec& y) const {
        for (int j=0;j<n;) {
            int k=j+1;
            while (k<n && u[k]==u[j]) ++k;
            double avg=0;
            for (int r=j;r<k;r++) avg+=y[r];
            avg/=(k-j);
            for (int r=j;r<k;r++) y[r]=avg;
            j=k;
        }
    }

    void solve(Vec& y) {
        for (int i=0;i<n;i++) y[i]=d[i]*(.61+2.9*u[i]+4*std::pow(u[i]-.14,2));
        y[n]=D-.15;
        double target=.0004, radius=.07, predicted=-1e8;
        vector<Cut> pool;
        bool active[128]{};
        for (int i=0;i<=full;i++) active[i]=use[i] && (i==0 || i==full || !(i&(i-1)));
        LinearProgram opt(n+1);
        for (int iter=0;iter<20;iter++) {
            double worst=1e9;
            for (int pass:{0,1}) {
                if (pass && worst<target-.005) break;
                for (int i=0;i<=full;i++) {
                    if (!use[i] || bool(pass)==active[i]) continue;
                    double tol=target+(i==0 || !(i&(i-1))?.12:.015);
                    Cut t=cut(i,y,tol,iter>0);
                    worst=min(worst,t.m);
                    if (t.m<=tol) {
                        symmetrize(t.g);
                        active[i]=true;
                        pool.push_back(t);
                    }
                }
            }
            if (worst>=target) return;
            Vec dy{};
            if (iter && worst<predicted-.06) radius=max(.015,radius*.75);
            predicted=opt.step(dy,pool,radius);
            if (predicted<target-.0001 && iter>=6) break;
            symmetrize(dy);
            for (int i=0;i<=n;i++) y[i]+=dy[i];
            for (Cut& v:pool) {
                for (int i=0;i<=n;i++) v.m+=v.g[i]*dy[i];
            }
        }
    }
};
} // namespace trial

// Everything from here down is independent of optimality or numerical precision
// in the proposal code. The scale is divisible by 144 and 1000.
namespace verify {
using Int = std::int64_t;
using Wide = __int128;
constexpr Int N = 144000000000;
using IVec = std::array<Int, 7>;

void require(bool ok, const char* message) {
    if (!ok) {
        std::fprintf(stderr, "verification failed at %s\n", message);
        std::exit(1);
    }
}
Int floor_ratio(Wide a, Int d) {
    require(d > 0, "positive divisor");
    Wide z = a / d - (a % d < 0);
    constexpr Int limit = Int(1) << 58;
    require(-limit < z && z < limit, "fixed point range");
    return static_cast<Int>(z);
}
Int ceil_ratio(Wide a, Int d) { return -floor_ratio(-a, d); }
Int mul_down(Int a, Int b) { return floor_ratio(Wide(a) * b, N); }
Int mul_up(Int a, Int b) { return ceil_ratio(Wide(a) * b, N); }
Int div_down(Int a, Int b) { return floor_ratio(Wide(a) * N, b); }
Int div_up(Int a, Int b) { return ceil_ratio(Wide(a) * N, b); }

struct Bounds {
    Int lo, hi;
};

// Positive terms of 2 atanh((x-1)/(x+1)), through degree 25.
Bounds natural_log(Int x) {
    require(N <= x && x <= 2*N, "reduced log input");
    Int lo = div_down(x-N, x+N), hi = div_up(x-N, x+N);
    Int l2 = mul_down(lo, lo), h2 = mul_up(hi, hi);
    Int p = lo, q = hi;
    for (int k=3; k<=25; k+=2) {
        lo = mul_down(lo, l2);
        hi = mul_up(hi, h2);
        p += lo / k;
        q += (hi+k-1) / k;
    }
    return {2*p, 2*q+1};
}
const Bounds ln2 = natural_log(2*N);
const Int b_lo = div_down(N, ln2.hi);
const Int b_hi = div_up(N, ln2.lo);

Int log_down(Int x) {
    require(0 < x && x <= 16384*N, "lower log input");
    Int whole = 0;
    while (x > 2*N) { x /= 2; whole += N; }
    while (x < N) { x *= 2; whole -= N; }
    return whole + mul_down(b_lo, natural_log(x).lo);
}
Int log_up(Int x) {
    require(0 < x && x <= 16384*N, "upper log input");
    Int whole = 0;
    while (x > 2*N) { x = (x+1)/2; whole += N; }
    while (x < N) { x *= 2; whole -= N; }
    return whole + mul_up(b_hi, natural_log(x).hi);
}

// Evaluate 2^(-x) for x>=0 by taking reciprocals of the positive
// degree-16 Taylor expansion of exp(ln(2) times the fractional part).
Int power_up(Int x) {
    require(x >= 0, "nonnegative exponent");
    Int n = x/N;
    if (n >= 38) return 1;
    Int z = mul_down(x % N, ln2.lo), y = N;
    for (Int i=16; i>0; --i) y = N + mul_down(z, y)/i;
    return ceil_ratio(div_up(N, y), Int(1)<<n);
}
Int power_down(Int x) {
    require(x >= 0, "nonnegative exponent");
    Int n = x/N;
    if (n >= 38) return 0;
    Int z = mul_up(x % N, ln2.hi), y = N;
    for (Int i=16; i>0; --i) y = N + (mul_up(z, y)+i-1)/i;
    return div_down(N, y+1)/(Int(1)<<n);
}
Int soft_up(Int z) { return log_up(N + power_up(z)); }
Int combine(Int u, Int v, Int w) {
    require(w > 0, "positive entropy coefficient");
    Int gap = std::max(u,v) - std::min(u,v);
    return std::max(u,v) + mul_up(w, soft_up(div_down(gap, w)));
}

Int from_trial(double x, int limit) {
    require(0 <= x && x <= limit, "trial in range");
    Int v = std::llround(x * N);
    require(0 <= v && v <= limit*N, "rounded trial in range");
    return v;
}

struct Pattern {
    int n, full;
    J ns;
    trial::Search trial;
    IVec d{}, a_lo{}, a_hi{}, c{};
    Int B = 0, start = 0;

    Pattern(int n, J js): n(n), full((1<<n)-1), ns(js), trial(n,js) {
        Vec params{};
        trial.solve(params);
        B = from_trial(params[n], 32);
        require(B>0, "positive bonus");
        Int base = B;
        Int penalty = N/1000, rounding = 0;
        for (int i=0; i<n; ++i) {
            c[i] = from_trial(params[i], 32);
            if (i && js[i]==js[i-1]) c[i] = c[i-1];
            base += c[i];
            Int j = js[i];
            Int units = 144 + std::min<Int>(0,j-11)
                            + 8*std::max<Int>(0,j-11)
                            + 4*std::max<Int>(0,j-14);
            d[i] = units*(N/144);
            a_lo[i] = floor_ratio(Wide(d[i])*j,72-j);
            a_hi[i] = ceil_ratio(Wide(d[i])*j,72-j);
            Int twice_slope = j<11 ? 1 : (j<14 ? 8 : 12);
            Int D = d[i] + (72-j)*twice_slope*(N/144);
            penalty += ceil_ratio(Wide(501)*72*D,4000*j*(72-j)*(71-j));
            rounding = std::max(rounding,ceil_ratio(D,4*(72-j)*(72-j)));
        }
        start = base/2 - penalty - rounding;
    }

    bool canonical(int picked, int universe) const {
        int prev = -1;
        for (int i=0; i<n; ++i) if ((universe>>i)&1) {
            if (prev>=0 && ns[prev]==ns[i] && !((picked>>prev)&1)
                && ((picked>>i)&1)) return false;
            prev=i;
        }
        return true;
    }

    Int high(int H, Int base) const {
        Int increments[128]{};
        for (int Q=0;;Q=(Q-H)&H) {
            Int M = base+increments[Q];
            require(0 <= M && M <= 512*N, "high margin");
            int free = H^Q;
            if (!free) return M;
            for (int mask=free; mask; mask&=mask-1) {
                int i = __builtin_ctz(mask);
                Int cost = mul_up(b_hi,a_hi[i]);
                Int t = div_down(M, __builtin_popcount(free)*cost);
                require(0<t && t<=16384*N, "high tangent");
                Int u = log_down(t) + b_lo;
                increments[Q|(1<<i)] += mul_down(u,u>=0 ? a_lo[i]:a_hi[i])-c[i];
            }
        }
    }

    // Upper bound on the low term including the sum of the d_i.
    Int low(int L, int A, Int x, Int y) const {
        constexpr Int threshold = 705*(N/1000);
        Int slope = mul_down(b_lo,x);
        Int offset = 0;
        if (A) {
            offset = (295*x <= 1000*N)
                ? mul_up(mul_up(b_hi,x),threshold)+log_up(N-threshold)
                : mul_up(b_hi,x)-b_lo-log_down(x);
        }
        IVec v{},z{},terms{};
        Int excess=0, alpha=4*N, sum=0, ent=0;
        J order{};
        int len=0, regular_mass=0;
        for (int i=0; i<n; ++i) if (((L^A)>>i)&1) regular_mass+=ns[i];
        for (int i=0; i<n; ++i) if ((L>>i)&1) {
            bool active = (A>>i)&1;
            Int mass=regular_mass-(active?0:ns[i]);
            alpha=std::min({alpha, floor_ratio(980*d[i],1000),
                            floor_ratio(Wide(d[i])*mass,72-ns[i])});
            v[i]=d[i]+(active?a_hi[i]:0);
            if (active) {
                z[i]=div_down(mul_down(a_lo[i],slope),v[i]);
                excess += mul_up(offset,offset>=0?a_hi[i]:a_lo[i]);
            } else {
                z[i]=y;
                excess += mul_up(mul_up(y,d[i]),threshold);
            }
            terms[i]=soft_up(z[i]);
            ent += terms[i];
            sum += z[i];
            int j=len++;
            while (j>0 && v[order[j-1]]>v[i]) {
                order[j]=order[j-1];
                --j;
            }
            order[j]=i;
        }
        Int other = ent;
        if (n==7) other += log_up(N-power_down(ent+sum));
        Int U = mul_up(alpha,other), V = B-mul_down(alpha,sum);
        if (n<7) V=std::max(U,V);
        for (int j=0;j<len;++j) {
            int i=order[j];
            Int w=v[i]-alpha;
            V = combine(U,V-mul_down(w,z[i]),w);
            U += mul_up(w,terms[i]);
        }
        return V+excess;
    }

    void check(int &hc, int &lc) {
        for (int H=0;H<=full;++H) if (canonical(H,full)) {
            ++hc;
            int L = full^H;
            Int base=0;
            for (int i=0;i<n;++i) if ((L>>i)&1) base+=d[i];
            Int margin=high(H,start-base);
            if (!L) {
                require(margin>=B,"no low vertices");
                continue;
            }
            for (int A=0;; A=(A-L)&L) {
                if (canonical(A,L)) {
                    ++lc;
                    trial::Search::Low helper(&trial,L,A);
                    double target=double(margin)/N-0.00005;
                    helper.fit(double(B)/N,1,target);
                    Int x=from_trial(helper.bestX,256),y=from_trial(helper.bestY,256);
                    Int bound=low(L,A,x,y);
                    if (bound > margin+base) {
                        std::fprintf(stderr,"n=%d H=%d A=%d gap=%.10f\n",n,H,A,
                            double(margin+base-bound)/N);
                        require(false,"low entropy");
                    }
                }
                if (A==L) break;
            }
        }
    }
};

struct Grid {
    int n, rows=0,high_count=0,low_count=0;
    void run(int pos,int rem,int lower,J js={}) {
        if (pos==n) {
            if (rem==0) {
                ++rows;
                Pattern p(n,js);
                p.check(high_count,low_count);
            }
            return;
        }
        int size=n-pos;
        for (int k=std::max(lower,rem-30*(size-1));k<=std::min(30,rem/size);++k) {
            js[pos]=k;
            run(pos+1,rem-k,k,js);
        }
    }
};
}

int main() {
    constexpr int totals[]={0,31,48,52,56,61,66,72};
    for (int n=2;n<=7;n++) {
        verify::Grid g{n};
        g.run(0,totals[n],totals[n]-totals[n-1]);
        std::printf("k=%d  patterns=%d  high=%d  low=%d\n",n,g.rows,g.high_count,g.low_count);
        std::fflush(stdout);
    }
}
