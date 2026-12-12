// Local matroid checks for completing a two-interval matching.
// Compile with g++ -std=c++20 -O3. No input.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

namespace {
using Count = std::uint64_t;
using Three = std::array<int,3>;
constexpr int F=7, V=56, even=25, odd=38;

int low(int x) { return x & -x; }
int index_of(int x) { return std::countr_zero(unsigned(x)); }
int size_of(int x) { return std::popcount(unsigned(x)); }
bool has(int x, int i) { return (x>>i)&1; }
void require(bool ok) {
    if (!ok) throw std::runtime_error("Unresolved case");
}

std::vector<int> triples;
int bit[64];       // one bit for a triple of the six residual labels
std::vector<int> bases, matchings;
using Pair = std::array<int,2>;
struct State {
    Pair matroid;   // both tests apply to the first side
    Pair allowed;   // retained matching sets
    Pair color;     // one bit in each set
};
std::vector<State> states;

std::vector<int> list_matroids() {
    for (int t=0; t<64; ++t) if (size_of(t)==3) {
        bit[t]=1<<triples.size();
        triples.push_back(t);
    }
    // For every proposed basis X and x in X, the labels that cannot
    // replace x in X must contain no basis.
    int contained[64]{};
    for (int s=0; s<64; ++s)
        for (int t:triples) if ((s&t)==t) contained[s] |= bit[t];
    std::vector<int> out;
    for (int m=0; m<(1<<20); ++m) if ((m&bit[F]) && (m&bit[V])) {
        bool ok=true;
        for (int z=m; z && ok; z-=low(z)) {
            int x=triples[index_of(z)];
            for (int i=x; i; i-=low(i)) {
                int t=x^low(i), blocked=63;
                for (int a=63^t; a; a-=low(a))
                    if (bit[t|low(a)] & m) blocked ^= low(a);
                if (contained[blocked] & m) ok=false;
            }
        }
        if (ok) out.push_back(m);
    }
    return out;
}

int matching_set(int m) {
    Three p{0,1,2};
    int out=0, j=0;
    do {
        int required=0;
        for (int i=0; i<3; ++i) {
            int cell=(1<<i) | (8<<p[i]);
            required |= bit[F^cell] | bit[V^cell];
        }
        if ((required&m)==required) out |= 1<<j;
        ++j;
    } while (std::next_permutation(p.begin(),p.end()));
    return out;
}

bool serial_three(int common) {
    for (int i=1; i<=4; i*=2) for (int j=8; j<=32; j*=2)
        if (common & bit[F^i^j])
            for (int a=F^i; a; a-=low(a))
                for (int b=V^j; b; b-=low(b))
                    if (common & bit[V^low(a)^low(b)]) return true;
    return false;
}

int retain(int a, int b) {
    if ((a&even) && (a&odd) && size_of(b)==1)
        return a & ((b&even) ? odd : even);
    return a;
}

int choose(int a) { return low((a&even) ? (a&even) : a); }

void list_states() {
    auto all=list_matroids();
    std::map<int,int> id;
    for (int a:all) for (int b:all)
        if (!serial_three(a&b)) id[a]=id[b]=0;
    for (auto& [a,i]:id) {
        i=int(bases.size());
        bases.push_back(a);
        int m=matching_set(a);
        require(size_of(m)==1 || size_of(m)==2);
        matchings.push_back(m);
    }
    for (int i=0; i<int(bases.size()); ++i)
        for (int j=0; j<int(bases.size()); ++j)
            if (!serial_three(bases[i]&bases[j])) {
                int a=matchings[i], b=matchings[j];
                require(!(a&b));
                int x=retain(a,b), y=retain(b,a);
                states.push_back({{i,j},{x,y},{choose(x),choose(y)}});
            }
    std::cout << "rank-three matroids " << all.size() << ", used "
              << bases.size() << ", nonserial pairs " << states.size() << '\n';
}

// A rank-four restriction N on the six labels permits only rank-three
// quotients on contracting markers. Enumerate N by the parallel
// classes of its rank-two dual, using 0 for loops.
using RankTable = std::array<int,64>;

bool quotient_of(const RankTable& p, const RankTable& n) {
    for (int s=0; s<64; ++s)
        for (int z=63^s; z; z-=low(z)) {
            int t=s|low(z);
            if (p[t]>p[s] && n[t]==n[s]) return false;
        }
    return true;
}

void residual_four(const std::vector<RankTable>& rank, const std::vector<int>& dual) {
    int total=0, nonempty=0, incidences=0;
    std::array<int,6> label{};
    auto visit=[&](auto&& self,int i,int largest)->void {
        if (i<6) {
            for (int j=0; j<=largest+1; ++j) {
                label[i]=j;
                self(self,i+1,std::max(largest,j));
            }
            return;
        }
        RankTable n;
        for (int s=0; s<64; ++s) {
            int classes=0;
            for (int z=63^s; z; z-=low(z))
                classes |= 1<<label[index_of(z)];
            n[s]=size_of(s)-2+std::min(2,size_of(classes&~1));
        }
        if (n[F]!=3 || n[V]!=3) return;
        ++total;
        std::vector<bool> allowed;
        for (const auto& p:rank) allowed.push_back(quotient_of(p,n));
        int common=63,count=0;
        for (const auto& s:states) {
            auto [a,b]=s.matroid;
            if (!allowed[a] || !allowed[dual[b]]) continue;
            ++count;
            common &= s.allowed[0] | s.allowed[1];
        }
        require(common!=0);
        nonempty += int(count>0);
        incidences += count;
    };
    visit(visit,0,0);
    std::cout << "rank-four restrictions " << total << ", nonempty "
              << nonempty << ", incidences " << incidences << '\n';
}

// Reduce the starting state of a square or cube by independent
// permutations of F and V. These checks use allowed sets, not colors.
std::vector<int> representatives() {
    std::map<int,int> id;
    int m=int(bases.size());
    for (int i=0; i<m; ++i) id[bases[i]]=i;
    std::vector<bool> keep(states.size(),true);
    Three a{1,2,4}, b{8,16,32};
    do {
        do {
            int rename[64]{};
            for (int t:triples) for (int i=0; i<3; ++i) {
                if (has(t,i)) rename[t] |= a[i];
                if (has(t,i+3)) rename[t] |= b[i];
            }
            std::vector<int> perm(m);
            for (int i=0; i<m; ++i) {
                int u=0;
                for (int t:triples)
                    if (bases[i]&bit[t]) u |= bit[rename[t]];
                perm[i]=id.at(u);
            }
            for (int i=0; i<int(states.size()); ++i) {
                auto s=states[i].matroid;
                if (Pair{perm[s[0]],perm[s[1]]}<s) keep[i]=false;
            }
        } while (std::next_permutation(b.begin(),b.end()));
    } while (std::next_permutation(a.begin(),a.end()));
    std::vector<int> out;
    for (int i=0; i<int(states.size()); ++i) if (keep[i]) out.push_back(i);
    return out;
}

// A three-term relation involves six basis indicators, with products
// 01, 23, 45. Encode unknown by 0, nonbasis by 1, basis by 2, each in
// two bits. Infer everything common to all admissible completions.
int implied[4096], branch[4096];
void relation_table() {
    for (int h=0; h<4096; ++h) {
        int always=63, sometimes=0;
        bool found=false;
        for (int mask=0; mask<64; ++mask) {
            if (int((mask&3)==3)+int((mask&12)==12)+int((mask&48)==48)==1)
                continue;
            bool fits=true;
            for (int i=0; i<6; ++i) {
                int known=(h>>(2*i))&3;
                if (known && known!=1+int(has(mask,i))) fits=false;
            }
            if (fits) {
                found=true;
                always &= mask;
                sometimes |= mask;
            }
        }
        if (!found) {
            implied[h]=-1;
            continue;
        }
        for (int i=0; i<6; ++i) if (!((h>>(2*i))&3)) {
            if (has(always,i)) implied[h] |= 2<<(2*i);
            if (!has(sometimes,i)) implied[h] |= 1<<(2*i);
        }
        // Optional split for a square. One product is already true
        // and the other two have not yet been decided.
        int yes=0, possible=0, index=0;
        for (int j=0; j<6; j+=2) {
            int pair=(h>>(2*j))&15;
            if (pair==10) ++yes;
            else if (!(pair&5)) {
                ++possible;
                index=(pair&3) ? j+1 : j;
            }
        }
        if (yes==1 && possible==2) branch[h]=index+1;
    }
}

template<int K> struct Check {
    static constexpr int N=6+2*K, Total=1<<N, Full=(1<<K)-1;
    using Key = std::array<int,Full+1>;
    using Relation = std::array<int,6>;
    struct Data {
        std::array<unsigned char,Total> status{};
        bool valid=true;
    };
    std::vector<Relation> relations;
    std::vector<int> next[Total];
    std::map<Key,Data> cache;
    Count splits=0;

    // First the six residual labels, then the K markers from A, then B.
    static int fixed(int s) { return ((Full^s)<<6) | (s<<(6+K)); }
    static constexpr int initial=F | (Full<<6);
    static constexpr int final=V | (Full<<(6+K));

    void initialize() {
        for (int f=0; f<Total; ++f) {
            if (size_of(f)==K+1) {
                for (int g=(Total-1)^f; g; g-=low(g))
                    for (int h=g^low(g); h; h-=low(h))
                        for (int i=h^low(h); i; i-=low(i))
                            for (int j=i^low(i); j; j-=low(j)) {
                                int a=low(g),b=low(h),c=low(i),d=low(j);
                                relations.push_back({f|a|b,f|c|d,f|a|c,
                                                     f|b|d,f|a|d,f|b|c});
                            }
            }
            if (size_of(f)==K+3)
                for (int i=initial&f; i; i-=low(i))
                    for (int j=final&~f; j; j-=low(j))
                        next[f].push_back(f^low(i)^low(j));
        }
    }

    static int code(const Data& d, const Relation& r) {
        int h=0;
        for (int i=0; i<6; ++i) h |= int(d.status[r[i]])<<(2*i);
        return h;
    }

    bool propagate(Data& d) const {
        bool changed=true;
        while (changed) {
            changed=false;
            for (const auto& r:relations) {
                int p=implied[code(d,r)];
                if (p<0) return false;
                if (p) {
                    changed=true;
                    for (int i=0; i<6; ++i) d.status[r[i]] |= (p>>(2*i))&3;
                }
            }
        }
        return true;
    }

    const Data& projection(const Key& key) {
        auto [it,inserted]=cache.try_emplace(key);
        Data& d=it->second;
        if (inserted) {
            for (int s=0; s<=Full; ++s) if (key[s]>=0)
                for (int t:triples)
                    d.status[fixed(s)|t]=1+int(bool(bases[key[s]]&bit[t]));
            d.valid=propagate(d);
        }
        return d;
    }

    bool path(const Data& a, const Data& b) const {
        bool seen[Total]{};
        int q[Total]{initial}, n=1;
        for (int i=0; i<n; ++i)
            for (int h:next[q[i]])
                if (!seen[h] && a.status[h]==2 && b.status[h]==2) {
                    if (h==final) return true;
                    seen[h]=true;
                    q[n++]=h;
                }
        return false;
    }

    int choice(const Data& a) const {
        for (const auto& r:relations) {
            int j=branch[code(a,r)];
            if (j) return r[j-1];
        }
        return -1;
    }

    // Return false only when a contradiction or a path is proved.
    bool unresolved(const Data& a, const Data& b, bool split) {
        if (!a.valid || !b.valid || path(a,b)) return false;
        if (!split) return true;
        int i=choice(a);
        if (i<0) return choice(b)<0 || unresolved(b,a,true);
        ++splits;
        for (int value:{1,2}) {
            Data c=a;
            c.status[i]=value;
            c.valid=propagate(c);
            if (unresolved(c,b,true)) return true;
        }
        return false;
    }

    bool possible(const Key& vertices, bool split=false) {
        Key a,b;
        for (int s=0; s<=Full; ++s) {
            // A negative index leaves the whole vertex unspecified.
            if (vertices[s]<0) { a[s]=b[s]=-1; continue; }
            a[s]=states[vertices[s]].matroid[0];
            b[s]=states[vertices[s]].matroid[1];
        }
        const Data& x=projection(a);
        return x.valid && unresolved(x,projection(b),split);
    }
};

Check<1> edges;
Check<2> squares;
Check<3> cubes;
std::vector<std::vector<int>> out, in;

bool separate(int i, int j) {
    auto a=states[i].allowed, b=states[j].allowed;
    return !(a[0]&b[1]) && !(a[1]&b[0]);
}

bool opposite(int i, int j) {
    auto a=states[i].allowed, b=states[j].allowed;
    return (a[0]&b[1]) && (a[1]&b[0]);
}

bool same_parity(int i, int j) { return bool(i&even)==bool(j&even); }

void edge_check() {
    int n=int(states.size());
    out.resize(n);
    in.resize(n);
    Count kept=0;
    std::vector<int> changes(n);
    for (int i=0; i<n; ++i) for (int j=0; j<n; ++j) {
        if (!edges.possible({i,j})) continue;
        ++kept;
        out[i].push_back(j);
        in[j].push_back(i);
        require(separate(i,j));
        auto [x,y]=states[i].color;
        auto [a,b]=states[j].color;
        if (x!=a && y!=b)
            require(!same_parity(x,a) && !same_parity(y,b));
        if (!same_parity(x,y) && same_parity(x,a) && same_parity(y,b)) {
            int changed=int(x!=a)+2*int(y!=b);
            changes[i] |= changed;
            changes[j] |= changed;
        }
    }
    for (int mask:changes) require(mask!=3);
    std::cout << "possible ordered edges " << kept << '\n';
}

// The retained nonserial states and edges compatible with a circuit
// and, optionally, a cocircuit on the residual labels.
struct Residual {
    std::vector<int> dual, tau;
    std::vector<RankTable> rank;
    int n=int(states.size());

    Residual() {
        std::map<int,int> id;
        rank.resize(bases.size());
        for (int i=0; i<int(bases.size()); ++i) {
            id[bases[i]]=i;
            for (int s=0; s<64; ++s)
                for (int t:triples) if (bases[i]&bit[t])
                    rank[i][s]=std::max(rank[i][s],size_of(s&t));
        }
        for (int m:bases) {
            int b=0;
            for (int t:triples) if (m&bit[t]) b |= bit[63^t];
            dual.push_back(id.at(b));
        }
        std::map<Pair,int> lookup;
        for (int i=0; i<n; ++i) lookup[states[i].matroid]=i;
        for (const auto& state:states) {
            auto [a,b]=state.matroid;
            tau.push_back(lookup.at({dual[b],dual[a]}));
        }
    }

    bool permits(int m,int c) const {
        for (int e=c; e; e-=low(e))
            if (rank[m][c^low(e)]!=rank[m][c]) return false;
        return true;
    }

    std::vector<int> compatible(int c,int d=0) const {
        std::vector<int> good;
        for (int i=0; i<n; ++i) {
            auto [a,b]=states[i].matroid;
            if (permits(a,c) && permits(dual[b],c) &&
                permits(b,d) && permits(dual[a],d)) good.push_back(i);
        }
        return good;
    }

    void disconnected(int c,int d=0) const {
        std::vector<int> comp(n,-1);
        for (int i:compatible(c,d)) comp[i]=0;
        for (int i=0; i<n; ++i) if (!comp[i]) {
            std::vector<int> q{i};
            comp[i]=i+1;
            for (int j=0; j<int(q.size()); ++j)
                for (const auto& list:{&out[q[j]],&in[q[j]]})
                    for (int k:*list) if (!comp[k]) {
                        q.push_back(k);
                        comp[k]=i+1;
                    }
            for (int k:q) require(comp[tau[k]]!=i+1);
        }
    }

    // Linear equations in edge values. Bit 0 is the constant term.
    void weights(int c) const {
        auto good=compatible(c);
        std::vector<bool> valid(n);
        for (int i:good) valid[i]=true;
        std::map<Pair,int> var;
        for (int i:good) for (int j:out[i]) if (valid[j]) {
            int v=int(var.size())+1;
            var[{i,j}]=v;
        }
        using Row = std::bitset<5000>;
        require(var.size()<Row{}.size());
        std::vector<Row> basis(var.size()+1);
        int pivots=0;
        auto reduce=[&](Row row) {
            for (int i=int(var.size()); i>0; --i) if (row[i]) {
                if (basis[i][i]) row ^= basis[i];
                else {
                    basis[i]=row;
                    ++pivots;
                    return;
                }
            }
            require(!row[0]);
        };
        for (const auto& [e,v]:var) {
            auto [i,j]=e;
            Row row;
            row[0]=(i<tau[i])!=(j<tau[j]);
            row.flip(v).flip(var.at({tau[j],tau[i]}));
            reduce(row);
        }
        int walks=0;
        for (int i:good) {
            std::vector<int> first(n,-1);
            for (int j:out[i]) if (valid[j])
                for (int k:out[j]) if (valid[k] && separate(i,k)) {
                    ++walks;
                    int h=first[k];
                    if (h<0) { first[k]=j; continue; }
                    Row row;
                    for (int m:{h,j})
                        row.flip(var.at({i,m})).flip(var.at({m,k}));
                    reduce(row);
                }
        }
        std::cout << "circuit " << c << ", states " << good.size()
                  << ", edges " << var.size() << ", walks " << walks
                  << ", pivots " << pivots << '\n';
    }
};

void residual_circuits(const Residual& r) {
    for (int c:{9,11,15}) r.disconnected(c);
    for (int d=1; d<64; ++d) if ((d&F) && (d&V) && size_of(d)<=5)
        r.disconnected(27,d);
    for (int e:{1,2,4}) r.disconnected(31,63^e);
    r.weights(27);
    r.weights(31);
}

void square_check(const std::vector<int>& starts) {
    int n=int(states.size());
    Count tried=0;
    for (int i:starts) {
        std::vector<std::vector<int>> middle(n);
        for (int a:out[i]) for (int j:out[a])
            if (states[i].allowed[0] & states[j].allowed[1])
                middle[j].push_back(a);
        for (int j=0; j<n; ++j)
            for (int a:middle[j]) for (int b:middle[j]) if (a<=b) {
                ++tried;
                require(!squares.possible({i,a,b,j},true));
            }
    }
    std::cout << "squares " << tried << ", splits " << squares.splits << '\n';
}

// A three-marker interval need only supply two adjacent squares.
// The main chain uses marker pairs 1,2,3 in order. The other
// corners of the lower and upper squares are x and y, respectively.
void cube_check(const std::vector<int>& starts) {
    Count tried=0;
    for (int start:starts)
        for (int top=0; top<int(states.size()); ++top) if (opposite(start,top)) {
            std::vector<Pair> edgeset;
            for (int l:out[start]) if (separate(l,top))
                for (int u:in[top]) if (separate(start,u))
                    if (std::binary_search(out[l].begin(),out[l].end(),u))
                        edgeset.push_back({l,u});
            for (auto [l,u]:edgeset)
                for (auto [x,v]:edgeset)
                    if (v==u && squares.possible({start,l,x,u}))
                        for (auto [z,y]:edgeset)
                            if (z==l && squares.possible({l,u,y,top})) {
                                ++tried;
                                require(!cubes.possible({start,l,x,u,-1,y,-1,top}));
                            }
        }
    std::cout << "adjacent square pairs " << tried << '\n';
}

// For opposite endpoint pairs (p,q),(q,p) of the same parity, some
// side and some opposite-parity anchor must have no jump pattern.
void jump_check() {
    Count both=0, chains=0;
    int n=int(states.size());
    std::vector<bool> pred(n);
    for (int start=0; start<n; ++start) {
        auto [p,q]=states[start].color;
        if (!same_parity(p,q)) continue;
        int third=((p&even) ? even : odd)^p^q, other=(p&even) ? odd : even;
        auto jump=[&](int i, int x, int y) {
            auto [a,b]=states[i].color;
            return int(a==third && b==y) + 2*int(a==x && b==third);
        };
        for (int top=0; top<n; ++top) if (states[top].color==Pair{q,p}) {
            int possible=0;
            for (int i:out[start]) possible |= jump(i,p,q);
            for (int i:in[top]) possible |= jump(i,q,p);
            if (possible!=3) continue;
            ++both;
            int first=0, second=0;
            for (int z:in[top]) pred[z]=!opposite(start,z);
            for (int x:out[start]) if (!opposite(x,top))
                for (int m:out[x]) if (separate(start,m) && separate(m,top))
                    for (int z:out[m]) if (pred[z] && separate(x,z)) {
                        ++chains;
                        int hit=jump(x,p,q) | jump(z,q,p);
                        if (hit&1) first |= states[m].color[1];
                        if (hit&2) second |= states[m].color[0];
                    }
            for (int z:in[top]) pred[z]=false;
            require((first&other)!=other || (second&other)!=other);
        }
    }
    std::cout << "endpoints permitting both jumps " << both
              << ", candidate chains " << chains << '\n';
}
} // namespace

int main() {
    list_states();
    Residual residual;
    residual_four(residual.rank,residual.dual);
    relation_table();
    edges.initialize();
    squares.initialize();
    cubes.initialize();
    auto starts=representatives();
    edge_check();
    residual_circuits(residual);
    square_check(starts);
    cube_check(starts);
    jump_check();
}
