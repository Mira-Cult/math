#include <vector>
#include <iostream>
#include <bit>
#include <cassert>
#include <array>
using namespace std;
int main(){constexpr unsigned M=18,N=1u<<M;vector<vector<unsigned>>t(N);auto eval=[&](unsigned a,unsigned b){if(a==0)return b&(N-1);return t[a][b%t[a].size()];};size_t total=0;for(unsigned a=N-1;a;a--){auto &r=t[a];r.push_back(0);unsigned y=(a+1)&(N-1);while(y){assert(y>a);r.push_back(y);y=eval(y,(a+1)&(N-1));}assert(has_single_bit(r.size()));total+=r.size();}
auto J=[&](unsigned a,unsigned i){if(i>=M)return M;unsigned z=eval(a,1u<<i);return z?unsigned(countr_zero(z)):M;};using P=pair<unsigned,unsigned>;auto compare=[&](P p,P q){auto [a,i]=p;auto [b,j]=q;unsigned x=eval(a,b),u=J(x,i),v=J(a,j),l=J(eval(1u<<i,x),i),r=J(1u<<i,v);return array<unsigned,4>{l,r,u,v};};auto show=[&](P p,P q){auto z=compare(p,q);cout<<"("<<p.first<<","<<p.second<<") vs ("<<q.first<<","<<q.second<<"): ";for(auto x:z)cout<<x<<" ";cout<<"\n";};auto sign=[&](P p,P q){auto z=compare(p,q);if(z[0]==M&&z[1]==M)return 2;return z[0]<z[1]?-1:z[0]>z[1]?1:0;};cout<<"rows="<<total<<"\n";for(unsigned i=0;i<3;i++)for(unsigned a=0;a<(1u<<i);a++){int found=0;for(unsigned j=0;j<3;j++)if(sign({a,i},{0,j})!=2&&sign({a,i},{0,j})<=0&&sign({0,j},{a,i})!=2&&sign({0,j},{a,i})<=0){found++;cout<<"("<<a<<","<<i<<") = gamma"<<j<<"\n";}assert(found==1);}for(P p: {P{1,3},P{2,3}}){show({0,1},p);show(p,{0,1});show(p,{0,2});show({0,2},p);}show({1,3},{2,3});show({2,3},{1,3});}
