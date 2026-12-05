#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;using U=unsigned;using V=vector<int>;
int pc(U x){return __builtin_popcount(x);} U mask(int n){return (1u<<n)-1;}
U rot(U v,int n){return ((v<<1)&mask(n))|(v>>(n-1));}
struct Solver {
 V lens;int m;array<int,23> ix,ix2;array<U,23> nextbit,prevbit;
 set<V> strip;vector<U> rows;long long starts=0,neighbors=0,cycles=0;
 Solver(V v):lens(v),m((int)v.size()){int o=0;for(int l:v){for(int i=0;i<l;i++){nextbit[o+i]=1u<<(o+(i+1)%l);prevbit[o+i]=1u<<(o+(i+l-1)%l);}o+=l;}}
 U shift(U x,bool right){U out=0;while(x){int i=__builtin_ctz(x);x&=x-1;out|=right?nextbit[i]:prevbit[i];}return out;}
 bool canonical(U w){int line=lens==V{3,3,3,3,3,3,5}?18:lens==V{3,3,3,3,3,4,4}?15:lens==V{3,3,3,3,3,8}?15:lens==V{3,3,3,3,5,6}?12:lens==V{3,3,3,4,4,6}?9:lens==V{3,3,3,5,9}?9:lens==V{3,3,3,6,8}?15:lens==V{3,3,4,4,9}?6:lens==V{3,3,5,6,6}?6:lens==V{3,3,5,12}?6:lens==V{3,3,8,9}?6:lens==V{3,4,4,6,6}?3:lens==V{3,4,4,12}?3:lens==V{3,6,6,8}?15:lens==V{3,8,12}?3:lens==V{6,8,9}?6:0;if(!(w&(1u<<line)))return false;int off=0;for(int n:lens){U a=(w>>off)&mask(n);if(a&&!(a&1))return false;off+=n;}return true;}
 bool step(U p,U c,U &out){U r=shift(c,true),l=shift(c,false),meet=r&l,all=r|l;if((meet&~p)||(p&~all))return false;out=meet|(all^p);return true;}
 void series(U a,U b){rows={a,b};for(int d=2;d<=23;d++){U c;if(!step(rows[d-2],rows[d-1],c))return;
   if(c==a){U nb;if(d<3||!step(rows[d-1],a,nb)||nb!=b)return;
    for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)if(pc(rows[i]&rows[j])!=int(j-i!=1&&j-i!=d-1))return;
    V v{d};int o=0;for(int n:lens){int sum=0;for(U q:rows)sum+=pc((q>>o)&mask(n));v.push_back(sum);o+=n;}strip.insert(v);cycles++;if(lens.size()==1){cerr<<"C "<<a<<" "<<b<<" "<<d<<"\n";}return;
   }
   if(c&rows[d-1]||pc(c)!=5||pc(c&a)>1)return;
   for(int j=1;j<d-1;j++)if(pc(c&rows[j])!=1)return;
   rows.push_back(c);
 }}
 void one(U a){if(!canonical(a))return;U r=shift(a,true),l=shift(a,false);if(a&r)return;U d=r&l,u=r^l;if(pc(d)>1)return;starts++;for(U v=u;;v=(v-1)&u){U b=d|v;if(pc(b)==5){neighbors++;series(a,b);}if(v==0)break;}}
 void comb(int pos,int left,U s){if(!left){one(s);return;}for(int i=pos;i<=23-left;i++)comb(i+1,left-1,s|(1u<<i));}
 int solutions=0;
 void assign(const vector<V>&options,int n,int left,V &col){if(left==0){bool ok=true;for(int j=0;j<m;j++)ok&=col[j]==5*lens[j];if(ok)solutions++;return;}for(int i=n;i<(int)options.size();i++){auto &v=options[i];if(v[0]>left)continue;bool good=true;for(int j=0;j<m;j++){col[j]+=v[j+1];if(col[j]>5*lens[j])good=false;}if(good)assign(options,i,left-v[0],col);for(int j=0;j<m;j++)col[j]-=v[j+1];}}
 void run(){comb(0,5,0);vector<V>opts(strip.begin(),strip.end());V col(m);assign(opts,0,23,col);for(int x:lens)cout<<x<<",";cout<<" "<<starts<<" "<<neighbors<<" "<<cycles<<" "<<strip.size()<<" "<<solutions;if(solutions)for(auto v:opts){cout<<" [";for(auto x:v)cout<<x<<",";cout<<"]";}cout<<"\n";}
};V parts;void par(int n,int lo){if(n==0){Solver(parts).run();return;}for(int i=lo;i<=n;i++){parts.push_back(i);par(n-i,i);parts.pop_back();}}int main(){par(23,3);}
