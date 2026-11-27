// Direct arithmetic in Z/(p^2). No Fourier minor or Fermat quotient is used.
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
int modpow(int a,int b,int m){int v=1;while(b){if(b%2)v=1LL*v*a%m;a=1LL*a*a%m;b/=2;}return v;}
struct Group{
 int p,m,mod,c,root=0,unit=1,phi;
 vector<int> rows,acc,logs,exp;
 int val[24]{},a[24][24]{};
 Group(int pr,int chir):p(pr),m(p/2),mod(p*p),c(chir),phi(p*(p-1)){
  // Primitive unit modulo p squared. This table is only a product optimization.
  for(int g=2;!root;g++){
   if(g%p==0)continue;int v=g,o=1;while(v!=1){v=v*g%mod;o++;}if(o==phi)root=g;
  }
  logs.assign(2*30*mod+1,0);exp.resize(phi);vector<int> index(mod);
  int v=1;for(int k=0;k<phi;k++){index[v]=k;exp[k]=v;v=v*root%mod;}
  for(int i=-30*mod;i<=30*mod;i++){int x=(i%mod+mod)%mod;
   logs[i+30*mod]=x%p?index[x]:x?65536+index[x/p]:2*65536;
  }
  for(int x=1;x<p;x++)if(modpow(x,m,p)==(c==1?1:p-1)){
   rows.push_back(x);unit=1LL*unit*((1+c*modpow(x,m,mod)+mod)%mod)%mod;
  }
  assert((int)rows.size()==m&&m<=24);
  for(int j=0;j<m;j++)for(int i=0;i<m;i++)a[j][i]=modpow(rows[i],j,mod);
  acc.resize(1u<<m);
 }
 void collect(int k,unsigned mask){
  if(k==m){
   if(!mask)return;
   int sum=0;for(int i=0;i<m;i++)sum+=logs[val[i]+30*mod];
   if(sum>=2*65536)return;
   int t=sum>=65536?p*exp[(sum-65536)%phi]%mod:exp[sum%phi];
   acc[mask]+=2*t;return;
  }
  collect(k+1,mask);
  for(int i=0;i<m;i++)val[i]+=a[k][i];
  collect(k+1,mask|1u<<k);
  if(mask){
   for(int i=0;i<m;i++)val[i]-=2*a[k][i];
   collect(k+1,mask|1u<<k);
   for(int i=0;i<m;i++)val[i]+=a[k][i];
  }else for(int i=0;i<m;i++)val[i]-=a[k][i];
 }
};
int main(int argc,char**argv){for(int t=1;t<argc;t++){
 int p=atoi(argv[t]),m=p/2,mod=p*p;assert(m%2==0);
 Group plus(p,1),minus(p,-1);plus.collect(0,0);minus.collect(0,0);
 int all=(1u<<m)-1;long long total=0;
 for(int S=0;S<=all;S++){int T=all^S;total+=(__builtin_popcount(T)%2?-1:1)*((long long)(plus.acc[S]%mod)*(minus.acc[T]%mod));}
 int factor=modpow(modpow(2,p-1,mod),p*(p-1)-1,mod);
 int res=(total%mod+mod)%mod*factor%mod*plus.unit%mod*minus.unit%mod;
 cout<<p<<" mod "<<mod<<" residue "<<res<<" row factors "<<plus.unit<<" "<<minus.unit<<endl;
}}
