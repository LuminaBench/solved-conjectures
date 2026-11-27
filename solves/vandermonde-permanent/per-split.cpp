// First-order lift to p^2 and a paired-sign Fourier minor (Glynn identity).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
int power(long long a,int b,int m){
 long long v=1;for(;b;b/=2,a=a*a%m)if(b&1)v=v*a%m;return int(v);
}
int primitive(int p){for(int x=2;x<p;x++){int y=1,n=0;do{y=y*x%p;n++;}while(y!=1);if(n==p-1)return x;}return 0;}
struct Fourier {
 int p,h,m,g,rows,terms,zeroLog;
 alignas(64) short weights[24][24]{},logs[18000]{};
 alignas(64) short values[24]{};
 vector<int> exps,acc;
 Fourier(int prime,int par):p(prime),h(p-1),m(h/2),g(primitive(p)),terms(m-1),acc(1<<terms){
  assert(terms<=23);
  for(int i=1;i<h;i++)if(i%2==par)exps.push_back(i);
  rows=exps.size();zeroLog=4096;
  int powlog[100]{};powlog[0]=zeroLog;
  for(int j=0;j<h;j++)powlog[power(g,j,p)]=j;
  for(int n=0;n<18000;n++)logs[n]=powlog[(n-8192+9000*p)%p];
  for(int i=0;i<rows;i++){
   values[i]=par?-1:1;
   for(int j=1;j<m;j++)weights[j-1][i]=2*power(g,j*exps[i],p);
  }
 }
 void calc(int pos,int mask){
  if(pos==terms){
   int sum=0;for(int i=0;i<rows;i++)sum+=logs[8192+values[i]];
   if(sum<zeroLog){static int old=0;static vector<int> table;if(old!=p){old=p;table.resize(2000);for(int i=0;i<(int)table.size();i++)table[i]=power(g,i,p);}acc[mask]+=table[sum];}
   return;
  }
  calc(pos+1,mask);
  for(int i=0;i<rows;i++)values[i]+=weights[pos][i];
  calc(pos+1,mask|1<<pos);
  for(int i=0;i<rows;i++)values[i]-=2*weights[pos][i];
  calc(pos+1,mask|1<<pos);
  for(int i=0;i<rows;i++)values[i]+=weights[pos][i];
 }
};
int minor(int p){
 Fourier even(p,0),odd(p,1);even.calc(0,0);odd.calc(0,0);
 int mask=even.acc.size()-1;long long total=0;
 for(int i=0;i<=mask;i++){
  int o=mask^i;
  total+=(__builtin_popcount(o)%2?-1:1)*((long long)(even.acc[i]%p)*(odd.acc[o]%p));
 }
 return int((total%p+p)*power(power(2,p-3,p),p-2,p)%p);
}
int main(int argc,char**argv){for(int i=1;i<argc;i++){
 int p=atoi(argv[i]);int h=p-1,s=0;
 for(int x=1;x<p;x++)s=(s+power(x,h/2,p)*((power(x,h,p*p)-1)/p))%p;
 int M=minor(p),ans=(p*(h/2)*((s*M)%p))%(p*p);
 cout<<p<<" minor "<<M<<" character "<<s<<" permanent modulo p^2 "<<ans<<endl;
}}
