// Gray-code Glynn sum on the original 36 x 36 matrix, without any number-theory reduction.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <mutex>
#include <thread>
#include <vector>
using namespace std;constexpr int p=37,q=1369,n=36,phi=1332;
int power(int a,int b,int m){int x=1;for(;b;b/=2,a=a*a%m)if(b&1)x=x*a%m;return x;}
static int table[65536],eper[210000];static short mat[n][n];
void init(){int g=2;while(power(g,phi/2,q)==1||power(g,phi/3,q)==1||power(g,phi/37,q)==1)g++;
 int log[q]{};for(int i=0,x=1;i<phi;i++,x=x*g%q)log[x]=i;
 for(int i=0;i<65536;i++){int v=(i-32768+25*q)%q;table[i]=v%p?log[v]:v?65536+log[v/p]:131072;}
 for(int i=0;i<210000;i++)eper[i]=i>=131072?0:i>=65536?p*power(g,(i-65536)%phi,q)%q:power(g,i%phi,q);
 for(int j=0;j<n;j++)for(int i=0;i<n;i++){int a=power(i+1,j,q);mat[j][i]=a>q/2?a-q:a;}
}
int chunk(unsigned long long start,int k){
 unsigned long long gray=start^(start>>1);alignas(64) short sums[n];for(int i=0;i<n;i++){
 int x=mat[0][i];for(int j=1;j<n;j++)x+=(gray>>(j-1)&1)?-mat[j][i]:mat[j][i];sums[i]=x;}
 int64_t total=0;
 for(unsigned i=0;i<(1u<<k);i++){
  if(i){int j=__builtin_ctz(i),sg=(gray>>j&1)?2:-2;gray^=1ULL<<j;
   for(int a=0;a<n;a++)sums[a]+=sg*mat[j+1][a];}
  int a=0;for(int b=0;b<n;b++)a+=table[32768+sums[b]];
  if(a<131072)total+=(i&1?-1:1)*eper[a];
 }
 return (total%q+q)%q;
}
int main(int argc,char**argv){int k=argc>1?atoi(argv[1]):24,B=argc>2?atoi(argv[2]):(1<<(35-k)),t=argc>3?atoi(argv[3]):4;
 int start=argc>4?atoi(argv[4]):0;init();atomic<int> next(start);mutex lock;long long ans=0;vector<thread> pool;
 for(int i=0;i<t;i++)pool.emplace_back([&](){for(;;){int b=next++;if(b>=start+B)break;int a=chunk((uint64_t)b<<k,k);lock_guard<mutex> z(lock);ans+=a;cout<<b<<" "<<a<<"\n";if((b&31)==0)cout.flush();}});
 for(auto &a:pool)a.join();
 cerr<<"chunks "<<B<<" of "<<(1<<(35-k))<<"; signed sum "<<ans%q<<"; scaled residue "<<((ans%q)*power(power(2,35,q),phi-1,q))%q<<"\n";
}
