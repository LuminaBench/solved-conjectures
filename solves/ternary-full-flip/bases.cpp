#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
int main(int argc,char**argv) {
  assert(argc==2);
  for(int n=5;n<=16;n++){
    int power[18]={1},start=0;
    for(int i=0;i<n;i++){power[i+1]=3*power[i]; start+=power[i]*(i%3);}
    vector<unsigned char> dist(power[n],255),parent(power[n],255);
    vector<int> q{start};dist[start]=0;parent[start]=254;
    int ecc=0;
    int delta[27][2];
    for(int t=0;t<27;t++){
      int a=t%3,b=t/3%3,c=t/9;
      delta[t][0]=b+3*c+9*a-t; delta[t][1]=c+3*a+9*b-t;
    }
    for(size_t j=0;j<q.size();j++){
      int w=q[j],v=w;
      for(int i=0;i+2<n;i++,v/=3){
        for(int d=0;d<2;d++){
          int u=w+power[i]*delta[v%27][d];
          if(dist[u]!=255)continue;
          parent[u]=2*i+1-d; dist[u]=1+dist[w];ecc=max(ecc,int(dist[u]));q.push_back(u);
        }
      }
    }
    string name=string(argv[1])+"/base-"+to_string(n)+".bin";
    FILE* f=fopen(name.c_str(),"wb"); assert(f);
    for(int w=0;w<power[n];w++) if(parent[w]!=255)fputc(parent[w],f);
    assert(!ferror(f));fclose(f);
    int inv=0;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)inv+=(j%3<i%3);
    assert(ecc==(inv+1)/2);
    printf("n=%d coverage=%zu eccentricity=%d\n",n,q.size(),ecc);fflush(stdout);
  }
}
