#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <vector>
using namespace std;
int main(int argc,char**argv) {
  if(argc!=2) return 2;
  for(int n=5;n<=16;n++){
    vector<int> w(n); for(int i=0;i<n;i++)w[i]=i%3;
    int start=0,space=1,I=0;for(int i=n-1;i>=0;i--){space*=3;start=3*start+w[i];for(int j=0;j<i;j++)I+=w[j]<w[i];}
    int cap=(I+1)/2;
    vector<unsigned char> moves(space,255),depth(space,255);
    ifstream f(string(argv[1])+"/base-"+to_string(n)+".bin",ios::binary);
    if(!f) return 3;
    sort(w.begin(),w.end());int cnt=0;
    do{
      int code=0; for(auto d:w)code=3*code+d;
      int move=f.get();
      if((code==start && move!=254)||(code!=start && (move<0 || move>=2*(n-2)))) return 4;
      moves[code]=move;cnt++;
    }while(next_permutation(w.begin(),w.end()));
    if(f.get()!=EOF) return 5;
    depth[start]=0;int maxd=0;array<int,3> maxbudget{-1,-1,-1};int maxs=0;
    for(int v=0;v<space;v++)if(moves[v]!=255){
      vector<int> route;int cur=v;
      while(depth[cur]==255){
        if(moves[cur]==255 || route.size()>=size_t(cap)) return 6;
        route.push_back(cur); int i=moves[cur]/2,d=moves[cur]%2;
        vector<int> p(n);for(int j=0;j<n;j++){p[j]=cur%3;cur/=3;}
        rotate(p.begin()+i,p.begin()+i+(d?2:1),p.begin()+i+3);
        for(int j=n-1;j>=0;j--)cur=3*cur+p[j];
      }
      int total=depth[cur]+route.size();if(total>cap)return 7;
      maxd=max(total,maxd);for(auto y:route)depth[y]=total--;
      if(n==12){
        int a=v;array<int,3> last{};for(int j=1;j<=12;j++){last[a%3]=j;a/=3;}
        array<int,3> h{};int slope=0;for(int j=0;j<3;j++){h[j]=(13-last[j])/2;slope+=h[j];}
        maxs=max(maxs,slope);int cost=depth[v];for(int r=0;r<3;r++){maxbudget[r]=max(maxbudget[r],cost);cost+=h[r];}
      }
    }
    printf("n=%d checked=%d maximum=%d bound=%d\n",n,cnt,maxd,cap);
    if(n==12){printf("slope=%d intercepts=%d,%d,%d\n",maxs,maxbudget[0],maxbudget[1],maxbudget[2]);if(maxs>6||maxbudget[0]>15||maxbudget[1]>15||maxbudget[2]>17)return 8;}
  }
}
