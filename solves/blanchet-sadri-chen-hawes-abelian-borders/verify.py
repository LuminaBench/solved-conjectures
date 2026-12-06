from collections import Counter,defaultdict
from pathlib import Path
from math import comb
import json
def minimal(bits,n,h):
 # Independent raw prefix and suffix counts. The two copies of the same
 # physical hole have independent completion choices in overlapping windows.
 ones=[0];holes=[0]
 for i in range(n):
  ones.append(ones[-1]+(0 if i==h else (bits>>i)&1));holes.append(holes[-1]+int(i==h))
 for k in range(1,n):
  p=ones[k];s=ones[n]-ones[n-k];hp=holes[k];hs=holes[n]-holes[n-k]
  if max(p,s)<=min(p+hp,s+hs):return k
 return n
def dyck(n):
 # height, preceding step, length of current up-run; counts paths and marked ascents
 d={(0,0,0):(1,0)}
 for _ in range(n):
  out={}
  for (height,last,run),(num,marks)in d.items():
   for step in (-1,0,1):
    if height+step<0 or (step==0 and height):continue
    k=(height+step,step,run+1 if step==1 else 0);a,b=out.get(k,(0,0))
    out[k]=(a+num,b+marks+(num if step!=1 and last==1 and run==1 else 0))
  d=out
 return sum(v[1]for k,v in d.items()if k[0]==0)
def raw(n):
 c=Counter()
 for hole in range(n):
  for s in range(1<<(n-1)):
   lo=s% (1<<hole);hi=s>>hole
   c[minimal(lo+(hi<<(hole+1)),n,hole)]+=1
 return c
def walks(m):
 # positive ordinary paired prefix, and prefixes after a left hole;
 # first pair is fixed (0,1), heights are difference minus one.
 b={0:1};a={}
 for _ in range(1,m):
  nb=defaultdict(int);na=defaultdict(int)
  for i,c in b.items():
   for d in (-1,0,0,1):
    if i+d>=1:nb[i+d]+=c
   for d in (-1,0):
    if i+d>=0:na[i+d]+=c
  for i,c in a.items():
   for d in (-1,0,0,1):
    if i+d>=0:na[i+d]+=c
  b,a=dict(nb),dict(na)
  assert all(a.get(h,0)==(h+1)*sum(x for j,x in b.items()if j>h)for h in range(m+1))
 return sum(a.values()),sum(b.values()),a.get(0,0)
def main():
 a=[dyck(n)for n in range(41)];ev={};states=[]
 assert minimal(4,3,1)==2 and all((word[0]+word[1])!=(word[1]+word[2]) for word in ([0,0,1],[0,1,1]))
 assert a[4]==5
 for m in range(1,20):
  q,b,l=walks(m);states.append((q,b,l));assert b==(1 if m==1 else comb(2*m-3,m-2)) and q==a[2*m-2]
  if m>=2:assert b==l
  assert a[2*m+1]==2*b+8*q
  if m>=2:assert 2*a[2*m-1]==4*q
 for n in range(3,16):
  f=raw(n);one=a[n]if n%2 else 2*a[n-1];assert f[n-1]==one
  if n>=5:assert f[n-2]==(2*a[n-2]if n%2 else 4*a[n-3])
  ev[n]=dict(raw_words=n*(1<<(n-1)),n_minus_1=f[n-1],n_minus_2=f[n-2],all_minima=dict(f))
 f18=raw(18);assert f18[17]==135728>2**17
 ev[18]=dict(raw_words=18*2**17,n_minus_1=f18[17],n_minus_2=f18[16],all_minima=dict(f18))
 print(json.dumps(dict(raw_words=sum(x['raw_words'] for x in ev.values()),counts=ev,walk_states=states,ascents=a,companion_upper_bound_control=f18[17],overlapping_hole_control='passed',marked_ascent_control='passed')))
if __name__=='__main__':main()
