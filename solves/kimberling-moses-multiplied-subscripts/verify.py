"""Independently check universal arithmetic branches and raw complementary sequences."""
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
sys.dont_write_bytecode=True

class Polynomial:
    def __init__(self, terms=0):
        self.terms = {(0, 0, 0, 0): terms} if isinstance(terms, int) else dict(terms)
        self.terms = {e:c for e,c in self.terms.items() if c}
    def __add__(self, other):
        if not isinstance(other, Polynomial): other=Polynomial(other)
        out=Counter(self.terms); out.update(other.terms)
        return Polynomial(out)
    __radd__=__add__
    def __neg__(self):
        return Polynomial({e:-c for e,c in self.terms.items()})
    def __sub__(self, other): return self + (-other)
    def __rsub__(self, other): return -self + other
    def __mul__(self, other):
        if not isinstance(other, Polynomial): other=Polynomial(other)
        out=Counter()
        for e,a in self.terms.items():
            for f,b in other.terms.items():
                out[tuple(x+y for x,y in zip(e,f))]+=a*b
        return Polynomial(out)
    __rmul__=__mul__
    def nonnegative_on_naturals(self):
        return all(c>=0 for c in self.terms.values())

def equal(a,b):
    assert not (a-b).terms, (a-b).terms

def branches():
    H,I,R,T=[Polynomial({tuple(int(k==i) for k in range(4)):1}) for i in range(4)]
    h=H+2
    # A positive division remainder r, and its positive complement q-r.
    q=R+T+2; k=q-1; r=R+1; n=q*I+r; S=h*q
    equal(h*n,S*I+h*r)
    equal(h*k*n,S*(k*I+r-1)+h*(q-r))
    assert (h*r-2).nonnegative_on_naturals() and (S-1-h*r).nonnegative_on_naturals()
    assert (h*(q-r)-2).nonnegative_on_naturals() and (S-1-h*(q-r)).nonnegative_on_naturals()
    # Both b terms skip the excluded position: both remainders are at least 2.
    bfirst=(S+1)*I+h*r+2
    bsecond=(S+1)*(k*I+r-1)+h*(q-r)+2
    equal(bfirst+bsecond,(S+1)*n+3)
    # Divisible branch, where both remainder digits vanish.
    q=R+3; k=q-1; S=h*q; n=q*I
    equal(h*n,S*I);equal(h*k*n,S*(k*I))
    equal((S+1)*I+1+(S+1)*(k*I)+1,(S+1)*n+2)
    # The displayed b-period witness tests two distinct forward gaps.
    j=S+1; lag=(k+2)*h*k+h-5
    equal(lag,q*S-5);equal(j+lag,q*S+S-4)
    assert (S-4-2).nonnegative_on_naturals()
    assert (S-1-(S-3)).nonnegative_on_naturals()
    # The purported and actual a-moduli coincide just in the h=2 case.
    equal(q*(S+1)-q*(2*k+h+1),q*k*H)

def raw(h,k,N):
 aa=[];bb=[];seen=set();candidate=1
 for i in range(N):
  while len(bb)<=h*k*i:
   if candidate not in seen:bb.append(candidate)
   candidate+=1
  value=bb[h*i]+bb[h*k*i]
  assert value not in seen and value>bb[-1]
  seen.add(value);aa.append(value)
 return aa,bb
def explicit(h,k):
 q=k+1;S=h*q;delta=lambda x:int(x%q!=0)
 def a(i):return (S+1)*i+2+delta(i)
 def b(j):
  m,d=divmod(j,S)
  return (S+1)*m+d+1+(d>=1+delta(m))
 return a,b
def raw_checks():
 controls={(2,2):[2,10,17,23,31,38,44,52,59,65,73,80,86,94],(2,3):[2,12,21,30,38,48,57,66,74,84,93,102,110,120],(2,4):[2,14,25,36,47,57,69,80,91,102,112,124,135,146],(3,2):[2,13,23,32,43,53,62,73,83,92,103,113,122,133],(3,3):[2,16,29,42,54,68,81,94,106,120,133,146,158,172],(4,2):[2,16,29,41,55,68,80,94,107,119,133,146,158,172]}
 bound=400;a_count=b_count=0;b_fail=0
 for h in range(2,15):
  for k in range(2,15):
   aa,bb=raw(h,k,bound);a,b=explicit(h,k)
   assert all(v==a(i) for i,v in enumerate(aa))
   assert all(v==b(i) for i,v in enumerate(bb))
   a_count+=len(aa);b_count+=len(bb)
   q=k+1;S=h*q;j=S+1;m=q*S-5
   assert b(j+1)-b(j)==2 and b(j+m+1)-b(j+m)==1;b_fail+=1
   if (h,k)in controls:assert aa[:14]==controls[h,k]
   assert all(a(i+q+1)+a(i)==a(i+q)+a(i+1) for i in range(120))
   assert all(b(i+q*S+1)+b(i)==b(i+q*S)+b(i+1) for i in range(120))
 a,b=explicit(3,2);assert a(2)<26<a(3)
 out=dict(parameters='2≤h,k≤14',parameter_count=13**2,first_a_indices=bound,checked_a=a_count,checked_b=b_count,printed_b_lag_fails=b_fail,table2_rows=len(controls),table2_terms=84,raw_a_3_2=raw(3,2,6)[0],printed_modulus_counter={'h':3,'k':2,'candidate':26,'neighbors':[a(2),a(3)]})
 print(out)
if __name__=='__main__':
    branches();raw_checks();print('Universal quotient/remainder identities, raw controls, and rejected printed lag passed.')
