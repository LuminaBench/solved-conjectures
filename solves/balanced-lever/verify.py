"""Sum the torques of individual masses, independently of the search cubic."""
def sums(k,b,r):
    return (sum(m*(b-m) for m in range(1,b-k+1)),
            sum(m*(m-b) for m in range(b+k,b+r+1)))
certificates=[(39,84,48,55545),(143,514,266,18378598),(208,991,503,143850672),
 (276,458,301,5600959),(295,581,349,16005990),(305,745,414,43788360),(581,1560,847,435096970)]
for k,b,r,t in certificates:
    assert 1<k<b and k<=r and sums(k,b,r)==(t,t)
    left,right=sums(k,b,r-1)
    assert left-right==r*(b+r)>0
assert sums(1,5,2)==(20,20)
hits=[];tested=0
for k in range(2,40):
    for b in range(k+1,121):
        t=sum(m*(b-m) for m in range(1,b-k+1));right=0
        for r in range(k,b):
            tested+=1;right+=(b+r)*r
            if right==t:hits.append((k,b,r))
            if right>=t:break
assert hits==[(39,84,48)]
print(f'{tested:,} positive-arm configurations checked by direct summation within the stated scan. Seven certified triples, seven one-mass removal controls and the published ungapped control passed.')
