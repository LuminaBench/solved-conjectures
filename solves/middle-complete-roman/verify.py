"""Directly optimize perfect Roman labels on the literal middle adjacency."""
from itertools import combinations
import json

def middle(n,edges):
    objects=[{i} for i in range(n)]+[set(edge) for edge in edges]
    return [sum(1<<j for j,b in enumerate(objects) if j!=i and a&b) for i,a in enumerate(objects)]

def optimum(n,edges):
    nb=middle(n,edges);total=len(nb);best=total;ones=[bin(i).count('1') for i in range(1<<total)]
    for mask in range(1<<total):
        two=ones[mask]
        if 2*two>=best:continue
        zero=sum(1 for j,z in enumerate(nb) if not(mask>>j&1) and ones[z&mask]==1)
        best=min(best,total+two-zero)
    return best,1<<total

def formula(n):
    closed=(n*(n+1)+3)//4
    h=(n+2)//4
    assert n+n*(n-1)//2-h*(2*n+1-4*h)==closed
    return closed

def main():
    cases=0;targets={};controls={}
    for n in range(1,6):
        value,visited=optimum(n,list(combinations(range(n),2)));cases+=visited
        assert value==formula(n);targets[n]=value
    for n in range(2,8):
        path=[(i,i+1) for i in range(n-1)];v,visited=optimum(n,path);cases+=visited
        assert v==n;controls['P'+str(n)]=v
        if n>=3:
            v,visited=optimum(n,path+[(n-1,0)]);cases+=visited
            assert v==n+(n%3!=0);controls['C'+str(n)]=v
    print(json.dumps(dict(cases=cases,holds=True,structure='For any set of labels 2 the remaining labels minimize independently, according to whether exactly one neighbor has label 2. The universal maximum of u(n-u)+floor(u/2) has an even maximizer; a matching attains each even candidate.',bound='All 2-subsets of the full middle graph for K1 through K5 and independent source paths and cycles through 7 vertices',complete=targets,source_controls=controls)))
if __name__=='__main__':main()
