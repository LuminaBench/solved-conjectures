"""Check the 24-point order against a coordinate-cut upper bound."""
from itertools import product

def main():
    vertices = list(product(range(2), range(3), range(4)))
    order = [5,15,8,19,1,23,4,22,0,18,9,14,21,7,12,10,13,11,16,3,20,2,17,6]
    assert sorted(order) == list(range(len(vertices)))
    p = [vertices[i] for i in order]
    cuts = [[v[axis] < cut for v in vertices]
            for axis, size in enumerate((2,3,4)) for cut in range(1,size)]
    crossing_bounds = [min(23,2*min(sum(side),24-sum(side))) for side in cuts]
    actual = [sum(side[i] != side[j] for i,j in zip(order,order[1:])) for side in cuts]
    assert actual == [22,16,16,12,23,12]
    metric = sum(sum(abs(a-b) for a,b in zip(v,w)) for v,w in zip(p,p[1:]))
    assert metric == sum(actual) == 101 and sum(crossing_bounds) == 102
    balanced = [s for s in cuts if sum(s)==12]
    assert len(balanced)==2
    # Attaining 102 would force each balanced cut to alternate at every step.
    allowed = {i:{j for j in range(24) if all(s[i]!=s[j] for s in balanced)}
               for i in range(24)}
    reached={0}
    while True:
        more=reached.union(*(allowed[i] for i in reached))
        if more==reached: break
        reached=more
    assert len(reached)==12
    print("Independent cut ceilings",crossing_bounds,"actual cut crossings",actual,
          "central-cut component",len(reached),"of 24; exact optimum",metric)
if __name__ == "__main__":
    main()
