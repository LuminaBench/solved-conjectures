"""Literal circular geography control and an adversarial check of the proposed reply."""
from functools import lru_cache
import json

def exact_first_win(a,b,n):
    @lru_cache(maxsize=None)
    def wins(current, visited):
        for step in (a,b):
            to=(current+step)%n
            if not (visited >> to)&1 and not wins(to,visited|(1<<to)):
                return True
        return False
    return wins(0,1)

def validate_strategy(a, extra):
    n=2*a
    def reachable(current,visited):
        assert all(((visited>>v)&1)==((visited>>((v+a)%n))&1) for v in range(a))
        outcomes=1
        for step in [a,*extra]:
            move=(current+step)%n
            if (visited>>move)&1:
                continue
            answer=(move+a)%n
            assert answer!=move and not (visited>>answer)&1
            outcomes+=reachable(answer,visited|(1<<move)|(1<<answer))
        return outcomes
    return reachable(a,1|(1<<a))

if __name__=='__main__':
    cases=0;nodes=0;higher=0
    for a in range(1,16):
        for b in range(1,2*a+2):
            assert exact_first_win(a,b,2*a)
            nodes+=validate_strategy(a,(b,))
            cases+=1
    for a in range(1,7):
        for b in range(1,2*a):
            for c in range(b+1,2*a):
                nodes+=validate_strategy(a,(b,c))
                higher+=1
    source_control=exact_first_win(1,2,7)
    assert not source_control and exact_first_win(1,4,2)
    print(json.dumps(dict(cases=cases,holds=True,three_move_sets=higher,reply_nodes=nodes,bound='All 255 two-step instances with 1<=a<=15 and 1<=b<=2a+1, including repeated steps and residues zero. Every additional pair of distinct nonzero residues through a=6 is tested for the stronger strategy.',structure='Evaluate exact normal-play winning recursion over visited vertex sets. Independently branch over every opponent move after the prescribed antipodal replies and verify that each reply is legal. The paper’s worked circle (1,2;7) is checked separately.',controls={'(1,2;7) first player wins':source_control,'(1,4;2) first player wins':exact_first_win(1,4,2)})))
