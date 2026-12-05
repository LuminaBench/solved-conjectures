"""Raw Stern recurrence, independent bit-run evaluation, and rational tail bounds."""
from fractions import Fraction as F
import json

LEFT = F(-4, 5)
RIGHT = F(-2, 3)


def raw_index(k, n):
    return 2 ** (2*n+k) - 3 * 2 ** (n+k-1) + 2**k - 3


def stern_pair(i, t):
    """Return B_i(t), B_(i+1)(t) by the defining recurrences."""
    a, b = F(0), F(1)
    for d in bin(i)[2:]:
        if d == '0':
            a, b = t*a, a+b
        else:
            a, b = a+b, t*b
    return a, b


def run_value(k, t, y):
    """Evaluate the fixed bit blocks symbolically with y = t**(n-1)."""
    s = (1-y) / (1-t)
    h = (1+t)*s + y
    d = (1+t)*(1-t**(k-2))/(1-t) + t**(k-2)
    return (1+t)*y*h + d*(t*(s+y) + s*h)


def coefficients(k, t):
    # Interpolate the degree-two expression from the preceding bit runs.
    l = run_value(k, t, F(0))
    plus = run_value(k, t, F(1))
    minus = run_value(k, t, F(-1))
    return l, (plus-minus)/2, (plus+minus)/2-l


def H(t):
    return (1+2*t-t*t)/(1-t)**3


def main():
    gamma = (1+LEFT)*H(LEFT) - (1+RIGHT)*H(RIGHT)
    lower_gap = gamma + 2*H(LEFT)*abs(LEFT)**17
    assert gamma == F(1228, 91125)
    assert H(LEFT) == F(-155,729) and H(RIGHT) == F(-21,125)
    assert lower_gap == F(16069316596, 4119873046875) > F(1,300)
    assert 8*abs(LEFT)**39 < F(1,300)

    # Uniform estimates use only 2/3 <= |t| <= 4/5 and k even >= 18.
    bound_A0 = (F(1,3)+2)/(1+F(2,3))**2
    assert bound_A0 == F(21,25) < 1
    lu,cu,qu = coefficients(18,LEFT)
    lv,cv,qv = coefficients(18,RIGHT)
    assert lu-lv == F(27859681043284508,6568408355712890625) > F(1,250)
    assert abs(cu)+abs(qu)+abs(cv)+abs(qv) < F(2,5)
    assert F(2,5)*abs(LEFT)**21 < F(1,250)
    tests=0
    fixed_small_min=None
    for k in range(18,51,2):
        for n in range(4,101):
            i=raw_index(k,n)
            assert bin(i)[2:] == '1'*(n-1)+'01'+'0'*(n-1)+'1'*(k-2)+'01'
            values=[]
            for t in (LEFT,RIGHT):
                p=stern_pair(i,t)[0]
                y=t**(n-1)
                l,c,q=coefficients(k,t)
                assert p==run_value(k,t,y)==l+c*y+q*y*y
                assert l==(1+t-2*t**(k-1))*H(t)
                values.append(p)
            assert values[0]>values[1]
            if k==18 and n<=21:
                gap=values[0]-values[1]
                fixed_small_min=gap if fixed_small_min is None else min(gap,fixed_small_min)
            tests+=1
    print(json.dumps(dict(raw_original_parameter_pairs=tests,
                          raw_grid='Even k from 18 to 50 and 4<=n<=100',
                          fixed_k=18, fixed_small_range_minimum_gap=str(fixed_small_min),
                          fixed_limit_gap=str(lu-lv), fixed_error_prefactor=str(abs(cu)+abs(qu)+abs(cv)+abs(qv)),
                          all_even_k_ge18_limit_gap_lower_bound=str(lower_gap),
                          all_n_ge40_error_upper_bound=str(8*abs(LEFT)**39)),indent=2))

if __name__=='__main__':
    main()
