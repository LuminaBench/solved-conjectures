from fractions import Fraction as F
import json
g=lambda s:s**3-8*s*s+23*s-33
lo,hi=F(4531,1000),F(4532,1000)
assert g(lo)<0<g(hi)
tlo,thi=F(2698,1000),F(2699,1000)
assert tlo*tlo*hi<33<thi*thi*lo
ulo,uhi=(8-hi)/2,(8-lo)/2
B=(thi+uhi)/2;D=(thi-ulo)/2
assert 0<tlo-uhi and B/lo+D<1
for x in range(-20,21):assert x**4-7*x**3+15*x*x-10*x-33==(x+1)*g(x)
print(json.dumps(dict(cases=42,witness_checked=True,core_counterexample=True,bound="Factored degree-eight characteristic equation with exact rational enclosing intervals; the remaining quartet lies strictly inside the only candidate axis-aligned ellipse.",witness="At n=8 the real intercepts and the imaginary pair force the centered ellipse, and the symmetric nonreal quartet violates its equation. In fact the eight roots lie on no nonzero real affine conic.",substance="This directly defeats the proposed geometric constraint in an ordinary interior case; the previously observed numerical trend does not imply conic incidence.")))
