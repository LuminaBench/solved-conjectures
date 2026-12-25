# The midpoint error in Gautschi's inequality can increase

**Counterexample** · Verified 2026-12-25 · LuminaBench

A classical upper bound approximates a power of a ratio of gamma functions. The authors asked whether its additive error always decreases and is convex. At parameter spacing one half the error first grows and the secant slope then drops. Three strictly positive arguments disprove both assertions.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Neven Elezović, Carla Giordano, and Josip Pečarić in [The best bounds in Gautschi's inequality](https://files.ele-math.com/articles/mia-03-26.pdf) (Open Problem 1, formula (30), p. 251 of Mathematical Inequalities & Applications 3 (2000), 239–252. The Wallis function is defined on p. 240.).

## Exact statement

For s = 1/2000 and t = 1001/2000, the midpoint exponential of the digamma minus the Wallis power in equation (30) fails both convexity and decrease. Its first adjacent slope at x = 1/2000, 3/2000 and 399999/2000 is greater than 1/100, and the second is less than 1/100.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean proves both strict secant inequalities using log-convexity and the gamma recurrence. The independent rational checker encloses the two slopes with opposite signs. The paper also explains the critical spacing on the natural domain in a separate argument outside the Lean proof.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/midpoint-gamma-gap"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.3-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
