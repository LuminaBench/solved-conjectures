# The extrema of the degree-ten path characteristic polynomial lie on no hyperbola

**Disproved** · Verified 2026-11-30 · LuminaBench

The degree-ten polynomial illustrated by the original authors already has nine local extrema for which the six conic coefficients satisfy a full-rank system. A single hyperbola cannot contain them.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Emily Gullerud, Rita Johnson, and aBa Mbirika in [Tridiagonal real symmetric matrices with a connection to Pascal's triangle and the Fibonacci sequence](https://arxiv.org/abs/2201.08490v3) (Section 5, Question 5.1 including the plotted degrees 10 and 20).

## Exact statement

Are the plotted local extrema of the path characteristic polynomials all contained in a single hyperbola?

Lean declaration in `_root_`

```lean
¬ ∃ A B C D E F : ℝ, 0 < B^2 - 4*A*C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      let f := fun z : ℝ => ((fun u : ℝ × ℝ => (u.2,-z*u.2-u.1))^[n] (1,-z)).1
      IsLocalExtr f x → A*x^2+B*x*f x+C*(f x)^2+D*x+E*f x+F = 0
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean isolates nine distinct local extrema, proves their derivatives vanish, and certifies a polynomial-remainder obstruction to every hyperbola. The independent exact checker computes the remainder matrix and verifies its rank is six.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/path-polynomial-extrema"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
