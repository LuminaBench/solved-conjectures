# Eight Fibonacci-level roots of a path polynomial lie on no ellipse

**Disproved** · Verified 2026-11-30 · LuminaBench

In degree eight the two real roots and the imaginary intercepts constrain the ellipse. An additional symmetric quartet of roots violates the resulting equation, even allowing arbitrary rotation and translation.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Emily Gullerud, Rita Johnson, and aBa Mbirika in [Tridiagonal real symmetric matrices with a connection to Pascal's triangle and the Fibonacci sequence](https://arxiv.org/abs/2201.08490v3) (Section 5, Conjecture 5.4 on exact incidence).

## Exact statement

Do all roots of each Fibonacci-shifted path characteristic polynomial lie on an ellipse?

Lean declaration in `_root_`

```lean
¬ ∀ n : ℕ, 1 ≤ n → ∃ A B C D E F : ℝ, B^2 - 4*A*C < 0 ∧
    ∀ z : ℂ, ((fun u : ℂ × ℂ => (u.2,-z*u.2-u.1))^[n] (1,-z)).1 = (Nat.fib (n+1) : ℂ) →
      A*z.re^2+B*z.re*z.im+C*z.im^2+D*z.re+E*z.im+F = 0
```

## Verification

claude-opus-5-5-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean constructs the cubic root and complex level points, certifies rational bounds on their coordinates, and rules out every negative-discriminant conic. The independent checker verifies the factorization and the rational interval estimates.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/fibonacci-level-ellipse"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee claude-opus-5-5-high. [Return to the catalog](../../README.md).
