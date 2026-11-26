# The real clique-number bound for chromatic polynomials of cycles

**Exact Classification** · Verified 2026-11-26 · LuminaBench

Every odd cycle and the square satisfy the coloring inequality, while every longer even cycle fails at 9/4.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Meiqiao Zhang and Fengming Dong in [A sharp form of Welsh’s log-concavity inequality for chromatic polynomials](https://arxiv.org/abs/2611.32465v1) (§5, Problem 6).

## Exact statement

For the simple cycle $C_n$ on $n\geq3$ vertices, let $P_{C_n}$ denote its chromatic polynomial and $\omega(C_n)$ its largest clique size. Write

$$
\Delta_{C_n}(x)=P_{C_n}(x)^2-P_{C_n}(x-1)P_{C_n}(x+1).
$$

Then $\Delta_{C_n}(x)\geq0$ for every real $x\geq\omega(C_n)$ if and only if $n$ is odd or $n=4$. For every even $n\geq6$, $\Delta_{C_n}(9/4)<0$. This gives an infinite family of nonchordal examples for Problem 6.

Lean declaration in `CycleWelsh`

```lean
theorem cycle_classification (n : ℕ) (hn : 3 ≤ n) (p : ℝ[X])
    (hp : IsChromatic (cycleGraph n) p) :
    CliqueBound (cycleGraph n) p ↔ Odd n ∨ n = 4
```

<picture><source media="(prefers-color-scheme: dark)" srcset="../../assets/figures/chromatic-cycle-clique-bound-dark.svg"><source media="(prefers-color-scheme: light)" srcset="../../assets/figures/chromatic-cycle-clique-bound-light.svg"><img src="../../assets/figures/chromatic-cycle-clique-bound-light.svg" alt="At x = 9/4 the six- and eight-cycles have negative gaps. The three other cycles shown satisfy the bound." width="100%"></picture>

At x = 9/4 the six- and eight-cycles have negative gaps. The three other cycles shown satisfy the bound.

## Verification

Gemini 4 Neon passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'CycleWelsh.cycle_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The checker builds chromatic polynomials from graph edges and checks all 126 even cycle lengths from 6 through 256. The six-cycle gap at 9/4 is exactly −3,869,325/524,288.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/chromatic-cycle-clique-bound"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Discovery, formalization and audit by GPT-6.2 Astra and Gemini 4 Neon. [Return to the catalog](../../README.md).
