# The Bell-polynomial and Stirling-transform recursions for the autonomous numbers A^(k)_n(1,1) differ for every order

**Disproof** · Verified 2026-12-12 · LuminaBench

Orozco López studied numbers built from Bell polynomials that come from power-series solutions of y^(k) = e^(ay). For each order k he defined a sequence by d_1 = … = d_k = 1 and d_(n+k) = B_n(d_1, …, d_n). He conjectured that the Bell polynomial B_n(d_1, …, d_n) always equals the Stirling-number sum Σ S(n,i)·d_i. The two agree for n ≤ k+2, but at n = k+3 the Stirling sum is larger by exactly k(k+3)/2, for every k. For example, for k = 3 the Bell side gives 213 and the Stirling side 222. So the conjecture is false for every order, and so are two results of the paper that depend on it.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Ronald Orozco López in [Solution of the Differential Equation y^(k) = e^(ay), Special Values of Bell Polynomials and (k,a)-Autonomous Coefficients](https://arxiv.org/abs/2103.13478v2) (Conjecture 1, eqs. (47)-(49), physical page 15 of arXiv v2, with Theorems 2 and 4, Definitions 3, 5, 13, eq. (39), and Theorems 22 (k = 3) and 24 (k = 4). Version of record: J. Integer Sequences 24 (2021), Article 21.8.6, Conjecture 22 (p. 17, eq. (20)), Theorems 30 and 32.).

## Exact statement

Conjecture 1 is false for every order k ≥ 1. Let d_1 = … = d_k = 1 and d_{n+k} = B_n(d_1, …, d_n) for n ≥ 1 (the numbers A_n^(k)(1,1)), with B_n the complete exponential Bell polynomial. Then B_n(d_1, …, d_n) = Σ_{i=1}^n S(n,i) d_i holds for 1 ≤ n ≤ k+2, where S(n,i) are Stirling numbers of the second kind, but Σ_{i=1}^{k+3} S(k+3,i) d_i − B_{k+3}(d_1, …, d_{k+3}) = k(k+3)/2 > 0. So the conjectured identity fails at n = k+3, and so does its consequence d_{n+k} = Σ S(n,i) d_i (eq. (48), eq. (20) of the published version). The Lean theorem also proves that such a sequence exists.

Lean declaration in `_root_`

```lean
∀ k ≥ 1, (∃ d, IsUnitAutonomous d) ∧ ∀ d, IsUnitAutonomous d → (∀ n, 1 ≤ n → n ≤ k+2 → Claim d n) ∧ 2 * (∑ i ∈ Icc 1 (k+3), stirlingSecond (k+3) i * d i − Bell (k+3) d) = k * (k+3) ∧ ¬ Claim d (k+3), where IsUnitAutonomous d := (∀ i, 1 ≤ i → i ≤ k → d i = 1) ∧ ∀ n ≥ 1, d (n+k) = Bell n d, Claim d n := Bell n d = ∑ i ∈ Icc 1 n, stirlingSecond n i * d i, and Bell n y = ∑ p : Nat.Partition n, p.parts.bell * (p.parts.map y).prod over ℤ
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies the statement for every k ≥ 1. The independent checker builds Bell polynomials from the explicit partition formula in exact integer arithmetic. For k ≤ 12 it confirms equality for n ≤ k+2 and the gap k(k+3)/2 at n = k+3, and recomputes both sides by enumerating set partitions. It also confirms every step of the proof, the failure of eqs. (48) and (49) in both readings, and the failure of the binomial, first-kind and index-shifted readings. It reproduces the source's k = 2 and k = 3 sequences, and shows that the k = 4 sequence printed in the source is OEIS A336020, not A_n^(4)(1,1).

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/orozco-stirling-transform-shift"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.3-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
