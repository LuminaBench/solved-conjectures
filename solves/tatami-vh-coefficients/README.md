# The low and high coefficients of the Erickson-Ruskey tatami polynomial VH_n(z)

**Proof** · Verified 2026-12-11 · LuminaBench

Erickson and Ruskey counted the n x n tatami coverings with n monominoes by their number of vertical dominoes, using a polynomial VH_n(z) built from the products S_m(z) = (1+z)(1+z^2)...(1+z^m). They conjectured that its first n-1 coefficients are 1, 2, 3, 6, 9, 14, ..., the coefficients of the product over m >= 1 of (1+z^m)^2. They also conjectured that its top n-3 coefficients are twice the numbers of partitions into distinct parts. Both parts are true for every n. A telescoping identity shows that VH_n agrees with S_(n-2)^2 up to degree n-2, and a degree count shows that only one palindromic summand reaches the top coefficients. The source prints the products from m = 0. Read that way, the statement is false already at the constant term (4 instead of 1, and 2 · 2 instead of 2), which is also proved. The source's own table and OEIS references show that the products are meant to start at m = 1.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Alejandro Erickson and Frank Ruskey in [Enumerating maximal tatami mat coverings of square grids with v vertical dominoes](https://arxiv.org/abs/1304.0070v1) (Conjecture 1 (a) and (b), physical page 12 of arXiv v1, with Theorem 1, eq. (5) (= eq. (1), page 2) and Table 3 (page 13). Never journal-published; restated as Conjecture 4.3 of A. Erickson's PhD thesis (University of Victoria, 2013).).

## Exact statement

Let S_m(z) = ∏_{i=1}^m (1+z^i) and VH_n(z) = 2 Σ_{i=1}^{⌊(n−1)/2⌋} S_{n−i−2}(z) S_{i−1}(z) z^{n−i−1} + S_{⌊(n−2)/2⌋}(z)^2 in ℤ[z]. For all n, k ≥ 0: (1) if k ≤ n−2 then [z^k] VH_n = [z^k] ∏_{m≥1} (1+z^m)^2; (2) if k < n−3 then [z^{deg VH_n − k}] VH_n = 2 [z^k] ∏_{m≥1} (1+z^m); (3) under the same condition that coefficient equals twice the number of partitions of k into distinct parts; (4) deg VH_n = (n−1)(n−2)/2 for n ≥ 4; (5) [z^0] VH_n = 1 for n ≥ 2; (6) [z^0] ∏_{m≥0} (1+z^m)^2 = 4; (7) [z^0] ∏_{m≥0} (1+z^m) = 2. Parts (1)–(3) are Conjecture 1 of the source with its printed product index m ≥ 0 corrected to m ≥ 1. Parts (5)–(7), with (2) at k = 0, show that the statement as printed fails at k = 0 for every n ≥ 2 (part (a): 1 ≠ 4) and every n ≥ 4 (part (b): 2 ≠ 4), so the correction is forced.

Lean declaration in `_root_`

```lean
∀ n k : ℕ, let S := fun m => ∏ i ∈ Finset.Icc 1 m, (1 + X ^ i : ℤ[X]); let VH := 2 * (∑ i ∈ Finset.Icc 1 ((n - 1) / 2), S (n - i - 2) * S (i - 1) * X ^ (n - i - 1)) + S ((n - 2) / 2) ^ 2; (k + 2 ≤ n → VH.coeff k = PowerSeries.coeff k (∏' m : ℕ, (1 + PowerSeries.X ^ (m + 1)) ^ 2)) ∧ (k + 3 < n → VH.coeff (VH.natDegree - k) = 2 * PowerSeries.coeff k (∏' m : ℕ, (1 + PowerSeries.X ^ (m + 1)))) ∧ (k + 3 < n → VH.coeff (VH.natDegree - k) = 2 * ((Nat.Partition.distincts k).card : ℤ)) ∧ (4 ≤ n → VH.natDegree = (n - 1) * (n - 2) / 2) ∧ (2 ≤ n → VH.coeff 0 = 1) ∧ PowerSeries.coeff 0 (∏' m : ℕ, (1 + PowerSeries.X ^ m) ^ 2) = 4 ∧ PowerSeries.coeff 0 (∏' m : ℕ, (1 + PowerSeries.X ^ m)) = 2, with tprod in ℤ⟦X⟧ for the pi topology
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies the statement for all n and k. The independent checker builds S_m by multiplying out the product and checks it against subset sums for m ≤ 14. It builds VH_n from eq. (5) in exact integer arithmetic and counts the right-hand sides by enumerating sets of distinct parts and partitions with distinct parts. It also counts the printed products from m = 0 the same way (constant terms 4 and 2). For 2 ≤ n ≤ 60 it confirms all seven parts, Table 3 of the source (n ≤ 10), the balanced coefficients printed on page 13 (n ≤ 56), the telescoping identity, the divisibility of S_(n-2)^2 − VH_n by z^(n−1), the degree bounds and palindromy. It also confirms that both ranges fail one step further for n ≥ 6, which is computed, not proved.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/tatami-vh-coefficients"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.3-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
