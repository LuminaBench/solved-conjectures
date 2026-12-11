# The conjectured recurrences for the row maxima of TRIP-Stern sequences

**Proof** · Verified 2026-12-11 · LuminaBench

TRIP-Stern sequences are three-dimensional analogues of Stern's diatomic sequence: starting from (1,1,1), each vector has two children, obtained by multiplying by two 3x3 matrices built from a fixed pair of matrices and three permutations. The row maximum m_n is the largest entry among all vectors on level n. The source tabulated m_n for 96 choices of permutations and conjectured a recurrence for three rows of its table, covering 36 maps; for the other 60 it wrote 'unknown'. All three conjectured recurrences are true: the maxima are the Narayana cows numbers (m_n = m_(n-1) + m_(n-3), starting 1, 2, 3), the Padovan numbers (m_n = m_(n-2) + m_(n-3), starting 1, 2, 2) and the Fibonacci numbers (m_n = m_(n-1) + m_(n-2), starting 1, 2). The proof exhibits, at each level, one or two vectors that occur there and dominate all others. The printed data of the Padovan row leave out the value m_2 = 2. The 60 'unknown' maps are not addressed.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Ilya Amburg, Krishna Dasaratha, Laure Flapan, Thomas Garrity, Chansoo Lee, Cornelia Mihaila, Nicholas Neumann-Chun, Sarah Peluse, and Matthew Stoffregen in [Stern Sequences for a Family of Multidimensional Continued Fractions: TRIP-Stern Sequences](https://arxiv.org/abs/1509.05239v2) (Conjecture 15 and Table 2, physical pages 23-24 of arXiv v2 (definitions pages 9-12, Table 1 page 15, Definition 8 page 19, Lemma 9 page 20). Version of record: J. Integer Sequences 20 (2017), Article 17.1.7, Conjecture 15; arXiv v1 (2015) Conjecture 5.8.).

## Exact statement

Let A₀ = [[0,0,1],[1,0,0],[0,1,1]], A₁ = [[1,0,1],[0,1,0],[0,0,1]] and let e, (12), (13), (23), (123), (132) be the printed 3×3 permutation matrices. For a triple (σ, τ₀, τ₁) put F₀ = σA₀τ₀, F₁ = σA₁τ₁, and for a word v = (i₁, …, iₙ) ∈ {0,1}ⁿ put △(v) = (1,1,1)F_{i₁}⋯F_{iₙ}; the row maximum mₙ is the largest entry of △(v) over all words of length n. For every κ ∈ {e, (12), (13), (23), (123), (132)} and κ' with κκ' = 1: (1) the map (κ, (13)κ', (12)κ') has m₀, m₁, m₂ = 1, 2, 3 and mₙ = mₙ₋₁ + mₙ₋₃ for n ≥ 3; (2) for τ₀, τ₁ ∈ {(23), (132)} the map (κ, τ₀κ', τ₁κ') has m₀, m₁, m₂ = 1, 2, 2 and mₙ = mₙ₋₂ + mₙ₋₃ for n ≥ 3; (3) the map (κ, (123)κ', κ') has m₀, m₁ = 1, 2 and mₙ = mₙ₋₁ + mₙ₋₂ for n ≥ 2. These are the 36 maps of the three rows of Table 2 that state a recurrence (κ = e gives the printed rows, general κ the conjugates of Lemma 9). The five rows marked 'unknown' (60 maps) are not addressed. The printed Padovan row omits m₂ = 2; the statement has m₂ = 2.

Lean declaration in `_root_`

```lean
∀ κ κ' : Matrix (Fin 3) (Fin 3) ℕ, κ ∈ [e, p12, p13, p23, p123, p132] → κ * κ' = 1 → (∃ m : ℕ → ℕ, IsRowMax (κ * e) (p13 * κ') (p12 * κ') m ∧ m 0 = 1 ∧ m 1 = 2 ∧ m 2 = 3 ∧ ∀ n, 3 ≤ n → m n = m (n - 1) + m (n - 3)) ∧ (∀ τ0 ∈ [p23, p132], ∀ τ1 ∈ [p23, p132], ∃ m : ℕ → ℕ, IsRowMax (κ * e) (τ0 * κ') (τ1 * κ') m ∧ m 0 = 1 ∧ m 1 = 2 ∧ m 2 = 2 ∧ ∀ n, 3 ≤ n → m n = m (n - 2) + m (n - 3)) ∧ (∃ m : ℕ → ℕ, IsRowMax (κ * e) (p123 * κ') (e * κ') m ∧ m 0 = 1 ∧ m 1 = 2 ∧ ∀ n, 2 ≤ n → m n = m (n - 1) + m (n - 2)), where IsRowMax σ τ0 τ1 m := ∀ n, IsGreatest {x | ∃ v : List Bool, v.length = n ∧ ∃ i : Fin 3, x = Delta (σ * A0 * τ0) (σ * A1 * τ1) v i} (m n) and Delta F0 F1 v is the left fold of Matrix.vecMul over v (true ↦ F1, false ↦ F0) from the constant vector 1
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies the statement for all n and all 36 maps. The independent checker builds A₀, A₁, the permutation matrices and F₀, F₁ from the printed definitions and computes the row maxima by enumerating all 2^n words for n ≤ 16 for each of the 36 maps. It confirms the initial values and recurrences, the closed forms (Fibonacci, Narayana, Padovan), that all six conjugates of each printed map have the same maxima, the actions of Table 1, and that the frontier vectors of the proof occur on every level n ≤ 16 and dominate it. Against the printed Table 2 it finds exactly two discrepancies: the Padovan row omits m₂ = 2, and the 'unknown' row (e,23,e),(e,123,23) prints m₄ = 6 for the true 5 (outside the theorem).

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/trip-stern-maximal-recurrences"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.3-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
