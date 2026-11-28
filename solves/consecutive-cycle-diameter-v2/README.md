# The diameter of the one-marker consecutive-cycle graph

**Proof** · Verified 2026-11-28 · LuminaBench

A consecutive cycle or its inverse moves the marked position by one place or by the cycle length minus one. The exact shortest distance to each position gives the conjectured diameter for every allowed graph size and cycle length.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by A. Chervov, F. Levkovich-Maslyuk, A. Smolensky, F. Khafizov, I. Kiselev, D. Melnikov, I. Koltsov, S. Kudashev, D. Shiltsov, M. Obozov, S. Krymskii, V. Kirova, E. V. Konstantinova, A. Soibelman, S. Galkin, L. Grunwald, A. Kotov, A. Alexandrov, S. Lytkin, D. Fedoriaka, A. Chevychelov, Z. Kogan, A. Natyrova, L. Cheldieva, O. Nikitina, S. Fironov, A. Vakhrushev, A. Lukyanenko, V. Ilin, D. Gorodkov, N. Bogachev, I. Gaiur, M. Zaitsev, F. Petrov, L. Petrov, T. Gaintseva, A. Gavrilova, M. N. Smirnov, N. Kalinin, A. Khan, K. Jung, H. Mousset, H. Isambert, and O. Debeaupuis in [CayleyPy-4: AI-Holography. Towards analogs of holographic string dualities for AI tasks](https://arxiv.org/abs/2603.22195v1) (Section 8.10.1, Conjecture 18, page 82. Generators are defined on page 55.).

## Exact statement

For every pair of integers 2 ≤ k < n, the inverse-closed consecutive k-cycles on words with one marked position have the centered diameter stated in Conjecture 18. The same value is the ordinary graph diameter.

Lean declaration in `_root_`

```lean
∀ n k : ℕ, 2 ≤ k → k < n →
    let D := (2*n+k*k-4*k)/(2*(k-1))+1 -
      (if k%2=1 ∧ 2 ≤ n%(k-1) ∧ n%(k-1) ≤ (k-1)/2 then 1 else 0)
    IsLeast {B : ℕ | ∀ j < n, ∃ l ≤ B, ∃ f : ℕ → ℕ, f 0 = 0 ∧ f l = j ∧
      ∀ i < l, markerStep n k (f i) (f (i+1))} D ∧
    IsLeast {B : ℕ | ∀ a < n, ∀ j < n, ∃ l ≤ B, ∃ f : ℕ → ℕ, f 0 = a ∧ f l = j ∧
      ∀ i < l, markerStep n k (f i) (f (i+1))} D
```

## Verification

claude-opus-5-5-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean proves the shortest length from the marked central state, maximizes it, and gives a matching upper bound for every pair. A separate exact breadth-first search uses the original cyclic permutations and their inverses.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/consecutive-cycle-diameter-v2"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee claude-opus-5-5-high. [Return to the catalog](../../README.md).
