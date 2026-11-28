# A quadratic diameter bound for binary unitriangular matrices

**Counterexample** · Verified 2026-11-28 · LuminaBench

Every binary upper unitriangular matrix of size 36 can be reduced to the identity in at most 1,260 adjacent row additions. The proposed metacyclic group count at that size is 1,434.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by A. Chervov, D. Fedoriaka, E. Konstantinova, A. Naumov, I. Kiselev, A. Sheveleva, I. Koltsov, S. Lytkin, A. Smolensky, A. Soibelman, F. Levkovich-Maslyuk, R. Grimov, D. Volovich, A. Isakov, A. Kostin, M. Litvinov, N. Vilkin-Krom, A. Bidzhiev, A. Krasnyi, M. Evseev, E. Geraseva, L. Grunwald, S. Galkin, E. Koldunov, S. Diner, A. Chevychelov, E. Kudasheva, A. Sychev, A. Kravchenko, Z. Kogan, A. Natyrova, L. Shishina, L. Cheldieva, V. Zamkovoy, D. Kovalenko, O. Papulov, S. Kudashev, D. Shiltsov, R. Turtayev, O. Nikitina, D. Mamayeva, S. Nikolenko, M. Obozov, A. Titarenko, A. Dolgorukova, A. Aparnev, O. Debeaupuis, S. Alami C., and H. Isambert in [CayleyPy Growth: Efficient growth computations and hundreds of new conjectures on Cayley graphs (Brief version)](https://arxiv.org/abs/2509.19162v2) (Section 3.9, Conjecture 9, page 27.).

## Exact statement

Conjecture 9 equates the diameter of the binary unitriangular group under adjacent fundamental transvections with OEIS A136184. At size 36 the former is at most 1,260 and the latter equals 1,434.

Lean declaration in `_root_`

```lean
¬ ∀ n : ℕ, 3 ≤ n → IsLeast
    {b : ℕ | ∀ A : Matrix ℕ ℕ (ZMod 2),
      (∀ i < n, A i i = 1) → (∀ i < n, ∀ j < i, A i j = 0) → reaches n b A}
    (countValue n)
```

## Verification

claude-opus-5-5-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean checks the quadratic bound in arbitrary dimension and the comparison at 36, using the published Liedahl enumeration for A136184. An independent checker exhausts sizes two through six and replays 128 reductions at 36.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/unit-diameter-v2"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee claude-opus-5-5-high. [Return to the catalog](../../README.md).
