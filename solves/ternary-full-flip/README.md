# Eccentricity of the periodic ternary word under consecutive three-cycles

**Proof** · Verified 2026-11-28 · LuminaBench

For every length at least five, the descending word is farthest from the periodic ternary word. Marking four occurrences of each letter reduces every target to a twelve-letter routing problem. The resulting eccentricity is the printed quadratic quasipolynomial.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by A. Chervov, F. Levkovich-Maslyuk, A. Smolensky, F. Khafizov, I. Kiselev, D. Melnikov, I. Koltsov, S. Kudashev, D. Shiltsov, M. Obozov, S. Krymskii, V. Kirova, E. V. Konstantinova, A. Soibelman, S. Galkin, L. Grunwald, A. Kotov, A. Alexandrov, S. Lytkin, D. Fedoriaka, A. Chevychelov, Z. Kogan, A. Natyrova, L. Cheldieva, O. Nikitina, S. Fironov, A. Vakhrushev, A. Lukyanenko, V. Ilin, D. Gorodkov, N. Bogachev, I. Gaiur, M. Zaitsev, F. Petrov, L. Petrov, T. Gaintseva, A. Gavrilova, M. N. Smirnov, N. Kalinin, A. Khan, K. Jung, H. Mousset, H. Isambert, and O. Debeaupuis in [CayleyPy-4: AI-Holography. Towards analogs of holographic string dualities for AI tasks](https://arxiv.org/abs/2603.22195v1) (Section 8.11, Conjecture 23, equations (21) and (22), and footnote 4. The metric uses the displayed endpoint multisets in (21), which differ from the preceding graph description for n congruent to two modulo three.).

## Exact statement

For n ≥ 5, the eccentricity of the length-n prefix of 012012… under inverse-closed consecutive three-cycles equals its distance to its descending rearrangement. The theorem includes the twelve residue formulas and the generating-function assertions.

Lean declaration in `_root_`

```lean
  (∀ n : ℕ, 5 ≤ n →
    let s := (List.range n).map (fun i => i%3)
    let t := List.replicate (n/3) 2 ++ List.replicate ((n+1)/3) 1 ++ List.replicate ((n+2)/3) 0
    travel (values n) s t ∧ (∀ k, travel k s t → values n ≤ k) ∧
      ∀ w : List ℕ, w.Perm s → ∃ k ≤ values n, travel k s w) ∧
  (∀ n : ℕ, 12*(values n : ℤ) = (n : ℤ)^2 + (if n%3=0 then 3 else 1)*(n:ℤ) +
    ([0,-2,6,6,4,6,6,4,0,0,-2,0] : List ℤ).getD (n%12) 0) ∧
  (∀ n : ℕ, (values n : ℤ) - (if 12 ≤ n then 3*(values (n-12):ℤ) else 0) +
    (if 24 ≤ n then 3*(values (n-24):ℤ) else 0) -
    (if 36 ≤ n then (values (n-36):ℤ) else 0) = numbers.getD n 0) ∧
  (∀ i : Fin 33, 0 ≤ numbers.getD i 0) ∧
  (∀ i : Fin 32, (if i.val < 15 then numbers.getD i 0 ≤ numbers.getD (i.val+1) 0
    else numbers.getD (i.val+1) 0 ≤ numbers.getD i 0)) ∧
  (∃ i : Fin 33, numbers.getD i 0 ≠ numbers.getD (32-i.val) 0) ∧
  (∃ i : Fin 31, (numbers.getD (i.val+1) 0)^2 < numbers.getD i 0 * numbers.getD (i.val+2) 0) ∧
  (let f := fun (x : ℝ) => numbers.foldr (fun a y => (a:ℝ)+x*y) 0
   (∃ x : ℝ, |x| < 1 ∧ f x = 0) ∧ (∃ x : ℝ, 1 < |x| ∧ f x = 0) ∧
   (∀ x : ℝ, f x =
     x^2*(x+1)^3*(x^2+x+1)*(x^2+1)^2*(x^2-x+1)^3*(x^4-x^2+1)^2*(x^7+x^6-x^3+x+1)) ∧
   (∀ x : ℝ, f x*((1-x)^3*(x^2+1)*(x^2+x+1)^2*(x^4-x^2+1)) =
     (1-x^12)^3*(x^2*(x^7+x^6-x^3+x+1))))
```

## Verification

claude-opus-5-5-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Kernel proof of the sharp lower bound, arbitrary-target construction and finite certificates. Independent breadth-first search plus a second checker replay every base word for lengths 5 through 16.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/ternary-full-flip"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee claude-opus-5-5-high. [Return to the catalog](../../README.md).
