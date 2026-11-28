# A Gaussian limit for distances in modular Heisenberg groups

**Proof** · Verified 2026-11-28 · LuminaBench

For a uniform group element the distance from the identity differs from a sum of independent coordinate costs by at most twice the modulus. As the dimension increases this bounded correction disappears on the square-root scale.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by A. Chervov, D. Fedoriaka, E. Konstantinova, A. Naumov, I. Kiselev, A. Sheveleva, I. Koltsov, S. Lytkin, A. Smolensky, A. Soibelman, F. Levkovich-Maslyuk, R. Grimov, D. Volovich, A. Isakov, A. Kostin, M. Litvinov, N. Vilkin-Krom, A. Bidzhiev, A. Krasnyi, M. Evseev, E. Geraseva, L. Grunwald, S. Galkin, E. Koldunov, S. Diner, A. Chevychelov, E. Kudasheva, A. Sychev, A. Kravchenko, Z. Kogan, A. Natyrova, L. Shishina, L. Cheldieva, V. Zamkovoy, D. Kovalenko, O. Papulov, S. Kudashev, D. Shiltsov, R. Turtayev, O. Nikitina, D. Mamayeva, S. Nikolenko, M. Obozov, A. Titarenko, A. Dolgorukova, A. Aparnev, O. Debeaupuis, S. Alami C., and H. Isambert in [CayleyPy Growth: Efficient growth computations and hundreds of new conjectures on Cayley graphs (Brief version)](https://arxiv.org/abs/2509.19162v2) (arXiv:2509.19162v2, Section 3.10, Conjecture 10 and Figure 13, pp. 27–28).

## Exact statement

For each modulus M ≥ 2 the directed standard-generator distance of a uniform element of H_(2d+1)(Z/MZ), centered by d(M−1) and scaled by √d, converges to a nondegenerate Gaussian as d tends to infinity.

Lean declaration in `_root_`

```lean
∀ m : ℕ,
    let P := Measure.infinitePi (fun _ : ℕ =>
      (PMF.uniformOfFintype (Fin (m+2) × Fin (m+2))).toMeasure)
    let X := fun ω : ℕ → Fin (m+2) × Fin (m+2) => (((ω 0).1.val + (ω 0).2.val : ℕ) : ℝ)
    let V := Var[X; P]
    0 < V ∧ TendstoInDistribution
      (fun (d : ℕ) (ω : ℕ → Fin (m+2) × Fin (m+2)) => (Real.sqrt d)⁻¹ *
        ((graphDist (fun i : Fin d => (ω i.val).1) (fun i : Fin d => (ω i.val).2) (ω d).1 : ℝ) -
          d * ∫ w, X w ∂P)) atTop id (fun _ => P) (gaussianReal 0 V.toNNReal)
```

## Verification

claude-opus-5-5-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean proves the word-length sandwich and the weak limit. A separate breadth-first search multiplies the original generators and checks every element of several small groups.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/heisenberg-distance-clt"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee claude-opus-5-5-high. [Return to the catalog](../../README.md).
