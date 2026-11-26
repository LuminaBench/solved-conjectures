# A rank-four counterexample to two spectral graph conjectures

**Disproved** · Verified 2026-11-26 · LuminaBench

One graph on 102 vertices has second adjacency eigenvalue 17. Its rank is 4, so both conjectures predict a maximum of 16.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Elie Duhamel and Tristan Cazenave in [Lemmas and Conjectures in Spectral Graph Theory](https://arxiv.org/abs/2611.03879v1) (§8, entries 631 and 642 in the Duhamel–Cazenave registry accompanying Cazenave’s report).

## Exact statement

For a finite simple undirected connected graph with at least two vertices, let $A$ be its ordinary adjacency matrix, $r$ its real rank, and $\lambda_2$ its second largest eigenvalue counted with multiplicity. Entry **631** conjectures $\lambda_2\le 2^r$. Entry **642** conjectures $\lambda_2\le r^2$. Both rows are marked *ouverte* in the [authors’ registry](https://www.lamsade.dauphine.fr/~cazenave/papers/preuves_spectrales.zip).

Take four independent sets of sizes 34, 17, 17 and 34. Join every vertex to every vertex of the next set along the path. The graph has 1,445 edges and spectrum $34,17,0^{(98)},-17,-34$. Thus $r=4$ and $17>16=2^4=4^2$. The Lean theorems `SpectralRankBounds.disprove631` and `SpectralRankBounds.disprove642` separately negate the two universal claims.

The construction uses the classical scaling of adjacency eigenvalues under a uniform graph blow-up. The result here is the verified disposition of these two numbered corpus entries. [Oliveira, de Lima and Nikiforov, Proposition 1](https://arxiv.org/abs/1412.0319).

Lean declaration in `SpectralRankBounds`

```lean
theorem witness_invariants : witnessGraph.Connected ∧ (witnessGraph.adjMatrix ℝ).rank = 4 ∧
    second witnessGraph (by decide) = 17
```

<picture><source media="(prefers-color-scheme: dark)" srcset="../../assets/figures/spectral-rank-bounds-dark.svg"><source media="(prefers-color-scheme: light)" srcset="../../assets/figures/spectral-rank-bounds-light.svg"><img src="../../assets/figures/spectral-rank-bounds-light.svg" alt="Each filled block joins two consecutive cells completely. The four cell sizes are 34, 17, 17 and 34." width="100%"></picture>

Each filled block joins two consecutive cells completely. The four cell sizes are 34, 17, 17 and 34.

## Verification

Gemini 4 Neon passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'SpectralRankBounds.witness_invariants' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The independent checker verifies eight complete graphs and the three-vertex path, builds the full 102 × 102 matrix, and recovers its rank and characteristic polynomial by rational elimination and integer traces.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/spectral-rank-bounds"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Discovery, formalization and audit by GPT-6.2 Astra and Gemini 4 Neon. [Return to the catalog](../../README.md).
