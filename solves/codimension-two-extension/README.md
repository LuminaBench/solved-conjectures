# A nonmatroidal canonical extension in codimension two

**Proof** · Verified 2026-11-30 · LuminaBench

Adding a seventh point as a coloop and truncating to rank three produces a proper rank-four extension. The canonical extension has rank five and an explicit failed augmentation.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Stuart Margolis, John Rhodes, and Pedro V. Silva in [Topics in Boolean Representable Simplicial Complexes](https://arxiv.org/abs/2309.07676v1) (Problem 10.4, physical p. 54; definitions in Sections 3, 6, 9 and 10).

## Exact statement

Does a codimension-two matroid exist with a proper matroid extension even though its canonical boolean-representable extension fails the matroid axioms?

Lean declaration in `_root_`

```lean
∃ (n r H E T : ℕ) (rows : ℕ → ℕ),
    let points := List.range n
    let masks := List.range (2^n)
    let inside := fun (s t : ℕ) => s &&& t == s
    let size := fun (s : ℕ) => (points.filter (fun i => s.testBit i)).length
    let mat := fun (M : ℕ) =>
      M.testBit 0 && points.all (fun i => M.testBit (2^i)) &&
      masks.all (fun s => !M.testBit s ||
        (points.all (fun i => !s.testBit i || M.testBit (s ^^^ 2^i)) &&
         masks.all (fun t => !M.testBit t || decide (size s ≤ size t) ||
           points.any (fun i => s.testBit i && !t.testBit i && M.testBit (t ||| 2^i)))))
    let flats := masks.filter (fun t => T.testBit t)
    let J := rows (2^n-1)
    mat H = true ∧ mat E = true ∧
    masks.any (fun s => H.testBit s && size s == r) = true ∧
    masks.all (fun s => H.testBit s == (E.testBit s && decide (size s ≤ r))) = true ∧
    masks.any (fun s => E.testBit s && decide (r < size s)) = true ∧
    masks.all (fun t => T.testBit t ==
      masks.all (fun s => !H.testBit s || !inside s t || decide (r ≤ size s) ||
        points.all (fun i => t.testBit i || H.testBit (s ||| 2^i)))) = true ∧
    flats.all (fun t => masks.all (fun s => (rows t).testBit s ==
      (s == 0 || (inside s t && points.any (fun i => s.testBit i &&
        flats.any (fun u => inside u t && !u.testBit i &&
          (rows u).testBit (s ^^^ 2^i))))))) = true ∧
    masks.all (fun s => !J.testBit s || decide (size s ≤ r+2)) = true ∧
    masks.any (fun s => J.testBit s && size s == r+2) = true ∧ mat J = false
```

## Verification

claude-opus-5-5-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext]
```

Lean checks every subset, the chain-transversal recursion, both rank bounds, the extension axioms and the failed matroid predicate. A second implementation uses ordinary sets and a peeling characterization.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/codimension-two-extension"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee claude-opus-5-5-high. [Return to the catalog](../../README.md).
