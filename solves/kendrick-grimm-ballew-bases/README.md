# When Grimm–Ballew bases give the same Young graph

**Proof and counterexample** · Verified 2026-12-11 · LuminaBench

Kendrick asked whether a family of bases gives the same graph of digit carries. The answer is yes for every genuine three-digit output. The printed construction also allows a leading zero, which removes every starting edge. The graphs agree exactly when the two leading digits are both positive or both zero. In bases 8 and 23 at multiplier 4 the leading digits are 0 and 1, so the unrestricted assertion fails.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by L. H. Kendrick in [Young Graphs: 1089 et Al.](https://arxiv.org/abs/1410.0106v3) (Section 6.1, Conjecture 6 on page 21 of v3. Published as Conjecture 42, pages 25–26 of JIS 18 (2015), Article 15.9.7.).

## Exact statement

Fix coprime positive u, v and m with m ≥ v+1, m > u+1, (m−1) dividing v²−u² and gcd(m+1,v)=1. Set k=(v²−mu²)/(m−1). For each choice u(m+1)M−vN=1 and g=(m²−1)t−mNu+vM(m+1)>m write A=vt+kM. For any two such outputs (g,A) and (h,B), Y(g,m) and Y(h,m) are isomorphic if and only if (A>0) ↔ (B>0). In particular they are isomorphic when both outputs have three digits. The theorem also refutes the statement with only g,h>m and no leading-digit condition.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The exact checker builds and prunes the carry graphs for 580 bases from all 145 parameter triples through multiplier 20. It compares 870 pairs, detects 46 zero-leading outputs, varies the Bézout solution and rejects a relaxed starting-edge rule.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/kendrick-grimm-ballew-bases"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.3-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
