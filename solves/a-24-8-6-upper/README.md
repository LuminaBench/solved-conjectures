# An upper bound of 88 for binary constant-weight codes with parameters (24, 8, 6)

LuminaBench · Lean 4.33.1

Every finite set of binary vectors of length 24, each of Hamming weight 6, whose distinct members have Hamming distance at least 8 has cardinality at most 88. The live table gave 78–92 on 5 December 2026. [Brouwer's table](https://aeb.win.tue.nl/codes/Andw.html#d8)

[Manuscript](paper.pdf) · [TeX](paper.tex) · [Raw proposition](Spec.lean) · [Lean theorem](Proof.lean) · [Certificate checker](verify.py) · [Blind audit and verification](verification.txt)

## Reproduction

Use a Lean Lab checkout with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Set `LAB_DIR` by sourcing that checkout's `env.sh`. Run these commands from this directory.

```sh
python3 -B verify.py
python3 -B replay.py --lab "$LAB_DIR" --log replay.log
```

The replay compiles the modules in [dependency order](build-order.txt) into a new empty directory, with two threads and warnings treated as errors. [The source modules](lean/) include Tripodo's adapted cycle and moment argument and its [Apache 2.0 licence](lean/LICENSE-Tripodo.txt). [Original source](https://github.com/jjtripodo-lgtm/symconf93-lean/tree/f0d8054c14bd20f5f42b4827a5c554be0b81aa72)

The checker enumerates the two cyclic representatives and checks every group and all 4,703 pairs within the groups for each representative. The two partitions use masks [17673](groups-17673.txt) and [18513](groups-18513.txt).
