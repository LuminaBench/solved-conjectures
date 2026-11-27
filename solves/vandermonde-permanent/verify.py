"""Independently compute the square-modulus permanent and its Fourier minor.

Use --full-signs to sum all 2^35 normalized Glynn sign configurations too.
"""
import argparse
from itertools import permutations
import json
from math import prod
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

def direct(n):
    return sum(prod((i + 1) ** j for i, j in enumerate(order))
               for order in permutations(range(n - 1)))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full-signs", action="store_true")
    args = parser.parse_args()
    assert [direct(n) for n in (3, 4, 5)] == [3, 48, 6160]
    assert 37 > 1 and 37 % 4 != 2 and 37 % 3 == 1
    src = Path(__file__).resolve().parent
    primes = [5, 13, 17, 29, 37]
    with TemporaryDirectory() as tmp:
        def run(name, argv):
            exe = Path(tmp) / name
            subprocess.run(["c++", "-std=c++17", "-O3", str(src / (name + ".cpp")),
                            "-o", str(exe)], check=True)
            return subprocess.check_output([str(exe), *map(str, argv)], text=True)
        original = run("per-direct", primes)
        reduced = run("per-split", primes)
        residues = {int(p): int(v) for p, v in re.findall(r"^(\d+) mod \d+ residue (\d+)", original, re.M)}
        minors = {int(p): (int(m), int(r)) for p, m, r in re.findall(
            r"^(\d+) minor (\d+) character \d+ permanent modulo p\^2 (\d+)", reduced, re.M)}
        assert set(residues) == set(minors) == set(primes)
        assert all(residues[p] == minors[p][1] for p in primes)
        assert residues[5] == direct(5) % 25 and residues[29] == 464
        assert minors[37] == (5, 1110) and residues[37] == 1110
        report = dict(n=37, minor_order=35, minor_mod_37=5, matrix_order=36,
                      permanent_mod_1369=1110, published_control_p29=464)
        if args.full_signs:
            blocks = [tuple(map(int, row.split())) for row in
                      run("per-raw", [24, 2048, 4]).splitlines()]
            assert sorted(i for i, _ in blocks) == list(range(2048))
            assert all(0 <= v < 1369 for _, v in blocks)
            signed = sum(x for _, x in blocks) % 1369
            assert signed == 555 and signed * pow(2**35, -1, 1369) % 1369 == residues[37]
            report.update(raw_sign_vectors=2**35, signed_residue=signed)
        print(json.dumps(report, sort_keys=True))

if __name__ == "__main__":
    main()
