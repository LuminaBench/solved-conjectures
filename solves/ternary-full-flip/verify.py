"""Independently enumerate ternary words and replay every finite routing certificate."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess

package = Path(__file__).resolve().parent
with TemporaryDirectory() as folder:
    dest = Path(folder)
    programs = []
    for name in ("bases", "checkcert"):
        exe = dest / name
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O2",
                        str(package / (name+".cpp")), "-o", str(exe)], check=True)
        programs.append(exe)
        subprocess.run([str(exe), str(dest)], check=True)
    control = dest / "base-5.bin"
    initial = control.read_bytes()
    control.write_bytes(bytes([255]) + initial[1:])
    result = subprocess.run([str(programs[-1]), str(dest)], capture_output=True)
    if result.returncode != 4:
        raise RuntimeError("the invalid first entry was not rejected")
    print("Invalid move byte rejected. All widths 5 through 16 and all local charge bounds passed.")
