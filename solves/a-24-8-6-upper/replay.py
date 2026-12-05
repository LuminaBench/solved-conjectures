"""Replay with the existing Lean Lab checkout, its pinned Mathlib and an empty output directory."""
import argparse, json, os, re, subprocess, sys, tempfile
from pathlib import Path
p = argparse.ArgumentParser()
p.add_argument('--lab', type=Path, required=True, help='Lean Lab checkout containing lab/lean_run.py')
p.add_argument('--log', type=Path, required=True)
args = p.parse_args()
bundle = Path(__file__).resolve().parent
root = bundle/'lean'
lab = args.lab.resolve()
tool = lab/'lab/lean_run.py'
modules = (bundle/'build-order.txt').read_text().splitlines()
assert modules[-1] == 'Proof'
with tempfile.TemporaryDirectory(prefix='private-code-replay-', dir=os.environ.get('TMPDIR')) as tmp:
    artifacts = Path(tmp)
    env = dict(os.environ, LEAN_PATH=str(artifacts), LEAN_NUM_THREADS='2', PYTHONDONTWRITEBYTECODE='1')
    with args.log.open('w') as out:
        for name in modules:
            rel = Path(*name.split('.'))
            target = artifacts/rel.with_suffix('.olean')
            target.parent.mkdir(parents=True, exist_ok=True)
            source_root = bundle if name == "Proof" else root
            cmd = [sys.executable, '-B', str(tool), '--max-mb','3600','--timeout','180','--',
                   '-DwarningAsError=true','-R',str(source_root),'-o',str(target),str(source_root/rel.with_suffix('.lean'))]
            result = subprocess.run(cmd,env=env,cwd=lab,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            out.write(name+'\n'+result.stdout);out.flush()
            if result.returncode: raise SystemExit(name+' failed: '+result.stdout[-1100:])
        text = result.stdout
        match = re.search(r"'result' depends on axioms: \[([^\]]+)\]",text,re.S)
        assert match and {x.strip() for x in match.group(1).split(',')} <= {'propext','Classical.choice','Quot.sound'},text
        print('Replayed',len(modules),'modules.',match.group(0))
