"""Supplementary source and axiom checks. Run after lake build."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
cfg = json.loads((root / 'comparator.json').read_text())
challenge = root / 'CycleGap/Challenge.lean'
solution = root / 'CycleGap/Solution.lean'
assert 'public import LinearCycles\n' in solution.read_text()
expected = {'propext', 'Classical.choice', 'Quot.sound'}
assert set(cfg['permitted_axioms']) == expected
assert cfg['theorem_names'] == ['CycleGap.linear', 'CycleGap.perimeter']
assert cfg['challenge_module'] == 'CycleGap.Challenge'
assert cfg['solution_module'] == 'CycleGap.Solution'
# Include all local modules in the additional private-declaration audit.
library_check = root / 'scripts/CheckLibrary.lean'
modules = {'CycleGap.Solution', 'LinearCycles'}
modules.update('LinearCycles.' + path.stem for path in root.glob('LinearCycles/*.lean'))
# The older library is a byte-for-byte snapshot of the modules imported
# from the pinned release. The digest includes relative paths and contents.
snapshot = hashlib.sha256()
vendored = sorted((root / 'DirectedCycles').glob('*.lean'))
assert len(vendored) == 1049
for path in vendored:
    rel = path.relative_to(root).as_posix()
    data = path.read_bytes()
    assert not path.is_symlink() and data.startswith(b'module\n')
    assert len(data.splitlines()) <= 10000
    snapshot.update(rel.encode() + b'\0' + hashlib.sha256(data).digest())
    modules.add('DirectedCycles.' + path.stem)
assert snapshot.hexdigest() == 'e5582bd363fdf50c7e3ad7d2fb3dd452ef8e6a6d621493c930de5eacba93f66a'
print('Matched all 1,049 imported modules to the pinned source digest.', flush=True)
imports = re.findall(r'^import all (\S+)$', library_check.read_text(), re.M)
assert sorted(imports) == sorted(modules)
for path in [*root.glob('*.lean'), *root.glob('LinearCycles/*.lean'),
             *root.glob('CycleGap/*.lean'), library_check]:
    s = path.read_text()
    assert len(s.splitlines()) <= 10000
    if path.name == 'lakefile.lean':
        continue
    assert s.startswith('module\n'), path
    if path == challenge:
        assert len(s.splitlines()) <= 1000 and len(s.encode()) <= 102400
        assert all(t.startswith('Mathlib.') for t in re.findall(r'^public import (\S+)', s, re.M))
        continue
    if path == library_check:
        # This diagnostic names the Challenge to reject it at run time.
        assert not re.search(r'(?m)^.*\bimport\b.*CycleGap\.Challenge', s)
    else:
        assert 'CycleGap.Challenge' not in s, path
    assert not re.search(r'\b(sorry|admit|axiom|sorryAx|unsafe|native_decide|ofReduceBool)\b', s), path

def target(path, name):
    return path.read_text().split(f'theorem {name} :',1)[1].split(':= by',1)[0]

for name in cfg['theorem_names']:
    short = name.split('.')[-1]
    assert target(challenge, short) == target(solution, short)
assert challenge.read_text().count('  sorry\n') == len(cfg['theorem_names'])
out = subprocess.run(['lake','env','lean','Audit.lean'], cwd=root, check=True,
                     text=True,stdout=subprocess.PIPE).stdout
print(out, end='')
rows = re.findall(r"^'(\S+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$",
                  out, re.M)
requests = re.findall(r'^#print axioms (\S+)$', (root / 'Audit.lean').read_text(), re.M)
assert len(rows) == len(requests) == (root / 'Audit.lean').read_text().count('#print axioms ')
for requested, (actual, _) in zip(requests, rows):
    assert actual in (requested, 'LinearCycles.' + requested), (requested, actual)
assert set(cfg['theorem_names']) <= set(dict(rows))
for name, axioms in rows:
    assert {item.strip() for item in axioms.split(',') if item.strip()} <= expected, name
print('Passed source and axiom checks for', len(rows), 'named declarations.', flush=True)
subprocess.run(['lake', 'env', 'lean', 'scripts/CheckLibrary.lean'], cwd=root, check=True)
