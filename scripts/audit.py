"""Supplementary source and axiom checks. Run after lake build."""
import json
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
cfg = json.loads((root / 'comparator.json').read_text())
challenge = root / 'CycleGap/Challenge.lean'
solution = root / 'CycleGap/Solution.lean'
expected = {'propext', 'Classical.choice', 'Quot.sound'}
assert set(cfg['permitted_axioms']) == expected
assert cfg['theorem_names'] == ['CycleGap.perimeter']
assert cfg['challenge_module'] == 'CycleGap.Challenge'
assert cfg['solution_module'] == 'CycleGap.Solution'
for path in [*root.glob('*.lean'), *root.glob('LinearCycles/*.lean'), *root.glob('CycleGap/*.lean')]:
    s = path.read_text()
    assert len(s.splitlines()) <= 10000
    if path.name == 'lakefile.lean':
        continue
    assert s.startswith('module\n'), path
    if path == challenge:
        assert len(s.splitlines()) <= 1000 and len(s.encode()) <= 102400
        assert all(t.startswith('Mathlib.') for t in re.findall(r'^public import (\S+)', s, re.M))
        continue
    assert 'CycleGap.Challenge' not in s, path
    assert not re.search(r'\b(sorry|admit|axiom|sorryAx|unsafe|native_decide|ofReduceBool)\b', s), path

def target(path):
    return path.read_text().split('theorem perimeter :',1)[1].split(':= by',1)[0]

assert target(challenge) == target(solution)
out = subprocess.run(['lake','env','lean','Audit.lean'], cwd=root, check=True,
                     text=True,stdout=subprocess.PIPE).stdout
print(out, end='')
rows = re.findall(r"^'(\S+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$",
                  out, re.M)
requests = re.findall(r'^#print axioms (\S+)$', (root / 'Audit.lean').read_text(), re.M)
assert len(rows) == len(requests) == (root / 'Audit.lean').read_text().count('#print axioms ')
for requested, (actual, _) in zip(requests, rows):
    assert actual in (requested, 'LinearCycles.' + requested), (requested, actual)
assert 'CycleGap.perimeter' in dict(rows)
for name, axioms in rows:
    assert {item.strip() for item in axioms.split(',') if item.strip()} <= expected, name
print('Passed source and axiom checks for',len(rows),'declarations.')
