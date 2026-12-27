"""Repeat the fifteen samples. Build ./stress as described in README.md."""
import json
import re
import subprocess
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
root = Path(__file__).resolve().parent
settings = [(-1,-1)] + [(k,0) for k in range(7)] + [(1,a) for a in range(1,6)] + [(0,5),(0,4)]
misses = []
frozen = 0
for batch, (piles,a) in enumerate(settings):
    args = [str(root/'stress'), '125', '5000000', str(53+batch), str(piles), str(a)]
    result = subprocess.run(args, check=True, text=True, capture_output=True)
    lines = result.stdout.splitlines()
    print(lines[-1], flush=True)
    match = re.search(r'frozen (\d+), other unresolved (\d+)$',lines[-1])
    assert match and len(lines)-1 == int(match[2])
    frozen += int(match[1])
    for row in lines[:-1]:
        assert row.startswith('X ')
        misses.append(list(map(int,row.split()[1:])))
expected = json.loads((root/'witnesses.json').read_text())
assert [case['p'] for case in expected] == misses and frozen == 1971
print('All 75 million draws reproduced. Run replay.py to check the four remaining routes.')
