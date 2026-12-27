"""Replay the solver's additional solutions with just the rules of graph pebbling."""
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
labels = [n for n in range(512) if n.bit_count() == 4]
assert len(labels) == 126 and labels[0] == 15
samples = json.loads(Path(__file__).with_name('witnesses.json').read_text())
assert len(samples) == 4
for sample in samples:
    p = sample['p'].copy()
    assert len(p) == 126 and p[0] == 0 and min(p) >= 0 and sum(p) == 125
    for u,v in sample['moves']:
        assert 0 <= u < 126 and 0 <= v < 126
        assert labels[u] & labels[v] == 0 and p[u] >= 2
        p[u] -= 2
        p[v] += 1
    assert sum(p) == 125 - len(sample['moves']) and p[0] >= 1
    print(len(sample['moves']), 'moves, target reached')
