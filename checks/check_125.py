"""Finite local checks for the two outer cases at n=125.

Use Python 3.10+ with assertions enabled. Keep check_126.py alongside this file.
"""
from pathlib import Path
import runpy
from itertools import combinations, product
from collections import Counter

if not __debug__: raise RuntimeError('Assertions must be enabled')
project = Path(__file__).resolve().parent
base = runpy.run_path(str(project/'check_126.py'))
R, U = base['R'], base['U']
outer, leaf_maps = base['branch_test']()
adj = base['adj']
_, _, Bs, Cs, Ds = base['layers']()

# The gain for two active parents, with the tight simple-graph bound at r=2.
for r in range(1,13):
    for mult in range(1,8):
        cap = min(7*r, mult * min(2*r, r*(r+1)//2))
        bonus = 0 if mult==1 else 4 if mult==2 else 8
        g = 7*(4*r+bonus) - 4*cap
        assert g >= (24 if r==1 else 44)

# The reserved pairs from two selected piles can force exclusive even targets.
n=0
for piles in combinations(outer, 2):
    awarded = 0
    for lm in leaf_maps:
        parents = {v for v in piles if v not in lm}
        leaves = [v for v in piles if v in lm]
        candidates = [lm[v] - parents - set().union(*(lm[w] for w in leaves if w!=v)) for v in leaves]
        assert all(candidates)
        targets = [next(iter(c)) for c in candidates]
        assert len(set(targets).union(parents))==2
        for parity in product(range(2),repeat=len(targets)):
            dest=[target if p else next(iter(lm[leaf]-{target}))
                  for p, target, leaf in zip(parity,targets,leaves)]
            assert all((p+dest.count(t))%2==0 for p,t in zip(parity,targets))
        awarded += len(targets)
    assert awarded==6
    n+=1
print('Exclusive targets:', n, 'pairs of piles')

# 2H is the sum of the five local counts of empty parents. Any H_e >=4
# contributes at least 48, and only parity beyond 4 matters for a lower bound.
score=lambda x: 12*x+(44 if x==0 else 24 if x<4 else 0)
margin=min(sum(map(score,hs))+16*6-280 for hs in product(range(6),repeat=5) if sum(hs)%2==0)
assert margin==4
print('Smallest certified excess above 280:',margin)

# One pile. Two different possible parents give four C endpoints, disjoint
# as sets of vertices. Within each pair, the B destinations are distinct.
for e, lm in zip(U,leaf_maps):
    for v,pair in lm.items():
        edges = [adj[p]&Cs for p in pair]
        assert all(len(ed)==2 for ed in edges)
        assert not edges[0]&edges[1]
        grouped_B = [{b for c in ed for b in adj[c]&Bs if e in b} for ed in edges]
        assert len(grouped_B[0])==2 and grouped_B[1]==grouped_B[0]
# Q=3. Encode only the C and B parities. The background B vector already
# includes the contribution from every initial C pair.
q3min=100
for c in product(range(2),repeat=4):
    for b in product(range(2),repeat=2):
        options=[]
        for i in range(4):
            cp=list(c)
            bp=list(b)
            bp[i%2]^=cp[i]
            cp[i]^=1
            options.append(2+4*cp.count(0)+8*bp.count(0))
        q3min=min(q3min,max(options))
assert q3min>=10
print('Q=3 local minimum over 64 parity vectors:',q3min)
hist=Counter()
for m in range(4,16):
    k=m//2
    for states in product(range(2),repeat=3):
        t=states.count(0)
        base_slack=8*min(k,3)+3*t
        high=39+m-t
        for x,y in combinations(states,2):
            q=k+x+y
            assert 0<=2-x<=k and y+k-(2-x)==q-2
            if q==3:
                assert 0<=1-x<=k and y+k-(1-x)==2
                local=10
            else:
                local=2+2*int(q%2==0)+4*(1+int(q>=4))+4*min(2,max(0,(q-2)//2-1))
            assert local>=(8+2*(x+y) if k==2 else 10)
            assert q<6 or local>=14
            base_slack+=local
        assert base_slack>high
        hist[base_slack-high]+=1
print('Single-pile cases:',sum(hist.values()),'smallest excess',min(hist))
