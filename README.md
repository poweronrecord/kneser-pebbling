# The unique losing position on K(9,4)

**Power on Record · 27 December 2026 · Formal proof in Lean 4**

[Read the nine-page proof](Kneser-pebbling.pdf) · [Inspect the final theorems](Kneser/Final.lean#L237-L270) · [Check the game rules](Kneser/Model.lean) · [View the audit](audit.txt)

<img align="right" width="172" src="the-frozen-position.png" alt="The frozen position, with an empty target at the centre and 125 pebbles in four distance layers.">

**Fix a target. With 125 pebbles, there is exactly one way to lose.** Leave the target empty and put one pebble on each of the other 125 vertices. Every other distribution of that size can reach the target.

The pebbling number follows immediately. If 126 pebbles could lose, removing any one pebble would leave the unique losing position. The original position would have a pair on a graph otherwise occupied everywhere except the target. That pair can travel along a shortest path to the target, a contradiction. Thus **$\pi(K(9,4))=126$**.

## The game

The 126 vertices are the four-element subsets of a nine-element set. Two vertices are neighbours when the subsets are disjoint. A move consumes two pebbles at a vertex and creates one at a neighbour. A win means a legal sequence can put at least one pebble on the chosen target. The target may be occupied from the start.

The emblem shows the losing position. The open mouth is the empty target. Two eyes, two cheeks and a chin mark its five neighbours. The three rings hold 20, 40 and 60 pebbles, one for each vertex at distances two, three and four.

## A human-directed AI investigation

Power on Record directed the investigation. Codex developed the initial proof and formalized the model, geometry, symmetry and inner count. Claude Opus proposed the stronger uniqueness question. Codex and Opus tested the critical cases and developed the new counting arguments. Opus completed the formal derivation. Codex simplified the last counting step, prepared the manuscript and repeated the formal checks.

Lean 4.37.1 checked both results. Independent human review is pending. A useful place to start is the correspondence between the game above and the [formal definitions](Kneser/Model.lean), especially the supply requirement before subtraction and the quantifiers over targets and configurations.

## What Lean proves

In the namespace `Kneser.Final`, the declarations in [Final.lean](Kneser/Final.lean) have the following statements.

```lean
theorem exactly_one (r : Vertex) (p : Config) :
    (total p = 125 ∧ ¬ Solvable r p) ↔ p = locked r

theorem exact126 : ExactPebblingNumber 126
```

The first is an equivalence **for each target**. The second includes every smaller total in its minimality statement. Both conclusions are unconditional. They depend on the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. The project contains no admitted proofs, custom axioms or uses of `native_decide`.

## Reproduce the formal checks

The [pinned Lean toolchain](lean-toolchain) is 4.37.1. The project uses only Lean and its standard library. Run the following in a fresh checkout. Some checks use substantial kernel reduction and may take several minutes.

```sh
lake build
lake env lean Audit.lean
lake env leanchecker -v Kneser
```

The first command builds the project. The second displays the game definitions, theorem types and axiom dependencies. Compare its output with [audit.txt](audit.txt). The third replays the project modules with Lean's checker.

For an additional check of the exported declarations with [Nanoda](https://github.com/ammkrn/nanoda_lib), the configuration in [nanoda.json](nanoda.json) restricts the allowed axioms to the three listed above. From the project root, with the exporter and checker installed, run

```sh
lake env leanexport Kneser.Final -- Kneser.Final.exact126 Kneser.Final.exactly_one > export.txt
nanoda_bin nanoda.json
```

## How the proof works

| Part | Argument |
| --- | --- |
| [Graph](Kneser/Geometry.lean), [scope](Kneser/Scope.lean) and [symmetry](Kneser/Symmetry.lean) | The labels enumerate the four-subsets exactly once. Legal moves agree with a separate balance-based specification. Relabelling permits a fixed target. |
| [Flow](Kneser/Flow.lean), [tree](Kneser/Tree.lean) and [branches](Kneser/Branches.lean) | A funded plan delivering to the target implies a legal solution. Superfluous moves may be discarded. The five branch experiments use separate copies of the initial configuration. |
| [Group](Kneser/Group.lean), [bound](Kneser/Bound.lean) and [grid](Kneser/Grid.lean) | Parity choices force empty vertices in the final branch loads. Summing their weights limits the number of outer piles. |
| [Two](Kneser/Two.lean), [one](Kneser/One.lean), [total](Kneser/Total.lean) and [large](Kneser/Large.lean) | Two or more piles exceed the budget. A single large pile is excluded by a separate argument tracking its possible destinations. |
| [Crossing routes](Kneser/Cross.lean), [row offers](Kneser/RowBridge.lean) and [inner count](Kneser/Inner.lean) | The proof accounts for pairs offered to two rows. Blocking each feasible delivery costs pebbles. |
| [Equality](Kneser/Equality125.lean) and [conclusion](Kneser/Final.lean) | Equality forces all five target neighbours to be occupied. A further route excludes any remaining concentration in the third layer. |

The formal argument and the paper use different intermediate estimates in places. The earlier conditional reduction in [Reduction.lean](Kneser/Reduction.lean) records a previous proof strategy. The final proof establishes the crossing routes directly and bypasses the earlier outer hypothesis. The [optional numerical checks](checks/README.md) are independent of the Lean build.

## Earlier bounds

[Clarke, Hochberg and Hurlbert, Question 4.1 (1997)](https://glennhurlbert.github.io/Papers/PDTGPPpub.pdf#page=9) asked a general question about Class 0 Kneser graphs. This answers one case. It leaves the general problem and the separate two-pebbling question open.

Hurlbert and Seddiq proved the analogous uniqueness result for the Petersen graph K(5,2). For each fixed target, the only unsolvable distribution of nine pebbles places one pebble on every other vertex. The result appears as [Claim A in the proof of Lemma 16, p. 172](https://glennhurlbert.github.io/Papers/TPCpub.pdf#page=11) of *On the Target Pebbling Conjecture* (2024). The [10 May 2021 preprint (v2, p. 11)](https://arxiv.org/pdf/2011.10623v2#page=11) already contains the claim.

| Source | Reported upper bound on this graph |
| --- | ---: |
| [Adauto et al., LATIN 2024, Theorem 8](https://doi.org/10.1007/978-3-031-55601-2_4) | 141 |
| [Akdogan and Yerger, 22 December 2026, Theorem 10](https://arxiv.org/abs/2612.37687v1) | 139 |
| [Jung, 25 December 2026](https://doi.org/10.5281/zenodo.25627205) | 132 |
| [Ceballos Rastello, 26 December 2026](https://doi.org/10.5281/zenodo.25655985) | 131 |

The proof relies on none of these numerical bounds. We make no priority claim. Corrections and independent reproductions are welcome.
