# Computational checks

These optional programs support inspection of the arguments. The Lean proof imports none of them. Run the commands below from this directory. The numbers refer to the sections of the nine-page paper.

## Finite cases and move replay

Use Python 3.10 or later, with assertions enabled.

```sh
python3 check_126.py
python3 check_125.py
python3 replay.py
```

The first script builds the graph and tests parity, pile locations, legal routes and the inner count. It also checks the weaker inequalities used in the original direct proof of 126. The second uses that graph to check all 1,770 pairs of pile locations, the strengthened gain of 44, the four possible recipients and 96 single-pile cases at 125. The third replays four solutions move by move using only the two rules of adjacency and pebble supply.

## Optimization of the inner count

Use a virtual environment with OR-Tools. The following commands were tested with Python 3.13 and OR-Tools 9.15.6755.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install ortools==9.15.6755
.venv/bin/python inner_optimum.py
```

The solver maximizes total load with binary outer loads and selected delivery routes forbidden. The optima are 124 with at most four occupied target neighbours and 125 when all five are allowed. The model uses the row and route conditions of §§10–11 without imposing the defect inequalities of §§12–14. It may admit solvable configurations. The two upper bounds are sharp because a configuration with one pebble on every vertex except the target and, optionally, one neighbour attains each bound.

## Sampled distributions

On macOS or Linux, compile the two C++ programs using a recent Clang or GCC.

```sh
c++ -O3 -std=c++17 test_configurations.cpp -o test_configurations
./test_configurations 126 10000 21 1
c++ -O3 -std=c++17 stress125.cpp -o stress
./stress 125 10000 55 1 0
```

Each simulated move checks disjointness and sufficient supply. These strategies can stop without finding a solution even when one exists. Draws may repeat.

For the 125-pebble experiment, the sampler chooses an initial outer pile count, then adjusts the number of occupied target neighbours. This can change the pile count. The following command runs all 15 batches of 5 million draws and compares the missed cases with the stored witnesses.

```sh
python3 run_sample.py
```

There were 1,971 frozen draws. Four other draws required a separate solver. The moves in [witnesses.json](witnesses.json) solve them in 7, 11, 8 and 7 moves. They can be checked with replay.py without running the large experiment.

The following reproduces the 160 million trials at 126. The fourth argument selects a mixed batch or the exact number of outer piles. All trials found a legal solution.

```sh
for seed in 21 22 23 24; do
  for piles in -1 0 1 2 3 4 5 6; do
    ./test_configurations 126 5000000 "$seed" "$piles" || exit 1
  done
done
```
