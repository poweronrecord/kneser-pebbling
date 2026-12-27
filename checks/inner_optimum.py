"""Check the inner-layer relaxation for pebbling on K(9,4).

Run `python3 inner_optimum.py` with OR-Tools installed. Both caps are checked.
The root is empty and every layer-four vertex holds at most one pebble.
We exclude solutions using the row offers and selected routes of Sections
10 and 11. Other solutions may exist, so a feasible assignment need not be
unsolvable. The maximum gives an upper bound for unsolvable configurations
in this regime. The model uses no defect counts or outer-layer inequalities.
"""

from itertools import combinations, permutations

from ortools.sat.python import cp_model


ROWS = range(5)     # Elements of the complement U
INDICES = range(4)  # Elements of the root R


def pair(x, y):
    """Use one key for the two orders of an unordered pair."""
    return (x, y) if x < y else (y, x)


def build_model(cap):
    model = cp_model.CpModel()
    filled = {e: model.new_bool_var(f"S_{e}") for e in ROWS}
    model.add(sum(filled.values()) <= cap)

    # Each C load is twice its number of available pairs plus its parity.
    # A pair can supply either row, so both rows refer to the same variable.
    c_pairs, c_odd, d = {}, {}, {}
    for ef in combinations(ROWS, 2):
        for i in INDICES:
            c_pairs[ef, i] = model.new_int_var(0, 3, f"C_pairs_{ef}_{i}")
            c_odd[ef, i] = model.new_bool_var(f"C_odd_{ef}_{i}")
        for ij in combinations(INDICES, 2):
            d[ef, ij] = model.new_bool_var(f"D_{ef}_{ij}")

    # Section 10. Four units at B(e,i) would reach the root via S(e).
    # Thus each offer X, and every nonnegative summand in it, is at most 3.
    b, offer, active, positive = {}, {}, {}, {}
    for e in ROWS:
        for i in INDICES:
            b[e, i] = model.new_int_var(0, 3, f"B_{e}_{i}")
            x = offer[e, i] = model.new_int_var(0, 3, f"X_{e}_{i}")
            donors = (c_pairs[pair(e, f), i] for f in ROWS if f != e)
            model.add(x == b[e, i] + sum(donors))

            active[e, i] = model.new_bool_var(f"active_{e}_{i}")
            model.add(x >= 2).only_enforce_if(active[e, i])
            model.add(x <= 1).only_enforce_if(~active[e, i])
            positive[e, i] = model.new_bool_var(f"positive_{e}_{i}")
            model.add(x >= 1).only_enforce_if(positive[e, i])
            model.add(x == 0).only_enforce_if(~positive[e, i])

        # Two deliveries to S(e), including its initial pebble, would solve.
        model.add(filled[e] + sum(active[e, i] for i in INDICES) <= 1)

    # Section 11. Try every source f, target e and route
    # B(f,k) -> C(ef,k) -> D(ef,kj) -> C(ef,j) -> B(e,j) -> S(e).
    # Odd C loads leave one pebble after any donations of pairs. Only the
    # two C vertices and the D vertex actually used need these residuals.
    for f, e in permutations(ROWS, 2):
        ef = pair(e, f)
        for k, j in permutations(INDICES, 2):
            route = [
                active[f, k], c_odd[ef, k], d[ef, pair(k, j)],
                c_odd[ef, j], positive[e, j],
            ]
            model.add(filled[e] == 0).only_enforce_if(route)
            for i in INDICES:
                if i == j:
                    continue  # B(e,j) is already used by the route.
                if i != k:
                    # Distinct indices use disjoint supplies.
                    model.add(active[e, i] == 0).only_enforce_if(route)
                else:
                    # For i = k each active offer has at least two units.
                    # Both demands can be met iff their union has at least
                    # four units. Count the shared C pairs only once.
                    union = offer[f, k] + offer[e, k] - c_pairs[ef, k]
                    model.add(union <= 3).only_enforce_if(route + [active[e, k]])

    # Count actual loads once per vertex, independently of the offers.
    c_total = sum(2 * c_pairs[key] + c_odd[key] for key in c_pairs)
    model.maximize(sum(filled.values()) + sum(b.values()) + c_total + sum(d.values()))
    return model


def check(cap, expected):
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 0
    status = solver.solve(build_model(cap))
    if status != cp_model.OPTIMAL:
        raise RuntimeError(f"a <= {cap}: expected OPTIMAL, got {solver.status_name(status)}")

    objective = solver.objective_value
    bound = solver.best_objective_bound
    if objective != expected or bound != expected:
        raise RuntimeError(
            f"a <= {cap}: expected objective and bound {expected}, "
            f"got objective {objective} and bound {bound}"
        )
    print(f"a <= {cap}: OPTIMAL, maximum {objective:.0f} pebbles, bound {bound:.0f}")


if __name__ == "__main__":
    check(cap=4, expected=124)
    check(cap=5, expected=125)
