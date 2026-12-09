#!/usr/bin/env python3
"""Exact finite checks for online pattern paintability (Python 3.8 or later).

With no arguments, print a deterministic JSON report. With --check, compare
that report byte for byte with verification_summary.json beside this file.
All checks use the standard library. General statements are proved in paper.tex.
"""

import argparse
import json
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import ceil, comb, isqrt, prod
from pathlib import Path
from random import Random


def submasks(mask):
    sub = mask
    while True:
        yield sub
        if sub == 0:
            return
        sub = (sub - 1) & mask


def block_value(budgets):
    return Fraction(min(budgets), prod(budgets))


def firing_outcomes(budgets, offer):
    """Positive-probability firing masks and their integer weights over prod(h)."""
    after = tuple(h - ((offer >> i) & 1) for i, h in enumerate(budgets))
    for hits in submasks(offer):
        weight = prod(1 if hits & (1 << i) else h for i, h in enumerate(after))
        if weight:
            yield hits, after, weight


def block_checks():
    cases = strict = 0
    for size in range(2, 7):
        full = (1 << size) - 1
        for budgets in combinations_with_replacement(range(1, 6), size):
            denominator = prod(budgets)
            for offer in range(full + 1):
                total = Fraction(0)
                mass = 0
                for hits, after, weight in firing_outcomes(budgets, offer):
                    mass += weight
                    if hits == full:
                        total += weight
                    elif hits == 0:
                        total += weight * block_value(after)
                after = [h - ((offer >> i) & 1) for i, h in enumerate(budgets)]
                assert mass == denominator
                assert total == min(after) + int(offer == full)
                assert total / denominator <= block_value(budgets)
                strict += total < min(budgets)
                cases += 1

    joint = 0
    for budgets in product(range(1, 4), repeat=4):
        for offer in range(16):
            total = Fraction(0)
            for hits, after, weight in firing_outcomes(budgets, offer):
                risk = Fraction(1)
                for offset in (0, 2):
                    pair_hits = (hits >> offset) & 3
                    if pair_hits == 0:
                        risk *= block_value(after[offset:offset + 2])
                    elif pair_hits != 3:
                        risk = Fraction(0)
                total += weight * risk
            assert total / prod(budgets) <= block_value(budgets[:2]) * block_value(budgets[2:])
            joint += 1
    return {"offers": cases, "strict": strict, "disjoint_pair_laws": joint}


def batch_checks(size, largest_budget):
    """Enumerate entry-level outcomes of an injective relation of every size."""
    cases = 0
    for budgets in product(range(1, largest_budget + 1), repeat=size):
        for packet in product(*(range(h + 1) for h in budgets)):
            after = tuple(h - s for h, s in zip(budgets, packet))
            # -1 denotes no entry, with its actual multiplicity.
            choices = [[(-1, h)] + [(j, 1) for j in range(s)]
                       for h, s in zip(after, packet)]
            # All relations with m tuples are equivalent under permutations
            # within fibers. Use a different cyclic order at each site.
            tuples = [tuple((t + i) % s for i, s in enumerate(packet))
                      for t in range(min(packet))]
            entry_mass = dict.fromkeys(tuples, 0)
            empty_contribution = Fraction(0)
            for outcome in product(*choices):
                entries, weights = zip(*outcome)
                weight = prod(weights)
                if not weight:
                    continue
                if all(entry == -1 for entry in entries):
                    empty_contribution = weight * block_value(after)
                elif entries in entry_mass:
                    entry_mass[entries] += weight
            assert empty_contribution == min(after)
            contributions = 0
            for m in range(len(tuples) + 1):
                if m:
                    contributions += entry_mass[tuples[m - 1]]
                exact = Fraction(empty_contribution + contributions, prod(budgets))
                assert exact == Fraction(min(after) + m, prod(budgets)) <= block_value(budgets)
                cases += 1
    return cases


def polynomial_table(neighbors, weights):
    """Q on every induced index set by one-index deletion."""
    values = [Fraction(1)] * (1 << len(neighbors))
    for mask in range(1, len(values)):
        bit = mask & -mask
        i = bit.bit_length() - 1
        rest = mask ^ bit
        values[mask] = values[rest] - weights[i] * values[rest & ~neighbors[i]]
    return values


def graph_masks(size):
    pairs = list(combinations(range(size), 2))
    for mask in range(1 << len(pairs)):
        neighbors = [0] * size
        for j, (u, v) in enumerate(pairs):
            if mask & (1 << j):
                neighbors[u] |= 1 << v
                neighbors[v] |= 1 << u
        yield neighbors


def support_checks():
    supports = [0b0011, 0b0110, 0b1100, 0b1001, 0b1111, 0b1111]
    weights = [Fraction(1, 18 ** (2 if s == 15 else 1)) for s in supports]
    z = Fraction(3, 2)
    for v in range(4):
        assert sum(p * z ** bin(s).count("1") for p, s in zip(weights, supports)
                   if s & (1 << v)) <= z - 1
    neighbors = [sum(1 << j for j, t in enumerate(supports) if j != i and s & t)
                 for i, s in enumerate(supports)]
    values = polynomial_table(neighbors, weights)
    for events in range(len(values)):
        for ground in range(16):
            active = sum(1 << i for i, s in enumerate(supports)
                         if events & (1 << i) and not s & ~ground)
            assert values[active] > 0
            for v in range(4):
                if ground & (1 << v):
                    before = sum(1 << i for i, s in enumerate(supports)
                                 if active & (1 << i) and not s & (1 << v))
                    assert z * values[active] >= values[before]
    # Boundary equality in the load test for two different indices on one support.
    assert 2 * Fraction(1, 8) * 2 ** 2 == 2 - 1
    assert min(polynomial_table([2, 1], [Fraction(1, 8)] * 2)) > 0
    return len(values) * 16


def polynomial_checks():
    size = 4
    universe = (1 << size) - 1
    weights = [Fraction(i + 1, 24) for i in range(size)]
    graphs = boundaries = 0
    for neighbors in graph_masks(size):
        graphs += 1
        q = polynomial_table(neighbors, weights)
        assert min(q) > 0
        for mask in range(1, universe + 1):
            for sub in submasks(mask):
                for i in range(size):
                    bit = 1 << i
                    if sub & bit:
                        assert q[sub] * q[mask ^ bit] >= q[mask] * q[sub ^ bit]
            clique = [i for i in range(size) if mask & (1 << i)]
            if any(not neighbors[i] & (1 << j) for i, j in combinations(clique, 2)):
                continue
            outside = universe ^ mask
            boundary = q[outside] / sum(weights[i] * q[outside & ~neighbors[i]]
                                        for i in clique)
            for scale in (boundary - Fraction(1, 100), boundary, boundary + Fraction(1, 100)):
                changed = [w * scale if mask & (1 << i) else w
                           for i, w in enumerate(weights)]
                assert (min(polynomial_table(neighbors, changed)) > 0) == (scale < boundary)
                boundaries += 1
    return {"four_index_graphs": graphs, "clique_boundary_tests": boundaries,
            "event_ground_pairs": support_checks()}


def conditional_transfer_checks():
    """Use correlated binary risks. Condition on all outside coordinates jointly."""
    tested = feasible = 0
    for neighbors in graph_masks(3):
        for law in range(1, 256):
            atoms = [atom for atom in range(8) if law & (1 << atom)]
            weights = []
            for i in range(3):
                outside = 7 & ~(neighbors[i] | (1 << i))
                groups = {}
                for atom in atoms:
                    group = groups.setdefault(atom & outside, [])
                    group.append((atom >> i) & 1)
                weights.append(max(Fraction(sum(group), len(group)) for group in groups.values()))
            q = polynomial_table(neighbors, weights)
            tested += 1
            if min(q) <= 0:
                continue
            feasible += 1
            # For binary risks the truncated polynomial is the indicator that
            # all risks in the set vanish.
            masses = [sum(not atom & mask for atom in atoms) for mask in range(8)]
            assert masses[7] > 0
            for mask in range(1, 8):
                for i in range(3):
                    if mask & (1 << i):
                        smaller = mask ^ (1 << i)
                        assert masses[mask] * q[smaller] >= masses[smaller] * q[mask]
    assert feasible > 0
    return {"graph_law_pairs": tested, "strictly_feasible_pairs": feasible}


def incidence_checks():
    n = 6
    edges = list(combinations(range(n), 2))
    masks = [0, 32767, 21845, 18781, 30199]
    masks.extend((seed * 17683 + 7253) % (1 << len(edges)) for seed in range(60))
    thresholds = (2, Fraction(5, 2), 3, 4, 5)
    mixed = 0
    for mask in masks:
        neighbors = [set() for _ in range(n)]
        for j, (u, v) in enumerate(edges):
            if mask & (1 << j):
                neighbors[u].add(v)
                neighbors[v].add(u)
        d = max(map(len, neighbors))
        paths = {j: [0] * n for j in (1, 2, 3)}
        cycles = {2: [], 3: []}
        for j in paths:
            for route in permutations(range(n), 2 * j):
                if route[0] > route[-1] or any(v not in neighbors[u] for u, v in zip(route, route[1:])):
                    continue
                for v in route:
                    paths[j][v] += 1
                if (j >= 2 and route[-1] in neighbors[route[0]]
                        and route[0] == min(route) and route[1] < route[-1]):
                    cycles[j].append(route)
        for v in range(n):
            assert all(paths[j][v] <= j * d ** (2 * j - 1) for j in paths)
            assert paths[2][v] <= 2 * d * (d - 1) ** 2
            assert 2 * sum(v in route for route in cycles[3]) <= d ** 5
        codegree = {(v, w): len(neighbors[v] & neighbors[w]) for v, w in edges}
        for h in thresholds:
            heavy = {pair for pair, count in codegree.items() if count >= h}
            light_squares = [route for route in cycles[2]
                             if tuple(sorted(route[::2])) not in heavy
                             and tuple(sorted(route[1::2])) not in heavy]
            for v in range(n):
                partners = sum(v in pair for pair in heavy)
                squares = sum(v in route for route in light_squares)
                mass = sum(count for pair, count in codegree.items() if v in pair)
                assert h * partners + 2 * Fraction(squares, h) <= mass <= d * (d - 1)
                mixed += bool(partners and squares)
    assert mixed > 0
    return {"six_vertex_graphs": len(set(masks)), "thresholds_per_graph": len(thresholds),
            "site_threshold_cases_with_heavy_pairs_and_light_squares": mixed}


def ceil_root(radicand, power):
    """Smallest nonnegative integer t for which t**power >= radicand."""
    if radicand == 0:
        return 0
    lo, hi = 0, 1
    while hi ** power < radicand:
        hi *= 2
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid ** power < radicand:
            lo = mid
        else:
            hi = mid
    return hi


def thue_load(d, k, z):
    q = (d * z) ** 2 / k
    assert 0 <= q < 1
    return q / (d * (1 - q) ** 2)


def star_load(d, k, z):
    return d * z ** 2 / k + 2 * d * (d - 1) ** 2 * z ** 4 / k ** 2


def acyclic_load(d, k, z):
    # Nearest integral threshold to sqrt(2k)/z, rounded exactly.
    scaled = 2 * k / z ** 2
    floor = isqrt(scaled.numerator // scaled.denominator)
    h = max(1, floor + (4 * scaled >= (2 * floor + 1) ** 2))
    q = (d * z / k) ** 2
    assert q < 1
    joint = d ** 2 * max(z ** 2 / (h * k), h * z ** 4 / (2 * k ** 2))
    tail = z ** 6 * d ** 5 / (2 * k ** 4 * (1 - q))
    return d * z ** 2 / k + joint + tail


def degree_certificates():
    cubic = (3, 4, 8, 20, 100, 1000)
    for m in cubic:
        t = Fraction(1, m)
        z, d = 1 + t, m ** 3
        assert thue_load(d, ceil(d ** 2 * z ** 2 / (1 - t)), z) <= z - 1
        assert 2 * thue_load(d, ceil(d ** 2 * z ** 2 / (1 - 2 * t)), z) <= t / 2
        z, d = 1 + t / 4, 4 * m ** 3
        assert thue_load(d, ceil(d ** 2 * z ** 2 / (1 - t)), z) <= z - 1

    degrees = (2, 8, 64, 512, 4096, 10 ** 6, 10 ** 9)
    for d in degrees:
        z = Fraction(4, 3)
        # The positive root at z=4/3 is (8/3)(d+sqrt(S)).
        radical = d ** 2 + Fraction(8 * d * (d - 1) ** 2, 3)
        # For rational S, ceil((8*d + sqrt(64*S))/3) can use ceil(sqrt(64*S)).
        k = ceil(Fraction(8 * d + ceil_root(64 * radical, 2), 3))
        assert star_load(d, k, z) <= z - 1 < star_load(d, k - 1, z)
        k = ceil_root(Fraction(729 * d ** 4, 32), 3) + 12 * d
        assert acyclic_load(d, k, Fraction(3, 2)) <= Fraction(1, 2)
        z = Fraction(2)
        assert 2 * acyclic_load(d, ceil_root(64 ** 3 * d ** 4, 3), z) <= Fraction(1, 2)
        assert 2 * star_load(d, ceil_root(64 ** 2 * d ** 3, 2), z) <= Fraction(1, 2)
        edge_budget = 16 * d
        q = (z * d / edge_budget) ** 2
        assert 2 * d * z ** 2 / edge_budget + z ** 2 * q / (1 - q) <= z - 1
    extension_cases = 0
    for d, b in product(range(1, 17), range(1, 6)):
        blocks = d * comb(d - 1, b)
        k = max(8 * d, ceil_root(2 ** (b + 2) * blocks, b))
        assert Fraction(4 * d, k) + Fraction(2 ** (b + 1) * blocks, k ** b) <= 1
        for defect in {0, b}:
            blocks = comb(d, defect + 1) + d * comb(d - 1, defect)
            k = max(1, ceil_root(2 ** (defect + 2) * blocks, defect + 1))
            assert Fraction(2 ** (defect + 2) * blocks, k ** (defect + 1)) <= 1
        extension_cases += 1
    return {"cubic_parameters": list(cubic), "general_degrees": list(degrees),
            "frugal_degree_parameter_pairs": extension_cases}


def edge_curve(z, coefficient, guarded):
    gap = coefficient ** 2 - z ** 2
    if guarded:
        term = z ** 6 / (coefficient ** 2 * gap)
        return z - 1 - term, 1 - term * (6 / z + 2 * z / gap)
    term = z ** 4 / gap
    value = z - 1 - 2 * z ** 2 / coefficient - term
    derivative = 1 - 4 * z / coefficient - term * (4 / z + 2 * z / gap)
    return value, derivative


def maximum_bounds(coefficient, guarded):
    lo, hi = Fraction(0), coefficient
    for _ in range(65):
        mid = (lo + hi) / 2
        if edge_curve(mid, coefficient, guarded)[1] >= 0:
            lo = mid
        else:
            hi = mid
    value, derivative = edge_curve(lo, coefficient, guarded)
    return value, value + derivative * (hi - lo)


def edge_thresholds():
    rows = (
        (False, "9.52370", "9.52372", "1.76857", "1.76860", "1.76858", -7, 10),
        (True, "2.15144", "2.15145", "1.17115", "1.17119", "1.17117", -33, 5),
    )
    intervals = {}
    for guarded, low, high, start, end, witness, upper_bound, lower_bound in rows:
        lo, hi, a, b, w = map(Fraction, (low, high, start, end, witness))
        value, slope = edge_curve(a, lo, guarded)
        end_slope = edge_curve(b, lo, guarded)[1]
        if guarded:
            assert 6 < 10 ** 5 * slope < 7 and 10 ** 5 * end_slope < -14
        else:
            assert 0 < 10 ** 5 * slope < 1 and 10 ** 5 * end_slope < -1
        assert 10 ** 7 * (value + (b - a) * slope) < upper_bound
        assert 10 ** 7 * edge_curve(w, hi, guarded)[0] > lower_bound
        assert maximum_bounds(lo, guarded)[1] < 0 < maximum_bounds(hi, guarded)[0]
        intervals["guarded_virtual" if guarded else "direct"] = [low, high]
    return intervals


def best_guard_value(budgets, order):
    """Bellman maximum over skip/query policies depending on previous answers."""
    @lru_cache(None)
    def visit(position, remaining, hits):
        if position == len(order):
            if hits == len(order):
                return Fraction(1)
            return Fraction(0) if hits else block_value(remaining)
        i = order[position]
        h = remaining[i]
        skip = visit(position + 1, remaining, hits)
        query = visit(position + 1, remaining, hits + 1) / h
        if h > 1:
            after = list(remaining)
            after[i] -= 1
            query += Fraction(h - 1, h) * visit(position + 1, tuple(after), hits)
        return max(skip, query)
    return visit(0, budgets, 0)


def guard_checks():
    cases = 0
    for size in range(2, 5):
        for budgets in product(range(1, 5), repeat=size):
            order = sorted(range(size), key=budgets.__getitem__)
            assert best_guard_value(budgets, order) == block_value(budgets)
            cases += 1
    assert best_guard_value((1, 2), (1, 0)) == 1 > block_value((1, 2))
    return {"ordered_budget_vectors": cases, "reverse_order_example": {
        "budgets": [1, 2], "starting_value": "1/2", "maximum_next_value": "1"}}


def charge_histories():
    """All prefixes of ordered, edge-disjoint nonempty matchings on K4 minus 01."""
    edges = [e for e in combinations(range(4), 2) if e != (0, 1)]
    matchings = []
    for size in (1, 2):
        for positions in combinations(range(len(edges)), size):
            matching = [edges[i] for i in positions]
            if len({v for edge in matching for v in edge}) == 2 * size:
                matchings.append((sum(1 << i for i in positions), matching))
    prefixes = maximum = 0

    def walk(used, opposites, skipped):
        nonlocal prefixes, maximum
        prefixes += 1
        charged = sum(bool(used & (1 << i)) for i, e in enumerate(edges)
                      if 0 in e or 1 in e)
        assert skipped <= charged <= 4
        maximum = max(maximum, skipped)
        for bits, matching in matchings:
            if bits & used:
                continue
            x = next((v for u, v in matching if u == 0), None)
            y = next((v for u, v in matching if u == 1), None)
            # Final matchings give an upper bound for conflicts at any scan prefix.
            possible = x is not None or y is not None or any(e in opposites for e in matching)
            new_opposites = opposites
            if x is not None and y is not None:
                new_opposites = opposites | {tuple(sorted((x, y)))}
            walk(used | bits, new_opposites, skipped + possible)
    walk(0, set(), 0)
    assert maximum == 4
    return {"ordered_matching_prefixes": prefixes, "maximum_charged_skips": maximum}


def guarded_cycle_trials():
    """Play the guarded strategy on K3,3 with exact conditional comparisons."""
    sites = list(product(range(3), repeat=2))
    by_site = {edge: i for i, edge in enumerate(sites)}
    cycles = set()
    for left, right in product(permutations(range(3)), repeat=2):
        route = []
        for j in range(3):
            route.extend([by_site[left[j], right[j]], by_site[left[(j + 1) % 3], right[j]]])
        cycles.add(tuple(sorted((tuple(sorted(route[::2])), tuple(sorted(route[1::2]))))))
    assert len(cycles) == 6
    squares = [[by_site[x, y], by_site[x, v], by_site[u, y], by_site[u, v]]
               for (x, u), (y, v) in product(combinations(range(3), 2), repeat=2)]
    assert len(squares) == 9
    site_steps = 0
    for seed in range(24):
        rng = Random(seed)
        h, real, colors = [5] * 9, [9] * 9, [0] * 9
        turn = 0
        while 0 in colors:
            turn += 1
            live = [i for i, color in enumerate(colors) if color == 0]
            offer = {i for i in live if rng.randrange(3) != 0} or {live[0]}
            order = sorted(live, key=lambda i: (h[i], i))
            old_colors = tuple(colors)
            scanned = set()

            def intermediate(block):
                old = [old_colors[i] for i in block]
                if any(old):
                    return Fraction(len(set(old)) == 1)
                seen = [i for i in block if i in scanned]
                hits = sum(colors[i] == turn for i in seen)
                if hits and hits != len(seen):
                    return Fraction(0)
                if hits:
                    return Fraction(1, prod(h[i] for i in block if i not in scanned))
                return block_value([h[i] for i in block])

            def total_risk():
                return sum(intermediate(a) * intermediate(b) for a, b in cycles)

            def would_conflict(i):
                x, y = sites[i]
                if any(colors[j] == turn and (x == u or y == v)
                       for j, (u, v) in enumerate(sites)):
                    return True
                for u, v in sites:
                    if x == u or y == v or colors[by_site[u, v]] != turn:
                        continue
                    earlier = old_colors[by_site[x, v]]
                    if earlier and old_colors[by_site[u, y]] == earlier:
                        return True
                return False

            for i in order:
                previous = total_risk()
                scanned.add(i)
                site_steps += 1
                if i in offer:
                    real[i] -= 1
                if i not in offer or would_conflict(i):
                    assert total_risk() <= previous < 1
                    continue
                old_budget = h[i]
                colors[i] = turn
                hit = total_risk()
                if old_budget == 1:
                    assert hit <= previous
                else:
                    colors[i] = 0
                    h[i] -= 1
                    miss = total_risk()
                    assert (hit + (old_budget - 1) * miss) / old_budget <= previous
                    if hit < miss or (hit == miss and rng.randrange(2)):
                        colors[i], h[i] = turn, old_budget
                # The six length-six patterns form a clique on this graph.
                assert total_risk() < 1
            assert all(colors[i] or real[i] > 0 for i in live)
        for i, j in combinations(range(9), 2):
            if any(u == v for u, v in zip(sites[i], sites[j])):
                assert colors[i] != colors[j]
        for square in squares:
            assert len({colors[i] for i in square}) >= 3
        for first, second in cycles:
            assert len({colors[i] for i in first + second}) >= 3
    return {"seeded_complete_games": 24, "scanned_sites": site_steps,
            "squares_per_graph": len(squares), "six_cycles_per_graph": len(cycles)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="compare the computed report with the released summary")
    args = parser.parse_args()
    if not __debug__:
        parser.exit(2, "Run with assertions enabled (omit -O and PYTHONOPTIMIZE).\n")
    results = {
        "version": "1.0.0",
        "block_equality": block_checks(),
        "batched_matching": {"pair_cases": batch_checks(2, 8), "triple_cases": batch_checks(3, 3)},
        "signed_polynomial": polynomial_checks(),
        "conditional_transfer": conditional_transfer_checks(),
        "path_cycle_incidence": incidence_checks(),
        "degree_certificates": degree_certificates(),
        "edge_coefficient_intervals": edge_thresholds(),
        "adaptive_guards": guard_checks(),
        "four_cycle_charging": charge_histories(),
        "guarded_edge_painting": guarded_cycle_trials(),
        "status": "pass",
    }
    report = json.dumps(results, indent=2, sort_keys=True) + "\n"
    if args.check:
        reference = Path(__file__).with_name("verification_summary.json").read_bytes()
        if report.encode("utf-8") != reference:
            parser.exit(1, "The computed report differs from verification_summary.json.\n")
        print("PASS: every check succeeded and the summary matches byte for byte.")
    else:
        print(report, end="")


if __name__ == "__main__":
    main()
