#!/usr/bin/env python3
"""
Loop-free exact lab for Phase 66 D3: sign lock x cluster structure x size envelope.

Sign-locked circuit equation (Lean: steiner_m_circuit_exact_eq, valid_circuit_cycle_sunit_no_vanishing_subsum):
    (2^S - 3^A) * (x + 1) = sum_i (2^b_i - 1) * 2^(P_i + a_i) * 3^(A after i),   every term > 0.

Question: do the per-term size bounds  term_i <= D * (x + 1)  give anything beyond the classical
excursion bounds?

Prediction: no.  Each term bound is equivalent to a lower bound  2 * D * (x_{i+1} + 1) > 3^A  on the
next circuit start, a classical consequence of the equation.  Moreover every circuit word with
3^A < 2^S has a positive RATIONAL solution satisfying the equation and hence every size relation
derived from it, so size + sign information alone cannot exclude a word: integrality is needed
(ghost foil, B-03 / B-10).

Run from the repository root:  python3 simulations/discovery/sign_lock_cluster_gap_lab.py
"""

import ast
from fractions import Fraction
from functools import reduce
from itertools import product, accumulate
import pathlib


def totals(cs):
    return (sum(map(lambda c: c[0], cs)), sum(map(lambda c: c[0] + c[1], cs)))


def terms(cs):
    odd_after = tuple(accumulate(map(lambda c: c[0], reversed(cs))))[::-1][1:] + (0,)
    offsets = (0,) + tuple(accumulate(map(lambda c: c[0] + c[1], cs)))[:-1]
    return tuple(map(lambda i: (2 ** cs[i][1] - 1) * 2 ** (offsets[i] + cs[i][0]) * 3 ** odd_after[i],
                     range(len(cs))))


def next_vertex(y, c):
    """Shifted vertex y = x + 1 after one circuit (a, b): 2^(a+b) y' = 3^a y + 2^a (2^b - 1)."""
    a, b = c
    return (3 ** a * y + 2 ** a * (2 ** b - 1)) / Fraction(2 ** (a + b))


def analyse(cs, sign=1):
    A, S = totals(cs)
    D = sign * (2 ** S - 3 ** A)
    ts = terms(cs)
    y0 = Fraction(sum(ts), D)                      # shifted start x + 1 (rational solution)
    ys = tuple(accumulate(cs, next_vertex, initial=y0))
    closes = ys[-1] == y0
    term_bound = all(map(lambda t: t <= D * y0, ts))
    vertex_bound = all(map(lambda y: 2 * D * y > 3 ** A, ys[1:]))
    return (D, y0, closes, term_bound, vertex_bound, y0.denominator == 1)


def words(m, cap):
    return product(product(range(1, cap + 1), repeat=2), repeat=m)


def scan(m, cap):
    good = tuple(filter(lambda cs: 2 ** totals(cs)[1] > 3 ** totals(cs)[0], words(m, cap)))
    res = tuple(map(analyse, good))
    assert all(map(lambda r: r[2] and r[3] and r[4] and r[1] > 0, res))
    integral = tuple(filter(lambda cr: cr[1][5], zip(good, res)))
    return (m, cap, len(good), len(integral),
            tuple(map(lambda cr: (cr[0], int(cr[1][1]) - 1), integral))[:4])


def foils():
    # 3n+1 trivial cycle: cs = [(1,1)], x = 1.
    r = analyse(((1, 1),))
    assert r[1] == 2 and r[5]
    # Ghost: cs = [(2, 2)] (word 1100): D = 16 - 9 = 7, x + 1 = 12/7, x = 5/7 > 0 rational,
    # every size relation holds, only integrality fails.
    g = analyse(((2, 2),))
    assert g[0] == 7 and g[1] == Fraction(12, 7) and g[2] and g[3] and g[4] and not g[5]
    return "foils: trivial cycle integral; ghost word [(2,2)] gives x = 5/7, passes every size law"


def ast_gate():
    tree = ast.parse(pathlib.Path(__file__).read_text())
    bad = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While, ast.ListComp,
                                                ast.SetComp, ast.DictComp, ast.GeneratorExp)),
                       ast.walk(tree)))
    assert not bad
    return "AST gate: no for/while/comprehension nodes"


def main():
    print(ast_gate())
    print(foils())
    print("scan (m, cap, words with D > 0, integral solutions, first integral (cs, x)):")
    print("\n".join(map(lambda mc: "  " + str(scan(*mc)), ((1, 12), (2, 7), (3, 4)))))
    print("every D > 0 word: positive rational solution closes, term bounds and vertex bounds hold")
    print("SIGN_LOCK_CLUSTER_GAP_LAB_ALL_PASSED")


main()
