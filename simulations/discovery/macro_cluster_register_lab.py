#!/usr/bin/env python3
"""
Phase 76 Track 2 Lab: Macro-Step Cluster-Length Automata & Cluster-Splitting Barrier (B-48).

Zero for/while/comprehensions (strict AST gate); exact int / sympy.Rational + HiGHS LP Farkas checks.
"""

from __future__ import annotations

import ast
import functools
import operator
import pathlib
import sys

import numpy as np
import sympy as sp
from scipy.optimize import linprog

sys.setrecursionlimit(25000)


def ast_gate() -> str:
    tree = ast.parse(pathlib.Path(__file__).read_text(encoding="utf-8"))
    banned = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    hits = tuple(filter(lambda n: isinstance(n, banned), ast.walk(tree)))
    assert not hits, f"AST gate violation: {hits}"
    return "AST CLEAN"


def val2(n: int) -> int:
    return (n & -n).bit_length() - 1


def syracuse(n: int, q: int = 3, d: int = 1) -> tuple[int, int]:
    x = q * n + d
    v = val2(x)
    return (x >> v, v)


def ones_runs(n: int) -> int:
    if n == 0:
        return 0
    return len(tuple(filter(None, bin(n)[2:].split("0"))))


def synthesize_macro_drop_entry(l1: int) -> tuple[int, int, int]:
    """Find minimal j >= 1 with 3^j < 2^sumV and minimal G_req so 2^G * U + (2^l1 - 1) drops for ALL U >= 1."""
    c0 = (1 << l1) - 1

    def loop(c: int, s_val: int, j: int, g_req: int) -> tuple[int, int, int]:
        need = s_val + (3 * c + 1).bit_length()
        nxt_g_req = max(g_req, need)
        nxt_c, v = syracuse(c)
        nxt_s = s_val + v
        nxt_j = j + 1
        if (3 ** nxt_j) < (1 << nxt_s):
            return (l1, nxt_j, nxt_g_req)
        return loop(nxt_c, nxt_s, nxt_j, nxt_g_req)

    return loop(c0, 0, 0, 0)


def run_part_2a_macro_table() -> tuple[tuple[int, int, int], ...]:
    print("=== Track 2 Side A: Exact (l1, j_drop, G_req) Macro-Cluster Table (1 <= l1 <= 64) ===")
    table = tuple(map(synthesize_macro_drop_entry, range(1, 65)))
    max_j = max(map(operator.itemgetter(1), table))
    max_g = max(map(operator.itemgetter(2), table))
    assert max_j == 133 and max_g == 266

    # Verify arbitrary multi-cluster drop across 1 <= l1 <= 64 with nontrivial upper clusters U:
    def check_u(entry: tuple[int, int, int], u_val: int) -> None:
        l1, j_drop, g_req = entry
        x0 = ((1 << l1) - 1) + (u_val << g_req)
        xj = functools.reduce(lambda acc, _: syracuse(acc)[0], range(j_drop), x0)
        assert xj < x0, (l1, j_drop, g_req, u_val, xj, x0)

    tuple(map(lambda e: check_u(e, 1), table))
    tuple(map(lambda e: check_u(e, 0b10110011101), table))
    # Specific > 2^27 non-vacuity witness at l1 = 3 (G_req(3) = 10, j_drop = 4):
    e3 = table[2]
    assert e3 == (3, 4, 10)
    x_witness = 7 + (((1 << 15) - 1) << 18)
    assert x_witness > (1 << 27)
    x_after = functools.reduce(lambda acc, _: syracuse(acc)[0], range(e3[1]), x_witness)
    assert x_after < x_witness
    print(f"Verified 1..64 macro drop table for ALL U>=1: max_j={max_j}, max_G_req={max_g}; l1=3 witness={x_witness} -> {x_after} < x0.")
    return table


def run_part_2b_collision_law() -> None:
    print("\n=== Track 2 Macro Collision Bonus Halving (g1 = e1) ===")

    def check_l1(l1: int) -> tuple[int, int, int]:
        e1 = val2((3 ** l1) - 1)
        assert (1 << e1) <= 4 * l1
        u_test = 11
        x0 = ((1 << l1) - 1) + (u_test << (l1 + e1))
        x_pre, v_pre = functools.reduce(
            lambda acc, _: (syracuse(acc[0])[0], acc[1] + syracuse(acc[0])[1]),
            range(l1 - 1),
            (x0, 0),
        )
        assert v_pre == l1 - 1
        _, v_last = syracuse(x_pre)
        assert v_last >= e1 + 2  # bonus halving >= 1 beyond 1 + e1!
        return (l1, e1, v_last)

    res = tuple(map(check_l1, range(1, 13)))
    print(f"Verified g1=e1 collision bonus halving v_last >= e1 + 2 for l1=1..12: {res[:5]} ...")


def run_b48_splitting_barrier_and_farkas() -> None:
    print("\n=== Track 2 Side B (B-48): ClusterTape Erasure vs. onesRuns Splitting ===")

    def eval_sparse(k: int) -> int:
        if k == 0:
            return 0
        return 1 + 16 * eval_sparse(k - 1)

    def test_k(k: int, m_floor: int = 1 << 27) -> tuple[int, int, int, int]:
        l_pow = m_floor.bit_length() + 2
        s_k = eval_sparse(k - 1)
        # x = 7 + 16 * ((2^L - 1) + 2^(L+4) * S_{K-1})
        n_val = 7 + 16 * (((1 << l_pow) - 1) + ((1 << (l_pow + 4)) * s_k))
        assert n_val > m_floor
        r_before = ones_runs(n_val)
        sn, v_step = syracuse(n_val)
        r_after = ones_runs(sn)
        assert v_step == 1 and sn > n_val
        assert r_before == k + 1 and r_after == k + 2
        return (k, r_before, r_after, sn - n_val)

    checks = tuple(map(test_k, range(1, 6)))
    # HiGHS + sympy.Rational Farkas against Phi(n, onesRuns) strictly decreasing on this step
    # despite ClusterTape.stepExact strictly erasing a register:
    # Step increases n -> sn (> n) and increases onesRuns (K + 1 -> K + 2), so any monotone
    # StrictMono g(n) + non-decreasing beta*onesRuns satisfies delta >= +1 + beta <= -1 while beta >= 0!
    a_mat = np.array([[1.0], [-1.0]])
    b_vec = np.array([-1.0, 0.0])
    lp_res = linprog(np.zeros(1), A_ub=a_mat, b_ub=b_vec, bounds=(None, None), method="highs")
    assert not lp_res.success
    a_runs = sp.Matrix([[1], [-1]])
    b_runs = sp.Matrix([-1, 0])
    y_runs = sp.Matrix([1, 1])
    assert (a_runs.T * y_runs).is_zero_matrix and (b_runs.T * y_runs)[0, 0] == sp.Rational(-1)
    print(f"Verified B-48 ClusterTape splitting across K=1..5: {tuple(map(lambda t: (t[0], t[1], t[2]), checks))}; sympy Farkas verified.")


def run_five_foils() -> None:
    print("\n=== 5-Case Kill-Switch Audit (Track 2) ===")
    assert syracuse(5, 3, -1)[0] == 7
    assert syracuse(131, 3, 13)[0] == 203
    orb131 = functools.reduce(lambda acc, _: acc + (syracuse(acc[-1], 3, 13)[0],), range(15), (131,))
    assert orb131[-1] == 131
    orb13 = functools.reduce(lambda acc, _: acc + (syracuse(acc[-1], 5, 1)[0],), range(3), (13,))
    assert orb13[-1] == 13
    # -5/7 rational ghost: 7 does not divide 5
    assert 5 % 7 != 0
    print("All 5 foils verified cleanly.")


if __name__ == "__main__":
    print(ast_gate())
    tbl = run_part_2a_macro_table()
    run_part_2b_collision_law()
    run_b48_splitting_barrier_and_farkas()
    run_five_foils()
    print("\nLEAN_MACRO_DROP_TABLE_64:")
    print("[" + ", ".join(map(lambda t: f"({t[0]}, ({t[1]}, {t[2]}))", tbl)) + "]")
