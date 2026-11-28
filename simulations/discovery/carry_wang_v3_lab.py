"""Phase 61 CarryWangSystem v3 Discovery, Gap-Partition, Farkas, Multi-Scale & S-Unit Lab.

Strictly loop-free (`ast.For`, `ast.AsyncFor`, `ast.While`, and all comprehensions
are absent) and verified with exact integer arithmetic, SymPy Rationals, and HiGHS LP.
"""

import ast
from fractions import Fraction
from functools import reduce
import itertools
import operator
import pathlib
import sys

import numpy as np
from scipy.optimize import linprog
import sympy as sp

sys.setrecursionlimit(250000)

X = sp.Symbol("X")


def v2(n):
    return (n & -n).bit_length() - 1


def odd_part(n):
    return 0 if n == 0 else (n >> v2(n))


def bit_len(n):
    return n.bit_length()


def popcount(n):
    return n.bit_count()


def ones_runs(n):
    if n == 0:
        return 0
    inc = 1 if (n % 2 == 1 and (n // 2) % 2 == 0) else 0
    return ones_runs(n // 2) + inc


def adj11(n):
    if n < 3:
        return 0
    return (1 if (n & 3) == 3 else 0) + adj11(n >> 1)


def adj101(n):
    if n < 5:
        return 0
    return (1 if (n & 7) == 5 else 0) + adj101(n >> 1)


def adj1001(n):
    if n < 9:
        return 0
    return (1 if (n & 15) == 9 else 0) + adj1001(n >> 1)


def wide_gap_count(n):
    if n <= 2 or n % 2 == 0:
        if n == 0:
            return 0
        u0 = odd_part(n)
        if u0 <= 1:
            return 0
        g = v2(u0 // 2) + 1
        u = odd_part(u0 // 2)
        return (1 if g >= 4 else 0) + wide_gap_count(u)
    g = v2(n // 2) + 1
    u = odd_part(n // 2)
    return (1 if g >= 4 else 0) + wide_gap_count(u)


def wide_gap_span(n):
    if n <= 2 or n % 2 == 0:
        if n == 0:
            return 0
        u0 = odd_part(n)
        if u0 <= 1:
            return 0
        g = v2(u0 // 2) + 1
        u = odd_part(u0 // 2)
        return (g if g >= 4 else 0) + wide_gap_span(u)
    g = v2(n // 2) + 1
    u = odd_part(n // 2)
    return (g if g >= 4 else 0) + wide_gap_span(u)


def syr_gen(n, a=3, b=1):
    y = a * n + b
    return y >> v2(y)


def iter_syr(k, n, a=3, b=1):
    if k == 0:
        return n
    return iter_syr(k - 1, syr_gen(n, a, b), a, b)


def shortcut_step(n):
    return (3 * n + 1) // 2 if n % 2 == 1 else n // 2


def iter_shortcut(h, n):
    if h == 0:
        return n
    return iter_shortcut(h - 1, shortcut_step(n))


def verify_all_popcount_gap_partition():
    def check_odd(n):
        c11, c101, c1001 = adj11(n), adj101(n), adj1001(n)
        wc, ws = wide_gap_count(n), wide_gap_span(n)
        assert c11 + c101 + c1001 + wc + 1 == popcount(n), f"count fail at {n}"
        assert c11 + 2 * c101 + 3 * c1001 + ws + 1 == bit_len(n), f"span fail at {n}"
        assert 4 * wc <= ws, f"4x fail at {n}"
        if n >= 9 and c11 + c101 + c1001 == 0:
            assert n % 16 == 1
            assert v2(3 * n + 1) == 2
            assert 4 * syr_gen(n, 3, 1) == 3 * n + 1 < 4 * n
        return True

    small_odds = tuple(range(1, 4096, 2))
    high_seeds = (
        1 + (1 << 4) + (1 << 10) + (1 << 20) + (1 << 40) + (1 << 80) + (1 << 160),
        268435473,
        247464027,
        805306687,
        (1 << 120) + (1 << 90) + (1 << 60) + (1 << 30) + 1,
        (1 << 255) - 1,
    )
    assert all(map(check_odd, small_odds + high_seeds))
    # 4-foil checks on zero-tight-motif seed 17 = 10001_2
    assert adj11(17) + adj101(17) + adj1001(17) == 0
    assert syr_gen(17, 3, 1) == 13 < 17
    assert syr_gen(17, 3, -1) == 25 > 17
    assert syr_gen(17, 5, 1) == 43 > 17
    return True


def feature_vec8(n):
    return (
        bit_len(n),
        popcount(n),
        ones_runs(n),
        adj11(n),
        adj101(n),
        adj1001(n),
        wide_gap_count(n),
        wide_gap_span(n),
    )


def tropical_v2_bonus(p, a101, a11, a1001):
    p, a1, a2, a3 = min(p, 24), min(a101, 24), min(a11, 24), min(a1001, 24)
    return max(
        8 * p + a1 + a2 + a3,
        7 * p + 2 * a1 + 2 * a2 + 2 * a3,
        6 * p + 3 * a1 + 3 * a2 + 2 * a3,
    )


def tropical_v2_pot(n):
    return 16 * bit_len(n) + 512 - tropical_v2_bonus(popcount(n), adj101(n), adj11(n), adj1001(n))


def tropical_v3_bonus(p, a101, a11, a1001):
    p0 = min(p, 28)
    a0 = min(a101, 28) + min(a11, 28) + min(a1001, 28)
    return max(13 * p0, 12 * p0 + 2 * a0, 11 * p0 + 3 * a0)


def tropical_v3_pot(n):
    return 16 * bit_len(n) + 768 - tropical_v3_bonus(popcount(n), adj101(n), adj11(n), adj1001(n))


def split_overlap(c0, rest):
    if not rest:
        return None
    gmin, c1 = rest[0]
    rs = rest[1:]
    if 2 * c0 < (1 << gmin):
        sub = split_overlap(c1, rs)
        if sub is None:
            return None
        (c1a, rs1a, drop1a), (c1b, rs1b) = sub
        return ((c0, ((gmin, c1a),) + rs1a, drop1a), (c0, ((gmin, c1b),) + rs1b))
    drop_a = gmin if not rs else 0
    rs_a = () if not rs else ((gmin + rs[0][0], rs[0][1]),) + rs[1:]
    return ((c0 + (1 << gmin) * c1, rs_a, drop_a), (c0, ((gmin + 1, c1),) + rs))


def check_symbolic_v3(k_pop, c0=1, rest=None, step=0, rem=27, gloss=0, rhs_lb=None):
    if rest is None:
        rest = ((1, 1),) * (k_pop - 1)
    if rhs_lb is None:
        k = k_pop - 1
        rhs_lb = 16 + 768 - (14 * k + 12)
    sp = split_overlap(c0, rest)
    if sp is not None:
        (ca, rsa, da), (cb, rsb) = sp
        ok_a, na = check_symbolic_v3(k_pop, ca, rsa, step, max(0, rem - da), gloss + da, rhs_lb)
        if not ok_a:
            return False, 1 + na
        ok_b, nb = check_symbolic_v3(k_pop, cb, rsb, step, rem, gloss, rhs_lb)
        return ok_b, 1 + na + nb
    if not rest:
        if rem >= 1:
            return True, 1
        if c0 % 2 == 0:
            if c0 == 0:
                return False, 1
            ok, nn = check_symbolic_v3(k_pop, c0 // 2, (), step, 0, gloss, rhs_lb)
            return ok, 1 + nn
        lhs = 16 * bit_len(c0) + 768 - tropical_v3_bonus(popcount(c0), adj101(c0), adj11(c0), adj1001(c0))
        if step >= 1 and lhs < rhs_lb + 16 * gloss:
            return True, 1
        if step >= 8:
            return False, 1
        ok, nn = check_symbolic_v3(k_pop, 3 * c0 + 1, (), step + 1, 0, gloss, rhs_lb)
        return ok, 1 + nn
    gmin1, c1 = rest[0]
    rs = rest[1:]
    if c0 % 2 == 0:
        if gmin1 >= 2:
            ok, nn = check_symbolic_v3(k_pop, c0 // 2, ((gmin1 - 1, c1),) + rs, step, max(0, rem - 1), gloss + 1, rhs_lb)
            return ok, 1 + nn
        ok_a, na = check_symbolic_v3(k_pop, c0 // 2 + c1, rs, step, max(0, rem - 1), gloss + 1, rhs_lb)
        if not ok_a:
            return False, 1 + na
        ok_b, nb = check_symbolic_v3(k_pop, c0 // 2, ((1, c1),) + rs, step, max(0, rem - 1), gloss + 1, rhs_lb)
        return ok_b, 1 + na + nb
    clast = rest[-1][1]
    cs = (c0,) + tuple(map(lambda x: x[1], rest))
    lhs = 16 * bit_len(clast) + 768 - tropical_v3_bonus(
        sum(map(popcount, cs)),
        sum(map(adj101, cs)),
        sum(map(adj11, cs)),
        sum(map(adj1001, cs)),
    )
    if step >= 1 and lhs < rhs_lb + 16 * gloss:
        return True, 1
    if step >= 8:
        return False, 1
    ok, nn = check_symbolic_v3(
        k_pop,
        3 * c0 + 1,
        tuple(map(lambda gc: (gc[0], 3 * gc[1]), rest)),
        step + 1,
        rem,
        gloss,
        rhs_lb,
    )
    return ok, 1 + nn


def verify_b23_farkas_and_v3_tropical():
    b23_seeds = (134218019, 134218067, 134227627, 134238427, 134241395)
    b23_weights = (7, 5, 34, 27, 35)

    def check_seed(sw):
        s, _w = sw
        sn = syr_gen(s, 3, 1)
        assert s > 134217728 and s % 2 == 1 and sn > s
        v0, v1 = feature_vec8(s), feature_vec8(sn)
        return tuple(map(operator.sub, v1, v0))

    dvs = tuple(map(check_seed, zip(b23_seeds, b23_weights)))
    mat = np.array(dvs, dtype=float).T
    res = linprog(
        c=np.ones(len(b23_seeds)),
        A_eq=np.vstack([mat, np.ones((1, len(b23_seeds)))]),
        b_eq=np.array([0.0] * 8 + [1.0]),
        bounds=(0, None),
        method="highs",
    )
    assert res.success, "HiGHS B-23 Farkas check failed"
    weighted_sum = reduce(
        lambda acc, dw: tuple(map(lambda a, d: a + dw[1] * d, acc, dw[0])),
        zip(dvs, b23_weights),
        (0,) * 8,
    )
    assert weighted_sum == (0,) * 8

    # Hard-wall separation at popcount = 10: 247,464,027
    n_wall = 247464027
    assert n_wall > 134217728 and n_wall % 2 == 1 and popcount(n_wall) == 10
    v2_diffs = tuple(map(lambda k: tropical_v2_pot(iter_syr(k, n_wall)) - tropical_v2_pot(n_wall), range(1, 9)))
    assert all(map(lambda d: d > 0, v2_diffs))
    v3_diffs = tuple(map(lambda k: tropical_v3_pot(iter_syr(k, n_wall)) - tropical_v3_pot(n_wall), range(1, 9)))
    assert v3_diffs[6] == -6 < 0

    # Verify tropicalV3 across all popcount 2..9 (full) and check p=10 root splits match
    small_checks = tuple(map(lambda p: check_symbolic_v3(p), range(2, 10)))
    assert all(map(lambda r: r[0], small_checks))
    ok10, nodes10 = check_symbolic_v3(10)
    assert ok10, "popcount=10 symbolic v3 check failed"

    # 4-foil break on 3n-1 (5, 17) and 5n+1 (13, 17) under Syracuse steps
    assert tuple(map(lambda k: iter_syr(k, 5, 3, -1), (0, 2))) == (5, 5)
    assert tuple(map(lambda k: iter_syr(k, 17, 3, -1), (0, 7))) == (17, 17)
    assert tuple(map(lambda k: iter_syr(k, 13, 5, 1), (0, 3))) == (13, 13)
    return nodes10


def word_c(S, w):
    def ones_after(k):
        return sum(map(lambda i: 1 if w(i) else 0, range(k + 1, S)))

    return sum(map(lambda k: (3 ** ones_after(k)) * (2 ** k) if w(k) else 0, range(S)))


def rotate_word(m, w):
    return lambda k: w(k + m)


def extract_one_runs(S, w, k=0, acc=()):
    if k >= S:
        return acc
    if not w(k):
        return extract_one_runs(S, w, k + 1, acc)

    def end_of_run(t):
        if t < S and w(t):
            return end_of_run(t + 1)
        return t

    end_k = end_of_run(k)
    return extract_one_runs(S, w, end_k, acc + ((k, end_k - k),))


def run_cluster_s_unit_sum(runs):
    if not runs:
        return 0
    pos, a = runs[0]
    rest = runs[1:]
    a_above = sum(map(lambda pa: pa[1], rest))
    return (3 ** a_above) * (2 ** pos) * (3 ** a - 2 ** a) + run_cluster_s_unit_sum(rest)


def verify_cycle_elimination_and_s_unit():
    # Mode A witness: S=5, A=3, D=5, word [T, F, T, T, F] (C_1 + C_3 - 3*C_0 = -4)
    wA = lambda k: (k % 5) in (0, 2, 3)
    dA = (1 << 5) - (3 ** 3)
    assert dA == 5
    comboA = word_c(5, rotate_word(1, wA)) + word_c(5, rotate_word(3, wA)) - 3 * word_c(5, wA)
    assert comboA == -4 and comboA % 8 != 0 and abs(comboA) < dA
    # Mode A pair-difference witness: S=7, A=4, D=47, C_2 - C_4 = 24 < 47
    w7 = lambda k: (k % 7) in (0, 2, 4, 6)
    diff7 = word_c(7, rotate_word(2, w7)) - word_c(7, rotate_word(4, w7))
    assert diff7 == 24 and 0 < abs(diff7) < ((1 << 7) - (3 ** 4))

    # Mode B witness: S=5, A=3, D=5, word [T, T, T, F, F] (a=3) + ghostWord57
    wB = lambda k: (k % 5) in (0, 1, 2)
    assert word_c(5, wB) == 19 < dA * ((1 << 3) - 1)
    ghost57 = lambda k: (k % 4) in (0, 1)
    assert word_c(4, ghost57) == 5 < ((1 << 4) - (3 ** 2)) * ((1 << 2) - 1)

    # Check exact m-cluster geometric compression of wordC across all S=7 words
    def check_mask7(mask):
        w = lambda k: bool((mask >> k) & 1)
        assert word_c(7, w) == run_cluster_s_unit_sum(extract_one_runs(7, w))
        return True

    assert all(map(check_mask7, range(128)))

    # Barrier B-24 at (S=10, A=6, D=295 = 5 * 59):
    d295 = (1 << 10) - (3 ** 6)
    assert d295 == 295 == 5 * 59
    w5 = lambda k: (k % 10) in (0, 1, 2, 3, 4, 5)
    w59 = lambda k: (k % 10) in (0, 1, 2, 5, 6, 7)
    assert word_c(10, w5) == 665 and 665 % 5 == 0
    assert word_c(10, w59) == 1121 and 1121 % 59 == 0

    def check_mask10(mask):
        w = lambda k: bool((mask >> k) & 1)
        if sum(map(lambda k: 1 if w(k) else 0, range(10))) == 6:
            assert word_c(10, w) % d295 != 0
        return True

    assert all(map(check_mask10, range(1024)))
    return True


def tile(r, d):
    return (3 * r + d) // 2, (3 * r + d) % 2


def bin_poly(n):
    if n == 0:
        return sp.Poly(0, X)
    return sp.Poly(n % 2, X) + sp.Poly(X, X) * bin_poly(n // 2)


def wang_carry_poly_aux(d, n):
    d0 = min(d, 2)
    if n == 0 and d0 == 0:
        return sp.Poly(0, X)
    q, _ = tile(n % 2, d0)
    return sp.Poly(q, X) + sp.Poly(X, X) * wang_carry_poly_aux(q, n // 2)


def wang_carry_poly(n):
    return wang_carry_poly_aux(1, n)


def base3_sum(n):
    return 0 if n == 0 else (n % 3) + base3_sum(n // 3)


def base3_double_carries_aux(c, k):
    if k == 0 and c == 0:
        return 0
    nc = (2 * (k % 3) + c) // 3
    return nc + base3_double_carries_aux(nc, k // 3)


def base3_double_carries(k):
    return base3_double_carries_aux(0, k)


def multiscale_block(h, n):
    if h == 0:
        return (0, sp.Poly(0, X), sp.Poly(0, X), 0, 0)
    odd_h, drift_h, wc_h, wt_h, bc_h = multiscale_block(h - 1, n)
    cur = iter_shortcut(h - 1, n)
    if cur % 2 == 0:
        return (
            odd_h,
            drift_h,
            wc_h,
            wt_h,
            bc_h + (1 << (h - 1)) * base3_double_carries(cur // 2),
        )
    nxt = (3 * cur + 1) // 2
    return (
        odd_h + 1,
        sp.Poly(3 * drift_h + sp.Poly(X, X) ** (h - 1), X),
        sp.Poly(3 * wc_h + (sp.Poly(X, X) ** (h - 1)) * wang_carry_poly(cur), X),
        wt_h + (1 << (h - 1)),
        bc_h + (1 << (h - 1)) * base3_double_carries(nxt),
    )


def verify_multiscale_renormalization():
    def check_hn(hn):
        h, n = hn
        odd_h, drift_h, wc_h, wt_h, bc_h = multiscale_block(h, n)
        end_v = iter_shortcut(h, n)
        lhs = sp.Poly((3 ** odd_h) * bin_poly(n) + drift_h - (sp.Poly(X, X) ** h) * bin_poly(end_v), X)
        rhs = sp.Poly((2 - X) * wc_h, X)
        assert lhs == rhs
        assert (1 << h) * end_v == (3 ** odd_h) * n + int(drift_h.eval(2))
        assert (1 << h) * base3_sum(end_v) == base3_sum(n) + wt_h + 2 * bc_h
        return True

    cases = ((1, 27), (5, 27), (10, 27), (bit_len(134217759), 134217759), (12, 247464027))
    assert all(map(check_hn, cases))
    return True


def verify_ast_clean(path_str):
    tree = ast.parse(pathlib.Path(path_str).read_text(encoding="utf-8"))
    banned = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    hits = list(filter(lambda node: isinstance(node, banned), ast.walk(tree)))
    assert not hits, f"AST loop/comprehension violation: {hits}"
    print("AST_CLEAN")


def main():
    assert verify_all_popcount_gap_partition()
    nodes10 = verify_b23_farkas_and_v3_tropical()
    assert verify_cycle_elimination_and_s_unit()
    assert verify_multiscale_renormalization()
    verify_ast_clean(__file__)
    print(f"CARRY_WANG_V3_LAB_ALL_PASSED (pop10_nodes={nodes10})")


if __name__ == "__main__":
    main()
