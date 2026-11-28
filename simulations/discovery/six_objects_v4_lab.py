#!/usr/bin/env python3
"""
Loop-free verification and discovery suite for Phase 62:
CarryWangSystem v4 & the Complete 6-Object Architecture (Objects #1-#6).

Strict compliance:
- Zero ast.For, ast.AsyncFor, ast.While, or list/set/dict/generator comprehensions.
- Exact integer/rational arithmetic (int, Fraction, sympy) after HiGHS warm-start.
"""

from functools import reduce
from math import gcd
import operator
import numpy as np
from scipy.optimize import linprog
import sympy as sp


X = sp.Symbol("X")
Y = sp.Symbol("Y")


# ---------------------------------------------------------------------------
# Recursive functional utilities (zero loops, zero comprehensions)
# ---------------------------------------------------------------------------

def fold_range(n, init, fn, idx=0):
    if idx >= n:
        return init
    return fold_range(n, fn(init, idx), fn, idx + 1)


def fold_list(xs, init, fn, idx=0):
    if idx >= len(xs):
        return init
    return fold_list(xs, fn(init, xs[idx]), fn, idx + 1)


# ---------------------------------------------------------------------------
# 1. Object #1 v4: 2D Bivariate (p, q) Carry-Stokes & Balanced Ternary
# ---------------------------------------------------------------------------

def gen_tile(p, q, r, d):
    val = q * r + d
    return (val // p, val % p)


def gen_row_pass(p, q, r, ds):
    if not ds:
        return ([], r)
    s_dig, e_rem = gen_tile(p, q, r, ds[0])
    rest_bot, end_r = gen_row_pass(p, q, e_rem, ds[1:])
    return ([s_dig] + rest_bot, end_r)


def gen_grid_rows(p, q, left, top):
    if not left:
        return (top, [])
    bot1, right0 = gen_row_pass(p, q, left[0], top)
    bot_f, right_rest = gen_grid_rows(p, q, left[1:], bot1)
    return (bot_f, [right0] + right_rest)


def poly_x_list(xs, idx=0):
    if idx >= len(xs):
        return sp.Integer(0)
    return sp.Integer(xs[idx]) * (X ** idx) + poly_x_list(xs, idx + 1)


def poly_y_list(ys, idx=0):
    if idx >= len(ys):
        return sp.Integer(0)
    return sp.Integer(ys[idx]) * (Y ** idx) + poly_y_list(ys, idx + 1)


def row_flux_r(p, q, r, ds, j=0):
    if not ds:
        return sp.Integer(0)
    _, e_rem = gen_tile(p, q, r, ds[0])
    return sp.Integer(r) * (Y ** j) + row_flux_r(p, q, e_rem, ds[1:], j + 1)


def grid_flux_r(p, q, left, top, i=0):
    if not left:
        return sp.Integer(0)
    bot1, _ = gen_row_pass(p, q, left[0], top)
    return (X ** i) * row_flux_r(p, q, left[0], top) + grid_flux_r(p, q, left[1:], bot1, i + 1)


def grid_flux_d(p, q, left, top, i=0):
    if not left:
        return sp.Integer(0)
    bot1, _ = gen_row_pass(p, q, left[0], top)
    return (X ** i) * poly_y_list(top) + grid_flux_d(p, q, left[1:], bot1, i + 1)


def verify_bivariate_stokes(p, q, left, top):
    bot, right = gen_grid_rows(p, q, left, top)
    H = len(left)
    W = len(top)
    R = grid_flux_r(p, q, left, top)
    D = grid_flux_d(p, q, left, top)
    P_left = poly_x_list(left)
    P_right = poly_x_list(right)
    P_top = poly_y_list(top)
    P_bot = poly_y_list(bot)
    lhs = sp.expand((q * Y - 1) * X * R - (p - X) * Y * D)
    rhs = sp.expand(X * (Y ** W * P_right - P_left) + p * Y * (X ** H * P_bot - P_top))
    assert lhs == rhs, f"Stokes mismatch for {(p, q)}: {lhs - rhs}"


def base3_digits(n):
    if n == 0:
        return []
    return [n % 3] + base3_digits(n // 3)


def base3_poly(n, k=0):
    if n == 0:
        return sp.Integer(0)
    return sp.Integer(n % 3) * (X ** k) + base3_poly(n // 3, k + 1)


def bal_ternary_digits(n):
    if n == 0:
        return []
    r = n % 3
    if r == 2:
        return [-1] + bal_ternary_digits(n // 3 + 1)
    return [r] + bal_ternary_digits(n // 3)


def bal_ternary_poly(n, k=0):
    if n == 0:
        return sp.Integer(0)
    r = n % 3
    d = -1 if r == 2 else r
    nxt = (n // 3 + 1) if r == 2 else (n // 3)
    return sp.Integer(d) * (X ** k) + bal_ternary_poly(nxt, k + 1)


def run_milestone_1_checks():
    verify_bivariate_stokes(2, 3, [1, 0, 1, 1], [2, 0, 1, 2, 1])
    verify_bivariate_stokes(2, 5, [1, 1, 0], [4, 1, 3, 2])
    verify_bivariate_stokes(3, 2, [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0])

    # Erdos 2^8 = 256 vs 2^9 = 512 base-3 checks
    d256 = base3_digits(256)
    d512 = base3_digits(512)
    assert d256 == [1, 1, 1, 0, 0, 1], f"Unexpected base3(256): {d256}"
    assert d256.count(2) == 0
    assert d512 == [2, 2, 2, 0, 0, 2], f"Unexpected base3(512): {d512}"
    assert d512.count(2) == 4

    # Dual Stokes (p=3, q=2) computes LSB-first base-3 of 2^8
    bot32, right32 = gen_grid_rows(3, 2, [1, 0, 0, 0, 0, 0], [0] * 8)
    assert bot32 == [0] * 8 and right32 == d256

    # Balanced ternary (3 - X) carry divisibility
    def check_bal(n):
        bt = bal_ternary_digits(n)
        assert all(map(lambda d: d in (-1, 0, 1), bt))
        diff = sp.expand(base3_poly(n) - bal_ternary_poly(n))
        q_poly, r_poly = sp.div(diff, 3 - X, X, domain="ZZ")
        assert r_poly == 0
        assert sp.expand(bal_ternary_poly(n).subs(X, 3)) == n

    list(map(check_bal, [1, 2, 5, 17, 256, 512, 247464027]))


# ---------------------------------------------------------------------------
# 2. Bitwise, Syracuse, & Mixed Word (2 - X) Renormalization (Objects #2 & #3)
# ---------------------------------------------------------------------------

def syracuse_val(n):
    m = 3 * n + 1
    return (m & -m).bit_length() - 1


def syracuse_step(n):
    m = 3 * n + 1
    return m >> ((m & -m).bit_length() - 1)


def iter_syracuse(k, n):
    if k == 0:
        return n
    return iter_syracuse(k - 1, syracuse_step(n))


def bin_poly(n, k=0):
    if n == 0:
        return sp.Integer(0)
    return (sp.Integer(1) * (X ** k) if (n & 1) else sp.Integer(0)) + bin_poly(n >> 1, k + 1)


def wang_carry_poly(n):
    q_poly, r_poly = sp.div(3 * bin_poly(n) + 1 - bin_poly(3 * n + 1), 2 - X, X, domain="ZZ")
    assert r_poly == 0
    return q_poly


def bk_carry_poly(n):
    q_poly, r_poly = sp.div((X + 1) * bin_poly(n) + 1 - bin_poly(3 * n + 1), 2 - X, X, domain="ZZ")
    assert r_poly == 0
    return q_poly


def gen_mixed_traj(H, x0, t=0, xs=None, ws=None):
    if xs is None:
        xs = [x0]
        ws = []
    if t >= H:
        return xs, ws
    cur = xs[-1]
    if cur % 2 == 1:
        return gen_mixed_traj(H, x0, t + 1, xs + [(3 * cur + 1) // 2], ws + [True])
    return gen_mixed_traj(H, x0, t + 1, xs + [cur // 2], ws + [False])


def run_milestone_2_3_checks():
    xs, ws = gen_mixed_traj(12, 134217755)
    H = len(ws)
    A = sum(map(lambda b: 1 if b else 0, ws))

    def ones_after(t):
        return sum(map(lambda b: 1 if b else 0, ws[t + 1:H]))

    word_c3 = fold_range(H, sp.Integer(0), lambda acc, t: acc + (sp.Integer(3) ** ones_after(t) * X ** t if ws[t] else 0))
    word_cx1 = fold_range(H, sp.Integer(0), lambda acc, t: acc + ((X + 1) ** ones_after(t) * X ** t if ws[t] else 0))
    q_mixed = fold_range(H, sp.Integer(0), lambda acc, t: acc + (sp.Integer(3) ** ones_after(t) * X ** t * wang_carry_poly(xs[t]) if ws[t] else 0))
    c_mixed = fold_range(H, sp.Integer(0), lambda acc, t: acc + ((X + 1) ** ones_after(t) * X ** t * bk_carry_poly(xs[t]) if ws[t] else 0))

    assert sp.expand(3 ** A * bin_poly(xs[0]) + word_c3 - X ** H * bin_poly(xs[H])) == sp.expand((2 - X) * q_mixed)
    assert sp.expand((X + 1) ** A * bin_poly(xs[0]) + word_cx1 - X ** H * bin_poly(xs[H])) == sp.expand((2 - X) * c_mixed)
    word_c_int = fold_range(H, 0, lambda acc, t: acc + (3 ** ones_after(t) * 2 ** t if ws[t] else 0))
    assert int(word_c3.subs(X, 2)) == word_c_int
    assert int(word_cx1.subs(X, 1)) == 2 ** A - 1

    # B-25 Ideal collapse check: ((X+1)^A - X^S) - (3^A - 2^S) divisible by (2 - X)
    def check_b25_and_perron(pair):
        A0, S0 = pair
        rem = sp.rem(((X + 1) ** A0 - X ** S0) - (3 ** A0 - 2 ** S0), 2 - X, X, domain="ZZ")
        assert rem == 0
        f_at_1 = 2 ** A0 - 1
        f_at_2 = 3 ** A0 - 2 ** S0
        assert f_at_1 > 0 and f_at_2 < 0
        roots = sp.nroots((X + 1) ** A0 - X ** S0)
        real_12 = list(filter(lambda r: r.is_real and 1 < float(sp.re(r)) < 2, roots))
        assert len(real_12) == 1, f"Expected unique root in (1,2), got {real_12}"

    list(map(check_b25_and_perron, [(1, 2), (2, 4), (3, 5), (5, 8)]))

    # B-26 Corvaja-Zannier vanishing subsum family check
    def check_b26(K):
        S0, A0 = 10, 6
        D0 = 2 ** S0 - 3 ** A0
        main_terms = [(1, S0, 0), (-1, 0, A0)]
        van_blocks = reduce(
            lambda acc, j: acc + [(1, S0 + 4 * j + 1, 2), (-1, S0 + 4 * j + 4, 0), (-1, S0 + 4 * j + 1, 0)],
            range(K),
            []
        )
        terms = main_terms + van_blocks
        exps = list(map(lambda t: (t[1], t[2]), terms))
        assert len(exps) == len(set(exps))
        tot = sum(map(lambda t: t[0] * (2 ** t[1]) * (3 ** t[2]), terms))
        assert tot == D0 and gcd(tot, D0) == D0
        # Vanishing subsum in block 0
        sub0 = sum(map(lambda t: t[0] * (2 ** t[1]) * (3 ** t[2]), van_blocks[:3]))
        assert sub0 == 0

    list(map(check_b26, [1, 2, 4]))


# ---------------------------------------------------------------------------
# 3. LSB-Window Localization & Cluster Collision (Objects #1 & #6)
# ---------------------------------------------------------------------------

def run_window_and_collision_checks():
    # Dense 128-bit upper quotient u, popcount > 60
    r = 5
    k = 1
    W = 8
    assert (3 ** k) * (r + 1) <= (1 << W)
    assert iter_syracuse(k, r) < r
    u_dense = ((1 << 120) - 1) ^ 0x555555555555
    assert u_dense.bit_count() > 60
    n_dense = (1 << W) * u_dense + r
    assert iter_syracuse(k, n_dense) < n_dense

    # Arbitrary-r ClusterTape isolated steps & collision check (> 2^27)
    c0, g1, c1, g2, c2 = 13, 10, 5, 25, 7
    val_tape = c0 + (1 << g1) * (c1 + (1 << g2) * c2)
    assert val_tape > 134217728
    assert 3 * c0 + 1 < (1 << g1)
    v0 = syracuse_val(c0)
    expected_next = syracuse_step(c0) + (1 << (g1 - v0)) * (3 * c1 + (1 << g2) * (3 * c2))
    assert syracuse_step(val_tape) == expected_next


# ---------------------------------------------------------------------------
# 4. Object #4 & B-27: 14-Feature Joint (2, 3) LP + Exact Farkas Witness
# ---------------------------------------------------------------------------

def bit_len(n):
    return n.bit_length()


def popcount(n):
    return n.bit_count()


def count_runs_bits(n, prev=0):
    if n == 0:
        return 0
    bit = n & 1
    inc = 1 if (bit == 1 and prev == 0) else 0
    return inc + count_runs_bits(n >> 1, bit)


def count_mask(n, mask, target, thresh):
    if n < thresh:
        return 0
    return (1 if (n & mask) == target else 0) + count_mask(n >> 1, mask, target, thresh)


def adj11(n):
    return popcount(n) - count_runs_bits(n)


def adj101(n):
    return count_mask(n, 7, 5, 5)


def adj1001(n):
    return count_mask(n, 15, 9, 9)


def wide_gap_count(n):
    return popcount(n) - (adj11(n) + adj101(n) + adj1001(n) + 1)


def wide_gap_span(n):
    return bit_len(n) - (adj11(n) + 2 * adj101(n) + 3 * adj1001(n) + 1)


def base3_double_carries(k, c=0):
    if k == 0 and c == 0:
        return 0
    nc = (2 * (k % 3) + c) // 3
    return nc + base3_double_carries(k // 3, nc)


def feat14(n):
    ds3 = base3_digits(n)
    return (
        bit_len(n),
        popcount(n),
        count_runs_bits(n),
        adj11(n),
        adj101(n),
        adj1001(n),
        wide_gap_count(n),
        wide_gap_span(n),
        len(ds3),
        ds3.count(0),
        ds3.count(1),
        ds3.count(2),
        sum(ds3),
        base3_double_carries(n),
    )


def feat14_delta(n):
    f0 = feat14(n)
    f1 = feat14(syracuse_step(n))
    return tuple(map(operator.sub, f1, f0))


def run_b27_farkas_audit():
    seeds = [134217955, 134218039, 134218099, 134218171, 134218283, 134218327, 134218355, 134219107]
    weights = [46, 43, 5, 24, 86, 41, 1, 67]

    # Verify strict threshold and strict Syracuse value increase on every seed
    assert all(map(lambda s: s > 134217728 and s % 2 == 1 and syracuse_step(s) > s, seeds))
    deltas = list(map(feat14_delta, seeds))

    # Cross-check with HiGHS LP infeasibility on this exact 8-seed bank
    A_lp = np.array(deltas, dtype=float)
    res = linprog(c=np.zeros(14), A_ub=A_lp, b_ub=-np.ones(8), bounds=(None, None), method="highs")
    assert res.status == 2, f"Expected LP infeasible (status 2), got {res.status}: {res.message}"

    # Verify exact integer nullspace identity across all 14 joint features
    def feat_sum(j):
        return sum(map(lambda pair: pair[0] * pair[1][j], zip(weights, deltas)))

    sums = list(map(feat_sum, range(14)))
    assert all(map(lambda v: v == 0, sums)), f"Non-zero Farkas sum: {sums}"

    # 4-foil check on Object #4 + plus-1 asymmetry
    assert sum(base3_digits(3 * 5 - 1)) == sum(base3_digits(5)) + 1
    assert base3_digits(3 * 7 - 1).count(2) != base3_digits(7).count(2)
    assert base3_digits(5 * 13 + 1).count(2) != base3_digits(13).count(2)


def main():
    run_milestone_1_checks()
    run_milestone_2_3_checks()
    run_window_and_collision_checks()
    run_b27_farkas_audit()
    print("SIX_OBJECTS_V4_LAB_ALL_PASSED")


if __name__ == "__main__":
    main()
