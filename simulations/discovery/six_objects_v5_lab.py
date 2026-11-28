#!/usr/bin/env python3
"""
Loop-free verification and synthesis suite for Phase 63:
CarryWangSystem v5 — Round-2 Upgrades Across All 6 Engines.

Strict compliance:
- Zero ast.For, ast.AsyncFor, ast.While, or list/set/dict/generator comprehensions.
- Uses exact int, fractions.Fraction, sympy, and HiGHS LP pre-solving.
- Pass `--emit-lean` to regenerate W = 16 sieve chunks & popcount = 11 T3 shards.
"""

import ast
from fractions import Fraction
from functools import lru_cache, reduce
from math import gcd
import operator
import pathlib
import sys

import numpy as np
from scipy.optimize import linprog
import sympy as sp


X = sp.Symbol("X")
Y = sp.Symbol("Y")


# ---------------------------------------------------------------------------
# Functional / Recursion Helpers (zero loops, zero comprehensions)
# ---------------------------------------------------------------------------

def fold_range(n, init, fn, idx=0):
    if idx >= n:
        return init
    return fold_range(n, fn(init, idx), fn, idx + 1)


def fold_list(xs, init, fn, idx=0):
    if idx >= len(xs):
        return init
    return fold_list(xs, fn(init, xs[idx]), fn, idx + 1)


def syracuse_val(n):
    m = 3 * n + 1
    return (m & -m).bit_length() - 1


def syracuse_step(n):
    m = 3 * n + 1
    return m >> ((m & -m).bit_length() - 1)


def iter_syracuse_pair(k, n, s=0):
    if k == 0:
        return (n, s)
    m = 3 * n + 1
    v = (m & -m).bit_length() - 1
    return iter_syracuse_pair(k - 1, m >> v, s + v)


def iter_syracuse(k, n):
    return iter_syracuse_pair(k, n)[0]


def odd_part(n):
    return n >> ((n & -n).bit_length() - 1)


def val2(n):
    return (n & -n).bit_length() - 1


def popcount(n):
    return n.bit_count()


def bit_len(n):
    return n.bit_length()


def count_runs_bits(n, prev=0):
    if n == 0:
        return 0
    b = n & 1
    return (1 if (b == 1 and prev == 0) else 0) + count_runs_bits(n >> 1, b)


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


def tropical_v3_bonus(p, a101, a11, a1001):
    p0 = min(p, 28)
    a0 = min(a101, 28) + min(a11, 28) + min(a1001, 28)
    return max(13 * p0, 12 * p0 + 2 * a0, 11 * p0 + 3 * a0)


def tropical_v3_pot(n):
    return 16 * bit_len(n) + 768 - tropical_v3_bonus(popcount(n), adj101(n), adj11(n), adj1001(n))


# ---------------------------------------------------------------------------
# Engine #1 v5A: Valuation-Shielded W = 16 Sieve (29,864 / 32,768 = 91.14%)
# ---------------------------------------------------------------------------

def w16_min_witness(r, x=None, S=0, k=1):
    if x is None:
        x = r
    if k > 16:
        return 0
    m = 3 * x + 1
    v = (m & -m).bit_length() - 1
    nx = m >> v
    nS = S + v
    if nS >= 16:
        return 0
    if (3 ** k) < (1 << nS):
        rhs = r + ((1 << 16) - (1 << (16 - nS)) * (3 ** k))
        if nx < rhs:
            return k
    return w16_min_witness(r, nx, nS, k + 1)


def step_to_char(k):
    if k == 0:
        return "0"
    if k <= 9:
        return chr(ord("0") + k)
    return chr(ord("a") + (k - 10))


def verify_engine1_w16_sieve():
    ks = list(map(w16_min_witness, range(1, 65536, 2)))
    hits = sum(map(lambda k: 1 if k > 0 else 0, ks))
    assert hits == 29864, f"Expected 29864 hits, got {hits}"

    # Verify valuation-shielded drop holds on dense high-bit multiples (u = 2^20 - 1)
    u_dense = (1 << 20) - 1
    assert u_dense.bit_count() == 20
    n3 = (1 << 16) * u_dense + 3
    k3 = w16_min_witness(3)
    assert k3 >= 1 and iter_syracuse(k3, n3) < n3

    # 4-foil break checks: 3n - 1 at 5 (loops) & 5n + 1 at 13 (loops)
    assert ((3 * 5 - 1) >> (((3 * 5 - 1) & -(3 * 5 - 1)).bit_length() - 1)) == 7
    assert ((5 * 13 + 1) >> (((5 * 13 + 1) & -(5 * 13 + 1)).bit_length() - 1)) == 33
    return ks


# ---------------------------------------------------------------------------
# Engine #1 v5B: popcount = 11 (kMax = 9) & popcount = 12 Hard Walls
# ---------------------------------------------------------------------------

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


def build_cert9_dag():
    rhs_lb = 632  # 16 + 768 - (14 * 10 + 12) for popcount = 11 (k = 10)
    memo = {}

    def sz(c0, rest, step, rem, gloss):
        key = (c0, rest, step, rem, gloss)
        if key in memo:
            return memo[key]
        sp = split_overlap(c0, rest)
        if sp is not None:
            (ca, rsa, da), (cb, rsb) = sp
            res = 1 + sz(ca, rsa, step, max(0, rem - da), gloss + da) + sz(cb, rsb, step, rem, gloss)
        elif not rest:
            if rem >= 1:
                res = 1
            elif c0 % 2 == 0:
                assert c0 != 0
                res = 1 + sz(c0 // 2, (), step, 0, gloss)
            else:
                lhs = 16 * bit_len(c0) + 768 - tropical_v3_bonus(popcount(c0), adj101(c0), adj11(c0), adj1001(c0))
                if step >= 1 and lhs < rhs_lb + 16 * gloss:
                    res = 1
                else:
                    assert step < 9, f"pop11 failure at tail c0={c0}"
                    res = 1 + sz(3 * c0 + 1, (), step + 1, 0, gloss)
        else:
            gmin1, c1 = rest[0]
            rs = rest[1:]
            if c0 % 2 == 0:
                if gmin1 >= 2:
                    res = 1 + sz(c0 // 2, ((gmin1 - 1, c1),) + rs, step, max(0, rem - 1), gloss + 1)
                else:
                    res = (
                        1
                        + sz(c0 // 2 + c1, rs, step, max(0, rem - 1), gloss + 1)
                        + sz(c0 // 2, ((1, c1),) + rs, step, max(0, rem - 1), gloss + 1)
                    )
            else:
                clast = rest[-1][1]
                cs = (c0,) + tuple(map(lambda x: x[1], rest))
                lhs = 16 * bit_len(clast) + 768 - tropical_v3_bonus(
                    sum(map(popcount, cs)),
                    sum(map(adj101, cs)),
                    sum(map(adj11, cs)),
                    sum(map(adj1001, cs)),
                )
                if step >= 1 and lhs < rhs_lb + 16 * gloss:
                    res = 1
                else:
                    assert step < 9, f"pop11 failure at multi c0={c0}, rest={rest}"
                    res = 1 + sz(
                        3 * c0 + 1,
                        tuple(map(lambda gc: (gc[0], 3 * gc[1]), rest)),
                        step + 1,
                        rem,
                        gloss,
                    )
        memo[key] = res
        return res

    tot = sz(1, ((1, 1),) * 10, 0, 27, 0)
    return tot, memo


def verify_engine1_pop11_and_hard_walls():
    def diffs_for(seed, kmax):
        p0 = tropical_v3_pot(seed)
        return list(map(lambda k: tropical_v3_pot(iter_syracuse(k, seed)) - p0, range(1, kmax + 1)))

    # Hard wall at popcount = 11: 201,334,303 fails k=1..8 and drops -24 at k=9
    assert 201334303 > 134217728 and popcount(201334303) == 11
    d11 = diffs_for(201334303, 9)
    assert d11 == [14, 4, 18, 34, 4, 6, 2, 6, -24], f"Unexpected pop11 diffs: {d11}"

    # Hard wall at popcount = 12: 218,104,767 fails k=1..11 and drops -54 at k=12
    assert 218104767 > 134217728 and popcount(218104767) == 12
    d12 = diffs_for(218104767, 12)
    assert d12 == [16, 18, 4, 22, 10, 36, 36, 20, 24, 26, 40, -54], f"Unexpected pop12 diffs: {d12}"

    tot_nodes, _ = build_cert9_dag()
    assert tot_nodes == 3414919, f"Expected 3414919 total nodes, got {tot_nodes}"


# ---------------------------------------------------------------------------
# Engine #1 v5C: Signed Balanced 2D Carry-Stokes
# ---------------------------------------------------------------------------

def bal_tile_23(r, d):
    s = (3 * r + d + 1) // 2
    return (s, 3 * r + d - 2 * s)


def bal_tile_32(r, d):
    s = (2 * r + d + 1) // 3
    return (s, 2 * r + d - 3 * s)


def signed_row_pass(stile, r, ds):
    if not ds:
        return ([], r)
    s, e = stile(r, ds[0])
    bot_rest, end_r = signed_row_pass(stile, e, ds[1:])
    return ([s] + bot_rest, end_r)


def signed_grid_rows(stile, left, top):
    if not left:
        return (top, [])
    bot1, right0 = signed_row_pass(stile, left[0], top)
    bot_f, right_rest = signed_grid_rows(stile, left[1:], bot1)
    return (bot_f, [right0] + right_rest)


def poly_x_list(xs, idx=0):
    if idx >= len(xs):
        return sp.Integer(0)
    return sp.Integer(xs[idx]) * (X ** idx) + poly_x_list(xs, idx + 1)


def poly_y_list(ys, idx=0):
    if idx >= len(ys):
        return sp.Integer(0)
    return sp.Integer(ys[idx]) * (Y ** idx) + poly_y_list(ys, idx + 1)


def signed_row_flux_r(stile, r, ds, j=0):
    if not ds:
        return sp.Integer(0)
    _, e = stile(r, ds[0])
    return sp.Integer(r) * (Y ** j) + signed_row_flux_r(stile, e, ds[1:], j + 1)


def signed_flux_r(stile, left, top, i=0):
    if not left:
        return sp.Integer(0)
    bot1, _ = signed_row_pass(stile, left[0], top)
    return (X ** i) * signed_row_flux_r(stile, left[0], top) + signed_flux_r(stile, left[1:], bot1, i + 1)


def signed_flux_d(stile, left, top, i=0):
    if not left:
        return sp.Integer(0)
    bot1, _ = signed_row_pass(stile, left[0], top)
    return (X ** i) * poly_y_list(top) + signed_flux_d(stile, left[1:], bot1, i + 1)


def verify_engine1_signed_stokes():
    def check_grid(p, q, stile, left, top):
        bot, right = signed_grid_rows(stile, left, top)
        R = signed_flux_r(stile, left, top)
        D = signed_flux_d(stile, left, top)
        lhs = sp.expand((q * Y - 1) * X * R - (p - X) * Y * D)
        rhs = sp.expand(
            X * (Y ** len(top) * poly_x_list(right) - poly_x_list(left))
            + p * Y * (X ** len(left) * poly_y_list(bot) - poly_y_list(top))
        )
        assert lhs == rhs
        assert all(map(lambda r: r in (-1, 0, 1), right))

    check_grid(2, 3, bal_tile_23, [1, -1, 0, 1], [-1, 1, 0, -1, 1])
    check_grid(3, 2, bal_tile_32, [-1, 1, 0, -1], [1, 0, -1, 1])


# ---------------------------------------------------------------------------
# Engine #2 v3: Slack-Free Carry Conservation & Hasse Moment (X = 1)
# ---------------------------------------------------------------------------

def bin_poly(n, k=0):
    if n == 0:
        return sp.Poly(0, X)
    return sp.Poly(n % 2, X) + sp.Poly(X, X) * bin_poly(n // 2, k + 1)


def bk_carry_poly(n):
    q_poly, r_poly = sp.div((X + 1) * bin_poly(n).as_expr() + 1 - bin_poly(3 * n + 1).as_expr(), 2 - X, X, domain="ZZ")
    assert r_poly == 0
    return sp.Poly(q_poly, X)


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


def bit_moment(n):
    return int(sp.diff(bin_poly(n).as_expr(), X).subs(X, 1))


def base3_sum(n):
    return 0 if n == 0 else (n % 3) + base3_sum(n // 3)


def base3_double_carries(k, c=0):
    if k == 0 and c == 0:
        return 0
    nc = (2 * (k % 3) + c) // 3
    return nc + base3_double_carries(k // 3, nc)


def verify_engine2_slack_free_and_moment():
    xs, ws = gen_mixed_traj(12, 134217755)
    H = len(ws)
    A = sum(map(lambda b: 1 if b else 0, ws))

    def syr_carries(m):
        return (m + 1) & ~m

    def bk_eval_one(m):
        return int(bk_carry_poly(m).eval(1))

    # Slack-free identity: sum(carries) + pop(x_H) == pop(x_0) + A + sum_{w_t} pop(x_t)
    carries_sum = fold_range(H, 0, lambda acc, t: acc + (bk_eval_one(xs[t]) if ws[t] else 0))
    odd_pop_sum = fold_range(H, 0, lambda acc, t: acc + (popcount(xs[t]) if ws[t] else 0))
    assert carries_sum + popcount(xs[H]) == popcount(xs[0]) + A + odd_pop_sum

    # All-word base-3 Kummer identity:
    # 2*sum_{t<H} base3_sum(x_{t+1}) = sum_{t<H} base3_sum(x_t) + A + 2*sum_{t<H} base3_double_carries(x_{t+1})
    b3_lhs = fold_range(H, 0, lambda acc, t: acc + 2 * base3_sum(xs[t + 1]))
    b3_rhs = (
        fold_range(H, 0, lambda acc, t: acc + base3_sum(xs[t]))
        + A
        + 2 * fold_range(H, 0, lambda acc, t: acc + base3_double_carries(xs[t + 1]))
    )
    assert b3_lhs == b3_rhs

    # First Hasse derivative at X = 1
    def ones_after(t):
        return sum(map(lambda b: 1 if b else 0, ws[t + 1 : H]))

    word_cx1 = fold_range(H, sp.Integer(0), lambda acc, t: acc + ((X + 1) ** ones_after(t) * X ** t if ws[t] else 0))
    c_mixed = fold_range(H, sp.Integer(0), lambda acc, t: acc + ((X + 1) ** ones_after(t) * X ** t * bk_carry_poly(xs[t]).as_expr() if ws[t] else 0))

    lhs_deriv = (
        A * (2 ** (A - 1)) * popcount(xs[0])
        + (2 ** A) * bit_moment(xs[0])
        + int(sp.diff(word_cx1, X).subs(X, 1))
        - (H * popcount(xs[H]) + bit_moment(xs[H]))
    )
    rhs_deriv = int(sp.diff(c_mixed, X).subs(X, 1)) - int(sp.expand(c_mixed).subs(X, 1))
    assert lhs_deriv == rhs_deriv


# ---------------------------------------------------------------------------
# Engine #3 v3: Two-Sided Perron-Golden Sandwich & Rhin kappa=14 Repulsion
# ---------------------------------------------------------------------------

def bisect_perron(A, S, lo=Fraction(1, 1), hi=Fraction(2, 1), steps=85):
    if steps == 0:
        return (lo + hi) / 2
    mid = (lo + hi) / 2
    val = (mid + 1) ** A - mid ** S
    if val > 0:
        return bisect_perron(A, S, mid, hi, steps - 1)
    return bisect_perron(A, S, lo, mid, steps - 1)


def verify_engine3_perron_sandwich():
    def check_pair(pair):
        A, S = pair
        if 3 ** A >= 2 ** S:
            return True
        D = Fraction(2 ** S - 3 ** A, 1)
        rho = bisect_perron(A, S)
        gap = Fraction(2, 1) - rho
        lo = D / Fraction(S * (2 ** (S - 1)), 1)
        hi = (6 * D) / Fraction((3 * S - 2 * A) * (3 ** A), 1)
        assert lo < gap <= hi, f"Sandwich failed at (A={A}, S={S}): {float(lo)} < {float(gap)} <= {float(hi)}"
        return True

    cf_approx_pairs = (
        (1, 2), (2, 4), (3, 5), (4, 7), (5, 8), (6, 10), (7, 12), (8, 13),
        (9, 15), (10, 16), (11, 18), (12, 20), (13, 21), (14, 23), (15, 24),
        (17, 27), (19, 31), (20, 32), (21, 34), (24, 39), (27, 43), (29, 46),
        (30, 48), (31, 50), (35, 56), (37, 59), (41, 65), (44, 70), (50, 80), (53, 85),
    )
    assert all(map(check_pair, cf_approx_pairs))


# ---------------------------------------------------------------------------
# Engine #4 v2: Multi-Horizon (k = 1, 2, 3, 4) B-28 Joint (2, 3) Farkas Rays
# ---------------------------------------------------------------------------

def base3_digits(n):
    if n == 0:
        return []
    return [n % 3] + base3_digits(n // 3)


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


def verify_engine4_b28_farkas():
    rays = (
        (
            1,
            (134217955, 134218039, 134218099, 134218171, 134218283, 134218327, 134218355, 134219107),
            (46, 43, 5, 24, 86, 41, 1, 67),
        ),
        (
            2,
            (134218185, 134218299, 134222283, 134222473, 134224089, 134224105, 134224331, 134227513),
            (7, 26, 2, 6, 8, 61, 7, 12),
        ),
        (
            3,
            (134228807, 588558631, 585343399, 581081179, 551326985, 543920073, 142195623, 157284169),
            (10329, 3917, 11859, 15442, 4417, 4784, 17612, 30724),
        ),
        (
            4,
            (150063851, 679047805, 541911251, 661369427, 774740551, 835134035, 780386939, 550953939),
            (2146, 10370, 3910, 8552, 4739, 2294, 5675, 4577),
        ),
    )

    def check_ray(spec):
        k, seeds, weights = spec
        targets = tuple(map(lambda s: iter_syracuse(k, s), seeds))
        assert all(map(lambda st: 134217728 < st[0] < st[1] < (1 << 32) and st[0] % 2 == 1, zip(seeds, targets)))
        deltas = list(map(lambda st: tuple(map(operator.sub, feat14(st[1]), feat14(st[0]))), zip(seeds, targets)))
        sums = list(map(lambda j: sum(map(lambda wd: wd[0] * wd[1][j], zip(weights, deltas))), range(14)))
        assert all(map(lambda v: v == 0, sums)), f"Non-zero B-28 ray sum for k={k}: {sums}"
        # Confirm HiGHS LP also returns infeasible on these exact 8 seeds
        res = linprog(c=np.zeros(14), A_ub=np.array(deltas, dtype=float), b_ub=-np.ones(len(seeds)), bounds=(None, None), method="highs")
        assert res.status == 2, f"Expected LP infeasible at k={k}, got {res.status}"
        return True

    assert all(map(check_ray, rays))


# ---------------------------------------------------------------------------
# Engine #5 v2: 4-Cluster 2-Stage Hierarchical ScalePeel Witness
# ---------------------------------------------------------------------------

def word_c_int(S, w_fn, k=0, acc=0, a_rem=None):
    if a_rem is None:
        a_rem = sum(map(lambda i: 1 if w_fn(i) else 0, range(S)))
    if k >= S:
        return acc
    if w_fn(k):
        na = a_rem - 1
        return word_c_int(S, w_fn, k + 1, acc + (2 ** k) * (3 ** na), na)
    return word_c_int(S, w_fn, k + 1, acc, a_rem)


def verify_engine5_hierarchical_cascade():
    # S = 8, A = 5, mask = 171 (binary 10101011 => ones at {0, 1, 3, 5, 7}, 4 clusters [(0,2),(3,1),(5,1),(7,1)])
    S, A, D = 8, 5, 256 - 243
    w4 = lambda k: (k % 8) in (0, 1, 3, 5, 7)
    wc = word_c_int(S, w4)
    assert D == 13 and wc == 431
    # Stage 1 peel (top cluster a_last = 1): 431 + 13 = 444 = 3^1 * 148, |Delta1| = 148 >= 13 (1-peel insufficient!)
    assert wc + D == 3 * 148 and abs(148) >= D
    # Stage 2 peel (3^3 with c2 = -1): 148 + (-1) * 13 = 135 = 3^3 * 5, leaving R2 = 5 with 0 < |R2| < D!
    assert 148 - D == 27 * 5 and 0 < abs(5) < D
    assert wc % D != 0


# ---------------------------------------------------------------------------
# Engine #6 v2: ClusterTape.stepExact Unconditional Commutation & Register Erasure
# ---------------------------------------------------------------------------

def eval_cells(cells):
    if not cells:
        return 0
    g, c = cells[0]
    return (1 << g) * (c + eval_cells(cells[1:]))


def tape_eval(c0, cells):
    return c0 + eval_cells(cells)


def map_mul3(cells):
    return tuple(map(lambda gc: (gc[0], 3 * gc[1]), cells))


def shift_head_gap(d, cells):
    if not cells:
        return ()
    g, c = cells[0]
    return ((g + d, c),) + cells[1:]


def coalesce_even(m, cells):
    if not cells:
        return (odd_part(m), ())
    g1, c1 = cells[0]
    rest = cells[1:]
    v = val2(m)
    op = odd_part(m)
    if v < g1 and op < (1 << (g1 - v)):
        return (op, ((g1 - v, c1),) + rest)
    if v < g1:
        return coalesce_even(op + (1 << (g1 - v)) * c1, shift_head_gap(g1 - v, rest))
    return coalesce_even((m >> g1) + c1, rest)


def step_exact(c0, cells):
    return coalesce_even(3 * c0 + 1, map_mul3(cells))


def verify_engine6_step_exact():
    test_tapes = (
        # Isolated: 13 + 2^10*(5 + 2^25*7) > 2^27
        (13, ((10, 5), (25, 7)), False),
        # Collision erasure (3 -> 2): 2^3 <= 3*5 + 1 = 16
        (5, ((3, 3), (8, 5), (20, 7)), True),
        # Cascading carry collision erasure (> 2^27, 3 -> <=2)
        (15, ((4, 1), (10, 3), (20, 5)), True),
        # Multi-register valuation absorption erasure (> 2^27)
        (7, ((2, 3), (3, 1), (25, 9)), True),
    )

    def check_tape(spec):
        c0, cells, collides = spec
        n0 = tape_eval(c0, cells)
        c0_next, cells_next = step_exact(c0, cells)
        n1 = tape_eval(c0_next, cells_next)
        assert c0_next >= 1 and c0_next % 2 == 1
        assert n1 == syracuse_step(n0), f"Commutation fail: {n1} != {syracuse_step(n0)}"
        assert len(cells_next) <= len(cells)
        if collides:
            assert len(cells_next) < len(cells), f"No register erasure on collision: {cells} -> {cells_next}"
        return True

    assert all(map(check_tape, test_tapes))


# ---------------------------------------------------------------------------
# AST Loop-Free Check & Lean Shard Emitter (--emit-lean)
# ---------------------------------------------------------------------------

def emit_w16_sieve_lean(ks, out_path):
    # Pack 32 chunks of 1024 odd residues, each as 16 words of 64 residues (320 bits per word)
    def pack_chunk(c):
        start = 1024 * c
        sub = ks[start : start + 1024]
        words = list(
            map(
                lambda b: reduce(
                    lambda acc, i: acc | (sub[64 * b + i] << (5 * i)),
                    range(64),
                    0,
                ),
                range(16),
            )
        )
        hits = sum(map(lambda k: 1 if k > 0 else 0, sub))
        return (c, words, hits)

    chunks = list(map(pack_chunk, range(32)))
    chunk_defs = "\n\n".join(
        map(
            lambda ch: f"private def w16Chunk{ch[0]} : List Nat :=\n  [" + ", ".join(map(str, ch[1])) + "]",
            chunks,
        )
    )
    val_cases = "\n".join(map(lambda ch: f"  | {ch[0]} => w16Chunk{ch[0]}", chunks))
    chunk_thms = "\n\n".join(
        map(
            lambda ch: (
                f"set_option maxHeartbeats 8000000 in\n"
                f"set_option maxRecDepth 65536 in\n"
                f"private theorem w16Chunk{ch[0]}_ok :\n"
                f"    verifyW16List {2 * (1024 * ch[0]) + 1} w16Chunk{ch[0]} 0 = some {ch[2]} := by\n"
                f"  rfl"
            ),
            chunks,
        )
    )
    sum_chunks = "\n".join(
        map(
            lambda ch: (
                f"  have hs{ch[0]} : sumBelow (fun i => if 0 < (w16Chunk{ch[0]}.getD (i / 64) 0 / 32 ^ (i % 64)) % 32 then 1 else 0) 1024 = {ch[2]} := by\n"
                f"    have h := (verifyW16List_sound w16Chunk{ch[0]} {2 * (1024 * ch[0]) + 1} 0 {ch[2]} (by decide) w16Chunk{ch[0]}_ok).1\n"
                f"    have hlen : 64 * w16Chunk{ch[0]}.length = 1024 := rfl\n"
                f"    rw [hlen] at h\n"
                f"    omega"
            ),
            chunks,
        )
    )

    def block_thm(ch):
        c = ch[0]
        return (
            f"  have hb{c} : sumBelow (fun i => if 0 < w16Witness (1024 * {c} + i) then 1 else 0) 1024 = {ch[2]} := by\n"
            f"    have hcon : sumBelow (fun i => if 0 < w16Witness (1024 * {c} + i) then 1 else 0) 1024 =\n"
            f"        sumBelow (fun i => if 0 < (w16Chunk{c}.getD (i / 64) 0 / 32 ^ (i % 64)) % 32 then 1 else 0) 1024 := by\n"
            f"      refine sumBelow_congr_63 1024 fun i hi => ?_\n"
            f"      have hdiv : (1024 * {c} + i) / 1024 = {c} := by omega\n"
            f"      have hmod : (1024 * {c} + i) % 1024 = i := by omega\n"
            f"      have hm64 : (1024 * {c} + i) % 64 = i % 64 := by omega\n"
            f"      rw [w16Witness, hdiv, hmod, hm64]\n"
            f"      rfl\n"
            f"    rw [hcon, hs{c}]"
        )

    block_thms = "\n".join(map(block_thm, chunks))
    fold_adds = "\n".join(
        map(
            lambda c: (
                f"  have hsum{c + 1} : sumBelow (fun j => if 0 < w16Witness j then 1 else 0) {1024 * (c + 1)} =\n"
                f"      sumBelow (fun j => if 0 < w16Witness j then 1 else 0) {1024 * c} + {chunks[c][2]} := by\n"
                f"    rw [show ({1024 * (c + 1)} : Nat) = 1024 * {c} + 1024 by decide, sumBelow_add, hb{c}]"
            ),
            range(32),
        )
    )
    sound_dispatch = "\n".join(
        map(
            lambda ch: (
                f"  · have hcj : j / 1024 = {ch[0]} := by omega\n"
                f"    have hlt64 : j % 1024 < 64 * w16Chunk{ch[0]}.length := by simp [w16Chunk{ch[0]}]; exact hmod\n"
                f"    have hstep := (verifyW16List_sound w16Chunk{ch[0]} {2 * (1024 * ch[0]) + 1} 0 {ch[2]} (by decide) w16Chunk{ch[0]}_ok).2 (j % 1024) hlt64\n"
                f"    have hm64 : (j % 1024) % 64 = j % 64 := by omega\n"
                f"    have hkv : w16Witness j = (w16Chunk{ch[0]}.getD ((j % 1024) / 64) 0 / 32 ^ ((j % 1024) % 64)) % 32 := by\n"
                f"      rw [w16Witness, hcj, hm64]; rfl\n"
                f"    have hr : {2 * (1024 * ch[0]) + 1} + 2 * (j % 1024) = 2 * j + 1 := by omega\n"
                f"    rw [hkv] at hk ⊢; rw [hr] at hstep; exact hstep hk u hu"
            ),
            chunks,
        )
    )
    chunk_disj = " ∨ ".join(map(lambda c: f"j / 1024 = {c}", range(32)))
    chunk_pats = " | ".join(map(lambda c: f"hc{c}", range(32)))

    content = f"""import CollatzLean.WindowLocalizedDrop

namespace CollatzLean

/-!
# Phase 63 Milestone 1A: `91.14%` Valuation-Shielded `W = 16` Window Sieve

1. **Valuation-Shielded Unbounded-`popcount` Drop (`lsb_window_valuation_shielded_drop`):**
   for any `u ≥ 1`, odd `r`, and `k ≥ 1`, if `S_k := sumSyracuseVal k r < W`, `3^k < 2^S_k`, and
   `iterSyracuse k r < r + (2^W - 2^(W - S_k) * 3^k)`, then `iterSyracuse k (2^W * u + r) < 2^W * u + r`.
2. **Pure-Kernel `W = 16` Sieve (`29,864 / 32,768 = 91.14%`, `window_shielded_sieve16_density`):**
   verifies `29,864` contracting odd residues modulo `2^16` via `32` pure-kernel `decide` chunks
   (zero `Lean.ofReduceBool`), proving pointwise contraction for arbitrary upper Hamming weight.
-/

theorem lsb_window_valuation_shielded_drop (r W k u : Nat)
    (hu : 1 ≤ u) (_hr_odd : r % 2 = 1) (_hk : 1 ≤ k)
    (hsum : sumSyracuseVal k r < W)
    (hratio : 3 ^ k < 2 ^ sumSyracuseVal k r)
    (hrem : iterSyracuse k r < r + (2 ^ W - 2 ^ (W - sumSyracuseVal k r) * 3 ^ k)) :
    iterSyracuse k (2 ^ W * u + r) < 2 ^ W * u + r := by
  have hev := iterSyracuse_two_pow_add_of_sumVal_lt k W u r hsum
  have hpowW : 2 ^ W = 2 ^ (W - sumSyracuseVal k r) * 2 ^ sumSyracuseVal k r := by
    have hs : (W - sumSyracuseVal k r) + sumSyracuseVal k r = W := by omega
    rw [← Nat.pow_add, hs]
  have hlt_pow : 2 ^ (W - sumSyracuseVal k r) * 3 ^ k < 2 ^ W := by
    rw [hpowW]
    exact (Nat.mul_lt_mul_left (one_le_pow_pos 2 _ (by decide))).mpr hratio
  have hgap_pos : 1 ≤ 2 ^ W - 2 ^ (W - sumSyracuseVal k r) * 3 ^ k := by omega
  have hgap_mul : 2 ^ W - 2 ^ (W - sumSyracuseVal k r) * 3 ^ k ≤
      (2 ^ W - 2 ^ (W - sumSyracuseVal k r) * 3 ^ k) * u :=
    Nat.le_mul_of_pos_right _ hu
  have hdiff_eq : (2 ^ W - 2 ^ (W - sumSyracuseVal k r) * 3 ^ k) * u =
      2 ^ W * u - 2 ^ (W - sumSyracuseVal k r) * (3 ^ k * u) := by
    rw [Nat.sub_mul, Nat.mul_assoc]
  have hmul_le : 2 ^ (W - sumSyracuseVal k r) * (3 ^ k * u) ≤ 2 ^ W * u := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right u (by omega)
  rw [hev]
  omega

private theorem val2_two_pow_mul_odd_w16 (v t : Nat) (ht : t % 2 = 1) :
    val2 (2 ^ v * t) = v := by
  induction v with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, val2]
    have hne : t % 2 ≠ 0 := by omega
    simp [hne]
  | succ v ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
    have hpos : 0 < 2 * (2 ^ v * t) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (one_le_pow_pos 2 v (by decide)) (by omega))
    have hev : (2 * (2 ^ v * t)) % 2 = 0 := by omega
    have hdiv : (2 * (2 ^ v * t)) / 2 = 2 ^ v * t := by omega
    rw [val2]
    simp only [hpos, hev, and_self, ↓reduceDIte, hdiv]
    rw [ih]

def stripTwosFuel : Nat → Nat → Nat → Nat × Nat
  | 0, acc, m => (acc, m)
  | fuel + 1, acc, m =>
      if m = 0 then (acc, 0)
      else if m % 2 = 0 then stripTwosFuel fuel (acc + 1) (m / 2)
      else (acc, m)

private theorem stripTwosFuel_spec (fuel acc m : Nat) (hm : 1 ≤ m) :
    2 ^ (stripTwosFuel fuel acc m).1 * (stripTwosFuel fuel acc m).2 = 2 ^ acc * m ∧
    1 ≤ (stripTwosFuel fuel acc m).2 := by
  induction fuel generalizing acc m with
  | zero => exact ⟨rfl, hm⟩
  | succ fuel ih =>
    rw [stripTwosFuel]
    have hne : m ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    by_cases hev : m % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hm2 : 1 ≤ m / 2 := by omega
      have ih' := ih (acc + 1) (m / 2) hm2
      rw [Nat.pow_succ, Nat.mul_assoc (2 ^ acc) 2 (m / 2)] at ih'
      have hdm : 2 * (m / 2) = m := by omega
      rw [hdm] at ih'
      exact ih'
    · simp only [hev, ↓reduceIte]
      exact ⟨trivial, hm⟩

def syracuseStepCheck (x : Nat) : Option (Nat × Nat) :=
  let pr := stripTwosFuel 16 0 (3 * x + 1)
  if pr.2 % 2 = 1 then some (pr.2, pr.1) else none

private theorem syracuseStepCheck_sound {{x nx v : Nat}} (hs : syracuseStepCheck x = some (nx, v)) :
    nx = syracuseStep x ∧ v = syracuseVal x := by
  unfold syracuseStepCheck at hs
  dsimp at hs
  have hsp := (stripTwosFuel_spec 16 0 (3 * x + 1) (by omega)).1
  rw [Nat.pow_zero, Nat.one_mul] at hsp
  generalize hpr : stripTwosFuel 16 0 (3 * x + 1) = pr at hs hsp
  by_cases hodd : pr.2 % 2 = 1
  · simp only [hodd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have heq : 3 * x + 1 = 2 ^ pr.1 * pr.2 := hsp.symm
    refine ⟨?_, ?_⟩
    · unfold syracuseStep
      rw [heq, oddPart_two_pow_mul_odd_62 _ _ hodd]
    · unfold syracuseVal
      rw [heq, val2_two_pow_mul_odd_w16 _ _ hodd]
  · simp [hodd] at hs

def iterSyracuseCheck : Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, x, S, p3 => some (x, S, p3)
  | k + 1, x, S, p3 =>
      match syracuseStepCheck x with
      | none => none
      | some (nx, v) =>
          if S + v < 16 then iterSyracuseCheck k nx (S + v) (3 * p3) else none

private theorem sumSyracuseVal_succ_step_63 (k x : Nat) :
    sumSyracuseVal (k + 1) x = syracuseVal x + sumSyracuseVal k (syracuseStep x) := by
  unfold sumSyracuseVal
  rw [Nat.add_comm k 1, sumBelow_add]
  have h1 : sumBelow (fun i => syracuseVal (iterSyracuse i x)) 1 = syracuseVal x := by
    rw [sumBelow, sumBelow]; simp [iterSyracuse]
  rw [h1]
  congr 1
  have hcon : ∀ i, i < k →
      syracuseVal (iterSyracuse (1 + i) x) = syracuseVal (iterSyracuse i (syracuseStep x)) := by
    intro i _
    rw [iterSyracuse_add 1 i x]; rfl
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [sumBelow, sumBelow, ih (fun i hi => hcon i (by omega)), hcon m (by omega)]

private theorem iterSyracuseCheck_sound :
    ∀ (k x S p3 xf Sf p3f : Nat),
      S < 16 →
      iterSyracuseCheck k x S p3 = some (xf, Sf, p3f) →
      xf = iterSyracuse k x ∧ Sf = S + sumSyracuseVal k x ∧ Sf < 16 ∧ p3f = p3 * 3 ^ k
  | 0, x, S, p3, xf, Sf, p3f, hS, h => by
    simp only [iterSyracuseCheck, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, by simp [sumSyracuseVal, sumBelow], hS, by simp⟩
  | k + 1, x, S, p3, xf, Sf, p3f, _hS, h => by
    unfold iterSyracuseCheck at h
    cases hst : syracuseStepCheck x with
    | none => simp [hst] at h
    | some pr =>
      rcases pr with ⟨nx, v⟩
      simp only [hst] at h
      by_cases hlt : S + v < 16
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨hnx, hv⟩ := syracuseStepCheck_sound hst
        obtain ⟨ih_x, ih_S, ih_lt, ih_p3⟩ :=
          iterSyracuseCheck_sound k nx (S + v) (3 * p3) xf Sf p3f hlt h
        refine ⟨?_, ?_, ih_lt, ?_⟩
        · rw [ih_x, hnx, Nat.add_comm k 1, iterSyracuse_add 1 k x]; rfl
        · rw [ih_S, hnx, hv, sumSyracuseVal_succ_step_63, Nat.add_assoc]
        · rw [ih_p3, Nat.pow_succ]
          calc (3 * p3) * 3 ^ k = p3 * 3 * 3 ^ k := by rw [Nat.mul_comm 3 p3]
            _ = p3 * (3 * 3 ^ k) := Nat.mul_assoc _ _ _
            _ = p3 * (3 ^ k * 3) := by rw [Nat.mul_comm 3 (3 ^ k)]
      · simp [hlt] at h

private theorem sumBelow_one_shift_63 (f : Nat → Nat) (n : Nat) :
    sumBelow f (n + 1) = f 0 + sumBelow (fun i => f (i + 1)) n := by
  induction n with
  | zero => rw [sumBelow, sumBelow, sumBelow]; omega
  | succ m ih =>
    rw [sumBelow, ih, sumBelow]
    omega

private theorem sumBelow_congr_63 (n : Nat) {{f g : Nat → Nat}}
    (h : ∀ i, i < n → f i = g i) : sumBelow f n = sumBelow g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumBelow, sumBelow, ih (fun i hi => h i (by omega)), h m (by omega)]

def verifyW16Chunk : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, hits => some hits
  | count + 1, r, chunk, hits =>
      let k := chunk % 32
      if k = 0 then
        verifyW16Chunk count (r + 2) (chunk / 32) hits
      else
        match iterSyracuseCheck k r 0 1 with
        | none => none
        | some (xf, Sf, p3f) =>
            if (p3f < 2 ^ Sf) && (xf < r + (2 ^ 16 - 2 ^ (16 - Sf) * p3f)) then
              verifyW16Chunk count (r + 2) (chunk / 32) (hits + 1)
            else none

private theorem verifyW16Chunk_sound :
    ∀ (count r chunk hits out : Nat),
      r % 2 = 1 →
      verifyW16Chunk count r chunk hits = some out →
      out = hits + sumBelow (fun i => if 0 < (chunk / 32 ^ i) % 32 then 1 else 0) count ∧
      ∀ (i : Nat), i < count →
        0 < (chunk / 32 ^ i) % 32 →
        ∀ (u : Nat), 1 ≤ u →
          iterSyracuse ((chunk / 32 ^ i) % 32) (2 ^ 16 * u + (r + 2 * i)) <
            2 ^ 16 * u + (r + 2 * i)
  | 0, r, chunk, hits, out, _, h => by
    simp only [verifyW16Chunk, Option.some.injEq] at h
    subst h
    refine ⟨by simp [sumBelow], fun i hi => by omega⟩
  | count + 1, r, chunk, hits, out, hr, h => by
    have hshift :
        sumBelow (fun i => if 0 < (chunk / 32 ^ i) % 32 then 1 else 0) (count + 1) =
          (if 0 < chunk % 32 then 1 else 0) +
            sumBelow (fun i => if 0 < ((chunk / 32) / 32 ^ i) % 32 then 1 else 0) count := by
      rw [sumBelow_one_shift_63]
      simp only [Nat.pow_zero, Nat.div_one]
      congr 1
      refine sumBelow_congr_63 count fun i _ => ?_
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 32 (32 ^ i), ← Nat.pow_succ]
    unfold verifyW16Chunk at h
    dsimp only at h
    by_cases hk0 : chunk % 32 = 0
    · simp only [hk0, ↓reduceIte] at h
      obtain ⟨ih_out, ih_drop⟩ :=
        verifyW16Chunk_sound count (r + 2) (chunk / 32) hits out (by omega) h
      refine ⟨?_, ?_⟩
      · have hz : (if 0 < chunk % 32 then 1 else 0) = 0 := by simp [hk0]
        rw [ih_out, hshift, hz]; omega
      · intro i hi hki u hu
        cases i with
        | zero => simp [hk0] at hki
        | succ j =>
          have hdiv : chunk / 32 ^ (j + 1) = (chunk / 32) / 32 ^ j := by
            rw [Nat.pow_succ, Nat.mul_comm (32 ^ j) 32, ← Nat.div_div_eq_div_mul]
          rw [hdiv] at hki ⊢
          have hdr := ih_drop j (by omega) hki u hu
          have hreq : r + 2 + 2 * j = r + 2 * (j + 1) := by omega
          rw [hreq] at hdr
          exact hdr
    · simp only [hk0, ↓reduceIte] at h
      cases hit : iterSyracuseCheck (chunk % 32) r 0 1 with
      | none => simp [hit] at h
      | some tri =>
        rcases tri with ⟨xf, Sf, p3f⟩
        simp only [hit] at h
        by_cases hcond : ((p3f < 2 ^ Sf) && (xf < r + (2 ^ 16 - 2 ^ (16 - Sf) * p3f))) = true
        · simp only [hcond, ↓reduceIte] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨ih_out, ih_drop⟩ :=
            verifyW16Chunk_sound count (r + 2) (chunk / 32) (hits + 1) out (by omega) h
          obtain ⟨hxf, hSf, hSf16, hp3f⟩ := iterSyracuseCheck_sound (chunk % 32) r 0 1 xf Sf p3f (by decide) hit
          rw [Nat.zero_add] at hSf
          rw [Nat.one_mul] at hp3f
          refine ⟨?_, ?_⟩
          · have hpos : (if 0 < chunk % 32 then 1 else 0) = 1 := by
              have hp : 0 < chunk % 32 := by omega
              simp [hp]
            rw [ih_out, hshift, hpos]; omega
          · intro i hi hki u hu
            cases i with
            | zero =>
              simp only [Nat.pow_zero, Nat.div_one, Nat.mul_zero, Nat.add_zero] at hki ⊢
              apply lsb_window_valuation_shielded_drop r 16 (chunk % 32) u hu hr (by omega)
              · rw [← hSf]; exact hSf16
              · rw [← hp3f, ← hSf]; exact hcond.1
              · rw [← hxf, ← hp3f, ← hSf]; exact hcond.2
            | succ j =>
              have hdiv : chunk / 32 ^ (j + 1) = (chunk / 32) / 32 ^ j := by
                rw [Nat.pow_succ, Nat.mul_comm (32 ^ j) 32, ← Nat.div_div_eq_div_mul]
              rw [hdiv] at hki ⊢
              have hdr := ih_drop j (by omega) hki u hu
              have hreq : r + 2 + 2 * j = r + 2 * (j + 1) := by omega
              rw [hreq] at hdr
              exact hdr
        · simp [hcond] at h

def verifyW16List : Nat → List Nat → Nat → Option Nat
  | _, [], hits => some hits
  | r, w :: ws, hits =>
      match verifyW16Chunk 64 r w hits with
      | none => none
      | some hits' => verifyW16List (r + 128) ws hits'

private theorem verifyW16List_sound :
    ∀ (ws : List Nat) (r hits out : Nat),
      r % 2 = 1 →
      verifyW16List r ws hits = some out →
      out = hits + sumBelow (fun i => if 0 < (ws.getD (i / 64) 0 / 32 ^ (i % 64)) % 32 then 1 else 0) (64 * ws.length) ∧
      ∀ i, i < 64 * ws.length → 0 < (ws.getD (i / 64) 0 / 32 ^ (i % 64)) % 32 →
        ∀ u, 1 ≤ u →
          iterSyracuse ((ws.getD (i / 64) 0 / 32 ^ (i % 64)) % 32) (2 ^ 16 * u + (r + 2 * i)) <
            2 ^ 16 * u + (r + 2 * i)
  | [], r, hits, out, _hr, h => by
    simp only [verifyW16List, Option.some.injEq] at h
    subst h
    refine ⟨?_, ?_⟩
    · simp [sumBelow]
    · intro i hi; simp at hi
  | w :: ws, r, hits, out, hr, h => by
    unfold verifyW16List at h
    cases hc : verifyW16Chunk 64 r w hits with
    | none => simp [hc] at h
    | some hits' =>
      simp only [hc] at h
      have hhead := verifyW16Chunk_sound 64 r w hits hits' hr hc
      have hr' : (r + 128) % 2 = 1 := by omega
      have htail := verifyW16List_sound ws (r + 128) hits' out hr' h
      refine ⟨?_, ?_⟩
      · have hlen : 64 * (w :: ws).length = 64 + 64 * ws.length := by
          rw [List.length_cons, Nat.mul_add, Nat.add_comm]
        rw [hlen, sumBelow_add]
        have hhead_congr :
            sumBelow (fun i => if 0 < ((w :: ws).getD (i / 64) 0 / 32 ^ (i % 64)) % 32 then 1 else 0) 64 =
            sumBelow (fun i => if 0 < (w / 32 ^ i) % 32 then 1 else 0) 64 := by
          refine sumBelow_congr_63 64 fun i hi => ?_
          have hd : i / 64 = 0 := Nat.div_eq_of_lt hi
          have hm : i % 64 = i := Nat.mod_eq_of_lt hi
          simp [hd, hm, List.getD]
        have htail_congr :
            sumBelow (fun i => if 0 < ((w :: ws).getD ((64 + i) / 64) 0 / 32 ^ ((64 + i) % 64)) % 32 then 1 else 0) (64 * ws.length) =
            sumBelow (fun i => if 0 < (ws.getD (i / 64) 0 / 32 ^ (i % 64)) % 32 then 1 else 0) (64 * ws.length) := by
          refine sumBelow_congr_63 (64 * ws.length) fun i _ => ?_
          have hd : (64 + i) / 64 = i / 64 + 1 := by omega
          have hm : (64 + i) % 64 = i % 64 := by omega
          rw [hd, hm]; rfl
        rw [hhead_congr, htail_congr, htail.1, hhead.1]
        omega
      · intro i hi hki u hu
        rcases Nat.lt_or_ge i 64 with hi64 | hi64
        · have hd : i / 64 = 0 := Nat.div_eq_of_lt hi64
          have hm : i % 64 = i := Nat.mod_eq_of_lt hi64
          have hget : (w :: ws).getD (i / 64) 0 = w := by simp [hd, List.getD]
          rw [hget, hm] at hki ⊢
          exact hhead.2 i hi64 hki u hu
        · have hlen : i < 64 * (ws.length + 1) := by simpa [List.length_cons] using hi
          have hj : i - 64 < 64 * ws.length := by omega
          have hd : i / 64 = (i - 64) / 64 + 1 := by omega
          have hm : i % 64 = (i - 64) % 64 := by omega
          have hget : (w :: ws).getD (i / 64) 0 = ws.getD ((i - 64) / 64) 0 := by
            rw [hd]; rfl
          rw [hget, hm] at hki
          have hdr := htail.2 (i - 64) hj hki u hu
          have hreq : r + 128 + 2 * (i - 64) = r + 2 * i := by omega
          rw [hget, hm, ← hreq]
          exact hdr

{chunk_defs}

def w16ChunkVal : Nat → List Nat
{val_cases}
  | _ => []

def w16Witness (j : Nat) : Nat :=
  ((w16ChunkVal (j / 1024)).getD ((j % 1024) / 64) 0 / 32 ^ (j % 64)) % 32

{chunk_thms}

theorem window_shielded_sieve16_universal_sound (j : Nat) (hj : j < 32768)
    (hk : 0 < w16Witness j) (u : Nat) (hu : 1 ≤ u) :
    iterSyracuse (w16Witness j) (2 ^ 16 * u + (2 * j + 1)) < 2 ^ 16 * u + (2 * j + 1) := by
  have hmod : j % 1024 < 1024 := Nat.mod_lt j (by decide)
  have hcases : {chunk_disj} := by omega
  rcases hcases with {chunk_pats}
{sound_dispatch}

theorem window_shielded_sieve16_density :
    sumBelow (fun j => if 0 < w16Witness j then 1 else 0) 32768 = 29864 := by
{sum_chunks}
{block_thms}
  have hsum0 : sumBelow (fun j => if 0 < w16Witness j then 1 else 0) 0 = 0 := rfl
{fold_adds}
  omega

/-- Non-vacuity witness (`n = 134,217,729 = 2^16 * 2048 + 1 > 2^27`). -/
example : 134217728 < 2 ^ 16 * 2048 + 1 ∧
    iterSyracuse (w16Witness 0) (2 ^ 16 * 2048 + 1) < 2 ^ 16 * 2048 + 1 :=
  ⟨by decide, window_shielded_sieve16_universal_sound 0 (by decide) (by decide) 2048 (by decide)⟩

/-- Four-foil boundary: `syracuseStep 5 = 1 < 5`, whereas `(3n-1)/2` maps `5 ↦ 7 > 5` and `(5n+1)/2` maps `13 ↦ 33 > 13`. -/
example : syracuseStep 5 = 1 ∧ 1 < 5 ∧ oddPart (3 * 5 - 1) = 7 ∧ oddPart (5 * 13 + 1) = 33 := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · unfold syracuseStep
    rw [show 3 * 5 + 1 = 2 ^ 4 * 1 by decide, oddPart_two_pow_mul_odd_62 4 1 (by decide)]
  · rw [show 3 * 5 - 1 = 2 ^ 1 * 7 by decide, oddPart_two_pow_mul_odd_62 1 7 (by decide)]
  · rw [show 5 * 13 + 1 = 2 ^ 1 * 33 by decide, oddPart_two_pow_mul_odd_62 1 33 (by decide)]

end CollatzLean
"""
    pathlib.Path(out_path).write_text(content, encoding="utf-8")


def emit_pop11_shards(out_dir):
    out_root = pathlib.Path(out_dir)

    def max_leaf_rec_depth(c0, rest, step, rem, gloss):
        if not rest:
            if rem >= 1:
                return 1
            if c0 % 2 == 0:
                return 1 + max_leaf_rec_depth(c0 // 2, (), step, 0, gloss)
            clast = c0
            lhs = 16 * bit_len(c0) + 768 - tropical_v3_bonus(popcount(c0), adj101(c0), adj11(c0), adj1001(c0))
            if step >= 1 and lhs < 632 + 16 * gloss:
                return 1
            return 1 + max_leaf_rec_depth(3 * c0 + 1, (), step + 1, 0, gloss)
        gmin1, c1 = rest[0]
        rs = rest[1:]
        if c0 % 2 == 0:
            if gmin1 >= 2:
                return 1 + max_leaf_rec_depth(c0 // 2, ((gmin1 - 1, c1),) + rs, step, max(0, rem - 1), gloss + 1)
            return 1 + max(
                max_leaf_rec_depth(c0 // 2 + c1, rs, step, max(0, rem - 1), gloss + 1),
                max_leaf_rec_depth(c0 // 2, ((1, c1),) + rs, step, max(0, rem - 1), gloss + 1),
            )
        clast = rest[-1][1]
        cs = (c0,) + tuple(map(lambda x: x[1], rest))
        lhs = 16 * bit_len(clast) + 768 - tropical_v3_bonus(
            sum(map(popcount, cs)),
            sum(map(adj101, cs)),
            sum(map(adj11, cs)),
            sum(map(adj1001, cs)),
        )
        if step >= 1 and lhs < 632 + 16 * gloss:
            return 1
        return 1 + max_leaf_rec_depth(
            3 * c0 + 1, tuple(map(lambda gc: (gc[0], 3 * gc[1]), rest)), step + 1, rem, gloss
        )

    def build_tree(tag, depth, rem, gloss, c0, rest):
        sp = split_overlap(c0, rest)
        if sp is None:
            l_depth = max_leaf_rec_depth(c0, rest, 0, rem, gloss)
            return (depth + l_depth, [("leaf", tag, depth, rem, gloss, c0, rest)], [], ("leaf", tag, depth, rem, gloss, c0, rest))
        (ca, rsa, da), (cb, rsb) = sp
        ma, la, na, ta = build_tree(tag + "A", depth + 1, max(0, rem - da), gloss + da, ca, rsa)
        mb, lb, nb, tb = build_tree(tag + "B", depth + 1, rem, gloss, cb, rsb)
        node_info = ("node", tag, depth, rem, gloss, c0, rest, da, ca, rsa, cb, rsb, ta[0], ta[1], tb[0], tb[1])
        return (max(ma, mb), la + lb, na + nb + [node_info], node_info)

    _, leaves, nodes, _ = build_tree("", 0, 27, 0, 1, ((1, 1),) * 10)
    root_fuel = 250
    assert len(leaves) == 1024, f"Expected 1024 leaves, got {len(leaves)}"
    _, dag_memo = build_cert9_dag()

    def fmt_rest(rest):
        return "[" + ", ".join(map(lambda gc: f"({gc[0]}, {gc[1]})", rest)) + "]"

    # 32 LPT load-balanced shards using exact DAG leaf work weights
    n_shards = 32
    weighted_leaves = sorted(
        leaves,
        key=lambda lf: -dag_memo[(lf[5], lf[6], 0, lf[3], lf[4])],
    )
    init_bins = (tuple(map(lambda _: 0, range(n_shards))), tuple(map(lambda _: (), range(n_shards))))

    def add_to_min_bin(acc, lf):
        loads, bins = acc
        w = dag_memo[(lf[5], lf[6], 0, lf[3], lf[4])]
        b_idx = min(range(n_shards), key=lambda idx: loads[idx])
        new_loads = loads[:b_idx] + (loads[b_idx] + w,) + loads[b_idx + 1 :]
        new_bins = bins[:b_idx] + (bins[b_idx] + (lf,),) + bins[b_idx + 1 :]
        return (new_loads, new_bins)

    _, balanced_bins = reduce(add_to_min_bin, weighted_leaves, init_bins)
    shard_specs = list(map(lambda s: (s + 1, balanced_bins[s]), range(n_shards)))

    def write_shard(sb):
        sid, chunk = sb
        body = "\n\n".join(
            map(
                lambda lf: (
                    f"set_option maxHeartbeats 4000000 in\n"
                    f"theorem v4_q11_{lf[1]}_leaf :\n"
                    f"    certifyV3Drop9 {root_fuel - lf[2]} 0 {lf[3]} {lf[4]} 632 {lf[5]} {fmt_rest(lf[6])} = true := by\n"
                    f"  decide"
                ),
                chunk,
            )
        )
        txt = (
            "import CollatzLean.TropicalV4Base\n\n"
            "namespace CollatzLean\n\n"
            f"{body}\n\n"
            "end CollatzLean\n"
        )
        (out_root / f"TropicalV4Cert11S{sid}.lean").write_text(txt, encoding="utf-8")

    list(map(write_shard, shard_specs))

    shard_imports = "\n".join(map(lambda s: f"import CollatzLean.TropicalV4Cert11S{s}", range(1, n_shards + 1)))

    def fmt_node(nd):
        _, tag, depth, rem, gloss, c0, rest, da, ca, rsa, cb, rsb, kA, tA, kB, tB = nd
        sufA = "leaf" if kA == "leaf" else "node"
        sufB = "leaf" if kB == "leaf" else "node"
        nm = "v4_q11_root_node" if tag == "" else f"v4_q11_{tag}_node"
        fuel = root_fuel - depth
        return (
            f"private theorem {nm} :\n"
            f"    certifyV3Drop9 {fuel} 0 {rem} {gloss} 632 {c0} {fmt_rest(rest)} = true := by\n"
            f"  rw [certifyV3Drop9_split_eq {fuel - 1} 0 {rem} {gloss} 632 {c0}\n"
            f"    {fmt_rest(rest)} {ca} {fmt_rest(rsa)} {da} {cb} {fmt_rest(rsb)} rfl]\n"
            f"  rw [v4_q11_{tA}_{sufA}, v4_q11_{tB}_{sufB}]\n"
            f"  rfl"
        )

    node_defs = "\n\n".join(map(fmt_node, nodes))
    cert11_txt = f"""{shard_imports}

namespace CollatzLean

/-!
# Phase 63 Milestone 1B: Complete Sharded `popcount = 11` Variable-Horizon Certificate

1024 maximal `splitOverlapStrict` leaves across `TropicalV4Cert11S1..S32` (zero `Lean.ofReduceBool`)
combining at `root_fuel = {root_fuel}` to certify variable-horizon `1 ≤ k ≤ 9` contraction
for every odd integer `n > 134,217,728` with `popcount n = 11`.
-/

{node_defs}

private theorem val2_step_even_63 (m : Nat) (_hm : 1 ≤ m) (hev : m % 2 = 0) :
    val2 m = val2 (m / 2) + 1 := by
  rw [val2]
  split
  · rfl
  · omega

private theorem val2_odd_63 (m : Nat) (hodd : m % 2 = 1) : val2 m = 0 := by
  rw [val2]
  split
  · omega
  · rfl

private theorem oddPart_step_even_63 (m : Nat) (hev : m % 2 = 0) :
    oddPart m = oddPart (m / 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | _hm
  · rfl
  · rw [oddPart]
    split
    · rfl
    · omega

private theorem oddPart_odd_63 (m : Nat) (hodd : m % 2 = 1) : oddPart m = m := by
  rw [oddPart]
  split
  · omega
  · rfl

private theorem val2_div_two_spec_63 (m : Nat) (hm : 1 ≤ m) :
    2 ^ val2 m * oddPart m = m ∧ (oddPart m) % 2 = 1 := by
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → 2 ^ val2 m * oddPart m = m ∧ (oddPart m) % 2 = 1) m
    (fun m ih hm => ?_) hm
  rcases Nat.mod_two_eq_zero_or_one m with hev | hodd
  · have hm2 : 1 ≤ m / 2 := by omega
    obtain ⟨ih_eq, ih_odd⟩ := ih (m / 2) (by omega) hm2
    rw [val2_step_even_63 m hm hev, oddPart_step_even_63 m hev, Nat.pow_succ,
      Nat.mul_right_comm, ih_eq]
    exact ⟨by omega, ih_odd⟩
  · rw [val2_odd_63 m hodd, oddPart_odd_63 m hodd, Nat.pow_zero, Nat.one_mul]
    exact ⟨rfl, hodd⟩

private theorem popcount_two_pow_mul_63 : ∀ (v q : Nat), popcount (2 ^ v * q) = popcount q
  | 0, q => by simp
  | v + 1, q => by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc, popcount_mul_two]
    exact popcount_two_pow_mul_63 v q

private theorem exists_unit_evalClusters_63 :
    ∀ (k n : Nat), n % 2 = 1 → popcount n = k + 1 →
      ∃ gs : List Nat, ValidGaps (List.replicate k (1, 1)) gs ∧
        evalClusters 1 (List.replicate k (1, 1)) gs = n := by
  intro k
  induction k with
  | zero =>
    intro n hn hpop
    have hn_eq : n = 1 := by
      rcases Nat.lt_or_ge n 2 with hlt | hge
      · omega
      · exfalso
        have hq : n / 2 ≥ 1 := by omega
        have hn2 : popcount n = popcount (2 * (n / 2) + 1) :=
          congrArg popcount (by omega : n = 2 * (n / 2) + 1)
        have hpop1 : popcount n = 1 + popcount (n / 2) := by
          rw [hn2, popcount_two_mul_add_one]
        rcases Nat.lt_or_ge (popcount (n / 2)) 1 with h0 | h1
        · have hz : popcount (n / 2) = 0 := by omega
          have := (popcount_eq_zero_iff (n / 2)).mp hz
          omega
        · omega
    subst hn_eq
    exact ⟨[], trivial, rfl⟩
  | succ k ih =>
    intro n hn hpop
    have hm_pos : 1 ≤ n / 2 := by
      rcases Nat.lt_or_ge (n / 2) 1 with hlt | hge
      · exfalso
        have hn1 : n = 1 := by omega
        subst hn1
        have hp1 : popcount 1 = 1 := by rw [← popFast64_eq_popcount]; decide
        omega
      · exact hge
    have hpop_m : popcount (n / 2) = k + 1 := by
      have : n = 2 * (n / 2) + 1 := by omega
      rw [this, popcount_two_mul_add_one] at hpop; omega
    obtain ⟨hm_eq, hq_odd⟩ := val2_div_two_spec_63 (n / 2) hm_pos
    have hq_eq : popcount (n / 2) = popcount (oddPart (n / 2)) := by
      calc popcount (n / 2)
          = popcount (2 ^ val2 (n / 2) * oddPart (n / 2)) := congrArg popcount hm_eq.symm
        _ = popcount (oddPart (n / 2)) := popcount_two_pow_mul_63 _ _
    have hq_pop : popcount (oddPart (n / 2)) = k + 1 := by omega
    obtain ⟨gs', hv', hev'⟩ := ih (oddPart (n / 2)) hq_odd hq_pop
    refine ⟨(val2 (n / 2) + 1) :: gs', ⟨by omega, by omega, hv'⟩, ?_⟩
    simp only [List.replicate, evalClusters]
    rw [hev', Nat.pow_succ, Nat.mul_comm (2 ^ val2 (n / 2)) 2, Nat.mul_assoc, hm_eq]
    omega

private theorem lastCluster_unit_63 : ∀ (k c : Nat),
    lastCluster c (List.replicate k (1, 1)) = 1 ∨
      k = 0 ∧ lastCluster c (List.replicate k (1, 1)) = c := by
  intro k
  induction k with
  | zero => intro c; right; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro c
    cases k with
    | zero => left; rfl
    | succ k' =>
      left
      simp only [List.replicate, lastCluster]
      rcases ih 1 with h | h
      · exact h
      · omega

/-- **Phase 63 Milestone 1B:** Every odd integer `n > 134,217,728` with `popcount n = 11`
    strictly drops in `tropicalV3Pot` within `1 ≤ k ≤ 9` Syracuse steps. -/
theorem odd_gt_134m_popcount_eq_eleven_tropicalV4_drop (n : Nat)
    (hn : 134217728 < n) (hodd : n % 2 = 1) (hpop : popcount n = 11) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ 9 ∧ tropicalV3Pot (iterSyracuse k n) < tropicalV3Pot n := by
  obtain ⟨gs, hv, hev⟩ := exists_unit_evalClusters_63 10 n hodd hpop
  have hunit := two_pow_sumGaps_le_evalUnit_61 10 gs hv
  rw [hev] at hunit
  have hbl := bitLen_of_unit_bracket_61 (sumGaps gs) n hunit.1 hunit.2.1
  have hbl_gt : 27 < bitLen n := by
    have hlt := lt_two_pow_bitLen n
    rcases Nat.lt_or_ge 27 (bitLen n) with hgt | hle
    · exact hgt
    · exfalso
      have hpow : 2 ^ bitLen n ≤ 2 ^ 27 := by
        have : 27 = bitLen n + (27 - bitLen n) := by omega
        rw [this, Nat.pow_add]
        exact Nat.le_mul_of_pos_right _ (one_le_pow_pos 2 _ (by decide))
      have h27 : 2 ^ 27 = 134217728 := rfl
      omega
  have hrem : 27 ≤ sumGaps gs := by omega
  have hlast : 1 ≤ lastCluster 1 (List.replicate 10 (1, 1)) := by
    rcases lastCluster_unit_63 10 1 with h | h
    · rw [h]; exact Nat.le_refl 1
    · omega
  have hoddPart : oddPart (evalClusters 1 (List.replicate 10 (1, 1)) gs) = iterSyracuse 0 n := by
    rw [hev]; simp [iterSyracuse, oddPart_odd_63 n hodd]
  have hbonus := tropicalV3Bonus_le_of_popcount (by omega : 1 ≤ n) hpop (by decide) (by decide)
  have hpot_lb : 16 * sumGaps gs + 632 ≤ tropicalV3Pot n := by
    unfold tropicalV3Pot
    rw [hbl]
    omega
  exact certifyV3Drop9_sound {root_fuel} 0 27 0 632 1 (List.replicate 10 (1, 1))
    gs (sumGaps gs) n v4_q11_root_node (by decide) hodd hv hrem (by omega) hlast hoddPart hpot_lb

/-- Non-vacuity witness at `n = 201,334,303 > 2^27` (`popcount = 11`, fails `k = 1..8`, drops at `k = 9`). -/
example : ∃ k : Nat, 1 ≤ k ∧ k ≤ 9 ∧ tropicalV3Pot (iterSyracuse k 201334303) < tropicalV3Pot 201334303 :=
  odd_gt_134m_popcount_eq_eleven_tropicalV4_drop 201334303 (by decide) (by decide)
    (by rw [← popFast64_eq_popcount]; decide)

end CollatzLean
"""
    (out_root / "TropicalV4Cert11.lean").write_text(cert11_txt, encoding="utf-8")


def verify_ast_clean(path_str):
    tree = ast.parse(pathlib.Path(path_str).read_text(encoding="utf-8"))
    banned = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    hits = list(filter(lambda node: isinstance(node, banned), ast.walk(tree)))
    assert not hits, f"AST loop/comprehension violation: {hits}"
    print("AST_CLEAN")


def main():
    ks = verify_engine1_w16_sieve()
    verify_engine1_pop11_and_hard_walls()
    verify_engine1_signed_stokes()
    verify_engine2_slack_free_and_moment()
    verify_engine3_perron_sandwich()
    verify_engine4_b28_farkas()
    verify_engine5_hierarchical_cascade()
    verify_engine6_step_exact()
    verify_ast_clean(__file__)
    if "--emit-lean" in sys.argv[1:]:
        emit_w16_sieve_lean(ks, "CollatzLean/WindowShieldedSieve16.lean")
        emit_pop11_shards("CollatzLean")
        print("EMIT_LEAN_DONE")
    print("SIX_OBJECTS_V5_LAB_ALL_PASSED")


if __name__ == "__main__":
    main()
