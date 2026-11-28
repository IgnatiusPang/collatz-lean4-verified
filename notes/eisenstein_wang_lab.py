"""Phase 59 Eisenstein-Wang-Tropical Discovery, Fuzzer & Resultant Lab.

Strictly loop-free (`ast.For`, `ast.AsyncFor`, `ast.While`, and all comprehensions
are absent) and exact-integer/SymPy verified.
"""

from functools import reduce
from fractions import Fraction
import sys

import numpy as np
from scipy.optimize import linprog
import sympy as sp

sys.setrecursionlimit(200000)


def v2(n):
    return (n & -n).bit_length() - 1


def bit_len(n):
    return n.bit_length()


def popcount(n):
    return n.bit_count()


def adj101(n):
    if n < 5:
        return 0
    return (1 if (n & 7) == 5 else 0) + adj101(n >> 1)


def adj11(n):
    if n < 3:
        return 0
    return (1 if (n & 3) == 3 else 0) + adj11(n >> 1)


def syr_gen(n, a, b):
    y = a * n + b
    return y >> v2(y)


def iter_syr(k, n, a=3, b=1):
    if k == 0:
        return n
    return iter_syr(k - 1, syr_gen(n, a, b), a, b)


def syr_rat(q, a=3, b=1):
    num = a * q + b
    twos = v2(abs(num.numerator))
    return num / (1 << twos)


def two_body_pot(n):
    return 16 * bit_len(n) + 160 - 5 * min(popcount(n), 16) - 2 * min(adj101(n), 16)


def tropical_bonus(p, a101, a11):
    pc = min(p, 24)
    a1 = min(a101, 24)
    a2 = min(a11, 24)
    return max(7 * pc + 2 * a1 + 2 * a2, 6 * pc + 3 * a1 + 3 * a2)


def tropical_two_body_pot(n):
    return 16 * bit_len(n) + 512 - tropical_bonus(popcount(n), adj101(n), adj11(n))


def drops_within_k(pot_fn, n, k_max=8, k=1, cur=None):
    if k > k_max:
        return False
    nxt = syr_gen(n, 3, 1) if cur is None else syr_gen(cur, 3, 1)
    if pot_fn(nxt) < pot_fn(n):
        return True
    return drops_within_k(pot_fn, n, k_max, k + 1, nxt)


def verify_four_foils_and_killer_seeds():
    # Foil 1: 3n - 1 cycles at 5 (period 2) and 17 (period 7) -> potential cannot drop along cycle
    assert iter_syr(2, 5, 3, -1) == 5
    assert iter_syr(7, 17, 3, -1) == 17
    minus5_vals = (tropical_two_body_pot(5), tropical_two_body_pot(iter_syr(1, 5, 3, -1)))
    assert not (minus5_vals[1] < minus5_vals[0] and minus5_vals[0] < minus5_vals[1])

    # Foil 2: +-5/7 rational ghost cycles in Z[1/6] (+5/7 under 3x+1, -5/7 under 3x-1)
    g_plus = Fraction(5, 7)
    assert syr_rat(syr_rat(g_plus, 3, 1), 3, 1) == g_plus
    assert g_plus.denominator == 7
    g_minus = Fraction(-5, 7)
    assert syr_rat(syr_rat(g_minus, 3, -1), 3, -1) == g_minus
    assert ((1 << 4) - (3 ** 2)) * g_minus == -5

    # Foil 3: 5n + 1 cycles at 13 (period 3) and 17 (period 3)
    assert iter_syr(3, 13, 5, 1) == 13
    assert iter_syr(3, 17, 5, 1) == 17

    # Foil 4: Cumulative killer seeds from BARRIER_LEDGER.md
    killer_seeds = (134217739, 134217803, 134224735, 134238503, 805306399)
    assert all(map(lambda n: drops_within_k(tropical_two_body_pot, n, 8), killer_seeds))

    # Concrete popcount=7 Phase-55 wall: 805306399 defeats two_body_pot for all k=1..8,
    # whereas tropical_two_body_pot drops strictly at k=8 (933 -> 919).
    seed7 = 805306399
    assert seed7 == 3 * (1 << 28) + 31
    assert seed7 > 134217728 and popcount(seed7) == 7
    assert not drops_within_k(two_body_pot, seed7, 8)
    assert tropical_two_body_pot(seed7) == 933
    assert tropical_two_body_pot(iter_syr(8, seed7)) == 919


def lcg_step(state):
    return (6364136223846793005 * state + 1442695040888963407) & ((1 << 64) - 1)


def pick_distinct_bits(need, hi_exp, state, acc):
    if len(acc) == need:
        return acc, state
    nxt_state = lcg_step(state)
    bit = 1 + ((nxt_state >> 16) % (hi_exp - 1))
    if bit in acc:
        return pick_distinct_bits(need, hi_exp, nxt_state, acc)
    return pick_distinct_bits(need, hi_exp, nxt_state, acc + (bit,))


def fuzz_step(trial, total, state):
    if trial >= total:
        return True
    s1 = lcg_step(state)
    q = 2 + ((s1 >> 20) % 7)  # popcount in {2..8}
    s2 = lcg_step(s1)
    hi_exp = 30 + ((s2 >> 20) % 220)  # 30..249 bits (> 2^27)
    bits, s3 = pick_distinct_bits(q - 2, hi_exp - 1, s2, ())
    n = reduce(lambda a, b: a + (1 << b), bits, 1 + (1 << (hi_exp - 1)))
    assert n > 134217728 and n % 2 == 1 and popcount(n) == q
    assert adj101(n) + adj11(n) + 1 <= popcount(n)
    assert drops_within_k(tropical_two_body_pot, n, 8)
    return fuzz_step(trial + 1, total, s3)


def make_circ_row(sym, pat, D):
    m0 = 3 if pat[0] == "1" else 1
    b0 = 1 if pat[0] == "1" else 0
    m1 = 3 if pat[1] == "1" else 1
    b1 = 1 if pat[1] == "1" else 0
    return [sym, (m0 * sym + b0 * D) / sp.Integer(2), (m0 * m1 * sym + (m1 * b0 + 2 * b1) * D) / sp.Integer(4)]


def word_c_rotate(S, w_tuple, r):
    def term(k):
        bit = w_tuple[(k + r) % S]
        if bit == 0:
            return 0
        ones_after = sum(map(lambda j: w_tuple[(j + r) % S], range(k + 1, S)))
        return (3 ** ones_after) * (1 << k)
    return sum(map(term, range(S)))


def circ_shift3_det(S, w_tuple, a, b, c):
    def row(i):
        return [
            word_c_rotate(S, w_tuple, i),
            word_c_rotate(S, w_tuple, i + 1),
            word_c_rotate(S, w_tuple, i + 2),
        ]
    return int(sp.Matrix([row(a), row(b), row(c)]).det())


def verify_cubic_shift_resultants():
    Ca, Cb, Cc, D = sp.symbols("Ca Cb Cc D")
    M_00_10_01 = sp.Matrix([
        make_circ_row(Ca, "00", D),
        make_circ_row(Cb, "10", D),
        make_circ_row(Cc, "01", D),
    ])
    det_00 = sp.simplify(4 * M_00_10_01.det() - Ca * (2 * Cb + D) * (Cc + D))
    assert det_00 == 0

    M_01_10_11 = sp.Matrix([
        make_circ_row(Ca, "01", D),
        make_circ_row(Cb, "10", D),
        make_circ_row(Cc, "11", D),
    ])
    expected_01 = (
        6 * Ca * Cb * Cc
        + 5 * Ca * Cb * D
        + 2 * Ca * Cc * D
        + 2 * Ca * D ** 2
        + Cb * D ** 2
        - Cc * D ** 2
    )
    assert sp.simplify(4 * M_01_10_11.det() - expected_01) == 0

    # Non-vacuity witness on -17 cycle (S = 11, A = 7, D = -139)
    minus17_w = (1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0)
    d17 = (1 << 11) - (3 ** sum(minus17_w))
    assert d17 == -139
    det17 = circ_shift3_det(11, minus17_w, 8, 3, 4)
    assert det17 != 0 and det17 % (d17 ** 3) == 0

    # 4-foil breaks: ghostWord57 (D = 7) and minusCycle5Word (D = 5)
    ghost57 = (1, 1, 0, 0)
    det_ghost = circ_shift3_det(4, ghost57, 2, 1, 0)
    assert det_ghost % (7 ** 3) != 0

    minus5 = (1, 0, 1, 1, 0)
    det_m5 = circ_shift3_det(5, minus5, 4, 1, 0)
    assert det_m5 % (5 ** 3) != 0


def tile(r, d):
    return (3 * r + d) // 2, (3 * r + d) % 2


def row_pass_trace(r, ds):
    if not ds:
        return (), r, ()
    q, rp = tile(r, ds[0])
    tail_qs, tail_e, tail_ts = row_pass_trace(rp, ds[1:])
    return (q,) + tail_qs, tail_e, ((r, ds[0]),) + tail_ts


def grid_rows_trace(left, top):
    if not left:
        return top, (), ()
    bot1, e1, ts1 = row_pass_trace(left[0], top)
    bot_f, es, ts_rest = grid_rows_trace(left[1:], bot1)
    return bot_f, (e1,) + es, ts1 + ts_rest


def col_pass_trace(d, rs):
    if not rs:
        return (), d, ()
    q, rp = tile(rs[0], d)
    tail_bs, tail_s, tail_ts = col_pass_trace(q, rs[1:])
    return (rp,) + tail_bs, tail_s, ((rs[0], d),) + tail_ts


def verify_wang_torus_and_lp():
    tiles = ((0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2))
    flow_rows = tuple(
        map(
            lambda rd: (
                (1 if tile(rd[0], rd[1])[1] == 1 else 0) - (1 if rd[0] == 1 else 0),
                (1 if tile(rd[0], rd[1])[0] == 1 else 0) - (1 if rd[1] == 1 else 0),
                (1 if tile(rd[0], rd[1])[0] == 2 else 0) - (1 if rd[1] == 2 else 0),
            ),
            tiles,
        )
    )
    M_flow = sp.Matrix(flow_rows).T
    assert M_flow.rank() == 3
    assert len(M_flow.nullspace()) == 3

    # Exact 4x4 doubly-periodic active torus (zero (0,0) and (1,2) tiles)
    torus_top = (0, 1, 2, 1)
    torus_left = (1, 1, 0, 0)
    bot, east, trace = grid_rows_trace(torus_left, torus_top)
    assert bot == torus_top and east == torus_left
    assert len(trace) == 16
    assert tuple(map(lambda rd: trace.count(rd), tiles)) == (0, 4, 4, 4, 4, 0)

    # HiGHS LP check: can edge potentials (phiH(0), phiH(1), phiV(0), phiV(1), phiV(2))
    # assign strictly negative edge-coboundary deltas to all 4 active interior tiles?
    active = ((0, 1), (0, 2), (1, 0), (1, 1))
    def cobound_row(rd):
        r, d = rd
        q, rp = tile(r, d)
        row = [0.0, 0.0, 0.0, 0.0, 0.0]
        row[rp] += 1.0
        row[r] -= 1.0
        row[2 + q] += 1.0
        row[2 + d] -= 1.0
        return row

    A_ub = np.array(list(map(cobound_row, active)), dtype=float)
    b_ub = np.array([-1.0, -1.0, -1.0, -1.0], dtype=float)
    res = linprog(np.zeros(5), A_ub=A_ub, b_ub=b_ub, bounds=(None, None), method="highs")
    assert res.status == 2  # Primal infeasible, Farkas ray [1, 1, 1, 1]

    # Exact 6-tile column popcount/carry balance check on rs = (1, 0, 1) -> n = 11 -> 17
    rs = (1, 0, 1)
    bs, s_out, cts = col_pass_trace(2, rs)
    lhs = sum(bs) + 2 * s_out + cts.count((0, 1)) + 2 * cts.count((0, 2))
    rhs = sum(rs) + 2 * 2 + 2 * cts.count((1, 0)) + cts.count((1, 1))
    assert lhs == rhs


def main():
    verify_four_foils_and_killer_seeds()
    assert fuzz_step(0, 1500, 20261128)
    verify_cubic_shift_resultants()
    verify_wang_torus_and_lp()
    print("EISENSTEIN_WANG_LAB_ALL_PASSED")


if __name__ == "__main__":
    main()
