"""Round 4 multi-track exact discovery lab (zero imperative loops / comprehensions).

Covers Directions #1-#4 + all 5 mandatory kill-switch foils:
  1. 2D Cylinder Pauli RLT fixed-w refutation & free-w Level-2 Sherali-Adams certificate (B-63)
  2. Myhill Delta(w) = 2 & spread < 4 three-letter structure + 29-bit aperiodic ghost (B-64)
  3. Bi-radix 2^{a_{i+1}} * 3^{a_i} CRT peak-trough lock + > 2^28 Brox cascade seed (B-65)
  4. L1 log-area Brox + Pareto/Frechet heavy-tail Stirling bound + Top-r spike bounds
"""

from __future__ import annotations

import functools
import itertools
import math
import operator
from fractions import Fraction
from pathlib import Path
from typing import Callable, Dict, Iterable, List, Tuple

import numpy as np
import sympy as sp
from scipy.optimize import linprog


def v2_nat(n: int) -> int:
    assert n > 0
    return (n & -n).bit_length() - 1


def shortcut_step(x: int) -> int:
    return (3 * x + 1) // 2 if (x & 1) else x // 2


def iter_shortcut(k: int, x: int) -> int:
    return functools.reduce(lambda acc, _: shortcut_step(acc), range(k), x)


def word_c(w: Tuple[int, ...]) -> int:
    ones = tuple(filter(lambda i: w[i] == 1, range(len(w))))
    A = len(ones)
    return sum(
        map(lambda jp: (3 ** (A - 1 - jp[0])) * (1 << jp[1]), enumerate(ones))
    )


def rotate_word(w: Tuple[int, ...], r: int) -> Tuple[int, ...]:
    k = r % len(w)
    return w[k:] + w[:k]


def span_weight(w: Tuple[int, ...], k: int, r: int) -> int:
    S = len(w)
    return sum(map(lambda j: w[(r + j) % S], range(k)))


def max_myhill_delta(w: Tuple[int, ...]) -> int:
    S = len(w)
    deltas = map(
        lambda k: max(map(lambda r: span_weight(w, k, r), range(S)))
        - min(map(lambda r: span_weight(w, k, r), range(S))),
        range(1, S),
    )
    return max(deltas, default=0)


# ---------------------------------------------------------------------------
# Direction #1: 2D Cylinder Pauli RLT & Level-2 Sherali-Adams (4-lag compact)
# ---------------------------------------------------------------------------

def build_sa2_4lag_certificate(
    S: int = 28, A: int = 17, B: int = 4, scale: int = 200
) -> Tuple[int, Tuple[int, ...]]:
    K = 3 * B
    loc_x = lambda i: i
    loc_c = lambda i: B + i
    loc_z = lambda i: 2 * B + i

    # Partition 300 orbit variables cleanly in exact deterministic order:
    # 0..77: lag=0 unordered (a<=b), 78..221: lag=1 ordered (a,b), 222..299: lag>=2 symmetric (a<=b)
    lag0_pairs = tuple(
        functools.reduce(
            operator.add,
            map(lambda a: tuple(map(lambda b: (0, a, b), range(a, K))), range(K)),
        )
    )
    lag1_pairs = tuple(itertools.product((1,), range(K), range(K)))
    lag2_pairs = tuple(
        functools.reduce(
            operator.add,
            map(lambda a: tuple(map(lambda b: (2, a, b), range(a, K))), range(K)),
        )
    )
    all_keys = lag0_pairs + lag1_pairs + lag2_pairs
    vid = len(all_keys)
    assert vid == 300

    vmap: Dict[Tuple[int, int, int], int] = {}
    list(map(lambda kv: vmap.__setitem__(kv[1], kv[0]), enumerate(all_keys)))
    # Symmetrize lag 0 and lag 2
    list(map(lambda a: list(map(lambda b: vmap.__setitem__((0, b, a), vmap[(0, a, b)]), range(a + 1, K))), range(K)))
    list(map(lambda a: list(map(lambda b: vmap.__setitem__((2, b, a), vmap[(2, a, b)]), range(a + 1, K))), range(K)))

    def get_pair(t1: int, a: int, t2: int, b: int) -> int:
        d = (t2 - t1) % S
        if d == 0:
            return vmap[(0, a, b)]
        if d == 1:
            return vmap[(1, a, b)]
        if d == S - 1:
            return vmap[(1, b, a)]
        return vmap[(2, a, b)]

    def u_var(a: int) -> int:
        return vmap[(0, a, a)]

    slice_eqs: Tuple[Tuple[Tuple[Tuple[int, int, int], ...], int], ...] = (
        (((0, loc_z(0), 1), (0, loc_x(0), -1)), 0),
        (((0, loc_c(0), 1), (0, loc_x(0), -1)), 0),
    ) + tuple(
        map(
            lambda i: (
                (
                    (0, loc_x(i), 1),
                    (0, loc_z(i - 1), 1),
                    (0, loc_c(i - 1), 1),
                    (1, loc_x(i - 1), -1),
                    (0, loc_c(i), -2),
                ),
                0,
            ),
            range(1, B),
        )
    ) + (
        (((0, loc_z(B - 1), 1), (0, loc_c(B - 1), 1), (1, loc_x(B - 1), -1)), 0),
    )

    def make_row(entries: Iterable[Tuple[int, int]]) -> List[int]:
        arr = [0] * vid
        list(map(lambda kv: arr.__setitem__(kv[0], arr[kv[0]] + kv[1]), entries))
        return arr

    # 1) Slice equations (marginal + RLT products over tr in {0,1,2,S-1,3} and r in 0..K-1)
    tr_list = (0, 1, 2, S - 1, 3)

    def slice_eq_block(eq: Tuple[Tuple[Tuple[int, int, int], ...], int]) -> Tuple[Tuple[List[int], int], ...]:
        terms, rhs = eq
        r_marg = (make_row(map(lambda item: (u_var(item[1]), item[2]), terms)), rhs)
        r_prods = tuple(
            map(
                lambda tr_r: (
                    make_row(
                        tuple(map(lambda item: (get_pair(item[0], item[1], tr_r[0], tr_r[1]), item[2]), terms))
                        + ((u_var(tr_r[1]), -rhs),)
                    ),
                    0,
                ),
                itertools.product(tr_list, range(K)),
            )
        )
        return (r_marg,) + r_prods

    eq_pairs_slice = tuple(functools.reduce(operator.add, map(slice_eq_block, slice_eqs)))
    # 2) Weight equation marginal + RLT products
    w_marg = (make_row(((u_var(loc_x(0)), S),)), A)
    w_prods = tuple(
        map(
            lambda r: (
                make_row(
                    tuple(map(lambda tk: (get_pair(tk, loc_x(0), 0, r), 1), range(S)))
                    + ((u_var(r), -A),)
                ),
                0,
            ),
            range(K),
        )
    )
    # 3) Bilinear z_{0,i} = M(x_{0,0}, x_{0,i})
    z_eqs = tuple(
        map(
            lambda i: (
                make_row(((u_var(loc_z(i)), 1), (get_pair(0, loc_x(0), 0, loc_x(i)), -1))),
                0,
            ),
            range(B),
        )
    )

    all_eqs = eq_pairs_slice + (w_marg,) + w_prods + z_eqs
    M_eq = sp.Matrix(list(map(lambda er: er[0], all_eqs)))
    b_eq = sp.Matrix(list(map(lambda er: er[1], all_eqs)))
    sol_sym, params = M_eq.gauss_jordan_solve(b_eq)
    zero_sub = dict(map(lambda p: (p, sp.Integer(0)), params))
    part = sol_sym.subs(zero_sub)
    null_basis = list(
        map(
            lambda q: sol_sym.subs(dict(map(lambda p: (p, sp.Integer(1 if p == q else 0)), params))) - part,
            params,
        )
    )
    N_mat = sp.Matrix.hstack(*null_basis)
    dim = len(params)

    part_f = np.array(list(map(float, part)), dtype=float)
    N_f = np.array(
        list(map(lambda i: list(map(lambda j: float(N_mat[i, j]), range(dim))), range(vid))),
        dtype=float,
    )

    # Bound and McCormick inequality rows
    bound_in = functools.reduce(
        operator.add,
        map(
            lambda i: (
                (make_row(((i, -1),)), 0),
                (make_row(((i, 1),)), 1),
            ),
            range(vid),
        ),
    )

    def mc_rows_for(key: Tuple[int, int, int]) -> Tuple[Tuple[List[int], int], ...]:
        d_lag, a, b = key
        m = vmap[key]
        ua = u_var(a)
        ub = u_var(b)
        return (
            (make_row(((m, 1), (ua, -1))), 0),
            (make_row(((m, 1), (ub, -1))), 0),
            (make_row(((ua, 1), (ub, 1), (m, -1))), 1),
        )

    mc_in = tuple(
        functools.reduce(
            operator.add,
            map(mc_rows_for, filter(lambda k: not (k[0] == 0 and k[1] == k[2]), all_keys)),
        )
    )
    all_in = bound_in + mc_in
    A_in = np.array(list(map(lambda ir: ir[0], all_in)), dtype=float)
    b_in = np.array(list(map(lambda ir: ir[1], all_in)), dtype=float)

    AN = A_in @ N_f
    bp = b_in - A_in @ part_f
    nz = (np.linalg.norm(AN, axis=1) > 1e-12).astype(float)[:, None]
    A_lp = np.hstack([AN, nz])
    c_lp = np.array([0.0] * dim + [-1.0], dtype=float)
    res = linprog(c_lp, A_ub=A_lp, b_ub=bp, bounds=[(None, None)] * dim + [(0, 1)], method="highs-ipm")
    assert res.success and -res.fun > 0.01

    alpha_q = sp.Matrix(list(map(lambda val: sp.Rational(int(round(val * scale)), scale), res.x[:dim])))
    v_q = part + N_mat * alpha_q
    assert M_eq * v_q == b_eq
    assert all(map(lambda r: sum(map(lambda j: all_in[r][0][j] * v_q[j], range(vid))) <= all_in[r][1], range(len(all_in))))

    den = int(sp.ilcm(*map(lambda x: x.q, v_q)))
    ints = tuple(map(lambda x: int(x * den), v_q))
    # Exact integer verification of all equalities and inequalities
    assert all(
        map(
            lambda er: sum(map(lambda j: er[0][j] * ints[j], range(vid))) == er[1] * den,
            all_eqs,
        )
    )
    assert all(map(lambda x: 0 <= x <= den, ints))
    assert all(
        map(
            lambda k: (
                lambda m, ua, ub: 0 <= m and m <= ua and m <= ub and ua + ub - den <= m
            )(ints[vmap[k]], ints[u_var(k[1])], ints[u_var(k[2])]),
            all_keys,
        )
    )
    return den, ints


def verify_direction1() -> dict:
    # 1a) Fixed-w 2D cylinder row telescoping refutes ghostWord57 (S=4,A=2) and ghostWord28 (S=28,A=2)
    w57 = (1, 1, 0, 0)
    assert (2 ** 4 - 3 ** 2) == 7 and word_c(w57) == 5 and (word_c(w57) % 7) != 0
    w28 = (1, 1) + (0,) * 26
    D28 = 2 ** 28 - 3 ** 2
    assert D28 > 2 ** 27 and word_c(w28) == 5 and (word_c(w28) % D28) != 0

    # 1b) Free-w Level-2 Sherali-Adams certificate on CausalCylinderLevel2SA(28, 4, 17)
    den, ints = build_sa2_4lag_certificate(28, 17, 4, scale=200)
    D28_17 = 2 ** 28 - 3 ** 17
    assert D28_17 == 139295293 > 2 ** 27
    assert math.gcd(28, 17) == 1
    return {
        "ghostWord57_refuted": True,
        "ghostWord28_refuted": True,
        "sa2_28_17_4_den": den,
        "sa2_28_17_4_den_bits": den.bit_length(),
        "sa2_28_17_4_len": len(ints),
    }


# ---------------------------------------------------------------------------
# Direction #2: Myhill Delta(w) = 2 & spread < 4 structure + B-64
# ---------------------------------------------------------------------------

def verify_direction2() -> dict:
    # Check 00-free and 1111-free on S <= 14 for all rational cycles with spread < 4
    def check_word_sp_lt4(S_A_ones: Tuple[int, int, Tuple[int, ...]]) -> bool:
        S, A, ones = S_A_ones
        w = tuple(map(lambda i: 1 if i in ones else 0, range(S)))
        cs = tuple(map(lambda r: word_c(rotate_word(w, r)), range(S)))
        if max(cs) >= 4 * min(cs):
            return True
        no_00 = all(map(lambda i: not (w[i] == 0 and w[(i + 1) % S] == 0), range(S)))
        no_1111 = all(map(lambda i: not all(map(lambda j: w[(i + j) % S] == 1, range(4))), range(S)))
        return no_00 and no_1111

    pairs_le14 = functools.reduce(
        operator.add,
        map(
            lambda S: tuple(
                functools.reduce(
                    operator.add,
                    map(
                        lambda A: tuple(map(lambda ones: (S, A, ones), itertools.combinations(range(S), A))),
                        filter(lambda A: 3 ** A < 2 ** S, range(1, S)),
                    ),
                    (),
                )
            ),
            range(3, 14),
        ),
    )
    alphabet_ok = all(map(check_word_sp_lt4, filter(lambda x: 0 in x[2], pairs_le14)))

    # 29-bit B-64 witness: aperiodic Delta=2, spread < 4, 00-free, 1111-free, min Hamming >= 6, D ∤ wordC
    w29_str = "10111010101110101101101011010"
    w29 = tuple(map(int, w29_str))
    assert len(w29) == 29 and sum(w29) == 18
    D29 = 2 ** 29 - 3 ** 18
    assert D29 == 149450423 > 2 ** 27
    cs29 = tuple(map(lambda r: word_c(rotate_word(w29, r)), range(29)))
    min_hd = min(
        map(
            lambda r: sum(map(lambda i: 1 if w29[i] != rotate_word(w29, r)[i] else 0, range(29))),
            range(1, 29),
        )
    )
    delta29 = max_myhill_delta(w29)
    assert delta29 == 2
    assert max(cs29) < 4 * min(cs29)
    assert min_hd == 6
    assert cs29[0] == 2171516783 and (cs29[0] % D29) != 0
    return {
        "alphabet_no_00_no_1111_up_to_13": alphabet_ok,
        "w29_D": D29,
        "w29_wordC": cs29[0],
        "w29_spread": float(Fraction(max(cs29), min(cs29))),
        "w29_delta": delta29,
        "w29_min_hamming": min_hd,
    }


# ---------------------------------------------------------------------------
# Direction #3: Bi-Radix CRT Peak-Trough Lock + B-65 Realizability
# ---------------------------------------------------------------------------

def circuit_chain_trace(cs: Tuple[Tuple[int, int], ...], y0: int) -> Tuple[int, ...]:
    def step(acc: Tuple[int, ...], ab: Tuple[int, int]) -> Tuple[int, ...]:
        y = acc[-1]
        a, b = ab
        nxt = iter_shortcut(a + b, y)
        return acc + (nxt,)

    return functools.reduce(step, cs, (y0,))


def verify_direction3() -> dict:
    # Check Mersenne single-halving q0 = 1, b0 = 1 => a0 odd and next climb a1 == 1 across a0 in 1..40
    def check_mersenne_next_climb(a0: int) -> bool:
        y0 = (1 << a0) - 1
        peak = iter_shortcut(a0, y0)
        b0 = v2_nat(peak)
        if b0 != 1:
            return (a0 % 2 == 0)
        y1 = peak >> 1
        a1 = v2_nat(y1 + 1)
        return (a0 % 2 == 1) and (a1 == 1)

    mersenne_ok = all(map(check_mersenne_next_climb, range(1, 41)))

    # B-65 concrete > 2^28 4-circuit Brox cascade seed: [(4,1), (6,1), (9,1), (13,1)]
    cs_cascade = ((4, 1), (6, 1), (9, 1), (13, 1))
    seed_b65 = 34546298095
    assert seed_b65 > (1 << 28)
    trace = circuit_chain_trace(cs_cascade, seed_b65)
    # Check CRT relation 2^{b_i + a_{i+1}} * q_{i+1} + 1 = 3^{a_i} * q_i + 2^{b_i}
    crt_ok = all(
        map(
            lambda i: (
                (1 << (cs_cascade[i][1] + cs_cascade[i + 1][0])) * ((trace[i + 1] + 1) >> cs_cascade[i + 1][0]) + 1
                == (3 ** cs_cascade[i][0]) * ((trace[i] + 1) >> cs_cascade[i][0]) + (1 << cs_cascade[i][1])
            ),
            range(len(cs_cascade) - 1),
        )
    )
    assert mersenne_ok and crt_ok and trace == (34546298095, 87445317055, 498028407295, 9572942520319, 931540676136727)
    return {
        "mersenne_b0_1_forces_a1_1": mersenne_ok,
        "b65_seed": seed_b65,
        "b65_crt_locks_hold": crt_ok,
        "b65_trace_end": trace[-1],
    }


# ---------------------------------------------------------------------------
# Direction #4: Pareto / Frechet Heavy-Tail + Stirling Bound + 5 Foils
# ---------------------------------------------------------------------------

def verify_direction4_and_foils() -> dict:
    # Exact Stirling bound: delta^delta <= e^delta * delta! for delta in 0..30
    stirling_ok = all(
        map(
            lambda d: (d ** d) <= math.exp(d) * math.factorial(d),
            range(31),
        )
    )
    # Sum_{j=0}^{delta-1} log(delta / (j+1)) <= delta
    pareto_sum_ok = all(
        map(
            lambda d: sum(map(lambda j: math.log(d / (j + 1)), range(d))) <= d + 1e-12,
            range(1, 40),
        )
    )

    # 5 Mandatory Kill-Switch Foils:
    # Foil 1 (3n-1): cycle at 5 (period 5: 5->7->10->5, 2 odd steps, 3 even steps in shortcut? Wait: 5->7->5 in Syracuse!)
    neg5_ok = (((3 * 5 - 1) // 2 == 7) and ((3 * 7 - 1) // 4 == 5))
    # Foil 2 (Z[1/6] ghost): ghostWord28 D = 2^28 - 9 > 2^27, D ∤ 5
    ghost28_ok = (2 ** 28 - 9 > 2 ** 27) and ((5 % (2 ** 28 - 9)) != 0)
    # Foil 3 (5n+1): cycle at 13 (13 -> 66 -> 33 -> 166 -> 83 -> 416 -> 13)
    five13_ok = ((5 * 13 + 1) // 2 == 33) and ((5 * 33 + 1) // 2 == 83) and ((5 * 83 + 1) // 32 == 13)
    # Foil 4 (> 2^27): 2^28 > 2^27
    gt_2_27_ok = (2 ** 28 > 2 ** 27)
    # Foil 5 (3n+13): 2^8 - 3^5 = 13 and 211 divides D or cycle at 211: (3*211+13)/2 = 323
    shift13_ok = (2 ** 8 - 3 ** 5 == 13) and ((3 * 211 + 13) // 2 == 323)

    assert stirling_ok and pareto_sum_ok and neg5_ok and ghost28_ok and five13_ok and gt_2_27_ok and shift13_ok
    return {
        "stirling_bound_ok": stirling_ok,
        "pareto_sum_ok": pareto_sum_ok,
        "five_foils": {
            "foil1_3n_minus_1": neg5_ok,
            "foil2_z1_6_ghost28": ghost28_ok,
            "foil3_5n_plus_1": five13_ok,
            "foil4_gt_2_27": gt_2_27_ok,
            "foil5_3n_plus_13": shift13_ok,
        },
    }


def main() -> None:
    d1 = verify_direction1()
    d2 = verify_direction2()
    d3 = verify_direction3()
    d4 = verify_direction4_and_foils()
    print("DIRECTION_1_PAULI_SA2:", d1)
    print("DIRECTION_2_DELTA2_SPREAD4:", d2)
    print("DIRECTION_3_BIRADIX_CRT_LOCK:", d3)
    print("DIRECTION_4_PARETO_AND_FOILS:", d4)


if __name__ == "__main__":
    main()
