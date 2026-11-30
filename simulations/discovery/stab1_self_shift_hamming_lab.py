"""
Stab #1: Low Self-Shift Hamming Distance d_min(w) & B-47 Slip Family Exclusion Lab.

Tests whether words with small cyclic self-shift Hamming distance
d_min(w) = min_{1 <= r < S} d_H(w, shift_r w) satisfy D ∤ wordC(w),
and specifically tests whether B-47's narrow-spread wSlipFamily(K)
has a {2, 3}-smooth drift difference under 81-shift and zero integer
realizations for ALL K >= 0, plus mandatory 5-foil verification.
"""
from __future__ import annotations

import functools
import itertools
import math
import sys

sys.setrecursionlimit(20000)

C27 = (0, 1, 0, 1, 1, 0, 1, 1, 0,
       1, 0, 1, 1, 0, 1, 1, 0, 1,
       0, 1, 1, 0, 1, 1, 0, 1, 1)
C27_PRIME = (0, 1, 0, 1, 1, 0, 1, 1, 0,
             1, 0, 1, 1, 0, 1, 1, 0, 1,
             1, 0, 1, 0, 1, 1, 0, 1, 1)
BLOCK81_BASE = C27 + C27 + C27
BLOCK81_SLIP = C27 + C27_PRIME + C27


def shortcut_word_drift(w: tuple[int, ...]) -> int:
    def step(acc: tuple[int, int], b: int) -> tuple[int, int]:
        ones, drift = acc
        if b == 0:
            return ones, 2 * drift
        return ones + 1, 3 ** ones + 2 * drift

    return functools.reduce(step, reversed(w), (0, 0))[1]


def rotate_left(w: tuple[int, ...], r: int) -> tuple[int, ...]:
    s = len(w)
    k = r % s
    return w[k:] + w[:k]


def cyclic_hamming_dist(w: tuple[int, ...], r: int) -> int:
    rot = rotate_left(w, r)
    return sum(map(lambda p: 1 if p[0] != p[1] else 0, zip(w, rot)))


def d_min_and_shift(w: tuple[int, ...]) -> tuple[int, int]:
    s = len(w)
    return min(map(lambda r: (cyclic_hamming_dist(w, r), r), range(1, s)))


def factor_two_three(n: int) -> tuple[int, int, int]:
    def strip_p(val: int, p: int, count: int) -> tuple[int, int]:
        if val == 0 or val % p != 0:
            return val, count
        return strip_p(val // p, p, count + 1)

    v2, a = strip_p(abs(n), 2, 0)
    v3, b = strip_p(v2, 3, 0)
    return a, b, v3


def is_primitive(w: tuple[int, ...]) -> bool:
    s = len(w)
    return all(map(lambda r: rotate_left(w, r) != w, range(1, s)))


def verify_adjacent_swap_identity() -> bool:
    cases = (
        ((1, 0), (1, 1, 0)),
        ((0, 0, 1), (0, 1)),
        ((), (1, 0, 1, 1)),
    )

    def check_case(uv: tuple[tuple[int, ...], tuple[int, ...]]) -> bool:
        u, v = uv
        w_ft = u + (0, 1) + v
        w_tf = u + (1, 0) + v
        lhs = shortcut_word_drift(w_ft) - shortcut_word_drift(w_tf)
        rhs = (2 ** len(u)) * (3 ** sum(v))
        return lhs == rhs

    return all(map(check_case, cases))


def w_slip_family(k_rep: int) -> tuple[int, ...]:
    return (BLOCK81_SLIP * (k_rep + 1)) + BLOCK81_BASE


def geom_81_51(n: int) -> int:
    if n <= 0:
        return 0
    return (3 ** (51 * (n - 1))) + (2 ** 81) * geom_81_51(n - 1)


def check_b47_slip_family() -> dict[str, object]:
    d_base = shortcut_word_drift(BLOCK81_BASE)
    d_slip = shortcut_word_drift(BLOCK81_SLIP)
    diff = d_base - d_slip
    a_exp, b_exp, rem = factor_two_three(diff)

    def test_k(k_rep: int) -> tuple[int, int, int, bool, bool, bool]:
        w = w_slip_family(k_rep)
        s = len(w)
        a_tot = sum(w)
        den = (2 ** s) - (3 ** a_tot)
        drift = shortcut_word_drift(w)
        rot81 = rotate_left(w, 81)
        d_rot = shortcut_word_drift(rot81)
        dh81 = cyclic_hamming_dist(w, 81)
        diff_rot = abs(d_rot - drift)
        d81 = (2 ** 81) - (3 ** 51)
        g = geom_81_51(k_rep + 2)
        expected_rot_diff = (2 ** (81 * k_rep + a_exp)) * (3 ** b_exp) * d81
        divides = (drift % den == 0)
        return (
            k_rep,
            dh81,
            rem,
            den == d81 * g,
            diff_rot == expected_rot_diff,
            (not divides) and math.gcd(g, 6) == 1 and g > 1,
        )

    samples = tuple(map(test_k, range(0, 6)))
    return {
        "base_gt_slip": d_base > d_slip,
        "diff_a": a_exp,
        "diff_b": b_exp,
        "diff_odd_non3_cofactor": rem,
        "b47_samples": samples,
        "all_b47_killed": all(map(lambda row: row[1] == 4 and row[3] and row[4] and row[5], samples)),
    }


def scan_dmin_exhaustive(s_max: int) -> dict[str, object]:
    def scan_s(s: int) -> tuple[tuple[int, int, int, int, int, tuple[int, ...]], ...]:
        max_a = int(math.floor(s * math.log(2.0) / math.log(3.0)))
        a_vals = range(1, max_a + 1)

        def scan_a(a: int) -> tuple[tuple[int, int, int, int, int, tuple[int, ...]], ...]:
            den = (2 ** s) - (3 ** a)
            if den <= 0:
                return ()
            combos = itertools.combinations(range(s), a)

            def inspect(ones_pos: tuple[int, ...]) -> tuple[int, int, int, int, int, tuple[int, ...]] | None:
                ones_set = frozenset(ones_pos)
                w = tuple(map(lambda i: 1 if i in ones_set else 0, range(s)))
                if not is_primitive(w):
                    return None
                dm, r_best = d_min_and_shift(w)
                c_val = shortcut_word_drift(w)
                if c_val % den == 0:
                    return (s, a, dm, r_best, 1, w)
                if dm <= 4:
                    return (s, a, dm, r_best, 0, w)
                return None

            return tuple(filter(lambda x: x is not None, map(inspect, combos)))

        return tuple(itertools.chain.from_iterable(map(scan_a, a_vals)))

    all_rows = tuple(itertools.chain.from_iterable(map(scan_s, range(5, s_max + 1))))
    int_cycles = tuple(filter(lambda r: r[4] == 1, all_rows))
    dm2_rows = tuple(filter(lambda r: r[2] == 2, all_rows))
    dm4_rows = tuple(filter(lambda r: r[2] == 4, all_rows))
    return {
        "nontrivial_int_cycles_le_smax": int_cycles,
        "dm2_count": len(dm2_rows),
        "dm4_count": len(dm4_rows),
    }


def verify_five_foils() -> dict[str, bool]:
    w5 = (1, 1, 0)
    d5_minus = (2 ** 3) - (3 ** 2)
    f1_5 = ((3 * 5 - 1) // 2 == 7) and ((3 * 7 - 1) // 2 == 10) and (10 // 2 == 5)
    f1_17 = ((3 * 17 - 1) // 2 == 25) and (d_min_and_shift(w5)[0] == 2) and (d5_minus < 0)

    d57 = (2 ** 4) - (3 ** 2)
    c57 = shortcut_word_drift((1, 1, 0, 0))
    d28 = (2 ** 28) - (3 ** 2)
    c28 = shortcut_word_drift((1, 1) + (0,) * 26)
    f2_ghosts = (d57 == 7 and c57 == 5 and (c57 % d57 != 0)
                 and d28 > (2 ** 27) and c28 == 5 and (c28 % d28 != 0))

    d5n1 = (2 ** 7) - (5 ** 3)
    f3_5n1 = (d5n1 == 3) and ((5 * 13 + 1) // 2 == 33)
    f4_gt227 = ((2 ** 162) - (3 ** 102)) > (2 ** 27)
    f5_3n13 = ((2 ** 8) - (3 ** 5) == 13) and (((3 * 211 + 13) // 2) % 2 == 1)

    return {
        "foil1_3n_minus_1": f1_5 and f1_17,
        "foil2_z1_6_ghosts": f2_ghosts,
        "foil3_5n_plus_1": f3_5n1,
        "foil4_gt_2_27_witness": f4_gt227,
        "foil5_3n_plus_13": f5_3n13,
    }


def main() -> None:
    adj_ok = verify_adjacent_swap_identity()
    b47_res = check_b47_slip_family()
    scan_res = scan_dmin_exhaustive(12)
    foils = verify_five_foils()
    print("ADJACENT_SWAP_OK:", adj_ok)
    print("B47_SLIP_FAMILY:", b47_res)
    print("DMIN_SCAN_S<=12:", scan_res)
    print("FIVE_FOILS:", foils)
    assert adj_ok
    assert b47_res["all_b47_killed"]
    assert all(foils.values())


if __name__ == "__main__":
    main()
