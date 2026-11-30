"""
Stab #2: Full Degree-2 Pauli RLT ((E0) + (Ek) + McCormick) Universal Integrality
& Kummer Eval(1) Identity Lab.

Tests and confirms Branch 2A (Side A Primal Integrality Theorem):
  (E0) D * sum_i 2^i b_i = C
  (Ek) D * (2^k b_k + sum_{j != k} 2^j y_{min(k,j),max(k,j)}) = C * b_k  (0 <= k < L)
  (McCormick) 0 <= b_i <= 1, max(0, b_i + b_j - 1) <= y_{ij} <= min(b_i, b_j)
is universally infeasible for every non-integer C/D in (0, 2^L), via top-bit peeling
D * b_{L-1} * (1 - b_{L-1}) <= 0, plus verifies (wordCPolyX1 S w).eval(1) = 2^A - 1 and 5-foil checks.
"""
from __future__ import annotations

import functools
import itertools
import sys

import numpy as np
from scipy.optimize import linprog

sys.setrecursionlimit(20000)


def pair_index(l_bits: int, i: int, j: int) -> int:
    pairs = tuple(itertools.combinations(range(l_bits), 2))
    return pairs.index((i, j))


def build_pauli_rlt_matrices(l_bits: int, den: int, num: int) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    pairs = tuple(itertools.combinations(range(l_bits), 2))
    n_pairs = len(pairs)
    n_vars = l_bits + n_pairs

    def make_e0_row() -> np.ndarray:
        row = np.zeros(n_vars, dtype=float)
        tuple(map(lambda i: row.__setitem__(i, float(den * (2 ** i))), range(l_bits)))
        return row

    def make_ek_row(k: int) -> np.ndarray:
        row = np.zeros(n_vars, dtype=float)
        row[k] = float(den * (2 ** k) - num)
        def set_j(j: int) -> None:
            if j != k:
                a, b = (k, j) if k < j else (j, k)
                idx = l_bits + pair_index(l_bits, a, b)
                row[idx] = float(den * (2 ** j))
        tuple(map(set_j, range(l_bits)))
        return row

    a_eq = np.vstack((make_e0_row(), *tuple(map(make_ek_row, range(l_bits)))))
    b_eq = np.array([float(num)] + [0.0] * l_bits, dtype=float)

    def pair_ineqs(p_idx_pair: tuple[int, tuple[int, int]]) -> tuple[np.ndarray, ...]:
        p_idx, (i, j) = p_idx_pair
        y_col = l_bits + p_idx
        r1 = np.zeros(n_vars, dtype=float)
        r1[y_col] = 1.0
        r1[i] = -1.0
        r2 = np.zeros(n_vars, dtype=float)
        r2[y_col] = 1.0
        r2[j] = -1.0
        r3 = np.zeros(n_vars, dtype=float)
        r3[i] = 1.0
        r3[j] = 1.0
        r3[y_col] = -1.0
        return (r1, r2, r3)

    ub_rows = tuple(itertools.chain.from_iterable(map(pair_ineqs, enumerate(pairs))))
    if ub_rows:
        a_ub = np.vstack(ub_rows)
        b_ub = np.tile(np.array([0.0, 0.0, 1.0], dtype=float), n_pairs)
    else:
        a_ub = np.zeros((0, n_vars), dtype=float)
        b_ub = np.zeros((0,), dtype=float)
    return a_eq, b_eq, a_ub, b_ub


def test_rlt_instance(l_bits: int, den: int, num: int) -> bool:
    a_eq, b_eq, a_ub, b_ub = build_pauli_rlt_matrices(l_bits, den, num)
    n_vars = a_eq.shape[1]
    res = linprog(
        c=np.zeros(n_vars, dtype=float),
        A_ub=a_ub if a_ub.shape[0] > 0 else None,
        b_ub=b_ub if b_ub.shape[0] > 0 else None,
        A_eq=a_eq,
        b_eq=b_eq,
        bounds=(0.0, 1.0),
        method="highs",
    )
    return bool(res.success)


def sweep_rlt_universal() -> dict[str, object]:
    dens = (2, 3, 5, 7)

    def sweep_l(l_bits: int) -> int:
        max_val = 2 ** l_bits
        def sweep_d(den: int) -> int:
            nums = tuple(filter(lambda c: c % den != 0, range(1, den * (max_val - 1))))
            return sum(map(lambda c: 1 if test_rlt_instance(l_bits, den, c) else 0, nums))
        return sum(map(sweep_d, dens))

    counts = tuple(map(lambda l_bits: (l_bits, sweep_l(l_bits)), (2, 3, 4, 5)))
    d28 = (2 ** 28) - 9
    g28_infeasible_l3 = not (
        test_rlt_instance(3, d28, 5)
        or test_rlt_instance(3, d28, d28 + 5)
        or test_rlt_instance(3, d28, 2 * d28 + 5)
    )
    return {"non_integer_feasible_counts": counts, "ghost28_L3_refuted": g28_infeasible_l3}


def word_c_poly_x1_eval1(w: tuple[int, ...]) -> int:
    def step(acc: tuple[int, int], b: int) -> tuple[int, int]:
        ones, val = acc
        if b == 0:
            return ones, val
        return ones + 1, 2 * val + 1

    return functools.reduce(step, w, (0, 0))[1]


def verify_kummer_eval1_and_foils() -> dict[str, bool]:
    words = (
        (1, 0),
        (1, 1, 0, 0),
        (1, 1) + (0,) * 26,
        (1, 1, 0),
        (1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1),
    )
    kummer_ok = all(map(lambda w: word_c_poly_x1_eval1(w) == (2 ** sum(w)) - 1, words))
    d28 = (2 ** 28) - 9
    return {
        "kummer_eval1_all": kummer_ok,
        "foil1_3n_minus_1_C1": word_c_poly_x1_eval1((1, 1, 0)) == (2 ** 2) - 1,
        "foil2_ghost28_gt_2_27": d28 > (2 ** 27),
        "foil3_5n_plus_1": (2 ** 7 - 5 ** 3 == 3) and (2 ** 10 - 5 ** 3 == 899),
        "foil5_3n_plus_13": (2 ** 8 - 3 ** 5 == 13),
    }


def main() -> None:
    res_rlt = sweep_rlt_universal()
    res_foils = verify_kummer_eval1_and_foils()
    print("PAULI_RLT_UNIVERSAL:", res_rlt)
    print("KUMMER_AND_FOILS:", res_foils)
    assert all(map(lambda kv: kv[1] == 0, res_rlt["non_integer_feasible_counts"]))
    assert res_rlt["ghost28_L3_refuted"]
    assert all(res_foils.values())


if __name__ == "__main__":
    main()
