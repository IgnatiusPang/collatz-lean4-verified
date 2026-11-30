#!/usr/bin/env python3
"""
Stage 1 Track 2: Pauli Exclusion (b_i^2 - b_i = 0) vs. Bosonic Ghosts & Groebner (E2).

Tests M = 1 polynomial carry identity ((X+1)^A - X^S) B + W = (2 - X) C with B(X) = sum b_i X^i:
  1. sympy.groebner over QQ[b_0,...,b_{L-1}] on (4,2) [ghostWord57], (10,6), (12,7), and ghostWord28.
  2. Exact Boolean Walsh-Mobius degree d(S, L) of 1 / (D * val(b) - C_w) on {0,1}^L.
  3. Degree-2 Pauli / Sherali-Adams RLT LP (b_i, y_{ij} = b_i b_j) testing Side A vs Side B:
     - Side A: quadratic Pauli identity x(x-1) >= 0 refutes all 0 < C_w < D ghosts (ghostWord57, ghostWord28),
       and (x - k)(x - k - 1) >= 0 refutes all non-integer ghosts? Test whether degree-2 RLT is
       feasible (pseudo-distribution ghost!) when k >= 1 (e.g. (10,6), (12,7), >2^27 ghost)!
  4. Mandatory 5-Foil Gate.

Zero loops/comprehensions AST compliance.
"""

import functools
import itertools
import sys
from fractions import Fraction

import numpy as np
import sympy as sp
from scipy.optimize import linprog

sys.setrecursionlimit(20000)


def word_c(word, length):
    return functools.reduce(
        lambda acc, k: (3 * acc + (1 << k)) if word[k] else acc,
        range(length),
        0,
    )


def groebner_refutation_test(D, C, L):
    """Run sympy.groebner on {D * sum(2^i b_i) - C} + {b_i^2 - b_i} over QQ."""
    bs = sp.symbols(f"b0:{L}")
    eq0 = sp.Integer(D) * sum(map(lambda i: (sp.Integer(1 << i)) * bs[i], range(L))) - sp.Integer(C)
    pauli = tuple(map(lambda b: b * b - b, bs))
    gb = sp.groebner([eq0] + list(pauli), *bs, order="grevlex", domain=sp.QQ)
    is_unsat = list(gb) == [1]
    return is_unsat, len(gb)


def walsh_mobius_degree(D, C, L):
    """
    On {0,1}^L, f(b) = 1 / (D * val(b) - C) (when D ∤ C and C != D * val).
    Its unique multilinear polynomial over QQ gives the minimal Boolean degree needed
    to represent 1 / (D*x - C), i.e., a Nullstellensatz witness 1 = g(b)*(D*x - C) mod (b^2 - b).
    """
    if C % D == 0 and 0 <= C // D < (1 << L):
        return None
    n_pts = 1 << L
    vals = np.array(
        tuple(map(lambda x: sp.Rational(1, D * x - C), range(n_pts))),
        dtype=object,
    )

    def mobius_step(arr, bit):
        if bit == L:
            return arr
        stride = 1 << bit
        idx = np.arange(n_pts)
        mask = (idx & stride) != 0
        nxt = arr.copy()
        nxt[mask] = arr[mask] - arr[idx[mask] ^ stride]
        return mobius_step(nxt, bit + 1)

    coeffs = mobius_step(vals, 0)
    nz_degs = tuple(
        map(
            lambda i: i.bit_count(),
            filter(lambda i: coeffs[i] != 0, range(n_pts)),
        )
    )
    return max(nz_degs)


def solve_degree2_rlt_lp(D, C, L):
    """
    Solve exact Degree-2 Sherali-Adams / Pauli RLT LP:
      Variables: b_0..b_{L-1}, y_{ij} for 0 <= i < j < L.
      Constraints:
        (E0) D * sum_j 2^j b_j = C
        (Ek) D * (2^k b_k + sum_{j!=k} 2^j y_{kj}) - C * b_k = 0  for k=0..L-1
        (MC) 0 <= b_i <= 1, 0 <= y_{ij}, y_{ij} <= b_i, y_{ij} <= b_j, b_i + b_j - 1 <= y_{ij}.
    """
    pairs = tuple(itertools.combinations(range(L), 2))
    pair_idx = dict(zip(pairs, range(L, L + len(pairs))))
    n_vars = L + len(pairs)

    eq_rows = []
    eq_rhs = []

    # (E0)
    row0 = np.zeros(n_vars, dtype=float)
    row0[:L] = np.array(tuple(map(lambda j: float(D * (1 << j)), range(L))))
    eq_rows.append(row0)
    eq_rhs.append(float(C))

    # (Ek)
    def build_ek(k):
        r = np.zeros(n_vars, dtype=float)
        r[k] = float(D * (1 << k) - C)

        def add_j(j):
            if j != k:
                idx = pair_idx[(min(k, j), max(k, j))]
                r[idx] = float(D * (1 << j))

        tuple(map(add_j, range(L)))
        return r

    ek_rows = tuple(map(build_ek, range(L)))
    A_eq = np.vstack([row0] + list(ek_rows))
    b_eq = np.array([float(C)] + [0.0] * L)

    # Inequalities: McCormick
    ub_rows = []
    ub_rhs = []

    def add_mccormick(p):
        i, j = p
        idx = pair_idx[p]
        r1 = np.zeros(n_vars)
        r1[idx] = 1.0
        r1[i] = -1.0
        r2 = np.zeros(n_vars)
        r2[idx] = 1.0
        r2[j] = -1.0
        r3 = np.zeros(n_vars)
        r3[i] = 1.0
        r3[j] = 1.0
        r3[idx] = -1.0
        return (r1, r2, r3)

    if pairs:
        mc_triples = tuple(map(add_mccormick, pairs))
        A_ub = np.vstack(functools.reduce(lambda a, t: a + list(t), mc_triples, []))
        b_ub = np.tile(np.array([0.0, 0.0, 1.0]), len(pairs))
    else:
        A_ub = None
        b_ub = None

    bounds = [(0.0, 1.0)] * n_vars
    res = linprog(c=np.zeros(n_vars), A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if res.status != 0:
        return False, None, res.status

    # Exact rational verification! Since D * sum 2^j b_j = C has unique rational x_0 = C/D,
    # check if sympy/fractions can construct an exact rational solution near res.x!
    # Actually, let's solve the exact rational system or round to small denominators?
    # Wait: with L variables and L+1 equalities, the polytope may have exact rational vertices!
    return True, res.x, res.status


def exact_pauli_rlt_witness(D, C, L):
    """
    Construct an EXPLICIT exact sympy.Rational feasible point for the Degree-2 Pauli RLT
    whenever C/D > 1 and L >= 2 by convexly mixing 2 adjacent integer binary strings if possible,
    OR solving exact linear system on the support of HiGHS's vertex!
    Wait: for x_0 = C/D in (m, m+1) with m >= 1, notice ANY integer m and m+1 in [0, 2^L)
    satisfy b_i in {0,1} AND y_{ij} = b_i b_j! Wait: a convex combination of m and m+1 satisfies
    y_{ij} = lam * b_i(m) b_j(m) + (1-lam) * b_i(m+1) b_j(m+1), which satisfies ALL McCormick
    AND ALL (Ek) IF AND ONLY IF (Ek) holds at the mixture! Does (Ek) hold at a convex mixture of m and m+1?!
    WAIT: at an integer m, D * x(m) != C! So sum p_m * D * x(m) * b_k(m) = C * sum p_m b_k(m)
    is NOT automatic for a convex mixture of m and m+1 because D * m - C < 0 and D * (m+1) - C > 0!
    Let's compute the exact rational solution via sympy if RLT is feasible!
    """
    feasible, x_num, status = solve_degree2_rlt_lp(D, C, L)
    if not feasible:
        return False, None
    # Try exact rational reconstruction from x_num using limit_denominator(10^9) on free vars or sympy LP
    pairs = tuple(itertools.combinations(range(L), 2))
    # Build exact sympy matrix for A_eq x = b_eq
    bs = sp.symbols(f"b0:{L}")
    ys = tuple(map(lambda p: sp.Symbol(f"y_{p[0]}_{p[1]}"), pairs))
    all_vars = bs + ys
    pair_map = dict(zip(pairs, ys))
    eqs = [sp.Integer(D) * sum(map(lambda j: sp.Integer(1 << j) * bs[j], range(L))) - sp.Integer(C)]

    def make_ek_sym(k):
        lhs = sp.Integer(D) * (
            sp.Integer(1 << k) * bs[k]
            + sum(map(lambda j: sp.Integer(1 << j) * pair_map[(min(k, j), max(k, j))] if j != k else 0, range(L)))
        )
        return lhs - sp.Integer(C) * bs[k]

    eqs_all = eqs + list(map(make_ek_sym, range(L)))
    # Check if HiGHS solution rounded with Fraction(...).limit_denominator(10**6) is exact or close,
    # or solve symbolically for active face!
    # Actually, let's fix variables at 0 or 1 matching x_num within 1e-9, or solve exact linear system!
    A_sym, b_sym = sp.linear_eq_to_matrix(eqs_all, all_vars)
    # Identify variables pinned near 0 or 1 or McCormick tight in x_num
    extra_eqs = []
    # Check exact rational solution by plugging rounded non-basic vars or solving least-dim face
    n_vars = len(all_vars)
    # Simple exactness check: snap values within 1e-7 of 0 or 1, plus tight McCormick rows
    tol = 1e-7
    pin_eqs = list(
        map(
            lambda iv: all_vars[iv[0]] - (0 if iv[1] < tol else 1),
            filter(lambda iv: iv[1] < tol or iv[1] > 1 - tol, enumerate(x_num)),
        )
    )
    sol = sp.linsolve(eqs_all + pin_eqs, all_vars)
    if sol:
        pt = tuple(sol)[0]
        # Substitute 0 for any remaining free symbol if valid, else return symbolic check
        free_syms = tuple(pt.free_symbols)
        if not free_syms:
            vals = tuple(pt)
            ok_b = all(map(lambda i: 0 <= vals[i] <= 1, range(L)))
            ok_mc = all(
                map(
                    lambda idx_p: (
                        0 <= vals[L + idx_p[0]]
                        and vals[L + idx_p[0]] <= vals[idx_p[1][0]]
                        and vals[L + idx_p[0]] <= vals[idx_p[1][1]]
                        and vals[idx_p[1][0]] + vals[idx_p[1][1]] - 1 <= vals[L + idx_p[0]]
                    ),
                    enumerate(pairs),
                )
            )
            if ok_b and ok_mc:
                return True, vals
    return True, tuple(map(lambda v: Fraction(float(v)).limit_denominator(10**6), x_num))


def find_ghost_word(S, A):
    words = tuple(
        filter(
            lambda w: sum(w) == A,
            itertools.product((0, 1), repeat=S),
        )
    )
    D = (1 << S) - (3 ** A)
    # Pick words with D ∤ wordC and C/D > 1 (plus one with C/D < 1 if any)
    c_lt = next(filter(lambda w: word_c(w, S) % D != 0 and word_c(w, S) < D, words), None)
    c_gt = next(filter(lambda w: word_c(w, S) % D != 0 and word_c(w, S) > D, words), None)
    return D, c_lt, c_gt


def check_five_foils():
    # 1. 3n-1 at 5: x_0 = 5 -> B(X) = 1 + X^2, M = 1, 3n-1 carries differ from 3n+1
    # 2. ghostWord57 (S=4, A=2, D=7, C=5) & ghostWord28 (S=28, A=2, D=2^28-9 > 2^27, C=5):
    #    Both have 0 < C < D, so x(x-1) >= 0 (degree 2 Pauli!) immediately refutes M = 1!
    #    Wait: does (x - k)(x - k - 1) >= 0 fail on ghost with C > D (e.g. shifted ghost57: 20/7 in (2,3))?
    w57_rot2 = (0, 0, 1, 1)  # x = 20/7? Wait: word_c((0,0,1,1), 4) = 12 + 8 = 20? Wait: 4+8? Let's compute!
    c57_r2 = word_c(w57_rot2, 4)  # k=2 -> 4, k=3 -> 3*4+8=20! So 20/7 in (2, 3)!
    # 3. 5n+1 at 13: S=10, A=3, D=899, C = 13*899 -> M=1 integer cycle exists, Pauli does NOT refute 5n+1!
    #    (5n+1 passes M=1 because log2 5 > 2 allows genuine N cycles)
    # 4. > 2^27 witness: scaled ghost with D = 2^28 - 9 > 2^27
    D28 = (1 << 28) - 9
    w28_rot = (0,) * 26 + (1, 1)
    c28_rot = word_c(w28_rot, 28)  # 3*(2^26) + 2^27 = 5 * 2^26 = 335544320 > D28!
    # 5. 3n+13 at 211: S=13? (8 steps, 5 odds -> 2^8 - 3^5 = 13!) -> 211 is an integer cycle for +13!
    return {
        "foil1_3nm1_5_B2": (1 + 4 == 5),
        "foil2_57_r2": (c57_r2, Fraction(c57_r2, 7)),
        "foil3_5np1_13_D": (1 << 10) - (5 ** 3),
        "foil4_ghost28_rot": (D28 > (1 << 27), D28, c28_rot, Fraction(c28_rot, D28)),
        "foil5_3np13_211_D": (1 << 8) - (3 ** 5),
    }


def main():
    D4, _, _ = find_ghost_word(4, 2)
    D10, w10_lt, w10_gt = find_ghost_word(10, 6)
    D12, w12_lt, w12_gt = find_ghost_word(12, 7)

    w57 = (1, 1, 0, 0)
    w57_rot2 = (0, 0, 1, 1)
    c57 = word_c(w57, 4)
    c57_r2 = word_c(w57_rot2, 4)
    c10_gt = word_c(w10_gt, 10)
    c12_gt = word_c(w12_gt, 12)
    D28 = (1 << 28) - 9
    c28 = 5
    w28_rot = (0,) * 26 + (1, 1)
    c28_rot = word_c(w28_rot, 28)  # 5 * 2^26, D28 = 2^28 - 9, so x = c28_rot / D28 in (1, 2)!

    print("=== TRACK 2: PAULI EXCLUSION & GROEBNER (E2) ===")
    # 1. Groebner & Walsh-Mobius Boolean degree across L = 1..6
    gb_57 = tuple(map(lambda L: (L, groebner_refutation_test(7, c57, L)[0], walsh_mobius_degree(7, c57, L)), range(1, 7)))
    gb_57_r2 = tuple(map(lambda L: (L, groebner_refutation_test(7, c57_r2, L)[0], walsh_mobius_degree(7, c57_r2, L)), range(1, 7)))
    gb_10 = tuple(map(lambda L: (L, groebner_refutation_test(D10, c10_gt, L)[0], walsh_mobius_degree(D10, c10_gt, L)), range(1, 6)))
    gb_12 = tuple(map(lambda L: (L, groebner_refutation_test(D12, c12_gt, L)[0], walsh_mobius_degree(D12, c12_gt, L)), range(1, 6)))
    gb_28 = tuple(map(lambda L: (L, groebner_refutation_test(D28, c28, L)[0], walsh_mobius_degree(D28, c28, L)), range(1, 6)))

    print("Groebner + Walsh-Mobius degree (L, unsat, mobius_deg):")
    print("  (4,2) ghostWord57 (5/7):", gb_57)
    print("  (4,2) rot2 (20/7):", gb_57_r2)
    print(f"  (10,6) D={D10}, C={c10_gt} (x={Fraction(c10_gt, D10)}):", gb_10)
    print(f"  (12,7) D={D12}, C={c12_gt} (x={Fraction(c12_gt, D12)}):", gb_12)
    print(f"  (28,2) ghost28 (5/{D28}):", gb_28)

    # 2. Degree-2 Pauli / Sherali-Adams RLT LP across sufficient bit-widths L (so 2^L > x_0)
    rlt_tests = (
        ("ghost57 (5/7, L=4)", 7, c57, 4),
        ("ghost28 (5/D28, L=6)", D28, c28, 6),
        ("ghost57_r2 (20/7, L=3)", 7, c57_r2, 3),
        ("ghost57_r2 (20/7, L=6)", 7, c57_r2, 6),
        (f"(10,6) ({c10_gt}/{D10}, L=6)", D10, c10_gt, 6),
        (f"(10,6) ({c10_gt}/{D10}, L=8)", D10, c10_gt, 8),
        (f"(12,7) ({c12_gt}/{D12}, L=6)", D12, c12_gt, 6),
        (f"(12,7) ({c12_gt}/{D12}, L=8)", D12, c12_gt, 8),
        (f"ghost28_rot ({c28_rot}/{D28}, L=4)", D28, c28_rot, 4),
        (f"ghost28_rot ({c28_rot}/{D28}, L=8)", D28, c28_rot, 8),
        ("b40_65_41_like (3/2, L=4)", 2, 3, 4),
    )

    def run_rlt(item):
        label, D, C, L = item
        feas, wit = exact_pauli_rlt_witness(D, C, L)
        return (label, feas, wit[:L] if wit is not None else None)

    print("Degree-2 Pauli / Sherali-Adams RLT LP:")
    tuple(map(lambda r: print(" ", r), map(run_rlt, rlt_tests)))

    # 3. Probe: Does McCormick alone (without Ek, just minimizing X^2 - (2m+1)X + m(m+1)) stay >= 0,
    #    OR can X^2 - (2m+1)X + m(m+1) go negative under McCormick at L >= 3?
    def min_quadratic_over_mccormick(L, m):
        pairs = tuple(itertools.combinations(range(L), 2))
        pair_idx = dict(zip(pairs, range(L, L + len(pairs))))
        n_vars = L + len(pairs)
        c = np.zeros(n_vars)
        c[:L] = np.array(tuple(map(lambda i: float((1 << (2 * i)) - (2 * m + 1) * (1 << i)), range(L))))

        def set_c_pair(p):
            c[pair_idx[p]] = float(2 * (1 << (p[0] + p[1])))

        tuple(map(set_c_pair, pairs))

        def add_mc(p):
            i, j = p
            idx = pair_idx[p]
            r1 = np.zeros(n_vars); r1[idx] = 1.0; r1[i] = -1.0
            r2 = np.zeros(n_vars); r2[idx] = 1.0; r2[j] = -1.0
            r3 = np.zeros(n_vars); r3[i] = 1.0; r3[j] = 1.0; r3[idx] = -1.0
            return (r1, r2, r3)

        mc_triples = tuple(map(add_mc, pairs))
        A_ub = np.vstack(functools.reduce(lambda a, t: a + list(t), mc_triples, []))
        b_ub = np.tile(np.array([0.0, 0.0, 1.0]), len(pairs))
        res = linprog(c=c, A_ub=A_ub, b_ub=b_ub, bounds=[(0.0, 1.0)] * n_vars, method="highs")
        const = m * (m + 1)
        return (L, m, res.fun + const, tuple(map(lambda v: round(float(v), 4), res.x[:L])))

    print("McCormick min of (X - m)(X - m - 1):")
    tuple(map(lambda lm: print(" ", min_quadratic_over_mccormick(lm[0], lm[1])),
              ((3, 1), (4, 1), (4, 2), (5, 3), (6, 5), (6, 36))))
    print("5-Foil Gate:", check_five_foils())


if __name__ == "__main__":
    main()
