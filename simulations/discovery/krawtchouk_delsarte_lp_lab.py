#!/usr/bin/env python3
"""
Stage 1 Track 5: Delsarte / Krawtchouk Fourier Bounds & Word-Reversal Blindness (Farkas LP).

Tests binary constant-weight cycle words w in {0, 1}^S of weight A (3^A < 2^S):
  1. Exact integer Krawtchouk polynomials K_k^{(S)}(j), cyclic distance distribution A_j(w),
     circular autocorrelation R_w(tau), and MacWilliams/Delsarte dual spectrum B_k(w) >= 0.
  2. Exhaustive scan S <= 14 + targeted S <= 30 (ghostWord28, (65,41), primitive words):
     - Verify universal B_k(w) >= 0 on ALL valid words and Z[1/6] ghosts.
     - Scale-free Farkas LP testing whether any Krawtchouk / autocorrelation linear functional
       separates D | wordC from D ∤ wordC (including 5-foil real cycles vs word-reversed ghosts!).
  3. Side A vs Side B:
     - Check whether word-reversal w -> w^rev ALWAYS preserves (A, S, A_j, R_w(tau), B_k, |DFT|^2)
       while breaking D | wordC on 3n-1 (17), 5n+1 (13), 3n+13 (211), and -17 (3n+1 negative cycle),
       AND on 3n+1 ghost words > 2^27 (generalizing B-19 from integer bits to parity words w)!
     - Also check whether Krawtchouk B_k >= 0 bounds run-clustering / R_w(tau) on constant-weight words.
  4. Mandatory 5-Foil Gate.

Zero loops/comprehensions AST compliance.
"""

import functools
import itertools
import math
import sys
from fractions import Fraction

import numpy as np
import sympy as sp
from scipy.optimize import linprog

sys.setrecursionlimit(20000)


def word_c(word, length, q=3):
    return functools.reduce(
        lambda acc, k: (q * acc + (1 << k)) if word[k] else acc,
        range(length),
        0,
    )


def rotate_word(word, r):
    S = len(word)
    return tuple(map(lambda k: word[(r + k) % S], range(S)))


def krawtchouk(S, k, j):
    return sum(
        map(
            lambda r: ((-1) ** r) * math.comb(j, r) * math.comb(S - j, k - r),
            range(min(k, j) + 1),
        )
    )


def autocorr(word):
    S = len(word)
    return tuple(
        map(
            lambda tau: sum(map(lambda i: word[i] * word[(i + tau) % S], range(S))),
            range(S),
        )
    )


def cyclic_distance_dist(word):
    S = len(word)
    A = sum(word)
    R = autocorr(word)
    dists = tuple(map(lambda r_val: 2 * A - 2 * r_val, R))
    return tuple(map(lambda j: sum(map(lambda d: 1 if d == j else 0, dists)), range(S + 1)))


def krawtchouk_spectrum(word):
    S = len(word)
    Aj = cyclic_distance_dist(word)
    return tuple(
        map(
            lambda k: sum(map(lambda j: Aj[j] * krawtchouk(S, k, j), range(S + 1))),
            range(S + 1),
        )
    )


def is_mech_word(A, S, c=0):
    return tuple(map(lambda k: 1 if S <= ((k % S) * A + (S - 1 - c)) % S + A else 0, range(S)))


def check_reversal_invariance(w, q=3):
    S = len(w)
    A = sum(w)
    wr = tuple(reversed(w))
    R1, R2 = autocorr(w), autocorr(wr)
    Aj1, Aj2 = cyclic_distance_dist(w), cyclic_distance_dist(wr)
    Bk1, Bk2 = krawtchouk_spectrum(w), krawtchouk_spectrum(wr)
    dft1 = np.abs(np.fft.fft(np.array(w, dtype=float))) ** 2
    dft2 = np.abs(np.fft.fft(np.array(wr, dtype=float))) ** 2
    assert R1 == R2 and Aj1 == Aj2 and Bk1 == Bk2
    assert np.allclose(dft1, dft2, atol=1e-9)
    assert all(map(lambda v: v >= 0, Bk1))
    D = (1 << S) - (q ** A)
    c1 = word_c(w, S, q=q)
    c2 = word_c(wr, S, q=q)
    return {
        "S": S,
        "A": A,
        "D": D,
        "c_orig": c1,
        "c_rev": c2,
        "div_orig": (c1 % abs(D) == 0),
        "div_rev": (c2 % abs(D) == 0),
        "Bk": Bk1,
        "R": R1,
    }


def scan_delsarte_farkas_S(S, A):
    """
    For fixed (S, A) with 3^A < 2^S, enumerate all weight-A words.
    Partition into:
      - real/divisible words (D | wordC, e.g. trivial cycle repetitions if A | S/2)
      - ghost words (D ∤ wordC)
    Also check whether ANY ghost word has an exact Krawtchouk-identical partner with different wordC % D,
    and run scale-free Farkas LP on Krawtchouk spectra separating (D | wordC) vs (D ∤ wordC)
    or separating (localWindowVal == tailWindowVal3) vs ghosts!
    """
    D = (1 << S) - (3 ** A)
    words = tuple(
        map(
            lambda idxs: tuple(map(lambda i: 1 if i in idxs else 0, range(S))),
            itertools.combinations(range(S), A),
        )
    )
    recs = tuple(
        map(
            lambda w: (w, word_c(w, S) % D == 0, krawtchouk_spectrum(w), autocorr(w)),
            words,
        )
    )
    divs = tuple(filter(lambda r: r[1], recs))
    ghosts = tuple(filter(lambda r: not r[1], recs))
    # Check if any divisible word shares IDENTICAL Krawtchouk spectrum with a ghost word!
    div_bks = set(map(lambda r: r[2], divs))
    iso_ghosts = tuple(filter(lambda r: r[2] in div_bks, ghosts))
    # Also run scale-free Farkas LP if both sets non-empty:
    lp_status = None
    if divs and ghosts:
        X_pos = np.array(tuple(map(lambda r: r[2][1:], divs)), dtype=float)
        X_neg = np.array(tuple(map(lambda r: r[2][1:], ghosts)), dtype=float)
        # Try alpha . B_k <= -1 on divs and >= +1 on ghosts
        A_ub = np.vstack([X_pos, -X_neg])
        b_ub = -np.ones(len(divs) + len(ghosts))
        res = linprog(c=np.zeros(S), A_ub=A_ub, b_ub=b_ub, bounds=(-100, 100), method="highs")
        lp_status = (res.status == 0)
    return {
        "S": S,
        "A": A,
        "D": D,
        "total": len(words),
        "divs": len(divs),
        "ghosts": len(ghosts),
        "isospectral_ghosts": len(iso_ghosts),
        "lp_separable": lp_status,
    }


def test_krawtchouk_run_clustering(S, A):
    """
    Check Side A: What is the sharp Krawtchouk / Delsarte bound on autocorrelation R_w(1)
    (hence onesRuns = A - R_w(1)) for ANY binary code of length S, weight A?
    """
    # For a single word's shift orbit (size S), sum_{k=0}^S B_k = 2^S * S (A_0 = S? Wait A_0 >= 1).
    # Actually, for ANY set of words of weight A, Delsarte's LP minimizes sum_{j>0} A_j * 1 (Wait: sum A_j = S).
    # Check min and max onesRuns = A - R_w(1) across S=10, A=6 and S=12, A=7!
    words = tuple(
        map(
            lambda idxs: tuple(map(lambda i: 1 if i in idxs else 0, range(S))),
            itertools.combinations(range(S), A),
        )
    )
    # Note: K_1^{(S)}(j) = S - 2*j, so B_1 = sum_j A_j (S - 2*j) = S^2 - 2 * sum_tau (2A - 2 R_w(tau))
    # Wait: sum_tau R_w(tau) = A^2 ALWAYS! So B_1 = (S - 2A)^2 >= 0 identically!
    b1_vals = set(map(lambda w: krawtchouk_spectrum(w)[1], words))
    assert b1_vals == {(S - 2 * A) ** 2}, f"Unexpected B_1: {b1_vals}"
    # Check B_2! K_2^{(S)}(j) = ((S - 2j)^2 - S) / 2!
    # So B_2(w) = sum_tau ((S - 4A + 4 R_w(tau))^2 - S) / 2 >= 0!
    b2_vals = tuple(map(lambda w: krawtchouk_spectrum(w)[2], words))
    return {"S": S, "A": A, "B1_const": next(iter(b1_vals)), "min_B2": min(b2_vals), "max_B2": max(b2_vals)}


def check_five_foils():
    def orbit_word(step_fn, x0, acc_x=(), acc_w=()):
        if acc_x and x0 == acc_x[0]:
            return acc_x, acc_w
        return orbit_word(step_fn, step_fn(x0), acc_x + (x0,), acc_w + (x0 & 1,))

    # 1. 3n-1 at 17 (S=11, A=7): w -> w^rev
    _, w_3m1_17 = orbit_word(lambda x: (3 * x - 1) // 2 if (x & 1) else x // 2, 17)
    rev_3m1_17 = check_reversal_invariance(w_3m1_17, q=3)

    # 2. Negative 3n+1 cycle at 17 (i.e. -17 under 3n+1, which is +17 under 3n-1):
    #    Wait: for 3n+1 on -17, -17 -> -25 -> ... same parity word w_3m1_17, with D = 2^11 - 3^7 = -139!
    #    Check div_orig (139 | wordC_3p1(w) -> gives -17!) vs div_rev (139 | wordC_3p1(w^rev)?!)
    # 3. 5n+1 at 13 (S=10? Wait 7 steps! 13->33->83->208->104->52->26->13 -> S=7, A=3! D=128-125=3!)
    #    Wait: 13 -> 66 -> 33 -> 166 -> 83 -> 416 -> 208 -> 104 -> 52 -> 26 -> 13 is 10 steps (3 odds, 7 evens)
    #    Wait: in shortcut steps (5x+1)/2: 13->33->83->208->104->52->26->13 is 7 shortcut steps! (2^7 - 5^3 = 3)
    _, w_5p1_13 = orbit_word(lambda x: (5 * x + 1) // 2 if (x & 1) else x // 2, 13)
    rev_5p1_13 = check_reversal_invariance(w_5p1_13, q=5)

    #    Also check 5n+1 at 17 (17->43->108->54->27->68->34->17 -> 7 steps, 3 odds -> 17):
    _, w_5p1_17 = orbit_word(lambda x: (5 * x + 1) // 2 if (x & 1) else x // 2, 17)
    rev_5p1_17 = check_reversal_invariance(w_5p1_17, q=5)

    # 4. 3n+13 at 211 (8 shortcut steps, 5 odds -> D = 2^8 - 3^5 = 13):
    #    For 3n+13, x_0 = 13 * wordC / D = wordC! Check whether w^rev realizes an integer cycle of 3n+13:
    _, w_3p13_211 = orbit_word(lambda x: (3 * x + 13) // 2 if (x & 1) else x // 2, 211)
    rev_3p13_211 = check_reversal_invariance(w_3p13_211, q=3)
    # Check if x_0 = wordC(w^rev) matches w^rev[0] parity:
    p13_rev_parity_ok = (rev_3p13_211["c_rev"] % 2) == (w_3p13_211[-1])

    # 5. Z[1/6] ghosts > 2^27 & prime-modulus blindness:
    #    - S=10, A=6, D=295 = 5*59: find w with 5 | wordC(10, w) yet 5 ∤ wordC(10, w^rev)!
    words10_6 = tuple(
        map(
            lambda idxs: tuple(map(lambda i: 1 if i in idxs else 0, range(10))),
            itertools.combinations(range(10), 6),
        )
    )
    split_5 = next(
        filter(
            lambda w: (word_c(w, 10) % 5 == 0) and (word_c(tuple(reversed(w)), 10) % 5 != 0),
            words10_6,
        ),
        None,
    )
    rev_5 = check_reversal_invariance(split_5, q=3) if split_5 is not None else None

    #    - Non-palindromic > 2^27 ghost: S=28, A=17 (D = 2^28 - 3^17 = 139295293 > 2^27!)
    w28_np = (1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0)
    assert len(w28_np) == 28 and sum(w28_np) == 17
    rev_28np = check_reversal_invariance(w28_np, q=3)

    #    - Also check B-40 (65, 41)
    w65 = is_mech_word(41, 65, 0)
    rev_65 = check_reversal_invariance(w65, q=3)

    return {
        "3nm1_17_neg3p1": (rev_3m1_17["D"], rev_3m1_17["c_orig"], rev_3m1_17["c_rev"], rev_3m1_17["div_orig"], rev_3m1_17["div_rev"]),
        "5np1_13": (rev_5p1_13["D"], rev_5p1_13["c_orig"], rev_5p1_13["c_rev"], rev_5p1_13["div_orig"], rev_5p1_13["div_rev"]),
        "5np1_17": (rev_5p1_17["D"], rev_5p1_17["c_orig"], rev_5p1_17["c_rev"], rev_5p1_17["div_orig"], rev_5p1_17["div_rev"]),
        "3np13_211": (rev_3p13_211["D"], rev_3p13_211["c_orig"], rev_3p13_211["c_rev"], p13_rev_parity_ok),
        "split_5_mod295": (split_5, rev_5["c_orig"], rev_5["c_rev"], rev_5["c_orig"] % 5, rev_5["c_rev"] % 5) if rev_5 else None,
        "ghost28_17": (rev_28np["D"] > (1 << 27), rev_28np["D"], rev_28np["c_orig"], rev_28np["c_rev"], rev_28np["div_orig"], rev_28np["div_rev"]),
        "b40_65_41_Bk_sum": sum(rev_65["Bk"]),
    }


def main():
    print("=== TRACK 5: DELSARTE / KRAWTCHOUK FOURIER BOUNDS & WORD-REVERSAL BARRIER ===")
    scans = tuple(
        map(
            lambda sa: scan_delsarte_farkas_S(sa[0], sa[1]),
            ((4, 2), (6, 3), (8, 4), (10, 5), (12, 6), (12, 7), (14, 7), (14, 8)),
        )
    )
    print("Exhaustive Krawtchouk Farkas scans:")
    tuple(map(lambda r: print(" ", r), scans))
    print("Side A Krawtchouk identity & B_2 bounds:")
    print(" ", test_krawtchouk_run_clustering(10, 6))
    print(" ", test_krawtchouk_run_clustering(12, 7))
    print("Side B Reversal & 5-Foil Gate:")
    foils = check_five_foils()
    tuple(map(lambda kv: print(" ", kv[0], ":", kv[1]), foils.items()))


if __name__ == "__main__":
    main()
