#!/usr/bin/env python3
"""
Stage 1 Track 1: Pythagorean Comma Pump, Myhill Interval Spectrum & CEGIS (E3).

Tests on exact rational/integer Collatz trajectories and (B+2)-windows:
  1. k-span weight spectrum W_k(r), Myhill width Delta_k(w), global dissonance Delta(w).
  2. Side A: Pythagorean comma spread pump (x_max / x_min)^2 >= 3^d * (1 + 1/(3*x_min))^(-W_k(r2)),
     plus whether Delta_k(w) >= 2 forces max_r localWindowVal(B+2, shift_r w) >= 2^(S-A).
  3. Side B: Whether bounded-window / partial-shift checks or Delta_k >= 2 alone admit
     Z[1/6] ghosts above 2^27, and whether Delta_k >= 2 fails to force localWindowVal >= 2^(S-A)
     when B >= S - A + 1 or even at B = S - A (via CEGIS word search).
  4. Mandatory 5-Foil Gate (3n-1, Z[1/6], 5n+1, density-1/>2^27, 3n+13).

Zero loops/comprehensions AST compliance.
"""

import functools
import itertools
import random
import sys
from fractions import Fraction

sys.setrecursionlimit(20000)


def word_c(word, length):
    return functools.reduce(
        lambda acc, k: (3 * acc + (1 << k)) if word[k] else acc,
        range(length),
        0,
    )


def rotate_word(word, r):
    S = len(word)
    return tuple(map(lambda k: word[(r + k) % S], range(S)))


def hensel_add_zero_two_pow(K, m, c):
    if K == 0:
        return 0
    u = hensel_add_zero_two_pow(K - 1, m, c)
    return u if (m * u + c) % (1 << K) == 0 else u + (1 << (K - 1))


def local_window_val(word, K):
    S = len(word)
    prefix = tuple(map(lambda k: word[k % S], range(K)))
    return hensel_add_zero_two_pow(K, 3 ** sum(prefix), word_c(prefix, K))


def k_span_weights(word, k):
    S = len(word)
    dbl = word + word
    pref = tuple(itertools.accumulate((0,) + dbl))
    return tuple(map(lambda r: pref[r + k] - pref[r], range(S)))


def myhill_width(word, k):
    ws = k_span_weights(word, k)
    return max(ws) - min(ws), ws


def max_myhill_dissonance(word):
    S = len(word)
    widths = tuple(map(lambda k: (k,) + myhill_width(word, k), range(1, S)))
    best = max(widths, key=lambda item: (item[1], -item[0]))
    return best[1], best[0], best[2]


def is_mech_word(A, S, c=0):
    return tuple(map(lambda k: 1 if S <= ((k % S) * A + (S - 1 - c)) % S + A else 0, range(S)))


def rational_orbit_spread(word):
    S = len(word)
    A = sum(word)
    D = (1 << S) - (3 ** A)
    if D <= 0:
        return None
    xs = tuple(map(lambda r: Fraction(word_c(rotate_word(word, r), S), D), range(S)))
    xmin = min(xs)
    xmax = max(xs)
    return xmax / xmin, xmin, xmax, D


def check_pythagorean_spread_bound(word):
    S = len(word)
    A = sum(word)
    if A == 0 or (3 ** A) >= (1 << S):
        return True
    spread, xmin, xmax, D = rational_orbit_spread(word)
    d, k, ws = max_myhill_dissonance(word)
    w_min = min(ws)
    corr = Fraction(3 * xmin + 1, 3 * xmin) ** w_min
    rhs = Fraction(3 ** d) / corr
    lhs = spread * spread
    assert lhs >= rhs, f"Spread inequality failed on S={S}, w={word}: {lhs} < {rhs}"
    return True


def check_window_exceeds_budget(word, B):
    S = len(word)
    vals = tuple(map(lambda r: local_window_val(rotate_word(word, r), B + 2), range(S)))
    return max(vals) >= (1 << B), max(vals), vals


def scan_small_periods():
    def scan_S(S):
        words = tuple(
            filter(
                lambda w: 1 <= sum(w) and (3 ** sum(w)) < (1 << S),
                itertools.product((0, 1), repeat=S),
            )
        )
        # Check exact Pythagorean spread bound on every word
        spread_ok = all(map(check_pythagorean_spread_bound, words))
        assert spread_ok

        def eval_word(w):
            A = sum(w)
            B = S - A
            d, k_star, _ = max_myhill_dissonance(w)
            D = (1 << S) - (3 ** A)
            c0 = word_c(w, S)
            is_int = (c0 % D == 0)
            exceeds, vmax, _ = check_window_exceeds_budget(w, B)
            return (w, A, d, k_star, is_int, exceeds, vmax)

        evals = tuple(map(eval_word, words))
        delta_ge_2 = tuple(filter(lambda e: e[2] >= 2, evals))
        delta_ge_2_fails_exceed = tuple(filter(lambda e: not e[5], delta_ge_2))
        delta_1 = tuple(filter(lambda e: e[2] <= 1, evals))
        delta_1_non_int_passes = tuple(filter(lambda e: (not e[4]) and (not e[5]), delta_1))
        return (
            S,
            len(words),
            len(delta_ge_2),
            len(delta_ge_2_fails_exceed),
            len(delta_1_non_int_passes),
            delta_ge_2_fails_exceed[0] if delta_ge_2_fails_exceed else None,
        )

    return tuple(map(scan_S, range(4, 13)))


def cegis_myhill_search(S, A, trials=600, seed=42):
    rng = random.Random(seed)
    B = S - A
    base = (1,) * A + (0,) * (S - A)

    def make_word(_):
        lst = list(base)
        rng.shuffle(lst)
        return tuple(lst)

    cands = tuple(map(make_word, range(trials)))

    def test_w(w):
        d, k_star, ws = max_myhill_dissonance(w)
        if d < 2:
            return None
        # Check budget B = S - A, and also smaller/larger budgets
        exceeds_SA, vmax_SA, _ = check_window_exceeds_budget(w, B)
        # Quick rational spread check
        spread, xmin, xmax, D = rational_orbit_spread(w)
        # Check sub-threshold window K = B + 1 (just one bit below B+2)
        vals_B1 = tuple(map(lambda r: local_window_val(rotate_word(w, r), B + 1), range(S)))
        passes_B1 = all(map(lambda v: v < (1 << B), vals_B1))
        return (w, d, k_star, min(ws), float(spread), float(xmin), exceeds_SA, vmax_SA, passes_B1)

    res = tuple(filter(None, map(test_w, cands)))
    fail_SA = tuple(filter(lambda r: not r[6], res))
    pass_B1_only = tuple(filter(lambda r: r[8] and r[6], res))
    return len(res), len(fail_SA), fail_SA[:2], len(pass_B1_only), pass_B1_only[:1]


def make_wslip_word(k):
    # B-47 style 81-bit slip word: 51 ones, 30 zeros per block? Wait: check 41/65 or 51/81
    # Use exact mechanical + 1 swap of (1,0) -> (0,1)
    blk = list(is_mech_word(51, 81, 0))
    idx1 = next(filter(lambda i: blk[i] == 1 and blk[(i + 1) % 81] == 0, range(81)))
    blk[idx1], blk[(idx1 + 1) % 81] = 0, 1
    slip = tuple(blk)
    base = is_mech_word(51, 81, 0)
    return slip * k + base


def test_long_S_targets():
    # 1. B-40 (65, 41): Christoffel word -> Delta = 1!
    w65 = is_mech_word(41, 65, 0)
    d65, k65, _ = max_myhill_dissonance(w65)
    ex65, vmax65, _ = check_window_exceeds_budget(w65, 65 - 41)
    # Also test a 1-swap perturbation of (65, 41) -> Delta = 2
    lst65 = list(w65)
    p0 = next(filter(lambda i: lst65[i] == 1 and lst65[i + 1] == 0, range(64)))
    lst65[p0], lst65[p0 + 1] = 0, 1
    w65_slip = tuple(lst65)
    d65_s, k65_s, _ = max_myhill_dissonance(w65_slip)
    ex65_s, vmax65_s, _ = check_window_exceeds_budget(w65_slip, 65 - 41)

    # 2. S=28 ghostWord28: 110^26 (A=2, B=26) -> Delta = 2 (at k=2: weights 2 vs 0)
    w28 = (1, 1) + (0,) * 26
    d28, k28, ws28 = max_myhill_dissonance(w28)
    ex28, vmax28, vals28 = check_window_exceeds_budget(w28, 26)
    # Does ghostWord28 pass sub-horizon B=26 with K=27? No, localWindowVal(3, w28) = 3 >= 2, wait at B=26:
    # Let's check localWindowVal(28, shift_r w28) vs 2^26!
    vals28_28 = tuple(map(lambda r: local_window_val(rotate_word(w28, r), 28), range(28)))
    # Note localWindowVal(28, w28) = 59652323 < 2^26 = 67108864, but shift r=1 or r=27!
    max28_28 = max(vals28_28)

    # 3. S=90 CEGIS sweeps at near-critical (90, 56) [3^56 < 2^90] and sparse (90, 20)
    c90_nc = cegis_myhill_search(90, 56, trials=200, seed=101)
    c90_sp = cegis_myhill_search(90, 20, trials=200, seed=102)
    c50_nc = cegis_myhill_search(50, 31, trials=300, seed=103)
    c20_nc = cegis_myhill_search(20, 12, trials=400, seed=104)

    # 4. Check wSlip-like block word S=81 (51, 81)
    w81 = make_wslip_word(1)  # S=162? Wait let's test S=81 single slip
    blk81 = list(is_mech_word(51, 81, 0))
    idx81 = next(filter(lambda i: blk81[i] == 1 and blk81[(i + 1) % 81] == 0, range(81)))
    blk81[idx81], blk81[(idx81 + 1) % 81] = 0, 1
    w81_1 = tuple(blk81)
    d81, k81, _ = max_myhill_dissonance(w81_1)
    sp81, xmin81, xmax81, _ = rational_orbit_spread(w81_1)

    return {
        "b40_christoffel": (d65, k65, ex65, vmax65),
        "b40_1slip": (d65_s, k65_s, ex65_s, vmax65_s),
        "ghost28": (d28, k28, ex28, vmax28 >= (1 << 26), max28_28 >= (1 << 26), vals28[0], vals28[1]),
        "cegis_20_12": c20_nc[:2] + (c20_nc[3],),
        "cegis_50_31": c50_nc[:2] + (c50_nc[3],),
        "cegis_90_56": c90_nc[:2] + (c90_nc[3],),
        "cegis_90_20": c90_sp[:2] + (c90_sp[3],),
        "w81_1slip": (d81, k81, float(sp81)),
    }


def find_side_b_delta2_passer():
    """
    Search for small ghost words with Delta_k >= 2 that STILL pass ALL shifts
    localWindowVal(B+2) < 2^B for some B (e.g., B > S - A or even B = S - A),
    OR pass partial-shift / K = B+1 window checks above 2^27!
    """
    # For B = S - A, check S=4..12 results; also check if Delta=2 allows x_max < 2^B for larger B
    # Check 3n-1 at 5 (w=(1,1,0)) and 17; 5n+1 at 13 (S=10, A=3); 3n+13 at 211.
    # For 3n+1 at S=4..12, let's check what happens at B = S - A + 1 for Delta >= 2 words
    w28 = (1, 1) + (0,) * 26  # D = 2^28 - 9 > 2^27, Delta_2 = 2
    # At B = 26 (= S - A), what is vals28_28 = localWindowVal(28, shift_r w28)?
    # Note localWindowVal(K, w) solves 3^(A_K) * u + C_K = 0 mod 2^K!
    # At r=0, prefix of len 28 has w = [1,1,0,...,0], so u = hensel(28, 9, 5) = 59652323 < 2^26!
    # What about r=1? prefix len 28 has w = [1,0,...,0,1], A=2, C=3 + 2^27? Wait wordC([1,0..0,1])!
    # Wait: for r=2..27, prefix len 28 is all 0 except positions 28-r, 29-r!
    # Wait: for r=1, word_c(rotate(w28, 1), 28) = 3 * 1 + 2^27 = 3 + 2^27!
    # And 9 * u + 3 + 2^27 = 0 mod 2^28 => u = (-3 - 2^27) * 9^-1 mod 2^28.
    # Let's compute how many shifts of ghostWord28 pass K=28 (< 2^26) vs K=27 (< 2^26)!
    vals_K28 = tuple(map(lambda r: local_window_val(rotate_word(w28, r), 28), range(28)))
    vals_K27 = tuple(map(lambda r: local_window_val(rotate_word(w28, r), 27), range(28)))
    # Also check B=27 (one bit above S-A=26): K=29 vs K=28
    vals_K29 = tuple(map(lambda r: local_window_val(rotate_word(w28, r), 29), range(28)))
    return {
        "ghost28_K27_lt_2p26": sum(map(lambda v: 1 if v < (1 << 26) else 0, vals_K27)),
        "ghost28_K28_lt_2p26": sum(map(lambda v: 1 if v < (1 << 26) else 0, vals_K28)),
        "ghost28_K29_lt_2p27": sum(map(lambda v: 1 if v < (1 << 27) else 0, vals_K29)),
        "ghost28_K28_max": max(vals_K28),
        "ghost28_K28_min": min(vals_K28),
    }


def check_five_foils():
    # Foil 1: 3n - 1 cycle at 5 (5 -> 7 -> 10 -> 5: S=3, w=(1,1,0), Delta_1=1, Delta_2=1)
    # and at 17 (S=18, A=7): let's build the exact shortcut word of 17 under 3n-1
    def step_3n_m1(x):
        return (3 * x - 1) // 2 if (x & 1) else x // 2

    def orbit_word(step_fn, x0, acc_x=(), acc_w=()):
        if acc_x and x0 == acc_x[0]:
            return acc_x, acc_w
        return orbit_word(step_fn, step_fn(x0), acc_x + (x0,), acc_w + (x0 & 1,))

    ox_m5, ow_m5 = orbit_word(step_3n_m1, 5)
    ox_m17, ow_m17 = orbit_word(step_3n_m1, 17)
    d_m5, _, _ = max_myhill_dissonance(ow_m5)
    d_m17, k_m17, ws_m17 = max_myhill_dissonance(ow_m17)
    sp_m17 = Fraction(max(ox_m17), min(ox_m17))
    # Check 3n-1 at 5 and 17: 5 has d=1, sp=2; 17 has d=3, sp=8 (fails 3n+1 localWindowVal!)
    v_neg5_plus1 = local_window_val(ow_m5, 3)
    v_neg17_plus1 = local_window_val(ow_m17, 7)

    # Foil 2: Z[1/6] ghosts: ghostWord57 (1,1,0,0), ghostWord28, B-40 (65,41)
    w57 = (1, 1, 0, 0)
    d_57, _, _ = max_myhill_dissonance(w57)
    sp_57, _, _, D57 = rational_orbit_spread(w57)
    # w57 has Delta_2 = 2 and spread = 4 >= 3, yet is NOT in N because D = 7 does not divide wordC = 5!

    # Foil 3: 5n + 1 cycle at 13 (S=10, A=3)
    def step_5n_p1(x):
        return (5 * x + 1) // 2 if (x & 1) else x // 2

    ox_5p13, ow_5p13 = orbit_word(step_5n_p1, 13)
    d_5p13, _, _ = max_myhill_dissonance(ow_5p13)
    sp_5p13 = Fraction(max(ox_5p13), min(ox_5p13))

    # Foil 4: Density-1 vs pointwise (> 2^27 witness):
    x_big = (1 << 28) + 3
    # Foil 5: 3n + 13 cycle at 211
    def step_3n_p13(x):
        return (3 * x + 13) // 2 if (x & 1) else x // 2

    ox_p211, ow_p211 = orbit_word(step_3n_p13, 211)
    d_p211, _, _ = max_myhill_dissonance(ow_p211)
    sp_p211 = Fraction(max(ox_p211), min(ox_p211))

    assert D57 == 7 and d_57 == 2
    assert v_neg5_plus1 != 5 and v_neg17_plus1 != 17
    assert sp_5p13 > 3 and d_5p13 >= 2
    return {
        "foil1_3nm1_5": (len(ow_m5), d_m5, float(Fraction(max(ox_m5), min(ox_m5))), v_neg5_plus1),
        "foil1_3nm1_17": (len(ow_m17), d_m17, float(sp_m17), v_neg17_plus1),
        "foil2_w57": (d_57, float(sp_57), D57),
        "foil3_5np1_13": (len(ow_5p13), sum(ow_5p13), d_5p13, float(sp_5p13)),
        "foil4_gt_2p27": (x_big > (1 << 27), x_big),
        "foil5_3np13_211": (len(ow_p211), sum(ow_p211), d_p211, float(sp_p211)),
    }


def main():
    small = scan_small_periods()
    long_res = test_long_S_targets()
    side_b = find_side_b_delta2_passer()
    foils = check_five_foils()

    print("=== TRACK 1: PYTHAGOREAN COMMA & MYHILL SPECTRUM ===")
    print("Small periods S=4..12: (S, total, Delta>=2, Delta>=2 & window<2^(S-A), Delta<=1 & nonint_pass)")
    tuple(map(lambda r: print(" ", r[:5]), small))
    # Print any counterexample where Delta>=2 fails localWindowVal >= 2^(S-A)
    ex_fails = tuple(filter(lambda r: r[5] is not None, small))
    print("Delta>=2 words with ALL (B+2)-windows < 2^(S-A) in S=4..12:", len(ex_fails))
    tuple(map(lambda r: print("  Example:", r[5]), ex_fails))
    print("Long-S targets:", long_res)
    print("Side B ghost28 partial/sub-budget:", side_b)
    print("5-Foil Gate:", foils)


if __name__ == "__main__":
    main()
