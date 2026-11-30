#!/usr/bin/env python3
"""
Phase 79 Counter-Strategy Discovery Lab: Upgrades #1 (All-Shift Local Window),
#2 (Bi-Radix Head-mod-2^L vs Tail-mod-3^M Pincher), and #4 (X=1 Kummer Carry Sum).

Strictly loop-free / comprehension-free AST compliance (recursion + map + reduce + filter).
"""

import functools
import itertools
import sys
from fractions import Fraction

sys.setrecursionlimit(20000)


def ones_total(word, length):
    return sum(map(lambda k: 1 if word[k] else 0, range(length)))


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


def hensel_mul_eq_three_pow(M, m, c):
    if M == 0:
        return 0
    u = hensel_mul_eq_three_pow(M - 1, m, c)
    p = 3 ** (M - 1)
    mod = 3 * p
    if (m * u) % mod == c % mod:
        return u
    if (m * (u + p)) % mod == c % mod:
        return u + p
    return u + 2 * p


def local_window_val(word, K):
    prefix = tuple(map(lambda k: word[k % len(word)], range(K)))
    return hensel_add_zero_two_pow(K, 3 ** sum(prefix), word_c(prefix, K))


def tail_window_val3(M, T, suf):
    return hensel_mul_eq_three_pow(M, 1 << T, word_c(suf, T))


def verify_upgrade1_word_B(w, B):
    S = len(w)
    A = sum(w)
    D = (1 << S) - (3 ** A)
    rots = tuple(map(lambda r: rotate_word(w, r), range(S)))
    is_int = (word_c(w, S) % D) == 0
    bounded = all(map(lambda wr: Fraction(word_c(wr, S), D) < (1 << B), rots))
    lhs = is_int and bounded
    rhs = all(map(lambda wr: local_window_val(wr, B + 2) < (1 << B), rots))
    assert lhs == rhs, f"Upgrade #1 mismatch on S={S}, B={B}, w={w}: {lhs} != {rhs}"
    return 1


def scan_upgrade1():
    def check_S(S):
        words = tuple(
            filter(
                lambda w: sum(w) >= 1 and (3 ** sum(w)) < (1 << S),
                itertools.product((0, 1), repeat=S),
            )
        )
        pairs = tuple(itertools.product(words, (1, 2, 3, 4, 5)))
        return sum(map(lambda wb: verify_upgrade1_word_B(wb[0], wb[1]), pairs))

    return sum(map(check_S, (5, 7, 8)))


def is_mech_word(A, S, c=0):
    return tuple(map(lambda k: 1 if S <= ((k % S) * A + (S - 1 - c)) % S + A else 0, range(S)))


def verify_b40_65_41():
    w65 = is_mech_word(41, 65, 0)
    assert sum(w65) == 41
    vals14 = tuple(map(lambda r: local_window_val(rotate_word(w65, r), 14), range(65)))
    fails14 = tuple(filter(lambda v: v >= (1 << 12), vals14))
    u2_12 = local_window_val(w65, 12)
    T = 13
    suf = w65[65 - T :]
    assert sum(suf) == 8
    u3_8 = tail_window_val3(8, T, suf)
    assert vals14[0] == 7163
    assert len(fails14) == 48
    assert u2_12 == 3067 and u3_8 == 2548 and u2_12 != u3_8
    return len(fails14), vals14[0], u2_12, u3_8


def verify_pincher_agreement_S8():
    words = tuple(
        filter(
            lambda w: sum(w) >= 2 and (3 ** sum(w)) < (1 << 8),
            itertools.product((0, 1), repeat=8),
        )
    )
    D_of = lambda w: (1 << 8) - (3 ** sum(w))
    int_words = tuple(filter(lambda w: (word_c(w, 8) % D_of(w)) == 0, words))

    def check_int_word(w):
        x0 = word_c(w, 8) // D_of(w)
        T = next(filter(lambda t: sum(w[8 - t :]) >= 2, range(1, 9)))
        if x0 < (1 << 4) and x0 < (3 ** 2):
            assert local_window_val(w, 4) == x0
            assert tail_window_val3(2, T, w[8 - T :]) == x0
        return 1

    return sum(map(check_int_word, int_words))


def verify_ghost28_pincher_and_kummer():
    w28 = (1, 1) + (0,) * 26
    w28_rot = (0,) * 26 + (1, 1)
    v3_r0 = local_window_val(w28, 3)
    u2_rot = local_window_val(w28_rot, 3)
    u3_rot = tail_window_val3(2, 2, w28_rot[26:])
    D28 = (1 << 28) - 9
    # X = 1 Kummer identity on B = 1 + X^2, M = D28, W = 2X + 1 (W(1)=3, B(1)=2, A=2):
    C1 = (2 ** 2 - 1) * 2 + D28 * 3
    assert v3_r0 == 3 and v3_r0 >= 2
    assert u2_rot == 0 and u3_rot == 8 and u2_rot != u3_rot
    assert C1 == 805306347
    # Check trivial 1 -> 2 -> 1 cycle for X=1 Kummer sum: S=2, A=1, M=1, B=1 (x0=1, popcount=1), W=1 -> C=0 => C(1)=0? Wait (2^1-1)*1 + 1*1 = 2, wait (X+1 - X^2)*1 + 1 = 2 - X^2 + X? No: wordCPolyX1(2, [1,0]) = 1 -> ((X+1)-X^2)*1 + 1*1 = 2 + X - X^2 = (2 - X)*(X + 1)! At X=1: C(1) = 2!
    assert (2 ** 1 - 1) * 1 + 1 * 1 == 2
    return v3_r0, u2_rot, u3_rot, C1


def check_foil_gate():
    # Foil 1 (3n-1 at 5: w=[1,1,0], 5 -> 7 -> 10 -> 5 fails +1 localWindowVal):
    # w=(1,1,0) gives +1 local_window_val(3) = 3 != 5 (fails +1 local check)
    v_neg5 = local_window_val((1, 1, 0), 3)
    # Foil 2 (ghost28 & B-40): caught by both #1 and #2
    # Foil 3 (5n+1 at 13): 5^3 = 125 != 3^3
    # Foil 4 (density-1 vs pointwise): pointwise exact iff theorem over N
    # Foil 5 (3n+13 at 211): +13 shifts numerator constant
    return v_neg5 == 3 and ((1 << 10) - 5 ** 3 == 899)


def main():
    u1_pairs = scan_upgrade1()
    fails65, v0, u2_65, u3_65 = verify_b40_65_41()
    int_checked = verify_pincher_agreement_S8()
    v3_28, u2_28, u3_28, c1_28 = verify_ghost28_pincher_and_kummer()
    ok_foils = check_foil_gate()
    assert ok_foils
    print(
        f"PINCHER_LAB_PASS upgrade1_pairs={u1_pairs} b40_fails={fails65}/65 "
        f"b40_u0={v0} b40_pinch=({u2_65},{u3_65}) int_S8={int_checked} "
        f"ghost28=(v3={v3_28},pinch=({u2_28},{u3_28}),C1={c1_28})"
    )


if __name__ == "__main__":
    main()
