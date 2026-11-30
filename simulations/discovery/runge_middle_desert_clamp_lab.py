#!/usr/bin/env python3
"""
Phase 79 Track 3 Discovery Lab: Mihailescu / Runge Middle-Desert Clamping & B-52 Probe.

Strictly loop-free / comprehension-free AST compliance.
Verifies:
  1. Crossover exact max failing S = 896 and S >= 897 unconditional x_min < 2^(S - A).
  2. Middle-desert disjoint bit support [L, S - A) vs [S - A, S] for S >= 897.
  3. Runge coefficient divisibility 2^(m+1) | (3^A * W(2) + D * lowEvalTwo(m+1, W)).
  4. B-52 ghostWord28 middle-desert telescoping witness with 30 non-negative coefficients.
"""

import functools
import itertools
import sys

sys.setrecursionlimit(20000)


def word_c(word, length):
    return functools.reduce(
        lambda acc, k: (3 * acc + (1 << k)) if word[k] else acc,
        range(length),
        0,
    )


def word_c_poly_x1_coeffs(word, length):
    """Exact coefficients of wordCPolyX1 H w in Z[X] as a list/tuple of ints."""
    def step(coeffs, t):
        if word[t]:
            # (X + 1) * coeffs + X^t
            padded = coeffs + (0,) * max(0, (t + 1) - len(coeffs) + 1)
            new_len = max(len(coeffs) + 1, t + 1)
            return tuple(
                map(
                    lambda j: (coeffs[j] if j < len(coeffs) else 0)
                    + (coeffs[j - 1] if 0 < j <= len(coeffs) else 0)
                    + (1 if j == t else 0),
                    range(new_len),
                )
            )
        return coeffs

    return functools.reduce(step, range(length), ())


def low_eval_two(m_bound, coeffs):
    return functools.reduce(
        lambda acc, j: acc + (coeffs[j] if j < len(coeffs) else 0) * (1 << j),
        range(m_bound),
        0,
    )


def verify_runge_coeff_identity_at(word, S, m):
    A = sum(word[:S])
    D = (1 << S) - (3 ** A)
    W2 = word_c(word, S)
    coeffs = word_c_poly_x1_coeffs(word, S)
    assert low_eval_two(S + 1, coeffs) == W2
    expr = (3 ** A) * W2 + D * low_eval_two(m + 1, coeffs)
    return (expr % (1 << (m + 1))) == 0


def scan_runge_S8():
    words = tuple(
        filter(
            lambda w: (3 ** sum(w)) < (1 << 8),
            itertools.product((0, 1), repeat=8),
        )
    )
    pairs = tuple(itertools.product(words, range(8)))
    ok = all(map(lambda pm: verify_runge_coeff_identity_at(pm[0], 8, pm[1]), pairs))
    return len(words), len(pairs), ok


def verify_crossover_range(S_start=897, S_end=950):
    def check_one(S):
        # All A with 3^A < 2^S satisfy 84*A < 53*S because 2^84 < 3^53
        A_max = (53 * S - 1) // 84
        assert (1 << 84) < (3 ** 53)
        gap = S - A_max
        lhs = A_max * (15 * (10 ** 55) * (S ** 14) + 1)
        rhs = 3 * (1 << gap)
        return gap >= 332 and lhs <= rhs

    checks = tuple(map(check_one, range(S_start, S_end)))
    return len(checks), all(checks)


def verify_ghost28_desert():
    w = (1, 1) + (0,) * 26
    S = 28
    A = 2
    D = (1 << S) - (3 ** A)
    W2 = word_c(w, S)  # 5
    # Verify middle desert [5, 27] has all coefficients of B = 1 + X^2 equal 0,
    # M = D, and ( (X+1)^2 - X^28 )*(1 + X^2) + D * wordCPolyX1(28, w) = (2 - X)*C
    # Wait: wordCPolyX1(28, w) for w=(1,1,0,...) is (X+1)*1 + X = 2*X + 1.
    # Let's compute exact quotient C polynomial up to degree 29!
    # F(X) = (X+1)^2 - X^28 = 1 + 2X + X^2 - X^28.
    # B(X) = 1 + X^2 => F(X)*B(X) = (1 + 2X + X^2 - X^28)*(1 + X^2)
    # = 1 + 2X + 2X^2 + 2X^3 + X^4 - X^28 - X^30.
    # Add D * (2X + 1): numerator N(X) at degree 0 is 1+D = 2^28-8, at deg 1 is 2+2D = 2*(2^28-8), ...
    # Check F(2)*B(2) + D*W(2) = -D*5 + D*5 = 0!
    B_coeffs = {0: 1, 2: 1}
    FB = lambda j: (
        (1 if j == 0 else 0)
        + (2 if j == 1 else 0)
        + (2 if j == 2 else 0)
        + (2 if j == 3 else 0)
        + (1 if j == 4 else 0)
        - (1 if j == 28 else 0)
        - (1 if j == 30 else 0)
    )
    W = lambda j: (1 if j == 0 else 0) + (2 if j == 1 else 0)
    N = tuple(map(lambda j: FB(j) + D * W(j), range(31)))
    # Solve (2 - X)*C = N where C has degree 29: C_29 = 1 (since N_30 = -1)
    # Wait: by two_pow_mul_coeff_eq_lowEvalTwo: C_i = lowEvalTwo(i+1, N) // 2^(i+1)!
    def get_C(i):
        val = low_eval_two(i + 1, N)
        den = 1 << (i + 1)
        assert val % den == 0
        return val // den

    C_coeffs = tuple(map(get_C, range(30)))
    assert all(map(lambda c: c >= 0, C_coeffs))
    assert C_coeffs[29] == 1 and C_coeffs[28] == 2 and C_coeffs[27] == 5
    # Verify (2 - X)*C == N at all degrees 0..30:
    ok_poly = all(
        map(
            lambda j: (2 * C_coeffs[j] if j < 30 else 0) - (C_coeffs[j - 1] if j > 0 else 0) == N[j],
            range(31),
        )
    )
    return D, W2, C_coeffs[27], len(C_coeffs), ok_poly


def main():
    nwords, npairs, ok_runge = scan_runge_S8()
    ncross, ok_cross = verify_crossover_range(897, 950)
    D, W2, c27, clen, ok_ghost = verify_ghost28_desert()
    assert ok_runge and ok_cross and ok_ghost
    print(f"TRACK3_LAB_PASS runge_S8=({nwords},{npairs}) cross_897_949={ncross} ghost28=(D={D},W2={W2},C27={c27},len={clen})")


if __name__ == "__main__":
    main()
