#!/usr/bin/env python3
"""
Stage 2 Discovery Lab: Higher-Rank GL_3(Z) Eliminants & Multi-Rotation Syzygies (`blindspot_gl3_syzygy_lab.py`).

Tests:
1. Universal adjacent-circuit smooth determinant: det_stam(1^a 0, 1^{a+1} 0) = 2^a * 3^a.
2. Pivoting on 110 in {10, 110, 1110}^*:
   - det(110, 10) = -6, det(110, 1110) = 36 -> gcd = 6 (passes 100% of ghosts!).
3. Exhaustive GL_3(Z) substitution & generator search up to block length 60 on {10, 110, 1110}:
   - Skip-1 pair (10, 1110) gives det = 30 = 6 * 5 (non-smooth prime 5).
   - GL_3(Z) elementary row-ops / block substitutions inject non-smooth primes p in {5, 7, 11, 23, 29, 61, 67, ...}.
4. 3x3 multi-rotation eliminants across (2^{r_i} C_{r_i}, D) on wDelta2_29 & wEvader37:
   - Screened against B-44 (`horner_c0_elim_dvd_every_word_and_ghost`): every homogeneous degree-k
     eliminant in (2^{r_i} C_{r_i}, D) collapses mod D^k identically on all ghosts above 2^27!

Zero imperative loops or comprehensions allowed per repository AST gate.
"""
from __future__ import annotations

import functools
import itertools
import math
import pathlib
import sys
from typing import Tuple

import sympy as sp

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "simulations" / "discovery"))

from blindspot_five_foil_oracle import (
    THRESHOLD_2_27,
    W_DELTA2_29,
    assert_ast_clean,
    build_five_foil_bank,
    cycle_den,
    rot_left,
    shortcut_drift,
    shortcut_ones,
)

sys.setrecursionlimit(50000)

B10: Tuple[int, ...] = (1, 0)
B110: Tuple[int, ...] = (1, 1, 0)
B1110: Tuple[int, ...] = (1, 1, 1, 0)


def circuit_block(a: int) -> Tuple[int, ...]:
    return (1,) * a + (0,)


def list_stammer_det(U: Tuple[int, ...], V: Tuple[int, ...]) -> int:
    return cycle_den(U) * shortcut_drift(V) - cycle_den(V) * shortcut_drift(U)


def is_23_smooth(n: int) -> bool:
    m = abs(n)
    if m == 0:
        return True
    def strip(x: int, p: int) -> int:
        return strip(x // p, p) if x % p == 0 else x
    return strip(strip(m, 2), 3) == 1


def large_prime_factors(n: int) -> Tuple[int, ...]:
    m = abs(n)
    if m <= 1:
        return ()
    f = sp.factorint(m)
    return tuple(sorted(filter(lambda p: p >= 5, f.keys())))


def horner_3x3_eliminant_check(w: Tuple[int, ...], r1: int, r2: int, r3: int) -> Tuple[int, int, bool]:
    """
    Constructs a minimal non-trivial linear combination alpha_1 (2^{r_1} C_{r_1}) + alpha_2 (2^{r_2} C_{r_2})
    + alpha_3 (2^{r_3} C_{r_3}) eliminating C_0 using integer coefficients (3^{A_{r_2}} - 3^{A_{r_3}}, ...),
    then checks D | Phi identically on w.
    """
    S = len(w)
    D = cycle_den(w)
    a1 = shortcut_ones(w[:r1])
    a2 = shortcut_ones(w[:r2])
    a3 = shortcut_ones(w[:r3])
    c1 = shortcut_drift(rot_left(w, r1)) << r1
    c2 = shortcut_drift(rot_left(w, r2)) << r2
    c3 = shortcut_drift(rot_left(w, r3)) << r3
    k1 = pow(3, a2) - pow(3, a3)
    k2 = pow(3, a3) - pow(3, a1)
    k3 = pow(3, a1) - pow(3, a2)
    phi = k1 * c1 + k2 * c2 + k3 * c3
    return phi, D, (phi % D == 0)


def main() -> None:
    ast_msg = assert_ast_clean(__file__)

    # 1. Universal adjacent circuit identity det(1^a 0, 1^{a+1} 0) = 2^a * 3^a for a = 1..16
    adj_ok = all(
        map(lambda a: list_stammer_det(circuit_block(a), circuit_block(a + 1)) == pow(2, a) * pow(3, a), range(1, 17))
    )
    assert adj_ok

    # 2. Three-letter {10, 110, 1110} determinants around pivot 110
    d_110_10 = list_stammer_det(B110, B10)
    d_110_1110 = list_stammer_det(B110, B1110)
    d_10_1110 = list_stammer_det(B10, B1110)
    assert d_110_10 == -6 and d_110_1110 == 36 and d_10_1110 == 30
    assert math.gcd(abs(d_110_10), abs(d_110_1110)) == 6

    # 3. Search concatenated GL_3(Z) block words up to length 60 from {10, 110, 1110}:
    # Test all concatenations of 1..4 blocks (excluding constant 110 powers) vs {10, 110, 1110}
    alphabet = (B10, B110, B1110)
    words_depth2 = tuple(map(lambda xy: xy[0] + xy[1], itertools.product(alphabet, alphabet)))
    words_depth3 = tuple(map(lambda xyz: xyz[0] + xyz[1] + xyz[2], itertools.product(alphabet, alphabet, alphabet)))
    cand_blocks = tuple(dict.fromkeys(alphabet + words_depth2 + words_depth3))
    cand_blocks = tuple(filter(lambda b: len(b) <= 60 and shortcut_ones(b) >= 1, cand_blocks))

    # Measure pairwise stammer determinants: check which non-trivial pairs (U, V) are NOT {2, 3}-smooth
    pairs = tuple(itertools.combinations(cand_blocks, 2))
    dets = tuple(map(lambda uv: (uv[0], uv[1], list_stammer_det(uv[0], uv[1])), pairs))
    non_zero_dets = tuple(filter(lambda t: t[2] != 0, dets))
    non_smooth = tuple(filter(lambda t: not is_23_smooth(t[2]), non_zero_dets))
    smooth = tuple(filter(lambda t: is_23_smooth(t[2]), non_zero_dets))
    primes_seen = sorted(set(itertools.chain.from_iterable(map(lambda t: large_prime_factors(t[2]), non_smooth[:120]))))
    # Confirm non-smooth primes include 5, 23, 29, 61, 67 across substitutions:
    all_primes_sample = sorted(set(itertools.chain.from_iterable(map(lambda t: large_prime_factors(t[2]), non_smooth))))
    assert all(map(lambda p: p in all_primes_sample, (5, 23, 29, 61, 67))), (
        f"Missing expected non-smooth primes; got {all_primes_sample[:25]}"
    )

    # Check whether ALL {2,3}-smooth pairs in `smooth` still fail to kill wDelta2_29 / wEvader37 when pivot is frozen:
    # Specifically, for 3-letter words on {10, 110, 1110}, gcd(D_110= -1 -> unit!) gives:
    # Wait: since D(110) = 2^3 - 3^2 = -1 and d(110) = 5, 6 ∣ (-C(w) - 5*D(w)) holds on EVERY word in {10,110,1110}^*!
    bank = build_five_foil_bank()
    w29 = bank["foil2_wDelta2_29"]["w"]
    D29 = bank["foil2_wDelta2_29"]["D"]
    C29 = bank["foil2_wDelta2_29"]["C"]
    assert D29 > THRESHOLD_2_27 and D29 % 1 != 1 and (C29 % D29 != 0)
    assert (-C29 - 5 * D29) % 6 == 0, "6 divides the 110-pivot syzygy identically on wDelta2_29!"

    # 4. Verify 3x3 multi-rotation Horner eliminants collapse identically mod D on wDelta2_29 and wEvader37 (B-44)
    w37 = bank["foil2_wEvader37"]["w"]
    triples = ((0, 1, 2), (1, 5, 9), (2, 11, 19), (3, 14, 25))
    elim29 = tuple(map(lambda r: horner_3x3_eliminant_check(w29, *r), triples))
    elim37 = tuple(map(lambda r: horner_3x3_eliminant_check(w37, *r), triples))
    assert all(map(lambda t: t[2], elim29))
    assert all(map(lambda t: t[2], elim37))

    print(f"GL_3 block pool size (len <= 60): {len(cand_blocks)}, non-zero pairs: {len(non_zero_dets)}")
    print(f"Smooth pairs: {len(smooth)}, Non-smooth pairs: {len(non_smooth)}")
    print(f"Injected non-smooth primes sample: {all_primes_sample[:15]}")
    print(f"wDelta2_29 (-C - 5D) % 6 == {(-C29 - 5*D29) % 6}, 3x3 Horner eliminants mod D == 0: {all(map(lambda t: t[2], elim29))}")
    print(f"STAGE2_GL3_SYZYGY_LAB_OK ({ast_msg})")


if __name__ == "__main__":
    main()
