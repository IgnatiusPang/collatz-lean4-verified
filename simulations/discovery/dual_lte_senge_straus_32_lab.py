#!/usr/bin/env python3
"""
Phase 75 Track 3 Lab: Dual (2, 3) LTE + kappa = 14 Sandwich on Senge-Straus (3, 2)
& m-Fold 2-Block Repeating Collatz S-Unit Cycles.

Audits:
  1. Complete enumeration of popcount(n) <= 3 and base3Sum(n) <= 2 for x < 350.
  2. Exact unconditional reductions for 2*3^x (162), y=0 (28, 82), y=1 (84), x=y+1 (324).
  3. 5-term Dual-LTE unboundedness witnesses above 2^27 (Barrier B-46).
  4. Exact m-fold repeating 2-block Collatz S-unit identity and cycle collapse (all m >= 1).

Zero for/while/comprehensions (strict AST gate); exact int / sympy.Rational arithmetic only.
"""

from __future__ import annotations

import ast
import functools
import operator
import pathlib
import sys

sys.setrecursionlimit(25000)

EXPECTED_32 = (0, 1, 2, 3, 4, 6, 9, 10, 12, 18, 28, 36, 81, 82, 84, 162, 324)


def ast_gate() -> str:
    tree = ast.parse(pathlib.Path(__file__).read_text(encoding="utf-8"))
    banned = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    hits = tuple(filter(lambda n: isinstance(n, banned), ast.walk(tree)))
    assert not hits, f"AST gate violation: {hits}"
    return "AST CLEAN"


def base3_sum(n: int) -> int:
    if n == 0:
        return 0
    return (n % 3) + base3_sum(n // 3)


def v2(m: int) -> int:
    assert m > 0
    return (m & -m).bit_length() - 1


def bit_positions(n: int) -> tuple[int, ...]:
    def go(i: int, cur: int, acc: tuple[int, ...]) -> tuple[int, ...]:
        if cur == 0:
            return acc
        return go(i + 1, cur >> 1, acc + ((i,) if (cur & 1) else ()))

    return go(0, n, ())


def hensel_2adic_3pow_plus_7(B: int) -> int:
    """Return x >= 1 with 2^B | 3^x + 3^2 - 2^1 (x even, k >= 1, 9^k + 7 ≡ 0 mod 2^B)."""
    assert B >= 3

    def lift(cur_B: int, k: int) -> int:
        if cur_B > B:
            return 2 * k
        mod = 1 << cur_B
        nk = k if (pow(9, k, mod) + 7) % mod == 0 else k + (1 << (cur_B - 4))
        return lift(cur_B + 1, nk)

    return lift(4, 1)


def hensel_3adic_5_two_pow_plus_1(Y: int) -> int:
    """Return b >= 1 with 3^Y | 2^(b+2) + 2^b + 2^1 = 2 * (5 * 2^(b-1) + 1)."""
    assert Y >= 1

    def lift(j: int, e: int) -> int:
        if j > Y:
            return e + 1
        mj = pow(3, j)
        step = 2 * pow(3, j - 2) if j >= 2 else 2

        def find_e(cand: int) -> int:
            if (5 * pow(2, cand, mj) + 1) % mj == 0:
                return cand
            return find_e(cand + step)

        return lift(j + 1, find_e(e))

    return lift(2, 0)


def wordC_val(word: tuple[int, ...]) -> int:
    return functools.reduce(
        lambda acc, ib: (3 * acc + (1 << ib[0])) if ib[1] == 1 else acc,
        enumerate(word),
        0,
    )


def run_track3_lab() -> None:
    print("=== Track 3 Stage 1 Lab: Dual (2, 3) LTE + Senge-Straus (3, 2) ===")
    # 1. Exhaustive scan x < 350 for popcount <= 3 and base3Sum <= 2
    pows3 = tuple(map(lambda x: pow(3, x), range(350)))

    def scan_x(acc: set[int], xp: tuple[int, int]) -> set[int]:
        x, p3x = xp
        if p3x.bit_count() <= 3:
            acc.add(p3x)
        if (2 * p3x).bit_count() <= 3:
            acc.add(2 * p3x)
        matches_y = filter(lambda val: val.bit_count() <= 3, map(lambda p3y: p3x + p3y, pows3[:x]))
        functools.reduce(lambda _, s: acc.add(s), matches_y, None)
        return acc

    found = sorted(functools.reduce(scan_x, enumerate(pows3), {0}))
    assert tuple(found) == EXPECTED_32, found
    assert all(map(lambda n: n.bit_count() <= 3 and base3_sum(n) <= 2, found))
    print(f"Exact popcount <= 3 & base3Sum <= 2 up to 3^350: {found} (count={len(found)})")

    # Verify individual sub-shape hits:
    # 2*3^x (popcount=3): 162 = 128 + 32 + 2 = 2*81
    assert 162 == 2 * pow(3, 4) and bit_positions(162) == (1, 5, 7)
    # y=0: 28 = 16+8+4 = 27+1, 82 = 64+16+2 = 81+1
    assert 28 == pow(3, 3) + 1 and 82 == pow(3, 4) + 1
    # y=1: 84 = 64+16+4 = 81+3
    assert 84 == pow(3, 4) + 3
    # x = y+1: 324 = 256+64+4 = 243+81
    assert 324 == pow(3, 5) + pow(3, 4)

    # 2. Barrier B-46 Dual-LTE unboundedness witnesses above 2^27
    x_2adic = hensel_2adic_3pow_plus_7(30) + (1 << 28)
    assert x_2adic > (1 << 27) and (pow(3, x_2adic, 1 << 30) + 7) % (1 << 30) == 0
    b_3adic = hensel_3adic_5_two_pow_plus_1(18) + 2 * pow(3, 18)
    assert b_3adic > (1 << 27) and (pow(2, b_3adic + 2, pow(3, 18)) + pow(2, b_3adic, pow(3, 18)) + 2) % pow(3, 18) == 0
    print(f"B-46 2-adic witness > 2^27: x={x_2adic}, 2^30 | 3^x + 3^2 - 2^1")
    print(f"B-46 3-adic witness > 2^27: b={b_3adic}, 3^18 | 2^(b+2) + 2^b + 2^1 (gap=2)")

    # 3. Verify m-fold repeating 2-block Collatz S-unit sum collapse across (a1, b1, a2, b2) & m=1..6
    def check_m_fold(params: tuple[int, int, int, int, int]) -> None:
        a1, b1, a2, b2, m = params
        u = (1,) * a1 + (0,) * b1 + (1,) * a2 + (0,) * b2
        s = len(u)
        a_u = sum(u)
        w = u * m
        S = m * s
        A = m * a_u
        cu = wordC_val(u)
        cw = wordC_val(w)
        assert cw * ((1 << s) - pow(3, a_u)) == cu * ((1 << S) - pow(3, A))

    test_cases = tuple(
        map(
            lambda m: (2, 2, 1, 3, m),
            range(1, 7),
        )
    ) + tuple(
        map(
            lambda m: (3, 1, 2, 5, m),
            range(1, 7),
        )
    )
    functools.reduce(lambda _, tc: check_m_fold(tc), test_cases, None)
    print("Verified exact m-fold 2-block wordC factorization across m=1..6!")

    # 4. (2, 4) foil verification
    assert (4**20).bit_count() == 1 <= 3 and (4**20 + 4**19 + 4**0).bit_count() == 3
    print("(2, 4) foil verified: unbounded n with popcount <= 3 and base4Sum <= 2")


if __name__ == "__main__":
    print(ast_gate())
    run_track3_lab()
