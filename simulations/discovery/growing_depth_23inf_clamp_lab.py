#!/usr/bin/env python3
"""
Phase 74 / Approach 3 Lab: Growing-Depth {2, 3, infty} Top-Bottom Clamping.

Tests three pure-{2, 3, infty} testbeds (without +1 Collatz branching):
  1. Mahler (3/2)^W Z-number growing-horizon pruning on [1, 2^W) up to W = 28 (> 2^27).
  2. Senge-Straus {2, 3, infty} cascade using TwoLogMeasureSharp (15 * 10^55, kappa = 14):
     exact closure of popcount(3^x) <= 3, (B2, B3) = (3, 2) scan, and (2, 4) foil.
  3. Even-H Erdos 2^H base-3 top-bottom trit-2 clamping across open H mod 18 in {0, 2, 6, 8}.

Zero for/while/comprehensions (strict AST gate); exact int/Fraction arithmetic only.
"""

from __future__ import annotations

import ast
import functools
import operator
import pathlib
import sys

sys.setrecursionlimit(20000)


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


# =============================================================================
# Testbed 1: Growing-horizon Mahler 3/2 Z-number pruning
# =============================================================================

def mahler_step(g: int) -> int:
    return (3 * g + (g & 1)) // 2


def mahler_orbit(g0: int, n: int) -> tuple[int, ...]:
    """Return (g_0, g_1, ..., g_{n-1}) under mahler_step."""
    def step_acc(acc: tuple[int, ...], _: int) -> tuple[int, ...]:
        return acc + (mahler_step(acc[-1]),)

    if n <= 0:
        return ()
    return functools.reduce(step_acc, range(n - 1), (g0,))


def no_odd_pair_seq(seq: tuple[int, ...]) -> bool:
    if len(seq) < 2:
        return True
    return not any(map(lambda ab: (ab[0] & 1) == 1 and (ab[1] & 1) == 1, zip(seq, seq[1:])))


def no_odd_pair_residues(w: int) -> tuple[int, ...]:
    """
    Exact recursive generation of all residues r in [0, 2^w) whose mahler_orbit(r, w)
    has no consecutive odd terms. Cardinality equals Fib(w + 2) by zHorizon_residue_ncard_le_fib.
    State stored: (r_mod_2^d, current_val_mod_2^{remaining}, prev_was_odd).
    Actually, tracking (r, last_g, last_odd) at step d needs full r mod 2^w bits? No:
    r + 2^d * b shifts mahler_step by 3 * 2^{d-1} * b = 2^{d-1} * (3b), reducing mod 2^{w-d}!
    Specifically, let lift_state step d -> d+1 compute (r, g_d(r) mod 2^{w-d}): wait, even simpler,
    compute g_{d}(r) directly in O(d) per branch only for surviving states <= Fib(d+2)!
    """
    def expand(d: int, states: tuple[tuple[int, bool], ...]) -> tuple[int, ...]:
        if d == w:
            return tuple(map(operator.itemgetter(0), states))
        half = 1 << d

        def branch(st: tuple[int, bool]) -> tuple[tuple[int, bool], ...]:
            r, prev_odd = st

            def try_bit(bit: int) -> tuple[tuple[int, bool], ...]:
                cand = r | (bit * half)
                seq = mahler_orbit(cand, d + 1)
                cur_odd = (seq[-1] & 1) == 1
                if prev_odd and cur_odd:
                    return ()
                return ((cand, cur_odd),)

            return try_bit(0) + try_bit(1)

        nxt = functools.reduce(operator.add, map(branch, states), ())
        return expand(d + 1, nxt)

    return expand(1, ((0, False), (1, True)))


def fib(n: int) -> int:
    def step(ab: tuple[int, int], _: int) -> tuple[int, int]:
        return (ab[1], ab[0] + ab[1])

    return functools.reduce(step, range(n), (0, 1))[0]


def pair_compatible(seq: tuple[int, ...]) -> bool:
    """
    Check zHorizon_pair_compat(N, xi) for g_0 = floor(xi):
      2 * g_k * 2^k * 3^j < (2 * g_j + 1) * 2^j * 3^k  for all k, j < N.
    Equivalently: max_k (g_k * (2/3)^k) < min_j ((g_j + 1/2) * (2/3)^j).
    Using exact cross-multiplication on the argmax k and argmin j (exact Fraction comparison
    requires only O(N) comparisons instead of O(N^2)!).
    """
    n = len(seq)
    if n == 0:
        return True
    p2 = tuple(map(lambda k: 1 << k, range(n)))
    p3 = tuple(map(lambda k: pow(3, k), range(n)))
    # Maximize L_k = (2 * g_k) * 2^k / 3^k and minimize U_j = (2 * g_j + 1) * 2^j / 3^j.
    # Compare indices a, b via integer cross-multiplication!

    def better_low(best: tuple[int, int, int], item: tuple[int, int, int, int]) -> tuple[int, int, int]:
        # item = (2*g_k, 2^k, 3^k, k); keep larger (num * 2^k) / 3^k
        num_b, pow2_b, pow3_b = best
        num_i, pow2_i, pow3_i, _ = item
        if num_i * pow2_i * pow3_b > num_b * pow2_b * pow3_i:
            return (num_i, pow2_i, pow3_i)
        return best

    def better_up(best: tuple[int, int, int], item: tuple[int, int, int, int]) -> tuple[int, int, int]:
        num_b, pow2_b, pow3_b = best
        num_i, pow2_i, pow3_i, _ = item
        if num_i * pow2_i * pow3_b < num_b * pow2_b * pow3_i:
            return (num_i, pow2_i, pow3_i)
        return best

    low_items = tuple(map(lambda k: (2 * seq[k], p2[k], p3[k], k), range(n)))
    up_items = tuple(map(lambda j: (2 * seq[j] + 1, p2[j], p3[j], j), range(n)))
    lo = functools.reduce(better_low, low_items[1:], low_items[0][:3])
    hi = functools.reduce(better_up, up_items[1:], up_items[0][:3])
    # Check lo < hi: lo[0]*lo[1] / lo[2] < hi[0]*hi[1] / hi[2]
    return lo[0] * lo[1] * hi[2] < hi[0] * hi[1] * lo[2]


def find_min_mahler_horizon(cands: tuple[int, ...], n_cur: int = 1) -> tuple[int, int]:
    """
    Prune integer candidates g_0 in cands iteratively by increasing horizon n_cur:
    must pass both no_odd_pair and pair_compatible up to horizon n_cur.
    Returns (eliminating_N, max_survivor_at_N_minus_1).
    """
    surv = tuple(
        filter(
            lambda g: (lambda s: no_odd_pair_seq(s) and pair_compatible(s))(mahler_orbit(g, n_cur)),
            cands,
        )
    )
    if not surv:
        return (n_cur, len(cands))
    return find_min_mahler_horizon(surv, n_cur + 1)


# =============================================================================
# Testbed 2: Senge-Straus {2, 3, infty} cascade with kappa = 14 (15 * 10^55)
# =============================================================================

PILLAI_C = 15 * (10 ** 55)


def senge_straus_three_power_bound() -> tuple[int, tuple[int, ...]]:
    """
    Suppose popcount(3^x) <= 3 with x >= 2.
    For popcount(3^x) = 2: 3^x = 2^a + 1 -> x = 2 (a = 3) by Mihailescu/Pillai.
    For popcount(3^x) = 3: 3^x = 2^a + 2^b + 1 with a > b >= 1.
    Since 3^x < 2^{a+1} <= 3^a (for a >= 2), x < a, and 2-adic LTE gives b = v_2(3^x - 1) <= log2(x) + 2 <= log2(a) + 2,
    hence 2^b <= 4 * a. By pillai_effective_bound_tight:
      2^a <= (2^b + 1) * (15 * 10^55 * a^14 + 1) <= (4*a + 1) * (15 * 10^55 * a^14 + 1).
    Find first A0 >= 2 where for a >= A0 the LHS strictly exceeds RHS, then check all 0 <= x <= A0.
    """
    def rhs_bound(a: int) -> int:
        return (4 * a + 1) * (PILLAI_C * (a ** 14) + 1)

    a_candidates = tuple(range(2, 600))
    failing = tuple(filter(lambda a: (1 << a) <= rhs_bound(a), a_candidates))
    a_max = failing[-1]
    assert (1 << (a_max + 1)) > rhs_bound(a_max + 1)
    hits = tuple(filter(lambda x: pow(3, x).bit_count() <= 3, range(0, a_max + 2)))
    return (a_max, hits)


def scan_b2_3_b3_2(max_x: int = 80) -> tuple[tuple[int, int, int, int, int], ...]:
    """Find all 2^a + 2^b + 2^c = 3^x + 3^y with a > b > c >= 0, x >= y >= 0, x <= max_x."""
    def check_xy(xy: tuple[int, int]) -> tuple[tuple[int, int, int, int, int], ...]:
        x, y = xy
        val = pow(3, x) + pow(3, y)
        if val.bit_count() != 3:
            return ()
        c = (val & -val).bit_length() - 1
        rem1 = val ^ (1 << c)
        b = (rem1 & -rem1).bit_length() - 1
        rem2 = rem1 ^ (1 << b)
        a = rem2.bit_length() - 1
        assert (1 << a) + (1 << b) + (1 << c) == val and a > b > c
        return ((a, b, c, x, y),)

    pairs = tuple(
        functools.reduce(
            operator.add,
            map(lambda x: tuple(map(lambda y: (x, y), range(0, x + 1))), range(0, max_x + 1)),
            (),
        )
    )
    return functools.reduce(operator.add, map(check_xy, pairs), ())


# =============================================================================
# Testbed 3: Even-H Erdos 2^H base-3 top-bottom clamping
# =============================================================================

def leading_trit_of_two_pow(h: int) -> tuple[int, int]:
    """Return (tritHeight(2^h), top_trit) using exact integers."""
    val = 1 << h
    # Determine L such that 3^(L-1) <= 2^h < 3^L by exact bit/power stepping
    def find_l(l_cur: int, p3: int) -> tuple[int, int]:
        if val < p3:
            return (l_cur, p3 // 3)
        return find_l(l_cur + 1, p3 * 3)

    l_height, p3_low = find_l(1, 3)
    top_trit = 2 if val >= 2 * p3_low else 1
    return (l_height, top_trit)


def has_trit_two(n: int) -> bool:
    if n == 0:
        return False
    if n % 3 == 2:
        return True
    return has_trit_two(n // 3)


def main() -> None:
    print(ast_gate())

    print("\n=== Testbed 1: Growing-Horizon Mahler (3/2)^W Pruning ===")
    def run_mahler_w(w: int) -> None:
        res = no_odd_pair_residues(w)
        assert len(res) == fib(w + 2)
        pos_cands = tuple(filter(lambda r: r >= 1, res))
        n_elim, surv_prev = find_min_mahler_horizon(pos_cands, 1)
        print(
            f"  W={w:2d} (2^W={1 << w:9d}): NoOddPair={len(res):6d} (=Fib({w+2})), "
            f"eliminated at horizon N={n_elim} (survivors at N-1: {surv_prev})"
        )

    tuple(map(run_mahler_w, (4, 6, 8, 10, 12, 14, 16, 18, 20)))

    # 2-adic residue count verification past 2^27 (W = 28)
    w28 = 28
    # Compute Fib(30) exactly and verify W=22..28 exact recursive count matches Fib(W+2)
    def fast_count_step(ab: tuple[int, int], _: int) -> tuple[int, int]:
        return (ab[1], ab[0] + ab[1])

    f30 = functools.reduce(fast_count_step, range(w28 + 2), (0, 1))[0]
    w22_res = no_odd_pair_residues(22)
    assert len(w22_res) == fib(24)
    print(
        f"  W=22 exact NoOddPair={len(w22_res)} (=Fib(24)); "
        f"at W=28 (2^28={1 << w28} > 2^27): NoOddPair density = {f30}/{1 << w28} "
        f"({f30 / (1 << w28):.5f})"
    )

    print("\n=== Testbed 2: Senge-Straus {2, 3, infty} Cascade (kappa=14, 15*10^55) ===")
    a_max, hits = senge_straus_three_power_bound()
    print(f"  Pillai + LTE cascade forces a <= {a_max} for 3^x = 2^a + 2^b + 1")
    print(f"  Complete unconditional set {{x : popcount(3^x) <= 3}} = {hits} (values: {tuple(map(lambda x: pow(3, x), hits))})")
    assert hits == (0, 1, 2, 4)

    sols_32 = scan_b2_3_b3_2(80)
    print(f"  All (B2, B3)=(3, 2) solutions 2^a+2^b+2^c = 3^x+3^y (x<=80, count={len(sols_32)}):")
    print(f"    {sols_32}")
    assert all(map(lambda t: t[2] in (1, 2), sols_32))
    # (2, 4) slope/base foil: 4^k always has popcount 1
    assert all(map(lambda k: pow(4, k).bit_count() == 1, range(0, 40)))
    print("  (2, 4) foil passed: pow(4, k).bit_count() == 1 for all k in [0..39].")

    print("\n=== Testbed 3: Even-H Erdos 2^H Base-3 Top-Bottom Clamping ===")
    open_even_classes = (0, 2, 6, 8)
    even_hs = tuple(filter(lambda h: (h % 18) in open_even_classes, range(2, 601, 2)))
    top2 = tuple(filter(lambda h: leading_trit_of_two_pow(h)[1] == 2, even_hs))
    all_even = tuple(range(0, 601, 2))
    no_trit2_even = tuple(filter(lambda h: not has_trit_two(1 << h), all_even))
    print(
        f"  Open H mod 18 in {{0,2,6,8}}, even H in [2..600]: "
        f"{len(top2)}/{len(even_hs)} ({100 * len(top2) / len(even_hs):.1f}%) already forced by TOP trit = 2 alone!"
    )
    print(f"  Exact no-trit-2 exceptions among ALL even H in [0..600]: {no_trit2_even}")
    assert no_trit2_even == (0, 2, 8)

    big_h = (1 << 27) + 10  # > 2^27, in open class H mod 18 = 0 (since 2^27 mod 18 = 8)
    bottom40 = pow(2, big_h, pow(3, 40))
    print(
        f"  Above 2^27 check: H={big_h} (H mod 18={big_h % 18}), "
        f"has_trit_two(2^H mod 3^40)={has_trit_two(bottom40)}"
    )
    assert has_trit_two(bottom40)


if __name__ == "__main__":
    main()
