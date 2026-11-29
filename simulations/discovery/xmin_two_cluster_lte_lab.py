#!/usr/bin/env python3
"""
Phase 75 Track 2 Lab: Single-Minimum (x_min) 2-Cluster Exclusion via 2-Adic LTE + kappa = 14 Pade.

Audits:
  1. Exact isolated evolution of 2-cluster minima x_min = 2^(r+g0)*(2^q - 1) + (2^r - 1).
  2. Unconditional r=1 drop, r in {1, 2, 4, 8} LTE-contracting drops, and G_drop(r) for r <= 64.
  3. Universal Bernoulli cycle-minimum clamp (2^S - 3^A)*(3*x_min + 1) <= A*2^S coupled with
     TightConstantCompanions (15 * 10^55 * S^14).
  4. 5-case kill-switch foils (3n-1 at 5, 5n+1 at 13/17, 3n+13 at 131, B-40 (65,41) rational ghost).

Zero for/while/comprehensions (strict AST gate); exact int / Fraction arithmetic only.
"""

from __future__ import annotations

import ast
import functools
import operator
import pathlib
import sys
from fractions import Fraction

sys.setrecursionlimit(25000)

K_TIGHT = 15 * (10**55)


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


def v2(m: int) -> int:
    assert m > 0
    return (m & -m).bit_length() - 1


def odd_part(m: int) -> int:
    return m >> v2(m)


def syr(n: int, q: int = 3, d: int = 1) -> int:
    return odd_part(q * n + d)


def runs_int(n: int) -> int:
    return (n & ~(n >> 1)).bit_count()


def two_cluster(r: int, g0: int, q: int) -> int:
    return ((1 << (r + g0)) * ((1 << q) - 1)) + ((1 << r) - 1)


def syr_iter_steps(n: int, steps: int, q: int = 3, d: int = 1) -> tuple[int, ...]:
    return functools.reduce(lambda acc, _: acc + (syr(acc[-1], q, d),), range(steps), (n,))


def min_drop_step(n: int, cap: int = 120) -> int | None:
    def go(k: int, cur: int) -> int | None:
        if k >= 1 and cur < n:
            return k
        if k >= cap:
            return None
        return go(k + 1, syr(cur))

    return go(0, n)


def isolated_cr_drop(r: int, cap: int = 500) -> tuple[int, int, int, int]:
    """
    For x_0 = 2^(r+g0)*(2^q - 1) + (2^r - 1), after r steps c_r = (3^r - 1)/2^b (b = v2(3^r - 1)).
    Return (r, b, j_drop, V_total) where 3^(r + j_drop) < 2^(r + b + V_total).
    """
    t = pow(3, r) - 1
    b = v2(t)
    cr = t >> b

    def go(j: int, cur: int, sum_v: int) -> tuple[int, int, int, int]:
        if pow(3, r + j) < (1 << (r + b + sum_v)):
            return (r, b, j, b + sum_v)
        assert j < cap, f"No drop found within {cap} for r={r}"
        m = 3 * cur + 1
        v = v2(m)
        return go(j + 1, m >> v, sum_v + v)

    return go(0, cr, 0)


def check_bernoulli_cycle_clamp(A: int, S: int, y_vals: tuple[int, ...]) -> None:
    """Verify (2^S - 3^A)*(3*x_min + 1) <= A*2^S on any rational/integer trajectory with y_i >= x_min."""
    x_min = min(y_vals)
    D = (1 << S) - pow(3, A)
    assert D > 0 and A == len(y_vals)
    lhs = D * (3 * x_min + 1)
    rhs = A * (1 << S)
    assert lhs <= rhs
    pade_rhs = A * (K_TIGHT * pow(S, 14) + 1)
    assert 3 * x_min + 1 <= pade_rhs


def raise_err(msg: object) -> None:
    raise AssertionError(msg)


def run_track2_lab() -> None:
    print("=== Track 2 Stage 1 Lab: Single-Minimum (x_min) 2-Cluster Exclusion ===")
    # 1. Verify exact r-step identity for r in 1..12 and g0 > v2(3^r - 1)
    def check_r_block(r: int) -> None:
        b = v2(pow(3, r) - 1)
        assert (1 << b) <= 4 * r
        functools.reduce(
            lambda _, gq: (
                lambda g0, q: (
                    lambda x0, xr, exp_val: (
                        None
                        if (
                            runs_int(x0) == 2
                            and (x0 & 1) == 1
                            and xr == exp_val
                            and (r not in (1, 2, 4, 8) or xr < x0)
                        )
                        else raise_err((r, g0, q, x0, xr))
                    )
                )(
                    two_cluster(r, g0, q),
                    syr_iter_steps(two_cluster(r, g0, q), r)[-1],
                    pow(3, r) * (1 << (g0 - b)) * ((1 << q) - 1) + ((pow(3, r) - 1) >> b),
                )
            )(gq[0], gq[1]),
            tuple(map(lambda k: (b + 1 + (k % 3), 1 + (k // 3)), range(12))),
            None,
        )

    functools.reduce(lambda _, r: check_r_block(r), range(1, 13), None)
    print("Verified exact r-step formula & strict LTE drop for r in {1, 2, 4, 8}, r=1..12!")

    # 2. Verify r = 1 unconditional 1-step drop and LTE-contracting drops
    r1_drops = tuple(
        map(
            lambda gq: syr(two_cluster(1, gq[0], gq[1])) < two_cluster(1, gq[0], gq[1]),
            ((1, 1), (1, 2), (1, 28), (2, 1), (2, 28), (20, 10)),
        )
    )
    assert all(r1_drops)
    # r in {2, 4, 8} critical gap thresholds: (r=2, g0>=2), (r=4, g0>=3), (r=8, g0>=5)
    assert all(map(lambda q: syr_iter_steps(two_cluster(2, 2, q), 2)[-1] < two_cluster(2, 2, q), range(1, 25)))
    assert all(map(lambda q: syr_iter_steps(two_cluster(4, 3, q), 4)[-1] < two_cluster(4, 3, q), range(1, 25)))
    assert all(map(lambda q: syr_iter_steps(two_cluster(8, 5, q), 8)[-1] < two_cluster(8, 5, q), range(1, 25)))

    # 3. Compute G_drop(r) for 1 <= r <= 64
    thresholds = tuple(map(isolated_cr_drop, range(1, 65)))
    max_g_drop = max(map(operator.itemgetter(3), thresholds))
    max_j_drop = max(map(operator.itemgetter(2), thresholds))
    print(f"Isolated c_r thresholds for 1 <= r <= 64: max j_drop={max_j_drop}, max G_drop={max_g_drop}")

    # 4. Pre-Mersenne r=2, g0=1 excursions above 2^28 (2^(q+3) - 5)
    x_29 = two_cluster(2, 1, 26)
    assert x_29 == (1 << 29) - 5 and x_29 > (1 << 28)
    d_29 = min_drop_step(x_29, cap=100)
    assert d_29 is not None and d_29 == 31
    print(f"Pre-Mersenne r=2, g0=1, q=26 (x_min={x_29} > 2^28): drops strictly at step {d_29}")

    # 5. Large > 2^27 witness for r=8, g0=6, q=20
    w_big = two_cluster(8, 6, 20)
    assert w_big > (1 << 27) and runs_int(w_big) == 2
    w_big_8 = syr_iter_steps(w_big, 8)[-1]
    assert w_big_8 < w_big
    print(f"Non-vacuity > 2^27: two_cluster(8, 6, 20) = {w_big} -> step 8 = {w_big_8} < x_min")

    # 6. Bernoulli cycle clamp check on B-40 rational ghost (65, 41)
    # Construct rational ghost balanced word on S=65, A=41: minimal positive vertex > 866
    S_b40, A_b40 = 65, 41
    D_b40 = (1 << S_b40) - pow(3, A_b40)
    assert D_b40 > 0
    # Word with 1 at k iff floor((k+1)*41/65) > floor(k*41/65)
    w_b40 = tuple(map(lambda k: 1 if ((k + 1) * A_b40) // S_b40 > (k * A_b40) // S_b40 else 0, range(S_b40)))

    def sim_wordC(word: tuple[int, ...]) -> int:
        return functools.reduce(lambda acc, b: (2 * acc[0], acc[1] + acc[0] * (pow(3, 1 - b) - 1)) if False else (0, 0), (), (0, 0))[0]

    # Exact wordC recurrence:
    def compute_c_seq(word: tuple[int, ...]) -> tuple[int, ...]:
        def step_c(acc: tuple[int, ...], b: int) -> tuple[int, ...]:
            c_prev = acc[-1]
            c_next = 3 * c_prev + (1 << (len(acc) - 1)) if b == 1 else c_prev
            return acc + (c_next,)

        return functools.reduce(step_c, word, (0,))

    # Wait: wordC(S, w) for step 2^{k} via bit k: wordC_succ: wordC (k+1) w = 3^{w_k}*wordC k w + (if w_k then 2^k else 0)
    def wordC_val(word: tuple[int, ...]) -> int:
        return functools.reduce(
            lambda acc, ib: (3 * acc + (1 << ib[0])) if ib[1] == 1 else acc,
            enumerate(word),
            0,
        )

    rots = tuple(map(lambda r: wordC_val(w_b40[r:] + w_b40[:r]), range(S_b40)))
    odd_numerators = tuple(map(lambda r_c: r_c[1], filter(lambda r_c: w_b40[r_c[0]] == 1, enumerate(rots))))
    x_min_num = min(odd_numerators)
    x_min_rat = Fraction(x_min_num, D_b40)
    assert x_min_rat > 866
    # Verify exact Bernoulli clamp in Fraction: D*(3*x_min + 1) <= A * 2^S
    assert D_b40 * (3 * x_min_rat + 1) <= A_b40 * (1 << S_b40)
    assert 3 * x_min_rat + 1 <= A_b40 * (K_TIGHT * pow(S_b40, 14) + 1)
    print(f"B-40 rational ghost (65,41): x_min={float(x_min_rat):.2f}, Bernoulli + Pade clamp satisfied!")

    # 7. Check 5 kill-switch foils on 2-cluster cycle minima
    assert two_cluster(1, 1, 1) == 5 and syr(5, 3, -1) == 7 and syr(7, 3, -1) == 5
    assert two_cluster(1, 1, 2) == 13 and syr_iter_steps(13, 3, 5, 1)[-1] == 13
    assert two_cluster(1, 3, 1) == 17 and syr_iter_steps(17, 3, 5, 1)[-1] == 17
    assert two_cluster(2, 5, 1) == 131 and syr_iter_steps(131, 15, 3, 13)[-1] == 131
    print("Foils broken: 3n-1(5=C(1,1,1)), 5n+1(13=C(1,1,2), 17=C(1,3,1)), 3n+13(131=C(2,5,1))!")


if __name__ == "__main__":
    print(ast_gate())
    run_track2_lab()
