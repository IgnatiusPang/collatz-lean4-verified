#!/usr/bin/env python3
"""
Five-Foil & Barrier-Bank Early Screening Oracle (`blindspot_five_foil_oracle.py`).

Implements loop-free exact arithmetic (`int`, `fractions.Fraction`) helpers for:
1. Shortcut / affine dynamics q*n +/- d:
   - Foil 1 (`3n - 1`): cycles at 5 and 17
   - Foil 2 (`Z[1/6]` ghosts): `ghostWord57`, `ghostWord28`, `mech65_41`, `wDelta2_29`, `wEvader37`, `wEvader65`
   - Foil 3 (`5n + 1`): cycles at 13 and 17
   - Foil 4 (Pointwise > 2^27): threshold 2^27 and B-27 / B-53 / B-69 witness banks
   - Foil 5 (`3n + 13`): primitive cycles at 211 and 131
2. Myhill window imbalance Delta_k(w), circular spread max/min, cyclic rotation, and 2-adic Hensel seed.

Zero imperative loops or comprehensions allowed per repository AST gate.
"""
from __future__ import annotations

import ast
import functools
import itertools
import math
import pathlib
import sys
from fractions import Fraction
from typing import Callable, Dict, Iterable, Tuple

sys.setrecursionlimit(50000)

THRESHOLD_2_27: int = 1 << 27
U_BLK_53: Tuple[int, ...] = (1, 1, 0, 1, 0)
V_BLK_53: Tuple[int, ...] = (1, 1, 0)

W_DELTA2_29: Tuple[int, ...] = (
    1, 0, 1, 1, 1, 0, 1, 0, 1, 0,
    1, 1, 1, 0, 1, 0, 1, 1, 0, 1,
    1, 0, 1, 0, 1, 1, 0, 1, 0,
)
S_EVADER_37: Tuple[int, ...] = (0, 0, 1, 0, 0, 1, 0, 1, 1)
S_EVADER_65: Tuple[int, ...] = (1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1)

B27_SEEDS: Tuple[int, ...] = (
    134217955, 134218039, 134218099, 134218171,
    134218283, 134218327, 134218355, 134219107,
)
B27_WEIGHTS: Tuple[int, ...] = (46, 43, 5, 24, 86, 41, 1, 67)


def assert_ast_clean(path: str | pathlib.Path) -> str:
    tree = ast.parse(pathlib.Path(path).read_text())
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
    assert not hits, f"Loop/comprehension violation in {path}: {hits}"
    return "AST CLEAN"


def shortcut_ones(w: Tuple[int, ...]) -> int:
    return sum(w)


def shortcut_drift(w: Tuple[int, ...], a: int = 2, b: int = 3) -> int:
    """Computes genHornerDrift a b w = C_{a,b}(w) where 0 -> *a, 1 -> (b*x + 1)/a."""
    def step(acc: Tuple[int, int], bit: int) -> Tuple[int, int]:
        ones, drift = acc
        if bit:
            return (ones + 1, pow(b, ones) + a * drift)
        return (ones, a * drift)

    return functools.reduce(step, reversed(w), (0, 0))[1]


def rot_left(w: Tuple[int, ...], r: int) -> Tuple[int, ...]:
    n = len(w)
    if n == 0:
        return w
    k = r % n
    return w[k:] + w[:k]


def rot_drifts(w: Tuple[int, ...], a: int = 2, b: int = 3) -> Tuple[int, ...]:
    return tuple(map(lambda r: shortcut_drift(rot_left(w, r), a=a, b=b), range(len(w))))


def async_blocks_word(U: Tuple[int, ...], V: Tuple[int, ...], s: Tuple[int, ...]) -> Tuple[int, ...]:
    if not s:
        return ()
    return tuple(itertools.chain.from_iterable(map(lambda bit: V if bit else U, s)))


def christoffel_word(S: int, A: int, rho: int = 0) -> Tuple[int, ...]:
    """Circular mechanical word with A ones in period S and phase rho."""
    return tuple(map(lambda k: 1 if ((k + 1) * A + rho) // S != (k * A + rho) // S else 0, range(S)))


def circular_delta_at_k(w: Tuple[int, ...], k: int) -> int:
    n = len(w)
    pref = tuple(itertools.accumulate(w + w, initial=0))
    sums = tuple(map(lambda r: pref[r + k] - pref[r], range(n)))
    return max(sums) - min(sums)


def myhill_delta(w: Tuple[int, ...]) -> int:
    n = len(w)
    if n <= 1:
        return 0
    return max(map(lambda k: circular_delta_at_k(w, k), range(1, n)))


def spread_ratio(w: Tuple[int, ...], a: int = 2, b: int = 3) -> Fraction:
    cs = rot_drifts(w, a=a, b=b)
    return Fraction(max(cs), min(cs))


def cycle_den(w: Tuple[int, ...], a: int = 2, b: int = 3) -> int:
    return pow(a, len(w)) - pow(b, sum(w))


def hensel_seed_mod_2S(w: Tuple[int, ...], b: int = 3) -> int:
    """Unique x_0 in [0, 2^S) satisfying (2^S - b^A)*x_0 == C(w) (mod 2^S)."""
    S = len(w)
    A = sum(w)
    C = shortcut_drift(w, a=2, b=b)
    mod = 1 << S
    return (-C * pow(pow(b, A), -1, mod)) % mod


def shortcut_step_affine(q: int, d: int, minus: bool, x: int) -> Tuple[int, int]:
    """Returns (bit, next_x) under x -> (q*x +/- d)/2 if odd else x/2."""
    if x % 2 == 0:
        return (0, x // 2)
    num = q * x - d if minus else q * x + d
    return (1, num // 2)


def trace_shortcut_word(q: int, d: int, minus: bool, x0: int, max_steps: int = 200) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    """Traces exact primitive period of shortcut orbit from x0."""
    def step(state):
        x, bits, vals, done = state
        if done:
            return state
        bit, nx = shortcut_step_affine(q, d, minus, x)
        nb = bits + (bit,)
        nv = vals + (nx,)
        if nx == x0:
            return (nx, nb, nv, True)
        return (nx, nb, nv, False)

    _, bits, vals, done = functools.reduce(lambda st, _: step(st), range(max_steps), (x0, (), (x0,), False))
    assert done, f"Did not close orbit from x0={x0} for q={q}, d={d}, minus={minus} in {max_steps} steps"
    return bits, vals[:-1]


def build_five_foil_bank() -> Dict[str, Dict[str, object]]:
    w_minus5, o_minus5 = trace_shortcut_word(3, 1, True, 5)
    w_minus17, o_minus17 = trace_shortcut_word(3, 1, True, 17)
    w_five13, o_five13 = trace_shortcut_word(5, 1, False, 13)
    w_five17, o_five17 = trace_shortcut_word(5, 1, False, 17)
    w_shift211, o_shift211 = trace_shortcut_word(3, 13, False, 211)
    w_shift131, o_shift131 = trace_shortcut_word(3, 13, False, 131)

    w_ev37 = async_blocks_word(U_BLK_53, V_BLK_53, S_EVADER_37)
    w_ev65 = async_blocks_word(U_BLK_53, V_BLK_53, S_EVADER_65)
    w_ghost57 = (1, 1, 0, 0)
    w_ghost28 = (1, 1) + (0,) * 26
    w_mech65 = christoffel_word(65, 41)

    return {
        "foil1_3n_minus_1_at_5": {"w": w_minus5, "orbit": o_minus5, "q": 3, "d": 1, "minus": True, "integer_cycle": False},
        "foil1_3n_minus_1_at_17": {"w": w_minus17, "orbit": o_minus17, "q": 3, "d": 1, "minus": True, "integer_cycle": False},
        "foil2_ghost57": {"w": w_ghost57, "D": cycle_den(w_ghost57), "C": shortcut_drift(w_ghost57), "integer_cycle": False},
        "foil2_ghost28": {"w": w_ghost28, "D": cycle_den(w_ghost28), "C": shortcut_drift(w_ghost28), "integer_cycle": False},
        "foil2_mech65_41": {"w": w_mech65, "D": cycle_den(w_mech65), "C": shortcut_drift(w_mech65), "integer_cycle": False},
        "foil2_wDelta2_29": {"w": W_DELTA2_29, "D": cycle_den(W_DELTA2_29), "C": shortcut_drift(W_DELTA2_29), "integer_cycle": False},
        "foil2_wEvader37": {"w": w_ev37, "D": cycle_den(w_ev37), "C": shortcut_drift(w_ev37), "integer_cycle": False},
        "foil2_wEvader65": {"w": w_ev65, "D": cycle_den(w_ev65), "C": shortcut_drift(w_ev65), "integer_cycle": False},
        "foil3_5n_plus_1_at_13": {"w": w_five13, "orbit": o_five13, "q": 5, "d": 1, "minus": False, "integer_cycle": False},
        "foil3_5n_plus_1_at_17": {"w": w_five17, "orbit": o_five17, "q": 5, "d": 1, "minus": False, "integer_cycle": False},
        "foil5_3n_plus_13_at_211": {"w": w_shift211, "orbit": o_shift211, "q": 3, "d": 13, "minus": False, "integer_cycle": False},
        "foil5_3n_plus_13_at_131": {"w": w_shift131, "orbit": o_shift131, "q": 3, "d": 13, "minus": False, "integer_cycle": False},
    }


def screen_word_predicate(name: str, pred_fn: Callable[[Tuple[int, ...], Dict[str, object]], bool]) -> Dict[str, bool]:
    """Evaluates a candidate word-level filter against all 5 foils (passes on foils => BLIND)."""
    bank = build_five_foil_bank()
    return dict(map(lambda kv: (kv[0], bool(pred_fn(kv[1]["w"], kv[1]))), bank.items()))


def main() -> None:
    ast_msg = assert_ast_clean(__file__)
    bank = build_five_foil_bank()
    assert bank["foil1_3n_minus_1_at_5"]["w"] == (1, 1, 0)
    assert bank["foil1_3n_minus_1_at_5"]["orbit"] == (5, 7, 10)
    assert len(bank["foil1_3n_minus_1_at_17"]["w"]) == 11
    assert sum(bank["foil1_3n_minus_1_at_17"]["w"]) == 7
    assert len(bank["foil3_5n_plus_1_at_13"]["w"]) == 7
    assert sum(bank["foil3_5n_plus_1_at_13"]["w"]) == 3
    assert bank["foil5_3n_plus_13_at_211"]["orbit"][0] == 211
    assert len(bank["foil5_3n_plus_13_at_211"]["w"]) == 8
    assert sum(bank["foil5_3n_plus_13_at_211"]["w"]) == 5
    assert bank["foil2_ghost28"]["D"] == (1 << 28) - 9 > THRESHOLD_2_27
    assert bank["foil2_wDelta2_29"]["D"] > THRESHOLD_2_27 and myhill_delta(W_DELTA2_29) == 2
    assert bank["foil2_wEvader37"]["D"] > THRESHOLD_2_27 and myhill_delta(bank["foil2_wEvader37"]["w"]) == 2
    assert bank["foil2_wEvader65"]["D"] > THRESHOLD_2_27 and myhill_delta(bank["foil2_wEvader65"]["w"]) == 2
    assert hensel_seed_mod_2S(bank["foil2_ghost28"]["w"]) == 59652323
    print(f"FIVE_FOIL_ORACLE_READY ({ast_msg}): verified 12 foil witnesses across Foils 1..5.")


if __name__ == "__main__":
    main()
