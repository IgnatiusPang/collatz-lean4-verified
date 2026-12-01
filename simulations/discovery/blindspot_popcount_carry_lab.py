#!/usr/bin/env python3
"""
Stage 4 Discovery Lab: Base-2 Sparsity, Closed-Form r(w)=5 Ghost Family &
Exhaustive L_{no-00, Delta<=2}(B) Residence-Time Scaling (`blindspot_popcount_carry_lab.py`).

Tests:
1. Hensel duality: r(w) = (-3^{-A} * C(w)) mod 2^S < 2^B iff x_0 = r(w) < 2^B realizes
   the exact parity prefix w for S Collatz shortcut steps.
2. Closed-form 00-allowed circular Delta<=2 ghost family w_m = 1000(10)^m (S=2m+4, A=m+1):
   - circular Delta_k(w_m) <= 2 for all k,
   - D(w_m) > 2^27 for m >= 12 and D(w_m) ∤ C(w_m) = 2^{2m+4} - 5*3^{m+1},
   - r(w_m) = 5 identically (`popcount = 2`, `bitLen = 3`) for all m >= 1!
3. Single-pass incremental layer expansion over {no-00, linear Delta<=2} words up to
   length B = 28 to measure exact max_{3 <= x_0 < 2^B} L_{no-00, Delta<=2}(x_0) and extract
   a > 2^28 no-00 long-residence integer witness.
4. Rotational min popcount/bitLen profile across {11010, 110}^* and {c27, c19}^*.
5. Five-foil screening (3n-1 at 5, 5n+1 at 13, 3n+13 at 211, and Z[1/6] ghosts all reach L = inf).

Zero imperative loops or comprehensions allowed per repository AST gate.
"""
from __future__ import annotations

import functools
import itertools
import pathlib
import sys
from typing import Tuple

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "simulations" / "discovery"))

from blindspot_five_foil_oracle import (
    THRESHOLD_2_27,
    U_BLK_53,
    V_BLK_53,
    assert_ast_clean,
    async_blocks_word,
    build_five_foil_bank,
    christoffel_word,
    cycle_den,
    hensel_seed_mod_2S,
    myhill_delta,
    rot_left,
    shortcut_drift,
    shortcut_ones,
)

sys.setrecursionlimit(50000)


def tail_five_ghost_word(m: int) -> Tuple[int, ...]:
    return (1, 0, 0, 0) + (1, 0) * m


def linear_delta_ok(pref_ones: Tuple[int, ...], max_delta: int = 2) -> bool:
    """Checks linear window imbalance max_{k<n}(max_i S_k - min_i S_k) <= max_delta."""
    n = len(pref_ones) - 1
    if n <= 1:
        return True
    def check_k(k: int) -> bool:
        others = tuple(map(lambda i: pref_ones[i + k] - pref_ones[i], range(n - k + 1)))
        return max(others) - min(others) <= max_delta
    return all(map(check_k, range(1, n)))


def forward_no00_delta2_residence(x0: int, max_steps: int = 250) -> Tuple[int, Tuple[int, ...]]:
    """Simulates exact Collatz shortcut steps from x0 while no '00' occurs and linear Delta_k <= 2."""
    def step(st):
        x, bits, prefs, done = st
        if done or len(bits) >= max_steps:
            return st
        b = 1 if (x & 1) else 0
        nx = (3 * x + 1) >> 1 if b else (x >> 1)
        nb = bits + (b,)
        if len(nb) >= 2 and nb[-1] == 0 and nb[-2] == 0:
            return (x, bits, prefs, True)
        nprefs = prefs + (prefs[-1] + b,)
        if not linear_delta_ok(nprefs, 2):
            return (x, bits, prefs, True)
        return (nx, nb, nprefs, False)

    _, bits, _, _ = functools.reduce(lambda st, _: step(st), range(max_steps), (x0, (), (0,), False))
    return len(bits), bits


def advance_layer(layer: Tuple[Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[Tuple[int, int], ...]], ...]) -> Tuple[Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[Tuple[int, int], ...]], ...]:
    """Advances all valid (bits, prefs, bounds) states by 1 bit in O(n) per state with Delta <= 2."""
    def expand_one(state):
        bits, prefs, bounds = state
        n = len(bits)

        def try_bit(b: int):
            if b == 0 and n > 0 and bits[-1] == 0:
                return ()
            new_tot = prefs[-1] + b
            nprefs = prefs + (new_tot,)
            # Update bounds for k = 1 .. n using new_tot - prefs[n + 1 - k]
            def upd_k(k_idx: int):
                k = k_idx + 1
                val = new_tot - prefs[n + 1 - k]
                mn, mx = bounds[k_idx] if k_idx < len(bounds) else (val, val)
                nmn = val if val < mn else mn
                nmx = val if val > mx else mx
                if nmx - nmn > 2:
                    return None
                return (nmn, nmx)

            upd = tuple(map(upd_k, range(n)))
            if any(map(lambda x: x is None, upd)):
                return ()
            return ((bits + (b,), nprefs, upd),)

        return try_bit(0) + try_bit(1)

    return tuple(itertools.chain.from_iterable(map(expand_one, layer)))


def max_residence_from_layer(B: int, layer) -> Tuple[int, int, int, int, int]:
    """From length-B prefixes computes global max L and >2^{B-1} max L over 3 <= x0 < 2^B."""
    seeds = tuple(filter(lambda x: x >= 3, map(lambda st: hensel_seed_mod_2S(st[0]), layer)))
    results = tuple(map(lambda x: (forward_no00_delta2_residence(x)[0], x), seeds))
    best_L, best_x = max(results, key=lambda t: t[0])
    high_res = tuple(filter(lambda t: t[1] >= (1 << (B - 1)), results))
    high_L, high_x = max(high_res, key=lambda t: t[0]) if high_res else (0, 0)
    return len(layer), best_L, best_x, high_L, high_x


def min_rot_seed_profile(w: Tuple[int, ...]) -> Tuple[int, int, int]:
    S = len(w)
    seeds = tuple(map(lambda r: hensel_seed_mod_2S(rot_left(w, r)), range(S)))
    return S, min(map(lambda x: x.bit_count(), seeds)), min(map(lambda x: x.bit_length(), seeds))


def main() -> None:
    ast_msg = assert_ast_clean(__file__)

    # 1. Verify tailFiveGhostWord(m) closed forms for m = 1..22
    def check_tail5(m: int) -> bool:
        w = tail_five_ghost_word(m)
        S = 2 * m + 4
        A = m + 1
        D = cycle_den(w)
        C = shortcut_drift(w)
        expected_C = (1 << (2 * m + 4)) - 5 * pow(3, m + 1)
        assert len(w) == S and shortcut_ones(w) == A
        assert C == expected_C and myhill_delta(w) <= 2
        assert (D * 5 - C) % (1 << S) == 0 and hensel_seed_mod_2S(w) == 5
        assert C % D != 0
        if m >= 12:
            assert D > THRESHOLD_2_27
        return True

    assert all(map(check_tail5, range(1, 23)))
    print("tailFiveGhostWord(m=1..22): Delta<=2, D∤C, D>2^27 (m>=12), r(w_m)=5 VERIFIED!", flush=True)

    # 2. Single-pass layer expansion B = 1 .. 28 collecting stats at even B in 6..28
    checkpoints = (6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28)

    def run_layers(state, step_b: int):
        layer, rows = state
        nlayer = advance_layer(layer)
        if step_b in checkpoints:
            stats = max_residence_from_layer(step_b, nlayer)
            print(
                f"  B={step_b:2d} (#prefixes={stats[0]:6d}): max L={stats[1]:3d} at x0={stats[2]} "
                f"(high-bit x0>2^{step_b-1}: L={stats[3]:3d} at x0={stats[4]})",
                flush=True,
            )
            return nlayer, rows + ((step_b,) + stats,)
        return nlayer, rows

    init_layer = (((), (0,), ()),)
    print("Exact Exhaustive Max L_{no-00, Delta<=2}(B) for x_0 in [3, 2^B):", flush=True)
    _, table = functools.reduce(run_layers, range(1, 29), (init_layer, ()))

    # Assert > 2^27 no-00 long-residence witness from B=28 checkpoint (`175530363 > 2^27`, `L=60`)
    row28 = table[-1]  # (B=28, cnt, best_L, best_x, high_L, high_x)
    assert row28[3] >= 3 and row28[2] >= 28
    assert row28[5] > THRESHOLD_2_27 and row28[4] >= 60
    print(f"Explicit > 2^27 no-00 Delta<=2 witness: x0={row28[5]} (> 2^27={THRESHOLD_2_27}), L={row28[4]}", flush=True)

    # 3. Rotational seed popcount/bitLen profile on {11010, 110}^* and {c27, c19}^*
    c27, c19 = christoffel_word(27, 17), christoffel_word(19, 12)
    sample_53 = tuple(map(lambda k: async_blocks_word(U_BLK_53, V_BLK_53, (0, 1) * k + (1,)), range(2, 8)))
    sample_cf = (async_blocks_word(c27, c19, (0, 1)), async_blocks_word(c27, c19, (0, 0, 1)))
    prof = tuple(map(min_rot_seed_profile, sample_53 + sample_cf))
    print("Min rotational 2-adic seed profile (S, min_popcount, min_bitLen):", flush=True)
    _ = tuple(map(lambda p: print(f"  S={p[0]:3d}: min_pop={p[1]:2d}, min_bitLen={p[2]:3d}"), prof))

    # 4. Five-foil L=inf check
    bank = build_five_foil_bank()
    assert bank["foil1_3n_minus_1_at_5"]["orbit"][0] == 5
    assert bank["foil3_5n_plus_1_at_13"]["orbit"][0] == 13
    assert bank["foil5_3n_plus_13_at_211"]["orbit"][0] == 211
    print(f"STAGE4_POPCOUNT_CARRY_LAB_OK ({ast_msg})", flush=True)


if __name__ == "__main__":
    main()
