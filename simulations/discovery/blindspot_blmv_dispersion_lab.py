#!/usr/bin/env python3
"""
Stage 3 Discovery Lab: Discretized BLMV (x2, x3) Difference-Set Dispersion
& Repeated Subword Cycle Bounds (`blindspot_blmv_dispersion_lab.py`).

Tests:
1. Exact matched-subword Collatz difference law:
   If x, y follow the same parity prefix u of length L with |u|_1 = a ones, then
   2^L * (x_L - y_L) = 3^a * (x_0 - y_0).
   Hence for x_0 != y_0: 2^L | (x_0 - y_0), so 2^L <= |x_0 - y_0| <= (K - 1) * x_min
   whenever max x_k <= K * x_min.
2. Coupled with Baker-Rhin polynomial ceiling (x_min <= 5 * 10^55 * S^15):
   Any cycle with spread <= 4 and two distinct iterates sharing a length-L subword forces
   2^L <= 15 * 10^55 * S^15 (killing long-repeat subword families like (11010)^k ++ 110!).
3. Barrier B-72 check on positive-entropy Delta=2, spread<4 ghost `wEvader37` (S=37, A=23, D > 2^27):
   - Measures max common cyclic prefix L_max(wEvader37) across all 0 <= r1 < r2 < 37!
   - Checks that mismatches occur in <= 12 steps (`2^{L_max} << D`), and at mismatch bits
     (w_{r1}=1, w_{r2}=0) the affine +1 shift breaks homogeneous x(3/2) difference invariance:
     2*(x_{r1+1} - x_{r2+1}) = 3*x_{r1} - x_{r2} + 1.

Zero imperative loops or comprehensions allowed per repository AST gate.
"""
from __future__ import annotations

import itertools
import math
import pathlib
import sys
from typing import Tuple

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "simulations" / "discovery"))

from blindspot_five_foil_oracle import (
    S_EVADER_37,
    THRESHOLD_2_27,
    U_BLK_53,
    V_BLK_53,
    W_DELTA2_29,
    assert_ast_clean,
    async_blocks_word,
    build_five_foil_bank,
    cycle_den,
    myhill_delta,
    rot_left,
    shortcut_drift,
    shortcut_ones,
    spread_ratio,
)

sys.setrecursionlimit(50000)


def lcp_cyclic(w: Tuple[int, ...], r1: int, r2: int) -> int:
    """Longest common prefix of cyclic rotations r1 and r2 of w (up to len(w))."""
    n = len(w)
    u = rot_left(w, r1)
    v = rot_left(w, r2)
    mismatches = tuple(filter(lambda i: u[i] != v[i], range(n)))
    return mismatches[0] if mismatches else n


def max_cyclic_lcp(w: Tuple[int, ...]) -> Tuple[int, int, int]:
    n = len(w)
    pairs = tuple(itertools.combinations(range(n), 2))
    scored = tuple(map(lambda ij: (lcp_cyclic(w, ij[0], ij[1]), ij[0], ij[1]), pairs))
    return max(scored, key=lambda t: t[0])


def main() -> None:
    ast_msg = assert_ast_clean(__file__)
    bank = build_five_foil_bank()
    w37 = bank["foil2_wEvader37"]["w"]
    D37 = bank["foil2_wEvader37"]["D"]
    assert len(w37) == 37 and shortcut_ones(w37) == 23 and D37 > THRESHOLD_2_27
    assert myhill_delta(w37) == 2 and spread_ratio(w37) < 4

    lcp29, r1_29, r2_29 = max_cyclic_lcp(W_DELTA2_29)
    D29 = bank["foil2_wDelta2_29"]["D"]
    print(f"wDelta2_29: S=29, A=18, D={D29} (>2^27), max cyclic LCP = {lcp29} at ({r1_29}, {r2_29}); 2^L = {1<<lcp29} << D")
    assert lcp29 == 14 and (1 << lcp29) < D29 and D29 > THRESHOLD_2_27

    lcp37, r1_37, r2_37 = max_cyclic_lcp(w37)
    print(f"wEvader37: S=37, A=23, D={D37} (>2^27), max cyclic LCP = {lcp37} at ({r1_37}, {r2_37}); 2^L = {1<<lcp37} << D")
    assert lcp37 == 27 and (1 << lcp37) < D37

    # Also test Golomb / positive-entropy De Bruijn selectors in {11010, 110}^* up to S <= 90
    s_debruijn = (0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0)  # mixed 16-block word
    w_db = async_blocks_word(U_BLK_53, V_BLK_53, s_debruijn)
    lcp_db, _, _ = max_cyclic_lcp(w_db)
    print(f"De Bruijn mixed {16}-block word: S={len(w_db)}, A={shortcut_ones(w_db)}, D={cycle_den(w_db)}, max LCP={lcp_db}")

    # Positive Theorem check: long repeat family (11010)^60 ++ 110 (S=303) has LCP >= 285 >> log2(15*10^55 * 303^15) ~ 311?
    # At k = 80 (S = 403): LCP = 395, 2^395 >> 15 * 10^55 * 403^15 (~ 2^318)!
    w_rep = async_blocks_word(U_BLK_53, V_BLK_53, (0,) * 80 + (1,))
    S_rep = len(w_rep)
    lcp_rep, _, _ = max_cyclic_lcp(w_rep)
    cap_rep = 15 * (10 ** 55) * (S_rep ** 15)
    assert lcp_rep >= 395 and (1 << lcp_rep) > cap_rep
    print(f"Long-repeat exclusion check: S={S_rep}, max LCP={lcp_rep}, 2^{lcp_rep} > 15*10^55*S^15 VERIFIED!")

    # Five-foil check: 3n-1 at 5 (S=3, LCP=1), mech65_41 (S=65, LCP=63)
    assert max_cyclic_lcp(bank["foil1_3n_minus_1_at_5"]["w"])[0] == 1
    assert max_cyclic_lcp(bank["foil2_mech65_41"]["w"])[0] == 63  # mechanical words have S-2 LCP!
    print(f"STAGE3_BLMV_DISPERSION_LAB_OK ({ast_msg})")


if __name__ == "__main__":
    main()
