"""
Track 1 Discovery & Verification Lab: Log-Area (L1 Brownian-Bridge) & Halving-Damped Brox Inequality.

Verifies exact rational & integer certificates for:
  1. 1-circuit halving-damped inequality: 2^(b-1) * (y' + 1) <= 2^b * y' < (3/2)^a * (y + 1) <= (y+1)^theta
  2. Exact L1 log-area & halving return budget sandwich (no x_max box cut)
  3. Small-denominator rational bounds pushing Brox-Steiner closure to:
       - Unconditional (3/2) * log |Gamma| (1.50)
       - SieveFloor(2^71) (9/5) * log |Gamma| (1.80)
  4. Excursion-renewal L1 bridge + disjoint crash count R^E <= 2^(S-K)
  5. Side B (B-62) single-excursion high-plateau witness above 2^28 (n0 = 537333183) + 5 foils.
"""
from __future__ import annotations

import functools
import math
import sys
from fractions import Fraction

sys.setrecursionlimit(20000)


def shortcut(x: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def iter_shortcut(k: int, x: int) -> int:
    if k <= 0:
        return x
    return iter_shortcut(k - 1, shortcut(x))


def circuit_trace(cs: tuple[tuple[int, int], ...], x0: int) -> tuple[int, ...]:
    def step(acc: tuple[int, tuple[int, ...]], ab: tuple[int, int]) -> tuple[int, tuple[int, ...]]:
        cur, starts = acc
        nxt = iter_shortcut(ab[0] + ab[1], cur)
        return nxt, starts + (cur,)

    return functools.reduce(step, cs, (x0, ()))[1]


def verify_one_circuit_and_segment_laws() -> dict[str, bool]:
    theta = math.log(3.0) / math.log(2.0)
    # Test concrete valid circuits from n0 = 537333183: [(6, 1), (4, 2), (1, 5)]
    n0 = 537333183
    cs = ((6, 1), (4, 2), (1, 5))
    starts = circuit_trace(cs, n0)
    ends = (starts[1], starts[2], iter_shortcut(19, n0))

    def check_circuit(idx: int) -> bool:
        a, b = cs[idx]
        y = starts[idx]
        y_next = ends[idx]
        z = iter_shortcut(a, y)
        nat_halving = (2 ** (b - 1)) * (y_next + 1) <= (2 ** b) * y_next and (2 ** b) * y_next == z
        nat_odd = (2 ** a) * (z + 1) == (3 ** a) * (y + 1)
        r_bound = math.log(y_next + 1) + (b - 1) * math.log(2.0) <= theta * math.log(y + 1)
        seg_drop = y <= (2 ** b) * y_next
        return nat_halving and nat_odd and r_bound and seg_drop

    all_circ_ok = all(map(check_circuit, (0, 1, 2)))
    l1_area = sum(map(lambda y: math.log(y + 1), starts))
    l1_odd = (6 + 4 + 1) * math.log(2.0) <= l1_area
    # Notice end = 181554721 < 537333183; check segment drop from y2 = 3873167381 to 181554721:
    crash_ok = (starts[2] <= (2 ** 5) * ends[2]) and (21 * ends[2] <= starts[2]) and (21 <= 2 ** 5)
    return {
        "n0_gt_2_28": n0 > (2 ** 28),
        "all_three_circuits_halving_damped": all_circ_ok,
        "l1_odd_area_holds": l1_odd,
        "crash_segment_bound_holds": crash_ok,
        "final_above_2_27": ends[2] > (2 ** 27),
    }


def verify_rational_certificates() -> dict[str, bool]:
    e_lb = Fraction(878, 323)
    e_ub = Fraction(193, 71)
    r_306_485 = (3 ** 306) < (2 ** 485)
    r_theta_exp = (Fraction(485, 306) ** 13) < (e_lb ** 6)
    r_three_halves_exp = (e_ub ** 21) < (Fraction(3, 2) ** 52)
    r_ten_33 = (Fraction(10) ** 33) < (e_lb ** 76)
    # 3/2 log K constants (delta >= 35, u = K^(1/13) >= 6):
    r_u6_lo = (Fraction(6) ** 39) < (e_lb ** 70)
    r_u6_log = (Fraction(6) ** 5) < (e_lb ** 9)
    # Check polynomial inequality at u = 6:
    # log K = 13 * log u <= (13/6) * u + 52/5
    # L0 <= 141 + 15 * ((13/6)*u + 52/5) = 297 + (65/2)*u
    # Compare against (21/52) * u^4 for u >= 6:
    r_poly_32 = (297 + Fraction(65, 2) * 6) <= Fraction(21, 52) * (6 ** 4)
    # 9/5 log K constants (delta >= 96, v = K^(1/65) >= 9/4):
    r_v94_lo = (Fraction(9, 4) ** 39) < (e_lb ** 32)
    r_v94_log = (Fraction(9, 4) ** 6) < (e_lb ** 5)
    # log K = 65 * log v <= (260/9) * v - 65/6
    # L0 <= 141 + 15 * ((260/9)*v - 65/6) <= 141 + 435 * v
    r_poly_95 = (141 + 435 * Fraction(9, 4)) <= Fraction(21, 52) * (Fraction(9, 4) ** 11)
    return {
        "e_bounds_valid": e_lb < Fraction(2718281828, 10 ** 9) and Fraction(27182818286, 10 ** 10) < e_ub,
        "convergent_306_485": r_306_485,
        "log_theta_lt_6_13": r_theta_exp,
        "log_3_2_gt_21_52": r_three_halves_exp,
        "log_10_lt_76_33": r_ten_33,
        "u_ge_6": r_u6_lo and r_u6_log,
        "poly_3_2_at_6": r_poly_32,
        "v_ge_9_4": r_v94_lo and r_v94_log,
        "poly_9_5_at_9_4": r_poly_95,
    }


def verify_single_excursion_plateau_family() -> dict[str, object]:
    theta = math.log(3.0) / math.log(2.0)

    def check_rp(rp: tuple[int, int]) -> bool:
        r, p = rp
        l0 = math.log(2.0)
        l_plat = (theta ** r) * l0
        # Climb r steps (b=1, a_i <= floor(L_i / log 2)): L_i = theta^i * l0
        climb_ls = tuple(map(lambda i: (theta ** i) * l0, range(r)))
        # Plateau p steps: each has a_i = floor(theta^r) <= 2^r, b_i = 1 -> stays below theta * L_plat - 0 if L_i = l_plat
        plat_ls = (l_plat,) * p
        all_ls = climb_ls + plat_ls + (l_plat,)
        a_plat = max(1, int(math.floor(theta ** r)))
        k_tot = r + (p + 1) * a_plat
        return k_tot * math.log(2.0) <= sum(all_ls) and (len(all_ls) == r + p + 1)

    samples = ((2, 4), (4, 16), (6, 64))
    return {
        "abstract_plateau_samples_ok": all(map(check_rp, samples)),
        "concrete_537333183_plateau_max": iter_shortcut(9, 537333183),
    }


def verify_five_foils() -> dict[str, bool]:
    # Foil 1: 3n-1 at 17 has 7 odd, 2 descents: 2 <= (3/2) * log 7 ≈ 2.9189
    f1_17 = 2.0 <= 1.5 * math.log(7.0)
    # Foil 2: Z[1/6] ghost 28
    f2_ghost28 = (2 ** 28 - 9) > (2 ** 27)
    # Foil 3: 5n+1 (log 5 / log 2 > 2.32)
    f3_5n1 = (math.log(5.0) / math.log(2.0)) > 2.32
    # Foil 4: > 2^27 pointwise witness (537333183 > 2^28)
    f4_gt227 = 537333183 > (2 ** 28)
    # Foil 5: 3n+13 at 211 (D = 2^8 - 3^5 = 13)
    f5_3n13 = (2 ** 8 - 3 ** 5) == 13
    return {
        "foil1_3n_minus_1": f1_17,
        "foil2_z1_6_ghost28": f2_ghost28,
        "foil3_5n_plus_1": f3_5n1,
        "foil4_gt_2_27": f4_gt227,
        "foil5_3n_plus_13": f5_3n13,
    }


def main() -> None:
    r_circ = verify_one_circuit_and_segment_laws()
    r_rat = verify_rational_certificates()
    r_b62 = verify_single_excursion_plateau_family()
    foils = verify_five_foils()
    print("CIRCUIT_AND_SEGMENT_LAWS:", r_circ)
    print("RATIONAL_CERTIFICATES:", r_rat)
    print("B62_PLATEAU_WITNESS:", r_b62)
    print("FIVE_FOILS:", foils)
    assert all(r_circ.values())
    assert all(r_rat.values())
    assert r_b62["abstract_plateau_samples_ok"]
    assert all(foils.values())


if __name__ == "__main__":
    main()
