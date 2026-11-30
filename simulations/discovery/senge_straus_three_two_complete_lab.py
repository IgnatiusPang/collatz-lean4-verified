#!/usr/bin/env python3
"""
Loop-free functional discovery & verification lab for Track C:
Senge-Straus (3, 2) Complete 43-Case Closure (2^a + 2^b + 2^c = 3^x + 3^y).

Follows the 3-stage pipeline:
  Stage 0: SL2(Z) homogeneous CF cutoff via (q31, p31), (q32, p32) -> d <= 54 or e <= 34.
  Stage 1: Pure-integer 3-adic (mod 3^40) & 2-adic (mod 2^64) Hensel lifting -> y <= 39 or b <= 65.
  Stage 2: 2^140-scaled Taylor log + Baker-Davenport 1-step reduction across 43 cases -> x < 350.

Zero imperative loops (for/while) or comprehensions allowed per AST check.
"""
from __future__ import annotations

from functools import reduce
from typing import List, Tuple

SCALE = 1 << 140
P31, Q31 = 483615324366283, 766512153894657
P32, Q32 = 5750934602875680, 9115015689657667
A_CAP = 4 * 10**15

Q_B1 = 206745572560704147
P_B1 = 130441933147714940

Q_B2_LIST: Tuple[Tuple[int, int], ...] = (
    (130441933147714940, 206745572560704147),
    (267118416222671843, 423372672964960618),
)


def taylor_succ_div_bounds(k_val: int, n_terms: int) -> Tuple[int, int]:
    """Return exact 2^140-scaled integer [lo, hi] interval for log((k_val + 1) / k_val)."""
    kp1 = k_val + 1

    def step(state: Tuple[int, int, int, int], i: int) -> Tuple[int, int, int, int]:
        idx, kp1_pow, lo, hi = state
        den = (idx + 1) * kp1_pow
        next_lo = lo + (SCALE // den)
        next_hi = hi + ((SCALE + den - 1) // den)
        return (idx + 1, kp1_pow * kp1, next_lo, next_hi)

    _, _, lo_sum, hi_sum = reduce(step, range(n_terms), (0, kp1, 0, 0))
    den_rem = k_val * (kp1 ** n_terms)
    rem_hi = (SCALE + den_rem - 1) // den_rem
    return (max(0, lo_sum - rem_hi), hi_sum + rem_hi)


def build_log2_log3() -> Tuple[Tuple[int, int], Tuple[int, int]]:
    l32_lo, l32_hi = taylor_succ_div_bounds(2, 95)
    l43_lo, l43_hi = taylor_succ_div_bounds(3, 75)
    l2 = (l32_lo + l43_lo, l32_hi + l43_hi)
    l3 = (l2[0] + l32_lo, l2[1] + l32_hi)
    return l2, l3


def dlog2_mod_3pow(target: int, k_exp: int = 40) -> int:
    init_u = 0 if target % 3 == 1 else 1

    def lift(state: Tuple[int, int, int], _step: int) -> Tuple[int, int, int]:
        u, mod, ord_cur = state
        next_mod = mod * 3
        cands = (u, u + ord_cur, u + 2 * ord_cur)
        hits = tuple(filter(lambda c: pow(2, c, next_mod) == target % next_mod, cands))
        return (hits[0], next_mod, ord_cur * 3)

    u_final, _, _ = reduce(lift, range(1, k_exp), (init_u, 3, 2))
    return u_final


def dlog3_mod_2pow(target: int, k_exp: int = 64) -> int | None:
    if target % 8 not in (1, 3):
        return None
    init_u = 0 if target % 8 == 1 else 1

    def lift(u: int, step: int) -> int:
        next_mod = 1 << (step + 1)
        ord_cur = 1 << (step - 2)
        if pow(3, u, next_mod) == target % next_mod:
            return u
        return u + ord_cur

    return reduce(lift, range(3, k_exp), init_u)


def abs_int(z: int) -> int:
    return -z if z < 0 else z


def max_int(a: int, b: int) -> int:
    return a if a >= b else b


def min_int(a: int, b: int) -> int:
    return a if a <= b else b


BRANCH1_CERTS: Tuple[Tuple[int, int, int, int], ...] = (
    (2, 75, 2396200584760769128, 302876789327098431),
    (4, 38, 544933801423996752, 533176554682145738),
    (6, 25, 5427874359607254818, 785569299658007890),
    (8, 19, 3594387033032728906, 1044269142251653402),
    (10, 15, 7194403686852652104, 1304603019075995099),
    (12, 13, 4336342365184433084, 1565349136483920837),
    (14, 12, 6534581847344215810, 1826198549797212651),
    (16, 12, 3069592044849127068, 2087073801861460445),
    (18, 12, 5896292577287132798, 2347955514537481961),
    (20, 12, 7401670199940769600, 2608838842424208793),
    (22, 12, 6433585463459660592, 2869722574117222224),
    (24, 12, 1385260441893714452, 3130606406762032949),
    (26, 12, 7712667741116186974, 3391490264644807100),
    (28, 12, 3548875813772176296, 3652374128837072989),
    (30, 12, 40558296816890732, 3913257994606711867),
    (32, 12, 6023048880890637844, 4174141860770693997),
    (34, 12, 1869830210447235690, 4435025727033261939),
    (36, 12, 318303293909989598, 4695909593320476335),
    (38, 12, 740380704198412954, 4956793459613852344),
    (40, 12, 5453329857126643884, 5217677325908768756),
    (42, 12, 5841854231629352036, 5478561192204070269),
    (44, 12, 7514166330870777622, 5739445058499468057),
    (46, 12, 1183242384820242468, 6000328924794889914),
    (48, 12, 6352873225180264910, 6261212791090317789),
    (50, 12, 5489826738451814644, 6522096657385747167),
    (52, 12, 7123130242135855944, 6782980523681176922),
    (54, 12, 5628153828859918928, 7043864389976606770),
)

BRANCH2_CERTS: Tuple[Tuple[int, int, int, int, int, int], ...] = (
    (2, 1, 50, 0, 0, 433318722474813371),
    (3, 2, 34, 0, 1, 1284133033000293250),
    (4, 1, 25, 2452871588858389782, 0, 829291373569513177),
    (5, 2, 20, 0, 0, 1034500709598464785),
    (6, 1, 17, 0, 0, 1240731403780324697),
    (7, 2, 15, 230013111287384775, 0, 1447305036694462041),
    (8, 1, 13, 2529919585313630300, 0, 1653993261112081463),
    (9, 2, 12, 25225396759155650, 0, 1860719713740833559),
    (10, 1, 10, 0, 0, 2067458912559176216),
    (11, 2, 10, 0, 0, 2274202360491120639),
    (12, 1, 9, 4015212628482196946, 0, 2480947224836907753),
    (13, 2, 8, 0, 0, 2687692561325380609),
    (14, 1, 8, 0, 0, 2894438055195275184),
    (15, 2, 8, 2264646080377279773, 0, 3101183601525702161),
    (16, 1, 8, 2620651866955571576, 0, 3307929165342979772),
    (17, 2, 8, 3972714985723436308, 1, 7197335443388455692),
    (18, 1, 8, 0, 0, 3721420306578420587),
    (19, 2, 8, 0, 0, 3928165878815294107),
    (20, 1, 8, 4143450539943774030, 0, 4134911451268054711),
    (21, 2, 8, 0, 0, 4341657023792777677),
    (22, 1, 8, 0, 0, 4548402596341488097),
    (23, 2, 8, 3648653476017518595, 0, 4755148168898194335),
    (24, 1, 8, 3386983731016559444, 0, 4961893741457565846),
    (25, 2, 8, 467418260091988726, 0, 5168639314017825781),
    (26, 1, 8, 0, 0, 5375384886578381857),
    (27, 2, 8, 0, 0, 5582130459139036647),
    (28, 1, 8, 3065743872075868554, 0, 5788876031699724342),
    (29, 2, 8, 0, 0, 5995621604260423005),
    (30, 1, 8, 0, 0, 6202367176821125324),
    (31, 2, 8, 95079861730444409, 0, 6409112749381828862),
    (32, 1, 8, 4184623747056764400, 0, 6615858321942532806),
    (33, 2, 8, 119738127360115816, 0, 6822603894503236885),
    (34, 1, 8, 0, 0, 7029349467063941009),
)


def verify_branch1_entry(
    l2: Tuple[int, int], l3: Tuple[int, int], delta_b1: int, entry: Tuple[int, int, int, int]
) -> bool:
    d, n_d, u_d, r_d = entry
    m3 = 3 ** 40
    if not (A_CAP < u_d < 2 * (3 ** 39)):
        return False
    if (pow(2, u_d, m3) * (2 ** d + 1) + 1) % m3 != 0:
        return False
    eps_lo, eps_hi = taylor_succ_div_bounds(2 ** d, n_d)
    mu_lo = d * l2[0] + eps_lo
    mu_hi = d * l2[1] + eps_hi
    s1 = Q_B1 * mu_lo - r_d * l3[1]
    s2 = Q_B1 * mu_hi - r_d * l3[0]
    if s1 * s2 <= 0:
        return False
    diff_hi = max_int(abs_int(s1), abs_int(s2))
    diff_lo = min_int(abs_int(s1), abs_int(s2))
    if 2 * diff_hi > l3[0]:
        return False
    margin = diff_lo - A_CAP * delta_b1
    if margin <= 0:
        return False
    return (3 ** 350 - 3 ** 39) * margin > Q_B1 * (3 ** 39) * l3[1]


def verify_branch2_entry(
    l2: Tuple[int, int], l3: Tuple[int, int], entry: Tuple[int, int, int, int, int, int]
) -> bool:
    e, c, n_e, u_e, q_idx, r_e = entry
    m2 = 2 ** 64
    odd_q = (3 ** e + 1) >> c
    if (2 ** c) * odd_q != 3 ** e + 1 or c != (1 if e % 2 == 0 else 2):
        return False
    if odd_q % 8 in (1, 3):
        if not (A_CAP < u_e < 2 ** 62):
            return False
        if (pow(3, u_e, m2) * odd_q) % m2 != 1:
            return False
    q_val, p_val = Q_B2_LIST[q_idx]
    d_hi = max_int(abs_int(q_val * l3[0] - p_val * l2[1]), abs_int(q_val * l3[1] - p_val * l2[0]))
    eps_lo, eps_hi = taylor_succ_div_bounds(3 ** e, n_e)
    mu_lo = e * l3[0] + eps_lo
    mu_hi = e * l3[1] + eps_hi
    s1 = q_val * mu_lo - r_e * l2[1]
    s2 = q_val * mu_hi - r_e * l2[0]
    if s1 * s2 <= 0:
        return False
    diff_hi = max_int(abs_int(s1), abs_int(s2))
    diff_lo = min_int(abs_int(s1), abs_int(s2))
    if 2 * diff_hi > l2[0]:
        return False
    margin = diff_lo - A_CAP * d_hi
    if margin <= 0:
        return False
    return (3 ** 350 - (2 ** 65 + 4)) * margin > q_val * (2 ** 65 + 4) * l2[1]


def main() -> None:
    l2, l3 = build_log2_log3()
    assert P31 * Q32 - P32 * Q31 == 1
    assert Q31 * l2[1] < P31 * l3[0]
    assert P32 * l3[1] < Q32 * l2[0]
    d32_lo = Q32 * l2[0] - P32 * l3[1]
    assert SCALE < (3 ** 35) * d32_lo
    assert SCALE < (2 ** 54 - 1) * d32_lo

    delta_b1 = max_int(abs_int(Q_B1 * l2[0] - P_B1 * l3[1]), abs_int(Q_B1 * l2[1] - P_B1 * l3[0]))
    b1_ok = all(map(lambda ent: verify_branch1_entry(l2, l3, delta_b1, ent), BRANCH1_CERTS))
    b2_ok = all(map(lambda ent: verify_branch2_entry(l2, l3, ent), BRANCH2_CERTS))
    assert tuple(range(2, 35)) == tuple(map(lambda ent: ent[0], BRANCH2_CERTS))
    assert len(BRANCH1_CERTS) == 27 and b1_ok
    assert len(BRANCH2_CERTS) == 33 and b2_ok
    print("Stage 0 (SL2 CF q31/q32 -> d<=54 or e<=34): VERIFIED")
    print("Stage 1+2 Branch 1 (27 even d<=54, mod 3^40 + BD -> x<350): VERIFIED")
    print("Stage 1+2 Branch 2 (33 e<=34, mod 2^64 + BD -> x<350): VERIFIED")


if __name__ == "__main__":
    main()
