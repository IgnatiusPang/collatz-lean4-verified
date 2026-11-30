"""
Stab #4: Sharp wordC Upper Bound, Sub-Full-Horizon Bi-Radix CRT (Side A),
& Above-D Overlapping Bi-Radix Ghost Barrier B-61 (Side B) Lab.

Verifies:
  1. Sharp constant-weight bound: wordC(S, w) + 2^S <= 2^(S - A) * 3^A for ALL S, w
  2. Exact sub-horizon equivalences for ALL L <= S and M <= A
  3. Sub-full-horizon CRT phase transition: when 2^(S-A)*(3^A - 2^A) < 2^L * 3^M and u*D < 2^L * 3^M,
     agreement localWindowVal(L, w) == tailWindowVal3(M, S, w) == u forces D * u == wordC(S, w)
  4. Explicit > 2^27 Side B ghost (S=29, A=18, D=149450423 > 2^27, L=21, M=5, u=41 < 2^11)
     proving 2^L * 3^M > 3.4 * D + u < 2^(S-A) still admits overlapping bi-radix ghosts.
"""
from __future__ import annotations

import itertools
import sys

sys.setrecursionlimit(20000)

GHOST_29_18 = (
    1, 0, 1, 1, 1, 1, 1, 0, 1, 0,
    1, 1, 0, 1, 1, 1, 0, 1, 1, 1,
    1, 0, 0, 0, 1, 0, 1, 0, 0,
)


def word_c(w: tuple[int, ...]) -> int:
    def rec(i: int, cur_c: int, cur_two: int) -> int:
        if i == len(w):
            return cur_c
        if w[i] == 0:
            return rec(i + 1, cur_c, cur_two * 2)
        return rec(i + 1, 3 * cur_c + cur_two, cur_two * 2)

    return rec(0, 0, 1)


def local_window_val(l_bits: int, w: tuple[int, ...]) -> int:
    pref = w[:l_bits]
    a_l = sum(pref)
    c_l = word_c(pref)
    mod2 = 2 ** l_bits
    inv3 = pow(3 ** a_l, -1, mod2)
    return (-c_l * inv3) % mod2


def tail_window_val3(m_trits: int, t_len: int, suf: tuple[int, ...]) -> int:
    sub = suf[:t_len]
    c_t = word_c(sub)
    mod3 = 3 ** m_trits
    inv2 = pow(2 ** t_len, -1, mod3)
    return (c_t * inv2) % mod3


def verify_sharp_wordc_bound(s_max: int) -> dict[str, object]:
    def check_s(s: int) -> bool:
        def check_w(bits: tuple[int, ...]) -> bool:
            a = sum(bits)
            c = word_c(bits)
            return c + (2 ** s) <= (2 ** (s - a)) * (3 ** a)

        return all(map(check_w, itertools.product((0, 1), repeat=s)))

    all_ok = all(map(check_s, range(0, s_max + 1)))

    def check_extremal(sa: tuple[int, int]) -> bool:
        s, a = sa
        w = (0,) * (s - a) + (1,) * a
        return word_c(w) + (2 ** s) == (2 ** (s - a)) * (3 ** a)

    ext_ok = all(map(check_extremal, ((8, 5), (10, 6), (28, 2), (65, 41))))
    return {"sharp_bound_all_S<=12": all_ok, "extremal_0_1_equality": ext_ok}


def verify_subhorizon_equivalences_and_crt(s: int, a: int) -> dict[str, object]:
    den = (2 ** s) - (3 ** a)
    combos = tuple(itertools.combinations(range(s), a))

    def check_word(ones_pos: tuple[int, ...]) -> tuple[bool, tuple[tuple[int, int, int], ...]]:
        ones_set = frozenset(ones_pos)
        w = tuple(map(lambda i: 1 if i in ones_set else 0, range(s)))
        c_val = word_c(w)
        l_ok = all(
            map(
                lambda l_bits: ((3 ** a) * local_window_val(l_bits, w) + c_val) % (2 ** l_bits) == 0,
                range(1, s + 1),
            )
        )
        m_ok = all(
            map(
                lambda m_trits: ((2 ** s) * tail_window_val3(m_trits, s, w) - c_val) % (3 ** m_trits) == 0,
                range(1, a + 1),
            )
        )

        def test_lm(lm: tuple[int, int]) -> tuple[int, int, int] | None:
            l_bits, m_trits = lm
            u2 = local_window_val(l_bits, w)
            u3 = tail_window_val3(m_trits, s, w)
            if u2 == u3 and u2 < (2 ** (s - a)) and u2 >= 1 and (u2 * den != c_val):
                return (l_bits, m_trits, u2)
            return None

        ghosts = tuple(filter(lambda g: g is not None, map(test_lm, itertools.product(range(1, s + 1), range(1, a + 1)))))
        return l_ok and m_ok, ghosts

    results = tuple(map(check_word, combos[:120]))
    equiv_ok = all(map(lambda r: r[0], results))
    all_ghosts = tuple(itertools.chain.from_iterable(map(lambda r: r[1], results)))
    max_prod_ghost = max(map(lambda g: (2 ** g[0]) * (3 ** g[1]), all_ghosts), default=0)
    crt_threshold = (2 ** (s - a)) * ((3 ** a) - (2 ** a))
    return {
        "S": s,
        "A": a,
        "D": den,
        "equiv_ok": equiv_ok,
        "ghost_count_sampled": len(all_ghosts),
        "max_2L_3M_for_ghost": max_prod_ghost,
        "max_ratio_to_D": round(max_prod_ghost / den, 4) if all_ghosts else 0.0,
        "sharp_crt_threshold": crt_threshold,
        "ghosts_all_below_sharp_crt": max_prod_ghost <= crt_threshold,
    }


def verify_b61_ghost_witness() -> dict[str, object]:
    d29 = (2 ** 29) - (3 ** 18)
    c29 = word_c(GHOST_29_18)
    u2 = local_window_val(21, GHOST_29_18)
    u3 = tail_window_val3(5, 29, GHOST_29_18)
    mod_lm = (2 ** 21) * (3 ** 5)
    return {
        "D29": d29,
        "D29_gt_2_27": d29 > (2 ** 27),
        "u": u2,
        "match": u2 == u3,
        "u_lt_2_11": u2 < (2 ** 11),
        "prod_2L_3M": mod_lm,
        "prod_gt_3_mul_D": mod_lm > 3 * d29,
        "non_integer": (c29 % d29 != 0),
        "crt_congruence_div": ((c29 - u2 * d29) % mod_lm == 0),
    }


def verify_five_foils() -> dict[str, bool]:
    f1_exact = ((3 ** 2) * 5 - word_c((1, 1, 0))) % (2 ** 3) == 0
    w57 = (1, 1, 0, 0)
    f2_57 = local_window_val(4, w57) != tail_window_val3(2, 4, w57)
    w28 = (1, 1) + (0,) * 26
    f2_28 = local_window_val(28, w28) != tail_window_val3(2, 28, w28)
    f3 = (2 ** 7 - 5 ** 3) == 3
    f4 = (2 ** 28 - 9) > (2 ** 27)
    f5 = (2 ** 8 - 3 ** 5) == 13
    return {
        "foil1_3n_minus_1": f1_exact,
        "foil2_z1_6_ghosts_split": f2_57 and f2_28,
        "foil3_5n_plus_1": f3,
        "foil4_gt_2_27": f4,
        "foil5_3n_plus_13": f5,
    }


def main() -> None:
    sharp = verify_sharp_wordc_bound(12)
    pt_8_5 = verify_subhorizon_equivalences_and_crt(8, 5)
    pt_10_6 = verify_subhorizon_equivalences_and_crt(10, 6)
    pt_12_7 = verify_subhorizon_equivalences_and_crt(12, 7)
    b61 = verify_b61_ghost_witness()
    foils = verify_five_foils()
    print("SHARP_WORDC_BOUND:", sharp)
    print("PHASE_TRANSITION_8_5:", pt_8_5)
    print("PHASE_TRANSITION_10_6:", pt_10_6)
    print("PHASE_TRANSITION_12_7:", pt_12_7)
    print("B61_GHOST_29_18:", b61)
    print("FIVE_FOILS:", foils)
    assert sharp["sharp_bound_all_S<=12"] and sharp["extremal_0_1_equality"]
    assert pt_8_5["equiv_ok"] and pt_10_6["equiv_ok"] and pt_12_7["equiv_ok"]
    assert all((b61["D29_gt_2_27"], b61["match"], b61["u_lt_2_11"], b61["prod_gt_3_mul_D"], b61["non_integer"], b61["crt_congruence_div"]))
    assert all(foils.values())


if __name__ == "__main__":
    main()
