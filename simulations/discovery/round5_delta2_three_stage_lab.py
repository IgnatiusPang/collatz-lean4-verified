#!/usr/bin/env python3
"""
Loop-free discovery & five-foil verification lab for Round 5 (Stages 1-3 on Delta(w) = 2).

Zero `for` loops and zero list/set/dict/generator comprehensions (`collatz-sympy-simulation`).
"""

import ast
import functools
import math
import pathlib
import sys


def shortcut_drift(w):
    return functools.reduce(
        lambda st, b: ((pow(3, st[1]) if b else 0) + 2 * st[0], st[1] + (1 if b else 0)),
        reversed(w),
        (0, 0),
    )[0]


def wordC_le(w):
    n = len(w)
    return sum(
        map(
            lambda j: (1 << j) * pow(3, sum(w[j + 1 :])) if w[j] else 0,
            range(n),
        )
    )


def rot_left(r, w):
    n = len(w)
    if n == 0:
        return w
    k = r % n
    return tuple(w[k:] + w[:k])


def hamming_dist(u, v):
    return sum(map(lambda pair: 1 if pair[0] != pair[1] else 0, zip(u, v)))


def min_self_hamming(w):
    n = len(w)
    return min(map(lambda r: hamming_dist(w, rot_left(r, w)), range(1, n)))


def max_delta(w):
    n = len(w)
    ww = w + w
    return max(
        map(
            lambda k: (
                lambda wts: max(wts) - min(wts)
            )(tuple(map(lambda r: sum(ww[r : r + k]), range(n)))),
            range(1, n),
        )
    )


def spread_ratio(w):
    n = len(w)
    vals = tuple(map(lambda r: shortcut_drift(rot_left(r, w)), range(n)))
    return (max(vals), min(vals), max(vals) / min(vals))


def mech_lower(A, S):
    return tuple(map(lambda k: ((k + 1) * A) // S - (k * A) // S, range(S)))


def geom_pq(P, Q, N):
    return functools.reduce(
        lambda acc, k: pow(3, Q * k) + (1 << P) * acc,
        range(N),
        0,
    )


def sel_poly(P, Q, s):
    n = len(s)
    return sum(
        map(
            lambda j: (pow(3, Q * (n - 1 - j)) << (P * j)) if s[j] else 0,
            range(n),
        )
    )


def gen_blocks_word(b0, b1, s):
    return functools.reduce(lambda acc, b: acc + (b1 if b else b0), s, ())


def golomb_sel(M):
    n = 1 << (M + 1)
    pows = frozenset(map(lambda i: 1 << i, range(M)))
    return tuple(map(lambda k: 1 if k in pows else 0, range(n)))


def run_stage1():
    b0_5 = (1, 1, 0, 1, 0)
    b1_5 = (1, 0, 1, 1, 0)
    d5_0, d5_1 = shortcut_drift(b0_5), shortcut_drift(b1_5)
    assert d5_0 == 23 and d5_1 == 29 and (1 << 5) - pow(3, 3) == 5

    def check_N(N):
        D = (1 << (5 * N)) - pow(3, 3 * N)
        G = geom_pq(5, 3, N)
        assert 5 * G == D

        def check_mask(mask):
            s = tuple(map(lambda i: (mask >> i) & 1, range(N)))
            s_rot = rot_left(1, s)
            w = gen_blocks_word(b0_5, b1_5, s)
            dw = shortcut_drift(w)
            sp = sel_poly(5, 3, s)
            sp_rot = sel_poly(5, 3, s_rot)
            assert dw == d5_0 * G + (d5_1 - d5_0) * sp
            assert 0 < abs(sp_rot - sp) < G < D
            assert dw % D != 0
            return True

        return all(map(check_mask, range(1, (1 << N) - 1)))

    exhaust_ok = all(map(check_N, range(2, 10)))
    assert exhaust_ok

    # Coprime stammer-selector squeeze on {11010, 10110}^N ++ 110
    def check_coprime_N(N):
        D_cop = (1 << (5 * N + 3)) - pow(3, 3 * N + 2)

        def check_cop_mask(mask):
            s = tuple(map(lambda i: (mask >> i) & 1, range(N)))
            w = gen_blocks_word(b0_5, b1_5, s) + (1, 1, 0)
            dw = shortcut_drift(w)
            sp = sel_poly(5, 3, s)
            assert 5 * dw == 29 * D_cop + 54 * (pow(3, 3 * N) + 5 * sp)
            if N >= 2:
                assert 0 < pow(3, 3 * N) + 5 * sp <= (1 << (5 * N)) < D_cop
            assert dw % D_cop != 0
            return True

        return all(map(check_cop_mask, range(1 << N)))

    assert all(map(check_coprime_N, range(1, 7)))

    c27 = (0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1)
    c27p = (0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1)
    b81_0 = c27 + c27 + c27
    b81_1 = c27 + c27p + c27
    d81 = (1 << 81) - pow(3, 51)
    db81_0, db81_1 = shortcut_drift(b81_0), shortcut_drift(b81_1)
    assert db81_0 - db81_1 == (1 << 45) * pow(3, 22)
    assert db81_0 % d81 != 0 and db81_1 % d81 != 0
    return {
        "five_three_exhaustive_N2_to_9": True,
        "coprime5_squeeze_N1_to_6": True,
        "b81_const_blocks_not_div": True,
        "d81_gt_2_27": d81 > (1 << 27),
    }


def run_stage2():
    V5 = (1, 1, 0, 1, 0)
    R3 = (1, 1, 0)
    det_5_3 = ((1 << 5) - pow(3, 3)) * wordC_le(R3) - ((1 << 3) - pow(3, 2)) * wordC_le(V5)
    assert det_5_3 == 48
    D1 = (1 << 8) - pow(3, 5)
    C1 = wordC_le(V5 + R3)
    assert D1 == 13 and C1 == 367 and C1 % D1 != 0
    D2 = (1 << 13) - pow(3, 8)
    assert D2 == 1631 and det_5_3 < D2

    c27 = mech_lower(17, 27)
    c19 = mech_lower(12, 19)
    det_27_19 = ((1 << 27) - pow(3, 17)) * wordC_le(c19) - ((1 << 19) - pow(3, 12)) * wordC_le(c27)
    assert det_27_19 == 33853318889472
    D_27_19_1 = (1 << 46) - pow(3, 29)
    C_27_19_1 = wordC_le(c27 + c19)
    D_27_19_2 = (1 << 73) - pow(3, 46)
    assert C_27_19_1 % D_27_19_1 != 0
    assert det_27_19 < D_27_19_2
    assert all(map(lambda r: math.gcd(5 * r + 3, 3 * r + 2) == 1, range(1, 20)))
    assert all(map(lambda r: math.gcd(27 * r + 19, 17 * r + 12) == 1, range(1, 20)))
    return {
        "det_5_3": det_5_3,
        "D_5_3_r2_gt_det": D2 > det_5_3,
        "det_27_19": det_27_19,
        "D_27_19_r2_gt_det": D_27_19_2 > det_27_19,
    }


def run_stage3():
    c27 = (0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1)
    c27p = (0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1)
    b81_0 = c27 + c27 + c27
    b81_1 = c27 + c27p + c27

    def check_offset_table():
        mids = all(
            map(
                lambda pair: (pair[0] + pair[1])[54:81] == c27 and (pair[0] + pair[1])[81:108] == c27,
                ((b81_0, b81_0), (b81_0, b81_1), (b81_1, b81_0), (b81_1, b81_1)),
            )
        )
        triples = (
            (b81_0, b81_0, b81_0), (b81_0, b81_0, b81_1), (b81_0, b81_1, b81_0), (b81_0, b81_1, b81_1),
            (b81_1, b81_0, b81_0), (b81_1, b81_0, b81_1), (b81_1, b81_1, b81_0), (b81_1, b81_1, b81_1),
        )
        non27 = tuple(filter(lambda t: t % 27 != 0, range(81)))
        min_non27 = min(
            map(
                lambda tr: min(map(lambda t: hamming_dist(tr[0], (tr[1] + tr[2])[t : t + 81]), non27)),
                triples,
            )
        )
        return mids and min_non27 >= 4, min_non27

    offset_ok, min_non27 = check_offset_table()
    assert offset_ok

    g2 = gen_blocks_word(b81_0, b81_1, golomb_sel(2))
    g3 = gen_blocks_word(b81_0, b81_1, golomb_sel(3))
    mh_g2 = min_self_hamming(g2)
    mh_g3 = min_self_hamming(g3)
    assert mh_g2 == 4 and mh_g3 == 8

    # Paley p = 11 on {11010, 10110}^11 ++ 110 -> 58 bits, 35 ones (now ALSO killed by squeeze!)
    b0_5 = (1, 1, 0, 1, 0)
    b1_5 = (1, 0, 1, 1, 0)
    qr11 = frozenset(map(lambda x: (x * x) % 11, range(1, 11)))
    s11 = tuple(map(lambda i: 1 if i in qr11 else 0, range(11)))
    w58 = gen_blocks_word(b0_5, b1_5, s11) + (1, 1, 0)
    S58, A58 = len(w58), sum(w58)
    D58 = (1 << S58) - pow(3, A58)
    assert S58 == 58 and A58 == 35 and math.gcd(S58, A58) == 1
    assert D58 > (1 << 27) and max_delta(w58) == 2
    mx58, mn58, sp58 = spread_ratio(w58)
    assert mx58 < 4 * mn58
    mh58 = min_self_hamming(w58)
    assert mh58 == 12 and shortcut_drift(w58) % D58 != 0

    # Asynchronous unequal-length GL2(Z) subshift {X8=(8,5), Y5=(5,3)}^* and witness wAsync70
    X8 = (1, 1, 0, 1, 0, 1, 1, 0)
    Y5 = (1, 1, 0, 1, 0)
    async85 = lambda s: gen_blocks_word(Y5, X8, s)
    all_async = tuple(
        map(
            lambda lp: async85(tuple(map(lambda i: (lp[1] >> i) & 1, range(lp[0])))),
            functools.reduce(
                lambda acc, L: acc + tuple(map(lambda m: (L, m), range(1 << L))),
                range(9),
                (),
            ),
        )
    )
    assert len(all_async) == len(frozenset(all_async))

    s_async70 = (1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1)
    w70 = async85(s_async70)
    S70, A70 = len(w70), sum(w70)
    D70 = (1 << S70) - pow(3, A70)
    assert S70 == 70 and A70 == 43 and math.gcd(S70, A70) == 1
    assert D70 > (1 << 27) and max_delta(w70) == 2
    mx70, mn70, sp70 = spread_ratio(w70)
    assert mx70 < 4 * mn70
    mh70 = min_self_hamming(w70)
    assert mh70 == 10 and shortcut_drift(w70) % D70 != 0

    return {
        "min_non27_offset_hd": min_non27,
        "golomb2_min_self_ham": mh_g2,
        "golomb3_min_self_ham": mh_g3,
        "w58_S": S58,
        "w58_A": A58,
        "w58_spread": round(sp58, 4),
        "w58_min_self_ham": mh58,
        "async85_inj_L_le_8": len(all_async),
        "wAsync70_S": S70,
        "wAsync70_A": A70,
        "wAsync70_spread": round(sp70, 4),
        "wAsync70_min_self_ham": mh70,
    }


def run_five_foils():
    foil1 = ((1 << 3) < pow(3, 2)) and (wordC_le((1, 1, 0)) % abs((1 << 3) - pow(3, 2)) == 0)
    foil2 = ((1 << 28) - 9 > (1 << 27)) and (5 % ((1 << 28) - 9) != 0)
    foil3 = ((1 << 10) - pow(5, 3) == 899) and ((1 << 10) - pow(3, 3) == 997)
    foil4 = ((1 << 70) - pow(3, 43)) > (1 << 27)
    foil5 = (wordC_le((1, 1, 0)) * 13 == 65) and (((1 << 8) - pow(3, 5)) == 13)
    assert foil1 and foil2 and foil3 and foil4 and foil5
    return {
        "foil1_3n_minus_1": foil1,
        "foil2_z1_6_ghost28": foil2,
        "foil3_5n_plus_1": foil3,
        "foil4_pointwise_gt_2_27": foil4,
        "foil5_3n_plus_13": foil5,
    }


def ast_gate():
    tree = ast.parse(pathlib.Path(__file__).read_text())
    banned = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    hits = list(filter(lambda n: isinstance(n, banned), ast.walk(tree)))
    assert not hits, f"AST violation: {hits}"
    return "AST CLEAN"


if __name__ == "__main__":
    print("AST:", ast_gate())
    print("STAGE_1_SYNC_AND_COPRIME_SQUEEZE:", run_stage1())
    print("STAGE_2_COPRIME_STAMMER:", run_stage2())
    print("STAGE_3_POS_ENTROPY_B66_ASYNC:", run_stage3())
    print("FIVE_FOILS:", run_five_foils())
    sys.exit(0)
