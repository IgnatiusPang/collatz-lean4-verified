#!/usr/bin/env python3
"""
Phase 0: Loop-Free 4-Foil, Witness-Bank & N-Realizability Wall-Climbing Lab.

Implements:
1. Exact generalized Syracuse map T_{a,b}(n) over int and sympy.Rational (3n+1, 3n-1, 5n+1, 5/7 ghost).
2. Cumulative killer-seed regression bank (5, 13, 17, 134217729..215024129).
3. Scale-free HiGHS LP + CRT / N-realizability triage:
   - Phantom mod-2^4 self-loop triage (splits -1 mod 16 -> {15, 31} mod 32).
   - Track B k=1 2-body run-gap Farkas dual certificate (exact integer weights A^T w = 0, Delta bitLen . w > 0).
   - Track B variable-horizon (K_max <= 8) strict-gap symbolic cluster certifier for popcount <= 6 above 2^27.
4. Track A (cyclic-shift Horner syzygy & 2x2 circulant divisibility) & Track C (NAF Eisenstein modulo 2 - X).

Strictly loop-free AST (zero `for`, `while`, or comprehensions).
"""

from __future__ import annotations

import operator
import random
import sys
from functools import reduce
from itertools import starmap

import numpy as np
import sympy as sp
from scipy.optimize import linprog

sys.setrecursionlimit(20000)

CUTOFF_134M = 134_217_728


def v2_int(n: int) -> int:
    assert n != 0
    return (abs(n) & -abs(n)).bit_length() - 1


def gen_syracuse_int(a: int, b: int, n: int) -> tuple[int, int]:
    m = a * n + b
    v = v2_int(m)
    return m >> v, v


def gen_syracuse_rat(a: int, b: int, q: sp.Rational) -> tuple[sp.Rational, int]:
    num = a * q.p + b * q.q
    v = v2_int(int(num))
    return sp.Rational(int(num) >> v, q.q), v


def iter_syr_pos(a: int, b: int, k: int, n: int) -> int:
    if k == 0:
        return n
    nxt, _ = gen_syracuse_int(a, b, n)
    return iter_syr_pos(a, b, k - 1, nxt)


def odd_syracuse_orbit(a: int, b: int, k: int, n: int) -> tuple[int, ...]:
    if k == 0:
        return (n,)
    nxt, _ = gen_syracuse_int(a, b, n)
    return (n,) + odd_syracuse_orbit(a, b, k - 1, nxt)


def runs_and_gaps(n: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    bits = bin(n)[2:][::-1]

    def step(idx: int, runs: tuple[int, ...], gaps: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...]]:
        if idx >= len(bits):
            return runs, gaps

        def scan_run(j: int, ch: str) -> int:
            if j < len(bits) and bits[j] == ch:
                return scan_run(j + 1, ch)
            return j

        j1 = scan_run(idx, "1")
        runs2 = runs + (j1 - idx,)
        if j1 >= len(bits):
            return runs2, gaps
        j0 = scan_run(j1, "0")
        return step(j0, runs2, gaps + (j0 - j1,))

    return step(0, (), ())


def ones_runs_count(n: int) -> int:
    return len(runs_and_gaps(n)[0])


def count_101(n: int) -> int:
    if n < 5:
        return 0
    return (1 if (n & 7) == 5 else 0) + count_101(n >> 1)


def two_body_pot(n: int) -> int:
    return 16 * n.bit_length() + 160 - 5 * min(n.bit_count(), 16) - 2 * min(count_101(n), 16)


def feat_15(n: int) -> np.ndarray:
    """15-dim exact integer 2-body run-gap count vector (L1=3, L2=2, G=3)."""
    r, g = runs_and_gaps(n)
    arr = np.zeros(15, dtype=np.int64)

    def add_run(a: np.ndarray, l: int) -> np.ndarray:
        a[min(l, 3) - 1] += 1
        return a

    def add_gap(a: np.ndarray, idx: int) -> np.ndarray:
        gi = min(g[idx], 3) - 1
        l1 = min(r[idx], 2) - 1
        l2 = min(r[idx + 1], 2) - 1
        a[3 + gi * 4 + l1 * 2 + l2] += 1
        return a

    reduce(add_run, r, arr)
    reduce(add_gap, range(len(g)), arr)
    return arr


def naf_digits(n: int) -> tuple[int, ...]:
    if n == 0:
        return ()
    if n % 2 == 0:
        return (0,) + naf_digits(n // 2)
    d = 2 - (n % 4)
    return (d,) + naf_digits((n - d) // 2)


def naf_stats(n: int) -> tuple[int, int, int, int]:
    ds = naf_digits(n)
    pos = len(tuple(filter(lambda x: x == 1, ds)))
    neg = len(tuple(filter(lambda x: x == -1, ds)))
    return len(ds), pos, neg, pos + neg


# ---------------------------------------------------------------------------
# Track A helpers: wordC and cyclic-shift matrices
# ---------------------------------------------------------------------------

def word_c(s_len: int, w: tuple[int, ...]) -> int:
    def term(k: int) -> int:
        if w[k % len(w)] == 0:
            return 0
        ones_above = sum(map(lambda i: w[i % len(w)], range(k + 1, s_len)))
        return (3 ** ones_above) * (2 ** k)

    return sum(map(term, range(s_len)))


def rotate_word(r: int, w: tuple[int, ...]) -> tuple[int, ...]:
    s_len = len(w)
    r_mod = r % s_len
    return w[r_mod:] + w[:r_mod]


# ---------------------------------------------------------------------------
# Track B helpers: strict-gap symbolic cluster automaton & cutting-plane LP
# ---------------------------------------------------------------------------

def split_overlap_strict(c0: int, rest: tuple[tuple[int, int], ...]):
    if not rest:
        return None
    gmin, c1 = rest[0]
    rs = rest[1:]
    if 2 * c0 < (1 << gmin):
        sub = split_overlap_strict(c1, rs)
        if sub is None:
            return None
        (c1a, rs_a, drop_a), (c1b, rs_b) = sub
        return ((c0, ((gmin, c1a),) + rs_a, drop_a), (c0, ((gmin, c1b),) + rs_b))
    drop = gmin if not rs else 0
    bumped = (((gmin + rs[0][0], rs[0][1]),) + rs[1:]) if rs else ()
    return ((c0 + (1 << gmin) * c1, bumped, drop), (c0, ((gmin + 1, c1),) + rs))


def certify_two_body_drop(
    fuel: int,
    step: int,
    max_step: int,
    rem_bits: int,
    gap_loss: int,
    rhs_lb: int,
    c0: int,
    rest: tuple[tuple[int, int], ...],
    counter: list[int],
) -> bool:
    counter[0] += 1
    if fuel == 0:
        return False
    sp_res = split_overlap_strict(c0, rest)
    if sp_res is not None:
        (ca, rsa, drop_a), (cb, rsb) = sp_res
        return (
            certify_two_body_drop(fuel - 1, step, max_step, max(0, rem_bits - drop_a), gap_loss + drop_a, rhs_lb, ca, rsa, counter)
            and certify_two_body_drop(fuel - 1, step, max_step, rem_bits, gap_loss, rhs_lb, cb, rsb, counter)
        )
    if not rest and rem_bits >= 1:
        return True
    if c0 % 2 == 0:
        if not rest:
            if c0 == 0:
                return False
            return certify_two_body_drop(fuel - 1, step, max_step, 0, gap_loss, rhs_lb, c0 // 2, (), counter)
        gmin1, c1 = rest[0]
        rs = rest[1:]
        if gmin1 >= 2:
            return certify_two_body_drop(fuel - 1, step, max_step, max(0, rem_bits - 1), gap_loss + 1, rhs_lb, c0 // 2, ((gmin1 - 1, c1),) + rs, counter)
        return (
            certify_two_body_drop(fuel - 1, step, max_step, max(0, rem_bits - 1), gap_loss + 1, rhs_lb, c0 // 2 + c1, rs, counter)
            and certify_two_body_drop(fuel - 1, step, max_step, max(0, rem_bits - 1), gap_loss + 1, rhs_lb, c0 // 2, ((1, c1),) + rs, counter)
        )
    if step >= 1:
        c_last = rest[-1][1] if rest else c0
        cur_pop = c0.bit_count() + sum(map(lambda p: p[1].bit_count(), rest))
        cur_101 = count_101(c0) + sum(map(lambda p: count_101(p[1]), rest))
        lhs = 16 * c_last.bit_length() + 160 - 5 * min(cur_pop, 16) - 2 * min(cur_101, 16)
        if lhs < rhs_lb + 16 * gap_loss:
            return True
    if step >= max_step:
        return False
    next_rest = tuple(map(lambda p: (p[0], 3 * p[1]), rest))
    return certify_two_body_drop(fuel - 1, step + 1, max_step, rem_bits, gap_loss, rhs_lb, 3 * c0 + 1, next_rest, counter)


def build_mod16_phantom_triage() -> None:
    """Demonstrate Anti-False-Negative Gate: mod-2^4 dual self-loop vs N-realizability & suffix split."""
    # Coarse mod-16 transition constraints for V(n) = bitLen(n) + w[n % 16] on r in {3, 7, 11, 15}:
    # Because bit 4 of n is unknown mod 16, (3n+1)/2 mod 16 can hit either nxt0 or (nxt0 + 8) % 16.
    def pair_rows(r: int) -> np.ndarray:
        idx0 = (r - 1) // 2
        nxt0 = ((3 * r + 1) // 2) % 16
        nxt1 = (nxt0 + 8) % 16
        r0 = np.zeros(8, dtype=np.float64)
        r0[idx0] -= 1.0
        r0[(nxt0 - 1) // 2] += 1.0
        r1 = np.zeros(8, dtype=np.float64)
        r1[idx0] -= 1.0
        r1[(nxt1 - 1) // 2] += 1.0
        return np.vstack([r0, r1])

    rows = np.vstack(tuple(map(pair_rows, (3, 7, 11, 15))))
    b_ub = np.full(8, -1.001)  # require Delta V <= -0.001 under worst-case +1 bitLen growth
    res = linprog(np.zeros(8), A_ub=rows, b_ub=b_ub, bounds=(None, None), method="highs")
    assert res.status == 2, "Expected coarse mod-16 self-loop infeasibility"
    a_eq = np.vstack([rows.T, np.ones((1, 8))])
    dres = linprog(b_ub, A_eq=a_eq, b_eq=np.append(np.zeros(8), 1.0), bounds=(0, None), method="highs")
    active = tuple(filter(lambda i: dres.x[i] > 1e-9, range(8)))
    assert active == (7,), f"Expected pure 15->15 phantom self-loop (row 7), got {active}"
    # N-realizability triage: splitting 15 mod 16 into {15, 31} mod 32 shows 15 -> 23 ≡ 7 mod 16 exits immediately.
    assert gen_syracuse_int(3, 1, 15)[0] == 23 and 23 % 16 == 7
    print("  [Triage] mod-16 self-loop at 15 mod 16 proved phantom (15 mod 32 -> 23 -> 7 mod 16).")


def solve_farkas_k1_barrier() -> tuple[tuple[int, ...], tuple[int, ...], int]:
    """Run scale-free cutting-plane LP for k=1 15-dim 2-body run-gap potential and extract exact ZZ Farkas ray."""
    rng = random.Random(42)
    rand_pool = tuple(map(lambda _: (rng.getrandbits(30) << 1) | 1 | (1 << 30), range(6000)))
    mersennes = tuple(map(lambda a: (1 << a) - 1, range(28, 36)))
    seq_pool = tuple(range(134217729, 134233729, 2))
    pool = tuple(sorted(set(mersennes + seq_pool + rand_pool + (134238503, 134296095))))

    seed_step_feat = dict(
        map(
            lambda s: (s, (gen_syracuse_int(3, 1, s)[0], feat_15(gen_syracuse_int(3, 1, s)[0]) - feat_15(s), s.bit_length() - gen_syracuse_int(3, 1, s)[0].bit_length())),
            pool,
        )
    )

    def cutting_round(active: tuple[int, ...], rounds_left: int):
        a_mat = np.array(tuple(map(lambda s: seed_step_feat[s][1], active)), dtype=np.float64)
        b_exact = np.array(tuple(map(lambda s: seed_step_feat[s][2], active)), dtype=np.float64)
        b_ub = b_exact - 1e-3
        res = linprog(np.zeros(15), A_ub=a_mat, b_ub=b_ub, bounds=(-1000, 1000), method="highs")
        if res.status == 2:
            a_eq = np.vstack([a_mat.T, np.ones((1, len(active)))])
            dres = linprog(b_exact, A_eq=a_eq, b_eq=np.append(np.zeros(15), 1.0), bounds=(0, None), method="highs")
            nz = tuple(filter(lambda i: dres.x[i] > 1e-9, range(len(active))))
            sub_seeds = tuple(map(lambda i: active[i], nz))
            m_sp = sp.Matrix(tuple(map(lambda s: seed_step_feat[s][1].tolist(), sub_seeds))).T
            aug_m = m_sp.col_join(sp.Matrix([list(map(lambda _: 1, sub_seeds))]))
            aug_b = sp.zeros(15, 1).col_join(sp.Matrix([[1]]))
            sol = aug_m.LUsolve(aug_b)
            lcm_q = sp.lcm(tuple(map(lambda x: x.q, sol)))
            int_w = tuple(map(lambda x: int(x * lcm_q), sol))
            assert all(map(lambda w: w > 0, int_w))
            assert all(map(lambda s: s > CUTOFF_134M and s % 2 == 1, sub_seeds))
            assert list(m_sp * sp.Matrix(list(int_w))) == [0] * 15
            dot_bl = sum(starmap(lambda s, w: (seed_step_feat[s][0].bit_length() - s.bit_length()) * w, zip(sub_seeds, int_w)))
            assert dot_bl > 0
            return sub_seeds, int_w, dot_bl
        assert rounds_left > 0, "LP stayed feasible past cutting rounds"
        w_vec = res.x

        def viol_score(s: int) -> tuple[float, int]:
            _, df, db_neg = seed_step_feat[s]
            return (-db_neg + float(df @ w_vec), s)

        viols = sorted(
            filter(lambda p: p[0] >= -1e-4, map(viol_score, pool)),
            reverse=True,
        )
        new_adds = tuple(filter(lambda s: s not in active, map(lambda p: p[1], viols[:15])))
        return cutting_round(active + new_adds, rounds_left - 1)

    return cutting_round((134238503, 134296095, (1 << 28) - 1), 12)


def verify_4_foils_and_witnesses() -> None:
    print("=== Phase 0: 4-Foil Kill-Switch & Killer-Seed Regression Bank ===")
    # 1. 3n-1 at 5 and 17
    orb5 = odd_syracuse_orbit(3, -1, 2, 5)
    orb17 = odd_syracuse_orbit(3, -1, 7, 17)
    assert orb5 == (5, 7, 5), f"Unexpected 3n-1 orbit at 5: {orb5}"
    assert orb17 == (17, 25, 37, 55, 41, 61, 91, 17), f"Unexpected 3n-1 orbit at 17: {orb17}"

    # 2. 5n+1 at 13 and 17
    orb13_5 = odd_syracuse_orbit(5, 1, 3, 13)
    orb17_5 = odd_syracuse_orbit(5, 1, 3, 17)
    assert orb13_5 == (13, 33, 83, 13) and orb17_5 == (17, 43, 27, 17)

    # 3. N vs Z[1/6] ghost cycle: 5/7 under 3x+1 and -5/7 under 3x-1
    q_pos0 = sp.Rational(5, 7)
    q_pos1, v_pos1 = gen_syracuse_rat(3, 1, q_pos0)
    q_pos2, v_pos2 = gen_syracuse_rat(3, 1, q_pos1)
    assert (q_pos1, v_pos1, q_pos2, v_pos2) == (sp.Rational(11, 7), 1, sp.Rational(5, 7), 3)
    q_neg0 = sp.Rational(-5, 7)
    q_neg1, _ = gen_syracuse_rat(3, -1, q_neg0)
    q_neg2, _ = gen_syracuse_rat(3, -1, q_neg1)
    assert q_neg2 == q_neg0 and q_neg0.q == 7

    # 4. B-07 witness 134238503 ->^8 215024129 vs twoBodyPot
    y8 = iter_syr_pos(3, 1, 8, 134238503)
    assert y8 == 215024129
    assert (134238503).bit_count() == 8 == y8.bit_count()
    assert ones_runs_count(134238503) == 6 == ones_runs_count(y8)
    assert two_body_pot(iter_syr_pos(3, 1, 1, 134238503)) < two_body_pot(134238503)
    assert two_body_pot(iter_syr_pos(3, 1, 5, 134238503)) < two_body_pot(134238503)

    # 5. B-11 witness 134217803 -> 201326705 NAF tie
    l0, p0, n0, _ = naf_stats(134217803)
    y_naf = iter_syr_pos(3, 1, 1, 134217803)
    l1, p1, n1, _ = naf_stats(y_naf)
    assert y_naf == 201326705 and (l0, p0, n0) == (28, 3, 2) and (l1, p1, n1) == (29, 3, 2)

    # 6. Additional regression seeds from ledger & multi-horizon probe (k in {1..10, 12, 16} + 2-circuit trough)
    assert iter_syr_pos(3, 1, 1, 134217771) == 201326657
    assert iter_syr_pos(3, 1, 1, 134296095) == 201444143
    assert iter_syr_pos(3, 1, 1, 134217729) == 100663297 < 134217729

    horizon_seeds = (
        (1, 134217739, 201326609, 4, 3),
        (2, 134217771, 150994993, 5, 4),
        (3, 134219055, 452989313, 8, 5),
        (4, 134218537, 339740675, 6, 5),
        (5, 134227167, 254821889, 10, 5),
        (6, 134258091, 191160449, 11, 7),
        (7, 134229355, 143339651, 10, 7),
        (8, 134238503, 215024129, 8, 6),
        (9, 134241587, 161271809, 10, 6),
        (10, 134270043, 241958981, 10, 6),
        (12, 134221559, 544211135, 11, 4),
        (16, 134237487, 344424473, 10, 6),
    )

    def check_horizon_seed(entry: tuple[int, int, int, int, int]) -> None:
        k_steps, seed, tgt, exp_pop, exp_runs = entry
        got = iter_syr_pos(3, 1, k_steps, seed)
        assert seed > CUTOFF_134M and seed % 2 == 1 and got == tgt and tgt > seed
        assert seed.bit_count() == exp_pop == tgt.bit_count()
        assert ones_runs_count(seed) == exp_runs == ones_runs_count(tgt)

    tuple(map(check_horizon_seed, horizon_seeds))

    # 7. 2-circuit trough B-12 witness: 134224735 ->^18 shortcut steps -> 272112007 (pop=11, runs=5)
    trough_2c = reduce(
        lambda x, _: (x // 2) if (x % 2 == 0) else ((3 * x + 1) // 2),
        range(18),
        134224735,
    )
    assert trough_2c == 272112007 > 134224735
    assert (134224735).bit_count() == 11 == trough_2c.bit_count()
    assert ones_runs_count(134224735) == 5 == ones_runs_count(trough_2c)
    print("  All 4 foils and all 22 regression seeds PASSED.")


def verify_track_b() -> None:
    print("\n=== Track B: Phantom Triage, k=1 Farkas Certificate & K_max=8 Symbolic Drop ===")
    build_mod16_phantom_triage()
    sub_seeds, int_w, dot_bl = solve_farkas_k1_barrier()
    print(f"  [B-09] Exact k=1 Farkas certificate: {len(sub_seeds)} seeds, sum(Delta bitLen * w) = {dot_bl}")
    pairs = tuple(zip(sub_seeds, int_w))
    print("  [B-09] (seed, weight) pairs:", pairs)

    def check_p(p: int) -> tuple[int, int]:
        k = p - 1
        rhs_lb = 16 + 160 - 5 * p - 2 * k
        cnt = [0]
        ok = certify_two_body_drop(200, 0, 8, 27, 0, rhs_lb, 1, ((1, 1),) * k, cnt)
        assert ok, f"Symbolic cert failed at popcount={p}"
        return p, cnt[0]

    res = tuple(map(check_p, (2, 3, 4, 5, 6)))
    print("  [Primal] Variable-horizon K_max=8 strict-gap symbolic certs (popcount, nodes):", res)


def verify_track_a() -> None:
    print("\n=== Track A: Cyclic-Shift Horner Resultants & Circulant Obstruction ===")
    test_words = (
        ("1-swap", (1, 0, 1, 0, 1)),
        ("2-swap", (1, 1, 0, 1, 0, 0)),
        ("3-swap", (1, 1, 0, 1, 0, 1, 0, 0)),
        ("ghost-5/7", (1, 1, 0, 0)),
        ("3n-1-cycle5", (1, 0, 1, 1, 0)),
        ("trivial-1-2", (1, 0)),
    )

    def check_word(item: tuple[str, tuple[int, ...]]) -> None:
        label, w = item
        s_len = len(w)
        a_cnt = sum(w)
        d_val = (2 ** s_len) - (3 ** a_cnt)
        cs = tuple(map(lambda r: word_c(s_len, rotate_word(r, w)), range(s_len)))

        # 1. Verify universal Horner shift syzygy
        def syzygy_err(r: int) -> int:
            return (2 ** r) * cs[r % s_len] - (3 ** sum(map(lambda i: w[i % s_len], range(r)))) * cs[0] - d_val * word_c(r, w)

        assert all(map(lambda r: syzygy_err(r) == 0, range(1, s_len + 2)))

        # 2. Verify 3x3 Horner shift matrix det == 0 (Barrier B-10)
        if s_len >= 3:
            m3 = sp.Matrix(
                tuple(
                    map(
                        lambda r: [
                            (2 ** r) * cs[r % s_len],
                            3 ** sum(map(lambda i: w[i % s_len], range(r))),
                            word_c(r, w),
                        ],
                        (0, 1, 2),
                    )
                )
            )
            assert int(m3.det()) == 0

        # 3. Verify 2x2 closed-form circShift2 identity for w[a]=0, w[b]=1
        zeros = tuple(filter(lambda i: w[i] == 0, range(s_len)))
        ones = tuple(filter(lambda i: w[i] == 1, range(s_len)))
        a0, b0 = zeros[0], ones[0]
        det2 = cs[a0] * cs[(b0 + 1) % s_len] - cs[b0] * cs[(a0 + 1) % s_len]
        assert 2 * det2 == cs[a0] * (2 * cs[b0] + d_val)
        if label == "ghost-5/7":
            assert d_val == 7 and det2 % 7 != 0 and det2 % 49 != 0
        elif label == "3n-1-cycle5":
            assert d_val == 5 and det2 % 25 != 0
        elif label == "trivial-1-2":
            assert d_val == 1 and det2 > 0 and det2 % 1 == 0

    tuple(map(check_word, test_words))
    print("  Track A syzygies, det=0 B-10 checks, and 2x2 circulant foil separations PASSED.")


def verify_track_c() -> None:
    print("\n=== Track C: NAF Eisenstein (2 - X) Transducer & Signed-Digit Subshifts ===")
    x_sym = sp.Symbol("x")

    def bin_poly_sp(n: int):
        if n == 0:
            return sp.Integer(0)
        return sp.Integer(n % 2) + x_sym * bin_poly_sp(n // 2)

    def naf_poly_sp(n: int):
        if n == 0:
            return sp.Integer(0)
        if n % 2 == 0:
            return x_sym * naf_poly_sp(n // 2)
        d = 2 - (n % 4)
        nxt = (n // 2) if n % 4 == 1 else (n // 2 + 1)
        return sp.Integer(d) + x_sym * naf_poly_sp(nxt)

    def check_naf(n: int) -> None:
        ds = naf_digits(n)
        assert all(map(lambda i: ds[i] * ds[i + 1] == 0, range(len(ds) - 1)))
        _, pos, neg, wt = naf_stats(n)
        assert 2 * wt <= len(ds) + 1
        bp = bin_poly_sp(n)
        np_poly = naf_poly_sp(n)
        assert bp.subs(x_sym, 2) == n and np_poly.subs(x_sym, 2) == n
        q_poly, r_poly = sp.div(bp - np_poly, 2 - x_sym, x_sym, domain="ZZ")
        assert r_poly == 0
        coeffs = sp.Poly(q_poly, x_sym).all_coeffs() if q_poly != 0 else [0]
        assert all(map(lambda c: c >= 0, coeffs))

    tuple(map(check_naf, (1, 3, 5, 7, 11, 13, 17, 43, 85, 134217803, 201326705)))

    # Positive subshifts: alternating +1 (4^m - 1)/3 -> 1, and sparse WellSeparated 2^28 + 1
    alt_pos_15 = reduce(lambda acc, _: 4 * acc + 1, range(15), 0)
    assert alt_pos_15 == 357_913_941 > CUTOFF_134M
    assert gen_syracuse_int(3, 1, alt_pos_15)[0] == 1
    assert gen_syracuse_int(3, 1, (1 << 28) + 1)[0] < (1 << 28) + 1

    # Negative-1 alternating chain u_m = (2*4^m + 1)/3
    def check_neg_chain(m: int) -> None:
        um = reduce(lambda acc, _: 4 * acc - 1, range(m), 1)
        assert 3 * um + 1 == 2 * (4 ** m + 1)
        b_exp = 2 * m + 3
        n_val = (1 << b_exp) + um
        nxt, v = gen_syracuse_int(3, 1, n_val)
        assert v == 1 and nxt == 3 * (1 << (b_exp - 1)) + (4 ** m) + 1 and nxt > n_val

    tuple(map(check_neg_chain, range(1, 7)))
    print("  Track C NAF (2-X) quotients, +1 collapse, and -1 rising chain PASSED.")


B16_SEEDS = (
    383722127, 470147015, 2210554775, 2216946551, 2221423859, 2283403463,
    2290405703, 2387546471, 2411281415, 2415524867, 2453579255, 2504283419,
    2521911791, 2581254779, 2594858783, 2667998087, 2687611967, 2692672871,
    2693216411, 2695261151, 2706035219, 2717158403, 2743628639, 2750198507,
    2759807963, 2843224271, 2853237395, 2858237435, 2867313011, 2871900443,
    2884109783,
)

B16_WEIGHTS = (
    8729216, 4768502, 2144181, 2804094, 22575957, 79901007,
    27279595, 11083787, 8188501, 18680073, 16060676, 7591599,
    85927488, 17534667, 2385349, 32185599, 10003746, 38241107,
    137108687, 17682200, 54214396, 42415645, 17691732, 57484276,
    1897102, 72190035, 55672077, 33162763, 24983797, 97996883,
    14618414,
)


def base6_digits_int(n: int) -> tuple[int, ...]:
    if n == 0:
        return ()
    return (n % 6,) + base6_digits_int(n // 6)


def base6_p2_q3_s6(n: int) -> tuple[int, int, int]:
    ds = base6_digits_int(n)
    p2 = sum(map(lambda d: d % 2, ds))
    q3 = sum(map(lambda d: d // 2, ds))
    s6 = sum(ds)
    assert s6 == p2 + 2 * q3
    return p2, q3, s6


def base6_de_bruijn_54_vec(n: int) -> np.ndarray:
    ds = base6_digits_int(n)
    arr = np.zeros(54, dtype=np.int64)

    def add_digit(a: np.ndarray, d: int) -> np.ndarray:
        a[d] += 1
        return a

    def add_pair(a: np.ndarray, idx: int) -> np.ndarray:
        a[6 + ds[idx] * 6 + ds[idx + 1]] += 1
        return a

    reduce(add_digit, ds, arr)
    reduce(add_pair, range(max(0, len(ds) - 1)), arr)
    if ds:
        arr[42 + ds[0]] += 1
        arr[48 + ds[-1]] += 1
    return arr


def verify_phase57_inventions() -> None:
    print("\n=== Phase 57: Base-6 CRT/De Bruijn (B-16), Golden-Ratio BK (B-17), & Koopman Moments (B-18) ===")

    # 1. Frontier 1: Base-6 CRT channels + 3n-1/5n+1 foil breaks + anagram s_8 + 31-seed B-16 Farkas ray
    def check_b6_step(n: int) -> None:
        p2_n, _, s6_n = base6_p2_q3_s6(n)
        if n % 2 == 0:
            _, _, s6_h = base6_p2_q3_s6(n // 2)
            assert 2 * s6_h == s6_n + 5 * p2_n
        _, _, s6_31 = base6_p2_q3_s6(3 * n + 1)
        assert 2 * s6_31 == s6_n + 5 * p2_n + 2

    tuple(map(check_b6_step, range(1, 200)))

    def cycle_b6_balance(xs: tuple[int, ...], ws: tuple[int, ...]) -> tuple[int, int]:
        even_items = tuple(filter(lambda p: p[1] == 0, zip(xs, ws)))
        odd_items = tuple(filter(lambda p: p[1] == 1, zip(xs, ws)))
        lhs = 2 * sum(map(lambda p: base6_p2_q3_s6(p[0])[1], even_items)) + 3 * sum(
            map(lambda p: base6_p2_q3_s6(p[0])[1], odd_items)
        )
        rhs = (
            4 * sum(map(lambda p: base6_p2_q3_s6(p[0])[0], even_items))
            + sum(map(lambda p: base6_p2_q3_s6(p[0])[0], odd_items))
            + 5 * sum(map(lambda p: base6_p2_q3_s6(3 * p[0] + 1)[0], odd_items))
            + sum(ws)
        )
        return lhs, rhs

    assert operator.eq(*cycle_b6_balance((1, 2), (1, 0)))
    assert not operator.eq(*cycle_b6_balance((5, 7, 10), (1, 1, 0)))
    assert not operator.eq(*cycle_b6_balance((13, 33, 83, 208, 104, 52, 26), (1, 1, 1, 0, 0, 0, 0)))

    s8 = 2 * (6 ** 11) - 113
    s8_next, v8 = gen_syracuse_int(3, 1, s8)
    assert s8 == 725_593_999 > CUTOFF_134M and v8 == 1 and s8_next == 1_088_390_999 > s8
    assert sorted(base6_digits_int(s8)) == sorted(base6_digits_int(s8_next))

    def check_b16_seed(pair: tuple[int, int]) -> np.ndarray:
        s, w = pair
        sn, v = gen_syracuse_int(3, 1, s)
        assert s > CUTOFF_134M and s % 2 == 1 and v == 1 and sn > s and sn < 6 ** 16 and w > 0
        return w * (base6_de_bruijn_54_vec(sn) - base6_de_bruijn_54_vec(s))

    b16_sum = reduce(operator.add, map(check_b16_seed, zip(B16_SEEDS, B16_WEIGHTS)))
    assert np.all(b16_sum == 0), f"B-16 Farkas failure: {b16_sum}"
    print("  [B-16] Base-6 CRT laws, 4-foil breaks, s_8 anagram, and 31-seed 54-dim Farkas ray PASSED.")

    # 2. Frontier 2: Breuil-Kisin Golden-Ratio Contraction & B-17 Spectrum Check
    phi = (1 + sp.sqrt(5)) / 2
    x_sym = sp.Symbol("x")

    def bin_poly_sp(n: int):
        if n == 0:
            return sp.Integer(0)
        return sp.Integer(n % 2) + x_sym * bin_poly_sp(n // 2)

    def check_golden(n: int, expect_sign: int) -> None:
        sn, _ = gen_syracuse_int(3, 1, n)
        diff = sp.simplify(bin_poly_sp(sn).subs(x_sym, phi) - bin_poly_sp(n).subs(x_sym, phi))
        val = complex(diff.evalf(50)).real
        if expect_sign < 0:
            assert val < -1e-9
        elif expect_sign == 0:
            assert abs(val) < 1e-30

    check_golden(5, -1)
    check_golden(13, -1)
    check_golden((1 << 28) + 5, -1)
    check_golden((1 << 28) + 25, -1)
    check_golden((1 << 28) + 1, 0)
    assert sp.simplify((1 + x_sym) * bin_poly_sp(5) - 1 - x_sym * bin_poly_sp(7)) == 0
    print("  [B-17] Golden-Ratio Breuil-Kisin contractions (v>=3 & high-carry v=2) & 2^B+1 tie PASSED.")

    # 3. Frontier 3: Koopman quadratic syzygy, foil breaks, and 23/895 variance bound
    def check_koopman_word(label: str, w: tuple[int, ...]) -> None:
        s_len = len(w)
        a_cnt = sum(w)
        d_val = (2 ** s_len) - (3 ** a_cnt)
        cs = tuple(map(lambda r: word_c(s_len, rotate_word(r, w)), range(s_len)))
        e_idx = tuple(filter(lambda k: w[k] == 0, range(s_len)))
        o_idx = tuple(filter(lambda k: w[k] == 1, range(s_len)))
        lhs2 = 3 * sum(map(lambda k: cs[k] ** 2, e_idx)) - 5 * sum(map(lambda k: cs[k] ** 2, o_idx))
        rhs2 = 6 * d_val * sum(map(lambda k: cs[k], o_idx)) + a_cnt * (d_val ** 2)
        assert lhs2 == rhs2
        if label == "ghost-5/7":
            assert lhs2 % (d_val ** 2) != 0
        elif label == "3n-1-cycle5":
            assert lhs2 % (d_val ** 2) != 0
        elif label == "christoffel-27-17":
            m1_o = sum(map(lambda k: sp.Rational(cs[k], d_val), o_idx))
            m2_o = sum(map(lambda k: sp.Rational(cs[k], d_val) ** 2, o_idx))
            assert 895 * a_cnt * m2_o > 918 * (m1_o ** 2)

    check_koopman_word("ghost-5/7", (1, 1, 0, 0))
    check_koopman_word("3n-1-cycle5", (1, 0, 1, 1, 0))
    w27 = tuple(map(lambda k: ((k + 1) * 17) // 27 - (k * 17) // 27, range(27)))
    check_koopman_word("christoffel-27-17", w27)
    print("  [B-18] Koopman quadratic syzygy, 4-foil breaks, and 23/895 odd variance bound PASSED.")


B20_SEEDS = (
    150031739, 157801031, 166812611, 447500555,
    504982019, 507702071, 512577095,
)

B20_WEIGHTS = (236, 346, 193, 6, 206, 218, 543)


def base3_digits_int(n: int) -> tuple[int, ...]:
    if n == 0:
        return ()
    return (n % 3,) + base3_digits_int(n // 3)


def base3_sum_int(n: int) -> int:
    return sum(base3_digits_int(n))


def base3_count2_int(n: int) -> int:
    return sum(filter(lambda d: d == 2, base3_digits_int(n))) // 2


def base3_double_carries(k: int, carry: int = 0) -> int:
    if k == 0 and carry == 0:
        return 0
    nc = (2 * (k % 3) + carry) // 3
    return nc + base3_double_carries(k // 3, nc)


def base3_de_bruijn_18_vec(n: int) -> np.ndarray:
    ds = base3_digits_int(n)
    arr = np.zeros(18, dtype=np.int64)

    def add_digit(a: np.ndarray, d: int) -> np.ndarray:
        a[d] += 1
        return a

    def add_pair(a: np.ndarray, idx: int) -> np.ndarray:
        a[3 + ds[idx] * 3 + ds[idx + 1]] += 1
        return a

    reduce(add_digit, ds, arr)
    reduce(add_pair, range(max(0, len(ds) - 1)), arr)
    if ds:
        arr[12 + ds[0]] += 1
        arr[15 + ds[-1]] += 1
    return arr


def eisenstein_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


def omega_pow(k: int) -> tuple[int, int]:
    r = k % 3
    return (1, 0) if r == 0 else ((0, 1) if r == 1 else (-1, -1))


def bin_eisen(n: int) -> tuple[int, int]:
    if n == 0:
        return (0, 0)
    rec = eisenstein_mul((0, 1), bin_eisen(n // 2))
    return ((n % 2) + rec[0], rec[1])


def verify_phase58_inventions() -> None:
    print("\n=== Phase 58: Eisenstein Scattering/Unit-Circle (B-19), Base-3 Kummer/Ising (B-20), & Coarse Quasi-Orbits (B-21) ===")

    # 1. Frontier 1 (B-19): Eisenstein (2 - omega) divisibility, 4-foil breaks, & bit-reversal infinite family
    def check_eisen_step(n: int) -> None:
        sn, v = gen_syracuse_int(3, 1, n)
        p_in = bin_eisen(n)
        p_out = bin_eisen(sn)
        t1 = eisenstein_mul((1, 1), p_in)
        t2 = eisenstein_mul(omega_pow(v), p_out)
        lhs = (t1[0] + 1 - t2[0], t1[1] - t2[1])
        assert (lhs[0] + 2 * lhs[1]) % 7 == 0 and (3 * lhs[0] - lhs[1]) % 7 == 0

    tuple(map(check_eisen_step, range(1, 200, 2)))

    def eisen_lhs_pair(n: int, sn: int, v: int) -> tuple[int, int]:
        t1 = eisenstein_mul((1, 1), bin_eisen(n))
        t2 = eisenstein_mul(omega_pow(v), bin_eisen(sn))
        return (t1[0] + 1 - t2[0], t1[1] - t2[1])

    minus_5 = eisen_lhs_pair(5, 7, 1)
    five_13 = eisen_lhs_pair(13, 33, 1)
    assert (minus_5[0] + 2 * minus_5[1]) % 7 != 0
    assert (five_13[0] + 2 * five_13[1]) % 7 != 0

    def check_bitrev(k: int) -> None:
        assert (44 * (16 ** (k + 1)) - 9) % 5 == 0
        nk = (44 * (16 ** (k + 1)) - 9) // 5
        sn, v = gen_syracuse_int(3, 1, nk)
        assert v == 1 and sn == (66 * (16 ** (k + 1)) - 11) // 5 and sn > nk
        assert bin(sn)[2:] == bin(nk)[2:][::-1]

    tuple(map(check_bitrev, range(7)))
    assert (44 * (16 ** 7) - 9) // 5 == 2_362_232_011 > CUTOFF_134M
    print("  [B-19] Eisenstein (2-omega) scattering, 4-foil breaks, & bitRevSeed family PASSED.")

    # 2. Frontier 2 (B-20): Base-3 Kummer doubling-carry, B-20a 3n-1 trap, count2 foil breaks, anagram & 7-seed Ising ray
    def check_base3_step(n: int) -> None:
        sn, v = gen_syracuse_int(3, 1, n)
        tn = (3 * n + 1) // 2
        assert base3_sum_int(3 * n + 1) == base3_sum_int(n) + 1
        assert base3_count2_int(3 * n + 1) == base3_count2_int(n)
        assert 2 * base3_sum_int(tn) == base3_sum_int(n) + 1 + 2 * base3_double_carries(tn)
        assert base3_sum_int(n) + 1 <= (1 << v) * base3_sum_int(sn)
        if n % 3 != 0:
            assert base3_sum_int(3 * n - 1) == base3_sum_int(n) + 1

    tuple(map(check_base3_step, range(1, 300, 2)))
    assert base3_count2_int(3 * 7 - 1) != base3_count2_int(7)
    assert base3_count2_int(5 * 13 + 1) != base3_count2_int(13)
    assert base3_sum_int(5 * 83 + 1) != base3_sum_int(83) + 1

    def check_base3_anagram(k: int) -> None:
        assert (1404 * (81 ** k) + 71) % 5 == 0
        nk = (1404 * (81 ** k) + 71) // 5
        sn, v = gen_syracuse_int(3, 1, nk)
        assert v == 1 and sn == (2106 * (81 ** k) + 109) // 5 and sn > nk
        assert sorted(base3_digits_int(nk)) == sorted(base3_digits_int(sn))

    tuple(map(check_base3_anagram, range(7)))
    assert (1404 * (81 ** 6) + 71) // 5 > CUTOFF_134M

    def check_b20_seed(pair: tuple[int, int]) -> np.ndarray:
        s, w = pair
        sn, v = gen_syracuse_int(3, 1, s)
        assert s > CUTOFF_134M and s % 2 == 1 and v == 1 and sn > s and sn < 3 ** 22 and w > 0
        return w * (base3_de_bruijn_18_vec(sn) - base3_de_bruijn_18_vec(s))

    b20_sum = reduce(operator.add, map(check_b20_seed, zip(B20_SEEDS, B20_WEIGHTS)))
    assert np.all(b20_sum == 0), f"B-20 Farkas failure: {b20_sum}"
    print("  [B-20] Base-3 Kummer identity, B-20a 3n-1 trap, count2 breaks, anagram, & 7-seed Farkas ray PASSED.")

    # 3. Frontier 3 (B-21): Dedekind-Euclidean remainder reciprocity on ghostWord57
    w_ghost = (1, 1, 0, 0)
    d_ghost = 7
    cs_ghost = tuple(map(lambda r: word_c(4, rotate_word(r, w_ghost)), range(4)))
    q_ghost = tuple(map(lambda c: c // d_ghost, cs_ghost))
    r_ghost = tuple(map(lambda c: c % d_ghost, cs_ghost))
    lhs_rec = sum(map(lambda k: r_ghost[k], filter(lambda k: w_ghost[k] == 1, range(4)))) - sum(
        map(lambda k: r_ghost[k], filter(lambda k: w_ghost[k] == 0, range(4)))
    )
    rhs_rec = d_ghost * (
        sum(map(lambda k: q_ghost[k], filter(lambda k: w_ghost[k] == 0, range(4))))
        - sum(map(lambda k: q_ghost[k] + 1, filter(lambda k: w_ghost[k] == 1, range(4))))
    )
    assert lhs_rec == rhs_rec and sum(r_ghost) == 18 > 0
    print("  [B-21] Dedekind-Euclidean remainder reciprocity & ghostWord57 residue sum=18 PASSED.")


def main() -> None:
    verify_4_foils_and_witnesses()
    verify_track_b()
    verify_track_a()
    verify_track_c()
    verify_phase57_inventions()
    verify_phase58_inventions()
    print("\nWALL_CLIMBING_LAB_ALL_PASSED")


if __name__ == "__main__":
    main()
