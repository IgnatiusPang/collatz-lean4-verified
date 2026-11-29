#!/usr/bin/env python3
"""
Loop-free exact "Lean-weights" model of the chained two-rise (AllPairs) cycle cascade.

Every inequality mirrors a Lean lemma of CollatzLean (nothing here is a Lean proof):
  * caps      : runCapChain / teleSumRem / computeEnvCap / checkCapClear   (ChainOfMinimaHercher.lean)
                highExcursionCapK / lowCapCheck_64e                         (ExcursionCascade26 / 28Cond)
  * squeeze   : weighted_two_tier_squeeze   2^S (2^K - (c (q - 1) + m)) <= 3^A 2^K,  2^K <= q X0
  * advance   : cf_unimodular_advance       hOv 2 pU mm < M,  hRay M/(M - mm) < 2^qU/3^pU,
                conclusion (a_next + 1) pU + pL <= A  (= next upper record of S ln2 - A ln3 after U)
  * lift      : cycle_totalOdd_le_tele485   ratio(m) (E + 1) < A  =>  2^E <= x_min + 1
  * closure   : Part D of ExcursionCascade28Cond   A <= ratio(m) (c6 + 1 + 30 bitLen(A)^2)  is absurd,
                or laurent_tele_contradiction      ratio(m) (b0 + 1) < A.
Chain links use the exact two-rise maxima all_pairs_smax / next_k of primitive_hercher_opt.py.
"""

import ast
import pathlib
import sys
import time
from bisect import bisect_left, bisect_right
from decimal import Decimal
from functools import lru_cache, reduce
from itertools import chain as ichain, product

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import primitive_hercher_opt as pho  # noqa: E402

T0 = time.time()
CAP_LEN = 128
CHAIN_KLIM = 1100
SDW_FLOOR = 190537


# ---------------------------------------------------------------------------
# Upper records with the (pL, qL, a_next) data needed by cf_unimodular_advance
# ---------------------------------------------------------------------------

def build_records(terms):
    """Rows (A, S, is_convergent, A_L, S_L, a_next); U = (A, S) upper, L = previous (lower) convergent."""
    nxt = terms[1:] + [0]

    def step(st, ia):
        n, a = ia
        recs, s2, a2, s1, a1 = st
        new = list(map(lambda j: (a2 + j * a1, s2 + j * s1, j == a, a1, s1, nxt[n] if j == a else 0),
                       range(1, a + 1))) if n % 2 == 1 else []
        return (recs + new, s1, a1, a * s1 + s2, a * a1 + a2)
    return reduce(step, enumerate(terms), ([], 0, 1, 1, 0))[0]


RECS = build_records(pho.cf_terms(pho.GAMMA, 80))
REC_A = list(map(lambda r: r[0], RECS))
REC_LAM = list(map(lambda r: pho.lam(r[0], r[1]), RECS))
REC_NEGX = list(map(lambda x: -(x * (1 + x / 2)), REC_LAM))
CONV_IDX = list(filter(lambda i: RECS[i][2], range(len(RECS))))


def verify_records():
    assert REC_A == pho.REC_A
    assert all(map(lambda r: r[3] * r[1] == r[0] * r[4] + 1, RECS)), "det pL qU = pU qL + 1"
    assert all(map(lambda i: REC_A[i + 1] == (RECS[i][5] + 1) * RECS[i][0] + RECS[i][3],
                   range(len(RECS) - 1))), "conclusion (a_next + 1) pU + pL is the next record"
    small = list(filter(lambda r: r[0] < 3000, RECS))
    assert all(map(lambda r: 3 ** r[0] < 2 ** r[1] and 2 ** r[4] < 3 ** r[3], small))
    assert all(map(lambda r: 2 ** (r[5] * r[1] + r[4]) < 3 ** (r[5] * r[0] + r[3]), small)), "hMult"
    return len(RECS)


def advance(M, mm, semi):
    """Largest admissible U (hOv and hRay); returns (A_new, record index of U) or None."""
    if mm <= 0 or 2 * mm >= M:
        return None
    t = Decimal(mm) / Decimal(M - mm)
    n_ray = bisect_left(REC_NEGX, -t)
    n_ov = bisect_right(REC_A, (M - 1) // (2 * mm))
    i = min(n_ray, n_ov, len(RECS) - 1) - 1
    i2 = i if semi else (CONV_IDX[bisect_right(CONV_IDX, i) - 1] if bisect_right(CONV_IDX, i) > 0 else -1)
    return (REC_A[i2 + 1], i2) if i2 >= 0 else None


# ---------------------------------------------------------------------------
# Lean cap functions (verbatim transcriptions)
# ---------------------------------------------------------------------------

def tele_tail_sum(E, rem):
    def step(st, _):
        e2 = (485 * st[0] + 126) // 306
        return (e2, st[1] + e2)
    return reduce(step, range(rem), (E, 0))[1]


def tele_sum_rem(k, rem):
    return 0 if rem == 0 else (k - 1) + tele_tail_sum(k, rem - 1)


def run_cap_chain(ch, k, rem):
    if rem == 0:
        return 0
    if rem == 1:
        return k - 1
    if not ch or ch[0][0] != k:
        return tele_sum_rem(k, rem)
    return ch[0][1] + run_cap_chain(ch[1:], ch[0][2], rem - 2)


def compute_env_cap(ch, k0, m_max):
    def step(acc, r):
        base = run_cap_chain(ch, k0, r + 1)
        comb = max(map(lambda i: acc[i] + acc[r - i] - (k0 - 1), range(1, r // 2 + 1)), default=0)
        return acc + [max(base, comb)]
    return tuple(reduce(step, range(1, m_max + 1), [k0 - 1]))


def check_env_cap_struct(ch, k0, cap):
    n = len(cap)
    base = all(map(lambda r: run_cap_chain(ch, k0, r + 1) <= cap[r], range(n)))
    sup = all(map(lambda ij: ij[0] + ij[1] >= n or cap[ij[0]] + cap[ij[1]] <= (k0 - 1) + cap[ij[0] + ij[1]],
                  product(range(n), range(n))))
    return n > 0 and cap[0] == k0 - 1 and base and sup


@lru_cache(maxsize=None)
def high_exc_cap(a_max, j):
    return 0 if j == 0 else (485 * high_exc_cap(a_max, j - 1) + (485 * a_max + 306)) // 306


def c_bound_env(cap, m, k0, A_floor):
    """Least c with checkCapClear cap m c k0 A_floor = true."""
    bad = next(filter(lambda h: (m - h - 1) * (k0 - 1) + cap[h] >= A_floor, range(m)), None)
    return 0 if bad is None else m - bad


def c_bound_single(m, K, A_floor):
    """Least c with lowCapCheck_64e m c (K - 1) A_floor = true."""
    a = K - 1
    bad = next(filter(lambda h: (m - h) * a + high_exc_cap(a, h) >= A_floor, range(m)), None)
    return 0 if bad is None else m - bad


@lru_cache(maxsize=None)
def exact_chain(k0, length):
    """ChainSpec [(K, S, K'), ...] of exact two-rise maxima, truncated once K exceeds CHAIN_KLIM."""
    def step(st, _):
        ch, k = st
        if k is None or k > CHAIN_KLIM:
            return (ch, None)
        s = pho.all_pairs_smax(k)
        kn = pho.next_k(k, s)
        return (ch + ((k, s, kn),), kn)
    return reduce(step, range(length), ((), k0))[0]


@lru_cache(maxsize=None)
def exact_chain_ext(k0, length):
    """As exact_chain without the CHAIN_KLIM truncation (used for two trend rows only)."""
    def step(st, _):
        s = pho.all_pairs_smax(st[1])
        kn = pho.next_k(st[1], s)
        return (st[0] + ((st[1], s, kn),), kn)
    return reduce(step, range(length), ((), k0))[0]


@lru_cache(maxsize=None)
def env_cap_exact(k0, length):
    return compute_env_cap(exact_chain(k0, length), k0, CAP_LEN - 1)


@lru_cache(maxsize=None)
def cap_of(ch, k0):
    return compute_env_cap(ch, k0, CAP_LEN - 1)


LEAN_CHAINS = {
    "pairs80Chain": ((80, 84, 128), (128, 135, 205), (205, 209, 326), (326, 332, 519)),
    "pairs85Chain": ((85, 91, 137), (137, 143, 219), (219, 223, 348), (348, 356, 555), (555, 567, 885)),
    "tier69": ((69, 73, 110), (110, 115, 176), (176, 183, 282), (282, 288, 451)),
}


def join_chain(k0, j, name):
    """j >= 1 new exact links from k0, last K' padded up to the first already-certified Lean link."""
    pre = exact_chain(k0, j)
    tail = tuple(filter(lambda t: t[0] >= pre[-1][2], LEAN_CHAINS[name]))
    return (pre[:-1] + ((pre[-1][0], pre[-1][1], tail[0][0]),) + tail) if tail else pre


def chain_valid(ch):
    """Exact AllPairs maxima below the listed S, NextKSpec, and link continuity."""
    return (all(map(lambda t: pho.all_pairs_smax(t[0]) <= t[1] and 3 ** t[1] * ((1 << t[0]) + 2) < (1 << (t[1] + 2 + t[2])), ch))
            and all(map(lambda i: ch[i][2] == ch[i + 1][0], range(len(ch) - 1))))


# ---------------------------------------------------------------------------
# Closure thresholds
# ---------------------------------------------------------------------------

@lru_cache(maxsize=None)
def kill_part_d(m):
    """Least A0 such that every A >= A0 violates A <= ratio (c6 + 1 + 30 bitLen(A)^2) (28Cond Part D)."""
    ratio = pho.tele_ratio(m)
    c6 = 6 if m <= 64 else 7

    def worst(b):
        t = ratio * (c6 + 1 + 30 * b * b)
        return (min(t, (1 << b) - 1) + 1) if t >= (1 << (b - 1)) else 0
    return max(max(map(worst, range(1, 400))), 11801)


@lru_cache(maxsize=None)
def kill_general(m):
    """laurent_tele_contradiction: ratio (b0 + 1) < A with the least admissible (E_cm, e0, b0)."""
    ratio = pho.tele_ratio(m)
    e_cm = ratio.bit_length()

    def ok(e0):
        b0 = 30 * (e_cm + e0 + 1) ** 2 + 10
        return b0 <= (1 << e0) and 30 * (e_cm + e0 + 2) ** 2 + 9 < (1 << e0)
    e0 = next(filter(ok, range(1, 200)))
    b0 = 30 * (e_cm + e0 + 1) ** 2 + 10
    return (max(ratio * (b0 + 1) + 1, 11801), e_cm, e0, b0)


def kill(m):
    return min(kill_part_d(m), kill_general(m)[0]) if m < 128 else kill_general(m)[0]


# ---------------------------------------------------------------------------
# Cascade
# ---------------------------------------------------------------------------

def q_of(K, X0):
    return -((-(1 << K)) // X0)


def stage_env(m, X0, cfg, A, semi):
    """cfg = (kind, K, L, chain-override or None). Returns dict or None."""
    kind, K, L, ch = cfg
    q = q_of(K, X0)
    cap = None if kind == "single" else (env_cap_exact(K, L) if ch is None else cap_of(ch, K))
    c = c_bound_single(m, K, A) if kind == "single" else c_bound_env(cap, m, K, A)
    mm = c * (q - 1) + m
    adv = advance(1 << K, mm, semi)
    return None if adv is None else dict(kind=kind, K=K, L=L, q=q, c=c, mm=mm, M=1 << K, A=adv[0], u=adv[1], Aprev=A)


def stage_floor(m, X0, semi):
    adv = advance(X0 + 1, m, semi)
    return None if adv is None else dict(kind="floor", K=None, L=0, q=1, c=0, mm=m, M=X0 + 1, A=adv[0], u=adv[1], Aprev=1)


def stage_tele(m, A, semi):
    E = (A - 1) // pho.tele_ratio(m) - 1
    adv = advance(1 << E, m, semi) if E >= 8 else None
    return None if adv is None else dict(kind="tele", K=E, L=0, q=1, c=0, mm=m, M=1 << E, A=adv[0], u=adv[1], Aprev=A)


def cascade(m, X0, cfgs, semi, a_start):
    """Greedy (optimal: every stage is monotone in the incoming floor). Returns (closed, A, trace)."""
    AK = kill(m)
    st0 = stage_floor(m, X0, semi)
    A0 = max(a_start, st0["A"] if st0 else 1)
    tr0 = [st0] if (st0 and st0["A"] > a_start) else []

    def go(A, trace, fuel):
        if A >= AK or fuel == 0:
            return (A >= AK, A, trace)
        opts = list(filter(None, ichain([stage_tele(m, A, semi)], map(lambda g: stage_env(m, X0, g, A, semi), cfgs))))
        best = max(opts, key=lambda d: (d["A"], -d["mm"]), default=None)
        if best is None or best["A"] <= A:
            return (False, A, trace)
        return go(best["A"], trace + [best], fuel - 1)
    return go(A0, tr0, 200)


def max_m(X0, cfgs, semi, a_start, m_lo, m_hi):
    """Largest m in [m_lo, m_hi] such that the cascade closes for that m (None if m_lo fails)."""
    bad = next(filter(lambda m: not cascade(m, X0, cfgs, semi, a_start)[0], range(m_lo, m_hi + 1)), m_hi + 1)
    return bad - 1 if bad > m_lo else None


def fmt_stage(d):
    r = RECS[d["u"]]
    lamU = REC_LAM[d["u"]]
    t = Decimal(d["mm"]) / Decimal(d["M"] - d["mm"])
    Mtxt = f"2^{d['K']}" if d["kind"] != "floor" else f"{d['M']}"
    return (f"    [{d['kind']:<6s}] A_prev >= {d['Aprev']:,d}  M = {Mtxt}  q = {d['q']}  c <= {d['c']}  "
            f"mm = c(q-1)+m = {d['mm']}\n"
            f"             U = pU/qU = {r[0]}/{r[1]} ({'convergent' if r[2] else 'semiconvergent'}), "
            f"L = pL/qL = {r[3]}/{r[4]}, a_next = {r[5]}\n"
            f"             hOv 2 pU mm / M = {float(Decimal(2 * r[0] * d['mm']) / Decimal(d['M'])):.4f} < 1;  "
            f"hRay mm/(M-mm) = {float(t):.6e} < 2^qU/3^pU - 1 = {float(lamU * (1 + lamU / 2)):.6e} "
            f"(margin x{float(lamU / t):.3f})\n"
            f"             =>  A >= (a_next+1) pU + pL = {d['A']:,d}")


def stuck_report(m, X0, cfgs, semi, A, top):
    """Best `top` configurations at the stuck floor A: what the next record would need."""
    i_next = bisect_right(REC_A, A)
    need = REC_LAM[i_next - 1] if i_next > 0 else None

    def row(g):
        kind, K, L, ch = g
        q = q_of(K, X0)
        cap = None if kind == "single" else (env_cap_exact(K, L) if ch is None else cap_of(ch, K))
        c = c_bound_single(m, K, A) if kind == "single" else c_bound_env(cap, m, K, A)
        mm = c * (q - 1) + m
        t = Decimal(mm) / Decimal((1 << K) - mm) if mm < (1 << K) else Decimal(10)
        return (t, kind, K, L, q, c, mm)
    rows = sorted(map(row, cfgs))[:top]
    head = (f"    stuck at A >= {A:,d}; to advance, hRay needs mm/(M-mm) < Lambda(U = {REC_A[i_next - 1]:,d}) "
            f"= {float(need):.6e}")
    return head + "\n" + "\n".join(map(
        lambda r: f"      {r[1]:<6s} K={r[2]:<3d} L={r[3]} q={r[4]:<12d} c<={r[5]:<3d} mm={r[6]:<14d} "
                  f"mm/(M-mm)={float(r[0]):.6e}  (x{float(r[0] / need):.3f} too large)", rows))


# ---------------------------------------------------------------------------
# Calibration replays of the two kernel-checked Lean cascades
# ---------------------------------------------------------------------------

def replay(label, m, M, mm, A_new_lean):
    """Check hOv / hRay for the Lean stage whose conclusion is A_new_lean (U = previous record)."""
    j = REC_A.index(A_new_lean)
    r = RECS[j - 1]
    t = Decimal(mm) / Decimal(M - mm)
    x = REC_LAM[j - 1] * (1 + REC_LAM[j - 1] / 2)
    ok = r[2] and 2 * r[0] * mm < M and t < x
    print(f"    replay {label:<28s} U={r[0]} mm={mm} hOv={2 * r[0] * mm < M} hRay={t < x} "
          f"(margin x{float(x / t):.3f}) -> A >= {A_new_lean:,d} : {'OK' if ok else 'FAIL'}")
    return ok


def calibrate_28():
    X0 = (1 << 28) + 1
    print("=== Calibration (i): floor 2^28, single-circuit cap (ExcursionCascade28Cond), K = 38, q = 2^10 ===")
    assert q_of(38, X0) == 1024
    c13 = c_bound_single(29, 38, 190537)
    c15 = c_bound_single(29, 38, 10781274)
    print(f"    lowCapCheck: c(A>=190537) = {c13} (Lean 12), c(A>=10781274) = {c15} (Lean 3)")
    ok = [c13 <= 12, c15 <= 3,
          replay("stage13 (c=12)", 29, 1 << 38, 12 * 1023 + 29, 10781274),
          replay("stage15 (c=3)", 29, 1 << 38, 3 * 1023 + 29, 64497107),
          64497107 > pho.tele_ratio(29) * 40,
          replay("stage19 (2^39 lift)", 29, 1 << 39, 29, 6586818670),
          6586818670 > pho.tele_ratio(29) * 69,
          replay("stage25 (2^68 lift)", 29, 1 << 68, 29, 11571718688839),
          pho.tele_ratio(29) == 1080084, 11571718688839 >= kill_part_d(29)]
    print(f"    Part D kill threshold A_kill(29) = {kill_part_d(29):,d} (Lean enters with 11,571,718,688,839)")
    single = lambda ks: list(map(lambda K: ("single", K, 0, None), ks))
    r38 = list(map(lambda m: cascade(m, X0, single([38]), False, SDW_FLOOR), [29, 30]))
    rall = list(map(lambda m: cascade(m, X0, single(range(29, 80)), True, SDW_FLOOR), [29, 30]))
    print(f"    model, single cap K=38 only, convergents only : m=29 closes {r38[0][0]}, m=30 closes {r38[1][0]}")
    print(f"    model, single cap any K in 29..79, semiconv.  : m=29 closes {rall[0][0]}, m=30 closes {rall[1][0]}")
    print("    m = 29 trace (K = 38 only):")
    print("\n".join(map(fmt_stage, r38[0][2])))
    print("    m = 30 obstruction (single-circuit caps, every K in 29..79):")
    print(stuck_report(30, X0, single(range(29, 80)), True, rall[1][1], 4))
    good = all(ok) and r38[0][0] and not r38[1][0] and rall[0][0] and not rall[1][0]
    print(f"    CALIBRATION (i): {'PASS' if good else 'FAIL'}  (29 closes, 30 does not, Lean stage numbers reproduced)")
    return good


def calibrate_68():
    X0 = (1 << 68) + 1
    ch = ((80, 84, 128), (128, 135, 205), (205, 209, 326), (326, 332, 519))
    print("\n=== Calibration (ii): floor 2^68, pairs80Chain, K = 80, q = 4096 (ChainOfMinimaHercher) ===")
    assert q_of(80, X0) == 4096
    assert all(map(lambda t: pho.all_pairs_smax(t[0]) <= t[1] and pho.next_k(t[0], t[1]) <= t[2], ch))
    print("    exact S(K) / next_k vs Lean chain: " + ", ".join(map(
        lambda t: f"K={t[0]}: S={pho.all_pairs_smax(t[0])} (Lean {t[1]}), K'={pho.next_k(t[0], pho.all_pairs_smax(t[0]))} "
                  f"(Lean {t[2]})", ch)))
    cap = compute_env_cap(ch, 80, 91)
    assert check_env_cap_struct(ch, 80, cap)
    lean = [(397560349370386783, 11, 4640282259296926456), (4640282259296926456, 6, 27444133206411171953),
            (27444133206411171953, 2, 77692117359936589403), (77692117359936589403, 0, 205632218873398596256),
            (205632218873398596256, 0, 7941964418702608664581)]
    cs = list(map(lambda t: c_bound_env(cap, 92, 80, t[0]), lean))
    print(f"    checkCapClear c bounds: model {cs}  Lean {list(map(lambda t: t[1], lean))}")
    ok = ([replay("stage0 (floor, mm=111)", 92, X0 + 1, 111, 397560349370386783)]
          + list(map(lambda t: replay(f"envCap c={t[1]}", 92, 1 << 80, t[1] * 4095 + 92, t[2]), lean))
          + [7941964418702608664581 > pho.tele_ratio(92) * 1841,
             replay("tele lift K=1840 (K_chk 120)", 92, 1 << 120, 92, 1752190149218482586763461),
             1752190149218482586763461 > pho.tele_ratio(92) * 200001]
          + list(map(lambda i: cs[i] <= lean[i][1], range(5))))
    kg = kill_general(92)
    print(f"    kill thresholds m=92: Part-D style {float(kill_part_d(92)):.4e}; laurent_tele_contradiction "
          f"{float(kg[0]):.4e} (E_cm={kg[1]}, e0={kg[2]}, b0={kg[3]}; Lean used 62, 18, 200000)")
    lean_cfg = lambda m: [("env", 80, 4, ch)]
    r = list(map(lambda m: cascade(m, X0, lean_cfg(m), False, 1), [92, 93]))
    print(f"    model, pairs80Chain literal, convergents only: m=92 closes {r[0][0]}, m=93 closes {r[1][0]}")
    rs = list(map(lambda m: cascade(m, X0, lean_cfg(m), True, 1), [92, 93]))
    print(f"    model, pairs80Chain literal, semiconvergents : m=92 closes {rs[0][0]}, m=93 closes {rs[1][0]}")
    cfgs = list(map(lambda t: ("env", t[0], t[1], None), product(range(69, 111), range(0, 6))))
    best = max_m(X0, cfgs, True, 1, 85, 110)
    best_c = max_m(X0, cfgs, False, 1, 85, 110)
    print(f"    model, exact chains K in 69..110, L in 0..5: max m = {best} (semiconv.), {best_c} (convergents only)")
    print("    m = 92 trace (pairs80Chain literal):")
    print("\n".join(map(fmt_stage, r[0][2])))
    print("    m = 93 obstruction (pairs80Chain literal):")
    cap93 = compute_env_cap(ch, 80, 92)
    A93 = r[1][1]
    c93 = c_bound_env(cap93, 93, 80, A93)
    i_next = bisect_right(REC_A, A93)
    t93 = Decimal(c93 * 4095 + 93) / Decimal((1 << 80) - c93 * 4095 - 93)
    print(f"    stuck at A >= {A93:,d}: c <= {c93}, mm/(M-mm) = {float(t93):.6e} vs Lambda(U={REC_A[i_next - 1]:,d}) "
          f"= {float(REC_LAM[i_next - 1]):.6e}")
    good = all(ok) and r[0][0] and not r[1][0]
    print(f"    CALIBRATION (ii): {'PASS' if good else 'FAIL'}  (92 closes, 93 does not with pairs80Chain)")
    return good


# ---------------------------------------------------------------------------
# Search at floor 2^28
# ---------------------------------------------------------------------------

def hensel_cost(K):
    """checkAllPairsRange work: a1 in [1, K), inner checkB1Loop length K - a1, on <= ~2K-bit Nats."""
    return K * (K - 1) // 2


def is_lean_link(t):
    return any(map(lambda ch: any(map(lambda u: u[0] == t[0] and u[1] == t[1], ch)), LEAN_CHAINS.values()))


def search_28():
    X0 = (1 << 28) + 1
    KS = list(range(29, 71))
    LS = list(range(0, 8))
    env = list(map(lambda t: ("env", t[0], t[1], None), product(KS, LS)))
    single = list(map(lambda K: ("single", K, 0, None), KS))
    print("\n=== Search at floor 2^28 (X0 = 2^28 + 1, q = ceil(2^K / X0) = 2^(K-28), start A >= 190537) ===")
    m_all = max_m(X0, env + single, True, SDW_FLOOR, 29, 60)
    m_all_c = max_m(X0, env + single, False, SDW_FLOOR, 29, 60)
    print(f"  all configurations free per stage (K in 29..70, chain length 0..7, + single caps):")
    print(f"    max m = {m_all} (semiconvergent U allowed), {m_all_c} (true convergents only, as existing Lean stages)")

    def by_L(L):
        cf = list(filter(lambda g: g[2] <= L, env)) + single
        return f"L<={L}: {max_m(X0, cf, True, SDW_FLOOR, 29, 60)}"
    print("  max m vs chain length (any K, + single caps): " + ", ".join(map(by_L, LS)))

    def one_cfg(g):
        return max_m(X0, [g], True, SDW_FLOOR, 20, 60)
    grid = dict(map(lambda g: ((g[1], g[2]), one_cfg(g)), env))
    print("  single-configuration proofs (one threshold K = k0, one chain of length L): max m, '--' = below 20")
    print("     K : " + " ".join(map(lambda L: f"L={L}", LS)))
    print("\n".join(map(
        lambda K: f"    {K:>2d} : " + " ".join(map(lambda L: f"{grid[(K, L)] if grid[(K, L)] is not None else '--':>3}", LS)),
        KS)))
    best_single = max(filter(None, grid.values()))
    winners = sorted(filter(lambda kl: grid[kl] == best_single, grid), key=lambda kl: (kl[1], kl[0]))
    print(f"  best single-configuration m = {best_single}; achieved by (K, L) in {winners}")
    conv_grid = dict(map(lambda kl: (kl, max_m(X0, [("env", kl[0], kl[1], None)], False, SDW_FLOOR, 20, 60)), winners))
    print(f"  same winners with true convergents only: {conv_grid}")
    lastK = lambda kl: exact_chain(kl[0], kl[1])[-1][0] if exact_chain(kl[0], kl[1]) else 0

    def cheapest(mt):
        ok = list(filter(lambda kl: grid[kl] is not None and grid[kl] >= mt, grid))
        kl = min(ok, key=lambda kl: (lastK(kl), kl[1], kl[0]), default=None)
        return (f"m<={mt}: none" if kl is None else
                f"m<={mt}: largest AllPairs K = {lastK(kl)} (k0={kl[0]}, {len(exact_chain(*kl))} links "
                f"{list(map(lambda t: t[0], exact_chain(*kl)))})")
    print("  cheapest single-configuration exact chain per target m (minimising the largest AllPairs K to certify):")
    print("\n".join(map(lambda mt: "    " + cheapest(mt), range(29, best_single + 1))))
    print("  (existing kernel-certified AllPairs instances: K = 69..555; chains are truncated above "
          f"K = {CHAIN_KLIM})")
    ext = list(map(lambda L: (L, exact_chain_ext(39, L)), [8, 9]))
    print("  trend beyond the grid (k0 = 39): " + "; ".join(map(
        lambda t: f"{t[0]} links (largest AllPairs K = {t[1][-1][0]}): max m = "
                  f"{max_m(X0, [('env', 39, t[0], t[1])], True, SDW_FLOOR, 20, 60)}", ext)))

    print("  REUSE chains: j new exact links from k0, then padded into an existing kernel-certified Lean chain:")
    assert all(map(chain_valid, LEAN_CHAINS.values()))
    reuse = list(map(lambda t: (t[0], t[1], t[2], join_chain(t[0], t[1], t[2])),
                     product(KS, [1, 2, 3], sorted(LEAN_CHAINS))))
    assert all(map(lambda t: chain_valid(t[3]), reuse))
    rres = list(map(lambda t: (max_m(X0, [("env", t[0], len(t[3]), t[3])], True, SDW_FLOOR, 20, 60) or 0, t), reuse))

    def best_reuse(jn):
        j, name = jn
        sub = list(filter(lambda r: r[1][1] == j and r[1][2] == name, rres))
        top = max(map(lambda r: r[0], sub))
        ks = list(map(lambda r: r[1][0], filter(lambda r: r[0] == top, sub)))
        return f"    {j} new link(s) + {name:<12s}: max m = {top} at k0 in {ks}"
    print("\n".join(map(best_reuse, product([1, 2, 3], sorted(LEAN_CHAINS)))))
    best_r = max(rres, key=lambda r: (r[0], -r[1][1], -r[1][0]))
    best_r1 = max(filter(lambda r: r[1][1] == 1, rres), key=lambda r: (r[0], -r[1][0]))
    two = max(map(lambda L: (max_m(X0, list(filter(lambda g: g[2] == L, env)), True, SDW_FLOOR, 29, 60) or 0, -L), LS))
    print(f"  several thresholds K (each with its own chain of equal length): best m = {two[0]} at L = {-two[1]}")
    return (m_all, best_single, winners, env + single, best_r, best_r1)


def recipe(m, K, L, semi, chain=None, title=""):
    X0 = (1 << 28) + 1
    ch = exact_chain(K, L) if chain is None else chain
    cap = compute_env_cap(ch, K, m - 1)
    assert check_env_cap_struct(ch, K, cap) and chain_valid(ch)
    closed, A, trace = cascade(m, X0, [("env", K, len(ch), ch)], semi, SDW_FLOOR)
    assert closed
    print(title, end="")
    ratio = pho.tele_ratio(m)
    print(f"\n=== Certificate recipe: floor 2^28, m <= {m}, threshold K = k0 = {K}, chain length {len(ch)}, "
          f"q = {q_of(K, X0)}, {'semiconvergents allowed' if semi else 'true convergents only'} ===")
    print(f"  ChainSpec (K, S, K') = {list(ch)}")
    print("  AllPairs facts to prove (allPairs_of_hensel_cuts): " + "; ".join(map(
        lambda t: f"AllPairs {t[0]} {t[1]} [{'ALREADY IN LEAN' if is_lean_link(t) else 'NEW'}; exact max "
                  f"{pho.all_pairs_smax(t[0])}; ~{hensel_cost(t[0])} inner Hensel steps, "
                  f"~{max(0, (t[0] - 1) // 45)} cut points]", ch)))
    print("  NextKSpec margins: " + "; ".join(map(
        lambda t: f"3^{t[1]} (2^{t[0]} + 2) < 2^{t[1] + 2} 2^{t[2]} {3 ** t[1] * ((1 << t[0]) + 2) < (1 << (t[1] + 2 + t[2]))}",
        ch)))
    print(f"  cap = computeEnvCap chain {K} {m - 1} = {list(cap)}")
    print(f"  checkEnvCapStruct: True;  hMX 2^{K} <= q (2^28 + 1): {(1 << K) <= q_of(K, X0) * X0}")
    print("  stages:")
    print("\n".join(map(fmt_stage, trace)))
    b = A.bit_length()
    print(f"  closure: ratio(m) = 485^{m} / (179 306^{m - 1}) + 1 = {ratio};  A_kill = {kill_part_d(m):,d};  "
          f"final A >= {A:,d} (bitLen >= {b});  ratio (7 + 30 {b}^2) = {ratio * (7 + 30 * b * b):,d} < 2^{b - 1} = {1 << (b - 1):,d}: "
          f"{ratio * (7 + 30 * b * b) < (1 << (b - 1))}")
    return trace


def verify_ast_clean(path_str):
    tree = ast.parse(pathlib.Path(path_str).read_text(encoding="utf-8"))
    banned = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    hits = list(filter(lambda node: isinstance(node, banned), ast.walk(tree)))
    assert not hits, f"AST loop/comprehension violation: {hits}"
    print("AST_CLEAN")


def main():
    print(f"records: {verify_records()} upper records, {len(CONV_IDX)} true convergents; "
          f"import {time.time() - T0:.1f}s")
    assert (high_exc_cap(26, 17), high_exc_cap(34, 16)) == (179175, 146873)
    ok1 = calibrate_28()
    ok2 = calibrate_68()
    m_all, m_single, winners, cfgs, best_r, best_r1 = search_28()
    K, L = winners[0]
    recipe(best_r1[0], best_r1[1][0], 0, False, best_r1[1][3], "\n[RECIPE A: one new AllPairs fact, rest reused]")
    X0 = (1 << 28) + 1
    cfgA = [("env", best_r1[1][0], len(best_r1[1][3]), best_r1[1][3])]
    print(f"  binding stage for m = {best_r1[0] + 1} with the RECIPE A chain:")
    print(stuck_report(best_r1[0] + 1, X0, cfgA, False, cascade(best_r1[0] + 1, X0, cfgA, False, SDW_FLOOR)[1], 1))
    assert best_r[0] == best_r1[0], "a longer new prefix would beat RECIPE A: print it"
    recipe(m_single, K, L, False, None, "\n[RECIPE C: best exact chain in the grid]")
    print(f"\n=== Binding stage for m = {m_all + 1} at floor 2^28 (all grid configurations, chains <= 7 links; "
          "longer chains keep adding ~1 to m per link) ===")
    closed, A, trace = cascade(m_all + 1, X0, cfgs, True, SDW_FLOOR)
    assert not closed
    print("\n".join(map(fmt_stage, trace)))
    print(stuck_report(m_all + 1, X0, cfgs, True, A, 8))
    print(f"    A_kill({m_all + 1}) = {kill(m_all + 1):,d}")
    verdict = "HELD" if 31 <= m_all <= 33 else ("EXCEEDED (refuted upward)" if m_all > 33 else "REFUTED (negative)")
    print(f"\nprediction 'faithful model closes m = 31..33 at 2^28': {verdict}: m = {best_r1[0]} with one new AllPairs "
          f"fact + existing Lean chain; {m_single} single exact chain (7 links); {m_all} over the whole grid")
    print(f"calibration: (i) {'PASS' if ok1 else 'FAIL'}, (ii) {'PASS' if ok2 else 'FAIL'};  total {time.time() - T0:.1f}s")
    verify_ast_clean(__file__)
    print("PAIRS28_LEAN_MODEL_DONE" if (ok1 and ok2) else "PAIRS28_LEAN_MODEL_CALIBRATION_FAILED")


if __name__ == "__main__":
    main()
