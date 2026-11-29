#!/usr/bin/env python3
"""
Loop-free exact model: least sieve floor 2^K closing "no nontrivial Collatz cycle with exactly m circuits".

Model (every ingredient is an upper bound that is individually justified; nothing here is a Lean proof):
  * Lambda = S ln2 - A ln3 < sum_i w(x_i),  w(x) = (1 - (2/3)^a) / x,  a = v2(x + 1)  (trough x, run length a).
  * Run caps for r consecutive circuits whose first trough has x + 1 < 2^k:
      STAIR : exact excursion staircase  U -> (3^a U + 2^a) >> (a + 1), a = bitlen(U) - 1, then the
              (485/306) exponent recurrence once U exceeds XLIM bits            [ExcursionCascade26/28Cond];
      PAIR  : Hercher two-rise  a1 + a2 <= S(k) (exact 2-adic Hensel maximum, recomputed here) chained
              PAIR_DEPTH times while k <= PAIR_KLIM, min-ed with STAIR         [ChainOfMinimaHercher].
    Superadditive closure g (as Lean `computeEnvCap`):  c low circuits  =>  A <= (c-1)(k-1) + g[m-c].
  * Cascade: A_low -> first A >= A_low with Lambda(A) < B(A_low); B = min over thresholds
    k in (K, K + THR_SPAN] of  low-part + high-part, and the Lean tele lift x_min + 1 >= 2^E.
    Closed once A_low >= A_kill(m), the EffectiveLaurent23 (30 * bitLen(A)^2) + tele485 contradiction point.
  * Variants:  (a) every low circuit gets the best weight above the floor, every high one the best above 2^k - 1;
               (b) troughs are pairwise distinct odd numbers: top-c / top-(m-c) distinct weights
                   (this dominates the "same run length a => spacing 2^(a+1)" repulsion bound);
               (c) = (b) with floor lifted to the least x > 2^K in an unshielded residue class mod 2^20.
"""

import ast
import pathlib
import sys
import time
from bisect import bisect_left, bisect_right
from decimal import Decimal, getcontext
from functools import lru_cache, reduce
from itertools import accumulate, chain as ichain, groupby

sys.setrecursionlimit(50000)
CTX = getcontext()
CTX.prec = 200
CTX.Emax = 10 ** 15
CTX.Emin = -(10 ** 15)

T0 = time.time()
LN2 = Decimal(2).ln()
LN3 = Decimal(3).ln()
GAMMA = LN3 / LN2
M_MAX = 111
K_MAX = 96
THR_SPAN = 20
PAIR_DEPTH = 8
PAIR_LEAN = 4
PAIR_KLIM = 640
XLIM = 3000
SCAN = 2048
NTOP = M_MAX + 1
INF = 10 ** 400
CONSERVATIVE = [0]


# ---------------------------------------------------------------------------
# Upper records of Lambda_min(A) = ceil(A log2 3) ln2 - A ln3
# ---------------------------------------------------------------------------

def cf_terms(alpha, n):
    def step(st, _):
        ts, x = st
        a = int(x)
        return (ts + [a], Decimal(1) / (x - a))
    return reduce(step, range(n), ([], alpha))[0]


def upper_records(terms):
    """All one-sided best approximations S/A > log2 3: (q[n-2] + j q[n-1], p[n-2] + j p[n-1]), n odd."""
    def step(st, ia):
        n, a = ia
        recs, p2, q2, p1, q1 = st
        new = list(map(lambda j: (q2 + j * q1, p2 + j * p1), range(1, a + 1))) if n % 2 == 1 else []
        return (recs + new, p1, q1, a * p1 + p2, a * q1 + q2)
    return reduce(step, enumerate(terms), ([], 0, 1, 1, 0))[0]


def lam(A, S):
    return Decimal(S) * LN2 - Decimal(A) * LN3


RECS = upper_records(cf_terms(GAMMA, 80))
REC_A = list(map(lambda t: t[0], RECS))
REC_S = list(map(lambda t: t[1], RECS))
REC_L = list(map(lambda t: lam(t[0], t[1]), RECS))
REC_NEGL = list(map(lambda x: -x, REC_L))
SMALL_S = tuple(map(lambda A: (3 ** A).bit_length(), range(SCAN)))
SMALL_L = tuple(map(lambda A: lam(A, SMALL_S[A]), range(SCAN)))
MIN_SMALL_L = min(SMALL_L[1:])


def verify_records():
    assert all(map(lambda x: x > 0, REC_L))
    assert all(map(lambda i: REC_L[i + 1] < REC_L[i] and REC_A[i + 1] > REC_A[i], range(len(RECS) - 1)))
    brute = reduce(
        lambda acc, A: (acc[0] + [A], SMALL_L[A]) if SMALL_L[A] < acc[1] else acc,
        range(1, SCAN), ([], Decimal(10)))[0]
    assert brute == list(filter(lambda A: A < SCAN, REC_A)), brute
    assert all(map(lambda i: REC_S[i] == (3 ** REC_A[i]).bit_length(),
                   filter(lambda i: REC_A[i] < 400000, range(len(RECS)))))
    assert all(map(lambda A: int(Decimal(A) * GAMMA) + 1 == SMALL_S[A], range(1, SCAN)))
    assert set([190537, 10781274, 64497107, 171928773, 397573379]) <= set(REC_A)
    return len(RECS)


# ---------------------------------------------------------------------------
# Unshielded odd residue classes mod 2^20 (w_min_witness rule of six_objects_v6_lab.py)
# ---------------------------------------------------------------------------

def witness(W, r):
    """Least k >= 1 with S_k < W, 3^k < 2^S_k, x_k < r + (2^W - 2^(W - S_k) 3^k); else 0."""
    def go(k, x, s, p3):
        y = 3 * x + 1
        v = (y & -y).bit_length() - 1
        x2, s2, q3 = y >> v, s + v, 3 * p3
        if s2 >= W:
            return 0
        ok = q3 < (1 << s2) and x2 < r + ((1 << W) - (1 << (W - s2)) * q3)
        return (k + 1) if ok else go(k + 1, x2, s2, q3)
    return go(0, r, 0, 1)


def unshielded_mod_2_20():
    parents = list(filter(lambda r: witness(16, r) == 0, range(1, 65536, 2)))
    assert len(parents) == 2904, len(parents)
    kids = ichain.from_iterable(map(lambda r0: map(lambda a: (a << 16) + r0, range(16)), parents))
    out = sorted(filter(lambda r: witness(20, r) == 0, kids))
    assert len(out) == 31731, len(out)
    return out


UNSH = unshielded_mod_2_20()
MIN_U = UNSH[0]


def floor_of(K0, var):
    """Least admissible trough value under SieveFloor(2^K0) (nontrivial cycle: odd, > 2^K0, != 1)."""
    return ((1 << K0) + MIN_U) if (var == "c" and K0 >= 20) else (((1 << K0) + 1) | 1)


# ---------------------------------------------------------------------------
# Run caps: exact staircase and Hercher two-rise (AllPairs) chain
# ---------------------------------------------------------------------------

@lru_cache(maxsize=None)
def stair_prefix(k):
    """P[r] >= sum of run lengths of r consecutive circuits, first trough x + 1 <= 2^k - 1."""
    def step(st, _):
        exact, v, acc = st
        if exact:
            am = v.bit_length() - 1
            nv = (3 ** am * v + (1 << am)) >> (am + 1)
            nacc = acc + [acc[-1] + am]
            return (True, nv, nacc) if nv.bit_length() <= XLIM else (False, nv.bit_length(), nacc)
        return (False, (485 * (v - 1)) // 306 + 1, acc + [acc[-1] + v - 1])
    return tuple(reduce(step, range(M_MAX + 1), (True, (1 << k) - 1, [0]))[2])


@lru_cache(maxsize=None)
def all_pairs_smax(K):
    """Exact max(a1 + a2) over two consecutive circuits starting at x >= 1 with x + 1 < 2^K."""
    def per_a1(a1):
        mb = K - a1
        mod = 1 << mb
        p3 = 3 ** a1
        inv = pow(p3, -1, mod)

        def cand(b):
            d = (((1 - (1 << b)) * inv) % mod) if b < mb else inv
            y = p3 * d - 1
            z = (y >> ((y & -y).bit_length() - 1)) + 1
            return a1 + (z & -z).bit_length() - 1
        return max(map(cand, range(1, mb + 1)))
    return max(K - 2, max(map(per_a1, range(1, K)), default=0))


def next_k(K, S):
    """Least K' with 3^S (2^K + 2) < 2^(S + 2) 2^K' (Lean NextKSpec)."""
    kn = max(1, (3 ** S * ((1 << K) + 2)).bit_length() - S - 2)
    assert 3 ** S * ((1 << K) + 2) < (1 << (S + 2 + kn))
    return kn


@lru_cache(maxsize=None)
def run_cap(k, depth):
    st = stair_prefix(k)
    if depth == 0 or k > PAIR_KLIM:
        return st
    S = all_pairs_smax(k)
    nxt = run_cap(next_k(k, S), depth - 1)
    return tuple(map(lambda r: st[r] if r < 2 else min(st[r], S + nxt[r - 2]), range(len(st))))


@lru_cache(maxsize=None)
def env_cap(k, pairs):
    """Superadditive closure g[r] (r + 1 circuits, first one k-low), as Lean computeEnvCap.
    `pairs` = number of exact two-rise chain links used (0 = STAIR only)."""
    R = run_cap(k, pairs)

    def step(g, r):
        comb = max(map(lambda i: g[i] + g[r - i] - g[0], range(1, r // 2 + 1)), default=0)
        return g + [max(R[r + 1], comb)]
    return tuple(reduce(step, range(1, M_MAX), [k - 1]))


@lru_cache(maxsize=None)
def low_table(m, k, pairs):
    g = env_cap(k, pairs)
    return tuple(accumulate(map(lambda c: (c - 1) * (k - 1) + g[m - c], range(m, 0, -1)), max))


def c_max(m, k, pairs, A):
    """Largest possible number of k-low circuits compatible with total odd steps >= A (0 if none)."""
    return m - bisect_left(low_table(m, k, pairs), A)


# ---------------------------------------------------------------------------
# Weights
# ---------------------------------------------------------------------------

@lru_cache(maxsize=None)
def top_w(F):
    """Prefix sums of the NTOP largest w(x) over distinct odd x >= F."""
    lim = 3 * (F + 2 * NTOP)

    def cls(a):
        stp = 1 << (a + 1)
        x0 = F + ((((1 << a) - 1) - F) % stp)
        f = 1 - (Decimal(2) / Decimal(3)) ** a
        n = min(NTOP, (lim - x0) // stp + 1) if x0 <= lim else 0
        return map(lambda j: f / Decimal(x0 + stp * j), range(n))
    ws = sorted(ichain.from_iterable(map(cls, range(1, lim.bit_length() + 1))), reverse=True)[:NTOP]
    assert len(ws) == NTOP
    return tuple(accumulate(ws, initial=Decimal(0)))


@lru_cache(maxsize=None)
def tele_ratio(m):
    return 485 ** m // (179 * 306 ** (m - 1)) + 1


@lru_cache(maxsize=None)
def a_kill(m):
    """For all A >= a_kill: tele485 lift + EffectiveLaurent23 (30 bitLen(A)^2) is contradictory."""
    ratio = tele_ratio(m)
    c = 7 + m.bit_length()
    L = next(filter(lambda L: ratio * (30 * (L + 1) ** 2 + c) < (1 << L), range(3, 4000)))
    return max(11801, ratio * (30 * (L + 1) ** 2 + c))


def make_B(m, K0, var, pairs):
    TF = top_w(floor_of(K0, var))
    ks = tuple(range(max(2, K0 + 1), K0 + 1 + THR_SPAN))
    ratio = tele_ratio(m)

    def B(A):
        def one(k):
            c = c_max(m, k, pairs, A)
            TM = top_w((1 << k) - 1)
            return (c * TF[1] + (m - c) * TM[1]) if var == "a" else (TF[c] + TM[m - c])
        E = (A - 1) // ratio - 1
        best = min(map(one, ks))
        return min(best, Decimal(m) / (Decimal(2) ** E - 1)) if E >= 2 else best
    return B


# ---------------------------------------------------------------------------
# Cascade
# ---------------------------------------------------------------------------

def lam_f(A, m):
    """Least feasible Lambda for (A, m): S >= max(ceil(A log2 3), A + m)."""
    S = SMALL_S[A] if A < SCAN else int(Decimal(A) * GAMMA) + 1
    S2 = max(S, A + m)
    return (S2, lam(A, S2))


def next_A(m, A_low, B):
    """A lower bound for the least A >= A_low with feasible Lambda(A) < B (exact unless noted)."""
    hit = (next(filter(lambda A: lam_f(A, m)[1] < B, range(A_low, SCAN)), None)
           if (A_low < SCAN and B > MIN_SMALL_L) else None)
    if hit is not None:
        return hit
    start = max(A_low, SCAN)
    i_s = bisect_left(REC_A, start)
    i_b = bisect_right(REC_NEGL, -B)
    if i_b >= i_s:
        return REC_A[i_b] if i_b < len(REC_A) else INF
    if not (i_s < len(REC_A) and REC_A[i_s] == start):
        CONSERVATIVE.__setitem__(0, CONSERVATIVE[0] + 1)
    return start


def closes(m, K0, var, pairs):
    """(closed?, last A_low, B at stuck point or None)."""
    B = make_B(m, K0, var, pairs)
    AK = a_kill(m)

    def go(A, fuel):
        if A >= AK:
            return (True, A, None)
        b = B(A)
        if b >= LN2 or fuel == 0:
            return (False, A, b)
        A2 = next_A(m, A, b)
        return (False, A, b) if A2 == A else go(A2, fuel - 1)
    return go(m, 6000)


def k_req(m, var, pairs):
    return next(filter(lambda K: closes(m, K, var, pairs)[0], range(0, K_MAX + 1)), None)


def bad_pairs(m, K0, var):
    """All (A, S) with A >= m that the size argument cannot exclude at floor 2^K0 (S minimal feasible)."""
    B = make_B(m, K0, var, PAIR_DEPTH)
    ratio = tele_ratio(m)

    def row(A):
        S, lf = lam_f(A, m)
        E = (A - 1) // ratio - 1
        if E >= 2 and lf >= Decimal(m) / (Decimal(2) ** E - 1):
            return None
        b = B(A)
        assert b < LN2
        return (A, S, lf, b) if lf < b else None
    return list(filter(None, map(row, range(m, a_kill(m)))))


def kill_floor(m, lf):
    """Least K0 whose floor alone gives top-m distinct weights <= Lambda."""
    return next(filter(lambda K: top_w(floor_of(K, "b"))[m] <= lf, range(0, 400)), None)


# ---------------------------------------------------------------------------
# Reporting
# ---------------------------------------------------------------------------

def fmt_k(k):
    return f"{k:>3d}" if k is not None else f">{K_MAX}"


def kval(k):
    return k if k is not None else K_MAX + 1


def staircase(ms, ks):
    groups = groupby(zip(ms, ks), key=lambda t: t[1])

    def one(g):
        k, items = g
        its = list(items)
        lo, hi = its[0][0], its[-1][0]
        return f"  K = {fmt_k(k)} : m = {lo}" + (f"..{hi}" if hi > lo else "")
    return "\n".join(map(one, groups))


def prefix_max_m(ks, K):
    """Largest m such that every m' <= m has K_req(m') <= K."""
    return next(filter(lambda i: kval(ks[i]) > K, range(len(ks))), len(ks))


def verify_all_pairs_vs_lean():
    lean = [(69, 73), (70, 76), (72, 84), (80, 84), (85, 91), (110, 115), (120, 125), (128, 135),
            (137, 143), (176, 183), (192, 197), (205, 209), (219, 223)]
    rows = list(map(lambda t: (t[0], all_pairs_smax(t[0]), t[1]), lean))
    assert all(map(lambda r: r[1] <= r[2], rows)), rows
    return rows


def verify_ast_clean(path_str):
    tree = ast.parse(pathlib.Path(path_str).read_text(encoding="utf-8"))
    banned = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    hits = list(filter(lambda node: isinstance(node, banned), ast.walk(tree)))
    assert not hits, f"AST loop/comprehension violation: {hits}"
    print("AST_CLEAN")


def main():
    nrec = verify_records()
    assert REC_A[-1] > 100 * a_kill(M_MAX)
    print(f"records: {nrec} upper records of Lambda (A up to {float(REC_A[-1]):.3e}); "
          f"a_kill(1)={a_kill(1)}, a_kill(29)={float(a_kill(29)):.3e}, a_kill(111)={float(a_kill(111)):.3e}")
    print(f"unshielded odd classes mod 2^20: {len(UNSH)} (min residue {MIN_U}, first 8: {UNSH[:8]})")
    ap = verify_all_pairs_vs_lean()
    print("AllPairs S(K) recomputed vs Lean-certified bound: " +
          ", ".join(map(lambda r: f"S({r[0]})={r[1]} (Lean {r[2]})", ap)))

    ms = list(range(1, M_MAX + 1))
    k_st = list(map(lambda m: k_req(m, "a", 0), ms))
    t1 = time.time()
    k_p4 = list(map(lambda m: k_req(m, "a", PAIR_LEAN), ms))
    k_pa = list(map(lambda m: k_req(m, "a", PAIR_DEPTH), ms))
    t2 = time.time()
    k_b = list(map(lambda m: k_req(m, "b", PAIR_DEPTH), ms))
    k_c = list(map(lambda m: k_req(m, "c", PAIR_DEPTH), ms))
    t3 = time.time()
    k_a = list(map(lambda t: min(kval(t[0]), kval(t[1])), zip(k_st, k_pa)))
    k_a = list(map(lambda k: k if k <= K_MAX else None, k_a))
    assert k_a == k_pa, "PAIR model (min of STAIR and two-rise caps) must dominate STAIR"

    def binding(i):
        k = k_pa[i]
        A = closes(ms[i], k - 1, "a", PAIR_DEPTH)[1] if (k is not None and k >= 1) else None
        return f"{A:,d}" if A is not None else "-"

    print("\n=== K_req(m): least K such that the model closes exactly m circuits at sieve floor 2^K ===")
    print(f"  (a)STAIR = staircase caps only; (a)PAIR{PAIR_LEAN} = + {PAIR_LEAN} exact two-rise links (Lean pairs80Chain depth);")
    print(f"  (a)best = + up to {PAIR_DEPTH} exact two-rise links while k <= {PAIR_KLIM}; (b), (c) use the (a)best caps.")
    print("  'stuck A' = odd-step total A at which the (a)best cascade is stuck one floor below K_req.")
    print(f"  m | (a)STAIR | (a)PAIR{PAIR_LEAN} | (a)best | (b)distinct | (c)+unshielded | stuck A at 2^(K_req-1)")
    print("\n".join(map(
        lambda i: f"{ms[i]:>3d} |    {fmt_k(k_st[i])}   |    {fmt_k(k_p4[i])}   |   {fmt_k(k_a[i])}   |"
                  f"     {fmt_k(k_b[i])}     |      {fmt_k(k_c[i])}       | {binding(i)}",
        range(M_MAX))))

    print("\n=== (a) staircase, best model (STAIR min two-rise PAIR caps; consecutive m sharing K_req) ===")
    print(staircase(ms, k_a))
    print("\n=== (a) staircase, STAIR-only single-threshold model ===")
    print(staircase(ms, k_st))

    fin = list(filter(lambda i: k_a[i] is not None and k_b[i] is not None and k_c[i] is not None, range(M_MAX)))
    gb = list(map(lambda i: k_a[i] - k_b[i], fin))
    gc = list(map(lambda i: k_a[i] - k_c[i], fin))
    gbc = list(map(lambda i: k_b[i] - k_c[i], fin))
    print("\n=== Gains from (b) and (c) ===")
    print(f"max |K_req(a) - K_req(b)| = {max(map(abs, gb))}  at m in "
          f"{list(map(lambda j: ms[fin[j]], filter(lambda j: gb[j] != 0, range(len(fin)))))}")
    print(f"max |K_req(a) - K_req(c)| = {max(map(abs, gc))}  at m in "
          f"{list(map(lambda j: ms[fin[j]], filter(lambda j: gc[j] != 0, range(len(fin)))))}")
    print(f"max |K_req(b) - K_req(c)| = {max(map(abs, gbc))}")
    print(f"m with K_req > {K_MAX} (not closed in search range): "
          f"{list(map(lambda i: ms[i], filter(lambda i: k_a[i] is None, range(M_MAX))))}")
    mono = list(filter(lambda i: kval(k_a[i + 1]) < kval(k_a[i]), range(M_MAX - 1)))
    print(f"non-monotone steps of K_req(a) in m (K drops): {list(map(lambda i: (ms[i], ms[i + 1]), mono))}")
    nonmono_k = sum(map(
        lambda i: len(list(filter(lambda K: not closes(ms[i], K, "a", PAIR_DEPTH)[0],
                                  range(kval(k_pa[i]) + 1, K_MAX + 1)))), range(M_MAX)))
    print(f"(m, K) with K > K_req(a)(m) that fail to close (non-monotonicity in K): {nonmono_k}")
    print(f"conservative next_A fallbacks used over the whole run: {CONSERVATIVE[0]}")

    print("\n=== (d) No sieve / tiny floors: largest m0 with every m <= m0 closed ===")
    print("\n".join(map(
        lambda K: f"  floor 2^{K} (troughs >= {floor_of(K, 'a')}): m0(a) = {prefix_max_m(k_a, K)}, "
                  f"m0(b) = {prefix_max_m(k_b, K)}, m0(c) = {prefix_max_m(k_c, K)}",
        range(0, 6))))
    print(f"  all m closing with no sieve (K_req = 0): (a) {list(map(lambda i: ms[i], filter(lambda i: k_a[i] == 0, range(M_MAX))))}"
          f"  (b) {list(map(lambda i: ms[i], filter(lambda i: k_b[i] == 0, range(M_MAX))))}")

    def bad_block(m):
        rows = bad_pairs(m, 0, "b")

        def line(r):
            A, S, lf, b = r
            return (f"    (A, S) = ({A}, {S})  Lambda = {float(lf):.6e}  bound B = {float(b):.6e}  "
                    f"x_min < m/Lambda = {float(Decimal(m) / lf):.4f} (x_min <= {int(Decimal(m) / lf)})  "
                    f"dies at floor 2^{kill_floor(m, lf)}")
        return (f"  m = {m}: {len(rows)} bad (A, S) pairs with no floor, variant (b), A in [{m}, {a_kill(m)})\n"
                + "\n".join(map(line, rows)))
    print("\n=== (d) bad (A, S) pairs the size argument cannot exclude without a floor ===")
    print("\n".join(map(bad_block, [1, 2, 3])))

    print("\n=== Calibration against kernel-checked Lean data points (m_max = largest m with all m' <= m closed) ===")

    def calib(label, ks, K, lean_m, note):
        mm = prefix_max_m(ks, K)
        verdict = ("AGREES" if mm == lean_m else
                   (f"MODEL MORE OPTIMISTIC by {mm - lean_m} (model claim is not kernel-proved)" if mm > lean_m
                    else f"MODEL MORE PESSIMISTIC by {lean_m - mm} (DISAGREES: reference proves more than the model)"))
        return f"  floor 2^{K:<2d} {label:<12s}: model m_max = {mm:>3d} | reference m <= {lean_m:>3d} ({note}) | {verdict}"
    print("\n".join(map(lambda t: calib(*t), [
        ("STAIR (a)", k_st, 27, 26, "Lean ExcursionCascade26, two-tier (28,35) squeeze"),
        ("best  (a)", k_a, 27, 26, "Lean ExcursionCascade26, two-tier (28,35) squeeze"),
        ("STAIR (a)", k_st, 28, 29, "Lean ExcursionCascade28Cond, K = 38; check_cascade_m.py says 28"),
        ("best  (a)", k_a, 28, 29, "Lean ExcursionCascade28Cond, K = 38; check_cascade_m.py says 28"),
        (f"PAIR{PAIR_LEAN} (a)", k_p4, 68, 91, "Hercher 2022"),
        (f"PAIR{PAIR_LEAN} (a)", k_p4, 68, 92, "Lean ChainOfMinimaHercher, pairs80Chain"),
        ("best  (a)", k_a, 68, 92, "Lean ChainOfMinimaHercher, pairs80Chain"),
        ("best  (a)", k_a, 71, 95, "Lean, pairs85Chain (5 exact links)"),
        ("best  (a)", k_a, 71, 101, "Lean, CONDITIONAL on unproved AllPairsListValid pairs101"),
        ("best  (a)", k_a, 71, 111, "Lean, CONDITIONAL on unproved AllPairsListValid pairs111"),
    ])))
    print("  note: the 101/111 references assume AllPairs K (K + 12) for K up to 1.4e6 as a hypothesis; the model uses")
    print(f"        only two-rise maxima it recomputes exactly (k <= {PAIR_KLIM}), so being below them is expected.")
    print(f"\ntimings: STAIR scan {t1 - T0:.1f}s, PAIR scan {t2 - t1:.1f}s, (b)+(c) scans {t3 - t2:.1f}s, "
          f"total {time.time() - T0:.1f}s")
    verify_ast_clean(__file__)
    print("PRIMITIVE_HERCHER_OPT_ALL_PASSED")


if __name__ == "__main__":
    main()
