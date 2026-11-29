#!/usr/bin/env python3
"""
Loop-free exact lab: SIZE-AWARE overflow bridge (does a cycle envelope max/min <= R rescue the
residue-only hand-off pruning killed by barrier B-31?).

Setting (generalised map T_{a,b}(n) = oddPart(a n + b); (3,1) Syracuse, (3,-1) and (5,1) foils):
  n = 2^W u + r0, t = first overflow step of r0, q = 2^(S_t - W) * x_t,
  T^t(n) = N = (a^t u + q) / 2^e,  e = v2(a^t u + q),  lock: 2^e N = q (mod a^t).
  f(u) = (a^t u + q) / (2^W u + r0) is monotone between f(1) and a^t / 2^W, and N / n = f(u) / 2^e.
  E(r0, R)     = {e >= 0 : min(f(1), a^t/2^W) / R <= 2^e <= max(f(1), a^t/2^W) * R}   (valid for all u >= 1)
  E_inf(r0, R) = {e >= 0 : a^t / (2^W R) < 2^e < a^t R / 2^W}                         (limit u -> infinity)

Modelling choice for the transfer graph: nodes = ALL odd residues mod 2^W (non-minimal cycle elements
may sit in shielded classes; only the cycle minimum must be unshielded), edge r -(e)-> r' iff some
integer n = r (mod 2^W), u >= 1, has overflow valuation e in E(r, R) and output N = r' (mod 2^W).

Questions: (1) how small is E and the set of output classes mod 3^t; (2) do closed walks survive
(prediction: yes, CRT freedom); (3) foils 3n-1, 5n+1, ghost, density; (4) does iteration compound.

Run from the repository root:  ~/anaconda3/bin/python simulations/discovery/overflow_size_bridge_lab.py
"""

import ast
from fractions import Fraction
from functools import reduce
from itertools import product
import pathlib
import sys
import time

KS = (4, 8, 16, 32, 64)
THRESH = 1 << 28


def val2(n):
    return (n & -n).bit_length() - 1


def step(a, b, n):
    return (a * n + b) >> val2(a * n + b)


def iter_map(a, b, k, n):
    return reduce(lambda x, _: step(a, b, x), range(k), n)


def overflow_data(a, b, r0, W):
    """(t, q): first overflow step t of r0 and q = 2^(S_t - W) * x_t, for T(n) = oddPart(a n + b)."""

    def go(x, s, j):
        m = a * x + b
        v = val2(m)
        return (j + 1, (1 << (s + v - W)) * (m >> v)) if s + v >= W else go(m >> v, s + v, j + 1)

    return go(r0, 0, 0)


def w_shielded(W, r):
    """Same predicate as bidirectional_23_automaton_lab.w_shielded (3n+1), with early exit."""

    def go(x, s, p3):
        m = 3 * x + 1
        v = val2(m)
        y, s2, p = m >> v, s + v, 3 * p3
        return False if s2 >= W else (
            True if (p < (1 << s2) and y < r + ((1 << W) - (1 << (W - s2)) * p)) else go(y, s2, p))

    return go(r, 0, 1)


def ceil_log2(x):
    """Smallest e >= 0 with 2^e >= x (x a positive Fraction)."""
    return 0 if x <= 1 else (-(-x.numerator // x.denominator) - 1).bit_length()


def floor_log2(x):
    """Largest e with 2^e <= x, or -1 if x < 1."""
    return (x.numerator // x.denominator).bit_length() - 1


def e_bounds(a, t, q, r0, W, R):
    """(emin, emax) of E(r0, R), valid for every u >= 1 (empty iff emax < emin)."""
    lim = Fraction(a ** t, 1 << W)
    f1 = Fraction(a ** t + q, (1 << W) + r0)
    return ceil_log2(min(lim, f1) / R), floor_log2(max(lim, f1) * R)


def e_bounds_inf(a, t, W, k):
    """(emin, emax) of E_inf for R = 2^k (a^t odd, so strict = non-strict)."""
    lim = Fraction(a ** t, 1 << W)
    return ceil_log2(lim / (1 << k)), floor_log2(lim * (1 << k))


def handoff(a, b, W, x):
    """One overflow hand-off of the integer x: (t, q, e, N), checked against direct iteration."""
    r0 = x % (1 << W)
    t, q = overflow_data(a, b, r0, W)
    raw = a ** t * (x >> W) + q
    e = val2(raw)
    assert iter_map(a, b, t, x) == raw >> e
    assert ((1 << e) * (raw >> e) - q) % a ** t == 0
    return t, q, e, raw >> e


def ppm(fr):
    n = (fr * 10 ** 9).numerator // (fr * 10 ** 9).denominator
    return f"{n // 1000}.{n % 1000:03d}ppm"


def pct(fr):
    n = (fr * 10 ** 6).numerator // (fr * 10 ** 6).denominator
    return f"{n // 10000}.{n % 10000:04d}%"


def mmm(xs):
    s = sorted(xs)
    return s[0], s[len(s) // 2], s[-1]


# ---------------------------------------------------------------------------------------------
# Question 1: size of E and of the output class set mod 3^t; exact confinement check.
# ---------------------------------------------------------------------------------------------

def class_count(t, q, emin, emax):
    mod = 3 ** t
    half = (mod + 1) // 2
    return len(set(map(lambda e: q * pow(half, e, mod) % mod, range(emin, emax + 1))))


def q1_table(W, survivors, full_step):
    data = list(map(lambda r: (r,) + overflow_data(3, 1, r, W), survivors))
    ts = mmm(list(map(lambda d: d[1], data)))
    print(f"  W={W}: {len(survivors)} unshielded residues; t min/median/max = {ts}")
    # uniform closed-form inequality used by the Lean candidate: f(1) < (5/4) 3^t / 2^W
    assert all(map(lambda d: 4 * (1 << W) * (3 ** d[1] + d[2]) < 5 * 3 ** d[1] * ((1 << W) + d[0]), data))
    assert all(map(lambda d: d[2] * (1 << W) > 3 ** d[1] * d[0] and d[2] % 3 != 0, data))

    def row(k):
        R = Fraction(1 << k)
        eb = list(map(lambda d: e_bounds(3, d[1], d[2], d[0], W, R), data))
        ebi = list(map(lambda d: e_bounds_inf(3, d[1], W, k), data))
        sizes = list(map(lambda p: max(0, p[1] - p[0] + 1), eb))
        empty = sum(map(lambda s: 1 if s == 0 else 0, sizes))
        assert max(sizes) <= 2 * k + 1
        # E empty <=> the hand-off shrinks by more than R for every u >= 1 (closed form: 5 * 2^k * 3^t <= 2^(W+2) suffices)
        assert all(map(lambda i: sizes[i] == 0 or 5 * (1 << k) * 3 ** data[i][1] > (1 << (W + 2)), range(len(data))))
        assert all(map(lambda p: p[0][0] == p[1][0] and p[0][1] >= p[1][1], zip(eb, ebi)))
        differ = sum(map(lambda p: 1 if p[0] != p[1] else 0, zip(eb, ebi)))
        units = list(map(lambda d: 2 * 3 ** (d[1] - 1), data))
        ncls = list(map(lambda p: min(p[0], p[1]), zip(sizes, units)))
        saturated = sum(map(lambda p: 1 if p[0] >= p[1] else 0, zip(sizes, units)))
        # classes q 2^(-e) mod 3^t are pairwise distinct (2 is a primitive root): checked on a sub-sample
        assert all(map(lambda i: class_count(data[i][1], data[i][2], eb[i][0], eb[i][1]) == ncls[i],
                       range(0, len(data), full_step)))
        fr = mmm(list(map(lambda p: Fraction(p[0], p[1]), zip(ncls, units))))
        dens = mmm(list(map(lambda p: max(Fraction(0), Fraction(1, 1 << p[0]) - Fraction(1, 1 << (p[1] + 1))), eb)))
        forced = sum(map(lambda p: 1 if p[0] > 0 else 0, eb))
        return (f"    R=2^{k:<2}: |E| min/med/max = {mmm(sizes)}; class fraction mod 3^t min/med/max = "
                f"{ppm(fr[0])} / {ppm(fr[1])} / {ppm(fr[2])}; E empty on {empty}; all unit classes allowed on {saturated}; E != E_inf on {differ} residues; "
                f"emin > 0 on {forced}; density of u with e in E min/med/max = "
                f"{pct(dens[0])} / {pct(dens[1])} / {pct(dens[2])}")

    print("\n".join(map(row, KS)))
    return data


def minimum_only_row(W, data):
    """Envelope-free constraint for the cycle MINIMUM n (u >= 1): N >= n forces 2^e <= f(u) <= f(1)."""

    def emax_of(d):
        return floor_log2(Fraction(3 ** d[1] + d[2], (1 << W) + d[0]))

    emaxs = list(map(emax_of, data))
    dead = list(filter(lambda i: emaxs[i] < 0, range(len(data))))

    def brute(i):
        r0, t, q = data[i]
        return all(map(lambda u: iter_map(3, 1, t, (1 << W) * u + r0) < (1 << W) * u + r0,
                       list(range(1, 65)) + [(1 << 40) + 1, (1 << 40) + 2, (1 << 70) + 3]))

    def brute_alive(i):
        r0, t, q = data[i]
        mod = 2
        u = ((1 - q) * pow(3 ** t, -1, mod)) % mod + mod * ((1 << 70) + r0)
        return iter_map(3, 1, t, (1 << W) * u + r0) > (1 << W) * u + r0

    assert all(map(brute, dead))
    alive = list(filter(lambda i: emaxs[i] >= 0, range(len(data))))
    assert all(map(brute_alive, alive[::max(1, len(alive) // 400)]))
    assert all(map(lambda i: 3 ** data[i][1] < (1 << W), dead))
    live_sizes = mmm(list(map(lambda i: emaxs[i] + 1, alive)))
    print(f"  W={W} minimum-only (no R): {len(dead)} of {len(data)} unshielded residues have f(1) < 1, i.e. N < n at the "
          f"overflow step for EVERY u >= 1 (brute-force confirmed on 67 u each) => cannot hold a cycle minimum with u >= 1;")
    print(f"    remaining {len(alive)} residues: allowed e for the minimum's hand-off is 0..emax, count min/med/max = {live_sizes}")
    return len(dead)


def pseudo_u(r, i, W):
    bits = 40 + (5 * i + r) % 21 - W
    h = (r * 0x9E3779B97F4A7C15 + (i + 1) * 0xD1B54A32D192ED03 + r * r * i) % (1 << 64)
    return (1 << bits) | (h % (1 << bits))


def confinement_check(W, data, n_u):
    """Random u with n in [2^40, 2^61): envelope => e in E, plus the two closed-form Lean bounds."""

    def one(d, i):
        r0, t, q = d
        u = pseudo_u(r0, i, W)
        n = (1 << W) * u + r0
        assert (1 << 40) <= n < (1 << 61)
        t2, q2, e, N = handoff(3, 1, W, n)
        assert (t2, q2) == (t, q)

        def per_k(k):
            up, down = N <= (n << k), n <= (N << k)
            emin, emax = e_bounds(3, t, q, r0, W, Fraction(1 << k))
            assert (not up) or 3 ** t < (1 << (W + e + k))
            assert (not down) or (1 << (W + e + 2)) < 5 * (1 << k) * 3 ** t
            assert (not (up and down)) or emin <= e <= emax
            return 1 if (up and down) else 0

        return tuple(map(per_k, KS))

    rows = list(map(lambda p: one(p[0], p[1]), product(data, range(n_u))))
    inside = tuple(map(lambda j: sum(map(lambda r: r[j], rows)), range(len(KS))))
    print(f"  W={W}: confinement verified on {len(rows)} (r0, u) pairs with n in [2^40, 2^61); "
          f"in-envelope counts per R=2^{KS} = {inside}")
    assert min(inside) > 0
    return len(rows)


def tightness_check(W, data):
    """Targeted u (u > 2^70) with prescribed e: in-envelope <=> e in E_inf, for R = 2^4..2^32."""

    def one(d, k):
        r0, t, q = d
        emin, emax = e_bounds_inf(3, t, W, k)

        def probe(e):
            mod = 1 << (e + 1)
            u = (((1 << e) - q) * pow(3 ** t, -1, mod)) % mod + mod * ((1 << 70) + r0)
            n = (1 << W) * u + r0
            _, _, e2, N = handoff(3, 1, W, n)
            assert e2 == e
            assert (N <= (n << k) and n <= (N << k)) == (emin <= e <= emax), (r0, k, e)
            return 1

        return sum(map(probe, range(max(0, emin - 2), emax + 3)))

    total = sum(map(lambda p: one(p[0], p[1]), product(data, (4, 8, 16, 32))))
    print(f"  W={W}: tightness (in-envelope <=> e in E_inf at u > 2^70) verified on {total} targeted (r0, k, e) probes")


# ---------------------------------------------------------------------------------------------
# Question 2: transfer graph, closed walks, N-realizability triage.
# ---------------------------------------------------------------------------------------------

def solve_pattern(a, b, W, pattern, c, P):
    """Residue class (n0, Ptot): every n = n0 (mod 2^Ptot) follows pattern [(r_i, e_i)] and ends = c (mod 2^P)."""

    def back(acc, re):
        c1, P1 = acc
        r, e = re
        t, q = overflow_data(a, b, r, W)
        mod = 1 << (e + P1)
        u = (((1 << e) * c1 - q) * pow(a ** t, -1, mod)) % mod
        return (1 << W) * u + r, W + e + P1

    return reduce(back, reversed(pattern), (c, P))


def walk_pattern(a, b, W, n, pattern):
    """Follow the hand-offs of n, asserting residues and valuations match; return the element list."""

    def fwd(xs, re):
        x = xs[-1]
        assert x % (1 << W) == re[0] and x >> W >= 1
        _, _, e, N = handoff(a, b, W, x)
        assert e == re[1], (x, e, re)
        return xs + [N]

    return reduce(fwd, pattern, [n])


def brute_force_complete_graph(W, emax):
    """Independent of solve_pattern: scan u = 1..2^(W+emax+1) and record every (e, N mod 2^W) seen."""

    def seen(r0):
        t, q = overflow_data(3, 1, r0, W)

        def rec(u):
            raw = 3 ** t * u + q
            e = val2(raw)
            return (e, (raw >> e) % (1 << W))

        got = set(filter(lambda p: p[0] <= emax, map(rec, range(1, (1 << (W + emax + 1)) + 1))))
        return len(got) == (emax + 1) * (1 << (W - 1))

    assert all(map(seen, range(1, 1 << W, 2)))
    print(f"  brute force W={W}: for every odd r0, every (e <= {emax}, odd r' mod 2^{W}) is hit by some u in [1, 2^{W + emax + 1}]"
          f" => the e-labelled transfer graph is COMPLETE")


def exhaustive_two_handoffs(W, emax):
    odds = range(1, 1 << W, 2)

    def ok(p):
        r0, e0, r1, e1, r2 = p
        pattern = [(r0, e0), (r1, e1)]
        n0, P = solve_pattern(3, 1, W, pattern, r2, W)
        xs = walk_pattern(3, 1, W, n0 + (1 << P), pattern)
        return xs[-1] % (1 << W) == r2

    pats = product(odds, range(emax + 1), odds, range(emax + 1), odds)
    count = sum(map(lambda p: 1 if ok(p) else 0, pats))
    assert count == (1 << (W - 1)) ** 3 * (emax + 1) ** 2
    print(f"  exhaustive W={W}: all {count} two-hand-off itineraries (r0,e0,r1,e1,r2), e <= {emax}, realised by integers")


def closed_walk_triage(W, survivors, n_pairs):
    k = 4
    idx = range(n_pairs)
    pairs = list(map(lambda i: (survivors[(i * 7919) % len(survivors)], survivors[(i * 104729 + 13) % len(survivors)]), idx))

    def all_e(r):
        t, _ = overflow_data(3, 1, r, W)
        lo, hi = e_bounds_inf(3, t, W, k)
        return range(lo, hi + 1)

    def realise(pattern):
        r0 = pattern[0][0]
        n0, P = solve_pattern(3, 1, W, pattern, r0, W)
        n = n0 + (1 << P)
        xs = walk_pattern(3, 1, W, n, pattern)
        assert n > THRESH and xs[-1] % (1 << W) == r0 and xs[-1] != n
        # every hand-off is inside the R = 2^4 envelope
        assert all(map(lambda j: xs[j + 1] <= 16 * xs[j] and xs[j] <= 16 * xs[j + 1], range(len(pattern))))
        return 1

    def per_pair(pr):
        return sum(map(lambda es: realise([(pr[0], es[0]), (pr[1], es[1])]), product(all_e(pr[0]), all_e(pr[1]))))

    total = sum(map(per_pair, pairs))
    print(f"  W={W}: {total} closed 2-hand-off walks r0 -> r1 -> r0 (both unshielded, ALL e in E_inf(.,2^4)) over "
          f"{n_pairs} residue pairs: every one realised by an integer n > 2^28 inside the R=2^4 envelope, none a cycle")
    return pairs


def balanced_pattern(W, rs):
    """e_i alternating between ratio in (1/2,1) and (1,2) so the walk's total size ratio stays near 1."""

    def pick(ir):
        i, r = ir
        t, _ = overflow_data(3, 1, r, W)
        e = (3 ** t).bit_length() - W - (i % 2)
        assert e >= 0
        return (r, e)

    return list(map(pick, enumerate(rs)))


def ghost_closure(W, rs, rounds, label):
    """Closed walk repeated `rounds` times by a real integer; its unique 2-adic periodic point is a ghost."""
    pattern = balanced_pattern(W, rs)
    c, P = reduce(lambda acc, _: solve_pattern(3, 1, W, pattern, acc[0], acc[1]), range(rounds), (rs[0], W))
    n = c + (1 << P)
    xs = walk_pattern(3, 1, W, n, pattern * rounds)
    h = len(pattern)
    assert n > THRESH and all(map(lambda j: xs[j * h] % (1 << W) == rs[0], range(rounds + 1)))
    assert len(set(xs)) == len(xs)
    ts = list(map(lambda r: overflow_data(3, 1, r, W)[0], rs))
    S, T = sum(map(lambda re: W + re[1], pattern)), sum(ts)
    C = (1 << S) * xs[h] - 3 ** T * n
    ghost = Fraction(C, (1 << S) - 3 ** T)
    assert ghost.denominator > 1 or ghost <= 0
    agree = val2(ghost.numerator - n * ghost.denominator)
    assert agree >= (rounds - 1) * S
    env = Fraction(max(xs), min(xs))
    assert env < 1 << (2 * rounds)
    print(f"  {label}: residues {rs}, (t_i) = {ts}, pattern (r_i, e_i) = {pattern}")
    print(f"    n = {n} (bitlen {n.bit_length()}), {rounds} rounds = {len(xs) - 1} hand-offs, every round returns to r0 mod 2^{W};")
    print(f"    exact envelope max/min over all visited hand-off points = {pct(env / 100)[:-1]} (< 2^{2 * rounds}); n is not periodic.")
    print(f"    round map x -> (3^{T} x + C) / 2^{S}; ghost fixed point = C / (2^{S} - 3^{T}) with reduced denominator of "
          f"bitlen {ghost.denominator.bit_length()}, sign {'+' if ghost > 0 else '-'}, agreeing with n to {agree} low bits.")
    return pattern, n, xs


# ---------------------------------------------------------------------------------------------
# Question 4: compounding of the 3-adic lock across two hand-offs.
# ---------------------------------------------------------------------------------------------

def compounding_check(W, pattern):
    (r0, e0), (r1, e1) = pattern
    t0, q0 = overflow_data(3, 1, r0, W)
    t1, q1 = overflow_data(3, 1, r1, W)
    n0, P = solve_pattern(3, 1, W, pattern, r0, W)
    m0, m01 = 3 ** t0, 3 ** (t0 + t1)
    u1 = (q0 * pow(2, -e0, m0) - r1) * pow(2, -W, m0) % m0
    pred = (3 ** t1 * u1 + q1) * pow(2, -e1, m01) % m01

    def out(m):
        xs = walk_pattern(3, 1, W, n0 + (1 << P) * m, pattern)
        assert xs[1] % m0 == q0 * pow(2, -e0, m0) % m0 and xs[2] % m01 == pred and xs[2] % (1 << W) == r0
        return xs[2]

    outs = list(map(out, range(1, 41)))
    assert len(set(outs)) == 40
    # CRT freedom: the same itinerary with a different final 2-adic residue has the SAME class mod 3^(t0+t1)
    alt = (r0 + 2) % (1 << W)
    na, Pa = solve_pattern(3, 1, W, pattern, alt, W)
    xa = walk_pattern(3, 1, W, na + (1 << Pa), pattern)
    assert xa[2] % m01 == pred and xa[2] % (1 << W) == alt
    print(f"  two hand-offs {pattern}: N' mod 3^(t0+t1) = 3^{t0 + t1} is pinned to ONE class ({pred}) by (r0,e0,r1,e1) for 40 distinct n,"
          f" while N' mod 2^{W} is free (re-solved for r0 and for {alt}): 3-adic pin compounds, 2-adic walk is unconstrained")


def compounding_fraction(W, data, k):
    """Pinned classes of N' mod 3^(t0+t1) over ALL intermediate residues r1: <= |E0| * sum_{r1} |E1|."""
    sizes = dict(map(lambda d: (d[0], (d[1], e_bounds_inf(3, d[1], W, k))), data))
    by_t = reduce(lambda acc, v: {**acc, v[0]: acc.get(v[0], 0) + 1}, sizes.values(), {})
    return sizes, by_t


# ---------------------------------------------------------------------------------------------
# Question 3: foils.
# ---------------------------------------------------------------------------------------------

def cycle_foil(a, b, cycle, name):
    lo, hi = min(cycle), max(cycle)
    R = Fraction(hi, lo)
    assert all(map(lambda i: step(a, b, cycle[i]) == cycle[(i + 1) % len(cycle)], range(len(cycle))))
    Ws = list(filter(lambda W: (1 << W) <= lo, range(1, 12)))

    def check(Wn):
        W, n = Wn
        t, q, e, N = handoff(a, b, W, n)
        emin, emax = e_bounds(a, t, q, n % (1 << W), W, R)
        assert n >> W >= 1 and N in cycle and emin <= e <= emax, (name, W, n)
        assert Fraction(1) / R <= Fraction(N, n) <= R
        return (W, n, t, e, (emin, emax))

    rows = list(map(check, product(Ws, cycle)))
    # the genuine cycle is a closed walk of the e-labelled residue graph: follow hand-offs until return
    def closed(W):
        def go(x, j):
            N = handoff(a, b, W, x)[3]
            return j + 1 if N == cycle[0] else go(N, j + 1)
        return go(cycle[0], 0)

    lens = list(map(closed, Ws))
    print(f"  {name}: cycle {cycle}, true envelope R = {R}; all {len(rows)} (W, element) hand-offs for W in {Ws} satisfy "
          f"u >= 1, e in E(r, R), lock mod {a}^t; closed-walk lengths per W = {lens}  => NOT excluded")
    return rows


def foil_profile(a, b, W, k, name):
    odds = list(range(1, 1 << W, 2))
    data = list(map(lambda r: (r,) + overflow_data(a, b, r, W), odds))
    eb = list(map(lambda d: e_bounds_inf(a, d[1], W, k), data))
    centre = mmm(list(map(lambda d: (a ** d[1]).bit_length() - W, data)))
    forced = sum(map(lambda p: 1 if p[0] > 0 else 0, eb))
    empty = sum(map(lambda p: 1 if p[1] < p[0] else 0, eb))
    sizes = mmm(list(map(lambda p: max(0, p[1] - p[0] + 1), eb)))
    print(f"  {name}: all {len(odds)} odd residues mod 2^{W}, R=2^{k}: t min/med/max = {mmm(list(map(lambda d: d[1], data)))}, "
          f"bitlen(a^t)-W min/med/max = {centre}, |E_inf| min/med/max = {sizes}, emin > 0 on {forced}, E empty on {empty}")
    return forced


def val2q(x):
    return val2(abs(x.numerator))


def step_q(x):
    y = 3 * x + 1
    return y / (1 << val2q(y))


def ghost_foil():
    start = Fraction(-5, 7)
    orb = reduce(lambda acc, _: acc + [step_q(acc[-1])], range(8), [start])
    cyc = [Fraction(5, 7), Fraction(11, 7)]
    assert orb[3] == cyc[0] and orb[4] == cyc[1] and orb[5] == cyc[0]
    print(f"  ghost: 3n+1 orbit of -5/7 = {list(map(str, orb[:6]))} (pre-periodic into the Z[1/7] ghost cycle 5/7 <-> 11/7)")
    R = Fraction(11, 5)

    def check(Wx):
        W, x = Wx
        r0 = x.numerator * pow(x.denominator, -1, 1 << W) % (1 << W)
        u = (x - r0) / (1 << W)
        t, q = overflow_data(3, 1, r0, W)
        raw = 3 ** t * u + q
        e = val2q(raw)
        N = raw / (1 << e)
        assert N == reduce(lambda y, _: step_q(y), range(t), x)
        assert ((1 << e) * N - q).numerator % 3 ** t == 0 and N in cyc
        emin, emax = e_bounds(3, t, q, r0, W, R)
        in_env = Fraction(1) / R <= N / x <= R
        return (W, str(x), t, e, emin <= e <= emax, in_env, u.denominator == 1 and u >= 1)

    rows = list(map(check, product((4, 16, 20), cyc)))
    print("    (W, x, t, e, e in E(r, 11/5), ratio in envelope, u in N with u >= 1):")
    print("\n".join(map(lambda r: f"      {r}", rows)))
    assert all(map(lambda r: r[5] and not r[6], rows))
    return rows


# ---------------------------------------------------------------------------------------------

def verify_ast_clean(path_str):
    tree = ast.parse(pathlib.Path(path_str).read_text(encoding="utf-8"))
    banned = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    hits = list(filter(lambda node: isinstance(node, banned), ast.walk(tree)))
    assert not hits, f"AST loop/comprehension violation: {hits}"
    print("AST_CLEAN")


def main():
    t_start = time.time()
    s16 = list(filter(lambda r: not w_shielded(16, r), range(1, 1 << 16, 2)))
    s20 = list(filter(lambda r: not w_shielded(20, r), range(1, 1 << 20, 2)))
    assert len(s16) == 2904 and len(s20) == 31731

    print("Q1  E(r0, R) and output classes mod 3^t (unit classes = 2*3^(t-1))")
    d16 = q1_table(16, s16, 1)
    d20 = q1_table(20, s20, 5)
    print("    (distinctness of the classes q*2^(-e) mod 3^t checked on all W=16 residues and every 5th W=20 residue)")
    minimum_only_row(16, d16)
    minimum_only_row(20, d20)
    confinement_check(16, d16, 24)
    confinement_check(20, d20[::4], 12)
    tightness_check(16, d16[::8])
    tightness_check(20, d20[::40])
    # uniform inequality behind the Lean candidate, on ALL odd residues mod 2^16 (not only unshielded)
    assert all(map(lambda r: (lambda tq: 4 * (1 << 16) * (3 ** tq[0] + tq[1]) < 5 * 3 ** tq[0] * ((1 << 16) + r)
                              and tq[1] * (1 << 16) > 3 ** tq[0] * r)(overflow_data(3, 1, r, 16)), range(1, 1 << 16, 2)))
    print("  uniform bounds 3^t r0 < 2^W q and 4*2^W (3^t + q) < 5*3^t (2^W + r0) hold for all odd r0 < 2^16")

    print("Q2  transfer graph / closed walks / N-realizability triage")
    brute_force_complete_graph(8, 3)
    exhaustive_two_handoffs(5, 3)
    closed_walk_triage(20, s20, 30)
    pat2, n2, xs2 = ghost_closure(20, [s20[1000], s20[20000]], 3, "2-cycle pattern")
    pat3, n3, xs3 = ghost_closure(20, [s20[777], s20[15000], s20[30000]], 2, "3-cycle pattern")
    ghost_closure(20, [27, 31], 3, "small-residue pattern (27, 31)")
    print("  => PREDICTION HELD: bounded e gives NO restriction on closed walks; each closed walk is realised by integers")
    print("     n > 2^28 (a full class mod 2^P), and its only exactly periodic 2-adic point is a non-natural rational ghost.")

    print("Q4  what the size bound buys / compounding")
    compounding_check(20, pat2)
    sizes, by_t = compounding_fraction(20, d20, 16)
    pa, pb = sizes[pat2[0][0]], sizes[pat2[1][0]]
    na, nb = pa[1][1] - pa[1][0] + 1, pb[1][1] - pb[1][0] + 1
    one, two = Fraction(na, 2 * 3 ** (pa[0] - 1)), Fraction(na * nb, 2 * 3 ** (pa[0] + pb[0] - 1))
    assert two < one
    print(f"  R=2^16 example walk {pat2[0][0]} -> {pat2[1][0]}: one hand-off pins N to {na} of 2*3^{pa[0] - 1} classes ({ppm(one)});"
          f" two hand-offs pin N' to {na}*{nb} = {na * nb} of 2*3^{pa[0] + pb[0] - 1} classes ({(two * 10 ** 15).numerator // (two * 10 ** 15).denominator}e-15)")
    print(f"  W=20 unshielded t histogram: {sorted(by_t.items())}")

    print("Q3  foils")
    cycle_foil(3, -1, [5, 7], "3n-1")
    cycle_foil(3, -1, [17, 25, 37, 55, 41, 61, 91], "3n-1")
    cycle_foil(5, 1, [13, 33, 83], "5n+1")
    cycle_foil(5, 1, [17, 43, 27], "5n+1")
    f3 = foil_profile(3, 1, 12, 4, "3n+1")
    foil_profile(3, -1, 12, 4, "3n-1")
    f5 = foil_profile(5, 1, 12, 4, "5n+1")
    assert f5 > f3
    # closed pseudo-walks exist identically for 3n-1 (the +1/-1 carry is invisible to the e-interval)
    pm = [(5, 1), (7, 2)]
    nm, Pm = solve_pattern(3, -1, 3, pm, 5, 3)
    xm = walk_pattern(3, -1, 3, nm + (1 << Pm) * (1 << 20), pm)
    assert xm[0] > THRESH and xm[2] % 8 == 5 and xm[2] != xm[0]
    xc = walk_pattern(3, -1, 1, 5, [(1, 0), (1, 1)])
    assert xc == [5, 7, 5]
    print(f"  3n-1 pseudo-walk (W=3) with the residues of the real cycle realised by non-periodic n = {xm[0]};"
          f" the real cycle 5 -> 7 -> 5 is the same kind of closed walk (W=1, e = 0, 1)")
    ghost_foil()
    print("  density foil: the confinement lemma is pointwise (for all u >= 1, conditional on the envelope); the class")
    print("     fractions count residue classes, not integers; no step is statistical, and no exclusion is claimed.")

    verify_ast_clean(__file__)
    print(f"runtime_seconds ~ {int(time.time() - t_start)}")
    print("OVERFLOW_SIZE_BRIDGE_LAB_ALL_PASSED")


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
