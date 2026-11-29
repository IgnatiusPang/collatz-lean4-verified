"""Phase 72 Track 2 lab: why only 2 primitive Phi_5 orbits for S <= 60 and not about 12?

Setting: S = 5 S', A = 5 A', gcd(S', A') = 1, X = 2^S', Y = 3^A', 3^A < 2^S, q = X - Y,
    Phi_5 = X^4 + X^3 Y + X^2 Y^2 + X Y^3 + Y^4,   D = 2^S - 3^A = q Phi_5,
    wordC(pos) = sum_j 3^(A-1-j) 2^pos[j]   (same convention as the Lean `wordC`).
cyclotomic_phi5_deep_search_lab.py found exactly two primitive rotation orbits with
Phi_5 | wordC over the 29 coprime shapes with S <= 60; the count C(S, A) / (S Phi_5) says 12.

Candidate explanations: (a) the heuristic is wrong, (b) Poisson variance, (c) a congruence or
algebraic obstruction thinning wordC = 0 (mod Phi_5).

Sections (all exact int / Fraction; numpy int64 only where an overflow bound is asserted):
  A. honest expectation sum (C(S, A) - C(S', A')) / (S Phi_5) and a rational enclosure of the
     Poisson tail P(N <= 2).
  B. exact distribution of wordC mod p, every prime p | Phi_5 with p < 2^20, all 29 shapes
     (transfer-matrix count over (weight, residue), no enumeration).
  C. exact distribution of wordC mod Phi_5 over ALL words for the shapes with S <= 30, zero
     bucket split into 5-fold repeats u^5 and primitive words; plus d = 2 controls where the
     zero bucket is large enough to be resolved by the weight split of the two halves.
  D. independent re-derivation of the hits.  Phi_5 n = wordC(w)  iff  n = q wordC(w) / D, the
     start of the rational cycle of w scaled by q, so a primitive hit orbit is exactly a cycle
     of T_q(n) = n / 2 or (3 n + q) / 2 on positive integers with S steps, A odd steps and
     minimal period S.  The cycle minimum m obeys 2^S m^A <= (3 m + q)^A (product of
     n_(i+1) / n_i around the cycle), so scanning every m up to that exact bound is complete.
  E. the same exact cycle count on larger shapes (S' = 13..18, d = 5 and d = 2): an
     out-of-sample test of the heuristic with far more than 12 expected orbits.
Loop-free: map / filter / reduce / itertools / numpy only; AST gate first.
Run: python simulations/discovery/phi5_deficit_distribution_lab.py
"""
import ast
import pathlib
import time
from fractions import Fraction
from functools import reduce
from itertools import chain, combinations
from math import comb, factorial, gcd

import numpy as np
from sympy import factorint, isprime

HERE = pathlib.Path(__file__)
P_CAP = 2 ** 20
WITNESS_A = 0x5ae08de96e39
WITNESS_B = 0x8a473dcf4f793


def ast_gate():
    tree = ast.parse(HERE.read_text())
    bad = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While, ast.ListComp,
                                                ast.SetComp, ast.DictComp, ast.GeneratorExp)),
                       ast.walk(tree)))
    assert not bad
    return "AST gate: no for/while/comprehension nodes"


def dec(num, den, k=4):
    """Exact truncated decimal of the non-negative rational num / den."""
    assert num >= 0 and den > 0
    return "%d.%0*d" % ((num * 10 ** k // den) // 10 ** k, k, (num * 10 ** k // den) % 10 ** k)


def fdec(x, k=4):
    return dec(x.numerator, x.denominator, k)


def word_c(pos):
    a = len(pos)
    return sum(map(lambda j, p: 3 ** (a - 1 - j) << p, range(a), pos))


def pos_mask(pos):
    return sum(map(lambda p: 1 << p, pos))


def rotations(m, S):
    full = (1 << S) - 1
    return tuple(map(lambda p: ((m >> p) | (m << (S - p))) & full, range(S)))


def is_primitive(m, S):
    return not any(map(lambda r: r == m, rotations(m, S)[1:]))


def cofactor(d, Sp, Ap):
    """(q, D / q) with D = 2^(d S') - 3^(d A'); D / q is Phi_5 for d = 5 and Phi_2 for d = 2."""
    q = 2 ** Sp - 3 ** Ap
    D = 2 ** (d * Sp) - 3 ** (d * Ap)
    assert q > 0 and D % q == 0
    return q, D // q


def phi5(Sp, Ap):
    X = 2 ** Sp
    Y = 3 ** Ap
    P = X ** 4 + X ** 3 * Y + X ** 2 * Y ** 2 + X * Y ** 3 + Y ** 4
    assert cofactor(5, Sp, Ap)[1] == P
    return P


def shapes(lo, hi):
    return tuple(chain.from_iterable(map(
        lambda Sp: map(lambda Ap: (Sp, Ap), filter(
            lambda Ap: gcd(Sp, Ap) == 1 and 3 ** Ap < 2 ** Sp, range(1, Sp))), range(lo, hi))))


def expected(d, Sp, Ap):
    """Heuristic number of primitive hit orbits: (#primitive words) / (S * cofactor)."""
    S = d * Sp
    # gcd(S', A') = 1 and d prime: the non-primitive weight-A words are exactly the u^d
    return Fraction(comb(S, d * Ap) - comb(Sp, Ap), S * cofactor(d, Sp, Ap)[1])


# ---------------------------------------------------------------- A. Poisson enclosure

def exp_bounds(x):
    """Rational (lower, upper) bounds on e^x for a rational x >= 0."""
    n = 4 * (x.numerator // x.denominator) + 90
    part = sum(map(lambda k: x ** k / factorial(k), range(n + 1)))
    rem = x ** (n + 1) / factorial(n + 1) / (1 - x / (n + 2))
    return part, part + rem


def poisson_le(lam, m=2):
    """Rational enclosure of P(Poisson(lam) <= m) = e^-lam sum_(k <= m) lam^k / k!."""
    lo = Fraction(lam.numerator * 10 ** 9 // lam.denominator, 10 ** 9)
    hi = lo + Fraction(1, 10 ** 9)
    poly = lambda t: sum(map(lambda k: t ** k / factorial(k), range(m + 1)))
    # the tail is decreasing in lam
    return poly(hi) / exp_bounds(hi)[1], poly(lo) / exp_bounds(lo)[0]


def section_a(sh):
    naive = sum(map(lambda t: Fraction(comb(5 * t[0], 5 * t[1]), 5 * t[0] * phi5(*t)), sh))
    lam = sum(map(lambda t: expected(5, *t), sh))
    lo, hi = poisson_le(lam)
    print("A. expectation over %d coprime shapes with S <= %d:" % (
        len(sh), 5 * max(map(lambda t: t[0], sh))))
    print("   naive  sum C(S, A) / (S Phi_5)                   = %s" % fdec(naive, 6))
    print("   honest sum (C(S, A) - C(S', A')) / (S Phi_5)     = %s" % fdec(lam, 6))
    print("   (filters 3^A < 2^S, gcd(S', A') = 1, primitive only: already in force, the "
          "repeat correction is %s)" % fdec(naive - lam, 6))
    print("   P(Poisson(honest) <= 2) in [%s, %s]" % (fdec(lo, 8), fdec(hi, 8)))
    return lam


# ---------------------------------------------------------------- B. wordC mod p, exact

def mod_p_hist(S, A, p):
    """Exact number of weight-A words of length S per residue of wordC mod p."""
    assert comb(S, S // 2) < 2 ** 62
    r = np.arange(p, dtype=np.int64)

    def step(cnt, t):
        new = cnt.copy()
        # appending a one at position t: c -> 3 c + 2^t, a permutation of the residues
        new[1:, (3 * r + pow(2, t, p)) % p] += cnt[:-1, :]
        return new

    start = np.zeros((A + 1, p), dtype=np.int64)
    start[0, 0] = 1
    h = tuple(reduce(step, range(S), start)[A].tolist())
    assert sum(h) == comb(S, A)
    return h


def prime_row(Sp, Ap, p):
    S = 5 * Sp
    A = 5 * Ap
    C = comb(S, A)
    h = mod_p_hist(S, A, p)
    chi_num = p * sum(map(lambda v: v * v, h)) - C * C      # chi2 = chi_num / C
    dev = max(map(lambda v: abs(v * p - C), h))
    print("   (S, A)=(%2d, %2d) p=%7d  C/p=%s  n0*p/C=%s  min*p/C=%s  max*p/C=%s  "
          "max|n*p/C-1|=%s ppm  chi2/dof=%s" % (
              S, A, p, dec(C, p, 1), dec(h[0] * p, C, 6), dec(min(h) * p, C, 6),
              dec(max(h) * p, C, 6), dec(dev * 10 ** 6, C, 1), dec(chi_num, C * (p - 1), 3)))
    return (S, A, p, C, h[0], dev)


def section_b(sh):
    print("B. exact distribution of wordC mod p over all C(S, A) words, primes p | Phi_5, "
          "p < 2^20:")

    def shape_rows(t):
        P = phi5(*t)
        f = factorint(P)
        assert reduce(lambda a, b: a * b, map(lambda p: p ** f[p], f)) == P
        assert all(map(isprime, f))
        assert all(map(lambda p: p == 5 or p % 5 == 1, f))
        return tuple(map(lambda p: prime_row(t[0], t[1], p),
                         sorted(filter(lambda p: p < P_CAP, f))))

    rows = tuple(chain.from_iterable(map(shape_rows, sh)))
    big = tuple(filter(lambda r: r[3] >= 10 ** 6 * r[2], rows))
    worst = max(map(lambda r: Fraction(abs(r[4] * r[2] - r[3]), r[3]), big))
    print("   %d (shape, p) pairs; among the %d with C/p >= 10^6 the zero bucket deviates "
          "from C/p by at most %s ppm" % (len(rows), len(big), fdec(worst * 10 ** 6, 1)))
    return worst


# ---------------------------------------------------------------- C. wordC mod Phi, exact

def half_table(n):
    """All 2^n words of length n: index = bitmask, (exact wordC, weight)."""
    assert 6 ** n < 2 ** 62
    step = lambda cw, t: (np.concatenate((cw[0], 3 * cw[0] + np.int64(1 << t))),
                          np.concatenate((cw[1], cw[1] + np.int64(1))))
    return reduce(step, range(n), (np.zeros(1, dtype=np.int64), np.zeros(1, dtype=np.int64)))


def split_hists(S, A, P):
    """Per weight split a1 (ones in [0, h1)): (a1, pairs, residue histogram mod P)."""
    assert P < 2 ** 31
    h1 = S // 2
    c1, w1 = half_table(h1)
    c2, w2 = half_table(S - h1)

    def split(a1):
        a2 = A - a1
        # wordC = 3^a2 c(lo) + 2^h1 c(hi); every product below is < 2^62
        lo = (c1[w1 == a1] % P) * (3 ** a2 % P) % P
        hi = (c2[w2 == a2] % P) * (2 ** h1 % P) % P
        res = ((lo[None, :] + hi[:, None]) % P).ravel()
        return (a1, len(res), np.bincount(res, minlength=P))

    return tuple(map(split, range(max(0, A - (S - h1)), min(h1, A) + 1)))


def full_row(d, Sp, Ap):
    S = d * Sp
    A = d * Ap
    P = cofactor(d, Sp, Ap)[1]
    C = comb(S, A)
    parts = split_hists(S, A, P)
    assert sum(map(lambda t: t[1], parts)) == C
    h = reduce(lambda a, b: a + b, map(lambda t: t[2], parts))
    n0 = int(h[0])
    reps = comb(Sp, Ap)
    rep5 = ((1 << S) - 1) // ((1 << Sp) - 1)
    # every d-fold repeat u^d hits residue 0 (exact int check)
    assert all(map(lambda u: word_c(tuple(filter(
        lambda i: (pos_mask(u) * rep5) >> i & 1, range(S)))) % P == 0,
        combinations(range(Sp), Ap)))
    prim = n0 - reps
    assert prim >= 0 and prim % S == 0
    sq = int(np.dot(h, h))
    print("   d=%d (S, A)=(%2d, %2d) C=%d Phi=%d C/Phi=%s | buckets: occupied %d, min %d, "
          "max %d, chi2/dof=%s | residue 0: %d = %d repeats u^%d + %d primitive (%d orbits, "
          "heuristic %s)" % (
              d, S, A, C, P, dec(C, P, 4), int(np.count_nonzero(h)), int(h.min()),
              int(h.max()), dec(P * sq - C * C, C * (P - 1), 4), n0, reps, d, prim, prim // S,
              fdec(expected(d, Sp, Ap), 4)))
    return (d, Sp, Ap, prim // S, parts, P)


def split_table(row):
    d, Sp, Ap, _, parts, P = row
    reps = comb(Sp, Ap)
    line = lambda t: "      ones in first half = %2d: primitive words at residue 0: %5d, " \
        "uniform count %s" % (t[0], int(t[2][0]) - (reps if t[0] == Ap else 0),
                              dec(t[1] - (reps if t[0] == Ap else 0), P, 2))
    print("\n".join(map(line, parts)))


def section_c():
    print("C. exact distribution of wordC mod Phi_5 over all words, d = 5 shapes with "
          "S <= 30:")
    rows5 = tuple(map(lambda t: full_row(5, *t), shapes(2, 7)))
    print("   d = 2 controls (wordC mod Phi_2 = 2^S' + 3^A'), where C / Phi is large:")
    rows2 = tuple(map(lambda t: full_row(2, *t), ((11, 5), (13, 6), (13, 7))))
    print("   d = 2, (S, A) = (26, 12): residue 0 by weight split (a 2-block word is "
          "balanced when both halves carry A' ones):")
    split_table(rows2[1])
    return rows5 + rows2


# ---------------------------------------------------------------- D / E. 3 n + q cycles

def min_bound(q, S, A):
    """Largest m >= 0 with 2^S m^A <= (3 m + q)^A (exact bisection; needs 3^A < 2^S)."""
    ok = lambda m: (m ** A << S) <= (3 * m + q) ** A
    assert ok(0) and not ok(2 ** 70)
    cut = lambda lh, _: ((lh[0] + lh[1]) // 2, lh[1]) if ok((lh[0] + lh[1]) // 2) \
        else (lh[0], (lh[0] + lh[1]) // 2)
    lo, hi = reduce(cut, range(80), (0, 2 ** 70))
    assert hi == lo + 1 and ok(lo) and not ok(hi)
    return lo


def cycle_minima(d, Sp, Ap):
    """All m that are the minimum of a T_q cycle with exactly d S' steps, d A' odd steps and
    minimal period d S'.  Entries are zeroed once dead, and a live entry n satisfies
    n + q <= (m + q) (3/2)^(odd steps so far), so int64 never overflows (asserted)."""
    S = d * Sp
    A = d * Ap
    q = cofactor(d, Sp, Ap)[0]
    B = min_bound(q, S, A)
    assert (B + q) * 3 ** A < 2 ** (61 + A) and B < 10 ** 8
    n0 = np.arange(1, B + 1, dtype=np.int64)

    def step(st, t):
        x, k, alive = st
        odd = (x & 1) == 1
        x2 = np.where(odd, (3 * x + q) >> 1, x >> 1)
        k2 = k + odd
        alive2 = alive & (x2 >= n0) & (k2 <= A) & ((x2 != n0) | (t == S))
        return (np.where(alive2, x2, 0), k2, alive2)

    x, k, alive = reduce(step, range(1, S + 1),
                         (n0, np.zeros(B, dtype=np.int64), np.ones(B, dtype=bool)))
    return tuple(n0[alive & (x == n0) & (k == A)].tolist())


def cycle_word(n, q, S):
    step = lambda st, t: ((3 * st[0] + q) // 2, st[1] + (t,)) if st[0] % 2 \
        else (st[0] // 2, st[1])
    end, pos = reduce(step, range(S), (n, ()))
    assert end == n
    return pos


def cycle_row(d, Sp, Ap):
    """(d, S', A', expected, ((n, positions), ...)) with every hit re-verified in exact int."""
    S = d * Sp
    A = d * Ap
    q, P = cofactor(d, Sp, Ap)
    D = q * P
    hits = tuple(map(lambda n: (n, cycle_word(n, q, S)), cycle_minima(d, Sp, Ap)))
    assert all(map(lambda h: len(h[1]) == A and word_c(h[1]) == h[0] * P
                   and is_primitive(pos_mask(h[1]), S), hits))
    return (d, Sp, Ap, expected(d, Sp, Ap), hits, D)


def section_d(sh, full_rows):
    print("D. independent complete re-derivation: primitive Phi_5 hit orbits = cycles of "
          "T_q, q = 2^S' - 3^A', with (S, A) steps:")
    rows = tuple(map(lambda t: cycle_row(5, *t), sh))
    hits = tuple(chain.from_iterable(map(
        lambda r: map(lambda h: (r[1], r[2], r[5]) + h, r[4]), rows)))
    # agreement with the exhaustive histograms of section C (d = 5 and d = 2)
    assert all(map(lambda f: len(cycle_row(f[0], f[1], f[2])[4]) == f[3], full_rows))
    print("   cycle counts agree with the exhaustive residue-0 counts of section C "
          "(%d shapes)" % len(full_rows))

    def show(h):
        Sp, Ap, D, n, pos = h
        S = 5 * Sp
        P = phi5(Sp, Ap)
        c = word_c(pos)
        m = pos_mask(pos)
        assert c % P == 0 and c == n * P and c % D != 0 and c % (2 ** Sp - 3 ** Ap) != 0
        assert is_primitive(m, S) and P > 2 ** 27 and 3 ** (5 * Ap) < 2 ** S
        assert m.bit_count() == 5 * Ap
        print("   HIT (S, A)=(%d, %d): wordC = %d * Phi_5, Phi_5 = %d > 2^27, "
              "wordC %% Phi_5 = %d, wordC %% D = %d (nonzero), wordC %% (X - Y) = %d (nonzero), "
              "primitive: %s\n      bitmask %s\n      ones at %s\n      min-rotation bitmask %s" % (
                  S, 5 * Ap, n, P, c % P, c % D, c % (2 ** Sp - 3 ** Ap), is_primitive(m, S),
                  hex(m), pos, hex(min(rotations(m, S)))))
        return m

    masks = tuple(map(show, hits))
    assert masks == (WITNESS_A, WITNESS_B)
    print("   total over the %d shapes with S <= 60: %d primitive orbits (deep search lab: 2)"
          % (len(sh), len(hits)))
    return len(hits)


def rho_band(rows, lo, hi):
    sel = tuple(filter(lambda r: lo <= Fraction(r[2], r[1]) < hi, rows))
    return (len(sel), sum(map(lambda r: len(r[4]), sel)), sum(map(lambda r: r[3], sel)))


def section_e(lam):
    print("E. out-of-sample: the same exact count for S' = 13..18 (d = 5, S = 65..90):")
    rows = tuple(map(lambda t: cycle_row(5, *t), shapes(13, 19)))
    shown = sorted(filter(lambda r: r[3] >= 5, rows), key=lambda r: Fraction(r[2], r[1]))
    print("\n".join(map(lambda r: "   (S', A')=(%2d, %2d) A/S=%s  observed %3d  heuristic %s  "
                        "ratio %s" % (r[1], r[2], dec(r[2], r[1], 3), len(r[4]), fdec(r[3], 2),
                                      fdec(len(r[4]) / r[3], 3)), shown)))
    obs = sum(map(lambda r: len(r[4]), rows))
    exp = sum(map(lambda r: r[3], rows))
    assert not any(map(lambda r: any(map(lambda h: word_c(h[1]) % r[5] == 0, r[4])), rows))
    bands = tuple(map(lambda b: (b,) + rho_band(rows, *b), (
        (Fraction(0), Fraction(9, 20)), (Fraction(9, 20), Fraction(11, 20)),
        (Fraction(11, 20), Fraction(1)))))
    print("\n".join(map(lambda b: "   A/S in [%s, %s): %2d shapes, observed %3d, heuristic %s" % (
        fdec(b[0][0], 2), fdec(b[0][1], 2), b[1], b[2], fdec(b[3], 2)), bands)))
    print("   d = 5 total: observed %d orbits, heuristic %s, ratio %s; none has D | wordC" % (
        obs, fdec(exp, 2), fdec(obs / exp, 4)))
    lo, hi = poisson_le(exp, obs)
    assert 0 < lo <= hi
    print("   P(Poisson(heuristic) <= %d) < 10^-%d" % (
        obs, len(str(hi.denominator // hi.numerator)) - 1))
    rows2 = tuple(map(lambda t: cycle_row(2, *t), shapes(2, 19)))
    obs2 = sum(map(lambda r: len(r[4]), rows2))
    exp2 = sum(map(lambda r: r[3], rows2))
    print("   d = 2 total (S' = 2..18): observed %d orbits, heuristic %s, ratio %s" % (
        obs2, fdec(exp2, 2), fdec(obs2 / exp2, 4)))
    scaled = lam * obs / exp
    slo, shi = poisson_le(scaled)
    print("   descriptive rescaling: S <= 60 expectation %s * %s = %s, "
          "P(Poisson <= 2) in [%s, %s]" % (fdec(lam, 4), fdec(obs / exp, 4), fdec(scaled, 4),
                                           fdec(slo, 4), fdec(shi, 4)))
    return obs, exp, obs2, exp2, bands


def main():
    t0 = time.perf_counter_ns()
    print(ast_gate())
    sh = shapes(2, 13)
    assert len(sh) == 29
    print("PREDICTION: (a) predicts an honest expectation far below 12; (b) predicts uniform "
          "residues and an out-of-sample count (section E) inside the Poisson range of the "
          "heuristic; (c) predicts a zero bucket of wordC mod p off C/p for some prime "
          "p | Phi_5, or an exact identity excluding hits.")
    lam = section_a(sh)
    worst = section_b(sh)
    full_rows = section_c()
    found = section_d(sh, tuple(map(lambda r: r[:4], full_rows)))
    obs, exp, obs2, exp2, bands = section_e(lam)
    assert found == 2 and Fraction(12) < lam < Fraction(25, 2)
    assert worst < Fraction(1, 10 ** 3)
    assert 3 * obs < exp and obs2 < exp2
    # the shortfall concentrates at small A / S
    assert bands[0][2] * bands[2][3] < bands[2][2] * bands[0][3]
    print("OUTCOME: honest expectation %s (bookkeeping does not shrink it); wordC mod p is "
          "uniform for every prime p | Phi_5 tested (zero bucket within %s ppm of C/p once "
          "C/p >= 10^6); yet the exact out-of-sample count is %d orbits against %s "
          "(d = 5) and %d against %s (d = 2), with the shortfall growing as A/S falls." % (
              fdec(lam, 4), fdec(worst * 10 ** 6, 1), obs, fdec(exp, 2), obs2, fdec(exp2, 2)))
    print("VERDICT: (a) the heuristic is wrong, but not through its filters: its assumption "
          "that residue 0 of the full modulus Phi_5 is a generic residue class fails. "
          "(b) is rejected (a %s-fold systematic shortfall on %s expected orbits is not "
          "Poisson variance). (c) is not established: there is no congruence obstruction "
          "(wordC mod p is uniform) and no exact excluding identity was found; the thinning "
          "is a measured shortfall that depends on A/S (hits are integer cycles of "
          "3 n + q, q = 2^S' - 3^A'), not a proved lemma." % (fdec(exp / obs, 2), fdec(exp, 2)))
    print("runtime %d s" % ((time.perf_counter_ns() - t0) // 10 ** 9))
    print("PHI5_DEFICIT_DISTRIBUTION_LAB_ALL_PASSED")


main()
