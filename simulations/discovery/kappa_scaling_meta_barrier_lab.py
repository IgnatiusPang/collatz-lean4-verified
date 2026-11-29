#!/usr/bin/env python3
"""Phase 67 Track 8 lab: kappa scaling of the m-cycle ceiling and the ghost meta-barrier.

Shortcut map T(x) = x/2 | (3x+1)/2.  A parity word w (length S, A ones, 3^A < 2^S) has the unique
rational cycle x_0 = C(w) / D, D = 2^S - 3^A, C(w) = sum_j 3^(A-1-j) 2^(p_j) (p_j = position of
the j-th one; Lean: shortcutWordDrift / christoffelC).  All elements are N_i / D with integer N_i.

Side A.  Ceiling m_max(X0, kappa) of the library chain (no AllPairs envelope refinement):
  SQ  (m_circuit_vertex_squeeze)   2^S (X + 1 - m) <= 3^A (X + 1),  D (X + 1 - m) <= 3^A m
  ME  (ScaledRhinForm23 K kappa)   3^A <= D K S^kappa               (11801 <= A)
  TE  (cycle_totalOdd_le_tele485)  x_min + 1 < 2^E  ==>  A <= R(m) (E + 1),
                                   R(m) = 485^m // (179 * 306^(m-1)) + 1
  CF  least A with 3^A < 2^S and SQ: exact one-sided continued-fraction bound A_low(X, m).
  Close:     A_low > R(m) (bits(m K (2 A_low)^kappa) + kappa + 1).
  Bootstrap: x_min + 1 >= 2^((A_low - 1) // R(m) - 1) (contrapositive of TE), then CF again.
Side B.  Balanced (mechanical, isMechOne A S 0: ones at floor(j S / A)) near-critical ghosts.

Exact int / Fraction arithmetic only.  log2(3) enters only through an exact integer enclosure
(atanh series with explicit remainder), validated against exact 2^p vs 3^q comparisons.
Run from the repository root:  python3 simulations/discovery/kappa_scaling_meta_barrier_lab.py
"""
import ast
import pathlib
import sys
from bisect import bisect_left
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import accumulate, chain, count, islice, product, takewhile
from math import gcd

sys.setrecursionlimit(10000)
P = 9216
ONE = 1 << P
K14 = 11801 ** 22890
A_MIN = 11801
CAP_BITS = 4000


# ----------------------------------------------------------------------------- formatting
def dec(num, den, d=4):
    q = num * 10 ** d // den
    return str(q // 10 ** d) + "." + str(q % 10 ** d).zfill(d)


def big(n):
    return str(n) if n < 10 ** 10 else "~2^" + str(n.bit_length() - 1)


def row(cells):
    return "  " + " | ".join(map(str, cells))


# ----------------------------------------------------------------------------- words / cycles
def least_S(A):
    return (3 ** A).bit_length()


def balanced_word(A, S):
    pos = frozenset(map(lambda j: j * S // A, range(A)))
    return tuple(map(lambda k: 1 if k in pos else 0, range(S)))


def run_word(runs):
    return reduce(lambda w, ab: w + (1,) * ab[0] + (0,) * ab[1], runs, ())


def drift(w, q=3):
    return reduce(lambda st, b: (st[0] * q if b else st[0], (st[0] if b else 0) + 2 * st[1]),
                  reversed(w), (1, 0))[1]


def circuits(w):
    return sum(map(lambda k: 1 if (w[k] and not w[k - 1]) else 0, range(len(w))))


def make_step(q, c, den):
    def step(st, b):
        N = st[0]
        assert N % 2 == b, "word is not the 2-adic parity word of its cycle"
        N2 = (q * N + c * den) // 2 if b else N // 2
        return (N2, min(st[1], N2), max(st[2], N2), st[3] + (1 if N2 % den == 0 else 0))
    return step


def cycle_stats(w, q=3, c=1):
    """(S, A, den, Nmin, Nmax, #integral elements, m); elements are N / den, den = |2^S - q^A|."""
    S, A = len(w), sum(w)
    D = 2 ** S - q ** A
    assert c * D > 0, "no positive cycle for this sign"
    den, N0 = abs(D), drift(w, q)
    st = reduce(make_step(q, c, den), w, (N0, N0, N0, 0))
    assert st[0] == N0 and st[1] > 0 and st[3] in (0, S)
    return (S, A, den, st[1], st[2], st[3], circuits(w))


@lru_cache(maxsize=None)
def balanced_stats(A, S):
    return cycle_stats(balanced_word(A, S))


def norms(st):
    """x_min*D/3^A, x_min*D/(A*3^A), x_min*D/(m*3^A), 3*x_min*D/(A*2^S), x_max/x_min."""
    S, A, D, mn, mx, _, m = st
    return (Fraction(mn, 3 ** A), Fraction(mn, A * 3 ** A), Fraction(mn, m * 3 ** A),
            Fraction(3 * mn, A * 2 ** S), Fraction(mx, mn))


def universal_laws(st):
    S, A, D, mn, _, _, m = st
    return (mn >= 3 ** A - 2 ** A,            # L: D x_min >= 3^A - 2^A
            3 * mn <= A * 2 ** S,             # U: 3 D x_min <= A 2^S
            mn + D <= m * 2 ** S)             # M: D (x_min + 1) <= m 2^S  (library SQ shape)


def fd(fr, d=4):
    return dec(fr.numerator, fr.denominator, d) if fr < 10 ** 9 else big(fr.numerator // fr.denominator)


def stat_row(tag, st):
    S, A, D, mn, mx, nint, m = st
    n = norms(st)
    return row((tag, "A=" + str(A), "S=" + str(S), "m=" + str(m), "x_min=" + (str(Fraction(mn, D)) if D < 1000 else big(mn // D)),
                "xmax/xmin=" + fd(n[4], 3), "xminD/3^A=" + fd(n[0], 3),
                "/A=" + fd(n[1]), "/m=" + fd(n[2]), "3xminD/(A2^S)=" + fd(n[3]),
                "INTEGRAL" if nint else "ghost"))


# ----------------------------------------------------------------------------- log2(3) enclosure
def atanh_inv(n):
    terms = P // 3 + 8
    s = reduce(lambda st, k: (st[0] * n * n, st[1] + ONE // ((2 * k + 1) * st[0])),
               range(terms), (n, 0))[1]
    return (s, s + terms + 2)


A3, A5 = atanh_inv(3), atanh_inv(5)
LN2_LO, LN2_HI = 2 * A3[0], 2 * A3[1]
LN3_LO, LN3_HI = LN2_LO + 2 * A5[0], LN2_HI + 2 * A5[1]
TH_LO = LN3_LO * ONE // LN2_HI
TH_HI = -((-LN3_HI * ONE) // LN2_LO)


def cf_step(st, _):
    if st is None or st[0][1] == 0 or st[1][1] == 0:
        return None
    (n1, d1), (n2, d2) = st[0], st[1]
    a1, a2 = n1 // d1, n2 // d2
    return ((d1, n1 - a1 * d1), (d2, n2 - a2 * d2), a1) if a1 == a2 else None


def conv_entry(c):
    p, q = c[2], c[3]
    lo, hi = p * ONE - q * TH_HI, p * ONE - q * TH_LO
    assert lo > 0 or hi < 0, "enclosure too coarse"
    return (p, q, 1, lo, hi) if lo > 0 else (p, q, -1, -hi, -lo)


def build_convergents():
    states = accumulate(range(9000), cf_step, initial=((TH_LO, ONE), (TH_HI, ONE), None))
    digits = map(lambda s: s[2], takewhile(lambda s: s is not None, islice(states, 1, None)))
    convs = islice(accumulate(digits, lambda c, a: (c[2], c[3], a * c[2] + c[0], a * c[3] + c[1]),
                              initial=(0, 1, 1, 0)), 1, None)
    return tuple(map(conv_entry, takewhile(lambda c: c[3].bit_length() <= P // 2 - 64, convs)))


CONV = build_convergents()
UP = tuple(range(1, len(CONV), 2))
NEG_UP_DHI = tuple(map(lambda n: -CONV[n][4], UP))


def validate_convergents():
    assert all(map(lambda n: CONV[n][2] == (1 if n % 2 else -1), range(len(CONV))))
    small = tuple(filter(lambda c: c[1] <= 200000, CONV))
    assert all(map(lambda c: (2 ** c[0] > 3 ** c[1]) == (c[2] == 1), small))
    assert tuple(map(lambda c: c[1], CONV[:14])) == (1, 1, 2, 5, 12, 41, 53, 306, 665, 15601,
                                                     31867, 79335, 111202, 190537)
    return (len(CONV), len(small), CONV[-1][1].bit_length())


@lru_cache(maxsize=None)
def alow(X, m):
    """Least A >= 1 admitting S with 3^A < 2^S and 2^S (X+1-m) <= 3^A (X+1)."""
    Y = X + 1 - m
    assert 4 * m < Y
    unum, uden = 6 * m * Y * Y - 3 * m * m * Y + 2 * m ** 3, 6 * Y ** 3
    lnum, lden = 12 * m * Y ** 3 - 6 * m * m * Y * Y + 4 * m ** 3 * Y - 3 * m ** 4, 12 * Y ** 4
    EL = (lnum << (2 * P)) // (lden * LN2_HI)
    EH = -((-unum << (2 * P)) // (uden * LN2_LO))
    i = bisect_left(NEG_UP_DHI, -EL)
    assert i < len(UP), "continued fraction not deep enough"
    if i == 0:
        return 1
    n = UP[i]
    U, L = CONV[n - 2], CONV[n - 1]
    assert U[3] > EH, "ambiguous convergent comparison"
    k_lo, k_hi = -((EH - U[3]) // L[4]), -((EL - U[4]) // L[3])
    assert k_lo == k_hi and 1 <= k_lo and U[1] + k_lo * L[1] <= CONV[n][1], "ambiguous k"
    return U[1] + k_lo * L[1]


def alow_brute(X, m):
    return next(filter(lambda A: 2 ** least_S(A) * (X + 1 - m) <= 3 ** A * (X + 1), count(1)))


def validate_alow():
    cases = tuple(product((300, 5000, 70000), (1, 3, 7)))
    assert all(map(lambda xm: alow(*xm) == alow_brute(*xm), cases))
    return tuple(map(lambda xm: (xm, alow(*xm)), cases))


# ----------------------------------------------------------------------------- Side A: ceiling
def tele_ratio(m):
    return 485 ** m // (179 * 306 ** (m - 1)) + 1


def closes(X, m, kap, K, boot):
    """(closed?, floor reached in bits, bootstrap rounds)."""
    R = tele_ratio(m)

    def go(Xc, depth):
        A = alow(Xc, m)
        E = m.bit_length() + K.bit_length() + kap * (2 * A).bit_length() + 1
        if A >= A_MIN and A > R * (E + kap + 1):
            return (True, Xc.bit_length(), depth)
        e_star = (A - 1) // R - 1
        X2 = 0 if e_star < 1 else (1 << min(e_star, CAP_BITS)) - 1
        assert not (boot and Xc.bit_length() >= CAP_BITS), "open at the precision cap"
        return go(X2, depth + 1) if (boot and X2 > Xc) else (False, Xc.bit_length(), depth)
    return go(X, 0)


def ceiling(xbits, kap, K, boot):
    X = 2 ** xbits + 1
    m_scan = 2 * xbits + 40
    res = tuple(map(lambda m: closes(X, m, kap, K, boot)[0], range(1, m_scan + 1)))
    m_max = len(tuple(takewhile(lambda r: r, res)))
    stray = tuple(filter(lambda m: res[m - 1], range(m_max + 1, m_scan + 1)))
    return (m_max, stray)


def measure_at_convergents(kap):
    """Upper convergents where 3^A <= D S^kappa (K = 1) is certainly violated / certainly holds."""
    ups = tuple(map(lambda n: CONV[n], UP))
    bad = tuple(filter(lambda c: c[4] * c[0] ** kap < ONE, ups))          # D/3^A <= d
    good = tuple(filter(lambda c: LN2_LO * c[3] * c[0] ** kap >= ONE * ONE, ups))  # D/3^A >= d ln 2
    return (len(ups), len(bad), len(good), tuple(map(lambda c: (c[0], c[1]), bad[:4])))


# ----------------------------------------------------------------------------- Side B: ghosts
def d_interval(A):
    S = (A * TH_LO >> P) + 1
    assert (A * TH_HI >> P) + 1 == S
    return (S, S * ONE - A * TH_HI, S * ONE - A * TH_LO)


def measure_surely(S, dlo, kap, K):
    return LN2_LO * dlo * K * S ** kap >= ONE * ONE


def find_exact_ghost(xbits, kap, K, c_num, c_den):
    """Least A in [12000, 140000] whose balanced near-critical ghost is predicted above 2^xbits."""
    def ok(A):
        S, dlo, dhi = d_interval(A)
        return (gcd(A, S) == 1 and measure_surely(S, dlo, kap, K)
                and c_num * A * ONE >= 2 * c_den * dhi * 2 ** xbits)
    return next(filter(ok, range(12000, 140001)), None)


def exact_ghost_row(xbits, kap, K, ceil_m, c_num, c_den):
    A = find_exact_ghost(xbits, kap, K, c_num, c_den)
    assert A is not None
    S, _, D, mn, mx, nint, m = st = balanced_stats(A, least_S(A))
    assert mn > 2 ** xbits * D and nint == 0 and m > ceil_m and m == S - A
    assert 3 ** A <= D * K * S ** kap and all(universal_laws(st))
    return row(("X0=2^" + str(xbits), "kappa=" + str(kap), "S=" + str(S), "A=" + str(A),
                "m=" + str(m), "ceiling=" + str(ceil_m), "bits(x_min)=" + str((mn // D).bit_length()),
                "bits(x_max)=" + str((mx // D).bit_length()), "bits(D)=" + str(D.bit_length()),
                "measure ok", "non-integral", "EXACT"))


def find_enclosure_ghost(xbits, kap, K):
    """Least lattice A = a q_n + b q_(n+1) with 2 d X0 < 1 (so x_min >= (3^A-2^A)/D > X0)."""
    idx = tuple(filter(lambda n: CONV[n + 1][1].bit_length() <= 3 * xbits + 60, range(len(CONV) - 1)))
    cands = sorted(set(filter(lambda A: A >= A_MIN,
                              map(lambda t: t[1] * CONV[t[0]][1] + t[2] * CONV[t[0] + 1][1],
                                  product(idx, range(7), range(7))))))

    def ok(A):
        S, dlo, dhi = d_interval(A)
        return (dlo > 0 and gcd(A, S) == 1 and 2 * A > S and 2 * dhi * 2 ** xbits < ONE
                and measure_surely(S, dlo, kap, K))
    return next(filter(ok, cands), None)


def enclosure_ghost_row(xbits, kap, K, ceil_m):
    A = find_enclosure_ghost(xbits, kap, K)
    assert A is not None
    S = d_interval(A)[0]
    assert S - A > ceil_m
    return row(("X0=2^" + str(xbits), "kappa=" + str(kap), "bits(S)=" + str(S.bit_length()),
                "bits(A)=" + str(A.bit_length()), "bits(m=S-A)=" + str((S - A).bit_length()),
                "ceiling=" + str(ceil_m), "x_min >= 1/(2d) > X0", "measure ok",
                "ENCLOSURE-CERTIFIED (3^A not expanded; non-integrality = Lean theorem)"))


# ----------------------------------------------------------------------------- sections
def section1():
    rows = tuple(map(lambda A: balanced_stats(A, least_S(A)), range(1, 121)))
    assert all(map(lambda st: all(universal_laws(st)), rows))
    trivial = tuple(filter(lambda st: st[5], rows))
    assert tuple(map(lambda st: st[1], trivial)) == (1, 2)       # (A/g, S/g) = (1, 2) only
    ghosts = rows[2:]
    assert all(map(lambda st: st[6] == st[0] - st[1], ghosts))   # zeros isolated: m = S - A
    ns = tuple(map(norms, ghosts))
    arg = lambda i, f: f(zip(map(lambda n: n[i], ns), map(lambda st: st[1], ghosts)))
    shown = (1, 2, 3, 4, 5, 6, 7, 8, 12, 17, 29, 41, 53, 65, 77, 94, 106, 118, 120)
    print("1. balanced near-critical words, A = 1..120, S = least with 2^S > 3^A")
    print("   convention: ones at floor(j*S/A), j < A  (isMechOne A S 0 of NoChristoffelCycles.lean)")
    print("\n".join(map(lambda A: stat_row("bal", rows[A - 1]), shown)))
    print("   integral rows:", tuple(map(lambda st: (st[1], st[0]), trivial)), "(trivial cycle only)")
    print("   extremes over A = 3..120 (value, A):")
    print("\n".join(map(lambda t: "     " + t[0] + ": min " + fd(arg(t[1], min)[0]) + " at A=" +
                        str(arg(t[1], min)[1]) + ", max " + fd(arg(t[1], max)[0]) + " at A=" +
                        str(arg(t[1], max)[1]),
                        (("x_min*D/3^A      ", 0), ("x_min*D/(A*3^A)  ", 1), ("x_min*D/(m*3^A)  ", 2),
                         ("3*x_min*D/(A*2^S)", 3), ("x_max/x_min      ", 4)))))
    growth = min(map(lambda st: Fraction(st[3], st[2] * st[1]), ghosts))
    cands = tuple(map(lambda k: (k, all(map(lambda st: k * st[3] >= st[6] * 3 ** st[1], ghosts)),
                                 all(map(lambda st: k * st[3] >= st[1] * 3 ** st[1], ghosts))),
                      (1, 2, 3, 4, 6, 9)))
    print("   min over rows of x_min / A =", fd(growth), " (x_min >= c*A: linear growth)")
    print("   candidate k*D*x_min >= m*3^A / >= A*3^A on all rows (k, m-form, A-form):", cands)
    return (min(map(lambda n: n[1], ns)), rows)


def section2():
    pairs = ((8, 5), (19, 12), (65, 41), (84, 53), (485, 306), (1054, 665), (24727, 15601))

    def fam(SA):
        S0, A = SA
        S = least_S(A)
        tag = "convergent" if S == S0 else "3^A > 2^S at S=" + str(S0) + " (no positive cycle); S+1"
        a1, b1 = A // 2, (S - A) // 2
        sts = (balanced_stats(A, S), cycle_stats(run_word(((A, S - A),))),
               cycle_stats(run_word(((a1, b1), (A - a1, S - A - b1)))))
        assert all(map(lambda st: all(universal_laws(st)), sts))
        assert sts[1][3] == 3 ** A - 2 ** A                      # m = 1: law L is an equality
        return "\n".join((("   (S0, A) = " + str(SA) + ": " + tag),) +
                         tuple(map(stat_row, ("bal ", "m=1 ", "m=2 "), sts)))
    print("2. contrast families at best-approximation exponents (bal / 1^A 0^(S-A) / two blocks)")
    print("\n".join(map(fam, pairs)))
    words = filter(lambda w: 1 <= sum(w) and 3 ** sum(w) < 2 ** len(w),
                   chain.from_iterable(map(lambda S: product((0, 1), repeat=S), range(2, 14))))
    sts = tuple(map(cycle_stats, words))
    laws = tuple(map(universal_laws, sts))
    assert all(map(all, laws))
    nint = len(tuple(filter(lambda st: st[5], sts)))
    print("   exhaustive, all words S <= 13 with 3^A < 2^S:", len(sts), "words; laws L, U, M hold on",
          "all; integral cycles:", nint, "(all rotations/powers of the trivial cycle:",
          all(map(lambda st: st[3] == st[2], filter(lambda st: st[5], sts))), ")")
    return (len(sts), nint)


def section3():
    xs = (28, 71, 200, 1000)
    cfgs = ((14, K14, "K=11801^22890"), (2, 1, "K=1"), (1, 1, "K=1"))
    print("3. ceiling m_max(X0, kappa) of the chain SQ + CF + TE + ME (no AllPairs envelope)")
    print("   convergent table:", validate_convergents(), "(count, exact-checked, bits of last q)")
    print("   A_low vs brute force ((X, m), A_low):", validate_alow())
    print("   K = 1 hypothesis at upper convergents (count, surely violated, surely holds, first bad):")
    print("\n".join(map(lambda k: "     kappa=" + str(k) + ": " + str(measure_at_convergents(k)),
                        (1, 2))))
    table = dict(map(lambda t: ((t[0], t[1][0], t[2]), ceiling(t[0], t[1][0], t[1][1], t[2])),
                     product(xs, cfgs, (True, False))))
    print("   rows: X0 | kappa | m_max with bootstrap (m_max/log2 X0) | m_max single pass | strays")
    print("\n".join(map(lambda t: row(("2^" + str(t[0]), "kappa=" + str(t[1][0]) + " " + t[1][2],
                                       str(table[(t[0], t[1][0], True)][0]) + " (" +
                                       dec(table[(t[0], t[1][0], True)][0], t[0], 3) + ")",
                                       str(table[(t[0], t[1][0], False)][0]) + " (" +
                                       dec(table[(t[0], t[1][0], False)][0], t[0], 3) + ")",
                                       (table[(t[0], t[1][0], True)][1][:3],
                                        table[(t[0], t[1][0], False)][1][:3]))),
                        product(xs, cfgs))))
    print("   A_low(2^X+1, m) / R(m) at the ceiling edge (bits):")
    print("\n".join(map(lambda xb: row(("2^" + str(xb),) + tuple(map(
        lambda m: "m=" + str(m) + ": bits A_low=" + str(alow(2 ** xb + 1, m).bit_length()) +
        " bits R=" + str(tele_ratio(m).bit_length()),
        (table[(xb, 14, True)][0], table[(xb, 14, True)][0] + 1)))), xs)))
    return table


def section4(table, c_bal):
    cfgs = ((14, K14), (2, 1), (1, 1))
    print("4. explicit balanced near-critical ghosts above the ceiling")
    print("\n".join(map(lambda kc: exact_ghost_row(28, kc[0], kc[1], table[(28, kc[0], True)][0],
                                                   c_bal.numerator, c_bal.denominator), cfgs)))
    print("\n".join(map(lambda kc: enclosure_ghost_row(71, kc[0], kc[1],
                                                       table[(71, kc[0], True)][0]), cfgs)))


def orbit_word(x, q, c):
    xs = tuple(takewhile(lambda y: y != x, islice(accumulate(
        count(), lambda y, _: (q * y + c) // 2 if y % 2 else y // 2, initial=x), 1, None)))
    return tuple(map(lambda y: y % 2, (x,) + xs))


def is_balanced(w):
    b = balanced_word(sum(w), len(w))
    return any(map(lambda r: w[r:] + w[:r] == b, range(len(w))))


def foil_row(tag, x, q, c):
    w = orbit_word(x, q, c)
    S, A, den, mn, mx, nint, m = cycle_stats(w, q, c)
    floor_ok = (q - 2) * mn >= q ** A - 2 ** A if c > 0 else "n/a (sign reversed, D < 0)"
    return row((tag, "x=" + str(x), "S=" + str(S), "A=" + str(A), str(q) + "^A " +
                ("<" if q ** A < 2 ** S else ">") + " 2^S", "|D|=" + str(den), "m=" + str(m),
                "x_min=" + str(Fraction(mn, den)), "balanced word" if is_balanced(w) else "not balanced",
                "INTEGRAL" if nint else "ghost", "floor law (q-2)*D*x_min >= q^A-2^A: " + str(floor_ok)))


def section5(rows):
    print("5. four-foil table")
    print(foil_row("3n-1", 5, 3, -1))
    print(foil_row("3n-1", 17, 3, -1))
    assert cycle_stats(balanced_word(2, 3), 3, -1)[5] == 3       # balanced (2,3) is integral for -1
    print("     => balanced word (A,S)=(2,3) = 110 has the INTEGRAL 3n-1 cycle {5,7,10}:",
          "balanced non-integrality is +1-specific")
    print(foil_row("5n+1", 13, 5, 1))
    print(foil_row("5n+1", 17, 5, 1))
    g = cycle_stats((1, 1, 0, 0))
    assert Fraction(g[3], g[2]) == Fraction(5, 7) and g[5] == 0 and all(universal_laws(g))
    print(stat_row("ghost 1100 (5/7, D=7)", g))
    print(stat_row("ghost bal (A,S)=(3,5)", rows[2]))
    print(stat_row("ghost bal (A,S)=(41,65)", rows[40]))
    print("   density-1: every claim above is asserted word by word (120 + exhaustive rows), none is",
          "an almost-everywhere statement; ghosts are the generic case, not a null set")


def ast_gate():
    tree = ast.parse(pathlib.Path(__file__).read_text())
    bad = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While, ast.ListComp,
                                                ast.SetComp, ast.DictComp, ast.GeneratorExp)),
                       ast.walk(tree)))
    assert not bad
    return "AST gate: no for/while/comprehension nodes"


def main():
    print(ast_gate())
    print("PREDICTION: the ceiling is O(log X0) for every kappa >= 1, only the constant changes;",
          "near-critical balanced words give non-integral ghosts with x_min -> oo and m -> oo.")
    c_bal, rows = section1()
    section2()
    table = section3()
    section4(table, c_bal)
    section5(rows)
    boots = tuple(map(lambda xb: tuple(map(lambda k: table[(xb, k, True)][0], (14, 2, 1))),
                      (28, 71, 200, 1000)))
    print("OUTCOME: m_max with bootstrap (kappa = 14, 2, 1) at X0 = 2^28, 2^71, 2^200, 2^1000:", boots)
    print("KAPPA_SCALING_META_BARRIER_LAB_DONE")


main()
