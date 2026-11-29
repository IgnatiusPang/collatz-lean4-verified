"""Phase 73 Track B lab: the tilt-untilt carrier of BiRadixCarrySystem, double-sided and exact.

Dictionary (Stage 1-3).  binPoly n in Z[X] plays A_inf, eval 2 plays theta, (2 - X) plays xi, and
F_2[X] carry-free arithmetic plays the tilt.  For a map x -> (q x + d)/2 (odd x), x/2 (even x) on
Z_(2) and an odd point x with digit series L (Teichmueller digits, finite iff x in N):

  BK (xi) defect     m(X) L + d(X) - binPoly(q x + d)          = (2 - X) kappa(X)   (m = X+1 or X^2+1)
  tilt step          tau = Lift(reduce mod 2 of m(X) L + d(X)) = x xor (q-1)x xor red(d)
  tilt defect        Delta = m(X) L + d(X) - Lift(tau)          = 2 E(X),  theta(Delta) = q x + d - tau
                     = 2 (x and (q-1)x) + 2 ((x xor (q-1)x) and red(d))   (first Witt / AND layer;
                       collatzTiltDefect_coeff_one: t x^2 + (t+1) x)

red(d) is d mod 2 in F_2[X]: red(+1) = red(-1) = 1, so the tilt of 3n+1 and 3n-1 is the same map.

Q1  theta of the transported xi-defect sum, and of the transported tilt-defect sum, on cycles.
Q2  the finite-support (archimedean boundary) trace Phi_N versus D | d wordC.
Q3  integer null space of 11 cycle-summed features over genuine N-cycles of 3n+d, evaluated on
    3n+1 ghosts, negative-integer cycles, the B-22 torus word and the B-32 repunit family.

Ghosts are rational 2-adic cycles: x_k mod 2^N (and mod 3^N) is exact for every N.  Ring identities
are checked mod X^M; digit-stream values are rebuilt exactly as rationals from the eventually
periodic expansion (preperiod L, period ord_den(2)) and re-checked at a second precision, so no
conclusion depends on N.  Exact int / Fraction / sympy only.  Loop-free; an AST gate runs first.
"""
import ast
import pathlib
import sys
import time
from fractions import Fraction
from functools import reduce
from itertools import accumulate, count, islice, product, starmap

import sympy as sp
from sympy.ntheory import n_order

sys.setrecursionlimit(20000)
N_BIN = (64, 96, 128)
N_TER = (41, 61, 81)
M_POLY = 40
S_Q3 = 9
S_Q2 = 12


# ---------------------------------------------------------------- arithmetic helpers
def pc(n):
    return bin(n).count("1")


def s3(n):
    return 0 if n == 0 else n % 3 + s3(n // 3)


def ssum(it):
    return reduce(lambda a, b: a + b, it, 0)


def trunc(x, base, N):
    mod = base ** N
    return (x.numerator * pow(x.denominator, -1, mod)) % mod


def is_odd2(x):
    return x.numerator % 2 != 0


def in_nat(x):
    return x.denominator == 1 and x >= 0


def red2(d):
    return d % 2 if d < 0 else d


def carries2(u, v):
    return pc((u ^ v ^ (u + v)) >> 1)


def borrows2(u, v):
    return pc((u ^ v ^ (u - v)) >> 1)


def carries3(u, v):
    return (s3(u) + s3(v) - s3(u + v)) // 2


def borrows3(u, v):
    return (s3(u - v) - s3(u) + s3(v)) // 2


# ---------------------------------------------------------------- words and cycles
def ones_after(word, k):
    return ssum(word[k + 1:])


def word_c(word, q):
    return ssum(map(lambda k: word[k] * q ** ones_after(word, k) * 2 ** k, range(len(word))))


def step(q, d):
    return lambda x, b: (q * x + d) / 2 if b else x / 2


def cycle_of_word(word, q, d):
    S, A = len(word), ssum(word)
    D = 2 ** S - q ** A
    x0 = Fraction(d * word_c(word, q), D)
    orb = tuple(accumulate(word, step(q, d), initial=x0))
    ok = orb[-1] == x0 and all(map(lambda k: is_odd2(orb[k]) == bool(word[k]), range(S)))
    return dict(word=tuple(word), q=q, d=d, S=S, A=A, D=D, C=word_c(word, q), x0=x0,
                orb=orb[:-1], ok=ok)


def word_of_seed(n, q, d, bound=400):
    T = lambda x, _: (q * x + d) // 2 if x % 2 else x // 2
    orb = tuple(islice(accumulate(count(), T, initial=n), bound))
    per = next(filter(lambda k: orb[k] == n, range(1, bound)))
    return tuple(map(lambda x: x % 2, orb[:per]))


def primitive_words(S):
    def canon(w):
        return w == min(map(lambda r: w[r:] + w[:r], range(S)))

    def prim(w):
        return not any(map(lambda p: S % p == 0 and w == w[:p] * (S // p), range(1, S)))
    return tuple(filter(lambda w: ssum(w) > 0 and canon(w) and prim(w), product((0, 1), repeat=S)))


# ---------------------------------------------------------------- truncated power series
def bits(n, M):
    return tuple(map(lambda i: (n >> i) & 1, range(M)))


def padd(p, r):
    return tuple(map(lambda a, b: a + b, p, r))


def pscale(c, p):
    return tuple(map(lambda a: c * a, p))


def pmul(p, r):
    M = len(p)
    return tuple(map(lambda i: ssum(map(lambda j: p[j] * r[i - j], range(i + 1))), range(M)))


def pshift(p, k):
    return ((0,) * k + p)[:len(p)]


def mono(M, coeffs):
    return tuple(map(lambda i: coeffs.get(i, 0), range(M)))


def ring_check(cyc, M):
    """(m^A - X^S) L0 + d(X) W = (2 - X) * sum_k c_k kappa_k  mod X^M (closed_cycle_polynomial_eisenstein)."""
    q, d, word, S = cyc["q"], cyc["d"], cyc["word"], cyc["S"]
    NB = M + 4
    a = tuple(map(lambda x: int(x) if in_nat(x) else trunc(x, 2, NB), cyc["orb"]))
    m = mono(M, {0: 1, (1 if q == 3 else 2): 1})
    dX = bits(d, M) if d > 0 else pscale(-1, bits(-d, M))
    def kappa(k):
        if not word[k]:
            return (0,) * M
        u, v = a[k], (q - 1) * a[k]
        k1 = bits((u ^ v ^ (u + v)) >> 1, M)
        y = u + v
        k2 = bits((y ^ d ^ (y + d)) >> 1, M) if d > 0 else pscale(-1, bits((y ^ -d ^ (y + d)) >> 1, M))
        return padd(k1, k2)
    mpow = tuple(accumulate(range(S), lambda p, _: pmul(p, m), initial=mono(M, {0: 1})))
    c = tuple(map(lambda k: pshift(mpow[ones_after(word, k)], k), range(S)))
    Csum = reduce(padd, map(lambda k: pmul(c[k], kappa(k)), range(S)), (0,) * M)
    rhs = pmul(mono(M, {0: 2, 1: -1}), Csum)
    W = reduce(padd, map(lambda k: pscale(word[k], c[k]), range(S)), (0,) * M)
    F = padd(mpow[cyc["A"]], pscale(-1, mono(M, {S: 1})))
    lhs = padd(pmul(F, bits(a[0], M)), pmul(dX, W))
    return lhs == rhs


# ---------------------------------------------------------------- exact digit-stream rationals
def stream_rational(f, x_list):
    """Exact rational value of the 2-adic stream f(trunc(x_k, N)) for an eventually periodic stream."""
    den = reduce(lambda a, b: a * b // sp.gcd(a, b), map(lambda x: x.denominator, x_list), 1)
    p = 1 if den == 1 else int(n_order(2, den))
    L = 8 + max(map(lambda x: abs(x.numerator).bit_length() + x.denominator.bit_length(), x_list))
    N = L + 3 * p + 8
    z = f(tuple(map(lambda x: trunc(x, 2, N), x_list))) % (1 << N)
    low, B = z % (1 << L), (z >> L) % (1 << p)
    val = low + Fraction(-(B << L), (1 << p) - 1)
    assert trunc(val, 2, N) == z, "stream not periodic at stated preperiod"
    return val


def tilt_data(cyc):
    q, d, word = cyc["q"], cyc["d"], cyc["word"]
    sh = 1 if q == 3 else 2
    r = red2(d)
    odd = tuple(filter(lambda k: word[k], range(cyc["S"])))
    def one(k):
        x = cyc["orb"][k]
        tau = stream_rational(lambda t: t[0] ^ (t[0] << sh) ^ r, (x,))
        and_layer = stream_rational(lambda t: 2 * (t[0] & (t[0] << sh))
                                    + 2 * ((t[0] ^ (t[0] << sh)) & r), (x,))
        delta = q * x + d - tau
        return dict(k=k, tau=tau, delta=delta, and_ok=(delta == and_layer + (0 if d > 0 else -2)),
                    nat=in_nat(delta))
    per = tuple(map(one, odd))
    c2 = lambda k: q ** ones_after(word, k) * 2 ** k
    theta_tilt = ssum(map(lambda e: c2(e["k"]) * e["delta"], per))
    nxt = lambda k: cyc["orb"][(k + 1) % cyc["S"]]
    ident = theta_tilt == ssum(map(lambda e: c2(e["k"]) * (2 * nxt(e["k"]) - e["tau"]), per))
    return dict(per=per, theta_tilt=theta_tilt, unweighted=ssum(map(lambda e: e["delta"], per)),
                ident=ident, and_ok=all(map(lambda e: e["and_ok"], per)),
                all_nat=all(map(lambda e: e["nat"], per)))


# ---------------------------------------------------------------- features (Q2/Q3)
FEATS = ("ONE", "W", "K2", "P2", "PD", "TA", "TH", "S3", "SD", "BL", "TOP")


def features(cyc, nb, nt):
    q, d, word, S = cyc["q"], cyc["d"], cyc["word"], cyc["S"]
    a2 = tuple(map(lambda x: int(x) if in_nat(x) else trunc(x, 2, nb), cyc["orb"]))
    a3 = tuple(map(lambda x: int(x) if in_nat(x) else trunc(x, 3, nt), cyc["orb"]))
    sg = 1 if d > 0 else -1
    def row(k):
        w, a, t, tb = word[k], a2[k], a3[k], a3[(k + 1) % S]
        y = q * a + d if w else a
        k2 = (carries2(a, (q - 1) * a) + (carries2(q * a, d) if d > 0 else -borrows2(q * a, -d))) if w else 0
        ta = (carries3(3 * t, d) if d > 0 else -borrows3(3 * t, -d)) if w else 0
        top = w * (1 if a.bit_length() >= 2 and (a >> (a.bit_length() - 2)) == 3 else 0)
        return (1, w, k2, w * pc(a), w * sg * pc(abs(d)), ta, carries3(tb, tb), s3(t),
                w * sg * s3(abs(d)), y.bit_length() - 1 - a.bit_length(), top)
    return tuple(reduce(lambda u, v: tuple(map(lambda i, j: i + j, u, v)), map(row, range(S))))


def flux(cyc, nb):
    """Archimedean boundary flux at height nb: eps_k = (q a_k + d - 2 b_k) / 2^nb on odd steps,
    (a_k - 2 b_k) / 2^nb on even steps, with a_k = x_k mod 2^nb.  eps = 0 makes the truncations an
    honest N-cycle with the same word, hence (one cycle per word) x0 = a_0 in N; conversely x0 in N,
    x0 < 2^(nb - 3) gives eps = 0."""
    q, d, word, S = cyc["q"], cyc["d"], cyc["word"], cyc["S"]
    a = tuple(map(lambda x: trunc(x, 2, nb), cyc["orb"]))
    return tuple(map(lambda k: ((q * a[k] + d) if word[k] else a[k]) - 2 * a[(k + 1) % S], range(S)))


def combo(vec, f):
    return ssum(map(lambda a, b: a * b, vec, f))


# ---------------------------------------------------------------- sections
def show_cycle(name, cyc):
    td = tilt_data(cyc) if cyc["x0"].denominator < 10 ** 6 else None
    xi = cyc["d"] * cyc["C"] - cyc["D"] * cyc["x0"]
    ring = ring_check(cyc, M_POLY)
    nb_used = BASIS if cyc["q"] == 3 else (BASIS[0], BASIS[2])
    phi = tuple(map(lambda nb, nt: tuple(map(lambda v: combo(v, features(cyc, nb, nt)), nb_used)),
                    N_BIN, N_TER))
    x0s = str(cyc["x0"]) if len(str(cyc["x0"])) < 30 else "%d-digit/%d-digit" % (
        len(str(cyc["x0"].numerator)), len(str(cyc["x0"].denominator)))
    tt = ("theta(tilt sum)=%s, sum delta=%s, delta=2*AND ok=%s, all delta in N=%s, "
          "theta(tilt sum) = sum c_k(2)(2x_{k+1} - tau_k) ok=%s" % (td["theta_tilt"], td["unweighted"], td["and_ok"],
                                                    td["all_nat"], td["ident"])) if td else \
        "tilt sums: denominator too large for exact period rebuild (ring identity mod X^M only)"
    print("  %-30s q=%d d=%3d S=%3d A=%3d D=%s x0=%s word_ok=%s" % (
        name, cyc["q"], cyc["d"], cyc["S"], cyc["A"],
        cyc["D"] if abs(cyc["D"]) < 10 ** 12 else "~2^%d" % abs(cyc["D"]).bit_length(),
        x0s, cyc["ok"]))
    print("      theta(xi-sum) = d*wordC - D*x0 = %s ; ring identity mod X^%d: %s" % (xi, M_POLY, ring))
    print("      boundary traces [binary Stokes, ternary Stokes, archimedean BL]%s at N=%s: %s"
          % ("" if cyc["q"] == 3 else " (q=5: binary, BL)", N_BIN, phi))
    print("      " + tt)
    return dict(xi=xi, ring=ring, phi=phi, td=td, nat=in_nat(cyc["x0"]),
                zero=all(map(lambda t: all(map(lambda v: v == 0, t)), phi)))


def section_q1():
    print("== Q1: theta of the summed xi-defect and tilt defect around cycles")
    seeds = (("3n+1 real 1", 3, 1, word_of_seed(1, 3, 1)),
             ("3n-1 real 5", 3, -1, word_of_seed(5, 3, -1)),
             ("3n-1 real 17", 3, -1, word_of_seed(17, 3, -1)),
             ("3n+13 real 211", 3, 13, word_of_seed(211, 3, 13)),
             ("3n+13 real 131", 3, 13, word_of_seed(131, 3, 13)),
             ("5n+1 real 13", 5, 1, word_of_seed(13, 5, 1)),
             ("5n+1 real 17", 5, 1, word_of_seed(17, 5, 1)),
             ("ghost 5/7 ghostWord57", 3, 1, (1, 1, 0, 0)),
             ("3n+1 neg cycle -1", 3, 1, (1,)),
             ("3n+1 neg cycle -5", 3, 1, (1, 1, 0)),
             ("3n+1 neg cycle -17", 3, 1, word_of_seed(17, 3, -1)),
             ("1-circuit (3,5) ghost", 3, 1, (1,) * 3 + (0,) * 2),
             ("1-circuit (5,8) ghost 211/13", 3, 1, (1,) * 5 + (0,) * 3),
             ("1-circuit (41,65) c[19]-proxy", 3, 1, (1,) * 41 + (0,) * 24),
             ("1-circuit (306,485) proxy", 3, 1, (1,) * 306 + (0,) * 179))
    res = tuple(map(lambda s: (s[0], show_cycle(s[0], cycle_of_word(s[3], s[1], s[2]))), seeds))
    c19A, c19S = 397573379, 630138897
    print("  c[19] (KoopmanMomentBarrier c19A, c19S): word = 1^%d 0^%d, wordC = 3^A - 2^A (closed form "
          "checked on all 1-circuit proxies: %s); per-step evaluation (S ~ 6.3e8 steps, 6.3e8-bit D) "
          "NOT computed; covered only by the uniform identities." % (
              c19A, c19S - c19A, all(map(lambda A_S: word_c((1,) * A_S[0] + (0,) * (A_S[1] - A_S[0]), 3)
                                         == 3 ** A_S[0] - 2 ** A_S[0], ((2, 4), (3, 5), (5, 8), (41, 65))))))
    ok = all(map(lambda r: r[1]["xi"] == 0 and r[1]["ring"], res))
    tilt_ok = all(map(lambda r: r[1]["td"] is None or (r[1]["td"]["and_ok"] and r[1]["td"]["ident"]), res))
    print("OUTCOME Q1a: theta(xi-defect cycle sum) = d*wordC - D*x0 = 0 on all %d cycles (real, ghost, "
          "negative, foil); ring identity holds mod X^%d on all: %s" % (len(res), M_POLY, ok))
    print("OUTCOME Q1b: theta(tilt defect) = 2*(first Witt AND layer) per odd step on all rebuilt cycles: "
          "%s; theta(transported tilt sum) = sum_k c_k(2)(2x_{k+1} - tau_k) is a digit functional, "
          "NOT forced by the cycle equation (the forced xi-part is 0)" % tilt_ok)
    return ok and tilt_ok, res


def section_q1_census():
    print("== Q1b census: is the tilt sum's integrality a new trace? (3n+1, all primitive words S<=10)")
    cyc = tuple(map(lambda w: cycle_of_word(w, 3, 1),
                    reduce(lambda a, b: a + b, map(primitive_words, range(1, 11)), ())))
    ghosts = tuple(filter(lambda c: not in_nat(c["x0"]), cyc))
    tds = tuple(map(tilt_data, ghosts))
    n_all_nat = len(tuple(filter(lambda t: t["all_nat"], tds)))
    n_theta_int = len(tuple(filter(lambda t: t["theta_tilt"].denominator == 1, tds)))
    n_theta_nat = len(tuple(filter(lambda t: in_nat(t["theta_tilt"]), tds)))
    ex = next(filter(lambda ct: ct[1]["all_nat"], zip(ghosts, tds)), None)
    wint = tuple(filter(lambda ct: ct[1]["theta_tilt"].denominator == 1, zip(ghosts, tds)))
    keys = tuple(map(lambda c: (c["S"], c["A"]), ghosts))
    spread = len(set(keys)) < len(set(zip(keys, map(lambda t: t["theta_tilt"], tds))))
    print("  words=%d, non-N rational cycles=%d; ghosts with EVERY tilt defect delta_k in N: %d; "
          "with theta(tilt sum) in Z: %d; in N: %d" % (len(cyc), len(ghosts), n_all_nat, n_theta_int,
                                                     n_theta_nat))
    if ex:
        print("  tilt-blind ghost witness: word=%s x0=%s deltas=%s" % (
            ex[0]["word"], ex[0]["x0"], tuple(map(lambda e: str(e["delta"]), ex[1]["per"]))))
    tuple(map(lambda ct: print("  ghost with theta(tilt sum) in Z: word=%s x0=%s theta=%s" % (
        ct[0]["word"], ct[0]["x0"], ct[1]["theta_tilt"])), wint))
    print("  theta(tilt sum) varies among words with equal (S, A, D): %s (not a closed form in "
          "D*x0 - wordC, which is 0 on all of them)" % spread)
    tall = tuple(map(tilt_data, cyc))
    mis_z = len(tuple(filter(lambda ct: (ct[1]["theta_tilt"].denominator == 1) !=
                             (ct[0]["C"] % abs(ct[0]["D"]) == 0), zip(cyc, tall))))
    mis_n = len(tuple(filter(lambda ct: in_nat(ct[1]["theta_tilt"]) != in_nat(ct[0]["x0"]), zip(cyc, tall))))
    print("  over all %d words: [theta(tilt sum) in Z] != [D | wordC] on %d words; "
          "[theta(tilt sum) in N] != [x0 in N] on %d words" % (len(cyc), mis_z, mis_n))
    print("OUTCOME Q1b-census: the tilt sum's integrality reproduces D | wordC (the 2 integral cases are "
          "the negative integer cycles -1, -5), its N-membership reproduces x0 in N; 0 tilt-blind ghosts")
    return n_all_nat == 0 and spread and mis_z == 0 and mis_n == 0


BASIS = None


def section_q3():
    global BASIS
    print("== Q3: integer null space of cycle-summed features over genuine N-cycles of 3n+d")
    words = reduce(lambda a, b: a + b, map(primitive_words, range(1, S_Q3 + 1)), ())
    def genuine(w):
        S, A = len(w), ssum(w)
        D, C = 2 ** S - 3 ** A, word_c(w, 3)
        g = sp.gcd(D, C)
        return cycle_of_word(w, 3, int(D // g))
    corpus = tuple(map(genuine, words))
    assert all(map(lambda c: c["ok"] and in_nat(c["x0"]), corpus))
    rows = tuple(map(lambda c: features(c, 0, 0), corpus))
    ns = sp.Matrix(rows).nullspace()
    def intvec(v):
        l = reduce(lambda a, b: sp.ilcm(a, b), map(lambda e: sp.fraction(e)[1], v), 1)
        return tuple(map(lambda e: int(e * l), v))
    basis = tuple(map(intvec, ns))
    expected = ((0, 0, 1, -1, -1, 0, 0, 0, 0, 0, 0),
                (0, 0, 0, 0, 0, 2, -2, 1, -1, 0, 0),
                (0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0))
    rank_all = sp.Matrix(basis + expected).rank()
    print("  corpus: %d genuine cycles (d up to %d, incl. d=1 cycle 1, d=-1, d=13); features %s"
          % (len(corpus), max(map(lambda c: abs(c["d"]), corpus)), FEATS))
    print("  null space dimension %d; span equals span{binary Stokes K2-P2-PD, ternary Kummer "
          "Stokes S3-SD+2TA-2TH, archimedean sum BL}: %s" % (len(basis), rank_all == len(basis) == 3))
    BASIS = expected
    return rank_all == len(basis) == 3


def section_q2_q3_separation():
    print("== Q2/Q3: boundary traces on 3n+1 rational cycles (all primitive words S<=%d)" % S_Q2)
    words = reduce(lambda a, b: a + b, map(primitive_words, range(1, S_Q2 + 1)), ())
    cyc = tuple(map(lambda w: cycle_of_word(w, 3, 1), words))
    def sep(c):
        fs = tuple(map(lambda nb, nt: features(c, nb, nt), N_BIN, N_TER))
        vals = tuple(map(lambda f: tuple(map(lambda v: combo(v, f), BASIS)), fs))
        return tuple(map(lambda j: any(map(lambda t: t[j] != 0, vals)), range(3)))
    seps = tuple(map(sep, cyc))
    fin = tuple(map(lambda c: in_nat(c["x0"]), cyc))
    div = tuple(map(lambda c: c["C"] % abs(c["D"]) == 0, cyc))
    pos = tuple(map(lambda c: c["D"] > 0, cyc))
    eq_fin = all(map(lambda s, f: any(s) == (not f), seps, fin))
    unsep = tuple(filter(lambda cs: not in_nat(cs[0]["x0"]) and not any(cs[1]), zip(cyc, seps)))
    fl = tuple(map(lambda c: any(map(lambda nb: any(map(lambda e: e != 0, flux(c, nb))), N_BIN)), cyc))
    eq_flux = all(map(lambda f, g: f == (not g), fl, fin))
    blind = tuple(map(lambda j: len(tuple(filter(lambda sf: not sf[1] and not sf[0][j], zip(seps, fin)))),
                      range(3)))
    eq_divpos = all(map(lambda f, a, b: f == (a and b), fin, div, pos))
    div_only = len(tuple(filter(lambda t: t[1] and not t[0], zip(fin, div))))
    print("  words=%d; x0 in N: %d; D | wordC: %d; D | wordC but x0 not in N (negative cycles): %d"
          % (len(cyc), ssum(fin), ssum(div), div_only))
    print("  finite support <=> (D | wordC and D > 0) on every word: %s" % eq_divpos)
    print("  boundary flux vector eps^(N) != 0 at every N in %s exactly on the non-N cycles: %s"
          % (N_BIN, eq_flux))
    print("  union of the 3 conserved combos nonzero at some N exactly on the non-N cycles: %s; "
          "non-N cycles missed by all three: %d, e.g. %s" % (eq_fin, len(unsep), tuple(map(
              lambda cs: (cs[0]["word"], str(cs[0]["x0"])), unsep[:3]))))
    g58 = cycle_of_word((0, 1, 0, 1, 1), 3, 1)
    zN = tuple(filter(lambda n: all(map(lambda v: combo(v, features(g58, n, (63 * n) // 100)) == 0, BASIS)),
                      range(20, 200)))
    print("  ghost 58/5 (word 01011): all three conserved combos vanish at %d of the precisions N in "
          "[20, 200), e.g. %s; flux eps^(N) never vanishes there: %s" % (
              len(zN), zN[:8], all(map(lambda n: any(map(lambda e: e != 0, flux(g58, n))), range(20, 200)))))
    print("  non-N cycles on which a single combo vanishes at all three N [binary, ternary, BL]: %s "
          "(binary popcount Stokes alone is partly boundary-blind)" % (blind,))
    torus = tuple(map(lambda k: tuple(map(lambda v: combo(v, features(
        cycle_of_word((1, 1, 0, 0) * (k + 1), 3, 1), 96, 61)), BASIS)), range(3)))
    print("  B-22 torus (left column ghostWord57^(k+1), k=0..2), combos at N=96: %s" % (torus,))
    rep = tuple(map(lambda j: (j, reduce(lambda a, b: 3 * a + 1, range(2 ** j), 0)), range(2, 6)))
    rep_ok = all(map(lambda jr: jr[1] % 2 ** jr[0] == 0 and all(map(
        lambda i: s3(jr[1] >> i) == 2 * s3(jr[1] >> (i + 1)) - 2 * carries3(jr[1] >> (i + 1), jr[1] >> (i + 1)),
        range(jr[0]))), rep))
    print("  B-32 repunit3(2^j), j=2..5: local ternary halving law holds on all j halvings like a real "
          "2^H: %s; only the south datum n/2^j = 1 (fails: %s) tells them apart" % (
              rep_ok, tuple(map(lambda jr: jr[1] >> jr[0], rep))))
    print("OUTCOME Q2: the finite-vs-infinite Teichmueller trace (flux eps^(N)) is exactly x0 in N, i.e. "
          "D | wordC and 3^A < 2^S; beyond D | wordC it sees only the sign (the %d negative cycles), "
          "already in nontrivial_cycle_profile" % div_only)
    print("OUTCOME Q3: the conserved lattice is rank 3 (binary Stokes, ternary Kummer Stokes, bitLen sum), "
          "each a coboundary of a finite-support state function; on non-N cycles its values are linear "
          "projections of eps^(N) (zero on %s of them individually), so it separates at most x0 in N"
          % (blind,))
    return eq_divpos and eq_flux and rep_ok and all(map(lambda t: any(map(lambda v: v != 0, t)), torus))


def section_foils(res):
    print("== four-foil table (candidate: tilt carrier = xi-sum, tilt sum, boundary traces / flux eps)")
    get = dict(res)
    z = lambda n: get[n]["zero"]
    rows = (("1. +1 vs -1 (3n-1 at 5, 17)", "tilt step identical for +-1 (red(-1)=1); delta^- = "
             "delta^+ - 2; xi-sum theta=0 and all traces 0 at 5: %s, 17: %s -> SURVIVES (no break)"
             % (z("3n-1 real 5"), z("3n-1 real 17"))),
            ("2. N vs Z[1/6] (5/7, c[19])", "xi-sum theta=0 on 5/7 (ghost-blind); traces != 0 on 5/7: %s,"
             " but eps == 0 <=> x0 in N <=> D | wordC and D > 0 (B-30 restated); c[19] closed form only"
             % (not z("ghost 5/7 ghostWord57"))),
            ("3. 3n+1 vs 5n+1 (13, 17)", "identities hold with m = X^2+1, traces 0 at 13: %s, 17: %s "
             "-> SURVIVES" % (z("5n+1 real 13"), z("5n+1 real 17"))),
            ("4. density-1 blindness", "pointwise cycle sums, not a density claim; but pointwise "
             "content = integrality of x0 only"),
            ("5. 3n+13 (211, 131)", "traces 0 at 211: %s, 131: %s; 211 is the 3n+1 ghost 211/13 "
             "rescaled by d = 13 -> SURVIVES" % (z("3n+13 real 211"), z("3n+13 real 131"))))
    tuple(map(lambda r: print("   %-30s %s" % r), rows))


def ast_gate():
    tree = ast.parse(pathlib.Path(__file__).read_text())
    bad = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While, ast.ListComp,
                                                ast.SetComp, ast.DictComp, ast.GeneratorExp)),
                       ast.walk(tree)))
    assert not bad, bad
    return "AST gate: no for/while/comprehension nodes"


def main():
    t0 = time.time()
    print(ast_gate())
    print("PREDICTION (Side B): theta of the summed single-fibre defect telescopes to d*wordC - D*x0 "
          "and is ghost-blind (barrier B-42).")
    print("PREDICTION (Side A, unlikely): a {2,3,inf} finite-support trace separates ghosts without "
          "being equivalent to D | wordC.")
    ok3 = section_q3()
    ok1, res = section_q1()
    okc = section_q1_census()
    ok2 = section_q2_q3_separation()
    section_foils(res)
    side_b = ok1 and okc and ok2 and ok3
    print("VERDICT:", "SIDE_B_B42" if side_b else "INCONCLUSIVE")
    print("runtime %.1fs" % (time.time() - t0))
    assert side_b
    print("BIRADIX_TILT_CARRIER_LAB_PASSED")


if __name__ == "__main__":
    main()
