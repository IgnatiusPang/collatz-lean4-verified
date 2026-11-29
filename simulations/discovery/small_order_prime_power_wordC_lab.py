"""Phase 67 Track 6 lab: small-order prime / prime-power partial moduli M | D = 2^S - 3^A.

For a parity word w (length S, A ones) wordC(w) = sum_{k: w_k = 1} 3^(ones after k) * 2^k and an
integer cycle with word w exists iff D > 0 and D | wordC(w).  Question (double-sided):

  Side A: does "M | D, 2^S > 3^A, gcd(S, A) = 1, M | wordC(w)" forbid an infinite residue family
          of (S mod ord, A mod ord)?
  Side B: or do primitive words hit 0 mod M in every admissible (S, A) once the weight is large,
          so that bounded moduli carry no information (a generalised B-24)?

Everything is exact `int`; no for/while loops and no comprehensions (AST self-gate below).
Counting: gcd(S, A) = 1 forces every word of type (S, A) to be primitive, so plain word counts
are counts of primitive words; M | wordC is rotation invariant when M | D, so N0 / S is the count
up to rotation.

  (1) S <= 18 brute force (cross-checked against a residue DP), then the DP alone up to S <= 100;
  (2) full D: words with D | wordC for S <= 18;
  (3) explicit uniform infinite families (checked for n <= 30) and the monoid closure behind them;
  (4) foil table: 3n - 1 (5, 17), 5n + 1 (13, 17), Z[1/6] ghosts, density-1.
"""
import ast
import pathlib
from functools import reduce
from itertools import accumulate, count, groupby, product
from math import comb, gcd

MODULI = (5, 7, 11, 13, 19, 31, 25, 49, 121, 35, 55, 65)
# 35, 55, 65 never divide D when gcd(S, A) = 1 (part 1d); 95 and 143 do, 217 does not either.
EXTRA_MODULI = (95, 143, 217)
MODULI_Q5 = (7, 11, 13, 19, 31, 49, 121)
S_BRUTE = 18
S_DP = 100
S_DP_Q5 = 60
N_FAMILY = 30


def word_c(w, q=3):
    """wordC for the qn + 1 shortcut map (q = 3 is Collatz)."""
    return reduce(lambda c, kb: q * c + (1 << kb[0]) if kb[1] else c, enumerate(w), 0)


def big_d(S, A, q=3):
    return 2 ** S - q ** A


def rotations(w):
    return tuple(map(lambda r: w[r:] + w[:r], range(len(w))))


def is_primitive(w):
    return len(set(rotations(w))) == len(w)


def order(g, M):
    return next(filter(lambda t: pow(g, t, M) == 1, count(1)))


def brute_step(q):
    """layer[a] = tuple of wordC over all words of length k with a ones; append bit k."""
    def step(layer, k):
        return tuple(map(
            lambda a: (layer[a] if a <= k else ())
            + (tuple(map(lambda c: q * c + (1 << k), layer[a - 1])) if a >= 1 else ()),
            range(k + 2)))
    return step


def brute_layers(q, smax):
    return tuple(accumulate(range(smax), brute_step(q), initial=((0,),)))


def dp_step(M, q):
    """layer[a][r] = number of words of length k with a ones and wordC = r mod M."""
    inv = pow(q, -1, M)
    zero = (0,) * M

    def step(layer, k):
        p = pow(2, k, M)
        old = lambda a: layer[a] if 0 <= a <= k else zero
        return tuple(map(
            lambda a: tuple(map(lambda r: old(a)[r] + old(a - 1)[((r - p) * inv) % M], range(M))),
            range(k + 2)))
    return step


def dp_layers(M, q, smax):
    return tuple(accumulate(range(smax), dp_step(M, q), initial=((1,) + (0,) * (M - 1),)))


def pairs(M, q, smax, sign=1):
    """(S, A) with 1 <= A < S <= smax, gcd = 1, sign * (2^S - q^A) > 0 and M | D."""
    return tuple(filter(
        lambda sa: sa[1] < sa[0] and gcd(*sa) == 1 and sign * big_d(sa[0], sa[1], q) > 0
        and big_d(sa[0], sa[1], q) % M == 0,
        product(range(2, smax + 1), range(1, smax))))


def permille(n0, M, S, A):
    """1000 * N0 / (C(S, A) / M), floored: 1000 means exact equidistribution."""
    return 1000 * n0 * M // comb(S, A)


def brute_n0(brute, M, S, A):
    return sum(map(lambda c: c % M == 0, brute[S][A]))


# ---------------------------------------------------------------------------------- part 1
def part1_row(brute, layers, M):
    def row(sa):
        S, A = sa
        n0 = brute_n0(brute, M, S, A)
        assert n0 == layers[S][A][0] and sum(layers[S][A]) == comb(S, A) and n0 % S == 0
        return "   %4d %3d %3d %7d %6d %6d %8d %6d%s" % (
            M, S, A, comb(S, A), n0, n0 // S, comb(S, A) // M, permille(n0, M, S, A),
            "   ZERO" if n0 == 0 else "")
    return row


def class_line(M, o2, o3, rows):
    """rows: tuples (S, A, n0) sharing one (S mod ord_M(2), A mod ord_M(3)) class."""
    zeros = tuple(filter(lambda t: t[2] == 0, rows))
    return "        class (S mod %d, A mod %d) = (%d, %d): %d pairs, %d zero, zero A-values %s" % (
        o2, o3, rows[0][0] % o2, rows[0][1] % o3, len(rows), len(zeros),
        sorted(set(map(lambda t: t[1], zeros))))


def part1_modulus(brute, M):
    layers = dp_layers(M, 3, S_DP)
    o2, o3 = order(2, M), order(3, M)
    small = tuple(map(part1_row(brute, layers, M), pairs(M, 3, S_BRUTE)))
    rows = tuple(map(lambda sa: (sa[0], sa[1], layers[sa[0]][sa[1]][0]), pairs(M, 3, S_DP)))
    zeros = tuple(filter(lambda t: t[2] == 0, rows))
    zero_a = sorted(set(map(lambda t: t[1], zeros)))
    a_max = max(zero_a, default=0)
    # weight 1: wordC = 2^k is a unit mod M, so every A = 1 pair is a zero pair
    assert all(map(lambda t: t[2] == 0, filter(lambda t: t[1] == 1, rows)))
    heavy_zeros = sorted(map(lambda t: (t[0], t[1], big_d(t[0], t[1])),
                             filter(lambda t: t[1] >= 2, zeros)))
    window = tuple(filter(lambda t: t[0] <= 2 * t[1], zeros))
    heavy = tuple(map(lambda t: permille(t[2], M, t[0], t[1]), filter(lambda t: t[1] >= 20, rows)))
    key = lambda t: (t[0] % o2, t[1] % o3)
    classes = tuple(map(lambda kg: tuple(kg[1]), groupby(sorted(rows, key=key), key=key)))
    dead = tuple(filter(lambda g: all(map(lambda t: t[2] == 0, g)), classes))
    summary = "\n".join((
        "    M = %d  (ord 2 = %d, ord 3 = %d)  S <= %d: %d admissible pairs, %d zero pairs" % (
            M, o2, o3, S_DP, len(rows), len(zeros)),
        "        zero A-values %s; zero pairs with A >= 2 as (S, A, D): %s" % (zero_a, heavy_zeros),
        "        zero pairs inside the cycle window S <= 2A: %s" % (
            sorted(map(lambda t: t[:2], window)),),
        "        A >= 20: 1000 * N0 * M / C(S, A) ranges over [%d, %d] on %d pairs" % (
            min(heavy, default=-1), max(heavy, default=-1), len(heavy)),
        "        residue classes: %d admissible, %d entirely zero (forbidden-class candidates)" % (
            len(classes), len(dead)),
        "\n".join(map(lambda g: class_line(M, o2, o3, g),
                      filter(lambda g: any(map(lambda t: t[2] == 0, g)), classes))),
    ))
    return small, summary, (M, len(rows), len(zeros), a_max, len(window), len(dead), len(heavy_zeros))


def parity_lemma():
    """35, 55, 65 | D forces S and A both even, so these moduli never occur with gcd(S, A) = 1."""
    odd_hits = tuple(filter(
        lambda t: (t[1] % 2 or t[2] % 2) and big_d(t[1], t[2]) % t[0] == 0,
        product((35, 55, 65), range(1, 4 * S_DP + 1), range(0, 4 * S_DP + 1))))
    assert not odd_hits
    assert not tuple(filter(
        lambda t: (t[0] % 3 or t[1] % 3) and big_d(t[0], t[1]) % 217 == 0,
        product(range(1, 4 * S_DP + 1), range(0, 4 * S_DP + 1))))
    return "\n".join((
        "(1d) M = 35, 55, 65: no pair (S, A) with S or A odd and M | 2^S - 3^A for S, A <= %d"
        % (4 * S_DP),
        "     (either sign).  Reason: 5 | D forces S = -A mod 4 (same parity); 7 | D forces A even",
        "     (2 is a square mod 7, 3 is not); 11 | D forces S even (3 is a square mod 11, 2 is",
        "     not); 13 | D forces 4 | S (3 has order 3 mod 13).  This restricts D, not wordC: it",
        "     is word-independent and says nothing about cycles.  Composites 95 and 143 do occur; 217 is",
        "     vacuous too: 31 | D forces 6 | A, then 7 | D forces 3 | S, so 3 | gcd(S, A) (asserted).",
    ))


def part1(brute):
    res = tuple(map(lambda M: part1_modulus(brute, M), MODULI + EXTRA_MODULI))
    stats = tuple(map(lambda r: r[2], res))
    table = "\n".join((
        "(1a) S <= %d, gcd(S, A) = 1, 3^A < 2^S, M | D.  N0 = #words with M | wordC (all" % S_BRUTE,
        "     primitive since gcd = 1); N0/S = count up to rotation; ppm = 1000*N0*M/C(S,A).",
        "      M   S   A  C(S,A)     N0   N0/S   C//M    ppm",
        "\n".join(map(lambda r: "\n".join(r[0]), res)),
        "(1b) residue DP up to S <= %d (same counts, cross-checked against brute force above)" % S_DP,
        "\n".join(map(lambda r: r[1], res)),
        "(1c) per modulus: M, pairs, zero pairs, largest zero A, zero pairs with S <= 2A,",
        "     entirely-zero residue classes, zero pairs with A >= 2",
        "\n".join(map(lambda s: "      %4d %5d %5d %4d %4d %4d %4d" % s, stats)),
        parity_lemma(),
    ))
    return table, stats


# ---------------------------------------------------------------------------------- part 2
def part2(brute):
    types = tuple(filter(lambda sa: sa[1] < sa[0] and big_d(*sa) > 0,
                         product(range(2, S_BRUTE + 1), range(1, S_BRUTE))))
    hits = tuple(filter(lambda t: t[2], map(
        lambda sa: (sa[0], sa[1], tuple(sorted(map(
            lambda c: c // big_d(*sa), filter(lambda c: c % big_d(*sa) == 0, brute[sa[0]][sa[1]]))))),
        types)))
    assert all(map(lambda t: t[0] == 2 * t[1] and t[2] == (1, 2), hits))
    assert len(hits) == S_BRUTE // 2
    return "\n".join((
        "(2) full D | wordC, all types (S, A) with 1 <= A < S <= %d and D > 0 (%d types, %d words):"
        % (S_BRUTE, len(types), sum(map(lambda sa: comb(*sa), types))),
        "    hits only at (S, A) = (2j, j), exactly 2 words each with x in {1, 2}: the trivial",
        "    cycle word (10)^j and its rotation.  Hit types: %s" % (
            tuple(map(lambda t: t[:2], hits)),),
        "    so for gcd(S, A) = 1, S > 2 there is no word with D | wordC, as expected.",
    ))


# ---------------------------------------------------------------------------------- part 3
def m_zero(M, w):
    return sum(w) >= 1 and big_d(len(w), sum(w)) > 0 and big_d(len(w), sum(w)) % M == 0 \
        and word_c(w) % M == 0


def monoid_check(M, smax):
    """Concatenation identities and closure of Z_M = {w : D > 0, M | D, M | wordC} for S <= smax."""
    zs = tuple(filter(lambda w: m_zero(M, w),
                      reduce(lambda acc, S: acc + tuple(product((1, 0), repeat=S)),
                             range(2, smax + 1), ())))

    def ok(uv):
        u, v = uv
        s1, a1, s2, a2 = len(u), sum(u), len(v), sum(v)
        return (word_c(u + v) == 3 ** a2 * word_c(u) + 2 ** s1 * word_c(v)
                and big_d(s1 + s2, a1 + a2) == 2 ** s1 * big_d(s2, a2) + 3 ** a2 * big_d(s1, a1)
                and m_zero(M, u + v))
    assert all(map(ok, product(zs, repeat=2)))
    return len(zs)


F1_HEAD = (1, 0, 1, 0)
F2_U = (1, 1, 1, 1, 0, 0, 0, 0)
F2_V = (1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0)


def family1(n):
    """W_n = 1010 0^(3n), M = 7: wordC = 7 for every n and D = 2^(3n+4) - 9 = 7 mod 7 = 0."""
    w = F1_HEAD + (0,) * (3 * n)
    S, A, D = len(w), sum(w), big_d(len(w), sum(w))
    assert (S, A) == (3 * n + 4, 2) and word_c(w) == 7 and D % 7 == 0 and 7 < D
    assert is_primitive(w) and all(map(lambda r: word_c(r) % D != 0, rotations(w)))
    return gcd(S, A)


def family2(n):
    """W_n = (11110000)^n 1111101000100, M = 5, (S, A) = (8n + 13, 4n + 7), S = 2A - 1."""
    w = F2_U * n + F2_V
    S, A = len(w), sum(w)
    D, C = big_d(S, A), word_c(w)
    assert (S, A) == (8 * n + 13, 4 * n + 7) and gcd(S, A) == 1 and S <= 2 * A
    assert D > 0 and D % 5 == 0 and C % 5 == 0 and is_primitive(w)
    # closed forms: 35 * wordC = 3^7 * 13 * (2^(8n) - 3^(4n)) + 35 * 3115 * 2^(8n)
    assert 35 * C == 3 ** 7 * 13 * (2 ** (8 * n) - 3 ** (4 * n)) + 35 * 3115 * 2 ** (8 * n)
    # hence 35 * (D - wordC) = 149264 * 2^(8n) - 48114 * 3^(4n) > 0, i.e. 0 < wordC < D
    assert 35 * (D - C) == 149264 * 2 ** (8 * n) - 48114 * 3 ** (4 * n)
    assert 0 < C < D and all(map(lambda r: word_c(r) % D != 0, rotations(w)))
    return (S, A, 1000 * C // D)


def part3():
    assert word_c(F2_U) == 65 and big_d(8, 4) == 175 and word_c(F2_V) == 3115 and big_d(13, 7) == 6005
    assert 35 * 2 ** 13 - 35 * 3115 - 13 * 3 ** 7 == 149264 and (35 - 13) * 3 ** 7 == 48114
    sizes = tuple(map(lambda M: (M, monoid_check(M, 10)), (5, 7, 11)))
    g1 = tuple(map(family1, range(1, N_FAMILY + 1)))
    f2 = tuple(map(family2, range(0, N_FAMILY + 1)))
    return "\n".join((
        "(3) uniform infinite families (exact check, n <= %d)" % N_FAMILY,
        "    monoid closure: Z_M = {w : D > 0, M | D, M | wordC} is closed under concatenation,",
        "      wordC(uv) = 3^a2 wordC(u) + 2^S1 wordC(v),  D(uv) = 2^S1 D(v) + 3^a2 D(u);",
        "      checked on all pairs of Z_M words of length <= 10: (M, #words) = %s" % (sizes,),
        "    F1 (simplest): W_n = 1010 0^(3n), M = 7, n = 1..%d: wordC = 7 for all n," % N_FAMILY,
        "      D = 2^(3n+4) - 9 = 0 mod 7 (2^3 = 1 mod 7), D > 7 so D does not divide wordC;",
        "      primitive; gcd(S, A) = 1 for even n (gcd values seen: %s).  Weight A = 2 only." % (
            sorted(set(g1)),),
        "    F2 (cycle window S = 2A - 1): W_n = (11110000)^n 1111101000100, M = 5, n = 0..%d:"
        % N_FAMILY,
        "      (S, A) = (8n + 13, 4n + 7), gcd = 1 since S - 2A = -1; blocks have",
        "      (wordC, D) = (65, 175) and (3115, 6005), all four divisible by 5, so 5 | wordC(W_n)",
        "      and 5 | D(W_n) by the monoid closure; 35 (D - wordC) = 149264 2^(8n) - 48114 3^(4n)",
        "      > 0 gives 0 < wordC < D, so D never divides wordC (valid for every n).",
        "      first / last (S, A, 1000 * wordC // D): %s ... %s" % (f2[0], f2[-1]),
    ))


# ---------------------------------------------------------------------------------- part 4
def orbit_word(q, c, x0, length):
    """Parity word of the shortcut map x -> (q x + c) / 2 | x / 2 started at x0."""
    xs = tuple(accumulate(range(length), lambda x, _: (q * x + c) // 2 if x % 2 else x // 2,
                          initial=x0))
    assert xs[-1] == x0 and xs[1:].count(x0) == 1
    return tuple(map(lambda x: x % 2, xs[:-1]))


def dividing_moduli(D):
    return tuple(filter(lambda M: D % M == 0, MODULI))


def sign_aggregate(brute, sign):
    """S <= 18, 12 moduli: (pairs, zero pairs, max min(A, S - A) over zero pairs, sum N0, sum C//M)."""
    rows = tuple(map(lambda t: (brute_n0(brute, t[0], *t[1]), comb(*t[1]) // t[0],
                                min(t[1][1], t[1][0] - t[1][1])),
                     reduce(lambda acc, M: acc + tuple(map(lambda sa: (M, sa),
                                                           pairs(M, 3, S_BRUTE, sign))),
                            MODULI, ())))
    return (len(rows), sum(map(lambda r: r[0] == 0, rows)),
            max(map(lambda r: r[2], filter(lambda r: r[0] == 0, rows)), default=0),
            sum(map(lambda r: r[0], rows)),
            sum(map(lambda r: r[1], rows)))


def q5_modulus(M):
    layers = dp_layers(M, 5, S_DP_Q5)
    rows = tuple(map(lambda sa: (sa[0], sa[1], layers[sa[0]][sa[1]][0]), pairs(M, 5, S_DP_Q5)))
    zero_a = sorted(set(map(lambda t: t[1], filter(lambda t: t[2] == 0, rows))))
    return "      M = %3d: %3d pairs, zero A-values %s" % (M, len(rows), zero_a)


def ghost_line(w):
    S, A, C = len(w), sum(w), word_c(w)
    D = big_d(S, A)
    g = gcd(C, D)
    return "      word %s: x = %d/%d, D = %d, moduli of the list dividing gcd(wordC, D): %s, D | wordC: %s" % (
        "".join(map(str, w)), C // g, D // g, D, dividing_moduli(g), C % D == 0)


def part4(brute, stats):
    w5, w17 = orbit_word(3, -1, 5, 3), orbit_word(3, -1, 17, 11)
    d5, d17 = big_d(3, 2), big_d(11, 7)
    assert (d5, d17) == (-1, -139) and word_c(w5) == 5 and word_c(w17) == 17 * 139
    f13, f17 = orbit_word(5, 1, 13, 7), orbit_word(5, 1, 17, 7)
    assert big_d(7, 3, 5) == 3 and word_c(f13, 5) == 39 and word_c(f17, 5) == 51
    pos, neg = sign_aggregate(brute, 1), sign_aggregate(brute, -1)
    ghost57 = (1, 1, 0, 0)
    assert word_c(ghost57) == 5 and big_d(4, 2) == 7
    w5_295 = (1,) * 6 + (0,) * 4
    assert word_c(w5_295) == 665 and big_d(10, 6) == 295
    return "\n".join((
        "(4) foil table",
        "    Foil 1 (3n - 1, reversed sign): word of 5 = %s, D = %d, wordC = 5 = -5 * D;" % (
            "".join(map(str, w5)), d5),
        "      word of 17 = %s, D = %d, wordC = %d = -17 * D." % (
            "".join(map(str, w17)), d17, word_c(w17)),
        "      moduli of the list dividing |D|: %s and %s -> the M-test is vacuous on both cycles"
        % (dividing_moduli(d5), dividing_moduli(d17)),
        "      (|D| = 1 and 139 prime).  The predicate 'M | D and M | wordC' does not see the sign:",
        "      S <= %d (pairs, zero pairs, max min(A, S - A) at a zero, sum N0, sum C//M):" % S_BRUTE,
        "        2^S > 3^A %s,  3^A > 2^S %s" % (pos, neg),
        "      -> on both sides zeros occur only at small weight A or small co-weight S - A",
        "         (reversed sign: M = 5 at (15, 13), (17, 15), co-weight 2); the wordC condition",
        "         is sign-blind, only the side condition 2^S > 3^A separates 3n - 1.",
        "    Foil 3 (5n + 1): words of 13 and 17 are %s and %s, (S, A) = (7, 3), D = 2^7 - 5^3 = 3,"
        % ("".join(map(str, f13)), "".join(map(str, f17))),
        "      wordC_5 = 39 = 13 * 3 and 51 = 17 * 3; no modulus of the list divides D = 3.",
        "      (2, 5) analogue of the count, 2^S > 5^A, gcd = 1, M | 2^S - 5^A, S <= %d:" % S_DP_Q5,
        "\n".join(map(q5_modulus, MODULI_Q5)),
        "      -> same picture as 3n + 1: zeros only at bounded weight A.",
        "    Foil 2 (Z[1/6] ghosts): partial M passes, full D fails",
        "\n".join(map(ghost_line, (ghost57, F1_HEAD + (0,) * 3, F2_U, w5_295, F2_V))),
        "      the 5/7 word 1100 is rejected only because there M = D; every other line is a ghost",
        "      with denominator > 1 that passes a partial modulus (sum N0 = %d such words for" % pos[3],
        "      S <= %d, none of them an integer cycle)." % S_BRUTE,
        "    Foil 4 (density-1): for A >= 20 the fraction of words passing M is 1/M up to the",
        "      [min, max] permille windows printed in (1b): a positive-density pass set in every",
        "      admissible class, so the M-test can never isolate the measure-zero set of cycles.",
        "    Kill-switch verdict: 'bounded M | D' survives foils 1-3 (it does not break on 3n - 1,",
        "      on ghosts, or on 5n + 1) -> not a proof mechanism; record as a barrier (Side B).",
    ))


# ---------------------------------------------------------------------------------- verdict
def verdict(stats):
    dead = sum(map(lambda s: s[5], stats))
    window = sum(map(lambda s: s[4], stats))
    a_max = max(map(lambda s: s[3], stats))
    heavy = sum(map(lambda s: s[6], stats))
    return "\n".join((
        "OUTCOME",
        "    entirely-zero residue classes (S mod ord_M(2), A mod ord_M(3)) over all %d moduli: %d"
        % (len(stats), dead),
        "    largest weight A with a zero case, S <= %d: %d;  zero pairs with A >= 2: %d" % (
            S_DP, a_max, heavy),
        "    zero cases inside the cycle window S <= 2A: %d" % window,
        "    A = 1 is always zero (wordC = 2^k is a unit): infinitely many S, weight 1 only",
        "    -> %s" % (
            "SIDE B: zero cases are a bounded-weight phenomenon (they persist in S at fixed small"
            " A, they die out in A); no forbidden residue family." if dead == 0 else
            "SIDE A CANDIDATE: some residue class has no solutions in range -- inspect (1b)."),
    ))


def ast_gate():
    tree = ast.parse(pathlib.Path(__file__).read_text())
    bad = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While, ast.ListComp,
                                                ast.SetComp, ast.DictComp, ast.GeneratorExp)),
                       ast.walk(tree)))
    assert not bad
    return "AST gate: no for/while/comprehension nodes"


def main():
    print(ast_gate())
    print("PREDICTION: Side B.  Once C(S, A) >> M, primitive words with M | wordC always exist;")
    print("    a generalised B-24 barrier, no infinite forbidden residue family.")
    brute = brute_layers(3, S_BRUTE)
    table, stats = part1(brute)
    print(table)
    print(part2(brute))
    print(part3())
    print(part4(brute, stats))
    print(verdict(stats))
    print("SMALL_ORDER_PRIME_POWER_WORDC_LAB_DONE")


main()
