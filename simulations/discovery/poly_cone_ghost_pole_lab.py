"""Phase 67 Track 2 lab: do polynomial cone constraints reject ghost poles?

Setting (sign convention of `GaloisResultantDivisibility.lean`, barrier B-30):
    F * B + M * W = (2 - X) * C,   F = (X + 1)^A - X^S,   W = wordCPolyX1 S w,
with D = 2^S - 3^A > 0, B in Z[X] with non-negative coefficients, M >= 1 a common denominator
(B / M is the start value's "binary polynomial" with rational digits). At X = 2 the identity reads
M * wordC = D * B(2).

Question: does "C has non-negative coefficients" (with B >= 0, or even digits B / M in [0, 1])
reject non-integral ghost words such as 5/7 (S = 4, word 1100, wordC = 5, D = 7)?

Claim tested here: no. For every word with 3^A < 2^S and EVERY non-negative B meeting the
evaluation constraint, the carry quotient C is automatically non-negative.

Everything is exact integer arithmetic. C is obtained by exact synthetic division by (2 - X) with
the remainder asserted to be zero. No LP solver is needed: the certificate C is explicit and
unique once B and M are fixed, so there is nothing to optimise.

Foils: 3n - 1 (identity F * B - M * W = (2 - X) * C, real cycles 5 and 17 live in 3^A > 2^S),
5n + 1 (F = (X + 3)^A - X^S, real cycles 13 and 17 live in 5^A < 2^S), ghost 5/7, and the
pointwise/density row.
"""
import ast
import functools
import itertools
import operator
import pathlib

S_MAX = 12
SEEDS = (1, 2, 3)


def padd(p, q):
    return tuple(map(sum, itertools.zip_longest(p, q, fillvalue=0)))


def pscale(c, p):
    return tuple(map(lambda a: c * a, p))


def pmul(p, q):
    return functools.reduce(lambda acc, ia: padd(acc, (0,) * ia[0] + pscale(ia[1], q)),
                            enumerate(p), (0,))


@functools.lru_cache(maxsize=None)
def ppow(p, n):
    return (1,) if n == 0 else pmul(p, ppow(p, n - 1))


def peval(p, x):
    return functools.reduce(lambda acc, c: acc * x + c, reversed(p), 0)


def div_two_sub_x(n):
    """Return (C, remainder) with n = (2 - X) * C + remainder, by synthetic division at 2."""
    acc = tuple(itertools.accumulate(reversed(n), lambda a, c: c + 2 * a))
    return tuple(map(operator.neg, reversed(acc[:-1]))), acc[-1]


def ones_after(w, k):
    return sum(w[k + 1:])


def word_poly(w, lin):
    """wordCPolyX1 analogue: sum over odd steps k of lin^(onesAfter k) * X^k."""
    terms = map(lambda k: (0,) * k + ppow(lin, ones_after(w, k)),
                filter(lambda k: w[k] == 1, range(len(w))))
    return functools.reduce(padd, terms, (0,))


def cycle_poly(w, lin):
    return padd(ppow(lin, sum(w)), (0,) * len(w) + (-1,))


def lcg_digits(seed, length):
    states = itertools.accumulate(range(length), lambda s, _: (s * 6364136223846793005 + 1442695040888963407) % 2 ** 64,
                                  initial=seed * 2654435761 + 12345)
    digs = tuple(map(lambda s: (s >> 33) % 4, itertools.islice(states, 1, length + 1)))
    return digs if any(digs) else (1,)


def shapes(w, idx):
    """Unscaled non-negative digit shapes b; the tested B is wordC * b with M = |D| * b(2)."""
    rnd = tuple(map(lambda sd: lcg_digits(sd * 1000003 + idx, len(w) + 3), SEEDS))
    return ((1,), (1,) * (len(w) + 1)) + rnd


def carry(w, lin, sign, b):
    """C for B = wordC * b, M = |D| * b(2), identity F * B + sign * M * W = (2 - X) * C."""
    wp = word_poly(w, lin)
    wc = peval(wp, 2)
    d = 2 ** len(w) - peval(lin, 2) ** sum(w)
    big_b = pscale(wc, b)
    m = abs(d) * peval(b, 2)
    n = padd(pmul(cycle_poly(w, lin), big_b), pscale(sign * m, wp))
    c, rem = div_two_sub_x(n)
    assert rem == 0
    assert padd(n, pscale(-1, pmul((2, -1), c))) == (0,) * max(len(n), len(c) + 1)
    return c, big_b, m


def nonneg(p):
    return all(map(lambda a: a >= 0, p))


def all_words():
    return itertools.chain.from_iterable(
        map(lambda s: itertools.product((0, 1), repeat=s), range(1, S_MAX + 1)))


def scan(lin, sign, region):
    """Count (words in region, (word, shape) pairs tested, pairs with a negative C coefficient,
    first failing (word, shape, C))."""
    mult = peval(lin, 2)
    words = tuple(filter(lambda w: region(2 ** len(w) - mult ** sum(w)), all_words()))
    pairs = tuple(itertools.chain.from_iterable(
        map(lambda iw: map(lambda b: (iw[1], b), shapes(iw[1], iw[0])), enumerate(words))))
    bad = tuple(filter(lambda wb: not nonneg(carry(wb[0], lin, sign, wb[1])[0]), pairs))
    first = (bad[0][0], bad[0][1], carry(bad[0][0], lin, sign, bad[0][1])[0]) if bad else None
    return len(words), len(pairs), len(bad), first


def unit_digit_scan():
    """Corollary (a): B = wordC * (1 + ... + X^S), M = D * (2^(S+1) - 1) has digits B / M in [0, 1]."""
    words = tuple(filter(lambda w: 2 ** len(w) > 3 ** sum(w), all_words()))
    res = tuple(map(lambda w: carry(w, (1, 1), 1, (1,) * (len(w) + 1)), words))
    ok = tuple(filter(lambda r: nonneg(r[0]) and r[2] >= 1 and all(map(lambda a: 0 <= a <= r[2], r[1])), res))
    return len(words), len(ok)


def binary_poly(x):
    return tuple(map(int, reversed(bin(x)[2:])))


def real_cycle(w, lin, sign, x0):
    """Genuine integer cycle: B = binary digits of x0, M = 1; return C."""
    wp = word_poly(w, lin)
    n = padd(pmul(cycle_poly(w, lin), binary_poly(x0)), pscale(sign, wp))
    c, rem = div_two_sub_x(n)
    assert rem == 0
    return c


def ghost():
    w = (1, 1, 0, 0)
    c, big_b, m = carry(w, (1, 1), 1, (1,))
    assert big_b == (5,) and m == 7 and 5 % 7 != 0 and nonneg(c)
    wp = word_poly(w, (1, 1))
    f = cycle_poly(w, (1, 1))
    # X = -1 evaluation: F(-1) * B(-1) + M * W(-1) = 3 * C(-1) holds identically.
    assert peval(f, -1) * peval(big_b, -1) + m * peval(wp, -1) == 3 * peval(c, -1)
    return c


def ast_gate():
    tree = ast.parse(pathlib.Path(__file__).read_text())
    bad = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While, ast.ListComp,
                                                ast.SetComp, ast.DictComp, ast.GeneratorExp)),
                       ast.walk(tree)))
    assert not bad
    return "AST gate: no for/while/comprehension nodes"


def verdict(bad):
    return "C >= 0 always (cone blind)" if bad == 0 else "C < 0 occurs (%d pairs)" % bad


def main():
    print(ast_gate())
    main31 = scan((1, 1), 1, lambda d: d > 0)
    print("3n+1, 3^A < 2^S, S <= %d: words=%d, (word, B) pairs=%d, pairs with a negative C coefficient=%d"
          % ((S_MAX,) + main31[:3]))
    print("  PREDICTION: 0 negative   OUTCOME: %d   -> %s"
          % (main31[2], "CONFIRMED" if main31[2] == 0 else "REFUTED, first: " + str(main31[3])))
    unit = unit_digit_scan()
    print("corollary (a): uniform-digit B with digits B/M in [0,1] and C >= 0: %d of %d words" % (unit[1], unit[0]))
    g = ghost()
    print("ghost 5/7 (S=4, word 1100, B=5, M=7): C =", g, "-> non-negative although 7 does not divide 5")
    triv = real_cycle((1, 0), (1, 1), 1, 1)
    print("3n+1 trivial cycle (word 10, x0=1, M=1): C =", triv)

    neg_hi = scan((1, 1), -1, lambda d: d < 0)
    neg_lo = tuple(filter(lambda w: 2 ** len(w) > 3 ** sum(w) and sum(w) > 0, all_words()))
    c5 = real_cycle((1, 1, 0), (1, 1), -1, 5)
    c17 = real_cycle((1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0), (1, 1), -1, 17)
    print("3n-1, 3^A > 2^S: words=%d, pairs=%d, negative-C pairs=%d" % neg_hi[:3],
          ("first: " + str(neg_hi[3])) if neg_hi[3] else "")
    print("3n-1, 3^A < 2^S: %d words with A >= 1 need B(2) < 0, so no non-negative B exists (sign only)" % len(neg_lo))
    print("3n-1 real cycles: x0=5 C =", c5, "| x0=17 C =", c17)
    five = scan((3, 1), 1, lambda d: d > 0)
    c13 = real_cycle((1, 1, 1, 0, 0, 0, 0), (3, 1), 1, 13)
    c17b = real_cycle((1, 1, 0, 0, 1, 0, 0), (3, 1), 1, 17)
    print("5n+1, 5^A < 2^S: words=%d, pairs=%d, negative-C pairs=%d" % five[:3],
          ("first: " + str(five[3])) if five[3] else "")
    print("5n+1 real cycles: x0=13 C =", c13, "| x0=17 C =", c17b)

    print("four-foil table (does 'C >= 0' reject the foil?):")
    print("  1. 3n-1 (5, 17)    | real cycles: C(5) >= 0: %s, C(17) >= 0: %s; region 3^A > 2^S: %s"
          % (nonneg(c5), nonneg(c17), verdict(neg_hi[2])))
    print("  2. ghost 5/7       | NOT rejected: C = %s >= 0 with B = 5, M = 7" % (g,))
    print("  3. 5n+1 (13, 17)   | real cycles: C(13) >= 0: %s, C(17) >= 0: %s; region 5^A < 2^S: %s"
          % (nonneg(c13), nonneg(c17b), verdict(five[2])))
    print("  4. density-1       | pointwise statement on every word; admits all %d words, so no word is excluded"
          % main31[0])
    assert main31[2] == 0 and unit[0] == unit[1]
    print("POLY_CONE_GHOST_POLE_LAB_DONE")


main()
