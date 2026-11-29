"""Phase 67 Track 1 lab: cycle spread x_max / x_min, uniform in the number of circuits.

Claim under test (formalised in CollatzAnalytic/CollatzAnalytic/UniformSpreadCycleExclusion.lean):
a positive integer cycle of the shortcut map T(x) = x/2 | (3x+1)/2 with x_max <= 3 * x_min is the
trivial cycle {1, 2}.  The lab checks, in exact Fraction arithmetic and without loops:

(a) rational ("ghost") cycles of every primitive parity word of length S <= 14 with 3^A < 2^S:
    the spread of the integer cycles, the spread of the ghosts, and how the words of spread <= 3
    sit inside the balanced (Christoffel / mechanical) words;
(b) the 3n - 1 and 5n + 1 foils;
(c) the two structural claims of the proof on every cycle of spread <= 3: threshold parity
    (odd  <=>  c < 2 * x_min) and "the pair (M/2, (3m+1)/2) reads the same word up to one final
    adjacent swap", i.e. (2^S - 3^A) * (q - p) = 2^(S-2);
(d) the honest scope statement: threshold 3, no growing bound R(S).
"""
import ast
import pathlib
from fractions import Fraction
from functools import reduce
from itertools import accumulate, chain, product, takewhile

S_MAX = 14


def step(x, b):
    """One shortcut step with prescribed parity bit b (b = 1 odd step, b = 0 even step)."""
    return (3 * x + 1) / Fraction(2) if b else x / Fraction(2)


def affine(w):
    """Coefficients (a, c) with T_w(x) = a * x + c."""
    return reduce(lambda ac, b: (step(ac[0], 0) * (3 if b else 1), step(ac[1], b)),
                  w, (Fraction(1), Fraction(0)))


def rotations(w):
    return tuple(map(lambda r: w[r:] + w[:r], range(len(w))))


def primitive_canonical(w):
    rots = rotations(w)
    return w == max(rots) and rots.count(w) == 1


def admissible(w):
    return 1 <= sum(w) and 3 ** sum(w) < 2 ** len(w)


def words(S):
    return filter(lambda w: admissible(w) and primitive_canonical(w), product((1, 0), repeat=S))


def orbit(w):
    """Rational cycle x_0, ..., x_{S-1} of the word w (x_0 = drift / (2^S - 3^A))."""
    a, c = affine(w)
    x0 = c / (1 - a)
    xs = tuple(accumulate(w, step, initial=x0))
    assert xs[-1] == x0 and min(xs) > 0
    return xs[:-1]


def spread(xs):
    return max(xs) / min(xs)


def window_ones(w, L):
    return tuple(map(lambda r: sum(r[:L]), rotations(w)))


def balanced(w):
    return all(map(lambda L: max(window_ones(w, L)) - min(window_ones(w, L)) <= 1,
                   range(1, len(w) + 1)))


def integral(xs):
    return all(map(lambda x: x.denominator == 1, xs))


def threshold_parity(w, xs):
    m = min(xs)
    return all(map(lambda bx: (bx[0] == 1) == (bx[1] < 2 * m), zip(w, xs)))


def swap_pair(w, xs):
    """p = T(M) = M/2 and q = T(m) = (3m+1)/2 read u ++ [1, 0] and u ++ [0, 1]; D (q - p) = 2^(S-2)."""
    S, A = len(w), sum(w)
    iM, im = xs.index(max(xs)), xs.index(min(xs))
    rp, rq = rotations(w)[(iM + 1) % S], rotations(w)[(im + 1) % S]
    p, q = max(xs) / 2, (3 * min(xs) + 1) / 2
    return (w[iM] == 0 and w[im] == 1 and rp[:-2] == rq[:-2] and rp[-2:] == (1, 0)
            and rq[-2:] == (0, 1) and (2 ** S - 3 ** A) * (q - p) == 2 ** (S - 2))


def analyse(w):
    xs = orbit(w)
    return (w, xs, spread(xs), integral(xs), balanced(w))


def part_a_and_c():
    rows = tuple(map(analyse, chain.from_iterable(map(words, range(1, S_MAX + 1)))))
    ints = tuple(filter(lambda r: r[3], rows))
    ghosts = tuple(filter(lambda r: not r[3], rows))
    low = tuple(filter(lambda r: r[2] <= 3, rows))
    low_ghosts = tuple(filter(lambda r: not r[3], low))
    bal = tuple(filter(lambda r: r[4], rows))
    unbal = tuple(filter(lambda r: not r[4], rows))
    # (a)(i) the only integer cycle is the trivial one, spread 2.
    assert tuple(map(lambda r: (r[0], r[1]), ints)) == (((1, 0), (Fraction(1), Fraction(2))),)
    # (a)(ii) ghosts of spread <= 3 exist, and spread <= 3 forces a balanced word.
    assert low_ghosts and all(map(lambda r: r[4], low))
    best = min(ghosts, key=lambda r: r[2])
    bal_high = tuple(filter(lambda r: r[2] > 3, bal))
    # (c) both proof claims on every cycle of spread <= 3.
    assert all(map(lambda r: threshold_parity(r[0], r[1]) and swap_pair(r[0], r[1]), low))
    # control: the swap identity is not a tautology, it fails on unbalanced words.
    assert not any(map(lambda r: swap_pair(r[0], r[1]), unbal))
    return "\n".join((
        "(a) primitive words, S <= %d, 3^A < 2^S: %d cycles, %d integral, %d ghosts"
        % (S_MAX, len(rows), len(ints), len(ghosts)),
        "    integral cycles: " + str(tuple(map(lambda r: (r[0], tuple(map(int, r[1]))), ints)))
        + " spread 2",
        "    min ghost spread = %s (~%.6f) at word %s"
        % (best[2], float(best[2]), "".join(map(str, best[0]))),
        "    spread <= 3: %d cycles (%d ghosts); all balanced: True" % (len(low), len(low_ghosts)),
        "    spread <= 3 words (word, spread): " + str(tuple(map(
            lambda r: ("".join(map(str, r[0])), str(r[2])), low))),
        "    balanced words: %d; balanced with spread > 3: %d; so {spread <= 3} == {balanced}: %s"
        % (len(bal), len(bal_high), len(bal_high) == 0),
        "    max spread over balanced = %s (~%.6f); min spread over unbalanced = %s (~%.6f)"
        % ((max(bal, key=lambda r: r[2])[2], float(max(bal, key=lambda r: r[2])[2]))
           + (min(unbal, key=lambda r: r[2])[2], float(min(unbal, key=lambda r: r[2])[2]))),
        "(c) threshold parity and D*(q-p) = 2^(S-2) final-swap identity hold on all %d cycles of "
        "spread <= 3; swap identity fails on all %d unbalanced words" % (len(low), len(unbal)),
    ))


def int_orbit(q, c, n):
    """Integer cycle of x -> x/2 | (q x + c)/2 through n (n is assumed periodic)."""
    f = lambda x: (q * x + c) // 2 if x % 2 else x // 2
    tail = tuple(takewhile(lambda x: x != n, accumulate(range(200), lambda x, _: f(x), initial=f(n))))
    assert len(tail) < 200
    return (n,) + tail


def part_b():
    o5, o17 = int_orbit(3, -1, 5), int_orbit(3, -1, 17)
    f13, f17 = int_orbit(5, 1, 13), int_orbit(5, 1, 17)
    assert sorted(o5) == [5, 7, 10] and Fraction(max(o5), min(o5)) == 2
    assert min(o17) == 17 and Fraction(max(o17), min(o17)) == 8 and len(o17) == 11
    assert Fraction(max(f13), min(f13)) == 16 and Fraction(max(f17), min(f17)) == Fraction(108, 17)
    # 3n - 1 cycle {5, 7, 10}: word 110, |2^3 - 3^2| = 1, so the D' = 1 exit is realised there.
    assert abs(2 ** 3 - 3 ** 2) == 1
    return "\n".join((
        "(b) 3n-1 foil: cycle %s spread 2 <= 3 (theorem FALSE for 3n-1; |2^3 - 3^2| = 1), "
        "17-cycle spread 8" % (sorted(o5),),
        "    5n+1 foil: cycle through 13 spread 16, cycle through 17 spread 108/17",
    ))


def part_d():
    return "\n".join((
        "(d) prediction: threshold 3, no R(S) -> infinity.",
        "    outcome: threshold 3 confirmed as the range where the proof mechanism (threshold",
        "    parity + one final adjacent swap) applies; the kappa = 14 linear-form bound only gives",
        "    x_min <= poly(S), which yields NO growing lower bound R(S) on x_max / x_min.",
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
    print(part_a_and_c())
    print(part_b())
    print(part_d())
    print("UNIFORM_M_SPREAD_LAB_ALL_PASSED")


main()
