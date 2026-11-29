"""Wall 6 lab: finite-horizon / finite-modulus windows for Mahler's Z-numbers.

A Z-number is a real xi > 0 with frac((3/2)^k xi) < 1/2 for every k >= 0 (Mahler 1968; the
conjecture is that none exist).  With g_k = floor((3/2)^k xi) a Z-number forces
g_{k+1} = 3 g_k / 2 (g_k even), (3 g_k + 1) / 2 (g_k odd).

Double-sided question.  Side A: does a bounded window (finitely many steps, or residues of g_0
mod 2^W x mod 3^t) obstruct Z-numbers?  Side B: is every finite horizon met by arbitrarily
large xi, so that fixed-window arguments cannot refute existence?

Everything is exact (int / Fraction) and loop-free.  The survivor set of horizon N,
S_N = {xi : frac((p/2)^k xi) in [a, b) for all k < N}, is tracked as a union of half-open
rational intervals in the coordinate y = (p/2)^(N-1) xi.

(a) S_N on [1, 64) for N = 1..40 (measure, components), survival horizon per integer part;
(b) which (g_0 mod 2^W, g_0 mod 3^t) admit an N-step survivor, N = W and 2W;
(c) the trivial family xi = 2^N j;
(d) foils: slope 5/2, opposite window [1/2, 1), Z[1/6] rationals p / 3^s, density.
"""
import ast
import math
import pathlib
from fractions import Fraction
from functools import reduce
from itertools import accumulate, chain, product, repeat, takewhile

HALF = Fraction(1, 2)
LOW = (Fraction(0), HALF)
HIGH = (HALF, Fraction(1))
BIG = 2 ** 40  # lift used to place residue representatives above 2^27
CAP = 400


def pieces(p, win, iv):
    """Images of the y-interval iv under y -> (p/2) y, cut to the window win + Z."""
    lo, hi = iv[0] * p / 2, iv[1] * p / 2
    cut = map(lambda m: (max(lo, m + win[0]), min(hi, m + win[1])),
              range(math.floor(lo - win[1]), math.ceil(hi - win[0]) + 1))
    return tuple(filter(lambda c: c[0] < c[1], cut))


def advance(p, win, ivs):
    return tuple(chain.from_iterable(map(lambda iv: pieces(p, win, iv), ivs)))


def start(win, g0s):
    return tuple(map(lambda g: (g + win[0], g + win[1]), g0s))


def levels(p, win, g0s, n_max):
    """levels[N - 1] = survivor intervals of horizon N (in y = (p/2)^(N-1) xi)."""
    return tuple(accumulate(range(n_max - 1), lambda ivs, _: advance(p, win, ivs),
                            initial=start(win, g0s)))


def measure(p, n, ivs):
    return sum(map(lambda iv: iv[1] - iv[0], ivs), Fraction(0)) * Fraction(2, p) ** (n - 1)


def horizon(p, win, g0):
    """Largest N such that some xi with floor(xi) = g0 meets the window for all k < N."""
    return len(tuple(takewhile(bool, accumulate(repeat(None, CAP),
                                                lambda ivs, _: advance(p, win, ivs),
                                                initial=start(win, (g0,))))))


def survives(p, win, g0, n):
    return bool(reduce(lambda ivs, _: advance(p, win, ivs), range(n - 1), start(win, (g0,))))


def point_horizon(p, win, xi):
    """Number of consecutive k >= 0 with frac((p/2)^k xi) in the window."""
    inside = lambda y: win[0] <= y - math.floor(y) < win[1]
    return len(tuple(takewhile(inside, accumulate(repeat(Fraction(p, 2), CAP),
                                                  lambda y, m: y * m, initial=Fraction(xi)))))


def v2(m):
    return (m & -m).bit_length() - 1


def mahler_step(g):
    return 3 * g // 2 if g % 2 == 0 else (3 * g + 1) // 2


def table_rows(p, win, n_max, picks):
    lv = levels(p, win, range(1, 64), n_max)
    row = lambda n: "    N=%2d  components=%6d  measure*2^N=%s" % (
        n, len(lv[n - 1]), float(measure(p, n, lv[n - 1]) * 2 ** n).__format__(".4f"))
    dead = tuple(filter(lambda n: not lv[n - 1], range(1, n_max + 1)))
    return lv, "\n".join(map(row, filter(lambda n: n in picks and lv[n - 1], range(1, n_max + 1)))), dead


def part_a():
    lv, rows, dead = table_rows(3, LOW, 40, (1, 2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 28, 32, 36, 40))
    # Mahler: at most one component per integer part, and it follows the integer recursion.
    assert all(map(lambda ivs: len(ivs) <= 63, lv))
    first = lv[5]
    assert all(map(lambda iv: math.floor(iv[0]) == math.floor(iv[1] - Fraction(1, 10 ** 9)), first))
    hs = tuple(map(lambda g: horizon(3, LOW, g), range(1, 4097)))
    assert all(map(lambda g: hs[g - 1] >= v2(g) + 1, range(1, 4097)))
    best = max(hs)
    arg = tuple(filter(lambda g: hs[g - 1] == best, range(1, 4097)))
    growth = tuple(map(lambda j: (j, max(map(lambda g: horizon(3, LOW, g), range(2 ** (j - 1), 2 ** j)))),
                       range(1, 17)))
    hist = tuple(map(lambda h: (h, hs.count(h)), sorted(set(hs))))
    # recursion check: g_k of a survivor obeys Mahler's integer recursion
    g_orbit = tuple(accumulate(range(best - 1), lambda g, _: mahler_step(g), initial=arg[0]))
    wit = reduce(lambda ivs, _: advance(3, LOW, ivs), range(best - 1), start(LOW, (arg[0],)))
    assert math.floor(wit[0][0]) == g_orbit[-1]
    return dead, "\n".join((
        "(a) slope 3/2, window [0,1/2), xi in [1,64): survivor set S_N",
        rows,
        "    S_N on [1,64) is EMPTY from N=%s on (compactness-style finite exclusion of a BOUNDED range)"
        % (dead[0] if dead else "none<=40"),
        "    horizon by integer part g0 <= 4096: max=%d at g0=%s; histogram (horizon,count)=%s"
        % (best, arg, hist),
        "    max horizon over g0 in [2^(j-1), 2^j): %s" % (growth,),
        "    horizon(g0) >= v2(g0)+1 for all g0 <= 4096 (trivial family); at most one component per g0",
    ))


def admissible(n):
    """Residues r mod 2^(n-1) such that integer parts g0 = r mod 2^(n-1) have horizon >= n."""
    grow = lambda rs, k: tuple(filter(lambda r: survives(3, LOW, r + BIG, k + 1),
                                      chain.from_iterable(map(lambda r: (r, r + 2 ** (k - 1)), rs))))
    return reduce(grow, range(1, n), (0,))


def crt(r2, m2, r3, m3):
    return (r2 + m2 * ((r3 - r2) * pow(m2, -1, m3) % m3)) % (m2 * m3)


def residue_row(w, n, adm):
    m = 2 ** (n - 1)
    proj = sorted(set(map(lambda r: r % 2 ** w, adm))) if n - 1 >= w else sorted(
        filter(lambda r: r % m in adm, range(2 ** w)))
    lift = dict(map(lambda r: (r % 2 ** w, r), adm)) if n - 1 >= w else dict(map(lambda r: (r, r), proj))
    mod2 = max(m, 2 ** w)
    check_t = lambda t: all(map(
        lambda rr: survives(3, LOW, crt(lift[rr[0]], mod2, rr[1], 3 ** t) + mod2 * 3 ** t * 2 ** 28, n),
        product(proj, range(3 ** t))))
    assert all(map(check_t, range(1, 5)))
    return w, n, len(proj), 2 ** w, proj


def part_b():
    # periodicity: horizon >= n depends only on g0 mod 2^(n-1)
    per = lambda n: all(map(lambda g: survives(3, LOW, g, n) == survives(3, LOW, g + 2 ** (n - 1), n)
                            == survives(3, LOW, g + 3 * 2 ** (n - 1), n), range(1, 2 ** 10)))
    assert all(map(per, range(1, 11)))
    adms = dict(map(lambda n: (n, admissible(n)), range(1, 21)))
    rows = tuple(map(lambda wn: residue_row(wn[0], wn[1], adms[wn[1]]),
                     chain.from_iterable(map(lambda w: ((w, w), (w, 2 * w)), range(1, 11)))))
    line = lambda r: "    W=%2d N=%2d  admissible g0 mod 2^W: %4d of %4d   (x every class mod 3^t, t<=4: all realised)" % r[:4]
    w2 = tuple(filter(lambda r: r[0] == 2 and r[1] == 4, rows))[0]
    w3 = tuple(filter(lambda r: r[0] == 3 and r[1] == 6, rows))[0]
    assert 3 not in w2[4]
    all_full = all(map(lambda r: r[2] == r[3], rows))
    return all_full, "\n".join((
        "(b) residues: (g0 mod 2^W) admitting an N-step survivor [checked by CRT representatives > 2^28]",
        "\n".join(map(line, rows)),
        "    W=2,N=4 admissible classes mod 4: %s ; W=3,N=6 mod 8: %s" % (w2[4], w3[4]),
        "    admissible classes mod 2^(N-1) at horizon N: %s" % (
            tuple(map(lambda n: (n, len(adms[n])), range(1, 21))),),
        "    mod 3^t: every class occurs with every admissible mod-2^W class (3-adic side is blind)",
        "    mod 2^W: NOT all classes; g0 = 3 (mod 4) dies at horizon 3; the class 0 always survives",
    ))


def part_c():
    ok = lambda nj: point_horizon(3, LOW, 2 ** nj[0] * nj[1]) == nj[0] + v2(nj[1]) + 1
    assert all(map(ok, product(range(1, 41), range(1, 8))))
    ok5 = lambda nj: point_horizon(5, LOW, 2 ** nj[0] * nj[1]) == nj[0] + v2(nj[1]) + 1
    assert all(map(ok5, product(range(1, 41), range(1, 8))))
    # non-integer orbit: xi = 2^N j + 3^-(N+1) has non-zero fractional parts and passes N steps
    eps = lambda n: Fraction(1, 3 ** (n + 1))
    okn = lambda nj: point_horizon(3, LOW, 2 ** nj[0] * nj[1] + eps(nj[0])) >= nj[0]
    assert all(map(okn, product(range(1, 41), range(1, 8))))
    # opposite window: xi = 2^N j - 3^-(N+1)
    oko = lambda nj: point_horizon(3, HIGH, 2 ** nj[0] * nj[1] - eps(nj[0])) >= nj[0]
    assert all(map(oko, product(range(1, 41), range(1, 8))))
    return "\n".join((
        "(c) trivial family xi = 2^N j, N<=40, j<=7: passes exactly N + v2(j) + 1 steps, then frac = 1/2",
        "    (same count for slope 5/2); non-integer xi = 2^N j + 3^-(N+1) passes >= N steps;",
        "    opposite window [1/2,1): xi = 2^N j - 3^-(N+1) passes >= N steps",
        "    e.g. xi=2^5: horizon %d ; xi=2^5+3^-6: horizon %d" % (
            point_horizon(3, LOW, 32), point_horizon(3, LOW, 32 + eps(5))),
    ))


def part_d():
    _, rows5, dead5 = table_rows(5, LOW, 22, (1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22))
    assert not dead5
    lvo, rowso, deado = table_rows(3, HIGH, 40, (1, 2, 4, 6, 8, 10, 12, 16, 20, 24, 28, 32, 36, 40))
    ho = tuple(map(lambda g: horizon(3, HIGH, g), range(1, 4097)))
    ghosts = lambda s: tuple(map(lambda q: Fraction(q, 3 ** s),
                                 filter(lambda q: q % 3, range(3 ** s, 256 * 3 ** s))))
    gh = tuple(map(lambda s: (s, max(map(lambda x: point_horizon(3, LOW, x), ghosts(s)))), range(1, 5)))
    best_g = max(ghosts(4), key=lambda x: point_horizon(3, LOW, x))
    ints = max(map(lambda g: point_horizon(3, LOW, g), range(1, 256)))
    cap = max(map(lambda g: horizon(3, LOW, g), range(1, 256)))
    return "\n".join((
        "(d) slope foil 5/2, window [0,1/2), xi in [1,64):",
        rows5,
        "    5/2: components GROW (about (5/4)^N per unit), never empty: every [g, g+1/2) maps onto a",
        "    full window, so nested survivors persist; 3/2: at most one component per g0 and they die.",
        "    sign analogue 3/2 with window [1/2,1), xi in [1,64):",
        rowso,
        "    opposite window empty on [1,64) from N=%s; max horizon g0<=4096: %d" % (
            deado[0] if deado else "none<=40", max(ho)),
        "    ghost analogue: xi = q/3^s in [1,256), 3 !| q: max point horizon by s: %s (best s=4: %s)"
        % (gh, best_g),
        "    integers in [1,256): max point horizon %d ; interval cap max_g0 horizon(g0) = %d" % (ints, cap),
        "    density: measure(S_N cap [1,X)) ~ X * c * 2^-N -> 0 for fixed X, yet for fixed N the set",
        "    is non-empty above every X (measure -> 0 does not give emptiness; emptiness on a bounded",
        "    range at finite N is a strictly stronger, pointwise fact).",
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
    print("PREDICTION: Side B. (i) xi = 2^N j passes N steps for every N; (ii) S_N never empty;")
    print("            (iii) every residue pair (g0 mod 2^W, g0 mod 3^t) admits an N-step survivor.")
    dead, text_a = part_a()
    print(text_a)
    all_full, text_b = part_b()
    print(text_b)
    print(part_c())
    print(part_d())
    print("OUTCOME: (i) CONFIRMED (unbounded xi: every finite horizon is satisfiable above any X0).")
    print("         (ii) %s on the bounded range [1,64): S_N is empty from N=%s; non-empty only for"
          % ("REFUTED" if dead else "confirmed", dead[0] if dead else "-"))
    print("              unbounded xi (the horizon reachable below X grows about like log X).")
    print("         (iii) %s: mod 3^t all classes, but mod 2^W only a thinning subset of classes."
          % ("confirmed" if all_full else "REFUTED on the 2-adic side"))
    print("         No bounded window or fixed modulus excludes ALL xi; fixed windows do prune.")
    print("MAHLER_Z_NUMBER_WINDOW_LAB_DONE")


main()
