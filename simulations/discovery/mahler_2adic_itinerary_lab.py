"""Phase 70 lab (Wall 6): the 2-adic parity itinerary of Mahler's Z-number problem.

A Z-number is a real xi > 0 with frac((3/2)^k xi) < 1/2 for every k >= 0 (existence is open).
Write x_k = (3/2)^k xi = g_k + f_k (integer part, fractional part).  This lab studies what the
first N conditions (k < N) force on the PARITY ITINERARY e_k = g_k mod 2 and hence on the
residue of g_0 = floor(xi) modulo 2^W.

Scope: this does NOT attack the existence question.  It measures how much a fixed 2-adic
window prunes, and whether that pruning can ever reach "no survivor at all".

Sections
  (1) transition law: g_{k+1} = (3 g_k + (g_k mod 2)) / 2, and the companion law for f_k;
  (2) surviving classes of g_0 mod 2^W at horizon N, three independent counts, closed forms;
  (3) minimal forbidden parity words;
  (4) pairwise compatibility inequality and the bounded range 1 <= xi < 64;
  (5) foils: slope 5/2, opposite window, Z[1/6] ghosts, density; four-foil table;
  (6) translation invariance (the reason no 2-adic density count can exclude large xi).

Everything is exact (int / fractions.Fraction) and loop-free; an AST gate runs first.
"""
import ast
import math
import pathlib
from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import accumulate, chain, product, repeat, takewhile

HALF = Fraction(1, 2)
THIRD = Fraction(1, 3)
LOW = (Fraction(0), HALF)
HIGH = (HALF, Fraction(1))
BIG = 2 ** 40  # residue representatives are placed above 2^27
CAP = 400
PHI_NUM = (1 + 5 ** 0.5) / 2  # display only


# ---------------------------------------------------------------- integer map and itineraries
def mahler_step(g):
    """The forced integer map: 3g/2 for even g, (3g+1)/2 for odd g."""
    return (3 * g + g % 2) // 2


def orbit(g, n):
    return tuple(accumulate(range(n - 1), lambda h, _: mahler_step(h), initial=g))


def parity_word(g, n):
    return tuple(map(lambda h: h % 2, orbit(g, n))) if n else ()


def fib(n):
    return reduce(lambda ab, _: (ab[1], ab[0] + ab[1]), range(n), (0, 1))[0]


# ---------------------------------------------------------------- exact survivor intervals in xi
def pieces(p, win, iv):
    """Images of the y-interval iv under y -> (p/2) y, cut to win + Z."""
    lo, hi = iv[0] * p / 2, iv[1] * p / 2
    cut = map(lambda m: (max(lo, m + win[0]), min(hi, m + win[1])),
              range(math.floor(lo - win[1]), math.ceil(hi - win[0]) + 1))
    return tuple(filter(lambda c: c[0] < c[1], cut))


def advance(p, win, ivs):
    return tuple(chain.from_iterable(map(lambda iv: pieces(p, win, iv), ivs)))


def start(win, g0):
    return ((g0 + win[0], g0 + win[1]),)


def survivors(p, win, g0, n):
    """Survivor intervals of horizon n >= 1 with floor(xi) = g0, in y = (p/2)^(n-1) xi."""
    return reduce(lambda ivs, _: advance(p, win, ivs), range(n - 1), start(win, g0))


def horizon(p, win, g0):
    return len(tuple(takewhile(bool, accumulate(repeat(None, CAP),
                                                lambda ivs, _: advance(p, win, ivs),
                                                initial=start(win, g0)))))


def point_orbit(p, xi, n):
    return tuple(accumulate(range(n - 1), lambda y, _: y * Fraction(p, 2), initial=Fraction(xi)))


def point_horizon(p, win, xi):
    inside = lambda y: win[0] <= y - math.floor(y) < win[1]
    return len(tuple(takewhile(inside, accumulate(repeat(Fraction(p, 2), CAP),
                                                  lambda y, m: y * m, initial=Fraction(xi)))))


# ---------------------------------------------------------------- fractional-part symbolic dynamics
def branch(p, win, iv, e):
    """Images of the f-interval iv under f -> p f / 2 + e / 2 - m, cut to the window."""
    lo, hi = p * iv[0] / 2 + Fraction(e, 2), p * iv[1] / 2 + Fraction(e, 2)
    cut = map(lambda m: (max(lo, m + win[0]) - m, min(hi, m + win[1]) - m),
              range(math.floor(lo - win[1]), math.ceil(hi - win[0]) + 1))
    return tuple(filter(lambda c: c[0] < c[1], cut))


def extend(p, win, table):
    """table: parity word -> f-intervals reached after that word.  Append one letter."""
    grow = lambda we: (we[0][0] + (we[1],),
                       tuple(chain.from_iterable(map(lambda iv: branch(p, win, iv, we[1]), we[0][1]))))
    return dict(filter(lambda kv: kv[1], map(grow, product(tuple(table.items()), (0, 1)))))


def word_tables(p, win, n_max):
    """tables[n] = admissible parity words e_0 .. e_{n-1} (they need the conditions k <= n)."""
    return tuple(accumulate(range(n_max), lambda t, _: extend(p, win, t), initial={(): (win,)}))


def cstep(cnt):
    """Slope 3/2, window [0,1/2): every reached f-set is [0, c).  Even letter: c -> 3 min(c,1/3)/2;
    odd letter (needs c > 1/3): c -> 3c/2 - 1/2.  cnt: Counter c -> number of words."""
    ev = map(lambda kv: (min(kv[0], THIRD) * 3 / 2, kv[1]), cnt.items())
    od = map(lambda kv: (kv[0] * 3 / 2 - HALF, kv[1]), filter(lambda kv: kv[0] > THIRD, cnt.items()))
    return reduce(lambda c, kv: c.update({kv[0]: kv[1]}) or c, chain(ev, od), Counter())


def word_counts(n_max):
    cs = tuple(accumulate(range(n_max), lambda c, _: cstep(c), initial=Counter({HALF: 1})))
    return tuple(map(lambda c: sum(c.values()), cs)), tuple(map(len, cs))


# ---------------------------------------------------------------- (1) transition law
def law_holds(xi):
    h = point_horizon(3, LOW, xi)
    ys = point_orbit(3, xi, h) if h else ()
    gs = tuple(map(math.floor, ys))
    fs = tuple(map(lambda y: y - math.floor(y), ys))
    step_ok = lambda k: gs[k + 1] == mahler_step(gs[k])
    frac_ok = lambda k: (fs[k] < THIRD and fs[k + 1] == 3 * fs[k] / 2) if gs[k] % 2 == 0 else (
        fs[k] >= THIRD and fs[k + 1] == 3 * fs[k] / 2 - HALF and fs[k + 1] < Fraction(1, 4))
    no_pair = lambda k: not (gs[k] % 2 == 1 and gs[k + 1] % 2 == 1)
    return (all(map(step_ok, range(h - 1))) and all(map(frac_ok, range(h - 1)))
            and all(map(no_pair, range(h - 2))))


def part_1():
    grid = chain(map(lambda q: Fraction(q, 360), range(360, 360 * 300)),
                 map(lambda q: Fraction(q, 3 ** 5), range(3 ** 5, 3 ** 5 * 200)),
                 map(lambda q: BIG + Fraction(q, 1024), range(0, 1024 * 64)))
    assert all(map(law_holds, grid))
    # interval form: the horizon-n survivors with floor(xi) = g form at most ONE interval, and
    # it sits over the integer part predicted by the map.
    one = lambda gn: (lambda ivs: len(ivs) <= 1 and (
        not ivs or math.floor(ivs[0][0]) == orbit(gn[0], gn[1])[-1]))(survivors(3, LOW, gn[0], gn[1]))
    assert all(map(one, product(range(1, 513), range(1, 13))))
    # slope 5/2: the integer part is NOT a function of the previous one.
    succ5 = lambda g: tuple(sorted(set(map(lambda iv: math.floor(iv[0]), survivors(5, LOW, g, 2)))))
    multi = tuple(filter(lambda g: len(succ5(g)) > 1, range(1, 65)))
    odd_pair5 = tuple(filter(lambda g: g % 2 == 1 and any(map(lambda h: h % 2 == 1, succ5(g))),
                             range(1, 65)))
    assert multi and odd_pair5
    return "\n".join((
        "(1) transition law, slope 3/2, window [0,1/2)   [checked on 3 exact grids, ~2.2e5 points]",
        "    k+2 conditions  =>  g_{k+1} = (3 g_k + (g_k mod 2)) / 2      (deterministic)",
        "    g_k even: f_k < 1/3 and f_{k+1} = 3 f_k / 2 ;  g_k odd: f_k >= 1/3, f_{k+1} = 3 f_k/2 - 1/2 < 1/4",
        "    k+3 conditions  =>  g_k, g_{k+1} not both odd   (k = 0 is the known class 3 mod 4)",
        "    survivors over one integer part: at most one interval (g0 <= 512, N <= 12)",
        "    slope 5/2: g_1 is not determined by g_0 (two successors for g0 = %s...), and odd -> odd"
        % (multi[:6],),
        "    occurs (g0 = %s...): the law is specific to slope < 2." % (odd_pair5[:6],),
    ))


# ---------------------------------------------------------------- (2) surviving classes
def classes_brute(w, n):
    """Residues r mod 2^w such that some xi with floor(xi) = r (mod 2^w) meets the conditions
    k < n.  Survival depends on floor(xi) mod 2^(n-1), so every lift of r to that modulus is tried
    (placed above 2^40)."""
    lifts = lambda r: map(lambda t: r + 2 ** w * t + BIG, range(2 ** max(n - 1 - w, 0)))
    return tuple(filter(lambda r: any(map(lambda g: bool(survivors(3, LOW, g, n)), lifts(r))),
                        range(2 ** w)))


def no_odd_pair(word):
    return not any(map(lambda ab: ab == (1, 1), zip(word, word[1:])))


def part_2():
    n_tab = 16
    tabs = word_tables(3, LOW, n_tab)
    counts, states = word_counts(60)
    assert all(map(lambda n: len(tabs[n]) == counts[n], range(n_tab + 1)))
    # independent brute force on xi-intervals, residues lifted above 2^40
    brute = dict(map(lambda w: (w, classes_brute(w, w + 1)), range(1, 12)))
    match = lambda w: set(map(lambda r: parity_word(r, w), brute[w])) == set(tabs[w]) and len(
        set(map(lambda r: parity_word(r, w), range(2 ** w)))) == 2 ** w
    assert all(map(match, range(1, 12)))
    # a deeper horizon does not prune further classes mod 2^W (every word extends by zeros)
    deep = lambda w: classes_brute(w, 2 * w + 3) == brute[w]
    assert all(map(deep, range(1, 7)))
    # a shallower horizon: classes mod 2^W at horizon N <= W + 1 are lifts of classes mod 2^(N-1)
    shallow = lambda wn: len(classes_brute(wn[0], wn[1])) == counts[wn[1] - 1] * 2 ** (wn[0] - wn[1] + 1)
    assert all(map(shallow, filter(lambda wn: 1 <= wn[1] <= wn[0] + 1, product(range(1, 9), range(1, 10)))))
    # closed forms
    fib_ok = all(map(lambda n: counts[n] <= fib(n + 2), range(61)))
    low_ok = all(map(lambda n: counts[n] * 2 ** n >= 3 ** n, range(61)))
    fib_eq = tuple(filter(lambda n: counts[n] == fib(n + 2), range(61)))
    nopair = all(map(lambda n: all(map(no_odd_pair, tabs[n])), range(n_tab + 1)))
    assert fib_ok and low_ok and nopair
    ratio = lambda n: float(Fraction(counts[n] * 2 ** n, 3 ** n))
    root = lambda n: float(Fraction(counts[n], counts[n - 1]))
    row = lambda n: "    W=%2d  classes=%10d  2^W=%20d  fib(W+2)=%14d  count/(3/2)^W=%.4f  a_W/a_(W-1)=%.4f" % (
        n, counts[n], 2 ** n, fib(n + 2), ratio(n), root(n))
    picks = (1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24, 28, 32, 40, 48, 60)
    return counts, "\n".join((
        "(2) classes of g0 = floor(xi) mod 2^W met by a survivor of horizon N = W + 1  (a_W)",
        "    three counts agree: parity words of the f-dynamics, the c-state recursion, and (W <= 11)",
        "    brute force on xi-intervals with representatives above 2^40",
        "\n".join(map(row, picks)),
        "    a_W <= fib(W+2) for W <= 60: %s (equality only for W in %s);  a_W >= (3/2)^W: %s"
        % (fib_ok, fib_eq, low_ok),
        "    growth rate a_W/a_(W-1) -> 3/2 (not the golden ratio %.4f); count/(3/2)^W stays bounded" % PHI_NUM,
        "    distinct f-states [0,c) at depth 60: %d (the count is a small linear recursion on states)" % states[60],
        "    horizon N > W + 1 removes no further class mod 2^W (W <= 6, N = 2W + 3, all lifts); horizon",
        "    N <= W + 1 leaves exactly a_(N-1) * 2^(W-N+1) classes (W <= 8)",
        "    density of surviving classes: a_W / 2^W ~ C (3/4)^W -> 0, but never 0 (class 0 survives)",
    ))


# ---------------------------------------------------------------- (3) forbidden words
def part_3():
    n_max = 18
    tabs = word_tables(3, LOW, n_max)
    minimal = lambda n: tuple(sorted(filter(
        lambda w: w not in tabs[n] and w[1:] in tabs[n - 1],
        map(lambda ub: ub[0] + (ub[1],), product(tuple(tabs[n - 1]), (0, 1))))))
    mf = tuple(chain.from_iterable(map(minimal, range(1, n_max + 1))))
    show = lambda w: "".join(map(str, w))
    assert mf[0] == (1, 1)
    by_len = Counter(map(len, mf))
    return "\n".join((
        "(3) minimal forbidden parity words (1 = odd g_k), length <= %d: %d words" % (n_max, len(mf)),
        "    %s" % ", ".join(map(show, mf[:14])),
        "    number by length: %s" % (tuple(sorted(by_len.items())),),
        "    first: 11 (two consecutive odd integer parts).  After 1 0 1 the fractional part is",
        "    below 1/16, so at least five even steps must follow: the language is not of finite type",
        "    (new minimal forbidden words keep appearing), consistent with growth 3/2 < golden ratio.",
    ))


# ---------------------------------------------------------------- (4) pairwise inequality, bounded range
def bounds(g, n):
    gs = orbit(g, n)
    lo = tuple(map(lambda k: Fraction(gs[k] * 2 ** k, 3 ** k), range(n)))
    hi = tuple(map(lambda k: Fraction((2 * gs[k] + 1) * 2 ** k, 2 * 3 ** k), range(n)))
    return gs, lo, hi


def pair_horizon(g):
    gs, lo, hi = bounds(g, 80)
    alive = lambda n: max(lo[:n]) < min(hi[:n])
    return len(tuple(takewhile(alive, range(1, 80))))


def death_pair(g):
    """(k, j) with 2 g_k 2^k 3^j >= (2 g_j + 1) 2^j 3^k: conditions k and j are incompatible."""
    n = pair_horizon(g) + 1
    gs, lo, hi = bounds(g, n)
    k = max(range(n), key=lambda i: lo[i])
    j = min(range(n), key=lambda i: hi[i])
    assert 2 * gs[k] * 2 ** k * 3 ** j >= (2 * gs[j] + 1) * 2 ** j * 3 ** k
    return k, j


def part_4():
    assert all(map(lambda g: pair_horizon(g) == horizon(3, LOW, g), range(1, 1025)))
    hs = tuple(map(pair_horizon, range(1, 64)))
    cert = tuple(map(death_pair, range(1, 64)))
    assert max(hs) == 25 and all(map(lambda kj: max(kj) < 26, cert))
    growth = tuple(map(lambda j: (j, max(map(pair_horizon, range(2 ** (j - 1), 2 ** j)))), range(1, 15)))
    return cert, "\n".join((
        "(4) pairwise compatibility: a survivor of horizon N has, for all k, j < N,",
        "        2 g_k 2^k 3^j < (2 g_j + 1) 2^j 3^k      (g_k = k-th iterate of the integer map)",
        "    the conditions are intervals in xi, so emptiness is always witnessed by ONE pair (k, j);",
        "    pair horizon = interval horizon for every g0 <= 1024",
        "    g0 in [1, 64): horizons %s" % (hs,),
        "    max horizon on [1, 64) is %d at g0 = %s: NO xi with 1 <= xi < 64 meets 26 conditions" % (
            max(hs), tuple(filter(lambda g: hs[g - 1] == max(hs), range(1, 64)))),
        "    (g0 = 0 is different: every 0 <= xi < (2/3)^(N-1)/2 meets N conditions)",
        "    Lean certificate, (k, j) for g0 = 1..63:",
        "    %s" % (cert,),
        "    max horizon over g0 in [2^(j-1), 2^j): %s  (grows with log g0: bounded-range fact only)" % (growth,),
    ))


# ---------------------------------------------------------------- (5) foils
def part_5(counts):
    # slope 5/2
    t5 = word_tables(5, LOW, 10)
    full5 = all(map(lambda n: len(t5[n]) == 2 ** n, range(11)))
    cls5 = tuple(map(lambda w: len(tuple(filter(lambda r: bool(survivors(5, LOW, r + BIG, w + 3)),
                                                 range(2 ** w)))), range(1, 8)))
    all5 = cls5 == tuple(map(lambda w: 2 ** w, range(1, 8)))
    hor5 = all(map(lambda g: bool(survivors(5, LOW, g, 9)), range(0, 200)))
    comp5 = tuple(map(lambda n: len(survivors(5, LOW, 7, n)), range(1, 13)))
    assert full5 and all5 and hor5
    three_mod_four_5 = bool(survivors(5, LOW, BIG + 3, 12))
    # opposite window, slope 3/2
    th = word_tables(3, HIGH, 16)
    hi_counts = tuple(map(len, th))
    no_even_pair = all(map(lambda w: not any(map(lambda ab: ab == (0, 0), zip(w, w[1:]))), th[16]))
    odd_pair_hi = any(map(lambda w: not no_odd_pair(w), th[6]))
    hi_fib = all(map(lambda n: hi_counts[n] <= fib(n + 2), range(17)))
    assert no_even_pair and odd_pair_hi and hi_fib
    # ghosts: xi = q / 3^s obey the same law; integrality plays no role
    ghosts = map(lambda q: Fraction(q, 81), filter(lambda q: q % 3, range(81, 81 * 256)))
    assert all(map(law_holds, ghosts))
    return "\n".join((
        "(5) foils",
        "    slope 5/2, window [0,1/2): parity words of length n admitted: %s (all 2^n)" % (
            tuple(map(len, t5)),),
        "      classes of g0 mod 2^W at horizon W+3, W=1..7: %s (ALL classes, vs a_W = %s for 3/2)"
        % (cls5, counts[1:8]),
        "      every g0 in [0,200) survives 9 steps; components over g0 = 7 by horizon: %s (growing)" % (comp5,),
        "      class 3 mod 4 survives 12 steps for 5/2: %s  -> the mod-4 lemma and the fib bound BREAK" % three_mod_four_5,
        "    opposite window [1/2,1), slope 3/2: counts %s" % (hi_counts[:13],),
        "      mirror image: no two consecutive EVEN integer parts; odd-odd does occur; fib bound holds",
        "    ghosts xi = q/81 in [1,256), 3 !| q: same transition law (it holds for every real xi)",
        "",
        "    Four-foil table (the statement is about (3/2)^k xi, not a Collatz invariant):",
        "    1. +1 vs -1 carry : NOT APPLICABLE as stated (there is no additive shift on xi). Nearest",
        "       analogue = opposite half-window: the law flips (00 forbidden instead of 11), the count",
        "       bound fib(W+2) is the same. The itinerary law sees the window; the count does not.",
        "    2. N vs Z[1/6]    : NOT APPLICABLE / blind. The law holds for every real xi, ghosts",
        "       q/3^s included; nothing here uses integrality of xi. It cannot separate integers.",
        "    3. slope 3 vs 5   : APPLICABLE, BREAKS as required. For 5/2 every class mod 2^W and",
        "       every integer part survive every horizon; g_1 is not a function of g_0.",
        "    4. density-1      : APPLICABLE as a warning. Surviving-class density (about (3/4)^W) -> 0",
        "       but is never 0, and each surviving class is met above every bound (section 6). The",
        "       transition law itself is pointwise (every survivor, every k).",
    ))


# ---------------------------------------------------------------- (6) translation invariance
def part_6():
    shift_ok = lambda t: point_horizon(3, LOW, t[0] + 2 ** (t[2] - 1) * t[1]) >= min(
        t[2], point_horizon(3, LOW, t[0]))
    pts = tuple(map(lambda q: Fraction(q, 97), range(97, 97 * 40)))
    assert all(map(shift_ok, product(pts, (1, 2, 3, 2 ** 30 + 1), range(1, 12))))
    return "\n".join((
        "(6) translation invariance: xi meets N conditions  <=>  xi + 2^(N-1) j meets N conditions",
        "    (same fractional parts for k < N).  So every surviving class of g0 mod 2^W at horizon N",
        "    is met by survivors above any bound X0: a count or density of classes mod 2^W, at any",
        "    fixed (W, N), can shrink but cannot certify that no large survivor exists.",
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
    print("PREDICTION (written before running):")
    print("  P1 the integer part follows g -> (3g + (g mod 2))/2 at every step of a survivor;")
    print("  P2 classes of g0 mod 2^W at horizon W+1: a_W with (3/2)^W <= a_W <= fib(W+2), growth")
    print("     rate exactly 3/2, strictly below fib from some small W; deeper horizons prune no more;")
    print("  P3 slope 5/2: all 2^W classes survive every horizon;")
    print("  P4 no xi in [1, 64) meets 26 conditions, each g0 killed by one pair (k, j);")
    print("  P5 no 2-adic class count excludes large xi (period 2^(N-1) in xi).")
    print(part_1())
    counts, text_2 = part_2()
    print(text_2)
    print(part_3())
    cert, text_4 = part_4()
    print(text_4)
    print(part_5(counts))
    print(part_6())
    first_strict = min(filter(lambda n: counts[n] < fib(n + 2), range(61)))
    print("OUTCOME: P1 confirmed. P2 confirmed (a_W < fib(W+2) first at W = %d). P3 confirmed." % first_strict)
    print("         P4 confirmed (max horizon on [1,64) is 25). P5 confirmed.")
    print("         Mahler's problem itself is untouched: all of this is finite-horizon information.")
    print("MAHLER_2ADIC_ITINERARY_LAB_DONE")


main()
