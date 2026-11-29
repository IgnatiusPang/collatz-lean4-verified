"""Phase 71 lab (Wall 6): how many classes of floor(xi) mod 2^W survive Mahler's window.

Setting.  xi meets the first W + 1 conditions frac((3/2)^k xi) < 1/2 (k <= W).  Write
g_k = floor((3/2)^k xi), f_k = frac((3/2)^k xi).  Phase 70 proved g_{k+1} = (3 g_k + g_k mod 2)/2
and bounded the number of surviving classes of g_0 mod 2^W by fib(W + 2).

This lab tests a sharper count.  For a fixed parity word e_0 .. e_{k-1} the reachable values of
f_k form an interval [0, c).  The cap c moves by

    even letter:  c -> min(3c/2, 1/2)          (always allowed)
    odd letter:   c -> (3c - 1)/2              (allowed only when c > 1/3)

starting from c = 1/2.  The surviving words of length W are the depth-W nodes of this tree.

Claims tested (all exact, fractions.Fraction):
  (1) conservation: the caps at depth W sum to (1/2)(3/2)^W;
  (2) F_W := #{caps equal to 1/2} <= (3/2)^W, and N_W = sum_{k <= W} F_k;
  (3) linear potential: N_W(c) <= 1 + 6c((3/2)^W - 1) for every start cap 0 <= c <= 1/2,
      hence N_W <= 3 (3/2)^W - 2;
  (4) the tree count equals the number of classes mod 2^W met by survivors, computed
      independently from exact survivor intervals in xi;
  (5) foil: for slope 5/2 every class survives (2^W), which breaks the bound from W = 4;
  (6) is a smaller leading constant available at no extra proof cost?

Scope: a count of classes at a finite horizon.  By the Phase 70 barrier (B-41) such a count
cannot show that large survivors are absent; it gives a density bound only.

Loop-free; an AST gate runs first.
"""
import ast
import math
import pathlib
from fractions import Fraction
from functools import reduce
from itertools import accumulate, chain, product

HALF = Fraction(1, 2)
THIRD = Fraction(1, 3)
W_MAX = 22
W_CROSS = 11


# ---------------------------------------------------------------- the cap tree
def children(c):
    even = (min(3 * c / 2, HALF),)
    return even + (((3 * c - 1) / 2,) if c > THIRD else ())


def next_level(level):
    return tuple(chain.from_iterable(map(children, level)))


def levels(c0, w_max):
    return tuple(accumulate(range(w_max), lambda lv, _: next_level(lv), initial=(c0,)))


def full_count(level):
    return len(tuple(filter(lambda c: c == HALF, level)))


def potential(c, w):
    return 1 + 6 * c * (Fraction(3, 2) ** w - 1)


# ---------------------------------------------------------------- independent count from xi
def pieces(p, iv):
    """Images of the interval iv under y -> (p/2) y, cut to [m, m + 1/2), m integer."""
    lo, hi = iv[0] * p / 2, iv[1] * p / 2
    cut = map(lambda m: (max(lo, Fraction(m)), min(hi, m + HALF)),
              range(math.floor(lo) - 1, math.ceil(hi) + 1))
    return tuple(filter(lambda c: c[0] < c[1], cut))


def survives(p, g0, horizon):
    """Is there xi with floor(xi) = g0 meeting the first `horizon` conditions for slope p/2?"""
    start = ((Fraction(g0), g0 + HALF),)
    step = lambda ivs, _: tuple(chain.from_iterable(map(lambda iv: pieces(p, iv), ivs)))
    return bool(reduce(step, range(horizon - 1), start))


def class_count(p, w):
    """Classes g0 mod 2^w met at horizon w + 1 (the horizon-(w+1) condition has period 2^w)."""
    return len(tuple(filter(lambda g: survives(p, g, w + 1), range(2 ** w))))


# ---------------------------------------------------------------- sections
def section_tree():
    lv = levels(HALF, W_MAX)
    n = tuple(map(len, lv))
    f = tuple(map(full_count, lv))
    sums = tuple(map(sum, lv))
    ws = range(W_MAX + 1)
    conserved = all(map(lambda w: sums[w] == HALF * Fraction(3, 2) ** w, ws))
    f_bound = all(map(lambda w: f[w] * 2 ** w <= 3 ** w, ws))
    telescope = all(map(lambda w: n[w] == sum(f[: w + 1]), ws))
    main = all(map(lambda w: n[w] * 2 ** w + 2 ** (w + 1) <= 3 ** (w + 1), ws))
    ratio = tuple(map(lambda w: float(n[w] / Fraction(3, 2) ** w), ws))
    print("(1)-(2) cap tree from c = 1/2, W = 0 ..", W_MAX)
    print("   N_W  :", n[:16], "...", n[-1])
    print("   F_W  :", f[:16], "...", f[-1])
    print("   caps sum to (1/2)(3/2)^W at every depth      :", conserved)
    print("   F_W <= (3/2)^W at every depth               :", f_bound)
    print("   N_W = F_0 + ... + F_W at every depth        :", telescope)
    print("   N_W 2^W + 2^(W+1) <= 3^(W+1) at every depth :", main)
    print("   N_W / (3/2)^W at W = 4, 8, 12, 16, 20, 22   :",
          tuple(map(lambda w: round(ratio[w], 4), (4, 8, 12, 16, 20, 22))))
    return conserved and f_bound and telescope and main, n


def section_potential():
    grid = tuple(map(lambda k: Fraction(k, 240), range(0, 121)))
    depth = 14
    ok = all(map(lambda c: all(map(lambda wl: len(wl[1]) <= potential(c, wl[0]),
                                   enumerate(levels(c, depth)))), grid))
    slack = tuple(map(lambda w: float(potential(HALF, w) - len(levels(HALF, w)[-1])), (0, 1, 2, 3)))
    print("(3) N_W(c) <= 1 + 6c((3/2)^W - 1), c = k/240 (k = 0..120), W <= 14 :", ok)
    print("   slack at c = 1/2, W = 0..3 :", slack, "(0 at W = 0: the bound is tight there)")
    return ok


def section_cross(n):
    ws = range(W_CROSS + 1)
    brute = tuple(map(lambda w: class_count(3, w), ws))
    ok = brute == n[: W_CROSS + 1]
    print("(4) classes mod 2^W met at horizon W + 1, from exact xi-intervals, W <= %d" % W_CROSS)
    print("   brute :", brute)
    print("   equals the tree count :", ok)
    return ok


def section_foil():
    ws = range(7)
    five = tuple(map(lambda w: class_count(5, w), ws))
    all_classes = five == tuple(map(lambda w: 2 ** w, ws))
    first_break = next(filter(lambda w: 2 ** w * 2 ** w + 2 ** (w + 1) > 3 ** (w + 1), range(40)))
    print("(5) slope 5/2 foil: classes met at horizon W + 1, W <= 6 :", five)
    print("   every class survives (2^W)                            :", all_classes)
    print("   bound 3(3/2)^W - 2 first broken by 2^W at W =", first_break,
          "(16 > %s)" % float(3 * Fraction(3, 2) ** 4 - 2))
    return all_classes and first_break == 4


def section_constant(n):
    best = max(map(lambda w: n[w] / Fraction(3, 2) ** w, range(W_MAX + 1)))
    late = n[W_MAX] / Fraction(3, 2) ** W_MAX
    print("(6) leading constant: sup_W N_W/(3/2)^W over W <= %d is %.4f (at small W);" %
          (W_MAX, float(best)))
    print("   at W = %d it is %.4f.  A constant below 3 needs the density of full caps," %
          (W_MAX, float(late)))
    print("   which the one-line potential does not see; 3(3/2)^W - 2 is kept.")
    return True


def foil_table():
    rows = (
        ("3n - 1 / opposite window", "n/a to the count: by x -> x + 1/2-type shifts the window "
         "[1/2, 1) has its own tree; not claimed"),
        ("Z[1/6] ghost", "the bound counts integer parts of rational or real xi alike; "
         "no integrality is used"),
        ("5n + 1 / slope 5/2", "BREAKS: all 2^W classes survive, bound false from W = 4"),
        ("density-1 blindness", "the result IS a density statement; it excludes no single xi "
         "(barrier B-41)"),
    )
    print("four-foil table")
    tuple(map(lambda r: print("   %-26s %s" % r), rows))


def ast_gate():
    tree = ast.parse(pathlib.Path(__file__).read_text())
    bad = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While, ast.ListComp,
                                                ast.SetComp, ast.DictComp, ast.GeneratorExp)),
                       ast.walk(tree)))
    assert not bad, bad
    return "AST gate: no for/while/comprehension nodes"


def main():
    print(ast_gate())
    print("PREDICTION: surviving classes mod 2^W number at most 3(3/2)^W - 2 (true growth about "
          "1.55 (3/2)^W); slope 5/2 breaks it.")
    ok_tree, n = section_tree()
    ok_pot = section_potential()
    ok_cross = section_cross(n)
    ok_foil = section_foil()
    section_constant(n)
    foil_table()
    ok = ok_tree and ok_pot and ok_cross and ok_foil
    print("OUTCOME:", "prediction confirmed" if ok else "PREDICTION FAILED")
    assert ok
    print("MAHLER_32_COUNT_LAB_PASSED")


if __name__ == "__main__":
    main()
