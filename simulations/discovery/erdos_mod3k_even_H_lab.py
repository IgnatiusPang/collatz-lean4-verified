"""Wall 1 lab: fixed-depth mod 3^k analysis of Erdos's "2^H has a digit 2 in base 3" problem.

Question (double-sided).
  Side A: does some fixed depth k (the tree of residues 2^H mod 3^k whose low k trits all lie in
          {0, 1}), restricted to even H and coupled with window invariants, kill every class?
  Side B: or do exactly 2^(k-1) classes of H mod 2 * 3^(k-1) survive at every depth k, each with
          arbitrarily large H, so that no fixed-depth trit automaton decides the problem?

Prediction: Side B (2 is a primitive root mod 3^k, so H -> 2^H mod 3^k is a bijection from
Z/(2 * 3^(k-1)) onto the units; the units with all k trits in {0, 1} are those with lowest trit 1
and the remaining k - 1 trits free).

Parts:
(a) survivor counts for k = 1..12, even/odd split, comparison with 2^(k-1);
(b) branching structure (children per survivor) and descendants of every class down to depth 12;
(c) representatives (smallest and a large one) per class at small k, and the pure-period family
    H = 2 * 3^(k-1) * m with 2^H = 1 mod 3^k;
(d) window invariants (digit sum, digit-2 count, doubling carries of the low-k window) are
    constant on a class, so coupling them to the residue kills nothing;
(e) truth versus model for H <= 5000: full expansions without a digit 2 versus the fixed-depth
    count, and the position of the first digit 2;
(f) four-foil table and density line.

Exact integer arithmetic only; no loops or comprehensions (self-AST-gated).
"""
import ast
import pathlib
from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import accumulate, chain, count, islice, takewhile

K_MAX = 12
H_MAX = 5000
BIG = 10 ** 9


def period(k):
    """Order of 2 modulo 3^k (k >= 1): 2 * 3^(k-1)."""
    return 2 * 3 ** (k - 1)


def trit(n, i):
    return (n // 3 ** i) % 3


def low_trits(n, k):
    return tuple(map(lambda i: trit(n, i), range(k)))


def window_ok(h, k):
    return 2 not in low_trits(pow(2, h, 3 ** k), k)


def lift(level, _):
    """(k, survivors mod period(k)) -> (k + 1, survivors mod period(k + 1), children histogram)."""
    k, surv = level[0], level[1]
    cands = chain.from_iterable(map(lambda h: map(lambda j: h + j * period(k), range(3)), surv))
    kids = tuple(sorted(filter(lambda h: trit(pow(2, h, 3 ** (k + 1)), k) != 2, cands)))
    per_parent = Counter(map(lambda h: h % period(k), kids))
    hist = Counter(map(lambda h: per_parent.get(h, 0), surv))
    return (k + 1, kids, tuple(sorted(hist.items())))


def levels():
    base = (1, tuple(filter(lambda h: window_ok(h, 1), range(period(1)))), ())
    return tuple(accumulate(range(K_MAX - 1), lift, initial=base))


def brute_survivors(k):
    return tuple(filter(lambda h: window_ok(h, k), range(period(k))))


def part_a(lv):
    def row(level):
        k, surv = level[0], level[1]
        ev = len(tuple(filter(lambda h: h % 2 == 0, surv)))
        od = len(surv) - ev
        dens = Fraction(len(surv), period(k))
        assert len(surv) == 2 ** (k - 1) and od == 0
        assert dens == Fraction(1, 2) * Fraction(2, 3) ** (k - 1)
        return (f"  k={k:2d}  period={period(k):6d}  survivors={len(surv):5d}  even={ev:5d}"
                f"  odd={od}  2^(k-1)={2 ** (k - 1):5d}  density={dens}")

    brute_ok = all(map(lambda level: level[1] == brute_survivors(level[0]),
                       filter(lambda level: level[0] <= 8, lv)))
    assert brute_ok
    return "\n".join(chain(
        ("(a) survivors H mod 2*3^(k-1) whose low k trits of 2^H avoid the digit 2",),
        map(row, lv),
        (f"  lifted tree equals brute-force enumeration for k <= 8: {brute_ok}",
         "  every survivor is an even H (odd H has lowest trit 2); the even-H count is the full",
         "  2^(k-1), not half of it.")))


def part_b(lv):
    def row(level):
        return f"  depth {level[0] - 1:2d} -> {level[0]:2d}: children histogram {dict(level[2])}"

    def descendants(level):
        k, surv = level[0], level[1]
        deep = Counter(map(lambda h: h % period(k), lv[-1][1]))
        vals = set(map(lambda h: deep.get(h, 0), surv))
        assert vals == {2 ** (K_MAX - k)}
        return f"  depth {k:2d}: every class has {sorted(vals)} descendants at depth {K_MAX}"

    hists = tuple(map(lambda level: dict(level[2]), lv[1:]))
    assert all(map(lambda h: set(h.keys()) == {2}, hists))
    return "\n".join(chain(
        ("(b) branching: children per survivor (possible values 0, 1, 2, 3)",),
        map(row, lv[1:]),
        ("  every survivor has exactly 2 children at every depth: no class ever dies.",),
        map(descendants, lv[:6])))


def part_c(lv):
    def rep(k, h):
        big = h + period(k) * BIG
        assert window_ok(big, k) and big % 2 == 0
        return f"{h}|{big}:{''.join(map(str, low_trits(pow(2, big, 3 ** k), k)))}"

    def row(level):
        k = level[0]
        return f"  k={k}: " + "  ".join(map(lambda h: rep(k, h), level[1]))

    def pure(k):
        return all(map(lambda m: pow(2, period(k) * m, 3 ** k) == 1, range(1, 6)))

    pure_ok = all(map(pure, range(1, K_MAX + 1)))
    homes = tuple(map(lambda k: tuple(map(lambda h: h % period(k) in lv[k - 1][1], (0, 2, 8))),
                      range(1, K_MAX + 1)))
    assert pure_ok and all(map(all, homes))
    return "\n".join(chain(
        ("(c) representatives  smallest|large:low-k trits (LSB first) of the large one",),
        map(row, lv[:4]),
        (f"  2^(2*3^(k-1)*m) = 1 mod 3^k for k <= {K_MAX}, m <= 5: {pure_ok}",
         f"  classes of H = 0, 2, 8 survive at every depth k <= {K_MAX}: {all(map(all, homes))}")))


def double_carries(ds):
    """Number of carries when doubling a base-3 window given LSB-first."""
    return reduce(lambda acc, d: (acc[0] + (2 * d + acc[1]) // 3, (2 * d + acc[1]) // 3),
                  ds, (0, 0))[0]


def part_d(lv):
    def invariants(k, h):
        ds = low_trits(pow(2, h, 3 ** k), k)
        return (sum(ds), ds.count(2), double_carries(ds), ds[0])

    def class_ok(k, h):
        reps = tuple(map(lambda m: invariants(k, h + m * period(k)), (0, 1, 7, BIG)))
        return len(set(reps)) == 1 and reps[0][1] == 0 and reps[0][2] == 0 and reps[0][3] == 1

    ok = all(map(lambda level: all(map(lambda h: class_ok(level[0], h), level[1])), lv[:9]))
    assert ok
    return "\n".join((
        "(d) coupling with window invariants (k <= 9, representatives m = 0, 1, 7, 10^9)",
        f"  digit sum, digit-2 count, doubling (Kummer) carries, lowest trit constant per class: {ok}",
        "  on every survivor: digit-2 count 0, doubling carries 0, lowest trit 1 = (-1)^H (the",
        "  X = -1 south-boundary datum), so these invariants prune no surviving class.",
        "  Scope: only invariants that are functions of 2^H mod 3^k were tested; the full-grid",
        "  R / D Stokes moments depend on all trits and are not window invariants."))


def trit_stream(n):
    states = accumulate(count(), lambda s, _: divmod(s[0], 3) if s[0] else None, initial=(n, 0))
    return map(lambda s: s[1], islice(takewhile(lambda s: s is not None, states), 1, None))


def first_two(n):
    """Position of the lowest digit 2 of n in base 3, or None."""
    return next(map(lambda t: t[0], filter(lambda t: t[1] == 2, enumerate(trit_stream(n)))), None)


def part_e():
    deaths = tuple(map(lambda h: first_two(2 ** h), range(H_MAX + 1)))
    free = tuple(filter(lambda h: deaths[h] is None, range(H_MAX + 1)))
    even = tuple(filter(lambda h: h % 2 == 0, range(H_MAX + 1)))
    finite = tuple(filter(lambda h: deaths[h] is not None, even))
    worst = max(finite, key=lambda h: deaths[h])
    assert free == (0, 2, 8)

    def model(k):
        return len(tuple(filter(lambda h: deaths[h] is None or deaths[h] >= k, range(H_MAX + 1))))

    def row(k):
        expect = Fraction(H_MAX + 1, 2) * Fraction(2, 3) ** (k - 1)
        return (f"  k={k:2d}  model count={model(k):5d}  (H_MAX+1)/2*(2/3)^(k-1)={float(expect):9.2f}"
                f"  truth=3")

    assert all(map(lambda k: model(k) > len(free), range(1, K_MAX + 1)))
    return "\n".join(chain(
        (f"(e) H <= {H_MAX}: full base-3 expansion of 2^H without digit 2: {free}",
         "  fixed-depth model (H with low k trits digit-2-free) versus truth:"),
        map(row, range(1, K_MAX + 1)),
        (f"  deepest first digit 2 among even H <= {H_MAX}: H={worst} at trit {deaths[worst]}",
         f"  example H=6: trits LSB-first {low_trits(64, 4)}: low 3 clean, digit 2 at position 3",
         "  the model overcounts at every depth: it never sees the top (archimedean) trits.")))


def base4_digits(n):
    return tuple(map(lambda i: (n // 4 ** i) % 4, range(max(1, (n.bit_length() + 1) // 2))))


def part_f():
    foil = all(map(lambda j: set(base4_digits(4 ** j)) <= {0, 1}, range(0, 200)))
    window = all(map(lambda k: all(map(lambda h: pow(2, h, 4 ** k) == 0,
                                       range(2 * k, 2 * k + 20, 2))), range(1, 13)))
    assert foil and window
    return "\n".join((
        "(f) four-foil table",
        f"  (2, 4) base foil : every 4^j = 2^(2j), j < 200, has base-4 digits in {{0,1}}: {foil};",
        "                     the analogue of Erdos's statement is false there, so a proof must",
        f"                     break on (2, 4); low-k base-4 window of 2^H is 0 for H >= 2k: {window}",
        "                     (the fixed-depth window is equally uninformative in both bases).",
        "  +1 vs -1 carry   : not applicable (no +1 term; pure powers 2^H).",
        "  N vs Z[1/6] ghost: not applicable (no orbit, no rational cycle; 2^H is in N).",
        "  3n+1 vs 5n+1     : not applicable (no multiplier map); (2, 4) plays the slope role.",
        "  density          : survivor density (1/2)(2/3)^(k-1) -> 0 does not give emptiness;",
        "                     at every k the survivor set is infinite (2^(k-1) full classes)."))


def ast_gate():
    tree = ast.parse(pathlib.Path(__file__).read_text())
    bad = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While, ast.ListComp,
                                                ast.SetComp, ast.DictComp, ast.GeneratorExp)),
                       ast.walk(tree)))
    assert not bad
    return "AST gate: no for/while/comprehension nodes"


def main():
    print(ast_gate())
    print("PREDICTION: Side B. Exactly 2^(k-1) classes mod 2*3^(k-1) survive at every depth,")
    print("            each survivor has exactly 2 children, no class dies; truth for H <= 5000")
    print("            is {0, 2, 8} while the fixed-depth model keeps infinitely many H.")
    lv = levels()
    print(part_a(lv))
    print(part_b(lv))
    print(part_c(lv))
    print(part_d(lv))
    print(part_e())
    print(part_f())
    print("OUTCOME: Side B confirmed for k <= 12 (all assertions passed). Correction to the")
    print("         prediction: all 2^(k-1) survivors are even H, not about half of them.")
    print("ERDOS_MOD3K_EVEN_H_LAB_DONE")


main()
