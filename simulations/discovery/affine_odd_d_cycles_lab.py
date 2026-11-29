#!/usr/bin/env python3
"""
Loop-free exact lab for Wall 7 (parametric affine family): odd-to-odd step

    T_{q,d}(n) = (q n + d) / 2^v,   v = v2(q n + d),   n odd, q n + d > 0

(Lean: CollatzLean/GenAffineStepOddD.lean; `genSyrStepD q dAbs minus`, where a non-positive
numerator is sent to the trap 0, exactly as truncated subtraction does in Lean).

For q = 3, d in {-7, -5, -1, 1, 5, 7, 11, 13} and q = 5, d = 1: every cycle reached from an odd
start <= 10^5, with minimum m, odd steps A, halvings S, full-map period A + S, valuation word,
D = 2^S - q^A, wordC, and the exact cycle equation  m * D = d * wordC.

Scaling fact: T_{q,d}(d n) = d T_{q,1}(n) for odd d >= 1, so cycles made of multiples of d are
d times cycles of q n + 1.  The primitive cycles (gcd(m, d) = 1) are exactly the rational q n + 1
cycles x = m / d with denominator d: Z[1/6]-style ghosts with denominator d become integer cycles
of q n + d.

PREDICTION: d = 5, 7, 11, 13 and the negative shifts carry several genuine primitive cycles, so
any Collatz cycle-exclusion argument that survives the substitution 1 -> d is wrong; the general
step laws (affine step, window transfer) are unchanged.
"""
import ast
import pathlib
from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import accumulate, chain, product, repeat, takewhile
from math import gcd

NMAX = 10 ** 5
CAP = 2 ** 80
FAMILY = ((3, -7), (3, -5), (3, -1), (3, 1), (3, 5), (3, 7), (3, 11), (3, 13), (5, 1))
ESCAPE = -1


def v2(m):
    return (m & -m).bit_length() - 1


def step(q, d, n):
    m = q * n + d
    return (m >> v2(m)) if m > 0 else 0


def word_c(q, word):
    return reduce(lambda cs, v: (q * cs[0] + 2 ** cs[1], cs[1] + v), word, (0, 0))[0]


def rotate_to_min(cyc):
    i = cyc.index(min(cyc))
    return cyc[i:] + cyc[:i]


def resolve(q, d, memo, cycles, n):
    seen = {}

    def fresh(x):
        ok = x not in memo and x not in seen and x < CAP
        return ok and (seen.setdefault(x, len(seen)), True)[1]

    path = tuple(takewhile(fresh, accumulate(repeat(0), lambda x, _: step(q, d, x), initial=n)))
    end = step(q, d, path[-1]) if path else n
    cyc = path[seen[end]:] if end in seen else ()
    label = memo[end] if end in memo else (min(cyc) if cyc else ESCAPE)
    cyc and cycles.setdefault(label, rotate_to_min(cyc))
    memo.update(zip(path, repeat(label)))
    return label


def cycle_row(q, d, cyc):
    word = tuple(map(lambda x: v2(q * x + d), cyc))
    a_cnt, s_cnt = len(word), sum(word)
    big_d = 2 ** s_cnt - q ** a_cnt
    c_val = word_c(q, word)
    assert tuple(map(lambda x: step(q, d, x), cyc)) == cyc[1:] + cyc[:1]
    assert cyc[0] * big_d == d * c_val
    return {"m": cyc[0], "A": a_cnt, "S": s_cnt, "period": a_cnt + s_cnt, "word": word,
            "D": big_d, "C": c_val, "g": gcd(cyc[0], abs(d)), "cyc": cyc}


def analyse(qd):
    q, d = qd
    memo = {0: 0}
    cycles = {}
    labels = tuple(map(lambda n: resolve(q, d, memo, cycles, n), range(1, NMAX + 1, 2)))
    basins = Counter(labels)
    rows = tuple(map(lambda m: cycle_row(q, d, cycles[m]), sorted(cycles)))
    return (qd, rows, basins)


def fmt_row(q, d, basins, r):
    return ("    min=%d A=%d S=%d period=%d D=%d wordC=%d gcd(min,d)=%d %s basin=%d  "
            "eq min*D=d*wordC: %s\n      word=%s"
            % (r["m"], r["A"], r["S"], r["period"], r["D"], r["C"], r["g"],
               "PRIMITIVE" if r["g"] == 1 else "scaled", basins[r["m"]],
               r["m"] * r["D"] == d * r["C"], r["word"]))


def print_family(res):
    (q, d), rows, basins = res
    print("  T(n) = (%d n %+d)/2^v : %d cycles; starts trapped at 0 (numerator <= 0): %d; "
          "starts exceeding 2^80 (no cycle found): %d"
          % (q, d, len(rows), basins[0], basins[ESCAPE]))
    print("\n".join(map(lambda r: fmt_row(q, d, basins, r), rows)))
    return res


def rational_cycle_ok(q, x, word):
    def one(state, v):
        y, ok = state
        num = q * y + 1
        return (num / 2 ** v, ok and v2(num.numerator) == v and num.denominator % 2 == 1)

    end, ok = reduce(one, word, (x, True))
    return ok and end == x


def correspondence_line(res_by_qd, qd, r):
    q, d = qd
    g = r["g"]
    x = Fraction(r["m"], d)
    red = (q, d // g)
    partner = tuple(filter(lambda s: s["m"] == r["m"] // g and s["word"] == r["word"],
                           res_by_qd.get(red, ((), (), ()))[1])) if red in res_by_qd else None
    assert rational_cycle_ok(q, x, r["word"])
    assert partner is None or len(partner) == 1
    assert (g == 1) == (x.denominator == abs(d))
    return ("    %dn%+d cycle min %d  <->  rational %dn+1 cycle through x = %s (denominator %d)"
            "  [%s]"
            % (q, d, r["m"], q, x, x.denominator,
               ("integer cycle (|d| = 1)" if abs(d) == 1 else
                "primitive: new integer cycle, ghost of denominator %d" % abs(d)) if g == 1 else
               "scaled: %d x the %dn%+d cycle through %d%s"
               % (g, q, d // g, r["m"] // g,
                  "" if partner is None else " (found in this lab, same word)")))


def part_correspondence(results):
    res_by_qd = dict(map(lambda res: (res[0], res), results))
    lines = chain.from_iterable(
        map(lambda res: map(lambda r: correspondence_line(res_by_qd, res[0], r), res[1]),
            results))
    print("(B) correspondence: integer cycle of q n + d through m  <->  rational q n + 1 cycle"
          " through m/d (same valuation word; verified with exact Fractions)")
    print("\n".join(lines))


def rat_step(x):
    num = 3 * x + 1
    return num / 2 ** v2(num.numerator)


def part_ghost():
    orbit = tuple(accumulate(range(8), lambda x, _: rat_step(x), initial=Fraction(-5, 7)))
    cyc57 = (Fraction(5, 7), Fraction(11, 7))
    assert rat_step(cyc57[0]) == cyc57[1] and rat_step(cyc57[1]) == cyc57[0]
    assert Fraction(5, 7) in orbit and rat_step(Fraction(-5, 7)) != Fraction(-5, 7)
    assert step(3, 7, 5) == 11 and step(3, 7, 11) == 5
    print("(C) ghost check in Q: orbit of -5/7 under x -> (3x+1)/2^v:",
          " -> ".join(map(str, orbit)))
    print("    so -5/7 is PRE-periodic; the periodic ghost is 5/7 -> 11/7 -> 5/7 (word (1, 3),"
          " D = 2^4 - 3^2 = 7, wordC = 5), which is the integer cycle 5 -> 11 -> 5 of 3n + 7")


def part_scaling():
    ds = (1, 3, 5, 7, 9, 11, 13, 15, 35)
    ns = range(1, 20001, 2)
    assert all(map(lambda dn: step(3, dn[0], dn[0] * dn[1]) == dn[0] * step(3, 1, dn[1]),
                   product(ds, ns)))
    assert all(map(lambda dn: step(5, dn[0], dn[0] * dn[1]) == dn[0] * step(5, 1, dn[1]),
                   product(ds, ns)))
    assert all(map(lambda dn: step(3, -dn[0], dn[0] * dn[1]) == dn[0] * step(3, -1, dn[1]),
                   product(ds, ns)))
    print("(D) scaling T_{q,d}(d n) = d T_{q,1}(n) (and the minus version): exact on",
          len(ds) * len(ns), "pairs each for q = 3 (both signs) and q = 5")


def part_three_k():
    def all_scaled(d):
        rows = analyse((3, d))[1]
        return (d, tuple(map(lambda r: r["m"], rows)),
                all(map(lambda r: all(map(lambda x: x % 3 == 0, r["cyc"])), rows)))

    out = tuple(map(all_scaled, (3, 9, 15)))
    assert all(map(lambda o: o[2], out))
    print("(E) d = 3k: T_{3,3k}(n) = oddpart(3 (n + k)) is always a multiple of 3, so every cycle"
          " is 3 x a cycle of 3n + k and no cycle is coprime to d;")
    print("    (d, cycle minima):", tuple(map(lambda o: o[:2], out)))


def part_laws():
    ds = tuple(range(1, 60, 2))
    ns = range(1, 4001)

    def drop_ok(d):
        return all(map(lambda n: step(3, d, n) < n,
                       filter(lambda n: n % 4 == 1 and n > d, ns)))

    def shield_ok(d):
        return not any(map(lambda nb: 3 * nb[0] + d == 2 * (2 ** nb[1] - 1),
                           product(range(1, 4001, 2), range(1, 16))))

    drops = tuple(filter(drop_ok, ds))
    shields = tuple(filter(shield_ok, ds))
    assert drops == tuple(filter(lambda d: d % 4 == 1, ds))
    assert shields == tuple(filter(lambda d: d % 3 == 1, ds))
    both = tuple(filter(lambda d: d in shields, drops))
    big = (2 ** 30 - 7) // 3
    assert 3 * big + 5 == 2 * (2 ** 29 - 1) and big % 2 == 1 and big > 2 ** 27
    assert step(3, 5, 2 ** 27 + 1) == 3 * 2 ** 24 + 1 and v2(3 * (2 ** 27 + 1) + 5) == 3
    print("(F) discriminating fields of OverflowLaws on 3n + d (d odd, 1 <= d < 60):")
    print("    mod4_drop (n = 1 mod 4, n > d drops) holds exactly for d = 1 mod 4:", drops)
    print("    mersenne_shield (3n + d != 2 (2^B - 1)) holds exactly for d = 1 mod 3:", shields)
    print("    both hold for:", both, " (d = 1 mod 12); 3n + 13 has many"
          " primitive cycles, so Object #1 does not separate d = 13 from d = 1")
    print("    d = 5 shield break above 2^27: n =", big, " 3n + 5 = 2 (2^29 - 1)")
    print("    non-vacuity above 2^27: T_{3,5}(2^27 + 1) =", step(3, 5, 2 ** 27 + 1), " v = 3")


def part_density(results):
    def mean_line(res):
        q, d = res[0]
        vals = tuple(map(lambda n: v2(q * n + d),
                         filter(lambda n: q * n + d > 0, range(1, NMAX + 1, 2))))
        return "    q=%d d=%+d: mean v2 = %d/%d (x1000: %d); primitive cycles: %d" % (
            q, d, sum(vals), len(vals), 1000 * sum(vals) // len(vals),
            len(tuple(filter(lambda r: r["g"] == 1, res[1]))))

    print("(G) density line: mean halving exponent over odd starts <= 10^5 is 2 for every d"
          " (drift 3/4 for q = 3 whatever d is), yet the cycle sets differ:")
    print("\n".join(map(mean_line, results)))


def lean_chain(q, d, m):
    orbit = tuple(takewhile(lambda x: x != m,
                            accumulate(repeat(0), lambda x, _: step(q, d, x),
                                       initial=step(q, d, m))))
    full = (m,) + orbit
    nxt = orbit + (m,)
    return "[" + ", ".join(map(lambda xt: "(%d, %d)" % (v2(q * xt[0] + d), xt[1]),
                               zip(full, nxt))) + "]"


def part_lean_data():
    targets = ((3, 5, 19), (3, 5, 23), (3, 5, 187), (3, 5, 347), (3, 7, 5), (3, -1, 5),
               (3, -1, 17), (5, 1, 13), (3, 13, 131))
    print("(H) Lean chain certificates [(v, next)] for chainOK:")
    print("\n".join(map(lambda t: "    q=%d d=%+d start %d: %s" % (t + (lean_chain(*t),)),
                        targets)))


def part_foils(results):
    by = dict(map(lambda res: (res[0], tuple(map(lambda r: r["m"], res[1]))), results))
    prim = dict(map(lambda res: (res[0], tuple(map(lambda r: r["m"],
                                                   filter(lambda r: r["g"] == 1, res[1])))),
                    results))
    assert by[(3, -1)] == (1, 5, 17) and by[(3, 1)] == (1,)
    assert 13 in by[(5, 1)] and 17 in by[(5, 1)]
    assert set((19, 23, 187, 347)) <= set(prim[(3, 5)]) and 5 in prim[(3, 7)]
    print("(I) four-foil table inside the family (q, d):")
    print("    1. +1 vs -1     : (3, -1) cycle minima", by[(3, -1)], " vs (3, +1)", by[(3, 1)])
    print("    2. N vs ghosts  : (3, 5) primitive minima", prim[(3, 5)], "= rational cycles m/5;"
          " (3, 7) primitive", prim[(3, 7)], "= m/7 (5/7 ghost)")
    print("    3. slope q = 5  : (5, 1) cycle minima", by[(5, 1)],
          " plus starts escaping past 2^80 (see (A))")
    print("    4. density-1    : mean v2 = 2 for every d (part G); cycle sets are not a.e. data")
    return prim


def ast_gate():
    tree = ast.parse(pathlib.Path(__file__).read_text())
    bad = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While, ast.ListComp,
                                                ast.SetComp, ast.DictComp, ast.GeneratorExp)),
                       ast.walk(tree)))
    assert not bad
    return "AST gate: no for/while/comprehension nodes"


def main():
    print(ast_gate())
    print("PREDICTION: several primitive cycles for d = 5, 7, 11, 13 (and negative d); only the"
          " trivial cycle for (3, 1); general step laws unchanged; scaling exact")
    print("(A) cycles reached from odd starts <=", NMAX)
    results = tuple(map(lambda qd: print_family(analyse(qd)), FAMILY))
    part_correspondence(results)
    part_ghost()
    part_scaling()
    part_three_k()
    part_laws()
    part_density(results)
    part_lean_data()
    prim = part_foils(results)
    counts = tuple(map(lambda qd: (qd[1], len(prim[qd])), filter(lambda qd: qd[0] == 3, FAMILY)))
    multi = tuple(map(lambda c: c[0], filter(lambda c: abs(c[0]) > 1 and c[1] >= 2, counts)))
    assert dict(counts) == {-7: 0, -5: 0, -1: 3, 1: 1, 5: 5, 7: 1, 11: 2, 13: 9}
    print("OUTCOME: (d, number of primitive cycles of 3n + d):", counts)
    print("    several primitive cycles for d in", multi, ": prediction CONFIRMED for d = 5, 11, 13;")
    print("    REFINED for d = 7 (exactly one primitive cycle, through 5) and for d = -5, -7 (no"
          " primitive cycle in N: every start coprime to d reaches a non-positive numerator)")
    print("AFFINE_ODD_D_CYCLES_LAB_DONE")


main()
