#!/usr/bin/env python3
"""
Loop-free exact lab for Wall 5 (Senge-Straus / Stewart), case (2, 2): integers n with binary
popcount <= 2 and base-3 digit sum <= 2 (Lean: SengeStrausTwoTwo.lean).

    n in {2^a, 2^a + 2^b (a > b)}  intersect  {3^c, 2*3^c, 3^c + 3^e (c > e)}.

Prediction: finitely many, all small.
Mechanism for the main shape 2^a + 2^b = 3^c + 3^e (a > b, c > e), with k = a - b, m = c - e:
    (M1) 2^b | 3^m + 1 and v2(3^m + 1) <= 2, so b <= 2;
    (M2) 3^e | 2^k + 1 and v3(2^k + 1) <= 1 + v3(k), so 3^e <= 3 k;
    (M3) the kappa = 14 gap bound  k <= log2(3^e) + 14 log2(a) + 320475  then caps k, hence a.
Foil: bases (2, 4); 4^k is a single digit in both bases for every k, so the analogous set is
infinite.  The other three repository foils (+1 vs -1 carry, N vs Z[1/6] ghost cycles, density-1
blindness) concern Collatz dynamics and do not apply: this is a static digit statement.
"""
import ast
import pathlib
import sys
from itertools import combinations, product

EMAX = 400
KMAX = 2000
GAP_CONST = 320475
A_BOUND = 320764
GAP_CONST_TIGHT = 202   # Phase 69A: K = 15 * 10^55 <= 2^187, so 187 + 1 + 14
A_BOUND_TIGHT = 326
C_BOUND_TIGHT = 207     # 3^c < 2^327 forces c < 207

sys.setrecursionlimit(100000)


def log2floor(n):
    return n.bit_length() - 1


def vp(p, n):
    return 0 if n % p else 1 + vp(p, n // p)


def digit_sum(base, n):
    return 0 if n == 0 else n % base + digit_sum(base, n // base)


def binary_forms():
    singles = map(lambda a: (2 ** a, ("2^a", a)), range(EMAX + 1))
    pairs = map(lambda ba: (2 ** ba[1] + 2 ** ba[0], ("2^a+2^b", ba[1], ba[0])),
                combinations(range(EMAX + 1), 2))
    return dict(tuple(singles) + tuple(pairs))


def ternary_forms():
    singles = map(lambda c: (3 ** c, ("3^c", c)), range(EMAX + 1))
    doubles = map(lambda c: (2 * 3 ** c, ("2*3^c", c)), range(EMAX + 1))
    pairs = map(lambda ec: (3 ** ec[1] + 3 ** ec[0], ("3^c+3^e", ec[1], ec[0])),
                combinations(range(EMAX + 1), 2))
    return dict(tuple(singles) + tuple(doubles) + tuple(pairs))


def part_a():
    bin_f = binary_forms()
    ter_f = ternary_forms()
    common = tuple(sorted(set(bin_f) & set(ter_f)))
    rows = tuple(map(lambda n: (n, bin_f[n], ter_f[n]), common))
    assert all(map(lambda n: n.bit_count() <= 2 and digit_sum(3, n) <= 2, common))
    print("(a) n with popcount <= 2 and base-3 digit sum <= 2, all exponents <=", EMAX)
    print("    binary forms:", len(bin_f), " ternary forms:", len(ter_f),
          " common:", len(common))
    print("    n:", common)
    print("    (n, binary form, ternary form):")
    print("\n".join(map(lambda r: "      " + str(r), rows)))
    return rows


def part_b(rows):
    main = tuple(filter(lambda r: r[1][0] == "2^a+2^b" and r[2][0] == "3^c+3^e", rows))
    quads = tuple(map(lambda r: (r[1][1], r[1][2], r[2][1], r[2][2]), main))
    assert all(map(lambda q: 2 ** q[0] + 2 ** q[1] == 3 ** q[2] + 3 ** q[3], quads))
    assert all(map(lambda q: q[1] <= 2, quads))
    assert all(map(lambda q: 3 ** q[3] <= 3 * (q[0] - q[1]), quads))
    assert all(map(lambda q: q[0] - q[1] <= log2floor(3 ** q[3]) + 14 * log2floor(q[0])
                   + GAP_CONST, quads))
    assert all(map(lambda q: q[0] <= A_BOUND, quads))
    print("(b) main shape 2^a + 2^b = 3^c + 3^e, (a, b, c, e):", quads)
    print("    all have b <= 2, 3^e <= 3 (a - b), a <= Lean bound", A_BOUND)
    return quads


def part_c():
    ks = range(1, KMAX + 1)
    v2_tab = tuple(map(lambda k: vp(2, 3 ** k + 1), ks))
    v3_tab = tuple(map(lambda k: vp(3, 2 ** k + 1), ks))
    assert all(map(lambda kv: kv[1] == (2 if kv[0] % 2 else 1), zip(ks, v2_tab)))
    assert all(map(lambda kv: kv[1] == ((1 + vp(3, kv[0])) if kv[0] % 2 else 0),
                   zip(ks, v3_tab)))
    assert all(map(lambda kv: 3 ** kv[1] <= 3 * kv[0], zip(ks, v3_tab)))
    top3 = max(zip(v3_tab, ks))
    print("(c) valuations for 1 <= k <=", KMAX)
    print("    max v2(3^k + 1) =", max(v2_tab), " (2 for odd k, 1 for even k)")
    print("    max v3(2^k + 1) =", top3[0], "at k =", top3[1],
          " (1 + v3(k) for odd k, 0 for even k); 3^v3 <= 3k always")
    return max(v2_tab), top3


def bound_fails(k):
    return k > log2floor(3 * k) + 14 * log2floor(k + 2) + GAP_CONST


def part_d():
    # (M3): k <= log2(3k) + 14 log2(k + 2) + 320475 forces k <= 320762, so a <= k + 2.
    assert not bound_fails(A_BOUND - 2 - 16)
    assert all(map(bound_fails, range(A_BOUND - 2 + 1, A_BOUND + 5000)))
    assert all(map(lambda t: 15 * t + GAP_CONST + 4 < 2 ** t, range(20, 400)))
    print("(d) gap inequality k <= log2(3k) + 14 log2(k+2) +", GAP_CONST,
          "fails for every sampled k >", A_BOUND - 2, "; Lean bound a <=", A_BOUND)


def part_e():
    ks = (1, 10, 100, 1000, 10000)
    rows = tuple(map(lambda k: (k, (4 ** k).bit_count(), digit_sum(4, 4 ** k)), ks))
    assert all(map(lambda r: r[1] == 1 and r[2] == 1, rows))
    small = tuple(filter(lambda n: n.bit_count() <= 2 and digit_sum(4, n) <= 2,
                         range(1, 4 ** 8)))
    print("(e) (2,4) foil rows (k, popcount 4^k, base-4 digit sum 4^k):", rows)
    print("    count of n < 4^8 with popcount <= 2 and base-4 digit sum <= 2:", len(small),
          " (grows without bound; contrast with part (a))")
    print("    other three foils (+1/-1 carry, Z[1/6] ghost cycles, density-1 blindness):"
          " not applicable, no dynamics in this statement")
    return rows


def residual_hits(ceb):
    c, e, b = ceb
    m = 3 ** c + 3 ** e - 2 ** b
    return 1 <= e and e + 2 <= c and 1 <= b and m > 0 and m & (m - 1) == 0


def part_f(rows):
    # Phase 69A: the tight gap constant gives a <= 326, inside the exhaustive range of part (a),
    # so the ten values are the complete list.  Mirror of the Lean checker `residualCheck 207`.
    assert EMAX >= A_BOUND_TIGHT and EMAX >= C_BOUND_TIGHT
    assert 15 * 10 ** 55 <= 2 ** 187
    assert all(map(lambda t: 15 * t + GAP_CONST_TIGHT + 4 < 2 ** t, range(9, 400)))
    assert 15 * 8 + GAP_CONST_TIGHT + 4 == A_BOUND_TIGHT
    assert 2 * 2 ** A_BOUND_TIGHT < 3 ** C_BOUND_TIGHT and 3 * A_BOUND_TIGHT < 3 ** 7
    hits = tuple(filter(residual_hits, product(range(C_BOUND_TIGHT), range(7), range(3))))
    assert hits == ()
    assert tuple(map(lambda r: r[0], rows)) == (1, 2, 3, 4, 6, 9, 10, 12, 18, 36)
    print("(f) tight bound a <=", A_BOUND_TIGHT, "<= EMAX: part (a) is exhaustive;",
          "residual shape (e >= 1, c >= e + 2) hits for c <", C_BOUND_TIGHT, ":", hits)


def ast_gate():
    tree = ast.parse(pathlib.Path(__file__).read_text())
    bad = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While, ast.ListComp,
                                                ast.SetComp, ast.DictComp, ast.GeneratorExp)),
                       ast.walk(tree)))
    assert not bad
    return "AST gate: no for/while/comprehension nodes"


def main():
    print(ast_gate())
    print("PREDICTION: finitely many n, all small; b <= 2 and 3^e <= 3 (a - b) on the main shape")
    rows = part_a()
    quads = part_b(rows)
    part_c()
    part_d()
    part_e()
    part_f(rows)
    top = max(map(lambda r: r[0], rows))
    print("OUTCOME:", len(rows), "values of n up to exponent", EMAX, ", largest n =", top,
          "; main-shape solutions:", len(quads), "; prediction",
          "CONFIRMED" if top < 10 ** 3 else "REFUTED")
    print("SENGE_STRAUS_22_LAB_DONE")


main()
