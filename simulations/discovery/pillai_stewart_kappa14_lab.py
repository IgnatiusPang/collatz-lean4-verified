#!/usr/bin/env python3
"""
Loop-free exact lab for Phase 67 Track 4: effective Pillai bound for bases (2, 3) and the
sparse base-2 / base-3 digit gap (Lean: EffectivePillai23.lean, SparseBase23DigitGap.lean).

Input measure (Lean: linear_form_kappa14_unconditional):
    1 <= |S log 2 - A log 3| * K * S^14,   K = 11801^22890,   1 <= S, A <= S.

Lean statements checked here in exact integers:
    (P1) |2^x - 3^y| = c >= 1  ==>  2^x <= c * (K x^14 + 1)  and  3^y <= c * (K x^14 + 2)
    (P2) |2^x - 3^y| = c >= 1  ==>  max(x, y) <= B(c) = 2 * floor(log2 c) + 640922
    (G1) 2^a + 2^b = 3^c + d   ==>  2^a <= max(d, 2^b) * (K a^14 + 1)
    (G2) 2^a + 2^b = 3^c + d   ==>  2^(a - b) <= max(d, 1) * (K a^14 + 1)
    (G3) same                  ==>  a - b <= floor(log2 max(d,1)) + 14 floor(log2 a) + 320475

Predictions: all brute-force solutions lie far below the bounds; the gap a - b is small for
small d; for the multiplicatively dependent pair (2, 4) the gap is unbounded at fixed d = 2^b;
c = 1 has exactly the four solutions (x, y) in {(1,0), (2,1), (1,1), (3,2)}.
"""
import ast
import pathlib
from itertools import product

K = 11801 ** 22890
XMAX = 200
CMAX = 200
AMAX = 120
DMAX = 50


def log2floor(n):
    return n.bit_length() - 1


def big_b(c):
    return 2 * log2floor(c) + 640922


def pillai_solutions():
    grid = product(range(XMAX + 1), range(XMAX + 1))
    rows = map(lambda xy: (abs(2 ** xy[0] - 3 ** xy[1]), xy[0], xy[1]), grid)
    return tuple(sorted(filter(lambda r: 1 <= r[0] <= CMAX, rows)))


def check_pillai(r):
    c, x, y = r
    m = K * x ** 14
    return (2 ** x <= c * (m + 1)) and (3 ** y <= c * (m + 2)) and (max(x, y) <= big_b(c))


def part_a():
    sols = pillai_solutions()
    assert all(map(check_pillai, sols))
    assert K < 2 ** 320460
    top = max(map(lambda r: max(r[1], r[2]), sols))
    print("(a) B(c) = 2*floor(log2 c) + 640922; K = 11801^22890 has", K.bit_length(), "bits")
    print("    solutions of |2^x - 3^y| = c, 1 <= c <=", CMAX, ", x, y <=", XMAX, ":", len(sols))
    print("    largest max(x, y) =", top, " versus smallest bound B(1) =", big_b(1))
    print("    (c, x, y):", sols)
    return sols


THREE_POWERS = dict(zip(map(lambda c: 3 ** c, range(AMAX + 2)), range(AMAX + 2)))


def sparse_hit(abd):
    a, b, d = abd
    return b <= a and (2 ** a + 2 ** b - d) in THREE_POWERS


def sparse_row(abd):
    a, b, d = abd
    return (d, a, b, THREE_POWERS[2 ** a + 2 ** b - d], a - b)


def check_gap(r):
    d, a, b, c, gap = r
    m = K * a ** 14
    g3 = log2floor(max(d, 1)) + 14 * log2floor(max(a, 1)) + 320475
    return (2 ** a + 2 ** b == 3 ** c + d and 2 ** a <= max(d, 2 ** b) * (m + 1)
            and 2 ** gap <= max(d, 1) * (m + 1) and gap <= g3)


def part_b():
    grid = product(range(AMAX + 1), range(AMAX + 1), range(DMAX + 1))
    rows = tuple(sorted(map(sparse_row, filter(sparse_hit, grid))))
    assert all(map(check_gap, rows))
    top = max(rows, key=lambda r: r[4])
    print("(b) solutions of 2^a + 2^b = 3^c + d, 0 <= d <=", DMAX, ", b <= a <=", AMAX, ":",
          len(rows))
    print("    largest gap a - b =", top[4], "at (d, a, b, c, gap) =", top,
          "; largest a =", max(map(lambda r: r[1], rows)))
    print("    (d, a, b, c, gap):", rows)
    return rows


def foil_row(nb):
    n, b = nb
    assert 2 ** (2 * n) + 2 ** b == 4 ** n + 2 ** b
    return (2 * n, b, n, 2 ** b, 2 * n - b)


def part_c():
    rows = tuple(map(foil_row, product((1, 10, 100, 1000, 10000), (0, 3))))
    gaps = tuple(map(lambda r: r[4], filter(lambda r: r[1] == 3, rows)))
    assert gaps == tuple(sorted(gaps)) and gaps[-1] == 19997
    # The (2, 3) shape (G2) with the same constants fails for (2, 4): d = 1, b = 0, a = 2n.
    n = 400000
    assert 2 ** (2 * n) > 1 * (K * (2 * n) ** 14 + 1)
    print("(c) (2,4) foil 2^(2n) + 2^b = 4^n + 2^b, rows (a, b, c, d, gap):", rows)
    print("    gap grows without bound at fixed d = 2^b; shape (G2) is violated at n =", n)
    return rows


def part_d():
    sols = tuple(sorted(map(lambda r: (r[1], r[2]), filter(lambda r: r[0] == 1,
                                                          pillai_solutions()))))
    assert sols == ((1, 0), (1, 1), (2, 1), (3, 2))
    print("(d) c = 1 solutions (x, y):", sols)
    return sols


def ast_gate():
    tree = ast.parse(pathlib.Path(__file__).read_text())
    bad = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While, ast.ListComp,
                                                ast.SetComp, ast.DictComp, ast.GeneratorExp)),
                       ast.walk(tree)))
    assert not bad
    return "AST gate: no for/while/comprehension nodes"


def main():
    print(ast_gate())
    part_a()
    part_b()
    part_c()
    part_d()
    print("PILLAI_STEWART_KAPPA14_LAB_ALL_PASSED")


main()
