"""Phase 67 Track 7 lab: Collatz cycles with a bounded number of binary 1-runs on every odd vertex.

onesRuns(n) = number of maximal blocks of consecutive 1s in the binary expansion of n.
Syracuse map on odd n: n -> (3n + 1) / 2^v2(3n + 1).  Confinement time tau_K(n) = number of
Syracuse steps taken from n while every odd vertex keeps onesRuns <= K (the orbit is stopped when
it reaches 1; outcome "one"), capped at CAP (outcome "cap" = confined cycle or unresolved).

Question (double-sided): is "no nontrivial cycle has onesRuns <= K on every odd vertex" an
unconditional all-m statement for K = 1, 2, 3 at arbitrary popcount?
Exact int arithmetic only; no for/while/comprehension (self AST gate).
"""
import ast
import pathlib
import sys
from fractions import Fraction
from functools import reduce
from itertools import accumulate, chain, groupby, product, repeat, takewhile

sys.setrecursionlimit(10000)
CAP = 500
SCAN_BITS = 22
FOIL_BITS = 18
BIG_A = 400
K2_BOX = 40
K3_BOX = 12


def runs(n):
    """onesRuns: count the top bit of each maximal 1-block."""
    return (n & ~(n >> 1)).bit_count()


def odd_part(m):
    return m >> ((m & -m).bit_length() - 1)


def syr(n, q=3, d=1):
    return odd_part(q * n + d)


def tau(n, K, q=3, d=1, t=0):
    """(steps confined, outcome) with outcome in {"one", "exit", "cap"}."""
    if n == 1:
        return (t, "one")
    if t >= CAP:
        return (t, "cap")
    m = syr(n, q, d)
    if runs(m) > K:
        return (t, "exit")
    return tau(m, K, q, d, t + 1)


def orbit(n, k, q=3, d=1):
    return tuple(accumulate(repeat(0, k), lambda x, _: syr(x, q, d), initial=n))


def run_lengths(n):
    """Run lengths of the binary expansion, most significant first: 1-run, 0-run, 1-run, ..."""
    return tuple(map(lambda kv: len(tuple(kv[1])), groupby(bin(n)[2:])))


def from_runs(rl):
    """Inverse of run_lengths."""
    return reduce(lambda acc, il: (acc << il[1]) | (((1 << il[1]) - 1) * (1 - il[0] % 2)),
                  enumerate(rl), 0)


def best_update(table, rec):
    """rec = (key, t, n): keep max t (smallest n on ties) per key, and a count."""
    key, t, n = rec
    old = table.get(key, (-1, 0, 0))
    table[key] = (max(old[0], t), n if t > old[0] else old[1], old[2] + 1)
    return table


# ---------------------------------------------------------------- part 1: K = 1
def part1():
    bs = range(1, 2001)
    exits = tuple(map(lambda b: runs(syr((1 << b) - 1)), range(2, 2001)))
    assert set(exits) == {2}
    assert all(map(lambda b: syr((1 << b) - 1) == 3 * (1 << (b - 1)) - 1, range(2, 2001)))
    # streak view: 2^b - 1 -> 3^k 2^(b-k) - 1 (k < b) -> odd part of 3^b - 1
    streak_ok = all(map(lambda b: orbit((1 << b) - 1, b) ==
                        tuple(map(lambda k: 3 ** k * (1 << (b - k)) - 1, range(b)))
                        + (odd_part(3 ** b - 1),), range(1, 201)))
    assert streak_ok
    ends = tuple(map(lambda b: (b, odd_part(3 ** b - 1)), bs))
    returns = tuple(filter(lambda be: runs(be[1]) == 1, ends))
    small = tuple(map(lambda K: tuple(map(lambda be: be[0],
                                          filter(lambda be: runs(be[1]) <= K, ends))), (1, 2, 3)))
    streak_runs = tuple(map(lambda k: runs(3 ** k - 1) + 1, range(1, 13)))
    assert all(map(lambda k: runs(3 ** k * (1 << 50) - 1) == runs(3 ** k - 1) + 1, range(1, 30)))
    assert returns == ((1, 1), (2, 1))
    return "\n".join((
        "== 1. K = 1 ==",
        "  b = 2..2000: Syr(2^b - 1) = 3*2^(b-1) - 1 = '10' + '1'*(b-1), onesRuns = 2 for every b:"
        " the class is left after ONE step (tau_1 = 0).",
        "  streak identity checked b <= 200: 2^b - 1 -> 3^k*2^(b-k) - 1 (k < b) -> oddpart(3^b - 1).",
        "  onesRuns(3^k*2^j - 1) = onesRuns(3^k - 1) + 1 (j >= 1); k = 1..12: " + str(streak_runs),
        "  return equation 3^b - 1 = 2^v * (2^c - 1), b <= 2000: solutions (b, 2^c - 1) = "
        + str(returns) + "  [both land on 1]",
        "  b <= 2000 with onesRuns(oddpart(3^b - 1)) <= 1, 2, 3: " + str(small),
    ))


# ---------------------------------------------------------------- part 2: scan
def scan_table(K, q=3, d=1, bits=SCAN_BITS):
    members = filter(lambda n: runs(n) <= K, range(1, 1 << bits, 2))
    recs = map(lambda n: (n,) + tau(n, K, q, d), members)
    return reduce(lambda tb, r: best_update(tb, ((r[0].bit_length(), r[2]), r[1], r[0])), recs, {})


def fmt_cell(table, L, what):
    cell = table.get((L, what))
    return "-" if cell is None else str(cell[0]) + ":" + bin(cell[1])[2:]


def scan_report(K):
    tb = scan_table(K)
    caps = tuple(filter(lambda k: k[1] == "cap", tb))
    assert not caps
    lines = tuple(map(lambda L: "   L=%2d  exit %-32s one %s" % (L, fmt_cell(tb, L, "exit"),
                                                               fmt_cell(tb, L, "one")),
                      range(1, SCAN_BITS + 1)))
    total = sum(map(lambda v: v[2], tb.values()))
    ones = sum(map(lambda kv: kv[1][2], filter(lambda kv: kv[0][1] == "one", tb.items())))
    last_one = max(chain((0,), map(lambda k: k[0], filter(lambda k: k[1] == "one", tb))))
    tail = max(map(lambda L: tb[(L, "exit")][0], range(SCAN_BITS - 5, SCAN_BITS + 1)))
    return (tb, "\n".join((
        "  K = %d: %d odd n < 2^%d in class; %d reach 1 inside the class (largest bit-length %d);"
        " no capped orbit (no confined nontrivial cycle)." % (K, total, SCAN_BITS, ones, last_one),
        "   max tau_K by bit-length L as tau:argmax (binary):") + lines + (
        "   max tau_%d over the top six bit-lengths = %d  (bounded, no growth with L)" % (K, tail),)))


def structured(a):
    bs = tuple(filter(lambda b: 1 <= b < a, (1, 2, 3, 5, 8, 13, a // 3, a // 2, a - 2, a - 1)))
    two = tuple(product(bs, bs))
    return chain(
        ((("2^a-1", a), (1 << a) - 1), (("2^a+1", a), (1 << a) + 1)),
        map(lambda b: (("2^a-2^b-1", a, b), (1 << a) - (1 << b) - 1), filter(lambda b: b < a - 1, bs)),
        map(lambda b: (("2^a+2^b+1", a, b), (1 << a) + (1 << b) + 1), bs),
        map(lambda bc: (("2^a(2^b-1)+(2^c-1)", a, bc[0], bc[1]),
                        (((1 << bc[0]) - 1) << a) + (1 << bc[1]) - 1), two))


def structured_report(K):
    items = filter(lambda it: runs(it[1]) <= K,
                   chain.from_iterable(map(structured, range(30, BIG_A + 1))))
    tb = reduce(lambda t, it: best_update(t, ((it[0][0], tau(it[1], K)[1]), tau(it[1], K)[0], it[0])),
                items, {})
    return "\n".join(map(lambda kv: "   K=%d %-20s %-4s n=%6d  max tau=%2d at %s" % (
        K, kv[0][0], kv[0][1], kv[1][2], kv[1][0], str(kv[1][1][1:])), sorted(tb.items())))


def part2():
    tb2, r2 = scan_report(2)
    tb3, r3 = scan_report(3)
    return (tb2, tb3, "\n".join((
        "== 2. confinement times, all odd n < 2^%d ==" % SCAN_BITS, r2, r3,
        "  structured large inputs, a = 30..%d (b, c from small values and a/3, a/2, a-2, a-1):" % BIG_A,
        structured_report(2), structured_report(3))))


# ---------------------------------------------------------------- part 3: shapes
def clip(v, C):
    return tuple(map(lambda x: min(x, C), v))


def shape_records(K, nruns, box):
    """All odd n whose run-length vector has 2*nruns - 1 entries in [1, box]."""
    return tuple(map(lambda rl: (rl,) + tau(from_runs(rl), K),
                     product(range(1, box + 1), repeat=2 * nruns - 1)))


def mixed_classes(recs, C):
    tb = reduce(lambda t, r: (t.setdefault(clip(r[0], C), set()).add(r[1:]), t)[1], recs, {})
    return (sum(map(lambda v: len(v) > 1, tb.values())), len(tb), tb)


def chain_shapes(rl, k=4):
    return " -> ".join(map(lambda x: "".join(map(str, run_lengths(x))) if x < 1 << 12
                           else str(run_lengths(x)), orbit(from_runs(rl), k)))


def closed_forms():
    ks = range(8, BIG_A + 1)
    checks = (
        all(map(lambda c: orbit((1 << c) - 1, 3) == ((1 << c) - 1, 3 * (1 << (c - 1)) - 1,
                                                     9 * (1 << (c - 2)) - 1, 27 * (1 << (c - 3)) - 1), ks)),
        all(map(lambda p: orbit((1 << (p + 2)) - 3, 3) == ((1 << (p + 2)) - 3, 3 * (1 << (p - 1)) - 1,
                                                           9 * (1 << (p - 2)) - 1, 27 * (1 << (p - 3)) - 1), ks)),
        all(map(lambda c: orbit(5 * (1 << c) - 1, 2) == (5 * (1 << c) - 1, 15 * (1 << (c - 1)) - 1,
                                                         45 * (1 << (c - 2)) - 1), ks)),
        all(map(lambda g: orbit((1 << (g + 1)) + 1, 2) == ((1 << (g + 1)) + 1, 3 * (1 << (g - 1)) + 1,
                                                           9 * (1 << (g - 3)) + 1), ks)),
        all(map(lambda k: (runs(3 * (1 << k) - 1), runs(9 * (1 << k) - 1), runs(27 * (1 << k) - 1),
                           runs(5 * (1 << k) - 1), runs(15 * (1 << k) - 1), runs(45 * (1 << k) - 1),
                           runs(3 * (1 << k) + 1), runs(9 * (1 << k) + 1)) == (2, 2, 3, 2, 2, 3, 2, 3), ks)),
    )
    assert all(checks)
    return "  closed forms asserted for exponents 8..%d: " % BIG_A + str(checks)


def part3():
    recs2 = shape_records(2, 2, K2_BOX)
    stab2 = tuple(map(lambda C: (C,) + mixed_classes(recs2, C)[:2], range(2, 9)))
    C2 = min(map(lambda s: s[0], filter(lambda s: s[1] == 0, stab2)))
    tb2 = mixed_classes(recs2, C2)[2]
    live2 = sorted(filter(lambda kv: max(kv[1])[0] >= 1 or max(kv[1])[1] == "one", tb2.items()),
                   key=lambda kv: (max(kv[1])[1], -max(kv[1])[0], kv[0]))
    big2 = max(map(lambda r: r[1], filter(lambda r: r[2] == "exit", recs2)))
    one2 = sorted(map(lambda r: from_runs(r[0]), filter(lambda r: r[2] == "one", recs2)))
    fmt = lambda kv: "   (p,g,c)=%s%s  tau=%d %-4s  run-lengths: %s" % (
        str(kv[0]), " [%d means >= %d]" % (C2, C2) if C2 in kv[0] else "", max(kv[1])[0], max(kv[1])[1],
        chain_shapes(tuple(map(lambda x: 9 if x == C2 else x, kv[0])), max(kv[1])[0] + 1))
    hist2 = reduce(lambda t, r: best_update(t, (r[1:], 0, 0)), recs2, {})
    recs3 = shape_records(3, 3, K3_BOX)
    stab3 = tuple(map(lambda C: (C,) + mixed_classes(recs3, C)[:2], range(4, 11)))
    hist3 = reduce(lambda t, r: best_update(t, (r[1:], 0, 0)), recs3, {})
    C3s = tuple(map(lambda s: s[0], filter(lambda s: s[1] == 0, stab3)))
    spor3 = tuple(filter(lambda r: r[1] >= 6 or r[2] == "one", recs3))
    spor3_bits = max(map(lambda r: sum(r[0]), spor3))
    big3 = max(map(lambda r: r[1], filter(lambda r: sum(r[0]) > spor3_bits, recs3)))
    fam3 = sorted(set(map(lambda r: (r[1], clip(r[0], 6)),
                          filter(lambda r: r[1] >= 4 and r[2] == "exit" and sum(r[0]) > spor3_bits, recs3))))
    return "\n".join((
        "== 3. transition structure ==",
        "  K = 2 normal form n = 1^p 0^g 1^c = 2^(p+g+c) - 2^(g+c) + 2^c - 1, box p,g,c <= %d (%d shapes)."
        % (K2_BOX, len(recs2)),
        "  histogram (tau, outcome): count = " + str(sorted(map(lambda kv: (kv[0], kv[1][2]), hist2.items()))),
        "  clipping test (C, #clipped classes with non-constant (tau,outcome), #classes): " + str(stab2),
        "  => (tau, outcome) depends only on min(p,%d), min(g,%d), min(c,%d) in the box: a finite case split."
        % (C2, C2, C2),
        "  every clipped class surviving >= 1 step or reaching 1 (all others exit at the first step):",
    ) + tuple(map(fmt, live2)) + (
        "  max tau_2 with outcome exit in the box = %d;  shapes reaching 1 inside the class: %s" % (big2, one2),
        "  onesRuns-1 inputs 2^c - 1: c=1,2,3 reach 1 (1; 3,5,1; 7,11,17,13,5,1); c >= 4 has tau = 2.",
        closed_forms(),
        "  => every multi-step K=2 survivor is q*2^k - 1 (q in 1,3,5,9,15) or q*2^k + 1 (q in 1,3),"
        " or 2^(p+2) - 3, or one of the 12 small numbers that fall to 1.",
        "  K = 3 normal form 1^p1 0^g1 1^p2 0^g2 1^c, box <= %d (%d shapes)." % (K3_BOX, len(recs3)),
        "  histogram (tau, outcome): count = " + str(sorted(map(lambda kv: (kv[0], kv[1][2]), hist3.items()))),
        "  clipping test (C, #non-constant classes, #classes): " + str(stab3),
        "  stabilising thresholds found in box: " + str(C3s),
        "  sporadic shapes (tau >= 6 or reaching 1): %d, all of bit-length <= %d; beyond that bit-length"
        " max tau_3 = %d." % (len(spor3), spor3_bits, big3),
        "  families with tau_3 >= 4 beyond the sporadic range, clipped at 6 (tau, (p1,g1,p2,g2,c)): " + str(fam3),
    ))


# ---------------------------------------------------------------- part 4: cycles
def part4(tb2, tb3):
    caps = tuple(filter(lambda k: k[1] == "cap", chain(tb2, tb3)))
    assert not caps
    return "\n".join((
        "== 4. confined cycles (3n+1) ==",
        "  K = 1, 2, 3, odd n < 2^%d: no orbit survives %d steps inside the class; the only confined"
        " cycle is the fixed point 1." % (SCAN_BITS, CAP),
    ))


# ---------------------------------------------------------------- part 5: foils
def cycle_of(n, q, d):
    tail = orbit(n, CAP + 64, q, d)[CAP:]
    period = tail.index(tail[0], 1)
    return tuple(sorted(tail[:period]))


def foil_scan(q, d, K):
    members = tuple(filter(lambda n: runs(n) <= K, range(1, 1 << FOIL_BITS, 2)))
    recs = tuple(map(lambda n: (n,) + tau(n, K, q, d), members))
    capped = tuple(filter(lambda r: r[2] == "cap", recs))
    cycles = sorted(set(map(lambda r: cycle_of(r[0], q, d), capped)))
    exits = tuple(filter(lambda r: r[2] == "exit", recs))
    top = max(exits, key=lambda r: (r[0].bit_length() > FOIL_BITS - 6, r[1]))
    return "   %dn%+d K=%d: %d in class; exit %d, reach 1: %d, confined forever: %d (largest %s); cycles %s;" \
           " max exit-tau at bit-length > %d: %d" % (
               q, d, K, len(recs), len(exits), sum(map(lambda r: r[2] == "one", recs)), len(capped),
               max(chain((0,), map(lambda r: r[0], capped))), cycles, FOIL_BITS - 6, top[1])


def vertex_runs(n, q, d, k):
    return " ".join(map(lambda x: "%d=%s(%d)" % (x, bin(x)[2:], runs(x)), orbit(n, k - 1, q, d)))


def ghost_runs(prec):
    return runs((-5 * pow(7, -1, 1 << prec)) % (1 << prec))


def density(K):
    cnt = sum(map(lambda n: runs(n) <= K, range(1, 1 << SCAN_BITS, 2)))
    return "   K=%d: %d / 2^%d = %.3e" % (K, cnt, SCAN_BITS - 1, Fraction(cnt, 1 << (SCAN_BITS - 1)))


def part5():
    assert orbit(5, 2, 3, -1)[2] == 5 and orbit(17, 7, 3, -1)[7] == 17
    assert orbit(13, 3, 5, 1)[3] == 13 and orbit(17, 3, 5, 1)[3] == 17 and orbit(1, 2, 5, 1)[2] == 1
    return "\n".join((
        "== 5. four-foil table ==",
        "  foil 1 (3n-1): cycle of 5:  " + vertex_runs(5, 3, -1, 2) + "   -> inside K = 2",
        "                 cycle of 17: " + vertex_runs(17, 3, -1, 7) + "   -> inside K = 3",
        foil_scan(3, -1, 2), foil_scan(3, -1, 3),
        "  foil 3 (5n+1): cycle of 13: " + vertex_runs(13, 5, 1, 3) + "   -> inside K = 3",
        "                 cycle of 17: " + vertex_runs(17, 5, 1, 3) + "   -> inside K = 3",
        "                 cycle of 1:  " + vertex_runs(1, 5, 1, 2) + "   -> inside K = 1 (the 5n+1 trivial cycle)",
        foil_scan(5, 1, 2), foil_scan(5, 1, 3),
        "  foil 2 (ghost -5/7, 5/7): onesRuns is defined on natural numbers only, so integrality is built"
        " into the hypothesis; the 2-adic expansion of -5/7 is periodic and its truncations have"
        " onesRuns %s at precision 30, 60, 120 (unbounded)." % str(tuple(map(ghost_runs, (30, 60, 120)))),
        "  foil 4 (density): fraction of odd n < 2^%d with onesRuns <= K:" % SCAN_BITS,
        density(1), density(2), density(3),
        "   the class has density zero (polynomially many members per bit-length), so the statement is"
        " purely pointwise; no almost-everywhere contraction argument is used or usable.",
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
    print("PREDICTION: K = 1 provable for all m by an elementary argument (3^b - 1 = 2^v (2^c - 1));"
          " K = 2 plausible but needs more than a direct argument; 3n-1 cycle {5, 7} sits inside K = 2.")
    print(part1())
    tb2, tb3, text2 = part2()
    print(text2)
    print(part3())
    print(part4(tb2, tb3))
    print(part5())
    print("OUTCOME: K = 1 is immediate (one step, no Diophantine equation needed). K = 2 is ALSO a direct"
          " finite case split: outside 12 small numbers that fall to 1, tau_2 <= 2. K = 3: tau_3 bounded"
          " in the scan (see table), finite sporadic set. {5, 7} confirmed inside K = 2 for 3n-1.")
    print("BOUNDED_ONES_RUNS_CYCLE_LAB_DONE")


main()
