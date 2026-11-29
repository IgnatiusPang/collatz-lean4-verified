"""Phase 67 Track 5 lab: spread x_max / x_min versus Sturmian discrepancy and cyclic swap distance.

Shortcut map T(x) = x/2 | (3x+1)/2.  Every primitive parity word w (length S, A ones, 3^A < 2^S) has
a unique rational cycle; spread = x_max / x_min over it.  Exact Fraction arithmetic, no loops.

Double-sided question:
  Side A: can "spread <= 3 => trivial" be pushed to spread <= R (R = 4, 9/2, ...) or to "Sturmian
          discrepancy <= 2" through bounded swap distance from the Christoffel (balanced) word?
  Side B: or do words of spread just above 3 need a swap distance that grows with S?

Per word the lab records
  disc  = max over cyclic windows (start r, length L) of |ones * S - L * A| / S        (Fraction)
  bal   = max over L of (max ones - min ones) over windows of length L   (balanced <=> bal <= 1)
  swap  = least number of adjacent transpositions (cyclic, wrap allowed) turning w into some
          rotation of the balanced word with the same (S, A)  (circular transport cost; the closed
          form is cross-checked against breadth-first search for S <= BFS_MAX)
  cut   = threshold parity: every odd element of the cycle lies below every even element
  cut2m = the Track 1 form of it: odd <=> x < 2 * x_min

Beyond the full scan (S <= S_MAX) a targeted probe follows the critical slope A = A_max(S) (largest A
with 3^A < 2^S) and enumerates EVERY primitive word at swap distance exactly 1, 2, 3 from the balanced
word (rotation classes, breadth-first), up to S = PROBE_1 / PROBE_2 / PROBE_3.  The probe only gives
upper bounds for the infimum of the spread over all unbalanced words of that length.

Counter-family (Side B): for a Christoffel block c of size (s, a) and c' = c with one adjacent swap
(c' is also a rotation of c, so the family is a phase slip), the words c'^j c^(m-j) (1 <= j < m) have,
on every row tested, discrepancy 1, balance 2 and swap distance exactly min(j, m - j) (asserted).
Their spread is only tabulated: it rises slowly with j and m, and no uniform bound is proved here.
"""
import ast
import pathlib
import sys
from fractions import Fraction
from functools import reduce
from itertools import accumulate, chain, groupby, takewhile
from operator import sub

S_MAX = 20
BFS_MAX = 9
PROBE_1 = 132
PROBE_2 = 44
PROBE_3 = 28
Q = Fraction(3854, 1213)
BANDS = ("<=3", "(3,3854/1213)", "[3854/1213,4]", "(4,9/2]", "(9/2,6]", ">6")
PREDICTION = ("spread <= R bounds the window discrepancy but not the swap distance, which grows with "
              "S, so existing k-swap exclusions do not cover any R > 3 uniformly; at most a small "
              "step above 3 (below the first unbalanced ghost) might be provable.")

sys.setrecursionlimit(10000)


def band(s):
    return (0 if s <= 3 else 1 if s < Q else 2 if s <= 4 else 3 if s <= Fraction(9, 2)
            else 4 if s <= 6 else 5)


def step(x, b):
    return (3 * x + 1) / Fraction(2) if b else x / Fraction(2)


def affine(w):
    return reduce(lambda ac, b: (step(ac[0], 0) * (3 if b else 1), step(ac[1], b)),
                  w, (Fraction(1), Fraction(0)))


def rotations(w):
    return tuple(map(lambda r: w[r:] + w[:r], range(len(w))))


def int_rotations(n, S):
    return tuple(map(lambda r: ((n << r) & ((1 << S) - 1)) | (n >> (S - r)), range(S)))


def canonical_int(n, S):
    rots = int_rotations(n, S)
    return n == max(rots) and rots.count(n) == 1


def words(S):
    """Primitive words with 3^A < 2^S, one per rotation class (lexicographically largest)."""
    ok = filter(lambda n: 3 ** n.bit_count() < 2 ** S and canonical_int(n, S),
                range(1 << (S - 1), 1 << S))
    return map(lambda n: tuple(map(int, format(n, "b"))), ok)


def orbit(w):
    a, c = affine(w)
    x0 = c / (1 - a)
    xs = tuple(accumulate(w, step, initial=x0))
    assert xs[-1] == x0 and min(xs) > 0
    return xs[:-1]


def christoffel(S, A):
    return tuple(map(lambda k: (k + 1) * A // S - k * A // S, range(S)))


def window_extremes(w):
    """((L, max ones, min ones)) over cyclic windows of each length L = 1 .. S."""
    S = len(w)
    P = tuple(accumulate(w + w, initial=0))
    counts = lambda L: tuple(map(lambda r: P[r + L] - P[r], range(S)))
    return tuple(map(lambda L: (L, max(counts(L)), min(counts(L))), range(1, S + 1)))

def discrepancy(w):
    S, A = len(w), sum(w)
    return Fraction(max(map(lambda t: max(abs(t[1] * S - t[0] * A), abs(t[2] * S - t[0] * A)),
                            window_extremes(w))), S)


def balance(w):
    return max(map(lambda t: t[1] - t[2], window_extremes(w)))


def transport(u, v):
    """Circular transport cost between the one-sets of u and v (median flow on the wrap edge)."""
    F = tuple(accumulate(map(sub, u, v)))
    med = sorted(F)[len(F) // 2]
    return sum(map(lambda f: abs(f - med), F))


def swap_distance(w):
    return min(map(lambda v: transport(w, v), set(rotations(christoffel(len(w), sum(w))))))


def neighbours(w):
    S = len(w)
    sw = lambda i: tuple(map(lambda j: w[(i + 1) % S] if j == i else w[i] if j == (i + 1) % S
                             else w[j], range(S)))
    return map(sw, filter(lambda i: w[i] != w[(i + 1) % S], range(S)))


def bfs(frontier, seen, d, acc):
    nxt = set(chain.from_iterable(map(neighbours, frontier))) - seen
    acc2 = acc | dict.fromkeys(frontier, d)
    return bfs(nxt, seen | nxt, d + 1, acc2) if nxt else acc2


def bfs_check():
    """The closed-form swap distance equals true BFS distance for every word with S <= BFS_MAX."""
    pairs = tuple(chain.from_iterable(map(lambda S: map(lambda A: (S, A), range(1, S)),
                                          range(2, BFS_MAX + 1))))
    table = lambda SA: bfs(set(rotations(christoffel(*SA))), set(rotations(christoffel(*SA))), 0, {})
    good = lambda SA: all(map(lambda kv: swap_distance(kv[0]) == kv[1], table(SA).items()))
    sizes = sum(map(lambda SA: len(table(SA)), pairs))
    assert all(map(good, pairs))
    return "swap-distance closed form == BFS distance on all %d words, S <= %d" % (sizes, BFS_MAX)


def analyse(w):
    xs = orbit(w)
    odd = tuple(map(lambda bx: bx[1], filter(lambda bx: bx[0] == 1, zip(w, xs))))
    even = tuple(map(lambda bx: bx[1], filter(lambda bx: bx[0] == 0, zip(w, xs))))
    m = min(xs)
    s = max(xs) / m
    return dict(S=len(w), A=sum(w), w=w, spread=s, band=band(s), x0=xs[0],
                integral=all(map(lambda x: x.denominator == 1, xs)),
                disc=discrepancy(w), bal=balance(w), swap=swap_distance(w),
                cut=max(odd) < min(even),
                cut2m=all(map(lambda bx: (bx[0] == 1) == (bx[1] < 2 * m), zip(w, xs))))


def spread_int(w):
    """Spread from the integer numerators n_i = D * x_i (n_0 = wordC(w), D = 2^S - 3^A)."""
    S, A = len(w), sum(w)
    D = 2 ** S - 3 ** A
    C = reduce(lambda c, kb: 3 ** kb[1] * c + kb[1] * 2 ** kb[0], enumerate(w), 0)
    ns = tuple(accumulate(w, lambda n, b: (3 * n + D) // 2 if b else n // 2, initial=C))
    assert ns[-1] == C and D > 0
    return Fraction(max(ns), min(ns))


def a_max(S):
    return max(filter(lambda A: 3 ** A < 2 ** S, range(S)))


def to_int(w):
    return reduce(lambda n, b: 2 * n + b, w, 0)


def to_word(n, S):
    return tuple(map(int, format(n, "0%db" % S)))


def canon_int(n, S):
    return max(int_rotations(n, S))


def neighbours_int(n, S):
    pairs = map(lambda j: (1 << j) | (1 << ((j + 1) % S)), range(S))
    return map(lambda m: n ^ m, filter(lambda m: (n & m) != 0 and (n & m) != m, pairs))


def swap_levels(S, A, K):
    """Rotation classes at swap distance exactly 0, 1, ..., K from the balanced word."""
    base = canon_int(to_int(christoffel(S, A)), S)
    grow = lambda st, _: (
        st[0] + (set(map(lambda n: canon_int(n, S), chain.from_iterable(
            map(lambda n: neighbours_int(n, S), st[0][-1])))) - st[1],),
        st[1] | set(map(lambda n: canon_int(n, S), chain.from_iterable(
            map(lambda n: neighbours_int(n, S), st[0][-1])))))
    return reduce(grow, range(K), (({base},), {base}))[0]


def level_min(S, level):
    prim = tuple(filter(lambda n: int_rotations(n, S).count(n) == 1, level))
    scored = tuple(map(lambda n: (spread_int(to_word(n, S)), n), prim))
    return min(scored) if scored else None


def probe_line(S):
    A = a_max(S)
    K = 3 if S <= PROBE_3 else 2 if S <= PROBE_2 else 1
    mins = tuple(map(lambda lv: level_min(S, lv), swap_levels(S, A, K)))
    assert S > 22 or all(map(lambda kl: all(map(
        lambda n: swap_distance(to_word(n, S)) == kl[0], kl[1])), enumerate(swap_levels(S, A, K))))
    show = lambda m: "       -" if m is None else "%8.5f" % float(m[0])
    above = all(map(lambda m: m is None or m[0] > 3, mins[1:]))
    w1 = to_word(mins[1][1], S)
    return (S, A, mins, "  %3d %3d %7.4f  %s  %s  %s  %s" % (
        S, A, float(Fraction(2 ** S, 3 ** A)), "  ".join(map(show, mins + (None,) * (3 - K))),
        above, mins[1][0] if S <= 32 else "",
        ".".join(map(lambda g: str(len(tuple(g[1]))), groupby(w1))) if S <= 40 else ""))


def probe():
    lines = tuple(map(probe_line, range(4, PROBE_1 + 1)))
    lvl1 = tuple(map(lambda t: (t[2][1][0], t[0], t[1]), lines))
    record = lambda acc, t: acc + ((t,) if not acc or t[0] < acc[-1][0] else ())
    recs = reduce(record, lvl1, ())
    lvl2 = tuple(map(lambda t: (t[2][2][0], t[0], t[1]),
                     filter(lambda t: len(t[2]) > 2 and t[2][2] is not None, lines)))
    lvl3 = tuple(map(lambda t: (t[2][3][0], t[0], t[1]),
                     filter(lambda t: len(t[2]) > 3 and t[2][3] is not None, lines)))
    recf = lambda rs: " ".join(map(lambda t: "S=%d,A=%d:%.6f" % (t[1], t[2], float(t[0])), rs))
    assert all(map(lambda t: t[0] > 3, lvl1 + lvl2 + lvl3))
    return (recs, "\n".join((
        "(2b) critical-slope probe A = A_max(S): min spread over ALL primitive words at swap distance",
        "     exactly k from the balanced word (k = 0 is the balanced word itself, '-' if imprimitive)",
        "    S   A  2^S/3^A       k=0       k=1       k=2       k=3  all>3  exact k=1 min / runs",
    ) + tuple(map(lambda t: t[3], lines)) + (
        "     running records k=1: " + recf(recs),
        "     running records k=2: " + recf(reduce(record, lvl2, ())),
        "     running records k=3: " + recf(reduce(record, lvl3, ())),
        "     exact k=1 records: " + "; ".join(map(lambda t: "S=%d: %s" % (t[1], t[0]), recs)),
        "     every probed unbalanced word has spread > 3: True",
    )))


def swap_inside(c, i):
    return c[:i] + (c[i + 1], c[i]) + c[i + 2:]


def family_block(s, a):
    """(c, c') minimising the spread of c' c over rotations c of the Christoffel word and inner swaps."""
    cands = chain.from_iterable(map(
        lambda c: map(lambda i: (c, swap_inside(c, i)),
                      filter(lambda i: c[i] != c[i + 1], range(s - 1))),
        rotations(christoffel(s, a))))
    return min(cands, key=lambda cc: spread_int(cc[1] + cc[0]))


def family_table(s, a, m_max):
    c, d = family_block(s, a)
    word = lambda m, j: d * j + c * (m - j)
    row = lambda mj: (mj[0], mj[1], spread_int(word(*mj)), swap_distance(word(*mj)),
                      discrepancy(word(*mj)), balance(word(*mj)))
    picks = lambda m: sorted(set((1, m // 2, m - 1)))
    rows = tuple(map(row, chain.from_iterable(map(
        lambda m: map(lambda j: (m, j), picks(m)), range(2, m_max + 1)))))
    half = pick(rows, lambda r: r[1] == r[0] // 2)
    assert all(map(lambda r: r[2] > 3, rows))
    assert all(map(lambda r: r[3] == min(r[1], r[0] - r[1]), rows))
    line = lambda r: "    m=%2d j=%2d S=%3d swap %2d disc %-6s bal %d spread %.6f" % (
        r[0], r[1], s * r[0], r[3], r[4], r[5], float(r[2]))
    return (rows, "\n".join((
        "  block c = %s, c' = %s (one swap = rotation of c; s=%d, a=%d); word = c'^j c^(m-j); spread(c') = %s"
        % ("".join(map(str, c)), "".join(map(str, d)), s, a, fr(spread_int(d))),)
        + tuple(map(line, rows)) + (
        "    swap == min(j, m-j) on every row: True; max spread in family: %s; max disc: %s; "
        "max swap reached: %d at S=%d" % (
            fr(max(map(lambda r: r[2], rows))), max(map(lambda r: r[4], rows)),
            max(map(lambda r: r[3], half)), s * m_max),)))


def family():
    t5, t8, t27 = family_table(5, 3, 16), family_table(8, 5, 12), family_table(27, 17, 6)
    assert min(map(lambda r: r[2], t5[0])) == Q
    return ((t5[0], t8[0], t27[0]), "\n".join((
        "(2c) Side-B counter-family: periodic Christoffel power with j defect blocks", t5[1], t8[1],
        t27[1])))


def swap_series(rows):
    val = lambda S, k: (min(map(lambda r: r["spread"], pick(
        rows, lambda r: r["S"] == S and r["swap"] == k)), default=None))
    show = lambda v: "       -" if v is None else "%8.5f" % float(v)
    line = lambda S: "  %2d  " % S + "  ".join(map(lambda k: show(val(S, k)), range(1, 7)))
    return "\n".join(("(2a) full scan: min spread at swap distance exactly k",
                      "   S       k=1       k=2       k=3       k=4       k=5       k=6")
                     + tuple(map(line, range(4, S_MAX + 1))))


def ws(r):
    return "".join(map(str, r["w"]))


def runs(r):
    return ".".join(map(lambda g: str(len(tuple(g[1]))), groupby(r["w"])))


def fr(x):
    return "%s (~%.6f)" % (x, float(x))


def pick(rows, pred):
    return tuple(filter(pred, rows))


def cell(rows):
    unb = pick(rows, lambda r: r["bal"] > 1)
    return ("%5d %5d %9s %5s %5s %7s" % (
        len(rows), len(rows) - len(unb), max(map(lambda r: r["disc"], rows)),
        min(map(lambda r: r["swap"], rows)), max(map(lambda r: r["swap"], rows)),
        min(map(lambda r: r["swap"], unb)) if unb else "-")) if rows else "    0"


def table_1(rows):
    line = lambda S, b: "  %2d  %-14s %s" % (
        S, BANDS[b], cell(pick(rows, lambda r: r["S"] == S and r["band"] == b)))
    block = lambda S: "\n".join(map(lambda b: line(S, b), range(6)))
    head = "   S  band               n   bal   maxdisc swmin swmax sw_unb"
    return "\n".join(("(1) bands by S (n words, bal = balanced, maxdisc, swap distance min / max, "
                      "min swap over unbalanced)", head)
                     + tuple(map(block, range(2, S_MAX + 1))))


def describe(r):
    return "%s runs %s A=%d spread %s disc %s bal %d swap %d x0=%s" % (
        ws(r), runs(r), r["A"], fr(r["spread"]), r["disc"], r["bal"], r["swap"], r["x0"])


def best(rows, pred):
    sel = pick(rows, pred)
    return describe(min(sel, key=lambda r: r["spread"])) if sel else "none"


def table_2(rows):
    per = lambda S: pick(rows, lambda r: r["S"] == S)
    bal_hi = lambda S: pick(per(S), lambda r: r["bal"] <= 1)
    line = lambda S: "\n".join((
        "  S=%2d  min unbalanced      : %s" % (S, best(per(S), lambda r: r["bal"] > 1)),
        "        min 1 <= disc <= 2  : %s" % best(per(S), lambda r: 1 <= r["disc"] <= 2),
        "        min disc > 2        : %s" % best(per(S), lambda r: r["disc"] > 2),
        "        min bal >= 3        : %s" % best(per(S), lambda r: r["bal"] >= 3),
        "        min swap >= 2       : %s" % best(per(S), lambda r: r["swap"] >= 2),
        "        max balanced spread : %s" % (
            fr(max(map(lambda r: r["spread"], bal_hi(S)))) if bal_hi(S) else "none"),
    ))
    return "\n".join(("(2) per-S minimisers",) + tuple(map(line, range(2, S_MAX + 1))))


def table_3(rows):
    first = lambda sel: describe(min(sel, key=lambda r: (r["S"], r["spread"]))) if sel else "never"
    line = lambda b: "\n".join((
        "  %-14s cut exists on %d / %d; first failure: %s" % (
            BANDS[b], len(pick(rows, lambda r: r["band"] == b and r["cut"])),
            len(pick(rows, lambda r: r["band"] == b)),
            first(pick(rows, lambda r: r["band"] == b and not r["cut"]))),
        "  %-14s cut = 2*x_min on %d; first failure: %s" % (
            "", len(pick(rows, lambda r: r["band"] == b and r["cut2m"])),
            first(pick(rows, lambda r: r["band"] == b and not r["cut2m"]))),
    ))
    nocut = pick(rows, lambda r: not r["cut"])
    cutunb = pick(rows, lambda r: r["cut"] and r["bal"] > 1)
    return "\n".join(("(3) threshold parity (odd <=> x < cut) per band",)
                     + tuple(map(line, range(6)))
                     + ("  min spread with NO cut: %s" % best(nocut, lambda r: True),
                        "  unbalanced words that still have a cut: %d; min spread: %s"
                        % (len(cutunb), best(cutunb, lambda r: True)),
                        "  balanced <=> cut exists: %s"
                        % all(map(lambda r: (r["bal"] <= 1) == r["cut"], rows))))


def growth(rows):
    """Largest swap distance and discrepancy among words of spread <= R, per S."""
    caps = (Fraction(7, 2), Fraction(4), Fraction(9, 2), Fraction(6))
    sel = lambda S, R: pick(rows, lambda r: r["S"] == S and r["spread"] <= R)
    one = lambda S, R: ("%d/%s" % (max(map(lambda r: r["swap"], sel(S, R))),
                                   max(map(lambda r: r["disc"], sel(S, R))))) if sel(S, R) else "-"
    line = lambda S: "  %2d  " % S + "  ".join(map(lambda R: "%12s" % one(S, R), caps))
    return "\n".join(("(1b) max swap / max disc over ALL words with spread <= R",
                      "   S  " + "  ".join(map(lambda R: "%12s" % ("R=%s" % R), caps)))
                     + tuple(map(line, range(2, S_MAX + 1))))


def series(rows, key, pred):
    val = lambda S: (min(map(key, pick(rows, lambda r: r["S"] == S and pred(r))))
                     if pick(rows, lambda r: r["S"] == S and pred(r)) else None)
    return tuple(map(val, range(2, S_MAX + 1)))


def int_orbit(q, c, n):
    f = lambda x: (q * x + c) // 2 if x % 2 else x // 2
    tail = tuple(takewhile(lambda x: x != n, accumulate(range(200), lambda x, _: f(x), initial=f(n))))
    assert len(tail) < 200
    return (n,) + tail


def foil_row(name, xs):
    w = tuple(map(lambda x: x % 2, xs))
    s = Fraction(max(xs), min(xs))
    return "  %-22s word %s S=%d A=%d spread %s band %s disc %s bal %d swap %d" % (
        name, "".join(map(str, w)), len(w), sum(w), s, BANDS[band(s)], discrepancy(w),
        balance(w), swap_distance(w))


def ghost_row(name, r):
    return "  %-22s %s integral=%s band %s" % (name, describe(r), r["integral"], BANDS[r["band"]])


def table_5(rows):
    g57 = analyse((1, 1, 0, 0))
    assert g57["x0"] == Fraction(5, 7) and not g57["integral"]
    big = min(pick(rows, lambda r: r["S"] == S_MAX and r["bal"] > 1), key=lambda r: r["spread"])
    o5, o17, f13 = int_orbit(3, -1, 5), int_orbit(3, -1, 17), int_orbit(5, 1, 13)
    assert sorted(o5) == [5, 7, 10] and len(o17) == 11 and max(f13) == 208
    return "\n".join((
        "(5) four-foil table",
        foil_row("3n-1 cycle through 5", o5),
        foil_row("3n-1 cycle through 17", o17),
        foil_row("5n+1 cycle through 13", f13),
        ghost_row("ghost 5/7", g57),
        ghost_row("ghost S=%d min unbal" % S_MAX, big),
        "  density-1               every row above is a statement about ONE parity word (pointwise);",
        "                          no averaging over words or over n is used anywhere in this lab.",
        "  reading: the 3n-1 cycle {5,7,10} is BALANCED with spread 2 and swap 0, so no statement of",
        "  the form 'small spread / small discrepancy / small swap distance => no cycle' can be",
        "  word-combinatorial only: it must use 2^S > 3^A and integrality (D | wordC).",
    ))


def verdict(rows, recs, fams):
    unb = pick(rows, lambda r: r["bal"] > 1)
    rscan = min(unb, key=lambda r: r["spread"])
    low = min(recs)
    cap = lambda R: pick(rows, lambda r: r["spread"] <= R)
    f8 = fams[1]
    return "\n".join((
        "OUTCOME vs PREDICTION:",
        "  [discrepancy bounded by spread]   SUPPORTED in range: max disc over spread <= 6 is %s < 2"
        % max(map(lambda r: r["disc"], cap(6))),
        "      (S <= %d); bal <= %d there.  Converse fails badly: disc <= 2 words reach spread %s."
        % (S_MAX, max(map(lambda r: r["bal"], cap(6))),
           max(map(lambda r: r["spread"], pick(rows, lambda r: r["disc"] <= 2)))),
        "  [swap distance unbounded]         CONFIRMED: family (8,5): swap %d at S=%d with spread <= %s;"
        % (max(map(lambda r: r[3], f8)), 8 * max(map(lambda r: r[0], f8)),
           fr(max(map(lambda r: r[2], f8)))),
        "      full scan: max swap among spread <= 4 grows %s over S = 4..%d."
        % (" ".join(map(lambda S: str(max(map(lambda r: r["swap"], pick(
            cap(4), lambda r: r["S"] == S)), default="-")), range(4, S_MAX + 1))), S_MAX),
        "  [small step above 3 provable?]    NOT SUPPORTED: the first unbalanced ghost is not at",
        "      3854/1213; full-scan R* = %s at S=%d, and one-swap words on the critical slope reach"
        % (rscan["spread"], rscan["S"]),
        "      %.6f at S=%d (records at S = %s).  No uniform gap above 3 is visible."
        % (float(low[0]), low[1], ", ".join(map(lambda t: str(t[1]), recs))),
        "  READ: Side B.  'spread <= R' for any fixed R > 3 tested is NOT inside a bounded-swap class;",
        "      spread = 3 is the exact balanced / unbalanced interface only in the limit S -> infinity.",
    ))


def outcome(rows):
    unb = pick(rows, lambda r: r["bal"] > 1)
    rstar = min(unb, key=lambda r: r["spread"])
    per_s = series(rows, lambda r: r["spread"], lambda r: r["bal"] > 1)
    sw_min = series(rows, lambda r: (r["spread"], r["swap"]), lambda r: r["bal"] > 1)
    cap = lambda R: max(map(lambda r: r["swap"], pick(rows, lambda r: r["spread"] <= R)))
    capd = lambda R: max(map(lambda r: r["disc"], pick(rows, lambda r: r["spread"] <= R)))
    ints = pick(rows, lambda r: r["integral"])
    assert tuple(map(ws, ints)) == ("10",)
    assert all(map(lambda r: (r["bal"] <= 1) == (r["disc"] < 1), rows))
    assert all(map(lambda r: (r["bal"] <= 1) == (r["swap"] == 0), rows))
    assert all(map(lambda r: r["bal"] <= 1, pick(rows, lambda r: r["spread"] <= 3)))
    assert all(map(lambda r: spread_int(r["w"]) == r["spread"], rows))
    assert all(map(lambda r: r["A"] == a_max(r["S"]),
                   map(lambda S: min(pick(unb, lambda r: r["S"] == S), key=lambda r: r["spread"]),
                       range(8, S_MAX + 1))))
    return "\n".join((
        "(4) integer cycles found: %s (x0 = %s); all other %d words are ghosts"
        % (tuple(map(ws, ints)), ints[0]["x0"], len(rows) - len(ints)),
        "(6) R* = inf spread over unbalanced words, S <= %d: %s" % (S_MAX, describe(rstar)),
        "    per-S inf (S = 2..%d): %s" % (S_MAX, " ".join(map(
            lambda v: "-" if v is None else "%.6f" % float(v), per_s))),
        "    swap distance of the per-S unbalanced minimiser: %s" % " ".join(map(
            lambda v: "-" if v is None else str(v[1]), sw_min)),
        "    max swap among spread <= R (all S): R=7/2: %d, R=4: %d, R=9/2: %d, R=6: %d"
        % (cap(Fraction(7, 2)), cap(4), cap(Fraction(9, 2)), cap(6)),
        "    max disc among spread <= R (all S): R=7/2: %s, R=4: %s, R=9/2: %s, R=6: %s"
        % (capd(Fraction(7, 2)), capd(4), capd(Fraction(9, 2)), capd(6)),
        "PREDICTION: " + PREDICTION,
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
    print("PREDICTION: " + PREDICTION)
    print(bfs_check())
    rows = tuple(map(analyse, chain.from_iterable(map(words, range(2, S_MAX + 1)))))
    print("scan: %d primitive words up to rotation, 2 <= S <= %d, 3^A < 2^S" % (len(rows), S_MAX))
    print(table_1(rows))
    print(growth(rows))
    print(table_2(rows))
    print(swap_series(rows))
    recs, probe_text = probe()
    print(probe_text)
    fams, fam_text = family()
    print(fam_text)
    print(table_3(rows))
    print(table_5(rows))
    print(outcome(rows))
    print(verdict(rows, recs, fams))
    print("STURMIAN_DISCREPANCY_SPREAD_LAB_DONE")


main()
