"""Phase 67 Track 3 deep lab: is there a PRIMITIVE word with Phi_5 | wordC?

Setting: S = 5 S', A = 5 A', gcd(S', A') = 1, X = 2^S', Y = 3^A', 3^A < 2^S,
    Phi_5 = X^4 + X^3 Y + X^2 Y^2 + X Y^3 + Y^4,   D = 2^S - 3^A = (X - Y) Phi_5,
    wordC(pos) = sum_j 3^(A-1-j) 2^pos[j].
Question: does a primitive weight-A word of length S have Phi_5 | wordC?  (None for S <= 45.)
Prediction (counting heuristic): about C(S, A) / Phi_5 hit words, i.e. about
    C(S, A) / (S Phi_5) rotation orbits, because the hit set is closed under rotation
    (wordC(rot w) = wordC(w) / 2 or (3 wordC(w) + D) / 2, and Phi_5 | D is odd).
    The 5-fold repeats u^5 always hit (wordC = c(u) Phi_5): C(S', A') built-in positives.

Engine (exact, no hashing): chunked meet in the middle on the append identity
    wordC = 3^a2 c(lo) + 2^h1 c(hi),   lo = [0, h1), hi = [h1, S), a1 + a2 = A.
For each weight split the two residue tables mod P are built for that weight class only, as
outer sums of scaled quarter tables (each half is cut again; quarter tables are scaled in exact
Python int, sums are < 2 P < 2^63 and reduced by min(x, x - P)); both sides are sorted and
intersected with np.searchsorted.  Words visited are counted and asserted equal to C(S, A).
Every hit is re-verified in exact int: wordC % P == 0, weight, primitivity, rotation-orbit
completeness, and D | wordC is reported.
Controls: brute force over all C(S, A) words (d = 2 and d = 5 small shapes) and set equality
with the engine of cyclotomic_wordC_divisibility_lab.py (d = 2 shapes and S <= 45 shapes).
Loop-free: map / filter / reduce / itertools / numpy only; AST gate at the end.
Run: python simulations/discovery/cyclotomic_phi5_deep_search_lab.py [--deep]
  default: controls, every d = 5 shape with S <= 50; --deep adds S = 55 and S = 60.
"""
import ast
import pathlib
import resource
import sys
import time
from functools import reduce
from itertools import chain, combinations
from math import comb, gcd

import numpy as np

U = np.uint64
DEEP = "--deep" in sys.argv
HERE = pathlib.Path(__file__)
OLD_NAME = "cyclotomic_wordC_divisibility_lab.py"


def word_c(pos):
    a = len(pos)
    return sum(map(lambda j, p: 3 ** (a - 1 - j) << p, range(a), pos))


def mask_pos(m, S):
    return tuple(filter(lambda i: m >> i & 1, range(S)))


def pos_mask(pos):
    return sum(map(lambda p: 1 << p, pos))


def rotations(m, S):
    full = (1 << S) - 1
    return tuple(map(lambda p: ((m >> p) | (m << (S - p))) & full, range(S)))


def is_primitive(m, S):
    return not any(map(lambda p, r: S % p == 0 and r == m, range(1, S), rotations(m, S)[1:]))


def phi(d, X, Y):
    return sum(map(lambda i: X ** (d - 1 - i) * Y ** i, range(d))) if d != 4 else X * X + Y * Y


def quarter(n, P):
    # all 2^n words of length n: index = bitmask, values (wordC mod P, weight)
    step = lambda cw, t: (
        np.concatenate((cw[0], (U(3) * cw[0] + U(pow(2, t, P))) % U(P))),
        np.concatenate((cw[1], cw[1] + np.int64(1))))
    return reduce(step, range(n), (np.zeros(1, dtype=U), np.zeros(1, dtype=np.int64)))


def half_spec(h, P):
    hl = h // 2
    return (hl, h - hl) + quarter(hl, P) + quarter(h - hl, P)


def scaled(C, idx, m, P):
    return np.array(tuple(map(lambda v: v * m % P, C[idx].tolist())), dtype=U)


def weight_range(a, hl, hh):
    return range(max(0, a - hl), min(hh, a) + 1)


def class_vals(spec, a, m, P):
    # residues m * c(w) mod P over the words w of the half with weight a (fixed order)
    hl, hh, Cl, Wl, Ch, Wh = spec

    def block(wh):
        lo = scaled(Cl, np.nonzero(Wl == a - wh)[0], m * 3 ** wh, P)
        hi = scaled(Ch, np.nonzero(Wh == wh)[0], m << hl, P)
        x = (lo[None, :] + hi[:, None]).ravel()
        return np.minimum(x, x - U(P))

    return np.concatenate(tuple(map(block, weight_range(a, hl, hh))) + (np.zeros(0, dtype=U),))


def class_masks(spec, a):
    # bitmasks of the same words in the same order as class_vals
    hl, hh, Cl, Wl, Ch, Wh = spec
    block = lambda wh: (np.nonzero(Wl == a - wh)[0][None, :]
                        | (np.nonzero(Wh == wh)[0][:, None] << hl)).ravel()
    return np.concatenate(tuple(map(block, weight_range(a, hl, hh)))
                          + (np.zeros(0, dtype=np.int64),))


def member(arr, vals):
    return vals[np.minimum(np.searchsorted(vals, arr), len(vals) - 1)] == arr


def common(k1, k2):
    # sorted distinct residues present on both sides
    s1 = np.sort(k1)
    s2 = np.sort(k2)
    return np.unique(s1[member(s1, s2)])


def search(S, A, P):
    """All weight-A words of length S with P | wordC; returns (words visited, hit masks)."""
    assert 1 < P < 2 ** 62 and P % 2 == 1 and P % 3 != 0
    h1 = S // 2
    h2 = S - h1
    lo = half_spec(h1, P)
    hi = half_spec(h2, P)

    def split(a1):
        a2 = A - a1
        k1 = class_vals(lo, a1, -(3 ** a2) % P, P)
        k2 = class_vals(hi, a2, pow(2, h1, P), P)
        assert len(k1) == comb(h1, a1) and len(k2) == comb(h2, a2)
        vals = common(k1, k2)
        return (len(k1) * len(k2), pairs(k1, k2, vals, a1, a2) if len(vals) else ())

    def pairs(k1, k2, vals, a1, a2):
        i1 = np.nonzero(member(k1, vals))[0]
        i2 = np.nonzero(member(k2, vals))[0]
        e1, e2 = np.nonzero(k1[i1][:, None] == k2[i2][None, :])
        m1 = class_masks(lo, a1)[i1[e1]].tolist()
        m2 = class_masks(hi, a2)[i2[e2]].tolist()
        return tuple(map(lambda x, y: x | (y << h1), m1, m2))

    res = tuple(map(split, range(max(0, A - h2), min(h1, A) + 1)))
    visited = sum(map(lambda r: r[0], res))
    assert visited == comb(S, A)
    return visited, tuple(chain.from_iterable(map(lambda r: r[1], res)))


def audit(S, A, P, D, found):
    """Exact-int re-verification; returns (primitive orbit reps, non-primitive hits, D flags)."""
    assert len(set(found)) == len(found)
    cs = tuple(map(lambda m: word_c(mask_pos(m, S)), found))
    assert all(map(lambda m, c: c % P == 0 and m.bit_count() == A, found, cs))
    prim = tuple(filter(lambda m: is_primitive(m, S), found))
    nonprim = tuple(filter(lambda m: not is_primitive(m, S), found))
    reps = tuple(sorted(set(map(lambda m: min(rotations(m, S)), prim))))
    # rotation closure: every primitive hit orbit is present in full
    assert set(chain.from_iterable(map(lambda m: rotations(m, S), reps))) == set(prim)
    assert len(prim) == S * len(reps)
    dflags = tuple(map(lambda m: word_c(mask_pos(m, S)) % D == 0, reps))
    return reps, nonprim, dflags


def brute(S, A, P):
    return set(map(pos_mask, filter(lambda pos: word_c(pos) % P == 0,
                                    combinations(range(S), A))))


def load_old():
    src = HERE.with_name(OLD_NAME).read_text().rstrip()
    assert src.endswith("\nmain()")
    ns = {"__file__": str(HERE.with_name(OLD_NAME)), "__name__": "old_lab"}
    exec(compile(src[:-len("main()")], OLD_NAME, "exec"), ns)
    return ns


def control(old, d, Sp, Ap, use_brute):
    X = 2 ** Sp
    Y = 3 ** Ap
    S = d * Sp
    A = d * Ap
    P = phi(d, X, Y)
    assert Y < X and (X ** d - Y ** d) % P == 0
    visited, found = search(S, A, P)
    assert not use_brute or set(found) == brute(S, A, P)
    prim = set(filter(lambda m: is_primitive(m, S), found))
    assert prim == set(old["mitm_hits"](S, A, P, 3))
    assert all(map(lambda m: word_c(mask_pos(m, S)) % P == 0, found))
    return "  d=%d (S, A)=(%2d, %2d) P=%d: %d hits, %d primitive; %s old engine: equal" % (
        d, S, A, P, len(found), len(prim),
        "brute force C(S, A)=%d: equal;" % visited if use_brute else "brute: skipped;")


def ratio(num, den):
    return "%d.%04d" % divmod(num * 10000 // den, 10000)


def shape_row(Sp, Ap):
    t0 = time.perf_counter_ns()
    X = 2 ** Sp
    Y = 3 ** Ap
    S = 5 * Sp
    A = 5 * Ap
    P = phi(5, X, Y)
    D = 2 ** S - 3 ** A
    assert gcd(Sp, Ap) == 1 and Y < X and D == (X - Y) * P
    visited, found = search(S, A, P)
    reps, nonprim, dflags = audit(S, A, P, D, found)
    # non-primitive words are exactly the 5-fold repeats u^5 (gcd(S', A') = 1); all must hit
    rep5 = ((1 << S) - 1) // ((1 << Sp) - 1)
    assert len(nonprim) == comb(Sp, Ap)
    assert all(map(lambda m: m == (m & (X - 1)) * rep5, nonprim))
    secs = (time.perf_counter_ns() - t0) // 10 ** 9
    print("  (S, A)=(%2d, %2d) C(S,A)=%d Phi_5=%d (%d bits) E[words]=%s E[orbits]=%s | "
          "hits %d = %d repeats u^5 + %d primitive (%d orbits) | visited=C(S,A) | %ds" % (
              S, A, visited, P, P.bit_length(), ratio(visited, P), ratio(visited, S * P),
              len(found), len(nonprim), S * len(reps), len(reps), secs), flush=True)
    print("".join(map(lambda m, f: "    PRIMITIVE HIT orbit rep %s  D | wordC: %s\n" % (
        mask_pos(m, S), f), reps, dflags)), end="", flush=True)
    return (S, A, visited, P, len(reps), sum(dflags))


def shapes(sps):
    rows = chain.from_iterable(map(
        lambda Sp: map(lambda Ap: (Sp, Ap), filter(
            lambda Ap: gcd(Sp, Ap) == 1 and 3 ** Ap < 2 ** Sp, range(1, Sp))), sps))
    return tuple(sorted(rows, key=lambda t: comb(5 * t[0], 5 * t[1])))


def ast_gate():
    tree = ast.parse(HERE.read_text())
    bad = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While, ast.ListComp,
                                                ast.SetComp, ast.DictComp, ast.GeneratorExp)),
                       ast.walk(tree)))
    assert not bad
    return "AST gate: no for/while/comprehension nodes"


def main():
    print(ast_gate())
    old = load_old()
    print("controls (new engine vs brute force vs engine of %s):" % OLD_NAME)
    ctl = ((2, 6, 2, True), (2, 7, 3, True), (2, 9, 4, True), (2, 11, 5, False),
           (3, 8, 3, False), (5, 3, 1, True), (5, 4, 1, True), (5, 4, 2, True), (5, 5, 1, True),
           (5, 7, 3, False), (5, 9, 4, False), (5, 9, 5, False))
    lines = tuple(map(lambda t: control(old, *t), ctl))
    print("\n".join(lines))
    assert any(map(lambda s: "d=2" in s and ", 0 primitive" not in s, lines))
    print("d = 5 scan, shapes in increasing C(S, A); a row is printed only when the shape is "
          "complete:")
    rows = tuple(map(lambda t: shape_row(*t), shapes(range(2, 13 if DEEP else 11))))
    tot = lambda f: sum(map(f, rows))
    den = reduce(lambda a, b: a * b, map(lambda r: r[0] * r[3], rows))
    num = sum(map(lambda r: r[2] * (den // (r[0] * r[3])), rows))
    print("total: %d shapes complete, S <= %d, E[orbits] summed = %s, primitive hit orbits = %d, "
          "of which D | wordC: %d" % (len(rows), max(map(lambda r: r[0], rows)), ratio(num, den),
                                      tot(lambda r: r[4]), tot(lambda r: r[5])))
    print("peak RSS (ru_maxrss, platform units): %d" %
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    print("outcome: %s" % ("primitive words with Phi_5 | wordC EXIST (listed above)"
                           if tot(lambda r: r[4]) else
                           "no primitive word with Phi_5 | wordC in the scanned range; open, "
                           "neither a barrier nor an obstruction is claimed"))
    assert tot(lambda r: r[5]) == 0
    print("CYCLOTOMIC_PHI5_DEEP_SEARCH_LAB_ALL_PASSED")


main()
