#!/usr/bin/env python3
"""
Loop-free exact lab: one-step OVERFLOW-DROP shield extension at window W = 20 (Wall 3, Side A + B).

Setting (generalised map T_{a,b}(n) = oddPart(a n + b); (3,1) Syracuse, (3,-1) and (5,1) foils):
  n = 2^W u + r, r odd, y_j = T^j(r), S_j = v2-sum of the first j steps of r.
  While S_j < W the valuations of n and r agree, so for EVERY u >= 0 (no parity condition on u):
      T^j(n) = 2^(W - S_j) a^j u + y_j.
  Window shield (existing sieve): some k with S_k < W, a^k < 2^S_k,
      y_k < r + 2^W - 2^(W - S_k) a^k   =>  T^k(n) < n for all u >= 1.
  First overflow step t (S_(t-1) < W <= S_t), D = 2^(W - S_(t-1)), D | a y_(t-1) + b, q = (a y_(t-1) + b) / D:
      a T^(t-1)(n) + b = D (a^t u + q)   =>   T^t(n) = oddPart(a^t u + q) = (a^t u + q) / 2^e,
      e = v2(a^t u + q)  -- the ONLY u-dependent quantity (u = u_e mod 2^(e+1) fixes e).
  The drop needs no control of e: T^t(n) <= a^t u + q, so
      (SIMPLE)  a^t <= 2^W  and  a^t + q < 2^W + r   =>   T^t(n) < n for all u >= 1,
      (BOUND)   a^t <  2^W  =>  T^t(n) < n for all u > (q - r) / (2^W - a^t),
      (EXACT)   T^t(n) < n for all u >= 1  <=>  a^t < 2^W and for every e >= 0 the least u >= 1
                with v2(a^t u + q) = e satisfies a^t u + q < 2^e (2^W u + r).

Side A: recompute the 31,731 unshielded residues and the SIMPLE / EXACT subsets.
Side B: N-realisability triage -- every residue outside EXACT gets an explicit integer u >= 1 with
        T^t(n) >= n; residues inside SIMPLE are re-verified by direct iteration.
Foils: 3n-1 (5, 17), 5n+1 (13, 17), ghost 5/7 <-> 11/7, density.

Run from the repository root:
  python simulations/discovery/overflow_drop_shield_w20_lab.py [--emit-lean OUT_PATH]
"""

import ast
from fractions import Fraction
from functools import reduce
from itertools import product
import pathlib
import re
import sys
import time

W20 = 20
SHARD = 512
PROBE_US = tuple(range(1, 65)) + ((1 << 7) + 1, (1 << 40) + 1, (1 << 40) + 2, (1 << 70) + 3)


def val2(n):
    return (n & -n).bit_length() - 1


def step(a, b, n):
    return (a * n + b) >> val2(a * n + b)


def iter_map(a, b, k, n):
    return reduce(lambda x, _: step(a, b, x), range(k), n)


def shield_step(a, b, W, r):
    """Least k >= 1 passing the window shield for residue r mod 2^W, or 0 (unshielded)."""

    def go(x, s, p, k):
        m = a * x + b
        v = val2(m)
        y, s2, p2 = m >> v, s + v, a * p
        return 0 if s2 >= W else (
            k + 1 if (p2 < (1 << s2) and y < r + ((1 << W) - (1 << (W - s2)) * p2)) else go(y, s2, p2, k + 1))

    return go(r, 0, 1, 0)


def overflow_data(a, b, W, r):
    """(t, q): first overflow step and q = (a y_(t-1) + b) / 2^(W - S_(t-1))."""

    def go(x, s, j):
        m = a * x + b
        v = val2(m)
        return (j + 1, m >> (W - s)) if s + v >= W else go(m >> v, s + v, j + 1)

    return go(r, 0, 0)


def least_u(P, q, e):
    """Least u >= 1 with v2(P u + q) = e (P odd)."""
    mod = 1 << (e + 1)
    u0 = (((1 << e) - q) * pow(P, -1, mod)) % mod
    return u0 if u0 >= 1 else mod


def simple_ok(a, W, r, t, q):
    return a ** t <= (1 << W) and a ** t + q < (1 << W) + r


def failing_e(a, W, r, t, q):
    """All e whose least-u class member violates a^t u + q < 2^e (2^W u + r); needs a^t < 2^W."""
    P, M = a ** t, 1 << W
    return list(filter(lambda e: P * least_u(P, q, e) + q >= (1 << e) * (M * least_u(P, q, e) + r),
                       range(q.bit_length() + 1)))


def exact_ok(a, W, r, t, q):
    return a ** t < (1 << W) and not failing_e(a, W, r, t, q)


def u_bound(a, W, r, t, q):
    """Least U >= 1 with a^t u + q < 2^W u + r for all u >= U (needs a^t < 2^W)."""
    return max(1, (q - r) // ((1 << W) - a ** t) + 1)


def counter_u(a, W, r, t, q):
    """Explicit u >= 1 with T^t(2^W u + r) >= 2^W u + r, for r outside EXACT."""
    P, M = a ** t, 1 << W
    return (least_u(P, q, 0) + (1 << 8)) if P > M else least_u(P, q, failing_e(a, W, r, t, q)[0])


def profile(a, b, W):
    odds = range(1, 1 << W, 2)
    unsh = list(filter(lambda r: shield_step(a, b, W, r) == 0, odds))
    data = list(map(lambda r: (r,) + overflow_data(a, b, W, r), unsh))
    simple = list(filter(lambda d: simple_ok(a, W, *d), data))
    exact = list(filter(lambda d: exact_ok(a, W, *d), data))
    small = list(filter(lambda d: a ** d[1] < (1 << W), data))
    return unsh, data, simple, exact, small


def check_affine(a, b, W, d, u):
    """T^t(n) = oddPart(a^t u + q) by direct iteration; returns (n, T^t(n))."""
    r, t, q = d
    n = (1 << W) * u + r
    raw = a ** t * u + q
    N = iter_map(a, b, t, n)
    assert N == raw >> val2(raw), (a, b, r, u)
    return n, N


def lean_tables():
    """Residue sets certified by the two existing Lean sieves (parsed from the Lean sources)."""
    cert = pathlib.Path("CollatzLean/AdaptiveCarrySieve20Cert.lean").read_text(encoding="utf-8")
    kids = list(map(int, re.findall(r"\d+", " ".join(re.findall(r"\[([^\]]*)\]", cert)))))
    src = pathlib.Path("CollatzLean/WindowShieldedSieve16.lean").read_text(encoding="utf-8")
    chunks = dict(map(lambda m: (int(m[0]), list(map(int, re.findall(r"\d+", m[1])))),
                      re.findall(r"def w16Chunk(\d+) : List Nat :=\s*\[([^\]]*)\]", src)))

    def w16_witness(j):
        row = chunks[j // 1024]
        cell = row[(j % 1024) // 64] if (j % 1024) // 64 < len(row) else 0
        return (cell // 32 ** (j % 64)) % 32

    return kids, w16_witness


def side_a(unsh, data, simple, exact, small):
    kids, w16_witness = lean_tables()
    kid_res = set(map(lambda e: e // 32, kids))
    lean_unsh = list(filter(lambda r: w16_witness((r % 65536) // 2) == 0 and r not in kid_res, range(1, 1 << W20, 2)))
    assert len(kids) == 14733 and len(kid_res) == 14733
    assert lean_unsh == unsh, "lab predicate disagrees with the Lean sieve tables"
    print(f"  unshielded odd residues mod 2^20 (recomputed from the shield definition) = {len(unsh)}; "
          f"identical as a set to the Lean tables (w16Witness parent = 0 and not in w20Children): {lean_unsh == unsh}")
    ts = sorted(set(map(lambda d: d[1], data)))
    print(f"  first-overflow step t over the unshielded set: min {ts[0]}, max {ts[-1]}; 3^t < 2^20 iff t <= 12")
    print(f"  3^t < 2^20 on {len(small)} residues; SIMPLE (3^t <= 2^20 and 3^t + q < 2^20 + r) on {len(simple)}; "
          f"EXACT (drop at step t for every u >= 1) on {len(exact)}")
    assert set(simple) <= set(exact) <= set(small)
    print(f"  EXACT minus SIMPLE = {len(exact) - len(simple)} residues (drop for all u >= 1 only thanks to a forced extra halving)")
    by_t = reduce(lambda acc, d: {**acc, d[1]: acc.get(d[1], 0) + 1}, simple, {})
    print(f"  SIMPLE split by t: {sorted(by_t.items())}")
    return lean_unsh


def side_b(data, simple, exact, small):
    a, b, W = 3, 1, W20
    # (1) every SIMPLE residue: direct iteration on 68 upper blocks, including n > 2^27, 2^60, 2^90
    rows = list(map(lambda p: check_affine(a, b, W, p[0], p[1]), product(simple, PROBE_US)))
    assert all(map(lambda nn: nn[1] < nn[0], rows))
    print(f"  SIMPLE: {len(rows)} (r, u) pairs re-iterated exactly, affine form and drop hold on all; failures = 0")
    # (2) every residue outside EXACT: explicit integer counterexample to the overflow-step drop
    exact_set = set(exact)
    outside = list(filter(lambda d: d not in exact_set, data))
    wit = list(map(lambda d: check_affine(a, b, W, d, counter_u(a, W, *d)), outside))
    assert all(map(lambda nn: nn[1] >= nn[0], wit))
    big = len(list(filter(lambda nn: nn[0] > (1 << 27), wit)))
    print(f"  outside EXACT: {len(outside)} residues, each with an explicit u >= 1 where T^t(n) >= n "
          f"({big} of the witnesses have n > 2^27) => the overflow-step drop is FALSE for them as an all-u statement")
    # (3) residues with 3^t < 2^20 outside SIMPLE: drop holds from an explicit bound on
    late = list(filter(lambda d: d not in set(simple), small))
    real_bounds = sorted(map(lambda d: u_bound(a, W, *d), late))
    bounds = real_bounds or [1]
    chk = list(map(lambda d: check_affine(a, b, W, d, u_bound(a, W, *d)), late))
    assert all(map(lambda nn: nn[1] < nn[0], chk))
    below = len(list(filter(lambda U: U <= 128, real_bounds)))
    print(f"  3^t < 2^20 but not SIMPLE: {len(late)} residues; drop for all u >= U(r) = floor((q - r)/(2^20 - 3^t)) + 1, "
          f"U min/median/max = {bounds[0]}/{bounds[len(bounds) // 2]}/{bounds[-1]}; U <= 128 (n >= 2^27 suffices) on {below}")
    return len(outside), len(late), below


def cycle_foil(a, b, cycle, name, W):
    lo = min(cycle)
    assert all(map(lambda i: step(a, b, cycle[i]) == cycle[(i + 1) % len(cycle)], range(len(cycle))))
    small_ws = list(filter(lambda w: (1 << w) <= lo, range(1, 12)))

    def small_row(w):
        r = lo % (1 << w)
        t, q = overflow_data(a, b, w, r)
        return (w, shield_step(a, b, w, r) == 0, simple_ok(a, w, r, t, q), exact_ok(a, w, r, t, q))

    rows = list(map(small_row, small_ws))
    # soundness: a genuine cycle minimum with u >= 1 can sit neither in a shielded nor in an overflow-drop class
    assert all(map(lambda row: row[1] and not row[2] and not row[3], rows))
    r = lo % (1 << W)
    t, q = overflow_data(a, b, W, r)
    k = shield_step(a, b, W, r)
    print(f"  {name}: cycle {cycle}, minimum {lo}; windows 2^w <= {lo} (u >= 1): w in {small_ws} all unshielded and not "
          f"overflow-drop (as soundness forces); at W = {W} (u = 0, below threshold): window-shield step = {k}, "
          f"t = {t}, a^t < 2^W: {a ** t < (1 << W)}, SIMPLE = {simple_ok(a, W, r, t, q)}, EXACT = {exact_ok(a, W, r, t, q)}")
    return k, simple_ok(a, W, r, t, q), exact_ok(a, W, r, t, q)


def foil_counts(a, b, W, name):
    unsh, data, simple, exact, small = profile(a, b, W)
    print(f"  {name}: unshielded {len(unsh)} of {1 << (W - 1)}; a^t < 2^W on {len(small)}; SIMPLE {len(simple)}; EXACT {len(exact)}")
    return unsh, simple, exact


def ghost_foil(unsh, simple):
    cyc = (Fraction(5, 7), Fraction(11, 7))

    def step_q(x):
        y = 3 * x + 1
        return y / (1 << val2(abs(y.numerator)))

    assert step_q(cyc[0]) == cyc[1] and step_q(cyc[1]) == cyc[0]

    def row(x):
        r = x.numerator * pow(x.denominator, -1, 1 << W20) % (1 << W20)
        u = (x - r) / (1 << W20)
        return (str(x), r, shield_step(3, 1, W20, r), r in set(map(lambda d: d[0], simple)), u.denominator, u < 0)

    rows = list(map(row, cyc))
    print("  ghost cycle 5/7 <-> 11/7 of 3n+1: (x, residue mod 2^20, window-shield step, in SIMPLE, denominator of u, u < 0):")
    print("\n".join(map(lambda r: f"    {r}", rows)))
    assert all(map(lambda r: r[4] == 7 and r[5], rows))
    return rows


def emit_lean(simple, out_path):
    entries = list(map(lambda d: 32 * d[0] + d[1], simple))
    shards = list(map(lambda i: entries[i:i + SHARD], range(0, len(entries), SHARD)))

    def block(ix):
        body = ", ".join(map(str, shards[ix]))
        return f"def overflowDropShard{ix} : List Nat :=\n  [{body}]\n"

    bounds = [0] + list(map(lambda s: s[-1] // 32, shards))
    text = "\n".join(map(block, range(len(shards))))
    pathlib.Path(out_path).write_text(text, encoding="utf-8")
    print(f"  emitted {len(entries)} entries in {len(shards)} shards to the requested path; "
          f"shard lengths = {list(map(len, shards))}; running bounds = {bounds}")


def verify_ast_clean(path_str):
    tree = ast.parse(pathlib.Path(path_str).read_text(encoding="utf-8"))
    banned = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    hits = list(filter(lambda node: isinstance(node, banned), ast.walk(tree)))
    assert not hits, f"AST loop/comprehension violation: {hits}"
    print("AST_CLEAN")


def main():
    t_start = time.time()
    verify_ast_clean(__file__)

    print("== Side A: 3n+1, W = 20 ==")
    unsh, data, simple, exact, small = profile(3, 1, W20)
    side_a(unsh, data, simple, exact, small)
    first = simple[0]
    print(f"  first SIMPLE residue: r = {first[0]}, t = {first[1]}, q = {first[2]}, 3^t = {3 ** first[1]}; "
          f"non-vacuity n = 2^20 * 129 + r = {(1 << 20) * 129 + first[0]}, T^t(n) = {iter_map(3, 1, first[1], (1 << 20) * 129 + first[0])}")

    print("== Side B: N-realisability triage of 'for every upper block' ==")
    n_out, n_late, n_below = side_b(data, simple, exact, small)
    print(f"  rigorous count for the all-u >= 1 one-step shield: SIMPLE = {len(simple)} (closed-form certificate), "
          f"EXACT = {len(exact)}; newly shielded classes leave {len(unsh) - len(simple)} (SIMPLE) / "
          f"{len(unsh) - len(exact)} (EXACT) unshielded; density {524288 - len(unsh) + len(simple)} / 524288 (SIMPLE)")

    print("== Foil 1: 3n-1 (sign) ==")
    m_unsh, m_simple, m_exact = foil_counts(3, -1, W20, "3n-1 at W = 20")
    print(f"  the residue COUNTS are sign-blind (3n-1: {len(m_unsh)} unshielded, {len(m_simple)} overflow-drop; "
          f"3n+1: {len(unsh)}, {len(simple)}): the count survives the -1 foil, so it is a density fact, not a cycle exclusion; "
          f"same residue SET: {set(m_unsh) == set(unsh)}")
    f5 = cycle_foil(3, -1, [5, 7], "3n-1", W20)
    f17 = cycle_foil(3, -1, [17, 25, 37, 55, 41, 61, 91], "3n-1", W20)
    assert f5 == (0, False, False) and f17 == (0, False, False)
    assert 5 in set(m_unsh) and 17 in set(m_unsh)
    plus5 = (shield_step(3, 1, W20, 5), shield_step(3, 1, W20, 17))
    assert min(plus5) > 0
    print(f"  sign test: residues 5 and 17 mod 2^20 are window-shielded for 3n+1 (steps {plus5}) but unshielded and not "
          f"overflow-drop for 3n-1 (a 3n-1 cycle has 3^k > 2^S, so neither shield inequality can hold on its class)")

    print("== Foil 2: 5n+1 (slope) ==")
    foil_counts(5, 1, W20, "5n+1 at W = 20")
    cycle_foil(5, 1, [13, 33, 83], "5n+1", W20)
    cycle_foil(5, 1, [17, 43, 27], "5n+1", W20)
    print("  note: a +1-type cycle has a^k < 2^S, so the class of its minimum IS shielded once 2^W exceeds it; the cycle "
          "survives only because its minimum has u = 0 (below the 2^W threshold). The shield is a statement about n >= 2^W.")

    print("== Foil 3: ghost ==")
    ghost_foil(unsh, simple)
    print("  the drop inequality (2^W - 3^t) u > q - r uses u in N with u >= 1 (archimedean size and positivity of the "
          "upper block); a Z[1/7] ghost has a non-integer negative u, so a shielded residue class says nothing about it.")

    print("== Foil 4: density ==")
    print(f"  shielding {len(simple)} more classes raises the shielded density from 492557/524288 to "
          f"{524288 - len(unsh) + len(simple)}/524288; this only restricts the residue of a cycle minimum, "
          f"it does not exclude cycles or zero-density outliers in the remaining {len(unsh) - len(simple)} classes.")

    args = sys.argv[1:]
    emit = list(map(lambda i: args[i + 1], filter(lambda i: args[i] == "--emit-lean", range(len(args) - 1))))
    list(map(lambda p: emit_lean(simple, p), emit))

    print(f"elapsed {time.time() - t_start:.1f}s")
    print("OVERFLOW_DROP_SHIELD_W20_LAB_DONE")


if __name__ == "__main__":
    main()
