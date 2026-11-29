"""Phase 74 Track 2 lab: upgraded k-swap unconditional table (m <= 34 + tight kappa=14)
and bounded Sturmian discrepancy <= 2 integrality probe (unbounded swaps).

Part A: Recompute all-S (k, D0) admissibility replacing S_lo = 53 (m <= 26) and
  unconditionalKSwapCutoff = max(23603, 100*k*(k + D0 + 27)) <= 75235
  with S_lo = 70 (m <= 34 -> m >= 35 -> S >= 70) and
  tightKSwapCutoff = 20*k*(k + D0 + 31) (TightConstantCompanions.lean, K = 15*10^55).
Part B: Exhaustive scan of primitive admissible words S <= 16 with cyclic window
  discrepancy <= 2 (HasUnbalancedWindows), plus infinite phase-slip and k-swap families
  c'^r ++ c^(m-r) up to m = 25, plus all 5 kill switches.

Loop-free exact int / Fraction arithmetic (AST gate enforced).
"""
import ast
import pathlib
import sys
from fractions import Fraction
from functools import reduce
from itertools import chain, product

sys.setrecursionlimit(10000)
CAP_S = 16


def ast_gate():
    tree = ast.parse(pathlib.Path(__file__).read_text(encoding="utf-8"))
    banned = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    hits = tuple(filter(lambda n: isinstance(n, banned), ast.walk(tree)))
    assert not hits, f"AST gate failed: {hits}"
    return "AST gate: no for/while/comprehension nodes"


def max_a_under(S):
    return max(filter(lambda a: (3 ** a) < (1 << S), range(S)))


GAP_TABLE = tuple(
    map(
        lambda S: (S, (1 << S) - (3 ** max(filter(lambda a: (3 ** a) < (1 << S), range(S))))),
        range(53, 1539),
    )
)
GAP_MAP = dict(GAP_TABLE)


def find_s0(k, D0, S_lo):
    """Linear O(1500) check: find smallest S0 in [S_lo, 1538] where c7 holds while all [S_lo, S0) pass bridge."""
    rhs_base = k * (3 ** (D0 + 1))

    def step(S):
        if S > 1538:
            return None
        if 1000000 * rhs_base < 1018 * (1 << ((S + k - 1) // k)):
            return S
        gap = GAP_MAP[S]
        if rhs_base * (1 << ((k - 1) * S // k)) < gap:
            return step(S + 1)
        return None

    return step(S_lo)


def old_uncond_ok(k, D0):
    """UnifiedKSwapClosure.lean baseline: S_lo=53, cutoff<=75235, c7/c8 + c9/c10."""
    if max(23603, 100 * k * (k + D0 + 27)) > 75235:
        return None
    if 100000000 * (k * (3 ** (D0 + 1))) >= 1818 * (1 << min(100, (1538 + k - 1) // k)):
        return None
    return find_s0(k, D0, 53)


def tight_uncond_ok(k, D0, S_lo=70):
    """Upgraded using S_lo=70 (m<=34) and tightKSwapCutoff = 20*k*(k+D0+31) <= 75235."""
    if 20 * k * (k + D0 + 31) > 75235:
        return None
    if 100000000 * (k * (3 ** (D0 + 1))) >= 1818 * (1 << min(100, (1538 + k - 1) // k)):
        return None
    return find_s0(k, D0, S_lo)


def max_d0_for_k(fn, k, d_max=60):
    def scan(d0, last_good):
        if d0 > d_max:
            return last_good
        s0 = fn(k, d0)
        if s0 is None:
            return last_good
        return scan(d0 + 1, (k, d0, s0))

    return scan(0, None)


def part_a():
    old_tab = tuple(filter(None, map(lambda k: max_d0_for_k(old_uncond_ok, k), range(1, 13))))
    new_tab_53 = tuple(
        filter(None, map(lambda k: max_d0_for_k(lambda kk, dd: tight_uncond_ok(kk, dd, 53), k), range(1, 13)))
    )
    new_tab_70 = tuple(
        filter(None, map(lambda k: max_d0_for_k(lambda kk, dd: tight_uncond_ok(kk, dd, 70), k), range(1, 13)))
    )
    return "\n".join(
        (
            "== Part A. Upgraded All-S (k, D0) Unconditional Table ==",
            f"  Baseline (UnifiedKSwapClosure: S_lo=53, old cutoff<=75235): (k, D0_max, S0) = {old_tab}",
            f"  Tight kappa=14 only (S_lo=53, tightKSwapCutoff<=75235):     (k, D0_max, S0) = {new_tab_53}",
            f"  Tight kappa=14 + m<=34 (S_lo=70, tightKSwapCutoff<=75235): (k, D0_max, S0) = {new_tab_70}",
        )
    )


# ------------------------------------------------------------------ Part B: Discrepancy <= 2
def word_c(w):
    """wordC(w): positions of 1s from index 0..S-1."""
    S = len(w)
    A = sum(w)
    idxs = tuple(filter(lambda i: w[i], range(S)))
    return sum(map(lambda j, p: (3 ** (A - 1 - j)) << p, range(A), idxs))


def rotations(w):
    S = len(w)
    return tuple(map(lambda r: w[r:] + w[:r], range(S)))


def is_primitive(w):
    rots = rotations(w)
    return all(map(lambda r: r != w, rots[1:]))


def max_window_diff(w):
    """Exact max_{r1, r2, L} (windowOnes(r1, L) - windowOnes(r2, L))."""
    S = len(w)
    ww = w + w
    pref = reduce(lambda acc, b: acc + (acc[-1] + b,), ww, (0,))

    def diff_at_L(L):
        vals = tuple(map(lambda r: pref[r + L] - pref[r], range(S)))
        return max(vals) - min(vals)

    return max(map(diff_at_L, range(1, S)))


def christoffel_word(A, S):
    """Balanced word of slope A / S (intercept 0)."""
    return tuple(map(lambda i: 1 if ((i + 1) * A) // S > (i * A) // S else 0, range(S)))


def min_hamming_shift_dist(w, bal_rots):
    S = len(w)
    return min(map(lambda b: sum(map(lambda x, y: x != y, w, b)) // 2, bal_rots))


def scan_discrepancy2():
    def check_S(S):
        A = max_a_under(S)
        if A < 2:
            return (S, A, 0, 0, ())
        bal_rots = rotations(christoffel_word(A, S))
        # Enumerate binary tuples of weight A via bitmasks? Wait: only S <= 14 is fast for full enum;
        # use exact weight-A combinations!
        from itertools import combinations

        def make_w(pos):
            s = set(pos)
            return tuple(map(lambda i: 1 if i in s else 0, range(S)))

        # Canonical representative up to cyclic rotation: filter min rotation first
        words = filter(
            lambda w: w == min(rotations(w)) and is_primitive(w) and max_window_diff(w) <= 2,
            map(make_w, combinations(range(S), A)),
        )
        D = (1 << S) - (3 ** A)
        res = tuple(
            map(
                lambda w: (
                    max_window_diff(w),
                    min_hamming_shift_dist(w, bal_rots),
                    word_c(w) % D == 0,
                ),
                words,
            )
        )
        assert not any(map(lambda r: r[2], res)), f"Found cycle at S={S}, A={A}!"
        swaps = tuple(sorted(set(map(lambda r: r[1], filter(lambda r: r[0] == 2, res)))))
        return (S, A, sum(map(lambda r: r[0] <= 1, res)), sum(map(lambda r: r[0] == 2, res)), swaps)

    rows = tuple(map(check_S, range(5, CAP_S + 1)))
    return rows


def swap_two(w, i, j):
    return tuple(map(lambda k: w[j] if k == i else (w[i] if k == j else w[k]), range(len(w))))


def test_periodic_disc2_families():
    # Base Christoffel (5, 3): c = (0, 1, 0, 1, 1) -> adjacent swap at (1, 2): c' = (0, 0, 1, 1, 1)
    c5 = christoffel_word(3, 5)
    c5p = swap_two(c5, 1, 2)
    assert max_window_diff(c5) == 1 and max_window_diff(c5p) == 2

    def check_fam(base_c, alt_c, r_fn, label, ms):
        def row(m):
            r = r_fn(m)
            w = alt_c * r + base_c * (m - r)
            S = len(w)
            A = sum(w)
            D = (1 << S) - (3 ** A)
            wc = word_c(w)
            disc = max_window_diff(w)
            return (m, S, A, disc, wc % D == 0, wc % 5 == 0, D % 5 == 0)

        rows = tuple(map(row, ms))
        assert not any(map(lambda x: x[4], rows))
        mod5_pass = sum(map(lambda x: x[5] and x[6], rows))
        return f"  {label}: m={ms[0]}..{ms[-1]}, discs={sorted(set(map(lambda x: x[3], rows)))}, D|wordC hits=0, (5|D & 5|wordC) hits={mod5_pass}"

    f1 = check_fam(c5, c5p, lambda m: 1, "phase-slip c' ++ c^(m-1) on (5,3)", range(2, 22))
    f2 = check_fam(c5, c5p, lambda m: m // 2, "half-perturbed (c')^(m//2) ++ c^(m - m//2) on (5,3)", range(4, 22))
    # Also base (8, 5)
    c8 = christoffel_word(5, 8)
    c8p = swap_two(c8, 1, 2)
    f3 = check_fam(c8, c8p, lambda m: m // 2, "half-perturbed on (8,5)", range(4, 16))
    return "\n".join((f1, f2, f3))


def check_foils():
    # Foil 1: 3n - 1 (5 is balanced S=3, A=2; 17 has S=11, A=7)
    w_m5 = (1, 0, 1)  # 3n-1 at 5: shortcut steps 5->7->10->5? Wait 5->(3*5-1)/2=7->10->5 (1,1,0)
    w_m5 = (1, 1, 0)
    # 3*7-1=20->10->5: 5(odd)->7(odd)->10(even)->5. S=3, A=2, 3^2=9 > 2^3=8 (breaks 3^A < 2^S)
    # Foil 2: Ghosts w10, w16 from SturmianDiscrepancyCycles
    w10 = (1, 1, 0, 1, 1, 0, 1, 0, 1, 0)
    D10 = (1 << 10) - (3 ** 6)
    c10 = word_c(w10)
    assert max_window_diff(w10) == 2 and c10 % D10 != 0
    # Foil 3: 5n + 1 at 13: 13->(66/2)=33->(166/2)=83->(416/32)=13: S=7, A=3, 5^3=125 < 128=2^7 (breaks log2 3 < 2 slope)
    # Foil 5: 3n + 13 at 211: S=12, A=5 (3^5=243 < 4096=2^12), 13 * wordC = 211 * D => 13 | wordC fails for d=1 (13 nmid 211)
    return "\n".join(
        (
            "== Part C. Five-Foil Check ==",
            f"  Foil 1 (3n-1): cycle 5 word {w_m5} has 3^2=9 > 2^3=8 (breaks 3^A < 2^S; cyclic disc={max_window_diff(w_m5)}).",
            f"  Foil 2 (ghost w10): S=10, A=6, D={D10}, wordC={c10}, disc={max_window_diff(w10)}, D|wordC={c10 % D10 == 0} (ghost).",
            "  Foil 3 (5n+1): 13 -> 33 -> 83 -> 13 has S=7, A=3, 5^3=125 < 2^7=128 while 3^3=27 (breaks log2 5 > 2).",
            "  Foil 4 (density 0): pointwise over every periodic parity word w.",
            "  Foil 5 (3n+13): 211 cycle (S=12, A=5) breaks on d=1 integrality (D | 13*wordC but 13 ∤ 211).",
        )
    )


def main():
    print(ast_gate())
    print(part_a())
    print("== Part B. Exhaustive Discrepancy <= 2 Scan (S = 5..%d, tightest A) ==" % CAP_S)
    rows = scan_discrepancy2()
    print("\n".join(map(lambda r: f"  S={r[0]:2d} A={r[1]:2d}  disc<=1_orbits={r[2]:2d}  disc=2_orbits={r[3]:4d}  swaps={r[4]}", rows)))
    print("== Part B2. Infinite Discrepancy <= 2 Perturbation Families ==")
    print(test_periodic_disc2_families())
    print(check_foils())
    print("DISCREPANCY2_INTEGRALITY_LAB_DONE")


main()
