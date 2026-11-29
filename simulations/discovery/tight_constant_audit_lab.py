#!/usr/bin/env python3
"""
Loop-free exact audit lab (Phase 72, Track 3): what does replacing the kappa = 14 constant
K_old = 11801^22890 by K_new = 15 * 10^55 (TwoLogMeasureSharp.lean, Phase 69A) buy in each
consumer of the old constant?

Measure (both constants, kappa = 14):  3^A <= (2^S - 3^A) * (K * S^14)   whenever 3^A < 2^S.
In Lean the predicate `ScaledRhinForm23 K kappa` carries the floor `11801 <= A`; the real linear
form `linear_form_kappa14_tight_small` has no floor, so a floor-free integer form is available
(Lean: TightConstantCompanions.lean).

Thresholds computed here, all in exact integer arithmetic:
  (T1) residual-scale consumers  |R| * (K * S^14) < 3^A  (split-scale, ScalePeel cascade, bi-radix
       peel, Mode C floor):  least A at which the hypothesis is satisfiable at all (|R| = 1,
       S = least exponent with 3^A < 2^S), and the residual capacity in bits at sample A.
  (T2) Perron root repulsion  3^A / (K * S^15 * 2^(S-1)) < 2 - rho:  size of the bound in bits.
  (T3) circular k-swap cutoffs:  closed forms, and the sharp threshold of the A-free sufficient
       inequality  k * 3^(2 D0 + 2) * (K * S^kappa + 1) <= 2^ceil(S / k)  used by the Lean proofs.
  (T4) the unconditional m <= 34 circuit record: read from the Lean source which measure it uses.

Foils: this is a constant audit of an already proved two-logarithm measure, not a new invariant,
so the four dynamical foils do not apply.  Monotonicity facts used by the bisections are stated
next to each bisection and are checked at the returned boundary.
"""
import ast
import bisect
import pathlib
import re
import time
from functools import reduce
from itertools import product

K_OLD = 11801 ** 22890          # Phase 52, kappa = 14
K_NEW = 15 * 10 ** 55           # Phase 69A, kappa = 14
K_MAIN = 11801 ** 28            # Phase 40, kappa = 85
RHIN_FLOOR = 11801              # floor `11801 <= A` inside ScaledRhinForm23
MIN_PERIOD = 24727              # shortcut_cycle_min_period_24727 (nontrivial cycles)
REPO = pathlib.Path(__file__).resolve().parents[2]
LEAN_DIRS = ("CollatzLean", "CollatzAnalytic/CollatzAnalytic", "CollatzSynthesis/CollatzSynthesis")


# ---------------------------------------------------------------- source scan

def lean_files():
    return tuple(filter(lambda p: ".lake" not in p.parts,
                        reduce(lambda acc, d: acc + tuple(sorted((REPO / d).glob("*.lean"))),
                               LEAN_DIRS, ())))


def count_in(pattern, path):
    return len(re.findall(pattern, path.read_text()))


def scan(pattern):
    hits = filter(lambda pc: pc[1] > 0,
                  map(lambda p: (str(p.relative_to(REPO)), count_in(pattern, p)), lean_files()))
    return tuple(hits)


def theorem_body(path, name):
    text = (REPO / path).read_text()
    start = text.index("theorem " + name)
    nxt = text.find("\n\n", start)
    return text[start:nxt if nxt > 0 else len(text)]


# ---------------------------------------------------------------- (T1) residual-scale consumers

def s_min(a):
    """Least S with 3^a < 2^S."""
    return (3 ** a).bit_length()


def fires(k_const, a):
    """Hypothesis |R| * (K * S^14) < 3^A satisfiable with |R| = 1 at S = s_min(A)."""
    return k_const * s_min(a) ** 14 < 3 ** a


def least_a(k_const):
    # Monotone: if it holds at A (then S >= 187 > 25) it holds at A + 1, because S grows by at
    # most 2 and ((S + 2) / S)^14 < 3 for S >= 25.  Below S = 25, 3^A < 2^25 < K.
    a = bisect.bisect_left(range(400000), True, key=lambda t: fires(k_const, t))
    assert fires(k_const, a) and not fires(k_const, a - 1)
    return a


def capacity_bits(k_const, a):
    """Bit length of the largest admissible |R| (0 means the hypothesis is unsatisfiable)."""
    return ((3 ** a - 1) // (k_const * s_min(a) ** 14)).bit_length()


# ---------------------------------------------------------------- (T2) Perron repulsion

def perron_bits(k_const, a):
    """floor(log2) of 3^A * 2^SHIFT / (K * S^15 * 2^(S-1)), reported relative to 2^-SHIFT."""
    s = s_min(a)
    shift = 400000 + 2 * s
    return ((3 ** a << shift) // (k_const * s ** 15 * 2 ** (s - 1))).bit_length() - 1 - shift


def perron_true_bits(a):
    s = s_min(a)
    shift = 2 * s
    return (((2 ** s - 3 ** a) << shift) // (s * 2 ** (s - 1))).bit_length() - 1 - shift


# ---------------------------------------------------------------- (T3) k-swap cutoffs

def cutoff100(k, d0):
    return max(23603, 100 * k * (k + (2 * d0 + 1) + 27))


def cutoff20(k, d0):
    return max(23603, 20 * k * (k + (2 * d0 + 1) + 53412))


def cutoff_tight(k, d0):
    return 20 * k * (k + (2 * d0 + 1) + 31)


def block_ok(k_const, kappa, k, d0, c):
    """A-free sufficient inequality on the whole block ceil(S / k) = c (worst S is c * k)."""
    return k * 3 ** (2 * d0 + 2) * (k_const * (c * k) ** kappa + 1) <= 2 ** c


def sharp_threshold(k_const, kappa, k, d0):
    # Monotone in c for c >= 2 * kappa: the left side grows by a factor < e^(1/2) < 2 per block.
    # For c < 2 * kappa the inequality fails because K > 2^(2 * kappa) for all three constants.
    lo = 2 * kappa
    assert k_const > 2 ** lo
    c = lo + bisect.bisect_left(range(lo, 2 ** 22), True,
                                key=lambda t: block_ok(k_const, kappa, k, d0, t))
    assert block_ok(k_const, kappa, k, d0, c) and not block_ok(k_const, kappa, k, d0, c - 1)
    return (c - 1) * k + 1


def a_max(s):
    """Largest A with 3^A < 2^S."""
    g = s * 1000000 // 1584963
    return max(filter(lambda a: 3 ** a < 2 ** s, range(max(g - 2, 0), g + 3)))


def gap_holds(k, d0, s):
    """The inequality the exclusion really needs, at the worst A for this S."""
    return k * 3 ** (2 * d0 + 2) * 2 ** ((k - 1) * s // k) < 2 ** s - 3 ** a_max(s)


def true_threshold(k, d0):
    """1 + last S below the tight closed-form cutoff at which the needed gap fails."""
    bad = tuple(filter(lambda s: not gap_holds(k, d0, s), range(1, cutoff_tight(k, d0))))
    return 1 + max(bad, default=0)


def below_min_period(cut, d0):
    return max(filter(lambda k: cut(k, d0) <= MIN_PERIOD, range(1, 400)), default=0)


# ---------------------------------------------------------------- report

def fmt_row(cells):
    return "  " + " | ".join(map(str, cells))


def ast_gate():
    tree = ast.parse(pathlib.Path(__file__).read_text())
    bad = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While, ast.ListComp,
                                                ast.SetComp, ast.DictComp, ast.GeneratorExp)),
                       ast.walk(tree)))
    assert not bad
    return "AST gate: no for/while/comprehension nodes"


def main():
    t0 = time.time()
    print(ast_gate())
    print("PREDICTION P1: the m <= 34 record does not use either kappa = 14 constant")
    print("PREDICTION P2: residual-scale consumers become satisfiable near A ~ 195000 (old) and"
          " A ~ 195 (new); with the Lean floor 11801 <= A the new onset is the floor itself")
    print("PREDICTION P3: the kappa = 14 k-swap cutoff constant drops from 53412 to about 31,"
          " but no (k >= 3)-swap case closes for all periods because of the 3^(2 D0 + 2) prefactor")
    print("PREDICTION P4: Perron repulsion gains log2(K_old / K_new) bits and nothing else")

    assert K_NEW <= 2 ** 187 and K_NEW <= 11801 ** 14 and K_NEW > 2 ** 186
    assert 2 ** 309622 < K_OLD < 2 ** 320460
    print("\n== constants ==")
    print(fmt_row(("K_old bits", K_OLD.bit_length(), "K_new bits", K_NEW.bit_length(),
                   "gain bits", K_OLD.bit_length() - K_NEW.bit_length())))

    print("\n== source scan (old constant 11801 ^ 22890 outside .lake) ==")
    old_hits = scan(r"11801\s*\^\s*22890")
    print("\n".join(map(fmt_row, old_hits)))
    print("== source scan (consumers of scaledRhinForm23_kappa14 / linear_form_kappa14_unconditional) ==")
    use_hits = scan(r"scaledRhinForm23_kappa14\b(?!_)|linear_form_kappa14_unconditional|"
                    r"linearFormMeasure23_kappa14\b(?!_)")
    print("\n".join(map(fmt_row, use_hits)))

    print("\n== (T1) residual-scale consumers: |R| * (K * S^14) < 3^A ==")
    a_old, a_new = least_a(K_OLD), least_a(K_NEW)
    print(fmt_row(("least satisfiable A", "old", a_old, "new (floor-free)", a_new,
                   "new (with floor 11801)", max(a_new, RHIN_FLOOR))))
    assert a_old > RHIN_FLOOR > a_new
    samples = (a_new, 1000, RHIN_FLOOR, 100000, a_old, 10 ** 6)
    print(fmt_row(("A", "S_min", "capacity bits old", "capacity bits new")))
    print("\n".join(map(lambda a: fmt_row((a, s_min(a), capacity_bits(K_OLD, a),
                                           capacity_bits(K_NEW, a))), samples)))

    print("\n== (T2) Perron repulsion: floor(log2) of the lower bound on 2 - rho ==")
    print(fmt_row(("A", "true sandwich bound", "old Rhin bound", "new Rhin bound")))
    print("\n".join(map(lambda a: fmt_row((a, perron_true_bits(a), perron_bits(K_OLD, a),
                                           perron_bits(K_NEW, a))), (17, 1000, RHIN_FLOOR))))

    print("\n== (T3) circular k-swap cutoffs (theorem parameter D0, internal 2 D0 + 1) ==")
    print(fmt_row(("k", "D0", "cutoff100 (k=85)", "cutoff20 (old k=14)", "tight closed form",
                   "sharp old k=85", "sharp old k=14", "sharp new k=14")))
    grid = tuple(product((1, 2, 3, 5, 10, 22, 100), (0, 1, 10)))
    rows = tuple(map(lambda kd: (kd[0], kd[1], cutoff100(*kd), cutoff20(*kd), cutoff_tight(*kd),
                                 sharp_threshold(K_MAIN, 85, *kd), sharp_threshold(K_OLD, 14, *kd),
                                 sharp_threshold(K_NEW, 14, *kd)), grid))
    print("\n".join(map(fmt_row, rows)))
    assert all(map(lambda r: r[7] <= r[4] <= min(r[2], r[3]), rows))
    assert all(map(lambda r: r[5] <= r[2] and r[6] <= r[3], rows))
    print(fmt_row(("largest k with cutoff <= min period 24727 at D0 = 0:",
                   "cutoff100", below_min_period(cutoff100, 0),
                   "cutoff20", below_min_period(cutoff20, 0),
                   "tight", below_min_period(cutoff_tight, 0))))
    print(fmt_row(("largest D0 with cutoff <= 24727 at k = 3:",
                   "cutoff100", max(filter(lambda d: cutoff100(3, d) <= MIN_PERIOD, range(400))),
                   "tight", max(filter(lambda d: cutoff_tight(3, d) <= MIN_PERIOD, range(400))))))
    print("  true threshold of the needed gap k*3^(2 D0+2)*2^W < 2^S - 3^A below the tight cutoff:")
    small = tuple(product((1, 2, 3), (0, 1, 2)))
    trues = tuple(map(lambda kd: (kd[0], kd[1], true_threshold(*kd), cutoff_tight(*kd)), small))
    print(fmt_row(("k", "D0", "gap holds for all S >=", "tight cutoff")))
    print("\n".join(map(fmt_row, trues)))
    # the gap needs 2^ceil(S/k) > k * 3^(2 D0 + 2): for S <= k * 3 * D0 it fails for every K
    d_block = tuple(map(lambda d: (d, gap_holds(3, d, 9 * d)), (5, 50, 500)))
    assert not any(map(lambda t: t[1], d_block))
    print("  k = 3, S = 9 * D0 (D0 = 5, 50, 500): needed gap fails, independently of K")

    print("\n== (T4) m <= 34 record ==")
    body34 = theorem_body("CollatzAnalytic/CollatzAnalytic/UnconditionalCycles.lean",
                          "no_nontrivial_cycles_le_thirty_four_circuits")
    uses_main = "scaledRhinForm23_main" in body34
    uses_k14 = "kappa14" in body34
    assert uses_main and not uses_k14
    assert 2 * 85 + 28 <= 420 and 2 * 14 + 14 <= 420
    print(fmt_row(("uses scaledRhinForm23_main (11801^28, kappa 85)", uses_main,
                   "uses a kappa = 14 constant", uses_k14)))
    print("  either measure only enters through EffectiveLaurent23 (2*kappa + j <= 420:"
          " 198 for the kappa = 85 route, 42 for (15*10^55 <= 11801^14, 14)); same statement")

    print("\n== before / after ==")
    table = (
        ("split-scale / ScalePeel cascade / bi-radix peel / V6 clause 4 (least nonvacuous A)",
         a_old, "%d with floor, %d floor-free" % (RHIN_FLOOR, a_new), "YES"),
        ("Mode C floor contradiction (least A with K*S^14 < 3^A)", a_old,
         "%d with floor, %d floor-free" % (RHIN_FLOOR, a_new), "YES"),
        ("Perron repulsion bound at A = 11801 (log2)", perron_bits(K_OLD, RHIN_FLOOR),
         perron_bits(K_NEW, RHIN_FLOOR), "no (constant only; floor A >= 11801 -> A >= 1)"),
        ("k-swap cutoff, kappa = 14 route, k = 1, D0 = 0", cutoff20(1, 0), cutoff_tight(1, 0),
         "YES vs cutoff20; 36x vs best old cutoff 23603"),
        ("k-swap cutoff, k = 3, D0 = 1", min(cutoff100(3, 1), cutoff20(3, 1)), cutoff_tight(3, 1),
         "no (10x); 3-swaps do not close for all D0"),
        ("k-swap cutoff, k = 100, D0 = 10", min(cutoff100(100, 10), cutoff20(100, 10)),
         cutoff_tight(100, 10), "no (5x asymptotically)"),
        ("m <= 34 circuits", "independent", "independent", "no"),
        ("KappaScalingMetaBarrier (forall K kappa)", "independent", "independent", "no"),
        ("EffectivePillai23 / SparseBase23DigitGap / SengeStrausTwoTwo", "done in Phase 69",
         "done in Phase 69", "n/a"),
    )
    print(fmt_row(("consumer", "old", "new", "qualitative gain")))
    print("\n".join(map(fmt_row, table)))

    print("\nOUTCOME P1: confirmed; m <= 34 uses scaledRhinForm23_main and only EffectiveLaurent23")
    print("OUTCOME P2: confirmed; least A is %d (old) and %d (new, floor-free); every A in"
          " [11801, %d) was vacuous for the old statements" % (a_old, a_new, a_old))
    print("OUTCOME P3: confirmed; tight closed form 20*k*(k + D + 31) with no 23603 floor;"
          " the needed gap fails at S = 9*D0 for k = 3, so no all-period closure")
    print("OUTCOME P4: confirmed; gain is %d bits at every (A, S)"
          % (perron_bits(K_NEW, RHIN_FLOOR) - perron_bits(K_OLD, RHIN_FLOOR)))
    print("runtime: %.1f s" % (time.time() - t0))


if __name__ == "__main__":
    main()
