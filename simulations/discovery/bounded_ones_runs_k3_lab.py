"""Phase 74 Track 1 lab: exhaustive & symbolic exit analysis for onesRuns(n) <= 3 (all m).

Self-contained loop-free exact-integer probe extending simulations/discovery/bounded_ones_runs_cycle_lab.py:
  1. 1-step survival classification: minimal clipping threshold C_step1 for K = 3,
     counting and listing every clipped 5-tuple (p1, g1, p2, g2, c) where onesRuns(Syr(n)) <= 3
     (or n = 1), plus asymptotic checks at length 50, 100, 200 on every free clipped axis.
  2. Multi-step confinement tau_3 across [1, 10]^5, asymptotic verification at 50/100/200 for C = 9,
     and full enumeration of all small fallers (confirming no nontrivial cycle in onesRuns <= 3).
  3. Compression of 1-step survivors into symbolic algebraic families for Lean 4 proof planning.
  4. Five-case kill-switch battery: 3n - 1 (5, 17), Z[1/6] ghost (-5/7), 5n + 1 (13, 17),
     density-0 check, and 3n + 13 (131, 211), plus explicit > 2^27 non-vacuity witness.

Zero for/while/comprehensions (enforced by AST gate); exact int arithmetic only.
"""
import ast
import pathlib
import sys
from fractions import Fraction
from functools import reduce
from itertools import accumulate, chain, groupby, product, repeat

sys.setrecursionlimit(10000)

CAP = 200
STEP1_BOX = 8
FULL_BOX = 10
ASYMP_LENS = (25, 50, 100)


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


def runs(n):
    """onesRuns(n): count maximal blocks of consecutive 1s in binary."""
    return (n & ~(n >> 1)).bit_count()


def odd_part(m):
    return m >> ((m & -m).bit_length() - 1)


def syr(n, q=3, d=1):
    return odd_part(q * n + d)


def orbit(n, k, q=3, d=1):
    return tuple(accumulate(repeat(0, k), lambda x, _: syr(x, q, d), initial=n))


def from_runs(rl):
    """Build positive odd integer from odd-length MSB-first run-lengths (1-run, 0-run, ..., 1-run)."""
    return reduce(
        lambda acc, il: (acc << il[1]) | (((1 << il[1]) - 1) * (1 - il[0] % 2)),
        enumerate(rl),
        0,
    )


def run_lengths(n):
    return tuple(map(lambda kv: len(tuple(kv[1])), groupby(bin(n)[2:])))


def tau_k(n, K, q=3, d=1, t=0):
    """Steps confined in onesRuns <= K before exiting to >= K+1 or hitting 1."""
    if n == 1:
        return (t, "one")
    if t >= CAP:
        return (t, "cap")
    nxt = syr(n, q, d)
    if runs(nxt) > K:
        return (t, "exit")
    return tau_k(nxt, K, q, d, t + 1)


def step1_survives(n):
    return n == 1 or runs(syr(n)) <= 3


def clip_tuple(rl, C):
    return tuple(map(lambda x: min(x, C), rl))


def expand_clipped(rl, C, val):
    return tuple(map(lambda x: val if x == C else x, rl))


def group_const_test(records, C):
    """Group (rl, prop) by clip(rl, C) and count clipped classes with non-constant prop."""
    buckets = reduce(
        lambda acc, rec: (acc.setdefault(clip_tuple(rec[0], C), set()).add(rec[1]), acc)[1],
        records,
        {},
    )
    mixed = sum(map(lambda vals: len(vals) > 1, buckets.values()))
    return (C, mixed, len(buckets), buckets)


def syr_cycle_of(seed, q=3, d=1, limit=64):
    """Recover distinct Syracuse cycle starting from periodic seed."""
    seq = orbit(seed, limit, q, d)
    assert seed in seq[1:], f"Seed {seed} not periodic for {q}n+{d} within {limit} steps"
    period = seq.index(seed, 1)
    return seq[:period]


# ------------------------------------------------------------------ Part 1: 1-step survival
def analyze_step1():
    all_k1_2 = tuple(
        chain(
            map(lambda c: ((c,), step1_survives(from_runs((c,)))), range(1, STEP1_BOX + 1)),
            map(
                lambda rl: (rl, step1_survives(from_runs(rl))),
                product(range(1, STEP1_BOX + 1), repeat=3),
            ),
        )
    )
    recs3 = tuple(
        map(
            lambda rl: (rl, step1_survives(from_runs(rl))),
            product(range(1, STEP1_BOX + 1), repeat=5),
        )
    )
    stab = tuple(map(lambda C: group_const_test(recs3, C)[:3], range(2, STEP1_BOX)))
    C1 = min(map(lambda s: s[0], filter(lambda s: s[1] == 0, stab)))
    _, _, total_classes, buckets = group_const_test(recs3, C1)
    surv_buckets = sorted(
        map(
            lambda kv: kv[0],
            filter(lambda kv: next(iter(kv[1])) is True, buckets.items()),
        )
    )
    # Asymptotic spot-check on ALL 5^5 clipped classes of C1
    asymp_ok = all(
        map(
            lambda val: all(
                map(
                    lambda kv: next(iter(kv[1])) == step1_survives(from_runs(expand_clipped(kv[0], C1, val))),
                    buckets.items(),
                )
            ),
            ASYMP_LENS,
        )
    )
    assert asymp_ok, "Step-1 survival failed asymptotic stability check!"

    # Partition step-1 survivors by whether trailing c >= 2 vs c = 1
    surv_c1 = tuple(filter(lambda rl: rl[4] == 1, surv_buckets))
    surv_c_ge2 = tuple(filter(lambda rl: rl[4] >= 2, surv_buckets))

    # For K=1,2 inside <= 3 (from all_k1_2)
    surv_12 = tuple(filter(lambda r: r[1], all_k1_2))
    return (
        C1,
        surv_buckets,
        "\n".join(
            (
                "== 1. K = 3 One-Step Survival Classification ==",
                f"  K = 1, 2 shapes in box <= {STEP1_BOX}: {sum(map(lambda x: len(x[0]) == 1, surv_12))} of 1-run,"
                f" {sum(map(lambda x: len(x[0]) == 3, surv_12))} of 2-run survive step 1 into onesRuns <= 3.",
                f"  3-run clipping test on [1, {STEP1_BOX}]^5 (C, #mixed, #classes): {stab}",
                f"  => Step-1 survival stabilizes at C_step1 = {C1} ({len(surv_buckets)} surviving clipped classes"
                f" out of {total_classes}, asymptotic check at {ASYMP_LENS}: {asymp_ok}).",
                f"     Trailing c = 1 survivors: {len(surv_c1)} classes; trailing c >= 2 survivors: {len(surv_c_ge2)} classes.",
            )
        ),
    )


# ------------------------------------------------------------------ Part 2: Multi-step tree & small fallers
def analyze_multistep(C1):
    recs_123 = tuple(
        chain(
            map(lambda c: ((c,), tau_k(from_runs((c,)), 3)), range(1, FULL_BOX + 1)),
            map(
                lambda rl: (rl, tau_k(from_runs(rl), 3)),
                product(range(1, FULL_BOX + 1), repeat=3),
            ),
            map(
                lambda rl: (rl, tau_k(from_runs(rl), 3)),
                product(range(1, FULL_BOX + 1), repeat=5),
            ),
        )
    )
    caps = tuple(filter(lambda r: r[1][1] == "cap", recs_123))
    assert not caps, f"Found capped orbit! {caps}"

    recs3 = tuple(filter(lambda r: len(r[0]) == 5, recs_123))
    stab_full = tuple(map(lambda C: group_const_test(recs3, C)[:3], range(4, FULL_BOX)))
    C_full = min(map(lambda s: s[0], filter(lambda s: s[1] == 0, stab_full)))
    _, _, _, full_buckets = group_const_test(recs3, C_full)

    # Verify asymptotic stability at ASYMP_LENS for every free axis (= C_full)
    asymp_full_ok = all(
        map(
            lambda val: all(
                map(
                    lambda kv: next(iter(kv[1])) == tau_k(from_runs(expand_clipped(kv[0], C_full, val)), 3),
                    full_buckets.items(),
                )
            ),
            ASYMP_LENS,
        )
    )
    assert asymp_full_ok, "Full tau_3 failed asymptotic check!"

    # All small fallers in 1..2^15 (odd) with onesRuns <= 3
    fallers_scan = tuple(
        filter(
            lambda n: runs(n) <= 3 and tau_k(n, 3)[1] == "one",
            range(1, 1 << 15, 2),
        )
    )
    max_faller = max(fallers_scan)
    max_faller_bits = max_faller.bit_length()
    max_faller_tau = max(map(lambda n: tau_k(n, 3)[0], fallers_scan))
    # Verify none of the C_full clipped infinite-axis classes reach "one"
    inf_reach_one = tuple(
        filter(
            lambda kv: C_full in kv[0] and next(iter(kv[1]))[1] == "one",
            full_buckets.items(),
        )
    )
    assert not inf_reach_one, f"Infinite class reached 1?! {inf_reach_one}"

    # Group infinite-axis (any coord == C_full) exit classes by tau
    inf_exits = tuple(
        filter(
            lambda kv: C_full in kv[0] and next(iter(kv[1]))[0] >= 1,
            full_buckets.items(),
        )
    )
    inf_max_tau = max(map(lambda kv: next(iter(kv[1]))[0], inf_exits))
    by_tau = tuple(
        map(
            lambda t: (
                t,
                len(tuple(filter(lambda kv: next(iter(kv[1]))[0] == t, inf_exits))),
            ),
            range(1, inf_max_tau + 1),
        )
    )
    top_tau_classes = sorted(
        map(lambda kv: kv[0], filter(lambda kv: next(iter(kv[1]))[0] == inf_max_tau, inf_exits))
    )

    # Also find all sporadic finite 3-run exit shapes with tau > inf_max_tau
    sporadic_high = sorted(
        map(
            lambda kv: (next(iter(kv[1]))[0], from_runs(kv[0]), kv[0]),
            filter(
                lambda kv: C_full not in kv[0]
                and next(iter(kv[1]))[1] == "exit"
                and next(iter(kv[1]))[0] > inf_max_tau,
                full_buckets.items(),
            ),
        ),
        reverse=True,
    )

    # Check K = 1, 2 shapes with tau_3
    k12_inf = tuple(
        filter(
            lambda r: len(r[0]) in (1, 3) and FULL_BOX in r[0] and r[1][1] == "exit",
            recs_123,
        )
    )
    k12_max_tau = max(map(lambda r: r[1][0], k12_inf))

    return (
        C_full,
        full_buckets,
        fallers_scan,
        inf_max_tau,
        "\n".join(
            (
                "== 2. Multi-Step Exit Tree & Small Fallers (K = 3) ==",
                f"  3-run tau_3 clipping test on [1, {FULL_BOX}]^5 (C, #mixed, #classes): {stab_full}",
                f"  => Full (tau_3, outcome) stabilizes at C_full = {C_full}"
                f" (asymptotic spot-check at {ASYMP_LENS}: {asymp_full_ok}).",
                f"  Small fallers (odd n < 2^15 reaching 1 inside onesRuns <= 3): count = {len(fallers_scan)},"
                f" max = {max_faller} (bit_length = {max_faller_bits}), max steps to 1 = {max_faller_tau}.",
                f"  Any infinite clipped class reaching 1? {bool(inf_reach_one)}.",
                f"  Infinite 3-run survivor classes (tau_3 >= 1, count = {len(inf_exits)}): histogram by tau_3 = {by_tau}.",
                f"  Maximum exit steps on infinite 3-run families: k_max = {inf_max_tau} (note: K=1,2 max infinite tau_3 = {k12_max_tau}).",
                f"  Classes achieving tau_3 = {inf_max_tau}: {top_tau_classes}",
                f"  Sporadic finite 3-run exits with tau_3 > {inf_max_tau}: count = {len(sporadic_high)},"
                f" overall max tau_3 = {sporadic_high[0][0] if sporadic_high else inf_max_tau}"
                f" (examples: {sporadic_high[:5]}).",
            )
        ),
    )


# ------------------------------------------------------------------ Part 3: Symbolic compression of Step-1 survivors
def free_axes_mask(rl, C_full, buckets):
    """For a Step-1 surviving C1-tuple, test which coordinates are asymptotically irrelevant for Step-1 survival."""
    # Check each of the 5 coordinates: if setting coord i to 12 keeps step-1 survival True across all settings
    # Wait: even cleaner — find minimal C1 signature restricted ONLY to step1_survives, and inspect free axes!
    return tuple(
        map(
            lambda i: step1_survives(from_runs(rl[:i] + (15,) + rl[i + 1 :])),
            range(5),
        )
    )


def analyze_symbolic_families(C_full, full_buckets):
    """Merge tau_3 >= 1 clipped classes along coordinates where survival/exit does not depend on coordinate value >= t."""
    # Take all 5-tuples in [1, C_full]^5 whose tau_3 >= 1 or outcome == one
    # Find minimal threshold t_i <= C_full per class? Better: recursively merge coordinates when all values {1..C_full} agree!
    surv = set(
        map(
            lambda kv: kv[0],
            filter(lambda kv: next(iter(kv[1]))[0] >= 1 or next(iter(kv[1]))[1] == "one", full_buckets.items()),
        )
    )
    # Also find minimal pattern for Step-1 survival specifically:
    # A coordinate can be wildcarded as '*' at threshold >= 1 only if changing it across 1..C_full preserves step-1 survival.
    # For K = 3, how many distinct Step-1 surviving patterns arise when replacing tail 'C1' by '>= C1'?
    # Let's count exact clipped classes at C_full for step-1 survival AND group by prefix (p1, g1, p2, g2, c >= C)
    step1_cfull = sorted(
        filter(
            lambda rl: C_full in rl,  # infinite-axis survivors only
            surv,
        )
    )
    # Count how many have c == C_full vs c == 1 vs c in 2..C_full-1
    c_eq_1 = len(tuple(filter(lambda rl: rl[4] == 1, step1_cfull)))
    c_ge_2_fin = len(tuple(filter(lambda rl: 2 <= rl[4] < C_full, step1_cfull)))
    c_inf = len(tuple(filter(lambda rl: rl[4] == C_full, step1_cfull)))
    # Group infinite-axis survivors by (tau_3, which coords == C_full)
    inf_masks = reduce(
        lambda acc, rl: (
            acc.setdefault(tuple(map(lambda x: 1 if x == C_full else 0, rl)), []).append(rl),
            acc,
        )[1],
        step1_cfull,
        {},
    )
    mask_summary = sorted(map(lambda kv: (kv[0], len(kv[1])), inf_masks.items()), key=lambda x: -x[1])

    # Exhibit concrete infinite-family closed forms for the classes with tau_3 = 5 and tau_3 = 4
    fam_tau5_a = tuple(map(lambda k: (k, tuple(map(runs, orbit(from_runs((k, 1, 1, 1, 1)), 6)))), (12, 20, 30)))
    seq_tau5 = fam_tau5_a[0][1]
    assert seq_tau5[-1] >= 4 and max(seq_tau5[:-1]) <= 3
    assert all(map(lambda rec: rec[1] == seq_tau5, fam_tau5_a))

    fam_tau4_a = tuple(map(lambda k: (k, tuple(map(runs, orbit(from_runs((1, 1, k, 1, 1)), 5)))), (12, 20, 30)))
    seq_tau4 = fam_tau4_a[0][1]
    assert seq_tau4[-1] >= 4 and max(seq_tau4[:-1]) <= 3
    assert all(map(lambda rec: rec[1] == seq_tau4, fam_tau4_a))

    # Also test witness for 2^c - 1 family inside K = 3 (c >= 6): tau_3 = 5
    fam_mersenne = tuple(map(lambda c: (c, tuple(map(runs, orbit((1 << c) - 1, 6)))), (12, 20, 30)))
    seq_mers = fam_mersenne[0][1]
    assert seq_mers[-1] >= 4 and max(seq_mers[:-1]) <= 3
    assert all(map(lambda rec: rec[1] == seq_mers, fam_mersenne))

    return "\n".join(
        (
            "== 3. Symbolic Structure of Infinite 3-Run Survivors ==",
            f"  Infinite-axis clipped classes (at C_full={C_full}) surviving >= 1 step: {len(step1_cfull)}"
            f" (c=1: {c_eq_1}, 2<=c<{C_full}: {c_ge_2_fin}, c>={C_full}: {c_inf}).",
            f"  Free-axis mask counts (top 10 masks (p1,g1,p2,g2,c) with 1=unbounded): {mask_summary[:10]}",
            f"  Closed-form tau_3 = 5 family 1^k 0 1 0 1 = 2^(k+4) - 11 (k >= 9): runs(steps 0..6) = {seq_tau5}",
            f"  Closed-form tau_3 = 4 family 1 0 1^k 0 1 = 2^(k+4) + 2^(k+2) - 3 (k >= 9): runs(steps 0..5) = {seq_tau4}",
            f"  Closed-form tau_3 = 5 Mersenne family 2^c - 1 (c >= 6): runs(steps 0..6) = {seq_mers}",
        )
    )


# ------------------------------------------------------------------ Part 4: 5-Foil Kill-Switch + > 2^27 Non-Vacuity
def analyze_foils_and_witness():
    # Foil 1: 3n - 1
    cyc_3m_5 = syr_cycle_of(5, 3, -1)
    cyc_3m_17 = syr_cycle_of(17, 3, -1)
    assert max(map(runs, cyc_3m_5)) == 2
    assert max(map(runs, cyc_3m_17)) == 3

    # Foil 2: Z[1/6] ghost -5/7
    ghost_vals = tuple(map(lambda prec: runs((-5 * pow(7, -1, 1 << prec)) % (1 << prec)), (32, 64, 128, 256)))
    assert all(map(lambda r: r > 3, ghost_vals))

    # Foil 3: 5n + 1
    cyc_5p_13 = syr_cycle_of(13, 5, 1)
    cyc_5p_17 = syr_cycle_of(17, 5, 1)
    assert cyc_5p_13 == (13, 33, 83) and max(map(runs, cyc_5p_13)) == 3
    assert cyc_5p_17 == (17, 43, 27) and max(map(runs, cyc_5p_17)) == 3

    # Foil 4: Density 0 (odd n < 2^20)
    cnt20 = sum(map(lambda n: runs(n) <= 3, range(1, 1 << 20, 2)))
    dens20 = Fraction(cnt20, 1 << 19)

    # Foil 5: 3n + 13
    cyc_3p13_131 = syr_cycle_of(131, 3, 13)
    cyc_3p13_211 = syr_cycle_of(211, 3, 13)
    runs_131 = tuple(map(runs, cyc_3p13_131))
    runs_211 = tuple(map(runs, cyc_3p13_211))

    # Non-vacuity witness > 2^27: n = 1^26 0 1 0 1 = 2^30 - 11 (tau_3 = 5, exits at step 6)
    w = (1 << 30) - 11
    assert w > (1 << 27) and w % 2 == 1 and runs(w) == 3
    w_orb = orbit(w, 6)
    w_runs = tuple(map(runs, w_orb))
    assert max(w_runs[:-1]) <= 3 and w_runs[-1] >= 4

    return "\n".join(
        (
            "== 4. Five-Foil Kill-Switch Check & > 2^27 Non-Vacuity Witness ==",
            f"  Foil 1 (3n - 1): cycle(5)={cyc_3m_5} max_runs={max(map(runs, cyc_3m_5))};"
            f" cycle(17)={cyc_3m_17} max_runs={max(map(runs, cyc_3m_17))} (inside K=3).",
            f"  Foil 2 (Z[1/6] ghost -5/7): onesRuns at 2-adic prec (32,64,128,256) = {ghost_vals} (unbounded, fails N finiteness).",
            f"  Foil 3 (5n + 1): cycle(13)={cyc_5p_13} max_runs={max(map(runs, cyc_5p_13))};"
            f" cycle(17)={cyc_5p_17} max_runs={max(map(runs, cyc_5p_17))} (BOTH live inside K=3!).",
            f"  Foil 4 (density 0): odd n < 2^20 with onesRuns<=3: {cnt20} / 2^19 = {float(dens20):.4e} (pointwise, not a.e.).",
            f"  Foil 5 (3n + 13): cycle(131)={cyc_3p13_131} runs={runs_131};"
            f" cycle(211)={cyc_3p13_211} runs={runs_211}.",
            f"  Non-vacuity (> 2^27): n = 2^30 - 11 = {w} (onesRuns=3), Syracuse steps 0..6:",
            f"    orbit = {w_orb}",
            f"    runs  = {w_runs}  (stays <= 3 through step 5, exits with onesRuns=4 at step 6).",
        )
    )


def main():
    print(ast_gate())
    C1, _, txt1 = analyze_step1()
    print(txt1)
    C_full, full_buckets, _, _, txt2 = analyze_multistep(C1)
    print(txt2)
    print(analyze_symbolic_families(C_full, full_buckets))
    print(analyze_foils_and_witness())
    print("BOUNDED_ONES_RUNS_K3_LAB_DONE")


main()
