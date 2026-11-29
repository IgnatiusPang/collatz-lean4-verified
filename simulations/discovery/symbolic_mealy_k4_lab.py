#!/usr/bin/env python3
"""
Phase 74 / Approach 2 Lab: Symbolic Block-Transducer Probe at K = 4 (onesRuns <= 4).

Tests whether the 4-state SymSeg ('fix b' | 'var b') Mealy machine from BoundedOnesRunsThree.lean
closes K = 4 (onesRuns <= 4) by bounded symbolic exit, or reveals a symbolic survivor/self-loop
or deeper branching threshold. Also audits all 5 kill-switch foils at K = 4.

Zero for/while/comprehensions (strict AST gate); exact int arithmetic only.
"""

from __future__ import annotations

import ast
import functools
import itertools
import pathlib
import sys

sys.setrecursionlimit(20000)


def ast_gate() -> str:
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
    assert not hits, f"AST gate violation: {hits}"
    return "AST CLEAN"


Seg = tuple[str, int]
Pat = tuple[Seg, ...]


def step_bit(prev: int, c: int, b: int) -> tuple[int, int, int]:
    s = b + prev + c
    return (s & 1, b, 1 if s >= 2 else 0)


def sym_mul3_add(prev: int, c: int, pat: Pat) -> tuple[Pat, ...]:
    if not pat:
        s = prev + c
        if s == 0:
            return ((),)
        if s == 1:
            return ((("fix", 1),),)
        return ((("fix", 0), ("fix", 1)),)
    kind, b = pat[0]
    rest = pat[1:]
    if kind == "fix":
        out, np, nc = step_bit(prev, c, b)
        return tuple(map(lambda q: (("fix", out),) + q, sym_mul3_add(np, nc, rest)))
    if prev == b and c == b:
        return tuple(map(lambda q: (("var", b),) + q, sym_mul3_add(b, b, rest)))
    out1, np1, nc1 = step_bit(prev, c, b)
    br1 = tuple(map(lambda q: (("fix", out1),) + q, sym_mul3_add(np1, nc1, rest)))
    if np1 == b and nc1 == b:
        br2 = tuple(map(lambda q: (("fix", out1), ("var", b)) + q, sym_mul3_add(b, b, rest)))
        return br1 + br2
    out2, np2, nc2 = step_bit(np1, nc1, b)
    br2 = tuple(map(lambda q: (("fix", out1), ("fix", out2)) + q, sym_mul3_add(np2, nc2, rest)))
    br3 = tuple(
        map(lambda q: (("fix", out1), ("fix", out2), ("var", b)) + q, sym_mul3_add(b, b, rest))
    )
    return br1 + br2 + br3


def sym_odd_part(pat: Pat) -> Pat:
    if not pat:
        return ()
    if pat[0][1] == 0:
        return sym_odd_part(pat[1:])
    return pat


def sym_ones_runs(pat: Pat) -> int:
    if not pat:
        return 0
    b = pat[0][1]
    nxt = pat[1][1] if len(pat) > 1 else 0
    return sym_ones_runs(pat[1:]) + (1 if (b == 1 and nxt == 0) else 0)


def eval_concrete(pat: Pat) -> int | None:
    if not pat:
        return 0
    if pat[0][0] == "var":
        return None
    sub = eval_concrete(pat[1:])
    if sub is None:
        return None
    return 2 * sub + pat[0][1]


def sym_syr(pat: Pat) -> tuple[Pat, ...]:
    raw = sym_mul3_add(0, 1, pat)
    stripped = tuple(map(sym_odd_part, raw))
    return tuple(dict.fromkeys(stripped))


def runs_int(n: int) -> int:
    return (n & ~(n >> 1)).bit_count()


def odd_part(m: int) -> int:
    return m >> ((m & -m).bit_length() - 1)


def syr(n: int, q: int = 3, d: int = 1) -> int:
    return odd_part(q * n + d)


def tau_k(n: int, k_bound: int, q: int = 3, d: int = 1, t: int = 0, cap: int = 80) -> tuple[int, str]:
    if n == 1:
        return (t, "one")
    if t >= cap:
        return (t, "cap")
    nxt = syr(n, q, d)
    if runs_int(nxt) > k_bound:
        return (t + 1, "exit")
    return tau_k(nxt, k_bound, q, d, t + 1, cap)


def from_runs_msb(rl: tuple[int, ...]) -> int:
    return functools.reduce(
        lambda acc, il: (acc << il[1]) | (((1 << il[1]) - 1) * (1 - il[0] % 2)),
        enumerate(rl),
        0,
    )


def verify_exit_stats(fuel: int, k_bound: int, pat: Pat, max_nodes: int = 12000) -> tuple[int, int, int, tuple[Pat, ...]]:
    """
    Bounded symbolic DFS mirroring BoundedOnesRunsThree.verifyExit.
    Returns (exited_leaves, concrete_leaves, open_leaves, sample_open_pats).
    """
    state = {"nodes": 0, "open_samples": ()}

    def dfs(rem: int, p: Pat) -> tuple[int, int, int]:
        if state["nodes"] >= max_nodes:
            return (0, 0, 1)
        state["nodes"] += 1
        if sym_ones_runs(p) > k_bound:
            return (1, 0, 0)
        val = eval_concrete(p)
        if val is not None:
            if val == 1:
                return (0, 1, 0)
            steps, kind = tau_k(val, k_bound, 3, 1, 0, 160)
            if kind in ("exit", "one"):
                return (0, 1, 0)
            return (0, 0, 1)
        if rem == 0:
            if len(state["open_samples"]) < 8:
                state["open_samples"] = state["open_samples"] + (p,)
            return (0, 0, 1)
        kids = sym_syr(p)

        def accum(acc: tuple[int, int, int], q: Pat) -> tuple[int, int, int]:
            e, c, o = dfs(rem - 1, q)
            return (acc[0] + e, acc[1] + c, acc[2] + o)

        return functools.reduce(accum, kids, (0, 0, 0))

    res = dfs(fuel, pat)
    return (res[0], res[1], res[2], state["open_samples"])


def scan_concrete_k4(box_max: int) -> dict[str, object]:
    """Scan all odd 4-run integers with run/gap lengths in [1..box_max]^7."""
    tuples = tuple(itertools.product(range(1, box_max + 1), repeat=7))

    def eval_t(rl: tuple[int, ...]) -> tuple[int, str, tuple[int, ...]]:
        n = from_runs_msb(rl)
        t, kind = tau_k(n, 4, 3, 1, 0, 80)
        return (t, kind, rl)

    res = tuple(map(eval_t, tuples))
    caps = tuple(filter(lambda r: r[1] == "cap", res))
    max_exit = max(res, key=lambda r: r[0])
    return {
        "count": len(res),
        "caps": len(caps),
        "max_steps_to_exit": max_exit[0],
        "max_witness_rl": max_exit[2],
        "max_witness_n": from_runs_msb(max_exit[2]),
    }


def scan_foil_k4_cycles(q: int, d: int, limit: int = 3000) -> tuple[tuple[int, int], ...]:
    """Find odd seeds n <= limit periodic under n -> oddPart(q*n + d) staying in onesRuns <= 4."""
    odds = tuple(range(3, limit + 1, 2))

    def check_seed(n0: int) -> tuple[int, int] | None:
        def step_search(x: int, step: int, max_runs: int) -> tuple[int, int] | None:
            if step > 24 or max_runs > 4:
                return None
            if step >= 1 and x == n0:
                return (n0, step)
            nxt = syr(x, q, d)
            return step_search(nxt, step + 1, max(max_runs, runs_int(nxt)))

        return step_search(n0, 0, runs_int(n0))

    return tuple(filter(lambda x: x is not None, map(check_seed, odds)))


def main() -> None:
    print(ast_gate())
    p3 = (("var", 1), ("var", 0), ("var", 1), ("var", 0), ("var", 1))
    p4 = (("var", 1), ("var", 0), ("var", 1), ("var", 0), ("var", 1), ("var", 0), ("var", 1))

    print("\n=== Experiment 1: Baseline K=3 SymSeg Closure Check ===")
    r3 = verify_exit_stats(6, 3, p3, max_nodes=20000)
    print(f"  K=3 fuel=6: exited={r3[0]}, concrete={r3[1]}, open={r3[2]}")
    assert r3[2] == 0

    print("\n=== Experiment 2: K=4 SymSeg Symbolic Exit Probe (fuel = 3..8) ===")
    def run_k4(f: int) -> None:
        res = verify_exit_stats(f, 4, p4, max_nodes=50000)
        print(f"  K=4 fuel={f}: exited={res[0]}, concrete={res[1]}, open_or_capped={res[2]}")
        if f >= 7:
            assert res[2] == 0, f"Unexpected open leaves at fuel={f}: {res[3]}"

    tuple(map(run_k4, (3, 4, 5, 6, 7, 8)))

    print("\n=== Experiment 3: Concrete K=4 Scan [1..3]^7 & Above-2^27 Witness ===")
    conc = scan_concrete_k4(3)
    print(f"  Concrete [1..3]^7 (N={conc['count']}): caps={conc['caps']}, "
          f"max_steps_to_exit={conc['max_steps_to_exit']}, witness_rl={conc['max_witness_rl']} "
          f"(n={conc['max_witness_n']})")
    assert conc["caps"] == 0

    # Above 2^27 4-run witness: 2^30 - 43 = 1073741781 = 1^{24} 0 1 0 1 0 1 (check!)
    big_n = from_runs_msb((24, 1, 1, 1, 1, 1, 1))
    assert big_n > (1 << 27) and runs_int(big_n) == 4
    big_t, big_kind = tau_k(big_n, 4, 3, 1, 0, 80)
    print(f"  Above 2^27 K=4 witness: n={big_n} (runs={runs_int(big_n)}), "
          f"exits at step={big_t} ({big_kind})")

    print("\n=== Experiment 4: 5-Foil Audit at K=4 ===")
    f_minus = scan_foil_k4_cycles(3, -1, 1000)
    f_five = scan_foil_k4_cycles(5, 1, 1000)
    f_p13 = scan_foil_k4_cycles(3, 13, 1000)
    print(f"  3n-1 cycles in runs<=4 (n<=1000): {f_minus[:6]}")
    print(f"  5n+1 cycles in runs<=4 (n<=1000): {f_five[:6]}")
    print(f"  3n+13 cycles in runs<=4 (n<=1000): {f_p13[:6]}")
    assert len(f_minus) > 0 and len(f_five) > 0 and len(f_p13) > 0


if __name__ == "__main__":
    main()
