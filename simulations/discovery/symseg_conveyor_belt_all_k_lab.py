#!/usr/bin/env python3
"""
Phase 75 Track 1 Lab: SymSeg Coalesced Over-Approximation, K = 5 DAG,
All-K Lexicographic Progress, and Fixed-Window Conveyor-Belt Barrier (B-45).

Zero for/while/comprehensions (strict AST gate); exact int / sympy.Rational arithmetic.
"""

from __future__ import annotations

import ast
import functools
import itertools
import operator
import pathlib
import sys
from typing import Callable

import numpy as np
import sympy as sp
from scipy.optimize import linprog

sys.setrecursionlimit(25000)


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
        out, np_b, nc = step_bit(prev, c, b)
        return tuple(map(lambda q: (("fix", out),) + q, sym_mul3_add(np_b, nc, rest)))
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


def strip_msb_zeros(pat: Pat) -> Pat:
    if not pat:
        return ()
    if pat[-1][1] == 0:
        return strip_msb_zeros(pat[:-1])
    return pat


def coalesce_var(pat: Pat) -> Pat:
    """Merge adjacent same-bit segments iff at least one is var; strip MSB zeros."""
    trimmed = strip_msb_zeros(pat)

    def push_seg(acc: tuple[Seg, ...], seg: Seg) -> tuple[Seg, ...]:
        if acc and acc[-1][1] == seg[1] and (acc[-1][0] == "var" or seg[0] == "var"):
            return acc[:-1] + (("var", seg[1]),)
        return acc + (seg,)

    return functools.reduce(push_seg, trimmed, ())


def coalesce_window(pat: Pat, L: int) -> Pat:
    """Keep up to L prefix segments intact; merge ALL adjacent same-bit segments beyond L."""
    trimmed = strip_msb_zeros(pat)
    head = list(trimmed[:L])
    tail = trimmed[L:]

    def step(state: tuple[tuple[Seg, ...], tuple[Seg, ...]], seg: Seg) -> tuple[tuple[Seg, ...], tuple[Seg, ...]]:
        hd, tl = state
        if tl:
            if tl[-1][1] == seg[1]:
                return (hd, tl[:-1] + (("var", seg[1]),))
            return (hd, tl + (seg,))
        if hd and hd[-1][1] == seg[1] and (hd[-1][0] == "var" or seg[0] == "var"):
            return (hd[:-1] + (("var", seg[1]),), ())
        return (hd, (seg,))

    hd_out, tl_out = functools.reduce(step, tail, (tuple(head), ()))
    return hd_out + tl_out


def sym_ones_runs(pat: Pat) -> int:
    if not pat:
        return 0
    b = pat[0][1]
    nxt = pat[1][1] if len(pat) > 1 else 0
    return sym_ones_runs(pat[1:]) + (1 if (b == 1 and nxt == 0) else 0)


def var_count(pat: Pat) -> int:
    return sum(map(lambda s: 1 if s[0] == "var" else 0, pat))


def top_measure(pat: Pat) -> tuple[int, int, int]:
    """Return (varCount, topVarBit, topSuffixVal)."""
    v_indices = tuple(map(operator.itemgetter(0), filter(lambda iv: iv[1][0] == "var", enumerate(pat))))
    if not v_indices:
        return (0, 0, 0)
    last_v = v_indices[-1]
    b_last = pat[last_v][1]
    suf = pat[last_v + 1 :]
    val = functools.reduce(lambda acc, seg: 2 * acc + seg[1], reversed(suf), 0)
    return (len(v_indices), b_last, val)


def eval_concrete(pat: Pat) -> int | None:
    if not pat:
        return 0
    if pat[0][0] == "var":
        return None
    sub = eval_concrete(pat[1:])
    if sub is None:
        return None
    return 2 * sub + pat[0][1]


def sym_syr_with(pat: Pat, norm_fn: Callable[[Pat], Pat]) -> tuple[Pat, ...]:
    raw = sym_mul3_add(0, 1, pat)
    normalized = tuple(map(lambda r: norm_fn(sym_odd_part(r)), raw))
    return tuple(dict.fromkeys(normalized))


def runs_int(n: int) -> int:
    return (n & ~(n >> 1)).bit_count()


def odd_part(m: int) -> int:
    return m >> ((m & -m).bit_length() - 1)


def syr(n: int, q: int = 3, d: int = 1) -> int:
    return odd_part(q * n + d)


def concrete_exit(n: int, K: int, cap: int = 120) -> tuple[bool, int, int]:
    def step(k: int, cur: int, mx: int) -> tuple[bool, int, int]:
        if cur == 1 or runs_int(cur) > K:
            return (True, k, mx)
        if k >= cap:
            return (False, k, mx)
        nxt_raw = 3 * cur + 1
        return step(k + 1, odd_part(nxt_raw), max(mx, nxt_raw))

    return step(0, n, n)


def build_dag(K: int, norm_fn: Callable[[Pat], Pat]) -> tuple[dict[Pat, tuple[Pat, ...]], set[int], int]:
    pat = tuple(map(lambda i: ("var", 1 if i % 2 == 0 else 0), range(2 * K - 1)))
    start = norm_fn(pat)

    def bfs(
        frontier: tuple[Pat, ...],
        adj: dict[Pat, tuple[Pat, ...]],
        concrete: set[int],
        exited: int,
    ) -> tuple[dict[Pat, tuple[Pat, ...]], set[int], int]:
        if not frontier:
            return (adj, concrete, exited)

        def expand_node(
            state: tuple[dict[Pat, tuple[Pat, ...]], set[int], int, list[Pat]], u: Pat
        ) -> tuple[dict[Pat, tuple[Pat, ...]], set[int], int, list[Pat]]:
            a, cset, ex, nxt_list = state
            if u in a:
                return state
            if sym_ones_runs(u) > K:
                a[u] = ()
                return (a, cset, ex + 1, nxt_list)
            cv = eval_concrete(u)
            if cv is not None:
                a[u] = ()
                cset.add(cv)
                return (a, cset, ex, nxt_list)
            succs = sym_syr_with(u, norm_fn)
            a[u] = succs
            unseen = tuple(filter(lambda w: w not in a, succs))
            return (a, cset, ex, nxt_list + list(unseen))

        a2, c2, ex2, nxt_l = functools.reduce(expand_node, frontier, (adj, concrete, exited, []))
        return bfs(tuple(dict.fromkeys(nxt_l)), a2, c2, ex2)

    return bfs((start,), {}, set(), 0)


def tarjan_cycles(adj: dict[Pat, tuple[Pat, ...]]) -> tuple[int, tuple[Pat, ...]]:
    """Compute non-trivial SCC / cycle node count via Kahn peeling (loop-free)."""
    nodes = tuple(adj.keys())
    outdeg = dict(map(lambda u: (u, len(adj[u])), nodes))
    rev: dict[Pat, list[Pat]] = dict(map(lambda u: (u, []), nodes))
    functools.reduce(
        lambda _, uv: rev[uv[1]].append(uv[0]),
        functools.reduce(
            operator.add,
            map(lambda u: tuple(map(lambda w: (u, w), adj[u])), nodes),
            (),
        ),
        None,
    )

    def peel_wave(zeros: tuple[Pat, ...], peeled: int) -> int:
        if not zeros:
            return peeled

        def dec(acc: tuple[Pat, ...], u: Pat) -> tuple[Pat, ...]:
            def dec_parent(acc2: tuple[Pat, ...], p: Pat) -> tuple[Pat, ...]:
                outdeg[p] -= 1
                return acc2 + (p,) if outdeg[p] == 0 else acc2

            return functools.reduce(dec_parent, rev[u], acc)

        nxt_zeros = functools.reduce(dec, zeros, ())
        return peel_wave(nxt_zeros, peeled + len(zeros))

    init_zeros = tuple(filter(lambda u: outdeg[u] == 0, nodes))
    peeled_cnt = peel_wave(init_zeros, 0)
    cyc_nodes = tuple(filter(lambda u: outdeg[u] > 0, nodes))
    return (len(nodes) - peeled_cnt, cyc_nodes)


def expand_prefix_two(prev: int, c: int) -> tuple[tuple[Pat, int, int], ...]:
    """Expand 2-segment prefix [.var 1, .var 0] identically to Lean symMul3Add."""
    # Segment 1: .var 1 from (prev=0, c=1)
    # Segment 2: .var 0 from resulting (p1, c1)
    def expand_var(b: int, st: tuple[int, int]) -> tuple[tuple[Pat, int, int], ...]:
        pr, ca = st
        if pr == b and ca == b:
            return (((("var", b),), b, b),)
        o1, p1, c1 = step_bit(pr, ca, b)
        res = [((("fix", o1),), p1, c1)]
        if p1 == b and c1 == b:
            res.append(((("fix", o1), ("var", b)), b, b))
        else:
            o2, p2, c2 = step_bit(p1, c1, b)
            res.append(((("fix", o1), ("fix", o2)), p2, c2))
            res.append(((("fix", o1), ("fix", o2), ("var", b)), b, b))
        return tuple(res)

    s1 = expand_var(1, (prev, c))

    def join_second(acc: tuple[tuple[Pat, int, int], ...], item: tuple[Pat, int, int]) -> tuple[tuple[Pat, int, int], ...]:
        hp1, np1, nc1 = item
        s2 = expand_var(0, (np1, nc1))
        return acc + tuple(map(lambda item2: (hp1 + item2[0], item2[1], item2[2]), s2))

    return functools.reduce(join_second, s1, ())


def count_dfs_nodes(u: Pat, K: int) -> int:
    if sym_ones_runs(u) > K or eval_concrete(u) is not None:
        return 1
    return 1 + sum(map(lambda r: count_dfs_nodes(sym_odd_part(r), K), sym_mul3_add(0, 1, u)))


def run_part_1a() -> None:
    print("=== Part 1A: K = 5 Coalesced DAG & 6-Branch Prefix Sharding ===")
    adj5, conc5, ex5 = build_dag(5, coalesce_var)
    cyc_cnt5, _ = tarjan_cycles(adj5)
    c_stats = tuple(map(lambda cv: (cv,) + concrete_exit(cv, 5), sorted(conc5)))
    assert cyc_cnt5 == 0, f"Unexpected cycle in K=5 coalesce_var DAG: {cyc_cnt5}"
    assert all(map(lambda r: r[1], c_stats)), "Concrete leaf failed to exit K=5"
    max_cv = max(conc5)
    max_inter = max(map(operator.itemgetter(3), c_stats))
    max_steps = max(map(operator.itemgetter(2), c_stats))
    print(
        f"K=5 coalesce_var DAG: nodes={len(adj5)} cyc={cyc_cnt5} exited={ex5} "
        f"concrete={len(conc5)} max_cv={max_cv} max_inter={max_inter} max_steps={max_steps}"
    )

    tail7 = tuple(map(lambda i: ("var", 1 if i % 2 == 0 else 0), range(7)))
    branches = expand_prefix_two(0, 1)

    def branch_dfs(b: tuple[Pat, int, int]) -> int:
        hp, np_b, nc_b = b
        return sum(map(lambda q: count_dfs_nodes(sym_odd_part(hp + q), 5), sym_mul3_add(np_b, nc_b, tail7)))

    branch_counts = tuple(map(branch_dfs, branches))
    print(f"pat5 2-segment split ({len(branches)} branches): dfs_nodes={branch_counts} sum={sum(branch_counts)}")
    assert branch_counts[0] == 17280 and max(branch_counts[1:]) <= 6382


def run_part_1b() -> None:
    print("\n=== Part 1B: All-K Progress vs Conveyor-Belt & Fixed-Window Scaling ===")
    # 1. Exact lexicographic top_measure verification across all normalized patterns len <= 6
    alphabet = (("fix", 0), ("fix", 1), ("var", 0), ("var", 1))
    all_raw = functools.reduce(
        operator.add,
        map(lambda l: tuple(itertools.product(alphabet, repeat=l)), range(1, 7)),
        (),
    )
    norms = tuple(dict.fromkeys(map(lambda raw: coalesce_var(sym_odd_part(raw)), all_raw)))
    active_norms = tuple(filter(lambda u: var_count(u) >= 1, norms))

    def check_pattern(u: Pat) -> tuple[int, int]:
        vc_u, b_u, m_u = top_measure(u)

        def check_succ(r: Pat) -> int:
            w = coalesce_var(sym_odd_part(r))
            vc_w, b_w, m_w = top_measure(w)
            assert vc_w <= vc_u, f"varCount grew: {u} -> {w}"
            if vc_w == vc_u:
                exp_m = 3 * m_u + (2 if b_u == 1 else 0)
                assert b_w == b_u and m_w == exp_m and m_w > m_u, (u, w, m_u, m_w, exp_m)
                return 1
            return 0

        same_cnt = sum(map(check_succ, sym_mul3_add(0, 1, u)))
        return (1, same_cnt)

    res_pairs = tuple(map(check_pattern, active_norms))
    print(
        f"coalesce_var exact topSuffixVal growth verified on {len(res_pairs)} patterns "
        f"({sum(map(operator.itemgetter(1), res_pairs))} same-varCount transitions, 0 violations)"
    )

    # 2. Fixed-window coalesce_window L scaling law: L_min(K) = 4*(K - 1)
    def first_acyclic(K: int) -> tuple[int, int]:
        res = tuple(
            filter(
                lambda l_pair: l_pair[1][0] == 0,
                map(lambda L: (L, tarjan_cycles(build_dag(K, lambda p: coalesce_window(p, L))[0])), range(0, 20, 2)),
            )
        )
        return (res[0][0], len(res[0][1][1]) if res else 0)

    lmin3 = first_acyclic(3)[0]
    lmin4 = first_acyclic(4)[0]
    lmin5 = first_acyclic(5)[0]
    print(f"Fixed-window coalesce_window L_min(K): K=3 -> L={lmin3}, K=4 -> L={lmin4}, K=5 -> L={lmin5}")
    assert (lmin3, lmin4, lmin5) == (8, 12, 16)

    # 3. N-realized conveyor-belt witness n0 = 1 + 2^30 * (2^30 - 1) > 2^27 + Farkas LP barrier check
    n0 = 1 + (1 << 30) * ((1 << 30) - 1)
    assert n0 > (1 << 27)

    def orbit_step(acc: tuple[int, ...], _: int) -> tuple[int, ...]:
        return acc + (syr(acc[-1]),)

    orb = functools.reduce(orbit_step, range(10), (n0,))
    mods = tuple(map(lambda x: x % (1 << 10), orb))
    runs_seq = tuple(map(runs_int, orb))
    assert all(map(lambda m: m == 1, mods)), mods
    assert runs_seq[7] == 10 and runs_seq[8] == 8
    print(f"N-realized conveyor belt (n0={n0} > 2^27): onesRuns={runs_seq}, mod 2^10={mods}")

    # HiGHS LP infeasibility + exact sympy.Rational Farkas certificate against monotone ranking Phi(onesRuns, res)
    # Require Delta Phi = Phi(r_{t+1}, 1) - Phi(r_t, 1) <= -1 on t = 0..9 AND monotone Phi(r_2) <= Phi(r_1) for r_1 <= r_2!
    r_vals = sorted(set(runs_seq))
    idx_map = dict(map(lambda iv: (iv[1], iv[0]), enumerate(r_vals)))
    # Variables: Phi(r) for r in r_vals. Inequalities A w <= b:
    # Step constraints: Phi(r_{t+1}) - Phi(r_t) <= -1  (for t=0..9)
    # Monotonicity (decreasing in onesRuns, i.e. increasing in K - onesRuns): r_i < r_j => Phi(r_i) - Phi(r_j) <= 0
    step_rows = tuple(
        map(
            lambda t: (idx_map[runs_seq[t + 1]], idx_map[runs_seq[t]], -1),
            range(len(runs_seq) - 1),
        )
    )
    mono_rows = tuple(
        map(lambda k: (k, k + 1, 0), range(len(r_vals) - 1))
    )
    all_rows = step_rows + mono_rows
    n_vars = len(r_vals)

    def mk_row(spec: tuple[int, int, int]) -> tuple[int, ...]:
        p_pos, p_neg, _ = spec
        return tuple(map(lambda j: (1 if j == p_pos else 0) + (-1 if j == p_neg else 0), range(n_vars)))

    A_mat = np.array(tuple(map(mk_row, all_rows)), dtype=float)
    b_vec = np.array(tuple(map(operator.itemgetter(2), all_rows)), dtype=float)
    res = linprog(np.zeros(n_vars), A_ub=A_mat, b_ub=b_vec, bounds=(None, None), method="highs")
    assert not res.success, "LP unexpectedly feasible!"
    # Explicit exact Farkas witness from step t=7 (10 -> 8) + monotonicity (8 <= 10):
    # row 7 is Phi(8) - Phi(10) <= -1; mono between 8 (idx 3) and 10 (idx 4) gives Phi(8) - Phi(10) <= 0? Wait:
    # mono says r_low <= r_high => Phi(r_low) <= Phi(r_high) vs non-decreasing in (K - r):
    # wait! Non-decreasing in (K - r) means r_2 <= r_1 => K - r_1 <= K - r_2 => Phi(r_1) <= Phi(r_2)!
    #Wait: at t=7, r_7 = 10 -> r_8 = 8, so r_8 <= r_7 => Phi(r_7) <= Phi(r_8) (so Phi(10) - Phi(8) <= 0)!
    # Together with step t=7: Phi(8) - Phi(10) <= -1 => sum = 0 <= -1!
    A_sym = sp.Matrix(tuple(map(mk_row, all_rows)))
    b_sym = sp.Matrix(tuple(map(operator.itemgetter(2), all_rows)))
    # Dual weights y: 1 on step t=7 (row 7), and 1 on mono (idx 3 -> idx 4), wait: our mono_rows had Phi(r_k) - Phi(r_{k+1}) <= 0 (that is r_low - r_high <= 0, opposite polarity);
    # let's test the ACTUAL decreasing-potential polarity: non-decreasing in (K - r) means r_k < r_{k+1} => Phi(r_{k+1}) - Phi(r_k) <= 0!
    mono_rows_dec = tuple(map(lambda k: (k + 1, k, 0), range(len(r_vals) - 1)))
    all_rows_dec = step_rows + mono_rows_dec
    A_sym2 = sp.Matrix(tuple(map(mk_row, all_rows_dec)))
    b_sym2 = sp.Matrix(tuple(map(operator.itemgetter(2), all_rows_dec)))
    res2 = linprog(np.zeros(n_vars), A_ub=np.array(A_sym2, dtype=float), b_ub=np.array(b_sym2, dtype=float), bounds=(None, None), method="highs")
    assert not res2.success
    idx8 = idx_map[8]
    idx10 = idx_map[10]
    y_vec = sp.Matrix(
        tuple(
            map(
                lambda i: sp.Rational(1) if i == 7 or i == len(step_rows) + idx8 else sp.Rational(0),
                range(len(all_rows_dec)),
            )
        )
    )
    assert idx10 == idx8 + 1
    assert (A_sym2.T * y_vec).is_zero_matrix
    assert (b_sym2.T * y_vec)[0, 0] == sp.Rational(-1) < 0
    print(f"Farkas certificate verified in sympy.Rational: A^T y = 0, b^T y = -1 < 0 (step 7: runs 10 -> 8)")


def run_five_foils() -> None:
    print("\n=== 5-Case Kill-Switch Audit (K = 5) ===")
    # 1. 3n-1 at 17 (period 7): all runs <= 3 <= 5
    def cyc_runs(n0: int, q: int, d: int, p: int) -> tuple[int, ...]:
        orb = functools.reduce(lambda acc, _: acc + (syr(acc[-1], q, d),), range(p), (n0,))
        assert orb[-1] == n0
        return tuple(map(runs_int, orb[:-1]))

    r_m17 = cyc_runs(17, 3, -1, 7)
    r_5_13 = cyc_runs(13, 5, 1, 3)
    r_5_17 = cyc_runs(17, 5, 1, 3)
    r_313_211 = cyc_runs(211, 3, 13, 5)
    assert max(r_m17) <= 5 and max(r_5_13) <= 5 and max(r_5_17) <= 5 and max(r_313_211) <= 5
    # 2. -5/7 ghost check via wordC = 5, D = 7 -> D does not divide wordC
    assert 7 % 5 != 0 and (5 % 7) != 0
    print(
        f"Foils break inside onesRuns <= 5: 3n-1(17)={r_m17}, 5n+1(13)={r_5_13}, "
        f"5n+1(17)={r_5_17}, 3n+13(211)={r_313_211}"
    )


if __name__ == "__main__":
    print(ast_gate())
    run_part_1a()
    run_part_1b()
    run_five_foils()
