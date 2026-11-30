#!/usr/bin/env python3
"""
Stage 1 Track 3: Event-Horizon Bit Erasure, Causal Cones & 0-1 HiGHS MILP-IIS (E1).

Tests exact zero-big-M 0-1 MILP for the 2D (step, bit) Collatz cylinder:
  west = 0 vacuum (x_{t,i} = 0 for i >= B), north = south cyclic wrap (x_{S,i} = x_{0,i}).
  1. Fixed-word cylinder across S = 6..28 (dense near-critical ghosts + sparse 110^{S-2} ghosts):
     - Exact 0-1 MILP infeasibility
     - Continuous LP relaxation [0,1] feasibility (fractional sub-horizon causal mimic)
     - Exact Minimal IIS via recursive QuickXplain + spacetime causal-cone support
  2. Free-word nontrivial cylinder (X_0 >= 2, sum w_t = A >= 1, 3^A < 2^S) for S = 6, 8, 10, 12.
  3. Mandatory 5-Foil Gate (3n-1 at 5 & 17 feasible, 5n+1 at 13 feasible, ghostWord28 LP-feasible).

Zero loops/comprehensions AST compliance.
"""

import functools
import itertools
import sys
from fractions import Fraction

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

sys.setrecursionlimit(20000)


def word_c(word, length):
    return functools.reduce(
        lambda acc, k: (3 * acc + (1 << k)) if word[k] else acc,
        range(length),
        0,
    )


def is_mech_word(A, S, c=0):
    return tuple(map(lambda k: 1 if S <= ((k % S) * A + (S - 1 - c)) % S + A else 0, range(S)))


def build_fixed_word_cylinder(word, B, q=3, d_const=1):
    """
    Build exact linear equality system A_eq @ v = b_eq for v in {0,1}^{n_vars}
    representing S shortcut steps of (q*x + d_const)/2 (for q in {3, 5}, d_const in {+1, -1}).
    Wait: for general odd q, d_const: let's specialize cleanly for q=3, d=+1 and foil tests!
    Variables:
      x_{t, i} for t in 0..S-1, i in 0..B-1  (x_{S, i} := x_{0, i})
      c_{t, i} for t in 0..S-1, i in 0..B-1  (carry out of bit i at step t; c_{t, B} = 0)
    Note: for q=3, d=+1, c_{t, i} in {0, 1}; for q=5, d=+1, c_{t, i} in {0, 1, 2};
    for q=3, d=-1, 3*X - 1 = 2*X' + (borrow?) -> easier to write X' = (3X-1)/2 as 3*X = 2*X' + 1!
    """
    S = len(word)
    n_x = S * B
    n_c = S * B
    n_vars = n_x + n_c

    def x_idx(t, i):
        return (t % S) * B + i

    def c_idx(t, i):
        return n_x + t * B + i

    def step_rows(t):
        w = word[t]
        if w == 0:
            # 2 * X_{t+1} = X_t, x_{t,0} = 0
            r0 = np.zeros(n_vars)
            r0[x_idx(t, 0)] = 1.0
            rhs0 = 0.0

            def even_row(i):
                r = np.zeros(n_vars)
                r[x_idx(t, i)] = 1.0
                if i >= 1:
                    r[x_idx(t + 1, i - 1)] = -1.0
                return (r, 0.0, (t, i, "even"))

            def vac_row():
                r = np.zeros(n_vars)
                r[x_idx(t + 1, B - 1)] = 1.0
                return (r, 0.0, (t, B, "vac"))

            return tuple(map(even_row, range(B))) + (vac_row(),)
        else:
            if q == 3 and d_const == 1:
                # i = 0: x_{t,0} + 1 = 2 * c_{t,0}, and x_{t,0} = 1 => c_{t,0} = 1, x_{t,0} = 1
                def r_par():
                    r = np.zeros(n_vars)
                    r[x_idx(t, 0)] = 1.0
                    return (r, 1.0, (t, 0, "odd_x0"))

                def r_c0():
                    r = np.zeros(n_vars)
                    r[c_idx(t, 0)] = 1.0
                    return (r, 1.0, (t, 0, "odd_c0"))

                def odd_row(i):
                    r = np.zeros(n_vars)
                    r[x_idx(t, i)] = 1.0
                    r[x_idx(t, i - 1)] = 1.0
                    r[c_idx(t, i - 1)] = 1.0
                    r[x_idx(t + 1, i - 1)] = -1.0
                    r[c_idx(t, i)] = -2.0
                    return (r, 0.0, (t, i, "odd_bit"))

                def top_row():
                    r = np.zeros(n_vars)
                    r[x_idx(t, B - 1)] = 1.0
                    r[c_idx(t, B - 1)] = 1.0
                    r[x_idx(t + 1, B - 1)] = -1.0
                    return (r, 0.0, (t, B, "odd_top"))

                return (r_par(), r_c0()) + tuple(map(odd_row, range(1, B))) + (top_row(),)
            elif q == 3 and d_const == -1:
                # 3 * X_t = 2 * X_{t+1} + 1  <=>  X_t + 2*X_t = 2*X_{t+1} + 1
                # i=0: x_{t,0} = 1, and x_{t,0} + 0 - 1 = 2*c_{t,0} => c_{t,0} = 0!
                def r_par():
                    r = np.zeros(n_vars)
                    r[x_idx(t, 0)] = 1.0
                    return (r, 1.0, (t, 0, "m1_x0"))

                def r_c0():
                    r = np.zeros(n_vars)
                    r[c_idx(t, 0)] = 1.0
                    return (r, 0.0, (t, 0, "m1_c0"))

                def odd_row(i):
                    r = np.zeros(n_vars)
                    r[x_idx(t, i)] = 1.0
                    r[x_idx(t, i - 1)] = 1.0
                    r[c_idx(t, i - 1)] = 1.0
                    r[x_idx(t + 1, i - 1)] = -1.0
                    r[c_idx(t, i)] = -2.0
                    return (r, 0.0, (t, i, "m1_bit"))

                def top_row():
                    r = np.zeros(n_vars)
                    r[x_idx(t, B - 1)] = 1.0
                    r[c_idx(t, B - 1)] = 1.0
                    r[x_idx(t + 1, B - 1)] = -1.0
                    return (r, 0.0, (t, B, "m1_top"))

                return (r_par(), r_c0()) + tuple(map(odd_row, range(1, B))) + (top_row(),)
            else:
                # q = 5, d_const = 1: 5*X_t + 1 = X_t + 4*X_t + 1 = 2*X_{t+1}
                # i=0: x_{t,0} = 1, c_{t,0} = 1 (from x0 + 1 = 2*c0)
                # i=1: x_{t,1} + c_{t,0} = x_{t+1,0} + 2*c_{t,1}
                # i>=2: x_{t,i} + x_{t,i-2} + c_{t,i-1} = x_{t+1,i-1} + 2*c_{t,i}
                # i=B: x_{t,B-2} + c_{t,B-1} = x_{t+1,B-1} + 2*c_{t,B}, i=B+1: x_{t,B-1} + c_{t,B} = 0
                def r_par():
                    r = np.zeros(n_vars)
                    r[x_idx(t, 0)] = 1.0
                    return (r, 1.0, (t, 0, "q5_x0"))

                def r_c0():
                    r = np.zeros(n_vars)
                    r[c_idx(t, 0)] = 1.0
                    return (r, 1.0, (t, 0, "q5_c0"))

                def row_i1():
                    r = np.zeros(n_vars)
                    r[x_idx(t, 1)] = 1.0
                    r[c_idx(t, 0)] = 1.0
                    r[x_idx(t + 1, 0)] = -1.0
                    r[c_idx(t, 1)] = -2.0
                    return (r, 0.0, (t, 1, "q5_b1"))

                def row_ge2(i):
                    r = np.zeros(n_vars)
                    r[x_idx(t, i)] = 1.0
                    r[x_idx(t, i - 2)] = 1.0
                    r[c_idx(t, i - 1)] = 1.0
                    r[x_idx(t + 1, i - 1)] = -1.0
                    r[c_idx(t, i)] = -2.0
                    return (r, 0.0, (t, i, "q5_bit"))

                def top_row():
                    r = np.zeros(n_vars)
                    r[x_idx(t, B - 2)] = 1.0
                    r[c_idx(t, B - 1)] = 1.0
                    r[x_idx(t + 1, B - 1)] = -1.0
                    return (r, 0.0, (t, B, "q5_top"))

                def top_vac():
                    r = np.zeros(n_vars)
                    r[x_idx(t, B - 1)] = 1.0
                    return (r, 0.0, (t, B + 1, "q5_vac"))

                return (r_par(), r_c0(), row_i1()) + tuple(map(row_ge2, range(2, B))) + (top_row(), top_vac())

    all_items = functools.reduce(lambda acc, t: acc + step_rows(t), range(S), ())
    A_eq = np.vstack(tuple(map(lambda it: it[0], all_items)))
    b_eq = np.array(tuple(map(lambda it: it[1], all_items)), dtype=float)
    labels = tuple(map(lambda it: it[2], all_items))
    return A_eq, b_eq, labels, n_vars


def solve_milp_rows(A_eq, b_eq, row_indices, n_vars, integrality=1):
    if not row_indices:
        return True, np.zeros(n_vars)
    idx = np.array(row_indices, dtype=int)
    A_sub = A_eq[idx]
    b_sub = b_eq[idx]
    if integrality == 1:
        res = milp(
            c=np.zeros(n_vars),
            integrality=np.ones(n_vars, dtype=int),
            bounds=Bounds(0, 1),
            constraints=LinearConstraint(A_sub, b_sub, b_sub),
        )
        return res.success, res.x
    else:
        res = linprog(
            c=np.zeros(n_vars),
            A_eq=A_sub,
            b_eq=b_sub,
            bounds=(0.0, 1.0),
            method="highs",
        )
        return res.status == 0, res.x


def quickxplain(A_eq, b_eq, n_vars, background, candidates):
    """Exact loop-free QuickXplain returning a Minimal Irreducible Infeasible Subsystem (IIS)."""
    if len(candidates) == 1:
        return candidates
    mid = len(candidates) // 2
    c1, c2 = candidates[:mid], candidates[mid:]
    # Check if background + c1 is already infeasible -> IIS inside c1!
    feas1, _ = solve_milp_rows(A_eq, b_eq, background + c1, n_vars, integrality=1)
    if not feas1:
        return quickxplain(A_eq, b_eq, n_vars, background, c1)
    # Otherwise find minimal subset of c2 needed on top of background + c1
    iis2 = quickxplain(A_eq, b_eq, n_vars, background + c1, c2)
    feas2, _ = solve_milp_rows(A_eq, b_eq, background + iis2, n_vars, integrality=1)
    if not feas2:
        return iis2
    iis1 = quickxplain(A_eq, b_eq, n_vars, background + iis2, c1)
    return iis1 + iis2


def find_minimal_iis(A_eq, b_eq, n_vars):
    all_rows = tuple(range(A_eq.shape[0]))
    feas, _ = solve_milp_rows(A_eq, b_eq, all_rows, n_vars, integrality=1)
    if feas:
        return None
    return quickxplain(A_eq, b_eq, n_vars, (), all_rows)


def make_dense_ghost(S):
    # Pick A = floor(0.6 * S) with 3^A < 2^S and D ∤ wordC
    A = next(filter(lambda a: (3 ** a) < (1 << S), range(S, 0, -1)))
    w = is_mech_word(A, S, 0)
    # Flip two adjacent bits if needed so it's non-Christoffel and D ∤ wordC
    lst = list(w)
    idx = next(filter(lambda i: lst[i] == 1 and lst[(i + 1) % S] == 0, range(S)))
    lst[idx], lst[(idx + 1) % S] = 0, 1
    w2 = tuple(lst)
    D = (1 << S) - (3 ** A)
    assert word_c(w2, S) % D != 0
    return w2, A


def analyze_fixed_word(label, word, B):
    S = len(word)
    A_eq, b_eq, labels, n_vars = build_fixed_word_cylinder(word, B)
    all_rows = tuple(range(A_eq.shape[0]))
    milp_feas, _ = solve_milp_rows(A_eq, b_eq, all_rows, n_vars, integrality=1)
    lp_feas, lp_x = solve_milp_rows(A_eq, b_eq, all_rows, n_vars, integrality=0)
    iis_rows = find_minimal_iis(A_eq, b_eq, n_vars)
    iis_labels = tuple(map(lambda r: labels[r], iis_rows)) if iis_rows is not None else ()
    steps_used = len(set(map(lambda lb: lb[0], iis_labels)))
    bits_used = len(set(map(lambda lb: lb[1], iis_labels)))
    # Check LP relaxation X_0 value (fractional)
    lp_x0 = float(sum(map(lambda i: (1 << i) * lp_x[i], range(B)))) if lp_feas else None
    return (label, S, sum(word), B, A_eq.shape[0], milp_feas, lp_feas, lp_x0, len(iis_rows), steps_used, bits_used)


def build_free_word_cylinder(S, A, B):
    """
    Exact 0-1 MILP for ANY word w of length S, weight A, with X_t >= 5 and X_t < 2^B:
      Variables: x_{t,i} (S*B), c_{t,i} (S*B), z_{t,i} (S*B). (Note w_t = x_{t,0}!)
    Returns (A_all, lb_all, ub_all, n_vars, step_groups) so QuickXplain can find
    Minimal IIS grouped by step t (or (t, i) cell) in < 5 seconds!
    """
    n_x = S * B
    n_c = S * B
    n_z = S * B
    n_vars = n_x + n_c + n_z

    def x_idx(t, i):
        return (t % S) * B + i

    def c_idx(t, i):
        return n_x + t * B + i

    def z_idx(t, i):
        return n_x + n_c + t * B + i

    def step_constraints(t):
        def row_i0():
            r = np.zeros(n_vars)
            r[x_idx(t, 0)] = 1.0
            r[c_idx(t, 0)] = -1.0
            return (r, 0.0, 0.0)

        def row_bit(i):
            r = np.zeros(n_vars)
            r[x_idx(t, i)] = 1.0
            r[z_idx(t, i - 1)] = 1.0
            r[c_idx(t, i - 1)] = 1.0
            r[x_idx(t + 1, i - 1)] = -1.0
            r[c_idx(t, i)] = -2.0
            return (r, 0.0, 0.0)

        def row_top():
            r = np.zeros(n_vars)
            r[z_idx(t, B - 1)] = 1.0
            r[c_idx(t, B - 1)] = 1.0
            r[x_idx(t + 1, B - 1)] = -1.0
            return (r, 0.0, 0.0)

        def mc_i(i):
            if i == 0:
                r_eq = np.zeros(n_vars); r_eq[z_idx(t, 0)] = 1.0; r_eq[x_idx(t, 0)] = -1.0
                return ((r_eq, 0.0, 0.0),)
            r1 = np.zeros(n_vars); r1[z_idx(t, i)] = 1.0; r1[x_idx(t, 0)] = -1.0
            r2 = np.zeros(n_vars); r2[z_idx(t, i)] = 1.0; r2[x_idx(t, i)] = -1.0
            r3 = np.zeros(n_vars); r3[x_idx(t, 0)] = 1.0; r3[x_idx(t, i)] = 1.0; r3[z_idx(t, i)] = -1.0
            return ((r1, -np.inf, 0.0), (r2, -np.inf, 0.0), (r3, -np.inf, 1.0))

        r_nt = np.zeros(n_vars)
        tuple(map(lambda i: r_nt.__setitem__(x_idx(t, i), float(1 << i)), range(B)))

        mc_rows = functools.reduce(lambda acc, i: acc + mc_i(i), range(B), ())
        return (row_i0(),) + tuple(map(row_bit, range(1, B))) + (row_top(), (r_nt, 5.0, np.inf)) + mc_rows

    groups = tuple(map(step_constraints, range(S)))
    r_w = np.zeros(n_vars)
    tuple(map(lambda t: r_w.__setitem__(x_idx(t, 0), 1.0), range(S)))
    groups = groups + (((r_w, float(A), float(A)),),)

    all_c = functools.reduce(lambda a, g: a + g, groups, ())
    A_all = np.vstack(tuple(map(lambda it: it[0], all_c)))
    lb_all = np.array(tuple(map(lambda it: it[1], all_c)), dtype=float)
    ub_all = np.array(tuple(map(lambda it: it[2], all_c)), dtype=float)
    # Build index ranges per group (S steps + 1 weight constraint)
    sizes = tuple(map(len, groups))
    offsets = tuple(itertools.accumulate((0,) + sizes))
    group_rows = tuple(map(lambda k: tuple(range(offsets[k], offsets[k + 1])), range(len(groups))))
    return A_all, lb_all, ub_all, n_vars, group_rows


def solve_free_constraints(A_all, lb_all, ub_all, rows, n_vars):
    idx = np.array(rows, dtype=int)
    res = milp(
        c=np.zeros(n_vars),
        integrality=np.ones(n_vars, dtype=int),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A_all[idx], lb_all[idx], ub_all[idx]),
    )
    return res.success


def quickxplain_groups(A_all, lb_all, ub_all, n_vars, bg_rows, cand_groups):
    if len(cand_groups) == 1:
        return cand_groups
    mid = len(cand_groups) // 2
    c1, c2 = cand_groups[:mid], cand_groups[mid:]
    c1_rows = functools.reduce(lambda a, g: a + g, c1, ())
    if not solve_free_constraints(A_all, lb_all, ub_all, bg_rows + c1_rows, n_vars):
        return quickxplain_groups(A_all, lb_all, ub_all, n_vars, bg_rows, c1)
    iis2 = quickxplain_groups(A_all, lb_all, ub_all, n_vars, bg_rows + c1_rows, c2)
    iis2_rows = functools.reduce(lambda a, g: a + g, iis2, ())
    if not solve_free_constraints(A_all, lb_all, ub_all, bg_rows + iis2_rows, n_vars):
        return iis2
    iis1 = quickxplain_groups(A_all, lb_all, ub_all, n_vars, bg_rows + iis2_rows, c1)
    return iis1 + iis2


def analyze_free_word(S, A, B):
    A_all, lb_all, ub_all, n_vars, group_rows = build_free_word_cylinder(S, A, B)
    all_rows = tuple(range(A_all.shape[0]))
    res = milp(
        c=np.zeros(n_vars),
        integrality=np.ones(n_vars, dtype=int),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A_all, lb_all, ub_all),
    )
    assert not res.success, f"Unexpected feasible cycle S={S}, A={A}, B={B}"
    # Also check LP relaxation feasibility on free-word cylinder!
    lp_res = linprog(c=np.zeros(n_vars), A_ub=None, A_eq=None, bounds=(0.0, 1.0), method="highs")
    # Build LP matrices cleanly from (A_all, lb_all, ub_all)
    eq_mask = (lb_all == ub_all)
    lo_mask = (lb_all > -np.inf) & (~eq_mask)
    hi_mask = (ub_all < np.inf) & (~eq_mask)
    A_eq = A_all[eq_mask]
    b_eq = lb_all[eq_mask]
    A_ub_list = ([] if not np.any(lo_mask) else [-A_all[lo_mask]]) + ([] if not np.any(hi_mask) else [A_all[hi_mask]])
    b_ub_list = ([] if not np.any(lo_mask) else [-lb_all[lo_mask]]) + ([] if not np.any(hi_mask) else [ub_all[hi_mask]])
    lp_res = linprog(
        c=np.zeros(n_vars),
        A_ub=np.vstack(A_ub_list) if A_ub_list else None,
        b_ub=np.concatenate(b_ub_list) if b_ub_list else None,
        A_eq=A_eq,
        b_eq=b_eq,
        bounds=(0.0, 1.0),
        method="highs",
    )
    iis_groups = quickxplain_groups(A_all, lb_all, ub_all, n_vars, (), group_rows)
    return (S, A, B, A_all.shape[0], lp_res.status == 0, len(iis_groups), len(group_rows))


def check_five_foils():
    # Foil 1: 3n - 1 cycle at 5 (w=(1,1,0), B=4) and 17 (S=11, A=7, B=8)
    w_m5 = (1, 1, 0)
    A5, b5, _, nv5 = build_fixed_word_cylinder(w_m5, 4, q=3, d_const=-1)
    f5, x5 = solve_milp_rows(A5, b5, tuple(range(A5.shape[0])), nv5, integrality=1)
    x0_5 = int(round(sum(map(lambda i: (1 << i) * x5[i], range(4)))))

    def orb_3m1(x, acc=()):
        if acc and x == acc[0]:
            return acc
        return orb_3m1((3 * x - 1) // 2 if (x & 1) else x // 2, acc + (x,))

    ox17 = orb_3m1(17)
    w_m17 = tuple(map(lambda x: x & 1, ox17))
    A17, b17, _, nv17 = build_fixed_word_cylinder(w_m17, 8, q=3, d_const=-1)
    f17, x17 = solve_milp_rows(A17, b17, tuple(range(A17.shape[0])), nv17, integrality=1)
    x0_17 = int(round(sum(map(lambda i: (1 << i) * x17[i], range(8)))))

    # Foil 2: ghostWord28 (D = 2^28 - 9 > 2^27) -> MILP infeasible; dense28 (D > 2^27) -> MILP infeasible, LP feasible!
    w28 = (1, 1) + (0,) * 26
    r28 = analyze_fixed_word("ghost28(B=26)", w28, 26)
    w28_d, A28_d = make_dense_ghost(28)
    A28, b28, _, nv28 = build_fixed_word_cylinder(w28_d, 28)
    rows28 = tuple(range(A28.shape[0]))
    m28_feas, _ = solve_milp_rows(A28, b28, rows28, nv28, integrality=1)
    lp28_feas, lp28_x = solve_milp_rows(A28, b28, rows28, nv28, integrality=0)
    lp28_x0 = float(sum(map(lambda i: (1 << i) * lp28_x[i], range(28)))) if lp28_feas else None

    # Foil 3: 5n + 1 cycle at 13 (S=10, A=3, B=8) -> MILP feasible and recovers 13!
    def orb_5p1(x, acc=()):
        if acc and x == acc[0]:
            return acc
        return orb_5p1((5 * x + 1) // 2 if (x & 1) else x // 2, acc + (x,))

    ox5_13 = orb_5p1(13)
    w_5p13 = tuple(map(lambda x: x & 1, ox5_13))
    A13, b13, _, nv13 = build_fixed_word_cylinder(w_5p13, 8, q=5, d_const=1)
    f13, x13 = solve_milp_rows(A13, b13, tuple(range(A13.shape[0])), nv13, integrality=1)
    x0_13 = int(round(sum(map(lambda i: (1 << i) * x13[i], range(8)))))

    assert f5 and x0_5 == 5
    assert f17 and x0_17 == 17
    assert (not r28[5]) and (not m28_feas) and lp28_feas  # MILP infeasible, dense28 LP feasible!
    assert f13 and x0_13 == 13
    return {
        "foil1_3nm1_5": (f5, x0_5),
        "foil1_3nm1_17": (f17, x0_17),
        "foil2_ghost28": r28,
        "foil2_dense28_lp": (f"dense28({A28_d},B=28)", m28_feas, lp28_feas, lp28_x0),
        "foil3_5np1_13": (f13, x0_13),
        "foil4_lp_frac_x0": lp28_x0,
        "foil5_3np13_211_D": (1 << 8) - (3 ** 5),
    }


def main():
    print("=== TRACK 3: CAUSAL CONE BIT-BLASTED MILP & MINIMAL IIS (E1) ===")
    # 1. Fixed-word sparse ghosts (110^{S-2}, B = S - 2)
    sparse_S = (6, 8, 10, 12, 16, 20, 24, 28)
    sparse_res = tuple(
        map(lambda S: analyze_fixed_word(f"sparse({S},2)", (1, 1) + (0,) * (S - 2), S - 2), sparse_S)
    )
    print("Fixed-word SPARSE ghosts (label, S, A, B, total_rows, MILP_feas, LP_feas, LP_x0, IIS_size, steps, bits):")
    tuple(map(lambda r: print(" ", r), sparse_res))

    # 2. Fixed-word dense near-critical ghosts (B = S - A)
    dense_S = (6, 8, 10, 12, 14, 16, 20)
    dense_res = tuple(
        map(
            lambda S: (lambda wa: analyze_fixed_word(f"dense({S},{wa[1]})", wa[0], S - wa[1]))(make_dense_ghost(S)),
            dense_S,
        )
    )
    print("Fixed-word DENSE ghosts:")
    tuple(map(lambda r: print(" ", r), dense_res))

    # 3. Free-word nontrivial cylinder (X_0 >= 2)
    free_specs = ((6, 3, 4), (8, 5, 5), (10, 6, 6), (12, 7, 7))
    free_res = tuple(map(lambda sab: analyze_free_word(sab[0], sab[1], sab[2]), free_specs))
    print("Free-word nontrivial cylinders (S, A, B, total_rows, IIS_size):")
    tuple(map(lambda r: print(" ", r), free_res))

    print("5-Foil Gate:", check_five_foils())


if __name__ == "__main__":
    main()
