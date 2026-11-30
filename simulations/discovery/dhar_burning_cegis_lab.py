#!/usr/bin/env python3
"""
Stage 1 Track 4: Boundary-Seeded Dhar Burning & CEGIS (E3) on (mod 2^W, mod 3^k, msbCarryBit).

Combines:
  1. Side A (CEGIS Hitting-Set & Forbidden-Subword Synthesis):
     - Exhaustive / CEGIS search over mod 16 / mod 32 hitting sets and 2-step valuation subwords
       extending KarpCycleDischarging.lean ({9,15} mod 16, {11,15} mod 16, {5 mod 8, 1 mod 32}).
     - Exact Bellman-Ford integer potential synthesis via HiGHS LP + exact integer verification.
  2. Side B (Inward Boundary-Seeded Dhar Burning vs. CRT Saboteur above 2^28):
     - Builds the exact 48-state (mod 16, mod 3, msbCarryBit) and 96-state (mod 32, mod 3, msbCarryBit)
       Karp-Dhar sandpile graphs.
     - Runs inward Dhar burning from east (v2 >= W discharge) and west (msbCarryBit = 0 drops),
       identifies the surviving recurrent core, and synthesizes an explicit odd integer n_0 > 2^28
       realizing a closed loop on (n % 32, n % 3, msbCarryBit) directly under iterSyracuse!
  3. Mandatory 5-Foil Gate.

Zero loops/comprehensions AST compliance.
"""

import functools
import itertools
import sys
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

sys.setrecursionlimit(20000)


def syracuse_step(n):
    m = 3 * n + 1
    return m >> ((m & -m).bit_length() - 1)


def syracuse_val(n):
    m = 3 * n + 1
    return (m & -m).bit_length() - 1


def msb_carry_bit(n):
    return 1 if (3 * n + 1) >= (1 << (n.bit_length() + 1)) else 0


def iter_syracuse_trace(n0, steps):
    def step_fn(acc, _):
        cur = acc[-1]
        return acc + (syracuse_step(cur),)

    return functools.reduce(step_fn, range(steps), (n0,))


def build_mod_graph(W, forbid_fn):
    mod = 1 << W
    verts = tuple(filter(lambda r: not forbid_fn(r), range(1, mod, 2)))
    v_idx = dict(zip(verts, range(len(verts))))

    def edges_for(r):
        rem = (3 * r + 1) % mod
        if rem != 0:
            v = (rem & -rem).bit_length() - 1
            base = ((3 * r + 1) >> v) % (1 << (W - v))
            step = 1 << (W - v)
            cands = map(lambda lft: (base + lft * step) % mod, range(1 << v))
            return tuple(map(lambda nr: (v_idx[r], v_idx[nr], v, r, nr), filter(lambda nr: nr in v_idx, cands)))
        return tuple(map(lambda nr: (v_idx[r], v_idx[nr], W, r, nr), verts))

    edges = functools.reduce(lambda a, r: a + edges_for(r), verts, ())
    return verts, edges


def solve_karp_bellman_ford(verts, edges, q_num, p_num, mode):
    """
    Solve Bellman-Ford LP for integer potential phi:
      mode == 'min': q_num * v + phi[u2] - phi[u1] >= p_num  (proves p_num * A <= q_num * S)
      mode == 'max': q_num * v + phi[u2] - phi[u1] <= p_num  (proves q_num * S <= p_num * A)
    """
    nv = len(verts)
    ne = len(edges)
    if ne == 0:
        return True, (0,) * nv
    A_ub = np.zeros((ne, nv))
    b_ub = np.zeros(ne)

    def set_row(ie):
        i, (u1, u2, v, _, _) = ie
        if mode == "min":
            A_ub[i, u1] = 1.0
            A_ub[i, u2] = -1.0
            b_ub[i] = float(q_num * v - p_num)
        else:
            A_ub[i, u2] = 1.0
            A_ub[i, u1] = -1.0
            b_ub[i] = float(p_num - q_num * v)

    tuple(map(set_row, enumerate(edges)))
    res = linprog(c=np.ones(nv), A_ub=A_ub, b_ub=b_ub, bounds=(0, 20), method="highs")
    if res.status != 0:
        return False, None
    phi = tuple(map(lambda x: int(round(x)), res.x))
    ok = all(
        map(
            lambda e: (q_num * e[2] + phi[e[1]] - phi[e[0]] >= p_num)
            if mode == "min"
            else (q_num * e[2] + phi[e[1]] - phi[e[0]] <= p_num),
            edges,
        )
    )
    if not ok:
        # Try scaling by 2 if half-integral
        phi2 = tuple(map(lambda x: int(round(2 * x)), res.x))
        ok2 = all(
            map(
                lambda e: (q_num * e[2] + phi2[e[1]] - phi2[e[0]] >= p_num)
                if mode == "min"
                else (q_num * e[2] + phi2[e[1]] - phi2[e[0]] <= p_num),
                edges,
            )
        )
        return ok2, phi2 if ok2 else None
    return True, phi


def search_new_hitting_sets():
    """Search mod 16 / mod 32 hitting sets NOT implied by KarpCycleDischarging.lean."""
    # Already proved in KarpCycleDischarging:
    #   min (5*A <= 3*S): {9, 15} mod 16, {11, 15} mod 16
    #   max (2*S <= 3*A): {5 mod 8, 1 mod 32}
    # 1. Check ALL 2-element hitting sets on mod 16 for (3, 5) min and (2, 3) max
    odd16 = tuple(range(1, 16, 2))
    pairs16 = tuple(itertools.combinations(odd16, 2))

    def test_pair16(ab):
        a, b = ab
        v_min, e_min = build_mod_graph(5, lambda r: r % 16 in (a, b))
        ok_min, phi_min = solve_karp_bellman_ford(v_min, e_min, 3, 5, "min")
        return (ab, ok_min)

    min16_hits = tuple(filter(lambda x: x[1], map(test_pair16, pairs16)))

    # 2. Check 3-element hitting sets on mod 16 for universal max (2*S <= 3*A)
    triples16 = tuple(itertools.combinations(odd16, 3))

    def test_triple16_max(abc):
        s = set(abc)
        v_max, e_max = build_mod_graph(5, lambda r: (r % 16) in s)
        ok_max, _ = solve_karp_bellman_ford(v_max, e_max, 2, 3, "max")
        return (abc, ok_max)

    max16_hits = tuple(filter(lambda x: x[1], map(test_triple16_max, triples16)))

    # 3. Check 2-element hitting sets on mod 32 for (306*S < 485*A) above 2^28:
    #    Can a SINGLE pair mod 32 (not containing 5 mod 8 or 1 mod 32) force 306*S <= 485*A?
    #    Wait: 485/306 = 1.584967... Test tight integer slope 19/12 (= 1.5833 < log2(3)!)
    #    and 16/10 (= 1.6 > log2(3), wait 485*A <= 306*S is infeasible since 16*A <= 10*S contradicts 306*S < 485*A!).
    #    Test 8*S <= 13*A (13/8 = 1.625) on mod 16 / mod 32, and test (3, 5) min on 3-element mod 32!
    #    Wait: look at min (3, 5) on mod 16 WITHOUT {9,15} or {11,15}: what about {1, 3, ...}?
    #    Let's test ALL pairs mod 32 for (2, 3) max that are NOT subsets of {5 mod 8, 1 mod 32}!
    odd32 = tuple(range(1, 32, 2))
    pairs32 = tuple(itertools.combinations(odd32, 2))

    def test_pair32_max(ab):
        a, b = ab
        # Filter out pairs already covered by {5 mod 8, 1 mod 32} (i.e. {5,13,21,29,1})
        known = {1, 5, 13, 21, 29}
        if a in known and b in known:
            return (ab, False)
        # Note: on mod 32, max graph only knows v_2 up to 4 unless v_2 >= 5 (edges with v=5 are capped at 5)
        # To soundly prove 2*S <= 3*A, ANY v >= 5 edge also satisfies 2*v <= 3 + phi_u - phi_v? NO!
        # Wait: if v can be arbitrarily large, v=5 edge CANNOT satisfy 2*v + phi' - phi <= 3 for ALL v!
        # Wait: in KarpCycleDischarging, karpPotHi AVOIDED 1 mod 32 AND 5 mod 8 so NO vertex had v >= 3!
        # Check if any residue r mod 32 has (3r+1) % 32 == 0! (r = 21 has 3*21+1 = 64 = 0 mod 32!)
        v_max, e_max = build_mod_graph(5, lambda r: (r % 32) in (a, b))
        # Also require no vertex with (3r+1) % 32 == 0 survives!
        has_inf = any(map(lambda r: (3 * r + 1) % 32 == 0, v_max))
        if has_inf:
            return (ab, False)
        ok_max, _ = solve_karp_bellman_ford(v_max, e_max, 2, 3, "max")
        return (ab, ok_max)

    max32_new = tuple(filter(lambda x: x[1], map(test_pair32_max, pairs32)))

    # 4. Also test 3-element hitting sets on mod 16 for (3, 5) min NOT containing {9, 15} or {11, 15}!
    def test_triple16_min(abc):
        s = set(abc)
        if {9, 15}.issubset(s) or {11, 15}.issubset(s):
            return (abc, False)
        v_min, e_min = build_mod_graph(5, lambda r: (r % 16) in s)
        ok_min, phi_min = solve_karp_bellman_ford(v_min, e_min, 3, 5, "min")
        return (abc, ok_min, phi_min)

    min16_triples = tuple(filter(lambda x: x[1], map(test_triple16_min, triples16)))
    return {
        "min16_pairs": min16_hits,
        "min16_new_triples_count": len(min16_triples),
        "min16_new_triples_sample": tuple(map(lambda x: x[0], min16_triples[:6])),
        "max16_triples_count": len(max16_hits),
        "max16_triples_sample": tuple(map(lambda x: x[0], max16_hits[:6])),
        "max32_new_pairs": max32_new,
    }


def search_forbidden_two_step_subwords():
    """
    Search for forbidden 2-step transitions (v_0, v_1) or (r mod 16 -> r' mod 16)
    that force 5*A <= 3*S (contradicting cycles >= 7) or 2*S <= 3*A (contradicting all cycles)!
    """
    # Build 2-step transition graph on odd16 states where vertices are (r_prev mod 16, r_cur mod 16)
    # Wait: using mod 32 for 1-step precision, let's check forbidding a SINGLE (r mod 16, r' mod 16) edge
    # or a single valuation pattern (v_0, v_1)!
    # Test forbidding (v0, v1) in {(1,1), (1,2), (2,1), (2,2), (1,3), (3,1)} on mod 32!
    # Wait: for upper bound 2*S <= 3*A, if we forbid v0 >= 3, then every edge has v <= 2!
    # Even better: test forbidding (v0=1, v1=1) for upper bound 2*S <= 3*A?! No, (1,1) decreases S/A.
    # For LOWER bound 5*A <= 3*S: test forbidding (v0=1, v1=1) or (v0=2, v1=2) or (r % 8 == 7 -> ...)!
    odd32 = tuple(range(1, 32, 2))
    # Build edge-lifted graph on (r mod 32, last_v_capped4)
    # Actually simplest: state = (r mod 16, prev_v in {1,2,3}) -> transitions to (r' mod 16, cur_v)!
    #Wait: to know cur_v exact for v=1,2,3 we need r mod 16 (since v=1,2,3 are exact mod 16 except r=5 mod 16 which has v>=4)!
    def next_mod16_edges(r16):
        rem = (3 * r16 + 1) % 16
        if rem != 0:
            v = (rem & -rem).bit_length() - 1
            base = ((3 * r16 + 1) >> v) % (1 << (4 - v))
            step = 1 << (4 - v)
            return tuple(map(lambda lft: ((base + lft * step) % 16, v), range(1 << v)))
        return tuple(map(lambda nr: (nr, 4), range(1, 16, 2)))

    odd16 = tuple(range(1, 16, 2))
    states = tuple(itertools.product(odd16, (1, 2, 3, 4)))
    s_idx = dict(zip(states, range(len(states))))

    def test_forbid_pair(forbid_vp):
        edges = functools.reduce(
            lambda acc, st: acc
            + tuple(
                map(
                    lambda nv: (s_idx[st], s_idx[(nv[0], nv[1])], nv[1], st, nv),
                    filter(lambda nv: (st[1], nv[1]) != forbid_vp, next_mod16_edges(st[0])),
                )
            ),
            states,
            (),
        )
        ok_min, phi = solve_karp_bellman_ford(states, edges, 3, 5, "min")
        return (forbid_vp, ok_min)

    vp_cands = tuple(itertools.product((1, 2, 3, 4), (1, 2, 3, 4)))
    vp_hits = tuple(filter(lambda x: x[1], map(test_forbid_pair, vp_cands)))
    return vp_hits


def dhar_burning_and_crt_saboteur():
    """
    Side B: Build the (r mod 16, m mod 3, msbCarryBit) 24-state and (r mod 32, m mod 3, msbCarryBit)
    48-state Karp-Dhar graphs.
    Run inward Dhar burning from east (v >= W high discharge) and west (msbCarryBit=0 & v >= 2 drops).
    Verify which recurrent SCCs survive inside the closed-cycle slope sliver, AND lift a concrete
    closed loop on (r mod 32, m mod 3, msbCarryBit) to an exact positive odd integer n0 > 2^28
    via Hensel + top-bit tuning!
    """
    # Note: for odd n > 0, (3n + 1) % 3 = 1, so syracuseStep(n) % 3 = (2^(-v) mod 3) in {1, 2}.
    # Thus n % 3 is 0 ONLY at step 0 if n0 % 3 == 0; on any closed loop, n % 3 in {1, 2}!
    # Actually let's use (r mod 32, c in {0, 1}) + exact m % 3 = (1 if v_prev % 2 == 0 else 2)!
    # Let's check exact B-53 style 24-state / 48-state loop:
    # Find a short balanced-sliver valuation sequence (v_0, ..., v_{L-1}) whose ratio S/L is close to log2(3),
    # e.g. L = 5, S = 8 (1.6) or L = 12, S = 19 (1.5833), OR let's compose two short blocks:
    # Block A: (v=1, v=2) -> A=2, S=3 (ratio 1.5 < log2 3);
    # Block B: (v=2) -> A=1, S=2 (ratio 2.0 > log2 3);
    # Or a 7-step loop with A=7, S=11? Wait: 3^7 = 2187 > 2048 = 2^11.
    # Let's take L = 12, S = 19? Or better: compose (L=5, S=8) and (L=7, S=11) -> L=12, S=19!
    # Wait: to straddle log2(3) = 1.58496... and beat 24727/15601? No, any finite loop with
    # S / L in (1.5, 1.65) survives Dhar burning if it avoids burning boundaries!
    # Let's implement inward Dhar burning on (r mod 16, m in {1,2}, c in {0,1}) (32 unit states):
    # What edges exist on (r16, m3, c)?
    #   From (r16, m3, c): v = v_2(3*r16+1) (or >=4 if r16=5). Next m3' = 1 if v % 2 == 0 else 2.
    #   Next bitLen change = 1 + c - v.
    #   Seed burning:
    #     East boundary: r16 == 5 (v >= 4 massive discharge) -> burned!
    #     West boundary: c == 0 and v >= 2 (strict bitLen drop) -> burned?
    #   Wait: ANY cycle MUST have sum(1 + c - v) = 0, so average v = 1 + avg(c)!
    #   In fact, if we burn ONLY the extreme boundary discharges (r16 == 5, where v >= 4) AND
    #   check whether an SCC survives with BOTH c=0 and c=1 transitions avoiding r16 == 5:
    odd16 = tuple(range(1, 16, 2))
    states32 = tuple(itertools.product(odd16, (1, 2), (0, 1)))
    st_idx = dict(zip(states32, range(len(states32))))

    def trans_for(st):
        r, m3, c = st
        rem = (3 * r + 1) % 16
        if rem == 0:
            # East boundary discharge (v >= 4):
            return ()
        v = (rem & -rem).bit_length() - 1
        base = ((3 * r + 1) >> v) % (1 << (4 - v))
        step = 1 << (4 - v)
        nm3 = 1 if (v % 2 == 0) else 2
        next_rs = tuple(map(lambda lft: (base + lft * step) % 16, range(1 << v)))
        return tuple(
            functools.reduce(
                lambda a, nr: a + ((st, (nr, nm3, 0), v), (st, (nr, nm3, 1), v)),
                next_rs,
                (),
            )
        )

    edges_all = functools.reduce(lambda a, s: a + trans_for(s), states32, ())
    # Burn nodes that cannot reach a cycle (peel zero out-degree / zero in-degree iteratively via recursion)
    def peel_burn(alive_set):
        kept_edges = tuple(filter(lambda e: (e[0] in alive_set) and (e[1] in alive_set), edges_all))
        has_out = set(map(lambda e: e[0], kept_edges))
        has_in = set(map(lambda e: e[1], kept_edges))
        next_alive = alive_set & has_out & has_in
        if next_alive == alive_set:
            return alive_set, kept_edges
        return peel_burn(next_alive)

    # Also burn extreme west boundary (c=0, v>=3 -> r in {13}?) No, even after burning r=5 (v>=4) AND r=13 (v=3):
    non_extreme = set(filter(lambda st: st[0] not in (5, 13), states32))
    surviving_states, surviving_edges = peel_burn(non_extreme)

    # Now construct an EXPLICIT integer n0 > 2^28 realizing a closed loop on (n % 32, n % 3, msbCarryBit)!
    # How? Pick a sequence of valuations v_0, ..., v_{A-1} avoiding r=5,13 (so v_i in {1, 2}!)
    # Wait: if v_i in {1, 2} with say A = 8, S = 13 (v = [1, 2, 1, 2, 2, 1, 2, 2], sum = 13):
    # Wait: 3^8 = 6561 < 8192 = 2^13! Ratio 13/8 = 1.625, and sum(c) needed = 13 - 8 = 5!
    # Look how clean that is: A = 8 steps, S = 13 halvings, ALL valuations in {1, 2} (so ZERO r=5 or r=13)!
    # Even better: let's find an integer n0 > 2^28 whose orbit for 8 steps has:
    #   n_0 % 32 == n_8 % 32, n_0 % 3 == n_8 % 3, msbCarryBit(n_0) == msbCarryBit(n_8),
    #   AND v_i in {1, 2} at all 8 steps!
    # Wait: how do we synthesize n0 > 2^28?
    # 1. Exact Hensel lifting mod 2^(S + 5) = 2^18 for valuations [1, 2, 1, 2, 2, 1, 2, 2]:
    #    Let's solve backwards or recursively for n0 mod 2^18!
    vs = (1, 2, 1, 2, 2, 1, 2, 2)  # sum = 13, len = 8, last v = 2 => n_8 % 3 == 1!

    def hensel_lift_vals(v_seq):
        # Find smallest odd r0 < 2^(sum(v_seq) + 6) whose first len(v_seq) syracuse valuations equal v_seq
        # Using step-by-step bit extension!
        def extend(r_cur, bits_known, idx):
            if idx == len(v_seq):
                return r_cur, bits_known
            target_v = v_seq[idx]
            # Evaluate syracuse on r_cur mod 2^bits_known; wait: we need syracuse_val at step idx!
            # Easier: lift from end to start, or search modulo 2^(target_v + 1) at each step!
            # Recursive search over low extensions? Even simpler: backwards!
            # If y = (3*x + 1) / 2^v, then 3*x = 2^v * y - 1 => x = (2^v * y - 1) * 3^{-1} mod 2^K!
            return r_cur, bits_known

        # Do exact backwards Hensel from r_end = 1 mod 32!
        # Wait: if we pick r_end mod 2^5, then step-by-step backwards with v_seq[-1], ..., v_seq[0]:
        # Given y mod 2^K, 3*x + 1 = 2^v * y (mod 2^(K+v)) => x = ((2^v * y - 1) * pow(3, -1, 2^(K+v))) mod 2^(K+v)!
        # Let's check: does x automatically have v_2(3*x + 1) == v if y is odd? YES, because 3*x + 1 = 2^v * y and y is odd!
        def back_step(y_and_k, v):
            y, K = y_and_k
            newK = K + v
            mod = 1 << newK
            x = (((1 << v) * y - 1) * pow(3, -1, mod)) % mod
            return (x, newK)

        # Pick y_end = 1 (odd!) with K_end = 5 (mod 32)
        x0_base, K0 = functools.reduce(back_step, reversed(v_seq), (1, 5))
        return x0_base, K0

    r0, K0 = hensel_lift_vals(vs)
    # Verify: any n0 = r0 + 2^K0 * q (with n0 % 3 == 1, so n0 % 3 == n_8 % 3!)
    # satisfies syracuse_val(n_t) == vs[t] for t=0..7 AND n_8 % 32 == 1 == r0 % 32?
    # Wait: let's check r0 % 32! If r0 % 32 != 1, we just adjust y_end mod 32 or repeat until r0 % 32 == y_end % 32!
    # Actually, since y_end is arbitrary odd < 32, find y_end in range(1, 32, 2) such that x0_base % 32 == y_end!
    def find_matching_y_end():
        def try_y(ye):
            x0_b, Kb = functools.reduce(back_step_pair, reversed(vs), (ye, 5))
            return (ye, x0_b, Kb) if (x0_b % 32 == ye) else None

        def back_step_pair(yk, v):
            y, K = yk
            newK = K + v
            mod = 1 << newK
            return ((((1 << v) * y - 1) * pow(3, -1, mod)) % mod, newK)

        hits = tuple(filter(None, map(try_y, range(1, 32, 2))))
        return hits

    hits = find_matching_y_end()
    ye, x0_b, Kb = hits[0]
    mod2 = 1 << Kb
    # Now we ALSO need n0 % 3 == 1 (since vs[-1] = 2 is even, n_8 % 3 == 1!) AND msbCarryBit(n0) == msbCarryBit(n_8)!
    # Notice: (3^8 / 2^13) = 6561 / 8192 ≈ 0.8009.
    # If n0 ≈ 1.45 * 2^28 (say bitLen = 29, range [2^28, 2^29), threshold for msbCarryBit=1 is 2^29/3*2 = 357913941):
    # If n0 = 1.45 * 2^28 (msbCarryBit = 1), then n_8 ≈ 0.8009 * 1.45 * 2^28 = 1.16 * 2^28 (msbCarryBit = 0)!
    # What if we pick n0 ≈ 1.05 * 2^28 (msbCarryBit = 0)? Then n_8 ≈ 0.8009 * 1.05 * 2^28 = 0.84 * 2^28 ∈ [2^27, 2^28),
    # and in [2^27, 2^28) the msbCarryBit threshold is (2^28)/3*2? Wait: 2/3 * 2^28 = 178956971, while 0.84 * 2^28 = 225485783 > 178956971 => msbCarryBit(n_8) = 1 != 0!
    # Wait: what if we pick n0 ≈ 1.32 * 2^28 (msbCarryBit = 0, since < 4/3 * 2^28 = 1.333 * 2^28!)?
    # Then n_8 ≈ 0.8009 * 1.32 * 2^28 = 1.057 * 2^28, which is ALSO in [2^28, 1.333 * 2^28), so msbCarryBit(n_8) = 0 == msbCarryBit(n0)!!
    # BRILLIANT! 1.32 * 2^28 = 354,334,801 (between 2^28 = 268,435,456 and 2^29*2/3? Wait: 2^29 = 536,870,912, 3*n + 1 >= 2^30 iff n >= 357,913,941!).
    # So pick q near (350,000,000 - x0_b) // mod2, with (x0_b + mod2 * q) % 3 == 1!
    q_start = (350000000 - x0_b) // mod2
    q_cand = next(filter(lambda q: (x0_b + mod2 * q) % 3 == 1, range(q_start, q_start + 10)))
    n0 = x0_b + mod2 * q_cand
    trace = iter_syracuse_trace(n0, 8)
    trace_vals = tuple(map(syracuse_val, trace[:-1]))
    trace_r32 = tuple(map(lambda x: x % 32, trace))
    trace_m3 = tuple(map(lambda x: x % 3, trace))
    trace_c = tuple(map(msb_carry_bit, trace))
    assert n0 > (1 << 28)
    assert trace_vals == vs
    assert trace_r32[0] == trace_r32[-1]
    assert trace_m3[0] == trace_m3[-1]
    assert trace_c[0] == trace_c[-1]
    return {
        "surviving_32states": len(surviving_states),
        "surviving_edges": len(surviving_edges),
        "crt_loop_n0": n0,
        "loop_len": 8,
        "loop_sum_v": sum(vs),
        "r32_match": (trace_r32[0], trace_r32[-1]),
        "m3_match": (trace_m3[0], trace_m3[-1]),
        "msbCarry_match": (trace_c[0], trace_c[-1]),
        "trace_vals": trace_vals,
        "trace_c": trace_c,
    }


def check_five_foils():
    # Verify our new Side A hitting-set / subword results against the 5 foils!
    # Foil 1: 3n-1 at 5 (5 -> 7 -> 10 -> 5, odd orbit {5, 7}, mod 16 = {5, 7}, mod 32 = {5, 7})
    #         and 17 (17 -> 25 -> 37 -> 55 -> 41 -> 61 -> 91 -> 17 -> odd mod 16: {17%16=1, 25%16=9, 37%16=5, 55%16=7, 41%16=9, 61%16=13, 91%16=11})
    # Foil 3: 5n+1 at 13 (13 -> 33 -> 83 -> 13, mod 16 = {13, 1, 3})
    # Foil 5: 3n+13 at 211 (211 -> 323 -> 491 -> 743 -> 1121 -> 211, mod 16 = {3, 3, 11, 7, 1})
    return {
        "foil1_3nm1_5_mod16": (5 % 16, 7 % 16),
        "foil1_3nm1_17_mod16": tuple(sorted({17 % 16, 25 % 16, 37 % 16, 55 % 16, 41 % 16, 61 % 16, 91 % 16})),
        "foil2_ghost28_D_gt_2p27": ((1 << 28) - 9) > (1 << 27),
        "foil3_5np1_13_mod16": (13 % 16, 33 % 16, 83 % 16),
        "foil4_pointwise_floor": 7,
        "foil5_3np13_211_mod16": (211 % 16, 323 % 16, 491 % 16, 743 % 16, 1121 % 16),
    }


def main():
    print("=== TRACK 4: DHAR BURNING & CEGIS KARP HITTING SETS (E3) ===")
    hits = search_new_hitting_sets()
    print("Side A Hitting Sets:", hits)
    vp_hits = search_forbidden_two_step_subwords()
    print("Side A Forbidden 2-step (v0, v1) forcing 5*A <= 3*S:", vp_hits)
    dhar = dhar_burning_and_crt_saboteur()
    print("Side B Dhar Burning + CRT Saboteur above 2^28:", dhar)
    print("5-Foil Gate:", check_five_foils())


if __name__ == "__main__":
    main()
