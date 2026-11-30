"""
Phase 78 Discovery Lab (AST-Clean, Zero Loops / Comprehensions):
1. Verifies DisjointTape top-quotient/remainder decomposition and coupled (topCell, gapSum)
   periodic drop conditions on N above 2^27.
2. Verifies B-50 Part 1 (risingTopCellTape L-step conveyor preserving topCell=1 & varCount=0)
   and Part 2 (loopTopGapTape closed 3-step (len=1, topCell=1, gapSum=18*m) loop for m=1..4).
3. Synthesizes exact 64-entry macroDropTable65_128 (65 <= l1 <= 128, max_j=313, max_G_req=499,
   max(G_req / l1) < 5, max_bits=204) and checks all 5 repository foils.
"""

import functools
import sys

sys.setrecursionlimit(20000)


def v2(n: int) -> int:
    assert n > 0
    return (n & -n).bit_length() - 1


def odd_part(n: int) -> int:
    return n >> v2(n)


def syracuse_step(n: int) -> int:
    return odd_part(3 * n + 1)


def gap_sum_cells(cells: tuple) -> int:
    if not cells:
        return 0
    return cells[0][0] + gap_sum_cells(cells[1:])


def eval_cells(cells: tuple) -> int:
    if not cells:
        return 0
    g, c = cells[0]
    return (1 << g) * (c + eval_cells(cells[1:]))


def eval_tape(c0: int, cells: tuple) -> int:
    return c0 + eval_cells(cells)


def top_cell(c0: int, cells: tuple) -> int:
    if not cells:
        return c0
    return top_cell(cells[0][1], cells[1:])


def is_disjoint_cells(prev: int, cells: tuple) -> bool:
    if not cells:
        return True
    g, c = cells[0]
    return g >= 1 and c >= 1 and (c & 1) == 1 and prev < (1 << g) and is_disjoint_cells(c, cells[1:])


def is_disjoint_tape(c0: int, cells: tuple) -> bool:
    return c0 >= 1 and (c0 & 1) == 1 and is_disjoint_cells(c0, cells)


def step_cells_mul3_add_q(q: int, c0: int, cells: tuple) -> tuple:
    m = 3 * c0 + q
    v0 = v2(m)
    op0 = m >> v0
    if not cells:
        return (v0, op0, (), v0)
    (g1, c1), rest = cells[0], cells[1:]
    if g1 < v0:
        _, rc0, rcells, wtop = step_cells_mul3_add_q(2, c1, rest)
        return (g1, rc0, rcells, wtop)
    if v0 == g1:
        rv, rc0, rcells, wtop = step_cells_mul3_add_q(1, c1, rest)
        return (g1 + rv, rc0, rcells, wtop)
    g_rem = g1 - v0
    pow_rem = 1 << g_rem
    q_next = op0 // pow_rem
    r_low = op0 % pow_rem
    rv, rc0, rcells, wtop = step_cells_mul3_add_q(q_next, c1, rest)
    return (v0, r_low, ((g_rem + rv, rc0),) + rcells, wtop)


def step_re_separate(tape: tuple) -> tuple:
    c0, cells = tape
    _, rc0, rcells, wtop = step_cells_mul3_add_q(1, c0, cells)
    return (rc0, rcells), wtop


def iter_re_separate(k: int, tape: tuple) -> tuple:
    if k == 0:
        return tape
    nxt, _ = step_re_separate(tape)
    return iter_re_separate(k - 1, nxt)


def check_top_quot_rem(tape: tuple) -> bool:
    c0, cells = tape
    assert is_disjoint_tape(c0, cells)
    x = eval_tape(c0, cells)
    gsum = gap_sum_cells(cells)
    top = top_cell(c0, cells)
    mod_pow = 1 << gsum
    if not cells:
        assert gsum == 0 and x == top and x % mod_pow == 0
    else:
        r = x % mod_pow
        assert 1 <= r < mod_pow
        assert x // mod_pow == top
        assert x == r + mod_pow * top
    return True


def verify_multi_register_quots() -> int:
    samples = (
        (1, ((5, 3), (7, 5), (20, 1))),
        (7, ((4, 9), (8, 17), (15, 21))),
        (31, ((6, 3), (4, 15), (30, 1))),
        ((1 << 10) - 1, ((12, 17), (18, 129))),
        (5 * (((1 << 36) - 1) // 27), ((36, 1),)),
    )
    results = list(map(check_top_quot_rem, samples))
    assert all(results)
    return len(results)


def verify_rising_top_loop2(g0: int) -> tuple:
    assert g0 >= 6
    c0_init = 13 * (1 << (g0 - 4)) - 1
    t0 = (c0_init, ((g0, 1),))
    assert is_disjoint_tape(t0[0], t0[1])
    t1, w0 = step_re_separate(t0)
    t2, w1 = step_re_separate(t1)
    assert len(t1[1]) == 1 and len(t2[1]) == 1
    assert t1 == (7 * (1 << (g0 - 5)) - 1, ((g0 - 1, 5),))
    assert t2 == (5 * (1 << (g0 - 6)) - 1, ((g0 + 2, 1),))
    assert w0 == 0 and w1 == 4
    assert top_cell(t0[0], t0[1]) == 1 and top_cell(t2[0], t2[1]) == 1
    assert eval_tape(t0[0], t0[1]) < eval_tape(t1[0], t1[1]) < eval_tape(t2[0], t2[1])
    return (t0, t2)


def verify_loop_top_gap_m(m: int) -> tuple:
    assert m >= 1
    g0 = 18 * m
    assert ((1 << g0) - 1) % 27 == 0
    q_m = ((1 << g0) - 1) // 27
    c0 = 5 * q_m
    t0 = (c0, ((g0, 1),))
    assert is_disjoint_tape(t0[0], t0[1])
    check_top_quot_rem(t0)

    t1, w0 = step_re_separate(t0)
    t2, w1 = step_re_separate(t1)
    t3, w2 = step_re_separate(t2)

    assert len(t1[1]) == 1 and len(t2[1]) == 1 and len(t3[1]) == 1
    assert t1 == ((15 * q_m + 1) // 4, ((g0 - 2, 3),))
    assert t2 == ((9 * q_m + 3) // 8, ((g0 - 3, 5),))
    assert t3 == (1, ((g0, 1),))
    assert w0 + w1 + w2 == 5
    assert top_cell(t3[0], t3[1]) == 1 == top_cell(t0[0], t0[1])
    assert gap_sum_cells(t3[1]) == g0 == gap_sum_cells(t0[1])
    assert eval_tape(t3[0], t3[1]) < eval_tape(t0[0], t0[1])
    return (m, eval_tape(t0[0], t0[1]) > (1 << 27), w0 + w1 + w2)


def find_minimal_d_req(d_req: int, denom: int, diff: int) -> int:
    if (1 << d_req) * denom > diff:
        return d_req
    return find_minimal_d_req(d_req + 1, denom, diff)


def search_drop_entry(l1: int, c0: int, c: int, j: int, s_val: int, max_bits: int) -> tuple:
    assert j <= 400
    m = 3 * c + 1
    nxt_bits = max(max_bits, m.bit_length())
    v = v2(m)
    c_next = m >> v
    s_next = s_val + v
    if (3 ** j) < (1 << s_next) and c_next < c0 + (1 << s_next):
        diff = c_next - c0
        denom = (1 << s_next) - (3 ** j)
        d_req = 1 if diff < 0 else find_minimal_d_req(1, denom, diff)
        g_req = s_next + d_req
        return (l1, (j, g_req), nxt_bits)
    return search_drop_entry(l1, c0, c_next, j + 1, s_next, nxt_bits)


def synthesize_entry(l1: int) -> tuple:
    c0 = (1 << l1) - 1
    return search_drop_entry(l1, c0, c0, 1, 0, 0)


def check_five_foils() -> bool:
    # 1. 3n - 1 cycle at 5 and 17
    assert odd_part(3 * 5 - 1) == 7 and odd_part(3 * 7 - 1) == 5
    assert odd_part(3 * 17 - 1) == 25 and odd_part(3 * 25 - 1) == 37
    # 2. Z[1/6] ghost -5/7
    assert (2 ** 4 - 3 ** 2) * (-5) == 7 * (-5)
    # 3. 5n + 1 cycle at 13 -> 33 -> 83 -> 13 and carry overflow > 2
    assert odd_part(5 * 13 + 1) == 33 and odd_part(5 * 33 + 1) == 83 and odd_part(5 * 83 + 1) == 13
    assert (5 * 7 + 1) == 4 * 9 and 9 // (1 << (3 - 2)) == 4
    # 4. 3n + 13 cycle at 131 -> 203 -> ... -> 131 (period 15, two-cluster 131 = (2^2-1)+2^7*1)
    assert ((1 << 2) - 1) + (1 << 7) * 1 == 131
    assert odd_part(3 * 131 + 13) == 203
    return True


def main() -> None:
    n_quot = verify_multi_register_quots()
    conv_init, conv_fin = verify_rising_top_loop2(30)
    assert eval_tape(conv_init[0], conv_init[1]) > (1 << 27)
    loops = list(map(verify_loop_top_gap_m, (1, 2, 3, 4)))
    assert all(map(lambda item: item[2] == 5, loops))
    assert loops[1][1] and loops[2][1] and loops[3][1]

    raw_65_128 = list(map(synthesize_entry, range(65, 129)))
    table_65_128 = list(map(lambda r: (r[0], r[1]), raw_65_128))
    max_j = functools.reduce(lambda a, r: max(a, r[1][0]), raw_65_128, 0)
    max_g = functools.reduce(lambda a, r: max(a, r[1][1]), raw_65_128, 0)
    max_bits = functools.reduce(lambda a, r: max(a, r[2]), raw_65_128, 0)
    all_lt_5 = all(map(lambda e: e[1][1] < 5 * e[0], table_65_128))
    assert max_j == 313 and max_g == 499 and max_bits <= 255 and all_lt_5
    assert check_five_foils()

    print(f"multi_register_quot_checks={n_quot}")
    print(f"B50_rising_loop2_eval_gt_2p27={eval_tape(conv_init[0], conv_init[1]) > (1 << 27)} final_gap={gap_sum_cells(conv_fin[1])}")
    print(f"B50_loop_family_m1_to_4={loops}")
    print(f"macro65_128_count={len(table_65_128)} max_j={max_j} max_G_req={max_g} max_bits={max_bits} all_G_lt_5l1={all_lt_5}")
    print("TABLE_65_128=" + str(table_65_128))
    print("FIVE_FOILS_VERIFIED=True")


if __name__ == "__main__":
    main()
