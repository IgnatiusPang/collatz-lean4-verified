"""Phase 60 Eisenstein-Wang-Tropical v2 Cross-Fiber Discovery, Wall Triage & Lax-Hankel Lab.

Strictly loop-free (`ast.For`, `ast.AsyncFor`, `ast.While`, and all comprehensions
are absent) and exact-integer/SymPy verified.
"""

import ast
from fractions import Fraction
from functools import reduce
import sys

import sympy as sp

sys.setrecursionlimit(250000)

X = sp.Symbol("X")


def v2(n):
    return (n & -n).bit_length() - 1


def bit_len(n):
    return n.bit_length()


def popcount(n):
    return n.bit_count()


def ones_runs(n):
    if n == 0:
        return 0
    inc = 1 if (n % 2 == 1 and (n // 2) % 2 == 0) else 0
    return ones_runs(n // 2) + inc


def adj101(n):
    if n < 5:
        return 0
    return (1 if (n & 7) == 5 else 0) + adj101(n >> 1)


def adj11(n):
    if n < 3:
        return 0
    return (1 if (n & 3) == 3 else 0) + adj11(n >> 1)


def adj1001(n):
    if n < 9:
        return 0
    return (1 if (n & 15) == 9 else 0) + adj1001(n >> 1)


def tile(r, d):
    return (3 * r + d) // 2, (3 * r + d) % 2


def bin_poly(n):
    if n == 0:
        return sp.Poly(0, X)
    return sp.Poly(n % 2, X) + sp.Poly(X, X) * bin_poly(n // 2)


def bk_add_carry(a, b):
    if a == 0 or b == 0:
        return sp.Poly(0, X)
    q = (a % 2 + b % 2) // 2
    return sp.Poly(q, X) + sp.Poly(X, X) * (bk_add_carry(a // 2, b // 2) + bk_add_carry(a // 2 + b // 2, q))


def bk_carry_poly(n):
    return bk_add_carry(2 * n, n) + bk_add_carry(3 * n, 1)


def wang_carry_poly_aux(d, n):
    d0 = min(d, 2)
    if n == 0 and d0 == 0:
        return sp.Poly(0, X)
    q, _ = tile(n % 2, d0)
    return sp.Poly(q, X) + sp.Poly(X, X) * wang_carry_poly_aux(q, n // 2)


def wang_carry_poly(n):
    return wang_carry_poly_aux(1, n)


def naf_step_digit(n):
    if n % 2 == 0:
        return 0
    return 2 - (n % 4)


def naf_next(n):
    if n % 2 == 0 or n % 4 == 1:
        return n // 2
    return n // 2 + 1


def naf_poly(n):
    if n == 0:
        return sp.Poly(0, X)
    return sp.Poly(naf_step_digit(n), X) + sp.Poly(X, X) * naf_poly(naf_next(n))


def naf_carry_poly(n):
    if n == 0:
        return sp.Poly(0, X)
    if n % 2 == 0 or n % 4 == 1:
        return sp.Poly(X, X) * naf_carry_poly(n // 2)
    return sp.Poly(1, X) + sp.Poly(X, X) * (bk_add_carry(n // 2, 1) + naf_carry_poly(n // 2 + 1))


def check_cross_fiber_poly_seed(n):
    bp = bin_poly(n)
    bp3 = bin_poly(3 * n + 1)
    wc = wang_carry_poly(n)
    bkc = bk_carry_poly(n)
    eisen = sp.Poly(2 - X, X)
    assert sp.Poly(3 * bp + 1 - bp3, X) == sp.Poly(eisen * wc, X)
    assert wc == bkc + bp
    assert popcount(n) == ones_runs(n) + adj11(n)
    np = naf_poly(n)
    nc = naf_carry_poly(n)
    assert sp.Poly(bp - np, X) == sp.Poly(eisen * nc, X)
    assert int(bp.eval(1)) - int(np.eval(1)) == int(nc.eval(1))
    if n >= 1:
        assert adj101(n) + adj11(n) + adj1001(n) + 1 <= popcount(n)
    return True


def verify_cross_fiber_identities():
    seeds = tuple(range(0, 66)) + (134238503, 268436223, 805306399, 805306687)
    assert all(map(check_cross_fiber_poly_seed, seeds))


def syr_gen(n, a=3, b=1):
    y = a * n + b
    return y >> v2(y)


def iter_syr(k, n, a=3, b=1):
    if k == 0:
        return n
    return iter_syr(k - 1, syr_gen(n, a, b), a, b)


def syr_rat(q, a=3, b=1):
    num = a * q + b
    twos = v2(abs(num.numerator))
    return num / (1 << twos)


def tropical_v1_bonus(p, a101, a11):
    p, a101, a11 = min(p, 24), min(a101, 24), min(a11, 24)
    return max(7 * p + 2 * a101 + 2 * a11, 6 * p + 3 * a101 + 3 * a11)


def tropical_v1_pot(n):
    return 16 * bit_len(n) + 512 - tropical_v1_bonus(popcount(n), adj101(n), adj11(n))


def tropical_v2_bonus(p, a101, a11, a1001):
    p, a1, a2, a3 = min(p, 24), min(a101, 24), min(a11, 24), min(a1001, 24)
    return max(
        8 * p + a1 + a2 + a3,
        7 * p + 2 * a1 + 2 * a2 + 2 * a3,
        6 * p + 3 * a1 + 3 * a2 + 2 * a3,
    )


def tropical_v2_pot(n):
    return 16 * bit_len(n) + 512 - tropical_v2_bonus(popcount(n), adj101(n), adj11(n), adj1001(n))


def drops_within_k(pot_fn, n, k_max=8, k=1, cur=None):
    if k > k_max:
        return False
    nxt = syr_gen(n, 3, 1) if cur is None else syr_gen(cur, 3, 1)
    if pot_fn(nxt) < pot_fn(n):
        return True
    return drops_within_k(pot_fn, n, k_max, k + 1, nxt)


def split_overlap(c0, rest):
    if not rest:
        return None
    gmin, c1 = rest[0]
    rs = rest[1:]
    if 2 * c0 < (1 << gmin):
        sub = split_overlap(c1, rs)
        if sub is None:
            return None
        (c1a, rs1a, drop1a), (c1b, rs1b) = sub
        return ((c0, [(gmin, c1a)] + rs1a, drop1a), (c0, [(gmin, c1b)] + rs1b))
    drop_a = gmin if not rs else 0
    rs_a = [] if not rs else [(gmin + rs[0][0], rs[0][1])] + rs[1:]
    return ((c0 + (1 << gmin) * c1, rs_a, drop_a), (c0, [(gmin + 1, c1)] + rs))


def check_symbolic_v2(rhs_lb, c0, rest, step=0, rem=27, gloss=0):
    sp = split_overlap(c0, rest)
    if sp is not None:
        (ca, rsa, da), (cb, rsb) = sp
        ok_a, n_a = check_symbolic_v2(rhs_lb, ca, rsa, step, max(0, rem - da), gloss + da)
        if not ok_a:
            return False, n_a + 1
        ok_b, n_b = check_symbolic_v2(rhs_lb, cb, rsb, step, rem, gloss)
        return ok_b, 1 + n_a + n_b
    if not rest:
        if rem >= 1:
            return True, 1
        if c0 % 2 == 0:
            if c0 == 0:
                return False, 1
            ok, n = check_symbolic_v2(rhs_lb, c0 // 2, [], step, 0, gloss)
            return ok, 1 + n
        lhs = 16 * bit_len(c0) + 512 - tropical_v2_bonus(popcount(c0), adj101(c0), adj11(c0), adj1001(c0))
        if step >= 1 and lhs < rhs_lb + 16 * gloss:
            return True, 1
        if step >= 8:
            return False, 1
        ok, n = check_symbolic_v2(rhs_lb, 3 * c0 + 1, [], step + 1, 0, gloss)
        return ok, 1 + n
    gmin1, c1 = rest[0]
    rs = rest[1:]
    if c0 % 2 == 0:
        if gmin1 >= 2:
            ok, n = check_symbolic_v2(rhs_lb, c0 // 2, [(gmin1 - 1, c1)] + rs, step, max(0, rem - 1), gloss + 1)
            return ok, 1 + n
        ok_a, n_a = check_symbolic_v2(rhs_lb, c0 // 2 + c1, rs, step, max(0, rem - 1), gloss + 1)
        if not ok_a:
            return False, 1 + n_a
        ok_b, n_b = check_symbolic_v2(rhs_lb, c0 // 2, [(1, c1)] + rs, step, max(0, rem - 1), gloss + 1)
        return ok_b, 1 + n_a + n_b
    clast = rest[-1][1]
    cs = [c0] + list(map(lambda x: x[1], rest))
    p_tot = sum(map(popcount, cs))
    a1_tot = sum(map(adj101, cs))
    a2_tot = sum(map(adj11, cs))
    a3_tot = sum(map(adj1001, cs))
    lhs = 16 * bit_len(clast) + 512 - tropical_v2_bonus(p_tot, a1_tot, a2_tot, a3_tot)
    if step >= 1 and lhs < rhs_lb + 16 * gloss:
        return True, 1
    if step >= 8:
        return False, 1
    ok, n = check_symbolic_v2(rhs_lb, 3 * c0 + 1, list(map(lambda gc: (gc[0], 3 * gc[1]), rest)), step + 1, rem, gloss)
    return ok, 1 + n


def lcg_step(state):
    return (6364136223846793005 * state + 1442695040888963407) & ((1 << 64) - 1)


def pick_distinct_bits(need, hi_exp, state, acc):
    if len(acc) == need:
        return acc, state
    nxt_state = lcg_step(state)
    bit = 1 + ((nxt_state >> 16) % (hi_exp - 1))
    if bit in acc:
        return pick_distinct_bits(need, hi_exp, nxt_state, acc)
    return pick_distinct_bits(need, hi_exp, nxt_state, acc + (bit,))


def fuzz_v2_step(trial, total, state):
    if trial >= total:
        return True
    s1 = lcg_step(state)
    q = 2 + ((s1 >> 20) % 8)  # popcount in {2..9}
    s2 = lcg_step(s1)
    hi_exp = 30 + ((s2 >> 20) % 220)  # 30..249 bits (> 2^27)
    bits, s3 = pick_distinct_bits(q - 2, hi_exp - 1, s2, ())
    n = reduce(lambda a, b: a + (1 << b), bits, 1 + (1 << (hi_exp - 1)))
    assert n > 134217728 and n % 2 == 1 and popcount(n) == q
    assert adj101(n) + adj11(n) + adj1001(n) + 1 <= popcount(n)
    assert drops_within_k(tropical_v2_pot, n, 8)
    return fuzz_v2_step(trial + 1, total, s3)


def verify_tropical_v2_and_foils():
    # N-realizability triage 1: coarse pop=9 leaf corresponds to 805306687, which drops at k=2 under v1 (-2)
    phantom9 = 805306687
    assert phantom9 == 63 + (1 << 8) + 3 * (1 << 28)
    assert popcount(phantom9) == 9 and drops_within_k(tropical_v1_pot, phantom9, 8)

    # N-realizability triage 2: genuine pop=10 hard wall 268436223 defeats v1 across 1<=k<=9, drops at k=5 under v2
    n_wall = 268436223
    assert n_wall == (1 << 28) + 767 and n_wall > 134217728 and popcount(n_wall) == 10
    assert not drops_within_k(tropical_v1_pot, n_wall, 9)
    assert tropical_v2_pot(iter_syr(5, n_wall)) < tropical_v2_pot(n_wall)

    # 4-foil audits on tropical_v2_pot:
    assert iter_syr(2, 5, 3, -1) == 5 and iter_syr(7, 17, 3, -1) == 17
    assert Fraction(5, 7) == syr_rat(syr_rat(Fraction(5, 7), 3, 1), 3, 1)
    assert Fraction(-5, 7) == syr_rat(syr_rat(Fraction(-5, 7), 3, -1), 3, -1)
    assert iter_syr(3, 13, 5, 1) == 13 and iter_syr(3, 17, 5, 1) == 17

    # Exact symbolic closure for all popcount in {2..9}, k_max = 8
    def verify_pop(pop):
        k = pop - 1
        rhs_lb = 520 - 9 * k
        ok, _ = check_symbolic_v2(rhs_lb, 1, [(1, 1)] * k)
        assert ok
        return True

    assert all(map(verify_pop, range(2, 10)))
    assert fuzz_v2_step(0, 1500, 20261129)


def word_c_rotate(S, w_tuple, r):
    def term(k):
        bit = w_tuple[(k + r) % S]
        if bit == 0:
            return 0
        ones_after = sum(map(lambda j: w_tuple[(j + r) % S], range(k + 1, S)))
        return (3 ** ones_after) * (1 << k)

    return sum(map(term, range(S)))


def lax_matrix(S, w_tuple):
    def entry(i, j):
        off = 2 if j == (i + 1) % S else 0
        diag = (3 if w_tuple[i] == 1 else 1) if j == i else 0
        return off - diag

    return sp.Matrix(S, S, entry)


def slope_prod(w_tuple, start, length):
    S = len(w_tuple)
    return reduce(lambda acc, m: acc * (3 if w_tuple[(start + m) % S] == 1 else 1), range(length), 1)


def verify_lax_hankel_for_word(S, w_tuple, idxs):
    D = (1 << S) - (3 ** sum(w_tuple))
    L = lax_matrix(S, w_tuple)
    C_vec = sp.Matrix(S, 1, lambda i, _: word_c_rotate(S, w_tuple, i))
    w_vec = sp.Matrix(S, 1, lambda i, _: w_tuple[i])
    assert L * C_vec == D * w_vec
    if S >= 2:
        assert int(L.det()) == ((-1) ** (S - 1)) * D
    r = len(idxs)
    H = sp.Matrix(r, r, lambda u, v: word_c_rotate(S, w_tuple, idxs[u] + v))
    U = sp.Matrix(r, r, lambda u, v: (1 << (r - 1 - v)) * slope_prod(w_tuple, idxs[u], v))
    prod_C = reduce(lambda acc, u: acc * word_c_rotate(S, w_tuple, idxs[u]), range(r), 1)
    assert ((1 << (r * (r - 1))) * int(H.det()) - prod_C * int(U.det())) % D == 0
    return int(H.det()), D


def verify_lax_hankel_all():
    # Signed -17 cycle (S = 11, A = 7, D = -139): D^r | det(H_r) across r = 1..4
    minus17_w = (1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0)
    h1, d17 = verify_lax_hankel_for_word(11, minus17_w, (0,))
    assert d17 == -139 and h1 % d17 == 0 and h1 != 0
    h2, _ = verify_lax_hankel_for_word(11, minus17_w, (0, 3))
    assert h2 % (d17 ** 2) == 0 and h2 != 0
    h3, _ = verify_lax_hankel_for_word(11, minus17_w, (8, 3, 4))
    assert h3 % (d17 ** 3) == 0 and h3 != 0
    h4, _ = verify_lax_hankel_for_word(11, minus17_w, (0, 3, 4, 8))
    assert h4 % (d17 ** 4) == 0 and h4 != 0

    # 4-foil breaks: ghostWord57 (S=4, D=7) and minusCycle5Word (S=5, D=5)
    ghost57 = (1, 1, 0, 0)
    hg2, d_g = verify_lax_hankel_for_word(4, ghost57, (0, 1))
    assert d_g == 7 and hg2 % (d_g ** 2) != 0
    hg3, _ = verify_lax_hankel_for_word(4, ghost57, (2, 1, 0))
    assert hg3 % (d_g ** 3) != 0

    minus5 = (1, 0, 1, 1, 0)
    hm2, d_m5 = verify_lax_hankel_for_word(5, minus5, (0, 1))
    assert d_m5 == 5 and hm2 % (d_m5 ** 2) != 0
    hm3, _ = verify_lax_hankel_for_word(5, minus5, (4, 1, 0))
    assert hm3 % (d_m5 ** 3) != 0

    # Trivial 1-2 cycle (S = 2, D = 1): det(L) = -1, det(H_2) = -3, det(H_3) = 0 (2-periodic!)
    triv2 = (1, 0)
    ht2, d_t = verify_lax_hankel_for_word(2, triv2, (0, 1))
    ht3, _ = verify_lax_hankel_for_word(2, triv2, (0, 1, 0))
    assert d_t == 1 and ht2 == -3 and ht3 == 0


def check_ast_loop_free():
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=__file__)
    forbidden = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    bad = list(filter(lambda node: isinstance(node, forbidden), ast.walk(tree)))
    assert len(bad) == 0
    print("AST_CLEAN")


def main():
    verify_cross_fiber_identities()
    verify_tropical_v2_and_foils()
    verify_lax_hankel_all()
    check_ast_loop_free()
    print("EISENSTEIN_WANG_V2_LAB_ALL_PASSED")


if __name__ == "__main__":
    main()
