#!/usr/bin/env python3
"""
Phase 69A lab: prefactor-free base range for the `2.91 ^ n` lcm bound.

Claim (exact integers only):  lcm(1..n) * 100^n <= 291^n  for every n <= 212940.

Parts:
  1. Exact verification at every n where lcm(1..n) changes (between changes the left side
     gains a factor 100 and the right side a factor 291, so the inequality persists).
  2. Location of max lcm(1..n)^(1/n): exact screen `lcm(1..n) * 100^n > 280^n`, then exact
     pairwise comparison `L_n^m > L_m^n` among the screened candidates.
  3. Greedy block chain mirroring `chainOk` in
     `CollatzAnalytic/CollatzAnalytic/LcmBase291Cert.lean`: state (L, a) with
     lcm(1..a-1) | L; a segment of depth d sets L' = lcm(L, a..a+2^d-1) and checks
     L' * 100^a <= 291^a, which covers every n in [a, a + 2^d).
  4. `--emit-lean` prints the depth list as a Lean definition.

Run from the repository root:
  python3 simulations/certificates/lcm_base_291_cert.py [--emit-lean]
"""

import ast
import itertools
import math
import pathlib
import sys
from functools import reduce

N_MAX = 212940
D_MAX = 20
NUM, DEN = 291, 100


def scaled_le(lcm_value, p_den, p_num):
    """Exact test of lcm_value * p_den <= p_num, with an exact bit-length shortcut."""
    easy = lcm_value.bit_length() + p_den.bit_length() < p_num.bit_length()
    return easy or lcm_value * p_den <= p_num


# ---------------------------------------------------------------- 1. exact verification


def verify_change(state, n, lcm_n):
    _lcm, last, p100, p280, p291, checked, bad, cands = state
    q100, q280, q291 = p100 * 100 ** (n - last), p280 * 280 ** (n - last), p291 * NUM ** (n - last)
    good = scaled_le(lcm_n, q100, q291)
    is_cand = not scaled_le(lcm_n, q100, q280)
    return (lcm_n, n, q100, q280, q291, checked + 1, bad + (() if good else (n,)),
            cands + (((n, lcm_n),) if is_cand else ()))


def verify_step(state, n):
    lcm_n = math.lcm(state[0], n)
    return state if lcm_n == state[0] else verify_change(state, n, lcm_n)


def exact_verification():
    final = reduce(verify_step, range(2, N_MAX + 1), (1, 1, 100, 280, NUM, 1, (), ()))
    return (final[0], final[5], final[6], final[7])


def better(best, cand):
    (m, lm), (n, ln) = best, cand
    return cand if ln ** m > lm ** n else best


def strictly_best(best, cands):
    (m, lm) = best
    return all(map(lambda c: c[0] == m or c[1] ** m < lm ** c[0], cands))


# ---------------------------------------------------------------- 3. greedy block chain


def block_lcm(lo, hi):
    return math.lcm(*range(lo, hi))


def depth_states(lcm_prev, a):
    first = (0, math.lcm(lcm_prev, a))
    grow = lambda s, d: (d, math.lcm(s[1], block_lcm(a + 2 ** (d - 1), a + 2 ** d)))
    return itertools.accumulate(range(1, D_MAX + 1), grow, initial=first)


def chain_step(state, _):
    lcm_prev, a, _d, p_den, p_num, _prev = state
    passing = tuple(itertools.takewhile(lambda s: scaled_le(s[1], p_den, p_num),
                                        depth_states(lcm_prev, a)))
    assert passing, ("claim fails at", a)
    d, lcm_new = passing[-1]
    return (lcm_new, a + 2 ** d, d, p_den * DEN ** (2 ** d), p_num * NUM ** (2 ** d), a)


def greedy_chain():
    start = (1, 1, None, DEN, NUM, 0)
    states = itertools.islice(itertools.accumulate(itertools.repeat(None), chain_step, initial=start), 1, None)
    steps = tuple(map(lambda s: (s[1], s[2]), itertools.takewhile(lambda s: s[5] <= N_MAX, states)))
    return tuple(map(lambda s: s[1], steps)), steps[-1][0]


def lean_lcm_block(d, a):
    return a if d == 0 else math.lcm(lean_lcm_block(d - 1, a), lean_lcm_block(d - 1, a + 2 ** (d - 1)))


def lean_chain_step(state, d):
    lcm_prev, a, good, p_den, p_num = state
    lcm_new = math.lcm(lcm_prev, lean_lcm_block(d, a))
    return (lcm_new, a + 2 ** d, good and lcm_new * p_den <= p_num,
            p_den * DEN ** (2 ** d), p_num * NUM ** (2 ** d))


def lean_chain_ok(depths):
    final = reduce(lean_chain_step, depths, (1, 1, True, DEN, NUM))
    return final[2] and N_MAX < final[1]


# ---------------------------------------------------------------- 4. Lean emission


def chunk_line(chunk):
    return "   " + ", ".join(map(str, chunk))


def emit_lean(depths):
    chunks = map(lambda i: depths[i:i + 20], range(0, len(depths), 20))
    return "def lcm291Depths : List ℕ :=\n  [" + ",\n".join(map(chunk_line, chunks)).lstrip() + "]"


def ast_gate():
    tree = ast.parse(pathlib.Path(__file__).read_text())
    bad = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While, ast.ListComp,
                                                ast.SetComp, ast.DictComp, ast.GeneratorExp)),
                       ast.walk(tree)))
    assert not bad
    return "AST gate: no for/while/comprehension nodes"


def main():
    sys.setrecursionlimit(10000)
    lcm_top, checked, bad, cands = exact_verification()
    print("exact check lcm(1..n) * 100^n <= 291^n at the %d change points n <= %d: failures = %s"
          % (checked, N_MAX, bad))
    assert not bad
    print("bit length of lcm(1..%d): %d" % (N_MAX, lcm_top.bit_length()))
    cand_ns = tuple(map(lambda c: c[0], cands))
    print("n with lcm(1..n)^(1/n) > 2.8 (exact screen, %d values): %s" % (len(cand_ns), cand_ns))
    best = reduce(better, cands)
    assert strictly_best(best, cands)
    print("argmax of lcm(1..n)^(1/n) over 1 <= n <= %d: n = %d (exact pairwise comparison)"
          % (N_MAX, best[0]))
    print("  2825^n < lcm * 1000^n: %s ;  lcm * 1000^n < 2826^n: %s"
          % (2825 ** best[0] < best[1] * 1000 ** best[0], best[1] * 1000 ** best[0] < 2826 ** best[0]))
    depths, reach = greedy_chain()
    print("greedy chain: %d segments, reaches a = %d (> %d), max depth %d, singleton segments %d"
          % (len(depths), reach, N_MAX, max(depths), depths.count(0)))
    assert lean_chain_ok(depths)
    print("Lean chainOk model on the depth list: True")
    print(emit_lean(depths) if "--emit-lean" in sys.argv else "(pass --emit-lean to print the Lean depth list)")
    print(ast_gate())
    print("LCM_BASE_291_CERT_ALL_PASSED")


if __name__ == "__main__":
    main()
