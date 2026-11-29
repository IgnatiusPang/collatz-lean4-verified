#!/usr/bin/env python3
"""
Loop-free exact lab for Phase 65 Wall 3: forward overflow carry transducer (mod 2^W) coupled with the
backward 3-adic ancestor filter (mod 3^k).

Questions tested (exact int arithmetic only):
  1. Output lock: with N = iterSyracuse t (2^W u + r0) at the first overflow step t and
     e = v2(3^t u + q_r0), is 2^e * N = q_r0 (mod 3^t) for every u?            (expected: yes)
  2. Does that lock exclude any post-overflow target for ALL upper blocks u?  (prediction: no)
     Constructive test: for every unshielded r0 and every odd target N with 3 !| N, solve for u with
     iterSyracuse t (2^W u + r0) = N exactly.
  3. How does the backward k-step ancestor residue set mod 3^k of Mersenne / whip states behave?

Run from the repository root:  python3 simulations/discovery/bidirectional_23_automaton_lab.py
"""

import ast
from functools import reduce
import pathlib
import sys

THRESH = 1 << 27


def val2(n):
    return (n & -n).bit_length() - 1


def odd_part(n):
    return n >> val2(n)


def syr_step(n):
    return odd_part(3 * n + 1)


def syr_val(n):
    return val2(3 * n + 1)


def orbit(k, n):
    """[(x_j, S_j)] for j = 0..k."""
    return reduce(lambda acc, _: acc + [(syr_step(acc[-1][0]), acc[-1][1] + syr_val(acc[-1][0]))], range(k), [(n, 0)])


def iter_syr(k, n):
    return reduce(lambda x, _: syr_step(x), range(k), n)


def overflow_data(r0, W):
    """(t, q) with t the first overflow step and q = 2^(S_t - W) * syracuseStep(x_{t-1})."""
    orb = orbit(W, r0)
    t = next(filter(lambda j: orb[j][1] >= W, range(1, W + 1)))
    return t, (1 << (orb[t][1] - W)) * syr_step(orb[t - 1][0])


def w_shielded(W, r):
    orb = orbit(W, r)
    return any(map(
        lambda k: orb[k][1] < W and 3 ** k < (1 << orb[k][1]) and orb[k][0] < r + ((1 << W) - (1 << (W - orb[k][1])) * 3 ** k),
        range(1, W + 1),
    ))


def solve_upper_block(r0, W, target):
    """Smallest-exponent u >= 1 with iterSyracuse t (2^W u + r0) = target (target odd, 3 !| target)."""
    t, q = overflow_data(r0, W)
    mod = 3 ** t
    period = 2 * 3 ** (t - 1)
    e = next(filter(lambda j: (pow(2, j, mod) * target - q) % mod == 0 and (1 << j) * target > q + mod, range(4 * period + 400)))
    u = ((1 << e) * target - q) // mod
    return t, q, e, u


def check_lock(r0, W, u):
    t, q = overflow_data(r0, W)
    n = (1 << W) * u + r0
    raw = 3 ** t * u + q
    out = iter_syr(t, n)
    assert out == odd_part(raw)
    assert ((1 << val2(raw)) * out - q) % 3 ** t == 0
    return True


def backward_ancestor_classes(target, k):
    """Residues mod 3^k of all k-step Syracuse ancestors m of `target` with valuations <= 2*3^k each."""
    bound = 2 * 3 ** k + 2

    def preds(n):
        return list(map(lambda v: ((1 << v) * n - 1) // 3,
                        filter(lambda v: ((1 << v) * n - 1) % 3 == 0 and (((1 << v) * n - 1) // 3) % 2 == 1, range(1, bound))))

    level = reduce(lambda acc, _: list(set(reduce(lambda a, b: a + b, map(preds, acc), []))), range(k), [target])
    return set(map(lambda m: m % 3 ** k, level)), len(level)


def verify_ast_clean(path_str):
    tree = ast.parse(pathlib.Path(path_str).read_text(encoding="utf-8"))
    banned = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    hits = list(filter(lambda node: isinstance(node, banned), ast.walk(tree)))
    assert not hits, f"AST loop/comprehension violation: {hits}"
    print("AST_CLEAN")


def main():
    W = 16
    survivors = list(filter(lambda r: not w_shielded(W, r), range(1, 1 << W, 2)))
    assert len(survivors) == 2904
    us = [0, 1, 2048, (1 << 30) + 7]
    assert all(map(lambda r: all(map(lambda u: check_lock(r, W, u), us)), survivors))
    print("LOCK_OK: 2^e * out = q (mod 3^t) on", len(survivors), "survivors x", len(us), "upper blocks")

    # q is always a unit mod 3 (needed for surjectivity).
    assert all(map(lambda r: overflow_data(r, W)[1] % 3 != 0, survivors))

    targets = [2 ** 29 - 1, 715827881, 805306367, 2 ** 31 - 1, 1, 5, 7, 134217729 + 2, 3 ** 20 + 2, 10 ** 12 + 39]
    assert all(map(lambda n: n % 2 == 1 and n % 3 != 0, targets))

    def hit(pair):
        r0, target = pair
        t, q, e, u = solve_upper_block(r0, W, target)
        n = (1 << W) * u + r0
        assert u >= 1 and iter_syr(t, n) == target, (r0, target)
        return n

    pairs = reduce(lambda acc, r: acc + list(map(lambda tg: (r, tg), targets)), survivors[::60], [])
    ns = list(map(hit, pairs))
    above = sum(map(lambda n: 1 if n > THRESH else 0, ns))
    print(f"SURJECTIVE_OK: {len(pairs)} (r0, target) pairs realised exactly; {above} with n > 2^27")
    print("  => PREDICTION HELD: the 3^t-adic lock excludes NO odd target coprime to 3 (incl. 2^29 - 1 and whip seeds).")

    # Example for the Lean non-vacuity witness.
    r0 = survivors[0]
    t, q, e, u = solve_upper_block(r0, W, 2 ** 29 - 1)
    print(f"  witness: r0={r0}, W={W}, t={t}, q={q}, e={e}, bitlen(u)={u.bit_length()}")

    # W = 20 spot check on a sample of unshielded residues.
    sample20 = list(filter(lambda r: not w_shielded(20, r), range(1, 1 << 20, 2 * 997)))
    assert all(map(lambda r: check_lock(r, 20, 12345), sample20))
    assert all(map(lambda r: iter_syr(solve_upper_block(r, 20, 2 ** 29 - 1)[0], (1 << 20) * solve_upper_block(r, 20, 2 ** 29 - 1)[3] + r) == 2 ** 29 - 1, sample20[::5]))
    print(f"W20_OK on {len(sample20)} sampled unshielded residues")

    # Backward ancestor residue classes mod 3^k.
    def back_row(k):
        cls_m, cnt_m = backward_ancestor_classes(2 ** 29 - 1, k)
        cls_w, cnt_w = backward_ancestor_classes(715827881, k)
        units = 2 * 3 ** (k - 1)
        return f"  k={k}: Mersenne 2^29-1 -> {len(cls_m)}/{3 ** k} classes ({cnt_m} ancestors sampled); whip seed -> {len(cls_w)}/{3 ** k}; unit classes = {units}"

    print("BACKWARD ancestor residue classes (mod 3^k):")
    print("\n".join(map(back_row, [1, 2, 3])))

    # Foils.
    assert (2 * odd_part(3 * 5 - 1)) % 3 == 2           # 3n - 1 flips the congruence
    assert (5 ** 3 * 7) % 27 != 0                        # 5n + 1: the upper term 5^t u does not vanish mod 3^t
    print("FOILS_OK (3n-1 flips residue; 5n+1 upper term survives mod 3^t; statement is pointwise in u)")
    verify_ast_clean(__file__)
    print("BIDIRECTIONAL_23_AUTOMATON_LAB_ALL_PASSED")


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
