#!/usr/bin/env python3
"""
Loop-free Krasikov-Lagarias Grid65 LP certificate solver & Lean 4 generator.

Domain: k = 12 (3^12 = 531,441), N = 2 * 3^11 = 354,294 = 54 * 6,561 unit classes.
Grid65 step multiplier: mu = 332 / 329 (65 * log2(332/329) = 0.851218 > 17/20 = 0.85 > 0.84).
Integer multipliers: D_den = 1_000_000, A_num = 554_316, B_num = 1_411_897.

Strictly loop-free implementation (zero `for` statements, zero comprehensions).
"""

from __future__ import annotations

import os
import sys
from functools import reduce
import numpy as np

sys.setrecursionlimit(20000)

K = 12
MOD3K = 3 ** K          # 531441
MOD3K1 = 3 ** (K - 1)   # 177147
N = 2 * MOD3K1          # 354294
NF = 2 * (3 ** (K - 2)) # 118098
BLK = 54
NBLK = N // BLK         # 6561
SUBBLK = NBLK // 3      # 2187

D_DEN = 1_000_000
A_NUM = 554_316
B_NUM = 1_411_897

ATTRIBUTION_BLOCK = """/-!
## References & Attribution
- Mathematical method: I. Krasikov and J. C. Lagarias, "Bounds for the 3x+1 problem using
  difference inequalities", *Acta Arithmetica* 109 (2003), 237–258 (`krasikov-lagarias2003`).
- Lean 4 LP-certificate inspiration (`Grid50` / `Krasikov50`, exponent `0.8676`):
  M. Sharpe, `msharpe248/collatz`, licensed under the MIT License (`sharpe-collatz`).
  Independent clean-room Lean 4 formalization adapted to `CollatzLean.reachesOneCount`.
-/"""


def unit_to_res(i: np.ndarray) -> np.ndarray:
    return 3 * (i // 2) + np.where(i % 2 == 0, 1, 2)


def res_to_unit(m: np.ndarray) -> np.ndarray:
    return 2 * (m // 3) + np.where(m % 3 == 1, 0, 1)


def float_step(
    c: np.ndarray,
    _: int,
    dbl: np.ndarray,
    has_odd: np.ndarray,
    f0: np.ndarray,
    a_fl: float,
    b_fl: float,
) -> np.ndarray:
    c_min = np.minimum(c[:NF], np.minimum(c[NF : 2 * NF], c[2 * NF :]))
    nxt = a_fl * c[dbl] + np.where(has_odd, b_fl * c_min[f0], 0.0)
    nxt = nxt / nxt.max()
    return 0.5 * c + 0.5 * nxt


def polish_int(
    cq: np.ndarray,
    dbl: np.ndarray,
    has_odd: np.ndarray,
    f0: np.ndarray,
    steps_left: int,
) -> tuple[np.ndarray, int]:
    cq_min = np.minimum(cq[:NF], np.minimum(cq[NF : 2 * NF], cq[2 * NF :]))
    rhs = A_NUM * cq[dbl] + np.where(has_odd, B_NUM * cq_min[f0], 0)
    bad = D_DEN * cq > rhs
    n_bad = int(bad.sum())
    if n_bad == 0 or steps_left == 0:
        return cq, n_bad
    cq_next = np.where(bad, rhs // D_DEN, cq)
    return polish_int(cq_next, dbl, has_odd, f0, steps_left - 1)


def pack_block_hex(block_vals: np.ndarray) -> str:
    # Pack 54 uint16 weights little-endian into a single 864-bit hex literal.
    pairs = zip(range(BLK), block_vals.tolist())
    acc = reduce(lambda s, kv: s | (int(kv[1]) << (16 * kv[0])), pairs, 0)
    return f"(T3.leaf {hex(acc)})"


def build_tree_expr(leaves: list[str], start: int, step: int, depth: int) -> str:
    if depth == 0:
        return leaves[start]
    s0 = build_tree_expr(leaves, start, step * 3, depth - 1)
    s1 = build_tree_expr(leaves, start + step, step * 3, depth - 1)
    s2 = build_tree_expr(leaves, start + 2 * step, step * 3, depth - 1)
    return f"(T3.node {s0} {s1} {s2})"


def emit_tree_module(out_path: str, def_name: str, part_label: str, cq: np.ndarray, blk_offset: int) -> None:
    blocks = np.split(cq[blk_offset * BLK : (blk_offset + SUBBLK) * BLK], SUBBLK)
    leaves = list(map(pack_block_hex, blocks))
    # Split into 27 depth-4 (81-leaf) sub-definitions matching least-significant trit order in `lookup7`.
    sub_exprs = list(map(lambda k: build_tree_expr(leaves, k, 27, 4), range(27)))
    sub_defs = "\n".join(
        map(lambda k: f"private def sub_{k} : T3 :=\n  {sub_exprs[k]}", range(27))
    )
    sub_names = list(map(lambda k: f"sub_{k}", range(27)))
    top_expr = build_tree_expr(sub_names, 0, 1, 3)
    content = (
        "import CollatzLean.KrasikovGrid65Base\n\n"
        "namespace CollatzLean\n\n"
        f"{ATTRIBUTION_BLOCK}\n\n"
        f"{sub_defs}\n\n"
        f"/-- Grid65 certificate ternary tree {part_label} "
        f"(blocks `{blk_offset}..{blk_offset + SUBBLK - 1}`). -/\n"
        f"def {def_name} : T3 :=\n"
        f"  {top_expr}\n\n"
        "end CollatzLean\n"
    )
    with open(out_path, "w", encoding="utf-8") as fh:
        fh.write(content)


def main() -> None:
    # Verify exact integer Grid65 & exponent invariants
    assert 554316 * (332 ** 65) <= 1_000_000 * (329 ** 65)
    assert 1411897 * (329 ** 38) <= 1_000_000 * (332 ** 38)
    assert (2 ** 17) * (329 ** 1300) < (332 ** 1300)

    idx = np.arange(N, dtype=np.int64)
    m = unit_to_res(idx)
    dbl = res_to_unit((2 * m) % MOD3K)
    has_odd = (m % 9 == 2) | (m % 9 == 8)
    f0 = np.where(has_odd, res_to_unit(((2 * m - 1) // 3) % MOD3K1), 0)

    # Strict float multipliers to build positive slack before integer quantization
    a_fl = 0.5543155
    b_fl = 1.4118965
    c0 = np.ones(N, dtype=np.float64)
    c_conv = reduce(
        lambda c, step: float_step(c, step, dbl, has_odd, f0, a_fl, b_fl),
        range(1800),
        c0,
    )

    cq0 = np.clip(np.floor(c_conv / c_conv.max() * 65000.0).astype(np.int64), 1, 65000)
    cq, n_bad = polish_int(cq0, dbl, has_odd, f0, 500)

    assert n_bad == 0, f"Polishing left {n_bad} violations!"
    assert int(cq.min()) >= 1, f"Min weight {int(cq.min())} < 1!"
    assert int(cq.max()) <= 65000, f"Max weight {int(cq.max())} > 65000!"

    # Independent reference check of all N states
    cq_min = np.minimum(cq[:NF], np.minimum(cq[NF : 2 * NF], cq[2 * NF :]))
    lhs = D_DEN * cq
    rhs = A_NUM * cq[dbl] + np.where(has_odd, B_NUM * cq_min[f0], 0)
    assert int((lhs > rhs).sum()) == 0

    root_dir = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    lean_dir = os.path.join(root_dir, "CollatzLean")
    emit_tree_module(os.path.join(lean_dir, "KrasikovCertTree0.lean"), "certSubT0", "part 0", cq, 0)
    emit_tree_module(os.path.join(lean_dir, "KrasikovCertTree1.lean"), "certSubT1", "part 1", cq, SUBBLK)
    emit_tree_module(os.path.join(lean_dir, "KrasikovCertTree2.lean"), "certSubT2", "part 2", cq, 2 * SUBBLK)
    print(f"Generated Grid65 k=12 certificate: N={N}, min={int(cq.min())}, max={int(cq.max())}, bad={n_bad}")


if __name__ == "__main__":
    main()
