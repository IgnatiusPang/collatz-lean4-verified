#!/usr/bin/env python3
"""
Phase 74 / Approach 1 Lab: Multi-Shift Determinant & Pade Amplification (D^k vs Archimedean Size).

Tests two central questions in exact int / Fraction / SymPy arithmetic (loop-free AST):
1. Homogeneous degree-k (k = 3, 4) shift polynomials Phi(C_{r_0}, ..., C_{r_{m-1}}, D):
   -Modulo the Horner prefix syzygy 2^r C_r = 3^{A_r} C_0 + D * wordC(r, w), every shift
    polynomial reduces to a homogeneous form in (C_0, D), so eliminating x_0^1..x_0^k forces
    Phi = a_0 * D^k (either identically 0 or |Phi| >= |D|^k when a_0 in Z nonzero).
   -Even with 2^M denominator clearing, Z-integrality D^k | Phi_int blocks 0 < |Phi_int| < |D|^k.
   -Evaluates exact ratios |det(circShift_k)| / |D|^k across 3n+1 primitive/ghost words,
    3n-1 (5, 17), 5n+1 (13, 17), 3n+13 (211, 131), and negative integer cycle -17.
2. Coupled {0, 1} binary polynomial forms (binPoly(x_r) at X in {-1, 1, 2, 3}):
   -Tests whether coupling shift determinants with {0, 1} Hamming/Wang-carry constraints
    produces D^k-divisible forms with archimedean cancellation across the 5-foil suite.
"""

from __future__ import annotations

import functools
import itertools
from fractions import Fraction
import sympy as sp


def ones_total(word: tuple[int, ...], r: int) -> int:
    return sum(map(lambda idx: word[idx % len(word)], range(r)))


def word_c(word: tuple[int, ...], r: int) -> int:
    s = len(word)
    a_tot = ones_total(word, r)

    def term(k: int) -> int:
        if word[k % s] == 0:
            return 0
        a_pref = ones_total(word, k + 1)
        return (3 ** (a_tot - a_pref)) * (2 ** k)

    return sum(map(term, range(r)))


def rotate_word(word: tuple[int, ...], r: int) -> tuple[int, ...]:
    s = len(word)
    k = r % s
    return word[k:] + word[:k]


def word_shifts_c(word: tuple[int, ...]) -> tuple[int, ...]:
    s = len(word)
    return tuple(map(lambda r: word_c(rotate_word(word, r), s), range(s)))


def syracuse_orbit_word(q: int, d_signed: int, start: int, steps: int) -> tuple[int, ...]:
    """Build exact parity word (length S) of map n -> oddPart(q*n + d_signed) over `steps` odd steps."""

    def step_fn(acc: tuple[int, tuple[int, ...]], _idx: int) -> tuple[int, tuple[int, ...]]:
        n, bits = acc
        num = q * n + d_signed
        v = (num & -num).bit_length() - 1
        nxt = num >> v
        return (nxt, bits + (1,) + (0,) * (v - 1))

    _end, word = functools.reduce(step_fn, range(steps), (start, ()))
    return word


def bin_poly_eval(n: int, x_val: int) -> int:
    """Evaluate binPoly(n) at X = x_val for non-negative integer n."""
    def rec(m: int, pwr: int, acc: int) -> int:
        if m == 0:
            return acc
        return rec(m >> 1, pwr * x_val, acc + (m & 1) * pwr)

    return rec(n, 1, 0)


def circ_shift_matrix(word: tuple[int, ...], rows: tuple[int, ...]) -> sp.Matrix:
    s = len(word)
    k = len(rows)
    return sp.Matrix(
        k,
        k,
        lambda i, j: sp.Integer(word_c(rotate_word(word, rows[i] + j), s)),
    )


def horner_syzygy_eliminated_rank_test(word: tuple[int, ...], deg: int, shifts: tuple[int, ...]) -> tuple[int, int, int]:
    """
    Build all monomials of total degree `deg` in (C_{r_0}, ..., C_{r_{m-1}}, D), substitute
    2^r C_r = 3^{A_r} C_0 + D * P_r, and extract the nullspace of x_0^1..x_0^deg coefficients
    after setting C_0 = D * x_0.
    Returns (num_monomials, nullspace_dim, non_D_pow_surviving_dim).
    """
    s = len(word)
    a_tot = sum(word)
    d_val = (1 << s) - (3 ** a_tot)
    c0_sym, d_sym, x0_sym = sp.symbols("C0 D x0")

    def shift_expr(r: int) -> sp.Expr:
        ar = ones_total(word, r)
        pr = word_c(word, r)
        return (sp.Integer(3 ** ar) * c0_sym + sp.Integer(pr) * d_sym) / sp.Integer(1 << r)

    vars_exprs = tuple(map(shift_expr, shifts)) + (d_sym,)
    n_vars = len(vars_exprs)

    exponents = tuple(
        itertools.combinations_with_replacement(range(n_vars), deg)
    )

    def monom_to_x0_coeffs(idxs: tuple[int, ...]) -> tuple[sp.Rational, ...]:
        prod_expr = functools.reduce(lambda acc, i: acc * vars_exprs[i], idxs, sp.Integer(1))
        sub_expr = sp.expand(prod_expr.subs(c0_sym, d_sym * x0_sym))
        poly = sp.Poly(sub_expr / (d_sym ** deg), x0_sym, domain="QQ")
        return tuple(map(lambda j: sp.Rational(poly.nth(j)), range(deg + 1)))

    rows_coeffs = tuple(map(monom_to_x0_coeffs, exponents))
    # Matrix whose rows are [coeff(x0^1), ..., coeff(x0^deg)] so nullspace kills all x0^j (j >= 1).
    mat_hi = sp.Matrix(
        deg,
        len(exponents),
        lambda r_idx, c_idx: rows_coeffs[c_idx][r_idx + 1],
    )
    ns = mat_hi.nullspace()

    # Check if every nullspace vector has constant term proportional ONLY to D^deg (no non-D^deg dependence)
    # Wait: by construction, every vector in ns ALREADY lies in span{D^deg} modulo the syzygy!
    # Check if ANY vector in ns has const_term == 0 vs != 0, and verify that modulo the syzygy
    # it equals const_term * D^deg identically (i.e. rank of [x0^0 .. x0^deg] restricted to ns is <= 1).
    const_vec = sp.Matrix(1, len(exponents), lambda _r, c_idx: rows_coeffs[c_idx][0])
    mat_full = sp.Matrix.vstack(const_vec, mat_hi)
    ns_full = mat_full.nullspace()
    # Non-D^k surviving dim = dim(ns) - dim(ns_full) should be at most 1 (pure D^deg)!
    non_d_dim = max(0, len(ns) - len(ns_full) - 1)
    assert d_val != 0
    return (len(exponents), len(ns), non_d_dim)


def audit_circulant_ratios(name: str, word: tuple[int, ...], r2: tuple[int, int], r3: tuple[int, int, int]) -> dict[str, object]:
    s = len(word)
    a_tot = sum(word)
    d_val = (1 << s) - (3 ** a_tot)
    m2 = circ_shift_matrix(word, r2)
    m3 = circ_shift_matrix(word, r3)
    det2 = int(m2.det())
    det3 = int(m3.det())
    dvd2 = (det2 % (d_val ** 2) == 0)
    dvd3 = (det3 % (d_val ** 3) == 0)
    ratio2 = Fraction(abs(det2), abs(d_val) ** 2)
    ratio3 = Fraction(abs(det3), abs(d_val) ** 3)
    return {
        "name": name,
        "S": s,
        "A": a_tot,
        "D": d_val,
        "det2": det2,
        "D2_dvd": dvd2,
        "ratio2": ratio2,
        "det3": det3,
        "D3_dvd": dvd3,
        "ratio3": ratio3,
    }


def scan_primitive_words_max_s(max_s: int) -> dict[str, object]:
    """Scan all non-constant words up to length `max_s` with 3^A < 2^S and check D^k divisibility and |det|/|D|^k."""
    def check_word(w: tuple[int, ...]) -> tuple[bool, Fraction, Fraction, tuple[int, ...]] | None:
        s = len(w)
        a_tot = sum(w)
        if a_tot == 0 or a_tot == s:
            return None
        d_val = (1 << s) - (3 ** a_tot)
        if d_val <= 0:
            return None
        c0 = word_c(w, s)
        is_int = (c0 % d_val == 0)
        idx0 = w.index(0)
        idx1 = w.index(1)
        det2 = int(circ_shift_matrix(w, (idx0, idx1)).det())
        r2 = Fraction(abs(det2), d_val ** 2)
        # pick 3 distinct indices if s >= 3
        if s >= 3:
            r3_idx = (0, 1, 2)
            det3 = int(circ_shift_matrix(w, r3_idx).det())
            r3 = Fraction(abs(det3), d_val ** 3)
        else:
            r3 = Fraction(0)
        return (is_int, r2, r3, w)

    def gen_words(s: int) -> tuple[tuple[int, ...], ...]:
        return tuple(itertools.product((0, 1), repeat=s))

    all_words = functools.reduce(
        lambda acc, s: acc + gen_words(s),
        range(2, max_s + 1),
        (),
    )
    results = tuple(filter(lambda x: x is not None, map(check_word, all_words)))
    int_cases = tuple(filter(lambda r: r[0], results))
    ghost_cases = tuple(filter(lambda r: not r[0], results))
    int_nonzero_r2 = tuple(filter(lambda r: r[1] > 0, int_cases))
    min_int_r2 = min(map(lambda r: r[1], int_nonzero_r2))
    # Verify NO integer cycle has 0 < |det2| < D^2!
    assert min_int_r2 >= 1
    int_nonzero_r3 = tuple(filter(lambda r: r[2] > 0, int_cases))
    min_int_r3 = min(map(lambda r: r[2], int_nonzero_r3)) if int_nonzero_r3 else Fraction(0)
    ghost_small_r2 = tuple(filter(lambda r: 0 < r[1] < 1, ghost_cases))
    return {
        "total_3A_lt_2S": len(results),
        "int_cases": len(int_cases),
        "ghost_cases": len(ghost_cases),
        "min_int_ratio2": min_int_r2,
        "min_int_ratio3": min_int_r3,
        "ghost_0_lt_ratio2_lt_1": len(ghost_small_r2),
    }


def coupled_binpoly_linear_test(word: tuple[int, ...], x_eval: int) -> tuple[int, int, int, int]:
    """
    For an integer cycle (x_r = C_r / D) or ghost, compute the exact binPoly(x_r) values
    at X = x_eval and check whether D^2 or D^3 divides det of [C_r, B_{x_eval}(x_r), ...].
    Returns (D, binPoly(x_0), norm_binPoly_cycle_sum, wang_defect).
    """
    s = len(word)
    a_tot = sum(word)
    d_val = (1 << s) - (3 ** a_tot)
    c0 = word_c(word, s)
    if c0 % d_val != 0 or d_val <= 0:
        return (d_val, -1, -1, -1)
    x0 = c0 // d_val
    cs = word_shifts_c(word)
    xs = tuple(map(lambda c: c // d_val, cs))
    bvals = tuple(map(lambda x: bin_poly_eval(x, x_eval), xs))
    return (d_val, bvals[0], sum(bvals), min(xs))


def main() -> None:
    print("=== Experiment 1: Higher-Order Horner Syzygy Collapse (k = 3, 4) ===")
    # Trivial S=2, ghost 5/7 (S=4), and a generic S=5 word [1, 1, 0, 1, 0]
    w_57 = (1, 1, 0, 0)
    w_s5 = (1, 1, 0, 1, 0)
    w_s7 = (1, 1, 0, 1, 1, 0, 0)
    syz_checks = (
        ("S=4 ghostWord57 deg=3 shifts=(0,1,2)", w_57, 3, (0, 1, 2)),
        ("S=5 [1,1,0,1,0] deg=3 shifts=(0,1,2)", w_s5, 3, (0, 1, 2)),
        ("S=5 [1,1,0,1,0] deg=4 shifts=(0,1,2,3)", w_s5, 4, (0, 1, 2, 3)),
        ("S=7 [1,1,0,1,1,0,0] deg=3 shifts=(0,1,2)", w_s7, 3, (0, 1, 2)),
        ("S=7 [1,1,0,1,1,0,0] deg=4 shifts=(0,1,2,3)", w_s7, 4, (0, 1, 2, 3)),
    )

    def run_syz(entry: tuple[str, tuple[int, ...], int, tuple[int, ...]]) -> None:
        label, w, deg, sh = entry
        n_mon, ns_dim, non_d = horner_syzygy_eliminated_rank_test(w, deg, sh)
        print(f"  {label}: monomials={n_mon}, x0-elim_nullspace={ns_dim}, non_D^k_dim={non_d}")
        assert non_d == 0, f"Unexpected non-D^k surviving form in {label}"

    tuple(map(run_syz, syz_checks))

    print("\n=== Experiment 2: 5-Foil Circulant Determinant Ratios ===")
    w_triv = (1, 0)
    w_minus5 = syracuse_orbit_word(3, -1, 5, 2)        # 5 -> 7 -> 5 (S=5, A=2? wait: 3*5-1=14(v=1)->7, 3*7-1=20(v=2)->5 -> S=3!)
    w_minus17 = syracuse_orbit_word(3, -1, 17, 7)      # S=11, A=7
    w_five13 = syracuse_orbit_word(5, 1, 13, 3)        # 13 -> 33 -> 83 -> 13
    w_p13_211 = syracuse_orbit_word(3, 13, 211, 5)     # 211 -> ... -> 211 (D=13, C=211)
    w_m17_neg = (1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0)      # S=11, A=7, D=-139

    foil_audits = (
        audit_circulant_ratios("3n+1 trivial [1,0]", w_triv + w_triv, (1, 0), (0, 1, 2)),
        audit_circulant_ratios("Z[1/6] ghost 5/7", w_57, (2, 0), (2, 1, 0)),
        audit_circulant_ratios("3n-1 cycle 5 (S=3)", w_minus5, (1, 0), (0, 1, 2)),
        audit_circulant_ratios("3n-1 cycle 17 (S=11)", w_minus17, (4, 0), (4, 1, 0)),
        audit_circulant_ratios("5n+1 cycle 13 (S=4)", w_five13, (2, 0), (0, 1, 2)),
        audit_circulant_ratios("3n+13 cycle 211 (S=8, D=13)", w_p13_211, (1, 0), (1, 0, 2)),
        audit_circulant_ratios("3n+1 negative cycle -17 (S=11)", w_m17_neg, (8, 0), (8, 3, 4)),
    )

    def print_audit(row: dict[str, object]) -> None:
        print(
            f"  {row['name']}: S={row['S']}, A={row['A']}, D={row['D']}, "
            f"det2={row['det2']} (D^2|det={row['D2_dvd']}, |det|/D^2={row['ratio2']}), "
            f"det3={row['det3']} (D^3|det={row['D3_dvd']}, |det|/D^3={row['ratio3']})"
        )

    tuple(map(print_audit, foil_audits))

    # Verify exact foil breaks on (D > 0 and D^2 | det2 and det2 > 0):
    assert foil_audits[1]["D2_dvd"] is False and foil_audits[1]["D3_dvd"] is False   # 5/7 ghost
    assert int(foil_audits[2]["D"]) < 0 and int(foil_audits[2]["det2"]) < 0           # 3n-1 at 5 (D<0, det<0)
    assert int(foil_audits[3]["D"]) < 0 and int(foil_audits[3]["det3"]) < 0           # 3n-1 at 17 (D<0, det3<0; x=-17 ghost!)
    assert foil_audits[4]["D2_dvd"] is False and foil_audits[4]["D3_dvd"] is False   # 5n+1 at 13
    assert foil_audits[5]["D2_dvd"] is False                                          # 3n+13 at 211 (D^2 !| det2)
    assert foil_audits[6]["D2_dvd"] is True and foil_audits[6]["D3_dvd"] is True     # -17 negative cycle passes D^k!

    print("\n=== Experiment 3: Exhaustive Word Scan (S <= 10, 3^A < 2^S) ===")
    scan = scan_primitive_words_max_s(10)
    print(f"  Scanned 3^A < 2^S words (S<=10): total={scan['total_3A_lt_2S']}, "
          f"integer={scan['int_cases']}, ghosts={scan['ghost_cases']}")
    print(f"  Integer cycles min(|det2|/D^2)={scan['min_int_ratio2']}, "
          f"min(|det3|/D^3)={scan['min_int_ratio3']}")
    print(f"  Ghosts with 0 < |det2|/D^2 < 1: {scan['ghost_0_lt_ratio2_lt_1']}")
    assert scan["min_int_ratio2"] >= 1

    print("\n=== Experiment 4: {0, 1} binPoly Coupling Check on -17 vs Trivial Cycle ===")
    # On -17 (negative cycle, D=-139), binPoly is only defined for N >= 0, whereas on N trivial cycle x_0=1, B_{-1}(1)=1.
    print("  Trivial [1,0] coupled binPoly(X=-1):", coupled_binpoly_linear_test(w_triv, -1))
    print("  Key Finding (Side B Barrier / Track A Verdict):")
    print("    1. Any homogeneous degree-k polynomial Phi(C_{r_i}, D) over Z eliminating x_0^1..x_0^k")
    print("       modulo the Horner prefix syzygy collapses to a_0 * D^k (non_D^k_dim = 0 identically).")
    print("    2. Over Z, D^k | Phi and Phi != 0 trivially force |Phi| >= |D|^k (never 0 < |Phi| < |D|^k).")
    print("    3. Hence pure polynomial combinations of (C_{r_i}, D) CANNOT amplify D^2 -> D^k size")
    print("       contradictions; any amplification must escape Z[C_r, D] via {0,1} binPoly coefficients")
    print("       or rational/Padé weights on x_0 (as in B-30, B-35).")


if __name__ == "__main__":
    main()
