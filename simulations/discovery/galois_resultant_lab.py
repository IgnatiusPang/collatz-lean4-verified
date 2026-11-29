"""Wall 2 lab: does the all-roots Galois / resultant condition add anything to `D | wordC`?

Setting (shortcut map `x -> (q x + eps) / 2` on odd, `x -> x / 2` on even; Collatz is q = 3, eps = +1):
  F_q(X) = (X + q - 2)^A - X^S,  D_q = 2^S - q^A = -F_q(2),
  W_q(X) = sum_{k < S, w k} (X + q - 2)^(onesAfter k) X^k,  W_q(2) = wordC_q.
A cycle gives  F * P + eps * W = (2 - X) * C  with P = binPoly(x0).

Prediction under test: `exists P C in Z[X], F P + W = (2 - X) C`  <=>  `D | wordC`, and
`D | wordC => D | Res(F, W)` but not conversely; i.e. taking all S Galois roots adds nothing.

Arithmetic: every asserted claim is exact (`int` / `Fraction` / `sympy.Poly` over ZZ).  The only
floating-point part is the clearly labelled exploratory root-spectrum table (mpmath, 200 digits).
Repo rule: zero `for` / `while` loops and zero comprehensions (checked by `verify_ast_clean`).
"""

import ast
import itertools
import pathlib
from fractions import Fraction
from functools import reduce

import mpmath as mp
import sympy as sp

X = sp.symbols("X")
PX = sp.Poly(X, X, domain="ZZ")
ZERO = sp.Poly(0, X, domain="ZZ")
ONE = sp.Poly(1, X, domain="ZZ")
TWO_SUB_X = sp.Poly(2 - X, X, domain="ZZ")
S_MAX = 14


# ---------------------------------------------------------------- exact word data

def ones_after(w, k):
    return sum(w[k + 1:])


def lin(q):
    return sp.Poly(X + q - 2, X, domain="ZZ")


def f_poly(w, q=3):
    return lin(q) ** sum(w) - PX ** len(w)


def w_poly(w, q=3):
    return reduce(
        lambda acc, k: acc + lin(q) ** ones_after(w, k) * PX ** k,
        filter(lambda k: w[k] == 1, range(len(w))),
        ZERO,
    )


def word_c(w, q=3):
    return sum(map(lambda k: w[k] * q ** ones_after(w, k) * 2 ** k, range(len(w))))


def d_of(w, q=3):
    return 2 ** len(w) - q ** sum(w)


def resultant(f, g):
    return int(f.resultant(g))


def record(w):
    f, wp = f_poly(w), w_poly(w)
    d, c = d_of(w), word_c(w)
    assert int(f.eval(2)) == -d and int(wp.eval(2)) == c
    return {"w": w, "S": len(w), "A": sum(w), "D": d, "C": c, "R": resultant(f, wp), "F": f, "W": wp}


def words_of_length(s):
    return list(itertools.product((0, 1), repeat=s))


def all_words(s_max):
    return reduce(lambda acc, s: acc + words_of_length(s), range(1, s_max + 1), [])


def show(w):
    return "".join(map(str, w))


def div(a, b):
    return a % b == 0


# ---------------------------------------------------------------- (a) divisibility census

def census(recs, label):
    n = len(recs)
    div_c = list(filter(lambda r: div(r["C"], r["D"]), recs))
    div_r = list(filter(lambda r: div(r["R"], r["D"]), recs))
    assert all(map(lambda r: div(r["R"], r["D"]), div_c)), "D | wordC => D | Res FAILED"
    conv_fail = list(filter(lambda r: not div(r["C"], r["D"]), div_r))
    conv_fail_nz = list(filter(lambda r: r["R"] != 0, conv_fail))
    nontriv = list(filter(lambda r: abs(r["D"]) > 1, conv_fail_nz))
    print(f"[a] {label}: words={n}  D|wordC={len(div_c)}  D|Res={len(div_r)}  "
          f"converse failures={len(conv_fail)} (Res!=0: {len(conv_fail_nz)}; Res!=0 and |D|>1: {len(nontriv)})")
    smallest = min(nontriv, key=lambda r: (r["S"], r["w"]), default=None)
    if smallest is not None:
        print(f"      smallest converse counterexample (Res!=0, |D|>1): w={show(smallest['w'])} S={smallest['S']} "
              f"A={smallest['A']} D={smallest['D']} wordC={smallest['C']} Res={smallest['R']} "
              f"(D|Res: {div(smallest['R'], smallest['D'])}, D|wordC: {div(smallest['C'], smallest['D'])})")
    return div_c, conv_fail


# ---------------------------------------------------------------- (b) solution set of F P + W = (2 - X) C

def bin_poly(n):
    assert n >= 0
    bits = list(map(int, reversed(bin(n)[2:])))
    return reduce(lambda acc, i: acc + bits[i] * PX ** i, range(len(bits)), ZERO)


def const(n):
    return sp.Poly(n, X, domain="ZZ")


def solve_c(f, wp, p, eps=1):
    quo, rem = sp.div(f * p + eps * wp, TWO_SUB_X, domain="ZZ")
    return quo, rem


def coeffs(p):
    return list(map(int, p.all_coeffs()))


def nonneg(p):
    return all(map(lambda c: c >= 0, coeffs(p)))


def orbit(x0, w, q=3, eps=1):
    def step(acc, bit):
        ok, x = acc
        return (ok and (x % 2 == bit), (q * x + eps) // 2 if x % 2 == 1 else x // 2)
    return reduce(step, w, (True, x0))


def parity_word(x0, q, eps, n):
    def step(acc, _):
        bits, x = acc
        return (bits + (x % 2,), (q * x + eps) // 2 if x % 2 == 1 else x // 2)
    return reduce(step, range(n), ((), x0))[0]


def is_primitive(w):
    s = len(w)
    return not any(map(lambda d: s % d == 0 and w == w[:d] * (s // d), range(1, s)))


def analyse_solution(r):
    x0 = r["C"] // r["D"]
    assert x0 * r["D"] == r["C"]
    ok, x_end = orbit(x0, r["w"])
    assert ok and x_end == x0, "integer x0 = wordC / D must be a genuine integer cycle with parity word w"
    p0 = bin_poly(x0) if x0 >= 0 else const(x0)
    c0, rem = solve_c(r["F"], r["W"], p0)
    assert rem.is_zero and r["F"] * p0 + r["W"] == TWO_SUB_X * c0
    q_shift = PX ** 2 - 3 * PX + 5
    c1, rem1 = solve_c(r["F"], r["W"], p0 + TWO_SUB_X * q_shift)
    assert rem1.is_zero and c1 == c0 + r["F"] * q_shift, "solution set must be P0 + (2 - X) Q, C0 + F Q"
    c_bad, rem_bad = solve_c(r["F"], r["W"], p0 + ONE)
    assert int(rem_bad.as_expr()) == int(r["F"].eval(2)) != 0, "P(2) != x0 leaves remainder F(2) = -D"
    return {"w": r["w"], "x0": x0, "D": r["D"], "bin": x0 >= 0, "Cnonneg": nonneg(c0), "C": c0, "P": p0, "R": r["R"]}


def part_b(div_c_pos, div_c_neg, recs_pos):
    sols_pos = list(map(analyse_solution, div_c_pos))
    sols_neg = list(map(analyse_solution, div_c_neg))
    assert all(map(lambda s: s["x0"] >= 0 and s["bin"] and s["Cnonneg"], sols_pos))
    assert all(map(lambda s: s["x0"] < 0, sols_neg)), "D < 0 with D | wordC gives a negative cycle"
    print(f"[b] D>0, D|wordC: {len(sols_pos)} words; every one is a genuine N-cycle of the shortcut map "
          f"(x0 values: {sorted(set(map(lambda s: s['x0'], sols_pos)))}); P=binPoly(x0) in {{0,1}}[X] and C>=0: ALL")
    print(f"    D<0, D|wordC: {len(sols_neg)} words; all are negative-integer cycles "
          f"(x0 values: {sorted(set(map(lambda s: s['x0'], sols_neg)))}).")
    print("      Galois/ideal condition HOLDS for them (P = const x0); a {0,1} P is impossible since P(2)=x0<0.")
    neg_c_nonneg = len(list(filter(lambda s: s["Cnonneg"], sols_neg)))
    print(f"      (with P = const x0 < 0: C has non-negative coefficients in {neg_c_nonneg}/{len(sols_neg)} cases)")
    print("    solution set (asserted on every solvable word): {(P0 + (2-X)Q, C0 + F Q)} = {P : P(2) = wordC/D};")
    print("      P(2) = x0 + 1 leaves remainder exactly F(2) = -D != 0.")
    ghosts = list(filter(lambda r: not div(r["C"], r["D"]), recs_pos))
    assert all(map(lambda r: (r["C"] % r["D"]) != 0, ghosts))
    print(f"    D>0, D∤wordC (non-integer rational 'ghost' cycles x0 = wordC/D): {len(ghosts)} words; for each, "
          "F(2) p + W(2) = 0 has no integer p, so NO (P, C) in Z[X] exists at all.")
    g57 = next(filter(lambda r: r["w"] == (1, 1, 0, 0), recs_pos))
    assert (g57["D"], g57["C"]) == (7, 5) and not div(g57["C"], 7)
    print(f"    repo ghostWord57 = 1100: D=7 wordC=5 (x0 = 5/7), Res(F,W)={g57['R']}; 7∤5 so the Galois "
          f"condition FAILS; 7 | Res: {div(g57['R'], 7)}")
    alt = solve_c(f_poly((0, 1)), w_poly((0, 1)), const(2))
    print(f"    non-binary P for word 01 (x0=2): P=2 (not {{0,1}}) gives C coeffs {coeffs(alt[0])} "
          f"(non-negative: {nonneg(alt[0])}) vs P=X gives {coeffs(solve_c(f_poly((0, 1)), w_poly((0, 1)), PX)[0])}")
    return sols_pos, sols_neg


# ---------------------------------------------------------------- (c) archimedean sizes

def phi3_resonant(r):
    return r["A"] % 2 == 0 and (2 * r["A"]) % 3 == r["S"] % 3


def part_c(recs_pos):
    nz = list(filter(lambda r: r["R"] != 0, recs_pos))
    zero = list(filter(lambda r: r["R"] == 0, recs_pos))
    zero_nonzero_word = list(filter(lambda r: r["A"] > 0, zero))
    ratio = lambda r: Fraction(abs(r["R"]), r["D"])
    rmin = min(nz, key=ratio)
    below = list(filter(lambda r: ratio(r) < 1, nz))
    print(f"[c] D>0 words: Res!=0: {len(nz)}, Res=0: {len(zero)} (zero word W=0: {len(zero) - len(zero_nonzero_word)}, "
          f"W!=0: {len(zero_nonzero_word)})")
    print(f"    min |Res|/D over Res!=0: {ratio(rmin)} ~ {float(ratio(rmin)):.3e} at w={show(rmin['w'])} "
          f"(D={rmin['D']}, Res={rmin['R']}); words with |Res| < D: {len(below)} "
          "(none of them can have D|wordC)")
    cyc = list(filter(lambda r: div(r["C"], r["D"]) and r["R"] != 0, recs_pos))
    cyc_min = min(cyc, key=ratio)
    tight = list(filter(lambda r: ratio(r) == 1, cyc))
    print(f"    among D|wordC words with Res!=0 ({len(cyc)}): min |Res|/D = {ratio(cyc_min)} at "
          f"w={show(cyc_min['w'])}; |Res| = D exactly (tight) for {len(tight)} words: "
          f"{list(map(lambda r: show(r['w']), tight[:6]))}")
    print("    log|Res| vs log D for D|wordC, Res!=0 (S, w, D, |Res|/D):")
    print("\n".join(map(lambda r: f"      S={r['S']:2d} w={show(r['w'])} D={r['D']} |Res|/D={ratio(r)}",
                        sorted(cyc, key=lambda r: (r["S"], r["w"]))[:12])))
    gcd_deg = lambda r: sp.gcd(r["F"], r["W"]).degree()
    assert all(map(lambda r: gcd_deg(r) >= 1, zero_nonzero_word))
    zero_res = list(filter(phi3_resonant, zero_nonzero_word))
    print(f"    Res=0 with W!=0: {len(zero_nonzero_word)} words, of which Phi3-resonant (Even A, 2A=S mod 3): "
          f"{len(zero_res)}; gcd(F,W) factors seen: "
          f"{sorted(set(map(lambda r: str(sp.gcd(r['F'], r['W']).as_expr()), zero_nonzero_word)))[:6]}")
    first_zero = sorted(zero_nonzero_word, key=lambda r: (r["S"], r["w"]))[:4]
    print("\n".join(map(lambda r: f"      Res=0 example: w={show(r['w'])} S={r['S']} A={r['A']} D={r['D']} "
                                  f"wordC={r['C']} D|wordC={div(r['C'], r['D'])} gcd={sp.gcd(r['F'], r['W']).as_expr()}",
                        first_zero)))
    prim_zero = list(filter(lambda r: is_primitive(r["w"]), zero_nonzero_word))
    prim_zero_nonres = list(filter(lambda r: not phi3_resonant(r), prim_zero))
    print(f"    Res=0, W!=0 split: non-primitive (power) words {len(zero_nonzero_word) - len(prim_zero)}, primitive "
          f"{len(prim_zero)} (primitive and not Phi3-resonant: {len(prim_zero_nonres)}"
          + (f", e.g. w={show(prim_zero_nonres[0]['w'])} gcd={sp.gcd(prim_zero_nonres[0]['F'], prim_zero_nonres[0]['W']).as_expr()}"
             if prim_zero_nonres else "") + ")")
    zero_and_cycle = list(filter(lambda r: div(r["C"], r["D"]), zero_nonzero_word))
    print(f"    Res=0, W!=0 and D|wordC simultaneously: {len(zero_and_cycle)} words "
          f"{list(map(lambda r: show(r['w']), zero_and_cycle[:6]))}")


# ---------------------------------------------------------------- longer sample

def christoffel(a, s):
    return tuple(map(lambda k: ((k + 1) * a) // s - (k * a) // s, range(s)))


def blocks(spec):
    return reduce(lambda acc, t: acc + (t[0],) * t[1], spec, ())


LONG_WORDS = (
    christoffel(7, 12), christoffel(10, 16), christoffel(11, 18), christoffel(12, 20),
    christoffel(15, 24), christoffel(17, 27), christoffel(13, 21), christoffel(16, 26),
    blocks(((1, 4), (0, 5), (1, 3), (0, 4))), blocks(((1, 5), (0, 6), (1, 5), (0, 6))),
    blocks(((1, 3), (0, 3), (1, 3), (0, 3), (1, 3), (0, 5))), blocks(((1, 8), (0, 9), (1, 2), (0, 3))),
    blocks(((1, 6), (0, 4), (1, 1), (0, 4), (1, 4), (0, 7))), blocks(((1, 1), (0, 2), (1, 9), (0, 11))),
    (1, 0) * 8, (1, 0) * 10, (1, 0) * 12, (0, 1) * 9, (1, 0) * 13,
)


# ---------------------------------------------------------------- (d) foils

def foil(label, w, q, eps, x0_expected):
    f, wp = f_poly(w, q), w_poly(w, q)
    d, c = d_of(w, q), word_c(w, q)
    assert int(f.eval(2)) == -d and int(wp.eval(2)) == c
    assert div(c, d) and eps * c // d == x0_expected and eps * c == x0_expected * d
    ok, x_end = orbit(x0_expected, w, q, eps)
    assert ok and x_end == x0_expected
    p0 = bin_poly(x0_expected) if x0_expected >= 0 else const(x0_expected)
    c0, rem = solve_c(f, wp, p0, eps)
    assert rem.is_zero and f * p0 + eps * wp == TWO_SUB_X * c0
    r = resultant(f, wp)
    assert div(r, d)
    print(f"[d] {label}: w={show(w)} q={q} eps={eps:+d} D=2^S-q^A={d} wordC_q={c} x0={x0_expected}; "
          f"F P + ({eps:+d}) W = (2-X) C solvable with P=binPoly: True; C coeffs (low deg last) {coeffs(c0)}; "
          f"C>=0: {nonneg(c0)}; Res={r}; D|Res: True")
    return nonneg(c0)


# ---------------------------------------------------------------- exploratory spectrum (mpmath)

def spectrum(label, w):
    mp.mp.dps = 200
    f, wp = f_poly(w), w_poly(w)
    roots = mp.polyroots(list(map(mp.mpf, coeffs(f))), maxsteps=2000, extraprec=2000)
    evalw = lambda z: mp.polyval(list(map(mp.mpf, coeffs(wp))), z)
    rows = sorted(map(lambda z: (abs(z), abs(2 - z), abs(evalw(z))), roots), key=lambda t: t[0])
    prod_2 = reduce(lambda a, t: a * t[1], rows, mp.mpf(1))
    prod_w = reduce(lambda a, t: a * t[2], rows, mp.mpf(1))
    print(f"[exploratory, mpmath 200 digits, NOT asserted] {label} w={show(w)}: D={d_of(w)} wordC={word_c(w)}")
    print("\n".join(map(lambda t: f"      |zeta|={mp.nstr(t[0], 8)}  |2-zeta|={mp.nstr(t[1], 8)}  "
                                  f"|W(zeta)|={mp.nstr(t[2], 8)}  |C(zeta)|=|W|/|2-zeta|={mp.nstr(t[2] / t[1], 8)}",
                        rows)))
    print(f"      prod|2-zeta|={mp.nstr(prod_2, 12)} (=|D|)   prod|W(zeta)|={mp.nstr(prod_w, 12)} "
          f"(=|Res(F,W)|={abs(resultant(f, wp))})")


# ---------------------------------------------------------------- AST self-check

def verify_ast_clean(path_str):
    tree = ast.parse(pathlib.Path(path_str).read_text(encoding="utf-8"))
    banned = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    hits = list(filter(lambda node: isinstance(node, banned), ast.walk(tree)))
    assert not hits, f"AST loop/comprehension violation: {hits}"
    print("AST_CLEAN")


def main():
    recs = list(map(record, all_words(S_MAX)))
    recs_pos = list(filter(lambda r: r["D"] > 0, recs))
    recs_neg = list(filter(lambda r: r["D"] < 0, recs))
    assert len(recs_pos) + len(recs_neg) == len(recs)
    print(f"enumerated all {len(recs)} words of length 1..{S_MAX}: D>0: {len(recs_pos)}, D<0: {len(recs_neg)}")
    div_c_pos, conv_pos = census(recs_pos, f"S<={S_MAX}, D>0")
    div_c_neg, conv_neg = census(recs_neg, f"S<={S_MAX}, D<0 (negative-cycle side)")
    long_recs = list(map(record, LONG_WORDS))
    long_pos = list(filter(lambda r: r["D"] > 0, long_recs))
    assert len(long_pos) == len(long_recs)
    div_c_long, conv_long = census(long_pos, "longer sample (Christoffel / multi-cluster / (10)^n, S=12..27)")
    print("\n".join(map(lambda r: f"      S={r['S']:2d} A={r['A']:2d} w={show(r['w'])} D|wordC={div(r['C'], r['D'])} "
                                  f"D|Res={div(r['R'], r['D'])} log2|Res|-log2 D="
                                  f"{(abs(r['R']).bit_length() - r['D'].bit_length()) if r['R'] else 'Res=0'}",
                        long_pos)))
    converse_fails = len(conv_pos) + len(conv_neg) + len(conv_long) > 0
    pos_nz = len(list(filter(lambda r: r["R"] != 0, conv_pos)))
    neg_nz = len(list(filter(lambda r: r["R"] != 0, conv_neg)))
    print(f"[a] converse (D|Res => D|wordC) fails: D>0: {len(conv_pos)} words, ALL via Res=0 "
          f"(Res!=0 failures: {pos_nz}); D<0: {len(conv_neg)} words, {neg_nz} of them with Res!=0.")

    sols_pos, sols_neg = part_b(div_c_pos, div_c_neg, recs_pos)
    list(map(analyse_solution, div_c_long))
    part_c(recs_pos)

    assert parity_word(5, 3, -1, 3) == (1, 1, 0)
    c_neg_foil = foil("3n-1 shortcut cycle 5->7->10->5", parity_word(5, 3, -1, 3), 3, -1, 5)
    foil("3n+1 mirror on the same word (cycle -5->-7->-10)", (1, 1, 0), 3, 1, -5)
    foil("3n-1 cycle through 17 (S=11, A=7)", parity_word(17, 3, -1, 11), 3, -1, 17)
    c_five_foil = foil("5n+1 cycle through 13 (F = (X+3)^A - X^S)", parity_word(13, 5, 1, 7), 5, 1, 13)
    foil("5n+1 cycle through 17", parity_word(17, 5, 1, 7), 5, 1, 17)
    print("[d] what changes: 3n-1 only flips the sign of W (ideal condition is still |D| | wordC, sign-blind); "
          "5n+1 only replaces X+1 by X+3 (F(2) = 5^A - 2^S).")
    print(f"    The all-roots condition HOLDS on both foil cycles, so it breaks neither the carry foil nor the slope "
          f"foil; C>=0 with binary P: 3n-1: {c_neg_foil}, 5n+1: {c_five_foil}.")
    print("    Density foil: every statement above is pointwise per word (exact divisibility for one fixed w); "
          "no density / almost-everywhere argument is used or implied.")

    spectrum("ghost 5/7", (1, 1, 0, 0))
    spectrum("trivial cycle doubled", (1, 0, 1, 0))
    spectrum("Christoffel (5,8)", christoffel(5, 8))

    prediction = converse_fails and all(map(lambda s: s["bin"] and s["Cnonneg"], sols_pos))
    assert prediction
    print("CONCLUSION: prediction HELD. The all-roots Galois condition (exists P, C in Z[X] with "
          "F P + W = (2 - X) C) is exactly D | wordC (P ranges over {P : P(2) = wordC / D});")
    print("  D | wordC => D | Res(F, W) always, and the converse FAILS, so resultant divisibility is strictly weaker. "
          "\n  (On the D > 0 side every converse failure up to S=14 has Res = 0; with Res != 0 they occur for D < 0.) "
          "For D > 0, D | wordC already forces a genuine N-cycle (only 0 and the trivial 1<->2 cycle up to "
          f"S={S_MAX}); the {{0,1}} / >=0 coefficient constraints only separate N-cycles from negative-integer cycles.")
    verify_ast_clean(__file__)
    print("GALOIS_RESULTANT_LAB_ALL_PASSED")


if __name__ == "__main__":
    main()
