"""Wall 1 lab: can specialisations of the (2, 3) carry-Stokes identity prove Erdos's `2^H` conjecture?

Erdos: for H > 8 the base-3 expansion of 2^H contains a digit 2 (digit-2-free: H in {0, 2, 8}).
Lean objects mirrored exactly (`CollatzSynthesis/CollatzSynthesis/BivariateCarryStokes.lean`):
  genTile p q r d = ((q r + d) / p, (q r + d) % p),  genRowPass, genGridRows (left LSB-first radix p,
  top MSB-first radix q),  fluxR = sum r_ij X^i Y^j (west inputs),  fluxD = sum d_ij X^i Y^j (north
  inputs),  polyX / polyY boundary polynomials, and
  (q Y - 1) X R - (p - X) Y D = X (Y^W right - left) + p Y (X^H bottom - top).
The Erdos grid of `erdos_two_pow_base3_stokes_23` is left = replicate H 0, top = MSB trits of 2^H
(then bottom = 0..01, right = 0).

Prediction under test: no finite family of specialisations ((1,1) moments, X = -1, Y = omega) separates
genuine powers of two from {0,1}-trit "fakes", because the identity holds for every boundary datum.

Every asserted claim is exact (`int`, `sympy.Poly` over ZZ, Z[omega] as integer pairs).  HiGHS
(`scipy.optimize.milp`) is used only to *propose* integer pseudo-grids; each proposal is re-verified
exactly.  Repo rule: zero `for` / `while` loops and zero comprehensions (`verify_ast_clean`).
"""

import ast
import itertools
import pathlib
import random
from functools import reduce

import numpy as np
import sympy as sp
from scipy.optimize import Bounds, LinearConstraint, milp

X, Y = sp.symbols("X Y")
GENS = (X, Y)
PX = sp.Poly(X, *GENS, domain="ZZ")
PY = sp.Poly(Y, *GENS, domain="ZZ")
MILP_H = (8, 9, 10, 11, 12, 13)
MILP_SECONDS = 60


# ---------------------------------------------------------------- digits

def digits_lsb(n, b):
    return () if n == 0 else (n % b,) + digits_lsb(n // b, b)


def digits_msb(n, b):
    return tuple(reversed(digits_lsb(n, b)))


def count2(n):
    return digits_lsb(n, 3).count(2)


def from_lsb(ds, b):
    return reduce(lambda acc, d: acc * b + d, reversed(ds), 0)


def is_pow2(n):
    return n > 0 and n & (n - 1) == 0


def v2(n):
    return (n & -n).bit_length() - 1


# ---------------------------------------------------------------- Lean grid mirror

def gen_tile(p, q, r, d):
    return ((q * r + d) // p, (q * r + d) % p)


def gen_row_pass(p, q, r, ds):
    def step(acc, d):
        cell = gen_tile(p, q, acc[1], d)
        return (acc[0] + (cell[0],), cell[1], acc[2] + (acc[1],))
    return reduce(step, ds, ((), r, ()))


def gen_grid(p, q, left, top):
    def step(acc, l):
        row = gen_row_pass(p, q, l, acc[0])
        return (row[0], acc[1] + (row[1],), acc[2] + (row[2],), acc[3] + (acc[0],))
    out = reduce(step, left, (tuple(top), (), (), ()))
    return {"p": p, "q": q, "left": tuple(left), "top": tuple(top), "bottom": out[0],
            "right": out[1], "R": out[2], "D": out[3]}


def mat_poly(rows):
    cells = itertools.chain.from_iterable(
        map(lambda ir: map(lambda jc: ((ir[0], jc[0]), jc[1]), enumerate(ir[1])), enumerate(rows)))
    return sp.Poly.from_dict(dict(filter(lambda kv: kv[1] != 0, cells)), GENS, domain="ZZ")


def poly_x(ws):
    return mat_poly(tuple(map(lambda a: (a,), ws)))


def poly_y(ws):
    return mat_poly((tuple(ws),))


def stokes_sides(p, q, left, top, bottom, right, r_rows, d_rows):
    lhs = (q * PY - 1) * PX * mat_poly(r_rows) - (p - PX) * PY * mat_poly(d_rows)
    rhs = (PX * (PY ** len(top) * poly_x(right) - poly_x(left))
           + p * PY * (PX ** len(left) * poly_y(bottom) - poly_y(top)))
    return lhs, rhs


def grid_sides(g):
    return stokes_sides(g["p"], g["q"], g["left"], g["top"], g["bottom"], g["right"], g["R"], g["D"])


# ---------------------------------------------------------------- specialisations (exact)

def omega_pair(j):
    return ((1, 0), (0, 1), (-1, -1))[j % 3]


def add_at(d, key, val):
    return {**d, key: d.get(key, 0) + val}


def specialise(poly):
    terms = tuple(poly.terms())
    val = sum(map(lambda t: int(t[1]), terms))
    d_x = sum(map(lambda t: int(t[1]) * t[0][0], terms))
    d_y = sum(map(lambda t: int(t[1]) * t[0][1], terms))
    d_xy = sum(map(lambda t: int(t[1]) * t[0][0] * t[0][1], terms))
    x_neg = reduce(lambda d, t: add_at(d, t[0][1], (-1) ** t[0][0] * int(t[1])), terms, {})
    y_om = reduce(lambda d, t: add_at(add_at(d, (t[0][0], 0), omega_pair(t[0][1])[0] * int(t[1])),
                                      (t[0][0], 1), omega_pair(t[0][1])[1] * int(t[1])), terms, {})
    clean = lambda d: tuple(sorted(filter(lambda kv: kv[1] != 0, d.items())))
    return {"val": val, "dX": d_x, "dY": d_y, "dXY": d_xy, "Xneg": clean(x_neg), "Yom": clean(y_om)}


def spec_summary(s):
    xneg_at_1 = sum(map(lambda kv: kv[1], s["Xneg"]))
    om_at_1 = (sum(map(lambda kv: kv[1], filter(lambda kv: kv[0][1] == 0, s["Yom"]))),
               sum(map(lambda kv: kv[1], filter(lambda kv: kv[0][1] == 1, s["Yom"]))))
    return (s["val"], s["dX"], s["dY"], s["dXY"], xneg_at_1, len(s["Xneg"]), om_at_1, len(s["Yom"]))


def moments(rows):
    cells = tuple(itertools.chain.from_iterable(
        map(lambda ir: map(lambda jc: (ir[0], jc[0], jc[1]), enumerate(ir[1])), enumerate(rows))))
    return (sum(map(lambda c: c[2], cells)), sum(map(lambda c: c[0] * c[2], cells)),
            sum(map(lambda c: c[1] * c[2], cells)), sum(map(lambda c: c[0] * c[1] * c[2], cells)))


def check_grid(g):
    """Exact identity + the two Lean moment laws (`signed_stokes_unit_projection`,
    `signed_stokes_mixed_partial_one_one`) from raw digit arrays."""
    p, q, h, w = g["p"], g["q"], len(g["left"]), len(g["top"])
    lhs, rhs = grid_sides(g)
    assert (lhs - rhs).is_zero
    r0, r_x, r_y, r_xy = moments(g["R"])
    d0, d_x, d_y, d_xy = moments(g["D"])
    s_right, s_left = sum(g["right"]), sum(g["left"])
    s_bot, s_top = sum(g["bottom"]), sum(g["top"])
    right_x = sum(map(lambda ia: ia[0] * ia[1], enumerate(g["right"])))
    bot_y = sum(map(lambda jd: jd[0] * jd[1], enumerate(g["bottom"])))
    assert (q - 1) * r0 - (p - 1) * d0 == (s_right - s_left) + p * (s_bot - s_top)
    assert ((q - 1) * r_xy - (p - 1) * d_xy + q * r_x - (p - 1) * d_x + (q - 1) * r_y + d_y
            + q * r0 + d0 == w * (s_right + right_x) + p * h * (s_bot + bot_y))
    s_l, s_r = specialise(lhs), specialise(rhs)
    assert s_l == s_r
    return s_l


def case(label, n, h, p=2, q=3):
    g = gen_grid(p, q, (0,) * h, digits_msb(n, q))
    assert from_lsb(tuple(reversed(g["bottom"])), q) == n >> h
    assert from_lsb(g["right"], p) == n % (1 << h)
    return {"label": label, "n": n, "H": h, "W": len(g["top"]), "c2": count2(n), "pow2": is_pow2(n),
            "east0": sum(g["right"]) == 0, "bot1": sum(g["bottom"]) == 1, "spec": check_grid(g)}


def show(c):
    print(f"  {c['label']:<34} H={c['H']:>3} W={c['W']:>3} count2={c['c2']:>2} pow2={str(c['pow2']):<5} "
          f"east=0:{str(c['east0']):<5} bottom=1:{str(c['bot1']):<5} "
          f"(val,dX,dY,dXY,X=-1@Y=1,#coef,Y=w@X=1,#coef)={spec_summary(c['spec'])}")
    return c


# ---------------------------------------------------------------- part a / d

def part_a():
    free = tuple(filter(lambda h: count2(2 ** h) == 0, range(201)))
    print(f"[a] H <= 200 with no base-3 digit 2 in 2^H: {free}")
    assert free == (0, 2, 8)
    return free


def lift_survivors(acc, k):
    """Residues H mod 2*3^(k-1) whose low k trits of 2^H avoid the digit 2, from level k-1."""
    period_prev = 2 * 3 ** (k - 2)
    cands = itertools.chain.from_iterable(
        map(lambda h: map(lambda t: h + t * period_prev, range(3)), acc[-1]))
    keep = tuple(sorted(filter(lambda h: count2(pow(2, h, 3 ** k)) == 0, cands)))
    return acc + (keep,)


def part_d(k_max):
    levels = reduce(lift_survivors, range(2, k_max + 1), ((0,),))
    brute = lambda k: tuple(filter(lambda h: count2(pow(2, h, 3 ** k)) == 0, range(2 * 3 ** (k - 1))))
    assert all(map(lambda k: brute(k) == levels[k - 1], range(1, 9)))
    print("[d] 3-adic information (2 is a primitive root mod 3^k): residues H mod 2*3^(k-1) whose low k "
          "trits of 2^H avoid the digit 2")
    print("     k  period=2*3^(k-1)  survivors  density            (1/2)(2/3)^(k-1)")

    def row(k):
        period, surv = 2 * 3 ** (k - 1), len(levels[k - 1])
        assert surv == 2 ** (k - 1)
        print(f"    {k:>2}  {period:>15}  {surv:>9}  {sp.Rational(surv, period)!s:<18} "
              f"{float(sp.Rational(surv, period)):.6f}")
        return surv
    list(map(row, range(1, k_max + 1)))
    print(f"    k=3 survivors mod 18: {levels[2]}   k=4 survivors mod 54: {levels[3]}")
    assert levels[2] == (0, 2, 6, 8)
    print("    exact count 2^(k-1): the k-trit units with trits in {0,1} (lowest trit 1), each hit once.")
    return levels


# ---------------------------------------------------------------- part b: real vs genuine-integer fakes

def repunit3(k):
    return (3 ** k - 1) // 2


def zero_one_multiple(h, n_pow):
    """Smallest-found {0,1}-trit integer divisible by 2^h (subset sums of powers of 3 mod 2^h)."""
    def step(states, i):
        shifted = dict(map(lambda kv: ((kv[0] + 3 ** i) % (1 << h), kv[1] + 3 ** i), states.items()))
        return {**shifted, (3 ** i) % (1 << h): 3 ** i, **states}
    return reduce(step, range(n_pow), {}).get(0)


def random_word(rng, length):
    return from_lsb(tuple(map(lambda _: rng.randint(0, 1), range(length - 1))) + (1,), 3)


def part_b(levels):
    print("[b] exact identity + (1,1) moments + X=-1 + Y=omega, grid = (left = 0^H, top = MSB trits of n)")
    print("  -- real powers of two (H rows): bottom = 0..01, east = 0")
    reals = tuple(map(lambda h: case(f"2^{h}", 2 ** h, h), range(0, 61)))
    list(map(show, filter(lambda c: c["H"] in (2, 8, 9, 10, 16, 27, 40, 60), reals)))
    assert all(map(lambda c: c["east0"] and c["bot1"], reals))

    print("  -- fakes A: {0,1}-trit n, H = floor(log2 n) rows (bottom = 0..01 like a real, east != 0)")
    rng = random.Random(20261129)
    k12 = tuple(filter(lambda h: h > 8, levels[11]))[:3]
    names_a = (tuple(map(lambda k: (f"repunit3({k})=(3^{k}-1)/2", repunit3(k)), (3, 6, 18, 30)))
               + tuple(map(lambda k: (f"3^{k}+1", 3 ** k + 1), (2, 7, 17, 33)))
               + tuple(map(lambda i: (f"random01 word #{i}", random_word(rng, 12 + 9 * i)), range(4)))
               + tuple(map(lambda h: (f"2^{h} mod 3^12 (=2^{h} mod 3^12)", pow(2, h, 3 ** 12)), k12))
               + tuple(map(lambda h: (f"2^{h} mod 3^12 + 3^13", pow(2, h, 3 ** 12) + 3 ** 13), k12)))
    fakes_a = tuple(map(lambda ln: show(case(ln[0], ln[1], ln[1].bit_length() - 1)), names_a))
    assert all(map(lambda c: c["c2"] == 0 and not c["pow2"] and c["bot1"] and not c["east0"], fakes_a))
    assert all(map(lambda h: (pow(2, h, 3 ** 12) - 2 ** h) % 3 ** 12 == 0, k12))

    print("  -- fakes B: {0,1}-trit n = 2^h * m, H = h rows (east = 0 like a real, bottom = trits of m)")
    names_b = (tuple(map(lambda j: (f"repunit3(2^{j}), 2^{j + 1} | n", repunit3(2 ** j), j + 1), (2, 3, 4, 5, 6)))
               + tuple(map(lambda h: (f"01-trit multiple of 2^{h}", zero_one_multiple(h, 3 * h + 6), h),
                           (9, 12, 14))))
    fakes_b = tuple(map(lambda t: show(case(t[0], t[1], t[2])), names_b))
    assert all(map(lambda c: c["c2"] == 0 and not c["pow2"] and c["east0"] and not c["bot1"], fakes_b))
    assert all(map(lambda t: v2(t[1]) >= t[2] and t[1] > 2 ** t[2], names_b))
    assert all(map(lambda j: v2(repunit3(2 ** j)) == j + 1, range(1, 9)))

    print("  -- the identity is boundary-universal: 300 random (n, H) incl. digit-2 words, (p,q) in "
          "{(2,3),(3,2),(2,4),(2,5)}")

    def rand_case(i):
        p, q = ((2, 3), (3, 2), (2, 4), (2, 5))[i % 4]
        left = tuple(map(lambda _: rng.randrange(p), range(rng.randint(0, 9))))
        top = tuple(map(lambda _: rng.randrange(q), range(rng.randint(0, 9))))
        return check_grid(gen_grid(p, q, left, top))
    list(map(rand_case, range(300)))
    print(f"  identity residual == 0 and both Lean moment laws hold on all {len(reals)} reals, "
          f"{len(fakes_a) + len(fakes_b)} fakes, 300 random grids.")
    return reals, fakes_a, fakes_b


# ---------------------------------------------------------------- part c: pseudo-grids with the REAL boundary

FAMILIES = ("m11", "xneg", "yom", "dxneg")


def family_slices(h, w):
    return {"m11": (0, 4), "xneg": (4, 5 + w), "yom": (5 + w, 7 + w + 2 * h), "dxneg": (7 + w + 2 * h, 8 + 2 * w + 2 * h)}


def mono_vec(a, b, h, w):
    """Functionals on X^a Y^b: [(1,1), dX, dY, dXdY | X=-1: coeff of Y^b | Y=omega: coeffs (a,1),(a,omega)
    | d/dX at X=-1: coeff of Y^b]."""
    sl = family_slices(h, w)
    vec = np.zeros(sl["dxneg"][1], dtype=np.int64)
    vec[0:4] = (1, a, b, a * b)
    vec[sl["xneg"][0] + b] = (-1) ** a
    vec[sl["yom"][0] + 2 * a] = omega_pair(b)[0]
    vec[sl["yom"][0] + 2 * a + 1] = omega_pair(b)[1]
    vec[sl["dxneg"][0] + b] = a * (-1) ** (a + 1)
    return vec


def r_column(i, j, h, w, q):
    return q * mono_vec(i + 1, j + 1, h, w) - mono_vec(i + 1, j, h, w)


def d_column(i, j, h, w, p):
    base = -p * mono_vec(i, j + 1, h, w) + mono_vec(i + 1, j + 1, h, w)
    return base + (p * mono_vec(0, j + 1, h, w) if i == 0 else 0)


def spec_vector(poly, h, w):
    return reduce(lambda acc, t: acc + int(t[1]) * mono_vec(t[0][0], t[0][1], h, w), poly.terms(),
                  np.zeros(family_slices(h, w)["dxneg"][1], dtype=np.int64))


def pseudo_grid(h, p, q, top_cap, fams, seed):
    """Integer arrays r in {0..p-1}, d in {0..q-1}, top row d_0 in {0..top_cap}, west column r_i0 = 0,
    leading digit d_00 >= 1, real boundary (bottom = Y^(W-1), east = 0), satisfying the chosen families of
    specialisations of  P = (qY-1) X R - (p-X) Y D + p Y D_0 - p X^H Y^W = 0.  HiGHS proposes; exact check."""
    w = len(digits_lsb(p ** h, q))
    sl = family_slices(h, w)
    rows = np.concatenate(tuple(map(lambda f: np.arange(sl[f][0], sl[f][1]), fams)))
    idx = tuple(itertools.product(range(h), range(w)))
    cols = (tuple(map(lambda ij: r_column(ij[0], ij[1], h, w, q), idx))
            + tuple(map(lambda ij: d_column(ij[0], ij[1], h, w, p), idx)))
    a_mat = np.stack(cols, axis=1)[rows].astype(float)
    rhs = (p * mono_vec(h, w, h, w))[rows].astype(float)
    lo = np.array(tuple(map(lambda ij: 0, idx)) + tuple(map(lambda ij: 1 if ij == (0, 0) else 0, idx)), float)
    hi = np.array(tuple(map(lambda ij: 0 if ij[1] == 0 else p - 1, idx))
                  + tuple(map(lambda ij: top_cap if ij[0] == 0 else q - 1, idx)), float)
    obj = np.random.default_rng(seed).integers(-3, 4, size=2 * len(idx)).astype(float)
    res = milp(c=obj, constraints=LinearConstraint(a_mat, rhs, rhs), integrality=np.ones(2 * len(idx)),
               bounds=Bounds(lo, hi), options={"time_limit": MILP_SECONDS})
    base = {"H": h, "W": w, "fams": fams, "status": res.status, "n_eq": len(rhs), "n_var": 2 * len(idx)}
    if res.x is None:
        return {**base, "found": False}
    sol = tuple(map(lambda v: int(round(v)), res.x))
    r_rows = tuple(map(lambda i: sol[i * w:(i + 1) * w], range(h)))
    d_rows = tuple(map(lambda i: sol[(h + i) * w:(h + i + 1) * w], range(h)))
    top = d_rows[0]
    bottom = (0,) * (w - 1) + (1,)
    assert all(map(lambda row: all(map(lambda v: 0 <= v < p, row)) and row[0] == 0, r_rows))
    assert all(map(lambda row: all(map(lambda v: 0 <= v < q, row)), d_rows))
    assert all(map(lambda v: 0 <= v <= top_cap, top)) and top[0] >= 1
    lhs, rhs_poly = stokes_sides(p, q, (0,) * h, top, bottom, (0,) * h, r_rows, d_rows)
    resid = spec_vector(lhs - rhs_poly, h, w)
    assert not resid[rows].any()
    return {**base, "found": True, "top": top, "top_val": from_lsb(tuple(reversed(top)), q),
            "genuine": (lhs - rhs_poly).is_zero}


STATUS = {0: "solved", 1: "TIME LIMIT (undecided)", 2: "INFEASIBLE per HiGHS", 3: "unbounded", 4: "other"}


def show_pseudo(r):
    msg = (f"pseudo-grid FOUND, exact check passed; top={''.join(map(str, r['top']))} (value {r['top_val']}), "
           f"genuine tiling: {r['genuine']}" if r["found"] else f"none: {STATUS[r['status']]}")
    print(f"    H={r['H']:>2} W={r['W']:>2} {'+'.join(r['fams']):<19} eqs={r['n_eq']:>3} vars={r['n_var']:>4}  {msg}")
    return r


def xneg_top_coefficient_law(c_grid):
    """Exact certificate for the X=-1 family: the Y^W coefficient of the X=-1 identity reads
    -(q)(rho + delta) = p ((-1)^H bottom_lsb - top_lsb) for the (2,3) grid (q = 3), i.e.
    lowest trit of n == (-1)^H * (n / 2^H) (mod 3)."""
    h, w = len(c_grid["left"]), len(c_grid["top"])
    alt = lambda rows: sum(map(lambda ir: (-1) ** ir[0] * ir[1][w - 1], enumerate(rows)))
    east_term = sum(map(lambda ia: (-1) ** (ia[0] + 1) * ia[1], enumerate(c_grid["right"])))
    return -3 * alt(c_grid["R"]) - 3 * alt(c_grid["D"]) == east_term + 2 * ((-1) ** h * c_grid["bottom"][w - 1]
                                                                             - c_grid["top"][w - 1])


def part_c():
    print("[c] decision.  (1) genuine-integer fakes: every specialisation of the identity holds on them "
          "exactly as on 2^H (part b);")
    print("    the specialised VALUES differ only through the boundary terms (east column / bottom row), "
          "i.e. through the datum n = 2^H itself.")
    print("    (2) impose the REAL boundary (west = east = 0, bottom = Y^(W-1)), digit ranges r in {0,1}, "
          "d in {0,1,2}, leading trit >= 1,")
    print("        top trits in {0,1} (count2 = 0), and a family of specialisations: m11 = (1,1) value, dX, dY, "
          "dXdY; xneg = whole X=-1 identity in Z[Y];")
    print("        yom = whole Y=omega identity in Z[omega][X]; dxneg = extra probe, d/dX at X=-1 (in Z[Y]).")
    plans = tuple(itertools.product(MILP_H, (("m11",), ("yom",), ("m11", "yom"), ("xneg",), ("m11", "xneg", "yom"))))
    runs = tuple(map(lambda hf: show_pseudo(pseudo_grid(hf[0], 2, 3, 1, hf[1], hf[0])), plans))
    gt8 = tuple(filter(lambda r: r["H"] > 8, runs))
    no_xneg = tuple(filter(lambda r: "xneg" not in r["fams"], gt8))
    xneg_odd = tuple(filter(lambda r: "xneg" in r["fams"] and r["H"] % 2 == 1, gt8))
    xneg_even = tuple(filter(lambda r: "xneg" in r["fams"] and r["H"] % 2 == 0, gt8))
    assert all(map(lambda r: r["found"] and not r["genuine"], no_xneg))
    assert all(map(lambda r: not r["found"], xneg_odd))
    assert all(map(lambda r: r["found"], filter(lambda r: r["H"] == 8, runs)))
    grids = tuple(map(lambda t: gen_grid(2, 3, (0,) * t[1], digits_msb(t[0], 3)),
                      tuple(map(lambda h: (2 ** h, h), range(1, 61)))
                      + tuple(map(lambda k: (repunit3(k), k // 2), range(2, 40)))))
    assert all(map(xneg_top_coefficient_law, grids))
    assert all(map(lambda h: digits_lsb(2 ** h, 3)[0] == (2 if h % 2 else 1), range(1, 201)))
    print("    EXACT certificate for xneg (no solver): the Y^W coefficient of the X=-1 identity is "
          "-3(rho+delta) = 2((-1)^H - top_lsb) under the real boundary,")
    print("    so top_lsb == (-1)^H (mod 3): for ODD H the lowest trit of 2^H is forced to be 2 (this is "
          "2 == -1 mod 3, i.e. level k=1 of part d; X=-1 is the point where 2 - X = 3).")
    print("    => the X=-1 specialisation WITH the real south boundary (n / 2^H = 1) is a genuine obstruction "
          "for odd H; it admits the true exceptions H = 0, 2, 8 (all even).")
    print(f"    even H > 8 with xneg: found {tuple(map(lambda r: (r['H'], '+'.join(r['fams'])), filter(lambda r: r['found'], xneg_even)))}; "
          f"not found {tuple(map(lambda r: (r['H'], '+'.join(r['fams']), STATUS[r['status']]), filter(lambda r: not r['found'], xneg_even)))}")
    print("    extra probe dxneg (first Taylor moment at X=-1; expected to see 2^H mod 9, survivors H mod 6 in {0,2}):")
    probe = tuple(map(lambda h: show_pseudo(pseudo_grid(h, 2, 3, 1, ("xneg", "dxneg"), h)), (8, 10, 12)))
    print("    (2,4) foil: 2^H in base 4 is a single digit 1 or 2 followed by zeros.")
    foil_reals = tuple(map(lambda h: case(f"2^{h} base 4", 2 ** h, h, 2, 4), range(0, 41)))
    assert all(map(lambda c: c["east0"] and c["bot1"], foil_reals))
    assert all(map(lambda h: max(digits_lsb(2 ** h, 4)) == 1 + h % 2, range(0, 41)))
    foil = tuple(map(lambda h: show_pseudo(pseudo_grid(h, 2, 4, 1, ("m11", "xneg", "yom"), h)), (9, 10, 11)))
    print("    in base 4 the analogue 'digits of 2^H in {0,1}' is TRUE for even H and FALSE for odd H (2^H = 2*4^k), "
          "yet {0,1}-top pseudo-grids exist for odd H too:")
    print("    at q = 4 the X=-1 point gives 4 == 1 (mod 3), no constraint on the low digit; the odd-H obstruction "
          "is specific to q = 3 == 0 (mod 2 - X).")
    return {"no_xneg_ok": len(no_xneg), "xneg_odd": xneg_odd, "xneg_even": xneg_even, "probe": probe, "foil": foil}


# ---------------------------------------------------------------- AST self-check

def verify_ast_clean(path):
    tree = ast.parse(pathlib.Path(path).read_text())
    banned = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    bad = tuple(filter(lambda node: isinstance(node, banned), ast.walk(tree)))
    assert not bad, bad
    print("AST self-check: zero for/while loops, zero comprehensions.")


def main():
    part_a()
    levels = part_d(12)
    part_b(levels)
    out = part_c()
    even_found = tuple(map(lambda r: r["H"], filter(lambda r: r["found"] and len(r["fams"]) == 3, out["xneg_even"])))
    print("CONCLUSION: prediction PARTLY held, PARTLY refuted.")
    print("  HELD: (1,1) moments (value, dX, dY, dXdY) and the Y=omega specialisation, separately and jointly, "
          f"admit {{0,1}}-top digit-range pseudo-grids with the real boundary for every tested H in {MILP_H[1:]}; "
          "and the identity itself holds verbatim for every n (fakes A/B).")
    print("  REFUTED for X=-1: with the real south boundary it forces top_lsb == (-1)^H (mod 3), which proves "
          "count2(2^H) >= 1 for all odd H (exact certificate above) - but nothing beyond 2^H mod 3:")
    print(f"  for even H the three families together still admit pseudo-grids (found for H in {even_found}, "
          "including H = 10 == 4 mod 6, which the mod-9 level of part d excludes).")
    print("  The information content of a specialisation is exactly the residue of 2 at that point "
          "(2 - X = 3 at X = -1); higher levels need 2^H mod 3^k (part d), not more moments at (1,1).")
    assert len(even_found) >= 1 and 10 in even_found
    verify_ast_clean(__file__)
    print("ERDOS_BASE3_STOKES_LAB_ALL_PASSED")


if __name__ == "__main__":
    main()
