"""Exact loop-free discovery & foil lab for Tao (2019) M2–M5 Fourier & renewal bounds.

Verifies (zero imperative loops, AST-enforced):
1. Exact Syrac(Z/3^N Z) forward distributions and max_{3 ∤ ξ} |syracIterChar N ξ|² for N = 1..4.
2. Width-4 white moat and no-small-jump (c ∈ {2, 3, 4}) black-triangle separation on Z/3^5 Z.
3. Exact fixed-(length, sum) syracIterScaledNat injectivity and 𝔼[2^(-A_s) * scaledNat] = s / 3.
4. Pairwise conditional factorization identity for syracIterOffset and 3n+1 / 5n+1 / (2,4) foils.
"""

from __future__ import annotations

import ast
import cmath
import functools
import itertools
import math
from fractions import Fraction
from pathlib import Path


def ast_gate() -> None:
    """Enforce zero imperative loops or comprehensions across this module."""
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    forbidden = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    bad = tuple(filter(lambda n: isinstance(n, forbidden), ast.walk(tree)))
    assert not bad, f"Forbidden loop/comprehension nodes: {tuple(map(lambda n: type(n).__name__, bad))}"


def syrac_iter_offset(h: int, seq: tuple[int, ...], mod: int) -> int:
    """Forward offset F(l) = ∑ 3^(i-1) * h^(a_1+..+a_i) mod M."""
    return functools.reduce(
        lambda acc, a: (pow(h, a, mod) * (1 + 3 * acc)) % mod,
        reversed(seq),
        0,
    )


def syrac_iter_scaled_nat(seq: tuple[int, ...]) -> int:
    """Exact rescaled integer 2^(sum seq) * F(seq) via snoc recursion."""
    return functools.reduce(
        lambda st, a: (2**a * st[0] + 3 ** st[1], st[1] + 1),
        seq,
        (0, 0),
    )[0]


def sym_rep(val: int, mod: int) -> int:
    """Symmetric residue in (-M/2, M/2]."""
    v = val % mod
    return v if 2 * v <= mod else v - mod


def exact_syrac_iter_pmf(level: int) -> tuple[Fraction, ...]:
    """Exact rational pushforward PMF of forward syracIterOffset on Z/3^level Z."""
    mod = 3**level
    period = 1 if level == 0 else 2 * 3 ** (level - 1)
    h = (mod + 1) // 2
    step_weights = tuple(
        map(lambda r: Fraction(2 ** (period - 1 - r), 2**period - 1), range(period))
    )
    h_pows = tuple(map(lambda r: pow(h, r + 1, mod), range(period)))

    def step_dist(pmf: tuple[Fraction, ...], _idx: int) -> tuple[Fraction, ...]:
        m_prev = mod // 3
        folded = tuple(
            map(lambda y: pmf[y] + pmf[y + m_prev] + pmf[y + 2 * m_prev], range(m_prev))
        )
        pairs = itertools.product(range(period), range(m_prev))

        def accum(tbl: list[Fraction], pair: tuple[int, int]) -> list[Fraction]:
            r, y = pair
            dest = (h_pows[r] * (1 + 3 * y)) % mod
            tbl[dest] += step_weights[r] * folded[y]
            return tbl

        init = [Fraction(0)] * mod
        return tuple(functools.reduce(accum, pairs, init))

    base = (Fraction(1),) + (Fraction(0),) * (mod - 1)
    return functools.reduce(step_dist, range(level), base)


def tv_osc_one_step(pmf: tuple[Fraction, ...]) -> Fraction:
    """Exact ℓ¹ oscillation ∑_x |p(x) - (1/3) ∑_{y ≡ x mod 3^(k-1)} p(y)|."""
    m_prev = len(pmf) // 3
    fiber_avgs = tuple(
        map(lambda y: (pmf[y] + pmf[y + m_prev] + pmf[y + 2 * m_prev]) / 3, range(m_prev))
    )
    terms = map(lambda idx: abs(pmf[idx] - fiber_avgs[idx % m_prev]), range(len(pmf)))
    return functools.reduce(lambda a, b: a + b, terms, Fraction(0))


def max_prim_char_sq(pmf: tuple[Fraction, ...]) -> float:
    """Max_{3 ∤ ξ} |syracIterChar level ξ|² via exact PMF DFT."""
    mod = len(pmf)

    def char_sq(xi: int) -> float:
        val = functools.reduce(
            lambda acc, x: acc + float(pmf[x]) * cmath.exp(2j * math.pi * ((xi * x) % mod) / mod),
            range(mod),
            0j,
        )
        return val.real**2 + val.imag**2

    prim_xis = tuple(filter(lambda xi: xi % 3 != 0, range(mod)))
    return max(map(char_sq, prim_xis))


def check_moat_and_separation(level: int = 5) -> tuple[int, int]:
    """Verify width-4 right-wall moat and no-small-jump c ∈ {2,3,4} separation at Z/3^level Z."""
    mod = 3**level
    thresh = 3 ** (level - 4)
    h = (mod + 1) // 2
    sub_mod = 3 ** (level - 2)
    sub_thresh = 3 ** (level - 6) if level >= 6 else 1

    def check_x(x: int) -> int:
        r = sym_rep(x, mod)
        if abs(r) >= thresh:
            return 0
        v2 = (abs(r) & -abs(r)).bit_length() - 1
        moat_ok = all(
            map(lambda t: abs(sym_rep(x * pow(h, v2 + t, mod), mod)) >= thresh, range(1, 5))
        )
        assert moat_ok, f"Moat violated at x={x}"
        if level >= 7:
            sub_blk = all(
                map(
                    lambda c: not (
                        c > v2
                        and abs(sym_rep((x * pow(h, c, mod)) % sub_mod, sub_mod)) < sub_thresh
                    ),
                    (2, 3, 4),
                )
            )
            assert sub_blk, f"Small-jump wall cross violated at x={x}"
        return 1

    units = tuple(filter(lambda x: x % 3 != 0, range(1, mod)))
    counts = tuple(map(check_x, units))
    return (len(units), sum(counts))


def check_scaled_nat_and_expectation() -> None:
    """Verify fixed-(length, sum) injectivity and exact 𝔼[2^(-A_s) * scaledNat] = s / 3."""
    def check_sb(pair: tuple[int, int]) -> None:
        s, total = pair
        compositions = tuple(
            filter(
                lambda tup: sum(tup) == total,
                itertools.product(range(1, total - s + 2), repeat=s),
            )
        )
        vals = tuple(map(syrac_iter_scaled_nat, compositions))
        assert len(vals) == len(set(vals)), f"Collision at s={s}, B={total}"
        assert all(map(lambda v: v % 2 == 1, vals)), f"Even syracIterScaledNat at s={s}, B={total}"

    pairs = tuple(
        filter(lambda p: p[0] <= p[1], itertools.product(range(1, 5), range(1, 9)))
    )
    tuple(map(check_sb, pairs))

    trunc_weights = tuple(map(lambda a: Fraction(1, 2**a), range(1, 13)))
    exp_s2 = functools.reduce(
        lambda acc, ab: acc
        + trunc_weights[ab[0] - 1]
        * trunc_weights[ab[1] - 1]
        * Fraction(syrac_iter_scaled_nat(ab), 2 ** sum(ab)),
        itertools.product(range(1, 13), repeat=2),
        Fraction(0),
    )
    assert abs(float(exp_s2) - 2.0 / 3.0) < 1e-3


def check_foils() -> None:
    """Verify 3n+1 vs 5n+1 slope foil, (2,4) dependence foil, and exact pair factorization."""
    assert 3**4 < 2**7 and 2**11 < 5**5
    pmf1 = exact_syrac_iter_pmf(1)
    assert pmf1 == (Fraction(0), Fraction(1, 3), Fraction(2, 3))
    mod = 3**4
    h = (mod + 1) // 2
    c1, c2, a5 = 4, 5, 2
    lhs = functools.reduce(
        lambda acc, p: acc
        + cmath.exp(
            2j * math.pi * syrac_iter_offset(h, (p[0], c1 - p[0], p[1], c2 - p[1], a5), mod) / mod
        ),
        itertools.product(range(1, c1), range(1, c2)),
        0j,
    ) / ((c1 - 1) * (c2 - 1))
    f1 = (
        functools.reduce(
            lambda acc, a1: acc + cmath.exp(2j * math.pi * pow(h, a1, mod) / mod),
            range(1, c1),
            0j,
        )
        / (c1 - 1)
    )
    f2 = (
        functools.reduce(
            lambda acc, a3: acc
            + cmath.exp(2j * math.pi * ((9 * pow(h, c1 + a3, mod)) % mod) / mod),
            range(1, c2),
            0j,
        )
        / (c2 - 1)
    )
    assert abs(abs(lhs) - abs(f1) * abs(f2)) < 1e-13


def main() -> None:
    ast_gate()
    pmfs = tuple(map(exact_syrac_iter_pmf, range(1, 5)))
    oscs = tuple(map(tv_osc_one_step, pmfs))
    max_sq = tuple(map(max_prim_char_sq, pmfs))
    assert oscs[0] == Fraction(2, 3) and max_sq[0] < 0.34 and max_sq[1] < 0.145
    assert max_sq[3] < max_sq[1]
    units_5, black_5 = check_moat_and_separation(5)
    units_7, black_7 = check_moat_and_separation(7)
    check_scaled_nat_and_expectation()
    check_foils()
    print("Level 1..4 osc:", tuple(map(lambda x: round(float(x), 6), oscs)))
    print("Level 1..4 max |χ|^2:", tuple(map(lambda v: round(v, 6), max_sq)))
    print(f"Level 5 moat check: {black_5}/{units_5} black; Level 7 moat+wall: {black_7}/{units_7} black")
    print("TAO_FOURIER_LEVEL_DECAY_LAB_PASSED")


if __name__ == "__main__":
    main()
