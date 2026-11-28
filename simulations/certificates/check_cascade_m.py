#!/usr/bin/env python3
"""
Loop-free exact m-circuit Collatz cycle barrier calculator at x_min > 2^27.
Tests upper convergents and multiples/semiconvergents of log_2(3) via:
  1. Single-threshold 2^K excursion count bound (K in [28..45]).
  2. Two-tier (K1=28, K2=35) excursion bound matching Lean ExcursionCascade26.
"""

from decimal import Decimal, getcontext
from functools import reduce

getcontext().prec = 90

LN2 = Decimal(2).ln()
LN3 = Decimal(3).ln()
GAMMA = LN3 / LN2
X0 = 1 << 27


def continued_fraction_convergents(alpha: Decimal, n_terms: int = 26):
    """Returns list of (idx, a_n, p_n=S, q_n=A, Lambda = S*ln2 - A*ln3)."""
    def step(state, idx):
        convs, x, p2, p1, q2, q1 = state
        a = int(x)
        p = a * p1 + p2
        q = a * q1 + q2
        lam = Decimal(p) * LN2 - Decimal(q) * LN3
        rem = x - Decimal(a)
        nxt_x = Decimal(1) / rem if rem != 0 else Decimal(0)
        return (convs + [(idx, a, p, q, lam)], nxt_x, p1, p, q1, q)

    return reduce(step, range(n_terms), ([], alpha, 0, 1, 1, 0))[0]


def max_a_and_weight_below(K: int, X_floor: int = X0):
    """Max odd-run length and normalized surplus weight with x + 1 < 2^K and x > X_floor."""
    def item(a):
        step = 1 << a
        min_cof = (X_floor + 2 + step - 1) // step
        odd_cof = min_cof if (min_cof % 2 == 1) else (min_cof + 1)
        xmin_a = odd_cof * step - 1
        return (a, (1.0 - (2.0 / 3.0) ** a) / xmin_a) if xmin_a + 1 < (1 << K) else None

    valid = list(filter(None, map(item, range(1, K))))
    return (max(map(lambda t: t[0], valid)), max(map(lambda t: t[1], valid))) if valid else (0, 0.0)


def int_staircase_from_K(K: int):
    """Exact integer excursion staircase starting from x + 1 <= 2^K - 1."""
    a0, w_low = max_a_and_weight_below(K, X0)
    U0 = (1 << K) - 1
    U1 = (pow(3, a0) * U0 + (1 << a0)) >> (a0 + 1) if a0 > 0 else 1

    def next_U(U):
        am = U.bit_length() - 1
        return (am, (pow(3, am) * U + (1 << am)) >> (am + 1))

    steps17 = reduce(lambda acc, _: acc + [next_U(acc[-1][1])], range(17), [(a0, U1)])
    a17 = list(map(lambda t: t[0], steps17[1:]))
    E_last = steps17[-1][1].bit_length()
    a_tail = reduce(lambda acc, _: acc + [(485 * acc[-1] + 126) // 306], range(25), [E_last])[1:]
    return (K, a0, w_low, a17 + a_tail)


def eval_single_K(m: int, A: int, ke):
    """Single-threshold 2^K excursion upper bound on sum (1 - (2/3)^a_i)/x_i."""
    K, a0, w_low, a_high = ke
    feas = list(filter(lambda s: (m - s) * a0 + sum(a_high[:s]) >= A, range(min(m, len(a_high)))))
    if feas:
        s = feas[0]
        return (m - s) * Decimal(str(w_low)) + Decimal(s) / Decimal((1 << K) - 1)
    L_req = Decimal(A) * (GAMMA - 1) / (GAMMA ** m - 1)
    L_eff = max(Decimal(K), L_req)
    return Decimal(0) if L_eff > 500 else Decimal(m) / ((Decimal(2) ** L_eff) - 1)


def eval_two_tier_28_35(m: int, A: int, ke28, ke35):
    """Two-tier (K1=28, K2=35) upper bound matching Lean ExcursionCascade26."""
    w0 = Decimal(str(ke28[2]))
    w1 = Decimal(1) / Decimal((1 << 28) - 1)
    w2 = Decimal(1) / Decimal((1 << 35) - 1)

    def triples(n0):
        return list(map(lambda n1: (n0, n1, m - n0 - n1), range(m - n0 + 1)))

    all_t = reduce(lambda a, b: a + b, map(triples, range(m + 1)), [])

    def ok_val(t):
        n0, n1, n2 = t
        if n0 >= 1 and n1 + n2 < len(ke28[3]) and n0 * 26 + sum(ke28[3][:n1 + n2]) < A:
            return None
        if n0 + n1 >= 1 and n2 < len(ke35[3]) and (n0 + n1) * 34 + sum(ke35[3][:n2]) < A:
            return None
        if n0 == 0 and n1 == 0:
            L_req = Decimal(A) * (GAMMA - 1) / (GAMMA ** m - 1)
            L_eff = max(Decimal(35), L_req)
            return Decimal(0) if L_eff > 500 else Decimal(m) / ((Decimal(2) ** L_eff) - 1)
        return n0 * w0 + n1 * w1 + n2 * w2

    vals = list(filter(lambda v: v is not None, map(ok_val, all_t)))
    return max(vals) if vals else Decimal(0)


def main():
    convs = continued_fraction_convergents(GAMMA, 26)
    print("=== Upper Convergents of log_2(3) ===")
    print("\n".join(map(
        lambda c: f"c[{c[0]:2d}]: A={c[3]:>14,d}, S={c[2]:>14,d}, a_{{n+1}}={convs[c[0]+1][1] if c[0]+1<len(convs) else 0:>3d}, Lambda={float(c[4]):.6e}",
        filter(lambda c: c[4] > 0 and c[3] >= 5, convs),
    )))

    def cand_for_idx(idx):
        _, _an, S, A, lam = convs[idx]
        if idx == 0 or idx + 1 >= len(convs):
            return []
        next_a = convs[idx + 1][1]
        res1 = list(map(lambda k: (f"{k}*c[{idx}]", k * S, k * A, k * lam), range(1, min(next_a + 2, 10)))) if (lam > 0 and A >= 306) else []
        lam_prev = convs[idx - 1][4]
        S_prev, A_prev = convs[idx - 1][2], convs[idx - 1][3]

        def semi(j):
            Sj, Aj = j * S + S_prev, j * A + A_prev
            lj = Decimal(Sj) * LN2 - Decimal(Aj) * LN3
            return (f"{j}*c[{idx}]+c[{idx-1}]", Sj, Aj, lj) if lj > 0 else None

        res2 = list(filter(None, map(semi, range(1, next_a)))) if (lam < 0 and lam_prev > 0 and A >= 306) else []
        return res1 + res2

    candidates = reduce(lambda a, b: a + b, map(cand_for_idx, range(len(convs))), [])
    tables_K = list(map(int_staircase_from_K, range(28, 46)))
    ke28, ke35 = tables_K[0], tables_K[7]

    def format_row(m):
        def check_cand(c):
            name, _S, A, lam = c
            best_s = min(map(lambda ke: (eval_single_K(m, A, ke) / lam, ke[0]), tables_K), key=lambda x: x[0])
            r2 = eval_two_tier_28_35(m, A, ke28, ke35) / lam
            return (best_s[0], name, A, best_s[1], r2)

        evaluated = list(map(check_cand, candidates))
        ws = max(evaluated, key=lambda x: x[0])
        w2 = max(evaluated, key=lambda x: x[4])
        status = "PASS (both)" if ws[0] < 1 else ("PASS (two-tier)" if w2[4] < 1 else "FAIL")
        return f"m={m:2d} | {ws[1]:>9} (A={ws[2]:>11,}) | K={ws[3]:2d} | Single-K/Lam={float(ws[0]):.6f} | TwoTier(28,35)/Lam={float(w2[4]):.6f} ({w2[1]}) | {status}"

    print("\n=== Single-K vs TwoTier(28,35) across m = 18..30 ===")
    print("\n".join(map(format_row, range(18, 31))))


if __name__ == "__main__":
    main()
