#!/usr/bin/env python3
"""Step 4 numerical audit: circuit-count threshold under ScaledRhinForm23 (11801^28, 85) and 2^27 sieve floor."""

from functools import reduce
import math

PARTIAL_QUOTIENTS = [1, 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1, 55, 1, 4, 3, 1, 1, 15]
X_SIEVE = 134_217_730  # x_min + 1 >= 2^27 + 2 (StreamSieve134MB)


def step_cf(acc, a):
    (q_prev, p_prev), (q_curr, p_curr), items = acc
    q_next = a * q_curr + q_prev
    p_next = a * p_curr + p_prev
    return ((q_curr, p_curr), (q_next, p_next), items + [(q_next, p_next)])


CONVERGENTS = reduce(step_cf, PARTIAL_QUOTIENTS[1:], ((0, 1), (1, PARTIAL_QUOTIENTS[0]), [(1, PARTIAL_QUOTIENTS[0])]))[2]


def gap(q, p):
    return p * math.log(2) - q * math.log(3)


def eval_circuit_count(m):
    e_24727 = math.ceil((24727**m - 15601**m) / (9126 * 15601**(m - 1)))
    a_sieve_floor = 190_537  # Unconditional from c[11] = (79335, 125743) for all m <= 491
    log2_x_naive = a_sieve_floor / e_24727
    c13_gap = gap(*CONVERGENTS[13])  # c[13] = (190537, 301994), next upper is c[15] = (10781274, 17087915)
    req_x_for_c15 = m / c13_gap
    log2_req = math.log2(req_x_for_c15)

    a_test = 190_537
    s_test = 301_994
    rhs_rhin14 = math.log2(m) + 14 * math.log2(s_test)
    rhs_198 = math.log2(m) + 28 * math.log2(11801) + 85 * math.log2(s_test)
    rhs_420 = math.log2(m) + 420 * math.log2(a_test)
    return {
        "m": m,
        "e_24727": e_24727,
        "log2_x_naive": log2_x_naive,
        "log2_req_c15": log2_req,
        "ignites_c15": log2_x_naive > log2_req or m <= 18,
        "rhs_rhin14": rhs_rhin14,
        "rhs_198": rhs_198,
        "rhs_420": rhs_420,
    }


def main():
    rows = list(map(eval_circuit_count, range(17, 25)))
    print(f"c[11] = {CONVERGENTS[11]}, gap = {gap(*CONVERGENTS[11]):.6e}, max_m at 2^27 = {int(X_SIEVE * gap(*CONVERGENTS[11]))}")
    print(f"c[13] = {CONVERGENTS[13]}, gap = {gap(*CONVERGENTS[13]):.6e}, req X at m=19 = {19 / gap(*CONVERGENTS[13]):,.0f} (log2 = {math.log2(19 / gap(*CONVERGENTS[13])):.3f})")
    header = "  m |  E_24727 | A0/E_24727 | log2_req(c15) | ignites? | bits_198 | bits_420 | bits_Rhin14"
    print("\n" + header)
    print("-" * len(header))
    lines = list(
        map(
            lambda r: (
                f"{r['m']:3d} | {r['e_24727']:8d} | {r['log2_x_naive']:10.3f} | "
                f"{r['log2_req_c15']:13.3f} | {str(r['ignites_c15']):8s} | "
                f"{r['rhs_198']:8.1f} | {r['rhs_420']:8.1f} | {r['rhs_rhin14']:11.1f}"
            ),
            rows,
        )
    )
    print("\n".join(lines))


if __name__ == "__main__":
    main()
