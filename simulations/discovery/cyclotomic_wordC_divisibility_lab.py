"""Phase 67 Track 3 lab: cyclotomic factors of D = 2^S - 3^A against the cycle numerator wordC.

For gcd(S, A) = d > 1, S = d S', A = d A', X = 2^S', Y = 3^A':
    D = prod_{k | d} Phi_k(X, Y)   (homogeneous cyclotomic values).
Question: do PRIMITIVE weight-A words with 3^A < 2^S satisfy Phi_d | wordC (while D does not)?

Engines (exact; numpy uint64 residues are bounded below 2^63 and every hit is re-verified in int):
  * full table of all 2^S words modulo P (S <= FULL_CAP),
  * meet in the middle on the append identity wordC = q^a2 c(lo) + 2^h1 c(hi) (larger S).
Loop-free: map / filter / reduce / itertools / numpy only; AST gate at the end.
Run: python simulations/discovery/cyclotomic_wordC_divisibility_lab.py [--deep]
"""
import ast
import pathlib
import sys
from functools import reduce
from itertools import chain, repeat

import numpy as np

U = np.uint64
CHUNK = {2: 12, 3: 7, 5: 5}
FULL_CAP = 20
DEEP = "--deep" in sys.argv


def word_c(pos, q=3):
    a = len(pos)
    return sum(map(lambda j, p: q ** (a - 1 - j) << p, range(a), pos))


def mask_pos(m, S):
    return tuple(filter(lambda i: m >> i & 1, range(S)))


def pos_mask(pos):
    return sum(map(lambda p: 1 << p, pos))


def is_primitive(m, S):
    full = (1 << S) - 1
    return not any(map(lambda p: S % p == 0 and ((m >> p) | (m << (S - p))) & full == m,
                       range(1, S)))


def phi(k, X, Y):
    return {1: X - Y, 2: X + Y, 3: X * X + X * Y + Y * Y, 4: X * X + Y * Y,
            5: X ** 4 + X ** 3 * Y + X * X * Y * Y + X * Y ** 3 + Y ** 4}[k]


def divisors(d):
    return tuple(filter(lambda k: d % k == 0, range(1, d + 1)))


def half_table(h, P, q):
    # index = bitmask of a length-h word; values (wordC mod P, weight); wordC_succ recursion
    assert 0 < P < 2 ** 50
    step = lambda cw, t: (
        np.concatenate((cw[0], (U(q) * cw[0] + U(pow(2, t, P))) % U(P))),
        np.concatenate((cw[1], cw[1] + np.uint8(1))))
    return reduce(step, range(h), (np.zeros(1, dtype=U), np.zeros(1, dtype=np.uint8)))


def mul_pow_mod(arr, base, e, P):
    k = CHUNK[base]
    factors = chain(repeat(base ** k, e // k), (base ** (e % k),))
    return reduce(lambda acc, f: (acc * U(f % P)) % U(P), factors, arr)


def verified(hits, S, A, P, q):
    assert all(map(lambda m: word_c(mask_pos(m, S), q) % P == 0 and m.bit_count() == A, hits))
    return tuple(filter(lambda m: is_primitive(m, S), hits))


def full_hits(S, A, P, q):
    C, W = half_table(S, P, q)
    return verified(tuple(map(int, np.nonzero((W == A) & (C == 0))[0])), S, A, P, q)


def mitm_hits(S, A, P, q):
    h1 = S // 2
    h2 = S - h1
    C1, W1 = half_table(h1, P, q)
    C2, W2 = half_table(h2, P, q)
    K2 = mul_pow_mod(C2, 2, h1, P)

    def per_weight(a2):
        i1 = np.nonzero(W1 == A - a2)[0]
        i2 = np.nonzero(W2 == a2)[0]
        k1 = (U(P) - mul_pow_mod(C1[i1], q, a2, P)) % U(P)
        k2 = K2[i2]
        order = np.argsort(k2, kind="stable")
        ks = k2[order]
        lo = np.searchsorted(ks, k1, "left")
        hi = np.searchsorted(ks, k1, "right")
        nz = np.nonzero(hi > lo)[0]
        return chain.from_iterable(map(
            lambda j: map(lambda r: int(i1[j]) | (int(i2[order[r]]) << h1),
                          range(int(lo[j]), int(hi[j]))), nz))

    cands = tuple(chain.from_iterable(map(per_weight, range(max(0, A - h1), min(h2, A) + 1))))
    return verified(cands, S, A, P, q)


def hits(S, A, P, q=3):
    return (None if P == 1 else full_hits(S, A, P, q) if S <= FULL_CAP
            else mitm_hits(S, A, P, q))


def identity_checks():
    # (1) append identity, all words of length <= 9, all cut points
    def app_ok(S, m, S1):
        pos = mask_pos(m, S)
        lo = tuple(filter(lambda p: p < S1, pos))
        hi = tuple(map(lambda p: p - S1, filter(lambda p: p >= S1, pos)))
        return word_c(pos) == 3 ** len(hi) * word_c(lo) + 2 ** S1 * word_c(hi)

    n1 = sum(map(lambda S: sum(map(lambda m: sum(map(lambda S1: int(app_ok(S, m, S1)) or 1 // 0,
                                                     range(S + 1))),
                                   range(2 ** S))), range(1, 10)))

    # (2) d = 2 with equal half weights, all S' <= 6
    def d2_ok(Sp, m):
        mu = m & ((1 << Sp) - 1)
        mv = m >> Sp
        Ap = mv.bit_count()
        cu = word_c(mask_pos(mu, Sp))
        cv = word_c(mask_pos(mv, Sp))
        c = word_c(mask_pos(m, 2 * Sp))
        P2 = 2 ** Sp + 3 ** Ap
        P1 = 2 ** Sp - 3 ** Ap
        ok2 = (c % P2 == 0) == ((cu - cv) % P2 == 0)
        ok1 = P1 <= 0 or (c % P1 == 0) == ((cu + cv) % P1 == 0)
        return mu.bit_count() != Ap or (ok1 and ok2)

    n2 = sum(map(lambda Sp: sum(map(lambda m: int(d2_ok(Sp, m)) or 1 // 0, range(4 ** Sp))),
                 range(1, 7)))
    return "identities: append (1) on %d (word, cut) cases; d = 2 equivalences (2) on %d words" % (
        n1, n2)


def scan_row(d, Sp, Ap, q=3):
    X = 2 ** Sp
    Y = q ** Ap
    assert Y < X  # sign condition: every reported witness has 2^S' > q^A'
    S = d * Sp
    A = d * Ap
    D = X ** d - Y ** d
    ks = divisors(d) if S <= FULL_CAP else (d,)
    assert S > FULL_CAP or reduce(lambda a, b: a * b, map(lambda k: phi(k, X, Y), ks)) == D
    per_k = tuple(map(lambda k: hits(S, A, phi(k, X, Y), q), ks))
    full = hits(S, A, D, q)
    top = per_k[-1]
    fmt = lambda h: "all" if h is None else str(len(h))
    first = "-" if not top else str(mask_pos(min(top), S))
    line = "  d=%d S'=%2d A'=%2d (S=%2d, A=%2d) Phi_d=%-14d %s | D:%s | first: %s" % (
        d, Sp, Ap, S, A, phi(d, X, Y),
        " ".join(map(lambda k, h: "Phi_%d:%s" % (k, fmt(h)), ks, per_k)), fmt(full), first)
    return (d, S, len(top), 0 if full is None else len(full), line)


def shapes(d, cap, q=3):
    return chain.from_iterable(map(
        lambda Sp: map(lambda Ap: (d, Sp, Ap),
                       filter(lambda Ap: q ** Ap < 2 ** Sp, range(1, Sp))),
        range(2, cap // d + 1)))


def scan(caps):
    rows = tuple(map(lambda t: scan_row(*t),
                     chain.from_iterable(map(lambda dc: shapes(*dc), caps.items()))))
    print("\n".join(map(lambda r: r[4], filter(lambda r: r[2] or r[1] <= FULL_CAP, rows))))
    summary = dict(map(lambda d: (d, (
        sum(map(lambda r: r[2], filter(lambda r: r[0] == d, rows))),
        sum(map(lambda r: r[3], filter(lambda r: r[0] == d, rows))),
        min(map(lambda r: r[1], filter(lambda r: r[0] == d and r[2], rows)), default=None))),
        caps))
    return summary


def minus_word(x0, S):
    # parity word of the 3n - 1 shortcut orbit of x0
    step = lambda st, _: ((3 * st[0] - 1) // 2 if st[0] % 2 else st[0] // 2,
                          st[1] + (st[0] % 2,))
    return reduce(step, range(S), (x0, ()))


def plus5_word(x0, S):
    step = lambda st, _: ((5 * st[0] + 1) // 2 if st[0] % 2 else st[0] // 2,
                          st[1] + (st[0] % 2,))
    return reduce(step, range(S), (x0, ()))


def foil_minus():
    # 3n - 1 cycles live in the reversed-sign region 3^A > 2^S
    def chk(x0, S):
        x1, bits = minus_word(x0, S)
        pos = tuple(filter(lambda i: bits[i], range(S)))
        A = len(pos)
        assert x1 == x0 and 3 ** A > 2 ** S and word_c(pos) == x0 * (3 ** A - 2 ** S)
        return (x0, S, A, 3 ** A - 2 ** S, word_c(pos))

    cyc = tuple(map(lambda t: chk(*t), ((5, 3), (17, 11))))

    def rev_row(Sp, Ap):
        S = 2 * Sp
        A = 2 * Ap
        return (len(full_hits(S, A, 2 ** Sp + 3 ** Ap, 3)),
                len(full_hits(S, A, 9 ** Ap - 4 ** Sp, 3)))

    rev = tuple(map(lambda t: rev_row(*t), chain.from_iterable(map(
        lambda Sp: map(lambda Ap: (Sp, Ap),
                       filter(lambda Ap: 3 ** Ap > 2 ** Sp + 1, range(1, Sp + 1))),
        range(2, 10)))))
    return ("foil 3n-1: cycles (x0, S, A, |D|, wordC) = %s have |D| | wordC with 3^A > 2^S;\n"
            "  reversed-sign d = 2 shapes S' <= 9: %d primitive words with Phi_2 | wordC, "
            "%d with |D| | wordC (all excluded from the table by the sign assert)" % (
                cyc, sum(map(lambda r: r[0], rev)), sum(map(lambda r: r[1], rev))))


def foil_five():
    x1, bits = plus5_word(13, 7)
    pos = tuple(filter(lambda i: bits[i], range(7)))
    assert x1 == 13 and len(pos) == 3 and word_c(pos, 5) == 13 * (2 ** 7 - 5 ** 3)
    rows = tuple(map(lambda t: scan_row(*t, q=5), shapes(2, 20, q=5)))
    wit = tuple(filter(lambda r: r[2], rows))
    return ("foil 5n+1: cycle through 13 has (S, A) = (7, 3), D = 3, wordC_5 = 39;\n"
            "  (2,5) analogue, d = 2, S <= 20: %d primitive words with (2^S' + 5^A') | wordC_5, "
            "%d with full D\n%s" % (sum(map(lambda r: r[2], rows)), sum(map(lambda r: r[3], rows)),
                                    "\n".join(map(lambda r: r[4], wit[:2]))))


def family():
    # blocks of length 7, weight 3: c(P) = c(R) + X + Y, c(Q) = c(R) + X - Y
    Pb, Qb, Rb = (1, 5, 6), (2, 3, 6), (0, 1, 3)
    X, Y = 2 ** 7, 3 ** 3
    assert (word_c(Pb), word_c(Qb), word_c(Rb)) == (178, 124, 23)
    assert word_c(Pb) == word_c(Rb) + X + Y and word_c(Qb) == word_c(Rb) + X - Y
    shift = lambda blk, i: tuple(map(lambda p: p + 7 * i, blk))

    def chk(n):
        u = Pb + tuple(chain.from_iterable(map(lambda i: shift(Qb, i), range(1, n))))
        v = tuple(chain.from_iterable(map(lambda i: shift(Rb, i), range(n))))
        w = u + shift(v, n)
        S, A = 14 * n, 6 * n
        c = word_c(w)
        assert len(w) == A and 3 ** A < 2 ** S and is_primitive(pos_mask(w), S)
        assert word_c(u) - word_c(v) == X ** n + Y ** n
        assert c % (X ** n + Y ** n) == 0
        assert c % (X ** n - Y ** n) != 0 and c % (2 ** S - 3 ** A) != 0
        assert (X - Y) * word_c(v) == word_c(Rb) * (X ** n - Y ** n)
        return n

    ns = tuple(map(chk, range(1, 13)))
    return ("family W_n = (P Q^(n-1))(R^n), S = 14n, A = 6n, n = 1..%d: primitive, 3^A < 2^S, "
            "(2^(7n) + 3^(3n)) | wordC, (2^(7n) - 3^(3n)) does not, D does not" % ns[-1])


def ast_gate():
    tree = ast.parse(pathlib.Path(__file__).read_text())
    bad = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While, ast.ListComp,
                                                ast.SetComp, ast.DictComp, ast.GeneratorExp)),
                       ast.walk(tree)))
    assert not bad
    return "AST gate: no for/while/comprehension nodes"


def main():
    print(ast_gate())
    print(identity_checks())
    print("scan (primitive weight-A words, sign 3^A' < 2^S'; rows above S = %d list hits only):"
          % FULL_CAP)
    caps = {2: 30, 3: 30, 4: 28, 5: 50 if DEEP else 45}
    summary = scan(caps)
    print("summary d: (cap S, #primitive Phi_d | wordC, #primitive D | wordC, smallest S):")
    print("\n".join(map(lambda d: "  d=%d: cap %d, %d, %d, %s" % ((d, caps[d]) + summary[d]),
                        caps)))
    print(foil_minus())
    print(foil_five())
    print(family())
    assert all(map(lambda d: summary[d][1] == 0, caps))
    confirmed = tuple(filter(lambda d: summary[d][0] > 0, caps))
    opposite = tuple(filter(lambda d: summary[d][0] == 0, caps))
    print("prediction: primitive words with Phi_d | wordC exist for each d, none with D | wordC")
    print("outcome: no primitive word has D | wordC in range (as predicted)")
    print("outcome: prediction CONFIRMED for d in %s (thin data for d = 3: no witness below "
          "S = 24)" % (confirmed,))
    print("outcome: prediction NOT CONFIRMED for d in %s: no primitive word with Phi_d | wordC "
          "in the scanned range; open, neither a barrier nor an obstruction is claimed"
          % (opposite,))
    print("CYCLOTOMIC_WORDC_DIVISIBILITY_LAB_DONE")


main()
