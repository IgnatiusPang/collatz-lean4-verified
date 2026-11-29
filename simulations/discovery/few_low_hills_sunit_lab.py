#!/usr/bin/env python3
"""
Loop-free exact lab for Phase 65 Track A5: "one low hill + giant hills" and the ScalePeel cascade.

Question: does an arbitrary-depth ScalePeel chain (r + c*D = 2^a * r' or 3^b * r', D = 2^S - 3^A)
reduce the cycle numerator wordC of a low-hill + giant-hill word to a shorter few-term equation?

Prediction: no. Peeling only moves inside the <2, 3>-orbit of the class of wordC mod D, and plain
reduction mod D is already a peel, so "a nonzero residual below D exists" is the same statement as
D does not divide wordC.  Lean: CollatzSynthesis/ScalePeelCompletenessBarrier.lean (B-33).

Run from the repository root:  python3 simulations/discovery/few_low_hills_sunit_lab.py
"""

import ast
from functools import reduce
from itertools import product, accumulate
import pathlib
import sys

sys.setrecursionlimit(100000)


def word_c(bits, q=3):
    suffix = tuple(accumulate(reversed(bits)))[::-1] + (0,)
    return sum(map(lambda k: bits[k] * q ** suffix[k + 1] * 2 ** k, range(len(bits))))


def disc(bits, q=3):
    return 2 ** len(bits) - q ** sum(bits)


def orbit(r, D, q=3):
    def grow(seen, frontier):
        nxt = set(map(lambda x: 2 * x % D, frontier)) | set(map(lambda x: q * x % D, frontier))
        new = nxt - seen
        return seen if not new else grow(seen | new, new)
    start = {r % D}
    return grow(start, start)


def centred_min(orb, D):
    return min(map(lambda x: min(x, D - x), orb))


def hills(runs):
    """runs = ((gap, ones), ...): gap zeros then a run of ones, LSB first."""
    return reduce(lambda acc, ga: acc + (0,) * ga[0] + (1,) * ga[1], runs, ())


def pad(bits, S):
    return bits + (0,) * (S - len(bits))


def check_word(bits):
    D, C = disc(bits), word_c(bits)
    orb = orbit(C, D)
    small = C % D
    return (D, C, len(orb), centred_min(orb, D), (0 in orb) == (C % D == 0),
            (small != 0) == (C % D != 0), small in orb)


def exhaustive(S):
    words = tuple(filter(lambda b: 1 <= sum(b) and disc(b) > 1, product((0, 1), repeat=S)))
    res = tuple(map(check_word, words))
    assert all(map(lambda r: r[4] and r[5] and r[6], res))
    divisible = sum(map(lambda r: r[1] % r[0] == 0, res))
    return (S, len(words), divisible)


def family_row(g):
    """One low hill (single 1 at bit 0) followed by two giant hills of length g."""
    bits = hills(((0, 1), (2, g), (3, g)))
    A = sum(bits)
    S = next(filter(lambda s: 2 ** s > 3 ** A, range(len(bits), 4 * len(bits))))
    w = pad(bits, S)
    D, C = disc(w), word_c(w)
    orb = orbit(C, D) if D < 300000 else None
    return (g, S, A, D, C % D != 0,
            None if orb is None else len(orb),
            None if orb is None else centred_min(orb, D))


def lean_witness():
    w = tuple(map(lambda k: int(k in (0, 3, 6, 8, 9, 10, 11, 12, 13, 15)), range(16)))
    D, C = disc(w), word_c(w)
    assert (D, C) == (6487, 755627)
    orb = orbit(C, D)
    chain = (755627, 187285, 30133, 3941)
    assert 755627 - D == 4 * 187285 and 187285 - D == 6 * 30133 and 30133 - D == 6 * 3941
    assert all(map(lambda r: r % D in orb, chain))
    assert C % D in orb and C % D != 0
    return (D, C, C % D, len(orb), centred_min(orb, D))


def foils():
    # 3n+1 trivial cycle 1 -> 2 -> 1: word (1, 0), D = 1 | wordC: orbit is {0}, peel finds nothing.
    triv = (1, 0)
    assert word_c(triv) % disc(triv) == 0
    # 3n-1 cycle through 5 (5 -> 7 -> 10 -> 5): n * (3^A - 2^S) = wordC with 3^2 - 2^3 = 1, wordC = 5.
    neg = (1, 1, 0)
    assert word_c(neg) == 5 and -disc(neg) == 1 and word_c(neg) % (-disc(neg)) == 0
    # Ghost -5/7: two odd steps, one halving in total (S = 1, A = 2): D = 2 - 9 = -7, wordC = 5.
    ghost_c, ghost_d = 3 + 2, 2 - 9
    assert ghost_c % abs(ghost_d) != 0          # non-integer cycle: residue nonzero, correctly excluded
    # 5n+1 cycle through 13: A = 3, S = 7, D = 3, wordC_5 = 39 divisible: peel finds nothing.
    five = (1, 1, 1, 0, 0, 0, 0)
    assert disc(five, 5) == 3 and word_c(five, 5) == 39 and 13 * 3 == 39
    assert 0 in orbit(word_c(five, 5), disc(five, 5), 5)
    return "foils: real cycles (3n+1 trivial, 3n-1 at 5, 5n+1 at 13) give residue 0; ghost -5/7 nonzero"


def ast_gate():
    tree = ast.parse(pathlib.Path(__file__).read_text())
    bad = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While, ast.ListComp,
                                                ast.SetComp, ast.DictComp, ast.GeneratorExp)),
                       ast.walk(tree)))
    assert not bad
    return "AST gate: no for/while/comprehension nodes"


def main():
    print(ast_gate())
    print(foils())
    print("exhaustive (S, words with D > 1, words with D | wordC):")
    print("\n".join(map(lambda S: "  " + str(exhaustive(S)), range(2, 11))))
    print("Lean witness w_cascade5 (D, wordC, wordC % D, orbit size, min centred residual):")
    print("  " + str(lean_witness()))
    print("low hill + two giant hills (g, S, A, D, D !| wordC, orbit size, min centred residual):")
    print("\n".join(map(lambda g: "  " + str(family_row(g)), range(1, 9))))
    print("FEW_LOW_HILLS_SUNIT_LAB_ALL_PASSED")


main()
