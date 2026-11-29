#!/usr/bin/env python3
"""
Loop-free sync check between BARRIER_LEDGER.md and the Lean barrier registry (Phase 66, C4).

Checks:
  1. Ledger IDs B-01 .. B-N are contiguous with no duplicates.
  2. The registry (CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean) has exactly one line per ID.
  3. Each registry theorem is named in its ledger row and is declared in the Lean sources.

Run from the repository root:  python3 simulations/barriers/ledger_sync_check.py
"""

import ast
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
LEDGER = ROOT / "BARRIER_LEDGER.md"
REGISTRY = ROOT / "CollatzSynthesis" / "CollatzSynthesis" / "BarrierRegistry.lean"
SOURCE_DIRS = (ROOT / "CollatzLean", ROOT / "CollatzAnalytic" / "CollatzAnalytic",
               ROOT / "CollatzSynthesis" / "CollatzSynthesis")

ROW_RE = re.compile(r"^\| \*\*B-(\d+)\*\* \|(.*)$")
REG_RE = re.compile(r"^example := @([A-Za-z0-9_.']+) -- B-(\d+)\s*$")


def ledger_rows():
    matches = filter(None, map(ROW_RE.match, LEDGER.read_text().splitlines()))
    return tuple(map(lambda m: (int(m.group(1)), m.group(2)), matches))


def registry_rows():
    matches = filter(None, map(REG_RE.match, REGISTRY.read_text().splitlines()))
    return tuple(map(lambda m: (int(m.group(2)), m.group(1)), matches))


def declared(source_text, short_name):
    return re.search(r"^(theorem|lemma) " + re.escape(short_name) + r"\b", source_text, re.M) is not None


def all_sources():
    files = sum(map(lambda d: tuple(sorted(d.glob("*.lean"))), SOURCE_DIRS), ())
    return "\n".join(map(lambda f: f.read_text(), files))


def check_entry(ledger, sources, entry):
    ident, full_name = entry
    short = full_name.split(".")[-1]
    in_row = ("`" + short + "`") in ledger.get(ident, "")
    return (ident, short, in_row, declared(sources, short))


def ast_gate():
    tree = ast.parse(pathlib.Path(__file__).read_text())
    bad = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While, ast.ListComp,
                                                ast.SetComp, ast.DictComp, ast.GeneratorExp)),
                       ast.walk(tree)))
    assert not bad
    return "AST gate: no for/while/comprehension nodes"


def main():
    print(ast_gate())
    rows, reg = ledger_rows(), registry_rows()
    ids = tuple(map(lambda r: r[0], rows))
    reg_ids = tuple(map(lambda r: r[0], reg))
    expected = tuple(range(1, len(ids) + 1))
    print("ledger rows:", len(ids), " registry lines:", len(reg_ids))
    assert ids == expected, ("ledger IDs not contiguous", ids)
    assert reg_ids == expected, ("registry IDs do not match ledger", reg_ids)
    results = tuple(map(lambda e: check_entry(dict(rows), all_sources_cached(), e), reg))
    failures = tuple(filter(lambda r: not (r[2] and r[3]), results))
    print("\n".join(map(lambda r: "  MISMATCH B-%02d %s (named in row: %s, declared: %s)" % r, failures)))
    assert not failures
    print("LEDGER_SYNC_CHECK_ALL_PASSED (B-01 .. B-%02d)" % len(ids))


SOURCES = all_sources()


def all_sources_cached():
    return SOURCES


main()
sys.exit(0)
