"""Phase 73 lab (Track A2): health audit of the object `BiRadixCarrySystem`.

Static analysis of the Lean sources (no Lean is run).  The lab parses
`CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean` and `BiRadixState.lean`, expands
`structure BiRadixCarrySystem (X : N)` recursively through every sub-bundle structure (local or
found by `structure <Name>` in CollatzLean/, CollatzAnalytic/CollatzAnalytic/,
CollatzSynthesis/CollatzSynthesis/; `.lake/` is never read), and reports for each leaf field:

  * source   : the theorem behind `type_of% @Name`, or "inline" when the type is written out;
  * file     : the package/file declaring the source theorem (inline: the structure's file);
  * param    : parametric in the map.  Heuristic: the field text, or the source statement (header
               up to `:=`), mentions one of the general-map identifiers `genSyrStep`, `genSyrStepD`,
               `genSyrVal`, `genNum`, `OverflowLawsD`, `iterGenSyr`, `iterGenSyrD`,
               `IsPrimitiveCycleD`, `genValSumD`, `genDriftD`, or one of the enclosing structure's
               map parameters `q`, `dAbs`, `minus`;
  * witness  : a non-vacuity `example` exists.  T = an example in the declaring file or in
               BiRadixCarrySystem.lean names the source theorem; F = an example accesses the
               field by projection (a suffix of length >= 2 of its object path, or the full path);
               "-" = none;
  * consumers: number of library declarations (theorem/lemma/def/example/...) outside the
               declaring file that mention the source theorem by a suffix of its qualified name
               (not as a `.field` projection), comments and `#print axioms` lines removed,
               excluding BiRadixCarrySystem.lean (the object itself) and BarrierRegistry.lean.
               Inline fields: n/a;
  * used     : the field is reached by some consequence theorem in namespace
               `BiRadixCarrySystem` (through an `h.<path>` occurrence).

The regression invariants are asserted at the end.  Deterministic; loop-free; AST gate first.
"""
import ast
import pathlib
import re
import time
from functools import lru_cache, reduce
from itertools import chain

ROOT = pathlib.Path(__file__).resolve().parents[2]
PKG_DIRS = (ROOT / "CollatzLean", ROOT / "CollatzAnalytic" / "CollatzAnalytic",
            ROOT / "CollatzSynthesis" / "CollatzSynthesis")
OBJ = ROOT / "CollatzSynthesis" / "CollatzSynthesis" / "BiRadixCarrySystem.lean"
STATE = ROOT / "CollatzSynthesis" / "CollatzSynthesis" / "BiRadixState.lean"
REGISTRY_NAMES = ("BarrierRegistry.lean",)
PARAM_IDENTS = ("genSyrStep", "genSyrStepD", "genSyrVal", "genSyrValD", "genNum", "genNumD",
                "OverflowLawsD", "BiRadixCarrySystemAt", "iterGenSyr", "iterGenSyrD",
                "IsPrimitiveCycleD", "genValSumD", "genDriftD")
MAP_PARAMS = ("q", "dAbs", "minus")
PARAM_BUNDLES = ("overflow", "odd_shift", "audit", "parametric_audit")
DECL_RE = re.compile(r"(?m)^(?=(?:@\[[^\]\n]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
                     r"(?:theorem|lemma|def|abbrev|instance|example|structure|inductive)\b)")


@lru_cache(maxsize=None)
def strip_comments(text):
    no_block = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", no_block)


def load_sources():
    files = sorted(chain.from_iterable(map(lambda d: d.rglob("*.lean"), PKG_DIRS)))
    files = tuple(filter(lambda p: ".lake" not in p.parts, files))
    return dict(map(lambda p: (p, p.read_text(encoding="utf-8")), files))


def rel(p):
    return str(p.relative_to(ROOT))


def package_of(p):
    return rel(p).split("/")[0]


# ---------------------------------------------------------------- structures

def structure_index(src):
    def found(item):
        path, text = item
        return map(lambda m: (m.group(1), path), re.finditer(r"(?m)^structure\s+([\w'.]+)", text))
    pairs = chain.from_iterable(map(found, src.items()))
    return reduce(lambda acc, kv: acc if kv[0] in acc else {**acc, kv[0]: kv[1]}, pairs, {})


def structure_block(text, name):
    m = re.search(r"(?m)^structure\s+" + re.escape(name) + r"\b([^\n]*)\n", text)
    assert m, "structure %s not found" % name
    rest = text[m.end():]
    end = re.search(r"(?m)^\S", rest)
    body = rest[: end.start()] if end else rest
    params = tuple(chain.from_iterable(map(lambda b: b.split(),
                                           re.findall(r"\(([^:()]+):", m.group(1)))))
    return params, re.sub(r"/--.*?-/", "", body, flags=re.S)


def parse_fields(body):
    starts = tuple(re.finditer(r"(?m)^  ([A-Za-z_][\w']*)\s*:(?!=)", body))
    ends = tuple(map(lambda m: m.start(), starts[1:])) + (len(body),)
    return tuple(map(lambda se: (se[0].group(1), " ".join(body[se[0].end(): se[1]].split())),
                     zip(starts, ends)))


def expand(src, sidx, name, file_hint, path):
    path_file = file_hint if name in structure_index({file_hint: src[file_hint]}) else sidx.get(name)
    assert path_file is not None, "sub-bundle structure %s not found" % name
    params, body = structure_block(src[path_file], name)

    def leaf_or_bundle(field):
        fname, ftype = field
        head = re.fullmatch(r"([A-Z][\w'.]*)((?:\s+(?:\w+|\([^()]*\)))*)", ftype)
        if head and head.group(1) in sidx and "type_of%" not in ftype:
            return expand(src, sidx, head.group(1), path_file, path + (fname,))
        return ({"path": ".".join(path + (fname,)), "field": fname, "type": ftype,
                 "struct": name, "struct_file": path_file, "params": params},)
    return tuple(chain.from_iterable(map(leaf_or_bundle, parse_fields(body))))


# ---------------------------------------------------------------- theorems

def suffixes(qname):
    parts = qname.split(".")
    return tuple(map(lambda k: ".".join(parts[k:]), range(len(parts))))


def name_regex(qname):
    alts = "|".join(map(re.escape, suffixes(qname)))
    return re.compile(r"(?<![\w'.])(?:" + alts + r")(?![\w'])")


def resolve(src, qname):
    parts = qname.split(".")
    alts = "|".join(map(re.escape, suffixes(qname)))
    hdr = re.compile(r"(?m)^(?:@\[[^\]\n]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
                     r"(?:theorem|lemma|def|abbrev|instance)\s+(" + alts + r")(?![\w'.])")

    def cands(item):
        path, text = item
        return map(lambda m: (path, m, text), hdr.finditer(text))

    def score(c):
        path, m, text = c
        declared = m.group(1)
        missing = parts[: len(parts) - len(declared.split("."))]
        ns = " ".join(re.findall(r"(?m)^namespace\s+(\S+)", text)).replace(".", " ").split()
        return (len(declared.split(".")) + sum(map(lambda x: x in ns, missing)), rel(path))

    short = parts[-1]
    found = sorted(chain.from_iterable(map(cands, filter(lambda kv: short in kv[1], src.items()))),
                   key=lambda c: (-score(c)[0],
                                                                                 score(c)[1]))
    if not found:
        return None
    path, m, text = found[0]
    stmt_end = re.search(r":=|\swhere\b", text[m.end():])
    stmt = text[m.start(): m.end() + (stmt_end.start() if stmt_end else 400)]
    return {"file": path, "stmt": " ".join(stmt.split()), "homonyms": len(found)}


def is_parametric(leaf, stmt):
    text = leaf["type"] + " " + stmt
    by_ident = any(map(lambda w: re.search(r"(?<![\w'])" + w + r"(?![\w'])", text), PARAM_IDENTS))
    map_params = tuple(filter(lambda p: p in MAP_PARAMS, leaf["params"]))
    by_param = any(map(lambda w: re.search(r"(?<![\w'.])" + w + r"(?![\w'])", leaf["type"]),
                       map_params))
    return bool(by_ident or by_param)


def examples_of(text):
    chunks = DECL_RE.split(strip_comments(text))
    return tuple(filter(lambda c: c.startswith("example"), chunks))


def witness(src, leaf, source):
    pieces = leaf["path"].split(".")
    path_sufs = tuple(map(lambda k: ".".join(pieces[k:]),
                          filter(lambda k: len(pieces) - k >= min(2, len(pieces)),
                                 range(len(pieces)))))
    proj = re.compile(r"\.(?:" + "|".join(map(re.escape, path_sufs)) + r")(?![\w'])")
    files = tuple(sorted(set(filter(None, (OBJ, leaf["struct_file"],
                                           source["file"] if source else None)))))
    exs = tuple(chain.from_iterable(map(lambda f: examples_of(src[f]), files)))
    by_name = bool(source) and any(map(lambda e: name_regex(source["qname"]).search(e), exs))
    by_proj = any(map(lambda e: proj.search(e), exs))
    return "T" if by_name else ("F" if by_proj else "-")


@lru_cache(maxsize=None)
def decl_chunks(text):
    return tuple(DECL_RE.split(re.sub(r"(?m)^#print axioms[^\n]*", "", strip_comments(text)))[1:])


def consumers(src, source):
    rx = name_regex(source["qname"])
    short = source["qname"].split(".")[-1]
    others = filter(lambda kv: short in kv[1] and kv[0] != source["file"] and kv[0] != OBJ
                    and kv[0].name not in REGISTRY_NAMES, src.items())

    def count(kv):
        return len(tuple(filter(rx.search, decl_chunks(kv[1]))))
    return sum(map(count, others))


# ---------------------------------------------------------------- consequences

def consequences(obj_text):
    m = re.search(r"(?ms)^namespace BiRadixCarrySystem\s*\n(.*?)^end BiRadixCarrySystem", obj_text)
    assert m, "namespace BiRadixCarrySystem not found"
    chunks = tuple(filter(lambda c: re.match(r"(theorem|lemma|def)\s", c),
                          DECL_RE.split(strip_comments(m.group(1)))))
    return tuple(map(lambda c: (re.match(r"\w+\s+([\w'.]+)", c).group(1),
                                tuple(sorted(set(re.findall(r"(?<![\w'.])h\.([\w'.]*[\w'])", c))))),
                     chunks))


def used_by(leaf_path, cons):
    hit = lambda u: leaf_path == u or leaf_path.startswith(u + ".") or u.startswith(leaf_path + ".")
    return tuple(map(lambda c: c[0], filter(lambda c: any(map(hit, c[1])), cons)))


# ---------------------------------------------------------------- report

def build_rows(src, sidx):
    leaves = expand(src, sidx, "BiRadixCarrySystem", OBJ, ())
    cons = consequences(src[OBJ])

    def row(leaf):
        m = re.fullmatch(r"type_of%\s*@([\w'.]+)", leaf["type"])
        source = None
        if m:
            res = resolve(src, m.group(1))
            source = {"qname": m.group(1), **res} if res else {"qname": m.group(1), "file": None,
                                                               "stmt": "", "homonyms": 0}
        resolved = source is None or source["file"] is not None
        return {**leaf, "source": source, "resolved": resolved,
                "decl_file": (source["file"] if source else leaf["struct_file"]),
                "param": is_parametric(leaf, source["stmt"] if source else ""),
                "witness": witness(src, leaf, source if resolved else None),
                "consumers": consumers(src, source) if (source and resolved) else None,
                "used": used_by(leaf["path"], cons)}
    return tuple(map(row, leaves)), cons


def print_table(rows):
    fmt = "  %-44s %-62s %-44s %-5s %-3s %-5s %s"
    print(fmt % ("field path", "source theorem", "declaring file", "param", "wit", "cons", "used"))
    tuple(map(lambda r: print(fmt % (
        r["path"], (r["source"]["qname"] if r["source"] else "inline statement"),
        (rel(r["decl_file"]).split("/", 1)[0] + ":" + r["decl_file"].name) if r["decl_file"]
        else "UNRESOLVED",
        "yes" if r["param"] else "no", r["witness"],
        "n/a" if r["consumers"] is None else str(r["consumers"]),
        ",".join(r["used"]) or "-")), rows))


def ast_gate():
    tree = ast.parse(pathlib.Path(__file__).read_text())
    bad = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While, ast.ListComp,
                                                ast.SetComp, ast.DictComp, ast.GeneratorExp)),
                       ast.walk(tree)))
    assert not bad, bad
    return "AST gate: no for/while/comprehension nodes"


def main():
    t0 = time.perf_counter()
    print(ast_gate())
    print("PREDICTION: every field of BiRadixCarrySystem resolves to a declared source; the object "
          "has >= 1 consequence theorem, no sorry, no versioned object files; parametric fields "
          "lie only in the overflow / odd_shift / audit / parametric_audit bundles (H3).")
    src = load_sources()
    assert OBJ in src and STATE in src, "object or state file missing"
    state_text = src[STATE]
    assert re.search(r"(?m)^structure BiRadixState\b", state_text)
    assert re.search(r"(?m)^structure Coherent\b", state_text)
    sidx = structure_index(src)
    rows, cons = build_rows(src, sidx)
    print("files scanned: %d (.lake excluded)" % len(src))
    print("health table (%d leaf fields)" % len(rows))
    print_table(rows)
    print("consequence theorems (namespace BiRadixCarrySystem)")
    tuple(map(lambda c: print("  %-28s uses h.%s" % (c[0], ", h.".join(c[1]))), cons))

    n = len(rows)
    reexp = tuple(filter(lambda r: r["source"], rows))
    inline = tuple(filter(lambda r: not r["source"], rows))
    param = tuple(filter(lambda r: r["param"], rows))
    wit = tuple(filter(lambda r: r["witness"] != "-", rows))
    wit_t = tuple(filter(lambda r: r["witness"] == "T", rows))
    consumed = tuple(filter(lambda r: (r["consumers"] or 0) >= 1, reexp))
    used = tuple(filter(lambda r: r["used"], rows))
    unresolved = tuple(filter(lambda r: not r["resolved"], rows))
    ambiguous = tuple(filter(lambda r: r["source"] and r["source"]["homonyms"] > 1, rows))
    top = dict(map(lambda r: (r["path"].split(".")[0], 1), rows))
    print("summary")
    print("  top-level fields               : %d" % len(top))
    print("  leaf fields total              : %d" % n)
    print("  re-exports (type_of%%) / inline : %d / %d" % (len(reexp), len(inline)))
    print("  parametric in the map          : %d" % len(param))
    print("  with non-vacuity witness       : %d (by theorem name %d, by projection %d)"
          % (len(wit), len(wit_t), len(wit) - len(wit_t)))
    print("  re-exports consumed by >= 1    : %d of %d" % (len(consumed), len(reexp)))
    print("  fields used by a consequence   : %d" % len(used))
    print("  consequence theorems           : %d" % len(cons))
    print("  unresolved sources             : %s" % (", ".join(map(lambda r: r["path"], unresolved))
                                                     or "none"))
    print("  sources with homonym decls     : %s" % (", ".join(map(
        lambda r: "%s(%d)" % (r["source"]["qname"], r["source"]["homonyms"]), ambiguous)) or "none"))

    obj_code = strip_comments(src[OBJ])
    versioned = tuple(sorted(chain.from_iterable(map(
        lambda d: chain(d.rglob("BiRadixCarrySystemV*.lean"), d.rglob("CarryWangSystemV*.lean")),
        PKG_DIRS))))
    checks = (
        ("every re-exported source is declared in the sources", not unresolved),
        ("at least one consequence theorem", len(cons) >= 1),
        ("every consequence theorem uses at least one field", all(map(lambda c: c[1], cons))),
        ("BiRadixCarrySystem.lean contains no sorry", not re.search(r"\bsorry\b", obj_code)),
        ("BiRadixCarrySystem.lean contains no axiom/ofReduceBool",
         not re.search(r"(?m)^\s*axiom\b|ofReduceBool|native_decide", obj_code)),
        ("no versioned object files", not versioned),
        ("at least 15 top-level fields (none dropped since Phase 73)", len(top) >= 15),
        ("at least one parametric field", len(param) >= 1),
        ("parametric fields confined to overflow/odd_shift/audit/parametric_audit",
         all(map(lambda r: r["path"].split(".")[0] in PARAM_BUNDLES, param))),
        ("at least one leaf used by a consequence theorem", len(used) >= 1),
    )
    print("regression invariants")
    tuple(map(lambda c: print("  [%s] %s" % ("ok" if c[1] else "FAIL", c[0])), checks))
    ok = all(map(lambda c: c[1], checks))
    print("OUTCOME: %s; %d leaf fields (%d re-exports, %d inline), %d parametric, %d with witness, "
          "%d re-exports consumed, %d used by %d consequence theorems"
          % ("prediction confirmed" if ok else "PREDICTION FAILED", n, len(reexp), len(inline),
             len(param), len(wit), len(consumed), len(used), len(cons)))
    print("runtime: %.2f s" % (time.perf_counter() - t0))
    assert ok, tuple(filter(lambda c: not c[1], checks))
    print("BIRADIX_HEALTH_AUDIT_LAB_PASSED")


if __name__ == "__main__":
    main()
