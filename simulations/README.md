# Python Simulation & Certificate Suite (`simulations/`)

This directory houses the repository's standalone Python exploration, Farkas duality, regression-seed, and Lean 4 certificate-generation scripts, separated from prose research documents in [`../notes/`](../notes/README.md).

## Directory Structure

| Subdirectory | Role | Loop-Free AST Policy (`for` / comprehensions = `0`) |
| :--- | :--- | :--- |
| [`certificates/`](certificates) | Exact LP solvers, continued-fraction audit scripts & pure-kernel Lean 4 certificate emitters | Strictly loop-free (`AST_CLEAN`) |
| [`discovery/`](discovery) | Multi-foil regression labs (`3n - 1`, `5n + 1`, `-5/7`, density-1), HiGHS LP/Farkas barrier discovery & Carry–Wang (v1–v4) verification | Strictly loop-free (`AST_CLEAN`) |
| [`barriers/`](barriers) | Archived Phase 36–37 sequential falsification probes for candidate invariant ideas | Historical baseline scripts |

## Script Inventory

### `certificates/`
| Script | Purpose | Lean 4 Targets |
| :--- | :--- | :--- |
| [`krasikov_lagarias_lp_cert.py`](certificates/krasikov_lagarias_lp_cert.py) | Loop-free `Grid65` (`k = 12`) LP solver & exact integer quantizer | [`CollatzLean/KrasikovCertTree0.lean`](../CollatzLean/KrasikovCertTree0.lean), [`KrasikovCertTree1.lean`](../CollatzLean/KrasikovCertTree1.lean), [`KrasikovCertTree2.lean`](../CollatzLean/KrasikovCertTree2.lean) |
| [`hercher_chain_of_minima.py`](certificates/hercher_chain_of_minima.py) | Phase 51 certificate generator & validator for Hercher chain-of-minima / AllPairs cuts | [`CollatzLean/HercherAllPairsCert.lean`](../CollatzLean/HercherAllPairsCert.lean), [`ChainOfMinimaHercher.lean`](../CollatzLean/ChainOfMinimaHercher.lean) |
| [`check_cascade_m.py`](certificates/check_cascade_m.py) | Exact `m`-circuit cycle cascade & two-tier excursion calculator at `2^27` | [`CollatzLean/ExcursionCascade26.lean`](../CollatzLean/ExcursionCascade26.lean) |
| [`stream_sieve_268m_gen.py`](certificates/stream_sieve_268m_gen.py) | Deterministic generator for the `2^28` streaming sieve shards (`selfcheck` reproduces the `2^27` tree: 168,807 leaves; `emit OUT_DIR` writes the Lean files) | [`CollatzLean/StreamSieve268MA.lean`](../CollatzLean/StreamSieve268MA.lean) … `MF`, [`SieveFloor28.lean`](../CollatzLean/SieveFloor28.lean) |
| [`primitive_hercher_opt.py`](certificates/primitive_hercher_opt.py) | Required sieve floor `K_req(m)` for `m ≤ 111` under the cascade, pairwise repulsion and the `mod 2^20` minimum filter; calibration against the Lean records (about 8 s) | planning table only (not kernel-proved) |
| [`pairs28_lean_model.py`](certificates/pairs28_lean_model.py) | Faithful Lean-weights model of the two-rise cascade at floor `2^28`; calibrated on `m = 29` (`2^28`) and `m = 92` (`2^68`); recipe for `m ≤ 34` (about 24 s) | [`CollatzLean/ExcursionCascade28Pairs.lean`](../CollatzLean/ExcursionCascade28Pairs.lean) |
| [`step4_circuit_threshold_check.py`](certificates/step4_circuit_threshold_check.py) | Audit of Rhin exponent margin `2κ + j = 198` vs. the `2^27` sieve floor | [`CollatzAnalytic/CollatzAnalytic/UnconditionalCycles.lean`](../CollatzAnalytic/CollatzAnalytic/UnconditionalCycles.lean) |

### `discovery/`
| Script | Purpose | Lean 4 Targets |
| :--- | :--- | :--- |
| [`wall_climbing_lab.py`](discovery/wall_climbing_lab.py) | Phase 54–58 4-foil tester, killer-seed regression bank, phantom-loop triage & `popcount ≤ 6` tropical LP | [`TropicalTwoBodyControl.lean`](../CollatzLean/TropicalTwoBodyControl.lean), [`CyclicShiftHornerResultant.lean`](../CollatzAnalytic/CollatzAnalytic/CyclicShiftHornerResultant.lean) |
| [`eisenstein_wang_lab.py`](discovery/eisenstein_wang_lab.py) | Phase 59 `(2 - X)` Wang–Eisenstein discovery & v1 tropical certificate lab | [`WangEisensteinDeformation.lean`](../CollatzSynthesis/CollatzSynthesis/WangEisensteinDeformation.lean) |
| [`eisenstein_wang_v2_lab.py`](discovery/eisenstein_wang_v2_lab.py) | Phase 60 cross-fiber fuzzer, `popcount = 9` wall triage & Lax–Hankel lab | [`LaxHankelCycleOperator.lean`](../CollatzAnalytic/CollatzAnalytic/LaxHankelCycleOperator.lean), [`TropicalV2Control.lean`](../CollatzLean/TropicalV2Control.lean) |
| [`carry_wang_v3_lab.py`](discovery/carry_wang_v3_lab.py) | Phase 61 gap-partition synthesis (`popcount ≤ 10`), `B-23`/`B-24` Farkas & `S`-unit lab | [`WideTightGapPartition.lean`](../CollatzLean/WideTightGapPartition.lean), [`CarryWangSystemV3.lean`](../CollatzSynthesis/CollatzSynthesis/CarryWangSystemV3.lean) |
| [`six_objects_v4_lab.py`](discovery/six_objects_v4_lab.py) | Phase 62 2D `(p, q)` Stokes, Perron root, split-scale `S`-unit, `B-25`–`B-27` & 6-object verifier | [`CarryWangSystemV4.lean`](../CollatzSynthesis/CollatzSynthesis/CarryWangSystemV4.lean), [`EffectiveMultiTermSUnit.lean`](../CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean) |
| [`six_objects_v5_lab.py`](discovery/six_objects_v5_lab.py) | Phase 63 `W = 16` sieve (`91.14%`), `popcount ≤ 11` tree, signed Stokes, slack-free carry & moment, Perron sandwich, `B-28` multi-horizon rays, `ScalePeel` & `stepExact` | [`WindowShieldedSieve16.lean`](../CollatzLean/WindowShieldedSieve16.lean), [`TropicalV4Cert11.lean`](../CollatzLean/TropicalV4Cert11.lean), [`SignedBivariateCarryStokes.lean`](../CollatzSynthesis/CollatzSynthesis/SignedBivariateCarryStokes.lean), [`CarryWangSystemV5.lean`](../CollatzSynthesis/CollatzSynthesis/CarryWangSystemV5.lean) |
| [`six_objects_v6_lab.py`](discovery/six_objects_v6_lab.py) | Phase 64 overflow carry transfer, adaptive `W = 20` sieve (`93.95%`, `--emit-lean` writes `AdaptiveCarrySieve20Cert.lean`), second Hasse moment, `Φ₃` classification, joint `(2, 3)` foil separation, `2^28` cascade model, `B-29` whip & mod-3 ancestor filter (needs `sympy`) | [`CarryWangSystemV6.lean`](../CollatzSynthesis/CollatzSynthesis/CarryWangSystemV6.lean) |
| [`bidirectional_23_automaton_lab.py`](discovery/bidirectional_23_automaton_lab.py) | Phase 65 Wall 3: mod-`3^t` overflow output lock on 2,904 survivors, exact surjectivity onto odd targets coprime to 3 (`B-31`), backward ancestor classes mod `3^k` (about 80 s) |
| [`galois_resultant_lab.py`](discovery/galois_resultant_lab.py) | Phase 65 Wall 2: exact resultants `Res((X+1)^A - X^S, W)` versus `D ∣ wordC` (`B-30`; needs `sympy`) |
| [`erdos_base3_stokes_lab.py`](discovery/erdos_base3_stokes_lab.py) | Phase 65 Wall 1: `2^H` versus `{0,1}`-trit fakes under `(1,1)` moments, `X = -1`, `Y = ω`; pseudo-grid search (HiGHS, exact re-verification); `3^k`-adic survivor table (`B-32`; 10+ minutes) |
| [`few_low_hills_sunit_lab.py`](discovery/few_low_hills_sunit_lab.py) | Phase 65 A5: `⟨2, 3⟩`-orbit of `wordC mod D` for low-hill + giant-hill words; `ScalePeel` completeness (`B-33`; about 1 s) |
| [`overflow_size_bridge_lab.py`](discovery/overflow_size_bridge_lab.py) | Phase 66 D2: envelope-bounded hand-off valuation, output classes mod `3^t`, completeness of the `e`-labelled residue graph, ghost-shadowing closed walks above `2^28` (`B-34`; about 6 s) |
| [`sign_lock_cluster_gap_lab.py`](discovery/sign_lock_cluster_gap_lab.py) | Phase 66 D3: per-term size bounds of the sign-locked circuit equation; positive rational solutions for every word (about 1 s) |

### `barriers/`
| Script | Purpose | Write-Up & Lean Validation |
| :--- | :--- | :--- |
| [`test_five_ideas.py`](barriers/test_five_ideas.py) | Generation-1 falsification probes for candidate invariant ideas `1–5` | [`notes/EXPERIMENTAL_RESULTS_FIVE_IDEAS.md`](../notes/EXPERIMENTAL_RESULTS_FIVE_IDEAS.md), [`Stage6ExperimentalValidation.lean`](../CollatzSynthesis/CollatzSynthesis/Stage6ExperimentalValidation.lean) |
| [`test_gen2_ideas.py`](barriers/test_gen2_ideas.py) | Generation-2 falsification probes for candidate invariant ideas `6–9` | [`notes/EXPERIMENTAL_RESULTS_GEN2_IDEAS.md`](../notes/EXPERIMENTAL_RESULTS_GEN2_IDEAS.md), [`Stage7Gen2Validation.lean`](../CollatzSynthesis/CollatzSynthesis/Stage7Gen2Validation.lean) |

## Verification Gate

Run any active script and verify zero `for` / comprehension AST nodes from the repository root:

```zsh
python3 simulations/discovery/six_objects_v4_lab.py && python3 -c '
import ast, pathlib
tree = ast.parse(pathlib.Path("simulations/discovery/six_objects_v4_lab.py").read_text())
banned = (ast.For, ast.AsyncFor, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
hits = [type(n).__name__ for n in ast.walk(tree) if isinstance(n, banned)]
assert not hits, hits
print("AST_CLEAN")
'
```

<!-- APAF Bioinformatics | README.md | Approved | 2026-11-29 -->
