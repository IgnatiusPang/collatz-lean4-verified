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
| [`lcm_base_291_cert.py`](certificates/lcm_base_291_cert.py) | Phase 69A: exact check of `lcm(1..n)·100^n ≤ 291^n` for all `n ≤ 212940` (maximum of `lcm^(1/n)` at `n = 113`), and generator of the 181-segment depth chain (`--emit-lean`) | [`LcmBase291Cert.lean`](../CollatzAnalytic/CollatzAnalytic/LcmBase291Cert.lean) (`lcmUpTo_le_291_pow_of_le`), [`LcmBoundChebyshev.lean`](../CollatzAnalytic/CollatzAnalytic/LcmBoundChebyshev.lean) (`lcmUpTo_le_291_div_100_pow_tight`) |
| [`primitive_hercher_opt.py`](certificates/primitive_hercher_opt.py) | Required sieve floor `K_req(m)` for `m ≤ 111` under the cascade, pairwise repulsion and the `mod 2^20` minimum filter; calibration against the Lean records (about 8 s) | planning table only (not kernel-proved) |
| [`pairs28_lean_model.py`](certificates/pairs28_lean_model.py) | Faithful Lean-weights model of the two-rise cascade at floor `2^28`; calibrated on `m = 29` (`2^28`) and `m = 92` (`2^68`); recipe for `m ≤ 34` (about 24 s) | [`CollatzLean/ExcursionCascade28Pairs.lean`](../CollatzLean/ExcursionCascade28Pairs.lean) |
| [`step4_circuit_threshold_check.py`](certificates/step4_circuit_threshold_check.py) | Audit of Rhin exponent margin `2κ + j = 198` vs. the `2^27` sieve floor | [`CollatzAnalytic/CollatzAnalytic/UnconditionalCycles.lean`](../CollatzAnalytic/CollatzAnalytic/UnconditionalCycles.lean) |

### `discovery/`
| Script | Purpose | Lean 4 Targets |
| :--- | :--- | :--- |
| [`wall_climbing_lab.py`](discovery/wall_climbing_lab.py) | Phase 54–58 4-foil tester, killer-seed regression bank, phantom-loop triage & `popcount ≤ 6` tropical LP | [`TropicalTwoBodyControl.lean`](../CollatzLean/TropicalTwoBodyControl.lean), [`CyclicShiftHornerResultant.lean`](../CollatzAnalytic/CollatzAnalytic/CyclicShiftHornerResultant.lean) |
| [`eisenstein_wang_lab.py`](discovery/eisenstein_wang_lab.py) | Phase 59 `(2 - X)` Wang–Eisenstein discovery & v1 tropical certificate lab | [`WangEisensteinDeformation.lean`](../CollatzSynthesis/CollatzSynthesis/WangEisensteinDeformation.lean) |
| [`eisenstein_wang_v2_lab.py`](discovery/eisenstein_wang_v2_lab.py) | Phase 60 cross-fiber fuzzer, `popcount = 9` wall triage & Lax–Hankel lab | [`LaxHankelCycleOperator.lean`](../CollatzAnalytic/CollatzAnalytic/LaxHankelCycleOperator.lean), [`TropicalV2Control.lean`](../CollatzLean/TropicalV2Control.lean) |
| [`carry_wang_v3_lab.py`](discovery/carry_wang_v3_lab.py) | Phase 61 gap-partition synthesis (`popcount ≤ 10`), `B-23`/`B-24` Farkas & `S`-unit lab | [`WideTightGapPartition.lean`](../CollatzLean/WideTightGapPartition.lean), [`CarryWangSystemV3.lean`](../CollatzSynthesis/CollatzSynthesis/BiRadixBinaryFibre.lean) |
| [`six_objects_v4_lab.py`](discovery/six_objects_v4_lab.py) | Phase 62 2D `(p, q)` Stokes, Perron root, split-scale `S`-unit, `B-25`–`B-27` & 6-object verifier | [`CarryWangSystemV4.lean`](../CollatzSynthesis/CollatzSynthesis/BiRadixState.lean), [`EffectiveMultiTermSUnit.lean`](../CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean) |
| [`six_objects_v5_lab.py`](discovery/six_objects_v5_lab.py) | Phase 63 `W = 16` sieve (`91.14%`), `popcount ≤ 11` tree, signed Stokes, slack-free carry & moment, Perron sandwich, `B-28` multi-horizon rays, `ScalePeel` & `stepExact` | [`WindowShieldedSieve16.lean`](../CollatzLean/WindowShieldedSieve16.lean), [`TropicalV4Cert11.lean`](../CollatzLean/TropicalV4Cert11.lean), [`SignedBivariateCarryStokes.lean`](../CollatzSynthesis/CollatzSynthesis/SignedBivariateCarryStokes.lean), [`CarryWangSystemV5.lean`](../CollatzSynthesis/CollatzSynthesis/BiRadixRound2Laws.lean) |
| [`six_objects_v6_lab.py`](discovery/six_objects_v6_lab.py) | Phase 64 overflow carry transfer, adaptive `W = 20` sieve (`93.95%`, `--emit-lean` writes `AdaptiveCarrySieve20Cert.lean`), second Hasse moment, `Φ₃` classification, joint `(2, 3)` foil separation, `2^28` cascade model, `B-29` whip & mod-3 ancestor filter (needs `sympy`) | [`CarryWangSystemV6.lean`](../CollatzSynthesis/CollatzSynthesis/BiRadixBridges.lean) |
| [`bidirectional_23_automaton_lab.py`](discovery/bidirectional_23_automaton_lab.py) | Phase 65 Wall 3: mod-`3^t` overflow output lock on 2,904 survivors, exact surjectivity onto odd targets coprime to 3 (`B-31`), backward ancestor classes mod `3^k` (about 80 s) |
| [`galois_resultant_lab.py`](discovery/galois_resultant_lab.py) | Phase 65 Wall 2: exact resultants `Res((X+1)^A - X^S, W)` versus `D ∣ wordC` (`B-30`; needs `sympy`) |
| [`erdos_base3_stokes_lab.py`](discovery/erdos_base3_stokes_lab.py) | Phase 65 Wall 1: `2^H` versus `{0,1}`-trit fakes under `(1,1)` moments, `X = -1`, `Y = ω`; pseudo-grid search (HiGHS, exact re-verification); `3^k`-adic survivor table (`B-32`; 10+ minutes) |
| [`few_low_hills_sunit_lab.py`](discovery/few_low_hills_sunit_lab.py) | Phase 65 A5: `⟨2, 3⟩`-orbit of `wordC mod D` for low-hill + giant-hill words; `ScalePeel` completeness (`B-33`; about 1 s) |
| [`overflow_size_bridge_lab.py`](discovery/overflow_size_bridge_lab.py) | Phase 66 D2: envelope-bounded hand-off valuation, output classes mod `3^t`, completeness of the `e`-labelled residue graph, ghost-shadowing closed walks above `2^28` (`B-34`; about 6 s) |
| [`sign_lock_cluster_gap_lab.py`](discovery/sign_lock_cluster_gap_lab.py) | Phase 66 D3: per-term size bounds of the sign-locked circuit equation; positive rational solutions for every word (about 1 s) |
| [`pillai_stewart_kappa14_lab.py`](discovery/pillai_stewart_kappa14_lab.py) | Phase 67 Track 4 (Walls 4–5): closed-form Pillai bound from `κ = 14`, sparse `2^a + 2^b = 3^c + d` gap, `(2, 4)` foil (about 1 s) |
| [`uniform_m_spread_lab.py`](discovery/uniform_m_spread_lab.py) | Phase 67 Track 1: spread `x_max / x_min` of every rational cycle with `S ≤ 14`; threshold 3 and the `3n - 1` foil `{5, 7, 10}` (under 1 s) |
| [`poly_cone_ghost_pole_lab.py`](discovery/poly_cone_ghost_pole_lab.py) | Phase 67 Track 2: sign of the carry quotient `C` in `F·B + M·W = (2 - X)·C` over 32,115 `(word, B)` pairs (`B-35`) |
| [`cyclotomic_wordC_divisibility_lab.py`](discovery/cyclotomic_wordC_divisibility_lab.py) | Phase 67 Track 3: primitive words with `Φ_d ∣ wordC` for `d = 2..5`, uniform `d = 2` family (`B-36`; about 17 s) |
| [`cyclotomic_phi5_deep_search_lab.py`](discovery/cyclotomic_phi5_deep_search_lab.py) | Phase 68, Track 3 follow-up: complete weight-chunked meet-in-the-middle search for primitive words with `Φ_5 ∣ wordC`, all coprime shapes `S ≤ 50` (default, about 10 s) and `S = 55, 60` (`--deep`, about 8 min, 10 GB). Two primitive orbits, at `(55, 25)` and `(55, 30)`; `D ∣ wordC` never |
| [`sturmian_discrepancy_spread_lab.py`](discovery/sturmian_discrepancy_spread_lab.py) | Phase 68 Track 5: spread versus discrepancy and swap distance for `S ≤ 20`, phase-slip family approaching spread 3 (about 23 s) |
| [`small_order_prime_power_wordC_lab.py`](discovery/small_order_prime_power_wordC_lab.py) | Phase 68 Track 6: `M ∣ D` with `M ∣ wordC` over 15 moduli to `S ≤ 100`, concatenation closure (`B-37`; about 1 s) |
| [`bounded_ones_runs_cycle_lab.py`](discovery/bounded_ones_runs_cycle_lab.py) | Phase 68 Track 7: confinement time inside `onesRuns ≤ K` for `K = 1, 2, 3`, odd `n < 2^22` (about 3 s) |
| [`bounded_ones_runs_k3_lab.py`](discovery/bounded_ones_runs_k3_lab.py) | Phase 74 Track 1: 1-step (`C_step1 = 3`, `75/243` classes) and full (`C_full = 9`) confinement analysis for `onesRuns ≤ 3`, `79` small fallers (`≤ 4109`), `k_max = 5` infinite exit (`max tau_3 = 18` sporadic), and 5-foil verification (`3n - 1` `17`, `5n + 1` `13, 17`, `3n + 13` `211`, `-5/7`, density-0; under 3 s) | [`BoundedOnesRunsThree.lean`](../CollatzAnalytic/CollatzAnalytic/BoundedOnesRunsThree.lean) |
| [`discrepancy2_integrality_lab.py`](discovery/discrepancy2_integrality_lab.py) | Phase 74 Track 2: upgraded all-`S` `(k, D₀)` unconditional closure table under `m ≤ 34` + `tightKSwapCutoff` (`k ≤ 9`: `(1,41), (2,18), (3,11), (4,7), (5,4), (6,3), (7,1), (8,0), (9,0)`), exhaustive `S ≤ 16` discrepancy-`2` scan, and `c'^r ++ c^(m-r)` unbounded-swap families (about 3 s) | [`TightUnifiedKSwapClosure.lean`](../CollatzAnalytic/CollatzAnalytic/TightUnifiedKSwapClosure.lean) |
| [`phi5_thinning_mechanism_lab.py`](discovery/phi5_thinning_mechanism_lab.py) | Phase 74 Track 3: explains the Phase 72 `Φ_5 ∣ wordC` deficit (`121` vs. `448`) via dynamical `T_q` (`n_min ≤ n_cap`, `A/S` drift vs. `0.50–0.61` attractor) — vanishes at critical slope (`13` vs. `10.06` at `(18, 11)`), not a Collatz obstruction (about 5 s) | Phase 74 Track 3 (diagnostic closed) |
| [`envelope_walk_repetition_lab.py`](discovery/envelope_walk_repetition_lab.py) | Phase 74 Track 4: exact envelope repetition cap (`r_max = 204` at `W = 16, r₀ = 27, R = 16`, verified at `205` reps `> 2^28`) alongside 2-walk alternating cycles `(e = 3, 4)` inside `R = 2..4` (`spread = 1.9731`, `L = 2..8`, `n₀ > 2^28`; about 1 s) | [`OverflowWalkRepetitionBarrier.lean`](../CollatzSynthesis/CollatzSynthesis/OverflowWalkRepetitionBarrier.lean) (`B-43`) |
| [`kappa_scaling_meta_barrier_lab.py`](discovery/kappa_scaling_meta_barrier_lab.py) | Phase 68 Track 8: ceiling `m_max(X₀, κ)` of the plain size chain and balanced near-critical ghosts above the floor (`B-40`; about 90 s) |
| [`senge_straus_22_lab.py`](discovery/senge_straus_22_lab.py) | Walls research, Wall 5: all `n` with `popcount ≤ 2` and base-3 digit sum `≤ 2` (exponents to 400) |
| [`erdos_mod3k_even_H_lab.py`](discovery/erdos_mod3k_even_H_lab.py) | Walls research, Wall 1: surviving `{0,1}`-trit classes of `2^H mod 3^k`, `k ≤ 12` (`B-38`) |
| [`mahler_z_number_window_lab.py`](discovery/mahler_z_number_window_lab.py) | Walls research, Wall 6: finite-horizon survivors of `{(3/2)^k ξ} < 1/2`, residue classes of `⌊ξ⌋` (`B-39`; about 18 s) |
| [`mahler_2adic_itinerary_lab.py`](discovery/mahler_2adic_itinerary_lab.py) | Phase 70: exact itinerary law of `⌊(3/2)^k ξ⌋` under the horizon condition, surviving classes mod `2^W` (count against `fib(W+2)` and `(3/2)^W`), forbidden parity words, bounded-range horizon on `[1, 64)`, `5/2` foil. Lean: `MahlerTwoAdicItinerary.lean`, barrier `B-41` |
| [`mahler_32_count_lab.py`](discovery/mahler_32_count_lab.py) | Phase 71: cap tree for the surviving parity words of Mahler's window; conservation `Σ caps = (1/2)(3/2)^W`, `N_W = F_0 + … + F_W`, bound `N_W ≤ 3(3/2)^W − 2` to `W = 22`, cross-check against exact intervals, `5/2` foil (under 1 s) |
| [`phi5_deficit_distribution_lab.py`](discovery/phi5_deficit_distribution_lab.py) | Phase 72: why only 2 primitive `Φ_5 ∣ wordC` orbits for `S ≤ 60` against 12.1 predicted. `wordC mod p` is uniform for small primes `p ∣ Φ_5`, yet the zero class of the full modulus is thinned (121 orbits against 448 for `S = 65..90`; `d = 2` shows the same, milder). Measured, not explained (about 19 s) |
| [`tight_constant_audit_lab.py`](discovery/tight_constant_audit_lab.py) | Phase 72: before/after thresholds for every consumer of the `κ = 14` constant (`11801^22890` against `15·10^55`); confirms `m ≤ 34` does not depend on it (about 2 s) |
| [`biradix_health_audit_lab.py`](discovery/biradix_health_audit_lab.py) | Phase 73 Track A: static health audit of `BiRadixCarrySystem` (every leaf field's source, witness, consumers, map-parametricity, use by consequence theorems) with regression asserts: no versioned object files, no `sorry`, every source declared (under 1 s) |
| [`biradix_tilt_carrier_lab.py`](discovery/biradix_tilt_carrier_lab.py) | Phase 73 Track B: tilt–untilt carrier around real cycles, ghosts (`5/7`, `19/5`), `3n − 1`, `5n + 1`, `3n + 13`; tilt-defect cycle sum integral exactly when `D ∣ wordC`, finite support adds only `D > 0`, conserved combinations are the two Stokes laws and `ΣbitLen = 0`; verdict `B-42` (about 1 s) |
| [`overflow_drop_shield_w20_lab.py`](discovery/overflow_drop_shield_w20_lab.py) | Walls research, Wall 3: the 4,403 of 31,731 unshielded `W = 20` residues that drop at the overflow step for every upper block; `--emit-lean` regenerates the certificate shards (about 3 s) |
| [`affine_odd_d_cycles_lab.py`](discovery/affine_odd_d_cycles_lab.py) | Walls research, Wall 7: cycles of `3n + d` for small odd `d` and their correspondence with rational `3n + 1` cycles of denominator `d` (about 2 s) |
| [`tao_fourier_level_decay_lab.py`](discovery/tao_fourier_level_decay_lab.py) | Tao (2019) `M2–M5`: loop-free exact Rational/complex verification of `Syrac(ℤ/3^Nℤ)` distributions, `max_{3 ∤ ξ} |χ|²`, width-4 white moat & no-small-jump triangle separation, `𝔼[2^{-A_s} scaledNat] = s/3`, and `3n+1`/`5n+1`/`(2,4)` foils (under 2 s) | [`SyracuseAllLevelFourierDecay.lean`](../CollatzAnalytic/CollatzAnalytic/SyracuseAllLevelFourierDecay.lean), [`TaoTriangleRenewal.lean`](../CollatzAnalytic/CollatzAnalytic/TaoTriangleRenewal.lean) |
| [`brox_few_descents_kappa14_lab.py`](discovery/brox_few_descents_kappa14_lab.py) | Phase 81 (`[brox2000]`, `[merle-ootf2026]`): loop-free exact check of Brox's `κ = 14` cycle cutoff `(oddPart C).card < 2^300`, `13/14` log-gap margin, `+1/-1`, `ℤ[1/6]`, and `5n + 1` foils (under 1 s) | [`BroxFewDescentsCycles.lean`](../CollatzAnalytic/CollatzAnalytic/BroxFewDescentsCycles.lean) |
| [`nashida_merle_mirror_barrier_lab.py`](discovery/nashida_merle_mirror_barrier_lab.py) | Phase 81 (`B-54`, `[nashida2026]`, `[merle-mirror2026]`): loop-free Hensel + CRT verification of the spliced `(+1/5, -19/11)` mirror trajectory (`M = 16`, `M = 25`, `len = 72, S = 156, K = 268435458` above `2^28`) | [`StagedValuationMirrorBarrier.lean`](../CollatzSynthesis/CollatzSynthesis/StagedValuationMirrorBarrier.lean) |
| [`m_infinity_biradix_brox_lab.py`](discovery/m_infinity_biradix_brox_lab.py) | Phase 82 (`[andaloro2000]`, `[brox2000]`, `B-55`): loop-free verification of Andaloro `4x + 1` coalescence + 5-foils, Brox–Steiner `c = 6/5` log-descent closure + `-17` foil, `(65, 41)` 0/65 all-shift rejection, and spliced ghost (`u = 2^28 + 1, L = 30, M = 19, T = 52, S = 149, A = 35`) | [`AndaloroCoalescence.lean`](../CollatzLean/AndaloroCoalescence.lean), [`PositiveBroxSteinerClosure.lean`](../CollatzAnalytic/CollatzAnalytic/PositiveBroxSteinerClosure.lean), [`SubhorizonBiRadixPincherBarrier.lean`](../CollatzSynthesis/CollatzSynthesis/SubhorizonBiRadixPincherBarrier.lean) |

### `barriers/`
| Script | Purpose | Write-Up & Lean Validation |
| :--- | :--- | :--- |
| [`ledger_sync_check.py`](barriers/ledger_sync_check.py) | Checks that `BARRIER_LEDGER.md` rows and `BarrierRegistry.lean` lines agree one-to-one and are contiguous (`B-01` onwards) | [`BARRIER_LEDGER.md`](../BARRIER_LEDGER.md) |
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

<!-- APAF Bioinformatics | README.md | Approved | 2026-11-30 -->
