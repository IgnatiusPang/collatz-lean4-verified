# Research Notes & Architecture Write-Ups (`notes/`)

This directory holds Markdown research notes, scoping reports, and barrier evaluations. Executable Python solvers, multi-foil labs, and Lean 4 certificate generators live separately in [`../simulations/`](../simulations/README.md).

## Contents

| Document | Topic |
| :--- | :--- |
| [`COLLATZ_PLAN.md`](COLLATZ_PLAN.md) | Master phase-by-phase development log, verified theorem ledger, and roadmap |
| [`COLLATZ_LANGLANDS.md`](COLLATZ_LANGLANDS.md) | $\text{GL}_2$ Borel representation Rosetta Stone and architectural correspondence |
| [`HANDOVER_PHASE35.md`](HANDOVER_PHASE35.md) | Archived Phase 35 development handover snapshot |
| [`Objects_List.md`](Objects_List.md) | 6-Object Architecture overview (`CarryWangSystem` v4), Open-Frontier boundaries & Popcount glossary |
| [`WALLS_RESEARCH_GUIDE.md`](WALLS_RESEARCH_GUIDE.md) | Unified 7-wall research guide for `BiRadixCarrySystem` (Walls 1–3 tested + Walls 4–7 generalization benchmarks & attack playbooks) |
| [`PUBLIC_RELEASE_CHECKLIST.md`](PUBLIC_RELEASE_CHECKLIST.md) | Step-by-step pre-release verification, axiom audit, hygiene, citation, and clean-clone checklist before going public |
| [`phase67_m_infinity_probe_plan.md`](phase67_m_infinity_probe_plan.md) | Phase 67–68 `/plan` and results: 8-track double-sided probe of the `m = ∞` cycle gap (`D ∣ wordC` × `{0, 1}` positivity × `BiRadixCarrySystem` v7) |
| [`phase67_execution_plan_20261129_144358.md`](phase67_execution_plan_20261129_144358.md) | Phase 67 execution plan (`c42c195` baseline): Tracks 1–4 lab-first verification, Track 1 re-scoping (`x_max < 3·x_min`), and Lean 4 wiring steps |
| [`carry_wang_system_v5_plan.md`](carry_wang_system_v5_plan.md) | Phase 63 (`CarryWangSystem` v5) 6-engine bottleneck triage, Four-Foil audit, and `/plan` blueprint |
| [`carry_wang_system_v6_plan.md`](carry_wang_system_v6_plan.md) | Phase 64–65 (`CarryWangSystem` v6) cross-fiber bridges, Track A cycle record, and Track B three-wall plan |
| [`phase65_combined_plan.md`](phase65_combined_plan.md) | Phase 65 combined Track A (`m ≤ 29`) and Track B three-wall research plan |
| [`wall1_erdos_base23_stokes_20261129_110913.md`](wall1_erdos_base23_stokes_20261129_110913.md) | Wall 1 guide: Erdős's $2^H$ in base 3 via Bridge 1 `(2, 3)` Stokes & south-boundary evaluations |
| [`wall2_galois_resultant_sunit_20261129_110913.md`](wall2_galois_resultant_sunit_20261129_110913.md) | Wall 2 guide: All-roots Galois resultant + `{0, 1}` positivity vs. Baker/Rhin linear forms |
| [`wall3_bidirectional_23_automaton_20261129_110913.md`](wall3_bidirectional_23_automaton_20261129_110913.md) | Wall 3 guide: Bidirectional `(2, 3)` overflow automaton + backward $3^t$-adic ancestor filter |
| [`cracking_the_two_core_walls.md`](cracking_the_two_core_walls.md) | Exact anatomy of Wall A (dense non-shielded orbits) & Wall B (non-split cycles) + Phase 64+ attack directions |
| [`carry_wang_system_v3_notes.md`](carry_wang_system_v3_notes.md) | Phase 61 `(2 - X)` carry generating polynomial & `(2, 3)` Wang-tile notes |
| [`EXPERIMENTAL_RESULTS_FIVE_IDEAS.md`](EXPERIMENTAL_RESULTS_FIVE_IDEAS.md) | Generation-1 experimental outcomes backing `Stage6ExperimentalValidation.lean` (`simulations/barriers/test_five_ideas.py`) |
| [`EXPERIMENTAL_RESULTS_GEN2_IDEAS.md`](EXPERIMENTAL_RESULTS_GEN2_IDEAS.md) | Generation-2 experimental outcomes backing `Stage7Gen2Validation.lean` (`simulations/barriers/test_gen2_ideas.py`) |
| [`NEW_MATHEMATICAL_IDEAS.md`](NEW_MATHEMATICAL_IDEAS.md) | Candidate invariant proposals audited against the formal foils |
| [`STEP4_CIRCUIT_THRESHOLD_REPORT.md`](STEP4_CIRCUIT_THRESHOLD_REPORT.md) | Audit of Rhin exponent margin `2κ + j = 198` vs. the `2^27` sieve floor (`simulations/certificates/step4_circuit_threshold_check.py`) |
| [`TAO_2019_SCOPING.md`](TAO_2019_SCOPING.md) | Scoping analysis of Tao's almost-all bounded orbits result and `B-06` density-1 blindness |
| [`Collatz Lean review of proposed next steps and work plan.md`](Collatz%20Lean%20review%20of%20proposed%20next%20steps%20and%20work%20plan.md) | Review of proposed next steps and formal verification roadmap |
| [`relationships_to_lie_groups.md`](relationships_to_lie_groups.md) | Exploratory synthesis connecting `(ℤ/3^kℤ)ˣ`, Borel cocycles, Lie/adelic structures & archived Phase logs |

| [`known_and_novel_six_track_plan_20261202_1527.md`](known_and_novel_six_track_plan_20261202_1527.md) | Six-track `K1–K3` + `N1–N3` formalisation and original research plan (`100% Complete — Frozen`) |
| `archive/` | Completed and superseded scoping plans (`tao_2019_formalization_plan.md`, `general_abc_structure_and_boundary_plan_20261202.md`) |

<!-- APAF Bioinformatics | README.md | Approved | 2026-12-02 -->
