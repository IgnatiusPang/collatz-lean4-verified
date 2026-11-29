# Phase 73 plan: `BiRadixCarrySystem` health, then a tilt–untilt carrier

Ground rules unchanged: repo public (`v1.0.0` live; Zenodo DOI `10.5281/zenodo.24649155`); zero `sorryAx` / `ofReduceBool` / `native_decide`; no `lake clean`, no `-j`; `--offline` for `CollatzAnalytic` and `CollatzSynthesis`; three-package separation; loop-free exact labs; four-foil kill switch and `BARRIER_LEDGER.md` check before any new mechanism; non-vacuity witness per theorem; existing statements unchanged; `CollatzLean/WideTightGapPartition.lean` untouched. Out of scope: `m ≥ 35` grinding, the `2^27`–`2^30` `d = 5` brute force, three-logarithm Baker.

Owner direction (2026-11-29): put the health of `BiRadixCarrySystem` first and grow it into a real mathematical object, with the perfectoid picture as the model.

## 1. Health check (findings, 2026-11-29) and status

| # | Finding | Why it matters | Status |
|---|---|---|---|
| H1 | Every field of v7/v8 was a `type_of%` re-export (20 fields; "organisation only"). The data-carrying state of the older line (`BinaryCarryState`, `BiRadixState`) was not carried into v7 | The object held no data, so growing it meant adding fields forever | **Fixed (Phase 73):** `BiRadixState` (extends `BiRadixState`) is the object's data layer |
| H2 | No theorem took the object as a hypothesis; only `example`s used it | The object had no consequences of its own | **Fixed:** `nontrivial_cycle_profile`, `syracuse_cycle_long_runs`, `cycle_orbit_glued` |
| H3 | `X` only reaches `envelope`; only `OverflowLaws` is parameterised by the map | The kill-switch audit is asserted, not computed from the object | **Fixed for the parametric part:** `BiRadixCarrySystemAt`, `parametricFieldAudit` (field `parametric_audit`) |
| H4 | v8 nested v7 (`.base.overflow`) | Access paths grew per version | **Fixed:** one flat canonical structure; v7 and v8 folded in |
| H5 | Mixed names ("cone" in `ConeKillSwitchAudit`, `cone_audit_five_cases`, `ConeBridges`) | Cosmetic | Kept for the audit and bridge names. `CarryWangSystem` v3–v6 were renamed in Phase 73 (owner decision, reversing the earlier one): see 1b |

### 1a. Cross-fibre content that already exists (and where it lives)

The cross-fibre interaction of the older `CarryWangSystem` line is real; v7 and v8 re-exported part of it and dropped the rest. It is:

- **The data state** (formerly `CarryWangSystemV3.lean`, `CarryWangSystemV4.lean`; now `BiRadixBinaryFibre.lean`, `BiRadixState.lean`; built on `EisensteinWangPrismV2.lean`). One state per number stores the signed NAF digits, the NAF carry, the Wang carry, bit height, runs and motif counts, and (v4) balanced-ternary digits, their `(3 − X)` carry, ternary `2`s and double carries. The recovery theorems `toEisensteinWangPrismV2_cross_fiber_entanglement`, `BinaryCarryState.ofNat_six_fiber_recovery` and `BiRadixState.ofNat_bivariate_recovery` show the fibres determine each other: `binPoly` from NAF plus carry, `bkCarryPoly` from the Wang carry, popcount at `X = 1`, the motif and wide-gap counts, `eval 3` of the ternary fibre, and the step coupling `3B(n) + 1 − B(3n + 1) = (2 − X)·wangCarry`. This is a consistency (lossless re-encoding) result; it excludes no cycle.
- **The three Phase 64 bridges**, each a theorem coupling two or more objects:
  1. `signed_stokes_closed_cycle_unit_conservation` (`SignedBivariateCarryStokes.lean`): on a closed cycle the ternary (`×3`) carry flux and the binary (`÷2`) digit flux satisfy one conservation identity;
  2. `cycle_galois_sunit_operator` (`BiRadixBridges.lean`, formerly `CarryWangSystemV6.lean`): on a genuine cycle the all-roots Galois equation, the height bound, coprimality with every `2^g·3^a`, and the Rhin size bound on peel residuals hold together. Its proof assembles separately proved lemmas, and by `B-30` its Galois part is equivalent to `D ∣ wordC`;
  3. `overflow_transducer_commutes_iterExact` (`OverflowTapeAncestorBridge.lean`): the overflow transducer and the exact cluster tape agree step for step.
- **The `CollatzConjecture ↔` equivalences** (`collatz_iff_binaryStatePot_lyapunov`, `collatz_iff_biRadixStatePot_lyapunov`) phrase the conjecture as a potential on the state.

Phase 73 put the state back inside the object as its data layer and kept the bridges as the `bridges` field.

### 1b. Versioning decision (owner, 2026-11-29)

One object family with no version numbers, always the latest:

| File | Contents | Formerly |
|---|---|---|
| `BiRadixCarrySystem.lean` | the object: law bundles, instances, consequence theorems | `BiRadixCarrySystemV7.lean`, `BiRadixCarrySystemV8.lean` (deleted, folded in) |
| `BiRadixState.lean` | data layer `BiRadixState` (binary component `core : BinaryCarryState` plus ternary fibre), constructor `ofNat`, methods, invariant `Coherent`, carrier laws, bi-radix potential `biRadixStatePot` and its `CollatzConjecture ↔` equivalence, Phase 62 record | `CarryWangSystemV4.lean` (`CarryWangStateV4`) |
| `BiRadixBinaryFibre.lean` | binary component `BinaryCarryState` (equivalent to `EisensteinWangPrismV2`), six-fibre recovery, `binaryStatePot`, tropical v3 branches, tight/wide dichotomy, Phase 61 record | `CarryWangSystemV3.lean` (`CarryWangState`) |
| `BiRadixRound2Laws.lean` | Phase 63 round-2 record | `CarryWangSystemV5.lean` |
| `BiRadixBridges.lean` | the three cross-fibre bridges (`cycle_galois_sunit_operator`, `bridge2_ghost_five_sevenths_foil`, `crossFiberRecord`), Phase 64 record | `CarryWangSystemV6.lean` |

Renamed theorems: `toCarryWangState*` → `BinaryCarryState.ofNat*` / `BiRadixState.ofNat*`; `CarryWangSystemPot` → `binaryStatePot`; `CarryWangSystemV4Pot` → `biRadixStatePot`; `collatz_iff_carryWangSystem(V4)_lyapunov` → `collatz_iff_binaryStatePot_lyapunov` / `collatz_iff_biRadixStatePot_lyapunov`; `carry_wang_system_v3/v4/v5/v6_synthesis` → `phase61Record … phase64Record (structures Phase61Record … Phase64Record)`; `carry_wang_system_v6_cross_fiber_bridges` → `crossFiberRecord`. Proofs and statements are otherwise unchanged; git keeps the history.

The four `phaseNNRecord` theorems and `crossFiberRecord` are dated records (large conjunctions of earlier results). They are now folded into the object as the field `records : PhaseRecords`, and each is split into a structure with one named field per law (`Phase61Record` 9 fields, `Phase62Record` 7, `Phase63Record` 7, `Phase64Record` 6, `CrossFiberRecord` 3: `bridge1_stokes`, `bridge2_ghost_foil`, `bridge3_ancestor_filter`). The old conjunction theorems are retired to `private` lemmas (`*_conj`) inside their files; the public names are the instances `phase61Record` … `phase64Record`, `crossFiberRecord`.

Nothing else in the library imports the object: it is the top-level consumer, and lower modules keep using the underlying theorems directly. New laws go in as fields, and their effect should show in the consequence theorems.

## 2. What the ledger already rules out for a perfectoid route

The analogy is direct. `binPoly n ∈ ℤ[X]` plays `A_inf`, `eval 2` plays `θ`, `2 − X` plays the kernel generator `ξ = [2^♭] − 2`, and `𝔽₂[X]` carry-free arithmetic plays the tilt (where `poly_collatz_conjecture` is proved, `CollatzLean/FunctionField.lean`). The library already has the pieces: `Stage1BreuilKisin`, `Stage2WittDeltaCarry` (`δ₂` carries), `Stage3FontaineAinf` (`collatzTiltDefect`), `PerfectoidFractalDim`.

Dead directions:

- **Ring quotients by `(2 − X)`:** `B-25` (the ideal collapses to `(2 − X, 2^S − 3^A)`) and `B-30` (all-roots Galois is equivalent to `D ∣ wordC`).
- **Positivity cones:** `B-35` (non-negativity of the carry quotient is automatic).
- **Purely 2-adic arguments:** `B-04` (2-adic dimension), the ghost foil `−5/7` (a genuine periodic point of the 2-adic map), and `B-41`.
- **Boundary-blind bivariate `(2, 3)` Stokes & Wang coboundary discharging:** `B-22` (doubly-periodic active-tile torus) and `B-32` (`repunit3 (2^j)` fake family); any closed-cycle carry–borrow conservation law must use a global boundary datum.
- **Local additive `(2, 3)` coupling:** `B-27` and `B-28` (`1..4`-step linear base-2 + base-3 feature potentials).

The live escape that `B-30` and `B-35` name is the discrete digit constraint: coefficients in `{0, 1}` with `M = 1`. In Witt-vector language these are **Teichmüller digits** `[0], [1]`, and an element of `ℕ` is exactly a 2-adic integer with a **finite** Teichmüller expansion (`deg(binPoly) < ∞`, i.e., `bitLen`), which is itself the **archimedean (`∞`) boundary constraint** (ghosts such as `−5/7` and negative cycles have infinite, eventually periodic expansions). The 3-side is the second radix: base-3 digits and Kummer borrows (`base3Sum`). Every unconditional positive theorem in the library (`SengeStrausTwoTwo`, `EffectivePillai23`, `UnconditionalCycles`, `erdos_two_pow_odd_H_digit_two_via_stokes_neg_one`) couples **`{2, 3, ∞}`** rather than `2` and `3` without `∞`. So the perfectoid-inspired object to build is multiplicative and `{2, 3, ∞}`-coupled: a finite-support Teichmüller section and the carry cocycle of its failure to be additive, anchored to the archimedean boundary. It is not another quotient ring.

## 3. Tracks

### Track A — health (do first; Lean, low risk)

1. **Done (Phase 73):** canonical object `CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean`, in the manner of a class:
   - **data:** `BiRadixState` (formerly `CarryWangStateV4`; binary component `core : BinaryCarryState` plus the ternary fibre), constructor `ofNat` (injective), accessors `value`, `binaryFibre`, `binaryCarry`, `wangCarry`, `ternaryFibre`, `ternaryCarry`, `hamming`;
   - **perfectoid-style maps:** `untilt2` (`eval 2`), `untilt3` (`eval 3`), `tilt2` (to `𝔽₂[X]`);
   - **methods:** `syr`, `affine`, `orbit` (`orbit_succ`, `orbit_periodic`);
   - **invariant:** `Coherent` (binary fibre `= binPoly`, carry `= bkCarryPoly`, Hamming `= popcount`, ternary `(3 − X)` identity, both untilts `= value`) with `ofNat_coherent`, `Coherent.untilt_glue`, `Coherent.value_eq_of_binaryFibre`; laws `affine_step`, `tilt_step`;
   - **interface:** `CarrierLaws` (new), Objects #1–#7, `ConeBridges`, `UniformCycleLaws`, `CycleRecordLaws` (`m ≤ 34`, new as a field), `TwoThreeLaws`, `shield20`, `odd_shift`, `audit` (five cases); instances `biRadixCarrySystem_of_sieveFloor`, `biRadixCarrySystem_two_pow_28`;
   - **consequences:** `nontrivial_cycle_profile` (above the floor, `3^A < 2^S`, `≥ 35` circuits, spread `> 3`), `syracuse_cycle_long_runs`, `cycle_orbit_glued`.
   All three packages build; axioms `[propext, Classical.choice, Quot.sound]`.
2. **Done: audit lab** `simulations/discovery/biradix_health_audit_lab.py`: for each field, list the source theorem, the package, whether a non-vacuity witness exists, how many library theorems consume it, and whether it is parametric in the map. This becomes the regression test for every later change.
3. **Done: computed audit (H3).** A map-parametric companion `BiRadixCarrySystemAt (q d : ℕ) (minus : Bool) (X : ℕ)` for the fields whose source theorems are parametric (`OverflowLawsD` first), instantiated at `3n − 1`, `5n + 1`, `3n + 13`; for each field prove whether it holds there (theorem) or fails (witness). A field that holds at every foil is proved **blind**.
4. **Done in part: stronger profile.** Add the sign lock and the Galois ideal equivalence to `nontrivial_cycle_profile` once the circuit and word representations are bridged (the current profile uses the circuit form).

### Track B — tilt–untilt carrier (research; one lab, then one Lean module, time-boxed)

1. **Lab first** `simulations/discovery/biradix_tilt_carrier_lab.py`, double-sided and exact:
   - Carrier per vertex: Teichmüller digit vector (binary), base-3 digit vector, the carry polynomial `bkCarryPoly`, the tilt step in `𝔽₂[X]`, and the `bitLen` / top-digit archimedean boundary (`∞`).
   - **Question 1:** `collatzTiltDefect` (`Stage3FontaineAinf.lean`) lives in the single `p = 2` fiber `A_inf(O) = W(PreTilt O 2)`, and its `θ` (`eval 2`) image summed around a cycle is forced to a closed form by the cycle equation. Compute that closed form for real cycles (`1`, and `5`, `17` under `3n − 1`), ghosts (`−5/7`, `c[19]`) and `3n + 13` (`211`, `131`), checking whether it telescopes to `D · x₀ − wordC` (`B-42`).
   - **Question 2:** does the finite-versus-infinite Teichmüller expansion — the archimedean (`∞`) finite-support constraint (`deg < ∞`, `M = 1`) — leave a trace in the cocycle that is not equivalent to `D ∣ wordC`? This is the clearance test against `B-30` and `B-35`.
   - **Question 3:** is there a joint `{2, 3, ∞}` quantity coupling binary carries, ternary borrows, and the archimedean (`∞`) boundary (`bitLen` / top-digit datum or envelope height) that is conserved around closed cycles, explicitly clears `B-22` and `B-32` (not boundary-blind) as well as `B-27` and `B-28` (not local linear), and separates genuine `ℕ` cycles from the ghosts and fake repunit/torus foils?
   - **Predictions, both sides:** Side B is likely, namely that the single-fiber `collatzTiltDefect` sum reduces to `wordC / D` and is ghost-blind (barrier `B-42`, a ring-level tilt defect that adds nothing to integrality). Side A is possible only through a uniform-in-period `{2, 3, ∞}` finite-support / archimedean-boundary coupling that clears `B-22`, `B-30`, `B-32`, and `B-35`. A favourable surprise pauses the track for the owner's decision.
2. **Lean** `CollatzSynthesis/CollatzSynthesis/BiRadixTiltCarrier.lean`:
   - Define `BiRadixTilt`: carrier `n ↦ (binPoly n, base-3 digits, bkCarryPoly n)`, with `θ` (`eval 2`), `♭` (map to `𝔽₂[X]`), the Teichmüller section, and the step.
   - Prove the step identity (`binPoly (3n + 1)` against the tilt step and `(2 − X)·carry`) and the closed-cycle cocycle identity, reusing Stages 1–3.
   - Then either the positive lemma the lab supports or barrier `B-42` with a ledger row in the same turn.
   - The tilt carrier extends `BiRadixState` (already the object's data layer, with `tilt2`, `untilt2`, `untilt3`) with the Teichmüller section and the cycle cocycle, rather than starting from scratch.

### Track C — optional, only if Track B Side A lands

Make the 3-side a second tilt (`𝔽₃` digits, Kummer borrows) and state the bi-radix carrier as a pair of tilts glued by the cycle equation (an adelic gluing in the spirit of `AdelicProductRigidity`). Not started without a positive Track B result.

## 4. Order and gates

1. Track A1 (done) → A2 → A3 → A4; build; audits; ledger sync.
2. Track B lab → owner checkpoint if the outcome is favourable → Track B Lean.
3. Docs: `README.md`, `CollatzSynthesis/README.md`, `notes/Objects_List.md`, `notes/COLLATZ_PLAN.md`, `simulations/README.md`, `notes/WALLS_RESEARCH_GUIDE.md`; outcome table appended here.
4. Commit and push to `origin/main` only when the owner asks (public repo since `v1.0.0`).

## 5. Expectation

Track A makes the object healthy: it gets data, foil instances, a computed audit and a consequence theorem. Track B is the honest test of the perfectoid picture. Its most likely result is a new barrier showing that the ring-level tilt sees only `D ∣ wordC`; the open question is whether the multiplicative (Teichmüller, finite-support) side carries anything more. Neither track is expected to exclude new cycles by itself.

## 6. Outcome (2026-11-29)

| Item | Result | Where |
|---|---|---|
| A1 canonical object | Done. One unversioned family; v7/v8 folded in, v3–v6 renamed (`BiRadixState`, `BiRadixBinaryFibre`, `BiRadixRound2Laws`, `BiRadixBridges`) | `CollatzSynthesis/CollatzSynthesis/BiRadix*.lean` |
| A2 health audit lab | Done. 16 top-level fields, 64 leaf fields (23 re-exports, 41 inline), 31 map-parametric, 18 with a witness, 10 of 23 re-exports consumed elsewhere, 12 leaf fields used by 4 consequence theorems; regression asserts pass | `simulations/discovery/biradix_health_audit_lab.py` |
| A3 computed audit | Done for the map-parametric part. `affine_step`, `window_transfer` proved for every map (blind); `mod4_drop`, `mersenne_shield` break at `3n − 1` and `5n + 1`; the whole parametric part holds at `3n + 13`, which has the primitive cycle through `211`. The other fields are stated for `3n + 1` only, so they have no foil instance yet | `BiRadixCarrySystemAt`, `parametricFieldAudit`, field `parametric_audit` |
| A4 stronger profile | Partly done. `nontrivial_cycle_profile` now also gives the sign lock (no vanishing subsum). The Galois-ideal law is a statement about every word, not a cycle constraint, so it is not in the profile | `BiRadixCarrySystem.nontrivial_cycle_profile` |
| B lab | **Side B**, as predicted. The tilt-defect cycle sum is integral exactly when `D ∣ wordC` (0 mismatches, 225 primitive words `S ≤ 10`); finite (Teichmüller) support adds only `D > 0` (746 words `S ≤ 12`); in an 11-feature integer family the conserved combinations are exactly the binary Stokes law, the ternary Kummer Stokes law and `ΣbitLen = 0`, all zero on every foil cycle and blind on some ghosts | `simulations/discovery/biradix_tilt_carrier_lab.py` |
| B Lean | Barrier **`B-42`**: the `𝔽₂[X]` tilt of `(X + 1)·binPoly n ± 1` is the same for `+1` and `−1`; `θ` separates; `3n − 1` has the cycle through `5`. Carrier fields `tilt_sign_blind`, `theta_sign` added. No Teichmüller-section definition was added, since the lab found nothing for it to carry | `CollatzSynthesis/CollatzSynthesis/BiRadixTiltCarrier.lean`, ledger row `B-42` |
| C second tilt | Not started (gated on a Track B Side A result, which did not occur) | — |

Verification: root 720, Analytic 7,595, Synthesis 8,108 jobs; zero `sorryAx`, zero `ofReduceBool`; ledger sync `B-01`–`B-42`. Module counts 237 / 50 / 52.

Notes from Track B: the ghost `ghostWord57` (word `1100`) is the cycle through `+5/7`; `−5/7` is only preperiodic into it. `c[19]` was checked by closed form, not step by step.

Records: split into per-law structures (`Phase61Record` … `Phase64Record`, `CrossFiberRecord`), folded in as `records : PhaseRecords`; the conjunction theorems are private. Open for the object: 13 of the 23 re-exported theorems have no consumer and 52 of the 64 leaf fields feed no consequence theorem; a perfectoid-style result, if any, has to couple the tilt to `θ` and the archimedean boundary (`{2, 3, ∞}`), not live in the tilt.

<!-- APAF Bioinformatics | phase73_biradix_health_and_tilt_plan.md | Approved | 2026-11-29 -->
