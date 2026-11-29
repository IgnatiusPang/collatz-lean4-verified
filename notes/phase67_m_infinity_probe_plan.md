# Phase 67–68 — Eight-Track Probe of the `m = ∞` Cycle Gap (`D ∣ wordC` × `{0, 1}` Positivity × `BiRadixCarrySystem` v7)

> **Parent guides:** [`WALLS_RESEARCH_GUIDE.md`](WALLS_RESEARCH_GUIDE.md) · [`PUBLIC_RELEASE_CHECKLIST.md`](PUBLIC_RELEASE_CHECKLIST.md) · [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md)

## Context & Ground Rules

Phase 66 reached unconditional `m ≤ 34` (`no_nontrivial_cycles_le_thirty_four_circuits`), `BiRadixCarrySystem` v7 ([`../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystemV7.lean`](../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystemV7.lean), `biRadixCarrySystem_two_pow_28`), Object #7 `ExcursionEnvelopeLaws` ([`../CollatzLean/ExcursionEnvelopeObject.lean`](../CollatzLean/ExcursionEnvelopeObject.lean)), [`../CollatzLean/GenAffineStep.lean`](../CollatzLean/GenAffineStep.lean), and [`../CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean`](../CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean) (`B-01`–`B-34`).

Because pure floor + Baker/Rhin + envelope cascades are capped at `m = O(log X₀)` (`485/306 ≈ 1.585` per circuit) and every word with `3^A < 2^S` has a positive rational ghost satisfying all size laws (`simulations/discovery/sign_lock_cluster_gap_lab.py`), **do not grind `m = 35, 36, ...` with larger `AllPairs` certificates.** Instead, run eight targeted double-sided probes attacking the exact gap between finite `m` and `m = ∞`.

**Mandatory Repo Gates (apply to every track):**
1. Read [`../AGENTS.md`](../AGENTS.md), [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md) (`B-01`–`B-34`), and [`.agents/skills/collatz-kill-switches/SKILL.md`](../.agents/skills/collatz-kill-switches/SKILL.md) first.
2. Run the **Double-Sided Protocol** in parallel:
   - **Side A (Prove True):** exact `rfl`/`decide` certificate + symbolic `∀ n : ℕ` soundness + explicit `> 2^27` non-vacuity witness.
   - **Side B (Find Contradiction / Disprove):** actively red-team with counterexamples, Farkas dual rays, `3n - 1` (`5, 17`), `5n + 1` (`13`), and `ℤ[1/6]` ghosts (`5/7`, `c[19]`); run CRT / `ℕ`-realizability triage; formalize any genuine obstruction as a universal `∀` Lean Barrier Theorem (`B-35+`), append it to [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md), add its line to [`../CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean`](../CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean), and verify `python3 simulations/barriers/ledger_sync_check.py`.
3. Respect 3-package separation (`CollatzLean/` Mathlib-free, `CollatzAnalytic/` and `CollatzSynthesis/` built with `lake build --offline`, no `lake clean`, no `-j`), zero `sorryAx`, zero `Lean.ofReduceBool` / `native_decide`, loop-free AST in `simulations/discovery/*.py`, zero local home-directory paths, zero raw URLs outside [`../references.md`](../references.md). Do **not** touch `CollatzLean/WideTightGapPartition.lean` or change GitHub repo visibility (keep private).

---

## Track 1 — Widen `m = ∞` Structured Cycle Exclusions (Uniform-in-`m` Spread Lower Bound)

- **Starting files:** [`../CollatzAnalytic/CollatzAnalytic/TwoLogMeasureSharp.lean`](../CollatzAnalytic/CollatzAnalytic/TwoLogMeasureSharp.lean) (`linear_form_kappa14_unconditional`, `scaledRhinForm23_kappa14`), [`../CollatzLean/ExcursionEnvelopeObject.lean`](../CollatzLean/ExcursionEnvelopeObject.lean) (`ExcursionEnvelopeLaws`, `cycle_start_envelope`), [`../CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean`](../CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean), [`../CollatzAnalytic/CollatzAnalytic/CycleSUnitNonDegeneracy.lean`](../CollatzAnalytic/CollatzAnalytic/CycleSUnitNonDegeneracy.lean).
- **Target:** Prove an unconditional **`m = ∞`** structural exclusion theorem showing that any nontrivial Collatz cycle (for **arbitrary** `m ≥ 1`) cannot stay inside a bounded peak-to-trough ratio `x_max / x_min ≤ R` (or polynomial spread in `S`) — turning the `ExcursionEnvelopeLaws` floor `2^28` + `κ = 14` measure into an explicit uniform-in-`m` lower bound on `x_max / x_min` (and/or excluding bounded-circuit-shape families beyond Christoffel and `k`-swaps).
- **Prediction:** **Provable true (Side A).**
- **First Lab:** [`../simulations/discovery/uniform_m_spread_lab.py`](../simulations/discovery/uniform_m_spread_lab.py) — **Lab done (`UNIFORM_M_SPREAD_LAB_ALL_PASSED`)**: confirms exact constant threshold `x_max ≤ 3 · x_min` (`{1, 2}` only; breaks on `3n - 1` `[5, 7, 10]` spread `2`; no growing `R(S) → ∞` from `κ = 14`).
- **Lean Deliverable:** `CollatzAnalytic/CollatzAnalytic/UniformSpreadCycleExclusion.lean` (plus optional field/export in [`../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystemV7.lean`](../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystemV7.lean) or v8).

---

## Track 2 — `{0, 1}` Polynomial Cone vs. Ghost Poles (`B-30` Live Escape)

- **Starting files:** [`../CollatzSynthesis/CollatzSynthesis/MixedWordRenormalization.lean`](../CollatzSynthesis/CollatzSynthesis/MixedWordRenormalization.lean) (`mixedBkCarryPoly`, `wordCPolyX1`, `exists_perron_cycle_root_Ioo_one_two`), [`../CollatzAnalytic/CollatzAnalytic/GaloisCycleHeightBounds.lean`](../CollatzAnalytic/CollatzAnalytic/GaloisCycleHeightBounds.lean) (`nonneg_coeff_eval₂_norm_le`), [`../CollatzAnalytic/CollatzAnalytic/GaloisResultantDivisibility.lean`](../CollatzAnalytic/CollatzAnalytic/GaloisResultantDivisibility.lean) (`B-30`).
- **Equation:** `(X^S - (X + 1)^A) · B₀(X) + W_w(X) = (2 - X) · C_w(X)` with `B₀ ∈ {0, 1}[X]` (finite degree `L = ⌊log₂ x₀⌋`, unlike `ℤ[1/6]` ghosts whose series `B_ghost ∈ {0, 1}[[X]]` have poles on `|X| = 1`) and `C_w ∈ ℕ[X]`.
- **Target (Double-Sided):**
  - **Side A:** Test via exact LP/SymPy whether coupling multi-point positivity on `X ∈ (0, 2)`, `X = ρ` (`(ρ + 1)^A = ρ^S`), `X = -1` (`(-1)^S B₀(-1) + (-1)^{s_{A-1}} = 3 C_w(-1)`), and `B₀ ∈ [0, 1]^L, C_w ≥ 0` rules out non-integral ghost words (`5/7`, small `S ≤ 16`).
  - **Side B:** Check whether the continuous relaxation `B₀ ∈ [0, 1]^L, C_w ≥ 0` (dropping integrality of `B₀` coefficients) is still feasible on ghost words or `3n - 1` / `5n + 1`.
- **Prediction:** Continuous `[0, 1]^L` relaxation likely lets ghosts slip through → yields sharp universal barrier **`B-35`** proving discrete `{0, 1}` integrality (not real-interval positivity) is mandatory; if any multi-point cone inequality *does* reject `5/7` while passing `1` and breaking on `3n - 1`/`5n + 1`, formalize that positive cone lemma instead.
- **First Lab:** [`../simulations/discovery/poly_cone_ghost_pole_lab.py`](../simulations/discovery/poly_cone_ghost_pole_lab.py) — **Lab done (`POLY_CONE_GHOST_POLE_LAB_DONE`)**: across `6,423` words (`S ≤ 12`, `3^A < 2^S`) and `32,115` `(word, B)` pairs, `C` has **`0` negative coefficients** (even ghost `5/7` gives `C = (6, 15, 10, 5) ≥ 0`), confirming Side B **`B-35`**.
- **Lean Deliverable:** Universal barrier `B-35` in `CollatzSynthesis/CollatzSynthesis/PolyConePositivityBarrier.lean` (registered in `BarrierRegistry.lean` & `BARRIER_LEDGER.md`).

---

## Track 3 — Cyclotomic / Zsigmondy Factorization of `D = 2^S - 3^A` (`gcd(S, A) = d > 1`)

- **Starting files:** [`../CollatzAnalytic/CollatzAnalytic/GaloisCycleHeightBounds.lean`](../CollatzAnalytic/CollatzAnalytic/GaloisCycleHeightBounds.lean) (`phi3_dvd_iff`), [`../CollatzAnalytic/CollatzAnalytic/MultiTermSUnitCluster.lean`](../CollatzAnalytic/CollatzAnalytic/MultiTermSUnitCluster.lean) (`B-24`).
- **Target (Double-Sided):** For composite `(S, A) = (d·S', d·A')` with `d > 1` and `2^{S'} > 3^{A'}`, `D` factors as `∏_{k ∣ d} Φ_k(2^{S'}, 3^{A'})`. Test whether primitive parity words of length `S` can satisfy `Φ_d(2^{S'}, 3^{A'}) ∣ wordC(w)` coupled with `2^{S'} > 3^{A'}`, or whether primitive words still vanish mod `Φ_d` (extending `B-24` from single primes to algebraic cyclotomic factors).
- **Important Foil 1 Guard:** `wordC(w) ≡ 0 (mod |2^S - 3^A|)` *without* the sign `2^S > 3^A` is solved by `3n - 1` (`5, 17`), so every test must explicitly pair `Φ_d ∣ wordC` with `2^{S'} > 3^{A'}` and check `(2, 5)` (`5n + 1`).
- **Prediction:** Likely yields a clean partial obstruction for small structured `d` (e.g., `d = 2`, `(2^{S'} + 3^{A'}) ∣ wordC`) **or** a sharp barrier (`B-36`) showing `Φ_d ∣ wordC` alone admits primitive ghost words.
- **First Lab:** `simulations/discovery/cyclotomic_wordC_divisibility_lab.py` (exact integer scan over `d ∈ {2, 3, 4, 5}`, checking both `Φ_d ∣ wordC` and full `D ∣ wordC`).
- **Lean Deliverable:** `CollatzAnalytic/CollatzAnalytic/CyclotomicWordCDivisibility.lean` (positive exclusion or barrier registered in `BarrierRegistry.lean` & `BARRIER_LEDGER.md`).

---

## Track 4 — Wall 4 (Effective Pillai) & Wall 5 (Senge–Straus / Stewart Baby Case) Outside-Collatz Bridge

- **Starting files:** [`../CollatzAnalytic/CollatzAnalytic/TwoLogMeasureSharp.lean`](../CollatzAnalytic/CollatzAnalytic/TwoLogMeasureSharp.lean) (`linear_form_kappa14_unconditional`), [`../CollatzAnalytic/CollatzAnalytic/CycleSUnitNonDegeneracy.lean`](../CollatzAnalytic/CollatzAnalytic/CycleSUnitNonDegeneracy.lean), [`../CollatzLean/Base3KummerBorrow.lean`](../CollatzLean/Base3KummerBorrow.lean).
- **Why included here:** Directly validates `BiRadixCarrySystem` v7's Diophantine + `{0, 1}` digit-sum core on **provable** classical `(2, 3)` theorems outside Collatz and exposes the exact mechanism by which sparse `{2, 3}` digit-sum equations (`popcount(n) + s₃(n)`) succeed via `κ = 14` where unbounded-`m` Collatz sums stall.
- **Target:**
  1. **Wall 4 (Warm-up, guaranteed win):** Prove `pillai_effective_bound (c : ℕ) (hc : 1 ≤ c) : ∀ x y, |(2 : ℤ)^x - 3^y| = c → max x y ≤ ...` unconditionally from `linear_form_kappa14_unconditional`, plus concrete `c = 1` classification (`(1,0), (2,1), (1,1), (3,2)` via `mod 8` / `mod 9`).
  2. **Wall 5 (Baby case):** Prove effective upper bound on the gap `a - b` for sparse 2-term/3-term `{2, 3}` digit-sum equations (`2^a + 2^b = 3^c + d` with bounded `d` or `3^c + 3^e`) using `linear_form_kappa14_unconditional` + `CycleSUnitNonDegeneracy` (explicitly blocking `B-26` vanishing subsums and failing cleanly on the `(2, 4)` foil).
- **First Lab:** [`../simulations/discovery/pillai_stewart_kappa14_lab.py`](../simulations/discovery/pillai_stewart_kappa14_lab.py) — **Lab done (`PILLAI_STEWART_KAPPA14_LAB_ALL_PASSED`)**: confirms `B(c) = 2⌊log₂ c⌋ + 640,922`, `c = 1` classification `{(1,0),(1,1),(2,1),(3,2)}`, sparse gap `a - b ≤ ⌊log₂ max(d,1)⌋ + 14⌊log₂ a⌋ + 320,475`, and clean `(2, 4)` foil failure.
- **Lean Deliverables:** `CollatzAnalytic/CollatzAnalytic/EffectivePillai23.lean` and `CollatzAnalytic/CollatzAnalytic/SparseBase23DigitGap.lean`.

---

## Track 5 — Bounded Sturmian Discrepancy & Beyond-Spread-3 Ladder (`m = ∞`)

- **Starting files:** [`../CollatzAnalytic/CollatzAnalytic/QuasiBalancedRhinGap.lean`](../CollatzAnalytic/CollatzAnalytic/QuasiBalancedRhinGap.lean), [`../simulations/discovery/uniform_m_spread_lab.py`](../simulations/discovery/uniform_m_spread_lab.py) (notes smallest unbalanced ghost at `3854/1213 ≈ 3.177`, and spread `≤ 3` is a proper subset of balanced words).
- **Target (Double-Sided):**
  - **Side A:** Push Track 1's constant threshold (`x_max ≤ 3 · x_min`) upward to `x_max ≤ R · x_min` (`R = 4, 9/2, ...`) or finite Sturmian discrepancy `D_disc(w) ≤ 2` (`|#{1s in subword} - |subword| · A/S| ≤ 2`) by linking spread bounds to bounded-swap classes in `CircularKSwapPigeonhole` / `QuasiBalancedRhinGap`.
  - **Side B:** If unbalanced `2`-swap or discrepancy-`2` parity words evade finite `k`-swap / adjacent-swap exclusions above `R > 3`, isolate the minimal discrepancy-`2` counter-family and formalize the exact sharpness obstruction (`B-36+`).
- **Four-Foil Check:** Must break on `3n - 1` (`5` has spread `2`, `17` has spread `8`), break on `5n + 1` (`13` has spread `16`), reject `ℤ[1/6]` ghosts, and hold pointwise for all `m ≥ 1`.
- **First Lab:** `simulations/discovery/sturmian_discrepancy_spread_lab.py` — classify `3 < spread ≤ 6` words (`S ≤ 16`) by Sturmian discrepancy and swap distance.
- **Lean Deliverable:** `CollatzAnalytic/CollatzAnalytic/SturmianDiscrepancyCycles.lean` (wider `m = ∞` exclusion or sharpness barrier).

---

## Track 6 — Small-Order Prime & Prime-Power Valuations `p^e ∣ D` (`gcd(S, A) = 1`, Beyond `B-24`)

- **Starting files:** [`../CollatzAnalytic/CollatzAnalytic/MultiTermSUnitCluster.lean`](../CollatzAnalytic/CollatzAnalytic/MultiTermSUnitCluster.lean) (`B-24`), [`../CollatzAnalytic/CollatzAnalytic/GaloisCycleHeightBounds.lean`](../CollatzAnalytic/CollatzAnalytic/GaloisCycleHeightBounds.lean).
- **Target (Double-Sided):** Complements Track 3 (`gcd(S, A) > 1`). When `p^e ∣ (2^S - 3^A)` for primes `p ≥ 5` with small multiplicative periods (`p ∈ {5, 7, 11, 13, 19, 31}`) or higher powers `p^2 ∣ D`, `wordC(w) mod p^e` collapses to a small cyclic-histogram invariant independent of `m`.
  - **Side A:** Test whether small-order modulus divisors `M ∣ D` paired with `2^S > 3^A` (Foil 1 sign!) forbid any infinite residue family of `(S, A)` even when `gcd(S, A) = 1`.
  - **Side B:** Check whether primitive parity words hit `0 mod M` across small moduli once `S` is large enough — extending `B-24` (single-prime `D = 295`) into a general bounded-modulus completeness barrier (`B-36+`).
- **Four-Foil Check:** Enforce `2^S > 3^A` (kills `3n - 1` `5, 17`), check `(2, 5)` (`5n + 1` at `13`), and verify whether `0 mod M` misses exact `D ∣ wordC` (`ℤ[1/6]` ghosts).
- **First Lab:** `simulations/discovery/small_order_prime_power_wordC_lab.py`.
- **Lean Deliverable:** `CollatzAnalytic/CollatzAnalytic/ModularWordCValuationBarrier.lean` (infinite family exclusion or generalized `B-24` barrier).

---

## Track 7 — Bounded Binary Run-Count (`onesRuns ≤ K`, Arbitrary `popcount`) for ALL `m = ∞`

- **Starting files:** [`../CollatzLean/PopcountFour.lean`](../CollatzLean/PopcountFour.lean) (`popcount ≤ 4` for all `m`), [`../CollatzLean/TropicalV4Cert11.lean`](../CollatzLean/TropicalV4Cert11.lean) (`popcount ≤ 11`), [`../CollatzLean/ClusterCollisionCalculus.lean`](../CollatzLean/ClusterCollisionCalculus.lean), [`../CollatzAnalytic/CollatzAnalytic/CycleSUnitNonDegeneracy.lean`](../CollatzAnalytic/CollatzAnalytic/CycleSUnitNonDegeneracy.lean), [`../CollatzAnalytic/CollatzAnalytic/TwoLogMeasureSharp.lean`](../CollatzAnalytic/CollatzAnalytic/TwoLogMeasureSharp.lean).
- **Why distinct from finite-`m` cascades:** Every integer with `onesRuns(n) ≤ K` (even with `popcount(n) = 10^6`, such as long blocks of `1`s) is a sum/difference of at most `2K` powers of `2`. Track 7 tests whether bounding **binary runs** across a cycle yields an unconditional **`m = ∞`** theorem at arbitrary `popcount`.
- **Target (Double-Sided):**
  - **Side A:** Test small `K` (`onesRuns ≤ 2, 3`) for all `m ≥ 1` — check whether a cycle keeping `onesRuns(x) ≤ K` on every odd vertex forces bounded `S`-unit complexity / `B-29`-style Mersenne streak burnout (`3·2^B - 1` transitions) closed by `κ = 14`.
  - **Side B:** Check `3n - 1` inside `onesRuns ≤ 2` (`5 = 101₂`, `7 = 111₂`, `10 = 1010₂`) and `5n + 1` inside `onesRuns ≤ 3` (`13 = 1101₂`, `33 = 100001₂`, `83 = 1010011₂`), plus check for colliding long-block `S`-unit cancellation (`B-26` guard).
- **First Lab:** `simulations/discovery/bounded_ones_runs_cycle_lab.py`.
- **Lean Deliverable:** `CollatzAnalytic/CollatzAnalytic/BoundedOnesRunsCycle.lean` (`m = ∞` exclusion for `onesRuns ≤ K` or explicit `S`-unit / streak barrier).

---

## Track 8 — Linear-Form Exponent (`κ → 1 + ε`) / `abc` Meta-Barrier for `m = ∞`

- **Starting files:** [`../CollatzAnalytic/CollatzAnalytic/TwoLogMeasureSharp.lean`](../CollatzAnalytic/CollatzAnalytic/TwoLogMeasureSharp.lean), [`../CollatzLean/ExcursionEnvelopeObject.lean`](../CollatzLean/ExcursionEnvelopeObject.lean), [`../simulations/discovery/sign_lock_cluster_gap_lab.py`](../simulations/discovery/sign_lock_cluster_gap_lab.py).
- **Target (Double-Sided):** Precisely map what stronger linear-form measures (`κ = 14 → 2 → 1 + ε` / effective `abc`) can and cannot buy for `m`:
  - **Side A:** Quantify the exact unconditional ceiling `m_max(X₀, κ)` (proving e.g. conditional `abc`-exponent `κ = 2` boosts `2^28` / `2^71` reach dramatically).
  - **Side B (Meta-Barrier):** Prove universally that for **every** polynomial lower bound `2^S - 3^A ≥ c · 2^S / S^κ` (even `κ = 1`) and **every** finite floor `X₀`, positive `ℤ[1/6]` rational ghost cycles exist with `x_min > X₀` and arbitrary size-law compliance (`m ≫ log X₀`), closing the folklore belief that sharpening Baker/Rhin's exponent `κ` alone can solve `m = ∞`.
- **First Lab:** `simulations/discovery/kappa_scaling_meta_barrier_lab.py`.
- **Lean Deliverable:** `CollatzAnalytic/CollatzAnalytic/KappaScalingMetaBarrier.lean` (registered in `BarrierRegistry.lean` & `BARRIER_LEDGER.md` if formalized as `B-36+`).

---

## Execution Order & Definition of Done

1. **Already lab-verified (ready for Lean formalization):** **Tracks 4, 1, and 2** (`pillai_stewart_kappa14_lab.py`, `uniform_m_spread_lab.py`, `poly_cone_ghost_pole_lab.py`). Formalize `EffectivePillai23.lean`, `SparseBase23DigitGap.lean`, `UniformSpreadCycleExclusion.lean` (`x_max ≤ 3 · x_min`), and `PolyConePositivityBarrier.lean` (`B-35`).
2. **Run remaining discovery labs first** (exact, loop-free AST verified) before writing Lean proofs: **Track 3** (`cyclotomic_wordC_divisibility_lab.py`) + **Tracks 5–8**.
3. **Formalize Phase 68 targets:** Prioritize Side A `m = ∞` structural wins (**Track 5** Sturmian/spread ladder & **Track 7** bounded `onesRuns`) alongside crisp Side B barriers (**Track 3**, **Track 6**, **Track 8** meta-barrier).
4. **Wire & Verify:**
   - Update `BarrierRegistry.lean`, `BARRIER_LEDGER.md` (including the bottom Folklore Cross-Reference table), [`WALLS_RESEARCH_GUIDE.md`](WALLS_RESEARCH_GUIDE.md), and [`COLLATZ_PLAN.md`](COLLATZ_PLAN.md).
   - Run `python3 simulations/barriers/ledger_sync_check.py`.
   - Build all 3 Lean packages (`lake build`, `CollatzAnalytic --offline`, `CollatzSynthesis --offline`) and run `#print axioms` audits on all 3 roots confirming zero `sorryAx` and zero `Lean.ofReduceBool`.
   - Run hygiene checks (zero local home-directory paths, zero raw URLs outside [`../references.md`](../references.md), zero broken relative links). Do not flip repo visibility.

---

## Results (2026-11-29)

All eight labs ran before the corresponding Lean work. Every Lean file is kernel-checked with zero `sorryAx` and zero `Lean.ofReduceBool`; the three packages build.

| Track | Prediction in this brief | Outcome | Lean | Ledger |
| :--- | :--- | :--- | :--- | :--- |
| 1 | Provable (Side A) | **Provable at threshold 3 only.** Every nontrivial cycle has `x_max > 3·x_min`, for every period. Arbitrary `R` is not provable this way (it is equivalent to excluding all bounded-discrepancy words). The spread-to-discrepancy bridge is proved in exponential form only, so there is no `k`-swap corollary. Spread `≤ 3` forces a balanced word, so this is a spread-form relative of `no_nontrivial_balanced_cycle` | `UniformSpreadCycleExclusion.lean` | none |
| 2 | `B-35` | **Confirmed, stronger than predicted.** Non-negativity of `C` is automatic for every `C` solving the identity with `B ≥ 0` | `PolyConePositivityBarrier.lean` | `B-35` |
| 3 | Partial obstruction or `B-36` | **`B-36` for `d = 2`** with a uniform `∀ n` family. `d = 3, 4` have lab witnesses only. `d = 5`: primitive witnesses exist. A complete search of all 29 coprime shapes with `S ≤ 60` ([`cyclotomic_phi5_deep_search_lab.py`](../simulations/discovery/cyclotomic_phi5_deep_search_lab.py), `--deep`) finds exactly two rotation orbits, at `(S, A) = (55, 25)` (`wordC = 25·Φ_5`) and `(55, 30)` (`wordC = 197·Φ_5`), neither with `D ∣ wordC`; none at `S ≤ 50` or `S = 60`. So `Φ_5` alone is blind too (finite witnesses, no uniform family; kernel-checked in Phase 72 as `phi5_primitive_witness_55_a`, `phi5_primitive_witness_55_b`). Two orbits against 12.1 expected by the count `C(S, A) / (S·Φ_5)`: Phase 72 ([`phi5_deficit_distribution_lab.py`](../simulations/discovery/phi5_deficit_distribution_lab.py)) shows this is not chance (121 orbits against 448 for `S = 65..90`) and not a congruence obstruction (`wordC mod p` is uniform for small `p ∣ Φ_5`); the zero class of the full modulus is thinned, more so at low `A/S`, by a mechanism not yet identified | `CyclotomicWordCDivisibility.lean` | `B-36` |
| 4 | Guaranteed win | **Closed.** `max x y ≤ 2·⌊log₂ c⌋ + 640922`; `c = 1` list; sparse gap bound; `(2, 4)` foil | `EffectivePillai23.lean`, `SparseBase23DigitGap.lean` | none |
| 5 | Side A or sharpness | **Side B.** Unbalanced ghosts approach spread 3 (3.0009 at `S = 130` in the lab); swap distance is unbounded just above 3. Lean holds three finite witnesses (spread `3854/1213`, below `3 + 1/30`, below `3 + 1/100`); the phase-slip family is lab-only | `SturmianDiscrepancyCycles.lean` | none (finite witnesses) |
| 6 | Side A or generalised `B-24` | **Side B.** Passing words are closed under concatenation for every `M`; `∀ n` family at `M = 5` with `gcd(S, A) = 1`. "Every large admissible `(S, A)` has a passing word" is lab evidence to `S ≤ 100` only | `ModularWordCValuationBarrier.lean` | `B-37` |
| 7 | Side A for small `K` | **Side A for `K = 1, 2`**, all periods, by direct carry computation. `5n + 1` also has no `K = 2` cycle in the lab range, so this is a small-class fact. `K = 3` not attempted | `BoundedOnesRunsCycle.lean` | none |
| 8 | Meta-barrier | **Confirmed.** For every `X₀`, `M`, `K`, `κ` a balanced near-critical ghost lies above the floor with `S − A ≥ M` and satisfies the measure. Lab-only: the ceiling values and their independence of `κ` under the bootstrap step | `KappaScalingMetaBarrier.lean` | `B-40` |

Walls research run in the same pass is recorded in [`WALLS_RESEARCH_GUIDE.md`](WALLS_RESEARCH_GUIDE.md) §2a (`B-38`, `B-39`, Walls 3, 5, 7).

No change to the `m ≤ 34` record: nothing here pushes `m`.

<!-- APAF Bioinformatics | phase67_m_infinity_probe_plan.md | Approved | 2026-11-29 -->
