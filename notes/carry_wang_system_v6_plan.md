/plan Build **Phase 64: `CarryWangSystem` v6 — Round-3 Upgrades Across All 6 Objects & Core-Wall Attacks A1, A2, B1, B2 (`93.95%` 2-Stage Overflow Carry-Transfer Sieve, Second Hasse Moment, Off-Circle Complex Galois Bounds, Foil-Complete Joint `(2, 3)` Cycle Rigidity, Parametric `m ≤ 28` Cascade, Streak-Burnout Calculus, and Pre-Mersenne Whip Barrier `B-29`)**, building directly on `CarryWangSystemV5.lean` (`286650c`) and `notes/cracking_the_two_core_walls.md`.

### Non-Negotiable Repository Rules (Read First)
1. **Mandatory Reads Before Coding:** Read `AGENTS.md`, `BARRIER_LEDGER.md` (`B-01..B-28`), `notes/Objects_List.md`, `notes/cracking_the_two_core_walls.md`, and all four skills in `.agents/skills/*/SKILL.md` (`collatz-kill-switches`, `collatz-lean4-standards`, `collatz-sympy-simulation`, `farkas-lean-discovery`).
2. **Three-Package Boundaries & Build Safety:**
   - `CollatzLean/` (root): pure Lean 4 (`v4.36.0`, **zero Mathlib imports**).
   - `CollatzAnalytic/`: `CollatzLean` + `Mathlib` (real/complex analysis & Diophantine bounds).
   - `CollatzSynthesis/`: `CollatzLean` + `CollatzAnalytic` + `Mathlib` (2D Stokes, mixed-word renormalization, joint radix energy & barriers).
   - **Never** run `lake clean`. Enforce **zero `sorryAx`** and **zero `Lean.ofReduceBool` (`native_decide`)**—verify all finite certificates purely via `rfl` / `decide`.
3. **Simulation & Hygiene Rules:** First write `simulations/discovery/six_objects_v6_lab.py` (100% functional AST: zero `for`/`while`/comprehensions, exact `int`/`Fraction`/`sympy` math) to pre-verify every table, polynomial identity, Galois criterion, cascade bound, and 4-foil break before writing Lean. Include `> 2^27` (`134,217,728`) `example` non-vacuity witnesses in every module, preserve APAF watermarks, and place zero external URLs outside `references.md`.

---

### Milestone 1 — Object #1 v6 + Attack A1: Overflow Carry-Transfer Operator, Adaptive `W = 20` (`93.95%`) Sieve & Signed Cycle Stokes
1. **Overflow Carry-Transfer Operator (`CollatzLean/OverflowCarryTransducer.lean`):**
   - Prove that whenever an odd `r0 < 2^W` overflows at first step `t ≤ W` (`sumSyracuseVal (t - 1) r0 < W ∧ W ≤ sumSyracuseVal t r0`), for **every** upper block `u : Nat`,
     `iterSyracuse t (2 ^ W * u + r0) = oddPart (3 ^ t * u + 2 ^ (sumSyracuseVal t r0 - W) * syracuseStep (iterSyracuse (t - 1) r0))`.
   - Verify via pure-kernel `decide` that **all `2,904 / 2,904` (`100%`)** non-shielded odd residues of `WindowShieldedSieve16` (`w16Witness j = 0`) reach `W ≤ sumSyracuseVal t r0` by some `1 ≤ t ≤ 16` (`zero` non-overflowing exceptions).
2. **Adaptive 2-Stage `(16 + 4 = 20)` Carry-Transfer Sieve (`CollatzLean/AdaptiveCarrySieve20.lean`):**
   - Instead of a flat `524,288`-entry `W = 20` table, lift `WindowShieldedSieve16`'s `29,864` base hits (`29,864 × 16 = 477,824` `mod 2^20` classes) and certify **only** the `2,904 × 16 = 46,464` 4-bit extension children (`a ∈ 0..15`, `r20 = 2^16 * a + r0`), proving `14,733` additional shielded hits via sharded pure-kernel `decide`—lifting unconditional unbounded-`popcount` contraction from **`91.14%` (`W = 16`) to `492,557 / 524,288 = 93.95%` (`W = 20`)** for all `n ≥ 2^20`.
3. **Signed 2D `(2 - X, 3Y - 1)` Closed-Cycle Boundary Theorem (`CollatzSynthesis/CollatzSynthesis/SignedBivariateCarryStokes.lean`):**
   - Prove a closed-cycle specialization of `signed_bivariate_carry_stokes_identity` where `top = bottom` (periodic vertical boundary) annihilates the vertical boundary difference up to `(X^H - 1)` and relates horizontal signed carry flux directly to cycle feasibility.

### Milestone 2 — Object #2 v4 + Attack B1 (Part 1): Second Hasse Bit-Variance & All-Roots Complex Galois Equation
1. **Second Hasse Derivative (`X = 1`) Bit-Spread Law (`CollatzSynthesis/CollatzSynthesis/MixedWordRenormalization.lean`):**
   - Extend `mixed_word_bk_first_derivative_moment` (`CarryWangSystemV5`) by applying the second formal derivative (`Polynomial.derivative^[2]` at `X = 1`) to `mixed_word_bk_renormalization`, proving an exact multi-step identity coupling quadratic bit-position spread `(binPoly (x t)).derivative.derivative.eval 1` (`= ∑ i(i - 1) b_i`) with `bitMoment`, `popcount`, and carry spread.
2. **All-Roots Complex Galois Cycle Equation (`complex_galois_cycle_root_eval`):**
   - Evaluate `closed_cycle_polynomial_eisenstein` over `ℂ` at **any** complex root `ζ : ℂ` solving `(ζ + 1)^A = ζ^S` (`A := onesTotal S w`), proving `(2 - ζ) * (mixedBkCarryPoly S w x).eval₂ (Int.castRingHom ℂ) ζ = (wordCPolyX1 S w).eval₂ (Int.castRingHom ℂ) ζ` (eliminating `binPoly (x 0)` across all `S` Galois roots simultaneously).

### Milestone 3 — Object #3 v4 + Attack B1 (Part 2): Unit-Circle Galois Classification & `{0, 1}` Height Bounds (`CollatzAnalytic/CollatzAnalytic/GaloisCycleHeightBounds.lean`)
1. **Exact Cyclotomic `Φ₃(X) = X^2 + X + 1` Unit-Circle Classification:**
   - Prove `(X^2 + X + 1 : Polynomial ℤ) ∣ ((X + 1)^A - X^S) ↔ (Even A ∧ (2 * A) % 3 = S % 3)` and prove that for `ζ : ℂ` with `‖ζ‖ = 1` and `(ζ + 1)^A = ζ^S` (`1 ≤ A`, `1 ≤ S`), necessarily `‖ζ + 1‖ = 1` (`ζ^2 + ζ + 1 = 0`)—proving that outside `Even A ∧ (2 * A) % 3 = S % 3`, **every** Galois root of `(z + 1)^A = z^S` lies strictly off the unit circle `S¹` (escaping `B-19`).
2. **Complex Galois `{0, 1}`-Coefficient Triangle/Height Bound:**
   - Using non-negativity / boundedness of `bkCarryPoly` coefficients (`eval 1 = syracuseCarries`), prove an explicit archimedean norm inequality bounding `‖(wordCPolyX1 S w).eval₂ ℂ ζ‖` against `‖2 - ζ‖` and cumulative cycle carries at every root `ζ` with `‖ζ‖ ≤ ρ` (where `ρ ∈ (1, 2)` is the real Perron root).

### Milestone 4 — Object #4 v3 + Attack B2 (Part 1): Foil-Complete Joint `(2, 3)` Cycle Rigidity (`CollatzSynthesis/CollatzSynthesis/RadixCorrelationEnergy.lean`)
1. **Foil-Complete Joint `(2, 3)` Closed-Cycle Conservation (`foil_complete_joint_23_cycle_rigidity`):**
   - Upgrade `joint_base2_base3_closed_cycle_conservation` by coupling:
     a) Exact binary carry sum `unweightedBkCarrySum S w x = A + ∑_{w t} popcount (x t)`,
     b) Exact ternary Kummer balance `∑_{t < S} base3Sum (x t) = A + 2 * ∑_{t < S} base3DoubleCarries (x (t + 1))`, AND
     c) Odd-step ternary `2`-digit invariance `∀ t < S, w t = true → base3Count2 (3 * x t + 1) = base3Count2 (x t)`.
   - Include a machine-checked **Foil Separation Theorem** proving `∑ base3Sum = A + 2 * ∑ dc_3` *alone* still holds on the `3n - 1` cycle `[5, 7, 10]` (`8 = 8`, `B-20a`), fails on the `5n + 1` cycle at `13` (`33 ≠ 31`), and that adding `base3Count2` + `unweightedBkCarrySum` breaks **both** `3n - 1` and `5n + 1`.
2. **Carry-Deficiency Cycle Exclusion Corollary:**
   - Prove that no positive `S`-periodic Collatz cycle exists whenever candidate orbit states violate either the exact binary carry identity or parity congruence `(∑_{t < S} base3Sum (x t)) % 2 = A % 2`.

### Milestone 5 — Object #5 v3 + Attack B2 (Part 2): Bi-Directional `ScalePeel` & Parametric `m ≤ 28` Cycle Cascade (`CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean` & `CollatzLean/ExcursionCascade28Cond.lean`)
1. **3-Stage `≥ 5`-Cluster `ScalePeel` Exclusion:**
   - Extend `ScalePeel` (`EffectiveMultiTermSUnit.lean`) with combined `(2^g * 3^a)` bi-radix factor peeling (using `IsCoprime D (2^g * 3^a)` for `D = 2^S - 3^A > 0`), coupled with `scaledRhinForm23_kappa14` and an explicit `5`-cluster 3-stage cycle-exclusion witness.
2. **Sharpness at `2^27` (`m = 26`) & Parametric `SieveFloor (2^28) → m ≤ 28` Closure (`CollatzLean/ExcursionCascade28Cond.lean` + `CollatzAnalytic/CollatzAnalytic/UnconditionalCycles.lean`):**
   - Note: at `SieveFloor (2^27)`, `c[13]`/`c[15]` make `m = 26` the exact archimedean staircase ceiling (`check_cascade_m.py`). Prove unconditionally from `scaledRhinForm23_kappa14` (`effectiveLaurent23_unconditional`) + `SieveFloor (2 ^ 28)` that **no nontrivial Collatz cycle has `1 ≤ m ≤ 28` circuits** (`sieve2_28_no_nontrivial_cycles_le_28`), ready to drop in the instant the stream sieve advances by 1 bit.

### Milestone 6 — Object #6 v3 + Attack A2 & Barrier `B-29`: Streak-Burnout Calculus, Pre-Mersenne Whip & `CarryWangSystem` v6
1. **Deterministic Rising-Streak Burnout & `ClusterTape.iterExact` (`CollatzLean/ClusterCollisionCalculus.lean`):**
   - Define `lsbOnesRun (n : Nat) : Nat := val2 (n + 1)` and prove:
     a) **Exact Rising Burnout:** `∀ n, n % 2 = 1 → 2 ≤ lsbOnesRun n → syracuseVal n = 1 ∧ lsbOnesRun (syracuseStep n) = lsbOnesRun n - 1`,
     b) **Mod-3 Mersenne Jump Shield:** `∀ n B, 1 ≤ B → 3 * n + 1 ≠ 2 * (2 ^ B - 1)`,
     c) **Multi-Step Total Tape Commutation:** define `ClusterTape.iterExact : Nat → ClusterTape → ClusterTape` and prove `(t.iterExact k).eval = iterSyracuse k t.eval` and `(t.iterExact k).cells.length ≤ t.cells.length` for all `k, t`.
2. **Barrier `B-29` — The Pre-Mersenne Whip (`CollatzSynthesis/CollatzSynthesis/PreMersenneWhipBarrier.lean`):**
   - Formalize the infinite odd-exponent family `preMersenneSeed m := (2 ^ (2 * m + 3) - 5) / 3` (`m ≥ 13`, concrete witness `m = 14 → 715,827,881 > 2^27` stepping `715,827,881 → 536,870,911 = 2^29 - 1 → 805,306,367 > 715,827,881` with `popcount: 15 → 29 → 29` and `lsbOnesRun: 1 → 29 → 28`).
   - Prove universally (`∀ g : ℕ → ℝ, Monotone g → ∀ α β : ℝ`) that **no** potential `V(n) = g n + α * popcount n + β * lsbOnesRun n` can satisfy both `V (syracuseStep (2^29 - 1)) < V (2^29 - 1)` and `min (V (syracuseStep 715827881)) (V (iterSyracuse 2 715827881)) < V 715827881` without violating single-metric well-foundedness across `preMersenneSeed m` and `2^(2*m+1) - 1` (specifically prove no `1`-step or `2`-step decrease holds simultaneously on `2^29 - 1` at `k = 1` and `715,827,881` at `k = 2`), and append **`B-29`** to `BARRIER_LEDGER.md`.
3. **Master `CarryWangSystem` v6 Synthesis & Full Verification (`CollatzSynthesis/CollatzSynthesis/CarryWangSystemV6.lean`):**
   - Package all 6 Round-3 / Phase 64 theorems and `B-29` into `carry_wang_system_v6_synthesis` with `> 2^27` non-vacuity witnesses.
   - Wire imports and `#print axioms` checks into `CollatzLean.lean`, `CollatzAnalytic/CollatzAnalytic.lean`, and `CollatzSynthesis/CollatzSynthesis.lean`; verify all 3 `lake build`s + zero `sorryAx`/`ofReduceBool` + `simulations/discovery/six_objects_v6_lab.py`; and update `BARRIER_LEDGER.md`, `README.md`, `CollatzSynthesis/README.md`, `simulations/README.md`, `notes/COLLATZ_PLAN.md`, and `notes/Objects_List.md`.

---

### Execution Corrections & Cross-Fiber Addendum (2026-11-29)

**Corrections found while executing (all machine-checked):**
1. **`B-29` needs `0 ≤ α`.** As originally stated (`∀ α β : ℝ`) it is false: `g = 0`, `α = -10`, `β = 1` decreases on both `2^29 - 1` and `715,827,881`. Proved form: `no_streak_burnout_popcount_lyapunov_above_134m` (`∀ m ≥ 14`, `Monotone g`, `α ≥ 0`, any `β`); `α < 0` is recorded as the escape direction.
2. **Whip family threshold is `m ≥ 14`, not `m ≥ 13`:** `M_13 = 2^27 - 1` lies just below the floor.
3. **Overflow of the `2,904` survivors is uniform:** `t ≤ sumSyracuseVal t r` for every odd `r`, so `exists_first_overflow` holds for all odd residues and all `W ≥ 1` (no table check).
4. **`93.95%` is `492,557 / 524,288 = 0.93948…`** (rounded).
5. **Milestone 5 is stronger than planned:** `SieveFloor (2^28)` closes `m ≤ 29` (`ExcursionCascade28Cond.lean`), not only `m ≤ 28`; `check_cascade_m.py`'s single-threshold model is pessimistic at `m = 29`.
6. **Ternary `2`-digit invariance** is stated in map form and in the trajectory form `base3Count2 (2 * x (t + 1)) = base3Count2 (x t)` (the map form alone is an identity in `n`).
7. **Height bound** uses the weighted loop carries `(mixedBkCarryPoly S w x).eval 1` (exact), split as a generic lemma in `CollatzAnalytic` plus the cycle corollary in `CollatzSynthesis`.

**Architectural directive (6 objects → 3 coupled fibre systems):**
- **Bridge 1 (#1 + #4) — done:** `signed_stokes_unit_projection`, `signed_stokes_closed_cycle_unit_conservation`, `signed_stokes_mixed_partial_one_one`, `signed_stokes_closed_cycle_mixed_partial`, `signed_stokes_col_odd_step_base2_balance`, `signed_stokes_row_base3_kummer_balance`, and `signed_stokes_orbit_tiling_derives_joint_23_cycle_conservation` (deriving `unweightedBkCarrySum` / `base3DoubleCarries` directly from the 2D `(2, 3)` Stokes `(1, 1)` projection on an orbit tiling).
- **Bridge 2 (#2 + #3 + #5) — done (4-foil complete):** `cycle_galois_sunit_operator` paired with `bridge2_ghost_five_sevenths_foil` (`ℤ[1/6]` ghost `-5/7` on `ghostWord57`).
- **Bridge 3 (#1 + #6 + `3^t`-adic ancestor filter) — done (`mod 3`, `mod 3^t`, and `mod 9`):** `overflow_transducer_commutes_iterExact`, `syracuse_ancestor_mod_three`, `mersenne_ancestor_filter`, `iterSyracuse_ancestor_mod_three_pow`, `mersenne_two_step_ancestor_mod_nine`, `mersenne_v2_two_orphan_mod_six` (`B ≡ 3 (mod 6)` impossible for `v₂ = 2`), and `mersenne_v2_two_v1_parity` (`v₁` parity forced by `B mod 6 ∈ {1, 5}`).
- **Reproducibility gap — closed:** `simulations/discovery/six_objects_v6_lab.py --emit-lean` deterministically emits both `CollatzLean/AdaptiveCarrySieve20Cert.lean` and `CollatzLean/AdaptiveCarrySieve20.lean` (`emit_sieve20_lean`).
- **Phase 65 candidate:** backward / bidirectional 3-adic ancestor transfer automaton (the only proposed 7th object).
- **Phase 65 outcome:** tested and closed as barrier `B-31` (`overflow_output_surjective`); the lock lemma `overflow_output_mod_three_pow_lock` is kept. See the Phase 65 row in `notes/COLLATZ_PLAN.md`.

<!-- APAF Bioinformatics | carry_wang_system_v6_plan.md | Approved | 2026-11-29 -->
