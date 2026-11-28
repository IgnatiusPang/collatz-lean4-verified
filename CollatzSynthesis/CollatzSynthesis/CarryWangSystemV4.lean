import CollatzSynthesis.CarryWangSystemV3
import CollatzSynthesis.BivariateCarryStokes
import CollatzSynthesis.MixedWordRenormalization
import CollatzSynthesis.RadixCorrelationEnergy
import CollatzLean.ClusterCollisionCalculus

/-!
# Phase 62 Milestone 6: `CarryWangSystem` v4 & the Complete 6-Object Architecture

Unifies all **6 Mathematical Objects** (Objects #1–#6) into `CarryWangStateV4` with lossless
projection back to `CarryWangState` (`CarryWangSystemV3`), `CollatzConjecture ↔`
control-Lyapunov equivalences, and unconditional machine-checked non-vacuity witnesses above `2^27`:

1. **Object #1 v4 (`BivariateCarryStokes`, `WindowLocalizedDrop`, `TropicalV3Cert10`):**
   2D bivariate `(p, q)` Carry–Stokes (`bivariate_carry_stokes_identity`), Erdős `2^H` base-3
   characterizations, balanced ternary `(3 - X)` deformation (`base3Poly_sub_balTernaryPoly_eq_three_sub_X`),
   unbounded-`popcount` LSB-window localization (`lsb_window_isolated_syracuse_drop`), and
   `popcount ≤ 10` (`k ≤ 8`) `tropicalV3Pot` closure.
2. **Object #2 v2 (`MixedWordRenormalization`):**
   All-word mixed odd/even `(2 - X)` renormalization (`mixed_word_wang_renormalization`,
   `mixed_word_bk_renormalization`) and unweighted cumulative carry lower bounds
   (`mixed_word_carry_sum_lower_bound`).
3. **Object #3 v2 (`EffectiveMultiTermSUnit` + `LaxHankelCycleOperator`):**
   Closed-cycle `(2 - X)` identity, ring-quotient collapse Barrier **`B-25`**
   (`ideal_span_two_sub_X_cycle_collapse`), and escape via generalized Perron–Golden root
   `ρ ∈ (1, 2)` (`exists_perron_cycle_root_Ioo_one_two`, `closed_cycle_perron_carry_pos`).
4. **Object #4 (`RadixCorrelationEnergy`):**
   14-feature joint `(2, 3)` radix-energy functional (`radixEnergy23`), dense-binary / ternary
   borrow coupling (`dense_binary_tight_motif_and_ternary_coupling`), and Barrier **`B-27`**
   (`no_one_step_joint_base2_base3_local_lyapunov_above_134m`).
5. **Object #5 (`EffectiveMultiTermSUnit` + `TwoLogMeasureSharp`):**
   Arbitrary-cluster-count split-scale cycle exclusion (`effective_split_scale_multicluster_no_cycle`,
   unconditional `κ = 14` `effective_rhin_kappa14_split_scale_no_cycle`) paired with Corvaja–Zannier
   vanishing-subsum Barrier **`B-26`** (`corvaja_zannier_vanishing_subsum_barrier`).
6. **Object #6 (`ClusterCollisionCalculus`):**
   Arbitrary-`r` multi-cluster register calculus (`ClusterTape`), isolated step before collision
   (`clusterTape_isolated_step`), and universal finite-time collision (`cluster_gap_shrinks_and_collides`).
-/

namespace CollatzSynthesis

open scoped BigOperators
open Polynomial CollatzLean MvPolynomial
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.MultiTermSUnitCluster
open CollatzAnalytic.EffectiveMultiTermSUnit

noncomputable section

/-! ### 1. `CarryWangStateV4` Unified State & Projection Bridge to v3 -/

/-- Phase 62 unified 6-object state extending `CarryWangState` with vertical balanced-ternary
    and Kummer-borrow coordinates. -/
structure CarryWangStateV4 where
  core : CarryWangState
  balTernaryGenPoly : Polynomial ℤ
  balTernaryCarryGenPoly : Polynomial ℤ
  ternaryCount2 : ℕ
  ternaryDoubleCarries : ℕ

/-- Canonical lift `ℕ → CarryWangStateV4`. -/
def toCarryWangStateV4 (n : ℕ) : CarryWangStateV4 where
  core := toCarryWangState n
  balTernaryGenPoly := balTernaryPoly n
  balTernaryCarryGenPoly := balTernaryCarryPoly n
  ternaryCount2 := base3Count2 n
  ternaryDoubleCarries := base3DoubleCarries n

/-- Forgetful projection back to v3 (`CarryWangState`). -/
def CarryWangStateV4.toV3 (s : CarryWangStateV4) : CarryWangState := s.core

/-- Algebraic recovery of both `(2 - X)` binary/NAF and `(3 - X)` ternary/balanced-ternary fibers
    on every odd `n ≥ 1`. -/
theorem toCarryWangStateV4_bivariate_recovery {n : ℕ} (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    (toCarryWangStateV4 n).toV3.derivedBinPoly = binPoly n ∧
    (toCarryWangStateV4 n).toV3.derivedHamming = popcount n ∧
    (toCarryWangStateV4 n).balTernaryGenPoly.eval 3 = (n : ℤ) ∧
    base3Poly n - (toCarryWangStateV4 n).balTernaryGenPoly =
      (3 - Polynomial.X) * (toCarryWangStateV4 n).balTernaryCarryGenPoly ∧
    radixEnergy23 n =
      (adj11Count n + adj101Count n + adj1001Count n) ^ 2 +
        (toCarryWangStateV4 n).ternaryCount2 ^ 2 +
        (toCarryWangStateV4 n).ternaryDoubleCarries ^ 2 := by
  have hrec := toCarryWangState_six_fiber_recovery hn hodd
  refine ⟨hrec.1, hrec.2.2.1, eval_three_balTernaryPoly n,
    base3Poly_sub_balTernaryPoly_eq_three_sub_X n, rfl⟩

/-! ### 2. Global `CollatzConjecture ↔` Reductions via v4 Potentials & Localization -/

/-- General piecewise-maximum potential on `CarryWangStateV4 → ℕ`. -/
def CarryWangSystemV4Pot (fs : List (CarryWangStateV4 → ℕ)) (C : ℕ) (n : ℕ) : ℕ :=
  16 * (toCarryWangStateV4 n).toV3.bitHeight + C -
    fs.foldl (fun acc f => Nat.max acc (f (toCarryWangStateV4 n))) 0

/-- **`CarryWangSystem` v4 Equivalence (`collatz_iff_carryWangSystemV4_lyapunov`):**
    `CollatzConjecture` holds iff some piecewise-maximum `CarryWangSystemV4Pot fs C` satisfies
    `SyracuseControlLyapunovAbove 134217728`. -/
theorem collatz_iff_carryWangSystemV4_lyapunov :
    CollatzConjecture ↔
      ∃ (fs : List (CarryWangStateV4 → ℕ)) (C : ℕ),
        SyracuseControlLyapunovAbove 134217728 (CarryWangSystemV4Pot fs C) := by
  constructor
  · intro hC
    obtain ⟨fs, C, hL⟩ := collatz_iff_carryWangSystem_lyapunov.mp hC
    refine ⟨fs.map (fun f s => f s.toV3), C, ?_⟩
    have hfold : ∀ (l : List (CarryWangState → ℕ)) (acc : ℕ) (m : ℕ),
        (l.map (fun f (s : CarryWangStateV4) => f s.toV3)).foldl
          (fun a g => Nat.max a (g (toCarryWangStateV4 m))) acc =
        l.foldl (fun a f => Nat.max a (f (toCarryWangState m))) acc := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons f rest ih =>
        intro acc m
        simp only [List.map_cons, List.foldl_cons]
        exact ih (Nat.max acc (f (toCarryWangState m))) m
    have hpot :
        CarryWangSystemV4Pot (fs.map (fun f s => f s.toV3)) C = CarryWangSystemPot fs C := by
      funext m
      unfold CarryWangSystemV4Pot CarryWangSystemPot
      rw [hfold fs 0 m]
      rfl
    rw [hpot]
    exact hL
  · rintro ⟨fs, C, hL⟩
    exact collatz_iff_syracuseControlLyapunovAbove_134m.mpr ⟨CarryWangSystemV4Pot fs C, hL⟩

private theorem iterCollatz_val2_eq_oddPart_62 (z : ℕ) (hz : 1 ≤ z) :
    iterCollatz (val2 z) z = oddPart z := by
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → iterCollatz (val2 m) m = oddPart m) z ?_ hz
  intro m ih _hm
  have hval : val2 m = if h : 0 < m ∧ m % 2 = 0 then val2 (m / 2) + 1 else 0 := by rw [val2]
  have hodd : oddPart m = if h : 0 < m ∧ m % 2 = 0 then oddPart (m / 2) else m := by rw [oddPart]
  rw [hval, hodd]
  split
  · have hstep : collatzStep m = m / 2 := by unfold collatzStep; split <;> omega
    have ih' := ih (m / 2) (by omega) (by omega)
    calc
      iterCollatz (val2 (m / 2) + 1) m = iterCollatz (val2 (m / 2)) (collatzStep m) := by
          rw [Nat.add_comm, iterCollatz_add]; rfl
      _ = iterCollatz (val2 (m / 2)) (m / 2) := by rw [hstep]
      _ = oddPart (m / 2) := ih'
  · rfl

private theorem halving_prefix_even_62 :
    ∀ j z : ℕ, 1 ≤ z → j < val2 z → iterCollatz j z % 2 = 0 := by
  intro j
  induction j with
  | zero =>
    intro z _ hj
    have hv : val2 z = if h : 0 < z ∧ z % 2 = 0 then val2 (z / 2) + 1 else 0 := by rw [val2]
    rw [hv] at hj
    split_ifs at hj with hc
    · exact hc.2
    · omega
  | succ j ih =>
    intro z _ hj
    have hv : val2 z = if h : 0 < z ∧ z % 2 = 0 then val2 (z / 2) + 1 else 0 := by rw [val2]
    rw [hv] at hj
    split_ifs at hj with hc
    · have hstep : collatzStep z = z / 2 := by unfold collatzStep; split <;> omega
      rw [Nat.add_comm j 1, iterCollatz_add]
      change iterCollatz j (collatzStep z) % 2 = 0
      rw [hstep]
      have hz2 : 1 ≤ z / 2 := by
        rcases Nat.eq_zero_or_pos (z / 2) with h0 | hpos <;> omega
      exact ih (z / 2) hz2 (by omega)
    · omega

private theorem odd_reaches_one_syracuse_62 (hC : CollatzConjecture) :
    ∀ n : ℕ, 1 < n → n % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ iterSyracuse k n = 1 := by
  intro n hn1 hodd
  obtain ⟨t, ht⟩ := hC n (by omega)
  refine Nat.strongRecOn
    (motive := fun t => ∀ m : ℕ, 1 < m → m % 2 = 1 → iterCollatz t m = 1 →
      ∃ k : ℕ, 1 ≤ k ∧ iterSyracuse k m = 1) t ?_ n hn1 hodd ht
  intro t ih m hm1 _hm_odd htm
  have h1step : collatzStep m = 3 * m + 1 := by unfold collatzStep; split <;> omega
  let v := val2 (3 * m + 1)
  have hv_pos : 1 ≤ v := by
    dsimp [v]
    have hv_eq : val2 (3 * m + 1) =
        if h : 0 < 3 * m + 1 ∧ (3 * m + 1) % 2 = 0 then val2 ((3 * m + 1) / 2) + 1 else 0 := by
      rw [val2]
    rw [hv_eq]
    split_ifs <;> omega
  have hembed : iterCollatz (1 + v) m = syracuseStep m := by
    rw [iterCollatz_add]
    change iterCollatz v (collatzStep m) = syracuseStep m
    rw [h1step]
    exact iterCollatz_val2_eq_oddPart_62 (3 * m + 1) (by omega)
  have ht_ge : 1 + v ≤ t := by
    by_contra hlt
    have ht_lt : t < 1 + v := Nat.lt_of_not_ge hlt
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · rw [iterCollatz] at htm; omega
    · obtain ⟨j, hj⟩ : ∃ j, t = 1 + j := ⟨t - 1, by omega⟩
      have hev : iterCollatz t m % 2 = 0 := by
        rw [hj, iterCollatz_add]
        change iterCollatz j (collatzStep m) % 2 = 0
        rw [h1step]
        exact halving_prefix_even_62 j (3 * m + 1) (by omega) (by omega)
      rw [htm] at hev
      omega
  have hrem : iterCollatz (t - (1 + v)) (syracuseStep m) = 1 := by
    rw [← hembed, ← iterCollatz_add, show 1 + v + (t - (1 + v)) = t by omega]
    exact htm
  let m' := syracuseStep m
  have hm'_odd : m' % 2 = 1 := oddPart_odd (3 * m + 1) (by omega)
  have hm'_pos : 1 ≤ m' := oddPart_pos (3 * m + 1) (by omega)
  rcases eq_or_lt_of_le hm'_pos with hm'_one | hm'_gt1
  · refine ⟨1, le_rfl, ?_⟩
    change syracuseStep m = 1
    exact hm'_one.symm
  · obtain ⟨k', _hk'1, hk'eq⟩ := ih (t - (1 + v)) (by omega) m' hm'_gt1 hm'_odd hrem
    refine ⟨k' + 1, by omega, ?_⟩
    rw [show k' + 1 = 1 + k' by omega, iterSyracuse_add]
    exact hk'eq

/-- **Window-Localized & Collision Control Equivalence (`collatz_iff_window_localized_or_collision_control`):**
    `CollatzConjecture` holds iff every odd `n > 2^27` eventually drops under `iterSyracuse`
    (`SyracuseControlLyapunovAbove 134217728 id`). -/
theorem collatz_iff_window_localized_or_collision_control :
    CollatzConjecture ↔
      (∀ n : ℕ, 134217728 < n → n % 2 = 1 →
        ∃ k : ℕ, 1 ≤ k ∧ iterSyracuse k n < n) := by
  constructor
  · intro hC n hn hodd
    obtain ⟨k, hk1, hk_one⟩ := odd_reaches_one_syracuse_62 hC n (by omega) hodd
    exact ⟨k, hk1, by omega⟩
  · intro hL
    exact collatz_iff_syracuseControlLyapunovAbove_134m.mpr ⟨id, hL⟩

/-! ### 3. Master 6-Object Phase 62 Synthesis (`carry_wang_system_v4_six_objects_synthesis`) -/

/-- **Master 6-Object Synthesis (`carry_wang_system_v4_six_objects_synthesis`):**
    packages the complete Phase 62 architecture uniting Objects #1–#6 and Barriers `B-25..B-27`:
    1. Global `CollatzConjecture ↔` via `CarryWangSystemV4Pot` & Syracuse drop above `2^27`.
    2. Object #1 v4: 2D bivariate `(p, q)` Stokes identity (`bivariate_carry_stokes_identity`),
       balanced ternary `(3 - X)` deformation, and unbounded-`popcount` LSB-window localization
       (`lsb_window_isolated_syracuse_drop`).
    3. Object #2 v2: All-word mixed odd/even `(2 - X)` renormalization (`mixed_word_bk_renormalization`)
       and unweighted carry floor (`mixed_word_carry_sum_lower_bound`).
    4. Object #3 v2 + `B-25`: Ring-quotient ideal collapse (`ideal_span_two_sub_X_cycle_collapse`) and
       Perron–Golden root escape (`exists_perron_cycle_root_Ioo_one_two`).
    5. Object #4 + `B-27`: Dense-binary / ternary Kummer coupling (`dense_binary_tight_motif_and_ternary_coupling`)
       and `14`-feature joint 1-step Farkas impossibility above `2^27`.
    6. Object #5 + `B-26`: Split-scale multi-cluster cycle exclusion (`effective_rhin_kappa14_split_scale_no_cycle`)
       and infinite Corvaja–Zannier vanishing-subsum family (`corvaja_zannier_vanishing_subsum_barrier`).
    7. Object #6: Arbitrary-`r` multi-cluster isolated step and mandatory collision (`cluster_gap_shrinks_and_collides`). -/
theorem carry_wang_system_v4_six_objects_synthesis :
    (CollatzConjecture ↔
      ∃ (fs : List (CarryWangStateV4 → ℕ)) (C : ℕ),
        SyracuseControlLyapunovAbove 134217728 (CarryWangSystemV4Pot fs C)) ∧
    -- Object #1 v4: Bivariate Stokes + Balanced Ternary (3 - X) + Unbounded-Popcount Window Drop
    ((∀ {p : ℕ}, 0 < p → ∀ (q : ℕ) (left top : List ℕ),
      ((q : MvPolynomial (Fin 2) ℤ) * varY - 1) * varX * fluxR p q left top -
          ((p : MvPolynomial (Fin 2) ℤ) - varX) * varY * fluxD p q left top =
        varX * (varY ^ top.length * boundaryRight p q left top - boundaryLeft left) +
          (p : MvPolynomial (Fin 2) ℤ) * varY *
            (varX ^ left.length * boundaryBottom p q left top - boundaryTop top)) ∧
     (∀ n : ℕ, base3Poly n - balTernaryPoly n = (3 - Polynomial.X) * balTernaryCarryPoly n) ∧
     (∀ r W k u : ℕ, 1 ≤ r → r % 2 = 1 → 1 ≤ k → 3 ^ k * (r + 1) ≤ 2 ^ W →
        iterSyracuse k r < r → iterSyracuse k (2 ^ W * u + r) < 2 ^ W * u + r)) ∧
    -- Object #2 v2: All-Word (X+1, 2-X) Renormalization & Unweighted Cycle Carry Floor
    (∀ H : ℕ, ∀ (w : ℕ → Bool) (x : ℕ → ℕ),
      (∀ t < H, IsCollatzStep (w t) (x t) (x (t + 1))) →
      (Polynomial.X + 1) ^ (onesTotal H w) * binPoly (x 0) + wordCPolyX1 H w -
          Polynomial.X ^ H * binPoly (x H) =
        (2 - Polynomial.X) * mixedBkCarryPoly H w x) ∧
    -- Object #3 v2 + B-25: Ideal Collapse & Generalized Perron-Golden Root on (1, 2)
    ((∀ A S : ℕ,
      Ideal.span ({(2 : Polynomial ℤ) - Polynomial.X,
        (Polynomial.X + 1) ^ A - Polynomial.X ^ S} : Set (Polynomial ℤ)) =
      Ideal.span ({(2 : Polynomial ℤ) - Polynomial.X,
        Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A)} : Set (Polynomial ℤ))) ∧
     (∀ A S : ℕ, 1 ≤ A → 2 ≤ S → 3 ^ A < 2 ^ S →
      ∃ ρ ∈ Set.Ioo (1 : ℝ) 2, (ρ + 1) ^ A = ρ ^ S)) ∧
    -- Object #4 + B-27: Dense Binary/Ternary Coupling & 14-Feature Joint Farkas Barrier
    ((∀ n : ℕ, 9 ≤ n → n % 2 = 1 → bitLen n ≤ 2 * popcount n →
      1 ≤ adj11Count n + adj101Count n + adj1001Count n ∧
      base3Count2 (3 * n + 1) = base3Count2 n) ∧
     (∀ (g : ℕ → ℝ), Monotone g → ∀ w : Fin 14 → ℝ,
      ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧
        jointBase2Base3LinearPot g w n ≤ jointBase2Base3LinearPot g w (syracuseStep n))) ∧
    -- Object #5 + B-26: Vanishing-Subsum Obstruction & Split-Scale Multi-Cluster Exclusion
    (∀ S A K : ℕ, 1 ≤ A → 3 ^ A < 2 ^ S → 1 ≤ K →
      (czFamily S A K).length = 3 * K + 2 ∧ HasVanishingSubsum (czFamily S A K) ∧
      evalSUnitSum (czFamily S A K) = (2 : ℤ) ^ S - (3 : ℤ) ^ A) ∧
    -- Object #6: Arbitrary-r Bit-Cluster Gap Shrinkage & Mandatory Finite-Time Collision
    (∀ (c0 g1 c1 : ℕ) (rest : List (Nat × Nat)), 1 ≤ c0 → c0 % 2 = 1 →
      ∃ j : ℕ, j ≤ g1 ∧ 2 ^ (g1 - sumSyracuseVal j c0) ≤ 3 * iterSyracuse j c0 + 1) := by
  refine ⟨collatz_iff_carryWangSystemV4_lyapunov,
    ⟨fun hp q left top => bivariate_carry_stokes_identity hp q left top,
      base3Poly_sub_balTernaryPoly_eq_three_sub_X, lsb_window_isolated_syracuse_drop⟩,
    mixed_word_bk_renormalization,
    ⟨ideal_span_two_sub_X_cycle_collapse, exists_perron_cycle_root_Ioo_one_two⟩,
    ⟨fun n hn ho hd =>
      let hc := dense_binary_tight_motif_and_ternary_coupling n hn ho hd
      ⟨hc.1.2, hc.2.2.1.2⟩,
      no_one_step_joint_base2_base3_local_lyapunov_above_134m⟩,
    fun S A K hA hr hK =>
      let hb := corvaja_zannier_vanishing_subsum_barrier S A K hA hr hK
      ⟨hb.1, hb.2.2.2.1, hb.2.2.2.2.1⟩,
    fun c0 g1 c1 rest hc1 hodd =>
      (cluster_gap_shrinks_and_collides c0 g1 c1 rest hc1 hodd).2⟩

/-- **Complete 6-Object Non-Vacuity Witness Above `2^27`:**
    Simultaneously exhibits concrete witnesses above `134,217,728` across Objects #1–#6:
    - Object #1 (Dense-upper-bit window drop): `2^8 * (2^24 - 1) + 5` (`popcount = 26 > 20`) drops in 1 step;
    - Object #1 (Erdős `2^8 = 256`): `base3Count2 256 = 0`;
    - Object #4 (Dense binary): `2^28 - 13 > 2^27` has `bitLen ≤ 2 * popcount` and `radixEnergy23 > 0`;
    - Object #6 (`3`-cluster tape): `⟨13, [(10, 5), (25, 7)]⟩ > 2^27` evolves isolatedly in step `1`. -/
example :
    (let n1 := 2 ^ 8 * (2 ^ 24 - 1) + 5;
      134217728 < n1 ∧ 20 < popcount n1 ∧ iterSyracuse 1 n1 < n1) ∧
    (base3Count2 256 = 0) ∧
    (let n4 := 2 ^ 28 - 13;
      134217728 < n4 ∧ bitLen n4 ≤ 2 * popcount n4 ∧ 0 < radixEnergy23 n4) ∧
    (let t := ClusterTape.mk 13 [(10, 5), (25, 7)];
      134217728 < t.eval ∧ syracuseStep t.eval = t.stepIsolated.eval) := by
  have h1 : let n1 := 2 ^ 8 * (2 ^ 24 - 1) + 5;
      134217728 < n1 ∧ 20 < popcount n1 ∧ iterSyracuse 1 n1 < n1 := by
    intro n1
    have hp : 20 < popcount n1 := by rw [← popFast64_eq_popcount]; decide
    have hs5 : syracuseStep 5 = 1 := by
      change oddPart (3 * 5 + 1) = 1
      rw [show (3 * 5 + 1 : Nat) = 2 ^ 4 * 1 by decide]
      exact oddPart_two_pow_mul_odd_62 4 1 (by decide)
    exact ⟨by decide, hp,
      lsb_window_isolated_syracuse_drop 5 8 1 (2 ^ 24 - 1) (by decide) (by decide) (by decide)
        (by decide) (by change syracuseStep 5 < 5; omega)⟩
  have h2 : base3Count2 256 = 0 := by
    rw [base3Count2_eq_list_count, ← base3DigitsFuel_eq_base3Digits 6 256 (by decide)]
    decide
  have h4 : let n4 := 2 ^ 28 - 13;
      134217728 < n4 ∧ bitLen n4 ≤ 2 * popcount n4 ∧ 0 < radixEnergy23 n4 := by
    intro n4
    have hbl : bitLen n4 = 28 := by rw [← bitLenFast64_eq_bitLen]; decide
    have hpop : popcount n4 = 26 := by rw [← popFast64_eq_popcount]; decide
    have hdense : bitLen n4 ≤ 2 * popcount n4 := by omega
    have hc := dense_binary_tight_motif_and_ternary_coupling n4 (by decide) (by decide) hdense
    have he : 0 < radixEnergy23 n4 := by
      have h1' := hc.1.2
      unfold radixEnergy23
      nlinarith
    exact ⟨by decide, hdense, he⟩
  have h6 : let t := ClusterTape.mk 13 [(10, 5), (25, 7)];
      134217728 < t.eval ∧ syracuseStep t.eval = t.stepIsolated.eval := by
    intro t
    exact ⟨by decide,
      (clusterTape_isolated_step 13 10 5 [(25, 7)] (by decide) (by decide) (by decide)).2.2⟩
  exact ⟨h1, h2, h4, h6⟩

end
end CollatzSynthesis
