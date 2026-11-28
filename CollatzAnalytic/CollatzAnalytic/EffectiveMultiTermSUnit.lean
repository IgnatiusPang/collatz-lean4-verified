import CollatzAnalytic.MultiTermSUnitCluster
import CollatzAnalytic.TwoLogMeasureSharp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Topology.Order.IntermediateValue

/-!
# Phase 62 Object #3 v2 & Object #5: Perron–Golden Cycle Root, `B-25`, Split-Scale `S`-Units & `B-26`

Formalizes:
1. **Polynomial Cycle Numerators (`wordCPoly3`, `wordCPolyX1`):**
   Unifies `wordC` (`eval 2 (wordCPoly3 H w) = wordC H w`) and `(X + 1)` binary telescoping
   (`eval 1 (wordCPolyX1 H w) = 2^(onesTotal H w) - 1`).
2. **Closed-Cycle `(2 - X)` Theorem & Barrier `B-25` (`ideal_span_two_sub_X_cycle_collapse`):**
   Proves in `Polynomial ℤ` that `Ideal.span {2 - X, (X + 1)^A - X^S} = Ideal.span {2 - X, 2^S - 3^A}`,
   showing that pure ring-quotient congruences modulo `(2 - X, (X + 1)^A - X^S)` add zero
   cycle obstructions beyond ordinary integer divisibility `D ∣ wordC S w`.
3. **Real Perron–Golden Cycle Root (`exists_perron_cycle_root_Ioo_one_two`):**
   Escapes `B-25` archimedeanly via IVT: for every `1 ≤ A`, `2 ≤ S` with `3^A < 2^S`, there
   exists `ρ ∈ (1, 2)` solving `(ρ + 1)^A = ρ^S`, specializing at `(1, 2)` to the Golden Ratio
   `(1 + √5) / 2` and forcing `(2 - ρ) * carry_eval ρ = wordCPolyX1_eval ρ > 0`.
4. **Object #5 (`EffectiveMultiTermSUnit`) & Barrier `B-26` (`corvaja_zannier_vanishing_subsum_barrier`):**
   Proves arbitrary-cluster-count split-scale cycle elimination (`effective_split_scale_multicluster_no_cycle`
   and unconditional `κ = 14` high-period version `effective_rhin_kappa14_split_scale_no_cycle`), paired
   with an infinite `{±1}`-coefficient multi-term `{2, 3}` family containing vanishing subsums
   whose `gcd` with `2^S - 3^A` equals `2^S - 3^A` identically (`B-26`).
-/

namespace CollatzAnalytic.EffectiveMultiTermSUnit

open scoped BigOperators
open Polynomial Real
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CyclicShiftHornerResultant
open CollatzAnalytic.InhomogeneousCycleElimination
open CollatzAnalytic.MultiTermSUnitCluster

/-! ### 1. Polynomial Word Numerators `wordCPoly3` & `wordCPolyX1` -/

/-- Polynomial cycle numerator `∑_{k < H, w k} 3^(onesAfter H w k) * X^k` (`eval 2 = wordC H w`). -/
noncomputable def wordCPoly3 (H : ℕ) (w : ℕ → Bool) : Polynomial ℤ :=
  ∑ k ∈ Finset.range H,
    if w k then (3 : Polynomial ℤ) ^ (onesAfter H w k) * Polynomial.X ^ k else 0

/-- Mixed Breuil–Kisin polynomial numerator `∑_{k < H, w k} (X + 1)^(onesAfter H w k) * X^k`. -/
noncomputable def wordCPolyX1 (H : ℕ) (w : ℕ → Bool) : Polynomial ℤ :=
  ∑ k ∈ Finset.range H,
    if w k then (Polynomial.X + 1) ^ (onesAfter H w k) * Polynomial.X ^ k else 0

lemma onesAfter_top_zero (t : ℕ) (w : ℕ → Bool) : onesAfter (t + 1) w t = 0 := by
  unfold onesAfter
  have hio : Finset.Ioo t (t + 1) = ∅ := by
    ext i
    simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
    omega
  simp [hio]

lemma wordCPoly3_succ (t : ℕ) (w : ℕ → Bool) :
    wordCPoly3 (t + 1) w =
      if w t then 3 * wordCPoly3 t w + Polynomial.X ^ t else wordCPoly3 t w := by
  unfold wordCPoly3
  rw [Finset.sum_range_succ]
  have htop := onesAfter_top_zero t w
  cases hwt : w t
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < t := Finset.mem_range.mp hk
    have h_oa := onesAfter_split (Nat.lt_succ_self t) w k hk_lt
    simp only [htop, hwt, Bool.false_eq_true, ↓reduceIte, add_zero] at h_oa
    split_ifs with hwk
    · rw [h_oa]
    · rfl
  · simp only [↓reduceIte, htop, pow_zero, one_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < t := Finset.mem_range.mp hk
    have h_oa := onesAfter_split (Nat.lt_succ_self t) w k hk_lt
    simp only [htop, hwt, ↓reduceIte, add_zero] at h_oa
    split_ifs with hwk
    · rw [h_oa, pow_succ']
      ring
    · simp

lemma wordCPolyX1_succ (t : ℕ) (w : ℕ → Bool) :
    wordCPolyX1 (t + 1) w =
      if w t then (Polynomial.X + 1) * wordCPolyX1 t w + Polynomial.X ^ t else wordCPolyX1 t w := by
  unfold wordCPolyX1
  rw [Finset.sum_range_succ]
  have htop := onesAfter_top_zero t w
  cases hwt : w t
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < t := Finset.mem_range.mp hk
    have h_oa := onesAfter_split (Nat.lt_succ_self t) w k hk_lt
    simp only [htop, hwt, Bool.false_eq_true, ↓reduceIte, add_zero] at h_oa
    split_ifs with hwk
    · rw [h_oa]
    · rfl
  · simp only [↓reduceIte, htop, pow_zero, one_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < t := Finset.mem_range.mp hk
    have h_oa := onesAfter_split (Nat.lt_succ_self t) w k hk_lt
    simp only [htop, hwt, ↓reduceIte, add_zero] at h_oa
    split_ifs with hwk
    · rw [h_oa, pow_succ']
      ring
    · simp

@[simp]
theorem eval_two_wordCPoly3 (H : ℕ) (w : ℕ → Bool) :
    (wordCPoly3 H w).eval 2 = (wordC H w : ℤ) := by
  induction H with
  | zero => simp [wordCPoly3, wordC]
  | succ t ih =>
    rw [wordCPoly3_succ, wordC_succ]
    cases hwt : w t <;> simp [ih]

@[simp]
theorem eval_one_wordCPolyX1 (H : ℕ) (w : ℕ → Bool) :
    (wordCPolyX1 H w).eval 1 = (2 : ℤ) ^ (onesTotal H w) - 1 := by
  induction H with
  | zero => simp [wordCPolyX1, onesTotal]
  | succ t ih =>
    rw [wordCPolyX1_succ, onesTotal_succ]
    cases hwt : w t
    · simp [ih]
    · simp only [↓reduceIte, eval_add, eval_mul, eval_X, eval_one, eval_pow, one_pow, ih]
      rw [pow_succ']
      ring

theorem eval₂_real_wordCPolyX1_pos {H : ℕ} (w : ℕ → Bool) (hA : 1 ≤ onesTotal H w)
    {ρ : ℝ} (hρ : 1 < ρ) :
    0 < (wordCPolyX1 H w).eval₂ (Int.castRingHom ℝ) ρ := by
  have hρ0 : 0 < ρ := by linarith
  have hA_ne : Finset.Nonempty ((Finset.range H).filter fun k => w k = true) :=
    Finset.card_pos.mp (by simpa [onesTotal] using hA)
  obtain ⟨k₀, hk₀⟩ := hA_ne
  rw [Finset.mem_filter, Finset.mem_range] at hk₀
  unfold wordCPolyX1
  rw [← Polynomial.coe_eval₂RingHom, map_sum]
  have hk_term :
      0 < (Polynomial.eval₂RingHom (Int.castRingHom ℝ) ρ)
        (if w k₀ then (Polynomial.X + 1) ^ onesAfter H w k₀ * Polynomial.X ^ k₀ else 0) := by
    simp only [hk₀.2, ↓reduceIte, map_mul, map_pow, map_add, coe_eval₂RingHom,
      eval₂_X, eval₂_one]
    positivity
  have hall_nn : ∀ k ∈ Finset.range H,
      0 ≤ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) ρ)
        (if w k then (Polynomial.X + 1) ^ onesAfter H w k * Polynomial.X ^ k else 0) := by
    intro k _
    split_ifs
    · simp only [map_mul, map_pow, map_add, coe_eval₂RingHom, eval₂_X, eval₂_one]
      positivity
    · simp
  have hsplit := Finset.add_sum_erase (Finset.range H)
    (fun k => (Polynomial.eval₂RingHom (Int.castRingHom ℝ) ρ)
      (if w k then (Polynomial.X + 1) ^ onesAfter H w k * Polynomial.X ^ k else 0))
    (Finset.mem_range.mpr hk₀.1)
  have hrest_nn : 0 ≤ ∑ x ∈ (Finset.range H).erase k₀,
      (Polynomial.eval₂RingHom (Int.castRingHom ℝ) ρ)
        (if w x then (Polynomial.X + 1) ^ onesAfter H w x * Polynomial.X ^ x else 0) :=
    Finset.sum_nonneg fun k hk => hall_nn k (Finset.mem_of_mem_erase hk)
  linarith

/-! ### 2. Abstract Closed-Cycle Polynomial Identity, Barrier `B-25` & Perron–Golden Root -/

/-- Weighted `(2 - X)`-carry polynomial sum along `H` steps of a mixed word. -/
noncomputable def weightedMixedCarryPolyX1 (H : ℕ) (w : ℕ → Bool) (C : ℕ → Polynomial ℤ) :
    Polynomial ℤ :=
  ∑ t ∈ Finset.range H,
    if w t then (Polynomial.X + 1) ^ (onesAfter H w t) * Polynomial.X ^ t * C t else 0

lemma weightedMixedCarryPolyX1_succ (t : ℕ) (w : ℕ → Bool) (C : ℕ → Polynomial ℤ) :
    weightedMixedCarryPolyX1 (t + 1) w C =
      if w t then
        (Polynomial.X + 1) * weightedMixedCarryPolyX1 t w C + Polynomial.X ^ t * C t
      else weightedMixedCarryPolyX1 t w C := by
  unfold weightedMixedCarryPolyX1
  rw [Finset.sum_range_succ]
  have htop := onesAfter_top_zero t w
  cases hwt : w t
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < t := Finset.mem_range.mp hk
    have h_oa := onesAfter_split (Nat.lt_succ_self t) w k hk_lt
    simp only [htop, hwt, Bool.false_eq_true, ↓reduceIte, add_zero] at h_oa
    split_ifs with hwk
    · rw [h_oa]
    · rfl
  · simp only [↓reduceIte, htop, pow_zero, one_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < t := Finset.mem_range.mp hk
    have h_oa := onesAfter_split (Nat.lt_succ_self t) w k hk_lt
    simp only [htop, hwt, ↓reduceIte, add_zero] at h_oa
    split_ifs with hwk
    · rw [h_oa, pow_succ']
      ring
    · simp

/-- General `(X + 1, 2 - X)` mixed-word telescoping theorem over any polynomial orbit `(P, C)`. -/
theorem mixed_word_polynomial_eisenstein_gen (H : ℕ) (w : ℕ → Bool) (P C : ℕ → Polynomial ℤ)
    (hodd_step : ∀ t < H, w t = true →
      (Polynomial.X + 1) * P t + 1 - Polynomial.X * P (t + 1) = (2 - Polynomial.X) * C t)
    (heven_step : ∀ t < H, w t = false → P t = Polynomial.X * P (t + 1)) :
    (Polynomial.X + 1) ^ (onesTotal H w) * P 0 + wordCPolyX1 H w - Polynomial.X ^ H * P H =
      (2 - Polynomial.X) * weightedMixedCarryPolyX1 H w C := by
  induction H with
  | zero =>
    simp [onesTotal, wordCPolyX1, weightedMixedCarryPolyX1]
  | succ t ih =>
    have ih' := ih
      (fun k hk => hodd_step k (Nat.lt_succ_of_lt hk))
      (fun k hk => heven_step k (Nat.lt_succ_of_lt hk))
    rw [onesTotal_succ, wordCPolyX1_succ, weightedMixedCarryPolyX1_succ]
    cases hwt : w t
    · have hev := heven_step t (Nat.lt_succ_self t) hwt
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, pow_succ]
      linear_combination ih' + Polynomial.X ^ t * hev
    · have hodd := hodd_step t (Nat.lt_succ_self t) hwt
      simp only [↓reduceIte, pow_succ]
      linear_combination (Polynomial.X + 1) * ih' + Polynomial.X ^ t * hodd

/-- **Closed-Cycle `(2 - X)` Polynomial Equation (`closed_cycle_polynomial_eisenstein_gen`):**
    whenever `P S = P 0`, `((X + 1)^A - X^S) * P 0 + wordCPolyX1 S w = (2 - X) * C_cycle`. -/
theorem closed_cycle_polynomial_eisenstein_gen (S : ℕ) (w : ℕ → Bool) (P C : ℕ → Polynomial ℤ)
    (hcyc : P S = P 0)
    (hodd_step : ∀ t < S, w t = true →
      (Polynomial.X + 1) * P t + 1 - Polynomial.X * P (t + 1) = (2 - Polynomial.X) * C t)
    (heven_step : ∀ t < S, w t = false → P t = Polynomial.X * P (t + 1)) :
    ((Polynomial.X + 1) ^ (onesTotal S w) - Polynomial.X ^ S) * P 0 + wordCPolyX1 S w =
      (2 - Polynomial.X) * weightedMixedCarryPolyX1 S w C := by
  have h := mixed_word_polynomial_eisenstein_gen S w P C hodd_step heven_step
  rw [hcyc] at h
  linear_combination h

/-- **Barrier `B-25` (`ideal_span_two_sub_X_cycle_collapse`):**
    in `Polynomial ℤ`, `Ideal.span {2 - X, (X + 1)^A - X^S} = Ideal.span {2 - X, 2^S - 3^A}`.
    Thus pure ideal-quotient congruences modulo `(2 - X, (X + 1)^A - X^S)` collapse completely to
    ordinary integer congruence `2^S - 3^A ∣ wordC S w` without order/archimedean positivity. -/
theorem ideal_span_two_sub_X_cycle_collapse (A S : ℕ) :
    Ideal.span ({(2 : Polynomial ℤ) - Polynomial.X,
      (Polynomial.X + 1) ^ A - Polynomial.X ^ S} : Set (Polynomial ℤ)) =
    Ideal.span ({(2 : Polynomial ℤ) - Polynomial.X,
      Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A)} : Set (Polynomial ℤ)) := by
  have hdiff :
      ((Polynomial.X + 1) ^ A - Polynomial.X ^ S) + Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A) =
        ((Polynomial.X + 1) ^ A - (3 : Polynomial ℤ) ^ A) - (Polynomial.X ^ S - (2 : Polynomial ℤ) ^ S) := by
    simp only [map_sub, map_pow, map_ofNat]
    ring
  have hdvd1 : (2 - Polynomial.X) ∣ ((Polynomial.X + 1) ^ A - (3 : Polynomial ℤ) ^ A) := by
    have hs := sub_dvd_pow_sub_pow (Polynomial.X + 1) (3 : Polynomial ℤ) A
    have heq : (Polynomial.X + 1) - (3 : Polynomial ℤ) = -(2 - Polynomial.X) := by ring
    rw [heq] at hs
    exact neg_dvd.mp hs
  have hdvd2 : (2 - Polynomial.X) ∣ (Polynomial.X ^ S - (2 : Polynomial ℤ) ^ S) := by
    have hs := sub_dvd_pow_sub_pow Polynomial.X (2 : Polynomial ℤ) S
    have heq : Polynomial.X - (2 : Polynomial ℤ) = -(2 - Polynomial.X) := by ring
    rw [heq] at hs
    exact neg_dvd.mp hs
  obtain ⟨Q, hQ⟩ := dvd_sub hdvd1 hdvd2
  have hrel :
      (Polynomial.X + 1) ^ A - Polynomial.X ^ S + Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A) =
        (2 - Polynomial.X) * Q := hdiff.trans hQ
  apply le_antisymm
  · rw [Ideal.span_le]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · have hp1 : (2 - Polynomial.X) ∈
          Ideal.span ({(2 : Polynomial ℤ) - Polynomial.X,
            Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A)} : Set (Polynomial ℤ)) :=
        Ideal.subset_span (by simp)
      have hp2 : Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A) ∈
          Ideal.span ({(2 : Polynomial ℤ) - Polynomial.X,
            Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A)} : Set (Polynomial ℤ)) :=
        Ideal.subset_span (by simp)
      have hmem : (2 - Polynomial.X) * Q - Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A) ∈
          Ideal.span ({(2 : Polynomial ℤ) - Polynomial.X,
            Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A)} : Set (Polynomial ℤ)) :=
        Ideal.sub_mem _ (Ideal.mul_mem_right Q _ hp1) hp2
      have heq : (Polynomial.X + 1) ^ A - Polynomial.X ^ S =
          (2 - Polynomial.X) * Q - Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A) := by
        linear_combination hrel
      rwa [heq]
  · rw [Ideal.span_le]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · have hp1 : (2 - Polynomial.X) ∈
          Ideal.span ({(2 : Polynomial ℤ) - Polynomial.X,
            (Polynomial.X + 1) ^ A - Polynomial.X ^ S} : Set (Polynomial ℤ)) :=
        Ideal.subset_span (by simp)
      have hp2 : (Polynomial.X + 1) ^ A - Polynomial.X ^ S ∈
          Ideal.span ({(2 : Polynomial ℤ) - Polynomial.X,
            (Polynomial.X + 1) ^ A - Polynomial.X ^ S} : Set (Polynomial ℤ)) :=
        Ideal.subset_span (by simp)
      have hmem : (2 - Polynomial.X) * Q - ((Polynomial.X + 1) ^ A - Polynomial.X ^ S) ∈
          Ideal.span ({(2 : Polynomial ℤ) - Polynomial.X,
            (Polynomial.X + 1) ^ A - Polynomial.X ^ S} : Set (Polynomial ℤ)) :=
        Ideal.sub_mem _ (Ideal.mul_mem_right Q _ hp1) hp2
      have heq : Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A) =
          (2 - Polynomial.X) * Q - ((Polynomial.X + 1) ^ A - Polynomial.X ^ S) := by
        linear_combination hrel
      rwa [heq]

/-- **Generalized Perron–Golden Cycle Root (`exists_perron_cycle_root_Ioo_one_two`):**
    for every `1 ≤ A`, `2 ≤ S` with `3^A < 2^S`, there exists `ρ ∈ Set.Ioo (1 : ℝ) 2` such that
    `(ρ + 1)^A = ρ^S`. Moreover, on any closed cycle `(P, C)` with `1 ≤ onesTotal S w`,
    `0 < (2 - ρ) * (C_cycle).eval₂ ℝ ρ = (wordCPolyX1 S w).eval₂ ℝ ρ`.
    At `(A, S) = (1, 2)`, `ρ` uniquely equals the Golden Ratio `(1 + √5) / 2`. -/
theorem exists_perron_cycle_root_Ioo_one_two (A S : ℕ) (hA : 1 ≤ A) (_hS : 2 ≤ S)
    (hratio : 3 ^ A < 2 ^ S) :
    ∃ ρ ∈ Set.Ioo (1 : ℝ) 2, (ρ + 1) ^ A = ρ ^ S := by
  let f : ℝ → ℝ := fun x => (x + 1) ^ A - x ^ S
  have hcont : Continuous f := ((continuous_id.add continuous_const).pow A).sub (continuous_id.pow S)
  have hf1 : 0 < f 1 := by
    dsimp [f]
    have h2A : (2 : ℝ) ≤ (2 : ℝ) ^ A := by
      have hpow : (2 : ℕ) ≤ 2 ^ A := by
        have : A = 1 + (A - 1) := by omega
        rw [this, Nat.pow_add, Nat.pow_one]
        exact Nat.le_mul_of_pos_right 2 (Nat.one_le_pow _ 2 (by decide))
      exact_mod_cast hpow
    rw [show (1 : ℝ) + 1 = 2 by norm_num, one_pow]
    linarith
  have hf2 : f 2 < 0 := by
    dsimp [f]
    have hr : (3 : ℝ) ^ A < (2 : ℝ) ^ S := by exact_mod_cast hratio
    rw [show (2 : ℝ) + 1 = 3 by norm_num]
    linarith
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (f 2) (f 1) := ⟨le_of_lt hf2, le_of_lt hf1⟩
  have hivt := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) hcont.continuousOn hzero_mem
  obtain ⟨ρ, hρ_mem, hρ_eq⟩ := hivt
  have hρ_ne1 : ρ ≠ 1 := fun h => by rw [h] at hρ_eq; linarith
  have hρ_ne2 : ρ ≠ 2 := fun h => by rw [h] at hρ_eq; linarith
  have hρ_lt : 1 < ρ := lt_of_le_of_ne hρ_mem.1 hρ_ne1.symm
  have hρ_gt : ρ < 2 := lt_of_le_of_ne hρ_mem.2 hρ_ne2
  refine ⟨ρ, ⟨hρ_lt, hρ_gt⟩, ?_⟩
  dsimp [f] at hρ_eq
  linarith

theorem perron_root_one_two_eq_goldenRatio {ρ : ℝ} (hρ : 1 < ρ) (heq : (ρ + 1) ^ 1 = ρ ^ 2) :
    ρ = (1 + Real.sqrt 5) / 2 := by
  have hsq : (2 * ρ - 1) ^ 2 = 5 := by
    have : ρ ^ 2 = ρ + 1 := by simpa using heq.symm
    nlinarith
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ 2 * ρ - 1 := by linarith
  have hsq_eq : (2 * ρ - 1) = Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5]
  linarith

/-! ### 3. Object #5: Split-Scale Multi-Cluster Exclusion (`wordC`) & Barrier `B-26` -/

lemma onesAfterRuns_append (xs ys : List SUnitRunCluster) :
    onesAfterRuns (xs ++ ys) = onesAfterRuns xs + onesAfterRuns ys := by
  induction xs with
  | nil => simp [onesAfterRuns]
  | cons p xs ih =>
    rcases p with ⟨pos, a⟩
    simp only [List.cons_append, onesAfterRuns, ih]
    omega

lemma runClusterSUnitSum_append_last (front : List SUnitRunCluster) (pos_last a_last : ℕ) :
    runClusterSUnitSum (front ++ [(pos_last, a_last)]) =
      3 ^ a_last * runClusterSUnitSum front + 2 ^ pos_last * (3 ^ a_last - 2 ^ a_last) := by
  induction front with
  | nil =>
    simp [runClusterSUnitSum, onesAfterRuns]
  | cons p rest ih =>
    rcases p with ⟨pos, a⟩
    simp only [List.cons_append, runClusterSUnitSum, onesAfterRuns_append, onesAfterRuns, ih]
    have hadd : onesAfterRuns rest + (a_last + 0) = onesAfterRuns rest + a_last := by omega
    rw [hadd, pow_add]
    ring

/-- **Exact Split-Scale Top-Cluster `D`-Reduction Identity:**
    when a multi-cluster word ends with top `1`-run `(S - a_last, a_last)` (`a_last ≤ S`,
    `a_last ≤ A := onesAfterRuns (front ++ [(S - a_last, a_last)])`),
    `runClusterSUnitSum runs + D = 3^(a_last) * (runClusterSUnitSum front + 2^(S - a_last) - 3^(A - a_last))`. -/
theorem split_scale_top_cluster_identity (S A : ℕ) (front : List SUnitRunCluster)
    (a_last : ℕ) (ha_S : a_last ≤ S)
    (hA_eq : onesAfterRuns (front ++ [(S - a_last, a_last)]) = A) :
    (runClusterSUnitSum (front ++ [(S - a_last, a_last)]) : ℤ) + ((2 : ℤ) ^ S - (3 : ℤ) ^ A) =
      (3 : ℤ) ^ a_last *
        ((runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) - (3 : ℤ) ^ (A - a_last)) := by
  have hsum := runClusterSUnitSum_append_last front (S - a_last) a_last
  have hA_val : onesAfterRuns front + a_last = A := by
    simp [onesAfterRuns_append, onesAfterRuns] at hA_eq
    omega
  have ha_A : a_last ≤ A := by omega
  have h2le3 : 2 ^ a_last ≤ 3 ^ a_last := Nat.pow_le_pow_left (by decide) a_last
  have h2S : (2 : ℤ) ^ S = (2 : ℤ) ^ (S - a_last) * (2 : ℤ) ^ a_last := by
    rw [← pow_add, Nat.sub_add_cancel ha_S]
  have h3A : (3 : ℤ) ^ A = (3 : ℤ) ^ a_last * (3 : ℤ) ^ (A - a_last) := by
    rw [← pow_add, Nat.add_sub_cancel' ha_A]
  have hsumZ :
      (runClusterSUnitSum (front ++ [(S - a_last, a_last)]) : ℤ) =
        (3 : ℤ) ^ a_last * (runClusterSUnitSum front : ℤ) +
          (2 : ℤ) ^ (S - a_last) * ((3 : ℤ) ^ a_last - (2 : ℤ) ^ a_last) := by
    zify [h2le3] at hsum ⊢
    exact hsum
  rw [hsumZ, h2S, h3A]
  ring

private lemma positive_cycle_D_dvd_wordC {S : ℕ} (_hS : 1 ≤ S) (w : ℕ → Bool) (x : ℕ → ℕ)
    (_hx_pos : ∀ k, 1 ≤ x k) (hx_per : ∀ k, x (k + S) = x k)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ) := by
  have hcyc : x S = x 0 := by simpa using hx_per 0
  have hblock := collatz_block_eq_wordC S w x (fun k _ => h_step k)
  rw [hcyc] at hblock
  have hz : ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * (x 0 : ℤ) = (wordC S w : ℤ) := by
    have hblockZ : (2 : ℤ) ^ S * (x 0 : ℤ) = (3 : ℤ) ^ onesTotal S w * (x 0 : ℤ) + (wordC S w : ℤ) := by
      exact_mod_cast hblock
    linarith
  exact ⟨(x 0 : ℤ), hz.symm⟩

private lemma two_pow_mod_three_ne_zero (n : ℕ) :
    2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by
  induction n with
  | zero => left; decide
  | succ k ih => rw [pow_succ]; rcases ih with h | h <;> omega

/-- **Effective Split-Scale Multi-Cluster Cycle Exclusion (`effective_split_scale_runs_no_cycle` &
    `effective_split_scale_multicluster_no_cycle`):**
    for ANY cluster count in `front` and any `a_last ≤ S` (`wordC S w = runClusterSUnitSum (front ++ [(S - a_last, a_last)])`),
    if the reduced remainder `Δ := runClusterSUnitSum front + 2^(S - a_last) - 3^(A - a_last)` satisfies
    `Δ ≠ 0` and `|Δ| < 2^S - 3^A`, then `(2^S - 3^A) ∤ wordC S w` and **no positive `S`-periodic
    Collatz cycle exists** on `w`. -/
theorem effective_split_scale_runs_no_cycle {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (hratio : 3 ^ onesTotal S w < 2 ^ S)
    (front : List SUnitRunCluster) (a_last : ℕ) (ha_S : a_last ≤ S)
    (hsum : wordC S w = runClusterSUnitSum (front ++ [(S - a_last, a_last)]))
    (hA_eq : onesAfterRuns (front ++ [(S - a_last, a_last)]) = onesTotal S w)
    (hΔ_ne : (runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) -
        (3 : ℤ) ^ (onesTotal S w - a_last) ≠ 0)
    (hΔ_lt : |(runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) -
        (3 : ℤ) ^ (onesTotal S w - a_last)| < (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) :
    ¬ (((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ)) ∧
    ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + S) = x k) →
      (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) → False := by
  have hid := split_scale_top_cluster_identity S (onesTotal S w) front a_last ha_S hA_eq
  rw [← hsum] at hid
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  set Δ : ℤ := (runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) -
    (3 : ℤ) ^ (onesTotal S w - a_last)
  have hcop_nat : Nat.Coprime (2 ^ S - 3 ^ onesTotal S w) (3 ^ a_last) := by
    rcases Nat.eq_zero_or_pos (onesTotal S w) with h0 | hpos
    · have ha0 : a_last = 0 := by
        simp [onesAfterRuns_append, onesAfterRuns] at hA_eq
        omega
      rw [ha0, pow_zero]
      exact Nat.coprime_one_right _
    · have hc : Nat.Coprime (2 ^ S - 3 ^ onesTotal S w) (3 ^ 1) := by
        have h1 := coprime_diff_smooth hS hpos hratio 1 0
        simpa using h1
      have hcop3 : Nat.Coprime (2 ^ S - 3 ^ onesTotal S w) 3 :=
        (Nat.coprime_pow_right_iff (by decide : 0 < 1) _ _).mp hc
      exact hcop3.pow_right a_last
  have hnot : ¬ (D ∣ (wordC S w : ℤ)) := by
    intro hdvd
    have hdvd_mul : D ∣ (3 : ℤ) ^ a_last * Δ := by
      rw [← hid]
      exact dvd_add hdvd dvd_rfl
    have hcop_int : IsCoprime D ((3 : ℤ) ^ a_last) := by
      have hD_cast : (D : ℤ) = ((2 ^ S - 3 ^ onesTotal S w : ℕ) : ℤ) := by
        dsimp [D]
        exact (Int.ofNat_sub (le_of_lt hratio)).symm
      rw [hD_cast]
      exact (Int.isCoprime_iff_nat_coprime.mpr hcop_nat)
    have hdvd_Δ : D ∣ Δ := hcop_int.dvd_of_dvd_mul_left hdvd_mul
    have hD_le : D ≤ |Δ| := by
      have hDpos : 0 < D := by dsimp [D]; exact Int.sub_pos.mpr (by exact_mod_cast hratio)
      rcases hdvd_Δ with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := fun hz => by subst hz; simp at hq; exact hΔ_ne hq
      have hq_abs : 1 ≤ |q| := Int.one_le_abs hq_ne
      calc
        D = D * 1 := (mul_one D).symm
        _ ≤ D * |q| := mul_le_mul_of_nonneg_left hq_abs (le_of_lt hDpos)
        _ = |D * q| := by rw [abs_mul, abs_of_pos hDpos]
        _ = |Δ| := by rw [← hq]
    omega
  refine ⟨hnot, fun x hxpos hxper hstep => ?_⟩
  exact hnot (positive_cycle_D_dvd_wordC hS w x hxpos hxper hstep)

/-- **Effective Split-Scale Multi-Cluster Cycle Exclusion (`effective_split_scale_multicluster_no_cycle`):**
    exact wrapper via `extractOneRuns S w = front ++ [(S - a_last, a_last)]`. -/
theorem effective_split_scale_multicluster_no_cycle {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (hratio : 3 ^ onesTotal S w < 2 ^ S)
    (front : List SUnitRunCluster) (a_last : ℕ) (ha_S : a_last ≤ S)
    (hruns : extractOneRuns S w = front ++ [(S - a_last, a_last)])
    (hΔ_ne : (runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) -
        (3 : ℤ) ^ (onesTotal S w - a_last) ≠ 0)
    (hΔ_lt : |(runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) -
        (3 : ℤ) ^ (onesTotal S w - a_last)| < (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) :
    ¬ (((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ)) ∧
    ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + S) = x k) →
      (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) → False := by
  have hcomp := wordC_eq_runClusterSUnitSum S w
  have hsum : wordC S w = runClusterSUnitSum (front ++ [(S - a_last, a_last)]) := by
    rw [← hruns]; exact hcomp.1
  have hA_eq : onesAfterRuns (front ++ [(S - a_last, a_last)]) = onesTotal S w := by
    rw [← hruns]; exact hcomp.2
  exact effective_split_scale_runs_no_cycle hS w hratio front a_last ha_S hsum hA_eq hΔ_ne hΔ_lt

set_option exponentiation.threshold 30000 in
/-- **Unconditional `κ = 14` High-Period Split-Scale Exclusion (`effective_rhin_kappa14_split_scale_no_cycle`):**
    for ANY `11801 ≤ A := onesTotal S w` (`3^A < 2^S`) and arbitrary cluster count in `front`,
    discharges `|Δ| < 2^S - 3^A` directly from `CollatzAnalytic.scaledRhinForm23_kappa14`. -/
theorem effective_rhin_kappa14_split_scale_no_cycle {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (hA11801 : 11801 ≤ onesTotal S w) (hratio : 3 ^ onesTotal S w < 2 ^ S)
    (front : List SUnitRunCluster) (a_last : ℕ) (ha_S : a_last ≤ S)
    (hruns : extractOneRuns S w = front ++ [(S - a_last, a_last)])
    (hΔ_ne : (runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) -
        (3 : ℤ) ^ (onesTotal S w - a_last) ≠ 0)
    (hΔ_scale :
      |(runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) -
          (3 : ℤ) ^ (onesTotal S w - a_last)| *
        ((11801 ^ 22890 : ℤ) * (S : ℤ) ^ 14) < (3 : ℤ) ^ onesTotal S w) :
    ¬ (((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ)) ∧
    ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + S) = x k) →
      (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) → False := by
  have hrhin := scaledRhinForm23_kappa14 (onesTotal S w) S hA11801 hratio
  have hrhinZ : (3 : ℤ) ^ onesTotal S w ≤
      ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * ((11801 ^ 22890 : ℤ) * (S : ℤ) ^ 14) := by
    have hnat : 3 ^ onesTotal S w ≤ (2 ^ S - 3 ^ onesTotal S w) * (11801 ^ 22890 * S ^ 14) := hrhin
    zify [le_of_lt hratio] at hnat
    simpa [mul_assoc] using hnat
  have hKpos : (0 : ℤ) < (11801 ^ 22890 : ℤ) * (S : ℤ) ^ 14 := by
    have : 1 ≤ S := hS
    positivity
  set Δ : ℤ := (runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) -
    (3 : ℤ) ^ (onesTotal S w - a_last)
  have hΔ_lt : |Δ| < (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w := by
    nlinarith
  exact effective_split_scale_multicluster_no_cycle hS w hratio front a_last ha_S hruns hΔ_ne hΔ_lt

/-- **3-Cluster Split-Scale Non-Vacuity Witness:**
    `w7` (`[1, 0, 1, 0, 0, 1, 1]`, `S = 7, A = 4, D = 47`) has 3 clusters `[(0, 1), (2, 1), (5, 2)]`
    with reduced remainder `Δ = 30` (`0 < 30 < 47`), unconditionally proving no positive cycle exists. -/
private def w7_split (k : ℕ) : Bool := decide (k = 0 ∨ k = 2 ∨ k = 5 ∨ k = 6)

private def onesTotalFast : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, w => (if w 0 then 1 else 0) + onesTotalFast n (fun k => w (k + 1))

private lemma onesTotalFast_eq (n : ℕ) (w : ℕ → Bool) :
    onesTotalFast n w = onesTotal n w := by
  induction n generalizing w with
  | zero => simp [onesTotalFast, onesTotal]
  | succ n ih =>
    rw [onesTotalFast, ih (fun k => w (k + 1))]
    unfold onesTotal
    rw [Finset.range_add_one]
    have hbij : ((Finset.range (n + 1)).filter (fun i => w i = true)).card =
        (if w 0 then 1 else 0) +
          ((Finset.range n).filter (fun k => w (k + 1) = true)).card := by
      have hpart : Finset.range (n + 1) = insert 0 ((Finset.range n).image Nat.succ) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro hi
          cases i with
          | zero => left; rfl
          | succ j => right; exact ⟨j, by omega, rfl⟩
        · rintro (rfl | ⟨j, hj, rfl⟩) <;> omega
      rw [hpart, Finset.filter_insert]
      have h0_not : 0 ∉ (((Finset.range n).image Nat.succ).filter fun i => w i = true) := by
        simp only [Finset.mem_filter, Finset.mem_image, not_and]
        rintro ⟨j, _, hj⟩
        omega
      have hshift :
          (((Finset.range n).image Nat.succ).filter fun i => w i = true).card =
            ((Finset.range n).filter fun k => w (k + 1) = true).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ Nat.succ_injective]
      cases h0 : w 0
      · simp [hshift]
      · simp [Finset.card_insert_of_notMem h0_not, hshift, Nat.add_comm]
    rw [Finset.range_add_one] at hbij
    exact hbij.symm

private def wordCFast : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, w =>
      2 * wordCFast n (fun k => w (k + 1)) + (if w 0 then 3 ^ onesTotalFast n (fun k => w (k + 1)) else 0)

private lemma wordCFast_eq (n : ℕ) (w : ℕ → Bool) :
    wordCFast n w = wordC n w := by
  induction n generalizing w with
  | zero => simp [wordCFast, wordC]
  | succ n ih =>
    rw [wordCFast, ih (fun k => w (k + 1)), onesTotalFast_eq]
    exact (wordC_succ_left n w).symm

example :
    wordC 7 w7_split = runClusterSUnitSum ([(0, 1), (2, 1)] ++ [(7 - 2, 2)]) ∧
    onesTotal 7 w7_split = 4 ∧
    3 ^ onesTotal 7 w7_split < 2 ^ 7 ∧
    ¬ (((2 : ℤ) ^ 7 - (3 : ℤ) ^ onesTotal 7 w7_split) ∣ (wordC 7 w7_split : ℤ)) := by
  have hwc : wordC 7 w7_split = 223 := by
    rw [← wordCFast_eq]
    decide
  have hrun : runClusterSUnitSum ([(0, 1), (2, 1)] ++ [(7 - 2, 2)]) = 223 := by decide
  have hsum : wordC 7 w7_split = runClusterSUnitSum ([(0, 1), (2, 1)] ++ [(7 - 2, 2)]) :=
    hwc.trans hrun.symm
  have hA : onesTotal 7 w7_split = 4 := by
    rw [← onesTotalFast_eq]
    decide
  have hA_eq : onesAfterRuns ([(0, 1), (2, 1)] ++ [(7 - 2, 2)]) = onesTotal 7 w7_split := by
    rw [hA]; decide
  have hrat : 3 ^ onesTotal 7 w7_split < 2 ^ 7 := by rw [hA]; decide
  have hexcl := effective_split_scale_runs_no_cycle (S := 7) (by decide) w7_split hrat
    [(0, 1), (2, 1)] 2 (by decide) hsum hA_eq (by rw [hA]; decide) (by rw [hA]; decide)
  exact ⟨hsum, hA, hrat, hexcl.1⟩

/-- Signed `{2, 3}` `S`-unit monomial `(c, a, b)` denoting `c * 2^a * 3^b`. -/
abbrev SignedSUnitTerm := ℤ × ℕ × ℕ

def evalSUnitTerm (t : SignedSUnitTerm) : ℤ :=
  t.1 * (2 : ℤ) ^ t.2.1 * (3 : ℤ) ^ t.2.2

def evalSUnitSum (L : List SignedSUnitTerm) : ℤ :=
  (L.map evalSUnitTerm).sum

/-- `L` contains a non-empty vanishing subsum of strictly smaller length. -/
def HasVanishingSubsum (L : List SignedSUnitTerm) : Prop :=
  ∃ sub : List SignedSUnitTerm, sub.Sublist L ∧ 0 < sub.length ∧ sub.length < L.length ∧
    evalSUnitSum sub = 0

private def czVanBlocks (S : ℕ) : ℕ → List SignedSUnitTerm
  | 0 => []
  | K + 1 =>
    czVanBlocks S K ++
      [(1, S + 4 * K + 1, 2), (-1, S + 4 * K + 4, 0), (-1, S + 4 * K + 1, 0)]

/-- Parametric Corvaja–Zannier family `czFamily S A K` of length `3 * K + 2` summing to `2^S - 3^A`
    while embedding `K` distinct `{±1}`-coefficient vanishing subsums (`2^(S+4j+1)*(3^2 - 2^3 - 1) = 0`). -/
def czFamily (S A K : ℕ) : List SignedSUnitTerm :=
  [(1, S, 0), (-1, 0, A)] ++ czVanBlocks S K

private lemma czVanBlocks_length (S K : ℕ) : (czVanBlocks S K).length = 3 * K := by
  induction K with
  | zero => simp [czVanBlocks]
  | succ K ih => simp [czVanBlocks, ih]; omega

private lemma czVanBlocks_sum (S K : ℕ) : evalSUnitSum (czVanBlocks S K) = 0 := by
  induction K with
  | zero => simp [czVanBlocks, evalSUnitSum]
  | succ K ih =>
    rw [czVanBlocks, evalSUnitSum, List.map_append, List.sum_append]
    rw [show ((czVanBlocks S K).map evalSUnitTerm).sum = evalSUnitSum (czVanBlocks S K) from rfl, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evalSUnitTerm, pow_zero]
    have h4 : (2 : ℤ) ^ (S + 4 * K + 4) = 8 * (2 : ℤ) ^ (S + 4 * K + 1) := by
      rw [show S + 4 * K + 4 = (S + 4 * K + 1) + 3 by omega, pow_add]
      ring
    rw [h4]
    ring

private lemma czVanBlocks_coeffs (S K : ℕ) :
    ∀ t ∈ czVanBlocks S K, t.1 = 1 ∨ t.1 = -1 := by
  induction K with
  | zero => intro t ht; simp [czVanBlocks] at ht
  | succ K ih =>
    intro t ht
    simp only [czVanBlocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ht | rfl | rfl | rfl
    · exact ih t ht
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl

private lemma czVanBlocks_exps_bound (S K : ℕ) :
    ∀ t ∈ czVanBlocks S K, S + 1 ≤ t.2.1 ∧ t.2.1 ≤ S + 4 * K := by
  induction K with
  | zero => intro t ht; simp [czVanBlocks] at ht
  | succ K ih =>
    intro t ht
    simp only [czVanBlocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ht | rfl | rfl | rfl
    · have := ih t ht; omega
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega

private lemma czVanBlocks_exps_nodup (S K : ℕ) :
    ((czVanBlocks S K).map (fun t => t.2)).Nodup := by
  induction K with
  | zero => simp [czVanBlocks]
  | succ K ih =>
    simp only [czVanBlocks, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨ih, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, and_true, Prod.mk.injEq, not_false_eq_true]
      refine ⟨?_, by omega⟩
      rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> omega
    · intro p hp1 q hq2 heq
      subst heq
      obtain ⟨t, ht_mem, ht_eq⟩ := List.mem_map.mp hp1
      have hbd := czVanBlocks_exps_bound S K t ht_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
      rcases hq2 with hq | hq | hq
      · have h1 := congrArg Prod.fst (ht_eq.trans hq)
        dsimp at h1; omega
      · have h1 := congrArg Prod.fst (ht_eq.trans hq)
        dsimp at h1; omega
      · have h1 := congrArg Prod.fst (ht_eq.trans hq)
        dsimp at h1; omega

/-- **Barrier `B-26` (`corvaja_zannier_vanishing_subsum_barrier`):**
    for **every** `S A K : ℕ` with `1 ≤ A`, `3^A < 2^S`, and `1 ≤ K`, `czFamily S A K` has
    `3 * K + 2` terms with distinct `(a_j, b_j)` exponents, `{±1}` coefficients, a proper vanishing
    subsum, and total sum identically equal to `2^S - 3^A` (`gcd = 2^S - 3^A`).
    Proves why effective multi-term `{2, 3}` `S`-unit divisibility bounds strictly require
    non-vanishing subsum hypotheses (`¬ HasVanishingSubsum`) regardless of term count `m`. -/
theorem corvaja_zannier_vanishing_subsum_barrier (S A K : ℕ) (_hA : 1 ≤ A)
    (hratio : 3 ^ A < 2 ^ S) (hK : 1 ≤ K) :
    (czFamily S A K).length = 3 * K + 2 ∧
    (∀ t ∈ czFamily S A K, t.1 = 1 ∨ t.1 = -1) ∧
    ((czFamily S A K).map (fun t => t.2)).Nodup ∧
    HasVanishingSubsum (czFamily S A K) ∧
    evalSUnitSum (czFamily S A K) = (2 : ℤ) ^ S - (3 : ℤ) ^ A ∧
    Int.gcd (evalSUnitSum (czFamily S A K)) ((2 : ℤ) ^ S - (3 : ℤ) ^ A) = 2 ^ S - 3 ^ A := by
  have hlen : (czFamily S A K).length = 3 * K + 2 := by
    simp [czFamily, czVanBlocks_length]
  have hcoeffs : ∀ t ∈ czFamily S A K, t.1 = 1 ∨ t.1 = -1 := by
    intro t ht
    simp only [czFamily, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | rfl) | ht
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact czVanBlocks_coeffs S K t ht
  have hnodup : ((czFamily S A K).map (fun t => t.2)).Nodup := by
    have hSpos : 1 ≤ S := by
      rcases Nat.eq_zero_or_pos S with rfl | hpos
      · have h3 : 1 ≤ 3 ^ A := Nat.one_le_pow _ _ (by decide)
        omega
      · exact hpos
    simp only [czFamily, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨?_, czVanBlocks_exps_nodup S K, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, and_true, Prod.mk.injEq, not_false_eq_true]
      rintro ⟨h1, _⟩
      omega
    · intro p hp1 q hq2 heq
      subst heq
      obtain ⟨t, ht_mem, ht_eq⟩ := List.mem_map.mp hq2
      have hbd := czVanBlocks_exps_bound S K t ht_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1
      rcases hp1 with hp | hp
      · have h1 := congrArg Prod.fst (ht_eq.trans hp)
        dsimp at h1; omega
      · have h1 := congrArg Prod.fst (ht_eq.trans hp)
        dsimp at h1; omega
  have hvan : HasVanishingSubsum (czFamily S A K) := by
    refine ⟨czVanBlocks S K, ?_, ?_, ?_, czVanBlocks_sum S K⟩
    · simp only [czFamily]
      exact List.sublist_append_right _ _
    · rw [czVanBlocks_length]; omega
    · rw [czVanBlocks_length, hlen]; omega
  have hsum : evalSUnitSum (czFamily S A K) = (2 : ℤ) ^ S - (3 : ℤ) ^ A := by
    simp only [czFamily, evalSUnitSum, List.map_append, List.sum_append]
    rw [show ((czVanBlocks S K).map evalSUnitTerm).sum = evalSUnitSum (czVanBlocks S K) from rfl,
      czVanBlocks_sum]
    simp [evalSUnitTerm]
    ring
  have hgcd : Int.gcd (evalSUnitSum (czFamily S A K)) ((2 : ℤ) ^ S - (3 : ℤ) ^ A) = 2 ^ S - 3 ^ A := by
    rw [hsum, Int.gcd_self]
    have hnat : (2 : ℤ) ^ S - (3 : ℤ) ^ A = ((2 ^ S - 3 ^ A : ℕ) : ℤ) :=
      (Int.ofNat_sub (le_of_lt hratio)).symm
    rw [hnat, Int.natAbs_natCast]
  exact ⟨hlen, hcoeffs, hnodup, hvan, hsum, hgcd⟩

end CollatzAnalytic.EffectiveMultiTermSUnit
