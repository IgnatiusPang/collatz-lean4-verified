import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import CollatzAnalytic.NoTwoSwapCycles
import CollatzAnalytic.QuasiBalancedKSwap
import CollatzAnalytic.CircularKSwapPigeonhole
import CollatzAnalytic.QuasiBalancedRhinGap
import CollatzAnalytic.UnconditionalTwoSwapCycles

/-!
# All-`S` Unconditional Classification of Circular 3-Swap (`D₀ ≤ 2`), 4-Swap (`D₀ ≤ 1`), and 5-Swap (`D₀ = 0`) Cycles

Closes the remaining finite-period gap between small-period `m ≤ 26` cycles (`S ≤ 52`) and
quasi-balanced `k`-swap tail bounds for small swap counts `k ∈ {3, 4, 5}` and bounded discrepancy,
across **all** periods `S : ℕ`, with **zero** Rhin hypothesis and **zero** `2^27` floor assumption.

## Premise Check Recorded Before Implementation
- The `(c[7], c[8])` convergent `(485, 306)` satisfies `485 * log 2 - 306 * log 3 ≈ 0.00102224 > 1020 / 10^6`
  (`NoTwoSwapCycles.lambda7_gt`, yielding `Λ_7 / (1 + Λ_7) > 1018 / 10^6`, rather than `3305 / 10^6`).
- Consequently, the true zero-`decide` crossover for `(k = 3, D_rot = 2)` (`81 * 2^(2 * S / 3)`)
  begins at `S ≥ 49` (`sh = 17`), which STILL leaves a 4-step overlap `[49, 52]` with `S ≤ 52` (`m ≤ 26`),
  and `[28, 48]` is verified down to the last genuine arithmetic exception at `S = 27, A = 17`
  (`2^27 - 3^17 = 5,077,565 < 21,233,664 = 81 * 2^18`).

## Contents
1. **Generic `(c[7], c[8])` & `(c[9], c[10])` Wedge Gap Engines + Finite Bridges:**
   - `k_swap_c7_wedge_gap` (`S < 1538`), `k_swap_c9_wedge_gap` (`S < 75235`),
   - `three_swap_defect2_mid_gap` (`49 ≤ S < 1538`) and `three_swap_defect2_gap_rhin_ge_49`,
   - Unconditional gap theorems (`28 ≤ S` for `(3, 2)`, `47 ≤ S` for `(3, ≤ 5)`, `(4, ≤ 4)`, `(5, ≤ 1)`),
     chaining `[47, 77]` → `(c[7], c[8])` → `(c[9], c[10])` → `k_swap_unconditional_gap` (`23603 ≤ S`).
2. **Small-`S` Circuit Classification (`S ≤ 52 → m ≤ 26 → S = 2 * k`, `x_n ∈ {1, 2}`):**
   - `circuit_count_le_26_of_S_le_52` & `circular_k_swap_le_52_trivial_classification`.
3. **Master All-`S` Exclusions & `[1, 2]^k` Classifications + Non-Vacuity Witness:**
   - `no_three_swap_defect2_cycle_rhin` (parameterized Rhin interface, all `S`),
   - `no_three_swap_defect_le5_cycle_unconditional` & `no_three_swap_defect2_cycle_unconditional`,
   - `periodic_three_swap_defect2_classification` (`k = 3, D₀ ≤ 2 → S = 6 ∧ x_n ∈ {1, 2}`),
   - `periodic_four_swap_defect1_classification` (`k = 4, D₀ ≤ 1 → S = 8 ∧ x_n ∈ {1, 2}`),
   - `periodic_five_swap_balanced_classification` (`k = 5, D₀ = 0 → S = 10 ∧ x_n ∈ {1, 2}`),
   - `trivial_six_step_three_swap_witness` (non-vacuity check on `1 ↔ 2` with `S = 6, k = 3, r = 1`).
-/

namespace CollatzAnalytic.NoThreeSwapDefect2Cycles

open scoped BigOperators
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.NoTwoSwapCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.QuasiBalancedKSwap
open CollatzAnalytic.CircularKSwapPigeonhole
open CollatzAnalytic.QuasiBalancedRhinGap
open CollatzAnalytic.UnconditionalTwoSwapCycles

/-!
## 1. `(c[7], c[8])` & `(c[9], c[10])` Wedge Gap Engines and Finite Bridges
-/

/-- Generic `(c[7], c[8])` unimodular-wedge gap (`S < 1538`):
for any `k, D, sh` with `(k - 1) * S / k + sh ≤ S` and `10^6 * k * 3^(D + 1) < 1018 * 2^sh`,
we obtain `k * 3^(D + 1) * 2^((k - 1) * S / k) < 2^S - 3^A`. -/
theorem k_swap_c7_wedge_gap {k D S A sh : ℕ}
    (hS_hi : S < 1538) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S)
    (h_sh : (k - 1) * S / k + sh ≤ S)
    (h_coeff : 1000000 * (k * 3 ^ (D + 1)) < 1018 * 2 ^ sh) :
    k * 3 ^ (D + 1) * 2 ^ ((k - 1) * S / k) < 2 ^ S - 3 ^ A := by
  set W := (k - 1) * S / k
  have h_pow2 : 2 ^ sh * 2 ^ W ≤ 2 ^ S := by
    rw [← pow_add, add_comm]
    exact Nat.pow_le_pow_right (by norm_num) h_sh
  have h_dom_nat : 1000000 * (k * 3 ^ (D + 1) * 2 ^ W) < 1018 * 2 ^ S := by
    calc 1000000 * (k * 3 ^ (D + 1) * 2 ^ W)
        = (1000000 * (k * 3 ^ (D + 1))) * 2 ^ W := by ring
      _ < (1018 * 2 ^ sh) * 2 ^ W :=
          Nat.mul_lt_mul_of_pos_right h_coeff (Nat.pow_pos (by decide : 0 < 2))
      _ = 1018 * (2 ^ sh * 2 ^ W) := by ring
      _ ≤ 1018 * 2 ^ S := Nat.mul_le_mul_left 1018 h_pow2
  have hΛ_pos := linear_form_pos_of_pow_lt h_lt
  have hA_lt_971 : A < 306 + 665 := by
    by_contra h_ge
    push Not at h_ge
    have hSr : (S : ℝ) ≤ 1537 := by exact_mod_cast (by omega : S ≤ 1537)
    have hAr : (971 : ℝ) ≤ A := by exact_mod_cast (by omega : 971 ≤ A)
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have hlog3 : 0 ≤ Real.log 3 := (Real.log_pos (by norm_num)).le
    have hS_log := mul_le_mul_of_nonneg_right hSr hlog2
    have hA_log := mul_le_mul_of_nonneg_right hAr hlog3
    linarith [lambda8_neg]
  have h_wedge := unimodular_wedge_lower_bound
    485 306 1054 665
    (by norm_num : (485 : ℤ) * 665 - 1054 * 306 = 1)
    (lt_trans (by norm_num) lambda7_gt)
    lambda8_neg
    S A hA hA_lt_971 hΛ_pos
  have hΛ_gt : (1020 : ℝ) / 10 ^ 6 < (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 :=
    lt_of_lt_of_le lambda7_gt h_wedge
  have h_gap := pow_diff_gt_of_linear_form_gt (by norm_num : (0 : ℝ) < 1020 / 10 ^ 6) hΛ_gt
  have h_frac : (1018 : ℝ) / 10 ^ 6 < (1020 / 10 ^ 6 : ℝ) / (1 + 1020 / 10 ^ 6) := by norm_num
  set Target : ℕ := k * 3 ^ (D + 1) * 2 ^ W
  have h_real_dom : (Target : ℝ) < (1018 / 10 ^ 6 : ℝ) * (2 : ℝ) ^ S := by
    have h_cast : (1000000 : ℝ) * (Target : ℝ) < 1018 * (2 : ℝ) ^ S := by exact_mod_cast h_dom_nat
    linarith
  have h_pos2 : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have h_final_r : (Target : ℝ) < ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
    calc (Target : ℝ)
        < (1018 / 10 ^ 6 : ℝ) * (2 : ℝ) ^ S := h_real_dom
      _ < ((1020 / 10 ^ 6 : ℝ) / (1 + 1020 / 10 ^ 6)) * (2 : ℝ) ^ S :=
          mul_lt_mul_of_pos_right h_frac h_pos2
      _ < (2 : ℝ) ^ S - (3 : ℝ) ^ A := h_gap
      _ = ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
          rw [Nat.cast_sub (le_of_lt h_lt)]; push_cast; rfl
  exact_mod_cast h_final_r

/-- Generic `(c[9], c[10])` unimodular-wedge gap (`S < 75235`):
for any `k, D, sh` with `(k - 1) * S / k + sh ≤ S` and `10^8 * k * 3^(D + 1) < 1818 * 2^sh`,
we obtain `k * 3^(D + 1) * 2^((k - 1) * S / k) < 2^S - 3^A`. -/
theorem k_swap_c9_wedge_gap {k D S A sh : ℕ}
    (hS_hi : S < 75235) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S)
    (h_sh : (k - 1) * S / k + sh ≤ S)
    (h_coeff : 100000000 * (k * 3 ^ (D + 1)) < 1818 * 2 ^ sh) :
    k * 3 ^ (D + 1) * 2 ^ ((k - 1) * S / k) < 2 ^ S - 3 ^ A := by
  set W := (k - 1) * S / k
  have h_pow2 : 2 ^ sh * 2 ^ W ≤ 2 ^ S := by
    rw [← pow_add, add_comm]
    exact Nat.pow_le_pow_right (by norm_num) h_sh
  have h_dom_nat : 100000000 * (k * 3 ^ (D + 1) * 2 ^ W) < 1818 * 2 ^ S := by
    calc 100000000 * (k * 3 ^ (D + 1) * 2 ^ W)
        = (100000000 * (k * 3 ^ (D + 1))) * 2 ^ W := by ring
      _ < (1818 * 2 ^ sh) * 2 ^ W :=
          Nat.mul_lt_mul_of_pos_right h_coeff (Nat.pow_pos (by decide : 0 < 2))
      _ = 1818 * (2 ^ sh * 2 ^ W) := by ring
      _ ≤ 1818 * 2 ^ S := Nat.mul_le_mul_left 1818 h_pow2
  have hΛ_pos := linear_form_pos_of_pow_lt h_lt
  have hA_lt_47468 : A < 15601 + 31867 := by
    by_contra h_ge
    push Not at h_ge
    have hSr : (S : ℝ) ≤ 75234 := by exact_mod_cast (by omega : S ≤ 75234)
    have hAr : (47468 : ℝ) ≤ A := by exact_mod_cast (by omega : 47468 ≤ A)
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have hlog3 : 0 ≤ Real.log 3 := (Real.log_pos (by norm_num)).le
    have hS_log := mul_le_mul_of_nonneg_right hSr hlog2
    have hA_log := mul_le_mul_of_nonneg_right hAr hlog3
    linarith [lambda10_neg]
  have h_wedge := unimodular_wedge_lower_bound
    24727 15601 50508 31867
    (by norm_num : (24727 : ℤ) * 31867 - 50508 * 15601 = 1)
    (lt_trans (by norm_num) lambda9_gt)
    lambda10_neg
    S A hA hA_lt_47468 hΛ_pos
  have hΛ_gt : (1819 : ℝ) / 10 ^ 8 < (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 :=
    lt_of_lt_of_le lambda9_gt h_wedge
  have h_gap := pow_diff_gt_of_linear_form_gt (by norm_num : (0 : ℝ) < 1819 / 10 ^ 8) hΛ_gt
  have h_frac : (1818 : ℝ) / 10 ^ 8 < (1819 / 10 ^ 8 : ℝ) / (1 + 1819 / 10 ^ 8) := by norm_num
  set Target : ℕ := k * 3 ^ (D + 1) * 2 ^ W
  have h_real_dom : (Target : ℝ) < (1818 / 10 ^ 8 : ℝ) * (2 : ℝ) ^ S := by
    have h_cast : (100000000 : ℝ) * (Target : ℝ) < 1818 * (2 : ℝ) ^ S := by exact_mod_cast h_dom_nat
    linarith
  have h_pos2 : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have h_final_r : (Target : ℝ) < ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
    calc (Target : ℝ)
        < (1818 / 10 ^ 8 : ℝ) * (2 : ℝ) ^ S := h_real_dom
      _ < ((1819 / 10 ^ 8 : ℝ) / (1 + 1819 / 10 ^ 8)) * (2 : ℝ) ^ S :=
          mul_lt_mul_of_pos_right h_frac h_pos2
      _ < (2 : ℝ) ^ S - (3 : ℝ) ^ A := h_gap
      _ = ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
          rw [Nat.cast_sub (le_of_lt h_lt)]; push_cast; rfl
  exact_mod_cast h_final_r

/-- Exact `(c[7], c[8])` zero-`decide` mid-range gap for `(k = 3, D = 2)` on `49 ≤ S < 1538`. -/
theorem three_swap_defect2_mid_gap {S A : ℕ}
    (hS_lo : 49 ≤ S) (hS_hi : S < 1538) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S) :
    3 * 3 ^ (2 + 1) * 2 ^ (2 * S / 3) < 2 ^ S - 3 ^ A := by
  have h_sh : (3 - 1) * S / 3 + 17 ≤ S := by omega
  have h_coeff : 1000000 * (3 * 3 ^ (2 + 1)) < 1018 * 2 ^ 17 := by decide
  simpa using k_swap_c7_wedge_gap hS_hi hA h_lt h_sh h_coeff

/-- Parameterized Rhin-14 all-`S ≥ 49` gap for `(k = 3, D = 2)` with zero `decide`
(overlaps `[49, 52]` with `S ≤ 52` and `[900, 1537]` with `rhinKSwapCutoff 3 2 = 900`). -/
theorem three_swap_defect2_gap_rhin_ge_49 {S A : ℕ}
    (hS : 49 ≤ S) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S)
    {C mu : ℝ} (hC : (1 : ℝ) / 10 ^ 15 ≤ C) (hmu : mu ≤ 14)
    (h_rhin : ∀ S' A' : ℕ, 900 ≤ S' → 3 ^ A' < 2 ^ S' →
      C * (S' : ℝ) ^ (-mu) ≤ (S' : ℝ) * Real.log 2 - (A' : ℝ) * Real.log 3) :
    3 * 3 ^ (2 + 1) * 2 ^ ((3 - 1) * S / 3) < 2 ^ S - 3 ^ A := by
  rcases lt_or_ge S 1538 with h_mid | h_tail
  · simpa using three_swap_defect2_mid_gap hS h_mid hA h_lt
  · have h_cut : rhinKSwapCutoff 3 2 ≤ S := by
      unfold rhinKSwapCutoff; omega
    exact k_swap_rhin_gap (by norm_num : 1 ≤ 3) h_cut h_lt hC hmu
      (h_rhin S A (by omega) h_lt)

/-- Sharpness witness at `S = 27, A = 17` for `(k = 3, D = 2)`:
`2^27 - 3^17 = 5,077,565 < 21,233,664 = 81 * 2^18`. -/
theorem last_three_swap_defect2_exception_at_27 :
    2 ^ 27 - 3 ^ 17 ≤ 3 * 3 ^ (2 + 1) * 2 ^ (2 * 27 / 3) := by
  decide

private def maxAUnder (S : ℕ) : ℕ :=
  (List.range S).foldl (fun acc a => if 3 ^ a < 2 ^ S then a else acc) 0

private theorem range_28_to_48_d2_check :
    (List.range 21).all (fun i =>
      let S := i + 28
      let A := maxAUnder S
      decide (1 ≤ A ∧ 3 ^ A < 2 ^ S ∧ 2 ^ S ≤ 3 ^ (A + 1) ∧
        3 * 3 ^ (2 + 1) * 2 ^ (2 * S / 3) < 2 ^ S - 3 ^ A)) = true := by
  decide

private theorem range_47_to_77_multi_check :
    (List.range 31).all (fun i =>
      let S := i + 47
      let A := maxAUnder S
      decide (1 ≤ A ∧ 3 ^ A < 2 ^ S ∧ 2 ^ S ≤ 3 ^ (A + 1) ∧
        3 * 3 ^ (5 + 1) * 2 ^ (2 * S / 3) < 2 ^ S - 3 ^ A ∧
        4 * 3 ^ (4 + 1) * 2 ^ (3 * S / 4) < 2 ^ S - 3 ^ A ∧
        5 * 3 ^ (1 + 1) * 2 ^ (4 * S / 5) < 2 ^ S - 3 ^ A)) = true := by
  decide

private lemma gap_mono_D {k D₁ D₂ S A : ℕ} (hD : D₁ ≤ D₂)
    (h : k * 3 ^ (D₂ + 1) * 2 ^ ((k - 1) * S / k) < 2 ^ S - 3 ^ A) :
    k * 3 ^ (D₁ + 1) * 2 ^ ((k - 1) * S / k) < 2 ^ S - 3 ^ A := by
  have h3 : 3 ^ (D₁ + 1) ≤ 3 ^ (D₂ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_le : k * 3 ^ (D₁ + 1) * 2 ^ ((k - 1) * S / k) ≤
      k * 3 ^ (D₂ + 1) * 2 ^ ((k - 1) * S / k) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k h3)
  exact lt_of_le_of_lt h_le h

/-- **100% Unconditional Zero-`decide` Gap for `(k = 3, D = 2)` on ALL `49 ≤ S`:**
Chains `(c[7], c[8])` (`[49, 1537]`) → `(c[9], c[10])` (`[67, 75234]`) → `k_swap_unconditional_gap` (`23603 ≤ S`). -/
theorem three_swap_defect2_gap_ge_49_unconditional {S A : ℕ}
    (hS : 49 ≤ S) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S) :
    3 * 3 ^ (2 + 1) * 2 ^ ((3 - 1) * S / 3) < 2 ^ S - 3 ^ A := by
  rcases lt_or_ge S 1538 with h_c7 | h_ge1538
  · simpa using three_swap_defect2_mid_gap hS h_c7 hA h_lt
  · rcases lt_or_ge S 75235 with h_c9 | h_ge75235
    · have h_sh : (3 - 1) * S / 3 + 23 ≤ S := by omega
      have h_coeff : 100000000 * (3 * 3 ^ (2 + 1)) < 1818 * 2 ^ 23 := by decide
      exact k_swap_c9_wedge_gap h_c9 hA h_lt h_sh h_coeff
    · have h_cut : unconditionalKSwapCutoff 3 2 ≤ S := by
        unfold unconditionalKSwapCutoff; omega
      exact k_swap_unconditional_gap (by decide : 1 ≤ 3) h_cut h_lt

/-- **100% Unconditional Gap for `(k = 3, D = 2)` on ALL `28 ≤ S`.** -/
theorem three_swap_defect2_gap_unconditional {S A : ℕ}
    (hS : 28 ≤ S) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S) :
    3 * 3 ^ (2 + 1) * 2 ^ ((3 - 1) * S / 3) < 2 ^ S - 3 ^ A := by
  rcases lt_or_ge S 49 with h_sm | h_ge49
  · have hall := List.all_eq_true.mp range_28_to_48_d2_check (S - 28) (List.mem_range.mpr (by omega))
    have hS_eq : S - 28 + 28 = S := by omega
    simp only [hS_eq, decide_eq_true_eq] at hall
    obtain ⟨_, _, _, h_gap⟩ := hall
    set A_max := maxAUnder S
    have hA_le : A ≤ A_max := by
      by_contra h_gt
      push Not at h_gt
      have hpow : 3 ^ (A_max + 1) ≤ 3 ^ A := Nat.pow_le_pow_right (by norm_num) h_gt
      omega
    have h3_le : 3 ^ A ≤ 3 ^ A_max := Nat.pow_le_pow_right (by norm_num) hA_le
    rw [show (3 - 1) * S / 3 = 2 * S / 3 by rfl]
    omega
  · exact three_swap_defect2_gap_ge_49_unconditional h_ge49 hA h_lt

/-- **100% Unconditional Gap for `(k = 3, D ≤ 5)` on ALL `47 ≤ S`.** -/
theorem three_swap_defect_le5_gap_unconditional {D S A : ℕ}
    (hD : D ≤ 5) (hS : 47 ≤ S) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S) :
    3 * 3 ^ (D + 1) * 2 ^ ((3 - 1) * S / 3) < 2 ^ S - 3 ^ A := by
  apply gap_mono_D hD
  rcases lt_or_ge S 78 with h_fin | h_ge78
  · have hall := List.all_eq_true.mp range_47_to_77_multi_check (S - 47) (List.mem_range.mpr (by omega))
    have hS_eq : S - 47 + 47 = S := by omega
    simp only [hS_eq, decide_eq_true_eq] at hall
    obtain ⟨_, _, _, h_gap3, _, _⟩ := hall
    set A_max := maxAUnder S
    have hA_le : A ≤ A_max := by
      by_contra h_gt
      push Not at h_gt
      have hpow : 3 ^ (A_max + 1) ≤ 3 ^ A := Nat.pow_le_pow_right (by norm_num) h_gt
      omega
    have h3_le : 3 ^ A ≤ 3 ^ A_max := Nat.pow_le_pow_right (by norm_num) hA_le
    rw [show (3 - 1) * S / 3 = 2 * S / 3 by rfl]
    omega
  · rcases lt_or_ge S 1538 with h_c7 | h_ge1538
    · exact k_swap_c7_wedge_gap h_c7 hA h_lt (by omega : (3 - 1) * S / 3 + 22 ≤ S)
        (by decide : 1000000 * (3 * 3 ^ (5 + 1)) < 1018 * 2 ^ 22)
    · rcases lt_or_ge S 75235 with h_c9 | h_ge75235
      · exact k_swap_c9_wedge_gap h_c9 hA h_lt (by omega : (3 - 1) * S / 3 + 28 ≤ S)
          (by decide : 100000000 * (3 * 3 ^ (5 + 1)) < 1818 * 2 ^ 28)
      · exact k_swap_unconditional_gap (by decide : 1 ≤ 3)
          (by unfold unconditionalKSwapCutoff; omega) h_lt

/-- **100% Unconditional Gap for `(k = 4, D ≤ 4)` on ALL `47 ≤ S`.** -/
theorem four_swap_defect_le4_gap_unconditional {D S A : ℕ}
    (hD : D ≤ 4) (hS : 47 ≤ S) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S) :
    4 * 3 ^ (D + 1) * 2 ^ ((4 - 1) * S / 4) < 2 ^ S - 3 ^ A := by
  apply gap_mono_D hD
  rcases lt_or_ge S 78 with h_fin | h_ge78
  · have hall := List.all_eq_true.mp range_47_to_77_multi_check (S - 47) (List.mem_range.mpr (by omega))
    have hS_eq : S - 47 + 47 = S := by omega
    simp only [hS_eq, decide_eq_true_eq] at hall
    obtain ⟨_, _, _, _, h_gap4, _⟩ := hall
    set A_max := maxAUnder S
    have hA_le : A ≤ A_max := by
      by_contra h_gt
      push Not at h_gt
      have hpow : 3 ^ (A_max + 1) ≤ 3 ^ A := Nat.pow_le_pow_right (by norm_num) h_gt
      omega
    have h3_le : 3 ^ A ≤ 3 ^ A_max := Nat.pow_le_pow_right (by norm_num) hA_le
    rw [show (4 - 1) * S / 4 = 3 * S / 4 by rfl]
    omega
  · rcases lt_or_ge S 1538 with h_c7 | h_ge1538
    · exact k_swap_c7_wedge_gap h_c7 hA h_lt (by omega : (4 - 1) * S / 4 + 20 ≤ S)
        (by decide : 1000000 * (4 * 3 ^ (4 + 1)) < 1018 * 2 ^ 20)
    · rcases lt_or_ge S 75235 with h_c9 | h_ge75235
      · exact k_swap_c9_wedge_gap h_c9 hA h_lt (by omega : (4 - 1) * S / 4 + 26 ≤ S)
          (by decide : 100000000 * (4 * 3 ^ (4 + 1)) < 1818 * 2 ^ 26)
      · exact k_swap_unconditional_gap (by decide : 1 ≤ 4)
          (by unfold unconditionalKSwapCutoff; omega) h_lt

/-- **100% Unconditional Gap for `(k = 5, D ≤ 1)` on ALL `47 ≤ S`.** -/
theorem five_swap_defect_le1_gap_unconditional {D S A : ℕ}
    (hD : D ≤ 1) (hS : 47 ≤ S) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S) :
    5 * 3 ^ (D + 1) * 2 ^ ((5 - 1) * S / 5) < 2 ^ S - 3 ^ A := by
  apply gap_mono_D hD
  rcases lt_or_ge S 78 with h_fin | h_ge78
  · have hall := List.all_eq_true.mp range_47_to_77_multi_check (S - 47) (List.mem_range.mpr (by omega))
    have hS_eq : S - 47 + 47 = S := by omega
    simp only [hS_eq, decide_eq_true_eq] at hall
    obtain ⟨_, _, _, _, _, h_gap5⟩ := hall
    set A_max := maxAUnder S
    have hA_le : A ≤ A_max := by
      by_contra h_gt
      push Not at h_gt
      have hpow : 3 ^ (A_max + 1) ≤ 3 ^ A := Nat.pow_le_pow_right (by norm_num) h_gt
      omega
    have h3_le : 3 ^ A ≤ 3 ^ A_max := Nat.pow_le_pow_right (by norm_num) hA_le
    rw [show (5 - 1) * S / 5 = 4 * S / 5 by rfl]
    omega
  · rcases lt_or_ge S 1538 with h_c7 | h_ge1538
    · exact k_swap_c7_wedge_gap h_c7 hA h_lt (by omega : (5 - 1) * S / 5 + 16 ≤ S)
        (by decide : 1000000 * (5 * 3 ^ (1 + 1)) < 1018 * 2 ^ 16)
    · rcases lt_or_ge S 75235 with h_c9 | h_ge75235
      · exact k_swap_c9_wedge_gap h_c9 hA h_lt (by omega : (5 - 1) * S / 5 + 22 ≤ S)
          (by decide : 100000000 * (5 * 3 ^ (1 + 1)) < 1818 * 2 ^ 22)
      · exact k_swap_unconditional_gap (by decide : 1 ≤ 5)
          (by unfold unconditionalKSwapCutoff; omega) h_lt

/-!
## 2. Small-`S` Circuit Cap (`S ≤ 52 → m ≤ 26`) & Trivial `[1, 2]^k` Classification
-/

/-- Any `m`-circuit decomposition (`1 ≤ a i`, `1 ≤ b i`) of period `S ≤ 52` satisfies `m ≤ 26`. -/
lemma circuit_count_le_26_of_S_le_52 {m : ℕ}
    (a b : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i)
    (hS : ∑ i, (a i + b i) ≤ 52) :
    m ≤ 26 := by
  have hm_A : m ≤ ∑ i, a i := by
    calc m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, a i := Finset.sum_le_sum (fun i _ => ha i)
  have hm_B : m ≤ ∑ i, b i := by
    calc m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, b i := Finset.sum_le_sum (fun i _ => hb i)
  have h_add : ∑ i, (a i + b i) = (∑ i, a i) + (∑ i, b i) := Finset.sum_add_distrib
  omega

/-- Monotonicity of upper discrepancy in `D₀`. -/
lemma hasUpperDiscrepancy_mono {S A D₁ D₂ : ℕ} {u : ℕ → Bool}
    (hD : D₁ ≤ D₂) (h : HasUpperDiscrepancy S A D₁ u) :
    HasUpperDiscrepancy S A D₂ u := by
  intro a b hab hbS
  have h1 := h a b hab hbS
  have h2 : D₁ * S ≤ D₂ * S := Nat.mul_le_mul_right S hD
  omega

private lemma per_mod_eq {S : ℕ} (_hS : 1 ≤ S) (w : ℕ → Bool) (h_per : ∀ n, w (n + S) = w n) :
    ∀ n, w n = w (n % S) := by
  intro n
  have h_mul : ∀ q r, w (r + q * S) = w r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← add_assoc, h_per, ih]
  conv_lhs => rw [(Nat.div_add_mod n S).symm, mul_comm, add_comm]
  exact h_mul (n / S) (n % S)

/-- Any non-constant `S`-periodic Collatz trajectory with `2 ≤ S ≤ 52` is strictly `{1, 2}`
alternating (`∀ n, x n = 1 ∨ x n = 2` and `∀ n, w (n + 1) = !(w n)`), unconditionally. -/
lemma periodic_cycle_le_52_trivial {S : ℕ} (hS2 : 2 ≤ S) (hS52 : S ≤ 52)
    (x : ℕ → ℕ) (hx_pos : ∀ n, 1 ≤ x n) (h_per_x : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool) (h_per_w : ∀ n, w (n + S) = w n)
    (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (h_has_true : ∃ n < S, w n = true) (h_has_false : ∃ n < S, w n = false) :
    (∀ n, x n = 1 ∨ x n = 2) ∧ (∀ n, w (n + 1) = !(w n)) := by
  obtain ⟨m, hm_pos, xc, yc, ac, bc, hxc_mem, hac, hbc, h_odd, hy_ev, h_fall, hS_eq⟩ :=
    extract_circuits_of_periodic_trajectory hS2 x w h_per_x h_per_w h_step h_has_true h_has_false
  have hm26 : m ≤ 26 := circuit_count_le_26_of_S_le_52 ac bc hac hbc (hS_eq ▸ hS52)
  have h_all1 := no_nontrivial_cycle_m_le_26_unconditional hm_pos hm26 xc yc ac bc
    (fun i => by obtain ⟨k, hxk⟩ := hxc_mem i; exact hxk ▸ hx_pos k)
    hac hbc h_odd hy_ev h_fall
  obtain ⟨k₀, hxk₀⟩ := hxc_mem ⟨0, hm_pos⟩
  have hx_k0_1 : x k₀ = 1 := hxk₀.symm.trans (h_all1 ⟨0, hm_pos⟩).1
  have h_triv_fwd : ∀ j : ℕ, x (k₀ + j) = 1 ∨ x (k₀ + j) = 2 := by
    intro j
    induction j with
    | zero => left; simpa using hx_k0_1
    | succ j ih =>
      have hst := h_step (k₀ + j)
      rw [show k₀ + (j + 1) = (k₀ + j) + 1 by omega]
      rcases ih with h1 | h2
      · cases hwj : w (k₀ + j)
        · simp only [IsCollatzStep, hwj, Bool.false_eq_true, ↓reduceIte, h1] at hst
          rcases hst.1 with ⟨u, hu⟩; omega
        · simp only [IsCollatzStep, hwj, ↓reduceIte, h1] at hst
          right; omega
      · cases hwj : w (k₀ + j)
        · simp only [IsCollatzStep, hwj, Bool.false_eq_true, ↓reduceIte, h2] at hst
          left; omega
        · simp only [IsCollatzStep, hwj, ↓reduceIte, h2] at hst
          rcases hst.1 with ⟨u, hu⟩; omega
  have h_per_mul : ∀ q t : ℕ, x (t + q * S) = x t := by
    intro q t
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← add_assoc, h_per_x, ih]
  have hx_all : ∀ n, x n = 1 ∨ x n = 2 := by
    intro n
    have h_eq : x n = x (k₀ + (n + k₀ * S - k₀)) := by
      have h_ge : k₀ ≤ n + k₀ * S := by
        have : k₀ ≤ k₀ * S := Nat.le_mul_of_pos_right k₀ (by omega)
        omega
      rw [show k₀ + (n + k₀ * S - k₀) = n + k₀ * S by omega, h_per_mul]
    rw [h_eq]
    exact h_triv_fwd _
  have hw_alt : ∀ n, w (n + 1) = !(w n) := by
    intro n
    have hst0 := h_step n
    rcases hx_all n with hn1 | hn2
    · have hwn : w n = true := by
        cases h : w n
        · simp [IsCollatzStep, h, hn1] at hst0
        · rfl
      have hxn1 : x (n + 1) = 2 := by simp [IsCollatzStep, hwn, hn1] at hst0; omega
      have hst1 := h_step (n + 1)
      have hwn1 : w (n + 1) = false := by
        cases h : w (n + 1)
        · rfl
        · simp [IsCollatzStep, h, hxn1] at hst1
          rcases hst1.1 with ⟨u, hu⟩; omega
      simp [hwn, hwn1]
    · have hwn : w n = false := by
        cases h : w n
        · rfl
        · simp [IsCollatzStep, h, hn2] at hst0
          rcases hst0.1 with ⟨u, hu⟩; omega
      have hxn1 : x (n + 1) = 1 := by simp [IsCollatzStep, hwn, hn2] at hst0; omega
      have hst1 := h_step (n + 1)
      have hwn1 : w (n + 1) = true := by
        cases h : w (n + 1)
        · simp [IsCollatzStep, h, hxn1] at hst1
        · rfl
      simp [hwn, hwn1]
  exact ⟨hx_all, hw_alt⟩

/-- For any `S ≤ 52`, every `S`-periodic Collatz trajectory with `IsCircularKSwap S k q w (w ∘ (+r))`
is uniquely the `[1, 2]^k` repeat of length `S = 2 * k`. -/
lemma circular_k_swap_le_52_trivial_classification
    (S k r : ℕ) (q : ℕ → ℕ) (hS52 : S ≤ 52)
    (x : ℕ → ℕ) (hx_pos : ∀ n, 1 ≤ x n) (h_per_x : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool) (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S k q w (fun n => w (n + r))) :
    S = 2 * k ∧ ∀ n, x n = 1 ∨ x n = 2 := by
  have hk := hcsw.hsw.hk
  have h2k_le_S : 2 * k ≤ S := (two_mul_k_le_S_and_gap_ge_two hcsw.hsw).1
  have hS2 : 2 ≤ S := by omega
  have hq0_lt : q 0 < S := hcsw.hsw.hq_lt_S 0 hk
  have h_has_tf : (∃ n < S, w n = true) ∧ (∃ n < S, w n = false) := by
    have hsw0 := hcsw.h_swap 0 hk
    have hmod1 : w (q 0 + 1) = w ((q 0 + 1) % S) := by
      rw [per_mod_eq (by omega) w hcsw.h_per_w (q 0 + 1)]
    rcases hsw0 with ⟨ht, hf, _, _⟩ | ⟨hf, ht, _, _⟩
    · exact ⟨⟨q 0, hq0_lt, ht⟩, ⟨(q 0 + 1) % S, Nat.mod_lt _ (by omega), hmod1 ▸ hf⟩⟩
    · exact ⟨⟨(q 0 + 1) % S, Nat.mod_lt _ (by omega), hmod1 ▸ ht⟩, ⟨q 0, hq0_lt, hf⟩⟩
  obtain ⟨hx_all, hw_alt⟩ := periodic_cycle_le_52_trivial hS2 hS52 x hx_pos h_per_x
    w hcsw.h_per_w h_step h_has_tf.1 h_has_tf.2
  have hw_iter : ∀ n t, w (t + n) = Nat.iterate Bool.not n (w t) := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [← add_assoc, hw_alt (t + n), ih t, Function.iterate_succ_apply']
  have h_iter_even : ∀ n : ℕ, n % 2 = 0 → ∀ b : Bool, Nat.iterate Bool.not n b = b := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro hn b
      rcases Nat.lt_or_ge n 2 with hlt2 | hge2
      · have : n = 0 := by omega
        subst this; rfl
      · rw [show n = (n - 2) + 2 by omega, Function.iterate_add_apply,
            Function.iterate_succ_apply', Function.iterate_one, Bool.not_not]
        exact ihn (n - 2) (by omega) (by omega) b
  have h_iter_odd : ∀ n : ℕ, n % 2 = 1 → ∀ b : Bool, Nat.iterate Bool.not n b = !b := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro hn b
      rcases Nat.lt_or_ge n 2 with hlt2 | hge2
      · have : n = 1 := by omega
        subst this; simp
      · rw [show n = (n - 2) + 2 by omega, Function.iterate_add_apply,
            Function.iterate_succ_apply', Function.iterate_one, Bool.not_not]
        exact ihn (n - 2) (by omega) (by omega) b
  have hr_odd : r % 2 = 1 := by
    by_contra hr_ev
    have hr_even : r % 2 = 0 := by omega
    have h_eq_q0 : w (q 0 + r) = w (q 0) := by rw [hw_iter r (q 0), h_iter_even r hr_even]
    rcases hcsw.h_swap 0 hk with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩
    · change w (q 0 + r) = false at h3
      rw [h_eq_q0] at h3
      exact Bool.noConfusion (h1.symm.trans h3)
    · change w (q 0 + r) = true at h3
      rw [h_eq_q0] at h3
      exact Bool.noConfusion (h1.symm.trans h3)
  let Sw : Finset ℕ := (Finset.range k).biUnion (fun i => ({q i, (q i + 1) % S} : Finset ℕ))
  have hSw_card : Sw.card ≤ 2 * k := by
    calc Sw.card
        ≤ ∑ i ∈ Finset.range k, ({q i, (q i + 1) % S} : Finset ℕ).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range k, 2 := Finset.sum_le_sum (fun i _ => by
          have := Finset.card_insert_le (q i) {(q i + 1) % S}
          simp only [Finset.card_singleton] at this
          omega)
      _ = 2 * k := by simp [mul_comm]
  have hS_le_Sw : S ≤ Sw.card := by
    have h_sub : Finset.range S ⊆ Sw := by
      intro n hn
      by_contra hn_not
      have hnS : n < S := Finset.mem_range.mp hn
      have h_no : ∀ i < k, n ≠ q i ∧ n ≠ (q i + 1) % S := by
        intro i hi
        have h_not_mem : n ∉ ({q i, (q i + 1) % S} : Finset ℕ) := fun hm =>
          hn_not (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hm⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h_not_mem
        exact h_not_mem
      have h_ag := hcsw.h_agree n hnS h_no
      have h_flip : w (n + r) = !(w n) := by rw [hw_iter r n, h_iter_odd r hr_odd]
      rw [h_ag] at h_flip
      cases hwn : w n <;> simp [hwn] at h_flip
    simpa [Finset.card_range] using Finset.card_le_card h_sub
  exact ⟨by omega, hx_all⟩

/-!
## 3. Master All-`S` Rotated & Circular `k`-Swap Exclusions and `[1, 2]^k` Classifications
-/

/-- **Master Rotated 3-Swap (`D₀ = 2`) Non-Existence Theorem (Rhin Interface, All `S : ℕ`):**
Covers `S ≤ 52` via `m ≤ 26` and `53 ≤ S` (`49 ≤ S`) via `three_swap_defect2_gap_rhin_ge_49`
with zero finite `decide` enumeration in the `[49, 52]` overlap. -/
theorem no_three_swap_defect2_cycle_rhin
    (S r : ℕ)
    (x : ℕ → ℕ)
    (hx_odd_floor : ∀ k, Odd (x k) → 2 ^ 27 < x k)
    (hx_pos : ∀ k, 1 ≤ x k)
    (h_per_x : ∀ k, x (k + S) = x k)
    (w : ℕ → Bool)
    (h_per_w : ∀ n, w (n + S) = w n)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (t₀ : ℕ) (p : ℕ → ℕ) (f : ℕ → (ℕ → Bool))
    (hS6 : 6 ≤ S)
    (hf0 : f 0 = fun k => w (t₀ + k))
    (hf3 : f 3 = fun k => w (t₀ + r + k))
    (h_disc : HasUpperDiscrepancy S (onesTotal S (f 0)) 2 (f 0))
    (hp0 : p 0 = 0)
    (hp_sep : ∀ i, i + 1 < 3 → p i + 1 < p (i + 1))
    (hp_top : p 2 ≤ 2 * S / 3)
    (h_swaps : ∀ i < 3, IsSingleAdjSwapOn S (p i) (f i) (f (i + 1)))
    {C mu : ℝ} (hC : (1 : ℝ) / 10 ^ 15 ≤ C) (_hmu_nn : 0 ≤ mu) (hmu_le : mu ≤ 14)
    (h_rhin : ∀ S' A' : ℕ, 900 ≤ S' → 3 ^ A' < 2 ^ S' →
      C * (S' : ℝ) ^ (-mu) ≤ (S' : ℝ) * Real.log 2 - (A' : ℝ) * Real.log 3) :
    False := by
  have hsw0 := h_swaps 0 (by norm_num)
  rw [hp0, hf0] at hsw0
  rcases le_or_gt S 52 with hS_small | hS_large
  · have h_has_tf : (∃ k < S, w k = true) ∧ (∃ k < S, w k = false) := by
      have hw0 : w (t₀ + 0) = w ((t₀ + 0) % S) := per_mod_eq (by omega) w h_per_w _
      have hw1 : w (t₀ + 1) = w ((t₀ + 1) % S) := per_mod_eq (by omega) w h_per_w _
      rcases hsw0.2.2 with ⟨ht, hf, _, _⟩ | ⟨hf, ht, _, _⟩
      · exact ⟨⟨(t₀ + 0) % S, Nat.mod_lt _ (by omega), hw0.symm.trans ht⟩,
               ⟨(t₀ + 1) % S, Nat.mod_lt _ (by omega), hw1.symm.trans hf⟩⟩
      · exact ⟨⟨(t₀ + 1) % S, Nat.mod_lt _ (by omega), hw1.symm.trans ht⟩,
               ⟨(t₀ + 0) % S, Nat.mod_lt _ (by omega), hw0.symm.trans hf⟩⟩
    obtain ⟨hx_all, _⟩ := periodic_cycle_le_52_trivial (by omega : 2 ≤ S) hS_small x hx_pos h_per_x
      w h_per_w h_step h_has_tf.1 h_has_tf.2
    have h_ex_odd : ∃ k, Odd (x k) := by
      obtain ⟨k, _, hwk⟩ := h_has_tf.1
      have hst := h_step k
      simp only [IsCollatzStep, hwk, ↓reduceIte] at hst
      exact ⟨k, hst.1⟩
    obtain ⟨k, hodd_k⟩ := h_ex_odd
    have h_fl := hx_odd_floor k hodd_k
    rcases hx_all k with h1 | h2 <;> omega
  · set A := onesTotal S (f 0)
    let xu := fun k => x (t₀ + k)
    let xv := fun k => x (t₀ + r + k)
    have h_eq_u := collatz_block_eq_wordC S (f 0) xu (fun k _ => by
      rw [hf0]; simpa [xu, add_assoc] using h_step (t₀ + k))
    have h_eq_v := collatz_block_eq_wordC S (f 3) xv (fun k _ => by
      rw [hf3]; simpa [xv, add_assoc] using h_step (t₀ + r + k))
    rw [show xu S = xu 0 by simpa [xu] using h_per_x t₀] at h_eq_u
    rw [show xv S = xv 0 by simpa [xv] using h_per_x (t₀ + r)] at h_eq_v
    have hA3 : onesTotal S (f 3) = A :=
      (onesTotal_eq_of_swap (h_swaps 2 (by norm_num))).trans <|
      (onesTotal_eq_of_swap (h_swaps 1 (by norm_num))).trans <|
      onesTotal_eq_of_swap (h_swaps 0 (by norm_num))
    rw [hA3] at h_eq_v
    have hA_pos : 1 ≤ A := by
      unfold A onesTotal
      rcases hsw0.2.2 with ⟨h0, _, _, _⟩ | ⟨_, h1, _, _⟩
      · exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by rw [hf0]; exact h0⟩⟩
      · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by rw [hf0]; exact h1⟩⟩
    have hCu_pos : 1 ≤ wordC S (f 0) := by
      unfold wordC
      rcases hsw0.2.2 with ⟨h0, _, _, _⟩ | ⟨_, h1, _, _⟩
      · refine le_trans ?_
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 0 < S)))
        have h0' : f 0 0 = true := by rw [hf0]; exact h0
        simp only [h0', ↓reduceIte]
        exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
      · refine le_trans ?_
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 1 < S)))
        have h1' : f 0 1 = true := by rw [hf0]; exact h1
        simp only [h1', ↓reduceIte]
        exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
    have h_pow_lt : 3 ^ A < 2 ^ S := by
      have hxu_pos : 0 < xu 0 := hx_pos _
      have h_mul : 3 ^ A * xu 0 < 2 ^ S * xu 0 := by
        calc 3 ^ A * xu 0 < 3 ^ A * xu 0 + wordC S (f 0) := Nat.lt_add_of_pos_right hCu_pos
          _ = 2 ^ S * xu 0 := h_eq_u.symm
      exact (Nat.mul_lt_mul_right hxu_pos).mp h_mul
    have hDu : (2 ^ S - 3 ^ A) * xu 0 = wordC S (f 0) := by
      change 2 ^ S * xu 0 = 3 ^ A * xu 0 + wordC S (f 0) at h_eq_u
      rw [Nat.sub_mul]
      omega
    have hDv : (2 ^ S - 3 ^ A) * xv 0 = wordC S (f 3) := by
      change 2 ^ S * xv 0 = 3 ^ A * xv 0 + wordC S (f 3) at h_eq_v
      rw [Nat.sub_mul]
      omega
    have hW_lt : (2 * S / 3) + 1 < S := by omega
    have h_gap := three_swap_defect2_gap_rhin_ge_49 (by omega : 49 ≤ S) hA_pos h_pow_lt hC hmu_le h_rhin
    exact no_quasi_balanced_k_swap_cycle
      (k := 3) (D₀ := 2) (W := 2 * S / 3)
      (by norm_num) hW_lt hA_pos h_pow_lt p f rfl h_disc hp0 hp_sep
      (by simpa using hp_top) h_swaps (xu 0) (xv 0) hDu hDv
      (by simpa using h_gap)

/-- **100% Unconditional Rotated 3-Swap (`D_rot ≤ 5`) Nontrivial Exclusion:**
Removes BOTH `h_rhin` and `hx_odd_floor` (requires only `∃ k, 2 < x k`) for ALL `S : ℕ`. -/
theorem no_three_swap_defect_le5_cycle_unconditional
    (S r D_rot : ℕ) (hD : D_rot ≤ 5)
    (x : ℕ → ℕ)
    (hx_nontriv : ∃ k, 2 < x k)
    (hx_pos : ∀ k, 1 ≤ x k)
    (h_per_x : ∀ k, x (k + S) = x k)
    (w : ℕ → Bool)
    (h_per_w : ∀ k, w (k + S) = w k)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (t₀ : ℕ) (p : ℕ → ℕ) (f : ℕ → (ℕ → Bool))
    (hS6 : 6 ≤ S)
    (hf0 : f 0 = fun k => w (t₀ + k))
    (hf3 : f 3 = fun k => w (t₀ + r + k))
    (h_disc : HasUpperDiscrepancy S (onesTotal S (f 0)) D_rot (f 0))
    (hp0 : p 0 = 0)
    (hp_sep : ∀ i, i + 1 < 3 → p i + 1 < p (i + 1))
    (hp_top : p 2 ≤ 2 * S / 3)
    (h_swaps : ∀ i < 3, IsSingleAdjSwapOn S (p i) (f i) (f (i + 1))) :
    False := by
  have hsw0 := h_swaps 0 (by norm_num)
  rw [hp0, hf0] at hsw0
  rcases le_or_gt S 52 with hS_small | hS_large
  · have h_has_tf : (∃ k < S, w k = true) ∧ (∃ k < S, w k = false) := by
      have hw0 : w (t₀ + 0) = w ((t₀ + 0) % S) := per_mod_eq (by omega) w h_per_w _
      have hw1 : w (t₀ + 1) = w ((t₀ + 1) % S) := per_mod_eq (by omega) w h_per_w _
      rcases hsw0.2.2 with ⟨ht, hf, _, _⟩ | ⟨hf, ht, _, _⟩
      · exact ⟨⟨(t₀ + 0) % S, Nat.mod_lt _ (by omega), hw0.symm.trans ht⟩,
               ⟨(t₀ + 1) % S, Nat.mod_lt _ (by omega), hw1.symm.trans hf⟩⟩
      · exact ⟨⟨(t₀ + 1) % S, Nat.mod_lt _ (by omega), hw1.symm.trans ht⟩,
               ⟨(t₀ + 0) % S, Nat.mod_lt _ (by omega), hw0.symm.trans hf⟩⟩
    obtain ⟨hx_all, _⟩ := periodic_cycle_le_52_trivial (by omega : 2 ≤ S) hS_small x hx_pos h_per_x
      w h_per_w h_step h_has_tf.1 h_has_tf.2
    obtain ⟨k, hk2⟩ := hx_nontriv
    rcases hx_all k with h1 | h2 <;> omega
  · set A := onesTotal S (f 0)
    let xu := fun k => x (t₀ + k)
    let xv := fun k => x (t₀ + r + k)
    have h_eq_u := collatz_block_eq_wordC S (f 0) xu (fun k _ => by
      rw [hf0]; simpa [xu, add_assoc] using h_step (t₀ + k))
    have h_eq_v := collatz_block_eq_wordC S (f 3) xv (fun k _ => by
      rw [hf3]; simpa [xv, add_assoc] using h_step (t₀ + r + k))
    rw [show xu S = xu 0 by simpa [xu] using h_per_x t₀] at h_eq_u
    rw [show xv S = xv 0 by simpa [xv] using h_per_x (t₀ + r)] at h_eq_v
    have hA3 : onesTotal S (f 3) = A :=
      (onesTotal_eq_of_swap (h_swaps 2 (by norm_num))).trans <|
      (onesTotal_eq_of_swap (h_swaps 1 (by norm_num))).trans <|
      onesTotal_eq_of_swap (h_swaps 0 (by norm_num))
    rw [hA3] at h_eq_v
    have hA_pos : 1 ≤ A := by
      unfold A onesTotal
      rcases hsw0.2.2 with ⟨h0, _, _, _⟩ | ⟨_, h1, _, _⟩
      · exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by rw [hf0]; exact h0⟩⟩
      · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by rw [hf0]; exact h1⟩⟩
    have hCu_pos : 1 ≤ wordC S (f 0) := by
      unfold wordC
      rcases hsw0.2.2 with ⟨h0, _, _, _⟩ | ⟨_, h1, _, _⟩
      · refine le_trans ?_
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 0 < S)))
        have h0' : f 0 0 = true := by rw [hf0]; exact h0
        simp only [h0', ↓reduceIte]
        exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
      · refine le_trans ?_
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 1 < S)))
        have h1' : f 0 1 = true := by rw [hf0]; exact h1
        simp only [h1', ↓reduceIte]
        exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
    have h_pow_lt : 3 ^ A < 2 ^ S := by
      have hxu_pos : 0 < xu 0 := hx_pos _
      have h_mul : 3 ^ A * xu 0 < 2 ^ S * xu 0 := by
        calc 3 ^ A * xu 0 < 3 ^ A * xu 0 + wordC S (f 0) := Nat.lt_add_of_pos_right hCu_pos
          _ = 2 ^ S * xu 0 := h_eq_u.symm
      exact (Nat.mul_lt_mul_right hxu_pos).mp h_mul
    have hDu : (2 ^ S - 3 ^ A) * xu 0 = wordC S (f 0) := by
      change 2 ^ S * xu 0 = 3 ^ A * xu 0 + wordC S (f 0) at h_eq_u
      rw [Nat.sub_mul]
      omega
    have hDv : (2 ^ S - 3 ^ A) * xv 0 = wordC S (f 3) := by
      change 2 ^ S * xv 0 = 3 ^ A * xv 0 + wordC S (f 3) at h_eq_v
      rw [Nat.sub_mul]
      omega
    have hW_lt : (2 * S / 3) + 1 < S := by omega
    have h_gap := three_swap_defect_le5_gap_unconditional hD (by omega : 47 ≤ S) hA_pos h_pow_lt
    exact no_quasi_balanced_k_swap_cycle
      (k := 3) (D₀ := D_rot) (W := 2 * S / 3)
      (by norm_num) hW_lt hA_pos h_pow_lt p f rfl h_disc hp0 hp_sep
      (by simpa using hp_top) h_swaps (xu 0) (xv 0) hDu hDv
      (by simpa using h_gap)

/-- Direct `D_rot = 2` specialization of `no_three_swap_defect_le5_cycle_unconditional`
(zero Rhin hypothesis, zero `2^27` sieve assumption, all `S : ℕ`). -/
theorem no_three_swap_defect2_cycle_unconditional
    (S r : ℕ) (x : ℕ → ℕ)
    (hx_nontriv : ∃ k, 2 < x k) (hx_pos : ∀ k, 1 ≤ x k) (h_per_x : ∀ k, x (k + S) = x k)
    (w : ℕ → Bool) (h_per_w : ∀ k, w (k + S) = w k)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (t₀ : ℕ) (p : ℕ → ℕ) (f : ℕ → (ℕ → Bool)) (hS6 : 6 ≤ S)
    (hf0 : f 0 = fun k => w (t₀ + k)) (hf3 : f 3 = fun k => w (t₀ + r + k))
    (h_disc : HasUpperDiscrepancy S (onesTotal S (f 0)) 2 (f 0))
    (hp0 : p 0 = 0) (hp_sep : ∀ i, i + 1 < 3 → p i + 1 < p (i + 1))
    (hp_top : p 2 ≤ 2 * S / 3) (h_swaps : ∀ i < 3, IsSingleAdjSwapOn S (p i) (f i) (f (i + 1))) :
    False :=
  no_three_swap_defect_le5_cycle_unconditional S r 2 (by omega) x hx_nontriv hx_pos h_per_x
    w h_per_w h_step t₀ p f hS6 hf0 hf3 h_disc hp0 hp_sep hp_top h_swaps

private lemma periodic_csw_onesTotal_pos_and_pow_lt {S k : ℕ} {q : ℕ → ℕ} {w w' : ℕ → Bool}
    (x : ℕ → ℕ) (hx_pos : ∀ n, 1 ≤ x n) (h_per_x : ∀ n, x (n + S) = x n)
    (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S k q w w') :
    1 ≤ onesTotal S w ∧ 3 ^ onesTotal S w < 2 ^ S := by
  have hk := hcsw.hsw.hk
  have hq0_lt : q 0 < S := hcsw.hsw.hq_lt_S 0 hk
  have hA_pos : 1 ≤ onesTotal S w := by
    unfold onesTotal
    have hsw0 := hcsw.h_swap 0 hk
    have hmod1 : w (q 0 + 1) = w ((q 0 + 1) % S) := per_mod_eq (by omega) w hcsw.h_per_w (q 0 + 1)
    rcases hsw0 with ⟨ht, _, _, _⟩ | ⟨_, ht, _, _⟩
    · exact Finset.card_pos.mpr ⟨q 0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq0_lt, ht⟩⟩
    · exact Finset.card_pos.mpr ⟨(q 0 + 1) % S,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), hmod1 ▸ ht⟩⟩
  have hC_pos : 1 ≤ wordC S w := by
    unfold wordC
    have hsw0 := hcsw.h_swap 0 hk
    have hmod1 : w (q 0 + 1) = w ((q 0 + 1) % S) := per_mod_eq (by omega) w hcsw.h_per_w (q 0 + 1)
    rcases hsw0 with ⟨ht, _, _, _⟩ | ⟨_, ht, _, _⟩
    · refine le_trans ?_
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hq0_lt))
      simp only [ht, ↓reduceIte]
      exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
    · refine le_trans ?_
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.mod_lt (q 0 + 1) (by omega : 0 < S))))
      simp only [hmod1 ▸ ht, ↓reduceIte]
      exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
  have h_eq := collatz_block_eq_wordC S w x (fun n _ => h_step n)
  rw [show x S = x 0 by simpa using h_per_x 0] at h_eq
  have hx0_pos : 0 < x 0 := hx_pos 0
  have h_mul_lt : 3 ^ onesTotal S w * x 0 < 2 ^ S * x 0 := by omega
  exact ⟨hA_pos, (Nat.mul_lt_mul_right hx0_pos).mp h_mul_lt⟩

/-- **Complete All-`S` Unconditional Classification of Circular 3-Swap (`D₀ ≤ 2`) Cycles:**
With zero Rhin hypothesis and zero `2^27` floor assumption, any `S`-periodic Collatz trajectory
admitting `IsCircularKSwap S 3 q w (fun n => w (n + r))` with `HasUpperDiscrepancy S (onesTotal S w) D₀ w`
(`D₀ ≤ 2`) is uniquely the length-`6` repeat `[1, 2, 1, 2, 1, 2]` (`S = 6`). -/
theorem periodic_three_swap_defect2_classification
    (S r D₀ : ℕ) (hD₀ : D₀ ≤ 2) (q : ℕ → ℕ)
    (x : ℕ → ℕ) (hx_pos : ∀ n, 1 ≤ x n) (h_per_x : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool) (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S 3 q w (fun n => w (n + r)))
    (h_disc : HasUpperDiscrepancy S (onesTotal S w) D₀ w) :
    S = 6 ∧ ∀ n, x n = 1 ∨ x n = 2 := by
  rcases le_or_gt S 52 with hS52 | hS53
  · simpa using circular_k_swap_le_52_trivial_classification S 3 r q hS52 x hx_pos h_per_x w h_step hcsw
  · exfalso
    obtain ⟨hA_pos, h_lt⟩ := periodic_csw_onesTotal_pos_and_pow_lt x hx_pos h_per_x h_step hcsw
    have h_disc2 : HasUpperDiscrepancy S (onesTotal S w) 2 w :=
      hasUpperDiscrepancy_mono hD₀ h_disc
    have h_gap := three_swap_defect_le5_gap_unconditional (D := 2 * 2 + 1) (by omega)
      (by omega : 47 ≤ S) hA_pos h_lt
    exact no_periodic_circular_k_swap_cycle S 3 r 2 q x hx_pos h_per_x w h_step hcsw h_disc2
      (by simpa using h_gap)

/-- Nontrivial corollary for `periodic_three_swap_defect2_classification`. -/
theorem no_nontrivial_periodic_three_swap_defect2_cycle_unconditional
    (S r D₀ : ℕ) (hD₀ : D₀ ≤ 2) (q : ℕ → ℕ)
    (x : ℕ → ℕ) (hx_nontriv : ∃ n, 2 < x n) (hx_pos : ∀ n, 1 ≤ x n)
    (h_per_x : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool) (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S 3 q w (fun n => w (n + r)))
    (h_disc : HasUpperDiscrepancy S (onesTotal S w) D₀ w) :
    False := by
  obtain ⟨_, hx_triv⟩ := periodic_three_swap_defect2_classification S r D₀ hD₀ q x hx_pos h_per_x
    w h_step hcsw h_disc
  obtain ⟨n, hn⟩ := hx_nontriv
  rcases hx_triv n with h1 | h2 <;> omega

/-- **Complete All-`S` Unconditional Classification of Circular 4-Swap (`D₀ ≤ 1`) Cycles:**
Any `S`-periodic trajectory with `IsCircularKSwap S 4 q w (fun n => w (n + r))` and discrepancy
`D₀ ≤ 1` is uniquely `[1, 2]^4` (`S = 8`). -/
theorem periodic_four_swap_defect1_classification
    (S r D₀ : ℕ) (hD₀ : D₀ ≤ 1) (q : ℕ → ℕ)
    (x : ℕ → ℕ) (hx_pos : ∀ n, 1 ≤ x n) (h_per_x : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool) (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S 4 q w (fun n => w (n + r)))
    (h_disc : HasUpperDiscrepancy S (onesTotal S w) D₀ w) :
    S = 8 ∧ ∀ n, x n = 1 ∨ x n = 2 := by
  rcases le_or_gt S 52 with hS52 | hS53
  · simpa using circular_k_swap_le_52_trivial_classification S 4 r q hS52 x hx_pos h_per_x w h_step hcsw
  · exfalso
    obtain ⟨hA_pos, h_lt⟩ := periodic_csw_onesTotal_pos_and_pow_lt x hx_pos h_per_x h_step hcsw
    have h_disc1 : HasUpperDiscrepancy S (onesTotal S w) 1 w :=
      hasUpperDiscrepancy_mono hD₀ h_disc
    have h_gap := four_swap_defect_le4_gap_unconditional (D := 2 * 1 + 1) (by omega)
      (by omega : 47 ≤ S) hA_pos h_lt
    exact no_periodic_circular_k_swap_cycle S 4 r 1 q x hx_pos h_per_x w h_step hcsw h_disc1
      (by simpa using h_gap)

/-- Nontrivial corollary for `periodic_four_swap_defect1_classification`. -/
theorem no_nontrivial_periodic_four_swap_defect1_cycle_unconditional
    (S r D₀ : ℕ) (hD₀ : D₀ ≤ 1) (q : ℕ → ℕ)
    (x : ℕ → ℕ) (hx_nontriv : ∃ n, 2 < x n) (hx_pos : ∀ n, 1 ≤ x n)
    (h_per_x : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool) (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S 4 q w (fun n => w (n + r)))
    (h_disc : HasUpperDiscrepancy S (onesTotal S w) D₀ w) :
    False := by
  obtain ⟨_, hx_triv⟩ := periodic_four_swap_defect1_classification S r D₀ hD₀ q x hx_pos h_per_x
    w h_step hcsw h_disc
  obtain ⟨n, hn⟩ := hx_nontriv
  rcases hx_triv n with h1 | h2 <;> omega

/-- **Complete All-`S` Unconditional Classification of Balanced Circular 5-Swap (`D₀ = 0`) Cycles:**
Any `S`-periodic trajectory with `IsCircularKSwap S 5 q w (fun n => w (n + r))` and exact zero
discrepancy `D₀ = 0` is uniquely `[1, 2]^5` (`S = 10`). -/
theorem periodic_five_swap_balanced_classification
    (S r : ℕ) (q : ℕ → ℕ)
    (x : ℕ → ℕ) (hx_pos : ∀ n, 1 ≤ x n) (h_per_x : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool) (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S 5 q w (fun n => w (n + r)))
    (h_disc : HasUpperDiscrepancy S (onesTotal S w) 0 w) :
    S = 10 ∧ ∀ n, x n = 1 ∨ x n = 2 := by
  rcases le_or_gt S 52 with hS52 | hS53
  · simpa using circular_k_swap_le_52_trivial_classification S 5 r q hS52 x hx_pos h_per_x w h_step hcsw
  · exfalso
    obtain ⟨hA_pos, h_lt⟩ := periodic_csw_onesTotal_pos_and_pow_lt x hx_pos h_per_x h_step hcsw
    have h_gap := five_swap_defect_le1_gap_unconditional (D := 2 * 0 + 1) (by omega)
      (by omega : 47 ≤ S) hA_pos h_lt
    exact no_periodic_circular_k_swap_cycle S 5 r 0 q x hx_pos h_per_x w h_step hcsw h_disc
      (by simpa using h_gap)

/-- Nontrivial corollary for `periodic_five_swap_balanced_classification`. -/
theorem no_nontrivial_periodic_five_swap_balanced_cycle_unconditional
    (S r : ℕ) (q : ℕ → ℕ)
    (x : ℕ → ℕ) (hx_nontriv : ∃ n, 2 < x n) (hx_pos : ∀ n, 1 ≤ x n)
    (h_per_x : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool) (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S 5 q w (fun n => w (n + r)))
    (h_disc : HasUpperDiscrepancy S (onesTotal S w) 0 w) :
    False := by
  obtain ⟨_, hx_triv⟩ := periodic_five_swap_balanced_classification S r q x hx_pos h_per_x
    w h_step hcsw h_disc
  obtain ⟨n, hn⟩ := hx_nontriv
  rcases hx_triv n with h1 | h2 <;> omega

/-!
## 4. Non-Vacuity Witness (Anti-False-Positive Gate)
-/

private def trivX (n : ℕ) : ℕ := if n % 2 = 0 then 1 else 2
private def trivW (n : ℕ) : Bool := decide (n % 2 = 0)

/-- Explicit witness confirming `periodic_three_swap_defect2_classification` is non-vacuous and
`S = 6` is realized by `[1, 2, 1, 2, 1, 2]` with `k = 3, q i = 2 * i, r = 1, D₀ = 1 ≤ 2`. -/
theorem trivial_six_step_three_swap_witness :
    (∀ n, 1 ≤ trivX n) ∧
    (∀ n, trivX (n + 6) = trivX n) ∧
    (∀ n, IsCollatzStep (trivW n) (trivX n) (trivX (n + 1))) ∧
    IsCircularKSwap 6 3 (fun i => 2 * i) trivW (fun n => trivW (n + 1)) ∧
    HasUpperDiscrepancy 6 (onesTotal 6 trivW) 1 trivW := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n; unfold trivX; split_ifs <;> omega
  · intro n; unfold trivX; rw [show (n + 6) % 2 = n % 2 by omega]
  · intro n
    unfold trivW trivX IsCollatzStep
    rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
    · have hn1' : (n + 1) % 2 = 1 := by omega
      simp [hn0, hn1']
    · have hn1' : (n + 1) % 2 = 0 := by omega
      simp [hn1, hn1']
  · refine ⟨⟨by decide, fun i hi => by omega, fun i hi => by omega, by omega⟩,
      fun n => by unfold trivW; rw [show (n + 6) % 2 = n % 2 by omega],
      fun n => by unfold trivW; rw [show (n + 1 + 6) % 2 = (n + 1) % 2 by omega], ?_, ?_⟩
    · intro n hn hno
      exfalso
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hno 0 (by decide)).1 rfl
      · exact (hno 0 (by decide)).2 (by decide)
      · exact (hno 1 (by decide)).1 rfl
      · exact (hno 1 (by decide)).2 (by decide)
      · exact (hno 2 (by decide)).1 rfl
      · exact (hno 2 (by decide)).2 (by decide)
    · intro i _hi
      left
      unfold trivW
      have hev : (2 * i) % 2 = 0 := by omega
      have hodd : (2 * i + 1) % 2 = 1 := by omega
      have hev2 : (2 * i + 1 + 1) % 2 = 0 := by omega
      simp [hev, hodd, hev2]
  · have h_tot : onesTotal 6 trivW = 3 := by decide
    rw [h_tot]
    intro a b hab hb6
    have h_all : ∀ a0 b0 : Fin 7, a0.val < b0.val → b0.val ≤ 6 →
        ((Finset.Ioo a0.val b0.val).filter (fun i => trivW i = true)).card * 6 ≤
          (b0.val - a0.val) * 3 + 1 * 6 := by
      decide
    exact h_all ⟨a, by omega⟩ ⟨b, by omega⟩ hab hb6

end CollatzAnalytic.NoThreeSwapDefect2Cycles
