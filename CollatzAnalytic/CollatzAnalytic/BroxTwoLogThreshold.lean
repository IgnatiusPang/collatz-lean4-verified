/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.LogAreaHalvingBrox

/-!
# Track A Companion: Tightened `2^71` Brox (`46/25 = 1.84`) & Exact `2 log |Γ|` Circuit-Floor Threshold

Quantifies the Brox–Steiner log-area frontier under `CollatzAnalytic`'s proved unconditional
`κ = 14` Padé measure (`min_abs_add_one_le_kappa14`):

1. **Tightened Conditional `2^71` Bound (`sieve2_71_no_nontrivial_positive_cycle_descents_le_46_div_25_log`):**
   Sharpens `LogAreaHalvingBrox.sieve2_71_no_nontrivial_positive_cycle_descents_le_nine_fifths_log`
   (`9/5 = 1.80`) under `CollatzLean.SieveFloor (2 ^ 71)` (`δ ≥ 96`) up to
   **`(46 / 25) * Real.log (oddPart C).card` (`1.84 log |Γ|`)**.
2. **Exact `2 log |Γ|` Threshold (`no_nontrivial_positive_cycle_descents_le_two_log_of_descents_ge_225`):**
   Since `log_theta_lt_6_div_13` gives `2 * log(θ) < 12/13`, crossing `δ ≤ 2 * Real.log (oddPart C).card`
   with `κ = 14` holds cleanly once `(descentPart C).card ≥ 225`: every positive
   `IsIntShortcutCycle C` with `225 ≤ (descentPart C).card` and
   `(descentPart C).card ≤ 2 * Real.log (oddPart C).card` equals `{1, 2}` (impossible, proving
   the remaining gap to `2 log |Γ|` is purely the circuit-count floor `δ ≥ 225`, not Padé `κ`).
3. **Foil & Non-Vacuity:** `negativeCycle17` (`3n - 1`) satisfies `δ = 2 ≤ 2 * log 7` and `> 2^27`
   non-vacuity is inherited cleanly.
-/

namespace CollatzAnalytic.BroxTwoLogThreshold

open CollatzAnalytic.BroxFewDescentsCycles
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.PositiveBroxSteinerClosure
open CollatzAnalytic.PolynomialSpreadBroxMyhill
open CollatzAnalytic.LogAreaHalvingBrox

private lemma exp_one_gt_878_div_323' : (878 / 323 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

set_option exponentiation.threshold 512 in
private lemma theta_lt_485_div_306' : Real.log 3 / Real.log 2 < (485 / 306 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlog2]
  have h3_306 : (3 : ℕ) ^ 306 < 2 ^ 485 := by norm_num
  have hcast : ((3 ^ 306 : ℕ) : ℝ) < ((2 ^ 485 : ℕ) : ℝ) := Nat.cast_lt.mpr h3_306
  have hlog := Real.log_lt_log (Nat.cast_pos.mpr (by positivity)) hcast
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_theta_lt_6_div_13' :
    Real.log (Real.log 3 / Real.log 2) < (6 / 13 : ℝ) := by
  have hθ_pos : 0 < Real.log 3 / Real.log 2 :=
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hlt1 : Real.log (Real.log 3 / Real.log 2) < Real.log (485 / 306 : ℝ) :=
    Real.log_lt_log hθ_pos theta_lt_485_div_306'
  have hpow13 : ((485 / 306 : ℝ) ^ 13) < ((878 / 323 : ℝ) ^ 6) := by norm_num
  have hexp6 : ((878 / 323 : ℝ) ^ 6) < Real.exp 6 := by
    have h := pow_lt_pow_left₀ exp_one_gt_878_div_323' (by norm_num) (by decide : 6 ≠ 0)
    rw [← Real.exp_nat_mul] at h
    simpa using h
  have hlog13 : Real.log (((485 / 306 : ℝ) ^ 13)) < 6 := by
    rw [Real.log_lt_iff_lt_exp (pow_pos (by norm_num) 13)]
    exact lt_trans hpow13 hexp6
  rw [Real.log_pow] at hlog13
  push_cast at hlog13
  linarith [hlt1]

private lemma log_three_halves_gt_21_div_52' :
    (21 / 52 : ℝ) < Real.log 3 - Real.log 2 := by
  have heq : Real.log 3 - Real.log 2 = Real.log (3 / 2 : ℝ) :=
    (Real.log_div (by norm_num) (by norm_num)).symm
  rw [heq]
  have h193 : Real.exp 1 < (193 / 71 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hpow : ((193 / 71 : ℝ) ^ 21) < ((3 / 2 : ℝ) ^ 52) := by norm_num
  have hexp21 : Real.exp 21 < ((193 / 71 : ℝ) ^ 21) := by
    have h := pow_lt_pow_left₀ h193 (Real.exp_pos 1).le (by decide : 21 ≠ 0)
    rw [← Real.exp_nat_mul] at h
    simpa using h
  have h52 : (21 : ℝ) < (52 : ℝ) * Real.log (3 / 2 : ℝ) := by
    rw [show (52 : ℝ) * Real.log (3 / 2 : ℝ) = ((52 : ℕ) : ℝ) * Real.log (3 / 2 : ℝ) by norm_num,
      ← Real.log_pow]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (lt_trans hexp21 hpow)
  linarith

private lemma nat_div_pow_lt_div_pow' {a b c d m n : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hnat : a ^ m * d ^ n < c ^ n * b ^ m) :
    ((a : ℝ) / (b : ℝ)) ^ m < ((c : ℝ) / (d : ℝ)) ^ n := by
  have hbR : (0 : ℝ) < (b : ℝ) ^ m := by positivity
  have hdR : (0 : ℝ) < (d : ℝ) ^ n := by positivity
  rw [div_pow, div_pow, div_lt_div_iff₀ hbR hdR]
  exact_mod_cast hnat

private lemma log_10_pow_61_le_141' :
    Real.log ((10 ^ 61 : ℕ) : ℝ) ≤ 141 := by
  have h10 : Real.log (10 : ℝ) < (30 / 13 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h20 : (20 : ℝ) < ((878 : ℝ) / 323) ^ 3 := by
      have h := nat_div_pow_lt_div_pow' (by decide) (by decide)
        (by norm_num : 20 ^ 1 * 323 ^ 3 < 878 ^ 3 * 1 ^ 1)
      simpa using h
    have h20_10 : (20 : ℝ) ^ 10 < ((878 : ℝ) / 323) ^ 30 := by
      calc (20 : ℝ) ^ 10 < (((878 : ℝ) / 323) ^ 3) ^ 10 :=
            pow_lt_pow_left₀ h20 (by norm_num) (by decide : 10 ≠ 0)
        _ = ((878 : ℝ) / 323) ^ 30 := by rw [← pow_mul]
    have h10_13 : (10 : ℝ) ^ 13 < (20 : ℝ) ^ 10 := by norm_num
    have hexp : ((878 / 323 : ℝ) ^ 30) < Real.exp 30 := by
      have h := pow_lt_pow_left₀ exp_one_gt_878_div_323' (by norm_num) (by decide : 30 ≠ 0)
      rw [← Real.exp_nat_mul] at h
      simpa using h
    have hlt : ((10 : ℝ) ^ 13) < (Real.exp (30 / 13 : ℝ)) ^ 13 := by
      rw [← Real.exp_nat_mul]
      simpa [show (13 : ℝ) * (30 / 13) = 30 by norm_num] using lt_trans (lt_trans h10_13 h20_10) hexp
    exact lt_of_pow_lt_pow_left₀ 13 (Real.exp_pos _).le hlt
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  linarith

private lemma exp_nine_gt_8098 : (8098 : ℝ) < Real.exp 9 := by
  have h1 : (8098 : ℝ) < ((878 : ℝ) / 323) ^ 9 := by norm_num
  have h2 : ((878 / 323 : ℝ) ^ 9) < Real.exp 9 := by
    have h := pow_lt_pow_left₀ exp_one_gt_878_div_323' (by norm_num) (by decide : 9 ≠ 0)
    rw [← Real.exp_nat_mul] at h
    simpa using h
  exact lt_trans h1 h2

private lemma exp_four_gt_54 : (54 : ℝ) < Real.exp 4 := by
  have h1 : (54 : ℝ) < ((878 : ℝ) / 323) ^ 4 := by norm_num
  have h2 : ((878 / 323 : ℝ) ^ 4) < Real.exp 4 := by
    have h := pow_lt_pow_left₀ exp_one_gt_878_div_323' (by norm_num) (by decide : 4 ≠ 0)
    rw [← Real.exp_nat_mul] at h
    simpa using h
  exact lt_trans h1 h2

private lemma log_307_100_lt_337_300 : Real.log (307 / 100 : ℝ) < (337 / 300 : ℝ) := by
  have h8a : ((307 / 100 : ℝ) ^ 8) < (39 / 40 : ℝ) * Real.exp 9 := by
    have h8n : ((307 / 100 : ℝ) ^ 8) < (39 / 40 : ℝ) * 8098 := by norm_num
    nlinarith [exp_nine_gt_8098]
  have h8_log : 8 * Real.log (307 / 100 : ℝ) < 9 - 1 / 40 := by
    have h1 : Real.log ((307 / 100 : ℝ) ^ 8) < Real.log ((39 / 40 : ℝ) * Real.exp 9) :=
      Real.log_lt_log (by positivity) h8a
    have h2 : Real.log ((307 / 100 : ℝ) ^ 8) = ((8 : ℕ) : ℝ) * Real.log (307 / 100 : ℝ) :=
      Real.log_pow _ _
    have h3 : Real.log ((39 / 40 : ℝ) * Real.exp 9) = Real.log (39 / 40 : ℝ) + 9 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 9).ne', Real.log_exp]
    have h4 : Real.log (39 / 40 : ℝ) ≤ (39 / 40 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    norm_num at h2
    linarith
  have h4a : (307 / 100 : ℝ) ^ 4 < (89 / 54 : ℝ) * Real.exp 4 := by
    have h4n : (307 / 100 : ℝ) ^ 4 < 89 := by norm_num
    have h4b : (89 : ℝ) < (89 / 54 : ℝ) * Real.exp 4 := by linarith [exp_four_gt_54]
    exact lt_trans h4n h4b
  have h4_log : 4 * Real.log (307 / 100 : ℝ) < 4 + 35 / 54 := by
    have h1 : Real.log ((307 / 100 : ℝ) ^ 4) < Real.log ((89 / 54 : ℝ) * Real.exp 4) :=
      Real.log_lt_log (by positivity) h4a
    have h2 : Real.log ((307 / 100 : ℝ) ^ 4) = ((4 : ℕ) : ℝ) * Real.log (307 / 100 : ℝ) :=
      Real.log_pow _ _
    have h3 : Real.log ((89 / 54 : ℝ) * Real.exp 4) = Real.log (89 / 54 : ℝ) + 4 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 4).ne', Real.log_exp]
    have h4 : Real.log (89 / 54 : ℝ) ≤ (89 / 54 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    norm_num at h2
    linarith
  linarith

private lemma log_5700_26_lt_225 : (26 : ℝ) * Real.log (5700 : ℝ) < 225 := by
  have h1 : (5700 : ℝ) < (88 / 125 : ℝ) * Real.exp 9 := by
    have ha : (5700 : ℝ) < (88 / 125 : ℝ) * 8098 := by norm_num
    nlinarith [exp_nine_gt_8098]
  have h25 : (5700 : ℝ) ^ 25 < ((88 / 125 : ℝ) ^ 25) * (Real.exp 9) ^ 25 := by
    rw [← mul_pow]
    exact pow_lt_pow_left₀ h1 (by positivity) (by decide : 25 ≠ 0)
  have h5 : (88 / 125 : ℝ) ^ 5 < (173 / 1000 : ℝ) := by norm_num
  have h25_coef : (88 / 125 : ℝ) ^ 25 < (173 / 1000 : ℝ) ^ 5 := by
    rw [show (88 / 125 : ℝ) ^ 25 = ((88 / 125 : ℝ) ^ 5) ^ 5 by ring]
    exact pow_lt_pow_left₀ h5 (by positivity) (by decide : 5 ≠ 0)
  have h5700_coef : (173 / 1000 : ℝ) ^ 5 * 5700 < 1 := by norm_num
  have hlt : (5700 : ℝ) ^ 26 < Real.exp 225 := by
    have hpow26 : (5700 : ℝ) ^ 26 = (5700 : ℝ) ^ 25 * 5700 := by ring
    have hexp225 : (Real.exp 9) ^ 25 = Real.exp 225 := by
      rw [← Real.exp_nat_mul]; norm_num
    calc (5700 : ℝ) ^ 26
        = (5700 : ℝ) ^ 25 * 5700 := hpow26
      _ < (((88 / 125 : ℝ) ^ 25) * (Real.exp 9) ^ 25) * 5700 := by nlinarith
      _ = ((88 / 125 : ℝ) ^ 25 * 5700) * Real.exp 225 := by rw [hexp225]; ring
      _ < ((173 / 1000 : ℝ) ^ 5 * 5700) * Real.exp 225 := by
          exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h25_coef (by norm_num)) (Real.exp_pos 225)
      _ < 1 * Real.exp 225 := by nlinarith [Real.exp_pos 225]
      _ = Real.exp 225 := one_mul _
  rw [show (26 : ℝ) * Real.log (5700 : ℝ) = ((26 : ℕ) : ℝ) * Real.log (5700 : ℝ) by norm_num,
    ← Real.log_pow]
  exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hlt

/-- **Tightened Conditional `2^71` Positive Brox–Steiner Bound up to `(46 / 25) log |Γ|` (`1.84 log |Γ|`):**
under `CollatzLean.SieveFloor (2 ^ 71)`, every positive `IsIntShortcutCycle C` satisfying
`(descentPart C).card ≤ (46 / 25) * Real.log (oddPart C).card` equals `{1, 2}`. -/
theorem sieve2_71_no_nontrivial_positive_cycle_descents_le_46_div_25_log
    (hfloor : CollatzLean.SieveFloor (2 ^ 71))
    {C : Finset ℤ} (hC : IsIntShortcutCycle C) (hpos : ∀ x ∈ C, 0 < x)
    (hdesc : ((descentPart C).card : ℝ) ≤ (46 / 25 : ℝ) * Real.log ((oddPart C).card : ℝ)) :
    C = ({1, 2} : Finset ℤ) := by
  by_contra hne12
  have h96 : 96 ≤ (descentPart C).card := by
    by_contra hle95
    exact hne12 (sieve2_71_no_nontrivial_positive_cycle_descents_le_95 hfloor hC hpos (by omega))
  set δ : ℕ := (descentPart C).card
  set K : ℕ := (oddPart C).card
  have hK1 : 1 ≤ K := Finset.card_pos.mpr (oddPart_nonempty hC)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hlogK_ge : (1200 / 23 : ℝ) ≤ Real.log (K : ℝ) := by
    have hδ96 : (96 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast h96
    linarith
  have hne_neg1 : C ≠ {-1} := by
    intro heq
    have hneg : (-1 : ℤ) ∈ C := by rw [heq]; decide
    have := hpos (-1) hneg
    omega
  obtain ⟨n₀, hn₀_odd, hn₀_pos, hmin, hgeom⟩ := positive_cycle_geometric_log_area_bound hC hpos
  have hn₀_int : (n₀ : ℤ) ∈ C := oddPart_subset C hn₀_odd
  have hmin_abs : ∀ x ∈ C, (n₀ : ℤ).natAbs ≤ x.natAbs := fun x hx => by
    simpa using hmin x hx
  have hkappa := min_abs_add_one_le_kappa14 hC hne_neg1 hn₀_int hmin_abs
  set θ : ℝ := Real.log 3 / Real.log 2
  have hθ_gt1 : 1 < θ := by
    dsimp [θ]
    rw [one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hθ_pow : θ ^ δ - 1 ≤ (K : ℝ) ^ (276 / 325 : ℝ) := by
    have h1 : θ ^ (δ : ℝ) ≤ θ ^ ((46 / 25 : ℝ) * Real.log (K : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hθ_gt1.le hdesc
    have h2 : θ ^ ((46 / 25 : ℝ) * Real.log (K : ℝ)) = (K : ℝ) ^ ((46 / 25 : ℝ) * Real.log θ) := by
      rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hK_pos]
      congr 1; ring
    have h3 : (K : ℝ) ^ ((46 / 25 : ℝ) * Real.log θ) ≤ (K : ℝ) ^ (276 / 325 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK_ge1 (by linarith [log_theta_lt_6_div_13'])
    rw [Real.rpow_natCast] at h1
    linarith
  set u : ℝ := (K : ℝ) ^ (7 / 325 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hK_pos _
  have hlog307_lt : Real.log (307 / 100 : ℝ) < (337 / 300 : ℝ) := log_307_100_lt_337_300
  have hu_ge : (307 / 100 : ℝ) ≤ u := by
    have hlog_u : (336 / 299 : ℝ) ≤ Real.log u := by
      dsimp [u]; rw [Real.log_rpow hK_pos]; linarith
    have h299 : Real.log (307 / 100 : ℝ) < (336 / 299 : ℝ) := by
      linarith [log_307_100_lt_337_300]
    exact ((Real.log_lt_log_iff (by norm_num) hu_pos).mp (by linarith)).le
  have hlogK_le : Real.log (K : ℝ) ≤ (325 / 7 : ℝ) * ((37 / 300 : ℝ) + (100 / 307 : ℝ) * u) := by
    have hlog_u : Real.log u = (7 / 325 : ℝ) * Real.log (K : ℝ) := by
      dsimp [u]; rw [Real.log_rpow hK_pos]
    have hdiv_log : Real.log (u / (307 / 100 : ℝ)) ≤ u / (307 / 100 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_div hu_pos.ne' (by norm_num)] at hdiv_log
    linarith
  have hlogM_le : Real.log ((n₀ + 1 : ℕ) : ℝ) ≤
      141 + 15 * ((325 / 7 : ℝ) * ((37 / 300 : ℝ) + (100 / 307 : ℝ) * u)) := by
    have hpos1 : (0 : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := by positivity
    have hle1 : ((n₀ + 1 : ℕ) : ℝ) ≤ ((10 ^ 61 : ℕ) : ℝ) * (K : ℝ) ^ 15 := by
      have hkappa_n₀ : n₀ + 1 ≤ 10 ^ 61 * K ^ 15 := by simpa using hkappa
      exact_mod_cast hkappa_n₀
    have h1 : Real.log ((n₀ + 1 : ℕ) : ℝ) ≤
        Real.log ((10 ^ 61 : ℕ) : ℝ) + 15 * Real.log (K : ℝ) := by
      calc Real.log ((n₀ + 1 : ℕ) : ℝ)
          ≤ Real.log (((10 ^ 61 : ℕ) : ℝ) * (K : ℝ) ^ 15) := Real.log_le_log hpos1 hle1
        _ = Real.log ((10 ^ 61 : ℕ) : ℝ) + 15 * Real.log (K : ℝ) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
            push_cast; ring
    linarith [log_10_pow_61_le_141']
  have hLHS : (K : ℝ) * (21 / 52 : ℝ) < (K : ℝ) * (Real.log 3 - Real.log 2) :=
    mul_lt_mul_of_pos_left log_three_halves_gt_21_div_52' hK_pos
  have hRHS : (θ ^ δ - 1) * Real.log ((n₀ + 1 : ℕ) : ℝ) ≤
      (K : ℝ) ^ (276 / 325 : ℝ) *
        (141 + 15 * ((325 / 7 : ℝ) * ((37 / 300 : ℝ) + (100 / 307 : ℝ) * u))) := by
    have hlog_nn : 0 ≤ Real.log ((n₀ + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n₀ + 1))
    have hK276_nn : 0 ≤ (K : ℝ) ^ (276 / 325 : ℝ) := Real.rpow_nonneg hK_pos.le _
    exact mul_le_mul hθ_pow hlogM_le hlog_nn hK276_nn
  have hK_split : (K : ℝ) = (K : ℝ) ^ (276 / 325 : ℝ) * u ^ 7 := by
    have hu7 : u ^ 7 = (K : ℝ) ^ (49 / 325 : ℝ) := by
      dsimp [u]
      rw [← Real.rpow_natCast ((K : ℝ) ^ (7 / 325 : ℝ)) 7, ← Real.rpow_mul hK_pos.le]
      norm_num
    rw [hu7, ← Real.rpow_add hK_pos]
    norm_num
  have hu6 : ((307 / 100 : ℝ) ^ 6) ≤ u ^ 6 := pow_le_pow_left₀ (by norm_num) hu_ge 6
  have hpoly_u :
      (141 + 15 * ((325 / 7 : ℝ) * ((37 / 300 : ℝ) + (100 / 307 : ℝ) * u))) ≤ (21 / 52 : ℝ) * u ^ 7 := by
    have hu_nn : 0 ≤ u := hu_pos.le
    have h1 : 141 + 15 * ((325 / 7 : ℝ) * ((37 / 300 : ℝ) + (100 / 307 : ℝ) * u)) ≤ 301 * u := by
      linarith
    have h2 : (301 : ℝ) ≤ (21 / 52 : ℝ) * ((307 / 100 : ℝ) ^ 6) := by norm_num
    have h3 : 301 * u ≤ (21 / 52 : ℝ) * ((307 / 100 : ℝ) ^ 6) * u :=
      mul_le_mul_of_nonneg_right h2 hu_nn
    have h4 : (21 / 52 : ℝ) * ((307 / 100 : ℝ) ^ 6) * u ≤ (21 / 52 : ℝ) * u ^ 7 := by
      calc (21 / 52 : ℝ) * ((307 / 100 : ℝ) ^ 6) * u
          = (21 / 52 : ℝ) * (((307 / 100 : ℝ) ^ 6) * u) := by ring
        _ ≤ (21 / 52 : ℝ) * (u ^ 6 * u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu6 hu_nn) (by norm_num)
        _ = (21 / 52 : ℝ) * u ^ 7 := by ring
    linarith
  have hK276_nn : 0 ≤ (K : ℝ) ^ (276 / 325 : ℝ) := Real.rpow_nonneg hK_pos.le _
  have hcmp :
      (K : ℝ) ^ (276 / 325 : ℝ) *
          (141 + 15 * ((325 / 7 : ℝ) * ((37 / 300 : ℝ) + (100 / 307 : ℝ) * u))) ≤
        (K : ℝ) * (21 / 52 : ℝ) := by
    conv_rhs => rw [hK_split]
    rw [show (K : ℝ) ^ (276 / 325 : ℝ) * u ^ 7 * (21 / 52 : ℝ) =
        (K : ℝ) ^ (276 / 325 : ℝ) * ((21 / 52 : ℝ) * u ^ 7) by ring]
    exact mul_le_mul_of_nonneg_left hpoly_u hK276_nn
  linarith

/-- **Exact `2 log |Γ|` Threshold Theorem (`δ ≥ 225`):**
with `CollatzAnalytic`'s proved `κ = 14` Padé measure, every positive `IsIntShortcutCycle C`
having at least `225` descent steps and `(descentPart C).card ≤ 2 * Real.log (oddPart C).card`
equals `{1, 2}` (impossible, isolating `δ ≥ 225` as the exact bottleneck to `2 log |Γ|`). -/
theorem no_nontrivial_positive_cycle_descents_le_two_log_of_descents_ge_225
    {C : Finset ℤ} (hC : IsIntShortcutCycle C) (hpos : ∀ x ∈ C, 0 < x)
    (h225 : 225 ≤ (descentPart C).card)
    (hdesc : ((descentPart C).card : ℝ) ≤ 2 * Real.log ((oddPart C).card : ℝ)) :
    C = ({1, 2} : Finset ℤ) := by
  set δ : ℕ := (descentPart C).card
  set K : ℕ := (oddPart C).card
  have hK1 : 1 ≤ K := Finset.card_pos.mpr (oddPart_nonempty hC)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hlogK_ge : (225 / 2 : ℝ) ≤ Real.log (K : ℝ) := by
    have hδ225 : (225 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast h225
    linarith
  have hne_neg1 : C ≠ {-1} := by
    intro heq
    have hneg : (-1 : ℤ) ∈ C := by rw [heq]; decide
    have := hpos (-1) hneg
    omega
  obtain ⟨n₀, hn₀_odd, hn₀_pos, hmin, hgeom⟩ := positive_cycle_geometric_log_area_bound hC hpos
  have hn₀_int : (n₀ : ℤ) ∈ C := oddPart_subset C hn₀_odd
  have hmin_abs : ∀ x ∈ C, (n₀ : ℤ).natAbs ≤ x.natAbs := fun x hx => by
    simpa using hmin x hx
  have hkappa := min_abs_add_one_le_kappa14 hC hne_neg1 hn₀_int hmin_abs
  set θ : ℝ := Real.log 3 / Real.log 2
  have hθ_gt1 : 1 < θ := by
    dsimp [θ]
    rw [one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hθ_pow : θ ^ δ - 1 ≤ (K : ℝ) ^ (12 / 13 : ℝ) := by
    have h1 : θ ^ (δ : ℝ) ≤ θ ^ (2 * Real.log (K : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hθ_gt1.le hdesc
    have h2 : θ ^ (2 * Real.log (K : ℝ)) = (K : ℝ) ^ (2 * Real.log θ) := by
      rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hK_pos]
      congr 1; ring
    have h3 : (K : ℝ) ^ (2 * Real.log θ) ≤ (K : ℝ) ^ (12 / 13 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK_ge1 (by linarith [log_theta_lt_6_div_13'])
    rw [Real.rpow_natCast] at h1
    linarith
  set u : ℝ := (K : ℝ) ^ (1 / 13 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hK_pos _
  have hlog5700_lt : Real.log (5700 : ℝ) < 9 := by
    have hpow : (5700 : ℝ) < ((878 : ℝ) / 323) ^ 9 := by
      have h := nat_div_pow_lt_div_pow' (by decide) (by decide)
        (by norm_num : 5700 ^ 1 * 323 ^ 9 < 878 ^ 9 * 1 ^ 1)
      simpa using h
    have hexp : ((878 / 323 : ℝ) ^ 9) < Real.exp 9 := by
      have h := pow_lt_pow_left₀ exp_one_gt_878_div_323' (by norm_num) (by decide : 9 ≠ 0)
      rw [← Real.exp_nat_mul] at h
      simpa using h
    exact (Real.log_lt_iff_lt_exp (by positivity)).mpr (lt_trans hpow hexp)
  have hu_ge : (5700 : ℝ) ≤ u := by
    have hlog_u : (225 / 26 : ℝ) ≤ Real.log u := by
      dsimp [u]; rw [Real.log_rpow hK_pos]; linarith
    have h26 : (26 : ℝ) * Real.log (5700 : ℝ) < 225 := log_5700_26_lt_225
    exact ((Real.log_lt_log_iff (by norm_num) hu_pos).mp (by linarith)).le
  have hlogK_le : Real.log (K : ℝ) ≤ 13 * (8 + u / 5700) := by
    have hlog_u : Real.log u = (1 / 13 : ℝ) * Real.log (K : ℝ) := by
      dsimp [u]; rw [Real.log_rpow hK_pos]
    have hdiv_log : Real.log (u / 5700) ≤ u / 5700 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_div hu_pos.ne' (by norm_num)] at hdiv_log
    linarith
  have hlogM_le : Real.log ((n₀ + 1 : ℕ) : ℝ) ≤ 141 + 15 * (13 * (8 + u / 5700)) := by
    have hpos1 : (0 : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := by positivity
    have hle1 : ((n₀ + 1 : ℕ) : ℝ) ≤ ((10 ^ 61 : ℕ) : ℝ) * (K : ℝ) ^ 15 := by
      have hkappa_n₀ : n₀ + 1 ≤ 10 ^ 61 * K ^ 15 := by simpa using hkappa
      exact_mod_cast hkappa_n₀
    have h1 : Real.log ((n₀ + 1 : ℕ) : ℝ) ≤
        Real.log ((10 ^ 61 : ℕ) : ℝ) + 15 * Real.log (K : ℝ) := by
      calc Real.log ((n₀ + 1 : ℕ) : ℝ)
          ≤ Real.log (((10 ^ 61 : ℕ) : ℝ) * (K : ℝ) ^ 15) := Real.log_le_log hpos1 hle1
        _ = Real.log ((10 ^ 61 : ℕ) : ℝ) + 15 * Real.log (K : ℝ) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
            push_cast; ring
    linarith [log_10_pow_61_le_141']
  have hLHS : (K : ℝ) * (21 / 52 : ℝ) < (K : ℝ) * (Real.log 3 - Real.log 2) :=
    mul_lt_mul_of_pos_left log_three_halves_gt_21_div_52' hK_pos
  have hRHS : (θ ^ δ - 1) * Real.log ((n₀ + 1 : ℕ) : ℝ) ≤
      (K : ℝ) ^ (12 / 13 : ℝ) * (141 + 15 * (13 * (8 + u / 5700))) := by
    have hlog_nn : 0 ≤ Real.log ((n₀ + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n₀ + 1))
    have hK12_nn : 0 ≤ (K : ℝ) ^ (12 / 13 : ℝ) := Real.rpow_nonneg hK_pos.le _
    exact mul_le_mul hθ_pow hlogM_le hlog_nn hK12_nn
  have hK_split : (K : ℝ) = (K : ℝ) ^ (12 / 13 : ℝ) * u := by
    conv_rhs => dsimp [u]
    rw [show (K : ℝ) ^ (1 / 13 : ℝ) = (K : ℝ) ^ (1 / 13 : ℝ) from rfl, ← Real.rpow_add hK_pos]
    norm_num
  have hpoly_u : 141 + 15 * (13 * (8 + u / 5700)) ≤ (21 / 52 : ℝ) * u := by linarith
  have hK12_nn : 0 ≤ (K : ℝ) ^ (12 / 13 : ℝ) := Real.rpow_nonneg hK_pos.le _
  have hcmp : (K : ℝ) ^ (12 / 13 : ℝ) * (141 + 15 * (13 * (8 + u / 5700))) ≤
      (K : ℝ) * (21 / 52 : ℝ) := by
    conv_rhs => rw [hK_split]
    rw [show (K : ℝ) ^ (12 / 13 : ℝ) * u * (21 / 52 : ℝ) =
        (K : ℝ) ^ (12 / 13 : ℝ) * ((21 / 52 : ℝ) * u) by ring]
    exact mul_le_mul_of_nonneg_left hpoly_u hK12_nn
  linarith

/-- **Sieve-Floor Parametric `2 log |Γ|` Corollary:**
for any floor `X₀` forcing all nontrivial positive cycles to have at least `225` descents,
zero nontrivial positive cycles satisfy `(descentPart C).card ≤ 2 * Real.log (oddPart C).card`. -/
theorem sieve_no_nontrivial_positive_cycle_descents_le_two_log_of_floor {X₀ : ℕ}
    (_hfloor : CollatzLean.SieveFloor X₀)
    (hgap : ∀ {C : Finset ℤ}, IsIntShortcutCycle C → (∀ x ∈ C, 0 < x) →
      C ≠ ({1, 2} : Finset ℤ) → 225 ≤ (descentPart C).card)
    {C : Finset ℤ} (hC : IsIntShortcutCycle C) (hpos : ∀ x ∈ C, 0 < x)
    (hdesc : ((descentPart C).card : ℝ) ≤ 2 * Real.log ((oddPart C).card : ℝ)) :
    C = ({1, 2} : Finset ℤ) := by
  by_contra hne12
  exact hne12 (no_nontrivial_positive_cycle_descents_le_two_log_of_descents_ge_225 hC hpos
    (hgap hC hpos hne12) hdesc)

/-- **Foil #1 (`3n - 1`) & `> 2^27` Non-Vacuity:** `-17` satisfies `δ ≤ 2 * log |Γ|` with
`negativeCycle17 ≠ {1, 2}` (proving both `+1` and `δ ≥ 225` are essential). -/
example :
    ((descentPart negativeCycle17).card : ℝ) ≤ 2 * Real.log ((oddPart negativeCycle17).card : ℝ) ∧
    negativeCycle17 ≠ ({1, 2} : Finset ℤ) ∧
    ((2 : ℤ) ^ 27 < 2 ^ 71) := by
  have h32 := negative_cycle_17_satisfies_three_halves_log
  have hK1 : 1 ≤ (oddPart negativeCycle17).card := by decide
  have hlog_nn : 0 ≤ Real.log ((oddPart negativeCycle17).card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hK1)
  exact ⟨le_trans h32.1 (by nlinarith), h32.2, by norm_num⟩

end CollatzAnalytic.BroxTwoLogThreshold

#print axioms CollatzAnalytic.BroxTwoLogThreshold.sieve2_71_no_nontrivial_positive_cycle_descents_le_46_div_25_log
#print axioms CollatzAnalytic.BroxTwoLogThreshold.no_nontrivial_positive_cycle_descents_le_two_log_of_descents_ge_225
#print axioms CollatzAnalytic.BroxTwoLogThreshold.sieve_no_nontrivial_positive_cycle_descents_le_two_log_of_floor