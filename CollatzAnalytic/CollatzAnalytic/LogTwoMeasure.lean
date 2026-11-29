/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.NumberTheory.Real.Irrational
import CollatzAnalytic.LogTwoIntegral
import CollatzAnalytic.IrrationalityCriterion

/-!
# Phase 39D: An effective irrationality measure for `log 2` (unconditional)

Combining

* `lcmUpTo_le` (`lcm(1..n) ≤ 4^n`),
* the integrals `logInt n = ∫₁² (u-1)ⁿ(2-u)ⁿ/uⁿ⁺¹ du` (`0 < logInt n ≤ (11/64)ⁿ`, strictly
  decreasing, and `lcmUpTo n * logInt n ∈ ℤ log 2 + ℤ`), and
* the criterion `Approximants1.measure`,

we obtain `log_two_irrationality_measure`:

`∀ M N : ℤ, 1 ≤ M → 1 ≤ |M * log 2 - N| * (1000000 * M ^ 9)`,

and in particular `irrational_log_two`. No hypothesis is assumed.
-/

namespace CollatzAnalytic

open Real

/-- Denominators `q n = lcm(1..n) * logCentral n`. -/
def logTwoQ (n : ℕ) : ℤ := ((lcmUpTo n * logCentral n : ℕ) : ℤ)

/-- Numerators, extracted from `logInt_arithmetic`. -/
noncomputable def logTwoP (n : ℕ) : ℤ := Classical.choose (logInt_arithmetic n)

theorem logTwo_spec (n : ℕ) :
    (logTwoQ n : ℝ) * log 2 - (logTwoP n : ℝ) = (lcmUpTo n : ℝ) * logInt n := by
  have h := Classical.choose_spec (logInt_arithmetic n)
  unfold logTwoQ logTwoP
  push_cast at h ⊢
  linarith

theorem lcmUpTo_cast_pos (n : ℕ) : (0 : ℝ) < lcmUpTo n := by
  exact_mod_cast lcmUpTo_pos n

theorem logTwo_growth (n : ℕ) : |(logTwoQ n : ℝ)| ≤ 1 * (841 / 36 : ℝ) ^ n := by
  unfold logTwoQ
  have h1 : (lcmUpTo n : ℝ) ≤ 4 ^ n := by exact_mod_cast lcmUpTo_le n
  have h2 := logCentral_le_real n
  rw [one_mul, abs_of_nonneg (by positivity)]
  push_cast
  calc (lcmUpTo n : ℝ) * (logCentral n : ℝ) ≤ 4 ^ n * (841 / 144 : ℝ) ^ n :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (841 / 36 : ℝ) ^ n := by rw [← mul_pow]; norm_num

theorem logTwo_decay (n : ℕ) :
    |(logTwoQ n : ℝ) * log 2 - (logTwoP n : ℝ)| ≤ 1 / (16 / 11 : ℝ) ^ n := by
  rw [logTwo_spec]
  have hD := lcmUpTo_cast_pos n
  have hI := logInt_pos n
  rw [abs_of_pos (mul_pos hD hI)]
  have h1 : (lcmUpTo n : ℝ) ≤ 4 ^ n := by exact_mod_cast lcmUpTo_le n
  have h2 := logInt_le n
  calc (lcmUpTo n : ℝ) * logInt n ≤ 4 ^ n * (11 / 64 : ℝ) ^ n :=
        mul_le_mul h1 h2 hI.le (by positivity)
    _ = 1 / (16 / 11 : ℝ) ^ n := by
        rw [← mul_pow, ← one_div_pow]; congr 1; norm_num

theorem logTwo_nondeg (n : ℕ) : logTwoP n * logTwoQ (n + 1) ≠ logTwoP (n + 1) * logTwoQ n := by
  intro h
  have hR : (logTwoP n : ℝ) * (logTwoQ (n + 1) : ℝ) = (logTwoP (n + 1) : ℝ) * (logTwoQ n : ℝ) := by
    exact_mod_cast h
  have hp := logTwo_spec n
  have hp' := logTwo_spec (n + 1)
  have hD := lcmUpTo_cast_pos n
  have hD' := lcmUpTo_cast_pos (n + 1)
  have hq : (logTwoQ n : ℝ) = (lcmUpTo n : ℝ) * (logCentral n : ℝ) := by
    unfold logTwoQ; push_cast; ring
  have hq' : (logTwoQ (n + 1) : ℝ) = (lcmUpTo (n + 1) : ℝ) * (logCentral (n + 1) : ℝ) := by
    unfold logTwoQ; push_cast; ring
  have hkey : (lcmUpTo n : ℝ) * logInt n * (logTwoQ (n + 1) : ℝ)
      = (lcmUpTo (n + 1) : ℝ) * logInt (n + 1) * (logTwoQ n : ℝ) := by
    linear_combination -(logTwoQ (n + 1) : ℝ) * hp + (logTwoQ n : ℝ) * hp' - hR
  rw [hq, hq'] at hkey
  have hDD : (0 : ℝ) < (lcmUpTo n : ℝ) * (lcmUpTo (n + 1) : ℝ) := mul_pos hD hD'
  have hcancel : (lcmUpTo n : ℝ) * (lcmUpTo (n + 1) : ℝ) * (logInt n * (logCentral (n + 1) : ℝ))
      = (lcmUpTo n : ℝ) * (lcmUpTo (n + 1) : ℝ) * (logInt (n + 1) * (logCentral n : ℝ)) := by
    linear_combination hkey
  have heq := mul_left_cancel₀ hDD.ne' hcancel
  have hL : (1 : ℝ) ≤ logCentral n := by exact_mod_cast logCentral_pos n
  have hLL : (logCentral n : ℝ) ≤ logCentral (n + 1) := by exact_mod_cast logCentral_mono n
  have hI := logInt_pos n
  have hlt := logInt_succ_lt n
  have h1 : logInt (n + 1) * (logCentral n : ℝ) < logInt n * (logCentral n : ℝ) :=
    mul_lt_mul_of_pos_right hlt (by linarith)
  have h2 : logInt n * (logCentral n : ℝ) ≤ logInt n * (logCentral (n + 1) : ℝ) :=
    mul_le_mul_of_nonneg_left hLL hI.le
  linarith

/-- The explicit rational approximations of `log 2`. -/
noncomputable def logTwoApproximants : Approximants1 (log 2) 1 1 (841 / 36) (16 / 11) where
  q := logTwoQ
  p := logTwoP
  growth := logTwo_growth
  decay := logTwo_decay
  nondeg := logTwo_nondeg

/-- **Effective irrationality measure for `log 2`** (unconditional). -/
theorem log_two_irrationality_measure (M N : ℤ) (hM : 1 ≤ M) :
    1 ≤ |(M : ℝ) * log 2 - N| * (1000000 * (M : ℝ) ^ 9) := by
  have h := logTwoApproximants.measure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    9 (by norm_num) M N hM
  have hM0 : (0 : ℝ) ≤ (M : ℝ) ^ 9 := by positivity
  have hK : (2 * 1 * (2 * 1 * (16 / 11 : ℝ) ^ 2) ^ 9) ≤ 1000000 := by norm_num
  calc (1 : ℝ) ≤ |(M : ℝ) * log 2 - N| * (2 * 1 * (2 * 1 * (16 / 11 : ℝ) ^ 2) ^ 9 * (M : ℝ) ^ 9) := h
    _ ≤ |(M : ℝ) * log 2 - N| * (1000000 * (M : ℝ) ^ 9) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK hM0) (abs_nonneg _)

/-- `log 2` is irrational. -/
theorem irrational_log_two : Irrational (log 2) := by
  rintro ⟨r, hr⟩
  have hden : (1 : ℤ) ≤ (r.den : ℤ) := by exact_mod_cast r.den_pos
  have h := log_two_irrationality_measure (r.den : ℤ) r.num hden
  have hzero : ((r.den : ℤ) : ℝ) * log 2 - (r.num : ℝ) = 0 := by
    rw [← hr, Rat.cast_def]
    have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
    push_cast
    field_simp
    ring
  rw [hzero, abs_zero, zero_mul] at h
  linarith

end CollatzAnalytic
