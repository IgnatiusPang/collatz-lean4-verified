import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import CollatzLean.KrasikovLagariasPowerLaw

/-!
## References & Attribution
- Mathematical method: I. Krasikov and J. C. Lagarias, "Bounds for the 3x+1 problem using
  difference inequalities", *Acta Arithmetica* 109 (2003), 237–258 (`krasikov-lagarias2003`).
- Lean 4 LP-certificate inspiration (`Grid50` / `Krasikov50`, exponent `0.8676`):
  M. Sharpe, `msharpe248/collatz`, licensed under the MIT License (`sharpe-collatz`).
  Independent clean-room Lean 4 formalization adapted to `CollatzLean.reachesOneCount`.
-/

namespace CollatzAnalytic.KrasikovPowerLawReal

/-- **Krasikov–Lagarias Unconditional `X^{0.85}` Density Theorem (`Real.rpow`):**
    There exists an explicit constant `C > 0` such that for all `X ≥ 1`,
    `C * (X : ℝ) ^ (0.85 : ℝ) ≤ (CollatzLean.reachesOneCount X : ℝ)`. -/
theorem reachesOneCount_rpow_85 :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (0.85 : ℝ) ≤ (CollatzLean.reachesOneCount X : ℝ) := by
  have hk_pos : (0 : ℝ) < (CollatzLean.krasikovConst : ℝ) :=
    Nat.cast_pos.mpr CollatzLean.krasikovConst_pos
  have hk20_pos : (0 : ℝ) < (CollatzLean.krasikovConst : ℝ) ^ (1 / 20 : ℝ) :=
    Real.rpow_pos_of_pos hk_pos _
  refine ⟨((CollatzLean.krasikovConst : ℝ) ^ (1 / 20 : ℝ))⁻¹, inv_pos.mpr hk20_pos, ?_⟩
  intro X hX
  have hnat : (X : ℝ) ^ (17 : ℕ) ≤
      (CollatzLean.krasikovConst : ℝ) * (CollatzLean.reachesOneCount X : ℝ) ^ (20 : ℕ) := by
    exact_mod_cast CollatzLean.krasikov_lagarias_power_law_17_20 X
  have hX_nonneg : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hcnt_nonneg : (0 : ℝ) ≤ (CollatzLean.reachesOneCount X : ℝ) := Nat.cast_nonneg _
  have hrpow := Real.rpow_le_rpow (pow_nonneg hX_nonneg 17) hnat (by norm_num : (0 : ℝ) ≤ 1 / 20)
  have hlhs : ((X : ℝ) ^ (17 : ℕ)) ^ (1 / 20 : ℝ) = (X : ℝ) ^ (0.85 : ℝ) := by
    rw [← Real.rpow_natCast (X : ℝ) 17, ← Real.rpow_mul hX_nonneg]
    norm_num
  have hrhs :
      ((CollatzLean.krasikovConst : ℝ) * (CollatzLean.reachesOneCount X : ℝ) ^ (20 : ℕ)) ^ (1 / 20 : ℝ) =
        (CollatzLean.krasikovConst : ℝ) ^ (1 / 20 : ℝ) * (CollatzLean.reachesOneCount X : ℝ) := by
    rw [Real.mul_rpow hk_pos.le (pow_nonneg hcnt_nonneg 20),
      ← Real.rpow_natCast (CollatzLean.reachesOneCount X : ℝ) 20,
      ← Real.rpow_mul hcnt_nonneg]
    norm_num
  rw [hlhs, hrhs] at hrpow
  calc
    ((CollatzLean.krasikovConst : ℝ) ^ (1 / 20 : ℝ))⁻¹ * (X : ℝ) ^ (0.85 : ℝ)
        ≤ ((CollatzLean.krasikovConst : ℝ) ^ (1 / 20 : ℝ))⁻¹ *
            ((CollatzLean.krasikovConst : ℝ) ^ (1 / 20 : ℝ) * (CollatzLean.reachesOneCount X : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow (inv_nonneg.mpr hk20_pos.le)
    _ = (CollatzLean.reachesOneCount X : ℝ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hk20_pos.ne', one_mul]

/-- Unconditional existence of an exponent `γ > 0.84` (namely `γ = 0.85`) beating Krasikov–Lagarias (2003). -/
theorem reachesOneCount_rpow_gt_84 :
    ∃ γ : ℝ, (0.84 : ℝ) < γ ∧ ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ γ ≤ (CollatzLean.reachesOneCount X : ℝ) :=
  ⟨0.85, by norm_num, reachesOneCount_rpow_85⟩

/-- Classical Krasikov–Lagarias `X^{0.84}` lower-bound form as an immediate corollary of `0.85`. -/
theorem reachesOneCount_rpow_84 :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (0.84 : ℝ) ≤ (CollatzLean.reachesOneCount X : ℝ) := by
  obtain ⟨C, hC, h85⟩ := reachesOneCount_rpow_85
  refine ⟨C, hC, fun X hX => ?_⟩
  have h1X : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hexp : (X : ℝ) ^ (0.84 : ℝ) ≤ (X : ℝ) ^ (0.85 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1X (by norm_num)
  exact le_trans (mul_le_mul_of_nonneg_left hexp hC.le) (h85 X hX)

end CollatzAnalytic.KrasikovPowerLawReal
