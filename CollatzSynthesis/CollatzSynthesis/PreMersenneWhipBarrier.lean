import CollatzLean.PreMersenneWhip
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Phase 64 Milestone 6: Barrier `B-29` — the Pre-Mersenne Whip

Attack A2 couples the integer scale `g n`, Hamming weight `popcount n`, and the trailing-run fuel
`lsbOnesRun n` into `streakBurnoutPot g α β n = g n + α * popcount n + β * lsbOnesRun n`.
The exact whip `s_m ↦ M_m = 2^(2m+1) - 1 ↦ T_m` (`CollatzLean.preMersenne_whip`) with
`M_m < s_m < T_m`, `popcount : m + 1 → 2m + 1 → 2m + 1`, `lsbOnesRun : 1 → 2m + 1 → 2m` blocks it:

* **`pre_mersenne_whip_blocks`:** for every `m ≥ 1`, every `Monotone g`, every `α ≥ 0` and every
  `β`, the potential cannot both burn fuel on the Mersenne rising step (`V T_m < V M_m`) and
  decrease from the seed within two steps (`V M_m < V s_m ∨ V T_m < V s_m`).
* **`no_streak_burnout_popcount_lyapunov_above_134m` (`B-29`):** hence for every `m ≥ 14` there is
  an odd `n > 2^27` in `{s_m, M_m}` with `V n ≤ V (syracuseStep n)` which is either a rising-streak
  state (`2 ≤ lsbOnesRun n`) or also fails the two-step decrease.
* **Escape direction (machine-checked `example`):** the hypothesis `0 ≤ α` is necessary — with
  `g = 0`, `α = -10`, `β = 1` both decreases hold at `m = 14`.
-/

namespace CollatzSynthesis

open CollatzLean

/-- Streak-burnout potential `g n + α * popcount n + β * lsbOnesRun n`. -/
def streakBurnoutPot (g : ℕ → ℝ) (α β : ℝ) (n : ℕ) : ℝ :=
  g n + α * (popcount n : ℝ) + β * (lsbOnesRun n : ℝ)

/-- **Pre-Mersenne Whip obstruction (`pre_mersenne_whip_blocks`), uniform in `m ≥ 1`.** -/
theorem pre_mersenne_whip_blocks (m : ℕ) (hm : 1 ≤ m) (g : ℕ → ℝ) (hg : Monotone g)
    (α β : ℝ) (hα : 0 ≤ α) :
    ¬ (streakBurnoutPot g α β (whipTop m) < streakBurnoutPot g α β (whipMersenne m) ∧
        (streakBurnoutPot g α β (whipMersenne m) < streakBurnoutPot g α β (preMersenneSeed m) ∨
          streakBurnoutPot g α β (whipTop m) < streakBurnoutPot g α β (preMersenneSeed m))) := by
  have hw := preMersenne_whip m hm
  have hMs : g (whipMersenne m) ≤ g (preMersenneSeed m) := hg (Nat.le_of_lt hw.mersenne_lt_seed)
  have hsT : g (preMersenneSeed m) ≤ g (whipTop m) := hg (Nat.le_of_lt hw.seed_lt_top)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hαm : 0 ≤ α * (m : ℝ) := mul_nonneg hα (by linarith)
  unfold streakBurnoutPot
  rw [hw.popcount_seed, hw.popcount_mersenne, hw.popcount_top, hw.run_seed, hw.run_mersenne,
    hw.run_top]
  push_cast
  rintro ⟨h1, h2⟩
  have hβ : 0 < β := by linarith
  have hβm : β ≤ β * (m : ℝ) := by nlinarith
  rcases h2 with h2 | h2 <;> nlinarith

/-- **Barrier `B-29` (`no_streak_burnout_popcount_lyapunov_above_134m`):** for **every** index
    `m ≥ 14`, every `Monotone g : ℕ → ℝ`, every `α ≥ 0` and every `β : ℝ`, there exists an odd
    `n > 134,217,728` in the whip `{preMersenneSeed m, whipMersenne m}` failing one-step decrease of
    `streakBurnoutPot g α β`, and which is either a rising-streak state (`2 ≤ lsbOnesRun n`, where
    streak-burnout calculus demands a one-step decrease) or also fails the two-step decrease. -/
theorem no_streak_burnout_popcount_lyapunov_above_134m (m : ℕ) (hm : 14 ≤ m)
    (g : ℕ → ℝ) (hg : Monotone g) (α β : ℝ) (hα : 0 ≤ α) :
    ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧ (n = preMersenneSeed m ∨ n = whipMersenne m) ∧
      streakBurnoutPot g α β n ≤ streakBurnoutPot g α β (syracuseStep n) ∧
      (2 ≤ lsbOnesRun n ∨ streakBurnoutPot g α β n ≤ streakBurnoutPot g α β (iterSyracuse 2 n)) := by
  have hw := preMersenne_whip m (by omega)
  obtain ⟨hM_big, hs_big, _⟩ := preMersenne_whip_above_134m m hm
  have hblock := pre_mersenne_whip_blocks m (by omega) g hg α β hα
  by_cases h1 : streakBurnoutPot g α β (whipTop m) < streakBurnoutPot g α β (whipMersenne m)
  · have h2 : ¬ streakBurnoutPot g α β (whipMersenne m) <
        streakBurnoutPot g α β (preMersenneSeed m) := fun h => hblock ⟨h1, Or.inl h⟩
    have h3 : ¬ streakBurnoutPot g α β (whipTop m) <
        streakBurnoutPot g α β (preMersenneSeed m) := fun h => hblock ⟨h1, Or.inr h⟩
    have hiter : iterSyracuse 2 (preMersenneSeed m) = whipTop m := by
      show syracuseStep (syracuseStep (preMersenneSeed m)) = whipTop m
      rw [hw.step_seed, hw.step_mersenne]
    refine ⟨preMersenneSeed m, hs_big, hw.seed_odd, Or.inl rfl, ?_, Or.inr ?_⟩
    · rw [hw.step_seed]; exact not_lt.mp h2
    · rw [hiter]; exact not_lt.mp h3
  · refine ⟨whipMersenne m, hM_big, hw.mersenne_odd, Or.inr rfl, ?_, Or.inl ?_⟩
    · rw [hw.step_mersenne]; exact not_lt.mp h1
    · rw [hw.run_mersenne]; omega

/-- **`B-29` non-vacuity witness above `2^27` (`m = 14`):** with `g = id`, `α = 0`, `β = 17`, the barrier fires on the concrete
    whip `715,827,881 → 2^29 - 1 → 805,306,367`. -/
example :
    134217728 < 715827881 ∧ syracuseStep 715827881 = 536870911 ∧
    syracuseStep 536870911 = 805306367 ∧
    ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧ (n = 715827881 ∨ n = 536870911) ∧
      streakBurnoutPot (fun k => (k : ℝ)) 0 17 n ≤
        streakBurnoutPot (fun k => (k : ℝ)) 0 17 (syracuseStep n) := by
  obtain ⟨hs, hM, _, hw⟩ := preMersenne_whip_14
  refine ⟨by norm_num, hw.step_seed, hw.step_mersenne, ?_⟩
  obtain ⟨n, hn, hodd, hmem, hle, _⟩ :=
    no_streak_burnout_popcount_lyapunov_above_134m 14 (by norm_num) (fun k => (k : ℝ))
      (fun _ _ hab => Nat.cast_le.mpr hab) 0 17 (le_refl 0)
  rw [hs, hM] at hmem
  exact ⟨n, hn, hodd, hmem, hle⟩

/-- **Minimum escape direction for `B-29` (`α < 0`):** with `g = 0`, `α = -10`, `β = 1` the
    potential decreases on the Mersenne rising step (`-262 < -261`) AND from the seed
    (`-261 < -149`), so the sign hypothesis `0 ≤ α` cannot be dropped. -/
example :
    streakBurnoutPot (fun _ => 0) (-10) 1 805306367 < streakBurnoutPot (fun _ => 0) (-10) 1 536870911 ∧
    streakBurnoutPot (fun _ => 0) (-10) 1 536870911 < streakBurnoutPot (fun _ => 0) (-10) 1 715827881 := by
  obtain ⟨_, _, _, hw⟩ := preMersenne_whip_14
  unfold streakBurnoutPot
  rw [hw.popcount_seed, hw.popcount_mersenne, hw.popcount_top, hw.run_seed, hw.run_mersenne,
    hw.run_top]
  norm_num

end CollatzSynthesis
