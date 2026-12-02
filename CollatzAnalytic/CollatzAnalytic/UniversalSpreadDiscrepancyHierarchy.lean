/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GenSpreadAndDiscrepancy

/-!
# Universal `(2, b, c)` Spread–Discrepancy Hierarchy & `3x + c` Unbounded Barrier
(`CollatzAnalytic.UniversalSpreadDiscrepancyHierarchy`)

Generalizes the `c = 1` finite-spread run and discrepancy hierarchy to arbitrary odd-step
piecewise-affine maps `T_{2,b,c}` (`b ≥ 3` odd, `c ≥ 1` odd) and demonstrates an exact
closed-form barrier family showing why `c > 1` permits unbounded spread and discrepancy where
`c = 1` collapses to Mersenne `1`-circuits:

1. **Strict Power-of-Two Spread Run Bounds (`strict_pow_two_spread_run_bounds`):**
   On any positive `(2, b, c)` cycle `f` confined to `[m, M]` (`1 ≤ m`):
   - Every consecutive `0`-run of length `L` satisfies `2 ^ L * m ≤ M`; hence under
     `M < 2 ^ K * b * m` we obtain `2 ^ L < 2 ^ K * b` and the sharp cap `L ≤ K + Nat.log 2 b`,
     while under `M < 2 ^ K * m` we obtain `L < K` (`L ≤ K - 1` for `K ≥ 1`).
   - Every consecutive `1`-run of length `R` satisfies `b ^ R * m ≤ 2 ^ R * M` (strict `<` when
     `1 ≤ R`); hence under `M < 2 ^ K * b * m` we have `b ^ R < 2 ^ (R + K) * b` and
     `((b : ℝ) / 2) ^ R ≤ (M : ℝ) / m < (2 : ℝ) ^ K * b` (and `b ^ R < 2 ^ (R + K)` under
     `M < 2 ^ K * m`).

2. **Universal `(b, c, K)` Window Discrepancy Hierarchy (`strict_pow_two_spread_window_discrepancy`):**
   For any cyclic parity word `w` (`1 ≤ S = w.length`, odd count `A = shortcutOnes w`) realizing a
   positive integer `(2, b, c)` cycle bounded in `[m, M]` with `M < 2 ^ K * b * m` (`1 ≤ K`),
   and any cyclic subword `u` of length `L` with odd count `A_u = shortcutOnes u`:
   - Exact integer window bounds: `b ^ A_u * m ≤ 2 ^ L * M` (`b ^ A_u < 2 ^ (L + K) * b`) and
     `m ^ (A_u + 1) * 2 ^ L ≤ (b * m + c) ^ A_u * M`;
   - Explicit linear log-discrepancy bound in `(K, log b, c / (b * m))`:
     `|(L : ℝ) * Real.log 2 - (A_u : ℝ) * Real.log (b : ℝ)| ≤ (K : ℝ) * Real.log 2 + Real.log (b : ℝ) + (A_u : ℝ) * ((c : ℝ) / ((b : ℝ) * (m : ℝ)))`
     (and dividing by `Real.log 2`, `|(L : ℝ) - α * (A_u : ℝ)| ≤ K + α + A_u * (c / (b * m * log 2))`,
     with the `+ α` term omitted whenever `M < 2 ^ K * m`);
   - Local-vs-global `1`-density discrepancy bound:
     `|(S : ℝ) * (A_u : ℝ) - (A : ℝ) * (L : ℝ)| * Real.log 2 ≤ (A : ℝ) * ((K : ℝ) * Real.log 2 + Real.log (b : ℝ)) + 2 * (A : ℝ) * (A_u : ℝ) * ((c : ℝ) / ((b : ℝ) * (m : ℝ)))`
     and `|(A_u : ℝ) - ((A : ℝ) / (S : ℝ)) * (L : ℝ)| ≤ (K : ℝ) + α + 2 * (A_u : ℝ) * (c / (b * m * Real.log 2))`;
   - Two-window discrepancy bound across any two length-`L` windows of counts `A₁, A₂`:
     `|(A₁ : ℝ) - (A₂ : ℝ)| * Real.log (b : ℝ) ≤ 2 * ((K : ℝ) * Real.log 2 + Real.log (b : ℝ)) + (L : ℝ) * ((c : ℝ) / ((b : ℝ) * (m : ℝ)))`.

3. **Unbounded Discrepancy Barrier Family for `3x + c` (`unbounded_discrepancy_realised_by_three_x_plus_c`):**
   For every `K ≥ 1`, taking `w_K := 1^K 0^{K+1}` (length `2 * K + 1`, odd count `K`),
   `c_K := 2 ^ (2 * K + 1) - 3 ^ K` (odd, `≥ 1`), and `x_0 := 3 ^ K - 2 ^ K` (odd, `≥ 1`), the
   closed-form intermediate states
   `x_j := 3 ^ K - 3 ^ j * 2 ^ (K - j) + (3 ^ j - 2 ^ j) * 2 ^ (2 * K + 1 - j)` (`0 ≤ j ≤ K`)
   followed by `K + 1` exact halvings from `x_K = 2 ^ (K + 1) * x_0` realize a positive periodic
   `T_{2,3,c_K}` cycle of word `w_K`, minimum `x_0`, maximum `2 ^ (K + 1) * x_0`, spread
   `2 ^ (K + 1) > 2 ^ K`, and `0`-run length `K + 1 > K`.
   By contrast, for `c = 1` (`3x + 1`), `genHornerDrift 2 3 w_K = 3 ^ K - 2 ^ K < c_K` for every
   `K ≥ 1`, so `w_K` is **never** realized by any positive integer `3x + 1` cycle (while
   `GenSpreadAndDiscrepancy.gen_two_b_one_nontrivial_spread_gt_b` collapses `M ≤ b * m` at `c = 1`
   solely to Mersenne `1`-circuits).
   Finally, `three_x_plus_c_barrier_above_two_pow_27` exhibits the explicit `K = 20` instance
   `x_0 = 3 ^ 20 - 2 ^ 20 = 3485735825 > 2 ^ 27`.
-/

namespace CollatzAnalytic.UniversalSpreadDiscrepancyHierarchy

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.AffineSternBrocotCocycle
open CollatzAnalytic.AffineCycleSharpness
open CollatzAnalytic.GenSpreadAndDiscrepancy

/-! ## 1. Strict Power-of-Two Spread Run Bounds for `(2, b, c)` Cycles -/

private theorem two_mul_genShortcutStep_odd {b c x : ℕ}
    (hb_odd : Odd b) (hc_odd : Odd c) (hx_odd : x % 2 = 1) :
    2 * genShortcutStep b c x = b * x + c := by
  unfold genShortcutStep
  have hne : x % 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  rcases hb_odd with ⟨kb, rfl⟩
  rcases hc_odd with ⟨kc, rfl⟩
  have hx2 : x = 2 * (x / 2) + 1 := by omega
  have hexp : (2 * kb + 1) * x + (2 * kc + 1) =
      2 * ((2 * kb + 1) * (x / 2) + kb + kc + 1) := by
    calc (2 * kb + 1) * x + (2 * kc + 1)
        = (2 * kb + 1) * (2 * (x / 2) + 1) + (2 * kc + 1) := by conv_lhs => rw [hx2]
      _ = 2 * ((2 * kb + 1) * (x / 2) + kb + kc + 1) := by ring
  rw [hexp, Nat.mul_div_right _ (by decide)]

private theorem genShortcutStep_zero_run_eq {b c : ℕ} (f : ℕ → ℕ)
    (hstep : ∀ k, f (k + 1) = genShortcutStep b c (f k)) (i : ℕ) :
    ∀ L : ℕ, (∀ s < L, f (i + s) % 2 = 0) → 2 ^ L * f (i + L) = f i := by
  intro L
  induction L with
  | zero =>
    intro _
    simp
  | succ L ih =>
    intro hzero
    have hL : 2 ^ L * f (i + L) = f i := ih (fun s hs => hzero s (by omega))
    have hev : f (i + L) % 2 = 0 := hzero L (by omega)
    have hnext : f (i + (L + 1)) = f (i + L) / 2 := by
      have hs := hstep (i + L)
      rw [show i + (L + 1) = i + L + 1 by omega, hs]
      simp [genShortcutStep, hev]
    have h2 : 2 * f (i + (L + 1)) = f (i + L) := by omega
    calc 2 ^ (L + 1) * f (i + (L + 1))
        = 2 ^ L * (2 * f (i + (L + 1))) := by rw [pow_succ]; ring
      _ = 2 ^ L * f (i + L) := by rw [h2]
      _ = f i := hL

private theorem genShortcutStep_one_run_ineq {b c : ℕ}
    (hb_odd : Odd b) (hc_odd : Odd c) (hc_pos : 1 ≤ c) (f : ℕ → ℕ)
    (hstep : ∀ k, f (k + 1) = genShortcutStep b c (f k)) (i : ℕ) :
    ∀ R : ℕ, (∀ s < R, f (i + s) % 2 = 1) →
      b ^ R * f i ≤ 2 ^ R * f (i + R) ∧ (1 ≤ R → b ^ R * f i < 2 ^ R * f (i + R)) := by
  intro R
  induction R with
  | zero =>
    intro _
    simp
  | succ R ih =>
    intro hone
    obtain ⟨hle, _⟩ := ih (fun s hs => hone s (by omega))
    have hodd : f (i + R) % 2 = 1 := hone R (by omega)
    have hnext : 2 * f (i + (R + 1)) = b * f (i + R) + c := by
      have hs := hstep (i + R)
      rw [show i + (R + 1) = i + R + 1 by omega, hs]
      exact two_mul_genShortcutStep_odd hb_odd hc_odd hodd
    have hstep_lt : b * f (i + R) < 2 * f (i + (R + 1)) := by omega
    have h2R_pos : 0 < 2 ^ R := pow_pos (by decide) R
    have h1 : b ^ (R + 1) * f i ≤ b * (2 ^ R * f (i + R)) := by
      calc b ^ (R + 1) * f i = b * (b ^ R * f i) := by rw [pow_succ]; ring
        _ ≤ b * (2 ^ R * f (i + R)) := Nat.mul_le_mul_left b hle
    have h2 : 2 ^ R * (b * f (i + R)) < 2 ^ R * (2 * f (i + (R + 1))) :=
      Nat.mul_lt_mul_of_pos_left hstep_lt h2R_pos
    have h3 : b ^ (R + 1) * f i < 2 ^ (R + 1) * f (i + (R + 1)) := by
      calc b ^ (R + 1) * f i ≤ b * (2 ^ R * f (i + R)) := h1
        _ = 2 ^ R * (b * f (i + R)) := by ring
        _ < 2 ^ R * (2 * f (i + (R + 1))) := h2
        _ = 2 ^ (R + 1) * f (i + (R + 1)) := by rw [pow_succ]; ring
    exact ⟨h3.le, fun _ => h3⟩

/-- **Strict Power-of-Two Spread Run Bounds for General `(2, b, c)` Cycles:**
on any positive periodic `T_{2,b,c}` orbit (`3 ≤ b` odd, `1 ≤ c` odd, `1 ≤ S`, `1 ≤ m`) bounded
in `[m, M]` with `M < 2 ^ K * b * m`:
1. Every consecutive `0`-run of length `L` forces `2 ^ L * m ≤ M`, hence `2 ^ L < 2 ^ K * b` and
   `L ≤ K + Nat.log 2 b`; and under the tighter bound `M < 2 ^ K * m`, `2 ^ L < 2 ^ K` and `L < K`.
2. Every consecutive `1`-run of length `R` forces `b ^ R * m ≤ 2 ^ R * M` (strict `<` if `1 ≤ R`),
   hence `b ^ R < 2 ^ (R + K) * b` and `((b : ℝ) / 2) ^ R ≤ (M : ℝ) / m < (2 : ℝ) ^ K * b`;
   and under `M < 2 ^ K * m`, `b ^ R < 2 ^ (R + K)` and `((b : ℝ) / 2) ^ R < (2 : ℝ) ^ K`. -/
theorem strict_pow_two_spread_run_bounds
    {f : ℕ → ℕ} {S m M b c K : ℕ}
    (_hb_ge3 : 3 ≤ b) (hb_odd : Odd b) (hc_pos : 1 ≤ c) (hc_odd : Odd c)
    (_hS : 1 ≤ S) (hm_pos : 1 ≤ m)
    (hstep : ∀ k, f (k + 1) = genShortcutStep b c (f k))
    (_hper : ∀ k, f (k + S) = f k)
    (hlo : ∀ k, m ≤ f k) (hhi : ∀ k, f k ≤ M)
    (hspread : M < 2 ^ K * b * m) :
    (∀ i L : ℕ, (∀ s < L, f (i + s) % 2 = 0) →
      2 ^ L * m ≤ M ∧ 2 ^ L < 2 ^ K * b ∧ L ≤ K + Nat.log 2 b ∧
        (M < 2 ^ K * m → 2 ^ L < 2 ^ K ∧ L < K)) ∧
    (∀ i R : ℕ, (∀ s < R, f (i + s) % 2 = 1) →
      b ^ R * m ≤ 2 ^ R * M ∧ (1 ≤ R → b ^ R * m < 2 ^ R * M) ∧
        b ^ R < 2 ^ (R + K) * b ∧
        ((b : ℝ) / 2) ^ R ≤ (M : ℝ) / (m : ℝ) ∧
        (M : ℝ) / (m : ℝ) < (2 : ℝ) ^ K * (b : ℝ) ∧
        (M < 2 ^ K * m → b ^ R < 2 ^ (R + K) ∧ ((b : ℝ) / 2) ^ R < (2 : ℝ) ^ K)) := by
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hratio_lt : (M : ℝ) / (m : ℝ) < (2 : ℝ) ^ K * (b : ℝ) := by
    rw [div_lt_iff₀ hm_real]
    exact_mod_cast hspread
  constructor
  · intro i L hzero
    have heq := genShortcutStep_zero_run_eq f hstep i L hzero
    have hpow_le : 2 ^ L * m ≤ M := by
      calc 2 ^ L * m ≤ 2 ^ L * f (i + L) := Nat.mul_le_mul_left _ (hlo (i + L))
        _ = f i := heq
        _ ≤ M := hhi i
    have hpow_lt : 2 ^ L < 2 ^ K * b := by
      have hmul : 2 ^ L * m < 2 ^ K * b * m := lt_of_le_of_lt hpow_le hspread
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hb_lt_pow : b < 2 ^ (Nat.log 2 b + 1) :=
      Nat.lt_pow_succ_log_self (by decide) b
    have hpow_lt2 : 2 ^ L < 2 ^ (K + Nat.log 2 b + 1) := by
      calc 2 ^ L < 2 ^ K * b := hpow_lt
        _ < 2 ^ K * 2 ^ (Nat.log 2 b + 1) :=
            Nat.mul_lt_mul_of_pos_left hb_lt_pow (pow_pos (by decide) K)
        _ = 2 ^ (K + Nat.log 2 b + 1) := by rw [← pow_add]; ring_nf
    have hL_lt : L < K + Nat.log 2 b + 1 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt2
    refine ⟨hpow_le, hpow_lt, by omega, ?_⟩
    intro htight
    have hmul' : 2 ^ L * m < 2 ^ K * m := lt_of_le_of_lt hpow_le htight
    have h2L : 2 ^ L < 2 ^ K := Nat.lt_of_mul_lt_mul_right hmul'
    exact ⟨h2L, (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2L⟩
  · intro i R hone
    obtain ⟨hle, hlt⟩ := genShortcutStep_one_run_ineq hb_odd hc_odd hc_pos f hstep i R hone
    have hle_mM : b ^ R * m ≤ 2 ^ R * M := by
      calc b ^ R * m ≤ b ^ R * f i := Nat.mul_le_mul_left _ (hlo i)
        _ ≤ 2 ^ R * f (i + R) := hle
        _ ≤ 2 ^ R * M := Nat.mul_le_mul_left _ (hhi (i + R))
    have hlt_mM : 1 ≤ R → b ^ R * m < 2 ^ R * M := by
      intro hR
      calc b ^ R * m ≤ b ^ R * f i := Nat.mul_le_mul_left _ (hlo i)
        _ < 2 ^ R * f (i + R) := hlt hR
        _ ≤ 2 ^ R * M := Nat.mul_le_mul_left _ (hhi (i + R))
    have hbR_lt : b ^ R < 2 ^ (R + K) * b := by
      have hmul : b ^ R * m < 2 ^ (R + K) * b * m := by
        calc b ^ R * m ≤ 2 ^ R * M := hle_mM
          _ < 2 ^ R * (2 ^ K * b * m) :=
              Nat.mul_lt_mul_of_pos_left hspread (pow_pos (by decide) R)
          _ = 2 ^ (R + K) * b * m := by rw [pow_add]; ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hreal_le : ((b : ℝ) / 2) ^ R ≤ (M : ℝ) / (m : ℝ) := by
      have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
      rw [div_pow, div_le_div_iff₀ h2R_pos hm_real, mul_comm (M : ℝ)]
      exact_mod_cast hle_mM
    refine ⟨hle_mM, hlt_mM, hbR_lt, hreal_le, hratio_lt, ?_⟩
    intro htight
    have hmul' : b ^ R * m < 2 ^ (R + K) * m := by
      calc b ^ R * m ≤ 2 ^ R * M := hle_mM
        _ < 2 ^ R * (2 ^ K * m) := Nat.mul_lt_mul_of_pos_left htight (pow_pos (by decide) R)
        _ = 2 ^ (R + K) * m := by rw [pow_add]; ring
    have hbR' : b ^ R < 2 ^ (R + K) := Nat.lt_of_mul_lt_mul_right hmul'
    have hreal_lt : ((b : ℝ) / 2) ^ R < (2 : ℝ) ^ K := by
      have htightR : (M : ℝ) / (m : ℝ) < (2 : ℝ) ^ K := by
        rw [div_lt_iff₀ hm_real]
        exact_mod_cast htight
      exact lt_of_le_of_lt hreal_le htightR
    exact ⟨hbR', hreal_lt⟩

/-! ## 2. Universal `(b, c, K)` Window Discrepancy Hierarchy -/

private theorem genAffineStep_two_lower_block {b c : ℕ}
    (w : List Bool) (x : ℕ → ℕ)
    (hstep : ∀ k < w.length, IsGenAffineStep 2 b (c : ℤ) (wordAt w k) (x k : ℤ) (x (k + 1) : ℤ)) :
    b ^ shortcutOnes w * x 0 ≤ 2 ^ w.length * x w.length := by
  induction w generalizing x with
  | nil => simp [shortcutOnes]
  | cons bit tl ih =>
    have htl : ∀ k < tl.length,
        IsGenAffineStep 2 b (c : ℤ) (wordAt tl k) (x (k + 1) : ℤ) (x (k + 1 + 1) : ℤ) := by
      intro k hk
      simpa [wordAt] using hstep (k + 1) (by simp only [List.length_cons]; omega)
    have ih' := ih (fun k => x (k + 1)) htl
    have h0 := hstep 0 (by simp)
    cases bit
    · simp only [wordAt, IsGenAffineStep, Bool.false_eq_true, ↓reduceIte] at h0
      have hx0 : 2 * x 1 = x 0 := by exact_mod_cast h0
      simp only [List.length_cons, shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add]
      calc b ^ shortcutOnes tl * x 0
          = b ^ shortcutOnes tl * (2 * x 1) := by rw [hx0]
        _ = 2 * (b ^ shortcutOnes tl * x 1) := by ring
        _ ≤ 2 * (2 ^ tl.length * x (tl.length + 1)) := Nat.mul_le_mul_left 2 ih'
        _ = 2 ^ (tl.length + 1) * x (tl.length + 1) := by rw [pow_succ]; ring
    · simp only [wordAt, IsGenAffineStep, ↓reduceIte] at h0
      have hx0 : 2 * x 1 = b * x 0 + c := by exact_mod_cast h0
      simp only [List.length_cons, shortcutOnes, ↓reduceIte]
      calc b ^ (1 + shortcutOnes tl) * x 0
          = b ^ shortcutOnes tl * (b * x 0) := by rw [pow_add, pow_one]; ring
        _ ≤ b ^ shortcutOnes tl * (b * x 0 + c) := Nat.mul_le_mul_left _ (by omega)
        _ = b ^ shortcutOnes tl * (2 * x 1) := by rw [hx0]
        _ = 2 * (b ^ shortcutOnes tl * x 1) := by ring
        _ ≤ 2 * (2 ^ tl.length * x (tl.length + 1)) := Nat.mul_le_mul_left 2 ih'
        _ = 2 ^ (tl.length + 1) * x (tl.length + 1) := by rw [pow_succ]; ring

private theorem genAffineStep_two_upper_block {b c m : ℕ}
    (w : List Bool) (x : ℕ → ℕ) (hlo : ∀ k, m ≤ x k)
    (hstep : ∀ k < w.length, IsGenAffineStep 2 b (c : ℤ) (wordAt w k) (x k : ℤ) (x (k + 1) : ℤ)) :
    m ^ shortcutOnes w * (2 ^ w.length * x w.length) ≤ (b * m + c) ^ shortcutOnes w * x 0 := by
  induction w generalizing x with
  | nil => simp [shortcutOnes]
  | cons bit tl ih =>
    have htl : ∀ k < tl.length,
        IsGenAffineStep 2 b (c : ℤ) (wordAt tl k) (x (k + 1) : ℤ) (x (k + 1 + 1) : ℤ) := by
      intro k hk
      simpa [wordAt] using hstep (k + 1) (by simp only [List.length_cons]; omega)
    have ih' := ih (fun k => x (k + 1)) (fun k => hlo (k + 1)) htl
    have h0 := hstep 0 (by simp)
    cases bit
    · simp only [wordAt, IsGenAffineStep, Bool.false_eq_true, ↓reduceIte] at h0
      have hx0 : 2 * x 1 = x 0 := by exact_mod_cast h0
      simp only [List.length_cons, shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add]
      calc m ^ shortcutOnes tl * (2 ^ (tl.length + 1) * x (tl.length + 1))
          = 2 * (m ^ shortcutOnes tl * (2 ^ tl.length * x (tl.length + 1))) := by
            rw [pow_succ]; ring
        _ ≤ 2 * ((b * m + c) ^ shortcutOnes tl * x 1) := Nat.mul_le_mul_left 2 ih'
        _ = (b * m + c) ^ shortcutOnes tl * (2 * x 1) := by ring
        _ = (b * m + c) ^ shortcutOnes tl * x 0 := by rw [hx0]
    · simp only [wordAt, IsGenAffineStep, ↓reduceIte] at h0
      have hx0 : 2 * x 1 = b * x 0 + c := by exact_mod_cast h0
      have hm0 : m ≤ x 0 := hlo 0
      have hstep_m : m * (2 * x 1) ≤ (b * m + c) * x 0 := by
        rw [hx0]
        calc m * (b * x 0 + c)
            = b * m * x 0 + c * m := by ring
          _ ≤ b * m * x 0 + c * x 0 := Nat.add_le_add_left (Nat.mul_le_mul_left c hm0) _
          _ = (b * m + c) * x 0 := by ring
      simp only [List.length_cons, shortcutOnes, ↓reduceIte, Nat.add_comm 1 (shortcutOnes tl)]
      calc m ^ (shortcutOnes tl + 1) * (2 ^ (tl.length + 1) * x (tl.length + 1))
          = m * (2 * (m ^ shortcutOnes tl * (2 ^ tl.length * x (tl.length + 1)))) := by
            rw [pow_succ, pow_succ]; ring
        _ ≤ m * (2 * ((b * m + c) ^ shortcutOnes tl * x 1)) :=
            Nat.mul_le_mul_left m (Nat.mul_le_mul_left 2 ih')
        _ = (b * m + c) ^ shortcutOnes tl * (m * (2 * x 1)) := by ring
        _ ≤ (b * m + c) ^ shortcutOnes tl * ((b * m + c) * x 0) :=
            Nat.mul_le_mul_left _ hstep_m
        _ = (b * m + c) ^ (shortcutOnes tl + 1) * x 0 := by rw [pow_succ]; ring

private theorem wordAt_getElem' {l : List Bool} {k : ℕ} (hk : k < l.length) :
    wordAt l k = l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    cases k with
    | zero => rfl
    | succ k => simp [wordAt, ih (by simp at hk; omega)]

private theorem log_bm_add_c_le {b c m : ℕ} (hb : 3 ≤ b) (hm : 1 ≤ m) (hc : 1 ≤ c) :
    Real.log ((b * m + c : ℕ) : ℝ) ≤
      Real.log (b : ℝ) + Real.log (m : ℝ) + (c : ℝ) / ((b : ℝ) * (m : ℝ)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hbm_pos : (0 : ℝ) < (b : ℝ) * (m : ℝ) := mul_pos hb_pos hm_pos
  have hc_nonneg : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (Nat.zero_le c)
  have h1_pos : (0 : ℝ) < 1 + (c : ℝ) / ((b : ℝ) * (m : ℝ)) := by positivity
  have hdecomp : ((b * m + c : ℕ) : ℝ) = ((b : ℝ) * (m : ℝ)) * (1 + (c : ℝ) / ((b : ℝ) * (m : ℝ))) := by
    push_cast
    field_simp
  rw [hdecomp, Real.log_mul hbm_pos.ne' h1_pos.ne', Real.log_mul hb_pos.ne' hm_pos.ne']
  have hlog_le : Real.log (1 + (c : ℝ) / ((b : ℝ) * (m : ℝ))) ≤ (c : ℝ) / ((b : ℝ) * (m : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos h1_pos
    linarith
  linarith

/-- **Universal `(b, c, K)` Window Discrepancy Hierarchy:**
for any cyclic parity word `w` (`1 ≤ S := w.length`, total odd count `A := shortcutOnes w`)
realizing a positive integer `(2, b, c)` cycle `x` (`3 ≤ b` odd, `1 ≤ c` odd, `1 ≤ m ≤ x k ≤ M`)
with `M < 2 ^ K * b * m` (`1 ≤ K`), let `ε := (c : ℝ) / ((b : ℝ) * (m : ℝ))` and
`α := Real.log (b : ℝ) / Real.log 2`. Then:
1. For every cyclic subword `u` of length `L` starting at `i` (`A_u := shortcutOnes u`):
   - Integer window inequalities: `b ^ A_u * m ≤ 2 ^ L * M` (`b ^ A_u < 2 ^ (L + K) * b`) and
     `m ^ (A_u + 1) * 2 ^ L ≤ (b * m + c) ^ A_u * M`;
   - Explicit linear log-discrepancy bound:
     `|(L : ℝ) * Real.log 2 - (A_u : ℝ) * Real.log (b : ℝ)| ≤ (K : ℝ) * Real.log 2 + Real.log (b : ℝ) + (A_u : ℝ) * ε`
     and `|(L : ℝ) - α * (A_u : ℝ)| ≤ (K : ℝ) + α + (A_u : ℝ) * (ε / Real.log 2)` (and without `+ Real.log b` / `+ α` if `M < 2 ^ K * m`);
   - Local-vs-global `1`-density discrepancy:
     `|(S : ℝ) * (A_u : ℝ) - (A : ℝ) * (L : ℝ)| * Real.log 2 ≤ (A : ℝ) * ((K : ℝ) * Real.log 2 + Real.log (b : ℝ)) + 2 * (A : ℝ) * (A_u : ℝ) * ε`
     and `|(A_u : ℝ) - ((A : ℝ) / (S : ℝ)) * (L : ℝ)| ≤ (K : ℝ) + α + 2 * (A_u : ℝ) * (ε / Real.log 2)`.
2. Across any two cyclic subwords of length `L` at offsets `i₁, i₂` (`A₁, A₂` odd steps):
   `|(A₁ : ℝ) - (A₂ : ℝ)| * Real.log (b : ℝ) ≤ 2 * ((K : ℝ) * Real.log 2 + Real.log (b : ℝ)) + (L : ℝ) * ε`. -/
theorem strict_pow_two_spread_window_discrepancy
    {b c m M K : ℕ} (hb_ge3 : 3 ≤ b) (hb_odd : Odd b) (hc_pos : 1 ≤ c) (hc_odd : Odd c)
    (hm_pos : 1 ≤ m) (_hK : 1 ≤ K)
    (w : List Bool) (hw_len : 1 ≤ w.length) (x : ℕ → ℕ)
    (hstep : ∀ k, x (k + 1) = genShortcutStep b c (x k))
    (hper : ∀ k, x (k + w.length) = x k)
    (hword : ∀ k < w.length, wordAt w k = (x k % 2 == 1))
    (hlo : ∀ k, m ≤ x k) (hhi : ∀ k, x k ≤ M)
    (hspread : M < 2 ^ K * b * m) :
    let S := w.length
    let A := shortcutOnes w
    let ε : ℝ := (c : ℝ) / ((b : ℝ) * (m : ℝ))
    let α : ℝ := Real.log (b : ℝ) / Real.log 2
    (∀ L i : ℕ,
      let u := List.ofFn (fun k : Fin L => wordAt w ((k.1 + i) % S))
      let A_u := shortcutOnes u
      b ^ A_u * m ≤ 2 ^ L * M ∧
      b ^ A_u < 2 ^ (L + K) * b ∧
      m ^ (A_u + 1) * 2 ^ L ≤ (b * m + c) ^ A_u * M ∧
      |(L : ℝ) * Real.log 2 - (A_u : ℝ) * Real.log (b : ℝ)| ≤
        (K : ℝ) * Real.log 2 + Real.log (b : ℝ) + (A_u : ℝ) * ε ∧
      |(L : ℝ) - α * (A_u : ℝ)| ≤
        (K : ℝ) + α + (A_u : ℝ) * (ε / Real.log 2) ∧
      (M < 2 ^ K * m →
        |(L : ℝ) * Real.log 2 - (A_u : ℝ) * Real.log (b : ℝ)| ≤ (K : ℝ) * Real.log 2 + (A_u : ℝ) * ε ∧
        |(L : ℝ) - α * (A_u : ℝ)| ≤ (K : ℝ) + (A_u : ℝ) * (ε / Real.log 2)) ∧
      |(S : ℝ) * (A_u : ℝ) - (A : ℝ) * (L : ℝ)| * Real.log 2 ≤
        (A : ℝ) * ((K : ℝ) * Real.log 2 + Real.log (b : ℝ)) + 2 * (A : ℝ) * (A_u : ℝ) * ε ∧
      |(A_u : ℝ) - ((A : ℝ) / (S : ℝ)) * (L : ℝ)| ≤
        (K : ℝ) + α + 2 * (A_u : ℝ) * (ε / Real.log 2)) ∧
    (∀ L i₁ i₂ : ℕ,
      let A₁ := shortcutOnes (List.ofFn (fun k : Fin L => wordAt w ((k.1 + i₁) % S)))
      let A₂ := shortcutOnes (List.ofFn (fun k : Fin L => wordAt w ((k.1 + i₂) % S)))
      |(A₁ : ℝ) - (A₂ : ℝ)| * Real.log (b : ℝ) ≤
        2 * ((K : ℝ) * Real.log 2 + Real.log (b : ℝ)) + (L : ℝ) * ε) := by
  intro S A ε α
  have hS_pos : 0 < S := by omega
  have hmod_step : ∀ k : ℕ, wordAt w (k % S) = (x k % 2 == 1) := by
    intro k
    have hpar_per : ∀ q : ℕ, x (k % S + q * S) % 2 = x (k % S) % 2 := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show k % S + (q + 1) * S = (k % S + q * S) + S by ring, hper]
        exact ih
    have hk_eq : k = k % S + (k / S) * S := by
      linarith [Nat.div_add_mod k S]
    have hpar : x k % 2 = x (k % S) % 2 := by
      conv_lhs => rw [hk_eq]
      exact hpar_per (k / S)
    rw [hword (k % S) (Nat.mod_lt k hS_pos), hpar]
  have haff_all : ∀ k : ℕ,
      IsGenAffineStep 2 b (c : ℤ) (wordAt w (k % S)) (x k : ℤ) (x (k + 1) : ℤ) := by
    intro k
    rw [hmod_step k, hstep k]
    exact (isGenAffineStep_two_odd_iff_genShortcutStep hb_odd hc_odd).mpr ⟨rfl, rfl⟩
  have haff_full : ∀ k < w.length,
      IsGenAffineStep 2 b (c : ℤ) (wordAt w k) (x k : ℤ) (x (k + 1) : ℤ) := by
    intro k hk
    have hkmod : k % S = k := Nat.mod_eq_of_lt hk
    simpa [hkmod] using haff_all k
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hb_real : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_pos : (0 : ℝ) < Real.log (b : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hM_ge_m : m ≤ M := le_trans (hlo 0) (hhi 0)
  have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hε_nonneg : 0 ≤ ε := by
    dsimp [ε]
    positivity
  have hlog_Mm_le : Real.log (M : ℝ) - Real.log (m : ℝ) ≤ (K : ℝ) * Real.log 2 + Real.log (b : ℝ) := by
    have hltR : (M : ℝ) < (2 : ℝ) ^ K * (b : ℝ) * (m : ℝ) := by exact_mod_cast hspread
    have hlg := Real.log_lt_log hM_real hltR
    have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    rw [Real.log_mul (mul_pos h2K_pos hb_real).ne' hm_real.ne',
        Real.log_mul h2K_pos.ne' hb_real.ne', Real.log_pow] at hlg
    linarith
  have hlog_bm_c := log_bm_add_c_le hb_ge3 hm_pos hc_pos
  -- Full-cycle bounds: `0 ≤ S * log 2 - A * log b ≤ A * ε`
  have hfull_low : b ^ A * x 0 ≤ 2 ^ S * x S :=
    genAffineStep_two_lower_block w x haff_full
  have hxS : x S = x 0 := by simpa [S] using hper 0
  rw [hxS] at hfull_low
  have hx0_pos : 0 < x 0 := lt_of_lt_of_le (by omega) (hlo 0)
  have hbA_le_2S : b ^ A ≤ 2 ^ S := Nat.le_of_mul_le_mul_right hfull_low hx0_pos
  have hfull_up : m ^ A * (2 ^ S * x S) ≤ (b * m + c) ^ A * x 0 :=
    genAffineStep_two_upper_block w x hlo haff_full
  rw [hxS] at hfull_up
  have hmA_2S_le : m ^ A * 2 ^ S ≤ (b * m + c) ^ A := by
    have hmul : (m ^ A * 2 ^ S) * x 0 ≤ (b * m + c) ^ A * x 0 := by
      calc (m ^ A * 2 ^ S) * x 0 = m ^ A * (2 ^ S * x 0) := by ring
        _ ≤ (b * m + c) ^ A * x 0 := hfull_up
    exact Nat.le_of_mul_le_mul_right hmul hx0_pos
  have hfull_log_nonneg : 0 ≤ (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log (b : ℝ) := by
    have hR : (b : ℝ) ^ A ≤ (2 : ℝ) ^ S := by exact_mod_cast hbA_le_2S
    have hlg := Real.log_le_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hlg
    linarith
  have hfull_log_upper : (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log (b : ℝ) ≤ (A : ℝ) * ε := by
    have hR : (m : ℝ) ^ A * (2 : ℝ) ^ S ≤ ((b * m + c : ℕ) : ℝ) ^ A := by
      exact_mod_cast hmA_2S_le
    have hlg := Real.log_le_log (by positivity) hR
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow] at hlg
    have hA_nonneg : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
    have hmul := mul_le_mul_of_nonneg_left hlog_bm_c hA_nonneg
    dsimp [ε] at hmul ⊢
    linarith
  constructor
  · intro L i u A_u
    have hu_len : u.length = L := List.length_ofFn
    have hstep_u : ∀ k < u.length,
        IsGenAffineStep 2 b (c : ℤ) (wordAt u k) (x (i + k) : ℤ) (x (i + (k + 1)) : ℤ) := by
      intro k hk
      have hget : wordAt u k = wordAt w ((k + i) % S) := by
        rw [wordAt_getElem' hk]
        simp [u]
      rw [hget, show k + i = i + k by ring, show i + (k + 1) = i + k + 1 by ring]
      exact haff_all (i + k)
    have hlow_u : b ^ A_u * m ≤ 2 ^ L * M := by
      have h0 := genAffineStep_two_lower_block u (fun k => x (i + k)) hstep_u
      rw [hu_len] at h0
      calc b ^ A_u * m ≤ b ^ A_u * x (i + 0) := Nat.mul_le_mul_left _ (hlo (i + 0))
        _ ≤ 2 ^ L * x (i + L) := h0
        _ ≤ 2 ^ L * M := Nat.mul_le_mul_left _ (hhi (i + L))
    have hpow_lt_u : b ^ A_u < 2 ^ (L + K) * b := by
      have hmul : b ^ A_u * m < 2 ^ (L + K) * b * m := by
        calc b ^ A_u * m ≤ 2 ^ L * M := hlow_u
          _ < 2 ^ L * (2 ^ K * b * m) :=
              Nat.mul_lt_mul_of_pos_left hspread (pow_pos (by decide) L)
          _ = 2 ^ (L + K) * b * m := by rw [pow_add]; ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hup_u : m ^ (A_u + 1) * 2 ^ L ≤ (b * m + c) ^ A_u * M := by
      have h0 := genAffineStep_two_upper_block u (fun k => x (i + k))
        (fun k => hlo (i + k)) hstep_u
      rw [hu_len] at h0
      calc m ^ (A_u + 1) * 2 ^ L
          = m ^ A_u * (2 ^ L * m) := by rw [pow_succ]; ring
        _ ≤ m ^ A_u * (2 ^ L * x (i + L)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hlo (i + L)))
        _ ≤ (b * m + c) ^ A_u * x (i + 0) := h0
        _ ≤ (b * m + c) ^ A_u * M := Nat.mul_le_mul_left _ (hhi (i + 0))
    have hlog_diff_core :
        |(L : ℝ) * Real.log 2 - (A_u : ℝ) * Real.log (b : ℝ)| ≤
          (Real.log (M : ℝ) - Real.log (m : ℝ)) + (A_u : ℝ) * ε := by
      have hR1 : (b : ℝ) ^ A_u * (m : ℝ) ≤ (2 : ℝ) ^ L * (M : ℝ) := by exact_mod_cast hlow_u
      have hlg1 := Real.log_le_log (by positivity) hR1
      rw [Real.log_mul (by positivity) hm_real.ne',
          Real.log_mul (by positivity) hM_real.ne',
          Real.log_pow, Real.log_pow] at hlg1
      have hR2 : (m : ℝ) ^ (A_u + 1) * (2 : ℝ) ^ L ≤ ((b * m + c : ℕ) : ℝ) ^ A_u * (M : ℝ) := by
        exact_mod_cast hup_u
      have hlg2 := Real.log_le_log (by positivity) hR2
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) hM_real.ne',
          Real.log_pow, Real.log_pow, Real.log_pow] at hlg2
      have hAu_nonneg : (0 : ℝ) ≤ (A_u : ℝ) := Nat.cast_nonneg A_u
      have hmul := mul_le_mul_of_nonneg_left hlog_bm_c hAu_nonneg
      dsimp [ε] at hmul ⊢
      have hpos_Auε : 0 ≤ (A_u : ℝ) * ((c : ℝ) / ((b : ℝ) * (m : ℝ))) := by positivity
      rw [abs_le]
      constructor <;> push_cast at hlg2 hmul ⊢ <;> linarith
    have hlog_diff :
        |(L : ℝ) * Real.log 2 - (A_u : ℝ) * Real.log (b : ℝ)| ≤
          (K : ℝ) * Real.log 2 + Real.log (b : ℝ) + (A_u : ℝ) * ε :=
      le_trans hlog_diff_core (by linarith)
    have hdiv_diff :
        |(L : ℝ) - α * (A_u : ℝ)| ≤ (K : ℝ) + α + (A_u : ℝ) * (ε / Real.log 2) := by
      have heq : |(L : ℝ) - α * (A_u : ℝ)| =
          |(L : ℝ) * Real.log 2 - (A_u : ℝ) * Real.log (b : ℝ)| / Real.log 2 := by
        calc |(L : ℝ) - α * (A_u : ℝ)|
            = |((L : ℝ) * Real.log 2 - (A_u : ℝ) * Real.log (b : ℝ)) / Real.log 2| := by
                congr 1; dsimp [α]; field_simp [hlog2_pos.ne']
          _ = |(L : ℝ) * Real.log 2 - (A_u : ℝ) * Real.log (b : ℝ)| / Real.log 2 := by
                rw [abs_div, abs_of_pos hlog2_pos]
      rw [heq, div_le_iff₀ hlog2_pos]
      have hmul : (K : ℝ) * Real.log 2 + Real.log (b : ℝ) + (A_u : ℝ) * ε =
          ((K : ℝ) + α + (A_u : ℝ) * (ε / Real.log 2)) * Real.log 2 := by
        dsimp [α]
        field_simp [hlog2_pos.ne']
      linarith
    have htight_imp :
        M < 2 ^ K * m →
        |(L : ℝ) * Real.log 2 - (A_u : ℝ) * Real.log (b : ℝ)| ≤ (K : ℝ) * Real.log 2 + (A_u : ℝ) * ε ∧
        |(L : ℝ) - α * (A_u : ℝ)| ≤ (K : ℝ) + (A_u : ℝ) * (ε / Real.log 2) := by
      intro htight
      have hltR : (M : ℝ) < (2 : ℝ) ^ K * (m : ℝ) := by exact_mod_cast htight
      have hlg := Real.log_lt_log hM_real hltR
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      rw [Real.log_mul h2K_pos.ne' hm_real.ne', Real.log_pow] at hlg
      have hb1 : |(L : ℝ) * Real.log 2 - (A_u : ℝ) * Real.log (b : ℝ)| ≤
          (K : ℝ) * Real.log 2 + (A_u : ℝ) * ε := by linarith
      have hb2 : |(L : ℝ) - α * (A_u : ℝ)| ≤ (K : ℝ) + (A_u : ℝ) * (ε / Real.log 2) := by
        have heq : |(L : ℝ) - α * (A_u : ℝ)| =
            |(L : ℝ) * Real.log 2 - (A_u : ℝ) * Real.log (b : ℝ)| / Real.log 2 := by
          calc |(L : ℝ) - α * (A_u : ℝ)|
              = |((L : ℝ) * Real.log 2 - (A_u : ℝ) * Real.log (b : ℝ)) / Real.log 2| := by
                  congr 1; dsimp [α]; field_simp [hlog2_pos.ne']
            _ = |(L : ℝ) * Real.log 2 - (A_u : ℝ) * Real.log (b : ℝ)| / Real.log 2 := by
                  rw [abs_div, abs_of_pos hlog2_pos]
        rw [heq, div_le_iff₀ hlog2_pos]
        have hmul : (K : ℝ) * Real.log 2 + (A_u : ℝ) * ε =
            ((K : ℝ) + (A_u : ℝ) * (ε / Real.log 2)) * Real.log 2 := by
          field_simp [hlog2_pos.ne']
        linarith
      exact ⟨hb1, hb2⟩
    have hglobal_local :
        |(S : ℝ) * (A_u : ℝ) - (A : ℝ) * (L : ℝ)| * Real.log 2 ≤
          (A : ℝ) * ((K : ℝ) * Real.log 2 + Real.log (b : ℝ)) + 2 * (A : ℝ) * (A_u : ℝ) * ε := by
      have hident : ((S : ℝ) * (A_u : ℝ) - (A : ℝ) * (L : ℝ)) * Real.log 2 =
          (A_u : ℝ) * ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log (b : ℝ)) -
          (A : ℝ) * ((L : ℝ) * Real.log 2 - (A_u : ℝ) * Real.log (b : ℝ)) := by ring
      have habs_eq : |(S : ℝ) * (A_u : ℝ) - (A : ℝ) * (L : ℝ)| * Real.log 2 =
          |((S : ℝ) * (A_u : ℝ) - (A : ℝ) * (L : ℝ)) * Real.log 2| := by
        rw [abs_mul, abs_of_pos hlog2_pos]
      rw [habs_eq, hident]
      have hA_nonneg : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
      have hAu_nonneg : (0 : ℝ) ≤ (A_u : ℝ) := Nat.cast_nonneg A_u
      have htri := abs_sub
        ((A_u : ℝ) * ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log (b : ℝ)))
        ((A : ℝ) * ((L : ℝ) * Real.log 2 - (A_u : ℝ) * Real.log (b : ℝ)))
      rw [abs_mul, abs_mul, abs_of_nonneg hAu_nonneg, abs_of_nonneg hA_nonneg,
          abs_of_nonneg hfull_log_nonneg] at htri
      have ht1 : (A_u : ℝ) * ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log (b : ℝ)) ≤
          (A_u : ℝ) * ((A : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left hfull_log_upper hAu_nonneg
      have ht2 : (A : ℝ) * |(L : ℝ) * Real.log 2 - (A_u : ℝ) * Real.log (b : ℝ)| ≤
          (A : ℝ) * ((K : ℝ) * Real.log 2 + Real.log (b : ℝ) + (A_u : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left hlog_diff hA_nonneg
      linarith
    have hlocal_density :
        |(A_u : ℝ) - ((A : ℝ) / (S : ℝ)) * (L : ℝ)| ≤
          (K : ℝ) + α + 2 * (A_u : ℝ) * (ε / Real.log 2) := by
      have hS_real : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
      have hAS_le1 : (A : ℝ) ≤ (S : ℝ) := by
        exact_mod_cast shortcutOnes_le_length w
      have heq : |(A_u : ℝ) - ((A : ℝ) / (S : ℝ)) * (L : ℝ)| =
          (|(S : ℝ) * (A_u : ℝ) - (A : ℝ) * (L : ℝ)| * Real.log 2) / ((S : ℝ) * Real.log 2) := by
        calc |(A_u : ℝ) - ((A : ℝ) / (S : ℝ)) * (L : ℝ)|
            = |((S : ℝ) * (A_u : ℝ) - (A : ℝ) * (L : ℝ)) / (S : ℝ)| := by
                congr 1; field_simp [hS_real.ne']
          _ = |(S : ℝ) * (A_u : ℝ) - (A : ℝ) * (L : ℝ)| / (S : ℝ) := by
                rw [abs_div, abs_of_pos hS_real]
          _ = (|(S : ℝ) * (A_u : ℝ) - (A : ℝ) * (L : ℝ)| * Real.log 2) / ((S : ℝ) * Real.log 2) := by
                field_simp [hlog2_pos.ne']
      rw [heq, div_le_iff₀ (mul_pos hS_real hlog2_pos)]
      have hrhs_nonneg : 0 ≤ (K : ℝ) * Real.log 2 + Real.log (b : ℝ) + 2 * (A_u : ℝ) * ε := by
        have hAu_nonneg : (0 : ℝ) ≤ (A_u : ℝ) := Nat.cast_nonneg A_u
        have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        positivity
      have hstep1 :
          (A : ℝ) * ((K : ℝ) * Real.log 2 + Real.log (b : ℝ)) + 2 * (A : ℝ) * (A_u : ℝ) * ε =
            (A : ℝ) * ((K : ℝ) * Real.log 2 + Real.log (b : ℝ) + 2 * (A_u : ℝ) * ε) := by ring
      have hstep2 :
          (A : ℝ) * ((K : ℝ) * Real.log 2 + Real.log (b : ℝ) + 2 * (A_u : ℝ) * ε) ≤
            (S : ℝ) * ((K : ℝ) * Real.log 2 + Real.log (b : ℝ) + 2 * (A_u : ℝ) * ε) :=
        mul_le_mul_of_nonneg_right hAS_le1 hrhs_nonneg
      have hstep3 :
          (S : ℝ) * ((K : ℝ) * Real.log 2 + Real.log (b : ℝ) + 2 * (A_u : ℝ) * ε) =
            ((K : ℝ) + α + 2 * (A_u : ℝ) * (ε / Real.log 2)) * ((S : ℝ) * Real.log 2) := by
        dsimp [α]
        field_simp [hlog2_pos.ne']
      linarith
    exact ⟨hlow_u, hpow_lt_u, hup_u, hlog_diff, hdiv_diff, htight_imp, hglobal_local, hlocal_density⟩
  · intro L i₁ i₂ A₁ A₂
    have h2w_aux : ∀ j₁ j₂ : ℕ,
        let B₁ := shortcutOnes (List.ofFn (fun k : Fin L => wordAt w ((k.1 + j₁) % S)))
        let B₂ := shortcutOnes (List.ofFn (fun k : Fin L => wordAt w ((k.1 + j₂) % S)))
        ((B₁ : ℝ) - (B₂ : ℝ)) * Real.log (b : ℝ) ≤
          2 * ((K : ℝ) * Real.log 2 + Real.log (b : ℝ)) + (L : ℝ) * ε := by
      intro j₁ j₂ B₁ B₂
      have hmain := gen_abc_window_discrepancy_spread_bound (a := 2) (b := b) (c := c)
        (m := m) (M := M) (by decide) (by omega) hm_pos w hw_len x hlo hhi haff_all L j₁ j₂
      have hR : (b : ℝ) ^ B₁ * (m : ℝ) ^ (B₂ + 2) ≤
          (M : ℝ) ^ 2 * ((b * m + c : ℕ) : ℝ) ^ B₂ := by
        exact_mod_cast hmain
      have hlg := Real.log_le_log (by positivity) hR
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlg
      have hB2_le_L : (B₂ : ℝ) ≤ (L : ℝ) := by
        have hlen : (List.ofFn (fun k : Fin L => wordAt w ((k.1 + j₂) % S))).length = L :=
          List.length_ofFn
        have hs := shortcutOnes_le_length
          (List.ofFn (fun k : Fin L => wordAt w ((k.1 + j₂) % S)))
        rw [hlen] at hs
        exact_mod_cast hs
      have hB2_nonneg : (0 : ℝ) ≤ (B₂ : ℝ) := Nat.cast_nonneg B₂
      have hmul := mul_le_mul_of_nonneg_left hlog_bm_c hB2_nonneg
      have hB2ε_le_Lε : (B₂ : ℝ) * ε ≤ (L : ℝ) * ε :=
        mul_le_mul_of_nonneg_right hB2_le_L hε_nonneg
      dsimp [ε] at hmul hB2ε_le_Lε ⊢
      push_cast at hlg hmul ⊢
      linarith
    have h12 := h2w_aux i₁ i₂
    have h21 := h2w_aux i₂ i₁
    have habs_eq : |(A₁ : ℝ) - (A₂ : ℝ)| * Real.log (b : ℝ) =
        |((A₁ : ℝ) - (A₂ : ℝ)) * Real.log (b : ℝ)| := by
      rw [abs_mul, abs_of_pos hlogb_pos]
    rw [habs_eq, abs_le]
    constructor <;> linarith

/-! ## 3. Unbounded Discrepancy & Spread Barrier Family for `3x + c` -/

/-- Parity word `1^K 0^{K+1}` of length `2 * K + 1` and odd-step count `K`. -/
def barrierWord (K : ℕ) : List Bool :=
  List.replicate K true ++ List.replicate (K + 1) false

/-- Parameter `c_K := 2 ^ (2 * K + 1) - 3 ^ K` realizing `barrierWord K` under `T_{2,3,c_K}`. -/
def barrierC (K : ℕ) : ℕ := 2 ^ (2 * K + 1) - 3 ^ K

/-- Initial seed `x_0 := 3 ^ K - 2 ^ K` of the `T_{2,3,c_K}` cycle on `barrierWord K`. -/
def barrierSeed (K : ℕ) : ℕ := 3 ^ K - 2 ^ K

/-- Closed-form intermediate climb state `x_j` (`0 ≤ j ≤ K`) along the first `K` odd steps:
`x_j = 3^K - 3^j * 2^(K - j) + (3^j - 2^j) * 2^(2K + 1 - j)`. -/
def barrierClimbState (K j : ℕ) : ℕ :=
  3 ^ K - 3 ^ j * 2 ^ (K - j) + (3 ^ j - 2 ^ j) * 2 ^ (2 * K + 1 - j)

theorem barrierWord_length (K : ℕ) : (barrierWord K).length = 2 * K + 1 := by
  simp [barrierWord]
  ring

private theorem shortcutOnes_replicate_true (n : ℕ) :
    shortcutOnes (List.replicate n true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, shortcutOnes, ih, Nat.add_comm]

private theorem shortcutOnes_replicate_false (n : ℕ) :
    shortcutOnes (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, shortcutOnes, ih]

theorem barrierWord_shortcutOnes (K : ℕ) : shortcutOnes (barrierWord K) = K := by
  simp [barrierWord, shortcutOnes_append, shortcutOnes_replicate_true,
    shortcutOnes_replicate_false]

private theorem two_pow_le_three_pow (n : ℕ) : 2 ^ n ≤ 3 ^ n :=
  Nat.pow_le_pow_left (by decide) n

private theorem two_pow_lt_three_pow {n : ℕ} (hn : 1 ≤ n) : 2 ^ n < 3 ^ n :=
  Nat.pow_lt_pow_left (by decide) (by omega)

private theorem three_pow_lt_two_pow_two_mul_add_one (K : ℕ) : 3 ^ K < 2 ^ (2 * K + 1) := by
  have h1 : 3 ^ K ≤ 4 ^ K := Nat.pow_le_pow_left (by decide) K
  have h2 : 4 ^ K = 2 ^ (2 * K) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have h3 : 2 ^ (2 * K + 1) = 2 * 2 ^ (2 * K) := by rw [pow_succ]; ring
  have hpos : 0 < 2 ^ (2 * K) := pow_pos (by decide) (2 * K)
  omega

theorem barrierC_pos_odd (K : ℕ) : 1 ≤ barrierC K ∧ Odd (barrierC K) := by
  have hlt := three_pow_lt_two_pow_two_mul_add_one K
  have hpos : 1 ≤ barrierC K := by
    dsimp [barrierC]
    omega
  have heven : Even (2 ^ (2 * K + 1)) := by
    rw [pow_succ]
    exact ⟨2 ^ (2 * K), by ring⟩
  have hodd3 : Odd (3 ^ K) := (by decide : Odd 3).pow
  rcases heven with ⟨a, ha⟩
  rcases hodd3 with ⟨b, hb⟩
  refine ⟨hpos, ⟨a - b - 1, ?_⟩⟩
  dsimp [barrierC]
  omega

theorem barrierSeed_pos_odd {K : ℕ} (hK : 1 ≤ K) :
    1 ≤ barrierSeed K ∧ Odd (barrierSeed K) := by
  have hlt := two_pow_lt_three_pow hK
  have hpos : 1 ≤ barrierSeed K := by
    dsimp [barrierSeed]
    omega
  have hpow2_even : Even (2 ^ K) := by
    rw [show K = (K - 1) + 1 by omega, pow_succ]
    exact ⟨2 ^ (K - 1), by ring⟩
  have hodd3 : Odd (3 ^ K) := (by decide : Odd 3).pow
  rcases hodd3 with ⟨a, ha⟩
  rcases hpow2_even with ⟨b, hb⟩
  refine ⟨hpos, ⟨a - b, ?_⟩⟩
  dsimp [barrierSeed]
  omega

private theorem barrierClimbState_zero (K : ℕ) :
    barrierClimbState K 0 = barrierSeed K := by
  simp [barrierClimbState, barrierSeed]

private theorem barrierClimbState_K (K : ℕ) :
    barrierClimbState K K = 2 ^ (K + 1) * barrierSeed K := by
  dsimp [barrierClimbState, barrierSeed]
  have hsub : 3 ^ K - 3 ^ K * 2 ^ (K - K) = 0 := by simp
  rw [hsub, zero_add, show 2 * K + 1 - K = K + 1 by omega]
  ring

private theorem three_pow_mul_two_pow_le {K j : ℕ} (hj : j ≤ K) :
    3 ^ j * 2 ^ (K - j) ≤ 3 ^ K := by
  calc 3 ^ j * 2 ^ (K - j) ≤ 3 ^ j * 3 ^ (K - j) :=
        Nat.mul_le_mul_left _ (two_pow_le_three_pow (K - j))
    _ = 3 ^ (j + (K - j)) := by rw [← pow_add]
    _ = 3 ^ K := by rw [show j + (K - j) = K by omega]

private theorem barrierClimbState_odd {K j : ℕ} (hj : j < K) :
    barrierClimbState K j % 2 = 1 := by
  have hle : 3 ^ j * 2 ^ (K - j) ≤ 3 ^ K := three_pow_mul_two_pow_le hj.le
  have h2a : 2 ∣ 2 ^ (K - j) := by
    rw [show K - j = (K - j - 1) + 1 by omega, pow_succ]
    exact ⟨2 ^ (K - j - 1), by ring⟩
  have h2b : 2 ∣ 2 ^ (2 * K + 1 - j) := by
    rw [show 2 * K + 1 - j = (2 * K - j) + 1 by omega, pow_succ]
    exact ⟨2 ^ (2 * K - j), by ring⟩
  rcases h2a with ⟨a, ha⟩
  rcases h2b with ⟨b, hb⟩
  have hodd3 : Odd (3 ^ K) := (by decide : Odd 3).pow
  rcases hodd3 with ⟨q, hq⟩
  dsimp [barrierClimbState]
  rw [ha] at hle
  rw [ha, hb, hq]
  rw [show 3 ^ j * (2 * a) = 2 * (3 ^ j * a) by ring] at hle ⊢
  have hle_q : 3 ^ j * a ≤ q := by omega
  have hexp : 2 * q + 1 - 2 * (3 ^ j * a) + (3 ^ j - 2 ^ j) * (2 * b) =
      2 * (q - 3 ^ j * a + (3 ^ j - 2 ^ j) * b) + 1 := by
    zify [hle_q, show 2 * (3 ^ j * a) ≤ 2 * q + 1 by omega]
    ring
  rw [hexp]
  omega

private theorem two_mul_barrierClimbState_succ {K j : ℕ} (hj : j < K) :
    2 * barrierClimbState K (j + 1) = 3 * barrierClimbState K j + barrierC K := by
  have hle1 : 3 ^ j * 2 ^ (K - j) ≤ 3 ^ K := three_pow_mul_two_pow_le hj.le
  have hle2 : 3 ^ (j + 1) * 2 ^ (K - (j + 1)) ≤ 3 ^ K := three_pow_mul_two_pow_le (by omega)
  have hj2 : 2 ^ j ≤ 3 ^ j := two_pow_le_three_pow j
  have hj2' : 2 ^ (j + 1) ≤ 3 ^ (j + 1) := two_pow_le_three_pow (j + 1)
  have hc_le : 3 ^ K ≤ 2 ^ (2 * K + 1) := (three_pow_lt_two_pow_two_mul_add_one K).le
  dsimp [barrierClimbState, barrierC]
  zify [hle1, hle2, hj2, hj2', hc_le]
  have hp1 : (2 : ℤ) ^ (K - j) = 2 * (2 : ℤ) ^ (K - (j + 1)) := by
    rw [show K - j = (K - (j + 1)) + 1 by omega, pow_succ]
    ring
  have hp2 : (2 : ℤ) ^ (2 * K + 1 - j) = 2 * (2 : ℤ) ^ (2 * K + 1 - (j + 1)) := by
    rw [show 2 * K + 1 - j = (2 * K + 1 - (j + 1)) + 1 by omega, pow_succ]
    ring
  have hp3 : (2 : ℤ) ^ (2 * K + 1) = 2 * (2 : ℤ) ^ j * (2 : ℤ) ^ (2 * K + 1 - (j + 1)) := by
    calc (2 : ℤ) ^ (2 * K + 1)
        = (2 : ℤ) ^ ((j + 1) + (2 * K + 1 - (j + 1))) := by
            congr 1; omega
      _ = (2 : ℤ) ^ (j + 1) * (2 : ℤ) ^ (2 * K + 1 - (j + 1)) := by rw [pow_add]
      _ = 2 * (2 : ℤ) ^ j * (2 : ℤ) ^ (2 * K + 1 - (j + 1)) := by rw [pow_succ]; ring
  rw [hp1, hp2, hp3]
  rw [pow_succ (3 : ℤ) j, pow_succ (2 : ℤ) j]
  ring

private theorem iterGenShortcut_barrierClimb (K : ℕ) :
    ∀ j ≤ K, iterGenShortcut 3 (barrierC K) j (barrierSeed K) = barrierClimbState K j
  | 0, _ => by simp [iterGenShortcut, barrierClimbState_zero]
  | j + 1, hj => by
    have ih := iterGenShortcut_barrierClimb K j (by omega)
    have hodd : barrierClimbState K j % 2 = 1 := barrierClimbState_odd (by omega)
    have hc := (barrierC_pos_odd K).2
    have hstep := two_mul_genShortcutStep_odd (by decide : Odd 3) hc hodd
    have h2 := two_mul_barrierClimbState_succ (by omega : j < K)
    have hnext : genShortcutStep 3 (barrierC K) (barrierClimbState K j) =
        barrierClimbState K (j + 1) := by omega
    rw [iterGenShortcut_succ_right, ih, hnext]

private theorem barrierClimbState_strictMono {K j : ℕ} (hj : j < K) :
    barrierClimbState K j < barrierClimbState K (j + 1) := by
  have h2 := two_mul_barrierClimbState_succ hj
  have hc_pos := (barrierC_pos_odd K).1
  omega

private theorem barrierClimbState_range {K j : ℕ} (hj : j ≤ K) :
    barrierSeed K ≤ barrierClimbState K j ∧
      barrierClimbState K j ≤ 2 ^ (K + 1) * barrierSeed K := by
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ K → barrierClimbState K a ≤ barrierClimbState K b := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      rw [ha]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (by omega) (by omega)) (barrierClimbState_strictMono (by omega)).le
  refine ⟨?_, ?_⟩
  · simpa [barrierClimbState_zero] using hmono 0 j (Nat.zero_le j) hj
  · simpa [barrierClimbState_K] using hmono j K hj le_rfl

private theorem iterGenShortcut_halving (c x : ℕ) :
    ∀ (r s : ℕ), r ≤ s → iterGenShortcut 3 c r (2 ^ s * x) = 2 ^ (s - r) * x
  | 0, s, _ => by simp [iterGenShortcut]
  | r + 1, s, hrs => by
    have ih := iterGenShortcut_halving c x r s (by omega)
    have hev : (2 ^ (s - r) * x) % 2 = 0 := by
      rw [show s - r = (s - (r + 1)) + 1 by omega, pow_succ,
        show 2 ^ (s - (r + 1)) * 2 * x = 2 * (2 ^ (s - (r + 1)) * x) by ring]
      exact Nat.mul_mod_right 2 _
    have hstep : genShortcutStep 3 c (2 ^ (s - r) * x) = 2 ^ (s - (r + 1)) * x := by
      unfold genShortcutStep
      simp only [hev, ↓reduceIte]
      rw [show s - r = (s - (r + 1)) + 1 by omega, pow_succ,
        show 2 ^ (s - (r + 1)) * 2 * x = 2 * (2 ^ (s - (r + 1)) * x) by ring,
        Nat.mul_div_right _ (by decide)]
    rw [iterGenShortcut_succ_right, ih, hstep]

private theorem genParityVec_replicate_true {b c x : ℕ} (k : ℕ)
    (hodd : ∀ s < k, iterGenShortcut b c s x % 2 = 1) :
    genParityVec b c k x = List.replicate k true := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have h0 : x % 2 = 1 := by simpa [iterGenShortcut] using hodd 0 (by omega)
    have htail : ∀ s < k, iterGenShortcut b c s (genShortcutStep b c x) % 2 = 1 := by
      intro s hs
      simpa [iterGenShortcut] using hodd (s + 1) (by omega)
    simp [genParityVec, h0, List.replicate_succ, ih htail]

private theorem genParityVec_replicate_false {b c x : ℕ} (k : ℕ)
    (heven : ∀ s < k, iterGenShortcut b c s x % 2 = 0) :
    genParityVec b c k x = List.replicate k false := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have h0 : x % 2 = 0 := by simpa [iterGenShortcut] using heven 0 (by omega)
    have htail : ∀ s < k, iterGenShortcut b c s (genShortcutStep b c x) % 2 = 0 := by
      intro s hs
      simpa [iterGenShortcut] using heven (s + 1) (by omega)
    simp [genParityVec, h0, List.replicate_succ, ih htail]

private theorem genHornerDrift_replicate_true (K : ℕ) :
    genHornerDrift (2 : ℤ) (3 : ℤ) (List.replicate K true) = (3 : ℤ) ^ K - (2 : ℤ) ^ K := by
  induction K with
  | zero => simp [genHornerDrift]
  | succ K ih =>
    rw [List.replicate_succ, genHornerDrift, shortcutOnes_replicate_true, ih]
    rw [pow_succ (3 : ℤ) K, pow_succ (2 : ℤ) K]
    ring

theorem genHornerDrift_barrierWord (K : ℕ) :
    genHornerDrift (2 : ℤ) (3 : ℤ) (barrierWord K) = (3 : ℤ) ^ K - (2 : ℤ) ^ K := by
  dsimp [barrierWord]
  rw [genHornerDrift_append, shortcutOnes_replicate_false]
  have hzero : genHornerDrift (2 : ℤ) (3 : ℤ) (List.replicate (K + 1) false) = 0 := by
    induction (K + 1) with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, genHornerDrift, ih]
  rw [hzero, pow_zero, one_mul, mul_zero, add_zero]
  exact genHornerDrift_replicate_true K

private theorem two_mul_three_pow_lt_two_pow_sum {K : ℕ} (hK : 1 ≤ K) :
    2 * 3 ^ K < 2 ^ (2 * K + 1) + 2 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => decide
  | succ K hK ih =>
    have hpow_le : 2 ^ K ≤ 2 ^ (2 * K + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hstep : 3 * (2 ^ (2 * K + 1) + 2 ^ K) ≤ 2 ^ (2 * (K + 1) + 1) + 2 ^ (K + 1) := by
      have h2eq : 2 ^ (2 * (K + 1) + 1) = 4 * 2 ^ (2 * K + 1) := by
        rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 2 by ring, pow_add]
        norm_num
        ring
      have h2eq' : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
      rw [h2eq, h2eq']
      omega
    calc 2 * 3 ^ (K + 1) = 3 * (2 * 3 ^ K) := by rw [pow_succ]; ring
      _ < 3 * (2 ^ (2 * K + 1) + 2 ^ K) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ 2 ^ (2 * (K + 1) + 1) + 2 ^ (K + 1) := hstep

/-- **Unbounded Discrepancy & Spread Barrier Family for `3x + c`:**
for **every** `K ≥ 1`:
1. `c_K := barrierC K = 2 ^ (2 * K + 1) - 3 ^ K` is positive and odd, `x_0 := barrierSeed K = 3 ^ K - 2 ^ K`
   is positive and odd, and `w_K := barrierWord K = 1^K 0^{K+1}` has length `2 * K + 1` and odd
   count `K`.
2. The trajectory from `x_0` under `genShortcutStep 3 c_K` has closed-form climb states
   `barrierClimbState K j` (`0 ≤ j ≤ K`) culminating at `x_K = 2 ^ (K + 1) * x_0`, followed by
   `K + 1` exact halvings back to `x_0`:
   - `iterGenShortcut 3 c_K (2 * K + 1) x_0 = x_0`,
   - `genParityVec 3 c_K (2 * K + 1) x_0 = w_K`,
   - `∀ t, x_0 ≤ iterGenShortcut 3 c_K t x_0 ∧ iterGenShortcut 3 c_K t x_0 ≤ 2 ^ (K + 1) * x_0`,
   - Minimum `x_0` attained at `t = 0`, maximum `2 ^ (K + 1) * x_0` attained at `t = K`,
   - Spread exceeds `2 ^ K`: `2 ^ K * x_0 < 2 ^ (K + 1) * x_0`, realizing a `0`-run of length
     `K + 1 > K`.
3. Contrast with `c = 1` Mersenne collapse: `genHornerDrift 2 3 w_K = 3 ^ K - 2 ^ K < 2 ^ (2 * K + 1) - 3 ^ K`,
   so `(2 ^ (2 * K + 1) - 3 ^ K) ∤ (3 ^ K - 2 ^ K)`, and **no** positive integer `(2, 3, 1)` cycle
   can realize `w_K` for any `K ≥ 1` (while `c = 1` cycles with `M ≤ b * m` collapse exclusively to
   Mersenne `1`-circuits by `gen_two_b_one_nontrivial_spread_gt_b`). -/
theorem unbounded_discrepancy_realised_by_three_x_plus_c (K : ℕ) (hK : 1 ≤ K) :
    let c_K := barrierC K
    let x_0 := barrierSeed K
    let w_K := barrierWord K
    (1 ≤ c_K ∧ Odd c_K) ∧
    (1 ≤ x_0 ∧ Odd x_0) ∧
    w_K.length = 2 * K + 1 ∧
    shortcutOnes w_K = K ∧
    (∀ j ≤ K, iterGenShortcut 3 c_K j x_0 = barrierClimbState K j) ∧
    iterGenShortcut 3 c_K K x_0 = 2 ^ (K + 1) * x_0 ∧
    (∀ r ≤ K + 1, iterGenShortcut 3 c_K (K + r) x_0 = 2 ^ (K + 1 - r) * x_0) ∧
    iterGenShortcut 3 c_K (2 * K + 1) x_0 = x_0 ∧
    genParityVec 3 c_K (2 * K + 1) x_0 = w_K ∧
    (∀ t, x_0 ≤ iterGenShortcut 3 c_K t x_0 ∧
      iterGenShortcut 3 c_K t x_0 ≤ 2 ^ (K + 1) * x_0) ∧
    2 ^ K * x_0 < 2 ^ (K + 1) * x_0 ∧
    (∀ s < K + 1, iterGenShortcut 3 c_K (K + s) x_0 % 2 = 0) ∧
    (3 ^ K - 2 ^ K < 2 ^ (2 * K + 1) - 3 ^ K ∧
      ¬ (2 ^ (2 * K + 1) - 3 ^ K) ∣ (3 ^ K - 2 ^ K) ∧
      ¬ ∃ y ≥ 1, iterGenShortcut 3 1 (2 * K + 1) y = y ∧
        genParityVec 3 1 (2 * K + 1) y = w_K) := by
  intro c_K x_0 w_K
  have hc := barrierC_pos_odd K
  have hx := barrierSeed_pos_odd hK
  have hw_len := barrierWord_length K
  have hw_ones := barrierWord_shortcutOnes K
  have hclimb : ∀ j ≤ K, iterGenShortcut 3 c_K j x_0 = barrierClimbState K j :=
    iterGenShortcut_barrierClimb K
  have hxK : iterGenShortcut 3 c_K K x_0 = 2 ^ (K + 1) * x_0 := by
    rw [hclimb K le_rfl, barrierClimbState_K]
  have hhalve : ∀ r ≤ K + 1, iterGenShortcut 3 c_K (K + r) x_0 = 2 ^ (K + 1 - r) * x_0 := by
    intro r hr
    rw [iterGenShortcut_add, hxK]
    exact iterGenShortcut_halving c_K x_0 r (K + 1) hr
  have hper_seed : iterGenShortcut 3 c_K (2 * K + 1) x_0 = x_0 := by
    rw [show 2 * K + 1 = K + (K + 1) by ring, hhalve (K + 1) le_rfl]
    simp
  have hzero_run : ∀ s < K + 1, iterGenShortcut 3 c_K (K + s) x_0 % 2 = 0 := by
    intro s hs
    rw [hhalve s hs.le, show K + 1 - s = (K - s) + 1 by omega, pow_succ,
      show 2 ^ (K - s) * 2 * x_0 = 2 * (2 ^ (K - s) * x_0) by ring]
    exact Nat.mul_mod_right 2 _
  have hword_real : genParityVec 3 c_K (2 * K + 1) x_0 = w_K := by
    rw [show 2 * K + 1 = K + (K + 1) by ring, genParityVec_add, hxK]
    have hfirst : genParityVec 3 c_K K x_0 = List.replicate K true := by
      refine genParityVec_replicate_true K (fun s hs => ?_)
      rw [hclimb s hs.le]
      exact barrierClimbState_odd hs
    have hsecond : genParityVec 3 c_K (K + 1) (2 ^ (K + 1) * x_0) =
        List.replicate (K + 1) false := by
      refine genParityVec_replicate_false (K + 1) (fun s hs => ?_)
      rw [iterGenShortcut_halving c_K x_0 s (K + 1) hs.le,
        show K + 1 - s = (K - s) + 1 by omega, pow_succ,
        show 2 ^ (K - s) * 2 * x_0 = 2 * (2 ^ (K - s) * x_0) by ring]
      exact Nat.mul_mod_right 2 _
    rw [hfirst, hsecond]
    rfl
  have hper_all : ∀ q t : ℕ,
      iterGenShortcut 3 c_K (t + q * (2 * K + 1)) x_0 = iterGenShortcut 3 c_K t x_0 := by
    intro q
    induction q with
    | zero => intro t; simp
    | succ q ih =>
      intro t
      rw [show t + (q + 1) * (2 * K + 1) = (t + q * (2 * K + 1)) + (2 * K + 1) by ring,
        add_comm, iterGenShortcut_add, hper_seed]
      exact ih t
  have hbounds : ∀ t, x_0 ≤ iterGenShortcut 3 c_K t x_0 ∧
      iterGenShortcut 3 c_K t x_0 ≤ 2 ^ (K + 1) * x_0 := by
    intro t
    have ht_eq : iterGenShortcut 3 c_K t x_0 =
        iterGenShortcut 3 c_K (t % (2 * K + 1)) x_0 := by
      conv_lhs => rw [show t = t % (2 * K + 1) + (t / (2 * K + 1)) * (2 * K + 1) by
        linarith [Nat.div_add_mod t (2 * K + 1)]]
      exact hper_all (t / (2 * K + 1)) (t % (2 * K + 1))
    rw [ht_eq]
    set u := t % (2 * K + 1)
    have hu_lt : u < 2 * K + 1 := Nat.mod_lt t (by omega)
    by_cases huK : u ≤ K
    · rw [hclimb u huK]
      exact barrierClimbState_range huK
    · have hr : u - K ≤ K + 1 := by omega
      have hu_eq : u = K + (u - K) := by omega
      rw [hu_eq, hhalve (u - K) hr]
      have hpow_le : 2 ^ (K + 1 - (u - K)) ≤ 2 ^ (K + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hpow_ge1 : 1 ≤ 2 ^ (K + 1 - (u - K)) := Nat.one_le_pow _ 2 (by decide)
      exact ⟨Nat.le_mul_of_pos_left x_0 hpow_ge1, Nat.mul_le_mul_right x_0 hpow_le⟩
  have hspread_gt : 2 ^ K * x_0 < 2 ^ (K + 1) * x_0 := by
    have h2 : 2 ^ K < 2 ^ (K + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    exact Nat.mul_lt_mul_of_pos_right h2 hx.1
  have hgap_lt : 3 ^ K - 2 ^ K < 2 ^ (2 * K + 1) - 3 ^ K := by
    have h1 := two_mul_three_pow_lt_two_pow_sum hK
    have h2 := two_pow_le_three_pow K
    have h3 := (three_pow_lt_two_pow_two_mul_add_one K).le
    omega
  have hndvd : ¬ (2 ^ (2 * K + 1) - 3 ^ K) ∣ (3 ^ K - 2 ^ K) := by
    intro hdvd
    have hpos : 0 < 3 ^ K - 2 ^ K := hx.1
    have hle : 2 ^ (2 * K + 1) - 3 ^ K ≤ 3 ^ K - 2 ^ K := Nat.le_of_dvd hpos hdvd
    omega
  have hno_c1 : ¬ ∃ y ≥ 1, iterGenShortcut 3 1 (2 * K + 1) y = y ∧
      genParityVec 3 1 (2 * K + 1) y = w_K := by
    rintro ⟨y, hy_pos, hy_per, hy_word⟩
    have hdioph := genParityVec_shortcut_diophantine (by decide : Odd 3) (by decide : Odd 1)
      (2 * K + 1) y
    dsimp [w_K] at hy_word hdioph ⊢
    rw [hy_per, hy_word, hw_ones] at hdioph
    have hdrift : genHornerDrift (2 : ℤ) (3 : ℤ) (barrierWord K) = (3 : ℤ) ^ K - (2 : ℤ) ^ K :=
      genHornerDrift_barrierWord K
    rw [hdrift] at hdioph
    have h2le3 : (2 : ℕ) ^ K ≤ 3 ^ K := two_pow_le_three_pow K
    have h3le2 : (3 : ℕ) ^ K ≤ 2 ^ (2 * K + 1) := (three_pow_lt_two_pow_two_mul_add_one K).le
    have hnat : (2 ^ (2 * K + 1) - 3 ^ K) * y = 3 ^ K - 2 ^ K := by
      zify [h2le3, h3le2]
      linarith
    exact hndvd ⟨y, hnat.symm⟩
  exact ⟨hc, hx, hw_len, hw_ones, hclimb, hxK, hhalve, hper_seed, hword_real,
    hbounds, hspread_gt, hzero_run, hgap_lt, hndvd, hno_c1⟩

/-- Explicit large-scale barrier witness at `K = 20`: `x_0 = 3 ^ 20 - 2 ^ 20 = 3485735825 > 2 ^ 27`,
period `41`, spread `2 ^ 21`, and `0`-run length `21 > 20` under `T_{2, 3, c_20}`. -/
theorem three_x_plus_c_barrier_above_two_pow_27 :
    2 ^ 27 < barrierSeed 20 ∧
    barrierSeed 20 = 3485735825 ∧
    (barrierWord 20).length = 41 ∧
    shortcutOnes (barrierWord 20) = 20 ∧
    iterGenShortcut 3 (barrierC 20) 41 (barrierSeed 20) = barrierSeed 20 ∧
    genParityVec 3 (barrierC 20) 41 (barrierSeed 20) = barrierWord 20 ∧
    (∀ t, barrierSeed 20 ≤ iterGenShortcut 3 (barrierC 20) t (barrierSeed 20) ∧
      iterGenShortcut 3 (barrierC 20) t (barrierSeed 20) ≤ 2 ^ 21 * barrierSeed 20) ∧
    ¬ ∃ y ≥ 1, iterGenShortcut 3 1 41 y = y ∧
      genParityVec 3 1 41 y = barrierWord 20 := by
  have hmain := unbounded_discrepancy_realised_by_three_x_plus_c 20 (by decide)
  rcases hmain with ⟨_, _, hw_len, hw_ones, _, _, _, hper, hword, hbounds, _, _, _, _, hno_c1⟩
  have hseed_val : barrierSeed 20 = 3485735825 := by decide
  have hgt : 2 ^ 27 < barrierSeed 20 := by decide
  exact ⟨hgt, hseed_val, hw_len, hw_ones, hper, hword, hbounds, hno_c1⟩

end CollatzAnalytic.UniversalSpreadDiscrepancyHierarchy

#print axioms CollatzAnalytic.UniversalSpreadDiscrepancyHierarchy.strict_pow_two_spread_run_bounds
#print axioms CollatzAnalytic.UniversalSpreadDiscrepancyHierarchy.strict_pow_two_spread_window_discrepancy
#print axioms CollatzAnalytic.UniversalSpreadDiscrepancyHierarchy.unbounded_discrepancy_realised_by_three_x_plus_c
#print axioms CollatzAnalytic.UniversalSpreadDiscrepancyHierarchy.three_x_plus_c_barrier_above_two_pow_27
