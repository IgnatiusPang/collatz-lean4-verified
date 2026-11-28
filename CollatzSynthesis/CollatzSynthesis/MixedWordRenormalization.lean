import CollatzSynthesis.MultiScale23Renormalization
import CollatzAnalytic.EffectiveMultiTermSUnit

/-!
# Phase 62 Object #2 v2: Arbitrary Mixed Odd/Even Word `(2 - X)` Renormalization & Carry Floor

Fixes Object #2's `AllOddSteps`-only limitation by extending `(2 - X)` renormalization and
multi-step carry bounds to **every** mixed odd/even `IsCollatzStep` trajectory `(w : ℕ → Bool, x : ℕ → ℕ)`:

1. **All-Word `(2 - X)` Wang–Eisenstein Identity (`mixed_word_wang_renormalization`):**
   `3^(onesTotal H w) * binPoly (x 0) + wordCPoly3 H w - X^H * binPoly (x H) = (2 - X) * mixedWangCarryPoly H w x`,
   specializing at `X = 2` to `collatz_block_eq_wordC` (`eval 2 (wordCPoly3 H w) = wordC H w`)
   and reducing on `AllOddSteps H (x 0)` to `iterShortcut_binPoly_carry_renormalization`.
2. **All-Word `(X + 1, 2 - X)` Breuil–Kisin Identity (`mixed_word_bk_renormalization`):**
   `(X + 1)^(onesTotal H w) * binPoly (x 0) + wordCPolyX1 H w - X^H * binPoly (x H) = (2 - X) * mixedBkCarryPoly H w x`.
3. **Closed-Cycle Equation & Perron–Golden Specialization (`closed_cycle_polynomial_eisenstein`,
   `closed_cycle_perron_carry_pos`):**
   For any `S`-periodic trajectory (`x S = x 0`, `1 ≤ A < S`, `3^A < 2^S`), gives the real root
   `ρ ∈ (1, 2)` with `(ρ + 1)^A = ρ^S` and `(2 - ρ) * carry_eval ρ = wordCPolyX1_eval ρ > 0`.
4. **Multi-Step Cumulative Carry Lower Bound (`mixed_word_carry_sum_lower_bound`):**
   Evaluates `mixed_word_bk_renormalization` at `X = 1` (`eval_one_bkCarryPoly`) to lower-bound
   unweighted cumulative carries `∑_{t < H, w t} syracuseCarries (x t)` on any trajectory and any cycle.
-/

namespace CollatzSynthesis

open scoped BigOperators
open Polynomial CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.EffectiveMultiTermSUnit

noncomputable section

/-! ### 1. Mixed-Word `(2 - X)` Carry Polynomials & All-Word Telescoping -/

/-- Accumulated `(2 - X)` Wang carry polynomial across an arbitrary `H`-step mixed odd/even word. -/
def mixedWangCarryPoly (H : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range H,
    if w t then (3 : Polynomial ℤ) ^ (onesAfter H w t) * Polynomial.X ^ t * wangCarryPoly (x t)
    else 0

/-- Accumulated `(X + 1)`-weighted Breuil–Kisin `(2 - X)` carry polynomial across an `H`-step word. -/
def mixedBkCarryPoly (H : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ) : Polynomial ℤ :=
  weightedMixedCarryPolyX1 H w (fun t => bkCarryPoly (x t))

/-- Total unweighted `(3n + 1)` binary carries across all odd steps in `0 .. H - 1`. -/
def unweightedBkCarrySum (H : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ) : ℕ :=
  ∑ t ∈ Finset.range H, if w t then syracuseCarries (x t) else 0

private lemma mixedWangCarryPoly_succ (t : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ) :
    mixedWangCarryPoly (t + 1) w x =
      if w t then 3 * mixedWangCarryPoly t w x + Polynomial.X ^ t * wangCarryPoly (x t)
      else mixedWangCarryPoly t w x := by
  unfold mixedWangCarryPoly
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

private lemma binPoly_odd_collatz_wang {m m' : ℕ} (h : 2 * m' = 3 * m + 1) :
    3 * binPoly m + 1 - Polynomial.X * binPoly m' = (2 - Polynomial.X) * wangCarryPoly m := by
  have hbin : Polynomial.X * binPoly m' = binPoly (3 * m + 1) := by
    rw [← binPoly_two_mul m', h]
  rw [hbin]
  exact three_mul_binPoly_sub_eq_wang_eisenstein m

private lemma binPoly_odd_collatz_bk {m m' : ℕ} (h : 2 * m' = 3 * m + 1) :
    (Polynomial.X + 1) * binPoly m + 1 - Polynomial.X * binPoly m' =
      (2 - Polynomial.X) * bkCarryPoly m := by
  have hbin : Polynomial.X * binPoly m' = binPoly (3 * m + 1) := by
    rw [← binPoly_two_mul m', h]
  rw [hbin]
  simpa [bkOddRaw] using bkOddRaw_sub_binPoly_eq_eisenstein m

private lemma binPoly_even_collatz {m m' : ℕ} (h : 2 * m' = m) :
    binPoly m = Polynomial.X * binPoly m' := by
  rw [← h, binPoly_two_mul]

/-- **All-Word Wang `(2 - X)` Renormalization (`mixed_word_wang_renormalization`):**
    along **any** `H`-step mixed odd/even `IsCollatzStep` trajectory `(w, x)`,
    `3^(onesTotal H w) * binPoly (x 0) + wordCPoly3 H w - X^H * binPoly (x H) = (2 - X) * mixedWangCarryPoly H w x`. -/
theorem mixed_word_wang_renormalization (H : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (h_step : ∀ t < H, IsCollatzStep (w t) (x t) (x (t + 1))) :
    (3 : Polynomial ℤ) ^ (onesTotal H w) * binPoly (x 0) + wordCPoly3 H w -
        Polynomial.X ^ H * binPoly (x H) =
      (2 - Polynomial.X) * mixedWangCarryPoly H w x := by
  induction H with
  | zero =>
    simp [onesTotal, wordCPoly3, mixedWangCarryPoly]
  | succ t ih =>
    have ih' := ih (fun k hk => h_step k (Nat.lt_succ_of_lt hk))
    have hst := h_step t (Nat.lt_succ_self t)
    rw [onesTotal_succ, wordCPoly3_succ, mixedWangCarryPoly_succ]
    cases hwt : w t
    · unfold IsCollatzStep at hst
      simp only [hwt, Bool.false_eq_true, ↓reduceIte] at hst
      have hev := binPoly_even_collatz hst.2
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, pow_succ]
      linear_combination ih' + Polynomial.X ^ t * hev
    · unfold IsCollatzStep at hst
      simp only [hwt, ↓reduceIte] at hst
      have hodd := binPoly_odd_collatz_wang hst.2
      simp only [↓reduceIte, pow_add, pow_one, pow_succ]
      linear_combination 3 * ih' + Polynomial.X ^ t * hodd

/-- **All-Word Breuil–Kisin `(2 - X)` Renormalization (`mixed_word_bk_renormalization`):**
    along **any** `H`-step mixed odd/even `IsCollatzStep` trajectory `(w, x)`,
    `(X + 1)^(onesTotal H w) * binPoly (x 0) + wordCPolyX1 H w - X^H * binPoly (x H) = (2 - X) * mixedBkCarryPoly H w x`. -/
theorem mixed_word_bk_renormalization (H : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (h_step : ∀ t < H, IsCollatzStep (w t) (x t) (x (t + 1))) :
    (Polynomial.X + 1) ^ (onesTotal H w) * binPoly (x 0) + wordCPolyX1 H w -
        Polynomial.X ^ H * binPoly (x H) =
      (2 - Polynomial.X) * mixedBkCarryPoly H w x := by
  refine mixed_word_polynomial_eisenstein_gen H w (fun t => binPoly (x t))
    (fun t => bkCarryPoly (x t)) ?_ ?_
  · intro t ht hwt
    have hst := h_step t ht
    unfold IsCollatzStep at hst
    simp only [hwt, ↓reduceIte] at hst
    exact binPoly_odd_collatz_bk hst.2
  · intro t ht hwt
    have hst := h_step t ht
    unfold IsCollatzStep at hst
    simp only [hwt, Bool.false_eq_true, ↓reduceIte] at hst
    exact binPoly_even_collatz hst.2

/-! ### 2. Closed-Cycle `(2 - X)` Specialization & Perron Root Positivity -/

/-- **Closed-Cycle `(2 - X)` Equation (`closed_cycle_polynomial_eisenstein`):**
    for any `S`-periodic trajectory `x S = x 0`,
    `((X + 1)^A - X^S) * binPoly (x 0) + wordCPolyX1 S w = (2 - X) * mixedBkCarryPoly S w x`. -/
theorem closed_cycle_polynomial_eisenstein (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (hcyc : x S = x 0) (h_step : ∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) :
    ((Polynomial.X + 1) ^ (onesTotal S w) - Polynomial.X ^ S) * binPoly (x 0) +
        wordCPolyX1 S w =
      (2 - Polynomial.X) * mixedBkCarryPoly S w x := by
  have h := mixed_word_bk_renormalization S w x h_step
  rw [hcyc] at h
  linear_combination h

/-- **Perron–Golden Cycle Positivity (`closed_cycle_perron_carry_pos`):**
    for any `S`-periodic trajectory with `1 ≤ A := onesTotal S w`, `2 ≤ S`, `3^A < 2^S`,
    the Perron root `ρ ∈ (1, 2)` (`(ρ + 1)^A = ρ^S`) satisfies
    `(2 - ρ) * (mixedBkCarryPoly S w x).eval₂ ℝ ρ = (wordCPolyX1 S w).eval₂ ℝ ρ > 0`. -/
theorem closed_cycle_perron_carry_pos (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (hcyc : x S = x 0) (h_step : ∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1)))
    (hA : 1 ≤ onesTotal S w) (hS : 2 ≤ S) (hratio : 3 ^ onesTotal S w < 2 ^ S) :
    ∃ ρ ∈ Set.Ioo (1 : ℝ) 2,
      (ρ + 1) ^ (onesTotal S w) = ρ ^ S ∧
      0 < (2 - ρ) * (mixedBkCarryPoly S w x).eval₂ (Int.castRingHom ℝ) ρ ∧
      (2 - ρ) * (mixedBkCarryPoly S w x).eval₂ (Int.castRingHom ℝ) ρ =
        (wordCPolyX1 S w).eval₂ (Int.castRingHom ℝ) ρ := by
  obtain ⟨ρ, hρ_mem, hρ_eq⟩ :=
    exists_perron_cycle_root_Ioo_one_two (onesTotal S w) S hA hS hratio
  have hev := congrArg (Polynomial.eval₂ (Int.castRingHom ℝ) ρ)
    (closed_cycle_polynomial_eisenstein S w x hcyc h_step)
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one,
    Polynomial.eval₂_ofNat] at hev
  have hvan : (ρ + 1) ^ onesTotal S w - ρ ^ S = 0 := sub_eq_zero.mpr hρ_eq
  rw [hvan, zero_mul, zero_add] at hev
  have hpos := eval₂_real_wordCPolyX1_pos w hA hρ_mem.1
  exact ⟨ρ, hρ_mem, hρ_eq, hev ▸ hpos, hev.symm⟩

/-! ### 3. Multi-Step Cumulative Carry Lower-Bound Inequality (`X = 1`) -/

private lemma onesAfter_add_one_le_onesTotal {H t : ℕ} (ht : t < H) (w : ℕ → Bool)
    (hwt : w t = true) :
    onesAfter H w t + 1 ≤ onesTotal H w := by
  unfold onesAfter onesTotal
  have hsub : Finset.Ioo t H ⊆ (Finset.range H).erase t := by
    intro i hi
    simp only [Finset.mem_Ioo] at hi
    rw [Finset.mem_erase, Finset.mem_range]
    exact ⟨by omega, hi.2⟩
  have hf_sub : (Finset.Ioo t H).filter (fun i => w i = true) ⊆
      ((Finset.range H).filter (fun i => w i = true)).erase t := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
    have hii := hsub hi.1
    rw [Finset.mem_erase, Finset.mem_range] at hii
    exact ⟨hii.1, hii.2, hi.2⟩
  have ht_mem : t ∈ (Finset.range H).filter (fun i => w i = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hwt⟩
  have hcard_le := Finset.card_le_card hf_sub
  rw [Finset.card_erase_of_mem ht_mem] at hcard_le
  have hpos : 0 < ((Finset.range H).filter (fun i => w i = true)).card :=
    Finset.card_pos.mpr ⟨t, ht_mem⟩
  omega

/-- **Multi-Step Carry Balance & Lower-Bound Inequality (`mixed_word_carry_sum_lower_bound`):**
    along any `H`-step mixed odd/even trajectory `(w, x)` (`A := onesTotal H w`):
    1. Exact `X = 1` balance:
       `2^A * popcount (x 0) + (2^A - 1) = popcount (x H) + Int.toNat ((mixedBkCarryPoly H w x).eval 1)`.
    2. Explicit unweighted carry floor (`1 ≤ A`):
       `2^A * popcount (x 0) + (2^A - 1) ≤ popcount (x H) + 2^(A - 1) * unweightedBkCarrySum H w x`,
       specializing on closed cycles (`x H = x 0`) to
       `(2^A - 1) * (popcount (x 0) + 1) ≤ 2^(A - 1) * unweightedBkCarrySum H w x`. -/
theorem mixed_word_carry_sum_lower_bound (H : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (h_step : ∀ t < H, IsCollatzStep (w t) (x t) (x (t + 1))) :
    ((2 : ℕ) ^ (onesTotal H w) * popcount (x 0) + ((2 : ℕ) ^ (onesTotal H w) - 1) =
      popcount (x H) + Int.toNat ((mixedBkCarryPoly H w x).eval 1)) ∧
    (1 ≤ onesTotal H w →
      2 ^ (onesTotal H w) * popcount (x 0) + (2 ^ (onesTotal H w) - 1) ≤
        popcount (x H) + 2 ^ (onesTotal H w - 1) * unweightedBkCarrySum H w x) ∧
    (x H = x 0 → 1 ≤ onesTotal H w →
      (2 ^ (onesTotal H w) - 1) * (popcount (x 0) + 1) ≤
        2 ^ (onesTotal H w - 1) * unweightedBkCarrySum H w x) := by
  have hbk := congrArg (Polynomial.eval 1) (mixed_word_bk_renormalization H w x h_step)
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, one_pow, one_mul,
    eval_one_binPoly, eval_one_wordCPolyX1] at hbk
  have htwo : ((1 : ℤ) + 1) = 2 := by decide
  rw [htwo] at hbk
  have hm_ev : (mixedBkCarryPoly H w x).eval 1 =
      ∑ t ∈ Finset.range H,
        if w t then (2 : ℤ) ^ (onesAfter H w t) * (syracuseCarries (x t) : ℤ) else 0 := by
    unfold mixedBkCarryPoly weightedMixedCarryPolyX1
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    cases hwt : w t
    · simp
    · simp only [↓reduceIte, Polynomial.coe_evalRingHom, eval_mul, eval_pow, eval_add, eval_X,
        eval_one, one_pow, mul_one, eval_one_bkCarryPoly]
      norm_num
  have hm_nn : 0 ≤ (mixedBkCarryPoly H w x).eval 1 := by
    rw [hm_ev]
    refine Finset.sum_nonneg fun t _ => ?_
    split_ifs <;> positivity
  have hm_nat : Int.toNat ((mixedBkCarryPoly H w x).eval 1) =
      ∑ t ∈ Finset.range H, if w t then 2 ^ (onesAfter H w t) * syracuseCarries (x t) else 0 := by
    have hz : ((∑ t ∈ Finset.range H,
        if w t then 2 ^ (onesAfter H w t) * syracuseCarries (x t) else 0 : ℕ) : ℤ) =
        (mixedBkCarryPoly H w x).eval 1 := by
      rw [hm_ev, Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    omega
  have hpow1 : (1 : ℕ) ≤ 2 ^ onesTotal H w := Nat.one_le_pow _ 2 (by decide)
  have hbal_nat : 2 ^ onesTotal H w * popcount (x 0) + (2 ^ onesTotal H w - 1) =
      popcount (x H) + Int.toNat ((mixedBkCarryPoly H w x).eval 1) := by
    zify [hpow1]
    have hto : ((Int.toNat ((mixedBkCarryPoly H w x).eval 1) : ℕ) : ℤ) =
        (mixedBkCarryPoly H w x).eval 1 := Int.toNat_of_nonneg hm_nn
    rw [hto]
    linarith
  have hfloor : 1 ≤ onesTotal H w →
      2 ^ onesTotal H w * popcount (x 0) + (2 ^ onesTotal H w - 1) ≤
        popcount (x H) + 2 ^ (onesTotal H w - 1) * unweightedBkCarrySum H w x := by
    intro hA
    have hm_le : Int.toNat ((mixedBkCarryPoly H w x).eval 1) ≤
        2 ^ (onesTotal H w - 1) * unweightedBkCarrySum H w x := by
      rw [hm_nat]
      unfold unweightedBkCarrySum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht => ?_
      have ht_lt : t < H := Finset.mem_range.mp ht
      cases hwt : w t
      · simp
      · simp only [↓reduceIte]
        have hoa := onesAfter_add_one_le_onesTotal ht_lt w hwt
        have hpow_le : 2 ^ onesAfter H w t ≤ 2 ^ (onesTotal H w - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.mul_le_mul_right _ hpow_le
    omega
  refine ⟨hbal_nat, hfloor, ?_⟩
  intro hcyc hA
  have hf := hfloor hA
  rw [hcyc] at hf
  have h1p : popcount (x 0) ≤ 2 ^ onesTotal H w * popcount (x 0) :=
    Nat.le_mul_of_pos_left _ hpow1
  have hid : 2 ^ onesTotal H w * popcount (x 0) + (2 ^ onesTotal H w - 1) - popcount (x 0) =
      (2 ^ onesTotal H w - 1) * (popcount (x 0) + 1) := by
    have hsub : 2 ^ onesTotal H w * popcount (x 0) - popcount (x 0) =
        (2 ^ onesTotal H w - 1) * popcount (x 0) := by
      rw [Nat.sub_mul, Nat.one_mul]
    rw [Nat.sub_add_comm h1p, hsub]
    ring
  omega

/-- **Mixed Odd/Even Non-Vacuity Witness Above `2^27`:**
    `134,217,755 → 201,326,633 → 301,989,950 → 150,994,975 → 226,492,463` (`H = 4`, `A = 3` odd
    steps and `1` even halving step) witnesses `mixed_word_wang_renormalization`,
    `mixed_word_bk_renormalization`, and `mixed_word_carry_sum_lower_bound`. -/
private def w_mixed4 : ℕ → Bool
  | 0 => true
  | 1 => true
  | 2 => false
  | _ => true

private def x_mixed4 : ℕ → ℕ
  | 0 => 134217755
  | 1 => 201326633
  | 2 => 301989950
  | 3 => 150994975
  | _ => 226492463

example :
    134217728 < x_mixed4 0 ∧
    (3 : Polynomial ℤ) ^ 3 * binPoly (x_mixed4 0) + wordCPoly3 4 w_mixed4 -
        Polynomial.X ^ 4 * binPoly (x_mixed4 4) =
      (2 - Polynomial.X) * mixedWangCarryPoly 4 w_mixed4 x_mixed4 ∧
    (2 ^ 3 * popcount (x_mixed4 0) + (2 ^ 3 - 1) ≤
      popcount (x_mixed4 4) + 2 ^ 2 * unweightedBkCarrySum 4 w_mixed4 x_mixed4) := by
  have hstep : ∀ t < 4, IsCollatzStep (w_mixed4 t) (x_mixed4 t) (x_mixed4 (t + 1)) := by
    intro t ht
    interval_cases t <;> simp [IsCollatzStep, w_mixed4, x_mixed4] <;> decide
  have hA : onesTotal 4 w_mixed4 = 3 := by
    unfold onesTotal w_mixed4
    decide
  have hwang := mixed_word_wang_renormalization 4 w_mixed4 x_mixed4 hstep
  have hfloor := (mixed_word_carry_sum_lower_bound 4 w_mixed4 x_mixed4 hstep).2.1
  rw [hA] at hwang hfloor
  exact ⟨by decide, hwang, hfloor (by decide)⟩

end
end CollatzSynthesis
