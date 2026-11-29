import CollatzSynthesis.MultiScale23Renormalization
import CollatzAnalytic.EffectiveMultiTermSUnit
import CollatzAnalytic.GaloisCycleHeightBounds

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

/-! ### 5. Phase 63 Milestone 2: Slack-Free Unweighted Conservation & Hasse Moment (`X = 1`) -/

/-- **1-Step Slack-Free Popcount–Carry Balance (`odd_collatz_exact_carry_popcount_balance`):**
    evaluating `binPoly_odd_collatz_bk` at `X = 1` gives exact equality
    `popcount (3 * n + 1) + syracuseCarries n = 2 * popcount n + 1`. -/
theorem odd_collatz_exact_carry_popcount_balance (n : ℕ) :
    popcount (3 * n + 1) + syracuseCarries n = 2 * popcount n + 1 := by
  have hpoly : (Polynomial.X + 1) * binPoly n + 1 - binPoly (3 * n + 1) =
      (2 - Polynomial.X) * bkCarryPoly n := by
    simpa [bkOddRaw] using bkOddRaw_sub_binPoly_eq_eisenstein n
  have hev := congrArg (Polynomial.eval (1 : ℤ)) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat, eval_one_binPoly, eval_one_bkCarryPoly] at hev
  omega

/-- **Even Halving Popcount Invariance (`even_collatz_popcount_eq`):**
    for every `m m'` with `2 * m' = m`, `popcount m = popcount m'`. -/
theorem even_collatz_popcount_eq {m m' : ℕ} (h : 2 * m' = m) : popcount m = popcount m' := by
  rw [← h, popcount_mul_two]

private theorem eval_one_binPoly_odd_step_63 {m m' : ℕ} (h : 2 * m' = 3 * m + 1) :
    popcount m' + syracuseCarries m = 2 * popcount m + 1 := by
  have hp : popcount (3 * m + 1) = popcount m' := by
    rw [← h, popcount_mul_two]
  rw [← hp]
  exact odd_collatz_exact_carry_popcount_balance m

/-- **All-Word Exact Slack-Free Carry Conservation (`mixed_word_exact_unweighted_carry_conservation`):**
    along **every** mixed `H`-step `IsCollatzStep` word `(w, x)` with `A = onesTotal H w` odd steps,
    `unweightedBkCarrySum H w x + popcount (x H) = popcount (x 0) + A + ∑_{t < H, w t} popcount (x t)`,
    completely eliminating the `2^(A-1)` exponential dilution factor. -/
theorem mixed_word_exact_unweighted_carry_conservation (H : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (h_step : ∀ t < H, IsCollatzStep (w t) (x t) (x (t + 1))) :
    unweightedBkCarrySum H w x + popcount (x H) =
      popcount (x 0) + onesTotal H w +
        ∑ t ∈ Finset.range H, if w t then popcount (x t) else 0 := by
  induction H with
  | zero =>
    simp [unweightedBkCarrySum, onesTotal]
  | succ t ih =>
    have ih' := ih fun s hs => h_step s (Nat.lt_succ_of_lt hs)
    have hst := h_step t (Nat.lt_succ_self t)
    unfold unweightedBkCarrySum at ih' ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, onesTotal_succ]
    cases hwt : w t
    · rw [hwt] at hst
      simp only [IsCollatzStep, Bool.false_eq_true, ↓reduceIte] at hst
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have hev := even_collatz_popcount_eq hst.2
      omega
    · rw [hwt] at hst
      simp only [IsCollatzStep, ↓reduceIte] at hst ⊢
      have hbal := eval_one_binPoly_odd_step_63 hst.2
      omega

/-- **Closed-Cycle Exact Carry Conservation (`closed_cycle_exact_unweighted_carry_conservation`):**
    whenever `x S = x 0`, total unweighted carries satisfy
    `unweightedBkCarrySum S w x = onesTotal S w + ∑_{t < S, w t} popcount (x t)`. -/
theorem closed_cycle_exact_unweighted_carry_conservation (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (hcyc : x S = x 0) (h_step : ∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) :
    unweightedBkCarrySum S w x =
      onesTotal S w + ∑ t ∈ Finset.range S, if w t then popcount (x t) else 0 := by
  have h := mixed_word_exact_unweighted_carry_conservation S w x h_step
  rw [hcyc] at h
  omega

/-- Binary Hasse first bit-moment `∑_j j * bit_j(n)`. -/
def bitMoment (n : ℕ) : ℕ :=
  if _hn : n = 0 then 0 else bitMoment (n / 2) + popcount (n / 2)
termination_by n
decreasing_by omega

@[simp]
theorem bitMoment_zero : bitMoment 0 = 0 := by
  rw [bitMoment]; simp

theorem bitMoment_two_mul (n : ℕ) : bitMoment (2 * n) = bitMoment n + popcount n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [popcount_zero]
  · rw [bitMoment]
    have hne : 2 * n ≠ 0 := by omega
    have hdiv : 2 * n / 2 = n := by omega
    simp [hne, hdiv]

theorem bitMoment_two_mul_add_one (n : ℕ) :
    bitMoment (2 * n + 1) = bitMoment n + popcount n := by
  rw [bitMoment]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [hdiv]

theorem derivative_eval_one_binPoly (n : ℕ) :
    (Polynomial.derivative (binPoly n)).eval 1 = (bitMoment n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hm : n / 2 < n := Nat.div_lt_self hn (by decide)
      have hdiv_eq : 2 * (n / 2) + n % 2 = n := by omega
      have hpoly : binPoly n = Polynomial.C ((n % 2 : ℕ) : ℤ) + Polynomial.X * binPoly (n / 2) :=
        binPoly_step hn
      rw [hpoly, map_add, Polynomial.derivative_C, zero_add, Polynomial.derivative_mul,
        Polynomial.derivative_X, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, one_mul, eval_one_binPoly, ih (n / 2) hm]
      conv_rhs => rw [← hdiv_eq]
      rcases Nat.mod_two_eq_zero_or_one n with hm0 | hm1
      · rw [hm0, add_zero, bitMoment_two_mul]; push_cast; ring
      · rw [hm1, bitMoment_two_mul_add_one]; push_cast; ring

/-- **All-Word Hasse First-Derivative Bit-Moment Identity (`mixed_word_bk_first_derivative_moment`):**
    differentiating `mixed_word_bk_renormalization` at `X = 1` relates the bit-moment flux between
    `x 0` and `x H` to `(wordCPolyX1 H w)'(1)` and `(mixedBkCarryPoly H w x)'(1) - C_w(1)`. -/
theorem mixed_word_bk_first_derivative_moment (H : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (h_step : ∀ t < H, IsCollatzStep (w t) (x t) (x (t + 1))) :
    (onesTotal H w : ℤ) * (2 : ℤ) ^ (onesTotal H w - 1) * (popcount (x 0) : ℤ) +
        (2 : ℤ) ^ onesTotal H w * (bitMoment (x 0) : ℤ) +
        (Polynomial.derivative (wordCPolyX1 H w)).eval 1 -
        ((H : ℤ) * (popcount (x H) : ℤ) + (bitMoment (x H) : ℤ)) =
      (Polynomial.derivative (mixedBkCarryPoly H w x)).eval 1 -
        (mixedBkCarryPoly H w x).eval 1 := by
  have hid := mixed_word_bk_renormalization H w x h_step
  have hder := congrArg (fun P : Polynomial ℤ => (Polynomial.derivative P).eval 1) hid
  have hderL :
      (Polynomial.derivative ((Polynomial.X + 1) ^ onesTotal H w)).eval 1 =
        (onesTotal H w : ℤ) * (2 : ℤ) ^ (onesTotal H w - 1) := by
    rw [Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_one, add_zero, mul_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    norm_num
  have hderX :
      (Polynomial.derivative ((Polynomial.X : Polynomial ℤ) ^ H)).eval 1 = (H : ℤ) := by
    rw [Polynomial.derivative_X_pow]
    simp
  simp only [map_sub, map_add, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
    Polynomial.derivative_X, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_zero, Polynomial.eval_one,
    hderL, hderX, eval_one_binPoly, derivative_eval_one_binPoly] at hder
  have hval1 : ((1 : ℤ) + 1) ^ onesTotal H w = (2 : ℤ) ^ onesTotal H w := by ring
  have hval2 : ((2 : ℤ) - 1) = 1 := by ring
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat, one_pow, one_mul, hval1, hval2] at hder
  linarith

/-- **Slack-Free & Moment Non-Vacuity Witness Above `2^27`:**
    at `x_mixed4 0 = 134,217,755 > 2^27` (`H = 4`, `A = 3`), both the exact slack-free
    conservation identity and the Hasse `X = 1` first-derivative bit-moment identity hold. -/
example :
    134217728 < x_mixed4 0 ∧
    (unweightedBkCarrySum 4 w_mixed4 x_mixed4 + popcount (x_mixed4 4) =
      popcount (x_mixed4 0) + onesTotal 4 w_mixed4 +
        ∑ t ∈ Finset.range 4, if w_mixed4 t then popcount (x_mixed4 t) else 0) ∧
    ((onesTotal 4 w_mixed4 : ℤ) * (2 : ℤ) ^ (onesTotal 4 w_mixed4 - 1) * (popcount (x_mixed4 0) : ℤ) +
        (2 : ℤ) ^ onesTotal 4 w_mixed4 * (bitMoment (x_mixed4 0) : ℤ) +
        (Polynomial.derivative (wordCPolyX1 4 w_mixed4)).eval 1 -
        ((4 : ℤ) * (popcount (x_mixed4 4) : ℤ) + (bitMoment (x_mixed4 4) : ℤ)) =
      (Polynomial.derivative (mixedBkCarryPoly 4 w_mixed4 x_mixed4)).eval 1 -
        (mixedBkCarryPoly 4 w_mixed4 x_mixed4).eval 1) := by
  have hstep : ∀ t < 4, IsCollatzStep (w_mixed4 t) (x_mixed4 t) (x_mixed4 (t + 1)) := by
    intro t ht
    interval_cases t <;> simp [IsCollatzStep, w_mixed4, x_mixed4] <;> decide
  exact ⟨by decide,
    mixed_word_exact_unweighted_carry_conservation 4 w_mixed4 x_mixed4 hstep,
    mixed_word_bk_first_derivative_moment 4 w_mixed4 x_mixed4 hstep⟩

/-- **Perron Resonant Closed-Cycle Carry Lower Bound (`closed_cycle_perron_resonant_carry_lower_bound`):**
    combining `closed_cycle_perron_carry_pos` with the two-sided Perron–Golden sandwich
    `perron_cycle_root_two_sided_sandwich` (`2 - ρ ≤ 6 * D / ((3*S - 2*A) * 3^A)`) proves an
    explicit polynomial carry lower bound along any non-trivial `S`-periodic cycle, and pairs
    with `perron_cycle_root_rhin_kappa14_repulsion` for `11801 ≤ A`. -/
theorem closed_cycle_perron_resonant_carry_lower_bound (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (hcyc : x S = x 0) (h_step : ∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1)))
    (hA : 1 ≤ onesTotal S w) (hS : 2 ≤ S) (hratio : 3 ^ onesTotal S w < 2 ^ S) :
    ∃ ρ ∈ Set.Ioo (1 : ℝ) 2,
      (ρ + 1) ^ (onesTotal S w) = ρ ^ S ∧
      ((2 : ℝ) ^ S - (3 : ℝ) ^ onesTotal S w) / ((S : ℝ) * (2 : ℝ) ^ (S - 1)) < 2 - ρ ∧
      2 - ρ ≤ (6 * ((2 : ℝ) ^ S - (3 : ℝ) ^ onesTotal S w)) /
        ((3 * (S : ℝ) - 2 * (onesTotal S w : ℝ)) * (3 : ℝ) ^ onesTotal S w) ∧
      (wordCPolyX1 S w).eval₂ (Int.castRingHom ℝ) ρ *
          ((3 * (S : ℝ) - 2 * (onesTotal S w : ℝ)) * (3 : ℝ) ^ onesTotal S w) ≤
        6 * ((2 : ℝ) ^ S - (3 : ℝ) ^ onesTotal S w) *
          (mixedBkCarryPoly S w x).eval₂ (Int.castRingHom ℝ) ρ := by
  obtain ⟨ρ, hρ_mem, hroot, hpos, heq⟩ :=
    closed_cycle_perron_carry_pos S w x hcyc h_step hA hS hratio
  obtain ⟨hlo, hhi⟩ :=
    perron_cycle_root_two_sided_sandwich (onesTotal S w) S hA hS hratio hρ_mem.1 hρ_mem.2 hroot
  have hAS : onesTotal S w < S := by
    by_contra hle
    have hSA : S ≤ onesTotal S w := by omega
    have h23 : 2 ^ onesTotal S w ≤ 3 ^ onesTotal S w := Nat.pow_le_pow_left (by decide) _
    have h2s : 2 ^ S ≤ 2 ^ onesTotal S w := Nat.pow_le_pow_right (by decide) hSA
    omega
  have h3S2A_pos : (0 : ℝ) < (3 * (S : ℝ) - 2 * (onesTotal S w : ℝ)) * (3 : ℝ) ^ onesTotal S w := by
    have hlt : (onesTotal S w : ℝ) < (S : ℝ) := by exact_mod_cast hAS
    have h1 : (0 : ℝ) < 3 * (S : ℝ) - 2 * (onesTotal S w : ℝ) := by linarith
    positivity
  have h2ρ_pos : 0 < 2 - ρ := by linarith [hρ_mem.2]
  have hC_nn : 0 ≤ (mixedBkCarryPoly S w x).eval₂ (Int.castRingHom ℝ) ρ := by
    nlinarith
  have hmul : (2 - ρ) * (mixedBkCarryPoly S w x).eval₂ (Int.castRingHom ℝ) ρ ≤
      ((6 * ((2 : ℝ) ^ S - (3 : ℝ) ^ onesTotal S w)) /
        ((3 * (S : ℝ) - 2 * (onesTotal S w : ℝ)) * (3 : ℝ) ^ onesTotal S w)) *
        (mixedBkCarryPoly S w x).eval₂ (Int.castRingHom ℝ) ρ :=
    mul_le_mul_of_nonneg_right hhi hC_nn
  rw [heq] at hmul
  have hbound :
      (wordCPolyX1 S w).eval₂ (Int.castRingHom ℝ) ρ *
          ((3 * (S : ℝ) - 2 * (onesTotal S w : ℝ)) * (3 : ℝ) ^ onesTotal S w) ≤
        6 * ((2 : ℝ) ^ S - (3 : ℝ) ^ onesTotal S w) *
          (mixedBkCarryPoly S w x).eval₂ (Int.castRingHom ℝ) ρ := by
    rw [← le_div_iff₀ h3S2A_pos]
    calc (wordCPolyX1 S w).eval₂ (Int.castRingHom ℝ) ρ ≤
          (6 * ((2 : ℝ) ^ S - (3 : ℝ) ^ onesTotal S w)) /
            ((3 * (S : ℝ) - 2 * (onesTotal S w : ℝ)) * (3 : ℝ) ^ onesTotal S w) *
            (mixedBkCarryPoly S w x).eval₂ (Int.castRingHom ℝ) ρ := hmul
      _ = (6 * ((2 : ℝ) ^ S - (3 : ℝ) ^ onesTotal S w) *
            (mixedBkCarryPoly S w x).eval₂ (Int.castRingHom ℝ) ρ) /
            ((3 * (S : ℝ) - 2 * (onesTotal S w : ℝ)) * (3 : ℝ) ^ onesTotal S w) := by
          ring
  exact ⟨ρ, hρ_mem, hroot, hlo, hhi, hbound⟩

/-- Explicit `> 2^27` non-vacuity witness for `closed_cycle_perron_resonant_carry_lower_bound`'s
    `(A, S) = (17, 27)` Perron sandwich paired with `(2 - ρ)` carry bridge. -/
example : 134217728 = 2 ^ 27 ∧ 3 ^ 17 < 2 ^ 27 ∧
    ∃ ρ ∈ Set.Ioo (1 : ℝ) 2, (ρ + 1) ^ 17 = ρ ^ 27 ∧
      ((2 : ℝ) ^ 27 - (3 : ℝ) ^ 17) / ((27 : ℝ) * (2 : ℝ) ^ 26) < 2 - ρ := by
  obtain ⟨h27, hrat, ρ, hmem, hroot, hlo, _⟩ :=
    (show 134217728 = 2 ^ 27 ∧ 3 ^ 17 < 2 ^ 27 ∧
        ∃ ρ ∈ Set.Ioo (1 : ℝ) 2, (ρ + 1) ^ 17 = ρ ^ 27 ∧
          ((2 : ℝ) ^ 27 - (3 : ℝ) ^ 17) / ((27 : ℝ) * (2 : ℝ) ^ 26) < 2 - ρ ∧
          2 - ρ ≤ (6 * ((2 : ℝ) ^ 27 - (3 : ℝ) ^ 17)) /
            ((3 * (27 : ℝ) - 2 * (17 : ℝ)) * (3 : ℝ) ^ 17) from by
      refine ⟨rfl, by decide, ?_⟩
      obtain ⟨ρ, hmem, hroot⟩ := exists_perron_cycle_root_Ioo_one_two 17 27 (by decide) (by decide) (by decide)
      exact ⟨ρ, hmem, hroot, perron_cycle_root_two_sided_sandwich 17 27 (by decide) (by decide) (by decide) hmem.1 hmem.2 hroot⟩)
  exact ⟨h27, hrat, ρ, hmem, hroot, hlo⟩


/-! ### Phase 64 (Object #2 v4 / Attack B1 part 1): second Hasse moment & all-roots Galois equation -/

/-- Binary quadratic bit-spread `∑_j j * (j - 1) * bit_j(n) = (binPoly n)''(1)`. -/
def bitSpread (n : ℕ) : ℕ :=
  if _hn : n = 0 then 0 else bitSpread (n / 2) + 2 * bitMoment (n / 2)
termination_by n
decreasing_by omega

@[simp]
theorem bitSpread_zero : bitSpread 0 = 0 := by
  rw [bitSpread]; simp

theorem derivative2_eval_one_binPoly (n : ℕ) :
    (Polynomial.derivative (Polynomial.derivative (binPoly n))).eval 1 = (bitSpread n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hm : n / 2 < n := Nat.div_lt_self hn (by decide)
      have hne : n ≠ 0 := by omega
      have hpoly : binPoly n = Polynomial.C ((n % 2 : ℕ) : ℤ) + Polynomial.X * binPoly (n / 2) :=
        binPoly_step hn
      have hsp : bitSpread n = bitSpread (n / 2) + 2 * bitMoment (n / 2) := by
        rw [bitSpread]; simp [hne]
      rw [hpoly, hsp]
      simp only [map_add, Polynomial.derivative_C, zero_add, Polynomial.derivative_mul,
        Polynomial.derivative_X, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, derivative_eval_one_binPoly, ih (n / 2) hm]
      push_cast
      ring

private lemma eval_one_derivative2_mul (F G : Polynomial ℤ) :
    (Polynomial.derivative (Polynomial.derivative (F * G))).eval 1 =
      (Polynomial.derivative (Polynomial.derivative F)).eval 1 * G.eval 1 +
        2 * (Polynomial.derivative F).eval 1 * (Polynomial.derivative G).eval 1 +
        F.eval 1 * (Polynomial.derivative (Polynomial.derivative G)).eval 1 := by
  simp only [Polynomial.derivative_mul, map_add, Polynomial.eval_add, Polynomial.eval_mul]
  ring

private lemma eval_one_derivative2_X_add_one_pow (A : ℕ) :
    (Polynomial.derivative (Polynomial.derivative ((Polynomial.X + 1 : Polynomial ℤ) ^ A))).eval 1 =
      (A : ℤ) * ((A - 1 : ℕ) : ℤ) * (2 : ℤ) ^ (A - 2) := by
  have h1 : Polynomial.derivative ((Polynomial.X + 1 : Polynomial ℤ) ^ A) =
      Polynomial.C (A : ℤ) * (Polynomial.X + 1) ^ (A - 1) := by
    rw [Polynomial.derivative_pow]; simp
  have h2 : Polynomial.derivative ((Polynomial.X + 1 : Polynomial ℤ) ^ (A - 1)) =
      Polynomial.C ((A - 1 : ℕ) : ℤ) * (Polynomial.X + 1) ^ (A - 1 - 1) := by
    rw [Polynomial.derivative_pow]; simp
  rw [h1, Polynomial.derivative_C_mul, h2]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  have h : A - 1 - 1 = A - 2 := by omega
  rw [h]
  norm_num
  ring

private lemma eval_one_derivative2_X_pow (H : ℕ) :
    (Polynomial.derivative (Polynomial.derivative ((Polynomial.X : Polynomial ℤ) ^ H))).eval 1 =
      (H : ℤ) * ((H - 1 : ℕ) : ℤ) := by
  rw [Polynomial.derivative_X_pow, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
  simp

/-- **All-Word Second Hasse Derivative Bit-Spread Law (`mixed_word_bk_second_derivative_moment`):**
    applying the second formal derivative at `X = 1` to `mixed_word_bk_renormalization` couples the
    quadratic bit-position spread `bitSpread` (`= ∑ i (i - 1) b_i`) of `x 0` and `x H` with
    `bitMoment`, `popcount`, `(wordCPolyX1 H w)''(1)` and the carry spread
    `(mixedBkCarryPoly H w x)''(1) - 2 * (mixedBkCarryPoly H w x)'(1)`. -/
theorem mixed_word_bk_second_derivative_moment (H : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (h_step : ∀ t < H, IsCollatzStep (w t) (x t) (x (t + 1))) :
    (onesTotal H w : ℤ) * ((onesTotal H w - 1 : ℕ) : ℤ) * (2 : ℤ) ^ (onesTotal H w - 2) *
          (popcount (x 0) : ℤ) +
        2 * ((onesTotal H w : ℤ) * (2 : ℤ) ^ (onesTotal H w - 1)) * (bitMoment (x 0) : ℤ) +
        (2 : ℤ) ^ onesTotal H w * (bitSpread (x 0) : ℤ) +
        (Polynomial.derivative (Polynomial.derivative (wordCPolyX1 H w))).eval 1 -
        ((H : ℤ) * ((H - 1 : ℕ) : ℤ) * (popcount (x H) : ℤ) +
          2 * (H : ℤ) * (bitMoment (x H) : ℤ) + (bitSpread (x H) : ℤ)) =
      (Polynomial.derivative (Polynomial.derivative (mixedBkCarryPoly H w x))).eval 1 -
        2 * (Polynomial.derivative (mixedBkCarryPoly H w x)).eval 1 := by
  have hid := mixed_word_bk_renormalization H w x h_step
  have hder := congrArg
    (fun P : Polynomial ℤ => (Polynomial.derivative (Polynomial.derivative P)).eval 1) hid
  have hderL :
      (Polynomial.derivative ((Polynomial.X + 1 : Polynomial ℤ) ^ onesTotal H w)).eval 1 =
        (onesTotal H w : ℤ) * (2 : ℤ) ^ (onesTotal H w - 1) := by
    rw [Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_one, add_zero, mul_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    norm_num
  have hderX :
      (Polynomial.derivative ((Polynomial.X : Polynomial ℤ) ^ H)).eval 1 = (H : ℤ) := by
    rw [Polynomial.derivative_X_pow]
    simp
  have h2X0 : ((2 : Polynomial ℤ) - Polynomial.X).eval 1 = 1 := by
    simp
  have hval1 : ((Polynomial.X + 1 : Polynomial ℤ) ^ onesTotal H w).eval 1 =
      (2 : ℤ) ^ onesTotal H w := by
    simp
  have hvalX : ((Polynomial.X : Polynomial ℤ) ^ H).eval 1 = 1 := by simp
  simp only [map_sub, map_add, Polynomial.eval_sub, Polynomial.eval_add,
    eval_one_derivative2_mul, eval_one_derivative2_X_add_one_pow, eval_one_derivative2_X_pow,
    hderL, hderX, h2X0, hval1, hvalX, Polynomial.derivative_ofNat, Polynomial.derivative_X,
    Polynomial.derivative_one, map_zero, Polynomial.eval_zero, Polynomial.eval_one, eval_one_binPoly, derivative_eval_one_binPoly,
    derivative2_eval_one_binPoly] at hder
  linarith

/-- **All-Roots Complex Galois Cycle Equation (`complex_galois_cycle_root_eval`):** evaluating
    `closed_cycle_polynomial_eisenstein` at **any** complex root `ζ` of `(ζ + 1)^A = ζ^S`
    (`A := onesTotal S w`) eliminates `binPoly (x 0)` simultaneously across all Galois roots:
    `(2 - ζ) * C_loop(ζ) = wordCPolyX1(ζ)`. -/
theorem complex_galois_cycle_root_eval (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (hcyc : x S = x 0) (h_step : ∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1)))
    (ζ : ℂ) (hroot : (ζ + 1) ^ onesTotal S w = ζ ^ S) :
    (2 - ζ) * (mixedBkCarryPoly S w x).eval₂ (Int.castRingHom ℂ) ζ =
      (wordCPolyX1 S w).eval₂ (Int.castRingHom ℂ) ζ := by
  have hev := congrArg (Polynomial.eval₂ (Int.castRingHom ℂ) ζ)
    (closed_cycle_polynomial_eisenstein S w x hcyc h_step)
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one,
    Polynomial.eval₂_ofNat] at hev
  have hvan : (ζ + 1) ^ onesTotal S w - ζ ^ S = 0 := sub_eq_zero.mpr hroot
  rw [hvan, zero_mul, zero_add] at hev
  exact hev.symm

/-- **Second-moment & Galois non-vacuity above `2^27`:** at `x_mixed4 0 = 134,217,755 > 2^27` the
    second Hasse identity holds; and the closed trivial cycle `1 → 2 → 1` (`S = 2`, `A = 1`)
    satisfies the complex Galois equation at every root of `ζ + 1 = ζ^2`. -/
example :
    134217728 < x_mixed4 0 ∧
    ((onesTotal 4 w_mixed4 : ℤ) * ((onesTotal 4 w_mixed4 - 1 : ℕ) : ℤ) *
          (2 : ℤ) ^ (onesTotal 4 w_mixed4 - 2) * (popcount (x_mixed4 0) : ℤ) +
        2 * ((onesTotal 4 w_mixed4 : ℤ) * (2 : ℤ) ^ (onesTotal 4 w_mixed4 - 1)) *
          (bitMoment (x_mixed4 0) : ℤ) +
        (2 : ℤ) ^ onesTotal 4 w_mixed4 * (bitSpread (x_mixed4 0) : ℤ) +
        (Polynomial.derivative (Polynomial.derivative (wordCPolyX1 4 w_mixed4))).eval 1 -
        ((4 : ℤ) * ((4 - 1 : ℕ) : ℤ) * (popcount (x_mixed4 4) : ℤ) +
          2 * (4 : ℤ) * (bitMoment (x_mixed4 4) : ℤ) + (bitSpread (x_mixed4 4) : ℤ)) =
      (Polynomial.derivative (Polynomial.derivative (mixedBkCarryPoly 4 w_mixed4 x_mixed4))).eval 1 -
        2 * (Polynomial.derivative (mixedBkCarryPoly 4 w_mixed4 x_mixed4)).eval 1) := by
  have hstep : ∀ t < 4, IsCollatzStep (w_mixed4 t) (x_mixed4 t) (x_mixed4 (t + 1)) := by
    intro t ht
    interval_cases t <;> simp [IsCollatzStep, w_mixed4, x_mixed4] <;> decide
  exact ⟨by decide, by
    simpa using mixed_word_bk_second_derivative_moment 4 w_mixed4 x_mixed4 hstep⟩


open CollatzAnalytic.GaloisCycleHeightBounds in
/-- The accumulated Breuil–Kisin loop carry polynomial has non-negative coefficients. -/
theorem mixedBkCarryPoly_nonnegCoeff (H : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ) :
    NonnegCoeff (mixedBkCarryPoly H w x) := by
  unfold mixedBkCarryPoly weightedMixedCarryPolyX1
  refine NonnegCoeff.sum _ _ fun t _ => ?_
  split
  · refine ((NonnegCoeff.X.add NonnegCoeff.one).pow _ |>.mul (NonnegCoeff.X.pow _)).mul ?_
    unfold bkCarryPoly
    exact NonnegCoeff.add (fun k => bkAddCarry_coeff_nonneg _ _ k)
      (fun k => bkAddCarry_coeff_nonneg _ _ k)
  · exact NonnegCoeff.zero

/-- **Complex Galois Height Bound (`closed_cycle_galois_height_bound`):** at **every** complex root
    `ζ` of the cycle equation `(ζ + 1)^A = ζ^S` of an `S`-periodic trajectory, the word polynomial
    is archimedeanly dominated by `‖2 - ζ‖` times the weighted cumulative loop carries
    `C_loop(1) = (mixedBkCarryPoly S w x).eval 1` and the root height `max 1 ‖ζ‖ ^ deg C_loop`. -/
theorem closed_cycle_galois_height_bound (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (hcyc : x S = x 0) (h_step : ∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1)))
    (ζ : ℂ) (hroot : (ζ + 1) ^ onesTotal S w = ζ ^ S) :
    ‖(wordCPolyX1 S w).eval₂ (Int.castRingHom ℂ) ζ‖ ≤
      ‖2 - ζ‖ * ((((mixedBkCarryPoly S w x).eval 1 : ℤ) : ℝ) *
        max 1 ‖ζ‖ ^ (mixedBkCarryPoly S w x).natDegree) := by
  rw [← complex_galois_cycle_root_eval S w x hcyc h_step ζ hroot, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (CollatzAnalytic.GaloisCycleHeightBounds.nonneg_coeff_eval₂_norm_le _
      (mixedBkCarryPoly_nonnegCoeff S w x) ζ) (norm_nonneg _)

end
end CollatzSynthesis
