/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.BooleanHenselPrefixBarrier
import CollatzSynthesis.PolyConePositivityBarrier

/-!
# Phase 79 Track 3 + Counter-Strategy #4 + Barrier `B-52`: `RungeMiddleDesertClamp`

1. **Side A1 — Disjoint Middle-Desert Support (`cycle_min_middle_desert_disjoint_support`):**
   On every `S`-periodic positive Collatz cycle with `x_min < 2 ^ L`, `((X + 1)^A * binPoly x_min)`
   is supported strictly below degree `A + L`, while `X^S * binPoly x_min` is supported on
   `[S, S + L)`, leaving a zero middle-desert coefficient zone `[A + L, S - 1]`. Unconditionally
   for `S ≥ 897` (`L = S - A`), `(X + 1)^A * binPoly x_min` is supported strictly below `S`.
2. **Side A2 — Exact Runge Middle-Desert Carry Coefficient Formula (`runge_middle_desert_coeff_formula`):**
   Whenever `((X + 1)^A - X^S) * B + M * W = (2 - X) * C` with `B` supported below `L`, `m < S`,
   and `A + L ≤ m + 1`, `2^(m + 1) * C.coeff m = 3^A * B(2) + M * lowEvalTwo (m + 1) W`.
3. **Side A3 — Counter-Strategy #4 (`X = 1` Kummer Carry Sum Non-Telescoping):**
   `kummer_eval_one_carry_sum_identity`: evaluating at `X = 1` yields
   `C.eval 1 = (2^A - 1) * B.eval 1 + M * W.eval 1`, and for `M = 1, B = binPoly x_min` gives
   `C.eval 1 = (2^A - 1) * popcount x_min + (wordCPolyX1 S w).eval 1`, clamping `popcount x_min ≤ S - A`
   for `S ≥ 897` (`cycle_min_kummer_carry_sum_bound`).
4. **Barrier `B-52` (`runge_middle_desert_ghost_telescoping_barrier`):**
   - Universally over all words `w` and `m < S`, `2^(m + 1)` divides
     `3^A * wordC S w + (2^S - 3^A) * lowEvalTwo (m + 1) (wordCPolyX1 S w)`.
   - Explicitly above `2^27`, `ghostWord28` (`D = 2^28 - 9 > 2^27`, `D ∤ 5`) satisfies the
     polynomial carry identity with Boolean `B = 1 + X^2`, `M = 2^28 - 9`, `∀ i, 0 ≤ C.coeff i`,
     zero middle-desert block `[5, 27]`, and `C.coeff 27 = 5`.
-/

namespace CollatzSynthesis.RungeMiddleDesertClamp

open Polynomial CollatzLean CollatzSynthesis
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.EffectiveMultiTermSUnit
open CollatzAnalytic.GaloisResultantDivisibility
open CollatzAnalytic.HigherOrderHornerSyzygyBarrier
open CollatzAnalytic.BooleanStepanovCycleClamp
open CollatzSynthesis.BooleanHenselPrefixBarrier

/-! ## 1. Side A: Disjoint Support, Runge Coefficient Formula & `X = 1` Kummer Carry Sum -/

private theorem coeff_mul_eq_zero_of_lt_ge {P Q : ℤ[X]} {dP dQ : ℕ}
    (hP : ∀ i > dP, P.coeff i = 0) (hQ : ∀ i ≥ dQ, Q.coeff i = 0) :
    ∀ i ≥ dP + dQ, (P * Q).coeff i = 0 := by
  intro i hi
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hadd := Finset.mem_antidiagonal.mp hx
  by_cases hx1 : dP < x.1
  · rw [hP x.1 hx1, zero_mul]
  · have hx2 : dQ ≤ x.2 := by omega
    rw [hQ x.2 hx2, mul_zero]

private theorem coeff_X_add_one_pow_gt_zero (A : ℕ) :
    ∀ i > A, ((X + 1 : ℤ[X]) ^ A).coeff i = 0 := by
  intro i hi
  have hX1 : (X + 1 : ℤ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  have hd : ((X + 1 : ℤ[X]) ^ A).natDegree ≤ A :=
    (natDegree_pow_le).trans (by nlinarith)
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hi)

theorem lowEvalTwo_eq_eval_of_support {N : ℕ} {P : ℤ[X]} (hP : ∀ i ≥ N, P.coeff i = 0) :
    lowEvalTwo N P = P.eval 2 := by
  let M := max N (P.natDegree + 1)
  have hN_le : N ≤ M := le_max_left _ _
  have hdeg : P.natDegree < M := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hM : lowEvalTwo M P = P.eval 2 := lowEvalTwo_eq_eval hdeg
  rw [← hM]
  unfold lowEvalTwo
  rw [← Finset.sum_sdiff (Finset.range_mono hN_le)]
  have hzero : ∑ j ∈ Finset.range M \ Finset.range N, P.coeff j * 2 ^ j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rcases Finset.mem_sdiff.mp hj with ⟨_, hjN⟩
    rw [Finset.mem_range] at hjN
    exact mul_eq_zero_of_left (hP j (by omega)) _
  rw [hzero, zero_add]

/-- **Side A1 (`cycle_min_middle_desert_disjoint_support`):**
for any `A S L : ℕ` and polynomial `B` supported strictly below `L` (`∀ i ≥ L, B.coeff i = 0`),
`(X + 1)^A * B` vanishes at all `i ≥ A + L` while `X^S * B` vanishes at all `i < S`; hence
`((X + 1)^A - X^S) * B` vanishes identically on the middle desert `[A + L, S - 1]`. In particular,
on every `S`-periodic positive Collatz cycle with `S ≥ 897`, `(X + 1)^A * binPoly x_min` vanishes
from degree `S` onward (`disjoint` from `X^S * binPoly x_min`). -/
theorem cycle_min_middle_desert_disjoint_support :
    (∀ (A S L : ℕ) (B : ℤ[X]), (∀ i ≥ L, B.coeff i = 0) →
      (∀ i ≥ A + L, ((X + 1 : ℤ[X]) ^ A * B).coeff i = 0) ∧
      (∀ i < S, ((X ^ S : ℤ[X]) * B).coeff i = 0) ∧
      (∀ m, A + L ≤ m → m < S → (((X + 1 : ℤ[X]) ^ A - X ^ S) * B).coeff m = 0)) ∧
    (∀ {S : ℕ}, 897 ≤ S → ∀ (w : ℕ → Bool) (x : ℕ → ℕ) (x_min : ℕ),
      (∀ k, x (k + S) = x k) → (∀ k, x_min ≤ x k) → 1 ≤ x_min →
      (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) → 3 ^ onesTotal S w < 2 ^ S →
      ∀ i ≥ S, ((X + 1 : ℤ[X]) ^ onesTotal S w * binPoly x_min).coeff i = 0) := by
  refine ⟨?_, ?_⟩
  · intro A S L B hB
    have hleft : ∀ i ≥ A + L, ((X + 1 : ℤ[X]) ^ A * B).coeff i = 0 :=
      coeff_mul_eq_zero_of_lt_ge (coeff_X_add_one_pow_gt_zero A) hB
    have hright : ∀ i < S, ((X ^ S : ℤ[X]) * B).coeff i = 0 := fun i hi => by
      rw [coeff_X_pow_mul']
      simp [show ¬ S ≤ i by omega]
    have hmid : ∀ m, A + L ≤ m → m < S → (((X + 1 : ℤ[X]) ^ A - X ^ S) * B).coeff m = 0 :=
      fun m hm1 hm2 => by
        rw [sub_mul, coeff_sub, hleft m hm1, hright m hm2, sub_zero]
    exact ⟨hleft, hright, hmid⟩
  · intro S hS w x x_min hx_per hmin hmin_pos hstep hratio i hi
    have hlt := cycle_min_lt_two_pow_sub_ones_of_ge_897 hS w x x_min hx_per hmin hmin_pos hstep hratio
    have hsup := binPoly_coeff_eq_zero_of_lt_two_pow hlt
    have hle : onesTotal S w ≤ S := by
      have h23 : 2 ^ onesTotal S w ≤ 3 ^ onesTotal S w := Nat.pow_le_pow_left (by decide) _
      exact ((Nat.pow_lt_pow_iff_right (by decide)).mp (lt_of_le_of_lt h23 hratio)).le
    refine coeff_mul_eq_zero_of_lt_ge (coeff_X_add_one_pow_gt_zero (onesTotal S w)) hsup i ?_
    omega

/-- **Side A2 (`runge_middle_desert_coeff_formula`):**
inside the middle desert `A + L ≤ m + 1` with `m < S`, any solution to
`((X + 1)^A - X^S) * B + M * W = (2 - X) * C` with `B` supported below `L` obeys
`2^(m + 1) * C.coeff m = 3^A * B.eval 2 + M * lowEvalTwo (m + 1) W`. -/
theorem runge_middle_desert_coeff_formula (A S L M m : ℕ) (B W C : ℤ[X])
    (hB : ∀ i ≥ L, B.coeff i = 0) (hm_lo : A + L ≤ m + 1) (hm_hi : m < S)
    (h : ((X + 1 : ℤ[X]) ^ A - X ^ S) * B + Polynomial.C (M : ℤ) * W = (2 - X) * C) :
    (2 : ℤ) ^ (m + 1) * C.coeff m = (3 : ℤ) ^ A * B.eval 2 + (M : ℤ) * lowEvalTwo (m + 1) W := by
  have hlow := two_pow_mul_coeff_eq_lowEvalTwo _ C h m
  rw [lowEvalTwo_add, lowEvalTwo_C_mul] at hlow
  have hFB_sub : lowEvalTwo (m + 1) (((X + 1 : ℤ[X]) ^ A - X ^ S) * B) =
      lowEvalTwo (m + 1) ((X + 1 : ℤ[X]) ^ A * B) -
        lowEvalTwo (m + 1) ((X ^ S : ℤ[X]) * B) := by
    unfold lowEvalTwo
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [sub_mul, coeff_sub]; ring
  have hright_zero : lowEvalTwo (m + 1) ((X ^ S : ℤ[X]) * B) = 0 := by
    unfold lowEvalTwo
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_lt : j < S := by have := Finset.mem_range.mp hj; omega
    rw [coeff_X_pow_mul']
    simp [show ¬ S ≤ j by omega]
  have hleft_eq : lowEvalTwo (m + 1) ((X + 1 : ℤ[X]) ^ A * B) = (3 : ℤ) ^ A * B.eval 2 := by
    have hsup := (cycle_min_middle_desert_disjoint_support.1 A S L B hB).1
    have hsup' : ∀ i ≥ m + 1, ((X + 1 : ℤ[X]) ^ A * B).coeff i = 0 :=
      fun i hi => hsup i (by omega)
    rw [lowEvalTwo_eq_eval_of_support hsup', eval_mul, eval_pow, eval_add, eval_X, eval_one]
    norm_num
  rw [hFB_sub, hleft_eq, hright_zero, sub_zero] at hlow
  exact hlow

/-- **Counter-Strategy #4 (`kummer_eval_one_carry_sum_identity`):**
evaluating at `X = 1` does not telescope `(2 - X) * C` (`2 - 1 = 1`), giving the exact total
carry sum identity `C.eval 1 = (2^A - 1) * B.eval 1 + M * W.eval 1`. -/
theorem kummer_eval_one_carry_sum_identity (A S M : ℕ) (B W C : ℤ[X])
    (h : ((X + 1 : ℤ[X]) ^ A - X ^ S) * B + Polynomial.C (M : ℤ) * W = (2 - X) * C) :
    C.eval 1 = ((2 : ℤ) ^ A - 1) * B.eval 1 + (M : ℤ) * W.eval 1 := by
  have he := congrArg (eval 1) h
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C, eval_ofNat] at he
  have h21 : (1 : ℤ) + 1 = 2 := by norm_num
  have h1p : (1 : ℤ) ^ S = 1 := one_pow S
  rw [h21, h1p] at he
  linarith

/-- Specialization of the `X = 1` Kummer carry sum to `M = 1, B = binPoly x_min, W = wordCPolyX1`
on an `S ≥ 897` cycle minimum (`popcount x_min ≤ S - A`). -/
theorem cycle_min_kummer_carry_sum_bound {S : ℕ} (hS : 897 ≤ S)
    (w : ℕ → Bool) (x : ℕ → ℕ) (x_min : ℕ) (C : ℤ[X])
    (hx_per : ∀ k, x (k + S) = x k) (hmin : ∀ k, x_min ≤ x k) (hmin_pos : 1 ≤ x_min)
    (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) (hratio : 3 ^ onesTotal S w < 2 ^ S)
    (h : ((X + 1 : ℤ[X]) ^ onesTotal S w - X ^ S) * binPoly x_min + wordCPolyX1 S w =
      (2 - X) * C) :
    C.eval 1 = ((2 : ℤ) ^ onesTotal S w - 1) * (popcount x_min : ℤ) + (wordCPolyX1 S w).eval 1 ∧
      popcount x_min ≤ S - onesTotal S w := by
  have hlt := cycle_min_lt_two_pow_sub_ones_of_ge_897 hS w x x_min hx_per hmin hmin_pos hstep hratio
  have hC1 := kummer_eval_one_carry_sum_identity (onesTotal S w) S 1 (binPoly x_min)
    (wordCPolyX1 S w) C (by simpa using h)
  rw [eval_one_binPoly] at hC1
  exact ⟨by simpa using hC1, popcount_le_of_lt_two_pow hlt⟩

/-! ## 2. Side B: Barrier `B-52` (`runge_middle_desert_ghost_telescoping_barrier`) -/

private theorem two_pow_dvd_eval_sub_lowEvalTwo (K : ℕ) (W : ℤ[X]) :
    ((2 : ℤ) ^ K) ∣ (W.eval 2 - lowEvalTwo K W) := by
  let N := max K (W.natDegree + 1)
  have hKN : K ≤ N := le_max_left _ _
  have hdeg : W.natDegree < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  rw [← lowEvalTwo_eq_eval hdeg]
  unfold lowEvalTwo
  rw [← Finset.sum_sdiff (Finset.range_mono hKN), add_sub_cancel_right]
  refine Finset.dvd_sum fun j hj => ?_
  rcases Finset.mem_sdiff.mp hj with ⟨_, hjK⟩
  rw [Finset.mem_range] at hjK
  have hKj : K ≤ j := by omega
  exact dvd_mul_of_dvd_right (pow_dvd_pow (2 : ℤ) hKj) _

private theorem wordCPolyX1_ghost28 :
    wordCPolyX1 28 ghostWord28 = 2 * X + 1 := by
  have hstep0 : ∀ k, 2 ≤ k → k < 28 → ghostWord28 k = false := fun k hk1 hk2 => by
    unfold ghostWord28
    simp [Nat.mod_eq_of_lt hk2, show k ≠ 0 by omega, show k ≠ 1 by omega]
  have hrec : ∀ n, 2 ≤ n → n ≤ 28 → wordCPolyX1 n ghostWord28 = wordCPolyX1 2 ghostWord28 := by
    intro n hn1
    induction n, hn1 using Nat.le_induction with
    | base => intro _; rfl
    | succ n hn ih =>
      intro hn2
      rw [wordCPolyX1_succ, hstep0 n hn (by omega)]
      simp [ih (by omega)]
  rw [hrec 28 (by decide) (le_refl 28)]
  change wordCPolyX1 (0 + 1 + 1) ghostWord28 = 2 * X + 1
  rw [wordCPolyX1_succ, wordCPolyX1_succ]
  simp [wordCPolyX1, ghostWord28]
  ring

/-- **Barrier `B-52` (`runge_middle_desert_ghost_telescoping_barrier`):**
1. **Universal `2^(m + 1)` Telescoping:** for EVERY parity word `w`, EVERY `S`, and EVERY `m < S`,
   `2^(m + 1)` unconditionally divides `3^A * wordC S w + (2^S - 3^A) * lowEvalTwo (m + 1) (wordCPolyX1 S w)`,
   so local Runge divisibility across the middle desert cannot distinguish integer cycles from
   `ℤ[1/6]` ghosts;
2. **Above-`2^27` Boolean Ghost Witness:** `ghostWord28` (`S = 28, A = 2, D = 2^28 - 9 > 2^27`,
   `wordC = 5`, `D ∤ 5`) satisfies the exact carry identity with Boolean `B = 1 + X^2`, `M = D`,
   `∀ i, 0 ≤ C.coeff i`, middle-desert zeros `[5, 27]`, and `C.coeff 27 = 5`. -/
theorem runge_middle_desert_ghost_telescoping_barrier :
    (∀ (S m : ℕ) (w : ℕ → Bool), m < S →
      ((2 : ℤ) ^ (m + 1)) ∣ ((3 : ℤ) ^ onesTotal S w * (wordC S w : ℤ) +
        ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * lowEvalTwo (m + 1) (wordCPolyX1 S w))) ∧
    ((2 : ℤ) ^ 27 < D_of 28 ghostWord28 ∧
      ¬ D_of 28 ghostWord28 ∣ (wordC 28 ghostWord28 : ℤ) ∧
      ∃ C : ℤ[X], (∀ i, 0 ≤ C.coeff i) ∧
        (∀ m, 5 ≤ m → m < 28 →
          (((X + 1 : ℤ[X]) ^ onesTotal 28 ghostWord28 - X ^ 28) * (1 + X ^ 2)).coeff m = 0) ∧
        C.coeff 27 = 5 ∧
        ((X + 1 : ℤ[X]) ^ onesTotal 28 ghostWord28 - X ^ 28) * (1 + X ^ 2) +
          Polynomial.C (2 ^ 28 - 9 : ℤ) * wordCPolyX1 28 ghostWord28 = (2 - X) * C) := by
  refine ⟨?_, ?_⟩
  · intro S m w hm
    set W := wordCPolyX1 S w
    set A := onesTotal S w
    have hW2 : (wordC S w : ℤ) = W.eval 2 := (eval_two_wordCPolyX1 S w).symm
    have hid : (3 : ℤ) ^ A * (wordC S w : ℤ) + ((2 : ℤ) ^ S - (3 : ℤ) ^ A) * lowEvalTwo (m + 1) W =
        (3 : ℤ) ^ A * (W.eval 2 - lowEvalTwo (m + 1) W) + (2 : ℤ) ^ S * lowEvalTwo (m + 1) W := by
      rw [hW2]
      ring
    rw [hid]
    refine dvd_add (dvd_mul_of_dvd_right (two_pow_dvd_eval_sub_lowEvalTwo (m + 1) W) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) hm) _)
  · have hA28 : onesTotal 28 ghostWord28 = 2 := by decide
    have hC28 : wordC 28 ghostWord28 = 5 := by decide
    have hD28 : D_of 28 ghostWord28 = 2 ^ 28 - 9 := by
      unfold D_of; rw [hA28]; norm_num
    have hB_sup : ∀ i ≥ 3, (1 + X ^ 2 : ℤ[X]).coeff i = 0 := fun i hi => by
      rw [coeff_add, coeff_one, coeff_X_pow]
      split_ifs <;> omega
    have hB_nn : ∀ i, 0 ≤ (1 + X ^ 2 : ℤ[X]).coeff i := fun i => by
      rw [coeff_add, coeff_one, coeff_X_pow]
      split_ifs <;> norm_num
    have hM_cast : ((2 ^ 28 - 9 : ℕ) : ℤ) = (2 ^ 28 - 9 : ℤ) := by norm_num
    have hM_eval : ((2 ^ 28 - 9 : ℕ) : ℤ) * (wordC 28 ghostWord28 : ℤ) =
        ((2 : ℤ) ^ 28 - 3 ^ onesTotal 28 ghostWord28) * (1 + X ^ 2 : ℤ[X]).eval 2 := by
      rw [hA28, hC28, eval_add, eval_one, eval_pow, eval_X]
      norm_num
    obtain ⟨C, hC_nn, hCid⟩ := poly_cone_carry_nonneg 28 ghostWord28
      (by rw [hA28]; norm_num) (2 ^ 28 - 9) (1 + X ^ 2) hB_nn hM_eval
    rw [hM_cast] at hCid
    have hcoeff27 : C.coeff 27 = 5 := by
      have hrunge := runge_middle_desert_coeff_formula 2 28 3 (2 ^ 28 - 9) 27
        (1 + X ^ 2) (wordCPolyX1 28 ghostWord28) C hB_sup (by omega) (by omega)
        (by rw [hM_cast, ← hA28]; exact hCid)
      have hW_low : lowEvalTwo 28 (wordCPolyX1 28 ghostWord28) = 5 := by
        rw [wordCPolyX1_ghost28, lowEvalTwo_eq_eval_of_support (fun i hi => by
          rw [coeff_add, coeff_one]
          have h2X : (2 * X : ℤ[X]) = Polynomial.C 2 * X := rfl
          rw [h2X, coeff_C_mul_X]
          split_ifs <;> omega), eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
        norm_num
      have hB2 : (1 + X ^ 2 : ℤ[X]).eval 2 = 5 := by
        rw [eval_add, eval_one, eval_pow, eval_X]
        norm_num
      rw [hW_low, hB2, hM_cast] at hrunge
      change (2 : ℤ) ^ 28 * C.coeff 27 = 3 ^ 2 * 5 + (2 ^ 28 - 9) * 5 at hrunge
      have hmul28 : (2 : ℤ) ^ 28 * C.coeff 27 = (2 : ℤ) ^ 28 * 5 := by linarith
      exact mul_left_cancel₀ (by norm_num) hmul28
    have hmid : ∀ m, 5 ≤ m → m < 28 →
        (((X + 1 : ℤ[X]) ^ onesTotal 28 ghostWord28 - X ^ 28) * (1 + X ^ 2)).coeff m = 0 := by
      rw [hA28]
      exact (cycle_min_middle_desert_disjoint_support.1 2 28 3 (1 + X ^ 2) hB_sup).2.2
    refine ⟨by rw [hD28]; norm_num, by rw [hD28, hC28]; norm_num, C, hC_nn, hmid, hcoeff27, hCid⟩

/-- Non-vacuity (`> 2^27`): exercises the `X = 1` Kummer carry sum on `ghostWord28`
(`C.eval 1 = 805306347 = 3 * 2 + (2^28 - 9) * 3`), alongside trivial cycle `1 → 2 → 1` (`C.eval 1 = 2`). -/
example :
    ∃ C28 : ℤ[X],
      ((X + 1 : ℤ[X]) ^ 2 - X ^ 28) * (1 + X ^ 2) +
        Polynomial.C (2 ^ 28 - 9 : ℤ) * wordCPolyX1 28 ghostWord28 = (2 - X) * C28 ∧
      C28.eval 1 = 805306347 ∧
      ((2 : ℤ) ^ 1 - 1) * (popcount 1 : ℤ) +
        (wordCPolyX1 2 (fun k => decide (k % 2 = 0))).eval 1 = 2 := by
  obtain ⟨_, _, C28, _, _, _, hCid⟩ := runge_middle_desert_ghost_telescoping_barrier.2
  have hA28 : onesTotal 28 ghostWord28 = 2 := by decide
  rw [hA28] at hCid
  have hM_cast : ((2 ^ 28 - 9 : ℕ) : ℤ) = (2 ^ 28 - 9 : ℤ) := by norm_num
  have hC1 := kummer_eval_one_carry_sum_identity 2 28 (2 ^ 28 - 9) (1 + X ^ 2)
    (wordCPolyX1 28 ghostWord28) C28 (by rw [hM_cast]; exact hCid)
  have hW28_1 : (wordCPolyX1 28 ghostWord28).eval 1 = 3 := by
    rw [wordCPolyX1_ghost28, eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
    norm_num
  have hB1 : (1 + X ^ 2 : ℤ[X]).eval 1 = 2 := by norm_num
  have hWtriv_1 : (wordCPolyX1 2 (fun k => decide (k % 2 = 0))).eval 1 = 1 := by
    change (wordCPolyX1 (0 + 1 + 1) (fun k => decide (k % 2 = 0))).eval 1 = 1
    rw [wordCPolyX1_succ, wordCPolyX1_succ]
    simp [wordCPolyX1]
  have hpop1 : popcount 1 = 1 := by decide
  refine ⟨C28, hCid, ?_, ?_⟩
  · rw [hB1, hW28_1, hM_cast] at hC1
    norm_num at hC1 ⊢
    exact hC1
  · rw [hpop1, hWtriv_1]
    norm_num

end CollatzSynthesis.RungeMiddleDesertClamp

#print axioms CollatzSynthesis.RungeMiddleDesertClamp.cycle_min_middle_desert_disjoint_support
#print axioms CollatzSynthesis.RungeMiddleDesertClamp.runge_middle_desert_coeff_formula
#print axioms CollatzSynthesis.RungeMiddleDesertClamp.kummer_eval_one_carry_sum_identity
#print axioms CollatzSynthesis.RungeMiddleDesertClamp.cycle_min_kummer_carry_sum_bound
#print axioms CollatzSynthesis.RungeMiddleDesertClamp.runge_middle_desert_ghost_telescoping_barrier
