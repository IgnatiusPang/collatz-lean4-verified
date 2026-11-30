/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.MyhillPythagoreanSpread
import CollatzSynthesis.BooleanHenselPrefixBarrier

/-!
# Barrier `B-56`: Myhill Dissonance + Partial/Sub-Horizon `(B+2)`-Window Ghost Barrier

Proves that Myhill interval dissonance `Δ_k(w) ≥ 2` paired with partial-shift or sub-horizon
(`K ≤ B + 1`) local `2`-adic window checks fails to separate genuine `ℕ` cycles from `ℤ[1/6]`
rational ghosts above `2^27`:

1. **Universal `∀ S ≥ 4` sparse ghost family (`sparseGhostWord S`):**
   `onesTotal S = 2`, `3^2 < 2^S`, `D = 2^S - 9 ∤ 5 = wordC`, and Myhill width
   `spanWeight 2 0 - spanWeight 2 2 = 2 - 0 = 2`, yet EVERY shift `r ≥ 2` with `r + K ≤ S`
   has `localWindowVal K (shift_r (sparseGhostWord S)) = 0 < 2^(S - 2)`.
2. **Above-`2^27` Witness (`S = 28`, `D = 2^28 - 9 > 2^27`):**
   Even at shift `r = 0`, `localWindowVal 28 (sparseGhostWord 28) = 59652323 < 2^26` and
   `localWindowVal 27 (sparseGhostWord 28) < 2^26`.
-/

namespace CollatzSynthesis.MyhillWindowGhostBarrier

open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BiRadixWindowPincher
open CollatzAnalytic.MyhillPythagoreanSpread
open CollatzSynthesis.BooleanHenselPrefixBarrier

/-- Sparse 2-one periodic ghost word `[true, true, false, ..., false]` of period `S`. -/
def sparseGhostWord (S : ℕ) (k : ℕ) : Bool :=
  decide (k % S < 2)

theorem onesTotal_sparseGhostWord (S : ℕ) (hS : 4 ≤ S) :
    onesTotal S (sparseGhostWord S) = 2 := by
  have hsub : ∀ t, 2 ≤ t → t ≤ S → onesTotal t (sparseGhostWord S) = 2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      rw [show (2 : ℕ) = 0 + 1 + 1 by rfl, onesTotal_succ, onesTotal_succ]
      simp [onesTotal, sparseGhostWord, Nat.mod_eq_of_lt (by omega : 0 < S),
        Nat.mod_eq_of_lt (by omega : 1 < S)]
    | succ m hm ih =>
      intro hmS
      rw [onesTotal_succ, ih (by omega)]
      have hfalse : sparseGhostWord S m = false := by
        unfold sparseGhostWord
        rw [Nat.mod_eq_of_lt (by omega)]
        simp [show ¬ m < 2 by omega]
      simp [hfalse]
  exact hsub S (by omega) le_rfl

theorem wordC_sparseGhostWord (S : ℕ) (hS : 4 ≤ S) :
    wordC S (sparseGhostWord S) = 5 := by
  have hsub : ∀ t, 2 ≤ t → t ≤ S → wordC t (sparseGhostWord S) = 5 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      rw [show (2 : ℕ) = 0 + 1 + 1 by rfl, wordC_succ, wordC_succ]
      have h0 : sparseGhostWord S 0 = true := by
        unfold sparseGhostWord; rw [Nat.zero_mod]; decide
      have h1 : sparseGhostWord S 1 = true := by
        unfold sparseGhostWord; rw [Nat.mod_eq_of_lt (by omega)]; decide
      simp [wordC, h0, h1]
    | succ m hm ih =>
      intro hmS
      rw [wordC_succ, ih (by omega)]
      have hfalse : sparseGhostWord S m = false := by
        unfold sparseGhostWord
        rw [Nat.mod_eq_of_lt (by omega)]
        simp [show ¬ m < 2 by omega]
      simp [hfalse]
  exact hsub S (by omega) le_rfl

theorem localWindowVal_sparseGhostWord_zero (S r K : ℕ) (hr : 2 ≤ r) (hK : r + K ≤ S) :
    localWindowVal K (fun j => sparseGhostWord S (r + j)) = 0 := by
  have hall : ∀ j < K, sparseGhostWord S (r + j) = false := by
    intro j hj
    unfold sparseGhostWord
    rw [Nat.mod_eq_of_lt (by omega)]
    simp [show ¬ (r + j < 2) by omega]
  have hones : onesTotal K (fun j => sparseGhostWord S (r + j)) = 0 := by
    unfold onesTotal
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    rw [Finset.mem_range] at hj
    simp [hall j hj]
  have hwc : wordC K (fun j => sparseGhostWord S (r + j)) = 0 := by
    unfold wordC
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp [hall j hj]
  refine localWindowVal_unique K _ 0 (Nat.two_pow_pos K) ?_
  rw [hones, hwc]
  simp

/-- **Barrier `B-56` (`myhill_dissonance_partial_window_ghost_barrier`):**
Myhill dissonance `Δ_2 ≥ 2` paired with partial-shift or sub-horizon (`K ≤ B + 1`) local
`(B + 2)`-windows admits non-integer `ℤ[1/6]` ghosts for every `S ≥ 4` and explicitly above `2^27`
(`S = 28, D = 2^28 - 9 > 2^27`). -/
theorem myhill_dissonance_partial_window_ghost_barrier :
    (∀ S : ℕ, 4 ≤ S →
      onesTotal S (sparseGhostWord S) = 2 ∧
      3 ^ 2 < 2 ^ S ∧
      ¬ ((2 : ℤ) ^ S - 9) ∣ (wordC S (sparseGhostWord S) : ℤ) ∧
      spanWeight (sparseGhostWord S) 2 0 = 2 ∧
      spanWeight (sparseGhostWord S) 2 2 = 0 ∧
      ∀ r K : ℕ, 2 ≤ r → r + K ≤ S →
        localWindowVal K (fun j => sparseGhostWord S (r + j)) = 0 ∧
        localWindowVal K (fun j => sparseGhostWord S (r + j)) < 2 ^ (S - 2)) ∧
    ((2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - 9 ∧
      localWindowVal 28 (sparseGhostWord 28) = 59652323 ∧
      localWindowVal 28 (sparseGhostWord 28) < 2 ^ 26 ∧
      localWindowVal 27 (sparseGhostWord 28) < 2 ^ 26) := by
  refine ⟨?_, ?_⟩
  · intro S hS
    have ho := onesTotal_sparseGhostWord S hS
    have hc := wordC_sparseGhostWord S hS
    have hpow : 3 ^ 2 < 2 ^ S := by
      have h4 : (2 : ℕ) ^ 4 ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS
      omega
    have hndvd : ¬ ((2 : ℤ) ^ S - 9) ∣ (wordC S (sparseGhostWord S) : ℤ) := by
      rw [hc]
      have h16 : (16 : ℤ) ≤ (2 : ℤ) ^ S := by
        simpa using (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hS :
          ((2 ^ 4 : ℕ) : ℤ) ≤ ((2 ^ S : ℕ) : ℤ))
      intro hdvd
      have hle := Int.le_of_dvd (by norm_num) hdvd
      norm_num at hle
      linarith
    have hsw0 : spanWeight (sparseGhostWord S) 2 0 = 2 := by
      unfold spanWeight
      rw [show (2 : ℕ) = 0 + 1 + 1 by rfl, onesTotal_succ, onesTotal_succ]
      have h0 : sparseGhostWord S (0 + 0) = true := by
        unfold sparseGhostWord; rw [Nat.zero_mod]; decide
      have h1 : sparseGhostWord S (0 + 1) = true := by
        unfold sparseGhostWord; rw [Nat.mod_eq_of_lt (by omega)]; decide
      simp [onesTotal, h0, h1]
    have hsw2 : spanWeight (sparseGhostWord S) 2 2 = 0 := by
      unfold spanWeight
      rw [show (2 : ℕ) = 0 + 1 + 1 by rfl, onesTotal_succ, onesTotal_succ]
      have ha : sparseGhostWord S (2 + 0) = false := by
        unfold sparseGhostWord; rw [Nat.mod_eq_of_lt (by omega)]; decide
      have hb : sparseGhostWord S (2 + 1) = false := by
        unfold sparseGhostWord; rw [Nat.mod_eq_of_lt (by omega)]; decide
      simp [onesTotal, ha, hb]
    refine ⟨ho, hpow, hndvd, hsw0, hsw2, ?_⟩
    intro r K hr hK
    have hz := localWindowVal_sparseGhostWord_zero S r K hr hK
    exact ⟨hz, by rw [hz]; exact Nat.two_pow_pos (S - 2)⟩
  · have ho28 : onesTotal 28 (sparseGhostWord 28) = 2 := onesTotal_sparseGhostWord 28 (by decide)
    have hc28 : wordC 28 (sparseGhostWord 28) = 5 := wordC_sparseGhostWord 28 (by decide)
    have ho27 : onesTotal 27 (sparseGhostWord 28) = 2 := by
      have h27 : ∀ t, 2 ≤ t → t ≤ 27 → onesTotal t (sparseGhostWord 28) = 2 := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base =>
          rw [show (2 : ℕ) = 0 + 1 + 1 by rfl, onesTotal_succ, onesTotal_succ]
          decide
        | succ m hm ih =>
          intro hm27
          rw [onesTotal_succ, ih (by omega)]
          have hf : sparseGhostWord 28 m = false := by
            unfold sparseGhostWord
            rw [Nat.mod_eq_of_lt (by omega)]
            simp [show ¬ m < 2 by omega]
          simp [hf]
      exact h27 27 (by decide) le_rfl
    have hc27 : wordC 27 (sparseGhostWord 28) = 5 := by
      have h27 : ∀ t, 2 ≤ t → t ≤ 27 → wordC t (sparseGhostWord 28) = 5 := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base =>
          rw [show (2 : ℕ) = 0 + 1 + 1 by rfl, wordC_succ, wordC_succ]
          decide
        | succ m hm ih =>
          intro hm27
          rw [wordC_succ, ih (by omega)]
          have hf : sparseGhostWord 28 m = false := by
            unfold sparseGhostWord
            rw [Nat.mod_eq_of_lt (by omega)]
            simp [show ¬ m < 2 by omega]
          simp [hf]
      exact h27 27 (by decide) le_rfl
    have hl28 : localWindowVal 28 (sparseGhostWord 28) = 59652323 := by
      refine localWindowVal_unique 28 (sparseGhostWord 28) 59652323 (by decide) ?_
      rw [ho28, hc28]
      decide
    have hl27 : localWindowVal 27 (sparseGhostWord 28) = 59652323 := by
      refine localWindowVal_unique 27 (sparseGhostWord 28) 59652323 (by decide) ?_
      rw [ho27, hc27]
      decide
    exact ⟨by norm_num, hl28, by rw [hl28]; decide, by rw [hl27]; decide⟩

/-- Non-vacuity (`> 2^27`) + 5-foil check: `ghostWord28` (`2^27 < 2^28 - 9`) passes 9/28 shifts
at `K = 28` (including `r = 0`: `59652323 < 2^26`) yet fails `r = 1` (`223696213 ≥ 2^26`). -/
example :
    ((2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - 9) ∧
    localWindowVal 28 (sparseGhostWord 28) < 2 ^ 26 ∧
    2 ^ 26 ≤ localWindowVal 28 (fun j => sparseGhostWord 28 (1 + j)) ∧
    localWindowVal 3 (fun k => decide (k % 3 < 2)) = 3 ∧
    ((2 : ℤ) ^ 10 - 5 ^ 3 = 899 ∧ (2 : ℤ) ^ 8 - 3 ^ 5 = 13) := by
  have h0 := myhill_dissonance_partial_window_ghost_barrier.2.2.2.1
  have ho_s1 : onesTotal 28 (fun j => sparseGhostWord 28 (1 + j)) = 2 := by
    have h1 : ∀ t, 1 ≤ t → t ≤ 27 → onesTotal t (fun j => sparseGhostWord 28 (1 + j)) = 1 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        rw [show (1 : ℕ) = 0 + 1 by rfl, onesTotal_succ]
        decide
      | succ m hm ih =>
        intro hm27
        rw [onesTotal_succ, ih (by omega)]
        have hf : sparseGhostWord 28 (1 + m) = false := by
          unfold sparseGhostWord
          rw [Nat.mod_eq_of_lt (by omega)]
          simp [show ¬ (1 + m < 2) by omega]
        simp [hf]
    rw [show (28 : ℕ) = 27 + 1 by rfl, onesTotal_succ, h1 27 (by decide) le_rfl]
    have ht27 : sparseGhostWord 28 (1 + 27) = true := by decide
    simp [ht27]
  have hc_s1 : wordC 28 (fun j => sparseGhostWord 28 (1 + j)) = 134217731 := by
    have h1 : ∀ t, 1 ≤ t → t ≤ 27 → wordC t (fun j => sparseGhostWord 28 (1 + j)) = 1 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        rw [show (1 : ℕ) = 0 + 1 by rfl, wordC_succ]
        decide
      | succ m hm ih =>
        intro hm27
        rw [wordC_succ, ih (by omega)]
        have hf : sparseGhostWord 28 (1 + m) = false := by
          unfold sparseGhostWord
          rw [Nat.mod_eq_of_lt (by omega)]
          simp [show ¬ (1 + m < 2) by omega]
        simp [hf]
    rw [show (28 : ℕ) = 27 + 1 by rfl, wordC_succ, h1 27 (by decide) le_rfl]
    have ht27 : sparseGhostWord 28 (1 + 27) = true := by decide
    simp [ht27]
  have hl_s1 : localWindowVal 28 (fun j => sparseGhostWord 28 (1 + j)) = 223696213 := by
    refine localWindowVal_unique 28 _ 223696213 (by decide) ?_
    rw [ho_s1, hc_s1]
    decide
  refine ⟨by norm_num, h0, by rw [hl_s1]; decide, by decide, by norm_num⟩

end CollatzSynthesis.MyhillWindowGhostBarrier

#print axioms CollatzSynthesis.MyhillWindowGhostBarrier.onesTotal_sparseGhostWord
#print axioms CollatzSynthesis.MyhillWindowGhostBarrier.wordC_sparseGhostWord
#print axioms CollatzSynthesis.MyhillWindowGhostBarrier.localWindowVal_sparseGhostWord_zero
#print axioms CollatzSynthesis.MyhillWindowGhostBarrier.myhill_dissonance_partial_window_ghost_barrier
