/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.Stage1BreuilKisin
import CollatzAnalytic.BiRadixWindowPincher
import CollatzAnalytic.HigherOrderHornerSyzygyBarrier

/-!
# Barrier `B-51`: Boolean Hensel Sub-Horizon Indistinguishability (`BooleanHenselPrefixBarrier`)

Formalizes why tightening the `ℤ[X]` relaxation (`B-35`) to strict Boolean digits `{0, 1}` with
width `L ≤ S` and finite-horizon parity/moduli agreement still **cannot** separate genuine `ℕ`
cycles from `ℤ[1/6]` ghosts at any single vertex:

1. **Universal Single-Vertex Boolean Hensel Camouflage (`boolean_hensel_subhorizon_indistinguishability_barrier`):**
   For every `S ≥ 1`, every `S`-periodic word `w` with `3^A < 2^S`, and every prefix horizon
   `L ≤ S`, `u := henselMulEqTwoPow L (2^S - 3^A) (wordC S w) < 2^L` satisfies:
   - `binPoly u` has strict `{0, 1}` coefficients supported below `L`,
   - `2^L ∣ ((2^S - 3^A) * (binPoly u).eval 2 - wordC S w)`, AND
   - `(iterShortcut k u) % 2 = if w k then 1 else 0` for all `k < L`.
2. **Above-`2^27` Ghost Witness (`ghostWord28`, `S = 28, A = 2, D = 2^28 - 9 > 2^27, wordC = 5`):**
   Even at full word horizon `L = S = 28` (`u = 59652323 < 2^28`), `ghostWord28` mimics an
   exact `28`-bit Boolean integer cycle prefix even though `D ∤ 5`.
3. **Proved Live Escape (`BiRadixWindowPincher.lean`):**
   Coupling all cyclic shifts (`all_shift_local_window_iff_integer_cycle`, `B = 1` kills
   `ghostWord28` at shift `0` with `3 ≥ 2`, and `B = 12` kills `B-40`'s `(65, 41)` ghost on
   `48/65` shifts), or pinning `2`-adic head against `3`-adic tail (`biradix_head_tail_pincher_eq`,
   `0 ≠ 8` on rotated `ghostWord28` and `3067 ≠ 2548` on `(65, 41)`).
-/

namespace CollatzSynthesis.BooleanHenselPrefixBarrier

open Polynomial CollatzLean CollatzSynthesis
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CyclotomicWordCDivisibility
open CollatzAnalytic.HigherOrderHornerSyzygyBarrier
open CollatzAnalytic.BiRadixWindowPincher

/-- Any `n < 2 ^ L` has `binPoly n` supported strictly below degree `L`. -/
theorem binPoly_coeff_eq_zero_of_lt_two_pow {n L : ℕ} (h : n < 2 ^ L) :
    ∀ i ≥ L, (binPoly n).coeff i = 0 := by
  induction L generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp only [pow_zero] at h; omega
    subst hn0
    intro i _
    simp
  | succ L ih =>
    intro i hi
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [binPoly_step hn, coeff_add, coeff_C, coeff_X_mul]
      have hne0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
      simp only [hne0, ↓reduceIte, zero_add]
      have hdiv : n / 2 < 2 ^ L := by rw [pow_succ'] at h; omega
      exact ih hdiv j (by omega)

/-- Any `n < 2 ^ L` satisfies `popcount n ≤ L`. -/
theorem popcount_le_of_lt_two_pow {n L : ℕ} (h : n < 2 ^ L) : popcount n ≤ L := by
  induction L generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp only [pow_zero] at h; omega
    subst hn0
    simp [popcount_zero]
  | succ L ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [popcount_zero]
    · rw [popcount_step n hn]
      have hdiv : n / 2 < 2 ^ L := by rw [pow_succ'] at h; omega
      have hrec := ih hdiv
      have hm : n % 2 ≤ 1 := by omega
      omega

private theorem two_pow_sub_three_pow_mod_two_eq_one {S A : ℕ} (hS : 1 ≤ S) (hAS : 3 ^ A < 2 ^ S) :
    (2 ^ S - 3 ^ A) % 2 = 1 := by
  obtain ⟨S', rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
  have h2e : 2 ^ (S' + 1) % 2 = 0 := by rw [pow_succ']; omega
  have h3o := three_pow_mod_two_eq_one A
  have hle : 3 ^ A ≤ 2 ^ (S' + 1) := hAS.le
  omega

/-- **Barrier `B-51` (`boolean_hensel_subhorizon_indistinguishability_barrier`):**
1. For EVERY `S ≥ 1`, EVERY `S`-periodic parity word `w` (`3^A < 2^S`), and EVERY sub-horizon
   `L ≤ S`, there exists `u < 2 ^ L` whose `binPoly u` has `{0, 1}` digits supported below `L`,
   satisfies `(2^S - 3^A) * (binPoly u).eval 2 ≡ wordC S w [MOD 2^L]`, AND matches all `L`
   shortcut parities `w 0, …, w (L - 1)` — regardless of whether `w` is an integer cycle or a
   `ℤ[1/6]` ghost;
2. Above `2^27`, `ghostWord28` (`D = 2^28 - 9 > 2^27`, `wordC = 5`, `D ∤ 5`) witnesses full
   `L = 28` Boolean Hensel camouflage (`u = 59652323 < 2^28`). -/
theorem boolean_hensel_subhorizon_indistinguishability_barrier :
    (∀ (S L : ℕ) (w : ℕ → Bool), 1 ≤ S → L ≤ S → 3 ^ onesTotal S w < 2 ^ S →
      ∃ u : ℕ, u < 2 ^ L ∧
        (∀ i, (binPoly u).coeff i = 0 ∨ (binPoly u).coeff i = 1) ∧
        (∀ i ≥ L, (binPoly u).coeff i = 0) ∧
        ((2 : ℤ) ^ L) ∣ (((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * (binPoly u).eval 2 -
          (wordC S w : ℤ)) ∧
        (∀ k < L, (CollatzLean.iterShortcut k u) % 2 = if w k then 1 else 0)) ∧
    ((2 : ℤ) ^ 27 < D_of 28 ghostWord28 ∧
      ¬ D_of 28 ghostWord28 ∣ (wordC 28 ghostWord28 : ℤ) ∧
      59652323 < 2 ^ 28 ∧
      (∀ i, (binPoly 59652323).coeff i = 0 ∨ (binPoly 59652323).coeff i = 1) ∧
      (∀ i ≥ 28, (binPoly 59652323).coeff i = 0) ∧
      ((2 : ℤ) ^ 28) ∣ (D_of 28 ghostWord28 * (binPoly 59652323).eval 2 -
        (wordC 28 ghostWord28 : ℤ)) ∧
      (∀ k < 28, (CollatzLean.iterShortcut k 59652323) % 2 =
        if ghostWord28 k then 1 else 0)) := by
  refine ⟨?_, ?_⟩
  · intro S L w hS hLS hAS
    set A := onesTotal S w
    set D := 2 ^ S - 3 ^ A
    have hD_odd := two_pow_sub_three_pow_mod_two_eq_one hS hAS
    set u := henselMulEqTwoPow L D (wordC S w)
    have hsp := henselMulEqTwoPow_spec L D (wordC S w) hD_odd
    change u < 2 ^ L ∧ (D * u) % 2 ^ L = wordC S w % 2 ^ L at hsp
    have hcongr : Nat.ModEq (2 ^ L) (D * u) (wordC S w) := hsp.2
    rw [← Int.natCast_modEq_iff] at hcongr
    have hdvd_z : ((2 : ℤ) ^ L) ∣ (((2 : ℤ) ^ S - (3 : ℤ) ^ A) * (binPoly u).eval 2 -
        (wordC S w : ℤ)) := by
      have hdvd_raw := (Int.modEq_iff_dvd.mp hcongr.symm)
      have hcast_D : ((D : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ A := by
        dsimp only [D]
        rw [Nat.cast_sub hAS.le]
        push_cast
        rfl
      rw [eval_two_binPoly, ← hcast_D]
      push_cast at hdvd_raw
      exact hdvd_raw
    have hpar_mod : (3 ^ onesTotal L w * u + wordC L w) % 2 ^ L = 0 := by
      have ha_app : A = onesTotal L w + onesTotal (S - L) (fun k => w (k + L)) := by
        dsimp only [A]
        conv_lhs => rw [← Nat.add_sub_of_le hLS]
        exact onesTotal_append L (S - L) w
      have hc_app : wordC S w = 3 ^ onesTotal (S - L) (fun k => w (k + L)) * wordC L w +
          2 ^ L * wordC (S - L) (fun k => w (k + L)) := by
        conv_lhs => rw [← Nat.add_sub_of_le hLS]
        exact wordC_append L (S - L) w
      set a₂ := onesTotal (S - L) (fun k => w (k + L))
      set c₂ := wordC (S - L) (fun k => w (k + L))
      have hdvd_2S : ((2 : ℤ) ^ L) ∣ (2 : ℤ) ^ S := by
        exact_mod_cast Nat.pow_dvd_pow 2 hLS
      have hdvd_mul : ((2 : ℤ) ^ L) ∣
          ((3 : ℤ) ^ a₂ * ((3 : ℤ) ^ onesTotal L w * u + wordC L w)) := by
        have hid : ((3 : ℤ) ^ a₂ * ((3 : ℤ) ^ onesTotal L w * u + wordC L w)) =
            (2 : ℤ) ^ S * u - (2 : ℤ) ^ L * c₂ -
              (((2 : ℤ) ^ S - (3 : ℤ) ^ A) * (binPoly u).eval 2 - (wordC S w : ℤ)) := by
          have ha_exp : (3 : ℤ) ^ A = (3 : ℤ) ^ onesTotal L w * (3 : ℤ) ^ a₂ := by
            rw [ha_app, pow_add]
          rw [hc_app, eval_two_binPoly]
          push_cast
          rw [ha_exp]
          ring
        rw [hid]
        exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left hdvd_2S _) (dvd_mul_right _ _)) hdvd_z
      have h3odd := three_pow_mod_two_eq_one a₂
      have hcop_base : IsCoprime ((3 : ℤ) ^ a₂) 2 := by
        refine ⟨1, -(((3 : ℤ) ^ a₂) / 2), ?_⟩
        have : ((3 : ℤ) ^ a₂) % 2 = 1 := by exact_mod_cast h3odd
        omega
      have hcop : IsCoprime ((3 : ℤ) ^ a₂) ((2 : ℤ) ^ L) := hcop_base.pow_right
      have hdvd_nat : 2 ^ L ∣ 3 ^ onesTotal L w * u + wordC L w := by
        exact_mod_cast hcop.symm.dvd_of_dvd_mul_left hdvd_mul
      exact Nat.mod_eq_zero_of_dvd hdvd_nat
    exact ⟨u, hsp.1, fun i => binPoly_coeff_zero_or_one u i,
      binPoly_coeff_eq_zero_of_lt_two_pow hsp.1, hdvd_z,
      localWindow_iterShortcut_parity L w u hpar_mod⟩
  · have hA28 : onesTotal 28 ghostWord28 = 2 := by decide
    have hC28 : wordC 28 ghostWord28 = 5 := by decide
    have hD_eq : D_of 28 ghostWord28 = 2 ^ 28 - 9 := by
      unfold D_of; rw [hA28]; norm_num
    have hpar_w : (3 ^ onesTotal 28 ghostWord28 * 59652323 + wordC 28 ghostWord28) % 2 ^ 28 = 0 := by
      decide
    refine ⟨by rw [hD_eq]; norm_num, by rw [hD_eq, hC28]; norm_num, by decide,
      fun i => binPoly_coeff_zero_or_one 59652323 i,
      binPoly_coeff_eq_zero_of_lt_two_pow (n := 59652323) (L := 28) (by decide),
      ?_, localWindow_iterShortcut_parity 28 ghostWord28 59652323 hpar_w⟩
    rw [hD_eq, hC28, eval_two_binPoly]
    decide

end CollatzSynthesis.BooleanHenselPrefixBarrier

#print axioms CollatzSynthesis.BooleanHenselPrefixBarrier.binPoly_coeff_eq_zero_of_lt_two_pow
#print axioms CollatzSynthesis.BooleanHenselPrefixBarrier.popcount_le_of_lt_two_pow
#print axioms CollatzSynthesis.BooleanHenselPrefixBarrier.boolean_hensel_subhorizon_indistinguishability_barrier
