/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SengeStrausThreeTwo
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Track C: Complete `43`-Case `Senge–Straus (3, 2)` Closure (`a ≤ 4 * 10^15 → x < 350`)

Closes the entire `(B₂, B₃) = (3, 2)` Senge–Straus classification
(`2^a + 2^b + 2^c = 3^x + 3^y` / `popcount n ≤ 3 ∧ base3Sum n ≤ 2`) from `a ≤ 4 * 10^15` down
to the `n < 3^350` pure-kernel `17`-element theorem (`senge_straus_three_two_lt_three_pow_350_iff`)
via a compact 3-stage, zero-float pipeline.

Lab: `simulations/discovery/senge_straus_three_two_complete_lab.py`.
-/

namespace CollatzAnalytic.SengeStrausThreeTwoComplete

open CollatzAnalytic.SengeStrausTwoTwo
open CollatzAnalytic.SengeStrausPopcountThree
open CollatzAnalytic.SengeStrausThreeTwo

/-! ## 1. Binary `powMod` and elementary `3`-adic / `2`-adic order uniqueness -/

/-- Structural-recursion binary modular exponentiation `a ^ e % m` (kernel-fast for `by decide`). -/
def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModAux fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * a) % m

def powMod (a e m : ℕ) : ℕ := powModAux 66 a e m

private theorem powModAux_eq (fuel a e m : ℕ) (hlt : e < 2 ^ fuel) :
    powModAux fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by norm_num at hlt; omega
    subst he
    simp [powModAux]
  | succ fuel ih =>
    unfold powModAux
    by_cases he : e = 0
    · simp [he]
    · have hhalf_lt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at hlt
        omega
      have ih_half := ih (e / 2) hhalf_lt
      simp only [he, ↓reduceIte, ih_half]
      have hsq : (a ^ (e / 2) % m * (a ^ (e / 2) % m)) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = 2 * (e / 2) by omega]
      by_cases hev : e % 2 = 0
      · simp only [hev, ↓reduceIte]
        rw [hsq, show 2 * (e / 2) = e by omega]
      · simp only [hev, ↓reduceIte]
        rw [hsq, Nat.mod_mul_mod, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]

theorem powMod_eq (a e m : ℕ) (hlt : e < 2 ^ 66) : powMod a e m = a ^ e % m :=
  powModAux_eq 66 a e m hlt

private theorem exists_pow_three_mul (v : ℕ) (hv : 0 < v) :
    ∃ r w, 0 < w ∧ w % 3 ≠ 0 ∧ v = 3 ^ r * w := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hdiv : v % 3 = 0
    · have hv3 : 0 < v / 3 := by omega
      have hlt : v / 3 < v := Nat.div_lt_self hv (by decide)
      obtain ⟨r, w, hw_pos, hw3, hvw⟩ := ih (v / 3) hlt hv3
      refine ⟨r + 1, w, hw_pos, hw3, ?_⟩
      rw [pow_succ', mul_assoc, ← hvw]
      omega
    · exact ⟨0, v, hv, hdiv, by simp⟩

private theorem exists_pow_two_mul (v : ℕ) (hv : 0 < v) :
    ∃ r w, w % 2 = 1 ∧ v = 2 ^ r * w := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hdiv : v % 2 = 0
    · have hv2 : 0 < v / 2 := by omega
      have hlt : v / 2 < v := Nat.div_lt_self hv (by decide)
      obtain ⟨r, w, hw2, hvw⟩ := ih (v / 2) hlt hv2
      refine ⟨r + 1, w, hw2, ?_⟩
      rw [pow_succ', mul_assoc, ← hvw]
      omega
    · exact ⟨0, v, by omega, by simp⟩

private theorem three_lift_cube {a k : ℕ} (hk : 1 ≤ k) (ha : a % 3 ^ (k + 1) = 1 + 3 ^ k) :
    a ^ 3 % 3 ^ (k + 2) = 1 + 3 ^ (k + 1) := by
  set t := a / 3 ^ (k + 1)
  have ha_eq : a = 3 ^ (k + 1) * t + (1 + 3 ^ k) := by
    have := Nat.div_add_mod a (3 ^ (k + 1))
    rw [ha] at this
    exact this.symm
  have hk1 : (3 : ℤ) ^ (k + 1) = 3 * (3 : ℤ) ^ k := by rw [pow_succ']
  have hk2 : (3 : ℤ) ^ (k + 2) = 3 * (3 : ℤ) ^ (k + 1) := by rw [pow_succ']
  have h1 : (a : ℤ) ^ 3 - (1 + (3 : ℤ) ^ (k + 1)) =
      (3 : ℤ) ^ (k + 2) * (t * (3 ^ k * t * (3 ^ (k + 1) * t + 3 * (1 + 3 ^ k)) + (1 + 3 ^ k) ^ 2)) +
        ((1 + (3 : ℤ) ^ k) ^ 3 - (1 + (3 : ℤ) ^ (k + 1))) := by
    have haZ : (a : ℤ) = 3 ^ (k + 1) * t + (1 + 3 ^ k) := by exact_mod_cast ha_eq
    rw [haZ, hk2]
    ring
  have hdvd2 : (3 : ℤ) ^ (k + 2) ∣ 3 * (3 : ℤ) ^ (2 * k) := by
    rw [show 3 * (3 : ℤ) ^ (2 * k) = 3 ^ (2 * k + 1) by rw [pow_succ']]
    exact pow_dvd_pow 3 (by omega)
  have hdvd3 : (3 : ℤ) ^ (k + 2) ∣ (3 : ℤ) ^ (3 * k) := pow_dvd_pow 3 (by omega)
  have h2 : (1 + (3 : ℤ) ^ k) ^ 3 - (1 + (3 : ℤ) ^ (k + 1)) =
      3 * (3 : ℤ) ^ (2 * k) + (3 : ℤ) ^ (3 * k) := by
    rw [hk1, show (3 : ℤ) ^ (2 * k) = (3 : ℤ) ^ k * (3 : ℤ) ^ k by rw [← pow_add, two_mul],
      show (3 : ℤ) ^ (3 * k) = (3 : ℤ) ^ k * (3 : ℤ) ^ k * (3 : ℤ) ^ k by
        rw [← pow_add, ← pow_add, show k + k + k = 3 * k by omega]]
    ring
  have hdvd : (3 : ℤ) ^ (k + 2) ∣ (a : ℤ) ^ 3 - (1 + (3 : ℤ) ^ (k + 1)) := by
    rw [h1, h2]
    exact dvd_add (dvd_mul_right _ _) (dvd_add hdvd2 hdvd3)
  obtain ⟨Q, hQ⟩ := hdvd
  have hlt : 1 + 3 ^ (k + 1) < 3 ^ (k + 2) := by
    have h3 : 3 ≤ 3 ^ (k + 1) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ']
    linarith [h3]
  have ha_ge : 1 + 3 ^ k ≤ a := by
    rw [ha_eq]
    exact Nat.le_add_left _ _
  have ha_pow3 : 1 + 3 ^ (k + 1) ≤ a ^ 3 := by
    have haZ : (1 + (3 : ℤ) ^ k) ^ 3 ≤ (a : ℤ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast ha_ge) 3
    have hgeZ : (1 + (3 : ℤ) ^ (k + 1)) ≤ (1 + (3 : ℤ) ^ k) ^ 3 := by
      have hpos : (0 : ℤ) ≤ 3 * (3 : ℤ) ^ (2 * k) + (3 : ℤ) ^ (3 * k) := by positivity
      linarith [h2]
    exact_mod_cast le_trans hgeZ haZ
  have hQ_nn : 0 ≤ Q := by
    have h3pos : (0 : ℤ) < (3 : ℤ) ^ (k + 2) := by positivity
    nlinarith [show (1 + (3 : ℤ) ^ (k + 1)) ≤ (a : ℤ) ^ 3 by exact_mod_cast ha_pow3]
  have hnat : a ^ 3 = 3 ^ (k + 2) * Q.toNat + (1 + 3 ^ (k + 1)) := by
    have hZ : (a : ℤ) ^ 3 = (3 : ℤ) ^ (k + 2) * (Q.toNat : ℤ) + (1 + (3 : ℤ) ^ (k + 1)) := by
      rw [Int.toNat_of_nonneg hQ_nn]; linarith
    exact_mod_cast hZ
  rw [hnat, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem two_pow_two_mul_three_pow_mod (r : ℕ) :
    2 ^ (2 * 3 ^ r) % 3 ^ (r + 2) = 1 + 3 ^ (r + 1) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [pow_succ, show 2 * (3 ^ r * 3) = (2 * 3 ^ r) * 3 by ring, pow_mul]
    exact three_lift_cube (by omega) ih

private theorem one_add_pow_mul_three {a k w : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w)
    (ha : a % 3 ^ (k + 1) = 1 + 3 ^ k) :
    a ^ w % 3 ^ (k + 1) = (1 + w * 3 ^ k) % 3 ^ (k + 1) := by
  induction w, hw using Nat.le_induction with
  | base =>
    simp only [one_mul, pow_one]
    have hlt : 1 + 3 ^ k < 3 ^ (k + 1) := by
      have h3 : 3 ≤ 3 ^ k := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
      rw [pow_succ']
      generalize 3 ^ k = P at h3 ⊢
      omega
    rw [ha, Nat.mod_eq_of_lt hlt]
  | succ w _ ih =>
    rw [pow_succ, Nat.mul_mod, ih, ha, Nat.mod_mul_mod]
    have hk_split : 3 ^ (k + 1) * 3 ^ (k - 1) = 3 ^ k * 3 ^ k := by
      rw [← pow_add, show (k + 1) + (k - 1) = k + k by omega, pow_add]
    have hmul : (1 + w * 3 ^ k) * (1 + 3 ^ k) =
        (1 + (w + 1) * 3 ^ k) + 3 ^ (k + 1) * (w * 3 ^ (k - 1)) := by
      calc (1 + w * 3 ^ k) * (1 + 3 ^ k)
          = (1 + (w + 1) * 3 ^ k) + w * (3 ^ k * 3 ^ k) := by ring
        _ = (1 + (w + 1) * 3 ^ k) + w * (3 ^ (k + 1) * 3 ^ (k - 1)) := by rw [hk_split]
        _ = (1 + (w + 1) * 3 ^ k) + 3 ^ (k + 1) * (w * 3 ^ (k - 1)) := by ring
    rw [hmul, Nat.add_mul_mod_self_left]

/-- **Elementary `3`-adic primitive-root order bound (`mod 3^40`):**
no exponent `0 < u < 2 * 3^39` satisfies `2^u ≡ 1 (mod 3^40)`. -/
theorem two_pow_mod_three_40_ne_one {u : ℕ} (hu0 : 0 < u) (hu : u < 2 * 3 ^ 39) :
    2 ^ u % 3 ^ 40 ≠ 1 := by
  intro heq
  have hmod3 : 2 ^ u % 3 = 1 := by
    have hdvd : 3 ∣ 3 ^ 40 := dvd_pow_self 3 (by decide)
    rw [← Nat.mod_mod_of_dvd (2 ^ u) hdvd, heq]
  have hu_even : u % 2 = 0 := by
    by_contra hodd
    have h2 : ∀ k, 2 ^ (2 * k + 1) % 3 = 2 := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
        omega
    obtain ⟨k, hk⟩ : ∃ k, u = 2 * k + 1 := ⟨u / 2, by omega⟩
    rw [hk, h2 k] at hmod3
    omega
  obtain ⟨v, rfl⟩ : ∃ v, u = 2 * v := ⟨u / 2, by omega⟩
  have hv_pos : 0 < v := by omega
  have hv_lt : v < 3 ^ 39 := by omega
  obtain ⟨r, w, hw_pos, hw3, rfl⟩ := exists_pow_three_mul v hv_pos
  have hr_le : r ≤ 38 := by
    by_contra hr39
    have h39 : 3 ^ 39 ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    have : 3 ^ 39 ≤ 3 ^ r * w := Nat.le_trans h39 (Nat.le_mul_of_pos_right _ hw_pos)
    omega
  have hr_mod : 2 ^ (2 * (3 ^ r * w)) % 3 ^ (r + 2) = 1 := by
    have hdvd : 3 ^ (r + 2) ∣ 3 ^ 40 := Nat.pow_dvd_pow 3 (by omega)
    have h1lt : 1 < 3 ^ (r + 2) := by
      have : 3 ^ 2 ≤ 3 ^ (r + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [← Nat.mod_mod_of_dvd _ hdvd, heq, Nat.mod_eq_of_lt h1lt]
  have hpow : 2 ^ (2 * (3 ^ r * w)) = (2 ^ (2 * 3 ^ r)) ^ w := by
    rw [← pow_mul]; congr 1; ring
  rw [hpow] at hr_mod
  have hcong := one_add_pow_mul_three (by omega : 1 ≤ r + 1) hw_pos (two_pow_two_mul_three_pow_mod r)
  rw [show r + 1 + 1 = r + 2 by omega, hr_mod] at hcong
  have hdvd : 3 ^ (r + 2) ∣ w * 3 ^ (r + 1) := by
    have h1lt : 1 < 3 ^ (r + 2) := by
      have : 3 ^ 2 ≤ 3 ^ (r + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hmod_sum : (1 + (w * 3 ^ (r + 1)) % 3 ^ (r + 2)) % 3 ^ (r + 2) = 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt h1lt] at hcong
      exact hcong.symm
    have hlt_m : (w * 3 ^ (r + 1)) % 3 ^ (r + 2) < 3 ^ (r + 2) :=
      Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hzero : (w * 3 ^ (r + 1)) % 3 ^ (r + 2) = 0 := by
      by_cases h0 : (w * 3 ^ (r + 1)) % 3 ^ (r + 2) = 0
      · exact h0
      · have hpos : 1 ≤ (w * 3 ^ (r + 1)) % 3 ^ (r + 2) := Nat.pos_of_ne_zero h0
        have hsum_lt : 1 + (w * 3 ^ (r + 1)) % 3 ^ (r + 2) ≤ 3 ^ (r + 2) := by omega
        rcases lt_or_eq_of_le hsum_lt with hlt1 | heq1
        · rw [Nat.mod_eq_of_lt hlt1] at hmod_sum; omega
        · rw [heq1, Nat.mod_self] at hmod_sum; omega
    exact Nat.dvd_of_mod_eq_zero hzero
  have hdvd' : 3 ∣ w := by
    rw [pow_succ'] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos (by decide)) hdvd
  omega

private theorem two_lift_sq {a k : ℕ} (hk : 2 ≤ k) (ha : a % 2 ^ (k + 1) = 1 + 2 ^ k) :
    a ^ 2 % 2 ^ (k + 2) = 1 + 2 ^ (k + 1) := by
  set t := a / 2 ^ (k + 1)
  have ha_eq : a = 2 ^ (k + 1) * t + (1 + 2 ^ k) := by
    have := Nat.div_add_mod a (2 ^ (k + 1))
    rw [ha] at this
    exact this.symm
  have hk1 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ']
  have hk2 : (2 : ℤ) ^ (k + 2) = 2 * (2 : ℤ) ^ (k + 1) := by rw [pow_succ']
  have h2k : (2 : ℤ) ^ (2 * k) = (2 : ℤ) ^ k * (2 : ℤ) ^ k := by rw [← pow_add, two_mul]
  have h1 : (a : ℤ) ^ 2 - (1 + (2 : ℤ) ^ (k + 1)) =
      (2 : ℤ) ^ (k + 2) * (t * (2 ^ k * t + (1 + 2 ^ k))) + (2 : ℤ) ^ (2 * k) := by
    have haZ : (a : ℤ) = 2 ^ (k + 1) * t + (1 + 2 ^ k) := by exact_mod_cast ha_eq
    rw [haZ, hk2, hk1, h2k]
    ring
  have hdvd2 : (2 : ℤ) ^ (k + 2) ∣ (2 : ℤ) ^ (2 * k) := pow_dvd_pow 2 (by omega)
  have hdvd : (2 : ℤ) ^ (k + 2) ∣ (a : ℤ) ^ 2 - (1 + (2 : ℤ) ^ (k + 1)) := by
    rw [h1]
    exact dvd_add (dvd_mul_right _ _) hdvd2
  obtain ⟨Q, hQ⟩ := hdvd
  have hlt : 1 + 2 ^ (k + 1) < 2 ^ (k + 2) := by
    have h4 : 4 ≤ 2 ^ (k + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ']
    linarith [h4]
  have ha_ge : 1 + 2 ^ k ≤ a := by
    rw [ha_eq]
    exact Nat.le_add_left _ _
  have ha_pow2 : 1 + 2 ^ (k + 1) ≤ a ^ 2 := by
    have haZ : (1 + (2 : ℤ) ^ k) ^ 2 ≤ (a : ℤ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast ha_ge) 2
    have hsq_ge : (1 + (2 : ℤ) ^ (k + 1)) ≤ (1 + (2 : ℤ) ^ k) ^ 2 := by
      have hk1' : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ']
      have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ k * (2 : ℤ) ^ k := by positivity
      linarith [show (1 + (2 : ℤ) ^ k) ^ 2 = (1 + (2 : ℤ) ^ (k + 1)) + (2 : ℤ) ^ k * (2 : ℤ) ^ k by
        rw [hk1']; ring]
    exact_mod_cast le_trans hsq_ge haZ
  have hQ_nn : 0 ≤ Q := by
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ (k + 2) := by positivity
    nlinarith [show (1 + (2 : ℤ) ^ (k + 1)) ≤ (a : ℤ) ^ 2 by exact_mod_cast ha_pow2]
  have hnat : a ^ 2 = 2 ^ (k + 2) * Q.toNat + (1 + 2 ^ (k + 1)) := by
    have hZ : (a : ℤ) ^ 2 = (2 : ℤ) ^ (k + 2) * (Q.toNat : ℤ) + (1 + (2 : ℤ) ^ (k + 1)) := by
      rw [Int.toNat_of_nonneg hQ_nn]; linarith
    exact_mod_cast hZ
  rw [hnat, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem three_pow_two_pow_succ_mod (r : ℕ) :
    3 ^ (2 ^ (r + 1)) % 2 ^ (r + 4) = 1 + 2 ^ (r + 3) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [show 2 ^ (r + 1 + 1) = 2 ^ (r + 1) * 2 by rw [pow_succ], pow_mul]
    exact two_lift_sq (by omega) ih

private theorem one_add_pow_odd_two {a k w : ℕ} (hk : 2 ≤ k) (hw : w % 2 = 1)
    (ha : a % 2 ^ (k + 1) = 1 + 2 ^ k) :
    a ^ w % 2 ^ (k + 1) = 1 + 2 ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, w = 2 * m + 1 := ⟨w / 2, by omega⟩
  induction m with
  | zero => simpa using ha
  | succ m ih =>
    have hsq : a ^ 2 % 2 ^ (k + 1) = 1 := by
      set t := a / 2 ^ (k + 1)
      have ha_eq : a = 2 ^ (k + 1) * t + (1 + 2 ^ k) := by
        have := Nat.div_add_mod a (2 ^ (k + 1))
        rw [ha] at this
        exact this.symm
      have hk1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      have hk2 : 2 ^ (k + 1) * 2 ^ (k - 1) = 2 ^ k * 2 ^ k := by
        rw [← pow_add, show (k + 1) + (k - 1) = k + k by omega, pow_add]
      have hsq_eq : a ^ 2 = 2 ^ (k + 1) *
          (t * (2 ^ (k + 1) * t + 2 * (1 + 2 ^ k)) + 1 + 2 ^ (k - 1)) + 1 := by
        have hstep1 : (2 ^ (k + 1) * t + (1 + 2 ^ k)) ^ 2 =
            2 ^ (k + 1) * (t * (2 ^ (k + 1) * t + 2 * (1 + 2 ^ k))) +
              (2 * 2 ^ k) + (2 ^ k * 2 ^ k) + 1 := by ring
        rw [ha_eq, hstep1, ← hk1, ← hk2]
        ring
      have h1lt : 1 < 2 ^ (k + 1) := by
        have : 2 ^ 3 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [hsq_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt h1lt]
    have hlt : 1 + 2 ^ k < 2 ^ (k + 1) := by
      have : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      rw [pow_succ']
      linarith [this]
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, Nat.mul_mod, ih (by omega),
      hsq, mul_one, Nat.mod_eq_of_lt hlt]

/-- **Elementary `2`-adic order bound (`mod 2^64`):**
no exponent `0 < u < 2^62` satisfies `3^u ≡ 1 (mod 2^64)`. -/
theorem three_pow_mod_two_64_ne_one {u : ℕ} (hu0 : 0 < u) (hu : u < 2 ^ 62) :
    3 ^ u % 2 ^ 64 ≠ 1 := by
  intro heq
  have hmod8 : 3 ^ u % 8 = 1 := by
    have hdvd : 8 ∣ 2 ^ 64 := by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 (by decide)
    rw [← Nat.mod_mod_of_dvd (3 ^ u) hdvd, heq]
  have hu_even : u % 2 = 0 := by
    by_contra hodd
    have h3 : ∀ k, 3 ^ (2 * k + 1) % 8 = 3 := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
        omega
    obtain ⟨k, hk⟩ : ∃ k, u = 2 * k + 1 := ⟨u / 2, by omega⟩
    rw [hk, h3 k] at hmod8
    omega
  obtain ⟨v, rfl⟩ : ∃ v, u = 2 * v := ⟨u / 2, by omega⟩
  have hv_pos : 0 < v := by omega
  have hv_lt : v < 2 ^ 61 := by omega
  obtain ⟨r, w, hw2, rfl⟩ := exists_pow_two_mul v hv_pos
  have hr_le : r ≤ 60 := by
    by_contra hr61
    have h61 : 2 ^ 61 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    have hw_pos : 0 < w := by omega
    have : 2 ^ 61 ≤ 2 ^ r * w := Nat.le_trans h61 (Nat.le_mul_of_pos_right _ hw_pos)
    omega
  have hr_mod : 3 ^ (2 * (2 ^ r * w)) % 2 ^ (r + 4) = 1 := by
    have hdvd : 2 ^ (r + 4) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
    have h1lt : 1 < 2 ^ (r + 4) := by
      have : 2 ^ 4 ≤ 2 ^ (r + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [← Nat.mod_mod_of_dvd _ hdvd, heq, Nat.mod_eq_of_lt h1lt]
  have hpow : 3 ^ (2 * (2 ^ r * w)) = (3 ^ (2 ^ (r + 1))) ^ w := by
    rw [← pow_mul]; congr 1; rw [pow_succ']; ring
  rw [hpow] at hr_mod
  have hcong := one_add_pow_odd_two (by omega : 2 ≤ r + 3) hw2 (three_pow_two_pow_succ_mod r)
  rw [show r + 3 + 1 = r + 4 by omega] at hcong
  rw [hr_mod] at hcong
  have h8 : 8 ≤ 2 ^ (r + 3) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (r + 3) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-! ## 2. `2^140`-scaled Taylor interval arithmetic for `Real.log` -/

/-- Scale factor `2^140` (`≈ 1.39e42`) for exact integer logarithm certificates. -/
def scale140 : ℕ := 2 ^ 140

private def taylorLoop (kp1 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, lo, hi => (lo, hi)
  | rem + 1, i, kp1Pow, lo, hi =>
    let den := (i + 1) * kp1Pow
    taylorLoop kp1 rem (i + 1) (kp1Pow * kp1)
      (lo + scale140 / den) (hi + (scale140 + den - 1) / den)

/-- Certified `2^140`-scaled `[lo, hi]` interval for `Real.log ((K + 1 : ℝ) / K)`. -/
def logSuccDivBounds (K n : ℕ) : ℕ × ℕ :=
  let (lo, hi) := taylorLoop (K + 1) n 0 (K + 1) 0 0
  let denRem := K * (K + 1) ^ n
  let remHi := (scale140 + denRem - 1) / denRem
  (lo - remHi, hi + remHi)

private theorem taylorLoop_sound (K : ℕ) (hK : 1 ≤ K) (n : ℕ) :
    ∀ (rem i lo hi : ℕ), i + rem = n →
      (lo : ℝ) ≤ (scale140 : ℝ) * ∑ j ∈ Finset.range i, (((K : ℝ) + 1) ^ (j + 1))⁻¹ / ((j : ℝ) + 1) ∧
      (scale140 : ℝ) * ∑ j ∈ Finset.range i, (((K : ℝ) + 1) ^ (j + 1))⁻¹ / ((j : ℝ) + 1) ≤ hi →
      let res := taylorLoop (K + 1) rem i ((K + 1) ^ (i + 1)) lo hi
      (res.1 : ℝ) ≤ (scale140 : ℝ) * ∑ j ∈ Finset.range n, (((K : ℝ) + 1) ^ (j + 1))⁻¹ / ((j : ℝ) + 1) ∧
      (scale140 : ℝ) * ∑ j ∈ Finset.range n, (((K : ℝ) + 1) ^ (j + 1))⁻¹ / ((j : ℝ) + 1) ≤ res.2 := by
  intro rem
  induction rem with
  | zero =>
    intro i lo hi hir ⟨hlo, hhi⟩
    have hieq : i = n := by omega
    subst hieq
    simpa [taylorLoop] using ⟨hlo, hhi⟩
  | succ rem ih =>
    intro i lo hi hir ⟨hlo, hhi⟩
    simp only [taylorLoop]
    have hpow_eq : (K + 1) ^ (i + 1) * (K + 1) = (K + 1) ^ (i + 1 + 1) := (pow_succ (K + 1) (i + 1)).symm
    rw [hpow_eq]
    set den : ℕ := (i + 1) * (K + 1) ^ (i + 1)
    have hden_pos : 0 < den := Nat.mul_pos (Nat.succ_pos i) (Nat.pow_pos (by omega))
    have hterm_eq : (scale140 : ℝ) * ((((K : ℝ) + 1) ^ (i + 1))⁻¹ / ((i : ℝ) + 1)) =
        (scale140 : ℝ) / (den : ℝ) := by
      dsimp [den]
      push_cast
      field_simp
    have hdiv_le : ((scale140 / den : ℕ) : ℝ) ≤ (scale140 : ℝ) / (den : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hden_pos)]
      exact_mod_cast Nat.div_mul_le_self scale140 den
    have hle_ceil : (scale140 : ℝ) / (den : ℝ) ≤ (((scale140 + den - 1) / den : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by exact_mod_cast hden_pos)]
      have hsc1 : 1 ≤ scale140 := Nat.one_le_two_pow
      have hdiv_lt := Nat.lt_div_mul_add hden_pos (a := scale140 + den - 1)
      have hnat : scale140 ≤ (scale140 + den - 1) / den * den := by omega
      exact_mod_cast hnat
    have hstep1 : ((lo + scale140 / den : ℕ) : ℝ) ≤
        (scale140 : ℝ) * ∑ j ∈ Finset.range (i + 1), (((K : ℝ) + 1) ^ (j + 1))⁻¹ / ((j : ℝ) + 1) := by
      rw [Finset.sum_range_succ, mul_add, hterm_eq]
      push_cast
      linarith
    have hstep2 : (scale140 : ℝ) * ∑ j ∈ Finset.range (i + 1), (((K : ℝ) + 1) ^ (j + 1))⁻¹ / ((j : ℝ) + 1) ≤
        ((hi + (scale140 + den - 1) / den : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ, mul_add, hterm_eq]
      push_cast
      linarith
    exact ih (i + 1) (lo + scale140 / den) (hi + (scale140 + den - 1) / den) (by omega) ⟨hstep1, hstep2⟩

theorem logSuccDivBounds_sound (K n : ℕ) (hK : 1 ≤ K) :
    ((logSuccDivBounds K n).1 : ℝ) ≤ (scale140 : ℝ) * Real.log (((K : ℝ) + 1) / (K : ℝ)) ∧
    (scale140 : ℝ) * Real.log (((K : ℝ) + 1) / (K : ℝ)) ≤ ((logSuccDivBounds K n).2 : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hKp1_pos : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  set x : ℝ := 1 / ((K : ℝ) + 1)
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_lt1 : x < 1 := by
    rw [div_lt_one hKp1_pos]
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have h_abs_x : |x| < 1 := by rw [abs_of_nonneg hx_nonneg]; exact hx_lt1
  have hlog_eq : -Real.log (1 - x) = Real.log (((K : ℝ) + 1) / (K : ℝ)) := by
    have h1mx : 1 - x = (K : ℝ) / ((K : ℝ) + 1) := by dsimp [x]; field_simp; ring
    rw [h1mx, Real.log_div hK_pos.ne' hKp1_pos.ne', Real.log_div hKp1_pos.ne' hK_pos.ne']
    ring
  have hrem := Real.abs_log_sub_add_sum_range_le h_abs_x n
  rw [abs_of_nonneg hx_nonneg, ← neg_neg (Real.log (1 - x)), hlog_eq] at hrem
  set S_n : ℝ := ∑ j ∈ Finset.range n, (((K : ℝ) + 1) ^ (j + 1))⁻¹ / ((j : ℝ) + 1)
  have hS_eq : ∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1) = S_n := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [x]
    rw [one_div_pow, one_div]
  rw [hS_eq] at hrem
  have hrem_eq : |S_n - Real.log (((K : ℝ) + 1) / (K : ℝ))| ≤ x ^ (n + 1) / (1 - x) := by
    simpa [sub_eq_add_neg] using hrem
  have hden_rem_pos : 0 < K * (K + 1) ^ n := Nat.mul_pos hK (Nat.pow_pos (by omega))
  have hx_rem : x ^ (n + 1) / (1 - x) = 1 / ((K * (K + 1) ^ n : ℕ) : ℝ) := by
    have h1mx : 1 - x = (K : ℝ) / ((K : ℝ) + 1) := by dsimp [x]; field_simp; ring
    rw [h1mx]
    dsimp [x]
    rw [one_div_pow, div_div_eq_mul_div, pow_succ]
    push_cast
    field_simp
  rw [hx_rem] at hrem_eq
  have hband := abs_le.mp hrem_eq
  have hS_bounds := taylorLoop_sound K hK n n 0 0 0 (zero_add n) ⟨by simp, by simp⟩
  dsimp only at hS_bounds
  rw [pow_one] at hS_bounds
  unfold logSuccDivBounds
  rcases hloop : taylorLoop (K + 1) n 0 (K + 1) 0 0 with ⟨lo, hi⟩
  rw [hloop] at hS_bounds
  dsimp only
  set denRem : ℕ := K * (K + 1) ^ n
  set remHi : ℕ := (scale140 + denRem - 1) / denRem
  have hsc_pos : (0 : ℝ) ≤ (scale140 : ℝ) := by positivity
  have hrem_le_ceil : (scale140 : ℝ) * (1 / (denRem : ℝ)) ≤ (remHi : ℝ) := by
    rw [mul_one_div, div_le_iff₀ (by exact_mod_cast hden_rem_pos)]
    have hsc1 : 1 ≤ scale140 := Nat.one_le_two_pow
    have hdiv_lt := Nat.lt_div_mul_add hden_rem_pos (a := scale140 + denRem - 1)
    have hnat : scale140 ≤ remHi * denRem := by dsimp [remHi]; omega
    exact_mod_cast hnat
  have hS_scale : (scale140 : ℝ) * Real.log (((K : ℝ) + 1) / (K : ℝ)) -
      (scale140 : ℝ) * S_n ≤ (remHi : ℝ) ∧
      (scale140 : ℝ) * S_n - (scale140 : ℝ) * Real.log (((K : ℝ) + 1) / (K : ℝ)) ≤ (remHi : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hband.1 hsc_pos
    have h2 := mul_le_mul_of_nonneg_left hband.2 hsc_pos
    rw [mul_neg] at h1
    exact ⟨by linarith, by linarith⟩
  have h1 : ((lo - remHi : ℕ) : ℝ) ≤ (scale140 : ℝ) * Real.log (((K : ℝ) + 1) / (K : ℝ)) := by
    by_cases h : remHi ≤ lo
    · rw [Nat.cast_sub h]
      linarith [hS_bounds.1, hS_scale.2]
    · simp only [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
      have hlog_nn : 0 ≤ Real.log (((K : ℝ) + 1) / (K : ℝ)) :=
        Real.log_nonneg ((one_le_div hK_pos).mpr (by linarith))
      exact mul_nonneg hsc_pos hlog_nn
  have h2 : (scale140 : ℝ) * Real.log (((K : ℝ) + 1) / (K : ℝ)) ≤ ((hi + remHi : ℕ) : ℝ) := by
    push_cast
    linarith [hS_bounds.2, hS_scale.1]
  exact ⟨h1, h2⟩

/-- Scaled `2^140` bounds `[lo, hi]` for `Real.log 2 = log(3/2) + log(4/3)`. -/
def log2Bounds : ℕ × ℕ :=
  let b32 := logSuccDivBounds 2 95
  let b43 := logSuccDivBounds 3 75
  (b32.1 + b43.1, b32.2 + b43.2)

/-- Scaled `2^140` bounds `[lo, hi]` for `Real.log 3 = log 2 + log(3/2)`. -/
def log3Bounds : ℕ × ℕ :=
  let b2 := log2Bounds
  let b32 := logSuccDivBounds 2 95
  (b2.1 + b32.1, b2.2 + b32.2)

theorem log2Bounds_sound :
    (log2Bounds.1 : ℝ) ≤ (scale140 : ℝ) * Real.log 2 ∧
    (scale140 : ℝ) * Real.log 2 ≤ (log2Bounds.2 : ℝ) := by
  have h32 := logSuccDivBounds_sound 2 95 (by decide)
  have h43 := logSuccDivBounds_sound 3 75 (by decide)
  have h2eq : Real.log (2 : ℝ) =
      Real.log (((2 : ℝ) + 1) / 2) + Real.log (((3 : ℝ) + 1) / 3) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  unfold log2Bounds
  rw [h2eq, mul_add]
  push_cast
  exact ⟨by linarith [h32.1, h43.1], by linarith [h32.2, h43.2]⟩

theorem log3Bounds_sound :
    (log3Bounds.1 : ℝ) ≤ (scale140 : ℝ) * Real.log 3 ∧
    (scale140 : ℝ) * Real.log 3 ≤ (log3Bounds.2 : ℝ) := by
  have h2 := log2Bounds_sound
  have h32 := logSuccDivBounds_sound 2 95 (by decide)
  have h3eq : Real.log (3 : ℝ) = Real.log 2 + Real.log (((2 : ℝ) + 1) / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  unfold log3Bounds
  rw [h3eq, mul_add]
  push_cast
  exact ⟨by linarith [h2.1, h32.1], by linarith [h2.2, h32.2]⟩

def log2LoVal : ℕ := 966106166171702452789019208761976768099272
def log2HiVal : ℕ := 966106166171702452789019208761976768099439
def log3LoVal : ℕ := 1531242045097630382503912180369288495586159
def log3HiVal : ℕ := 1531242045097630382503912180369288495586423

set_option maxRecDepth 200000 in
theorem log2Bounds_val : log2Bounds = (log2LoVal, log2HiVal) := by decide

set_option maxRecDepth 200000 in
theorem log3Bounds_val : log3Bounds = (log3LoVal, log3HiVal) := by decide

theorem log2_scaled_mem :
    (log2LoVal : ℝ) ≤ (scale140 : ℝ) * Real.log 2 ∧
    (scale140 : ℝ) * Real.log 2 ≤ (log2HiVal : ℝ) := by
  have h := log2Bounds_sound
  rw [log2Bounds_val] at h
  exact h

theorem log3_scaled_mem :
    (log3LoVal : ℝ) ≤ (scale140 : ℝ) * Real.log 3 ∧
    (scale140 : ℝ) * Real.log 3 ≤ (log3HiVal : ℝ) := by
  have h := log3Bounds_sound
  rw [log3Bounds_val] at h
  exact h

/-! ## 3. Mean-value log helper & Stage 0 `SL₂(ℤ)` homogeneous CF cutoff (`a ≤ 4 * 10^15`) -/

private theorem abs_log_sub_log_le {U V : ℝ} (hU : 0 < U) (hV : 0 < V) :
    |Real.log V - Real.log U| ≤ |V - U| / min U V := by
  rcases le_total U V with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hU hle)),
      abs_of_nonneg (sub_nonneg.mpr hle), min_eq_left hle,
      ← Real.log_div hV.ne' hU.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hV hU)
    have hdiv : V / U - 1 = (V - U) / U := by field_simp
    linarith
  · rw [abs_sub_comm (Real.log V) (Real.log U),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hV hle)),
      abs_sub_comm V U, abs_of_nonneg (sub_nonneg.mpr hle), min_eq_right hle,
      ← Real.log_div hU.ne' hV.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hU hV)
    have hdiv : U / V - 1 = (U - V) / V := by field_simp
    linarith

def p31 : ℕ := 483615324366283
def q31 : ℕ := 766512153894657
def p32 : ℕ := 5750934602875680
def q32 : ℕ := 9115015689657667
def aCap : ℕ := 4 * 10 ^ 15
def d32Lo : ℕ := q32 * log2LoVal - p32 * log3HiVal

def checkStep0 : Bool :=
  (p31 * q32 == p32 * q31 + 1) &&
  (q31 * log2HiVal < p31 * log3LoVal) &&
  (p32 * log3HiVal < q32 * log2LoVal) &&
  (d32Lo ≤ p31 * log3LoVal - q31 * log2HiVal) &&
  (scale140 < (3 ^ 35) * d32Lo) &&
  (scale140 < (2 ^ 54 - 1) * d32Lo) &&
  (aCap < q32)

theorem checkStep0_ok : checkStep0 = true := by decide

theorem step0_linear_form_lower_bound {a x : ℕ} (ha0 : 0 < a) (ha_cap : a ≤ aCap) :
    (d32Lo : ℝ) ≤ (scale140 : ℝ) * |(a : ℝ) * Real.log 2 - (x : ℝ) * Real.log 3| := by
  have hd31_le : d32Lo + q31 * log2HiVal ≤ p31 * log3LoVal := by decide
  have hd32_gt : p32 * log3HiVal < q32 * log2LoVal := by decide
  have haq32 : aCap < q32 := by decide
  have hdetZ : (p31 : ℤ) * (q32 : ℤ) - (p32 : ℤ) * (q31 : ℤ) = 1 := by decide
  have hq31_pos : (0 : ℤ) < q31 := by decide
  have hq32_pos : (0 : ℤ) < q32 := by decide
  have h2 := log2_scaled_mem
  have h3 := log3_scaled_mem
  have hsc : (0 : ℝ) < (scale140 : ℝ) := by
    exact_mod_cast (Nat.one_le_two_pow : 1 ≤ scale140)
  set δ31 : ℝ := (q31 : ℝ) * Real.log 2 - (p31 : ℝ) * Real.log 3
  set δ32 : ℝ := (q32 : ℝ) * Real.log 2 - (p32 : ℝ) * Real.log 3
  have hδ31_neg : (scale140 : ℝ) * δ31 ≤ -(d32Lo : ℝ) := by
    have h1 : (q31 : ℝ) * (scale140 : ℝ) * Real.log 2 ≤ (q31 : ℝ) * (log2HiVal : ℝ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h2.2 (by positivity)
    have h2' : (p31 : ℝ) * (log3LoVal : ℝ) ≤ (p31 : ℝ) * (scale140 : ℝ) * Real.log 3 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h3.1 (by positivity)
    have hleR : (d32Lo : ℝ) + (q31 : ℝ) * (log2HiVal : ℝ) ≤ (p31 : ℝ) * (log3LoVal : ℝ) := by
      exact_mod_cast hd31_le
    have hexp : (scale140 : ℝ) * δ31 =
        (q31 : ℝ) * (scale140 : ℝ) * Real.log 2 - (p31 : ℝ) * (scale140 : ℝ) * Real.log 3 := by
      dsimp [δ31]; ring
    linarith
  have hδ32_pos : (d32Lo : ℝ) ≤ (scale140 : ℝ) * δ32 := by
    have h1 : (q32 : ℝ) * (log2LoVal : ℝ) ≤ (q32 : ℝ) * (scale140 : ℝ) * Real.log 2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h2.1 (by positivity)
    have h2' : (p32 : ℝ) * (scale140 : ℝ) * Real.log 3 ≤ (p32 : ℝ) * (log3HiVal : ℝ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h3.2 (by positivity)
    have hle : (d32Lo : ℝ) = (q32 : ℝ) * (log2LoVal : ℝ) - (p32 : ℝ) * (log3HiVal : ℝ) := by
      have hsub : p32 * log3HiVal ≤ q32 * log2LoVal := hd32_gt.le
      have : (d32Lo : ℝ) = ((q32 * log2LoVal - p32 * log3HiVal : ℕ) : ℝ) := rfl
      rw [this, Nat.cast_sub hsub]
      push_cast; rfl
    have hexp : (scale140 : ℝ) * δ32 =
        (q32 : ℝ) * (scale140 : ℝ) * Real.log 2 - (p32 : ℝ) * (scale140 : ℝ) * Real.log 3 := by
      dsimp [δ32]; ring
    linarith
  set u : ℤ := (x : ℤ) * (q32 : ℤ) - (a : ℤ) * (p32 : ℤ)
  set v : ℤ := (a : ℤ) * (p31 : ℤ) - (x : ℤ) * (q31 : ℤ)
  have ha_comb : u * (q31 : ℤ) + v * (q32 : ℤ) = (a : ℤ) := by
    dsimp [u, v]
    linear_combination (a : ℤ) * hdetZ
  have hx_comb : u * (p31 : ℤ) + v * (p32 : ℤ) = (x : ℤ) := by
    dsimp [u, v]
    linear_combination (x : ℤ) * hdetZ
  have haZ_pos : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha0
  have haZ_lt_q32 : (a : ℤ) < (q32 : ℤ) := by exact_mod_cast lt_of_le_of_lt ha_cap haq32
  have hlin : (scale140 : ℝ) * ((a : ℝ) * Real.log 2 - (x : ℝ) * Real.log 3) =
      (u : ℝ) * ((scale140 : ℝ) * δ31) + (v : ℝ) * ((scale140 : ℝ) * δ32) := by
    have haR : (a : ℝ) = (u : ℝ) * (q31 : ℝ) + (v : ℝ) * (q32 : ℝ) := by exact_mod_cast ha_comb.symm
    have hxR : (x : ℝ) = (u : ℝ) * (p31 : ℝ) + (v : ℝ) * (p32 : ℝ) := by exact_mod_cast hx_comb.symm
    rw [haR, hxR]
    dsimp [δ31, δ32]
    ring
  have habs_eq : |(scale140 : ℝ) * ((a : ℝ) * Real.log 2 - (x : ℝ) * Real.log 3)| =
      (scale140 : ℝ) * |(a : ℝ) * Real.log 2 - (x : ℝ) * Real.log 3| := by
    rw [abs_mul, abs_of_pos hsc]
  rw [← habs_eq, hlin]
  rcases lt_trichotomy u 0 with hu_neg | hu_zero | hu_pos
  · have huZ : u ≤ -1 := Int.le_sub_one_of_lt hu_neg
    have huR : (u : ℝ) ≤ -1 := by exact_mod_cast huZ
    have hu_prod : (d32Lo : ℝ) ≤ (u : ℝ) * ((scale140 : ℝ) * δ31) := by
      have h1 : (-1 : ℝ) * (-(d32Lo : ℝ)) ≤ (u : ℝ) * ((scale140 : ℝ) * δ31) := by
        nlinarith [hδ31_neg, huR, show (0 : ℝ) ≤ (d32Lo : ℝ) by positivity]
      linarith
    rcases lt_trichotomy v 0 with hv_neg | hv_zero | hv_pos
    · exfalso
      have hvZ : v ≤ -1 := Int.le_sub_one_of_lt hv_neg
      have h1 : u * (q31 : ℤ) ≤ -(q31 : ℤ) := by
        have := mul_le_mul_of_nonneg_right huZ hq31_pos.le
        linarith
      have h2' : v * (q32 : ℤ) ≤ -(q32 : ℤ) := by
        have := mul_le_mul_of_nonneg_right hvZ hq32_pos.le
        linarith
      linarith
    · have hv0 : (v : ℝ) = 0 := by exact_mod_cast hv_zero
      rw [hv0, zero_mul, add_zero]
      exact le_trans hu_prod (le_abs_self _)
    · have hvZ : 1 ≤ v := Int.add_one_le_iff.mpr hv_pos
      have hvR : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hvZ
      have hv_nonneg : 0 ≤ (v : ℝ) * ((scale140 : ℝ) * δ32) :=
        mul_nonneg (by positivity) (le_trans (by positivity) hδ32_pos)
      exact le_trans (by linarith) (le_abs_self _)
  · have huZ : u * (q31 : ℤ) = 0 := by rw [hu_zero, zero_mul]
    rcases lt_trichotomy v 0 with hv_neg | hv_zero | hv_pos
    · exfalso
      have hvZ : v ≤ -1 := Int.le_sub_one_of_lt hv_neg
      have h2' : v * (q32 : ℤ) ≤ -(q32 : ℤ) := by
        have := mul_le_mul_of_nonneg_right hvZ hq32_pos.le
        linarith
      linarith
    · exfalso
      have hvZ : v * (q32 : ℤ) = 0 := by rw [hv_zero, zero_mul]
      linarith
    · have hu0 : (u : ℝ) = 0 := by exact_mod_cast hu_zero
      have hvZ : 1 ≤ v := Int.add_one_le_iff.mpr hv_pos
      have hvR : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hvZ
      rw [hu0, zero_mul, zero_add]
      have hv_prod : (d32Lo : ℝ) ≤ (v : ℝ) * ((scale140 : ℝ) * δ32) := by
        nlinarith [hδ32_pos, hvR, show (0 : ℝ) ≤ (d32Lo : ℝ) by positivity]
      exact le_trans hv_prod (le_abs_self _)
  · have huZ : 1 ≤ u := Int.add_one_le_iff.mpr hu_pos
    have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast huZ
    have hu_le : (u : ℝ) * ((scale140 : ℝ) * δ31) ≤ -(d32Lo : ℝ) := by
      nlinarith [hδ31_neg, huR, show (0 : ℝ) ≤ (d32Lo : ℝ) by positivity]
    rcases lt_trichotomy v 0 with hv_neg | hv_zero | hv_pos
    · have hvZ : v ≤ -1 := Int.le_sub_one_of_lt hv_neg
      have hvR : (v : ℝ) ≤ -1 := by exact_mod_cast hvZ
      have hv_le : (v : ℝ) * ((scale140 : ℝ) * δ32) ≤ -(d32Lo : ℝ) := by
        nlinarith [hδ32_pos, hvR, show (0 : ℝ) ≤ (d32Lo : ℝ) by positivity]
      have hle : (u : ℝ) * ((scale140 : ℝ) * δ31) + (v : ℝ) * ((scale140 : ℝ) * δ32) ≤ -(d32Lo : ℝ) := by
        linarith [show (0 : ℝ) ≤ (d32Lo : ℝ) by positivity]
      exact le_trans (by linarith) (neg_le_abs _)
    · have hv0 : (v : ℝ) = 0 := by exact_mod_cast hv_zero
      rw [hv0, zero_mul, add_zero]
      exact le_trans (by linarith) (neg_le_abs _)
    · exfalso
      have hvZ : 1 ≤ v := Int.add_one_le_iff.mpr hv_pos
      have h1 : (q31 : ℤ) ≤ u * (q31 : ℤ) := by
        have := mul_le_mul_of_nonneg_right huZ hq31_pos.le
        linarith
      have h2' : (q32 : ℤ) ≤ v * (q32 : ℤ) := by
        have := mul_le_mul_of_nonneg_right hvZ hq32_pos.le
        linarith
      linarith

/-- **Stage 0 Dichotomy:** every `2^a + 2^b + 2^c = 3^x + 3^y` (`c < b < a ≤ aCap`, `y < x`)
satisfies either `a - b ≤ 54` (`Branch 1`) or `x - y ≤ 34` (`Branch 2`). -/
theorem step0_branch_dichotomy {a b c x y : ℕ} (hcb : c < b) (hba : b < a) (hyx : y < x)
    (ha_cap : a ≤ aCap) (h : 2 ^ a + 2 ^ b + 2 ^ c = 3 ^ x + 3 ^ y) :
    (3 ^ y ≤ 2 ^ (b + 1) ∧ a - b ≤ 54) ∨ (2 ^ (b + 1) < 3 ^ y ∧ x - y ≤ 34) := by
  have hlow := step0_linear_form_lower_bound (a := a) (x := x) (by omega) ha_cap
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have h3x_pos : (0 : ℝ) < (3 : ℝ) ^ x := by positivity
  have hlog_sub := abs_log_sub_log_le h2a_pos h3x_pos
  have hdiff_eq : |(a : ℝ) * Real.log 2 - (x : ℝ) * Real.log 3| = |Real.log ((2 : ℝ) ^ a) - Real.log ((3 : ℝ) ^ x)| := by
    rw [Real.log_pow, Real.log_pow, abs_sub_comm]
  rw [hdiff_eq] at hlow
  have hz : (2 : ℝ) ^ a + (2 : ℝ) ^ b + (2 : ℝ) ^ c = (3 : ℝ) ^ x + (3 : ℝ) ^ y := by exact_mod_cast h
  have h2bc_lt : 2 ^ b + 2 ^ c < 2 ^ (b + 1) := by
    have hlt : 2 ^ c < 2 ^ b := Nat.pow_lt_pow_right (by decide) hcb
    rw [pow_succ']
    omega
  by_cases hcmp : 3 ^ y ≤ 2 ^ (b + 1)
  · left
    refine ⟨hcmp, ?_⟩
    by_contra hd55
    have hd_ge : 55 ≤ a - b := by omega
    have hsplit : 2 ^ a = 2 ^ (b + 1) * 2 ^ (a - (b + 1)) := by
      rw [← pow_add]; congr 1; omega
    have h54_pow : 2 ^ 54 ≤ 2 ^ (a - (b + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hgapR : |(3 : ℝ) ^ x - (2 : ℝ) ^ a| ≤ (2 : ℝ) ^ (b + 1) := by
      have hsubR : (3 : ℝ) ^ x - (2 : ℝ) ^ a = ((2 : ℝ) ^ b + (2 : ℝ) ^ c) - (3 : ℝ) ^ y := by linarith
      rw [hsubR]
      have h1 : (0 : ℝ) ≤ (3 : ℝ) ^ y := by positivity
      have h2' : (0 : ℝ) ≤ (2 : ℝ) ^ b + (2 : ℝ) ^ c := by positivity
      have h3' : (3 : ℝ) ^ y ≤ (2 : ℝ) ^ (b + 1) := by exact_mod_cast hcmp
      have h4' : (2 : ℝ) ^ b + (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (b + 1) := by exact_mod_cast h2bc_lt.le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h3x_ge : (2 : ℝ) ^ (b + 1) * ((2 ^ 54 : ℝ) - 1) ≤ min ((2 : ℝ) ^ a) ((3 : ℝ) ^ x) := by
      have hmin1 : (2 : ℝ) ^ a - (2 : ℝ) ^ (b + 1) ≤ (2 : ℝ) ^ a := by
        have : (0 : ℝ) ≤ (2 : ℝ) ^ (b + 1) := by positivity
        linarith
      have hmin2 : (2 : ℝ) ^ a - (2 : ℝ) ^ (b + 1) ≤ (3 : ℝ) ^ x := by
        linarith [(abs_le.mp hgapR).1]
      have h2a_ge : (2 : ℝ) ^ (b + 1) * (2 : ℝ) ^ 54 ≤ (2 : ℝ) ^ a := by
        have : 2 ^ (b + 1) * 2 ^ 54 ≤ 2 ^ a := by rw [hsplit]; exact Nat.mul_le_mul_left _ h54_pow
        exact_mod_cast this
      exact le_min (by linarith) (by linarith)
    have hmin_pos : (0 : ℝ) < (2 : ℝ) ^ (b + 1) * ((2 ^ 54 : ℝ) - 1) := by positivity
    have hlog_ub : |Real.log ((2 : ℝ) ^ a) - Real.log ((3 : ℝ) ^ x)| ≤ 1 / ((2 ^ 54 : ℝ) - 1) := by
      calc |Real.log ((2 : ℝ) ^ a) - Real.log ((3 : ℝ) ^ x)|
          = |Real.log ((3 : ℝ) ^ x) - Real.log ((2 : ℝ) ^ a)| := abs_sub_comm _ _
        _ ≤ |(3 : ℝ) ^ x - (2 : ℝ) ^ a| / min ((2 : ℝ) ^ a) ((3 : ℝ) ^ x) := hlog_sub
        _ ≤ (2 : ℝ) ^ (b + 1) / ((2 : ℝ) ^ (b + 1) * ((2 ^ 54 : ℝ) - 1)) :=
            div_le_div₀ (by positivity) hgapR hmin_pos h3x_ge
        _ = 1 / ((2 ^ 54 : ℝ) - 1) := by field_simp
    have hlt_sc : (scale140 : ℝ) < ((2 ^ 54 : ℝ) - 1) * (d32Lo : ℝ) := by
      have hN : scale140 + d32Lo < 2 ^ 54 * d32Lo := by decide
      have hR : (scale140 : ℝ) + (d32Lo : ℝ) < (2 : ℝ) ^ 54 * (d32Lo : ℝ) := by exact_mod_cast hN
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_ub (by positivity : (0 : ℝ) ≤ scale140)
    have hmul' : (d32Lo : ℝ) ≤ (scale140 : ℝ) / ((2 ^ 54 : ℝ) - 1) := by
      linarith [hlow, hmul, show (scale140 : ℝ) * (1 / ((2 ^ 54 : ℝ) - 1)) =
        (scale140 : ℝ) / ((2 ^ 54 : ℝ) - 1) by ring]
    rw [le_div_iff₀ (by positivity)] at hmul'
    linarith
  · right
    have hgt : 2 ^ (b + 1) < 3 ^ y := Nat.lt_of_not_ge hcmp
    refine ⟨hgt, ?_⟩
    by_contra he35
    have he_ge : 35 ≤ x - y := by omega
    have h3x_split : 3 ^ x = 3 ^ y * 3 ^ (x - y) := by rw [← pow_add]; congr 1; omega
    have h35_pow : 3 ^ 35 ≤ 3 ^ (x - y) := Nat.pow_le_pow_right (by decide) he_ge
    have h2bc_lt3y : 2 ^ b + 2 ^ c < 3 ^ y := lt_trans h2bc_lt hgt
    have h3x_lt_2a : 3 ^ x < 2 ^ a := by
      have h2bc_pos : 0 < 2 ^ b + 2 ^ c := by positivity
      omega
    have hgapR : |(3 : ℝ) ^ x - (2 : ℝ) ^ a| ≤ (3 : ℝ) ^ y := by
      have hsub : (2 : ℝ) ^ a - (3 : ℝ) ^ x = (3 : ℝ) ^ y - ((2 : ℝ) ^ b + (2 : ℝ) ^ c) := by linarith
      rw [abs_sub_comm, hsub]
      have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ b + (2 : ℝ) ^ c := by positivity
      have h2' : (2 : ℝ) ^ b + (2 : ℝ) ^ c ≤ (3 : ℝ) ^ y := by exact_mod_cast h2bc_lt3y.le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hmin_ge : (3 : ℝ) ^ x ≤ min ((2 : ℝ) ^ a) ((3 : ℝ) ^ x) :=
      le_min (by exact_mod_cast h3x_lt_2a.le) le_rfl
    have hlog_ub : |Real.log ((2 : ℝ) ^ a) - Real.log ((3 : ℝ) ^ x)| ≤ 1 / (3 : ℝ) ^ 35 := by
      calc |Real.log ((2 : ℝ) ^ a) - Real.log ((3 : ℝ) ^ x)|
          = |Real.log ((3 : ℝ) ^ x) - Real.log ((2 : ℝ) ^ a)| := abs_sub_comm _ _
        _ ≤ |(3 : ℝ) ^ x - (2 : ℝ) ^ a| / min ((2 : ℝ) ^ a) ((3 : ℝ) ^ x) := hlog_sub
        _ ≤ (3 : ℝ) ^ y / (3 : ℝ) ^ x := div_le_div₀ (by positivity) hgapR h3x_pos hmin_ge
        _ = 1 / (3 : ℝ) ^ (x - y) := by
            have hR : (3 : ℝ) ^ x = (3 : ℝ) ^ y * (3 : ℝ) ^ (x - y) := by exact_mod_cast h3x_split
            rw [hR]; field_simp
        _ ≤ 1 / (3 : ℝ) ^ 35 := by
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast h35_pow)
    have hlt_sc : (scale140 : ℝ) < (3 : ℝ) ^ 35 * (d32Lo : ℝ) := by
      exact_mod_cast (by decide : scale140 < 3 ^ 35 * d32Lo)
    have hmul := mul_le_mul_of_nonneg_left hlog_ub (by positivity : (0 : ℝ) ≤ scale140)
    have hmul' : (d32Lo : ℝ) ≤ (scale140 : ℝ) / (3 : ℝ) ^ 35 := by
      linarith [hlow, hmul, show (scale140 : ℝ) * (1 / (3 : ℝ) ^ 35) =
        (scale140 : ℝ) / (3 : ℝ) ^ 35 by ring]
    rw [le_div_iff₀ (by positivity)] at hmul'
    linarith

/-! ## 4. Stage 1+2 `43`-case pure-integer Hensel + Baker–Davenport certificates -/

def qB1 : ℕ := 206745572560704147
def pB1 : ℕ := 130441933147714940
def qB2A : ℕ := 130441933147714940
def pB2A : ℕ := 206745572560704147
def qB2B : ℕ := 267118416222671843
def pB2B : ℕ := 423372672964960618

def branch1Certs : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (2, 75, 2396200584760769128, 302876789327098431),
    (4, 38, 544933801423996752, 533176554682145738),
    (6, 25, 5427874359607254818, 785569299658007890),
    (8, 19, 3594387033032728906, 1044269142251653402),
    (10, 15, 7194403686852652104, 1304603019075995099),
    (12, 13, 4336342365184433084, 1565349136483920837),
    (14, 12, 6534581847344215810, 1826198549797212651),
    (16, 12, 3069592044849127068, 2087073801861460445),
    (18, 12, 5896292577287132798, 2347955514537481961),
    (20, 12, 7401670199940769600, 2608838842424208793),
    (22, 12, 6433585463459660592, 2869722574117222224),
    (24, 12, 1385260441893714452, 3130606406762032949),
    (26, 12, 7712667741116186974, 3391490264644807100),
    (28, 12, 3548875813772176296, 3652374128837072989),
    (30, 12, 40558296816890732, 3913257994606711867),
    (32, 12, 6023048880890637844, 4174141860770693997),
    (34, 12, 1869830210447235690, 4435025727033261939),
    (36, 12, 318303293909989598, 4695909593320476335),
    (38, 12, 740380704198412954, 4956793459613852344),
    (40, 12, 5453329857126643884, 5217677325908768756),
    (42, 12, 5841854231629352036, 5478561192204070269),
    (44, 12, 7514166330870777622, 5739445058499468057),
    (46, 12, 1183242384820242468, 6000328924794889914),
    (48, 12, 6352873225180264910, 6261212791090317789),
    (50, 12, 5489826738451814644, 6522096657385747167),
    (52, 12, 7123130242135855944, 6782980523681176922),
    (54, 12, 5628153828859918928, 7043864389976606770) ]

def branch2Certs : List (ℕ × ℕ × ℕ × ℕ × Bool × ℕ) :=
  [ (2, 1, 50, 0, false, 433318722474813371),
    (3, 2, 34, 0, true, 1284133033000293250),
    (4, 1, 25, 2452871588858389782, false, 829291373569513177),
    (5, 2, 20, 0, false, 1034500709598464785),
    (6, 1, 17, 0, false, 1240731403780324697),
    (7, 2, 15, 230013111287384775, false, 1447305036694462041),
    (8, 1, 13, 2529919585313630300, false, 1653993261112081463),
    (9, 2, 12, 25225396759155650, false, 1860719713740833559),
    (10, 1, 10, 0, false, 2067458912559176216),
    (11, 2, 10, 0, false, 2274202360491120639),
    (12, 1, 9, 4015212628482196946, false, 2480947224836907753),
    (13, 2, 8, 0, false, 2687692561325380609),
    (14, 1, 8, 0, false, 2894438055195275184),
    (15, 2, 8, 2264646080377279773, false, 3101183601525702161),
    (16, 1, 8, 2620651866955571576, false, 3307929165342979772),
    (17, 2, 8, 3972714985723436308, true, 7197335443388455692),
    (18, 1, 8, 0, false, 3721420306578420587),
    (19, 2, 8, 0, false, 3928165878815294107),
    (20, 1, 8, 4143450539943774030, false, 4134911451268054711),
    (21, 2, 8, 0, false, 4341657023792777677),
    (22, 1, 8, 0, false, 4548402596341488097),
    (23, 2, 8, 3648653476017518595, false, 4755148168898194335),
    (24, 1, 8, 3386983731016559444, false, 4961893741457565846),
    (25, 2, 8, 467418260091988726, false, 5168639314017825781),
    (26, 1, 8, 0, false, 5375384886578381857),
    (27, 2, 8, 0, false, 5582130459139036647),
    (28, 1, 8, 3065743872075868554, false, 5788876031699724342),
    (29, 2, 8, 0, false, 5995621604260423005),
    (30, 1, 8, 0, false, 6202367176821125324),
    (31, 2, 8, 95079861730444409, false, 6409112749381828862),
    (32, 1, 8, 4184623747056764400, false, 6615858321942532806),
    (33, 2, 8, 119738127360115816, false, 6822603894503236885),
    (34, 1, 8, 0, false, 7029349467063941009) ]

def natAbsSub (x y : ℕ) : ℕ := if x ≤ y then y - x else x - y

def checkB1Entry (ent : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (d, nD, uD, rD) := ent
  let m3 := 3 ^ 40
  (aCap < uD) && (uD < 2 * 3 ^ 39) &&
  (((powMod 2 uD m3 * (2 ^ d + 1) + 1) % m3) == 0) &&
  let eps := logSuccDivBounds (2 ^ d) nD
  let muLo := d * log2LoVal + eps.1
  let muHi := d * log2HiVal + eps.2
  let deltaB1 := max (natAbsSub (qB1 * log2LoVal) (pB1 * log3HiVal))
                     (natAbsSub (qB1 * log2HiVal) (pB1 * log3LoVal))
  let posCase := rD * log3HiVal < qB1 * muLo
  let negCase := qB1 * muHi < rD * log3LoVal
  let diffLo := if posCase then qB1 * muLo - rD * log3HiVal else rD * log3LoVal - qB1 * muHi
  let diffHi := if posCase then qB1 * muHi - rD * log3LoVal else rD * log3HiVal - qB1 * muLo
  (posCase || negCase) &&
  (2 * diffHi ≤ log3LoVal) &&
  (aCap * deltaB1 < diffLo) &&
  let margin := diffLo - aCap * deltaB1
  (qB1 * 3 ^ 39 * log3HiVal < (3 ^ 350 - 3 ^ 39) * margin)

def checkB1Domain : Bool :=
  (List.range 27).all (fun k => branch1Certs.any (fun ent => ent.1 == 2 * (k + 1)))

def checkB2Entry (ent : ℕ × ℕ × ℕ × ℕ × Bool × ℕ) : Bool :=
  let (e, c, nE, uE, useB, rE) := ent
  let m2 := 2 ^ 64
  let oddQ := (3 ^ e + 1) / (2 ^ c)
  let henselOk :=
    if (oddQ % 8 == 1) || (oddQ % 8 == 3) then
      (aCap < uE) && (uE < 2 ^ 62) && (((powMod 3 uE m2 * oddQ) % m2) == 1)
    else true
  (c == (if e % 2 == 0 then 1 else 2)) &&
  (2 ^ c * oddQ == 3 ^ e + 1) &&
  henselOk &&
  let qVal := if useB then qB2B else qB2A
  let pVal := if useB then pB2B else pB2A
  let dHi := max (natAbsSub (qVal * log3LoVal) (pVal * log2HiVal))
                 (natAbsSub (qVal * log3HiVal) (pVal * log2LoVal))
  let eps := logSuccDivBounds (3 ^ e) nE
  let muLo := e * log3LoVal + eps.1
  let muHi := e * log3HiVal + eps.2
  let posCase := rE * log2HiVal < qVal * muLo
  let negCase := qVal * muHi < rE * log2LoVal
  let diffLo := if posCase then qVal * muLo - rE * log2HiVal else rE * log2LoVal - qVal * muHi
  let diffHi := if posCase then qVal * muHi - rE * log2LoVal else rE * log2HiVal - qVal * muLo
  (posCase || negCase) &&
  (2 * diffHi ≤ log2LoVal) &&
  (aCap * dHi < diffLo) &&
  let margin := diffLo - aCap * dHi
  (qVal * (2 ^ 65 + 4) * scale140 < (3 ^ 350 - (2 ^ 65 + 4)) * margin)

def checkB2Domain : Bool :=
  (List.range 33).all (fun idx => branch2Certs.any (fun ent => ent.1 == idx + 2))

set_option maxRecDepth 400000 in
theorem checkB1_dom_ok : checkB1Domain = true := by decide

set_option maxRecDepth 400000 in
theorem checkB2_dom_ok : checkB2Domain = true := by decide

set_option exponentiation.threshold 512 in
set_option maxRecDepth 800000 in
set_option maxHeartbeats 800000 in
theorem checkB1_0_ok : (branch1Certs.take 9).all checkB1Entry = true := by decide

set_option exponentiation.threshold 512 in
set_option maxRecDepth 800000 in
set_option maxHeartbeats 800000 in
theorem checkB1_1_ok : ((branch1Certs.drop 9).take 9).all checkB1Entry = true := by decide

set_option exponentiation.threshold 512 in
set_option maxRecDepth 800000 in
set_option maxHeartbeats 800000 in
theorem checkB1_2_ok : (branch1Certs.drop 18).all checkB1Entry = true := by decide

set_option exponentiation.threshold 512 in
set_option maxRecDepth 800000 in
set_option maxHeartbeats 800000 in
theorem checkB2_0_ok : (branch2Certs.take 9).all checkB2Entry = true := by decide

set_option exponentiation.threshold 512 in
set_option maxRecDepth 800000 in
set_option maxHeartbeats 800000 in
theorem checkB2_1_ok : ((branch2Certs.drop 9).take 9).all checkB2Entry = true := by decide

set_option exponentiation.threshold 512 in
set_option maxRecDepth 800000 in
set_option maxHeartbeats 800000 in
theorem checkB2_2_ok : ((branch2Certs.drop 18).take 9).all checkB2Entry = true := by decide

set_option exponentiation.threshold 512 in
set_option maxRecDepth 800000 in
set_option maxHeartbeats 800000 in
theorem checkB2_3_ok : (branch2Certs.drop 27).all checkB2Entry = true := by decide

theorem checkB1_all_ok : ∀ ent ∈ branch1Certs, checkB1Entry ent = true := by
  have h0 := checkB1_0_ok
  have h1 := checkB1_1_ok
  have h2 := checkB1_2_ok
  intro ent hmem
  have hspl : ent ∈ branch1Certs.take 9 ∨ ent ∈ (branch1Certs.drop 9).take 9 ∨
      ent ∈ branch1Certs.drop 18 := by
    rcases List.mem_append.mp (by simpa [List.take_append_drop] using hmem :
        ent ∈ branch1Certs.take 9 ++ branch1Certs.drop 9) with h | h
    · exact Or.inl h
    · right
      rcases List.mem_append.mp (by
          have h9 : (branch1Certs.drop 9).take 9 ++ (branch1Certs.drop 9).drop 9 =
              branch1Certs.drop 9 := List.take_append_drop 9 _
          rw [← h9] at h; exact h) with h' | h'
      · exact Or.inl h'
      · right; simpa [List.drop_drop] using h'
  rcases hspl with h | h | h
  · exact List.all_eq_true.mp h0 ent h
  · exact List.all_eq_true.mp h1 ent h
  · exact List.all_eq_true.mp h2 ent h

theorem checkB2_all_ok : ∀ ent ∈ branch2Certs, checkB2Entry ent = true := by
  have h0 := checkB2_0_ok
  have h1 := checkB2_1_ok
  have h2 := checkB2_2_ok
  have h3 := checkB2_3_ok
  intro ent hmem
  have hspl : ent ∈ branch2Certs.take 9 ∨ ent ∈ (branch2Certs.drop 9).take 9 ∨
      ent ∈ (branch2Certs.drop 18).take 9 ∨ ent ∈ branch2Certs.drop 27 := by
    rcases List.mem_append.mp (by simpa [List.take_append_drop] using hmem :
        ent ∈ branch2Certs.take 9 ++ branch2Certs.drop 9) with h | h
    · exact Or.inl h
    · right
      rcases List.mem_append.mp (by
          have h9 : (branch2Certs.drop 9).take 9 ++ (branch2Certs.drop 9).drop 9 =
              branch2Certs.drop 9 := List.take_append_drop 9 _
          rw [← h9] at h; exact h) with h' | h'
      · exact Or.inl h'
      · right
        rw [List.drop_drop] at h'
        rcases List.mem_append.mp (by
            have h9 : (branch2Certs.drop 18).take 9 ++ (branch2Certs.drop 18).drop 9 =
                branch2Certs.drop 18 := List.take_append_drop 9 _
            rw [← h9] at h'; exact h') with h'' | h''
        · exact Or.inl h''
        · right; simpa [List.drop_drop] using h''
  rcases hspl with h | h | h | h
  · exact List.all_eq_true.mp h0 ent h
  · exact List.all_eq_true.mp h1 ent h
  · exact List.all_eq_true.mp h2 ent h
  · exact List.all_eq_true.mp h3 ent h

private theorem two_pow_even_mod_three (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; omega

private theorem abs_scaled_sub_le_of_bounds {x y : ℝ} {xLo xHi yLo yHi : ℕ}
    (hx1 : (xLo : ℝ) ≤ x) (hx2 : x ≤ (xHi : ℝ))
    (hy1 : (yLo : ℝ) ≤ y) (hy2 : y ≤ (yHi : ℝ)) :
    |x - y| ≤ (max (natAbsSub xLo yHi) (natAbsSub xHi yLo) : ℝ) := by
  have h1 : x - y ≤ (natAbsSub xHi yLo : ℝ) := by
    unfold natAbsSub
    split_ifs with h
    · have : (xHi : ℝ) ≤ (yLo : ℝ) := by exact_mod_cast h
      linarith
    · have hsub : yLo ≤ xHi := Nat.le_of_not_ge h
      rw [Nat.cast_sub hsub]
      linarith
  have h2 : -(natAbsSub xLo yHi : ℝ) ≤ x - y := by
    unfold natAbsSub
    split_ifs with h
    · rw [Nat.cast_sub h]
      linarith
    · have : (yHi : ℝ) ≤ (xLo : ℝ) := by exact_mod_cast Nat.le_of_not_ge h
      linarith
  exact abs_le.mpr ⟨le_trans (neg_le_neg (by exact_mod_cast Nat.le_max_left _ _)) h2,
    le_trans h1 (by exact_mod_cast Nat.le_max_right _ _)⟩

private theorem baker_davenport_int_shift {K : ℤ} {R D H : ℝ}
    (hD_pos : 0 < D) (hR_gt : D ≤ |R|) (hhalf : 2 * |R| ≤ H) :
    D ≤ |(K : ℝ) * H + R| := by
  rcases eq_or_ne K 0 with rfl | hKne
  · simpa using hR_gt
  · have hKabs : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hKne
    have h1 : |R| ≤ H - |R| := by linarith
    have h2 : H - |R| ≤ |(K : ℝ) * H| - |R| := by
      have hH_nn : 0 ≤ H := by linarith [abs_nonneg R]
      rw [abs_mul, abs_of_nonneg hH_nn]
      nlinarith
    have htri : |(K : ℝ) * H| - |R| ≤ |(K : ℝ) * H + R| := by
      have := abs_sub_abs_le_abs_sub ((K : ℝ) * H) (-R)
      simpa [abs_neg, sub_neg_eq_add] using this
    linarith

set_option maxHeartbeats 400000 in
private lemma gap_squeeze_contra {A B E P margin coeff : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hE0 : 0 ≤ E) (hEP : E < P) (hPA : P ≤ A)
    (hgap : |A - B| ≤ E) (hm : 0 ≤ coeff)
    (hΛ : margin ≤ coeff * |Real.log B - Real.log A|)
    (hstrict : coeff * E < (P - E) * margin) : False := by
  have hPE : 0 < P - E := sub_pos.mpr hEP
  have hBmin : P - E ≤ B := by
    have h2 := (abs_le.mp hgap).2
    linarith
  have hmin : P - E ≤ min A B := le_min (le_trans (sub_le_self _ hE0) hPA) hBmin
  have hlog : |Real.log B - Real.log A| ≤ E / (P - E) := by
    calc |Real.log B - Real.log A|
        ≤ |B - A| / min A B := abs_log_sub_log_le hA hB
      _ = |A - B| / min A B := by rw [abs_sub_comm]
      _ ≤ E / (P - E) := div_le_div₀ hE0 hgap hPE hmin
  have hcomb : margin * (P - E) ≤ coeff * E := by
    have h1 := le_trans hΛ (mul_le_mul_of_nonneg_left hlog hm)
    rw [show coeff * (E / (P - E)) = (coeff * E) / (P - E) by ring, le_div_iff₀ hPE] at h1
    exact h1
  linarith

private theorem branch1_collapse {a b c x y : ℕ} (hcb : c < b) (hba : b < a)
    (hy2 : 2 ≤ y) (hxy2 : y + 2 ≤ x) (ha_cap : a ≤ aCap) (hcmp : 3 ^ y ≤ 2 ^ (b + 1))
    (hd54 : a - b ≤ 54) (h : 2 ^ a + 2 ^ b + 2 ^ c = 3 ^ x + 3 ^ y) : x < 350 := by
  obtain ⟨hc1, hc2⟩ := three_two_lsb_clamp hcb hba (by omega) h
  have hd_even : (a - b) % 2 = 0 := by
    by_contra hd_odd
    have h2odd : ∀ k, (2 ^ (2 * k + 1) + 1) % 3 = 0 := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih => rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; omega
    obtain ⟨k, hk⟩ : ∃ k, a - b = 2 * k + 1 := ⟨(a - b) / 2, by omega⟩
    have h3d : 3 ∣ 2 ^ (a - b) + 1 := Nat.dvd_of_mod_eq_zero (by rw [hk]; exact h2odd k)
    have ha_split : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by rw [← pow_add]; congr 1; omega
    have h3rhs : 3 ∣ 3 ^ x + 3 ^ y := by
      have h3x : 3 ∣ 3 ^ x := dvd_pow_self 3 (by omega)
      have h3y : 3 ∣ 3 ^ y := dvd_pow_self 3 (by omega)
      exact dvd_add h3x h3y
    have h3lhs : 3 ∣ 2 ^ b * (2 ^ (a - b) + 1) + 2 ^ c := by
      have : 2 ^ b * (2 ^ (a - b) + 1) + 2 ^ c = 3 ^ x + 3 ^ y := by
        rw [← h, ha_split]; ring
      rw [this]; exact h3rhs
    have h3c : 3 ∣ 2 ^ c := (Nat.dvd_add_right (dvd_mul_of_dvd_right h3d _)).mp h3lhs
    rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl <;> norm_num at h3c
  have hd_pos : 1 ≤ a - b := by omega
  obtain ⟨k, hk⟩ : ∃ k, k < 27 ∧ a - b = 2 * (k + 1) := ⟨(a - b) / 2 - 1, by omega, by omega⟩
  have hdom := checkB1_dom_ok
  unfold checkB1Domain at hdom
  rw [List.all_eq_true] at hdom
  obtain ⟨ent, hent_mem, hent_d⟩ := List.any_eq_true.mp (hdom k (List.mem_range.mpr hk.1))
  rcases ent with ⟨d, nD, uD, rD⟩
  have hd_eq : d = a - b := by simp only [beq_iff_eq] at hent_d; omega
  subst hd_eq
  have hchk := checkB1_all_ok (a - b, nD, uD, rD) hent_mem
  have ⟨hu_gt, hu_lt, hcong⟩ : aCap < uD ∧ uD < 2 * 3 ^ 39 ∧ (2 ^ uD % 3 ^ 40 * (2 ^ (a - b) + 1) + 1) % 3 ^ 40 = 0 := by
    have hchk' := hchk
    unfold checkB1Entry at hchk'
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hchk'
    rcases hchk' with ⟨hu1, hu2, hcg, _⟩
    rw [powMod_eq _ _ _ (by omega)] at hcg
    exact ⟨hu1, hu2, hcg⟩
  have hy_le39 : y ≤ 39 := by
    by_contra hy40
    have h3y40 : 3 ^ 40 ∣ 3 ^ y := Nat.pow_dvd_pow 3 (by omega)
    have h3rhs : 3 ^ 40 ∣ 3 ^ x + 3 ^ y :=
      dvd_add (Nat.pow_dvd_pow 3 (by omega)) h3y40
    have ha_split : 2 ^ a + 2 ^ b + 2 ^ c = 2 ^ c * (2 ^ (b - c) * (2 ^ (a - b) + 1) + 1) := by
      have ha1 : 2 ^ a = 2 ^ c * (2 ^ (b - c) * 2 ^ (a - b)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hb1 : 2 ^ b = 2 ^ c * 2 ^ (b - c) := by rw [← pow_add]; congr 1; omega
      rw [ha1, hb1]; ring
    rw [← h, ha_split] at h3rhs
    have hcop2 : Nat.Coprime (2 ^ c) (3 ^ 40) := (by decide : Nat.Coprime 2 3).pow c 40
    have hdvd_bc : 3 ^ 40 ∣ 2 ^ (b - c) * (2 ^ (a - b) + 1) + 1 :=
      hcop2.symm.dvd_of_dvd_mul_left h3rhs
    have hdvd_u : 3 ^ 40 ∣ 2 ^ uD % 3 ^ 40 * (2 ^ (a - b) + 1) + 1 := Nat.dvd_of_mod_eq_zero hcong
    have hdvd_u' : 3 ^ 40 ∣ 2 ^ uD * (2 ^ (a - b) + 1) + 1 := by
      have hmod_eq : (2 ^ uD % 3 ^ 40 * (2 ^ (a - b) + 1) + 1) % 3 ^ 40 =
          (2 ^ uD * (2 ^ (a - b) + 1) + 1) % 3 ^ 40 := by
        rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
      exact Nat.dvd_of_mod_eq_zero (hmod_eq.symm.trans (Nat.mod_eq_zero_of_dvd hdvd_u))
    have hbc_lt : b - c < uD := by omega
    set δ : ℕ := uD - (b - c)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < 2 * 3 ^ 39 := by omega
    have hu_split : 2 ^ uD = 2 ^ (b - c) * 2 ^ δ := by rw [← pow_add]; congr 1; omega
    have hdiff_dvd : (3 : ℤ) ^ 40 ∣ (2 : ℤ) ^ (b - c) * ((2 : ℤ) ^ δ - 1) * (2 ^ (a - b) + 1) := by
      have h1 : (3 : ℤ) ^ 40 ∣ (2 : ℤ) ^ (b - c) * (2 ^ (a - b) + 1) + 1 := by exact_mod_cast hdvd_bc
      have h2 : (3 : ℤ) ^ 40 ∣ (2 : ℤ) ^ uD * (2 ^ (a - b) + 1) + 1 := by exact_mod_cast hdvd_u'
      have hsub := dvd_sub h2 h1
      have hZ_split : (2 : ℤ) ^ uD = (2 : ℤ) ^ (b - c) * (2 : ℤ) ^ δ := by exact_mod_cast hu_split
      have heq : ((2 : ℤ) ^ uD * (2 ^ (a - b) + 1) + 1) -
          ((2 : ℤ) ^ (b - c) * (2 ^ (a - b) + 1) + 1) =
          (2 : ℤ) ^ (b - c) * ((2 : ℤ) ^ δ - 1) * (2 ^ (a - b) + 1) := by
        rw [hZ_split]; ring
      rwa [heq] at hsub
    have hdiffN : 3 ^ 40 ∣ 2 ^ (b - c) * (2 ^ δ - 1) * (2 ^ (a - b) + 1) := by
      have h1le : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
      rw [← Int.natCast_dvd_natCast]
      push_cast [Nat.cast_sub h1le]
      exact hdiff_dvd
    have hcop_bc : Nat.Coprime (2 ^ (b - c)) (3 ^ 40) := (by decide : Nat.Coprime 2 3).pow (b - c) 40
    have hcop_d : Nat.Coprime (2 ^ (a - b) + 1) (3 ^ 40) := by
      have hm : (2 ^ (a - b) + 1) % 3 = 2 := by
        rw [hk.2, show 2 * (k + 1) = 2 * (k + 1) by rfl, Nat.add_mod, two_pow_even_mod_three]
      have hndvd3 : ¬ (3 ∣ 2 ^ (a - b) + 1) := by omega
      exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hndvd3).symm.pow_right 40
    have hdvd1 : 3 ^ 40 ∣ 2 ^ (b - c) * (2 ^ δ - 1) := hcop_d.symm.dvd_of_dvd_mul_right hdiffN
    have hdvd2 : 3 ^ 40 ∣ 2 ^ δ - 1 := by
      rw [mul_comm] at hdvd1
      exact hcop_bc.symm.dvd_of_dvd_mul_right hdvd1
    have hmod_δ : (2 ^ δ - 1) % 3 ^ 40 = 0 := Nat.mod_eq_zero_of_dvd hdvd2
    have hδ_mod1 : 2 ^ δ % 3 ^ 40 = 1 := by
      have h1le : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
      have h1lt : 1 < 3 ^ 40 := by decide
      omega
    exact two_pow_mod_three_40_ne_one hδ_pos hδ_lt hδ_mod1
  have ⟨hposneg, hhalf, hmargin_pos, hcoll⟩ :
      (rD * log3HiVal < qB1 * ((a - b) * log2LoVal + (logSuccDivBounds (2 ^ (a - b)) nD).1) ∨
        qB1 * ((a - b) * log2HiVal + (logSuccDivBounds (2 ^ (a - b)) nD).2) < rD * log3LoVal) ∧
      2 * (if rD * log3HiVal < qB1 * ((a - b) * log2LoVal + (logSuccDivBounds (2 ^ (a - b)) nD).1) then
          qB1 * ((a - b) * log2HiVal + (logSuccDivBounds (2 ^ (a - b)) nD).2) - rD * log3LoVal
        else rD * log3HiVal - qB1 * ((a - b) * log2LoVal + (logSuccDivBounds (2 ^ (a - b)) nD).1)) ≤
        log3LoVal ∧
      aCap * max (natAbsSub (qB1 * log2LoVal) (pB1 * log3HiVal))
                 (natAbsSub (qB1 * log2HiVal) (pB1 * log3LoVal)) <
        (if rD * log3HiVal < qB1 * ((a - b) * log2LoVal + (logSuccDivBounds (2 ^ (a - b)) nD).1) then
          qB1 * ((a - b) * log2LoVal + (logSuccDivBounds (2 ^ (a - b)) nD).1) - rD * log3HiVal
        else rD * log3LoVal - qB1 * ((a - b) * log2HiVal + (logSuccDivBounds (2 ^ (a - b)) nD).2)) ∧
      qB1 * 3 ^ 39 * log3HiVal < (3 ^ 350 - 3 ^ 39) *
        ((if rD * log3HiVal < qB1 * ((a - b) * log2LoVal + (logSuccDivBounds (2 ^ (a - b)) nD).1) then
            qB1 * ((a - b) * log2LoVal + (logSuccDivBounds (2 ^ (a - b)) nD).1) - rD * log3HiVal
          else rD * log3LoVal - qB1 * ((a - b) * log2HiVal + (logSuccDivBounds (2 ^ (a - b)) nD).2)) -
          aCap * max (natAbsSub (qB1 * log2LoVal) (pB1 * log3HiVal))
                     (natAbsSub (qB1 * log2HiVal) (pB1 * log3LoVal))) := by
    have hchk' := hchk
    unfold checkB1Entry at hchk'
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hchk'
    rcases hchk' with ⟨_, _, _, hp0, hh0, hm0, hc0⟩
    exact ⟨hp0, hh0, hm0, hc0⟩
  clear hchk hent_mem hent_d
  have h2 := log2_scaled_mem
  have h3 := log3_scaled_mem
  have heps := logSuccDivBounds_sound (2 ^ (a - b)) nD (Nat.one_le_two_pow)
  set epsBounds := logSuccDivBounds (2 ^ (a - b)) nD
  set mu : ℝ := Real.log ((2 : ℝ) ^ (a - b) + 1)
  have hmu_eq : mu = ((a - b : ℕ) : ℝ) * Real.log 2 +
      Real.log (((((2 ^ (a - b) : ℕ) : ℝ) + 1) / ((2 ^ (a - b) : ℕ) : ℝ))) := by
    have hp1 : (0 : ℝ) < (2 : ℝ) ^ (a - b) := pow_pos (by norm_num) _
    have hpc : ((2 ^ (a - b) : ℕ) : ℝ) = (2 : ℝ) ^ (a - b) := by rw [Nat.cast_pow, Nat.cast_ofNat]
    have hdiv_pos : (0 : ℝ) < (((2 ^ (a - b) : ℕ) : ℝ) + 1) / ((2 ^ (a - b) : ℕ) : ℝ) :=
      div_pos (by exact_mod_cast Nat.succ_pos _) (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (a - b)))
    dsimp [mu]
    rw [← Real.log_pow, ← Real.log_mul hp1.ne' hdiv_pos.ne']
    congr 1
    rw [hpc, mul_div_cancel₀ _ hp1.ne']
  have hmu_sc : (((a - b) * log2LoVal + epsBounds.1 : ℕ) : ℝ) ≤ (scale140 : ℝ) * mu ∧
      (scale140 : ℝ) * mu ≤ (((a - b) * log2HiVal + epsBounds.2 : ℕ) : ℝ) := by
    rw [hmu_eq, mul_add]
    have h1 := mul_le_mul_of_nonneg_left h2.1 (by positivity : (0 : ℝ) ≤ ((a - b : ℕ) : ℝ))
    have h2' := mul_le_mul_of_nonneg_left h2.2 (by positivity : (0 : ℝ) ≤ ((a - b : ℕ) : ℝ))
    have hc1 : (((a - b) * log2LoVal + epsBounds.1 : ℕ) : ℝ) =
        ((a - b : ℕ) : ℝ) * (log2LoVal : ℝ) + (epsBounds.1 : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul]
    have hc2 : (((a - b) * log2HiVal + epsBounds.2 : ℕ) : ℝ) =
        ((a - b : ℕ) : ℝ) * (log2HiVal : ℝ) + (epsBounds.2 : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul]
    rw [hc1, hc2]
    exact ⟨by linarith [heps.1], by linarith [heps.2]⟩
  set deltaB1 : ℕ := max (natAbsSub (qB1 * log2LoVal) (pB1 * log3HiVal))
                          (natAbsSub (qB1 * log2HiVal) (pB1 * log3LoVal))
  have hdelta_ub : |(scale140 : ℝ) * ((qB1 : ℝ) * Real.log 2 - (pB1 : ℝ) * Real.log 3)| ≤ (deltaB1 : ℝ) := by
    have hdiff : (scale140 : ℝ) * ((qB1 : ℝ) * Real.log 2 - (pB1 : ℝ) * Real.log 3) =
        (qB1 : ℝ) * ((scale140 : ℝ) * Real.log 2) - (pB1 : ℝ) * ((scale140 : ℝ) * Real.log 3) := by ring
    have hx1 : ((qB1 * log2LoVal : ℕ) : ℝ) ≤ (qB1 : ℝ) * ((scale140 : ℝ) * Real.log 2) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h2.1 (by positivity)
    have hx2 : (qB1 : ℝ) * ((scale140 : ℝ) * Real.log 2) ≤ ((qB1 * log2HiVal : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h2.2 (by positivity)
    have hy1 : ((pB1 * log3LoVal : ℕ) : ℝ) ≤ (pB1 : ℝ) * ((scale140 : ℝ) * Real.log 3) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h3.1 (by positivity)
    have hy2 : (pB1 : ℝ) * ((scale140 : ℝ) * Real.log 3) ≤ ((pB1 * log3HiVal : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h3.2 (by positivity)
    rw [hdiff]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 : -((natAbsSub (qB1 * log2LoVal) (pB1 * log3HiVal) : ℕ) : ℝ) ≤
          ((qB1 * log2LoVal : ℕ) : ℝ) - ((pB1 * log3HiVal : ℕ) : ℝ) := by
        unfold natAbsSub; split_ifs with h
        · rw [Nat.cast_sub h]; linarith
        · have : ((pB1 * log3HiVal : ℕ) : ℝ) ≤ ((qB1 * log2LoVal : ℕ) : ℝ) := by exact_mod_cast (Nat.le_of_not_ge h)
          linarith
      have h2' : ((natAbsSub (qB1 * log2LoVal) (pB1 * log3HiVal) : ℕ) : ℝ) ≤ (deltaB1 : ℝ) := by
        exact_mod_cast Nat.le_max_left _ _
      linarith
    · have h1 : ((qB1 * log2HiVal : ℕ) : ℝ) - ((pB1 * log3LoVal : ℕ) : ℝ) ≤
          ((natAbsSub (qB1 * log2HiVal) (pB1 * log3LoVal) : ℕ) : ℝ) := by
        unfold natAbsSub; split_ifs with h
        · have : ((qB1 * log2HiVal : ℕ) : ℝ) ≤ ((pB1 * log3LoVal : ℕ) : ℝ) := by exact_mod_cast h
          linarith
        · rw [Nat.cast_sub (Nat.le_of_not_ge h)]
      have h2' : ((natAbsSub (qB1 * log2HiVal) (pB1 * log3LoVal) : ℕ) : ℝ) ≤ (deltaB1 : ℝ) := by
        exact_mod_cast Nat.le_max_right _ _
      linarith
  set muLo := (a - b) * log2LoVal + epsBounds.1
  set muHi := (a - b) * log2HiVal + epsBounds.2
  set diffLo : ℕ := if rD * log3HiVal < qB1 * muLo then qB1 * muLo - rD * log3HiVal else rD * log3LoVal - qB1 * muHi
  set diffHi : ℕ := if rD * log3HiVal < qB1 * muLo then qB1 * muHi - rD * log3LoVal else rD * log3HiVal - qB1 * muLo
  have hm1_nat : muLo ≤ muHi := Nat.add_le_add
    (Nat.mul_le_mul_left _ (by decide : log2LoVal ≤ log2HiVal))
    (by exact_mod_cast le_trans heps.1 heps.2)
  have hl3_nat : log3LoVal ≤ log3HiVal := by decide
  have hR_bounds : (diffLo : ℝ) ≤ |(scale140 : ℝ) * ((qB1 : ℝ) * mu - (rD : ℝ) * Real.log 3)| ∧
      |(scale140 : ℝ) * ((qB1 : ℝ) * mu - (rD : ℝ) * Real.log 3)| ≤ (diffHi : ℝ) := by
    have hmul_eq : (scale140 : ℝ) * ((qB1 : ℝ) * mu - (rD : ℝ) * Real.log 3) =
        (qB1 : ℝ) * ((scale140 : ℝ) * mu) - (rD : ℝ) * ((scale140 : ℝ) * Real.log 3) := by ring
    rw [hmul_eq]
    rcases hposneg with hpos | hneg
    · have hpos_val : (0 : ℝ) < (qB1 : ℝ) * ((scale140 : ℝ) * mu) - (rD : ℝ) * ((scale140 : ℝ) * Real.log 3) := by
        have h1 : (qB1 : ℝ) * (muLo : ℝ) ≤ (qB1 : ℝ) * ((scale140 : ℝ) * mu) :=
          mul_le_mul_of_nonneg_left hmu_sc.1 (by positivity)
        have h2' : (rD : ℝ) * ((scale140 : ℝ) * Real.log 3) ≤ (rD : ℝ) * (log3HiVal : ℝ) :=
          mul_le_mul_of_nonneg_left h3.2 (by positivity)
        have hltR : (rD : ℝ) * (log3HiVal : ℝ) < (qB1 : ℝ) * (muLo : ℝ) := by exact_mod_cast hpos
        linarith
      rw [abs_of_pos hpos_val]
      dsimp only [diffLo, diffHi]
      rw [if_pos hpos, if_pos hpos]
      have hsub1 : rD * log3HiVal ≤ qB1 * muLo := hpos.le
      have hsub2 : rD * log3LoVal ≤ qB1 * muHi :=
        le_trans (Nat.mul_le_mul_left rD hl3_nat) (le_trans hsub1 (Nat.mul_le_mul_left qB1 hm1_nat))
      rw [Nat.cast_sub hsub1, Nat.cast_sub hsub2, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      have hq1 := mul_le_mul_of_nonneg_left hmu_sc.1 (by positivity : (0 : ℝ) ≤ qB1)
      have hq2 := mul_le_mul_of_nonneg_left hmu_sc.2 (by positivity : (0 : ℝ) ≤ qB1)
      have hr1 := mul_le_mul_of_nonneg_left h3.1 (by positivity : (0 : ℝ) ≤ rD)
      have hr2 := mul_le_mul_of_nonneg_left h3.2 (by positivity : (0 : ℝ) ≤ rD)
      exact ⟨by linarith, by linarith⟩
    · have hnot_pos : ¬ (rD * log3HiVal < qB1 * muLo) := by
        have hq : qB1 * muLo ≤ qB1 * muHi := Nat.mul_le_mul_left qB1 hm1_nat
        have hr : rD * log3LoVal ≤ rD * log3HiVal := Nat.mul_le_mul_left rD hl3_nat
        exact Nat.not_lt.mpr (le_trans (le_trans hq hneg.le) hr)
      have hneg_val : (qB1 : ℝ) * ((scale140 : ℝ) * mu) - (rD : ℝ) * ((scale140 : ℝ) * Real.log 3) < 0 := by
        have h1 : (qB1 : ℝ) * ((scale140 : ℝ) * mu) ≤ (qB1 : ℝ) * (muHi : ℝ) :=
          mul_le_mul_of_nonneg_left hmu_sc.2 (by positivity)
        have h2' : (rD : ℝ) * (log3LoVal : ℝ) ≤ (rD : ℝ) * ((scale140 : ℝ) * Real.log 3) :=
          mul_le_mul_of_nonneg_left h3.1 (by positivity)
        have hltR : (qB1 : ℝ) * (muHi : ℝ) < (rD : ℝ) * (log3LoVal : ℝ) := by exact_mod_cast hneg
        linarith
      rw [abs_of_neg hneg_val]
      dsimp only [diffLo, diffHi]
      rw [if_neg hnot_pos, if_neg hnot_pos]
      have hsub1 : qB1 * muHi ≤ rD * log3LoVal := hneg.le
      have hsub2 : qB1 * muLo ≤ rD * log3HiVal :=
        le_trans (Nat.mul_le_mul_left qB1 hm1_nat) (le_trans hsub1 (Nat.mul_le_mul_left rD hl3_nat))
      rw [Nat.cast_sub hsub1, Nat.cast_sub hsub2, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      have hq1 := mul_le_mul_of_nonneg_left hmu_sc.1 (by positivity : (0 : ℝ) ≤ qB1)
      have hq2 := mul_le_mul_of_nonneg_left hmu_sc.2 (by positivity : (0 : ℝ) ≤ qB1)
      have hr1 := mul_le_mul_of_nonneg_left h3.1 (by positivity : (0 : ℝ) ≤ rD)
      have hr2 := mul_le_mul_of_nonneg_left h3.2 (by positivity : (0 : ℝ) ≤ rD)
      exact ⟨by linarith, by linarith⟩
  set Λ : ℝ := (b : ℝ) * Real.log 2 + mu - (x : ℝ) * Real.log 3
  set K : ℤ := (b : ℤ) * (pB1 : ℤ) + (rD : ℤ) - (qB1 : ℤ) * (x : ℤ)
  have hqΛ : (scale140 : ℝ) * ((qB1 : ℝ) * Λ) =
      (b : ℝ) * ((scale140 : ℝ) * ((qB1 : ℝ) * Real.log 2 - (pB1 : ℝ) * Real.log 3)) +
        ((K : ℝ) * ((scale140 : ℝ) * Real.log 3) +
          (scale140 : ℝ) * ((qB1 : ℝ) * mu - (rD : ℝ) * Real.log 3)) := by
    have hKR : (K : ℝ) = (b : ℝ) * (pB1 : ℝ) + (rD : ℝ) - (qB1 : ℝ) * (x : ℝ) := by
      dsimp [K]; push_cast; rfl
    rw [hKR]
    dsimp [Λ]
    ring
  have hdiffLo_pos : (0 : ℝ) < (diffLo : ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hmargin_pos : 0 < diffLo)
  have hhalf_diffHi : (2 : ℝ) * (diffHi : ℝ) ≤ (log3LoVal : ℝ) := by
    exact_mod_cast (hhalf : 2 * diffHi ≤ log3LoVal)
  have hshift := baker_davenport_int_shift (K := K) hdiffLo_pos hR_bounds.1
    (le_trans (mul_le_mul_of_nonneg_left hR_bounds.2 (by norm_num))
      (le_trans hhalf_diffHi h3.1))
  have hb_cap : (b : ℝ) ≤ (aCap : ℝ) := by exact_mod_cast (le_trans hba.le ha_cap)
  have hb_delta : |(b : ℝ) * ((scale140 : ℝ) * ((qB1 : ℝ) * Real.log 2 - (pB1 : ℝ) * Real.log 3))| ≤
      (aCap * deltaB1 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul hb_cap hdelta_ub (abs_nonneg _) (by positivity)
  set margin : ℕ := diffLo - aCap * deltaB1
  have hmargin_eq : (margin : ℝ) = (diffLo : ℝ) - (aCap * deltaB1 : ℝ) := by
    change ((diffLo - aCap * deltaB1 : ℕ) : ℝ) = (diffLo : ℝ) - (aCap * deltaB1 : ℝ)
    rw [Nat.cast_sub (hmargin_pos.le : aCap * deltaB1 ≤ diffLo), Nat.cast_mul]
  have hΛ_lb : (margin : ℝ) ≤ (scale140 : ℝ) * (qB1 : ℝ) * |Λ| := by
    have hsc_q : 0 ≤ (scale140 : ℝ) * (qB1 : ℝ) := by positivity
    have htri := abs_sub_abs_le_abs_sub
      ((K : ℝ) * ((scale140 : ℝ) * Real.log 3) +
        (scale140 : ℝ) * ((qB1 : ℝ) * mu - (rD : ℝ) * Real.log 3))
      (-((b : ℝ) * ((scale140 : ℝ) * ((qB1 : ℝ) * Real.log 2 - (pB1 : ℝ) * Real.log 3))))
    have hsum_eq : (K : ℝ) * ((scale140 : ℝ) * Real.log 3) +
        (scale140 : ℝ) * ((qB1 : ℝ) * mu - (rD : ℝ) * Real.log 3) -
        (-((b : ℝ) * ((scale140 : ℝ) * ((qB1 : ℝ) * Real.log 2 - (pB1 : ℝ) * Real.log 3)))) =
        (scale140 : ℝ) * ((qB1 : ℝ) * Λ) := by rw [hqΛ]; ring
    rw [hsum_eq, abs_neg] at htri
    have hmul : (scale140 : ℝ) * ((qB1 : ℝ) * Λ) = (scale140 : ℝ) * (qB1 : ℝ) * Λ := by ring
    have hb_delta' : (b : ℝ) * |(scale140 : ℝ) * ((qB1 : ℝ) * Real.log 2 - (pB1 : ℝ) * Real.log 3)| ≤
        (aCap * deltaB1 : ℝ) := by
      have hbd := hb_delta
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (b : ℝ))] at hbd
      exact hbd
    rw [hmul, abs_mul ((scale140 : ℝ) * (qB1 : ℝ)), abs_of_nonneg hsc_q] at htri
    linarith [hshift, hmargin_eq, hb_delta']
  have hΛ_eq : |Λ| = |Real.log ((2 : ℝ) ^ b * ((2 : ℝ) ^ (a - b) + 1)) - Real.log ((3 : ℝ) ^ x)| := by
    have hprod : (2 : ℝ) ^ b * ((2 : ℝ) ^ (a - b) + 1) > 0 := by positivity
    dsimp [Λ, mu]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  by_contra hx350
  have hx_ge : 350 ≤ x := Nat.le_of_not_lt hx350
  have hbd_eq : (2 : ℤ) ^ b * ((2 : ℤ) ^ (a - b) + 1) - (3 : ℤ) ^ x = (3 : ℤ) ^ y - (2 : ℤ) ^ c := by
    have ha_split : (2 : ℤ) ^ a = (2 : ℤ) ^ b * (2 : ℤ) ^ (a - b) := by
      rw [← pow_add, Nat.add_sub_of_le hba.le]
    have hzZ : (2 : ℤ) ^ a + (2 : ℤ) ^ b + (2 : ℤ) ^ c = (3 : ℤ) ^ x + (3 : ℤ) ^ y := by
      exact_mod_cast h
    rw [ha_split] at hzZ
    linarith
  have hgap_ub : |(3 : ℝ) ^ x - (2 : ℝ) ^ b * ((2 : ℝ) ^ (a - b) + 1)| ≤ ((3 ^ 39 : ℕ) : ℝ) := by
    rw [abs_sub_comm]
    have hsubR : (2 : ℝ) ^ b * ((2 : ℝ) ^ (a - b) + 1) - (3 : ℝ) ^ x = (3 : ℝ) ^ y - (2 : ℝ) ^ c := by
      exact_mod_cast hbd_eq
    rw [hsubR]
    have h3y39 : (3 : ℝ) ^ y ≤ ((3 ^ 39 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact_mod_cast Nat.pow_le_pow_right (by decide) hy_le39
    have h2c1 : (2 : ℝ) ≤ (2 : ℝ) ^ c := by exact_mod_cast (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hc1)
    have h2c4 : (2 : ℝ) ^ c ≤ 4 := by exact_mod_cast (by
      calc 2 ^ c ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hc2
        _ = 4 := by norm_num)
    have h3y0 : (0 : ℝ) ≤ (3 : ℝ) ^ y := by positivity
    have h4_le39 : (4 : ℝ) ≤ ((3 ^ 39 : ℕ) : ℝ) := (Nat.cast_le (α := ℝ)).mpr (by decide : 4 ≤ 3 ^ 39)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h39_lt_350 : 3 ^ 39 < 3 ^ 350 := Nat.pow_lt_pow_right (by decide) (by decide : 39 < 350)
  have hEP : ((3 ^ 39 : ℕ) : ℝ) < ((3 ^ 350 : ℕ) : ℝ) := (Nat.cast_lt (α := ℝ)).mpr h39_lt_350
  have hPA : ((3 ^ 350 : ℕ) : ℝ) ≤ (3 : ℝ) ^ x := by
    have hnat : 3 ^ 350 ≤ 3 ^ x := Nat.pow_le_pow_right (by decide) hx_ge
    have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
    rwa [Nat.cast_pow (m := 3) (n := x), Nat.cast_ofNat] at hcast
  have hlog_sc : (scale140 : ℝ) ≤ (log3HiVal : ℝ) := by
    exact_mod_cast (by decide : scale140 ≤ log3HiVal)
  have hcoll_R : ((qB1 * 3 ^ 39 * log3HiVal : ℕ) : ℝ) < (((3 ^ 350 - 3 ^ 39) * margin : ℕ) : ℝ) :=
    (Nat.cast_lt (α := ℝ)).mpr hcoll
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h39_lt_350.le] at hcoll_R
  have hstrict : (scale140 : ℝ) * (qB1 : ℝ) * ((3 ^ 39 : ℕ) : ℝ) <
      (((3 ^ 350 : ℕ) : ℝ) - ((3 ^ 39 : ℕ) : ℝ)) * (margin : ℝ) := by
    have hsc_le : (scale140 : ℝ) * (qB1 : ℝ) * ((3 ^ 39 : ℕ) : ℝ) ≤
        (qB1 : ℝ) * ((3 ^ 39 : ℕ) : ℝ) * (log3HiVal : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ (qB1 : ℝ) * ((3 ^ 39 : ℕ) : ℝ) := by positivity
      calc (scale140 : ℝ) * (qB1 : ℝ) * ((3 ^ 39 : ℕ) : ℝ)
          = (scale140 : ℝ) * ((qB1 : ℝ) * ((3 ^ 39 : ℕ) : ℝ)) := by ring
        _ ≤ (log3HiVal : ℝ) * ((qB1 : ℝ) * ((3 ^ 39 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hlog_sc hnonneg
        _ = (qB1 : ℝ) * ((3 ^ 39 : ℕ) : ℝ) * (log3HiVal : ℝ) := by ring
    exact lt_of_le_of_lt hsc_le hcoll_R
  rw [hΛ_eq] at hΛ_lb
  exact gap_squeeze_contra (by positivity) (by positivity) (Nat.cast_nonneg _) hEP hPA hgap_ub
    (by positivity) hΛ_lb hstrict

private theorem three_pow_odd_val' (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem three_pow_two_mul_mod8 (k : ℕ) :
    3 ^ (2 * k) % 8 = 1 ∧ 3 ^ (2 * k + 1) % 8 = 3 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    constructor
    · rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, Nat.mul_mod, ih.1]; decide
    · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, Nat.mul_mod, ih.2]; decide

set_option maxHeartbeats 400000 in
private theorem branch2_collapse {a b c x y : ℕ} (hcb : c < b) (hba : b < a)
    (hy2 : 2 ≤ y) (hxy2 : y + 2 ≤ x) (ha_cap : a ≤ aCap) (hgt : 2 ^ (b + 1) < 3 ^ y)
    (he34 : x - y ≤ 34) (h : 2 ^ a + 2 ^ b + 2 ^ c = 3 ^ x + 3 ^ y) : x < 350 := by
  obtain ⟨hc1, hc2⟩ := three_two_lsb_clamp hcb hba (by omega) h
  have hc_forced : c = (if (x - y) % 2 == 0 then 1 else 2) := by
    have h3split : 3 ^ x + 3 ^ y = 3 ^ y * (3 ^ (x - y) + 1) := by
      rw [mul_add, mul_one, ← pow_add, show y + (x - y) = x by omega]
    have h4a : 4 ∣ 2 ^ a := by rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
    have h4b : 4 ∣ 2 ^ b := by rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
    have ha4 := Nat.mod_eq_zero_of_dvd h4a
    have hb4 := Nat.mod_eq_zero_of_dvd h4b
    have hy_odd : 3 ^ y % 2 = 1 := three_pow_odd_val' y
    rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
    · have hmod4 := congrArg (· % 4) h
      rw [h3split] at hmod4
      by_cases hev : (x - y) % 2 = 0
      · simp [hev]
      · obtain ⟨k, hk⟩ : ∃ k, x - y = 2 * k + 1 := ⟨(x - y) / 2, by omega⟩
        have hm8 := (three_pow_two_mul_mod8 k).2
        rw [← hk] at hm8
        have h4d : (3 ^ (x - y) + 1) % 4 = 0 := by omega
        have hlhs4 : (2 ^ a + 2 ^ b + 2 ^ 1) % 4 = 2 := by
          rw [Nat.add_mod (2 ^ a + 2 ^ b), Nat.add_mod (2 ^ a), ha4, hb4]; decide
        have hrhs4 : (3 ^ y * (3 ^ (x - y) + 1)) % 4 = 0 := by
          rw [Nat.mul_mod, h4d]; simp
        omega
    · have h8a : 8 ∣ 2 ^ a := by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
      have h8b : 8 ∣ 2 ^ b := by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
      have ha8 := Nat.mod_eq_zero_of_dvd h8a
      have hb8 := Nat.mod_eq_zero_of_dvd h8b
      have hmod8 := congrArg (· % 8) h
      rw [h3split] at hmod8
      by_cases hev : (x - y) % 2 = 0
      · obtain ⟨k, hk⟩ : ∃ k, x - y = 2 * k := ⟨(x - y) / 2, by omega⟩
        have hm8 := (three_pow_two_mul_mod8 k).1
        rw [← hk] at hm8
        have h8d : (3 ^ (x - y) + 1) % 8 = 2 := by omega
        have hlhs8 : (2 ^ a + 2 ^ b + 2 ^ 2) % 8 = 4 := by
          rw [Nat.add_mod (2 ^ a + 2 ^ b), Nat.add_mod (2 ^ a), ha8, hb8]; decide
        have hrhs8 : (3 ^ y * (3 ^ (x - y) + 1)) % 8 = ((3 ^ y % 8) * 2) % 8 := by
          rw [Nat.mul_mod, h8d]
        have hy_ne2 : (3 ^ y % 8) % 2 = 1 := by
          have := Nat.mod_mod_of_dvd (3 ^ y) (by decide : 2 ∣ 8)
          omega
        omega
      · have hev_f : ((x - y) % 2 == 0) = false := beq_false_of_ne hev
        simp [hev_f]
  set oddQ : ℕ := (3 ^ (x - y) + 1) / 2 ^ c
  have hoddQ_mul : 2 ^ c * oddQ = 3 ^ (x - y) + 1 := by
    rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
    · have hmod2 : (3 ^ (x - y) + 1) % 2 = 0 := by have := three_pow_odd_val' (x - y); omega
      dsimp [oddQ]; omega
    · have hodd_e : (x - y) % 2 = 1 := by
        by_contra hev
        have hev' : (x - y) % 2 = 0 := by omega
        simp [hev'] at hc_forced
      obtain ⟨k, hk⟩ : ∃ k, x - y = 2 * k + 1 := ⟨(x - y) / 2, by omega⟩
      have h3o : 3 ^ (x - y) % 4 = 3 := by
        have hm8 := (three_pow_two_mul_mod8 k).2
        rw [← hk] at hm8
        omega
      dsimp [oddQ]; omega
  have hoddQ_odd : oddQ % 2 = 1 := by
    rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
    · have hev : (x - y) % 2 = 0 := by
        by_contra ho
        have h1 : ((x - y) % 2 == 0) = false := beq_false_of_ne ho
        simp [h1] at hc_forced
      obtain ⟨k, hk⟩ : ∃ k, x - y = 2 * k := ⟨(x - y) / 2, by omega⟩
      have hm8 := (three_pow_two_mul_mod8 k).1
      rw [← hk] at hm8
      omega
    · have hodd_e : (x - y) % 2 = 1 := by
        by_contra hev
        have hev' : (x - y) % 2 = 0 := by omega
        simp [hev'] at hc_forced
      obtain ⟨k, hk⟩ : ∃ k, x - y = 2 * k + 1 := ⟨(x - y) / 2, by omega⟩
      have hm8 := (three_pow_two_mul_mod8 k).2
      rw [← hk] at hm8
      omega
  have hdom := checkB2_dom_ok
  unfold checkB2Domain at hdom
  rw [List.all_eq_true] at hdom
  have he_lo : 2 ≤ x - y := by omega
  have he_idx : x - y - 2 ∈ List.range 33 := List.mem_range.mpr (by omega)
  have hdom_e := hdom (x - y - 2) he_idx
  rw [show (x - y - 2) + 2 = x - y by omega] at hdom_e
  obtain ⟨ent, hent_mem, hent_e⟩ := List.any_eq_true.mp hdom_e
  rcases ent with ⟨e, cCert, nE, uE, useB, rE⟩
  have he_eq : e = x - y := by simp only [beq_iff_eq] at hent_e; omega
  subst he_eq
  have hchk := checkB2_all_ok (x - y, cCert, nE, uE, useB, rE) hent_mem
  have ⟨hc_cert, hodd_cert, hhensel⟩ :
      cCert = (if (x - y) % 2 == 0 then 1 else 2) ∧
      2 ^ cCert * ((3 ^ (x - y) + 1) / 2 ^ cCert) = 3 ^ (x - y) + 1 ∧
      (if ((3 ^ (x - y) + 1) / 2 ^ cCert % 8 == 1 || (3 ^ (x - y) + 1) / 2 ^ cCert % 8 == 3) then
        (aCap < uE) && (uE < 2 ^ 62) && (((powMod 3 uE (2 ^ 64) * ((3 ^ (x - y) + 1) / 2 ^ cCert)) % (2 ^ 64)) == 1)
       else true) = true := by
    have hchk' := hchk
    unfold checkB2Entry at hchk'
    simp only [Bool.and_eq_true, and_assoc] at hchk'
    rcases hchk' with ⟨hc0, ho0, hh0, _⟩
    simp only [beq_iff_eq] at ho0
    have hc0' : cCert = (if (x - y) % 2 == 0 then 1 else 2) := by
      simpa only [beq_iff_eq] using hc0
    exact ⟨hc0', ho0, hh0⟩
  have hc_eq : c = cCert := by omega
  subst hc_eq
  have hy_lt_a : y < a := by
    by_contra hay
    have h3a : 3 ^ a ≤ 3 ^ y := Nat.pow_le_pow_right (by decide) (by omega)
    have h2a_gt : 2 ^ a + 2 ^ b + 2 ^ c < 3 ^ a := by
      have h2b_lt : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by decide) hba
      have h2c_lt : 2 ^ c < 2 ^ a := Nat.pow_lt_pow_right (by decide) (by omega)
      have ha4 : 4 ≤ a := by
        by_contra ha3
        have hb2 : b ≤ 2 := by omega
        have h2a_le : 2 ^ a ≤ 8 := by
          calc 2 ^ a ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
            _ = 8 := by norm_num
        have h2b_le : 2 ^ b ≤ 4 := by
          calc 2 ^ b ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hb2
            _ = 4 := by norm_num
        have h2c_le : 2 ^ c ≤ 2 := by
          calc 2 ^ c ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
            _ = 2 := by norm_num
        have h3x81 : 3 ^ 4 ≤ 3 ^ x := Nat.pow_le_pow_right (by decide) (by omega)
        linarith [h, Nat.zero_le (3 ^ y)]
      have h3pow : ∀ k, 4 ≤ k → 3 * 2 ^ k ≤ 3 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ m hm ih => rw [pow_succ', pow_succ']; omega
      have := h3pow a ha4
      omega
    have h3xy : 3 ^ a ≤ 3 ^ x + 3 ^ y := le_trans h3a (Nat.le_add_left _ _)
    omega
  have hb_le65 : b ≤ 65 := by
    by_contra hb66
    have hoddQ_mod8 : oddQ % 8 = 1 ∨ oddQ % 8 = 3 := by
      have ha_eq : 2 ^ a = 2 ^ c * 2 ^ (a - c) := by rw [← pow_add]; congr 1; omega
      have hb_eq : 2 ^ b = 2 ^ c * 2 ^ (b - c) := by rw [← pow_add]; congr 1; omega
      have h3split : 3 ^ x + 3 ^ y = 2 ^ c * (3 ^ y * oddQ) := by
        calc 3 ^ x + 3 ^ y = 3 ^ y * (3 ^ (x - y) + 1) := by
              rw [mul_add, mul_one, ← pow_add, show y + (x - y) = x by omega]
          _ = 3 ^ y * (2 ^ c * oddQ) := by rw [hoddQ_mul]
          _ = 2 ^ c * (3 ^ y * oddQ) := by ring
      rw [ha_eq, hb_eq, h3split] at h
      have hdiv : 2 ^ (a - c) + 2 ^ (b - c) + 1 = 3 ^ y * oddQ := by
        have hcpos : 0 < 2 ^ c := Nat.pow_pos (by decide)
        have hmul : 2 ^ c * (2 ^ (a - c) + 2 ^ (b - c) + 1) = 2 ^ c * (3 ^ y * oddQ) := by
          linarith [h]
        exact Nat.eq_of_mul_eq_mul_left hcpos hmul
      have h8ac : 8 ∣ 2 ^ (a - c) := by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
      have h8bc : 8 ∣ 2 ^ (b - c) := by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
      have hmod8 : (3 ^ y * oddQ) % 8 = 1 := by
        rw [← hdiv]
        have := Nat.mod_eq_zero_of_dvd h8ac
        have := Nat.mod_eq_zero_of_dvd h8bc
        omega
      have hy_13 : 3 ^ y % 8 = 1 ∨ 3 ^ y % 8 = 3 := by
        rcases Nat.even_or_odd y with ⟨k, hy_eq⟩ | ⟨k, hy_eq⟩
        · rw [hy_eq, ← two_mul]; left; exact (three_pow_two_mul_mod8 k).1
        · rw [hy_eq]; right; exact (three_pow_two_mul_mod8 k).2
      rw [Nat.mul_mod] at hmod8
      rcases hy_13 with h1 | h3
      · rw [h1] at hmod8; left; omega
      · rw [h3] at hmod8; right; omega
    have hr8_b : ((3 ^ (x - y) + 1) / 2 ^ c % 8 == 1 || (3 ^ (x - y) + 1) / 2 ^ c % 8 == 3) = true := by
      (rcases hoddQ_mod8 with h1 | h1) <;> simp [oddQ, h1]
    simp only [hr8_b, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hhensel
    rcases hhensel with ⟨hu_gt, hu_lt, hcong⟩
    rw [powMod_eq _ _ _ (by omega)] at hcong
    have h2_64_rhs : 2 ^ 64 ∣ 3 ^ y * oddQ - 1 := by
      have ha_eq : 2 ^ a = 2 ^ c * 2 ^ (a - c) := by rw [← pow_add]; congr 1; omega
      have hb_eq : 2 ^ b = 2 ^ c * 2 ^ (b - c) := by rw [← pow_add]; congr 1; omega
      have h3split : 3 ^ x + 3 ^ y = 2 ^ c * (3 ^ y * oddQ) := by
        calc 3 ^ x + 3 ^ y = 3 ^ y * (3 ^ (x - y) + 1) := by
              rw [mul_add, mul_one, ← pow_add, show y + (x - y) = x by omega]
          _ = 3 ^ y * (2 ^ c * oddQ) := by rw [hoddQ_mul]
          _ = 2 ^ c * (3 ^ y * oddQ) := by ring
      rw [ha_eq, hb_eq, h3split] at h
      have hdiv : 2 ^ (a - c) + 2 ^ (b - c) + 1 = 3 ^ y * oddQ := by
        have hcpos : 0 < 2 ^ c := Nat.pow_pos (by decide)
        have hmul : 2 ^ c * (2 ^ (a - c) + 2 ^ (b - c) + 1) = 2 ^ c * (3 ^ y * oddQ) := by
          calc 2 ^ c * (2 ^ (a - c) + 2 ^ (b - c) + 1) =
                2 ^ c * 2 ^ (a - c) + 2 ^ c * 2 ^ (b - c) + 2 ^ c := by ring
            _ = 2 ^ c * (3 ^ y * oddQ) := h
        exact Nat.eq_of_mul_eq_mul_left hcpos hmul
      have h64a : 2 ^ 64 ∣ 2 ^ (a - c) := Nat.pow_dvd_pow 2 (by omega)
      have h64b : 2 ^ 64 ∣ 2 ^ (b - c) := Nat.pow_dvd_pow 2 (by omega)
      have heq_sub : 3 ^ y * oddQ - 1 = 2 ^ (a - c) + 2 ^ (b - c) := by omega
      rw [heq_sub]
      exact dvd_add h64a h64b
    have hoddQ_pos : 1 ≤ oddQ := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hoddQ_odd; simp at hoddQ_odd)
    have h2_64_cert : 2 ^ 64 ∣ 3 ^ uE * oddQ - 1 := by
      have h3u_pos : 1 ≤ 3 ^ uE := Nat.one_le_pow uE 3 (by decide)
      have hodd_pos : 1 ≤ 3 ^ uE * oddQ := Nat.mul_pos h3u_pos hoddQ_pos
      have hmod0 : (3 ^ uE * oddQ - 1) % 2 ^ 64 = 0 := by
        have hmod_mul : (3 ^ uE % 2 ^ 64 * oddQ) % 2 ^ 64 = (3 ^ uE * oddQ) % 2 ^ 64 := Nat.mod_mul_mod _ _ _
        rw [hmod_mul] at hcong
        have : 1 < 2 ^ 64 := by decide
        omega
      exact Nat.dvd_of_mod_eq_zero hmod0
    have hy_lt_uE : y < uE := by omega
    set δ : ℕ := uE - y
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < 2 ^ 62 := by omega
    have hu_split : 3 ^ uE = 3 ^ y * 3 ^ δ := by rw [← pow_add]; congr 1; omega
    have hdiff_dvd : (2 : ℤ) ^ 64 ∣ (3 : ℤ) ^ y * ((3 : ℤ) ^ δ - 1) * oddQ := by
      have h1 : (2 : ℤ) ^ 64 ∣ (3 : ℤ) ^ y * oddQ - 1 := by
        have hp : 1 ≤ 3 ^ y * oddQ := Nat.mul_pos (Nat.pow_pos (by decide)) hoddQ_pos
        have h1' : (2 : ℤ) ^ 64 ∣ ((3 ^ y * oddQ - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h2_64_rhs
        rw [Nat.cast_sub hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h1'
        exact h1'
      have h2 : (2 : ℤ) ^ 64 ∣ (3 : ℤ) ^ uE * oddQ - 1 := by
        have hp : 1 ≤ 3 ^ uE * oddQ := Nat.mul_pos (Nat.pow_pos (by decide)) hoddQ_pos
        have h2' : (2 : ℤ) ^ 64 ∣ ((3 ^ uE * oddQ - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h2_64_cert
        rw [Nat.cast_sub hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h2'
        exact h2'
      have hsub := dvd_sub h2 h1
      have hZ_split : (3 : ℤ) ^ uE = (3 : ℤ) ^ y * (3 : ℤ) ^ δ := by exact_mod_cast hu_split
      have heq : ((3 : ℤ) ^ uE * oddQ - 1) - ((3 : ℤ) ^ y * oddQ - 1) =
          (3 : ℤ) ^ y * ((3 : ℤ) ^ δ - 1) * oddQ := by
        rw [hZ_split]; ring
      rwa [heq] at hsub
    have hdiffN : 2 ^ 64 ∣ 3 ^ y * (3 ^ δ - 1) * oddQ := by
      have h1le : 1 ≤ 3 ^ δ := Nat.one_le_pow δ 3 (by decide)
      rw [← Int.natCast_dvd_natCast]
      push_cast [Nat.cast_sub h1le]
      exact hdiff_dvd
    have hcop_q : Nat.Coprime oddQ (2 ^ 64) :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by omega)).symm.pow_right 64
    have hcop_3y : Nat.Coprime (3 ^ y) (2 ^ 64) := (by decide : Nat.Coprime 3 2).pow y 64
    have hdvd1 : 2 ^ 64 ∣ 3 ^ y * (3 ^ δ - 1) := hcop_q.symm.dvd_of_dvd_mul_right hdiffN
    have hdvd2 : 2 ^ 64 ∣ 3 ^ δ - 1 := by
      rw [mul_comm] at hdvd1
      exact hcop_3y.symm.dvd_of_dvd_mul_right hdvd1
    have hmod_δ : (3 ^ δ - 1) % 2 ^ 64 = 0 := Nat.mod_eq_zero_of_dvd hdvd2
    have hδ_mod1 : 3 ^ δ % 2 ^ 64 = 1 := by
      have h1le : 1 ≤ 3 ^ δ := Nat.one_le_pow δ 3 (by decide)
      have h1lt : 1 < 2 ^ 64 := by decide
      omega
    exact three_pow_mod_two_64_ne_one hδ_pos hδ_lt hδ_mod1
  -- Stage 2: Baker-Davenport across all 33 Branch-2 cases (`b ≤ 65`)!
  have hyx_le : y ≤ x := by omega
  set qVal := if useB then qB2B else qB2A
  set pVal := if useB then pB2B else pB2A
  have ⟨hposneg, hhalf, hmargin_pos, hcoll⟩ :
      (rE * log2HiVal < qVal * ((x - y) * log3LoVal + (logSuccDivBounds (3 ^ (x - y)) nE).1) ∨
        qVal * ((x - y) * log3HiVal + (logSuccDivBounds (3 ^ (x - y)) nE).2) < rE * log2LoVal) ∧
      2 * (if rE * log2HiVal < qVal * ((x - y) * log3LoVal + (logSuccDivBounds (3 ^ (x - y)) nE).1) then
          qVal * ((x - y) * log3HiVal + (logSuccDivBounds (3 ^ (x - y)) nE).2) - rE * log2LoVal
        else rE * log2HiVal - qVal * ((x - y) * log3LoVal + (logSuccDivBounds (3 ^ (x - y)) nE).1)) ≤
        log2LoVal ∧
      aCap * max (natAbsSub (qVal * log3LoVal) (pVal * log2HiVal))
                 (natAbsSub (qVal * log3HiVal) (pVal * log2LoVal)) <
        (if rE * log2HiVal < qVal * ((x - y) * log3LoVal + (logSuccDivBounds (3 ^ (x - y)) nE).1) then
          qVal * ((x - y) * log3LoVal + (logSuccDivBounds (3 ^ (x - y)) nE).1) - rE * log2HiVal
        else rE * log2LoVal - qVal * ((x - y) * log3HiVal + (logSuccDivBounds (3 ^ (x - y)) nE).2)) ∧
      qVal * (2 ^ 65 + 4) * scale140 < (3 ^ 350 - (2 ^ 65 + 4)) *
        ((if rE * log2HiVal < qVal * ((x - y) * log3LoVal + (logSuccDivBounds (3 ^ (x - y)) nE).1) then
            qVal * ((x - y) * log3LoVal + (logSuccDivBounds (3 ^ (x - y)) nE).1) - rE * log2HiVal
          else rE * log2LoVal - qVal * ((x - y) * log3HiVal + (logSuccDivBounds (3 ^ (x - y)) nE).2)) -
          aCap * max (natAbsSub (qVal * log3LoVal) (pVal * log2HiVal))
                     (natAbsSub (qVal * log3HiVal) (pVal * log2LoVal))) := by
    have hchk' := hchk
    unfold checkB2Entry at hchk'
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hchk'
    rcases hchk' with ⟨_, _, _, hp0, hh0, hm0, hc0⟩
    exact ⟨hp0, hh0, hm0, hc0⟩
  clear hchk hent_mem hent_e
  have h2 := log2_scaled_mem
  have h3 := log3_scaled_mem
  have heps := logSuccDivBounds_sound (3 ^ (x - y)) nE (Nat.one_le_pow _ 3 (by decide))
  set epsBounds := logSuccDivBounds (3 ^ (x - y)) nE
  set mu : ℝ := Real.log ((3 : ℝ) ^ (x - y) + 1)
  have hmu_eq : mu = ((x - y : ℕ) : ℝ) * Real.log 3 +
      Real.log (((((3 ^ (x - y) : ℕ) : ℝ) + 1) / ((3 ^ (x - y) : ℕ) : ℝ))) := by
    have hp1 : (0 : ℝ) < (3 : ℝ) ^ (x - y) := pow_pos (by norm_num) _
    have hpc : ((3 ^ (x - y) : ℕ) : ℝ) = (3 : ℝ) ^ (x - y) := by rw [Nat.cast_pow, Nat.cast_ofNat]
    have hdiv_pos : (0 : ℝ) < (((3 ^ (x - y) : ℕ) : ℝ) + 1) / ((3 ^ (x - y) : ℕ) : ℝ) :=
      div_pos (by exact_mod_cast Nat.succ_pos _) (by exact_mod_cast (Nat.one_le_pow (x - y) 3 (by decide)))
    dsimp [mu]
    rw [← Real.log_pow, ← Real.log_mul hp1.ne' hdiv_pos.ne']
    congr 1
    rw [hpc, mul_div_cancel₀ _ hp1.ne']
  have hmu_sc : (((x - y) * log3LoVal + epsBounds.1 : ℕ) : ℝ) ≤ (scale140 : ℝ) * mu ∧
      (scale140 : ℝ) * mu ≤ (((x - y) * log3HiVal + epsBounds.2 : ℕ) : ℝ) := by
    rw [hmu_eq, mul_add]
    have h1 := mul_le_mul_of_nonneg_left h3.1 (by positivity : (0 : ℝ) ≤ ((x - y : ℕ) : ℝ))
    have h2' := mul_le_mul_of_nonneg_left h3.2 (by positivity : (0 : ℝ) ≤ ((x - y : ℕ) : ℝ))
    have hc1 : (((x - y) * log3LoVal + epsBounds.1 : ℕ) : ℝ) =
        ((x - y : ℕ) : ℝ) * (log3LoVal : ℝ) + (epsBounds.1 : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul]
    have hc2 : (((x - y) * log3HiVal + epsBounds.2 : ℕ) : ℝ) =
        ((x - y : ℕ) : ℝ) * (log3HiVal : ℝ) + (epsBounds.2 : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul]
    rw [hc1, hc2]
    exact ⟨by linarith [heps.1], by linarith [heps.2]⟩
  set dHi : ℕ := max (natAbsSub (qVal * log3LoVal) (pVal * log2HiVal))
                     (natAbsSub (qVal * log3HiVal) (pVal * log2LoVal))
  have hdelta_ub : |(scale140 : ℝ) * ((qVal : ℝ) * Real.log 3 - (pVal : ℝ) * Real.log 2)| ≤ (dHi : ℝ) := by
    have hdiff : (scale140 : ℝ) * ((qVal : ℝ) * Real.log 3 - (pVal : ℝ) * Real.log 2) =
        (qVal : ℝ) * ((scale140 : ℝ) * Real.log 3) - (pVal : ℝ) * ((scale140 : ℝ) * Real.log 2) := by ring
    have hx1 : ((qVal * log3LoVal : ℕ) : ℝ) ≤ (qVal : ℝ) * ((scale140 : ℝ) * Real.log 3) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h3.1 (by positivity)
    have hx2 : (qVal : ℝ) * ((scale140 : ℝ) * Real.log 3) ≤ ((qVal * log3HiVal : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h3.2 (by positivity)
    have hy1 : ((pVal * log2LoVal : ℕ) : ℝ) ≤ (pVal : ℝ) * ((scale140 : ℝ) * Real.log 2) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h2.1 (by positivity)
    have hy2 : (pVal : ℝ) * ((scale140 : ℝ) * Real.log 2) ≤ ((pVal * log2HiVal : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h2.2 (by positivity)
    rw [hdiff]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 : -((natAbsSub (qVal * log3LoVal) (pVal * log2HiVal) : ℕ) : ℝ) ≤
          ((qVal * log3LoVal : ℕ) : ℝ) - ((pVal * log2HiVal : ℕ) : ℝ) := by
        unfold natAbsSub; split_ifs with h
        · rw [Nat.cast_sub h]; linarith
        · have : ((pVal * log2HiVal : ℕ) : ℝ) ≤ ((qVal * log3LoVal : ℕ) : ℝ) := by exact_mod_cast (Nat.le_of_not_ge h)
          linarith
      have h2' : ((natAbsSub (qVal * log3LoVal) (pVal * log2HiVal) : ℕ) : ℝ) ≤ (dHi : ℝ) := by
        exact_mod_cast Nat.le_max_left _ _
      linarith
    · have h1 : ((qVal * log3HiVal : ℕ) : ℝ) - ((pVal * log2LoVal : ℕ) : ℝ) ≤
          ((natAbsSub (qVal * log3HiVal) (pVal * log2LoVal) : ℕ) : ℝ) := by
        unfold natAbsSub; split_ifs with h
        · have : ((qVal * log3HiVal : ℕ) : ℝ) ≤ ((pVal * log2LoVal : ℕ) : ℝ) := by exact_mod_cast h
          linarith
        · rw [Nat.cast_sub (Nat.le_of_not_ge h)]
      have h2' : ((natAbsSub (qVal * log3HiVal) (pVal * log2LoVal) : ℕ) : ℝ) ≤ (dHi : ℝ) := by
        exact_mod_cast Nat.le_max_right _ _
      linarith
  set muLo := (x - y) * log3LoVal + epsBounds.1
  set muHi := (x - y) * log3HiVal + epsBounds.2
  set diffLo : ℕ := if rE * log2HiVal < qVal * muLo then qVal * muLo - rE * log2HiVal else rE * log2LoVal - qVal * muHi
  set diffHi : ℕ := if rE * log2HiVal < qVal * muLo then qVal * muHi - rE * log2LoVal else rE * log2HiVal - qVal * muLo
  have hm1_nat : muLo ≤ muHi := Nat.add_le_add
    (Nat.mul_le_mul_left _ (by decide : log3LoVal ≤ log3HiVal))
    (by exact_mod_cast le_trans heps.1 heps.2)
  have hl2_nat : log2LoVal ≤ log2HiVal := by decide
  have hR_bounds : (diffLo : ℝ) ≤ |(scale140 : ℝ) * ((qVal : ℝ) * mu - (rE : ℝ) * Real.log 2)| ∧
      |(scale140 : ℝ) * ((qVal : ℝ) * mu - (rE : ℝ) * Real.log 2)| ≤ (diffHi : ℝ) := by
    have hmul_eq : (scale140 : ℝ) * ((qVal : ℝ) * mu - (rE : ℝ) * Real.log 2) =
        (qVal : ℝ) * ((scale140 : ℝ) * mu) - (rE : ℝ) * ((scale140 : ℝ) * Real.log 2) := by ring
    rw [hmul_eq]
    rcases hposneg with hpos | hneg
    · have hpos_val : (0 : ℝ) < (qVal : ℝ) * ((scale140 : ℝ) * mu) - (rE : ℝ) * ((scale140 : ℝ) * Real.log 2) := by
        have h1 : (qVal : ℝ) * (muLo : ℝ) ≤ (qVal : ℝ) * ((scale140 : ℝ) * mu) :=
          mul_le_mul_of_nonneg_left hmu_sc.1 (by positivity)
        have h2' : (rE : ℝ) * ((scale140 : ℝ) * Real.log 2) ≤ (rE : ℝ) * (log2HiVal : ℝ) :=
          mul_le_mul_of_nonneg_left h2.2 (by positivity)
        have hltR : (rE : ℝ) * (log2HiVal : ℝ) < (qVal : ℝ) * (muLo : ℝ) := by exact_mod_cast hpos
        linarith
      rw [abs_of_pos hpos_val]
      dsimp only [diffLo, diffHi]
      rw [if_pos hpos, if_pos hpos]
      have hsub1 : rE * log2HiVal ≤ qVal * muLo := hpos.le
      have hsub2 : rE * log2LoVal ≤ qVal * muHi :=
        le_trans (Nat.mul_le_mul_left rE hl2_nat) (le_trans hsub1 (Nat.mul_le_mul_left qVal hm1_nat))
      rw [Nat.cast_sub hsub1, Nat.cast_sub hsub2, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      have hq1 := mul_le_mul_of_nonneg_left hmu_sc.1 (by positivity : (0 : ℝ) ≤ qVal)
      have hq2 := mul_le_mul_of_nonneg_left hmu_sc.2 (by positivity : (0 : ℝ) ≤ qVal)
      have hr1 := mul_le_mul_of_nonneg_left h2.1 (by positivity : (0 : ℝ) ≤ rE)
      have hr2 := mul_le_mul_of_nonneg_left h2.2 (by positivity : (0 : ℝ) ≤ rE)
      exact ⟨by linarith, by linarith⟩
    · have hnot_pos : ¬ (rE * log2HiVal < qVal * muLo) := by
        have hq : qVal * muLo ≤ qVal * muHi := Nat.mul_le_mul_left qVal hm1_nat
        have hr : rE * log2LoVal ≤ rE * log2HiVal := Nat.mul_le_mul_left rE hl2_nat
        exact Nat.not_lt.mpr (le_trans (le_trans hq hneg.le) hr)
      have hneg_val : (qVal : ℝ) * ((scale140 : ℝ) * mu) - (rE : ℝ) * ((scale140 : ℝ) * Real.log 2) < 0 := by
        have h1 : (qVal : ℝ) * ((scale140 : ℝ) * mu) ≤ (qVal : ℝ) * (muHi : ℝ) :=
          mul_le_mul_of_nonneg_left hmu_sc.2 (by positivity)
        have h2' : (rE : ℝ) * (log2LoVal : ℝ) ≤ (rE : ℝ) * ((scale140 : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left h2.1 (by positivity)
        have hltR : (qVal : ℝ) * (muHi : ℝ) < (rE : ℝ) * (log2LoVal : ℝ) := by exact_mod_cast hneg
        linarith
      rw [abs_of_neg hneg_val]
      dsimp only [diffLo, diffHi]
      rw [if_neg hnot_pos, if_neg hnot_pos]
      have hsub1 : qVal * muHi ≤ rE * log2LoVal := hneg.le
      have hsub2 : qVal * muLo ≤ rE * log2HiVal :=
        le_trans (Nat.mul_le_mul_left qVal hm1_nat) (le_trans hsub1 (Nat.mul_le_mul_left rE hl2_nat))
      rw [Nat.cast_sub hsub1, Nat.cast_sub hsub2, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      have hq1 := mul_le_mul_of_nonneg_left hmu_sc.1 (by positivity : (0 : ℝ) ≤ qVal)
      have hq2 := mul_le_mul_of_nonneg_left hmu_sc.2 (by positivity : (0 : ℝ) ≤ qVal)
      have hr1 := mul_le_mul_of_nonneg_left h2.1 (by positivity : (0 : ℝ) ≤ rE)
      have hr2 := mul_le_mul_of_nonneg_left h2.2 (by positivity : (0 : ℝ) ≤ rE)
      exact ⟨by linarith, by linarith⟩
  set Λ : ℝ := (y : ℝ) * Real.log 3 + mu - (a : ℝ) * Real.log 2
  set K : ℤ := (y : ℤ) * (pVal : ℤ) + (rE : ℤ) - (qVal : ℤ) * (a : ℤ)
  have hqΛ : (scale140 : ℝ) * ((qVal : ℝ) * Λ) =
      (y : ℝ) * ((scale140 : ℝ) * ((qVal : ℝ) * Real.log 3 - (pVal : ℝ) * Real.log 2)) +
        ((K : ℝ) * ((scale140 : ℝ) * Real.log 2) +
          (scale140 : ℝ) * ((qVal : ℝ) * mu - (rE : ℝ) * Real.log 2)) := by
    have hKR : (K : ℝ) = (y : ℝ) * (pVal : ℝ) + (rE : ℝ) - (qVal : ℝ) * (a : ℝ) := by
      dsimp [K]; push_cast; rfl
    rw [hKR]
    dsimp [Λ]
    ring
  have hdiffLo_pos : (0 : ℝ) < (diffLo : ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hmargin_pos : 0 < diffLo)
  have hhalf_diffHi : (2 : ℝ) * (diffHi : ℝ) ≤ (log2LoVal : ℝ) := by
    exact_mod_cast (hhalf : 2 * diffHi ≤ log2LoVal)
  have hshift := baker_davenport_int_shift (K := K) hdiffLo_pos hR_bounds.1
    (le_trans (mul_le_mul_of_nonneg_left hR_bounds.2 (by norm_num))
      (le_trans hhalf_diffHi h2.1))
  have hy_cap : (y : ℝ) ≤ (aCap : ℝ) := by exact_mod_cast (le_trans hy_lt_a.le ha_cap)
  have hy_delta : |(y : ℝ) * ((scale140 : ℝ) * ((qVal : ℝ) * Real.log 3 - (pVal : ℝ) * Real.log 2))| ≤
      (aCap * dHi : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul hy_cap hdelta_ub (abs_nonneg _) (by positivity)
  set margin : ℕ := diffLo - aCap * dHi
  have hmargin_eq : (margin : ℝ) = (diffLo : ℝ) - (aCap * dHi : ℝ) := by
    change ((diffLo - aCap * dHi : ℕ) : ℝ) = (diffLo : ℝ) - (aCap * dHi : ℝ)
    rw [Nat.cast_sub (hmargin_pos.le : aCap * dHi ≤ diffLo), Nat.cast_mul]
  have hΛ_lb : (margin : ℝ) ≤ (scale140 : ℝ) * (qVal : ℝ) * |Λ| := by
    have hsc_q : 0 ≤ (scale140 : ℝ) * (qVal : ℝ) := by positivity
    have htri := abs_sub_abs_le_abs_sub
      ((K : ℝ) * ((scale140 : ℝ) * Real.log 2) +
        (scale140 : ℝ) * ((qVal : ℝ) * mu - (rE : ℝ) * Real.log 2))
      (-((y : ℝ) * ((scale140 : ℝ) * ((qVal : ℝ) * Real.log 3 - (pVal : ℝ) * Real.log 2))))
    have hsum_eq : (K : ℝ) * ((scale140 : ℝ) * Real.log 2) +
        (scale140 : ℝ) * ((qVal : ℝ) * mu - (rE : ℝ) * Real.log 2) -
        (-((y : ℝ) * ((scale140 : ℝ) * ((qVal : ℝ) * Real.log 3 - (pVal : ℝ) * Real.log 2)))) =
        (scale140 : ℝ) * ((qVal : ℝ) * Λ) := by rw [hqΛ]; ring
    rw [hsum_eq, abs_neg] at htri
    have hmul : (scale140 : ℝ) * ((qVal : ℝ) * Λ) = (scale140 : ℝ) * (qVal : ℝ) * Λ := by ring
    have hy_delta' : (y : ℝ) * |(scale140 : ℝ) * ((qVal : ℝ) * Real.log 3 - (pVal : ℝ) * Real.log 2)| ≤
        (aCap * dHi : ℝ) := by
      have hyd := hy_delta
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (y : ℝ))] at hyd
      exact hyd
    rw [hmul, abs_mul ((scale140 : ℝ) * (qVal : ℝ)), abs_of_nonneg hsc_q] at htri
    linarith [hshift, hmargin_eq, hy_delta']
  have hΛ_eq : |Λ| = |Real.log ((3 : ℝ) ^ y * ((3 : ℝ) ^ (x - y) + 1)) - Real.log ((2 : ℝ) ^ a)| := by
    dsimp [Λ, mu]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  by_contra hx350
  have hx_ge : 350 ≤ x := Nat.le_of_not_lt hx350
  have h3split_N : 3 ^ y * (3 ^ (x - y) + 1) = 3 ^ x + 3 ^ y := by
    rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le hyx_le]
  have hbd_eq : (3 : ℤ) ^ y * ((3 : ℤ) ^ (x - y) + 1) - (2 : ℤ) ^ a = (2 : ℤ) ^ b + (2 : ℤ) ^ c := by
    have h3Z : (3 : ℤ) ^ y * ((3 : ℤ) ^ (x - y) + 1) = (3 : ℤ) ^ x + (3 : ℤ) ^ y := by
      exact_mod_cast h3split_N
    have hzZ : (2 : ℤ) ^ a + (2 : ℤ) ^ b + (2 : ℤ) ^ c = (3 : ℤ) ^ x + (3 : ℤ) ^ y := by
      exact_mod_cast h
    linarith
  have hgap_ub : |(3 : ℝ) ^ y * ((3 : ℝ) ^ (x - y) + 1) - (2 : ℝ) ^ a| ≤ ((2 ^ 65 + 4 : ℕ) : ℝ) := by
    have hsubR : (3 : ℝ) ^ y * ((3 : ℝ) ^ (x - y) + 1) - (2 : ℝ) ^ a = (2 : ℝ) ^ b + (2 : ℝ) ^ c := by
      exact_mod_cast hbd_eq
    rw [hsubR, abs_of_pos (by positivity)]
    have h2b65 : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ 65 := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) hb_le65
    have h2c4 : (2 : ℝ) ^ c ≤ 4 := by
      exact_mod_cast (by calc 2 ^ c ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hc2
        _ = 4 := by norm_num)
    push_cast
    linarith
  have h65_lt_350 : 2 ^ 65 + 4 < 3 ^ 350 :=
    lt_of_lt_of_le (by norm_num : 2 ^ 65 + 4 < 3 ^ 42) (Nat.pow_le_pow_right (by decide) (by decide : 42 ≤ 350))
  have hEP : ((2 ^ 65 + 4 : ℕ) : ℝ) < ((3 ^ 350 : ℕ) : ℝ) := (Nat.cast_lt (α := ℝ)).mpr h65_lt_350
  have hPA : ((3 ^ 350 : ℕ) : ℝ) ≤ (3 : ℝ) ^ y * ((3 : ℝ) ^ (x - y) + 1) := by
    have h1 : 3 ^ 350 ≤ 3 ^ x := Nat.pow_le_pow_right (by decide) hx_ge
    have h2' : 3 ^ x ≤ 3 ^ y * (3 ^ (x - y) + 1) := by rw [h3split_N]; exact Nat.le_add_right _ _
    have h12 := (Nat.cast_le (α := ℝ)).mpr (le_trans h1 h2')
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using h12
  have hcoll_R : ((qVal * (2 ^ 65 + 4) * scale140 : ℕ) : ℝ) <
      (((3 ^ 350 - (2 ^ 65 + 4)) * margin : ℕ) : ℝ) :=
    (Nat.cast_lt (α := ℝ)).mpr hcoll
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h65_lt_350.le] at hcoll_R
  have hstrict : (scale140 : ℝ) * (qVal : ℝ) * ((2 ^ 65 + 4 : ℕ) : ℝ) <
      (((3 ^ 350 : ℕ) : ℝ) - ((2 ^ 65 + 4 : ℕ) : ℝ)) * (margin : ℝ) := by
    linarith
  rw [hΛ_eq, abs_sub_comm] at hΛ_lb
  exact gap_squeeze_contra (by positivity) (by positivity) (Nat.cast_nonneg _) hEP hPA hgap_ub
    (by positivity) hΛ_lb hstrict

/-! ## 5. Complete `Senge–Straus (3, 2)` classification, parametric lift, non-vacuity & `(2, 4)` foil -/

private theorem isBinarySparseThree_of_popcount_eq_three' {n : ℕ}
    (hp : CollatzLean.popcount n = 3) :
    ∃ a b c : ℕ, c < b ∧ b < a ∧ n = 2 ^ a + 2 ^ b + 2 ^ c := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn_pos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · simp [CollatzLean.popcount_zero] at hp
      · exact h
    have hstep := CollatzLean.popcount_step n hn_pos
    rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
    · have hp_div : CollatzLean.popcount (n / 2) = 3 := by omega
      obtain ⟨a, b, c, hcb, hba, hdiv⟩ := ih (n / 2) (by omega) hp_div
      refine ⟨a + 1, b + 1, c + 1, by omega, by omega, ?_⟩
      rw [pow_succ', pow_succ', pow_succ']; omega
    · have hp_div : CollatzLean.popcount (n / 2) = 2 := by omega
      have hdiv_pos : (n / 2) ≠ 0 := by
        intro h0; rw [h0, CollatzLean.popcount_zero] at hp_div; omega
      rcases isBinarySparseTwo_of_popcount_le_two hdiv_pos (by omega) with
        ⟨k, hk⟩ | ⟨k, j, hjk, hk⟩
      · exfalso
        have hp1 : CollatzLean.popcount (2 ^ k) = 1 := by
          simpa [CollatzLean.popcount_one] using CollatzLean.popcount_mul_two_pow k 1
        rw [← hk] at hp1
        omega
      · refine ⟨k + 1, j + 1, 0, by omega, by omega, ?_⟩
        rw [pow_zero, pow_succ', pow_succ']; omega

private theorem base3Sum_le_one_forms' (n : ℕ) :
    n ≠ 0 → CollatzLean.base3Sum n ≤ 1 → ∃ x : ℕ, n = 3 ^ x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hne hle
    have hpos : 0 < n := Nat.pos_of_ne_zero hne
    have hstep := CollatzLean.base3Sum_step hpos
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hm | hm | hm
    · have hdiv_pos : 0 < n / 3 := by omega
      have hdiv_lt : n / 3 < n := Nat.div_lt_self hpos (by decide)
      obtain ⟨x, hx⟩ := ih (n / 3) hdiv_lt hdiv_pos.ne' (by omega)
      refine ⟨x + 1, ?_⟩
      rw [pow_succ', ← hx]
      omega
    · have hzero : CollatzLean.base3Sum (n / 3) = 0 := by omega
      have hn3 : n / 3 = 0 := by
        by_contra hd
        have hrec : ∀ m, CollatzLean.base3Sum m = 0 → m = 0 := by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ihm =>
            intro hm0
            by_cases hmpos : m = 0
            · exact hmpos
            · have hm' := CollatzLean.base3Sum_step (Nat.pos_of_ne_zero hmpos)
              have mdiv : m / 3 = 0 := ihm (m / 3) (Nat.div_lt_self (Nat.pos_of_ne_zero hmpos) (by decide)) (by omega)
              omega
        exact hd (hrec (n / 3) hzero)
      exact ⟨0, by omega⟩
    · omega

private theorem base3Sum_le_two_forms' (n : ℕ) :
    n ≠ 0 → CollatzLean.base3Sum n ≤ 2 →
    (∃ x : ℕ, n = 3 ^ x) ∨ (∃ x : ℕ, n = 2 * 3 ^ x) ∨ (∃ x y : ℕ, y < x ∧ n = 3 ^ x + 3 ^ y) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hne hle
    have hpos : 0 < n := Nat.pos_of_ne_zero hne
    have hstep := CollatzLean.base3Sum_step hpos
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hm | hm | hm
    · have hdiv_pos : 0 < n / 3 := by omega
      have hdiv_lt : n / 3 < n := Nat.div_lt_self hpos (by decide)
      rcases ih (n / 3) hdiv_lt hdiv_pos.ne' (by omega) with
        ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, y, hyx, hxy⟩
      · left; exact ⟨x + 1, by rw [pow_succ']; omega⟩
      · right; left; exact ⟨x + 1, by rw [pow_succ']; omega⟩
      · right; right; exact ⟨x + 1, y + 1, Nat.succ_lt_succ hyx, by rw [pow_succ', pow_succ']; omega⟩
    · have hdiv_lt : n / 3 < n := Nat.div_lt_self hpos (by decide)
      by_cases hd0 : n / 3 = 0
      · left; exact ⟨0, by omega⟩
      · obtain ⟨x, hx⟩ := base3Sum_le_one_forms' (n / 3) hd0 (by omega)
        right; right; exact ⟨x + 1, 0, Nat.succ_pos x, by rw [pow_succ', pow_zero]; omega⟩
    · have hzero : CollatzLean.base3Sum (n / 3) = 0 := by omega
      have hrec : ∀ m, CollatzLean.base3Sum m = 0 → m = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ihm =>
          intro hm0
          by_cases hmpos : m = 0
          · exact hmpos
          · have hm' := CollatzLean.base3Sum_step (Nat.pos_of_ne_zero hmpos)
            have mdiv : m / 3 = 0 := ihm (m / 3) (Nat.div_lt_self (Nat.pos_of_ne_zero hmpos) (by decide)) (by omega)
            omega
      have hn3 := hrec (n / 3) hzero
      right; left; exact ⟨0, by omega⟩

private theorem lt_two_pow_aCap_of_lt {m k : ℕ} (hm : m < 2 ^ k) (hk : k ≤ aCap + 1) :
    m < 2 ^ (aCap + 1) :=
  Nat.lt_of_lt_of_le hm (pow_le_pow_right₀ (by decide : 1 ≤ 2) hk)

set_option exponentiation.threshold 512 in
/-- **Unconditional Quadrillion-Exponent Classification (`a ≤ 4 * 10^15`):**
every `n < 2 ^ (4 * 10^15 + 1)` obeys `popcount n ≤ 3 ∧ base3Sum n ≤ 2` iff it is one of
the `17` certified Senge–Straus `(3, 2)` numbers (`zero sorry`, `zero ofReduceBool`). -/
theorem senge_straus_three_two_le_four_quadrillion_iff (n : ℕ)
    (hn : n < 2 ^ (aCap + 1)) :
    (CollatzLean.popcount n ≤ 3 ∧ CollatzLean.base3Sum n ≤ 2) ↔
      n ∈ sengeStrausThreeTwoList := by
  by_cases h350 : n < 3 ^ 350
  · exact senge_straus_three_two_lt_three_pow_350_iff n h350
  · constructor
    · rintro ⟨hpop, hbase3⟩
      exfalso
      have hn_pos : 0 < n := by
        by_contra hn0
        have hn_eq : n = 0 := by omega
        rw [hn_eq] at h350
        exact h350 (by positivity)
      rcases base3Sum_le_two_forms' n hn_pos.ne' hbase3 with
        ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, hyx, rfl⟩
      · have hx := (popcount_three_pow_le_three_iff x).1 hpop
        have hlt : 3 ^ x < 3 ^ 350 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> norm_num
        exact h350 hlt
      · have hx := (popcount_two_mul_three_pow_le_three_iff x).1 hpop
        have hlt : 2 * 3 ^ x < 3 ^ 350 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> norm_num
        exact h350 hlt
      · have hx350 : 350 ≤ x := by
          by_contra hx_lt
          have h1 : 3 ^ x ≤ 3 ^ 349 := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : 3 ^ y ≤ 3 ^ 349 := Nat.pow_le_pow_right (by decide) (by omega)
          have h350_eq : 3 ^ 350 = 3 * 3 ^ 349 := by rw [pow_succ']
          generalize (3 ^ 349 : ℕ) = P at h1 h2 h350_eq
          omega
        by_cases hp2 : CollatzLean.popcount (3 ^ x + 3 ^ y) ≤ 2
        · have hmem := (senge_straus_popcount_base3Sum_iff (3 ^ x + 3 ^ y)).1 ⟨hp2, hbase3⟩
          have hlt350 : 3 ^ x + 3 ^ y < 3 ^ 350 := by
            unfold sengeStrausDigitList at hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;>
              (rw [h]; norm_num)
          exact h350 hlt350
        · have hp3 : CollatzLean.popcount (3 ^ x + 3 ^ y) = 3 := by omega
          obtain ⟨a, b, c, hcb, hba, habc⟩ := isBinarySparseThree_of_popcount_eq_three' hp3
          have ha_cap : a ≤ aCap := by
            by_contra ha_gt
            have h2a_ge : 2 ^ (aCap + 1) ≤ 2 ^ a :=
              pow_le_pow_right₀ (by decide : 1 ≤ 2) (Nat.succ_le_of_lt (Nat.lt_of_not_ge ha_gt))
            have h1 : 2 ^ (aCap + 1) ≤ 2 ^ a + 2 ^ b + 2 ^ c :=
              le_trans h2a_ge (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
            rw [← habc] at h1
            exact absurd (lt_of_le_of_lt h1 hn) (lt_irrefl _)
          by_cases hy0 : y = 0
          · subst hy0
            have h1 := habc.symm
            simp only [pow_zero] at h1
            obtain ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ :=
              three_bits_eq_three_pow_add_one hcb hba (by omega) h1 <;> omega
          · by_cases hy1 : y = 1
            · subst hy1
              have h3 := habc.symm
              simp only [pow_one] at h3
              obtain ⟨_, _, _, rfl⟩ := three_bits_eq_three_pow_add_three hcb hba (by omega) h3
              omega
            · by_cases hxy1 : x = y + 1
              · subst hxy1
                obtain ⟨_, _, _, hy4⟩ := three_bits_eq_adjacent_three_pows hcb hba habc.symm
                omega
              · have hy2 : 2 ≤ y := by omega
                have hxy2 : y + 2 ≤ x := by omega
                rcases step0_branch_dichotomy hcb hba hyx ha_cap habc.symm with
                  ⟨hcmp, hd54⟩ | ⟨hgt, he34⟩
                · exact absurd (branch1_collapse hcb hba hy2 hxy2 ha_cap hcmp hd54 habc.symm)
                    (by omega)
                · exact absurd (branch2_collapse hcb hba hy2 hxy2 ha_cap hgt he34 habc.symm)
                    (by omega)
    · intro hmem
      have hlt350 : n < 3 ^ 350 := by
        unfold sengeStrausThreeTwoList at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      exact absurd hlt350 h350

/-- Abstracted Bugeaud–Laurent `{2, 3}` `p`-adic linear form hypothesis bounding interior exponent
gaps `(a - b, x - y)`. -/
structure BugeaudLaurentTwoThreePadicHyp : Prop where
  gap_bound : ∀ {a b c x y : ℕ}, c < b → b < a → 2 ≤ y → y + 2 ≤ x →
    2 ^ a + 2 ^ b + 2 ^ c = 3 ^ x + 3 ^ y → a ≤ 10 ^ 16

/-- Abstracted Matveev 3-logarithm hypothesis collapsing `a ≤ 10^16` (with `{2, 3}` `p`-adic gap
control) inside the `SL₂(ℤ)` Baker–Davenport window `a ≤ 4 * 10^15`. -/
structure MatveevThreeLogCapHyp : Prop where
  global_cap : BugeaudLaurentTwoThreePadicHyp →
    ∀ {a b c x y : ℕ}, c < b → b < a → 2 ≤ y → y + 2 ≤ x →
      2 ^ a + 2 ^ b + 2 ^ c = 3 ^ x + 3 ^ y → a ≤ aCap

/-- **Complete All-`ℕ` Senge–Straus `(3, 2)` Classification (`Bugeaud–Laurent` + `Matveev`):**
under `BugeaudLaurentTwoThreePadicHyp` and `MatveevThreeLogCapHyp`, every natural number `n`
satisfying `popcount n ≤ 3 ∧ base3Sum n ≤ 2` belongs to the `17`-element list. -/
theorem senge_straus_three_two_complete_iff_of_log_caps
    (hBL : BugeaudLaurentTwoThreePadicHyp) (hMat : MatveevThreeLogCapHyp) (n : ℕ) :
    (CollatzLean.popcount n ≤ 3 ∧ CollatzLean.base3Sum n ≤ 2) ↔
      n ∈ sengeStrausThreeTwoList := by
  by_cases hn_cap : n < 2 ^ (aCap + 1)
  · exact senge_straus_three_two_le_four_quadrillion_iff n hn_cap
  · constructor
    · rintro ⟨hpop, hbase3⟩
      exfalso
      have hn_pos : 0 < n := by
        by_contra hn0
        have hn_eq : n = 0 := by omega
        rw [hn_eq] at hn_cap
        exact hn_cap (by positivity)
      rcases base3Sum_le_two_forms' n hn_pos.ne' hbase3 with
        ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, hyx, rfl⟩
      · have hx := (popcount_three_pow_le_three_iff x).1 hpop
        have hlt : 3 ^ x < 2 ^ (aCap + 1) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact lt_two_pow_aCap_of_lt (by norm_num : 3 ^ 0 < 2 ^ 1) (by decide)
          · exact lt_two_pow_aCap_of_lt (by norm_num : 3 ^ 1 < 2 ^ 2) (by decide)
          · exact lt_two_pow_aCap_of_lt (by norm_num : 3 ^ 2 < 2 ^ 4) (by decide)
          · exact lt_two_pow_aCap_of_lt (by norm_num : 3 ^ 4 < 2 ^ 7) (by decide)
        exact hn_cap hlt
      · have hx := (popcount_two_mul_three_pow_le_three_iff x).1 hpop
        have hlt : 2 * 3 ^ x < 2 ^ (aCap + 1) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact lt_two_pow_aCap_of_lt (by norm_num : 2 * 3 ^ 0 < 2 ^ 2) (by decide)
          · exact lt_two_pow_aCap_of_lt (by norm_num : 2 * 3 ^ 1 < 2 ^ 3) (by decide)
          · exact lt_two_pow_aCap_of_lt (by norm_num : 2 * 3 ^ 2 < 2 ^ 5) (by decide)
          · exact lt_two_pow_aCap_of_lt (by norm_num : 2 * 3 ^ 4 < 2 ^ 8) (by decide)
        exact hn_cap hlt
      · by_cases hp2 : CollatzLean.popcount (3 ^ x + 3 ^ y) ≤ 2
        · have hmem := (senge_straus_popcount_base3Sum_iff (3 ^ x + 3 ^ y)).1 ⟨hp2, hbase3⟩
          have hlt : 3 ^ x + 3 ^ y < 2 ^ (aCap + 1) := by
            unfold sengeStrausDigitList at hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;>
              (rw [h]; exact lt_two_pow_aCap_of_lt (k := 6) (by norm_num) (by decide))
          exact hn_cap hlt
        · have hp3 : CollatzLean.popcount (3 ^ x + 3 ^ y) = 3 := by omega
          obtain ⟨a, b, c, hcb, hba, habc⟩ := isBinarySparseThree_of_popcount_eq_three' hp3
          have hsmall_lt : ∀ m, m ∈ sengeStrausThreeTwoList → m < 2 ^ (aCap + 1) := by
            intro m hm
            unfold sengeStrausThreeTwoList at hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact lt_two_pow_aCap_of_lt (k := 9) (by norm_num) (by decide)
          by_cases hy0 : y = 0
          · subst hy0
            have h1 := habc.symm; simp only [pow_zero] at h1
            obtain ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ :=
              three_bits_eq_three_pow_add_one hcb hba (by omega) h1
            · exact hn_cap (by rw [habc]; exact hsmall_lt 28 (by decide))
            · exact hn_cap (by rw [habc]; exact hsmall_lt 82 (by decide))
          · by_cases hy1 : y = 1
            · subst hy1
              have h3 := habc.symm; simp only [pow_one] at h3
              obtain ⟨rfl, rfl, rfl, rfl⟩ := three_bits_eq_three_pow_add_three hcb hba (by omega) h3
              exact hn_cap (by rw [habc]; exact hsmall_lt 84 (by decide))
            · by_cases hxy1 : x = y + 1
              · subst hxy1
                obtain ⟨rfl, rfl, rfl, rfl⟩ := three_bits_eq_adjacent_three_pows hcb hba habc.symm
                exact hn_cap (by rw [habc]; exact hsmall_lt 324 (by decide))
              · have hy2 : 2 ≤ y := by omega
                have hxy2 : y + 2 ≤ x := by omega
                have ha_cap := hMat.global_cap hBL hcb hba hy2 hxy2 habc.symm
                have hlt : 3 ^ x + 3 ^ y < 2 ^ (aCap + 1) := by
                  rw [habc]
                  have h2c_lt_b : 2 ^ c < 2 ^ b := Nat.pow_lt_pow_right (by decide) hcb
                  have h2bc : 2 ^ b + 2 ^ c < 2 ^ (b + 1) := by
                    calc 2 ^ b + 2 ^ c < 2 ^ b + 2 ^ b := Nat.add_lt_add_left h2c_lt_b _
                      _ = 2 ^ (b + 1) := by rw [← two_mul, pow_succ']
                  have h2b1_le : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hba
                  have h2a_le : 2 ^ a ≤ 2 ^ aCap := pow_le_pow_right₀ (by decide : 1 ≤ 2) ha_cap
                  calc 2 ^ a + 2 ^ b + 2 ^ c
                      = 2 ^ a + (2 ^ b + 2 ^ c) := Nat.add_assoc _ _ _
                    _ < 2 ^ a + 2 ^ a := Nat.add_lt_add_left (lt_of_lt_of_le h2bc h2b1_le) _
                    _ = 2 * 2 ^ a := (two_mul _).symm
                    _ ≤ 2 * 2 ^ aCap := Nat.mul_le_mul_left 2 h2a_le
                    _ = 2 ^ (aCap + 1) := (pow_succ' 2 aCap).symm
                exact hn_cap hlt
    · intro hmem
      exfalso
      unfold sengeStrausThreeTwoList at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hlt : n < 2 ^ (aCap + 1) := by
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact lt_two_pow_aCap_of_lt (k := 9) (by norm_num) (by decide)
      exact hn_cap hlt

/-! ## 6. Non-vacuity above `2^27` and `(2, 4)` infinite foil contrast -/

/-- **Non-vacuity above `2^27`:** the Stage-0 `SL₂(ℤ)` lower bound is inhabited at `a = 30 > 27`
(`2^30 > 2^27`), and `324 = 2^8 + 2^6 + 2^2 = 3^5 + 3^4` witnesses the top element of the
`17`-element `(3, 2)` classification. -/
example : (∃ a x : ℕ, 2 ^ 27 < 2 ^ a ∧ a ≤ aCap ∧
      (d32Lo : ℝ) ≤ (scale140 : ℝ) * |(a : ℝ) * Real.log 2 - (x : ℝ) * Real.log 3|) ∧
    (CollatzLean.popcount 324 ≤ 3 ∧ CollatzLean.base3Sum 324 ≤ 2 ∧ 324 ∈ sengeStrausThreeTwoList) := by
  refine ⟨⟨30, 19, by norm_num, by decide, step0_linear_form_lower_bound (by decide) (by decide)⟩, ?_⟩
  exact ⟨by decide, by
    have h := (senge_straus_three_two_le_four_quadrillion_iff 324
      (lt_two_pow_aCap_of_lt (by norm_num : 324 < 2 ^ 9) (by decide))).2
      (by decide)
    exact h.2, by decide⟩

/-- **`(2, 4)` Infinite Foil Contrast (`Collatz-Kill-Switches`):** changing base `3` to base `4`
destroys finiteness completely — infinitely many `4^k > 2^27` retain `popcount ≤ 3`. -/
theorem senge_straus_two_four_foil_unbounded (N : ℕ) :
    ∃ k, N < 4 ^ k ∧ CollatzLean.popcount (4 ^ k) ≤ 3 :=
  foil_24_popcount_le_three_unbounded N

end CollatzAnalytic.SengeStrausThreeTwoComplete

#print axioms CollatzAnalytic.SengeStrausThreeTwoComplete.powMod_eq
#print axioms CollatzAnalytic.SengeStrausThreeTwoComplete.two_pow_mod_three_40_ne_one
#print axioms CollatzAnalytic.SengeStrausThreeTwoComplete.three_pow_mod_two_64_ne_one
#print axioms CollatzAnalytic.SengeStrausThreeTwoComplete.logSuccDivBounds_sound
#print axioms CollatzAnalytic.SengeStrausThreeTwoComplete.step0_linear_form_lower_bound
#print axioms CollatzAnalytic.SengeStrausThreeTwoComplete.step0_branch_dichotomy
#print axioms CollatzAnalytic.SengeStrausThreeTwoComplete.senge_straus_three_two_le_four_quadrillion_iff
#print axioms CollatzAnalytic.SengeStrausThreeTwoComplete.senge_straus_three_two_complete_iff_of_log_caps
#print axioms CollatzAnalytic.SengeStrausThreeTwoComplete.senge_straus_two_four_foil_unbounded

