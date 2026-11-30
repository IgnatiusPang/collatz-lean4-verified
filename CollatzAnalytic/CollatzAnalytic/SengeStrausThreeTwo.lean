/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SengeStrausPopcountThree
import CollatzAnalytic.TightUnifiedKSwapClosure
import CollatzAnalytic.TwoSwapCutRotation

/-!
# Phase 75 Track 3: Dual `(2, 3)` LTE + `κ = 14` Sandwich on Senge–Straus `(3, 2)` & Barrier `B-46`

Advances Senge–Straus `(B₂, B₃) = (3, 2)` (`popcount n ≤ 3 ∧ base3Sum n ≤ 2`) and `m`-fold
`2`-block repeating Collatz `S`-unit cycles via dual `(2, 3)` LTE and `κ = 14` Padé bounds:

1. **Unconditional Sub-Family Classifications (`∀ a b c x y : ℕ`):**
   * `popcount_two_mul_three_pow_le_three_iff` (re-export from `SengeStrausPopcountThree`):
     `2 * 3^x` (`2, 6, 18, 162`).
   * `three_bits_eq_three_pow_add_one` (`y = 0`): `2^a + 2^b + 2^c = 3^x + 1` → `(4,3,2,3)` (`28`)
     or `(6,4,1,4)` (`82`), proved unconditionally via `2^b ∣ 3^(x-1) - 1` (`2^b ≤ 4(x-1)`),
     `pillai_effective_bound_tight`, and pure-kernel `by decide` over `3 ≤ x ≤ 324`.
   * `three_bits_eq_three_pow_add_three` (`y = 1`): `2^a + 2^b + 2^c = 3^x + 3` → `(6,4,2,4)` (`84`).
   * `three_bits_eq_adjacent_three_pows` (`x = y + 1`): `2^a + 2^b + 2^c = 3^(y+1) + 3^y` →
     `(8,6,2,4)` (`324`).
2. **Interior `κ = 14` Subleading-Clustering Clamp (`interior_three_two_kappa14_subleading_clamp`):**
   For `2^a + 2^b + 2^c = 3^x + 3^y`, `2^a ≤ max (3^y) (2^(b+1)) * (15 * 10^55 * a^14 + 1)`.
3. **Pure-Kernel `n < 3^350` Complete 17-Element Classification (`senge_straus_three_two_lt_three_pow_350_iff`):**
   `n < 3^350 → (popcount n ≤ 3 ∧ base3Sum n ≤ 2 ↔ n ∈ [0, 1, 2, 3, 4, 6, 9, 10, 12, 18, 28, 36, 81, 82, 84, 162, 324])`
   using a `2^20`-residue filter and `by decide` certificate (zero `ofReduceBool`).
4. **Barrier `B-46` (`five_term_senge_straus_dual_lte_unbounded_barrier`):**
   Single-exponent `2`-adic and `3`-adic LTE cannot bound the `5`-term interior because BOTH
   `(y, c) = (2, 1)` (`2^B ∣ 3^x + 7`) and `(a - b, c) = (2, 1)` (`3^Y ∣ 2^(b+2) + 2^b + 2`) admit
   arbitrarily large Hensel-lifted exponents `∀ B Y M`, with explicit `> 2^27` witnesses.
5. **`m`-Fold Repeating `2`-Block Collatz Cycle Collapse (`∀ m ≥ 1`) & `(2, 4)` Foil:**
   Any `m`-fold periodic repetition of an `S₀`-step Collatz block collapses to a primitive
   `S₀`-step cycle (`periodic_block_collatz_cycle_collapses`), closing all `m`-fold `2`-circuit
   repeating cycles via `no_nontrivial_cycle_m_le_34_unconditional`.
-/

namespace CollatzAnalytic.SengeStrausThreeTwo

open CollatzAnalytic.EffectivePillai23
open CollatzAnalytic.SengeStrausTwoTwo
open CollatzAnalytic.SengeStrausPopcountThree
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TightUnifiedKSwapClosure

/-! ## 1. Unconditional `(3, 2)` sub-family classifications (`y = 0`, `y = 1`, `x = y + 1`) -/

private theorem two_pow_succ_le_three_pow32 {a : ℕ} (ha : 2 ≤ a) : 2 ^ (a + 1) ≤ 3 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ, pow_succ]; omega

private theorem lin_lt_two_pow_32 : ∀ L : ℕ, 9 ≤ L → 15 * L + 205 < 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

private theorem fastOdd_two_pow_mul_odd32 (f b u : ℕ) (hb : b ≤ f) (hu : u % 2 = 1) :
    fastOdd f (2 ^ b * u) = u := by
  induction b generalizing f with
  | zero =>
    rw [pow_zero, one_mul]
    cases f with
    | zero => rfl
    | succ f' =>
      simp only [fastOdd]
      have hne : ¬ (0 < u ∧ u % 2 = 0) := by omega
      simp [hne]
  | succ b ih =>
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hu_pos : 0 < u := by omega
    have h2pos : 0 < 2 ^ (b + 1) * u := Nat.mul_pos Nat.one_le_two_pow hu_pos
    have h2ev : (2 ^ (b + 1) * u) % 2 = 0 := by
      rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
    have hdiv : (2 ^ (b + 1) * u) / 2 = 2 ^ b * u := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    simp only [fastOdd, h2pos, h2ev, and_self, ↓reduceIte, hdiv]
    exact ih f' (by omega)

/-- Incremental `p3 = 3^x` checker on `3 ≤ x < 325` for `2^a + 2^b + 3 = 3^x` (`3 ≤ b < a`,
`b ≤ 10`, `a ≤ 325`): only `x = 3` (`2^4 + 2^3 + 3 = 27`) passes. -/
def checkStepY0C2 (x p3 : ℕ) : Bool :=
  if x == 3 then true
  else
    let q := fastOdd 11 (p3 - 3)
    !(Nat.ble 2 q && fastOdd 326 (q - 1) == 1)

def checkRangeY0C2 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, x, p3 => checkStepY0C2 x p3 && checkRangeY0C2 fuel (x + 1) (p3 * 3)

private theorem checkRangeY0C2_sound (fuel start x : ℕ) (hx : start ≤ x) (hx_lt : x < start + fuel)
    (hc : checkRangeY0C2 fuel start (3 ^ start) = true) : checkStepY0C2 x (3 ^ x) = true := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    simp only [checkRangeY0C2, Bool.and_eq_true] at hc
    rcases Nat.eq_or_lt_of_le hx with rfl | hlt
    · exact hc.1
    · have hc2 := hc.2
      rw [← pow_succ] at hc2
      exact ih (start + 1) (by omega) (by omega) hc2

set_option maxRecDepth 200000 in
/-- Pure-kernel `by decide` certificate for `2^a + 2^b + 3 = 3^x` on `3 ≤ x < 325`. -/
theorem checkRangeY0C2_325_ok : checkRangeY0C2 322 3 27 = true := by decide

private theorem three_bits_add_three_bounds {a b x : ℕ} (hb : 3 ≤ b) (hab : b < a)
    (h : 2 ^ a + 2 ^ b + 3 = 3 ^ x) :
    a ≤ 325 ∧ x ≤ 324 ∧ b ≤ 10 ∧ 3 ≤ x := by
  have ha4 : 4 ≤ a := by omega
  have ha2 : 2 ≤ a := by omega
  have hx3 : 3 ≤ x := by
    have h2b : 8 ≤ 2 ^ b := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hb
      simpa using this
    have h2a : 16 ≤ 2 ^ a := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) ha4
      simpa using this
    by_contra hxlt
    have hxle2 : x ≤ 2 := by omega
    have h3le9 : 3 ^ x ≤ 9 := Nat.pow_le_pow_right (by decide : 0 < 3) hxle2
    omega
  have hx_lt_a : x < a := by
    by_contra hxge
    have hle : a ≤ x := by omega
    have h3a : 3 ^ a ≤ 3 ^ x := Nat.pow_le_pow_right (by decide : 0 < 3) hle
    have h2a1 : 2 ^ (a + 1) ≤ 3 ^ a := two_pow_succ_le_three_pow32 ha2
    have ha_sub : 3 ≤ a - 1 := by omega
    have h2b_le : 2 ^ b ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have h3_lt : 3 < 2 ^ (a - 1) := by
      have : 8 ≤ 2 ^ (a - 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha_sub
      omega
    have ha_split : 2 ^ a = 2 * 2 ^ (a - 1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega]
      rw [pow_succ']
    rw [pow_succ'] at h2a1
    omega
  have hdvd3 : 2 ^ b ∣ 3 * (3 ^ (x - 1) - 1) := by
    have ha_split : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by rw [← pow_add]; congr 1; omega
    have hx_split : 3 ^ x = 3 * 3 ^ (x - 1) := by
      conv_lhs => rw [show x = (x - 1) + 1 by omega]
      rw [pow_succ']
    have h1 : 1 ≤ 3 ^ (x - 1) := Nat.one_le_pow _ 3 (by decide)
    have hsub : 3 * (3 ^ (x - 1) - 1) = 3 ^ x - 3 := by
      have hxz : (3 : ℤ) ^ x = 3 * (3 : ℤ) ^ (x - 1) := by exact_mod_cast hx_split
      zify [h1, (by omega : 3 ≤ 3 ^ x)]; rw [hxz]; ring
    rw [hsub]
    refine ⟨2 ^ (a - b) + 1, ?_⟩
    have h3eq : 3 ^ x = 2 ^ b * (2 ^ (a - b) + 1) + 3 := by
      rw [← h, ha_split]; ring
    exact Nat.sub_eq_of_eq_add h3eq
  have hcop : Nat.Coprime (2 ^ b) 3 := Nat.Coprime.pow_left b (by decide)
  have hdvd : 2 ^ b ∣ 3 ^ (x - 1) - 1 := hcop.dvd_of_dvd_mul_left hdvd3
  have hlte : 2 ^ b ≤ 4 * (x - 1) := two_pow_dvd_three_pow_sub_one_le (x - 1) b (by omega) hdvd
  have hgap_small : 2 ^ b + 3 ≤ 4 * a := by omega
  have habs : |(2 : ℤ) ^ a - 3 ^ x| = ↑(2 ^ b + 3) := by
    have hz : (2 : ℤ) ^ a + (2 : ℤ) ^ b + 3 = (3 : ℤ) ^ x := by exact_mod_cast h
    have heq : (2 : ℤ) ^ a - (3 : ℤ) ^ x = -(((2 ^ b + 3 : ℕ) : ℤ)) := by push_cast; linarith
    rw [heq, abs_neg, Nat.abs_cast]
    push_cast; rfl
  have hpil := (pillai_effective_bound_tight (2 ^ b + 3) (by omega) a x habs).1
  set L := Nat.log 2 a
  have ha0 : a ≠ 0 := by omega
  have hpow_le : 2 ^ L ≤ a := Nat.pow_log_le_self 2 ha0
  have halt : a < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have h4a_lt : 4 * a < 2 ^ (L + 3) := by
    rw [show L + 3 = (L + 1) + 2 by omega, pow_add]; omega
  have hc1 : 2 ^ b + 3 ≤ 2 ^ (L + 3) := le_trans hgap_small h4a_lt.le
  have hc2 : 15 * 10 ^ 55 * a ^ 14 + 1 ≤ 2 ^ (14 * L + 202) := by
    have hpoly := poly_le_two_pow kappa14_tight_const_le a
    have hexp : 187 + 1 + 14 * (L + 1) = 14 * L + 202 := by omega
    simpa [L, hexp] using hpoly
  have h2a_le : 2 ^ a ≤ 2 ^ (15 * L + 205) := by
    calc 2 ^ a ≤ (2 ^ b + 3) * (15 * 10 ^ 55 * a ^ 14 + 1) := hpil
      _ ≤ 2 ^ (L + 3) * 2 ^ (14 * L + 202) := Nat.mul_le_mul hc1 hc2
      _ = 2 ^ (15 * L + 205) := by
        rw [← pow_add, show L + 3 + (14 * L + 202) = 15 * L + 205 by omega]
  have ha_le : a ≤ 15 * L + 205 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 h2a_le
  have hL_le8 : L ≤ 8 := by
    by_contra hL9
    have hlt := lin_lt_two_pow_32 L (by omega)
    omega
  have ha_le325 : a ≤ 325 := by omega
  have hx_le324 : x ≤ 324 := by omega
  have hb_le10 : b ≤ 10 := by
    by_contra hb11
    have h2b11 : 2 ^ 11 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    norm_num at h2b11; omega
  exact ⟨ha_le325, hx_le324, hb_le10, hx3⟩

private theorem three_bits_add_three_eq_pow_three {a b x : ℕ} (hb : 3 ≤ b) (hab : b < a)
    (h : 2 ^ a + 2 ^ b + 3 = 3 ^ x) : a = 4 ∧ b = 3 ∧ x = 3 := by
  obtain ⟨ha325, hx324, hb10, hx3⟩ := three_bits_add_three_bounds hb hab h
  have hx_eq3 : x = 3 := by
    by_contra hne3
    have hstep := checkRangeY0C2_sound 322 3 x hx3 (by omega) checkRangeY0C2_325_ok
    have hne3b : (x == 3) = false := beq_false_of_ne hne3
    have ha_split : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by rw [← pow_add]; congr 1; omega
    have hfac : 3 ^ x - 3 = 2 ^ b * (2 ^ (a - b) + 1) := by
      have h3eq : 3 ^ x = 2 ^ b * (2 ^ (a - b) + 1) + 3 := by rw [← h, ha_split]; ring
      exact Nat.sub_eq_of_eq_add h3eq
    have hu_odd : (2 ^ (a - b) + 1) % 2 = 1 := by
      obtain ⟨d, hd⟩ : ∃ d, a - b = d + 1 := ⟨a - b - 1, by omega⟩
      rw [hd, pow_succ']; omega
    have hq : fastOdd 11 (3 ^ x - 3) = 2 ^ (a - b) + 1 := by
      rw [hfac]
      exact fastOdd_two_pow_mul_odd32 11 b (2 ^ (a - b) + 1) (by omega) hu_odd
    have hq_ge2 : 2 ≤ 2 ^ (a - b) + 1 := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ a - b)
      omega
    have hq1 : fastOdd 326 ((2 ^ (a - b) + 1) - 1) = 1 := by
      rw [Nat.add_sub_cancel, show 2 ^ (a - b) = 2 ^ (a - b) * 1 from (mul_one _).symm]
      exact fastOdd_two_pow_mul_odd32 326 (a - b) 1 (by omega) (by decide)
    have hble : Nat.ble 2 (2 ^ (a - b) + 1) = true := Nat.ble_eq.mpr hq_ge2
    simp only [checkStepY0C2, hne3b, Bool.false_eq_true, ↓reduceIte, hq, hble, hq1,
      beq_self_eq_true, Bool.and_self, Bool.not_true] at hstep
  subst hx_eq3
  have h24 : 2 ^ a + 2 ^ b = 24 := by norm_num at h; omega
  have ha_le4 : a ≤ 4 := by
    by_contra ha5
    have h32 : 2 ^ 5 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hpb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    norm_num at h32; omega
  have ha_vals : a = 4 ∧ b = 3 := by
    rcases (by omega : a = 4) with rfl
    rcases (by omega : b = 3) with rfl
    exact ⟨rfl, rfl⟩
  exact ⟨ha_vals.1, ha_vals.2, rfl⟩

/-- **Unconditional `y = 0` Senge–Straus `(3, 2)` classification:**
`2^a + 2^b + 2^c = 3^x + 1` (`c < b < a`, `1 ≤ x`) holds iff
`(a, b, c, x) = (4, 3, 2, 3)` (`28`) or `(6, 4, 1, 4)` (`82`). -/
theorem three_bits_eq_three_pow_add_one {a b c x : ℕ} (hcb : c < b) (hba : b < a)
    (hx : 1 ≤ x) (h : 2 ^ a + 2 ^ b + 2 ^ c = 3 ^ x + 1) :
    (a = 4 ∧ b = 3 ∧ c = 2 ∧ x = 3) ∨ (a = 6 ∧ b = 4 ∧ c = 1 ∧ x = 4) := by
  have h3x : 2 ^ a + 2 ^ b + 2 ^ c = 3 ^ x + 3 ^ 0 := by simpa using h
  obtain ⟨hc1, hc2⟩ := three_two_lsb_clamp hcb hba hx h3x
  rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
  · right
    have h1 : 2 ^ a + 2 ^ b + 1 = 3 ^ x := by norm_num at h; omega
    obtain ⟨rfl, rfl, rfl⟩ := three_bits_eq_pow_three (by omega) hba h1
    exact ⟨rfl, rfl, rfl, rfl⟩
  · left
    have h3 : 2 ^ a + 2 ^ b + 3 = 3 ^ x := by norm_num at h; omega
    obtain ⟨rfl, rfl, rfl⟩ := three_bits_add_three_eq_pow_three (by omega) hba h3
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Unconditional `y = 1` Senge–Straus `(3, 2)` classification:**
`2^a + 2^b + 2^c = 3^x + 3` (`c < b < a`, `1 < x`) holds iff `(a, b, c, x) = (6, 4, 2, 4)` (`84`). -/
theorem three_bits_eq_three_pow_add_three {a b c x : ℕ} (hcb : c < b) (hba : b < a)
    (hx : 1 < x) (h : 2 ^ a + 2 ^ b + 2 ^ c = 3 ^ x + 3) :
    a = 6 ∧ b = 4 ∧ c = 2 ∧ x = 4 := by
  have h3x : 2 ^ a + 2 ^ b + 2 ^ c = 3 ^ x + 3 ^ 1 := by simpa using h
  obtain ⟨hc1, hc2⟩ := three_two_lsb_clamp hcb hba hx h3x
  rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
  · exfalso
    have h1 : 2 ^ a + 2 ^ b = 3 ^ x + 1 := by norm_num at h; omega
    have ha_split : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by rw [← pow_add]; congr 1; omega
    have hdvd : 2 ^ b ∣ 3 ^ x + 1 := ⟨2 ^ (a - b) + 1, by rw [← h1, ha_split]; ring⟩
    have hb2 : b ≤ 2 := two_pow_dvd_three_pow_add_one hdvd
    have hb_eq : b = 2 := by omega
    subst hb_eq
    have hmod3 : (2 ^ a + 2 ^ 2) % 3 = (3 ^ x + 1) % 3 := congrArg (· % 3) h1
    have h3d : 3 ∣ 3 ^ x := dvd_pow_self 3 (by omega)
    have h3z : 3 ^ x % 3 = 0 := Nat.mod_eq_zero_of_dvd h3d
    have hpow2 : ∀ t : ℕ, 2 ^ t % 3 = 1 ∨ 2 ^ t % 3 = 2 := by
      intro t; induction t with
      | zero => left; rfl
      | succ k ih => rw [pow_succ]; rcases ih with h1 | h2 <;> omega
    rcases hpow2 a with ha1 | ha2
    · rw [Nat.add_mod (2 ^ a), Nat.add_mod (3 ^ x), ha1, h3z] at hmod3; omega
    · have ha_min : 3 ≤ a := hba
      have hsub : 2 ^ a + 3 = 3 ^ x := by omega
      have hmod3' : (2 ^ a + 3) % 3 = 3 ^ x % 3 := congrArg (· % 3) hsub
      rw [Nat.add_mod (2 ^ a), ha2, h3z] at hmod3'; omega
  · have h31 : 2 ^ a + 2 ^ b + 1 = 3 ^ x := by norm_num at h; omega
    obtain ⟨rfl, rfl, rfl⟩ := three_bits_eq_pow_three (by omega) hba h31
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Unconditional adjacent `x = y + 1` Senge–Straus `(3, 2)` classification:**
`2^a + 2^b + 2^c = 3^(y + 1) + 3^y` (`c < b < a`) holds iff `(a, b, c, y) = (8, 6, 2, 4)` (`324`). -/
theorem three_bits_eq_adjacent_three_pows {a b c y : ℕ} (hcb : c < b) (hba : b < a)
    (h : 2 ^ a + 2 ^ b + 2 ^ c = 3 ^ (y + 1) + 3 ^ y) :
    a = 8 ∧ b = 6 ∧ c = 2 ∧ y = 4 := by
  have hyx : y < y + 1 := Nat.lt_succ_self y
  obtain ⟨hc1, hc2⟩ := three_two_lsb_clamp hcb hba hyx h
  have hrhs : 3 ^ (y + 1) + 3 ^ y = 4 * 3 ^ y := by rw [pow_succ']; ring
  rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
  · exfalso
    have h4a : 4 ∣ 2 ^ a := by
      have ha3 : 3 ≤ a := by omega
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
      rw [pow_add]; exact dvd_mul_left 4 _
    have h4b : 4 ∣ 2 ^ b := by
      have hb2 : 2 ≤ b := by omega
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
      rw [pow_add]; exact dvd_mul_left 4 _
    have hmod4 : (2 ^ a + 2 ^ b + 2 ^ 1) % 4 = (4 * 3 ^ y) % 4 := by rw [h, hrhs]
    have ha0 := Nat.mod_eq_zero_of_dvd h4a
    have hb0 := Nat.mod_eq_zero_of_dvd h4b
    omega
  · have ha_eq : 2 ^ a = 4 * 2 ^ (a - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    have hb_eq : 2 ^ b = 4 * 2 ^ (b - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    have h4div : 2 ^ (a - 2) + 2 ^ (b - 2) + 1 = 3 ^ y := by
      rw [ha_eq, hb_eq, hrhs] at h
      omega
    by_cases hb3 : b = 3
    · exfalso
      subst hb3
      have h31 : 2 ^ (a - 2) + 3 = 3 ^ y := by norm_num at h4div; exact h4div
      rcases Nat.eq_zero_or_pos y with rfl | hypos
      · have h1 : 1 ≤ 2 ^ (a - 2) := Nat.one_le_two_pow
        norm_num at h31
      · have h3d : 3 ∣ 3 ^ y := dvd_pow_self 3 hypos.ne'
        have hmod3 : (2 ^ (a - 2) + 3) % 3 = 3 ^ y % 3 := congrArg (· % 3) h31
        have hpow2 : ∀ t : ℕ, 2 ^ t % 3 = 1 ∨ 2 ^ t % 3 = 2 := by
          intro t; induction t with
          | zero => left; rfl
          | succ k ih => rw [pow_succ]; rcases ih with h1 | h2 <;> omega
        have h3z := Nat.mod_eq_zero_of_dvd h3d
        rcases hpow2 (a - 2) with h1 | h2 <;> omega
    · obtain ⟨ha', hb', rfl⟩ := three_bits_eq_pow_three (by omega) (by omega) h4div
      exact ⟨by omega, by omega, rfl, rfl⟩

/-! ## 2. Interior `κ = 14` subleading-clustering clamp -/

/-- **Interior `κ = 14` subleading-clustering clamp:** for every solution to
`2^a + 2^b + 2^c = 3^x + 3^y` (`c < b < a`, `y < x`), both leading powers are clamped
by the subleading scale `g := max (3^y) (2^(b + 1))` times `15 · 10^55 · a^14 + 2`. -/
theorem interior_three_two_kappa14_subleading_clamp {a b c x y : ℕ}
    (hcb : c < b) (_hba : b < a) (_hyx : y < x)
    (h : 2 ^ a + 2 ^ b + 2 ^ c = 3 ^ x + 3 ^ y) :
    2 ^ a ≤ max (3 ^ y) (2 ^ (b + 1)) * (15 * 10 ^ 55 * a ^ 14 + 1) ∧
    3 ^ x ≤ max (3 ^ y) (2 ^ (b + 1)) * (15 * 10 ^ 55 * a ^ 14 + 2) := by
  let g := max (3 ^ y) (2 ^ (b + 1))
  have hg1 : 1 ≤ g := le_trans (Nat.one_le_pow y 3 (by decide)) (le_max_left _ _)
  have hcb_pow : 2 ^ c < 2 ^ b := Nat.pow_lt_pow_right (by decide : 1 < 2) hcb
  have hbc_lt : 2 ^ b + 2 ^ c ≤ 2 ^ (b + 1) := by rw [pow_succ']; omega
  have h1 : 2 ^ a ≤ 3 ^ x + g := by
    have h3y_le : 3 ^ y ≤ g := le_max_left _ _
    exact le_trans (Nat.le_add_right _ _) (by rw [← add_assoc, h]; exact Nat.add_le_add_left h3y_le _)
  have h2 : 3 ^ x ≤ 2 ^ a + g := by
    have h2b_le : 2 ^ (b + 1) ≤ g := le_max_right _ _
    exact le_trans (Nat.le_add_right _ _)
      (by rw [← h, add_assoc]; exact Nat.add_le_add_left (le_trans hbc_lt h2b_le) _)
  exact pillai_gap_lower linearFormMeasure23_kappa14_tight hg1 h1 h2

/-! ## 3. Complete pure-kernel classification for `n < 3 ^ 350` (`17` elements) -/

/-- The `17` integers below `3^350` with `popcount n ≤ 3` and `base3Sum n ≤ 2`. -/
def sengeStrausThreeTwoList : List ℕ :=
  [0, 1, 2, 3, 4, 6, 9, 10, 12, 18, 28, 36, 81, 82, 84, 162, 324]

private def fastPopCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => (n % 2) + fastPopCount fuel (n / 2)

private theorem fastPopCount_eq : ∀ (f n : ℕ), n < 2 ^ f → fastPopCount f n = CollatzLean.popcount n
  | 0, n, hn => by
    have h0 : n = 0 := by omega
    subst h0; rfl
  | f + 1, n, hn => by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have ih := fastPopCount_eq f 0 (Nat.pow_pos (by decide))
      simpa [fastPopCount, CollatzLean.popcount_zero] using ih
    · have hlt : n / 2 < 2 ^ f := by rw [pow_succ'] at hn; omega
      have ih := fastPopCount_eq f (n / 2) hlt
      rw [fastPopCount, ih, CollatzLean.popcount_step n hn_pos]
      omega

private theorem popcount_two_pow_add_le_two {u v : ℕ} :
    CollatzLean.popcount (2 ^ u + 2 ^ v) ≤ 2 := by
  rcases Nat.lt_trichotomy u v with huv | rfl | huv
  · have hlt : 2 ^ u < 2 ^ v := Nat.pow_lt_pow_right (by decide : 1 < 2) huv
    rw [add_comm, show 2 ^ v + 2 ^ u = 2 ^ v * 1 + 2 ^ u by ring,
      CollatzLean.popcount_add_mul_two_pow v 1 (2 ^ u) hlt, CollatzLean.popcount_one]
    have hp : CollatzLean.popcount (2 ^ u) = 1 := by
      simpa [CollatzLean.popcount_one] using CollatzLean.popcount_mul_two_pow u 1
    omega
  · rw [show 2 ^ u + 2 ^ u = 2 ^ (u + 1) * 1 by rw [pow_succ']; ring]
    have hp : CollatzLean.popcount (2 ^ (u + 1) * 1) = 1 := by
      rw [CollatzLean.popcount_mul_two_pow, CollatzLean.popcount_one]
    omega
  · have hlt : 2 ^ v < 2 ^ u := Nat.pow_lt_pow_right (by decide : 1 < 2) huv
    rw [show 2 ^ u + 2 ^ v = 2 ^ u * 1 + 2 ^ v by ring,
      CollatzLean.popcount_add_mul_two_pow u 1 (2 ^ v) hlt, CollatzLean.popcount_one]
    have hp : CollatzLean.popcount (2 ^ v) = 1 := by
      simpa [CollatzLean.popcount_one] using CollatzLean.popcount_mul_two_pow v 1
    omega

private theorem isBinarySparseThree_of_popcount_eq_three {n : ℕ}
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

private theorem base3Sum_le_one_forms32 (n : ℕ) :
    n ≠ 0 → CollatzLean.base3Sum n ≤ 1 → ∃ x : ℕ, n = 3 ^ x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hsum
    have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hstep := CollatzLean.base3Sum_step hpos
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
    · have hdiv_pos : n / 3 ≠ 0 := by omega
      obtain ⟨x, hx⟩ := ih (n / 3) (by omega) hdiv_pos (by omega)
      exact ⟨x + 1, by rw [pow_succ']; omega⟩
    · have hdiv_zero : n / 3 = 0 := by
        by_contra hdz
        have hpos' : 0 < n / 3 := Nat.pos_of_ne_zero hdz
        have hne : CollatzLean.base3Sum (n / 3) ≠ 0 := by
          intro hz
          have hs := CollatzLean.base3Sum_step hpos'
          have : ∀ m, CollatzLean.base3Sum m = 0 → m = 0 := by
            intro m
            induction m using Nat.strong_induction_on with
            | ind m ihm =>
              intro hm0
              rcases Nat.eq_zero_or_pos m with rfl | hmpos
              · rfl
              · have hs' := CollatzLean.base3Sum_step hmpos
                have hd0 := ihm (m / 3) (by omega) (by omega)
                omega
          exact hdz (this (n / 3) hz)
        omega
      exact ⟨0, by rw [pow_zero]; omega⟩
    · omega

private theorem base3Sum_le_two_forms (n : ℕ) :
    n ≠ 0 → CollatzLean.base3Sum n ≤ 2 →
      (∃ x : ℕ, n = 3 ^ x) ∨ (∃ x : ℕ, n = 2 * 3 ^ x) ∨
        (∃ x y : ℕ, y < x ∧ n = 3 ^ x + 3 ^ y) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hsum
    have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hstep := CollatzLean.base3Sum_step hpos
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
    · have hdiv_pos : n / 3 ≠ 0 := by omega
      rcases ih (n / 3) (by omega) hdiv_pos (by omega) with
        ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, y, hyx, hx⟩
      · left; exact ⟨x + 1, by rw [pow_succ']; omega⟩
      · right; left; exact ⟨x + 1, by rw [pow_succ']; omega⟩
      · right; right; exact ⟨x + 1, y + 1, by omega, by rw [pow_succ', pow_succ']; omega⟩
    · rcases Nat.eq_zero_or_pos (n / 3) with hd0 | hdpos
      · left; exact ⟨0, by rw [pow_zero]; omega⟩
      · obtain ⟨x, hx⟩ := base3Sum_le_one_forms32 (n / 3) hdpos.ne' (by omega)
        right; right; refine ⟨x + 1, 0, by omega, ?_⟩
        rw [pow_succ', pow_zero]; omega
    · have hdiv_zero : n / 3 = 0 := by
        by_contra hdz
        have hpos' : 0 < n / 3 := Nat.pos_of_ne_zero hdz
        have : ∀ m, CollatzLean.base3Sum m = 0 → m = 0 := by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ihm =>
            intro hm0
            rcases Nat.eq_zero_or_pos m with rfl | hmpos
            · rfl
            · have hs' := CollatzLean.base3Sum_step hmpos
              have hd0 := ihm (m / 3) (by omega) (by omega)
              omega
        exact hdz (this (n / 3) (by omega))
      right; left; exact ⟨0, by rw [pow_zero]; omega⟩

private def isSenge32 (s : ℕ) : Bool :=
  decide (s ∈ sengeStrausThreeTwoList)

private lemma isSenge32_sound {s : ℕ} (h : isSenge32 s = true) :
    s ∈ sengeStrausThreeTwoList :=
  of_decide_eq_true h

private def checkSmallPairsY (p3x y p3y : ℕ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
    let s := p3x + p3y
    let ok := if Nat.ble (fastPopCount 24 s) 3 then isSenge32 s else true
    ok && checkSmallPairsY p3x (y + 1) (p3y * 3) rem

private def checkSmallRangeX : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, x, p3x => checkSmallPairsY p3x 0 1 x && checkSmallRangeX fuel (x + 1) (p3x * 3)

private lemma checkSmallPairsY_aux (x d : ℕ) :
    ∀ y0 rem, d < rem →
      checkSmallPairsY (3 ^ x) y0 (3 ^ y0) rem = true →
      fastPopCount 24 (3 ^ x + 3 ^ (y0 + d)) ≤ 3 →
      3 ^ x + 3 ^ (y0 + d) ∈ sengeStrausThreeTwoList := by
  induction d with
  | zero =>
    intro y0 rem hlt hc hf
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    simp only [Nat.add_zero, checkSmallPairsY, Bool.and_eq_true] at hc hf ⊢
    have hble : Nat.ble (fastPopCount 24 (3 ^ x + 3 ^ y0)) 3 = true := Nat.ble_eq.mpr hf
    have h1 := hc.1
    simp only [hble, ↓reduceIte] at h1
    exact isSenge32_sound h1
  | succ d ih =>
    intro y0 rem hlt hc hf
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    simp only [checkSmallPairsY, Bool.and_eq_true] at hc
    have hc2 := hc.2
    rw [← pow_succ] at hc2
    have hf' : fastPopCount 24 (3 ^ x + 3 ^ ((y0 + 1) + d)) ≤ 3 := by
      simpa [Nat.add_assoc, Nat.add_comm 1 d] using hf
    have hih := ih (y0 + 1) rem' (by omega) hc2 hf'
    simpa [Nat.add_assoc, Nat.add_comm 1 d] using hih

private theorem checkSmallPairsY_sound (x y0 y : ℕ) (hy0 : y0 ≤ y) (hyx : y < x)
    (h : checkSmallPairsY (3 ^ x) y0 (3 ^ y0) (x - y0) = true)
    (hle : fastPopCount 24 (3 ^ x + 3 ^ y) ≤ 3) :
    3 ^ x + 3 ^ y ∈ sengeStrausThreeTwoList := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hy0
  exact checkSmallPairsY_aux x d y0 (x - y0) (by omega) h hle

private theorem checkSmallRangeX_sound (fuel start x y : ℕ) (hx : start ≤ x)
    (hx_lt : x < start + fuel) (hy : y < x)
    (hc : checkSmallRangeX fuel start (3 ^ start) = true)
    (hle : fastPopCount 24 (3 ^ x + 3 ^ y) ≤ 3) :
    3 ^ x + 3 ^ y ∈ sengeStrausThreeTwoList := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    simp only [checkSmallRangeX, Bool.and_eq_true] at hc
    rcases Nat.eq_or_lt_of_le hx with rfl | hlt
    · exact checkSmallPairsY_sound start 0 y (Nat.zero_le y) hy (by simpa using hc.1) hle
    · have hc2 := hc.2
      rw [← pow_succ] at hc2
      exact ih (start + 1) (by omega) (by omega) hc2

private theorem checkSmallRange_14_ok : checkSmallRangeX 14 0 1 = true := by decide

private def checkLargePair (p3x px20 : ℕ) (yp : ℕ × ℕ) : Bool :=
  let m := (px20 + yp.2) % 1048576
  let r8 := m % 8
  if (r8 == 2 || r8 == 4 || r8 == 6) && Nat.ble (fastPopCount 20 m) 2 then
    Nat.ble 4 (fastPopCount 560 (p3x + 3 ^ yp.1))
  else true

private def checkLargeRange : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, _, _ => true
  | fuel + 1, x, p3x, px20, prev =>
    let ok := if Nat.ble 14 x then prev.all (checkLargePair p3x px20) else true
    ok && checkLargeRange fuel (x + 1) (p3x * 3) ((px20 * 3) % 1048576) ((x, px20) :: prev)

private theorem checkLargeRange_sound (fuel start x : ℕ)
    (prev : List (ℕ × ℕ)) (hprev : ∀ y, y < start → (y, 3 ^ y % 1048576) ∈ prev)
    (hx_lo : start ≤ x) (hx_hi : x < start + fuel) (hx14 : 14 ≤ x)
    (hc : checkLargeRange fuel start (3 ^ start) (3 ^ start % 1048576) prev = true) :
    ∀ y, y < x → checkLargePair (3 ^ x) (3 ^ x % 1048576) (y, 3 ^ y % 1048576) = true := by
  induction fuel generalizing start prev with
  | zero => omega
  | succ fuel ih =>
    simp only [checkLargeRange, Bool.and_eq_true] at hc
    rcases Nat.eq_or_lt_of_le hx_lo with rfl | hlt
    · intro y hy
      have h14b : Nat.ble 14 start = true := Nat.ble_eq.mpr hx14
      have hall := hc.1
      simp only [h14b, ↓reduceIte, List.all_eq_true] at hall
      exact hall _ (hprev y hy)
    · have hc2 := hc.2
      have hpow : 3 ^ start * 3 = 3 ^ (start + 1) := (pow_succ 3 start).symm
      have hmod : (3 ^ start % 1048576 * 3) % 1048576 = 3 ^ (start + 1) % 1048576 := by
        rw [pow_succ]; omega
      rw [hpow, hmod] at hc2
      refine ih (start + 1) ((start, 3 ^ start % 1048576) :: prev) ?_ (by omega) (by omega) hc2
      intro y hy
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hy) with rfl | hys
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hprev y hys)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
/-- Pure-kernel `by decide` certificate for `14 ≤ x < 350, y < x` via `2^20`-residue filtering. -/
theorem checkLargeRange_350_ok : checkLargeRange 350 0 1 1 [] = true := by decide

private theorem base3Sum_three_pow32 (k : ℕ) : CollatzLean.base3Sum (3 ^ k) = 1 := by
  induction k with
  | zero =>
    have h1 := CollatzLean.base3Sum_three_mul_add (n := 0) (r := 1) (by decide)
    simpa [CollatzLean.base3Sum_zero] using h1
  | succ k ih =>
    have hmul := CollatzLean.base3Sum_three_mul_add (n := 3 ^ k) (r := 0) (by decide)
    rw [pow_succ', add_zero] at *
    simpa [ih] using hmul

private theorem base3Sum_three_pow_add32 :
    ∀ (y x : ℕ), y < x → CollatzLean.base3Sum (3 ^ x + 3 ^ y) = 2 := by
  intro y
  induction y with
  | zero =>
    intro x hx
    obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    rw [pow_succ', pow_zero]
    have hpos : 0 < 3 * 3 ^ x' + 1 := by omega
    rw [CollatzLean.base3Sum_step hpos]
    have hmod : (3 * 3 ^ x' + 1) % 3 = 1 := by omega
    have hdiv : (3 * 3 ^ x' + 1) / 3 = 3 ^ x' := by omega
    rw [hmod, hdiv, base3Sum_three_pow32]
  | succ y ih =>
    intro x hx
    obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    rw [pow_succ', pow_succ', show 3 * 3 ^ x' + 3 * 3 ^ y = 3 * (3 ^ x' + 3 ^ y) + 0 by ring]
    have hmul := CollatzLean.base3Sum_three_mul_add (n := 3 ^ x' + 3 ^ y) (r := 0) (by decide)
    simp only [hmul, Nat.zero_add]
    exact ih x' (by omega)

set_option exponentiation.threshold 512 in
private theorem three_bits_sum_lt_three_pow_350 {x y : ℕ} (hyx : y < x) (hx350 : x < 350)
    (hp : CollatzLean.popcount (3 ^ x + 3 ^ y) ≤ 3) :
    3 ^ x + 3 ^ y ∈ sengeStrausThreeTwoList := by
  rcases Nat.lt_or_ge x 14 with hx14 | hx14
  · have hlt24 : 3 ^ x + 3 ^ y < 2 ^ 24 := by
      have h3x : 3 ^ x ≤ 3 ^ 13 := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
      have h3y : 3 ^ y ≤ 3 ^ 13 := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
      have h24 : 3 ^ 13 + 3 ^ 13 < 2 ^ 24 := by decide
      omega
    have hf : fastPopCount 24 (3 ^ x + 3 ^ y) ≤ 3 := by
      rw [fastPopCount_eq 24 _ hlt24]; exact hp
    exact checkSmallRangeX_sound 14 0 x y (Nat.zero_le x) hx14 hyx checkSmallRange_14_ok hf
  · by_cases hp2 : CollatzLean.popcount (3 ^ x + 3 ^ y) ≤ 2
    · have hb3 : CollatzLean.base3Sum (3 ^ x + 3 ^ y) ≤ 2 := by
        rw [base3Sum_three_pow_add32 y x hyx]
      have hmem := (senge_straus_popcount_base3Sum_iff (3 ^ x + 3 ^ y)).1 ⟨hp2, hb3⟩
      revert hmem
      unfold sengeStrausDigitList
      intro hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;> (rw [h]; decide)
    · have hp3 : CollatzLean.popcount (3 ^ x + 3 ^ y) = 3 := by omega
      obtain ⟨a, b, c, hcb, hba, habc⟩ := isBinarySparseThree_of_popcount_eq_three hp3
      obtain ⟨hc1, hc2⟩ := three_two_lsb_clamp hcb hba hyx habc.symm
      have ha20 : 20 ≤ a := by
        have h314 : 2 ^ 22 < 3 ^ 14 := by decide
        have h3x_ge : 3 ^ 14 ≤ 3 ^ x := Nat.pow_le_pow_right (by decide : 0 < 3) hx14
        have h3y_pos : 0 < 3 ^ y := Nat.pow_pos (by decide)
        have h2a_gt : 2 ^ 22 < 2 ^ a + 2 ^ b + 2 ^ c := by rw [← habc]; omega
        have h2b_lt : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by decide : 1 < 2) hba
        have h2c_lt : 2 ^ c < 2 ^ a := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
        have h4_2a : 2 ^ 22 < 4 * 2 ^ a := by omega
        by_contra ha19
        have : 2 ^ a ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have : 4 * 2 ^ 19 ≤ 2 ^ 22 := by decide
        omega
      have ha_dvd : 1048576 ∣ 2 ^ a := by
        rw [show (1048576 : ℕ) = 2 ^ 20 by decide]
        exact Nat.pow_dvd_pow 2 ha20
      have hmod20 : (3 ^ x + 3 ^ y) % 1048576 = (2 ^ b + 2 ^ c) % 1048576 := by
        rw [habc, add_assoc]
        obtain ⟨k, hk⟩ := ha_dvd
        rw [hk, add_comm (1048576 * k), Nat.add_mul_mod_self_left]
      let m := (3 ^ x % 1048576 + 3 ^ y % 1048576) % 1048576
      have hm_eq : m = (2 ^ b + 2 ^ c) % 1048576 := by
        dsimp [m]; rw [← Nat.add_mod]; exact hmod20
      have hm_lt : m < 2 ^ 20 := by
        dsimp [m]; exact Nat.mod_lt _ (by decide)
      have hm_pop : fastPopCount 20 m ≤ 2 := by
        rw [fastPopCount_eq 20 m hm_lt, hm_eq]
        by_cases hb20 : 20 ≤ b
        · have hb_dvd : 1048576 ∣ 2 ^ b := by
            rw [show (1048576 : ℕ) = 2 ^ 20 by decide]
            exact Nat.pow_dvd_pow 2 hb20
          obtain ⟨k, hk⟩ := hb_dvd
          rw [hk, Nat.mul_add_mod, Nat.mod_eq_of_lt]
          · have : CollatzLean.popcount (2 ^ c) = 1 := by
              simpa [CollatzLean.popcount_one] using CollatzLean.popcount_mul_two_pow c 1
            omega
          · rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl <;> decide
        · have h2bc_lt : 2 ^ b + 2 ^ c < 1048576 := by
            have hb19 : 2 ^ b ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            have hc4 : 2 ^ c ≤ 4 := by rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl <;> decide
            omega
          rw [Nat.mod_eq_of_lt h2bc_lt]
          exact popcount_two_pow_add_le_two
      have hm_r8 : m % 8 = 2 ∨ m % 8 = 4 ∨ m % 8 = 6 := by
        rw [hm_eq, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 1048576)]
        rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
        · by_cases hb2 : b = 2
          · subst hb2; right; right; decide
          · have hb3 : 3 ≤ b := by omega
            have hd8 : 8 ∣ 2 ^ b := by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 hb3
            obtain ⟨q, hq⟩ := hd8
            rw [hq]; left; omega
        · have hb3 : 3 ≤ b := by omega
          have hd8 : 8 ∣ 2 ^ b := by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 hb3
          obtain ⟨q, hq⟩ := hd8
          rw [hq]; right; left; omega
      have hchk := checkLargeRange_sound 350 0 x [] (fun _ h => by omega) (Nat.zero_le x)
        hx350 hx14 checkLargeRange_350_ok y hyx
      have hlt560 : 3 ^ x + 3 ^ y < 2 ^ 560 := by
        have h10 : 3 ^ 10 < 2 ^ 16 := by decide
        have h350 : 3 ^ 350 < 2 ^ 560 := by
          rw [show (350 : ℕ) = 10 * 35 by decide, show (560 : ℕ) = 16 * 35 by decide,
            pow_mul, pow_mul]
          exact Nat.pow_lt_pow_left h10 (by decide)
        have h3x : 3 ^ x ≤ 3 ^ 349 := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
        have h3y : 3 ^ y ≤ 3 ^ 349 := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
        have h350_eq : 3 ^ 350 = 3 * 3 ^ 349 := by rw [pow_succ']
        generalize (3 ^ 349 : ℕ) = p349 at h3x h3y h350_eq
        generalize (3 ^ 350 : ℕ) = p350 at h350 h350_eq
        omega
      have hble2 : Nat.ble (fastPopCount 20 m) 2 = true := Nat.ble_eq.mpr hm_pop
      have hr8b : (m % 8 == 2 || m % 8 == 4 || m % 8 == 6) = true := by
        rcases hm_r8 with h | h | h <;> simp [h]
      simp only [checkLargePair] at hchk
      change (if (m % 8 == 2 || m % 8 == 4 || m % 8 == 6) && Nat.ble (fastPopCount 20 m) 2
          then Nat.ble 4 (fastPopCount 560 (3 ^ x + 3 ^ y)) else true) = true at hchk
      simp only [hr8b, hble2, Bool.and_true, ↓reduceIte] at hchk
      have h4le : 4 ≤ fastPopCount 560 (3 ^ x + 3 ^ y) := Nat.le_of_ble_eq_true hchk
      rw [fastPopCount_eq 560 _ hlt560] at h4le
      omega

set_option exponentiation.threshold 512 in
/-- **Complete `{2, 3, ∞}` classification below `3^350` (`17` solutions):**
for every `n < 3 ^ 350`, `popcount n ≤ 3 ∧ base3Sum n ≤ 2` iff
`n ∈ [0, 1, 2, 3, 4, 6, 9, 10, 12, 18, 28, 36, 81, 82, 84, 162, 324]`. -/
theorem senge_straus_three_two_lt_three_pow_350_iff (n : ℕ) (hn : n < 3 ^ 350) :
    (CollatzLean.popcount n ≤ 3 ∧ CollatzLean.base3Sum n ≤ 2) ↔
      n ∈ sengeStrausThreeTwoList := by
  constructor
  · rintro ⟨h2, h3⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · decide
    · rcases base3Sum_le_two_forms n hn_pos.ne' h3 with
        ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, hyx, rfl⟩
      · have hx := (popcount_three_pow_le_three_iff x).1 h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> decide
      · have hx := (popcount_two_mul_three_pow_le_three_iff x).1 h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> decide
      · have h3x : 3 ^ x ≤ 3 ^ x + 3 ^ y := Nat.le_add_right _ _
        have hx350 : x < 350 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).1 (lt_of_le_of_lt h3x hn)
        exact three_bits_sum_lt_three_pow_350 hyx hx350 h2
  · intro hmem
    simp only [sengeStrausThreeTwoList, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by rw [CollatzLean.base3Sum_zero]; omega⟩
    · have hb : CollatzLean.base3Sum (3 ^ 0) = 1 := base3Sum_three_pow32 0
      norm_num at hb; exact ⟨by decide, by omega⟩
    · have h2 : CollatzLean.base3Sum (2 : ℕ) ≤ 2 :=
        (senge_straus_popcount_base3Sum_iff 2).2 (by decide) |>.2
      exact ⟨by decide, h2⟩
    · have hb : CollatzLean.base3Sum (3 ^ 1) = 1 := base3Sum_three_pow32 1
      norm_num at hb; exact ⟨by decide, by omega⟩
    · have h4 : CollatzLean.base3Sum (4 : ℕ) ≤ 2 :=
        (senge_straus_popcount_base3Sum_iff 4).2 (by decide) |>.2
      exact ⟨by decide, h4⟩
    · have h6 : CollatzLean.base3Sum (6 : ℕ) ≤ 2 :=
        (senge_straus_popcount_base3Sum_iff 6).2 (by decide) |>.2
      exact ⟨by decide, h6⟩
    · have hb : CollatzLean.base3Sum (3 ^ 2) = 1 := base3Sum_three_pow32 2
      norm_num at hb; exact ⟨by decide, by omega⟩
    · have h10 : CollatzLean.base3Sum (10 : ℕ) ≤ 2 :=
        (senge_straus_popcount_base3Sum_iff 10).2 (by decide) |>.2
      exact ⟨by decide, h10⟩
    · have h12 : CollatzLean.base3Sum (12 : ℕ) ≤ 2 :=
        (senge_straus_popcount_base3Sum_iff 12).2 (by decide) |>.2
      exact ⟨by decide, h12⟩
    · have h18 : CollatzLean.base3Sum (18 : ℕ) ≤ 2 :=
        (senge_straus_popcount_base3Sum_iff 18).2 (by decide) |>.2
      exact ⟨by decide, h18⟩
    · have hb := base3Sum_three_pow_add32 0 3 (by decide)
      norm_num at hb; exact ⟨by decide, by omega⟩
    · have h36 : CollatzLean.base3Sum (36 : ℕ) ≤ 2 :=
        (senge_straus_popcount_base3Sum_iff 36).2 (by decide) |>.2
      exact ⟨by decide, h36⟩
    · have hb : CollatzLean.base3Sum (3 ^ 4) = 1 := base3Sum_three_pow32 4
      norm_num at hb; exact ⟨by decide, by omega⟩
    · have hb := base3Sum_three_pow_add32 0 4 (by decide)
      norm_num at hb; exact ⟨by decide, by omega⟩
    · have hb := base3Sum_three_pow_add32 1 4 (by decide)
      norm_num at hb; exact ⟨by decide, by omega⟩
    · have hm := CollatzLean.base3Sum_three_mul_add (n := 54) (r := 0) (by decide)
      have h54 := CollatzLean.base3Sum_three_mul_add (n := 18) (r := 0) (by decide)
      have h18 : CollatzLean.base3Sum (18 : ℕ) ≤ 2 :=
        (senge_straus_popcount_base3Sum_iff 18).2 (by decide) |>.2
      norm_num at hm h54; exact ⟨by decide, by omega⟩
    · have hb := base3Sum_three_pow_add32 4 5 (by decide)
      norm_num at hb; exact ⟨by decide, by omega⟩

/-! ## 4. Barrier `B-46`: 5-term Senge–Straus dual `(2, 3)` LTE unboundedness -/

private theorem nine_pow_two_pow_hensel :
    ∀ m : ℕ, ∃ u : ℕ, u % 2 = 1 ∧ 9 ^ (2 ^ m) = 1 + 2 ^ (m + 3) * u
  | 0 => ⟨1, by decide, by decide⟩
  | m + 1 => by
    obtain ⟨u, hu_odd, hu⟩ := nine_pow_two_pow_hensel m
    refine ⟨u + 2 ^ (m + 2) * u ^ 2, ?_, ?_⟩
    · have h2 : (2 ^ (m + 2) * u ^ 2) % 2 = 0 := by
        rw [show m + 2 = (m + 1) + 1 by omega, pow_succ', mul_assoc]
        exact Nat.mul_mod_right 2 _
      omega
    · have hsq : 9 ^ (2 ^ (m + 1)) = 9 ^ (2 ^ m) * 9 ^ (2 ^ m) := by
        rw [pow_succ, mul_two, pow_add]
      have hpow2 : 2 ^ (m + 1 + 3) = 2 * 2 ^ (m + 3) := by
        rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ']
      have hpow3 : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by
        rw [show m + 3 = (m + 2) + 1 by omega, pow_succ']
      rw [hsq, hu, hpow2]
      calc (1 + 2 ^ (m + 3) * u) * (1 + 2 ^ (m + 3) * u)
          = 1 + 2 * 2 ^ (m + 3) * u + (2 ^ (m + 3) * (2 ^ (m + 3) * u ^ 2)) := by ring
        _ = 1 + 2 * 2 ^ (m + 3) * (u + 2 ^ (m + 2) * u ^ 2) := by
            nth_rw 2 [hpow3]; ring

private theorem nine_pow_plus_seven_hensel :
    ∀ m : ℕ, ∃ k : ℕ, 2 ^ (m + 4) ∣ 9 ^ k + 7
  | 0 => ⟨1, by decide⟩
  | m + 1 => by
    obtain ⟨k, ⟨q, hq⟩⟩ := nine_pow_plus_seven_hensel m
    obtain ⟨u, hu_odd, hu⟩ := nine_pow_two_pow_hensel (m + 1)
    by_cases hqe : q % 2 = 0
    · obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hqe
      refine ⟨k, t, ?_⟩
      rw [hq, show m + 1 + 4 = (m + 4) + 1 by omega, pow_succ']
      ring
    · refine ⟨k + 2 ^ (m + 1), ?_⟩
      have h9odd : 9 ^ k % 2 = 1 := by
        have h_all : ∀ j : ℕ, 9 ^ j % 2 = 1 := by
          intro j
          induction j with
          | zero => rfl
          | succ j ih => rw [pow_succ, Nat.mul_mod, ih]
        exact h_all k
      have hqu_ev : 2 ∣ q + 9 ^ k * u := by
        have h9u : (9 ^ k * u) % 2 = 1 := by rw [Nat.mul_mod, h9odd, hu_odd]
        omega
      obtain ⟨t, ht⟩ := hqu_ev
      refine ⟨t, ?_⟩
      have hu' : 9 ^ 2 ^ (m + 1) = 1 + 2 ^ (m + 4) * u := by
        simpa [show m + 1 + 3 = m + 4 by omega] using hu
      calc 9 ^ (k + 2 ^ (m + 1)) + 7
          = 9 ^ k * (1 + 2 ^ (m + 4) * u) + 7 := by rw [pow_add, hu']
        _ = (9 ^ k + 7) + 2 ^ (m + 4) * (9 ^ k * u) := by ring
        _ = 2 ^ (m + 4) * (q + 9 ^ k * u) := by rw [hq]; ring
        _ = 2 ^ (m + 1 + 4) * t := by
            rw [ht, show m + 1 + 4 = (m + 4) + 1 by omega, pow_succ']; ring

private theorem two_pow_two_mul_three_pow_hensel :
    ∀ m : ℕ, ∃ v : ℕ, v % 3 ≠ 0 ∧ 2 ^ (2 * 3 ^ m) = 1 + 3 ^ (m + 1) * v
  | 0 => ⟨1, by decide, by decide⟩
  | m + 1 => by
    obtain ⟨v, hv3, hv⟩ := two_pow_two_mul_three_pow_hensel m
    refine ⟨v + 3 ^ (m + 1) * v ^ 2 + 3 ^ (2 * m + 1) * v ^ 3, ?_, ?_⟩
    · have h1 : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (by omega)
      have h2 : 3 ∣ 3 ^ (2 * m + 1) := dvd_pow_self 3 (by omega)
      have hm1 : (3 ^ (m + 1) * v ^ 2) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h1 _)
      have hm2 : (3 ^ (2 * m + 1) * v ^ 3) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2 _)
      omega
    · have hcube : 2 ^ (2 * 3 ^ (m + 1)) = 2 ^ (2 * 3 ^ m) * 2 ^ (2 * 3 ^ m) * 2 ^ (2 * 3 ^ m) := by
        rw [show 2 * 3 ^ (m + 1) = 2 * 3 ^ m + 2 * 3 ^ m + 2 * 3 ^ m by rw [pow_succ]; ring]
        rw [pow_add, pow_add]
      have hp3 : 3 ^ (m + 1 + 1) = 3 * 3 ^ (m + 1) := by rw [pow_succ']
      have hp_cube : (3 ^ (m + 1)) ^ 3 = 3 * 3 ^ (m + 1) * 3 ^ (2 * m + 1) := by
        rw [show (3 ^ (m + 1)) ^ 3 = 3 ^ (3 * m + 3) by rw [← pow_mul]; congr 1; omega]
        rw [show 3 * 3 ^ (m + 1) * 3 ^ (2 * m + 1) = 3 ^ (1 + (m + 1) + (2 * m + 1)) by
          rw [pow_add, pow_add]; ring]
        congr 1; omega
      rw [hcube, hv, hp3]
      calc (1 + 3 ^ (m + 1) * v) * (1 + 3 ^ (m + 1) * v) * (1 + 3 ^ (m + 1) * v)
          = 1 + 3 * 3 ^ (m + 1) * v + 3 * 3 ^ (m + 1) * (3 ^ (m + 1) * v ^ 2) +
              (3 ^ (m + 1)) ^ 3 * v ^ 3 := by ring
        _ = 1 + 3 * 3 ^ (m + 1) * (v + 3 ^ (m + 1) * v ^ 2 + 3 ^ (2 * m + 1) * v ^ 3) := by
            rw [hp_cube]; ring

private theorem five_two_pow_add_one_hensel :
    ∀ Y : ℕ, ∃ e : ℕ, 3 ^ Y ∣ 5 * 2 ^ e + 1
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨0, by decide⟩
  | (m + 1) + 1 => by
    obtain ⟨e, ⟨q, hq⟩⟩ := five_two_pow_add_one_hensel (m + 1)
    obtain ⟨v, hv3, hv⟩ := two_pow_two_mul_three_pow_hensel m
    have h2e3 : 2 ^ e % 3 ≠ 0 := by
      intro hz
      have h3dvd : 3 ∣ 2 ^ e := Nat.dvd_of_mod_eq_zero hz
      have := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h3dvd
      omega
    let d := 5 * 2 ^ e * v
    have hd3 : d % 3 ≠ 0 := by
      dsimp [d]
      intro hz
      have h3d : 3 ∣ 5 * 2 ^ e * v := Nat.dvd_of_mod_eq_zero hz
      rcases (by decide : Nat.Prime 3).dvd_or_dvd h3d with h52 | hv'
      · rcases (by decide : Nat.Prime 3).dvd_or_dvd h52 with h5 | h2e
        · omega
        · exact h2e3 (Nat.mod_eq_zero_of_dvd h2e)
      · exact hv3 (Nat.mod_eq_zero_of_dvd hv')
    have hstep1 : 5 * 2 ^ (e + 2 * 3 ^ m) + 1 = 3 ^ (m + 1) * (q + d) := by
      rw [pow_add, hv]; dsimp [d]; linear_combination hq
    have hstep2 : ∃ q2 : ℕ, 5 * 2 ^ (e + 4 * 3 ^ m) + 1 = 3 ^ (m + 1) * q2 ∧
        (q2 % 3 = (q + 2 * d) % 3) := by
      refine ⟨q + 2 * d + 3 ^ (m + 1) * (5 * 2 ^ e * v ^ 2), ?_, ?_⟩
      · have hpow : 2 ^ (e + 4 * 3 ^ m) = 2 ^ e * (2 ^ (2 * 3 ^ m) * 2 ^ (2 * 3 ^ m)) := by
          rw [show e + 4 * 3 ^ m = e + (2 * 3 ^ m + 2 * 3 ^ m) by ring, pow_add, pow_add]
        rw [hpow, hv]
        dsimp [d]
        linear_combination hq
      · have h3d : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (by omega)
        have hz : (3 ^ (m + 1) * (5 * 2 ^ e * v ^ 2)) % 3 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h3d _)
        omega
    rcases hstep2 with ⟨q2, hq2, hq2_mod⟩
    have htrich : q % 3 = 0 ∨ (q + d) % 3 = 0 ∨ (q + 2 * d) % 3 = 0 := by
      rcases (by omega : d % 3 = 1 ∨ d % 3 = 2) with hd1 | hd2 <;> omega
    rcases htrich with hq0 | hq1 | hq2_0
    · obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hq0
      refine ⟨e, t, ?_⟩
      rw [hq, show m + 1 + 1 = (m + 1) + 1 by rfl, pow_succ']; ring
    · obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hq1
      refine ⟨e + 2 * 3 ^ m, t, ?_⟩
      rw [hstep1, ht, pow_succ']; ring
    · obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero (hq2_mod.trans hq2_0)
      refine ⟨e + 4 * 3 ^ m, t, ?_⟩
      rw [hq2, ht, pow_succ']; ring

/-- **Barrier `B-46` (`five_term_senge_straus_dual_lte_unbounded_barrier`):**
Dual single-exponent LTE cannot bound the `5`-term Senge–Straus `(3, 2)` interior
`2^a + 2^b + 2^c = 3^x + 3^y`: BOTH the `2`-adic gap (`(y, c) = (2, 1)`: `2^B ∣ 3^x + 7`) AND the
`3`-adic gap (`(a - b, c) = (2, 1)`: `3^Y ∣ 2^(b+2) + 2^b + 2`) admit arbitrarily large solutions
for every `(B, Y, M)`. -/
theorem five_term_senge_straus_dual_lte_unbounded_barrier (B Y M : ℕ) :
    (∃ x : ℕ, M < x ∧ ((2 ^ B : ℤ) ∣ (3 ^ x + 3 ^ 2 - 2 ^ 1 : ℤ))) ∧
    (∃ b : ℕ, M < b ∧ ((3 ^ Y : ℤ) ∣ (2 ^ (b + 2) + 2 ^ b + 2 ^ 1 : ℤ))) := by
  constructor
  · obtain ⟨k, ⟨q, hq⟩⟩ := nine_pow_plus_seven_hensel B
    obtain ⟨u, _, hu⟩ := nine_pow_two_pow_hensel B
    let x := 2 * (k + (M + 1) * 2 ^ B)
    have hx_gt : M < x := by
      have h1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
      dsimp [x]; nlinarith
    have hdivB : 2 ^ B ∣ 9 ^ (k + (M + 1) * 2 ^ B) + 7 := by
      have hpow_step : ∃ m : ℕ, 9 ^ ((M + 1) * 2 ^ B) = 1 + 2 ^ (B + 3) * m := by
        induction M + 1 with
        | zero => exact ⟨0, by simp⟩
        | succ t ih =>
          obtain ⟨m, hm⟩ := ih
          refine ⟨m + u + 2 ^ (B + 3) * m * u, ?_⟩
          rw [Nat.succ_mul, pow_add, hm, hu]; ring
      obtain ⟨m, hm⟩ := hpow_step
      have h2B : 2 ^ B ∣ 2 ^ (B + 4) := Nat.pow_dvd_pow 2 (by omega)
      have h2B3 : 2 ^ B ∣ 2 ^ (B + 3) := Nat.pow_dvd_pow 2 (by omega)
      have hk_dvd : 2 ^ B ∣ 9 ^ k + 7 := h2B.trans ⟨q, hq⟩
      rw [pow_add, hm, mul_add, mul_one, add_assoc, add_comm (9 ^ k * (2 ^ (B + 3) * m)) 7,
        ← add_assoc]
      exact Nat.dvd_add hk_dvd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h2B3 m) _)
    refine ⟨x, hx_gt, ?_⟩
    have h9eq : 3 ^ x = 9 ^ (k + (M + 1) * 2 ^ B) := by
      dsimp [x]; rw [pow_mul, show (3 : ℕ) ^ 2 = 9 by decide]
    obtain ⟨t, ht⟩ := hdivB
    refine ⟨t, ?_⟩
    have h3z : (3 : ℤ) ^ x = (9 ^ (k + (M + 1) * 2 ^ B) : ℤ) := by exact_mod_cast h9eq
    have hnat : (9 ^ (k + (M + 1) * 2 ^ B) : ℤ) + 7 = (2 ^ B : ℤ) * t := by exact_mod_cast ht
    generalize (3 : ℤ) ^ x = u at h3z ⊢
    generalize (9 ^ (k + (M + 1) * 2 ^ B) : ℤ) = v at h3z hnat
    have h92 : (3 : ℤ) ^ 2 - (2 : ℤ) ^ 1 = 7 := by decide
    linarith
  · obtain ⟨e, ⟨q, hq⟩⟩ := five_two_pow_add_one_hensel Y
    obtain ⟨v, _, hv⟩ := two_pow_two_mul_three_pow_hensel Y
    let b := e + (M + 1) * (2 * 3 ^ Y) + 1
    have hb_gt : M < b := by
      have h1 : 1 ≤ 3 ^ Y := Nat.one_le_pow Y 3 (by decide)
      dsimp [b]; nlinarith
    have hpow_step : ∃ m : ℕ, 2 ^ ((M + 1) * (2 * 3 ^ Y)) = 1 + 3 ^ (Y + 1) * m := by
      induction M + 1 with
      | zero => exact ⟨0, by simp⟩
      | succ t ih =>
        obtain ⟨m, hm⟩ := ih
        refine ⟨m + v + 3 ^ (Y + 1) * m * v, ?_⟩
        rw [Nat.succ_mul, pow_add, hm, hv]; ring
    obtain ⟨m, hm⟩ := hpow_step
    have h3Y1 : 3 ^ Y ∣ 3 ^ (Y + 1) := Nat.pow_dvd_pow 3 (by omega)
    have hdivY : 3 ^ Y ∣ 5 * 2 ^ (e + (M + 1) * (2 * 3 ^ Y)) + 1 := by
      rw [pow_add, hm]
      have hsplit : 5 * (2 ^ e * (1 + 3 ^ (Y + 1) * m)) + 1 =
          (5 * 2 ^ e + 1) + 5 * 2 ^ e * m * 3 ^ (Y + 1) := by ring
      rw [hsplit]
      exact Nat.dvd_add ⟨q, hq⟩ (dvd_mul_of_dvd_right h3Y1 _)
    obtain ⟨t, ht⟩ := hdivY
    refine ⟨b, hb_gt, ⟨2 * t, ?_⟩⟩
    have hnat : 2 ^ (b + 2) + 2 ^ b + 2 ^ 1 =
        2 * (5 * 2 ^ (e + (M + 1) * (2 * 3 ^ Y)) + 1) := by
      dsimp [b]
      rw [show e + (M + 1) * (2 * 3 ^ Y) + 1 + 2 = (e + (M + 1) * (2 * 3 ^ Y)) + 3 by omega,
        show e + (M + 1) * (2 * 3 ^ Y) + 1 = (e + (M + 1) * (2 * 3 ^ Y)) + 1 by omega,
        pow_add, pow_add]
      ring
    exact_mod_cast (by linarith [hnat, ht] :
      (2 : ℤ) ^ (b + 2) + (2 : ℤ) ^ b + (2 : ℤ) ^ 1 = (3 : ℤ) ^ Y * (2 * (t : ℤ)))

private def powMod : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, b, e, m =>
    let h := powMod f b (e / 2) m
    let sq := (h * h) % m
    if e % 2 = 0 then sq else (sq * (b % m)) % m

private theorem powMod_eq : ∀ (f b e m : ℕ), 0 < m → e < 2 ^ f → powMod f b e m = b ^ e % m
  | 0, b, e, m, hm, he => by
    have he0 : e = 0 := by omega
    subst he0; rw [powMod, pow_zero]
  | f + 1, b, e, m, hm, he => by
    have he2 : e / 2 < 2 ^ f := by rw [pow_succ'] at he; omega
    have ih := powMod_eq f b (e / 2) m hm he2
    rw [powMod, ih]
    rcases Nat.mod_two_eq_zero_or_one e with hev | hodd
    · simp only [hev, ↓reduceIte]
      have hexp : b ^ e = b ^ (e / 2) * b ^ (e / 2) := by
        rw [← pow_add]; congr 1; omega
      rw [hexp, ← Nat.mul_mod]
    · have hne : ¬(e % 2 = 0) := by omega
      simp only [hne, ↓reduceIte]
      have hexp : b ^ e = (b ^ (e / 2) * b ^ (e / 2)) * b := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      rw [hexp, Nat.mul_mod (b ^ (e / 2) * b ^ (e / 2)) b,
        ← Nat.mul_mod (b ^ (e / 2)) (b ^ (e / 2))]

private theorem dvd_z_three_pow_plus_seven {x : ℕ}
    (h : (3 ^ x % (2 ^ 30) + 7) % (2 ^ 30) = 0) :
    ((2 ^ 30 : ℤ) ∣ (3 ^ x + 3 ^ 2 - 2 ^ 1 : ℤ)) := by
  have hmod : (3 ^ x + 7) % (2 ^ 30) = 0 := by rw [Nat.add_mod]; simpa using h
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hmod
  refine ⟨t, ?_⟩
  have hz : (3 : ℤ) ^ x + 7 = (2 ^ 30 : ℤ) * t := by exact_mod_cast ht
  generalize (3 : ℤ) ^ x = u at hz ⊢
  have h7 : (3 : ℤ) ^ 2 - (2 : ℤ) ^ 1 = 7 := by decide
  linarith

private theorem dvd_z_five_two_pow_plus_two {b : ℕ}
    (h : (4 * (2 ^ b % (3 ^ 18)) + (2 ^ b % (3 ^ 18)) + 2) % (3 ^ 18) = 0) :
    ((3 ^ 18 : ℤ) ∣ (2 ^ (b + 2) + 2 ^ b + 2 ^ 1 : ℤ)) := by
  have hmod : (2 ^ (b + 2) + 2 ^ b + 2 ^ 1) % (3 ^ 18) = 0 := by
    rw [pow_add, show 2 ^ 2 = 4 by rfl, show 2 ^ 1 = 2 by rfl]
    generalize 2 ^ b = u at h ⊢
    rw [mul_comm u 4, Nat.add_mod _ 2, Nat.add_mod (4 * u), Nat.mul_mod 4]
    simpa [Nat.add_mod, Nat.mul_mod] using h
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hmod
  exact ⟨t, by exact_mod_cast ht⟩

/-- Non-vacuity witnesses for `B-46` above `2^27`:
* `2^30 ∣ 3 ^ 323749038 + 3 ^ 2 - 2 ^ 1`,
* `3^18 ∣ 2 ^ (1009715765 + 2) + 2 ^ 1009715765 + 2 ^ 1`. -/
example :
    ∃ x b : ℕ, 2 ^ 27 < x ∧ 2 ^ 27 < b ∧
      ((2 ^ 30 : ℤ) ∣ (3 ^ x + 3 ^ 2 - 2 ^ 1 : ℤ)) ∧
      ((3 ^ 18 : ℤ) ∣ (2 ^ (b + 2) + 2 ^ b + 2 ^ 1 : ℤ)) := by
  refine ⟨323749038, 1009715765, by decide, by decide, ?_, ?_⟩
  · apply dvd_z_three_pow_plus_seven
    rw [← powMod_eq 30 3 323749038 (2 ^ 30) (by decide) (by decide)]
    decide
  · apply dvd_z_five_two_pow_plus_two
    rw [← powMod_eq 30 2 1009715765 (3 ^ 18) (by decide) (by decide)]
    decide

/-! ## 5. `m`-fold repeating block cycle collapse (`∀ m ≥ 1`) & `(2, 4)` foil -/

private lemma word_periodic_mul (w : ℕ → Bool) (S₀ : ℕ) (hw : ∀ k, w (k + S₀) = w k) :
    ∀ t k, w (t * S₀ + k) = w k
  | 0, k => by simp
  | t + 1, k => by
    rw [Nat.succ_mul, add_assoc, add_comm S₀ k, ← add_assoc, hw, word_periodic_mul w S₀ hw t k]

/-- **Universal `m`-fold repeating block collapse (`∀ m ≥ 1`):**
for any `S₀`-periodic parity word `w` (`1 ≤ S₀`) and Collatz trajectory `x`, returning after `m`
copies of the `S₀`-step block (`x (m * S₀) = x 0`, `1 ≤ m`) already forces `x S₀ = x 0`. -/
theorem periodic_block_collatz_cycle_collapses {S₀ m : ℕ} (_hS₀ : 1 ≤ S₀) (hm : 1 ≤ m)
    (w : ℕ → Bool) (x : ℕ → ℕ) (hw_per : ∀ k, w (k + S₀) = w k)
    (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (hcyc : x (m * S₀) = x 0) :
    x S₀ = x 0 := by
  let A₀ := onesTotal S₀ w
  let C₀ := wordC S₀ w
  have hblk : ∀ t : ℕ, 2 ^ S₀ * x ((t + 1) * S₀) = 3 ^ A₀ * x (t * S₀) + C₀ := by
    intro t
    have hstep_t : ∀ k < S₀, IsCollatzStep (w k) (x (t * S₀ + k)) (x (t * S₀ + (k + 1))) := by
      intro k _
      rw [← word_periodic_mul w S₀ hw_per t k, ← add_assoc]
      exact hstep (t * S₀ + k)
    have hwc := collatz_block_eq_wordC S₀ w (fun k => x (t * S₀ + k)) hstep_t
    simpa [Nat.succ_mul] using hwc
  have hdiff : ∀ t : ℕ,
      (2 : ℤ) ^ S₀ * ((x ((t + 2) * S₀) : ℤ) - x ((t + 1) * S₀)) =
        (3 : ℤ) ^ A₀ * ((x ((t + 1) * S₀) : ℤ) - x (t * S₀)) := by
    intro t
    have ht0 : (2 : ℤ) ^ S₀ * x ((t + 1) * S₀) = (3 : ℤ) ^ A₀ * x (t * S₀) + C₀ := by
      exact_mod_cast hblk t
    have ht1 : (2 : ℤ) ^ S₀ * x ((t + 2) * S₀) = (3 : ℤ) ^ A₀ * x ((t + 1) * S₀) + C₀ := by
      exact_mod_cast hblk (t + 1)
    linarith
  have hpos_prop : ∀ t : ℕ, (0 : ℤ) < (x S₀ : ℤ) - x 0 →
      (0 : ℤ) < (x ((t + 1) * S₀) : ℤ) - x (t * S₀) := by
    intro t h0
    induction t with
    | zero => simpa using h0
    | succ t ih =>
      have hd := hdiff t
      have hrhs : (0 : ℤ) < (3 : ℤ) ^ A₀ * ((x ((t + 1) * S₀) : ℤ) - x (t * S₀)) :=
        mul_pos (by positivity) ih
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ S₀ := by positivity
      nlinarith
  have hneg_prop : ∀ t : ℕ, (x S₀ : ℤ) - x 0 < 0 →
      (x ((t + 1) * S₀) : ℤ) - x (t * S₀) < 0 := by
    intro t h0
    induction t with
    | zero => simpa using h0
    | succ t ih =>
      have hd := hdiff t
      have hrhs : (3 : ℤ) ^ A₀ * ((x ((t + 1) * S₀) : ℤ) - x (t * S₀)) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) ih
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ S₀ := by positivity
      nlinarith
  have hsum_all : ∀ N : ℕ, (∑ t ∈ Finset.range N, ((x ((t + 1) * S₀) : ℤ) - x (t * S₀))) =
      (x (N * S₀) : ℤ) - x 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, Nat.succ_mul]; ring
  have hsum_eq := hsum_all m
  have hsum_zero : (∑ t ∈ Finset.range m, ((x ((t + 1) * S₀) : ℤ) - x (t * S₀))) = 0 := by
    rw [hsum_eq, hcyc]; ring
  rcases lt_trichotomy (x S₀ : ℤ) (x 0 : ℤ) with hlt | heq | hgt
  · exfalso
    have hlt_all : ∀ t ∈ Finset.range m, 0 < ((x (t * S₀) : ℤ) - x ((t + 1) * S₀)) :=
      fun t _ => sub_pos.mpr (sub_neg.mp (hneg_prop t (sub_neg.mpr hlt)))
    have hsum_pos : 0 < (∑ t ∈ Finset.range m, ((x (t * S₀) : ℤ) - x ((t + 1) * S₀))) :=
      Finset.sum_pos' (fun t ht => (hlt_all t ht).le) ⟨0, Finset.mem_range.mpr (by omega),
        hlt_all 0 (Finset.mem_range.mpr (by omega))⟩
    have hneg_eq : (∑ t ∈ Finset.range m, ((x (t * S₀) : ℤ) - x ((t + 1) * S₀))) =
        -(∑ t ∈ Finset.range m, ((x ((t + 1) * S₀) : ℤ) - x (t * S₀))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro t _; ring
    linarith
  · exact_mod_cast heq
  · exfalso
    have hgt_all : ∀ t ∈ Finset.range m, 0 < ((x ((t + 1) * S₀) : ℤ) - x (t * S₀)) :=
      fun t _ => hpos_prop t (sub_pos.mpr hgt)
    have hsum_pos : 0 < (∑ t ∈ Finset.range m, ((x ((t + 1) * S₀) : ℤ) - x (t * S₀))) :=
      Finset.sum_pos' (fun t ht => (hgt_all t ht).le) ⟨0, Finset.mem_range.mpr (by omega),
        hgt_all 0 (Finset.mem_range.mpr (by omega))⟩
    linarith

/-- **`m`-fold repeating `2`-circuit cycle collapse (`∀ m ≥ 1`):**
if an `S₀`-periodic Collatz trajectory repeats an `m`-fold concatenation of `2` circuits and
returns at `m * S₀`, its single block already closes and therefore equals `{1, 2}` everywhere
via `no_nontrivial_cycle_m_le_34_unconditional`. -/
theorem repeating_two_circuit_cycle_collapse {m S₀ : ℕ} (hm : 1 ≤ m) (hS₀ : 1 ≤ S₀)
    (xc yc ac bc : Fin 2 → ℕ)
    (hx_pos : ∀ i, 1 ≤ xc i) (hac : ∀ i, 1 ≤ ac i) (hbc : ∀ i, 1 ≤ bc i)
    (h_odd : ∀ i, 2 ^ (ac i) * (yc i + 1) = 3 ^ (ac i) * (xc i + 1))
    (hy_ev : ∀ i, Even (yc i))
    (h_fall : ∀ i : Fin 2, yc i = 2 ^ (bc i) * xc ⟨(i.val + 1) % 2, Nat.mod_lt _ (by decide)⟩)
    (w : ℕ → Bool) (x : ℕ → ℕ) (hw_per : ∀ k, w (k + S₀) = w k)
    (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) (hcyc : x (m * S₀) = x 0) :
    (∀ i : Fin 2, xc i = 1 ∧ yc i = 2 ∧ ac i = 1 ∧ bc i = 1) ∧ x S₀ = x 0 :=
  ⟨no_nontrivial_cycle_m_le_34_unconditional (m := 2) (by decide) (by decide)
      xc yc ac bc hx_pos hac hbc h_odd hy_ev h_fall,
    periodic_block_collatz_cycle_collapses hS₀ hm w x hw_per hstep hcyc⟩

/-- **`(2, 4)` base-dependence foil (`3` binary `1`-bits, `2` base-`4` digits):**
`4^k + 4^(k - 1)` gives unboundedly many integers with `popcount ≤ 3` and two base-`4` `1`-digits,
confirming `(3, 2)` finiteness genuinely requires `(2, 3)` independence. -/
theorem foil_24_three_two_unbounded :
    ∀ N : ℕ, ∃ k : ℕ, 2 ≤ k ∧ N < 4 ^ k + 4 ^ (k - 1) ∧
      CollatzLean.popcount (4 ^ k + 4 ^ (k - 1)) ≤ 3 := by
  intro N
  let k := N + 2
  have h2k : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have h2k1 : 4 ^ (k - 1) = 2 ^ (2 * (k - 1)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  refine ⟨k, by omega, ?_, ?_⟩
  · have hlt : k < 4 ^ k := Nat.lt_pow_self (by decide : 1 < 4)
    have hnk : N < k := by dsimp [k]; omega
    exact lt_of_lt_of_le hnk (le_trans hlt.le (Nat.le_add_right _ _))
  · rw [h2k, h2k1]
    exact le_trans popcount_two_pow_add_le_two (by decide)

/-! ## 6. Non-vacuity witnesses (`> 2^27` & positive instantiations) -/

example : (6 = 6 ∧ 4 = 4 ∧ 1 = 1 ∧ 4 = 4) ∧
    (4 = 4 ∧ 3 = 3 ∧ 2 = 2 ∧ 3 = 3) := by
  have h82 := three_bits_eq_three_pow_add_one (a := 6) (b := 4) (c := 1) (x := 4)
    (by decide) (by decide) (by decide) (by decide)
  have h28 := three_bits_eq_three_pow_add_one (a := 4) (b := 3) (c := 2) (x := 3)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨by rcases h82 with h | h <;> simp_all, by rcases h28 with h | h <;> simp_all⟩

set_option exponentiation.threshold 512 in
example : CollatzLean.popcount 324 ≤ 3 ∧ CollatzLean.base3Sum 324 ≤ 2 := by
  have h324 : 324 < 3 ^ 350 := lt_trans (by decide : 324 < 3 ^ 6)
    (Nat.pow_lt_pow_right (by decide : 1 < 3) (by decide : 6 < 350))
  exact (senge_straus_three_two_lt_three_pow_350_iff 324 h324).2 (by decide)

end CollatzAnalytic.SengeStrausThreeTwo

#print axioms CollatzAnalytic.SengeStrausThreeTwo.three_bits_eq_three_pow_add_one
#print axioms CollatzAnalytic.SengeStrausThreeTwo.three_bits_eq_three_pow_add_three
#print axioms CollatzAnalytic.SengeStrausThreeTwo.three_bits_eq_adjacent_three_pows
#print axioms CollatzAnalytic.SengeStrausThreeTwo.interior_three_two_kappa14_subleading_clamp
#print axioms CollatzAnalytic.SengeStrausThreeTwo.checkLargeRange_350_ok
#print axioms CollatzAnalytic.SengeStrausThreeTwo.senge_straus_three_two_lt_three_pow_350_iff
#print axioms CollatzAnalytic.SengeStrausThreeTwo.five_term_senge_straus_dual_lte_unbounded_barrier
#print axioms CollatzAnalytic.SengeStrausThreeTwo.periodic_block_collatz_cycle_collapses
#print axioms CollatzAnalytic.SengeStrausThreeTwo.repeating_two_circuit_cycle_collapse
#print axioms CollatzAnalytic.SengeStrausThreeTwo.foil_24_three_two_unbounded
