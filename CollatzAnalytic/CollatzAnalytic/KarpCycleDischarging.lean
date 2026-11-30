/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.BooleanStepanovCycleClamp
import CollatzLean.CycleCarryLaw
import CollatzLean.SyracuseTwoBodyControl

/-!
# Phase 80 Side A: Closed-Cycle Karp Slope Discharging & Hitting-Set Cycle Exclusions

Exploits the closed-cycle slope sliver missed by open-orbit `v₂ = 1` Farkas barriers (`B-07`–`B-28`):

1. **Universal Closed-Cycle Two-Sided Multiplicative Sliver (`closed_cycle_two_sided_slope_sliver`,
   `closed_cycle_convergent_sandwich_28`, `closed_cycle_three_mul_lt_five_mul`):**
   Every closed Syracuse cycle of length `A ≥ 1` above floor `X₀ ≥ 1` with halving sum `S`
   satisfies BOTH `3 ^ A < 2 ^ S` and `2 ^ S * X₀ ^ A ≤ (3 * X₀ + 1) ^ A`.
   - At `X₀ = 2 ^ 28`: `1054 * A < 665 * S ∧ 306 * S < 485 * A`.
   - At `X₀ = 7`: `3 * S < 5 * A`.
2. **Closed-Cycle Karp MSB-Overflow Conservation (`closed_cycle_msbCarry_sum_eq_sub`,
   `closed_cycle_msbCarry_sliver_28`):**
   Setting `msbCarryBit n := if 2 ^ (bitLen n + 1) ≤ 3 * n + 1 then 1 else 0`,
   `bitLen (syracuseStep n) - bitLen n = 1 + msbCarryBit n - syracuseVal n`, so on every
   closed Syracuse cycle `∑ msbCarryBit (x_i) = S - A`, pinning the cycle MSB-overflow fraction
   strictly inside `(389 / 665, 179 / 306)` above `2 ^ 28`.
3. **Exact Karp Potential Hitting-Set Cycle Exclusions (`karp_no_cycle_avoiding_9_15_mod16`,
   `karp_no_cycle_avoiding_11_15_mod16`, `karp_no_cycle_avoiding_5mod8_1mod32`):**
   Every closed Syracuse cycle with `x_min ≥ 7` MUST visit `{9, 15} mod 16` and MUST visit
   `{11, 15} mod 16` (Bellman-Ford integer potentials in `{0, 2, 4}` prove `5 * A ≤ 3 * S`,
   contradicting `3 * S < 5 * A`), while every closed Syracuse cycle (`x₀ ≥ 1`) MUST visit
   `5 mod 8` or `1 mod 32` (`{0, 1}` potential proves `2 * S ≤ 3 * A`, contradicting `3^A < 2^S`).
-/

namespace CollatzAnalytic.KarpCycleDischarging

open scoped BigOperators
open CollatzLean

/-! ## 1. Exact `val2`, `oddPart`, `bitLen` & MSB-Overflow Step Bridges -/

private theorem iterSyracuse_succ_step (i x₀ : ℕ) :
    CollatzLean.iterSyracuse (i + 1) x₀ = CollatzLean.syracuseStep (CollatzLean.iterSyracuse i x₀) := by
  rw [CollatzLean.iterSyracuse_add]
  rfl

theorem oddPart_odd {m : ℕ} (hm : 1 ≤ m) : (CollatzLean.oddPart m) % 2 = 1 := by
  refine Nat.strongRecOn (motive := fun z => 1 ≤ z → (CollatzLean.oddPart z) % 2 = 1) m ?_ hm
  intro z ih hz
  rw [CollatzLean.oddPart]
  split
  · exact ih (z / 2) (by omega) (by omega)
  · omega

theorem le_val2_of_two_pow_dvd {m k : ℕ} (hm : 1 ≤ m) (hdvd : 2 ^ k ∣ m) :
    k ≤ CollatzLean.val2 m := by
  by_contra hlt
  have hk_ge : CollatzLean.val2 m + 1 ≤ k := by omega
  have hpow : 2 ^ (CollatzLean.val2 m + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk_ge
  have hm_dvd : 2 ^ (CollatzLean.val2 m + 1) ∣ m := dvd_trans hpow hdvd
  have hfac := CollatzLean.two_pow_val2_mul_oddPart m hm
  conv_rhs at hm_dvd => rw [← hfac]
  have hdvd2 : 2 ^ (CollatzLean.val2 m) * 2 ∣ 2 ^ (CollatzLean.val2 m) * CollatzLean.oddPart m := by
    rwa [pow_succ] at hm_dvd
  have h2_odd : 2 ∣ CollatzLean.oddPart m :=
    Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) hdvd2
  have hmod := oddPart_odd hm
  omega

theorem val2_two_pow_mul_odd (v t : ℕ) (ht : t % 2 = 1) :
    CollatzLean.val2 (2 ^ v * t) = v := by
  induction v with
  | zero =>
    simp only [pow_zero, one_mul]
    rw [CollatzLean.val2]
    split
    · omega
    · rfl
  | succ v ih =>
    have ht_pos : 1 ≤ t := by omega
    have hprod_pos : 0 < 2 ^ (v + 1) * t := Nat.mul_pos (Nat.two_pow_pos _) ht_pos
    have hev : (2 ^ (v + 1) * t) % 2 = 0 := by
      rw [pow_succ', mul_assoc]
      exact Nat.mul_mod_right 2 _
    have hdiv : (2 ^ (v + 1) * t) / 2 = 2 ^ v * t := by
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
    rw [CollatzLean.val2]
    simp only [hprod_pos, hev, and_self, ↓reduceDIte, hdiv, ih]

theorem oddPart_two_pow_mul_odd (v t : ℕ) (ht : t % 2 = 1) :
    CollatzLean.oddPart (2 ^ v * t) = t := by
  have ht_pos : 1 ≤ t := by omega
  have hpos : 1 ≤ 2 ^ v * t := Nat.mul_pos (Nat.one_le_two_pow) ht_pos
  have hfac := CollatzLean.two_pow_val2_mul_oddPart (2 ^ v * t) hpos
  rw [val2_two_pow_mul_odd v t ht] at hfac
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) hfac

theorem bitLen_eq_of_pow_le_lt {m k : ℕ} (hk : 1 ≤ k) (hlo : 2 ^ (k - 1) ≤ m) (hhi : m < 2 ^ k) :
    CollatzLean.bitLen m = k := by
  have hm_pos : 1 ≤ m := le_trans Nat.one_le_two_pow hlo
  have h1 := CollatzLean.two_pow_bitLen_sub_one_le m hm_pos
  have h2 := CollatzLean.lt_two_pow_bitLen m
  have hL1 : CollatzLean.bitLen m - 1 < k :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 hhi)
  have hk1 : k - 1 < CollatzLean.bitLen m :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hlo h2)
  omega

theorem bitLen_two_pow_mul (v m : ℕ) (hm : 1 ≤ m) :
    CollatzLean.bitLen (2 ^ v * m) = v + CollatzLean.bitLen m := by
  have hlo := CollatzLean.two_pow_bitLen_sub_one_le m hm
  have hhi := CollatzLean.lt_two_pow_bitLen m
  have hbl_pos : 1 ≤ CollatzLean.bitLen m := by
    by_contra h0
    have hbl0 : CollatzLean.bitLen m = 0 := by omega
    rw [hbl0, pow_zero] at hhi
    omega
  have hk_pos : 1 ≤ v + CollatzLean.bitLen m := by omega
  have hsub : v + CollatzLean.bitLen m - 1 = v + (CollatzLean.bitLen m - 1) := by omega
  refine bitLen_eq_of_pow_le_lt hk_pos ?_ ?_
  · rw [hsub, pow_add]
    exact Nat.mul_le_mul_left (2 ^ v) hlo
  · rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left hhi (Nat.two_pow_pos v)

/-- High-bit overflow indicator: `1` iff `3 * n + 1 ≥ 2 ^ (bitLen n + 1)`. -/
def msbCarryBit (n : ℕ) : ℕ :=
  if 2 ^ (CollatzLean.bitLen n + 1) ≤ 3 * n + 1 then 1 else 0

theorem bitLen_three_mul_add_one (n : ℕ) (hn : 1 ≤ n) :
    CollatzLean.bitLen (3 * n + 1) = CollatzLean.bitLen n + 1 + msbCarryBit n := by
  have hlo := CollatzLean.two_pow_bitLen_sub_one_le n hn
  have hhi := CollatzLean.lt_two_pow_bitLen n
  have hbl_pos : 1 ≤ CollatzLean.bitLen n := by
    by_contra h0
    have : CollatzLean.bitLen n = 0 := by omega
    rw [this, pow_zero] at hhi
    omega
  have h2L : 2 ^ CollatzLean.bitLen n = 2 * 2 ^ (CollatzLean.bitLen n - 1) := by
    conv_lhs => rw [show CollatzLean.bitLen n = (CollatzLean.bitLen n - 1) + 1 by omega, pow_succ']
  have hL2 : 2 ^ (CollatzLean.bitLen n + 2) = 4 * 2 ^ CollatzLean.bitLen n := by
    rw [pow_add]; ring
  have hlower : 2 ^ CollatzLean.bitLen n ≤ 3 * n + 1 := by omega
  have hupper : 3 * n + 1 < 2 ^ (CollatzLean.bitLen n + 2) := by omega
  unfold msbCarryBit
  split_ifs with hov
  · exact bitLen_eq_of_pow_le_lt (by omega) hov hupper
  · simp only [add_zero]
    exact bitLen_eq_of_pow_le_lt (by omega) hlower (by omega)

/-- **Exact Karp step bit-length identity:** for all `n ≥ 1`,
`bitLen (syracuseStep n) - bitLen n = 1 + msbCarryBit n - syracuseVal n`. -/
theorem karp_bitLen_step_identity (n : ℕ) (hn : 1 ≤ n) :
    (CollatzLean.bitLen (CollatzLean.syracuseStep n) : ℤ) - (CollatzLean.bitLen n : ℤ) =
      1 + (msbCarryBit n : ℤ) - (CollatzLean.syracuseVal n : ℤ) := by
  have hfac := CollatzLean.two_pow_val2_mul_oddPart (3 * n + 1) (by omega)
  change 2 ^ CollatzLean.syracuseVal n * CollatzLean.syracuseStep n = 3 * n + 1 at hfac
  have hs_pos : 1 ≤ CollatzLean.syracuseStep n := by
    by_contra h0
    have hs0 : CollatzLean.syracuseStep n = 0 := by omega
    rw [hs0, mul_zero] at hfac
    omega
  have hbl_fac := congrArg CollatzLean.bitLen hfac
  rw [bitLen_two_pow_mul _ _ hs_pos, bitLen_three_mul_add_one n hn] at hbl_fac
  omega

/-! ## 2. Closed-Cycle Two-Sided Multiplicative Sliver & MSB-Overflow Conservation -/

private theorem iterSyracuse_prod_step (A x₀ : ℕ) :
    2 ^ (∑ i ∈ Finset.range A, CollatzLean.syracuseVal (CollatzLean.iterSyracuse i x₀)) *
        ∏ i ∈ Finset.range A, CollatzLean.iterSyracuse (i + 1) x₀ =
      ∏ i ∈ Finset.range A, (3 * CollatzLean.iterSyracuse i x₀ + 1) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, pow_add]
    have hstep_fac : 2 ^ CollatzLean.syracuseVal (CollatzLean.iterSyracuse A x₀) *
        CollatzLean.iterSyracuse (A + 1) x₀ = 3 * CollatzLean.iterSyracuse A x₀ + 1 := by
      have hne : 1 ≤ 3 * CollatzLean.iterSyracuse A x₀ + 1 := by omega
      have hfac := CollatzLean.two_pow_val2_mul_oddPart (3 * CollatzLean.iterSyracuse A x₀ + 1) hne
      rw [iterSyracuse_succ_step A x₀]
      exact hfac
    calc (2 ^ (∑ i ∈ Finset.range A, CollatzLean.syracuseVal (CollatzLean.iterSyracuse i x₀)) *
          2 ^ CollatzLean.syracuseVal (CollatzLean.iterSyracuse A x₀)) *
          ((∏ i ∈ Finset.range A, CollatzLean.iterSyracuse (i + 1) x₀) *
            CollatzLean.iterSyracuse (A + 1) x₀)
        = (2 ^ (∑ i ∈ Finset.range A, CollatzLean.syracuseVal (CollatzLean.iterSyracuse i x₀)) *
            ∏ i ∈ Finset.range A, CollatzLean.iterSyracuse (i + 1) x₀) *
          (2 ^ CollatzLean.syracuseVal (CollatzLean.iterSyracuse A x₀) *
            CollatzLean.iterSyracuse (A + 1) x₀) := by ring
      _ = (∏ i ∈ Finset.range A, (3 * CollatzLean.iterSyracuse i x₀ + 1)) *
          (3 * CollatzLean.iterSyracuse A x₀ + 1) := by rw [ih, hstep_fac]

private theorem iterSyracuse_prod_shift (A x₀ : ℕ) (hcyc : CollatzLean.iterSyracuse A x₀ = x₀) :
    ∏ i ∈ Finset.range A, CollatzLean.iterSyracuse (i + 1) x₀ =
      ∏ i ∈ Finset.range A, CollatzLean.iterSyracuse i x₀ := by
  cases A with
  | zero => simp
  | succ m =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ', hcyc,
      show CollatzLean.iterSyracuse 0 x₀ = x₀ from rfl, mul_comm]

/-- **Universal Closed-Cycle Two-Sided Multiplicative Sliver (`∀ A ≥ 1, X₀ ≥ 1`):**
on every `A`-periodic Syracuse cycle staying at or above `X₀`,
`3 ^ A < 2 ^ S` AND `2 ^ S * X₀ ^ A ≤ (3 * X₀ + 1) ^ A`. -/
theorem closed_cycle_two_sided_slope_sliver {A X₀ x₀ : ℕ} (hA : 1 ≤ A) (_hX₀ : 1 ≤ X₀)
    (hcyc : CollatzLean.iterSyracuse A x₀ = x₀)
    (hmin : ∀ i < A, X₀ ≤ CollatzLean.iterSyracuse i x₀) :
    let S := ∑ i ∈ Finset.range A, CollatzLean.syracuseVal (CollatzLean.iterSyracuse i x₀)
    3 ^ A < 2 ^ S ∧ 2 ^ S * X₀ ^ A ≤ (3 * X₀ + 1) ^ A := by
  intro S
  have heq := iterSyracuse_prod_step A x₀
  rw [iterSyracuse_prod_shift A x₀ hcyc] at heq
  set P := ∏ i ∈ Finset.range A, CollatzLean.iterSyracuse i x₀
  have hP_pos : 0 < P := Finset.prod_pos fun i hi => by
    have := hmin i (Finset.mem_range.mp hi)
    omega
  have hlo : 3 ^ A * P < 2 ^ S * P := by
    have hstrict : ∏ i ∈ Finset.range A, (3 * CollatzLean.iterSyracuse i x₀) <
        ∏ i ∈ Finset.range A, (3 * CollatzLean.iterSyracuse i x₀ + 1) := by
      have hm_le : ∀ i ∈ Finset.range A,
          3 * CollatzLean.iterSyracuse i x₀ ≤ 3 * CollatzLean.iterSyracuse i x₀ + 1 :=
        fun _ _ => Nat.le_succ _
      have h0 : 0 ∈ Finset.range A := Finset.mem_range.mpr hA
      have h0_lt : 3 * CollatzLean.iterSyracuse 0 x₀ < 3 * CollatzLean.iterSyracuse 0 x₀ + 1 := by
        omega
      rw [← Finset.mul_prod_erase _ _ h0, ← Finset.mul_prod_erase (Finset.range A)
        (fun i => 3 * CollatzLean.iterSyracuse i x₀ + 1) h0]
      have hprod_pos : 0 < ∏ i ∈ (Finset.range A).erase 0, (3 * CollatzLean.iterSyracuse i x₀) := by
        refine Finset.prod_pos fun i hi => ?_
        have hxi := hmin i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi))
        omega
      exact Nat.mul_lt_mul_of_lt_of_le' h0_lt
        (Finset.prod_le_prod fun i hi => hm_le i (Finset.mem_of_mem_erase hi))
        hprod_pos
    have h3P : ∏ i ∈ Finset.range A, (3 * CollatzLean.iterSyracuse i x₀) = 3 ^ A * P := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [h3P, ← heq] at hstrict
    exact hstrict
  have h1 : 3 ^ A < 2 ^ S := Nat.lt_of_mul_lt_mul_right hlo
  have hhi_mul : (2 ^ S * X₀ ^ A) * P ≤ (3 * X₀ + 1) ^ A * P := by
    have hlhs : (2 ^ S * X₀ ^ A) * P =
        ∏ i ∈ Finset.range A, (X₀ * (3 * CollatzLean.iterSyracuse i x₀ + 1)) := by
      rw [show (2 ^ S * X₀ ^ A) * P = X₀ ^ A * (2 ^ S * P) by ring, heq]
      conv_lhs =>
        lhs
        rw [← Finset.card_range A, ← Finset.prod_const]
      rw [← Finset.prod_mul_distrib]
    have hrhs : (3 * X₀ + 1) ^ A * P =
        ∏ i ∈ Finset.range A, ((3 * X₀ + 1) * CollatzLean.iterSyracuse i x₀) := by
      conv_lhs =>
        lhs
        rw [← Finset.card_range A, ← Finset.prod_const]
      rw [← Finset.prod_mul_distrib]
    rw [hlhs, hrhs]
    refine Finset.prod_le_prod fun i hi => ?_
    have hxi := hmin i (Finset.mem_range.mp hi)
    nlinarith
  have h2 : 2 ^ S * X₀ ^ A ≤ (3 * X₀ + 1) ^ A := Nat.le_of_mul_le_mul_right hhi_mul hP_pos
  exact ⟨h1, h2⟩

theorem two_pow_1054_lt_three_pow_665 : (2 : ℕ) ^ 1054 < 3 ^ 665 := by
  set_option exponentiation.threshold 2048 in decide

theorem three_pow_28_upper_306 : (3 * 2 ^ 28 + 1 : ℕ) ^ 306 < 2 ^ 485 * (2 ^ 28) ^ 306 := by
  set_option exponentiation.threshold 16384 in decide

theorem three_pow_7_upper_3 : (3 * 7 + 1 : ℕ) ^ 3 < 2 ^ 5 * 7 ^ 3 := by
  decide

/-- **Closed-cycle `(1054/665, 485/306)` convergent sandwich above `2^28`:**
every closed Syracuse cycle staying `≥ 2^28` obeys `1054 * A < 665 * S ∧ 306 * S < 485 * A`. -/
theorem closed_cycle_convergent_sandwich_28 {A x₀ : ℕ} (hA : 1 ≤ A)
    (hcyc : CollatzLean.iterSyracuse A x₀ = x₀)
    (hmin : ∀ i < A, 2 ^ 28 ≤ CollatzLean.iterSyracuse i x₀) :
    let S := ∑ i ∈ Finset.range A, CollatzLean.syracuseVal (CollatzLean.iterSyracuse i x₀)
    1054 * A < 665 * S ∧ 306 * S < 485 * A := by
  intro S
  have hslv := closed_cycle_two_sided_slope_sliver hA (by decide) hcyc hmin
  dsimp only at hslv
  have hlo : 1054 * A < 665 * S := by
    by_contra hle
    have hge : 665 * S ≤ 1054 * A := by omega
    have p1 : (2 : ℕ) ^ (665 * S) ≤ 2 ^ (1054 * A) := Nat.pow_le_pow_right (by decide) hge
    have p2 : (2 : ℕ) ^ (1054 * A) < (3 : ℕ) ^ (665 * A) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left two_pow_1054_lt_three_pow_665 (by omega)
    have p3 : (3 : ℕ) ^ (665 * A) < (2 : ℕ) ^ (665 * S) := by
      rw [mul_comm 665 A, pow_mul, mul_comm 665 S, pow_mul]
      exact Nat.pow_lt_pow_left hslv.1 (Nat.succ_ne_zero 664)
    exact absurd (lt_of_le_of_lt p1 (lt_trans p2 p3)) (lt_irrefl _)
  have hhi : 306 * S < 485 * A := by
    by_contra hle
    have hge : 485 * A ≤ 306 * S := by omega
    have p1 : (2 : ℕ) ^ (485 * A) * (2 ^ 28) ^ (306 * A) ≤
        2 ^ (306 * S) * (2 ^ 28) ^ (306 * A) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hge)
    have p2 : 2 ^ (306 * S) * (2 ^ 28) ^ (306 * A) ≤ (3 * 2 ^ 28 + 1) ^ (306 * A) := by
      have ha : (2 : ℕ) ^ (306 * S) = (2 ^ S) ^ 306 := by rw [mul_comm 306 S, pow_mul]
      have hb : ((2 : ℕ) ^ 28) ^ (306 * A) = ((2 ^ 28) ^ A) ^ 306 := by
        rw [mul_comm 306 A, pow_mul]
      have hl : 2 ^ (306 * S) * (2 ^ 28) ^ (306 * A) = (2 ^ S * (2 ^ 28) ^ A) ^ 306 := by
        rw [ha, hb, ← mul_pow]
      have hr : (3 * 2 ^ 28 + 1 : ℕ) ^ (306 * A) = ((3 * 2 ^ 28 + 1) ^ A) ^ 306 := by
        rw [mul_comm 306 A, pow_mul]
      rw [hl, hr]
      exact Nat.pow_le_pow_left hslv.2 306
    have p3 : (3 * 2 ^ 28 + 1 : ℕ) ^ (306 * A) < 2 ^ (485 * A) * (2 ^ 28) ^ (306 * A) := by
      have hl : (3 * 2 ^ 28 + 1 : ℕ) ^ (306 * A) = ((3 * 2 ^ 28 + 1) ^ 306) ^ A := by rw [pow_mul]
      have ha : (2 : ℕ) ^ (485 * A) = (2 ^ 485) ^ A := by rw [pow_mul]
      have hb : ((2 : ℕ) ^ 28) ^ (306 * A) = ((2 ^ 28) ^ 306) ^ A := by rw [pow_mul]
      have hr : 2 ^ (485 * A) * (2 ^ 28) ^ (306 * A) = (2 ^ 485 * (2 ^ 28) ^ 306) ^ A := by
        rw [ha, hb, ← mul_pow]
      rw [hl, hr]
      exact Nat.pow_lt_pow_left three_pow_28_upper_306 (by omega)
    exact absurd (lt_of_le_of_lt (le_trans p1 p2) p3) (lt_irrefl _)
  exact ⟨hlo, hhi⟩

/-- **Cycle slope cap above `7` (`3 * S < 5 * A`):**
every closed Syracuse cycle staying `≥ 7` satisfies `3 * S < 5 * A`. -/
theorem closed_cycle_three_mul_lt_five_mul {A x₀ : ℕ} (hA : 1 ≤ A)
    (hcyc : CollatzLean.iterSyracuse A x₀ = x₀)
    (hmin : ∀ i < A, 7 ≤ CollatzLean.iterSyracuse i x₀) :
    3 * (∑ i ∈ Finset.range A, CollatzLean.syracuseVal (CollatzLean.iterSyracuse i x₀)) < 5 * A := by
  set S := ∑ i ∈ Finset.range A, CollatzLean.syracuseVal (CollatzLean.iterSyracuse i x₀)
  have hslv := (closed_cycle_two_sided_slope_sliver hA (by decide) hcyc hmin).2
  by_contra hle
  have hge : 5 * A ≤ 3 * S := by omega
  have p1 : (2 : ℕ) ^ (5 * A) * 7 ^ (3 * A) ≤ 2 ^ (3 * S) * 7 ^ (3 * A) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hge)
  have p2 : 2 ^ (3 * S) * 7 ^ (3 * A) ≤ (3 * 7 + 1 : ℕ) ^ (3 * A) := by
    have hl : 2 ^ (3 * S) * 7 ^ (3 * A) = (2 ^ S * 7 ^ A) ^ 3 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm S 3, mul_comm A 3]
    have hr : (3 * 7 + 1 : ℕ) ^ (3 * A) = ((3 * 7 + 1) ^ A) ^ 3 := by
      rw [← pow_mul, mul_comm A 3]
    rw [hl, hr]
    exact Nat.pow_le_pow_left hslv 3
  have p3 : (3 * 7 + 1 : ℕ) ^ (3 * A) < 2 ^ (5 * A) * 7 ^ (3 * A) := by
    have hl : (3 * 7 + 1 : ℕ) ^ (3 * A) = ((3 * 7 + 1) ^ 3) ^ A := by rw [pow_mul]
    have hr : 2 ^ (5 * A) * 7 ^ (3 * A) = (2 ^ 5 * 7 ^ 3) ^ A := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [hl, hr]
    exact Nat.pow_lt_pow_left three_pow_7_upper_3 (by omega)
  exact absurd (lt_of_le_of_lt (le_trans p1 p2) p3) (lt_irrefl _)

private theorem iterSyracuse_pos_all {x₀ : ℕ} (hx₀ : 1 ≤ x₀) :
    ∀ i, 1 ≤ CollatzLean.iterSyracuse i x₀ := by
  intro i
  induction i with
  | zero => exact hx₀
  | succ i _ =>
    rw [iterSyracuse_succ_step i x₀]
    have hne : 1 ≤ 3 * CollatzLean.iterSyracuse i x₀ + 1 := by omega
    have hfac := CollatzLean.two_pow_val2_mul_oddPart (3 * CollatzLean.iterSyracuse i x₀ + 1) hne
    by_contra h0
    have hs0 : CollatzLean.syracuseStep (CollatzLean.iterSyracuse i x₀) = 0 := by omega
    change 2 ^ _ * CollatzLean.syracuseStep (CollatzLean.iterSyracuse i x₀) = _ at hfac
    rw [hs0, mul_zero] at hfac
    omega

/-- **Exact Closed-Cycle MSB-Overflow Conservation:** on every `A`-periodic Syracuse cycle (`1 ≤ x₀`),
the number of steps where `bitLen(3x + 1) = bitLen(x) + 2` equals `S - A`. -/
theorem closed_cycle_msbCarry_sum_eq_sub {A x₀ : ℕ} (hx₀ : 1 ≤ x₀)
    (hcyc : CollatzLean.iterSyracuse A x₀ = x₀) :
    (∑ i ∈ Finset.range A, msbCarryBit (CollatzLean.iterSyracuse i x₀)) + A =
      ∑ i ∈ Finset.range A, CollatzLean.syracuseVal (CollatzLean.iterSyracuse i x₀) := by
  have htel : ∑ i ∈ Finset.range A,
      ((CollatzLean.bitLen (CollatzLean.iterSyracuse (i + 1) x₀) : ℤ) -
        (CollatzLean.bitLen (CollatzLean.iterSyracuse i x₀) : ℤ)) = 0 := by
    rw [Finset.sum_range_sub (fun i => (CollatzLean.bitLen (CollatzLean.iterSyracuse i x₀) : ℤ))]
    simp [hcyc, CollatzLean.iterSyracuse]
  have hstep_sum : ∑ i ∈ Finset.range A,
      ((CollatzLean.bitLen (CollatzLean.iterSyracuse (i + 1) x₀) : ℤ) -
        (CollatzLean.bitLen (CollatzLean.iterSyracuse i x₀) : ℤ)) =
      ∑ i ∈ Finset.range A,
        (1 + (msbCarryBit (CollatzLean.iterSyracuse i x₀) : ℤ) -
          (CollatzLean.syracuseVal (CollatzLean.iterSyracuse i x₀) : ℤ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iterSyracuse_succ_step i x₀]
    exact karp_bitLen_step_identity (CollatzLean.iterSyracuse i x₀) (iterSyracuse_pos_all hx₀ i)
  rw [htel] at hstep_sum
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at hstep_sum
  have hz : ((∑ i ∈ Finset.range A, msbCarryBit (CollatzLean.iterSyracuse i x₀) + A : ℕ) : ℤ) =
      ((∑ i ∈ Finset.range A, CollatzLean.syracuseVal (CollatzLean.iterSyracuse i x₀) : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hz

/-- **Pinned MSB-Overflow Fraction Above `2^28`:**
`389 * A < 665 * ∑ msbCarryBit ∧ 306 * ∑ msbCarryBit < 179 * A`. -/
theorem closed_cycle_msbCarry_sliver_28 {A x₀ : ℕ} (hA : 1 ≤ A)
    (hcyc : CollatzLean.iterSyracuse A x₀ = x₀)
    (hmin : ∀ i < A, 2 ^ 28 ≤ CollatzLean.iterSyracuse i x₀) :
    let M := ∑ i ∈ Finset.range A, msbCarryBit (CollatzLean.iterSyracuse i x₀)
    389 * A < 665 * M ∧ 306 * M < 179 * A := by
  intro M
  have hx₀ : 1 ≤ x₀ := by
    have := hmin 0 hA
    simpa [CollatzLean.iterSyracuse] using le_trans (by decide) this
  have hcons := closed_cycle_msbCarry_sum_eq_sub hx₀ hcyc
  have hslv := closed_cycle_convergent_sandwich_28 hA hcyc hmin
  omega

/-! ## 3. Exact Karp Potential Hitting-Set Cycle Exclusions -/

/-- Exact Bellman–Ford integer potential proving cycles (`x ≥ 7`) cannot avoid `{9, 15} mod 16`. -/
def karpPot9_15 (r : ℕ) : ℤ :=
  match r % 16 with
  | 7 => 0
  | 3 => 2
  | 11 => 2
  | _ => 4

theorem karpPot9_15_bounds (r : ℕ) : 0 ≤ karpPot9_15 r ∧ karpPot9_15 r ≤ 4 := by
  unfold karpPot9_15
  have hr : r % 16 < 16 := Nat.mod_lt r (by decide)
  interval_cases (r % 16) <;> norm_num

theorem karpPot9_15_step (n : ℕ) (hodd : n % 2 = 1)
    (h9 : n % 16 ≠ 9) (h15 : n % 16 ≠ 15)
    (hs9 : CollatzLean.syracuseStep n % 16 ≠ 9) (hs15 : CollatzLean.syracuseStep n % 16 ≠ 15) :
    5 ≤ 3 * (CollatzLean.syracuseVal n : ℤ) + karpPot9_15 (CollatzLean.syracuseStep n) - karpPot9_15 n := by
  have hdm := Nat.div_add_mod n 16
  set q := n / 16
  set r := n % 16
  have hr : r < 16 := Nat.mod_lt n (by decide)
  interval_cases r <;> try omega
  · have heq : 3 * n + 1 = 2 ^ 2 * (12 * q + 1) := by omega
    have hq_odd : (12 * q + 1) % 2 = 1 := by omega
    have hv : CollatzLean.syracuseVal n = 2 := by
      unfold CollatzLean.syracuseVal; rw [heq, val2_two_pow_mul_odd 2 _ hq_odd]
    have hs : CollatzLean.syracuseStep n = 12 * q + 1 := by
      unfold CollatzLean.syracuseStep; rw [heq, oddPart_two_pow_mul_odd 2 _ hq_odd]
    have hp1 : karpPot9_15 n = 4 := by unfold karpPot9_15; rw [show n % 16 = 1 by omega]; rfl
    have hmod_s : CollatzLean.syracuseStep n % 16 = 1 ∨ CollatzLean.syracuseStep n % 16 = 5 ∨
        CollatzLean.syracuseStep n % 16 = 9 ∨ CollatzLean.syracuseStep n % 16 = 13 := by
      rw [hs]; omega
    rcases hmod_s with hm | hm | hm | hm
    · have hp2 : karpPot9_15 (CollatzLean.syracuseStep n) = 4 := by unfold karpPot9_15; rw [hm]; rfl
      rw [hv, hp1, hp2]; norm_num
    · have hp2 : karpPot9_15 (CollatzLean.syracuseStep n) = 4 := by unfold karpPot9_15; rw [hm]; rfl
      rw [hv, hp1, hp2]; norm_num
    · exact absurd hm hs9
    · have hp2 : karpPot9_15 (CollatzLean.syracuseStep n) = 4 := by unfold karpPot9_15; rw [hm]; rfl
      rw [hv, hp1, hp2]; norm_num
  · have heq : 3 * n + 1 = 2 ^ 1 * (24 * q + 5) := by omega
    have hq_odd : (24 * q + 5) % 2 = 1 := by omega
    have hv : CollatzLean.syracuseVal n = 1 := by
      unfold CollatzLean.syracuseVal; rw [heq, val2_two_pow_mul_odd 1 _ hq_odd]
    have hs : CollatzLean.syracuseStep n = 24 * q + 5 := by
      unfold CollatzLean.syracuseStep; rw [heq, oddPart_two_pow_mul_odd 1 _ hq_odd]
    have hp1 : karpPot9_15 n = 2 := by unfold karpPot9_15; rw [show n % 16 = 3 by omega]; rfl
    have hmod_s : CollatzLean.syracuseStep n % 16 = 5 ∨ CollatzLean.syracuseStep n % 16 = 13 := by
      rw [hs]; omega
    rcases hmod_s with hm | hm
    · have hp2 : karpPot9_15 (CollatzLean.syracuseStep n) = 4 := by unfold karpPot9_15; rw [hm]; rfl
      rw [hv, hp1, hp2]; norm_num
    · have hp2 : karpPot9_15 (CollatzLean.syracuseStep n) = 4 := by unfold karpPot9_15; rw [hm]; rfl
      rw [hv, hp1, hp2]; norm_num
  · have hdvd8 : 2 ^ 3 ∣ 3 * n + 1 := by omega
    have hv : 3 ≤ CollatzLean.syracuseVal n := le_val2_of_two_pow_dvd (by omega) hdvd8
    have hp1 : karpPot9_15 n = 4 := by unfold karpPot9_15; rw [show n % 16 = 5 by omega]; rfl
    have hp2 := (karpPot9_15_bounds (CollatzLean.syracuseStep n)).1
    rw [hp1]; omega
  · have heq : 3 * n + 1 = 2 ^ 1 * (24 * q + 11) := by omega
    have hq_odd : (24 * q + 11) % 2 = 1 := by omega
    have hv : CollatzLean.syracuseVal n = 1 := by
      unfold CollatzLean.syracuseVal; rw [heq, val2_two_pow_mul_odd 1 _ hq_odd]
    have hs : CollatzLean.syracuseStep n = 24 * q + 11 := by
      unfold CollatzLean.syracuseStep; rw [heq, oddPart_two_pow_mul_odd 1 _ hq_odd]
    have hp1 : karpPot9_15 n = 0 := by unfold karpPot9_15; rw [show n % 16 = 7 by omega]; rfl
    have hmod_s : CollatzLean.syracuseStep n % 16 = 3 ∨ CollatzLean.syracuseStep n % 16 = 11 := by
      rw [hs]; omega
    rcases hmod_s with hm | hm
    · have hp2 : karpPot9_15 (CollatzLean.syracuseStep n) = 2 := by unfold karpPot9_15; rw [hm]; rfl
      rw [hv, hp1, hp2]; norm_num
    · have hp2 : karpPot9_15 (CollatzLean.syracuseStep n) = 2 := by unfold karpPot9_15; rw [hm]; rfl
      rw [hv, hp1, hp2]; norm_num
  · have heq : 3 * n + 1 = 2 ^ 1 * (24 * q + 17) := by omega
    have hq_odd : (24 * q + 17) % 2 = 1 := by omega
    have hv : CollatzLean.syracuseVal n = 1 := by
      unfold CollatzLean.syracuseVal; rw [heq, val2_two_pow_mul_odd 1 _ hq_odd]
    have hs : CollatzLean.syracuseStep n = 24 * q + 17 := by
      unfold CollatzLean.syracuseStep; rw [heq, oddPart_two_pow_mul_odd 1 _ hq_odd]
    have hp1 : karpPot9_15 n = 2 := by unfold karpPot9_15; rw [show n % 16 = 11 by omega]; rfl
    have hmod_s : CollatzLean.syracuseStep n % 16 = 1 ∨ CollatzLean.syracuseStep n % 16 = 9 := by
      rw [hs]; omega
    rcases hmod_s with hm | hm
    · have hp2 : karpPot9_15 (CollatzLean.syracuseStep n) = 4 := by unfold karpPot9_15; rw [hm]; rfl
      rw [hv, hp1, hp2]; norm_num
    · exact absurd hm hs9
  · have hdvd8 : 2 ^ 3 ∣ 3 * n + 1 := by omega
    have hv : 3 ≤ CollatzLean.syracuseVal n := le_val2_of_two_pow_dvd (by omega) hdvd8
    have hp1 : karpPot9_15 n = 4 := by unfold karpPot9_15; rw [show n % 16 = 13 by omega]; rfl
    have hp2 := (karpPot9_15_bounds (CollatzLean.syracuseStep n)).1
    rw [hp1]; omega

/-- **Karp Hitting-Set Exclusion `{9, 15} mod 16`:**
no closed Syracuse cycle with `x_i ≥ 7` can avoid both `9 mod 16` and `15 mod 16`. -/
theorem karp_no_cycle_avoiding_9_15_mod16 {A x₀ : ℕ} (hA : 1 ≤ A) (hodd : x₀ % 2 = 1)
    (hcyc : CollatzLean.iterSyracuse A x₀ = x₀)
    (hmin : ∀ i < A, 7 ≤ CollatzLean.iterSyracuse i x₀)
    (havoid : ∀ i, CollatzLean.iterSyracuse i x₀ % 16 ≠ 9 ∧ CollatzLean.iterSyracuse i x₀ % 16 ≠ 15) :
    False := by
  have hlt := closed_cycle_three_mul_lt_five_mul hA hcyc hmin
  have hstep_sum : ∑ i ∈ Finset.range A, (5 : ℤ) ≤
      ∑ i ∈ Finset.range A,
        (3 * (CollatzLean.syracuseVal (CollatzLean.iterSyracuse i x₀) : ℤ) +
          (karpPot9_15 (CollatzLean.iterSyracuse (i + 1) x₀) -
            karpPot9_15 (CollatzLean.iterSyracuse i x₀))) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hit := iterSyracuse_succ_step i x₀
    rw [hit]
    have hsi := karpPot9_15_step (CollatzLean.iterSyracuse i x₀)
      (CollatzLean.iterSyracuse_odd i x₀ hodd) (havoid i).1 (havoid i).2
      (by rw [← hit]; exact (havoid (i + 1)).1) (by rw [← hit]; exact (havoid (i + 1)).2)
    linarith
  have htel : ∑ i ∈ Finset.range A,
      (karpPot9_15 (CollatzLean.iterSyracuse (i + 1) x₀) -
        karpPot9_15 (CollatzLean.iterSyracuse i x₀)) = 0 := by
    rw [Finset.sum_range_sub (fun i => karpPot9_15 (CollatzLean.iterSyracuse i x₀))]
    simp [hcyc, CollatzLean.iterSyracuse]
  rw [Finset.sum_add_distrib, htel, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hstep_sum
  have hge_nat : 5 * A ≤ 3 * ∑ i ∈ Finset.range A, CollatzLean.syracuseVal (CollatzLean.iterSyracuse i x₀) := by
    exact_mod_cast (by linarith : (5 : ℤ) * A ≤
      3 * ∑ i ∈ Finset.range A, (CollatzLean.syracuseVal (CollatzLean.iterSyracuse i x₀) : ℤ))
  omega

/-- Exact Bellman–Ford integer potential proving cycles (`x ≥ 7`) cannot avoid `{11, 15} mod 16`. -/
def karpPot11_15 (r : ℕ) : ℤ :=
  match r % 16 with
  | 3 => 2
  | 5 => 4
  | 13 => 4
  | _ => 0

theorem karpPot11_15_bounds (r : ℕ) : 0 ≤ karpPot11_15 r ∧ karpPot11_15 r ≤ 4 := by
  unfold karpPot11_15
  have hr : r % 16 < 16 := Nat.mod_lt r (by decide)
  interval_cases (r % 16) <;> norm_num

theorem karpPot11_15_step (n : ℕ) (hodd : n % 2 = 1)
    (h11 : n % 16 ≠ 11) (h15 : n % 16 ≠ 15)
    (hs11 : CollatzLean.syracuseStep n % 16 ≠ 11) (hs15 : CollatzLean.syracuseStep n % 16 ≠ 15) :
    5 ≤ 3 * (CollatzLean.syracuseVal n : ℤ) + karpPot11_15 (CollatzLean.syracuseStep n) - karpPot11_15 n := by
  have hdm := Nat.div_add_mod n 16
  set q := n / 16
  set r := n % 16
  have hr : r < 16 := Nat.mod_lt n (by decide)
  interval_cases r <;> try omega
  · have heq : 3 * n + 1 = 2 ^ 2 * (12 * q + 1) := by omega
    have hq_odd : (12 * q + 1) % 2 = 1 := by omega
    have hv : CollatzLean.syracuseVal n = 2 := by
      unfold CollatzLean.syracuseVal; rw [heq, val2_two_pow_mul_odd 2 _ hq_odd]
    have hp1 : karpPot11_15 n = 0 := by unfold karpPot11_15; rw [show n % 16 = 1 by omega]; rfl
    have hp2 := (karpPot11_15_bounds (CollatzLean.syracuseStep n)).1
    rw [hv, hp1]; omega
  · have heq : 3 * n + 1 = 2 ^ 1 * (24 * q + 5) := by omega
    have hq_odd : (24 * q + 5) % 2 = 1 := by omega
    have hv : CollatzLean.syracuseVal n = 1 := by
      unfold CollatzLean.syracuseVal; rw [heq, val2_two_pow_mul_odd 1 _ hq_odd]
    have hs : CollatzLean.syracuseStep n = 24 * q + 5 := by
      unfold CollatzLean.syracuseStep; rw [heq, oddPart_two_pow_mul_odd 1 _ hq_odd]
    have hp1 : karpPot11_15 n = 2 := by unfold karpPot11_15; rw [show n % 16 = 3 by omega]; rfl
    have hmod_s : CollatzLean.syracuseStep n % 16 = 5 ∨ CollatzLean.syracuseStep n % 16 = 13 := by
      rw [hs]; omega
    rcases hmod_s with hm | hm
    · have hp2 : karpPot11_15 (CollatzLean.syracuseStep n) = 4 := by unfold karpPot11_15; rw [hm]; rfl
      rw [hv, hp1, hp2]; norm_num
    · have hp2 : karpPot11_15 (CollatzLean.syracuseStep n) = 4 := by unfold karpPot11_15; rw [hm]; rfl
      rw [hv, hp1, hp2]; norm_num
  · have hdvd8 : 2 ^ 3 ∣ 3 * n + 1 := by omega
    have hv : 3 ≤ CollatzLean.syracuseVal n := le_val2_of_two_pow_dvd (by omega) hdvd8
    have hp1 : karpPot11_15 n = 4 := by unfold karpPot11_15; rw [show n % 16 = 5 by omega]; rfl
    have hp2 := (karpPot11_15_bounds (CollatzLean.syracuseStep n)).1
    rw [hp1]; omega
  · have heq : 3 * n + 1 = 2 ^ 1 * (24 * q + 11) := by omega
    have hq_odd : (24 * q + 11) % 2 = 1 := by omega
    have hv : CollatzLean.syracuseVal n = 1 := by
      unfold CollatzLean.syracuseVal; rw [heq, val2_two_pow_mul_odd 1 _ hq_odd]
    have hs : CollatzLean.syracuseStep n = 24 * q + 11 := by
      unfold CollatzLean.syracuseStep; rw [heq, oddPart_two_pow_mul_odd 1 _ hq_odd]
    have hp1 : karpPot11_15 n = 0 := by unfold karpPot11_15; rw [show n % 16 = 7 by omega]; rfl
    have hmod_s : CollatzLean.syracuseStep n % 16 = 3 := by
      rw [hs] at hs11 ⊢; omega
    have hp2 : karpPot11_15 (CollatzLean.syracuseStep n) = 2 := by unfold karpPot11_15; rw [hmod_s]; rfl
    rw [hv, hp1, hp2]; norm_num
  · have heq : 3 * n + 1 = 2 ^ 2 * (12 * q + 7) := by omega
    have hq_odd : (12 * q + 7) % 2 = 1 := by omega
    have hv : CollatzLean.syracuseVal n = 2 := by
      unfold CollatzLean.syracuseVal; rw [heq, val2_two_pow_mul_odd 2 _ hq_odd]
    have hp1 : karpPot11_15 n = 0 := by unfold karpPot11_15; rw [show n % 16 = 9 by omega]; rfl
    have hp2 := (karpPot11_15_bounds (CollatzLean.syracuseStep n)).1
    rw [hv, hp1]; omega
  · have hdvd8 : 2 ^ 3 ∣ 3 * n + 1 := by omega
    have hv : 3 ≤ CollatzLean.syracuseVal n := le_val2_of_two_pow_dvd (by omega) hdvd8
    have hp1 : karpPot11_15 n = 4 := by unfold karpPot11_15; rw [show n % 16 = 13 by omega]; rfl
    have hp2 := (karpPot11_15_bounds (CollatzLean.syracuseStep n)).1
    rw [hp1]; omega

/-- **Karp Hitting-Set Exclusion `{11, 15} mod 16`:**
no closed Syracuse cycle with `x_i ≥ 7` can avoid both `11 mod 16` and `15 mod 16`. -/
theorem karp_no_cycle_avoiding_11_15_mod16 {A x₀ : ℕ} (hA : 1 ≤ A) (hodd : x₀ % 2 = 1)
    (hcyc : CollatzLean.iterSyracuse A x₀ = x₀)
    (hmin : ∀ i < A, 7 ≤ CollatzLean.iterSyracuse i x₀)
    (havoid : ∀ i, CollatzLean.iterSyracuse i x₀ % 16 ≠ 11 ∧ CollatzLean.iterSyracuse i x₀ % 16 ≠ 15) :
    False := by
  have hlt := closed_cycle_three_mul_lt_five_mul hA hcyc hmin
  have hstep_sum : ∑ i ∈ Finset.range A, (5 : ℤ) ≤
      ∑ i ∈ Finset.range A,
        (3 * (CollatzLean.syracuseVal (CollatzLean.iterSyracuse i x₀) : ℤ) +
          (karpPot11_15 (CollatzLean.iterSyracuse (i + 1) x₀) -
            karpPot11_15 (CollatzLean.iterSyracuse i x₀))) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hit := iterSyracuse_succ_step i x₀
    rw [hit]
    have hsi := karpPot11_15_step (CollatzLean.iterSyracuse i x₀)
      (CollatzLean.iterSyracuse_odd i x₀ hodd) (havoid i).1 (havoid i).2
      (by rw [← hit]; exact (havoid (i + 1)).1) (by rw [← hit]; exact (havoid (i + 1)).2)
    linarith
  have htel : ∑ i ∈ Finset.range A,
      (karpPot11_15 (CollatzLean.iterSyracuse (i + 1) x₀) -
        karpPot11_15 (CollatzLean.iterSyracuse i x₀)) = 0 := by
    rw [Finset.sum_range_sub (fun i => karpPot11_15 (CollatzLean.iterSyracuse i x₀))]
    simp [hcyc, CollatzLean.iterSyracuse]
  rw [Finset.sum_add_distrib, htel, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hstep_sum
  have hge_nat : 5 * A ≤ 3 * ∑ i ∈ Finset.range A, CollatzLean.syracuseVal (CollatzLean.iterSyracuse i x₀) := by
    exact_mod_cast (by linarith : (5 : ℤ) * A ≤
      3 * ∑ i ∈ Finset.range A, (CollatzLean.syracuseVal (CollatzLean.iterSyracuse i x₀) : ℤ))
  omega

/-- Upper-slope Karp potential (`{0, 1}`): proves no cycle avoids `5 mod 8` and `1 mod 32`. -/
def karpPotHi (r : ℕ) : ℤ :=
  if r % 16 = 9 then 1 else 0

theorem karpPotHi_bounds (r : ℕ) : 0 ≤ karpPotHi r ∧ karpPotHi r ≤ 1 := by
  unfold karpPotHi
  split_ifs <;> omega

theorem karpPotHi_step (n : ℕ) (hodd : n % 2 = 1)
    (h5 : n % 8 ≠ 5) (h1 : n % 32 ≠ 1) (hs5 : CollatzLean.syracuseStep n % 8 ≠ 5) :
    2 * (CollatzLean.syracuseVal n : ℤ) + karpPotHi (CollatzLean.syracuseStep n) - karpPotHi n ≤ 3 := by
  have hdm := Nat.div_add_mod n 32
  set q := n / 32
  set r := n % 32
  have hr : r < 32 := Nat.mod_lt n (by decide)
  by_cases hmod4 : n % 4 = 3
  · have hm16 : n % 16 ≠ 9 := by omega
    have heq : 3 * n + 1 = 2 ^ 1 * (6 * (n / 4) + 5) := by omega
    have hq_odd : (6 * (n / 4) + 5) % 2 = 1 := by omega
    have hv : CollatzLean.syracuseVal n = 1 := by
      unfold CollatzLean.syracuseVal; rw [heq, val2_two_pow_mul_odd 1 _ hq_odd]
    have hp1 : karpPotHi n = 0 := by unfold karpPotHi; simp [hm16]
    have hp2 := (karpPotHi_bounds (CollatzLean.syracuseStep n)).2
    rw [hv, hp1]; omega
  · have hm8 : n % 8 = 1 := by omega
    rcases (by omega : r = 1 ∨ r = 9 ∨ r = 17 ∨ r = 25) with hr1 | hr9 | hr17 | hr25
    · exact absurd hr1 h1
    · have heq : 3 * n + 1 = 2 ^ 2 * (24 * q + 7) := by omega
      have hq_odd : (24 * q + 7) % 2 = 1 := by omega
      have hv : CollatzLean.syracuseVal n = 2 := by
        unfold CollatzLean.syracuseVal; rw [heq, val2_two_pow_mul_odd 2 _ hq_odd]
      have hs : CollatzLean.syracuseStep n = 24 * q + 7 := by
        unfold CollatzLean.syracuseStep; rw [heq, oddPart_two_pow_mul_odd 2 _ hq_odd]
      have hp1 : karpPotHi n = 1 := by unfold karpPotHi; simp [show n % 16 = 9 by omega]
      have hp2 : karpPotHi (CollatzLean.syracuseStep n) = 0 := by
        unfold karpPotHi
        have hns : CollatzLean.syracuseStep n % 16 ≠ 9 := by rw [hs]; omega
        simp [hns]
      rw [hv, hp1, hp2]; norm_num
    · have heq : 3 * n + 1 = 2 ^ 2 * (24 * q + 13) := by omega
      have hq_odd : (24 * q + 13) % 2 = 1 := by omega
      have hs : CollatzLean.syracuseStep n = 24 * q + 13 := by
        unfold CollatzLean.syracuseStep; rw [heq, oddPart_two_pow_mul_odd 2 _ hq_odd]
      have hs_m : CollatzLean.syracuseStep n % 8 = 5 := by rw [hs]; omega
      exact absurd hs_m hs5
    · have heq : 3 * n + 1 = 2 ^ 2 * (24 * q + 19) := by omega
      have hq_odd : (24 * q + 19) % 2 = 1 := by omega
      have hv : CollatzLean.syracuseVal n = 2 := by
        unfold CollatzLean.syracuseVal; rw [heq, val2_two_pow_mul_odd 2 _ hq_odd]
      have hs : CollatzLean.syracuseStep n = 24 * q + 19 := by
        unfold CollatzLean.syracuseStep; rw [heq, oddPart_two_pow_mul_odd 2 _ hq_odd]
      have hp1 : karpPotHi n = 1 := by unfold karpPotHi; simp [show n % 16 = 9 by omega]
      have hp2 : karpPotHi (CollatzLean.syracuseStep n) = 0 := by
        unfold karpPotHi
        have hns : CollatzLean.syracuseStep n % 16 ≠ 9 := by rw [hs]; omega
        simp [hns]
      rw [hv, hp1, hp2]; norm_num

/-- **Universal Upper-Slope Hitting-Set Exclusion (`{5 mod 8, 1 mod 32}`):**
every closed Syracuse cycle (`A ≥ 1, x₀ ≥ 1`) MUST visit either `5 mod 8` or `1 mod 32`. -/
theorem karp_no_cycle_avoiding_5mod8_1mod32 {A x₀ : ℕ} (hA : 1 ≤ A) (hx₀ : 1 ≤ x₀)
    (hodd : x₀ % 2 = 1) (hcyc : CollatzLean.iterSyracuse A x₀ = x₀)
    (havoid : ∀ i, CollatzLean.iterSyracuse i x₀ % 8 ≠ 5 ∧ CollatzLean.iterSyracuse i x₀ % 32 ≠ 1) :
    False := by
  have hpos_all : ∀ i < A, 1 ≤ CollatzLean.iterSyracuse i x₀ := fun i _ => iterSyracuse_pos_all hx₀ i
  have hgt := (closed_cycle_two_sided_slope_sliver hA (by decide) hcyc hpos_all).1
  have hstep_sum : ∑ i ∈ Finset.range A,
      (2 * (CollatzLean.syracuseVal (CollatzLean.iterSyracuse i x₀) : ℤ) +
        (karpPotHi (CollatzLean.iterSyracuse (i + 1) x₀) -
          karpPotHi (CollatzLean.iterSyracuse i x₀))) ≤
      ∑ i ∈ Finset.range A, (3 : ℤ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hit := iterSyracuse_succ_step i x₀
    rw [hit]
    have hsi := karpPotHi_step (CollatzLean.iterSyracuse i x₀)
      (CollatzLean.iterSyracuse_odd i x₀ hodd) (havoid i).1 (havoid i).2
      (by rw [← hit]; exact (havoid (i + 1)).1)
    linarith
  have htel : ∑ i ∈ Finset.range A,
      (karpPotHi (CollatzLean.iterSyracuse (i + 1) x₀) -
        karpPotHi (CollatzLean.iterSyracuse i x₀)) = 0 := by
    rw [Finset.sum_range_sub (fun i => karpPotHi (CollatzLean.iterSyracuse i x₀))]
    simp [hcyc, CollatzLean.iterSyracuse]
  rw [Finset.sum_add_distrib, htel, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hstep_sum
  set S := ∑ i ∈ Finset.range A, CollatzLean.syracuseVal (CollatzLean.iterSyracuse i x₀)
  have hle_nat : 2 * S ≤ 3 * A := by
    have h2S : 2 * (S : ℤ) ≤ 3 * (A : ℤ) := by
      have hsc : (S : ℤ) =
          ∑ i ∈ Finset.range A, (CollatzLean.syracuseVal (CollatzLean.iterSyracuse i x₀) : ℤ) := by
        dsimp only [S]
        push_cast
        rfl
      linarith
    exact_mod_cast h2S
  have p1 : (3 : ℕ) ^ (2 * A) < 2 ^ (2 * S) := by
    rw [mul_comm 2 A, pow_mul, mul_comm 2 S, pow_mul]
    exact Nat.pow_lt_pow_left hgt (by decide)
  have p2 : (2 : ℕ) ^ (2 * S) ≤ 2 ^ (3 * A) := Nat.pow_le_pow_right (by decide) hle_nat
  have p3 : (2 : ℕ) ^ (3 * A) < 3 ^ (2 * A) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left (by decide : 2 ^ 3 < 3 ^ 2) (by omega)
  exact absurd (lt_trans (lt_of_lt_of_le p1 p2) p3) (lt_irrefl _)

/-! ## 4. Non-Vacuity Above `2^27` & Mandatory Five-Foil Discrimination -/

/-- Non-vacuity (`> 2^27`) + 5-foil verification:
1. On trivial cycle `x₀ = 1, A = 1`: `iterSyracuse 1 1 = 1` and `msbCarryBit 1 = 1`.
2. Above `2^27` (`n = 2^28 + 3 = 268435459`): `karp_bitLen_step_identity` holds with `2^27 < n`.
3. Foils: `3n - 1` (`5, 7`), `5n + 1` (`13, 33, 83`), `3n + 13` (`211`) avoid `{9, 15} mod 16`,
   and `2^28 - 9 > 2^27` (ghost). -/
example :
    (CollatzLean.iterSyracuse 1 1 = 1 ∧ msbCarryBit 1 = 1 ∧
      (CollatzLean.bitLen (CollatzLean.syracuseStep (2 ^ 28 + 3)) : ℤ) -
        (CollatzLean.bitLen (2 ^ 28 + 3) : ℤ) =
        1 + (msbCarryBit (2 ^ 28 + 3) : ℤ) - (CollatzLean.syracuseVal (2 ^ 28 + 3) : ℤ)) ∧
    (2 ^ 27 < 2 ^ 28 + 3 ∧ (2 ^ 28 + 3) % 2 = 1) ∧
    (5 % 16 ∉ ({9, 15} : List ℕ) ∧ 7 % 16 ∉ ({9, 15} : List ℕ)) ∧
    (13 % 16 ∉ ({9, 15} : List ℕ) ∧ 33 % 16 ∉ ({9, 15} : List ℕ) ∧ 83 % 16 ∉ ({9, 15} : List ℕ)) ∧
    (211 % 16 ∉ ({9, 15} : List ℕ)) ∧
    ((2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - 9) := by
  have hs1 : CollatzLean.iterSyracuse 1 1 = 1 := by
    change CollatzLean.syracuseStep 1 = 1
    unfold CollatzLean.syracuseStep
    have h4 : 3 * 1 + 1 = 2 ^ 2 * 1 := rfl
    rw [h4, oddPart_two_pow_mul_odd 2 1 rfl]
  have hbl1 : CollatzLean.bitLen 1 = 1 := bitLen_eq_of_pow_le_lt (by decide) (by decide) (by decide)
  have hmsb1 : msbCarryBit 1 = 1 := by
    unfold msbCarryBit
    rw [hbl1]
    decide
  refine ⟨⟨hs1, hmsb1, karp_bitLen_step_identity (2 ^ 28 + 3) (by decide)⟩,
    by decide, by decide, by decide, by decide, by norm_num⟩

end CollatzAnalytic.KarpCycleDischarging

#print axioms CollatzAnalytic.KarpCycleDischarging.karp_bitLen_step_identity
#print axioms CollatzAnalytic.KarpCycleDischarging.closed_cycle_two_sided_slope_sliver
#print axioms CollatzAnalytic.KarpCycleDischarging.closed_cycle_convergent_sandwich_28
#print axioms CollatzAnalytic.KarpCycleDischarging.closed_cycle_three_mul_lt_five_mul
#print axioms CollatzAnalytic.KarpCycleDischarging.closed_cycle_msbCarry_sum_eq_sub
#print axioms CollatzAnalytic.KarpCycleDischarging.closed_cycle_msbCarry_sliver_28
#print axioms CollatzAnalytic.KarpCycleDischarging.karp_no_cycle_avoiding_9_15_mod16
#print axioms CollatzAnalytic.KarpCycleDischarging.karp_no_cycle_avoiding_11_15_mod16
#print axioms CollatzAnalytic.KarpCycleDischarging.karp_no_cycle_avoiding_5mod8_1mod32
