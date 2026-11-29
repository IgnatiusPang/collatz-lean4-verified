/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TightConstantCompanions
import CollatzAnalytic.UnconditionalCycles

/-!
# All-`S` `1`-Swap Exclusion & Tight (`15 · 10^55`, `κ = 14`) Quasi-Balanced `k`-Swap Closure

Provides two unconditional `iterShortcut` cycle-exclusion theorems for `BiRadixCarrySystem`:

1. **`no_nontrivial_one_swap_cycles`:** Every `S`-periodic positive shortcut cycle (`S ≥ 1, x ≥ 1`)
   admitting a single circular adjacent swap `10 ↔ 01` satisfies `x = 1 ∨ x = 2` (for ALL `S`,
   with zero Rhin/Baker hypothesis and zero period cutoff).
   Foil separation: `[true, false, true, true, false]` (`3n - 1` cycle at `5`) admits a
   `1`-swap cyclic shift (`r = 2`).
2. **`no_nontrivial_quasi_balanced_k_swap_cycles_tight`:** Tightens
   `CollatzAnalytic.no_nontrivial_quasi_balanced_k_swap_cycles` from `κ = 85` (`11801^28`) to
   Phase 69A's `κ = 14` (`15 · 10^55`) threshold `tightKSwapCutoff k D₀ = 20 * k * (k + D₀ + 31)`.
-/

namespace CollatzAnalytic.OneSwapAndTightCycleLaws

open CollatzLean
open CollatzAnalytic.QuasiBalancedRhinGap
open CollatzAnalytic.TightConstantCompanions

private theorem shortcutWordDrift_pair_true_false (g : List Bool) :
    shortcutWordDrift ([true, false] ++ g) = 3 ^ shortcutOnes g + 4 * shortcutWordDrift g := by
  simp only [List.cons_append, List.nil_append, shortcutWordDrift, shortcutOnes, Bool.false_eq_true,
    ↓reduceIte, Nat.zero_add]
  ring

private theorem shortcutWordDrift_pair_false_true (g : List Bool) :
    shortcutWordDrift ([false, true] ++ g) = 2 * 3 ^ shortcutOnes g + 4 * shortcutWordDrift g := by
  simp only [List.cons_append, List.nil_append, shortcutWordDrift]
  ring

private theorem shortcutWordDrift_adjSwap_dist {x0 x1 x0' x1' : Bool}
    (hadj : IsAdjSwapPair (x0, x1) (x0', x1')) (g : List Bool) :
    natDist (shortcutWordDrift ([x0', x1'] ++ g)) (shortcutWordDrift ([x0, x1] ++ g)) =
      3 ^ shortcutOnes g := by
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    rw [shortcutWordDrift_pair_false_true, shortcutWordDrift_pair_true_false]
    unfold natDist
    have hpos : 1 ≤ 3 ^ shortcutOnes g := Nat.one_le_pow _ 3 (by decide)
    omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    rw [shortcutWordDrift_pair_true_false, shortcutWordDrift_pair_false_true]
    unfold natDist
    have hpos : 1 ≤ 3 ^ shortcutOnes g := Nat.one_le_pow _ 3 (by decide)
    omega

private theorem shortcutWordDrift_pos_of_ones_pos :
    ∀ (z : List Bool), 1 ≤ shortcutOnes z → 1 ≤ shortcutWordDrift z
  | [], hz => by simp [shortcutOnes] at hz
  | false :: bs, hz => by
    simp only [shortcutOnes, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hz
    simp only [shortcutWordDrift]
    have := shortcutWordDrift_pos_of_ones_pos bs hz
    omega
  | true :: bs, _ => by
    simp only [shortcutWordDrift]
    have := Nat.one_le_pow (shortcutOnes bs) 3 (by decide)
    omega

private theorem three_pow_coprime_two_pow_sub_three_pow {S A r : ℕ}
    (hA : 1 ≤ A) (hlt : 3 ^ A < 2 ^ S) :
    Nat.Coprime (2 ^ S - 3 ^ A) (3 ^ r) := by
  have hS : 1 ≤ S := by
    rcases Nat.eq_zero_or_pos S with rfl | hS
    · have : 3 ^ 1 ≤ 3 ^ A := Nat.pow_le_pow_right (by decide) hA
      rw [pow_zero] at hlt
      omega
    · exact hS
  have hcop3 : Nat.Coprime (2 ^ S - 3 ^ A) 3 := by
    rw [Nat.coprime_comm]
    refine (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).2 ?_
    intro hdvd
    have h3dvd : 3 ∣ 3 ^ A := dvd_pow_self 3 (by omega)
    have h2dvd : 3 ∣ 2 ^ S := by
      have : 2 ^ S = (2 ^ S - 3 ^ A) + 3 ^ A := (Nat.sub_add_cancel hlt.le).symm
      rw [this]
      exact dvd_add hdvd h3dvd
    have h2n3 : ¬ (3 ∣ 2) := by decide
    exact h2n3 ((by decide : Nat.Prime 3).dvd_of_dvd_pow h2dvd)
  exact hcop3.pow_right r

private theorem cycle_two_one_trivial (y : ℕ) (_hy : 1 ≤ y) (hcyc : iterShortcut 2 y = y)
    (hones : shortcutOnes (parityVec 2 y) = 1) : y = 1 ∨ y = 2 := by
  have hdio := parityVec_shortcut_diophantine 2 y
  rw [hcyc, hones, pow_one] at hdio
  rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1
  · have hs : shortcutStep y = y / 2 := by unfold shortcutStep; simp [hy0]
    have hy1' : (y / 2) % 2 = 1 := by
      by_contra hne
      have hev : (y / 2) % 2 = 0 := by omega
      have hpv : parityVec 2 y = [false, false] := by
        simp [parityVec, hs, hy0, hev]
      rw [hpv] at hones
      simp [shortcutOnes] at hones
    have hpv : parityVec 2 y = [false, true] := by
      simp [parityVec, hs, hy0, hy1']
    rw [hpv] at hdio
    simp [shortcutWordDrift, shortcutOnes] at hdio
    right; omega
  · have hs : shortcutStep y = (3 * y + 1) / 2 := by unfold shortcutStep; simp [hy1]
    have hy1' : ((3 * y + 1) / 2) % 2 = 0 := by
      by_contra hne
      have hodd : ((3 * y + 1) / 2) % 2 = 1 := by omega
      have hpv : parityVec 2 y = [true, true] := by
        simp [parityVec, hs, hy1, hodd]
      rw [hpv] at hones
      simp [shortcutOnes] at hones
    have hpv : parityVec 2 y = [true, false] := by
      simp [parityVec, hs, hy1, hy1']
    rw [hpv] at hdio
    simp [shortcutWordDrift, shortcutOnes] at hdio
    left; omega

/-- **Unconditional All-`S` `1`-Swap Exclusion (`no_nontrivial_one_swap_cycles`):**
Every `S`-periodic positive shortcut cycle (`S ≥ 1`, `x ≥ 1`) whose parity word admits a
single circular adjacent transposition `10 ↔ 01` to a cyclic shift must lie in `{1, 2}`. -/
theorem no_nontrivial_one_swap_cycles (S x r : ℕ)
    (hS : 1 ≤ S) (hx : 1 ≤ x) (hcyc : CollatzLean.iterShortcut S x = x)
    (hswap : CollatzLean.CircularKSwapBlocks 1 (CollatzLean.parityVec S x)
      (CollatzLean.rotateWordLeft r (CollatzLean.parityVec S x))) :
    x = 1 ∨ x = 2 := by
  rcases hswap with ⟨rot, bs, hbs_len, hbs_valid, hrot_w, hrot_w'⟩
  rcases bs with _ | ⟨b, bs_tail⟩
  · simp at hbs_len
  · have hnil : bs_tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hbs_len; omega)
    subst hnil
    have hb_valid : IsAdjSwapPair b.p b.p' := hbs_valid b (by simp)
    have hu_eq : blocksWordW [b] = [b.p.1, b.p.2] ++ b.gap := by
      simp [blocksWordW, blockWordW]
    have hu'_eq : blocksWordW' [b] = [b.p'.1, b.p'.2] ++ b.gap := by
      simp [blocksWordW', blockWordW']
    have hcyc_rot : iterShortcut S (iterShortcut rot x) = iterShortcut rot x := by
      rw [← iterShortcut_add rot S x, Nat.add_comm rot S, iterShortcut_add S rot x, hcyc]
    have hcyc_r : iterShortcut S (iterShortcut r x) = iterShortcut r x := by
      rw [← iterShortcut_add r S x, Nat.add_comm r S, iterShortcut_add S r x, hcyc]
    have hcyc_rot_r :
        iterShortcut S (iterShortcut rot (iterShortcut r x)) = iterShortcut rot (iterShortcut r x) := by
      rw [← iterShortcut_add rot S (iterShortcut r x), Nat.add_comm rot S,
        iterShortcut_add S rot (iterShortcut r x), hcyc_r]
    have hpv_u : parityVec S (iterShortcut rot x) = [b.p.1, b.p.2] ++ b.gap := by
      rw [parityVec_cycle_rotate rot hcyc, hrot_w, hu_eq]
    have hpv_r : parityVec S (iterShortcut r x) = rotateWordLeft r (parityVec S x) :=
      parityVec_cycle_rotate r hcyc
    have hpv_u' : parityVec S (iterShortcut rot (iterShortcut r x)) = [b.p'.1, b.p'.2] ++ b.gap := by
      rw [parityVec_cycle_rotate rot hcyc_r, hpv_r, hrot_w', hu'_eq]
    have hlen_u : ([b.p.1, b.p.2] ++ b.gap).length = S := by
      rw [← hpv_u, parityVec_length]
    have h_pair_ones : (if b.p.1 then 1 else 0) + (if b.p.2 then 1 else 0) = 1 ∧
        (if b.p'.1 then 1 else 0) + (if b.p'.2 then 1 else 0) = 1 := by
      rcases hb_valid with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        cases h0 : b.p.1 <;> cases h1' : b.p.2 <;>
        cases h0' : b.p'.1 <;> cases h1'' : b.p'.2 <;>
        simp_all
    have hones_u : shortcutOnes (parityVec S (iterShortcut rot x)) = 1 + shortcutOnes b.gap := by
      rw [hpv_u]
      simp only [shortcutOnes_append, shortcutOnes]
      omega
    have hones_u' : shortcutOnes (parityVec S (iterShortcut rot (iterShortcut r x))) =
        shortcutOnes (parityVec S (iterShortcut rot x)) := by
      rw [hpv_u', hpv_u]
      simp only [shortcutOnes_append, shortcutOnes]
      omega
    set A := shortcutOnes (parityVec S (iterShortcut rot x))
    have hA_pos : 1 ≤ A := by dsimp [A]; omega
    have hx_rot_pos : 1 ≤ iterShortcut rot x := iterShortcut_pos rot x hx
    have hx_rotr_pos : 1 ≤ iterShortcut rot (iterShortcut r x) :=
      iterShortcut_pos rot _ (iterShortcut_pos r x hx)
    have hC_pos : 1 ≤ shortcutWordDrift (parityVec S (iterShortcut rot x)) :=
      shortcutWordDrift_pos_of_ones_pos _ hA_pos
    have hdio_u := parityVec_shortcut_diophantine S (iterShortcut rot x)
    rw [hcyc_rot] at hdio_u
    have hdio_u' := parityVec_shortcut_diophantine S (iterShortcut rot (iterShortcut r x))
    rw [hcyc_rot_r, hones_u'] at hdio_u'
    have hpow_lt : 3 ^ A < 2 ^ S := by
      have hmul : 3 ^ A * iterShortcut rot x < 2 ^ S * iterShortcut rot x := by
        dsimp [A]
        omega
      exact (Nat.mul_lt_mul_right hx_rot_pos).mp hmul
    have hDu : (2 ^ S - 3 ^ A) * iterShortcut rot x =
        shortcutWordDrift (parityVec S (iterShortcut rot x)) := by
      rw [Nat.sub_mul]
      dsimp [A] at hdio_u ⊢
      have hle : 3 ^ A * iterShortcut rot x ≤ 2 ^ S * iterShortcut rot x :=
        Nat.mul_le_mul_right _ hpow_lt.le
      omega
    have hDu' : (2 ^ S - 3 ^ A) * iterShortcut rot (iterShortcut r x) =
        shortcutWordDrift (parityVec S (iterShortcut rot (iterShortcut r x))) := by
      rw [Nat.sub_mul]
      dsimp [A] at hdio_u' ⊢
      have hle : 3 ^ A * iterShortcut rot (iterShortcut r x) ≤
          2 ^ S * iterShortcut rot (iterShortcut r x) :=
        Nat.mul_le_mul_right _ hpow_lt.le
      omega
    have hdvd_dist : (2 ^ S - 3 ^ A) ∣
        natDist (shortcutWordDrift (parityVec S (iterShortcut rot (iterShortcut r x))))
          (shortcutWordDrift (parityVec S (iterShortcut rot x))) := by
      refine ⟨natDist (iterShortcut rot (iterShortcut r x)) (iterShortcut rot x), ?_⟩
      rw [← hDu, ← hDu']
      unfold natDist
      rw [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib, ← Nat.mul_add]
    rw [hpv_u', hpv_u, shortcutWordDrift_adjSwap_dist hb_valid b.gap] at hdvd_dist
    have hcop := three_pow_coprime_two_pow_sub_three_pow hA_pos hpow_lt (r := shortcutOnes b.gap)
    have hD_dvd1 : (2 ^ S - 3 ^ A) ∣ 1 := hcop.dvd_of_dvd_mul_right (by simpa using hdvd_dist)
    have hD_eq1 : 2 ^ S - 3 ^ A = 1 := Nat.eq_one_of_dvd_one hD_dvd1
    obtain ⟨hA1, hS2⟩ := CollatzLean.two_pow_sub_three_pow_eq_one hA_pos hpow_lt hD_eq1
    subst hS2
    have hgap0 : b.gap = [] := List.length_eq_zero_iff.mp (by
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen_u; omega)
    have hy_ones : shortcutOnes (parityVec 2 (iterShortcut rot x)) = 1 := by simpa [A] using hA1
    have hy_12 : iterShortcut rot x = 1 ∨ iterShortcut rot x = 2 :=
      cycle_two_one_trivial (iterShortcut rot x) hx_rot_pos hcyc_rot hy_ones
    have hx_eq : iterShortcut 2 x = x := hcyc
    have h1_or_2 : ∀ k, iterShortcut k (iterShortcut rot x) = 1 ∨
        iterShortcut k (iterShortcut rot x) = 2 := by
      intro k
      induction k with
      | zero => exact hy_12
      | succ k ih =>
        rw [iterShortcut_add k 1]
        rcases ih with h1 | h2
        · rw [h1]; right; decide
        · rw [h2]; left; decide
    have hmul2 : ∀ m, iterShortcut (2 * m) x = x := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, iterShortcut_add, ihm, hx_eq]
    have hx_back : iterShortcut (2 * rot - rot) (iterShortcut rot x) = x := by
      rw [← iterShortcut_add, show rot + (2 * rot - rot) = 2 * rot by omega]
      exact hmul2 rot
    have hfin := h1_or_2 (2 * rot - rot)
    rwa [hx_back] at hfin

/-- **Foil separation (`3n - 1` at `5`):** the `5`-periodic `3n - 1` cycle word
`[true, false, true, true, false]` admits a circular `1`-swap cyclic shift (`r = 2`), showing
why `+1`-sign-sensitive Diophantine exclusion (`D ∣ C`, `3^A < 2^S`) is essential for
`no_nontrivial_one_swap_cycles`. -/
theorem minus_cycle5_has_circular_one_swap :
    let w : List Bool := [true, false, true, true, false]
    CircularKSwapBlocks 1 w (rotateWordLeft 2 w) := by
  intro w
  refine ⟨1, [⟨(false, true), (true, false), [true, false, true]⟩], rfl, ?_, ?_, ?_⟩
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact Or.inr ⟨rfl, rfl⟩
  · decide
  · decide

/-- **Tight (`15 · 10^55`, `κ = 14`) Quasi-Balanced `k`-Swap Exclusion:**
strengthens `CollatzAnalytic.no_nontrivial_quasi_balanced_k_swap_cycles` (`11801^28`, `S^85`) to
the tight cutoff `tightKSwapCutoff k D₀ = 20 * k * (k + D₀ + 31)`. -/
theorem no_nontrivial_quasi_balanced_k_swap_cycles_tight (S x r k D₀ : ℕ)
    (hS : 1 ≤ S) (hx : 1 ≤ x) (hk : 1 ≤ k)
    (hcyc : CollatzLean.iterShortcut S x = x)
    (hdisc : CollatzLean.HasWordDiscrepancy D₀ (CollatzLean.parityVec S x))
    (hswap : CollatzLean.CircularKSwapBlocks k (CollatzLean.parityVec S x)
      (CollatzLean.rotateWordLeft r (CollatzLean.parityVec S x)))
    (hcut : CollatzAnalytic.TightConstantCompanions.tightKSwapCutoff k D₀ ≤ S) :
    x = 1 ∨ x = 2 := by
  by_contra hnontriv
  obtain ⟨_, hbound, _⟩ := TightConstantCompanions.quasi_balanced_k_swap_cycle_exp_bound_tight
    S x r k D₀ hS hx hk hcyc hnontriv hdisc hswap
  unfold tightKSwapCutoff at hcut
  set m := S / k
  set q := m / 20
  have hm_ge : 20 * (k + D₀ + 31) ≤ m := by
    dsimp [m]
    exact (Nat.le_div_iff_mul_le hk).mpr (by linarith)
  have hq_ge : k + D₀ + 31 ≤ q := by
    dsimp [q]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 20)).mpr (by linarith [hm_ge])
  have hS_le_20k : S ≤ 20 * k * (q + 1) := by
    have h1 : S < k * (m + 1) := by
      dsimp [m]
      have := Nat.lt_div_mul_add (a := S) (b := k) hk
      linarith
    have h2 : m < 20 * (q + 1) := by omega
    nlinarith
  have hS_le_pow : S ≤ 2 ^ q :=
    le_trans hS_le_20k (mul20k_succ_le_two_pow hk (by omega : k + 10 ≤ q))
  have hS14 : S ^ 14 ≤ 2 ^ (14 * q) := by
    calc S ^ 14 ≤ (2 ^ q) ^ 14 := Nat.pow_le_pow_left hS_le_pow 14
      _ = 2 ^ (14 * q) := by rw [← pow_mul, mul_comm]
  have hk_lt : k < 2 ^ k := QuasiBalancedRhinGap.lt_two_pow_self k
  have h3_D0 : 3 ^ D₀ ≤ 2 ^ (2 * D₀) := by
    calc 3 ^ D₀ ≤ 4 ^ D₀ := Nat.pow_le_pow_left (by norm_num) D₀
      _ = (2 ^ 2) ^ D₀ := by norm_num
      _ = 2 ^ (2 * D₀) := by rw [← pow_mul]
  have h_pref_lt : k * 3 ^ D₀ < 2 ^ (k + 2 * D₀) := by
    calc k * 3 ^ D₀ ≤ k * 2 ^ (2 * D₀) := Nat.mul_le_mul_left k h3_D0
      _ < 2 ^ k * 2 ^ (2 * D₀) := Nat.mul_lt_mul_of_pos_right hk_lt (by positivity)
      _ = 2 ^ (k + 2 * D₀) := by rw [← pow_add]
  have hK_le : (15 * 10 ^ 55 : ℕ) ≤ 2 ^ 187 := by norm_num
  have hKS1 : 15 * 10 ^ 55 * S ^ 14 + 1 ≤ 2 ^ (14 * q + 188) := by
    have hKS : 15 * 10 ^ 55 * S ^ 14 ≤ 2 ^ (14 * q + 187) := by
      calc 15 * 10 ^ 55 * S ^ 14 ≤ 2 ^ 187 * 2 ^ (14 * q) := Nat.mul_le_mul hK_le hS14
        _ = 2 ^ (187 + 14 * q) := (pow_add 2 187 (14 * q)).symm
        _ = 2 ^ (14 * q + 187) := congrArg (2 ^ ·) (Nat.add_comm _ _)
    have h1 : 1 ≤ 2 ^ (14 * q + 187) := Nat.one_le_pow _ _ (by decide)
    calc 15 * 10 ^ 55 * S ^ 14 + 1
        ≤ 2 ^ (14 * q + 187) + 2 ^ (14 * q + 187) := Nat.add_le_add hKS h1
      _ = 2 ^ (14 * q + 187) * 2 := (Nat.mul_two _).symm
      _ = 2 ^ (14 * q + 188) := (pow_succ 2 _).symm
  have h_exp_le : (k + 2 * D₀) + (14 * q + 188) ≤ (S + k - 1) / k := by
    have hm_le_ceil : m ≤ (S + k - 1) / k := Nat.div_le_div_right (by omega)
    have hq_mul : 20 * q ≤ m := by omega
    have h6q : k + 2 * D₀ + 188 ≤ 6 * q := by omega
    omega
  have h_strict : k * 3 ^ D₀ * (15 * 10 ^ 55 * S ^ 14 + 1) < 2 ^ ((S + k - 1) / k) := by
    calc k * 3 ^ D₀ * (15 * 10 ^ 55 * S ^ 14 + 1)
        ≤ k * 3 ^ D₀ * 2 ^ (14 * q + 188) := Nat.mul_le_mul_left _ hKS1
      _ < 2 ^ (k + 2 * D₀) * 2 ^ (14 * q + 188) :=
          Nat.mul_lt_mul_of_pos_right h_pref_lt (by positivity)
      _ = 2 ^ ((k + 2 * D₀) + (14 * q + 188)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ ((S + k - 1) / k) := Nat.pow_le_pow_right (by decide) h_exp_le
  exact absurd hbound (Nat.not_le.mpr h_strict)

/-- Non-vacuity above `2^27`: the `κ = 14` tight cutoff for `k = 2, D₀ = 1` is `1360 < 23603`,
and `1360 ≤ 2^28 + 1` satisfies the threshold far above `2^27`. -/
example : tightKSwapCutoff 2 1 = 1360 ∧ 1360 < 23603 ∧ 2 ^ 27 < 2 ^ 28 + 1 ∧
    tightKSwapCutoff 2 1 ≤ 2 ^ 28 + 1 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

end CollatzAnalytic.OneSwapAndTightCycleLaws

#print axioms CollatzAnalytic.OneSwapAndTightCycleLaws.no_nontrivial_one_swap_cycles
#print axioms CollatzAnalytic.OneSwapAndTightCycleLaws.minus_cycle5_has_circular_one_swap
#print axioms CollatzAnalytic.OneSwapAndTightCycleLaws.no_nontrivial_quasi_balanced_k_swap_cycles_tight
