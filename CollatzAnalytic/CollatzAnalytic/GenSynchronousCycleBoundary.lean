/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.MultiBlockSynchronousClosure
import CollatzAnalytic.AffineCycleSharpness

/-!
# Exact `(2, b, c)` Synchronous Subshift Cycle Boundary & `5x + 1` `Δ = 2` Ray Isolation

Sharpens `MultiBlockSynchronousClosure` (`gen_two_b_adjacent_swap_synchronous_nonconst_no_cycle`
at `c = 1`) to **exact coprimality boundaries** across arbitrary `c ≥ 1` and adjacent-swap binary
subshifts `{B₀, B₁}^N`:

1. **General `(2, b, c)` Synchronous Non-Constant Exclusion (`gen_two_b_c_synchronous_nonconst_exclusion`):**
   Setting `d = 2^P - b^Q`, `G_N = genGeom2b b P Q N`, and `c' = c / Nat.gcd c d`, whenever
   `Nat.Coprime c' G_N`, all `2^N - 2` non-constant selectors `s` fail `(2^|w| - b^|w|₁) ∣ c * C_{2,b}(w)`
   and admit zero periodic `IsGenAffineStep 2 b c` trajectories.
2. **Exact Resonance Dichotomy (`gen_two_b_resonance_synchronous_dichotomy`):**
   When `c = 2^P - b^Q` (`c' = 1`), for every `N ≥ 1`, **both** constant selectors `0^N` and `1^N`
   generate genuine positive periodic `T_{2,b,c}` cycles while **all** `2^N - 2` non-constant
   selectors fail (`2^N ↦ {0^N, 1^N}`).
3. **Coprimality Sharpness Counterexample (`three_x_plus_seven_nonconstant_synchronous_cycle`):**
   When `Nat.gcd c' G_N > 1`, non-constant selectors CAN cycle: for `b = 3, B₀ = 10, B₁ = 01`
   (`d = 1, G_2 = 7`), setting `c = 7` allows the non-constant selector `s = [0, 1]` (`1001`) to
   realize the genuine positive `4`-periodic `3x + 7` cycle `[11, 20, 10, 5]`.
4. **`5x + 1` `Δ = 2` Subshift Isolation (`five_x_plus_one_delta2_subshift_isolation`):**
   On `{B₀ = 1100100 (x₀ = 17), B₁ = 1101000}^N` under `5x + 1`, for every `N ≥ 1`, **only**
   the single constant ray `0^N` realizes a positive periodic orbit (`17`), while all `2^N - 1`
   other selectors fail divisibility.
-/

namespace CollatzAnalytic.GenSynchronousCycleBoundary

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AffineSternBrocotCocycle
open CollatzAnalytic.MultiBlockSynchronousClosure
open CollatzAnalytic.AffineCycleSharpness

private theorem genSelPoly2b_replicate_false (b P Q N : ℕ) :
    genSelPoly2b b P Q (List.replicate N false) = 0 := by
  induction N with
  | zero => simp [genSelPoly2b]
  | succ N ih => simp [List.replicate_succ, genSelPoly2b, ih]

private theorem genSelPoly2b_replicate_true (b P Q N : ℕ) :
    genSelPoly2b b P Q (List.replicate N true) = genGeom2b b P Q N := by
  induction N with
  | zero => simp [genSelPoly2b, genGeom2b]
  | succ N ih => simp [List.replicate_succ, genSelPoly2b, genGeom2b, ih]

/-! ## 1. Exact Coprimality Threshold & Resonance Dichotomy on `{B₀, B₁}^N` -/

/-- **General `(2, b, c)` Non-Constant Synchronous Subshift Exclusion:**
for any odd `b ≥ 1`, positive `c ≥ 1`, adjacent-swap pair `B₀ = u ++ [true, false] ++ v`,
`B₁ = u ++ [false, true] ++ v` (`b^Q < 2^P`), let `d = 2^P - b^Q` and `c' = c / Nat.gcd c d`.
Whenever `Nat.Coprime c' (genGeom2b b P Q s.length)` and `s` is non-constant (`true ∈ s ∧ false ∈ s`),
`(2^|w| - b^|w|₁) ∤ c * C_{2,b}(w)` and `w` admits no `|w|`-periodic `IsGenAffineStep 2 b c` orbit. -/
theorem gen_two_b_c_synchronous_nonconst_exclusion
    (b c : ℕ) (hb_odd : Odd b) (hb1 : 1 ≤ b) (_hc_pos : 1 ≤ c) (u v : List Bool)
    (B₀ B₁ : List Bool)
    (hB₀ : B₀ = u ++ [true, false] ++ v)
    (hB₁ : B₁ = u ++ [false, true] ++ v)
    (hlt : b ^ shortcutOnes B₀ < 2 ^ B₀.length)
    (s : List Bool) (ht : true ∈ s) (hf : false ∈ s)
    (hcop_c' : Nat.Coprime (c / Nat.gcd c (2 ^ B₀.length - b ^ shortcutOnes B₀))
      (genGeom2b b B₀.length (shortcutOnes B₀) s.length)) :
    let w := genBlocksWord B₀ B₁ s
    ¬ (((2 : ℤ) ^ w.length - (b : ℤ) ^ shortcutOnes w) ∣
        (c : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) w) ∧
    ∀ x : ℕ → ℤ,
      (∀ k, x (k + w.length) = x k) →
      (∀ k, IsGenAffineStep 2 b (c : ℤ) (wordAt w (k % w.length)) (x k) (x (k + 1))) →
      False := by
  intro w
  set P := B₀.length
  set Q := shortcutOnes B₀
  set d := 2 ^ P - b ^ Q
  set G := genGeom2b b P Q s.length
  set g := Nat.gcd c d
  set c' := c / g
  set d' := d / g
  have hd_pos : 1 ≤ d := by omega
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right c hd_pos
  have hc_eq : c = g * c' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left c d)).symm
  have hd_decomp : d = g * d' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right c d)).symm
  have hB₁_len : B₁.length = P := by
    dsimp [P]; rw [hB₀, hB₁]; simp [List.length_append]
  have hB₁_ones : shortcutOnes B₁ = Q := by
    dsimp [Q]; rw [hB₀, hB₁]; simp [shortcutOnes_append, shortcutOnes]
  have hQ_pos : 1 ≤ Q := by
    dsimp [Q]; rw [hB₀]; simp [shortcutOnes_append, shortcutOnes]; omega
  have hswap : genHornerDrift (2 : ℤ) (b : ℤ) B₁ - genHornerDrift (2 : ℤ) (b : ℤ) B₀ =
      (2 : ℤ) ^ u.length * (b : ℤ) ^ shortcutOnes v := by
    rw [hB₀, hB₁]
    simpa using genHornerDrift_adjacent_swap (2 : ℤ) (b : ℤ) u v
  have hdrift := genHornerDrift_genBlocksWord_two_b b P Q B₀ B₁ rfl hB₁_len rfl hB₁_ones s
  rw [hswap] at hdrift
  have hw_len : w.length = P * s.length := genBlocksWord_length P B₀ B₁ rfl hB₁_len s
  have hw_ones : shortcutOnes w = Q * s.length :=
    genBlocksWord_shortcutOnes Q B₀ B₁ rfl hB₁_ones s
  have hd_eq : (2 : ℤ) ^ w.length - (b : ℤ) ^ shortcutOnes w =
      ((g : ℤ) * (d' : ℤ)) * (G : ℤ) := by
    rw [hw_len, hw_ones]
    have hmulN := dPQ_mul_genGeom2b b P Q s.length hlt.le
    have hleN : b ^ (Q * s.length) ≤ 2 ^ (P * s.length) := by
      rw [Nat.pow_mul, Nat.pow_mul]
      exact Nat.pow_le_pow_left hlt.le s.length
    have hmulZ : ((d : ℕ) : ℤ) * (G : ℤ) =
        ((2 ^ (P * s.length) - b ^ (Q * s.length) : ℕ) : ℤ) := by
      exact_mod_cast hmulN
    rw [Nat.cast_sub hleN] at hmulZ
    push_cast at hmulZ
    have hgdZ : (d : ℤ) = (g : ℤ) * (d' : ℤ) := by exact_mod_cast hd_decomp
    rw [← hgdZ]
    exact hmulZ.symm
  have hnd : ¬ (((2 : ℤ) ^ w.length - (b : ℤ) ^ shortcutOnes w) ∣
      (c : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) w) := by
    rintro ⟨q, hq⟩
    rw [hd_eq, hc_eq] at hq
    have hcancel_g : (d' : ℤ) * (G : ℤ) * q =
        (c' : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) w := by
      have hg_ne : (g : ℤ) ≠ 0 := by omega
      apply mul_left_cancel₀ hg_ne
      calc (g : ℤ) * ((d' : ℤ) * (G : ℤ) * q)
          = ((g : ℤ) * (d' : ℤ)) * (G : ℤ) * q := by ring
        _ = ((g * c' : ℕ) : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) w := hq.symm
        _ = (g : ℤ) * ((c' : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) w) := by push_cast; ring
    have hdvd_G : (G : ℤ) ∣ (c' : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) w :=
      ⟨(d' : ℤ) * q, by linarith⟩
    change (G : ℤ) ∣ (c' : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) (genBlocksWord B₀ B₁ s) at hdvd_G
    rw [hdrift] at hdvd_G
    have hdvd_rem : (G : ℤ) ∣
        ((c' : ℤ) * ((2 : ℤ) ^ u.length * (b : ℤ) ^ shortcutOnes v)) *
          (genSelPoly2b b P Q s : ℤ) := by
      rcases hdvd_G with ⟨t, ht'⟩
      refine ⟨t - (c' : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) B₀, ?_⟩
      linarith
    have hdvd_N : G ∣ (c' * (2 ^ u.length * b ^ shortcutOnes v)) * genSelPoly2b b P Q s := by
      exact Int.natCast_dvd_natCast.mp (by simpa using hdvd_rem)
    have hs_pos : 1 ≤ s.length := by
      cases s with
      | nil => simp at ht
      | cons _ _ => simp
    have hcop_pow : Nat.Coprime G (2 ^ u.length * b ^ shortcutOnes v) :=
      genGeom2b_coprime_two_b_pow (e := u.length) (f := shortcutOnes v) hb_odd hQ_pos hlt hs_pos
    have hcop_prod : Nat.Coprime G (c' * (2 ^ u.length * b ^ shortcutOnes v)) :=
      hcop_c'.symm.mul_right hcop_pow
    have hdvd_sel : G ∣ genSelPoly2b b P Q s := hcop_prod.dvd_of_dvd_mul_left hdvd_N
    have hsel_pos : 0 < genSelPoly2b b P Q s := genSelPoly2b_pos_of_true_mem b P Q hb1 s ht
    have hsel_lt : genSelPoly2b b P Q s < G :=
      genSelPoly2b_lt_genGeom2b_of_false_mem b P Q hb1 s hf
    have hge := Nat.le_of_dvd hsel_pos hdvd_sel
    omega
  refine ⟨hnd, ?_⟩
  intro x hx_per hstep
  have hcyc := periodic_genAffineStep_cycle_eq (a := 2) (b := b) (c := (c : ℤ)) w x hx_per hstep 0
  simp only [rotateWordLeft] at hcyc
  exact hnd ⟨x 0, hcyc.symm⟩

/-- **Exact Resonance Dichotomy (`c = 2^P - b^Q`):**
at exact denominator resonance `c = 2^|B₀| - b^|B₀|₁`, for **every** `N ≥ 1`, **both** constant
selectors (`0^N` and `1^N`) admit genuine positive `(|B₀| * N)`-periodic `IsGenAffineStep 2 b c`
trajectories, whereas **all** `2^N - 2` non-constant selectors fail divisibility and admit zero
periodic integer trajectories. -/
theorem gen_two_b_resonance_synchronous_dichotomy
    (b : ℕ) (hb_odd : Odd b) (hb1 : 1 ≤ b) (u v : List Bool) (B₀ B₁ : List Bool)
    (hB₀ : B₀ = u ++ [true, false] ++ v)
    (hB₁ : B₁ = u ++ [false, true] ++ v)
    (hlt : b ^ shortcutOnes B₀ < 2 ^ B₀.length) :
    let P := B₀.length
    let Q := shortcutOnes B₀
    let c := 2 ^ P - b ^ Q
    (∀ N ≥ 1,
      let w₀ := genBlocksWord B₀ B₁ (List.replicate N false)
      ∃ x : ℕ → ℕ, (∀ k, 1 ≤ x k) ∧ (∀ k, x (k + w₀.length) = x k) ∧
        (∀ k, IsGenAffineStep 2 b (c : ℤ) (wordAt w₀ (k % w₀.length)) (x k : ℤ) (x (k + 1) : ℤ))) ∧
    (∀ N ≥ 1,
      let w₁ := genBlocksWord B₀ B₁ (List.replicate N true)
      ∃ x : ℕ → ℕ, (∀ k, 1 ≤ x k) ∧ (∀ k, x (k + w₁.length) = x k) ∧
        (∀ k, IsGenAffineStep 2 b (c : ℤ) (wordAt w₁ (k % w₁.length)) (x k : ℤ) (x (k + 1) : ℤ))) ∧
    (∀ s : List Bool, true ∈ s → false ∈ s →
      let w := genBlocksWord B₀ B₁ s
      ¬ (((2 : ℤ) ^ w.length - (b : ℤ) ^ shortcutOnes w) ∣
          (c : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) w) ∧
      ∀ x : ℕ → ℤ,
        (∀ k, x (k + w.length) = x k) →
        (∀ k, IsGenAffineStep 2 b (c : ℤ) (wordAt w (k % w.length)) (x k) (x (k + 1))) →
        False) := by
  intro P Q c
  have hB₁_len : B₁.length = P := by dsimp [P]; rw [hB₀, hB₁]; simp [List.length_append]
  have hB₁_ones : shortcutOnes B₁ = Q := by
    dsimp [Q]; rw [hB₀, hB₁]; simp [shortcutOnes_append, shortcutOnes]
  have hP_pos : 1 ≤ P := by dsimp [P]; rw [hB₀]; simp [List.length_append]; omega
  have hQ_pos : 1 ≤ Q := by dsimp [Q]; rw [hB₀]; simp [shortcutOnes_append, shortcutOnes]; omega
  have hc_pos : 1 ≤ c := Nat.sub_pos_of_lt hlt
  refine ⟨?_, ?_, ?_⟩
  · intro N hN w₀
    have hw₀_len : w₀.length = P * N := by
      simpa using genBlocksWord_length P B₀ B₁ rfl hB₁_len (List.replicate N false)
    have hw₀_ones : shortcutOnes w₀ = Q * N := by
      simpa using genBlocksWord_shortcutOnes Q B₀ B₁ rfl hB₁_ones (List.replicate N false)
    have hltN : b ^ shortcutOnes w₀ < 2 ^ w₀.length := by
      rw [hw₀_len, hw₀_ones, Nat.pow_mul, Nat.pow_mul]
      exact Nat.pow_lt_pow_left hlt (by omega)
    have hdrift0 := genHornerDrift_genBlocksWord_two_b b P Q B₀ B₁ rfl hB₁_len rfl hB₁_ones
      (List.replicate N false)
    rw [List.length_replicate, genSelPoly2b_replicate_false] at hdrift0
    change genHornerDrift (2 : ℤ) (b : ℤ) w₀ =
        genHornerDrift (2 : ℤ) (b : ℤ) B₀ * (genGeom2b b P Q N : ℤ) + _ at hdrift0
    have hd_eq : (2 : ℤ) ^ w₀.length - (b : ℤ) ^ shortcutOnes w₀ =
        (c : ℤ) * (genGeom2b b P Q N : ℤ) := by
      rw [hw₀_len, hw₀_ones]
      have hmulZ : ((c : ℕ) : ℤ) * (genGeom2b b P Q N : ℤ) =
          ((2 ^ (P * N) - b ^ (Q * N) : ℕ) : ℤ) := by
        exact_mod_cast dPQ_mul_genGeom2b b P Q N hlt.le
      have hleN : b ^ (Q * N) ≤ 2 ^ (P * N) := by
        rw [Nat.pow_mul, Nat.pow_mul]
        exact Nat.pow_le_pow_left hlt.le N
      rw [Nat.cast_sub hleN] at hmulZ
      push_cast at hmulZ
      exact hmulZ.symm
    have hdiv0 : ((2 : ℤ) ^ w₀.length - (b : ℤ) ^ shortcutOnes w₀) ∣
        (c : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) w₀ := by
      rw [hd_eq, hdrift0]
      refine ⟨genHornerDrift (2 : ℤ) (b : ℤ) B₀, ?_⟩
      simp only [Nat.cast_zero, mul_zero, add_zero]
      ring
    exact exists_pos_periodic_genAffineStep_of_den_dvd b c hb_odd hb1 hc_pos w₀
      (by rw [hw₀_len]; exact Nat.mul_pos hP_pos hN)
      (by rw [hw₀_ones]; exact Nat.mul_pos hQ_pos hN)
      hltN hdiv0
  · intro N hN w₁
    have hw₁_len : w₁.length = P * N := by
      simpa using genBlocksWord_length P B₀ B₁ rfl hB₁_len (List.replicate N true)
    have hw₁_ones : shortcutOnes w₁ = Q * N := by
      simpa using genBlocksWord_shortcutOnes Q B₀ B₁ rfl hB₁_ones (List.replicate N true)
    have hltN : b ^ shortcutOnes w₁ < 2 ^ w₁.length := by
      rw [hw₁_len, hw₁_ones, Nat.pow_mul, Nat.pow_mul]
      exact Nat.pow_lt_pow_left hlt (by omega)
    have hdrift1 := genHornerDrift_genBlocksWord_two_b b P Q B₀ B₁ rfl hB₁_len rfl hB₁_ones
      (List.replicate N true)
    rw [List.length_replicate, genSelPoly2b_replicate_true] at hdrift1
    change genHornerDrift (2 : ℤ) (b : ℤ) w₁ =
        genHornerDrift (2 : ℤ) (b : ℤ) B₀ * (genGeom2b b P Q N : ℤ) + _ at hdrift1
    have hd_eq : (2 : ℤ) ^ w₁.length - (b : ℤ) ^ shortcutOnes w₁ =
        (c : ℤ) * (genGeom2b b P Q N : ℤ) := by
      rw [hw₁_len, hw₁_ones]
      have hmulZ : ((c : ℕ) : ℤ) * (genGeom2b b P Q N : ℤ) =
          ((2 ^ (P * N) - b ^ (Q * N) : ℕ) : ℤ) := by
        exact_mod_cast dPQ_mul_genGeom2b b P Q N hlt.le
      have hleN : b ^ (Q * N) ≤ 2 ^ (P * N) := by
        rw [Nat.pow_mul, Nat.pow_mul]
        exact Nat.pow_le_pow_left hlt.le N
      rw [Nat.cast_sub hleN] at hmulZ
      push_cast at hmulZ
      exact hmulZ.symm
    have hdiv1 : ((2 : ℤ) ^ w₁.length - (b : ℤ) ^ shortcutOnes w₁) ∣
        (c : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) w₁ := by
      rw [hd_eq, hdrift1]
      refine ⟨genHornerDrift (2 : ℤ) (b : ℤ) B₁, ?_⟩
      ring
    exact exists_pos_periodic_genAffineStep_of_den_dvd b c hb_odd hb1 hc_pos w₁
      (by rw [hw₁_len]; exact Nat.mul_pos hP_pos hN)
      (by rw [hw₁_ones]; exact Nat.mul_pos hQ_pos hN)
      hltN hdiv1
  · intro s ht hf
    have hcop_1 : Nat.Coprime (c / Nat.gcd c (2 ^ P - b ^ Q)) (genGeom2b b P Q s.length) := by
      change Nat.Coprime (c / Nat.gcd c c) _
      rw [Nat.gcd_self, Nat.div_self hc_pos]
      exact Nat.coprime_one_left _
    exact gen_two_b_c_synchronous_nonconst_exclusion b c hb_odd hb1 hc_pos u v B₀ B₁
      hB₀ hB₁ hlt s ht hf hcop_1

/-! ## 2. Coprimality Sharpness Counterexample (`3x + 7` on `1001`) & `5x + 1` `Δ = 2` Isolation -/

private def orbit3xPlus7 (k : ℕ) : ℕ :=
  match k % 4 with
  | 0 => 11
  | 1 => 20
  | 2 => 10
  | _ => 5

/-- **Sharpness Witness at `gcd(c', G₂) = 7 > 1` (`3x + 7` Non-Constant Synchronous Cycle):**
for `b = 3`, `B₀ = 10`, `B₁ = 01`, `d = 2^2 - 3^1 = 1`, `G₂ = 7`, and `c = 7`, the non-constant
selector `s = [false, true]` (`w = 1001`) realizes the genuine positive `4`-periodic `3x + 7` cycle
`[11, 20, 10, 5]`. -/
theorem three_x_plus_seven_nonconstant_synchronous_cycle :
    let B₀ : List Bool := [true, false]
    let B₁ : List Bool := [false, true]
    let s : List Bool := [false, true]
    let w := genBlocksWord B₀ B₁ s
    w = [true, false, false, true] ∧
      true ∈ s ∧ false ∈ s ∧
      genGeom2b 3 B₀.length (shortcutOnes B₀) s.length = 7 ∧
      (∀ k, 5 ≤ orbit3xPlus7 k ∧ orbit3xPlus7 k ≤ 20) ∧
      (∀ k, orbit3xPlus7 (k + w.length) = orbit3xPlus7 k) ∧
      (∀ k, IsGenAffineStep 2 3 7 (wordAt w (k % w.length))
        (orbit3xPlus7 k : ℤ) (orbit3xPlus7 (k + 1) : ℤ)) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro k
    have h4 : k % 4 < 4 := Nat.mod_lt k (by decide)
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h <;>
      simp [orbit3xPlus7, h]
  · intro k
    have hlen4 : (genBlocksWord [true, false] [false, true] [false, true]).length = 4 := rfl
    change orbit3xPlus7 (k + (genBlocksWord [true, false] [false, true] [false, true]).length) =
        orbit3xPlus7 k
    rw [hlen4]
    simp only [orbit3xPlus7, show (k + 4) % 4 = k % 4 by omega]
  · intro k
    have h4 : k % 4 < 4 := Nat.mod_lt k (by decide)
    have hadd : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h <;>
      simp [orbit3xPlus7, genBlocksWord, wordAt, IsGenAffineStep, hadd, h]

/-- **`5x + 1` `Δ = 2` Subshift Isolation on `{1100100, 1101000}^N`:**
pairing the `Δ = 2` cycle block `B₀ = 1100100` (`x₀ = 17`, `C_{2,5}(B₀) = 51`) with its adjacent
swap `B₁ = 1101000` (`C_{2,5}(B₁) = 43`), for **every** `N ≥ 1` and **every** selector `s` of
length `N`:
1. `(2^|w| - 5^|w|₁) ∣ C_{2,5}(w)` and `w` admits a positive `7N`-periodic `IsGenAffineStep 2 5 1`
   orbit **if and only if** `s = List.replicate N false` (`0^N`, the `17` ray);
2. All `2^N - 1` selectors containing at least one `B₁` (`true ∈ s`) fail divisibility and admit
   no `7N`-periodic `IsGenAffineStep 2 5 1` integer orbit. -/
theorem five_x_plus_one_delta2_subshift_isolation :
    let B₀ : List Bool := [true, true, false, false, true, false, false]
    let B₁ : List Bool := [true, true, false, true, false, false, false]
    ∀ N ≥ 1, ∀ s : List Bool, s.length = N →
      let w := genBlocksWord B₀ B₁ s
      (true ∈ s →
        ¬ (((2 : ℤ) ^ w.length - (5 : ℤ) ^ shortcutOnes w) ∣
            genHornerDrift (2 : ℤ) (5 : ℤ) w) ∧
        ∀ x : ℕ → ℤ,
          (∀ k, x (k + w.length) = x k) →
          (∀ k, IsGenAffineStep 2 5 1 (wordAt w (k % w.length)) (x k) (x (k + 1))) →
          False) ∧
      ((∃ x : ℕ → ℕ, (∀ k, 1 ≤ x k) ∧ (∀ k, x (k + 7 * N) = x k) ∧
        (∀ k, IsGenAffineStep 2 5 1 (wordAt w (k % (7 * N))) (x k : ℤ) (x (k + 1) : ℤ))) ↔
        s = List.replicate N false) := by
  intro B₀ B₁ N hN s hs_len w
  have hlen0 : B₀.length = 7 := by decide
  have hlen1 : B₁.length = 7 := by decide
  have hones0 : shortcutOnes B₀ = 3 := by decide
  have hones1 : shortcutOnes B₁ = 3 := by decide
  have hlt : 5 ^ 3 < 2 ^ 7 := by decide
  have hB0_val : genHornerDrift (2 : ℤ) (5 : ℤ) B₀ = 51 := by decide
  have hB1_val : genHornerDrift (2 : ℤ) (5 : ℤ) B₁ = 43 := by decide
  have hw_len : w.length = 7 * N := by
    rw [← hs_len]; exact genBlocksWord_length 7 B₀ B₁ hlen0 hlen1 s
  have hw_ones : shortcutOnes w = 3 * N := by
    rw [← hs_len]; exact genBlocksWord_shortcutOnes 3 B₀ B₁ hones0 hones1 s
  have hltN : 5 ^ (3 * N) < 2 ^ (7 * N) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_lt_pow_left hlt (by omega)
  have htrue_excl : true ∈ s →
      ¬ (((2 : ℤ) ^ w.length - (5 : ℤ) ^ shortcutOnes w) ∣
          genHornerDrift (2 : ℤ) (5 : ℤ) w) ∧
      ∀ x : ℕ → ℤ,
        (∀ k, x (k + w.length) = x k) →
        (∀ k, IsGenAffineStep 2 5 1 (wordAt w (k % w.length)) (x k) (x (k + 1))) →
        False := by
    intro ht
    by_cases hf : false ∈ s
    · have hdrift := genHornerDrift_genBlocksWord_two_b 5 7 3 B₀ B₁ hlen0 hlen1 hones0 hones1 s
      norm_num at hdrift
      rw [hB0_val, hB1_val, hs_len] at hdrift
      have hd_eq : (2 : ℤ) ^ w.length - (5 : ℤ) ^ shortcutOnes w =
          3 * (genGeom2b 5 7 3 N : ℤ) := by
        rw [hw_len, hw_ones]
        have hmulZ : (3 : ℤ) * (genGeom2b 5 7 3 N : ℤ) =
            ((2 ^ (7 * N) - 5 ^ (3 * N) : ℕ) : ℤ) := by
          exact_mod_cast dPQ_mul_genGeom2b 5 7 3 N hlt.le
        have hleN : 5 ^ (3 * N) ≤ 2 ^ (7 * N) := hltN.le
        rw [Nat.cast_sub hleN] at hmulZ
        push_cast at hmulZ
        exact hmulZ.symm
      have hnd : ¬ (((2 : ℤ) ^ w.length - (5 : ℤ) ^ shortcutOnes w) ∣
          genHornerDrift (2 : ℤ) (5 : ℤ) w) := by
        intro hdvd
        rw [hd_eq] at hdvd
        have hdvd_G : (genGeom2b 5 7 3 N : ℤ) ∣ genHornerDrift (2 : ℤ) (5 : ℤ) w :=
          dvd_trans ⟨(3 : ℤ), by ring⟩ hdvd
        change (genGeom2b 5 7 3 N : ℤ) ∣ genHornerDrift (2 : ℤ) (5 : ℤ) (genBlocksWord B₀ B₁ s) at hdvd_G
        rw [hdrift] at hdvd_G
        have hdvd_rem : (genGeom2b 5 7 3 N : ℤ) ∣ (8 : ℤ) * (genSelPoly2b 5 7 3 s : ℤ) := by
          rcases hdvd_G with ⟨q, hq⟩
          refine ⟨51 - q, ?_⟩
          linarith
        have hdvd_N : genGeom2b 5 7 3 N ∣ (2 ^ 3 * 5 ^ 0) * genSelPoly2b 5 7 3 s := by
          simpa using Int.natCast_dvd_natCast.mp hdvd_rem
        have hcop := genGeom2b_coprime_two_b_pow (e := 3) (f := 0) (by decide) (by decide) hlt hN
        have hdvd_sel : genGeom2b 5 7 3 N ∣ genSelPoly2b 5 7 3 s :=
          hcop.dvd_of_dvd_mul_left hdvd_N
        have hsel_pos : 0 < genSelPoly2b 5 7 3 s := genSelPoly2b_pos_of_true_mem 5 7 3 (by decide) s ht
        have hsel_lt : genSelPoly2b 5 7 3 s < genGeom2b 5 7 3 N := by
          simpa [hs_len] using genSelPoly2b_lt_genGeom2b_of_false_mem 5 7 3 (by decide) s hf
        have hge := Nat.le_of_dvd hsel_pos hdvd_sel
        omega
      refine ⟨hnd, ?_⟩
      intro x hx_per hstep
      have hcyc := periodic_genAffineStep_cycle_eq (a := 2) (b := 5) (c := 1) w x hx_per hstep 0
      simp only [rotateWordLeft, one_mul] at hcyc
      exact hnd ⟨x 0, hcyc.symm⟩
    · have hs_true : s = List.replicate N true := by
        apply List.ext_getElem
        · rw [hs_len, List.length_replicate]
        · intro i hi1 _
          rw [List.getElem_replicate]
          have hmem : s[i] ∈ s := List.getElem_mem hi1
          cases hsi : s[i]
          · exfalso; rw [hsi] at hmem; exact hf hmem
          · rfl
      have hdrift := genHornerDrift_genBlocksWord_two_b 5 7 3 B₀ B₁ hlen0 hlen1 hones0 hones1 s
      norm_num at hdrift
      rw [hB0_val, hB1_val, hs_true, List.length_replicate, genSelPoly2b_replicate_true] at hdrift
      have hd_eq : (2 : ℤ) ^ w.length - (5 : ℤ) ^ shortcutOnes w =
          3 * (genGeom2b 5 7 3 N : ℤ) := by
        rw [hw_len, hw_ones]
        have hmulZ : (3 : ℤ) * (genGeom2b 5 7 3 N : ℤ) =
            ((2 ^ (7 * N) - 5 ^ (3 * N) : ℕ) : ℤ) := by
          exact_mod_cast dPQ_mul_genGeom2b 5 7 3 N hlt.le
        have hleN : 5 ^ (3 * N) ≤ 2 ^ (7 * N) := hltN.le
        rw [Nat.cast_sub hleN] at hmulZ
        push_cast at hmulZ
        exact hmulZ.symm
      have hnd : ¬ (((2 : ℤ) ^ w.length - (5 : ℤ) ^ shortcutOnes w) ∣
          genHornerDrift (2 : ℤ) (5 : ℤ) w) := by
        rintro ⟨q, hq⟩
        rw [hd_eq] at hq
        have hw_dr : genHornerDrift (2 : ℤ) (5 : ℤ) w = 43 * (genGeom2b 5 7 3 N : ℤ) := by
          calc genHornerDrift (2 : ℤ) (5 : ℤ) w
              = genHornerDrift (2 : ℤ) (5 : ℤ) (genBlocksWord B₀ B₁ (List.replicate N true)) := by
                  simp [w, hs_true]
            _ = 51 * (genGeom2b 5 7 3 N : ℤ) + (43 - 51) * (genGeom2b 5 7 3 N : ℤ) := hdrift
            _ = 43 * (genGeom2b 5 7 3 N : ℤ) := by ring
        rw [hw_dr] at hq
        have hG_pos : (0 : ℤ) < (genGeom2b 5 7 3 N : ℤ) := by
          have : 0 < genGeom2b 5 7 3 N := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
            simp only [genGeom2b]
            have : 0 < 5 ^ (3 * m) := pow_pos (by decide) _
            omega
          exact_mod_cast this
        have h3q : 3 * q = 43 := by
          have := mul_right_cancel₀ hG_pos.ne' (by linarith : (3 * q) * (genGeom2b 5 7 3 N : ℤ) =
            43 * (genGeom2b 5 7 3 N : ℤ))
          exact this
        omega
      refine ⟨hnd, ?_⟩
      intro x hx_per hstep
      have hcyc := periodic_genAffineStep_cycle_eq (a := 2) (b := 5) (c := 1) w x hx_per hstep 0
      simp only [rotateWordLeft, one_mul] at hcyc
      exact hnd ⟨x 0, hcyc.symm⟩
  refine ⟨htrue_excl, ?_⟩
  constructor
  · rintro ⟨x, _, hx_per, hstep⟩
    by_contra hne
    have ht : true ∈ s := by
      by_contra hnt
      apply hne
      apply List.ext_getElem
      · rw [hs_len, List.length_replicate]
      · intro i hi1 _
        rw [List.getElem_replicate]
        have hmem : s[i] ∈ s := List.getElem_mem hi1
        cases hsi : s[i]
        · rfl
        · exfalso; rw [hsi] at hmem; exact hnt hmem
    exact (htrue_excl ht).2 (fun k => (x k : ℤ))
      (fun k => by rw [hw_len]; exact_mod_cast hx_per k)
      (fun k => by rw [hw_len]; exact hstep k)
  · intro hs_rep
    have hdrift := genHornerDrift_genBlocksWord_two_b 5 7 3 B₀ B₁ hlen0 hlen1 hones0 hones1 s
    norm_num at hdrift
    rw [hB0_val, hB1_val, hs_rep, List.length_replicate, genSelPoly2b_replicate_false] at hdrift
    have hw_dr : genHornerDrift (2 : ℤ) (5 : ℤ) w = 51 * (genGeom2b 5 7 3 N : ℤ) := by
      calc genHornerDrift (2 : ℤ) (5 : ℤ) w
          = genHornerDrift (2 : ℤ) (5 : ℤ) (genBlocksWord B₀ B₁ (List.replicate N false)) := by
              simp [w, hs_rep]
        _ = 51 * (genGeom2b 5 7 3 N : ℤ) + (43 - 51) * (0 : ℕ) := hdrift
        _ = 51 * (genGeom2b 5 7 3 N : ℤ) := by norm_num
    have hd_eq : (2 : ℤ) ^ w.length - (5 : ℤ) ^ shortcutOnes w =
        3 * (genGeom2b 5 7 3 N : ℤ) := by
      rw [hw_len, hw_ones]
      have hmulZ : (3 : ℤ) * (genGeom2b 5 7 3 N : ℤ) =
          ((2 ^ (7 * N) - 5 ^ (3 * N) : ℕ) : ℤ) := by
        exact_mod_cast dPQ_mul_genGeom2b 5 7 3 N hlt.le
      have hleN : 5 ^ (3 * N) ≤ 2 ^ (7 * N) := hltN.le
      rw [Nat.cast_sub hleN] at hmulZ
      push_cast at hmulZ
      exact hmulZ.symm
    have hdiv : ((2 : ℤ) ^ w.length - (5 : ℤ) ^ shortcutOnes w) ∣
        (1 : ℤ) * genHornerDrift (2 : ℤ) (5 : ℤ) w := by
      rw [one_mul, hd_eq, hw_dr]
      exact ⟨17, by ring⟩
    obtain ⟨x, hx_pos, hx_per, hstep⟩ := exists_pos_periodic_genAffineStep_of_den_dvd
      5 1 (by decide) (by decide) (by decide) w (by rw [hw_len]; omega)
      (by rw [hw_ones]; omega) (by rw [hw_len, hw_ones]; exact hltN) hdiv
    refine ⟨x, hx_pos, ?_, ?_⟩
    · intro k; rw [← hw_len]; exact hx_per k
    · intro k; rw [← hw_len]; exact hstep k

end CollatzAnalytic.GenSynchronousCycleBoundary

#print axioms CollatzAnalytic.GenSynchronousCycleBoundary.gen_two_b_c_synchronous_nonconst_exclusion
#print axioms CollatzAnalytic.GenSynchronousCycleBoundary.gen_two_b_resonance_synchronous_dichotomy
#print axioms CollatzAnalytic.GenSynchronousCycleBoundary.three_x_plus_seven_nonconstant_synchronous_cycle
#print axioms CollatzAnalytic.GenSynchronousCycleBoundary.five_x_plus_one_delta2_subshift_isolation
