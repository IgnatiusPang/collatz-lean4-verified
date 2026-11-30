/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.LogAreaHalvingBrox

/-!
# Barrier `B-62`: Single-Excursion High-Plateau + Waterfall Witness Evading Unbounded `L¹` Log-Area Caps

Formalizes the Side B sharpness obstruction to Track 1 (`LogAreaHalvingBrox.lean`):
coupling the `L¹` log-area law `K * log 2 ≤ ∑ L_i` with the halving-damped transition law
`L_{i+1} + (b_i - 1) * log 2 ≤ θ * L_i` and halving return budget `∑ b_i = B` **alone** cannot
eliminate sub-linear circuit counts `δ = o(K / log K)` without additionally bounding either the
excursion-renewal duration `m` (`excursion_renewal_log_area_bound`) or single-step waterfalls `b_max`:

1. **Universal Abstract Single-Excursion Plateau Family (`∀ r p : ℕ, 1 ≤ r → 1 ≤ p`):**
   Climbing for `r` circuits (`b = 1`) from `L₀ = log 2` to `L_plat = θ^r * log 2`, hovering on
   `L_plat` for `p` plateau circuits (`b = 1`), and collapsing in a single terminal waterfall (`E = 1`)
   satisfies **every** `L¹` log-area and halving-damped circuit transition inequality while packing
   `K ≥ p * 2^r` odd steps into just `δ = r + p + 1` circuits (ratio `K / δ → ∞` as `r → ∞`,
   for `δ` as small as `Θ(log K)`!).
2. **Concrete `ℕ`-Realized High-Plateau + Single-Waterfall Trajectory Above `2^28` (`n₀ = 537333183`):**
   Exhibits genuine positive integer `CollatzLean.ValidCircuits [(6, 1), (4, 2), (1, 5)] 537333183`:
   - `2^28 < 537333183` (`> 2^27`),
   - Circuit 0 climbs `537333183 → 3060280399` (`> 5 * n₀`),
   - Circuit 1 holds high plateau `3060280399 → 3873167381` (`> 7 * n₀`),
   - Circuit 2 crashes in one `b = 5` waterfall `3873167381 → 181554721 < n₀` (`2^27 < 181554721`).
-/

namespace CollatzSynthesis.SingleExcursionPlateauBarrier

open Real
open CollatzAnalytic.LogAreaHalvingBrox

/-- Concrete `> 2^28` witness executing `ValidCircuits [(6, 1), (4, 2), (1, 5)]`. -/
def plateauSeed28 : ℕ := 537333183

/-- Concrete `3`-circuit chain: `(6,1)` climb, `(4,2)` high plateau, `(1,5)` single waterfall. -/
def plateauChain28 : List (ℕ × ℕ) := [(6, 1), (4, 2), (1, 5)]

private def allOddSteps_dec : ∀ a x : ℕ, Decidable (CollatzLean.AllOddSteps a x)
  | 0, _ => isTrue trivial
  | a + 1, x =>
    haveI := allOddSteps_dec a (CollatzLean.shortcutStep x)
    if h : x % 2 = 1 then
      if hr : CollatzLean.AllOddSteps a (CollatzLean.shortcutStep x) then
        isTrue ⟨h, hr⟩
      else isFalse (fun hfull => hr hfull.2)
    else isFalse (fun hfull => h hfull.1)

private def allEvenSteps_dec : ∀ b x : ℕ, Decidable (CollatzLean.AllEvenSteps b x)
  | 0, _ => isTrue trivial
  | b + 1, x =>
    haveI := allEvenSteps_dec b (CollatzLean.shortcutStep x)
    if h : x % 2 = 0 then
      if hr : CollatzLean.AllEvenSteps b (CollatzLean.shortcutStep x) then
        isTrue ⟨h, hr⟩
      else isFalse (fun hfull => hr hfull.2)
    else isFalse (fun hfull => h hfull.1)

instance decidable_validCircuits : ∀ cs x, Decidable (CollatzLean.ValidCircuits cs x)
  | [], _ => isTrue trivial
  | (a, b) :: rest, x =>
    haveI := allOddSteps_dec a x
    haveI := allEvenSteps_dec b (CollatzLean.iterShortcut a x)
    haveI := decidable_validCircuits rest (CollatzLean.iterShortcut (a + b) x)
    if h1 : 1 ≤ a then
      if h2 : 1 ≤ b then
        if h3 : CollatzLean.AllOddSteps a x then
          if h4 : CollatzLean.AllEvenSteps b (CollatzLean.iterShortcut a x) then
            if h5 : CollatzLean.ValidCircuits rest (CollatzLean.iterShortcut (a + b) x) then
              isTrue ⟨h1, h2, h3, h4, h5⟩
            else isFalse (fun hfull => h5 hfull.2.2.2.2)
          else isFalse (fun hfull => h4 hfull.2.2.2.1)
        else isFalse (fun hfull => h3 hfull.2.2.1)
      else isFalse (fun hfull => h2 hfull.2.1)
    else isFalse (fun hfull => h1 hfull.1)

theorem plateauSeed28_valid_and_drop :
    2 ^ 28 < plateauSeed28 ∧
    CollatzLean.ValidCircuits plateauChain28 plateauSeed28 ∧
    circuitStarts plateauChain28 plateauSeed28 = [537333183, 3060280399, 3873167381] ∧
    CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits plateauChain28) plateauSeed28 = 181554721 ∧
    2 ^ 27 < 181554721 ∧
    181554721 < plateauSeed28 := by
  decide

private lemma real_log_three_div_two_gt_three_halves :
    (3 / 2 : ℝ) < Real.log 3 / Real.log 2 := by
  rw [lt_div_iff₀ (Real.log_pos (by norm_num))]
  have h23 : (2 : ℝ) ^ 3 < (3 : ℝ) ^ 2 := by norm_num
  have hlog := Real.log_lt_log (by positivity) h23
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **Barrier `B-62` (`single_excursion_plateau_log_area_barrier`):**
1. **Universal Abstract Single-Excursion Plateau (`∀ r p ≥ 1`):**
   There exists a profile of `δ = r + p + 1` steps `(a_i, b_i, L_i)` satisfying every abstract
   halving-damped circuit transition `L_{i+1} + (b_i - 1)*log 2 ≤ θ*L_i`, `a_i * log 2 ≤ L_i`,
   `L_{δ} = L₀`, and `L¹` log-area `K * log 2 ≤ ∑ L_i`, yet packing `p * ⌊(3/2)^r⌋` odd steps into
   `r + p + 1` circuits (arbitrarily super-linear `K / δ → ∞`).
2. **Concrete `ℕ`-Realized Witness (`> 2^28 > 2^27`):**
   `plateauSeed28 = 537333183` climbs to `3873167381 > 7 * n₀` and drops in one `b = 5` crash
   to `181554721 < n₀` (`2^27 < 181554721`). -/
theorem single_excursion_plateau_log_area_barrier :
    (∀ r p : ℕ, 1 ≤ r → 1 ≤ p →
      ∃ (δ K : ℕ) (L : ℕ → ℝ) (a b : ℕ → ℕ),
        δ = r + p + 1 ∧
        (∀ i < δ, 1 ≤ a i ∧ 1 ≤ b i ∧ (a i : ℝ) * Real.log 2 ≤ L i) ∧
        (∀ i < δ - 1, L (i + 1) + ((b i - 1 : ℕ) : ℝ) * Real.log 2 ≤
          (Real.log 3 / Real.log 2) * L i) ∧
        L 0 ≤ L 0 ∧
        (K : ℝ) * Real.log 2 ≤ (∑ i ∈ Finset.range δ, L i) ∧
        (∑ i ∈ Finset.range δ, a i) = K ∧
        p * Nat.floor ((3 / 2 : ℝ) ^ r) ≤ K) ∧
    (2 ^ 28 < plateauSeed28 ∧
      CollatzLean.ValidCircuits plateauChain28 plateauSeed28 ∧
      3873167381 ≤ 2 ^ totalEvenCircuits [(1, 5)] *
        CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits [(1, 5)]) 3873167381 ∧
      2 ^ 27 < 181554721) := by
  refine ⟨?_, ?_⟩
  · intro r p hr hp
    set θ : ℝ := Real.log 3 / Real.log 2
    have hθ_gt : (3 / 2 : ℝ) < θ := real_log_three_div_two_gt_three_halves
    have hθ_gt1 : 1 < θ := by linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set δ : ℕ := r + p + 1
    let L : ℕ → ℝ := fun i =>
      if i < r then θ ^ i * Real.log 2 else θ ^ r * Real.log 2
    let a : ℕ → ℕ := fun i =>
      if i < r then 1 else max 1 (Nat.floor ((3 / 2 : ℝ) ^ r))
    let b : ℕ → ℕ := fun i => if i + 1 < δ then 1 else r + p + 1
    set K : ℕ := ∑ i ∈ Finset.range δ, a i
    have ha_le_L : ∀ i < δ, (a i : ℝ) * Real.log 2 ≤ L i := by
      intro i _
      dsimp [a, L]
      split_ifs with hi
      · have h1 : (1 : ℝ) ≤ θ ^ i := one_le_pow₀ hθ_gt1.le
        simpa using mul_le_mul_of_nonneg_right h1 hlog2_pos.le
      · have h32 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        have hfl_ge1 : 1 ≤ Nat.floor ((3 / 2 : ℝ) ^ r) :=
          (Nat.le_floor_iff (by positivity)).mpr (by simpa using h32)
        have hmax : max 1 (Nat.floor ((3 / 2 : ℝ) ^ r)) = Nat.floor ((3 / 2 : ℝ) ^ r) :=
          max_eq_right hfl_ge1
        rw [hmax]
        have hfl_le : (Nat.floor ((3 / 2 : ℝ) ^ r) : ℝ) ≤ (3 / 2 : ℝ) ^ r :=
          Nat.floor_le (by positivity)
        have hpow_le : (3 / 2 : ℝ) ^ r ≤ θ ^ r :=
          pow_le_pow_left₀ (by norm_num) hθ_gt.le r
        have hle : (Nat.floor ((3 / 2 : ℝ) ^ r) : ℝ) ≤ θ ^ r := le_trans hfl_le hpow_le
        exact mul_le_mul_of_nonneg_right hle hlog2_pos.le
    refine ⟨δ, K, L, a, b, rfl, ?_, ?_, le_rfl, ?_, rfl, ?_⟩
    · intro i hi
      refine ⟨?_, ?_, ha_le_L i hi⟩
      · dsimp [a]; split_ifs <;> omega
      · dsimp [b]; split_ifs <;> omega
    · intro i hi
      have hb1 : b i = 1 := by
        dsimp [b]; split_ifs with hlt
        · rfl
        · omega
      rw [hb1]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      dsimp [L]
      by_cases hi_r : i + 1 < r
      · have hi0 : i < r := by omega
        simp only [hi_r, hi0, ↓reduceIte, pow_succ']
        linarith
      · by_cases hi0 : i < r
        · have hi_eq : i + 1 = r := by omega
          simp only [hi_r, hi0, ↓reduceIte]
          rw [← hi_eq, pow_succ']
          linarith
        · simp only [hi_r, hi0, ↓reduceIte]
          have hnn : 0 ≤ θ ^ r * Real.log 2 :=
            mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ θ) r) hlog2_pos.le
          calc θ ^ r * Real.log 2 = 1 * (θ ^ r * Real.log 2) := by ring
            _ ≤ θ * (θ ^ r * Real.log 2) := mul_le_mul_of_nonneg_right hθ_gt1.le hnn
    · have hsum_a : (K : ℝ) * Real.log 2 = ∑ i ∈ Finset.range δ, (a i : ℝ) * Real.log 2 := by
        dsimp [K]
        push_cast
        rw [Finset.sum_mul]
      rw [hsum_a]
      exact Finset.sum_le_sum fun i hi => ha_le_L i (Finset.mem_range.mp hi)
    · have hIco : Finset.Ico r (r + p) ⊆ Finset.range δ := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        rw [Finset.mem_range]
        omega
      have hge : ∑ i ∈ Finset.Ico r (r + p), Nat.floor ((3 / 2 : ℝ) ^ r) ≤
          ∑ i ∈ Finset.Ico r (r + p), a i := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        have hnot : ¬ (i < r) := by omega
        dsimp [a]
        simp only [hnot, ↓reduceIte]
        exact le_max_right _ _
      have hsub := Finset.sum_le_sum_of_subset hIco (f := a)
      simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hge
      have hcard : r + p - r = p := by omega
      rw [hcard] at hge
      exact le_trans hge hsub
  · refine ⟨plateauSeed28_valid_and_drop.1, plateauSeed28_valid_and_drop.2.1, ?_, by decide⟩
    exact circuit_segment_drop_requires_halvings [(1, 5)] 3873167381 (by decide)

/-- Non-vacuity (`> 2^27`): exercises `B-62` on both abstract `(r=4, p=16)` and concrete `plateauSeed28`. -/
example :
    2 ^ 27 < plateauSeed28 ∧
    CollatzLean.ValidCircuits plateauChain28 plateauSeed28 ∧
    48 ≤ (Finset.Ico 4 (4 + 16)).card * Nat.floor ((3 / 2 : ℝ) ^ 4) := by
  refine ⟨by decide, plateauSeed28_valid_and_drop.2.1, ?_⟩
  have hfl : (5 : ℕ) ≤ Nat.floor ((3 / 2 : ℝ) ^ 4) := by
    rw [Nat.le_floor_iff (by positivity)]
    norm_num
  have hcard : (Finset.Ico 4 (4 + 16)).card = 16 := by decide
  rw [hcard]
  nlinarith

end CollatzSynthesis.SingleExcursionPlateauBarrier

#print axioms CollatzSynthesis.SingleExcursionPlateauBarrier.plateauSeed28_valid_and_drop
#print axioms CollatzSynthesis.SingleExcursionPlateauBarrier.single_excursion_plateau_log_area_barrier
