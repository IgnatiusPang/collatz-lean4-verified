import CollatzSynthesis.MixedWordRenormalization
import CollatzSynthesis.Base3DeBruijnBarrier
import CollatzLean.WindowLocalizedDrop

/-!
# Phase 62 Object #4: Deterministic `(2, 3)` Radix-Correlation Energy & Barrier `B-27`

Constructs the joint base-2 / base-3 observable space coupling tight/wide binary motifs with
base-3 digits and Kummer doubling carries (`RadixCorrelationEnergy`), proves dense-binary /
ternary coupling, and proves Universal Farkas Barrier **`B-27`**:

1. **14-Feature Joint `(2, 3)` Vector & Correlation Energy (`jointRadixFeat14`, `radixEnergy23`):**
   Combines the 8 base-2 gap-partition observables (`bitLen`, `popcount`, `onesRuns`, `adj11Count`,
   `adj101Count`, `adj1001Count`, `wideGapCount`, `wideGapSpan`) with the 6 base-3 digit/borrow
   observables (`base3Len`, `base3Count0`, `base3Count1`, `base3Count2`, `base3Sum`,
   `base3DoubleCarries`).
2. **Dense-Binary / Ternary Borrow Coupling (`dense_binary_tight_motif_and_ternary_coupling`):**
   Proves for every odd `n ≥ 9` with `bitLen n ≤ 2 * popcount n`:
   `2 * popcount n ≤ 3 * (adj11Count n + adj101Count n + adj1001Count n) + 3` (`≥ 1` tight motif),
   simultaneously with Arakelov carry-height sandwich, base-3 Kummer doubling conservation, and
   `base3Count2 (3n + 1) = base3Count2 n` (broken on `3n - 1` and `5n + 1`).
3. **Barrier `B-27` (`no_one_step_joint_base2_base3_local_lyapunov_above_134m`):**
   Using the exact 8-seed, 14-feature positive integer Farkas dual ray above `2^27` (`simulations/discovery/six_objects_v4_lab.py`:
   seeds `[134217955, 134218039, 134218099, 134218171, 134218283, 134218327, 134218355, 134219107]`,
   weights `[46, 43, 5, 24, 86, 41, 1, 67]`), proves **no** 1-step linear Lyapunov potential over
   ALL 14 local base-2 + base-3 features plus any `Monotone g : ℕ → ℝ` decreases above `2^27`—forcing
   Object #4 to operate on multi-step `MixedWordRenormalization` blocks rather than 1-step linear maps.
-/

namespace CollatzSynthesis

open scoped BigOperators
open CollatzLean

noncomputable section

/-! ### 1. Base-3 Observables, Fast Kernel Evaluators & 14-Feature Radix Vector -/

def base3Len (n : ℕ) : ℕ := (base3Digits n).length
def base3Count0 (n : ℕ) : ℕ := (base3Digits n).count 0
def base3Count1 (n : ℕ) : ℕ := (base3Digits n).count 1

def base3DoubleCarriesFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, c, k =>
      if k = 0 ∧ c = 0 then 0
      else
        let nc := (2 * (k % 3) + c) / 3
        nc + base3DoubleCarriesFuel fuel nc (k / 3)

private lemma base3DoubleCarriesAux_zero_one :
    base3DoubleCarriesAux 1 0 = 0 := by
  rw [base3DoubleCarriesAux]
  simp [base3DoubleCarriesAux]

private theorem base3DoubleCarriesFuel_eq :
    ∀ fuel k c : ℕ, k < 3 ^ fuel → c ≤ 1 →
      base3DoubleCarriesFuel (fuel + 2) c k = base3DoubleCarriesAux c k
  | 0, k, c, hk, hc => by
    have hk0 : k = 0 := by
      have : 3 ^ 0 = 1 := rfl
      omega
    subst hk0
    rcases Nat.eq_zero_or_pos c with rfl | hcpos
    · rw [base3DoubleCarriesFuel, base3DoubleCarriesAux]; simp
    · have hc1 : c = 1 := by omega
      subst hc1
      rw [base3DoubleCarriesFuel]
      have hne : ¬ (0 = 0 ∧ 1 = 0) := by omega
      simp only [hne, ↓reduceIte, Nat.zero_mod, Nat.mul_zero, Nat.zero_add, Nat.zero_div]
      rw [base3DoubleCarriesFuel]
      simp [base3DoubleCarriesAux_zero_one]
  | fuel + 1, k, c, hk, hc => by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · rw [base3DoubleCarriesFuel, base3DoubleCarriesAux]; simp
      · have hc1 : c = 1 := by omega
        subst hc1
        rw [base3DoubleCarriesFuel]
        have hne : ¬ (0 = 0 ∧ 1 = 0) := by omega
        simp only [hne, ↓reduceIte, Nat.zero_mod, Nat.mul_zero, Nat.zero_add, Nat.zero_div]
        rw [base3DoubleCarriesFuel]
        simp [base3DoubleCarriesAux_zero_one]
    · have hne : ¬ (k = 0 ∧ c = 0) := by omega
      have hdiv : k / 3 < 3 ^ fuel := by rw [Nat.pow_succ] at hk; omega
      have hnc : (2 * (k % 3) + c) / 3 ≤ 1 := by omega
      have ih := base3DoubleCarriesFuel_eq fuel (k / 3) ((2 * (k % 3) + c) / 3) hdiv hnc
      rw [base3DoubleCarriesFuel, base3DoubleCarriesAux]
      simp only [hne, ↓reduceIte, ↓reduceDIte]
      rw [ih]

private lemma base3Sum_eq_list_sum (n : ℕ) : base3Sum n = (base3Digits n).sum := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [base3Sum_step hn, base3Digits_step hn, List.sum_cons, ih (n / 3) (by omega)]

lemma base3Count2_eq_list_count (n : ℕ) : base3Count2 n = (base3Digits n).count 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [base3Count2_step hn, base3Digits_step hn, List.count_cons, ih (n / 3) (by omega)]
      by_cases h2 : n % 3 = 2
      · simp [h2, Nat.add_comm]
      · simp [h2]

/-- Unified 14-feature joint `(2, 3)` radix vector (`0..7` base-2 tight/wide gaps, `8..13` base-3 digits/carries). -/
def jointRadixFeat14 (n : ℕ) : Fin 14 → ℕ
  | 0 => bitLen n
  | 1 => popcount n
  | 2 => onesRuns n
  | 3 => adj11Count n
  | 4 => adj101Count n
  | 5 => adj1001Count n
  | 6 => wideGapCount n
  | 7 => wideGapSpan n
  | 8 => base3Len n
  | 9 => base3Count0 n
  | 10 => base3Count1 n
  | 11 => base3Count2 n
  | 12 => base3Sum n
  | 13 => base3DoubleCarries n

/-- Deterministic quadratic `(2, 3)` radix-correlation energy functional. -/
def radixEnergy23 (n : ℕ) : ℕ :=
  (adj11Count n + adj101Count n + adj1001Count n) ^ 2 +
    base3Count2 n ^ 2 + base3DoubleCarries n ^ 2

/-- Arbitrary 14-feature joint `(base-2 + base-3)` 1-step linear potential plus any `g : ℕ → ℝ`. -/
def jointBase2Base3LinearPot (g : ℕ → ℝ) (w : Fin 14 → ℝ) (n : ℕ) : ℝ :=
  g n + ∑ j : Fin 14, w j * (jointRadixFeat14 n j : ℝ)

/-! ### 2. Dense-Binary / Ternary Borrow Coupling & Explicit Dense Witness Above `2^27` -/

/-- **Dense-Binary / Ternary Borrow Coupling Theorem (`dense_binary_tight_motif_and_ternary_coupling`):**
    for every odd `n ≥ 9` with `bitLen n ≤ 2 * popcount n`:
    1. Binary tight motifs satisfy `2 * popcount n ≤ 3 * (adj11Count n + adj101Count n + adj1001Count n) + 3`
       and `1 ≤ adj11Count n + adj101Count n + adj1001Count n`.
    2. Arakelov carry-height sandwich holds: `bitLen n + 1 ≤ bitLen (syracuseStep n) + addCarries (3 * n) 1 ≤ bitLen n + 2`.
    3. Ternary Kummer doubling-carry bound holds: `base3Sum n + 1 ≤ 2 ^ syracuseVal n * base3Sum (syracuseStep n)`
       and `base3Count2 (3 * n + 1) = base3Count2 n` (broken on `3n - 1` at `7` and `5n + 1` at `13`). -/
theorem dense_binary_tight_motif_and_ternary_coupling (n : ℕ) (hn : 9 ≤ n) (hodd : n % 2 = 1)
    (hdense : bitLen n ≤ 2 * popcount n) :
    (2 * popcount n ≤ 3 * (adj11Count n + adj101Count n + adj1001Count n) + 3 ∧
      1 ≤ adj11Count n + adj101Count n + adj1001Count n) ∧
    (bitLen n + 1 ≤ bitLen (syracuseStep n) + addCarries (3 * n) 1 ∧
      bitLen (syracuseStep n) + addCarries (3 * n) 1 ≤ bitLen n + 2) ∧
    (base3Sum n + 1 ≤ 2 ^ syracuseVal n * base3Sum (syracuseStep n) ∧
      base3Count2 (3 * n + 1) = base3Count2 n) ∧
    (base3Count2 (3 * 7 - 1) ≠ base3Count2 7 ∧ base3Count2 (5 * 13 + 1) ≠ base3Count2 13) := by
  have hgap := all_popcount_gap_count_partition n (by omega) hodd
  have hspan := all_popcount_bitLen_span_partition n (by omega) hodd
  have h4 := four_mul_wideGapCount_le_wideGapSpan n
  have hpop2 : 2 ≤ popcount n := by
    have hbl4 : 4 ≤ bitLen n := by
      by_contra hlt
      have h1 := lt_two_pow_bitLen n
      have h2 : 2 ^ bitLen n ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      have h23 : (2 ^ 3 : ℕ) = 8 := by decide
      omega
    omega
  have htight_lb : 2 * popcount n ≤ 3 * (adj11Count n + adj101Count n + adj1001Count n) + 3 := by
    omega
  have htight_pos : 1 ≤ adj11Count n + adj101Count n + adj1001Count n := by
    omega
  have hsand := syracuse_bitLen_carry_sandwich n (by omega) hodd
  have hkumm := syracuse_base3Sum_pow_bound n
  have hc2 := base3Count2_three_mul_add_one n
  exact ⟨⟨htight_lb, htight_pos⟩, hsand, ⟨hkumm, hc2⟩,
    base3Count2_breaks_minus_seven.2.2, base3_breaks_five_thirteen.1⟩

/-- **Dense-Binary Non-Vacuity Witness Above `2^27`:**
    `n := 2 ^ 28 - 13 = 268,435,443` has `bitLen = 28`, `popcount = 26`, and `28 ≤ 52`,
    realizing `dense_binary_tight_motif_and_ternary_coupling` with `radixEnergy23 n > 0`. -/
example :
    let n := 2 ^ 28 - 13
    134217728 < n ∧ n % 2 = 1 ∧ bitLen n ≤ 2 * popcount n ∧
    1 ≤ adj11Count n + adj101Count n + adj1001Count n ∧
    0 < radixEnergy23 n := by
  intro n
  have hbl : bitLen n = 28 := by rw [← bitLenFast64_eq_bitLen]; decide
  have hpop : popcount n = 26 := by rw [← popFast64_eq_popcount]; decide
  have hdense : bitLen n ≤ 2 * popcount n := by omega
  have hc := dense_binary_tight_motif_and_ternary_coupling n (by decide) (by decide) hdense
  have he : 0 < radixEnergy23 n := by
    have h1 := hc.1.2
    unfold radixEnergy23
    nlinarith
  exact ⟨by decide, by decide, hdense, hc.1.2, he⟩

/-! ### 3. Machine-Checked Barrier `B-27`: Joint `(2, 3)` 1-Step Linear Impossibility Above `2^27` -/

private def b27Seeds : Fin 8 → ℕ
  | 0 => 134217955
  | 1 => 134218039
  | 2 => 134218099
  | 3 => 134218171
  | 4 => 134218283
  | 5 => 134218327
  | 6 => 134218355
  | 7 => 134219107

private def b27Targets : Fin 8 → ℕ
  | 0 => 201326933
  | 1 => 201327059
  | 2 => 201327149
  | 3 => 201327257
  | 4 => 201327425
  | 5 => 201327491
  | 6 => 201327533
  | 7 => 201328661

private def b27Weights : Fin 8 → ℝ
  | 0 => 46
  | 1 => 43
  | 2 => 5
  | 3 => 24
  | 4 => 86
  | 5 => 41
  | 6 => 1
  | 7 => 67

private theorem syracuseStep_eq_of_two_mul_62 {s t : ℕ} (ht_odd : t % 2 = 1)
    (heq : 2 * t = 3 * s + 1) : syracuseStep s = t := by
  unfold syracuseStep
  rw [← heq, oddPart_two_pow_mul_odd_62 1 t ht_odd]

private theorem b27Seeds_targets : ∀ i : Fin 8,
    134217728 < b27Seeds i ∧ b27Seeds i % 2 = 1 ∧
    b27Seeds i < b27Targets i ∧ syracuseStep (b27Seeds i) = b27Targets i := by
  intro i
  fin_cases i
  · exact ⟨by decide, by decide, by decide, syracuseStep_eq_of_two_mul_62 (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, syracuseStep_eq_of_two_mul_62 (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, syracuseStep_eq_of_two_mul_62 (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, syracuseStep_eq_of_two_mul_62 (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, syracuseStep_eq_of_two_mul_62 (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, syracuseStep_eq_of_two_mul_62 (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, syracuseStep_eq_of_two_mul_62 (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, syracuseStep_eq_of_two_mul_62 (by decide) (by decide)⟩

private def jointFeatFast (n : ℕ) (j : Fin 14) : ℕ :=
  match j with
  | 0 => bitLenFast64 n
  | 1 => popFast64 n
  | 2 => popFast64 n - adj11Fast64 n
  | 3 => adj11Fast64 n
  | 4 => adj101Fast64 n
  | 5 => adj1001Fast64 n
  | 6 => (wideGapPairFuel 32 1 (n / 2)).1
  | 7 => (wideGapPairFuel 32 1 (n / 2)).2
  | 8 => (base3DigitsFuel 24 n).length
  | 9 => (base3DigitsFuel 24 n).count 0
  | 10 => (base3DigitsFuel 24 n).count 1
  | 11 => (base3DigitsFuel 24 n).count 2
  | 12 => (base3DigitsFuel 24 n).sum
  | 13 => base3DoubleCarriesFuel 26 0 n

private lemma jointFeatFast_eq {n : ℕ} (hodd : n % 2 = 1) (hlt : n < 2 ^ 32) (j : Fin 14) :
    jointFeatFast n j = jointRadixFeat14 n j := by
  have h3 : n < 3 ^ 24 := by
    have h2 : (2 : ℕ) ^ 32 = 4294967296 := by decide
    have h3v : (3 : ℕ) ^ 24 = 282429536481 := by decide
    omega
  have hd3 := base3DigitsFuel_eq_base3Digits 24 n h3
  have hop : oddPart n = n := by rw [oddPart]; simp [hodd]
  have hne : n ≠ 0 := by omega
  fin_cases j <;> simp only [jointFeatFast, jointRadixFeat14]
  · exact bitLenFast64_eq_bitLen n
  · exact popFast64_eq_popcount n
  · rw [popFast64_eq_popcount, adj11Fast64_eq_adj11Count, popcount_eq_onesRuns_add_adj11Count n]
    omega
  · exact adj11Fast64_eq_adj11Count n
  · exact adj101Fast64_eq_adj101Count n
  · exact adj1001Fast64_eq_adj1001Count n
  · unfold wideGapCount
    simp only [hne, ↓reduceIte, hop]
    rw [wideGapPairFuel_eq 32 1 (n / 2) (by omega)]
  · unfold wideGapSpan
    simp only [hne, ↓reduceIte, hop]
    rw [wideGapPairFuel_eq 32 1 (n / 2) (by omega)]
  · rw [hd3]; rfl
  · rw [hd3]; rfl
  · rw [hd3]; rfl
  · rw [base3Count2_eq_list_count, hd3]
  · rw [base3Sum_eq_list_sum, hd3]
  · unfold base3DoubleCarries
    exact base3DoubleCarriesFuel_eq 24 n 0 h3 (by decide)

private def b27CheckAll : Bool :=
  (List.finRange 14).all fun j =>
    (46 : ℤ) * ((jointFeatFast 201326933 j : ℤ) - jointFeatFast 134217955 j) +
    (43 : ℤ) * ((jointFeatFast 201327059 j : ℤ) - jointFeatFast 134218039 j) +
    (5 : ℤ)  * ((jointFeatFast 201327149 j : ℤ) - jointFeatFast 134218099 j) +
    (24 : ℤ) * ((jointFeatFast 201327257 j : ℤ) - jointFeatFast 134218171 j) +
    (86 : ℤ) * ((jointFeatFast 201327425 j : ℤ) - jointFeatFast 134218283 j) +
    (41 : ℤ) * ((jointFeatFast 201327491 j : ℤ) - jointFeatFast 134218327 j) +
    (1 : ℤ)  * ((jointFeatFast 201327533 j : ℤ) - jointFeatFast 134218355 j) +
    (67 : ℤ) * ((jointFeatFast 201328661 j : ℤ) - jointFeatFast 134219107 j) == 0

private theorem b27CheckAll_eq_true : b27CheckAll = true := by
  decide

private lemma b27_feature_delta_zero (j : Fin 14) :
    ∑ i : Fin 8,
      b27Weights i * ((jointRadixFeat14 (b27Targets i) j : ℝ) -
        (jointRadixFeat14 (b27Seeds i) j : ℝ)) = 0 := by
  have hchk := b27CheckAll_eq_true
  unfold b27CheckAll at hchk
  rw [List.all_eq_true] at hchk
  have hj := hchk j (List.mem_finRange j)
  rw [beq_iff_eq] at hj
  have h_eq_seeds : ∀ i : Fin 8,
      jointRadixFeat14 (b27Seeds i) j = jointFeatFast (b27Seeds i) j := by
    intro i
    fin_cases i <;> exact (jointFeatFast_eq (by decide) (by decide) j).symm
  have h_eq_targets : ∀ i : Fin 8,
      jointRadixFeat14 (b27Targets i) j = jointFeatFast (b27Targets i) j := by
    intro i
    fin_cases i <;> exact (jointFeatFast_eq (by decide) (by decide) j).symm
  simp_rw [h_eq_targets, h_eq_seeds]
  simp only [Fin.sum_univ_eight, b27Weights, b27Targets, b27Seeds]
  have hr :
      (46 : ℝ) * ((jointFeatFast 201326933 j : ℝ) - (jointFeatFast 134217955 j : ℝ)) +
      (43 : ℝ) * ((jointFeatFast 201327059 j : ℝ) - (jointFeatFast 134218039 j : ℝ)) +
      (5 : ℝ)  * ((jointFeatFast 201327149 j : ℝ) - (jointFeatFast 134218099 j : ℝ)) +
      (24 : ℝ) * ((jointFeatFast 201327257 j : ℝ) - (jointFeatFast 134218171 j : ℝ)) +
      (86 : ℝ) * ((jointFeatFast 201327425 j : ℝ) - (jointFeatFast 134218283 j : ℝ)) +
      (41 : ℝ) * ((jointFeatFast 201327491 j : ℝ) - (jointFeatFast 134218327 j : ℝ)) +
      (1 : ℝ)  * ((jointFeatFast 201327533 j : ℝ) - (jointFeatFast 134218355 j : ℝ)) +
      (67 : ℝ) * ((jointFeatFast 201328661 j : ℝ) - (jointFeatFast 134219107 j : ℝ)) = 0 := by
    exact_mod_cast hj
  exact hr

private lemma b27_weighted_delta_sum_eq (g : ℕ → ℝ) (w : Fin 14 → ℝ) :
    ∑ i : Fin 8,
      b27Weights i *
        (jointBase2Base3LinearPot g w (b27Targets i) -
          jointBase2Base3LinearPot g w (b27Seeds i)) =
      ∑ i : Fin 8, b27Weights i * (g (b27Targets i) - g (b27Seeds i)) := by
  have hdecomp :
      (∑ i : Fin 8,
        b27Weights i *
          (jointBase2Base3LinearPot g w (b27Targets i) -
            jointBase2Base3LinearPot g w (b27Seeds i))) =
      (∑ i : Fin 8, b27Weights i * (g (b27Targets i) - g (b27Seeds i))) +
        ∑ j : Fin 14, w j * ∑ i : Fin 8,
          b27Weights i *
            ((jointRadixFeat14 (b27Targets i) j : ℝ) -
              (jointRadixFeat14 (b27Seeds i) j : ℝ)) := by
    unfold jointBase2Base3LinearPot
    have hterm : ∀ i : Fin 8,
        b27Weights i *
          ((g (b27Targets i) + ∑ j : Fin 14, w j * (jointRadixFeat14 (b27Targets i) j : ℝ)) -
           (g (b27Seeds i) + ∑ j : Fin 14, w j * (jointRadixFeat14 (b27Seeds i) j : ℝ))) =
        b27Weights i * (g (b27Targets i) - g (b27Seeds i)) +
          ∑ j : Fin 14, w j *
            (b27Weights i * ((jointRadixFeat14 (b27Targets i) j : ℝ) -
              (jointRadixFeat14 (b27Seeds i) j : ℝ))) := by
      intro i
      rw [add_sub_add_comm, mul_add, ← Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
  rw [hdecomp]
  have hzero : (∑ j : Fin 14, w j * ∑ i : Fin 8,
      b27Weights i *
        ((jointRadixFeat14 (b27Targets i) j : ℝ) -
          (jointRadixFeat14 (b27Seeds i) j : ℝ))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [b27_feature_delta_zero j, mul_zero]
  rw [hzero, add_zero]

/-- **Barrier `B-27` (`no_one_step_joint_base2_base3_local_lyapunov_above_134m`):**
    for every `Monotone g : ℕ → ℝ` and every weight vector `w : Fin 14 → ℝ` combining ALL 8 local
    base-2 gap features AND ALL 6 local base-3 digit/Kummer-borrow features, there exists an odd
    `n > 134,217,728` failing 1-step decrease under `syracuseStep`:
    `jointBase2Base3LinearPot g w n ≤ jointBase2Base3LinearPot g w (syracuseStep n)`.
    Forces Object #4 (`RadixCorrelationEnergy`) onto multi-step `MixedWordRenormalization` blocks. -/
theorem no_one_step_joint_base2_base3_local_lyapunov_above_134m
    (g : ℕ → ℝ) (hg : Monotone g) (w : Fin 14 → ℝ) :
    ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧
      jointBase2Base3LinearPot g w n ≤ jointBase2Base3LinearPot g w (syracuseStep n) := by
  by_contra hnone
  have hlt : ∀ n : ℕ, 134217728 < n → n % 2 = 1 →
      jointBase2Base3LinearPot g w (syracuseStep n) < jointBase2Base3LinearPot g w n :=
    fun n hn ho => lt_of_not_ge (fun h => hnone ⟨n, hn, ho, h⟩)
  have hwpos : ∀ i : Fin 8, 0 < b27Weights i := by
    intro i; fin_cases i <;> norm_num [b27Weights]
  have hlhs_neg :
      (∑ i : Fin 8,
        b27Weights i *
          (jointBase2Base3LinearPot g w (b27Targets i) -
            jointBase2Base3LinearPot g w (b27Seeds i))) < 0 := by
    refine Finset.sum_neg ?_ ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
    intro i _
    have hs := b27Seeds_targets i
    have hdrop := hlt (b27Seeds i) hs.1 hs.2.1
    rw [hs.2.2.2] at hdrop
    exact mul_neg_of_pos_of_neg (hwpos i) (sub_neg.mpr hdrop)
  have hrhs_nn : 0 ≤ ∑ i : Fin 8, b27Weights i * (g (b27Targets i) - g (b27Seeds i)) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hs := b27Seeds_targets i
    have hgle : g (b27Seeds i) ≤ g (b27Targets i) := hg (le_of_lt hs.2.2.1)
    exact mul_nonneg (le_of_lt (hwpos i)) (sub_nonneg.mpr hgle)
  rw [← b27_weighted_delta_sum_eq g w] at hrhs_nn
  linarith

end
end CollatzSynthesis
