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
      simp only [Nat.zero_mod, Nat.mul_zero, Nat.zero_add, Nat.zero_div]
      rw [base3DoubleCarriesFuel]
      simp [base3DoubleCarriesAux_zero_one]
  | fuel + 1, k, c, hk, hc => by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · rw [base3DoubleCarriesFuel, base3DoubleCarriesAux]; simp
      · have hc1 : c = 1 := by omega
        subst hc1
        rw [base3DoubleCarriesFuel]
        simp only [Nat.zero_mod, Nat.mul_zero, Nat.zero_add, Nat.zero_div]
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

/-! ### 4. Phase 63 Milestone 4: Barrier `B-28` (`k = 1..4`) & Joint `(2, 3)` Closed-Cycle Conservation -/

private theorem syracuseStep_eq_of_two_pow_mul_63 {v s t : ℕ} (ht_odd : t % 2 = 1)
    (heq : 2 ^ v * t = 3 * s + 1) : syracuseStep s = t := by
  unfold syracuseStep
  rw [← heq, oddPart_two_pow_mul_odd_62 v t ht_odd]

private lemma eight_seed_linear_farkas_barrier (k : ℕ)
    (seeds targets : Fin 8 → ℕ) (weights : Fin 8 → ℝ)
    (hwpos : ∀ i : Fin 8, 0 < weights i)
    (hst : ∀ i : Fin 8,
      134217728 < seeds i ∧ seeds i % 2 = 1 ∧ seeds i < targets i ∧
      iterSyracuse k (seeds i) = targets i)
    (hzero : ∀ j : Fin 14,
      ∑ i : Fin 8, weights i * ((jointRadixFeat14 (targets i) j : ℝ) -
        (jointRadixFeat14 (seeds i) j : ℝ)) = 0)
    (g : ℕ → ℝ) (hg : Monotone g) (w : Fin 14 → ℝ) :
    ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧
      jointBase2Base3LinearPot g w n ≤ jointBase2Base3LinearPot g w (iterSyracuse k n) := by
  by_contra hnone
  have hlt : ∀ n : ℕ, 134217728 < n → n % 2 = 1 →
      jointBase2Base3LinearPot g w (iterSyracuse k n) < jointBase2Base3LinearPot g w n :=
    fun n hn ho => lt_of_not_ge (fun h => hnone ⟨n, hn, ho, h⟩)
  have hdecomp :
      (∑ i : Fin 8,
        weights i *
          (jointBase2Base3LinearPot g w (targets i) -
            jointBase2Base3LinearPot g w (seeds i))) =
      ∑ i : Fin 8, weights i * (g (targets i) - g (seeds i)) := by
    unfold jointBase2Base3LinearPot
    have hterm : ∀ i : Fin 8,
        weights i *
          ((g (targets i) + ∑ j : Fin 14, w j * (jointRadixFeat14 (targets i) j : ℝ)) -
           (g (seeds i) + ∑ j : Fin 14, w j * (jointRadixFeat14 (seeds i) j : ℝ))) =
        weights i * (g (targets i) - g (seeds i)) +
          ∑ j : Fin 14, w j *
            (weights i * ((jointRadixFeat14 (targets i) j : ℝ) -
              (jointRadixFeat14 (seeds i) j : ℝ))) := by
      intro i
      rw [add_sub_add_comm, mul_add, ← Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hswap :
        (∑ i : Fin 8, ∑ j : Fin 14, w j *
          (weights i * ((jointRadixFeat14 (targets i) j : ℝ) -
            (jointRadixFeat14 (seeds i) j : ℝ)))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum, hzero j, mul_zero]
    rw [hswap, add_zero]
  have hlhs_neg :
      (∑ i : Fin 8,
        weights i *
          (jointBase2Base3LinearPot g w (targets i) -
            jointBase2Base3LinearPot g w (seeds i))) < 0 := by
    refine Finset.sum_neg ?_ ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
    intro i _
    have hs := hst i
    have hdrop := hlt (seeds i) hs.1 hs.2.1
    rw [hs.2.2.2] at hdrop
    exact mul_neg_of_pos_of_neg (hwpos i) (sub_neg.mpr hdrop)
  have hrhs_nn : 0 ≤ ∑ i : Fin 8, weights i * (g (targets i) - g (seeds i)) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hs := hst i
    exact mul_nonneg (le_of_lt (hwpos i)) (sub_nonneg.mpr (hg (le_of_lt hs.2.2.1)))
  linarith

private def b28Seeds2 : Fin 8 → ℕ
  | 0 => 134218185 | 1 => 134218299 | 2 => 134222283 | 3 => 134222473
  | 4 => 134224089 | 5 => 134224105 | 6 => 134224331 | 7 => 134227513

private def b28Targets2 : Fin 8 → ℕ
  | 0 => 150995459 | 1 => 150995587 | 2 => 151000069 | 3 => 151000283
  | 4 => 151002101 | 5 => 151002119 | 6 => 151002373 | 7 => 151005953

private def b28Weights2 : Fin 8 → ℝ
  | 0 => 7 | 1 => 26 | 2 => 2 | 3 => 6 | 4 => 8 | 5 => 61 | 6 => 7 | 7 => 12

private def b28Check2 : Bool :=
  (List.finRange 14).all fun j =>
    (7 : ℤ)  * ((jointFeatFast 150995459 j : ℤ) - jointFeatFast 134218185 j) +
    (26 : ℤ) * ((jointFeatFast 150995587 j : ℤ) - jointFeatFast 134218299 j) +
    (2 : ℤ)  * ((jointFeatFast 151000069 j : ℤ) - jointFeatFast 134222283 j) +
    (6 : ℤ)  * ((jointFeatFast 151000283 j : ℤ) - jointFeatFast 134222473 j) +
    (8 : ℤ)  * ((jointFeatFast 151002101 j : ℤ) - jointFeatFast 134224089 j) +
    (61 : ℤ) * ((jointFeatFast 151002119 j : ℤ) - jointFeatFast 134224105 j) +
    (7 : ℤ)  * ((jointFeatFast 151002373 j : ℤ) - jointFeatFast 134224331 j) +
    (12 : ℤ) * ((jointFeatFast 151005953 j : ℤ) - jointFeatFast 134227513 j) == 0

private theorem b28Check2_eq_true : b28Check2 = true := by decide

private theorem b28Seeds2_targets : ∀ i : Fin 8,
    134217728 < b28Seeds2 i ∧ b28Seeds2 i % 2 = 1 ∧
    b28Seeds2 i < b28Targets2 i ∧ iterSyracuse 2 (b28Seeds2 i) = b28Targets2 i := by
  intro i
  fin_cases i
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep 134218185) = 150995459
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 134218185) (t := 100663639) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 100663639) (t := 150995459) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep 134218299) = 150995587
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 134218299) (t := 201327449) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 201327449) (t := 150995587) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep 134222283) = 151000069
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 134222283) (t := 201333425) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 201333425) (t := 151000069) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep 134222473) = 151000283
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 134222473) (t := 100666855) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 100666855) (t := 151000283) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep 134224089) = 151002101
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 134224089) (t := 100668067) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 100668067) (t := 151002101) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep 134224105) = 151002119
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 134224105) (t := 100668079) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 100668079) (t := 151002119) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep 134224331) = 151002373
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 134224331) (t := 201336497) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 201336497) (t := 151002373) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep 134227513) = 151005953
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 134227513) (t := 100670635) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 100670635) (t := 151005953) (by decide) (by decide)⟩

private def b28Seeds3 : Fin 8 → ℕ
  | 0 => 134228807 | 1 => 588558631 | 2 => 585343399 | 3 => 581081179
  | 4 => 551326985 | 5 => 543920073 | 6 => 142195623 | 7 => 157284169

private def b28Targets3 : Fin 8 → ℕ
  | 0 => 226511113 | 1 => 993192691 | 2 => 987766987 | 3 => 980574491
  | 4 => 930364289 | 5 => 917865125 | 6 => 239955115 | 7 => 265417037

private def b28Weights3 : Fin 8 → ℝ
  | 0 => 10329 | 1 => 3917 | 2 => 11859 | 3 => 15442 | 4 => 4417 | 5 => 4784 | 6 => 17612 | 7 => 30724

private def b28Check3 : Bool :=
  (List.finRange 14).all fun j =>
    (10329 : ℤ) * ((jointFeatFast 226511113 j : ℤ) - jointFeatFast 134228807 j) +
    (3917 : ℤ)  * ((jointFeatFast 993192691 j : ℤ) - jointFeatFast 588558631 j) +
    (11859 : ℤ) * ((jointFeatFast 987766987 j : ℤ) - jointFeatFast 585343399 j) +
    (15442 : ℤ) * ((jointFeatFast 980574491 j : ℤ) - jointFeatFast 581081179 j) +
    (4417 : ℤ)  * ((jointFeatFast 930364289 j : ℤ) - jointFeatFast 551326985 j) +
    (4784 : ℤ)  * ((jointFeatFast 917865125 j : ℤ) - jointFeatFast 543920073 j) +
    (17612 : ℤ) * ((jointFeatFast 239955115 j : ℤ) - jointFeatFast 142195623 j) +
    (30724 : ℤ) * ((jointFeatFast 265417037 j : ℤ) - jointFeatFast 157284169 j) == 0

private theorem b28Check3_eq_true : b28Check3 = true := by decide

private theorem b28Seeds3_targets : ∀ i : Fin 8,
    134217728 < b28Seeds3 i ∧ b28Seeds3 i % 2 = 1 ∧
    b28Seeds3 i < b28Targets3 i ∧ iterSyracuse 3 (b28Seeds3 i) = b28Targets3 i := by
  intro i
  fin_cases i
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep (syracuseStep 134228807)) = 226511113
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 134228807) (t := 201343211) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 201343211) (t := 302014817) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 302014817) (t := 226511113) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep (syracuseStep 588558631)) = 993192691
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 588558631) (t := 882837947) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 882837947) (t := 1324256921) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 1324256921) (t := 993192691) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep (syracuseStep 585343399)) = 987766987
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 585343399) (t := 878015099) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 878015099) (t := 1317022649) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 1317022649) (t := 987766987) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep (syracuseStep 581081179)) = 980574491
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 581081179) (t := 871621769) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 871621769) (t := 653716327) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 653716327) (t := 980574491) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep (syracuseStep 551326985)) = 930364289
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 551326985) (t := 413495239) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 413495239) (t := 620242859) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 620242859) (t := 930364289) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep (syracuseStep 543920073)) = 917865125
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 543920073) (t := 407940055) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 407940055) (t := 611910083) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 611910083) (t := 917865125) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep (syracuseStep 142195623)) = 239955115
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 142195623) (t := 213293435) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 213293435) (t := 319940153) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 319940153) (t := 239955115) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep (syracuseStep 157284169)) = 265417037
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 157284169) (t := 117963127) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 117963127) (t := 176944691) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 176944691) (t := 265417037) (by decide) (by decide)⟩

private def b28Seeds4 : Fin 8 → ℕ
  | 0 => 150063851 | 1 => 679047805 | 2 => 541911251 | 3 => 661369427
  | 4 => 774740551 | 5 => 835134035 | 6 => 780386939 | 7 => 550953939

private def b28Targets4 : Fin 8 → ℕ
  | 0 => 189924563 | 1 => 859419881 | 2 => 685856429 | 3 => 837045683
  | 4 => 980531011 | 5 => 1056966515 | 6 => 987677221 | 7 => 697301081

private def b28Weights4 : Fin 8 → ℝ
  | 0 => 2146 | 1 => 10370 | 2 => 3910 | 3 => 8552 | 4 => 4739 | 5 => 2294 | 6 => 5675 | 7 => 4577

private def b28Check4 : Bool :=
  (List.finRange 14).all fun j =>
    (2146 : ℤ)  * ((jointFeatFast 189924563 j : ℤ) - jointFeatFast 150063851 j) +
    (10370 : ℤ) * ((jointFeatFast 859419881 j : ℤ) - jointFeatFast 679047805 j) +
    (3910 : ℤ)  * ((jointFeatFast 685856429 j : ℤ) - jointFeatFast 541911251 j) +
    (8552 : ℤ)  * ((jointFeatFast 837045683 j : ℤ) - jointFeatFast 661369427 j) +
    (4739 : ℤ)  * ((jointFeatFast 980531011 j : ℤ) - jointFeatFast 774740551 j) +
    (2294 : ℤ)  * ((jointFeatFast 1056966515 j : ℤ) - jointFeatFast 835134035 j) +
    (5675 : ℤ)  * ((jointFeatFast 987677221 j : ℤ) - jointFeatFast 780386939 j) +
    (4577 : ℤ)  * ((jointFeatFast 697301081 j : ℤ) - jointFeatFast 550953939 j) == 0

private theorem b28Check4_eq_true : b28Check4 = true := by decide

private theorem b28Seeds4_targets : ∀ i : Fin 8,
    134217728 < b28Seeds4 i ∧ b28Seeds4 i % 2 = 1 ∧
    b28Seeds4 i < b28Targets4 i ∧ iterSyracuse 4 (b28Seeds4 i) = b28Targets4 i := by
  intro i
  fin_cases i
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep (syracuseStep (syracuseStep 150063851))) = 189924563
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 150063851) (t := 225095777) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 225095777) (t := 168821833) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 168821833) (t := 126616375) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 126616375) (t := 189924563) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep (syracuseStep (syracuseStep 679047805))) = 859419881
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 3) (s := 679047805) (t := 254642927) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 254642927) (t := 381964391) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 381964391) (t := 572946587) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 572946587) (t := 859419881) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep (syracuseStep (syracuseStep 541911251))) = 685856429
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 541911251) (t := 812866877) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 3) (s := 812866877) (t := 304825079) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 304825079) (t := 457237619) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 457237619) (t := 685856429) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep (syracuseStep (syracuseStep 661369427))) = 837045683
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 661369427) (t := 992054141) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 3) (s := 992054141) (t := 372020303) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 372020303) (t := 558030455) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 558030455) (t := 837045683) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep (syracuseStep (syracuseStep 774740551))) = 980531011
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 774740551) (t := 1162110827) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 1162110827) (t := 1743166241) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 1743166241) (t := 1307374681) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 1307374681) (t := 980531011) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep (syracuseStep (syracuseStep 835134035))) = 1056966515
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 835134035) (t := 1252701053) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 3) (s := 1252701053) (t := 469762895) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 469762895) (t := 704644343) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 704644343) (t := 1056966515) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep (syracuseStep (syracuseStep 780386939))) = 987677221
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 780386939) (t := 1170580409) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 1170580409) (t := 877935307) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 877935307) (t := 1316902961) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 2) (s := 1316902961) (t := 987677221) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by
      change syracuseStep (syracuseStep (syracuseStep (syracuseStep 550953939))) = 697301081
      rw [syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 550953939) (t := 826430909) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 3) (s := 826430909) (t := 309911591) (by decide) (by decide),
          syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 309911591) (t := 464867387) (by decide) (by decide)]
      exact syracuseStep_eq_of_two_pow_mul_63 (v := 1) (s := 464867387) (t := 697301081) (by decide) (by decide)⟩

/-- **Barrier `B-28` (`no_multi_step_joint_base2_base3_local_lyapunov_above_134m`):**
    for **every** horizon `k ∈ {1, 2, 3, 4}`, every `Monotone g : ℕ → ℝ`, and every linear
    weight vector `w : Fin 14 → ℝ` combining all 8 binary gap features and all 6 ternary Kummer
    features, there exists an odd `n > 134,217,728` failing strict decrease under `iterSyracuse k`:
    `jointBase2Base3LinearPot g w n ≤ jointBase2Base3LinearPot g w (iterSyracuse k n)`. -/
theorem no_multi_step_joint_base2_base3_local_lyapunov_above_134m
    (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (g : ℕ → ℝ) (hg : Monotone g) (w : Fin 14 → ℝ) :
    ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧
      jointBase2Base3LinearPot g w n ≤ jointBase2Base3LinearPot g w (iterSyracuse k n) := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl
  · exact no_one_step_joint_base2_base3_local_lyapunov_above_134m g hg w
  · refine eight_seed_linear_farkas_barrier 2 b28Seeds2 b28Targets2 b28Weights2 ?_ b28Seeds2_targets ?_ g hg w
    · intro i; fin_cases i <;> norm_num [b28Weights2]
    · intro j
      have hchk := b28Check2_eq_true
      unfold b28Check2 at hchk
      rw [List.all_eq_true] at hchk
      have hj := beq_iff_eq.mp (hchk j (List.mem_finRange j))
      have h_eq_s : ∀ i : Fin 8, jointRadixFeat14 (b28Seeds2 i) j = jointFeatFast (b28Seeds2 i) j := by
        intro i; fin_cases i <;> exact (jointFeatFast_eq (by decide) (by decide) j).symm
      have h_eq_t : ∀ i : Fin 8, jointRadixFeat14 (b28Targets2 i) j = jointFeatFast (b28Targets2 i) j := by
        intro i; fin_cases i <;> exact (jointFeatFast_eq (by decide) (by decide) j).symm
      simp_rw [h_eq_t, h_eq_s]
      simp only [Fin.sum_univ_eight, b28Weights2, b28Targets2, b28Seeds2]
      exact_mod_cast hj
  · refine eight_seed_linear_farkas_barrier 3 b28Seeds3 b28Targets3 b28Weights3 ?_ b28Seeds3_targets ?_ g hg w
    · intro i; fin_cases i <;> norm_num [b28Weights3]
    · intro j
      have hchk := b28Check3_eq_true
      unfold b28Check3 at hchk
      rw [List.all_eq_true] at hchk
      have hj := beq_iff_eq.mp (hchk j (List.mem_finRange j))
      have h_eq_s : ∀ i : Fin 8, jointRadixFeat14 (b28Seeds3 i) j = jointFeatFast (b28Seeds3 i) j := by
        intro i; fin_cases i <;> exact (jointFeatFast_eq (by decide) (by decide) j).symm
      have h_eq_t : ∀ i : Fin 8, jointRadixFeat14 (b28Targets3 i) j = jointFeatFast (b28Targets3 i) j := by
        intro i; fin_cases i <;> exact (jointFeatFast_eq (by decide) (by decide) j).symm
      simp_rw [h_eq_t, h_eq_s]
      simp only [Fin.sum_univ_eight, b28Weights3, b28Targets3, b28Seeds3]
      exact_mod_cast hj
  · refine eight_seed_linear_farkas_barrier 4 b28Seeds4 b28Targets4 b28Weights4 ?_ b28Seeds4_targets ?_ g hg w
    · intro i; fin_cases i <;> norm_num [b28Weights4]
    · intro j
      have hchk := b28Check4_eq_true
      unfold b28Check4 at hchk
      rw [List.all_eq_true] at hchk
      have hj := beq_iff_eq.mp (hchk j (List.mem_finRange j))
      have h_eq_s : ∀ i : Fin 8, jointRadixFeat14 (b28Seeds4 i) j = jointFeatFast (b28Seeds4 i) j := by
        intro i; fin_cases i <;> exact (jointFeatFast_eq (by decide) (by decide) j).symm
      have h_eq_t : ∀ i : Fin 8, jointRadixFeat14 (b28Targets4 i) j = jointFeatFast (b28Targets4 i) j := by
        intro i; fin_cases i <;> exact (jointFeatFast_eq (by decide) (by decide) j).symm
      simp_rw [h_eq_t, h_eq_s]
      simp only [Fin.sum_univ_eight, b28Weights4, b28Targets4, b28Seeds4]
      exact_mod_cast hj

section
open CollatzAnalytic.NoChristoffelCycles CollatzAnalytic.TwoSwapCutRotation

/-- **All-Word Base-3 Kummer Conservation (`mixed_word_base3_kummer_conservation`):**
    along any `H`-step `IsCollatzStep` word `(w, x)` with `A = onesTotal H w`,
    `2 * ∑_{t < H} base3Sum (x (t + 1)) = ∑_{t < H} base3Sum (x t) + A + 2 * ∑_{t < H} base3DoubleCarries (x (t + 1))`. -/
theorem mixed_word_base3_kummer_conservation (H : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (h_step : ∀ t < H, IsCollatzStep (w t) (x t) (x (t + 1))) :
    2 * ∑ t ∈ Finset.range H, base3Sum (x (t + 1)) =
      (∑ t ∈ Finset.range H, base3Sum (x t)) + onesTotal H w +
        2 * ∑ t ∈ Finset.range H, base3DoubleCarries (x (t + 1)) := by
  induction H with
  | zero => simp [onesTotal]
  | succ t ih =>
    have ih' := ih fun s hs => h_step s (Nat.lt_succ_of_lt hs)
    have hst := h_step t (Nat.lt_succ_self t)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, onesTotal_succ]
    cases hwt : w t
    · rw [hwt] at hst
      simp only [IsCollatzStep, Bool.false_eq_true, ↓reduceIte] at hst
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have hk := base3Sum_two_mul (x (t + 1))
      rw [hst.2] at hk
      omega
    · rw [hwt] at hst
      simp only [IsCollatzStep, ↓reduceIte] at hst ⊢
      have hodd : (x t) % 2 = 1 := Nat.odd_iff.mp hst.1
      have hdiv : x (t + 1) = (3 * x t + 1) / 2 := by omega
      have hk := odd_shortcut_base3_kummer_balance hodd
      rw [← hdiv] at hk
      omega

/-- **Joint Base-2 / Base-3 Exact Closed-Cycle Conservation (`joint_base2_base3_closed_cycle_conservation`):**
    for every `S`-periodic `IsCollatzStep` trajectory `(w, x)` (`x S = x 0`):
    1. **Base 2:** `unweightedBkCarrySum S w x = onesTotal S w + ∑_{t < S, w t} popcount (x t)`
    2. **Base 3:** `∑_{t < S} base3Sum (x t) = onesTotal S w + 2 * ∑_{t < S} base3DoubleCarries (x (t + 1))`. -/
theorem joint_base2_base3_closed_cycle_conservation (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (hcyc : x S = x 0) (h_step : ∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) :
    (unweightedBkCarrySum S w x =
      onesTotal S w + ∑ t ∈ Finset.range S, if w t then popcount (x t) else 0) ∧
    (∑ t ∈ Finset.range S, base3Sum (x t) =
      onesTotal S w + 2 * ∑ t ∈ Finset.range S, base3DoubleCarries (x (t + 1))) := by
  refine ⟨closed_cycle_exact_unweighted_carry_conservation S w x hcyc h_step, ?_⟩
  have hk := mixed_word_base3_kummer_conservation S w x h_step
  have hshift : ∑ t ∈ Finset.range S, base3Sum (x (t + 1)) =
      ∑ t ∈ Finset.range S, base3Sum (x t) := by
    cases S with
    | zero => simp
    | succ m =>
      have h2 := Finset.sum_range_succ (fun t => base3Sum (x t)) m
      have h3 : ∑ i ∈ Finset.range m, base3Sum (x (i + 1)) + base3Sum (x 0) =
          ∑ i ∈ Finset.range (m + 1), base3Sum (x i) := (Finset.sum_range_succ' (fun t => base3Sum (x t)) m).symm
      rw [Finset.sum_range_succ, hcyc]
      omega
  rw [hshift] at hk
  omega

/-! ### Phase 64 (Object #4 v3 / Attack B2 part 1): foil-complete joint `(2, 3)` cycle rigidity -/

/-- **Foil-Complete Joint `(2, 3)` Closed-Cycle Rigidity (`foil_complete_joint_23_cycle_rigidity`):**
    every `S`-periodic `IsCollatzStep` trajectory satisfies simultaneously
    (a) the exact binary carry law, (b) the exact ternary Kummer balance, and (c) odd-step ternary
    `2`-digit invariance, both in the map form `base3Count2 (3 * x t + 1) = base3Count2 (x t)` and
    in the trajectory form `base3Count2 (2 * x (t + 1)) = base3Count2 (x t)`. Law (b) alone
    survives the `3n - 1` foil (`B-20a`); (a) and (c) break it (`joint_23_foil_separation`). -/
theorem foil_complete_joint_23_cycle_rigidity (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (hcyc : x S = x 0) (h_step : ∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) :
    (unweightedBkCarrySum S w x =
      onesTotal S w + ∑ t ∈ Finset.range S, if w t then popcount (x t) else 0) ∧
    (∑ t ∈ Finset.range S, base3Sum (x t) =
      onesTotal S w + 2 * ∑ t ∈ Finset.range S, base3DoubleCarries (x (t + 1))) ∧
    (∀ t < S, w t = true →
      base3Count2 (3 * x t + 1) = base3Count2 (x t) ∧
      base3Count2 (2 * x (t + 1)) = base3Count2 (x t)) := by
  obtain ⟨h2, h3⟩ := joint_base2_base3_closed_cycle_conservation S w x hcyc h_step
  refine ⟨h2, h3, fun t ht hwt => ?_⟩
  have hst := h_step t ht
  rw [hwt] at hst
  simp only [IsCollatzStep, ↓reduceIte] at hst
  refine ⟨base3Count2_three_mul_add_one (x t), ?_⟩
  rw [hst.2]
  exact base3Count2_three_mul_add_one (x t)

/-- **Carry-Deficiency Cycle Exclusion (`carry_deficiency_cycle_exclusion`):** an `IsCollatzStep`
    word whose states violate the exact binary carry identity, or the ternary parity congruence
    `(∑_{t < S} base3Sum (x t)) % 2 = A % 2`, cannot close up into an `S`-periodic cycle. -/
theorem carry_deficiency_cycle_exclusion (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (h_step : ∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1)))
    (hviol : unweightedBkCarrySum S w x ≠
        onesTotal S w + ∑ t ∈ Finset.range S, (if w t then popcount (x t) else 0) ∨
      (∑ t ∈ Finset.range S, base3Sum (x t)) % 2 ≠ onesTotal S w % 2) :
    x S ≠ x 0 := by
  intro hcyc
  obtain ⟨h2, h3⟩ := joint_base2_base3_closed_cycle_conservation S w x hcyc h_step
  rcases hviol with h | h
  · exact h h2
  · omega

/-- **Foil Separation Theorem (`joint_23_foil_separation`):**
    * `3n - 1` shortcut cycle `5 → 7 → 10 → 5` (`S = 3`, `A = 2`): the ternary balance **holds**
      (`8 = 2 + 2 * 3`, `B-20a`), but the binary carry law fails (`8 ≠ 7`) and ternary `2`-digit
      invariance fails at `7 → 10` (`base3Count2 20 = 2 ≠ 1`);
    * `5n + 1` shortcut cycle `13 → 33 → 83 → 208 → 104 → 52 → 26 → 13` (`S = 7`, `A = 3`): the
      ternary balance fails (`33 ≠ 3 + 2 * 14 = 31`), the binary carry law fails (`10 ≠ 12`) and
      `2`-digit invariance fails at `13 → 33` (`base3Count2 66 = 1 ≠ 0`). -/
theorem joint_23_foil_separation :
    (base3Sum 5 + base3Sum 7 + base3Sum 10 =
      2 + 2 * (base3DoubleCarries 7 + base3DoubleCarries 10 + base3DoubleCarries 5)) ∧
    (syracuseCarries 5 + syracuseCarries 7 ≠ 2 + (popcount 5 + popcount 7)) ∧
    (base3Count2 (2 * 10) ≠ base3Count2 7) ∧
    (base3Sum 13 + base3Sum 33 + base3Sum 83 + base3Sum 208 + base3Sum 104 + base3Sum 52 +
        base3Sum 26 ≠
      3 + 2 * (base3DoubleCarries 33 + base3DoubleCarries 83 + base3DoubleCarries 208 +
        base3DoubleCarries 104 + base3DoubleCarries 52 + base3DoubleCarries 26 +
        base3DoubleCarries 13)) ∧
    (syracuseCarries 13 + syracuseCarries 33 + syracuseCarries 83 ≠
      3 + (popcount 13 + popcount 33 + popcount 83)) ∧
    (base3Count2 (2 * 33) ≠ base3Count2 13) := by
  have d5 := base3Sum_two_mul 5
  have d7 := base3Sum_two_mul 7
  have d10 := base3Sum_two_mul 10
  have d13 := base3Sum_two_mul 13
  have d26 := base3Sum_two_mul 26
  have d33 := base3Sum_two_mul 33
  have d52 := base3Sum_two_mul 52
  have d83 := base3Sum_two_mul 83
  have d104 := base3Sum_two_mul 104
  have d208 := base3Sum_two_mul 208
  norm_num [base3Sum_step, base3Sum_zero] at d5 d7 d10 d13 d26 d33 d52 d83 d104 d208
  refine ⟨?_, by decide, ?_, ?_, by decide, ?_⟩
  · norm_num [base3Sum_step, base3Sum_zero]
    omega
  · norm_num [base3Count2_step, base3Count2_zero]
  · norm_num [base3Sum_step, base3Sum_zero]
    omega
  · norm_num [base3Count2_step, base3Count2_zero]

end

/-- Explicit `> 2^27` non-vacuity witness for `B-28` (`k = 4` seed `150,063,851 ↦ 189,924,563`)
    and base-3 word Kummer balance along `134,217,755 → ...`. -/
example : 134217728 < b28Seeds4 0 ∧ b28Seeds4 0 % 2 = 1 ∧
    b28Seeds4 0 < b28Targets4 0 ∧ iterSyracuse 4 (b28Seeds4 0) = b28Targets4 0 :=
  b28Seeds4_targets 0

end
end CollatzSynthesis
