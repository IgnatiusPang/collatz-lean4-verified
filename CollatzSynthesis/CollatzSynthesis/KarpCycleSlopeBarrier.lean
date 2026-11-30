/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.RadixCorrelationEnergy
import CollatzAnalytic.KarpCycleDischarging

/-!
# Phase 80 Side B (`B-53`): Closed-Cycle Sliver, 14-Feature Radix + 24-State Kirchhoff Barrier

Proves that the closed-cycle slope `24727 / 15601` lies strictly inside the open archimedean
window `(log₂ 3, log₂(3 + 2^(-28)))` via `3 ^ 15601 < 2 ^ 24727` and Bernoulli-lifted
`2 ^ 24727 * (2 ^ 28) ^ 15601 < (3 * 2 ^ 28 + 1) ^ 15601`, and exhibits an exact 24-seed
Farkas–Kirchhoff dual certificate above `2 ^ 28` (`sum weights = 700,482,669,057`,
`sum weighted vals = 1,110,238,764,039`, `15601 * sumS = 24727 * sumA`) simultaneously
nullifying:
1. All `14` joint base-2 / base-3 local observables (`jointRadixFeat14`), AND
2. Every `24`-state finite-automaton Karp potential `φ : Fin 4 × Fin 3 × Bool → ℝ` indexing
   `((n % 8) / 2, n % 3, msbCarryBit n)` by exact Kirchhoff flow conservation (`∑ out - ∑ in = 0`).

Hence no additive linear-radix + 24-state Karp local potential `karpRadixPot w φ` can force
either side of `24727 / 15601` inside the closed-cycle slope sliver above `2 ^ 28` (`B-53`).
-/

namespace CollatzSynthesis.KarpCycleSlopeBarrier

open scoped BigOperators
open CollatzLean
open CollatzAnalytic.KarpCycleDischarging

/-! ## 1. 24-State Karp Automaton, Combined Potential & Fast Evaluators -/

/-- The 24-state finite Karp–Radix state `((n % 8) / 2, n % 3, 3n + 1 ≥ 2 ^ (bitLen n + 1))`. -/
def karpState24 (n : ℕ) : Fin 4 × Fin 3 × Bool :=
  (⟨(n % 8) / 2, by omega⟩, ⟨n % 3, by omega⟩,
    decide (2 ^ (CollatzLean.bitLen n + 1) ≤ 3 * n + 1))

/-- Fast fuel-bounded evaluator for `karpState24` using `bitLenFast64`. -/
def karpState24Fast (n : ℕ) : Fin 4 × Fin 3 × Bool :=
  (⟨(n % 8) / 2, by omega⟩, ⟨n % 3, by omega⟩,
    decide (2 ^ (CollatzLean.bitLenFast64 n + 1) ≤ 3 * n + 1))

lemma karpState24Fast_eq (n : ℕ) : karpState24Fast n = karpState24 n := by
  simp only [karpState24Fast, karpState24, CollatzLean.bitLenFast64_eq_bitLen]

/-- Combined 38-parameter Karp–Radix linear + finite-state local potential. -/
noncomputable def karpRadixPot (w : Fin 14 → ℝ) (φ : Fin 4 × Fin 3 × Bool → ℝ) (n : ℕ) : ℝ :=
  (∑ j : Fin 14, w j * (CollatzSynthesis.jointRadixFeat14 n j : ℝ)) + φ (karpState24 n)

private lemma karp_base3DoubleCarriesAux_zero_one :
    base3DoubleCarriesAux 1 0 = 0 := by
  rw [base3DoubleCarriesAux]
  simp [base3DoubleCarriesAux]

private theorem karp_base3DoubleCarriesFuel_eq :
    ∀ fuel k c : ℕ, k < 3 ^ fuel → c ≤ 1 →
      CollatzSynthesis.base3DoubleCarriesFuel (fuel + 2) c k = base3DoubleCarriesAux c k
  | 0, k, c, hk, hc => by
    have hk0 : k = 0 := by
      have : 3 ^ 0 = 1 := rfl
      omega
    subst hk0
    rcases Nat.eq_zero_or_pos c with rfl | hcpos
    · rw [CollatzSynthesis.base3DoubleCarriesFuel, base3DoubleCarriesAux]; simp
    · have hc1 : c = 1 := by omega
      subst hc1
      rw [CollatzSynthesis.base3DoubleCarriesFuel]
      simp only [Nat.zero_mod, Nat.mul_zero, Nat.zero_add, Nat.zero_div]
      rw [CollatzSynthesis.base3DoubleCarriesFuel]
      simp [karp_base3DoubleCarriesAux_zero_one]
  | fuel + 1, k, c, hk, hc => by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · rw [CollatzSynthesis.base3DoubleCarriesFuel, base3DoubleCarriesAux]; simp
      · have hc1 : c = 1 := by omega
        subst hc1
        rw [CollatzSynthesis.base3DoubleCarriesFuel]
        simp only [Nat.zero_mod, Nat.mul_zero, Nat.zero_add, Nat.zero_div]
        rw [CollatzSynthesis.base3DoubleCarriesFuel]
        simp [karp_base3DoubleCarriesAux_zero_one]
    · have hne : ¬ (k = 0 ∧ c = 0) := by omega
      have hdiv : k / 3 < 3 ^ fuel := by rw [Nat.pow_succ] at hk; omega
      have hnc : (2 * (k % 3) + c) / 3 ≤ 1 := by omega
      have ih := karp_base3DoubleCarriesFuel_eq fuel (k / 3) ((2 * (k % 3) + c) / 3) hdiv hnc
      rw [CollatzSynthesis.base3DoubleCarriesFuel, base3DoubleCarriesAux]
      simp only [hne, ↓reduceIte, ↓reduceDIte]
      rw [ih]

private lemma karp_base3Sum_eq_list_sum (n : ℕ) : base3Sum n = (base3Digits n).sum := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [base3Sum_step hn, base3Digits_step hn, List.sum_cons, ih (n / 3) (by omega)]

private def karpJointFeatFast (n : ℕ) (j : Fin 14) : ℕ :=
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
  | 13 => CollatzSynthesis.base3DoubleCarriesFuel 26 0 n

private lemma karpJointFeatFast_eq {n : ℕ} (hodd : n % 2 = 1) (hlt : n < 2 ^ 32) (j : Fin 14) :
    karpJointFeatFast n j = CollatzSynthesis.jointRadixFeat14 n j := by
  have h3 : n < 3 ^ 24 := by
    have h2 : (2 : ℕ) ^ 32 = 4294967296 := by decide
    have h3v : (3 : ℕ) ^ 24 = 282429536481 := by decide
    omega
  have hd3 := base3DigitsFuel_eq_base3Digits 24 n h3
  have hop : oddPart n = n := by rw [oddPart]; simp [hodd]
  have hne : n ≠ 0 := by omega
  fin_cases j <;> simp only [karpJointFeatFast, CollatzSynthesis.jointRadixFeat14]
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
  · rw [CollatzSynthesis.base3Count2_eq_list_count, hd3]
  · rw [karp_base3Sum_eq_list_sum, hd3]
  · unfold base3DoubleCarries
    exact karp_base3DoubleCarriesFuel_eq 24 n 0 h3 (by decide)

/-! ## 2. Closed-Cycle Sliver Window Bounds (`24727 / 15601 ∈ (log₂ 3, log₂(3 + 2^(-28)))`) -/

private lemma pow_succ_first_order (a : ℕ) :
    ∀ m : ℕ, 1 ≤ m → a ^ m + m * a ^ (m - 1) ≤ (a + 1) ^ m
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := pow_succ_first_order a (m + 1) (by omega)
    have hmul : (a ^ (m + 1) + (m + 1) * a ^ m) * (a + 1) ≤ (a + 1) ^ (m + 1) * (a + 1) :=
      Nat.mul_le_mul_right (a + 1) ih
    have hexp : a ^ (m + 2) + (m + 2) * a ^ (m + 1) ≤
        (a ^ (m + 1) + (m + 1) * a ^ m) * (a + 1) := by
      have hid1 : a ^ (m + 2) = a ^ (m + 1) * a := by rw [pow_succ]
      have hid2 : a ^ (m + 1) = a ^ m * a := by rw [pow_succ]
      calc
        a ^ (m + 2) + (m + 2) * a ^ (m + 1)
            ≤ a ^ (m + 2) + (m + 2) * a ^ (m + 1) + (m + 1) * a ^ m := Nat.le_add_right _ _
        _ = (a ^ (m + 1) + (m + 1) * a ^ m) * (a + 1) := by
          rw [hid1, hid2]
          ring
    calc
      a ^ (m + 2) + (m + 2) * a ^ (m + 1)
          ≤ (a ^ (m + 1) + (m + 1) * a ^ m) * (a + 1) := hexp
      _ ≤ (a + 1) ^ (m + 1) * (a + 1) := hmul
      _ = (a + 1) ^ (m + 2) := by rw [← pow_succ]

/-- `log₂ 3 < 24727 / 15601`. -/
theorem b53_slope_gt_log2_3 : (3 : ℕ) ^ 15601 < 2 ^ 24727 := by
  set_option exponentiation.threshold 32768 in decide

private theorem b53_bernoulli_step : (2 : ℕ) ^ 24755 < (3 * 2 ^ 28 + 15601) * 3 ^ 15600 := by
  set_option exponentiation.threshold 32768 in decide

/-- `24727 / 15601 < log₂(3 + 2^(-28))` via Bernoulli first-order lifting. -/
theorem b53_slope_lt_cycle_cap_28 :
    (2 : ℕ) ^ 24727 * (2 ^ 28) ^ 15601 < (3 * 2 ^ 28 + 1) ^ 15601 := by
  have h1 : (2 : ℕ) ^ 24727 * 2 ^ 28 = 2 ^ 24755 := by rw [← pow_add]
  have h2 : (2 : ℕ) ^ 24727 * (2 ^ 28) ^ 15601 = (2 ^ 24755) * (2 ^ 28) ^ 15600 := by
    have hsplit : (2 ^ 28) ^ 15601 = 2 ^ 28 * (2 ^ 28) ^ 15600 := by rw [pow_succ']
    rw [hsplit, ← mul_assoc, h1]
  have hpow_pos : 0 < (2 ^ 28) ^ 15600 := Nat.pow_pos (by decide)
  have hstep : (2 : ℕ) ^ 24755 * (2 ^ 28) ^ 15600 <
      ((3 * 2 ^ 28 + 15601) * 3 ^ 15600) * (2 ^ 28) ^ 15600 :=
    Nat.mul_lt_mul_of_pos_right b53_bernoulli_step hpow_pos
  have h3pow : 3 ^ 15600 * (2 ^ 28) ^ 15600 = (3 * 2 ^ 28) ^ 15600 := by rw [← mul_pow]
  have h3succ : (3 * 2 ^ 28) ^ 15601 = (3 * 2 ^ 28) * (3 * 2 ^ 28) ^ 15600 := by rw [pow_succ']
  have hbern := pow_succ_first_order (3 * 2 ^ 28) 15601 (by decide)
  have hrhs_eq : (3 * 2 ^ 28 + 15601) * 3 ^ 15600 * (2 ^ 28) ^ 15600 =
      (3 * 2 ^ 28) ^ 15601 + 15601 * (3 * 2 ^ 28) ^ (15601 - 1) := by
    have hm1 : 15601 - 1 = 15600 := rfl
    rw [hm1, mul_assoc, h3pow, add_mul, h3succ]
  rw [h2]
  exact lt_of_lt_of_le (by rwa [hrhs_eq] at hstep) hbern

/-! ## 3. Exact 24-Seed Farkas–Kirchhoff Witness Certificate (`> 2 ^ 28`) -/

def b53Seeds (i : Fin 24) : ℕ :=
  match i.1 with
  | 0  => 1386333539 | 1  => 1594302089 | 2  => 1138528381 | 3  => 969565295
  | 4  => 935285489  | 5  => 403313735  | 6  => 1253033945 | 7  => 892786661
  | 8  => 501987145  | 9  => 737455319  | 10 => 1508746607 | 11 => 719424067
  | 12 => 547698251  | 13 => 787615159  | 14 => 510720059  | 15 => 824518315
  | 16 => 294000199  | 17 => 457189547  | 18 => 975414557  | 19 => 292183723
  | 20 => 509412439  | 21 => 1163396759 | 22 => 532903265  | 23 => 1257100157
  | _  => 0

def b53Targets (i : Fin 24) : ℕ :=
  match i.1 with
  | 0  => 2079500309 | 1  => 1195726567 | 2  => 426948143  | 3  => 1454347943
  | 4  => 701464117  | 5  => 604970603  | 6  => 939775459  | 7  => 167397499
  | 8  => 376490359  | 9  => 1106182979 | 10 => 2263119911 | 11 => 1079136101
  | 12 => 821547377  | 13 => 1181422739 | 14 => 766080089  | 15 => 1236777473
  | 16 => 441000299  | 17 => 685784321  | 18 => 365780459  | 19 => 438275585
  | 20 => 764118659  | 21 => 1745095139 | 22 => 399677449  | 23 => 471412559
  | _  => 0

def b53Vals (i : Fin 24) : ℕ :=
  match i.1 with
  | 0  => 1 | 1  => 2 | 2  => 3 | 3  => 1 | 4  => 2 | 5  => 1 | 6  => 2 | 7  => 4
  | 8  => 2 | 9  => 1 | 10 => 1 | 11 => 1 | 12 => 1 | 13 => 1 | 14 => 1 | 15 => 1
  | 16 => 1 | 17 => 1 | 18 => 3 | 19 => 1 | 20 => 1 | 21 => 1 | 22 => 2 | 23 => 3
  | _  => 0

def b53Weights (i : Fin 24) : ℕ :=
  match i.1 with
  | 0  => 2093326774  | 1  => 43828474704 | 2  => 81508973292 | 3  => 15229274328
  | 4  => 81508973292 | 5  => 50238519059 | 6  => 25222766550 | 7  => 803565438
  | 8  => 22251207079 | 9  => 40545993164 | 10 => 14067111423 | 11 => 23342650354
  | 12 => 99859705540 | 13 => 11168520091 | 14 => 46925384097 | 15 => 1880116196
  | 16 => 43828474704 | 17 => 23342650354 | 18 => 1289761336  | 19 => 803565438
  | 20 => 11082686988 | 21 => 14067111423 | 22 => 22251207079 | 23 => 23342650354
  | _  => 0

private def b53SeedsTupleOk : Bool :=
  (List.finRange 24).all fun i =>
    decide (2 ^ 28 < b53Seeds i) &&
    decide (b53Seeds i < 2 ^ 31) &&
    decide (b53Targets i < 2 ^ 32) &&
    decide (b53Seeds i % 2 = 1) &&
    decide (b53Targets i % 2 = 1) &&
    decide (2 ^ b53Vals i * b53Targets i = 3 * b53Seeds i + 1) &&
    decide (1 ≤ b53Weights i)

private lemma b53SeedsTupleOk_true : b53SeedsTupleOk = true := by
  decide

lemma b53_seeds_spec (i : Fin 24) :
    2 ^ 28 < b53Seeds i ∧ b53Seeds i < 2 ^ 31 ∧ b53Targets i < 2 ^ 32 ∧
      b53Seeds i % 2 = 1 ∧ b53Targets i % 2 = 1 ∧
      CollatzLean.syracuseVal (b53Seeds i) = b53Vals i ∧
      CollatzLean.syracuseStep (b53Seeds i) = b53Targets i ∧ 1 ≤ b53Weights i := by
  have h := (List.all_eq_true.mp b53SeedsTupleOk_true) i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, h7⟩
  · unfold CollatzLean.syracuseVal
    rw [← h6, val2_two_pow_mul_odd (b53Vals i) (b53Targets i) h5]
  · unfold CollatzLean.syracuseStep
    rw [← h6, CollatzAnalytic.KarpCycleDischarging.oddPart_two_pow_mul_odd (b53Vals i) (b53Targets i) h5]

private def b53Feat14CheckAll : Bool :=
  (List.finRange 14).all fun j =>
    ((List.finRange 24).foldl
      (fun acc i => acc + (b53Weights i : ℤ) *
        ((karpJointFeatFast (b53Targets i) j : ℤ) - karpJointFeatFast (b53Seeds i) j)) 0) == 0

private lemma b53Feat14CheckAll_true : b53Feat14CheckAll = true := by
  decide

private lemma foldl_finRange_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma sum_fin_eq_finRange {n : ℕ} (f : Fin n → ℤ) :
    (∑ i : Fin n, f i) = ((List.finRange n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, List.finRange_succ, List.map_cons, List.map_map,
      List.sum_cons, ih (fun i => f i.succ)]
    rfl

lemma b53_feat14_sum_zero (j : Fin 14) :
    ∑ i : Fin 24, (b53Weights i : ℤ) *
      ((CollatzSynthesis.jointRadixFeat14 (b53Targets i) j : ℤ) -
        CollatzSynthesis.jointRadixFeat14 (b53Seeds i) j) = 0 := by
  have hcheck := (List.all_eq_true.mp b53Feat14CheckAll_true) j (List.mem_finRange j)
  rw [beq_iff_eq, foldl_finRange_eq_sum, zero_add] at hcheck
  have hsum : ∑ i : Fin 24, (b53Weights i : ℤ) *
        ((karpJointFeatFast (b53Targets i) j : ℤ) - karpJointFeatFast (b53Seeds i) j) = 0 := by
    rw [sum_fin_eq_finRange]
    exact hcheck
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs := b53_seeds_spec i
  rw [karpJointFeatFast_eq hs.2.2.2.1 (by have := hs.2.1; omega),
      karpJointFeatFast_eq hs.2.2.2.2.1 hs.2.2.1]

private def b53KirchhoffCheckAll : Bool :=
  (List.finRange 4).all fun a =>
    (List.finRange 3).all fun b =>
      [false, true].all fun c =>
        ((List.finRange 24).foldl
          (fun acc i => acc + (b53Weights i : ℤ) *
            ((if karpState24Fast (b53Targets i) == (a, b, c) then (1 : ℤ) else 0) -
              (if karpState24Fast (b53Seeds i) == (a, b, c) then (1 : ℤ) else 0))) 0) == 0

private lemma b53KirchhoffCheckAll_true : b53KirchhoffCheckAll = true := by
  decide

lemma b53_kirchhoff_flow_zero (q : Fin 4 × Fin 3 × Bool) :
    ∑ i : Fin 24, (b53Weights i : ℤ) *
      ((if karpState24 (b53Targets i) = q then (1 : ℤ) else 0) -
        (if karpState24 (b53Seeds i) = q then (1 : ℤ) else 0)) = 0 := by
  rcases q with ⟨a, b, c⟩
  have h1 := (List.all_eq_true.mp b53KirchhoffCheckAll_true) a (List.mem_finRange a)
  have h2 := (List.all_eq_true.mp h1) b (List.mem_finRange b)
  have h3 := (List.all_eq_true.mp h2) c (by cases c <;> simp)
  rw [beq_iff_eq, foldl_finRange_eq_sum, zero_add] at h3
  have hsum : ∑ i : Fin 24, (b53Weights i : ℤ) *
      ((if karpState24Fast (b53Targets i) == (a, b, c) then (1 : ℤ) else 0) -
        (if karpState24Fast (b53Seeds i) == (a, b, c) then (1 : ℤ) else 0)) = 0 := by
    rw [sum_fin_eq_finRange]
    exact h3
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [karpState24Fast_eq (b53Targets i), karpState24Fast_eq (b53Seeds i)]
  simp

lemma b53_weighted_pot_sum_zero (w : Fin 14 → ℝ) (φ : Fin 4 × Fin 3 × Bool → ℝ) :
    ∑ i : Fin 24, (b53Weights i : ℝ) *
      (karpRadixPot w φ (b53Targets i) - karpRadixPot w φ (b53Seeds i)) = 0 := by
  have hf : ∀ j : Fin 14,
      ∑ i : Fin 24, (b53Weights i : ℝ) *
        ((CollatzSynthesis.jointRadixFeat14 (b53Targets i) j : ℝ) -
          CollatzSynthesis.jointRadixFeat14 (b53Seeds i) j) = 0 := by
    intro j
    have hz : ((∑ i : Fin 24, (b53Weights i : ℤ) *
        ((CollatzSynthesis.jointRadixFeat14 (b53Targets i) j : ℤ) -
          CollatzSynthesis.jointRadixFeat14 (b53Seeds i) j) : ℤ) : ℝ) = 0 := by
      rw [b53_feat14_sum_zero j]; rfl
    push_cast at hz
    exact hz
  have hk : ∑ i : Fin 24, (b53Weights i : ℝ) *
      (φ (karpState24 (b53Targets i)) - φ (karpState24 (b53Seeds i))) = 0 := by
    have hsplit : ∀ i : Fin 24,
        φ (karpState24 (b53Targets i)) - φ (karpState24 (b53Seeds i)) =
          ∑ q : Fin 4 × Fin 3 × Bool, φ q *
            ((if karpState24 (b53Targets i) = q then (1 : ℝ) else 0) -
              (if karpState24 (b53Seeds i) = q then (1 : ℝ) else 0)) := by
      intro i
      have hlhs : ∀ s : Fin 4 × Fin 3 × Bool,
          ∑ q : Fin 4 × Fin 3 × Bool, φ q * (if s = q then (1 : ℝ) else 0) = φ s := by
        intro s
        simp [mul_ite]
      simp_rw [mul_sub, Finset.sum_sub_distrib, hlhs]
    simp_rw [hsplit, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ => ?_
    have hq_int : ((∑ i : Fin 24, (b53Weights i : ℤ) *
        ((if karpState24 (b53Targets i) = q then (1 : ℤ) else 0) -
          (if karpState24 (b53Seeds i) = q then (1 : ℤ) else 0)) : ℤ) : ℝ) = 0 := by
      rw [b53_kirchhoff_flow_zero q]; rfl
    have hq_real : ∑ i : Fin 24, (b53Weights i : ℝ) *
        ((if karpState24 (b53Targets i) = q then (1 : ℝ) else 0) -
          (if karpState24 (b53Seeds i) = q then (1 : ℝ) else 0)) = 0 := by
      simpa using hq_int
    have hpull : ∑ i : Fin 24, (b53Weights i : ℝ) * (φ q *
        ((if karpState24 (b53Targets i) = q then (1 : ℝ) else 0) -
          (if karpState24 (b53Seeds i) = q then (1 : ℝ) else 0))) =
        φ q * ∑ i : Fin 24, (b53Weights i : ℝ) *
          ((if karpState24 (b53Targets i) = q then (1 : ℝ) else 0) -
            (if karpState24 (b53Seeds i) = q then (1 : ℝ) else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpull, hq_real, mul_zero]
  have hpot_split : ∀ i : Fin 24,
      (b53Weights i : ℝ) * (karpRadixPot w φ (b53Targets i) - karpRadixPot w φ (b53Seeds i)) =
        (∑ j : Fin 14, w j * ((b53Weights i : ℝ) *
          ((CollatzSynthesis.jointRadixFeat14 (b53Targets i) j : ℝ) -
            CollatzSynthesis.jointRadixFeat14 (b53Seeds i) j))) +
        (b53Weights i : ℝ) * (φ (karpState24 (b53Targets i)) - φ (karpState24 (b53Seeds i))) := by
    intro i
    unfold karpRadixPot
    rw [add_sub_add_comm, mul_add, ← Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hpot_split, Finset.sum_add_distrib]
  rw [hk, add_zero, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum, hf j, mul_zero]

private lemma b53_weight_slope_exact :
    15601 * (∑ i : Fin 24, b53Weights i * b53Vals i) = 24727 * (∑ i : Fin 24, b53Weights i) := by
  decide

lemma b53_weighted_drift_sum_zero :
    ∑ i : Fin 24, (b53Weights i : ℝ) * (15601 * (b53Vals i : ℝ) - 24727) = 0 := by
  have heq : ((15601 * ∑ i : Fin 24, b53Weights i * b53Vals i : ℕ) : ℝ) =
      ((24727 * ∑ i : Fin 24, b53Weights i : ℕ) : ℝ) := by
    rw [b53_weight_slope_exact]
  push_cast at heq
  have hrewrite :
      ∑ i : Fin 24, (b53Weights i : ℝ) * (15601 * (b53Vals i : ℝ) - 24727) =
        15601 * ∑ i : Fin 24, (b53Weights i : ℝ) * (b53Vals i : ℝ) -
          24727 * ∑ i : Fin 24, (b53Weights i : ℝ) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by ring
    · refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-! ## 4. Main Barrier Theorem (`B-53`) & Non-Vacuity Above `2^27` -/

/-- **Barrier `B-53` (`karp_cycle_slope_kirchhoff_barrier`):**
1. The rational slope `24727 / 15601` lies **strictly inside** `(log₂ 3, log₂(3 + 2^(-28)))`
   (`3 ^ 15601 < 2 ^ 24727` and `2 ^ 24727 * (2 ^ 28) ^ 15601 < (3 * 2 ^ 28 + 1) ^ 15601`), so a
   closed cycle at ratio `S / A = 24727 / 15601` obeys both closed-cycle archimedean clamps.
2. Yet for **every** 14-feature joint `(2, 3)` linear weight `w` and **every** 24-state Karp
   finite-automaton potential `φ : Fin 4 × Fin 3 × Bool → ℝ`, the exact 24-seed positive integer
   Farkas–Kirchhoff dual certificate above `2 ^ 28` defeats **both** strict lower-slope and
   strict upper-slope local discharging (`≤ 24727` and `≥ 24727`). -/
theorem karp_cycle_slope_kirchhoff_barrier :
    ((3 : ℕ) ^ 15601 < 2 ^ 24727 ∧
      (2 : ℕ) ^ 24727 * (2 ^ 28) ^ 15601 < (3 * 2 ^ 28 + 1) ^ 15601) ∧
    (∀ (w : Fin 14 → ℝ) (φ : Fin 4 × Fin 3 × Bool → ℝ),
      (∃ n : ℕ, 2 ^ 28 < n ∧ n % 2 = 1 ∧
        15601 * (CollatzLean.syracuseVal n : ℝ) +
          (karpRadixPot w φ (CollatzLean.syracuseStep n) - karpRadixPot w φ n) ≤ 24727) ∧
      (∃ n : ℕ, 2 ^ 28 < n ∧ n % 2 = 1 ∧
        24727 ≤ 15601 * (CollatzLean.syracuseVal n : ℝ) +
          (karpRadixPot w φ (CollatzLean.syracuseStep n) - karpRadixPot w φ n))) := by
  refine ⟨⟨b53_slope_gt_log2_3, b53_slope_lt_cycle_cap_28⟩, fun w φ => ?_⟩
  have hsum_zero :
      ∑ i : Fin 24, (b53Weights i : ℝ) *
        (15601 * (CollatzLean.syracuseVal (b53Seeds i) : ℝ) - 24727 +
          (karpRadixPot w φ (CollatzLean.syracuseStep (b53Seeds i)) -
            karpRadixPot w φ (b53Seeds i))) = 0 := by
    have hcongr :
        ∑ i : Fin 24, (b53Weights i : ℝ) *
          (15601 * (CollatzLean.syracuseVal (b53Seeds i) : ℝ) - 24727 +
            (karpRadixPot w φ (CollatzLean.syracuseStep (b53Seeds i)) -
              karpRadixPot w φ (b53Seeds i))) =
        (∑ i : Fin 24, (b53Weights i : ℝ) * (15601 * (b53Vals i : ℝ) - 24727)) +
          ∑ i : Fin 24, (b53Weights i : ℝ) *
            (karpRadixPot w φ (b53Targets i) - karpRadixPot w φ (b53Seeds i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs := b53_seeds_spec i
      rw [hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1]
      ring
    rw [hcongr, b53_weighted_drift_sum_zero, b53_weighted_pot_sum_zero, zero_add]
  have hwpos : ∀ i : Fin 24, (0 : ℝ) < (b53Weights i : ℝ) := fun i => by
    exact_mod_cast (b53_seeds_spec i).2.2.2.2.2.2.2
  constructor
  · by_contra hnone
    have hgt : ∀ i : Fin 24, 0 < (b53Weights i : ℝ) *
        (15601 * (CollatzLean.syracuseVal (b53Seeds i) : ℝ) - 24727 +
          (karpRadixPot w φ (CollatzLean.syracuseStep (b53Seeds i)) -
            karpRadixPot w φ (b53Seeds i))) := by
      intro i
      have hs := b53_seeds_spec i
      have hbad : ¬ (15601 * (CollatzLean.syracuseVal (b53Seeds i) : ℝ) +
          (karpRadixPot w φ (CollatzLean.syracuseStep (b53Seeds i)) -
            karpRadixPot w φ (b53Seeds i)) ≤ 24727) :=
        fun hle => hnone ⟨b53Seeds i, hs.1, hs.2.2.2.1, hle⟩
      have hdiff_pos : 0 < 15601 * (CollatzLean.syracuseVal (b53Seeds i) : ℝ) - 24727 +
          (karpRadixPot w φ (CollatzLean.syracuseStep (b53Seeds i)) -
            karpRadixPot w φ (b53Seeds i)) := by
        linarith [not_le.mp hbad]
      exact mul_pos (hwpos i) hdiff_pos
    have hpos : 0 < ∑ i : Fin 24, (b53Weights i : ℝ) *
        (15601 * (CollatzLean.syracuseVal (b53Seeds i) : ℝ) - 24727 +
          (karpRadixPot w φ (CollatzLean.syracuseStep (b53Seeds i)) -
            karpRadixPot w φ (b53Seeds i))) :=
      Finset.sum_pos (fun i _ => hgt i) ⟨0, Finset.mem_univ _⟩
    linarith
  · by_contra hnone
    have hlt : ∀ i : Fin 24, (b53Weights i : ℝ) *
        (15601 * (CollatzLean.syracuseVal (b53Seeds i) : ℝ) - 24727 +
          (karpRadixPot w φ (CollatzLean.syracuseStep (b53Seeds i)) -
            karpRadixPot w φ (b53Seeds i))) < 0 := by
      intro i
      have hs := b53_seeds_spec i
      have hbad : ¬ (24727 ≤ 15601 * (CollatzLean.syracuseVal (b53Seeds i) : ℝ) +
          (karpRadixPot w φ (CollatzLean.syracuseStep (b53Seeds i)) -
            karpRadixPot w φ (b53Seeds i))) :=
        fun hge => hnone ⟨b53Seeds i, hs.1, hs.2.2.2.1, hge⟩
      have hdiff_neg : 15601 * (CollatzLean.syracuseVal (b53Seeds i) : ℝ) - 24727 +
          (karpRadixPot w φ (CollatzLean.syracuseStep (b53Seeds i)) -
            karpRadixPot w φ (b53Seeds i)) < 0 := by
        linarith [not_le.mp hbad]
      exact mul_neg_of_pos_of_neg (hwpos i) hdiff_neg
    have hneg : ∑ i : Fin 24, (b53Weights i : ℝ) *
        (15601 * (CollatzLean.syracuseVal (b53Seeds i) : ℝ) - 24727 +
          (karpRadixPot w φ (CollatzLean.syracuseStep (b53Seeds i)) -
            karpRadixPot w φ (b53Seeds i))) < 0 :=
      Finset.sum_neg (fun i _ => hlt i) ⟨0, Finset.mem_univ _⟩
    linarith

/-- Non-vacuity above `2^27`: the first active `B-53` witness satisfies `2^27 < 2^28 < 1386333539`,
`syracuseVal = 1`, `syracuseStep = 2079500309`, and the two-sided sliver holds strictly. -/
example :
    2 ^ 27 < b53Seeds 0 ∧ 2 ^ 28 < b53Seeds 0 ∧ b53Seeds 0 % 2 = 1 ∧
      CollatzLean.syracuseVal (b53Seeds 0) = 1 ∧
      CollatzLean.syracuseStep (b53Seeds 0) = 2079500309 ∧
      (3 : ℕ) ^ 15601 < 2 ^ 24727 := by
  have hs := b53_seeds_spec 0
  have hpow : (2 : ℕ) ^ 27 < 2 ^ 28 := by decide
  exact ⟨lt_trans hpow hs.1, hs.1, hs.2.2.2.1,
    hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, karp_cycle_slope_kirchhoff_barrier.1.1⟩

end CollatzSynthesis.KarpCycleSlopeBarrier

#print axioms CollatzSynthesis.KarpCycleSlopeBarrier.karp_cycle_slope_kirchhoff_barrier
