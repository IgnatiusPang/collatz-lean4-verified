import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import CollatzAnalytic.NoTwoSwapCycles
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.QuasiBalancedKSwap
import CollatzAnalytic.CircularKSwapPigeonhole
import CollatzAnalytic.QuasiBalancedRhinGap
import CollatzAnalytic.UnconditionalTwoSwapCycles
import CollatzAnalytic.NoThreeSwapDefect2Cycles

/-!
# Unified Multi-Regime `k`-Swap Closure (`UnifiedKSwapClosure.lean`, Phase 54)

Consolidates small-period `m ≤ 26` exclusion (`S ≤ 52`), finite kernel bridges (`[53, S₀)`),
`(c[7], c[8])` and `(c[9], c[10])` unimodular wedges, and Rhin / Phase-49/52 Padé tail cutoffs into
two master all-`S` closure theorems over **all** periods `S : ℕ`:

## Premise Check Recorded Before Implementation
- `NoTwoSwapCycles.lambda7_gt` gives `485 * log 2 - 306 * log 3 > 1020 / 10^6`, yielding
  `(c[7], c[8])` factor `1018 / 10^6` (rather than `329 / 100000`).
- Pure zero-`decide` admissibility at `S₀ = 53` (`IsZeroDecideWedgeAdmissible`) covers
  `(1, ≤ 26)`, `(2, ≤ 9)`, `(3, ≤ 3)`, and `(4, 0)`.
- Hybrid admissibility (`S₀ ∈ [53, 85]` with `[53, S₀)` checked by kernel `decide`) extends this to
  `(3, ≤ 6)` (`S₀ = 67`), `(4, ≤ 4)` (`S₀ = 77`), and `(5, 0)` (`S₀ = 66`) under `IsWedgeAdmissible`,
  and — with `h_rhin` completely removed via `(c[9], c[10])` + `k_swap_unconditional_gap` — also
  closes **`(5, ≤ 1)`** (`S₀ = 76`) and **`(6, 0)`** (`S₀ = 85`) under `IsUnconditionalAdmissible`!

## Main Results
1. **`ceil_add_floor_pred_mul_div` & `ceil_le_sub_pred_mul_div`:** Exact identity
   `(S + k - 1) / k + (k - 1) * S / k = S` and monotonicity in `S₀ ≤ S`.
2. **`IsZeroDecideWedgeAdmissible`, `IsWedgeAdmissible`, & `IsUnconditionalAdmissible`:**
   Verified across `wedge_admissible_regimes` and `unconditional_admissible_regimes`.
3. **`admissible_k_swap_gap_ge_53` & `unconditional_admissible_k_swap_gap_ge_53`:**
   All-`S ≥ 53` gap closures (parameterized Rhin vs 100% unconditional).
4. **`k_swap_all_S_closed` & `k_swap_all_S_closed_unconditional`:** Unified closure simultaneously
   covering universal `k = 2`, rotated `(k, D_rot)`, and unrotated circular `(k, D₀)` modes for ALL `S : ℕ`.
-/

namespace CollatzAnalytic.UnifiedKSwapClosure

open scoped BigOperators
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.NoTwoSwapCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.QuasiBalancedKSwap
open CollatzAnalytic.CircularKSwapPigeonhole
open CollatzAnalytic.QuasiBalancedRhinGap
open CollatzAnalytic.UnconditionalTwoSwapCycles
open CollatzAnalytic.NoThreeSwapDefect2Cycles

/-!
## 1. Exact Ceiling Identity `(S + k - 1) / k + (k - 1) * S / k = S`
-/

/-- Exact `ℕ` complementarity between `⌈S / k⌉` and `⌊(k - 1) * S / k⌋` for every `k ≥ 1`. -/
theorem ceil_add_floor_pred_mul_div {S k : ℕ} (hk : 1 ≤ k) :
    (S + k - 1) / k + (k - 1) * S / k = S := by
  set W := (k - 1) * S / k
  set q := S / k
  set r := S % k
  have h_dm : k * q + r = S := Nat.div_add_mod S k
  have hr_lt : r < k := Nat.mod_lt S hk
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hS_eq : S = q * k := by linarith
    have h1 : (S + k - 1) / k = q := by
      rw [hS_eq, show q * k + k - 1 = (k - 1) + q * k by omega,
          Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (by omega), zero_add]
    have h2 : W = (k - 1) * q := by
      dsimp [W]
      rw [hS_eq, ← mul_assoc, Nat.mul_div_cancel _ hk]
    rw [h1, h2, hS_eq]
    nlinarith [Nat.sub_add_cancel hk]
  · have h1 : (S + k - 1) / k = q + 1 := by
      have h_num1 : S + k - 1 = (r - 1) + (q + 1) * k := by
        rw [add_mul, one_mul, mul_comm q k]
        omega
      rw [h_num1, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (by omega), zero_add]
    have h2 : W = (k - 1) * q + r - 1 := by
      dsimp [W]
      have h_ge1 : 1 ≤ (k - 1) * q + r := by omega
      have h_num2 : (k - 1) * S = (k - r) + ((k - 1) * q + r - 1) * k := by
        zify [hk, hr_pos, h_ge1, le_of_lt hr_lt] at h_dm ⊢
        nlinarith
      rw [h_num2, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (by omega), zero_add]
    rw [h1, h2]
    have h_ge1 : 1 ≤ (k - 1) * q + r := by omega
    zify [hk, h_ge1] at h_dm ⊢
    nlinarith

/-- Monotone ceiling lower bound: for `1 ≤ k` and `S₀ ≤ S`,
`(S₀ + k - 1) / k ≤ S - (k - 1) * S / k`. -/
lemma ceil_le_sub_pred_mul_div {S S₀ k : ℕ} (hk : 1 ≤ k) (hS : S₀ ≤ S) :
    (S₀ + k - 1) / k ≤ S - (k - 1) * S / k := by
  have h_ceil_mono : (S₀ + k - 1) / k ≤ (S + k - 1) / k := Nat.div_le_div_right (by omega)
  have h_eq := ceil_add_floor_pred_mul_div (S := S) hk
  omega

/-- Convenience specialization at `S₀ = 53`. -/
lemma ceil53_le_sub_pred_mul_div {S k : ℕ} (hk : 1 ≤ k) (hS : 53 ≤ S) :
    (53 + k - 1) / k ≤ S - (k - 1) * S / k :=
  ceil_le_sub_pred_mul_div hk hS

/-!
## 2. Decidable Admissibility Predicates & All-`S ≥ 53` Gap Closures
-/

/-- Largest `A < S` with `3 ^ A < 2 ^ S`. -/
def maxAUnder (S : ℕ) : ℕ :=
  (List.range S).foldl (fun acc a => if 3 ^ a < 2 ^ S then a else acc) 0

/-- Decidable finite-interval certificate verifying `k * 3^(D₀ + 1) * 2^((k - 1) * S / k) < 2^S - 3^A`
for every `S ∈ [53, S₀)` at the tightest exponent `A = maxAUnder S`. -/
def exactBridgeCheck (k D₀ S₀ : ℕ) : Bool :=
  (List.range (S₀ - 53)).all (fun i =>
    let S := i + 53
    let A := maxAUnder S
    decide (1 ≤ A ∧ 3 ^ A < 2 ^ S ∧ 2 ^ S ≤ 3 ^ (A + 1) ∧
      k * 3 ^ (D₀ + 1) * 2 ^ ((k - 1) * S / k) < 2 ^ S - 3 ^ A))

/-- Soundness of `exactBridgeCheck k D₀ S₀ = true` for all `53 ≤ S < S₀` and `1 ≤ A` with `3^A < 2^S`. -/
theorem exactBridgeCheck_sound {k D₀ S₀ S A : ℕ}
    (hS_lo : 53 ≤ S) (hS_hi : S < S₀) (_hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S)
    (h_chk : exactBridgeCheck k D₀ S₀ = true) :
    k * 3 ^ (D₀ + 1) * 2 ^ ((k - 1) * S / k) < 2 ^ S - 3 ^ A := by
  have hall := List.all_eq_true.mp h_chk (S - 53) (List.mem_range.mpr (by omega))
  have hS_eq : S - 53 + 53 = S := by omega
  simp only [hS_eq, decide_eq_true_eq] at hall
  obtain ⟨_, _, _, h_gap⟩ := hall
  set A_max := maxAUnder S
  have hA_le : A ≤ A_max := by
    by_contra h_gt
    push Not at h_gt
    have hpow : 3 ^ (A_max + 1) ≤ 3 ^ A := Nat.pow_le_pow_right (by norm_num) h_gt
    omega
  have h3_le : 3 ^ A ≤ 3 ^ A_max := Nat.pow_le_pow_right (by norm_num) hA_le
  omega

/-- Zero-`decide` `S₀ = 53` admissibility (using true `(c[7], c[8])` factor `1018 / 10^6`). -/
def IsZeroDecideWedgeAdmissible (k D₀ : ℕ) : Prop :=
  1 ≤ k ∧
  1000000 * (k * 3 ^ (D₀ + 1)) < 1018 * 2 ^ ((53 + k - 1) / k) ∧
  rhinKSwapCutoff k D₀ ≤ 1538

/-- Hybrid Rhin-1538 admissibility with verified finite bridge `[53, S₀)`. -/
def IsWedgeAdmissible (k D₀ : ℕ) : Prop :=
  ∃ S₀ : ℕ, 53 ≤ S₀ ∧ S₀ ≤ 1538 ∧
    1 ≤ k ∧
    exactBridgeCheck k D₀ S₀ = true ∧
    1000000 * (k * 3 ^ (D₀ + 1)) < 1018 * 2 ^ ((S₀ + k - 1) / k) ∧
    rhinKSwapCutoff k D₀ ≤ 1538

/-- 100% Unconditional admissibility (eliminates `h_rhin` via `(c[9], c[10])` and
`unconditionalKSwapCutoff k D₀ ≤ 75235`). -/
def IsUnconditionalAdmissible (k D₀ : ℕ) : Prop :=
  ∃ S₀ : ℕ, 53 ≤ S₀ ∧ S₀ ≤ 1538 ∧
    1 ≤ k ∧
    exactBridgeCheck k D₀ S₀ = true ∧
    1000000 * (k * 3 ^ (D₀ + 1)) < 1018 * 2 ^ ((S₀ + k - 1) / k) ∧
    100000000 * (k * 3 ^ (D₀ + 1)) < 1818 * 2 ^ (min 100 ((1538 + k - 1) / k)) ∧
    unconditionalKSwapCutoff k D₀ ≤ 75235

private lemma exactBridgeCheck_mono_D {k D₁ D₂ S₀ : ℕ} (hD : D₁ ≤ D₂)
    (h_chk : exactBridgeCheck k D₂ S₀ = true) :
    exactBridgeCheck k D₁ S₀ = true := by
  unfold exactBridgeCheck at h_chk ⊢
  rw [List.all_eq_true] at h_chk ⊢
  intro i hi
  have hi' := h_chk i hi
  simp only [decide_eq_true_eq] at hi' ⊢
  refine ⟨hi'.1, hi'.2.1, hi'.2.2.1, ?_⟩
  have h3 : 3 ^ (D₁ + 1) ≤ 3 ^ (D₂ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_le : k * 3 ^ (D₁ + 1) * 2 ^ ((k - 1) * (i + 53) / k) ≤
      k * 3 ^ (D₂ + 1) * 2 ^ ((k - 1) * (i + 53) / k) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k h3)
  exact lt_of_le_of_lt h_le hi'.2.2.2

/-- Monotonicity of `IsWedgeAdmissible` in `D₀`. -/
lemma isWedgeAdmissible_mono_D {k D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) (h : IsWedgeAdmissible k D₂) :
    IsWedgeAdmissible k D₁ := by
  rcases h with ⟨S₀, h53, h1538, hk, hchk, hc7, hcut⟩
  have h3 : 3 ^ (D₁ + 1) ≤ 3 ^ (D₂ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc7' : 1000000 * (k * 3 ^ (D₁ + 1)) < 1018 * 2 ^ ((S₀ + k - 1) / k) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left k h3)) hc7
  have hcut' : rhinKSwapCutoff k D₁ ≤ 1538 := by
    unfold rhinKSwapCutoff at hcut ⊢; nlinarith
  exact ⟨S₀, h53, h1538, hk, exactBridgeCheck_mono_D hD hchk, hc7', hcut'⟩

/-- Monotonicity of `IsUnconditionalAdmissible` in `D₀`. -/
lemma isUnconditionalAdmissible_mono_D {k D₁ D₂ : ℕ} (hD : D₁ ≤ D₂)
    (h : IsUnconditionalAdmissible k D₂) :
    IsUnconditionalAdmissible k D₁ := by
  rcases h with ⟨S₀, h53, h1538, hk, hchk, hc7, hc9, hcut⟩
  have h3 : 3 ^ (D₁ + 1) ≤ 3 ^ (D₂ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc7' : 1000000 * (k * 3 ^ (D₁ + 1)) < 1018 * 2 ^ ((S₀ + k - 1) / k) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left k h3)) hc7
  have hc9' : 100000000 * (k * 3 ^ (D₁ + 1)) < 1818 * 2 ^ (min 100 ((1538 + k - 1) / k)) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left k h3)) hc9
  have hcut' : unconditionalKSwapCutoff k D₁ ≤ 75235 := by
    unfold unconditionalKSwapCutoff at hcut ⊢
    rcases le_max_iff.mp (le_rfl : max 23603 (100 * k * (k + D₂ + 27)) ≤ max 23603 (100 * k * (k + D₂ + 27))) with _
    have h_mul : 100 * k * (k + D₁ + 27) ≤ 100 * k * (k + D₂ + 27) := by nlinarith
    omega
  exact ⟨S₀, h53, h1538, hk, exactBridgeCheck_mono_D hD hchk, hc7', hc9', hcut'⟩

/-- Zero-`decide` `(c[7], c[8])` regimes at `S₀ = 53` (`1 ≤ k ≤ 4`). -/
theorem zero_decide_wedge_regimes :
    (∀ D₀ ≤ 26, IsZeroDecideWedgeAdmissible 1 D₀) ∧
    (∀ D₀ ≤ 9, IsZeroDecideWedgeAdmissible 2 D₀) ∧
    (∀ D₀ ≤ 3, IsZeroDecideWedgeAdmissible 3 D₀) ∧
    IsZeroDecideWedgeAdmissible 4 0 := by
  have mono : ∀ {k D₁ D₂ : ℕ}, D₁ ≤ D₂ →
      IsZeroDecideWedgeAdmissible k D₂ → IsZeroDecideWedgeAdmissible k D₁ := by
    intro k D₁ D₂ hD ⟨hk, hc7, hcut⟩
    have h3 : 3 ^ (D₁ + 1) ≤ 3 ^ (D₂ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨hk, lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left k h3)) hc7, ?_⟩
    unfold rhinKSwapCutoff at hcut ⊢; nlinarith
  have h1 : IsZeroDecideWedgeAdmissible 1 26 := by
    unfold IsZeroDecideWedgeAdmissible rhinKSwapCutoff; decide
  have h2 : IsZeroDecideWedgeAdmissible 2 9 := by
    unfold IsZeroDecideWedgeAdmissible rhinKSwapCutoff; decide
  have h3 : IsZeroDecideWedgeAdmissible 3 3 := by
    unfold IsZeroDecideWedgeAdmissible rhinKSwapCutoff; decide
  have h4 : IsZeroDecideWedgeAdmissible 4 0 := by
    unfold IsZeroDecideWedgeAdmissible rhinKSwapCutoff; decide
  exact ⟨fun _ hD => mono hD h1, fun _ hD => mono hD h2, fun _ hD => mono hD h3, h4⟩

/-- Hybrid Rhin-1538 regimes verified via endpoint certificate + monotonicity:
`(1, ≤ 26)`, `(2, ≤ 9)`, `(3, ≤ 6)`, `(4, ≤ 4)`, and `(5, 0)`. -/
theorem wedge_admissible_regimes :
    (∀ D₀ ≤ 26, IsWedgeAdmissible 1 D₀) ∧
    (∀ D₀ ≤ 9, IsWedgeAdmissible 2 D₀) ∧
    (∀ D₀ ≤ 6, IsWedgeAdmissible 3 D₀) ∧
    (∀ D₀ ≤ 4, IsWedgeAdmissible 4 D₀) ∧
    IsWedgeAdmissible 5 0 := by
  have h1 : IsWedgeAdmissible 1 26 :=
    ⟨53, by decide, by decide, by decide, by rfl, by decide, by unfold rhinKSwapCutoff; decide⟩
  have h2 : IsWedgeAdmissible 2 9 :=
    ⟨53, by decide, by decide, by decide, by rfl, by decide, by unfold rhinKSwapCutoff; decide⟩
  have h3 : IsWedgeAdmissible 3 6 :=
    ⟨67, by decide, by decide, by decide, by decide, by decide, by unfold rhinKSwapCutoff; decide⟩
  have h4 : IsWedgeAdmissible 4 4 :=
    ⟨77, by decide, by decide, by decide, by decide, by decide, by unfold rhinKSwapCutoff; decide⟩
  have h5 : IsWedgeAdmissible 5 0 :=
    ⟨66, by decide, by decide, by decide, by decide, by decide, by unfold rhinKSwapCutoff; decide⟩
  exact ⟨fun _ hD => isWedgeAdmissible_mono_D hD h1,
         fun _ hD => isWedgeAdmissible_mono_D hD h2,
         fun _ hD => isWedgeAdmissible_mono_D hD h3,
         fun _ hD => isWedgeAdmissible_mono_D hD h4, h5⟩

/-- 100% Unconditional regimes verified via endpoint certificate + monotonicity (zero Rhin axiom!):
`(1, ≤ 26)`, `(2, ≤ 9)`, `(3, ≤ 6)`, `(4, ≤ 4)`, `(5, ≤ 1)`, and `(6, 0)`. -/
theorem unconditional_admissible_regimes :
    (∀ D₀ ≤ 26, IsUnconditionalAdmissible 1 D₀) ∧
    (∀ D₀ ≤ 9, IsUnconditionalAdmissible 2 D₀) ∧
    (∀ D₀ ≤ 6, IsUnconditionalAdmissible 3 D₀) ∧
    (∀ D₀ ≤ 4, IsUnconditionalAdmissible 4 D₀) ∧
    (∀ D₀ ≤ 1, IsUnconditionalAdmissible 5 D₀) ∧
    IsUnconditionalAdmissible 6 0 := by
  have h1 : IsUnconditionalAdmissible 1 26 :=
    ⟨53, by decide, by decide, by decide, by rfl, by decide, by decide,
      by unfold unconditionalKSwapCutoff; decide⟩
  have h2 : IsUnconditionalAdmissible 2 9 :=
    ⟨53, by decide, by decide, by decide, by rfl, by decide, by decide,
      by unfold unconditionalKSwapCutoff; decide⟩
  have h3 : IsUnconditionalAdmissible 3 6 :=
    ⟨67, by decide, by decide, by decide, by decide, by decide, by decide,
      by unfold unconditionalKSwapCutoff; decide⟩
  have h4 : IsUnconditionalAdmissible 4 4 :=
    ⟨77, by decide, by decide, by decide, by decide, by decide, by decide,
      by unfold unconditionalKSwapCutoff; decide⟩
  have h5 : IsUnconditionalAdmissible 5 1 :=
    ⟨76, by decide, by decide, by decide, by decide, by decide, by decide,
      by unfold unconditionalKSwapCutoff; decide⟩
  have h6 : IsUnconditionalAdmissible 6 0 :=
    ⟨85, by decide, by decide, by decide, by decide, by decide, by decide,
      by unfold unconditionalKSwapCutoff; decide⟩
  exact ⟨fun _ hD => isUnconditionalAdmissible_mono_D hD h1,
         fun _ hD => isUnconditionalAdmissible_mono_D hD h2,
         fun _ hD => isUnconditionalAdmissible_mono_D hD h3,
         fun _ hD => isUnconditionalAdmissible_mono_D hD h4,
         fun _ hD => isUnconditionalAdmissible_mono_D hD h5, h6⟩

/-- Parameterized Rhin-14 gap theorem (`53 ≤ S`) for ANY `IsWedgeAdmissible k D₀`. -/
theorem admissible_k_swap_gap_ge_53 {k D₀ S A : ℕ}
    (h_adm : IsWedgeAdmissible k D₀)
    (hS : 53 ≤ S) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S)
    {C mu : ℝ} (hC : (1 : ℝ) / 10 ^ 15 ≤ C) (hmu : mu ≤ 14)
    (h_rhin : ∀ S' A' : ℕ, 800 ≤ S' → 3 ^ A' < 2 ^ S' →
      C * (S' : ℝ) ^ (-mu) ≤ (S' : ℝ) * Real.log 2 - (A' : ℝ) * Real.log 3) :
    k * 3 ^ (D₀ + 1) * 2 ^ ((k - 1) * S / k) < 2 ^ S - 3 ^ A := by
  rcases h_adm with ⟨S₀, h53, h1538, hk, h_chk, h_c7, h_cut⟩
  rcases lt_or_ge S S₀ with h_fin | h_geS0
  · exact exactBridgeCheck_sound hS h_fin hA h_lt h_chk
  · rcases lt_or_ge S 1538 with h_mid | h_tail
    · have h_sh : (k - 1) * S / k + (S₀ + k - 1) / k ≤ S := by
        have hc := ceil_le_sub_pred_mul_div hk h_geS0
        have hW : (k - 1) * S / k ≤ S :=
          Nat.div_le_of_le_mul (Nat.mul_le_mul_right S (Nat.sub_le k 1))
        omega
      exact k_swap_c7_wedge_gap h_mid hA h_lt h_sh h_c7
    · exact k_swap_rhin_gap hk (le_trans h_cut h_tail) h_lt hC hmu (h_rhin S A (by omega) h_lt)

/-- **100% Unconditional Gap Theorem (`53 ≤ S`) for ANY `IsUnconditionalAdmissible k D₀`:**
Chains `[53, S₀)` (`exactBridgeCheck`) → `[S₀, 1538)` (`(c[7], c[8])`) → `[1538, 75235)`
(`(c[9], c[10])`) → `[75235, ∞)` (`k_swap_unconditional_gap`) with ZERO Rhin hypothesis. -/
theorem unconditional_admissible_k_swap_gap_ge_53 {k D₀ S A : ℕ}
    (h_adm : IsUnconditionalAdmissible k D₀)
    (hS : 53 ≤ S) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S) :
    k * 3 ^ (D₀ + 1) * 2 ^ ((k - 1) * S / k) < 2 ^ S - 3 ^ A := by
  rcases h_adm with ⟨S₀, h53, h1538, hk, h_chk, h_c7, h_c9, h_cut⟩
  rcases lt_or_ge S S₀ with h_fin | h_geS0
  · exact exactBridgeCheck_sound hS h_fin hA h_lt h_chk
  · rcases lt_or_ge S 1538 with h_mid | h_ge1538
    · have h_sh : (k - 1) * S / k + (S₀ + k - 1) / k ≤ S := by
        have hc := ceil_le_sub_pred_mul_div hk h_geS0
        have hW : (k - 1) * S / k ≤ S :=
          Nat.div_le_of_le_mul (Nat.mul_le_mul_right S (Nat.sub_le k 1))
        omega
      exact k_swap_c7_wedge_gap h_mid hA h_lt h_sh h_c7
    · rcases lt_or_ge S 75235 with h_c9_rng | h_tail
      · have h_sh : (k - 1) * S / k + min 100 ((1538 + k - 1) / k) ≤ S := by
          have hc := ceil_le_sub_pred_mul_div hk h_ge1538
          have hm : min 100 ((1538 + k - 1) / k) ≤ (1538 + k - 1) / k := min_le_right _ _
          have hW : (k - 1) * S / k ≤ S :=
            Nat.div_le_of_le_mul (Nat.mul_le_mul_right S (Nat.sub_le k 1))
          omega
        exact k_swap_c9_wedge_gap h_c9_rng hA h_lt h_sh h_c9
      · exact k_swap_unconditional_gap hk (le_trans h_cut h_tail) h_lt

/-!
## 3. Master All-`S` Unified Obstruction Sum-Types & Theorems
-/

/-- Unified Rhin-parameterized witness bundling discrepancy-free `k = 2` (`IsCircularTwoSwap`)
and arbitrary `IsWedgeAdmissible k D₀` rotated swap chains. -/
inductive KSwapObstructionMode (S r : ℕ) (w : ℕ → Bool) : Prop where
  | twoSwapUniversal (p1 p2 : ℕ)
      (h2sw : IsCircularTwoSwap S p1 p2 w (fun n => w (n + r))) :
      KSwapObstructionMode S r w
  | quasiBalanced (k D₀ t₀ : ℕ) (p : ℕ → ℕ) (f : ℕ → (ℕ → Bool))
      (h_adm : IsWedgeAdmissible k D₀)
      (hS_2k : 2 * k ≤ S)
      (hf0 : f 0 = fun idx => w (t₀ + idx))
      (hfk : f k = fun idx => w (t₀ + r + idx))
      (h_disc : HasUpperDiscrepancy S (onesTotal S (f 0)) D₀ (f 0))
      (hp0 : p 0 = 0)
      (hp_sep : ∀ i, i + 1 < k → p i + 1 < p (i + 1))
      (hp_top : p (k - 1) ≤ (k - 1) * S / k)
      (h_swaps : ∀ i < k, IsSingleAdjSwapOn S (p i) (f i) (f (i + 1))) :
      KSwapObstructionMode S r w

/-- **Master Unified Rhin-Parameterized Closure (`k_swap_all_S_closed`, ALL `S : ℕ`):**
Simultaneously closes `k = 2` universal, `(1, ≤ 26)`, `(2, ≤ 9)`, `(3, ≤ 6)`, `(4, ≤ 4)`, and `(5, 0)`
under `Odd (x n) → 2^27 < x n` and `h_rhin` above `800`. -/
theorem k_swap_all_S_closed
    (S r : ℕ)
    (x : ℕ → ℕ)
    (hx_odd_floor : ∀ n, Odd (x n) → 2 ^ 27 < x n)
    (hx_pos : ∀ n, 1 ≤ x n)
    (h_per_x : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool)
    (h_per_w : ∀ n, w (n + S) = w n)
    (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (h_mode : KSwapObstructionMode S r w)
    {C mu : ℝ} (hC : (1 : ℝ) / 10 ^ 15 ≤ C) (_hmu_nn : 0 ≤ mu) (hmu_le : mu ≤ 14)
    (h_rhin : ∀ S' A' : ℕ, 800 ≤ S' → 3 ^ A' < 2 ^ S' →
      C * (S' : ℝ) ^ (-mu) ≤ (S' : ℝ) * Real.log 2 - (A' : ℝ) * Real.log 3) :
    False := by
  rcases h_mode with
    ⟨p1, p2, h2sw⟩ |
    ⟨k, D₀, t₀, p, f, h_adm, hS_2k, hf0, hfk, h_disc, hp0, hp_sep, hp_top, h_swaps⟩
  · exact no_periodic_two_swap_cycle_unconditional S p1 p2 r x hx_odd_floor hx_pos h_per_x w h_step h2sw
  · have hk : 1 ≤ k := h_adm.choose_spec.2.2.1
    have hS2 : 2 ≤ S := by omega
    have hsw0 := h_swaps 0 hk
    rw [hp0, hf0] at hsw0
    rcases le_or_gt S 52 with hS_le_52 | hS_gt_52
    · have hw_mod : ∀ n, w n = w (n % S) := by
        intro n
        have h_mul : ∀ q_idx rem, w (rem + q_idx * S) = w rem := by
          intro q_idx rem; induction q_idx with
          | zero => simp
          | succ q_idx ih => rw [Nat.succ_mul, ← add_assoc, h_per_w, ih]
        conv_lhs => rw [(Nat.div_add_mod n S).symm, mul_comm, add_comm]
        exact h_mul (n / S) (n % S)
      have h_has_tf : (∃ idx < S, w idx = true) ∧ (∃ idx < S, w idx = false) := by
        rcases hsw0.2.2 with ⟨ht, hf, _, _⟩ | ⟨hf, ht, _, _⟩
        · exact ⟨⟨(t₀ + 0) % S, Nat.mod_lt _ (by omega), (hw_mod _).symm.trans ht⟩,
                 ⟨(t₀ + 1) % S, Nat.mod_lt _ (by omega), (hw_mod _).symm.trans hf⟩⟩
        · exact ⟨⟨(t₀ + 1) % S, Nat.mod_lt _ (by omega), (hw_mod _).symm.trans ht⟩,
                 ⟨(t₀ + 0) % S, Nat.mod_lt _ (by omega), (hw_mod _).symm.trans hf⟩⟩
      obtain ⟨hx_all, _⟩ := periodic_cycle_le_52_trivial hS2 hS_le_52 x hx_pos h_per_x w h_per_w
        h_step h_has_tf.1 h_has_tf.2
      obtain ⟨idx, _, hwk⟩ := h_has_tf.1
      have hst := h_step idx
      simp only [IsCollatzStep, hwk, ↓reduceIte] at hst
      have hfl := hx_odd_floor idx hst.1
      rcases hx_all idx with h1 | h2 <;> omega
    · set A := onesTotal S (f 0)
      let xu := fun idx => x (t₀ + idx)
      let xv := fun idx => x (t₀ + r + idx)
      have h_eq_u := collatz_block_eq_wordC S (f 0) xu (fun idx _ => by
        rw [hf0]; simpa [xu, add_assoc] using h_step (t₀ + idx))
      have h_eq_v := collatz_block_eq_wordC S (f k) xv (fun idx _ => by
        rw [hfk]; simpa [xv, add_assoc] using h_step (t₀ + r + idx))
      rw [show xu S = xu 0 by simpa [xu] using h_per_x t₀] at h_eq_u
      rw [show xv S = xv 0 by simpa [xv] using h_per_x (t₀ + r)] at h_eq_v
      have h_tot_inv : ∀ j ≤ k, onesTotal S (f j) = onesTotal S (f 0) := by
        intro j hj; induction j with
        | zero => rfl
        | succ j ih =>
          have hj_lt : j < k := Nat.lt_of_succ_le hj
          exact (onesTotal_eq_of_swap (h_swaps j hj_lt)).trans (ih (le_of_lt hj_lt))
      rw [h_tot_inv k le_rfl] at h_eq_v
      have hA_pos : 1 ≤ A := by
        unfold A onesTotal
        rcases hsw0.2.2 with ⟨h0, _, _, _⟩ | ⟨_, h1, _, _⟩
        · exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            by rw [hf0]; exact h0⟩⟩
        · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            by rw [hf0]; exact h1⟩⟩
      have hCu_pos : 1 ≤ wordC S (f 0) := by
        unfold wordC
        rcases hsw0.2.2 with ⟨h0, _, _, _⟩ | ⟨_, h1, _, _⟩
        · refine le_trans ?_
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 0 < S)))
          have h0' : f 0 0 = true := by rw [hf0]; exact h0
          simp only [h0', ↓reduceIte]
          exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
        · refine le_trans ?_
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 1 < S)))
          have h1' : f 0 1 = true := by rw [hf0]; exact h1
          simp only [h1', ↓reduceIte]
          exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
      have h_pow_lt : 3 ^ A < 2 ^ S := by
        have hxu_pos : 0 < xu 0 := hx_pos _
        have h_mul : 3 ^ A * xu 0 < 2 ^ S * xu 0 := by
          calc 3 ^ A * xu 0 < 3 ^ A * xu 0 + wordC S (f 0) := Nat.lt_add_of_pos_right hCu_pos
            _ = 2 ^ S * xu 0 := h_eq_u.symm
        exact (Nat.mul_lt_mul_right hxu_pos).mp h_mul
      have hW_lt : (k - 1) * S / k + 1 < S := by
        have hc := ceil_add_floor_pred_mul_div (S := S) hk
        have h_ceil_ge2 : 2 ≤ (S + k - 1) / k := by
          apply (Nat.le_div_iff_mul_le hk).mpr
          omega
        omega
      have hDu : (2 ^ S - 3 ^ A) * xu 0 = wordC S (f 0) := by
        change 2 ^ S * xu 0 = 3 ^ A * xu 0 + wordC S (f 0) at h_eq_u
        rw [Nat.sub_mul]
        omega
      have hDv : (2 ^ S - 3 ^ A) * xv 0 = wordC S (f k) := by
        change 2 ^ S * xv 0 = 3 ^ A * xv 0 + wordC S (f k) at h_eq_v
        rw [Nat.sub_mul]
        omega
      have h_gap := admissible_k_swap_gap_ge_53 h_adm (by omega : 53 ≤ S) hA_pos h_pow_lt
        hC hmu_le h_rhin
      exact no_quasi_balanced_k_swap_cycle hk hW_lt hA_pos h_pow_lt p f rfl h_disc
        hp0 hp_sep hp_top h_swaps (xu 0) (xv 0) hDu hDv h_gap

/-- Unified 100% unconditional witness bundling `k = 2` universal, rotated `IsUnconditionalAdmissible`,
and unrotated circular `IsUnconditionalAdmissible k (2 * D₀ + 1)`. -/
inductive KSwapUnconditionalMode (S r : ℕ) (w : ℕ → Bool) : Prop where
  | twoSwapUniversal (p1 p2 : ℕ)
      (h2sw : IsCircularTwoSwap S p1 p2 w (fun n => w (n + r))) :
      KSwapUnconditionalMode S r w
  | rotatedQuasiBalanced (k D₀ t₀ : ℕ) (p : ℕ → ℕ) (f : ℕ → (ℕ → Bool))
      (h_adm : IsUnconditionalAdmissible k D₀)
      (hS_2k : 2 * k ≤ S)
      (hf0 : f 0 = fun idx => w (t₀ + idx))
      (hfk : f k = fun idx => w (t₀ + r + idx))
      (h_disc : HasUpperDiscrepancy S (onesTotal S (f 0)) D₀ (f 0))
      (hp0 : p 0 = 0)
      (hp_sep : ∀ i, i + 1 < k → p i + 1 < p (i + 1))
      (hp_top : p (k - 1) ≤ (k - 1) * S / k)
      (h_swaps : ∀ i < k, IsSingleAdjSwapOn S (p i) (f i) (f (i + 1))) :
      KSwapUnconditionalMode S r w
  | circularQuasiBalanced (k D₀ : ℕ) (q : ℕ → ℕ)
      (hcsw : IsCircularKSwap S k q w (fun n => w (n + r)))
      (h_disc : HasUpperDiscrepancy S (onesTotal S w) D₀ w)
      (h_adm : IsUnconditionalAdmissible k (2 * D₀ + 1)) :
      KSwapUnconditionalMode S r w

private lemma per_mod_eq_local {S : ℕ} (_hS : 1 ≤ S) (w : ℕ → Bool) (h_per : ∀ n, w (n + S) = w n) :
    ∀ n, w n = w (n % S) := by
  intro n
  have h_mul : ∀ q_idx rem, w (rem + q_idx * S) = w rem := by
    intro q_idx rem; induction q_idx with
    | zero => simp
    | succ q_idx ih => rw [Nat.succ_mul, ← add_assoc, h_per, ih]
  conv_lhs => rw [(Nat.div_add_mod n S).symm, mul_comm, add_comm]
  exact h_mul (n / S) (n % S)

/-- **Master 100% Unconditional All-`S` Closure (`k_swap_all_S_closed_unconditional`):**
With ZERO Rhin hypothesis and ZERO `2^27` floor assumption (only `∃ n, 2 < x n`), every
`KSwapUnconditionalMode S r w` cycle is eliminated across ALL `S : ℕ` — covering `k = 2` universal,
rotated `(1, ≤ 26), (2, ≤ 9), (3, ≤ 6), (4, ≤ 4), (5, ≤ 1), (6, 0)`, and circular
`(1, ≤ 12), (2, ≤ 4), (3, ≤ 2), (4, ≤ 1), (5, 0)`. -/
theorem k_swap_all_S_closed_unconditional
    (S r : ℕ)
    (x : ℕ → ℕ)
    (hx_nontriv : ∃ n, 2 < x n)
    (hx_pos : ∀ n, 1 ≤ x n)
    (h_per_x : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool)
    (h_per_w : ∀ n, w (n + S) = w n)
    (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (h_mode : KSwapUnconditionalMode S r w) :
    False := by
  rcases h_mode with
    ⟨p1, p2, h2sw⟩ |
    ⟨k, D₀, t₀, p, f, h_adm, hS_2k, hf0, hfk, h_disc, hp0, hp_sep, hp_top, h_swaps⟩ |
    ⟨k, D₀, q, hcsw, h_disc, h_adm⟩
  · have h_triv := (periodic_two_swap_cycle_classification S p1 p2 r x hx_pos h_per_x w h_step h2sw).2
    obtain ⟨n, hn⟩ := hx_nontriv
    rcases h_triv n with h1 | h2 <;> omega
  · have hk : 1 ≤ k := h_adm.choose_spec.2.2.1
    have hS2 : 2 ≤ S := by omega
    have hsw0 := h_swaps 0 hk
    rw [hp0, hf0] at hsw0
    rcases le_or_gt S 52 with hS_le_52 | hS_gt_52
    · have hw_mod := per_mod_eq_local (by omega) w h_per_w
      have h_has_tf : (∃ idx < S, w idx = true) ∧ (∃ idx < S, w idx = false) := by
        rcases hsw0.2.2 with ⟨ht, hf, _, _⟩ | ⟨hf, ht, _, _⟩
        · exact ⟨⟨(t₀ + 0) % S, Nat.mod_lt _ (by omega), (hw_mod _).symm.trans ht⟩,
                 ⟨(t₀ + 1) % S, Nat.mod_lt _ (by omega), (hw_mod _).symm.trans hf⟩⟩
        · exact ⟨⟨(t₀ + 1) % S, Nat.mod_lt _ (by omega), (hw_mod _).symm.trans ht⟩,
                 ⟨(t₀ + 0) % S, Nat.mod_lt _ (by omega), (hw_mod _).symm.trans hf⟩⟩
      obtain ⟨hx_all, _⟩ := periodic_cycle_le_52_trivial hS2 hS_le_52 x hx_pos h_per_x w h_per_w
        h_step h_has_tf.1 h_has_tf.2
      obtain ⟨n, hn⟩ := hx_nontriv
      rcases hx_all n with h1 | h2 <;> omega
    · set A := onesTotal S (f 0)
      let xu := fun idx => x (t₀ + idx)
      let xv := fun idx => x (t₀ + r + idx)
      have h_eq_u := collatz_block_eq_wordC S (f 0) xu (fun idx _ => by
        rw [hf0]; simpa [xu, add_assoc] using h_step (t₀ + idx))
      have h_eq_v := collatz_block_eq_wordC S (f k) xv (fun idx _ => by
        rw [hfk]; simpa [xv, add_assoc] using h_step (t₀ + r + idx))
      rw [show xu S = xu 0 by simpa [xu] using h_per_x t₀] at h_eq_u
      rw [show xv S = xv 0 by simpa [xv] using h_per_x (t₀ + r)] at h_eq_v
      have h_tot_inv : ∀ j ≤ k, onesTotal S (f j) = onesTotal S (f 0) := by
        intro j hj; induction j with
        | zero => rfl
        | succ j ih =>
          have hj_lt : j < k := Nat.lt_of_succ_le hj
          exact (onesTotal_eq_of_swap (h_swaps j hj_lt)).trans (ih (le_of_lt hj_lt))
      rw [h_tot_inv k le_rfl] at h_eq_v
      have hA_pos : 1 ≤ A := by
        unfold A onesTotal
        rcases hsw0.2.2 with ⟨h0, _, _, _⟩ | ⟨_, h1, _, _⟩
        · exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            by rw [hf0]; exact h0⟩⟩
        · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            by rw [hf0]; exact h1⟩⟩
      have hCu_pos : 1 ≤ wordC S (f 0) := by
        unfold wordC
        rcases hsw0.2.2 with ⟨h0, _, _, _⟩ | ⟨_, h1, _, _⟩
        · refine le_trans ?_
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 0 < S)))
          have h0' : f 0 0 = true := by rw [hf0]; exact h0
          simp only [h0', ↓reduceIte]
          exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
        · refine le_trans ?_
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 1 < S)))
          have h1' : f 0 1 = true := by rw [hf0]; exact h1
          simp only [h1', ↓reduceIte]
          exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
      have h_pow_lt : 3 ^ A < 2 ^ S := by
        have hxu_pos : 0 < xu 0 := hx_pos _
        have h_mul : 3 ^ A * xu 0 < 2 ^ S * xu 0 := by
          calc 3 ^ A * xu 0 < 3 ^ A * xu 0 + wordC S (f 0) := Nat.lt_add_of_pos_right hCu_pos
            _ = 2 ^ S * xu 0 := h_eq_u.symm
        exact (Nat.mul_lt_mul_right hxu_pos).mp h_mul
      have hW_lt : (k - 1) * S / k + 1 < S := by
        have hc := ceil_add_floor_pred_mul_div (S := S) hk
        have h_ceil_ge2 : 2 ≤ (S + k - 1) / k := by
          apply (Nat.le_div_iff_mul_le hk).mpr
          omega
        omega
      have hDu : (2 ^ S - 3 ^ A) * xu 0 = wordC S (f 0) := by
        change 2 ^ S * xu 0 = 3 ^ A * xu 0 + wordC S (f 0) at h_eq_u
        rw [Nat.sub_mul]
        omega
      have hDv : (2 ^ S - 3 ^ A) * xv 0 = wordC S (f k) := by
        change 2 ^ S * xv 0 = 3 ^ A * xv 0 + wordC S (f k) at h_eq_v
        rw [Nat.sub_mul]
        omega
      have h_gap := unconditional_admissible_k_swap_gap_ge_53 h_adm (by omega : 53 ≤ S) hA_pos h_pow_lt
      exact no_quasi_balanced_k_swap_cycle hk hW_lt hA_pos h_pow_lt p f rfl h_disc
        hp0 hp_sep hp_top h_swaps (xu 0) (xv 0) hDu hDv h_gap
  · rcases le_or_gt S 52 with hS_le_52 | hS_gt_52
    · have h_triv := (circular_k_swap_le_52_trivial_classification S k r q hS_le_52 x hx_pos h_per_x
        w h_step hcsw).2
      obtain ⟨n, hn⟩ := hx_nontriv
      rcases h_triv n with h1 | h2 <;> omega
    · have hk := hcsw.hsw.hk
      have hq0_lt : q 0 < S := hcsw.hsw.hq_lt_S 0 hk
      have hA_pos : 1 ≤ onesTotal S w := by
        unfold onesTotal
        have hsw0 := hcsw.h_swap 0 hk
        have hmod1 : w (q 0 + 1) = w ((q 0 + 1) % S) := per_mod_eq_local (by omega) w hcsw.h_per_w (q 0 + 1)
        rcases hsw0 with ⟨ht, _, _, _⟩ | ⟨_, ht, _, _⟩
        · exact Finset.card_pos.mpr ⟨q 0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq0_lt, ht⟩⟩
        · exact Finset.card_pos.mpr ⟨(q 0 + 1) % S,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), hmod1 ▸ ht⟩⟩
      have hC_pos : 1 ≤ wordC S w := by
        unfold wordC
        have hsw0 := hcsw.h_swap 0 hk
        have hmod1 : w (q 0 + 1) = w ((q 0 + 1) % S) := per_mod_eq_local (by omega) w hcsw.h_per_w (q 0 + 1)
        rcases hsw0 with ⟨ht, _, _, _⟩ | ⟨_, ht, _, _⟩
        · refine le_trans ?_
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hq0_lt))
          simp only [ht, ↓reduceIte]
          exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
        · refine le_trans ?_
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.mpr (Nat.mod_lt (q 0 + 1) (by omega : 0 < S))))
          simp only [hmod1 ▸ ht, ↓reduceIte]
          exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
      have h_eq := collatz_block_eq_wordC S w x (fun n _ => h_step n)
      rw [show x S = x 0 by simpa using h_per_x 0] at h_eq
      have hx0_pos : 0 < x 0 := hx_pos 0
      have h_pow_lt : 3 ^ onesTotal S w < 2 ^ S := by
        have h_mul_lt : 3 ^ onesTotal S w * x 0 < 2 ^ S * x 0 := by
          calc 3 ^ onesTotal S w * x 0 < 3 ^ onesTotal S w * x 0 + wordC S w := Nat.lt_add_of_pos_right hC_pos
            _ = 2 ^ S * x 0 := h_eq.symm
        exact (Nat.mul_lt_mul_right hx0_pos).mp h_mul_lt
      have h_gap := unconditional_admissible_k_swap_gap_ge_53 h_adm (by omega : 53 ≤ S) hA_pos h_pow_lt
      exact no_periodic_circular_k_swap_cycle S k r D₀ q x hx_pos h_per_x w h_step hcsw h_disc h_gap

/-- Explicit 6-swap (`D_rot = 0`) unconditional exclusion corollary via `IsUnconditionalAdmissible 6 0`. -/
theorem no_rotated_six_swap_defect0_cycle_unconditional
    (S r t₀ : ℕ) (p : ℕ → ℕ) (f : ℕ → (ℕ → Bool))
    (x : ℕ → ℕ) (hx_nontriv : ∃ n, 2 < x n) (hx_pos : ∀ n, 1 ≤ x n) (h_per_x : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool) (h_per_w : ∀ n, w (n + S) = w n)
    (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hS_12 : 12 ≤ S)
    (hf0 : f 0 = fun idx => w (t₀ + idx)) (hf6 : f 6 = fun idx => w (t₀ + r + idx))
    (h_disc : HasUpperDiscrepancy S (onesTotal S (f 0)) 0 (f 0))
    (hp0 : p 0 = 0) (hp_sep : ∀ i, i + 1 < 6 → p i + 1 < p (i + 1))
    (hp_top : p 5 ≤ 5 * S / 6)
    (h_swaps : ∀ i < 6, IsSingleAdjSwapOn S (p i) (f i) (f (i + 1))) :
    False :=
  k_swap_all_S_closed_unconditional S r x hx_nontriv hx_pos h_per_x w h_per_w h_step
    (.rotatedQuasiBalanced 6 0 t₀ p f unconditional_admissible_regimes.2.2.2.2.2 hS_12
      hf0 hf6 h_disc hp0 hp_sep hp_top h_swaps)

/-!
## 4. Non-Vacuity Witness (Anti-False-Positive Gate)
-/

private def trivX6 (n : ℕ) : ℕ := if n % 2 = 0 then 1 else 2
private def trivW6 (n : ℕ) : Bool := decide (n % 2 = 0)

/-- Non-vacuity witness: `[1, 2, 1, 2, 1, 2]` (`S = 6, k = 3, r = 1, D₀ = 1`) realizes
`KSwapUnconditionalMode 6 1 trivW6` (only `∃ n, 2 < x n` prevents `False`). -/
theorem unconditional_mode_nonvacuous_on_trivial_six_step :
    (∀ n, 1 ≤ trivX6 n) ∧
    (∀ n, trivX6 (n + 6) = trivX6 n) ∧
    (∀ n, IsCollatzStep (trivW6 n) (trivX6 n) (trivX6 (n + 1))) ∧
    KSwapUnconditionalMode 6 1 trivW6 := by
  have h1 : ∀ n, 1 ≤ trivX6 n := fun n => by unfold trivX6; split_ifs <;> omega
  have h2 : ∀ n, trivX6 (n + 6) = trivX6 n := fun n => by
    unfold trivX6; rw [show (n + 6) % 2 = n % 2 by omega]
  have h3 : ∀ n, IsCollatzStep (trivW6 n) (trivX6 n) (trivX6 (n + 1)) := by
    intro n; unfold trivW6 trivX6 IsCollatzStep
    rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
    · have hn1' : (n + 1) % 2 = 1 := by omega
      simp [hn0, hn1']
    · have hn1' : (n + 1) % 2 = 0 := by omega
      simp [hn1, hn1']
  have hcsw : IsCircularKSwap 6 3 (fun i => 2 * i) trivW6 (fun n => trivW6 (n + 1)) := by
    refine ⟨⟨by decide, fun i hi => by omega, fun i hi => by omega, by omega⟩,
      fun n => by unfold trivW6; rw [show (n + 6) % 2 = n % 2 by omega],
      fun n => by unfold trivW6; rw [show (n + 1 + 6) % 2 = (n + 1) % 2 by omega], ?_, ?_⟩
    · intro n hn hno
      exfalso
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hno 0 (by decide)).1 rfl
      · exact (hno 0 (by decide)).2 (by decide)
      · exact (hno 1 (by decide)).1 rfl
      · exact (hno 1 (by decide)).2 (by decide)
      · exact (hno 2 (by decide)).1 rfl
      · exact (hno 2 (by decide)).2 (by decide)
    · intro i _hi
      left
      unfold trivW6
      have hev : (2 * i) % 2 = 0 := by omega
      have hodd : (2 * i + 1) % 2 = 1 := by omega
      have hev2 : (2 * i + 1 + 1) % 2 = 0 := by omega
      simp [hev, hodd, hev2]
  have hdisc : HasUpperDiscrepancy 6 (onesTotal 6 trivW6) 1 trivW6 := by
    have h_tot : onesTotal 6 trivW6 = 3 := by decide
    rw [h_tot]
    intro a b hab hb6
    have h_all : ∀ a0 b0 : Fin 7, a0.val < b0.val → b0.val ≤ 6 →
        ((Finset.Ioo a0.val b0.val).filter (fun i => trivW6 i = true)).card * 6 ≤
          (b0.val - a0.val) * 3 + 1 * 6 := by
      decide
    exact h_all ⟨a, by omega⟩ ⟨b, by omega⟩ hab hb6
  exact ⟨h1, h2, h3, .circularQuasiBalanced 3 1 (fun i => 2 * i) hcsw hdisc
    (unconditional_admissible_regimes.2.2.1 3 (by decide))⟩

end CollatzAnalytic.UnifiedKSwapClosure
