/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BooleanStepanovCycleClamp

/-!
# Barrier `B-58`: Bit-Blasted Event-Horizon Causal Cylinder Continuous LP Relaxation Barrier

Formalizes the exact 2D `(step, bit)` bit-blasted Collatz cylinder (`west = 0` vacuum at bit `B`,
`north = south` cyclic wrap `t + 1 (mod S)`, McCormick multiplication `z_{t, i} ≈ x_{t, 0} · x_{t, i}`,
carry equations, and weight `∑ x_{t, 0} = A`) as a continuous `[0, 1]` LP relaxation
`CausalCylinderFreeLP S B A x c z`, and proves:

**`causal_cone_lp_fractional_mimic_barrier` (`B-58`):**
For EVERY period `S ≥ 1`, EVERY odd count `A` inside the critical slope band `S ≤ 2 * A ∧ 3 * A ≤ 2 * S`
(containing `log₂ 3`), and EVERY bit-budget `B ≥ 3`, the continuous relaxation admits an explicit
fractional steady-state horizon mimic (`p = A / S`) with every iterate `X_t ≥ 2^(B - 2)`,
demonstrating why bit-blasted LP relaxations and `o(S^2)` local causal cones fail to capture
`{0, 1}` integrality.
-/

namespace CollatzSynthesis.CausalConeLPBarrier

open scoped BigOperators

/-- Exact continuous `[0, 1]` LP relaxation of the 2D `(step, bit)` bit-blasted Collatz
cylinder with `west = 0` vacuum (`x_{t, B} = 0`), `north = south` periodic wrap (`t + 1 mod S`),
McCormick product `z_{t, i} ≈ x_{t, 0} * x_{t, i}`, and fixed odd-step count `A`. -/
def CausalCylinderFreeLP (S B A : ℕ) (x c z : Fin S → Fin B → ℝ) : Prop :=
  (∀ t i, 0 ≤ x t i ∧ x t i ≤ 1) ∧
  (∀ t i, 0 ≤ c t i ∧ c t i ≤ 1) ∧
  (∀ t i, 0 ≤ z t i ∧ z t i ≤ 1) ∧
  (∀ t (i : Fin B), if i.1 = 0 then z t i = x t i
    else z t i ≤ x t ⟨0, Fin.pos i⟩ ∧ z t i ≤ x t i ∧ x t ⟨0, Fin.pos i⟩ + x t i - 1 ≤ z t i) ∧
  (∀ t (hB : 0 < B), c t ⟨0, hB⟩ = x t ⟨0, hB⟩) ∧
  (∀ t (i : Fin B), 1 ≤ i.1 →
    x t i + z t ⟨i.1 - 1, by omega⟩ + c t ⟨i.1 - 1, by omega⟩ =
      x ⟨(t.1 + 1) % S, Nat.mod_lt _ (Fin.pos t)⟩ ⟨i.1 - 1, by omega⟩ + 2 * c t i) ∧
  (∀ t (hB : 0 < B),
    z t ⟨B - 1, Nat.sub_lt hB Nat.one_pos⟩ + c t ⟨B - 1, Nat.sub_lt hB Nat.one_pos⟩ =
      x ⟨(t.1 + 1) % S, Nat.mod_lt _ (Fin.pos t)⟩ ⟨B - 1, Nat.sub_lt hB Nat.one_pos⟩) ∧
  (∀ hB : 0 < B, ∑ t : Fin S, x t ⟨0, hB⟩ = (A : ℝ))

/-- **Barrier `B-58` (`causal_cone_lp_fractional_mimic_barrier`):**
across the entire critical slope band `S ≤ 2 * A ∧ 3 * A ≤ 2 * S` (`1/2 ≤ A/S ≤ 2/3`) and every
bit-width `B ≥ 3`, the continuous `[0, 1]` relaxation of the bit-blasted Collatz cylinder is
feasible with nontrivial fractional values `X_t ≥ 2^(B - 2)`. -/
theorem causal_cone_lp_fractional_mimic_barrier (S A B : ℕ)
    (hS : 1 ≤ S) (hB : 3 ≤ B) (hlo : S ≤ 2 * A) (hhi : 3 * A ≤ 2 * S) :
    ∃ x c z : Fin S → Fin B → ℝ,
      CausalCylinderFreeLP S B A x c z ∧
      ∀ t : Fin S, (2 : ℝ) ^ (B - 2) ≤ ∑ i : Fin B, (2 : ℝ) ^ i.1 * x t i := by
  set p : ℝ := (A : ℝ) / (S : ℝ)
  have hS_pos : (0 : ℝ) < S := by exact_mod_cast hS
  have hp_half : (1 : ℝ) / 2 ≤ p := by
    have h1 : (S : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast hlo
    rw [le_div_iff₀ hS_pos]
    linarith
  have hp_two_thirds : p ≤ (2 : ℝ) / 3 := by
    have h2 : 3 * (A : ℝ) ≤ 2 * (S : ℝ) := by exact_mod_cast hhi
    rw [div_le_iff₀ hS_pos]
    linarith
  have hp_01 : 0 ≤ p ∧ p ≤ 1 := ⟨by linarith, by linarith⟩
  have hq_01 : 0 ≤ 1 - p ∧ 1 - p ≤ 1 := ⟨by linarith, by linarith⟩
  let x : Fin S → Fin B → ℝ := fun _ i => if i.1 + 1 < B then p else 1 - p
  let c : Fin S → Fin B → ℝ := fun _ i => if i.1 + 1 < B then p else 1 - p
  let z : Fin S → Fin B → ℝ := fun _ i =>
    if i.1 + 2 < B then p else if i.1 + 1 < B then 1 - p else 0
  refine ⟨x, c, z, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ i; dsimp only [x]; split_ifs <;> first | exact hp_01 | exact hq_01
    · intro _ i; dsimp only [c]; split_ifs <;> first | exact hp_01 | exact hq_01
    · intro _ i; dsimp only [z]; split_ifs <;> first | exact hp_01 | exact hq_01 | norm_num
    · intro _ i
      dsimp only [x, z]
      split_ifs <;> try omega
      · rfl
      · refine ⟨by linarith, by linarith, by linarith⟩
      · refine ⟨by linarith, by linarith, by linarith⟩
      · refine ⟨by linarith, by linarith, by linarith⟩
    · intro _ _
      rfl
    · intro t i hi
      dsimp only [x, c, z]
      rcases (by omega : i.1 + 1 < B ∨ i.1 + 1 = B) with hlt | heq
      · have hm1 : (i.1 - 1) + 2 < B := by omega
        have hm2 : (i.1 - 1) + 1 < B := by omega
        simp only [hlt, hm1, hm2, ↓reduceIte]
        ring
      · have hnot : ¬ (i.1 + 1 < B) := by omega
        have hm1_not : ¬ ((i.1 - 1) + 2 < B) := by omega
        have hm2 : (i.1 - 1) + 1 < B := by omega
        simp only [hnot, hm1_not, hm2, ↓reduceIte]
        ring
    · intro t hB0
      dsimp only [x, c, z]
      have h1 : ¬ ((B - 1) + 2 < B) := by omega
      have h2 : ¬ ((B - 1) + 1 < B) := by omega
      simp only [h1, h2, ↓reduceIte]
      ring
    · intro hB0
      dsimp only [x]
      have h0 : 0 + 1 < B := by omega
      simp only [h0, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [p]
      field_simp [hS_pos.ne']
  · intro t
    have hidx : (⟨B - 2, by omega⟩ : Fin B) ∈ (Finset.univ : Finset (Fin B)) := Finset.mem_univ _
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin B)), 0 ≤ (2 : ℝ) ^ i.1 * x t i := by
      intro i _
      dsimp only [x]
      refine mul_nonneg (by positivity) ?_
      split_ifs <;> linarith [hp_01.1, hq_01.1]
    have hsingle := Finset.single_le_sum hnonneg hidx
    have hB2_lt : (B - 2) + 1 < B := by omega
    have hB2_val : x t ⟨B - 2, by omega⟩ = p := by
      dsimp only [x]
      simp [hB2_lt]
    have hidx1 : (⟨B - 1, by omega⟩ : Fin B) ∈ (Finset.univ : Finset (Fin B)) := Finset.mem_univ _
    have hne : (⟨B - 2, by omega⟩ : Fin B) ≠ ⟨B - 1, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      dsimp only at this
      omega
    have hpair : (2 : ℝ) ^ (B - 2) * x t ⟨B - 2, by omega⟩ +
        (2 : ℝ) ^ (B - 1) * x t ⟨B - 1, by omega⟩ ≤
        ∑ i : Fin B, (2 : ℝ) ^ i.1 * x t i := by
      rw [← Finset.add_sum_erase _ _ hidx]
      have hmem : (⟨B - 1, by omega⟩ : Fin B) ∈ (Finset.univ : Finset (Fin B)).erase ⟨B - 2, by omega⟩ :=
        Finset.mem_erase.mpr ⟨hne.symm, hidx1⟩
      have hle2 := Finset.single_le_sum (fun i hi => hnonneg i (Finset.mem_of_mem_erase hi)) hmem
      linarith
    have hB1_val : x t ⟨B - 1, by omega⟩ = 1 - p := by
      dsimp only [x]
      simp [show ¬ ((B - 1) + 1 < B) by omega]
    rw [hB2_val, hB1_val] at hpair
    have hpow_rel : (2 : ℝ) ^ (B - 1) = 2 * (2 : ℝ) ^ (B - 2) := by
      rw [show B - 1 = (B - 2) + 1 by omega, pow_succ']
    rw [hpow_rel] at hpair
    have hpow_nonneg : 0 ≤ (2 : ℝ) ^ (B - 2) := by positivity
    have hbound : (2 : ℝ) ^ (B - 2) ≤ (2 : ℝ) ^ (B - 2) * p + 2 * (2 : ℝ) ^ (B - 2) * (1 - p) := by
      have hid : (2 : ℝ) ^ (B - 2) * p + 2 * (2 : ℝ) ^ (B - 2) * (1 - p) =
          (2 : ℝ) ^ (B - 2) * (2 - p) := by ring
      rw [hid]
      nlinarith
    linarith

/-- Non-vacuity (`> 2^27`): exercises `causal_cone_lp_fractional_mimic_barrier` at
`S = 28, A = 17, B = 30` (`D = 2^28 - 3^17 = 139295293 > 2^27`, `X_t ≥ 2^28 > 2^27`). -/
example :
    ((2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - 3 ^ 17) ∧
    ∃ x c z : Fin 28 → Fin 30 → ℝ,
      CausalCylinderFreeLP 28 30 17 x c z ∧
      ∀ t : Fin 28, (2 : ℝ) ^ 28 ≤ ∑ i : Fin 30, (2 : ℝ) ^ i.1 * x t i := by
  refine ⟨by norm_num, ?_⟩
  simpa using causal_cone_lp_fractional_mimic_barrier 28 17 30 (by decide) (by decide) (by decide) (by decide)

end CollatzSynthesis.CausalConeLPBarrier

#print axioms CollatzSynthesis.CausalConeLPBarrier.causal_cone_lp_fractional_mimic_barrier
