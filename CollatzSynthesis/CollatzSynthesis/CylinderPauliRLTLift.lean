/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.CausalConeLPBarrier
import CollatzSynthesis.PauliRLTIntegrality
import CollatzSynthesis.CylinderSA2Cert
import CollatzAnalytic.HigherOrderHornerSyzygyBarrier

/-!
# Direction #1 (Side A & Barrier `B-63`): 2D Cylinder Pauli RLT Lift & Free-`w` Level-2 SA Barrier

Lifts `PauliRLTIntegrality.lean` (`pauli_rlt_forces_integer`) onto Track 3's 2D `(step, bit)`
bit-blasted cylinder (`CausalConeLPBarrier.lean`), yielding an exact primal/dual split:

1. **Side A — Exact Row-Step Linear Farkas Identity (`causal_cylinder_row_step_identity`):**
   For **every** `S ≥ 1, B ≥ 1, A`, and any `CausalCylinderFreeLP S B A x c z`, weighted summing
   of the bit carry rows (`2^(i+1) * row_i`) telescopes all carries `c_{t, i}` cleanly to:
   `2 * pauliLinVal B (x (t + 1 mod S)) = pauliLinVal B (x t) + 2 * pauliLinVal B (z t) + x t 0`.
2. **Side A — Fixed-`w` 2D Cylinder + Slice-0 Degree-2 Pauli RLT Integrality
   (`causal_cylinder_fixed_word_pauli_rlt_integrality`, `causal_cylinder_pauli_rlt_refutes_ghostWord28`):**
   Fixing the parity column `x_{t, 0} = w_t` telescopes around the `S`-cylinder to
   `(2^S - 3^A) * X_0 = wordC S w`. Coupling slice `0` with Degree-2 Pauli RLT
   (`IsSymMcCormick + pauliRLTRow`) forces `X_0 ∈ ℕ ∩ [0, 2^B)` and `D ∣ wordC S w` — refuting
   all non-integer ghosts (`ghostWord28`, `D = 2^28 - 9 > 2^27, wordC = 5`) at every bit width `B ≥ 1`.
3. **Side B — Barrier `B-63` (`free_word_level2_sherali_adams_cylinder_barrier`):**
   When `w` is NOT fixed (even after upgrading `CausalCylinderFreeLP` to full **Level-2
   Sherali–Adams / Pauli RLT** `CausalCylinderLevel2SA`), the `4`-lag invariant rational matrix
   certified by `CylinderSA2Cert` (`checkCylinderSA2Cert = true` via `decide`) realizes a strictly
   valid Level-2 pseudodistribution on `(S = 28, A = 17, B = 4)` (`D = 2^28 - 3^17 > 2^27`,
   `gcd(28, 17) = 1`, zero integer cycles)!
-/

namespace CollatzSynthesis.CylinderPauliRLTLift

open scoped BigOperators
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.HigherOrderHornerSyzygyBarrier
open CollatzSynthesis.CausalConeLPBarrier
open CollatzSynthesis.PauliBooleanCarryBarrier
open CollatzSynthesis.PauliRLTIntegrality
open CollatzSynthesis.CylinderSA2Cert

/-! ## 1. Side A: 2D Cylinder Row-Step Telescoping Identity & Fixed-`w` Pauli RLT -/

private lemma sum_shift_succ_fin (m : ℕ) (f : Fin (m + 1) → ℝ) :
    (∑ i : Fin (m + 1), if h : i.1 + 1 < m + 1 then f ⟨i.1 + 1, h⟩ else 0) =
      (∑ j : Fin (m + 1), f j) - f 0 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hlast : (if h : (Fin.last m : Fin (m + 1)).1 + 1 < m + 1 then
      f ⟨(Fin.last m : Fin (m + 1)).1 + 1, h⟩ else 0) = 0 := by
    simp [Fin.val_last]
  have hcast : ∑ i : Fin m, (if h : i.castSucc.1 + 1 < m + 1 then f ⟨i.castSucc.1 + 1, h⟩ else 0) =
      ∑ i : Fin m, f i.succ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt : i.castSucc.1 + 1 < m + 1 := by simp [i.isLt]
    simp only [hlt, ↓reduceDIte]
    rfl
  rw [hlast, hcast, add_zero]
  ring

/-- **2D Cylinder Carry-Telescoping Step Law (`causal_cylinder_row_step_identity`):**
for every `CausalCylinderFreeLP S B A x c z` (`1 ≤ S`, `1 ≤ B`) and every step `t : Fin S`,
`2 * X_{t+1} = X_t + 2 * Z_t + x_{t, 0}`. -/
theorem causal_cylinder_row_step_identity {S B A : ℕ} (hS : 1 ≤ S) (hB : 1 ≤ B)
    {x c z : Fin S → Fin B → ℝ} (hlp : CausalCylinderFreeLP S B A x c z) (t : Fin S) :
    let t' : Fin S := ⟨(t.1 + 1) % S, Nat.mod_lt _ hS⟩
    2 * pauliLinVal B (x t') =
      pauliLinVal B (x t) + 2 * pauliLinVal B (z t) + x t ⟨0, hB⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, B = m + 1 := ⟨B - 1, by omega⟩
  intro t'
  rcases hlp with ⟨_, _, _, _, hc0, hmid, htop, _⟩
  have hc0_eq := hc0 t hB
  have htop_eq := htop t hB
  have hrow : ∀ i : Fin (m + 1),
      (2 : ℝ) ^ (i.1 + 1) * x t' i =
        (2 : ℝ) ^ (i.1 + 1) * z t i + (2 : ℝ) ^ (i.1 + 1) * c t i +
          (if h : i.1 + 1 < m + 1 then
            (2 : ℝ) ^ (i.1 + 1) * x t ⟨i.1 + 1, h⟩ - (2 : ℝ) ^ (i.1 + 2) * c t ⟨i.1 + 1, h⟩
          else 0) := by
    intro i
    split_ifs with h
    · have hm := hmid t ⟨i.1 + 1, h⟩ (by simp)
      simp only [Nat.add_sub_cancel] at hm
      have hre : (2 : ℝ) ^ (i.1 + 2) * c t ⟨i.1 + 1, h⟩ =
          (2 : ℝ) ^ (i.1 + 1) * (2 * c t ⟨i.1 + 1, h⟩) := by
        rw [pow_succ]; ring
      rw [hre]
      have hmul := congrArg ((2 : ℝ) ^ (i.1 + 1) * ·) hm
      linarith
    · have hi_eq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
      rw [hi_eq]
      simp only [Nat.add_sub_cancel] at htop_eq
      have hmul := congrArg ((2 : ℝ) ^ (m + 1) * ·) htop_eq
      linarith
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (m + 1)))) rfl
    (fun i _ => hrow i)
  have hLHS : ∑ i : Fin (m + 1), (2 : ℝ) ^ (i.1 + 1) * x t' i = 2 * pauliLinVal (m + 1) (x t') := by
    unfold pauliLinVal
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]; ring
  have hZ : ∑ i : Fin (m + 1), (2 : ℝ) ^ (i.1 + 1) * z t i = 2 * pauliLinVal (m + 1) (z t) := by
    unfold pauliLinVal
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]; ring
  have hsplit : ∑ i : Fin (m + 1),
      (if h : i.1 + 1 < m + 1 then
        (2 : ℝ) ^ (i.1 + 1) * x t ⟨i.1 + 1, h⟩ - (2 : ℝ) ^ (i.1 + 2) * c t ⟨i.1 + 1, h⟩
      else 0) =
      (∑ i : Fin (m + 1), if h : i.1 + 1 < m + 1 then (2 : ℝ) ^ (i.1 + 1) * x t ⟨i.1 + 1, h⟩ else 0) -
        (∑ i : Fin (m + 1), if h : i.1 + 1 < m + 1 then (2 : ℝ) ^ (i.1 + 2) * c t ⟨i.1 + 1, h⟩ else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hX_shift := sum_shift_succ_fin m (fun j => (2 : ℝ) ^ j.1 * x t j)
  have hC_shift := sum_shift_succ_fin m (fun j => (2 : ℝ) ^ (j.1 + 1) * c t j)
  have hX_val : (∑ i : Fin (m + 1), if h : i.1 + 1 < m + 1 then (2 : ℝ) ^ (i.1 + 1) * x t ⟨i.1 + 1, h⟩ else 0) =
      pauliLinVal (m + 1) (x t) - x t 0 := by
    simpa [pauliLinVal] using hX_shift
  have hC_val : (∑ i : Fin (m + 1), if h : i.1 + 1 < m + 1 then (2 : ℝ) ^ (i.1 + 2) * c t ⟨i.1 + 1, h⟩ else 0) =
      (∑ j : Fin (m + 1), (2 : ℝ) ^ (j.1 + 1) * c t j) - 2 * c t 0 := by
    simpa using hC_shift
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hLHS, hZ, hsplit, hX_val, hC_val] at hsum
  have hx0_eq : c t 0 = x t ⟨0, hB⟩ := hc0_eq
  have hx0_eq' : x t 0 = x t ⟨0, hB⟩ := rfl
  linarith

private lemma fixed_word_z_eq_mul {S B A : ℕ} {x c z : Fin S → Fin B → ℝ}
    (hlp : CausalCylinderFreeLP S B A x c z) {w : ℕ → Bool}
    (hw : ∀ (t : Fin S) (hB : 0 < B), x t ⟨0, hB⟩ = if w t.1 then 1 else 0)
    (t : Fin S) (i : Fin B) :
    z t i = (if w t.1 then (1 : ℝ) else 0) * x t i := by
  have hB : 0 < B := Fin.pos i
  have hm := hlp.2.2.2.1 t i
  have h01 := hlp.1 t i
  have hz01 := hlp.2.2.1 t i
  have hxt0 := hw t hB
  cases hwt : w t.1
  · simp only [hwt, Bool.false_eq_true, ↓reduceIte, zero_mul] at hxt0 ⊢
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte] at hm
      have hi_eq : i = ⟨0, hB⟩ := Fin.ext hi0
      rw [hm, hi_eq, hxt0]
    · simp only [hi0, ↓reduceIte] at hm
      linarith [hm.1, hxt0, hz01.1]
  · simp only [hwt, ↓reduceIte, one_mul] at hxt0 ⊢
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte] at hm
      exact hm
    · simp only [hi0, ↓reduceIte] at hm
      linarith [hm.2.1, hm.2.2, hxt0]

/-- **2D Cylinder Fixed-`w` Cycle Equation (`causal_cylinder_fixed_word_cycle_eq`):**
under `CausalCylinderFreeLP S B A x c z` with `x_{t, 0} = w_t` (`onesTotal S w = A`),
`((2 ^ S : ℤ) - (3 ^ A : ℤ)) * X_0 = wordC S w` over `ℝ`. -/
theorem causal_cylinder_fixed_word_cycle_eq {S B A : ℕ} (hS : 1 ≤ S) (hB : 1 ≤ B)
    {x c z : Fin S → Fin B → ℝ} (hlp : CausalCylinderFreeLP S B A x c z)
    (w : ℕ → Bool) (hones : onesTotal S w = A)
    (hw : ∀ (t : Fin S) (hB : 0 < B), x t ⟨0, hB⟩ = if w t.1 then 1 else 0) :
    (((2 : ℤ) ^ S - (3 : ℤ) ^ A : ℤ) : ℝ) * pauliLinVal B (x ⟨0, hS⟩) = (wordC S w : ℝ) := by
  have hstep_val : ∀ t : Fin S,
      2 * pauliLinVal B (x ⟨(t.1 + 1) % S, Nat.mod_lt _ hS⟩) =
        if w t.1 then 3 * pauliLinVal B (x t) + 1 else pauliLinVal B (x t) := by
    intro t
    have hid := causal_cylinder_row_step_identity hS hB hlp t
    have hZ : pauliLinVal B (z t) = (if w t.1 then (1 : ℝ) else 0) * pauliLinVal B (x t) := by
      unfold pauliLinVal
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fixed_word_z_eq_mul hlp hw t i]
      ring
    have hx0 := hw t hB
    dsimp only at hid
    rw [hZ, hx0] at hid
    cases hwt : w t.1 <;> simp [hwt] at hid ⊢ <;> linarith
  have htel : ∀ k ≤ S,
      (2 : ℝ) ^ k * pauliLinVal B (x ⟨k % S, Nat.mod_lt _ hS⟩) =
        (3 : ℝ) ^ onesTotal k w * pauliLinVal B (x ⟨0, hS⟩) + (wordC k w : ℝ) := by
    intro k hk
    induction k with
    | zero => simp [onesTotal, wordC]
    | succ k ih =>
      have ih' := ih (by omega)
      have hk_lt : k < S := by omega
      have hkt : k % S = k := Nat.mod_eq_of_lt hk_lt
      have hs := hstep_val ⟨k, hk_lt⟩
      dsimp only at hs
      have hx_eq : x ⟨k % S, Nat.mod_lt _ hS⟩ = x ⟨k, hk_lt⟩ := congrArg x (Fin.ext hkt)
      rw [hx_eq] at ih'
      rw [onesTotal_succ, wordC_succ]
      cases hwt : w k
      · simp only [hwt, Bool.false_eq_true, ↓reduceIte, add_zero] at hs ⊢
        rw [pow_succ']
        calc 2 * (2 : ℝ) ^ k * pauliLinVal B (x ⟨(k + 1) % S, Nat.mod_lt _ hS⟩)
            = (2 : ℝ) ^ k * (2 * pauliLinVal B (x ⟨(k + 1) % S, Nat.mod_lt _ hS⟩)) := by ring
          _ = (2 : ℝ) ^ k * pauliLinVal B (x ⟨k, hk_lt⟩) := by rw [hs]
          _ = (3 : ℝ) ^ onesTotal k w * pauliLinVal B (x ⟨0, hS⟩) + (wordC k w : ℝ) := ih'
      · simp only [hwt, ↓reduceIte] at hs ⊢
        rw [pow_succ', pow_succ']
        push_cast
        calc 2 * (2 : ℝ) ^ k * pauliLinVal B (x ⟨(k + 1) % S, Nat.mod_lt _ hS⟩)
            = (2 : ℝ) ^ k * (2 * pauliLinVal B (x ⟨(k + 1) % S, Nat.mod_lt _ hS⟩)) := by ring
          _ = (2 : ℝ) ^ k * (3 * pauliLinVal B (x ⟨k, hk_lt⟩) + 1) := by rw [hs]
          _ = 3 * ((2 : ℝ) ^ k * pauliLinVal B (x ⟨k, hk_lt⟩)) + (2 : ℝ) ^ k := by ring
          _ = 3 * ((3 : ℝ) ^ onesTotal k w * pauliLinVal B (x ⟨0, hS⟩) + (wordC k w : ℝ)) + (2 : ℝ) ^ k := by rw [ih']
          _ = 3 * (3 : ℝ) ^ onesTotal k w * pauliLinVal B (x ⟨0, hS⟩) +
                (3 * (wordC k w : ℝ) + (2 : ℝ) ^ k) := by ring
  have hS_eq := htel S le_rfl
  have hxS : x ⟨S % S, Nat.mod_lt _ hS⟩ = x ⟨0, hS⟩ := congrArg x (Fin.ext (Nat.mod_self S))
  rw [hxS, hones] at hS_eq
  push_cast
  linarith

/-- **Side A — Fixed-`w` 2D Cylinder + Degree-2 Pauli RLT Exact Integrality (`causal_cylinder_fixed_word_pauli_rlt_integrality`):**
coupling Track 3's 2D cylinder with slice-0 Degree-2 Pauli RLT forces `x_{0, ·} ∈ {0, 1}^B` and
exact divisibility `(2^S - 3^A) ∣ wordC S w`. -/
theorem causal_cylinder_fixed_word_pauli_rlt_integrality {S B A : ℕ} (hS : 1 ≤ S) (hB : 1 ≤ B)
    {x c z : Fin S → Fin B → ℝ} (hlp : CausalCylinderFreeLP S B A x c z)
    (w : ℕ → Bool) (hones : onesTotal S w = A) (hlt : 3 ^ A < 2 ^ S)
    (hw : ∀ (t : Fin S) (hB : 0 < B), x t ⟨0, hB⟩ = if w t.1 then 1 else 0)
    (y₀ : Fin B → Fin B → ℝ) (hmc : IsSymMcCormick B (x ⟨0, hS⟩) y₀)
    (hEk : ∀ k : Fin B,
      (((2 : ℤ) ^ S - (3 : ℤ) ^ A : ℤ) : ℝ) * pauliRLTRow B (x ⟨0, hS⟩) y₀ k =
        (wordC S w : ℝ) * x ⟨0, hS⟩ k) :
    (∀ i : Fin B, x ⟨0, hS⟩ i = 0 ∨ x ⟨0, hS⟩ i = 1) ∧
    ∃ N : ℕ, N < 2 ^ B ∧ (wordC S w : ℤ) = ((2 : ℤ) ^ S - (3 : ℤ) ^ A) * (N : ℤ) := by
  have hD_posZ : (0 : ℤ) < (2 : ℤ) ^ S - (3 : ℤ) ^ A := by
    have hltZ : (3 : ℤ) ^ A < (2 : ℤ) ^ S := by exact_mod_cast hlt
    omega
  have hD_pos : (0 : ℝ) < (((2 : ℤ) ^ S - (3 : ℤ) ^ A : ℤ) : ℝ) := by exact_mod_cast hD_posZ
  have hE0 := causal_cylinder_fixed_word_cycle_eq hS hB hlp w hones hw
  obtain ⟨hbin, N, hN_lt, hC⟩ := pauli_rlt_forces_integer B (x ⟨0, hS⟩) y₀
    (((2 : ℤ) ^ S - (3 : ℤ) ^ A : ℤ) : ℝ) (wordC S w : ℝ) hD_pos hmc hE0 hEk
  refine ⟨hbin, N, hN_lt, ?_⟩
  exact_mod_cast hC

/-- **Side A Corollary:** On the fixed `ghostWord28` cylinder (`D = 2^28 - 9 > 2^27, wordC = 5`),
NO bit width `B ≥ 1` admits a slice-0 Degree-2 Pauli RLT lift (`False`). -/
theorem causal_cylinder_pauli_rlt_refutes_ghostWord28 (B : ℕ) (hB : 1 ≤ B)
    (x c z : Fin 28 → Fin B → ℝ) (hlp : CausalCylinderFreeLP 28 B 2 x c z)
    (hw : ∀ (t : Fin 28) (hB0 : 0 < B), x t ⟨0, hB0⟩ = if ghostWord28 t.1 then 1 else 0)
    (y₀ : Fin B → Fin B → ℝ) (hmc : IsSymMcCormick B (x 0) y₀)
    (hEk : ∀ k : Fin B,
      (((2 : ℤ) ^ 28 - (3 : ℤ) ^ 2 : ℤ) : ℝ) * pauliRLTRow B (x 0) y₀ k =
        (wordC 28 ghostWord28 : ℝ) * x 0 k) : False := by
  have hones : onesTotal 28 ghostWord28 = 2 := by decide
  have hword : wordC 28 ghostWord28 = 5 := by decide
  obtain ⟨_, N, _, hdiv⟩ := causal_cylinder_fixed_word_pauli_rlt_integrality (by decide) hB hlp
    ghostWord28 hones (by decide) hw y₀ hmc hEk
  rw [hword] at hdiv
  have hden : ((2 : ℤ) ^ 28 - (3 : ℤ) ^ 2 : ℤ) = 268435447 := by norm_num
  rw [hden] at hdiv
  have hdvd : (268435447 : ℤ) ∣ 5 := ⟨(N : ℤ), hdiv⟩
  have hle : (268435447 : ℤ) ≤ 5 := Int.le_of_dvd (by decide) hdvd
  omega

/-! ## 2. Side B (`B-63`): Free-`w` Full Level-2 Sherali–Adams 2D Cylinder Barrier -/

/-- Variable index `(t, kind, i)` for the 2D cylinder (`kind = 0: x`, `1: c`, `2: z`). -/
abbrev CylVar (S B : ℕ) := Fin S × Fin 3 × Fin B

/-- Full **Level-2 Sherali–Adams / Pauli RLT** relaxation of the free-`w` 2D `(step, bit)` cylinder:
requires symmetry, `[0, 1]` diagonal, pairwise McCormick inequalities over ALL `(3·S·B)²` pairs,
exact bilinear `M(z_{t,i}, z_{t,i}) = M(x_{t,0}, x_{t,i})`, all Level-1 `CausalCylinderFreeLP`
marginals, AND all `3·S·B` RLT product equations `L(M(·, r)) = rhs · M(r, r)`. -/
def CausalCylinderLevel2SA (S B A : ℕ) (M : CylVar S B → CylVar S B → ℝ) : Prop :=
  (∀ p q, M p q = M q p) ∧
  (∀ p, 0 ≤ M p p ∧ M p p ≤ 1) ∧
  (∀ p q, 0 ≤ M p q ∧ M p q ≤ M p p ∧ M p q ≤ M q q ∧ M p p + M q q - 1 ≤ M p q) ∧
  (∀ t (i : Fin B) (hB : 0 < B), M (t, 2, i) (t, 2, i) = M (t, 0, ⟨0, hB⟩) (t, 0, i)) ∧
  CausalCylinderFreeLP S B A
    (fun t i => M (t, 0, i) (t, 0, i))
    (fun t i => M (t, 1, i) (t, 1, i))
    (fun t i => M (t, 2, i) (t, 2, i)) ∧
  (∀ (hS : 0 < S) (hB : 0 < B) (t : Fin S) (r : CylVar S B),
    M (t, 2, ⟨0, hB⟩) r = M (t, 0, ⟨0, hB⟩) r ∧
    M (t, 1, ⟨0, hB⟩) r = M (t, 0, ⟨0, hB⟩) r ∧
    (∀ i : Fin B, 1 ≤ i.1 →
      M (t, 0, i) r + M (t, 2, ⟨i.1 - 1, by omega⟩) r + M (t, 1, ⟨i.1 - 1, by omega⟩) r =
        M (⟨(t.1 + 1) % S, Nat.mod_lt _ hS⟩, 0, ⟨i.1 - 1, by omega⟩) r + 2 * M (t, 1, i) r) ∧
    M (t, 2, ⟨B - 1, Nat.sub_lt hB Nat.one_pos⟩) r +
        M (t, 1, ⟨B - 1, Nat.sub_lt hB Nat.one_pos⟩) r =
      M (⟨(t.1 + 1) % S, Nat.mod_lt _ hS⟩, 0, ⟨B - 1, Nat.sub_lt hB Nat.one_pos⟩) r) ∧
  (∀ (hB : 0 < B) (r : CylVar S B),
    (∑ t : Fin S, M (t, 0, ⟨0, hB⟩) r) = (A : ℝ) * M r r)

/-- Unordered pair index in `0..77` for `0 ≤ a, b < 12`. -/
def sa2PairOffset (a b : ℕ) : ℕ :=
  let lo := min a b
  let hi := max a b
  lo * 12 - lo * (lo - 1) / 2 + (hi - lo)

/-- 4-lag lookup into `certSA2_28_17_4` (`0 ≤ d < 28`, `0 ≤ a, b < 12`). -/
def sa2Lookup (d a b : ℕ) : Int :=
  if d = 0 then certSA2_28_17_4[sa2PairOffset a b]!
  else if d = 1 then certSA2_28_17_4[78 + 12 * a + b]!
  else if d = 27 then certSA2_28_17_4[78 + 12 * b + a]!
  else certSA2_28_17_4[222 + sa2PairOffset a b]!

/-- Local coordinate index `0..11` for `(kind, i) : Fin 3 × Fin 4`. -/
def locIdx (v : Fin 3 × Fin 4) : ℕ := v.1.1 * 4 + v.2.1

private lemma sa2PairOffset_lt_78 : ∀ a < 12, ∀ b < 12, sa2PairOffset a b < 78 := by
  have hdec : (List.range 12).all (fun a =>
      (List.range 12).all (fun b => decide (sa2PairOffset a b < 78))) = true := by decide
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hdec
  exact hdec

/-- Chunked `10 × 30` `[0, denSA2]` range verifier (keeps `decide` recursion depth `≤ 30`). -/
def checkCertBounds : Bool :=
  (certSA2_28_17_4.size == 300) && (0 < denSA2) &&
  ((List.range 10).all fun blk =>
    (List.range 30).all fun off =>
      let v := certSA2_28_17_4[30 * blk + off]!
      decide (0 ≤ v) && decide (v ≤ denSA2))

def checkCertMcCormick : Bool :=
  [0, 1, 2].all fun d =>
    (List.range 12).all fun a =>
      (List.range 12).all fun b =>
        let m := sa2Lookup d a b
        let ua := sa2Lookup 0 a a
        let ub := sa2Lookup 0 b b
        decide (0 ≤ m) && decide (m ≤ ua) && decide (m ≤ ub) && decide (ua + ub - denSA2 ≤ m)

def checkCertMarginals : Bool :=
  ((List.range 4).all fun i => decide (sa2Lookup 0 (8 + i) (8 + i) == sa2Lookup 0 0 i)) &&
  decide (sa2Lookup 0 8 8 == sa2Lookup 0 0 0) &&
  decide (sa2Lookup 0 4 4 == sa2Lookup 0 0 0) &&
  ([1, 2, 3].all fun i =>
    decide (sa2Lookup 0 i i + sa2Lookup 0 (8 + i - 1) (8 + i - 1) + sa2Lookup 0 (4 + i - 1) (4 + i - 1) ==
      sa2Lookup 0 (i - 1) (i - 1) + 2 * sa2Lookup 0 (4 + i) (4 + i))) &&
  decide (sa2Lookup 0 11 11 + sa2Lookup 0 7 7 == sa2Lookup 0 3 3) &&
  decide (28 * sa2Lookup 0 0 0 == 17 * denSA2)

def checkCertRLTSlices : Bool :=
  [0, 1, 2, 27, 3].all fun d0 =>
    let d1 := (d0 + 27) % 28
    (List.range 12).all fun r =>
      decide (sa2Lookup d0 8 r == sa2Lookup d0 0 r) &&
      decide (sa2Lookup d0 4 r == sa2Lookup d0 0 r) &&
      ([1, 2, 3].all fun i =>
        decide (sa2Lookup d0 i r + sa2Lookup d0 (8 + i - 1) r + sa2Lookup d0 (4 + i - 1) r ==
          sa2Lookup d1 (i - 1) r + 2 * sa2Lookup d0 (4 + i) r)) &&
      decide (sa2Lookup d0 11 r + sa2Lookup d0 7 r == sa2Lookup d1 3 r)

def checkCertRLTWeights : Bool :=
  (List.range 12).all fun r =>
    let sumRow := ((List.range 28).map (fun d => sa2Lookup d 0 r)).foldl (· + ·) 0
    decide (sumRow == 17 * sa2Lookup 0 r r)

/-- Unified `Bool` verifier for `certSA2_28_17_4`. -/
def checkCylinderSA2Cert : Bool :=
  checkCertBounds && checkCertMcCormick && checkCertMarginals && checkCertRLTSlices && checkCertRLTWeights

set_option maxRecDepth 8192 in
private theorem checkCertBounds_valid : checkCertBounds = true := by decide
set_option maxRecDepth 8192 in
private theorem checkCertMcCormick_valid : checkCertMcCormick = true := by decide
set_option maxRecDepth 8192 in
private theorem checkCertMarginals_valid : checkCertMarginals = true := by decide
set_option maxRecDepth 8192 in
private theorem checkCertRLTSlices_valid : checkCertRLTSlices = true := by decide
set_option maxRecDepth 8192 in
private theorem checkCertRLTWeights_valid : checkCertRLTWeights = true := by decide

theorem checkCylinderSA2Cert_valid : checkCylinderSA2Cert = true := by
  simp [checkCylinderSA2Cert, checkCertBounds_valid, checkCertMcCormick_valid,
    checkCertMarginals_valid, checkCertRLTSlices_valid, checkCertRLTWeights_valid]

private lemma sa2PairOffset_comm (a b : ℕ) : sa2PairOffset a b = sa2PairOffset b a := by
  simp only [sa2PairOffset, Nat.min_comm, Nat.max_comm]

private lemma sa2Lookup_symm {d a b : ℕ} (hd : d < 28) :
    sa2Lookup d a b = sa2Lookup ((28 - d) % 28) b a := by
  unfold sa2Lookup
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 27 ∨ (2 ≤ d ∧ d ≤ 26)) with
    rfl | rfl | rfl | ⟨h2, h26⟩
  · simp [sa2PairOffset_comm]
  · simp
  · simp
  · have hm1 : (28 - d) % 28 = 28 - d := Nat.mod_eq_of_lt (by omega)
    have hne0 : 28 - d ≠ 0 := by omega
    have hne1 : 28 - d ≠ 1 := by omega
    have hne27 : 28 - d ≠ 27 := by omega
    have h0 : d ≠ 0 := by omega
    have h1 : d ≠ 1 := by omega
    have h27 : d ≠ 27 := by omega
    rw [hm1]
    simp only [h0, h1, h27, hne0, hne1, hne27, ↓reduceIte, sa2PairOffset_comm]

private lemma sa2Lookup_bucket {d a b : ℕ} (hd : 2 ≤ d) (hd26 : d ≤ 26) :
    sa2Lookup d a b = sa2Lookup 2 a b := by
  unfold sa2Lookup
  have h0 : d ≠ 0 := by omega
  have h1 : d ≠ 1 := by omega
  have h27 : d ≠ 27 := by omega
  simp [h0, h1, h27]

private lemma mod_step_sub (t tr : ℕ) (ht : t < 28) (htr : tr < 28) :
    (tr + 28 - (t + 1) % 28) % 28 = ((tr + 28 - t) % 28 + 27) % 28 := by
  rcases Nat.lt_or_ge (t + 1) 28 with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : tr + 28 - (t + 1) + 28 = (tr + 28 - t) + 27 := by omega
    rw [← Nat.add_mod_right (tr + 28 - (t + 1)) 28, h1]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    rw [← Nat.add_mod]
  · have ht27 : t = 27 := by omega
    subst ht27
    simp only [Nat.mod_self]
    have h1 : tr + 28 - 0 = (tr + 28 - 27) + 27 := by omega
    rw [h1]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    rw [← Nat.add_mod]

private lemma list_sum_range28_eq (f : ℕ → Int) :
    (∑ d ∈ Finset.range 28, f d) = ((List.range 28).map f).foldl (· + ·) 0 := by
  have hfold : ∀ (l : List ℕ) (acc : Int),
      (l.map f).foldl (· + ·) acc = acc + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, List.sum_cons, ih]
      ring
  rw [hfold, zero_add]
  have hsum_range : ∀ n : ℕ, ∑ d ∈ Finset.range n, f d = ((List.range n).map f).sum := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
      simp
  exact hsum_range 28

/-- Explicit `28 × 4` Level-2 Sherali–Adams moment matrix `M_sa` constructed from `certSA2_28_17_4`. -/
noncomputable def sa2Moment : CylVar 28 4 → CylVar 28 4 → ℝ := fun p q =>
  (sa2Lookup ((q.1.1 + 28 - p.1.1) % 28) (locIdx p.2) (locIdx q.2) : ℝ) / (denSA2 : ℝ)

/-- Symbolic soundness of `checkCylinderSA2Cert`: proves `CausalCylinderLevel2SA 28 4 17 sa2Moment`
directly for the explicit certificate matrix `sa2Moment`. -/
theorem checkCylinderSA2Cert_witness_sound (hc : checkCylinderSA2Cert = true) :
    CausalCylinderLevel2SA 28 4 17 sa2Moment := by
  unfold checkCylinderSA2Cert at hc
  simp only [Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨hb_chk, hmc_chk⟩, hmar_chk⟩, hrlt_chk⟩, hwt_chk⟩
  unfold checkCertBounds at hb_chk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hb_chk
  rcases hb_chk with ⟨⟨_, hden_pos⟩, h_chunk_bounds⟩
  have h_all_bounds : ∀ idx < 300, (0 : Int) ≤ certSA2_28_17_4[idx]! ∧ certSA2_28_17_4[idx]! ≤ denSA2 := by
    intro idx hidx
    have h := h_chunk_bounds (idx / 30) (by omega) (idx % 30) (by omega)
    rw [show 30 * (idx / 30) + idx % 30 = idx by omega] at h
    exact h
  unfold checkCertMcCormick at hmc_chk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_range] at hmc_chk
  unfold checkCertMarginals at hmar_chk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hmar_chk
  rcases hmar_chk with ⟨⟨⟨⟨⟨h_bilin, h_m_z0⟩, h_m_c0⟩, h_m_mid⟩, h_m_top⟩, h_m_wt⟩
  unfold checkCertRLTSlices at hrlt_chk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_range] at hrlt_chk
  unfold checkCertRLTWeights at hwt_chk
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at hwt_chk
  let M : CylVar 28 4 → CylVar 28 4 → ℝ := fun p q =>
    (sa2Lookup ((q.1.1 + 28 - p.1.1) % 28) (locIdx p.2) (locIdx q.2) : ℝ) / (denSA2 : ℝ)
  have hdenR : (0 : ℝ) < (denSA2 : ℝ) := by exact_mod_cast hden_pos
  have hloc_lt : ∀ v : Fin 3 × Fin 4, locIdx v < 12 := fun v => by
    unfold locIdx; have := v.1.isLt; have := v.2.isLt; omega
  have hmc_pair : ∀ (d : ℕ) (a b : ℕ), d < 28 → a < 12 → b < 12 →
      0 ≤ sa2Lookup d a b ∧ sa2Lookup d a b ≤ sa2Lookup 0 a a ∧
      sa2Lookup d a b ≤ sa2Lookup 0 b b ∧
      sa2Lookup 0 a a + sa2Lookup 0 b b - denSA2 ≤ sa2Lookup d a b := by
    intro d a b hd ha hb
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 27 ∨ (2 ≤ d ∧ d ≤ 26)) with
      rfl | rfl | rfl | ⟨h2, h26⟩
    · exact ⟨(hmc_chk 0 (by simp) a ha b hb).1.1.1, (hmc_chk 0 (by simp) a ha b hb).1.1.2,
        (hmc_chk 0 (by simp) a ha b hb).1.2, (hmc_chk 0 (by simp) a ha b hb).2⟩
    · exact ⟨(hmc_chk 1 (by simp) a ha b hb).1.1.1, (hmc_chk 1 (by simp) a ha b hb).1.1.2,
        (hmc_chk 1 (by simp) a ha b hb).1.2, (hmc_chk 1 (by simp) a ha b hb).2⟩
    · have h27 := hmc_chk 1 (by simp) b hb a ha
      have hsym : sa2Lookup 27 a b = sa2Lookup 1 b a := by
        simpa using sa2Lookup_symm (d := 27) (a := a) (b := b) (by omega)
      rw [hsym]
      refine ⟨h27.1.1.1, h27.1.2, h27.1.1.2, by linarith [h27.2]⟩
    · rw [sa2Lookup_bucket h2 h26]
      exact ⟨(hmc_chk 2 (by simp) a ha b hb).1.1.1, (hmc_chk 2 (by simp) a ha b hb).1.1.2,
        (hmc_chk 2 (by simp) a ha b hb).1.2, (hmc_chk 2 (by simp) a ha b hb).2⟩
  change CausalCylinderLevel2SA 28 4 17 M
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Symmetry
    intro p q
    dsimp [M]
    have hd : (q.1.1 + 28 - p.1.1) % 28 < 28 := Nat.mod_lt _ (by decide)
    have hsym := sa2Lookup_symm (d := (q.1.1 + 28 - p.1.1) % 28) (a := locIdx p.2) (b := locIdx q.2) hd
    have hopp : (28 - (q.1.1 + 28 - p.1.1) % 28) % 28 = (p.1.1 + 28 - q.1.1) % 28 := by
      have hp := p.1.isLt
      have hq := q.1.isLt
      rcases Nat.lt_or_ge q.1.1 p.1.1 with hlt | hge
      · have h1 : (q.1.1 + 28 - p.1.1) % 28 = q.1.1 + 28 - p.1.1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (p.1.1 + 28 - q.1.1) % 28 = p.1.1 - q.1.1 := by
          rw [show p.1.1 + 28 - q.1.1 = (p.1.1 - q.1.1) + 28 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (q.1.1 + 28 - p.1.1) % 28 = q.1.1 - p.1.1 := by
          rw [show q.1.1 + 28 - p.1.1 = (q.1.1 - p.1.1) + 28 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rcases Nat.eq_or_lt_of_le hge with heq | hgt
        · rw [heq] at h1 ⊢
          simp
        · have h2 : (p.1.1 + 28 - q.1.1) % 28 = p.1.1 + 28 - q.1.1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
          omega
    rw [hsym, hopp]
  · -- Unit diagonal
    intro p
    dsimp [M]
    have h0 := hmc_pair 0 (locIdx p.2) (locIdx p.2) (by decide) (hloc_lt p.2) (hloc_lt p.2)
    have hp_self : (p.1.1 + 28 - p.1.1) % 28 = 0 := by simp
    rw [hp_self]
    have hle_den : sa2Lookup 0 (locIdx p.2) (locIdx p.2) ≤ denSA2 := by
      have ha := hloc_lt p.2
      unfold sa2Lookup
      simp only [↓reduceIte]
      have hoff := Nat.lt_trans (sa2PairOffset_lt_78 _ ha _ ha) (by decide : 78 < 300)
      exact (h_all_bounds _ hoff).2
    refine ⟨div_nonneg (by exact_mod_cast h0.1) hdenR.le, ?_⟩
    rw [div_le_one hdenR]
    exact_mod_cast hle_den
  · -- Pairwise McCormick
    intro p q
    dsimp [M]
    set d := (q.1.1 + 28 - p.1.1) % 28
    have hself_p : (p.1.1 + 28 - p.1.1) % 28 = 0 := by simp
    have hself_q : (q.1.1 + 28 - q.1.1) % 28 = 0 := by simp
    rw [hself_p, hself_q]
    have hbd := hmc_pair d (locIdx p.2) (locIdx q.2) (Nat.mod_lt _ (by decide)) (hloc_lt p.2) (hloc_lt q.2)
    refine ⟨div_nonneg (by exact_mod_cast hbd.1) hdenR.le,
      div_le_div_of_nonneg_right (by exact_mod_cast hbd.2.1) hdenR.le,
      div_le_div_of_nonneg_right (by exact_mod_cast hbd.2.2.1) hdenR.le, ?_⟩
    have hsubR : (sa2Lookup 0 (locIdx p.2) (locIdx p.2) : ℝ) +
        (sa2Lookup 0 (locIdx q.2) (locIdx q.2) : ℝ) - (denSA2 : ℝ) ≤
        (sa2Lookup d (locIdx p.2) (locIdx q.2) : ℝ) := by exact_mod_cast hbd.2.2.2
    rw [← sub_nonneg]
    have hid : (sa2Lookup d (locIdx p.2) (locIdx q.2) : ℝ) / (denSA2 : ℝ) -
        ((sa2Lookup 0 (locIdx p.2) (locIdx p.2) : ℝ) / (denSA2 : ℝ) +
          (sa2Lookup 0 (locIdx q.2) (locIdx q.2) : ℝ) / (denSA2 : ℝ) - 1) =
        ((sa2Lookup d (locIdx p.2) (locIdx q.2) : ℝ) -
          ((sa2Lookup 0 (locIdx p.2) (locIdx p.2) : ℝ) +
            (sa2Lookup 0 (locIdx q.2) (locIdx q.2) : ℝ) - (denSA2 : ℝ))) / (denSA2 : ℝ) := by
      field_simp [hdenR.ne']
    rw [hid]
    exact div_nonneg (by linarith) hdenR.le
  · -- Bilinear z_{t,i}
    intro t i hB
    dsimp [M]
    have hself : (t.1 + 28 - t.1) % 28 = 0 := by simp
    rw [hself]
    have hb := h_bilin i.1 i.isLt
    have hlocz : locIdx (2, i) = 8 + i.1 := by simp [locIdx]
    have hlocx0 : locIdx (0, ⟨0, hB⟩) = 0 := rfl
    have hlocxi : locIdx (0, i) = i.1 := by simp [locIdx]
    change (sa2Lookup 0 (locIdx (2, i)) (locIdx (2, i)) : ℝ) / (denSA2 : ℝ) =
        (sa2Lookup 0 (locIdx (0, ⟨0, hB⟩)) (locIdx (0, i)) : ℝ) / (denSA2 : ℝ)
    rw [hlocz, hlocx0, hlocxi, hb]
  · -- Level-1 CausalCylinderFreeLP marginals
    have hunit : ∀ p : CylVar 28 4, 0 ≤ M p p ∧ M p p ≤ 1 := fun p => by
      dsimp [M]
      have hself : (p.1.1 + 28 - p.1.1) % 28 = 0 := by simp
      rw [hself]
      have h0 := hmc_pair 0 (locIdx p.2) (locIdx p.2) (by decide) (hloc_lt p.2) (hloc_lt p.2)
      have hoff := Nat.lt_trans (sa2PairOffset_lt_78 _ (hloc_lt p.2) _ (hloc_lt p.2)) (by decide : 78 < 300)
      have hle_den : sa2Lookup 0 (locIdx p.2) (locIdx p.2) ≤ denSA2 := by
        unfold sa2Lookup; simp only [↓reduceIte]; exact (h_all_bounds _ hoff).2
      exact ⟨div_nonneg (by exact_mod_cast h0.1) hdenR.le,
        (div_le_one hdenR).mpr (by exact_mod_cast hle_den)⟩
    refine ⟨fun t i => hunit (t, 0, i), fun t i => hunit (t, 1, i), fun t i => hunit (t, 2, i),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro t i
      split_ifs with hi0
      · dsimp [M]
        have hself : (t.1 + 28 - t.1) % 28 = 0 := by simp
        rw [hself]
        have hi_eq : i = 0 := Fin.ext hi0
        subst hi_eq
        have hlocz : locIdx (2, 0) = 8 := rfl
        have hlocx : locIdx (0, 0) = 0 := rfl
        rw [hlocz, hlocx, h_m_z0]
      · have hbi := h_bilin i.1 i.isLt
        dsimp [M]
        have hself : (t.1 + 28 - t.1) % 28 = 0 := by simp
        rw [hself]
        have hlocz : locIdx (2, i) = 8 + i.1 := by simp [locIdx]
        have hlocx0 : locIdx (0, ⟨0, Fin.pos i⟩) = 0 := rfl
        have hlocxi : locIdx (0, i) = i.1 := by simp [locIdx]
        have hbd := hmc_pair 0 0 i.1 (by decide) (by decide) (by have := i.isLt; omega)
        change (sa2Lookup 0 (locIdx (2, i)) (locIdx (2, i)) : ℝ) / (denSA2 : ℝ) ≤
            (sa2Lookup 0 (locIdx (0, ⟨0, Fin.pos i⟩)) (locIdx (0, ⟨0, Fin.pos i⟩)) : ℝ) / (denSA2 : ℝ) ∧
          (sa2Lookup 0 (locIdx (2, i)) (locIdx (2, i)) : ℝ) / (denSA2 : ℝ) ≤
            (sa2Lookup 0 (locIdx (0, i)) (locIdx (0, i)) : ℝ) / (denSA2 : ℝ) ∧
          (sa2Lookup 0 (locIdx (0, ⟨0, Fin.pos i⟩)) (locIdx (0, ⟨0, Fin.pos i⟩)) : ℝ) / (denSA2 : ℝ) +
              (sa2Lookup 0 (locIdx (0, i)) (locIdx (0, i)) : ℝ) / (denSA2 : ℝ) - 1 ≤
            (sa2Lookup 0 (locIdx (2, i)) (locIdx (2, i)) : ℝ) / (denSA2 : ℝ)
        rw [hlocz, hlocx0, hlocxi, hbi]
        refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast hbd.2.1) hdenR.le,
          div_le_div_of_nonneg_right (by exact_mod_cast hbd.2.2.1) hdenR.le, ?_⟩
        have hsubR : (sa2Lookup 0 0 0 : ℝ) + (sa2Lookup 0 i.1 i.1 : ℝ) - (denSA2 : ℝ) ≤
            (sa2Lookup 0 0 i.1 : ℝ) := by exact_mod_cast hbd.2.2.2
        rw [← sub_nonneg]
        have hid : (sa2Lookup 0 0 i.1 : ℝ) / (denSA2 : ℝ) -
            ((sa2Lookup 0 0 0 : ℝ) / (denSA2 : ℝ) + (sa2Lookup 0 i.1 i.1 : ℝ) / (denSA2 : ℝ) - 1) =
            ((sa2Lookup 0 0 i.1 : ℝ) -
              ((sa2Lookup 0 0 0 : ℝ) + (sa2Lookup 0 i.1 i.1 : ℝ) - (denSA2 : ℝ))) / (denSA2 : ℝ) := by
          field_simp [hdenR.ne']
        rw [hid]
        exact div_nonneg (by linarith) hdenR.le
    · intro t hB
      dsimp [M]
      have hself : (t.1 + 28 - t.1) % 28 = 0 := by simp
      rw [hself]
      have hlocc : locIdx (1, ⟨0, hB⟩) = 4 := rfl
      have hlocx : locIdx (0, ⟨0, hB⟩) = 0 := rfl
      change (sa2Lookup 0 (locIdx (1, ⟨0, hB⟩)) (locIdx (1, ⟨0, hB⟩)) : ℝ) / (denSA2 : ℝ) =
        (sa2Lookup 0 (locIdx (0, ⟨0, hB⟩)) (locIdx (0, ⟨0, hB⟩)) : ℝ) / (denSA2 : ℝ)
      rw [hlocc, hlocx, h_m_c0]
    · intro t i hi
      dsimp [M]
      have hself1 : (t.1 + 28 - t.1) % 28 = 0 := by simp
      have hself2 : ((t.1 + 1) % 28 + 28 - (t.1 + 1) % 28) % 28 = 0 := by simp
      rw [hself1, hself2]
      have hm := h_m_mid i.1 (by have := i.isLt; omega)
      have hlx : locIdx (0, i) = i.1 := by simp [locIdx]
      have hlz : locIdx (2, ⟨i.1 - 1, by omega⟩) = 8 + i.1 - 1 := by simp [locIdx]; omega
      have hlc1 : locIdx (1, ⟨i.1 - 1, by omega⟩) = 4 + i.1 - 1 := by simp [locIdx]; omega
      have hlxp : locIdx (0, ⟨i.1 - 1, by omega⟩) = i.1 - 1 := by simp [locIdx]
      have hlc : locIdx (1, i) = 4 + i.1 := by simp [locIdx]
      rw [hlx, hlz, hlc1, hlxp, hlc]
      have hmR : (sa2Lookup 0 i.1 i.1 : ℝ) + (sa2Lookup 0 (8 + i.1 - 1) (8 + i.1 - 1) : ℝ) +
          (sa2Lookup 0 (4 + i.1 - 1) (4 + i.1 - 1) : ℝ) =
          (sa2Lookup 0 (i.1 - 1) (i.1 - 1) : ℝ) + 2 * (sa2Lookup 0 (4 + i.1) (4 + i.1) : ℝ) := by
        exact_mod_cast hm
      field_simp [hdenR.ne']
      linarith
    · intro t hB
      dsimp [M]
      have hself1 : (t.1 + 28 - t.1) % 28 = 0 := by simp
      have hself2 : ((t.1 + 1) % 28 + 28 - (t.1 + 1) % 28) % 28 = 0 := by simp
      rw [hself1, hself2]
      have hlz : locIdx (2, ⟨3, by decide⟩) = 11 := rfl
      have hlc : locIdx (1, ⟨3, by decide⟩) = 7 := rfl
      have hlx : locIdx (0, ⟨3, by decide⟩) = 3 := rfl
      change (sa2Lookup 0 (locIdx (2, ⟨3, by decide⟩)) (locIdx (2, ⟨3, by decide⟩)) : ℝ) / (denSA2 : ℝ) +
          (sa2Lookup 0 (locIdx (1, ⟨3, by decide⟩)) (locIdx (1, ⟨3, by decide⟩)) : ℝ) / (denSA2 : ℝ) =
        (sa2Lookup 0 (locIdx (0, ⟨3, by decide⟩)) (locIdx (0, ⟨3, by decide⟩)) : ℝ) / (denSA2 : ℝ)
      rw [hlz, hlc, hlx]
      have htR : (sa2Lookup 0 11 11 : ℝ) + (sa2Lookup 0 7 7 : ℝ) = (sa2Lookup 0 3 3 : ℝ) := by
        exact_mod_cast h_m_top
      field_simp [hdenR.ne']
      linarith
    · intro hB
      dsimp [M]
      have hterm : ∀ t : Fin 28,
          (sa2Lookup ((t.1 + 28 - t.1) % 28) (locIdx (0, ⟨0, hB⟩)) (locIdx (0, ⟨0, hB⟩)) : ℝ) /
            (denSA2 : ℝ) = (sa2Lookup 0 0 0 : ℝ) / (denSA2 : ℝ) := fun t => by
        have hself : (t.1 + 28 - t.1) % 28 = 0 := by simp
        have hlx : locIdx (0, ⟨0, hB⟩) = 0 := rfl
        rw [hself, hlx]
      change (∑ t : Fin 28,
          (sa2Lookup ((t.1 + 28 - t.1) % 28) (locIdx (0, ⟨0, hB⟩)) (locIdx (0, ⟨0, hB⟩)) : ℝ) /
            (denSA2 : ℝ)) = (17 : ℝ)
      rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hwR : (28 : ℝ) * (sa2Lookup 0 0 0 : ℝ) = (17 : ℝ) * (denSA2 : ℝ) := by
        exact_mod_cast h_m_wt
      field_simp [hdenR.ne']
      norm_num
      linarith
  · -- Full Level-2 RLT slice equations across all (t, r)
    intro hS hB t r
    dsimp [M]
    set d := (r.1.1 + 28 - t.1) % 28
    have hd_lt : d < 28 := Nat.mod_lt _ (by decide)
    have hd1 : (r.1.1 + 28 - (t.1 + 1) % 28) % 28 = (d + 27) % 28 :=
      mod_step_sub t.1 r.1.1 t.isLt r.1.isLt
    have hr_spec : ∃ d0, (d0 = 0 ∨ d0 = 1 ∨ d0 = 2 ∨ d0 = 27 ∨ d0 = 3) ∧
        (∀ a < 12, sa2Lookup d a (locIdx r.2) = sa2Lookup d0 a (locIdx r.2)) ∧
        (∀ a < 12, sa2Lookup ((d + 27) % 28) a (locIdx r.2) =
          sa2Lookup ((d0 + 27) % 28) a (locIdx r.2)) := by
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 27 ∨ (3 ≤ d ∧ d ≤ 26)) with
        h0 | h1 | h2 | h27 | ⟨h3, h26⟩
      · exact ⟨0, by omega, fun a _ => by rw [h0], fun a _ => by rw [h0]⟩
      · exact ⟨1, by omega, fun a _ => by rw [h1], fun a _ => by rw [h1]⟩
      · exact ⟨2, by omega, fun a _ => by rw [h2], fun a _ => by rw [h2]⟩
      · exact ⟨27, by omega, fun a _ => by rw [h27], fun a _ => by rw [h27]⟩
      · refine ⟨3, by omega, fun a _ => ?_, fun a _ => ?_⟩
        · exact (sa2Lookup_bucket (by omega) h26).trans (sa2Lookup_bucket (by decide) (by decide)).symm
        · have hm : (d + 27) % 28 = d - 1 := by
            rw [show d + 27 = (d - 1) + 28 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hm3 : (3 + 27) % 28 = 2 := by decide
          rw [hm, hm3]
          exact sa2Lookup_bucket (by omega) (by omega)
    obtain ⟨d0, hd0_mem, hL0, hL1⟩ := hr_spec
    have hpack := hrlt_chk d0 hd0_mem (locIdx r.2) (hloc_lt r.2)
    rcases hpack with ⟨⟨⟨hz0, hc0⟩, hmid⟩, htop⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hlz : locIdx (2, ⟨0, hB⟩) = 8 := rfl
      have hlx : locIdx (0, ⟨0, hB⟩) = 0 := rfl
      change (sa2Lookup d (locIdx (2, ⟨0, hB⟩)) (locIdx r.2) : ℝ) / (denSA2 : ℝ) =
        (sa2Lookup d (locIdx (0, ⟨0, hB⟩)) (locIdx r.2) : ℝ) / (denSA2 : ℝ)
      rw [hlz, hlx, hL0 8 (by decide), hL0 0 (by decide), hz0]
    · have hlc : locIdx (1, ⟨0, hB⟩) = 4 := rfl
      have hlx : locIdx (0, ⟨0, hB⟩) = 0 := rfl
      change (sa2Lookup d (locIdx (1, ⟨0, hB⟩)) (locIdx r.2) : ℝ) / (denSA2 : ℝ) =
        (sa2Lookup d (locIdx (0, ⟨0, hB⟩)) (locIdx r.2) : ℝ) / (denSA2 : ℝ)
      rw [hlc, hlx, hL0 4 (by decide), hL0 0 (by decide), hc0]
    · intro i hi
      have hmi := hmid i.1 (by have := i.isLt; omega)
      have hlx : locIdx (0, i) = i.1 := by simp [locIdx]
      have hlz : locIdx (2, ⟨i.1 - 1, by omega⟩) = 8 + i.1 - 1 := by simp [locIdx]; omega
      have hlc1 : locIdx (1, ⟨i.1 - 1, by omega⟩) = 4 + i.1 - 1 := by simp [locIdx]; omega
      have hlxp : locIdx (0, ⟨i.1 - 1, by omega⟩) = i.1 - 1 := by simp [locIdx]
      have hlc : locIdx (1, i) = 4 + i.1 := by simp [locIdx]
      rw [hlx, hlz, hlc1, hlxp, hlc, hd1,
        hL0 i.1 (by have := i.isLt; omega),
        hL0 (8 + i.1 - 1) (by have := i.isLt; omega),
        hL0 (4 + i.1 - 1) (by have := i.isLt; omega),
        hL1 (i.1 - 1) (by have := i.isLt; omega),
        hL0 (4 + i.1) (by have := i.isLt; omega)]
      have hmiR : (sa2Lookup d0 i.1 (locIdx r.2) : ℝ) +
          (sa2Lookup d0 (8 + i.1 - 1) (locIdx r.2) : ℝ) +
          (sa2Lookup d0 (4 + i.1 - 1) (locIdx r.2) : ℝ) =
          (sa2Lookup ((d0 + 27) % 28) (i.1 - 1) (locIdx r.2) : ℝ) +
            2 * (sa2Lookup d0 (4 + i.1) (locIdx r.2) : ℝ) := by
        exact_mod_cast hmi
      field_simp [hdenR.ne']
      linarith
    · have hlz : locIdx (2, ⟨3, by decide⟩) = 11 := rfl
      have hlc : locIdx (1, ⟨3, by decide⟩) = 7 := rfl
      have hlx : locIdx (0, ⟨3, by decide⟩) = 3 := rfl
      change (sa2Lookup d (locIdx (2, ⟨3, by decide⟩)) (locIdx r.2) : ℝ) / (denSA2 : ℝ) +
          (sa2Lookup d (locIdx (1, ⟨3, by decide⟩)) (locIdx r.2) : ℝ) / (denSA2 : ℝ) =
        (sa2Lookup ((r.1.1 + 28 - (t.1 + 1) % 28) % 28) (locIdx (0, ⟨3, by decide⟩)) (locIdx r.2) : ℝ) /
          (denSA2 : ℝ)
      rw [hlz, hlc, hlx, hd1, hL0 11 (by decide), hL0 7 (by decide), hL1 3 (by decide)]
      have htopR : (sa2Lookup d0 11 (locIdx r.2) : ℝ) + (sa2Lookup d0 7 (locIdx r.2) : ℝ) =
          (sa2Lookup ((d0 + 27) % 28) 3 (locIdx r.2) : ℝ) := by
        exact_mod_cast htop
      field_simp [hdenR.ne']
      linarith
  · -- Full Level-2 RLT weight equation
    intro hB r
    dsimp [M]
    have hself : (r.1.1 + 28 - r.1.1) % 28 = 0 := by simp
    have hlx : locIdx (0, ⟨0, hB⟩) = 0 := rfl
    change (∑ t : Fin 28, (sa2Lookup ((r.1.1 + 28 - t.1) % 28) (locIdx (0, ⟨0, hB⟩)) (locIdx r.2) : ℝ) /
        (denSA2 : ℝ)) =
      (17 : ℝ) * ((sa2Lookup ((r.1.1 + 28 - r.1.1) % 28) (locIdx r.2) (locIdx r.2) : ℝ) / (denSA2 : ℝ))
    rw [hself, hlx]
    have hsum_bij : (∑ t : Fin 28, sa2Lookup ((r.1.1 + 28 - t.1) % 28) 0 (locIdx r.2)) =
        ∑ d ∈ Finset.range 28, sa2Lookup d 0 (locIdx r.2) := by
      have h_eq : ∑ d ∈ Finset.range 28, sa2Lookup d 0 (locIdx r.2) =
          ∑ d : Fin 28, sa2Lookup d.1 0 (locIdx r.2) :=
        (Fin.sum_univ_eq_sum_range (fun d => sa2Lookup d 0 (locIdx r.2)) 28).symm
      rw [h_eq]
      refine Fintype.sum_bijective
        (fun t : Fin 28 => (⟨(r.1.1 + 28 - t.1) % 28, Nat.mod_lt _ (by decide)⟩ : Fin 28))
        ?_
        (fun t => sa2Lookup ((r.1.1 + 28 - t.1) % 28) 0 (locIdx r.2))
        (fun d => sa2Lookup d.1 0 (locIdx r.2))
        (fun _ => rfl)
      constructor
      · intro t₁ t₂ heq
        have hv : (r.1.1 + 28 - t₁.1) % 28 = (r.1.1 + 28 - t₂.1) % 28 := congrArg Fin.val heq
        have h1 := t₁.isLt
        have h2 := t₂.isLt
        have hr := r.1.isLt
        ext; omega
      · intro d
        refine ⟨⟨(r.1.1 + 28 - d.1) % 28, Nat.mod_lt _ (by decide)⟩, ?_⟩
        ext
        have hd := d.isLt
        have hr := r.1.isLt
        simp only
        omega
    have hsum_cast : (∑ t : Fin 28, (sa2Lookup ((r.1.1 + 28 - t.1) % 28) 0 (locIdx r.2) : ℝ) / (denSA2 : ℝ)) =
        ((∑ t : Fin 28, sa2Lookup ((r.1.1 + 28 - t.1) % 28) 0 (locIdx r.2) : Int) : ℝ) / (denSA2 : ℝ) := by
      rw [← Finset.sum_div, Int.cast_sum]
    rw [hsum_cast, hsum_bij, list_sum_range28_eq]
    have hwr := hwt_chk (locIdx r.2) (hloc_lt r.2)
    rw [hwr]
    push_cast
    ring

/-- Existential wrapper preserving backwards-compatible signature for `B-63`. -/
theorem checkCylinderSA2Cert_sound (hc : checkCylinderSA2Cert = true) :
    ∃ M : CylVar 28 4 → CylVar 28 4 → ℝ, CausalCylinderLevel2SA 28 4 17 M :=
  ⟨sa2Moment, checkCylinderSA2Cert_witness_sound hc⟩

/-- **Barrier `B-63` (`free_word_level2_sherali_adams_cylinder_barrier`):**
for `(S = 28, A = 17, B = 4)` (`D = 2^28 - 3^17 = 139,295,293 > 2^27`, `gcd(28, 17) = 1`, where
zero integer cycles exist), upgrading `CausalCylinderFreeLP` to the full **Level-2 Sherali–Adams
/ Pauli RLT** relaxation `CausalCylinderLevel2SA` STILL admits an exact valid pseudodistribution `M`!
(Whereas fixing `w` + slice-0 Degree-2 Pauli RLT rejects every `ℤ[1/6]` ghost immediately.) -/
theorem free_word_level2_sherali_adams_cylinder_barrier :
    ((2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - 3 ^ 17) ∧
    Nat.Coprime 28 17 ∧
    ∃ M : CylVar 28 4 → CylVar 28 4 → ℝ, CausalCylinderLevel2SA 28 4 17 M :=
  ⟨by norm_num, by decide, checkCylinderSA2Cert_sound checkCylinderSA2Cert_valid⟩

/-- Non-vacuity (`> 2^27`): exercises `causal_cylinder_pauli_rlt_refutes_ghostWord28` (`2^28 - 9 > 2^27`)
and `free_word_level2_sherali_adams_cylinder_barrier` (`2^28 - 3^17 > 2^27`). -/
example :
    ((2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - 9) ∧
    ((2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - 3 ^ 17) ∧
    checkCylinderSA2Cert = true :=
  ⟨by norm_num, by norm_num, checkCylinderSA2Cert_valid⟩

end CollatzSynthesis.CylinderPauliRLTLift

#print axioms CollatzSynthesis.CylinderPauliRLTLift.causal_cylinder_row_step_identity
#print axioms CollatzSynthesis.CylinderPauliRLTLift.causal_cylinder_fixed_word_cycle_eq
#print axioms CollatzSynthesis.CylinderPauliRLTLift.causal_cylinder_fixed_word_pauli_rlt_integrality
#print axioms CollatzSynthesis.CylinderPauliRLTLift.causal_cylinder_pauli_rlt_refutes_ghostWord28
#print axioms CollatzSynthesis.CylinderPauliRLTLift.checkCylinderSA2Cert_valid
#print axioms CollatzSynthesis.CylinderPauliRLTLift.checkCylinderSA2Cert_sound
#print axioms CollatzSynthesis.CylinderPauliRLTLift.free_word_level2_sherali_adams_cylinder_barrier
