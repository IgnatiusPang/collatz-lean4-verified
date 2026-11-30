/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.PauliBooleanCarryBarrier
import CollatzAnalytic.KummerWordCPolyEvalOne

/-!
# Stab #2 Side A: Full Degree-2 Pauli RLT (`(E0) + (Ek) + IsMcCormick`) Universal Integrality

Closes the `B-57` bosonic-ghost loophole completely: whereas naive McCormick relaxation of
`(X - m)(X - m - 1) ≥ 0` failed at `m = 2^(k-1) - 1, b_i = 1/2, y_{ij} = 0` (`B-57`), adding
the `L` degree-2 Sherali–Adams / Pauli RLT equations `(Ek)`:
  `D * (2^k * b k + ∑_{j ≠ k} 2^j * symY y k j) = C * b k`
forces **every** real solution `(b, y)` of `(E0) + (Ek) + IsMcCormick` with `D > 0` to be
an **exact binary integer** (`∀ i, b i = 0 ∨ b i = 1`, `C = D * N` for `N < 2^L`), leaving
**zero fractional or bosonic ghosts** at any width `L : ℕ` or denominator `D > 0`.
-/

namespace CollatzSynthesis.PauliRLTIntegrality

open scoped BigOperators
open CollatzSynthesis.PauliBooleanCarryBarrier

/-- Symmetrized McCormick product variable `y_{kj}` for `0 ≤ k, j < L` (`y_{kk} = b_k`). -/
noncomputable def symY {L : ℕ} (b : Fin L → ℝ) (y : Fin L → Fin L → ℝ) (k j : Fin L) : ℝ :=
  if k.1 < j.1 then y k j else if j.1 < k.1 then y j k else b k

/-- `k`-th Degree-2 Pauli RLT linear combination `2^k b_k + ∑_{j ≠ k} 2^j y_{kj}`. -/
noncomputable def pauliRLTRow (L : ℕ) (b : Fin L → ℝ) (y : Fin L → Fin L → ℝ) (k : Fin L) : ℝ :=
  ∑ j : Fin L, (2 : ℝ) ^ j.1 * symY b y k j

/-- Symmetric upper/lower McCormick bounds (`0 ≤ b_i ≤ 1`, `max(0, b_i + b_j - 1) ≤ y_{ij} ≤ min(b_i, b_j)`
for `i < j`). Equivalent to `IsMcCormick` for symmetric `y`. -/
def IsSymMcCormick (L : ℕ) (b : Fin L → ℝ) (y : Fin L → Fin L → ℝ) : Prop :=
  (∀ i : Fin L, 0 ≤ b i ∧ b i ≤ 1) ∧
  (∀ i j : Fin L, i.1 < j.1 →
    0 ≤ y i j ∧ y i j ≤ b i ∧ y i j ≤ b j ∧ b i + b j - 1 ≤ y i j)

lemma symY_bounds {L : ℕ} {b : Fin L → ℝ} {y : Fin L → Fin L → ℝ}
    (hmc : IsSymMcCormick L b y) (k j : Fin L) :
    0 ≤ symY b y k j ∧ symY b y k j ≤ b k ∧ symY b y k j ≤ b j ∧
      b k + b j - 1 ≤ symY b y k j := by
  unfold symY
  split_ifs with h1 h2
  · exact hmc.2 k j h1
  · have h := hmc.2 j k h2
    exact ⟨h.1, h.2.2.1, h.2.1, by linarith [h.2.2.2]⟩
  · have hjk : j = k := Fin.ext (by omega)
    subst hjk
    have hb := hmc.1 j
    exact ⟨hb.1, le_rfl, le_rfl, by linarith⟩

private lemma sum_two_pow_fin (n : ℕ) :
    ∑ i : Fin n, (2 : ℝ) ^ i.1 = (2 : ℝ) ^ n - 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- **Key Top-Bit Peeling Lemma:**
under `(E0)`, `(E_{L-1})`, and `IsSymMcCormick`, the top bit `b_{L-1}` must satisfy
`b_{L-1} = 0 ∨ b_{L-1} = 1` (because fractional `0 < b_{L-1} < 1` forces
`2^(L-1) ≤ C/D ≤ 2^(L-1) - 1`, an immediate contradiction). -/
theorem pauli_rlt_top_bit_binary : ∀ (n : ℕ) (b : Fin (n + 1) → ℝ) (y : Fin (n + 1) → Fin (n + 1) → ℝ)
    (D C : ℝ), 0 < D → IsSymMcCormick (n + 1) b y →
    D * pauliLinVal (n + 1) b = C →
    D * pauliRLTRow (n + 1) b y (Fin.last n) = C * b (Fin.last n) →
    b (Fin.last n) = 0 ∨ b (Fin.last n) = 1 := by
  intro n b y D C hD hmc hE0 hEtop
  set top : Fin (n + 1) := Fin.last n
  have htop_val : top.1 = n := rfl
  -- Lower bound from (E_{top}): D * 2^n * b_top ≤ C * b_top
  have hlo : D * (2 : ℝ) ^ n * b top ≤ C * b top := by
    have hsplit : (2 : ℝ) ^ n * b top ≤ pauliRLTRow (n + 1) b y top := by
      unfold pauliRLTRow
      have hnonneg : ∀ j : Fin (n + 1), 0 ≤ (2 : ℝ) ^ j.1 * symY b y top j := fun j =>
        mul_nonneg (by positivity) (symY_bounds hmc top j).1
      have hterm := Finset.single_le_sum (f := fun j : Fin (n + 1) => (2 : ℝ) ^ j.1 * symY b y top j)
        (fun j _ => hnonneg j) (Finset.mem_univ top)
      have hsym_self : symY b y top top = b top := by simp [symY]
      simpa [htop_val, hsym_self] using hterm
    have hmul := mul_le_mul_of_nonneg_left hsplit hD.le
    linarith
  -- Upper bound from (E0) - (E_{top}): C * (1 - b_top) ≤ D * (2^n - 1) * (1 - b_top)
  have hhi : C * (1 - b top) ≤ D * ((2 : ℝ) ^ n - 1) * (1 - b top) := by
    have hdiff : pauliLinVal (n + 1) b - pauliRLTRow (n + 1) b y top =
        ∑ j : Fin (n + 1), (2 : ℝ) ^ j.1 * (b j - symY b y top j) := by
      unfold pauliLinVal pauliRLTRow
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hterm_le : ∀ j : Fin (n + 1),
        (2 : ℝ) ^ j.1 * (b j - symY b y top j) ≤
          if j = top then 0 else (2 : ℝ) ^ j.1 * (1 - b top) := by
      intro j
      split_ifs with hj
      · subst hj
        have hs : symY b y top top = b top := by simp [symY]
        simp [hs]
      · have hbd := (symY_bounds hmc top j).2.2.2
        have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ j.1 := by positivity
        nlinarith
    have hsum_cast : (∑ j : Fin (n + 1), if j = top then (0 : ℝ) else (2 : ℝ) ^ j.1) =
        ∑ j : Fin n, (2 : ℝ) ^ j.1 := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (if (Fin.last n : Fin (n + 1)) = top then (0 : ℝ) else (2 : ℝ) ^ n) = 0 := by
        simp [top]
      have hcast : ∀ j : Fin n,
          (if j.castSucc = top then (0 : ℝ) else (2 : ℝ) ^ j.castSucc.1) = (2 : ℝ) ^ j.1 := by
        intro j
        have hne : j.castSucc ≠ top := by
          intro heq
          have hv : j.1 = n := congrArg Fin.val heq
          omega
        simp [hne]
      rw [if_pos rfl, add_zero]
      exact Finset.sum_congr rfl fun j _ => hcast j
    have hsum_le : pauliLinVal (n + 1) b - pauliRLTRow (n + 1) b y top ≤
        ((2 : ℝ) ^ n - 1) * (1 - b top) := by
      calc pauliLinVal (n + 1) b - pauliRLTRow (n + 1) b y top
          = ∑ j : Fin (n + 1), (2 : ℝ) ^ j.1 * (b j - symY b y top j) := hdiff
        _ ≤ ∑ j : Fin (n + 1), if j = top then (0 : ℝ) else (2 : ℝ) ^ j.1 * (1 - b top) :=
            Finset.sum_le_sum fun j _ => hterm_le j
        _ = (∑ j : Fin (n + 1), if j = top then (0 : ℝ) else (2 : ℝ) ^ j.1) * (1 - b top) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
        _ = ((2 : ℝ) ^ n - 1) * (1 - b top) := by rw [hsum_cast, sum_two_pow_fin]
    have hmul := mul_le_mul_of_nonneg_left hsum_le hD.le
    linarith
  have hb01 := hmc.1 top
  have h1 : D * (2 : ℝ) ^ n * b top * (1 - b top) ≤ C * b top * (1 - b top) := by
    have h := mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr hb01.2)
    linarith
  have h2 : C * (1 - b top) * b top ≤ D * ((2 : ℝ) ^ n - 1) * (1 - b top) * b top :=
    mul_le_mul_of_nonneg_right hhi hb01.1
  have hprod : D * (b top * (1 - b top)) ≤ 0 := by
    have hid_prod : D * (b top * (1 - b top)) =
        D * (2 : ℝ) ^ n * b top * (1 - b top) - D * ((2 : ℝ) ^ n - 1) * (1 - b top) * b top := by ring
    have hc_comm : C * (1 - b top) * b top = C * b top * (1 - b top) := by ring
    linarith
  have hprod_eq : b top * (1 - b top) = 0 := by
    have hnn : 0 ≤ b top * (1 - b top) := mul_nonneg hb01.1 (sub_nonneg.mpr hb01.2)
    nlinarith
  rcases mul_eq_zero.mp hprod_eq with hz | ho
  · left; exact hz
  · right; linarith

/-- **Universal Degree-2 Pauli RLT Integrality (`pauli_rlt_forces_integer`):**
for **every** bit width `L : ℕ`, **every** `D > 0`, and **every** `C : ℝ`, any solution `(b, y)` to
`(E0) + (Ek) + IsSymMcCormick` forces all bits binary (`∀ i, b i = 0 ∨ b i = 1`) and
`∃ N : ℕ, N < 2 ^ L ∧ C = D * (N : ℝ)`. Hence **zero bosonic ghosts exist at any `L`**. -/
theorem pauli_rlt_forces_integer : ∀ (L : ℕ) (b : Fin L → ℝ) (y : Fin L → Fin L → ℝ)
    (D C : ℝ), 0 < D → IsSymMcCormick L b y →
    D * pauliLinVal L b = C →
    (∀ k : Fin L, D * pauliRLTRow L b y k = C * b k) →
    (∀ i : Fin L, b i = 0 ∨ b i = 1) ∧ ∃ N : ℕ, N < 2 ^ L ∧ C = D * (N : ℝ) := by
  intro L
  induction L with
  | zero =>
    intro b y D C hD hmc hE0 _
    refine ⟨fun i => Fin.elim0 i, ⟨0, by norm_num, ?_⟩⟩
    simp only [pauliLinVal, Finset.univ_eq_empty, Finset.sum_empty, mul_zero] at hE0
    simp only [Nat.cast_zero, mul_zero]
    linarith
  | succ n ih =>
    intro b y D C hD hmc hE0 hEk
    have htop_bin : b (Fin.last n) = 0 ∨ b (Fin.last n) = 1 :=
      pauli_rlt_top_bit_binary n b y D C hD hmc hE0 (hEk (Fin.last n))
    let b' : Fin n → ℝ := fun i => b i.castSucc
    let y' : Fin n → Fin n → ℝ := fun i j => y i.castSucc j.castSucc
    let topBit : ℕ := if b (Fin.last n) = 1 then 1 else 0
    let C' : ℝ := C - D * (2 : ℝ) ^ n * b (Fin.last n)
    have hmc' : IsSymMcCormick n b' y' := by
      refine ⟨fun i => hmc.1 i.castSucc, fun i j hij => hmc.2 i.castSucc j.castSucc hij⟩
    have hE0' : D * pauliLinVal n b' = C' := by
      unfold pauliLinVal at hE0 ⊢
      rw [Fin.sum_univ_castSucc] at hE0
      dsimp [C', b']
      simp only [Fin.val_castSucc, Fin.val_last] at hE0 ⊢
      linarith
    have hEk' : ∀ k : Fin n, D * pauliRLTRow n b' y' k = C' * b' k := by
      intro k
      have hk := hEk k.castSucc
      have hsym_last : symY b y k.castSucc (Fin.last n) = b k.castSucc * b (Fin.last n) := by
        rcases symY_bounds hmc k.castSucc (Fin.last n) with ⟨hbd1, hbd2, hbd3, hbd4⟩
        rcases htop_bin with hb0 | hb1
        · rw [hb0, mul_zero]; linarith
        · rw [hb1, mul_one]; linarith
      unfold pauliRLTRow at hk ⊢
      rw [Fin.sum_univ_castSucc] at hk
      have hsub_sum : ∑ j : Fin n, (2 : ℝ) ^ j.1 * symY b' y' k j =
          ∑ i : Fin n, (2 : ℝ) ^ i.castSucc.1 * symY b y k.castSucc i.castSucc :=
        Finset.sum_congr rfl fun j _ => rfl
      rw [hsub_sum]
      simp only [Fin.val_last, Fin.val_castSucc, hsym_last] at hk ⊢
      dsimp [C', b']
      linarith
    obtain ⟨hb'_bin, N', hN'_lt, hC'⟩ := ih b' y' D C' hD hmc' hE0' hEk'
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.lastCases htop_bin (fun j => hb'_bin j) i
    · rcases htop_bin with hb0 | hb1
      · refine ⟨N', lt_trans hN'_lt (by
            rw [pow_succ]; nlinarith [Nat.two_pow_pos n]), ?_⟩
        dsimp [C'] at hC'
        rw [hb0] at hC'
        linarith
      · refine ⟨N' + 2 ^ n, ?_, ?_⟩
        · rw [pow_succ]; omega
        · dsimp [C'] at hC'
          rw [hb1] at hC'
          push_cast
          linarith

/-- Non-vacuity (`> 2^27`): Degree-2 Pauli RLT refutes `ghostWord28` (`D = 2^28 - 9 > 2^27`,
`C = 5`, plus arbitrary integer shifts `C = m * D + 5`) across **every** bit width `L : ℕ`! -/
example (L m : ℕ) (b : Fin L → ℝ) (y : Fin L → Fin L → ℝ)
    (hmc : IsSymMcCormick L b y)
    (hE0 : ((2 ^ 28 - 9 : ℕ) : ℝ) * pauliLinVal L b = ((m * (2 ^ 28 - 9) + 5 : ℕ) : ℝ))
    (hEk : ∀ k : Fin L, ((2 ^ 28 - 9 : ℕ) : ℝ) * pauliRLTRow L b y k =
      ((m * (2 ^ 28 - 9) + 5 : ℕ) : ℝ) * b k) : False := by
  have hDpos : (0 : ℝ) < ((2 ^ 28 - 9 : ℕ) : ℝ) := by norm_num
  obtain ⟨_, N, _, hC⟩ := pauli_rlt_forces_integer L b y ((2 ^ 28 - 9 : ℕ) : ℝ)
    ((m * (2 ^ 28 - 9) + 5 : ℕ) : ℝ) hDpos hmc hE0 hEk
  have hnat : m * (2 ^ 28 - 9) + 5 = (2 ^ 28 - 9) * N := by
    exact_mod_cast hC
  have hdvd : (2 ^ 28 - 9) ∣ 5 := ⟨N - m, by omega⟩
  have hle : 2 ^ 28 - 9 ≤ 5 := Nat.le_of_dvd (by decide) hdvd
  omega

end CollatzSynthesis.PauliRLTIntegrality

#print axioms CollatzSynthesis.PauliRLTIntegrality.pauli_rlt_top_bit_binary
#print axioms CollatzSynthesis.PauliRLTIntegrality.pauli_rlt_forces_integer
