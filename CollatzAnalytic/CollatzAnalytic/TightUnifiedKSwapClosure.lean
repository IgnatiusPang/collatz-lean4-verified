/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.UnconditionalCycles
import CollatzAnalytic.UnconditionalTwoSwapCycles
import CollatzAnalytic.NoThreeSwapDefect2Cycles
import CollatzAnalytic.UnifiedKSwapClosure
import CollatzAnalytic.TightConstantCompanions

/-!
# Tight Unconditional Multi-Regime `k`-Swap Closure (`k ≤ 9`, Phase 74 Track 2)

Upgrades the unconditional all-`S` (`∀ m`) `k`-swap closure table from `k ≤ 6` (`S_lo = 53`,
`unconditionalKSwapCutoff`) to **`k ≤ 9`** by combining two stronger inputs already proved in
`CollatzAnalytic`:
1. **`m ≤ 34` ⇒ `S ≤ 69` trivial (`no_nontrivial_cycles_le_thirty_four_circuits`):**
   every nontrivial periodic Collatz trajectory has at least `35` circuits, hence `S ≥ 70`.
2. **Tight linear-form cutoff (`TightConstantCompanions.k_swap_tight_gap`):**
   `tightKSwapCutoff k D₀ = 20 * k * (k + D₀ + 31) ≤ 75235`, paired with `(c[7], c[8])`,
   `(c[9], c[10])`, and `[70, S₀)` kernel bridges (`exactBridgeCheck70`).

This closes nine rotated unconditional regimes `(k, D_rot)` across ALL periods `S : ℕ`:
`(1, ≤ 41)`, `(2, ≤ 18)`, `(3, ≤ 11)`, `(4, ≤ 7)`, `(5, ≤ 4)`, `(6, ≤ 3)`, `(7, ≤ 1)`, `(8, 0)`,
and `(9, 0)` (together with their circular `(k, D₀)` companions via `D_rot = 2 * D₀ + 1`,
notably extending circular `k = 4` from `D₀ ≤ 1` to **`D₀ ≤ 3`**).
-/

namespace CollatzAnalytic.TightUnifiedKSwapClosure

open scoped BigOperators
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.NoTwoSwapCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.QuasiBalancedKSwap
open CollatzAnalytic.CircularKSwapPigeonhole
open CollatzAnalytic.UnconditionalTwoSwapCycles
open CollatzAnalytic.NoThreeSwapDefect2Cycles
open CollatzAnalytic.UnifiedKSwapClosure
open CollatzAnalytic.TightConstantCompanions

/-!
## 1. Upgraded Small-Period Floor (`S ≤ 69 → m ≤ 34 → [1, 2]^k`)
-/

/-- In any `m`-circuit decomposition (`1 ≤ a i`, `1 ≤ b i`) of total length `S ≤ 69`, we have
`m ≤ 34`. -/
lemma circuit_count_le_34_of_S_le_69 {m : ℕ} (a b : Fin m → ℕ)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i)
    (hS : ∑ i, (a i + b i) ≤ 69) :
    m ≤ 34 := by
  have hm_le_A : m ≤ ∑ i : Fin m, a i := by
    calc m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, a i := Finset.sum_le_sum (fun i _ => ha i)
  have hm_le_B : m ≤ ∑ i : Fin m, b i := by
    calc m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, b i := Finset.sum_le_sum (fun i _ => hb i)
  have h_add : ∑ i, (a i + b i) = (∑ i, a i) + (∑ i, b i) := Finset.sum_add_distrib
  omega

/-- **Unconditional `1 ≤ m ≤ 34` Classification on `Fin m`:**
Upgrades `no_nontrivial_cycle_m_le_26_unconditional` using
`CollatzAnalytic.no_nontrivial_cycles_le_thirty_four_circuits`: every `1 ≤ m ≤ 34` circuit
cycle over `ℕ_{≥1}` satisfies `xc i = 1`, `yc i = 2`, `ac i = 1`, `bc i = 1` for every `i`. -/
theorem no_nontrivial_cycle_m_le_34_unconditional {m : ℕ}
    (hm_pos : 1 ≤ m) (hm34 : m ≤ 34)
    (xc yc ac bc : Fin m → ℕ)
    (hx_pos : ∀ i, 1 ≤ xc i)
    (hac : ∀ i, 1 ≤ ac i)
    (hbc : ∀ i, 1 ≤ bc i)
    (h_odd : ∀ i, 2 ^ (ac i) * (yc i + 1) = 3 ^ (ac i) * (xc i + 1))
    (hy_ev : ∀ i, Even (yc i))
    (h_fall : ∀ i : Fin m, yc i = 2 ^ (bc i) * xc ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩) :
    ∀ i : Fin m, xc i = 1 ∧ yc i = 2 ∧ ac i = 1 ∧ bc i = 1 := by
  have hxc_odd : ∀ i : Fin m, Odd (xc i) := by
    intro i
    obtain ⟨q, _, hqx, _⟩ := exists_odd_cofactor_of_circuit (xc i) (yc i) (ac i) (h_odd i) (hy_ev i)
    have ha1 := hac i
    have h_even_succ : Even (xc i + 1) := by
      rw [hqx, show ac i = (ac i - 1) + 1 by omega, pow_succ]
      exact ⟨q * 2 ^ (ac i - 1), by ring⟩
    rcases h_even_succ with ⟨u, hu⟩
    have hx1 := hx_pos i
    exact ⟨u - 1, by omega⟩
  have hxc_one : ∀ i : Fin m, xc i = 1 := by
    intro i
    let rot : Fin m → Fin m := fun j => ⟨(i.val + j.val) % m, Nat.mod_lt _ hm_pos⟩
    let xc' := fun j => xc (rot j)
    let yc' := fun j => yc (rot j)
    let ac' := fun j => ac (rot j)
    let bc' := fun j => bc (rot j)
    have h_fall' : ∀ j : Fin m,
        yc' j = 2 ^ (bc' j) * xc' ⟨(j.val + 1) % m, Nat.mod_lt _ hm_pos⟩ := by
      intro j
      dsimp [yc', bc', xc', rot]
      have h_mod_eq : (i.val + (j.val + 1) % m) % m = ((rot j).val + 1) % m := by
        dsimp [rot]
        rw [Nat.add_mod i.val ((j.val + 1) % m) m, Nat.mod_mod, ← Nat.add_mod,
            Nat.add_mod ((i.val + j.val) % m) 1 m, Nat.mod_mod, ← Nat.add_mod,
            add_assoc]
      have h_fin_eq : (⟨(i.val + (j.val + 1) % m) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) =
          ⟨((rot j).val + 1) % m, Nat.mod_lt _ hm_pos⟩ := by
        ext; exact h_mod_eq
      rw [h_fin_eq]
      exact h_fall (rot j)
    obtain ⟨cs, hlen, hv, hcyc⟩ := fin_circuits_to_validCircuits hm_pos xc' yc' ac' bc'
      (fun j => hx_pos (rot j)) (fun j => hac (rot j)) (fun j => hbc (rot j))
      (fun j => h_odd (rot j)) (fun j => hy_ev (rot j)) h_fall'
    have hne : cs ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
    have h_xc0 : xc' ⟨0, hm_pos⟩ = xc i := by
      dsimp [xc', rot]
      simp [Nat.mod_eq_of_lt i.isLt]
    have h_triv := CollatzAnalytic.no_nontrivial_cycles_le_thirty_four_circuits cs (xc' ⟨0, hm_pos⟩)
      hne (by omega) (hx_pos (rot ⟨0, hm_pos⟩)) hv hcyc
    rw [h_xc0] at h_triv
    rcases h_triv with h1 | h2 | h4
    · exact h1
    · exfalso; obtain ⟨u, hu⟩ := hxc_odd i; omega
    · exfalso; obtain ⟨u, hu⟩ := hxc_odd i; omega
  intro i
  have hxi : xc i = 1 := hxc_one i
  have hxnext : xc ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩ = 1 := hxc_one _
  have h_odd_i : 2 ^ (ac i) * (yc i + 1) = 3 ^ (ac i) * 2 := by
    simpa [hxi] using h_odd i
  have h_fall_i : yc i = 2 ^ (bc i) := by
    simpa [hxnext] using h_fall i
  have ha1 : ac i = 1 := by
    have ha_pos := hac i
    by_contra h_ne
    have ha2 : 2 ≤ ac i := by omega
    have h_dvd4 : 4 ∣ 2 ^ (ac i) := by
      have : 2 ^ 2 ∣ 2 ^ (ac i) := Nat.pow_dvd_pow 2 ha2
      simpa using this
    have h_dvd_rhs : 4 ∣ 3 ^ (ac i) * 2 :=
      dvd_trans h_dvd4 ⟨yc i + 1, by rw [h_odd_i]⟩
    have h_3_odd : 3 ^ (ac i) % 2 = 1 := by
      induction (ac i) with
      | zero => simp
      | succ k ihk => rw [pow_succ, Nat.mul_mod, ihk]
    rcases h_dvd_rhs with ⟨q, hq⟩
    omega
  have hyi : yc i = 2 := by
    rw [ha1, pow_one, pow_one] at h_odd_i
    omega
  have hb1 : bc i = 1 := by
    rw [hyi] at h_fall_i
    have hb_pos := hbc i
    by_contra h_ne
    have hb2 : 2 ≤ bc i := by omega
    have h4 : 2 ^ 2 ≤ 2 ^ (bc i) := Nat.pow_le_pow_right (by omega) hb2
    omega
  exact ⟨hxi, hyi, ha1, hb1⟩

private lemma per_mod_eq_tight {S : ℕ} (_hS : 1 ≤ S) (w : ℕ → Bool) (h_per : ∀ n, w (n + S) = w n) :
    ∀ n, w n = w (n % S) := by
  intro n
  have h_mul : ∀ q_idx rem, w (rem + q_idx * S) = w rem := by
    intro q_idx rem
    induction q_idx with
    | zero => simp
    | succ q_idx ih => rw [Nat.succ_mul, ← add_assoc, h_per, ih]
  conv_lhs => rw [(Nat.div_add_mod n S).symm, mul_comm, add_comm]
  exact h_mul (n / S) (n % S)

/-- Any non-constant `S`-periodic Collatz trajectory with `2 ≤ S ≤ 69` is strictly `{1, 2}`
alternating (`∀ n, x n = 1 ∨ x n = 2` and `∀ n, w (n + 1) = !(w n)`), unconditionally. -/
lemma periodic_cycle_le_69_trivial {S : ℕ} (hS2 : 2 ≤ S) (hS69 : S ≤ 69)
    (x : ℕ → ℕ) (hx_pos : ∀ n, 1 ≤ x n) (h_per_x : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool) (h_per_w : ∀ n, w (n + S) = w n)
    (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (h_has_true : ∃ n < S, w n = true) (h_has_false : ∃ n < S, w n = false) :
    (∀ n, x n = 1 ∨ x n = 2) ∧ (∀ n, w (n + 1) = !(w n)) := by
  obtain ⟨m, hm_pos, xc, yc, ac, bc, hxc_mem, hac, hbc, h_odd, hy_ev, h_fall, hS_eq⟩ :=
    extract_circuits_of_periodic_trajectory hS2 x w h_per_x h_per_w h_step h_has_true h_has_false
  have hm34 : m ≤ 34 := circuit_count_le_34_of_S_le_69 ac bc hac hbc (hS_eq ▸ hS69)
  have h_all1 := no_nontrivial_cycle_m_le_34_unconditional hm_pos hm34 xc yc ac bc
    (fun i => by obtain ⟨k, hxk⟩ := hxc_mem i; exact hxk ▸ hx_pos k)
    hac hbc h_odd hy_ev h_fall
  obtain ⟨k₀, hxk₀⟩ := hxc_mem ⟨0, hm_pos⟩
  have hx_k0_1 : x k₀ = 1 := hxk₀.symm.trans (h_all1 ⟨0, hm_pos⟩).1
  have h_triv_fwd : ∀ j : ℕ, x (k₀ + j) = 1 ∨ x (k₀ + j) = 2 := by
    intro j
    induction j with
    | zero => left; simpa using hx_k0_1
    | succ j ih =>
      have hst := h_step (k₀ + j)
      rw [show k₀ + (j + 1) = (k₀ + j) + 1 by omega]
      rcases ih with h1 | h2
      · cases hwj : w (k₀ + j)
        · simp only [IsCollatzStep, hwj, Bool.false_eq_true, ↓reduceIte, h1] at hst
          rcases hst.1 with ⟨u, hu⟩; omega
        · simp only [IsCollatzStep, hwj, ↓reduceIte, h1] at hst
          right; omega
      · cases hwj : w (k₀ + j)
        · simp only [IsCollatzStep, hwj, Bool.false_eq_true, ↓reduceIte, h2] at hst
          left; omega
        · simp only [IsCollatzStep, hwj, ↓reduceIte, h2] at hst
          rcases hst.1 with ⟨u, hu⟩; omega
  have h_per_mul : ∀ q t : ℕ, x (t + q * S) = x t := by
    intro q t
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← add_assoc, h_per_x, ih]
  have hx_all : ∀ n, x n = 1 ∨ x n = 2 := by
    intro n
    have h_eq : x n = x (k₀ + (n + k₀ * S - k₀)) := by
      have h_ge : k₀ ≤ n + k₀ * S := by
        have : k₀ ≤ k₀ * S := Nat.le_mul_of_pos_right k₀ (by omega)
        omega
      rw [show k₀ + (n + k₀ * S - k₀) = n + k₀ * S by omega, h_per_mul]
    rw [h_eq]
    exact h_triv_fwd _
  have hw_alt : ∀ n, w (n + 1) = !(w n) := by
    intro n
    have hst0 := h_step n
    rcases hx_all n with hn1 | hn2
    · have hwn : w n = true := by
        cases h : w n
        · simp [IsCollatzStep, h, hn1] at hst0
        · rfl
      have hxn1 : x (n + 1) = 2 := by simp [IsCollatzStep, hwn, hn1] at hst0; omega
      have hst1 := h_step (n + 1)
      have hwn1 : w (n + 1) = false := by
        cases h : w (n + 1)
        · rfl
        · simp [IsCollatzStep, h, hxn1] at hst1
          rcases hst1.1 with ⟨u, hu⟩; omega
      simp [hwn, hwn1]
    · have hwn : w n = false := by
        cases h : w n
        · rfl
        · simp [IsCollatzStep, h, hn2] at hst0
          rcases hst0.1 with ⟨u, hu⟩; omega
      have hxn1 : x (n + 1) = 1 := by simp [IsCollatzStep, hwn, hn2] at hst0; omega
      have hst1 := h_step (n + 1)
      have hwn1 : w (n + 1) = true := by
        cases h : w (n + 1)
        · simp [IsCollatzStep, h, hxn1] at hst1
        · rfl
      simp [hwn, hwn1]
  exact ⟨hx_all, hw_alt⟩

/-- For any `S ≤ 69`, every `S`-periodic Collatz trajectory with `IsCircularKSwap S k swaps w (w ∘ (+r))`
is uniquely the `[1, 2]^k` repeat of length `S = 2 * k`. -/
theorem circular_k_swap_le_69_trivial_classification
    (S k r : ℕ) (swaps : ℕ → ℕ) (hS69 : S ≤ 69)
    (x : ℕ → ℕ) (hx_pos : ∀ n, 1 ≤ x n) (h_per_x : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool) (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S k swaps w (fun n => w (n + r))) :
    S = 2 * k ∧ ∀ n, x n = 1 ∨ x n = 2 := by
  have hk := hcsw.hsw.hk
  have h2k_le_S : 2 * k ≤ S := (two_mul_k_le_S_and_gap_ge_two hcsw.hsw).1
  have hS2 : 2 ≤ S := by omega
  have hq0_lt : swaps 0 < S := hcsw.hsw.hq_lt_S 0 hk
  have h_has_tf : (∃ n < S, w n = true) ∧ (∃ n < S, w n = false) := by
    have hsw0 := hcsw.h_swap 0 hk
    have hmod1 : w (swaps 0 + 1) = w ((swaps 0 + 1) % S) := by
      rw [per_mod_eq_tight (by omega) w hcsw.h_per_w (swaps 0 + 1)]
    rcases hsw0 with ⟨ht, hf, _, _⟩ | ⟨hf, ht, _, _⟩
    · exact ⟨⟨swaps 0, hq0_lt, ht⟩, ⟨(swaps 0 + 1) % S, Nat.mod_lt _ (by omega), hmod1 ▸ hf⟩⟩
    · exact ⟨⟨(swaps 0 + 1) % S, Nat.mod_lt _ (by omega), hmod1 ▸ ht⟩, ⟨swaps 0, hq0_lt, hf⟩⟩
  obtain ⟨hx_all, hw_alt⟩ := periodic_cycle_le_69_trivial hS2 hS69 x hx_pos h_per_x
    w hcsw.h_per_w h_step h_has_tf.1 h_has_tf.2
  have hw_iter : ∀ n t, w (t + n) = Nat.iterate Bool.not n (w t) := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [← add_assoc, hw_alt (t + n), ih t, Function.iterate_succ_apply']
  have h_iter_even : ∀ n : ℕ, n % 2 = 0 → ∀ b : Bool, Nat.iterate Bool.not n b = b := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro hn b
      rcases Nat.lt_or_ge n 2 with hlt2 | hge2
      · have : n = 0 := by omega
        subst this; rfl
      · rw [show n = (n - 2) + 2 by omega, Function.iterate_add_apply,
            Function.iterate_succ_apply', Function.iterate_one, Bool.not_not]
        exact ihn (n - 2) (by omega) (by omega) b
  have h_iter_odd : ∀ n : ℕ, n % 2 = 1 → ∀ b : Bool, Nat.iterate Bool.not n b = !b := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro hn b
      rcases Nat.lt_or_ge n 2 with hlt2 | hge2
      · have : n = 1 := by omega
        subst this; simp
      · rw [show n = (n - 2) + 2 by omega, Function.iterate_add_apply,
            Function.iterate_succ_apply', Function.iterate_one, Bool.not_not]
        exact ihn (n - 2) (by omega) (by omega) b
  have hr_odd : r % 2 = 1 := by
    by_contra hr_ev
    have hr_even : r % 2 = 0 := by omega
    have h_eq_q0 : w (swaps 0 + r) = w (swaps 0) := by
      rw [hw_iter r (swaps 0), h_iter_even r hr_even]
    rcases hcsw.h_swap 0 hk with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩
    · change w (swaps 0 + r) = false at h3
      rw [h_eq_q0] at h3
      exact Bool.noConfusion (h1.symm.trans h3)
    · change w (swaps 0 + r) = true at h3
      rw [h_eq_q0] at h3
      exact Bool.noConfusion (h1.symm.trans h3)
  let Sw : Finset ℕ := (Finset.range k).biUnion (fun i => ({swaps i, (swaps i + 1) % S} : Finset ℕ))
  have hSw_card : Sw.card ≤ 2 * k := by
    calc Sw.card
        ≤ ∑ i ∈ Finset.range k, ({swaps i, (swaps i + 1) % S} : Finset ℕ).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range k, 2 := Finset.sum_le_sum (fun i _ => by
          have := Finset.card_insert_le (swaps i) {(swaps i + 1) % S}
          simp only [Finset.card_singleton] at this
          omega)
      _ = 2 * k := by simp [mul_comm]
  have hS_le_Sw : S ≤ Sw.card := by
    have h_sub : Finset.range S ⊆ Sw := by
      intro n hn
      by_contra hn_not
      have hnS : n < S := Finset.mem_range.mp hn
      have h_no : ∀ i < k, n ≠ swaps i ∧ n ≠ (swaps i + 1) % S := by
        intro i hi
        have h_not_mem : n ∉ ({swaps i, (swaps i + 1) % S} : Finset ℕ) := fun hm =>
          hn_not (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hm⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h_not_mem
        exact h_not_mem
      have h_ag := hcsw.h_agree n hnS h_no
      have h_flip : w (n + r) = !(w n) := by rw [hw_iter r n, h_iter_odd r hr_odd]
      rw [h_ag] at h_flip
      cases hwn : w n <;> simp [hwn] at h_flip
    simpa [Finset.card_range] using Finset.card_le_card h_sub
  exact ⟨by omega, hx_all⟩

/-!
## 2. Tight Decidable Bridges (`[70, S₀)`) and Nine-Regime Certificate (`k ≤ 9`)
-/

/-- Decidable finite-interval certificate verifying
`k * 3^(D + 1) * 2^((k - 1) * S / k) < 2^S - 3^A` for every `S ∈ [70, S₀)` at `A = maxAUnder S`. -/
def exactBridgeCheck70 (k D S₀ : ℕ) : Bool :=
  (List.range (S₀ - 70)).all (fun i =>
    let S := i + 70
    let A := maxAUnder S
    decide (1 ≤ A ∧ 3 ^ A < 2 ^ S ∧ 2 ^ S ≤ 3 ^ (A + 1) ∧
      k * 3 ^ (D + 1) * 2 ^ ((k - 1) * S / k) < 2 ^ S - 3 ^ A))

/-- Soundness of `exactBridgeCheck70 k D S₀ = true` for all `70 ≤ S < S₀` and `1 ≤ A`
with `3^A < 2^S`. -/
theorem exactBridgeCheck70_sound {k D S₀ S A : ℕ}
    (hS_lo : 70 ≤ S) (hS_hi : S < S₀) (_hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S)
    (h_chk : exactBridgeCheck70 k D S₀ = true) :
    k * 3 ^ (D + 1) * 2 ^ ((k - 1) * S / k) < 2 ^ S - 3 ^ A := by
  have hall := List.all_eq_true.mp h_chk (S - 70) (List.mem_range.mpr (by omega))
  have hS_eq : S - 70 + 70 = S := by omega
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

/-- Upgraded 100% unconditional admissibility combining `m ≤ 34` (`S₀ ≥ 70`) with the tightened
linear-form cutoff `tightKSwapCutoff k D = 20 * k * (k + D + 31) ≤ 75235`. -/
def IsTightUnconditionalAdmissible (k D : ℕ) : Prop :=
  1 ≤ k ∧
  ∃ S₀ : ℕ, 70 ≤ S₀ ∧ S₀ ≤ 1538 ∧
    exactBridgeCheck70 k D S₀ = true ∧
    1000000 * (k * 3 ^ (D + 1)) < 1018 * 2 ^ ((S₀ + k - 1) / k) ∧
    100000000 * (k * 3 ^ (D + 1)) < 1818 * 2 ^ (min 100 ((1538 + k - 1) / k)) ∧
    tightKSwapCutoff k D ≤ 75235

private lemma exactBridgeCheck70_mono_D {k D₁ D₂ S₀ : ℕ} (hD : D₁ ≤ D₂)
    (h_chk : exactBridgeCheck70 k D₂ S₀ = true) :
    exactBridgeCheck70 k D₁ S₀ = true := by
  unfold exactBridgeCheck70 at h_chk ⊢
  rw [List.all_eq_true] at h_chk ⊢
  intro i hi
  have hi' := h_chk i hi
  simp only [decide_eq_true_eq] at hi' ⊢
  refine ⟨hi'.1, hi'.2.1, hi'.2.2.1, ?_⟩
  have h3 : 3 ^ (D₁ + 1) ≤ 3 ^ (D₂ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_le : k * 3 ^ (D₁ + 1) * 2 ^ ((k - 1) * (i + 70) / k) ≤
      k * 3 ^ (D₂ + 1) * 2 ^ ((k - 1) * (i + 70) / k) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k h3)
  exact lt_of_le_of_lt h_le hi'.2.2.2

/-- Monotonicity of `IsTightUnconditionalAdmissible` in `D`. -/
lemma isTightUnconditionalAdmissible_mono_D {k D₁ D₂ : ℕ} (hD : D₁ ≤ D₂)
    (h : IsTightUnconditionalAdmissible k D₂) :
    IsTightUnconditionalAdmissible k D₁ := by
  rcases h with ⟨hk, S₀, h70, h1538, hchk, hc7, hc9, hcut⟩
  have h3 : 3 ^ (D₁ + 1) ≤ 3 ^ (D₂ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc7' : 1000000 * (k * 3 ^ (D₁ + 1)) < 1018 * 2 ^ ((S₀ + k - 1) / k) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left k h3)) hc7
  have hc9' : 100000000 * (k * 3 ^ (D₁ + 1)) < 1818 * 2 ^ (min 100 ((1538 + k - 1) / k)) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left k h3)) hc9
  have hcut' : tightKSwapCutoff k D₁ ≤ 75235 := by
    unfold tightKSwapCutoff at hcut ⊢
    nlinarith
  exact ⟨hk, S₀, h70, h1538, exactBridgeCheck70_mono_D hD hchk, hc7', hc9', hcut'⟩

set_option exponentiation.threshold 500 in
private lemma adm_tight_1_41 : IsTightUnconditionalAdmissible 1 41 :=
  ⟨by decide, 77, by decide, by decide, by decide, by decide, by decide,
    by unfold tightKSwapCutoff; decide⟩

set_option exponentiation.threshold 500 in
private lemma adm_tight_2_18 : IsTightUnconditionalAdmissible 2 18 :=
  ⟨by decide, 83, by decide, by decide, by decide, by decide, by decide,
    by unfold tightKSwapCutoff; decide⟩

set_option exponentiation.threshold 500 in
private lemma adm_tight_3_11 : IsTightUnconditionalAdmissible 3 11 :=
  ⟨by decide, 91, by decide, by decide, by decide, by decide, by decide,
    by unfold tightKSwapCutoff; decide⟩

set_option exponentiation.threshold 500 in
private lemma adm_tight_4_7 : IsTightUnconditionalAdmissible 4 7 :=
  ⟨by decide, 97, by decide, by decide, by decide, by decide, by decide,
    by unfold tightKSwapCutoff; decide⟩

set_option exponentiation.threshold 500 in
private lemma adm_tight_5_4 : IsTightUnconditionalAdmissible 5 4 :=
  ⟨by decide, 101, by decide, by decide, by decide, by decide, by decide,
    by unfold tightKSwapCutoff; decide⟩

set_option exponentiation.threshold 500 in
private lemma adm_tight_6_3 : IsTightUnconditionalAdmissible 6 3 :=
  ⟨by decide, 109, by decide, by decide, by decide, by decide, by decide,
    by unfold tightKSwapCutoff; decide⟩

set_option exponentiation.threshold 500 in
private lemma adm_tight_7_1 : IsTightUnconditionalAdmissible 7 1 :=
  ⟨by decide, 106, by decide, by decide, by decide, by decide, by decide,
    by unfold tightKSwapCutoff; decide⟩

set_option exponentiation.threshold 500 in
private lemma adm_tight_8_0 : IsTightUnconditionalAdmissible 8 0 :=
  ⟨by decide, 113, by decide, by decide, by decide, by decide, by decide,
    by unfold tightKSwapCutoff; decide⟩

set_option exponentiation.threshold 500 in
private lemma adm_tight_9_0 : IsTightUnconditionalAdmissible 9 0 :=
  ⟨by decide, 127, by decide, by decide, by decide, by decide, by decide,
    by unfold tightKSwapCutoff; decide⟩

/-- **Nine Tight Unconditional Regimes (`k ≤ 9`):**
Using `m ≤ 34` (`S₀ ≥ 70`) and `tightKSwapCutoff ≤ 75235`, verifies all rotated discrepancy ranges
`(1, ≤ 41), (2, ≤ 18), (3, ≤ 11), (4, ≤ 7), (5, ≤ 4), (6, ≤ 3), (7, ≤ 1), (8, 0), (9, 0)` with
pure-kernel `decide` endpoints and zero `ofReduceBool`. -/
theorem tight_unconditional_admissible_regimes :
    (∀ D ≤ 41, IsTightUnconditionalAdmissible 1 D) ∧
    (∀ D ≤ 18, IsTightUnconditionalAdmissible 2 D) ∧
    (∀ D ≤ 11, IsTightUnconditionalAdmissible 3 D) ∧
    (∀ D ≤ 7,  IsTightUnconditionalAdmissible 4 D) ∧
    (∀ D ≤ 4,  IsTightUnconditionalAdmissible 5 D) ∧
    (∀ D ≤ 3,  IsTightUnconditionalAdmissible 6 D) ∧
    (∀ D ≤ 1,  IsTightUnconditionalAdmissible 7 D) ∧
    IsTightUnconditionalAdmissible 8 0 ∧
    IsTightUnconditionalAdmissible 9 0 :=
  ⟨fun _ hD => isTightUnconditionalAdmissible_mono_D hD adm_tight_1_41,
   fun _ hD => isTightUnconditionalAdmissible_mono_D hD adm_tight_2_18,
   fun _ hD => isTightUnconditionalAdmissible_mono_D hD adm_tight_3_11,
   fun _ hD => isTightUnconditionalAdmissible_mono_D hD adm_tight_4_7,
   fun _ hD => isTightUnconditionalAdmissible_mono_D hD adm_tight_5_4,
   fun _ hD => isTightUnconditionalAdmissible_mono_D hD adm_tight_6_3,
   fun _ hD => isTightUnconditionalAdmissible_mono_D hD adm_tight_7_1,
   adm_tight_8_0,
   adm_tight_9_0⟩

/-- **100% Unconditional Tight Gap Theorem (`70 ≤ S`) for ANY `IsTightUnconditionalAdmissible k D`:**
Chains `[70, S₀)` (`exactBridgeCheck70`) → `[S₀, 1538)` (`(c[7], c[8])`) → `[1538, 75235)`
(`(c[9], c[10])`) → `[75235, ∞)` (`TightConstantCompanions.k_swap_tight_gap`). -/
theorem tight_unconditional_admissible_k_swap_gap_ge_70 {k D S A : ℕ}
    (h_adm : IsTightUnconditionalAdmissible k D)
    (hS : 70 ≤ S) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S) :
    k * 3 ^ (D + 1) * 2 ^ ((k - 1) * S / k) < 2 ^ S - 3 ^ A := by
  rcases h_adm with ⟨hk, S₀, h70, h1538, h_chk, h_c7, h_c9, h_cut⟩
  rcases lt_or_ge S S₀ with h_fin | h_geS0
  · exact exactBridgeCheck70_sound hS h_fin hA h_lt h_chk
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
      · exact k_swap_tight_gap hk (le_trans h_cut h_tail) h_lt

/-!
## 3. Master All-`S` Tight Unconditional Closure (`k ≤ 9`) & Corollaries
-/

/-- Unified tight unconditional witness bundling `k = 2` universal, rotated
`IsTightUnconditionalAdmissible`, and unrotated circular `IsTightUnconditionalAdmissible k (2 * D₀ + 1)`. -/
inductive KSwapTightUnconditionalMode (S r : ℕ) (w : ℕ → Bool) : Prop where
  | twoSwapUniversal (p1 p2 : ℕ)
      (h2sw : IsCircularTwoSwap S p1 p2 w (fun n => w (n + r))) :
      KSwapTightUnconditionalMode S r w
  | rotatedQuasiBalanced (k D₀ t₀ : ℕ) (p : ℕ → ℕ) (f : ℕ → (ℕ → Bool))
      (h_adm : IsTightUnconditionalAdmissible k D₀)
      (hS_2k : 2 * k ≤ S)
      (hf0 : f 0 = fun idx => w (t₀ + idx))
      (hfk : f k = fun idx => w (t₀ + r + idx))
      (h_disc : HasUpperDiscrepancy S (onesTotal S (f 0)) D₀ (f 0))
      (hp0 : p 0 = 0)
      (hp_sep : ∀ i, i + 1 < k → p i + 1 < p (i + 1))
      (hp_top : p (k - 1) ≤ (k - 1) * S / k)
      (h_swaps : ∀ i < k, IsSingleAdjSwapOn S (p i) (f i) (f (i + 1))) :
      KSwapTightUnconditionalMode S r w
  | circularQuasiBalanced (k D₀ : ℕ) (swaps : ℕ → ℕ)
      (hcsw : IsCircularKSwap S k swaps w (fun n => w (n + r)))
      (h_disc : HasUpperDiscrepancy S (onesTotal S w) D₀ w)
      (h_adm : IsTightUnconditionalAdmissible k (2 * D₀ + 1)) :
      KSwapTightUnconditionalMode S r w

/-- **Master Tight 100% Unconditional All-`S` Closure (`k_swap_all_S_closed_tight_unconditional`):**
Upgrades `k_swap_all_S_closed_unconditional` using `m ≤ 34` (`S ≤ 69` trivial) and
`tightKSwapCutoff` across ALL `S : ℕ` — closing rotated
`(1, ≤ 41), (2, ≤ 18), (3, ≤ 11), (4, ≤ 7), (5, ≤ 4), (6, ≤ 3), (7, ≤ 1), (8, 0), (9, 0)` and
circular `(1, ≤ 20), (2, ≤ 8), (3, ≤ 5), (4, ≤ 3), (5, ≤ 1), (6, ≤ 1), (7, 0)`. -/
theorem k_swap_all_S_closed_tight_unconditional
    (S r : ℕ)
    (x : ℕ → ℕ)
    (hx_nontriv : ∃ n, 2 < x n)
    (hx_pos : ∀ n, 1 ≤ x n)
    (h_per_x : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool)
    (h_per_w : ∀ n, w (n + S) = w n)
    (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (h_mode : KSwapTightUnconditionalMode S r w) :
    False := by
  rcases h_mode with
    ⟨p1, p2, h2sw⟩ |
    ⟨k, D₀, t₀, p, f, h_adm, hS_2k, hf0, hfk, h_disc, hp0, hp_sep, hp_top, h_swaps⟩ |
    ⟨k, D₀, swaps, hcsw, h_disc, h_adm⟩
  · have h_triv := (periodic_two_swap_cycle_classification S p1 p2 r x hx_pos h_per_x w h_step h2sw).2
    obtain ⟨n, hn⟩ := hx_nontriv
    rcases h_triv n with h1 | h2 <;> omega
  · have hk : 1 ≤ k := h_adm.1
    have hS2 : 2 ≤ S := by omega
    have hsw0 := h_swaps 0 hk
    rw [hp0, hf0] at hsw0
    rcases le_or_gt S 69 with hS_le_69 | hS_gt_69
    · have hw_mod := per_mod_eq_tight (by omega) w h_per_w
      have h_has_tf : (∃ idx < S, w idx = true) ∧ (∃ idx < S, w idx = false) := by
        rcases hsw0.2.2 with ⟨ht, hf, _, _⟩ | ⟨hf, ht, _, _⟩
        · exact ⟨⟨(t₀ + 0) % S, Nat.mod_lt _ (by omega), (hw_mod _).symm.trans ht⟩,
                 ⟨(t₀ + 1) % S, Nat.mod_lt _ (by omega), (hw_mod _).symm.trans hf⟩⟩
        · exact ⟨⟨(t₀ + 1) % S, Nat.mod_lt _ (by omega), (hw_mod _).symm.trans ht⟩,
                 ⟨(t₀ + 0) % S, Nat.mod_lt _ (by omega), (hw_mod _).symm.trans hf⟩⟩
      obtain ⟨hx_all, _⟩ := periodic_cycle_le_69_trivial hS2 hS_le_69 x hx_pos h_per_x w h_per_w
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
      have h_gap := tight_unconditional_admissible_k_swap_gap_ge_70 h_adm (by omega : 70 ≤ S) hA_pos h_pow_lt
      exact no_quasi_balanced_k_swap_cycle hk hW_lt hA_pos h_pow_lt p f rfl h_disc
        hp0 hp_sep hp_top h_swaps (xu 0) (xv 0) hDu hDv h_gap
  · rcases le_or_gt S 69 with hS_le_69 | hS_gt_69
    · have h_triv := (circular_k_swap_le_69_trivial_classification S k r swaps hS_le_69 x hx_pos h_per_x
        w h_step hcsw).2
      obtain ⟨n, hn⟩ := hx_nontriv
      rcases h_triv n with h1 | h2 <;> omega
    · have hk := hcsw.hsw.hk
      have hq0_lt : swaps 0 < S := hcsw.hsw.hq_lt_S 0 hk
      have hA_pos : 1 ≤ onesTotal S w := by
        unfold onesTotal
        have hsw0 := hcsw.h_swap 0 hk
        have hmod1 : w (swaps 0 + 1) = w ((swaps 0 + 1) % S) :=
          per_mod_eq_tight (by omega) w hcsw.h_per_w (swaps 0 + 1)
        rcases hsw0 with ⟨ht, _, _, _⟩ | ⟨_, ht, _, _⟩
        · exact Finset.card_pos.mpr ⟨swaps 0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq0_lt, ht⟩⟩
        · exact Finset.card_pos.mpr ⟨(swaps 0 + 1) % S,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), hmod1 ▸ ht⟩⟩
      have hC_pos : 1 ≤ wordC S w := by
        unfold wordC
        have hsw0 := hcsw.h_swap 0 hk
        have hmod1 : w (swaps 0 + 1) = w ((swaps 0 + 1) % S) :=
          per_mod_eq_tight (by omega) w hcsw.h_per_w (swaps 0 + 1)
        rcases hsw0 with ⟨ht, _, _, _⟩ | ⟨_, ht, _, _⟩
        · refine le_trans ?_
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hq0_lt))
          simp only [ht, ↓reduceIte]
          exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
        · refine le_trans ?_
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.mpr (Nat.mod_lt (swaps 0 + 1) (by omega : 0 < S))))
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
      have h_gap := tight_unconditional_admissible_k_swap_gap_ge_70 h_adm (by omega : 70 ≤ S) hA_pos h_pow_lt
      exact no_periodic_circular_k_swap_cycle S k r D₀ swaps x hx_pos h_per_x w h_step hcsw h_disc h_gap

/-- Explicit 9-swap (`D_rot = 0`) unconditional exclusion corollary via `IsTightUnconditionalAdmissible 9 0`. -/
theorem no_rotated_nine_swap_defect0_cycle_unconditional
    (S r t₀ : ℕ) (p : ℕ → ℕ) (f : ℕ → (ℕ → Bool))
    (x : ℕ → ℕ) (hx_nontriv : ∃ n, 2 < x n) (hx_pos : ∀ n, 1 ≤ x n) (h_per_x : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool) (h_per_w : ∀ n, w (n + S) = w n)
    (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hS_18 : 18 ≤ S)
    (hf0 : f 0 = fun idx => w (t₀ + idx)) (hf9 : f 9 = fun idx => w (t₀ + r + idx))
    (h_disc : HasUpperDiscrepancy S (onesTotal S (f 0)) 0 (f 0))
    (hp0 : p 0 = 0) (hp_sep : ∀ i, i + 1 < 9 → p i + 1 < p (i + 1))
    (hp_top : p 8 ≤ 8 * S / 9)
    (h_swaps : ∀ i < 9, IsSingleAdjSwapOn S (p i) (f i) (f (i + 1))) :
    False :=
  k_swap_all_S_closed_tight_unconditional S r x hx_nontriv hx_pos h_per_x w h_per_w h_step
    (.rotatedQuasiBalanced 9 0 t₀ p f tight_unconditional_admissible_regimes.2.2.2.2.2.2.2.2 hS_18
      hf0 hf9 h_disc hp0 hp_sep hp_top h_swaps)

/-- Generic all-`S` circular `(k, D₀)` classification for any tight-admissible regime
`IsTightUnconditionalAdmissible k (2 * D₀ + 1)`: any such `S`-periodic trajectory is uniquely `[1, 2]^k`. -/
theorem periodic_circular_k_swap_classification_of_tight_adm
    (S k r D₀ : ℕ) (swaps : ℕ → ℕ)
    (h_adm : IsTightUnconditionalAdmissible k (2 * D₀ + 1))
    (x : ℕ → ℕ) (hx_pos : ∀ n, 1 ≤ x n) (h_per_x : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool) (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S k swaps w (fun n => w (n + r)))
    (h_disc : HasUpperDiscrepancy S (onesTotal S w) D₀ w) :
    S = 2 * k ∧ ∀ n, x n = 1 ∨ x n = 2 := by
  rcases le_or_gt S 69 with hS69 | hS70
  · exact circular_k_swap_le_69_trivial_classification S k r swaps hS69 x hx_pos h_per_x w h_step hcsw
  · exfalso
    have hk := hcsw.hsw.hk
    have hq0_lt : swaps 0 < S := hcsw.hsw.hq_lt_S 0 hk
    have hA_pos : 1 ≤ onesTotal S w := by
      unfold onesTotal
      have hsw0 := hcsw.h_swap 0 hk
      have hmod1 : w (swaps 0 + 1) = w ((swaps 0 + 1) % S) :=
        per_mod_eq_tight (by omega) w hcsw.h_per_w (swaps 0 + 1)
      rcases hsw0 with ⟨ht, _, _, _⟩ | ⟨_, ht, _, _⟩
      · exact Finset.card_pos.mpr ⟨swaps 0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq0_lt, ht⟩⟩
      · exact Finset.card_pos.mpr ⟨(swaps 0 + 1) % S,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), hmod1 ▸ ht⟩⟩
    have hC_pos : 1 ≤ wordC S w := by
      unfold wordC
      have hsw0 := hcsw.h_swap 0 hk
      have hmod1 : w (swaps 0 + 1) = w ((swaps 0 + 1) % S) :=
        per_mod_eq_tight (by omega) w hcsw.h_per_w (swaps 0 + 1)
      rcases hsw0 with ⟨ht, _, _, _⟩ | ⟨_, ht, _, _⟩
      · refine le_trans ?_
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hq0_lt))
        simp only [ht, ↓reduceIte]
        exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
      · refine le_trans ?_
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.mod_lt (swaps 0 + 1) (by omega : 0 < S))))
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
    have h_gap := tight_unconditional_admissible_k_swap_gap_ge_70 h_adm (by omega : 70 ≤ S) hA_pos h_pow_lt
    exact no_periodic_circular_k_swap_cycle S k r D₀ swaps x hx_pos h_per_x w h_step hcsw h_disc h_gap

/-- Explicit 4-swap (`D₀ ≤ 3`, so `2 * D₀ + 1 ≤ 7`) all-`S` circular classification: upgrades
circular `k = 4` from `D₀ ≤ 1` (`UnifiedKSwapClosure`) to `D₀ ≤ 3`. -/
theorem periodic_four_swap_defect3_classification
    (S r D₀ : ℕ) (hD₀ : D₀ ≤ 3) (swaps : ℕ → ℕ)
    (x : ℕ → ℕ) (hx_pos : ∀ n, 1 ≤ x n) (h_per_x : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool) (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S 4 swaps w (fun n => w (n + r)))
    (h_disc : HasUpperDiscrepancy S (onesTotal S w) D₀ w) :
    S = 8 ∧ ∀ n, x n = 1 ∨ x n = 2 :=
  periodic_circular_k_swap_classification_of_tight_adm S 4 r D₀ swaps
    (tight_unconditional_admissible_regimes.2.2.2.1 (2 * D₀ + 1) (by omega))
    x hx_pos h_per_x w h_step hcsw h_disc

/-- Explicit balanced 7-swap (`D₀ = 0`, `2 * D₀ + 1 = 1`) all-`S` circular classification:
extends circular balanced closure from `k ≤ 5` (`UnifiedKSwapClosure`) to `k = 7`. -/
theorem periodic_seven_swap_balanced_classification
    (S r : ℕ) (swaps : ℕ → ℕ)
    (x : ℕ → ℕ) (hx_pos : ∀ n, 1 ≤ x n) (h_per_x : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool) (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S 7 swaps w (fun n => w (n + r)))
    (h_disc : HasUpperDiscrepancy S (onesTotal S w) 0 w) :
    S = 14 ∧ ∀ n, x n = 1 ∨ x n = 2 :=
  periodic_circular_k_swap_classification_of_tight_adm S 7 r 0 swaps
    (tight_unconditional_admissible_regimes.2.2.2.2.2.2.1 1 (by decide))
    x hx_pos h_per_x w h_step hcsw h_disc

/-!
## 4. Non-Vacuity Witnesses (Anti-False-Positive Gate)
-/

private def trivX6Tight (n : ℕ) : ℕ := if n % 2 = 0 then 1 else 2
private def trivW6Tight (n : ℕ) : Bool := decide (n % 2 = 0)

/-- Non-vacuity witness: `[1, 2, 1, 2, 1, 2]` (`S = 6, k = 3, r = 1, D₀ = 5`) realizes
`KSwapTightUnconditionalMode 6 1 trivW6Tight`, while `k_swap_all_S_closed_tight_unconditional`
eliminates any hypothetical `∃ n, 2 < x n` extension. -/
theorem tight_unconditional_mode_nonvacuous_on_trivial_six_step :
    (∀ n, 1 ≤ trivX6Tight n) ∧
    (∀ n, trivX6Tight (n + 6) = trivX6Tight n) ∧
    (∀ n, IsCollatzStep (trivW6Tight n) (trivX6Tight n) (trivX6Tight (n + 1))) ∧
    KSwapTightUnconditionalMode 6 1 trivW6Tight ∧
    ((∃ n, 2 < trivX6Tight n) → False) := by
  have h1 : ∀ n, 1 ≤ trivX6Tight n := fun n => by unfold trivX6Tight; split_ifs <;> omega
  have h2 : ∀ n, trivX6Tight (n + 6) = trivX6Tight n := fun n => by
    unfold trivX6Tight; rw [show (n + 6) % 2 = n % 2 by omega]
  have h3 : ∀ n, IsCollatzStep (trivW6Tight n) (trivX6Tight n) (trivX6Tight (n + 1)) := by
    intro n; unfold trivW6Tight trivX6Tight IsCollatzStep
    rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
    · have hn1' : (n + 1) % 2 = 1 := by omega
      simp [hn0, hn1']
    · have hn1' : (n + 1) % 2 = 0 := by omega
      simp [hn1, hn1']
  have hcsw : IsCircularKSwap 6 3 (fun i => 2 * i) trivW6Tight (fun n => trivW6Tight (n + 1)) := by
    refine ⟨⟨by decide, fun i hi => by omega, fun i hi => by omega, by omega⟩,
      fun n => by unfold trivW6Tight; rw [show (n + 6) % 2 = n % 2 by omega],
      fun n => by unfold trivW6Tight; rw [show (n + 1 + 6) % 2 = (n + 1) % 2 by omega], ?_, ?_⟩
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
      unfold trivW6Tight
      have hev : (2 * i) % 2 = 0 := by omega
      have hodd : (2 * i + 1) % 2 = 1 := by omega
      have hev2 : (2 * i + 1 + 1) % 2 = 0 := by omega
      simp [hev, hodd, hev2]
  have hdisc : HasUpperDiscrepancy 6 (onesTotal 6 trivW6Tight) 5 trivW6Tight := by
    have h_tot : onesTotal 6 trivW6Tight = 3 := by decide
    rw [h_tot]
    intro a b hab hb6
    have h_all : ∀ a0 b0 : Fin 7, a0.val < b0.val → b0.val ≤ 6 →
        ((Finset.Ioo a0.val b0.val).filter (fun i => trivW6Tight i = true)).card * 6 ≤
          (b0.val - a0.val) * 3 + 5 * 6 := by
      decide
    exact h_all ⟨a, by omega⟩ ⟨b, by omega⟩ hab hb6
  have hmode : KSwapTightUnconditionalMode 6 1 trivW6Tight :=
    .circularQuasiBalanced 3 5 (fun i => 2 * i) hcsw hdisc
      (tight_unconditional_admissible_regimes.2.2.1 11 (by decide))
  refine ⟨h1, h2, h3, hmode, fun hnt =>
    k_swap_all_S_closed_tight_unconditional 6 1 trivX6Tight hnt h1 h2 trivW6Tight
      (fun n => by unfold trivW6Tight; rw [show (n + 6) % 2 = n % 2 by omega]) h3 hmode⟩

/-- Concrete non-vacuity above `2^27`: the tight gap at `(k = 9, D = 0)` on `S = 70, A = 44`
(`2^70 - 3^44 > 2^27`). -/
example : 2 ^ 27 < 2 ^ 70 - 3 ^ 44 ∧
    9 * 3 ^ (0 + 1) * 2 ^ ((9 - 1) * 70 / 9) < 2 ^ 70 - 3 ^ 44 :=
  ⟨by decide,
    tight_unconditional_admissible_k_swap_gap_ge_70
      tight_unconditional_admissible_regimes.2.2.2.2.2.2.2.2
      le_rfl (by decide) (by decide)⟩

end CollatzAnalytic.TightUnifiedKSwapClosure
