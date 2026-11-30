/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.CyclePopcountThreeSynthesis
import CollatzLean.SyracuseRisingRail

/-!
# Phase 82 (`andaloro2000`): Andaloro `4x + 1` Coalescence, All-`m` Cycle Anti-Coalescence & `1 mod 16` Equivalence

Pure Mathlib-free Lean 4 (`Init`/`Std` only) formalization adapted cleanly from our standalone
`Andaloro2000` formalization of P. Andaloro, *"On Total Stopping Times Under 3x + 1 Iteration"*
(`references.md` key `andaloro2000`), integrated directly into `CollatzLean`'s `syracuseStep`,
`iterSyracuse`, and `CollatzConjecture`:

1. **`4x + 1` Coalescence & Arbitrary `r`-Step Andaloro Tower:**
   `syracuseStep (4 * x + 1) = syracuseStep x` for every `x : Nat`, and `syracuseStep (andaloroTower (r + 1) x) = syracuseStep x`.
2. **All-`m` Closed-Cycle Anti-Coalescence (`syracuse_cycle_not_both_x_and_four_mul_add_one`):**
   On any closed `iterSyracuse` cycle (`1 ≤ p`, `iterSyracuse p x₀ = x₀`), `syracuseStep` is
   injective on the orbit; hence no closed cycle of ANY period/circuit count `m` can contain both
   `x` and `4 * x + 1` (or `andaloroTower (r + 1) x`).
3. **Andaloro `{S₁, S₂, S₃, S₄}` Partition & `1 mod 16` Global Equivalence:**
   `collatz_conjecture_iff_mod_sixteen_eq_one` proves `CollatzConjecture` holds iff every
   `x ≡ 1 (mod 16)` converges to `1` under `iterSyracuse`, via `16m + 3`, `16m + 11`, `64x + 49`,
   and the sharp `S₃`/`S₄` descent coalescence (`syracuse_two_pow_mul_sub_one_rail`), alongside
   the Lemma 4 boundary witness at `x = 5`, 5-foil separations, and a `> 2^27` non-vacuity check.
-/

namespace CollatzLean

/-! ## 1. `oddPart` / `val2` Helpers, `4x + 1` Coalescence & All-`m` Cycle Anti-Coalescence -/

private theorem oddPart_two_mul_ac (m : Nat) (hm : 1 ≤ m) :
    oddPart (2 * m) = oddPart m := by
  have hcond : 0 < 2 * m ∧ (2 * m) % 2 = 0 := ⟨by omega, by omega⟩
  rw [oddPart]
  simp only [hcond, and_self, ↓reduceDIte]
  have hdiv : (2 * m) / 2 = m := Nat.mul_div_cancel_left m (by decide)
  rw [hdiv]

private theorem oddPart_four_mul_ac (m : Nat) (hm : 1 ≤ m) :
    oddPart (4 * m) = oddPart m := by
  have h4 : 4 * m = 2 * (2 * m) := by omega
  rw [h4, oddPart_two_mul_ac (2 * m) (by omega), oddPart_two_mul_ac m hm]

private theorem oddPart_of_odd_ac (m : Nat) (hm : m % 2 = 1) : oddPart m = m := by
  rw [oddPart]
  split <;> omega

private theorem oddPart_two_pow_mul_odd_ac (e u : Nat) (hu : u % 2 = 1) :
    oddPart (2 ^ e * u) = u := by
  have hup : 1 ≤ u := by omega
  induction e with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact oddPart_of_odd_ac u hu
  | succ e ih =>
    have hpow : 2 ^ (e + 1) * u = 2 * (2 ^ e * u) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
    have hp : 1 ≤ 2 ^ e * u := Nat.mul_pos (one_le_pow_pos 2 e (by decide)) hup
    rw [hpow, oddPart_two_mul_ac _ hp, ih]

private theorem val2_two_pow_mul_odd_ac (e u : Nat) (hu_pos : 1 ≤ u) (hu_odd : u % 2 = 1) :
    val2 (2 ^ e * u) = e := by
  induction e with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, val2]
    split <;> omega
  | succ e ih =>
    have hpow : 2 ^ (e + 1) * u = 2 * (2 ^ e * u) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
    have hp : 1 ≤ 2 ^ e * u := Nat.mul_pos (one_le_pow_pos 2 e (by decide)) hu_pos
    have hcond : 0 < 2 * (2 ^ e * u) ∧ (2 * (2 ^ e * u)) % 2 = 0 := ⟨by omega, by omega⟩
    rw [hpow, val2]
    simp only [hcond, and_self, ↓reduceDIte]
    have hdiv : (2 * (2 ^ e * u)) / 2 = 2 ^ e * u := Nat.mul_div_cancel_left _ (by decide)
    rw [hdiv, ih]

private theorem syracuseStep_one_ac : syracuseStep 1 = 1 := by
  unfold syracuseStep
  have h4 : 3 * 1 + 1 = 2 ^ 2 * 1 := rfl
  rw [h4, oddPart_two_pow_mul_odd_ac 2 1 rfl]

private theorem syracuseStep_three_ac : syracuseStep 3 = 5 := by
  unfold syracuseStep
  have h10 : 3 * 3 + 1 = 2 ^ 1 * 5 := rfl
  rw [h10, oddPart_two_pow_mul_odd_ac 1 5 rfl]

private theorem syracuseStep_five_ac : syracuseStep 5 = 1 := by
  unfold syracuseStep
  have h16 : 3 * 5 + 1 = 2 ^ 4 * 1 := rfl
  rw [h16, oddPart_two_pow_mul_odd_ac 4 1 rfl]

private theorem iterSyracuse_one_ac (t : Nat) : iterSyracuse t 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [iterSyracuse, syracuseStep_one_ac, ih]

/-- **Andaloro `4x + 1` Coalescence:** for every `x : Nat`, `syracuseStep (4 * x + 1) = syracuseStep x`. -/
theorem syracuseStep_four_mul_add_one (x : Nat) :
    syracuseStep (4 * x + 1) = syracuseStep x := by
  unfold syracuseStep
  have h3 : 3 * (4 * x + 1) + 1 = 4 * (3 * x + 1) := by omega
  rw [h3]
  exact oddPart_four_mul_ac (3 * x + 1) (by omega)

/-- Iterated `(4x + 1)^r` Andaloro tower sharing the same Syracuse image after step 1. -/
def andaloroTower : Nat → Nat → Nat
  | 0, x => x
  | r + 1, x => 4 * andaloroTower r x + 1

theorem lt_andaloroTower (r x : Nat) : x < andaloroTower (r + 1) x := by
  induction r with
  | zero => simp [andaloroTower]; omega
  | succ r ih =>
    change x < 4 * andaloroTower (r + 1) x + 1
    omega

theorem syracuseStep_andaloroTower (r x : Nat) :
    syracuseStep (andaloroTower (r + 1) x) = syracuseStep x := by
  induction r with
  | zero =>
    simp only [andaloroTower]
    exact syracuseStep_four_mul_add_one x
  | succ r ih =>
    change syracuseStep (4 * andaloroTower (r + 1) x + 1) = syracuseStep x
    rw [syracuseStep_four_mul_add_one]
    exact ih

private theorem iterSyracuse_succ_end_ac (k x : Nat) :
    iterSyracuse (k + 1) x = syracuseStep (iterSyracuse k x) := by
  rw [iterSyracuse_add]
  rfl

private theorem iterSyracuse_mod_period_ac {p x₀ j : Nat}
    (hcyc : iterSyracuse p x₀ = x₀) :
    iterSyracuse p (iterSyracuse j x₀) = iterSyracuse j x₀ := by
  rw [← iterSyracuse_add, Nat.add_comm, iterSyracuse_add, hcyc]

/-- On any closed `iterSyracuse` orbit, `syracuseStep` is injective across all cycle vertices. -/
theorem syracuse_cycle_step_inj_on_orbit {p x₀ j₁ j₂ : Nat} (hp : 1 ≤ p)
    (hcyc : iterSyracuse p x₀ = x₀)
    (hstep : syracuseStep (iterSyracuse j₁ x₀) = syracuseStep (iterSyracuse j₂ x₀)) :
    iterSyracuse j₁ x₀ = iterSyracuse j₂ x₀ := by
  have h1 := congrArg (iterSyracuse (p - 1)) hstep
  have hpred : (p - 1) + 1 = p := by omega
  have hL : iterSyracuse (p - 1) (syracuseStep (iterSyracuse j₁ x₀)) = iterSyracuse j₁ x₀ := by
    change iterSyracuse ((p - 1) + 1) (iterSyracuse j₁ x₀) = iterSyracuse j₁ x₀
    rw [hpred]
    exact iterSyracuse_mod_period_ac hcyc
  have hR : iterSyracuse (p - 1) (syracuseStep (iterSyracuse j₂ x₀)) = iterSyracuse j₂ x₀ := by
    change iterSyracuse ((p - 1) + 1) (iterSyracuse j₂ x₀) = iterSyracuse j₂ x₀
    rw [hpred]
    exact iterSyracuse_mod_period_ac hcyc
  exact hL.symm.trans (h1.trans hR)

/-- **All-`m` Cycle Anti-Coalescence:** no closed Syracuse cycle of ANY circuit count `m` can
simultaneously contain both `x` and `4 * x + 1`. -/
theorem syracuse_cycle_not_both_x_and_four_mul_add_one {p x₀ x j₁ j₂ : Nat}
    (hp : 1 ≤ p) (hcyc : iterSyracuse p x₀ = x₀)
    (hj1 : iterSyracuse j₁ x₀ = x) (hj2 : iterSyracuse j₂ x₀ = 4 * x + 1) : False := by
  have hstep : syracuseStep (iterSyracuse j₁ x₀) = syracuseStep (iterSyracuse j₂ x₀) := by
    rw [hj1, hj2, syracuseStep_four_mul_add_one]
  have heq := syracuse_cycle_step_inj_on_orbit hp hcyc hstep
  omega

/-- Arbitrary-depth tower cycle anti-coalescence: no closed Syracuse cycle contains both
`x` and `andaloroTower (r + 1) x`. -/
theorem syracuse_cycle_not_both_x_and_andaloroTower {p x₀ r x j₁ j₂ : Nat}
    (hp : 1 ≤ p) (hcyc : iterSyracuse p x₀ = x₀)
    (hj1 : iterSyracuse j₁ x₀ = x) (hj2 : iterSyracuse j₂ x₀ = andaloroTower (r + 1) x) : False := by
  have hstep : syracuseStep (iterSyracuse j₁ x₀) = syracuseStep (iterSyracuse j₂ x₀) := by
    rw [hj1, hj2, syracuseStep_andaloroTower]
  have heq := syracuse_cycle_step_inj_on_orbit hp hcyc hstep
  have hlt := lt_andaloroTower r x
  omega

/-! ## 2. Andaloro Partition `{S₁, S₂, S₃, S₄}` & `1 mod 16` Reduction -/

/-- Andaloro subset `S₁`: `val2 (x + 1)` odd and `oddPart (x + 1) ≡ 1 (mod 4)`. -/
def InS1 (x : Nat) : Prop := val2 (x + 1) % 2 = 1 ∧ oddPart (x + 1) % 4 = 1

/-- Andaloro subset `S₂`: `val2 (x + 1)` even (`≥ 2`) and `oddPart (x + 1) ≡ 3 (mod 4)`. -/
def InS2 (x : Nat) : Prop := val2 (x + 1) % 2 = 0 ∧ oddPart (x + 1) % 4 = 3

/-- Andaloro subset `S₃`: `val2 (x + 1)` odd and `oddPart (x + 1) ≡ 3 (mod 4)`. -/
def InS3 (x : Nat) : Prop := val2 (x + 1) % 2 = 1 ∧ oddPart (x + 1) % 4 = 3

/-- Andaloro subset `S₄`: `val2 (x + 1)` even (`≥ 2`) and `oddPart (x + 1) ≡ 1 (mod 4)`. -/
def InS4 (x : Nat) : Prop := val2 (x + 1) % 2 = 0 ∧ oddPart (x + 1) % 4 = 1

/-- Every positive odd integer lies in one of `{S₁, S₂, S₃, S₄}`. -/
theorem andaloro_S_partition_odd {x : Nat} (hodd : x % 2 = 1) :
    InS1 x ∨ InS2 x ∨ InS3 x ∨ InS4 x := by
  have hu_odd := oddPart_odd (x + 1) (by omega)
  rcases Nat.mod_two_eq_zero_or_one (val2 (x + 1)) with hv0 | hv1
  · rcases (by omega : oddPart (x + 1) % 4 = 1 ∨ oddPart (x + 1) % 4 = 3) with hu1 | hu3
    · exact Or.inr (Or.inr (Or.inr ⟨hv0, hu1⟩))
    · exact Or.inr (Or.inl ⟨hv0, hu3⟩)
  · rcases (by omega : oddPart (x + 1) % 4 = 1 ∨ oddPart (x + 1) % 4 = 3) with hu1 | hu3
    · exact Or.inl ⟨hv1, hu1⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hv1, hu3⟩))

private theorem three_pow_even_mod4_ac (k : Nat) : 3 ^ (2 * k) % 4 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.pow_add, Nat.mul_mod, ih]

private theorem three_pow_odd_mod4_ac (k : Nat) : 3 ^ (2 * k + 1) % 4 = 3 := by
  rw [Nat.pow_succ, Nat.mul_mod, three_pow_even_mod4_ac k]

private theorem three_pow_even_mod8_ac (k : Nat) : 3 ^ (2 * k) % 8 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.pow_add, Nat.mul_mod, ih]

private theorem val2_pos_of_odd_add_one {x : Nat} (hodd : x % 2 = 1) : 1 ≤ val2 (x + 1) := by
  by_cases h0 : val2 (x + 1) = 0
  · have hfac := two_pow_val2_mul_oddPart (x + 1) (by omega)
    have hu := oddPart_odd (x + 1) (by omega)
    rw [h0, Nat.pow_zero, Nat.one_mul] at hfac
    omega
  · omega

private theorem syracuseStep_of_two_mul_mod4_one_ac {y w : Nat}
    (hy : y + 1 = 2 * w) (hw : w % 4 = 1) :
    2 * syracuseStep y + 1 = 3 * w := by
  unfold syracuseStep
  have h3 : 3 * y + 1 = 2 * (3 * w - 1) := by omega
  have hdiv_odd : ((3 * w - 1) / 2) % 2 = 1 := by omega
  have hpow4 : 3 * y + 1 = 2 ^ 2 * ((3 * w - 1) / 2) := by omega
  rw [hpow4, oddPart_two_pow_mul_odd_ac 2 _ hdiv_odd]
  omega

private theorem andaloro_s1_s2_coalesce {x : Nat} (hodd : x % 2 = 1) (_hx1 : x ≠ 1)
    (h12 : InS1 x ∨ InS2 x) :
    ∃ M : Nat, 1 ≤ M ∧ iterSyracuse M (2 * x + 1) = 4 * iterSyracuse M x + 1 := by
  let v := val2 (x + 1)
  let u := oddPart (x + 1)
  have hfac : 2 ^ v * u = x + 1 := two_pow_val2_mul_oddPart (x + 1) (by omega)
  have hv1 : 1 ≤ v := val2_pos_of_odd_add_one hodd
  have hu_pos : 1 ≤ u := oddPart_pos (x + 1) (by omega)
  have hv_pow_pos : 1 ≤ 2 ^ v * u := Nat.mul_pos (one_le_pow_pos 2 v (by decide)) hu_pos
  have hv1_pow_pos : 1 ≤ 2 ^ (v + 1) * u :=
    Nat.mul_pos (one_le_pow_pos 2 (v + 1) (by decide)) hu_pos
  have hx_rail : x = 2 ^ v * u - 1 := by omega
  have hy_rail : 2 * x + 1 = 2 ^ (v + 1) * u - 1 := by
    have h2 : 2 ^ (v + 1) * u = 2 * (2 ^ v * u) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
    omega
  rcases h12 with ⟨hv_odd, hu1⟩ | ⟨hv_ev, hu3⟩
  · let M := v
    have hM1 : 1 ≤ M := hv1
    have hx_sub : x = 2 ^ M * u - 1 := hx_rail
    have hxm1_eval : iterSyracuse (M - 1) x = 2 ^ 1 * (3 ^ (M - 1) * u) - 1 := by
      have hrail := iterSyracuse_two_pow_mul_sub_one_rail (M - 1) M u hu_pos (by omega)
      rw [← hx_sub, show M - (M - 1) = 1 by omega] at hrail
      exact hrail.1
    have hxm1_eq : iterSyracuse (M - 1) x + 1 = 2 * (3 ^ (M - 1) * u) := by
      have hpos : 1 ≤ 2 ^ 1 * (3 ^ (M - 1) * u) :=
        Nat.mul_pos (by decide) (Nat.mul_pos (one_le_pow_pos 3 _ (by decide)) hu_pos)
      omega
    have h3even : 3 ^ (M - 1) % 4 = 1 := by
      have hm2 : M - 1 = 2 * ((M - 1) / 2) := by omega
      rw [hm2]
      exact three_pow_even_mod4_ac _
    have hw_mod4 : (3 ^ (M - 1) * u) % 4 = 1 := by
      rw [Nat.mul_mod, h3even, hu1]
    have hstepx := syracuseStep_of_two_mul_mod4_one_ac hxm1_eq hw_mod4
    have hxM : 2 * iterSyracuse M x + 1 = 3 ^ M * u := by
      have hm_eq : M = (M - 1) + 1 := by omega
      have hx_succ : iterSyracuse M x = syracuseStep (iterSyracuse (M - 1) x) := by
        calc iterSyracuse M x = iterSyracuse ((M - 1) + 1) x := by rw [← hm_eq]
          _ = syracuseStep (iterSyracuse (M - 1) x) := iterSyracuse_succ_end_ac _ _
      have h3M : 3 ^ M = 3 * 3 ^ (M - 1) := by
        calc 3 ^ M = 3 ^ ((M - 1) + 1) := by rw [← hm_eq]
          _ = 3 * 3 ^ (M - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hx_succ, h3M, Nat.mul_assoc]
      exact hstepx
    have hy_eval : iterSyracuse M (2 * x + 1) = 2 ^ 1 * (3 ^ M * u) - 1 := by
      have hrail := iterSyracuse_two_pow_mul_sub_one_rail M (v + 1) u hu_pos (by omega)
      rw [← hy_rail, show v + 1 - M = 1 by omega] at hrail
      exact hrail.1
    refine ⟨M, hM1, ?_⟩
    have hpos : 1 ≤ 2 ^ 1 * (3 ^ M * u) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (one_le_pow_pos 3 M (by decide)) hu_pos)
    omega
  · have hv2 : 2 ≤ v := by omega
    let M := v
    have hx_sub : x = 2 ^ M * u - 1 := hx_rail
    have hxm1_eval : iterSyracuse (M - 1) x = 2 ^ 1 * (3 ^ (M - 1) * u) - 1 := by
      have hrail := iterSyracuse_two_pow_mul_sub_one_rail (M - 1) M u hu_pos (by omega)
      rw [← hx_sub, show M - (M - 1) = 1 by omega] at hrail
      exact hrail.1
    have hxm1_eq : iterSyracuse (M - 1) x + 1 = 2 * (3 ^ (M - 1) * u) := by
      have hpos : 1 ≤ 2 ^ 1 * (3 ^ (M - 1) * u) :=
        Nat.mul_pos (by decide) (Nat.mul_pos (one_le_pow_pos 3 _ (by decide)) hu_pos)
      omega
    have h3odd : 3 ^ (M - 1) % 4 = 3 := by
      have hm2 : M - 1 = 2 * ((M - 2) / 2) + 1 := by omega
      rw [hm2]
      exact three_pow_odd_mod4_ac _
    have hw_mod4 : (3 ^ (M - 1) * u) % 4 = 1 := by
      rw [Nat.mul_mod, h3odd, hu3]
    have hstepx := syracuseStep_of_two_mul_mod4_one_ac hxm1_eq hw_mod4
    have hxM : 2 * iterSyracuse M x + 1 = 3 ^ M * u := by
      have hm_eq : M = (M - 1) + 1 := by omega
      have hx_succ : iterSyracuse M x = syracuseStep (iterSyracuse (M - 1) x) := by
        calc iterSyracuse M x = iterSyracuse ((M - 1) + 1) x := by rw [← hm_eq]
          _ = syracuseStep (iterSyracuse (M - 1) x) := iterSyracuse_succ_end_ac _ _
      have h3M : 3 ^ M = 3 * 3 ^ (M - 1) := by
        calc 3 ^ M = 3 ^ ((M - 1) + 1) := by rw [← hm_eq]
          _ = 3 * 3 ^ (M - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hx_succ, h3M, Nat.mul_assoc]
      exact hstepx
    have hy_eval : iterSyracuse M (2 * x + 1) = 2 ^ 1 * (3 ^ M * u) - 1 := by
      have hrail := iterSyracuse_two_pow_mul_sub_one_rail M (v + 1) u hu_pos (by omega)
      rw [← hy_rail, show v + 1 - M = 1 by omega] at hrail
      exact hrail.1
    refine ⟨M, by omega, ?_⟩
    have hpos : 1 ≤ 2 ^ 1 * (3 ^ M * u) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (one_le_pow_pos 3 M (by decide)) hu_pos)
    omega

private theorem iterSyracuse_16m_add_3 (m : Nat) :
    iterSyracuse 2 (16 * m + 3) = iterSyracuse 2 (8 * m + 1) := by
  have hs1a : syracuseStep (16 * m + 3) = 24 * m + 5 := by
    unfold syracuseStep
    have h1 : 3 * (16 * m + 3) + 1 = 2 ^ 1 * (24 * m + 5) := by omega
    rw [h1, oddPart_two_pow_mul_odd_ac 1 (24 * m + 5) (by omega)]
  have hs2a : iterSyracuse 2 (16 * m + 3) = oddPart (9 * m + 2) := by
    simp only [iterSyracuse, hs1a]
    unfold syracuseStep
    have h2 : 3 * (24 * m + 5) + 1 = 4 * (2 * (9 * m + 2)) := by omega
    rw [h2, oddPart_four_mul_ac _ (by omega), oddPart_two_mul_ac _ (by omega)]
  have hs1b : syracuseStep (8 * m + 1) = 6 * m + 1 := by
    unfold syracuseStep
    have h1 : 3 * (8 * m + 1) + 1 = 2 ^ 2 * (6 * m + 1) := by omega
    rw [h1, oddPart_two_pow_mul_odd_ac 2 (6 * m + 1) (by omega)]
  have hs2b : iterSyracuse 2 (8 * m + 1) = oddPart (9 * m + 2) := by
    simp only [iterSyracuse, hs1b]
    unfold syracuseStep
    have h2 : 3 * (6 * m + 1) + 1 = 2 * (9 * m + 2) := by omega
    rw [h2, oddPart_two_mul_ac _ (by omega)]
  exact hs2a.trans hs2b.symm

private theorem syracuseStep_16m_add_11 (m : Nat) :
    syracuseStep (16 * m + 11) = 24 * m + 17 := by
  unfold syracuseStep
  have h1 : 3 * (16 * m + 11) + 1 = 2 ^ 1 * (24 * m + 17) := by omega
  rw [h1, oddPart_two_pow_mul_odd_ac 1 (24 * m + 17) (by omega)]

/-- Universal 2-step coalescence for Theorem 2: if `x ≡ 1 (mod 8)`, then
`iterSyracuse 2 (64 * x + 49) = iterSyracuse 2 x` (`64 * x + 49 ≡ 1 (mod 16)`). -/
theorem iterSyracuse_two_64x_add_49_mod8 (x : Nat) (h8 : x % 8 = 1) :
    iterSyracuse 2 (64 * x + 49) = iterSyracuse 2 x := by
  let m := x / 8
  have hx : x = 8 * m + 1 := by omega
  have hL : iterSyracuse 2 (64 * x + 49) = oddPart (9 * m + 2) := by
    have hs1a : syracuseStep (64 * x + 49) = 48 * x + 37 := by
      unfold syracuseStep
      have h1 : 3 * (64 * x + 49) + 1 = 2 ^ 2 * (48 * x + 37) := by omega
      rw [h1, oddPart_two_pow_mul_odd_ac 2 (48 * x + 37) (by omega)]
    simp only [iterSyracuse, hs1a]
    unfold syracuseStep
    have h2 : 3 * (48 * x + 37) + 1 = 4 * (4 * (4 * (2 * (9 * m + 2)))) := by omega
    rw [h2, oddPart_four_mul_ac _ (by omega), oddPart_four_mul_ac _ (by omega),
      oddPart_four_mul_ac _ (by omega), oddPart_two_mul_ac _ (by omega)]
  have hR : iterSyracuse 2 x = oddPart (9 * m + 2) := by
    have hs1b : syracuseStep x = 6 * m + 1 := by
      unfold syracuseStep
      have h1 : 3 * x + 1 = 2 ^ 2 * (6 * m + 1) := by omega
      rw [h1, oddPart_two_pow_mul_odd_ac 2 (6 * m + 1) (by omega)]
    simp only [iterSyracuse, hs1b]
    unfold syracuseStep
    have h2 : 3 * (6 * m + 1) + 1 = 2 * (9 * m + 2) := by omega
    rw [h2, oddPart_two_mul_ac _ (by omega)]
  exact hL.trans hR.symm

/-- **Andaloro (2000) Lemma 5:** Convergence on `x ≡ 1 (mod 8)` implies convergence on all
positive odd integers. -/
theorem andaloro_mod8_reaches_one_implies_all_odd
    (h8 : ∀ x : Nat, x % 8 = 1 → ∃ k, iterSyracuse k x = 1) :
    ∀ x : Nat, x % 2 = 1 → ∃ k, iterSyracuse k x = 1 := by
  intro x hxodd
  refine Nat.strongRecOn (motive := fun z => z % 2 = 1 → ∃ k, iterSyracuse k z = 1) x ?_ hxodd
  intro z ih hzodd
  by_cases hz1 : z = 1
  · exact ⟨0, by rw [hz1]; rfl⟩
  by_cases hz3 : z = 3
  · refine ⟨2, ?_⟩
    rw [hz3]
    simp only [iterSyracuse, syracuseStep_three_ac, syracuseStep_five_ac]
  by_cases hz5 : z = 5
  · refine ⟨1, ?_⟩
    rw [hz5]
    simp only [iterSyracuse, syracuseStep_five_ac]
  by_cases hm8_1 : z % 8 = 1
  · exact h8 z hm8_1
  by_cases hm8_5 : z % 8 = 5
  · let y := (z - 1) / 4
    have hzy : z = 4 * y + 1 := by omega
    obtain ⟨k, hk⟩ := ih y (by omega) (by omega)
    refine ⟨k + 1, ?_⟩
    rw [hzy]
    change iterSyracuse k (syracuseStep (4 * y + 1)) = 1
    rw [syracuseStep_four_mul_add_one]
    have hsucc : iterSyracuse k (syracuseStep y) = syracuseStep (iterSyracuse k y) := by
      change iterSyracuse (k + 1) y = syracuseStep (iterSyracuse k y)
      exact iterSyracuse_succ_end_ac k y
    rw [hsucc, hk, syracuseStep_one_ac]
  by_cases hm16_3 : z % 16 = 3
  · let m := z / 16
    have hzm : z = 16 * m + 3 := by omega
    obtain ⟨k, hk⟩ := h8 (8 * m + 1) (by omega)
    refine ⟨k + 2, ?_⟩
    rw [Nat.add_comm k 2, iterSyracuse_add, hzm, iterSyracuse_16m_add_3,
      ← iterSyracuse_add, Nat.add_comm 2 k, iterSyracuse_add, hk, iterSyracuse_one_ac 2]
  by_cases hm16_11 : z % 16 = 11
  · let m := z / 16
    have hzm : z = 16 * m + 11 := by omega
    obtain ⟨k, hk⟩ := h8 (24 * m + 17) (by omega)
    refine ⟨k + 1, ?_⟩
    rw [hzm, iterSyracuse, syracuseStep_16m_add_11]
    exact hk
  have hm8_7 : z % 8 = 7 := by omega
  have hv3 : 3 ≤ val2 (z + 1) := by
    have hfac := two_pow_val2_mul_oddPart (z + 1) (by omega)
    have hu := oddPart_odd (z + 1) (by omega)
    by_cases hv0 : val2 (z + 1) = 0
    · rw [hv0, Nat.pow_zero, Nat.one_mul] at hfac; omega
    by_cases hv1 : val2 (z + 1) = 1
    · rw [hv1, Nat.pow_one] at hfac; omega
    by_cases hv2 : val2 (z + 1) = 2
    · rw [hv2, show (2 ^ 2 : Nat) = 4 by decide] at hfac; omega
    omega
  rcases andaloro_S_partition_odd hzodd with ⟨hv_odd, hu1⟩ | ⟨hv_ev, hu3⟩ | hs3 | hs4
  · let v := val2 (z + 1)
    let u := oddPart (z + 1)
    have hfac : 2 ^ v * u = z + 1 := two_pow_val2_mul_oddPart (z + 1) (by omega)
    have hu_pos : 1 ≤ u := oddPart_pos (z + 1) (by omega)
    have hpow_pos : 1 ≤ 2 ^ v * u := Nat.mul_pos (one_le_pow_pos 2 v (by decide)) hu_pos
    let r := v - 1
    have hz_rail : z = 2 ^ v * u - 1 := by omega
    have hzr_eval := (iterSyracuse_two_pow_mul_sub_one_rail r v u hu_pos (by omega)).1
    rw [← hz_rail, show v - r = 1 by omega] at hzr_eval
    have hpos_rhs : 1 ≤ 2 ^ 1 * (3 ^ r * u) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (one_le_pow_pos 3 r (by decide)) hu_pos)
    have hr_even : r = 2 * (r / 2) := by omega
    have h3m8 : 3 ^ r % 8 = 1 := by rw [hr_even]; exact three_pow_even_mod8_ac _
    have hu_split : u = 4 * (u / 4) + 1 := by omega
    have hm1 : iterSyracuse r z % 8 = 1 := by
      have h2eq : iterSyracuse r z + 1 = 2 * (3 ^ r * (4 * (u / 4) + 1)) := by
        rw [← hu_split, hzr_eval, show (2 ^ 1 : Nat) = 2 by rfl]
        omega
      have hprod : 2 * (3 ^ r * (4 * (u / 4) + 1)) = 8 * (3 ^ r * (u / 4)) + 2 * 3 ^ r := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (3 ^ r) 4 (u / 4),
          Nat.mul_add 2 _ (3 ^ r), ← Nat.mul_assoc 2 4 _]
      omega
    obtain ⟨k, hk⟩ := h8 (iterSyracuse r z) hm1
    exact ⟨r + k, by rw [iterSyracuse_add, hk]⟩
  · let v := val2 (z + 1)
    let u := oddPart (z + 1)
    have hfac : 2 ^ v * u = z + 1 := two_pow_val2_mul_oddPart (z + 1) (by omega)
    have hu_pos : 1 ≤ u := oddPart_pos (z + 1) (by omega)
    have hpow_pos : 1 ≤ 2 ^ v * u := Nat.mul_pos (one_le_pow_pos 2 v (by decide)) hu_pos
    let r := v - 1
    have hz_rail : z = 2 ^ v * u - 1 := by omega
    have hzr_eval := (iterSyracuse_two_pow_mul_sub_one_rail r v u hu_pos (by omega)).1
    rw [← hz_rail, show v - r = 1 by omega] at hzr_eval
    have hpos_rhs : 1 ≤ 2 ^ 1 * (3 ^ r * u) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (one_le_pow_pos 3 r (by decide)) hu_pos)
    have hm1 : iterSyracuse r z % 8 = 1 := by
      let q := u / 4
      have hu_eq : u = 4 * q + 3 := by omega
      have h2pow : 2 * 3 ^ r * u = 8 * (3 ^ r * q) + 2 * 3 ^ (r + 1) := by
        calc 2 * 3 ^ r * u = 2 * (3 ^ r * (4 * q + 3)) := by rw [hu_eq, Nat.mul_assoc]
          _ = 2 * (3 ^ r * (4 * q) + 3 ^ r * 3) := by rw [Nat.mul_add]
          _ = 2 * (3 ^ r * (4 * q)) + 2 * (3 ^ r * 3) := Nat.mul_add 2 _ _
          _ = 8 * (3 ^ r * q) + 2 * 3 ^ (r + 1) := by
              rw [Nat.mul_left_comm (3 ^ r) 4 q, ← Nat.mul_assoc 2 4 _, ← Nat.pow_succ]
      have h3succ : 3 ^ (r + 1) % 8 = 1 := by
        have hre : r + 1 = 2 * (v / 2) := by omega
        rw [hre]
        exact three_pow_even_mod8_ac _
      have h2r : 2 * 3 ^ r * u = iterSyracuse r z + 1 := by
        rw [hzr_eval, show (2 ^ 1 : Nat) = 2 by rfl, Nat.mul_assoc]
        omega
      omega
    obtain ⟨k, hk⟩ := h8 (iterSyracuse r z) hm1
    exact ⟨r + k, by rw [iterSyracuse_add, hk]⟩
  · let y := (z - 1) / 2
    have hzy : z = 2 * y + 1 := by omega
    have hyodd : y % 2 = 1 := by omega
    have hy_ne1 : y ≠ 1 := by omega
    have hyS2 : InS2 y := by
      have hfac := two_pow_val2_mul_oddPart (z + 1) (by omega)
      have hv_split : 2 ^ val2 (z + 1) = 2 * 2 ^ (val2 (z + 1) - 1) := by
        calc 2 ^ val2 (z + 1) = 2 ^ ((val2 (z + 1) - 1) + 1) := congrArg (2 ^ ·) (by omega)
          _ = 2 ^ (val2 (z + 1) - 1) * 2 := Nat.pow_succ _ _
          _ = 2 * 2 ^ (val2 (z + 1) - 1) := Nat.mul_comm _ 2
      have hy1 : y + 1 = 2 ^ (val2 (z + 1) - 1) * oddPart (z + 1) := by
        have h2f : 2 * (y + 1) = 2 * (2 ^ (val2 (z + 1) - 1) * oddPart (z + 1)) := by
          calc 2 * (y + 1) = z + 1 := by omega
            _ = 2 ^ val2 (z + 1) * oddPart (z + 1) := hfac.symm
            _ = 2 * (2 ^ (val2 (z + 1) - 1) * oddPart (z + 1)) := by rw [hv_split, Nat.mul_assoc]
        exact Nat.mul_left_cancel (by decide : 0 < 2) h2f
      have hval : val2 (y + 1) = val2 (z + 1) - 1 := by
        rw [hy1]
        exact val2_two_pow_mul_odd_ac _ _ (oddPart_pos (z + 1) (by omega))
          (oddPart_odd (z + 1) (by omega))
      have hop : oddPart (y + 1) = oddPart (z + 1) := by
        rw [hy1]
        exact oddPart_two_pow_mul_odd_ac _ _ (oddPart_odd (z + 1) (by omega))
      have hv_s : val2 (z + 1) % 2 = 1 := hs3.1
      exact ⟨by rw [hval]; omega, by rw [hop]; exact hs3.2⟩
    obtain ⟨M, _hM, hc⟩ := andaloro_s1_s2_coalesce hyodd hy_ne1 (Or.inr hyS2)
    obtain ⟨k, hk⟩ := ih y (by omega) hyodd
    refine ⟨k + (M + 1), ?_⟩
    rw [Nat.add_comm k (M + 1), iterSyracuse_add, iterSyracuse_succ_end_ac,
      show z = 2 * y + 1 from hzy, hc, syracuseStep_four_mul_add_one,
      ← iterSyracuse_succ_end_ac, ← iterSyracuse_add, Nat.add_comm (M + 1) k, iterSyracuse_add, hk,
      iterSyracuse_one_ac (M + 1)]
  · let y := (z - 1) / 2
    have hzy : z = 2 * y + 1 := by omega
    have hyodd : y % 2 = 1 := by omega
    have hy_ne1 : y ≠ 1 := by omega
    have hyS1 : InS1 y := by
      have hfac := two_pow_val2_mul_oddPart (z + 1) (by omega)
      have hv_split : 2 ^ val2 (z + 1) = 2 * 2 ^ (val2 (z + 1) - 1) := by
        calc 2 ^ val2 (z + 1) = 2 ^ ((val2 (z + 1) - 1) + 1) := congrArg (2 ^ ·) (by omega)
          _ = 2 ^ (val2 (z + 1) - 1) * 2 := Nat.pow_succ _ _
          _ = 2 * 2 ^ (val2 (z + 1) - 1) := Nat.mul_comm _ 2
      have hy1 : y + 1 = 2 ^ (val2 (z + 1) - 1) * oddPart (z + 1) := by
        have h2f : 2 * (y + 1) = 2 * (2 ^ (val2 (z + 1) - 1) * oddPart (z + 1)) := by
          calc 2 * (y + 1) = z + 1 := by omega
            _ = 2 ^ val2 (z + 1) * oddPart (z + 1) := hfac.symm
            _ = 2 * (2 ^ (val2 (z + 1) - 1) * oddPart (z + 1)) := by rw [hv_split, Nat.mul_assoc]
        exact Nat.mul_left_cancel (by decide : 0 < 2) h2f
      have hval : val2 (y + 1) = val2 (z + 1) - 1 := by
        rw [hy1]
        exact val2_two_pow_mul_odd_ac _ _ (oddPart_pos (z + 1) (by omega))
          (oddPart_odd (z + 1) (by omega))
      have hop : oddPart (y + 1) = oddPart (z + 1) := by
        rw [hy1]
        exact oddPart_two_pow_mul_odd_ac _ _ (oddPart_odd (z + 1) (by omega))
      have hv_s : val2 (z + 1) % 2 = 0 := hs4.1
      exact ⟨by rw [hval]; omega, by rw [hop]; exact hs4.2⟩
    obtain ⟨M, _hM, hc⟩ := andaloro_s1_s2_coalesce hyodd hy_ne1 (Or.inl hyS1)
    obtain ⟨k, hk⟩ := ih y (by omega) hyodd
    refine ⟨k + (M + 1), ?_⟩
    rw [Nat.add_comm k (M + 1), iterSyracuse_add, iterSyracuse_succ_end_ac,
      show z = 2 * y + 1 from hzy, hc, syracuseStep_four_mul_add_one,
      ← iterSyracuse_succ_end_ac, ← iterSyracuse_add, Nat.add_comm (M + 1) k, iterSyracuse_add, hk,
      iterSyracuse_one_ac (M + 1)]

/-- **Andaloro (2000) Theorem 2:** Convergence on `x ≡ 1 (mod 16)` implies convergence on all
positive odd integers under `syracuseStep`. -/
theorem andaloro_mod16_reaches_one_implies_all_odd
    (h16 : ∀ x : Nat, x % 16 = 1 → ∃ k, iterSyracuse k x = 1) :
    ∀ x : Nat, x % 2 = 1 → ∃ k, iterSyracuse k x = 1 := by
  refine andaloro_mod8_reaches_one_implies_all_odd ?_
  intro x hx8
  obtain ⟨k, hk⟩ := h16 (64 * x + 49) (by omega)
  refine ⟨k + 2, ?_⟩
  rw [Nat.add_comm k 2, iterSyracuse_add, ← iterSyracuse_two_64x_add_49_mod8 x hx8,
    ← iterSyracuse_add, Nat.add_comm 2 k, iterSyracuse_add, hk, iterSyracuse_one_ac 2]

/-- **Global Andaloro (2000) Theorem 2 Equivalence:** the full Collatz Conjecture is equivalent to
Syracuse convergence on `x ≡ 1 (mod 16)`. -/
theorem collatz_conjecture_iff_mod_sixteen_eq_one :
    CollatzConjecture ↔ ∀ x : Nat, x % 16 = 1 → ∃ k, iterSyracuse k x = 1 := by
  constructor
  · intro hcoll x hx16
    obtain ⟨m, hm⟩ := hcoll x (by omega)
    have hbr := oddPart_iterCollatz_eq_iterSyracuse m x (by omega)
    rw [hm, oddPart_of_odd_ac x (by omega), oddPart_of_odd_ac 1 (by decide)] at hbr
    exact ⟨oddSteps m x, hbr.symm⟩
  · intro h16 n hn1
    obtain ⟨k, hk⟩ := andaloro_mod16_reaches_one_implies_all_odd h16 (oddPart n) (oddPart_odd n hn1)
    have ⟨a, ha⟩ := oddPart_embeds_collatz n hn1
    have h_emb : ∀ (t y : Nat), y % 2 = 1 → ∃ m, iterCollatz m y = iterSyracuse t y := by
      intro t
      induction t with
      | zero => intro y _; exact ⟨0, rfl⟩
      | succ t ih =>
        intro y hy
        obtain ⟨j1, _, hj1⟩ := syracuseStep_embeds y hy
        obtain ⟨j2, hj2⟩ := ih (syracuseStep y) (syracuseStep_odd y)
        exact ⟨j1 + j2, by rw [iterCollatz_add, hj1, hj2]; rfl⟩
    obtain ⟨m, hm⟩ := h_emb k (oddPart n) (oddPart_odd n hn1)
    exact ⟨a + m, by rw [iterCollatz_add, ha, hm, hk]⟩

/-! ## 3. Lemma 4 Boundary at `x = 5`, Five-Foil Contrasts, & `> 2^27` Witness -/

/-- Published Lemma 4 boundary witness: `5 ∈ S₃`, `syracuseStep 5 = 1`, while `(3*5+1)` collapses
directly to `1` in a single Syracuse step. -/
theorem andaloro_lemma4_boundary_at_five :
    InS3 5 ∧ syracuseStep 5 = 1 ∧ syracuseStep (4 * 5 + 1) = 1 := by
  have h5_eq : (5 + 1 : Nat) = 2 ^ 1 * 3 := rfl
  refine ⟨⟨?_, ?_⟩, syracuseStep_five_ac, ?_⟩
  · rw [h5_eq, val2_two_pow_mul_odd_ac 1 3 (by decide) (by decide)]
  · rw [h5_eq, oddPart_two_pow_mul_odd_ac 1 3 (by decide)]
  · rw [syracuseStep_four_mul_add_one, syracuseStep_five_ac]

/-- Five-foil & non-vacuity audit above `2^27` (`2^28 + 1 ≡ 1 (mod 16)`):
- `+1` coalescence holds (`syracuseStep (4 * (2^28 + 1) + 1) = syracuseStep (2^28 + 1)`),
- `3n - 1` breaks (`oddPart (3 * (4*5 + 1) - 1) ≠ oddPart (3*5 - 1)`),
- `5n + 1` breaks (`oddPart (5 * (4*5 + 1) + 1) ≠ oddPart (5*5 + 1)`),
- `3n + 13` breaks (`oddPart (3 * (4*5 + 1) + 13) ≠ oddPart (3*5 + 13)`). -/
example :
    2 ^ 27 < 2 ^ 28 + 1 ∧
    (2 ^ 28 + 1) % 16 = 1 ∧
    syracuseStep (4 * (2 ^ 28 + 1) + 1) = syracuseStep (2 ^ 28 + 1) ∧
    oddPart (3 * (4 * 5 + 1) - 1) ≠ oddPart (3 * 5 - 1) ∧
    oddPart (5 * (4 * 5 + 1) + 1) ≠ oddPart (5 * 5 + 1) ∧
    oddPart (3 * (4 * 5 + 1) + 13) ≠ oddPart (3 * 5 + 13) := by
  have hm1 : oddPart (3 * (4 * 5 + 1) - 1) = 31 := by
    rw [show 3 * (4 * 5 + 1) - 1 = 2 ^ 1 * 31 by decide]
    exact oddPart_two_pow_mul_odd_ac 1 31 rfl
  have hm2 : oddPart (3 * 5 - 1) = 7 := by
    rw [show 3 * 5 - 1 = 2 ^ 1 * 7 by decide]
    exact oddPart_two_pow_mul_odd_ac 1 7 rfl
  have hf1 : oddPart (5 * (4 * 5 + 1) + 1) = 53 := by
    rw [show 5 * (4 * 5 + 1) + 1 = 2 ^ 1 * 53 by decide]
    exact oddPart_two_pow_mul_odd_ac 1 53 rfl
  have hf2 : oddPart (5 * 5 + 1) = 13 := by
    rw [show 5 * 5 + 1 = 2 ^ 1 * 13 by decide]
    exact oddPart_two_pow_mul_odd_ac 1 13 rfl
  have ht1 : oddPart (3 * (4 * 5 + 1) + 13) = 19 := by
    rw [show 3 * (4 * 5 + 1) + 13 = 2 ^ 2 * 19 by decide]
    exact oddPart_two_pow_mul_odd_ac 2 19 rfl
  have ht2 : oddPart (3 * 5 + 13) = 7 := by
    rw [show 3 * 5 + 13 = 2 ^ 2 * 7 by decide]
    exact oddPart_two_pow_mul_odd_ac 2 7 rfl
  refine ⟨by decide, by decide, syracuseStep_four_mul_add_one _,
    by rw [hm1, hm2]; decide, by rw [hf1, hf2]; decide, by rw [ht1, ht2]; decide⟩

end CollatzLean
