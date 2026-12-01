/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzSynthesis.CylinderLasserre2SDPBarrier

/-!
# Barrier `B-74`: Row-Exact `B = 3` Refutation Above `B-69` vs. Gate-Local Degree-3 Adder Polytope Barrier
(`CollatzSynthesis.CylinderDegree3AdderBarrier`)

Separates **full row-exact `B = 3` coupling** from **column-gate-local degree-3/4 Boolean
full-adder convex-hull relaxations** on fixed-`(S, B, A)` causal Collatz cylinders (`B-69` follow-up):

1. **Side A — Width `B = 3` Row-Exact Refutes `B-69` (`width_three_row_exact_refutes_b69`):**
   On `Fin 8` (`B = 3`) with `west = 0` vacuum (no odd `x ≥ 5` step overflowing `≥ 16`),
   every periodic row-exact non-overflowing trajectory `x : ℕ → ℕ` in `[0, 8)` collapses onto
   `{0, 1, 2, 4}` and satisfies `2 * (if w k then 1 else 0) + φ(x(k+1)) - φ(x k) ≤ 1`
   (`φ(1) = 1`, `φ = 0` elsewhere), forcing **`2 * A ≤ S`**. This strictly refutes `B-69`'s
   `(S = 7, B = 3, A = 4)` (`8 > 7`) and `(S = 28, B = 3, A = 16)` (`32 > 28`,
   `D = 2^28 - 3^16 = 225,388,735 > 2^27`).
2. **Side B — Barrier `B-74` (`free_word_degree3_local_adder_cylinder_barrier`):**
   By contrast, enforcing the **exact Boolean full-adder gate convex hull** at every column
   `i ∈ 1..B-1` (exact 4-bit truth table `(w_t, x_{t,i}, x_{t,i-1}, c_{t,i-1}) ∈ {0, 1}^4`,
   where `c_out = (x_{t,i} + w_t * x_{t,i-1} + c_{t,i-1}) / 2` has algebraic degree `3` and
   matches `(x_{t+1,i-1}, c_{t,i})`) PLUS the exact top vacuum gate (`w_t * x_{t, B-1} + c_{t, B-1} ≤ 1`)
   together with consistent row/column edge marginals and `∑ w_t = A`, STILL admits an exact
   kernel-verified rational pseudodistribution (`den = 336`) at **`(S = 28, B = 4, A = 17)`**
   (`D = 2^28 - 3^17 = 139,295,293 > 2^27`, `gcd(28, 17) = 1`, zero `{0, 1}` integer cycles).
-/

namespace CollatzSynthesis.CylinderDegree3AdderBarrier

open scoped BigOperators
open CollatzAnalytic.TwoSwapCutRotation
open CollatzSynthesis.CausalConeLPBarrier

/-! ## 1. Side A: Width `B = 3` Row-Exact Global Coupling Refutes `B-69` -/

/-- Valid single-step `B = 3` (`x < 8`) Collatz shortcut transition without overflowing `[0, 8)`. -/
def IsWidth3Step (w : Bool) (x x' : ℕ) : Prop :=
  x < 8 ∧ x' < 8 ∧
  if w then x % 2 = 1 ∧ 2 * x' = 3 * x + 1 else x % 2 = 0 ∧ 2 * x' = x

/-- Width-3 (`Fin 8`) Farkas row potential: `φ(1) = 1`, `φ(x) = 0` otherwise. -/
def width3Phi (x : ℕ) : ℤ := if x = 1 then 1 else 0

private lemma width3_step_cases {b : Bool} {a c : ℕ} (hs : IsWidth3Step b a c) :
    (a = 0 ∧ c = 0) ∨ (a = 1 ∧ c = 2) ∨ (a = 2 ∧ c = 1) ∨
    (a = 3 ∧ c = 5) ∨ (a = 4 ∧ c = 2) ∨ (a = 6 ∧ c = 3) := by
  rcases hs with ⟨ha, hc, h⟩
  interval_cases a <;> cases b <;> simp at h <;> omega

private lemma width3_never_five (x : ℕ → ℕ) (w : ℕ → Bool)
    (hstep : ∀ k, IsWidth3Step (w k) (x k) (x (k + 1))) (k : ℕ) : x k ≠ 5 := by
  intro h5
  rcases width3_step_cases (hstep k) with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;>
    omega

private lemma width3_never_three (x : ℕ → ℕ) (w : ℕ → Bool)
    (hstep : ∀ k, IsWidth3Step (w k) (x k) (x (k + 1))) (k : ℕ) : x k ≠ 3 := by
  intro h3
  have h5 : x (k + 1) = 5 := by
    rcases width3_step_cases (hstep k) with
      ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ <;> omega
  exact width3_never_five x w hstep (k + 1) h5

private lemma width3_no_overflow_three_steps (x : ℕ → ℕ) (w : ℕ → Bool)
    (hstep : ∀ k, IsWidth3Step (w k) (x k) (x (k + 1))) (k : ℕ) :
    x k = 0 ∨ x k = 1 ∨ x k = 2 ∨ x k = 4 := by
  rcases width3_step_cases (hstep k) with
    ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, hc⟩ | ⟨h0, hc⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr (Or.inl h0))
  · exact False.elim (width3_never_three x w hstep k h0)
  · exact Or.inr (Or.inr (Or.inr h0))
  · exact False.elim (width3_never_three x w hstep (k + 1) hc)

private lemma width3_farkas_step (w0 : Bool) (x0 x1 : ℕ)
    (hsurv : x0 = 0 ∨ x0 = 1 ∨ x0 = 2 ∨ x0 = 4)
    (hs : IsWidth3Step w0 x0 x1) :
    2 * (if w0 then (1 : ℤ) else 0) + width3Phi x1 - width3Phi x0 ≤ 1 := by
  cases w0 <;> rcases hs with ⟨_, _, h⟩ <;> rcases hsurv with rfl | rfl | rfl | rfl <;>
    simp_all [width3Phi] <;> omega

/-- **Side A Theorem (`width_three_row_exact_refutes_b69`):**
any `S`-periodic `width-3` row-exact non-overflowing trajectory with `A` odd steps satisfies
`2 * A ≤ S`, immediately refuting `B-69`'s `(S = 7, B = 3, A = 4)` AND `(S = 28, B = 3, A = 16)`
(`2^28 - 3^16 > 2^27`). -/
theorem width_three_row_exact_refutes_b69 (S A : ℕ)
    (w : ℕ → Bool) (x : ℕ → ℕ)
    (hx_per : ∀ k, x (k + S) = x k)
    (hstep : ∀ k, IsWidth3Step (w k) (x k) (x (k + 1)))
    (hA : ∑ k ∈ Finset.range S, (if w k then (1 : ℤ) else 0) = (A : ℤ)) :
    2 * A ≤ S := by
  have hle_step : ∀ k ∈ Finset.range S,
      2 * (if w k then (1 : ℤ) else 0) + width3Phi (x (k + 1)) - width3Phi (x k) ≤ 1 := by
    intro k _
    exact width3_farkas_step (w k) (x k) (x (k + 1))
      (width3_no_overflow_three_steps x w hstep k) (hstep k)
  have hsum_le := Finset.sum_le_sum hle_step
  have hsplit : ∀ k,
      2 * (if w k then (1 : ℤ) else 0) + width3Phi (x (k + 1)) - width3Phi (x k) =
      2 * (if w k then (1 : ℤ) else 0) + (width3Phi (x (k + 1)) - width3Phi (x k)) := fun _ => by ring
  have hsum_split :
      (∑ k ∈ Finset.range S, (2 * (if w k then (1 : ℤ) else 0) + width3Phi (x (k + 1)) - width3Phi (x k))) =
      2 * (∑ k ∈ Finset.range S, (if w k then (1 : ℤ) else 0)) +
        ∑ k ∈ Finset.range S, (width3Phi (x (k + 1)) - width3Phi (x k)) := by
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htele : ∑ k ∈ Finset.range S, (width3Phi (x (k + 1)) - width3Phi (x k)) = 0 := by
    rw [Finset.sum_range_sub (fun k => width3Phi (x k)) S]
    have hxS := hx_per 0
    rw [zero_add] at hxS
    rw [hxS, sub_self]
  have hrhs : ∑ _k ∈ Finset.range S, (1 : ℤ) = (S : ℤ) := by
    simp
  rw [hsum_split, hA, htele, add_zero, hrhs] at hsum_le
  exact_mod_cast hsum_le

/-! ## 2. Exact Gate-Local Degree-3/4 Boolean Full-Adder Cylinder Relaxation -/

/-- Exact 4-bit Boolean full-adder input state `(w, xi, xim1, cim1) : Fin 16`, representing
bit indices `0..15` cleanly for pure-kernel verification. -/
def Gate4 (k : ℕ) : Bool × Bool × Bool × Bool :=
  (decide ((k / 8) % 2 = 1), decide ((k / 4) % 2 = 1), decide ((k / 2) % 2 = 1), decide (k % 2 = 1))

private def b2n (b : Bool) : ℕ := if b then 1 else 0

/-- Exact 4-bit full-adder sum bit `(xi + w*xim1 + cim1) % 2` (`= x_{t+1, i-1}`). -/
def adderOutBit (k : ℕ) : ℕ :=
  let (w, xi, xim1, cim1) := Gate4 k
  (b2n xi + b2n w * b2n xim1 + b2n cim1) % 2

/-- Exact degree-3 full-adder carry bit `(xi + w*xim1 + cim1) / 2 = c_out` (`= c_{t, i}`). -/
def adderCarryOut (k : ℕ) : ℕ :=
  let (w, xi, xim1, cim1) := Gate4 k
  (b2n xi + b2n w * b2n xim1 + b2n cim1) / 2

/-- Gate-local degree-3/4 full-adder convex-hull cylinder relaxation for `(S, B, A)`:
every column gate `(t, i)` (`1 ≤ i < B`) carries a probability distribution `g t i : Fin 16 → ℝ`
over the 16 Boolean truth-table configurations `(w_t, x_{t,i}, x_{t,i-1}, c_{t,i-1}) ∈ {0,1}^4`,
top boundary `(t, B-1)` carries a vacuum-admissible probability distribution `h t : Fin 8 → ℝ`
zeroing overflow `w_t * x_{t,B-1} + c_{t,B-1} > 1`, matching row/column edge marginals `(x, c, z)`
and global odd-step budget `∑ x_{t, 0} = A`. -/
structure LocalDegree3AdderCylinder (S B A : ℕ) where
  xm : Fin S → Fin B → ℝ
  cm : Fin S → Fin B → ℝ
  zm : Fin S → Fin B → ℝ
  g : Fin S → Fin B → Fin 16 → ℝ
  h : Fin S → Fin 8 → ℝ
  xm_bounds : ∀ t i, 0 ≤ xm t i ∧ xm t i ≤ 1
  cm_bounds : ∀ t i, 0 ≤ cm t i ∧ cm t i ≤ 1
  zm_bounds : ∀ t i, 0 ≤ zm t i ∧ zm t i ≤ 1
  g_nonneg : ∀ t i k, 0 ≤ g t i k
  g_sum : ∀ t (i : Fin B), 1 ≤ i.1 → ∑ k : Fin 16, g t i k = 1
  h_nonneg : ∀ t k, 0 ≤ h t k
  h_sum : ∀ t, ∑ k : Fin 8, h t k = 1
  h_no_overflow : ∀ t (k : Fin 8),
    b2n (decide ((k.1 / 4) % 2 = 1)) * b2n (decide ((k.1 / 2) % 2 = 1)) +
      b2n (decide (k.1 % 2 = 1)) > 1 → h t k = 0
  col0_match : ∀ t (hB : 0 < B),
    cm t ⟨0, hB⟩ = xm t ⟨0, hB⟩ ∧ zm t ⟨0, hB⟩ = xm t ⟨0, hB⟩
  gate_marginals : ∀ t (i : Fin B) (_hi : 1 ≤ i.1),
    (∑ k : Fin 16, (b2n (Gate4 k.1).1 : ℝ) * g t i k = xm t ⟨0, Fin.pos i⟩) ∧
    (∑ k : Fin 16, (b2n (Gate4 k.1).2.1 : ℝ) * g t i k = xm t i) ∧
    (∑ k : Fin 16, (b2n (Gate4 k.1).2.2.1 : ℝ) * g t i k = xm t ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) ∧
    (∑ k : Fin 16, (b2n (Gate4 k.1).2.2.2 : ℝ) * g t i k = cm t ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) ∧
    (∑ k : Fin 16, (b2n (Gate4 k.1).1 : ℝ) * (b2n (Gate4 k.1).2.2.1 : ℝ) * g t i k =
      zm t ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) ∧
    (∑ k : Fin 16, (b2n (Gate4 k.1).1 : ℝ) * (b2n (Gate4 k.1).2.1 : ℝ) * g t i k = zm t i) ∧
    (∑ k : Fin 16, (adderOutBit k.1 : ℝ) * g t i k =
      xm ⟨(t.1 + 1) % S, Nat.mod_lt _ (Fin.pos t)⟩ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) ∧
    (∑ k : Fin 16, (adderCarryOut k.1 : ℝ) * g t i k = cm t i)
  vac_marginals : ∀ t (hB : 0 < B),
    let top := B - 1
    let idx := fun k : Fin 8 => (decide ((k.1 / 4) % 2 = 1), decide ((k.1 / 2) % 2 = 1), decide (k.1 % 2 = 1))
    (∑ k : Fin 8, (b2n (idx k).1 : ℝ) * h t k = xm t ⟨0, hB⟩) ∧
    (∑ k : Fin 8, (b2n (idx k).2.1 : ℝ) * h t k = xm t ⟨top, Nat.sub_lt hB Nat.one_pos⟩) ∧
    (∑ k : Fin 8, (b2n (idx k).2.2 : ℝ) * h t k = cm t ⟨top, Nat.sub_lt hB Nat.one_pos⟩) ∧
    (∑ k : Fin 8, (b2n (idx k).1 : ℝ) * (b2n (idx k).2.1 : ℝ) * h t k =
      zm t ⟨top, Nat.sub_lt hB Nat.one_pos⟩) ∧
    (∑ k : Fin 8, ((b2n (idx k).1 * b2n (idx k).2.1 + b2n (idx k).2.2 : ℕ) : ℝ) * h t k =
      xm ⟨(t.1 + 1) % S, Nat.mod_lt _ (Fin.pos t)⟩ ⟨top, Nat.sub_lt hB Nat.one_pos⟩)
  odd_budget : ∀ hB : 0 < B, ∑ t : Fin S, xm t ⟨0, hB⟩ = (A : ℝ)

/-! ## 3. Exact `den = 336` Certificate for `(S = 28, B = 4, A = 17)` (`D = 139,295,293 > 2^27`) -/

def den336 : ℕ := 336

def xmCert28 : Fin 4 → ℕ
  | ⟨0, _⟩ => 204
  | ⟨1, _⟩ => 136
  | ⟨2, _⟩ => 153
  | ⟨3, _⟩ => 68

def cmCert28 : Fin 4 → ℕ
  | ⟨0, _⟩ => 204
  | ⟨1, _⟩ => 170
  | ⟨2, _⟩ => 136
  | ⟨3, _⟩ => 68

def zmCert28 : Fin 4 → ℕ
  | ⟨0, _⟩ => 204
  | ⟨1, _⟩ => 85
  | ⟨2, _⟩ => 85
  | ⟨3, _⟩ => 0

def gateCert28 : Fin 4 → Fin 16 → ℕ
  | ⟨1, _⟩, ⟨1, _⟩ => 81
  | ⟨1, _⟩, ⟨4, _⟩ => 51
  | ⟨1, _⟩, ⟨10, _⟩ => 34
  | ⟨1, _⟩, ⟨11, _⟩ => 85
  | ⟨1, _⟩, ⟨14, _⟩ => 47
  | ⟨1, _⟩, ⟨15, _⟩ => 38
  | ⟨2, _⟩, ⟨0, _⟩ => 64
  | ⟨2, _⟩, ⟨4, _⟩ => 17
  | ⟨2, _⟩, ⟨7, _⟩ => 51
  | ⟨2, _⟩, ⟨9, _⟩ => 119
  | ⟨2, _⟩, ⟨14, _⟩ => 85
  | ⟨3, _⟩, ⟨1, _⟩ => 64
  | ⟨3, _⟩, ⟨7, _⟩ => 68
  | ⟨3, _⟩, ⟨8, _⟩ => 115
  | ⟨3, _⟩, ⟨9, _⟩ => 4
  | ⟨3, _⟩, ⟨10, _⟩ => 85
  | _, _ => 0

def vacCert28 : Fin 8 → ℕ
  | ⟨1, _⟩ => 64
  | ⟨2, _⟩ => 68
  | ⟨4, _⟩ => 200
  | ⟨5, _⟩ => 4
  | _ => 0

private lemma sum_fin16_div336 (c f : Fin 16 → ℕ) (rhs : ℕ)
    (h : ∑ k : Fin 16, c k * f k = rhs) :
    ∑ k : Fin 16, (c k : ℝ) * ((f k : ℝ) / 336) = (rhs : ℝ) / 336 := by
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  congr 1
  exact_mod_cast h

private lemma sum_fin8_div336 (c f : Fin 8 → ℕ) (rhs : ℕ)
    (h : ∑ k : Fin 8, c k * f k = rhs) :
    ∑ k : Fin 8, (c k : ℝ) * ((f k : ℝ) / 336) = (rhs : ℝ) / 336 := by
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  congr 1
  exact_mod_cast h

private lemma sum_fin16_ones_div336 (f : Fin 16 → ℕ) (h : ∑ k : Fin 16, f k = 336) :
    ∑ k : Fin 16, ((f k : ℝ) / 336) = 1 := by
  rw [← Finset.sum_div]
  have hr : ∑ k : Fin 16, (f k : ℝ) = (336 : ℝ) := by exact_mod_cast h
  rw [hr]; norm_num

private lemma sum_fin8_ones_div336 (f : Fin 8 → ℕ) (h : ∑ k : Fin 8, f k = 336) :
    ∑ k : Fin 8, ((f k : ℝ) / 336) = 1 := by
  rw [← Finset.sum_div]
  have hr : ∑ k : Fin 8, (f k : ℝ) = (336 : ℝ) := by exact_mod_cast h
  rw [hr]; norm_num

/-- Concrete `(28, 4, 17)` `LocalDegree3AdderCylinder` instance built from the `den = 336` witness. -/
noncomputable def certLocalAdder28 : LocalDegree3AdderCylinder 28 4 17 where
  xm _ i := (xmCert28 i : ℝ) / 336
  cm _ i := (cmCert28 i : ℝ) / 336
  zm _ i := (zmCert28 i : ℝ) / 336
  g _ i k := (gateCert28 i k : ℝ) / 336
  h _ k := (vacCert28 k : ℝ) / 336
  xm_bounds _ i := ⟨by positivity, by
    fin_cases i <;> norm_num [xmCert28]⟩
  cm_bounds _ i := ⟨by positivity, by
    fin_cases i <;> norm_num [cmCert28]⟩
  zm_bounds _ i := ⟨by positivity, by
    fin_cases i <;> norm_num [zmCert28]⟩
  g_nonneg _ i k := by positivity
  g_sum _ i hi := by
    rcases i with ⟨iv, hiv⟩
    dsimp at hi
    rcases (by omega : iv = 1 ∨ iv = 2 ∨ iv = 3) with rfl | rfl | rfl
    · exact sum_fin16_ones_div336 (gateCert28 1) (by decide)
    · exact sum_fin16_ones_div336 (gateCert28 2) (by decide)
    · exact sum_fin16_ones_div336 (gateCert28 3) (by decide)
  h_nonneg _ k := by positivity
  h_sum _ := sum_fin8_ones_div336 vacCert28 (by decide)
  h_no_overflow _ k hgt := by
    fin_cases k <;> simp_all [vacCert28, b2n]
  col0_match _ _ := by
    norm_num [xmCert28, cmCert28, zmCert28]
  gate_marginals _ i hi := by
    rcases i with ⟨iv, hiv⟩
    dsimp at hi
    rcases (by omega : iv = 1 ∨ iv = 2 ∨ iv = 3) with rfl | rfl | rfl
    · refine ⟨
        sum_fin16_div336 (fun k => b2n (Gate4 k.1).1) (gateCert28 1) 204 (by decide),
        sum_fin16_div336 (fun k => b2n (Gate4 k.1).2.1) (gateCert28 1) (xmCert28 1) (by decide),
        sum_fin16_div336 (fun k => b2n (Gate4 k.1).2.2.1) (gateCert28 1) (xmCert28 0) (by decide),
        sum_fin16_div336 (fun k => b2n (Gate4 k.1).2.2.2) (gateCert28 1) (cmCert28 0) (by decide),
        ?_, ?_,
        sum_fin16_div336 (fun k => adderOutBit k.1) (gateCert28 1) (xmCert28 0) (by decide),
        sum_fin16_div336 (fun k => adderCarryOut k.1) (gateCert28 1) (cmCert28 1) (by decide)⟩
      · simpa [Nat.cast_mul] using
          sum_fin16_div336 (fun k => b2n (Gate4 k.1).1 * b2n (Gate4 k.1).2.2.1) (gateCert28 1) (zmCert28 0) (by decide)
      · simpa [Nat.cast_mul] using
          sum_fin16_div336 (fun k => b2n (Gate4 k.1).1 * b2n (Gate4 k.1).2.1) (gateCert28 1) (zmCert28 1) (by decide)
    · refine ⟨
        sum_fin16_div336 (fun k => b2n (Gate4 k.1).1) (gateCert28 2) 204 (by decide),
        sum_fin16_div336 (fun k => b2n (Gate4 k.1).2.1) (gateCert28 2) (xmCert28 2) (by decide),
        sum_fin16_div336 (fun k => b2n (Gate4 k.1).2.2.1) (gateCert28 2) (xmCert28 1) (by decide),
        sum_fin16_div336 (fun k => b2n (Gate4 k.1).2.2.2) (gateCert28 2) (cmCert28 1) (by decide),
        ?_, ?_,
        sum_fin16_div336 (fun k => adderOutBit k.1) (gateCert28 2) (xmCert28 1) (by decide),
        sum_fin16_div336 (fun k => adderCarryOut k.1) (gateCert28 2) (cmCert28 2) (by decide)⟩
      · simpa [Nat.cast_mul] using
          sum_fin16_div336 (fun k => b2n (Gate4 k.1).1 * b2n (Gate4 k.1).2.2.1) (gateCert28 2) (zmCert28 1) (by decide)
      · simpa [Nat.cast_mul] using
          sum_fin16_div336 (fun k => b2n (Gate4 k.1).1 * b2n (Gate4 k.1).2.1) (gateCert28 2) (zmCert28 2) (by decide)
    · refine ⟨
        sum_fin16_div336 (fun k => b2n (Gate4 k.1).1) (gateCert28 3) 204 (by decide),
        sum_fin16_div336 (fun k => b2n (Gate4 k.1).2.1) (gateCert28 3) (xmCert28 3) (by decide),
        sum_fin16_div336 (fun k => b2n (Gate4 k.1).2.2.1) (gateCert28 3) (xmCert28 2) (by decide),
        sum_fin16_div336 (fun k => b2n (Gate4 k.1).2.2.2) (gateCert28 3) (cmCert28 2) (by decide),
        ?_, ?_,
        sum_fin16_div336 (fun k => adderOutBit k.1) (gateCert28 3) (xmCert28 2) (by decide),
        sum_fin16_div336 (fun k => adderCarryOut k.1) (gateCert28 3) (cmCert28 3) (by decide)⟩
      · simpa [Nat.cast_mul] using
          sum_fin16_div336 (fun k => b2n (Gate4 k.1).1 * b2n (Gate4 k.1).2.2.1) (gateCert28 3) (zmCert28 2) (by decide)
      · simpa [Nat.cast_mul] using
          sum_fin16_div336 (fun k => b2n (Gate4 k.1).1 * b2n (Gate4 k.1).2.1) (gateCert28 3) (zmCert28 3) (by decide)
  vac_marginals _ _ := by
    dsimp only []
    refine ⟨
      sum_fin8_div336 (fun k => b2n (decide ((k.1 / 4) % 2 = 1))) vacCert28 204 (by decide),
      sum_fin8_div336 (fun k => b2n (decide ((k.1 / 2) % 2 = 1))) vacCert28 68 (by decide),
      sum_fin8_div336 (fun k => b2n (decide (k.1 % 2 = 1))) vacCert28 68 (by decide),
      ?_, ?_⟩
    · simpa [Nat.cast_mul, zmCert28] using
        sum_fin8_div336 (fun k => b2n (decide ((k.1 / 4) % 2 = 1)) * b2n (decide ((k.1 / 2) % 2 = 1)))
          vacCert28 0 (by decide)
    · simpa [Nat.cast_add, Nat.cast_mul, xmCert28] using
        sum_fin8_div336 (fun k => b2n (decide ((k.1 / 4) % 2 = 1)) * b2n (decide ((k.1 / 2) % 2 = 1)) +
          b2n (decide (k.1 % 2 = 1))) vacCert28 68 (by decide)
  odd_budget _ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [xmCert28]

/-- **Barrier `B-74` (`free_word_degree3_local_adder_cylinder_barrier`):**
1. Width `B = 3` row-exact global coupling forces `2 * A ≤ S`, refuting `B-69`'s `(7, 3, 4)` and `(28, 3, 16)`.
2. At `(S = 28, B = 4, A = 17)` (`D = 2^28 - 3^17 = 139,295,293 > 2^27`, `gcd(28, 17) = 1`, zero
   `{0, 1}` integer cycles), the gate-local degree-3/4 Boolean full-adder convex-hull cylinder
   admits an exact rational pseudodistribution (`den = 336`). -/
theorem free_word_degree3_local_adder_cylinder_barrier :
    (∀ (S A : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ),
      (∀ k, x (k + S) = x k) → (∀ k, IsWidth3Step (w k) (x k) (x (k + 1))) →
      (∑ k ∈ Finset.range S, (if w k then (1 : ℤ) else 0) = (A : ℤ)) → 2 * A ≤ S) ∧
    (2 ^ 27 < 2 ^ 28 - 3 ^ 17 ∧ Nat.Coprime 28 17 ∧
      Nonempty (LocalDegree3AdderCylinder 28 4 17)) := by
  exact ⟨width_three_row_exact_refutes_b69, by decide, by decide, ⟨certLocalAdder28⟩⟩

end CollatzSynthesis.CylinderDegree3AdderBarrier

#print axioms CollatzSynthesis.CylinderDegree3AdderBarrier.width_three_row_exact_refutes_b69
#print axioms CollatzSynthesis.CylinderDegree3AdderBarrier.certLocalAdder28
#print axioms CollatzSynthesis.CylinderDegree3AdderBarrier.free_word_degree3_local_adder_cylinder_barrier
