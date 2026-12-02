/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AffineCycleSharpness
import CollatzAnalytic.UniformSpreadCycleExclusion

/-!
# Universal `(2, b, c)` Spread Floors & `(a, b, c)` Window Discrepancy–Spread Bounds

Extends `UniformSpreadCycleExclusion` (`x_max > 3 * x_min` for `3x + 1`) to general coprime
piecewise-affine maps `T_{2,b,c}` (`b ≥ 3` odd, `c ≥ 1` odd) and general `T_{a,b,c}` maps:

1. **Exact Parity-Faithfulness Bridge (`isGenAffineStep_two_odd_iff_genShortcutStep`):**
   For odd `b ≥ 1` and odd `c ≥ 1`, `IsGenAffineStep 2 b c` agrees step-for-step with the
   parity-driven shortcut map `genShortcutStep b c`.
2. **Universal `(2, b, c)` Spread-`≤ b` Divisibility Dichotomy (`gen_two_b_c_spread_le_b_forces_den_dvd_shift`):**
   Every positive periodic `T_{2,b,c}` trajectory confined to `[m, M]` with `M ≤ b * m` yields
   an adjacent-swap sub-orbit pair satisfying `(2^S' - b^A') * (q - p) = c * 2^(S' - 2)` and
   forcing `(2^S' - b^A') ∣ c`.
3. **Sharp Non-Mersenne `(2, b, 1)` Spread Floor (`gen_two_b_one_nontrivial_spread_gt_b`):**
   Specializing to `c = 1` via `two_pow_sub_odd_pow_eq_one_iff`, the sole `T_{2,b,1}` cycle with
   `M ≤ b * m` is the Mersenne `1`-circuit `{1, 2, ..., 2^(S'-1)}` (`b = 2^S' - 1`); for every
   non-Mersenne odd `b ≥ 3` (e.g. `5x + 1`), **every** positive cycle satisfies `x_max > b * x_min`,
   while at `c = 5 > 1`, `3x + 5` realizes `{23, 37, 58, 29, 46}` (`58 < 3 * 23`).
4. **Universal Pure-Integer `(a, b, c)` Window Discrepancy–Spread Inequality (`gen_abc_window_discrepancy_spread_bound`):**
   Across any two `L`-windows of active counts `m₁, m₂` on a positive periodic `T_{a,b,c}` orbit
   in `[m, M]`, `b^m₁ * m^(m₂ + 2) ≤ M^2 * (b * m + c)^m₂`.
-/

namespace CollatzAnalytic.GenSpreadAndDiscrepancy

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.AffineSternBrocotCocycle
open CollatzAnalytic.AffineCycleSharpness

/-! ## 1. Generalized `(2, b, c)` Shortcut Dynamics & Cocycle Bridge -/

/-- Compressed shortcut map `T_{2,b,c}(n)`: `n / 2` if even, `(b * n + c) / 2` if odd. -/
def genShortcutStep (b c n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (b * n + c) / 2

/-- Iterated generalized shortcut map `T_{2,b,c}^[t](x)`. -/
def iterGenShortcut (b c : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => iterGenShortcut b c t (genShortcutStep b c x)

/-- Parity word read along `t` steps of `T_{2,b,c}` starting from `x`. -/
def genParityVec (b c : ℕ) : ℕ → ℕ → List Bool
  | 0, _ => []
  | t + 1, x => (x % 2 == 1) :: genParityVec b c t (genShortcutStep b c x)

theorem iterGenShortcut_add (b c s t x : ℕ) :
    iterGenShortcut b c (s + t) x = iterGenShortcut b c t (iterGenShortcut b c s x) := by
  induction s generalizing x with
  | zero => simp [iterGenShortcut]
  | succ s ih =>
    rw [Nat.succ_add]
    exact ih (genShortcutStep b c x)

theorem iterGenShortcut_succ_right (b c t y : ℕ) :
    iterGenShortcut b c (t + 1) y = genShortcutStep b c (iterGenShortcut b c t y) := by
  rw [iterGenShortcut_add]; rfl

theorem genParityVec_add (b c s t x : ℕ) :
    genParityVec b c (s + t) x =
      genParityVec b c s x ++ genParityVec b c t (iterGenShortcut b c s x) := by
  induction s generalizing x with
  | zero => simp [genParityVec, iterGenShortcut]
  | succ s ih =>
    rw [Nat.succ_add]
    simp only [genParityVec, iterGenShortcut, List.cons_append]
    rw [ih (genShortcutStep b c x)]

theorem genParityVec_length (b c t x : ℕ) : (genParityVec b c t x).length = t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp [genParityVec, ih]

theorem genParityVec_add_one (b c t y : ℕ) :
    genParityVec b c (t + 1) y =
      genParityVec b c t y ++ [iterGenShortcut b c t y % 2 == 1] := by
  rw [genParityVec_add]; rfl

theorem genParityVec_add_two (b c t y : ℕ) :
    genParityVec b c (t + 2) y =
      genParityVec b c t y ++
        [iterGenShortcut b c t y % 2 == 1, iterGenShortcut b c (t + 1) y % 2 == 1] := by
  rw [genParityVec_add, iterGenShortcut_succ_right]; rfl

theorem genParityVec_congr {b c x y : ℕ} :
    ∀ t : ℕ, (∀ s < t, iterGenShortcut b c s x % 2 = iterGenShortcut b c s y % 2) →
      genParityVec b c t x = genParityVec b c t y
  | 0, _ => rfl
  | t + 1, h => by
    rw [genParityVec_add_one, genParityVec_add_one,
      genParityVec_congr t (fun s hs => h s (by omega)), h t (by omega)]

/-- Exact equivalence between `IsGenAffineStep 2 b c` on nonnegative integers and `genShortcutStep b c`
whenever `b` and `c` are odd. -/
theorem isGenAffineStep_two_odd_iff_genShortcutStep {b c : ℕ}
    (hb_odd : Odd b) (hc_odd : Odd c) {bit : Bool} {x y : ℕ} :
    IsGenAffineStep 2 b c bit (x : ℤ) (y : ℤ) ↔
      bit = (x % 2 == 1) ∧ y = genShortcutStep b c x := by
  unfold IsGenAffineStep genShortcutStep
  rcases hb_odd with ⟨kb, rfl⟩
  rcases hc_odd with ⟨kc, rfl⟩
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h
      have hxy : 2 * y = x := by exact_mod_cast h
      have hx_even : x % 2 = 0 := by omega
      simp only [hx_even, ↓reduceIte]
      refine ⟨?_, by omega⟩
      decide +revert
    · rintro ⟨hx_eq, rfl⟩
      have hx_even : x % 2 = 0 := by
        cases h0 : (x % 2 == 1) <;> simp_all
      simp only [hx_even, ↓reduceIte]
      have hxy : 2 * (x / 2) = x := by omega
      exact_mod_cast hxy
  · simp only [↓reduceIte]
    constructor
    · intro h
      have hmul : 2 * y = (2 * kb + 1) * x + (2 * kc + 1) := by exact_mod_cast h
      by_cases hx0 : x % 2 = 0
      · exfalso
        have hx2 : x = 2 * (x / 2) := by omega
        have hstep : (2 * kb + 1) * x + (2 * kc + 1) =
            2 * ((2 * kb + 1) * (x / 2) + kc) + 1 := by
          calc (2 * kb + 1) * x + (2 * kc + 1)
              = (2 * kb + 1) * (2 * (x / 2)) + (2 * kc + 1) := by conv_lhs => rw [hx2]
            _ = 2 * ((2 * kb + 1) * (x / 2) + kc) + 1 := by ring
        omega
      · have hx1 : x % 2 = 1 := by omega
        have hx2 : x = 2 * (x / 2) + 1 := by omega
        have hexp : (2 * kb + 1) * x + (2 * kc + 1) =
            2 * ((2 * kb + 1) * (x / 2) + kb + kc + 1) := by
          calc (2 * kb + 1) * x + (2 * kc + 1)
              = (2 * kb + 1) * (2 * (x / 2) + 1) + (2 * kc + 1) := by conv_lhs => rw [hx2]
            _ = 2 * ((2 * kb + 1) * (x / 2) + kb + kc + 1) := by ring
        simp only [hx0, ↓reduceIte]
        rw [hexp, Nat.mul_div_right _ (by decide)]
        exact ⟨by simp [hx1], by linarith⟩
    · rintro ⟨hx_eq, rfl⟩
      have hx1 : x % 2 = 1 := by
        cases h0 : (x % 2 == 1) <;> simp_all
      have hx_ne : x % 2 ≠ 0 := by omega
      have hx2 : x = 2 * (x / 2) + 1 := by omega
      have hexp : (2 * kb + 1) * x + (2 * kc + 1) =
          2 * ((2 * kb + 1) * (x / 2) + kb + kc + 1) := by
        calc (2 * kb + 1) * x + (2 * kc + 1)
            = (2 * kb + 1) * (2 * (x / 2) + 1) + (2 * kc + 1) := by conv_lhs => rw [hx2]
          _ = 2 * ((2 * kb + 1) * (x / 2) + kb + kc + 1) := by ring
      simp only [hx_ne, ↓reduceIte]
      rw [hexp, Nat.mul_div_right _ (by decide)]
      have hZ : (2 : ℤ) * (((2 * kb + 1) * (x / 2) + kb + kc + 1 : ℕ) : ℤ) =
          (((2 * kb + 1) * x + (2 * kc + 1) : ℕ) : ℤ) := by
        exact_mod_cast hexp.symm
      simpa using hZ

private theorem wordAt_genParityVec_eq (b c t x : ℕ) :
    ∀ k < t, wordAt (genParityVec b c t x) k = (iterGenShortcut b c k x % 2 == 1) := by
  induction t generalizing x with
  | zero => intro k hk; omega
  | succ t ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      have hk' : k < t := by omega
      simpa [genParityVec, wordAt, iterGenShortcut] using ih (genShortcutStep b c x) k hk'

theorem genParityVec_shortcut_diophantine {b c : ℕ} (hb_odd : Odd b) (hc_odd : Odd c)
    (t x : ℕ) :
    (2 : ℤ) ^ t * (iterGenShortcut b c t x : ℤ) =
      (b : ℤ) ^ shortcutOnes (genParityVec b c t x) * (x : ℤ) +
        (c : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) (genParityVec b c t x) := by
  have hstep : ∀ k < (genParityVec b c t x).length,
      IsGenAffineStep 2 b c (wordAt (genParityVec b c t x) k)
        (iterGenShortcut b c k x : ℤ) (iterGenShortcut b c (k + 1) x : ℤ) := by
    intro k hk
    rw [genParityVec_length] at hk
    rw [wordAt_genParityVec_eq b c t x k hk, iterGenShortcut_succ_right]
    exact (isGenAffineStep_two_odd_iff_genShortcutStep hb_odd hc_odd).mpr ⟨rfl, rfl⟩
  have hblk := isGenAffineStep_block_eq (a := 2) (b := b) (c := (c : ℤ))
    (genParityVec b c t x) (fun k => (iterGenShortcut b c k x : ℤ)) hstep
  rw [genParityVec_length] at hblk
  exact hblk

private theorem genHornerDrift_eq_zero_of_shortcutOnes_eq_zero {R : Type*} [CommRing R]
    (a b : R) : ∀ {u : List Bool}, shortcutOnes u = 0 → genHornerDrift a b u = 0
  | [], _ => rfl
  | false :: xs, h => by
    simp only [shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add] at h
    simp [genHornerDrift, genHornerDrift_eq_zero_of_shortcutOnes_eq_zero a b h]
  | true :: _, h => by
    simp [shortcutOnes] at h

/-! ## 2. Adjacent-Swap Period Diophantine Identity & Spread-`≤ b` Orbits -/

/-- Two cycles of period `t + 2` under `T_{2,b,c}` (`Odd b`, `Odd c`, `1 ≤ c`) whose parity words
are `u ++ [1, 0]` and `u ++ [0, 1]` satisfy `(2^(t+2) - b^(a+1)) * (q - p) = c * 2^t` and
`(2^(t+2) - b^(a+1)) ∣ c`. -/
theorem gen_swap_pair_den_dvd_shift {b c p q t : ℕ}
    (hb_odd : Odd b) (hc_odd : Odd c) (hc_pos : 1 ≤ c) (hpq : p < q)
    (hword : genParityVec b c t p = genParityVec b c t q)
    (hp1 : iterGenShortcut b c t p % 2 = 1) (hp2 : iterGenShortcut b c (t + 1) p % 2 = 0)
    (hq1 : iterGenShortcut b c t q % 2 = 0) (hq2 : iterGenShortcut b c (t + 1) q % 2 = 1)
    (hpc : iterGenShortcut b c (t + 2) p = p) (hqc : iterGenShortcut b c (t + 2) q = q) :
    let a := shortcutOnes (genParityVec b c t p)
    b ^ (a + 1) < 2 ^ (t + 2) ∧
    (2 ^ (t + 2) - b ^ (a + 1)) * (q - p) = c * 2 ^ t ∧
    (2 ^ (t + 2) - b ^ (a + 1)) ∣ c := by
  have wp : genParityVec b c (t + 2) p = genParityVec b c t p ++ [true, false] := by
    rw [genParityVec_add_two]; simp [hp1, hp2]
  have wq : genParityVec b c (t + 2) q = genParityVec b c t p ++ [false, true] := by
    rw [genParityVec_add_two, hword]; simp [hq1, hq2]
  have o1 : shortcutOnes [true, false] = 1 := rfl
  have o2 : shortcutOnes [false, true] = 1 := rfl
  have d1 : genHornerDrift (2 : ℤ) (b : ℤ) [true, false] = 1 := by
    simp [genHornerDrift, shortcutOnes]
  have d2 : genHornerDrift (2 : ℤ) (b : ℤ) [false, true] = 2 := by
    simp [genHornerDrift, shortcutOnes]
  have Ep := genParityVec_shortcut_diophantine hb_odd hc_odd (t + 2) p
  have Eq := genParityVec_shortcut_diophantine hb_odd hc_odd (t + 2) q
  rw [wp, hpc, shortcutOnes_append, genHornerDrift_append, genParityVec_length, o1, d1] at Ep
  rw [wq, hqc, shortcutOnes_append, genHornerDrift_append, genParityVec_length, o2, d2] at Eq
  set a := shortcutOnes (genParityVec b c t p)
  set d := genHornerDrift (2 : ℤ) (b : ℤ) (genParityVec b c t p)
  have hdiffZ : ((2 : ℤ) ^ (t + 2) - (b : ℤ) ^ (a + 1)) * ((q : ℤ) - (p : ℤ)) =
      (c : ℤ) * (2 : ℤ) ^ t := by
    nlinarith [Ep, Eq]
  have hrhs_pos : (0 : ℤ) < (c : ℤ) * (2 : ℤ) ^ t := by positivity
  have hqp_pos : (0 : ℤ) < (q : ℤ) - (p : ℤ) := by omega
  have hden_pos : (0 : ℤ) < (2 : ℤ) ^ (t + 2) - (b : ℤ) ^ (a + 1) := by nlinarith
  have hlt : b ^ (a + 1) < 2 ^ (t + 2) := by
    have : ((b ^ (a + 1) : ℕ) : ℤ) < ((2 ^ (t + 2) : ℕ) : ℤ) := by push_cast; omega
    exact Int.ofNat_lt.mp this
  have hmulN : (2 ^ (t + 2) - b ^ (a + 1)) * (q - p) = c * 2 ^ t := by
    zify [hlt.le, hpq.le]
    exact hdiffZ
  have hodd_bA : Odd (b ^ (a + 1)) := hb_odd.pow
  have heven_2S : Even (2 ^ (t + 2)) := by
    rw [show t + 2 = (t + 1) + 1 by ring, pow_succ]
    exact ⟨2 ^ (t + 1), by ring⟩
  have hodd_diff : Odd (2 ^ (t + 2) - b ^ (a + 1)) := by
    rcases hodd_bA with ⟨m', hm'⟩
    rcases heven_2S with ⟨n', hn'⟩
    refine ⟨n' - m' - 1, ?_⟩
    omega
  have hcop2 : Nat.Coprime (2 ^ (t + 2) - b ^ (a + 1)) 2 := Nat.coprime_two_right.mpr hodd_diff
  have hcop2t : Nat.Coprime (2 ^ (t + 2) - b ^ (a + 1)) (2 ^ t) := hcop2.pow_right t
  have hdvd : (2 ^ (t + 2) - b ^ (a + 1)) ∣ c := by
    have hdvd_mul : (2 ^ (t + 2) - b ^ (a + 1)) ∣ c * 2 ^ t := ⟨q - p, hmulN.symm⟩
    exact hcop2t.dvd_of_dvd_mul_right hdvd_mul
  exact ⟨hlt, hmulN, hdvd⟩

/-- Periodic `T_{2,b,c}` orbit confined to `[m, M]` with `M ≤ b * m` (`b ≥ 3` odd, `c ≥ 1` odd). -/
structure GenSpreadOrbit (f : ℕ → ℕ) (S m M b c : ℕ) : Prop where
  step : ∀ k, f (k + 1) = genShortcutStep b c (f k)
  per : ∀ k, f (k + S) = f k
  lo : ∀ k, m ≤ f k
  hi : ∀ k, f k ≤ M
  spread : M ≤ b * m
  m_pos : 1 ≤ m
  S_pos : 1 ≤ S
  b_ge3 : 3 ≤ b
  b_odd : Odd b
  c_pos : 1 ≤ c
  c_odd : Odd c

namespace GenSpreadOrbit

variable {f : ℕ → ℕ} {S m M b c : ℕ}

theorem step_cases (h : GenSpreadOrbit f S m M b c) (k : ℕ) :
    (f k % 2 = 0 ∧ 2 * f (k + 1) = f k) ∨
      (f k % 2 = 1 ∧ 2 * f (k + 1) = b * f k + c) := by
  have h1 := h.step k
  simp only [genShortcutStep] at h1
  split_ifs at h1 with he
  · left; exact ⟨he, by omega⟩
  · right
    have hpar : f k % 2 = 1 := by omega
    have hxm : f k = 2 * (f k / 2) + 1 := by omega
    rcases h.b_odd with ⟨kb, hkb⟩
    rcases h.c_odd with ⟨kc, hkc⟩
    have heven : (b * f k + c) % 2 = 0 := by
      rw [hkb, hkc, hxm]
      have hexp : (2 * kb + 1) * (2 * (f k / 2) + 1) + (2 * kc + 1) =
          2 * ((2 * kb + 1) * (f k / 2) + kb + kc + 1) := by ring
      rw [hexp]
      omega
    exact ⟨hpar, by omega⟩

theorem pred (h : GenSpreadOrbit f S m M b c) (k : ℕ) : ∃ k', f k = f (k' + 1) := by
  refine ⟨k + S - 1, ?_⟩
  have hS := h.S_pos
  have e : k + S - 1 + 1 = k + S := by omega
  rw [e, h.per k]

theorem iter_eq (h : GenSpreadOrbit f S m M b c) :
    ∀ t k, iterGenShortcut b c t (f k) = f (k + t)
  | 0, _ => rfl
  | t + 1, k => by
    have e : k + (t + 1) = k + 1 + t := by omega
    rw [e, ← iter_eq h t (k + 1), h.step k]; rfl

theorem odd_iff_lt (h : GenSpreadOrbit f S m M b c) (k : ℕ) : f k % 2 = 1 ↔ f k < 2 * m := by
  rcases h.step_cases k with ⟨he, hs⟩ | ⟨ho, hs⟩
  · have hlo := h.lo (k + 1)
    constructor
    · intro h1; omega
    · intro hlt; omega
  · have hhi := h.hi (k + 1)
    have hsp := h.spread
    have hb := h.b_ge3
    have hc := h.c_pos
    have hbm : b * f k < b * (2 * m) := by nlinarith
    exact ⟨fun _ => Nat.lt_of_mul_lt_mul_left hbm, fun _ => ho⟩

theorem even_image_lt_odd_image (h : GenSpreadOrbit f S m M b c) {x y : ℕ}
    (hx : f x % 2 = 0) (hy : f y % 2 = 1) : f (x + 1) < f (y + 1) := by
  rcases h.step_cases x with ⟨_, hsx⟩ | ⟨hox, _⟩
  · rcases h.step_cases y with ⟨hey, _⟩ | ⟨_, hsy⟩
    · omega
    · have hhi := h.hi x
      have hlo := h.lo y
      have hsp := h.spread
      have hb := h.b_ge3
      have hc := h.c_pos
      have hmul : b * m ≤ b * f y := Nat.mul_le_mul_left b hlo
      omega
  · omega

theorem adj_step (h : GenSpreadOrbit f S m M b c) {x y : ℕ} (hlt : f x < f y)
    (hgap : ∀ k, ¬ (f x < f k ∧ f k < f y)) (hpar : f x % 2 = f y % 2) :
    f (x + 1) < f (y + 1) ∧ ∀ k, ¬ (f (x + 1) < f k ∧ f k < f (y + 1)) := by
  rcases h.step_cases x with ⟨hex, hsx⟩ | ⟨hox, hsx⟩
  · rcases h.step_cases y with ⟨hey, hsy⟩ | ⟨hoy, _⟩
    · refine ⟨by omega, ?_⟩
      intro k ⟨hk1, hk2⟩
      obtain ⟨k', hk'⟩ := h.pred k
      rcases h.step_cases k' with ⟨hek, hsk⟩ | ⟨hok, _⟩
      · exact hgap k' ⟨by omega, by omega⟩
      · have hev := h.even_image_lt_odd_image hey hok
        omega
    · omega
  · rcases h.step_cases y with ⟨hey, _⟩ | ⟨hoy, hsy⟩
    · omega
    · have hb := h.b_ge3
      have hmul : b * f x < b * f y := Nat.mul_lt_mul_of_pos_left hlt (by omega)
      refine ⟨by omega, ?_⟩
      intro k ⟨hk1, hk2⟩
      obtain ⟨k', hk'⟩ := h.pred k
      rcases h.step_cases k' with ⟨hek, _⟩ | ⟨hok, hsk⟩
      · have hev := h.even_image_lt_odd_image hek hox
        omega
      · have h1 : b * f x < b * f k' := by omega
        have h2 : b * f k' < b * f y := by omega
        exact hgap k' ⟨Nat.lt_of_mul_lt_mul_left h1, Nat.lt_of_mul_lt_mul_left h2⟩

theorem max_even (h : GenSpreadOrbit f S m M b c) {j : ℕ} (hj : f j = M) : M % 2 = 0 := by
  rcases h.step_cases j with ⟨hej, hsj⟩ | ⟨hoj, hsj⟩
  · rw [← hj]; exact hej
  · have hhi := h.hi (j + 1)
    have hb := h.b_ge3
    have hc := h.c_pos
    have hm := h.m_pos
    have hM : 1 ≤ M := by have := h.lo j; omega
    nlinarith

theorem min_odd (h : GenSpreadOrbit f S m M b c) {i : ℕ} (hi : f i = m) : m % 2 = 1 := by
  rcases h.step_cases i with ⟨hei, hsi⟩ | ⟨hoi, _⟩
  · have hlo := h.lo (i + 1)
    have hm := h.m_pos
    omega
  · rw [← hi]; exact hoi

theorem adj_mixed (h : GenSpreadOrbit f S m M b c) {i j : ℕ} (hi : f i = m) (hj : f j = M)
    {x y : ℕ} (hlt : f x < f y) (hgap : ∀ k, ¬ (f x < f k ∧ f k < f y))
    (hpar : f x % 2 ≠ f y % 2) :
    f x % 2 = 1 ∧ f y % 2 = 0 ∧ f (x + 1) = M ∧ f (y + 1) = m := by
  have oa := (h.odd_iff_lt x).symm
  have ob := (h.odd_iff_lt y).symm
  have hox : f x % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (f x) with h0 | h1
    · rcases Nat.mod_two_eq_zero_or_one (f y) with h0' | h1'
      · omega
      · have : f y < 2 * m := (h.odd_iff_lt y).mp h1'
        have : ¬ f x < 2 * m := fun hc => by have := (h.odd_iff_lt x).mpr hc; omega
        omega
    · exact h1
  have hey : f y % 2 = 0 := by omega
  obtain ⟨j', hj'⟩ := h.pred j
  have hjj' : f j' % 2 = 1 := by
    rcases h.step_cases j' with ⟨hej', hsj'⟩ | ⟨hoj', _⟩
    · have hhi := h.hi j'
      have hm := h.m_pos
      have hM : 1 ≤ M := by have := h.lo j; omega
      omega
    · exact hoj'
  obtain ⟨i', hi'⟩ := h.pred i
  have hii' : f i' % 2 = 0 := by
    rcases h.step_cases i' with ⟨hei', _⟩ | ⟨hoi', hsi'⟩
    · exact hei'
    · have hlo := h.lo i'
      have hb := h.b_ge3
      have hc := h.c_pos
      have hm := h.m_pos
      nlinarith
  have hsx := h.step_cases x
  have hsy := h.step_cases y
  have hsj' := h.step_cases j'
  have hsi' := h.step_cases i'
  have hb := h.b_ge3
  have hfx_eq : f x = f j' := by
    rcases hsx with ⟨_, _⟩ | ⟨_, hsx1⟩
    · omega
    · rcases hsj' with ⟨_, _⟩ | ⟨_, hsj1⟩
      · omega
      · have hhi1 := h.hi (x + 1)
        have hle : b * f x ≤ b * f j' := by omega
        have hfx_le : f x ≤ f j' := Nat.le_of_mul_le_mul_left hle (by omega)
        by_contra hne
        have hlt_j : f x < f j' := by omega
        have hj'_lt : f j' < 2 * m := (h.odd_iff_lt j').mp hjj'
        have h2m_le : 2 * m ≤ f y := by
          by_contra hlt2
          have := (h.odd_iff_lt y).mpr (by omega)
          omega
        exact hgap j' ⟨hlt_j, by omega⟩
  have hfy_eq : f y = f i' := by
    rcases hsy with ⟨_, hsy1⟩ | ⟨_, _⟩
    · rcases hsi' with ⟨_, hsi1⟩ | ⟨_, _⟩
      · have hlo1 := h.lo (y + 1)
        have hi'_le : f i' ≤ f y := by omega
        by_contra hne
        have hlt_i : f i' < f y := by omega
        have h2m_le : 2 * m ≤ f i' := by
          by_contra hlt2
          have := (h.odd_iff_lt i').mpr (by omega)
          omega
        have hfx_lt : f x < 2 * m := (h.odd_iff_lt x).mp hox
        exact hgap i' ⟨by omega, hlt_i⟩
      · omega
    · omega
  refine ⟨hox, hey, ?_, ?_⟩
  · rcases hsx with ⟨_, _⟩ | ⟨_, hsx1⟩
    · omega
    · rcases hsj' with ⟨_, _⟩ | ⟨_, hsj1⟩
      · omega
      · rw [hfx_eq] at hsx1
        omega
  · rcases hsy with ⟨_, hsy1⟩ | ⟨_, _⟩
    · rcases hsi' with ⟨_, hsi1⟩ | ⟨_, _⟩
      · omega
      · omega
    · omega

theorem adj_start (h : GenSpreadOrbit f S m M b c) {i j : ℕ} (hi : f i = m) (hj : f j = M) :
    f (j + 1) < f (i + 1) ∧ ∀ k, ¬ (f (j + 1) < f k ∧ f k < f (i + 1)) := by
  have hej : f j % 2 = 0 := by rw [hj]; exact h.max_even hj
  have hoi : f i % 2 = 1 := by rw [hi]; exact h.min_odd hi
  refine ⟨h.even_image_lt_odd_image hej hoi, ?_⟩
  intro k ⟨hk1, hk2⟩
  obtain ⟨k', hk'⟩ := h.pred k
  rcases h.step_cases j with ⟨_, hsj⟩ | ⟨_, _⟩
  · rcases h.step_cases i with ⟨_, _⟩ | ⟨_, hsi⟩
    · omega
    · rcases h.step_cases k' with ⟨_, hsk⟩ | ⟨_, hsk⟩
      · have := h.hi k'; omega
      · have := h.lo k'
        have hmul : b * m ≤ b * f k' := Nat.mul_le_mul_left b (by omega)
        rw [hi] at hsi
        linarith
  · omega

theorem adj_chain (h : GenSpreadOrbit f S m M b c) {i j : ℕ} (hi : f i = m) (hj : f j = M) :
    ∀ t : ℕ, (∀ s < t, f (j + 1 + s) % 2 = f (i + 1 + s) % 2) →
      f (j + 1 + t) < f (i + 1 + t) ∧ ∀ k, ¬ (f (j + 1 + t) < f k ∧ f k < f (i + 1 + t))
  | 0, _ => h.adj_start hi hj
  | t + 1, hpar => by
    obtain ⟨hlt, hgap⟩ := adj_chain h hi hj t (fun s hs => hpar s (by omega))
    exact h.adj_step hlt hgap (hpar t (by omega))

theorem exists_parity_split (h : GenSpreadOrbit f S m M b c) {i j : ℕ}
    (hi : f i = m) (hj : f j = M) :
    ∃ t, f (j + 1 + t) % 2 ≠ f (i + 1 + t) % 2 := by
  by_contra hne
  push Not at hne
  obtain ⟨hlt, -⟩ := h.adj_chain hi hj (S - 1) (fun s _ => hne s)
  have hS := h.S_pos
  have e : j + 1 + (S - 1) = j + S := by omega
  rw [e, h.per j, hj] at hlt
  have := h.hi (i + 1 + (S - 1))
  omega

end GenSpreadOrbit

/-! ## 3. Universal `(2, b, c)` Spread-`≤ b` Dichotomy & Non-Mersenne Floor -/

/-- **Universal `(2, b, c)` Spread-`≤ b` Divisibility Dichotomy:**
every positive periodic `T_{2,b,c}` orbit (`b ≥ 3` odd, `c ≥ 1` odd) confined to `[m, M]` with
`M ≤ b * m` admits a sub-period `(S', A')` (`2 ≤ S'`, `1 ≤ A' < S'`, `b ^ A' < 2 ^ S'`) and adjacent
orbit points `p < q` solving `(2^S' - b^A') * (q - p) = c * 2^(S' - 2)` and forcing
`(2^S' - b^A') ∣ c`. -/
theorem gen_two_b_c_spread_le_b_forces_den_dvd_shift
    {f : ℕ → ℕ} {S m M b c : ℕ} (h : GenSpreadOrbit f S m M b c)
    {i j : ℕ} (hi : f i = m) (hj : f j = M) :
    ∃ S' A' p q, 2 ≤ S' ∧ 1 ≤ A' ∧ A' < S' ∧ b ^ A' < 2 ^ S' ∧ p < q ∧
      2 * p = M ∧ 2 * q = b * m + c ∧
      (2 ^ S' - b ^ A') * (q - p) = c * 2 ^ (S' - 2) ∧
      (2 ^ S' - b ^ A') ∣ c := by
  classical
  have hex := h.exists_parity_split hi hj
  have hmin : ∀ s < Nat.find hex, f (j + 1 + s) % 2 = f (i + 1 + s) % 2 :=
    fun s hs => not_not.mp (Nat.find_min hex hs)
  have hsplit := Nat.find_spec hex
  set t := Nat.find hex
  obtain ⟨hlt, hgap⟩ := h.adj_chain hi hj t hmin
  obtain ⟨hpo, hqe, hpM, hqm⟩ := h.adj_mixed hi hj hlt hgap hsplit
  obtain ⟨hlt0, -⟩ := h.adj_start hi hj
  have hMe : M % 2 = 0 := h.max_even hj
  have hmo : m % 2 = 1 := h.min_odd hi
  have hswap := gen_swap_pair_den_dvd_shift h.b_odd h.c_odd h.c_pos hlt0
    (p := f (j + 1)) (q := f (i + 1)) (t := t)
    (genParityVec_congr t (fun s hs => by rw [h.iter_eq, h.iter_eq]; exact hmin s hs))
    (by rw [h.iter_eq]; exact hpo)
    (by rw [h.iter_eq, ← Nat.add_assoc, hpM]; exact hMe)
    (by rw [h.iter_eq]; exact hqe)
    (by rw [h.iter_eq, ← Nat.add_assoc, hqm]; exact hmo)
    (by
      have e : j + 1 + (t + 2) = j + 1 + t + 1 + 1 := by omega
      rw [h.iter_eq, e, h.step (j + 1 + t + 1), hpM, ← hj, ← h.step j])
    (by
      have e : i + 1 + (t + 2) = i + 1 + t + 1 + 1 := by omega
      rw [h.iter_eq, e, h.step (i + 1 + t + 1), hqm, ← hi, ← h.step i])
  rcases hswap with ⟨hlt_pow, hmul, hdvd⟩
  set a := shortcutOnes (genParityVec b c t (f (j + 1)))
  have ha_le : a ≤ t := by
    have hlen : (genParityVec b c t (f (j + 1))).length = t := genParityVec_length b c t (f (j + 1))
    calc a ≤ (genParityVec b c t (f (j + 1))).length := by
          have : ∀ l : List Bool, shortcutOnes l ≤ l.length := by
            intro l; induction l with
            | nil => simp [shortcutOnes]
            | cons x xs ih => cases x <;> simp [shortcutOnes] <;> omega
          exact this _
      _ = t := hlen
  have h2p : 2 * f (j + 1) = M := by
    rcases h.step_cases j with ⟨_, hsj⟩ | ⟨_, _⟩
    · rw [hj] at hsj; exact hsj
    · have := h.max_even hj; rw [hj] at *; omega
  have h2q : 2 * f (i + 1) = b * m + c := by
    rcases h.step_cases i with ⟨_, _⟩ | ⟨_, hsi⟩
    · have := h.min_odd hi; rw [hi] at *; omega
    · rw [hi] at hsi; exact hsi
  exact ⟨t + 2, a + 1, f (j + 1), f (i + 1), by omega, by omega, by omega, hlt_pow,
    hlt0, h2p, h2q, by simpa using hmul, hdvd⟩

/-- **Complete Characterization of `(2, b, 1)` Orbits with `x_max ≤ b * x_min`:**
for odd `b ≥ 3`, a positive periodic `T_{2,b,1}` trajectory with `M ≤ b * m` forces `b = 2^S' - 1`
(Mersenne), `m = 1`, and `M = 2^(S' - 1)` (the trivial Mersenne `1`-circuit `{1, ..., 2^(S'-1)}`).
Consequently, for **every** non-Mersenne odd `b ≥ 3`, **every** positive cycle satisfies
`x_max > b * x_min`. -/
theorem gen_two_b_one_nontrivial_spread_gt_b
    {f : ℕ → ℕ} {S m M b : ℕ} (h : GenSpreadOrbit f S m M b 1)
    {i j : ℕ} (hi : f i = m) (hj : f j = M) :
    ∃ S' ≥ 2, b = 2 ^ S' - 1 ∧ m = 1 ∧ M = 2 ^ (S' - 1) := by
  classical
  have hex := h.exists_parity_split hi hj
  have hmin : ∀ s < Nat.find hex, f (j + 1 + s) % 2 = f (i + 1 + s) % 2 :=
    fun s hs => not_not.mp (Nat.find_min hex hs)
  have hsplit := Nat.find_spec hex
  set t := Nat.find hex
  obtain ⟨hlt, hgap⟩ := h.adj_chain hi hj t hmin
  obtain ⟨hpo, hqe, hpM, hqm⟩ := h.adj_mixed hi hj hlt hgap hsplit
  obtain ⟨hlt0, -⟩ := h.adj_start hi hj
  have hMe : M % 2 = 0 := h.max_even hj
  have hmo : m % 2 = 1 := h.min_odd hi
  set p := f (j + 1)
  set q := f (i + 1)
  have hpc : iterGenShortcut b 1 (t + 2) p = p := by
    have e : j + 1 + (t + 2) = j + 1 + t + 1 + 1 := by omega
    rw [h.iter_eq, e, h.step (j + 1 + t + 1), hpM, ← hj, ← h.step j]
  have hqc : iterGenShortcut b 1 (t + 2) q = q := by
    have e : i + 1 + (t + 2) = i + 1 + t + 1 + 1 := by omega
    rw [h.iter_eq, e, h.step (i + 1 + t + 1), hqm, ← hi, ← h.step i]
  have hword : genParityVec b 1 t p = genParityVec b 1 t q :=
    genParityVec_congr t (fun s hs => by rw [h.iter_eq, h.iter_eq]; exact hmin s hs)
  have hp1 : iterGenShortcut b 1 t p % 2 = 1 := by rw [h.iter_eq]; exact hpo
  have hp2 : iterGenShortcut b 1 (t + 1) p % 2 = 0 := by
    rw [h.iter_eq, ← Nat.add_assoc, hpM]; exact hMe
  have hq1 : iterGenShortcut b 1 t q % 2 = 0 := by rw [h.iter_eq]; exact hqe
  have hq2 : iterGenShortcut b 1 (t + 1) q % 2 = 1 := by
    rw [h.iter_eq, ← Nat.add_assoc, hqm]; exact hmo
  have hswap := gen_swap_pair_den_dvd_shift h.b_odd (by decide : Odd 1) (by decide : 1 ≤ 1)
    hlt0 hword hp1 hp2 hq1 hq2 hpc hqc
  set a := shortcutOnes (genParityVec b 1 t p)
  rcases hswap with ⟨hlt_pow, hmul, hdvd1⟩
  have hdiff1 : 2 ^ (t + 2) - b ^ (a + 1) = 1 := Nat.dvd_one.mp hdvd1
  have hEq : 2 ^ (t + 2) = b ^ (a + 1) + 1 := by omega
  have hmers := (two_pow_sub_odd_pow_eq_one_iff h.b_odd h.b_ge3 (by omega : 1 ≤ a + 1)).mp hEq
  rcases hmers with ⟨ha_succ, hb_eq⟩
  have ha0 : a = 0 := by omega
  have hu_drift : genHornerDrift (2 : ℤ) (b : ℤ) (genParityVec b 1 t p) = 0 :=
    genHornerDrift_eq_zero_of_shortcutOnes_eq_zero (2 : ℤ) (b : ℤ) ha0
  have wp : genParityVec b 1 (t + 2) p = genParityVec b 1 t p ++ [true, false] := by
    rw [genParityVec_add_two]; simp [hp1, hp2]
  have Ep := genParityVec_shortcut_diophantine h.b_odd (by decide : Odd 1) (t + 2) p
  have d1 : genHornerDrift (2 : ℤ) (b : ℤ) [true, false] = 1 := by
    simp [genHornerDrift, shortcutOnes]
  rw [wp, hpc, shortcutOnes_append, genHornerDrift_append, genParityVec_length, hu_drift, d1] at Ep
  change (2 : ℤ) ^ (t + 2) * (p : ℤ) =
    (b : ℤ) ^ (a + 1) * (p : ℤ) + 1 * ((b : ℤ) ^ 1 * 0 + (2 : ℤ) ^ t * 1) at Ep
  have hp_eq : p = 2 ^ t := by
    have hZ : ((2 : ℤ) ^ (t + 2) - (b : ℤ) ^ (a + 1)) * (p : ℤ) = (2 : ℤ) ^ t := by linarith
    have hdiffZ : (2 : ℤ) ^ (t + 2) - (b : ℤ) ^ (a + 1) = 1 := by
      have : ((2 ^ (t + 2) - b ^ (a + 1) : ℕ) : ℤ) = 1 := by exact_mod_cast hdiff1
      rw [Nat.cast_sub hlt_pow.le] at this
      push_cast at this
      exact this
    rw [hdiffZ, one_mul] at hZ
    exact_mod_cast hZ
  have h2p : 2 * p = M := by
    have hMe' := h.max_even hj
    rcases h.step_cases j with ⟨_, hsj⟩ | ⟨_, _⟩
    · rw [hj] at hsj; exact hsj
    · rw [hj] at *; omega
  have hM_eq : M = 2 ^ (t + 1) := by
    rw [← h2p, hp_eq, pow_succ]
    ring
  have hqp : q - p = 2 ^ t := by
    rw [hdiff1, one_mul] at hmul
    simpa using hmul
  have hq_eq : q = 2 ^ (t + 1) := by
    rw [pow_succ]; omega
  have h2q : 2 * q = b * m + 1 := by
    have hmo' := h.min_odd hi
    rcases h.step_cases i with ⟨_, _⟩ | ⟨_, hsi⟩
    · rw [hi] at *; omega
    · rw [hi] at hsi; exact hsi
  have hm_eq : m = 1 := by
    have h1 : 2 ^ (t + 2) = b * m + 1 := by
      rw [show t + 2 = (t + 1) + 1 by ring, pow_succ, ← hq_eq]
      omega
    have h2 : b + 1 = 2 ^ (t + 2) := by
      rw [hb_eq]
      have hpow4 : 1 ≤ 2 ^ (t + 2) := Nat.one_le_pow (t + 2) 2 (by decide)
      omega
    have hbm : b * m = b * 1 := by omega
    have hbpos : 0 < b := by have := h.b_ge3; omega
    exact Nat.eq_of_mul_eq_mul_left hbpos hbm
  exact ⟨t + 2, by omega, hb_eq, hm_eq, by simpa using hM_eq⟩

/-- **Non-Mersenne Spread Floor:** for every non-Mersenne odd `b ≥ 3` (`∀ S' ≥ 2, b ≠ 2^S' - 1`),
every positive periodic `T_{2,b,1}` trajectory satisfies `b * m < M`. In particular, for `5x + 1`,
every cycle obeys `x_max > 5 * x_min`. -/
theorem non_mersenne_odd_spread_gt_b {b : ℕ} (hb_odd : Odd b) (hb3 : 3 ≤ b)
    (h_nonmers : ∀ S' ≥ 2, b ≠ 2 ^ S' - 1)
    {f : ℕ → ℕ} {S m M : ℕ} (hS : 1 ≤ S) (hm_pos : 1 ≤ m)
    (hstep : ∀ k, f (k + 1) = genShortcutStep b 1 (f k))
    (hper : ∀ k, f (k + S) = f k) (hlo : ∀ k, m ≤ f k) (hhi : ∀ k, f k ≤ M)
    (hi_min : ∃ i, f i = m) (hj_max : ∃ j, f j = M) : b * m < M := by
  by_contra hle
  obtain ⟨i, hi⟩ := hi_min
  obtain ⟨j, hj⟩ := hj_max
  have hsp : GenSpreadOrbit f S m M b 1 :=
    { step := hstep, per := hper, lo := hlo, hi := hhi, spread := by omega,
      m_pos := hm_pos, S_pos := hS, b_ge3 := hb3, b_odd := hb_odd,
      c_pos := by decide, c_odd := by decide }
  obtain ⟨S', hS', hb_eq, _⟩ := gen_two_b_one_nontrivial_spread_gt_b hsp hi hj
  exact h_nonmers S' hS' hb_eq

/-- Concrete specialization: every positive periodic trajectory of `5x + 1` obeys `5 * x_min < x_max`. -/
theorem five_x_plus_one_cycle_spread_gt_five
    {f : ℕ → ℕ} {S m M : ℕ} (hS : 1 ≤ S) (hm_pos : 1 ≤ m)
    (hstep : ∀ k, f (k + 1) = genShortcutStep 5 1 (f k))
    (hper : ∀ k, f (k + S) = f k) (hlo : ∀ k, m ≤ f k) (hhi : ∀ k, f k ≤ M)
    (hi_min : ∃ i, f i = m) (hj_max : ∃ j, f j = M) : 5 * m < M := by
  refine non_mersenne_odd_spread_gt_b (by decide) (by decide) ?_
    hS hm_pos hstep hper hlo hhi hi_min hj_max
  intro S' hS' h5
  rcases (by omega : S' = 2 ∨ S' = 3 ∨ 4 ≤ S') with rfl | rfl | h4
  · norm_num at h5
  · norm_num at h5
  · have : 16 ≤ 2 ^ S' := calc
      16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ S' := Nat.pow_le_pow_right (by decide) h4
    omega

private def orbit3xPlus5Nat (k : ℕ) : ℕ :=
  match k % 5 with
  | 0 => 23
  | 1 => 37
  | 2 => 58
  | 3 => 29
  | _ => 46

/-- **Sharpness Witness at `c = 5 > 1` (`3x + 5` Narrow-Spread Cycle `{23, 37, 58, 29, 46}`):**
under `3x + 5`, `(2^5 - 3^3) = 5 ∣ 5`, and the genuine period-`5` cycle `{23, 37, 58, 29, 46}`
satisfies `GenSpreadOrbit` with `58 < 3 * 23 = 69`. -/
theorem three_x_plus_five_spread_lt_three_witness :
    GenSpreadOrbit orbit3xPlus5Nat 5 23 58 3 5 ∧ 58 < 3 * 23 := by
  refine ⟨⟨?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩, by decide⟩
  · intro k
    have h5 : k % 5 < 5 := Nat.mod_lt k (by decide)
    have hadd : (k + 1) % 5 = (k % 5 + 1) % 5 := by omega
    rcases (by omega : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4) with
      h | h | h | h | h <;>
    · simp [orbit3xPlus5Nat, genShortcutStep, hadd, h]
  · intro k
    simp only [orbit3xPlus5Nat, show (k + 5) % 5 = k % 5 by omega]
  · intro k
    have h5 : k % 5 < 5 := Nat.mod_lt k (by decide)
    rcases (by omega : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4) with
      h | h | h | h | h <;> simp [orbit3xPlus5Nat, h]
  · intro k
    have h5 : k % 5 < 5 := Nat.mod_lt k (by decide)
    rcases (by omega : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4) with
      h | h | h | h | h <;> simp [orbit3xPlus5Nat, h]

/-! ## 4. Universal `(a, b, c)` Window Discrepancy–Spread Bound -/

private theorem genAffineStep_lower_block_bound {a b c : ℕ}
    (w : List Bool) (x : ℕ → ℕ)
    (hstep : ∀ k < w.length, IsGenAffineStep a b (c : ℤ) (wordAt w k) (x k : ℤ) (x (k + 1) : ℤ)) :
    b ^ shortcutOnes w * x 0 ≤ a ^ w.length * x w.length := by
  induction w generalizing x with
  | nil => simp [shortcutOnes]
  | cons bit tl ih =>
    have htl : ∀ k < tl.length,
        IsGenAffineStep a b (c : ℤ) (wordAt tl k) (x (k + 1) : ℤ) (x (k + 1 + 1) : ℤ) := by
      intro k hk
      simpa [wordAt] using hstep (k + 1) (by simp only [List.length_cons]; omega)
    have ih' := ih (fun k => x (k + 1)) htl
    have h0 := hstep 0 (by simp)
    cases bit
    · simp only [wordAt, IsGenAffineStep, Bool.false_eq_true, ↓reduceIte] at h0
      have hx0 : a * x 1 = x 0 := by exact_mod_cast h0
      simp only [List.length_cons, shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add]
      calc b ^ shortcutOnes tl * x 0
          = b ^ shortcutOnes tl * (a * x 1) := by rw [hx0]
        _ = a * (b ^ shortcutOnes tl * x 1) := by ring
        _ ≤ a * (a ^ tl.length * x (tl.length + 1)) := Nat.mul_le_mul_left a ih'
        _ = a ^ (tl.length + 1) * x (tl.length + 1) := by rw [pow_succ]; ring
    · simp only [wordAt, IsGenAffineStep, ↓reduceIte] at h0
      have hx0 : a * x 1 = b * x 0 + c := by exact_mod_cast h0
      simp only [List.length_cons, shortcutOnes, ↓reduceIte]
      calc b ^ (1 + shortcutOnes tl) * x 0
          = b ^ shortcutOnes tl * (b * x 0) := by rw [pow_add, pow_one]; ring
        _ ≤ b ^ shortcutOnes tl * (b * x 0 + c) := Nat.mul_le_mul_left _ (by omega)
        _ = b ^ shortcutOnes tl * (a * x 1) := by rw [hx0]
        _ = a * (b ^ shortcutOnes tl * x 1) := by ring
        _ ≤ a * (a ^ tl.length * x (tl.length + 1)) := Nat.mul_le_mul_left a ih'
        _ = a ^ (tl.length + 1) * x (tl.length + 1) := by rw [pow_succ]; ring

private theorem genAffineStep_upper_block_bound {a b c m : ℕ}
    (w : List Bool) (x : ℕ → ℕ) (hlo : ∀ k, m ≤ x k)
    (hstep : ∀ k < w.length, IsGenAffineStep a b (c : ℤ) (wordAt w k) (x k : ℤ) (x (k + 1) : ℤ)) :
    m ^ shortcutOnes w * (a ^ w.length * x w.length) ≤ (b * m + c) ^ shortcutOnes w * x 0 := by
  induction w generalizing x with
  | nil => simp [shortcutOnes]
  | cons bit tl ih =>
    have htl : ∀ k < tl.length,
        IsGenAffineStep a b (c : ℤ) (wordAt tl k) (x (k + 1) : ℤ) (x (k + 1 + 1) : ℤ) := by
      intro k hk
      simpa [wordAt] using hstep (k + 1) (by simp only [List.length_cons]; omega)
    have ih' := ih (fun k => x (k + 1)) (fun k => hlo (k + 1)) htl
    have h0 := hstep 0 (by simp)
    cases bit
    · simp only [wordAt, IsGenAffineStep, Bool.false_eq_true, ↓reduceIte] at h0
      have hx0 : a * x 1 = x 0 := by exact_mod_cast h0
      simp only [List.length_cons, shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add]
      calc m ^ shortcutOnes tl * (a ^ (tl.length + 1) * x (tl.length + 1))
          = a * (m ^ shortcutOnes tl * (a ^ tl.length * x (tl.length + 1))) := by
            rw [pow_succ]; ring
        _ ≤ a * ((b * m + c) ^ shortcutOnes tl * x 1) := Nat.mul_le_mul_left a ih'
        _ = (b * m + c) ^ shortcutOnes tl * (a * x 1) := by ring
        _ = (b * m + c) ^ shortcutOnes tl * x 0 := by rw [hx0]
    · simp only [wordAt, IsGenAffineStep, ↓reduceIte] at h0
      have hx0 : a * x 1 = b * x 0 + c := by exact_mod_cast h0
      have hm0 : m ≤ x 0 := hlo 0
      have hstep_m : m * (a * x 1) ≤ (b * m + c) * x 0 := by
        rw [hx0]
        calc m * (b * x 0 + c)
            = b * m * x 0 + c * m := by ring
          _ ≤ b * m * x 0 + c * x 0 := Nat.add_le_add_left (Nat.mul_le_mul_left c hm0) _
          _ = (b * m + c) * x 0 := by ring
      simp only [List.length_cons, shortcutOnes, ↓reduceIte, Nat.add_comm 1 (shortcutOnes tl)]
      calc m ^ (shortcutOnes tl + 1) * (a ^ (tl.length + 1) * x (tl.length + 1))
          = m * (a * (m ^ shortcutOnes tl * (a ^ tl.length * x (tl.length + 1)))) := by
            rw [pow_succ, pow_succ]; ring
        _ ≤ m * (a * ((b * m + c) ^ shortcutOnes tl * x 1)) :=
            Nat.mul_le_mul_left m (Nat.mul_le_mul_left a ih')
        _ = (b * m + c) ^ shortcutOnes tl * (m * (a * x 1)) := by ring
        _ ≤ (b * m + c) ^ shortcutOnes tl * ((b * m + c) * x 0) :=
            Nat.mul_le_mul_left _ hstep_m
        _ = (b * m + c) ^ (shortcutOnes tl + 1) * x 0 := by rw [pow_succ]; ring

private theorem wordAt_eq_getElem {l : List Bool} {k : ℕ} (hk : k < l.length) :
    wordAt l k = l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    cases k with
    | zero => rfl
    | succ k => simp [wordAt, ih (by simp at hk; omega)]

/-- **Universal Pure-Integer `(a, b, c)` Window Discrepancy–Spread Bound:**
across any two length-`L` windows starting at offsets `i₁, i₂` along a `w.length`-periodic
`IsGenAffineStep a b c` trajectory bounded in `[m, M]` (`1 ≤ m`, `1 ≤ a`, `1 ≤ b`, `0 ≤ c`),
`b ^ m₁ * m ^ (m₂ + 2) ≤ M ^ 2 * (b * m + c) ^ m₂`,
where `m₁, m₂` are the active-step (`true`) counts in the two windows. -/
theorem gen_abc_window_discrepancy_spread_bound
    {a b c m M : ℕ} (ha : 1 ≤ a) (_hb : 1 ≤ b) (_hm : 1 ≤ m)
    (w : List Bool) (_hw_len : 1 ≤ w.length) (x : ℕ → ℕ)
    (hlo : ∀ k, m ≤ x k) (hhi : ∀ k, x k ≤ M)
    (hstep : ∀ k, IsGenAffineStep a b (c : ℤ) (wordAt w (k % w.length)) (x k : ℤ) (x (k + 1) : ℤ))
    (L i₁ i₂ : ℕ) :
    let w₁ := List.ofFn (fun k : Fin L => wordAt w ((k.1 + i₁) % w.length))
    let w₂ := List.ofFn (fun k : Fin L => wordAt w ((k.1 + i₂) % w.length))
    b ^ shortcutOnes w₁ * m ^ (shortcutOnes w₂ + 2) ≤
      M ^ 2 * (b * m + c) ^ shortcutOnes w₂ := by
  intro w₁ w₂
  have hw₁_len : w₁.length = L := List.length_ofFn
  have hw₂_len : w₂.length = L := List.length_ofFn
  have hstep1 : ∀ k < w₁.length,
      IsGenAffineStep a b (c : ℤ) (wordAt w₁ k) (x (i₁ + k) : ℤ) (x (i₁ + (k + 1)) : ℤ) := by
    intro k hk
    have hidx : k < L := by rw [← hw₁_len]; exact hk
    have hget : wordAt w₁ k = wordAt w ((k + i₁) % w.length) := by
      rw [wordAt_eq_getElem hk]
      simp [w₁]
    rw [hget, show (k + i₁) = (i₁ + k) by ring, show i₁ + (k + 1) = i₁ + k + 1 by ring]
    exact hstep (i₁ + k)
  have hstep2 : ∀ k < w₂.length,
      IsGenAffineStep a b (c : ℤ) (wordAt w₂ k) (x (i₂ + k) : ℤ) (x (i₂ + (k + 1)) : ℤ) := by
    intro k hk
    have hidx : k < L := by rw [← hw₂_len]; exact hk
    have hget : wordAt w₂ k = wordAt w ((k + i₂) % w.length) := by
      rw [wordAt_eq_getElem hk]
      simp [w₂]
    rw [hget, show (k + i₂) = (i₂ + k) by ring, show i₂ + (k + 1) = i₂ + k + 1 by ring]
    exact hstep (i₂ + k)
  have hL1 : b ^ shortcutOnes w₁ * m ≤ a ^ L * M := by
    have h0 := genAffineStep_lower_block_bound w₁ (fun k => x (i₁ + k)) hstep1
    rw [hw₁_len] at h0
    have hm1 : b ^ shortcutOnes w₁ * m ≤ b ^ shortcutOnes w₁ * x (i₁ + 0) :=
      Nat.mul_le_mul_left _ (hlo (i₁ + 0))
    have hM1 : a ^ L * x (i₁ + L) ≤ a ^ L * M := Nat.mul_le_mul_left _ (hhi (i₁ + L))
    exact le_trans (le_trans hm1 h0) hM1
  have hL2 : m ^ (shortcutOnes w₂ + 1) * a ^ L ≤ (b * m + c) ^ shortcutOnes w₂ * M := by
    have h0 := genAffineStep_upper_block_bound w₂ (fun k => x (i₂ + k))
      (fun k => hlo (i₂ + k)) hstep2
    rw [hw₂_len] at h0
    have hm2 : m ^ shortcutOnes w₂ * (a ^ L * m) ≤ m ^ shortcutOnes w₂ * (a ^ L * x (i₂ + L)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hlo (i₂ + L)))
    have hM2 : (b * m + c) ^ shortcutOnes w₂ * x (i₂ + 0) ≤
        (b * m + c) ^ shortcutOnes w₂ * M :=
      Nat.mul_le_mul_left _ (hhi (i₂ + 0))
    have hmul := le_trans (le_trans hm2 h0) hM2
    calc m ^ (shortcutOnes w₂ + 1) * a ^ L
        = m ^ shortcutOnes w₂ * (a ^ L * m) := by rw [pow_succ]; ring
      _ ≤ (b * m + c) ^ shortcutOnes w₂ * M := hmul
  have haL_pos : 0 < a ^ L := pow_pos ha L
  have hcomb : a ^ L * (b ^ shortcutOnes w₁ * m ^ (shortcutOnes w₂ + 2)) ≤
      a ^ L * (M ^ 2 * (b * m + c) ^ shortcutOnes w₂) := by
    calc a ^ L * (b ^ shortcutOnes w₁ * m ^ (shortcutOnes w₂ + 2))
        = (b ^ shortcutOnes w₁ * m) * (m ^ (shortcutOnes w₂ + 1) * a ^ L) := by
            rw [show shortcutOnes w₂ + 2 = (shortcutOnes w₂ + 1) + 1 by ring, pow_succ]
            ring
      _ ≤ (a ^ L * M) * ((b * m + c) ^ shortcutOnes w₂ * M) :=
            Nat.mul_le_mul hL1 hL2
      _ = a ^ L * (M ^ 2 * (b * m + c) ^ shortcutOnes w₂) := by ring
  exact Nat.le_of_mul_le_mul_left hcomb haL_pos

end CollatzAnalytic.GenSpreadAndDiscrepancy

#print axioms CollatzAnalytic.GenSpreadAndDiscrepancy.gen_two_b_c_spread_le_b_forces_den_dvd_shift
#print axioms CollatzAnalytic.GenSpreadAndDiscrepancy.gen_two_b_one_nontrivial_spread_gt_b
#print axioms CollatzAnalytic.GenSpreadAndDiscrepancy.five_x_plus_one_cycle_spread_gt_five
#print axioms CollatzAnalytic.GenSpreadAndDiscrepancy.three_x_plus_five_spread_lt_three_witness
#print axioms CollatzAnalytic.GenSpreadAndDiscrepancy.gen_abc_window_discrepancy_spread_bound
