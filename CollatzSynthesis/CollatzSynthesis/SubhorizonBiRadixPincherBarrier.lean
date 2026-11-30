/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.BiRadixWindowPincher
import CollatzAnalytic.BooleanStepanovCycleClamp
import CollatzLean.SieveFloor28

/-!
# Full-Horizon Bi-Radix CRT Closure & Barrier B-55 (Subhorizon Bi-Radix Pincher)

Clean-room formalization paired with `simulations/discovery/m_infinity_biradix_brox_lab.py`
showing the exact dual threshold of bi-radix `(2^L, 3^M)` local window pinchers:

- **Side A (Positive Full-Horizon Bi-Radix Closure):**
  1. `wordC_add_two_pow_le_two_pow_mul_three_pow`: every Boolean parity word `w` of length `S`
     satisfies `wordC S w + 2^S ≤ 2^S * 3^(onesTotal S w)`.
  2. `biradix_full_crt_iff_integer_cycle`: at full horizon `(L, M) = (S, A)` with `3^A < 2^S`,
     simultaneous head/tail bi-radix agreement below `2^S * 3^A` holds if and only if `x₀` is a
     genuine integer `(S, A)` cycle vertex (`(2^S - 3^A) * x₀ = wordC S w`), because the product
     `2^S * 3^A` exceeds `max(|D * u - wordC|, 1)` and coprimality `gcd(2^S, 3^A) = 1` forces
     exact divisibility.
  3. `biradix_cycle_min_full_crt_of_ge_897`: for `S ≥ 897` (`cycle_min_lt_two_pow_sub_ones_of_ge_897`)
     and `2^(S - A) ≤ 3^A`, any genuine cycle minimum automatically satisfies the full-horizon
     bi-radix CRT system.
  4. `polynomial_spread_all_shift_window_iff`: packages the all-shift cyclic window equivalence
     (`all_shift_local_window_iff_integer_cycle`) into polynomial-spread cycle detection.

- **Side B (`Barrier B-55` — Universal Subhorizon Single-Vertex Bi-Radix Pincher Failure):**
  `subhorizon_single_vertex_biradix_pincher_barrier` proves unconditionally (`∀ L M u`) that for
  EVERY head precision `L`, EVERY tail precision `M`, and EVERY odd `u > 2^28` with `3 ∤ u` and
  `u < min (2^L) (3^M)`, there exists a spliced parity word `w` of length `S ≥ L + 2 + T` with
  `3^A < 2^S` and `D = 2^S - 3^A > 2^28` whose forward head `localWindowVal L w = u` AND
  backward `3`-adic tail `tailWindowVal3 M T (shift_{S-T} w) = u` BOTH pin to `u`, yet
  `D ∤ wordC S w` (`ℤ[1/6]` ghost!). Explicitly witnessed above `2^28 > 2^27` at `u = 2^28 + 1`,
  `L = 30`, `M = 19` (`exists_ghost_above_two_pow_28_fooling_single_pincher`).
-/

namespace CollatzSynthesis.SubhorizonBiRadixPincherBarrier

open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BiRadixWindowPincher
open CollatzAnalytic.BooleanStepanovCycleClamp
open CollatzAnalytic.NoChristoffelCycles

/-! ## 1. Elementary Congruence & Concatenation Laws for `onesTotal` / `wordC` -/

lemma onesTotal_le (K : ℕ) (w : ℕ → Bool) : onesTotal K w ≤ K := by
  induction K with
  | zero => simp [onesTotal]
  | succ t ih =>
    rw [onesTotal_succ]
    cases w t
    · simp; omega
    · simp; omega

lemma onesTotal_congr {K : ℕ} {w1 w2 : ℕ → Bool} (h : ∀ k < K, w1 k = w2 k) :
    onesTotal K w1 = onesTotal K w2 := by
  induction K with
  | zero => rfl
  | succ t ih =>
    rw [onesTotal_succ, onesTotal_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      h t (Nat.lt_succ_self t)]

lemma wordC_congr {K : ℕ} {w1 w2 : ℕ → Bool} (h : ∀ k < K, w1 k = w2 k) :
    wordC K w1 = wordC K w2 := by
  induction K with
  | zero => rfl
  | succ t ih =>
    rw [wordC_succ, wordC_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      h t (Nat.lt_succ_self t)]

lemma localWindowVal_congr {K : ℕ} {w1 w2 : ℕ → Bool} (h : ∀ k < K, w1 k = w2 k) :
    localWindowVal K w1 = localWindowVal K w2 := by
  have hs := localWindowVal_spec K w1
  refine (localWindowVal_unique K w2 (localWindowVal K w1) hs.1 ?_).symm
  rw [← onesTotal_congr h, ← wordC_congr h]
  exact hs.2

lemma tailWindowVal3_congr {M T : ℕ} {s1 s2 : ℕ → Bool} (h : ∀ k < T, s1 k = s2 k) :
    tailWindowVal3 M T s1 = tailWindowVal3 M T s2 := by
  have hs := tailWindowVal3_spec M T s1
  refine (tailWindowVal3_unique M T s2 (tailWindowVal3 M T s1) hs.1 ?_).symm
  rw [← wordC_congr h]
  exact hs.2

lemma onesTotal_add (P Q : ℕ) (w : ℕ → Bool) :
    onesTotal (P + Q) w = onesTotal P w + onesTotal Q (fun j => w (P + j)) := by
  induction Q with
  | zero => simp [onesTotal]
  | succ t ih =>
    rw [Nat.add_succ, onesTotal_succ, ih, onesTotal_succ t (fun j => w (P + j))]
    cases w (P + t)
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    · simp only [↓reduceIte]; omega

lemma wordC_add (P Q : ℕ) (w : ℕ → Bool) :
    wordC (P + Q) w =
      3 ^ onesTotal Q (fun j => w (P + j)) * wordC P w + 2 ^ P * wordC Q (fun j => w (P + j)) := by
  induction Q with
  | zero => simp [onesTotal, wordC]
  | succ t ih =>
    rw [Nat.add_succ, wordC_succ, ih, onesTotal_succ t (fun j => w (P + j)),
      wordC_succ t (fun j => w (P + j))]
    cases w (P + t)
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    · simp only [↓reduceIte]; rw [pow_succ, Nat.add_comm P t]; ring

/-! ## 2. Side A: Full-Horizon Bi-Radix CRT Equivalence & Cycle-Minimum Hook -/

/-- Exact archimedean upper bound on the Horner inhomogeneity `wordC S w`:
`wordC S w + 2^S ≤ 2^S * 3^(onesTotal S w)` for every word `w` and length `S`. -/
theorem wordC_add_two_pow_le_two_pow_mul_three_pow (S : ℕ) (w : ℕ → Bool) :
    wordC S w + 2 ^ S ≤ 2 ^ S * 3 ^ onesTotal S w := by
  induction S with
  | zero => simp [wordC, onesTotal]
  | succ t ih =>
    rw [wordC_succ, onesTotal_succ]
    have h3pos : 1 ≤ 3 ^ onesTotal t w := Nat.one_le_pow _ 3 (by decide)
    have h2pos : 1 ≤ 2 ^ t := Nat.one_le_pow _ 2 (by decide)
    cases w t
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [pow_succ]
      nlinarith
    · simp only [↓reduceIte]
      have hpow3 : 3 ^ (onesTotal t w + 1) = 3 * 3 ^ onesTotal t w := by rw [pow_succ]; ring
      have hpow2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
      rw [hpow3, hpow2]
      nlinarith

private lemma two_mul_shortcutStep_even {x : ℕ} (hx : x % 2 = 0) :
    2 * CollatzLean.shortcutStep x = x := by
  simp only [CollatzLean.shortcutStep, hx, ↓reduceIte]
  omega

private lemma two_mul_shortcutStep_odd {x : ℕ} (hx : x % 2 = 1) :
    2 * CollatzLean.shortcutStep x = 3 * x + 1 := by
  have hne : x % 2 ≠ 0 := by omega
  simp only [CollatzLean.shortcutStep, ite_eq_right (fun h => absurd h hne)]
  omega

/-- **Full-Horizon Bi-Radix CRT Integrality Equivalence (Side A):**
when `(L, M) = (S, A)` with `1 ≤ S`, `3^A < 2^S`, and `x₀ < min (2^S) (3^A)`, agreement of the
forward `2`-adic head pincher `localWindowVal S w` and the backward `3`-adic tail pincher
`tailWindowVal3 A S w` at a value `u` satisfying `u * (2^S - 3^A) < 2^S * 3^A` holds if and
only if `u` is a genuine integer `(S, A)` Collatz block/cycle vertex. -/
theorem biradix_full_crt_iff_integer_cycle {S : ℕ} (w : ℕ → Bool) (hS : 1 ≤ S)
    (hpos : 3 ^ onesTotal S w < 2 ^ S) :
    (∃ u : ℕ, localWindowVal S w = u ∧ tailWindowVal3 (onesTotal S w) S w = u ∧
        u * (2 ^ S - 3 ^ onesTotal S w) < 2 ^ S * 3 ^ onesTotal S w) ↔
      (∃ x0 : ℕ, x0 < 2 ^ S ∧ x0 < 3 ^ onesTotal S w ∧
        (2 ^ S - 3 ^ onesTotal S w) * x0 = wordC S w ∧
        ∀ k < S, IsCollatzStep (w k) (CollatzLean.iterShortcut k x0)
          (CollatzLean.iterShortcut (k + 1) x0)) := by
  set A := onesTotal S w
  set D := 2 ^ S - 3 ^ A
  set C := wordC S w
  have h2ge2 : 2 ≤ 2 ^ S := by
    calc (2 : ℕ) = 2 ^ 1 := by decide
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS
  have hC_lt : C < 2 ^ S * 3 ^ A := by
    have hbd : C + 2 ^ S ≤ 2 ^ S * 3 ^ A := wordC_add_two_pow_le_two_pow_mul_three_pow S w
    omega
  constructor
  · rintro ⟨u, hu2, hu3, huD⟩
    have hs2 := localWindowVal_spec S w
    rw [hu2] at hs2
    have hs3 := tailWindowVal3_spec A S w
    rw [hu3] at hs3
    have hD_int : (D : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ A :=
      Int.ofNat_sub hpos.le
    have hdvd2 : ((2 : ℤ) ^ S) ∣ ((D : ℤ) * (u : ℤ) - (C : ℤ)) := by
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hs2.2
      refine ⟨(u : ℤ) - (q : ℤ), ?_⟩
      have hqZ : (3 : ℤ) ^ A * (u : ℤ) + (C : ℤ) = (2 : ℤ) ^ S * (q : ℤ) := by exact_mod_cast hq
      rw [hD_int]
      linarith
    have hdvd3 : ((3 : ℤ) ^ A) ∣ ((D : ℤ) * (u : ℤ) - (C : ℤ)) := by
      have hsub_mod : ((2 : ℤ) ^ S * (u : ℤ) - (C : ℤ)) % (3 : ℤ) ^ A = 0 := by
        have hs3Z : ((2 : ℤ) ^ S * (u : ℤ)) % (3 : ℤ) ^ A = (C : ℤ) % (3 : ℤ) ^ A := by
          exact_mod_cast hs3.2
        rw [Int.sub_emod, hs3Z, sub_self, Int.zero_emod]
      have hdvd_diff : ((3 : ℤ) ^ A) ∣ ((2 : ℤ) ^ S * (u : ℤ) - (C : ℤ)) :=
        Int.dvd_of_emod_eq_zero hsub_mod
      have hEq : (D : ℤ) * (u : ℤ) - (C : ℤ) =
          ((2 : ℤ) ^ S * (u : ℤ) - (C : ℤ)) - (3 : ℤ) ^ A * (u : ℤ) := by
        rw [hD_int]; ring
      rw [hEq]
      exact dvd_sub hdvd_diff ⟨(u : ℤ), by ring⟩
    have hcop : IsCoprime ((2 : ℤ) ^ S) ((3 : ℤ) ^ A) :=
      (by decide : IsCoprime (2 : ℤ) 3).pow
    obtain ⟨m, hm⟩ := hcop.mul_dvd hdvd2 hdvd3
    have hm0 : m = 0 := by
      have hM_pos : (0 : ℤ) < (2 : ℤ) ^ S * (3 : ℤ) ^ A := by positivity
      have h_lo : -((2 : ℤ) ^ S * (3 : ℤ) ^ A) < (D : ℤ) * (u : ℤ) - (C : ℤ) := by
        have : (0 : ℤ) ≤ (D : ℤ) * (u : ℤ) := by positivity
        have hCZ : (C : ℤ) < (2 : ℤ) ^ S * (3 : ℤ) ^ A := by exact_mod_cast hC_lt
        linarith
      have h_hi : (D : ℤ) * (u : ℤ) - (C : ℤ) < (2 : ℤ) ^ S * (3 : ℤ) ^ A := by
        have huDZ : (D : ℤ) * (u : ℤ) < (2 : ℤ) ^ S * (3 : ℤ) ^ A := by
          rw [mul_comm]
          exact_mod_cast huD
        have hC0 : (0 : ℤ) ≤ (C : ℤ) := Int.natCast_nonneg C
        linarith
      rcases (by omega : m ≤ -1 ∨ m = 0 ∨ 1 ≤ m) with hm_neg | rfl | hm_pos
      · exfalso; nlinarith
      · rfl
      · exfalso; nlinarith
    have hDuC_Z : (D : ℤ) * (u : ℤ) = (C : ℤ) := by
      rw [hm0, mul_zero] at hm
      linarith
    have hDuC : D * u = C := Int.ofNat.inj hDuC_Z
    refine ⟨u, hs2.1, hs3.1, hDuC, ?_⟩
    have hpar := localWindow_iterShortcut_parity S w u hs2.2
    intro k hk
    have hpk := hpar k hk
    have hnext : CollatzLean.iterShortcut (k + 1) u =
        CollatzLean.shortcutStep (CollatzLean.iterShortcut k u) := by
      rw [CollatzLean.iterShortcut_add]; rfl
    rw [hnext]
    cases hwk : w k
    · rw [hwk] at hpk
      have hev0 : CollatzLean.iterShortcut k u % 2 = 0 := by simpa using hpk
      exact ⟨Nat.even_iff.mpr hev0, two_mul_shortcutStep_even hev0⟩
    · rw [hwk] at hpk
      have hodd1 : CollatzLean.iterShortcut k u % 2 = 1 := by simpa using hpk
      exact ⟨Nat.odd_iff.mpr hodd1, two_mul_shortcutStep_odd hodd1⟩
  · rintro ⟨x0, hx2, hx3, hDx, _hstep⟩
    have hsum : 3 ^ A * x0 + C = 2 ^ S * x0 := by
      have : D * x0 + 3 ^ A * x0 = 2 ^ S * x0 := by
        dsimp [D]
        rw [← Nat.add_mul, Nat.sub_add_cancel hpos.le]
      omega
    have hmod2 : (3 ^ A * x0 + C) % 2 ^ S = 0 := by
      rw [hsum, Nat.mul_mod_right]
    have hmod3 : (2 ^ S * x0) % 3 ^ A = C % 3 ^ A := by
      rw [← hsum, Nat.mul_add_mod]
    refine ⟨x0, localWindowVal_unique S w x0 hx2 hmod2, tailWindowVal3_unique A S w x0 hx3 hmod3, ?_⟩
    rw [Nat.mul_comm, hDx]
    exact hC_lt

/-- Any cycle minimum of length `S ≥ 897` satisfying `2^(S - A) ≤ 3^A` automatically satisfies
the full-horizon `(S, A)` bi-radix CRT system. -/
theorem biradix_cycle_min_full_crt_of_ge_897 {S : ℕ} (hS : 897 ≤ S)
    (w : ℕ → Bool) (x : ℕ → ℕ) (x_min : ℕ)
    (hx_per : ∀ k, x (k + S) = x k) (hmin : ∀ k, x_min ≤ x k) (hmin_pos : 1 ≤ x_min)
    (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (hratio : 3 ^ onesTotal S w < 2 ^ S) (hx_eq0 : x 0 = x_min)
    (hrad3 : 2 ^ (S - onesTotal S w) ≤ 3 ^ onesTotal S w) :
    localWindowVal S w = x_min ∧ tailWindowVal3 (onesTotal S w) S w = x_min ∧
      x_min * (2 ^ S - 3 ^ onesTotal S w) = wordC S w := by
  have hx_lt_sub : x_min < 2 ^ (S - onesTotal S w) :=
    cycle_min_lt_two_pow_sub_ones_of_ge_897 hS w x x_min hx_per hmin hmin_pos hstep hratio
  have hsub_le_S : 2 ^ (S - onesTotal S w) ≤ 2 ^ S :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le S _)
  have hx2 : x_min < 2 ^ S := lt_of_lt_of_le hx_lt_sub hsub_le_S
  have hx3 : x_min < 3 ^ onesTotal S w := lt_of_lt_of_le hx_lt_sub hrad3
  have hblk := collatz_block_eq_wordC S w x (fun k _ => hstep k)
  rw [show x S = x 0 from by simpa using hx_per 0, hx_eq0] at hblk
  have hDx : (2 ^ S - 3 ^ onesTotal S w) * x_min = wordC S w := by
    rw [Nat.sub_mul]
    omega
  have hmod2 : (3 ^ onesTotal S w * x_min + wordC S w) % 2 ^ S = 0 := by
    rw [← hblk, Nat.mul_mod_right]
  have hmod3 : (2 ^ S * x_min) % 3 ^ onesTotal S w = wordC S w % 3 ^ onesTotal S w := by
    rw [hblk, Nat.mul_add_mod]
  refine ⟨localWindowVal_unique S w x_min hx2 hmod2,
    tailWindowVal3_unique (onesTotal S w) S w x_min hx3 hmod3, ?_⟩
  rw [Nat.mul_comm]
  exact hDx

/-- Packaged all-shift local `(B + 2)`-bit window equivalence for polynomial spread bounds
`x < 2^B` along any periodic word `w` (`w (k + S) = w k`). -/
theorem polynomial_spread_all_shift_window_iff (S : ℕ) (w : ℕ → Bool)
    (hw_per : ∀ k, w (k + S) = w k) (B : ℕ) :
    (∃ x : ℕ → ℕ, (∀ k, x (k + S) = x k) ∧
      (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) ∧ (∀ k, x k < 2 ^ B)) ↔
      (∀ r, localWindowVal (B + 2) (fun k => w (r + k)) < 2 ^ B) :=
  all_shift_local_window_iff_integer_cycle S w hw_per B

/-! ## 3. Side B (Barrier B-55): Universal Subhorizon Bi-Radix Pincher Ghost Construction -/

/-- Exact backward `3`-adic exponent `e ∈ {1, 2, 3, 4}` for `y` coprime to `6`, preserving
`x % 2 = 1` and `x % 3 ≠ 0` under `(2^e * y - 1) / 3`. Matches `invSyrExp` in
`simulations/discovery/m_infinity_biradix_brox_lab.py`. -/
def invSyrExp (y : ℕ) : ℕ :=
  match y % 9 with
  | 1 => 2
  | 2 => 1
  | 4 => 2
  | 5 => 3
  | 7 => 4
  | 8 => 1
  | _ => 0

/-- Exact backward odd predecessor `(2^(invSyrExp y) * y - 1) / 3`. -/
def invSyrPred (y : ℕ) : ℕ :=
  (2 ^ invSyrExp y * y - 1) / 3

lemma invSyrPred_spec (y : ℕ) (hy_odd : y % 2 = 1) (hy3 : y % 3 ≠ 0) (_hy1 : 1 ≤ y) :
    1 ≤ invSyrExp y ∧ invSyrExp y ≤ 4 ∧
      1 ≤ invSyrPred y ∧ invSyrPred y % 2 = 1 ∧ invSyrPred y % 3 ≠ 0 ∧
      3 * invSyrPred y + 1 = 2 ^ invSyrExp y * y := by
  have h9 : y % 9 < 9 := Nat.mod_lt y (by decide)
  interval_cases hmod : y % 9 <;> dsimp [invSyrExp, invSyrPred] <;> simp only [hmod]
  · omega
  · have : 2 ^ 2 = 4 := by decide
    omega
  · have : 2 ^ 1 = 2 := by decide
    omega
  · omega
  · have : 2 ^ 2 = 4 := by decide
    omega
  · have : 2 ^ 3 = 8 := by decide
    omega
  · omega
  · have : 2 ^ 4 = 16 := by decide
    omega
  · have : 2 ^ 1 = 2 := by decide
    omega

/-- Append one Syracuse odd step (`true`) followed by `e - 1` halving steps (`false`) onto the end
of a length-`T0` parity prefix `s0`. -/
def appendSyrBlock (T0 : ℕ) (s0 : ℕ → Bool) (k : ℕ) : Bool :=
  if k < T0 then s0 k else if k = T0 then true else false

private lemma shortcutStep_two_pow_mul (m y : ℕ) (hm : 1 ≤ m) :
    CollatzLean.shortcutStep (2 ^ m * y) = 2 ^ (m - 1) * y := by
  conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ', Nat.mul_assoc]
  have hev : (2 * (2 ^ (m - 1) * y)) % 2 = 0 := Nat.mul_mod_right 2 _
  simp only [CollatzLean.shortcutStep, hev, ↓reduceIte]
  exact Nat.mul_div_cancel_left _ (by decide)

private lemma onesTotal_single_syr (e : ℕ) (he : 1 ≤ e) :
    onesTotal e (fun j => decide (j = 0)) = 1 := by
  obtain ⟨e', he'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  rw [he']
  clear he he' e
  induction e' with
  | zero => simp [onesTotal]
  | succ t ih =>
    rw [onesTotal_succ, ih]
    have hf : decide (t.succ = 0) = false := decide_eq_false (Nat.succ_ne_zero t)
    simp only [hf, Bool.false_eq_true, ↓reduceIte, add_zero]

/-- Recursive backward `M`-step Syracuse tail builder from odd `u` with `3 ∤ u`:
returns `(x0, T, suf)` such that running `T` shortcut steps forward from `x0` follows `suf`,
accumulates `M` odd steps, and lands at `u`. -/
def buildTail (M u : ℕ) : ℕ × ℕ × (ℕ → Bool) :=
  match M with
  | 0 => (u, 0, fun _ => false)
  | m + 1 =>
    let x1 := invSyrPred u
    let e1 := invSyrExp u
    let recRes := buildTail m x1
    (recRes.1, recRes.2.1 + e1, appendSyrBlock recRes.2.1 recRes.2.2)

lemma buildTail_spec (M u : ℕ) (hu_odd : u % 2 = 1) (hu3 : u % 3 ≠ 0) (hu1 : 1 ≤ u) :
    let res := buildTail M u
    1 ≤ res.1 ∧ M ≤ res.2.1 ∧ res.2.1 ≤ 4 * M ∧
      onesTotal res.2.1 res.2.2 = M ∧
      CollatzLean.iterShortcut res.2.1 res.1 = u ∧
      (∀ k < res.2.1, IsCollatzStep (res.2.2 k)
        (CollatzLean.iterShortcut k res.1) (CollatzLean.iterShortcut (k + 1) res.1)) := by
  induction M generalizing u with
  | zero =>
    dsimp [buildTail]
    refine ⟨hu1, le_refl 0, le_refl 0, by simp [onesTotal], rfl, fun k hk => by omega⟩
  | succ m ih =>
    obtain ⟨he1, he4, hx1_pos, hx1_odd, hx1_3, h3x1⟩ := invSyrPred_spec u hu_odd hu3 hu1
    have ihu := ih (invSyrPred u) hx1_odd hx1_3 hx1_pos
    dsimp only at ihu
    rcases ihu with ⟨hx0_pos, hm_lo, hm_hi, hones_m, hiter_m, hstep_m⟩
    set x0 := (buildTail m (invSyrPred u)).1
    set T0 := (buildTail m (invSyrPred u)).2.1
    set s0 := (buildTail m (invSyrPred u)).2.2
    set e1 := invSyrExp u
    set s1 := appendSyrBlock T0 s0
    change 1 ≤ x0 ∧ m + 1 ≤ T0 + e1 ∧ T0 + e1 ≤ 4 * (m + 1) ∧
      onesTotal (T0 + e1) s1 = m + 1 ∧
      CollatzLean.iterShortcut (T0 + e1) x0 = u ∧
      ∀ k < T0 + e1, IsCollatzStep (s1 k)
        (CollatzLean.iterShortcut k x0) (CollatzLean.iterShortcut (k + 1) x0)
    have hones1 : onesTotal (T0 + e1) s1 = m + 1 := by
      rw [onesTotal_add]
      have hpfx : onesTotal T0 s1 = onesTotal T0 s0 :=
        onesTotal_congr (fun k hk => by simp [s1, appendSyrBlock, hk])
      have hsfx : onesTotal e1 (fun j => s1 (T0 + j)) = onesTotal e1 (fun j => decide (j = 0)) :=
        onesTotal_congr (fun j hj => by
          dsimp [s1, appendSyrBlock]
          split_ifs with h1 h2
          · omega
          · simp [show j = 0 by omega]
          · simp [show j ≠ 0 by omega])
      rw [hpfx, hones_m, hsfx, onesTotal_single_syr e1 he1]
    have hpow_iter : ∀ j ≤ e1, 1 ≤ j →
        CollatzLean.iterShortcut (T0 + j) x0 = 2 ^ (e1 - j) * u := by
      intro j hj1 hj0
      induction j with
      | zero => omega
      | succ t iht =>
        cases t with
        | zero =>
          rw [show T0 + (0 + 1) = T0 + 1 by omega, CollatzLean.iterShortcut_add T0 1 x0]
          change CollatzLean.shortcutStep (CollatzLean.iterShortcut T0 x0) = 2 ^ (e1 - 1) * u
          rw [hiter_m]
          have hne : invSyrPred u % 2 ≠ 0 := by omega
          simp only [CollatzLean.shortcutStep, ite_eq_right (fun h => absurd h hne)]
          have h2eq : 2 ^ e1 = 2 * 2 ^ (e1 - 1) := by
            conv_lhs => rw [show e1 = (e1 - 1) + 1 by omega, pow_succ']
          rw [h3x1, h2eq, Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
        | succ t' =>
          have ht1 : 1 ≤ t' + 1 := by omega
          have iht' := iht (by omega) ht1
          rw [show T0 + (t' + 1 + 1) = (T0 + (t' + 1)) + 1 by omega,
            CollatzLean.iterShortcut_add (T0 + (t' + 1)) 1 x0]
          change CollatzLean.shortcutStep (CollatzLean.iterShortcut (T0 + (t' + 1)) x0) =
            2 ^ (e1 - (t' + 1 + 1)) * u
          rw [iht', shortcutStep_two_pow_mul (e1 - (t' + 1)) u (by omega)]
          rw [show e1 - (t' + 1) - 1 = e1 - (t' + 1 + 1) by omega]
    have hiter_u : CollatzLean.iterShortcut (T0 + e1) x0 = u := by
      rw [hpow_iter e1 (le_refl e1) he1, Nat.sub_self, pow_zero, Nat.one_mul]
    have hsteps : ∀ k < T0 + e1, IsCollatzStep (s1 k)
        (CollatzLean.iterShortcut k x0) (CollatzLean.iterShortcut (k + 1) x0) := by
      intro k hk
      by_cases hkT : k < T0
      · have hs1k : s1 k = s0 k := by simp [s1, appendSyrBlock, hkT]
        rw [hs1k]
        exact hstep_m k hkT
      · by_cases hkeq : k = T0
        · subst hkeq
          have hs1k : s1 T0 = true := by simp [s1, appendSyrBlock]
          rw [hs1k]
          simp only [IsCollatzStep]
          have h1 := hpow_iter 1 he1 (le_refl 1)
          rw [hiter_m, h1]
          refine ⟨Nat.odd_iff.mpr hx1_odd, ?_⟩
          have h2eq : 2 * 2 ^ (e1 - 1) = 2 ^ e1 := by
            conv_rhs => rw [show e1 = (e1 - 1) + 1 by omega, pow_succ']
          calc 2 * (2 ^ (e1 - 1) * u) = (2 * 2 ^ (e1 - 1)) * u := by ring
            _ = 2 ^ e1 * u := by rw [h2eq]
            _ = 3 * invSyrPred u + 1 := h3x1.symm
        · set j := k - T0
          have hj1 : 1 ≤ j := by omega
          have hj_lt : j < e1 := by omega
          have hk_eq : k = T0 + j := by omega
          rw [hk_eq]
          have hs1k : s1 (T0 + j) = false := by
            simp only [s1, appendSyrBlock]
            split_ifs <;> first | rfl | omega
          rw [hs1k]
          simp only [IsCollatzStep]
          have hjk := hpow_iter j (le_of_lt hj_lt) hj1
          have hjk1 := hpow_iter (j + 1) hj_lt (by omega)
          rw [show T0 + j + 1 = T0 + (j + 1) by omega, hjk, hjk1]
          have hexp : e1 - j = (e1 - (j + 1)) + 1 := by omega
          rw [hexp, pow_succ', Nat.mul_assoc]
          exact ⟨Nat.even_iff.mpr (Nat.mul_mod_right 2 _), by ring⟩
    exact ⟨hx0_pos, by omega, by omega, hones1, hiter_u, hsteps⟩

/-- Forward head word of `u`: parity sequence of `iterShortcut k u`. -/
def fwdHeadWord (u k : ℕ) : Bool :=
  decide (CollatzLean.iterShortcut k u % 2 = 1)

private lemma fwdHeadWord_isCollatzStep (u k : ℕ) :
    IsCollatzStep (fwdHeadWord u k)
      (CollatzLean.iterShortcut k u) (CollatzLean.iterShortcut (k + 1) u) := by
  have hnext : CollatzLean.iterShortcut (k + 1) u =
      CollatzLean.shortcutStep (CollatzLean.iterShortcut k u) := by
    rw [CollatzLean.iterShortcut_add]; rfl
  rw [hnext]
  simp only [IsCollatzStep, fwdHeadWord]
  by_cases hodd : CollatzLean.iterShortcut k u % 2 = 1
  · simp only [hodd, decide_true, ↓reduceIte]
    exact ⟨Nat.odd_iff.mpr hodd, two_mul_shortcutStep_odd hodd⟩
  · have hev : CollatzLean.iterShortcut k u % 2 = 0 := by omega
    simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨Nat.even_iff.mpr hev, two_mul_shortcutStep_even hev⟩

/-- Spliced bi-radix pincher ghost word parameterized by swap bit `b` at `[L, L + 1]`:
- `[0, L)`: forward trajectory parity bits from `u` (`localWindowVal L w = u`)
- `[L, L + 2)`: swap pair `(b, !b)` (`[true, false]` vs `[false, true]`)
- `[L + 2, L + 2 + Z)`: zero padding (`Z` halving steps)
- `[L + 2 + Z, L + 2 + Z + T)`: backward `3`-adic tail `suf` landing at `u`. -/
def spliceGhostWord (L Z : ℕ) (u : ℕ) (suf : ℕ → Bool) (b : Bool) (k : ℕ) : Bool :=
  if k < L then fwdHeadWord u k
  else if k = L then b
  else if k = L + 1 then !b
  else if k < L + 2 + Z then false
  else suf (k - (L + 2 + Z))

private lemma onesTotal_zeros (N : ℕ) : onesTotal N (fun _ => false) = 0 := by
  induction N with
  | zero => simp [onesTotal]
  | succ t ih => simp [onesTotal_succ, ih]

private lemma wordC_zeros (N : ℕ) : wordC N (fun _ => false) = 0 := by
  induction N with
  | zero => simp [wordC]
  | succ t ih => simp [wordC_succ, ih]

private lemma spliceGhostWord_onesTotal (L Z T : ℕ) (u : ℕ) (suf : ℕ → Bool) (b : Bool) :
    onesTotal (L + 2 + Z + T) (spliceGhostWord L Z u suf b) =
      onesTotal L (fwdHeadWord u) + 1 + onesTotal T suf := by
  rw [show L + 2 + Z + T = L + (2 + (Z + T)) by omega, onesTotal_add]
  have hpfx : onesTotal L (spliceGhostWord L Z u suf b) = onesTotal L (fwdHeadWord u) :=
    onesTotal_congr (fun k hk => by simp [spliceGhostWord, hk])
  rw [hpfx]
  have hmid_add : onesTotal (2 + (Z + T)) (fun j => spliceGhostWord L Z u suf b (L + j)) =
      onesTotal 2 (fun j => spliceGhostWord L Z u suf b (L + j)) +
        onesTotal (Z + T) (fun j => spliceGhostWord L Z u suf b (L + 2 + j)) := by
    rw [onesTotal_add 2 (Z + T)]
    refine congrArg₂ (· + ·) rfl (onesTotal_congr (fun j _ => by rw [Nat.add_assoc]))
  rw [hmid_add]
  have hmid2 : onesTotal 2 (fun j => spliceGhostWord L Z u suf b (L + j)) = 1 := by
    rw [onesTotal_succ, onesTotal_succ]
    have h0 : spliceGhostWord L Z u suf b (L + 0) = b := by
      rw [Nat.add_zero]; simp [spliceGhostWord]
    have h1 : spliceGhostWord L Z u suf b (L + 1) = !b := by
      simp [spliceGhostWord, show ¬ (L + 1 < L) by omega]
    have hz0 : onesTotal 0 (fun j => spliceGhostWord L Z u suf b (L + j)) = 0 := rfl
    rw [hz0, h0, h1]
    cases b <;> rfl
  have hzt : onesTotal (Z + T) (fun j => spliceGhostWord L Z u suf b (L + 2 + j)) =
      onesTotal T suf := by
    rw [onesTotal_add Z T]
    have hz : onesTotal Z (fun j => spliceGhostWord L Z u suf b (L + 2 + j)) = 0 :=
      (onesTotal_congr (w2 := fun _ => false) (fun j hj => by
        dsimp only [spliceGhostWord]
        split_ifs <;> first | rfl | omega)).trans (onesTotal_zeros Z)
    have ht : onesTotal T (fun j => spliceGhostWord L Z u suf b (L + 2 + (Z + j))) =
        onesTotal T suf :=
      onesTotal_congr (fun j _ => by
        dsimp only [spliceGhostWord]
        split_ifs <;> try omega
        simp [show L + 2 + (Z + j) - (L + 2 + Z) = j by omega])
    rw [hz, ht, Nat.zero_add]
  rw [hmid2, hzt]
  omega

private lemma spliceGhostWord_wordC_diff (L Z T : ℕ) (u : ℕ) (suf : ℕ → Bool) :
    wordC (L + 2 + Z + T) (spliceGhostWord L Z u suf false) =
      wordC (L + 2 + Z + T) (spliceGhostWord L Z u suf true) + 2 ^ L * 3 ^ onesTotal T suf := by
  set S := L + 2 + Z + T
  have splitC (b : Bool) :
      wordC S (spliceGhostWord L Z u suf b) =
        3 ^ (1 + onesTotal T suf) * wordC L (fwdHeadWord u) +
          2 ^ L * (3 ^ onesTotal T suf *
            wordC 2 (fun j => spliceGhostWord L Z u suf b (L + j)) +
            2 ^ 2 * wordC (Z + T) (fun j => spliceGhostWord L Z u suf b (L + 2 + j))) := by
    have hS : S = L + (2 + (Z + T)) := by dsimp [S]; omega
    rw [hS, wordC_add L (2 + (Z + T))]
    have hpfx : wordC L (spliceGhostWord L Z u suf b) = wordC L (fwdHeadWord u) :=
      wordC_congr (fun k hk => by simp [spliceGhostWord, hk])
    have hones_post : onesTotal (2 + (Z + T)) (fun j => spliceGhostWord L Z u suf b (L + j)) =
        1 + onesTotal T suf := by
      have h0 : onesTotal (L + 2 + Z + T) (spliceGhostWord L Z u suf b) =
          onesTotal L (fwdHeadWord u) + 1 + onesTotal T suf :=
        spliceGhostWord_onesTotal L Z T u suf b
      rw [show L + 2 + Z + T = L + (2 + (Z + T)) by omega,
        onesTotal_add L (2 + (Z + T))] at h0
      have hp : onesTotal L (spliceGhostWord L Z u suf b) = onesTotal L (fwdHeadWord u) :=
        onesTotal_congr (fun k hk => by simp [spliceGhostWord, hk])
      rw [hp] at h0
      omega
    have hC_post : wordC (2 + (Z + T)) (fun j => spliceGhostWord L Z u suf b (L + j)) =
        3 ^ onesTotal T suf * wordC 2 (fun j => spliceGhostWord L Z u suf b (L + j)) +
          2 ^ 2 * wordC (Z + T) (fun j => spliceGhostWord L Z u suf b (L + 2 + j)) := by
      rw [wordC_add 2 (Z + T)]
      have hones_zt :
          onesTotal (Z + T) (fun j => spliceGhostWord L Z u suf b (L + (2 + j))) =
            onesTotal T suf := by
        rw [onesTotal_add Z T]
        have hz : onesTotal Z (fun j => spliceGhostWord L Z u suf b (L + (2 + j))) = 0 :=
          (onesTotal_congr (w2 := fun _ => false) (fun j hj => by
            dsimp only [spliceGhostWord]
            split_ifs <;> first | rfl | omega)).trans (onesTotal_zeros Z)
        have ht : onesTotal T (fun j => spliceGhostWord L Z u suf b (L + (2 + (Z + j)))) =
            onesTotal T suf :=
          onesTotal_congr (fun j _ => by
            dsimp only [spliceGhostWord]
            split_ifs <;> try omega
            simp [show L + (2 + (Z + j)) - (L + 2 + Z) = j by omega])
        rw [hz, ht, Nat.zero_add]
      have hc_zt :
          wordC (Z + T) (fun j => spliceGhostWord L Z u suf b (L + (2 + j))) =
            wordC (Z + T) (fun j => spliceGhostWord L Z u suf b (L + 2 + j)) :=
        wordC_congr (fun j _ => by rw [Nat.add_assoc])
      rw [hones_zt, hc_zt]
    rw [hpfx, hones_post, hC_post]
  have hzt_eq :
      wordC (Z + T) (fun j => spliceGhostWord L Z u suf false (L + 2 + j)) =
        wordC (Z + T) (fun j => spliceGhostWord L Z u suf true (L + 2 + j)) :=
    wordC_congr (fun j _ => by
      dsimp only [spliceGhostWord]
      split_ifs <;> first | rfl | omega)
  have hc2_t : wordC 2 (fun j => spliceGhostWord L Z u suf true (L + j)) = 1 := by
    rw [wordC_succ, wordC_succ]
    have h0 : spliceGhostWord L Z u suf true (L + 0) = true := by
      rw [Nat.add_zero]; simp [spliceGhostWord]
    have h1 : spliceGhostWord L Z u suf true (L + 1) = false := by
      simp [spliceGhostWord, show ¬ (L + 1 < L) by omega]
    have hc0 : wordC 0 (fun j => spliceGhostWord L Z u suf true (L + j)) = 0 := by simp [wordC]
    rw [hc0, h0, h1]; decide
  have hc2_f : wordC 2 (fun j => spliceGhostWord L Z u suf false (L + j)) = 2 := by
    rw [wordC_succ, wordC_succ]
    have h0 : spliceGhostWord L Z u suf false (L + 0) = false := by
      rw [Nat.add_zero]; simp [spliceGhostWord]
    have h1 : spliceGhostWord L Z u suf false (L + 1) = true := by
      simp [spliceGhostWord, show ¬ (L + 1 < L) by omega]
    have hc0 : wordC 0 (fun j => spliceGhostWord L Z u suf false (L + j)) = 0 := by simp [wordC]
    rw [hc0, h0, h1]; decide
  rw [splitC false, splitC true, hc2_f, hc2_t, hzt_eq]
  ring

/-- **Barrier B-55 (Universal Subhorizon Single-Vertex Bi-Radix Pincher Failure):**
for EVERY head precision `L`, EVERY tail precision `M`, and EVERY odd `u > 2^28` with `3 ∤ u` and
`u < min (2^L) (3^M)`, there exists a spliced parity word `w` of horizon `S ≥ L + 2 + T` with
`3^A < 2^S`, `D = 2^S - 3^A > 2^28`, matching BOTH `localWindowVal L w = u` AND
`tailWindowVal3 M T (shift_{S - T} w) = u`, yet failing global integrality `D ∤ wordC S w`! -/
theorem subhorizon_single_vertex_biradix_pincher_barrier
    (L M u : ℕ) (hu_gt : 2 ^ 28 < u) (hu_odd : u % 2 = 1) (hu_mod3 : u % 3 ≠ 0)
    (huL : u < 2 ^ L) (huM : u < 3 ^ M) :
    ∃ (S T : ℕ) (w : ℕ → Bool),
      L + 2 + T ≤ S ∧
      3 ^ onesTotal S w < 2 ^ S ∧
      2 ^ 28 < 2 ^ S - 3 ^ onesTotal S w ∧
      localWindowVal L w = u ∧
      tailWindowVal3 M T (fun j => w (S - T + j)) = u ∧
      ¬ ((2 ^ S - 3 ^ onesTotal S w) ∣ wordC S w) := by
  have hu1 : 1 ≤ u := by omega
  obtain ⟨hx0_pos, _hMT, _hT4M, hones_suf, hiter_suf, hstep_suf⟩ :=
    buildTail_spec M u hu_odd hu_mod3 hu1
  set x0 := (buildTail M u).1
  set T := (buildTail M u).2.1
  set suf := (buildTail M u).2.2
  set Z := 2 * (L + 1 + M) + 30
  set S := L + 2 + Z + T
  set w1 := spliceGhostWord L Z u suf true
  set w2 := spliceGhostWord L Z u suf false
  have hA_eq (b : Bool) : onesTotal S (spliceGhostWord L Z u suf b) =
      onesTotal L (fwdHeadWord u) + 1 + M := by
    have h := spliceGhostWord_onesTotal L Z T u suf b
    rw [hones_suf] at h
    exact h
  set A := onesTotal L (fwdHeadWord u) + 1 + M
  have hA_le : A ≤ L + 1 + M := by
    have hL := onesTotal_le L (fwdHeadWord u)
    omega
  have h3A_bd : 3 ^ A * 4 ≤ 2 ^ S := by
    have h34 : 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by decide) A
    have h42 : 4 ^ A = 2 ^ (2 * A) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_mul]
    have hexp : 2 * A + 2 ≤ S := by
      dsimp [S, Z]
      omega
    calc 3 ^ A * 4 ≤ 2 ^ (2 * A) * 2 ^ 2 := by
          rw [← h42]
          exact Nat.mul_le_mul_right 4 h34
      _ = 2 ^ (2 * A + 2) := by rw [← Nat.pow_add]
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hexp
  have hdiff_bd : 2 ^ L * 3 ^ M * 4 ≤ 2 ^ S := by
    have h34 : 3 ^ M ≤ 4 ^ M := Nat.pow_le_pow_left (by decide) M
    have h42 : 4 ^ M = 2 ^ (2 * M) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_mul]
    have hexp : L + 2 * M + 2 ≤ S := by
      dsimp [S, Z]
      omega
    calc 2 ^ L * 3 ^ M * 4 ≤ 2 ^ L * 2 ^ (2 * M) * 2 ^ 2 := by
          rw [← h42]
          have := Nat.mul_le_mul_left (2 ^ L) h34
          exact Nat.mul_le_mul_right 4 this
      _ = 2 ^ (L + 2 * M + 2) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hexp
  have h3A_large : 3 ^ A * 2 ^ 30 ≤ 2 ^ S := by
    have h34 : 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by decide) A
    have h42 : 4 ^ A = 2 ^ (2 * A) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_mul]
    have hexp : 2 * A + 30 ≤ S := by
      dsimp [S, Z]
      omega
    calc 3 ^ A * 2 ^ 30 ≤ 2 ^ (2 * A) * 2 ^ 30 := by
          rw [← h42]
          exact Nat.mul_le_mul_right (2 ^ 30) h34
      _ = 2 ^ (2 * A + 30) := by rw [← Nat.pow_add]
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hexp
  have h3A_pos : 1 ≤ 3 ^ A := Nat.one_le_pow A 3 (by decide)
  have h3A_lt : 3 ^ A < 2 ^ S := by
    have h230 : 2 ≤ 2 ^ 30 := by decide
    nlinarith
  have hD_gt_28 : 2 ^ 28 < 2 ^ S - 3 ^ A := by
    have h230 : 2 ^ 30 = 1073741824 := by decide
    have h228 : 2 ^ 28 = 268435456 := by decide
    omega
  have hdelta_pos : 0 < 2 ^ L * 3 ^ M := Nat.mul_pos (pow_pos (by decide) L) (pow_pos (by decide) M)
  have hdelta_lt_D : 2 ^ L * 3 ^ M < 2 ^ S - 3 ^ A := by
    omega
  have hhead_u (b : Bool) : localWindowVal L (spliceGhostWord L Z u suf b) = u := by
    have hcongr : localWindowVal L (spliceGhostWord L Z u suf b) = localWindowVal L (fwdHeadWord u) :=
      localWindowVal_congr (fun k hk => by simp [spliceGhostWord, hk])
    rw [hcongr]
    have hblk := collatz_block_eq_wordC L (fwdHeadWord u) (fun k => CollatzLean.iterShortcut k u)
      (fun k _ => fwdHeadWord_isCollatzStep u k)
    have hmod2 : (3 ^ onesTotal L (fwdHeadWord u) * u + wordC L (fwdHeadWord u)) % 2 ^ L = 0 := by
      change (3 ^ onesTotal L (fwdHeadWord u) * CollatzLean.iterShortcut 0 u +
        wordC L (fwdHeadWord u)) % 2 ^ L = 0
      rw [← hblk, Nat.mul_mod_right]
    exact localWindowVal_unique L (fwdHeadWord u) u huL hmod2
  have htail_u (b : Bool) :
      tailWindowVal3 M T (fun j => spliceGhostWord L Z u suf b (S - T + j)) = u := by
    have hsuf_eq : (fun j => spliceGhostWord L Z u suf b (S - T + j)) = suf := by
      funext j
      have hST : S - T = L + 2 + Z := by dsimp [S]; omega
      rw [hST]
      simp only [spliceGhostWord]
      split_ifs with h1 h2 h3 h4
      · omega
      · omega
      · omega
      · omega
      · simp [show L + 2 + Z + j - (L + 2 + Z) = j by omega]
    rw [hsuf_eq]
    have hblk := collatz_block_eq_wordC T suf (fun k => CollatzLean.iterShortcut k x0) hstep_suf
    change 2 ^ T * CollatzLean.iterShortcut T x0 =
      3 ^ onesTotal T suf * CollatzLean.iterShortcut 0 x0 + wordC T suf at hblk
    rw [hiter_suf, hones_suf] at hblk
    have hmod3 : (2 ^ T * u) % 3 ^ M = wordC T suf % 3 ^ M := by
      rw [hblk, Nat.mul_add_mod]
    exact tailWindowVal3_unique M T suf u huM hmod3
  have hdiffC : wordC S w2 = wordC S w1 + 2 ^ L * 3 ^ M := by
    have h := spliceGhostWord_wordC_diff L Z T u suf
    rw [hones_suf] at h
    exact h
  by_cases hdvd1 : (2 ^ S - 3 ^ A) ∣ wordC S w1
  · have hnot2 : ¬ ((2 ^ S - 3 ^ A) ∣ wordC S w2) := by
      intro hdvd2
      have hdvd_delta : (2 ^ S - 3 ^ A) ∣ 2 ^ L * 3 ^ M := by
        rw [show 2 ^ L * 3 ^ M = wordC S w2 - wordC S w1 by omega]
        exact Nat.dvd_sub hdvd2 hdvd1
      have hle := Nat.le_of_dvd hdelta_pos hdvd_delta
      omega
    refine ⟨S, T, w2, by dsimp [S]; omega, ?_, ?_, hhead_u false, htail_u false, ?_⟩
    · rw [hA_eq false]; exact h3A_lt
    · rw [hA_eq false]; exact hD_gt_28
    · rw [hA_eq false]; exact hnot2
  · refine ⟨S, T, w1, by dsimp [S]; omega, ?_, ?_, hhead_u true, htail_u true, ?_⟩
    · rw [hA_eq true]; exact h3A_lt
    · rw [hA_eq true]; exact hD_gt_28
    · rw [hA_eq true]; exact hdvd1

/-- Explicit non-vacuity witness above `2^28 > 2^27`: at `u = 2^28 + 1 = 268435457`, `L = 30`,
`M = 19`, `subhorizon_single_vertex_biradix_pincher_barrier` fires cleanly against all hypotheses. -/
theorem exists_ghost_above_two_pow_28_fooling_single_pincher :
    2 ^ 27 < 2 ^ 28 ∧
    ∃ (S T : ℕ) (w : ℕ → Bool),
      30 + 2 + T ≤ S ∧
      3 ^ onesTotal S w < 2 ^ S ∧
      2 ^ 28 < 2 ^ S - 3 ^ onesTotal S w ∧
      localWindowVal 30 w = 2 ^ 28 + 1 ∧
      tailWindowVal3 19 T (fun j => w (S - T + j)) = 2 ^ 28 + 1 ∧
      ¬ ((2 ^ S - 3 ^ onesTotal S w) ∣ wordC S w) := by
  refine ⟨by decide, subhorizon_single_vertex_biradix_pincher_barrier 30 19 (2 ^ 28 + 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end CollatzSynthesis.SubhorizonBiRadixPincherBarrier
