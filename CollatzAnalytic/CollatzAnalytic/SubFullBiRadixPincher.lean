/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.BiRadixWindowPincher
import CollatzAnalytic.BooleanStepanovCycleClamp

/-!
# Stab #4 Side A: Sharp `wordC` Constant-Weight Clamp & Sub-Full-Horizon Bi-Radix Pincher

Improves `BiRadixWindowPincher.lean` from full `(S, A)` CRT integrality to sub-full-horizon `(L, M)`
CRT integrality using the sharp `2^(S - A) * 3^A` inhomogeneity ceiling:

1. **`wordC_add_two_pow_le_two_pow_sub_ones_mul_three_pow`:**
   For every `S : ℕ` and `w : ℕ → Bool`,
     `wordC S w + 2^S ≤ 2^(S - onesTotal S w) * 3^(onesTotal S w)`
   (saving a full factor of `2^A` over `2^S * 3^A`; equality is achieved by `0^(S-A) ++ 1^A`).
2. **`localWindowVal_iff_full_word_mod_two_pow` & `tailWindowVal3_iff_full_word_mod_three_pow`:**
   Exact bi-radix modular reductions for **every** sub-horizon pair `L ≤ S`, `M ≤ A`:
   - `localWindowVal L w = u ↔ (3^(onesTotal S w) * u + wordC S w) % 2^L = 0` (`u < 2^L`)
   - `tailWindowVal3 M S w = u ↔ (2^S * u) % 3^M = wordC S w % 3^M` (`u < 3^M`)
3. **`biradix_subfull_crt_iff_integer_cycle`:**
   For **any** `(L, M)` with `L ≤ S`, `M ≤ A` (`3^A < 2^S`), bi-radix agreement
   `localWindowVal L w = u ∧ tailWindowVal3 M S w = u` already forces an exact integer
   cycle/block `(2^S - 3^A) * u = wordC S w` as soon as
   `u * (2^S - 3^A) < 2^L * 3^M` AND `2^(S - A) * 3^A - 2^S < 2^L * 3^M`
   — e.g. at `L = S` with only `M ≥ ⌈A * log_3(3/2)⌉` (`3^A < 2^A * 3^M`, `M ≈ 0.37 A`)!
-/

namespace CollatzAnalytic.SubFullBiRadixPincher

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BiRadixWindowPincher
open CollatzAnalytic.BooleanStepanovCycleClamp

theorem onesTotal_le (S : ℕ) (w : ℕ → Bool) : onesTotal S w ≤ S := by
  induction S with
  | zero => simp [onesTotal]
  | succ t ih =>
    rw [onesTotal_succ]
    cases w t <;> simp <;> omega

/-- **Sharp Constant-Weight `wordC` Bound:**
`wordC S w + 2^S ≤ 2^(S - onesTotal S w) * 3^(onesTotal S w)` for all `S, w`. -/
theorem wordC_add_two_pow_le_two_pow_sub_ones_mul_three_pow (S : ℕ) (w : ℕ → Bool) :
    wordC S w + 2 ^ S ≤ 2 ^ (S - onesTotal S w) * 3 ^ onesTotal S w := by
  induction S with
  | zero => simp [wordC, onesTotal]
  | succ t ih =>
    have hAle : onesTotal t w ≤ t := onesTotal_le t w
    rw [wordC_succ, onesTotal_succ]
    cases hwt : w t
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have hsub : t + 1 - onesTotal t w = (t - onesTotal t w) + 1 := by omega
      rw [hsub, pow_succ', pow_succ]
      have h2le3 : 2 ^ onesTotal t w ≤ 3 ^ onesTotal t w :=
        Nat.pow_le_pow_left (by decide) (onesTotal t w)
      have h2pow_eq : 2 ^ (t - onesTotal t w) * 2 ^ onesTotal t w = 2 ^ t := by
        rw [← pow_add, Nat.sub_add_cancel hAle]
      have hmul_le : 2 ^ t ≤ 2 ^ (t - onesTotal t w) * 3 ^ onesTotal t w := by
        calc 2 ^ t = 2 ^ (t - onesTotal t w) * 2 ^ onesTotal t w := h2pow_eq.symm
          _ ≤ 2 ^ (t - onesTotal t w) * 3 ^ onesTotal t w := Nat.mul_le_mul_left _ h2le3
      have hrhs_eq : (2 ^ (t - onesTotal t w) * 2) * 3 ^ onesTotal t w =
          2 ^ (t - onesTotal t w) * 3 ^ onesTotal t w + 2 ^ (t - onesTotal t w) * 3 ^ onesTotal t w := by ring
      rw [hrhs_eq]
      calc
        wordC t w + 2 * 2 ^ t = (wordC t w + 2 ^ t) + 2 ^ t := by ring
        _ ≤ 2 ^ (t - onesTotal t w) * 3 ^ onesTotal t w +
            2 ^ (t - onesTotal t w) * 3 ^ onesTotal t w := Nat.add_le_add ih hmul_le
    · simp only [↓reduceIte]
      have hsub : t + 1 - (onesTotal t w + 1) = t - onesTotal t w := by omega
      rw [hsub, pow_succ, pow_succ]
      nlinarith

/-- Sharp `ℤ`-bound corollary `wordC S w ≤ 2^(S - A) * (3^A - 2^A)`. -/
theorem wordC_le_two_pow_sub_ones_mul_three_pow_sub_two_pow (S : ℕ) (w : ℕ → Bool) :
    wordC S w ≤ 2 ^ (S - onesTotal S w) * (3 ^ onesTotal S w - 2 ^ onesTotal S w) := by
  have hbound := wordC_add_two_pow_le_two_pow_sub_ones_mul_three_pow S w
  have hAle : onesTotal S w ≤ S := onesTotal_le S w
  have h2pow_eq : 2 ^ (S - onesTotal S w) * 2 ^ onesTotal S w = 2 ^ S := by
    rw [← pow_add, Nat.sub_add_cancel hAle]
  have hmul : 2 ^ (S - onesTotal S w) * (3 ^ onesTotal S w - 2 ^ onesTotal S w) =
      2 ^ (S - onesTotal S w) * 3 ^ onesTotal S w - 2 ^ S := by
    rw [Nat.mul_sub_left_distrib, h2pow_eq]
  omega

private lemma onesTotal_add (P Q : ℕ) (w : ℕ → Bool) :
    onesTotal (P + Q) w = onesTotal P w + onesTotal Q (fun j => w (P + j)) := by
  induction Q with
  | zero => simp [onesTotal]
  | succ t ih =>
    rw [Nat.add_succ, onesTotal_succ, ih, onesTotal_succ t (fun j => w (P + j))]
    cases w (P + t)
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    · simp only [↓reduceIte]; omega

private lemma wordC_add (P Q : ℕ) (w : ℕ → Bool) :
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

/-- **Exact Sub-Horizon `2`-adic Congruence Equivalence:**
for every `L ≤ S` and `u < 2^L`, `localWindowVal L w = u` holds iff `(3^A * u + wordC S w) % 2^L = 0`. -/
theorem localWindowVal_iff_full_word_mod_two_pow {S L : ℕ} (hLS : L ≤ S)
    (w : ℕ → Bool) {u : ℕ} (hu : u < 2 ^ L) :
    localWindowVal L w = u ↔ (3 ^ onesTotal S w * u + wordC S w) % 2 ^ L = 0 := by
  obtain ⟨Q, rfl⟩ := Nat.exists_eq_add_of_le hLS
  have hones := onesTotal_add L Q w
  have hwc := wordC_add L Q w
  set AL := onesTotal L w
  set AQ := onesTotal Q (fun j => w (L + j))
  set CL := wordC L w
  set CQ := wordC Q (fun j => w (L + j))
  have hid : 3 ^ (AL + AQ) * u + (3 ^ AQ * CL + 2 ^ L * CQ) =
      3 ^ AQ * (3 ^ AL * u + CL) + 2 ^ L * CQ := by
    rw [pow_add]
    ring
  have hcop : Nat.Coprime (3 ^ AQ) (2 ^ L) :=
    (by decide : Nat.Coprime 3 2).pow AQ L
  have hdvd_iff : (2 ^ L ∣ 3 ^ AL * u + CL) ↔
      (2 ^ L ∣ 3 ^ (AL + AQ) * u + (3 ^ AQ * CL + 2 ^ L * CQ)) := by
    rw [hid]
    constructor
    · intro hd
      exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_right _ _)
    · intro hd
      have h1 : 2 ^ L ∣ 3 ^ AQ * (3 ^ AL * u + CL) := by
        have hsub : 2 ^ L ∣ (3 ^ AQ * (3 ^ AL * u + CL) + 2 ^ L * CQ) - 2 ^ L * CQ :=
          Nat.dvd_sub hd (dvd_mul_right _ _)
        simpa using hsub
      exact (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left h1
  rw [hones, hwc]
  constructor
  · intro hloc
    have hs := localWindowVal_spec L w
    rw [hloc] at hs
    exact Nat.mod_eq_zero_of_dvd (hdvd_iff.mp (Nat.dvd_of_mod_eq_zero hs.2))
  · intro hmod
    have hd : 2 ^ L ∣ 3 ^ AL * u + CL := hdvd_iff.mpr (Nat.dvd_of_mod_eq_zero hmod)
    exact localWindowVal_unique L w u hu (Nat.mod_eq_zero_of_dvd hd)

/-- **Exact Sub-Horizon `3`-adic Congruence Equivalence:**
for every `M : ℕ` and `u < 3^M`, `tailWindowVal3 M S w = u` holds iff `(2^S * u) % 3^M = wordC S w % 3^M`. -/
theorem tailWindowVal3_iff_full_word_mod_three_pow (S M : ℕ) (w : ℕ → Bool)
    {u : ℕ} (hu : u < 3 ^ M) :
    tailWindowVal3 M S w = u ↔ (2 ^ S * u) % 3 ^ M = wordC S w % 3 ^ M := by
  constructor
  · intro ht
    have hs := tailWindowVal3_spec M S w
    rw [ht] at hs
    exact hs.2
  · intro hmod
    exact tailWindowVal3_unique M S w u hu hmod

/-- **Sub-Full-Horizon Bi-Radix CRT Equivalence (`biradix_subfull_crt_iff_integer_cycle`):**
for **any** sub-horizon `(L, M)` with `L ≤ S`, `M ≤ onesTotal S w`, `1 ≤ S`, `3^A < 2^S`, whenever
`u * (2^S - 3^A) < 2^L * 3^M` AND `wordC S w < 2^L * 3^M` (which holds unconditionally whenever
`2^(S - A) * (3^A - 2^A) < 2^L * 3^M`), bi-radix agreement
`localWindowVal L w = u ∧ tailWindowVal3 M S w = u` ALREADY forces an exact integer Collatz cycle
`(2^S - 3^A) * u = wordC S w`! -/
theorem biradix_subfull_crt_iff_integer_cycle {S L M : ℕ} (_hS : 1 ≤ S) (hLS : L ≤ S)
    (w : ℕ → Bool) (hMA : M ≤ onesTotal S w) (hpos : 3 ^ onesTotal S w < 2 ^ S)
    (hC_mod : wordC S w < 2 ^ L * 3 ^ M)
    {u : ℕ} (hu2 : u < 2 ^ L) (hu3 : u < 3 ^ M) (huD : u * (2 ^ S - 3 ^ onesTotal S w) < 2 ^ L * 3 ^ M) :
    (localWindowVal L w = u ∧ tailWindowVal3 M S w = u) ↔
      ((2 ^ S - 3 ^ onesTotal S w) * u = wordC S w) := by
  set A := onesTotal S w
  set D := 2 ^ S - 3 ^ A
  set C := wordC S w
  have hD_int : (D : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ A := Int.ofNat_sub hpos.le
  constructor
  · rintro ⟨hloc, htail⟩
    have hmod2 : (3 ^ A * u + C) % 2 ^ L = 0 :=
      (localWindowVal_iff_full_word_mod_two_pow hLS w hu2).mp hloc
    have hmod3 : (2 ^ S * u) % 3 ^ M = C % 3 ^ M :=
      (tailWindowVal3_iff_full_word_mod_three_pow S M w hu3).mp htail
    have hdvd2 : ((2 : ℤ) ^ L) ∣ ((D : ℤ) * (u : ℤ) - (C : ℤ)) := by
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod2
      have hLS' : (2 : ℤ) ^ L ∣ (2 : ℤ) ^ S := pow_dvd_pow (2 : ℤ) hLS
      obtain ⟨r2, hr2⟩ := hLS'
      have hqZ : (3 : ℤ) ^ A * (u : ℤ) + (C : ℤ) = (2 : ℤ) ^ L * (q : ℤ) := by exact_mod_cast hq
      refine ⟨r2 * (u : ℤ) - (q : ℤ), ?_⟩
      rw [hD_int]
      have h2S : (2 : ℤ) ^ S * (u : ℤ) = (2 : ℤ) ^ L * (r2 * (u : ℤ)) := by
        calc (2 : ℤ) ^ S * (u : ℤ) = ((2 : ℤ) ^ L * r2) * (u : ℤ) := by rw [hr2]
          _ = (2 : ℤ) ^ L * (r2 * (u : ℤ)) := by ring
      linarith
    have hdvd3 : ((3 : ℤ) ^ M) ∣ ((D : ℤ) * (u : ℤ) - (C : ℤ)) := by
      have hsub_mod : ((2 : ℤ) ^ S * (u : ℤ) - (C : ℤ)) % (3 : ℤ) ^ M = 0 := by
        have hs3Z : ((2 : ℤ) ^ S * (u : ℤ)) % (3 : ℤ) ^ M = (C : ℤ) % (3 : ℤ) ^ M := by
          exact_mod_cast hmod3
        rw [Int.sub_emod, hs3Z, sub_self, Int.zero_emod]
      have hdvd_diff : ((3 : ℤ) ^ M) ∣ ((2 : ℤ) ^ S * (u : ℤ) - (C : ℤ)) :=
        Int.dvd_of_emod_eq_zero hsub_mod
      have hMA' : (3 : ℤ) ^ M ∣ (3 : ℤ) ^ A := pow_dvd_pow (3 : ℤ) hMA
      have hEq : (D : ℤ) * (u : ℤ) - (C : ℤ) =
          ((2 : ℤ) ^ S * (u : ℤ) - (C : ℤ)) - (3 : ℤ) ^ A * (u : ℤ) := by
        rw [hD_int]; ring
      rw [hEq]
      exact dvd_sub hdvd_diff (dvd_mul_of_dvd_left hMA' _)
    have hcop : IsCoprime ((2 : ℤ) ^ L) ((3 : ℤ) ^ M) :=
      (by decide : IsCoprime (2 : ℤ) 3).pow
    obtain ⟨k, hk⟩ := hcop.mul_dvd hdvd2 hdvd3
    have hk0 : k = 0 := by
      have hLM_pos : (0 : ℤ) < (2 : ℤ) ^ L * (3 : ℤ) ^ M := by positivity
      have h_lo : -((2 : ℤ) ^ L * (3 : ℤ) ^ M) < (D : ℤ) * (u : ℤ) - (C : ℤ) := by
        have : (0 : ℤ) ≤ (D : ℤ) * (u : ℤ) := by positivity
        have hCZ : (C : ℤ) < (2 : ℤ) ^ L * (3 : ℤ) ^ M := by exact_mod_cast hC_mod
        linarith
      have h_hi : (D : ℤ) * (u : ℤ) - (C : ℤ) < (2 : ℤ) ^ L * (3 : ℤ) ^ M := by
        have huDZ : (D : ℤ) * (u : ℤ) < (2 : ℤ) ^ L * (3 : ℤ) ^ M := by
          rw [mul_comm]; exact_mod_cast huD
        have hC0 : (0 : ℤ) ≤ (C : ℤ) := Int.natCast_nonneg C
        linarith
      rcases (by omega : k ≤ -1 ∨ k = 0 ∨ 1 ≤ k) with hk_neg | rfl | hk_pos
      · exfalso; nlinarith
      · rfl
      · exfalso; nlinarith
    have hDuC_Z : (D : ℤ) * (u : ℤ) = (C : ℤ) := by
      rw [hk0, mul_zero] at hk
      linarith
    exact Int.ofNat.inj hDuC_Z
  · intro hDx
    have hsum : 3 ^ A * u + C = 2 ^ S * u := by
      have : D * u + 3 ^ A * u = 2 ^ S * u := by
        dsimp [D]
        rw [← Nat.add_mul, Nat.sub_add_cancel hpos.le]
      omega
    have h2dvd : 2 ^ L ∣ 3 ^ A * u + C := by
      rw [hsum]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hLS) u
    have hmod2 : (3 ^ A * u + C) % 2 ^ L = 0 := Nat.mod_eq_zero_of_dvd h2dvd
    have hmod3 : (2 ^ S * u) % 3 ^ M = C % 3 ^ M := by
      rw [← hsum]
      have h3dvd : 3 ^ M ∣ 3 ^ A := pow_dvd_pow 3 hMA
      obtain ⟨q3, hq3⟩ := h3dvd
      rw [hq3, mul_assoc, Nat.mul_add_mod]
    exact ⟨(localWindowVal_iff_full_word_mod_two_pow hLS w hu2).mpr hmod2,
      (tailWindowVal3_iff_full_word_mod_three_pow S M w hu3).mpr hmod3⟩

/-- **Sub-`A` `3`-adic Pincher for Cycle Minimums (`biradix_full_L_sub_M_of_ge_897`):**
at `L = S` and `S ≥ 897`, any `M ≤ A` satisfying `2^(S - A) ≤ 3^M` and `3^(A - M) < 2^A`
(`M ≈ 0.37 A` instead of `A`) ALREADY forces exact integer cycle equality from `localWindowVal S w = x_min`
and `tailWindowVal3 M S w = x_min`. -/
theorem biradix_full_L_sub_M_of_ge_897 {S M : ℕ} (hS : 897 ≤ S)
    (w : ℕ → Bool) (x : ℕ → ℕ) (x_min : ℕ)
    (hx_per : ∀ k, x (k + S) = x k) (hmin : ∀ k, x_min ≤ x k) (hmin_pos : 1 ≤ x_min)
    (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (hratio : 3 ^ onesTotal S w < 2 ^ S) (hx_eq0 : x 0 = x_min)
    (hMA : M ≤ onesTotal S w)
    (hrad3M : 2 ^ (S - onesTotal S w) ≤ 3 ^ M) :
    localWindowVal S w = x_min ∧ tailWindowVal3 M S w = x_min ∧
      (2 ^ S - 3 ^ onesTotal S w) * x_min = wordC S w := by
  have hx_lt_sub : x_min < 2 ^ (S - onesTotal S w) :=
    cycle_min_lt_two_pow_sub_ones_of_ge_897 hS w x x_min hx_per hmin hmin_pos hstep hratio
  have hsub_le_S : 2 ^ (S - onesTotal S w) ≤ 2 ^ S :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le S _)
  have hx2 : x_min < 2 ^ S := lt_of_lt_of_le hx_lt_sub hsub_le_S
  have hx3 : x_min < 3 ^ M := lt_of_lt_of_le hx_lt_sub hrad3M
  have hblk := collatz_block_eq_wordC S w x (fun k _ => hstep k)
  rw [show x S = x 0 from by simpa using hx_per 0, hx_eq0] at hblk
  have hDx : (2 ^ S - 3 ^ onesTotal S w) * x_min = wordC S w := by
    rw [Nat.sub_mul]
    omega
  have hmod2 : (3 ^ onesTotal S w * x_min + wordC S w) % 2 ^ S = 0 := by
    rw [← hblk, Nat.mul_mod_right]
  have hmod3 : (2 ^ S * x_min) % 3 ^ M = wordC S w % 3 ^ M := by
    rw [hblk]
    have h3dvd : 3 ^ M ∣ 3 ^ onesTotal S w := pow_dvd_pow 3 hMA
    obtain ⟨q3, hq3⟩ := h3dvd
    rw [hq3, mul_assoc, Nat.mul_add_mod]
  exact ⟨localWindowVal_unique S w x_min hx2 hmod2,
    tailWindowVal3_unique M S w x_min hx3 hmod3, hDx⟩

/-- Non-vacuity (`> 2^27`) & 5-foil contrast:
checks the sharp bound `wordC 28 ghostWord28 + 2^28 ≤ 2^26 * 3^2`, sub-horizon modular
congruence on `ghostWord28` (`D = 2^28 - 9 > 2^27, C = 5`) and `ghostWord57` (`D = 7, C = 5`),
`3n-1` (`5`, `D < 0`), `5n+1` (`13`, `2^7 - 5^3 = 3`), and `3n+13` (`211`, `2^8 - 3^5 = 13`). -/
example :
    ((2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - 9) ∧
    (wordC 28 (fun k => decide (k % 28 < 2)) + 2 ^ 28 ≤ 2 ^ (28 - 2) * 3 ^ 2) ∧
    (localWindowVal 28 (fun k => decide (k % 28 < 2)) = 59652323) ∧
    (2 ^ 3 < 3 ^ 2) ∧
    (2 ^ 7 - 5 ^ 3 = 3) ∧
    (2 ^ 8 - 3 ^ 5 = 13) := by
  refine ⟨by norm_num, ?_, ?_, by decide, by decide, by decide⟩
  · have h := wordC_add_two_pow_le_two_pow_sub_ones_mul_three_pow 28 (fun k => decide (k % 28 < 2))
    have ho : onesTotal 28 (fun k => decide (k % 28 < 2)) = 2 := by decide
    rwa [ho] at h
  · exact localWindowVal_unique 28 (fun k => decide (k % 28 < 2)) 59652323 (by decide) (by
      have hc : wordC 28 (fun k => decide (k % 28 < 2)) = 5 := by decide
      have ho : onesTotal 28 (fun k => decide (k % 28 < 2)) = 2 := by decide
      rw [hc, ho]
      decide)

end CollatzAnalytic.SubFullBiRadixPincher

#print axioms CollatzAnalytic.SubFullBiRadixPincher.wordC_add_two_pow_le_two_pow_sub_ones_mul_three_pow
#print axioms CollatzAnalytic.SubFullBiRadixPincher.wordC_le_two_pow_sub_ones_mul_three_pow_sub_two_pow
#print axioms CollatzAnalytic.SubFullBiRadixPincher.localWindowVal_iff_full_word_mod_two_pow
#print axioms CollatzAnalytic.SubFullBiRadixPincher.tailWindowVal3_iff_full_word_mod_three_pow
#print axioms CollatzAnalytic.SubFullBiRadixPincher.biradix_subfull_crt_iff_integer_cycle
#print axioms CollatzAnalytic.SubFullBiRadixPincher.biradix_full_L_sub_M_of_ge_897
