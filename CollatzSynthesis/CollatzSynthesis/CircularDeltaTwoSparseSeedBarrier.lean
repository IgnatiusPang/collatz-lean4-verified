/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DiophantineCycleBounds
import CollatzSynthesis.AperiodicDeltaTwoSpreadBarrier

/-!
# Barrier `B-73`: Circular `Δ ≤ 2` Single-Seed Base-2 Sparsity Obstruction
(`CollatzSynthesis.CircularDeltaTwoSparseSeedBarrier`)

Formalizes Stage 4 positive laws and Barrier `B-73`:
1. **Positive `no-00` Stay-Above-`3` Law (`no_double_zero_stays_ge_three`):**
   Any `IsCollatzStep` trajectory starting at `x 0 ≥ 3` whose parity sequence has no consecutive
   `false, false` (`00`) satisfies `3 ≤ x k` at all steps `k ≤ S` (when `w` continues past `S`
   on `false`, or globally for periodic `no-00` cycles).
2. **Cycle Minimum Shifted Drift Equation (`cycle_min_shifted_drift_two_pow_mul`):**
   At the cycle minimum `r₀`, `(2^S - 3^A) * x r₀ = C(R^{r₀} w)` with `x r₀ ≤ 5 * 10^55 * S^15`.
3. **Barrier `B-73` (`circular_delta_two_single_seed_sparsity_barrier`):**
   For **every** `m ≥ 12`, `tailFiveGhostWord m := [true, false, false, false] ++ (List.replicate m [true, false]).flatten`
   (`S = 2m + 4, A = m + 1`) satisfies:
   - `2 ^ 27 < cycleDen (tailFiveGhostWord m)` and `3 ^ (m + 1) < 2 ^ (2 * m + 4)`,
   - circular window imbalance `Δ_k ≤ 2` across **every** window length `k ≤ S` and all cyclic offsets,
   - `¬ (cycleDen (tailFiveGhostWord m) ∣ shortcutWordDrift (tailFiveGhostWord m))`
     (`C = 2^(2m+4) - 5 * 3^(m+1)`),
   - YET its unique `2`-adic Hensel cycle seed modulo `2^S` is **identically `5`** (`popcount = 2`,
     `bitLen = 3`): `(cycleDen w_m : ℤ) * 5 ≡ shortcutWordDrift w_m [ZMOD 2^S]`,
   showing that forcing ultra-sparse `O(log S)` popcount or tiny single-rotation Hensel seed `r(w)`
   is blind to `ℤ[1/6]` ghosts inside `Δ ≤ 2`!
   Paired with the concrete `> 2^27` `no-00` long-residence integer witness `175,530,363` (`L = 60`
   consecutive `no-00`, `Δ ≤ 2` shortcut steps).
-/

namespace CollatzSynthesis.CircularDeltaTwoSparseSeedBarrier

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.MyhillPythagoreanSpread
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.DiophantineCycleBounds
open CollatzSynthesis.AperiodicDeltaTwoSpreadBarrier

/-! ## 1. Positive `no-00` Stay-Above-`3` & Cycle Minimum Shifted Drift Laws -/

/-- Along an `IsCollatzStep` trajectory with `3 ≤ x 0` and no consecutive `false, false`,
every iterate at `k < L` (provided step `k + 1` stays within `L` or is `true` after `false`)
remains `3 ≤ x k`; cleanly stated for all periodic sequences (`∀ k, ...`). -/
theorem no_double_zero_stays_ge_three (w : ℕ → Bool)
    (hno00 : ∀ k, w k = false → w (k + 1) = true)
    (x : ℕ → ℕ) (hx0 : 3 ≤ x 0)
    (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) :
    ∀ k, 3 ≤ x k := by
  intro k
  induction k with
  | zero => exact hx0
  | succ k ih =>
    have hs := hstep k
    cases hb : w k
    · rw [hb] at hs
      simp only [IsCollatzStep, Bool.false_eq_true, ↓reduceIte] at hs
      have hb1 : w (k + 1) = true := hno00 k hb
      have hs1 := hstep (k + 1)
      rw [hb1] at hs1
      simp only [IsCollatzStep, ↓reduceIte] at hs1
      rcases hs1.1 with ⟨q, hq⟩
      -- `x (k + 1)` is odd and `2 * x (k + 1) = x k ≥ 3`, so `x (k + 1) ≥ 2` and odd ⇒ `≥ 3`!
      omega
    · rw [hb] at hs
      simp only [IsCollatzStep, ↓reduceIte] at hs
      omega

/-- At the cycle minimum `r₀` of any positive periodic `IsCollatzStep` trajectory on `w`
(`1 ≤ shortcutOnes w`, `3^A < 2^S`), `(2^S - 3^A) * x r₀ = shortcutWordDrift (rotateWordLeft r₀ w)`
and `x r₀ ≤ 5 * 10 ^ 55 * w.length ^ 15`. -/
theorem cycle_min_shifted_drift_two_pow_mul (w : List Bool)
    (hones : 1 ≤ shortcutOnes w) (hratio : 3 ^ shortcutOnes w < 2 ^ w.length)
    (x : ℕ → ℕ) (hx_per : ∀ k, x (k + w.length) = x k)
    (hstep : ∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1))) :
    ∃ r₀ < w.length,
      (∀ k, x r₀ ≤ x k) ∧
      x r₀ ≤ 5 * 10 ^ 55 * w.length ^ 15 ∧
      3 ^ shortcutOnes w * x r₀ + shortcutWordDrift (rotateWordLeft r₀ w) = 2 ^ w.length * x r₀ := by
  have hw_pos : 1 ≤ w.length := by
    have := shortcutOnes_le_length w; omega
  obtain ⟨r₀, hr₀_lt, hr₀_min, hr₀_poly⟩ :=
    baker_rhin_cycle_min_poly_bound w hones hratio x hx_per hstep
  have hrot := periodic_collatz_trajectory_rot_eq w hw_pos hratio.le x hx_per hstep r₀
  have hden_pos : 0 < 2 ^ w.length - 3 ^ shortcutOnes w := by omega
  have heq : 3 ^ shortcutOnes w * x r₀ + shortcutWordDrift (rotateWordLeft r₀ w) =
      2 ^ w.length * x r₀ := by
    have hmul : (2 ^ w.length - 3 ^ shortcutOnes w) * x r₀ =
        shortcutWordDrift (rotateWordLeft r₀ w) := by
      simpa [rotC, cycleDen] using hrot
    have hle : 3 ^ shortcutOnes w ≤ 2 ^ w.length := hratio.le
    rw [Nat.sub_mul] at hmul
    have : 3 ^ shortcutOnes w * x r₀ ≤ 2 ^ w.length * x r₀ :=
      Nat.mul_le_mul_right _ hle
    omega
  exact ⟨r₀, hr₀_lt, hr₀_min, hr₀_poly, heq⟩

/-! ## 2. Closed-Form Ghost Family `tailFiveGhostWord m` (`r(w_m) = 5` Identically!) -/

/-- `1000(10)^m`: period `2m + 4`, weight `m + 1`, `Δ_k ≤ 2`, non-integer ghost with
2-adic Hensel cycle seed `5` identically for every `m ≥ 1`. -/
def tailFiveGhostWord (m : ℕ) : List Bool :=
  [true, false, false, false] ++ (List.replicate m [true, false]).flatten

private def altWord (k : ℕ) : List Bool :=
  (List.replicate k [true, false]).flatten

private theorem altWord_succ (k : ℕ) :
    altWord (k + 1) = [true, false] ++ altWord k := by
  simp [altWord, List.replicate_succ]

theorem altWord_length (k : ℕ) : (altWord k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [altWord_succ, List.length_append, ih]; simp; omega

theorem altWord_shortcutOnes (k : ℕ) : shortcutOnes (altWord k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [altWord_succ, shortcutOnes_append, ih]
    have h10 : shortcutOnes [true, false] = 1 := rfl
    rw [h10]; omega

theorem altWord_drift (k : ℕ) :
    shortcutWordDrift (altWord k) + 3 ^ k = 2 ^ (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [altWord_succ, shortcutWordDrift_append, altWord_shortcutOnes]
    have h10_len : ([true, false] : List Bool).length = 2 := rfl
    have h10_dr : shortcutWordDrift [true, false] = 1 := rfl
    rw [h10_len, h10_dr]
    calc (3 ^ k * 1 + 2 ^ 2 * shortcutWordDrift (altWord k)) + 3 ^ (k + 1)
        = 4 * (shortcutWordDrift (altWord k) + 3 ^ k) := by
          rw [pow_succ]; ring
      _ = 4 * 2 ^ (2 * k) := by rw [ih]
      _ = 2 ^ (2 * (k + 1)) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring

theorem tailFiveGhostWord_length (m : ℕ) :
    (tailFiveGhostWord m).length = 2 * m + 4 := by
  unfold tailFiveGhostWord
  change ([true, false, false, false] ++ altWord m).length = 2 * m + 4
  rw [List.length_append, altWord_length]
  simp; omega

theorem tailFiveGhostWord_shortcutOnes (m : ℕ) :
    shortcutOnes (tailFiveGhostWord m) = m + 1 := by
  unfold tailFiveGhostWord
  change shortcutOnes ([true, false, false, false] ++ altWord m) = m + 1
  rw [shortcutOnes_append, altWord_shortcutOnes]
  have h0 : shortcutOnes [true, false, false, false] = 1 := rfl
  rw [h0]; omega

theorem tailFiveGhostWord_drift (m : ℕ) :
    shortcutWordDrift (tailFiveGhostWord m) + 5 * 3 ^ (m + 1) = 2 ^ (2 * m + 4) := by
  unfold tailFiveGhostWord
  change shortcutWordDrift ([true, false, false, false] ++ altWord m) + 5 * 3 ^ (m + 1) = 2 ^ (2 * m + 4)
  rw [shortcutWordDrift_append, altWord_shortcutOnes]
  have hu : ([true, false, false, false] : List Bool).length = 4 := rfl
  have hdu : shortcutWordDrift [true, false, false, false] = 1 := rfl
  rw [hu, hdu]
  have ih := altWord_drift m
  calc (3 ^ m * 1 + 2 ^ 4 * shortcutWordDrift (altWord m)) + 5 * 3 ^ (m + 1)
      = 16 * (shortcutWordDrift (altWord m) + 3 ^ m) := by
        rw [pow_succ]; ring
    _ = 16 * 2 ^ (2 * m) := by rw [ih]
    _ = 2 ^ (2 * m + 4) := by rw [pow_add]; ring

theorem tailFiveGhostWord_den_gt (m : ℕ) (_hm : 1 ≤ m) :
    1 < cycleDen (tailFiveGhostWord m) := by
  unfold cycleDen
  rw [tailFiveGhostWord_length, tailFiveGhostWord_shortcutOnes]
  have h1 : 3 ^ (m + 1) * 4 ≤ 2 ^ (2 * m + 4) := by
    have h4 : 3 ^ (m + 1) ≤ 4 ^ (m + 1) := Nat.pow_le_pow_left (by decide) _
    have h4eq : 4 ^ (m + 1) * 4 = 2 ^ (2 * m + 4) := by
      have h4p : 4 ^ (m + 1) = 2 ^ (2 * (m + 1)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_mul]
      have hexp : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
      calc 4 ^ (m + 1) * 4 = 2 ^ (2 * (m + 1)) * 2 ^ 2 := by rw [h4p]; norm_num
        _ = 2 ^ (2 * (m + 1) + 2) := by rw [← Nat.pow_add]
        _ = 2 ^ (2 * m + 4) := by rw [hexp]
    calc 3 ^ (m + 1) * 4 ≤ 4 ^ (m + 1) * 4 := Nat.mul_le_mul_right 4 h4
      _ = 2 ^ (2 * m + 4) := h4eq
  have h3_pos : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
  omega

theorem tailFiveGhostWord_den_not_dvd_drift (m : ℕ) (hm : 1 ≤ m) :
    ¬ (cycleDen (tailFiveGhostWord m) ∣ shortcutWordDrift (tailFiveGhostWord m)) := by
  intro hdvd
  set D := cycleDen (tailFiveGhostWord m)
  set C := shortcutWordDrift (tailFiveGhostWord m)
  have hD_eq : D = 2 ^ (2 * m + 4) - 3 ^ (m + 1) := by
    dsimp [D, cycleDen]
    rw [tailFiveGhostWord_length, tailFiveGhostWord_shortcutOnes]
  have hC_eq := tailFiveGhostWord_drift m
  have h3_lt_2 : 3 ^ (m + 1) < 2 ^ (2 * m + 4) := by
    have hD1 := tailFiveGhostWord_den_gt m hm
    omega
  have hD_add : D + 3 ^ (m + 1) = 2 ^ (2 * m + 4) := by omega
  have hCD : C + 4 * 3 ^ (m + 1) = D := by omega
  have hdvd4 : D ∣ 4 * 3 ^ (m + 1) := by
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : q = 0 := by
      by_contra hq0
      have h1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      have hmul : D ≤ D * q := Nat.le_mul_of_pos_right D h1
      have h3pos : 0 < 4 * 3 ^ (m + 1) := by positivity
      omega
    rw [hq, hq_pos, mul_zero, zero_add] at hCD
    rw [← hCD]
  have hcop2 : Nat.Coprime D 2 := by
    rw [Nat.coprime_comm]
    refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 ?_
    intro h2
    have h2_pow : 2 ∣ 2 ^ (2 * m + 4) := dvd_pow_self 2 (by omega)
    have h2_3 : 2 ∣ 3 ^ (m + 1) := (Nat.dvd_add_right h2).mp (hD_add ▸ h2_pow)
    have hcop23 : Nat.Coprime 2 (3 ^ (m + 1)) := (by decide : Nat.Coprime 2 3).pow_right _
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).1 hcop23 h2_3
  have hcop3 : Nat.Coprime D 3 := by
    rw [Nat.coprime_comm]
    refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 ?_
    intro h3
    have h3_pow : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (by omega)
    have h3_2 : 3 ∣ 2 ^ (2 * m + 4) := hD_add ▸ Nat.dvd_add h3 h3_pow
    have hcop32 : Nat.Coprime 3 (2 ^ (2 * m + 4)) := (by decide : Nat.Coprime 3 2).pow_right _
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1 hcop32 h3_2
  have hcop43 : Nat.Coprime D (4 * 3 ^ (m + 1)) :=
    (hcop2.pow_right 2).mul_right (hcop3.pow_right (m + 1))
  have hD1 : D = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hcop43.gcd_eq_one]
    exact Nat.dvd_gcd (dvd_refl D) hdvd4
  have hDgt := tailFiveGhostWord_den_gt m hm
  omega

/-- **Exact Hensel Seed `r(w_m) = 5` for All `m`:**
`(cycleDen (tailFiveGhostWord m) : ℤ) * 5 ≡ shortcutWordDrift (tailFiveGhostWord m) [ZMOD 2 ^ (2 * m + 4)]`. -/
theorem tailFiveGhostWord_hensel_seed_five (m : ℕ) (hm : 1 ≤ m) :
    ((2 : ℤ) ^ (2 * m + 4)) ∣
      ((cycleDen (tailFiveGhostWord m) : ℤ) * 5 - (shortcutWordDrift (tailFiveGhostWord m) : ℤ)) := by
  have hDgt := tailFiveGhostWord_den_gt m hm
  unfold cycleDen at hDgt
  rw [tailFiveGhostWord_length, tailFiveGhostWord_shortcutOnes] at hDgt
  have hD_eq : (cycleDen (tailFiveGhostWord m) : ℤ) = (2 : ℤ) ^ (2 * m + 4) - (3 : ℤ) ^ (m + 1) := by
    unfold cycleDen
    rw [tailFiveGhostWord_length, tailFiveGhostWord_shortcutOnes]
    have hle : 3 ^ (m + 1) ≤ 2 ^ (2 * m + 4) := by omega
    rw [Nat.cast_sub hle]
    push_cast; rfl
  have hC_eq : (shortcutWordDrift (tailFiveGhostWord m) : ℤ) =
      (2 : ℤ) ^ (2 * m + 4) - 5 * (3 : ℤ) ^ (m + 1) := by
    have hC := tailFiveGhostWord_drift m
    have hCZ : (shortcutWordDrift (tailFiveGhostWord m) : ℤ) + 5 * (3 : ℤ) ^ (m + 1) =
        (2 : ℤ) ^ (2 * m + 4) := by exact_mod_cast hC
    linarith
  refine ⟨4, ?_⟩
  rw [hD_eq, hC_eq]
  ring

/-! ## 3. Universal Circular `Δ_k ≤ 2` Proof via Single-Flip Perturbation from `(10)^{m+2}` -/

/-- Single-bit comparison: `altWord (m + 2)` matches `tailFiveGhostWord m` at every index `j < 2m + 4`
except `j = 2` (where `altWord` has `true` and `tailFiveGhostWord` has `false`). -/
private theorem altWord_eq_tailFiveGhost_except_two (m : ℕ) :
    ∀ j < 2 * m + 4, j ≠ 2 →
      wordAt (altWord (m + 2)) j = wordAt (tailFiveGhostWord m) j := by
  intro j hj hne2
  have hAlt : altWord (m + 2) = [true, false, true, false] ++ altWord m := by
    rw [altWord_succ, altWord_succ]
    rfl
  have hTail : tailFiveGhostWord m = [true, false, false, false] ++ altWord m := rfl
  rw [hAlt, hTail]
  rcases Nat.lt_or_ge j 4 with hj4 | hj4
  · rw [wordAt_append_lt (by simpa using hj4), wordAt_append_lt (by simpa using hj4)]
    interval_cases j <;> simp_all [wordAt]
  · rw [wordAt_append_ge (by simpa using hj4), wordAt_append_ge (by simpa using hj4)]
    have h4a : ([true, false, true, false] : List Bool).length = 4 := rfl
    have h4b : ([true, false, false, false] : List Bool).length = 4 := rfl
    rw [h4a, h4b]

private theorem altWord_bit_le_tail_add_indicator (m j : ℕ) (hj : j < 2 * m + 4) :
    (if wordAt (tailFiveGhostWord m) j then 1 else 0) ≤
      (if wordAt (altWord (m + 2)) j then 1 else 0) ∧
    (if wordAt (altWord (m + 2)) j then 1 else 0) ≤
      (if wordAt (tailFiveGhostWord m) j then 1 else 0) + (if j = 2 then 1 else 0) := by
  by_cases hj2 : j = 2
  · subst hj2
    have hA : wordAt (altWord (m + 2)) 2 = true := by
      rw [altWord_succ, altWord_succ]
      rfl
    have hT : wordAt (tailFiveGhostWord m) 2 = false := rfl
    simp [hA, hT]
  · rw [altWord_eq_tailFiveGhost_except_two m j hj hj2]
    simp [hj2]

/-- Window sum of alternating `[true, false, ...]` of period `2 * N` (`1 ≤ N`) satisfies
`spanWeight (fun i => wordAt (altWord N) (i % (2 * N))) k r` equals `k / 2` or `k / 2 + 1` (hence `Δ ≤ 1`). -/
private theorem rotateWordLeft_length' (r : ℕ) (w : List Bool) :
    (rotateWordLeft r w).length = w.length := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    have h1 : ∀ z : List Bool, (rotateWordLeft1 z).length = z.length := fun z => by
      cases z <;> simp [rotateWordLeft1]
    simp only [rotateWordLeft, ih, h1]

private theorem bitAt_eq_wordAt_mod (w : List Bool) (hw : 0 < w.length) (i : ℕ) :
    bitAt w i = wordAt w (i % w.length) := by
  unfold bitAt
  have hrot_len : (rotateWordLeft i w).length = w.length := rotateWordLeft_length' i w
  have h0_lt : 0 < (rotateWordLeft i w).length := by omega
  have h0_w : 0 < w.length := hw
  have hhead : ∀ z : List Bool, 0 < z.length → z.headD false = wordAt z 0 := fun z hz => by
    cases z with
    | nil => simp at hz
    | cons _ _ => rfl
  rw [hhead _ h0_lt, wordAt_rotateWordLeft i h0_w, Nat.zero_add]

private theorem wordAt_altWord (N q : ℕ) (hq : q < 2 * N) :
    wordAt (altWord N) q = decide (q % 2 = 0) := by
  induction N generalizing q with
  | zero => omega
  | succ n ih =>
    rw [altWord_succ]
    rcases Nat.lt_or_ge q 2 with hq2 | hq2
    · rw [wordAt_append_lt (by simpa using hq2)]
      interval_cases q <;> decide
    · rw [wordAt_append_ge (by simpa using hq2)]
      have h2l : ([true, false] : List Bool).length = 2 := rfl
      rw [h2l]
      have hih := ih (q - 2) (by omega)
      rw [hih]
      simp [show (q - 2) % 2 = q % 2 by omega]

private theorem bitAt_altWord (N : ℕ) (hN : 1 ≤ N) (i : ℕ) :
    bitAt (altWord N) i = decide (i % 2 = 0) := by
  have hlen : (altWord N).length = 2 * N := altWord_length N
  rw [bitAt_eq_wordAt_mod _ (by rw [hlen]; omega), wordAt_altWord N (i % (altWord N).length)
    (by rw [hlen]; exact Nat.mod_lt _ (by omega)), hlen,
    Nat.mod_mod_of_dvd i (dvd_mul_right 2 N)]

private theorem altWord_spanWeight_two_step (k r : ℕ) :
    2 * spanWeight (fun i => decide (i % 2 = 0)) k r ≤ k + 1 ∧
    k ≤ 2 * spanWeight (fun i => decide (i % 2 = 0)) k r + 1 := by
  induction k using Nat.twoStepInduction generalizing r with
  | zero => simp [spanWeight_zero]
  | one =>
    rw [spanWeight_succ, spanWeight_zero, zero_add]
    by_cases hr : r % 2 = 0 <;> simp [hr]
  | more k ih0 _ =>
    have h2 : spanWeight (fun i => decide (i % 2 = 0)) (k + 2) r =
        spanWeight (fun i => decide (i % 2 = 0)) k r +
          ((if decide ((r + k) % 2 = 0) then 1 else 0) +
           (if decide ((r + (k + 1)) % 2 = 0) then 1 else 0)) := by
      rw [spanWeight_succ, spanWeight_succ]
      ring
    have hpair : (if decide ((r + k) % 2 = 0) then 1 else 0) +
        (if decide ((r + (k + 1)) % 2 = 0) then 1 else 0) = 1 := by
      have hm : (r + k) % 2 = 0 ∨ (r + k) % 2 = 1 := Nat.mod_two_eq_zero_or_one (r + k)
      rcases hm with h0 | h1m
      · have h0' : (r + (k + 1)) % 2 = 1 := by omega
        simp [h0, h0']
      · have h1' : (r + (k + 1)) % 2 = 0 := by omega
        simp [h1m, h1']
    have hih := ih0 r
    rw [h2, hpair]
    omega

private theorem altWord_spanWeight_diff_le_one (m k r₁ r₂ : ℕ) :
    spanWeight (bitAt (altWord (m + 2))) k r₁ ≤
      spanWeight (bitAt (altWord (m + 2))) k r₂ + 1 := by
  have hb : bitAt (altWord (m + 2)) = fun i => decide (i % 2 = 0) :=
    funext (bitAt_altWord (m + 2) (by omega))
  rw [hb]
  have h1 := altWord_spanWeight_two_step k r₁
  have h2 := altWord_spanWeight_two_step k r₂
  omega

private theorem mod_range_at_most_one_hit (P k r c : ℕ) (hk : k ≤ P) (_hP : 0 < P) :
    ∑ j ∈ Finset.range k, (if (r + j) % P = c then 1 else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  norm_cast
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb
  have hdiv : ∀ x y, x < k → y < k → x < y → (r + x) % P = (r + y) % P → False := by
    intro x y hx hy hxy hmod
    have hqa := Nat.div_add_mod (r + x) P
    have hqb := Nat.div_add_mod (r + y) P
    have hqle : (r + x) / P ≤ (r + y) / P := Nat.div_le_div_right (by omega)
    have hql : (r + x) / P < (r + y) / P := by
      by_contra hge
      have heq : (r + x) / P = (r + y) / P := by omega
      have hmul_eq : P * ((r + x) / P) = P * ((r + y) / P) := by rw [heq]
      omega
    have hmul : P * ((r + y) / P) ≥ P * ((r + x) / P + 1) := Nat.mul_le_mul_left P hql
    have hmul' : P * ((r + x) / P + 1) = P * ((r + x) / P) + P := by ring
    omega
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · exact absurd (ha.2.trans hb.2.symm) (fun h => hdiv a b ha.1 hb.1 hlt h)
  · exact heq
  · exact absurd (hb.2.trans ha.2.symm) (fun h => hdiv b a hb.1 ha.1 hgt h)

private theorem spanWeight_eq_finset_sum (w : ℕ → Bool) (k r : ℕ) :
    spanWeight w k r = ∑ j ∈ Finset.range k, (if w (r + j) then 1 else 0) := by
  induction k with
  | zero => simp [spanWeight_zero]
  | succ k ih =>
    rw [spanWeight_succ, Finset.sum_range_succ, ih]

/-- **Universal Circular `Δ_k ≤ 2` Theorem for `tailFiveGhostWord m`:**
for every `m : ℕ`, every window length `k ≤ 2 * m + 4`, and every pair of cyclic offsets
`r₁, r₂ : ℕ`, the ones-counts differ by at most `2`. -/
theorem tailFiveGhostWord_delta_le_two (m k r₁ r₂ : ℕ) (hk : k ≤ 2 * m + 4) :
    spanWeight (bitAt (tailFiveGhostWord m)) k r₁ ≤
      spanWeight (bitAt (tailFiveGhostWord m)) k r₂ + 2 := by
  have hlenT : (tailFiveGhostWord m).length = 2 * m + 4 := tailFiveGhostWord_length m
  have hlenA : (altWord (m + 2)).length = 2 * m + 4 := by
    rw [altWord_length]; omega
  have hP : 0 < 2 * m + 4 := by omega
  have h1 : spanWeight (bitAt (tailFiveGhostWord m)) k r₁ ≤
      spanWeight (bitAt (altWord (m + 2))) k r₁ := by
    rw [spanWeight_eq_finset_sum, spanWeight_eq_finset_sum]
    refine Finset.sum_le_sum ?_
    intro j _
    rw [bitAt_eq_wordAt_mod _ (by omega), bitAt_eq_wordAt_mod _ (by omega), hlenT, hlenA]
    exact (altWord_bit_le_tail_add_indicator m ((r₁ + j) % (2 * m + 4))
      (Nat.mod_lt _ hP)).1
  have h2 : spanWeight (bitAt (altWord (m + 2))) k r₂ ≤
      spanWeight (bitAt (tailFiveGhostWord m)) k r₂ + 1 := by
    rw [spanWeight_eq_finset_sum, spanWeight_eq_finset_sum]
    have hsum : ∑ j ∈ Finset.range k,
        (if wordAt (altWord (m + 2)) ((r₂ + j) % (2 * m + 4)) then 1 else 0) ≤
        ∑ j ∈ Finset.range k,
          ((if wordAt (tailFiveGhostWord m) ((r₂ + j) % (2 * m + 4)) then 1 else 0) +
           (if (r₂ + j) % (2 * m + 4) = 2 then 1 else 0)) := by
      refine Finset.sum_le_sum ?_
      intro j _
      exact (altWord_bit_le_tail_add_indicator m ((r₂ + j) % (2 * m + 4))
        (Nat.mod_lt _ hP)).2
    have hsplit : ∑ j ∈ Finset.range k,
        ((if wordAt (tailFiveGhostWord m) ((r₂ + j) % (2 * m + 4)) then 1 else 0) +
         (if (r₂ + j) % (2 * m + 4) = 2 then 1 else 0)) =
        (∑ j ∈ Finset.range k, if wordAt (tailFiveGhostWord m) ((r₂ + j) % (2 * m + 4)) then 1 else 0) +
        (∑ j ∈ Finset.range k, if (r₂ + j) % (2 * m + 4) = 2 then 1 else 0) :=
      Finset.sum_add_distrib
    have hhit := mod_range_at_most_one_hit (2 * m + 4) k r₂ 2 hk hP
    have hterm : ∑ j ∈ Finset.range k,
        (if bitAt (altWord (m + 2)) (r₂ + j) then 1 else 0) ≤
        (∑ j ∈ Finset.range k, if bitAt (tailFiveGhostWord m) (r₂ + j) then 1 else 0) + 1 := by
      have hA_eq : ∑ j ∈ Finset.range k, (if bitAt (altWord (m + 2)) (r₂ + j) then 1 else 0) =
          ∑ j ∈ Finset.range k, if wordAt (altWord (m + 2)) ((r₂ + j) % (2 * m + 4)) then 1 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [bitAt_eq_wordAt_mod _ (by omega), hlenA]
      have hT_eq : ∑ j ∈ Finset.range k, (if bitAt (tailFiveGhostWord m) (r₂ + j) then 1 else 0) =
          ∑ j ∈ Finset.range k, if wordAt (tailFiveGhostWord m) ((r₂ + j) % (2 * m + 4)) then 1 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [bitAt_eq_wordAt_mod _ (by omega), hlenT]
      omega
    exact hterm
  have h3 := altWord_spanWeight_diff_le_one m k r₁ r₂
  omega

/-! ## 4. Concrete `> 2^27` `no-00` Long-Residence Witness (`175,530,363`, `L = 60`) & Barrier `B-73` -/

/-- Exact 60-step Collatz shortcut trace of `175,530,363 > 2^27` (`L = 60` consecutive steps
staying strictly inside `no-00` and linear `Δ_k ≤ 2`). -/
def seed175m : ℕ := 175530363

private def shortcutNext (x : ℕ) : ℕ :=
  if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

private def shortcutPrefix (x : ℕ) : ℕ → List Bool
  | 0 => []
  | k + 1 => (decide (x % 2 = 1)) :: shortcutPrefix (shortcutNext x) k

private def checkNo00 : List Bool → Bool
  | false :: false :: _ => false
  | _ :: rest => checkNo00 rest
  | [] => true

private def checkLinearDeltaLe (w : List Bool) (d : ℕ) : Bool :=
  (List.range w.length).all fun k =>
    let counts := (List.range (w.length - k + 1)).map fun i =>
      shortcutOnes ((w.drop i).take k)
    (counts.foldl max 0) ≤ (counts.foldl min w.length) + d

theorem seed175m_long_residence_above_two_pow_27 :
    2 ^ 27 < seed175m ∧
    checkNo00 (shortcutPrefix seed175m 60) = true ∧
    checkLinearDeltaLe (shortcutPrefix seed175m 60) 2 = true := by
  decide

/-- **Barrier `B-73` (`circular_delta_two_single_seed_sparsity_barrier`):**
for **every** `m ≥ 12`, `tailFiveGhostWord m = 1000(10)^m` (`S = 2m + 4, A = m + 1`) satisfies:
1. `2 ^ 27 < cycleDen w_m` and `3 ^ A < 2 ^ S`,
2. Circular window imbalance `Δ_k(w_m) ≤ 2` across **all** windows `k ≤ S` and cyclic offsets,
3. `¬ (cycleDen w_m ∣ shortcutWordDrift w_m)` (`ℤ[1/6]` ghost),
4. YET its `2`-adic Hensel cycle seed modulo `2^S` is **identically `5`** (`popcount = 2`,
   `bitLen = 3`): `(cycleDen w_m : ℤ) * 5 ≡ shortcutWordDrift w_m [ZMOD 2^S]`.
Paired with `2 ^ 27 < 175,530,363` sustaining `60` consecutive `no-00`, `Δ ≤ 2` steps. -/
theorem circular_delta_two_single_seed_sparsity_barrier (m : ℕ) (hm : 12 ≤ m) :
    2 ^ 27 < cycleDen (tailFiveGhostWord m) ∧
    3 ^ shortcutOnes (tailFiveGhostWord m) < 2 ^ (tailFiveGhostWord m).length ∧
    (∀ k r₁ r₂, k ≤ (tailFiveGhostWord m).length →
      spanWeight (bitAt (tailFiveGhostWord m)) k r₁ ≤
        spanWeight (bitAt (tailFiveGhostWord m)) k r₂ + 2) ∧
    ¬ (cycleDen (tailFiveGhostWord m) ∣ shortcutWordDrift (tailFiveGhostWord m)) ∧
    ((2 : ℤ) ^ (tailFiveGhostWord m).length ∣
      (cycleDen (tailFiveGhostWord m) : ℤ) * 5 - (shortcutWordDrift (tailFiveGhostWord m) : ℤ)) := by
  have hm1 : 1 ≤ m := by omega
  have h12 : 2 ^ 27 < cycleDen (tailFiveGhostWord 12) := by decide
  have hmono : cycleDen (tailFiveGhostWord 12) ≤ cycleDen (tailFiveGhostWord m) := by
    unfold cycleDen
    rw [tailFiveGhostWord_length, tailFiveGhostWord_length,
      tailFiveGhostWord_shortcutOnes, tailFiveGhostWord_shortcutOnes]
    -- Show `2^(2*12+4) - 3^(12+1) ≤ 2^(2*m+4) - 3^(m+1)` via `m = 12 + d`:
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep : 2 ^ (2 * (12 + d) + 4) - 3 ^ (12 + d + 1) ≤
          2 ^ (2 * (12 + (d + 1)) + 4) - 3 ^ (12 + (d + 1) + 1) := by
        have h3lt : 3 ^ (12 + d + 1) < 2 ^ (2 * (12 + d) + 4) := by
          have hgt := tailFiveGhostWord_den_gt (12 + d) (by omega)
          unfold cycleDen at hgt
          rw [tailFiveGhostWord_length, tailFiveGhostWord_shortcutOnes] at hgt
          omega
        have h2eq : 2 ^ (2 * (12 + (d + 1)) + 4) = 4 * 2 ^ (2 * (12 + d) + 4) := by
          rw [show 2 * (12 + (d + 1)) + 4 = (2 * (12 + d) + 4) + 2 by omega, pow_add]; ring
        have h3eq : 3 ^ (12 + (d + 1) + 1) = 3 * 3 ^ (12 + d + 1) := by
          rw [show 12 + (d + 1) + 1 = (12 + d + 1) + 1 by omega, pow_succ']
        omega
      exact le_trans (ih (by omega) (by omega)) hstep
  refine ⟨lt_of_lt_of_le h12 hmono, ?_, ?_, tailFiveGhostWord_den_not_dvd_drift m hm1, ?_⟩
  · have hgt := tailFiveGhostWord_den_gt m hm1
    unfold cycleDen at hgt
    omega
  · intro k r₁ r₂ hk
    rw [tailFiveGhostWord_length] at hk
    exact tailFiveGhostWord_delta_le_two m k r₁ r₂ hk
  · rw [tailFiveGhostWord_length]
    exact tailFiveGhostWord_hensel_seed_five m hm1

end CollatzSynthesis.CircularDeltaTwoSparseSeedBarrier

#print axioms CollatzSynthesis.CircularDeltaTwoSparseSeedBarrier.no_double_zero_stays_ge_three
#print axioms CollatzSynthesis.CircularDeltaTwoSparseSeedBarrier.cycle_min_shifted_drift_two_pow_mul
#print axioms CollatzSynthesis.CircularDeltaTwoSparseSeedBarrier.tailFiveGhostWord_hensel_seed_five
#print axioms CollatzSynthesis.CircularDeltaTwoSparseSeedBarrier.tailFiveGhostWord_delta_le_two
#print axioms CollatzSynthesis.CircularDeltaTwoSparseSeedBarrier.seed175m_long_residence_above_two_pow_27
#print axioms CollatzSynthesis.CircularDeltaTwoSparseSeedBarrier.circular_delta_two_single_seed_sparsity_barrier
