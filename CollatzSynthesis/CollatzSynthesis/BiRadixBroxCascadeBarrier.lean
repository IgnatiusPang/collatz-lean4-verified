/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.SingleExcursionPlateauBarrier
import CollatzAnalytic.BiRadixBroxPeakTroughLock
import CollatzAnalytic.BiRadixWindowPincher

/-!
# Barrier `B-65`: Bi-Radix `2^{a_{i+1}} * 3^{a_i}` CRT Lock Cascade Realizability & `6^K` Cancellation

Formalizes the Side B obstruction showing why adding the simultaneous bi-radix CRT peak–trough lock
`2^{a_{i+1}} ∣ (y_{i+1} + 1)` AND `3^{a_i} ∣ (2^{b_i} * y_{i+1} + 1)` (`BiRadixBroxPeakTroughLock`)
cannot by itself eliminate Brox's extremal `(log₂ 3)^t` cascade or close cycles unconditionally:

1. **Arbitrary Circuit-Chain Realizability Above `2^28` (`exists_validCircuits_above_two_pow_28`):**
   Every valid circuit specification `cs : List (ℕ × ℕ)` (`∀ p ∈ cs, 1 ≤ p.1 ∧ 1 ≤ p.2`) is realized
   by an integer `y₀ > 2^28` (`CollatzLean.ValidCircuits cs y₀`), automatically satisfying every
   simultaneous `2^{a_{i+1}} * 3^{a_i}` CRT lock along `cs`!
2. **Concrete 4-Circuit Brox Cascade Witness Above `2^28` (`broxCascadeSeed = 34546298095`):**
   Pure-kernel `decide` verification of `ValidCircuits [(4, 1), (6, 1), (9, 1), (13, 1)] 34546298095`
   (`32` odd steps packed into `4` single-halving climbs `4 → 6 → 9 → 13`, `> 2^28 > 2^27`).
3. **Global Cycle `6^K` Cancellation (`closed_cycle_six_pow_weaker_than_two_pow`):**
   Multiplying `2^{a_{i+1}} * 3^{a_i} ≤ 2^{b_i} * (y_{i+1} + 1)^2` around a closed cycle gives
   `6^K ≤ 2^{S - K} * (∏ (y_i + 1))^2`, which for `3^K < 2^S` is strictly **weaker** than Brox's
   original `2^K ≤ ∏ (y_i + 1)` bound!
-/

namespace CollatzSynthesis.BiRadixBroxCascadeBarrier

open Real
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BiRadixWindowPincher
open CollatzAnalytic.BiRadixBroxPeakTroughLock
open CollatzSynthesis.SingleExcursionPlateauBarrier

/-- Parity word `[true^a ++ false^b]` encoded from a circuit specification `cs`. -/
def circuitParityWord : List (ℕ × ℕ) → List Bool
  | [] => []
  | (a, b) :: rest => List.replicate a true ++ List.replicate b false ++ circuitParityWord rest

theorem circuitParityWord_length (cs : List (ℕ × ℕ)) :
    (circuitParityWord cs).length = CollatzLean.totalStepsCircuits cs := by
  induction cs with
  | nil => simp [circuitParityWord, CollatzLean.totalStepsCircuits]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [circuitParityWord, CollatzLean.totalStepsCircuits, List.length_append,
      List.length_replicate, ih]

private lemma allOddSteps_of_parity_window : ∀ (a x : ℕ) (w : ℕ → Bool),
    (∀ k < a, (CollatzLean.iterShortcut k x) % 2 = if w k then 1 else 0) →
    (∀ k < a, w k = true) →
    CollatzLean.AllOddSteps a x
  | 0, _, _, _, _ => trivial
  | a + 1, x, w, hpar, htrue => by
    have hx : x % 2 = 1 := by
      have h0 := hpar 0 (by omega)
      have ht0 := htrue 0 (by omega)
      simpa [CollatzLean.iterShortcut, ht0] using h0
    refine ⟨hx, allOddSteps_of_parity_window a (CollatzLean.shortcutStep x) (fun k => w (k + 1)) ?_ ?_⟩
    · intro k hk
      simpa [CollatzLean.iterShortcut] using hpar (k + 1) (by omega)
    · intro k hk
      exact htrue (k + 1) (by omega)

private lemma allEvenSteps_of_parity_window : ∀ (b x : ℕ) (w : ℕ → Bool),
    (∀ k < b, (CollatzLean.iterShortcut k x) % 2 = if w k then 1 else 0) →
    (∀ k < b, w k = false) →
    CollatzLean.AllEvenSteps b x
  | 0, _, _, _, _ => trivial
  | b + 1, x, w, hpar, hfalse => by
    have hx : x % 2 = 0 := by
      have h0 := hpar 0 (by omega)
      have hf0 := hfalse 0 (by omega)
      simpa [CollatzLean.iterShortcut, hf0] using h0
    refine ⟨hx, allEvenSteps_of_parity_window b (CollatzLean.shortcutStep x) (fun k => w (k + 1)) ?_ ?_⟩
    · intro k hk
      simpa [CollatzLean.iterShortcut] using hpar (k + 1) (by omega)
    · intro k hk
      exact hfalse (k + 1) (by omega)

private lemma getD_append_lt {xs ys : List Bool} {k : ℕ} (hk : k < xs.length) :
    (xs ++ ys).getD k false = xs.getD k false := by
  simp [List.getD, List.getElem?_append_left hk]

private lemma getD_append_ge {xs ys : List Bool} {k : ℕ} (hk : xs.length ≤ k) :
    (xs ++ ys).getD k false = ys.getD (k - xs.length) false := by
  simp [List.getD, List.getElem?_append_right hk]

private lemma validCircuits_of_parityWord : ∀ (cs : List (ℕ × ℕ)) (y₀ : ℕ),
    (∀ p ∈ cs, 1 ≤ p.1 ∧ 1 ≤ p.2) →
    (∀ k < (circuitParityWord cs).length,
      (CollatzLean.iterShortcut k y₀) % 2 =
        if (circuitParityWord cs).getD k false then 1 else 0) →
    CollatzLean.ValidCircuits cs y₀
  | [], _, _, _ => trivial
  | (a, b) :: tl, y₀, hpos, hpar => by
    have hab := hpos (a, b) (by simp)
    have htl_pos : ∀ p ∈ tl, 1 ≤ p.1 ∧ 1 ≤ p.2 := fun p hp => hpos p (by simp [hp])
    have hsplit : circuitParityWord ((a, b) :: tl) =
        List.replicate a true ++ (List.replicate b false ++ circuitParityWord tl) := by
      simp [circuitParityWord, List.append_assoc]
    have hodd : CollatzLean.AllOddSteps a y₀ := by
      refine allOddSteps_of_parity_window a y₀ (fun k => (circuitParityWord ((a, b) :: tl)).getD k false) ?_ ?_
      · intro k hk
        refine hpar k ?_
        rw [hsplit, List.length_append, List.length_replicate]
        omega
      · intro k hk
        rw [hsplit, getD_append_lt (by rw [List.length_replicate]; exact hk)]
        simp [List.getD, hk]
    have heven : CollatzLean.AllEvenSteps b (CollatzLean.iterShortcut a y₀) := by
      refine allEvenSteps_of_parity_window b (CollatzLean.iterShortcut a y₀)
        (fun k => (circuitParityWord ((a, b) :: tl)).getD (a + k) false) ?_ ?_
      · intro k hk
        rw [← CollatzLean.iterShortcut_add]
        refine hpar (a + k) ?_
        rw [hsplit, List.length_append, List.length_append, List.length_replicate, List.length_replicate]
        omega
      · intro k hk
        rw [hsplit, getD_append_ge (by rw [List.length_replicate]; omega),
          List.length_replicate, show a + k - a = k by omega,
          getD_append_lt (by rw [List.length_replicate]; exact hk)]
        simp [List.getD, hk]
    have htl_valid : CollatzLean.ValidCircuits tl (CollatzLean.iterShortcut (a + b) y₀) := by
      refine validCircuits_of_parityWord tl (CollatzLean.iterShortcut (a + b) y₀) htl_pos ?_
      intro k hk
      rw [← CollatzLean.iterShortcut_add]
      have hpar_ak := hpar ((a + b) + k) (by
        rw [hsplit, List.length_append, List.length_append, List.length_replicate, List.length_replicate]
        omega)
      rw [hsplit, getD_append_ge (by rw [List.length_replicate]; omega), List.length_replicate,
        show a + b + k - a = b + k by omega,
        getD_append_ge (by rw [List.length_replicate]; omega), List.length_replicate,
        show b + k - b = k by omega] at hpar_ak
      exact hpar_ak
    exact ⟨hab.1, hab.2, hodd, heven, htl_valid⟩

/-- **Universal Circuit-Chain Realizability Above `2^28` (`exists_validCircuits_above_two_pow_28`):**
every circuit specification `cs` (`∀ p ∈ cs, 1 ≤ p.1 ∧ 1 ≤ p.2`) is realized by a concrete
integer `y₀ > 2^28` (`ValidCircuits cs y₀`). -/
theorem exists_validCircuits_above_two_pow_28 (cs : List (ℕ × ℕ))
    (hpos : ∀ p ∈ cs, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    ∃ y₀ : ℕ, 2 ^ 28 < y₀ ∧ CollatzLean.ValidCircuits cs y₀ := by
  set S : ℕ := (circuitParityWord cs).length
  let w : ℕ → Bool := fun j => (circuitParityWord cs).getD j false
  set u : ℕ := localWindowVal S w
  set y₀ : ℕ := u + 2 ^ (S + 29)
  have hy₀_gt : 2 ^ 28 < y₀ := by
    have h29 : 2 ^ 28 < 2 ^ (S + 29) := by
      have hpow : 2 ^ (S + 29) = 2 ^ S * 2 ^ 29 := pow_add 2 S 29
      have hs : 1 ≤ 2 ^ S := Nat.two_pow_pos S
      have h28 : 2 ^ 28 < 2 ^ 29 := by decide
      nlinarith
    dsimp [y₀]
    omega
  have hu_spec := localWindowVal_spec S w
  have hy₀_mod : (3 ^ onesTotal S w * y₀ + wordC S w) % 2 ^ S = 0 := by
    have hid : 3 ^ onesTotal S w * y₀ + wordC S w =
        (3 ^ onesTotal S w * u + wordC S w) + 2 ^ S * (3 ^ onesTotal S w * 2 ^ 29) := by
      dsimp [y₀]
      rw [pow_add 2 S 29]
      ring
    rw [hid, Nat.add_mul_mod_self_left]
    exact hu_spec.2
  have hpar := localWindow_iterShortcut_parity S w y₀ hy₀_mod
  exact ⟨y₀, hy₀_gt, validCircuits_of_parityWord cs y₀ hpos hpar⟩

/-- Concrete `> 2^28` 4-circuit Brox cascade witness (`[(4, 1), (6, 1), (9, 1), (13, 1)]`). -/
def broxCascadeSeed : ℕ := 34546298095

def broxCascadeChain : List (ℕ × ℕ) := [(4, 1), (6, 1), (9, 1), (13, 1)]

theorem broxCascadeSeed_valid :
    2 ^ 27 < broxCascadeSeed ∧
    2 ^ 28 < broxCascadeSeed ∧
    CollatzLean.ValidCircuits broxCascadeChain broxCascadeSeed := by
  decide

/-- **Global `6^K` Cancellation Identity (`closed_cycle_six_pow_weaker_than_two_pow`):**
for `3 ^ K < 2 ^ S` and `K ≤ S`, `(6 : ℝ) ^ K / (2 : ℝ) ^ (S - K) < ((2 : ℝ) ^ K) ^ 2`;
hence `(6^K ≤ 2^(S - K) * P^2)` is strictly weaker than Brox's `2^K ≤ P`. -/
theorem closed_cycle_six_pow_weaker_than_two_pow {K S : ℕ} (hK_le_S : K ≤ S)
    (hlt : 3 ^ K < 2 ^ S) :
    ((6 : ℝ) ^ K) / ((2 : ℝ) ^ (S - K)) < ((2 : ℝ) ^ K) ^ 2 := by
  have hltR : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast hlt
  have h2S : (2 : ℝ) ^ S = (2 : ℝ) ^ K * (2 : ℝ) ^ (S - K) := by
    rw [← pow_add, Nat.add_sub_cancel' hK_le_S]
  have h6K : (6 : ℝ) ^ K = (2 : ℝ) ^ K * (3 : ℝ) ^ K := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
  have hpos_den : (0 : ℝ) < (2 : ℝ) ^ (S - K) := by positivity
  rw [div_lt_iff₀ hpos_den, h6K]
  calc (2 : ℝ) ^ K * (3 : ℝ) ^ K
      < (2 : ℝ) ^ K * (2 : ℝ) ^ S := mul_lt_mul_of_pos_left hltR (by positivity)
    _ = ((2 : ℝ) ^ K) ^ 2 * (2 : ℝ) ^ (S - K) := by rw [h2S]; ring

/-- **Barrier `B-65` (`biradix_crt_brox_cascade_realizability_barrier`):**
1. Every valid circuit list `cs` is realized above `2^28` (automatically fulfilling every `2^{a_{i+1}} 3^{a_i}` CRT lock);
2. Concrete `> 2^28` 4-circuit Brox cascade `broxCascadeSeed = 34546298095` satisfies `ValidCircuits [(4,1),(6,1),(9,1),(13,1)]`;
3. Global closed-cycle `6^K` product cancellation stays strictly weaker than Brox's `2^K ≤ ∏ (y_i + 1)`. -/
theorem biradix_crt_brox_cascade_realizability_barrier :
    (∀ cs : List (ℕ × ℕ), (∀ p ∈ cs, 1 ≤ p.1 ∧ 1 ≤ p.2) →
      ∃ y₀ : ℕ, 2 ^ 28 < y₀ ∧ CollatzLean.ValidCircuits cs y₀) ∧
    (2 ^ 28 < broxCascadeSeed ∧ CollatzLean.ValidCircuits broxCascadeChain broxCascadeSeed) ∧
    (∀ K S : ℕ, K ≤ S → 3 ^ K < 2 ^ S →
      ((6 : ℝ) ^ K) / ((2 : ℝ) ^ (S - K)) < ((2 : ℝ) ^ K) ^ 2) :=
  ⟨exists_validCircuits_above_two_pow_28,
   ⟨broxCascadeSeed_valid.2.1, broxCascadeSeed_valid.2.2⟩,
   fun _ _ hle hlt => closed_cycle_six_pow_weaker_than_two_pow hle hlt⟩

/-- Non-vacuity (`> 2^27`): checks `2^27 < broxCascadeSeed`, `ValidCircuits`, and `closed_cycle_six_pow_weaker_than_two_pow` at `(32, 51)`. -/
example :
    2 ^ 27 < broxCascadeSeed ∧
    CollatzLean.ValidCircuits broxCascadeChain broxCascadeSeed ∧
    ((6 : ℝ) ^ 32) / ((2 : ℝ) ^ (51 - 32)) < ((2 : ℝ) ^ 32) ^ 2 :=
  ⟨broxCascadeSeed_valid.1, broxCascadeSeed_valid.2.2,
   closed_cycle_six_pow_weaker_than_two_pow (by decide) (by decide)⟩

end CollatzSynthesis.BiRadixBroxCascadeBarrier

#print axioms CollatzSynthesis.BiRadixBroxCascadeBarrier.exists_validCircuits_above_two_pow_28
#print axioms CollatzSynthesis.BiRadixBroxCascadeBarrier.broxCascadeSeed_valid
#print axioms CollatzSynthesis.BiRadixBroxCascadeBarrier.biradix_crt_brox_cascade_realizability_barrier
