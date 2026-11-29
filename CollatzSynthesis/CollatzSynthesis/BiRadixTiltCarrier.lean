/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.BiRadixState
import CollatzLean.NegativeCycles

/-!
# `BiRadixCarrySystem` tilt carrier: the tilt forgets the sign of the `+1` (barrier `B-42`)

Phase 73, Track B. The carrier `BiRadixState` has a tilt `tilt2` (reduction of the binary fibre
to `𝔽₂[X]`) and an untilt `untilt2` (`θ`, evaluation at `X = 2`). This file records what the tilt
can and cannot see of one Collatz step.

The Breuil–Kisin lift of the odd step `n ↦ q n ± 1` is the polynomial `(X + 1) · binPoly n ± 1`
(for `q = 3`). Its two images are:

* under `θ` (`eval 2`): the integers `3 n + 1` and `3 n - 1` (`theta_stepPoly_plus`,
  `theta_stepPoly_minus`), which differ;
* under the tilt (`modTwoPoly`): the **same** polynomial (`tilt_stepPoly_sign_blind`), because
  `-1 = 1` in `𝔽₂`.

**Barrier `B-42` (`tilt_fibre_sign_blind_barrier`).** For every predicate `P` on `𝔽₂[X]`, `P`
holds on the tilt of every `+1` step iff it holds on the tilt of every `-1` step, and the `-1` map
has the nontrivial cycle through `5`. So no law stated on the tilt fibre alone separates `3n + 1`
from `3n - 1` (the `+1`/`-1` foil): any cycle exclusion built only from tilted steps also applies
to `3n - 1`, which has cycles. The sign is visible only after `θ`, that is, in the integral
(untilted) fibre.

**Ring level, lab only.** The lab `simulations/discovery/biradix_tilt_carrier_lab.py` also finds
that the `θ`-image of the tilt-defect sum around a cycle is integral exactly when
`(2^S - 3^A) ∣ wordC` (0 mismatches over 225 primitive words with `S ≤ 10`), and that the
finite-support (Teichmüller) datum adds only the sign `D > 0`. Those are the content of `B-30` and
of `3^A < 2^S` in `nontrivial_cycle_profile`; they are not restated here.

**Scope.** A barrier. The tilt is a lossy view; nothing here excludes a cycle.
-/

namespace CollatzSynthesis

open Polynomial CollatzLean

noncomputable section

/-- Breuil–Kisin lift of the odd step `n ↦ 3 n + 1`. -/
def stepPolyPlus (n : ℕ) : Polynomial ℤ := (X + 1) * binPoly n + 1

/-- Breuil–Kisin lift of the odd step `n ↦ 3 n - 1`. -/
def stepPolyMinus (n : ℕ) : Polynomial ℤ := (X + 1) * binPoly n - 1

/-- `θ` of the `+1` step is `3 n + 1`. -/
theorem theta_stepPoly_plus (n : ℕ) : (stepPolyPlus n).eval 2 = 3 * (n : ℤ) + 1 := by
  unfold stepPolyPlus
  simp only [eval_add, eval_mul, eval_X, eval_one, eval_two_binPoly]
  ring

/-- `θ` of the `-1` step is `3 n - 1`. -/
theorem theta_stepPoly_minus (n : ℕ) : (stepPolyMinus n).eval 2 = 3 * (n : ℤ) - 1 := by
  unfold stepPolyMinus
  simp only [eval_sub, eval_add, eval_mul, eval_X, eval_one, eval_two_binPoly]
  ring

/-- `θ` separates the two steps: their images differ by `2`. -/
theorem theta_separates_sign (n : ℕ) :
    (stepPolyPlus n).eval 2 - (stepPolyMinus n).eval 2 = 2 := by
  rw [theta_stepPoly_plus, theta_stepPoly_minus]
  ring

private theorem modTwoPoly_two : modTwoPoly (2 : Polynomial ℤ) = 0 := by
  have h : (2 : Polynomial ℤ) = C 2 := by simp
  rw [h]
  unfold modTwoPoly
  rw [Polynomial.coe_mapRingHom, Polynomial.map_C]
  have h2 : (Int.castRingHom (ZMod 2)) 2 = 0 := by decide
  rw [h2, map_zero]

/-- **The tilt is sign-blind.** The `+1` and `-1` steps have the same tilt in `𝔽₂[X]`. -/
theorem tilt_stepPoly_sign_blind (n : ℕ) :
    modTwoPoly (stepPolyPlus n) = modTwoPoly (stepPolyMinus n) := by
  have e : stepPolyPlus n = stepPolyMinus n + 2 := by
    unfold stepPolyPlus stepPolyMinus
    ring
  rw [e, map_add, modTwoPoly_two, add_zero]

/-- **Barrier `B-42`.** Every predicate on the tilt fibre that holds on the tilt of every `+1`
step holds on the tilt of every `-1` step, and conversely; and the `-1` map has the nontrivial
cycle through `5`. So no tilt-only law separates `3n + 1` from `3n - 1`. -/
theorem tilt_fibre_sign_blind_barrier :
    (∀ P : Polynomial (ZMod 2) → Prop,
      (∀ n, P (modTwoPoly (stepPolyPlus n))) ↔ (∀ n, P (modTwoPoly (stepPolyMinus n)))) ∧
    (∀ n, (stepPolyPlus n).eval 2 ≠ (stepPolyMinus n).eval 2) ∧
    (iterCollatzMinus 5 5 = 5 ∧ ∀ p, 1 ≤ p → p < 5 → iterCollatzMinus p 5 ≠ 5) := by
  refine ⟨fun P => ⟨fun h n => ?_, fun h n => ?_⟩, fun n hn => ?_, minus_cycle_at_5⟩
  · rw [← tilt_stepPoly_sign_blind]
    exact h n
  · rw [tilt_stepPoly_sign_blind]
    exact h n
  · have := theta_separates_sign n
    rw [hn, sub_self] at this
    norm_num at this

/-- The tilt of the `+1` step is the tilt of the carrier's binary fibre after the step: on the
carrier, `tilt2` of a state's `(X + 1)`-lift plus one is the sign-blind step. -/
theorem tilt_stepPoly_plus_eq_carrier (n : ℕ) :
    modTwoPoly (stepPolyPlus n) =
      modTwoPoly ((X + 1) * (BiRadixState.ofNat n).binaryFibre + 1) := by
  unfold stepPolyPlus
  rw [(BiRadixState.ofNat_coherent n).binary, BiRadixState.value_ofNat]

/-- Non-vacuity above `2^27`: at `n = 2^28 + 1` the two steps have the same tilt and different
`θ`-images (`3n + 1` and `3n - 1`). -/
example : 2 ^ 27 < 2 ^ 28 + 1 ∧
    modTwoPoly (stepPolyPlus (2 ^ 28 + 1)) = modTwoPoly (stepPolyMinus (2 ^ 28 + 1)) ∧
    (stepPolyPlus (2 ^ 28 + 1)).eval 2 = 3 * (2 ^ 28 + 1) + 1 ∧
    (stepPolyMinus (2 ^ 28 + 1)).eval 2 = 3 * (2 ^ 28 + 1) - 1 := by
  refine ⟨by decide, tilt_stepPoly_sign_blind _, ?_, ?_⟩
  · rw [theta_stepPoly_plus]; push_cast
  · rw [theta_stepPoly_minus]; push_cast

end

end CollatzSynthesis

#print axioms CollatzSynthesis.theta_separates_sign
#print axioms CollatzSynthesis.tilt_stepPoly_sign_blind
#print axioms CollatzSynthesis.tilt_fibre_sign_blind_barrier
#print axioms CollatzSynthesis.tilt_stepPoly_plus_eq_carrier
