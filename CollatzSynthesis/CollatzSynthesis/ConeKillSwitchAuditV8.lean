import CollatzLean.GenAffineStepOddD
import CollatzSynthesis.ConeKillSwitchAudit

/-!
# Phase 68: fifth audit case — the odd-shift foil `3n + 13`

`ConeKillSwitchAudit` records, for each of the four foils, a law of the pilot bundles that
**breaks** on that foil. Wall 7 (`CollatzLean/GenAffineStepOddD.lean`) found a map on which the
Object #1 bundle does **not** break: `OverflowLawsD 3 d false` is inhabited for every
`d ≡ 1 (mod 12)`, and `3n + 13` has primitive cycles (through `211` and `131`).

| Foil | Object #1 bundle | Law that breaks | Where |
|---|---|---|---|
| `3n + 13` (211, 131) | **holds** (blind) | integrality `D ∣ C`: `13 ∤ 211` | word-level objects #2–#5 |

So a cycle-exclusion argument that uses only the Object #1 laws (affine step, window transfer,
`mod4_drop`, `mersenne_shield`) proves nothing: it would apply verbatim to `3n + 13`. The law
that separates `d = 1` from `d = 13` is integrality: by `primitive_cycle_shift_dvd` a primitive
cycle of `q n + d` forces `d ∣ 2^S - q^k`, and the `211` cycle is the rational `3n + 1` ghost
`211 / 13`.

**Scope:** an audit record. Nothing here excludes a cycle. The generalised `mod4_drop` field
starts above the scaled fixed point `n = d`; with a different threshold convention the bundle
could fail at `d = 13`, which is why this is an audit case and not a ledger barrier row.
-/

namespace CollatzSynthesis

open CollatzLean

/-- Fifth audit case: the odd-shift foil `3n + 13`. -/
structure OddShiftFoil : Prop where
  /-- The Object #1 bundle is inhabited at `3n + 13`: it does not see this foil. -/
  object_one_blind : OverflowLawsD 3 13 false
  /-- The blindness is uniform: the bundle holds at every `d ≡ 1 (mod 12)`. -/
  blind_family : ∀ d : ℕ, d % 12 = 1 → OverflowLawsD 3 d false
  /-- `3n + 13` has primitive cycles through `211` (5 odd steps) and `131` (15 odd steps). -/
  cycles : IsPrimitiveCycleD 3 13 false 5 211 ∧ IsPrimitiveCycleD 3 13 false 15 131
  /-- The law that breaks: the `211` cycle has `D = 2^8 - 3^5 = 13` and word numerator
      `C = 211`, and `13 ∤ 211`; it is the non-integer `3n + 1` ghost `211 / 13`. -/
  integrality_breaks :
    2 ^ genValSumD 3 13 false 5 211 - 3 ^ 5 = 13 ∧ genDriftD 3 13 false 5 211 = 211 ∧
      ¬ 13 ∣ genDriftD 3 13 false 5 211
  /-- Uniform form: a cycle of `q n + d` through a point coprime to `d` forces
      `d ∣ 2^S - q^k`, so every primitive odd-shift cycle is a ghost with denominator `d`. -/
  primitive_is_ghost : ∀ q d k n : ℕ, Nat.gcd n d = 1 → iterGenSyrD q d false k n = n →
    d ∣ 2 ^ genValSumD q d false k n - q ^ k
  /-- Control: at `d = 1` the general bundle is the pilot bundle, and the Syracuse step has no
      fixed point other than `1`. -/
  control : OverflowLawsD 3 1 false ∧ ∀ n : ℕ, genSyrStepD 3 1 false n = n → n = 1

/-- **The odd-shift foil is recorded: Object #1 is blind to `3n + 13`, integrality is not.** -/
theorem oddShiftFoil_thirteen : OddShiftFoil where
  object_one_blind := overflowLawsD_three_plus_of_mod_twelve 13 (by decide)
  blind_family := overflowLawsD_three_plus_of_mod_twelve
  cycles := ⟨oddShift_regression.thirteen_blind_spot.2.1,
    oddShift_regression.thirteen_blind_spot.2.2⟩
  integrality_breaks := by
    refine ⟨?_, plus13_cycle_211.2.2, ?_⟩
    · rw [plus13_cycle_211.2.1]; decide
    · rw [plus13_cycle_211.2.2]; decide
  primitive_is_ghost := fun q d k n hcop hcyc => primitive_cycle_shift_dvd q d k n hcop hcyc
  control := ⟨overflowLawsD_three_plus_one, syracuse_fixed_point_eq_one⟩

/-- Five-case audit: the four foils of `ConeKillSwitchAudit` plus the odd-shift foil. -/
structure ConeKillSwitchAudit5 : Prop where
  /-- Foils 1–4 (`3n - 1`, ghost `-5/7`, `5n + 1`, density-1 blindness). -/
  four : ConeKillSwitchAudit
  /-- Case 5: `3n + 13`. -/
  odd_shift : OddShiftFoil

/-- **The pilot bundles against all five audit cases.** -/
theorem cone_audit_five_cases : ConeKillSwitchAudit5 :=
  ⟨cone_separates_all_four_foils, oddShiftFoil_thirteen⟩

/-- Non-vacuity above `2^27`: the blind bundle's `mod4_drop` field fires at `n = 2^27 + 1` for
    `3n + 13`, exactly as it does for `3n + 1`. -/
example : 2 ^ 27 < 2 ^ 27 + 1 ∧ genSyrStepD 3 13 false (2 ^ 27 + 1) < 2 ^ 27 + 1 ∧
    genSyrStepD 3 1 false (2 ^ 27 + 1) < 2 ^ 27 + 1 :=
  ⟨by decide,
    cone_audit_five_cases.odd_shift.object_one_blind.mod4_drop _ (by decide) (by decide),
    cone_audit_five_cases.odd_shift.control.1.mod4_drop _ (by decide) (by decide)⟩

#print axioms oddShiftFoil_thirteen
#print axioms cone_audit_five_cases

end CollatzSynthesis
