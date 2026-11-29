import CollatzLean.GenAffineStep
import CollatzLean.ExcursionEnvelopeObject
import CollatzLean.NegativeCycles
import CollatzSynthesis.AdelicLieCrossRatio
import CollatzSynthesis.CarryWangSystemV6

/-!
# Phase 66 (C4): machine-checked kill-switch audit of the `BiRadixCarrySystem` v7 pilot

The mandatory four-foil gate (`collatz-kill-switches`) is recorded here as one `Prop`-valued
structure with a field per foil. Each field names the cone law that **breaks** on that foil:

| Foil | Law that breaks | Where |
|---|---|---|
| `3n - 1` (5, 17) | `OverflowLaws.mod4_drop`; ratio sign `3^A < 2^S` reverses | Object #1; Object #7 |
| ghost `-5/7` | integrality `D ∣ wordC` | word-level objects #2–#5 |
| `5n + 1` (13) | `OverflowLaws.mod4_drop`; slope `3 < 4 < 5` | Object #1; Object #7 |
| density-1 blindness | none needed: every law is `∀`-quantified pointwise | all |

`cone_separates_all_four_foils` proves the audit. It certifies that the bundles are sensitive to
each foil; it does **not** show that any bundle excludes cycles.
-/

namespace CollatzSynthesis

open CollatzLean CollatzAnalytic.TwoSwapCutRotation

/-- Four-foil audit of the v7 pilot bundles (`OverflowLaws`, `ExcursionEnvelopeLaws`). -/
structure ConeKillSwitchAudit : Prop where
  /-- Foil 1: the Object #1 bundle is uninhabited at `3n - 1`; the genuine `3n - 1` cycles
      through `5` and `17` exist and every `3n - 1` cycle has the **reversed** ratio sign. -/
  minus_one :
    ¬ OverflowLaws 3 true ∧
    iterCollatzMinus 5 5 = 5 ∧ iterCollatzMinus 18 17 = 17 ∧
    ∀ n p : ℕ, 1 ≤ n → 1 ≤ p → iterCollatzMinus p n = n →
      2 ^ minusEvenSteps p n < 3 ^ minusOddSteps p n
  /-- Foil 2: the ghost word of `-5/7` fails integrality, and allowing `2`- and `3`-power
      denominators (`ℤ[1/6]`) never rescues a non-integer cycle. -/
  ghost :
    (¬ ((2 : ℤ) ^ 4 -
        (3 : ℤ) ^ onesTotal 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57) ∣
      (wordC 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57 : ℤ)) ∧
    ∀ S A : ℕ, 1 ≤ S → 1 ≤ A → ∀ C : ℤ,
      (∃ a b : ℕ, ((2 : ℤ) ^ S - (3 : ℤ) ^ A) ∣ (2 : ℤ) ^ a * (3 : ℤ) ^ b * C) ↔
        ((2 : ℤ) ^ S - (3 : ℤ) ^ A) ∣ C
  /-- Foil 3: the Object #1 bundle is uninhabited at `5n + 1`, whose cycle through `13`
      exists; the slope condition `q < 4` holds for `3` and fails for `5`. -/
  five :
    ¬ OverflowLaws 5 false ∧ iterGenSyr 5 false 3 13 = 13 ∧ (3 < 4 ∧ ¬ 5 < 4)
  /-- Foil 4: both pilot bundles are inhabited at `3n + 1` with every field quantified over
      all `n` (no almost-everywhere statement is used). -/
  pointwise : OverflowLaws 3 false ∧ ExcursionEnvelopeLaws (2 ^ 28)

/-- **The pilot bundles pass all four kill switches.** -/
theorem cone_separates_all_four_foils : ConeKillSwitchAudit where
  minus_one :=
    ⟨not_overflowLaws_three_minus, minus_cycle_at_5.1, minus_cycle_at_17.1,
      fun n p hn hp hcyc => minus_cycle_reversed_ratio_bound n p hn hp hcyc⟩
  ghost :=
    ⟨bridge2_ghost_five_sevenths_foil.2.2.2.2.1,
      fun _ _ hS hA C => s_int_inv_six_cycle_iff_integer_cycle hS hA C⟩
  five := ⟨not_overflowLaws_five_plus, genSyr_foil_cycles.2, by decide, by decide⟩
  pointwise := ⟨overflowLaws_three_plus, excursionEnvelopeLaws_two_pow_28⟩

end CollatzSynthesis
