import CollatzLean.EffectiveMeasureHierarchy
import CollatzLean.ExcursionCascade26
import CollatzAnalytic.TwoLogMeasure

/-!
# Phase 40E: the cycle results without Rhin's hypothesis

`scaledRhinForm23_unconditional` (Phase 40D) is fed into the Mathlib-free main library. Every
statement here has no hypothesis beyond the ones displayed.
-/

namespace CollatzAnalytic

open CollatzLean

/-- The main library's `ScaledRhinForm23`, proved. -/
theorem scaledRhinForm23_main : CollatzLean.ScaledRhinForm23 (11801 ^ 28) 85 :=
  scaledRhinForm23_unconditional

/-- `EffectiveLaurent23` holds. -/
theorem effectiveLaurent23_unconditional : EffectiveLaurent23 :=
  scaledRhinForm_implies_laurent (11801 ^ 28) 85 28 (Nat.le_refl _) (by decide)
    scaledRhinForm23_main

/-- **No nontrivial Collatz cycle has a single circuit** (Steiner's theorem). -/
theorem no_nontrivial_one_circuit_cycles : NoNontrivialOneCircuitCycles :=
  laurent_implies_no_nontrivial_one_circuit effectiveLaurent23_unconditional

/-- **No nontrivial Collatz cycle has at most `18` circuits.** -/
theorem no_nontrivial_cycles_le_eighteen_circuits (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hlen : cs.length ≤ 18) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n) : n = 1 ∨ n = 2 ∨ n = 4 :=
  scaledRhinForm_implies_no_nontrivial_le_eighteen_circuits (11801 ^ 28) 85 28 (Nat.le_refl _)
    (by decide) scaledRhinForm23_main cs n hne hlen hn hv hcyc

/-- **No nontrivial Collatz cycle has at most `26` circuits** (Phase 47 two-tier excursion
    staircase + three-tier `Meff_26 = 2,147,483,664` squeeze + `2^27` sieve, unconditional). -/
theorem no_nontrivial_cycles_le_twenty_six_circuits (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hlen : cs.length ≤ 26) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n) : n = 1 ∨ n = 2 ∨ n = 4 :=
  CollatzLean.scaledRhinForm_implies_no_nontrivial_le_twenty_six_circuits (11801 ^ 28) 85 28
    (Nat.le_refl _) (by decide) scaledRhinForm23_main cs n hne hlen hn hv hcyc

/-- **Finiteness for every circuit count `m`:** explicit bounds on any nontrivial cycle. -/
theorem cycle_bounds_for_every_m (cs : List (Nat × Nat)) (x₀ : Nat)
    (hne : cs ≠ []) (hx₀ : 1 ≤ x₀)
    (hv : ValidCircuits cs x₀) (hcyc : iterShortcut (totalStepsCircuits cs) x₀ = x₀)
    (hnontriv : ¬ (x₀ = 1 ∨ x₀ = 2 ∨ x₀ = 4)) :
    totalOddCircuits cs < 2 ^ (2 * cs.length + 32) ∧
    totalStepsCircuits cs < cs.length + 2 * 2 ^ (2 * cs.length + 32) ∧
    x₀ < 2 ^ (2 ^ cs.length * (2 * cs.length + 33 + 30 * (2 * cs.length + 33) ^ 2)) :=
  laurent_implies_finiteness_for_every_m effectiveLaurent23_unconditional cs x₀ hne hx₀ hv hcyc
    hnontriv

end CollatzAnalytic
