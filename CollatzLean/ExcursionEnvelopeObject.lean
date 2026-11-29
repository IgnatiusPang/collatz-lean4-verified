import CollatzLean.SieveFloor28

namespace CollatzLean

/-!
# Phase 66 (C2): Object #7 — the excursion envelope (size object)

Barriers `B-30`, `B-31` and `B-33` show that residue-only information about a cycle is exhausted;
the live direction is **size**. The size laws were scattered over the cascade files. This module
gives them one home with named fields.

* `chain_succ_monomial_bound` (new): along **any** valid circuit chain,
  `2^A * (x_end + 1) ≤ 3^A * (x_start + 1)`.
* `cycle_start_envelope` (new): in a closed chain started at `x`, the vertex reached after any
  valid prefix with `A'` odd steps satisfies `2^A' * (x' + 1) ≤ 3^A' * (x + 1)` — every circuit
  start is bounded by an explicit multiple of the starting vertex (in particular of the minimum).
* `structure ExcursionEnvelopeLaws (X) : Prop`: `floor`, `ratio`, `squeeze`, `chain_rise`,
  `odd_sum_cap`, `pairs_cap`.
* `excursionEnvelopeLaws_of_sieveFloor` and the kernel-certified instance
  `excursionEnvelopeLaws_two_pow_28`.

**Scope:** every field restates a theorem already in the library (Simons–de Weger, Hercher);
only the two chain-envelope statements are new, and they are elementary. Nothing here excludes a
cycle beyond what the cascade files already prove.
-/

/-- **Chain envelope (`chain_succ_monomial_bound`):** along any valid circuit chain,
    `2^A * (x_end + 1) ≤ 3^A * (x + 1)`. -/
theorem chain_succ_monomial_bound (cs : List (Nat × Nat)) (x : Nat) (hv : ValidCircuits cs x) :
    2 ^ totalOddCircuits cs * (iterShortcut (totalStepsCircuits cs) x + 1) ≤
      3 ^ totalOddCircuits cs * (x + 1) := by
  induction cs generalizing x with
  | nil => simp [totalOddCircuits, totalStepsCircuits, iterShortcut]
  | cons ab rest ih =>
    obtain ⟨a, b⟩ := ab
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    have h1 := one_circuit_succ_monomial_bound a b x ha hb hodd heven
    have h2 := ih (iterShortcut (a + b) x) hrest
    simp only [totalOddCircuits, totalStepsCircuits]
    rw [iterShortcut_add (a + b) (totalStepsCircuits rest) x, Nat.pow_add, Nat.pow_add]
    calc 2 ^ a * 2 ^ totalOddCircuits rest *
            (iterShortcut (totalStepsCircuits rest) (iterShortcut (a + b) x) + 1)
        = 2 ^ a * (2 ^ totalOddCircuits rest *
            (iterShortcut (totalStepsCircuits rest) (iterShortcut (a + b) x) + 1)) :=
          Nat.mul_assoc _ _ _
      _ ≤ 2 ^ a * (3 ^ totalOddCircuits rest * (iterShortcut (a + b) x + 1)) :=
          Nat.mul_le_mul_left _ h2
      _ = 3 ^ totalOddCircuits rest * (2 ^ a * (iterShortcut (a + b) x + 1)) :=
          Nat.mul_left_comm _ _ _
      _ ≤ 3 ^ totalOddCircuits rest * (3 ^ a * (x + 1)) := Nat.mul_le_mul_left _ h1
      _ = 3 ^ a * 3 ^ totalOddCircuits rest * (x + 1) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ totalOddCircuits rest)]

private theorem validCircuits_append_left (p s : List (Nat × Nat)) (x : Nat)
    (hv : ValidCircuits (p ++ s) x) : ValidCircuits p x := by
  induction p generalizing x with
  | nil => trivial
  | cons ab rest ih =>
    obtain ⟨a, b⟩ := ab
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    exact ⟨ha, hb, hodd, heven, ih _ hrest⟩

/-- **Cycle start envelope (`cycle_start_envelope`):** split a valid chain as `p ++ s`; the
    vertex where `s` starts is bounded by `(3/2)^(odd steps of p)` times the start (shifted by
    one). Applied at the cycle minimum this bounds every circuit start of the cycle. -/
theorem cycle_start_envelope (p s : List (Nat × Nat)) (x : Nat)
    (hv : ValidCircuits (p ++ s) x) :
    2 ^ totalOddCircuits p * (iterShortcut (totalStepsCircuits p) x + 1) ≤
      3 ^ totalOddCircuits p * (x + 1) :=
  chain_succ_monomial_bound p x (validCircuits_append_left p s x hv)

/-- **Object #7 law bundle (`ExcursionEnvelopeLaws`)** at verified floor `X`. -/
structure ExcursionEnvelopeLaws (X : Nat) : Prop where
  /-- Every circuit start of a nontrivial closed chain lies above the floor. -/
  floor : ∀ (cs : List (Nat × Nat)) (x : Nat), cs ≠ [] → 1 ≤ x → ValidCircuits cs x →
    iterShortcut (totalStepsCircuits cs) x = x → ¬ (x = 1 ∨ x = 2 ∨ x = 4) →
    AllStartsGe (X + 1) cs x ∧ X + 1 ≤ x
  /-- Ratio sign: a nontrivial cycle has `3^A < 2^S` (reversed for `3n - 1`). -/
  ratio : ∀ (cs : List (Nat × Nat)) (x : Nat), cs ≠ [] → 1 ≤ x → ValidCircuits cs x →
    iterShortcut (totalStepsCircuits cs) x = x → ¬ (x = 1 ∨ x = 2 ∨ x = 4) →
    3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs
  /-- Simons–de Weger squeeze at the floor. -/
  squeeze : ∀ (cs : List (Nat × Nat)) (x : Nat), cs ≠ [] → cs.length ≤ X + 1 → 1 ≤ x →
    ValidCircuits cs x → iterShortcut (totalStepsCircuits cs) x = x →
    ¬ (x = 1 ∨ x = 2 ∨ x = 4) →
    2 ^ totalStepsCircuits cs * (X + 2 - cs.length) ≤ 3 ^ totalOddCircuits cs * (X + 2)
  /-- Chain envelope. -/
  chain_rise : ∀ (cs : List (Nat × Nat)) (x : Nat), ValidCircuits cs x →
    2 ^ totalOddCircuits cs * (iterShortcut (totalStepsCircuits cs) x + 1) ≤
      3 ^ totalOddCircuits cs * (x + 1)
  /-- Single-circuit excursion cap on the total odd-step count. -/
  odd_sum_cap : ∀ (K a_max : Nat) (cs : List (Nat × Nat)) (x_min : Nat), K ≤ a_max + 2 →
    x_min + 1 < 2 ^ K → ValidCircuits cs x_min → AllLowOddLe K a_max cs x_min →
    totalOddCircuits cs ≤
      (cs.length - countHighK K cs x_min) * a_max +
        highExcursionCapK a_max (countHighK K cs x_min)
  /-- Two-rise (`AllPairs` chain) cap on the total odd-step count. -/
  pairs_cap : ∀ (ch : ChainSpec) (k0 : Nat) (cap : List Nat), AllPairsChainValid ch → 1 ≤ k0 →
    checkEnvCapStruct ch k0 cap = true →
    ∀ (cs : List (Nat × Nat)) (x₀ : Nat), cs ≠ [] → cs.length ≤ cap.length → 1 ≤ x₀ →
      ValidCircuits cs x₀ → iterShortcut (totalStepsCircuits cs) x₀ = x₀ →
      countHighK k0 cs x₀ < cs.length →
      totalOddCircuits cs ≤
        (cs.length - countHighK k0 cs x₀ - 1) * (k0 - 1) + cap.getD (countHighK k0 cs x₀) 0

/-- Any verified sieve floor yields the size object. -/
theorem excursionEnvelopeLaws_of_sieveFloor (X : Nat) (hfloor : SieveFloor X) :
    ExcursionEnvelopeLaws X where
  floor := fun cs x hne hx hv hcyc hnt =>
    sieveFloor_circuits_allStartsGe X hfloor cs x hne hx hv hcyc hnt
  ratio := fun cs x hne hx hv hcyc hnt =>
    (simons_de_weger_m_circuit_sandwich cs x hne hx hv hcyc hnt).1
  squeeze := by
    intro cs x hne hlen hx hv hcyc hnt
    obtain ⟨hge, _⟩ := sieveFloor_circuits_allStartsGe X hfloor cs x hne hx hv hcyc hnt
    have h := (m_circuit_vertex_squeeze (X + 1) cs x hne (by omega) hlen hx hge hv hcyc hnt).2.2.1
    have e : X + 1 + 1 = X + 2 := rfl
    rw [e] at h
    exact h
  chain_rise := chain_succ_monomial_bound
  odd_sum_cap := fun K a_max cs x_min hK hx hv hlow =>
    cycle_odd_sum_le_highExcursionCapK K a_max cs x_min hK hx hv hlow
  pairs_cap := fun ch k0 cap hvalid hk0 hchk cs x₀ hne hlen hx hv hcyc hlow =>
    cycle_odd_sum_le_envCap ch k0 cap hvalid hk0 hchk cs x₀ hne hlen hx hv hcyc hlow

/-- **The kernel-certified instance at `X = 2^28`.** -/
theorem excursionEnvelopeLaws_two_pow_28 : ExcursionEnvelopeLaws (2 ^ 28) :=
  excursionEnvelopeLaws_of_sieveFloor (2 ^ 28) sieveFloor_two_pow_28

/-- **Non-vacuity above `2^27`:** the chain envelope applies to the one-circuit chain
    `[(1, 1)]` from `x = 2^28 + 1` (one odd step, one halving), a vertex above the old floor. -/
example :
    2 ^ 27 < 2 ^ 28 + 1 ∧
    2 ^ 1 * (iterShortcut 2 (2 ^ 28 + 1) + 1) ≤ 3 ^ 1 * (2 ^ 28 + 1 + 1) := by
  refine ⟨by decide, ?_⟩
  have hv : ValidCircuits [(1, 1)] (2 ^ 28 + 1) := by
    simp [ValidCircuits, AllOddSteps, AllEvenSteps, iterShortcut, shortcutStep]
  simpa [totalOddCircuits, totalStepsCircuits] using
    excursionEnvelopeLaws_two_pow_28.chain_rise [(1, 1)] (2 ^ 28 + 1) hv

end CollatzLean
