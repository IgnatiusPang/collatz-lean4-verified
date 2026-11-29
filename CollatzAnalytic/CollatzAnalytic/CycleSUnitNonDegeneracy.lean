import CollatzAnalytic.EffectiveMultiTermSUnit
import CollatzLean.SteinerGeneralCircuitVal

/-!
# Phase 65 (Track A3): sign-locked non-degeneracy of the grouped cycle `S`-unit equation

Barrier `B-26` (`corvaja_zannier_vanishing_subsum_barrier`) shows that abstract `{2, 3}` `S`-unit
sums of the size of a Collatz cycle equation can have vanishing subsums. The actual cycle equation
`∑_j 3^(A'_j) * 2^(P_j) * (3^(a_j) - 2^(a_j)) + x₀ * 3^A - x₀ * 2^S = 0`, grouped into `m + 2`
terms, is **sign-locked**: only `-x₀ * 2^S` is negative.

* `no_vanishing_subsum_of_sign_locked`: any list `pos ++ [neg]` with all `pos` terms strictly
  positive and total sum `0` has no proper non-empty vanishing sub-list sum.
* `cycle_sunit_no_vanishing_subsum`: hence `¬ HasVanishingSubsum (cycleSUnitTerms runs x₀ A S)`
  for every cluster list with run lengths `≥ 1` and every `x₀ ≥ 1`.

**Scope (stated honestly):** the grouped terms carry the non-unit coefficients `3^a - 2^a` and
`x₀`, so this is not the unit-coefficient monomial form required by Subspace-theorem bounds, and
it yields no effective lower bound by itself. It removes the `B-26` degeneracy objection for the
grouped equation; it excludes no cycle.
-/

namespace CollatzAnalytic.CycleSUnitNonDegeneracy

open CollatzAnalytic.MultiTermSUnitCluster CollatzAnalytic.EffectiveMultiTermSUnit

private lemma evalSUnitSum_cons (t : SignedSUnitTerm) (L : List SignedSUnitTerm) :
    evalSUnitSum (t :: L) = evalSUnitTerm t + evalSUnitSum L := by
  simp [evalSUnitSum]

private lemma evalSUnitSum_append (L₁ L₂ : List SignedSUnitTerm) :
    evalSUnitSum (L₁ ++ L₂) = evalSUnitSum L₁ + evalSUnitSum L₂ := by
  simp [evalSUnitSum]

private lemma sublist_sum_le {l₁ l : List SignedSUnitTerm} (h : l₁.Sublist l)
    (hpos : ∀ t ∈ l, 0 < evalSUnitTerm t) : evalSUnitSum l₁ ≤ evalSUnitSum l := by
  induction h with
  | slnil => exact le_refl _
  | cons a _ ih =>
    rw [evalSUnitSum_cons]
    have ha := hpos a (by simp)
    have := ih (fun t ht => hpos t (by simp [ht]))
    linarith
  | cons_cons a _ ih =>
    rw [evalSUnitSum_cons, evalSUnitSum_cons]
    have := ih (fun t ht => hpos t (by simp [ht]))
    linarith

private lemma sublist_sum_lt {l₁ l : List SignedSUnitTerm} (h : l₁.Sublist l)
    (hpos : ∀ t ∈ l, 0 < evalSUnitTerm t) (hlen : l₁.length < l.length) :
    evalSUnitSum l₁ < evalSUnitSum l := by
  induction h with
  | slnil => simp at hlen
  | cons a hsub _ =>
    rw [evalSUnitSum_cons]
    have ha := hpos a (by simp)
    have := sublist_sum_le hsub (fun t ht => hpos t (by simp [ht]))
    linarith
  | cons_cons a _ ih =>
    rw [evalSUnitSum_cons, evalSUnitSum_cons]
    have := ih (fun t ht => hpos t (by simp [ht])) (by simpa using hlen)
    linarith

private lemma sum_pos_of_nonempty {l : List SignedSUnitTerm} (hne : 0 < l.length)
    (hpos : ∀ t ∈ l, 0 < evalSUnitTerm t) : 0 < evalSUnitSum l := by
  cases l with
  | nil => simp at hne
  | cons a rest =>
    rw [evalSUnitSum_cons]
    have ha := hpos a (by simp)
    have hrest : evalSUnitSum [] ≤ evalSUnitSum rest :=
      sublist_sum_le (List.nil_sublist rest) (fun t ht => hpos t (by simp [ht]))
    have h0 : evalSUnitSum ([] : List SignedSUnitTerm) = 0 := by simp [evalSUnitSum]
    linarith

/-- **Sign-locked sums have no vanishing proper subsum (`no_vanishing_subsum_of_sign_locked`).** -/
theorem no_vanishing_subsum_of_sign_locked (pos : List SignedSUnitTerm) (neg : SignedSUnitTerm)
    (hpos : ∀ t ∈ pos, 0 < evalSUnitTerm t) (hzero : evalSUnitSum (pos ++ [neg]) = 0) :
    ¬ HasVanishingSubsum (pos ++ [neg]) := by
  rintro ⟨sub, hsub, hne, hlt, hsum⟩
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.sublist_append_iff.mp hsub
  rw [evalSUnitSum_append] at hzero hsum
  rcases List.sublist_singleton.mp h₂ with rfl | rfl
  · have hl : 0 < l₁.length := by simpa using hne
    have hp := sum_pos_of_nonempty hl
      (fun t ht => hpos t (h₁.subset ht))
    have h0 : evalSUnitSum ([] : List SignedSUnitTerm) = 0 := by simp [evalSUnitSum]
    linarith
  · have hl : l₁.length < pos.length := by simpa using hlt
    have := sublist_sum_lt h₁ hpos hl
    linarith

/-- The `m` grouped positive cluster terms `(3^a - 2^a) * 2^pos * 3^(ones after)`. -/
def clusterSUnitTerms : List SUnitRunCluster → List SignedSUnitTerm
  | [] => []
  | (pos, a) :: rest =>
      ((3 : ℤ) ^ a - (2 : ℤ) ^ a, pos, onesAfterRuns rest) :: clusterSUnitTerms rest

/-- The `(m + 2)`-term grouped cycle equation `clusters + x₀ * 3^A - x₀ * 2^S`. -/
def cycleSUnitTerms (runs : List SUnitRunCluster) (x₀ A S : ℕ) : List SignedSUnitTerm :=
  (clusterSUnitTerms runs ++ [((x₀ : ℤ), 0, A)]) ++ [(-(x₀ : ℤ), S, 0)]

theorem evalSUnitSum_clusterSUnitTerms (runs : List SUnitRunCluster) :
    evalSUnitSum (clusterSUnitTerms runs) = (runClusterSUnitSum runs : ℤ) := by
  induction runs with
  | nil => simp [clusterSUnitTerms, evalSUnitSum, runClusterSUnitSum]
  | cons r rest ih =>
    obtain ⟨pos, a⟩ := r
    have hle : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by decide) a
    rw [clusterSUnitTerms, evalSUnitSum_cons, ih, runClusterSUnitSum]
    simp only [evalSUnitTerm]
    push_cast [Nat.cast_sub hle]
    ring

/-- Evaluation of the grouped cycle equation. -/
theorem evalSUnitSum_cycleSUnitTerms (runs : List SUnitRunCluster) (x₀ A S : ℕ) :
    evalSUnitSum (cycleSUnitTerms runs x₀ A S) =
      (runClusterSUnitSum runs : ℤ) + (x₀ : ℤ) * 3 ^ A - (x₀ : ℤ) * 2 ^ S := by
  unfold cycleSUnitTerms
  rw [evalSUnitSum_append, evalSUnitSum_append, evalSUnitSum_clusterSUnitTerms]
  simp [evalSUnitSum, evalSUnitTerm]
  ring

private lemma clusterSUnitTerms_pos (runs : List SUnitRunCluster) (hruns : ∀ r ∈ runs, 1 ≤ r.2) :
    ∀ t ∈ clusterSUnitTerms runs, 0 < evalSUnitTerm t := by
  induction runs with
  | nil => intro t ht; simp [clusterSUnitTerms] at ht
  | cons r rest ih =>
    obtain ⟨pos, a⟩ := r
    intro t ht
    rw [clusterSUnitTerms, List.mem_cons] at ht
    rcases ht with rfl | ht
    · have ha : 1 ≤ a := hruns (pos, a) (by simp)
      have hlt : (2 : ℤ) ^ a < (3 : ℤ) ^ a := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
      simp only [evalSUnitTerm]
      have h1 : (0 : ℤ) < 3 ^ a - 2 ^ a := by linarith
      positivity
    · exact ih (fun r hr => hruns r (by simp [hr])) t ht

/-- **Sign-Locked Cycle `S`-Unit Non-Degeneracy (`cycle_sunit_no_vanishing_subsum`):** for every
    cluster list with run lengths `≥ 1`, every `x₀ ≥ 1` and all `A, S`, if the grouped cycle
    equation holds (`(2^S - 3^A) * x₀ = runClusterSUnitSum runs`) then the `(m + 2)`-term list
    `cycleSUnitTerms runs x₀ A S` has **no** proper non-empty vanishing sub-list sum. -/
theorem cycle_sunit_no_vanishing_subsum (runs : List SUnitRunCluster)
    (hruns : ∀ r ∈ runs, 1 ≤ r.2) (x₀ A S : ℕ) (hx : 1 ≤ x₀)
    (hcyc : ((2 : ℤ) ^ S - (3 : ℤ) ^ A) * (x₀ : ℤ) = (runClusterSUnitSum runs : ℤ)) :
    ¬ HasVanishingSubsum (cycleSUnitTerms runs x₀ A S) := by
  have hzero : evalSUnitSum (cycleSUnitTerms runs x₀ A S) = 0 := by
    rw [evalSUnitSum_cycleSUnitTerms]; linarith
  refine no_vanishing_subsum_of_sign_locked _ _ ?_ hzero
  intro t ht
  rw [List.mem_append, List.mem_singleton] at ht
  rcases ht with ht | rfl
  · exact clusterSUnitTerms_pos runs hruns t ht
  · have hx' : (0 : ℤ) < (x₀ : ℤ) := by exact_mod_cast hx
    simp only [evalSUnitTerm]
    positivity

/-- **Non-vacuity:** the trivial cycle `1 → 2 → 1` (`runs = [(0, 1)]`, `x₀ = 1`, `A = 1`,
    `S = 2`: `(3 - 2) + 3 - 4 = 0`) satisfies the hypotheses, and its 3-term grouped equation has
    no vanishing proper subsum — in contrast with the `B-26` family `czFamily`. -/
example : ¬ HasVanishingSubsum (cycleSUnitTerms [(0, 1)] 1 1 2) :=
  cycle_sunit_no_vanishing_subsum [(0, 1)] (by simp) 1 1 2 (le_refl 1)
    (by simp [runClusterSUnitSum, onesAfterRuns])

/-! ### Bridge to actual circuit cycles (`ValidCircuits`)

`CollatzLean.steiner_m_circuit_exact_eq` already gives the exact `m`-circuit equation
`(2^S - 3^A) * (x + 1) = circuitShiftDrift cs`. Its `m` drift terms are
`(2^b_i - 1) * 2^(P_i + a_i) * 3^(A after i)`, all strictly positive, so the same sign lock
applies to every genuine circuit cycle. -/

open CollatzLean in
/-- The `m` positive drift terms of a circuit list, with running 2-exponent offset `P`. -/
def circuitShiftTerms : List (ℕ × ℕ) → ℕ → List SignedSUnitTerm
  | [], _ => []
  | (a, b) :: rest, P =>
      ((2 : ℤ) ^ b - 1, P + a, totalOddCircuits rest) :: circuitShiftTerms rest (P + (a + b))

open CollatzLean in
theorem evalSUnitSum_circuitShiftTerms (cs : List (ℕ × ℕ)) (P : ℕ) :
    evalSUnitSum (circuitShiftTerms cs P) = (2 : ℤ) ^ P * (circuitShiftDrift cs : ℤ) := by
  induction cs generalizing P with
  | nil => simp [circuitShiftTerms, evalSUnitSum, circuitShiftDrift]
  | cons ab rest ih =>
    obtain ⟨a, b⟩ := ab
    have hle : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    rw [circuitShiftTerms, evalSUnitSum_cons, ih, circuitShiftDrift]
    simp only [evalSUnitTerm]
    push_cast [Nat.cast_sub hle]
    ring

open CollatzLean in
private lemma circuitShiftTerms_pos (cs : List (ℕ × ℕ)) (hb : ∀ c ∈ cs, 1 ≤ c.2) (P : ℕ) :
    ∀ t ∈ circuitShiftTerms cs P, 0 < evalSUnitTerm t := by
  induction cs generalizing P with
  | nil => intro t ht; simp [circuitShiftTerms] at ht
  | cons ab rest ih =>
    obtain ⟨a, b⟩ := ab
    intro t ht
    rw [circuitShiftTerms, List.mem_cons] at ht
    rcases ht with rfl | ht
    · have hb1 : 1 ≤ b := hb (a, b) (by simp)
      have hlt : (1 : ℤ) < (2 : ℤ) ^ b := one_lt_pow₀ (by norm_num) (by omega)
      simp only [evalSUnitTerm]
      have h1 : (0 : ℤ) < 2 ^ b - 1 := by linarith
      positivity
    · exact ih (fun c hc => hb c (by simp [hc])) _ t ht

open CollatzLean in
private lemma validCircuits_snd_pos (cs : List (ℕ × ℕ)) (x : ℕ) (hv : ValidCircuits cs x) :
    ∀ c ∈ cs, 1 ≤ c.2 := by
  induction cs generalizing x with
  | nil => intro c hc; simp at hc
  | cons ab rest ih =>
    obtain ⟨a, b⟩ := ab
    obtain ⟨_, hb, _, _, hrest⟩ := hv
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hb
    · exact ih _ hrest c hc

open CollatzLean in
/-- The `(m + 2)`-term shifted circuit-cycle equation
    `drift terms + (x + 1) * 3^A - (x + 1) * 2^S`. -/
def circuitCycleSUnitTerms (cs : List (ℕ × ℕ)) (x : ℕ) : List SignedSUnitTerm :=
  (circuitShiftTerms cs 0 ++ [((x : ℤ) + 1, 0, totalOddCircuits cs)]) ++
    [(-((x : ℤ) + 1), totalStepsCircuits cs, 0)]

open CollatzLean in
/-- **Every genuine circuit cycle is sign-locked
    (`valid_circuit_cycle_sunit_no_vanishing_subsum`):** for all `m ≥ 1` and every closed
    `ValidCircuits` chain at `x ≥ 1`, the exact `(m + 2)`-term `{2, 3}` equation has no proper
    non-empty vanishing sub-list sum. Uniform in `m`; excludes no cycle by itself. -/
theorem valid_circuit_cycle_sunit_no_vanishing_subsum (a b : ℕ) (rest : List (ℕ × ℕ)) (x : ℕ)
    (hx : 1 ≤ x) (hv : ValidCircuits ((a, b) :: rest) x)
    (hcyc : iterShortcut (totalStepsCircuits ((a, b) :: rest)) x = x) :
    ¬ HasVanishingSubsum (circuitCycleSUnitTerms ((a, b) :: rest) x) := by
  obtain ⟨hlt, heq, _⟩ := steiner_m_circuit_exact_eq a b rest x hx hv hcyc
  have heqZ : ((2 : ℤ) ^ totalStepsCircuits ((a, b) :: rest) -
      (3 : ℤ) ^ totalOddCircuits ((a, b) :: rest)) * ((x : ℤ) + 1) =
        (circuitShiftDrift ((a, b) :: rest) : ℤ) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) heq
    simpa [Nat.cast_sub hlt.le] using this
  have hzero : evalSUnitSum (circuitCycleSUnitTerms ((a, b) :: rest) x) = 0 := by
    unfold circuitCycleSUnitTerms
    rw [evalSUnitSum_append, evalSUnitSum_append, evalSUnitSum_circuitShiftTerms]
    simp [evalSUnitSum, evalSUnitTerm]
    linarith
  refine no_vanishing_subsum_of_sign_locked _ _ ?_ hzero
  intro t ht
  rw [List.mem_append, List.mem_singleton] at ht
  rcases ht with ht | rfl
  · exact circuitShiftTerms_pos _ (validCircuits_snd_pos _ x hv) 0 t ht
  · simp only [evalSUnitTerm]
    positivity

open CollatzLean in
/-- **Non-vacuity:** the trivial cycle `x = 1`, `cs = [(1, 1)]` satisfies every hypothesis. No
    witness above `2^27` can be exhibited: it would be a nontrivial Collatz cycle. -/
example : ¬ HasVanishingSubsum (circuitCycleSUnitTerms [(1, 1)] 1) :=
  valid_circuit_cycle_sunit_no_vanishing_subsum 1 1 [] 1 (le_refl 1)
    (by simp [ValidCircuits, AllOddSteps, AllEvenSteps, iterShortcut, shortcutStep])
    (by simp [totalStepsCircuits, iterShortcut, shortcutStep])

end CollatzAnalytic.CycleSUnitNonDegeneracy
