import CollatzLean.SteinerGeneralCircuitVal
import CollatzLean.ParityAperiodicity

/-!
# Phase 35C: 2-Adic Locking of Repeated Circuit Blocks on Arbitrary Orbits

Phase 25A (`SteinerGeneralCircuitVal.lean`) already proves the affine form of any circuit list
(`m_circuit_affine_shift_eq`) and that a **closed** orbit with circuit word `cs` repeated `r`
times closes after one copy (`repeatCircuits_collapses`). This module builds on that API and adds
what holds **without assuming a cycle**:

1. `repeated_circuits_two_adic_lock`: if `cs` occurs `r + 1` times in a row starting at `x`, then
   `2 ^ (S * r)` divides `|T^S(x) - x|`, where `S = totalStepsCircuits cs`.
2. `repeated_circuits_size_bound`: hence, unless the orbit closes after one copy,
   `2 ^ (S * r) ≤ |T^S(x) - x|`; block repetitions are logarithmically bounded by orbit height.
3. `forever_repeated_circuits_force_cycle`: an orbit whose circuit word is `cs` repeated forever
   is already `S`-periodic; so an orbit that is not eventually cyclic never settles into a
   repeating circuit pattern.
4. `constant_shape_b_eq_one_trivial`, `constant_shape_a_eq_one_trivial`: combining Phase 25A's
   collapse with Steiner's `b = 1` and `a = 1` exclusions, the infinite families `(a, 1)^r` and
   `(1, b)^r` contain only the trivial cycle, for all `a`, `b`, `r`.
-/

namespace CollatzLean

theorem validCircuits_append_iff (cs ds : List (Nat × Nat)) (x : Nat) :
    ValidCircuits (cs ++ ds) x ↔
      ValidCircuits cs x ∧ ValidCircuits ds (iterShortcut (totalStepsCircuits cs) x) := by
  induction cs generalizing x with
  | nil => simp [ValidCircuits, totalStepsCircuits, iterShortcut]
  | cons c cs ih =>
    obtain ⟨a, b⟩ := c
    simp only [List.cons_append, ValidCircuits, totalStepsCircuits]
    rw [ih, iterShortcut_add (a + b) (totalStepsCircuits cs) x]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩; exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Along a valid repeated word, every copy of `cs` starts from a valid position. -/
theorem repeatCircuits_valid_at (cs : List (Nat × Nat)) (r : Nat) :
    ∀ x, ValidCircuits (repeatCircuits r cs) x →
      ∀ i, i < r → ValidCircuits cs (iterShortcut (i * totalStepsCircuits cs) x) := by
  induction r with
  | zero => intro x _ i hi; omega
  | succ r ih =>
    intro x hv i hi
    simp only [repeatCircuits] at hv
    obtain ⟨h1, h2⟩ := (validCircuits_append_iff cs _ x).mp hv
    cases i with
    | zero => simpa [iterShortcut] using h1
    | succ i =>
      have := ih _ h2 i (by omega)
      rw [← iterShortcut_add] at this
      have e : (i + 1) * totalStepsCircuits cs
          = totalStepsCircuits cs + i * totalStepsCircuits cs := by
        rw [Nat.succ_mul]; omega
      rw [e]; exact this

/-- **2-adic locking of repeated circuit blocks (all `m`, any orbit).** If the circuit word `cs`
    occurs `r + 1` times in a row starting at `x` (no cycle assumed), then
    `2 ^ (S * r)` divides `|T^S(x) - x|`, where `S` is the length of one copy. -/
theorem repeated_circuits_two_adic_lock (cs : List (Nat × Nat)) (r x : Nat)
    (hv : ValidCircuits (repeatCircuits (r + 1) cs) x) :
    2 ^ (totalStepsCircuits cs * r) ∣ natDist (iterShortcut (totalStepsCircuits cs) x) x := by
  have hvalid := repeatCircuits_valid_at cs (r + 1) x hv
  have haff := m_circuit_affine_shift_eq cs
  obtain ⟨S, hS⟩ : ∃ S, S = totalStepsCircuits cs := ⟨_, rfl⟩
  rw [← hS] at hvalid haff ⊢
  have hrec : ∀ t, t ≤ r →
      2 ^ S * ((fun i => iterShortcut (i * S) x + 1) (0 + t + 1))
        = 3 ^ totalOddCircuits cs * ((fun i => iterShortcut (i * S) x + 1) (0 + t))
          + circuitShiftDrift cs := by
    intro t ht
    simp only [Nat.zero_add]
    rw [Nat.succ_mul, iterShortcut_add]
    exact haff _ (hvalid t (by omega))
  have hmain := affine_recurrence_natDist (2 ^ S) (3 ^ totalOddCircuits cs)
    (circuitShiftDrift cs) (fun i => iterShortcut (i * S) x + 1) r 0 hrec
  simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul, iterShortcut] at hmain
  rw [← Nat.pow_mul, ← Nat.pow_mul] at hmain
  have hd : natDist (iterShortcut S x + 1) (x + 1) = natDist (iterShortcut S x) x := by
    unfold natDist; omega
  rw [hd] at hmain
  exact two_pow_dvd_of_dvd_three_pow_mul _ _ _ ⟨_, hmain.symm⟩

/-- **Logarithmic bound on block repetitions.** Unless the orbit closes after one copy of `cs`,
    `r + 1` consecutive copies force `2 ^ (S * r) ≤ |T^S(x) - x|`. -/
theorem repeated_circuits_size_bound (cs : List (Nat × Nat)) (r x : Nat)
    (hv : ValidCircuits (repeatCircuits (r + 1) cs) x)
    (hne : iterShortcut (totalStepsCircuits cs) x ≠ x) :
    2 ^ (totalStepsCircuits cs * r) ≤ natDist (iterShortcut (totalStepsCircuits cs) x) x := by
  apply Nat.le_of_dvd
  · have : natDist (iterShortcut (totalStepsCircuits cs) x) x ≠ 0 :=
      fun h0 => hne ((natDist_eq_zero_iff _ _).mp h0)
    omega
  · exact repeated_circuits_two_adic_lock cs r x hv

/-- A valid nonempty circuit list has positive length in shortcut steps. -/
theorem totalStepsCircuits_pos_of_valid (cs : List (Nat × Nat)) (x : Nat) (hne : cs ≠ [])
    (hv : ValidCircuits cs x) : 1 ≤ totalStepsCircuits cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons c cs =>
    obtain ⟨a, b⟩ := c
    simp only [ValidCircuits] at hv
    simp only [totalStepsCircuits]
    omega

/-- **A circuit pattern repeated forever forces a cycle.** If `cs` (nonempty) can be read off the
    orbit of `x` any number of times in a row, then `x` is periodic with period `S`. -/
theorem forever_repeated_circuits_force_cycle (cs : List (Nat × Nat)) (x : Nat) (hne : cs ≠ [])
    (hv : ∀ r, ValidCircuits (repeatCircuits r cs) x) :
    iterShortcut (totalStepsCircuits cs) x = x := by
  apply Classical.byContradiction
  intro hneq
  have hv1 : ValidCircuits cs x := by
    have := repeatCircuits_valid_at cs 1 x (hv 1) 0 (by omega)
    simpa [iterShortcut] using this
  have hS := totalStepsCircuits_pos_of_valid cs x hne hv1
  let d := natDist (iterShortcut (totalStepsCircuits cs) x) x
  have hb := repeated_circuits_size_bound cs d x (hv (d + 1)) hneq
  have hle : d ≤ totalStepsCircuits cs * d := by
    have := Nat.mul_le_mul_right d hS
    omega
  have h2 : 2 ^ d ≤ 2 ^ (totalStepsCircuits cs * d) := Nat.pow_le_pow_right (by omega) hle
  have h3 : d < 2 ^ d := Nat.lt_two_pow_self
  have : 2 ^ (totalStepsCircuits cs * d) ≤ d := hb
  omega

/-- **Infinite family `(a, 1)^r`.** For every `a` and every circuit count `r`, a positive cycle
    whose circuits all have shape `(a, 1)` is the trivial cycle through `1`. -/
theorem constant_shape_b_eq_one_trivial (a r x : Nat) (hr : 1 ≤ r) (hx : 1 ≤ x)
    (hv : ValidCircuits (repeatCircuits r [(a, 1)]) x)
    (hcyc : iterShortcut (totalStepsCircuits (repeatCircuits r [(a, 1)])) x = x) :
    a = 1 ∧ x = 1 := by
  obtain ⟨hv1, hc⟩ := repeatCircuits_collapses r [(a, 1)] x hr (by simp) hx hv hcyc
  simp only [ValidCircuits] at hv1
  obtain ⟨ha, hb, hodd, heven, _⟩ := hv1
  simp only [totalStepsCircuits, Nat.add_zero] at hc
  have h := one_circuit_affine_shift_eq a 1 x ha hb hodd heven
  rw [hc] at h
  apply steiner_no_nontrivial_b_eq_1 a x ha hx
  rw [Nat.pow_succ] at h ⊢
  have e1 : 2 ^ a * 2 * (x + 1) = 2 ^ a * 2 * x + 2 ^ a * 2 := by
    rw [Nat.mul_add, Nat.mul_one]
  have e2 : 3 ^ a * (x + 1) = 3 ^ a * x + 3 ^ a := by rw [Nat.mul_add, Nat.mul_one]
  have e3 : 2 ^ a * (2 ^ 1 - 1) = 2 ^ a := by simp
  omega

/-- **Infinite family `(1, b)^r`.** For every `b` and every circuit count `r`, a positive cycle
    whose circuits all have shape `(1, b)` is the trivial cycle through `1`. -/
theorem constant_shape_a_eq_one_trivial (b r x : Nat) (hr : 1 ≤ r) (hx : 1 ≤ x)
    (hv : ValidCircuits (repeatCircuits r [(1, b)]) x)
    (hcyc : iterShortcut (totalStepsCircuits (repeatCircuits r [(1, b)])) x = x) :
    b = 1 ∧ x = 1 := by
  obtain ⟨hv1, hc⟩ := repeatCircuits_collapses r [(1, b)] x hr (by simp) hx hv hcyc
  simp only [ValidCircuits] at hv1
  obtain ⟨ha, hb, hodd, heven, _⟩ := hv1
  simp only [totalStepsCircuits, Nat.add_zero] at hc
  have h := one_circuit_affine_shift_eq 1 b x ha hb hodd heven
  rw [hc] at h
  apply steiner_no_nontrivial_a_eq_1 b x hb hx
  have hpow : 1 ≤ 2 ^ b := one_le_pow_pos 2 b (by omega)
  have e0 : 2 ^ (1 + b) = 2 * 2 ^ b := by rw [Nat.pow_add]
  have e1 : 2 ^ (1 + b) * (x + 1) = 2 ^ (1 + b) * x + 2 ^ (1 + b) := by
    rw [Nat.mul_add, Nat.mul_one]
  have e2 : 2 ^ 1 * (2 ^ b - 1) = 2 * 2 ^ b - 2 := by
    rw [Nat.mul_sub]
  simp only [Nat.pow_one] at h e2
  omega

end CollatzLean
