import CollatzLean.SteinerGeneralCircuitVal
import CollatzLean.SyracuseRailElevenStep

namespace CollatzLean

/-!
# Phase 28C: Dual `v₂ = 1` Rising Syracuse Rail & Exact Circuit-to-Syracuse Equivalence

Dualizes Phase 27D (`SyracuseRailElevenStep.lean`: `2^e * u + 1` with `v₂ = 2`) to the rising
trough form **`2^e * w - 1`** (`v₂ = 1`) and connects Steiner circuit chains directly to
compressed Syracuse orbits:

1. **`syracuseStep_two_pow_mul_sub_one_rail` & `iterSyracuse_two_pow_mul_sub_one_rail`:**
   for every `w ≥ 1` and `k + 1 ≤ e`, proves closed-form `k`-step rail climbing
   `iterSyracuse k (2^e * w - 1) = 2^(e - k) * (3^k * w) - 1` with `sumSyracuseVal k (2^e * w - 1) = k`.
2. **`iterSyracuse_exit_rising_rail` & `mersenne_syracuse_rising_rail`:**
   at `k = e` (`w` odd), exits the rail at `oddPart (3^e * w - 1)` with total halvings
   `e + val2 (3^e * w - 1)`, specializing at `w = 1` to Mersenne numbers `2^e - 1`.
3. **`steiner_circuit_eq_syracuse_steps` & `m_circuit_cycle_eq_syracuse_orbit`:**
   proves that EVERY Steiner circuit `(a, b, x)` (`1 ≤ a, b`) equals `a` Syracuse steps (`iterSyracuse a x`)
   with `sumSyracuseVal a x = a + b`, and lifts this across arbitrary valid `m`-circuit cycles!
-/

private theorem pow_pos_28c (b e : Nat) (hb : 1 ≤ b) : 1 ≤ b ^ e :=
  one_le_pow_pos b e hb

private theorem two_pow_ge_two_28c (e : Nat) (he : 1 ≤ e) : 2 ≤ 2 ^ e := by
  have hsp : e = (e - 1) + 1 := by omega
  rw [hsp, Nat.pow_succ]
  have hpos := pow_pos_28c 2 (e - 1) (by decide)
  omega

private theorem two_pow_mul_sub_one_odd_28c (e c : Nat) (he : 1 ≤ e) (hc : 1 ≤ c) :
    (2 ^ e * c - 1) % 2 = 1 := by
  have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by
    calc
      2 ^ e = 2 ^ ((e - 1) + 1) := congrArg (2 ^ ·) (by omega : e = (e - 1) + 1)
      _ = 2 ^ (e - 1) * 2 := Nat.pow_succ 2 (e - 1)
      _ = 2 * 2 ^ (e - 1) := Nat.mul_comm _ 2
  have hmul : 2 ^ e * c = 2 * (2 ^ (e - 1) * c) := by
    rw [h2e, Nat.mul_assoc]
  have hp : 1 ≤ 2 ^ (e - 1) * c := Nat.mul_pos (pow_pos_28c 2 (e - 1) (by decide)) hc
  omega

private theorem oddPart_two_mul_28c (y : Nat) (hy : 1 ≤ y) : oddPart (2 * y) = oddPart y := by
  have hcond : 0 < 2 * y ∧ (2 * y) % 2 = 0 := ⟨by omega, by omega⟩
  rw [oddPart]
  simp only [hcond, and_self, ↓reduceDIte]
  have hdiv : (2 * y) / 2 = y := Nat.mul_div_cancel_left y (by decide)
  rw [hdiv]

private theorem oddPart_of_odd_28c (y : Nat) (hy : y % 2 = 1) : oddPart y = y := by
  rw [oddPart]
  split <;> omega

private theorem val2_two_mul_28c (y : Nat) (hy : 1 ≤ y) : val2 (2 * y) = val2 y + 1 := by
  have hcond : 0 < 2 * y ∧ (2 * y) % 2 = 0 := ⟨by omega, by omega⟩
  rw [val2]
  simp only [hcond, and_self, ↓reduceDIte]
  have hdiv : (2 * y) / 2 = y := Nat.mul_div_cancel_left y (by decide)
  rw [hdiv]

private theorem val2_of_odd_28c (y : Nat) (hy : y % 2 = 1) : val2 y = 0 := by
  rw [val2]
  split <;> omega

private theorem iterSyracuse_succ_end_28c (k x : Nat) :
    iterSyracuse (k + 1) x = syracuseStep (iterSyracuse k x) := by
  rw [iterSyracuse_add]
  rfl

private theorem sumSyracuseVal_succ_end_28c (k x : Nat) :
    sumSyracuseVal (k + 1) x = sumSyracuseVal k x + val2 (3 * iterSyracuse k x + 1) :=
  rfl

private theorem sumSyracuseVal_add_28c (a b x : Nat) :
    sumSyracuseVal (a + b) x = sumSyracuseVal a x + sumSyracuseVal b (iterSyracuse a x) := by
  induction b with
  | zero => simp [sumSyracuseVal, sumBelow]
  | succ b ih =>
    rw [← Nat.add_assoc, sumSyracuseVal_succ_end_28c, sumSyracuseVal_succ_end_28c b,
        ih, iterSyracuse_add, Nat.add_assoc]

/-- Single-Step `v₂ = 1` Rising Syracuse Rail Law:
    for `w ≥ 1` and `e ≥ 2`, `val2 (3*(2^e*w - 1) + 1) = 1` and
    `syracuseStep (2^e*w - 1) = 2^(e - 1) * (3*w) - 1`. -/
theorem syracuseStep_two_pow_mul_sub_one_rail (e w : Nat) (hw : 1 ≤ w) (he : 2 ≤ e) :
    val2 (3 * (2 ^ e * w - 1) + 1) = 1 ∧
    syracuseStep (2 ^ e * w - 1) = 2 ^ (e - 1) * (3 * w) - 1 := by
  have h2e : 2 ≤ 2 ^ e := two_pow_ge_two_28c e (by omega)
  have hmul_pos : 2 ≤ 2 ^ e * w := by
    have hm := Nat.mul_le_mul h2e hw
    omega
  have hp : 2 ^ e = 2 * 2 ^ (e - 1) := by
    calc
      2 ^ e = 2 ^ ((e - 1) + 1) := congrArg (2 ^ ·) (by omega : e = (e - 1) + 1)
      _ = 2 ^ (e - 1) * 2 := Nat.pow_succ 2 (e - 1)
      _ = 2 * 2 ^ (e - 1) := Nat.mul_comm _ 2
  have h2em1 : 2 ≤ 2 ^ (e - 1) := two_pow_ge_two_28c (e - 1) (by omega)
  have hr_ge : 2 ≤ 2 ^ (e - 1) * (3 * w) := by
    have hm := Nat.mul_le_mul h2em1 (show 1 ≤ 3 * w by omega)
    omega
  have heq : 3 * (2 ^ e * w - 1) + 1 = 2 * (2 ^ (e - 1) * (3 * w) - 1) := by
    have hmul : 3 * (2 ^ e * w) = 2 * (2 ^ (e - 1) * (3 * w)) := by
      rw [hp, Nat.mul_assoc 2 (2 ^ (e - 1)) w, Nat.mul_left_comm 3 2,
          Nat.mul_left_comm 3 (2 ^ (e - 1))]
    omega
  have hodd : (2 ^ (e - 1) * (3 * w) - 1) % 2 = 1 :=
    two_pow_mul_sub_one_odd_28c (e - 1) (3 * w) (by omega) (by omega)
  have hv1 : val2 (3 * (2 ^ e * w - 1) + 1) = 1 := by
    rw [heq, val2_two_mul_28c _ (by omega), val2_of_odd_28c _ hodd]
  have hs1 : syracuseStep (2 ^ e * w - 1) = 2 ^ (e - 1) * (3 * w) - 1 := by
    dsimp [syracuseStep]
    rw [heq, oddPart_two_mul_28c _ (by omega), oddPart_of_odd_28c _ hodd]
  exact ⟨hv1, hs1⟩

/-- Universal `k`-Step `v₂ = 1` Rising Syracuse Rail Theorem:
    whenever `k + 1 ≤ e` and `1 ≤ w`, `k` Syracuse steps climb cleanly at `v₂ = 1` per step:
    `iterSyracuse k (2^e * w - 1) = 2^(e - k) * (3^k * w) - 1` and `sumSyracuseVal k (2^e * w - 1) = k`. -/
theorem iterSyracuse_two_pow_mul_sub_one_rail (k e w : Nat) (hw : 1 ≤ w) (hke : k + 1 ≤ e) :
    iterSyracuse k (2 ^ e * w - 1) = 2 ^ (e - k) * (3 ^ k * w) - 1 ∧
    sumSyracuseVal k (2 ^ e * w - 1) = k := by
  induction k with
  | zero =>
    simp [iterSyracuse, sumSyracuseVal, sumBelow]
  | succ k ih =>
    obtain ⟨ih_it, ih_val⟩ := ih (by omega)
    have hstep := syracuseStep_two_pow_mul_sub_one_rail (e - k) (3 ^ k * w)
      (Nat.mul_pos (pow_pos_28c 3 k (by decide)) hw) (by omega)
    have hpow3 : 3 * (3 ^ k * w) = 3 ^ (k + 1) * w := by
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]
    have hsub : e - k - 1 = e - (k + 1) := by omega
    constructor
    · rw [iterSyracuse_succ_end_28c, ih_it, hstep.2, hpow3, hsub]
    · rw [sumSyracuseVal_succ_end_28c, ih_val, ih_it, hstep.1]

/-- Exit Law for the `v₂ = 1` Rising Syracuse Rail:
    after `e` steps (`e ≥ 1`, `w ≥ 1`), `2^e * w - 1` exits the `v₂ = 1` rail to `oddPart (3^e * w - 1)`
    with exact total `2`-adic halvings `e + val2 (3^e * w - 1)`. -/
theorem iterSyracuse_exit_rising_rail (e w : Nat) (hw : 1 ≤ w) (_hw_odd : w % 2 = 1) (he : 1 ≤ e) :
    iterSyracuse e (2 ^ e * w - 1) = oddPart (3 ^ e * w - 1) ∧
    sumSyracuseVal e (2 ^ e * w - 1) = e + val2 (3 ^ e * w - 1) := by
  have he_sp : e = (e - 1) + 1 := by omega
  have hrail := iterSyracuse_two_pow_mul_sub_one_rail (e - 1) e w hw (by omega)
  have he_sub : e - (e - 1) = 1 := by omega
  have hmid : iterSyracuse (e - 1) (2 ^ e * w - 1) = 2 * (3 ^ (e - 1) * w) - 1 := by
    rw [hrail.1, he_sub]
  have h3e : 3 ^ e = 3 * 3 ^ (e - 1) := by
    calc
      3 ^ e = 3 ^ ((e - 1) + 1) := congrArg (3 ^ ·) he_sp
      _ = 3 ^ (e - 1) * 3 := Nat.pow_succ 3 (e - 1)
      _ = 3 * 3 ^ (e - 1) := Nat.mul_comm _ 3
  have hstep_eq : 3 * (2 * (3 ^ (e - 1) * w) - 1) + 1 = 2 * (3 ^ e * w - 1) := by
    have hmul : 3 * (2 * (3 ^ (e - 1) * w)) = 2 * (3 ^ e * w) := by
      rw [h3e, Nat.mul_left_comm 3 2 (3 ^ (e - 1) * w), ← Nat.mul_assoc 3 (3 ^ (e - 1)) w]
    have h3ew : 1 ≤ 3 ^ e * w := Nat.mul_pos (pow_pos_28c 3 e (by decide)) hw
    have hpos3 : 1 ≤ 3 ^ (e - 1) * w := Nat.mul_pos (pow_pos_28c 3 (e - 1) (by decide)) hw
    omega
  have h3ew_sub : 1 ≤ 3 ^ e * w - 1 := by
    have h3ge : 3 ≤ 3 ^ e := by
      rw [h3e]
      have hpos := pow_pos_28c 3 (e - 1) (by decide)
      omega
    have hm := Nat.mul_le_mul h3ge hw
    omega
  have hfinal_syr : syracuseStep (2 * (3 ^ (e - 1) * w) - 1) = oddPart (3 ^ e * w - 1) := by
    dsimp [syracuseStep]
    rw [hstep_eq]
    exact oddPart_two_mul_28c _ h3ew_sub
  have hfinal_val : val2 (3 * (2 * (3 ^ (e - 1) * w) - 1) + 1) = val2 (3 ^ e * w - 1) + 1 := by
    rw [hstep_eq]
    exact val2_two_mul_28c _ h3ew_sub
  constructor
  · calc
      iterSyracuse e (2 ^ e * w - 1)
          = iterSyracuse ((e - 1) + 1) (2 ^ e * w - 1) := congrArg (fun t => iterSyracuse t _) he_sp
      _ = syracuseStep (iterSyracuse (e - 1) (2 ^ e * w - 1)) := iterSyracuse_succ_end_28c _ _
      _ = oddPart (3 ^ e * w - 1) := by rw [hmid, hfinal_syr]
  · calc
      sumSyracuseVal e (2 ^ e * w - 1)
          = sumSyracuseVal ((e - 1) + 1) (2 ^ e * w - 1) := congrArg (fun t => sumSyracuseVal t _) he_sp
      _ = sumSyracuseVal (e - 1) (2 ^ e * w - 1) + val2 (3 * iterSyracuse (e - 1) (2 ^ e * w - 1) + 1) :=
            sumSyracuseVal_succ_end_28c _ _
      _ = (e - 1) + (val2 (3 ^ e * w - 1) + 1) := by rw [hrail.2, hmid, hfinal_val]
      _ = e + val2 (3 ^ e * w - 1) := by omega

/-- Mersenne Specialization `w = 1` of the `v₂ = 1` Rising Syracuse Rail:
    `iterSyracuse (e - 1) (2^e - 1) = 2 * 3^(e - 1) - 1` and
    `iterSyracuse e (2^e - 1) = oddPart (3^e - 1)`. -/
theorem mersenne_syracuse_rising_rail (e : Nat) (he : 1 ≤ e) :
    iterSyracuse (e - 1) (2 ^ e - 1) = 2 * 3 ^ (e - 1) - 1 ∧
    iterSyracuse e (2 ^ e - 1) = oddPart (3 ^ e - 1) := by
  have h1 : 2 ^ e * 1 - 1 = 2 ^ e - 1 := by omega
  have h2 : 3 ^ (e - 1) * 1 = 3 ^ (e - 1) := Nat.mul_one _
  have h3 : 3 ^ e * 1 - 1 = 3 ^ e - 1 := by omega
  have hsub : e - (e - 1) = 1 := by omega
  have hr1 := (iterSyracuse_two_pow_mul_sub_one_rail (e - 1) e 1 (by decide) (by omega)).1
  have hr2 := (iterSyracuse_exit_rising_rail e 1 (by decide) (by decide) he).1
  rw [h1, h2, hsub] at hr1
  rw [h1, h3] at hr2
  exact ⟨hr1, hr2⟩

/-- Exact Single-Circuit Equivalence:
    for ANY valid circuit `(a, b, x)` (`1 ≤ a`, `1 ≤ b`) whose exit `iterShortcut (a + b) x` is odd,
    `iterShortcut (a + b) x = iterSyracuse a x` and `sumSyracuseVal a x = a + b`. -/
theorem steiner_circuit_eq_syracuse_steps (a b x : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x))
    (hnext_odd : (iterShortcut (a + b) x) % 2 = 1) :
    iterShortcut (a + b) x = iterSyracuse a x ∧
    sumSyracuseVal a x = a + b := by
  have htrough := (one_circuit_trough_exact_val2 a b x ha hb hodd heven).1
  have hfac := two_pow_val2_mul_oddPart (x + 1) (by omega)
  rw [htrough] at hfac
  let w := oddPart (x + 1)
  have hw_pos : 1 ≤ w := oddPart_pos (x + 1) (by omega)
  have hw_odd : w % 2 = 1 := oddPart_odd (x + 1) (by omega)
  have hx_eq : x = 2 ^ a * w - 1 := by
    dsimp [w]
    omega
  have hrail := iterSyracuse_exit_rising_rail a w hw_pos hw_odd ha
  have hred := one_circuit_reduced_oddPart_eq a b x ha hb hodd heven
  have hfall := one_circuit_fall_exact_val2 a b x ha hb hodd heven hnext_odd
  have h3w_sub : 3 ^ a * w - 1 = 2 ^ b * iterShortcut (a + b) x := by
    dsimp [w]
    omega
  have hodd_exit : oddPart (3 ^ a * w - 1) = iterShortcut (a + b) x := by
    rw [h3w_sub]
    have hex_pos : 1 ≤ iterShortcut (a + b) x := by omega
    have aux : ∀ e u : Nat, 1 ≤ u → u % 2 = 1 → oddPart (2 ^ e * u) = u := by
      intro e u hu_pos hu_odd
      induction e with
      | zero => rw [Nat.pow_zero, Nat.one_mul]; exact oddPart_of_odd_28c u hu_odd
      | succ e ihe =>
        have hpow : 2 ^ (e + 1) * u = 2 * (2 ^ e * u) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
        have hp : 1 ≤ 2 ^ e * u := Nat.mul_pos (pow_pos_28c 2 e (by decide)) hu_pos
        rw [hpow, oddPart_two_mul_28c _ hp, ihe]
    exact aux b (iterShortcut (a + b) x) hex_pos hnext_odd
  rw [← hx_eq] at hrail
  exact ⟨hodd_exit.symm.trans hrail.1.symm, hrail.2.trans (congrArg (a + ·) hfall)⟩

private theorem m_circuit_chain_eq_syracuse_steps (cs : List (Nat × Nat)) (x : Nat)
    (hv : ValidCircuits cs x) (hfinal_odd : (iterShortcut (totalStepsCircuits cs) x) % 2 = 1) :
    iterShortcut (totalStepsCircuits cs) x = iterSyracuse (totalOddCircuits cs) x ∧
    sumSyracuseVal (totalOddCircuits cs) x = totalStepsCircuits cs := by
  induction cs generalizing x with
  | nil =>
    simp [totalStepsCircuits, totalOddCircuits, iterShortcut, iterSyracuse, sumSyracuseVal, sumBelow]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    have heq_it : iterShortcut (totalStepsCircuits ((a, b) :: rest)) x =
        iterShortcut (totalStepsCircuits rest) (iterShortcut (a + b) x) := by
      simp only [totalStepsCircuits]
      exact iterShortcut_add (a + b) (totalStepsCircuits rest) x
    rw [heq_it] at hfinal_odd
    have hmid_odd : (iterShortcut (a + b) x) % 2 = 1 := by
      cases rest with
      | nil => simpa [totalStepsCircuits, iterShortcut] using hfinal_odd
      | cons cd rest2 =>
        rcases cd with ⟨c, d⟩
        obtain ⟨hc, _, hodd_c, _⟩ := hrest
        have hsp : c = 1 + (c - 1) := by omega
        cases c with
        | zero => omega
        | succ _ => exact hodd_c.1
    obtain ⟨hih_it, hih_val⟩ := ih (iterShortcut (a + b) x) hrest hfinal_odd
    obtain ⟨h1_it, h1_val⟩ := steiner_circuit_eq_syracuse_steps a b x ha hb hodd heven hmid_odd
    simp only [totalStepsCircuits, totalOddCircuits]
    constructor
    · rw [iterShortcut_add, hih_it, h1_it, ← iterSyracuse_add]
    · rw [sumSyracuseVal_add_28c, h1_val, ← h1_it, hih_val]

/-- Global `m`-Circuit Cycle to Syracuse Orbit Equivalence:
    every closed valid `m`-circuit cycle `(cs, n)` satisfies
    `iterSyracuse (totalOddCircuits cs) n = n` and `sumSyracuseVal (totalOddCircuits cs) n = totalStepsCircuits cs`. -/
theorem m_circuit_cycle_eq_syracuse_orbit (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs n) (hcyc : iterShortcut (totalStepsCircuits cs) n = n) :
    iterSyracuse (totalOddCircuits cs) n = n ∧
    sumSyracuseVal (totalOddCircuits cs) n = totalStepsCircuits cs := by
  have hn_odd : n % 2 = 1 := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons ab rest =>
      rcases ab with ⟨a, b⟩
      obtain ⟨ha, _, hodd, _⟩ := hv
      cases a with
      | zero => omega
      | succ _ => exact hodd.1
  have hfinal_odd : (iterShortcut (totalStepsCircuits cs) n) % 2 = 1 := by
    rw [hcyc]
    exact hn_odd
  have hres := m_circuit_chain_eq_syracuse_steps cs n hv hfinal_odd
  rw [hcyc] at hres
  exact ⟨hres.1.symm, hres.2⟩

end CollatzLean
