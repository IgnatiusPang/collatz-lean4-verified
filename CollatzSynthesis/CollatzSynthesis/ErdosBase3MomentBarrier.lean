import CollatzSynthesis.SignedBivariateCarryStokes

/-!
# Phase 65 Wall 1: Erdős `2^H` base-3 moment barrier for the `(2, 3)` carry–Stokes identity

Erdős conjectured that the base-3 expansion of `2^H` contains a digit `2` for every `H > 8`
(digit-`2`-free exceptions: `H ∈ {0, 2, 8}`).  Phase 62 (`erdos_two_pow_base3_stokes_23`) expressed
the base-3 word of `2^H` as the north boundary of an `H × W` `(2, 3)` carry grid with zero west and
east boundary.  This module records how much **specialisations of that identity** (Taylor moments
at `(X, Y) = (1, 1)`, `X = -1`, `Y = ω`, …) can and cannot say about the conjecture.

**Scope (lab `simulations/discovery/erdos_base3_stokes_lab.py`, part c).**  The barrier below is
about arguments that do **not** use the south boundary `n / 2^H = 1`.  With the full real boundary
the lab finds: the `(1, 1)` moments and the `Y = ω` specialisation admit `{0,1}`-top digit-range
pseudo-grids for every tested `H > 8`, but the `X = -1` specialisation (where `2 - X = 3`) forces
`lowest trit ≡ (-1)^H (mod 3)` and therefore **does** prove a digit `2` for odd `H` — exactly the
`2 ≡ -1 (mod 3)` level of item 3, and nothing beyond it (pseudo-grids persist for even `H`).

1. **Boundary universality (`stokes_23_zero_west_any_top`, `stokes_23_every_specialisation`):**
   the `(2, 3)` Stokes identity with zero west boundary holds for **every** north word `top`
   (every natural number, digit `2` or not, power of two or not), and so does the image of the
   identity under any map `Φ` whatsoever (evaluation, partial derivative, quotient).
2. **Barrier `B-32` (`erdos_base3_stokes_moment_barrier`):** the repunits
   `repunit3 k = (3^k - 1) / 2 = 11…1₃` have `base3Count2 = 0`, are unbounded, are not powers of two
   for `k ≥ 3`, and on `j` rows the sub-family `repunit3 (2^j)` has **zero east boundary** exactly
   like `2^j` (`2^j ∣ repunit3 (2^j)`), so it satisfies the same boundary-collapsed identity
   `(3Y - 1)·X·R - (2 - X)·Y·D = 2·Y·(X^j·P_bottom - P_top)` with a `{0,1}` north word.
3. **What does carry information (`two_pow_base3_digit_two_of_mod_eighteen`):** the `3`-adic order
   of `2`.  `2` is a primitive root mod `27`, and `2^H % 27` has a trit `2` unless
   `H % 18 ∈ {0, 2, 6, 8}`; hence `1 ≤ base3Count2 (2^H)` on `14` of the `18` residue classes.
   (Lab `simulations/discovery/erdos_base3_stokes_lab.py` part d: exactly `2^(k-1)` of the
   `2·3^(k-1)` classes survive at level `k`.)
-/

namespace CollatzSynthesis

open CollatzLean MvPolynomial

/-! ### 1. Boundary universality of the `(2, 3)` Stokes identity -/

private lemma polyX_replicate_zero (k : ℕ) : polyX (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, polyX, ih]

/-- **`(2, 3)` Stokes identity for every north word (`stokes_23_zero_west_any_top`):** for every
    height `H` and every `top : List ℕ` (the MSB-first ternary word of an arbitrary natural number
    `n = tritsVal top`), the zero-west `(2, 3)` grid computes `n / 2^H` (south) and `n % 2^H` (east)
    and satisfies the carry–Stokes identity.  `erdos_two_pow_base3_stokes_23` is the instance
    `n = 2^H`; nothing in the identity is special to powers of two. -/
theorem stokes_23_zero_west_any_top (H : ℕ) (top : List ℕ) :
    tritsVal (genGridRows 2 3 (List.replicate H 0) top).1 = tritsVal top / 2 ^ H ∧
    bitsVal (genGridRows 2 3 (List.replicate H 0) top).2 = tritsVal top % 2 ^ H ∧
    ((3 : MvPolynomial (Fin 2) ℤ) * varY - 1) * varX * fluxR 2 3 (List.replicate H 0) top -
        ((2 : MvPolynomial (Fin 2) ℤ) - varX) * varY * fluxD 2 3 (List.replicate H 0) top =
      varX * (varY ^ top.length * boundaryRight 2 3 (List.replicate H 0) top) +
        2 * varY * (varX ^ H * boundaryBottom 2 3 (List.replicate H 0) top - boundaryTop top) := by
  have hconv := grid_base_conversion H top
  rw [← genGridRows_two_three_eq_gridRows] at hconv
  refine ⟨hconv.1, hconv.2, ?_⟩
  have hstokes := bivariate_carry_stokes_identity (by decide : 0 < 2) 3 (List.replicate H 0) top
  simp only [Nat.cast_ofNat] at hstokes
  rw [hstokes]
  unfold boundaryLeft
  rw [polyX_replicate_zero, List.length_replicate]
  ring

/-- **Every specialisation holds for every north word (`stokes_23_every_specialisation`):** the
    image of the zero-west `(2, 3)` Stokes identity under an arbitrary map `Φ` out of `ℤ[X, Y]`
    (evaluation at `(1, 1)`, at `X = -1`, at `Y = ω`, any iterated `pderiv`, any quotient) holds for
    every `H` and every `top`.  A specialisation can therefore never refute `∀ d ∈ top, d ≤ 1`. -/
theorem stokes_23_every_specialisation {α : Sort*} (Φ : MvPolynomial (Fin 2) ℤ → α)
    (H : ℕ) (top : List ℕ) :
    Φ (((3 : MvPolynomial (Fin 2) ℤ) * varY - 1) * varX * fluxR 2 3 (List.replicate H 0) top -
        ((2 : MvPolynomial (Fin 2) ℤ) - varX) * varY * fluxD 2 3 (List.replicate H 0) top) =
      Φ (varX * (varY ^ top.length * boundaryRight 2 3 (List.replicate H 0) top) +
        2 * varY * (varX ^ H * boundaryBottom 2 3 (List.replicate H 0) top - boundaryTop top)) :=
  congrArg Φ (stokes_23_zero_west_any_top H top).2.2

/-! ### 2. The repunit family `11…1₃` -/

/-- Base-3 repunit `repunit3 k = 11…1₃` (`k` ones) `= (3^k - 1) / 2`. -/
def repunit3 : ℕ → ℕ
  | 0 => 0
  | k + 1 => 3 * repunit3 k + 1

theorem two_mul_repunit3_add_one (k : ℕ) : 2 * repunit3 k + 1 = 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repunit3, pow_succ]; omega

/-- Repunits have no base-3 digit `2`. -/
theorem base3Count2_repunit3 (k : ℕ) : base3Count2 (repunit3 k) = 0 := by
  induction k with
  | zero => exact base3Count2_zero
  | succ k ih => rw [repunit3, base3Count2_three_mul_add_one, ih]

theorem repunit3_lt_succ (k : ℕ) : repunit3 k < repunit3 (k + 1) := by
  rw [repunit3]; omega

/-- Repunits are unbounded: `k ≤ repunit3 k`. -/
theorem le_repunit3 (k : ℕ) : k ≤ repunit3 k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih => have := repunit3_lt_succ k; omega

theorem tritsVal_replicate_one (k : ℕ) : tritsVal (List.replicate k 1) = repunit3 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := two_mul_repunit3_add_one k
    rw [List.replicate_succ, tritsVal, ih, List.length_replicate, repunit3]
    omega

private lemma two_pow_cases (a : ℕ) : 2 ^ a = 1 ∨ 2 ^ a = 2 ∨ 2 ^ a = 4 ∨ 2 ^ a % 8 = 0 := by
  rcases a with _ | _ | _ | a
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right
    rw [show a + 1 + 1 + 1 = 3 + a from by omega, pow_add]
    omega

private lemma three_pow_two_mul_mod_eight (m : ℕ) : 3 ^ (2 * m) % 8 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  simp

/-- For `k ≥ 3` the repunit `repunit3 k` is not a power of two (`3^k - 2^(H+1) = 1` only for
    `k ≤ 2`): the fake family is genuinely disjoint from `{2^H}`. -/
theorem repunit3_ne_two_pow (k : ℕ) (hk : 3 ≤ k) (H : ℕ) : repunit3 k ≠ 2 ^ H := by
  intro h
  have hkey := two_mul_repunit3_add_one k
  rw [h] at hkey
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hm : 2 ≤ m := by omega
    have hsq : 3 ^ (2 * m) = 3 ^ m * 3 ^ m := by rw [two_mul, pow_add]
    have h9 : 3 ^ 2 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
    obtain ⟨t, ht⟩ : ∃ t, 3 ^ m = t + 1 := ⟨3 ^ m - 1, by omega⟩
    have hprod : t * (t + 2) = 2 ^ (H + 1) := by
      rw [pow_succ]
      rw [hsq, ht] at hkey
      nlinarith
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hprod)
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ hprod)
    have ha' := two_pow_cases a
    have hb' := two_pow_cases b
    omega
  · have hmod : 3 ^ (2 * m + 1) % 8 = 3 := by
      rw [pow_succ, Nat.mul_mod, three_pow_two_mul_mod_eight]
    have h27 : 3 ^ 3 ≤ 3 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide) hk
    have hH := two_pow_cases H
    omega

/-- `repunit3 (2k) = repunit3 k * (3^k + 1)`. -/
theorem repunit3_two_mul (k : ℕ) : repunit3 (2 * k) = repunit3 k * (3 ^ k + 1) := by
  have h1 := two_mul_repunit3_add_one (2 * k)
  have h2 := two_mul_repunit3_add_one k
  have hsq : 3 ^ (2 * k) = 3 ^ k * 3 ^ k := by rw [two_mul, pow_add]
  rw [hsq, ← h2] at h1
  rw [← h2]
  nlinarith

/-- **Unbounded `2`-adic valuation inside the `{0,1}`-trit integers:** `2^j ∣ repunit3 (2^j)`. -/
theorem two_pow_dvd_repunit3_two_pow (j : ℕ) : 2 ^ j ∣ repunit3 (2 ^ j) := by
  induction j with
  | zero => exact one_dvd _
  | succ j ih =>
    rw [pow_succ', repunit3_two_mul, mul_comm 2 (2 ^ j)]
    refine mul_dvd_mul ih ?_
    have hodd : 3 ^ 2 ^ j % 2 = 1 := by rw [Nat.pow_mod]; simp
    omega

private lemma bits_eq_replicate_zero :
    ∀ (L : List ℕ), (∀ b ∈ L, b < 2) → bitsVal L = 0 → L = List.replicate L.length 0 := by
  intro L
  induction L with
  | nil => intro _ _; rfl
  | cons b bs ih =>
    intro hb hval
    simp only [bitsVal] at hval
    have hb0 : b = 0 := by omega
    have hbv : bitsVal bs = 0 := by omega
    subst hb0
    rw [List.length_cons, List.replicate_succ, ← ih (fun x hx => hb x (by simp [hx])) hbv]

/-- **Barrier `B-32` (Erdős `2^H` base-3: specialisations of the `(2, 3)` carry–Stokes identity
    cannot see the digit `2`).**  For every `j`, the repunit `n = repunit3 (2^j) = 11…1₃` satisfies:
    it has no base-3 digit `2`; its MSB-first north word `top = replicate (2^j) 1` is a `{0,1}`-word
    with `tritsVal top = n`; `n ≥ 2^j` (unbounded); for `j ≥ 2` it is **not** a power of two; and on
    the `j`-row zero-west `(2, 3)` grid its east boundary is identically zero — exactly as for
    `2^j` in `erdos_two_pow_base3_stokes_23` — so that it satisfies the same boundary-collapsed
    identity `(3Y - 1)·X·R - (2 - X)·Y·D = 2·Y·(X^j·P_bottom - P_top)`, the only difference being
    that the south word encodes `n / 2^j` rather than `1`.

    **Consequence.** Any argument for Erdős's conjecture that uses only (specialisations of) the
    `(2, 3)` Stokes identity on the digit grid, the digit ranges, and the vanishing of the west and
    east boundaries — without the south-boundary datum `n / 2^H = 1` — would equally "prove"
    `1 ≤ base3Count2 (repunit3 (2^j))`, which is false (`stokes_23_every_specialisation` gives the
    same for every `Φ`).  **Not covered:** specialisations that also use `P_bottom = Y^(W-1)`.
    There the lab (`erdos_base3_stokes_lab.py` part c) shows the `(1,1)` moments and `Y = ω` still
    admit `{0,1}`-top pseudo-grids, whereas `X = -1` recovers `2^H ≡ (-1)^H (mod 3)` and settles odd
    `H` (subsumed by `two_pow_base3_digit_two_of_mod_eighteen`).  **Minimum escape direction:**
    inject the residue of `2` — the order of `2` modulo `3^k` — rather than further moments at
    `(1, 1)`. -/
theorem erdos_base3_stokes_moment_barrier (j : ℕ) :
    base3Count2 (repunit3 (2 ^ j)) = 0 ∧
    (∀ d ∈ List.replicate (2 ^ j) 1, d ≤ 1) ∧
    tritsVal (List.replicate (2 ^ j) 1) = repunit3 (2 ^ j) ∧
    2 ^ j ≤ repunit3 (2 ^ j) ∧
    (2 ≤ j → ∀ H, repunit3 (2 ^ j) ≠ 2 ^ H) ∧
    (genGridRows 2 3 (List.replicate j 0) (List.replicate (2 ^ j) 1)).2 = List.replicate j 0 ∧
    tritsVal (genGridRows 2 3 (List.replicate j 0) (List.replicate (2 ^ j) 1)).1 =
      repunit3 (2 ^ j) / 2 ^ j ∧
    ((3 : MvPolynomial (Fin 2) ℤ) * varY - 1) * varX *
          fluxR 2 3 (List.replicate j 0) (List.replicate (2 ^ j) 1) -
        ((2 : MvPolynomial (Fin 2) ℤ) - varX) * varY *
          fluxD 2 3 (List.replicate j 0) (List.replicate (2 ^ j) 1) =
      2 * varY * (varX ^ j *
        boundaryBottom 2 3 (List.replicate j 0) (List.replicate (2 ^ j) 1) -
          boundaryTop (List.replicate (2 ^ j) 1)) := by
  obtain ⟨hbot, hright, hid⟩ := stokes_23_zero_west_any_top j (List.replicate (2 ^ j) 1)
  rw [tritsVal_replicate_one] at hbot hright
  rw [Nat.mod_eq_zero_of_dvd (two_pow_dvd_repunit3_two_pow j)] at hright
  have hlen : (genGridRows 2 3 (List.replicate j 0) (List.replicate (2 ^ j) 1)).2.length = j := by
    rw [genGridRows_right_length, List.length_replicate]
  have hbits : ∀ b ∈ (genGridRows 2 3 (List.replicate j 0) (List.replicate (2 ^ j) 1)).2,
      b < 2 := by
    rw [genGridRows_two_three_eq_gridRows]
    exact gridRows_right_bits _ _ (fun l hl => by have := List.eq_of_mem_replicate hl; omega)
  have hright_eq :
      (genGridRows 2 3 (List.replicate j 0) (List.replicate (2 ^ j) 1)).2 = List.replicate j 0 := by
    have h := bits_eq_replicate_zero _ hbits hright
    rwa [hlen] at h
  refine ⟨base3Count2_repunit3 _, fun d hd => ?_, tritsVal_replicate_one _, le_repunit3 _,
    fun hj H => ?_, hright_eq, hbot, ?_⟩
  · have := List.eq_of_mem_replicate hd; omega
  · have h4 : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
    exact repunit3_ne_two_pow _ (by omega) H
  · rw [hid]
    unfold boundaryRight
    rw [hright_eq, polyX_replicate_zero]
    ring

/-- **Non-vacuity witness above `2^27`:** `repunit3 32 = repunit3 (2^5) = 926510094425920 > 2^27`
    is a digit-`2`-free non-power-of-two with zero east boundary on `5` rows (`2^5 ∣ repunit3 32`),
    and `repunit3 18 = 193710244 > 2^27` is the first repunit above the sieve floor. -/
example :
    134217728 < repunit3 (2 ^ 5) ∧ repunit3 (2 ^ 5) = 926510094425920 ∧
    base3Count2 (repunit3 (2 ^ 5)) = 0 ∧ (∀ H, repunit3 (2 ^ 5) ≠ 2 ^ H) ∧
    (genGridRows 2 3 (List.replicate 5 0) (List.replicate (2 ^ 5) 1)).2 = List.replicate 5 0 ∧
    repunit3 18 = 193710244 ∧ 134217728 < repunit3 18 ∧ base3Count2 (repunit3 18) = 0 ∧
    (∀ H, repunit3 18 ≠ 2 ^ H) := by
  have hb := erdos_base3_stokes_moment_barrier 5
  exact ⟨by decide, by decide, hb.1, hb.2.2.2.2.1 (by decide), hb.2.2.2.2.2.1, by decide, by decide,
    base3Count2_repunit3 18, repunit3_ne_two_pow 18 (by decide)⟩

/-! ### 3. What does carry information: the order of `2` modulo `27` -/

/-- A base-3 digit `2` at any position forces `1 ≤ base3Count2`. -/
theorem base3Count2_pos_of_digit (i n : ℕ) (h : n / 3 ^ i % 3 = 2) : 1 ≤ base3Count2 n := by
  induction i generalizing n with
  | zero =>
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at h
      · exact hn
    rw [base3Count2_step hn]
    simp only [pow_zero, Nat.div_one] at h
    simp [h]
  | succ i ih =>
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at h
      · exact hn
    rw [base3Count2_step hn]
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at h
    have := ih (n / 3) h
    omega

/-- **Positive `3`-adic residue restriction (`two_pow_base3_digit_two_of_mod_eighteen`):** `2` has
    order `18` modulo `27`, and the low three trits of `2^H` contain a digit `2` unless
    `H % 18 ∈ {0, 2, 6, 8}`.  Hence Erdős's conclusion `1 ≤ base3Count2 (2^H)` holds on `14` of the
    `18` residue classes of `H`, in particular for every odd `H` (the level the `X = -1`
    specialisation of the Stokes identity reaches).  This uses the multiplicative order of `2`,
    which Barrier `B-32` shows the boundary-blind identity cannot supply. -/
theorem two_pow_base3_digit_two_of_mod_eighteen (H : ℕ)
    (h0 : H % 18 ≠ 0) (h2 : H % 18 ≠ 2) (h6 : H % 18 ≠ 6) (h8 : H % 18 ≠ 8) :
    1 ≤ base3Count2 (2 ^ H) := by
  have hmod : 2 ^ H % 27 = 2 ^ (H % 18) % 27 := by
    conv_lhs => rw [← Nat.div_add_mod H 18, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    simp
  have hlt : H % 18 < 18 := Nat.mod_lt _ (by decide)
  generalize H % 18 = r at hmod hlt h0 h2 h6 h8
  generalize 2 ^ H = x at hmod ⊢
  have hdig : x / 3 ^ 0 % 3 = 2 ∨ x / 3 ^ 1 % 3 = 2 ∨ x / 3 ^ 2 % 3 = 2 := by
    interval_cases r <;> simp at hmod h0 h2 h6 h8 <;> omega
  rcases hdig with hd | hd | hd
  · exact base3Count2_pos_of_digit 0 x hd
  · exact base3Count2_pos_of_digit 1 x hd
  · exact base3Count2_pos_of_digit 2 x hd

/-- **Non-vacuity above `2^27`:** `H = 28` (`28 % 18 = 10`) gives `1 ≤ base3Count2 (2^28)` with
    `2^28 > 2^27`; and the four excluded classes are sharp at level `27`: `2^6 = 64 = 2101₃` has low
    trits `101` (`64 % 27 = 10`), while `H = 0, 2, 8` are the genuine exceptions. -/
example :
    134217728 < 2 ^ 28 ∧ 1 ≤ base3Count2 (2 ^ 28) ∧ 2 ^ 6 % 27 = 10 ∧
    2 ^ 0 % 27 = 1 ∧ 2 ^ 2 % 27 = 4 ∧ 2 ^ 8 % 27 = 13 :=
  ⟨by decide, two_pow_base3_digit_two_of_mod_eighteen 28 (by decide) (by decide) (by decide)
    (by decide), by decide, by decide, by decide, by decide⟩

/-! ### 4. Formalised `X = -1` Specialisation With the South Boundary (Odd `H` Obstruction) -/

/-- Ring homomorphism specialising `X ↦ -1` and keeping `Y` as the univariate variable
    `Polynomial.X` inside `ℤ[Y]`. At `X = -1`, the vertical differential operator `(2 - X)`
    becomes `3`, coupling the alternating row carry sum directly to `(-1)^H * bottom - top`
    modulo `3`. -/
noncomputable def evalXNegOne : MvPolynomial (Fin 2) ℤ →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℤ))
    (fun i => if i = 0 then (-1 : Polynomial ℤ) else Polynomial.X)

@[simp]
private lemma evalXNegOne_varX : evalXNegOne varX = -1 := by
  simp [evalXNegOne, varX]

@[simp]
private lemma evalXNegOne_varY : evalXNegOne varY = Polynomial.X := by
  simp [evalXNegOne, varY]

@[simp]
private lemma evalXNegOne_C (c : ℤ) : evalXNegOne (MvPolynomial.C c) = Polynomial.C c := by
  simp [evalXNegOne]

private lemma evalXNegOne_polyY_coeff (ds : List ℕ) (j : ℕ) :
    (evalXNegOne (polyY ds)).coeff j = if h : j < ds.length then (ds[j] : ℤ) else 0 := by
  induction ds generalizing j with
  | nil => simp [polyY]
  | cons d ds ih =>
    simp only [polyY, map_add, evalXNegOne_C, map_mul, evalXNegOne_varY, List.length_cons]
    cases j with
    | zero =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
        add_zero, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
    | succ j =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul]
      rw [ih j]
      by_cases h : j < ds.length
      · have hs : j + 1 < ds.length + 1 := Nat.succ_lt_succ h
        simp [h, hs]
      · have hs : ¬ (j + 1 < ds.length + 1) := by omega
        simp [h, hs]

private lemma evalXNegOne_rowFluxR_coeff_ge (r : ℕ) (ds : List ℕ) (k : ℕ) (hk : ds.length ≤ k) :
    (evalXNegOne (rowFluxR 2 3 r ds)).coeff k = 0 := by
  induction ds generalizing r k with
  | nil => simp [rowFluxR]
  | cons d ds ih =>
    simp only [List.length_cons] at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [rowFluxR, map_add, evalXNegOne_C, map_mul, evalXNegOne_varY, Polynomial.coeff_add,
      Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul]
    exact ih _ m (by omega)

private lemma evalXNegOne_fluxR_coeff_ge (left top : List ℕ) (k : ℕ) (hk : top.length ≤ k) :
    (evalXNegOne (fluxR 2 3 left top)).coeff k = 0 := by
  induction left generalizing top with
  | nil => simp [fluxR]
  | cons l ls ih =>
    simp only [fluxR, map_add, map_mul, evalXNegOne_varX, neg_mul, one_mul,
      Polynomial.coeff_add, Polynomial.coeff_neg]
    have hr := evalXNegOne_rowFluxR_coeff_ge l top k hk
    have hlen : (genRowPass 2 3 l top).1.length = top.length := genRowPass_length 2 3 l top
    have ih' := ih (genRowPass 2 3 l top).1 (by omega)
    rw [hr, ih', neg_zero, add_zero]

private lemma genRowPass_trits_lt_three (r : ℕ) (hr : r < 2) (ds : List ℕ) (hd : ∀ d ∈ ds, d < 3) :
    (∀ b ∈ (genRowPass 2 3 r ds).1, b < 3) ∧ (genRowPass 2 3 r ds).2 < 2 := by
  induction ds generalizing r with
  | nil => simp [genRowPass, hr]
  | cons d ds ih =>
    have hd0 : d < 3 := hd d (by simp)
    have ht := genTile_range (p := 2) (q := 3) (r := r) (d := d) (by decide) (by decide) hr hd0
    have ih' := ih (genTile 2 3 r d).2 ht.2 (fun x hx => hd x (by simp [hx]))
    simp only [genRowPass, List.mem_cons]
    exact ⟨fun b hb => by rcases hb with rfl | hb; exact ht.1; exact ih'.1 b hb, ih'.2⟩

private lemma genGridRows_bottom_trits_lt_three (left top : List ℕ)
    (hl : ∀ l ∈ left, l < 2) (ht : ∀ d ∈ top, d < 3) :
    ∀ b ∈ (genGridRows 2 3 left top).1, b < 3 := by
  induction left generalizing top with
  | nil => simpa [genGridRows] using ht
  | cons l ls ih =>
    have hr := genRowPass_trits_lt_three l (hl l (by simp)) top ht
    exact ih (genRowPass 2 3 l top).1 (fun x hx => hl x (by simp [hx])) hr.1

private lemma tritsVal_mod_three_eq_last :
    ∀ (L : List ℕ) (hL : 1 ≤ L.length), tritsVal L % 3 = L[L.length - 1] % 3
  | [], hL => by simp at hL
  | [d], _ => by simp [tritsVal]
  | d :: d' :: ds, _ => by
    have ih := tritsVal_mod_three_eq_last (d' :: ds) (by simp)
    rw [tritsVal, List.length_cons, pow_succ']
    have hdvd : (d * (3 * 3 ^ ds.length) + tritsVal (d' :: ds)) % 3 =
        tritsVal (d' :: ds) % 3 := by
      rw [mul_left_comm, Nat.mul_add_mod]
    have hidx : (d :: d' :: ds)[(d' :: ds).length] = (d' :: ds)[(d' :: ds).length - 1] := by
      simp
    simpa [List.length_cons, Nat.add_sub_cancel] using hdvd.trans ih

private lemma tritsVal_base3Digits_reverse (n : ℕ) :
    tritsVal (base3Digits n).reverse = n := by
  have hta : ∀ xs ys : List ℕ, tritsVal (xs ++ ys) = tritsVal xs * 3 ^ ys.length + tritsVal ys := by
    intro xs ys
    induction xs with
    | nil => simp [tritsVal]
    | cons x xs ih =>
      simp only [List.cons_append, List.length_append, pow_add, tritsVal, ih]
      ring
  refine Nat.strongRecOn (motive := fun x => tritsVal (base3Digits x).reverse = x) n ?_
  intro x ih
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [tritsVal]
  · rw [base3Digits_step hx, List.reverse_cons, hta, ih (x / 3) (by omega)]
    simp only [tritsVal, List.length_nil, pow_zero, List.length_singleton, pow_one, mul_one,
      add_zero]
    omega

/-- **`X = -1` Coefficient Equation With Vanishing East Boundary (`stokes_23_eval_neg_one_top_coeff`):**
    specialising `X = -1` (`2 - X = 3`) in the `(2, 3)` Stokes identity when the east column is
    all zeros and taking the `Y^W` coefficient (`W = top.length ≥ 1`) gives
    `-3 * (R(-1, ·)[W - 1] + D(-1, ·)[W - 1]) = 2 * ((-1)^H * bottom[W - 1] - top[W - 1])`,
    forcing `top[W - 1] ≡ (-1)^H * bottom[W - 1] (mod 3)`. -/
theorem stokes_23_eval_neg_one_top_coeff (H : ℕ) (top : List ℕ) (htop : 1 ≤ top.length)
    (hright : (genGridRows 2 3 (List.replicate H 0) top).2 = List.replicate H 0) :
    let bot := (genGridRows 2 3 (List.replicate H 0) top).1;
    -3 * ((evalXNegOne (fluxR 2 3 (List.replicate H 0) top)).coeff (top.length - 1) +
          (evalXNegOne (fluxD 2 3 (List.replicate H 0) top)).coeff (top.length - 1)) =
      2 * ((-1 : ℤ) ^ H * (bot[top.length - 1]'(by rw [genGridRows_bottom_length]; omega) : ℤ) -
           (top[top.length - 1]'(by omega) : ℤ)) := by
  intro bot
  have hbotlen : bot.length = top.length := genGridRows_bottom_length 2 3 _ _
  have hid := congrArg evalXNegOne (stokes_23_zero_west_any_top H top).2.2
  have hbr : boundaryRight 2 3 (List.replicate H 0) top = 0 := by
    unfold boundaryRight
    rw [hright, polyX_replicate_zero]
  rw [hbr] at hid
  simp only [map_sub, map_mul, map_pow, map_ofNat, map_one, evalXNegOne_varX,
    evalXNegOne_varY, mul_zero, zero_add] at hid
  have heq : Polynomial.X * ((-3 : Polynomial ℤ) *
        (evalXNegOne (fluxR 2 3 (List.replicate H 0) top) +
          evalXNegOne (fluxD 2 3 (List.replicate H 0) top))) +
      evalXNegOne (fluxR 2 3 (List.replicate H 0) top) =
      Polynomial.X * (2 * (Polynomial.C ((-1 : ℤ) ^ H) *
        evalXNegOne (boundaryBottom 2 3 (List.replicate H 0) top) -
          evalXNegOne (boundaryTop top))) := by
    have hpow : ((-1 : Polynomial ℤ) ^ H) = Polynomial.C ((-1 : ℤ) ^ H) := by simp
    rw [hpow] at hid
    linear_combination hid
  have hcoeff := congrArg (fun P : Polynomial ℤ => P.coeff top.length) heq
  obtain ⟨m, hm⟩ : ∃ m, top.length = m + 1 := ⟨top.length - 1, by omega⟩
  have hR0 : (evalXNegOne (fluxR 2 3 (List.replicate H 0) top)).coeff (m + 1) = 0 := by
    rw [← hm]
    exact evalXNegOne_fluxR_coeff_ge _ _ _ (Nat.le_refl _)
  have hbot_coeff : (evalXNegOne (boundaryBottom 2 3 (List.replicate H 0) top)).coeff m =
      (bot[top.length - 1] : ℤ) := by
    unfold boundaryBottom
    change (evalXNegOne (polyY bot)).coeff m = _
    rw [evalXNegOne_polyY_coeff]
    have hm' : m < bot.length := by omega
    simp only [hm', ↓reduceDIte, hm, Nat.add_sub_cancel]
  have htop_coeff : (evalXNegOne (boundaryTop top)).coeff m = (top[top.length - 1] : ℤ) := by
    unfold boundaryTop
    rw [evalXNegOne_polyY_coeff]
    have hm' : m < top.length := by omega
    simp only [hm, Nat.add_sub_cancel]
    split_ifs <;> [rfl; omega]
  have h3 : (-3 : Polynomial ℤ) = Polynomial.C (-3) := by simp
  have h2 : (2 : Polynomial ℤ) = Polynomial.C 2 := by simp
  rw [hm] at hcoeff
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, hR0, add_zero, Polynomial.coeff_sub,
    h3, h2, Polynomial.coeff_C_mul] at hcoeff
  rw [hbot_coeff, htop_coeff] at hcoeff
  simpa [hm, Nat.add_sub_cancel] using hcoeff

/-- **South-Boundary `X = -1` Parity Obstruction (`stokes_23_eval_neg_one_odd_H_forces_digit_two`):**
    for any odd `H`, any `{0, 1, 2}`-trit north word `top` with vanishing east boundary and south
    lowest trit `1` must have lowest north trit `top[W - 1] = 2` (so it cannot lie in `{0, 1}`). -/
theorem stokes_23_eval_neg_one_odd_H_forces_digit_two (H : ℕ) (hH : H % 2 = 1) (top : List ℕ)
    (htop : 1 ≤ top.length) (htop_lt : ∀ d ∈ top, d < 3)
    (hright : (genGridRows 2 3 (List.replicate H 0) top).2 = List.replicate H 0)
    (hbot1 : (genGridRows 2 3 (List.replicate H 0) top).1[top.length - 1]'(by
      rw [genGridRows_bottom_length]; omega) = 1) :
    top[top.length - 1]'(by omega) = 2 ∧ ¬ ∀ d ∈ top, d ≤ 1 := by
  have heq := stokes_23_eval_neg_one_top_coeff H top htop hright
  dsimp only at heq
  rw [hbot1, Odd.neg_one_pow (Nat.odd_iff.mpr hH)] at heq
  have hd_lt : top[top.length - 1] < 3 := htop_lt _ (List.getElem_mem _)
  have hd2 : top[top.length - 1] = 2 := by omega
  refine ⟨hd2, fun hle => ?_⟩
  have := hle _ (List.getElem_mem (by omega : top.length - 1 < top.length))
  omega

/-- **Erdős `2^H` Odd-`H` Corollary Directly via `X = -1` Stokes (`erdos_two_pow_odd_H_digit_two_via_stokes_neg_one`):**
    combining the `X = -1` specialisation of `stokes_23_zero_west_any_top` with the real south
    boundary `tritsVal bottom = 1` proves `1 ≤ base3Count2 (2 ^ H)` for every odd `H`. -/
theorem erdos_two_pow_odd_H_digit_two_via_stokes_neg_one (H : ℕ) (hH : H % 2 = 1) :
    1 ≤ base3Count2 (2 ^ H) := by
  let top := (base3Digits (2 ^ H)).reverse
  have htrits : tritsVal top = 2 ^ H := tritsVal_base3Digits_reverse (2 ^ H)
  have htop_pos : 1 ≤ top.length := by
    by_contra h0
    have hl : top.length = 0 := by omega
    rw [List.length_eq_zero_iff] at hl
    have hpow : 1 ≤ 2 ^ H := Nat.one_le_two_pow
    rw [← htrits, hl, tritsVal] at hpow
    omega
  have htop_lt : ∀ d ∈ top, d < 3 := fun d hd =>
    base3Digits_lt_three (2 ^ H) d (List.mem_reverse.mp hd)
  obtain ⟨hbot_val, hright_val, _⟩ := stokes_23_zero_west_any_top H top
  rw [htrits, Nat.div_self (Nat.two_pow_pos H)] at hbot_val
  rw [htrits, Nat.mod_self] at hright_val
  have hright_bits : ∀ b ∈ (genGridRows 2 3 (List.replicate H 0) top).2, b < 2 := by
    rw [genGridRows_two_three_eq_gridRows]
    exact gridRows_right_bits _ _ (fun l hl => by have := List.eq_of_mem_replicate hl; omega)
  have hright_eq : (genGridRows 2 3 (List.replicate H 0) top).2 = List.replicate H 0 := by
    have h := bits_eq_replicate_zero _ hright_bits hright_val
    rwa [genGridRows_right_length, List.length_replicate] at h
  have hbot_lt : ∀ b ∈ (genGridRows 2 3 (List.replicate H 0) top).1, b < 3 :=
    genGridRows_bottom_trits_lt_three _ _
      (fun l hl => by have := List.eq_of_mem_replicate hl; omega) htop_lt
  have hbot_len : (genGridRows 2 3 (List.replicate H 0) top).1.length = top.length :=
    genGridRows_bottom_length 2 3 _ _
  have hbot_mod := tritsVal_mod_three_eq_last (genGridRows 2 3 (List.replicate H 0) top).1
    (by omega)
  rw [hbot_val] at hbot_mod
  have hbot_last_lt : (genGridRows 2 3 (List.replicate H 0) top).1[top.length - 1]'(by omega) < 3 :=
    hbot_lt _ (List.getElem_mem _)
  have hbot1 : (genGridRows 2 3 (List.replicate H 0) top).1[top.length - 1]'(by
      rw [genGridRows_bottom_length]; omega) = 1 := by
    have hidx : (genGridRows 2 3 (List.replicate H 0) top).1[(genGridRows 2 3 (List.replicate H 0) top).1.length - 1]'(by omega) =
        (genGridRows 2 3 (List.replicate H 0) top).1[top.length - 1]'(by omega) := by
      congr 1; omega
    rw [hidx] at hbot_mod
    omega
  have hd2 := (stokes_23_eval_neg_one_odd_H_forces_digit_two H hH top htop_pos htop_lt
    hright_eq hbot1).1
  have htop_mod := tritsVal_mod_three_eq_last top htop_pos
  rw [htrits, hd2] at htop_mod
  exact base3Count2_pos_of_digit 0 (2 ^ H) (by simpa using htop_mod)

/-- **`X = -1` Non-Vacuity above `2^27`:** odd exponent `H = 29` (`2^29 > 2^27`). -/
example : 134217728 < 2 ^ 29 ∧ 1 ≤ base3Count2 (2 ^ 29) :=
  ⟨by decide, erdos_two_pow_odd_H_digit_two_via_stokes_neg_one 29 (by decide)⟩

end CollatzSynthesis
