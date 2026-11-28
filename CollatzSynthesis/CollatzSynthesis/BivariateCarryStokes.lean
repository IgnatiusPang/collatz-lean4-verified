import CollatzSynthesis.WangEisensteinDeformation
import CollatzLean.Base3KummerBorrow
import CollatzLean.WindowLocalizedDrop
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Phase 62 Object #1 v4: 2D Bivariate `(p, q)` Carry–Stokes, Erdős `2^H` & Balanced Ternary

Unifies the symmetric vertical `(binary × balanced-ternary)` and horizontal `(2 - X, 3Y - 1)`
fibers of Object #1:

1. **General `(p, q)` Tile & 2D Bivariate Stokes Theorem (`genTile`, `bivariate_carry_stokes_identity`):**
   For arbitrary radices `p > 0, q : ℕ` (`genTile p q r d = ((q*r+d)/p, (q*r+d)%p)`), proves in
   `MvPolynomial (Fin 2) ℤ` (`X = varX`, `Y = varY`):
   `(q*Y - 1)*X*R - (p - X)*Y*D = X*(Y^W * P_right - P_left) + p*Y*(X^H * P_bottom - P_top)`.
2. **Non-Collatz Corollary — Erdős `2^H` Base-`3` Criterion (`erdos_two_pow_base3_stokes_23`,
   `erdos_two_pow_base3_stokes_32`):**
   Specializes `(2, 3)` and dual `(3, 2)` grids to express base-3 digit structure of `2^H` via
   `(2 - X, 3Y - 1)` Stokes flux, with kernel witness `2^8 = 256 = [1, 1, 1, 0, 0, 1]_3` (`count2 = 0`)
   vs `2^9 = 512` (`count2 = 4`).
3. **Balanced Ternary `{-1, 0, +1}` Vertical Fiber (`balTernaryDigits`, `balTernaryPoly`,
   `base3Poly_sub_balTernaryPoly_eq_three_sub_X`):**
   Completes the vertical base-3 NAF-analog: `(balTernaryPoly n).eval 3 = n`, digits in
   `{-1, 0, 1}`, and `base3Poly n - balTernaryPoly n = (3 - X) * balTernaryCarryPoly n` with
   non-negative carry coefficients.
-/

namespace CollatzSynthesis

open scoped BigOperators
open Polynomial CollatzLean MvPolynomial

noncomputable section

/-! ### 1. General `(p, q)` Radix Tile & 2D Bivariate Carry–Stokes Theorem -/

/-- General `(p, q)` mixed-radix Wang tile `(south, east)` from `(west, north)`. -/
def genTile (p q r d : ℕ) : ℕ × ℕ :=
  ((q * r + d) / p, (q * r + d) % p)

theorem genTile_eq {p : ℕ} (_hp : 0 < p) (q r d : ℕ) :
    q * r + d = p * (genTile p q r d).1 + (genTile p q r d).2 := by
  unfold genTile
  exact (Nat.div_add_mod (q * r + d) p).symm

theorem genTile_range {p q r d : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : r < p) (hd : d < q) :
    (genTile p q r d).1 < q ∧ (genTile p q r d).2 < p := by
  unfold genTile
  have h1 : q * r + d < q * p := by nlinarith
  exact ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt _ hp⟩

theorem genTile_two_three_eq_tile : genTile 2 3 = CollatzLean.tile := by
  funext r d; rfl

/-- Sweep one row west to east under `genTile p q`: returns `(south word, east remainder)`. -/
def genRowPass (p q r : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([], r)
  | d :: ds =>
      let cell := genTile p q r d
      let rest := genRowPass p q cell.2 ds
      (cell.1 :: rest.1, rest.2)

theorem genRowPass_length (p q r : ℕ) (ds : List ℕ) : (genRowPass p q r ds).1.length = ds.length := by
  induction ds generalizing r with
  | nil => rfl
  | cons d ds ih => simp [genRowPass, ih]

/-- Sweep a rectangle row by row under `genTile p q`: returns `(bottom word, east column)`. -/
def genGridRows (p q : ℕ) : List ℕ → List ℕ → List ℕ × List ℕ
  | [], top => (top, [])
  | l :: ls, top =>
      let row := genRowPass p q l top
      let tail := genGridRows p q ls row.1
      (tail.1, row.2 :: tail.2)

theorem genGridRows_bottom_length (p q : ℕ) (left top : List ℕ) :
    (genGridRows p q left top).1.length = top.length := by
  induction left generalizing top with
  | nil => rfl
  | cons l ls ih => simp [genGridRows, ih, genRowPass_length]

theorem genGridRows_right_length (p q : ℕ) (left top : List ℕ) :
    (genGridRows p q left top).2.length = left.length := by
  induction left generalizing top with
  | nil => rfl
  | cons l ls ih => simp [genGridRows, ih]

theorem genGridRows_two_three_eq_gridRows :
    genGridRows 2 3 = CollatzLean.gridRows := by
  funext left top
  induction left generalizing top with
  | nil => rfl
  | cons l ls ih =>
    have hrow : ∀ r ds, genRowPass 2 3 r ds = CollatzLean.rowPass r ds := by
      intro r ds
      induction ds generalizing r with
      | nil => rfl
      | cons d ds ihd => simp [genRowPass, CollatzLean.rowPass, genTile_two_three_eq_tile, ihd]
    simp only [genGridRows, CollatzLean.gridRows, hrow, ih]

/-- LSB-first radix `b` value of a digit list. -/
def radixVal (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + b * radixVal b xs

/-- MSB-first radix `b` value of a digit list. -/
def msbVal (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d * b ^ ds.length + msbVal b ds

theorem genRowPass_spec {p : ℕ} (hp : 0 < p) (q r : ℕ) (ds : List ℕ) :
    q ^ ds.length * r + msbVal q ds =
      p * msbVal q (genRowPass p q r ds).1 + (genRowPass p q r ds).2 := by
  induction ds generalizing r with
  | nil => simp [genRowPass, msbVal]
  | cons d ds ih =>
    have ht := genTile_eq hp q r d
    have h := ih (genTile p q r d).2
    simp only [genRowPass, msbVal, List.length_cons, genRowPass_length, pow_succ]
    linear_combination q ^ ds.length * ht + h

theorem genGrid_boundary {p : ℕ} (hp : 0 < p) (q : ℕ) (left top : List ℕ) :
    msbVal q top + q ^ top.length * radixVal p left =
      p ^ left.length * msbVal q (genGridRows p q left top).1 +
        radixVal p (genGridRows p q left top).2 := by
  induction left generalizing top with
  | nil => simp [genGridRows, radixVal]
  | cons l ls ih =>
    have hrow := genRowPass_spec hp q l top
    have h := ih (genRowPass p q l top).1
    rw [genRowPass_length] at h
    simp only [genGridRows, radixVal, List.length_cons, pow_succ]
    linear_combination hrow + p * h

/-- First bivariate coordinate `X` in `ℤ[X, Y] := MvPolynomial (Fin 2) ℤ`. -/
def varX : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0

/-- Second bivariate coordinate `Y` in `ℤ[X, Y] := MvPolynomial (Fin 2) ℤ`. -/
def varY : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1

/-- Univariate polynomial along the `X`-axis from a `List ℕ` (`∑ a_i X^i`). -/
def polyX : List ℕ → MvPolynomial (Fin 2) ℤ
  | [] => 0
  | a :: as => MvPolynomial.C (a : ℤ) + varX * polyX as

/-- Univariate polynomial along the `Y`-axis from a `List ℕ` (`∑ d_j Y^j`). -/
def polyY : List ℕ → MvPolynomial (Fin 2) ℤ
  | [] => 0
  | d :: ds => MvPolynomial.C (d : ℤ) + varY * polyY ds

/-- Row-wise horizontal carry-flux `∑_{j < W} r_{i,j} Y^j` along one row. -/
def rowFluxR (p q r : ℕ) : List ℕ → MvPolynomial (Fin 2) ℤ
  | [] => 0
  | d :: ds => MvPolynomial.C (r : ℤ) + varY * rowFluxR p q (genTile p q r d).2 ds

/-- Interior west-input horizontal flux polynomial `R(X, Y) = ∑_{i < H, j < W} r_{i,j} X^i Y^j`. -/
def fluxR (p q : ℕ) : List ℕ → List ℕ → MvPolynomial (Fin 2) ℤ
  | [], _ => 0
  | l :: ls, top => rowFluxR p q l top + varX * fluxR p q ls (genRowPass p q l top).1

/-- Interior north-input vertical flux polynomial `D(X, Y) = ∑_{i < H, j < W} d_{i,j} X^i Y^j`. -/
def fluxD (p q : ℕ) : List ℕ → List ℕ → MvPolynomial (Fin 2) ℤ
  | [], _ => 0
  | l :: ls, top => polyY top + varX * fluxD p q ls (genRowPass p q l top).1

def boundaryLeft (left : List ℕ) : MvPolynomial (Fin 2) ℤ := polyX left
def boundaryRight (p q : ℕ) (left top : List ℕ) : MvPolynomial (Fin 2) ℤ :=
  polyX (genGridRows p q left top).2
def boundaryTop (top : List ℕ) : MvPolynomial (Fin 2) ℤ := polyY top
def boundaryBottom (p q : ℕ) (left top : List ℕ) : MvPolynomial (Fin 2) ℤ :=
  polyY (genGridRows p q left top).1

private lemma rowFluxR_stokes {p : ℕ} (hp : 0 < p) (q r : ℕ) (top : List ℕ) :
    ((q : MvPolynomial (Fin 2) ℤ) * varY - 1) * rowFluxR p q r top +
        varY * polyY top -
        (p : MvPolynomial (Fin 2) ℤ) * varY * polyY (genRowPass p q r top).1 =
      varY ^ top.length * MvPolynomial.C ((genRowPass p q r top).2 : ℤ) -
        MvPolynomial.C (r : ℤ) := by
  induction top generalizing r with
  | nil =>
    simp [rowFluxR, polyY, genRowPass]
  | cons d ds ih =>
    have hcell : (q : ℤ) * (r : ℤ) + (d : ℤ) =
        (p : ℤ) * ((genTile p q r d).1 : ℤ) + ((genTile p q r d).2 : ℤ) := by
      exact_mod_cast genTile_eq hp q r d
    have hcellM : (q : MvPolynomial (Fin 2) ℤ) * MvPolynomial.C (r : ℤ) + MvPolynomial.C (d : ℤ) =
        (p : MvPolynomial (Fin 2) ℤ) * MvPolynomial.C ((genTile p q r d).1 : ℤ) +
          MvPolynomial.C ((genTile p q r d).2 : ℤ) := by
      simpa only [← map_natCast MvPolynomial.C, ← map_mul, ← map_add] using congrArg MvPolynomial.C hcell
    have ih' := ih (genTile p q r d).2
    simp only [rowFluxR, polyY, genRowPass, List.length_cons, pow_succ']
    linear_combination varY * ih' + varY * hcellM

/-- **2D Bivariate `(p, q)` Carry–Stokes Theorem (`bivariate_carry_stokes_identity`):**
    `(q * Y - 1) * X * R(X, Y) - (p - X) * Y * D(X, Y) =`
    `X * (Y^W * P_right(X) - P_left(X)) + p * Y * (X^H * P_bottom(Y) - P_top(Y))`. -/
theorem bivariate_carry_stokes_identity {p : ℕ} (hp : 0 < p) (q : ℕ) (left top : List ℕ) :
    ((q : MvPolynomial (Fin 2) ℤ) * varY - 1) * varX * fluxR p q left top -
        ((p : MvPolynomial (Fin 2) ℤ) - varX) * varY * fluxD p q left top =
      varX * (varY ^ top.length * boundaryRight p q left top - boundaryLeft left) +
        (p : MvPolynomial (Fin 2) ℤ) * varY *
          (varX ^ left.length * boundaryBottom p q left top - boundaryTop top) := by
  unfold boundaryRight boundaryLeft boundaryBottom boundaryTop
  induction left generalizing top with
  | nil =>
    simp [fluxR, fluxD, polyX, genGridRows]
  | cons l ls ih =>
    have hrow := rowFluxR_stokes hp q l top
    have hgrid := ih (genRowPass p q l top).1
    rw [genRowPass_length] at hgrid
    simp only [fluxR, fluxD, genGridRows, polyX, List.length_cons, pow_succ']
    linear_combination varX * hgrid + varX * hrow

/-! ### 2. Erdős `2^H`-in-Base-`3` Non-Collatz Corollaries & Kernel Witnesses -/

private lemma genGridRows_range {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (left top : List ℕ)
    (hl : ∀ l ∈ left, l < p) (ht : ∀ d ∈ top, d < q) :
    (∀ d ∈ (genGridRows p q left top).1, d < q) ∧
    (∀ r ∈ (genGridRows p q left top).2, r < p) := by
  have hrow_range : ∀ r ds, r < p → (∀ d ∈ ds, d < q) →
      (∀ d ∈ (genRowPass p q r ds).1, d < q) ∧ (genRowPass p q r ds).2 < p := by
    intro r ds
    induction ds generalizing r with
    | nil => intro hr _; simp [genRowPass, hr]
    | cons d ds ih =>
      intro hr hds
      have hcell := genTile_range hp hq hr (hds d (by simp))
      have ih' := ih (genTile p q r d).2 hcell.2 (fun x hx => hds x (by simp [hx]))
      refine ⟨fun x hx => ?_, ih'.2⟩
      simp only [genRowPass, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hcell.1
      · exact ih'.1 x hx
  induction left generalizing top with
  | nil =>
    exact ⟨ht, fun r hr => by simp [genGridRows] at hr⟩
  | cons l ls ih =>
    have hrow := hrow_range l top (hl l (by simp)) ht
    have hrest := ih _ (fun x hx => hl x (by simp [hx])) hrow.1
    refine ⟨hrest.1, fun r hr => ?_⟩
    simp only [genGridRows, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hrow.2
    · exact hrest.2 r hr

/-- **Erdős `2^H` Base-`3` `(2, 3)` Stokes Corollary (`erdos_two_pow_base3_stokes_23`):**
    under zero west boundary (`left = replicate H 0`) and MSB-first ternary word `top` encoding
    `2^H` (`bottom = replicate (W - 1) 0 ++ [1]`, `right = replicate H 0`), the `(2 - X, 3Y - 1)`
    Stokes identity annihilates both horizontal boundaries and reduces base-3 `2`-digit avoidance to
    `∀ d ∈ top, d ≤ 1`. -/
theorem erdos_two_pow_base3_stokes_23 (H : ℕ) (top : List ℕ)
    (htop_d : ∀ d ∈ top, d < 3) (htop_val : tritsVal top = 2 ^ H)
    (hW : 1 ≤ top.length) :
    let left := List.replicate H 0
    genGridRows 2 3 left top = (List.replicate (top.length - 1) 0 ++ [1], List.replicate H 0) ∧
    ((3 : MvPolynomial (Fin 2) ℤ) * varY - 1) * varX * fluxR 2 3 left top -
        ((2 : MvPolynomial (Fin 2) ℤ) - varX) * varY * fluxD 2 3 left top =
      2 * varY * (varX ^ H * varY ^ (top.length - 1) - boundaryTop top) := by
  intro left
  have hconv := grid_base_conversion H top
  rw [← genGridRows_two_three_eq_gridRows] at hconv
  rw [htop_val, Nat.div_self (one_le_pow_pos 2 H (by decide)), Nat.mod_self] at hconv
  have hrange := genGridRows_range (by decide : 0 < 2) (by decide : 0 < 3) left top
    (fun l hl => by have := List.eq_of_mem_replicate hl; omega) htop_d
  have hbot_len : (genGridRows 2 3 left top).1.length = top.length := by
    rw [genGridRows_two_three_eq_gridRows, gridRows_bottom_length]
  have hright_len : (genGridRows 2 3 left top).2.length = H := by
    rw [genGridRows_two_three_eq_gridRows, gridRows_right_length, List.length_replicate]
  have hbot_eq : (genGridRows 2 3 left top).1 = List.replicate (top.length - 1) 0 ++ [1] := by
    have huniq : ∀ (L : List ℕ), 1 ≤ L.length → (∀ d ∈ L, d < 3) → tritsVal L = 1 →
        L = List.replicate (L.length - 1) 0 ++ [1] := by
      intro L hL hl3 hval
      induction L with
      | nil => simp at hL
      | cons d ds ih =>
        cases ds with
        | nil =>
          simp only [tritsVal, List.length_nil, pow_zero, mul_one, add_zero] at hval
          subst hval
          rfl
        | cons e es =>
          have hd0 : d = 0 := by
            simp only [tritsVal, List.length_cons] at hval
            have h3 : 3 ≤ 3 ^ (es.length + 1) := by
              rw [Nat.pow_succ]
              exact Nat.le_mul_of_pos_left 3 (one_le_pow_pos 3 _ (by decide))
            by_contra hd_ne
            have : 3 ≤ d * 3 ^ (es.length + 1) :=
              Nat.le_trans h3 (Nat.le_mul_of_pos_left _ (by omega))
            omega
          subst hd0
          simp only [tritsVal, Nat.zero_mul, Nat.zero_add] at hval
          have ih' := ih (by simp) (fun x hx => hl3 x (by simp [hx])) hval
          calc
            0 :: e :: es = 0 :: (List.replicate ((e :: es).length - 1) 0 ++ [1]) := by rw [← ih']
            _ = List.replicate ((0 :: e :: es).length - 1) 0 ++ [1] := by
                  simp [List.length_cons, List.replicate_succ]
    rw [← hbot_len]
    exact huniq (genGridRows 2 3 left top).1 (by omega) hrange.1 hconv.1
  have hright_eq : (genGridRows 2 3 left top).2 = List.replicate H 0 := by
    have huniq2 : ∀ (L : List ℕ), (∀ b ∈ L, b < 2) → bitsVal L = 0 → L = List.replicate L.length 0 := by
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
    rw [← hright_len]
    exact huniq2 (genGridRows 2 3 left top).2 hrange.2 hconv.2
  have hstokes := bivariate_carry_stokes_identity (by decide : 0 < 2) 3 left top
  have hpoly_zero : ∀ k, polyX (List.replicate k 0) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, polyX, ih]
  have hpoly_bot : polyY (List.replicate (top.length - 1) 0 ++ [1]) = varY ^ (top.length - 1) := by
    have hrep : ∀ k, polyY (List.replicate k 0 ++ [1]) = varY ^ k := by
      intro k
      induction k with
      | zero => simp [polyY]
      | succ k ih => simp [List.replicate_succ, polyY, ih, pow_succ']
    exact hrep (top.length - 1)
  have hleft_len : left.length = H := List.length_replicate
  refine ⟨Prod.ext hbot_eq hright_eq, ?_⟩
  simp only [Nat.cast_ofNat] at hstokes
  rw [hstokes]
  unfold boundaryRight boundaryLeft boundaryBottom
  rw [hright_eq, hbot_eq, hpoly_zero H, hpoly_bot, hleft_len]
  simp only [Nat.cast_ofNat, sub_zero, mul_zero, zero_add]

/-- **Dual `(3, 2)` Erdős Stokes Corollary (`erdos_two_pow_base3_stokes_32`):**
    tiling `(p, q) = (3, 2)` with `left = 1 :: replicate (L - 1) 0` and `top = replicate H 0`
    (`2^H < 3^L`) produces the exact `L`-trit LSB base-`3` expansion of `2^H` on the east boundary
    (`radixVal 3 right = 2^H`), annihilating `bottom` and satisfying
    `(2*Y - 1)*X*R - (3 - X)*Y*D = X*(Y^H * P_right - 1)`. -/
theorem erdos_two_pow_base3_stokes_32 (H L : ℕ) (hL : 1 ≤ L) (hlt : 2 ^ H < 3 ^ L) :
    let left := 1 :: List.replicate (L - 1) 0
    let top := List.replicate H 0
    radixVal 3 (genGridRows 3 2 left top).2 = 2 ^ H ∧
    (genGridRows 3 2 left top).1 = List.replicate H 0 ∧
    ((2 : MvPolynomial (Fin 2) ℤ) * varY - 1) * varX * fluxR 3 2 left top -
        ((3 : MvPolynomial (Fin 2) ℤ) - varX) * varY * fluxD 3 2 left top =
      varX * (varY ^ H * boundaryRight 3 2 left top - 1) := by
  intro left top
  have hgb := genGrid_boundary (by decide : 0 < 3) 2 left top
  have hmsb_zero : ∀ k, msbVal 2 (List.replicate k 0) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, msbVal, ih]
  have hrad_zero : ∀ k, radixVal 3 (List.replicate k 0) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, radixVal, ih]
  have hrad_left : radixVal 3 left = 1 := by
    simp [left, radixVal, hrad_zero]
  have hlen_left : left.length = L := by
    simp [left]
    omega
  have hlen_top : top.length = H := List.length_replicate
  rw [hmsb_zero H, hrad_left, hlen_top, hlen_left] at hgb
  have hrange := genGridRows_range (by decide : 0 < 3) (by decide : 0 < 2) left top
    (fun l hl => by
      simp only [left, List.mem_cons] at hl
      rcases hl with rfl | hl
      · decide
      · have := List.eq_of_mem_replicate hl; omega)
    (fun d hd => by have := List.eq_of_mem_replicate hd; omega)
  have hrad_lt : radixVal 3 (genGridRows 3 2 left top).2 < 3 ^ L := by
    have hlen_r : (genGridRows 3 2 left top).2.length = L := by
      rw [genGridRows_right_length, hlen_left]
    have hlt_gen : ∀ (R : List ℕ), (∀ d ∈ R, d < 3) → radixVal 3 R < 3 ^ R.length := by
      intro R hR
      induction R with
      | nil => simp [radixVal]
      | cons d ds ih =>
        have ih' := ih (fun x hx => hR x (by simp [hx]))
        have hd := hR d (by simp)
        simp only [radixVal, List.length_cons, pow_succ']
        omega
    rw [← hlen_r]
    exact hlt_gen _ hrange.2
  have hbot_msb0 : msbVal 2 (genGridRows 3 2 left top).1 = 0 := by
    by_contra hne
    have hpos : 1 ≤ msbVal 2 (genGridRows 3 2 left top).1 := Nat.pos_of_ne_zero hne
    have hmul : 3 ^ L ≤ 3 ^ L * msbVal 2 (genGridRows 3 2 left top).1 :=
      Nat.le_mul_of_pos_right _ hpos
    omega
  have hrad_eq : radixVal 3 (genGridRows 3 2 left top).2 = 2 ^ H := by
    rw [hbot_msb0, Nat.mul_zero, Nat.zero_add] at hgb
    omega
  have hbot_eq : (genGridRows 3 2 left top).1 = List.replicate H 0 := by
    have hbot_len : (genGridRows 3 2 left top).1.length = H := by
      rw [genGridRows_bottom_length, hlen_top]
    have huniq0 : ∀ (B : List ℕ), msbVal 2 B = 0 → B = List.replicate B.length 0 := by
      intro B hB
      induction B with
      | nil => rfl
      | cons d ds ih =>
        simp only [msbVal] at hB
        have h2 : 1 ≤ 2 ^ ds.length := one_le_pow_pos 2 _ (by decide)
        have hd0 : d = 0 := by nlinarith
        have hds0 : msbVal 2 ds = 0 := by omega
        subst hd0
        rw [List.length_cons, List.replicate_succ, ← ih hds0]
    rw [← hbot_len]
    exact huniq0 _ hbot_msb0
  have hstokes := bivariate_carry_stokes_identity (by decide : 0 < 3) 2 left top
  have hpoly_zero_x : ∀ k, polyX (List.replicate k 0) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, polyX, ih]
  have hpoly_zero_y : ∀ k, polyY (List.replicate k 0) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, polyY, ih]
  refine ⟨hrad_eq, hbot_eq, ?_⟩
  simp only [Nat.cast_ofNat] at hstokes
  rw [hstokes]
  unfold boundaryLeft boundaryBottom boundaryTop
  rw [show polyX left = 1 from by simp [left, polyX, hpoly_zero_x], hbot_eq,
    hpoly_zero_y H, hlen_top]
  simp only [Nat.cast_ofNat, sub_zero, mul_zero, add_zero]

lemma base3Count2_eq_count_two (n : ℕ) :
    base3Count2 n = (base3Digits n).count 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [base3Count2_step hn, base3Digits_step hn, List.count_cons, ih (n / 3) (by omega)]
      by_cases h2 : n % 3 = 2
      · simp [beq_iff_eq, h2, Nat.add_comm]
      · simp [beq_iff_eq, h2]

/-- **Kernel Non-Vacuity Witness (Erdős `2^8 = 256` vs `2^9 = 512`):**
    `2^8 = 256 = [1, 1, 1, 0, 0, 1]_3` avoids digit `2` (`base3Count2 256 = 0`) and realizes the
    `8 × 6` `(2, 3)` Stokes rectangle with zero east/west boundary, whereas `2^9 = 512` has `4` twos. -/
example :
    base3Digits 256 = [1, 1, 1, 0, 0, 1] ∧
    base3Count2 256 = 0 ∧
    genGridRows 2 3 (List.replicate 8 0) [1, 0, 0, 1, 1, 1] =
      (List.replicate 5 0 ++ [1], List.replicate 8 0) ∧
    base3Digits 512 = [2, 2, 2, 0, 0, 2] ∧
    base3Count2 512 = 4 := by
  have hd256 : base3Digits 256 = [1, 1, 1, 0, 0, 1] := by
    rw [← base3DigitsFuel_eq_base3Digits 6 256 (by decide)]
    decide
  have hc256 : base3Count2 256 = 0 := by
    rw [base3Count2_eq_count_two, hd256]; decide
  have hgrid := (erdos_two_pow_base3_stokes_23 8 [1, 0, 0, 1, 1, 1]
    (by decide) (by decide) (by decide)).1
  have hd512 : base3Digits 512 = [2, 2, 2, 0, 0, 2] := by
    rw [← base3DigitsFuel_eq_base3Digits 6 512 (by decide)]
    decide
  have hc512 : base3Count2 512 = 4 := by
    rw [base3Count2_eq_count_two, hd512]; decide
  exact ⟨hd256, hc256, hgrid, hd512, hc512⟩

/-! ### 3. Balanced Ternary `{-1, 0, +1}` Vertical Fiber & `(3 - X)` Deformation -/

/-- Canonical base-3 generating polynomial `base3Poly n ∈ ℤ[X]` (`eval 3 = n`, `eval 1 = base3Sum n`). -/
def base3Poly (n : ℕ) : Polynomial ℤ :=
  if _h : n = 0 then 0
  else Polynomial.C ((n % 3 : ℕ) : ℤ) + Polynomial.X * base3Poly (n / 3)
termination_by n
decreasing_by omega

@[simp]
theorem base3Poly_zero : base3Poly 0 = 0 := by rw [base3Poly]; simp

theorem base3Poly_step {n : ℕ} (hn : 0 < n) :
    base3Poly n = Polynomial.C ((n % 3 : ℕ) : ℤ) + Polynomial.X * base3Poly (n / 3) := by
  rw [base3Poly]; simp [Nat.ne_of_gt hn]

@[simp]
theorem eval_three_base3Poly (n : ℕ) : (base3Poly n).eval 3 = (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [base3Poly_step hn, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, ih (n / 3) (by omega)]
      have hdm := Nat.div_add_mod n 3
      omega

/-- Balanced ternary signed digit in `{-1, 0, +1}`. -/
def balTernaryStepDigit (n : ℕ) : ℤ :=
  if n % 3 = 2 then -1 else ((n % 3 : ℕ) : ℤ)

/-- Next quotient in balanced ternary conversion. -/
def balTernaryNext (n : ℕ) : ℕ :=
  if n % 3 = 2 then n / 3 + 1 else n / 3

private theorem balTernaryNext_lt {n : ℕ} (hn : 0 < n) : balTernaryNext n < n := by
  unfold balTernaryNext
  split_ifs <;> omega

private theorem balTernaryStep_ident (n : ℕ) :
    (n : ℤ) = balTernaryStepDigit n + 3 * (balTernaryNext n : ℤ) := by
  unfold balTernaryStepDigit balTernaryNext
  split_ifs <;> omega

/-- Canonical LSB-first balanced ternary signed-digit list over `{-1, 0, +1}`. -/
def balTernaryDigits (n : ℕ) : List ℤ :=
  if _h : n = 0 then []
  else balTernaryStepDigit n :: balTernaryDigits (balTernaryNext n)
termination_by n
decreasing_by exact balTernaryNext_lt (Nat.pos_of_ne_zero _h)

/-- Canonical `{-1, 0, +1}`-coefficient balanced ternary polynomial lift `balTernaryPoly n ∈ ℤ[X]`. -/
def balTernaryPoly (n : ℕ) : Polynomial ℤ :=
  if _h : n = 0 then 0
  else Polynomial.C (balTernaryStepDigit n) + Polynomial.X * balTernaryPoly (balTernaryNext n)
termination_by n
decreasing_by exact balTernaryNext_lt (Nat.pos_of_ne_zero _h)

@[simp]
theorem balTernaryPoly_zero : balTernaryPoly 0 = 0 := by rw [balTernaryPoly]; simp

theorem balTernaryPoly_step {n : ℕ} (hn : 0 < n) :
    balTernaryPoly n =
      Polynomial.C (balTernaryStepDigit n) + Polynomial.X * balTernaryPoly (balTernaryNext n) := by
  rw [balTernaryPoly]; simp [Nat.ne_of_gt hn]

@[simp]
theorem eval_three_balTernaryPoly (n : ℕ) : (balTernaryPoly n).eval 3 = (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [balTernaryPoly_step hn, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X,
        ih (balTernaryNext n) (balTernaryNext_lt hn)]
      exact (balTernaryStep_ident n).symm

theorem balTernaryDigits_mem_signed (n : ℕ) :
    ∀ d ∈ balTernaryDigits n, d = -1 ∨ d = 0 ∨ d = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d hd
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [balTernaryDigits] at hd; simp at hd
    · rw [balTernaryDigits] at hd
      simp only [Nat.ne_of_gt hn, ↓reduceDIte, List.mem_cons] at hd
      rcases hd with rfl | hd
      · unfold balTernaryStepDigit
        split_ifs <;> omega
      · exact ih (balTernaryNext n) (balTernaryNext_lt hn) d hd

/-- Ternary `+1`-increment `(3 - X)`-carry polynomial (`base3Poly q + 1 - base3Poly (q + 1) = (3 - X) * base3IncCarry q`). -/
def base3IncCarry (q : ℕ) : Polynomial ℤ :=
  if _h : q % 3 = 2 then 1 + Polynomial.X * base3IncCarry (q / 3) else 0
termination_by q
decreasing_by omega

theorem base3IncCarry_coeff_nonneg (q k : ℕ) : 0 ≤ (base3IncCarry q).coeff k := by
  induction q using Nat.strong_induction_on generalizing k with
  | ind q ih =>
    rw [base3IncCarry]
    split_ifs with h2
    · cases k with
      | zero => simp
      | succ k' =>
        rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_mul]
        have hc1 : (0 : ℤ) ≤ if k' + 1 = 0 then 1 else 0 := by split_ifs <;> omega
        have hih := ih (q / 3) (by omega) k'
        linarith
    · simp

theorem base3Poly_succ_eisenstein (q : ℕ) :
    base3Poly q + 1 - base3Poly (q + 1) = (3 - Polynomial.X) * base3IncCarry q := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    have hq1_pos : 0 < q + 1 := by omega
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · rw [base3IncCarry]
      have h0 : (0 : ℕ) % 3 ≠ 2 := by decide
      simp only [h0, ↓reduceDIte, base3Poly_zero, zero_add, base3Poly_step hq1_pos]
      simp [map_one]
    · by_cases h2 : q % 3 = 2
      · have hmod1 : (q + 1) % 3 = 0 := by omega
        have hdiv1 : (q + 1) / 3 = q / 3 + 1 := by omega
        have ih' := ih (q / 3) (by omega)
        rw [base3Poly_step hq_pos, base3Poly_step hq1_pos, base3IncCarry]
        simp only [h2, hmod1, hdiv1, ↓reduceDIte, Nat.cast_zero, Nat.cast_ofNat, map_ofNat,
          map_zero]
        linear_combination Polynomial.X * ih'
      · have hmod1 : (q + 1) % 3 = q % 3 + 1 := by omega
        have hdiv1 : (q + 1) / 3 = q / 3 := by omega
        rw [base3Poly_step hq_pos, base3Poly_step hq1_pos, base3IncCarry]
        simp only [h2, hmod1, hdiv1, ↓reduceDIte, mul_zero]
        have hc : Polynomial.C (((q % 3 + 1 : ℕ) : ℤ)) = Polynomial.C ((q % 3 : ℕ) : ℤ) + 1 := by
          simp
        rw [hc]
        ring

/-- Canonical `(3 - X)` carry polynomial converting `base3Poly n` into signed `balTernaryPoly n`. -/
def balTernaryCarryPoly (n : ℕ) : Polynomial ℤ :=
  if _h : n = 0 then 0
  else if n % 3 = 2 then
    1 + Polynomial.X * (base3IncCarry (n / 3) + balTernaryCarryPoly (n / 3 + 1))
  else
    Polynomial.X * balTernaryCarryPoly (n / 3)
termination_by n
decreasing_by all_goals omega

theorem balTernaryCarryPoly_coeff_nonneg (n k : ℕ) :
    0 ≤ (balTernaryCarryPoly n).coeff k := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rw [balTernaryCarryPoly]
    split_ifs with h0 h2
    · simp
    · cases k with
      | zero => simp
      | succ k' =>
        rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_mul, Polynomial.coeff_add]
        have hc1 : (0 : ℤ) ≤ if k' + 1 = 0 then 1 else 0 := by split_ifs <;> omega
        have h1 := base3IncCarry_coeff_nonneg (n / 3) k'
        have h2' := ih (n / 3 + 1) (by omega) k'
        linarith
    · cases k with
      | zero => simp
      | succ k' => simpa using ih (n / 3) (by omega) k'

/-- **Balanced Ternary `(3 - X)` Deformation Theorem (`base3Poly_sub_balTernaryPoly_eq_three_sub_X`):**
    `base3Poly n - balTernaryPoly n = (3 - X) * balTernaryCarryPoly n`. -/
theorem base3Poly_sub_balTernaryPoly_eq_three_sub_X (n : ℕ) :
    base3Poly n - balTernaryPoly n = (3 - Polynomial.X) * balTernaryCarryPoly n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [balTernaryCarryPoly]; simp
    · rw [base3Poly_step hn, balTernaryPoly_step hn, balTernaryCarryPoly]
      have hne : n ≠ 0 := Nat.ne_of_gt hn
      simp only [hne, ↓reduceDIte]
      by_cases h2 : n % 3 = 2
      · have hdig : balTernaryStepDigit n = -1 := by simp [balTernaryStepDigit, h2]
        have hnxt : balTernaryNext n = n / 3 + 1 := by simp [balTernaryNext, h2]
        have hinc := base3Poly_succ_eisenstein (n / 3)
        have ih' := ih (n / 3 + 1) (by omega)
        simp only [h2, ↓reduceIte, Nat.cast_ofNat, map_ofNat, hdig, hnxt, map_neg, map_one]
        linear_combination Polynomial.X * hinc + Polynomial.X * ih'
      · have hdig : balTernaryStepDigit n = ((n % 3 : ℕ) : ℤ) := by simp [balTernaryStepDigit, h2]
        have hnxt : balTernaryNext n = n / 3 := by simp [balTernaryNext, h2]
        have ih' := ih (n / 3) (by omega)
        simp only [h2, ↓reduceIte, hdig, hnxt]
        linear_combination Polynomial.X * ih'

end
end CollatzSynthesis
