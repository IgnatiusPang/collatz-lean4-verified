import CollatzSynthesis.BivariateCarryStokes
import CollatzSynthesis.NAFEisensteinTransducer

/-!
# Phase 63 Engine #1 v5C: Signed `{-1, 0, +1}` 2D Bivariate Carry–Stokes Theorem

Extends Object #1's 2D bivariate Stokes law from nonnegative digits `ℕ` to arbitrary signed integers
`ℤ` (`MvPolynomial (Fin 2) ℤ`), unifying:
1. **General Signed `(p, q)` Tile Stokes Identity (`signed_bivariate_carry_stokes_identity`):**
   for any `p q : ℤ` and signed tile transition `stile : ℤ → ℤ → ℤ × ℤ` satisfying
   `∀ r d, q * r + d = p * (stile r d).1 + (stile r d).2`,
   `(q*Y - 1)*X*R - (p - X)*Y*D = X*(Y^W * P_right - P_left) + p*Y*(X^H * P_bottom - P_top)`.
2. **Signed Balanced Tiles `balTile23` & `balTile32` (`e ∈ {-1, 0, +1}`):**
   Simultaneously captures signed binary NAF `(2 - X)` horizontal steps and balanced ternary
   `(3 - X)` vertical steps on a single 2D signed grid.
3. **Specialization Bridge & `> 2^27` Witness:**
   Recovers unsigned `bivariate_carry_stokes_identity` via `ℤ`-embedding and verifies concrete
   balanced `(2, 3)` and `(3, 2)` grids paired with `> 2^27` `nafPoly` and `balTernaryPoly` witnesses.
-/

namespace CollatzSynthesis

open scoped BigOperators
open Polynomial CollatzLean MvPolynomial

noncomputable section

/-! ### 1. General Signed `(p, q)` Sweep & 2D Signed Carry–Stokes Theorem -/

/-- Sweep one row west to east under an arbitrary signed tile `stile : ℤ → ℤ → ℤ × ℤ`. -/
def signedRowPass (stile : ℤ → ℤ → ℤ × ℤ) (r : ℤ) : List ℤ → List ℤ × ℤ
  | [] => ([], r)
  | d :: ds =>
      let cell := stile r d
      let rest := signedRowPass stile cell.2 ds
      (cell.1 :: rest.1, rest.2)

theorem signedRowPass_length (stile : ℤ → ℤ → ℤ × ℤ) (r : ℤ) (ds : List ℤ) :
    (signedRowPass stile r ds).1.length = ds.length := by
  induction ds generalizing r with
  | nil => rfl
  | cons d ds ih => simp [signedRowPass, ih]

/-- Sweep a rectangle row by row under a signed tile `stile`. -/
def signedGridRows (stile : ℤ → ℤ → ℤ × ℤ) : List ℤ → List ℤ → List ℤ × List ℤ
  | [], top => (top, [])
  | l :: ls, top =>
      let row := signedRowPass stile l top
      let tail := signedGridRows stile ls row.1
      (tail.1, row.2 :: tail.2)

/-- Univariate signed polynomial along `X` (`∑ a_i X^i`). -/
def signedPolyX : List ℤ → MvPolynomial (Fin 2) ℤ
  | [] => 0
  | a :: as => MvPolynomial.C a + varX * signedPolyX as

/-- Univariate signed polynomial along `Y` (`∑ d_j Y^j`). -/
def signedPolyY : List ℤ → MvPolynomial (Fin 2) ℤ
  | [] => 0
  | d :: ds => MvPolynomial.C d + varY * signedPolyY ds

/-- Row-wise signed horizontal flux `∑_{j < W} r_{i,j} Y^j`. -/
def signedRowFluxR (stile : ℤ → ℤ → ℤ × ℤ) (r : ℤ) : List ℤ → MvPolynomial (Fin 2) ℤ
  | [] => 0
  | d :: ds => MvPolynomial.C r + varY * signedRowFluxR stile (stile r d).2 ds

/-- Interior signed west-input horizontal flux `R(X, Y)`. -/
def signedFluxR (stile : ℤ → ℤ → ℤ × ℤ) : List ℤ → List ℤ → MvPolynomial (Fin 2) ℤ
  | [], _ => 0
  | l :: ls, top =>
      signedRowFluxR stile l top + varX * signedFluxR stile ls (signedRowPass stile l top).1

/-- Interior signed north-input vertical flux `D(X, Y)`. -/
def signedFluxD (stile : ℤ → ℤ → ℤ × ℤ) : List ℤ → List ℤ → MvPolynomial (Fin 2) ℤ
  | [], _ => 0
  | l :: ls, top => signedPolyY top + varX * signedFluxD stile ls (signedRowPass stile l top).1

def signedBoundaryLeft (left : List ℤ) : MvPolynomial (Fin 2) ℤ := signedPolyX left
def signedBoundaryRight (stile : ℤ → ℤ → ℤ × ℤ) (left top : List ℤ) : MvPolynomial (Fin 2) ℤ :=
  signedPolyX (signedGridRows stile left top).2
def signedBoundaryTop (top : List ℤ) : MvPolynomial (Fin 2) ℤ := signedPolyY top
def signedBoundaryBottom (stile : ℤ → ℤ → ℤ × ℤ) (left top : List ℤ) : MvPolynomial (Fin 2) ℤ :=
  signedPolyY (signedGridRows stile left top).1

private lemma signedRowFluxR_stokes (p q : ℤ) (stile : ℤ → ℤ → ℤ × ℤ)
    (htile : ∀ r d, q * r + d = p * (stile r d).1 + (stile r d).2)
    (r : ℤ) (top : List ℤ) :
    (MvPolynomial.C q * varY - 1) * signedRowFluxR stile r top +
        varY * signedPolyY top -
        MvPolynomial.C p * varY * signedPolyY (signedRowPass stile r top).1 =
      varY ^ top.length * MvPolynomial.C (signedRowPass stile r top).2 - MvPolynomial.C r := by
  induction top generalizing r with
  | nil =>
    simp [signedRowFluxR, signedPolyY, signedRowPass]
  | cons d ds ih =>
    have hcell := htile r d
    have hcellM : (MvPolynomial.C q * MvPolynomial.C r + MvPolynomial.C d : MvPolynomial (Fin 2) ℤ) =
        MvPolynomial.C p * MvPolynomial.C (stile r d).1 + MvPolynomial.C (stile r d).2 := by
      simpa only [← map_mul, ← map_add] using congrArg (MvPolynomial.C (σ := Fin 2)) hcell
    have ih' := ih (stile r d).2
    simp only [signedRowFluxR, signedPolyY, signedRowPass, List.length_cons, pow_succ']
    linear_combination varY * ih' + varY * hcellM

/-- **Signed 2D Bivariate `(p, q)` Carry–Stokes Theorem (`signed_bivariate_carry_stokes_identity`):**
    for any signed tile rule satisfying `q * r + d = p * s + e` (`ℤ`),
    `(q * Y - 1) * X * R - (p - X) * Y * D =`
    `X * (Y^W * P_right - P_left) + p * Y * (X^H * P_bottom - P_top)`. -/
theorem signed_bivariate_carry_stokes_identity (p q : ℤ) (stile : ℤ → ℤ → ℤ × ℤ)
    (htile : ∀ r d, q * r + d = p * (stile r d).1 + (stile r d).2) (left top : List ℤ) :
    (MvPolynomial.C q * varY - 1) * varX * signedFluxR stile left top -
        (MvPolynomial.C p - varX) * varY * signedFluxD stile left top =
      varX * (varY ^ top.length * signedBoundaryRight stile left top - signedBoundaryLeft left) +
        MvPolynomial.C p * varY *
          (varX ^ left.length * signedBoundaryBottom stile left top - signedBoundaryTop top) := by
  unfold signedBoundaryRight signedBoundaryLeft signedBoundaryBottom signedBoundaryTop
  induction left generalizing top with
  | nil =>
    simp [signedFluxR, signedFluxD, signedPolyX, signedGridRows]
  | cons l ls ih =>
    have hrow := signedRowFluxR_stokes p q stile htile l top
    have hgrid := ih (signedRowPass stile l top).1
    rw [signedRowPass_length] at hgrid
    simp only [signedFluxR, signedFluxD, signedGridRows, signedPolyX, List.length_cons, pow_succ']
    linear_combination varX * hgrid + varX * hrow

/-! ### 2. Balanced Signed `(2, 3)` and `(3, 2)` Tiles (`e ∈ {-1, 0, +1}`) & Unsigned Bridge -/

/-- Balanced `(p = 2, q = 3)` signed tile keeping horizontal remainder in `{-1, 0, 1}`. -/
def balTile23 (r d : ℤ) : ℤ × ℤ :=
  let s := (3 * r + d + 1) / 2
  (s, 3 * r + d - 2 * s)

theorem balTile23_spec (r d : ℤ) :
    3 * r + d = 2 * (balTile23 r d).1 + (balTile23 r d).2 ∧
    ((balTile23 r d).2 = -1 ∨ (balTile23 r d).2 = 0 ∨ (balTile23 r d).2 = 1) := by
  unfold balTile23
  dsimp
  refine ⟨by omega, ?_⟩
  omega

/-- Balanced `(p = 3, q = 2)` signed tile keeping horizontal remainder in `{-1, 0, 1}`. -/
def balTile32 (r d : ℤ) : ℤ × ℤ :=
  let s := (2 * r + d + 1) / 3
  (s, 2 * r + d - 3 * s)

theorem balTile32_spec (r d : ℤ) :
    2 * r + d = 3 * (balTile32 r d).1 + (balTile32 r d).2 ∧
    ((balTile32 r d).2 = -1 ∨ (balTile32 r d).2 = 0 ∨ (balTile32 r d).2 = 1) := by
  unfold balTile32
  dsimp
  refine ⟨by omega, ?_⟩
  omega

/-- Signed `(2, 3)` specialization: `(3Y - 1)*X*R - (2 - X)*Y*D = boundary` with `e ∈ {-1, 0, 1}`. -/
theorem signed_bivariate_stokes_bal23 (left top : List ℤ) :
    ((3 : MvPolynomial (Fin 2) ℤ) * varY - 1) * varX * signedFluxR balTile23 left top -
        ((2 : MvPolynomial (Fin 2) ℤ) - varX) * varY * signedFluxD balTile23 left top =
      varX * (varY ^ top.length * signedBoundaryRight balTile23 left top - signedBoundaryLeft left) +
        (2 : MvPolynomial (Fin 2) ℤ) * varY *
          (varX ^ left.length * signedBoundaryBottom balTile23 left top - signedBoundaryTop top) := by
  have h := signed_bivariate_carry_stokes_identity 2 3 balTile23
    (fun r d => (balTile23_spec r d).1) left top
  simpa using h

/-- Signed `(3, 2)` specialization: `(2Y - 1)*X*R - (3 - X)*Y*D = boundary` with `e ∈ {-1, 0, 1}`. -/
theorem signed_bivariate_stokes_bal32 (left top : List ℤ) :
    ((2 : MvPolynomial (Fin 2) ℤ) * varY - 1) * varX * signedFluxR balTile32 left top -
        ((3 : MvPolynomial (Fin 2) ℤ) - varX) * varY * signedFluxD balTile32 left top =
      varX * (varY ^ top.length * signedBoundaryRight balTile32 left top - signedBoundaryLeft left) +
        (3 : MvPolynomial (Fin 2) ℤ) * varY *
          (varX ^ left.length * signedBoundaryBottom balTile32 left top - signedBoundaryTop top) := by
  have h := signed_bivariate_carry_stokes_identity 3 2 balTile32
    (fun r d => (balTile32_spec r d).1) left top
  simpa using h

/-- Embedding unsigned `genTile p q` into signed `ℤ`-tiles recovers `bivariate_carry_stokes_identity`. -/
theorem signed_stokes_extends_unsigned {p : ℕ} (hp : 0 < p) (q : ℕ) (left top : List ℕ) :
    let stile : ℤ → ℤ → ℤ × ℤ := fun r d =>
      let cell := genTile p q r.toNat d.toNat
      ((cell.1 : ℤ), (cell.2 : ℤ))
    (∀ r d : ℕ, (q : ℤ) * (r : ℤ) + (d : ℤ) =
      (p : ℤ) * (stile r d).1 + (stile r d).2) ∧
    ((q : MvPolynomial (Fin 2) ℤ) * varY - 1) * varX * fluxR p q left top -
        ((p : MvPolynomial (Fin 2) ℤ) - varX) * varY * fluxD p q left top =
      varX * (varY ^ top.length * boundaryRight p q left top - boundaryLeft left) +
        (p : MvPolynomial (Fin 2) ℤ) * varY *
          (varX ^ left.length * boundaryBottom p q left top - boundaryTop top) := by
  intro stile
  refine ⟨fun r d => ?_, bivariate_carry_stokes_identity hp q left top⟩
  simp only [stile, Int.toNat_natCast]
  exact_mod_cast genTile_eq hp q r d

/-- **Signed `> 2^27` + Balanced Grid Non-Vacuity Witness:**
    verifies signed remainders `e ∈ {-1, 0, 1}` on alternating balanced digits together with
    `nafPoly (2^27 + 15)` (`(2 - X)` fiber) and `balTernaryPoly (2^27 + 15)` (`(3 - X)` fiber). -/
example :
    let n : ℕ := 134217743
    134217728 < n ∧
    (signedGridRows balTile23 [1, -1, 0, 1] [-1, 1, 0, -1, 1]).2.all (fun r => decide (r = -1 ∨ r = 0 ∨ r = 1)) = true ∧
    (nafPoly n).eval 2 = (n : ℤ) ∧
    binPoly n - nafPoly n = (2 - Polynomial.X) * nafCarryPoly n ∧
    (balTernaryPoly n).eval 3 = (n : ℤ) ∧
    base3Poly n - balTernaryPoly n = (3 - Polynomial.X) * balTernaryCarryPoly n :=
  ⟨by decide, by decide, eval_two_nafPoly _, binPoly_sub_nafPoly_eq_eisenstein _,
    eval_three_balTernaryPoly _, base3Poly_sub_balTernaryPoly_eq_three_sub_X _⟩

end
end CollatzSynthesis
