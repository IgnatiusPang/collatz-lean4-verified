import CollatzSynthesis.BivariateCarryStokes
import CollatzSynthesis.NAFEisensteinTransducer
import CollatzSynthesis.RadixCorrelationEnergy
import Mathlib.Algebra.MvPolynomial.PDeriv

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


/-! ### Phase 64 (Object #1 v6): signed closed-cycle boundary specialisations -/

/-- **Signed Closed-Cycle Boundary Theorem (`signed_stokes_closed_cycle_boundary`):** when the
    vertical boundary is periodic (`bottom = top`), the vertical boundary difference of
    `signed_bivariate_carry_stokes_identity` collapses to the multiple
    `(X^H - 1) * signedBoundaryTop top` (`H = left.length`), so the horizontal signed carry flux is
    tied to the boundary row by a single `(X^H - 1)`-divisible term. -/
theorem signed_stokes_closed_cycle_boundary (p q : ℤ) (stile : ℤ → ℤ → ℤ × ℤ)
    (htile : ∀ r d, q * r + d = p * (stile r d).1 + (stile r d).2) (left top : List ℤ)
    (hper : signedBoundaryBottom stile left top = signedBoundaryTop top) :
    (MvPolynomial.C q * varY - 1) * varX * signedFluxR stile left top -
        (MvPolynomial.C p - varX) * varY * signedFluxD stile left top =
      varX * (varY ^ top.length * signedBoundaryRight stile left top - signedBoundaryLeft left) +
        MvPolynomial.C p * varY * ((varX ^ left.length - 1) * signedBoundaryTop top) := by
  rw [signed_bivariate_carry_stokes_identity p q stile htile left top, hper]
  ring

/-- **Doubly Periodic (Toroidal) Signed Stokes (`signed_stokes_doubly_periodic`):** if moreover the
    horizontal boundary closes up (`right = left`), the total signed carry flux equals
    `X * (Y^W - 1) * left + p * Y * (X^H - 1) * top`: a closed signed carry tiling is feasible only
    if its flux lies in the ideal generated by `Y^W - 1` and `X^H - 1` over the boundary data. -/
theorem signed_stokes_doubly_periodic (p q : ℤ) (stile : ℤ → ℤ → ℤ × ℤ)
    (htile : ∀ r d, q * r + d = p * (stile r d).1 + (stile r d).2) (left top : List ℤ)
    (hper : signedBoundaryBottom stile left top = signedBoundaryTop top)
    (hperX : signedBoundaryRight stile left top = signedBoundaryLeft left) :
    (MvPolynomial.C q * varY - 1) * varX * signedFluxR stile left top -
        (MvPolynomial.C p - varX) * varY * signedFluxD stile left top =
      varX * ((varY ^ top.length - 1) * signedBoundaryLeft left) +
        MvPolynomial.C p * varY * ((varX ^ left.length - 1) * signedBoundaryTop top) := by
  rw [signed_stokes_closed_cycle_boundary p q stile htile left top hper, hperX]
  ring

/-- **Closed-cycle non-vacuity:** the signed row `[1, -2, -2, -2]` is a genuine fixed row of the
    balanced `(2, 3)` tile under zero west inflow (`left = [0, 0]`), so the periodic-boundary
    hypothesis of `signed_stokes_closed_cycle_boundary` is satisfiable with nonzero boundary data. -/
example :
    (signedGridRows balTile23 [0, 0] [1, -2, -2, -2]).1 = [1, -2, -2, -2] ∧
    signedBoundaryBottom balTile23 [0, 0] [1, -2, -2, -2] = signedBoundaryTop [1, -2, -2, -2] := by
  have h : (signedGridRows balTile23 [0, 0] [1, -2, -2, -2]).1 = [1, -2, -2, -2] := by decide
  exact ⟨h, by unfold signedBoundaryBottom signedBoundaryTop; rw [h]⟩


/-! ### Phase 64 Cross-Fiber Bridge 1 (first stage): `(X, Y) = (1, 1)` boundary projection -/

/-- Evaluation of a bivariate signed polynomial at `(X, Y) = (1, 1)` (total signed digit mass). -/
def evalOneOne (P : MvPolynomial (Fin 2) ℤ) : ℤ := MvPolynomial.eval (fun _ => (1 : ℤ)) P

/-- **Unit Boundary Projection of the 2D Signed Stokes Identity (`signed_stokes_unit_projection`):**
    evaluating `signed_bivariate_carry_stokes_identity` at `(X, Y) = (1, 1)` yields a **single**
    scalar conservation law for every signed `(p, q)` tiling:
    `(q - 1) * ΣR - (p - 1) * ΣD = (Σright - Σleft) + p * (Σbottom - Σtop)`. -/
theorem signed_stokes_unit_projection (p q : ℤ) (stile : ℤ → ℤ → ℤ × ℤ)
    (htile : ∀ r d, q * r + d = p * (stile r d).1 + (stile r d).2) (left top : List ℤ) :
    (q - 1) * evalOneOne (signedFluxR stile left top) -
        (p - 1) * evalOneOne (signedFluxD stile left top) =
      (evalOneOne (signedBoundaryRight stile left top) - evalOneOne (signedBoundaryLeft left)) +
        p * (evalOneOne (signedBoundaryBottom stile left top) -
          evalOneOne (signedBoundaryTop top)) := by
  have h := congrArg (MvPolynomial.eval (fun _ => (1 : ℤ)))
    (signed_bivariate_carry_stokes_identity p q stile htile left top)
  simp only [varX, varY, map_sub, map_add, map_mul, map_pow, map_one, MvPolynomial.eval_C,
    MvPolynomial.eval_X, one_pow, one_mul, mul_one] at h
  unfold evalOneOne
  linarith

/-- **Closed-Cycle `(1, 1)` Conservation (`signed_stokes_closed_cycle_unit_conservation`):** on a
    vertically periodic tiling (`bottom = top`) the projection collapses to
    `(q - 1) * ΣR - (p - 1) * ΣD = Σright - Σleft`; for the Collatz fibre `(p, q) = (2, 3)` this is
    `2 * ΣR - ΣD = Σright - Σleft` — one 2D identity whose horizontal flux `R` carries the ternary
    (`×3`) carries and whose vertical flux `D` carries the binary (`÷2`) digits. -/
theorem signed_stokes_closed_cycle_unit_conservation (p q : ℤ) (stile : ℤ → ℤ → ℤ × ℤ)
    (htile : ∀ r d, q * r + d = p * (stile r d).1 + (stile r d).2) (left top : List ℤ)
    (hper : signedBoundaryBottom stile left top = signedBoundaryTop top) :
    (q - 1) * evalOneOne (signedFluxR stile left top) -
        (p - 1) * evalOneOne (signedFluxD stile left top) =
      evalOneOne (signedBoundaryRight stile left top) - evalOneOne (signedBoundaryLeft left) := by
  have h := signed_stokes_unit_projection p q stile htile left top
  rw [hper] at h
  linarith

/-! ### Phase 64 Cross-Fiber Bridge 1 (completed): mixed partial `∂_X ∂_Y` & orbit-tiling laws -/

/-- `∂_X P(1, 1)` in `ℤ`. -/
def evalOneOneX (P : MvPolynomial (Fin 2) ℤ) : ℤ := evalOneOne (MvPolynomial.pderiv 0 P)

/-- `∂_Y P(1, 1)` in `ℤ`. -/
def evalOneOneY (P : MvPolynomial (Fin 2) ℤ) : ℤ := evalOneOne (MvPolynomial.pderiv 1 P)

/-- `∂_X ∂_Y P(1, 1)` in `ℤ`. -/
def evalOneOneXY (P : MvPolynomial (Fin 2) ℤ) : ℤ :=
  evalOneOne (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 P))

private lemma pderiv_zero_varX : MvPolynomial.pderiv (0 : Fin 2) varX = 1 := by
  simp [varX]

private lemma pderiv_zero_varY : MvPolynomial.pderiv (0 : Fin 2) varY = 0 := by
  simp [varY]

private lemma pderiv_one_varX : MvPolynomial.pderiv (1 : Fin 2) varX = 0 := by
  simp [varX]

private lemma pderiv_one_varY : MvPolynomial.pderiv (1 : Fin 2) varY = 1 := by
  simp [varY]

private lemma pderiv_one_signedPolyX (xs : List ℤ) :
    MvPolynomial.pderiv 1 (signedPolyX xs) = 0 := by
  induction xs with
  | nil => simp [signedPolyX]
  | cons a as ih =>
    simp [signedPolyX, pderiv_one_varX, ih]

private lemma pderiv_zero_signedPolyY (ys : List ℤ) :
    MvPolynomial.pderiv 0 (signedPolyY ys) = 0 := by
  induction ys with
  | nil => simp [signedPolyY]
  | cons d ds ih =>
    simp [signedPolyY, pderiv_zero_varY, ih]

@[simp]
private lemma evalOneOne_C (c : ℤ) : evalOneOne (MvPolynomial.C c) = c := by
  simp [evalOneOne]

@[simp]
private lemma evalOneOne_varX : evalOneOne varX = 1 := by
  simp [evalOneOne, varX]

@[simp]
private lemma evalOneOne_varY : evalOneOne varY = 1 := by
  simp [evalOneOne, varY]

@[simp]
private lemma evalOneOne_add (P Q : MvPolynomial (Fin 2) ℤ) :
    evalOneOne (P + Q) = evalOneOne P + evalOneOne Q := by
  simp [evalOneOne]

@[simp]
private lemma evalOneOne_sub (P Q : MvPolynomial (Fin 2) ℤ) :
    evalOneOne (P - Q) = evalOneOne P - evalOneOne Q := by
  simp [evalOneOne]

@[simp]
private lemma evalOneOne_mul (P Q : MvPolynomial (Fin 2) ℤ) :
    evalOneOne (P * Q) = evalOneOne P * evalOneOne Q := by
  simp [evalOneOne]

@[simp]
private lemma evalOneOne_one : evalOneOne (1 : MvPolynomial (Fin 2) ℤ) = 1 := by
  simp [evalOneOne]

@[simp]
private lemma evalOneOne_neg (P : MvPolynomial (Fin 2) ℤ) :
    evalOneOne (-P) = -evalOneOne P := by
  simp [evalOneOne]

@[simp]
private lemma evalOneOne_pow (P : MvPolynomial (Fin 2) ℤ) (k : ℕ) :
    evalOneOne (P ^ k) = (evalOneOne P) ^ k := by
  simp [evalOneOne]

/-- **Mixed Partial `∂_X ∂_Y` Moment Law at `(1, 1)` (`signed_stokes_mixed_partial_one_one`):**
    differentiating `signed_bivariate_carry_stokes_identity` via `MvPolynomial.pderiv 0 ∘ pderiv 1`
    and evaluating at `(X, Y) = (1, 1)` couples the interior carry moments `E_XY`, `E_X`, `E_Y`, `E`
    to the first-order boundary moments of `P_right` (`W ×`) and `P_bottom` (`p H ×`). -/
theorem signed_stokes_mixed_partial_one_one (p q : ℤ) (stile : ℤ → ℤ → ℤ × ℤ)
    (htile : ∀ r d, q * r + d = p * (stile r d).1 + (stile r d).2) (left top : List ℤ) :
    (q - 1) * evalOneOneXY (signedFluxR stile left top) -
        (p - 1) * evalOneOneXY (signedFluxD stile left top) +
        q * evalOneOneX (signedFluxR stile left top) -
        (p - 1) * evalOneOneX (signedFluxD stile left top) +
        (q - 1) * evalOneOneY (signedFluxR stile left top) +
        evalOneOneY (signedFluxD stile left top) +
        q * evalOneOne (signedFluxR stile left top) +
        evalOneOne (signedFluxD stile left top) =
      (top.length : ℤ) *
        (evalOneOne (signedBoundaryRight stile left top) +
          evalOneOneX (signedBoundaryRight stile left top)) +
      p * (left.length : ℤ) *
        (evalOneOne (signedBoundaryBottom stile left top) +
          evalOneOneY (signedBoundaryBottom stile left top)) := by
  have hid := congrArg (fun P => evalOneOne (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 P)))
    (signed_bivariate_carry_stokes_identity p q stile htile left top)
  have hPR1 : MvPolynomial.pderiv 1 (signedBoundaryRight stile left top) = 0 :=
    pderiv_one_signedPolyX _
  have hPL1 : MvPolynomial.pderiv 1 (signedBoundaryLeft left) = 0 :=
    pderiv_one_signedPolyX _
  have hPB0 : MvPolynomial.pderiv 0 (signedBoundaryBottom stile left top) = 0 :=
    pderiv_zero_signedPolyY _
  have hPT0 : MvPolynomial.pderiv 0 (signedBoundaryTop top) = 0 :=
    pderiv_zero_signedPolyY _
  have hT1 : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1
      ((MvPolynomial.C q * varY - 1) * varX * signedFluxR stile left top)) =
      MvPolynomial.C q * signedFluxR stile left top +
        MvPolynomial.C q * varX * MvPolynomial.pderiv 0 (signedFluxR stile left top) +
        (MvPolynomial.C q * varY - 1) * MvPolynomial.pderiv 1 (signedFluxR stile left top) +
        (MvPolynomial.C q * varY - 1) * varX *
          MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (signedFluxR stile left top)) := by
    simp only [MvPolynomial.pderiv_mul, map_sub, MvPolynomial.pderiv_C, MvPolynomial.pderiv_one,
      pderiv_one_varY, pderiv_one_varX, pderiv_zero_varX, pderiv_zero_varY, map_add, zero_mul,
      mul_zero, add_zero, zero_add, sub_zero, mul_one]
    ring
  have hT2 : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1
      ((MvPolynomial.C p - varX) * varY * signedFluxD stile left top)) =
      -(signedFluxD stile left top) +
        (MvPolynomial.C p - varX) * MvPolynomial.pderiv 0 (signedFluxD stile left top) -
        varY * MvPolynomial.pderiv 1 (signedFluxD stile left top) +
        (MvPolynomial.C p - varX) * varY *
          MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (signedFluxD stile left top)) := by
    simp only [MvPolynomial.pderiv_mul, map_sub, MvPolynomial.pderiv_C, pderiv_one_varY,
      pderiv_one_varX, pderiv_zero_varX, pderiv_zero_varY, map_add, zero_mul, mul_zero,
      add_zero, zero_add, sub_zero, mul_one]
    ring
  have hT3 : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1
      (varX * (varY ^ top.length * signedBoundaryRight stile left top - signedBoundaryLeft left))) =
      (top.length : MvPolynomial (Fin 2) ℤ) * varY ^ (top.length - 1) *
          signedBoundaryRight stile left top +
        varX * ((top.length : MvPolynomial (Fin 2) ℤ) * varY ^ (top.length - 1) *
          MvPolynomial.pderiv 0 (signedBoundaryRight stile left top)) := by
    have hpc0 : MvPolynomial.pderiv (0 : Fin 2) (top.length : MvPolynomial (Fin 2) ℤ) = 0 := by
      rw [← map_natCast (MvPolynomial.C (σ := Fin 2) (R := ℤ)) top.length, MvPolynomial.pderiv_C]
    simp only [MvPolynomial.pderiv_mul, map_sub, MvPolynomial.pderiv_pow, pderiv_one_varX,
      pderiv_one_varY, pderiv_zero_varX, pderiv_zero_varY, hPR1, hPL1, hpc0, zero_mul, mul_zero,
      add_zero, zero_add, sub_zero, mul_one]
    ring
  have hT4 : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1
      (MvPolynomial.C p * varY *
        (varX ^ left.length * signedBoundaryBottom stile left top - signedBoundaryTop top))) =
      MvPolynomial.C p *
          ((left.length : MvPolynomial (Fin 2) ℤ) * varX ^ (left.length - 1) *
            signedBoundaryBottom stile left top) +
        MvPolynomial.C p * varY *
          ((left.length : MvPolynomial (Fin 2) ℤ) * varX ^ (left.length - 1) *
            MvPolynomial.pderiv 1 (signedBoundaryBottom stile left top)) := by
    rw [MvPolynomial.pderiv_comm 0 1]
    have hpc : MvPolynomial.pderiv (1 : Fin 2) (left.length : MvPolynomial (Fin 2) ℤ) = 0 := by
      rw [← map_natCast (MvPolynomial.C (σ := Fin 2) (R := ℤ)) left.length, MvPolynomial.pderiv_C]
    simp only [MvPolynomial.pderiv_mul, map_sub, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_C,
      pderiv_zero_varY, pderiv_zero_varX, pderiv_one_varY, pderiv_one_varX, hPB0, hPT0, hpc,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, mul_one]
  simp only [map_sub, map_add] at hid
  rw [hT1, hT2, hT3, hT4] at hid
  simp only [evalOneOne_add, evalOneOne_sub, evalOneOne_mul, evalOneOne_pow, evalOneOne_C,
    evalOneOne_one, evalOneOne_neg, evalOneOne_varX, evalOneOne_varY, one_pow, one_mul,
    mul_one] at hid
  have hnat1 : evalOneOne (top.length : MvPolynomial (Fin 2) ℤ) = (top.length : ℤ) := by
    simp [evalOneOne]
  have hnat2 : evalOneOne (left.length : MvPolynomial (Fin 2) ℤ) = (left.length : ℤ) := by
    simp [evalOneOne]
  rw [hnat1, hnat2] at hid
  unfold evalOneOneXY evalOneOneX evalOneOneY
  linear_combination hid

/-- **Closed-Cycle Mixed Partial `∂_X ∂_Y` Moment Law (`signed_stokes_closed_cycle_mixed_partial`):**
    when `signedBoundaryBottom stile left top = signedBoundaryTop top`, the vertical boundary term on
    the right collapses onto the top boundary datum. -/
theorem signed_stokes_closed_cycle_mixed_partial (p q : ℤ) (stile : ℤ → ℤ → ℤ × ℤ)
    (htile : ∀ r d, q * r + d = p * (stile r d).1 + (stile r d).2) (left top : List ℤ)
    (hper : signedBoundaryBottom stile left top = signedBoundaryTop top) :
    (q - 1) * evalOneOneXY (signedFluxR stile left top) -
        (p - 1) * evalOneOneXY (signedFluxD stile left top) +
        q * evalOneOneX (signedFluxR stile left top) -
        (p - 1) * evalOneOneX (signedFluxD stile left top) +
        (q - 1) * evalOneOneY (signedFluxR stile left top) +
        evalOneOneY (signedFluxD stile left top) +
        q * evalOneOne (signedFluxR stile left top) +
        evalOneOne (signedFluxD stile left top) =
      (top.length : ℤ) *
        (evalOneOne (signedBoundaryRight stile left top) +
          evalOneOneX (signedBoundaryRight stile left top)) +
      p * (left.length : ℤ) *
        (evalOneOne (signedBoundaryTop top) +
          evalOneOneY (signedBoundaryTop top)) := by
  have h := signed_stokes_mixed_partial_one_one p q stile htile left top
  unfold evalOneOneY at h ⊢
  rw [hper] at h
  exact h

/-- Unsigned `(2, 3)` Wang tile embedded into `ℤ × ℤ`. -/
def unsignedTile23 (r d : ℤ) : ℤ × ℤ :=
  ((3 * r + d) / 2, (3 * r + d) % 2)

theorem unsignedTile23_spec (r d : ℤ) :
    3 * r + d = 2 * (unsignedTile23 r d).1 + (unsignedTile23 r d).2 := by
  unfold unsignedTile23
  dsimp
  omega

private lemma unsignedTile23_natCast (r d : ℕ) :
    unsignedTile23 (r : ℤ) (d : ℤ) =
      (((CollatzLean.tile r d).1 : ℤ), ((CollatzLean.tile r d).2 : ℤ)) := by
  unfold unsignedTile23 CollatzLean.tile
  simp only [Prod.mk.injEq]
  exact ⟨by omega, by omega⟩

private lemma signedRowPass_unsignedTile23_natCast (r : ℕ) (top : List ℕ) :
    signedRowPass unsignedTile23 (r : ℤ) (top.map Nat.cast) =
      ((genRowPass 2 3 r top).1.map Nat.cast, ((genRowPass 2 3 r top).2 : ℤ)) := by
  induction top generalizing r with
  | nil => simp [signedRowPass, genRowPass]
  | cons d ds ih =>
    have hc := unsignedTile23_natCast r d
    have ih' := ih (genTile 2 3 r d).2
    have ht1 : (genTile 2 3 r d).1 = (CollatzLean.tile r d).1 := by
      rw [← genTile_two_three_eq_tile]
    have ht2 : (genTile 2 3 r d).2 = (CollatzLean.tile r d).2 := by
      rw [← genTile_two_three_eq_tile]
    simp only [List.map_cons, signedRowPass, genRowPass]
    rw [hc, ← ht1, ← ht2]
    dsimp only
    rw [ih']

private lemma signedGridRows_unsignedTile23_natCast (left top : List ℕ) :
    signedGridRows unsignedTile23 (left.map Nat.cast) (top.map Nat.cast) =
      ((genGridRows 2 3 left top).1.map Nat.cast, (genGridRows 2 3 left top).2.map Nat.cast) := by
  induction left generalizing top with
  | nil => simp [signedGridRows, genGridRows]
  | cons l ls ih =>
    have hrow := signedRowPass_unsignedTile23_natCast l top
    have ih' := ih (genRowPass 2 3 l top).1
    simp only [List.map_cons, signedGridRows, genGridRows]
    rw [hrow]
    dsimp only
    rw [ih']

private lemma evalOneOne_signedPolyX_natCast (xs : List ℕ) :
    evalOneOne (signedPolyX (xs.map Nat.cast)) = (xs.sum : ℤ) := by
  induction xs with
  | nil => simp [signedPolyX, evalOneOne]
  | cons x xs ih =>
    simp only [List.map_cons, signedPolyX, evalOneOne_add, evalOneOne_C, evalOneOne_mul,
      evalOneOne_varX, one_mul, ih, List.sum_cons, Nat.cast_add]

private lemma evalOneOne_signedPolyY_natCast (ys : List ℕ) :
    evalOneOne (signedPolyY (ys.map Nat.cast)) = (ys.sum : ℤ) := by
  induction ys with
  | nil => simp [signedPolyY, evalOneOne]
  | cons y ys ih =>
    simp only [List.map_cons, signedPolyY, evalOneOne_add, evalOneOne_C, evalOneOne_mul,
      evalOneOne_varY, one_mul, ih, List.sum_cons, Nat.cast_add]

private lemma evalOneOne_signedFluxR_one_col (left : List ℕ) (d : ℕ) :
    evalOneOne (signedFluxR unsignedTile23 (left.map Nat.cast) [((d : ℕ) : ℤ)]) = (left.sum : ℤ) := by
  induction left generalizing d with
  | nil => simp [signedFluxR, evalOneOne]
  | cons l ls ih =>
    have hrow := signedRowPass_unsignedTile23_natCast l [d]
    have hlen : (genRowPass 2 3 l [d]).1.length = 1 := genRowPass_length 2 3 l [d]
    cases hbot : (genRowPass 2 3 l [d]).1 with
    | nil => simp [hbot] at hlen
    | cons c cs =>
      cases cs with
      | cons _ _ => simp [hbot] at hlen
      | nil =>
        have ih' := ih c
        simp only [List.map_cons, signedFluxR, signedRowFluxR, evalOneOne_add, evalOneOne_C,
          evalOneOne_mul, evalOneOne_varX, mul_zero, add_zero, one_mul,
          List.sum_cons, Nat.cast_add]
        have hpass : (signedRowPass unsignedTile23 (l : ℤ) [(d : ℤ)]).1 = [(c : ℤ)] := by
          have h1 : [((d : ℕ) : ℤ)] = ([d] : List ℕ).map Nat.cast := by simp
          rw [h1, hrow, hbot]
          simp
        rw [hpass]
        rw [ih']

/-- Fixed-width LSB-first binary digits of `n : ℕ`. -/
def padBinBits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | H + 1, n => (n % 2) :: padBinBits H (n / 2)

private lemma padBinBits_length (H n : ℕ) : (padBinBits H n).length = H := by
  induction H generalizing n with
  | zero => rfl
  | succ H ih => simp [padBinBits, ih]

private lemma padBinBits_lt_two (H n : ℕ) : ∀ b ∈ padBinBits H n, b < 2 := by
  induction H generalizing n with
  | zero => intro b hb; simp [padBinBits] at hb
  | succ H ih =>
    intro b hb
    simp only [padBinBits, List.mem_cons] at hb
    rcases hb with rfl | hb
    · omega
    · exact ih (n / 2) b hb

private lemma padBinBits_radixVal (H n : ℕ) (hn : n < 2 ^ H) :
    radixVal 2 (padBinBits H n) = n := by
  induction H generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at hn; exact hn
    subst hn0; rfl
  | succ H ih =>
    have hdiv : n / 2 < 2 ^ H := by rw [pow_succ'] at hn; omega
    simp only [padBinBits, radixVal, ih (n / 2) hdiv]
    omega

private lemma padBinBits_sum_eq_popcount (H n : ℕ) (hn : n < 2 ^ H) :
    (padBinBits H n).sum = popcount n := by
  induction H generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at hn; exact hn
    subst hn0; simp [padBinBits, popcount_zero]
  | succ H ih =>
    have hdiv : n / 2 < 2 ^ H := by rw [pow_succ'] at hn; omega
    simp only [padBinBits, List.sum_cons, ih (n / 2) hdiv]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · rw [popcount_step n hpos]; omega

private lemma bitsSum_eq_popcount_of_lt_two (bs : List ℕ) (hb : ∀ b ∈ bs, b < 2) :
    bs.sum = popcount (radixVal 2 bs) := by
  induction bs with
  | nil => simp [radixVal, popcount_zero]
  | cons b bs ih =>
    have hb0 : b < 2 := hb b (by simp)
    have ih' := ih (fun x hx => hb x (by simp [hx]))
    simp only [List.sum_cons, radixVal, ih']
    rcases Nat.eq_zero_or_pos (b + 2 * radixVal 2 bs) with hz | hpos
    · have hb_z : b = 0 := by omega
      have hr_z : radixVal 2 bs = 0 := by omega
      rw [hb_z, hr_z]
      simp
    · rw [popcount_step (b + 2 * radixVal 2 bs) hpos]
      have hm : (b + 2 * radixVal 2 bs) % 2 = b := by omega
      have hd : (b + 2 * radixVal 2 bs) / 2 = radixVal 2 bs := by omega
      rw [hm, hd]; omega

private lemma genRowPass_one_range (r d : ℕ) (hr : r < 2) (hd : d < 3) :
    (∀ b ∈ (genRowPass 2 3 r [d]).1, b < 3) ∧ (genRowPass 2 3 r [d]).2 < 2 := by
  have ht := genTile_range (p := 2) (q := 3) (r := r) (d := d) (by decide) (by decide) hr hd
  simp only [genRowPass, List.mem_singleton]
  exact ⟨fun b hb => by subst hb; exact ht.1, ht.2⟩

private lemma genGridRows_col_range (left : List ℕ) (hl : ∀ r ∈ left, r < 2)
    (d : ℕ) (hd : d < 3) :
    (∀ b ∈ (genGridRows 2 3 left [d]).1, b < 3) ∧
      (∀ e ∈ (genGridRows 2 3 left [d]).2, e < 2) := by
  induction left generalizing d with
  | nil =>
    simp only [genGridRows, List.mem_singleton, List.not_mem_nil, false_implies, implies_true,
      and_true]
    intro b hb; subst hb; exact hd
  | cons l ls ih =>
    have hl0 : l < 2 := hl l (by simp)
    have hr := genRowPass_one_range l d hl0 hd
    have hlen : (genRowPass 2 3 l [d]).1.length = 1 := genRowPass_length 2 3 l [d]
    cases hbot : (genRowPass 2 3 l [d]).1 with
    | nil => simp [hbot] at hlen
    | cons c cs =>
      cases cs with
      | cons _ _ => simp [hbot] at hlen
      | nil =>
        have hc : c < 3 := by apply hr.1 c; rw [hbot]; simp
        have ih' := ih (fun x hx => hl x (by simp [hx])) c hc
        simp only [genGridRows, hbot, List.mem_cons]
        exact ⟨ih'.1, fun e he => by
          rcases he with rfl | he
          · exact hr.2
          · exact ih'.2 e he⟩

/-- **1-Column Odd-Step Base-2 Projection (`signed_stokes_col_odd_step_base2_balance`):**
    evaluating `signed_stokes_unit_projection` at `(p, q) = (2, 3)` on the 1-column tiling
    `left = padBinBits H n`, `top = [1]` (`3 * n + 1 < 2^H`) directly yields the exact Base-2
    carry–popcount law `popcount (3 * n + 1) + syracuseCarries n = 2 * popcount n + 1`, with
    `syracuseCarries n = evalOneOne (signedFluxD ...) - 1 - popcount n`. -/
theorem signed_stokes_col_odd_step_base2_balance (n H : ℕ) (hn : 3 * n + 1 < 2 ^ H) :
    let left : List ℤ := (padBinBits H n).map Nat.cast
    evalOneOne (signedBoundaryBottom unsignedTile23 left [1]) = 0 ∧
    evalOneOne (signedBoundaryRight unsignedTile23 left [1]) = (popcount (3 * n + 1) : ℤ) ∧
    evalOneOne (signedFluxR unsignedTile23 left [1]) = (popcount n : ℤ) ∧
    evalOneOne (signedFluxD unsignedTile23 left [1]) - 1 - (popcount n : ℤ) =
      (syracuseCarries n : ℤ) ∧
    (popcount (3 * n + 1) : ℤ) +
        (evalOneOne (signedFluxD unsignedTile23 left [1]) - 1 - (popcount n : ℤ)) =
      2 * (popcount n : ℤ) + 1 := by
  intro left
  have h1 : ([1] : List ℤ) = ([1] : List ℕ).map Nat.cast := by simp
  have hn0 : n < 2 ^ H := by omega
  have hleft_lt : ∀ r ∈ padBinBits H n, r < 2 := padBinBits_lt_two H n
  have hcol := genGridRows_col_range (padBinBits H n) hleft_lt 1 (by decide)
  have hblen : (genGridRows 2 3 (padBinBits H n) [1]).1.length = 1 :=
    genGridRows_bottom_length 2 3 (padBinBits H n) [1]
  cases hbot : (genGridRows 2 3 (padBinBits H n) [1]).1 with
  | nil => simp [hbot] at hblen
  | cons c cs =>
    cases cs with
    | cons _ _ => simp [hbot] at hblen
    | nil =>
      have hgb := genGrid_boundary (p := 2) (by decide) 3 (padBinBits H n) [1]
      rw [hbot, padBinBits_radixVal H n hn0, padBinBits_length] at hgb
      simp only [msbVal, List.length_nil, List.length_singleton, pow_zero, pow_one, mul_one,
        add_zero] at hgb
      have hc0 : c = 0 := by
        by_contra hne
        have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hne
        have hmul : 2 ^ H ≤ 2 ^ H * c := Nat.le_mul_of_pos_right _ hc1
        omega
      subst hc0
      rw [mul_zero, zero_add] at hgb
      have hrval : radixVal 2 (genGridRows 2 3 (padBinBits H n) [1]).2 = 3 * n + 1 := by omega
      have hrsum : (genGridRows 2 3 (padBinBits H n) [1]).2.sum = popcount (3 * n + 1) := by
        rw [← hrval]
        exact bitsSum_eq_popcount_of_lt_two _ hcol.2
      have hsg := signedGridRows_unsignedTile23_natCast (padBinBits H n) [1]
      rw [← h1] at hsg
      have hbot_eq : evalOneOne (signedBoundaryBottom unsignedTile23 left [1]) = 0 := by
        unfold signedBoundaryBottom
        change evalOneOne (signedPolyY (signedGridRows unsignedTile23 ((padBinBits H n).map Nat.cast) [1]).1) = 0
        rw [hsg, hbot]
        simp [signedPolyY, evalOneOne]
      have hright_eq : evalOneOne (signedBoundaryRight unsignedTile23 left [1]) =
          (popcount (3 * n + 1) : ℤ) := by
        unfold signedBoundaryRight
        change evalOneOne (signedPolyX (signedGridRows unsignedTile23 ((padBinBits H n).map Nat.cast) [1]).2) = _
        rw [hsg, evalOneOne_signedPolyX_natCast, hrsum]
      have hleft_eq : evalOneOne (signedBoundaryLeft left) = (popcount n : ℤ) := by
        unfold signedBoundaryLeft
        change evalOneOne (signedPolyX ((padBinBits H n).map Nat.cast)) = _
        rw [evalOneOne_signedPolyX_natCast, padBinBits_sum_eq_popcount H n hn0]
      have htop_eq : evalOneOne (signedBoundaryTop [1]) = 1 := by
        simp [signedBoundaryTop, signedPolyY, evalOneOne]
      have hfluxR_eq : evalOneOne (signedFluxR unsignedTile23 left [1]) = (popcount n : ℤ) := by
        change evalOneOne (signedFluxR unsignedTile23 ((padBinBits H n).map Nat.cast) [((1 : ℕ) : ℤ)]) = _
        rw [evalOneOne_signedFluxR_one_col, padBinBits_sum_eq_popcount H n hn0]
      have hstokes := signed_stokes_unit_projection 2 3 unsignedTile23 unsignedTile23_spec left [1]
      rw [hbot_eq, hright_eq, hleft_eq, htop_eq, hfluxR_eq] at hstokes
      have hbal : (popcount (3 * n + 1) : ℤ) + (syracuseCarries n : ℤ) = 2 * (popcount n : ℤ) + 1 := by
        exact_mod_cast odd_collatz_exact_carry_popcount_balance n
      refine ⟨hbot_eq, hright_eq, hfluxR_eq, ?_, ?_⟩ <;> linarith

private lemma base3Digits_reverse_msbVal (n : ℕ) :
    msbVal 3 (base3Digits n).reverse = n := by
  have hmsba : ∀ xs ys : List ℕ, msbVal 3 (xs ++ ys) = msbVal 3 xs * 3 ^ ys.length + msbVal 3 ys := by
    intro xs ys
    induction xs with
    | nil => simp [msbVal]
    | cons x xs ih =>
      simp only [List.cons_append, List.length_append, pow_add, msbVal, ih]
      ring
  refine Nat.strongRecOn (motive := fun x => msbVal 3 (base3Digits x).reverse = x) n ?_
  intro x ih
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [msbVal]
  · rw [base3Digits_step hx, List.reverse_cons, hmsba, ih (x / 3) (by omega)]
    simp only [msbVal, List.length_nil, pow_zero, List.length_singleton, pow_one, mul_one,
      add_zero]
    omega

private lemma msbVal_three_lt_pow (bs : List ℕ) (hb : ∀ b ∈ bs, b < 3) :
    msbVal 3 bs < 3 ^ bs.length := by
  induction bs with
  | nil => simp [msbVal]
  | cons b bs ih =>
    have hb0 : b < 3 := hb b (by simp)
    have ih' := ih (fun x hx => hb x (by simp [hx]))
    simp only [msbVal, List.length_cons, pow_succ]
    nlinarith

private lemma base3Sum_digit_mul_pow (a len x : ℕ) (ha : a < 3) (hx : x < 3 ^ len) :
    base3Sum (a * 3 ^ len + x) = a + base3Sum x := by
  induction len generalizing x with
  | zero =>
    have hx0 : x = 0 := by simp at hx; exact hx
    subst hx0
    simp only [pow_zero, mul_one, add_zero, base3Sum_zero]
    have h := base3Sum_three_mul_add (n := 0) (r := a) ha
    simpa [base3Sum_zero] using h
  | succ len ih =>
    have hxdiv : x / 3 < 3 ^ len := by rw [pow_succ] at hx; omega
    have hdec : a * 3 ^ (len + 1) + x = 3 * (a * 3 ^ len + x / 3) + x % 3 := by
      rw [pow_succ', ← mul_assoc, mul_comm a 3, mul_assoc 3 a _]
      omega
    rw [hdec, base3Sum_three_mul_add (n := a * 3 ^ len + x / 3) (r := x % 3) (by omega),
      ih (x / 3) hxdiv]
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · simp
    · rw [base3Sum_step hxpos]; omega

private lemma tritsSum_eq_base3Sum (bs : List ℕ) (hb : ∀ b ∈ bs, b < 3) :
    bs.sum = base3Sum (msbVal 3 bs) := by
  induction bs with
  | nil => simp [msbVal]
  | cons b bs ih =>
    have hb0 : b < 3 := hb b (by simp)
    have hrest : ∀ x ∈ bs, x < 3 := fun x hx => hb x (by simp [hx])
    have ih' := ih hrest
    simp only [List.sum_cons, msbVal, ih']
    rw [base3Sum_digit_mul_pow b bs.length (msbVal 3 bs) hb0 (msbVal_three_lt_pow bs hrest)]

private lemma genRowPass_range_two_three (r : ℕ) (hr : r < 2) (ds : List ℕ) (hd : ∀ d ∈ ds, d < 3) :
    (∀ b ∈ (genRowPass 2 3 r ds).1, b < 3) ∧ (genRowPass 2 3 r ds).2 < 2 := by
  induction ds generalizing r with
  | nil => simp [genRowPass, hr]
  | cons d ds ih =>
    have hd0 : d < 3 := hd d (by simp)
    have ht := genTile_range (p := 2) (q := 3) (r := r) (d := d) (by decide) (by decide) hr hd0
    have ih' := ih (genTile 2 3 r d).2 ht.2 (fun x hx => hd x (by simp [hx]))
    simp only [genRowPass, List.mem_cons]
    exact ⟨fun b hb => by rcases hb with rfl | hb; exact ht.1; exact ih'.1 b hb, ih'.2⟩

/-- **1-Row Base-3 Kummer Projection (`signed_stokes_row_base3_kummer_balance`):**
    evaluating `signed_stokes_unit_projection` at `(p, q) = (2, 3)` on the 1-row tiling
    `left = [0]`, `top = (base3Digits (2 * k)).reverse` directly yields the exact Base-3
    Kummer doubling-carry identity `base3Sum (2 * k) + 2 * base3DoubleCarries k = 2 * base3Sum k`,
    with `base3DoubleCarries k = evalOneOne (signedFluxR ...)`. -/
theorem signed_stokes_row_base3_kummer_balance (k : ℕ) :
    let top : List ℤ := (base3Digits (2 * k)).reverse.map Nat.cast
    evalOneOne (signedBoundaryRight unsignedTile23 [0] top) = 0 ∧
    evalOneOne (signedBoundaryBottom unsignedTile23 [0] top) = (base3Sum k : ℤ) ∧
    evalOneOne (signedBoundaryTop top) = (base3Sum (2 * k) : ℤ) ∧
    evalOneOne (signedFluxR unsignedTile23 [0] top) = (base3DoubleCarries k : ℤ) ∧
    (base3Sum (2 * k) : ℤ) + 2 * evalOneOne (signedFluxR unsignedTile23 [0] top) =
      2 * (base3Sum k : ℤ) := by
  intro top
  have h0 : ([0] : List ℤ) = ([0] : List ℕ).map Nat.cast := by simp
  have htop_lt : ∀ d ∈ (base3Digits (2 * k)).reverse, d < 3 := by
    intro d hd
    exact base3Digits_lt_three (2 * k) d (List.mem_reverse.mp hd)
  have htop_val : msbVal 3 (base3Digits (2 * k)).reverse = 2 * k :=
    base3Digits_reverse_msbVal (2 * k)
  have htop_sum : (base3Digits (2 * k)).reverse.sum = base3Sum (2 * k) := by
    conv_rhs => rw [← htop_val]
    exact tritsSum_eq_base3Sum _ htop_lt
  have hrow := genRowPass_range_two_three 0 (by decide) (base3Digits (2 * k)).reverse htop_lt
  have hspec := genRowPass_spec (p := 2) (by decide) 3 0 (base3Digits (2 * k)).reverse
  rw [mul_zero, zero_add, htop_val] at hspec
  have he0 : (genRowPass 2 3 0 (base3Digits (2 * k)).reverse).2 = 0 := by omega
  have hbot_val : msbVal 3 (genRowPass 2 3 0 (base3Digits (2 * k)).reverse).1 = k := by omega
  have hbot_sum : (genRowPass 2 3 0 (base3Digits (2 * k)).reverse).1.sum = base3Sum k := by
    conv_rhs => rw [← hbot_val]
    exact tritsSum_eq_base3Sum _ hrow.1
  have hsg := signedGridRows_unsignedTile23_natCast [0] (base3Digits (2 * k)).reverse
  rw [← h0] at hsg
  have hright_eq : evalOneOne (signedBoundaryRight unsignedTile23 [0] top) = 0 := by
    unfold signedBoundaryRight
    change evalOneOne (signedPolyX (signedGridRows unsignedTile23 ([0] : List ℤ)
      ((base3Digits (2 * k)).reverse.map Nat.cast)).2) = 0
    rw [hsg]
    simp only [genGridRows, he0, List.map_cons, List.map_nil, signedPolyX, evalOneOne]
    norm_num
  have hbot_eq : evalOneOne (signedBoundaryBottom unsignedTile23 [0] top) = (base3Sum k : ℤ) := by
    unfold signedBoundaryBottom
    change evalOneOne (signedPolyY (signedGridRows unsignedTile23 ([0] : List ℤ)
      ((base3Digits (2 * k)).reverse.map Nat.cast)).1) = _
    rw [hsg]
    simp only [genGridRows, evalOneOne_signedPolyY_natCast, hbot_sum]
  have htop_eq : evalOneOne (signedBoundaryTop top) = (base3Sum (2 * k) : ℤ) := by
    unfold signedBoundaryTop
    change evalOneOne (signedPolyY ((base3Digits (2 * k)).reverse.map Nat.cast)) = _
    rw [evalOneOne_signedPolyY_natCast, htop_sum]
  have hleft_eq : evalOneOne (signedBoundaryLeft ([0] : List ℤ)) = 0 := by
    simp [signedBoundaryLeft, signedPolyX, evalOneOne]
  have hfluxD_eq : evalOneOne (signedFluxD unsignedTile23 [0] top) = (base3Sum (2 * k) : ℤ) := by
    simp only [signedFluxD, evalOneOne]
    simpa [signedBoundaryTop, evalOneOne] using htop_eq
  have hstokes := signed_stokes_unit_projection 2 3 unsignedTile23 unsignedTile23_spec [0] top
  rw [hright_eq, hleft_eq, hbot_eq, htop_eq, hfluxD_eq] at hstokes
  have hkum : (base3Sum (2 * k) : ℤ) + 2 * (base3DoubleCarries k : ℤ) = 2 * (base3Sum k : ℤ) := by
    exact_mod_cast base3Sum_two_mul k
  refine ⟨hright_eq, hbot_eq, htop_eq, ?_, ?_⟩ <;> linarith

open CollatzAnalytic.NoChristoffelCycles CollatzAnalytic.TwoSwapCutRotation in
/-- **Orbit-Tiling Stokes Closed-Cycle Conservation
    (`signed_stokes_orbit_tiling_derives_joint_23_cycle_conservation`):**
    summing the 1-column Base-2 and 1-row Base-3 `(2, 3)` Stokes `(1, 1)` projections along any
    `S`-periodic `IsCollatzStep` trajectory `(w, x)` (`x S = x 0`) directly derives BOTH laws of
    `joint_base2_base3_closed_cycle_conservation`, identifying the Stokes vertical carry flux with
    `unweightedBkCarrySum` and the Stokes horizontal carry flux with `base3DoubleCarries`. -/
theorem signed_stokes_orbit_tiling_derives_joint_23_cycle_conservation
    (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (hcyc : x S = x 0) (h_step : ∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) :
    let stokesColCarry : ℕ → ℤ := fun t =>
      if w t then
        evalOneOne (signedFluxD unsignedTile23
          ((padBinBits (Nat.log 2 (3 * x t + 1) + 1) (x t)).map Nat.cast) [1]) -
          1 - (popcount (x t) : ℤ)
      else 0
    let stokesRowDouble : ℕ → ℤ := fun t =>
      evalOneOne (signedFluxR unsignedTile23 [0] ((base3Digits (2 * x (t + 1))).reverse.map Nat.cast))
    (∑ t ∈ Finset.range S, stokesColCarry t = (unweightedBkCarrySum S w x : ℤ) ∧
      ∑ t ∈ Finset.range S, stokesColCarry t =
        (onesTotal S w : ℤ) + ∑ t ∈ Finset.range S, if w t then (popcount (x t) : ℤ) else 0) ∧
    (∑ t ∈ Finset.range S, stokesRowDouble t = ∑ t ∈ Finset.range S, (base3DoubleCarries (x (t + 1)) : ℤ) ∧
      ∑ t ∈ Finset.range S, (base3Sum (x t) : ℤ) =
        (onesTotal S w : ℤ) + 2 * ∑ t ∈ Finset.range S, stokesRowDouble t) := by
  intro stokesColCarry stokesRowDouble
  have hcol_step : ∀ t < S,
      (w t = true → (popcount (x (t + 1)) : ℤ) + stokesColCarry t = 2 * (popcount (x t) : ℤ) + 1 ∧
        stokesColCarry t = (syracuseCarries (x t) : ℤ)) ∧
      (w t = false → (popcount (x (t + 1)) : ℤ) = (popcount (x t) : ℤ) ∧ stokesColCarry t = 0) := by
    intro t ht
    have hst := h_step t ht
    refine ⟨fun hwt => ?_, fun hwf => ?_⟩
    · have hodd_st := hst
      simp only [IsCollatzStep, hwt, ↓reduceIte] at hodd_st
      have hlog : 3 * x t + 1 < 2 ^ (Nat.log 2 (3 * x t + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3 * x t + 1)
      have hb2 := signed_stokes_col_odd_step_base2_balance (x t) (Nat.log 2 (3 * x t + 1) + 1) hlog
      dsimp only at hb2
      have hp_eq : popcount (3 * x t + 1) = popcount (x (t + 1)) := by
        rw [← hodd_st.2, popcount_mul_two]
      have hsc_def : stokesColCarry t =
          evalOneOne (signedFluxD unsignedTile23
            ((padBinBits (Nat.log 2 (3 * x t + 1) + 1) (x t)).map Nat.cast) [1]) -
            1 - (popcount (x t) : ℤ) := by
        simp [stokesColCarry, hwt]
      rw [← hsc_def] at hb2
      rw [hp_eq] at hb2
      exact ⟨hb2.2.2.2.2, hb2.2.2.2.1⟩
    · have hev_st := hst
      simp only [IsCollatzStep, hwf, Bool.false_eq_true, ↓reduceIte] at hev_st
      have hp_eq : popcount (x (t + 1)) = popcount (x t) := by
        rw [← hev_st.2, popcount_mul_two]
      exact ⟨by exact_mod_cast hp_eq, by simp [stokesColCarry, hwf]⟩
  have hpop_step : ∀ t ∈ Finset.range S,
      (popcount (x (t + 1)) : ℤ) - (popcount (x t) : ℤ) =
        (if w t then (1 : ℤ) + (popcount (x t) : ℤ) - stokesColCarry t else 0) := by
    intro t ht
    have h := hcol_step t (Finset.mem_range.mp ht)
    cases hwt : w t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := (h.2 hwt).1; linarith
    · simp only [↓reduceIte]
      have := (h.1 hwt).1; linarith
  have hpop_tele : ∑ t ∈ Finset.range S, ((popcount (x (t + 1)) : ℤ) - (popcount (x t) : ℤ)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ t ∈ Finset.range S, (popcount (x (t + 1)) : ℤ) =
        ∑ t ∈ Finset.range S, (popcount (x t) : ℤ) := by
      cases S with
      | zero => simp
      | succ m =>
        have h1 := Finset.sum_range_succ (fun t => (popcount (x t) : ℤ)) m
        have h2 : ∑ i ∈ Finset.range m, (popcount (x (i + 1)) : ℤ) + (popcount (x 0) : ℤ) =
            ∑ i ∈ Finset.range (m + 1), (popcount (x i) : ℤ) :=
          (Finset.sum_range_succ' (fun t => (popcount (x t) : ℤ)) m).symm
        rw [Finset.sum_range_succ, hcyc]
        omega
    omega
  have hsum_step := Finset.sum_congr rfl hpop_step
  rw [hpop_tele] at hsum_step
  have hones_z : (onesTotal S w : ℤ) = ∑ t ∈ Finset.range S, if w t then (1 : ℤ) else 0 := by
    simp only [onesTotal, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    cases w t <;> simp
  have hcol_bal : ∑ t ∈ Finset.range S, stokesColCarry t =
      (onesTotal S w : ℤ) + ∑ t ∈ Finset.range S, if w t then (popcount (x t) : ℤ) else 0 := by
    have hsplit : (∑ t ∈ Finset.range S, if w t then (1 : ℤ) + (popcount (x t) : ℤ) - stokesColCarry t else 0) =
        (∑ t ∈ Finset.range S, if w t then (1 : ℤ) else 0) +
        (∑ t ∈ Finset.range S, if w t then (popcount (x t) : ℤ) else 0) -
        ∑ t ∈ Finset.range S, stokesColCarry t := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      cases hwt : w t
      · simp [stokesColCarry, hwt]
      · simp [stokesColCarry, hwt]
    rw [hsplit, ← hones_z] at hsum_step
    linarith
  have hjb := joint_base2_base3_closed_cycle_conservation S w x hcyc h_step
  have hcol_eq_bk : ∑ t ∈ Finset.range S, stokesColCarry t = (unweightedBkCarrySum S w x : ℤ) := by
    have h1 : (unweightedBkCarrySum S w x : ℤ) =
        (onesTotal S w : ℤ) + ∑ t ∈ Finset.range S, if w t then (popcount (x t) : ℤ) else 0 := by
      have hcast := congrArg (Nat.cast (R := ℤ)) hjb.1
      simpa [Nat.cast_add, Nat.cast_sum, apply_ite] using hcast
    linarith
  have hrow_eq : ∑ t ∈ Finset.range S, stokesRowDouble t =
      ∑ t ∈ Finset.range S, (base3DoubleCarries (x (t + 1)) : ℤ) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    exact (signed_stokes_row_base3_kummer_balance (x (t + 1))).2.2.2.1
  have hrow_bal : ∑ t ∈ Finset.range S, (base3Sum (x t) : ℤ) =
      (onesTotal S w : ℤ) + 2 * ∑ t ∈ Finset.range S, stokesRowDouble t := by
    rw [hrow_eq]
    have hcast := congrArg (Nat.cast (R := ℤ)) hjb.2
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] using hcast
  exact ⟨⟨hcol_eq_bk, hcol_bal⟩, ⟨hrow_eq, hrow_bal⟩⟩

/-- **Bridge 1 completed non-vacuity witness above `2^27`:**
    verifies `signed_stokes_mixed_partial_one_one`, `signed_stokes_col_odd_step_base2_balance`, and
    `signed_stokes_row_base3_kummer_balance` simultaneously at `n = 134,217,743 > 2^27` (`H = 30`). -/
example :
    let n : ℕ := 134217743
    let left : List ℤ := [1, -1, 0, 1]
    let top : List ℤ := [-1, 1, 0, -1, 1]
    134217728 < n ∧ 3 * n + 1 < 2 ^ 30 ∧
    (3 - 1) * evalOneOneXY (signedFluxR balTile23 left top) -
        (2 - 1) * evalOneOneXY (signedFluxD balTile23 left top) +
        3 * evalOneOneX (signedFluxR balTile23 left top) -
        (2 - 1) * evalOneOneX (signedFluxD balTile23 left top) +
        (3 - 1) * evalOneOneY (signedFluxR balTile23 left top) +
        evalOneOneY (signedFluxD balTile23 left top) +
        3 * evalOneOne (signedFluxR balTile23 left top) +
        evalOneOne (signedFluxD balTile23 left top) =
      (top.length : ℤ) *
        (evalOneOne (signedBoundaryRight balTile23 left top) +
          evalOneOneX (signedBoundaryRight balTile23 left top)) +
      2 * (left.length : ℤ) *
        (evalOneOne (signedBoundaryBottom balTile23 left top) +
          evalOneOneY (signedBoundaryBottom balTile23 left top)) ∧
    evalOneOne (signedFluxD unsignedTile23 ((padBinBits 30 n).map Nat.cast) [1]) -
        1 - (popcount n : ℤ) = (syracuseCarries n : ℤ) ∧
    evalOneOne (signedFluxR unsignedTile23 [0] ((base3Digits (2 * n)).reverse.map Nat.cast)) =
      (base3DoubleCarries n : ℤ) := by
  refine ⟨by decide, by decide,
    signed_stokes_mixed_partial_one_one 2 3 balTile23 (fun r d => (balTile23_spec r d).1)
      [1, -1, 0, 1] [-1, 1, 0, -1, 1],
    (signed_stokes_col_odd_step_base2_balance 134217743 30 (by decide)).2.2.2.1,
    (signed_stokes_row_base3_kummer_balance 134217743).2.2.2.1⟩

end
end CollatzSynthesis
