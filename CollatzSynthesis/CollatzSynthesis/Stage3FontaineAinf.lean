import CollatzSynthesis.Stage2WittDeltaCarry
import Mathlib.RingTheory.Perfection
import Mathlib.RingTheory.Perfectoid.Untilt
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.Tactic

namespace CollatzSynthesis

open WittVector

/-!
# Stage 3: Fontaine `A_inf` & the Tilting Defect Cocycle of Collatz

Constructs Fontaine's universal period ring `Ainf O := WittVector 2 (PreTilt O 2)` for any
`2`-adically complete ring `O` (`2` non-unit), equipped with:
- Residue projection `constantCoeff : Ainf O →+* PreTilt O 2` (`mod 2`),
- Fontaine's untilting ring homomorphism `thetaAinf O : Ainf O →+* O` (`WittVector.fontaineTheta O 2`),
- Proof that `[t] - 2 ∈ ker (thetaAinf O)` whenever `PreTilt.untilt t = 2`,
- Simultaneous lift `ainfOddCollatz` of tilted odd Collatz `tiltOddCollatz` (`mod 2`) and `3y + 1` (`via θ`),
- Exact `A_inf` tilting defect cocycle `collatzTiltDefect t x` measuring the failure of odd Collatz
  steps to commute with Scholze's multiplicative `untilt` map, along with its exact first Witt
  component `t * x ^ 2 + (t + 1) * x`.
-/

/-- Fontaine's universal period ring `A_inf(O) = W(PreTilt O 2)` at prime `p = 2`. -/
abbrev Ainf (O : Type*) [CommRing O] := WittVector 2 (PreTilt O 2)

/-- Fontaine's untilting ring homomorphism `θ : A_inf(O) →+* O`. -/
noncomputable def thetaAinf (O : Type*) [CommRing O] [Fact ¬IsUnit (2 : O)]
    [IsAdicComplete (Ideal.span {(2 : O)}) O] : Ainf O →+* O :=
  WittVector.fontaineTheta O 2

/-- Fundamental `A_inf` uniformizer relation: whenever `t ∈ PreTilt O 2` untilts to `2 ∈ O`,
    `[t] - 2` lies in `ker θ`. -/
theorem teichmuller_sub_two_mem_ker_thetaAinf {O : Type*} [CommRing O] [Fact ¬IsUnit (2 : O)]
    [IsAdicComplete (Ideal.span {(2 : O)}) O] {t : PreTilt O 2} (ht : PreTilt.untilt t = 2) :
    WittVector.teichmuller 2 t - 2 ∈ RingHom.ker (thetaAinf O) := by
  rw [RingHom.mem_ker, map_sub, map_ofNat]
  unfold thetaAinf
  rw [WittVector.fontaineTheta_teichmuller, ht, sub_self]

/-- The principal ideal `([t] - 2)` is contained in `ker θ` for any `2`-compatible
    pseudo-uniformizer `t` (`PreTilt.untilt t = 2`). -/
theorem span_teichmuller_sub_two_le_ker_thetaAinf {O : Type*} [CommRing O] [Fact ¬IsUnit (2 : O)]
    [IsAdicComplete (Ideal.span {(2 : O)}) O] {t : PreTilt O 2} (ht : PreTilt.untilt t = 2) :
    Ideal.span {WittVector.teichmuller 2 t - 2} ≤ RingHom.ker (thetaAinf O) := by
  rw [Ideal.span_singleton_le_iff_mem]
  exact teichmuller_sub_two_mem_ker_thetaAinf ht

/-- Residue compatibility of Fontaine's `θ` modulo `(2)` (`WittVector.mk_fontaineTheta`). -/
theorem mk_thetaAinf_eq_coeff_zero {O : Type*} [CommRing O] [Fact ¬IsUnit (2 : O)]
    [IsAdicComplete (Ideal.span {(2 : O)}) O] (w : Ainf O) :
    Ideal.Quotient.mk (Ideal.span {(2 : O)}) (thetaAinf O w) =
      PreTilt.coeff 0 (WittVector.constantCoeff w) := by
  unfold thetaAinf
  simpa [WittVector.constantCoeff_apply] using WittVector.mk_fontaineTheta w

/-- Surjectivity of `θ : A_inf(O) →+* O` when Frobenius on `O / 2O` is surjective. -/
theorem surjective_thetaAinf_of_frobenius {O : Type*} [CommRing O] [Fact ¬IsUnit (2 : O)]
    [IsAdicComplete (Ideal.span {(2 : O)}) O]
    (hsurj : Function.Surjective (frobenius (ModP O 2) 2)) :
    Function.Surjective (thetaAinf O) :=
  surjective_fontaineTheta hsurj

/-- Zero Untilting Defect on Even Steps: multiplying by `t` (`t.untilt = 2`) commutes
    multiplicatively with `PreTilt.untilt`. -/
theorem even_step_untilt_eq {O : Type*} [CommRing O] [Fact ¬IsUnit (2 : O)]
    [IsAdicComplete (Ideal.span {(2 : O)}) O] {t : PreTilt O 2} (ht : PreTilt.untilt t = 2)
    (x' : PreTilt O 2) :
    PreTilt.untilt (t * x') = 2 * PreTilt.untilt x' := by
  rw [map_mul, ht]

/-- Tilted odd Collatz step `(t + 1) * x + 1` in `PreTilt O 2` (`char 2`). -/
def tiltOddCollatz {O : Type*} [CommRing O] [Fact ¬IsUnit (2 : O)]
    (t x : PreTilt O 2) : PreTilt O 2 :=
  (t + 1) * x + 1

/-- Universal `A_inf` odd Collatz lift `([t] + 1) * w + 1` in `A_inf(O)`. -/
noncomputable def ainfOddCollatz {O : Type*} [CommRing O] [Fact ¬IsUnit (2 : O)]
    (t : PreTilt O 2) (w : Ainf O) : Ainf O :=
  (WittVector.teichmuller 2 t + 1) * w + 1

/-- Simultaneous specialization modulo `(2)`: `ainfOddCollatz t` projects via `constantCoeff`
    to `tiltOddCollatz t`. -/
@[simp]
theorem constantCoeff_ainfOddCollatz {O : Type*} [CommRing O] [Fact ¬IsUnit (2 : O)]
    (t : PreTilt O 2) (w : Ainf O) :
    WittVector.constantCoeff (ainfOddCollatz t w) =
      tiltOddCollatz t (WittVector.constantCoeff w) := by
  unfold ainfOddCollatz tiltOddCollatz
  simp only [map_add, map_mul, map_one, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero]

/-- Simultaneous specialization via Fontaine's `θ`: whenever `t.untilt = 2`,
    `ainfOddCollatz t` projects via `θ` to `y ↦ 3 * y + 1`. -/
@[simp]
theorem thetaAinf_ainfOddCollatz {O : Type*} [CommRing O] [Fact ¬IsUnit (2 : O)]
    [IsAdicComplete (Ideal.span {(2 : O)}) O] {t : PreTilt O 2} (ht : PreTilt.untilt t = 2)
    (w : Ainf O) :
    thetaAinf O (ainfOddCollatz t w) = 3 * thetaAinf O w + 1 := by
  unfold ainfOddCollatz thetaAinf
  simp only [map_add, map_mul, map_one, WittVector.fontaineTheta_teichmuller, ht]
  norm_num

/-- Exact `A_inf` Tilting Defect Cocycle of an odd Collatz step:
    measures the obstruction `([t] + 1)[x] + 1 - [(t + 1)x + 1]` in `A_inf(O)`. -/
noncomputable def collatzTiltDefect {O : Type*} [CommRing O] [Fact ¬IsUnit (2 : O)]
    (t x : PreTilt O 2) : Ainf O :=
  ainfOddCollatz t (WittVector.teichmuller 2 x) - WittVector.teichmuller 2 (tiltOddCollatz t x)

/-- The `0`-th Witt component of `collatzTiltDefect t x` vanishes identically. -/
@[simp]
theorem collatzTiltDefect_coeff_zero {O : Type*} [CommRing O] [Fact ¬IsUnit (2 : O)]
    (t x : PreTilt O 2) :
    (collatzTiltDefect t x).coeff 0 = 0 := by
  have hc : WittVector.constantCoeff (collatzTiltDefect t x) = 0 := by
    unfold collatzTiltDefect
    rw [map_sub, constantCoeff_ainfOddCollatz, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, sub_self]
  simpa [WittVector.constantCoeff_apply] using hc

/-- Because its `0`-th Witt component vanishes, `collatzTiltDefect t x` lies in the image of
    Verschiebung `V(A_inf(O))` (specifically `V` applied to its shifted Witt tail). -/
theorem collatzTiltDefect_mem_verschiebung {O : Type*} [CommRing O] [Fact ¬IsUnit (2 : O)]
    (t x : PreTilt O 2) :
    ∃ v : Ainf O, collatzTiltDefect t x = WittVector.verschiebung v := by
  refine ⟨WittVector.mk 2 (fun n => (collatzTiltDefect t x).coeff (n + 1)), ?_⟩
  ext n
  cases n with
  | zero =>
    rw [collatzTiltDefect_coeff_zero, WittVector.verschiebung_coeff_zero]
  | succ n =>
    rw [WittVector.verschiebung_coeff_succ]

/-- Exact Untilting Defect Law:
    `3 * x.untilt + 1 - (tiltOddCollatz t x).untilt = θ (collatzTiltDefect t x)`. -/
theorem thetaAinf_collatzTiltDefect {O : Type*} [CommRing O] [Fact ¬IsUnit (2 : O)]
    [IsAdicComplete (Ideal.span {(2 : O)}) O] {t : PreTilt O 2} (ht : PreTilt.untilt t = 2)
    (x : PreTilt O 2) :
    3 * PreTilt.untilt x + 1 - PreTilt.untilt (tiltOddCollatz t x) =
      thetaAinf O (collatzTiltDefect t x) := by
  unfold collatzTiltDefect
  rw [map_sub, thetaAinf_ainfOddCollatz ht]
  unfold thetaAinf
  rw [WittVector.fontaineTheta_teichmuller, WittVector.fontaineTheta_teichmuller]

/-- Explicit First Witt Carry Cocycle Formula:
    `(collatzTiltDefect t x).coeff 1 = t * x ^ 2 + (t + 1) * x` in `PreTilt O 2`,
    capturing the `2 * f2And (2n) n` (`3n` carry) and `2 * f2And (2n ⊕ n) 1` (`+1` carry)
    components of `collatzOddCarry` (`CarryDynamics.lean`) directly inside `A_inf(O)`. -/
theorem collatzTiltDefect_coeff_one {O : Type*} [CommRing O] [Fact ¬IsUnit (2 : O)]
    (t x : PreTilt O 2) :
    (collatzTiltDefect t x).coeff 1 = t * x ^ 2 + (t + 1) * x := by
  have hc0 : (collatzTiltDefect t x).coeff 0 = 0 := collatzTiltDefect_coeff_zero t x
  have hrecon : collatzTiltDefect t x + WittVector.teichmuller 2 (tiltOddCollatz t x) =
      ainfOddCollatz t (WittVector.teichmuller 2 x) := sub_add_cancel _ _
  have hc1_left :
      (collatzTiltDefect t x + WittVector.teichmuller 2 (tiltOddCollatz t x)).coeff 1 =
        (collatzTiltDefect t x).coeff 1 := by
    rw [add_teichmuller_coeff_one, hc0, zero_mul, sub_zero]
  rw [← hc1_left, hrecon]
  unfold ainfOddCollatz
  have hmul : (WittVector.teichmuller 2 t + 1) * WittVector.teichmuller 2 x =
      WittVector.teichmuller 2 (t * x) + WittVector.teichmuller 2 x := by
    rw [add_mul, one_mul, ← map_mul]
  rw [hmul]
  have hw1_0 : (WittVector.teichmuller 2 (t * x) + WittVector.teichmuller 2 x).coeff 0 =
      (t + 1) * x := by
    rw [teichmuller_add_coeff_zero]
    ring
  have hw1_1 : (WittVector.teichmuller 2 (t * x) + WittVector.teichmuller 2 x).coeff 1 =
      t * x ^ 2 := by
    rw [teichmuller_add_coeff_one_charTwo]
    ring
  have h1_teich : (1 : Ainf O) = WittVector.teichmuller 2 (1 : PreTilt O 2) := (map_one _).symm
  rw [h1_teich, add_teichmuller_coeff_one, hw1_1, hw1_0, mul_one, sub_eq_add_neg,
    CharTwo.neg_eq]

end CollatzSynthesis
