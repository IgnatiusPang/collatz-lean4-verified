import PerfectoidBridge.Stage1BreuilKisin
import CollatzLean.AdelicCycleBridge
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic

namespace PerfectoidBridge

open CollatzLean

/-!
# Stage 2: `WittVector 2 (ZMod 2)` Isomorphism & Joyal `δ₂`-Derivation Carry Law

1. Equips `CollatzLean.TwoAdicInt` with its canonical `CommRing` structure and builds an explicit
   ring isomorphism `twoAdicEquivPadicInt : TwoAdicInt ≃+* ℤ_[2]` and
   `twoAdicEquivWitt : TwoAdicInt ≃+* WittVector 2 (ZMod 2)`.
2. Transports `TwoAdicInt.ofNat` and `bernstein_lagarias_conjugacy` (`shortcut2Adic` ↔ `shift2Adic`)
   onto `WittVector 2 (ZMod 2)`.
3. Proves exact Witt vector addition carry formulas at index `1` (`-(a * b)` in any `CommRing`,
   matching `f2And` in `ZMod 2`), and shows that the cumulative bit-level curvature of Joyal's
   arithmetic `2`-derivation `delta2 x = (x - x ^ 2) / 2` equals `addCarries a b`, identifying
   Kummer's carry law (`kummer_popcount_add_carries`) with `δ₂`-non-additivity.
-/

private theorem mod_pow_succ_mod_s2 (z k : ℕ) : (z % 2 ^ (k + 1)) % 2 ^ k = z % 2 ^ k :=
  Nat.mod_mod_of_dvd z ⟨2, Nat.pow_succ 2 k⟩

/-- Additive zero `0 ∈ TwoAdicInt`. -/
def zero2Adic : TwoAdicInt := TwoAdicInt.ofNat 0

/-- Multiplicative identity `1 ∈ TwoAdicInt`. -/
def one2Adic : TwoAdicInt := TwoAdicInt.ofNat 1

/-- Additive inverse `-x ∈ TwoAdicInt`. -/
def neg2Adic (x : TwoAdicInt) : TwoAdicInt where
  approx k := (2 ^ k - x.approx k) % 2 ^ k
  bounded k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  coherent k := by
    have hb1 := x.bounded (k + 1)
    have hbk := x.bounded k
    have hcoh := x.coherent k
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [mod_pow_succ_mod_s2]
    obtain ⟨q, hq_lt2, hdm⟩ :
        ∃ q, q < 2 ∧ x.approx (k + 1) = 2 ^ k * q + x.approx k := by
      refine ⟨x.approx (k + 1) / 2 ^ k, ?_, ?_⟩
      · apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_comm (2 ^ k) 2, ← hpow]
        exact hb1
      · have hm := Nat.div_add_mod (x.approx (k + 1)) (2 ^ k)
        rw [hcoh] at hm
        exact hm.symm
    have hsub : 2 ^ (k + 1) - x.approx (k + 1) =
        2 ^ k * (1 - q) + (2 ^ k - x.approx k) := by
      rw [hpow, hdm]
      rcases (show q = 0 ∨ q = 1 by omega) with hq | hq <;> rw [hq] <;> omega
    rw [hsub, Nat.mul_add_mod]

/-- Ring multiplication `x * y ∈ TwoAdicInt`. -/
def mul2Adic (x y : TwoAdicInt) : TwoAdicInt where
  approx k := (x.approx k * y.approx k) % 2 ^ k
  bounded k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  coherent k := by
    have hdvd : 2 ^ k ∣ 2 ^ (k + 1) := ⟨2, Nat.pow_succ 2 k⟩
    rw [Nat.mod_mod_of_dvd _ hdvd]
    calc
      (x.approx (k + 1) * y.approx (k + 1)) % 2 ^ k
          = (x.approx (k + 1) % 2 ^ k * (y.approx (k + 1) % 2 ^ k)) % 2 ^ k := Nat.mul_mod _ _ _
      _ = (x.approx k * y.approx k) % 2 ^ k := by rw [x.coherent k, y.coherent k]

private theorem add2Adic_assoc' (x y z : TwoAdicInt) :
    add2Adic (add2Adic x y) z = add2Adic x (add2Adic y z) := by
  apply TwoAdicInt.ext; intro k
  simp only [add2Adic]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_assoc]

private theorem add2Adic_comm' (x y : TwoAdicInt) : add2Adic x y = add2Adic y x := by
  apply TwoAdicInt.ext; intro k
  simp only [add2Adic, Nat.add_comm]

private theorem zero2Adic_add' (x : TwoAdicInt) : add2Adic zero2Adic x = x := by
  apply TwoAdicInt.ext; intro k
  simp only [add2Adic, zero2Adic, TwoAdicInt.ofNat, Nat.zero_mod, Nat.zero_add]
  exact Nat.mod_eq_of_lt (x.bounded k)

private theorem add2Adic_zero' (x : TwoAdicInt) : add2Adic x zero2Adic = x := by
  rw [add2Adic_comm', zero2Adic_add']

private theorem neg2Adic_add' (x : TwoAdicInt) : add2Adic (neg2Adic x) x = zero2Adic := by
  apply TwoAdicInt.ext; intro k
  simp only [add2Adic, neg2Adic, zero2Adic, TwoAdicInt.ofNat, Nat.zero_mod]
  have hbk := x.bounded k
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsum : 2 ^ k - x.approx k + x.approx k = 2 ^ k := by omega
  rw [hsum, Nat.mod_self]

private theorem mul2Adic_assoc' (x y z : TwoAdicInt) :
    mul2Adic (mul2Adic x y) z = mul2Adic x (mul2Adic y z) := by
  apply TwoAdicInt.ext; intro k
  simp only [mul2Adic]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  conv_rhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mul_assoc]

private theorem mul2Adic_comm' (x y : TwoAdicInt) : mul2Adic x y = mul2Adic y x := by
  apply TwoAdicInt.ext; intro k
  simp only [mul2Adic, Nat.mul_comm]

private theorem one2Adic_mul' (x : TwoAdicInt) : mul2Adic one2Adic x = x := by
  apply TwoAdicInt.ext; intro k
  simp only [mul2Adic, one2Adic, TwoAdicInt.ofNat]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt (x.bounded k)]

private theorem mul2Adic_one' (x : TwoAdicInt) : mul2Adic x one2Adic = x := by
  rw [mul2Adic_comm', one2Adic_mul']

private theorem zero2Adic_mul' (x : TwoAdicInt) : mul2Adic zero2Adic x = zero2Adic := by
  apply TwoAdicInt.ext; intro k
  simp [mul2Adic, zero2Adic, TwoAdicInt.ofNat]

private theorem mul2Adic_zero' (x : TwoAdicInt) : mul2Adic x zero2Adic = zero2Adic := by
  rw [mul2Adic_comm', zero2Adic_mul']

private theorem mul2Adic_add' (x y z : TwoAdicInt) :
    mul2Adic x (add2Adic y z) = add2Adic (mul2Adic x y) (mul2Adic x z) := by
  apply TwoAdicInt.ext; intro k
  simp only [mul2Adic, add2Adic]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]

private theorem add_mul2Adic' (x y z : TwoAdicInt) :
    mul2Adic (add2Adic x y) z = add2Adic (mul2Adic x z) (mul2Adic y z) := by
  rw [mul2Adic_comm', mul2Adic_add', mul2Adic_comm' z x, mul2Adic_comm' z y]

instance : Zero TwoAdicInt := ⟨zero2Adic⟩
instance : One TwoAdicInt := ⟨one2Adic⟩
instance : Add TwoAdicInt := ⟨add2Adic⟩
instance : Mul TwoAdicInt := ⟨mul2Adic⟩
instance : Neg TwoAdicInt := ⟨neg2Adic⟩

/-- Commutative ring structure on `CollatzLean.TwoAdicInt`. -/
noncomputable instance instCommRingTwoAdicInt : CommRing TwoAdicInt where
  add := add2Adic
  zero := zero2Adic
  neg := neg2Adic
  mul := mul2Adic
  one := one2Adic
  add_assoc := add2Adic_assoc'
  zero_add := zero2Adic_add'
  add_zero := add2Adic_zero'
  neg_add_cancel := neg2Adic_add'
  add_comm := add2Adic_comm'
  mul_assoc := mul2Adic_assoc'
  one_mul := one2Adic_mul'
  mul_one := mul2Adic_one'
  zero_mul := zero2Adic_mul'
  mul_zero := mul2Adic_zero'
  left_distrib := mul2Adic_add'
  right_distrib := add_mul2Adic'
  mul_comm := mul2Adic_comm'
  nsmul := nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsmulRec
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

@[simp]
theorem twoAdic_natCast_eq_ofNat (n : ℕ) : (n : TwoAdicInt) = TwoAdicInt.ofNat n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ, ih]
    change add2Adic (TwoAdicInt.ofNat n) (TwoAdicInt.ofNat 1) = TwoAdicInt.ofNat (n + 1)
    exact add2Adic_ofNat n 1

private theorem toZModPow_val_eq_appr (z : ℤ_[2]) (k : ℕ) :
    (PadicInt.toZModPow k z).val = z.appr k := by
  change ((z.appr k : ℕ) : ZMod (2 ^ k)).val = z.appr k
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (PadicInt.appr_lt z k)]

private theorem appr_coherent (z : ℤ_[2]) (k : ℕ) : z.appr (k + 1) % 2 ^ k = z.appr k := by
  have hmem := PadicInt.appr_spec (k + 1) z
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q, hq⟩
  have hdvd : (2 : ℤ_[2]) ^ k ∣ z - ((z.appr (k + 1) : ℕ) : ℤ_[2]) := by
    refine ⟨2 * q, ?_⟩
    rw [hq, pow_succ]
    ring
  rcases hdvd with ⟨r, hr⟩
  have h1 := congrArg (PadicInt.toZModPow k) hr
  rw [map_sub, map_natCast, map_mul, map_pow, map_ofNat] at h1
  have h2k : ((2 : ZMod (2 ^ k)) ^ k) = 0 := by
    norm_cast
    exact ZMod.natCast_self (2 ^ k)
  rw [h2k, zero_mul, sub_eq_zero] at h1
  have hv := congrArg ZMod.val h1
  rw [toZModPow_val_eq_appr, ZMod.val_natCast] at hv
  exact hv.symm

/-- Canonical ring homomorphism `ℤ_[2] →+* TwoAdicInt`. -/
noncomputable def padicToTwoAdic : ℤ_[2] →+* TwoAdicInt where
  toFun z :=
    { approx := fun k => (PadicInt.toZModPow k z).val
      bounded := fun k => ZMod.val_lt _
      coherent := fun k => by
        rw [toZModPow_val_eq_appr, toZModPow_val_eq_appr]
        exact appr_coherent z k }
  map_zero' := by
    apply TwoAdicInt.ext; intro k
    change (PadicInt.toZModPow k 0).val = 0 % 2 ^ k
    simp
  map_one' := by
    apply TwoAdicInt.ext; intro k
    change (PadicInt.toZModPow k 1).val = 1 % 2 ^ k
    rw [map_one, ← Nat.cast_one, ZMod.val_natCast]
  map_add' x y := by
    apply TwoAdicInt.ext; intro k
    change (PadicInt.toZModPow k (x + y)).val =
      ((PadicInt.toZModPow k x).val + (PadicInt.toZModPow k y).val) % 2 ^ k
    rw [map_add, ZMod.val_add]
  map_mul' x y := by
    apply TwoAdicInt.ext; intro k
    change (PadicInt.toZModPow k (x * y)).val =
      ((PadicInt.toZModPow k x).val * (PadicInt.toZModPow k y).val) % 2 ^ k
    rw [map_mul, ZMod.val_mul]

private theorem padicToTwoAdic_injective : Function.Injective padicToTwoAdic := by
  intro x y hxy
  rw [← PadicInt.ext_of_toZModPow]
  intro k
  have hk := congrArg (fun w : TwoAdicInt => w.approx k) hxy
  exact ZMod.val_injective (2 ^ k) hk

private theorem twoAdic_seq_step_dvd (x : TwoAdicInt) (i : ℕ) :
    (2 : ℤ) ^ i ∣ (x.approx (i + 1) : ℤ) - (x.approx i : ℤ) := by
  have hcoh := x.coherent i
  have hdm := Nat.div_add_mod (x.approx (i + 1)) (2 ^ i)
  rw [hcoh] at hdm
  refine ⟨(x.approx (i + 1) / 2 ^ i : ℕ), ?_⟩
  have hdmz : (2 : ℤ) ^ i * ((x.approx (i + 1) / 2 ^ i : ℕ) : ℤ) + (x.approx i : ℤ) =
      (x.approx (i + 1) : ℤ) := by
    exact_mod_cast hdm
  linarith

private theorem twoAdic_seq_add_dvd (x : TwoAdicInt) (N d : ℕ) :
    (2 : ℤ) ^ N ∣ (x.approx (N + d) : ℤ) - (x.approx N : ℤ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := twoAdic_seq_step_dvd x (N + d)
    have hpow : (2 : ℤ) ^ N ∣ (2 : ℤ) ^ (N + d) := pow_dvd_pow 2 (by omega)
    have hdvd := dvd_trans hpow hstep
    have heq : (x.approx (N + (d + 1)) : ℤ) - (x.approx N : ℤ) =
        ((x.approx (N + d + 1) : ℤ) - (x.approx (N + d) : ℤ)) +
        ((x.approx (N + d) : ℤ) - (x.approx N : ℤ)) := by
      rw [← Nat.add_assoc]
      ring
    rw [heq]
    exact dvd_add hdvd ih

private theorem twoAdic_seq_isCauSeq (x : TwoAdicInt) :
    IsCauSeq (padicNorm 2) (fun n => ((x.approx n : ℤ) : ℚ)) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℚ) < 1)
  refine ⟨N, fun j hj => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨q, hq⟩ := twoAdic_seq_add_dvd x N d
  have hq_rat : (((x.approx (N + d) : ℤ) : ℚ) - ((x.approx N : ℤ) : ℚ)) =
      (2 : ℚ) ^ N * (q : ℚ) := by
    exact_mod_cast hq
  have hp2_pow : ∀ k : ℕ, padicNorm 2 ((2 : ℚ) ^ k) = (1 / 2 : ℚ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hp2 : padicNorm 2 (2 : ℚ) = (1 / 2 : ℚ) := by
        simpa [one_div] using padicNorm.padicNorm_p (by decide : 1 < 2)
      rw [pow_succ, padicNorm.mul, ih, hp2, pow_succ]
  rw [hq_rat, padicNorm.mul, hp2_pow N]
  have hq_le : padicNorm 2 (q : ℚ) ≤ 1 := padicNorm.of_int q
  have hpow_nn : 0 ≤ ((1 / 2 : ℚ) ^ N) := by positivity
  calc
    (1 / 2 : ℚ) ^ N * padicNorm 2 (q : ℚ) ≤ (1 / 2 : ℚ) ^ N * 1 :=
      mul_le_mul_of_nonneg_left hq_le hpow_nn
    _ = (1 / 2 : ℚ) ^ N := mul_one _
    _ < ε := hN

private theorem padicToTwoAdic_surjective : Function.Surjective padicToTwoAdic := by
  intro x
  let z : ℤ_[2] := PadicInt.ofIntSeq (fun k => (x.approx k : ℤ)) (twoAdic_seq_isCauSeq x)
  refine ⟨z, ?_⟩
  apply TwoAdicInt.ext; intro k
  have hto := PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun k => (x.approx k : ℤ)) 2
    (twoAdic_seq_step_dvd x) k
  change (PadicInt.toZModPow k z).val = x.approx k
  rw [hto]
  push_cast
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (x.bounded k)

/-- Explicit ring isomorphism `TwoAdicInt ≃+* ℤ_[2]`. -/
noncomputable def twoAdicEquivPadicInt : TwoAdicInt ≃+* ℤ_[2] :=
  (RingEquiv.ofBijective padicToTwoAdic
    ⟨padicToTwoAdic_injective, padicToTwoAdic_surjective⟩).symm

/-- Explicit ring isomorphism `TwoAdicInt ≃+* WittVector 2 (ZMod 2)` linking
    `CollatzLean`'s projective `2`-adic integers directly to Mathlib's `WittVector`. -/
noncomputable def twoAdicEquivWitt : TwoAdicInt ≃+* WittVector 2 (ZMod 2) :=
  twoAdicEquivPadicInt.trans (WittVector.equiv 2).symm

@[simp]
theorem twoAdicEquivWitt_ofNat (n : ℕ) :
    twoAdicEquivWitt (TwoAdicInt.ofNat n) = (n : WittVector 2 (ZMod 2)) := by
  rw [← twoAdic_natCast_eq_ofNat, map_natCast]

/-- Shortcut Collatz map transported onto `WittVector 2 (ZMod 2)`. -/
noncomputable def wittShortcut (w : WittVector 2 (ZMod 2)) : WittVector 2 (ZMod 2) :=
  twoAdicEquivWitt (shortcut2Adic (twoAdicEquivWitt.symm w))

/-- Binary left-shift transported onto `WittVector 2 (ZMod 2)`. -/
noncomputable def wittShift (w : WittVector 2 (ZMod 2)) : WittVector 2 (ZMod 2) :=
  twoAdicEquivWitt (shift2Adic (twoAdicEquivWitt.symm w))

/-- Bernstein–Lagarias parity map transported onto `WittVector 2 (ZMod 2)`. -/
noncomputable def wittParityMap (w : WittVector 2 (ZMod 2)) : WittVector 2 (ZMod 2) :=
  twoAdicEquivWitt (parityMap (twoAdicEquivWitt.symm w))

/-- Bernstein–Lagarias Shift Conjugacy (`TwoAdicConjugacy.lean`) transported onto
    `WittVector 2 (ZMod 2)`: `Φ(T_sc(w)) = σ(Φ(w))`. -/
theorem witt_bernstein_lagarias_conjugacy (w : WittVector 2 (ZMod 2)) :
    wittParityMap (wittShortcut w) = wittShift (wittParityMap w) := by
  unfold wittParityMap wittShortcut wittShift
  simp only [RingEquiv.symm_apply_apply]
  exact congrArg twoAdicEquivWitt (bernstein_lagarias_conjugacy (twoAdicEquivWitt.symm w))

/-! ### Witt Vector Addition Carry & Joyal `δ₂`-Derivation Law -/

open WittVector

@[simp]
theorem teichmuller_add_coeff_zero {R : Type*} [CommRing R] (a b : R) :
    (teichmuller 2 a + teichmuller 2 b).coeff 0 = a + b := by
  rw [WittVector.add_coeff_zero, teichmuller_coeff_zero, teichmuller_coeff_zero]

/-- Exact universal Witt carry formula at index `1` for adding two Teichmüller lifts:
    `(teichmuller 2 a + teichmuller 2 b).coeff 1 = -(a * b)` in any commutative ring `R`. -/
theorem teichmuller_add_coeff_one {R : Type*} [CommRing R] (a b : R) :
    (teichmuller 2 a + teichmuller 2 b).coeff 1 = -(a * b) := by
  let f : MvPolynomial (Fin 2) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i => if i = 0 then a else b)
  have hf0 : f (MvPolynomial.X 0) = a := by simp [f]
  have hf1 : f (MvPolynomial.X 1) = b := by simp [f]
  let w : WittVector 2 (MvPolynomial (Fin 2) ℤ) :=
    teichmuller 2 (MvPolynomial.X (0 : Fin 2)) + teichmuller 2 (MvPolynomial.X (1 : Fin 2))
  have hw : w.coeff 1 = -(MvPolynomial.X 0 * MvPolynomial.X 1) := by
    have hadd : (ghostComponent 1) w =
        (ghostComponent 1) (teichmuller 2 (MvPolynomial.X (0 : Fin 2))) +
        (ghostComponent 1) (teichmuller 2 (MvPolynomial.X (1 : Fin 2))) :=
      map_add (ghostComponent 1) _ _
    rw [ghostComponent_teichmuller, ghostComponent_teichmuller, ghostComponent_apply] at hadd
    simp only [wittPolynomial, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_zero, pow_one, Nat.sub_self, map_add, MvPolynomial.aeval_monomial,
      eq_intCast, Int.cast_one, one_mul, Finsupp.prod_single_index, pow_zero] at hadd
    have hw0 : w.coeff 0 = MvPolynomial.X 0 + MvPolynomial.X 1 := by
      simp [w, WittVector.add_coeff_zero, teichmuller_coeff_zero]
    rw [hw0] at hadd
    have hmul : (2 : MvPolynomial (Fin 2) ℤ) * w.coeff 1 =
        (2 : MvPolynomial (Fin 2) ℤ) * (-(MvPolynomial.X 0 * MvPolynomial.X 1)) := by
      linear_combination hadd
    exact mul_left_cancel₀ (by norm_num : (2 : MvPolynomial (Fin 2) ℤ) ≠ 0) hmul
  have hl : (WittVector.map f w).coeff 1 = (teichmuller 2 a + teichmuller 2 b).coeff 1 := by
    simp [w, map_add, WittVector.map_teichmuller, hf0, hf1]
  rw [← hl, WittVector.map_coeff, hw, map_neg, map_mul, hf0, hf1]

/-- Over characteristic `2` (including `ZMod 2` and `PreTilt O 2`), the Witt index-`1` carry
    of `teichmuller 2 a + teichmuller 2 b` equals `a * b` (`f2And`). -/
theorem teichmuller_add_coeff_one_charTwo {R : Type*} [CommRing R] [CharP R 2] (a b : R) :
    (teichmuller 2 a + teichmuller 2 b).coeff 1 = a * b := by
  rw [teichmuller_add_coeff_one, CharTwo.neg_eq]

/-- General index-`1` Witt carry when adding a Teichmüller lift `teichmuller 2 b` to `w`:
    `(w + teichmuller 2 b).coeff 1 = w.coeff 1 - w.coeff 0 * b`. -/
theorem add_teichmuller_coeff_one {R : Type*} [CommRing R] (w : WittVector 2 R) (b : R) :
    (w + teichmuller 2 b).coeff 1 = w.coeff 1 - w.coeff 0 * b := by
  let f : MvPolynomial (Fin 3) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R)
      (fun i => match i with | 0 => w.coeff 0 | 1 => w.coeff 1 | 2 => b)
  have hf0 : f (MvPolynomial.X 0) = w.coeff 0 := by simp [f]
  have hf1 : f (MvPolynomial.X 1) = w.coeff 1 := by simp [f]
  have hf2 : f (MvPolynomial.X 2) = b := by simp [f]
  let u : WittVector 2 (MvPolynomial (Fin 3) ℤ) :=
    WittVector.mk 2 (fun i => if i = 0 then MvPolynomial.X 0 else if i = 1 then MvPolynomial.X 1 else 0)
  let s : WittVector 2 (MvPolynomial (Fin 3) ℤ) := u + teichmuller 2 (MvPolynomial.X (2 : Fin 3))
  have hs : s.coeff 1 = MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 2 := by
    have hadd : (ghostComponent 1) s =
        (ghostComponent 1) u + (ghostComponent 1) (teichmuller 2 (MvPolynomial.X (2 : Fin 3))) :=
      map_add (ghostComponent 1) _ _
    rw [ghostComponent_teichmuller, ghostComponent_apply, ghostComponent_apply] at hadd
    simp only [wittPolynomial, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_zero, pow_one, Nat.sub_self, map_add, MvPolynomial.aeval_monomial,
      eq_intCast, Int.cast_one, one_mul, Finsupp.prod_single_index, pow_zero] at hadd
    have hu0 : u.coeff 0 = MvPolynomial.X 0 := by simp [u]
    have hu1 : u.coeff 1 = MvPolynomial.X 1 := by simp [u]
    have hs0 : s.coeff 0 = MvPolynomial.X 0 + MvPolynomial.X 2 := by
      simp [s, WittVector.add_coeff_zero, hu0, teichmuller_coeff_zero]
    rw [hu0, hu1, hs0] at hadd
    have hmul : (2 : MvPolynomial (Fin 3) ℤ) * s.coeff 1 =
        (2 : MvPolynomial (Fin 3) ℤ) * (MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 2) := by
      linear_combination hadd
    exact mul_left_cancel₀ (by norm_num : (2 : MvPolynomial (Fin 3) ℤ) ≠ 0) hmul
  have htr : WittVector.truncate 2 (WittVector.map f u) = WittVector.truncate 2 w := by
    ext ⟨i, hi⟩
    rw [WittVector.coeff_truncate, WittVector.map_coeff]
    rcases i with _ | _ | _
    · simp [u, hf0]
    · simp [u, hf1]
    · omega
  have hsum_tr : WittVector.truncate 2 (w + teichmuller 2 b) =
      WittVector.truncate 2 (WittVector.map f s) := by
    have htb : WittVector.map f (teichmuller 2 (MvPolynomial.X (2 : Fin 3))) = teichmuller 2 b := by
      rw [WittVector.map_teichmuller, hf2]
    calc
      WittVector.truncate 2 (w + teichmuller 2 b)
          = WittVector.truncate 2 w + WittVector.truncate 2 (teichmuller 2 b) := map_add _ _ _
      _ = WittVector.truncate 2 (WittVector.map f u) +
            WittVector.truncate 2 (WittVector.map f (teichmuller 2 (MvPolynomial.X (2 : Fin 3)))) := by
          rw [htr, htb]
      _ = WittVector.truncate 2 (WittVector.map f s) := by
          simp only [s, map_add]
  have hc1 := congrArg (TruncatedWittVector.coeff ⟨1, by decide⟩) hsum_tr
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, hs] at hc1
  simpa [hf0, hf1, hf2] using hc1

/-- Joyal's arithmetic `2`-derivation `δ₂(x) = (x - x²) / 2` on `ℤ`. -/
def delta2 (x : ℤ) : ℤ := (x - x ^ 2) / 2

theorem two_dvd_sub_sq (x : ℤ) : (2 : ℤ) ∣ x - x ^ 2 := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨k - 2 * k ^ 2, ?_⟩; ring
  · refine ⟨-2 * k ^ 2 - k, ?_⟩; ring

@[simp]
theorem delta2_zero : delta2 0 = 0 := by decide

@[simp]
theorem delta2_one : delta2 1 = 0 := by decide

/-- Exact Joyal `2`-derivation additivity defect law:
    `δ₂(x + y) = δ₂(x) + δ₂(y) - x * y` for all `x, y : ℤ`. -/
theorem delta2_add (x y : ℤ) : delta2 (x + y) = delta2 x + delta2 y - x * y := by
  have hx : 2 * delta2 x = x - x ^ 2 := Int.mul_ediv_cancel' (two_dvd_sub_sq x)
  have hy : 2 * delta2 y = y - y ^ 2 := Int.mul_ediv_cancel' (two_dvd_sub_sq y)
  have hxy : 2 * delta2 (x + y) = (x + y) - (x + y) ^ 2 := Int.mul_ediv_cancel' (two_dvd_sub_sq (x + y))
  linarith

/-- Binary bit-pair `δ₂`-curvature (`delta2 a + delta2 b - delta2 (a + b) = a * b`) summed
    across recursive binary addition stages. -/
def delta2Carry (a b : ℕ) : ℤ :=
  if _h : a = 0 ∨ b = 0 then 0
  else
    let da := ((a % 2 : ℕ) : ℤ)
    let db := ((b % 2 : ℕ) : ℤ)
    let q := (a % 2 + b % 2) / 2
    (delta2 da + delta2 db - delta2 (da + db)) +
      delta2Carry (a / 2) (b / 2) + delta2Carry (a / 2 + b / 2) q
termination_by a + b
decreasing_by
  all_goals omega

/-- Cumulative `δ₂`-curvature of binary addition equals `addCarries a b` (`CarryDynamics.lean`). -/
theorem delta2Carry_eq_addCarries (a b : ℕ) : delta2Carry a b = (addCarries a b : ℤ) := by
  have main : ∀ S a b : ℕ, a + b = S → delta2Carry a b = (addCarries a b : ℤ) := by
    intro S
    induction S using Nat.strong_induction_on with
    | ind S ih =>
      intro a b hS
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · rw [delta2Carry]; simp [addCarries_zero_left]
      · rcases Nat.eq_zero_or_pos b with rfl | hb
        · rw [delta2Carry]; simp [addCarries_zero_right]
        · rw [delta2Carry]
          simp only [Nat.ne_of_gt ha, Nat.ne_of_gt hb, or_self, ↓reduceDIte]
          rw [addCarries_step a b ha hb]
          have ih1 := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
          have ih2 := ih (a / 2 + b / 2 + (a % 2 + b % 2) / 2) (by omega)
            (a / 2 + b / 2) ((a % 2 + b % 2) / 2) rfl
          rw [ih1, ih2, delta2_add]
          have hbit : (((a % 2 : ℕ) : ℤ) * ((b % 2 : ℕ) : ℤ)) =
              (((a % 2 + b % 2) / 2 : ℕ) : ℤ) := by
            rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
              rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
            · rw [ha0, hb0]; decide
            · rw [ha0, hb1]; decide
            · rw [ha1, hb0]; decide
            · rw [ha1, hb1]; decide
          simp only [Nat.cast_add]
          linarith
  exact main (a + b) a b rfl

/-- Kummer's binary carry law (`kummer_popcount_add_carries`) expressed directly via `δ₂`-curvature. -/
theorem delta2_kummer_carries (a b : ℕ) :
    (popcount (a + b) : ℤ) + delta2Carry a b = (popcount a : ℤ) + (popcount b : ℤ) := by
  rw [delta2Carry_eq_addCarries]
  exact_mod_cast kummer_popcount_add_carries a b

end PerfectoidBridge
