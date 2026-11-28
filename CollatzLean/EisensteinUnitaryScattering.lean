import CollatzLean.CycleCarryLaw

/-!
# Phase 58 (Frontier 1): Eisenstein Unitary Scattering `(2 - ω)` & Bit-Reversal Family

Investigates the Breuil–Kisin binary polynomial `binPoly n` on the unit circle `|z| = 1`, focusing
on the Eisenstein integer ring `ℤ[ω]` (`ω = e^{2πi/3}`, `ω² + ω + 1 = 0`):

1. **Pure-Kernel `ℤ[ω]` Arithmetic & Norm-7 Criterion (`EisensteinInt`, `dvdTwoSubOmega_iff_mod7`):**
   Proves `N(ω^k) = 1`, `N(1 + ω) = 1`, `N(2 - ω) = 7`, and exact norm-7 divisibility
   `(2 - ω) ∣ (a + bω) ↔ (a + 2b) ≡ 0 (mod 7)`.
2. **Unitary Eisenstein Scattering Law & 4-Foil Separations (`syracuse_eisenstein_scattering_dvd`,
   `eisenstein_scattering_breaks_minus_five`, `eisenstein_scattering_breaks_five_thirteen`):**
   Because `(binEisen n).re + 2 * (binEisen n).im ≡ n (mod 7)`, every odd integer satisfies
   `(2 - ω) ∣ ((1 + ω) * P_n(ω) + 1 - ω^{v₂(3n+1)} * P_{S(n)}(ω))`, whereas swapping `+1 → -1`
   at `n = 5` (`5 → 7`) or `×3 → ×5` at `n = 13` (`13 → 33`) leaves quotient remainder `(2, 0)` of
   norm `4 ≢ 0 (mod 7)`.
3. **Infinite Rising Bit-Reversal Family (`bitRevSeed`, `binDigits_syracuseStep_bitRevSeed`):**
   Constructs `bitRevSeed k := (44 * 16^(k + 1) - 9) / 5` (`> 2^27` for `k ≥ 6`, `bitRevSeed 6 =
   2,362,232,011`), proving `S(bitRevSeed k) > bitRevSeed k` and `binDigits (S(bitRevSeed k)) =
   (binDigits (bitRevSeed k)).reverse`, forcing exact spectral-modulus invariance `|P_{S(n)}(z)| =
   |P_n(z)|` across the entire unit circle (`UnitCircleMahlerBarrier.lean`).
-/

namespace CollatzLean

/-- Eisenstein integer `re + im * ω` where `ω² = -1 - ω`. -/
structure EisensteinInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace EisensteinInt

def add (a b : EisensteinInt) : EisensteinInt :=
  ⟨a.re + b.re, a.im + b.im⟩

def sub (a b : EisensteinInt) : EisensteinInt :=
  ⟨a.re - b.re, a.im - b.im⟩

def mul (a b : EisensteinInt) : EisensteinInt :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re - a.im * b.im⟩

/-- Algebraic norm `N(a + bω) = a² - ab + b²`. -/
def norm (z : EisensteinInt) : Int :=
  z.re * z.re - z.re * z.im + z.im * z.im

/-- Powers `ω^k` (`k mod 3`). -/
def omegaPow (k : Nat) : EisensteinInt :=
  match k % 3 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | _ => ⟨-1, -1⟩

/-- Divisibility by the norm-7 Eisenstein prime `2 - ω`. -/
def DvdTwoSubOmega (z : EisensteinInt) : Prop :=
  ∃ q : EisensteinInt, z = mul ⟨2, -1⟩ q

theorem norm_omegaPow (k : Nat) : norm (omegaPow k) = 1 := by
  have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hm with h | h | h <;> simp [omegaPow, norm, h]

theorem norm_one_add_omega : norm ⟨1, 1⟩ = 1 := rfl

theorem norm_two_sub_omega : norm ⟨2, -1⟩ = 7 := rfl

private theorem eisen_ext {a b : EisensteinInt} (h1 : a.re = b.re) (h2 : a.im = b.im) :
    a = b := by
  cases a
  cases b
  simp_all

/-- Exact norm-7 divisibility criterion in `ℤ[ω]`: `(2 - ω) ∣ z ↔ (z.re + 2 * z.im) % 7 = 0`. -/
theorem dvdTwoSubOmega_iff_mod7 (z : EisensteinInt) :
    DvdTwoSubOmega z ↔ (z.re + 2 * z.im) % 7 = 0 := by
  constructor
  · rintro ⟨q, hq⟩
    have hre : z.re = 2 * q.re + q.im := by
      have hr := congrArg EisensteinInt.re hq
      dsimp [mul] at hr
      omega
    have him : z.im = 2 * q.im - q.re + q.im := by
      have hi := congrArg EisensteinInt.im hq
      dsimp [mul] at hi
      omega
    have hsum : z.re + 2 * z.im = 7 * q.im := by omega
    omega
  · intro hmod
    let qim : Int := (z.re + 2 * z.im) / 7
    refine ⟨⟨3 * qim - z.im, qim⟩, eisen_ext ?_ ?_⟩
    · dsimp [mul, qim]
      omega
    · dsimp [mul, qim]
      omega

theorem omegaPow_eval2_mod7 (k : Nat) :
    ((omegaPow k).re + 2 * (omegaPow k).im) % 7 = ((2 ^ k : Nat) : Int) % 7 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    have hstep :
        (omegaPow (k + 1)).re + 2 * (omegaPow (k + 1)).im =
          2 * ((omegaPow k).re + 2 * (omegaPow k).im) - 7 * (omegaPow k).im := by
      rcases hm with h | h | h <;> simp [omegaPow, Nat.add_mod, h]
    have hmod_step :
        ((omegaPow (k + 1)).re + 2 * (omegaPow (k + 1)).im) % 7 =
          (2 * (((omegaPow k).re + 2 * (omegaPow k).im) % 7)) % 7 := by
      rw [hstep]
      omega
    have hpow_step : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by
      rw [Nat.pow_succ']
      omega
    rw [hmod_step, ih, hpow_step]
    omega

end EisensteinInt

open EisensteinInt

/-- Binary evaluation `P_n(ω) ∈ ℤ[ω]` of a natural number `n`. -/
def binEisen (n : Nat) : EisensteinInt :=
  if _h : n = 0 then ⟨0, 0⟩
  else EisensteinInt.add ⟨Int.ofNat (n % 2), 0⟩ (EisensteinInt.mul ⟨0, 1⟩ (binEisen (n / 2)))
termination_by n
decreasing_by omega

@[simp]
theorem binEisen_zero : binEisen 0 = ⟨0, 0⟩ := by
  rw [binEisen]; simp

theorem binEisen_step {n : Nat} (hn : 0 < n) :
    binEisen n =
      EisensteinInt.add ⟨Int.ofNat (n % 2), 0⟩ (EisensteinInt.mul ⟨0, 1⟩ (binEisen (n / 2))) := by
  have hne : n ≠ 0 := by omega
  rw [binEisen]
  simp [hne]

/-- Quotient homomorphism `ℤ[ω] → ℤ/7ℤ` sends `P_n(ω)` to `n mod 7`. -/
theorem binEisen_eval2_mod7 (n : Nat) :
    ((binEisen n).re + 2 * (binEisen n).im) % 7 = (n : Int) % 7 := by
  refine Nat.strongRecOn (motive := fun x => ((binEisen x).re + 2 * (binEisen x).im) % 7 = (x : Int) % 7) n ?_
  intro x ih
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [binEisen_zero]; decide
  · rw [binEisen_step hx]
    have hih := ih (x / 2) (by omega)
    let z := binEisen (x / 2)
    have hlin :
        ((EisensteinInt.add ⟨Int.ofNat (x % 2), 0⟩ (EisensteinInt.mul ⟨0, 1⟩ z)).re +
          2 * (EisensteinInt.add ⟨Int.ofNat (x % 2), 0⟩ (EisensteinInt.mul ⟨0, 1⟩ z)).im) =
          Int.ofNat (x % 2) + 2 * (z.re + 2 * z.im) - 7 * z.im := by
      dsimp only [z, EisensteinInt.add, EisensteinInt.mul]
      omega
    have hxm : (x : Int) = Int.ofNat (x % 2) + 2 * ((x / 2 : Nat) : Int) := by
      have hdm := Nat.mod_add_div x 2
      have hdm_z : ((x % 2 + 2 * (x / 2) : Nat) : Int) = (x : Int) := congrArg Int.ofNat hdm
      exact hdm_z.symm
    rw [hlin, hxm, Int.sub_emod, Int.add_emod (Int.ofNat (x % 2)),
      Int.mul_emod 2 (z.re + 2 * z.im) 7, Int.add_emod (Int.ofNat (x % 2)),
      Int.mul_emod 2 ((x / 2 : Nat) : Int) 7, hih]
    omega

/-- Raw unit-circle Eisenstein Syracuse defect `(1 + ω) * P_n(ω) + 1 - ω^v * P_{S(n)}(ω)`. -/
def syracuseEisenDefect (n : Nat) : EisensteinInt :=
  EisensteinInt.sub
    (EisensteinInt.add (EisensteinInt.mul ⟨1, 1⟩ (binEisen n)) ⟨1, 0⟩)
    (EisensteinInt.mul (omegaPow (syracuseVal n)) (binEisen (syracuseStep n)))

private theorem mul_one_add_omega_eval2_mod7 (z : EisensteinInt) :
    ((EisensteinInt.mul ⟨1, 1⟩ z).re + 2 * (EisensteinInt.mul ⟨1, 1⟩ z).im) % 7 =
      (3 * (z.re + 2 * z.im)) % 7 := by
  have hlin :
      (EisensteinInt.mul ⟨1, 1⟩ z).re + 2 * (EisensteinInt.mul ⟨1, 1⟩ z).im =
        3 * (z.re + 2 * z.im) - 7 * z.im := by
    dsimp [EisensteinInt.mul]
    omega
  rw [hlin]
  omega

private theorem mul_omegaPow_eval2_mod7 (k : Nat) (z : EisensteinInt) :
    ((EisensteinInt.mul (omegaPow k) z).re + 2 * (EisensteinInt.mul (omegaPow k) z).im) % 7 =
      ((((omegaPow k).re + 2 * (omegaPow k).im) % 7) * ((z.re + 2 * z.im) % 7)) % 7 := by
  have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hm with h | h | h
  · have hlin :
        (EisensteinInt.mul (omegaPow k) z).re + 2 * (EisensteinInt.mul (omegaPow k) z).im =
          z.re + 2 * z.im := by
      simp [omegaPow, h, EisensteinInt.mul]
    have hcoeff : (omegaPow k).re + 2 * (omegaPow k).im = 1 := by simp [omegaPow, h]
    rw [hlin, hcoeff]
    omega
  · have hlin :
        (EisensteinInt.mul (omegaPow k) z).re + 2 * (EisensteinInt.mul (omegaPow k) z).im =
          2 * (z.re + 2 * z.im) - 7 * z.im := by
      simp [omegaPow, h, EisensteinInt.mul]
      omega
    have hcoeff : (omegaPow k).re + 2 * (omegaPow k).im = 2 := by simp [omegaPow, h]
    rw [hlin, hcoeff]
    omega
  · have hlin :
        (EisensteinInt.mul (omegaPow k) z).re + 2 * (EisensteinInt.mul (omegaPow k) z).im =
          4 * (z.re + 2 * z.im) - 7 * z.re - 7 * z.im := by
      simp [omegaPow, h, EisensteinInt.mul]
      omega
    have hcoeff : ((omegaPow k).re + 2 * (omegaPow k).im) % 7 = 4 := by
      simp [omegaPow, h]
    rw [hlin, hcoeff]
    omega

/-- **Unitary Eisenstein Scattering Law:**
    for every `n : Nat`, `(2 - ω)` divides `(1 + ω) * P_n(ω) + 1 - ω^{v₂(3n+1)} * P_{S(n)}(ω)` in `ℤ[ω]`. -/
theorem syracuse_eisenstein_scattering_dvd (n : Nat) :
    DvdTwoSubOmega (syracuseEisenDefect n) := by
  rw [dvdTwoSubOmega_iff_mod7]
  dsimp only [syracuseEisenDefect, EisensteinInt.sub, EisensteinInt.add]
  have hL :
      ((EisensteinInt.mul ⟨1, 1⟩ (binEisen n)).re + 1 +
          2 * (EisensteinInt.mul ⟨1, 1⟩ (binEisen n)).im) % 7 =
        (3 * (n : Int) + 1) % 7 := by
    have h1 := mul_one_add_omega_eval2_mod7 (binEisen n)
    have h2 := binEisen_eval2_mod7 n
    omega
  have hR :
      ((EisensteinInt.mul (omegaPow (syracuseVal n)) (binEisen (syracuseStep n))).re +
          2 * (EisensteinInt.mul (omegaPow (syracuseVal n)) (binEisen (syracuseStep n))).im) % 7 =
        (((((2 ^ syracuseVal n : Nat) : Int) % 7) * ((syracuseStep n : Int) % 7))) % 7 := by
    rw [mul_omegaPow_eval2_mod7, omegaPow_eval2_mod7, binEisen_eval2_mod7]
  have hfac : 2 ^ syracuseVal n * syracuseStep n = 3 * n + 1 :=
    two_pow_val2_mul_oddPart (3 * n + 1) (by omega)
  have hfac_mod :
      ((3 * (n : Int) + 1) % 7) =
        (((((2 ^ syracuseVal n : Nat) : Int) % 7) * ((syracuseStep n : Int) % 7))) % 7 := by
    have hmul_z : ((2 ^ syracuseVal n : Nat) : Int) * (syracuseStep n : Int) = 3 * (n : Int) + 1 := by
      exact_mod_cast hfac
    rw [← hmul_z, Int.mul_emod]
  omega

private def binEisenFuel : Nat → Nat → EisensteinInt
  | 0, _ => ⟨0, 0⟩
  | fuel + 1, n =>
    if n = 0 then ⟨0, 0⟩
    else EisensteinInt.add ⟨Int.ofNat (n % 2), 0⟩ (EisensteinInt.mul ⟨0, 1⟩ (binEisenFuel fuel (n / 2)))

private theorem binEisenFuel_eq_binEisen :
    ∀ fuel n : Nat, n < 2 ^ fuel → binEisenFuel fuel n = binEisen n
  | 0, n, hn => by
    have hz : n = 0 := by
      have : 2 ^ 0 = 1 := rfl
      omega
    subst hz
    simp [binEisenFuel]
  | fuel + 1, n, hn => by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [binEisenFuel]
    · have hne : n ≠ 0 := by omega
      have hdiv : n / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hn
        omega
      rw [binEisenFuel]
      simp only [hne, ↓reduceIte, binEisen_step hpos]
      rw [binEisenFuel_eq_binEisen fuel (n / 2) hdiv]

/-- Generic step defect when substituting external `(n, v, sn)` pairs (for 4-foil separation). -/
def genEisenDefect (n v sn : Nat) : EisensteinInt :=
  EisensteinInt.sub
    (EisensteinInt.add (EisensteinInt.mul ⟨1, 1⟩ (binEisen n)) ⟨1, 0⟩)
    (EisensteinInt.mul (omegaPow v) (binEisen sn))

/-- **Foil 1 Separation (`3n - 1` at `n = 5 → 7`):**
    Eisenstein scattering divisibility fails (`norm = 4 ≢ 0 (mod 7)`). -/
theorem eisenstein_scattering_breaks_minus_five :
    genEisenDefect 5 1 7 = ⟨2, 0⟩ ∧ ¬ DvdTwoSubOmega (genEisenDefect 5 1 7) := by
  have hb5 : binEisen 5 = binEisenFuel 8 5 := (binEisenFuel_eq_binEisen 8 5 (by decide)).symm
  have hb7 : binEisen 7 = binEisenFuel 8 7 := (binEisenFuel_eq_binEisen 8 7 (by decide)).symm
  have hval : genEisenDefect 5 1 7 = ⟨2, 0⟩ := by
    unfold genEisenDefect
    rw [hb5, hb7]
    decide
  refine ⟨hval, ?_⟩
  rw [dvdTwoSubOmega_iff_mod7, hval]
  decide

/-- **Foil 3 Separation (`5n + 1` at `n = 13 → 33`):**
    Eisenstein scattering divisibility fails (`norm = 4 ≢ 0 (mod 7)`). -/
theorem eisenstein_scattering_breaks_five_thirteen :
    genEisenDefect 13 1 33 = ⟨2, 0⟩ ∧ ¬ DvdTwoSubOmega (genEisenDefect 13 1 33) := by
  have hb13 : binEisen 13 = binEisenFuel 8 13 := (binEisenFuel_eq_binEisen 8 13 (by decide)).symm
  have hb33 : binEisen 33 = binEisenFuel 8 33 := (binEisenFuel_eq_binEisen 8 33 (by decide)).symm
  have hval : genEisenDefect 13 1 33 = ⟨2, 0⟩ := by
    unfold genEisenDefect
    rw [hb13, hb33]
    decide
  refine ⟨hval, ?_⟩
  rw [dvdTwoSubOmega_iff_mod7, hval]
  decide

/-! ### 2. Canonical Binary Digits & Infinite Rising Bit-Reversal Family -/

/-- Canonical LSB-first `{0, 1}` digit list of `n : Nat`. -/
def binDigits (n : Nat) : List Nat :=
  if _h : n = 0 then []
  else (n % 2) :: binDigits (n / 2)
termination_by n
decreasing_by omega

@[simp]
theorem binDigits_zero : binDigits 0 = [] := by
  rw [binDigits]; simp

theorem binDigits_step {n : Nat} (hn : 0 < n) :
    binDigits n = (n % 2) :: binDigits (n / 2) := by
  have hne : n ≠ 0 := by omega
  rw [binDigits]
  simp [hne]

/-- Evaluate an LSB-first `{0, 1}` list to `Nat`. -/
def binVal : List Nat → Nat
  | [] => 0
  | d :: ds => d + 2 * binVal ds

/-- Canonical predicate (no trailing MSB zeros) guaranteeing `binDigits (binVal ds) = ds`. -/
def IsCanonicalBin : List Nat → Prop
  | [] => True
  | [d] => d = 1
  | d :: d' :: ds => d < 2 ∧ IsCanonicalBin (d' :: ds)

private theorem isCanonicalBin_cons_of_ne_nil {d : Nat} {ds : List Nat}
    (hd : d < 2) (hne : ds ≠ []) (hds : IsCanonicalBin ds) :
    IsCanonicalBin (d :: ds) := by
  cases ds with
  | nil => exact False.elim (hne rfl)
  | cons d' ds' => exact ⟨hd, hds⟩

private theorem binVal_pos_of_canonical {d : Nat} {ds : List Nat}
    (h : IsCanonicalBin (d :: ds)) : 0 < binVal (d :: ds) := by
  induction ds generalizing d with
  | nil =>
    simp only [IsCanonicalBin] at h
    simp [binVal, h]
  | cons d' ds' ih =>
    simp only [IsCanonicalBin] at h
    have hpos := ih h.2
    simp only [binVal] at hpos ⊢
    omega

theorem binDigits_of_binVal_canonical (ds : List Nat) (h : IsCanonicalBin ds) :
    binDigits (binVal ds) = ds := by
  induction ds with
  | nil => simp [binVal]
  | cons d ds ih =>
    have hpos := binVal_pos_of_canonical h
    rw [binDigits_step hpos]
    cases ds with
    | nil =>
      simp only [IsCanonicalBin] at h
      simp [binVal, h]
    | cons d' ds' =>
      simp only [IsCanonicalBin] at h
      have ih' := ih h.2
      simp only [binVal]
      have hmod : (d + 2 * (d' + 2 * binVal ds')) % 2 = d := by omega
      have hdiv : (d + 2 * (d' + 2 * binVal ds')) / 2 = d' + 2 * binVal ds' := by omega
      rw [hmod, hdiv]
      exact congrArg (d :: ·) ih'

private theorem binVal_append (xs ys : List Nat) :
    binVal (xs ++ ys) = binVal xs + 2 ^ xs.length * binVal ys := by
  induction xs with
  | nil => simp [binVal]
  | cons x xs ih =>
    simp only [List.cons_append, binVal, List.length_cons, Nat.pow_succ, ih]
    rw [Nat.mul_add, ← Nat.mul_assoc 2 (2 ^ xs.length), Nat.mul_comm 2 (2 ^ xs.length)]
    omega

private def repeatNibble (pat : List Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => pat ++ repeatNibble pat k

private theorem repeatNibble_length (pat : List Nat) (hlen : pat.length = 4) (k : Nat) :
    (repeatNibble pat k).length = 4 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [repeatNibble, List.length_append, hlen, ih]
    omega

private theorem repeatNibble_reverse (pat : List Nat) (k : Nat) :
    (repeatNibble pat k).reverse = repeatNibble pat.reverse k := by
  have hsnoc : ∀ m : Nat, repeatNibble pat.reverse m ++ pat.reverse = pat.reverse ++ repeatNibble pat.reverse m := by
    intro m
    induction m with
    | zero => simp [repeatNibble]
    | succ m ihm =>
      simp only [repeatNibble, List.append_assoc] at ihm ⊢
      rw [← ihm]
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [repeatNibble, List.reverse_append, ih]
    exact hsnoc k

private theorem isCanonicalBin_append_of_right {xs ys : List Nat}
    (hxs : ∀ d ∈ xs, d < 2) (hne : ys ≠ []) (hys : IsCanonicalBin ys) :
    IsCanonicalBin (xs ++ ys) := by
  induction xs with
  | nil => exact hys
  | cons x xs ih =>
    have hx : x < 2 := hxs x (by simp)
    have hrest : ∀ d ∈ xs, d < 2 := fun d hd => hxs d (by simp [hd])
    have hne' : xs ++ ys ≠ [] := by
      intro h
      cases xs <;> simp_all
    rw [List.cons_append]
    exact isCanonicalBin_cons_of_ne_nil hx hne' (ih hrest)

private theorem sixteens_mod_five (e : Nat) : 16 ^ e % 5 = 1 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [Nat.pow_succ]
    omega

private theorem sixteens_ge_one (e : Nat) : 1 ≤ 16 ^ e := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [Nat.pow_succ]
    omega

/-- Infinite rising bit-reversal family `(44 * 16^(k + 1) - 9) / 5` (`> 2^27` for `k ≥ 6`). -/
def bitRevSeed (k : Nat) : Nat :=
  (44 * 16 ^ (k + 1) - 9) / 5

/-- Bit-reversed image `(66 * 16^(k + 1) - 11) / 5` of `bitRevSeed k` under `syracuseStep`. -/
def bitRevTarget (k : Nat) : Nat :=
  (66 * 16 ^ (k + 1) - 11) / 5

theorem five_mul_bitRevSeed (k : Nat) :
    5 * bitRevSeed k = 44 * 16 ^ (k + 1) - 9 := by
  have hm := sixteens_mod_five (k + 1)
  have hge := sixteens_ge_one (k + 1)
  unfold bitRevSeed
  omega

theorem five_mul_bitRevTarget (k : Nat) :
    5 * bitRevTarget k = 66 * 16 ^ (k + 1) - 11 := by
  have hm := sixteens_mod_five (k + 1)
  have hge := sixteens_ge_one (k + 1)
  unfold bitRevTarget
  omega

theorem bitRevSeed_odd (k : Nat) : bitRevSeed k % 2 = 1 := by
  have h5 := five_mul_bitRevSeed k
  have hge := sixteens_ge_one (k + 1)
  have hev : 16 ^ (k + 1) % 2 = 0 := by
    rw [Nat.pow_succ]
    omega
  omega

theorem bitRevSeed_strictMono (k : Nat) : bitRevSeed k < bitRevSeed (k + 1) := by
  have h1 := five_mul_bitRevSeed k
  have h2 := five_mul_bitRevSeed (k + 1)
  have hp : 16 ^ (k + 1 + 1) = 16 ^ (k + 1) * 16 := Nat.pow_succ 16 (k + 1)
  have hge := sixteens_ge_one (k + 1)
  omega

theorem lt_bitRevSeed (k : Nat) : k < bitRevSeed k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hs := bitRevSeed_strictMono k
    omega

theorem bitRevSeed_six_gt_134m : 134217728 < bitRevSeed 6 := by
  decide

private theorem oddPart_two_mul_odd_eisen (m : Nat) (hm : m % 2 = 1) : oddPart (2 * m) = m := by
  have hpos : 0 < 2 * m ∧ (2 * m) % 2 = 0 := by omega
  have h1 : oddPart (2 * m) = oddPart ((2 * m) / 2) := by
    rw [oddPart]; simp [hpos]
  have hdiv : (2 * m) / 2 = m := by omega
  have hno : ¬ (0 < m ∧ m % 2 = 0) := by omega
  have h2 : oddPart m = m := by
    rw [oddPart]; simp [hno]
  rw [h1, hdiv, h2]

theorem syracuseStep_bitRevSeed (k : Nat) :
    syracuseStep (bitRevSeed k) = bitRevTarget k := by
  have h1 := five_mul_bitRevSeed k
  have h2 := five_mul_bitRevTarget k
  have hge := sixteens_ge_one (k + 1)
  have hev : 16 ^ (k + 1) % 2 = 0 := by
    rw [Nat.pow_succ]
    omega
  have hmul : 3 * bitRevSeed k + 1 = 2 * bitRevTarget k := by omega
  have hodd : bitRevTarget k % 2 = 1 := by omega
  unfold syracuseStep
  rw [hmul]
  exact oddPart_two_mul_odd_eisen _ hodd

theorem bitRevSeed_lt_syracuse (k : Nat) :
    bitRevSeed k < syracuseStep (bitRevSeed k) := by
  rw [syracuseStep_bitRevSeed]
  have h1 := five_mul_bitRevSeed k
  have h2 := five_mul_bitRevTarget k
  have hge := sixteens_ge_one (k + 1)
  omega

private theorem binVal_rep0011 (k : Nat) :
    5 * binVal (repeatNibble [0, 0, 1, 1] k) = 4 * (16 ^ k - 1) := by
  induction k with
  | zero => simp [repeatNibble, binVal]
  | succ k ih =>
    simp only [repeatNibble, binVal_append]
    have hpat : binVal [0, 0, 1, 1] = 12 := by decide
    have hlen : ([0, 0, 1, 1] : List Nat).length = 4 := by decide
    have h24 : 2 ^ 4 = 16 := by decide
    have hge := sixteens_ge_one k
    have hp : 16 ^ (k + 1) = 16 ^ k * 16 := Nat.pow_succ 16 k
    rw [hpat, hlen, h24]
    omega

private theorem binVal_rep1100 (k : Nat) :
    5 * binVal (repeatNibble [1, 1, 0, 0] k) = 16 ^ k - 1 := by
  induction k with
  | zero => simp [repeatNibble, binVal]
  | succ k ih =>
    simp only [repeatNibble, binVal_append]
    have hpat : binVal [1, 1, 0, 0] = 3 := by decide
    have hlen : ([1, 1, 0, 0] : List Nat).length = 4 := by decide
    have h24 : 2 ^ 4 = 16 := by decide
    have hge := sixteens_ge_one k
    have hp : 16 ^ (k + 1) = 16 ^ k * 16 := Nat.pow_succ 16 k
    rw [hpat, hlen, h24]
    omega

private theorem binDigits_bitRevSeed (k : Nat) :
    binDigits (bitRevSeed k) = [1, 1, 0, 1] ++ repeatNibble [0, 0, 1, 1] k ++ [0, 0, 0, 1] := by
  have hcan : IsCanonicalBin ([1, 1, 0, 1] ++ repeatNibble [0, 0, 1, 1] k ++ [0, 0, 0, 1]) := by
    rw [List.append_assoc]
    apply isCanonicalBin_append_of_right
    · intro d hd
      simp at hd
      omega
    · simp
    · apply isCanonicalBin_append_of_right
      · induction k with
        | zero => simp [repeatNibble]
        | succ k ih =>
          intro d hd
          simp only [repeatNibble, List.mem_append] at hd
          rcases hd with hd | hd
          · simp at hd; omega
          · exact ih d hd
      · simp
      · simp [IsCanonicalBin]
  have hval : binVal ([1, 1, 0, 1] ++ repeatNibble [0, 0, 1, 1] k ++ [0, 0, 0, 1]) = bitRevSeed k := by
    rw [List.append_assoc, binVal_append, binVal_append]
    have hpre : binVal [1, 1, 0, 1] = 11 := by decide
    have hpre_len : ([1, 1, 0, 1] : List Nat).length = 4 := by decide
    have hsuf : binVal [0, 0, 0, 1] = 8 := by decide
    have hrep_len := repeatNibble_length [0, 0, 1, 1] (by decide) k
    have hrep_val := binVal_rep0011 k
    have h5 := five_mul_bitRevSeed k
    have h24 : 2 ^ 4 = 16 := by decide
    have h2rep : 2 ^ (4 * k) = 16 ^ k := by
      rw [Nat.pow_mul, h24]
    have hge := sixteens_ge_one k
    have hp : 16 ^ (k + 1) = 16 ^ k * 16 := Nat.pow_succ 16 k
    rw [hpre, hpre_len, h24, hrep_len, h2rep, hsuf]
    omega
  rw [← hval]
  exact binDigits_of_binVal_canonical _ hcan

private theorem binDigits_bitRevTarget (k : Nat) :
    binDigits (bitRevTarget k) = [1, 0, 0, 0] ++ repeatNibble [1, 1, 0, 0] k ++ [1, 0, 1, 1] := by
  have hcan : IsCanonicalBin ([1, 0, 0, 0] ++ repeatNibble [1, 1, 0, 0] k ++ [1, 0, 1, 1]) := by
    rw [List.append_assoc]
    apply isCanonicalBin_append_of_right
    · intro d hd
      simp at hd
      omega
    · simp
    · apply isCanonicalBin_append_of_right
      · induction k with
        | zero => simp [repeatNibble]
        | succ k ih =>
          intro d hd
          simp only [repeatNibble, List.mem_append] at hd
          rcases hd with hd | hd
          · simp at hd; omega
          · exact ih d hd
      · simp
      · simp [IsCanonicalBin]
  have hval : binVal ([1, 0, 0, 0] ++ repeatNibble [1, 1, 0, 0] k ++ [1, 0, 1, 1]) = bitRevTarget k := by
    rw [List.append_assoc, binVal_append, binVal_append]
    have hpre : binVal [1, 0, 0, 0] = 1 := by decide
    have hpre_len : ([1, 0, 0, 0] : List Nat).length = 4 := by decide
    have hsuf : binVal [1, 0, 1, 1] = 13 := by decide
    have hrep_len := repeatNibble_length [1, 1, 0, 0] (by decide) k
    have hrep_val := binVal_rep1100 k
    have h5 := five_mul_bitRevTarget k
    have h24 : 2 ^ 4 = 16 := by decide
    have h2rep : 2 ^ (4 * k) = 16 ^ k := by
      rw [Nat.pow_mul, h24]
    have hge := sixteens_ge_one k
    have hp : 16 ^ (k + 1) = 16 ^ k * 16 := Nat.pow_succ 16 k
    rw [hpre, hpre_len, h24, hrep_len, h2rep, hsuf]
    omega
  rw [← hval]
  exact binDigits_of_binVal_canonical _ hcan

/-- Exact bit-reversal symmetry along the infinite rising family `bitRevSeed k`. -/
theorem binDigits_syracuseStep_bitRevSeed (k : Nat) :
    binDigits (syracuseStep (bitRevSeed k)) = (binDigits (bitRevSeed k)).reverse := by
  rw [syracuseStep_bitRevSeed, binDigits_bitRevTarget, binDigits_bitRevSeed]
  simp only [List.reverse_append, repeatNibble_reverse, List.append_assoc]
  have hrev1 : ([0, 0, 0, 1] : List Nat).reverse = [1, 0, 0, 0] := by decide
  have hrev2 : ([0, 0, 1, 1] : List Nat).reverse = [1, 1, 0, 0] := by decide
  have hrev3 : ([1, 1, 0, 1] : List Nat).reverse = [1, 0, 1, 1] := by decide
  rw [hrev1, hrev2, hrev3]

end CollatzLean
