import CollatzLean.SixAdicBorelPower
import CollatzLean.BorelIdempotentSpectral

namespace CollatzLean

/-!
# Phase 31B: Profinite `B₂(ℤ₆)` Cayley–Hamilton, Lucas–Binet Powers, & Adelic Information Asymmetry

Extends Phase 30C (`SixAdicBorelPower.lean`) and Phase 27C (`BorelIdempotentSpectral.lean`)
with the complete profinite polynomial invariant theory of **`B₂(ℤ₆)`**:

1. **Trace, Determinant, & Multiplicativity (`SixAdicBorelMat.trace`, `det`, `det_mul`, `det_pow`):**
   formalizes profinite trace and determinant homomorphisms in `B₂(ℤ₆)`.
2. **Profinite Cayley–Hamilton Identity (`SixAdicBorelMat.cayley_hamilton`):**
   proves `M² + det(M)·I = tr(M)·M` identically in `B₂(ℤ₆)`.
3. **Closed-Form Profinite Lucas–Binet Matrix Powers (`SixAdicInt.lucasU`, `ofNat_lucasU`,
   `SixAdicBorelMat.pow_eq_lucas`, `SixAdicInt.lucasU_binet`):**
   lifts `borelLucasU` to `ℤ₆` and proves `(b - a) · lucasU a b r = b^r - a^r`.
4. **Adelic `(2, 3)` Information Asymmetry (`sixAdic_borel_pow_twoAdic_injective`,
   `sixAdic_borel_pow_adelic_asymmetry`):**
   for any shrinking word `(3^o < 2^p)`, iterating `M ^ r` on `(x, 1)` simultaneously:
   * **erases** all `3`-adic initial-state memory modulo `3^n` once `n ≤ o * r`, while
   * **bijectively preserving** every `2`-adic prefix modulo `2^n` for **all** `n : ℕ`!
-/

private theorem sixAdicInt_zero_add_31b (x : SixAdicInt) :
    SixAdicInt.add SixAdicInt.zero x = x := by
  rw [SixAdicInt.add_comm]
  exact SixAdicInt.add_zero x

private theorem sixAdicInt_zero_mul_31b (x : SixAdicInt) :
    SixAdicInt.mul SixAdicInt.zero x = SixAdicInt.zero := by
  apply SixAdicInt.ext
  intro k
  simp [SixAdicInt.mul, SixAdicInt.zero, SixAdicInt.ofNat]

private theorem sixAdicInt_mul_zero_31b (x : SixAdicInt) :
    SixAdicInt.mul x SixAdicInt.zero = SixAdicInt.zero := by
  rw [SixAdicInt.mul_comm]
  exact sixAdicInt_zero_mul_31b x

private theorem sixAdicInt_mul_one_31b (x : SixAdicInt) :
    SixAdicInt.mul x SixAdicInt.one = x := by
  rw [SixAdicInt.mul_comm]
  exact SixAdicInt.one_mul x

private theorem sixAdicInt_add_mul_31b (x y z : SixAdicInt) :
    SixAdicInt.mul (SixAdicInt.add x y) z =
      SixAdicInt.add (SixAdicInt.mul x z) (SixAdicInt.mul y z) := by
  rw [SixAdicInt.mul_comm, SixAdicInt.mul_add, SixAdicInt.mul_comm z x, SixAdicInt.mul_comm z y]

private theorem sixAdicInt_add_right_cancel_31b {u v w : SixAdicInt}
    (h : SixAdicInt.add u w = SixAdicInt.add v w) : u = v := by
  calc
    u = SixAdicInt.add u SixAdicInt.zero := (SixAdicInt.add_zero u).symm
    _ = SixAdicInt.add u (SixAdicInt.add w (SixAdicInt.neg w)) := by
          rw [SixAdicInt.add_right_neg]
    _ = SixAdicInt.add (SixAdicInt.add u w) (SixAdicInt.neg w) :=
          (SixAdicInt.add_assoc u w (SixAdicInt.neg w)).symm
    _ = SixAdicInt.add (SixAdicInt.add v w) (SixAdicInt.neg w) := by rw [h]
    _ = SixAdicInt.add v (SixAdicInt.add w (SixAdicInt.neg w)) :=
          SixAdicInt.add_assoc v w (SixAdicInt.neg w)
    _ = SixAdicInt.add v SixAdicInt.zero := by rw [SixAdicInt.add_right_neg]
    _ = v := SixAdicInt.add_zero v

private theorem sixAdicInt_sub_add_cancel_31b (x y : SixAdicInt) :
    SixAdicInt.add (SixAdicInt.sub x y) y = x := by
  simp only [SixAdicInt.sub]
  rw [SixAdicInt.add_assoc, SixAdicInt.add_comm (SixAdicInt.neg y) y,
      SixAdicInt.add_right_neg, SixAdicInt.add_zero]

private theorem sixAdicInt_mul_sub_31b (x y z : SixAdicInt) :
    SixAdicInt.mul x (SixAdicInt.sub y z) =
      SixAdicInt.sub (SixAdicInt.mul x y) (SixAdicInt.mul x z) := by
  apply sixAdicInt_add_right_cancel_31b (w := SixAdicInt.mul x z)
  rw [← SixAdicInt.mul_add, sixAdicInt_sub_add_cancel_31b, sixAdicInt_sub_add_cancel_31b]

private theorem sixAdicInt_sub_mul_31b (x y z : SixAdicInt) :
    SixAdicInt.mul (SixAdicInt.sub x y) z =
      SixAdicInt.sub (SixAdicInt.mul x z) (SixAdicInt.mul y z) := by
  rw [SixAdicInt.mul_comm, sixAdicInt_mul_sub_31b, SixAdicInt.mul_comm z x, SixAdicInt.mul_comm z y]

private theorem sixAdicInt_ofNat_add_31b (a b : Nat) :
    SixAdicInt.ofNat (a + b) = SixAdicInt.add (SixAdicInt.ofNat a) (SixAdicInt.ofNat b) := by
  apply SixAdicInt.ext
  intro k
  simp only [SixAdicInt.ofNat, SixAdicInt.add]
  exact Nat.add_mod a b (6 ^ k)

/-- Profinite trace `tr(M) = diag3 + diag2` in `ℤ₆`. -/
def SixAdicBorelMat.trace (M : SixAdicBorelMat) : SixAdicInt :=
  SixAdicInt.add M.diag3 M.diag2

/-- Profinite determinant `det(M) = diag3 * diag2` in `ℤ₆`. -/
def SixAdicBorelMat.det (M : SixAdicBorelMat) : SixAdicInt :=
  SixAdicInt.mul M.diag3 M.diag2

/-- Profinite determinant multiplicativity `det(A * B) = det(A) * det(B)` in `B₂(ℤ₆)`. -/
theorem SixAdicBorelMat.det_mul (A B : SixAdicBorelMat) :
    (SixAdicBorelMat.mul A B).det = SixAdicInt.mul A.det B.det := by
  simp only [SixAdicBorelMat.det, SixAdicBorelMat.mul]
  calc
    SixAdicInt.mul (SixAdicInt.mul A.diag3 B.diag3) (SixAdicInt.mul A.diag2 B.diag2)
        = SixAdicInt.mul A.diag3
            (SixAdicInt.mul B.diag3 (SixAdicInt.mul A.diag2 B.diag2)) := SixAdicInt.mul_assoc _ _ _
    _ = SixAdicInt.mul A.diag3
            (SixAdicInt.mul A.diag2 (SixAdicInt.mul B.diag3 B.diag2)) := by
          congr 1
          rw [← SixAdicInt.mul_assoc B.diag3 A.diag2 B.diag2,
              SixAdicInt.mul_comm B.diag3 A.diag2, SixAdicInt.mul_assoc]
    _ = SixAdicInt.mul (SixAdicInt.mul A.diag3 A.diag2) (SixAdicInt.mul B.diag3 B.diag2) :=
          (SixAdicInt.mul_assoc _ _ _).symm

/-- Profinite determinant power law `det(M^r) = det(M)^r` in `B₂(ℤ₆)`. -/
theorem SixAdicBorelMat.det_pow (M : SixAdicBorelMat) (r : Nat) :
    (SixAdicBorelMat.pow M r).det = SixAdicInt.pow M.det r := by
  induction r with
  | zero =>
    simp [SixAdicBorelMat.pow, SixAdicBorelMat.det, SixAdicBorelMat.id, SixAdicInt.pow,
          SixAdicInt.one_mul]
  | succ r ih =>
    simp only [SixAdicBorelMat.pow, SixAdicInt.pow, SixAdicBorelMat.det_mul, ih]

/-- Universal Profinite Cayley–Hamilton Theorem in `B₂(ℤ₆)`:
    `M² + det(M)·I = tr(M)·M` for EVERY `M : SixAdicBorelMat`. -/
theorem SixAdicBorelMat.cayley_hamilton (M : SixAdicBorelMat) :
    SixAdicBorelMat.add (SixAdicBorelMat.pow M 2) (SixAdicBorelMat.scale M.det SixAdicBorelMat.id) =
      SixAdicBorelMat.scale M.trace M := by
  rcases M with ⟨d3, c, d2⟩
  simp only [SixAdicBorelMat.pow, SixAdicBorelMat.mul, SixAdicBorelMat.id, SixAdicBorelMat.add,
             SixAdicBorelMat.scale, SixAdicBorelMat.det, SixAdicBorelMat.trace]
  apply SixAdicBorelMat.ext
  · dsimp only
    rw [sixAdicInt_mul_one_31b d3, sixAdicInt_mul_one_31b (SixAdicInt.mul d3 d2),
        sixAdicInt_add_mul_31b, SixAdicInt.mul_comm d2 d3]
  · dsimp only
    rw [sixAdicInt_mul_zero_31b d3, sixAdicInt_zero_add_31b, sixAdicInt_mul_one_31b c,
        sixAdicInt_mul_one_31b d2, sixAdicInt_mul_zero_31b (SixAdicInt.mul d3 d2),
        SixAdicInt.add_zero, sixAdicInt_add_mul_31b, SixAdicInt.mul_comm d2 c, SixAdicInt.add_comm]
  · dsimp only
    rw [sixAdicInt_mul_one_31b d2, sixAdicInt_mul_one_31b (SixAdicInt.mul d3 d2),
        sixAdicInt_add_mul_31b, SixAdicInt.add_comm]

/-- Profinite generalized Lucas sequence `U_r(a, b)` over `ℤ₆`. -/
def SixAdicInt.lucasU (a b : SixAdicInt) : Nat → SixAdicInt
  | 0 => SixAdicInt.zero
  | r + 1 => SixAdicInt.add (SixAdicInt.mul a (SixAdicInt.lucasU a b r)) (SixAdicInt.pow b r)

/-- Natural-number Lucas homomorphism `ofNat (borelLucasU a b r) = lucasU (ofNat a) (ofNat b) r`. -/
theorem SixAdicInt.ofNat_lucasU (a b r : Nat) :
    SixAdicInt.ofNat (borelLucasU a b r) =
      SixAdicInt.lucasU (SixAdicInt.ofNat a) (SixAdicInt.ofNat b) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [borelLucasU, SixAdicInt.lucasU, sixAdicInt_ofNat_add_31b, SixAdicInt.ofNat_mul,
               SixAdicInt.ofNat_pow, ih]

/-- Closed-Form Profinite Lucas Power Formula for every `M : SixAdicBorelMat` and `r : ℕ`. -/
theorem SixAdicBorelMat.pow_eq_lucas (M : SixAdicBorelMat) (r : Nat) :
    SixAdicBorelMat.pow M r =
      ⟨SixAdicInt.pow M.diag3 r,
       SixAdicInt.mul M.cocycle (SixAdicInt.lucasU M.diag3 M.diag2 r),
       SixAdicInt.pow M.diag2 r⟩ := by
  induction r with
  | zero =>
    simp only [SixAdicBorelMat.pow, SixAdicBorelMat.id, SixAdicInt.pow, SixAdicInt.lucasU]
    rw [sixAdicInt_mul_zero_31b]
  | succ r ih =>
    simp only [SixAdicBorelMat.pow, ih, SixAdicBorelMat.mul, SixAdicInt.pow, SixAdicInt.lucasU]
    apply SixAdicBorelMat.ext
    · rfl
    · dsimp only
      rw [← SixAdicInt.mul_assoc M.diag3 M.cocycle, SixAdicInt.mul_comm M.diag3 M.cocycle,
          SixAdicInt.mul_assoc M.cocycle M.diag3, ← SixAdicInt.mul_add]
    · rfl

/-- Universal Profinite Lucas–Binet Identity in `ℤ₆`:
    `(b - a) · U_r(a, b) = b^r - a^r` for ALL `a, b ∈ ℤ₆` and `r : ℕ`. -/
theorem SixAdicInt.lucasU_binet (a b : SixAdicInt) (r : Nat) :
    SixAdicInt.mul (SixAdicInt.sub b a) (SixAdicInt.lucasU a b r) =
      SixAdicInt.sub (SixAdicInt.pow b r) (SixAdicInt.pow a r) := by
  induction r with
  | zero =>
    simp only [SixAdicInt.lucasU, SixAdicInt.pow, sixAdicInt_mul_zero_31b]
    apply sixAdicInt_add_right_cancel_31b (w := SixAdicInt.one)
    rw [sixAdicInt_sub_add_cancel_31b, sixAdicInt_zero_add_31b]
  | succ r ih =>
    simp only [SixAdicInt.lucasU, SixAdicInt.pow]
    apply sixAdicInt_add_right_cancel_31b (w := SixAdicInt.mul a (SixAdicInt.pow a r))
    have hL :
        SixAdicInt.add
            (SixAdicInt.mul (SixAdicInt.sub b a)
              (SixAdicInt.add (SixAdicInt.mul a (SixAdicInt.lucasU a b r)) (SixAdicInt.pow b r)))
            (SixAdicInt.mul a (SixAdicInt.pow a r)) =
          SixAdicInt.mul b (SixAdicInt.pow b r) := by
      rw [SixAdicInt.mul_add, ← SixAdicInt.mul_assoc (SixAdicInt.sub b a) a,
          SixAdicInt.mul_comm (SixAdicInt.sub b a) a, SixAdicInt.mul_assoc a (SixAdicInt.sub b a), ih,
          sixAdicInt_mul_sub_31b, sixAdicInt_sub_mul_31b, SixAdicInt.add_assoc,
          SixAdicInt.add_comm (SixAdicInt.sub (SixAdicInt.mul b (SixAdicInt.pow b r))
            (SixAdicInt.mul a (SixAdicInt.pow b r))) (SixAdicInt.mul a (SixAdicInt.pow a r)),
          ← SixAdicInt.add_assoc (SixAdicInt.sub (SixAdicInt.mul a (SixAdicInt.pow b r))
            (SixAdicInt.mul a (SixAdicInt.pow a r))),
          sixAdicInt_sub_add_cancel_31b,
          SixAdicInt.add_comm (SixAdicInt.mul a (SixAdicInt.pow b r)),
          sixAdicInt_sub_add_cancel_31b]
    rw [hL, sixAdicInt_sub_add_cancel_31b]

private theorem mod_add_cancel_aux_31b (z c m : Nat) (hm : 0 < m) :
    ((z + c) % m + (m - c % m)) % m = z % m := by
  have hc_dm := Nat.div_add_mod c m
  have hc_lt : c % m < m := Nat.mod_lt c hm
  have heq : z + c + (m - c % m) = z + m * (c / m + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  calc
    ((z + c) % m + (m - c % m)) % m
        = ((z + c) % m % m + (m - c % m) % m) % m := Nat.add_mod _ _ m
    _ = ((z + c) % m + (m - c % m) % m) % m := by rw [Nat.mod_mod]
    _ = (z + c + (m - c % m)) % m := (Nat.add_mod (z + c) (m - c % m) m).symm
    _ = (z + m * (c / m + 1)) % m := by rw [heq]
    _ = z % m := Nat.add_mul_mod_self_left z m (c / m + 1)

private theorem two_pow_add_mod_cancel_31b (a b c n : Nat) :
    (a + c) % 2 ^ n = (b + c) % 2 ^ n ↔ a % 2 ^ n = b % 2 ^ n := by
  have hpos : 0 < 2 ^ n := one_le_pow_pos 2 n (by decide)
  constructor
  · intro h
    calc
      a % 2 ^ n = ((a + c) % 2 ^ n + (2 ^ n - c % 2 ^ n)) % 2 ^ n :=
        (mod_add_cancel_aux_31b a c (2 ^ n) hpos).symm
      _ = ((b + c) % 2 ^ n + (2 ^ n - c % 2 ^ n)) % 2 ^ n := by rw [h]
      _ = b % 2 ^ n := mod_add_cancel_aux_31b b c (2 ^ n) hpos
  · intro h
    rw [Nat.add_mod a c, h, ← Nat.add_mod b c]

private theorem two_pow_dvd_mul_odd_31b (a z n : Nat) (hodd : a % 2 = 1)
    (hdvd : 2 ^ n ∣ a * z) : 2 ^ n ∣ z := by
  induction n generalizing z with
  | zero => exact Nat.one_dvd z
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at hdvd ⊢
    have h2dvd : 2 ∣ a * z := Nat.dvd_trans ⟨2 ^ n, rfl⟩ hdvd
    have hz_even : z % 2 = 0 := by
      have hm : (a * z) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
      rw [Nat.mul_mod, hodd, Nat.one_mul, Nat.mod_mod] at hm
      exact hm
    have hz_eq : z = 2 * (z / 2) := by omega
    rw [hz_eq, Nat.mul_left_comm a 2 (z / 2)] at hdvd
    have hdvd' : 2 ^ n ∣ a * (z / 2) := Nat.dvd_of_mul_dvd_mul_left (by decide) hdvd
    have ih' := ih (z / 2) hdvd'
    rw [hz_eq]
    exact Nat.mul_dvd_mul_left 2 ih'

private theorem dvd_sub_of_mod_eq_31b (u v m : Nat) (hm : 0 < m) (hle : u ≤ v)
    (h : u % m = v % m) : m ∣ v - u := by
  have hu := Nat.div_add_mod u m
  have hv := Nat.div_add_mod v m
  have hdiv : u / m ≤ v / m := by
    rcases Nat.lt_or_ge (v / m) (u / m) with h1 | h1
    · exfalso
      have hs : v / m + 1 ≤ u / m := h1
      have hmul : m * (v / m) + m ≤ m * (u / m) := by
        have := Nat.mul_le_mul_left m hs
        rw [Nat.mul_add, Nat.mul_one] at this
        exact this
      have hlt1 : v % m < m := Nat.mod_lt v hm
      omega
    · exact h1
  refine ⟨v / m - u / m, ?_⟩
  rw [Nat.mul_sub]
  omega

private theorem odd_mul_mod_two_pow_inj_le_31b (a : Nat) (hodd : a % 2 = 1) (n x y : Nat)
    (hle : x ≤ y) (h : (a * x) % 2 ^ n = (a * y) % 2 ^ n) :
    x % 2 ^ n = y % 2 ^ n := by
  have hpos : 0 < 2 ^ n := one_le_pow_pos 2 n (by decide)
  have hmul_le : a * x ≤ a * y := Nat.mul_le_mul_left a hle
  have hdvd_mul : 2 ^ n ∣ a * y - a * x :=
    dvd_sub_of_mod_eq_31b (a * x) (a * y) (2 ^ n) hpos hmul_le h
  rw [← Nat.mul_sub] at hdvd_mul
  have hdvd : 2 ^ n ∣ y - x := two_pow_dvd_mul_odd_31b a (y - x) n hodd hdvd_mul
  obtain ⟨k, hk⟩ := hdvd
  have hy : y = x + 2 ^ n * k := by omega
  rw [hy, Nat.add_mul_mod_self_left]

/-- Multiplication by any odd modulus `a` is injective modulo `2 ^ n` for every `n : ℕ`. -/
theorem odd_mul_mod_two_pow_inj (a : Nat) (hodd : a % 2 = 1) (n x y : Nat) :
    (a * x) % 2 ^ n = (a * y) % 2 ^ n → x % 2 ^ n = y % 2 ^ n := by
  intro h
  rcases Nat.le_or_le x y with hle | hle
  · exact odd_mul_mod_two_pow_inj_le_31b a hodd n x y hle h
  · exact (odd_mul_mod_two_pow_inj_le_31b a hodd n y x hle h.symm).symm

private theorem six_pow_eq_31b (k : Nat) : 6 ^ k = 2 ^ k * 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]
    rw [Nat.mul_mul_mul_comm (2 ^ k) (3 ^ k) 2 3]

private theorem pow_three_odd_31b (e : Nat) : (3 ^ e) % 2 = 1 := by
  induction e with
  | zero => rfl
  | succ e ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- Deterministic `2`-Adic Borel Bijectivity:
    for ANY shrinking word `(3^o < 2^p)`, `M : B₂(ℤ₆)`, and EVERY iteration count `r : ℕ`,
    the first coordinate of `M^r (x, 1)` injects modulo `2^n` for ALL `n : ℕ`! -/
theorem sixAdic_borel_pow_twoAdic_injective (p x0 r n : Nat) (hp : 1 ≤ p)
    (ho : 1 ≤ shortcutOddSteps p x0) (hshrink : 3 ^ shortcutOddSteps p x0 < 2 ^ p)
    (x y : SixAdicInt) :
    let o := shortcutOddSteps p x0
    let M : SixAdicBorelMat :=
      ⟨SixAdicInt.ofNat (3 ^ o), SixAdicInt.ofNat (shortcutDrift p x0), SixAdicInt.ofNat (2 ^ p)⟩
    (SixAdicInt.toAdelicRing
      (SixAdicBorelMat.actVec (SixAdicBorelMat.pow M r) (x, SixAdicInt.one)).1).1.approx n =
    (SixAdicInt.toAdelicRing
      (SixAdicBorelMat.actVec (SixAdicBorelMat.pow M r) (y, SixAdicInt.one)).1).1.approx n ↔
    (SixAdicInt.toAdelicRing x).1.approx n = (SixAdicInt.toAdelicRing y).1.approx n := by
  intro o M
  let L := sixAdicLorenz p x0 hp ho hshrink
  constructor
  · intro h
    rw [sixAdic_borel_pow_affine_around_lorenz p x0 r hp ho hshrink x,
        sixAdic_borel_pow_affine_around_lorenz p x0 r hp ho hshrink y,
        SixAdicInt.toAdelicRing_add, SixAdicInt.toAdelicRing_add] at h
    change ((SixAdicInt.toAdelicRing
        (SixAdicInt.mul (SixAdicInt.ofNat (3 ^ (o * r))) (SixAdicInt.sub x L))).1.approx n +
      (SixAdicInt.toAdelicRing
        (SixAdicInt.mul (SixAdicInt.ofNat (2 ^ (p * r))) L)).1.approx n) % 2 ^ n =
      ((SixAdicInt.toAdelicRing
        (SixAdicInt.mul (SixAdicInt.ofNat (3 ^ (o * r))) (SixAdicInt.sub y L))).1.approx n +
      (SixAdicInt.toAdelicRing
        (SixAdicInt.mul (SixAdicInt.ofNat (2 ^ (p * r))) L)).1.approx n) % 2 ^ n at h
    have hsub_mul := (two_pow_add_mod_cancel_31b _ _ _ n).mp h
    rw [Nat.mod_eq_of_lt (TwoAdicInt.bounded _ n), Nat.mod_eq_of_lt (TwoAdicInt.bounded _ n)] at hsub_mul
    rw [SixAdicInt.toAdelicRing_mul, SixAdicInt.toAdelicRing_mul] at hsub_mul
    change (((3 ^ (o * r) % 6 ^ n) % 2 ^ n) * (SixAdicInt.toAdelicRing (SixAdicInt.sub x L)).1.approx n) % 2 ^ n =
      (((3 ^ (o * r) % 6 ^ n) % 2 ^ n) * (SixAdicInt.toAdelicRing (SixAdicInt.sub y L)).1.approx n) % 2 ^ n at hsub_mul
    have h62 : 2 ^ n ∣ 6 ^ n := ⟨3 ^ n, by rw [six_pow_eq_31b]⟩
    rw [Nat.mod_mod_of_dvd _ h62, Nat.mul_mod (3 ^ (o * r) % 2 ^ n), Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_mod (3 ^ (o * r) % 2 ^ n), Nat.mod_mod, ← Nat.mul_mod] at hsub_mul
    have hsub := odd_mul_mod_two_pow_inj (3 ^ (o * r)) (pow_three_odd_31b (o * r)) n
      _ _ hsub_mul
    rw [Nat.mod_eq_of_lt (TwoAdicInt.bounded _ n), Nat.mod_eq_of_lt (TwoAdicInt.bounded _ n)] at hsub
    have hx_id : x = SixAdicInt.add (SixAdicInt.sub x L) L := (sixAdicInt_sub_add_cancel_31b x L).symm
    have hy_id : y = SixAdicInt.add (SixAdicInt.sub y L) L := (sixAdicInt_sub_add_cancel_31b y L).symm
    calc
      (SixAdicInt.toAdelicRing x).1.approx n
          = (SixAdicInt.toAdelicRing (SixAdicInt.add (SixAdicInt.sub x L) L)).1.approx n := by
              rw [← hx_id]
      _ = ((SixAdicInt.toAdelicRing (SixAdicInt.sub x L)).1.approx n +
            (SixAdicInt.toAdelicRing L).1.approx n) % 2 ^ n := by
              rw [SixAdicInt.toAdelicRing_add]; rfl
      _ = ((SixAdicInt.toAdelicRing (SixAdicInt.sub y L)).1.approx n +
            (SixAdicInt.toAdelicRing L).1.approx n) % 2 ^ n := by rw [hsub]
      _ = (SixAdicInt.toAdelicRing (SixAdicInt.add (SixAdicInt.sub y L) L)).1.approx n := by
              rw [SixAdicInt.toAdelicRing_add]; rfl
      _ = (SixAdicInt.toAdelicRing y).1.approx n := by rw [← hy_id]
  · intro h
    have h1 : SixAdicInt.add (SixAdicInt.sub x L) L = x := sixAdicInt_sub_add_cancel_31b x L
    have h2 : SixAdicInt.add (SixAdicInt.sub y L) L = y := sixAdicInt_sub_add_cancel_31b y L
    have hsub_xy :
        (SixAdicInt.toAdelicRing (SixAdicInt.sub x L)).1.approx n =
        (SixAdicInt.toAdelicRing (SixAdicInt.sub y L)).1.approx n := by
      have ha :
          (SixAdicInt.toAdelicRing (SixAdicInt.add (SixAdicInt.sub x L) L)).1.approx n =
          (SixAdicInt.toAdelicRing (SixAdicInt.add (SixAdicInt.sub y L) L)).1.approx n := by
        rw [h1, h2, h]
      rw [SixAdicInt.toAdelicRing_add, SixAdicInt.toAdelicRing_add] at ha
      have hb := (two_pow_add_mod_cancel_31b _ _ _ n).mp ha
      rwa [Nat.mod_eq_of_lt (TwoAdicInt.bounded _ n), Nat.mod_eq_of_lt (TwoAdicInt.bounded _ n)] at hb
    have hmul_xy :
        (SixAdicInt.toAdelicRing
          (SixAdicInt.mul (SixAdicInt.ofNat (3 ^ (o * r))) (SixAdicInt.sub x L))).1.approx n =
        (SixAdicInt.toAdelicRing
          (SixAdicInt.mul (SixAdicInt.ofNat (3 ^ (o * r))) (SixAdicInt.sub y L))).1.approx n := by
      rw [SixAdicInt.toAdelicRing_mul, SixAdicInt.toAdelicRing_mul]
      change (mul2Adic (SixAdicInt.toAdelicRing (SixAdicInt.ofNat (3 ^ (o * r)))).1
          (SixAdicInt.toAdelicRing (SixAdicInt.sub x L)).1).approx n =
        (mul2Adic (SixAdicInt.toAdelicRing (SixAdicInt.ofNat (3 ^ (o * r)))).1
          (SixAdicInt.toAdelicRing (SixAdicInt.sub y L)).1).approx n
      change ((SixAdicInt.toAdelicRing (SixAdicInt.ofNat (3 ^ (o * r)))).1.approx n *
          (SixAdicInt.toAdelicRing (SixAdicInt.sub x L)).1.approx n) % 2 ^ n =
        ((SixAdicInt.toAdelicRing (SixAdicInt.ofNat (3 ^ (o * r)))).1.approx n *
          (SixAdicInt.toAdelicRing (SixAdicInt.sub y L)).1.approx n) % 2 ^ n
      rw [hsub_xy]
    rw [sixAdic_borel_pow_affine_around_lorenz p x0 r hp ho hshrink x,
        sixAdic_borel_pow_affine_around_lorenz p x0 r hp ho hshrink y,
        SixAdicInt.toAdelicRing_add, SixAdicInt.toAdelicRing_add]
    change ((SixAdicInt.toAdelicRing
        (SixAdicInt.mul (SixAdicInt.ofNat (3 ^ (o * r))) (SixAdicInt.sub x L))).1.approx n +
      (SixAdicInt.toAdelicRing
        (SixAdicInt.mul (SixAdicInt.ofNat (2 ^ (p * r))) L)).1.approx n) % 2 ^ n =
      ((SixAdicInt.toAdelicRing
        (SixAdicInt.mul (SixAdicInt.ofNat (3 ^ (o * r))) (SixAdicInt.sub y L))).1.approx n +
      (SixAdicInt.toAdelicRing
        (SixAdicInt.mul (SixAdicInt.ofNat (2 ^ (p * r))) L)).1.approx n) % 2 ^ n
    rw [hmul_xy]

/-- Master Adelic `(2, 3)` Borel Information Asymmetry Theorem:
    for ANY shrinking word `(3^o < 2^p)`, `r, n : ℕ` with `n ≤ o * r`, and ANY `x, y ∈ ℤ₆`:
    * at the `3`-adic place, `M^r` erases `x` and `y` modulo `3^n` completely (`(M^r(x,1))₁ ≡ (M^r(y,1))₁ (mod 3^n)`);
    * at the `2`-adic place, `M^r` preserves initial-state prefixes modulo `2^n` bijectively (`mod 2^n`). -/
theorem sixAdic_borel_pow_adelic_asymmetry (p x0 r n : Nat) (hp : 1 ≤ p)
    (ho : 1 ≤ shortcutOddSteps p x0) (hshrink : 3 ^ shortcutOddSteps p x0 < 2 ^ p)
    (hn : n ≤ shortcutOddSteps p x0 * r) (x y : SixAdicInt) :
    let o := shortcutOddSteps p x0
    let M : SixAdicBorelMat :=
      ⟨SixAdicInt.ofNat (3 ^ o), SixAdicInt.ofNat (shortcutDrift p x0), SixAdicInt.ofNat (2 ^ p)⟩
    (SixAdicInt.toAdelicRing
      (SixAdicBorelMat.actVec (SixAdicBorelMat.pow M r) (x, SixAdicInt.one)).1).2.approx n =
    (SixAdicInt.toAdelicRing
      (SixAdicBorelMat.actVec (SixAdicBorelMat.pow M r) (y, SixAdicInt.one)).1).2.approx n ∧
    ((SixAdicInt.toAdelicRing
        (SixAdicBorelMat.actVec (SixAdicBorelMat.pow M r) (x, SixAdicInt.one)).1).1.approx n =
      (SixAdicInt.toAdelicRing
        (SixAdicBorelMat.actVec (SixAdicBorelMat.pow M r) (y, SixAdicInt.one)).1).1.approx n ↔
      (SixAdicInt.toAdelicRing x).1.approx n = (SixAdicInt.toAdelicRing y).1.approx n) :=
  ⟨sixAdic_borel_pow_threeAdic_memory_erasure p x0 r n hp ho hshrink hn x y,
   sixAdic_borel_pow_twoAdic_injective p x0 r n hp ho hshrink x y⟩

end CollatzLean
