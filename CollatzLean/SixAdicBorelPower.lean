import CollatzLean.SixAdicBorelSpectral

namespace CollatzLean

/-!
# Phase 30C: `B₂(ℤ₆)` Unscaled Spectral Power Law, Affine Dynamics, & `3`-Adic Memory Erasure

Lifts Phase 29B (`SixAdicBorelSpectral.lean`: true unscaled orthogonal spectral idempotents
`E₃ + E₂ = I` in `M₂(ℤ₆)`) to arbitrary matrix powers **`M ^ r`** (`r ≥ 0`) and global affine
orbit dynamics:

1. **Profinite Matrix Power Homomorphism (`SixAdicInt.pow`, `SixAdicBorelMat.pow`,
   `SixAdicBorelMat.ofBorel_pow`):**
   connects finite integer Borel powers `M.pow r` functorially to profinite `SixAdicBorelMat.pow`.
2. **Universal Spectral Power Decomposition (`SixAdicBorelMat.pow_true_idempotent_decomposition`):**
   whenever `M.gap * gInv = 1` in `ℤ₆`, proves for **every** `r : ℕ`:
   `M^r = diag3^r · E₃ + diag2^r · E₂`.
3. **Affine Expansion Around the Lorenz Fixed Point (`sixAdic_lorenz_is_pow_eigenvector`,
   `sixAdic_borel_pow_affine_around_lorenz`):**
   for any shrinking word `(3^o < 2^p)`, proves
   `M^r (x, 1) = (3^(o*r) · (x - L) + 2^(p*r) · L, 2^(p*r))`.
4. **Deterministic `3`-Adic Memory Erasure (`sixAdic_borel_pow_threeAdic_memory_erasure`):**
   once `n ≤ o * r`, **every** pair of starting states `x, y ∈ ℤ₆` has identical `3`-adic
   projection modulo `3^n` along the projective `B₂(ℤ₆)` orbit!
-/

/-- Power operation `x ^ r` in `ℤ₆`. -/
def SixAdicInt.pow (x : SixAdicInt) : Nat → SixAdicInt
  | 0 => SixAdicInt.one
  | r + 1 => SixAdicInt.mul x (SixAdicInt.pow x r)

/-- Natural-number power homomorphism `ofNat (n ^ r) = (ofNat n) ^ r` in `ℤ₆`. -/
theorem SixAdicInt.ofNat_pow (n r : Nat) :
    SixAdicInt.ofNat (n ^ r) = SixAdicInt.pow (SixAdicInt.ofNat n) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_comm (n ^ r) n, SixAdicInt.ofNat_mul, ih]
    rfl

private theorem sixAdicInt_mul_one_30c (x : SixAdicInt) :
    SixAdicInt.mul x SixAdicInt.one = x := by
  rw [SixAdicInt.mul_comm]
  exact SixAdicInt.one_mul x

private theorem sixAdicInt_zero_add_30c (x : SixAdicInt) :
    SixAdicInt.add SixAdicInt.zero x = x := by
  rw [SixAdicInt.add_comm]
  exact SixAdicInt.add_zero x

private theorem sixAdicInt_zero_mul_30c (x : SixAdicInt) :
    SixAdicInt.mul SixAdicInt.zero x = SixAdicInt.zero := by
  apply SixAdicInt.ext
  intro k
  simp [SixAdicInt.mul, SixAdicInt.zero, SixAdicInt.ofNat]

private theorem sixAdicInt_mul_zero_30c (x : SixAdicInt) :
    SixAdicInt.mul x SixAdicInt.zero = SixAdicInt.zero := by
  rw [SixAdicInt.mul_comm]
  exact sixAdicInt_zero_mul_30c x

private theorem sixAdicInt_add_mul_30c (x y z : SixAdicInt) :
    SixAdicInt.mul (SixAdicInt.add x y) z =
      SixAdicInt.add (SixAdicInt.mul x z) (SixAdicInt.mul y z) := by
  rw [SixAdicInt.mul_comm, SixAdicInt.mul_add, SixAdicInt.mul_comm z x, SixAdicInt.mul_comm z y]

private theorem sixAdicInt_sub_zero_add_30c (x y : SixAdicInt) :
    SixAdicInt.add x (SixAdicInt.sub y x) = y := by
  simp only [SixAdicInt.sub]
  rw [SixAdicInt.add_comm y (SixAdicInt.neg x), ← SixAdicInt.add_assoc,
      SixAdicInt.add_right_neg, sixAdicInt_zero_add_30c]

private theorem sixAdicBorelMat_add_assoc_30c (A B C : SixAdicBorelMat) :
    SixAdicBorelMat.add (SixAdicBorelMat.add A B) C =
      SixAdicBorelMat.add A (SixAdicBorelMat.add B C) := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  rcases C with ⟨c3, cc, c2⟩
  simp only [SixAdicBorelMat.add]
  apply SixAdicBorelMat.ext <;> exact SixAdicInt.add_assoc _ _ _

private theorem sixAdicBorelMat_zero_add_30c (A : SixAdicBorelMat) :
    SixAdicBorelMat.add SixAdicBorelMat.zero A = A := by
  rcases A with ⟨a3, ac, a2⟩
  simp only [SixAdicBorelMat.add, SixAdicBorelMat.zero]
  apply SixAdicBorelMat.ext <;> exact sixAdicInt_zero_add_30c _

private theorem sixAdicBorelMat_add_zero_30c (A : SixAdicBorelMat) :
    SixAdicBorelMat.add A SixAdicBorelMat.zero = A := by
  rcases A with ⟨a3, ac, a2⟩
  simp only [SixAdicBorelMat.add, SixAdicBorelMat.zero]
  apply SixAdicBorelMat.ext <;> exact SixAdicInt.add_zero _

private theorem sixAdicBorelMat_mul_add_30c (A B C : SixAdicBorelMat) :
    SixAdicBorelMat.mul A (SixAdicBorelMat.add B C) =
      SixAdicBorelMat.add (SixAdicBorelMat.mul A B) (SixAdicBorelMat.mul A C) := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  rcases C with ⟨c3, cc, c2⟩
  simp only [SixAdicBorelMat.mul, SixAdicBorelMat.add]
  apply SixAdicBorelMat.ext
  · exact SixAdicInt.mul_add a3 b3 c3
  · dsimp only
    rw [SixAdicInt.mul_add a3 bc cc, SixAdicInt.mul_add ac b2 c2,
        SixAdicInt.add_assoc, SixAdicInt.add_assoc]
    congr 1
    rw [← SixAdicInt.add_assoc (SixAdicInt.mul a3 cc) (SixAdicInt.mul ac b2) (SixAdicInt.mul ac c2),
        SixAdicInt.add_comm (SixAdicInt.mul a3 cc) (SixAdicInt.mul ac b2),
        SixAdicInt.add_assoc]
  · exact SixAdicInt.mul_add a2 b2 c2

private theorem sixAdicBorelMat_add_mul_30c (A B C : SixAdicBorelMat) :
    SixAdicBorelMat.mul (SixAdicBorelMat.add A B) C =
      SixAdicBorelMat.add (SixAdicBorelMat.mul A C) (SixAdicBorelMat.mul B C) := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  rcases C with ⟨c3, cc, c2⟩
  simp only [SixAdicBorelMat.mul, SixAdicBorelMat.add]
  apply SixAdicBorelMat.ext
  · exact sixAdicInt_add_mul_30c a3 b3 c3
  · dsimp only
    rw [sixAdicInt_add_mul_30c a3 b3 cc, sixAdicInt_add_mul_30c ac bc c2,
        SixAdicInt.add_assoc, SixAdicInt.add_assoc]
    congr 1
    rw [← SixAdicInt.add_assoc (SixAdicInt.mul b3 cc) (SixAdicInt.mul ac c2) (SixAdicInt.mul bc c2),
        SixAdicInt.add_comm (SixAdicInt.mul b3 cc) (SixAdicInt.mul ac c2),
        SixAdicInt.add_assoc]
  · exact sixAdicInt_add_mul_30c a2 b2 c2

private theorem sixAdicBorelMat_scale_one_30c (A : SixAdicBorelMat) :
    SixAdicBorelMat.scale SixAdicInt.one A = A := by
  rcases A with ⟨a3, ac, a2⟩
  simp only [SixAdicBorelMat.scale]
  apply SixAdicBorelMat.ext <;> exact SixAdicInt.one_mul _

private theorem sixAdicBorelMat_scale_assoc_30c (s t : SixAdicInt) (A : SixAdicBorelMat) :
    SixAdicBorelMat.scale s (SixAdicBorelMat.scale t A) =
      SixAdicBorelMat.scale (SixAdicInt.mul s t) A := by
  rcases A with ⟨a3, ac, a2⟩
  simp only [SixAdicBorelMat.scale]
  apply SixAdicBorelMat.ext <;> exact (SixAdicInt.mul_assoc _ _ _).symm

private theorem sixAdicBorelMat_mul_scale_left_30c (s : SixAdicInt) (A B : SixAdicBorelMat) :
    SixAdicBorelMat.mul (SixAdicBorelMat.scale s A) B =
      SixAdicBorelMat.scale s (SixAdicBorelMat.mul A B) := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  simp only [SixAdicBorelMat.mul, SixAdicBorelMat.scale]
  apply SixAdicBorelMat.ext
  · exact SixAdicInt.mul_assoc _ _ _
  · rw [SixAdicInt.mul_assoc s a3 bc, SixAdicInt.mul_assoc s ac b2, ← SixAdicInt.mul_add]
  · exact SixAdicInt.mul_assoc _ _ _

private theorem sixAdicBorelMat_mul_scale_right_30c (s : SixAdicInt) (A B : SixAdicBorelMat) :
    SixAdicBorelMat.mul A (SixAdicBorelMat.scale s B) =
      SixAdicBorelMat.scale s (SixAdicBorelMat.mul A B) := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  simp only [SixAdicBorelMat.mul, SixAdicBorelMat.scale]
  apply SixAdicBorelMat.ext
  · dsimp only
    rw [← SixAdicInt.mul_assoc a3 s b3, SixAdicInt.mul_comm a3 s, SixAdicInt.mul_assoc s a3 b3]
  · dsimp only
    rw [← SixAdicInt.mul_assoc a3 s bc, SixAdicInt.mul_comm a3 s, SixAdicInt.mul_assoc s a3 bc,
        ← SixAdicInt.mul_assoc ac s b2, SixAdicInt.mul_comm ac s, SixAdicInt.mul_assoc s ac b2,
        ← SixAdicInt.mul_add s (a3.mul bc) (ac.mul b2)]
  · dsimp only
    rw [← SixAdicInt.mul_assoc a2 s b2, SixAdicInt.mul_comm a2 s, SixAdicInt.mul_assoc s a2 b2]

private theorem sixAdicBorelMat_scale_zero_30c (s : SixAdicInt) :
    SixAdicBorelMat.scale s SixAdicBorelMat.zero = SixAdicBorelMat.zero := by
  simp only [SixAdicBorelMat.scale, SixAdicBorelMat.zero]
  apply SixAdicBorelMat.ext <;> exact sixAdicInt_mul_zero_30c s

/-- Matrix exponentiation `M ^ r` in the profinite Borel monoid `B₂(ℤ₆)`. -/
def SixAdicBorelMat.pow (M : SixAdicBorelMat) : Nat → SixAdicBorelMat
  | 0 => SixAdicBorelMat.id
  | r + 1 => SixAdicBorelMat.mul M (SixAdicBorelMat.pow M r)

/-- Functorial Power Compatibility `B₂(ℕ) ↪ B₂(ℤ₆)`:
    `ofBorel (M.pow r) = (ofBorel M).pow r`. -/
theorem SixAdicBorelMat.ofBorel_pow (M : BorelMat) (r : Nat) :
    SixAdicBorelMat.ofBorel (M.pow r) =
      SixAdicBorelMat.pow (SixAdicBorelMat.ofBorel M) r := by
  induction r with
  | zero => exact SixAdicBorelMat.ofBorel_id
  | succ r ih =>
    simp only [BorelMat.pow, SixAdicBorelMat.pow]
    rw [SixAdicBorelMat.ofBorel_mul, ih]

/-- Universal Unscaled Spectral Power Law in `M₂(ℤ₆)`:
    whenever `M.gap * gInv = 1`, for **every** exponent `r : ℕ`,
    `M ^ r = diag3 ^ r · E₃ + diag2 ^ r · E₂`. -/
theorem SixAdicBorelMat.pow_true_idempotent_decomposition (M : SixAdicBorelMat) (gInv : SixAdicInt)
    (hinv : SixAdicInt.mul M.gap gInv = SixAdicInt.one) (r : Nat) :
    let E3 := SixAdicBorelMat.scale gInv M.proj3
    let E2 := SixAdicBorelMat.scale gInv M.proj2
    SixAdicBorelMat.pow M r =
      SixAdicBorelMat.add
        (SixAdicBorelMat.scale (SixAdicInt.pow M.diag3 r) E3)
        (SixAdicBorelMat.scale (SixAdicInt.pow M.diag2 r) E2) := by
  have hdec := M.true_idempotent_decomposition gInv hinv
  dsimp only at hdec
  obtain ⟨hpart, h32, h23, h33, h22, hM⟩ := hdec
  induction r with
  | zero =>
    dsimp only [SixAdicBorelMat.pow, SixAdicInt.pow]
    rw [sixAdicBorelMat_scale_one_30c, sixAdicBorelMat_scale_one_30c, hpart]
  | succ r ih =>
    dsimp only [SixAdicBorelMat.pow, SixAdicInt.pow] at ih ⊢
    let E3 := SixAdicBorelMat.scale gInv M.proj3
    let E2 := SixAdicBorelMat.scale gInv M.proj2
    calc
      SixAdicBorelMat.mul M (SixAdicBorelMat.pow M r)
          = SixAdicBorelMat.mul
              (SixAdicBorelMat.add (SixAdicBorelMat.scale M.diag3 E3) (SixAdicBorelMat.scale M.diag2 E2))
              (SixAdicBorelMat.add (SixAdicBorelMat.scale (M.diag3.pow r) E3)
                (SixAdicBorelMat.scale (M.diag2.pow r) E2)) := by
            dsimp only [E3, E2]
            congr 1
      _ = SixAdicBorelMat.add
            (SixAdicBorelMat.add
              (SixAdicBorelMat.mul (SixAdicBorelMat.scale M.diag3 E3)
                (SixAdicBorelMat.scale (M.diag3.pow r) E3))
              (SixAdicBorelMat.mul (SixAdicBorelMat.scale M.diag3 E3)
                (SixAdicBorelMat.scale (M.diag2.pow r) E2)))
            (SixAdicBorelMat.add
              (SixAdicBorelMat.mul (SixAdicBorelMat.scale M.diag2 E2)
                (SixAdicBorelMat.scale (M.diag3.pow r) E3))
              (SixAdicBorelMat.mul (SixAdicBorelMat.scale M.diag2 E2)
                (SixAdicBorelMat.scale (M.diag2.pow r) E2))) := by
            rw [sixAdicBorelMat_add_mul_30c, sixAdicBorelMat_mul_add_30c, sixAdicBorelMat_mul_add_30c]
      _ = SixAdicBorelMat.add
            (SixAdicBorelMat.add
              (SixAdicBorelMat.scale (SixAdicInt.mul M.diag3 (M.diag3.pow r)) E3)
              SixAdicBorelMat.zero)
            (SixAdicBorelMat.add
              SixAdicBorelMat.zero
              (SixAdicBorelMat.scale (SixAdicInt.mul M.diag2 (M.diag2.pow r)) E2)) := by
            rw [sixAdicBorelMat_mul_scale_left_30c, sixAdicBorelMat_mul_scale_right_30c, h33,
                sixAdicBorelMat_scale_assoc_30c, sixAdicBorelMat_scale_assoc_30c]
            rw [sixAdicBorelMat_mul_scale_left_30c, sixAdicBorelMat_mul_scale_right_30c, h32,
                sixAdicBorelMat_scale_zero_30c, sixAdicBorelMat_scale_zero_30c]
            rw [sixAdicBorelMat_mul_scale_left_30c, sixAdicBorelMat_mul_scale_right_30c, h23,
                sixAdicBorelMat_scale_zero_30c, sixAdicBorelMat_scale_zero_30c]
            rw [sixAdicBorelMat_mul_scale_left_30c, sixAdicBorelMat_mul_scale_right_30c, h22,
                sixAdicBorelMat_scale_assoc_30c, sixAdicBorelMat_scale_assoc_30c]
      _ = SixAdicBorelMat.add
            (SixAdicBorelMat.scale (SixAdicInt.mul M.diag3 (M.diag3.pow r)) E3)
            (SixAdicBorelMat.scale (SixAdicInt.mul M.diag2 (M.diag2.pow r)) E2) := by
            rw [sixAdicBorelMat_add_zero_30c, sixAdicBorelMat_zero_add_30c]

/-- Iterated `ℤ₆` Borel Lorenz Eigenvector Theorem:
    `(sixAdicLorenz p x0, 1)` is an exact `ofNat (2 ^ (p * r))`-eigenvector of `M ^ r`
    for every `r : ℕ`. -/
theorem sixAdic_lorenz_is_pow_eigenvector (p x0 r : Nat) (hp : 1 ≤ p)
    (ho : 1 ≤ shortcutOddSteps p x0) (hshrink : 3 ^ shortcutOddSteps p x0 < 2 ^ p) :
    let o := shortcutOddSteps p x0
    let L := sixAdicLorenz p x0 hp ho hshrink
    let M : SixAdicBorelMat :=
      ⟨SixAdicInt.ofNat (3 ^ o), SixAdicInt.ofNat (shortcutDrift p x0), SixAdicInt.ofNat (2 ^ p)⟩
    SixAdicBorelMat.actVec (SixAdicBorelMat.pow M r) (L, SixAdicInt.one) =
      (SixAdicInt.mul (SixAdicInt.ofNat (2 ^ (p * r))) L, SixAdicInt.ofNat (2 ^ (p * r))) := by
  intro o L M
  induction r with
  | zero =>
    dsimp only [SixAdicBorelMat.pow, SixAdicBorelMat.actVec, SixAdicBorelMat.id]
    simp only [Nat.mul_zero, Nat.pow_zero]
    rw [SixAdicInt.one_mul L, sixAdicInt_zero_mul_30c, SixAdicInt.add_zero]
    apply Prod.ext
    · exact (SixAdicInt.one_mul L).symm
    · exact SixAdicInt.one_mul SixAdicInt.one
  | succ r ih =>
    dsimp only [SixAdicBorelMat.pow]
    rw [SixAdicBorelMat.actVec_mul, ih]
    have hmul : 2 ^ (p * (r + 1)) = 2 ^ p * 2 ^ (p * r) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (p * r)) (2 ^ p)]
    have h1 := sixAdic_lorenz_is_borel_eigenvector p x0 hp ho hshrink
    have hstep :=
      congrArg (fun v : SixAdicInt × SixAdicInt =>
        (SixAdicInt.mul (SixAdicInt.ofNat (2 ^ (p * r))) v.1,
         SixAdicInt.mul (SixAdicInt.ofNat (2 ^ (p * r))) v.2)) h1
    dsimp only [SixAdicBorelMat.actVec] at hstep ⊢
    apply Prod.ext
    · have hL :
          SixAdicInt.add
              (SixAdicInt.mul (SixAdicInt.ofNat (3 ^ o))
                (SixAdicInt.mul (SixAdicInt.ofNat (2 ^ (p * r))) L))
              (SixAdicInt.mul (SixAdicInt.ofNat (shortcutDrift p x0))
                (SixAdicInt.ofNat (2 ^ (p * r)))) =
            SixAdicInt.mul (SixAdicInt.ofNat (2 ^ (p * r)))
              (SixAdicInt.add (SixAdicInt.mul (SixAdicInt.ofNat (3 ^ o)) L)
                (SixAdicInt.mul (SixAdicInt.ofNat (shortcutDrift p x0)) SixAdicInt.one)) := by
        rw [sixAdicInt_mul_one_30c, SixAdicInt.mul_add]
        congr 1
        · rw [← SixAdicInt.mul_assoc (SixAdicInt.ofNat (3 ^ o)),
              SixAdicInt.mul_comm (SixAdicInt.ofNat (3 ^ o)) (SixAdicInt.ofNat (2 ^ (p * r))),
              SixAdicInt.mul_assoc]
        · exact SixAdicInt.mul_comm _ _
      rw [hL, Prod.mk.inj hstep |>.1, ← SixAdicInt.mul_assoc,
          SixAdicInt.mul_comm (SixAdicInt.ofNat (2 ^ (p * r))) (SixAdicInt.ofNat (2 ^ p)),
          ← SixAdicInt.ofNat_mul, ← hmul]
    · dsimp only
      rw [← SixAdicInt.ofNat_mul, ← hmul]

/-- Exact Affine Power Law Around the Unique `ℤ₆` Lorenz Fixed Point:
    for every `x ∈ ℤ₆` and every iteration count `r : ℕ`,
    `M^r (x, 1) = (3^(o*r) · (x - L) + 2^(p*r) · L, 2^(p*r))`. -/
theorem sixAdic_borel_pow_affine_around_lorenz (p x0 r : Nat) (hp : 1 ≤ p)
    (ho : 1 ≤ shortcutOddSteps p x0) (hshrink : 3 ^ shortcutOddSteps p x0 < 2 ^ p)
    (x : SixAdicInt) :
    let o := shortcutOddSteps p x0
    let L := sixAdicLorenz p x0 hp ho hshrink
    let M : SixAdicBorelMat :=
      ⟨SixAdicInt.ofNat (3 ^ o), SixAdicInt.ofNat (shortcutDrift p x0), SixAdicInt.ofNat (2 ^ p)⟩
    SixAdicBorelMat.actVec (SixAdicBorelMat.pow M r) (x, SixAdicInt.one) =
      (SixAdicInt.add
         (SixAdicInt.mul (SixAdicInt.ofNat (3 ^ (o * r))) (SixAdicInt.sub x L))
         (SixAdicInt.mul (SixAdicInt.ofNat (2 ^ (p * r))) L),
       SixAdicInt.ofNat (2 ^ (p * r))) := by
  intro o L M
  induction r with
  | zero =>
    dsimp only [SixAdicBorelMat.pow, SixAdicBorelMat.actVec, SixAdicBorelMat.id]
    simp only [Nat.mul_zero, Nat.pow_zero]
    apply Prod.ext
    · change SixAdicInt.add (SixAdicInt.mul SixAdicInt.one x)
          (SixAdicInt.mul SixAdicInt.zero SixAdicInt.one) =
        SixAdicInt.add (SixAdicInt.mul SixAdicInt.one (SixAdicInt.sub x L))
          (SixAdicInt.mul SixAdicInt.one L)
      rw [SixAdicInt.one_mul x, sixAdicInt_zero_mul_30c, SixAdicInt.add_zero,
          SixAdicInt.one_mul (SixAdicInt.sub x L), SixAdicInt.one_mul L,
          SixAdicInt.add_comm, sixAdicInt_sub_zero_add_30c]
    · exact SixAdicInt.one_mul SixAdicInt.one
  | succ r ih =>
    dsimp only [SixAdicBorelMat.pow]
    rw [SixAdicBorelMat.actVec_mul, ih]
    have hlor := sixAdic_lorenz_is_borel_eigenvector p x0 hp ho hshrink
    have hlor1 :
        SixAdicInt.add (SixAdicInt.mul (SixAdicInt.ofNat (3 ^ o)) L)
            (SixAdicInt.mul (SixAdicInt.ofNat (shortcutDrift p x0)) SixAdicInt.one) =
          SixAdicInt.mul (SixAdicInt.ofNat (2 ^ p)) L := by
      exact (Prod.mk.inj hlor).1
    have ho_pow : 3 ^ (o * (r + 1)) = 3 ^ o * 3 ^ (o * r) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (3 ^ (o * r)) (3 ^ o)]
    have hp_pow : 2 ^ (p * (r + 1)) = 2 ^ p * 2 ^ (p * r) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (p * r)) (2 ^ p)]
    dsimp only [SixAdicBorelMat.actVec, M]
    apply Prod.ext
    · calc
        SixAdicInt.add
            (SixAdicInt.mul (SixAdicInt.ofNat (3 ^ o))
              (SixAdicInt.add (SixAdicInt.mul (SixAdicInt.ofNat (3 ^ (o * r))) (SixAdicInt.sub x L))
                (SixAdicInt.mul (SixAdicInt.ofNat (2 ^ (p * r))) L)))
            (SixAdicInt.mul (SixAdicInt.ofNat (shortcutDrift p x0)) (SixAdicInt.ofNat (2 ^ (p * r))))
            = SixAdicInt.add
                (SixAdicInt.mul (SixAdicInt.mul (SixAdicInt.ofNat (3 ^ o)) (SixAdicInt.ofNat (3 ^ (o * r))))
                  (SixAdicInt.sub x L))
                (SixAdicInt.add
                  (SixAdicInt.mul (SixAdicInt.ofNat (2 ^ (p * r)))
                    (SixAdicInt.mul (SixAdicInt.ofNat (3 ^ o)) L))
                  (SixAdicInt.mul (SixAdicInt.ofNat (2 ^ (p * r)))
                    (SixAdicInt.mul (SixAdicInt.ofNat (shortcutDrift p x0)) SixAdicInt.one))) := by
                  rw [SixAdicInt.mul_add, SixAdicInt.mul_assoc, SixAdicInt.add_assoc]
                  congr 1
                  congr 1
                  · rw [← SixAdicInt.mul_assoc, SixAdicInt.mul_comm (SixAdicInt.ofNat (3 ^ o)),
                        SixAdicInt.mul_assoc]
                  · rw [sixAdicInt_mul_one_30c, SixAdicInt.mul_comm]
        _ = SixAdicInt.add
              (SixAdicInt.mul (SixAdicInt.ofNat (3 ^ (o * (r + 1)))) (SixAdicInt.sub x L))
              (SixAdicInt.mul (SixAdicInt.ofNat (2 ^ (p * r)))
                (SixAdicInt.mul (SixAdicInt.ofNat (2 ^ p)) L)) := by
              rw [← SixAdicInt.ofNat_mul, ← ho_pow, ← SixAdicInt.mul_add, hlor1]
        _ = SixAdicInt.add
              (SixAdicInt.mul (SixAdicInt.ofNat (3 ^ (o * (r + 1)))) (SixAdicInt.sub x L))
              (SixAdicInt.mul (SixAdicInt.ofNat (2 ^ (p * (r + 1)))) L) := by
              rw [← SixAdicInt.mul_assoc, SixAdicInt.mul_comm (SixAdicInt.ofNat (2 ^ (p * r))),
                  ← SixAdicInt.ofNat_mul, ← hp_pow]
    · dsimp only
      rw [← SixAdicInt.ofNat_mul, ← hp_pow]

private theorem three_pow_dvd_of_le_30c {m n : Nat} (h : m ≤ n) : 3 ^ m ∣ 3 ^ n := by
  have hsp : n = m + (n - m) := by omega
  rw [hsp, Nat.pow_add]
  exact ⟨3 ^ (n - m), rfl⟩

private theorem six_pow_eq_30c (k : Nat) : 6 ^ k = 2 ^ k * 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]
    rw [Nat.mul_mul_mul_comm (2 ^ k) (3 ^ k) 2 3]

/-- Deterministic `3`-Adic Borel Memory Erasure:
    once `n ≤ o * r`, **every** pair of starting states `x, y ∈ ℤ₆` has identical `3`-adic
    projection modulo `3 ^ n` after applying `M ^ r` on `(x, 1)` vs. `(y, 1)`. -/
theorem sixAdic_borel_pow_threeAdic_memory_erasure (p x0 r n : Nat) (hp : 1 ≤ p)
    (ho : 1 ≤ shortcutOddSteps p x0) (hshrink : 3 ^ shortcutOddSteps p x0 < 2 ^ p)
    (hn : n ≤ shortcutOddSteps p x0 * r) (x y : SixAdicInt) :
    let o := shortcutOddSteps p x0
    let M : SixAdicBorelMat :=
      ⟨SixAdicInt.ofNat (3 ^ o), SixAdicInt.ofNat (shortcutDrift p x0), SixAdicInt.ofNat (2 ^ p)⟩
    (SixAdicInt.toAdelicRing
      (SixAdicBorelMat.actVec (SixAdicBorelMat.pow M r) (x, SixAdicInt.one)).1).2.approx n =
    (SixAdicInt.toAdelicRing
      (SixAdicBorelMat.actVec (SixAdicBorelMat.pow M r) (y, SixAdicInt.one)).1).2.approx n := by
  intro o M
  have hzero3 : ∀ d : SixAdicInt,
      (SixAdicInt.toAdelicRing
        (SixAdicInt.mul (SixAdicInt.ofNat (3 ^ (o * r))) d)).2.approx n = 0 := by
    intro d
    rw [SixAdicInt.toAdelicRing_mul]
    change (((3 ^ (o * r) % 6 ^ n) % 3 ^ n) * (SixAdicInt.toAdelicRing d).2.approx n) % 3 ^ n = 0
    have h63 : 3 ^ n ∣ 6 ^ n := ⟨2 ^ n, by rw [six_pow_eq_30c, Nat.mul_comm]⟩
    rw [Nat.mod_mod_of_dvd _ h63, Nat.mod_eq_zero_of_dvd (three_pow_dvd_of_le_30c hn),
        Nat.zero_mul, Nat.zero_mod]
  have hred : ∀ z : SixAdicInt,
      (SixAdicInt.toAdelicRing
        (SixAdicBorelMat.actVec (SixAdicBorelMat.pow M r) (z, SixAdicInt.one)).1).2.approx n =
      (SixAdicInt.toAdelicRing
        (SixAdicInt.mul (SixAdicInt.ofNat (2 ^ (p * r))) (sixAdicLorenz p x0 hp ho hshrink))).2.approx n := by
    intro z
    rw [sixAdic_borel_pow_affine_around_lorenz p x0 r hp ho hshrink z, SixAdicInt.toAdelicRing_add]
    change (((SixAdicInt.toAdelicRing
        (SixAdicInt.mul (SixAdicInt.ofNat (3 ^ (o * r)))
          (SixAdicInt.sub z (sixAdicLorenz p x0 hp ho hshrink)))).2.approx n +
      (SixAdicInt.toAdelicRing
        (SixAdicInt.mul (SixAdicInt.ofNat (2 ^ (p * r)))
          (sixAdicLorenz p x0 hp ho hshrink))).2.approx n) % 3 ^ n) = _
    rw [hzero3, Nat.zero_add, Nat.mod_eq_of_lt (ThreeAdicInt.bounded _ n)]
  rw [hred x, hred y]

end CollatzLean
