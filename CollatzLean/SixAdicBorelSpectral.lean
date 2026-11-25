import CollatzLean.SixAdicBorelMonoid
import CollatzLean.BorelIdempotentSpectral

namespace CollatzLean

/-!
# Phase 29B: Profinite `B₂(ℤ₆)` Spectral Projectors & Unscaled Lorenz Eigen-Projection

Combines Phase 28B (`SixAdicBorelMonoid.lean`: upper-triangular Borel monoid `B₂(ℤ₆)`) with
Phase 27C (`BorelIdempotentSpectral.lean`: scaled integer projectors) and constructive Garner
CRT units in `ℤ₆`:

1. **Full `ℤ₆` Ring Subtraction & Negation Laws (`SixAdicInt.sub`):**
   defines `SixAdicInt.sub x y = add x (neg y)` and proves `ofNat_sub_of_le` linking `Nat`
   subtraction directly to ring subtraction in `ℤ₆`.
2. **Scaled Profinite Projectors `proj3`, `proj2` (`SixAdicBorelMat.spectral_resolution`):**
   proves division-free over `ℤ₆`:
   * `proj3 + proj2 = gap · I` (`proj_partition_of_unity`)
   * `proj3 · proj2 = proj2 · proj3 = 0` (`proj_orthogonality`)
   * `proj3² = gap · proj3`, `proj2² = gap · proj2` (`proj_quasi_idempotent`)
   * `gap · M = diag3 · proj3 + diag2 · proj2` (`spectral_resolution`).
3. **Constructive Unit Inverse of Every Shrinking Word (`shrinkingGapInv`, `shrinkingGap_mul_inv`):**
   for every `1 ≤ p`, `1 ≤ o`, `3^o < 2^p`, constructs the explicit profinite inverse `(2^p - 3^o)⁻¹ ∈ ℤ₆`.
4. **True Unscaled Idempotent Spectral Decomposition (`true_idempotent_decomposition`,
   `sixAdic_trueProj2_projects_to_lorenz`):**
   normalizes `(E₃, E₂) = (gap⁻¹ · proj3, gap⁻¹ · proj2)` to true orthogonal idempotents
   `E₃ + E₂ = I`, `E₃² = E₃`, `E₂² = E₂`, `M = diag3 · E₃ + diag2 · E₂`, and proves that
   `E₂` collapses ANY affine vector `(x, 1) ∈ ℤ₆²` onto the unique Lorenz fixed point
   `(sixAdicLorenz p x0, 1)`.
-/

/-- Ring subtraction `x - y` in the complete profinite ring `ℤ₆`. -/
def SixAdicInt.sub (x y : SixAdicInt) : SixAdicInt :=
  SixAdicInt.add x (SixAdicInt.neg y)

private theorem sixAdicInt_zero_add_29b (x : SixAdicInt) :
    SixAdicInt.add SixAdicInt.zero x = x := by
  rw [SixAdicInt.add_comm]
  exact SixAdicInt.add_zero x

private theorem sixAdicInt_add_left_neg_29b (x : SixAdicInt) :
    SixAdicInt.add (SixAdicInt.neg x) x = SixAdicInt.zero := by
  rw [SixAdicInt.add_comm]
  exact SixAdicInt.add_right_neg x

private theorem sixAdicInt_zero_mul_29b (x : SixAdicInt) :
    SixAdicInt.mul SixAdicInt.zero x = SixAdicInt.zero := by
  apply SixAdicInt.ext
  intro k
  simp [SixAdicInt.mul, SixAdicInt.zero, SixAdicInt.ofNat]

private theorem sixAdicInt_mul_zero_29b (x : SixAdicInt) :
    SixAdicInt.mul x SixAdicInt.zero = SixAdicInt.zero := by
  rw [SixAdicInt.mul_comm]
  exact sixAdicInt_zero_mul_29b x

private theorem sixAdicInt_mul_one_29b (x : SixAdicInt) :
    SixAdicInt.mul x SixAdicInt.one = x := by
  rw [SixAdicInt.mul_comm]
  exact SixAdicInt.one_mul x

private theorem sixAdicInt_add_mul_29b (x y z : SixAdicInt) :
    SixAdicInt.mul (SixAdicInt.add x y) z =
      SixAdicInt.add (SixAdicInt.mul x z) (SixAdicInt.mul y z) := by
  rw [SixAdicInt.mul_comm, SixAdicInt.mul_add, SixAdicInt.mul_comm z x, SixAdicInt.mul_comm z y]

private theorem sixAdicInt_add_cancel_right_29b (a b c : SixAdicInt)
    (h : SixAdicInt.add a c = SixAdicInt.add b c) : a = b := by
  calc
    a = SixAdicInt.add a SixAdicInt.zero := (SixAdicInt.add_zero a).symm
    _ = SixAdicInt.add a (SixAdicInt.add c (SixAdicInt.neg c)) := by rw [SixAdicInt.add_right_neg]
    _ = SixAdicInt.add (SixAdicInt.add a c) (SixAdicInt.neg c) := (SixAdicInt.add_assoc _ _ _).symm
    _ = SixAdicInt.add (SixAdicInt.add b c) (SixAdicInt.neg c) := by rw [h]
    _ = SixAdicInt.add b (SixAdicInt.add c (SixAdicInt.neg c)) := SixAdicInt.add_assoc _ _ _
    _ = SixAdicInt.add b SixAdicInt.zero := by rw [SixAdicInt.add_right_neg]
    _ = b := SixAdicInt.add_zero b

private theorem sixAdicInt_neg_unique_29b (x y : SixAdicInt)
    (h : SixAdicInt.add x y = SixAdicInt.zero) : y = SixAdicInt.neg x := by
  have h1 : SixAdicInt.add y x = SixAdicInt.add (SixAdicInt.neg x) x := by
    rw [SixAdicInt.add_comm y x, h, sixAdicInt_add_left_neg_29b]
  exact sixAdicInt_add_cancel_right_29b y (SixAdicInt.neg x) x h1

private theorem sixAdicInt_mul_neg_29b (x y : SixAdicInt) :
    SixAdicInt.mul x (SixAdicInt.neg y) = SixAdicInt.neg (SixAdicInt.mul x y) := by
  apply sixAdicInt_neg_unique_29b (SixAdicInt.mul x y)
  rw [← SixAdicInt.mul_add, SixAdicInt.add_right_neg, sixAdicInt_mul_zero_29b]

private theorem sixAdicInt_neg_mul_29b (x y : SixAdicInt) :
    SixAdicInt.mul (SixAdicInt.neg x) y = SixAdicInt.neg (SixAdicInt.mul x y) := by
  rw [SixAdicInt.mul_comm, sixAdicInt_mul_neg_29b, SixAdicInt.mul_comm]

private theorem sixAdicInt_mul_sub_29b (x y z : SixAdicInt) :
    SixAdicInt.mul x (SixAdicInt.sub y z) =
      SixAdicInt.sub (SixAdicInt.mul x y) (SixAdicInt.mul x z) := by
  simp only [SixAdicInt.sub, SixAdicInt.mul_add, sixAdicInt_mul_neg_29b]

private theorem sixAdicInt_sub_mul_29b (x y z : SixAdicInt) :
    SixAdicInt.mul (SixAdicInt.sub x y) z =
      SixAdicInt.sub (SixAdicInt.mul x z) (SixAdicInt.mul y z) := by
  rw [SixAdicInt.mul_comm, sixAdicInt_mul_sub_29b, SixAdicInt.mul_comm z x, SixAdicInt.mul_comm z y]

private theorem sixAdicInt_ofNat_add_29b (a b : Nat) :
    SixAdicInt.ofNat (a + b) = SixAdicInt.add (SixAdicInt.ofNat a) (SixAdicInt.ofNat b) := by
  apply SixAdicInt.ext
  intro k
  simp only [SixAdicInt.ofNat, SixAdicInt.add]
  exact Nat.add_mod a b (6 ^ k)

private theorem sixAdicInt_ofNat_sub_of_le_29b (a b : Nat) (h : b ≤ a) :
    SixAdicInt.ofNat (a - b) = SixAdicInt.sub (SixAdicInt.ofNat a) (SixAdicInt.ofNat b) := by
  apply sixAdicInt_add_cancel_right_29b _ _ (SixAdicInt.ofNat b)
  rw [← sixAdicInt_ofNat_add_29b, Nat.sub_add_cancel h]
  simp only [SixAdicInt.sub, SixAdicInt.add_assoc, sixAdicInt_add_left_neg_29b, SixAdicInt.add_zero]

private theorem sixAdicInt_scale_assoc_29b (s t : SixAdicInt) (M : SixAdicBorelMat) :
    SixAdicBorelMat.scale s (SixAdicBorelMat.scale t M) =
      SixAdicBorelMat.scale (SixAdicInt.mul s t) M := by
  rcases M with ⟨d3, c, d2⟩
  simp only [SixAdicBorelMat.scale]
  apply SixAdicBorelMat.ext <;> exact (SixAdicInt.mul_assoc _ _ _).symm

private theorem sixAdicInt_scale_add_29b (s : SixAdicInt) (A B : SixAdicBorelMat) :
    SixAdicBorelMat.scale s (SixAdicBorelMat.add A B) =
      SixAdicBorelMat.add (SixAdicBorelMat.scale s A) (SixAdicBorelMat.scale s B) := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  simp only [SixAdicBorelMat.scale, SixAdicBorelMat.add]
  apply SixAdicBorelMat.ext <;> exact SixAdicInt.mul_add _ _ _

private theorem sixAdicBorelMat_add_scale_29b (s t : SixAdicInt) (M : SixAdicBorelMat) :
    SixAdicBorelMat.add (SixAdicBorelMat.scale s M) (SixAdicBorelMat.scale t M) =
      SixAdicBorelMat.scale (SixAdicInt.add s t) M := by
  rcases M with ⟨d3, c, d2⟩
  simp only [SixAdicBorelMat.add, SixAdicBorelMat.scale]
  apply SixAdicBorelMat.ext <;> exact (sixAdicInt_add_mul_29b _ _ _).symm

private theorem sixAdicBorelMat_mul_scale_left_29b (s : SixAdicInt) (A B : SixAdicBorelMat) :
    SixAdicBorelMat.mul (SixAdicBorelMat.scale s A) B =
      SixAdicBorelMat.scale s (SixAdicBorelMat.mul A B) := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  simp only [SixAdicBorelMat.mul, SixAdicBorelMat.scale]
  apply SixAdicBorelMat.ext
  · exact SixAdicInt.mul_assoc s a3 b3
  · rw [SixAdicInt.mul_assoc s a3 bc, SixAdicInt.mul_assoc s ac b2, ← SixAdicInt.mul_add]
  · exact SixAdicInt.mul_assoc s a2 b2

private theorem sixAdicBorelMat_mul_scale_right_29b (s : SixAdicInt) (A B : SixAdicBorelMat) :
    SixAdicBorelMat.mul A (SixAdicBorelMat.scale s B) =
      SixAdicBorelMat.scale s (SixAdicBorelMat.mul A B) := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  simp only [SixAdicBorelMat.mul, SixAdicBorelMat.scale]
  apply SixAdicBorelMat.ext
  · rw [← SixAdicInt.mul_assoc, SixAdicInt.mul_comm a3 s, SixAdicInt.mul_assoc]
  · rw [← SixAdicInt.mul_assoc a3 s bc, SixAdicInt.mul_comm a3 s, SixAdicInt.mul_assoc s a3 bc,
        ← SixAdicInt.mul_assoc ac s b2, SixAdicInt.mul_comm ac s, SixAdicInt.mul_assoc s ac b2,
        ← SixAdicInt.mul_add]
  · rw [← SixAdicInt.mul_assoc a2 s b2, SixAdicInt.mul_comm a2 s, SixAdicInt.mul_assoc s a2 b2]

/-- Eigenvalue spectral gap `diag2 - diag3` in `ℤ₆`. -/
def SixAdicBorelMat.gap (M : SixAdicBorelMat) : SixAdicInt :=
  SixAdicInt.sub M.diag2 M.diag3

/-- Scaled `diag3`-spectral projector `P₃(M) = [[gap, -cocycle], [0, 0]]` in `M₂(ℤ₆)`. -/
def SixAdicBorelMat.proj3 (M : SixAdicBorelMat) : SixAdicBorelMat :=
  ⟨M.gap, SixAdicInt.neg M.cocycle, SixAdicInt.zero⟩

/-- Scaled `diag2`-spectral projector `P₂(M) = [[0, cocycle], [0, gap]]` in `M₂(ℤ₆)`. -/
def SixAdicBorelMat.proj2 (M : SixAdicBorelMat) : SixAdicBorelMat :=
  ⟨SixAdicInt.zero, M.cocycle, M.gap⟩

/-- Partition of Unity in `M₂(ℤ₆)`: `P₃(M) + P₂(M) = gap(M) · I`. -/
theorem SixAdicBorelMat.proj_partition_of_unity (M : SixAdicBorelMat) :
    SixAdicBorelMat.add M.proj3 M.proj2 = SixAdicBorelMat.scale M.gap SixAdicBorelMat.id := by
  rcases M with ⟨d3, c, d2⟩
  simp only [SixAdicBorelMat.add, SixAdicBorelMat.proj3, SixAdicBorelMat.proj2,
    SixAdicBorelMat.scale, SixAdicBorelMat.gap, SixAdicBorelMat.id]
  apply SixAdicBorelMat.ext
  · rw [SixAdicInt.add_zero, sixAdicInt_mul_one_29b]
  · rw [sixAdicInt_add_left_neg_29b, sixAdicInt_mul_zero_29b]
  · rw [sixAdicInt_zero_add_29b, sixAdicInt_mul_one_29b]

/-- Mutual Orthogonality in `M₂(ℤ₆)`: `P₃(M) · P₂(M) = 0` and `P₂(M) · P₃(M) = 0`. -/
theorem SixAdicBorelMat.proj_orthogonality (M : SixAdicBorelMat) :
    SixAdicBorelMat.mul M.proj3 M.proj2 = SixAdicBorelMat.zero ∧
    SixAdicBorelMat.mul M.proj2 M.proj3 = SixAdicBorelMat.zero := by
  rcases M with ⟨d3, c, d2⟩
  simp only [SixAdicBorelMat.mul, SixAdicBorelMat.proj3, SixAdicBorelMat.proj2,
    SixAdicBorelMat.zero, SixAdicBorelMat.gap]
  constructor
  · apply SixAdicBorelMat.ext
    · exact sixAdicInt_mul_zero_29b _
    · dsimp only
      rw [sixAdicInt_neg_mul_29b, SixAdicInt.mul_comm c (SixAdicInt.sub d2 d3),
          SixAdicInt.add_right_neg]
    · exact sixAdicInt_zero_mul_29b _
  · apply SixAdicBorelMat.ext
    · exact sixAdicInt_zero_mul_29b _
    · dsimp only
      rw [sixAdicInt_zero_mul_29b, sixAdicInt_zero_add_29b, sixAdicInt_mul_zero_29b]
    · exact sixAdicInt_mul_zero_29b _

/-- Quasi-Idempotence in `M₂(ℤ₆)`:
    `P₃(M)² = gap(M) · P₃(M)` and `P₂(M)² = gap(M) · P₂(M)`. -/
theorem SixAdicBorelMat.proj_quasi_idempotent (M : SixAdicBorelMat) :
    SixAdicBorelMat.mul M.proj3 M.proj3 = SixAdicBorelMat.scale M.gap M.proj3 ∧
    SixAdicBorelMat.mul M.proj2 M.proj2 = SixAdicBorelMat.scale M.gap M.proj2 := by
  rcases M with ⟨d3, c, d2⟩
  simp only [SixAdicBorelMat.mul, SixAdicBorelMat.proj3, SixAdicBorelMat.proj2,
    SixAdicBorelMat.scale, SixAdicBorelMat.gap]
  constructor
  · apply SixAdicBorelMat.ext
    · rfl
    · dsimp only
      rw [sixAdicInt_mul_neg_29b, sixAdicInt_mul_zero_29b, SixAdicInt.add_zero]
    · exact sixAdicInt_zero_mul_29b _
  · apply SixAdicBorelMat.ext
    · exact sixAdicInt_zero_mul_29b _
    · dsimp only
      rw [sixAdicInt_zero_mul_29b, sixAdicInt_zero_add_29b, SixAdicInt.mul_comm c (SixAdicInt.sub d2 d3)]
    · rfl

/-- Division-Free Spectral Resolution in `M₂(ℤ₆)`:
    `gap(M) · M = diag3 · P₃(M) + diag2 · P₂(M)`. -/
theorem SixAdicBorelMat.spectral_resolution (M : SixAdicBorelMat) :
    SixAdicBorelMat.scale M.gap M =
      SixAdicBorelMat.add (SixAdicBorelMat.scale M.diag3 M.proj3)
        (SixAdicBorelMat.scale M.diag2 M.proj2) := by
  rcases M with ⟨d3, c, d2⟩
  simp only [SixAdicBorelMat.scale, SixAdicBorelMat.add, SixAdicBorelMat.proj3,
    SixAdicBorelMat.proj2, SixAdicBorelMat.gap]
  apply SixAdicBorelMat.ext
  · dsimp only
    rw [sixAdicInt_mul_zero_29b, SixAdicInt.add_zero, sixAdicInt_sub_mul_29b,
        sixAdicInt_mul_sub_29b, SixAdicInt.mul_comm d3 d2]
  · dsimp only
    rw [sixAdicInt_sub_mul_29b, sixAdicInt_mul_neg_29b]
    exact SixAdicInt.add_comm _ _
  · dsimp only
    rw [sixAdicInt_mul_zero_29b, sixAdicInt_zero_add_29b, sixAdicInt_sub_mul_29b,
        sixAdicInt_mul_sub_29b, SixAdicInt.mul_comm d2 d3]

private theorem two_pow_mod_two_29b (p : Nat) (hp : 1 ≤ p) : 2 ^ p % 2 = 0 := by
  have hsp : p = (p - 1) + 1 := by omega
  rw [hsp, Nat.pow_succ]
  omega

private theorem three_pow_mod_two_29b (o : Nat) : 3 ^ o % 2 = 1 := by
  induction o with
  | zero => decide
  | succ o ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem two_pow_mod_three_ne_zero_29b (p : Nat) : 2 ^ p % 3 ≠ 0 := by
  induction p with
  | zero => decide
  | succ p ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    have hm : 2 ^ p % 3 = 1 ∨ 2 ^ p % 3 = 2 := by omega
    rcases hm with h1 | h2 <;> simp [*]

private theorem three_pow_mod_three_29b (o : Nat) (ho : 1 ≤ o) : 3 ^ o % 3 = 0 := by
  have hsp : o = (o - 1) + 1 := by omega
  rw [hsp, Nat.pow_succ]
  omega

private theorem two_pow_sub_three_pow_coprime6_29b (p o : Nat) (hp : 1 ≤ p) (ho : 1 ≤ o)
    (hshrink : 3 ^ o < 2 ^ p) :
    (2 ^ p - 3 ^ o) % 2 = 1 ∧ (2 ^ p - 3 ^ o) % 3 ≠ 0 := by
  have h2_2 := two_pow_mod_two_29b p hp
  have h3_2 := three_pow_mod_two_29b o
  have h2_3 := two_pow_mod_three_ne_zero_29b p
  have h3_3 := three_pow_mod_three_29b o ho
  have heq : (2 ^ p - 3 ^ o) + 3 ^ o = 2 ^ p := Nat.sub_add_cancel (Nat.le_of_lt hshrink)
  constructor
  · omega
  · have hm3 := congrArg (· % 3) heq
    rw [Nat.add_mod, h3_3, Nat.add_zero, Nat.mod_mod] at hm3
    omega

/-- Explicit Constructive Profinite Inverse `(2^p - 3^o)⁻¹ ∈ ℤ₆` for Every Shrinking Word. -/
def shrinkingGapInv (p o : Nat) (hp : 1 ≤ p) (ho : 1 ≤ o) (hshrink : 3 ^ o < 2 ^ p) : SixAdicInt :=
  let hcop := two_pow_sub_three_pow_coprime6_29b p o hp ho hshrink
  (SixAdicUnit.inv (SixAdicUnit.ofCoprime6 (2 ^ p - 3 ^ o) hcop.1 hcop.2)).toSixAdicInt

/-- Exact Invertibility Law in `ℤ₆`:
    `(ofNat (2^p) - ofNat (3^o)) * shrinkingGapInv p o = 1`. -/
theorem shrinkingGap_mul_inv (p o : Nat) (hp : 1 ≤ p) (ho : 1 ≤ o) (hshrink : 3 ^ o < 2 ^ p) :
    SixAdicInt.mul (SixAdicInt.sub (SixAdicInt.ofNat (2 ^ p)) (SixAdicInt.ofNat (3 ^ o)))
      (shrinkingGapInv p o hp ho hshrink) = SixAdicInt.one := by
  let hcop := two_pow_sub_three_pow_coprime6_29b p o hp ho hshrink
  let U : SixAdicUnit := SixAdicUnit.ofCoprime6 (2 ^ p - 3 ^ o) hcop.1 hcop.2
  have hU : U.toSixAdicInt = SixAdicInt.ofNat (2 ^ p - 3 ^ o) :=
    SixAdicUnit.ofCoprime6_toSixAdicInt (2 ^ p - 3 ^ o) hcop.1 hcop.2
  rw [← sixAdicInt_ofNat_sub_of_le_29b (2 ^ p) (3 ^ o) (Nat.le_of_lt hshrink), ← hU]
  change SixAdicInt.mul U.toSixAdicInt (SixAdicUnit.inv U).toSixAdicInt = SixAdicInt.one
  rw [← SixAdicUnit.toSixAdicInt_mul, SixAdicUnit.mul_right_inv, SixAdicUnit.toSixAdicInt_one]

/-- True Unscaled Orthogonal Idempotent Spectral Decomposition in `M₂(ℤ₆)`:
    whenever `M.gap * gInv = 1`, `E₃ = gInv · proj3 M` and `E₂ = gInv · proj2 M` satisfy
    `E₃ + E₂ = I`, `E₃ · E₂ = E₂ · E₃ = 0`, `E₃² = E₃`, `E₂² = E₂`, and
    `M = diag3 · E₃ + diag2 · E₂`. -/
theorem SixAdicBorelMat.true_idempotent_decomposition (M : SixAdicBorelMat) (gInv : SixAdicInt)
    (hinv : SixAdicInt.mul M.gap gInv = SixAdicInt.one) :
    let E3 := SixAdicBorelMat.scale gInv M.proj3
    let E2 := SixAdicBorelMat.scale gInv M.proj2
    SixAdicBorelMat.add E3 E2 = SixAdicBorelMat.id ∧
    SixAdicBorelMat.mul E3 E2 = SixAdicBorelMat.zero ∧
    SixAdicBorelMat.mul E2 E3 = SixAdicBorelMat.zero ∧
    SixAdicBorelMat.mul E3 E3 = E3 ∧
    SixAdicBorelMat.mul E2 E2 = E2 ∧
    M = SixAdicBorelMat.add (SixAdicBorelMat.scale M.diag3 E3)
          (SixAdicBorelMat.scale M.diag2 E2) := by
  have hinv' : SixAdicInt.mul gInv M.gap = SixAdicInt.one := by
    rw [SixAdicInt.mul_comm]
    exact hinv
  have hscale_one : ∀ A : SixAdicBorelMat, SixAdicBorelMat.scale SixAdicInt.one A = A := by
    intro A
    rcases A with ⟨a3, ac, a2⟩
    simp only [SixAdicBorelMat.scale]
    apply SixAdicBorelMat.ext <;> exact SixAdicInt.one_mul _
  have hscale_zero : ∀ s : SixAdicInt, SixAdicBorelMat.scale s SixAdicBorelMat.zero = SixAdicBorelMat.zero := by
    intro s
    simp only [SixAdicBorelMat.scale, SixAdicBorelMat.zero]
    apply SixAdicBorelMat.ext <;> exact sixAdicInt_mul_zero_29b s
  have hpart := M.proj_partition_of_unity
  have horth := M.proj_orthogonality
  have hqid := M.proj_quasi_idempotent
  have hspec := M.spectral_resolution
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← sixAdicInt_scale_add_29b, hpart, sixAdicInt_scale_assoc_29b, hinv', hscale_one]
  · rw [sixAdicBorelMat_mul_scale_left_29b, sixAdicBorelMat_mul_scale_right_29b, horth.1,
        hscale_zero, hscale_zero]
  · rw [sixAdicBorelMat_mul_scale_left_29b, sixAdicBorelMat_mul_scale_right_29b, horth.2,
        hscale_zero, hscale_zero]
  · rw [sixAdicBorelMat_mul_scale_left_29b, sixAdicBorelMat_mul_scale_right_29b, hqid.1,
        sixAdicInt_scale_assoc_29b, sixAdicInt_scale_assoc_29b, SixAdicInt.mul_assoc gInv gInv M.gap,
        hinv', sixAdicInt_mul_one_29b]
  · rw [sixAdicBorelMat_mul_scale_left_29b, sixAdicBorelMat_mul_scale_right_29b, hqid.2,
        sixAdicInt_scale_assoc_29b, sixAdicInt_scale_assoc_29b, SixAdicInt.mul_assoc gInv gInv M.gap,
        hinv', sixAdicInt_mul_one_29b]
  · calc
      M = SixAdicBorelMat.scale SixAdicInt.one M := (hscale_one M).symm
      _ = SixAdicBorelMat.scale (SixAdicInt.mul gInv M.gap) M := by rw [hinv']
      _ = SixAdicBorelMat.scale gInv (SixAdicBorelMat.scale M.gap M) :=
            (sixAdicInt_scale_assoc_29b _ _ _).symm
      _ = SixAdicBorelMat.scale gInv
            (SixAdicBorelMat.add (SixAdicBorelMat.scale M.diag3 M.proj3)
              (SixAdicBorelMat.scale M.diag2 M.proj2)) := by rw [hspec]
      _ = SixAdicBorelMat.add
            (SixAdicBorelMat.scale gInv (SixAdicBorelMat.scale M.diag3 M.proj3))
            (SixAdicBorelMat.scale gInv (SixAdicBorelMat.scale M.diag2 M.proj2)) :=
            sixAdicInt_scale_add_29b _ _ _
      _ = SixAdicBorelMat.add
            (SixAdicBorelMat.scale M.diag3 (SixAdicBorelMat.scale gInv M.proj3))
            (SixAdicBorelMat.scale M.diag2 (SixAdicBorelMat.scale gInv M.proj2)) := by
            rw [sixAdicInt_scale_assoc_29b, SixAdicInt.mul_comm gInv M.diag3,
                ← sixAdicInt_scale_assoc_29b, sixAdicInt_scale_assoc_29b gInv M.diag2,
                SixAdicInt.mul_comm gInv M.diag2, ← sixAdicInt_scale_assoc_29b]

/-- Universal Affine Collapse onto the Unique `ℤ₆` Lorenz Fixed Point:
    the true unscaled spectral projector `E₂ = shrinkingGapInv * proj2 M` maps EVERY
    affine vector `(x, 1) ∈ ℤ₆²` directly onto `(sixAdicLorenz p x0, 1)`. -/
theorem sixAdic_trueProj2_projects_to_lorenz (p x0 : Nat) (hp : 1 ≤ p)
    (ho : 1 ≤ shortcutOddSteps p x0) (hshrink : 3 ^ shortcutOddSteps p x0 < 2 ^ p)
    (x : SixAdicInt) :
    let o := shortcutOddSteps p x0
    let M : SixAdicBorelMat :=
      ⟨SixAdicInt.ofNat (3 ^ o), SixAdicInt.ofNat (shortcutDrift p x0), SixAdicInt.ofNat (2 ^ p)⟩
    let E2 := SixAdicBorelMat.scale (shrinkingGapInv p o hp ho hshrink) M.proj2
    SixAdicBorelMat.actVec E2 (x, SixAdicInt.one) =
      (sixAdicLorenz p x0 hp ho hshrink, SixAdicInt.one) := by
  intro o M E2
  have hgap : M.gap = SixAdicInt.sub (SixAdicInt.ofNat (2 ^ p)) (SixAdicInt.ofNat (3 ^ o)) := rfl
  have hinv : SixAdicInt.mul M.gap (shrinkingGapInv p o hp ho hshrink) = SixAdicInt.one := by
    rw [hgap]
    exact shrinkingGap_mul_inv p o hp ho hshrink
  have hinv' : SixAdicInt.mul (shrinkingGapInv p o hp ho hshrink) M.gap = SixAdicInt.one := by
    rw [SixAdicInt.mul_comm]
    exact hinv
  have hlor :
      SixAdicInt.mul (shrinkingGapInv p o hp ho hshrink) (SixAdicInt.ofNat (shortcutDrift p x0)) =
        sixAdicLorenz p x0 hp ho hshrink :=
    rfl
  dsimp only [E2, SixAdicBorelMat.scale, SixAdicBorelMat.proj2, SixAdicBorelMat.actVec, M]
  apply Prod.ext
  · rw [sixAdicInt_mul_zero_29b, sixAdicInt_zero_mul_29b, sixAdicInt_zero_add_29b,
        sixAdicInt_mul_one_29b, hlor]
  · change SixAdicInt.mul (SixAdicInt.mul (shrinkingGapInv p o hp ho hshrink) M.gap)
        SixAdicInt.one = SixAdicInt.one
    rw [hinv', SixAdicInt.one_mul]

end CollatzLean
