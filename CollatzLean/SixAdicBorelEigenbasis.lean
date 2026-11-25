import CollatzLean.SixAdicBorelLucas

namespace CollatzLean

/-!
# Phase 32B: Profinite `B₂(ℤ₆)` Adjugate, Unit Group Inverses, & True `B₂(ℤ₆)ˣ` Eigenbasis Similarity

Extends Phase 31B (`SixAdicBorelLucas.lean`) with the complete similarity theory in **`B₂(ℤ₆)ˣ`**:

1. **Diagonal Matrices & Homomorphism Laws (`SixAdicBorelMat.diag`, `diag_mul`, `diag_pow`):**
   embeds `ℤ₆ × ℤ₆` cleanly as upper-triangular matrices with zero cocycle.
2. **Profinite Adjugate & Unit-Determinant Inverses (`SixAdicBorelMat.adj`, `mul_adj_eq_det`,
   `adj_mul_eq_det`, `adj_antihom`, `invOfUnitDet`, `mul_invOfUnitDet`):**
   every `M ∈ B₂(ℤ₆)` satisfies `M · adj(M) = adj(M) · M = det(M) · I`, and every unit-determinant
   Borel matrix is explicitly two-sided invertible in `B₂(ℤ₆)`.
3. **True Unscaled `B₂(ℤ₆)ˣ` Eigenbasis Similarity Diagonalization (`eigenbasis`, `eigenbasisInv`,
   `eigenbasis_mul_inv`, `eigenbasis_conj_diag`, `pow_eq_eigenbasis_conj_diag_pow`,
   `sixAdic_shrinking_word_eigenbasis_diagonalizable`):**
   for EVERY shrinking word `(3^o < 2^p)`, constructs explicit `P, P⁻¹ ∈ B₂(ℤ₆)ˣ` such that
   **`P⁻¹ · M · P = diag(3^o, 2^p)`** and **`M^r = P · diag(3^(o·r), 2^(p·r)) · P⁻¹`**,
   directly contrasting local profinite `B₂(ℤ₆)ˣ` diagonalizability with the global `GL₂(ℤ)`
   obstruction (`det P = 2^p - 3^o ≥ 5`).
-/

private theorem sixAdicInt_zero_add_32b (x : SixAdicInt) :
    SixAdicInt.add SixAdicInt.zero x = x := by
  rw [SixAdicInt.add_comm]
  exact SixAdicInt.add_zero x

private theorem sixAdicInt_zero_mul_32b (x : SixAdicInt) :
    SixAdicInt.mul SixAdicInt.zero x = SixAdicInt.zero := by
  apply SixAdicInt.ext
  intro k
  simp [SixAdicInt.mul, SixAdicInt.zero, SixAdicInt.ofNat]

private theorem sixAdicInt_mul_zero_32b (x : SixAdicInt) :
    SixAdicInt.mul x SixAdicInt.zero = SixAdicInt.zero := by
  rw [SixAdicInt.mul_comm]
  exact sixAdicInt_zero_mul_32b x

private theorem sixAdicInt_mul_one_32b (x : SixAdicInt) :
    SixAdicInt.mul x SixAdicInt.one = x := by
  rw [SixAdicInt.mul_comm]
  exact SixAdicInt.one_mul x

private theorem sixAdicInt_add_right_cancel_32b {u v w : SixAdicInt}
    (h : SixAdicInt.add u w = SixAdicInt.add v w) : u = v := by
  calc
    u = SixAdicInt.add u SixAdicInt.zero := (SixAdicInt.add_zero u).symm
    _ = SixAdicInt.add u (SixAdicInt.add w (SixAdicInt.neg w)) := by rw [SixAdicInt.add_right_neg]
    _ = SixAdicInt.add (SixAdicInt.add u w) (SixAdicInt.neg w) :=
          (SixAdicInt.add_assoc u w (SixAdicInt.neg w)).symm
    _ = SixAdicInt.add (SixAdicInt.add v w) (SixAdicInt.neg w) := by rw [h]
    _ = SixAdicInt.add v (SixAdicInt.add w (SixAdicInt.neg w)) :=
          SixAdicInt.add_assoc v w (SixAdicInt.neg w)
    _ = SixAdicInt.add v SixAdicInt.zero := by rw [SixAdicInt.add_right_neg]
    _ = v := SixAdicInt.add_zero v

private theorem sixAdicInt_neg_unique_32b (x y : SixAdicInt)
    (h : SixAdicInt.add x y = SixAdicInt.zero) : y = SixAdicInt.neg x := by
  apply sixAdicInt_add_right_cancel_32b (w := x)
  rw [SixAdicInt.add_comm y x, h, SixAdicInt.add_comm (SixAdicInt.neg x) x, SixAdicInt.add_right_neg]

private theorem sixAdicInt_neg_add_32b (x y : SixAdicInt) :
    SixAdicInt.neg (SixAdicInt.add x y) = SixAdicInt.add (SixAdicInt.neg x) (SixAdicInt.neg y) := by
  symm
  apply sixAdicInt_neg_unique_32b (SixAdicInt.add x y)
  calc
    SixAdicInt.add (SixAdicInt.add x y) (SixAdicInt.add (SixAdicInt.neg x) (SixAdicInt.neg y))
        = SixAdicInt.add (SixAdicInt.add (SixAdicInt.add x y) (SixAdicInt.neg x)) (SixAdicInt.neg y) :=
            (SixAdicInt.add_assoc _ _ _).symm
    _ = SixAdicInt.add (SixAdicInt.add (SixAdicInt.add y x) (SixAdicInt.neg x)) (SixAdicInt.neg y) := by
          rw [SixAdicInt.add_comm x y]
    _ = SixAdicInt.add (SixAdicInt.add y (SixAdicInt.add x (SixAdicInt.neg x))) (SixAdicInt.neg y) := by
          rw [SixAdicInt.add_assoc y x (SixAdicInt.neg x)]
    _ = SixAdicInt.add y (SixAdicInt.neg y) := by
          rw [SixAdicInt.add_right_neg, SixAdicInt.add_zero]
    _ = SixAdicInt.zero := SixAdicInt.add_right_neg y

private theorem sixAdicInt_mul_neg_32b (x y : SixAdicInt) :
    SixAdicInt.mul x (SixAdicInt.neg y) = SixAdicInt.neg (SixAdicInt.mul x y) := by
  apply sixAdicInt_neg_unique_32b (SixAdicInt.mul x y)
  rw [← SixAdicInt.mul_add, SixAdicInt.add_right_neg, sixAdicInt_mul_zero_32b]

private theorem sixAdicInt_neg_mul_32b (x y : SixAdicInt) :
    SixAdicInt.mul (SixAdicInt.neg x) y = SixAdicInt.neg (SixAdicInt.mul x y) := by
  rw [SixAdicInt.mul_comm, sixAdicInt_mul_neg_32b, SixAdicInt.mul_comm]

private theorem sixAdicInt_sub_add_cancel_32b (x y : SixAdicInt) :
    SixAdicInt.add (SixAdicInt.sub x y) y = x := by
  simp only [SixAdicInt.sub]
  rw [SixAdicInt.add_assoc, SixAdicInt.add_comm (SixAdicInt.neg y) y,
      SixAdicInt.add_right_neg, SixAdicInt.add_zero]

private theorem sixAdicInt_mul_sub_32b (x y z : SixAdicInt) :
    SixAdicInt.mul x (SixAdicInt.sub y z) =
      SixAdicInt.sub (SixAdicInt.mul x y) (SixAdicInt.mul x z) := by
  simp only [SixAdicInt.sub, SixAdicInt.mul_add, sixAdicInt_mul_neg_32b]

private theorem sixAdicBorelMat_mul_id_32b (M : SixAdicBorelMat) :
    SixAdicBorelMat.mul M SixAdicBorelMat.id = M := by
  rcases M with ⟨d3, c, d2⟩
  simp only [SixAdicBorelMat.mul, SixAdicBorelMat.id]
  apply SixAdicBorelMat.ext
  · exact sixAdicInt_mul_one_32b d3
  · dsimp only
    rw [sixAdicInt_mul_zero_32b d3, sixAdicInt_zero_add_32b, sixAdicInt_mul_one_32b c]
  · exact sixAdicInt_mul_one_32b d2

private theorem sixAdicBorelMat_id_mul_32b (M : SixAdicBorelMat) :
    SixAdicBorelMat.mul SixAdicBorelMat.id M = M := by
  rcases M with ⟨d3, c, d2⟩
  simp only [SixAdicBorelMat.mul, SixAdicBorelMat.id]
  apply SixAdicBorelMat.ext
  · exact SixAdicInt.one_mul d3
  · dsimp only
    rw [SixAdicInt.one_mul c, sixAdicInt_zero_mul_32b d2, SixAdicInt.add_zero]
  · exact SixAdicInt.one_mul d2

private theorem sixAdicBorelMat_mul_assoc_32b (A B C : SixAdicBorelMat) :
    SixAdicBorelMat.mul (SixAdicBorelMat.mul A B) C =
      SixAdicBorelMat.mul A (SixAdicBorelMat.mul B C) := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  rcases C with ⟨c3, cc, c2⟩
  simp only [SixAdicBorelMat.mul]
  apply SixAdicBorelMat.ext
  · exact SixAdicInt.mul_assoc a3 b3 c3
  · dsimp only
    rw [SixAdicInt.mul_add a3 (SixAdicInt.mul b3 cc) (SixAdicInt.mul bc c2),
        SixAdicInt.mul_comm (SixAdicInt.add (SixAdicInt.mul a3 bc) (SixAdicInt.mul ac b2)) c2,
        SixAdicInt.mul_add c2 (SixAdicInt.mul a3 bc) (SixAdicInt.mul ac b2),
        SixAdicInt.mul_comm c2 (SixAdicInt.mul a3 bc),
        SixAdicInt.mul_comm c2 (SixAdicInt.mul ac b2),
        ← SixAdicInt.mul_assoc a3 b3 cc,
        ← SixAdicInt.mul_assoc a3 bc c2,
        ← SixAdicInt.mul_assoc ac b2 c2,
        SixAdicInt.add_assoc]
  · exact SixAdicInt.mul_assoc a2 b2 c2

/-- Diagonal matrix `diag(d3, d2)` inside `B₂(ℤ₆)`. -/
def SixAdicBorelMat.diag (d3 d2 : SixAdicInt) : SixAdicBorelMat :=
  ⟨d3, SixAdicInt.zero, d2⟩

/-- Multiplication law for diagonal Borel matrices. -/
theorem SixAdicBorelMat.diag_mul (a3 a2 b3 b2 : SixAdicInt) :
    SixAdicBorelMat.mul (SixAdicBorelMat.diag a3 a2) (SixAdicBorelMat.diag b3 b2) =
      SixAdicBorelMat.diag (SixAdicInt.mul a3 b3) (SixAdicInt.mul a2 b2) := by
  simp only [SixAdicBorelMat.diag, SixAdicBorelMat.mul]
  apply SixAdicBorelMat.ext
  · rfl
  · dsimp only
    rw [sixAdicInt_mul_zero_32b a3, sixAdicInt_zero_mul_32b b2, SixAdicInt.add_zero]
  · rfl

/-- Power law for diagonal Borel matrices: `(diag d3 d2)^r = diag (d3^r) (d2^r)`. -/
theorem SixAdicBorelMat.diag_pow (d3 d2 : SixAdicInt) (r : Nat) :
    SixAdicBorelMat.pow (SixAdicBorelMat.diag d3 d2) r =
      SixAdicBorelMat.diag (SixAdicInt.pow d3 r) (SixAdicInt.pow d2 r) := by
  induction r with
  | zero =>
    simp [SixAdicBorelMat.pow, SixAdicBorelMat.id, SixAdicBorelMat.diag, SixAdicInt.pow]
  | succ r ih =>
    simp only [SixAdicBorelMat.pow, SixAdicInt.pow, ih, SixAdicBorelMat.diag_mul]

/-- Universal profinite adjugate in `B₂(ℤ₆)`: `adj ⟨d3, c, d2⟩ = ⟨d2, -c, d3⟩`. -/
def SixAdicBorelMat.adj (M : SixAdicBorelMat) : SixAdicBorelMat :=
  ⟨M.diag2, SixAdicInt.neg M.cocycle, M.diag3⟩

/-- Right Adjugate Determinant Law in `B₂(ℤ₆)`: `M · adj(M) = det(M) · I`. -/
theorem SixAdicBorelMat.mul_adj_eq_det (M : SixAdicBorelMat) :
    SixAdicBorelMat.mul M M.adj = SixAdicBorelMat.scale M.det SixAdicBorelMat.id := by
  rcases M with ⟨d3, c, d2⟩
  simp only [SixAdicBorelMat.adj, SixAdicBorelMat.mul, SixAdicBorelMat.scale,
             SixAdicBorelMat.id, SixAdicBorelMat.det]
  apply SixAdicBorelMat.ext
  · dsimp only
    exact sixAdicInt_mul_one_32b (SixAdicInt.mul d3 d2) |>.symm
  · dsimp only
    rw [sixAdicInt_mul_neg_32b d3 c, SixAdicInt.mul_comm c d3, SixAdicInt.add_comm (SixAdicInt.neg _) _,
        SixAdicInt.add_right_neg, sixAdicInt_mul_zero_32b]
  · dsimp only
    rw [SixAdicInt.mul_comm d2 d3, sixAdicInt_mul_one_32b (SixAdicInt.mul d3 d2)]

/-- Left Adjugate Determinant Law in `B₂(ℤ₆)`: `adj(M) · M = det(M) · I`. -/
theorem SixAdicBorelMat.adj_mul_eq_det (M : SixAdicBorelMat) :
    SixAdicBorelMat.mul M.adj M = SixAdicBorelMat.scale M.det SixAdicBorelMat.id := by
  rcases M with ⟨d3, c, d2⟩
  simp only [SixAdicBorelMat.adj, SixAdicBorelMat.mul, SixAdicBorelMat.scale,
             SixAdicBorelMat.id, SixAdicBorelMat.det]
  apply SixAdicBorelMat.ext
  · dsimp only
    rw [SixAdicInt.mul_comm d2 d3, sixAdicInt_mul_one_32b (SixAdicInt.mul d3 d2)]
  · dsimp only
    rw [sixAdicInt_neg_mul_32b c d2, SixAdicInt.mul_comm d2 c, SixAdicInt.add_right_neg,
        sixAdicInt_mul_zero_32b]
  · dsimp only
    exact sixAdicInt_mul_one_32b (SixAdicInt.mul d3 d2) |>.symm

/-- Adjugate Anti-Homomorphism in `B₂(ℤ₆)`: `adj(A · B) = adj(B) · adj(A)`. -/
theorem SixAdicBorelMat.adj_antihom (A B : SixAdicBorelMat) :
    (SixAdicBorelMat.mul A B).adj = SixAdicBorelMat.mul B.adj A.adj := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  simp only [SixAdicBorelMat.adj, SixAdicBorelMat.mul]
  apply SixAdicBorelMat.ext
  · exact SixAdicInt.mul_comm a2 b2
  · dsimp only
    rw [sixAdicInt_neg_add_32b, sixAdicInt_mul_neg_32b b2 ac, sixAdicInt_neg_mul_32b bc a3,
        SixAdicInt.mul_comm b2 ac, SixAdicInt.mul_comm bc a3, SixAdicInt.add_comm]
  · exact SixAdicInt.mul_comm a3 b3

/-- Explicit two-sided inverse in `B₂(ℤ₆)` for any unit-determinant matrix: `M⁻¹ = det(M)⁻¹ · adj(M)`. -/
def SixAdicBorelMat.invOfUnitDet (M : SixAdicBorelMat) (detInv : SixAdicInt) : SixAdicBorelMat :=
  SixAdicBorelMat.scale detInv M.adj

/-- Two-Sided Unit-Determinant Inverse Law in `B₂(ℤ₆)ˣ`:
    whenever `det(M) · detInv = 1`, `M · M⁻¹ = I` and `M⁻¹ · M = I`. -/
theorem SixAdicBorelMat.mul_invOfUnitDet (M : SixAdicBorelMat) (detInv : SixAdicInt)
    (hdet : SixAdicInt.mul M.det detInv = SixAdicInt.one) :
    SixAdicBorelMat.mul M (M.invOfUnitDet detInv) = SixAdicBorelMat.id ∧
    SixAdicBorelMat.mul (M.invOfUnitDet detInv) M = SixAdicBorelMat.id := by
  have h1 : SixAdicBorelMat.mul M (SixAdicBorelMat.scale detInv M.adj) =
      SixAdicBorelMat.scale detInv (SixAdicBorelMat.mul M M.adj) := by
    rcases M with ⟨d3, c, d2⟩
    simp only [SixAdicBorelMat.mul, SixAdicBorelMat.scale, SixAdicBorelMat.adj]
    apply SixAdicBorelMat.ext
    · rw [← SixAdicInt.mul_assoc d3 detInv d2, SixAdicInt.mul_comm d3 detInv, SixAdicInt.mul_assoc]
    · dsimp only
      rw [← SixAdicInt.mul_assoc d3 detInv (SixAdicInt.neg c), SixAdicInt.mul_comm d3 detInv,
          SixAdicInt.mul_assoc detInv d3 (SixAdicInt.neg c),
          ← SixAdicInt.mul_assoc c detInv d3, SixAdicInt.mul_comm c detInv,
          SixAdicInt.mul_assoc detInv c d3, ← SixAdicInt.mul_add]
    · rw [← SixAdicInt.mul_assoc d2 detInv d3, SixAdicInt.mul_comm d2 detInv, SixAdicInt.mul_assoc]
  have h2 : SixAdicBorelMat.mul (SixAdicBorelMat.scale detInv M.adj) M =
      SixAdicBorelMat.scale detInv (SixAdicBorelMat.mul M.adj M) := by
    rcases M with ⟨d3, c, d2⟩
    simp only [SixAdicBorelMat.mul, SixAdicBorelMat.scale, SixAdicBorelMat.adj]
    apply SixAdicBorelMat.ext
    · exact SixAdicInt.mul_assoc detInv d2 d3
    · dsimp only
      rw [SixAdicInt.mul_assoc detInv d2 c, SixAdicInt.mul_assoc detInv (SixAdicInt.neg c) d2,
          ← SixAdicInt.mul_add]
    · exact SixAdicInt.mul_assoc detInv d3 d2
  have hsc : SixAdicBorelMat.scale detInv (SixAdicBorelMat.scale M.det SixAdicBorelMat.id) =
      SixAdicBorelMat.id := by
    simp only [SixAdicBorelMat.scale, SixAdicBorelMat.id]
    apply SixAdicBorelMat.ext
    · rw [← SixAdicInt.mul_assoc, SixAdicInt.mul_comm detInv M.det, hdet, SixAdicInt.one_mul]
    · rw [sixAdicInt_mul_zero_32b, sixAdicInt_mul_zero_32b]
    · rw [← SixAdicInt.mul_assoc, SixAdicInt.mul_comm detInv M.det, hdet, SixAdicInt.one_mul]
  constructor
  · change SixAdicBorelMat.mul M (SixAdicBorelMat.scale detInv M.adj) = SixAdicBorelMat.id
    rw [h1, M.mul_adj_eq_det, hsc]
  · change SixAdicBorelMat.mul (SixAdicBorelMat.scale detInv M.adj) M = SixAdicBorelMat.id
    rw [h2, M.adj_mul_eq_det, hsc]

/-- Explicit Eigenbasis Matrix `P(M) = ⟨1, cocycle, gap⟩ ∈ B₂(ℤ₆)` generalizing the integral
    eigenbasis `[[1, cocycle], [0, 2^p - 3^o]]` from `GL₂(ℤ)` to `B₂(ℤ₆)`. -/
def SixAdicBorelMat.eigenbasis (M : SixAdicBorelMat) : SixAdicBorelMat :=
  ⟨SixAdicInt.one, M.cocycle, M.gap⟩

/-- Explicit Eigenbasis Inverse Matrix `P(M)⁻¹ = ⟨1, -cocycle · gap⁻¹, gap⁻¹⟩ ∈ B₂(ℤ₆)`. -/
def SixAdicBorelMat.eigenbasisInv (M : SixAdicBorelMat) (gInv : SixAdicInt) : SixAdicBorelMat :=
  ⟨SixAdicInt.one, SixAdicInt.neg (SixAdicInt.mul M.cocycle gInv), gInv⟩

/-- Exact Two-Sided Eigenbasis Invertibility in `B₂(ℤ₆)ˣ`:
    whenever `M.gap · gInv = 1`, `P · P⁻¹ = I` and `P⁻¹ · P = I`. -/
theorem SixAdicBorelMat.eigenbasis_mul_inv (M : SixAdicBorelMat) (gInv : SixAdicInt)
    (hinv : SixAdicInt.mul M.gap gInv = SixAdicInt.one) :
    SixAdicBorelMat.mul M.eigenbasis (M.eigenbasisInv gInv) = SixAdicBorelMat.id ∧
    SixAdicBorelMat.mul (M.eigenbasisInv gInv) M.eigenbasis = SixAdicBorelMat.id := by
  have hinv' : SixAdicInt.mul gInv M.gap = SixAdicInt.one := by
    rw [SixAdicInt.mul_comm]
    exact hinv
  rcases M with ⟨d3, c, d2⟩
  simp only [SixAdicBorelMat.eigenbasis, SixAdicBorelMat.eigenbasisInv, SixAdicBorelMat.mul,
             SixAdicBorelMat.id]
  constructor
  · apply SixAdicBorelMat.ext
    · exact SixAdicInt.one_mul SixAdicInt.one
    · dsimp only
      rw [SixAdicInt.one_mul (SixAdicInt.neg _), SixAdicInt.add_comm (SixAdicInt.neg _) _,
          SixAdicInt.add_right_neg]
    · exact hinv
  · apply SixAdicBorelMat.ext
    · exact SixAdicInt.one_mul SixAdicInt.one
    · dsimp only
      change SixAdicInt.add (SixAdicInt.mul SixAdicInt.one c)
          (SixAdicInt.mul (SixAdicInt.neg (SixAdicInt.mul c gInv))
            (SixAdicBorelMat.mk d3 c d2).gap) = SixAdicInt.zero
      rw [SixAdicInt.one_mul c, sixAdicInt_neg_mul_32b, SixAdicInt.mul_assoc, hinv',
          sixAdicInt_mul_one_32b c, SixAdicInt.add_right_neg]
    · exact hinv'

private theorem sixAdicBorelMat_mul_eigenbasis_eq_32b (M : SixAdicBorelMat) :
    SixAdicBorelMat.mul M M.eigenbasis =
      SixAdicBorelMat.mul M.eigenbasis (SixAdicBorelMat.diag M.diag3 M.diag2) := by
  rcases M with ⟨d3, c, d2⟩
  simp only [SixAdicBorelMat.eigenbasis, SixAdicBorelMat.diag, SixAdicBorelMat.mul,
             SixAdicBorelMat.gap]
  apply SixAdicBorelMat.ext
  · dsimp only
    rw [sixAdicInt_mul_one_32b d3, SixAdicInt.one_mul d3]
  · dsimp only
    rw [sixAdicInt_mul_zero_32b SixAdicInt.one, sixAdicInt_zero_add_32b,
        sixAdicInt_mul_sub_32b c d2 d3, SixAdicInt.mul_comm d3 c,
        SixAdicInt.add_comm (SixAdicInt.mul c d3) _, sixAdicInt_sub_add_cancel_32b]
  · exact SixAdicInt.mul_comm d2 (SixAdicInt.sub d2 d3)

/-- True Unscaled `B₂(ℤ₆)ˣ` Eigenbasis Diagonalization:
    whenever `M.gap · gInv = 1`, `P(M) ∈ B₂(ℤ₆)ˣ` conjugates `M` cleanly onto `diag(diag3, diag2)`:
    `P⁻¹ · M · P = diag(diag3, diag2)` and `M = P · diag(diag3, diag2) · P⁻¹`. -/
theorem SixAdicBorelMat.eigenbasis_conj_diag (M : SixAdicBorelMat) (gInv : SixAdicInt)
    (hinv : SixAdicInt.mul M.gap gInv = SixAdicInt.one) :
    SixAdicBorelMat.mul (SixAdicBorelMat.mul (M.eigenbasisInv gInv) M) M.eigenbasis =
      SixAdicBorelMat.diag M.diag3 M.diag2 ∧
    M = SixAdicBorelMat.mul
      (SixAdicBorelMat.mul M.eigenbasis (SixAdicBorelMat.diag M.diag3 M.diag2))
      (M.eigenbasisInv gInv) := by
  obtain ⟨hPPi, hPiP⟩ := M.eigenbasis_mul_inv gInv hinv
  have hcomm := sixAdicBorelMat_mul_eigenbasis_eq_32b M
  constructor
  · calc
      SixAdicBorelMat.mul (SixAdicBorelMat.mul (M.eigenbasisInv gInv) M) M.eigenbasis
          = SixAdicBorelMat.mul (M.eigenbasisInv gInv) (SixAdicBorelMat.mul M M.eigenbasis) :=
              sixAdicBorelMat_mul_assoc_32b _ _ _
      _ = SixAdicBorelMat.mul (M.eigenbasisInv gInv)
            (SixAdicBorelMat.mul M.eigenbasis (SixAdicBorelMat.diag M.diag3 M.diag2)) := by
              rw [hcomm]
      _ = SixAdicBorelMat.mul (SixAdicBorelMat.mul (M.eigenbasisInv gInv) M.eigenbasis)
            (SixAdicBorelMat.diag M.diag3 M.diag2) := (sixAdicBorelMat_mul_assoc_32b _ _ _).symm
      _ = SixAdicBorelMat.mul SixAdicBorelMat.id (SixAdicBorelMat.diag M.diag3 M.diag2) := by
            rw [hPiP]
      _ = SixAdicBorelMat.diag M.diag3 M.diag2 := sixAdicBorelMat_id_mul_32b _
  · calc
      M = SixAdicBorelMat.mul M SixAdicBorelMat.id := (sixAdicBorelMat_mul_id_32b M).symm
      _ = SixAdicBorelMat.mul M (SixAdicBorelMat.mul M.eigenbasis (M.eigenbasisInv gInv)) := by
            rw [hPPi]
      _ = SixAdicBorelMat.mul (SixAdicBorelMat.mul M M.eigenbasis) (M.eigenbasisInv gInv) :=
            (sixAdicBorelMat_mul_assoc_32b _ _ _).symm
      _ = SixAdicBorelMat.mul
            (SixAdicBorelMat.mul M.eigenbasis (SixAdicBorelMat.diag M.diag3 M.diag2))
            (M.eigenbasisInv gInv) := by rw [hcomm]

/-- Eigenbasis Conjugation Power Law in `B₂(ℤ₆)ˣ`:
    `M^r = P · diag(diag3^r, diag2^r) · P⁻¹` for EVERY `r : ℕ`. -/
theorem SixAdicBorelMat.pow_eq_eigenbasis_conj_diag_pow (M : SixAdicBorelMat) (gInv : SixAdicInt)
    (hinv : SixAdicInt.mul M.gap gInv = SixAdicInt.one) (r : Nat) :
    SixAdicBorelMat.pow M r =
      SixAdicBorelMat.mul
        (SixAdicBorelMat.mul M.eigenbasis
          (SixAdicBorelMat.diag (SixAdicInt.pow M.diag3 r) (SixAdicInt.pow M.diag2 r)))
        (M.eigenbasisInv gInv) := by
  obtain ⟨hPPi, hPiP⟩ := M.eigenbasis_mul_inv gInv hinv
  have hdiag :
      ∀ s, SixAdicBorelMat.pow M s =
        SixAdicBorelMat.mul
          (SixAdicBorelMat.mul M.eigenbasis
            (SixAdicBorelMat.pow (SixAdicBorelMat.diag M.diag3 M.diag2) s))
          (M.eigenbasisInv gInv) := by
    intro s
    induction s with
    | zero =>
      simp only [SixAdicBorelMat.pow]
      rw [sixAdicBorelMat_mul_id_32b, hPPi]
    | succ s ih =>
      have hm_eq := (M.eigenbasis_conj_diag gInv hinv).2
      have hL1 :
          SixAdicBorelMat.mul
            (SixAdicBorelMat.mul (SixAdicBorelMat.mul M.eigenbasis (SixAdicBorelMat.diag M.diag3 M.diag2))
              (M.eigenbasisInv gInv))
            (SixAdicBorelMat.mul (SixAdicBorelMat.mul M.eigenbasis
              (SixAdicBorelMat.pow (SixAdicBorelMat.diag M.diag3 M.diag2) s)) (M.eigenbasisInv gInv)) =
          SixAdicBorelMat.mul
            (SixAdicBorelMat.mul M.eigenbasis (SixAdicBorelMat.pow (SixAdicBorelMat.diag M.diag3 M.diag2) (s + 1)))
            (M.eigenbasisInv gInv) := by
        calc
          SixAdicBorelMat.mul
              (SixAdicBorelMat.mul (SixAdicBorelMat.mul M.eigenbasis (SixAdicBorelMat.diag M.diag3 M.diag2))
                (M.eigenbasisInv gInv))
              (SixAdicBorelMat.mul (SixAdicBorelMat.mul M.eigenbasis
                (SixAdicBorelMat.pow (SixAdicBorelMat.diag M.diag3 M.diag2) s)) (M.eigenbasisInv gInv))
              = SixAdicBorelMat.mul
                  (SixAdicBorelMat.mul M.eigenbasis (SixAdicBorelMat.diag M.diag3 M.diag2))
                  (SixAdicBorelMat.mul (M.eigenbasisInv gInv)
                    (SixAdicBorelMat.mul (SixAdicBorelMat.mul M.eigenbasis
                      (SixAdicBorelMat.pow (SixAdicBorelMat.diag M.diag3 M.diag2) s))
                      (M.eigenbasisInv gInv))) := sixAdicBorelMat_mul_assoc_32b _ _ _
          _ = SixAdicBorelMat.mul
                (SixAdicBorelMat.mul M.eigenbasis (SixAdicBorelMat.diag M.diag3 M.diag2))
                (SixAdicBorelMat.mul
                  (SixAdicBorelMat.mul (M.eigenbasisInv gInv) M.eigenbasis)
                  (SixAdicBorelMat.mul (SixAdicBorelMat.pow (SixAdicBorelMat.diag M.diag3 M.diag2) s)
                    (M.eigenbasisInv gInv))) := by
                  rw [sixAdicBorelMat_mul_assoc_32b M.eigenbasis _ (M.eigenbasisInv gInv),
                      ← sixAdicBorelMat_mul_assoc_32b (M.eigenbasisInv gInv) M.eigenbasis _]
          _ = SixAdicBorelMat.mul
                (SixAdicBorelMat.mul M.eigenbasis (SixAdicBorelMat.diag M.diag3 M.diag2))
                (SixAdicBorelMat.mul (SixAdicBorelMat.pow (SixAdicBorelMat.diag M.diag3 M.diag2) s)
                  (M.eigenbasisInv gInv)) := by
                  rw [hPiP, sixAdicBorelMat_id_mul_32b]
          _ = SixAdicBorelMat.mul
                (SixAdicBorelMat.mul M.eigenbasis
                  (SixAdicBorelMat.mul (SixAdicBorelMat.diag M.diag3 M.diag2)
                    (SixAdicBorelMat.pow (SixAdicBorelMat.diag M.diag3 M.diag2) s)))
                (M.eigenbasisInv gInv) := by
                  rw [← sixAdicBorelMat_mul_assoc_32b M.eigenbasis (SixAdicBorelMat.diag M.diag3 M.diag2),
                      ← sixAdicBorelMat_mul_assoc_32b (SixAdicBorelMat.mul M.eigenbasis _) _ (M.eigenbasisInv gInv),
                      sixAdicBorelMat_mul_assoc_32b M.eigenbasis]
          _ = SixAdicBorelMat.mul
                (SixAdicBorelMat.mul M.eigenbasis
                  (SixAdicBorelMat.pow (SixAdicBorelMat.diag M.diag3 M.diag2) (s + 1)))
                (M.eigenbasisInv gInv) := rfl
      have hsub :
          SixAdicBorelMat.mul M (SixAdicBorelMat.pow M s) =
            SixAdicBorelMat.mul
              (SixAdicBorelMat.mul (SixAdicBorelMat.mul M.eigenbasis (SixAdicBorelMat.diag M.diag3 M.diag2))
                (M.eigenbasisInv gInv))
              (SixAdicBorelMat.mul (SixAdicBorelMat.mul M.eigenbasis
                (SixAdicBorelMat.pow (SixAdicBorelMat.diag M.diag3 M.diag2) s)) (M.eigenbasisInv gInv)) := by
        rw [← ih]
        exact congrArg (fun X => SixAdicBorelMat.mul X (SixAdicBorelMat.pow M s)) hm_eq
      calc
        SixAdicBorelMat.pow M (s + 1)
            = SixAdicBorelMat.mul M (SixAdicBorelMat.pow M s) := rfl
        _ = SixAdicBorelMat.mul
              (SixAdicBorelMat.mul (SixAdicBorelMat.mul M.eigenbasis (SixAdicBorelMat.diag M.diag3 M.diag2))
                (M.eigenbasisInv gInv))
              (SixAdicBorelMat.mul (SixAdicBorelMat.mul M.eigenbasis
                (SixAdicBorelMat.pow (SixAdicBorelMat.diag M.diag3 M.diag2) s)) (M.eigenbasisInv gInv)) := hsub
        _ = SixAdicBorelMat.mul
              (SixAdicBorelMat.mul M.eigenbasis
                (SixAdicBorelMat.pow (SixAdicBorelMat.diag M.diag3 M.diag2) (s + 1)))
              (M.eigenbasisInv gInv) := hL1
  rw [hdiag r, SixAdicBorelMat.diag_pow]

/-- Master `B₂(ℤ₆)ˣ` Eigenbasis Diagonalization Theorem for Every Shrinking Collatz Word:
    whereas `det P = 2^e - 3^o ≥ 5` obstructs eigenbasis similarity in `GL₂(ℤ)`, over `ℤ₆`
    every shrinking word admits an explicit invertible `P ∈ B₂(ℤ₆)ˣ` satisfying
    `P⁻¹ · M · P = diag(3^o, 2^e)` and `M^r = P · diag((3^o)^r, (2^e)^r) · P⁻¹`! -/
theorem sixAdic_shrinking_word_eigenbasis_diagonalizable (w : List Bool)
    (he : 1 ≤ wordEvenCount w) (ho : 1 ≤ wordOddCount w)
    (hshrink : 3 ^ wordOddCount w < 2 ^ wordEvenCount w) :
    let B := wordToBorel w
    let M : SixAdicBorelMat := SixAdicBorelMat.ofBorel B
    let gInv := shrinkingGapInv (wordEvenCount w) (wordOddCount w) he ho hshrink
    SixAdicBorelMat.mul M.eigenbasis (M.eigenbasisInv gInv) = SixAdicBorelMat.id ∧
    SixAdicBorelMat.mul (SixAdicBorelMat.mul (M.eigenbasisInv gInv) M) M.eigenbasis =
      SixAdicBorelMat.diag (SixAdicInt.ofNat (3 ^ wordOddCount w))
        (SixAdicInt.ofNat (2 ^ wordEvenCount w)) ∧
    (∀ r : Nat,
      SixAdicBorelMat.pow M r =
        SixAdicBorelMat.mul
          (SixAdicBorelMat.mul M.eigenbasis
            (SixAdicBorelMat.diag (SixAdicInt.ofNat ((3 ^ wordOddCount w) ^ r))
              (SixAdicInt.ofNat ((2 ^ wordEvenCount w) ^ r))))
          (M.eigenbasisInv gInv)) := by
  intro B M gInv
  have hM_diag :
      M.diag3 = SixAdicInt.ofNat (3 ^ wordOddCount w) ∧
      M.diag2 = SixAdicInt.ofNat (2 ^ wordEvenCount w) := by
    simp [M, B, wordToBorel_eq_invariants, SixAdicBorelMat.ofBorel]
  have hgap :
      M.gap =
        SixAdicInt.sub (SixAdicInt.ofNat (2 ^ wordEvenCount w))
          (SixAdicInt.ofNat (3 ^ wordOddCount w)) := by
    simp only [SixAdicBorelMat.gap, hM_diag.1, hM_diag.2]
  have hinv : SixAdicInt.mul M.gap gInv = SixAdicInt.one := by
    rw [hgap]
    exact shrinkingGap_mul_inv (wordEvenCount w) (wordOddCount w) he ho hshrink
  obtain ⟨hPPi, _⟩ := M.eigenbasis_mul_inv gInv hinv
  obtain ⟨hconj, _⟩ := M.eigenbasis_conj_diag gInv hinv
  rw [hM_diag.1, hM_diag.2] at hconj
  refine ⟨hPPi, hconj, ?_⟩
  intro r
  have hpows := M.pow_eq_eigenbasis_conj_diag_pow gInv hinv r
  rw [hpows, hM_diag.1, hM_diag.2, ← SixAdicInt.ofNat_pow, ← SixAdicInt.ofNat_pow]

end CollatzLean
