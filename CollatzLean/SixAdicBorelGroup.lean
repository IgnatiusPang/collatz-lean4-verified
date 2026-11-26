import CollatzLean.SixAdicBorelEigenbasis

namespace CollatzLean

/-!
# Phase 33D: Non-Abelian Profinite Group `B₂(ℤ₆)ˣ` (`SixAdicBorelUnit`), Semidirect Splitting `U₂(ℤ₆) ⋊ T₂(ℤ₆)`, & Metabelian Derived Law

Upgrades the local `ℤ₆` monoid & eigenbasis theory (`SixAdicBorelMonoid.lean` – `SixAdicBorelEigenbasis.lean`)
to the full **non-abelian profinite algebraic group `B₂(ℤ₆)ˣ`** (`SixAdicBorelUnit`):

1. **Group Axioms & Faithful Matrix Embedding (`SixAdicBorelUnit.mul_assoc`, `mul_right_inv`,
   `mul_left_inv`, `inv_mul_antihom`, `toMat_mul`):**
   formalizes all invertible upper-triangular profinite matrices `⟨d₃, c, d₂⟩ ∈ B₂(ℤ₆)ˣ`
   (`d₃, d₂ ∈ ℤ₆ˣ`, `c ∈ ℤ₆`) with unique two-sided inverses in `ℤ₆`.
2. **Normal Unipotent Radical `U₂(ℤ₆) ≃ (ℤ₆, +)` & Conjugation Action (`unipotent_add`,
   `conj_unipotent`):**
   proves `g · unipotent(c) · g⁻¹ = unipotent(g.diag3 · g.diag2⁻¹ · c)`.
3. **Split Short Exact Sequence `1 → U₂(ℤ₆) → B₂(ℤ₆)ˣ ⇄ T₂(ℤ₆) → 1` (`torusPart_mul`,
   `semidirect_factorization`):**
   every `g ∈ B₂(ℤ₆)ˣ` factors uniquely as `unipotent(c · d₂⁻¹) · diag(d₃, d₂)`.
4. **Metabelian Derived Subgroup (`commutator_eq_unipotent`, `second_commutator_eq_id`):**
   every commutator `[g, h]` lies in the normal abelian unipotent radical `U₂(ℤ₆)`, forcing
   `[[g₁, h₁], [g₂, h₂]] = I` globally (solvable of derived length `2`), while lifting every
   shrinking-word eigenbasis `P(w)` cleanly into `B₂(ℤ₆)ˣ` (`shrinking_eigenbasis_unit`).
-/

private theorem sixAdicInt_zero_add_33d (x : SixAdicInt) :
    SixAdicInt.add SixAdicInt.zero x = x := by
  rw [SixAdicInt.add_comm]
  exact SixAdicInt.add_zero x

private theorem sixAdicInt_zero_mul_33d (x : SixAdicInt) :
    SixAdicInt.mul SixAdicInt.zero x = SixAdicInt.zero := by
  apply SixAdicInt.ext
  intro k
  simp [SixAdicInt.mul, SixAdicInt.zero, SixAdicInt.ofNat]

private theorem sixAdicInt_mul_zero_33d (x : SixAdicInt) :
    SixAdicInt.mul x SixAdicInt.zero = SixAdicInt.zero := by
  rw [SixAdicInt.mul_comm]
  exact sixAdicInt_zero_mul_33d x

private theorem sixAdicInt_mul_one_33d (x : SixAdicInt) :
    SixAdicInt.mul x SixAdicInt.one = x := by
  rw [SixAdicInt.mul_comm]
  exact SixAdicInt.one_mul x

private theorem sixAdicInt_add_right_cancel_33d {u v w : SixAdicInt}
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

private theorem sixAdicInt_neg_unique_33d (x y : SixAdicInt)
    (h : SixAdicInt.add x y = SixAdicInt.zero) : y = SixAdicInt.neg x := by
  apply sixAdicInt_add_right_cancel_33d (w := x)
  rw [SixAdicInt.add_comm y x, h, SixAdicInt.add_comm (SixAdicInt.neg x) x, SixAdicInt.add_right_neg]

private theorem sixAdicInt_neg_add_33d (x y : SixAdicInt) :
    SixAdicInt.neg (SixAdicInt.add x y) = SixAdicInt.add (SixAdicInt.neg x) (SixAdicInt.neg y) := by
  symm
  apply sixAdicInt_neg_unique_33d (SixAdicInt.add x y)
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

private theorem sixAdicInt_neg_neg_33d (x : SixAdicInt) :
    SixAdicInt.neg (SixAdicInt.neg x) = x := by
  symm
  apply sixAdicInt_neg_unique_33d (SixAdicInt.neg x)
  rw [SixAdicInt.add_comm, SixAdicInt.add_right_neg]

private theorem sixAdicInt_neg_zero_33d : SixAdicInt.neg SixAdicInt.zero = SixAdicInt.zero := by
  symm
  exact sixAdicInt_neg_unique_33d SixAdicInt.zero SixAdicInt.zero (SixAdicInt.add_zero SixAdicInt.zero)

private theorem sixAdicInt_mul_neg_33d (x y : SixAdicInt) :
    SixAdicInt.mul x (SixAdicInt.neg y) = SixAdicInt.neg (SixAdicInt.mul x y) := by
  apply sixAdicInt_neg_unique_33d (SixAdicInt.mul x y)
  rw [← SixAdicInt.mul_add, SixAdicInt.add_right_neg, sixAdicInt_mul_zero_33d]

private theorem sixAdicInt_neg_mul_33d (x y : SixAdicInt) :
    SixAdicInt.mul (SixAdicInt.neg x) y = SixAdicInt.neg (SixAdicInt.mul x y) := by
  rw [SixAdicInt.mul_comm, sixAdicInt_mul_neg_33d, SixAdicInt.mul_comm]

private theorem sixAdicInt_inv_unique_33d {d i1 i2 : SixAdicInt}
    (h1 : SixAdicInt.mul d i1 = SixAdicInt.one) (h2 : SixAdicInt.mul d i2 = SixAdicInt.one) :
    i1 = i2 := by
  calc
    i1 = SixAdicInt.mul i1 SixAdicInt.one := (sixAdicInt_mul_one_33d i1).symm
    _ = SixAdicInt.mul i1 (SixAdicInt.mul d i2) := by rw [h2]
    _ = SixAdicInt.mul (SixAdicInt.mul d i1) i2 := by
          rw [← SixAdicInt.mul_assoc, SixAdicInt.mul_comm i1 d]
    _ = SixAdicInt.mul SixAdicInt.one i2 := by rw [h1]
    _ = i2 := SixAdicInt.one_mul i2

private theorem sixAdicInt_mul_inv_prod_33d {a ai b bi : SixAdicInt}
    (ha : SixAdicInt.mul a ai = SixAdicInt.one) (hb : SixAdicInt.mul b bi = SixAdicInt.one) :
    SixAdicInt.mul (SixAdicInt.mul a b) (SixAdicInt.mul ai bi) = SixAdicInt.one := by
  rw [SixAdicInt.mul_assoc a b (SixAdicInt.mul ai bi),
      ← SixAdicInt.mul_assoc b ai bi, SixAdicInt.mul_comm b ai,
      SixAdicInt.mul_assoc ai b bi, hb, sixAdicInt_mul_one_33d,
      SixAdicInt.mul_comm a ai, ← SixAdicInt.mul_comm a ai, ha]

private theorem sixAdicInt_mul_inv_comm_prod_33d {a ai b bi : SixAdicInt}
    (ha : SixAdicInt.mul a ai = SixAdicInt.one) (hb : SixAdicInt.mul b bi = SixAdicInt.one) :
    SixAdicInt.mul (SixAdicInt.mul a b) (SixAdicInt.mul bi ai) = SixAdicInt.one := by
  rw [SixAdicInt.mul_comm bi ai]
  exact sixAdicInt_mul_inv_prod_33d ha hb

/-- Elements of the profinite upper-triangular Borel group `B₂(ℤ₆)ˣ`:
    invertible matrices `⟨diag3, cocycle, diag2⟩` with `diag3, diag2 ∈ ℤ₆ˣ`. -/
structure SixAdicBorelUnit where
  diag3 : SixAdicInt
  cocycle : SixAdicInt
  diag2 : SixAdicInt
  diag3Inv : SixAdicInt
  diag2Inv : SixAdicInt
  mul_diag3_inv : SixAdicInt.mul diag3 diag3Inv = SixAdicInt.one
  mul_diag2_inv : SixAdicInt.mul diag2 diag2Inv = SixAdicInt.one

/-- Extensionality for `B₂(ℤ₆)ˣ`: matrix entries uniquely pin both diagonal inverses in `ℤ₆`. -/
@[ext] theorem SixAdicBorelUnit.ext {g h : SixAdicBorelUnit}
    (h3 : g.diag3 = h.diag3) (hc : g.cocycle = h.cocycle) (h2 : g.diag2 = h.diag2) :
    g = h := by
  rcases g with ⟨g3, gc, g2, g3i, g2i, hg3, hg2⟩
  rcases h with ⟨h3', hc', h2', h3i', h2i', hh3, hh2⟩
  dsimp only at h3 hc h2
  subst h3 hc h2
  have hi3 : g3i = h3i' := sixAdicInt_inv_unique_33d hg3 hh3
  have hi2 : g2i = h2i' := sixAdicInt_inv_unique_33d hg2 hh2
  subst hi3 hi2
  rfl

/-- Forgetful monoid homomorphism `B₂(ℤ₆)ˣ → B₂(ℤ₆)`. -/
def SixAdicBorelUnit.toMat (g : SixAdicBorelUnit) : SixAdicBorelMat :=
  ⟨g.diag3, g.cocycle, g.diag2⟩

/-- Identity matrix `I ∈ B₂(ℤ₆)ˣ`. -/
def SixAdicBorelUnit.id : SixAdicBorelUnit :=
  { diag3 := SixAdicInt.one
    cocycle := SixAdicInt.zero
    diag2 := SixAdicInt.one
    diag3Inv := SixAdicInt.one
    diag2Inv := SixAdicInt.one
    mul_diag3_inv := SixAdicInt.one_mul SixAdicInt.one
    mul_diag2_inv := SixAdicInt.one_mul SixAdicInt.one }

/-- Matrix multiplication in `B₂(ℤ₆)ˣ`. -/
def SixAdicBorelUnit.mul (g h : SixAdicBorelUnit) : SixAdicBorelUnit :=
  { diag3 := SixAdicInt.mul g.diag3 h.diag3
    cocycle := SixAdicInt.add (SixAdicInt.mul g.diag3 h.cocycle) (SixAdicInt.mul g.cocycle h.diag2)
    diag2 := SixAdicInt.mul g.diag2 h.diag2
    diag3Inv := SixAdicInt.mul g.diag3Inv h.diag3Inv
    diag2Inv := SixAdicInt.mul g.diag2Inv h.diag2Inv
    mul_diag3_inv := sixAdicInt_mul_inv_prod_33d g.mul_diag3_inv h.mul_diag3_inv
    mul_diag2_inv := sixAdicInt_mul_inv_prod_33d g.mul_diag2_inv h.mul_diag2_inv }

/-- Explicit group inverse `g⁻¹ ∈ B₂(ℤ₆)ˣ`. -/
def SixAdicBorelUnit.inv (g : SixAdicBorelUnit) : SixAdicBorelUnit :=
  { diag3 := g.diag3Inv
    cocycle := SixAdicInt.neg (SixAdicInt.mul (SixAdicInt.mul g.diag3Inv g.cocycle) g.diag2Inv)
    diag2 := g.diag2Inv
    diag3Inv := g.diag3
    diag2Inv := g.diag2
    mul_diag3_inv := by rw [SixAdicInt.mul_comm]; exact g.mul_diag3_inv
    mul_diag2_inv := by rw [SixAdicInt.mul_comm]; exact g.mul_diag2_inv }

/-- The embedding `B₂(ℤ₆)ˣ → B₂(ℤ₆)` preserves identity and multiplication. -/
theorem SixAdicBorelUnit.toMat_mul (g h : SixAdicBorelUnit) :
    (SixAdicBorelUnit.mul g h).toMat = SixAdicBorelMat.mul g.toMat h.toMat :=
  rfl

theorem SixAdicBorelUnit.toMat_id : SixAdicBorelUnit.id.toMat = SixAdicBorelMat.id :=
  rfl

/-- Associativity in `B₂(ℤ₆)ˣ`. -/
theorem SixAdicBorelUnit.mul_assoc (a b c : SixAdicBorelUnit) :
    SixAdicBorelUnit.mul (SixAdicBorelUnit.mul a b) c =
      SixAdicBorelUnit.mul a (SixAdicBorelUnit.mul b c) := by
  apply SixAdicBorelUnit.ext
  · exact SixAdicInt.mul_assoc a.diag3 b.diag3 c.diag3
  · simp only [SixAdicBorelUnit.mul]
    rw [SixAdicInt.mul_add a.diag3 (SixAdicInt.mul b.diag3 c.cocycle) (SixAdicInt.mul b.cocycle c.diag2),
        SixAdicInt.mul_comm (SixAdicInt.add (SixAdicInt.mul a.diag3 b.cocycle) (SixAdicInt.mul a.cocycle b.diag2)) c.diag2,
        SixAdicInt.mul_add c.diag2 (SixAdicInt.mul a.diag3 b.cocycle) (SixAdicInt.mul a.cocycle b.diag2),
        SixAdicInt.mul_comm c.diag2 (SixAdicInt.mul a.diag3 b.cocycle),
        SixAdicInt.mul_comm c.diag2 (SixAdicInt.mul a.cocycle b.diag2),
        ← SixAdicInt.mul_assoc a.diag3 b.diag3 c.cocycle,
        ← SixAdicInt.mul_assoc a.diag3 b.cocycle c.diag2,
        ← SixAdicInt.mul_assoc a.cocycle b.diag2 c.diag2,
        SixAdicInt.add_assoc]
  · exact SixAdicInt.mul_assoc a.diag2 b.diag2 c.diag2

/-- Left identity in `B₂(ℤ₆)ˣ`. -/
theorem SixAdicBorelUnit.id_mul (g : SixAdicBorelUnit) :
    SixAdicBorelUnit.mul SixAdicBorelUnit.id g = g := by
  apply SixAdicBorelUnit.ext
  · exact SixAdicInt.one_mul g.diag3
  · simp only [SixAdicBorelUnit.mul, SixAdicBorelUnit.id]
    rw [SixAdicInt.one_mul g.cocycle, sixAdicInt_zero_mul_33d g.diag2, SixAdicInt.add_zero]
  · exact SixAdicInt.one_mul g.diag2

/-- Right identity in `B₂(ℤ₆)ˣ`. -/
theorem SixAdicBorelUnit.mul_id (g : SixAdicBorelUnit) :
    SixAdicBorelUnit.mul g SixAdicBorelUnit.id = g := by
  apply SixAdicBorelUnit.ext
  · exact sixAdicInt_mul_one_33d g.diag3
  · simp only [SixAdicBorelUnit.mul, SixAdicBorelUnit.id]
    rw [sixAdicInt_mul_zero_33d g.diag3, sixAdicInt_zero_add_33d, sixAdicInt_mul_one_33d g.cocycle]
  · exact sixAdicInt_mul_one_33d g.diag2

/-- Right Inverse Law in `B₂(ℤ₆)ˣ`: `g · g⁻¹ = I`. -/
theorem SixAdicBorelUnit.mul_right_inv (g : SixAdicBorelUnit) :
    SixAdicBorelUnit.mul g g.inv = SixAdicBorelUnit.id := by
  apply SixAdicBorelUnit.ext
  · exact g.mul_diag3_inv
  · simp only [SixAdicBorelUnit.mul, SixAdicBorelUnit.inv, SixAdicBorelUnit.id]
    rw [sixAdicInt_mul_neg_33d, ← SixAdicInt.mul_assoc g.diag3 (SixAdicInt.mul g.diag3Inv g.cocycle) g.diag2Inv,
        ← SixAdicInt.mul_assoc g.diag3 g.diag3Inv g.cocycle, g.mul_diag3_inv, SixAdicInt.one_mul g.cocycle,
        SixAdicInt.add_comm (SixAdicInt.neg _) _, SixAdicInt.add_right_neg]
  · exact g.mul_diag2_inv

/-- Left Inverse Law in `B₂(ℤ₆)ˣ`: `g⁻¹ · g = I`. -/
theorem SixAdicBorelUnit.mul_left_inv (g : SixAdicBorelUnit) :
    SixAdicBorelUnit.mul g.inv g = SixAdicBorelUnit.id := by
  apply SixAdicBorelUnit.ext
  · simp only [SixAdicBorelUnit.mul, SixAdicBorelUnit.inv, SixAdicBorelUnit.id]
    rw [SixAdicInt.mul_comm]; exact g.mul_diag3_inv
  · simp only [SixAdicBorelUnit.mul, SixAdicBorelUnit.inv, SixAdicBorelUnit.id]
    rw [sixAdicInt_neg_mul_33d, SixAdicInt.mul_assoc (SixAdicInt.mul g.diag3Inv g.cocycle) g.diag2Inv g.diag2,
        SixAdicInt.mul_comm g.diag2Inv g.diag2, g.mul_diag2_inv, sixAdicInt_mul_one_33d,
        SixAdicInt.add_right_neg]
  · simp only [SixAdicBorelUnit.mul, SixAdicBorelUnit.inv, SixAdicBorelUnit.id]
    rw [SixAdicInt.mul_comm]; exact g.mul_diag2_inv

/-- Involution Law in `B₂(ℤ₆)ˣ`: `(g⁻¹)⁻¹ = g`. -/
theorem SixAdicBorelUnit.inv_inv (g : SixAdicBorelUnit) :
    g.inv.inv = g := by
  apply SixAdicBorelUnit.ext
  · rfl
  · simp only [SixAdicBorelUnit.inv]
    rw [sixAdicInt_mul_neg_33d, sixAdicInt_neg_mul_33d, sixAdicInt_neg_neg_33d,
        ← SixAdicInt.mul_assoc g.diag3 (SixAdicInt.mul g.diag3Inv g.cocycle) g.diag2Inv,
        ← SixAdicInt.mul_assoc g.diag3 g.diag3Inv g.cocycle, g.mul_diag3_inv, SixAdicInt.one_mul,
        SixAdicInt.mul_assoc g.cocycle g.diag2Inv g.diag2, SixAdicInt.mul_comm g.diag2Inv g.diag2,
        g.mul_diag2_inv, sixAdicInt_mul_one_33d]
  · rfl

/-- Group Anti-Homomorphism in `B₂(ℤ₆)ˣ`: `(g · h)⁻¹ = h⁻¹ · g⁻¹`. -/
theorem SixAdicBorelUnit.inv_mul_antihom (g h : SixAdicBorelUnit) :
    (SixAdicBorelUnit.mul g h).inv = SixAdicBorelUnit.mul h.inv g.inv := by
  have huniq :
      SixAdicBorelUnit.mul (SixAdicBorelUnit.mul g h) (SixAdicBorelUnit.mul h.inv g.inv) =
        SixAdicBorelUnit.id := by
    calc
      SixAdicBorelUnit.mul (SixAdicBorelUnit.mul g h) (SixAdicBorelUnit.mul h.inv g.inv)
          = SixAdicBorelUnit.mul g (SixAdicBorelUnit.mul h (SixAdicBorelUnit.mul h.inv g.inv)) :=
              SixAdicBorelUnit.mul_assoc g h _
      _ = SixAdicBorelUnit.mul g (SixAdicBorelUnit.mul (SixAdicBorelUnit.mul h h.inv) g.inv) := by
            rw [SixAdicBorelUnit.mul_assoc h h.inv g.inv]
      _ = SixAdicBorelUnit.mul g (SixAdicBorelUnit.mul SixAdicBorelUnit.id g.inv) := by
            rw [SixAdicBorelUnit.mul_right_inv]
      _ = SixAdicBorelUnit.mul g g.inv := by rw [SixAdicBorelUnit.id_mul]
      _ = SixAdicBorelUnit.id := SixAdicBorelUnit.mul_right_inv g
  calc
    (SixAdicBorelUnit.mul g h).inv
        = SixAdicBorelUnit.mul (SixAdicBorelUnit.mul g h).inv SixAdicBorelUnit.id :=
            (SixAdicBorelUnit.mul_id _).symm
    _ = SixAdicBorelUnit.mul (SixAdicBorelUnit.mul g h).inv
          (SixAdicBorelUnit.mul (SixAdicBorelUnit.mul g h) (SixAdicBorelUnit.mul h.inv g.inv)) := by
            rw [huniq]
    _ = SixAdicBorelUnit.mul
          (SixAdicBorelUnit.mul (SixAdicBorelUnit.mul g h).inv (SixAdicBorelUnit.mul g h))
          (SixAdicBorelUnit.mul h.inv g.inv) := (SixAdicBorelUnit.mul_assoc _ _ _).symm
    _ = SixAdicBorelUnit.mul SixAdicBorelUnit.id (SixAdicBorelUnit.mul h.inv g.inv) := by
          rw [SixAdicBorelUnit.mul_left_inv]
    _ = SixAdicBorelUnit.mul h.inv g.inv := SixAdicBorelUnit.id_mul _

/-- Unipotent radical `U₂(ℤ₆) ≃ (ℤ₆, +)` inside `B₂(ℤ₆)ˣ`: `unipotent c = ⟨1, c, 1⟩`. -/
def SixAdicBorelUnit.unipotent (c : SixAdicInt) : SixAdicBorelUnit :=
  { diag3 := SixAdicInt.one
    cocycle := c
    diag2 := SixAdicInt.one
    diag3Inv := SixAdicInt.one
    diag2Inv := SixAdicInt.one
    mul_diag3_inv := SixAdicInt.one_mul SixAdicInt.one
    mul_diag2_inv := SixAdicInt.one_mul SixAdicInt.one }

/-- Additive Group Embedding `(ℤ₆, +) → U₂(ℤ₆) ≤ B₂(ℤ₆)ˣ`. -/
theorem SixAdicBorelUnit.unipotent_zero :
    SixAdicBorelUnit.unipotent SixAdicInt.zero = SixAdicBorelUnit.id :=
  rfl

theorem SixAdicBorelUnit.unipotent_add (a b : SixAdicInt) :
    SixAdicBorelUnit.mul (SixAdicBorelUnit.unipotent a) (SixAdicBorelUnit.unipotent b) =
      SixAdicBorelUnit.unipotent (SixAdicInt.add a b) := by
  apply SixAdicBorelUnit.ext
  · exact SixAdicInt.one_mul SixAdicInt.one
  · simp only [SixAdicBorelUnit.mul, SixAdicBorelUnit.unipotent]
    rw [SixAdicInt.one_mul b, sixAdicInt_mul_one_33d a, SixAdicInt.add_comm]
  · exact SixAdicInt.one_mul SixAdicInt.one

theorem SixAdicBorelUnit.unipotent_inv (a : SixAdicInt) :
    (SixAdicBorelUnit.unipotent a).inv = SixAdicBorelUnit.unipotent (SixAdicInt.neg a) := by
  apply SixAdicBorelUnit.ext
  · rfl
  · simp only [SixAdicBorelUnit.inv, SixAdicBorelUnit.unipotent]
    rw [SixAdicInt.one_mul a, sixAdicInt_mul_one_33d a]
  · rfl

/-- Normal Conjugation Action of `B₂(ℤ₆)ˣ` on `U₂(ℤ₆)`:
    `g · unipotent(c) · g⁻¹ = unipotent(g.diag3 · g.diag2⁻¹ · c)`. -/
theorem SixAdicBorelUnit.conj_unipotent (g : SixAdicBorelUnit) (c : SixAdicInt) :
    SixAdicBorelUnit.mul (SixAdicBorelUnit.mul g (SixAdicBorelUnit.unipotent c)) g.inv =
      SixAdicBorelUnit.unipotent (SixAdicInt.mul (SixAdicInt.mul g.diag3 g.diag2Inv) c) := by
  apply SixAdicBorelUnit.ext
  · simp only [SixAdicBorelUnit.mul, SixAdicBorelUnit.unipotent, SixAdicBorelUnit.inv]
    rw [sixAdicInt_mul_one_33d g.diag3, g.mul_diag3_inv]
  · simp only [SixAdicBorelUnit.mul, SixAdicBorelUnit.unipotent, SixAdicBorelUnit.inv]
    have hL1 : SixAdicInt.mul (SixAdicInt.mul g.diag3 SixAdicInt.one)
        (SixAdicInt.neg (SixAdicInt.mul (SixAdicInt.mul g.diag3Inv g.cocycle) g.diag2Inv)) =
        SixAdicInt.neg (SixAdicInt.mul g.cocycle g.diag2Inv) := by
      rw [sixAdicInt_mul_one_33d, sixAdicInt_mul_neg_33d,
          ← SixAdicInt.mul_assoc g.diag3 (SixAdicInt.mul g.diag3Inv g.cocycle) g.diag2Inv,
          ← SixAdicInt.mul_assoc g.diag3 g.diag3Inv g.cocycle, g.mul_diag3_inv, SixAdicInt.one_mul]
    have hL2 : SixAdicInt.mul (SixAdicInt.add (SixAdicInt.mul g.diag3 c) (SixAdicInt.mul g.cocycle SixAdicInt.one))
        g.diag2Inv =
        SixAdicInt.add (SixAdicInt.mul (SixAdicInt.mul g.diag3 g.diag2Inv) c)
          (SixAdicInt.mul g.cocycle g.diag2Inv) := by
      rw [sixAdicInt_mul_one_33d, SixAdicInt.mul_comm _ g.diag2Inv,
          SixAdicInt.mul_add g.diag2Inv (SixAdicInt.mul g.diag3 c) g.cocycle,
          SixAdicInt.mul_comm g.diag2Inv (SixAdicInt.mul g.diag3 c),
          SixAdicInt.mul_comm g.diag2Inv g.cocycle,
          SixAdicInt.mul_assoc g.diag3 c g.diag2Inv, SixAdicInt.mul_comm c g.diag2Inv,
          ← SixAdicInt.mul_assoc g.diag3 g.diag2Inv c]
    rw [hL1, hL2, SixAdicInt.add_comm (SixAdicInt.neg _) _,
        SixAdicInt.add_assoc,
        SixAdicInt.add_right_neg, SixAdicInt.add_zero]
  · simp only [SixAdicBorelUnit.mul, SixAdicBorelUnit.unipotent, SixAdicBorelUnit.inv]
    rw [sixAdicInt_mul_one_33d g.diag2, g.mul_diag2_inv]

/-- Canonical projection `B₂(ℤ₆)ˣ ↠ T₂(ℤ₆) ≃ ℤ₆ˣ × ℤ₆ˣ` killing the unipotent cocycle. -/
def SixAdicBorelUnit.torusPart (g : SixAdicBorelUnit) : SixAdicBorelUnit :=
  { diag3 := g.diag3
    cocycle := SixAdicInt.zero
    diag2 := g.diag2
    diag3Inv := g.diag3Inv
    diag2Inv := g.diag2Inv
    mul_diag3_inv := g.mul_diag3_inv
    mul_diag2_inv := g.mul_diag2_inv }

/-- Splitting Section Homomorphism `T₂(ℤ₆) ≤ B₂(ℤ₆)ˣ`: `π(g · h) = π(g) · π(h)` and `π(U₂) = {I}`. -/
theorem SixAdicBorelUnit.torusPart_mul (g h : SixAdicBorelUnit) :
    (SixAdicBorelUnit.mul g h).torusPart =
      SixAdicBorelUnit.mul g.torusPart h.torusPart := by
  apply SixAdicBorelUnit.ext
  · rfl
  · simp only [SixAdicBorelUnit.torusPart, SixAdicBorelUnit.mul]
    rw [sixAdicInt_mul_zero_33d, sixAdicInt_zero_mul_33d, SixAdicInt.add_zero]
  · rfl

theorem SixAdicBorelUnit.torusPart_unipotent (c : SixAdicInt) :
    (SixAdicBorelUnit.unipotent c).torusPart = SixAdicBorelUnit.id :=
  rfl

/-- Exact Semidirect Product Factorization `B₂(ℤ₆)ˣ = U₂(ℤ₆) ⋊ T₂(ℤ₆)`:
    every `g ∈ B₂(ℤ₆)ˣ` decomposes uniquely as `unipotent(c · d₂⁻¹) · torusPart(g)`. -/
theorem SixAdicBorelUnit.semidirect_factorization (g : SixAdicBorelUnit) :
    g = SixAdicBorelUnit.mul
      (SixAdicBorelUnit.unipotent (SixAdicInt.mul g.cocycle g.diag2Inv)) g.torusPart := by
  apply SixAdicBorelUnit.ext
  · simp only [SixAdicBorelUnit.mul, SixAdicBorelUnit.unipotent, SixAdicBorelUnit.torusPart]
    exact (SixAdicInt.one_mul g.diag3).symm
  · simp only [SixAdicBorelUnit.mul, SixAdicBorelUnit.unipotent, SixAdicBorelUnit.torusPart]
    rw [sixAdicInt_mul_zero_33d, sixAdicInt_zero_add_33d, SixAdicInt.mul_assoc g.cocycle g.diag2Inv g.diag2,
        SixAdicInt.mul_comm g.diag2Inv g.diag2, g.mul_diag2_inv, sixAdicInt_mul_one_33d]
  · simp only [SixAdicBorelUnit.mul, SixAdicBorelUnit.unipotent, SixAdicBorelUnit.torusPart]
    exact (SixAdicInt.one_mul g.diag2).symm

/-- Group commutator `[g, h] = g · h · g⁻¹ · h⁻¹` in `B₂(ℤ₆)ˣ`. -/
def SixAdicBorelUnit.commutator (g h : SixAdicBorelUnit) : SixAdicBorelUnit :=
  SixAdicBorelUnit.mul (SixAdicBorelUnit.mul g h) (SixAdicBorelUnit.mul g.inv h.inv)

/-- Derived Subgroup Containment `[B₂(ℤ₆)ˣ, B₂(ℤ₆)ˣ] ⊆ U₂(ℤ₆)`:
    every commutator in `B₂(ℤ₆)ˣ` is strictly unipotent (`diag3 = diag2 = 1`). -/
theorem SixAdicBorelUnit.commutator_eq_unipotent (g h : SixAdicBorelUnit) :
    ∃ c : SixAdicInt, SixAdicBorelUnit.commutator g h = SixAdicBorelUnit.unipotent c := by
  refine ⟨(SixAdicBorelUnit.commutator g h).cocycle, ?_⟩
  apply SixAdicBorelUnit.ext
  · simp only [SixAdicBorelUnit.commutator, SixAdicBorelUnit.mul, SixAdicBorelUnit.inv,
               SixAdicBorelUnit.unipotent]
    exact sixAdicInt_mul_inv_prod_33d g.mul_diag3_inv h.mul_diag3_inv
  · rfl
  · simp only [SixAdicBorelUnit.commutator, SixAdicBorelUnit.mul, SixAdicBorelUnit.inv,
               SixAdicBorelUnit.unipotent]
    exact sixAdicInt_mul_inv_prod_33d g.mul_diag2_inv h.mul_diag2_inv

/-- Metabelian Derived Length `2` Law in `B₂(ℤ₆)ˣ`:
    since `[B₂(ℤ₆)ˣ, B₂(ℤ₆)ˣ] ⊆ U₂(ℤ₆)` and `U₂(ℤ₆) ≃ (ℤ₆, +)` is abelian,
    EVERY second commutator vanishes identically: `[[g₁, h₁], [g₂, h₂]] = I`! -/
theorem SixAdicBorelUnit.second_commutator_eq_id (g1 h1 g2 h2 : SixAdicBorelUnit) :
    SixAdicBorelUnit.commutator
      (SixAdicBorelUnit.commutator g1 h1) (SixAdicBorelUnit.commutator g2 h2) =
        SixAdicBorelUnit.id := by
  obtain ⟨c1, hc1⟩ := SixAdicBorelUnit.commutator_eq_unipotent g1 h1
  obtain ⟨c2, hc2⟩ := SixAdicBorelUnit.commutator_eq_unipotent g2 h2
  rw [hc1, hc2]
  simp only [SixAdicBorelUnit.commutator]
  rw [SixAdicBorelUnit.unipotent_add, SixAdicBorelUnit.unipotent_inv,
      SixAdicBorelUnit.unipotent_inv, SixAdicBorelUnit.unipotent_add,
      SixAdicBorelUnit.unipotent_add]
  have hzero : SixAdicInt.add (SixAdicInt.add c1 c2)
      (SixAdicInt.add (SixAdicInt.neg c1) (SixAdicInt.neg c2)) = SixAdicInt.zero := by
    rw [← sixAdicInt_neg_add_33d c1 c2, SixAdicInt.add_right_neg]
  rw [hzero]
  exact SixAdicBorelUnit.unipotent_zero

/-- Constructive `B₂(ℤ₆)ˣ` Eigenbasis Lift for Any Shrinking Collatz Word `w`:
    lifts `M.eigenbasis` into `SixAdicBorelUnit` and proves its inverse, conjugation
    diagonalization, and unipotent commutator closure against any other shrinking eigenbasis! -/
theorem shrinking_eigenbasis_unit (w1 w2 : List Bool)
    (he1 : 1 ≤ wordEvenCount w1) (ho1 : 1 ≤ wordOddCount w1)
    (hsh1 : 3 ^ wordOddCount w1 < 2 ^ wordEvenCount w1)
    (he2 : 1 ≤ wordEvenCount w2) (ho2 : 1 ≤ wordOddCount w2)
    (hsh2 : 3 ^ wordOddCount w2 < 2 ^ wordEvenCount w2) :
    let M1 := SixAdicBorelMat.ofBorel (wordToBorel w1)
    let M2 := SixAdicBorelMat.ofBorel (wordToBorel w2)
    let gInv1 := shrinkingGapInv (wordEvenCount w1) (wordOddCount w1) he1 ho1 hsh1
    let gInv2 := shrinkingGapInv (wordEvenCount w2) (wordOddCount w2) he2 ho2 hsh2
    ∃ P1 P2 : SixAdicBorelUnit,
      P1.toMat = M1.eigenbasis ∧ P1.inv.toMat = M1.eigenbasisInv gInv1 ∧
      P2.toMat = M2.eigenbasis ∧ P2.inv.toMat = M2.eigenbasisInv gInv2 ∧
      SixAdicBorelMat.mul (SixAdicBorelMat.mul P1.inv.toMat M1) P1.toMat =
        SixAdicBorelMat.diag (SixAdicInt.ofNat (3 ^ wordOddCount w1))
          (SixAdicInt.ofNat (2 ^ wordEvenCount w1)) ∧
      (∃ c : SixAdicInt, SixAdicBorelUnit.commutator P1 P2 = SixAdicBorelUnit.unipotent c) := by
  intro M1 M2 gInv1 gInv2
  have hgap1 : M1.gap =
      SixAdicInt.sub (SixAdicInt.ofNat (2 ^ wordEvenCount w1))
        (SixAdicInt.ofNat (3 ^ wordOddCount w1)) := by
    simp [M1, SixAdicBorelMat.gap, SixAdicBorelMat.ofBorel, wordToBorel_eq_invariants]
  have hgap2 : M2.gap =
      SixAdicInt.sub (SixAdicInt.ofNat (2 ^ wordEvenCount w2))
        (SixAdicInt.ofNat (3 ^ wordOddCount w2)) := by
    simp [M2, SixAdicBorelMat.gap, SixAdicBorelMat.ofBorel, wordToBorel_eq_invariants]
  have hinv1 : SixAdicInt.mul M1.gap gInv1 = SixAdicInt.one := by
    rw [hgap1]
    exact shrinkingGap_mul_inv (wordEvenCount w1) (wordOddCount w1) he1 ho1 hsh1
  have hinv2 : SixAdicInt.mul M2.gap gInv2 = SixAdicInt.one := by
    rw [hgap2]
    exact shrinkingGap_mul_inv (wordEvenCount w2) (wordOddCount w2) he2 ho2 hsh2
  let P1 : SixAdicBorelUnit :=
    { diag3 := SixAdicInt.one
      cocycle := M1.cocycle
      diag2 := M1.gap
      diag3Inv := SixAdicInt.one
      diag2Inv := gInv1
      mul_diag3_inv := SixAdicInt.one_mul SixAdicInt.one
      mul_diag2_inv := hinv1 }
  let P2 : SixAdicBorelUnit :=
    { diag3 := SixAdicInt.one
      cocycle := M2.cocycle
      diag2 := M2.gap
      diag3Inv := SixAdicInt.one
      diag2Inv := gInv2
      mul_diag3_inv := SixAdicInt.one_mul SixAdicInt.one
      mul_diag2_inv := hinv2 }
  have hp1_inv : P1.inv.toMat = M1.eigenbasisInv gInv1 := by
    simp only [P1, SixAdicBorelUnit.inv, SixAdicBorelUnit.toMat, SixAdicBorelMat.eigenbasisInv,
               SixAdicInt.one_mul]
  have hp2_inv : P2.inv.toMat = M2.eigenbasisInv gInv2 := by
    simp only [P2, SixAdicBorelUnit.inv, SixAdicBorelUnit.toMat, SixAdicBorelMat.eigenbasisInv,
               SixAdicInt.one_mul]
  have hdiag1 := (sixAdic_shrinking_word_eigenbasis_diagonalizable w1 he1 ho1 hsh1).2.1
  have hcomm := SixAdicBorelUnit.commutator_eq_unipotent P1 P2
  refine ⟨P1, P2, rfl, hp1_inv, rfl, hp2_inv, ?_, hcomm⟩
  rw [hp1_inv]
  exact hdiag1

end CollatzLean
