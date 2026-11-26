import CollatzLean.SixAdicBorelGroup

namespace CollatzLean

/-!
# Phase 34B: Profinite Affine Action `Aff₁(ℤ₆)` of `B₂(ℤ₆)ˣ`, Twisted `1`-Cocycle Cohomology, & Fixed-Point Orbit

Lifts Phase 33D (`SixAdicBorelGroup.lean`: `SixAdicBorelUnit`) to its **faithful left affine
group action on `ℤ₆`** (`Aff₁(ℤ₆) ≃ ℤ₆ ⋊ ℤ₆ˣ`):

1. **Affine Map Representation (`ratio`, `normCocycle`, `affineAct`, `affineAct_eq_linear`):**
   every `g = ⟨d₃, c, d₂⟩ ∈ B₂(ℤ₆)ˣ` acts on `ℤ₆` by
   **`g • x = (d₃ · x + c) · d₂⁻¹ = (d₃ · d₂⁻¹) · x + c · d₂⁻¹`**.
2. **Group Action & Faithfulness (`affineAct_id`, `affineAct_mul`, `affineAct_left_inv`,
   `affineAct_right_inv`, `unipotent_affineAct`, `affineAct_ext_iff`):**
   proves `(g · h) • x = g • (h • x)` and characterizes equal affine actions via `(ratio, normCocycle)`.
3. **Twisted `1`-Cocycle & Unipotent Coboundary Conjugation (`ratio_mul`, `normCocycle_mul`,
   `conj_unipotent_neg_normCocycle`, `conj_unipotent_eq_torusPart_iff_fixed`):**
   proves `c(g · h) = ρ(g) · c(h) + c(g)` and
   **`u(-x₀) · g · u(x₀) = torusPart(g) ↔ g • x₀ = x₀`**.
4. **Hyperbolic Fixed Point & Eigenbasis Lorenz Orbit (`unique_fixed_point_of_gap_unit`,
   `sixAdic_eigenbasis_unit_maps_zero_to_lorenz`):**
   whenever `1 - ρ(g) ∈ ℤ₆ˣ`, `g` has a unique fixed point `x⋆ = (1 - ρ(g))⁻¹ · c(g) ∈ ℤ₆`,
   and for any shrinking Collatz shortcut word `(p, x₀)` (`3^o < 2^p`), the invertible eigenbasis
   `P ∈ B₂(ℤ₆)ˣ` maps **`P • 0 = sixAdicLorenz p x₀`** and **`P⁻¹ • sixAdicLorenz p x₀ = 0`**!
-/

private theorem sixAdicInt_zero_add_34b (x : SixAdicInt) :
    SixAdicInt.add SixAdicInt.zero x = x := by
  rw [SixAdicInt.add_comm]
  exact SixAdicInt.add_zero x

private theorem sixAdicInt_zero_mul_34b (x : SixAdicInt) :
    SixAdicInt.mul SixAdicInt.zero x = SixAdicInt.zero := by
  apply SixAdicInt.ext
  intro k
  simp [SixAdicInt.mul, SixAdicInt.zero, SixAdicInt.ofNat]

private theorem sixAdicInt_mul_zero_34b (x : SixAdicInt) :
    SixAdicInt.mul x SixAdicInt.zero = SixAdicInt.zero := by
  rw [SixAdicInt.mul_comm]
  exact sixAdicInt_zero_mul_34b x

private theorem sixAdicInt_mul_one_34b (x : SixAdicInt) :
    SixAdicInt.mul x SixAdicInt.one = x := by
  rw [SixAdicInt.mul_comm]
  exact SixAdicInt.one_mul x

private theorem sixAdicInt_add_mul_34b (x y z : SixAdicInt) :
    SixAdicInt.mul (SixAdicInt.add x y) z =
      SixAdicInt.add (SixAdicInt.mul x z) (SixAdicInt.mul y z) := by
  rw [SixAdicInt.mul_comm, SixAdicInt.mul_add, SixAdicInt.mul_comm z x, SixAdicInt.mul_comm z y]

private theorem sixAdicInt_add_right_cancel_34b {u v w : SixAdicInt}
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

private theorem sixAdicInt_neg_mul_34b (x y : SixAdicInt) :
    SixAdicInt.mul (SixAdicInt.neg x) y = SixAdicInt.neg (SixAdicInt.mul x y) := by
  apply sixAdicInt_add_right_cancel_34b (w := SixAdicInt.mul x y)
  calc
    SixAdicInt.add (SixAdicInt.mul (SixAdicInt.neg x) y) (SixAdicInt.mul x y)
        = SixAdicInt.mul (SixAdicInt.add (SixAdicInt.neg x) x) y := (sixAdicInt_add_mul_34b _ _ _).symm
    _ = SixAdicInt.mul (SixAdicInt.add x (SixAdicInt.neg x)) y := by rw [SixAdicInt.add_comm]
    _ = SixAdicInt.mul SixAdicInt.zero y := by rw [SixAdicInt.add_right_neg]
    _ = SixAdicInt.zero := sixAdicInt_zero_mul_34b y
    _ = SixAdicInt.add (SixAdicInt.mul x y) (SixAdicInt.neg (SixAdicInt.mul x y)) :=
          (SixAdicInt.add_right_neg _).symm
    _ = SixAdicInt.add (SixAdicInt.neg (SixAdicInt.mul x y)) (SixAdicInt.mul x y) :=
          SixAdicInt.add_comm _ _

private theorem sixAdicInt_mul_neg_34b (x y : SixAdicInt) :
    SixAdicInt.mul x (SixAdicInt.neg y) = SixAdicInt.neg (SixAdicInt.mul x y) := by
  rw [SixAdicInt.mul_comm, sixAdicInt_neg_mul_34b, SixAdicInt.mul_comm]

private theorem sixAdicInt_sub_eq_zero_iff_34b (x y : SixAdicInt) :
    SixAdicInt.sub x y = SixAdicInt.zero ↔ x = y := by
  constructor
  · intro h
    apply sixAdicInt_add_right_cancel_34b (w := SixAdicInt.neg y)
    change SixAdicInt.sub x y = SixAdicInt.sub y y
    rw [h]
    exact (SixAdicInt.add_right_neg y).symm
  · intro h
    subst h
    exact SixAdicInt.add_right_neg x

/-- Linear scaling ratio `ρ(g) = g.diag3 · g.diag2⁻¹ ∈ ℤ₆ˣ` of `g ∈ B₂(ℤ₆)ˣ`. -/
def SixAdicBorelUnit.ratio (g : SixAdicBorelUnit) : SixAdicInt :=
  SixAdicInt.mul g.diag3 g.diag2Inv

/-- Normalized affine translation `c(g) = g.cocycle · g.diag2⁻¹ ∈ ℤ₆` of `g ∈ B₂(ℤ₆)ˣ`. -/
def SixAdicBorelUnit.normCocycle (g : SixAdicBorelUnit) : SixAdicInt :=
  SixAdicInt.mul g.cocycle g.diag2Inv

/-- Left projective affine group action of `B₂(ℤ₆)ˣ` on `ℤ₆`:
    `g • x = (g.diag3 · x + g.cocycle) · g.diag2⁻¹`. -/
def SixAdicBorelUnit.affineAct (g : SixAdicBorelUnit) (x : SixAdicInt) : SixAdicInt :=
  SixAdicInt.mul (SixAdicInt.add (SixAdicInt.mul g.diag3 x) g.cocycle) g.diag2Inv

/-- Affine Linear Normal Form: `g • x = ρ(g) · x + c(g)`. -/
theorem SixAdicBorelUnit.affineAct_eq_linear (g : SixAdicBorelUnit) (x : SixAdicInt) :
    g.affineAct x = SixAdicInt.add (SixAdicInt.mul g.ratio x) g.normCocycle := by
  simp only [SixAdicBorelUnit.affineAct, SixAdicBorelUnit.ratio, SixAdicBorelUnit.normCocycle]
  rw [sixAdicInt_add_mul_34b, SixAdicInt.mul_assoc g.diag3 x g.diag2Inv,
      SixAdicInt.mul_comm x g.diag2Inv, ← SixAdicInt.mul_assoc g.diag3 g.diag2Inv x]

/-- Identity Action Law: `I • x = x` for every `x ∈ ℤ₆`. -/
theorem SixAdicBorelUnit.affineAct_id (x : SixAdicInt) :
    SixAdicBorelUnit.id.affineAct x = x := by
  simp only [SixAdicBorelUnit.affineAct, SixAdicBorelUnit.id]
  rw [SixAdicInt.one_mul, SixAdicInt.add_zero, sixAdicInt_mul_one_34b]

/-- Multiplicative Scaling Homomorphism: `ρ(g · h) = ρ(g) · ρ(h)`. -/
theorem SixAdicBorelUnit.ratio_mul (g h : SixAdicBorelUnit) :
    (SixAdicBorelUnit.mul g h).ratio = SixAdicInt.mul g.ratio h.ratio := by
  simp only [SixAdicBorelUnit.ratio, SixAdicBorelUnit.mul]
  rw [SixAdicInt.mul_assoc g.diag3 h.diag3 (SixAdicInt.mul g.diag2Inv h.diag2Inv),
      ← SixAdicInt.mul_assoc h.diag3 g.diag2Inv h.diag2Inv,
      SixAdicInt.mul_comm h.diag3 g.diag2Inv,
      SixAdicInt.mul_assoc g.diag2Inv h.diag3 h.diag2Inv,
      ← SixAdicInt.mul_assoc g.diag3 g.diag2Inv (SixAdicInt.mul h.diag3 h.diag2Inv)]

/-- Twisted `1`-Cocycle Identity on `B₂(ℤ₆)ˣ`:
    `c(g · h) = ρ(g) · c(h) + c(g)`. -/
theorem SixAdicBorelUnit.normCocycle_mul (g h : SixAdicBorelUnit) :
    (SixAdicBorelUnit.mul g h).normCocycle =
      SixAdicInt.add (SixAdicInt.mul g.ratio h.normCocycle) g.normCocycle := by
  simp only [SixAdicBorelUnit.normCocycle, SixAdicBorelUnit.ratio, SixAdicBorelUnit.mul]
  rw [sixAdicInt_add_mul_34b]
  congr 1
  · rw [SixAdicInt.mul_assoc g.diag3 h.cocycle (SixAdicInt.mul g.diag2Inv h.diag2Inv),
        ← SixAdicInt.mul_assoc h.cocycle g.diag2Inv h.diag2Inv,
        SixAdicInt.mul_comm h.cocycle g.diag2Inv,
        SixAdicInt.mul_assoc g.diag2Inv h.cocycle h.diag2Inv,
        ← SixAdicInt.mul_assoc g.diag3 g.diag2Inv (SixAdicInt.mul h.cocycle h.diag2Inv)]
  · rw [SixAdicInt.mul_assoc g.cocycle h.diag2 (SixAdicInt.mul g.diag2Inv h.diag2Inv),
        SixAdicInt.mul_comm g.diag2Inv h.diag2Inv,
        ← SixAdicInt.mul_assoc h.diag2 h.diag2Inv g.diag2Inv,
        h.mul_diag2_inv, SixAdicInt.one_mul]

/-- Left Group Action Associativity: `(g · h) • x = g • (h • x)` for all `g, h ∈ B₂(ℤ₆)ˣ`, `x ∈ ℤ₆`. -/
theorem SixAdicBorelUnit.affineAct_mul (g h : SixAdicBorelUnit) (x : SixAdicInt) :
    (SixAdicBorelUnit.mul g h).affineAct x = g.affineAct (h.affineAct x) := by
  rw [SixAdicBorelUnit.affineAct_eq_linear, SixAdicBorelUnit.affineAct_eq_linear,
      SixAdicBorelUnit.affineAct_eq_linear, SixAdicBorelUnit.ratio_mul, SixAdicBorelUnit.normCocycle_mul]
  rw [SixAdicInt.mul_add g.ratio (SixAdicInt.mul h.ratio x) h.normCocycle,
      ← SixAdicInt.mul_assoc g.ratio h.ratio x,
      SixAdicInt.add_assoc]

/-- Left Inverse Action Law: `g⁻¹ • (g • x) = x`. -/
theorem SixAdicBorelUnit.affineAct_left_inv (g : SixAdicBorelUnit) (x : SixAdicInt) :
    g.inv.affineAct (g.affineAct x) = x := by
  rw [← SixAdicBorelUnit.affineAct_mul, SixAdicBorelUnit.mul_left_inv, SixAdicBorelUnit.affineAct_id]

/-- Right Inverse Action Law: `g • (g⁻¹ • x) = x`. -/
theorem SixAdicBorelUnit.affineAct_right_inv (g : SixAdicBorelUnit) (x : SixAdicInt) :
    g.affineAct (g.inv.affineAct x) = x := by
  rw [← SixAdicBorelUnit.affineAct_mul, SixAdicBorelUnit.mul_right_inv, SixAdicBorelUnit.affineAct_id]

/-- Unipotent Radical Translation Action: `unipotent(c) • x = x + c`. -/
theorem SixAdicBorelUnit.unipotent_affineAct (c x : SixAdicInt) :
    (SixAdicBorelUnit.unipotent c).affineAct x = SixAdicInt.add x c := by
  simp only [SixAdicBorelUnit.affineAct, SixAdicBorelUnit.unipotent]
  rw [SixAdicInt.one_mul, sixAdicInt_mul_one_34b]

/-- Faithfulness of the `Aff₁(ℤ₆)` Quotient Representation:
    two Borel units induce identical affine maps iff they have identical `(ratio, normCocycle)`. -/
theorem SixAdicBorelUnit.affineAct_ext_iff (g h : SixAdicBorelUnit) :
    (∀ x, g.affineAct x = h.affineAct x) ↔ (g.ratio = h.ratio ∧ g.normCocycle = h.normCocycle) := by
  constructor
  · intro hall
    have h0 := hall SixAdicInt.zero
    rw [SixAdicBorelUnit.affineAct_eq_linear, SixAdicBorelUnit.affineAct_eq_linear,
        sixAdicInt_mul_zero_34b, sixAdicInt_mul_zero_34b,
        sixAdicInt_zero_add_34b, sixAdicInt_zero_add_34b] at h0
    have h1 := hall SixAdicInt.one
    rw [SixAdicBorelUnit.affineAct_eq_linear, SixAdicBorelUnit.affineAct_eq_linear,
        sixAdicInt_mul_one_34b, sixAdicInt_mul_one_34b, h0] at h1
    exact ⟨sixAdicInt_add_right_cancel_34b h1, h0⟩
  · intro ⟨hr, hc⟩ x
    rw [SixAdicBorelUnit.affineAct_eq_linear, SixAdicBorelUnit.affineAct_eq_linear, hr, hc]

/-- Exact Unipotent `1`-Coboundary Formula under Conjugation:
    `c(u(-x₀) · g · u(x₀)) = g • x₀ - x₀`. -/
theorem SixAdicBorelUnit.conj_unipotent_neg_normCocycle (g : SixAdicBorelUnit) (x0 : SixAdicInt) :
    (SixAdicBorelUnit.mul
      (SixAdicBorelUnit.mul (SixAdicBorelUnit.unipotent (SixAdicInt.neg x0)) g)
      (SixAdicBorelUnit.unipotent x0)).normCocycle = SixAdicInt.sub (g.affineAct x0) x0 := by
  have h1 : (SixAdicBorelUnit.unipotent (SixAdicInt.neg x0)).ratio = SixAdicInt.one := by
    simp [SixAdicBorelUnit.ratio, SixAdicBorelUnit.unipotent, SixAdicInt.one_mul]
  have h2 : (SixAdicBorelUnit.unipotent (SixAdicInt.neg x0)).normCocycle = SixAdicInt.neg x0 := by
    simp only [SixAdicBorelUnit.normCocycle, SixAdicBorelUnit.unipotent]
    exact sixAdicInt_mul_one_34b _
  have h3 : (SixAdicBorelUnit.unipotent x0).ratio = SixAdicInt.one := by
    simp [SixAdicBorelUnit.ratio, SixAdicBorelUnit.unipotent, SixAdicInt.one_mul]
  have h4 : (SixAdicBorelUnit.unipotent x0).normCocycle = x0 := by
    simp only [SixAdicBorelUnit.normCocycle, SixAdicBorelUnit.unipotent]
    exact sixAdicInt_mul_one_34b _
  rw [SixAdicBorelUnit.normCocycle_mul, SixAdicBorelUnit.ratio_mul, SixAdicBorelUnit.normCocycle_mul,
      h1, h2, h4, SixAdicInt.one_mul, SixAdicInt.one_mul, ← SixAdicInt.add_assoc,
      ← SixAdicBorelUnit.affineAct_eq_linear]
  rfl

/-- Diagonalization-Fixed-Point Equivalence in `B₂(ℤ₆)ˣ`:
    conjugation by `u(x₀)` eliminates the unipotent cocycle (`= torusPart(g)`) iff `g • x₀ = x₀`! -/
theorem SixAdicBorelUnit.conj_unipotent_eq_torusPart_iff_fixed (g : SixAdicBorelUnit) (x0 : SixAdicInt) :
    SixAdicBorelUnit.mul
      (SixAdicBorelUnit.mul (SixAdicBorelUnit.unipotent (SixAdicInt.neg x0)) g)
      (SixAdicBorelUnit.unipotent x0) = g.torusPart ↔ g.affineAct x0 = x0 := by
  let h := SixAdicBorelUnit.mul
      (SixAdicBorelUnit.mul (SixAdicBorelUnit.unipotent (SixAdicInt.neg x0)) g)
      (SixAdicBorelUnit.unipotent x0)
  have hd3 : h.diag3 = g.diag3 := by
    simp only [h, SixAdicBorelUnit.mul, SixAdicBorelUnit.unipotent]
    rw [SixAdicInt.one_mul, sixAdicInt_mul_one_34b]
  have hd2 : h.diag2 = g.diag2 := by
    simp only [h, SixAdicBorelUnit.mul, SixAdicBorelUnit.unipotent]
    rw [SixAdicInt.one_mul, sixAdicInt_mul_one_34b]
  have hd2i : h.diag2Inv = g.diag2Inv := by
    simp only [h, SixAdicBorelUnit.mul, SixAdicBorelUnit.unipotent]
    rw [SixAdicInt.one_mul, sixAdicInt_mul_one_34b]
  have hc_iff : h.cocycle = SixAdicInt.zero ↔ h.normCocycle = SixAdicInt.zero := by
    constructor
    · intro hc0
      simp only [SixAdicBorelUnit.normCocycle, hc0]
      exact sixAdicInt_zero_mul_34b _
    · intro hn0
      calc
        h.cocycle = SixAdicInt.mul h.cocycle SixAdicInt.one := (sixAdicInt_mul_one_34b _).symm
        _ = SixAdicInt.mul h.cocycle (SixAdicInt.mul h.diag2Inv h.diag2) := by
              rw [SixAdicInt.mul_comm h.diag2Inv h.diag2, h.mul_diag2_inv]
        _ = SixAdicInt.mul h.normCocycle h.diag2 := (SixAdicInt.mul_assoc _ _ _).symm
        _ = SixAdicInt.mul SixAdicInt.zero h.diag2 := by rw [hn0]
        _ = SixAdicInt.zero := sixAdicInt_zero_mul_34b _
  constructor
  · intro heq
    have hc0 : h.cocycle = SixAdicInt.zero := by
      have := congrArg SixAdicBorelUnit.cocycle heq
      exact this
    have hn0 : h.normCocycle = SixAdicInt.zero := hc_iff.mp hc0
    have hsub0 : SixAdicInt.sub (g.affineAct x0) x0 = SixAdicInt.zero := by
      rw [← SixAdicBorelUnit.conj_unipotent_neg_normCocycle g x0]
      exact hn0
    exact (sixAdicInt_sub_eq_zero_iff_34b (g.affineAct x0) x0).mp hsub0
  · intro hfix
    have hn0 : h.normCocycle = SixAdicInt.zero := by
      rw [SixAdicBorelUnit.conj_unipotent_neg_normCocycle g x0,
          (sixAdicInt_sub_eq_zero_iff_34b (g.affineAct x0) x0).mpr hfix]
    have hc0 : h.cocycle = SixAdicInt.zero := hc_iff.mpr hn0
    apply SixAdicBorelUnit.ext
    · exact hd3
    · exact hc0
    · exact hd2

/-- Unique Hyperbolic Fixed Point & Torus Conjugation in `B₂(ℤ₆)ˣ`:
    whenever `1 - ρ(g)` is a `6`-adic unit with inverse `uInv`, `g` fixes a UNIQUE point
    `x⋆ = uInv · c(g) ∈ ℤ₆`, and `u(-x⋆) · g · u(x⋆) = torusPart(g)`. -/
theorem SixAdicBorelUnit.unique_fixed_point_of_gap_unit (g : SixAdicBorelUnit) (uInv : SixAdicInt)
    (hu : SixAdicInt.mul (SixAdicInt.sub SixAdicInt.one g.ratio) uInv = SixAdicInt.one) :
    let xStar := SixAdicInt.mul uInv g.normCocycle
    g.affineAct xStar = xStar ∧
    (∀ y, g.affineAct y = y → y = xStar) ∧
    SixAdicBorelUnit.mul
      (SixAdicBorelUnit.mul (SixAdicBorelUnit.unipotent (SixAdicInt.neg xStar)) g)
      (SixAdicBorelUnit.unipotent xStar) = g.torusPart := by
  intro xStar
  have hsub_add : ∀ a b : SixAdicInt, SixAdicInt.add (SixAdicInt.sub a b) b = a := by
    intro a b
    simp only [SixAdicInt.sub]
    rw [SixAdicInt.add_assoc, SixAdicInt.add_comm (SixAdicInt.neg b) b,
        SixAdicInt.add_right_neg, SixAdicInt.add_zero]
  have hu' : SixAdicInt.mul uInv (SixAdicInt.sub SixAdicInt.one g.ratio) = SixAdicInt.one := by
    rw [SixAdicInt.mul_comm]
    exact hu
  have hmul_sub : ∀ y : SixAdicInt,
      SixAdicInt.mul (SixAdicInt.sub SixAdicInt.one g.ratio) y =
        SixAdicInt.sub y (SixAdicInt.mul g.ratio y) := by
    intro y
    simp only [SixAdicInt.sub]
    rw [sixAdicInt_add_mul_34b, SixAdicInt.one_mul, sixAdicInt_neg_mul_34b]
  have hfix : g.affineAct xStar = xStar := by
    have hux : SixAdicInt.mul (SixAdicInt.sub SixAdicInt.one g.ratio) xStar = g.normCocycle := by
      dsimp only [xStar]
      rw [← SixAdicInt.mul_assoc, hu, SixAdicInt.one_mul]
    rw [SixAdicBorelUnit.affineAct_eq_linear, ← hux, hmul_sub, SixAdicInt.add_comm]
    exact hsub_add xStar (SixAdicInt.mul g.ratio xStar)
  have huniq : ∀ y, g.affineAct y = y → y = xStar := by
    intro y hy
    rw [SixAdicBorelUnit.affineAct_eq_linear] at hy
    have h1 : SixAdicInt.sub y (SixAdicInt.mul g.ratio y) = g.normCocycle := by
      calc
        SixAdicInt.sub y (SixAdicInt.mul g.ratio y)
            = SixAdicInt.sub (SixAdicInt.add (SixAdicInt.mul g.ratio y) g.normCocycle)
                (SixAdicInt.mul g.ratio y) := by rw [hy]
        _ = SixAdicInt.sub (SixAdicInt.add g.normCocycle (SixAdicInt.mul g.ratio y))
                (SixAdicInt.mul g.ratio y) := by rw [SixAdicInt.add_comm]
        _ = SixAdicInt.add g.normCocycle
              (SixAdicInt.add (SixAdicInt.mul g.ratio y) (SixAdicInt.neg (SixAdicInt.mul g.ratio y))) := by
                simp only [SixAdicInt.sub, SixAdicInt.add_assoc]
        _ = g.normCocycle := by rw [SixAdicInt.add_right_neg, SixAdicInt.add_zero]
    rw [← hmul_sub] at h1
    have h2 := congrArg (SixAdicInt.mul uInv) h1
    rw [← SixAdicInt.mul_assoc, hu', SixAdicInt.one_mul] at h2
    exact h2
  have hconj := (SixAdicBorelUnit.conj_unipotent_eq_torusPart_iff_fixed g xStar).mpr hfix
  exact ⟨hfix, huniq, hconj⟩

/-- Eigenbasis Unit Orbit Theorem Mapping `0 ↦ sixAdicLorenz` (`Aff₁(ℤ₆)` ↔ `ℤ₆`-Lorenz Knot):
    for every shrinking shortcut word `(p, x₀)` (`1 ≤ p`, `1 ≤ o`, `3^o < 2^p`), the invertible
    eigenbasis matrix `P = ⟨1, C, 2^p - 3^o⟩ ∈ B₂(ℤ₆)ˣ` satisfies `P • 0 = sixAdicLorenz p x₀`
    and `P⁻¹ • sixAdicLorenz p x₀ = 0`. -/
theorem sixAdic_eigenbasis_unit_maps_zero_to_lorenz (p x0 : Nat) (hp : 1 ≤ p)
    (ho : 1 ≤ shortcutOddSteps p x0) (hshrink : 3 ^ shortcutOddSteps p x0 < 2 ^ p) :
    let o := shortcutOddSteps p x0
    let M : SixAdicBorelMat :=
      ⟨SixAdicInt.ofNat (3 ^ o), SixAdicInt.ofNat (shortcutDrift p x0), SixAdicInt.ofNat (2 ^ p)⟩
    let gInv := shrinkingGapInv p o hp ho hshrink
    ∃ P : SixAdicBorelUnit,
      P.toMat = M.eigenbasis ∧ P.inv.toMat = M.eigenbasisInv gInv ∧
      P.affineAct SixAdicInt.zero = sixAdicLorenz p x0 hp ho hshrink ∧
      P.inv.affineAct (sixAdicLorenz p x0 hp ho hshrink) = SixAdicInt.zero := by
  intro o M gInv
  have hgap : M.gap = SixAdicInt.sub (SixAdicInt.ofNat (2 ^ p)) (SixAdicInt.ofNat (3 ^ o)) := rfl
  have hsub_nat :
      SixAdicInt.sub (SixAdicInt.ofNat (2 ^ p)) (SixAdicInt.ofNat (3 ^ o)) =
        SixAdicInt.ofNat (2 ^ p - 3 ^ o) := by
    apply sixAdicInt_add_right_cancel_34b (w := SixAdicInt.ofNat (3 ^ o))
    simp only [SixAdicInt.sub]
    rw [SixAdicInt.add_assoc, SixAdicInt.add_comm (SixAdicInt.neg _) _,
        SixAdicInt.add_right_neg, SixAdicInt.add_zero]
    apply SixAdicInt.ext
    intro k
    simp only [SixAdicInt.ofNat, SixAdicInt.add]
    have hle : 3 ^ o ≤ 2 ^ p := Nat.le_of_lt hshrink
    rw [← Nat.add_mod, Nat.sub_add_cancel hle]
  have hinv : SixAdicInt.mul M.gap gInv = SixAdicInt.one := by
    rw [hgap]
    exact shrinkingGap_mul_inv p o hp ho hshrink
  let P : SixAdicBorelUnit :=
    { diag3 := SixAdicInt.one
      cocycle := M.cocycle
      diag2 := M.gap
      diag3Inv := SixAdicInt.one
      diag2Inv := gInv
      mul_diag3_inv := SixAdicInt.one_mul SixAdicInt.one
      mul_diag2_inv := hinv }
  have hp_inv : P.inv.toMat = M.eigenbasisInv gInv := by
    simp only [P, SixAdicBorelUnit.inv, SixAdicBorelUnit.toMat, SixAdicBorelMat.eigenbasisInv,
               SixAdicInt.one_mul]
  have hp_zero : P.affineAct SixAdicInt.zero = sixAdicLorenz p x0 hp ho hshrink := by
    apply (sixAdic_lorenz_unique_solution p x0 hp ho hshrink).2.1
    change SixAdicInt.mul (SixAdicInt.ofNat (2 ^ p - 3 ^ o))
        (SixAdicInt.mul (SixAdicInt.add (SixAdicInt.mul SixAdicInt.one SixAdicInt.zero) M.cocycle) gInv) =
      SixAdicInt.ofNat (shortcutDrift p x0)
    rw [sixAdicInt_mul_zero_34b, sixAdicInt_zero_add_34b, ← hsub_nat, ← hgap,
        SixAdicInt.mul_comm M.cocycle gInv, ← SixAdicInt.mul_assoc M.gap gInv M.cocycle,
        hinv, SixAdicInt.one_mul]
  have hp_inv_lorenz : P.inv.affineAct (sixAdicLorenz p x0 hp ho hshrink) = SixAdicInt.zero := by
    rw [← hp_zero]
    exact P.affineAct_left_inv SixAdicInt.zero
  exact ⟨P, rfl, hp_inv, hp_zero, hp_inv_lorenz⟩

end CollatzLean
