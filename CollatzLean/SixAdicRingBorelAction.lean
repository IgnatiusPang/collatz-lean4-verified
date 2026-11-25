import CollatzLean.SixAdicProductCRT

namespace CollatzLean

/-!
# Phase 27B: Complete `ℤ₆ ≃+* ℤ₂ × ℤ₃` Ring Isomorphism, Orthogonal Idempotents, & `ℤ₆` Lorenz Solution

Extends Phase 26C (`SixAdicProductCRT.lean`, which proved the profinite unit-group isomorphism
`(ℤ₆)ˣ ≃* ℤ₂ˣ × ℤ₃ˣ`) to the **full profinite commutative rings** `ℤ₃`, `ℤ₆`, and `ℤ₂ × ℤ₃`
cleanly without Mathlib:

1. **Complete Ring Towers `ThreeAdicInt` (`ℤ₃`) & `SixAdicInt` (`ℤ₆`):**
   Constructs `zero`, `one`, `ofNat`, `add`, `neg`, and `mul` on `ThreeAdicInt` and `SixAdicInt`,
   proving associativity, commutativity, identity, additive inverses, distributivity, and
   `ofNat_injective`.
2. **Garner CRT Ring Isomorphism `ℤ₆ ≃+* ℤ₂ × ℤ₃` (`toAdelicRing`, `ofAdelicRing`):**
   Proves `ofAdelicRing_toAdelicRing`, `toAdelicRing_ofAdelicRing`, `toAdelicRing_add`, and
   `toAdelicRing_mul`.
3. **Orthogonal Idempotent Decomposition (`ℤ₆ = e₂ℤ₆ ⊕ e₃ℤ₆`):**
   Constructs `idem2` and `idem3` via Garner CRT and proves
   `SixAdicInt.idem_orthogonal_splitting`: `e₂ + e₃ = 1`, `e₂² = e₂`, `e₃² = e₃`, `e₂·e₃ = 0`.
4. **Unit Invertibility & `ℤ₆` Lorenz Fixed Point (`sixAdic_lorenz_unique_solution`):**
   Proves `sixAdicInt_isUnit_iff_coprime6` (`z ∈ ℤ₆ˣ ↔ 2 ∤ z₁ ∧ 3 ∤ z₁`), shows `2^p - 3^o ∈ ℤ₆ˣ`
   whenever `1 ≤ o, 1 ≤ p, 3^o < 2^p`, and establishes existence, uniqueness, and exact
   `ℕ`-integrality equivalence for `sixAdicLorenz` solving `(2^p - 3^o) * z = shortcutDrift p x0` in `ℤ₆`.
-/

private theorem mod_pow_succ_3_27b (z k : Nat) : (z % 3 ^ (k + 1)) % 3 ^ k = z % 3 ^ k :=
  Nat.mod_mod_of_dvd z ⟨3, Nat.pow_succ 3 k⟩

private theorem mod_pow_succ_6_27b (z k : Nat) : (z % 6 ^ (k + 1)) % 6 ^ k = z % 6 ^ k :=
  Nat.mod_mod_of_dvd z ⟨6, Nat.pow_succ 6 k⟩

private theorem pow_le_pow_exp_27b {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem three_pow_gt_self_27b (k : Nat) : k < 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 3 ^ k := one_le_pow_pos 3 k (by decide)
    omega

private theorem six_pow_gt_self_27b (k : Nat) : k < 6 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 6 ^ k := one_le_pow_pos 6 k (by decide)
    omega

private theorem six_pow_eq_27b (k : Nat) : 6 ^ k = 2 ^ k * 3 ^ k := by
  rw [show (6 : Nat) = 2 * 3 by decide, Nat.mul_pow]

/-! ### Section 1: Profinite Commutative Ring `ThreeAdicInt` (`ℤ₃`) -/

/-- Profinite `3`-adic integer ring `ℤ₃ = lim← ℤ/3^kℤ`. -/
structure ThreeAdicInt where
  approx : Nat → Nat
  bounded : ∀ k, approx k < 3 ^ k
  coherent : ∀ k, approx (k + 1) % 3 ^ k = approx k

theorem ThreeAdicInt.ext {x y : ThreeAdicInt} (h : ∀ k, x.approx k = y.approx k) : x = y := by
  cases x with
  | mk ax bx cx =>
    cases y with
    | mk ay by_ cy =>
      have hfn : ax = ay := funext h
      subst hfn
      rfl

def ThreeAdicInt.ofNat (n : Nat) : ThreeAdicInt where
  approx k := n % 3 ^ k
  bounded k := Nat.mod_lt n (Nat.pow_pos (by decide))
  coherent k := mod_pow_succ_3_27b n k

def ThreeAdicInt.zero : ThreeAdicInt := ThreeAdicInt.ofNat 0
def ThreeAdicInt.one : ThreeAdicInt := ThreeAdicInt.ofNat 1

def ThreeAdicInt.add (x y : ThreeAdicInt) : ThreeAdicInt where
  approx k := (x.approx k + y.approx k) % 3 ^ k
  bounded k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  coherent k := by
    have hd : 3 ^ k ∣ 3 ^ (k + 1) := ⟨3, Nat.pow_succ 3 k⟩
    rw [Nat.mod_mod_of_dvd _ hd]
    calc
      (x.approx (k + 1) + y.approx (k + 1)) % 3 ^ k
          = (x.approx (k + 1) % 3 ^ k + y.approx (k + 1) % 3 ^ k) % 3 ^ k := Nat.add_mod _ _ _
      _ = (x.approx k + y.approx k) % 3 ^ k := by rw [x.coherent k, y.coherent k]

def ThreeAdicInt.neg (x : ThreeAdicInt) : ThreeAdicInt where
  approx k := (3 ^ k - x.approx k) % 3 ^ k
  bounded k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  coherent k := by
    have hb1 := x.bounded (k + 1)
    have hbk := x.bounded k
    have hcoh := x.coherent k
    have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [mod_pow_succ_3_27b]
    obtain ⟨q, hq_lt3, hdm⟩ :
        ∃ q, q < 3 ∧ x.approx (k + 1) = 3 ^ k * q + x.approx k := by
      refine ⟨x.approx (k + 1) / 3 ^ k, ?_, ?_⟩
      · apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_comm (3 ^ k) 3, ← hpow]
        exact hb1
      · have hm := Nat.div_add_mod (x.approx (k + 1)) (3 ^ k)
        rw [hcoh] at hm
        exact hm.symm
    have hsub : 3 ^ (k + 1) - x.approx (k + 1) =
        3 ^ k * (2 - q) + (3 ^ k - x.approx k) := by
      rw [hpow, hdm]
      rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with hq | hq | hq <;> rw [hq] <;> omega
    rw [hsub, Nat.mul_add_mod]

def ThreeAdicInt.mul (x y : ThreeAdicInt) : ThreeAdicInt where
  approx k := (x.approx k * y.approx k) % 3 ^ k
  bounded k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  coherent k := by
    have hd : 3 ^ k ∣ 3 ^ (k + 1) := ⟨3, Nat.pow_succ 3 k⟩
    rw [Nat.mod_mod_of_dvd _ hd]
    calc
      (x.approx (k + 1) * y.approx (k + 1)) % 3 ^ k
          = (x.approx (k + 1) % 3 ^ k * (y.approx (k + 1) % 3 ^ k)) % 3 ^ k := Nat.mul_mod _ _ _
      _ = (x.approx k * y.approx k) % 3 ^ k := by rw [x.coherent k, y.coherent k]

theorem ThreeAdicInt.add_assoc (x y z : ThreeAdicInt) :
    ThreeAdicInt.add (ThreeAdicInt.add x y) z = ThreeAdicInt.add x (ThreeAdicInt.add y z) := by
  apply ThreeAdicInt.ext
  intro k
  simp only [ThreeAdicInt.add]
  calc
    ((x.approx k + y.approx k) % 3 ^ k + z.approx k) % 3 ^ k
        = ((x.approx k + y.approx k) % 3 ^ k % 3 ^ k + z.approx k % 3 ^ k) % 3 ^ k :=
            Nat.add_mod _ _ _
    _ = ((x.approx k + y.approx k) % 3 ^ k + z.approx k % 3 ^ k) % 3 ^ k := by rw [Nat.mod_mod]
    _ = ((x.approx k + y.approx k) + z.approx k) % 3 ^ k := (Nat.add_mod _ _ _).symm
    _ = (x.approx k + (y.approx k + z.approx k)) % 3 ^ k := by rw [Nat.add_assoc]
    _ = (x.approx k % 3 ^ k + (y.approx k + z.approx k) % 3 ^ k % 3 ^ k) % 3 ^ k := by
          rw [Nat.mod_mod]; exact Nat.add_mod _ _ _
    _ = (x.approx k + (y.approx k + z.approx k) % 3 ^ k) % 3 ^ k := (Nat.add_mod _ _ _).symm

theorem ThreeAdicInt.add_comm (x y : ThreeAdicInt) :
    ThreeAdicInt.add x y = ThreeAdicInt.add y x := by
  apply ThreeAdicInt.ext
  intro k
  simp only [ThreeAdicInt.add, Nat.add_comm]

theorem ThreeAdicInt.add_zero (x : ThreeAdicInt) :
    ThreeAdicInt.add x ThreeAdicInt.zero = x := by
  apply ThreeAdicInt.ext
  intro k
  simp only [ThreeAdicInt.add, ThreeAdicInt.zero, ThreeAdicInt.ofNat, Nat.zero_mod, Nat.add_zero]
  exact Nat.mod_eq_of_lt (x.bounded k)

theorem ThreeAdicInt.add_right_neg (x : ThreeAdicInt) :
    ThreeAdicInt.add x (ThreeAdicInt.neg x) = ThreeAdicInt.zero := by
  apply ThreeAdicInt.ext
  intro k
  simp only [ThreeAdicInt.add, ThreeAdicInt.neg, ThreeAdicInt.zero, ThreeAdicInt.ofNat, Nat.zero_mod]
  have hbk := x.bounded k
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsum : x.approx k + (3 ^ k - x.approx k) = 3 ^ k := by omega
  rw [hsum, Nat.mod_self]

theorem ThreeAdicInt.mul_assoc (x y z : ThreeAdicInt) :
    ThreeAdicInt.mul (ThreeAdicInt.mul x y) z = ThreeAdicInt.mul x (ThreeAdicInt.mul y z) := by
  apply ThreeAdicInt.ext
  intro k
  simp only [ThreeAdicInt.mul]
  calc
    ((x.approx k * y.approx k) % 3 ^ k * z.approx k) % 3 ^ k
        = ((x.approx k * y.approx k) % 3 ^ k % 3 ^ k * (z.approx k % 3 ^ k)) % 3 ^ k :=
            Nat.mul_mod _ _ _
    _ = ((x.approx k * y.approx k) % 3 ^ k * (z.approx k % 3 ^ k)) % 3 ^ k := by rw [Nat.mod_mod]
    _ = ((x.approx k * y.approx k) * z.approx k) % 3 ^ k := (Nat.mul_mod _ _ _).symm
    _ = (x.approx k * (y.approx k * z.approx k)) % 3 ^ k := by rw [Nat.mul_assoc]
    _ = (x.approx k % 3 ^ k * ((y.approx k * z.approx k) % 3 ^ k % 3 ^ k)) % 3 ^ k := by
          rw [Nat.mod_mod]; exact Nat.mul_mod _ _ _
    _ = (x.approx k * ((y.approx k * z.approx k) % 3 ^ k)) % 3 ^ k := (Nat.mul_mod _ _ _).symm

theorem ThreeAdicInt.mul_comm (x y : ThreeAdicInt) :
    ThreeAdicInt.mul x y = ThreeAdicInt.mul y x := by
  apply ThreeAdicInt.ext
  intro k
  simp only [ThreeAdicInt.mul, Nat.mul_comm]

theorem ThreeAdicInt.one_mul (x : ThreeAdicInt) :
    ThreeAdicInt.mul ThreeAdicInt.one x = x := by
  apply ThreeAdicInt.ext
  intro k
  simp only [ThreeAdicInt.mul, ThreeAdicInt.one, ThreeAdicInt.ofNat]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt (x.bounded k)]

theorem ThreeAdicInt.zero_mul (x : ThreeAdicInt) :
    ThreeAdicInt.mul ThreeAdicInt.zero x = ThreeAdicInt.zero := by
  apply ThreeAdicInt.ext
  intro k
  simp only [ThreeAdicInt.mul, ThreeAdicInt.zero, ThreeAdicInt.ofNat, Nat.zero_mod, Nat.zero_mul]

theorem ThreeAdicInt.mul_add (x y z : ThreeAdicInt) :
    ThreeAdicInt.mul x (ThreeAdicInt.add y z) =
      ThreeAdicInt.add (ThreeAdicInt.mul x y) (ThreeAdicInt.mul x z) := by
  apply ThreeAdicInt.ext
  intro k
  simp only [ThreeAdicInt.mul, ThreeAdicInt.add]
  calc
    (x.approx k * ((y.approx k + z.approx k) % 3 ^ k)) % 3 ^ k
        = (x.approx k % 3 ^ k * ((y.approx k + z.approx k) % 3 ^ k % 3 ^ k)) % 3 ^ k :=
            Nat.mul_mod _ _ _
    _ = (x.approx k % 3 ^ k * ((y.approx k + z.approx k) % 3 ^ k)) % 3 ^ k := by rw [Nat.mod_mod]
    _ = (x.approx k * (y.approx k + z.approx k)) % 3 ^ k := (Nat.mul_mod _ _ _).symm
    _ = (x.approx k * y.approx k + x.approx k * z.approx k) % 3 ^ k := by rw [Nat.mul_add]
    _ = ((x.approx k * y.approx k) % 3 ^ k + (x.approx k * z.approx k) % 3 ^ k) % 3 ^ k :=
          Nat.add_mod _ _ _

theorem ThreeAdicInt.ofNat_injective (m n : Nat)
    (h : ThreeAdicInt.ofNat m = ThreeAdicInt.ofNat n) : m = n := by
  let k := Nat.max m n + 1
  have hk := congrArg (fun z : ThreeAdicInt => z.approx k) h
  simp only [ThreeAdicInt.ofNat] at hk
  have hm : m < 3 ^ k := Nat.lt_trans (Nat.lt_succ_of_le (Nat.le_max_left m n)) (three_pow_gt_self_27b k)
  have hn : n < 3 ^ k := Nat.lt_trans (Nat.lt_succ_of_le (Nat.le_max_right m n)) (three_pow_gt_self_27b k)
  rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at hk
  exact hk

/-! ### Section 2: Profinite Commutative Ring `SixAdicInt` (`ℤ₆`) -/

/-- Profinite `6`-adic ring `ℤ₆ = lim← ℤ/6^kℤ`. -/
structure SixAdicInt where
  approx : Nat → Nat
  bounded : ∀ k, approx k < 6 ^ k
  coherent : ∀ k, approx (k + 1) % 6 ^ k = approx k

theorem SixAdicInt.ext {x y : SixAdicInt} (h : ∀ k, x.approx k = y.approx k) : x = y := by
  cases x with
  | mk ax bx cx =>
    cases y with
    | mk ay by_ cy =>
      have hfn : ax = ay := funext h
      subst hfn
      rfl

def SixAdicInt.ofNat (n : Nat) : SixAdicInt where
  approx k := n % 6 ^ k
  bounded k := Nat.mod_lt n (Nat.pow_pos (by decide))
  coherent k := mod_pow_succ_6_27b n k

def SixAdicInt.zero : SixAdicInt := SixAdicInt.ofNat 0
def SixAdicInt.one : SixAdicInt := SixAdicInt.ofNat 1

def SixAdicInt.add (x y : SixAdicInt) : SixAdicInt where
  approx k := (x.approx k + y.approx k) % 6 ^ k
  bounded k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  coherent k := by
    have hd : 6 ^ k ∣ 6 ^ (k + 1) := ⟨6, Nat.pow_succ 6 k⟩
    rw [Nat.mod_mod_of_dvd _ hd]
    calc
      (x.approx (k + 1) + y.approx (k + 1)) % 6 ^ k
          = (x.approx (k + 1) % 6 ^ k + y.approx (k + 1) % 6 ^ k) % 6 ^ k := Nat.add_mod _ _ _
      _ = (x.approx k + y.approx k) % 6 ^ k := by rw [x.coherent k, y.coherent k]

def SixAdicInt.neg (x : SixAdicInt) : SixAdicInt where
  approx k := (6 ^ k - x.approx k) % 6 ^ k
  bounded k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  coherent k := by
    have hb1 := x.bounded (k + 1)
    have hbk := x.bounded k
    have hcoh := x.coherent k
    have hpow : 6 ^ (k + 1) = 6 * 6 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [mod_pow_succ_6_27b]
    obtain ⟨q, hq_lt6, hdm⟩ :
        ∃ q, q < 6 ∧ x.approx (k + 1) = 6 ^ k * q + x.approx k := by
      refine ⟨x.approx (k + 1) / 6 ^ k, ?_, ?_⟩
      · apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_comm (6 ^ k) 6, ← hpow]
        exact hb1
      · have hm := Nat.div_add_mod (x.approx (k + 1)) (6 ^ k)
        rw [hcoh] at hm
        exact hm.symm
    have hsub : 6 ^ (k + 1) - x.approx (k + 1) =
        6 ^ k * (5 - q) + (6 ^ k - x.approx k) := by
      rw [hpow, hdm]
      rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 by omega) with
        hq | hq | hq | hq | hq | hq <;> rw [hq] <;> omega
    rw [hsub, Nat.mul_add_mod]

def SixAdicInt.mul (x y : SixAdicInt) : SixAdicInt where
  approx k := (x.approx k * y.approx k) % 6 ^ k
  bounded k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  coherent k := by
    have hd : 6 ^ k ∣ 6 ^ (k + 1) := ⟨6, Nat.pow_succ 6 k⟩
    rw [Nat.mod_mod_of_dvd _ hd]
    calc
      (x.approx (k + 1) * y.approx (k + 1)) % 6 ^ k
          = (x.approx (k + 1) % 6 ^ k * (y.approx (k + 1) % 6 ^ k)) % 6 ^ k := Nat.mul_mod _ _ _
      _ = (x.approx k * y.approx k) % 6 ^ k := by rw [x.coherent k, y.coherent k]

theorem SixAdicInt.add_assoc (x y z : SixAdicInt) :
    SixAdicInt.add (SixAdicInt.add x y) z = SixAdicInt.add x (SixAdicInt.add y z) := by
  apply SixAdicInt.ext
  intro k
  simp only [SixAdicInt.add]
  calc
    ((x.approx k + y.approx k) % 6 ^ k + z.approx k) % 6 ^ k
        = ((x.approx k + y.approx k) % 6 ^ k % 6 ^ k + z.approx k % 6 ^ k) % 6 ^ k :=
            Nat.add_mod _ _ _
    _ = ((x.approx k + y.approx k) % 6 ^ k + z.approx k % 6 ^ k) % 6 ^ k := by rw [Nat.mod_mod]
    _ = ((x.approx k + y.approx k) + z.approx k) % 6 ^ k := (Nat.add_mod _ _ _).symm
    _ = (x.approx k + (y.approx k + z.approx k)) % 6 ^ k := by rw [Nat.add_assoc]
    _ = (x.approx k % 6 ^ k + (y.approx k + z.approx k) % 6 ^ k % 6 ^ k) % 6 ^ k := by
          rw [Nat.mod_mod]; exact Nat.add_mod _ _ _
    _ = (x.approx k + (y.approx k + z.approx k) % 6 ^ k) % 6 ^ k := (Nat.add_mod _ _ _).symm

theorem SixAdicInt.add_comm (x y : SixAdicInt) :
    SixAdicInt.add x y = SixAdicInt.add y x := by
  apply SixAdicInt.ext
  intro k
  simp only [SixAdicInt.add, Nat.add_comm]

theorem SixAdicInt.add_zero (x : SixAdicInt) :
    SixAdicInt.add x SixAdicInt.zero = x := by
  apply SixAdicInt.ext
  intro k
  simp only [SixAdicInt.add, SixAdicInt.zero, SixAdicInt.ofNat, Nat.zero_mod, Nat.add_zero]
  exact Nat.mod_eq_of_lt (x.bounded k)

theorem SixAdicInt.add_right_neg (x : SixAdicInt) :
    SixAdicInt.add x (SixAdicInt.neg x) = SixAdicInt.zero := by
  apply SixAdicInt.ext
  intro k
  simp only [SixAdicInt.add, SixAdicInt.neg, SixAdicInt.zero, SixAdicInt.ofNat, Nat.zero_mod]
  have hbk := x.bounded k
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsum : x.approx k + (6 ^ k - x.approx k) = 6 ^ k := by omega
  rw [hsum, Nat.mod_self]

theorem SixAdicInt.mul_assoc (x y z : SixAdicInt) :
    SixAdicInt.mul (SixAdicInt.mul x y) z = SixAdicInt.mul x (SixAdicInt.mul y z) := by
  apply SixAdicInt.ext
  intro k
  simp only [SixAdicInt.mul]
  calc
    ((x.approx k * y.approx k) % 6 ^ k * z.approx k) % 6 ^ k
        = ((x.approx k * y.approx k) % 6 ^ k % 6 ^ k * (z.approx k % 6 ^ k)) % 6 ^ k :=
            Nat.mul_mod _ _ _
    _ = ((x.approx k * y.approx k) % 6 ^ k * (z.approx k % 6 ^ k)) % 6 ^ k := by rw [Nat.mod_mod]
    _ = ((x.approx k * y.approx k) * z.approx k) % 6 ^ k := (Nat.mul_mod _ _ _).symm
    _ = (x.approx k * (y.approx k * z.approx k)) % 6 ^ k := by rw [Nat.mul_assoc]
    _ = (x.approx k % 6 ^ k * ((y.approx k * z.approx k) % 6 ^ k % 6 ^ k)) % 6 ^ k := by
          rw [Nat.mod_mod]; exact Nat.mul_mod _ _ _
    _ = (x.approx k * ((y.approx k * z.approx k) % 6 ^ k)) % 6 ^ k := (Nat.mul_mod _ _ _).symm

theorem SixAdicInt.mul_comm (x y : SixAdicInt) :
    SixAdicInt.mul x y = SixAdicInt.mul y x := by
  apply SixAdicInt.ext
  intro k
  simp only [SixAdicInt.mul, Nat.mul_comm]

theorem SixAdicInt.one_mul (x : SixAdicInt) :
    SixAdicInt.mul SixAdicInt.one x = x := by
  apply SixAdicInt.ext
  intro k
  simp only [SixAdicInt.mul, SixAdicInt.one, SixAdicInt.ofNat]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt (x.bounded k)]

theorem SixAdicInt.mul_add (x y z : SixAdicInt) :
    SixAdicInt.mul x (SixAdicInt.add y z) =
      SixAdicInt.add (SixAdicInt.mul x y) (SixAdicInt.mul x z) := by
  apply SixAdicInt.ext
  intro k
  simp only [SixAdicInt.mul, SixAdicInt.add]
  calc
    (x.approx k * ((y.approx k + z.approx k) % 6 ^ k)) % 6 ^ k
        = (x.approx k % 6 ^ k * ((y.approx k + z.approx k) % 6 ^ k % 6 ^ k)) % 6 ^ k :=
            Nat.mul_mod _ _ _
    _ = (x.approx k % 6 ^ k * ((y.approx k + z.approx k) % 6 ^ k)) % 6 ^ k := by rw [Nat.mod_mod]
    _ = (x.approx k * (y.approx k + z.approx k)) % 6 ^ k := (Nat.mul_mod _ _ _).symm
    _ = (x.approx k * y.approx k + x.approx k * z.approx k) % 6 ^ k := by rw [Nat.mul_add]
    _ = ((x.approx k * y.approx k) % 6 ^ k + (x.approx k * z.approx k) % 6 ^ k) % 6 ^ k :=
          Nat.add_mod _ _ _

theorem SixAdicInt.ofNat_mul (a b : Nat) :
    SixAdicInt.ofNat (a * b) = SixAdicInt.mul (SixAdicInt.ofNat a) (SixAdicInt.ofNat b) := by
  apply SixAdicInt.ext
  intro k
  simp only [SixAdicInt.ofNat, SixAdicInt.mul]
  exact Nat.mul_mod a b (6 ^ k)

theorem SixAdicInt.ofNat_injective (m n : Nat)
    (h : SixAdicInt.ofNat m = SixAdicInt.ofNat n) : m = n := by
  let k := Nat.max m n + 1
  have hk := congrArg (fun z : SixAdicInt => z.approx k) h
  simp only [SixAdicInt.ofNat] at hk
  have hm : m < 6 ^ k := Nat.lt_trans (Nat.lt_succ_of_le (Nat.le_max_left m n)) (six_pow_gt_self_27b k)
  have hn : n < 6 ^ k := Nat.lt_trans (Nat.lt_succ_of_le (Nat.le_max_right m n)) (six_pow_gt_self_27b k)
  rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at hk
  exact hk

/-! ### Section 3: Garner CRT Ring Isomorphism `ℤ₆ ≃+* ℤ₂ × ℤ₃` -/

/-- Canonical projection `ℤ₆ → ℤ₂ × ℤ₃`. -/
def SixAdicInt.toAdelicRing (z : SixAdicInt) : TwoAdicInt × ThreeAdicInt :=
  let u2 : TwoAdicInt :=
    { approx := fun k => z.approx k % 2 ^ k
      bounded := fun k => Nat.mod_lt _ (Nat.pow_pos (by decide))
      coherent := fun k => by
        have h62 : 2 ^ k ∣ 6 ^ k := ⟨3 ^ k, six_pow_eq_27b k⟩
        have hd2 : 2 ^ k ∣ 2 ^ (k + 1) := ⟨2, Nat.pow_succ 2 k⟩
        calc
          (z.approx (k + 1) % 2 ^ (k + 1)) % 2 ^ k
              = z.approx (k + 1) % 2 ^ k := Nat.mod_mod_of_dvd _ hd2
          _ = (z.approx (k + 1) % 6 ^ k) % 2 ^ k := (Nat.mod_mod_of_dvd _ h62).symm
          _ = z.approx k % 2 ^ k := by rw [z.coherent k] }
  let u3 : ThreeAdicInt :=
    { approx := fun k => z.approx k % 3 ^ k
      bounded := fun k => Nat.mod_lt _ (Nat.pow_pos (by decide))
      coherent := fun k => by
        have h63 : 3 ^ k ∣ 6 ^ k := ⟨2 ^ k, by rw [six_pow_eq_27b, Nat.mul_comm]⟩
        have hd3 : 3 ^ k ∣ 3 ^ (k + 1) := ⟨3, Nat.pow_succ 3 k⟩
        calc
          (z.approx (k + 1) % 3 ^ (k + 1)) % 3 ^ k
              = z.approx (k + 1) % 3 ^ k := Nat.mod_mod_of_dvd _ hd3
          _ = (z.approx (k + 1) % 6 ^ k) % 3 ^ k := (Nat.mod_mod_of_dvd _ h63).symm
          _ = z.approx k % 3 ^ k := by rw [z.coherent k] }
  (u2, u3)

/-- Explicit Garner CRT reconstruction `ℤ₂ × ℤ₃ → ℤ₆`. -/
def SixAdicInt.ofAdelicRing (p : TwoAdicInt × ThreeAdicInt) : SixAdicInt where
  approx k := crtLift6Pow k (p.1.approx k) (p.2.approx k)
  bounded k := (crt_mod_six_pow k (p.1.approx k) (p.2.approx k)).1
  coherent k := by
    have h1 := crt_mod_six_pow (k + 1) (p.1.approx (k + 1)) (p.2.approx (k + 1))
    have hk := crt_mod_six_pow k (p.1.approx k) (p.2.approx k)
    have h2_eq :
        crtLift6Pow (k + 1) (p.1.approx (k + 1)) (p.2.approx (k + 1)) % 2 ^ k =
          crtLift6Pow k (p.1.approx k) (p.2.approx k) % 2 ^ k := by
      have hd2 : 2 ^ k ∣ 2 ^ (k + 1) := ⟨2, Nat.pow_succ 2 k⟩
      calc
        crtLift6Pow (k + 1) (p.1.approx (k + 1)) (p.2.approx (k + 1)) % 2 ^ k
            = (crtLift6Pow (k + 1) (p.1.approx (k + 1)) (p.2.approx (k + 1)) % 2 ^ (k + 1)) % 2 ^ k :=
                (Nat.mod_mod_of_dvd _ hd2).symm
        _ = p.1.approx (k + 1) % 2 ^ k := by rw [h1.2.1, Nat.mod_mod_of_dvd _ hd2]
        _ = p.1.approx k % 2 ^ k := by
            rw [p.1.coherent k]
            exact (Nat.mod_eq_of_lt (p.1.bounded k)).symm
        _ = crtLift6Pow k (p.1.approx k) (p.2.approx k) % 2 ^ k := hk.2.1.symm
    have h3_eq :
        crtLift6Pow (k + 1) (p.1.approx (k + 1)) (p.2.approx (k + 1)) % 3 ^ k =
          crtLift6Pow k (p.1.approx k) (p.2.approx k) % 3 ^ k := by
      have hd3 : 3 ^ k ∣ 3 ^ (k + 1) := ⟨3, Nat.pow_succ 3 k⟩
      calc
        crtLift6Pow (k + 1) (p.1.approx (k + 1)) (p.2.approx (k + 1)) % 3 ^ k
            = (crtLift6Pow (k + 1) (p.1.approx (k + 1)) (p.2.approx (k + 1)) % 3 ^ (k + 1)) % 3 ^ k :=
                (Nat.mod_mod_of_dvd _ hd3).symm
        _ = p.2.approx (k + 1) % 3 ^ k := by rw [h1.2.2, Nat.mod_mod_of_dvd _ hd3]
        _ = p.2.approx k % 3 ^ k := by
            rw [p.2.coherent k]
            exact (Nat.mod_eq_of_lt (p.2.bounded k)).symm
        _ = crtLift6Pow k (p.1.approx k) (p.2.approx k) % 3 ^ k := hk.2.2.symm
    have huniq := crt_unique_mod_six_pow k _ _ h2_eq h3_eq
    rw [Nat.mod_eq_of_lt hk.1] at huniq
    exact huniq

theorem SixAdicInt.ofAdelicRing_toAdelicRing (z : SixAdicInt) :
    SixAdicInt.ofAdelicRing (SixAdicInt.toAdelicRing z) = z := by
  apply SixAdicInt.ext
  intro k
  have hc := crt_mod_six_pow k ((SixAdicInt.toAdelicRing z).1.approx k)
    ((SixAdicInt.toAdelicRing z).2.approx k)
  have h2_eq :
      crtLift6Pow k ((SixAdicInt.toAdelicRing z).1.approx k)
          ((SixAdicInt.toAdelicRing z).2.approx k) % 2 ^ k =
        z.approx k % 2 ^ k := by
    rw [hc.2.1]
    simp [SixAdicInt.toAdelicRing]
  have h3_eq :
      crtLift6Pow k ((SixAdicInt.toAdelicRing z).1.approx k)
          ((SixAdicInt.toAdelicRing z).2.approx k) % 3 ^ k =
        z.approx k % 3 ^ k := by
    rw [hc.2.2]
    simp [SixAdicInt.toAdelicRing]
  have huniq := crt_unique_mod_six_pow k _ _ h2_eq h3_eq
  rw [Nat.mod_eq_of_lt hc.1, Nat.mod_eq_of_lt (z.bounded k)] at huniq
  exact huniq

theorem SixAdicInt.toAdelicRing_ofAdelicRing (p : TwoAdicInt × ThreeAdicInt) :
    SixAdicInt.toAdelicRing (SixAdicInt.ofAdelicRing p) = p := by
  rcases p with ⟨u2, u3⟩
  apply Prod.ext
  · apply TwoAdicInt.ext
    intro k
    have hc := (crt_mod_six_pow k (u2.approx k) (u3.approx k)).2.1
    change crtLift6Pow k (u2.approx k) (u3.approx k) % 2 ^ k = u2.approx k
    rw [hc, Nat.mod_eq_of_lt (u2.bounded k)]
  · apply ThreeAdicInt.ext
    intro k
    have hc := (crt_mod_six_pow k (u2.approx k) (u3.approx k)).2.2
    change crtLift6Pow k (u2.approx k) (u3.approx k) % 3 ^ k = u3.approx k
    rw [hc, Nat.mod_eq_of_lt (u3.bounded k)]

theorem SixAdicInt.toAdelicRing_add (x y : SixAdicInt) :
    SixAdicInt.toAdelicRing (SixAdicInt.add x y) =
      (add2Adic (SixAdicInt.toAdelicRing x).1 (SixAdicInt.toAdelicRing y).1,
       ThreeAdicInt.add (SixAdicInt.toAdelicRing x).2 (SixAdicInt.toAdelicRing y).2) := by
  apply Prod.ext
  · apply TwoAdicInt.ext
    intro k
    have h62 : 2 ^ k ∣ 6 ^ k := ⟨3 ^ k, six_pow_eq_27b k⟩
    change ((x.approx k + y.approx k) % 6 ^ k) % 2 ^ k =
      ((x.approx k % 2 ^ k) + (y.approx k % 2 ^ k)) % 2 ^ k
    rw [Nat.mod_mod_of_dvd _ h62, Nat.add_mod]
  · apply ThreeAdicInt.ext
    intro k
    have h63 : 3 ^ k ∣ 6 ^ k := ⟨2 ^ k, by rw [six_pow_eq_27b, Nat.mul_comm]⟩
    change ((x.approx k + y.approx k) % 6 ^ k) % 3 ^ k =
      ((x.approx k % 3 ^ k) + (y.approx k % 3 ^ k)) % 3 ^ k
    rw [Nat.mod_mod_of_dvd _ h63, Nat.add_mod]

theorem SixAdicInt.toAdelicRing_mul (x y : SixAdicInt) :
    SixAdicInt.toAdelicRing (SixAdicInt.mul x y) =
      (mul2Adic (SixAdicInt.toAdelicRing x).1 (SixAdicInt.toAdelicRing y).1,
       ThreeAdicInt.mul (SixAdicInt.toAdelicRing x).2 (SixAdicInt.toAdelicRing y).2) := by
  apply Prod.ext
  · apply TwoAdicInt.ext
    intro k
    have h62 : 2 ^ k ∣ 6 ^ k := ⟨3 ^ k, six_pow_eq_27b k⟩
    change ((x.approx k * y.approx k) % 6 ^ k) % 2 ^ k =
      ((x.approx k % 2 ^ k) * (y.approx k % 2 ^ k)) % 2 ^ k
    rw [Nat.mod_mod_of_dvd _ h62, Nat.mul_mod]
  · apply ThreeAdicInt.ext
    intro k
    have h63 : 3 ^ k ∣ 6 ^ k := ⟨2 ^ k, by rw [six_pow_eq_27b, Nat.mul_comm]⟩
    change ((x.approx k * y.approx k) % 6 ^ k) % 3 ^ k =
      ((x.approx k % 3 ^ k) * (y.approx k % 3 ^ k)) % 3 ^ k
    rw [Nat.mod_mod_of_dvd _ h63, Nat.mul_mod]

private theorem toAdelicRing_injective_27b {x y : SixAdicInt}
    (h : SixAdicInt.toAdelicRing x = SixAdicInt.toAdelicRing y) : x = y := by
  calc
    x = SixAdicInt.ofAdelicRing (SixAdicInt.toAdelicRing x) :=
          (SixAdicInt.ofAdelicRing_toAdelicRing x).symm
    _ = SixAdicInt.ofAdelicRing (SixAdicInt.toAdelicRing y) := by rw [h]
    _ = y := SixAdicInt.ofAdelicRing_toAdelicRing y

private theorem toAdelicRing_zero_27b :
    SixAdicInt.toAdelicRing SixAdicInt.zero = (zero2Adic, ThreeAdicInt.zero) := by
  apply Prod.ext
  · apply TwoAdicInt.ext; intro k; simp [SixAdicInt.toAdelicRing, SixAdicInt.zero, SixAdicInt.ofNat, zero2Adic, TwoAdicInt.ofNat]
  · apply ThreeAdicInt.ext; intro k; simp [SixAdicInt.toAdelicRing, SixAdicInt.zero, SixAdicInt.ofNat, ThreeAdicInt.zero, ThreeAdicInt.ofNat]

private theorem toAdelicRing_one_27b :
    SixAdicInt.toAdelicRing SixAdicInt.one = (one2Adic, ThreeAdicInt.one) := by
  apply Prod.ext
  · apply TwoAdicInt.ext
    intro k
    have h62 : 2 ^ k ∣ 6 ^ k := ⟨3 ^ k, six_pow_eq_27b k⟩
    change (1 % 6 ^ k) % 2 ^ k = 1 % 2 ^ k
    exact Nat.mod_mod_of_dvd 1 h62
  · apply ThreeAdicInt.ext
    intro k
    have h63 : 3 ^ k ∣ 6 ^ k := ⟨2 ^ k, by rw [six_pow_eq_27b, Nat.mul_comm]⟩
    change (1 % 6 ^ k) % 3 ^ k = 1 % 3 ^ k
    exact Nat.mod_mod_of_dvd 1 h63

/-! ### Section 4: Orthogonal Idempotent Decomposition `ℤ₆ = e₂ℤ₆ ⊕ e₃ℤ₆` -/

/-- Orthogonal idempotent `e₂ = (1, 0) ∈ ℤ₂ × ℤ₃ ≃ ℤ₆` (`e₂ ≡ 1 (mod 2^k)`, `e₂ ≡ 0 (mod 3^k)`). -/
def SixAdicInt.idem2 : SixAdicInt :=
  SixAdicInt.ofAdelicRing (one2Adic, ThreeAdicInt.zero)

/-- Orthogonal idempotent `e₃ = (0, 1) ∈ ℤ₂ × ℤ₃ ≃ ℤ₆` (`e₃ ≡ 0 (mod 2^k)`, `e₃ ≡ 1 (mod 3^k)`). -/
def SixAdicInt.idem3 : SixAdicInt :=
  SixAdicInt.ofAdelicRing (zero2Adic, ThreeAdicInt.one)

/-- Orthogonal Idempotent Ring Decomposition (`ℤ₆ = e₂ℤ₆ ⊕ e₃ℤ₆`):
    `e₂ ≠ 0`, `e₃ ≠ 0`, `e₂ + e₃ = 1`, `e₂² = e₂`, `e₃² = e₃`, and `e₂·e₃ = 0`. -/
theorem SixAdicInt.idem_orthogonal_splitting :
    SixAdicInt.idem2 ≠ SixAdicInt.zero ∧
    SixAdicInt.idem3 ≠ SixAdicInt.zero ∧
    SixAdicInt.add SixAdicInt.idem2 SixAdicInt.idem3 = SixAdicInt.one ∧
    SixAdicInt.mul SixAdicInt.idem2 SixAdicInt.idem2 = SixAdicInt.idem2 ∧
    SixAdicInt.mul SixAdicInt.idem3 SixAdicInt.idem3 = SixAdicInt.idem3 ∧
    SixAdicInt.mul SixAdicInt.idem2 SixAdicInt.idem3 = SixAdicInt.zero := by
  have he2 : SixAdicInt.toAdelicRing SixAdicInt.idem2 = (one2Adic, ThreeAdicInt.zero) :=
    SixAdicInt.toAdelicRing_ofAdelicRing _
  have he3 : SixAdicInt.toAdelicRing SixAdicInt.idem3 = (zero2Adic, ThreeAdicInt.one) :=
    SixAdicInt.toAdelicRing_ofAdelicRing _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun z => (SixAdicInt.toAdelicRing z).1.approx 1) h
    rw [he2, toAdelicRing_zero_27b] at h1
    simp [one2Adic, zero2Adic, TwoAdicInt.ofNat] at h1
  · intro h
    have h1 := congrArg (fun z => (SixAdicInt.toAdelicRing z).2.approx 1) h
    rw [he3, toAdelicRing_zero_27b] at h1
    simp [ThreeAdicInt.one, ThreeAdicInt.zero, ThreeAdicInt.ofNat] at h1
  · apply toAdelicRing_injective_27b
    rw [SixAdicInt.toAdelicRing_add, he2, he3, toAdelicRing_one_27b]
    apply Prod.ext
    · dsimp only
      exact add2Adic_zero_right one2Adic
    · dsimp only
      rw [ThreeAdicInt.add_comm, ThreeAdicInt.add_zero]
  · apply toAdelicRing_injective_27b
    rw [SixAdicInt.toAdelicRing_mul, he2]
    apply Prod.ext
    · dsimp only
      exact one2Adic_mul one2Adic
    · dsimp only
      exact ThreeAdicInt.zero_mul ThreeAdicInt.zero
  · apply toAdelicRing_injective_27b
    rw [SixAdicInt.toAdelicRing_mul, he3]
    apply Prod.ext
    · dsimp only
      apply TwoAdicInt.ext; intro k; simp [mul2Adic, zero2Adic, TwoAdicInt.ofNat]
    · dsimp only
      exact ThreeAdicInt.one_mul ThreeAdicInt.one
  · apply toAdelicRing_injective_27b
    rw [SixAdicInt.toAdelicRing_mul, he2, he3, toAdelicRing_zero_27b]
    apply Prod.ext
    · dsimp only
      rw [mul2Adic_comm]; apply TwoAdicInt.ext; intro k; simp [mul2Adic, zero2Adic, TwoAdicInt.ofNat]
    · dsimp only
      exact ThreeAdicInt.zero_mul ThreeAdicInt.one

/-! ### Section 5: Canonical Unit Embedding `(ℤ₆)ˣ ↪ ℤ₆` & Unique Lorenz Cycle Fixed Point -/

/-- Canonical embedding `(ℤ₆)ˣ ↪ ℤ₆`. -/
def SixAdicUnit.toSixAdicInt (u : SixAdicUnit) : SixAdicInt where
  approx k := match k with
    | 0 => 0
    | k' + 1 => u.approx k'
  bounded k := match k with
    | 0 => Nat.zero_lt_one
    | k' + 1 => u.bounded k'
  coherent k := match k with
    | 0 => by simp [Nat.mod_one]
    | k' + 1 => u.coherent k'

theorem SixAdicUnit.toSixAdicInt_one :
    SixAdicUnit.toSixAdicInt SixAdicUnit.one = SixAdicInt.one := by
  apply SixAdicInt.ext
  intro k
  cases k with
  | zero => simp [SixAdicUnit.toSixAdicInt, SixAdicInt.one, SixAdicInt.ofNat]
  | succ k' =>
    have hc := crt_mod_six_pow (k' + 1) (TwoAdicUnit.one.val.approx (k' + 1)) (ThreeAdicUnit.one.approx k')
    have h2 : (SixAdicUnit.one.approx k') % 2 ^ (k' + 1) = 1 % 2 ^ (k' + 1) := by
      change crtLift6Pow (k' + 1) (TwoAdicUnit.one.val.approx (k' + 1)) (ThreeAdicUnit.one.approx k') % 2 ^ (k' + 1) =
        1 % 2 ^ (k' + 1)
      rw [hc.2.1]
      simp [TwoAdicUnit.one, one2Adic, TwoAdicInt.ofNat]
    have h3 : (SixAdicUnit.one.approx k') % 3 ^ (k' + 1) = 1 % 3 ^ (k' + 1) := by
      change crtLift6Pow (k' + 1) (TwoAdicUnit.one.val.approx (k' + 1)) (ThreeAdicUnit.one.approx k') % 3 ^ (k' + 1) =
        1 % 3 ^ (k' + 1)
      rw [hc.2.2]
      simp [ThreeAdicUnit.one, ThreeAdicUnit.ofCoprime3]
    have huniq := crt_unique_mod_six_pow (k' + 1) _ _ h2 h3
    rw [Nat.mod_eq_of_lt (SixAdicUnit.one.bounded k')] at huniq
    exact huniq

theorem SixAdicUnit.toSixAdicInt_mul (x y : SixAdicUnit) :
    SixAdicUnit.toSixAdicInt (SixAdicUnit.mul x y) =
      SixAdicInt.mul (SixAdicUnit.toSixAdicInt x) (SixAdicUnit.toSixAdicInt y) := by
  apply SixAdicInt.ext
  intro k
  cases k with
  | zero => simp [SixAdicUnit.toSixAdicInt, SixAdicInt.mul]
  | succ k' => rfl

theorem SixAdicUnit.ofCoprime6_toSixAdicInt (n : Nat) (hodd : n % 2 = 1) (h3 : n % 3 ≠ 0) :
    SixAdicUnit.toSixAdicInt (SixAdicUnit.ofCoprime6 n hodd h3) = SixAdicInt.ofNat n := by
  apply SixAdicInt.ext
  intro k
  cases k with
  | zero => simp [SixAdicUnit.toSixAdicInt, SixAdicInt.ofNat, Nat.mod_one]
  | succ k' => rfl

/-- Exact Unit Criterion in `ℤ₆`: an element `z ∈ ℤ₆` is invertible iff its first residue
    satisfies `2 ∤ z₁` and `3 ∤ z₁`. -/
theorem sixAdicInt_isUnit_iff_coprime6 (z : SixAdicInt) :
    (∃ w : SixAdicInt, SixAdicInt.mul z w = SixAdicInt.one) ↔
      (z.approx 1 % 2 = 1 ∧ z.approx 1 % 3 ≠ 0) := by
  constructor
  · rintro ⟨w, hw⟩
    have h1 := congrArg (fun t : SixAdicInt => t.approx 1) hw
    change (z.approx 1 * w.approx 1) % 6 ^ 1 = 1 % 6 ^ 1 at h1
    have h61 : (6 : Nat) ^ 1 = 6 := rfl
    rw [h61] at h1
    have hd2 : 2 ∣ 6 := ⟨3, by decide⟩
    have hd3 : 3 ∣ 6 := ⟨2, by decide⟩
    have hm2 := congrArg (· % 2) h1
    rw [Nat.mod_mod_of_dvd _ hd2, Nat.mul_mod] at hm2
    have hm3 := congrArg (· % 3) h1
    rw [Nat.mod_mod_of_dvd _ hd3, Nat.mul_mod] at hm3
    constructor
    · rcases Nat.mod_two_eq_zero_or_one (z.approx 1) with hz0 | hz1
      · rw [hz0, Nat.zero_mul, Nat.zero_mod] at hm2
        exact absurd hm2 (by decide)
      · exact hz1
    · intro hz0
      rw [hz0, Nat.zero_mul, Nat.zero_mod] at hm3
      exact absurd hm3 (by decide)
  · rintro ⟨hodd1, h3_1⟩
    have hcoh1 : ∀ m, z.approx (m + 1) % 6 = z.approx 1 := by
      intro m
      induction m with
      | zero =>
        rw [Nat.zero_add]
        exact Nat.mod_eq_of_lt (z.bounded 1)
      | succ m ih =>
        have hd6 : 6 ^ 1 ∣ 6 ^ (m + 1) := ⟨6 ^ m, by rw [Nat.pow_succ, Nat.mul_comm]⟩
        calc
          z.approx (m + 2) % 6 = (z.approx (m + 2) % 6 ^ (m + 1)) % 6 :=
            (Nat.mod_mod_of_dvd _ hd6).symm
          _ = z.approx (m + 1) % 6 := by rw [z.coherent (m + 1)]
          _ = z.approx 1 := ih
    let u : SixAdicUnit :=
      { approx := fun k => z.approx (k + 1)
        bounded := fun k => z.bounded (k + 1)
        odd := fun k => by
          have hd2 : 2 ∣ 6 := ⟨3, by decide⟩
          rw [← Nat.mod_mod_of_dvd (z.approx (k + 1)) hd2, hcoh1 k]
          exact hodd1
        coprime3 := fun k => by
          have hd3 : 3 ∣ 6 := ⟨2, by decide⟩
          rw [← Nat.mod_mod_of_dvd (z.approx (k + 1)) hd3, hcoh1 k]
          exact h3_1
        coherent := fun k => z.coherent (k + 1) }
    have hu_eq : u.toSixAdicInt = z := by
      apply SixAdicInt.ext
      intro k
      cases k with
      | zero => exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (z.bounded 0))).symm
      | succ k' => rfl
    refine ⟨(SixAdicUnit.inv u).toSixAdicInt, ?_⟩
    rw [← hu_eq, ← SixAdicUnit.toSixAdicInt_mul, SixAdicUnit.mul_right_inv,
        SixAdicUnit.toSixAdicInt_one]

private theorem two_pow_mod_two_27b (p : Nat) (hp : 1 ≤ p) : 2 ^ p % 2 = 0 := by
  have hsp : p = (p - 1) + 1 := by omega
  rw [hsp, Nat.pow_succ]
  omega

private theorem three_pow_mod_two_27b (o : Nat) : 3 ^ o % 2 = 1 := by
  induction o with
  | zero => decide
  | succ o ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem two_pow_mod_three_ne_zero_27b (p : Nat) : 2 ^ p % 3 ≠ 0 := by
  induction p with
  | zero => decide
  | succ p ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    have hm : 2 ^ p % 3 = 1 ∨ 2 ^ p % 3 = 2 := by omega
    rcases hm with h1 | h2 <;> simp [*]

private theorem three_pow_mod_three_27b (o : Nat) (ho : 1 ≤ o) : 3 ^ o % 3 = 0 := by
  have hsp : o = (o - 1) + 1 := by omega
  rw [hsp, Nat.pow_succ]
  omega

private theorem two_pow_sub_three_pow_coprime6_27b (p o : Nat) (hp : 1 ≤ p) (ho : 1 ≤ o)
    (hshrink : 3 ^ o < 2 ^ p) :
    (2 ^ p - 3 ^ o) % 2 = 1 ∧ (2 ^ p - 3 ^ o) % 3 ≠ 0 := by
  have h2_2 := two_pow_mod_two_27b p hp
  have h3_2 := three_pow_mod_two_27b o
  have h2_3 := two_pow_mod_three_ne_zero_27b p
  have h3_3 := three_pow_mod_three_27b o ho
  have heq : (2 ^ p - 3 ^ o) + 3 ^ o = 2 ^ p := Nat.sub_add_cancel (Nat.le_of_lt hshrink)
  constructor
  · omega
  · have hm3 := congrArg (· % 3) heq
    rw [Nat.add_mod, h3_3, Nat.add_zero, Nat.mod_mod] at hm3
    omega

/-- Unique `ℤ₆` Lorenz Cycle Solution `sixAdicLorenz p x0`:
    `(2^p - 3^o)⁻¹ * shortcutDrift p x0 ∈ ℤ₆`. -/
def sixAdicLorenz (p x0 : Nat) (hp : 1 ≤ p) (ho : 1 ≤ shortcutOddSteps p x0)
    (hshrink : 3 ^ shortcutOddSteps p x0 < 2 ^ p) : SixAdicInt :=
  let hcop := two_pow_sub_three_pow_coprime6_27b p (shortcutOddSteps p x0) hp ho hshrink
  let uInv := (SixAdicUnit.inv (SixAdicUnit.ofCoprime6 (2 ^ p - 3 ^ shortcutOddSteps p x0)
    hcop.1 hcop.2)).toSixAdicInt
  SixAdicInt.mul uInv (SixAdicInt.ofNat (shortcutDrift p x0))

/-- Global `ℤ₆` Lorenz Cycle Existence, Uniqueness, & Integrality Criterion:
    for any shrinking parity word (`1 ≤ o`, `3^o < 2^p`):
    1. `sixAdicLorenz p x0` solves `(2^p - 3^o) * z = shortcutDrift p x0` in `ℤ₆`;
    2. It is the UNIQUE solution in `ℤ₆`;
    3. Every `n : Nat` satisfies `(2^p - 3^o) * n = shortcutDrift p x0 ↔ SixAdicInt.ofNat n = sixAdicLorenz p x0`. -/
theorem sixAdic_lorenz_unique_solution (p x0 : Nat) (hp : 1 ≤ p)
    (ho : 1 ≤ shortcutOddSteps p x0) (hshrink : 3 ^ shortcutOddSteps p x0 < 2 ^ p) :
    SixAdicInt.mul (SixAdicInt.ofNat (2 ^ p - 3 ^ shortcutOddSteps p x0))
        (sixAdicLorenz p x0 hp ho hshrink) =
      SixAdicInt.ofNat (shortcutDrift p x0) ∧
    (∀ z : SixAdicInt,
      SixAdicInt.mul (SixAdicInt.ofNat (2 ^ p - 3 ^ shortcutOddSteps p x0)) z =
        SixAdicInt.ofNat (shortcutDrift p x0) →
      z = sixAdicLorenz p x0 hp ho hshrink) ∧
    (∀ n : Nat,
      (2 ^ p - 3 ^ shortcutOddSteps p x0) * n = shortcutDrift p x0 ↔
        SixAdicInt.ofNat n = sixAdicLorenz p x0 hp ho hshrink) := by
  let u := 2 ^ p - 3 ^ shortcutOddSteps p x0
  let d := shortcutDrift p x0
  have hcop := two_pow_sub_three_pow_coprime6_27b p (shortcutOddSteps p x0) hp ho hshrink
  let U : SixAdicUnit := SixAdicUnit.ofCoprime6 u hcop.1 hcop.2
  have hU_eq : U.toSixAdicInt = SixAdicInt.ofNat u :=
    SixAdicUnit.ofCoprime6_toSixAdicInt u hcop.1 hcop.2
  have hLR : SixAdicInt.mul (SixAdicInt.ofNat u) (SixAdicUnit.inv U).toSixAdicInt = SixAdicInt.one := by
    rw [← hU_eq, ← SixAdicUnit.toSixAdicInt_mul, SixAdicUnit.mul_right_inv, SixAdicUnit.toSixAdicInt_one]
  have hRL : SixAdicInt.mul (SixAdicUnit.inv U).toSixAdicInt (SixAdicInt.ofNat u) = SixAdicInt.one := by
    rw [SixAdicInt.mul_comm]
    exact hLR
  have hsol : SixAdicInt.mul (SixAdicInt.ofNat u) (sixAdicLorenz p x0 hp ho hshrink) =
      SixAdicInt.ofNat d := by
    change SixAdicInt.mul (SixAdicInt.ofNat u)
        (SixAdicInt.mul (SixAdicUnit.inv U).toSixAdicInt (SixAdicInt.ofNat d)) =
      SixAdicInt.ofNat d
    rw [← SixAdicInt.mul_assoc, hLR, SixAdicInt.one_mul]
  have huniq : ∀ z : SixAdicInt,
      SixAdicInt.mul (SixAdicInt.ofNat u) z = SixAdicInt.ofNat d →
      z = sixAdicLorenz p x0 hp ho hshrink := by
    intro z hz
    calc
      z = SixAdicInt.mul SixAdicInt.one z := (SixAdicInt.one_mul z).symm
      _ = SixAdicInt.mul (SixAdicInt.mul (SixAdicUnit.inv U).toSixAdicInt (SixAdicInt.ofNat u)) z := by
            rw [hRL]
      _ = SixAdicInt.mul (SixAdicUnit.inv U).toSixAdicInt (SixAdicInt.mul (SixAdicInt.ofNat u) z) :=
            SixAdicInt.mul_assoc _ _ _
      _ = SixAdicInt.mul (SixAdicUnit.inv U).toSixAdicInt (SixAdicInt.ofNat d) := by rw [hz]
      _ = sixAdicLorenz p x0 hp ho hshrink := rfl
  refine ⟨hsol, huniq, ?_⟩
  intro n
  constructor
  · intro heq
    apply huniq
    rw [← SixAdicInt.ofNat_mul, heq]
  · intro heq6
    apply SixAdicInt.ofNat_injective (u * n) d
    rw [SixAdicInt.ofNat_mul, heq6]
    exact hsol

end CollatzLean
