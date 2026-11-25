import CollatzLean.SixAdicRingBorelAction
import CollatzLean.LanglandsBridge

namespace CollatzLean

/-!
# Phase 28B: Complete `ℤ₆` Borel Semiring `SixAdicBorelMat`, Idempotent Splitting & `3`-Adic Annihilation

Combines Phase 27B (`SixAdicRingBorelAction.lean`: `ℤ₆ ≃+* ℤ₂ × ℤ₃` and `e₂, e₃` idempotents)
with Phase 7 (`LanglandsBridge.lean`: `BorelMat`):

1. **`SixAdicBorelMat`:** upper-triangular `2 × 2` Borel matrices `[[diag3, cocycle], [0, diag2]]`
   over the complete profinite ring `SixAdicInt` (`ℤ₆`), with associative multiplication and action
   `actVec` on `ℤ₆²`.
2. **Functorial Embedding (`SixAdicBorelMat.ofBorel_mul`, `sixAdicBorel_projective_collatz_orbit`):**
   lifts `BorelMat` homomorphically to `SixAdicBorelMat` and realizes Collatz trajectories on
   `(ofNat n, 1)` inside `ℤ₆²`.
3. **Orthogonal Idempotent Matrix Decomposition (`SixAdicBorelMat.idem_orthogonal_splitting`):**
   splits every `M : SixAdicBorelMat` into `e₂ · M ⊕ e₃ · M` over `ℤ₂ × ℤ₃`.
4. **Profinite `3`-Adic Annihilation (`sixAdicBorel_idem3_annihilates_diag3`):**
   once `m ≤ wordOddCount w`, scaling by the `3`-adic idempotent `e₃` annihilates `diag3`
   identically at `6^m` (`approx m = 0`).
5. **Global `ℤ₆` Lorenz Eigenvector (`sixAdic_lorenz_is_borel_eigenvector`):**
   proves `(sixAdicLorenz p x0, 1)` is an exact `2^p`-eigenvector in `ℤ₆²` for every shrinking word.
-/

private theorem sixAdicInt_ofNat_add_28b (a b : Nat) :
    SixAdicInt.ofNat (a + b) = SixAdicInt.add (SixAdicInt.ofNat a) (SixAdicInt.ofNat b) := by
  apply SixAdicInt.ext
  intro k
  simp only [SixAdicInt.ofNat, SixAdicInt.add]
  exact Nat.add_mod a b (6 ^ k)

private theorem sixAdicInt_zero_mul_28b (x : SixAdicInt) :
    SixAdicInt.mul SixAdicInt.zero x = SixAdicInt.zero := by
  apply SixAdicInt.ext
  intro k
  simp [SixAdicInt.mul, SixAdicInt.zero, SixAdicInt.ofNat]

private theorem sixAdicInt_mul_zero_28b (x : SixAdicInt) :
    SixAdicInt.mul x SixAdicInt.zero = SixAdicInt.zero := by
  rw [SixAdicInt.mul_comm]
  exact sixAdicInt_zero_mul_28b x

private theorem sixAdicInt_zero_add_28b (x : SixAdicInt) :
    SixAdicInt.add SixAdicInt.zero x = x := by
  rw [SixAdicInt.add_comm]
  exact SixAdicInt.add_zero x

private theorem sixAdicInt_add_mul_28b (x y z : SixAdicInt) :
    SixAdicInt.mul (SixAdicInt.add x y) z =
      SixAdicInt.add (SixAdicInt.mul x z) (SixAdicInt.mul y z) := by
  rw [SixAdicInt.mul_comm, SixAdicInt.mul_add, SixAdicInt.mul_comm z x, SixAdicInt.mul_comm z y]

/-- Upper-triangular `2 × 2` Borel matrix over the profinite commutative ring `ℤ₆`. -/
structure SixAdicBorelMat where
  diag3 : SixAdicInt
  cocycle : SixAdicInt
  diag2 : SixAdicInt

theorem SixAdicBorelMat.ext {A B : SixAdicBorelMat}
    (h3 : A.diag3 = B.diag3) (hc : A.cocycle = B.cocycle) (h2 : A.diag2 = B.diag2) :
    A = B := by
  cases A
  cases B
  simp only [mk.injEq]
  exact ⟨h3, hc, h2⟩

def SixAdicBorelMat.zero : SixAdicBorelMat :=
  ⟨SixAdicInt.zero, SixAdicInt.zero, SixAdicInt.zero⟩

def SixAdicBorelMat.id : SixAdicBorelMat :=
  ⟨SixAdicInt.one, SixAdicInt.zero, SixAdicInt.one⟩

def SixAdicBorelMat.add (A B : SixAdicBorelMat) : SixAdicBorelMat :=
  ⟨SixAdicInt.add A.diag3 B.diag3,
   SixAdicInt.add A.cocycle B.cocycle,
   SixAdicInt.add A.diag2 B.diag2⟩

def SixAdicBorelMat.mul (A B : SixAdicBorelMat) : SixAdicBorelMat :=
  ⟨SixAdicInt.mul A.diag3 B.diag3,
   SixAdicInt.add (SixAdicInt.mul A.diag3 B.cocycle) (SixAdicInt.mul A.cocycle B.diag2),
   SixAdicInt.mul A.diag2 B.diag2⟩

def SixAdicBorelMat.scale (s : SixAdicInt) (M : SixAdicBorelMat) : SixAdicBorelMat :=
  ⟨SixAdicInt.mul s M.diag3, SixAdicInt.mul s M.cocycle, SixAdicInt.mul s M.diag2⟩

def SixAdicBorelMat.actVec (M : SixAdicBorelMat) (v : SixAdicInt × SixAdicInt) :
    SixAdicInt × SixAdicInt :=
  (SixAdicInt.add (SixAdicInt.mul M.diag3 v.1) (SixAdicInt.mul M.cocycle v.2),
   SixAdicInt.mul M.diag2 v.2)

def SixAdicBorelMat.ofBorel (M : BorelMat) : SixAdicBorelMat :=
  ⟨SixAdicInt.ofNat M.diag3, SixAdicInt.ofNat M.cocycle, SixAdicInt.ofNat M.diag2⟩

theorem SixAdicBorelMat.ofBorel_id :
    SixAdicBorelMat.ofBorel BorelMat.id = SixAdicBorelMat.id :=
  rfl

/-- Homomorphic Embedding `BorelMat → SixAdicBorelMat` (`M₂(ℕ) ↪ M₂(ℤ₆)`). -/
theorem SixAdicBorelMat.ofBorel_mul (A B : BorelMat) :
    SixAdicBorelMat.ofBorel (BorelMat.mul A B) =
      SixAdicBorelMat.mul (SixAdicBorelMat.ofBorel A) (SixAdicBorelMat.ofBorel B) := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  simp only [SixAdicBorelMat.ofBorel, BorelMat.mul, SixAdicBorelMat.mul]
  apply SixAdicBorelMat.ext
  · exact SixAdicInt.ofNat_mul a3 b3
  · rw [sixAdicInt_ofNat_add_28b, SixAdicInt.ofNat_mul a3 bc, SixAdicInt.ofNat_mul ac b2]
  · exact SixAdicInt.ofNat_mul a2 b2

theorem SixAdicBorelMat.mul_assoc (A B C : SixAdicBorelMat) :
    SixAdicBorelMat.mul (SixAdicBorelMat.mul A B) C =
      SixAdicBorelMat.mul A (SixAdicBorelMat.mul B C) := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  rcases C with ⟨c3, cc, c2⟩
  simp only [SixAdicBorelMat.mul]
  apply SixAdicBorelMat.ext
  · exact SixAdicInt.mul_assoc a3 b3 c3
  · rw [sixAdicInt_add_mul_28b, SixAdicInt.mul_add, SixAdicInt.mul_assoc a3 b3 cc,
        SixAdicInt.mul_assoc a3 bc c2, SixAdicInt.mul_assoc ac b2 c2, SixAdicInt.add_assoc]
  · exact SixAdicInt.mul_assoc a2 b2 c2

theorem SixAdicBorelMat.actVec_mul (A B : SixAdicBorelMat) (v : SixAdicInt × SixAdicInt) :
    SixAdicBorelMat.actVec (SixAdicBorelMat.mul A B) v =
      SixAdicBorelMat.actVec A (SixAdicBorelMat.actVec B v) := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  rcases v with ⟨x, y⟩
  simp only [SixAdicBorelMat.mul, SixAdicBorelMat.actVec]
  apply Prod.ext
  · rw [sixAdicInt_add_mul_28b, SixAdicInt.mul_add, SixAdicInt.mul_assoc a3 b3 x,
        SixAdicInt.mul_assoc a3 bc y, SixAdicInt.mul_assoc ac b2 y, SixAdicInt.add_assoc]
  · exact SixAdicInt.mul_assoc a2 b2 y

/-- Projective `ℤ₆²` Collatz Orbit Bridge:
    acting on `(ofNat n, 1)` produces `(ofNat (2^e_k * T^k(n)), ofNat (2^e_k))`. -/
theorem sixAdicBorel_projective_collatz_orbit (k n : Nat) :
    SixAdicBorelMat.actVec (SixAdicBorelMat.ofBorel (wordToBorel (orbitWord k n)))
        (SixAdicInt.ofNat n, SixAdicInt.one) =
      (SixAdicInt.ofNat (2 ^ evenSteps k n * iterCollatz k n),
       SixAdicInt.ofNat (2 ^ evenSteps k n)) := by
  obtain ⟨he, ho, hc⟩ := orbitWord_counts k n
  rw [wordToBorel_eq_invariants, he, ho, hc]
  simp only [SixAdicBorelMat.ofBorel, SixAdicBorelMat.actVec]
  apply Prod.ext
  · have hmul1 : SixAdicInt.mul (SixAdicInt.ofNat (collatzDrift k n)) SixAdicInt.one =
        SixAdicInt.ofNat (collatzDrift k n) := by
      rw [SixAdicInt.mul_comm]
      exact SixAdicInt.one_mul _
    rw [hmul1, ← SixAdicInt.ofNat_mul, ← sixAdicInt_ofNat_add_28b, bohm_sontacchi_identity k n]
  · dsimp only
    rw [SixAdicInt.mul_comm]
    exact SixAdicInt.one_mul _

private theorem scale_idem_diag_28b (s t a b : SixAdicInt) :
    SixAdicInt.mul (SixAdicInt.mul s a) (SixAdicInt.mul t b) =
      SixAdicInt.mul (SixAdicInt.mul s t) (SixAdicInt.mul a b) := by
  rw [SixAdicInt.mul_assoc, ← SixAdicInt.mul_assoc a t b, SixAdicInt.mul_comm a t,
      SixAdicInt.mul_assoc t a b, ← SixAdicInt.mul_assoc s t]

/-- Orthogonal Idempotent Borel Decomposition (`M₂(ℤ₆) = e₂ M₂(ℤ₆) ⊕ e₃ M₂(ℤ₆)`):
    scaling by `idem2` and `idem3` orthogonally splits every `SixAdicBorelMat`. -/
theorem SixAdicBorelMat.idem_orthogonal_splitting (M : SixAdicBorelMat) :
    let M2 := SixAdicBorelMat.scale SixAdicInt.idem2 M
    let M3 := SixAdicBorelMat.scale SixAdicInt.idem3 M
    SixAdicBorelMat.add M2 M3 = M ∧
    SixAdicBorelMat.mul M2 M3 = SixAdicBorelMat.zero ∧
    SixAdicBorelMat.mul M3 M2 = SixAdicBorelMat.zero := by
  obtain ⟨_, _, hsum, _, _, h23⟩ := SixAdicInt.idem_orthogonal_splitting
  have h32 : SixAdicInt.mul SixAdicInt.idem3 SixAdicInt.idem2 = SixAdicInt.zero := by
    rw [SixAdicInt.mul_comm]
    exact h23
  rcases M with ⟨d3, c, d2⟩
  refine ⟨?_, ?_, ?_⟩
  · apply SixAdicBorelMat.ext <;>
    · dsimp only [SixAdicBorelMat.add, SixAdicBorelMat.scale]
      rw [← sixAdicInt_add_mul_28b, hsum, SixAdicInt.one_mul]
  · simp only [SixAdicBorelMat.mul, SixAdicBorelMat.scale, SixAdicBorelMat.zero]
    apply SixAdicBorelMat.ext
    · rw [scale_idem_diag_28b, h23, sixAdicInt_zero_mul_28b]
    · rw [scale_idem_diag_28b SixAdicInt.idem2 SixAdicInt.idem3 d3 c, h23, sixAdicInt_zero_mul_28b,
          scale_idem_diag_28b SixAdicInt.idem2 SixAdicInt.idem3 c d2, h23, sixAdicInt_zero_mul_28b,
          SixAdicInt.add_zero]
    · rw [scale_idem_diag_28b SixAdicInt.idem2 SixAdicInt.idem3 d2 d2, h23, sixAdicInt_zero_mul_28b]
  · simp only [SixAdicBorelMat.mul, SixAdicBorelMat.scale, SixAdicBorelMat.zero]
    apply SixAdicBorelMat.ext
    · rw [scale_idem_diag_28b, h32, sixAdicInt_zero_mul_28b]
    · rw [scale_idem_diag_28b SixAdicInt.idem3 SixAdicInt.idem2 d3 c, h32, sixAdicInt_zero_mul_28b,
          scale_idem_diag_28b SixAdicInt.idem3 SixAdicInt.idem2 c d2, h32, sixAdicInt_zero_mul_28b,
          SixAdicInt.add_zero]
    · rw [scale_idem_diag_28b SixAdicInt.idem3 SixAdicInt.idem2 d2 d2, h32, sixAdicInt_zero_mul_28b]

theorem SixAdicBorelMat.idem_scale_mul (A B : SixAdicBorelMat) :
    SixAdicBorelMat.mul (SixAdicBorelMat.scale SixAdicInt.idem2 A)
        (SixAdicBorelMat.scale SixAdicInt.idem2 B) =
      SixAdicBorelMat.scale SixAdicInt.idem2 (SixAdicBorelMat.mul A B) ∧
    SixAdicBorelMat.mul (SixAdicBorelMat.scale SixAdicInt.idem3 A)
        (SixAdicBorelMat.scale SixAdicInt.idem3 B) =
      SixAdicBorelMat.scale SixAdicInt.idem3 (SixAdicBorelMat.mul A B) := by
  obtain ⟨_, _, _, hid2, hid3, _⟩ := SixAdicInt.idem_orthogonal_splitting
  have aux : ∀ e : SixAdicInt, SixAdicInt.mul e e = e →
      SixAdicBorelMat.mul (SixAdicBorelMat.scale e A) (SixAdicBorelMat.scale e B) =
        SixAdicBorelMat.scale e (SixAdicBorelMat.mul A B) := by
    intro e he
    rcases A with ⟨a3, ac, a2⟩
    rcases B with ⟨b3, bc, b2⟩
    simp only [SixAdicBorelMat.mul, SixAdicBorelMat.scale]
    apply SixAdicBorelMat.ext
    · rw [scale_idem_diag_28b, he]
    · rw [scale_idem_diag_28b e e a3 bc, he, scale_idem_diag_28b e e ac b2, he, ← SixAdicInt.mul_add]
    · rw [scale_idem_diag_28b e e a2 b2, he]
  exact ⟨aux SixAdicInt.idem2 hid2, aux SixAdicInt.idem3 hid3⟩

private theorem six_pow_eq_28b (k : Nat) : 6 ^ k = 2 ^ k * 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]
    rw [Nat.mul_mul_mul_comm (2 ^ k) (3 ^ k) 2 3]

private theorem three_pow_dvd_of_le_28b {m n : Nat} (h : m ≤ n) : 3 ^ m ∣ 3 ^ n := by
  have hsp : n = m + (n - m) := by omega
  rw [hsp, Nat.pow_add]
  exact ⟨3 ^ (n - m), rfl⟩

/-- Profinite `3`-Adic Borel Eigenvalue Annihilation:
    once `m ≤ wordOddCount w`, scaling `wordToBorel w` by the `3`-adic idempotent `e₃`
    annihilates `diag3` modulo `6^m` (`approx m = 0`). -/
theorem sixAdicBorel_idem3_annihilates_diag3 (w : List Bool) (m : Nat) (hm : m ≤ wordOddCount w) :
    ((SixAdicBorelMat.scale SixAdicInt.idem3 (SixAdicBorelMat.ofBorel (wordToBorel w))).diag3).approx m = 0 := by
  rw [wordToBorel_eq_invariants]
  dsimp only [SixAdicBorelMat.scale, SixAdicBorelMat.ofBorel]
  let z := SixAdicInt.mul SixAdicInt.idem3 (SixAdicInt.ofNat (3 ^ wordOddCount w))
  have had := SixAdicInt.toAdelicRing_mul SixAdicInt.idem3 (SixAdicInt.ofNat (3 ^ wordOddCount w))
  have he3 : SixAdicInt.toAdelicRing SixAdicInt.idem3 = (zero2Adic, ThreeAdicInt.one) :=
    SixAdicInt.toAdelicRing_ofAdelicRing _
  have hz2 : (SixAdicInt.toAdelicRing z).1.approx m = 0 := by
    change ((SixAdicInt.toAdelicRing (SixAdicInt.mul SixAdicInt.idem3
      (SixAdicInt.ofNat (3 ^ wordOddCount w)))).1).approx m = 0
    rw [had, he3]
    simp [mul2Adic, zero2Adic, TwoAdicInt.ofNat]
  have hz3 : (SixAdicInt.toAdelicRing z).2.approx m = 0 := by
    change ((SixAdicInt.toAdelicRing (SixAdicInt.mul SixAdicInt.idem3
      (SixAdicInt.ofNat (3 ^ wordOddCount w)))).2).approx m = 0
    rw [had, he3]
    dsimp only
    rw [ThreeAdicInt.one_mul]
    change ((3 ^ wordOddCount w) % 6 ^ m) % 3 ^ m = 0
    have h63 : 3 ^ m ∣ 6 ^ m := ⟨2 ^ m, by rw [six_pow_eq_28b, Nat.mul_comm]⟩
    rw [Nat.mod_mod_of_dvd _ h63]
    exact Nat.mod_eq_zero_of_dvd (three_pow_dvd_of_le_28b hm)
  have h2_eq : z.approx m % 2 ^ m = 0 % 2 ^ m := by
    have h := hz2
    change z.approx m % 2 ^ m = 0 at h
    rw [h, Nat.zero_mod]
  have h3_eq : z.approx m % 3 ^ m = 0 % 3 ^ m := by
    have h := hz3
    change z.approx m % 3 ^ m = 0 at h
    rw [h, Nat.zero_mod]
  have huniq := crt_unique_mod_six_pow m (z.approx m) 0 h2_eq h3_eq
  rw [Nat.mod_eq_of_lt (z.bounded m), Nat.zero_mod] at huniq
  exact huniq

/-- Global `ℤ₆` Borel Lorenz Eigenvector Theorem:
    for any shrinking parity word (`1 ≤ o`, `3^o < 2^p`), `(sixAdicLorenz p x0, 1)` is an exact
    `ofNat (2^p)`-eigenvector of `[[3^o, shortcutDrift p x0], [0, 2^p]]` in `ℤ₆²`. -/
theorem sixAdic_lorenz_is_borel_eigenvector (p x0 : Nat) (hp : 1 ≤ p)
    (ho : 1 ≤ shortcutOddSteps p x0) (hshrink : 3 ^ shortcutOddSteps p x0 < 2 ^ p) :
    SixAdicBorelMat.actVec
        ⟨SixAdicInt.ofNat (3 ^ shortcutOddSteps p x0),
         SixAdicInt.ofNat (shortcutDrift p x0),
         SixAdicInt.ofNat (2 ^ p)⟩
        (sixAdicLorenz p x0 hp ho hshrink, SixAdicInt.one) =
      (SixAdicInt.mul (SixAdicInt.ofNat (2 ^ p)) (sixAdicLorenz p x0 hp ho hshrink),
       SixAdicInt.ofNat (2 ^ p)) := by
  let L := sixAdicLorenz p x0 hp ho hshrink
  let o := shortcutOddSteps p x0
  have hsol := (sixAdic_lorenz_unique_solution p x0 hp ho hshrink).1
  simp only [SixAdicBorelMat.actVec]
  apply Prod.ext
  · have hm1 : SixAdicInt.mul (SixAdicInt.ofNat (shortcutDrift p x0)) SixAdicInt.one =
        SixAdicInt.ofNat (shortcutDrift p x0) := by
      rw [SixAdicInt.mul_comm, SixAdicInt.one_mul]
    rw [hm1, ← hsol]
    have hsplit : 2 ^ p = 3 ^ o + (2 ^ p - 3 ^ o) := by dsimp [o]; omega
    calc
      SixAdicInt.add (SixAdicInt.mul (SixAdicInt.ofNat (3 ^ o)) L)
          (SixAdicInt.mul (SixAdicInt.ofNat (2 ^ p - 3 ^ o)) L)
          = SixAdicInt.mul (SixAdicInt.add (SixAdicInt.ofNat (3 ^ o))
              (SixAdicInt.ofNat (2 ^ p - 3 ^ o))) L := (sixAdicInt_add_mul_28b _ _ L).symm
      _ = SixAdicInt.mul (SixAdicInt.ofNat (3 ^ o + (2 ^ p - 3 ^ o))) L := by
            rw [sixAdicInt_ofNat_add_28b]
      _ = SixAdicInt.mul (SixAdicInt.ofNat (2 ^ p)) L := by rw [← hsplit]
  · dsimp only
    rw [SixAdicInt.mul_comm]
    exact SixAdicInt.one_mul _

end CollatzLean
