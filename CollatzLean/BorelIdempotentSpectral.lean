import CollatzLean.BorelAdjugateRigidity

namespace CollatzLean

/-!
# Phase 27C: Scaled Borel Spectral Projectors, Binet Identity, & Universal Word Semisimplicity

Extends Phase 25C (`BorelAdjugateRigidity.lean`) to exact division-free **spectral projector
algebra** on upper-triangular `2 × 2` integer Borel matrices `IntBorelMat`:

1. **Scaled Spectral Projectors `proj3` & `proj2`:**
   For any `M = ⟨d3, c, d2⟩` with eigenvalue gap `gap = d2 - d3`:
   `proj3 M = ⟨d2 - d3, -c, 0⟩` and `proj2 M = ⟨0, c, d2 - d3⟩`.
2. **Complete Projector Algebra & Spectral Resolution (`spectral_resolution`):**
   Proves division-free over `ℤ`:
   * `proj3 + proj2 = gap · I` (`IntBorelMat.proj_partition_of_unity`)
   * `proj3 * proj2 = proj2 * proj3 = 0` (`IntBorelMat.proj_orthogonality`)
   * `proj3² = gap · proj3` & `proj2² = gap · proj2` (`IntBorelMat.proj_quasi_idempotent`)
   * `gap · M = d3 · proj3 + d2 · proj2` (`IntBorelMat.spectral_resolution`).
3. **Closed-Form Binet Identity & Arbitrary Power Resolution (`pow_spectral_resolution`):**
   Proves **`(d2 - d3) * borelLucasU d3 d2 r + d3 ^ r = d2 ^ r`** (`borelLucasU_binet_identity`)
   and lifts spectral resolution to **every** power `M ^ r` (`r ≥ 1`) for **every** `M : BorelMat`
   without assuming `d3 ≤ d2` (`IntBorelMat.pow_spectral_resolution`).
4. **Lorenz Eigenvector Duality & Universal Semisimplicity (`wordToBorel_gap_ne_zero`):**
   Shows `(c, d2 - d3)` spans the `d2`-eigenspace (`proj3 · v = 0`, `proj2 · v = gap · v`) and
   proves that every nonempty parity word `w ≠ []` has distinct eigenvalues `2^e - 3^o ≠ 0`!
-/

def IntBorelMat.zero : IntBorelMat := ⟨0, 0, 0⟩

def IntBorelMat.add (A B : IntBorelMat) : IntBorelMat :=
  ⟨A.diag3 + B.diag3, A.cocycle + B.cocycle, A.diag2 + B.diag2⟩

def IntBorelMat.sub (A B : IntBorelMat) : IntBorelMat :=
  ⟨A.diag3 - B.diag3, A.cocycle - B.cocycle, A.diag2 - B.diag2⟩

/-- Eigenvalue spectral gap `diag2 - diag3`. -/
def IntBorelMat.gap (M : IntBorelMat) : Int :=
  M.diag2 - M.diag3

/-- Scaled `diag3`-spectral projector `P₃(M) = [[diag2 - diag3, -cocycle], [0, 0]]`. -/
def IntBorelMat.proj3 (M : IntBorelMat) : IntBorelMat :=
  ⟨M.diag2 - M.diag3, -M.cocycle, 0⟩

/-- Scaled `diag2`-spectral projector `P₂(M) = [[0, cocycle], [0, diag2 - diag3]]`. -/
def IntBorelMat.proj2 (M : IntBorelMat) : IntBorelMat :=
  ⟨0, M.cocycle, M.diag2 - M.diag3⟩

/-- Signed action of `IntBorelMat` on column vector `(x, y) ∈ ℤ²`. -/
def IntBorelMat.actVec (M : IntBorelMat) (v : Int × Int) : Int × Int :=
  (M.diag3 * v.1 + M.cocycle * v.2, M.diag2 * v.2)

/-- Partition of Unity (`P₃(M) + P₂(M) = gap(M) · I`). -/
theorem IntBorelMat.proj_partition_of_unity (M : IntBorelMat) :
    IntBorelMat.add M.proj3 M.proj2 = IntBorelMat.scale M.gap IntBorelMat.id := by
  rcases M with ⟨d3, c, d2⟩
  simp only [IntBorelMat.add, IntBorelMat.proj3, IntBorelMat.proj2, IntBorelMat.scale,
    IntBorelMat.gap, IntBorelMat.id, Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
  congr 1
  rw [Int.add_comm, Int.add_right_neg]

/-- Mutual Orthogonality (`P₃(M) · P₂(M) = 0` and `P₂(M) · P₃(M) = 0`). -/
theorem IntBorelMat.proj_orthogonality (M : IntBorelMat) :
    IntBorelMat.mul M.proj3 M.proj2 = IntBorelMat.zero ∧
    IntBorelMat.mul M.proj2 M.proj3 = IntBorelMat.zero := by
  rcases M with ⟨d3, c, d2⟩
  simp only [IntBorelMat.mul, IntBorelMat.proj3, IntBorelMat.proj2, IntBorelMat.zero,
    Int.mul_zero, Int.zero_mul, Int.add_zero, IntBorelMat.mk.injEq, true_and, and_true]
  rw [Int.neg_mul, Int.mul_comm c (d2 - d3), Int.add_right_neg]

/-- Quasi-Idempotence (`P₃(M)² = gap(M) · P₃(M)` and `P₂(M)² = gap(M) · P₂(M)`). -/
theorem IntBorelMat.proj_quasi_idempotent (M : IntBorelMat) :
    IntBorelMat.mul M.proj3 M.proj3 = IntBorelMat.scale M.gap M.proj3 ∧
    IntBorelMat.mul M.proj2 M.proj2 = IntBorelMat.scale M.gap M.proj2 := by
  rcases M with ⟨d3, c, d2⟩
  simp only [IntBorelMat.mul, IntBorelMat.proj3, IntBorelMat.proj2, IntBorelMat.scale,
    IntBorelMat.gap, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
    IntBorelMat.mk.injEq, true_and, and_true]
  exact Int.mul_comm c (d2 - d3)

/-- Exact Integer Spectral Resolution (`gap(M) · M = diag3 · P₃(M) + diag2 · P₂(M)`). -/
theorem IntBorelMat.spectral_resolution (M : IntBorelMat) :
    IntBorelMat.scale M.gap M =
      IntBorelMat.add (IntBorelMat.scale M.diag3 M.proj3) (IntBorelMat.scale M.diag2 M.proj2) := by
  rcases M with ⟨d3, c, d2⟩
  simp only [IntBorelMat.scale, IntBorelMat.add, IntBorelMat.proj3, IntBorelMat.proj2,
    IntBorelMat.gap, Int.mul_zero, Int.add_zero, Int.zero_add]
  congr 1
  · rw [Int.sub_mul, Int.mul_sub, Int.mul_comm d3 d2, Int.mul_comm d2 d3]
  · calc
      (d2 - d3) * c = d2 * c - d3 * c := Int.sub_mul d2 d3 c
      _ = d3 * -c + d2 * c := by
            rw [Int.mul_neg, Int.sub_eq_add_neg, Int.add_comm]
  · rw [Int.sub_mul, Int.mul_sub, Int.mul_comm d2 d3]

/-- Closed-Form Binet Identity for Generalized Borel Lucas Sequence `borelLucasU`:
    `(d2 - d3) * U_r(d3, d2) + d3^r = d2^r` whenever `d3 ≤ d2`. -/
theorem borelLucasU_binet_identity (d3 d2 r : Nat) (hle : d3 ≤ d2) :
    (d2 - d3) * borelLucasU d3 d2 r + d3 ^ r = d2 ^ r := by
  induction r with
  | zero => simp [borelLucasU]
  | succ r ih =>
    simp only [borelLucasU]
    have hmul : (d2 - d3) * (d3 * borelLucasU d3 d2 r + d2 ^ r) =
        d3 * ((d2 - d3) * borelLucasU d3 d2 r) + (d2 - d3) * d2 ^ r := by
      rw [Nat.mul_add, Nat.mul_left_comm (d2 - d3) d3]
    have hsub : (d2 - d3) * d2 ^ r = d2 * d2 ^ r - d3 * d2 ^ r := Nat.sub_mul d2 d3 (d2 ^ r)
    have hle_m : d3 * d2 ^ r ≤ d2 * d2 ^ r := Nat.mul_le_mul_right (d2 ^ r) hle
    have h3_pow : d3 ^ (r + 1) = d3 * d3 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2_pow : d2 ^ (r + 1) = d2 * d2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    calc
      (d2 - d3) * (d3 * borelLucasU d3 d2 r + d2 ^ r) + d3 ^ (r + 1)
          = (d3 * ((d2 - d3) * borelLucasU d3 d2 r) + d3 * d3 ^ r) + (d2 - d3) * d2 ^ r := by
              rw [hmul, h3_pow]
              omega
      _ = d3 * ((d2 - d3) * borelLucasU d3 d2 r + d3 ^ r) + (d2 - d3) * d2 ^ r := by
            rw [← Nat.mul_add]
      _ = d3 * d2 ^ r + (d2 * d2 ^ r - d3 * d2 ^ r) := by rw [ih, hsub]
      _ = d2 ^ (r + 1) := by
            rw [h2_pow]
            omega

private theorem proj_left_mul_27c (M : IntBorelMat) :
    IntBorelMat.mul M M.proj3 = IntBorelMat.scale M.diag3 M.proj3 ∧
    IntBorelMat.mul M M.proj2 = IntBorelMat.scale M.diag2 M.proj2 := by
  rcases M with ⟨d3, c, d2⟩
  simp only [IntBorelMat.mul, IntBorelMat.proj3, IntBorelMat.proj2, IntBorelMat.scale,
    Int.mul_zero, Int.add_zero, IntBorelMat.mk.injEq, true_and, and_true]
  rw [Int.mul_sub, Int.mul_comm c d2, Int.mul_comm c d3]
  omega

private theorem scale_add_27c (s : Int) (A B : IntBorelMat) :
    IntBorelMat.scale s (IntBorelMat.add A B) =
      IntBorelMat.add (IntBorelMat.scale s A) (IntBorelMat.scale s B) := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  simp only [IntBorelMat.scale, IntBorelMat.add, Int.mul_add]

private theorem scale_scale_27c (s t : Int) (A : IntBorelMat) :
    IntBorelMat.scale s (IntBorelMat.scale t A) = IntBorelMat.scale (s * t) A := by
  rcases A with ⟨a3, ac, a2⟩
  simp only [IntBorelMat.scale, Int.mul_assoc]

private theorem scale_mul_right_27c (s : Int) (A B : IntBorelMat) :
    IntBorelMat.scale s (IntBorelMat.mul A B) = IntBorelMat.mul A (IntBorelMat.scale s B) := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  simp only [IntBorelMat.scale, IntBorelMat.mul, Int.mul_add]
  congr 1
  · exact Int.mul_left_comm s a3 b3
  · rw [Int.mul_left_comm s a3 bc, Int.mul_left_comm s ac b2]
  · exact Int.mul_left_comm s a2 b2

private theorem mul_add_left_27c (A B C : IntBorelMat) :
    IntBorelMat.mul A (IntBorelMat.add B C) =
      IntBorelMat.add (IntBorelMat.mul A B) (IntBorelMat.mul A C) := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  rcases C with ⟨c3, cc, c2⟩
  simp only [IntBorelMat.mul, IntBorelMat.add, Int.mul_add]
  congr 1
  omega

/-- Arbitrary-Power Spectral Resolution Theorem:
    for EVERY `M : BorelMat` (arbitrary `diag3, diag2`) and EVERY `r ≥ 1`,
    `gap(M) · M^r = diag3^r · P₃(M) + diag2^r · P₂(M)` inside `IntBorelMat`. -/
theorem IntBorelMat.pow_spectral_resolution (M : BorelMat) (r : Nat) (hr : 1 ≤ r) :
    IntBorelMat.scale (IntBorelMat.ofBorel M).gap (IntBorelMat.ofBorel (M.pow r)) =
      IntBorelMat.add
        (IntBorelMat.scale ((M.diag3 : Int) ^ r) (IntBorelMat.ofBorel M).proj3)
        (IntBorelMat.scale ((M.diag2 : Int) ^ r) (IntBorelMat.ofBorel M).proj2) := by
  cases r with
  | zero => omega
  | succ r =>
    induction r with
    | zero =>
      have hp1 : M.pow 1 = BorelMat.mul M BorelMat.id := rfl
      have hid : BorelMat.mul M BorelMat.id = M := M.mul_id
      rw [hp1, hid, Int.pow_one, Int.pow_one]
      exact IntBorelMat.spectral_resolution (IntBorelMat.ofBorel M)
    | succ r ih =>
      have ih' := ih (by omega)
      have hpow_step : M.pow (r + 2) = BorelMat.mul M (M.pow (r + 1)) := rfl
      have hd3 : (IntBorelMat.ofBorel M).diag3 = (M.diag3 : Int) := rfl
      have hd2 : (IntBorelMat.ofBorel M).diag2 = (M.diag2 : Int) := rfl
      rw [hpow_step, IntBorelMat.ofBorel_mul, scale_mul_right_27c, ih', mul_add_left_27c,
          ← scale_mul_right_27c, ← scale_mul_right_27c,
          (proj_left_mul_27c (IntBorelMat.ofBorel M)).1,
          (proj_left_mul_27c (IntBorelMat.ofBorel M)).2,
          scale_scale_27c, scale_scale_27c, hd3, hd2,
          ← Int.pow_succ, ← Int.pow_succ]

/-- Lorenz Eigenvector Projector Duality:
    `v = (M.cocycle, M.gap)` is annihilated by `P₃(M)` and scaled by `M.gap` under `P₂(M)`. -/
theorem IntBorelMat.proj_lorenz_eigenvector_duality (M : IntBorelMat) :
    IntBorelMat.actVec M.proj3 (M.cocycle, M.gap) = (0, 0) ∧
    IntBorelMat.actVec M.proj2 (M.cocycle, M.gap) = (M.gap * M.cocycle, M.gap * M.gap) := by
  rcases M with ⟨d3, c, d2⟩
  simp only [IntBorelMat.actVec, IntBorelMat.proj3, IntBorelMat.proj2, IntBorelMat.gap,
    Int.zero_mul, Int.zero_add]
  refine ⟨?_, ?_⟩
  · apply Prod.ext
    · rw [Int.neg_mul, Int.mul_comm c (d2 - d3), Int.add_right_neg]
    · rfl
  · apply Prod.ext
    · exact Int.mul_comm c (d2 - d3)
    · rfl

private theorem three_pow_odd_27c (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem two_pow_even_of_pos_27c (k : Nat) (hk : 1 ≤ k) : 2 ^ k % 2 = 0 := by
  have hsp : k = (k - 1) + 1 := by omega
  rw [hsp, Nat.pow_succ]
  omega

private theorem wordToBorel_diag_chars_27c (w : List Bool) :
    ∃ o e,
      o + e = w.length ∧
      (wordToBorel w).diag3 = 3 ^ o ∧
      (wordToBorel w).diag2 = 2 ^ e := by
  induction w with
  | nil =>
    exact ⟨0, 0, rfl, rfl, rfl⟩
  | cons b rest ih =>
    obtain ⟨o, e, hlen, hd3, hd2⟩ := ih
    cases b with
    | false =>
      have hev : (wordToBorel (false :: rest)) = BorelMat.mul (branchBorel false) (wordToBorel rest) := rfl
      refine ⟨o, e + 1, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · rw [hev]
        simp only [BorelMat.mul, branchBorel, Bool.false_eq_true, ↓reduceIte, Nat.one_mul, hd3]
      · rw [hev]
        simp only [BorelMat.mul, branchBorel, Bool.false_eq_true, ↓reduceIte, hd2, Nat.pow_succ, Nat.mul_comm]
    | true =>
      have hod : (wordToBorel (true :: rest)) = BorelMat.mul (branchBorel true) (wordToBorel rest) := rfl
      refine ⟨o + 1, e, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · rw [hod]
        simp only [BorelMat.mul, branchBorel, ↓reduceIte, hd3, Nat.pow_succ, Nat.mul_comm]
      · rw [hod]
        simp only [BorelMat.mul, branchBorel, ↓reduceIte, Nat.one_mul, hd2]

/-- Universal Word Semisimplicity:
    every nonempty parity word `w ≠ []` has distinct eigenvalues `2^e - 3^o ≠ 0`. -/
theorem wordToBorel_gap_ne_zero (w : List Bool) (hw : w ≠ []) :
    (IntBorelMat.ofBorel (wordToBorel w)).gap ≠ 0 := by
  obtain ⟨o, e, hlen, hd3, hd2⟩ := wordToBorel_diag_chars_27c w
  have hw_pos : 1 ≤ w.length := by
    cases w with
    | nil => exact absurd rfl hw
    | cons _ _ => simp
  intro hgap0
  simp only [IntBorelMat.gap, IntBorelMat.ofBorel, hd3, hd2] at hgap0
  have heq_int : (2 ^ e : Int) = (3 ^ o : Int) := Int.sub_eq_zero.mp hgap0
  have heq : 2 ^ e = 3 ^ o := Int.ofNat.inj heq_int
  rcases Nat.eq_zero_or_pos e with rfl | he_pos
  · have h20 : (2 : Nat) ^ 0 = 1 := rfl
    rw [h20] at heq
    have ho_pos : 1 ≤ o := by omega
    have h3_ge : 3 ≤ 3 ^ o := by
      have hsp : o = (o - 1) + 1 := by omega
      rw [hsp, Nat.pow_succ]
      have hpos : 1 ≤ 3 ^ (o - 1) := one_le_pow_pos 3 _ (by decide)
      omega
    omega
  · have h2e := two_pow_even_of_pos_27c e he_pos
    have h3o := three_pow_odd_27c o
    omega

end CollatzLean
