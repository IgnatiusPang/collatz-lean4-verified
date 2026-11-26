import CollatzLean.ParityAperiodicity

/-!
# Phase 35B: Record-Minimum Tails of Divergent Orbits

Cycle slope bounds (`3 ^ o < 2 ^ e` pinched against convergents) are extended here from closed
orbits to **every orbit segment that stays above a floor and does not end below its start**.
That class contains the tail of any hypothetical divergent orbit.

1. `floor_orbit_potential`: if the first `k` iterates of `x` are `≥ M`, then
   `T^k(x) * 2^e * M^o ≤ (3M+1)^o * x`.
2. `floor_orbit_slope`: any certificate `(3M+1)^a ≤ 2^b * M^a` gives `a * e ≤ b * o`.
3. `floor_32_slope_five_eight` and `floor_134m_slope_306_485`: explicit instances
   (`5e ≤ 8o` above `32`, `306e ≤ 485o` above `2^27`).
4. `unbounded_orbit_tends_to_infinity`: an unbounded orbit eventually exceeds every bound for good.
5. `unbounded_orbit_record_tail`: it has a record-minimum tail above any floor.
6. `divergent_orbit_tail_structure`: such a tail obeys `o ≤ e + 1`, `306e ≤ 485o` on every prefix
   and has an aperiodic parity sequence.
-/

namespace CollatzLean

/-- Floor potential: while the orbit stays `≥ M`, each odd step multiplies by at most `(3M+1)/M`. -/
theorem floor_orbit_potential (M x k : Nat)
    (h : ∀ j, j < k → M ≤ iterCollatz j x) :
    iterCollatz k x * 2 ^ evenSteps k x * M ^ oddSteps k x
      ≤ (3 * M + 1) ^ oddSteps k x * x := by
  induction k with
  | zero => simp [iterCollatz, evenSteps, oddSteps]
  | succ k ih =>
    have ih' := ih (fun j hj => h j (by omega))
    have hy := h k (by omega)
    rw [iterCollatz_succ_right]
    simp only [evenSteps, oddSteps]
    unfold collatzStep
    rcases Nat.mod_two_eq_zero_or_one (iterCollatz k x) with hpar | hpar
    · simp only [hpar, ↓reduceIte]
      have h2 : iterCollatz k x / 2 * 2 ≤ iterCollatz k x := by omega
      have h3 := Nat.mul_le_mul_right (2 ^ evenSteps k x * M ^ oddSteps k x) h2
      have e : iterCollatz k x / 2 * 2 ^ (evenSteps k x + 1) * M ^ oddSteps k x
          = iterCollatz k x / 2 * 2 * (2 ^ evenSteps k x * M ^ oddSteps k x) := by
        rw [Nat.pow_succ]; grind
      have e' : iterCollatz k x * (2 ^ evenSteps k x * M ^ oddSteps k x)
          = iterCollatz k x * 2 ^ evenSteps k x * M ^ oddSteps k x := by grind
      omega
    · have hne : iterCollatz k x % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have h2 : (3 * iterCollatz k x + 1) * M ≤ (3 * M + 1) * iterCollatz k x := by
        have e : (3 * iterCollatz k x + 1) * M = 3 * (iterCollatz k x * M) + M := by grind
        have e' : (3 * M + 1) * iterCollatz k x = 3 * (iterCollatz k x * M) + iterCollatz k x := by
          grind
        omega
      have h3 := Nat.mul_le_mul_right (2 ^ evenSteps k x * M ^ oddSteps k x) h2
      have h4 := Nat.mul_le_mul_left (3 * M + 1) ih'
      have e1 : (3 * iterCollatz k x + 1) * 2 ^ evenSteps k x * M ^ (oddSteps k x + 1)
          = (3 * iterCollatz k x + 1) * M * (2 ^ evenSteps k x * M ^ oddSteps k x) := by
        rw [Nat.pow_succ]; grind
      have e2 : (3 * M + 1) * iterCollatz k x * (2 ^ evenSteps k x * M ^ oddSteps k x)
          = (3 * M + 1) * (iterCollatz k x * 2 ^ evenSteps k x * M ^ oddSteps k x) := by grind
      have e3 : (3 * M + 1) ^ (oddSteps k x + 1) * x
          = (3 * M + 1) * ((3 * M + 1) ^ oddSteps k x * x) := by
        rw [Nat.pow_succ]; grind
      omega

/-- A segment that stays `≥ M` and does not end below its start satisfies
    `2^e * M^o ≤ (3M+1)^o`. -/
theorem floor_orbit_ratio (M x k : Nat) (hx : 1 ≤ x)
    (h : ∀ j, j < k → M ≤ iterCollatz j x) (hend : x ≤ iterCollatz k x) :
    2 ^ evenSteps k x * M ^ oddSteps k x ≤ (3 * M + 1) ^ oddSteps k x := by
  have hp := floor_orbit_potential M x k h
  have h1 := Nat.mul_le_mul_right (2 ^ evenSteps k x * M ^ oddSteps k x) hend
  have e : iterCollatz k x * (2 ^ evenSteps k x * M ^ oddSteps k x)
      = iterCollatz k x * 2 ^ evenSteps k x * M ^ oddSteps k x := by grind
  have e' : (3 * M + 1) ^ oddSteps k x * x = x * (3 * M + 1) ^ oddSteps k x := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < x)

/-- **Rational slope from a floor certificate.** If `(3M+1)^a ≤ 2^b * M^a`, every segment that
    stays `≥ M` and does not end below its start has `a * e ≤ b * o`. -/
theorem floor_orbit_slope (M a b x k : Nat) (hM : 1 ≤ M) (hx : 1 ≤ x)
    (hcert : (3 * M + 1) ^ a ≤ 2 ^ b * M ^ a)
    (h : ∀ j, j < k → M ≤ iterCollatz j x) (hend : x ≤ iterCollatz k x) :
    a * evenSteps k x ≤ b * oddSteps k x := by
  have hr := floor_orbit_ratio M x k hx h hend
  have h1 := Nat.pow_le_pow_left hr a
  have h2 := Nat.pow_le_pow_left hcert (oddSteps k x)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h1
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h2
  rw [Nat.mul_comm (oddSteps k x) a] at h1
  rw [Nat.mul_comm (evenSteps k x) a] at h1
  have h3 : 2 ^ (a * evenSteps k x) * M ^ (a * oddSteps k x)
      ≤ 2 ^ (b * oddSteps k x) * M ^ (a * oddSteps k x) := Nat.le_trans h1 h2
  have hpos : 0 < M ^ (a * oddSteps k x) := Nat.pow_pos (by omega)
  have h4 := Nat.le_of_mul_le_mul_right h3 hpos
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h4

/-- Above `32`: at most `8` halvings per `5` tripling steps on every non-descending segment. -/
theorem floor_32_slope_five_eight (x k : Nat) (hx : 1 ≤ x)
    (h : ∀ j, j < k → 32 ≤ iterCollatz j x) (hend : x ≤ iterCollatz k x) :
    5 * evenSteps k x ≤ 8 * oddSteps k x :=
  floor_orbit_slope 32 5 8 x k (by omega) hx (by decide) h hend

set_option exponentiation.threshold 600 in
/-- Above the verified floor `2^27`: `306 * e ≤ 485 * o` on every non-descending segment
    (`485 / 306` is the convergent just above `log₂ 3`). -/
theorem floor_134m_slope_306_485 (x k : Nat) (hx : 1 ≤ x)
    (h : ∀ j, j < k → 134217728 ≤ iterCollatz j x) (hend : x ≤ iterCollatz k x) :
    306 * evenSteps k x ≤ 485 * oddSteps k x :=
  floor_orbit_slope 134217728 306 485 x k (by omega) hx (by decide) h hend

/-- Parity-aware counter balance: before an odd step `o ≤ e`, otherwise `o ≤ e + 1`. -/
theorem oddSteps_le_evenSteps_parity (x k : Nat) :
    (iterCollatz k x % 2 = 1 → oddSteps k x ≤ evenSteps k x) ∧
      oddSteps k x ≤ evenSteps k x + 1 := by
  induction k with
  | zero => simp [oddSteps, evenSteps]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [iterCollatz_succ_right]
    simp only [oddSteps, evenSteps]
    unfold collatzStep
    rcases Nat.mod_two_eq_zero_or_one (iterCollatz k x) with hpar | hpar
    · simp only [hpar, ↓reduceIte]
      exact ⟨fun _ => by omega, by omega⟩
    · have hne : iterCollatz k x % 2 ≠ 0 := by omega
      have := h1 hpar
      simp only [hne, ↓reduceIte]
      exact ⟨fun h => by omega, by omega⟩

/-- Every tripling step is followed by a halving: `o ≤ e + 1` on every prefix. -/
theorem oddSteps_le_evenSteps_succ (x k : Nat) : oddSteps k x ≤ evenSteps k x + 1 :=
  (oddSteps_le_evenSteps_parity x k).2

/-- An orbit that revisits a value is bounded. -/
theorem bounded_of_revisit (n i j : Nat) (hij : i < j)
    (h : iterCollatz i n = iterCollatz j n) : ∃ B, ∀ k, iterCollatz k n ≤ B := by
  apply (eventuallyCyclic_iff_bounded n).mp
  refine ⟨i, j - i, by omega, ?_⟩
  have e : i + (j - i) = j := by omega
  rw [e]; exact h.symm

/-- **Unbounded orbits tend to infinity.** An unbounded orbit is eventually above every bound,
    permanently. -/
theorem unbounded_orbit_tends_to_infinity (n : Nat)
    (hunb : ¬ ∃ B, ∀ k, iterCollatz k n ≤ B) (M : Nat) :
    ∃ N, ∀ k, N ≤ k → M ≤ iterCollatz k n := by
  induction M with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨N, hN⟩ := ih
    rcases Classical.em (∃ k0, N ≤ k0 ∧ iterCollatz k0 n = M) with ⟨k0, hk0, hval⟩ | hnone
    · refine ⟨k0 + 1, fun k hk => ?_⟩
      have hge := hN k (by omega)
      rcases Nat.eq_or_lt_of_le hge with heq | hlt
      · exact absurd (bounded_of_revisit n k0 k (by omega) (hval.trans heq)) hunb
      · omega
    · refine ⟨N, fun k hk => ?_⟩
      have hge := hN k hk
      rcases Nat.eq_or_lt_of_le hge with heq | hlt
      · exact absurd ⟨k, hk, heq.symm⟩ hnone
      · omega

/-- From any index one can move forward to a record minimum of the remaining orbit. -/
theorem exists_record_min_after (n : Nat) :
    ∀ v N0, iterCollatz N0 n = v →
      ∃ N, N0 ≤ N ∧ ∀ j, iterCollatz N n ≤ iterCollatz (N + j) n := by
  intro v
  induction v using Nat.strongRecOn with
  | _ v ih =>
    intro N0 hv
    rcases Classical.em (∀ j, iterCollatz N0 n ≤ iterCollatz (N0 + j) n) with hall | hnot
    · exact ⟨N0, Nat.le_refl _, hall⟩
    · have ⟨j, hj⟩ : ∃ j, iterCollatz (N0 + j) n < iterCollatz N0 n := by
        apply Classical.byContradiction
        intro hno
        apply hnot
        intro j
        apply Classical.byContradiction
        intro hlt
        exact hno ⟨j, by omega⟩
      obtain ⟨N, hN, hrec⟩ := ih (iterCollatz (N0 + j) n) (by omega) (N0 + j) rfl
      exact ⟨N, by omega, hrec⟩

/-- **Record tail of an unbounded orbit.** Above any floor `M` there is an index from which the
    orbit never drops below `M` and never drops below its value at that index. -/
theorem unbounded_orbit_record_tail (n : Nat)
    (hunb : ¬ ∃ B, ∀ k, iterCollatz k n ≤ B) (M : Nat) :
    ∃ N, (∀ j, M ≤ iterCollatz (N + j) n) ∧
      (∀ j, iterCollatz N n ≤ iterCollatz (N + j) n) := by
  obtain ⟨N0, hN0⟩ := unbounded_orbit_tends_to_infinity n hunb M
  obtain ⟨N, hN, hrec⟩ := exists_record_min_after n _ N0 rfl
  exact ⟨N, fun j => hN0 (N + j) (by omega), hrec⟩

/-- **Structure of a hypothetical divergent orbit.** If the orbit of `n ≥ 1` is unbounded, it has a
    tail starting at some `x ≥ 2^27` on which every prefix satisfies `o ≤ e + 1` and
    `306 * e ≤ 485 * o`, and whose parity sequence admits no period. -/
theorem divergent_orbit_tail_structure (n : Nat) (hn : 1 ≤ n)
    (hunb : ¬ ∃ B, ∀ k, iterCollatz k n ≤ B) :
    ∃ N, 134217728 ≤ iterCollatz N n ∧
      (∀ k, oddSteps k (iterCollatz N n) ≤ evenSteps k (iterCollatz N n) + 1) ∧
      (∀ k, 306 * evenSteps k (iterCollatz N n) ≤ 485 * oddSteps k (iterCollatz N n)) ∧
      (∀ p, 1 ≤ p → ∀ K, ∃ k, K ≤ k ∧
        iterCollatz (k + p) (iterCollatz N n) % 2 ≠ iterCollatz k (iterCollatz N n) % 2) := by
  obtain ⟨N, hfloor, hrec⟩ := unbounded_orbit_record_tail n hunb 134217728
  have hx : 1 ≤ iterCollatz N n := iterCollatz_pos N n hn
  refine ⟨N, by simpa using hfloor 0, fun k => oddSteps_le_evenSteps_succ _ k, ?_, ?_⟩
  · intro k
    apply floor_134m_slope_306_485 _ k hx
    · intro j _; rw [← iterCollatz_add]; exact hfloor j
    · rw [← iterCollatz_add]; exact hrec k
  · intro p hp K
    have hunb' : ¬ ∃ B, ∀ k, iterCollatz k (iterCollatz N n) ≤ B := by
      rintro ⟨B, hB⟩
      apply hunb
      refine ⟨Nat.max (prefixMax n N) B, fun k => ?_⟩
      rcases Nat.lt_or_ge N k with hlt | hle
      · have e : k = N + (k - N) := by omega
        rw [e, iterCollatz_add]
        exact Nat.le_trans (hB _) (Nat.le_max_right _ _)
      · exact Nat.le_trans (iterCollatz_le_prefixMax n N k hle) (Nat.le_max_left _ _)
    exact unbounded_orbit_parity_aperiodic _ hunb' K p hp

end CollatzLean
