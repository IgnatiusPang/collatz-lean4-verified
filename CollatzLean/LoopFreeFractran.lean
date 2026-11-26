import CollatzLean.ConwayFractran

namespace CollatzLean

/-!
# Phase 42: Loop-Free Generalized Collatz Rules & the `+1` Shift Barrier

Turing completeness (`ConwayFractran.lean`) entails that the general class of
residue-class piecewise-linear maps (`matchingRule prog n`) contains both
universal simulators and unconditionally terminating, loop-free instances:

1. **General Termination ⇒ Loop-Free Criterion (`terminating_fractran_no_loops`):**
   Every FRACTRAN / generalized-Collatz program terminating on all `1 ≤ n`
   admits zero positive cycles (`iterFractranOpt k prog n ≠ some n` for all
   `1 ≤ n`, `1 ≤ k`).
2. **Ranked Minsky ⇒ Loop-Free Generalized Collatz (`ranked_minsky_no_loops_on_encoded`):**
   Every bounded 2-counter Minsky machine admitting a well-founded `rank`
   compiles via `compileRange` to a loop-free generalized Collatz map on all
   encoded configurations `(s, r₀, r₁)`.
3. **Explicit Surging Non-Monotone Loop-Free Map (`surgeFractran`):**
   `surgeFractran := [(45, 10), (7, 5), (7, 21), (1, 7)]` surges exponentially
   on `5 * 2^r` up to `7 * 9^r` before draining to `1` and halting at step
   `3 * r + 3`, yet terminates and is loop-free on **every** `n ≥ 1`
   (`surgeFractran_terminates_all`, `surgeFractran_no_loops`).
4. **Why This Does Not Solve Classical `3n + 1`:**
   FRACTRAN maps are multiplicatively homogeneous modulo `denomProd prog`
   (`fractranStep_mul_coprime`), decoupling prime-power counters; classical
   `collatzStep` breaks this symmetry via its `+1` carry shift
   (`collatz_not_coprime_homogeneous`).
-/

/-- A FRACTRAN / generalized-Collatz program is loop-free on positive integers if
    no positive `n ≥ 1` returns to itself after `k ≥ 1` steps. (`n = 0` is excluded
    because `den ∣ 0` always fires the first rule `(num, den)` with `1 ≤ den`.) -/
def NoFractranLoops (prog : FractranProg) : Prop :=
  ∀ n k, 1 ≤ n → 1 ≤ k → iterFractranOpt k prog n ≠ some n

theorem iterFractranOpt_add (a b : Nat) (prog : FractranProg) (n : Nat) :
    iterFractranOpt (a + b) prog n =
      match iterFractranOpt a prog n with
      | some m => iterFractranOpt b prog m
      | none => none := by
  induction a generalizing n with
  | zero => simp [iterFractranOpt]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iterFractranOpt]
    cases fractranStep prog n with
    | none => rfl
    | some n' => exact ih n'

theorem iterFractranOpt_none_mono {t m : Nat} {prog : FractranProg} {n : Nat}
    (ht : iterFractranOpt t prog n = none) (hle : t ≤ m) :
    iterFractranOpt m prog n = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [iterFractranOpt_add, ht]

theorem iterFractranOpt_repeat_cycle {k : Nat} {prog : FractranProg} {n : Nat}
    (hk : iterFractranOpt k prog n = some n) (r : Nat) :
    iterFractranOpt (r * k) prog n = some n := by
  induction r with
  | zero => simp [iterFractranOpt]
  | succ r ih =>
    rw [Nat.succ_mul, iterFractranOpt_add, ih]
    exact hk

/-- Any FRACTRAN program that halts on every positive integer `n ≥ 1` has no loops on `n ≥ 1`. -/
theorem terminating_fractran_no_loops (prog : FractranProg)
    (hterm : ∀ n, 1 ≤ n → ∃ t, iterFractranOpt t prog n = none) :
    NoFractranLoops prog := by
  intro n k hn hk hcyc
  obtain ⟨t, ht⟩ := hterm n hn
  have h1 : t + 1 ≤ (t + 1) * k := by
    have hmul : (t + 1) * 1 ≤ (t + 1) * k := Nat.mul_le_mul_left (t + 1) hk
    omega
  have hle : t ≤ (t + 1) * k := by omega
  have hnone := iterFractranOpt_none_mono ht hle
  have hsome := iterFractranOpt_repeat_cycle hcyc (t + 1)
  rw [hsome] at hnone
  cases hnone

theorem iterMinskyOpt_add (a b : Nat) (prog : Nat → MinskyInstr) (cfg : Nat × Nat × Nat) :
    iterMinskyOpt (a + b) prog cfg =
      match iterMinskyOpt a prog cfg with
      | some cfg' => iterMinskyOpt b prog cfg'
      | none => none := by
  induction a generalizing cfg with
  | zero => simp [iterMinskyOpt]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iterMinskyOpt]
    cases minskyStep prog cfg with
    | none => rfl
    | some cfg' => exact ih cfg'

theorem iterMinskyOpt_none_mono {t m : Nat} {prog : Nat → MinskyInstr} {cfg : Nat × Nat × Nat}
    (ht : iterMinskyOpt t prog cfg = none) (hle : t ≤ m) :
    iterMinskyOpt m prog cfg = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [iterMinskyOpt_add, ht]

private theorem minskyStep_bounded' (numStates : Nat) (prog : Nat → MinskyInstr)
    (hb : ∀ s, s < numStates → instrBounded numStates (prog s))
    {cfg cfg' : Nat × Nat × Nat} (hs : cfg.1 < numStates)
    (hstep : minskyStep prog cfg = some cfg') : cfg'.1 < numStates := by
  rcases cfg with ⟨s, r0, r1⟩
  dsimp only at hs
  have hbi := hb s hs
  dsimp only [minskyStep] at hstep
  cases hinst : prog s <;> rw [hinst] at hstep hbi
  · simp at hstep; subst hstep; exact hbi
  · simp at hstep; subst hstep; exact hbi
  · cases r0 with
    | zero => simp at hstep; subst hstep; exact hbi.2
    | succ _ => simp at hstep; subst hstep; exact hbi.1
  · cases r1 with
    | zero => simp at hstep; subst hstep; exact hbi.2
    | succ _ => simp at hstep; subst hstep; exact hbi.1
  · simp at hstep

/-- Every bounded Minsky machine admitting a strictly decreasing `rank` halts within
    `rank cfg + 1` steps. -/
theorem ranked_minsky_halts_within (numStates : Nat) (prog : Nat → MinskyInstr)
    (hb : ∀ s, s < numStates → instrBounded numStates (prog s))
    (rank : (Nat × Nat × Nat) → Nat)
    (hrank : ∀ cfg cfg', cfg.1 < numStates → minskyStep prog cfg = some cfg' → rank cfg' < rank cfg) :
    ∀ cfg, cfg.1 < numStates → iterMinskyOpt (rank cfg + 1) prog cfg = none := by
  intro cfg hs
  have haux : ∀ r cfg, rank cfg = r → cfg.1 < numStates →
      iterMinskyOpt (r + 1) prog cfg = none := by
    intro r
    refine Nat.strongRecOn
      (motive := fun r => ∀ cfg, rank cfg = r → cfg.1 < numStates →
        iterMinskyOpt (r + 1) prog cfg = none) r ?_
    intro r ih cfg hrc hsc
    simp only [iterMinskyOpt]
    cases hstep : minskyStep prog cfg with
    | none => rfl
    | some cfg' =>
      have hlt : rank cfg' < r := hrc ▸ hrank cfg cfg' hsc hstep
      have hsc' : cfg'.1 < numStates := minskyStep_bounded' numStates prog hb hsc hstep
      have hsub := ih (rank cfg') hlt cfg' rfl hsc'
      exact iterMinskyOpt_none_mono hsub (by omega)
  exact haux (rank cfg) cfg rfl hs

/-- Ranked Minsky Machines Compile to Loop-Free Generalized Collatz Maps:
    no encoded configuration `(s, r₀, r₁)` can ever revisit itself in `k ≥ 1` steps. -/
theorem ranked_minsky_no_loops_on_encoded (numStates : Nat) (tag : Nat → Nat)
    (prog : Nat → MinskyInstr) (hvalid : ValidStateTags numStates tag)
    (hb : ∀ s, s < numStates → instrBounded numStates (prog s))
    (rank : (Nat × Nat × Nat) → Nat)
    (hrank : ∀ cfg cfg', cfg.1 < numStates → minskyStep prog cfg = some cfg' → rank cfg' < rank cfg) :
    ∀ cfg k, cfg.1 < numStates → 1 ≤ k →
      iterFractranOpt k (compileRange tag prog numStates) (encodeCfg tag cfg) ≠
        some (encodeCfg tag cfg) := by
  intro cfg k hs hk hcyc
  let t := (rank cfg + 1) * k
  have h1 : rank cfg + 1 ≤ t := by
    have hmul : (rank cfg + 1) * 1 ≤ (rank cfg + 1) * k :=
      Nat.mul_le_mul_left (rank cfg + 1) hk
    omega
  have hminsky : iterMinskyOpt t prog cfg = none :=
    iterMinskyOpt_none_mono (ranked_minsky_halts_within numStates prog hb rank hrank cfg hs) h1
  have hsim := compileMinsky_simulates_steps numStates tag prog hvalid hb t cfg hs
  have hsome := iterFractranOpt_repeat_cycle hcyc (rank cfg + 1)
  change iterFractranOpt t (compileRange tag prog numStates) (encodeCfg tag cfg) =
    some (encodeCfg tag cfg) at hsome
  rw [hsome, hminsky] at hsim
  cases hsim

/-- An explicit non-monotone generalized Collatz map that surges exponentially on
    `5 * 2^r` (via `45 / 10`), switches at `5` (via `7 / 5`), drains powers of `3`
    (via `7 / 21`), and exits via `1 / 7`—yet is globally terminating and loop-free
    on every `n ≥ 1`. -/
def surgeFractran : FractranProg :=
  [(45, 10), (7, 5), (7, 21), (1, 7)]

private def val5 (n : Nat) : Nat :=
  if h : 1 ≤ n ∧ n % 5 = 0 then
    have : n / 5 < n := Nat.div_lt_self h.1 (by decide)
    val5 (n / 5) + 1
  else 0
termination_by n

private def val2f (n : Nat) : Nat :=
  if h : 1 ≤ n ∧ n % 2 = 0 then
    have : n / 2 < n := Nat.div_lt_self h.1 (by decide)
    val2f (n / 2) + 1
  else 0
termination_by n

private theorem mod5_mul_eq_zero :
    ∀ a, a < 5 → ∀ b, b < 5 → (a * b) % 5 = 0 → a = 0 ∨ b = 0 := by
  decide

private theorem mod2_mul_eq_zero :
    ∀ a, a < 2 → ∀ b, b < 2 → (a * b) % 2 = 0 → a = 0 ∨ b = 0 := by
  decide

private theorem dvd_mul_left_compat {d m k : Nat} (h : d ∣ k) : d ∣ m * k := by
  obtain ⟨w, hw⟩ := h
  exact ⟨m * w, by rw [hw, Nat.mul_left_comm]⟩

private theorem val5_zero_of_not_dvd {n : Nat} (hnd : ¬ (5 ∣ n)) : val5 n = 0 := by
  rw [val5]
  have hmod : n % 5 ≠ 0 := fun hm => hnd (Nat.dvd_of_mod_eq_zero hm)
  simp [hmod]

private theorem val5_pos_eq {n : Nat} (hn : 1 ≤ n) (h5 : n % 5 = 0) :
    val5 n = val5 (n / 5) + 1 := by
  rw [val5]
  simp [hn, h5]

private theorem val2f_zero_of_odd {n : Nat} (hodd : n % 2 ≠ 0) : val2f n = 0 := by
  rw [val2f]
  simp [hodd]

private theorem val2f_pos_eq {n : Nat} (hn : 1 ≤ n) (h2 : n % 2 = 0) :
    val2f n = val2f (n / 2) + 1 := by
  rw [val2f]
  simp [hn, h2]

private theorem val5_mul_five (k : Nat) (hk : 1 ≤ k) : val5 (5 * k) = val5 k + 1 := by
  rw [val5_pos_eq (by omega) (by omega), Nat.mul_div_right _ (by omega : 0 < 5)]

private theorem val2f_mul_two (k : Nat) (hk : 1 ≤ k) : val2f (2 * k) = val2f k + 1 := by
  rw [val2f_pos_eq (by omega) (by omega), Nat.mul_div_right _ (by omega : 0 < 2)]

private theorem val5_mul_coprime (c : Nat) (hc : 1 ≤ c) (hc5 : c % 5 ≠ 0) :
    ∀ k, 1 ≤ k → val5 (c * k) = val5 k := by
  intro k
  refine Nat.strongRecOn (motive := fun k => 1 ≤ k → val5 (c * k) = val5 k) k ?_
  intro k ih hk
  by_cases hk5 : k % 5 = 0
  · have hlt : k / 5 < k := Nat.div_lt_self hk (by decide)
    have hpos : 1 ≤ k / 5 := by omega
    have hck_pos : 1 ≤ c * k := by
      have hmul : 1 * 1 ≤ c * k := Nat.mul_le_mul hc hk
      omega
    have hdvd_k : 5 ∣ k := Nat.dvd_of_mod_eq_zero hk5
    have hck_mod : (c * k) % 5 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_left_compat hdvd_k)
    have hdiv : (c * k) / 5 = c * (k / 5) := Nat.mul_div_assoc c hdvd_k
    rw [val5_pos_eq hck_pos hck_mod, hdiv, val5_pos_eq hk hk5, ih (k / 5) hlt hpos]
  · have hprod_mod : (c * k) % 5 ≠ 0 := by
      intro h0
      rw [Nat.mul_mod] at h0
      rcases mod5_mul_eq_zero (c % 5) (Nat.mod_lt c (by decide))
          (k % 5) (Nat.mod_lt k (by decide)) h0 with h1 | h2
      · exact hc5 h1
      · exact hk5 h2
    have hnd1 : ¬ (5 ∣ c * k) := fun hd => hprod_mod (Nat.dvd_iff_mod_eq_zero.mp hd)
    have hnd2 : ¬ (5 ∣ k) := fun hd => hk5 (Nat.dvd_iff_mod_eq_zero.mp hd)
    rw [val5_zero_of_not_dvd hnd1, val5_zero_of_not_dvd hnd2]

private theorem val2f_mul_odd (c : Nat) (hc : 1 ≤ c) (hc2 : c % 2 = 1) :
    ∀ k, 1 ≤ k → val2f (c * k) = val2f k := by
  intro k
  refine Nat.strongRecOn (motive := fun k => 1 ≤ k → val2f (c * k) = val2f k) k ?_
  intro k ih hk
  by_cases hk2 : k % 2 = 0
  · have hlt : k / 2 < k := Nat.div_lt_self hk (by decide)
    have hpos : 1 ≤ k / 2 := by omega
    have hck_pos : 1 ≤ c * k := by
      have hmul : 1 * 1 ≤ c * k := Nat.mul_le_mul hc hk
      omega
    have hdvd_k : 2 ∣ k := Nat.dvd_of_mod_eq_zero hk2
    have hck_mod : (c * k) % 2 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_left_compat hdvd_k)
    have hdiv : (c * k) / 2 = c * (k / 2) := Nat.mul_div_assoc c hdvd_k
    rw [val2f_pos_eq hck_pos hck_mod, hdiv, val2f_pos_eq hk hk2, ih (k / 2) hlt hpos]
  · have hprod_mod : (c * k) % 2 ≠ 0 := by
      intro h0
      rw [Nat.mul_mod] at h0
      rcases mod2_mul_eq_zero (c % 2) (Nat.mod_lt c (by decide))
          (k % 2) (Nat.mod_lt k (by decide)) h0 with h1 | h2
      · omega
      · exact hk2 h2
    rw [val2f_zero_of_odd hprod_mod, val2f_zero_of_odd hk2]

private theorem matchingRule_cons_pos {num den : Nat} {rest : FractranProg} {n : Nat}
    (h1 : 1 ≤ den) (hd : den ∣ n) :
    matchingRule ((num, den) :: rest) n = some (num, den) := by
  simp [matchingRule, h1, hd]

private theorem matchingRule_cons_neg {num den : Nat} {rest : FractranProg} {n : Nat}
    (hnot : ¬ (1 ≤ den ∧ den ∣ n)) :
    matchingRule ((num, den) :: rest) n = matchingRule rest n := by
  simp [matchingRule, hnot]

private theorem surgeFractran_step_lex {n n' : Nat} (hn : 1 ≤ n)
    (hstep : fractranStep surgeFractran n = some n') :
    1 ≤ n' ∧
      (val5 n' < val5 n ∨
        (val5 n' = val5 n ∧
          (if 5 ∣ n' then val2f n' else n') < (if 5 ∣ n then val2f n else n))) := by
  unfold fractranStep surgeFractran at hstep
  by_cases h10 : 10 ∣ n
  · obtain ⟨k, rfl⟩ := h10
    have hk : 1 ≤ k := by omega
    rw [matchingRule_cons_pos (by omega) ⟨k, rfl⟩] at hstep
    dsimp only at hstep
    injection hstep with hn'
    rw [← hn', Nat.mul_div_cancel_left _ (by omega : 0 < 10)]
    have hk45 : 1 ≤ k * 45 := by omega
    have h5n : 5 ∣ 10 * k := ⟨2 * k, by omega⟩
    have h5n' : 5 ∣ k * 45 := ⟨9 * k, by omega⟩
    have hv5_n : val5 (10 * k) = val5 k + 1 := by
      have : 10 * k = 5 * (2 * k) := by omega
      rw [this, val5_mul_five _ (by omega), val5_mul_coprime 2 (by omega) (by decide) k hk]
    have hv5_n' : val5 (k * 45) = val5 k + 1 := by
      have : k * 45 = 5 * (9 * k) := by omega
      rw [this, val5_mul_five _ (by omega), val5_mul_coprime 9 (by omega) (by decide) k hk]
    have hv2_n : val2f (10 * k) = val2f k + 1 := by
      have : 10 * k = 2 * (5 * k) := by omega
      rw [this, val2f_mul_two _ (by omega), val2f_mul_odd 5 (by omega) (by decide) k hk]
    have hv2_n' : val2f (k * 45) = val2f k := by
      have : k * 45 = 45 * k := by omega
      rw [this, val2f_mul_odd 45 (by omega) (by decide) k hk]
    refine ⟨hk45, Or.inr ⟨?_, ?_⟩⟩
    · rw [hv5_n', hv5_n]
    · simp only [h5n', h5n, ↓reduceIte, hv2_n', hv2_n]
      omega
  · rw [matchingRule_cons_neg (fun h => h10 h.2)] at hstep
    by_cases h5 : 5 ∣ n
    · obtain ⟨k, rfl⟩ := h5
      have hk : 1 ≤ k := by omega
      rw [matchingRule_cons_pos (by omega) ⟨k, rfl⟩] at hstep
      dsimp only at hstep
      injection hstep with hn'
      rw [← hn', Nat.mul_div_cancel_left _ (by omega : 0 < 5)]
      have hv5_n : val5 (5 * k) = val5 k + 1 := val5_mul_five k hk
      have hv5_n' : val5 (k * 7) = val5 k := by
        rw [Nat.mul_comm]
        exact val5_mul_coprime 7 (by omega) (by decide) k hk
      refine ⟨by omega, Or.inl ?_⟩
      omega
    · rw [matchingRule_cons_neg (fun h => h5 h.2)] at hstep
      by_cases h21 : 21 ∣ n
      · obtain ⟨k, rfl⟩ := h21
        have hk : 1 ≤ k := by omega
        rw [matchingRule_cons_pos (by omega) ⟨k, rfl⟩] at hstep
        dsimp only at hstep
        injection hstep with hn'
        rw [← hn', Nat.mul_div_cancel_left _ (by omega : 0 < 21)]
        have hnd_n' : ¬ (5 ∣ k * 7) := fun hdiv => h5 (Nat.dvd_trans hdiv ⟨3, by omega⟩)
        refine ⟨by omega, Or.inr ⟨?_, ?_⟩⟩
        · rw [val5_zero_of_not_dvd hnd_n', val5_zero_of_not_dvd h5]
        · simp only [hnd_n', h5, ↓reduceIte]
          omega
      · rw [matchingRule_cons_neg (fun h => h21 h.2)] at hstep
        by_cases h7 : 7 ∣ n
        · obtain ⟨k, rfl⟩ := h7
          have hk : 1 ≤ k := by omega
          rw [matchingRule_cons_pos (by omega) ⟨k, rfl⟩] at hstep
          dsimp only at hstep
          injection hstep with hn'
          rw [← hn', Nat.mul_div_cancel_left _ (by omega : 0 < 7), Nat.mul_one]
          have hnd_k : ¬ (5 ∣ k) := fun hdiv => h5 (Nat.dvd_trans hdiv ⟨7, by omega⟩)
          refine ⟨hk, Or.inr ⟨?_, ?_⟩⟩
          · rw [val5_zero_of_not_dvd hnd_k, val5_zero_of_not_dvd h5]
          · simp only [hnd_k, h5, ↓reduceIte]
            omega
        · rw [matchingRule_cons_neg (fun h => h7 h.2)] at hstep
          simp [matchingRule] at hstep

private theorem surgeFractran_terminates_aux :
    ∀ v s n, 1 ≤ n → val5 n = v → (if 5 ∣ n then val2f n else n) = s →
      ∃ t, iterFractranOpt t surgeFractran n = none := by
  intro v
  refine Nat.strongRecOn
    (motive := fun v => ∀ s n, 1 ≤ n → val5 n = v →
      (if 5 ∣ n then val2f n else n) = s → ∃ t, iterFractranOpt t surgeFractran n = none) v ?_
  intro v ihv s
  refine Nat.strongRecOn
    (motive := fun s => ∀ n, 1 ≤ n → val5 n = v →
      (if 5 ∣ n then val2f n else n) = s → ∃ t, iterFractranOpt t surgeFractran n = none) s ?_
  intro s ihs n hn hv hs
  cases hstep : fractranStep surgeFractran n with
  | none =>
    refine ⟨1, ?_⟩
    simp [iterFractranOpt, hstep]
  | some n' =>
    obtain ⟨hn', hlex⟩ := surgeFractran_step_lex hn hstep
    have hex : ∃ t, iterFractranOpt t surgeFractran n' = none := by
      rcases hlex with hlt | ⟨heq, hslt⟩
      · exact ihv (val5 n') (hv ▸ hlt) (if 5 ∣ n' then val2f n' else n') n' hn' rfl rfl
      · exact ihs (if 5 ∣ n' then val2f n' else n') (hs ▸ hslt) n' hn' (hv ▸ heq) rfl
    obtain ⟨t, ht⟩ := hex
    refine ⟨t + 1, ?_⟩
    simp [iterFractranOpt, hstep, ht]

/-- Every positive integer `n ≥ 1` halts under `surgeFractran`. -/
theorem surgeFractran_terminates_all (n : Nat) (hn : 1 ≤ n) :
    ∃ t, iterFractranOpt t surgeFractran n = none :=
  surgeFractran_terminates_aux (val5 n) (if 5 ∣ n then val2f n else n) n hn rfl rfl

/-- `surgeFractran` is unconditionally loop-free on every positive integer `n ≥ 1`. -/
theorem surgeFractran_no_loops : NoFractranLoops surgeFractran :=
  terminating_fractran_no_loops surgeFractran surgeFractran_terminates_all

private theorem pow_nine_mod_two (r : Nat) : 9 ^ r % 2 = 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.pow_succ]
    omega

private theorem three_pow_mod_five_ne_zero (m : Nat) : 3 ^ m % 5 ≠ 0 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    intro h0
    rw [Nat.mul_mod] at h0
    rcases mod5_mul_eq_zero (3 ^ m % 5) (Nat.mod_lt _ (by decide))
        (3 % 5) (by decide) h0 with h1 | h2
    · exact ih h1
    · omega

private theorem surgeFractran_phase1 (r a : Nat) :
    iterFractranOpt r surgeFractran (5 * 2 ^ r * 9 ^ a) = some (5 * 9 ^ (r + a)) := by
  induction r generalizing a with
  | zero => simp [iterFractranOpt]
  | succ r ih =>
    have hsplit : 5 * 2 ^ (r + 1) * 9 ^ a = 10 * (2 ^ r * 9 ^ a) := by
      rw [Nat.pow_succ]
      calc
        5 * (2 ^ r * 2) * 9 ^ a = 5 * (2 * 2 ^ r) * 9 ^ a := by rw [Nat.mul_comm (2 ^ r) 2]
        _ = (5 * 2) * 2 ^ r * 9 ^ a := by rw [← Nat.mul_assoc 5 2 (2 ^ r)]
        _ = 10 * (2 ^ r * 9 ^ a) := by rw [Nat.mul_assoc 10 (2 ^ r) (9 ^ a)]
    have hstep : fractranStep surgeFractran (5 * 2 ^ (r + 1) * 9 ^ a) =
        some (5 * 2 ^ r * 9 ^ (a + 1)) := by
      unfold fractranStep surgeFractran
      rw [hsplit, matchingRule_cons_pos (by omega) ⟨2 ^ r * 9 ^ a, rfl⟩]
      dsimp only
      congr 1
      rw [Nat.mul_div_cancel_left _ (by omega : 0 < 10), Nat.pow_succ]
      change (2 ^ r * 9 ^ a) * (9 * 5) = 5 * 2 ^ r * (9 ^ a * 9)
      rw [← Nat.mul_assoc (2 ^ r * 9 ^ a) 9 5, Nat.mul_assoc (2 ^ r) (9 ^ a) 9,
          Nat.mul_comm _ 5, ← Nat.mul_assoc 5 (2 ^ r) (9 ^ a * 9)]
    simp only [iterFractranOpt, hstep]
    have hres := ih (a + 1)
    have hexp : r + (a + 1) = r + 1 + a := by omega
    rwa [hexp] at hres

private theorem surgeFractran_switch (r : Nat) :
    fractranStep surgeFractran (5 * 9 ^ r) = some (7 * 3 ^ (2 * r)) := by
  unfold fractranStep surgeFractran
  have hmod2 : (5 * 9 ^ r) % 2 = 1 := by
    have h9 := pow_nine_mod_two r
    omega
  have hnd10 : ¬ (10 ∣ 5 * 9 ^ r) := by
    intro ⟨q, hq⟩
    omega
  rw [matchingRule_cons_neg (fun h => hnd10 h.2), matchingRule_cons_pos (by omega) ⟨9 ^ r, rfl⟩]
  dsimp only
  congr 1
  rw [Nat.mul_div_cancel_left _ (by omega : 0 < 5)]
  have h9eq : (9 : Nat) ^ r = 3 ^ (2 * r) := by
    calc
      (9 : Nat) ^ r = (3 ^ 2) ^ r := by rfl
      _ = 3 ^ (2 * r) := by rw [← Nat.pow_mul]
  rw [h9eq, Nat.mul_comm]

private theorem surgeFractran_phase2 (m : Nat) :
    iterFractranOpt m surgeFractran (7 * 3 ^ m) = some 7 := by
  induction m with
  | zero => simp [iterFractranOpt]
  | succ m ih =>
    have hsplit : 7 * 3 ^ (m + 1) = 21 * 3 ^ m := by
      rw [Nat.pow_succ]
      calc
        7 * (3 ^ m * 3) = 7 * (3 * 3 ^ m) := by rw [Nat.mul_comm (3 ^ m) 3]
        _ = (7 * 3) * 3 ^ m := by rw [← Nat.mul_assoc 7 3 (3 ^ m)]
    have hm5 : (7 * 3 ^ (m + 1)) % 5 ≠ 0 := by
      intro h0
      rw [Nat.mul_mod] at h0
      rcases mod5_mul_eq_zero (7 % 5) (by decide)
          (3 ^ (m + 1) % 5) (Nat.mod_lt _ (by decide)) h0 with h1 | h2
      · omega
      · exact three_pow_mod_five_ne_zero (m + 1) h2
    have hnd5 : ¬ (5 ∣ 7 * 3 ^ (m + 1)) := fun hd => hm5 (Nat.dvd_iff_mod_eq_zero.mp hd)
    have hnd10 : ¬ (10 ∣ 7 * 3 ^ (m + 1)) := fun hd =>
      hnd5 (Nat.dvd_trans ⟨2, by rfl⟩ hd)
    have hstep : fractranStep surgeFractran (7 * 3 ^ (m + 1)) = some (7 * 3 ^ m) := by
      unfold fractranStep surgeFractran
      rw [matchingRule_cons_neg (fun h => hnd10 h.2), matchingRule_cons_neg (fun h => hnd5 h.2),
          matchingRule_cons_pos (by omega) ⟨3 ^ m, hsplit⟩]
      dsimp only
      congr 1
      rw [hsplit, Nat.mul_div_cancel_left _ (by omega : 0 < 21), Nat.mul_comm]
    simp only [iterFractranOpt, hstep]
    exact ih

/-- Non-Monotone Exponential Surge & Collapse:
    starting from `5 * 2^r`, `surgeFractran` surges up to `7 * 9^r > 5 * 2^r` at
    step `r + 1`, drains down to `1` at step `3 * r + 2`, and halts at `3 * r + 3`. -/
theorem surgeFractran_trajectory (r : Nat) :
    5 * 2 ^ r < 7 * 9 ^ r ∧
      iterFractranOpt (r + 1) surgeFractran (5 * 2 ^ r) = some (7 * 9 ^ r) ∧
      iterFractranOpt (3 * r + 2) surgeFractran (5 * 2 ^ r) = some 1 ∧
      iterFractranOpt (3 * r + 3) surgeFractran (5 * 2 ^ r) = none := by
  have hpow_le : 2 ^ r ≤ 9 ^ r := Nat.pow_le_pow_left (by decide) r
  have h9pos : 1 ≤ 9 ^ r := Nat.one_le_pow r 9 (by decide)
  have hlt : 5 * 2 ^ r < 7 * 9 ^ r := by omega
  have hp1 : iterFractranOpt r surgeFractran (5 * 2 ^ r) = some (5 * 9 ^ r) := by
    have h := surgeFractran_phase1 r 0
    simpa using h
  have hr1 : iterFractranOpt (r + 1) surgeFractran (5 * 2 ^ r) = some (7 * 3 ^ (2 * r)) := by
    rw [iterFractranOpt_add, hp1]
    simp [iterFractranOpt, surgeFractran_switch r]
  have h9eq : 7 * 9 ^ r = 7 * 3 ^ (2 * r) := by
    calc
      7 * 9 ^ r = 7 * (3 ^ 2) ^ r := by rfl
      _ = 7 * 3 ^ (2 * r) := by rw [Nat.pow_mul]
  have hpeak : iterFractranOpt (r + 1) surgeFractran (5 * 2 ^ r) = some (7 * 9 ^ r) := by
    rwa [h9eq]
  have hstep7 : fractranStep surgeFractran 7 = some 1 := by decide
  have hstep1 : fractranStep surgeFractran 1 = none := by decide
  have hr32 : iterFractranOpt (3 * r + 2) surgeFractran (5 * 2 ^ r) = some 1 := by
    have hsum : 3 * r + 2 = (r + 1) + (2 * r + 1) := by omega
    rw [hsum, iterFractranOpt_add, hr1]
    dsimp only
    rw [iterFractranOpt_add, surgeFractran_phase2 (2 * r)]
    simp [iterFractranOpt, hstep7]
  have hr33 : iterFractranOpt (3 * r + 3) surgeFractran (5 * 2 ^ r) = none := by
    have hsum : 3 * r + 3 = (3 * r + 2) + 1 := by omega
    rw [hsum, iterFractranOpt_add, hr32]
    simp [iterFractranOpt, hstep1]
  exact ⟨hlt, hpeak, hr32, hr33⟩

private theorem matchingRule_some_dvd :
    ∀ prog x num den, matchingRule prog x = some (num, den) → den ∣ x
  | [], _, _, _, h => by simp [matchingRule] at h
  | (_, d1) :: tl, x, num, den, h => by
    simp only [matchingRule] at h
    by_cases hcond : 1 ≤ d1 ∧ d1 ∣ x
    · simp only [hcond] at h
      injection h with heq
      have hd1 : d1 = den := congrArg Prod.snd heq
      rw [← hd1]
      exact hcond.2
    · simp only [hcond] at h
      exact matchingRule_some_dvd tl x num den h

/-- FRACTRAN Rule Coprime Homogeneity: multiplying by any `m` coprime to `denomProd prog`
    leaves the active residue rule unchanged. -/
theorem matchingRule_mul_coprime (prog : FractranProg) (m x : Nat)
    (hcop : m.Coprime (denomProd prog)) :
    matchingRule prog (m * x) = matchingRule prog x := by
  induction prog with
  | nil => rfl
  | cons rule rest ih =>
    rcases rule with ⟨num, den⟩
    simp only [denomProd] at hcop
    let D := if 1 ≤ den then den else 1
    have hdvd_D : D ∣ D * denomProd rest := ⟨denomProd rest, rfl⟩
    have hdvd_rest : denomProd rest ∣ D * denomProd rest := ⟨D, Nat.mul_comm _ _⟩
    have hcop_D : m.Coprime D := hcop.coprime_dvd_right hdvd_D
    have hcop_rest : m.Coprime (denomProd rest) := hcop.coprime_dvd_right hdvd_rest
    have hih := ih hcop_rest
    simp only [matchingRule]
    rcases Nat.lt_or_ge den 1 with hlt | hge
    · have hnot1 : ¬ (1 ≤ den ∧ den ∣ m * x) := by omega
      have hnot2 : ¬ (1 ≤ den ∧ den ∣ x) := by omega
      simp [hnot1, hnot2, hih]
    · have hD_eq : D = den := by dsimp [D]; simp [hge]
      have hcop_den : den.Coprime m := by rw [← hD_eq]; exact hcop_D.symm
      have hdvd_iff : den ∣ m * x ↔ den ∣ x :=
        ⟨fun h => hcop_den.dvd_of_dvd_mul_left h, fun h => dvd_mul_left_compat h⟩
      by_cases hdx : den ∣ x
      · have hdmx : den ∣ m * x := hdvd_iff.mpr hdx
        simp [hge, hdx, hdmx]
      · have hndmx : ¬ (den ∣ m * x) := fun hm => hdx (hdvd_iff.mp hm)
        simp [hge, hdx, hndmx, hih]

/-- FRACTRAN Step Coprime Homogeneity: prime factors coprime to `denomProd prog` pull straight
    out of `fractranStep prog`, which is why counter invariants stay decoupled in FRACTRAN. -/
theorem fractranStep_mul_coprime (prog : FractranProg) (m x : Nat)
    (hcop : m.Coprime (denomProd prog)) :
    fractranStep prog (m * x) = (fractranStep prog x).map (m * ·) := by
  unfold fractranStep
  rw [matchingRule_mul_coprime prog m x hcop]
  cases hmatch : matchingRule prog x with
  | none => rfl
  | some rule =>
    rcases rule with ⟨num, den⟩
    have hdvd : den ∣ x := matchingRule_some_dvd prog x num den hmatch
    simp only [Option.map]
    congr 1
    rw [Nat.mul_div_assoc m hdvd, Nat.mul_assoc]

/-- `+1` Shift Barrier: unlike FRACTRAN, classical `collatzStep` breaks multiplicative
    coprime homogeneity because `3 * (m * 1) + 1 ≠ m * (3 * 1 + 1)` (witness `m = 5`). -/
theorem collatz_not_coprime_homogeneous :
    ¬ (∀ m, m.Coprime 6 → collatzStep (m * 1) = m * collatzStep 1) := by
  intro h
  have h5 : Nat.Coprime 5 6 := by decide
  have heq := h 5 h5
  have hlhs : collatzStep (5 * 1) = 16 := by decide
  have hrhs : 5 * collatzStep 1 = 20 := by decide
  omega

end CollatzLean
