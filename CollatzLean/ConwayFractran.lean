import CollatzLean.Basic

namespace CollatzLean

/-- Conway's FRACTRAN program: an ordered list of rational multipliers `(num, den)`. -/
abbrev FractranProg := List (Nat × Nat)

def matchingRule : FractranProg → Nat → Option (Nat × Nat)
  | [], _ => none
  | (num, den) :: rest, n =>
    if 1 ≤ den ∧ den ∣ n then some (num, den)
    else matchingRule rest n

def fractranStep (prog : FractranProg) (n : Nat) : Option Nat :=
  match matchingRule prog n with
  | some (num, den) => some ((n / den) * num)
  | none => none

def iterFractranOpt : Nat → FractranProg → Nat → Option Nat
  | 0, _, n => some n
  | k + 1, prog, n =>
    match fractranStep prog n with
    | some n' => iterFractranOpt k prog n'
    | none => none

def denomProd : FractranProg → Nat
  | [] => 1
  | (_, den) :: rest => (if 1 ≤ den then den else 1) * denomProd rest

theorem denomProd_pos (prog : FractranProg) : 1 ≤ denomProd prog := by
  induction prog with
  | nil => simp [denomProd]
  | cons hd rest ih =>
    simp only [denomProd]
    have h1 : 1 ≤ (if 1 ≤ hd.2 then hd.2 else 1) := by split <;> omega
    have hmul : 1 * 1 ≤ (if 1 ≤ hd.2 then hd.2 else 1) * denomProd rest := Nat.mul_le_mul h1 ih
    omega

private theorem dvd_iff_dvd_mul_add (d m q n : Nat) (hd : d ∣ m) :
    d ∣ (m * q + n) ↔ d ∣ n := by
  obtain ⟨c, hc⟩ := hd
  rw [hc, Nat.mul_assoc]
  constructor
  · intro ⟨w, hw⟩
    cases d with
    | zero =>
      simp at hw
      exact ⟨0, by omega⟩
    | succ d' =>
      have hcq_le : c * q ≤ w := by
        rcases Nat.lt_or_ge w (c * q) with hlt | hge
        · exfalso
          have hmul : (d' + 1) * w < (d' + 1) * (c * q) :=
            Nat.mul_lt_mul_of_pos_left hlt (by omega)
          omega
        · exact hge
      refine ⟨w - c * q, ?_⟩
      have hsplit : w = c * q + (w - c * q) := by omega
      have hw' : (d' + 1) * (c * q) + n = (d' + 1) * (c * q) + (d' + 1) * (w - c * q) := by
        calc
          (d' + 1) * (c * q) + n = (d' + 1) * w := hw
          _ = (d' + 1) * (c * q + (w - c * q)) := by rw [← hsplit]
          _ = (d' + 1) * (c * q) + (d' + 1) * (w - c * q) := by rw [Nat.mul_add]
      omega
  · intro ⟨w, hw⟩
    refine ⟨c * q + w, ?_⟩
    rw [Nat.mul_add, hw]

/-- Conway Piecewise-Linear Equivalence: every FRACTRAN program's active rule `(num, den)`
    depends solely on `n % (denomProd prog)`—making FRACTRAN a generalized Collatz map. -/
theorem fractran_rule_depends_only_on_mod (prog : FractranProg) (m n : Nat)
    (h : m % denomProd prog = n % denomProd prog) :
    matchingRule prog m = matchingRule prog n := by
  induction prog with
  | nil => rfl
  | cons rule rest ih =>
    rcases rule with ⟨num, den⟩
    simp only [denomProd] at h
    let D := if 1 ≤ den then den else 1
    let R := denomProd rest
    have hD_pos : 1 ≤ D := by dsimp [D]; split <;> omega
    have hR_pos : 1 ≤ R := denomProd_pos rest
    have hDR_pos : 1 ≤ D * R := by
      have hmul : 1 * 1 ≤ D * R := Nat.mul_le_mul hD_pos hR_pos
      omega
    have hmod_R : m % R = n % R := by
      have hdm := Nat.div_add_mod m (D * R)
      have hdn := Nat.div_add_mod n (D * R)
      have hm_eq : m % R = (m % (D * R)) % R := by
        calc
          m % R = (R * (D * (m / (D * R))) + m % (D * R)) % R := by
            rw [← Nat.mul_assoc, Nat.mul_comm R D, hdm]
          _ = (m % (D * R) + (D * (m / (D * R))) * R) % R := by
            rw [Nat.add_comm, Nat.mul_comm R (D * (m / (D * R)))]
          _ = (m % (D * R)) % R := Nat.add_mul_mod_self_right _ _ _
      have hn_eq : n % R = (n % (D * R)) % R := by
        calc
          n % R = (R * (D * (n / (D * R))) + n % (D * R)) % R := by
            rw [← Nat.mul_assoc, Nat.mul_comm R D, hdn]
          _ = (n % (D * R) + (D * (n / (D * R))) * R) % R := by
            rw [Nat.add_comm, Nat.mul_comm R (D * (n / (D * R)))]
          _ = (n % (D * R)) % R := Nat.add_mul_mod_self_right _ _ _
      rw [hm_eq, hn_eq, h]
    have hih := ih hmod_R
    simp only [matchingRule]
    rcases Nat.lt_or_ge den 1 with hlt | hge
    · have hnot : ¬ (1 ≤ den ∧ den ∣ m) := by omega
      have hnot' : ¬ (1 ≤ den ∧ den ∣ n) := by omega
      simp [hnot, hnot', hih]
    · have hD_eq : D = den := by dsimp [D]; simp [hge]
      have hdvd_DR : den ∣ D * R := ⟨R, by rw [hD_eq]⟩
      have hdvd_m : den ∣ m ↔ den ∣ m % (D * R) := by
        have hdm := Nat.div_add_mod m (D * R)
        have heq := dvd_iff_dvd_mul_add den (D * R) (m / (D * R)) (m % (D * R)) hdvd_DR
        rwa [hdm] at heq
      have hdvd_n : den ∣ n ↔ den ∣ n % (D * R) := by
        have hdn := Nat.div_add_mod n (D * R)
        have heq := dvd_iff_dvd_mul_add den (D * R) (n / (D * R)) (n % (D * R)) hdvd_DR
        rwa [hdn] at heq
      have hdvd_eq : den ∣ m ↔ den ∣ n := by
        rw [hdvd_m, hdvd_n, h]
      by_cases hm_d : den ∣ m
      · have hn_d : den ∣ n := hdvd_eq.mp hm_d
        simp [hge, hm_d, hn_d]
      · have hn_d : ¬ (den ∣ n) := fun hn => hm_d (hdvd_eq.mpr hn)
        simp [hge, hm_d, hn_d, hih]

/-- Universal 2-Counter Minsky Register Machine instructions. -/
inductive MinskyInstr where
  | inc0 (next : Nat)
  | inc1 (next : Nat)
  | jzdec0 (nextDec nextZero : Nat)
  | jzdec1 (nextDec nextZero : Nat)
  | halt
deriving DecidableEq, Repr

def instrBounded (numStates : Nat) : MinskyInstr → Prop
  | .inc0 s' => s' < numStates
  | .inc1 s' => s' < numStates
  | .jzdec0 sDec sZero => sDec < numStates ∧ sZero < numStates
  | .jzdec1 sDec sZero => sDec < numStates ∧ sZero < numStates
  | .halt => True

def minskyStep (prog : Nat → MinskyInstr) (cfg : Nat × Nat × Nat) : Option (Nat × Nat × Nat) :=
  let (s, r0, r1) := cfg
  match prog s with
  | .inc0 s' => some (s', r0 + 1, r1)
  | .inc1 s' => some (s', r0, r1 + 1)
  | .jzdec0 sDec sZero =>
    match r0 with
    | 0 => some (sZero, 0, r1)
    | c + 1 => some (sDec, c, r1)
  | .jzdec1 sDec sZero =>
    match r1 with
    | 0 => some (sZero, r0, 0)
    | c + 1 => some (sDec, r0, c)
  | .halt => none

def iterMinskyOpt : Nat → (Nat → MinskyInstr) → (Nat × Nat × Nat) → Option (Nat × Nat × Nat)
  | 0, _, cfg => some cfg
  | k + 1, prog, cfg =>
    match minskyStep prog cfg with
    | some cfg' => iterMinskyOpt k prog cfg'
    | none => none

/-- Validity condition for prime-like state tags `tag : Nat → Nat` coprime to `2`, `3`, and each other. -/
def ValidStateTags (numStates : Nat) (tag : Nat → Nat) : Prop :=
  (∀ s, s < numStates → 2 ≤ tag s ∧ (tag s).Coprime 2 ∧ (tag s).Coprime 3) ∧
  (∀ s1 s2, s1 < numStates → s2 < numStates → s1 ≠ s2 → (tag s1).Coprime (tag s2))

/-- Gödel encoding of Minsky machine state `(s, r0, r1)` as `tag s * 2^r0 * 3^r1`. -/
def encodeCfg (tag : Nat → Nat) (cfg : Nat × Nat × Nat) : Nat :=
  tag cfg.1 * 2 ^ cfg.2.1 * 3 ^ cfg.2.2

def compileInstr (tag : Nat → Nat) (s : Nat) : MinskyInstr → FractranProg
  | .inc0 s' => [(2 * tag s', tag s)]
  | .inc1 s' => [(3 * tag s', tag s)]
  | .jzdec0 sDec sZero => [(tag sDec, 2 * tag s), (tag sZero, tag s)]
  | .jzdec1 sDec sZero => [(tag sDec, 3 * tag s), (tag sZero, tag s)]
  | .halt => []

def compileRange (tag : Nat → Nat) (prog : Nat → MinskyInstr) : Nat → FractranProg
  | 0 => []
  | m + 1 => compileRange tag prog m ++ compileInstr tag m (prog m)

private theorem matchingRule_append_none (p1 p2 : FractranProg) (n : Nat)
    (h : matchingRule p1 n = none) :
    matchingRule (p1 ++ p2) n = matchingRule p2 n := by
  induction p1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨num, den⟩
    simp only [matchingRule] at h
    split at h
    · contradiction
    · simp only [List.cons_append, matchingRule]
      split
      · contradiction
      · exact ih h

private theorem matchingRule_append_some (p1 p2 : FractranProg) (n : Nat) (r : Nat × Nat)
    (h : matchingRule p1 n = some r) :
    matchingRule (p1 ++ p2) n = some r := by
  induction p1 with
  | nil => simp [matchingRule] at h
  | cons hd tl ih =>
    rcases hd with ⟨num, den⟩
    simp only [matchingRule] at h
    split at h
    · simp only [List.cons_append, matchingRule]
      split
      · exact h
      · contradiction
    · simp only [List.cons_append, matchingRule]
      split
      · contradiction
      · exact ih h

private theorem coprime_not_dvd_gt_one {a b : Nat} (ha : 2 ≤ a) (hcop : a.Coprime b) : ¬ (a ∣ b) := by
  intro hdvd
  have hgcd : a ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_refl a) hdvd
  rw [hcop] at hgcd
  have hle : a ≤ 1 := Nat.le_of_dvd (by omega) hgcd
  omega

private theorem three_pow_mod_two (r : Nat) : 3 ^ r % 2 = 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.pow_succ]
    omega

private theorem two_pow_mod_three_ne_zero (r : Nat) : 2 ^ r % 3 ≠ 0 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.pow_succ]
    omega

private theorem compileInstr_skips_other_state (numStates : Nat) (tag : Nat → Nat)
    (hvalid : ValidStateTags numStates tag) (s1 s r0 r1 : Nat)
    (hs1 : s1 < numStates) (hs : s < numStates) (hne : s1 ≠ s) (instr : MinskyInstr) :
    matchingRule (compileInstr tag s1 instr) (encodeCfg tag (s, r0, r1)) = none := by
  have ht1 := hvalid.1 s1 hs1
  have hcop_s : (tag s1).Coprime (tag s) := hvalid.2 s1 s hs1 hs hne
  have hcop_enc : (tag s1).Coprime (encodeCfg tag (s, r0, r1)) := by
    unfold encodeCfg
    dsimp only
    rw [Nat.mul_assoc]
    apply Nat.Coprime.mul_right hcop_s
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right r0 ht1.2.1
    · exact Nat.Coprime.pow_right r1 ht1.2.2
  have hnot_dvd : ¬ (tag s1 ∣ encodeCfg tag (s, r0, r1)) :=
    coprime_not_dvd_gt_one ht1.1 hcop_enc
  have hnot_2 : ¬ (2 * tag s1 ∣ encodeCfg tag (s, r0, r1)) := by
    intro h2
    exact hnot_dvd (Nat.dvd_trans ⟨2, by rw [Nat.mul_comm]⟩ h2)
  have hnot_3 : ¬ (3 * tag s1 ∣ encodeCfg tag (s, r0, r1)) := by
    intro h3
    exact hnot_dvd (Nat.dvd_trans ⟨3, by rw [Nat.mul_comm]⟩ h3)
  cases instr <;> simp [compileInstr, matchingRule, hnot_dvd, hnot_2, hnot_3]

private def instrRule (tag : Nat → Nat) (s : Nat) (instr : MinskyInstr) (r0 r1 : Nat) :
    Option (Nat × Nat) :=
  match instr with
  | .inc0 s' => some (2 * tag s', tag s)
  | .inc1 s' => some (3 * tag s', tag s)
  | .jzdec0 sDec sZero =>
    match r0 with
    | 0 => some (tag sZero, tag s)
    | _ + 1 => some (tag sDec, 2 * tag s)
  | .jzdec1 sDec sZero =>
    match r1 with
    | 0 => some (tag sZero, tag s)
    | _ + 1 => some (tag sDec, 3 * tag s)
  | .halt => none

private theorem jzdec0_factor (t c r1 : Nat) :
    t * 2 ^ (c + 1) * 3 ^ r1 = (2 * t) * (2 ^ c * 3 ^ r1) := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ c) 2, ← Nat.mul_assoc t 2 (2 ^ c),
      Nat.mul_comm t 2, Nat.mul_assoc (2 * t) (2 ^ c) (3 ^ r1)]

private theorem jzdec1_factor (t r0 c : Nat) :
    t * 2 ^ r0 * 3 ^ (c + 1) = (3 * t) * (2 ^ r0 * 3 ^ c) := by
  rw [Nat.pow_succ, Nat.mul_comm (3 ^ c) 3, ← Nat.mul_assoc (t * 2 ^ r0) 3 (3 ^ c),
      Nat.mul_comm (t * 2 ^ r0) 3, ← Nat.mul_assoc 3 t (2 ^ r0),
      Nat.mul_assoc (3 * t) (2 ^ r0) (3 ^ c)]

private theorem compileInstr_matches_instrRule (numStates : Nat) (tag : Nat → Nat)
    (hvalid : ValidStateTags numStates tag) (s r0 r1 : Nat) (hs : s < numStates)
    (instr : MinskyInstr) :
    matchingRule (compileInstr tag s instr) (encodeCfg tag (s, r0, r1)) =
      instrRule tag s instr r0 r1 := by
  have hts := (hvalid.1 s hs).1
  have hts1 : 1 ≤ tag s := by omega
  have hdvd_ts : tag s ∣ encodeCfg tag (s, r0, r1) := by
    refine ⟨2 ^ r0 * 3 ^ r1, ?_⟩
    simp [encodeCfg, Nat.mul_assoc]
  cases instr with
  | inc0 s' =>
    simp [compileInstr, matchingRule, instrRule, hts1, hdvd_ts]
  | inc1 s' =>
    simp [compileInstr, matchingRule, instrRule, hts1, hdvd_ts]
  | jzdec0 sDec sZero =>
    cases r0 with
    | zero =>
      have hnot2 : ¬ (2 * tag s ∣ encodeCfg tag (s, 0, r1)) := by
        intro ⟨q, hq⟩
        simp [encodeCfg] at hq
        have hmul : tag s * 3 ^ r1 = tag s * (2 * q) := by
          rw [hq, Nat.mul_comm 2 (tag s), Nat.mul_assoc]
        have h3 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < tag s) hmul
        have hmod := three_pow_mod_two r1
        omega
      simp [compileInstr, matchingRule, instrRule, hts1, hdvd_ts, hnot2]
    | succ c =>
      have hdvd2 : 2 * tag s ∣ encodeCfg tag (s, c + 1, r1) := by
        refine ⟨2 ^ c * 3 ^ r1, ?_⟩
        dsimp only [encodeCfg]
        exact jzdec0_factor (tag s) c r1
      have hle2 : 1 ≤ 2 * tag s := by omega
      simp [compileInstr, matchingRule, instrRule, hle2, hdvd2]
  | jzdec1 sDec sZero =>
    cases r1 with
    | zero =>
      have hnot3 : ¬ (3 * tag s ∣ encodeCfg tag (s, r0, 0)) := by
        intro ⟨q, hq⟩
        simp [encodeCfg] at hq
        have hmul : tag s * 2 ^ r0 = tag s * (3 * q) := by
          rw [hq, Nat.mul_comm 3 (tag s), Nat.mul_assoc]
        have h2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < tag s) hmul
        have hmod := two_pow_mod_three_ne_zero r0
        omega
      simp [compileInstr, matchingRule, instrRule, hts1, hdvd_ts, hnot3]
    | succ c =>
      have hdvd3 : 3 * tag s ∣ encodeCfg tag (s, r0, c + 1) := by
        refine ⟨2 ^ r0 * 3 ^ c, ?_⟩
        dsimp only [encodeCfg]
        exact jzdec1_factor (tag s) r0 c
      have hle3 : 1 ≤ 3 * tag s := by omega
      simp [compileInstr, matchingRule, instrRule, hle3, hdvd3]
  | halt =>
    simp [compileInstr, matchingRule, instrRule]

private theorem matchingRule_compileRange (numStates : Nat) (tag : Nat → Nat)
    (prog : Nat → MinskyInstr) (hvalid : ValidStateTags numStates tag) :
    ∀ K, K ≤ numStates → ∀ s r0 r1, s < numStates →
      matchingRule (compileRange tag prog K) (encodeCfg tag (s, r0, r1)) =
        if s < K then instrRule tag s (prog s) r0 r1 else none := by
  intro K
  induction K with
  | zero =>
    intro _ s r0 r1 _
    simp [compileRange, matchingRule]
  | succ K ih =>
    intro hK s r0 r1 hs
    have ih' := ih (by omega) s r0 r1 hs
    simp only [compileRange]
    rcases Nat.lt_or_ge s K with hlt | hge
    · have hlt' : s < K + 1 := by omega
      simp only [hlt, ↓reduceIte] at ih'
      simp only [hlt', ↓reduceIte]
      cases hres : instrRule tag s (prog s) r0 r1 with
      | some r =>
        rw [hres] at ih'
        exact matchingRule_append_some _ _ _ r ih'
      | none =>
        rw [hres] at ih'
        rw [matchingRule_append_none _ _ _ ih']
        exact compileInstr_skips_other_state numStates tag hvalid K s r0 r1 (by omega) hs (by omega) (prog K)
    · have hs_not_lt : ¬ (s < K) := by omega
      simp only [hs_not_lt, ↓reduceIte] at ih'
      rw [matchingRule_append_none _ _ _ ih']
      cases Nat.eq_or_lt_of_le hge with
      | inl hKs =>
        rw [← hKs]
        simp only [Nat.lt_succ_self, ↓reduceIte]
        exact compileInstr_matches_instrRule numStates tag hvalid K r0 r1 (by omega) (prog K)
      | inr hKlt =>
        have hnot' : ¬ (s < K + 1) := by omega
        simp only [hnot', ↓reduceIte]
        exact compileInstr_skips_other_state numStates tag hvalid K s r0 r1 (by omega) hs (by omega) (prog K)

/-- Exact Single-Step Simulation: every transition of a bounded 2-counter Minsky register machine
    is simulated step-for-step by `fractranStep (compileRange tag prog numStates)`. -/
theorem compileMinsky_simulates_step (numStates : Nat) (tag : Nat → Nat)
    (prog : Nat → MinskyInstr) (hvalid : ValidStateTags numStates tag)
    (cfg : Nat × Nat × Nat) (hs : cfg.1 < numStates) :
    fractranStep (compileRange tag prog numStates) (encodeCfg tag cfg) =
      (minskyStep prog cfg).map (encodeCfg tag) := by
  rcases cfg with ⟨s, r0, r1⟩
  dsimp only at hs
  have hmatch := matchingRule_compileRange numStates tag prog hvalid numStates (Nat.le_refl _) s r0 r1 hs
  simp only [hs, ↓reduceIte] at hmatch
  unfold fractranStep
  rw [hmatch]
  have hts_pos : 0 < tag s := by have := (hvalid.1 s hs).1; omega
  cases hinst : prog s with
  | inc0 s' =>
    simp only [minskyStep, hinst, instrRule, Option.map]
    congr 1
    have hnum : encodeCfg tag (s, r0, r1) = tag s * (2 ^ r0 * 3 ^ r1) := by
      simp [encodeCfg, Nat.mul_assoc]
    rw [hnum, Nat.mul_div_right _ hts_pos]
    simp only [encodeCfg, Nat.pow_succ]
    rw [Nat.mul_comm (2 ^ r0 * 3 ^ r1) (2 * tag s'),
        Nat.mul_comm 2 (tag s'), Nat.mul_assoc (tag s') 2 (2 ^ r0 * 3 ^ r1),
        Nat.mul_left_comm 2 (2 ^ r0) (3 ^ r1), ← Nat.mul_assoc (2 ^ r0) 2 (3 ^ r1),
        ← Nat.mul_assoc (tag s') (2 ^ r0 * 2) (3 ^ r1)]
  | inc1 s' =>
    simp only [minskyStep, hinst, instrRule, Option.map]
    congr 1
    have hnum : encodeCfg tag (s, r0, r1) = tag s * (2 ^ r0 * 3 ^ r1) := by
      simp [encodeCfg, Nat.mul_assoc]
    rw [hnum, Nat.mul_div_right _ hts_pos]
    simp only [encodeCfg, Nat.pow_succ]
    rw [Nat.mul_comm (2 ^ r0 * 3 ^ r1) (3 * tag s'),
        Nat.mul_comm 3 (tag s'), Nat.mul_assoc (tag s') 3 (2 ^ r0 * 3 ^ r1),
        Nat.mul_left_comm 3 (2 ^ r0) (3 ^ r1), Nat.mul_comm 3 (3 ^ r1),
        ← Nat.mul_assoc (tag s') (2 ^ r0) (3 ^ r1 * 3)]
  | jzdec0 sDec sZero =>
    cases r0 with
    | zero =>
      simp only [minskyStep, hinst, instrRule, Option.map]
      congr 1
      have hnum : encodeCfg tag (s, 0, r1) = tag s * 3 ^ r1 := by simp [encodeCfg]
      rw [hnum, Nat.mul_div_right _ hts_pos]
      simp [encodeCfg, Nat.mul_comm]
    | succ c =>
      simp only [minskyStep, hinst, instrRule, Option.map]
      congr 1
      have h2ts_pos : 0 < 2 * tag s := by omega
      have hnum : encodeCfg tag (s, c + 1, r1) = (2 * tag s) * (2 ^ c * 3 ^ r1) := by
        dsimp only [encodeCfg]
        exact jzdec0_factor (tag s) c r1
      rw [hnum, Nat.mul_div_right _ h2ts_pos]
      simp [encodeCfg, Nat.mul_comm, Nat.mul_assoc]
  | jzdec1 sDec sZero =>
    cases r1 with
    | zero =>
      simp only [minskyStep, hinst, instrRule, Option.map]
      congr 1
      have hnum : encodeCfg tag (s, r0, 0) = tag s * 2 ^ r0 := by simp [encodeCfg]
      rw [hnum, Nat.mul_div_right _ hts_pos]
      simp [encodeCfg, Nat.mul_comm]
    | succ c =>
      simp only [minskyStep, hinst, instrRule, Option.map]
      congr 1
      have h3ts_pos : 0 < 3 * tag s := by omega
      have hnum : encodeCfg tag (s, r0, c + 1) = (3 * tag s) * (2 ^ r0 * 3 ^ c) := by
        dsimp only [encodeCfg]
        exact jzdec1_factor (tag s) r0 c
      rw [hnum, Nat.mul_div_right _ h3ts_pos]
      simp [encodeCfg, Nat.mul_comm, Nat.mul_assoc]
  | halt =>
    simp [minskyStep, hinst, instrRule]

private theorem minskyStep_bounded (numStates : Nat) (prog : Nat → MinskyInstr)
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

/-- Exact Multi-Step Simulation: `k` steps of any bounded Minsky register machine
    are simulated identically by `k` steps of its compiled FRACTRAN generalized-Collatz program. -/
theorem compileMinsky_simulates_steps (numStates : Nat) (tag : Nat → Nat)
    (prog : Nat → MinskyInstr) (hvalid : ValidStateTags numStates tag)
    (hb : ∀ s, s < numStates → instrBounded numStates (prog s)) :
    ∀ k cfg, cfg.1 < numStates →
      iterFractranOpt k (compileRange tag prog numStates) (encodeCfg tag cfg) =
        (iterMinskyOpt k prog cfg).map (encodeCfg tag) := by
  intro k
  induction k with
  | zero =>
    intro cfg _
    rfl
  | succ k ih =>
    intro cfg hs
    simp only [iterFractranOpt, iterMinskyOpt]
    rw [compileMinsky_simulates_step numStates tag prog hvalid cfg hs]
    cases hstep : minskyStep prog cfg with
    | none => rfl
    | some cfg' =>
      simp only [Option.map]
      have hs' := minskyStep_bounded numStates prog hb hs hstep
      exact ih cfg' hs'

/-- Concrete 3-state Minsky register machine computing `r1 := r0 + r1` (5 steps on `r0 = 2`). -/
def demoProg : Nat → MinskyInstr
  | 0 => .jzdec0 1 2
  | 1 => .inc1 0
  | _ => .halt

def demoTags : Nat → Nat
  | 0 => 5
  | 1 => 7
  | _ => 11

def demoFractran : FractranProg :=
  compileRange demoTags demoProg 3

theorem demo_minsky_fractran_verified :
    iterMinskyOpt 5 demoProg (0, 2, 1) = some (2, 0, 3) ∧
    iterFractranOpt 5 demoFractran (encodeCfg demoTags (0, 2, 1)) =
      some (encodeCfg demoTags (2, 0, 3)) ∧
    encodeCfg demoTags (2, 0, 3) = 297 := by
  decide

end CollatzLean
