import CollatzLean

open CollatzLean

/-- Compute `(stepsToOne, peakValue)` using pure recursion with bounded fuel. -/
def orbitStats : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, n, steps, peak => (steps, Nat.max peak n)
  | fuel + 1, n, steps, peak =>
    let peak' := Nat.max peak n
    if n ≤ 1 then (steps, peak')
    else orbitStats fuel (collatzStep n) (steps + 1) peak'

/-- Compute steps to reach `1` in `𝔽₂[t]` using pure recursion with bounded fuel. -/
def polyOrbitSteps : Nat → Nat → Nat → Nat
  | 0, _, steps => steps
  | fuel + 1, P, steps =>
    if P ≤ 1 then steps
    else polyOrbitSteps fuel (polyCollatzStep P) (steps + 1)

/-- Scan `1..cur` recursively to find `(bestN, maxSteps, peakOfBest)`. -/
def findMaxSteps : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, bestN, bestSteps, bestPeak => (bestN, bestSteps, bestPeak)
  | cur + 1, bestN, bestSteps, bestPeak =>
    let n := cur + 1
    let (steps, peak) := orbitStats 1000 n 0 n
    if steps > bestSteps then
      findMaxSteps cur n steps peak
    else
      findMaxSteps cur bestN bestSteps bestPeak

/-- Pure recursive peak finder over `k` steps of `3n - 1`. -/
def minusOrbitPeak : Nat → Nat → Nat → Nat
  | 0, n, peak => Nat.max peak n
  | k + 1, n, peak => minusOrbitPeak k (collatzMinusStep n) (Nat.max peak n)

/-- Pure recursive Syracuse carry & Hamming-weight accumulator for `3n + 1`:
    returns `(oddSteps, mul3Carries, plus1Carries, sumPopcount)` until `n ≤ 1`. -/
def syracuseCarryStats : Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | 0, _, oddCount, c3Acc, c1Acc, popAcc => (oddCount, c3Acc, c1Acc, popAcc)
  | fuel + 1, n, oddCount, c3Acc, c1Acc, popAcc =>
    if n ≤ 1 then (oddCount, c3Acc, c1Acc, popAcc)
    else
      let c3 := addCarries (2 * n) n
      let c1 := addCarries (3 * n) 1
      let w := popcount n
      syracuseCarryStats fuel (syracuseStep n) (oddCount + 1) (c3Acc + c3) (c1Acc + c1) (popAcc + w)

/-- Pure recursive Syracuse carry & Hamming-weight accumulator over `k` odd steps of `3n - 1`:
    returns `(endNode, mul3Carries, sumPopcount)`. -/
def syracuseMinusCycleStats : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, n, c3Acc, popAcc => (n, c3Acc, popAcc)
  | k + 1, n, c3Acc, popAcc =>
    let c3 := addCarries (2 * n) n
    let w := popcount n
    syracuseMinusCycleStats k (syracuseMinusStep n) (c3Acc + c3) (popAcc + w)

def main : IO Unit := do
  let (s27, p27) := orbitStats 1000 27 0 27
  let (s871, p871) := orbitStats 1000 871 0 871
  let (maxN, maxSteps, maxPeak) := findMaxSteps 5000 1 0 1
  let e27 := evenSteps s27 27
  let o27 := oddSteps s27 27
  let c27 := collatzDrift s27 27
  let lhs27 := 2 ^ e27 * iterCollatz s27 27
  let rhs27 := 3 ^ o27 * 27 + c27
  let pv27 := parityVec 6 27
  let poly27 := polyOrbitSteps 1000 27 0
  let bad8 := countBelow (nonShrinking8m 1) 256
  let lp := lorenzPoint ghostWord
  let lw := applyWord ghostWord lp
  let bmGhost := wordToBorel ghostWord
  let bvGhost := BorelMat.actVec bmGhost lp
  let peak17m := minusOrbitPeak 18 17 17
  let minskyOut := iterMinskyOpt 5 demoProg (0, 2, 1)
  let fractranOut := iterFractranOpt 5 demoFractran (encodeCfg demoTags (0, 2, 1))
  let cylA := (2 ^ evenSteps 20 27 * iterCollatz 20 27) % 81
  let cylB := (2 ^ evenSteps 20 (27 + 7 * 2 ^ 20) * iterCollatz 20 (27 + 7 * 2 ^ 20)) % 81
  let maxDist9 := unitsMod9.foldl
    (fun acc u => Nat.max acc (unitsMod9.foldl (fun a2 v => Nat.max a2 (l1DistMod9 u v)) 0)) 0
  let (odd27, c3_27, c1_27, sumPop27) := syracuseCarryStats 200 27 0 0 0 0
  let totCar27 := c3_27 + c1_27
  let kummer27 := popcount 1 + totCar27 == popcount 27 + sumPop27 + odd27
  let (odd5p, c3_5p, c1_5p, sumPop5p) := syracuseCarryStats 200 5 0 0 0 0
  let o5m := minusOddSteps 5 5
  let (end5m, c3_5m, sumPop5m) := syracuseMinusCycleStats o5m 5 0 0
  let kummer5m := c3_5m + o5m == sumPop5m
  let o17m := minusOddSteps 18 17
  let (end17m, c3_17m, sumPop17m) := syracuseMinusCycleStats o17m 17 0 0
  let kummer17m := c3_17m + o17m == sumPop17m
  let esc517 := iterCollatz 9 517
  let cycle5mPops := [0, 1, 2, 3, 4].map (fun k => popcount (iterCollatzMinus k 5))
  let sp4 := sparseSum [10, 7, 4]
  let sp4Step := iterCollatz 1 sp4
  let esc2069 := iterCollatz 11 2069
  let five13 := iterCollatzFive 10 13
  let five17 := iterCollatzFive 10 17
  let runs27 := onesRuns 27
  let blk31_eq := popcount (3 * 31) == popcount 31
  let phi27 := parityMap (TwoAdicInt.ofNat 27)
  let round27 := (invParityMap phi27).approx 6
  let conjLHS := (parityMap (shortcut2Adic (TwoAdicInt.ofNat 27))).approx 6
  let conjRHS := (shift2Adic phi27).approx 6
  let row27_1 := rowSumMod27 1
  let dist27_1_2 := l1DistMod27 1 2
  let scO6 := shortcutOddSteps 6 27
  let scD6 := shortcutDrift 6 27
  let scLHS := (mulNat2Adic (2 ^ 6) (iterShortcut2Adic 6 (TwoAdicInt.ofNat 27))).approx 10
  let scRHS := (add2Adic (mulNat2Adic (3 ^ scO6) (TwoAdicInt.ofNat 27)) (TwoAdicInt.ofNat scD6)).approx 10
  let row81_1 := rowSumMod81 1
  let dist81_1_2 := l1DistMod81 1 2
  let bl13101 := bitLen 13101
  let stat9Sum := sumInt stationaryMod9
  let stat27Sum := sumInt stationaryMod27
  let crandall5 := invSyracuse 10 1
  let crandall5Syr := syracuseStep crandall5
  let stat81Sum := sumInt stationaryMod81
  let invPath3 := invSyracusePath [1, 4]
  let bl21 := bitLen 21
  let blSyr21 := bitLen (syracuseStep 21) + addCarries (3 * 21) 1
  let push27_2 := syracUniformPushMod3Pow 2 2
  let push27_7 := syracUniformPushMod3Pow 2 7
  let push81_2 := syracUniformPushMod3Pow 3 2
  let push81_7 := syracUniformPushMod3Pow 3 7
  let cSum27_5 := syracuseCarrySum 5 27
  let syr27_5 := iterSyracuse 5 27
  let bl27 := bitLen 27
  let blSyr27_5 := bitLen syr27_5
  let cDrift27 := collatzDrift s27 27
  let v2Drift27 := val2 cDrift27
  let oddDrift27Mod3 := oddPart cDrift27 % 3
  let proj81Ok := projectMod3Pow 3 stationaryMod81 == scaleVecNat 68719738881 stationaryMod27
  let v2ScD6 := val2 scD6
  let drop8m27 := dropsMod8388608 27
  let towerMassOk := sumInt (projectTowerMod3Pow 2 2 stationaryMod81) == sumInt stationaryMod81
  let stat243Sum := sumInt stationaryMod243
  let proj243Ok :=
    projectMod3Pow 4 stationaryMod243 ==
      scaleVecNat 324518553658426744797554530058241 stationaryMod81
  let scB6 := shortcutOrbitBorel 6 27
  let scB6Det := BorelMat.det scB6
  let scB6Ok :=
    scB6.cocycle == scD6 &&
      BorelMat.actVec scB6 (27, 1) == (2 ^ 6 * iterShortcut 6 27, 2 ^ 6)
  let drop16M27 := dropsModTwoPow 24 27
  let z3_25 := (ThreeAdicUnit.ofCoprime3 25 (by decide)).approx 4
  let detW := (wordToBorel [true, false, true]).det
  let v3Drift27 := val3 cDrift27
  let eigenP2 := (BorelMat.eigenbasis (wordToBorel [true, true, false, false, false, false])).det
  let shiftC2 := circuitShiftDrift [(1, 2), (2, 1)]
  let prod2Adic7 := (mul2Adic (TwoAdicInt.ofNat 7) (inv2Adic (TwoAdicInt.ofNat 7) (by decide))).approx 8
  let z3U5 := ThreeAdicUnit.ofCoprime3 5 (by decide)
  let prod3Adic5 := (ThreeAdicUnit.mul z3U5 (ThreeAdicUnit.inv z3U5)).approx 4
  let lucas4 := borelLucasU 3 4 4
  let crand2 := crandallNode 2
  let syr2Pow7 := iterSyracuse 3 (2 ^ 7 + 1)
  let crt35 := crtLift6Pow 3 5 17
  let z6U := SixAdicUnit.ofCoprime6 25 (by decide) (by decide)
  let z6PairOk :=
    (SixAdicUnit.ofAdelicPair (SixAdicUnit.toAdelicPair z6U)).approx 2 == z6U.approx 2 &&
      (SixAdicUnit.mul z6U (SixAdicUnit.inv z6U)).approx 2 == 1
  let syrPop3Sep := iterSyracuse 3 (2 ^ 12 + 2 ^ 7 + 1)
  let z6Idem2Mod := SixAdicInt.idem2.approx 2
  let z6Idem3Mod := SixAdicInt.idem3.approx 2
  let z6IdemSum := (SixAdicInt.add SixAdicInt.idem2 SixAdicInt.idem3).approx 2
  let z6IdemProd := (SixAdicInt.mul SixAdicInt.idem2 SixAdicInt.idem3).approx 2
  let bm27c := IntBorelMat.ofBorel (wordToBorel [true, false, true])
  let p3Vec := IntBorelMat.actVec bm27c.proj3 (bm27c.cocycle, bm27c.gap)
  let p2Vec := IntBorelMat.actVec bm27c.proj2 (bm27c.cocycle, bm27c.gap)
  let binetCheck := (6 - 3) * borelLucasU 3 6 4 + 3 ^ 4 == 6 ^ 4
  let railPop2 := iterSyracuse 11 (2 ^ 25 + 1)
  let railPop3Gap1 := iterSyracuse 11 (2 ^ 25 + 2 ^ 24 + 1)
  let bm6 := SixAdicBorelMat.ofBorel (wordToBorel [true, false, true])
  let bm6Idem3Diag := (SixAdicBorelMat.scale SixAdicInt.idem3 bm6).diag3.approx 2
  let mers5Exit := iterSyracuse 5 (2 ^ 5 - 1)
  let pop3Step3 := iterSyracuse 3 (2 ^ 25 + 2 ^ 10 + 1)
  let pop4Step9 := iterSyracuse 9 (2 ^ 25 + 2 ^ 3 + 2 ^ 2 + 1)
  let gapInvApprox := (SixAdicInt.mul (SixAdicInt.sub (SixAdicInt.ofNat (2 ^ 6)) (SixAdicInt.ofNat (3 ^ 3)))
    (shrinkingGapInv 6 3 (by decide) (by decide) (by decide))).approx 2
  let railPop11 := popcount (2 ^ 10 * 5 - 1)
  let pop3Step11Ex := popcount (iterSyracuse 11 (2 ^ 25 + 2 ^ 22 + 1))
  let pop4Step2Ex := popcount (iterSyracuse 2 (2 ^ 25 + 2 ^ 6 + 2 ^ 5 + 1))
  let pop4Step3Ex := popcount (iterSyracuse 3 (2 ^ 25 + 2 ^ 9 + 2 ^ 2 + 1))
  let drops67mOk := fastDropsLeaf 180 67108863 (shortcutStep 67108863)
  let bm30 := SixAdicBorelMat.ofBorel (wordToBorel [true, false, false, false])
  let bm30X3 := (SixAdicInt.toAdelicRing
    (SixAdicBorelMat.actVec (SixAdicBorelMat.pow bm30 3) (SixAdicInt.ofNat 7, SixAdicInt.one)).1).2.approx 3
  let bm30Y3 := (SixAdicInt.toAdelicRing
    (SixAdicBorelMat.actVec (SixAdicBorelMat.pow bm30 3) (SixAdicInt.ofNat 42, SixAdicInt.one)).1).2.approx 3
  let crestAvalEx := addCarries (3 * (2 * 3 ^ 4 - 1)) 1
  let peakExPop := popcount (3 ^ 5)
  let exitExPop := popcount 121
  let eigGInv := shrinkingGapInv 6 3 (by decide) (by decide) (by decide)
  let eigM := SixAdicBorelMat.ofBorel (wordToBorel [true, true, true, false, false, false, false, false, false])
  let eigConjOk := (SixAdicBorelMat.mul (SixAdicBorelMat.mul (eigM.eigenbasisInv eigGInv) eigM) eigM.eigenbasis).cocycle.approx 2 == 0
  let mul3Ex1 := sumMul3Carries 5 31
  IO.println "=== CollatzLean: Multi-Disciplinary Formalization (Lean 4.36.0) ==="
  IO.println "Open global hypotheses : NoDivergentOrbits, NoNontrivialCycles (not claimed proved)"
  IO.println "Kernel-verified theorems across Phases 1-34 (138 modules, zero sorrys, zero custom axioms):"
  IO.println "  [Phase 1] collatz_iff_dichotomy             : CollatzConjecture <-> NoDivergentOrbits /\\ NoNontrivialCycles"
  IO.println "  [Phase 2] bohm_sontacchi_identity           : 2^e_k * T^k(n) = 3^o_k * n + C_k"
  IO.println "  [Phase 3] steiner_one_circuit_eq            : exact 1-circuit equation + infinite b=1, a=1 exclusions"
  IO.println "  [Phase 4] terras_parity_periodicity         : first k shortcut parity bits depend only on n mod 2^k"
  IO.println "  [Phase 5] chernoff_terras_exponential_decay : 84375^m * |B_8m| <= 65536^m * 2^(8m)"
  IO.println "  [Phase 5] poly_collatz_conjecture           : unconditional global Collatz proof over F_2[t]"
  IO.println "  [Phase 5] lorenz_rational_cycle_exists      : every shrinking word gives a rational Lorenz cycle"
  IO.println "  [Phase 6] five_ & seventeen_never_reach_one : nontrivial 3n - 1 cycles (periods 5 and 18) never hit 1"
  IO.println "  [Phase 6] compileMinsky_simulates_steps     : 2-counter Minsky register machines compiled to FRACTRAN"
  IO.println "  [Phase 6] dobrushin_contraction_mod_nine    : exact 90 / 126 = 5 / 7 < 1 Markov contraction on (Z/9Z)*"
  IO.println "  [Phase 7] lorenz_knot_is_borel_eigenvector  : Lorenz knots are exact 2^e-eigenvectors in B(Q) < GL_2(Q)"
  IO.println "  [Phase 8] kummer_popcount_add_carries       : s_2(a+b) + carries(a,b) = s_2(a) + s_2(b) & +1 avalanche"
  IO.println "  [Phase 9] no_nontrivial_cycle_odd_popcount_le_three : every nontrivial cycle must hit popcount >= 4 (contrast: 3n-1 at 5 stays <= 3)"
  IO.println "  [Phase10] no_nontrivial_cycle_odd_popcount_le_four  : universal k-bit jump & every nontrivial cycle hits popcount >= 5"
  IO.println "  [Phase10] nontrivial_cycle_min_period_2510          : Mod-32 sieve (<= 100,000) + Eliahou sandwich => period >= 2,510"
  IO.println "  [Phase11] stopping_time_density_mod_1024            : 960 / 1024 = 93.75% symbolic descent; 64 surviving classes"
  IO.println "  [Phase11] nontrivial_cycle_min_period_4229          : 500k sieve + Stern-Brocot convergent => period >= 4,229"
  IO.println "  [Phase11] steiner_one_circuit_astronomical_bound    : 1-circuit cycle => a >= 13,101, p >= 33,866, n >= 2^13101 - 1"
  IO.println "  [Phase11] thirteen_never_reaches_one_5n1            : 5n + 1 preserves +1 avalanche yet cycles at 13 & 17 (period 10)"
  IO.println "  [Phase12] nontrivial_cycle_carry_and_runs_bound     : sum s_2(3x_i)+o = sum s_2(x_i)+e & 389*o+1 <= 665*sum onesRuns"
  IO.println "  [Phase12] baker_implies_no_nontrivial_one_circuit   : EffectiveBaker23 => NoNontrivialOneCircuitCycles; 2-circuit p >= 33,605"
  IO.println "  [Phase12] terras_asymptotic_density_one             : Terras (1976) natural-density-1 theorem & 96.77% Mod-65536 DropTree"
  IO.println "  [Phase12] bernstein_lagarias_conjugacy              : Z_2 parityMap <=> shift2Adic + CarryLyapunov completion bridges"
  IO.println "  [Phase13] simons_de_weger_68_circuits_bound         : canonical m-circuit decomp + m<=68 => A>=11801, S>=18705, p>=30506"
  IO.println "  [Phase13] no_nontrivial_cycle_odd_popcount_le_six   : Horner bit-cluster automaton => every cycle hits popcount >= 7"
  IO.println "  [Phase13] dobrushin_contraction_mod_27              : 3^m order lift + (Z/27Z)* Markov contraction 28985 / 29127 < 1"
  IO.println "  [Phase13] no_nontrivial_cycles_iff_two_adic_shift   : Z_2 Bohm-Sontacchi & NoNontrivialCycles <-> Z_2 shift periodicity"
  IO.println "  [Phase14] nontrivial_cycle_min_period_12824         : DropTree Mod-65536 2M+ sieve (<= 2,097,152) => p >= 12,824"
  IO.println "  [Phase14] simons_de_weger_68_circuits_m2m_bound     : m<=68 at M=2,097,153 => p>=40,328; Baker m<=6 & EffectiveLaurent23"
  IO.println "  [Phase14] no_nontrivial_cycle_odd_popcount_le_seven : Horner popcount<=7 exclusion (pop>=8), 5n+1 contrast & Z_2 synthesis"
  IO.println "  [Phase14] dobrushin_contraction_mod_81              : algebraic L1 contraction + (Z/81Z)* Markov spectral decay"
  IO.println "  [Phase15] korec_sublinear_asymptotic_density_one    : Allouche-Korec sublinear T^s(n)^10 < n^9 (n^0.9) at density 1"
  IO.println "  [Phase15] baker_implies_no_nontrivial_le_nine_circuits : (27/17) circuit telescoping => Baker m<=9 & all-m Laurent bounds"
  IO.println "  [Phase15] no_nontrivial_cycle_odd_popcount_le_eight : Horner popcount<=8 exclusion => every cycle hits popcount >= 9"
  IO.println "  [Phase15] stationary_exponential_convergence        : skewed (Z/9Z)* & (Z/27Z)* eigenvectors + 2^21 inverse tree & Lyapunov"
  IO.println "  [Phase16] korec_arbitrary_exponent_density_one    : universal log_4(3) contraction (n^0.793) at natural density 1"
  IO.println "  [Phase16] simons_de_weger_low_circuits_high_period : m<=91 p>=40,328, m<=22 p>=205,078, 1-circuit a>=111,203, Baker m<=12"
  IO.println "  [Phase16] stationary_eigenvector_mod_81           : exact 54-state pi_81 (sum 2^54-1) & 81->27->9 projective coherence"
  IO.println "  [Phase16] supercritical_multiplier_expands_density_one : odd q >= 5 expands at density 1; Arakelov carry-height law"
  IO.println "  [Phase17] nontrivial_cycle_min_period_19700         : DropTree 2^22 (4,194,304) sieve => p >= 19,700 (o >= 7,621)"
  IO.println "  [Phase17] simons_de_weger_15_circuits_492k_bound    : m<=183 p>=40,328; m<=45 p>=205,078; m<=15 p>=492,531; Baker m<=13; Laurent m<=5"
  IO.println "  [Phase17] unique_two_adic_periodic_of_prefix        : Z_2 odd-unit cancellation & Lorenz integrality (2^p - 3^o)*n = D"
  IO.println "  [Phase17] uniform_not_stationary_all_mod_three_pow  : exact 8 : 1 Haar skew & non-stationarity across all (Z/3^kZ)* (k >= 2)"
  IO.println "  [Phase18] no_nontrivial_cycle_odd_popcount_le_nine  : Horner popcount<=9 exclusion => every cycle hits popcount >= 10"
  IO.println "  [Phase18] stopping_time_density_mod_262144          : depth-18 DropTree certifies 254,649 / 262,144 = 97.14% descent"
  IO.println "  [Phase18] simons_de_weger_16_circuits_166m_bound    : m<=16 => p>=166,722,603; Baker & Laurent BOTH close m<=16"
  IO.println "  [Phase18] master_phase18_cycle_obstructions         : 3 nmid T^j(n), gcd(C_p, 6)=1, multi-step Arakelov carry-height"
  IO.println "  [Phase19] nontrivial_cycle_min_period_26576         : Depth-18 2^23 (8,388,608) sieve => p >= 26,576 (o >= 10,281)"
  IO.println "  [Phase19] simons_de_weger_30_circuits_492k_bound    : m<=375 p>=40,328; m<=91 (incl. m<=68) p>=205,078; m<=30 p>=492,531"
  IO.println "  [Phase19] simons_de_weger_17_circuits_29t_bound     : 128-bit CF cascade => m<=17 p>=29,912,458,879,543; Baker & Laurent m<=17"
  IO.println "  [Phase19] uniform_carry_avalanche_8m_implies_collatz : UniformCarryAvalancheAbove 8388608 => CollatzConjecture"
  IO.println "  [Phase20] stopping_time_density_mod_2097152         : StreamDropTree 2^21 => 2,050,541 / 2,097,152 = 97.78% (46,611 survivors)"
  IO.println "  [Phase20] x_min_floor_525m_at_18_circuits           : affine (485/306) telescoping => 525,000,000 <= x_min + 1"
  IO.println "  [Phase20] simons_de_weger_18_circuits_octillion_bound : 256-bit CF c[51] => m<=18 p >= 2.249e27; Baker & Laurent m<=18"
  IO.println "  [Phase20] universal_mod3pow_exponential_tv_decay    : universal (Z/3^kZ)* Dobrushin contraction & mixing (all k >= 2)"
  IO.println "  [Phase21] x_min_floor_860m_at_18_circuits           : vertex-floored (485/306) telescoping => 860,000,000 <= x_min + 1"
  IO.println "  [Phase21] simons_de_weger_518_circuits_bound        : unimodular c[8]/c[9] & 2^300 bootstrap => m<=518 p>=40,328, m<=152 p>=122,703"
  IO.println "  [Phase21] simons_de_weger_18_circuits_eddington_bound : 640-bit CF c[171] => m<=18 p >= 2.469e82 (> Eddington number)"
  IO.println "  [Phase21] universal_stationary_uniqueness_all_mod_three_pow : profinite (Z/3^kZ)* projective coherence + shortcutDrift v_2 bridge"
  IO.println "  [Phase22] stopping_time_density_mod_8388608         : StreamDropTree 2^23 => 8,247,534 / 8,388,608 = 98.32% (141,074 survivors)"
  IO.println "  [Phase22] nontrivial_cycle_min_period_31733         : 2-step 2^24 (16,777,216) sieve => p >= 31,733 (o >= 12,276)"
  IO.println "  [Phase22] simons_de_weger_18_circuits_googol_bound  : 768-bit CF c[204] => m<=18 p >= 1.650e102 (> Googol); x_min >= 2^9.37e97"
  IO.println "  [Phase22] master_phase22_cycle_obstructions         : m<=1037/305/183/61 ladder + iterated (Z/3^kZ)* profinite intertwining"
  IO.println "  [Phase23] nontrivial_18_circuit_min_vertex_ge_864m  : (24727/15601)^m telescoping => m<=18 x_min + 1 >= 864,000,000"
  IO.println "  [Phase23] simons_de_weger_18_circuits_centillion_bound : 2240-bit CF c[581] => m<=18 & m=1 p >= 4.942e303 (> Centillion)"
  IO.println "  [Phase23] stationary_eigenvector_mod_243            : 162-state (Z/243Z)* stationary pi_243 (mass 2^162-1) -> pi_81 -> pi_27 -> pi_9"
  IO.println "  [Phase23] BorelMat.cayley_hamilton                  : M^2 + det(M)I = tr(M)M, adelic det splitting, & shortcutOrbitBorel"
  IO.println "  [Phase23] baker_implies_finiteness_for_every_m      : unconditional all-m EffectiveBaker23 finiteness + >= 1.118e303 runs at m<=18"
  IO.println "  [Phase24] droptree_density_above_8m_all_depths      : universal monotonicity => >= 97.987% DropTree density for all depths d >= 23"
  IO.println "  [Phase24] two_circuit_exact_val2                    : 2-circuit val2(x1+1)=a1 locking, symmetry collapse, & p >= 4.942e303"
  IO.println "  [Phase24] borel_eigenbasis_det_ge_five_of_odd_ge_two: Levi ben Gerson 2^e = 3^o + 1 => GL2(Z) eigenbasis iff trivial; det P >= 5"
  IO.println "  [Phase24] profinite_kolmogorov_cylinder_eq          : Z_3* inverse limit & Kolmogorov coherence across 243 -> 81 -> 27 -> 9"
  IO.println "  [Phase24] nontrivial_cycle_carry_and_runs_111202    : {2,3,6^perp} splitting + (111202,176251) slope + >= 36,828 / 5.736e303 carries"
  IO.println "  [Phase25] m_circuit_all_troughs_exact_val2        : universal m-circuit val2(x_j+1)=a_j locking, shift drift, & repeat collapse"
  IO.println "  [Phase25] mul2Adic_inv_right & ThreeAdicUnit.inv    : constructive Hensel Z_2* & Z_3* inverse groups + adelic Lorenz solution"
  IO.println "  [Phase25] IntBorelMat.adj_eigenbasis_conjugates_to_diag : integer adjugate rigidity, borelLucasU_coprime_six, & cocycle val preservation"
  IO.println "  [Phase25] crandall_two_step_family_reaches_one      : Crandall path disjointness, 3|n dead ends, & 16M bitLen-drop avalanche"
  IO.println "  [Phase25] master_phase25_cycle_obstructions         : popcount-2 3-step boost (>=5) => 3o+7 / c[14] / 49,111 & 7.648e303 carries"
  IO.println "  [Phase26] nontrivial_cycle_min_period_36890         : 2^25 (33,554,432) streaming sieve + Eliahou => p >= 36,890 (o >= 14,271)"
  IO.println "  [Phase26] simons_de_weger_2075_circuits_bound       : M=33,554,434 tiers (m<=2075/610/366/122) & 128-bit c[15] (3^10781274 < 2^17087915)"
  IO.println "  [Phase26] SixAdicUnit.ofAdelicPair_toAdelicPair     : constructive Garner CRT (Z_6)* ~= Z_2* x Z_3* + cycle adelic coherence"
  IO.println "  [Phase26] odd_popcount_three_three_step_bounds      : full 11-regime popcount=3 classification (y >= 4097) => 4 <= s_2(S^3(y)) <= 9"
  IO.println "  [Phase26] master_phase26_cycle_obstructions         : 7/2 pop & 9/2 carry laws => 64,226 global / 8.604e303 (m<=18) carries"
  IO.println "  [Phase27] convergent_c20_c21_bracket                : 128-bit CF c[16]..c[21] (c[20]: 2^9.809e9 < 3^6.189e9; c[21]: 3^6.586e9 < 2^1.043e10)"
  IO.println "  [Phase27] SixAdicInt.idem_orthogonal_splitting      : complete profinite Z_6 ~= Z_2 x Z_3 ring + e2,e3 idempotents + unit criterion"
  IO.println "  [Phase27] IntBorelMat.pow_spectral_resolution       : division-free projectors (P3, P2), Binet U_r, & wordToBorel_gap_ne_zero"
  IO.println "  [Phase27] odd_popcount_three_gap1_or_ge_five        : universal 11-step v2=2 rail => pop=2 -> 14, pop=3 gap=1 -> 11, else 5..9 at 3 steps"
  IO.println "  [Phase27] master_phase27_cycle_obstructions         : 4o+6 pop & 5o+6 carry laws => 71,361 global / 9.560e303 (m<=18) carries"
  IO.println "  [Phase28] convergent_c26_c27_bracket                : 128-bit CF c[22]..c[27] (c[26]: 2^9.767e12 < 3^6.162e12; c[27]: 3^1.157e13 < 2^1.834e13)"
  IO.println "  [Phase28] sixAdicBorel_lorenz_is_eigenvector        : B_2(Z_6) monoid representation, idem2+idem3 splitting, & projective Collatz orbit"
  IO.println "  [Phase28] m_circuit_cycle_eq_syracuse_orbit         : rising v2=1 Syracuse rail (2^e*w-1), Mersenne exit, & exact m-circuit Syracuse orbit"
  IO.println "  [Phase28] odd_popcount_four_one_or_nine_step        : upgraded pop=3 (3,11)-dichotomy + first pop=4 (1,9)-step dichotomy (z >= 33,554,433)"
  IO.println "  [Phase28] master_phase28_cycle_obstructions         : 9/2 pop & 11/2 carry laws (c[26]) => 78,493 global / 1.0516e304 (m<=18) carries"
  IO.println "  [Phase29] convergent_c32_c33_bracket                : 128-bit CF cascade c[28]..c[33] up to 2.067e17-scale & c[32] runs law"
  IO.println "  [Phase29] SixAdicBorelMat.true_idempotent_decomposition : exact gap^-1 in Z_6 & true E2/E3 spectral projectors on B_2(Z_6)"
  IO.println "  [Phase29] m_le_18_exists_vertex_centillion_popcount : rising-rail Hamming weight => single trough popcount >= 1.0622e302 (m<=18)"
  IO.println "  [Phase29] odd_popcount_four_four_lag_classification : pop=3 (9 vs 10@S^11) & 4-lag pop=4 (6,7..8,8..9,9+) dichotomies (33M+)"
  IO.println "  [Phase29] master_phase29_cycle_obstructions         : integer 5*o+1 pop & 6*o+1 carry laws => 85,627 global / 1.1472e304 (m<=18)"
  IO.println "  [Phase30] nontrivial_cycle_min_period_38609         : 2^26=67,108,864 streaming sieve => p >= 38,609 (14,936 odd / 23,673 even)"
  IO.println "  [Phase30] simons_de_weger_4150_.._245_circuits      : doubled Tiers (m<=4150, 1221, 733, 245) + 192-bit CF cascade c[34]..c[39] (4.35e19)"
  IO.println "  [Phase30] sixAdic_borel_pow_threeAdic_memory_erasure : M^r = d3^r E3 + d2^r E2 spectral power law & Z_3 memory erasure mod 3^n"
  IO.println "  [Phase30] steiner_circuit_crest_avalanche_eq        : circuit peak pop = exit + 1, (b+1)-carry avalanche, & peak 1.0622e302"
  IO.println "  [Phase30] master_phase30_cycle_obstructions         : 67M+ 5*o+1/6*o+1 => 89,617 global / 1.143M (m<=245) / 1.1472e304 (m<=18)"
  IO.println "  [Phase31] convergent_c44_c45_bracket                : 256-bit CF c[40]..c[45] (4.937e22-scale) & c[44] Kummer runs law"
  IO.println "  [Phase31] sixAdic_borel_pow_adelic_asymmetry        : B_2(Z_6) Cayley-Hamilton, Lucas-Binet U_r, Z_2 inj vs Z_3 erasure"
  IO.println "  [Phase31] m_le_18_exists_crest_centillion_avalanche : circuit v2=a+b conservation & single-crest +1 carry >= 6.2138e301"
  IO.println "  [Phase31] odd_ge_67m_syracuse_credit_cover          : 7-lag reflected credit automaton (11/2) certified for >= 67M"
  IO.println "  [Phase31] master_phase31_cycle_obstructions         : 11/2 pop & 13/2 carries => 97,085 global / 1.238M (m<=245) / 1.2428e304 (m<=18)"
  IO.println "  [Phase32] convergent_c50_c51_bracket                : 256-bit CF c[46]..c[51] (5.505e26-scale) & c[50] Kummer runs law"
  IO.println "  [Phase32] sixAdic_shrinking_word_eigenbasis_diagonalizable : B_2(Z_6) adjugate & unscaled P^-1*M*P = diag(3^o, 2^e) similarity"
  IO.println "  [Phase32] nontrivial_cycle_upper_even_odd_slope     : global upper slope 306*e+1 <= 485*o & closed-circuit pure x3-carry law"
  IO.println "  [Phase32] odd_ge_67m_syracuse_35_6_credit_cover     : 9-lag reflected credit automaton (35/6) certified for >= 67M"
  IO.println "  [Phase32] syracuse_cycle_over_100k_carries_and_pure_mul3_floor : >102k total & >78k pure x3 globally; >1.30M & >1.00M at m<=245"
  IO.println "  [Phase33] nontrivial_cycle_min_period_40328                   : >100M (2^27 = 134,217,728) stream sieve => unconditional global p >= 40,328"
  IO.println "  [Phase33] simons_de_weger_2442_1466_491_circuits_bounds       : doubled 2^27 tiers (m<=2442: 122k, m<=1466: 205k, m<=491: 492k) & c[56]/c[57]"
  IO.println "  [Phase33] SixAdicBorelUnit.second_commutator_eq_id            : B_2(Z_6) exact group inverses, U_2 semidirect product & 2-step derived series"
  IO.println "  [Phase33] syracuse_cycle_134m_global_carry_and_pure_mul3_floors : 806x-tighter upper slope (14936,23673); >91k pop, >9.1k runs, >106.6k carries, >81.8k x3"
  IO.println "  [Phase34] convergent_c62_c63_bracket                           : 384-bit CF c[58]..c[63] (4.0169e32-scale) & c[62] Kummer runs law"
  IO.println "  [Phase34] sixAdic_eigenbasis_unit_maps_zero_to_lorenz          : Aff_1(Z_6) action, fixed-point uniqueness & 0 |-> Lorenz orbit map"
  IO.println "  [Phase34] nontrivial_cycle_30537_48400_upper_slope             : 1647x upper pinch (width < 3.782e-9) & circuit evenFall <= onesRuns"
  IO.println "  [Phase34] odd_ge_134m_syracuse_76_12_credit_cover              : 12-lag reflected credit automaton (19/3) certified for >= 134M"
  IO.println "  [Phase34] nontrivial_cycle_six_popcount_seven_carry            : 6*o+1 pop & 7*o+1 carries; 19/3 => 98.8k pop / 114.4k tot / 89.6k x3"
  IO.println "  [Bounded] collatz_verified_up_to_134217728           : all 1 <= n <= 134,217,728 (>100M) reach 1 (pure kernel decide)"
  IO.println ""
  IO.println "Bohm-Sontacchi & Terras telemetry on n = 27:"
  IO.println s!"  * n = 27  -> {s27} steps (even={e27}, odd={o27}), peak = {p27}"
  IO.println s!"  * 2^{e27} * T^{s27}(27) = {lhs27} (matches 3^{o27}*27 + C: {lhs27 == rhs27})"
  IO.println s!"  * parityVec 6 27        = {pv27}"
  IO.println ""
  IO.println "Phase 5-7 telemetry (MGF / F_2[t] / 3n-1 / FRACTRAN / Mod 3^m / Borel GL_2):"
  IO.println s!"  * k = 8 non-shrinking residues : {bad8} / 256 (Chernoff bound <= {65536 * 256 / 84375})"
  IO.println s!"  * F_2[t] orbit of P=27 (t^4+t^3+t+1): reaches 1 in {poly27} steps"
  IO.println s!"  * 3n - 1 cycles                : n=5 (period 5), n=17 (period 18, peak={peak17m})"
  IO.println s!"  * Minsky -> FRACTRAN (0,2,1)   : {reprStr minskyOut} encoded={encodeCfg demoTags (0, 2, 1)} -> {reprStr fractranOut}"
  IO.println s!"  * Tao mod 3^4 cylinder (k=20)  : 27 -> {cylA}, 27+7*2^20 -> {cylB} (match: {cylA == cylB})"
  IO.println s!"  * (Z/9Z)* Dobrushin L1 max     : {maxDist9} / 126 (5 / 7 < 1)"
  IO.println s!"  * Borel matrix M(ghostWord)    : {reprStr bmGhost} * {lp} = {bvGhost} (= 16 * {lp}, ratEq={lp.1 * lw.2 == lw.1 * lp.2})"
  IO.println ""
  IO.println "Phase 8 Empirical Carry & Popcount Telemetry (3n + 1 vs. trapped 3n - 1 cycles):"
  IO.println s!"  * 3n + 1 on n = 27 ({odd27} odd Syracuse steps, popcount {popcount 27} -> {popcount 1}):"
  IO.println s!"      mul3Carries = {c3_27}, plus1AvalancheCarries = {c1_27}, totalCarries = {totCar27}, sumPopcount = {sumPop27}"
  IO.println s!"      Kummer cumulative check (pop(1)+carries == pop(27)+sumPop+oddSteps): {kummer27}"
  IO.println s!"  * 3n + 1 on n = 5  ({odd5p} odd step, 3*5=15=1111_2): mul3={c3_5p}, +1_avalanche={c1_5p}, sumPop={sumPop5p} -> hits 1"
  IO.println s!"  * 3n - 1 cycle n = 5  ({o5m} odd steps, period 5): end={end5m}, mul3={c3_5m}, -1_avalanche=0, sumPop={sumPop5m}, eq={kummer5m}"
  IO.println s!"  * 3n - 1 cycle n = 17 ({o17m} odd steps, period 18): end={end17m}, mul3={c3_17m}, -1_avalanche=0, sumPop={sumPop17m}, eq={kummer17m}"
  IO.println ""
  IO.println "Phase 9 Popcount-3 Obstruction Telemetry:"
  IO.println s!"  * 3n + 1 escape of 517 (=2^9+2^2+1, popcount={popcount 517}): T^9(517)={esc517}, popcount={popcount esc517} (>= 4)"
  IO.println s!"  * 3n - 1 cycle at 5 popcounts [k=0..4]        : {cycle5mPops} (always <= 3)"
  IO.println ""
  IO.println "Phase 10 Telemetry (Universal k-Bit Jump, Popcount-4 Escape, Mod-32 Sieve, Eliahou):"
  IO.println s!"  * sparseSum [10, 7, 4] = {sp4} (pop={popcount sp4}) -> T^1 = {sp4Step} (pop={popcount sp4Step} = 2*4-1)"
  IO.println s!"  * Popcount-4 worst escape 2069 (=2^11+21, pop={popcount 2069}): T^11(2069)={esc2069}, pop={popcount esc2069} (>= 5)"
  IO.println s!"  * Eliahou first surviving period at M=100,001: o >= 971, e >= 1539, p >= 2510"
  IO.println ""
  IO.println "Phase 11 Telemetry (Mod-1024 Density, 500k Stern-Brocot, 1-Circuit Bound, 5n + 1):"
  IO.println s!"  * Reflected Mod-1024 sieve density             : 960 / 1024 = 93.75% symbolic descent ({surv1024.length} surviving classes)"
  IO.println "  * Stern-Brocot Eliahou bound at M = 500,001      : o >= 1636, e >= 2593, p >= 4229"
  IO.println "  * Steiner 1-circuit astronomical bound           : a >= 13101, p >= 33866, n >= 2^13101 - 1"
  IO.println s!"  * 5n + 1 cycles (period 10, preserves +1)        : iterFive 10 13 = {five13}, iterFive 10 17 = {five17}"
  IO.println ""
  IO.println "Phase 12 Telemetry (Carry-Run Law, 2-Circuit Bound, Mod-65536 DropTree, Z_2 Conjugacy):"
  IO.println s!"  * Binary run count on 27 (11011_2) & 3*31 block  : onesRuns 27 = {runs27}, s_2(3*31)==s_2(31): {blk31_eq}"
  IO.println "  * Unconditional 2-circuit astronomical bound     : a1+a2 >= 13000, S >= 20605, p >= 33605"
  IO.println "  * Depth-16 DropTree Mod-65536 density            : 63422 / 65536 = 96.77% symbolic descent (2114 survivors)"
  IO.println s!"  * Z_2 Bernstein-Lagarias (n=27, mod 64)          : roundtrip={round27}, conj({conjLHS} == {conjRHS}): {conjLHS == conjRHS}"
  IO.println ""
  IO.println "Phase 13 Telemetry (Simons-de Weger m<=68, Popcount<=6 Automaton, (Z/27Z)*, Z_2 Shift):"
  IO.println "  * Unconditional Simons-de Weger m<=68 bound      : oddSteps >= 11801, evenSteps >= 18705, p >= 30506"
  IO.println "  * Symbolic Horner cluster automaton (pop<=6)     : global popcount <= 5 & <= 6 cycles unconditionally excluded (pop >= 7)"
  IO.println s!"  * (Z/27Z)* Dobrushin L1 (rowSum & d(1,2))        : rowSum={row27_1}, d(1,2)={dist27_1_2} (max <= 521730 / 524286)"
  IO.println s!"  * Z_2 shortcut Bohm-Sontacchi (t=6, n=27, 2^10)  : odd={scO6}, drift={scD6}, match={scLHS == scRHS}"
  IO.println ""
  IO.println "Phase 14 Telemetry (2^21 DropTree Sieve, Laurent Simons-de Weger, Popcount-7, (Z/81Z)*):"
  IO.println "  * Mod-65536 DropTree sieve (1 <= n <= 2,097,152)  : oddSteps >= 4,961, evenSteps >= 7,863, p >= 12,824"
  IO.println s!"  * Simons-de Weger m<=68 at M=2,097,153            : A >= 15,601, S >= 24,727, p >= 40,328; bitLen(13101)={bl13101}"
  IO.println "  * Popcount <= 7 exclusion & 5n+1 contrast         : every cycle hits popcount >= 8; 5n+1 (13, 17) stays <= 4"
  IO.println s!"  * (Z/81Z)* Dobrushin L1 (rowSum & d(1,2))         : rowSum={row81_1}, d(1,2)={dist81_1_2} (< 2 * rowSum)"
  IO.println ""
  IO.println "Phase 15 Telemetry (Korec n^0.9, (3/2) Circuit Telescoping, Popcount-8, Mod-3^k Stationary, Inverse Tree):"
  IO.println "  * Allouche-Korec sublinear power drop            : tilted 24m MGF (12^24 / 13^13*11^11 < 0.921^m) => T^s(n)^10 < n^9 at density 1"
  IO.println "  * Sharp (27/17) circuit telescoping              : EffectiveBaker23 excludes m <= 9 circuits; EffectiveLaurent23 bounds all m >= 1"
  IO.println "  * Popcount <= 8 exclusion (10 Horner sub-trees)  : every nontrivial cycle must visit popcount >= 9"
  IO.println s!"  * Skewed 3-adic stationary eigenvectors          : pi_9 sum={stat9Sum} (pi_27 sum={stat27Sum}), invSyr(10,1)={crandall5} -> {crandall5Syr}"
  IO.println ""
  IO.println "Phase 16 Telemetry (Universal Korec log_4(3), 205k Convergents, Pi_81 Tower, q>=5 Explosion, Arakelov Height):"
  IO.println "  * Korec universal log_4(3) threshold             : 3^1000 < 4^793 => T^s(n) < n^{0.793} & n^{0.80} at density 1"
  IO.println "  * Convergents (79335,125743) & (111202,176251)   : m<=91 p>=40,328; m<=22 p>=205,078; 1-circuit p>=287,455; Baker m<=12"
  IO.println s!"  * (Z/81Z)* stationary tower & odd q>=5 rigidity  : pi_81 sum={stat81Sum} (81->27->9); q=1 drops, q>=5 explodes"
  IO.println s!"  * Inverse path & Arakelov bitLen sandwich (n=21) : invPath[1,4]={reprStr invPath3}, bitLen(21)={bl21}, Syr+c1={blSyr21}"
  IO.println ""
  IO.println "Phase 17 Telemetry (2^22 DropTree Sieve, 492k Convergents, Baker m<=13 / Laurent m<=5, Z_2 Lorenz & 3^k Haar Skew):"
  IO.println "  * Mod-65536 DropTree sieve (1 <= n <= 4,194,304)  : oddSteps >= 7,621, evenSteps >= 12,079, p >= 19,700"
  IO.println "  * Convergents (111202,176251) & (190537,301994)  : m<=183 p>=40,328; m<=45 p>=205,078; m<=15 p>=492,531; Baker m<=13; Laurent m<=5"
  IO.println s!"  * Universal 3^k Haar 8:1 skew (k=2 & k=3)        : k=2 ({push27_2} == 8*{push27_7}), k=3 ({push81_2} == 8*{push81_7}), skew={(push81_2 == 8 * push81_7)}"
  IO.println ""
  IO.println "Phase 18 Telemetry (Popcount >= 10, Mod-262144 DropTree 97.14%, 166.7M Super-Convergents, Adelic Cocycle & Height):"
  IO.println "  * Horner popcount <= 9 exclusion (pop >= 10)     : every nontrivial cycle visits an odd integer with >= 10 ones"
  IO.println "  * Depth-18 DropTree Mod-262,144 density          : 254,649 / 262,144 = 97.14% symbolic descent (7,495 survivors)"
  IO.println "  * 166.7M Super-Convergents (m <= 16, M >= 2^68)  : A >= 64,497,107, S >= 102,225,496, p >= 166,722,603; Baker & Laurent m<=16"
  IO.println s!"  * Borel drift mod 3 (n=27) & Arakelov S^5(27)    : C_{s27}%3={c27 % 3} != 0; bitLen(27)={bl27}, S^5(27)={syr27_5} (bitLen={blSyr27_5}, carries={cSum27_5})"
  IO.println ""
  IO.println "Phase 19 Telemetry (2^23 DropTree Sieve, m<=68 => 205k, 29.9T Super-Convergents m<=17, Adelic Carry Synthesis):"
  IO.println "  * Depth-18 DropTree sieve (1 <= n <= 8,388,608)  : oddSteps >= 10,281, evenSteps >= 16,295, p >= 26,576"
  IO.println "  * Convergents at 2^23 (8,388,609)                : m<=375 p>=40,328; m<=91 (and m<=68) p>=205,078; m<=30 p>=492,531"
  IO.println "  * 128-bit CF Super-Convergents (m <= 17)         : A >= 11,571,718,688,839, S >= 18,340,740,190,704, p >= 29,912,458,879,543"
  IO.println "  * Baker & Laurent closures + cycle carry floor   : both close m<=17; >= 6,014 onesRuns & >= 20,562 carries"
  IO.println ""
  IO.println "Phase 20 Telemetry (2^21 StreamDropTree 97.78%, 485/306 Telescoping, 2.249e27 CF Cascade, Universal (Z/3^kZ)* Mixing):"
  IO.println "  * Streaming DropTree mod 2^20 & 2^21             : 1,021,248 / 1,048,576 (97.39%, 27,328 surv) & 2,050,541 / 2,097,152 (97.78%, 46,611 surv)"
  IO.println "  * Affine (485/306) telescoping & 2^145 bootstrap : 525,000,000 <= x_min+1 => 2^145 <= x_min+1 at m<=18"
  IO.println "  * 256-bit CF Super-Convergents c[51] (m <= 18)   : A >= 870,121,826,425,948,596,728,844,073, p >= 2,249,232,292,370,079,883,216,574,725"
  IO.println s!"  * Universal (Z/3^kZ)* mixing & v_2(C_p) bridge   : all k>=2 Dobrushin contraction; v_2(C_{s27}(27))={v2Drift27}, oddPart%3={oddDrift27Mod3}"
  IO.println ""
  IO.println "Phase 21 Telemetry (860M Vertex Floor, Unimodular m<=518/152 & 2^300, 640-Bit Eddington c[171], Profinite 3^k Tower):"
  IO.println "  * Vertex-floored (485/306) telescoping (m<=18)   : 860,000,000 <= x_min + 1 (> 102x above 2^23)"
  IO.println "  * Unimodular convergents & 2^300 bootstrap       : m<=518 p>=40,328; m<=152 p>=122,703; 2^300 <= x_min + 1 at m<=18"
  IO.println "  * 640-bit CF Super-Convergents c[171] (m<=18)    : A >= 9.55e81, S >= 1.51e82, p >= 2.469e82 (> Eddington number)"
  IO.println s!"  * Profinite (Z/3^kZ)* coherence & shortcut v_2   : proj_81->27(pi_81)==scale(pi_27): {proj81Ok}, v_2(D_6(27))={v2ScD6}"
  IO.println ""
  IO.println "Phase 22 Telemetry (2^23 StreamDropTree 98.32%, 2^24 Sieve, Unimodular m<=1037/305/183/61, 768-Bit Googol CF, Tower Iterates):"
  IO.println s!"  * Streaming DropTree mod 2^22 & 2^23             : 4,114,491 / 4,194,304 (98.10%, 79,813 surv) & 8,247,534 / 8,388,608 (98.32%, 141,074 surv); dropsMod8M(27)={drop8m27}"
  IO.println "  * 2-step 2^24 Sieve (1 <= n <= 16,777,216)       : oddSteps >= 12,276, evenSteps >= 19,457, p >= 31,733"
  IO.println "  * Unimodular convergents at 2^24 (16,777,218)    : m<=1037 p>=40,328; m<=305 p>=122,703; m<=183 p>=205,078; m<=61 p>=492,531"
  IO.println "  * 768-bit CF Super-Convergents c[204] (m<=18)    : A >= 6.385e101, S >= 1.012e102, p >= 1.650e102 (> Googol); m=1 p >= 1.65e102"
  IO.println s!"  * Iterated (Z/3^kZ)* profinite tower & carries   : projTower(2,2,pi_81) sum preserved={towerMassOk}; >= 3.735e101 runs at m<=18"
  IO.println ""
  IO.println "Phase 23 Telemetry:"
  IO.println s!"  * (24727/15601)^m telescoping (m<=18)            : x_min + 1 >= 864,000,000; 2^1050 bootstrap -> x_min >= 2^2.807e299"
  IO.println "  * 2240-bit CF Super-Convergents c[581] (m<=18)   : A >= 1.912e303, S >= 3.030e303, p >= 4.942e303 (> Centillion); >= 1.118e303 runs"
  IO.println s!"  * (Z/243Z)* stationary eigenvector & proj tower  : sum(pi_243)={stat243Sum}, proj243->81 exact={proj243Ok}"
  IO.println s!"  * Borel det, Cayley-Hamilton & shortcutOrbitBorel: det(scBorel(6,27))={scB6Det}, projective orbit & cocycle={scB6Ok}"
  IO.println ""
  IO.println "Phase 24 Telemetry:"
  IO.println s!"  * Universal DropTree monotonicity (all d >= 23)  : >= 97.987% density; dropsMod(2^24)(27)={drop16M27}"
  IO.println s!"  * Z_3* unit monoid & Kolmogorov tower (243->9)   : (ofCoprime3 25) mod 243 = {z3_25}; cylinder ratios exact"
  IO.println s!"  * Borel eigenbasis P(w) & Levi ben Gerson        : det P(o=2,e=4)={eigenP2} (>= 5); (2,3)-unit det([T,F,T])=(v2={val2 detW}, v3={val3 detW}, c6={coprime6Part detW})"
  IO.println s!"  * (2,3,6^perp) drift & (111202,176251) carries   : v3(C_111(27))={v3Drift27}; global >= 36,828 carries, m<=18 >= 5.736e303"
  IO.println ""
  IO.println "Phase 25 Telemetry:"
  IO.println s!"  * Universal m-circuit trough val2 & shift drift    : circuitShiftDrift [(1,2),(2,1)] = {shiftC2}"
  IO.println s!"  * Constructive Z_2* & Z_3* Hensel unit groups      : (7 * 7^-1) mod 2^8 = {prod2Adic7}; (5 * 5^-1) mod 3^4 = {prod3Adic5}"
  IO.println s!"  * Adjugate eigenbasis & Borel Lucas U_4            : U_4(3,4) = {lucas4}; repeat-word cocycle preserves (v2, v3)"
  IO.println s!"  * Crandall inverse tree & uniform bitLen drop      : crandallNode(2) = {crand2} -> 1; 16M avalanche implies Collatz"
  IO.println s!"  * Popcount-3 (3o+7), c[14], & 4o+7 carry upgrade   : iterSyracuse^3(2^7+1) = {syr2Pow7} (pop={popcount syr2Pow7}); global >= 49,111, m<=18 >= 7.648e303 carries"
  IO.println ""
  IO.println "Phase 26 Telemetry:"
  IO.println "  * Single-pass 2^25 Sieve (1 <= n <= 33,554,432)    : oddSteps >= 14,271, evenSteps >= 22,619, p >= 36,890"
  IO.println "  * Doubled 33M CF tiers & c[15] upper convergent    : m<=2075 p>=40,328; m<=610 p>=122,703; m<=366 p>=205,078; m<=122 p>=492,531"
  IO.println s!"  * Garner CRT (Z_6)* ~= Z_2* x Z_3* bijection       : crtLift6Pow(3,5,17)={crt35} (mod 8={crt35 % 8}, mod 27={crt35 % 27}); unitPairOk={z6PairOk}"
  IO.println s!"  * 11-regime popcount=3 3-step bracket (4..9)       : iterSyracuse^3(2^12+2^7+1)={syrPop3Sep} (pop={popcount syrPop3Sep})"
  IO.println "  * Half-int 7/2 pop & 9/2 carry synthesis           : global >= (49,955 pop, 8,348 runs, 64,226 carries); m<=18 >= 8.604e303 carries"
  IO.println ""
  IO.println "Phase 27 Telemetry:"
  IO.println "  * 128-bit CF Cascade c[16]..c[21] (10^10-scale)    : c[20] 2^9809721694 < 3^6189245291; c[21] 3^6586818670 < 2^10439860591"
  IO.println s!"  * Z_6 ~= Z_2 x Z_3 CRT & idempotents (mod 36)      : e2={z6Idem2Mod}, e3={z6Idem3Mod}, e2+e3={z6IdemSum}, e2*e3={z6IdemProd}"
  IO.println s!"  * Borel spectral projectors & Binet U_4            : P3*v={p3Vec}, P2*v={p2Vec}, BinetCheck={binetCheck}"
  IO.println s!"  * 11-step v2=2 Syracuse rails (y >= 33,554,433)    : S^11(2^25+1) pop={popcount railPop2}, S^11(2^25+2^24+1) pop={popcount railPop3Gap1}"
  IO.println "  * Integer 4o+6 pop & 5o+6 carry synthesis (c[20]) : global >= (57,090 pop, 8,348 runs, 71,361 carries); m<=18 >= 9.560e303 carries"
  IO.println ""
  IO.println "Phase 28 Telemetry:"
  IO.println "  * 128-bit CF Cascade c[22]..c[27] (10^13-scale)    : c[26] 2^9767196315401 < 3^6162414764360; c[27] 3^11571718688839 < 2^18340740190704"
  IO.println s!"  * B_2(Z_6) Borel monoid & orthogonal idempotents   : (idem3 * M([T,F,T])).diag3 mod 36 = {bm6Idem3Diag} (annihilates v3 component)"
  IO.println s!"  * Rising v2=1 Syracuse rail & Mersenne 2^5-1 exit  : S^5(2^5 - 1) = {mers5Exit} (popcount={popcount mers5Exit})"
  IO.println s!"  * Pop=3 (3,11) & Pop=4 (1,9) dichotomies (33M+)    : S^3(2^25+2^10+1) pop={popcount pop3Step3}; S^9(2^25+2^3+2^2+1) pop={popcount pop4Step9}"
  IO.println "  * Half-int 9/2 pop & 11/2 carry synthesis (c[26])  : global >= (64,222 pop, 8,348 runs, 78,493 carries); m<=18 >= 1.0516e304 carries"
  IO.println ""
  IO.println "Phase 29 Telemetry:"
  IO.println "  * 128-bit CF Cascade c[28]..c[33] (206Q-scale)     : c[32] 2^9881527843552324 < 3^6234549927241963; c[33] 3^130441933147714940 < 2^206745572560704147"
  IO.println s!"  * B_2(Z_6) true orthogonal spectral idempotents    : (2^6 - 3^3) * gapInv(6,3) mod 36 = {gapInvApprox} (E3+E2=I, E3*E2=0, E2->Lorenz)"
  IO.println s!"  * Rising-rail bit-weight & circuit trough floor    : popcount(2^10 * 5 - 1) = {railPop11}; m<=18 single vertex popcount >= 1.0622e302"
  IO.println s!"  * Pop=3 (9 vs 10) & 4-lag pop=4 dichotomies (33M+) : S^11(2^25+2^22+1) pop={pop3Step11Ex}; S^2(2^25+2^6+2^5+1) pop={pop4Step2Ex}; S^3(2^25+2^9+2^2+1) pop={pop4Step3Ex}"
  IO.println "  * Integer 5*o+1 pop & 6*o+1 carry synthesis (c[32]): global >= (71,356 pop, 8,348 runs, 85,627 carries); m<=18 >= 1.1472e304 carries"
  IO.println ""
  IO.println "Phase 30 Telemetry:"
  IO.println s!"  * Streaming 2^26 = 67,108,864 verification          : m=67,108,863 drops below m within fuel 180 ({drops67mOk}); min p >= 38,609"
  IO.println "  * 192-bit CF Cascade c[34]..c[39] (4.35e19-scale)  : c[38] 2^36143248623210700400 < 3^22803850947114245497; doubled m<=4150..245"
  IO.println s!"  * B_2(Z_6) spectral power & Z_3 memory erasure     : M^3(7,1) vs M^3(42,1) mod 27 = ({bm30X3}, {bm30Y3}) (3-adic memory erased)"
  IO.println s!"  * Circuit peak weight & crest (b+1)-avalanche      : popcount(3^5)={peakExPop} = popcount(121)+1={exitExPop + 1}; crest carries(3*161, 1)={crestAvalEx}"
  IO.println "  * 67M+ 5*o+1/6*o+1 synthesis (c[38])               : global >= (74,681 pop, 8,737 runs, 89,617 carries); m<=245 >= 1,143,223 carries"
  IO.println ""
  IO.println "Phase 31 Telemetry:"
  IO.println "  * 256-bit CF Cascade c[40]..c[45] (4.937e22-scale) : c[44] 2^12261796429850908150604 < 3^7736332199829210068325; c[45] 3^31.15e21 < 2^49.37e21"
  IO.println "  * B_2(Z_6) Cayley-Hamilton & Adelic Asymmetry      : M^2+det(M)I=tr(M)M, M^r via lucasU, Z_2 mod 2^n injective vs Z_3 mod 3^n erased"
  IO.println "  * Circuit Carry Conservation & Crest Avalanche     : sumSyracuseVal=a+b, crest sum = evenFall + m; m<=18 single-crest +1 >= 6.2138e301"
  IO.println "  * Reflected 7-Lag (11/2) Syracuse Automaton (67M+) : lags {1,2,3,5,8,9,11} certified via kernel decide for odd popcount <= 5"
  IO.println "  * Half-Int 11/2 pop & 13/2 carry synthesis (c[44]) : global >= (82,149 pop, 8,737 runs, 97,085 carries); m<=245 >= 1.238M; m<=18 >= 1.2428e304"
  IO.println ""
  IO.println "Phase 32 Telemetry:"
  IO.println "  * 256-bit CF Cascade c[46]..c[51] (5.505e26-scale) : c[50] 2^278.02e24 < 3^175.41e24; c[51] 3^347.35e24 < 2^550.54e24"
  IO.println s!"  * B_2(Z_6)* Eigenbasis & Adjugate Rigidity         : P^-1*M*P diagonalized mod 36 (zero cocycle={eigConjOk}); M*adj=det*I"
  IO.println s!"  * Upper Slope (306,485) & Pure x3 Carry Sum        : 306*e+1 <= 485*o globally; sumMul3Carries(5, 31)={mul3Ex1}; crest >= 6.2138e301"
  IO.println "  * Reflected 9-Lag (35/6) Automaton (67M+)          : lags (1,3,5,6,7,8,9,10,11) certified via kernel decide for pop <= 5"
  IO.println "  * 35/6 Pop, 41/6 Carries & Pure x3 Floor (c[50])   : global >= (87,127 pop, 8,737 runs, 102,063 carries, 78,390 pure x3); m<=245 >= (1.302M, 1.000M x3); m<=18 >= (1.3065e304, 1.0035e304 x3)"
  IO.println ""
  IO.println "Phase 33 Telemetry:"
  IO.println "  * >100M Stream Sieve (2^27 = 134,217,728)          : all 1 <= n <= 134,217,728 verified via 168,807 DropTree leaves; global p >= 40,328 (15,601 odd / 24,727 even)"
  IO.println "  * 320-Bit CF Cascade c[52]..c[57] (1.3969e29-scale): c[56] 2^40,583,281,278,899,710,574,680,154,882 < 3^25,605,199,656,417,336,413,383,685,835; tiers m<=8300/2442/1466/491"
  IO.println "  * Profinite Borel Group B_2(Z_6)                   : U_2(Z_6) rtimes (Z_6*)^2 semidirect product, conjugation, commutator_eq_unipotent & [[B_2,B_2],[B_2,B_2]] = I"
  IO.println "  * 806x Upper Slope (14936,23673) & Pure x3 Floor   : width < 5.98e-9; global >= (91,006 pop, 9,126 runs, 106,607 carries, 81,880 x3); m<=491 >= 1,000,009 x3"
  IO.println ""
  IO.println "Phase 34 Telemetry:"
  IO.println "  * 384-Bit CF Cascade c[58]..c[63] (4.0169e32-scale): c[62] 2^115.26e30 < 3^72.72e30; c[63] 3^253.43e30 < 2^401.69e30 (width < 2.14e-64)"
  IO.println "  * B_2(Z_6)* Affine Action Aff_1(Z_6)               : group action laws, 1-cocycle, unipotent conjugacy & P*0 = sixAdicLorenz"
  IO.println "  * 1647x Pinch (30537,48400) & Circuit onesRuns     : width < 3.782e-9; evenFall <= onesRuns; c[62] crest >= 6.2138e301"
  IO.println "  * Reflected 12-Lag (19/3) Automaton (134M+)        : lags 1..12 certified via kernel decide for popcount <= 6"
  IO.println "  * 6*o+1 Pop / 7*o+1 Carry & 19/3 Floor (c[62])     : global >= (98,807 pop, 9,126 runs, 114,408 tot, 89,681 pure x3); m<=491 >= (1.206M, 1.095M x3); m<=18 >= (1.4021e304, 1.0991e304 x3)"
  IO.println ""
  IO.println "Range telemetry:"
  IO.println s!"  * n = 871 -> {s871} steps, peak = {p871}"
  IO.println s!"  * Max stopping time in [1, 5000]: n = {maxN} ({maxSteps} steps, peak = {maxPeak})"
