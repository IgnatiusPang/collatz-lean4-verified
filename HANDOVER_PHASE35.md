# Phase 35–36 Handover (updated 2026-11-26, late evening)

Worktree: `/Users/ignatiuspang/Workings/2026/collatz_lean/.worktrees/phase-35`, branch `phase-35`.
Phases 35–38 are committed and pushed (`5bacbf5` on `origin/phase-35`). **Phase 39 (below) is
not committed.**

## Phase 39 (2026-11-27, uncommitted): `log 2` irrationality measure, unconditional

All in `CollatzAnalytic/CollatzAnalytic/` (Mathlib), no hypotheses:

- `LcmBound.lean`: `lcmUpTo_le : lcmUpTo n ≤ 4^n`.
- `LogTwoIntegral.lean`: `logInt n = ∫₁² (u-1)ⁿ(2-u)ⁿ/uⁿ⁺¹ du`; `logInt_pos`, `logInt_le`
  (`≤ (11/64)ⁿ`), `logCentral_le_real` (`≤ (841/144)ⁿ`), `logInt_succ_lt`, and `logInt_arithmetic` (`lcm(1..n)·logInt n ∈ ℤ log 2 + ℤ`).
- `IrrationalityCriterion.lean`: `Approximants1.measure`.
- `LogTwoMeasure.lean`: `log_two_irrationality_measure`
  (`1 ≤ |M log 2 - N| * (1000000 * M^9)` for `M ≥ 1`) and `irrational_log_two`.

Follow-up done the same day (uncommitted with the rest of Phase 39):

- Exponent sharpened from 16 to 9 (kernel `11/64`, central coefficient `(29/12)^(2n)`, lcm
  still `4^n`). Exponent 5 needs Hanson's `lcm(1..n) < 3^n`; exponent 4 needs PNT-strength.
- Root `lake build` re-run after Phase 39: 450 jobs, axioms standard. Sub-package: 5792 jobs.
- `alladi-robinson1980` bibliographic details confirmed against the EuDML record (full text
  not read).
- Two-log bound: a first numeric search suggested it was out of reach. That was wrong (the
  model assumed no cancellation in the denominators); see Phase 40 below.

## Phase 40 (2026-11-27, uncommitted): unconditional two-logarithm bound

New files in `CollatzAnalytic/CollatzAnalytic/`: `LcmBoundSharp.lean`, `TwoLogIntegral.lean`,
`TwoLogBounds.lean`, `TwoLogMeasure.lean`, `UnconditionalCycles.lean`. Changed:
`CollatzAnalytic/lakefile.toml` and `lake-manifest.json` (path dependency on the root package
`collatz_lean`), `CollatzAnalytic/CollatzAnalytic.lean`.

- `scaledRhinForm23_unconditional : ScaledRhinForm23 (11801^28) 85` (no hypothesis).
- `UnconditionalCycles.lean`: `effectiveLaurent23_unconditional`,
  `no_nontrivial_one_circuit_cycles`, `no_nontrivial_cycles_le_eighteen_circuits`,
  `cycle_bounds_for_every_m`.
- Construction: points `8, 9, 12`, exponents `(2ν, 3ν, 6ν)`, power `t^(6ν+1)`, odd `ν`;
  `lcm(1..6T) ≤ (18/5)^(6T)`; kernel bound `1/3000`; details in `COLLATZ_PLAN.md`.
- Verified: `lake build` in `CollatzAnalytic/` (5885 jobs) and at the root (450 jobs);
  `#print axioms` on the five headline theorems gives `propext`, `Classical.choice`,
  `Quot.sound`; no `sorry`, custom `axiom` or `native_decide`.
- Not done: `RhinStatement` (exponent `13.3`) is still unproved; nothing here addresses
  cycles with more than 18 circuits or divergent orbits. Building `CollatzAnalytic` now also
  builds the root library.

Possible follow-ups: Hanson's `3^n` bound; offer `lcmUpTo_le` and `irrational_log_two` to
Mathlib.

## Phase 38 (2026-11-27, committed)

- `CollatzAnalytic/CollatzAnalytic/PadeCriterion.lean` (Mathlib): `Approximants C c Q σ`
  (integer sequences approximating `log 2`, `log 3` with a common denominator) imply
  `1 ≤ |S log 2 - A log 3| * (2 C (4cσ²)^κ S^κ)` when `Q ≤ σ^κ`, and the integer statement
  `ScaledRhinForm23 K κ`.
- `CollatzLean/EffectiveMeasureHierarchy.lean`: `ScaledRhinForm23`,
  `scaledRhinForm_implies_laurent` (`K ≤ 11801^j`, `2κ + j ≤ 420`) and the `m ≤ 18` corollary.
- **Still a hypothesis:** the approximant sequences themselves. A numerical check shows the
  classical integrals do not meet the criterion for `log 2` and `log 3` together (points
  `2, 3, 4`: `0.160 × e² = 1.185 > 1`); Rhin's proof needs refined denominators. For `log 2`
  alone they do (`0.172 × e ≈ 0.47`), which is Phase 39.
- Tao decay track: paused, no real first step found short of his cancellation argument.

## Phase 37 (2026-11-26, committed)

| File | Content |
| :--- | :--- |
| `CollatzLean/CarrylessCollatz.lean` (37A) | **Not a new theorem**: `FunctionField.lean` already proves the `F₂[x]` result. 37A adds `f2Add_eq_xor`, `clStep_eq_polyShortcut`, a public shortcut form (`poly_shortcut_reaches_one`, with a second XOR-form proof) and the carry identity `3n+1 = (n ^^^ 2n ^^^ 1) + 2((n &&& 2n) + 1)`. |
| `CollatzLean/TwoAdicRationality.lean` (37B) | Restatements through the existing conjugacy `Φ`: no divergence ⇔ digits of `Φ(n)` eventually periodic; Collatz ⇔ eventually 2-periodic ⇔ `3Φ(n) ∈ ℤ`. Equivalences only. |
| `CollatzAnalytic/CollatzAnalytic/SyracuseMeasure.lean` (37C, Mathlib) | Tao's offset map `F_n`: two recursions, compatibility with reduction, never divisible by `3`, level-1 law and `χ₁(ω)χ₁(ω²) = 1/3`. Tao's decay estimate is not attempted. |

Verified: `lake build` passes (450 jobs, 147 modules); all 643 `#print axioms` lines show only
the three standard axioms; `CollatzAnalytic` builds (4160 jobs). The Bernstein–Lagarias
conjugacy and Terras' density theorem were already in the library before this phase.

Not on this branch: another session built `perfectoid_bridge/` (Mathlib; Breuil–Kisin lift,
Witt-vector carry law, Fontaine `A_inf` defect) in the main checkout, uncommitted there, and
edited `COLLATZ_PLAN.md` and `.gitignore` on `main`. Expect a `COLLATZ_PLAN.md` merge conflict.
Its Stage 2 gives `TwoAdicInt ≃+* ℤ_[2]`, which would let 37B's `3Φ(n) ∈ ℤ` be stated in `ℤ_[2]`.

Next candidates: Tao's decay estimate for `Syrac(ℤ/3^n)` (hard, the core of his paper); the
analytic proof of Rhin's bound.

## Where things stand

- Seven Mathlib-free modules were added to `CollatzLean/` (Phases 35A–35F and 36A). None closes
  `NoDivergentOrbits`, `NoNontrivialCycles`, `EffectiveBaker23` or `EffectiveLaurent23`.
- Every new module compiles on its own (`lake env lean <file>`), with no `sorry`, custom `axiom`
  or `native_decide`.
- **The full-project build passes** (2026-11-26): `lake build` ends with
  `Build completed successfully (444 jobs)`, all 145 modules. All 634 `#print axioms` lines in
  the root file report only `propext`, `Classical.choice`, `Quot.sound` (or no axioms).
- The sub-package `CollatzAnalytic/` (Mathlib `v4.36.0`) builds and contains the bridge theorem
  `effectivePoly23_of_linearFormBound`.

## Corrections made to Phase 35

- **35C overlapped Phase 25A.** `SteinerGeneralCircuitVal.lean` already had
  `m_circuit_affine_shift_eq` and `repeatCircuits_collapses` (a cycle with word `cs^r` closes
  after one `cs`). My duplicates were deleted and 35C now builds on that API. Its new content is
  the non-cycle statement and the two constant-shape families.
- **Name clashes fixed.** `repeatCircuits`, `val2`, `val3` clashed with existing declarations and
  would have broken the root build. `WangTileDuality` now uses `bitsVal`, `tritsVal`, `sixVal`.
  A script check over all modules reports no duplicate top-level names.
- **Rhin hypothesis aligned with the literature.** `EffectiveRhinForm23` is now
  `3^A ≤ (2^S - 3^A) * S^14`, the integer consequence of Rhin's `H^(-13.3)` bound.

## Modules

| Module | Content |
| :--- | :--- |
| `ParityAperiodicity.lean` (35A) | A parity block repeated `r` more times forces `2^(e*r) ∣ \|T^p(x) - x\|`; periodic parity forces a cycle; `NoDivergentOrbits` ⇔ every parity sequence eventually periodic; Collatz ⇔ every parity sequence eventually 3-periodic. |
| `RecordTailSlope.lean` (35B) | `306*e ≤ 485*o` on every non-descending orbit segment above `2^27`; unbounded orbits tend to infinity, have a record-minimum tail and aperiodic parity. |
| `CircuitWordPrimitivity.lean` (35C) | Built on Phase 25A. New: `2^(S*r) ∣ \|T^S(x) - x\|` for `r + 1` repeated blocks on any orbit; families `(a,1)^r`, `(1,b)^r` are trivial. |
| `TagSystem.lean` (35D) | Collatz ⇔ halting of the 2-tag system `a→bc, b→a, c→aaa` on every `a^n`. |
| `WangTileDuality.lean` (35E) | Six-tile rule `3r + d = 2q + r'`: `÷2` along ternary rows, `×3` down binary columns, sweep-order independence, mixed-radix boundary law, base-6 cellular automaton. |
| `EffectiveMeasureHierarchy.lean` (35F) | `EffectiveLaurent23` follows from any bound `3^A ≤ (2^S - 3^A) * A^κ` with `κ ≤ 420`, and from the Rhin form `S^14`. Nothing here is unconditional. |
| `CircuitSignLaw.lean` (36A) | For circuit words of any length: all-expanding words strictly increase (no cycle); any closing word has a contracting circuit; all `a_i = 1` forces the trivial cycle; every cycle through `x > 1` has a circuit with `a ≥ 2`. |
| `CollatzAnalytic/CollatzAnalytic/LinearFormBridge.lean` (36B, Mathlib) | `3^A * (S log 2 - A log 3) ≤ 2^S - 3^A`; a real bound `1 ≤ (S log 2 - A log 3) * A^κ` implies `EffectivePoly23 κ`. |
| `CollatzAnalytic/CollatzAnalytic/RhinBridge.lean` (36F, Mathlib) | `RhinStatement` (Rhin's bound as quoted, exponent `-13.3`) implies `EffectiveRhinForm23`. Builds; standard axioms only. `RhinStatement` is not proved. |

Additions 36D and 36E (in existing Phase 35 files): `rhinForm_implies_no_nontrivial_le_eighteen_circuits`
(the Rhin form alone excludes nontrivial cycles with at most 18 circuits) and
`forever_repeated_circuits_force_cycle` (a circuit pattern repeated forever forces a cycle).

Also edited: `CollatzLean.lean`, `COLLATZ_PLAN.md`, `README.md`, `COLLATZ_LANGLANDS.md`; new
`references.md` (module count now 147, Phases 1–37).

## Literature check (36C)

Sources are listed in `references.md`. From secondary sources only (the 1987 paper was not read):

- Rhin: `|u₀ + u₁ log 2 + u₂ log 3| ≥ H^(-13.3)` with `H = max(|u₁|, |u₂|) ≥ 2`.
- Simons' `exp(-13.3 (0.46057 + log K))` is the same bound; `0.46057 = ln(log₂ 3)`.
- No published effective bound was found for exponent `10` as in `EffectiveBaker23`, so the
  Baker-conditional results (`m ≤ 18` exclusions) rest on a hypothesis stronger than the cited
  literature. The Laurent/Rhin route (`rhinForm_implies_laurent`) is literature-backed.

## What needs to be completed

1. **Commit Phase 39** on your go-ahead. (Phases 35–38 are committed.) Earlier note:
   `CollatzAnalytic/` is committed (its 7.3 GB `.lake` is git-ignored).
4. **Re-derive the Baker-conditional results** from the Rhin/Laurent route, or read Rhin's paper
   to confirm the constants.
5. **Analytic proof** of `LinearFormBound κ` for some `κ ≤ 420` in `CollatzAnalytic/` (long
   project, not started). First milestone: an effective irrationality measure for `log 2`.
6. **Optional**: merge the three lag-credit automaton modules into one table-parametric theorem.

## Machine state

- Disk: about 21 GB free. Use narrow Mathlib imports; a bare `import Mathlib` build was killed.
- `~/.claude/settings.json` now turns off 13 unused claude.ai-synced skills via
  `skillOverrides`; whether the prefixed key names take effect is unconfirmed until a new
  session starts.

<!-- APAF Bioinformatics | R_is_for_Robot | Approved -->
