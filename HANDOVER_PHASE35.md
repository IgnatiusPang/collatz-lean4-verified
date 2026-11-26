# Phase 35–36 Handover (updated 2026-11-26, late evening)

Worktree: `/Users/ignatiuspang/Workings/2026/collatz_lean/.worktrees/phase-35`, branch `phase-35`.
**Nothing is committed.** The remote had no new commits when fetched this evening
(`origin/main` at `d7ebbd1`, Phase 34).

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
`references.md` (module count now 145, Phases 1–36).

## Literature check (36C)

Sources are listed in `references.md`. From secondary sources only (the 1987 paper was not read):

- Rhin: `|u₀ + u₁ log 2 + u₂ log 3| ≥ H^(-13.3)` with `H = max(|u₁|, |u₂|) ≥ 2`.
- Simons' `exp(-13.3 (0.46057 + log K))` is the same bound; `0.46057 = ln(log₂ 3)`.
- No published effective bound was found for exponent `10` as in `EffectiveBaker23`, so the
  Baker-conditional results (`m ≤ 18` exclusions) rest on a hypothesis stronger than the cited
  literature. The Laurent/Rhin route (`rhinForm_implies_laurent`) is literature-backed.

## What needs to be completed

1. **Commit**: the build passes; awaiting your go-ahead. Decide whether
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
