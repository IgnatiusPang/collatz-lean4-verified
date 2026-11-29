# Phase 68.5 – 71 plan: `BiRadixCarrySystem` v8, `TwoLogMeasureSharp` tightening, release prep

Ground rules are unchanged from [`phase67_m_infinity_probe_plan.md`](phase67_m_infinity_probe_plan.md): repo stays private; zero `sorryAx` / `ofReduceBool`; no `lake clean`, no `-j`; three-package separation; loop-free labs; no local paths or raw URLs; `CollatzLean/WideTightGapPartition.lean` untouched; double-sided protocol from [`WALLS_RESEARCH_GUIDE.md`](WALLS_RESEARCH_GUIDE.md) section 5. Out of scope: `m ≥ 35` grinding, three-logarithm Baker bounds for general Senge–Straus.

## Stages

| Stage | Deliverable | Status (2026-11-29) |
|---|---|---|
| 0 | Sync module counts; commit and push Phase 67–68 | Done (`f098935`, `c229a88`) |
| 1 (69A) | `lcmUpTo n ≤ (291/100)^n` with prefactor 1 for every `n`; `linear_form_kappa14_tight` with `K = 11801^15`; tightened `pillai_effective_max_le`; complete classification of `popcount ≤ 2 ∧ base3Sum ≤ 2` | Done: constant `15·10^55` (also stated as `11801^15`); Pillai `+ 376` and complete lists for `c ≤ 7`; Senge–Straus fully classified (`n ≤ 36`) |
| 2 (69B) | Fifth audit case `3n + 13`; `BiRadixCarrySystemV8` | Done (`cone_audit_five_cases`, `biRadixCarrySystemV8_two_pow_28` with `TwoThreeLaws`, `shield20`, `odd_shift`) |
| 3 (70) | Mahler 2-adic parity itinerary: one lab, one Lean module, time-boxed | Done: itinerary law, `fib(W+2)` class bound, `[1, 64)` empty at horizon 26, barrier `B-41`. True count `≈ (3/2)^W` is lab-only |
| 4 (71) | Release prep per [`PUBLIC_RELEASE_CHECKLIST.md`](PUBLIC_RELEASE_CHECKLIST.md): links, `NOTICE`, `CITATION.cff`, README sections, dry run | Links fixed (0 broken), `NOTICE` and `CITATION.cff` drafted, README sections added, SPDX headers on six flagship modules. Publishing steps and the affiliation choice stay with the owner |

## Stage 1 detail

- The prefactor `11801^1525` in `lcmUpTo_le_291_div_100_pow` comes only from the base range `n ≤ 212940`, which falls back to the `(31/10)^n` bound. A kernel certificate for the base range (balanced `lcm` blocks along a chain of checkpoints) removes it.
- Raised to the 15th power in `TwoLogMeasureSharp`, that prefactor is the whole difference between `K = 11801^22890` and `K = 11801^15`.
- Downstream: the additive constant `640922` in `pillai_effective_max_le` and the bound `n ≤ 2^320765` in `SengeStrausTwoTwo` shrink accordingly, which should bring the last residual Senge–Straus shape within reach of an exhaustive kernel check.
- Existing theorem statements are kept; tight versions are added beside them.

## Note on the `d = 5` cyclotomic search

Run before this plan was written, at the owner's request: complete to `S ≤ 60`, two primitive orbits at `S = 55`. See the Results table in [`phase67_m_infinity_probe_plan.md`](phase67_m_infinity_probe_plan.md).

<!-- APAF Bioinformatics | phase69_v8_and_release_plan.md | Approved | 2026-11-29 -->
