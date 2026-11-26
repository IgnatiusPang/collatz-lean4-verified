# Collatz Lean: review of proposed next steps and work plan

Nov 27, 2026 · @Ignatius Pang

Do not prove the 2D zero estimate: its stated payoff (hypothesis-free exclusion of cycles with 1 to 18 circuits) is already proved by a different route, with a stronger bound, in uncommitted work on branch `phase-35`. The plan below lands that work, removes the false hypothesis from `perfectoid_bridge`, and then spends effort where something new is gained.

## Verdict on each proposal

| Proposal | Verdict | Reason |
| --- | --- | --- |
| Five walls (FRACTRAN, density one, mod 2^L automata, linear Lyapunov, two-circuit bit-burn) | Agree | These rule out the cheap routes. I did not re-check the five Lean theorems named. |
| Priority 1: prove the 2D zero estimate | Drop | The payoff already exists. The bound it would give, `2^(6000000000 * b^4)` with `b = bitLen A`, is weaker than the proved `11801^28 * S^85` at every size, and it starts at `A >= 8.7e26` instead of `A >= 11801`. |
| "Bug caught" in `LaurentQuartic2DZeroEstimate` | Confirmed | I checked the counterexample by hand against the matrix definition. The hypothesis is false, so both theorems that assume it currently prove nothing. |
| Proposed fix (coprime reduction, oversampled box, Bezout) | Sound in outline, large in practice | A bivariate zero estimate plus minor extraction is weeks of work for a weaker result. |
| Priority 2: renewal mixing toward Tao's theorem | Scope first | Known mathematics and a real formalisation target, but a multi-month project that by the analysis's own wall 2 cannot settle the conjecture. |
| Priority 3: Hasse moments and `P(-1)` | Hold | No target inequality is named. Start only once someone writes the statement it should prove. |

## What already exists

The two-logarithm bound is proved with no hypotheses in the Mathlib sub-package `CollatzAnalytic`, in the worktree `.worktrees/phase-35` on branch `phase-35`. It is not committed yet, which is why the main checkout does not show it.

- `scaledRhinForm23_unconditional : ScaledRhinForm23 (11801 ^ 28) 85`. For `A >= 11801` and `3^A < 2^S`: `3^A <= (2^S - 3^A) * 11801^28 * S^85`.
- `no_nontrivial_one_circuit_cycles` (Steiner's theorem), `no_nontrivial_cycles_le_eighteen_circuits`, `cycle_bounds_for_every_m`, `effectiveLaurent23_unconditional`, all in `CollatzAnalytic/CollatzAnalytic/UnconditionalCycles.lean`.
- Method: explicit integrals at the points 8, 9, 12 approximating `log(9/8)` and `log(4/3)`, the bound `lcm(1..6T) <= (18/5)^(6T)`, and the existing approximant criterion. No zero estimate, no interpolation determinant.
- Checks: both `lake build` runs pass; `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, custom `axiom` or `native_decide`.

Caveats: the construction is my own derivation and I have not compared it with the literature. The main library's definitions (`ValidCircuits`, `iterShortcut`) were not re-audited. The main library itself still states these results conditionally; the hypothesis is discharged in the sub-package.

## The zero-estimate hypothesis is false as stated

`LaurentQuartic2DZeroEstimate` (`perfectoid_bridge/PerfectoidBridge/LaurentQuarticClosure.lean`, line 326) fails at `A = 3g`, `S = 5g`, `g = 10^27`.

- The side conditions hold: `A >= 8.7e26`, `27^g < 32^g`, `5g <= 6g`. Here `b = bitLen A = 92` and `U = 256 * 92 = 23552`.
- The matrix entry at row `(r, t)`, column `(u, v)` is `choose (u*S + v*A) r * 3^(t*u) * 2^(t*v)`.
- Take the 4001 columns `(u, v) = (3k, 5(4000 - k))`, `k = 0..4000`. All lie in the box, and all have the same node `u*S + v*A = 60000g`.
- Their entries are `choose (60000g) r * 2^(20000t) * (27/32)^(t*k)`: a fixed function of `r` times a function of `t`. So they span a space of dimension at most `T0 + 1 = 92`.
- 4001 columns in a 92-dimensional space are dependent, so the kernel is nonzero and the hypothesis fails.

Consequence: `laurent_quartic_zero_estimate_implies_effectiveQuarticLaurent23` and `laurent_quartic_zero_estimate_closes_eighteen_circuits` assume a false statement. They are valid Lean but carry no content until the hypothesis is replaced. Any README or plan text that describes the cycle results as "reduced to a pure algebraic step" should be corrected.

I have not formalised this counterexample; the check above is by hand from the definitions in `LaurentAnalyticBound.lean` and `LaurentQuarticClosure.lean`.

## Work plan

Steps 1 to 3 are small and remove a false claim from the repository. Step 4 is the first step that produces a new result. Steps 5 and 6 are decisions, not builds.

1. **Land Phases 39 and 40.** Commit the `phase-35` worktree as two commits and merge to `main`. Expect a conflict in `COLLATZ_PLAN.md`, which both sides edited. Owner: the repository owner gives the go-ahead; nothing is committed yet.
   - Done when: `main` contains `CollatzAnalytic/CollatzAnalytic/UnconditionalCycles.lean` and both builds pass there.
2. **Retire the false hypothesis.** In `LaurentQuarticClosure.lean`, add a doc comment on `LaurentQuartic2DZeroEstimate` recording the counterexample above, and correct the file header, `perfectoid_bridge/README.md`, and the two experimental-results notes where they call the reduction complete.
   - Done when: no document describes the cycle results as conditional on that statement alone.
3. **Prove `EffectiveQuarticLaurent23 6000000000` from the Phase 40 bound.** Add `CollatzAnalytic` as a path dependency of `perfectoid_bridge` (both pin Mathlib `v4.36.0`). The proof is a comparison of sizes: if `S > 2A` the gap `2^S - 3^A` already exceeds `3^A`; otherwise `S < 2^(b+1)`, so `11801^28 * S^85 < 2^(85b + 477)`, far below `2^(6000000000 * b^4)`.
   - Done when: `quartic_laurent_closes_eighteen_circuit_cycles` is applied with no hypothesis, and `#print axioms` shows only the three standard axioms.
   - This makes the existing Schwarz and perturbation files unnecessary for the result. Keep them; do not extend them.
4. **Replace the fixed 18 with a threshold in the constants.** The main-library theorem `scaledRhinForm_implies_laurent` accepts any `2κ + j <= 420`; the proved bound has `2κ + j = 198`. Work out how many circuits the unused margin buys with the current verified range (`2^27`), then state and prove the theorem for that count.
   - First deliverable: the number, computed on paper or by script, before any Lean. The second analysis estimates one to two circuits from the exponent margin and a low-20s total from the larger verified range; treat both as estimates to confirm.
   - Use the 2^27 floor in place of the 2^23 floor the current 18-circuit proof uses. Stop if the total gain is under about 4 circuits; it is then not worth a new module.
5. **Scope the Tao formalisation before starting it.** Write the exact Lean statement of the target (`TaoAlmostBoundedOrbits` or a weaker logarithmic-density statement), list which lemmas exist in `SyracuseCharacterBridge.lean` and `LogarithmicDensity.lean`, and estimate the rest. One to two days, output is a go or no-go.
6. **Priority 3 stays parked** until someone names the all-`m` inequality it should improve and by how much.

Rules for all steps: no `sorry`, no custom `axiom`, no `native_decide`; the main library `CollatzLean` stays Mathlib-free; external sources are cited by key from `references.md`.

## Comments on the second analysis

The second analysis is mostly right, and its Option A is the best new-content step on the table. Recommended order for the `main` session: Option C first (with step 2 above), then Option A; Option B stays a scoping exercise (step 5).

| Claim | Verdict | Note |
| --- | --- | --- |
| Moving from 420 to 198 buys only one to two circuits | Plausible, not verified | The per-circuit growth factor in `AffineTelescoping485.lean` is 485/306, about 1.585, as stated (the "3/2" in the text is a slip). I did not redo the estimate. |
| The 18 comes from the 2^23 floor, and the 2^27 floor reaches the low 20s | First half confirmed | `laurent_implies_no_nontrivial_le_eighteen_circuits` uses `nontrivial_cycle_all_ge_8388609`. The "22 to 24" figure is an estimate; step 4 computes it. |
| `InverseTreeQuantitativeDensity.lean` has only a `(log X)^2` family reaching 1 | Consistent with what I see | The theorem list matches, and a search of the main library found no counting theorem for integers reaching 1. I did not read all 450 lines. |
| Crandall's power-law count is the cleanest new milestone | Agree | Known mathematics (`crandall1978` in `references.md`, cited from memory), elementary, and uniform in `X`. |
| No `CollatzLean/` file conflicts between the sessions | Agree | Phases 39 and 40 touch only `CollatzAnalytic/` and root documents. `COLLATZ_PLAN.md` will still conflict. |
| Option C: wire in and commit `perfectoid_bridge/` | Agree, with a condition | Do step 2 first, so the false hypothesis is labelled before the files are committed. |

### Step 7: power-law count of integers reaching 1 (Option A)

Target, stated without real exponents: for every `k`, at least `2^k` integers `n <= 64^k` reach 1. This gives a count of at least about `X^(1/6)` below every `X`.

- **Argument.** An odd `n` not divisible by 3 has Syracuse preimages `(2^e * n - 1) / 3` for `e` in one parity class. Among the three smallest such `e` (all at most 6), exactly one preimage is divisible by 3, so two are usable, and each is below `64n/3`. Depth `k` gives `2^k` exponent words, all landing below `64^k`.
- **Distinctness** comes from the existing `invSyracusePath_injective_of_same_length`; the mod-9 case split is `crandallNode_mod_three_dichotomy` generalised from the trunk to any node.
- **Where.** The main library (`CollatzLean/`), core Lean only. Nothing here needs Mathlib.
- **Done when:** the theorem above is proved, with a corollary in the form `X <= 64 * count(X)^6`, and the usual axiom and forbidden-construct checks pass.
- **Not claimed:** Crandall's own exponent or the stronger Krasikov-Lagarias exponent. The sketch above is mine and is unchecked; confirm the "two of three" count on small cases before building.

## Comments on the `main` session's completion report

The report is accurate about what compiles and misleading about what it means: Track 1's headline result rests on the false hypothesis, and Track 2's "survived" items are true lemmas that do not yet constrain cycles further than existing results.

| Report claim | Verdict | Note |
| --- | --- | --- |
| Build passes, standard axioms only, no `sorry` | Partly checked | My search of `perfectoid_bridge/PerfectoidBridge/` found no `sorry`, custom `axiom` or `native_decide`. I did not re-run the 7705-job build. |
| Track 1: cycle closure "reduced purely to" `LaurentQuartic2DZeroEstimate` | Misleading | That statement is false (see above), so the reduction has no content. The Schwarz and perturbation bounds themselves may well be correct; they are simply not needed now. |
| "Unconditional Vandermonde non-vanishing" | True but narrow | It covers rows `(0, i)` only, the pure-exponential case. It says nothing about the confluent matrix with binomial rows, which is where the counterexample lives. |
| `quartic_laurent_closes_eighteen_circuit_cycles` | Useful | It is conditional on `EffectiveQuarticLaurent23`, which step 3 proves from the Phase 40 bound. After step 3 this theorem becomes hypothesis-free. |
| Experiment 6: no linear Lyapunov function | True, weaker than it sounds | The theorem takes a strictly increasing `g` and exhibits one circuit where `n` rises with popcount and run count unchanged. It rules out that one functional form, evaluated one circuit at a time. |
| Experiment 7: some fall has `b >= 2` for up to 9125 circuits | True, low value | I read the statement, not the proof. It follows from the existing period floor and adds no new restriction on cycles. |
| Experiments 8 and 9: Hasse moments, `P(-1)` | Not checked | Identities that hold on every cycle. No inequality has been derived from them yet, which is why step 6 keeps this parked. |
| Documents updated | Needs correction | `perfectoid_bridge/README.md` and line 181 of `COLLATZ_PLAN.md` on `main` list `LaurentQuarticClosure` as a verified "unconditional closure for m <= 18". Reword under step 2. |

One correction to the second analysis: the wiring it lists under Option C is already done. `PerfectoidBridge.lean` imports both new files, so Option C is only the document fix and the commit.

## What stays open

None of these steps proves the Collatz conjecture, and I see no step from this repository that does.

- **Cycles with many circuits.** A two-logarithm bound excludes cycles only up to a fixed circuit count that grows roughly with the logarithm of the verified range. The published record with this method is 91 circuits (`hercher2022` in `references.md`). No known argument covers all counts.
- **Divergent orbits.** The repository has density-one results only. Going from density one to every `n` is the open problem.
- **Rhin's exponent 13.3.** Still unproved here, and no longer needed for any result above.
