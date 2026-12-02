# References

External sources cited by this project. Cite these entries by key; do not hardcode URLs elsewhere.

| Key | Source | URL |
| :--- | :--- | :--- |
| `rhin1987` | G. Rhin, "Approximants de Padé et mesures effectives d'irrationalité", Séminaire de Théorie des Nombres, Paris 1985–86, Progress in Mathematics 71, Birkhäuser, 1987, pp. 155–164 | https://rd.springer.com/chapter/10.1007/978-1-4757-4267-1_11 |
| `simons-deweger2005` | J. Simons and B. de Weger, "Theoretical and computational bounds for m-cycles of the 3n+1 problem", Acta Arithmetica 117 (2005), 51–70 | (not fetched; cited via the entries below) |
| `simons2008` | J. Simons, "On the (non-)existence of m-cycles for generalized Syracuse sequences", Acta Arithmetica 131.3 (2008) | https://www.impan.pl/shop/en/publication/transaction/download/product/82891 |
| `paradoxical2025` | "Paradoxical behavior in Collatz sequences" (quotes Rhin's bound with `H = max(|u₁|, |u₂|) ≥ 2`) | https://arxiv.org/html/2502.00948v4 |
| `hercher2022` | C. Hercher, "There are no Collatz m-Cycles with m ≤ 91" (*J. Integer Seq.* **26** (2023), Art. 23.3.5; corrigendum 2026-06-14 repairs the proof of Theorem 21 while leaving `K > 7.94 · 10^21` and `m ≤ 91` unchanged, cross-checked in `merle-ootf2026` / `sdw2005/` v1.8 DOI `10.5281/zenodo.24049927`) | https://arxiv.org/abs/2201.00406 |
| `alick-lean` | Lean 4 formalization of an m-cycle bound that assumes Rhin's bound on `log₂ 3` | https://github.com/justinalick/collatz-m-cycles-101-lean |
| `log-irrationality-essay` | "An essay on irrationality measures of pi and other logarithms" (irrationality exponent `< 8.616` for nonzero elements of `ℚ log 2 + ℚ log 3`) | https://arxiv.org/pdf/math/0404523 |
| `hmyz2008` | K. Hicks, G. Mullen, J. Yucas, R. Zavislak, "A polynomial analogue of the 3n+1 problem", American Mathematical Monthly 115 (2008), 615–622 | (cited from memory; not fetched) |
| `bernstein-lagarias1996` | D. Bernstein and J. Lagarias, "The 3x+1 conjugacy map", Canadian Journal of Mathematics 48 (1996), 1154–1169 | (cited from memory; not fetched) |
| `tao2019` | T. Tao, "Almost all orbits of the Collatz map attain almost bounded values" | https://arxiv.org/abs/1909.03562 |
| `alladi-robinson1980` | K. Alladi and M. L. Robinson, "Legendre polynomials and irrationality", J. reine angew. Math. 318 (1980), 137–155 (Zbl 0425.10039) | https://eudml.org/doc/152271 |
| `crandall1978` | R. E. Crandall, "On the '3x+1' problem", Mathematics of Computation 32 (1978), 1281–1292 (at least `x^c` integers below `x` reach 1, for some `c > 0`) | (cited from memory; not fetched) |
| `applegate-lagarias1995` | D. Applegate and J. C. Lagarias, "Density bounds for the 3x+1 problem. II. Krasikov inequalities", *Mathematics of Computation* 64 (1995), 427–438 | https://doi.org/10.2307/2153346 |
| `krasikov-lagarias2003` | I. Krasikov and J. C. Lagarias, "Bounds for the 3x+1 problem using difference inequalities", *Acta Arithmetica* 109 (2003), 237–258 | https://arxiv.org/abs/math/0205002 |
| `sharpe-collatz` | M. Sharpe, "Machine-verified results on the 3x+1 problem (Lean 4)" (MIT License; `Grid50.lean` / `Krasikov50` `X^{0.8676}` density exponent, `NoGo.lean`, `Sturmian.lean`) | https://github.com/msharpe248/collatz |
| `marshall-m-cycles` | L. Marshall, Lean 4 formalization of Collatz $m$-cycle bounds extending Hercher's chain-of-minima method (`m ≤ 111`) | https://github.com/LeeMarshall1113/collatz-m-cycles |
| `barina2021` | D. Barina, "Convergence verification of the Collatz problem" (`2^68` verification), *The Journal of Supercomputing* 77 (2021), 2681–2688 | https://doi.org/10.1007/s11227-020-03368-x |
| `barina2025` | D. Bařina, "Improved verification limit for the convergence of the Collatz conjecture" (`2^71` verification), *The Journal of Supercomputing* 81 (2025), Art. 810 | (cited via `merle-errata2026`; `2^71` limit) |
| `mazur-terras` | L. Mazur, Lean 4 formalization of Terras's finite-stopping-time density-one theorem | https://github.com/lechmazur/terras_density_one |
| `borgatta-shadowing` | P. Borgatta, Lean 4 + Mathlib formalization of Collatz phantom-shadowing core (`sorry`-free) | https://github.com/PieroBorgatta/CollatzShadowing |
| `chamberland1996` | M. Chamberland, "An update on the 3x+1 problem", *Butlletí de la Societat Catalana de Matemàtiques* 11 (1996), 19–45 | (cited from memory; not fetched) |
| `andaloro2000` | P. Andaloro, "On Total Stopping Times Under 3x + 1 Iteration", *The Fibonacci Quarterly* **38** (2000), no. 1, 73–78 | https://www.fq.math.ca/Scanned/38-1/andaloro.pdf |
| `collatz-lean4-verified` | I. Pang, "collatz-lean4-verified: Machine-Checked Partial Results, Reusable (2, 3) Diophantine Theorems, and Formal Barrier Atlas", Apache-2.0 (`v1.0.0`, reserved DOI `10.5281/zenodo.24649155`) | https://github.com/IgnatiusPang/collatz-lean4-verified |
| `brox2000` | T. Brox, "Collatz cycles with few descents", *Acta Arithmetica* **92** (2000), no. 2, 181–188 (DOI `10.4064/aa-92-2-181-188`) | https://eudml.org/doc/207381 |
| `halbeisen-hungerbuhler1997` | L. Halbeisen and N. Hungerbühler, "Optimal bounds for the length of rational Collatz cycles", *Acta Arithmetica* **78** (1997), no. 3, 227–239 (DOI `10.4064/aa-78-3-227-239`) | https://eudml.org/doc/206944 |
| `nashida2026` | H. Nashida, "Expanding cycles are not enough", Zenodo preprint (2026; Definition 3.3 & Corollary 9.1 on generalized staged valuation termination certificates) | https://doi.org/10.5281/zenodo.23081448 |
| `merle-ootf2026` | É. Merle (ORCID `0009-0008-7940-402X`), "one-obstruction-three-faces-lean: Lean 4 formalisations of classical work on Collatz cycles" (Release v1.9, 8 Nov 2026, CC-BY-4.0; concept DOI `10.5281/zenodo.23498095`; `brox2000/` v1.9 DOI `10.5281/zenodo.24052983`, `sdw2005/` v1.8 DOI `10.5281/zenodo.24049927`, `hh1997/` v1.7 DOI `10.5281/zenodo.24041065`; clean-room reference only, zero source copied) | https://doi.org/10.5281/zenodo.24052983 |
| `merle-ootf-github` | É. Merle (ORCID `0009-0008-7940-402X`), `one-obstruction-three-faces-lean` (GitHub repository matching `merle-ootf2026`, CC-BY-4.0) | https://github.com/ericmerle3789/one-obstruction-three-faces-lean |
| `merle-mirror2026` | É. Merle, "A mirror barrier: without a lower bound, staged valuation certificates still cannot rule out cycles of the 3x+1 map", 8-page Zenodo technical note (8 Nov 2026, CC-BY-4.0; extends `nashida2026` by dropping the negative-slope lower bound; first Lean 4 mechanization in clean-room Apache-2.0 via `StagedValuationMirrorBarrier.lean`) | https://doi.org/10.5281/zenodo.24059253 |
| `merle-errata2026` | É. Merle (ORCID `0009-0008-7940-402X`), "Collatz / Syracuse Conditional Cycles — Lean 4 formalization" (`collatz-lab.org`, 2026; literature errata note DOIs `10.5281/zenodo.23535498` v1 & `10.5281/zenodo.24043129` v2; April 2026 preprint v4 erratum DOI `10.5281/zenodo.23496480`) | https://collatz-lab.org/ |
| `lagarias1990` | J. C. Lagarias, "The set of rational cycles for the 3x+1 problem", *Acta Arithmetica* **56**(1) (1990), 33–53 (DOI `10.4064/aa-56-1-33-53`) | https://www.impan.pl/shop/publication/transaction/download/product/106574?download.pdf |
| `matthews1984` | K. R. Matthews and A. M. Watts, "A generalization of Hasse's generalization of the Syracuse algorithm", *Acta Arithmetica* **43**(2) (1984), 167–175 (DOI `10.4064/aa-43-2-167-175`) | https://bibliotekanauki.pl/articles/1392720.pdf |
| `wirsching1998` | G. J. Wirsching, *The Dynamical System Generated by the 3n + 1 Function*, Lecture Notes in Mathematics **1681**, Springer, 1998 | https://doi.org/10.1007/BFb0095985 |
| `monks2006` | K. M. Monks, "The sufficiency of arithmetic progressions for the 3x+1 conjecture", *Proceedings of the American Mathematical Society* **134**(10) (2006), 2861–2872 (DOI `10.1090/S0002-9939-06-08567-4`) | https://monks.scranton.edu/files/pubs/SufficiencyRev4.pdf |
| `kurtz-simon2007` | S. A. Kurtz and J. Simon, "The Undecidability of the Generalized Collatz Problem", *TAMC 2007*, LNCS **4484**, Springer, 2007, 542–553 | https://doi.org/10.1007/978-3-540-72504-6_49 |

## What was checked on 2026-11-26

- **Rhin's bound** (`paradoxical2025`, read via search summary, not the 1987 paper itself): for
  integers `u₀, u₁, u₂` with `H = max(|u₁|, |u₂|) ≥ 2`,
  `|u₀ + u₁ log 2 + u₂ log 3| ≥ H^(-13.3)`.
- **Simons' cycle form** (`simons2008`): `|Λ| > exp(-13.3 (0.46057 + log K))` for
  `Λ = (K + L) log 2 - K log 3`. The constant `0.46057` is `ln(log₂ 3)`, converting `H = K + L`
  to `K`.
- **Not found**: any published effective bound supporting exponent `10` as in
  `EffectiveBaker23`. The primary 1987 paper was not read.
- **`alladi-robinson1980`** (checked 2026-11-27): authors, title, journal, volume, year and
  pages confirmed against the EuDML record; the full text was not read.
- **Phase 37 sources** (`hmyz2008`, `bernstein-lagarias1996`, `tao2019`) were cited from memory
  and not re-read; the Lean statements are self-contained and do not depend on them.
- **Phase 81 sources** (`brox2000`, `halbeisen-hungerbuhler1997`, `nashida2026`, `merle-ootf2026`,
  `merle-ootf-github`, `merle-mirror2026`, `merle-errata2026`, checked 2026-11-30): all formalizations in
  `CollatzAnalytic/CollatzAnalytic/BroxFewDescentsCycles.lean` and
  `CollatzSynthesis/CollatzSynthesis/StagedValuationMirrorBarrier.lean` were written in a strict
  clean-room Apache-2.0 implementation directly against `CollatzLean` without reading or copying
  external `.lean` source files. Dual attribution records both the primary literature (`brox2000`,
  `nashida2026`) and É. Merle's CC-BY-4.0 Zenodo archives/notes (`merle-ootf2026`, concept DOI
  `10.5281/zenodo.23498095`; `merle-ootf-github`; `merle-mirror2026`; `merle-errata2026`).
  Separately reviewed and intentionally **not imported**: (a) Merle's April 2026
  `collatz-conditional-cycles` preprint (Zenodo v4 erratum DOI `10.5281/zenodo.23496480`
  documents circularity in `H3 = DerivedLargeKBound` / `ProductBoundThreshold`, while its
  non-circular `no_cycle_k_le_1322` under `H1`/`H2` is already superseded unconditionally in
  `CollatzAnalytic.UnconditionalCycles`); and (b) S. Hamaji's `collatz-proof-lean4` GitHub
  repository (no license file, no published peer-reviewed article, tree/normalizer modules do not
  encode `3n + 1`, and its `MersenneOrder` trailing-ones burnout lemma is already covered in
  stronger closed form in `CollatzLean.Steiner` and Barrier `B-29`).
