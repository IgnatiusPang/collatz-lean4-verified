# References

External sources cited by this project. Cite these entries by key; do not hardcode URLs elsewhere.

| Key | Source | URL |
| :--- | :--- | :--- |
| `rhin1987` | G. Rhin, "Approximants de Padé et mesures effectives d'irrationalité", Séminaire de Théorie des Nombres, Paris 1985–86, Progress in Mathematics 71, Birkhäuser, 1987, pp. 155–164 | https://rd.springer.com/chapter/10.1007/978-1-4757-4267-1_11 |
| `simons-deweger2005` | J. Simons and B. de Weger, "Theoretical and computational bounds for m-cycles of the 3n+1 problem", Acta Arithmetica 117 (2005), 51–70 | (not fetched; cited via the entries below) |
| `simons2008` | J. Simons, "On the (non-)existence of m-cycles for generalized Syracuse sequences", Acta Arithmetica 131.3 (2008) | https://www.impan.pl/shop/en/publication/transaction/download/product/82891 |
| `paradoxical2025` | "Paradoxical behavior in Collatz sequences" (quotes Rhin's bound with `H = max(|u₁|, |u₂|) ≥ 2`) | https://arxiv.org/html/2502.00948v4 |
| `hercher2022` | C. Hercher, "There are no Collatz m-Cycles with m ≤ 91" | https://arxiv.org/abs/2201.00406 |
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
| `barina2021` | D. Barina, "Convergence verification of the Collatz problem", *The Journal of Supercomputing* 77 (2021), 2681–2688 | https://doi.org/10.1007/s11227-020-03368-x |
| `mazur-terras` | L. Mazur, Lean 4 formalization of Terras's finite-stopping-time density-one theorem | https://github.com/lechmazur/terras_density_one |
| `borgatta-shadowing` | P. Borgatta, Lean 4 + Mathlib formalization of Collatz phantom-shadowing core (`sorry`-free) | https://github.com/PieroBorgatta/CollatzShadowing |
| `chamberland1996` | M. Chamberland, "An update on the 3x+1 problem", *Butlletí de la Societat Catalana de Matemàtiques* 11 (1996), 19–45 | (cited from memory; not fetched) |
| `collatz-lean4-verified` | I. Pang, "collatz-lean4-verified: Machine-Checked Partial Results, Reusable (2, 3) Diophantine Theorems, and Formal Barrier Atlas", Apache-2.0 (`v1.0.0`, reserved DOI `10.5281/zenodo.24649155`) | https://github.com/IgnatiusPang/collatz-lean4-verified |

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
