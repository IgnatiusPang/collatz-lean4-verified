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

## What was checked on 2026-11-26

- **Rhin's bound** (`paradoxical2025`, read via search summary, not the 1987 paper itself): for
  integers `u₀, u₁, u₂` with `H = max(|u₁|, |u₂|) ≥ 2`,
  `|u₀ + u₁ log 2 + u₂ log 3| ≥ H^(-13.3)`.
- **Simons' cycle form** (`simons2008`): `|Λ| > exp(-13.3 (0.46057 + log K))` for
  `Λ = (K + L) log 2 - K log 3`. The constant `0.46057` is `ln(log₂ 3)`, converting `H = K + L`
  to `K`.
- **Not found**: any published effective bound supporting exponent `10` as in
  `EffectiveBaker23`. The primary 1987 paper was not read.
