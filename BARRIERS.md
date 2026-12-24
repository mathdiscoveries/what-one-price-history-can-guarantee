# Formalization status (`OnePriceHistoryVersusEveryRisk`)

**Remaining barriers: 0 of 22 compared theorems. External hypotheses: 0.**

All 22 theorems stated in `Challenge.lean` and listed in `comparator.json` are proved in
`OnePriceHistoryVersusEveryRisk/Main.lean`. The proofs use no `sorry` and no `native_decide`, assume no cited
result, and depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. The proofs in
`Challenge.lean` itself are placeholders.

| # | Compared theorem | Status | Main supporting modules |
|---|---|---|---|
| 1 | `worst_case_power` | proved | `Sandwich`, `ThreePoints`, `Necessary` |
| 2 | `best_power_limit` | proved | `UpperMix`, `Lower`, `Critical`, `Sandwich` |
| 3 | `three_frequencies_suffice` | proved | `ThreePoints` |
| 4 | `critical_case` | proved | `Entropy`, `Normal`, `Critical`, `Sandwich` |
| 5 | `simultaneous_attainment` | proved | `PValue`, `CodeRate`, `Sandwich`, `Power` |
| 6 | `evidence_rate_converse` | proved | `Birkhoff`, `Converse`, `Rates` |
| 7 | `evidence_rate_eq_zero_iff` | proved | `Rates` |
| 8 | `positive_level_randomized` | proved | `VanishingLevel` |
| 9 | `threshold_function` | proved | `Threshold` |
| 10 | `deterministic_rule` | proved | `EntropyTriangle`, `DetRule` |
| 11 | `three_frequencies_necessary` | proved | `Necessary` |
| 12 | `vanishing_level` | proved | `VanishingLevel` |
| 13 | `rate_class_power` | proved | `Moments`, `Sandwich` |
| 14 | `quarter_half_example` | proved | `VanishingLevel`, `Power` |
| 15 | `finite_windows` | proved | `ZeroEntropy`, `Realization`, `Windows` |
| 16 | `frequency_limits` | proved | `ProductMixture`, `Frequency` |
| 17 | `hidden_rate` | proved | `Frequency`, `Power` |
| 18 | `likelihood_cost` | proved | `Truncation`, `BinomialMode`, `CountCLT`, `Likelihood` |
| 19 | `longer_horizon_limits` | proved | `Nulls`, `Sandwich`, `Rates` |
| 20 | `exchangeable_prefix_bound` | proved | `StirlingRatio`, `ExchangeableBound` |
| 21 | `longer_horizon_likelihood` | proved | `BinomialMedian`, `HorizonSharp`, `HorizonLimit` |
| 22 | `market_model` | proved | `Nulls` |

## Results proved here because Mathlib lacks them

- **The pointwise ergodic theorem** for integrable functions under an ergodic map of a probability
  space (`tendsto_average_of_ergodic` in `Birkhoff`).
- **One direction of the Shannon–McMillan–Breiman theorem** for stationary ergodic binary sources with
  entropy rate `H`: almost surely, for every `ε > 0`, the mass of the observed prefix is eventually at
  most `e^{-n(H - ε)}` (`ae_ownMass_le_exp` in `Converse`). The other direction is not needed and not
  proved.
- **Stationary extensions of finite marginals**: every balanced law on words of length `n + 1` with
  strongly connected graph is the prefix law of a stationary ergodic source with entropy rate zero, and
  of a Markov one of order at most `n` whose entropy rate is the conditional entropy of the last letter
  (`exists_source_zero_entropy` in `ZeroEntropy`, `exists_markov_source` in `Realization`).
- **The median of a binomial law**: the probability of at most `k` successes is at least `1/2` if
  `k ≥ n d`, for `0 ≤ d ≤ 1` (`half_le_lowerTail` in `BinomialMedian`).
