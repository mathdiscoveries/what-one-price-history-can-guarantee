# Prior work

The works below are the closest ones found in searches of arXiv, zbMATH, DataCite, OpenAlex, Google
Scholar and CORE on 2026-12-23. For each query at most the first ten results were read. "Difference"
says what the work does not contain.

## Two restatements used for the search

- **Universal coding and testing.** Price paths are binary strings. The null is a family of
  exchangeable laws with a monotone count tilt. The alternatives are stationary ergodic sources with a
  given frequency and entropy rate, and the question is the worst limiting power.
- **Moment problems and information design.** Minimize an expected cost over probability measures on
  `[0,1]` with a fixed mean and a lower bound on the expected binary entropy.

## Works

| source | title | content | difference |
|---|---|---|---|
| arXiv:2512.22162 | Exchangeability and randomness for infinite and finite sequences | Compares the exchangeability and iid assumptions for finite and infinite sequences. | No power against ergodic sources with fixed frequency and entropy rate. |
| arXiv:1906.09256 | Testing randomness | Reviews methods for testing randomness and exchangeability, mainly online. | No worst-case limiting power by entropy rate. |
| arXiv:1912.06542 | On asymptotically optimal tests for random number generators | For a stationary ergodic source, the p-value exponent against the fair coin is `1 - h` almost surely. | The null is the fair coin, and the result is an exponent for each source. |
| arXiv:2001.11838 | The time-adaptive statistical testing for random number generators | Theorem 1: the same exponent for the most powerful test and for a universal-code statistic. The time-adaptive choice of tests from a battery keeps the level. | As above. |
| arXiv:cs/0602084 | Universal Codes as a Basis for Time Series Testing | Tests built from universal codes are consistent for each fixed source. | No uniform value over sources with fixed frequency and entropy rate. |
| arXiv:cs/0506094 | Ryabko and Astola | Universal coding applied to tests of serial independence. | No worst-case limiting power. |
| arXiv:2102.00630 | Testing exchangeability: fork-convexity, supermartingales, and e-processes | Sequential tests of exchangeability against Markov alternatives. | No sharp value for general ergodic sources. |
| arXiv:2305.05284 | Vovk, batch tests of exchangeability | Batch tests with Markov alternatives. | No sharp value for general ergodic sources. |
| arXiv:2310.14293 | Testing exchangeability by pairwise betting | Growth rate of the wealth for each ergodic process. | No worst-case power. |
| arXiv:2604.25280 | The optimal betting wealth growth rate | Best growth rate when betting against a general iid null with iid data. | Only iid alternatives and growth exponents. |
| arXiv:1107.4165 | Uniform hypothesis testing for ergodic time series distributions | Criteria for uniformly consistent tests between families of ergodic laws. | Qualitative consistency, not an intermediate power. |
| arXiv:2601.05217 | Larsson, Ruf and Ramdas | Theorem 1.5: the infimum over all tests between two arbitrary hypotheses of the sum of the two worst-case error probabilities is one minus the total variation distance between their weak-* closed convex hulls. | The level is not prescribed, and the distance is not computed for ergodic sources with fixed frequency and entropy rate. |
| arXiv:2607.26476 | Weak but Not Strong Asymptotic Testability | Separates two notions of asymptotic testability for ergodic laws. | No power value. |
| doi:10.5281/zenodo.25363067 | Measure overlap and deterministic tests for stationary processes | Abstract only: criteria for vanishing worst-case errors. | No value at fixed frequency and entropy rate in the abstract. |
| doi:10.5281/zenodo.25363026 | Two failures of stronger testing guarantees for stationary ergodic laws | Abstract only: counterexamples for deterministic prefix tests. | As above. |
| arXiv:1811.03588 | Constrained Information Design | An optimal policy needs at most as many posteriors as states and constraints together, here three. | No testing problem, no ergodic sources and no attaining test. |
| doi:10.1093/rfs/1.1.67 | Inefficient Dynamic Portfolio Strategies or How to Throw Away a Million Dollars in the Stock Market | The cost of inefficient strategies under known probabilities. | No test from one history. |
| arXiv:2201.09108 | Optimal measure preserving derivatives revisited | Pricing kernel monotonicity and stochastic arbitrage for known distributions. | No power result. |
| arXiv:2207.02948 | Cost-efficient Payoffs under Model Ambiguity | Cheapest payoffs under worst-case distributions. | Payoff design, not testing. |
| doi:10.1080/13504860802639360 | A Note on the Suboptimality of Path-Dependent Pay-Offs in Lévy Markets | Abstract only: risk-averse investors with a fixed horizon prefer path-independent payoffs in Lévy markets with Esscher pricing. | No statistical test in the abstract. |
| arXiv:2610.26396 | The Exhaustive Peres Transform: Extraction and Universal Coding | Abstract and keyword passages: a bijection that extracts fair bits under every exchangeable law, and universal codes built from it. | No worst-case power. |

## Tools the proof draws on

- Marginal extension and maximal entropy: Chazottes, Gambaudo, Hochman and Ugalde
  (doi:10.1017/S0143385711000526), Goldstein, Kuna, Lebowitz and Speer (arXiv:1508.04448), and the
  survey of Pivato (arXiv:math/0108081).
- The truncation mixture of monotone tilts: Jauch, Barrientos, Peña and Matteson (arXiv:2110.04852).
- The fixed-frequency tail factor of the binomial law: Zhu, Li and Hayashi (arXiv:2211.01688).
- The median of a binomial law with integer mean: Kaas and Buhrman (https://ir.cwi.nl/pub/8056/8056D.pdf).
- Related density-ratio bounds: Dümbgen, Samworth and Wellner (arXiv:1905.03009).

## Limits of the search

Two Zenodo records were available only as abstracts. Paywalled finance journals, printed monographs
and unindexed seminar notes were not searched. That at most three points suffice may be standard once
the problem is reduced to a constrained minimum over measures on `[0,1]`.
