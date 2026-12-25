# Sharp worst-case power from one price history at fixed down frequency and entropy rate (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

This package determines how much power one observed price history can guarantee against all
risk-averse explanations of it, when the true source is only known to be stationary and ergodic. The
statement that one deterministic test attains the three-frequency value is about deterministic tests.
Randomized tests can have a larger guaranteed power when the limiting level is positive. All validity
statements are for fixed horizons, and no convergence rate is claimed.

## Setting

A history is a sequence of up and down moves, coded by `false` and `true`. Fix the risk-neutral down
probability `d ∈ (0,1)`. For a word `x` of length `n`, `K(x)` is its number of down moves, and
`B_{n,u}(x) = u^K(x) (1 - u)^(n - K(x))`.

- The **risk-averse null** consists of the laws proportional to `B_{n,d}(x) g(K(x))` with `g` positive
  and nonincreasing. The **power-utility null** consists of the laws `B_{n,u}` with `0 < u ≤ d`.
- `h` is binary entropy in nats and `D(u‖d)` is the Bernoulli divergence. `𝒜(q,H)` is the set of
  stationary ergodic laws on infinite histories with down frequency `q` and entropy rate `H`. Put
  `ℓ_d(q) = -q log t - (1 - q) log(1 - t)` with `t = min(q,d)`.
- A **test** is deterministic, or randomized with one independent uniform draw. Its guaranteed power
  over a class of sources is the infimum of its rejection probability over the class. The best
  guaranteed power at level `a` is the supremum over the tests of the given type whose rejection
  probability is at most `a` under every law of the null.
- A **level sequence** has `0 < α_n < 1` for `n ≥ 1`, `α_n → α ∈ [0,1)` and
  `-(log α_n)/n → c ∈ [0,∞]`. Its **cutoff** `z` is the largest `u ∈ [d,1]` with `D(u‖d) ≤ c`.
- The cost `f_s(u)` is `1` for `u > z`, `0` for `u = 0` and deterministic tests, and `α` otherwise.
  `ℱ(q,H)` is the set of probability measures `ν` on `[0,1]` with mean `q` and `∫ h dν ≥ H`.
- The **critical case** is `H = h(q)`, `q > d` and `c = D(q‖d)`. There `W_{n,s}(q,H)` is the normal
  probability in `critical_case` below. Otherwise it is the minimum of `∫ f_s dν` over `ℱ(q,H)`.
- For `r ≥ 0`, `ℬ_r` is the union over `0 < q < 1` and `H` of the sources in `𝒜(q,H)` with
  `ℓ_d(q) - H ≥ r`, and `p = inf {q ∈ (0,1) : ℓ_d(q) ≥ r}`. The number `G_s(p)` is
  `α + (1 - α) max(p - z, 0)/(1 - z)`, with the fraction read as `0` for `z = 1`, except for
  deterministic tests with `α ≥ z`, where it is `p`, and with `α < z` and `p ≤ z`, where it is
  `α p/z`.

## Compared theorems

All **22 of 22** theorems stated in `Challenge.lean` and listed in `comparator.json` are proved, with no
cited result as a hypothesis. The fixed `d` satisfies `0 < d < 1` throughout, and names are in the
namespace `OnePriceHistoryVersusEveryRisk`.

1. `worst_case_power`. For `0 < q < 1`, `0 ≤ H ≤ h(q)`, every level sequence outside the critical
    case, each type of test and each of the two nulls, the best guaranteed power over `𝒜(q,H)`
    tends to the minimum of `∫ f_s dν` over `ℱ(q,H)`, and a mixture of at most three down
    frequencies has that minimal cost. For every `α ∈ (d,1)` there are `q` and `H` for which every
    minimizer of the deterministic cost at cutoff `d` charges `{0}`, `(0,d]` and `(d,1]`. One
    sequence of deterministic p-values, valid for the risk-averse null and chosen before `q`, `H`
    and the levels, has worst-case power whose difference from the best guaranteed power of
    deterministic tests of that null tends to zero, in the critical case too.
2. `best_power_limit`. For `0 < q < 1`, `0 ≤ H ≤ h(q)`, every level sequence, each type of test and
    each of the two nulls, the best guaranteed power over `𝒜(q,H)` minus `W_{n,s}(q,H)` tends to
    zero. If `H > 0`, this also holds over the mixing Markov sources in `𝒜(q,H)` of order at most
    `n` with positive transitions.
3. `three_frequencies_suffice`. For `0 ≤ α < 1`, `0 < z ≤ 1`, `0 < q < 1` and `0 ≤ H ≤ h(q)`, the
    minimum of `∫ f_s dν` over `ℱ(q,H)` is attained by a mixture with at most one point in each of
    `{0}`, `(0,z]` and `(z,1]`.
4. `critical_case`. For `0 < d < q < 1` the sources in `𝒜(q,h(q))` are exactly the laws of
    independent moves with down probability `q`. At exponent `c = D(q‖d)` the best guaranteed power
    over this class minus the normal probability `Φ((n D(q‖d) + log α_n)/(√(n q (1 - q)) log(q (1 -
    d)/(d (1 - q)))))` tends to zero, for each type of test and each of the two nulls. Some level
    sequence with this exponent and limit `0` gives this power no limit.
5. `simultaneous_attainment`. For each type of test one sequence of p-values, valid for the
    risk-averse null at every horizon, has three properties. Its worst rejection probability over
    `𝒜(q,H)` at level `α_n` minus `W_{n,s}(q,H)` tends to zero for all `0 < q < 1`, `0 ≤ H ≤ h(q)`
    and every level sequence, also over the restricted Markov sources if `H > 0`. For every source
    in `𝒜(q,H)` with `0 < q < 1`, `-n⁻¹ log p_n` tends almost surely to `ℓ_d(q) - H`, with one
    uniform draw used at all horizons. For `r ≥ 0` with `ℬ_r` nonempty and every level sequence,
    its worst rejection probability over `ℬ_r` at level `α_n` tends to `G_s(p)`.
6. `evidence_rate_converse`. For every source in `𝒜(q,H)` with `0 < q < 1` and all p-values `v_n`
    valid for the power-utility null at every horizon, almost surely `limsup -n⁻¹ log v_n ≤ ℓ_d(q)
    - H`. The uniform draws are independent of the history and may have any joint law.
7. `evidence_rate_eq_zero_iff`. For a source in `𝒜(q,H)` with `0 < q < 1`, the rate `ℓ_d(q) - H` is
    nonnegative, and it is zero exactly when `q ≤ d` and the moves are independent with down
    probability `q`.
8. `positive_level_randomized`. If `0 < α < 1`, every level sequence with limit `α` has cutoff `d`.
    For `0 < q < 1` and `0 ≤ H ≤ h(q)` the randomized value is `α` if `q ≤ d`, and `α + (1 - α) w`
    if `q > d`, where `w` is the smallest number in `[(q - d)/(1 - d), 1]` with `(1 - w) h(d) + w
    h(d + (q - d)/w) ≥ H`.
9. `threshold_function`. The function `τ(v) = d + (h(d) + d log v)/(-log(1 - v))` on `[d,1)` is
    continuous and strictly decreasing, with `τ(d) = 1` and limit `d` at `1`. For every `α ∈ (d,1)`
    the equation `τ(v) = α` has exactly one solution in `(d,1)`.
10. `deterministic_rule`. For `0 < α < 1`, `0 < q < 1` and `0 ≤ H ≤ h(q)`, a rule with four cases
    that exhaust the domain gives a minimizing mixture for the deterministic cost at cutoff `d`.
    The scalar equations in cases 1, 3 and 4 have exactly one solution in the stated ranges.
11. `three_frequencies_necessary`. For `d < α < 1` let `v_* ∈ (d,1)` solve `τ(v_*) = α`. The open
    triangle with vertices `(0,0)`, `(d,h(d))`, `(v_*,h(v_*))` is not empty. For each of its points
    `(q,H)` the deterministic cost at cutoff `d` has exactly one minimizer in `ℱ(q,H)`, with
    positive mass at each of `0`, `d`, `v_*` and no other mass.
12. `vanishing_level`. For `0 < z ≤ 1`, `0 < q < 1`, `0 ≤ H ≤ h(q)` and `α = 0`, the minimum of `∫
    f_s dν` over `ℱ(q,H)` is `0` if `q ≤ z`. If `q > z` it is the smallest `w` in `[(q - z)/(1 -
    z), 1]` with `(1 - w) h(z) + w h(z + (q - z)/w) ≥ H`.
13. `rate_class_power`. For `r ≥ 0` with `ℬ_r` nonempty and every level sequence, the best
    guaranteed power over `ℬ_r` tends to `G_s(p)`, for each type of test and each of the two nulls.
14. `quarter_half_example`. For `d = 1/4`, `q = 1/2` and levels `1/(n + 1)`, the best guaranteed
    power tends to `1/3` at entropy rate `0` and to `1/2` at entropy rate `h(1/4)`, for each type
    of test and each of the two nulls.
15. `finite_windows`. For `0 < q < 1`, `0 ≤ H ≤ h(q)` and words of length `n + 1`, the prefix laws
    of the sources in `𝒜(q,H)` are exactly the balanced probability laws with strongly connected
    graph, first mean `q` and conditional entropy of the last letter at least `H`. Their closure
    drops only the connectivity condition. If `H > 0`, each such connected law has a realization in
    `𝒜(q,H)` that is Markov of finite order. If moreover the law is strictly positive and
    exchangeable, a mixing one of order at most `n + 1` with positive transitions exists.
16. `frequency_limits`. For `0 < q < 1` and `0 ≤ H ≤ h(q)`, every weak limit of laws of the down
    fraction of sources in `𝒜(q,H)`, observed along strictly increasing horizons, lies in `ℱ(q,H)`.
    Every member of `ℱ(q,H)` is such a limit along all horizons, for sources that may change with
    `n`. If `H > 0` these can be mixing and Markov of order at most `n` with positive transitions
    for `n ≥ 1`.
17. `hidden_rate`. For `0 < q < 1` and `0 ≤ H ≤ h(q)`, at every horizon some source in `𝒜(q,H)` has
    the prefix law `B_{n,q}`. If `q ≤ d` and `H < h(q)`, the rate `ℓ_d(q) - H` is positive, but at
    every horizon and every level `a ∈ (0,1)` the best guaranteed power over `𝒜(q,H)` is at most
    `a`, for each type of test and each of the two nulls.
18. `likelihood_cost`. The function `√(2π u (1 - u)) (1 - u (1 - d)/((1 - u) d))` attains its
    maximum `κ(d) > 0` over `0 < u < d`. The largest ratio, over words of length `n`, of the
    likelihood suprema over the risk-averse and the power-utility null, divided by `√n`, tends to
    `κ(d)`. The logarithm of that largest ratio minus `(log n)/2` tends to `log κ(d)`.
19. `longer_horizon_limits`. Let the null at horizon `n` be the restriction to the first `n` moves
    of the risk-averse null at horizon `n + m(n)`, for any `m(n) ≥ 0`. It lies between the
    power-utility null and the risk-averse null. The convergence statements of `best_power_limit`
    and `rate_class_power`, the validity of every p-value valid for the risk-averse null, and the upper
    bound in `evidence_rate_converse` hold for it under the same conditions.
20. `exchangeable_prefix_bound`. For `m ≥ 1` and an exchangeable probability law on words of length
    `n + m`, the probability that the first `n` moves form the word `x` is at most `√(π/e) √((n +
    m)/m) B_{n,K(x)/n}(x)`.
21. `longer_horizon_likelihood`. For the null restricted from horizon `n + m`, the ratio of its
    likelihood supremum to that of the power-utility null is at most `2` at every word with down
    count at least `n d`. For `m ≥ 1` the largest ratio `Λ(n,m)` over all words is at most `max(2,
    √(π (n + m)/(e m)))`. Along `n_j ≥ 1` and `m_j → ∞` with `m_j/n_j → 0`, `Λ(n_j,m_j)/√(n_j/m_j)`
    tends to `√(π/e)`.
22. `market_model`. At zero interest, for an up factor `a > 1` and a down factor `0 < b < 1`,
    `d = (a - 1)/(a - b)` lies in `(0,1)` and is the risk-neutral down probability. The tilts `g(k) = (b/a)^(γ k)` with
    `γ ≥ 0` give exactly the laws `B_{n,u}` with `0 < u ≤ d`, and these belong to the risk-averse
    null. Every `d ∈ (0,1)` comes from such a market.

## Layout

- `Challenge.lean` states the 22 theorems with their definitions and imports only Mathlib. Its proofs are
  placeholders. `Solution.lean` exports the proved theorems, and `comparator.json` lists them.
- `OnePriceHistoryVersusEveryRisk/Defs.lean` holds the definitions, and `OnePriceHistoryVersusEveryRisk/Main.lean` the proofs of
  the 22 theorems from the other modules.
- `OnePriceHistoryVersusEveryRisk/Sanity.lean` has examples that satisfy the hypotheses of the theorems, and for
  each definition of `Challenge.lean` a test that holds and one that fails.
- `OnePriceHistoryVersusEveryRisk/Verify.lean` prints the axioms of 928 public theorems: the 22 compared ones,
  741 others in the library and 165 in `Sanity.lean`. Each uses at most `propext`,
  `Classical.choice` and `Quot.sound`. No proof in the library uses `sorry` or `native_decide`.
- `sources/target.md` and `sources/proof.md` hold the statement and the written proof.
  `sources/lean-proof.md` goes through the written proof step by step and names the Lean theorem for
  each step, or the one that replaces it.

The modules, by subject:

| Subject | Modules |
|---|---|
| Entropy of stationary sources, Markov extensions, windows | `Entropy`, `CondEntropy`, `PrefixExt`, `MarkovExtension`, `StationaryMarkov`, `MarkovErgodic`, `Realization`, `Windows` |
| Sources with entropy rate zero | `ClosedWalks`, `RotationTower`, `TowerEntropy`, `ZeroEntropy` |
| Mixtures and limits of the down fraction | `ProductMixture`, `Frequency` |
| Moment problem and its explicit solutions | `Divergence`, `Moments`, `ThreePoints`, `VanishingLevel`, `Threshold`, `EntropyTriangle`, `DetRule`, `Necessary`, `Formulas` |
| Construction of the p-values | `PValueDefs`, `TailP`, `Marker`, `MarkerBound`, `MarkerLimits`, `WindowScan`, `Combined`, `WindowAverage`, `PValue` |
| Power bounds and the critical case | `Upper`, `UpperMix`, `Lower`, `Normal`, `Critical`, `Sandwich`, `Power` |
| Universal code, ergodic theorem, evidence rates | `Birkhoff`, `Code`, `CodeRate`, `Converse`, `Rates` |
| Likelihood cost | `Nulls`, `Truncation`, `CountCLT`, `BinomialMode`, `Likelihood` |
| Longer horizon | `StirlingRatio`, `ExchangeableBound`, `BinomialMedian`, `HorizonSharp`, `HorizonLimit`, `Horizon` |
| Basic facts and examples of sources | `Basic`, `Iid`, `Periodic` |

## Prior work

- **Aaditya Ramdas, Johannes Ruf, Martin Larsson, and Wouter Koolen**, *"Testing exchangeability: fork-convexity, supermartingales, and e-processes"* (`https://arxiv.org/abs/2102.00630`) (`arXiv:2102.00630`) — Sequential tests of exchangeability against Markov alternatives.
- **Vladimir Vovk**, *"Testing exchangeability in the batch mode with e-values and Markov alternatives"* (`https://arxiv.org/abs/2305.05284`) (`arXiv:2305.05284`) — Batch tests of exchangeability with Markov alternatives.
- **Vladimir Vovk**, *"Testing randomness"* (`https://arxiv.org/abs/1906.09256`) (`arXiv:1906.09256`) — Tests of randomness and of exchangeability.
- **Vladimir Vovk**, *"Exchangeability and randomness for infinite and finite sequences"* (`https://arxiv.org/abs/2512.22162`) (`arXiv:2512.22162`) — Comparison of the exchangeability and iid assumptions.
- **Boris Ryabko and Jaakko Astola**, *"Universal Codes as a Basis for Nonparametric Testing of Serial Independence for Time Series"* (`https://arxiv.org/abs/cs/0506094`) (`arXiv:cs/0506094`) — Universal coding applied to tests of serial independence.
- **Boris Ryabko**, *"On asymptotically optimal tests for random number generators"* (`https://arxiv.org/abs/1912.06542`) (`arXiv:1912.06542`) — Almost sure p-value exponent against the fair coin for a stationary ergodic source.
- **B. Ya. Ryabko and V. A. Monarev**, *"Using Information Theory Approach to Randomness Testing"* (`https://arxiv.org/abs/cs/0504006`) (`arXiv:cs/0504006`) — The uniform stationary law on blocks through length k coexists with entropy rate equal to the binary entropy of the transition parameter.
- **Boris Ryabko**, *"Two-faced processes and random number generators"* (`https://arxiv.org/abs/1512.06961`) (`arXiv:1512.06961`) — A uniform initial k-block gives uniform k-blocks at every position, with binary entropy rate for a transition parameter strictly between zero and one.
- **Ashwin Ram and Aaditya Ramdas**, *"The optimal betting wealth growth rate"* (`https://arxiv.org/abs/2604.25280`) (`arXiv:2604.25280`) — Optimal growth of wealth against iid hypotheses.
- **Daniil Ryabko**, *"Uniform hypothesis testing for ergodic time series distributions"* (`https://arxiv.org/abs/1107.4165`) (`arXiv:1107.4165`) — Uniform consistency of tests between families of stationary ergodic laws.
- **Martin Larsson, Johannes Ruf, and Aaditya Ramdas**, *"A complete characterization of testable hypotheses"* (`https://arxiv.org/abs/2601.05217`) (`arXiv:2601.05217`) — The infimum over all tests between two arbitrary hypotheses of the sum of the two worst-case error probabilities is one minus the total variation distance between their weak-* closed convex hulls.
- **Laura Doval and Vasiliki Skreta**, *"Constrained Information Design"* (`https://arxiv.org/abs/1811.03588`) (`arXiv:1811.03588`) — Bound on the number of posteriors by the number of states and constraints, here three.
- **Jean-René Chazottes, Jean-Marc Gambaudo, Michael Hochman, and Edgardo Ugalde**, *"On the finite-dimensional marginals of shift-invariant measures"* (`https://doi.org/10.1017/S0143385711000526`) (`doi:10.1017/S0143385711000526`) — Finite marginals of stationary laws, background for the window theorem.
- **Sheldon Goldstein, Tobias Kuna, Joel L. Lebowitz, and Eugene R. Speer**, *"Translation invariant extensions of finite volume measures"* (`https://arxiv.org/abs/1508.04448`) (`arXiv:1508.04448`) — Stationary extensions of finite marginals and maximal entropy.
- **Marcus Pivato**, *"Building a Stationary Stochastic Process From a Finite-dimensional Marginal"* (`https://arxiv.org/abs/math/0108081`) (`arXiv:math/0108081`) — The marginal extension problem.
- **Michael Jauch, Andrés F. Barrientos, Víctor Peña, and David S. Matteson**, *"Mixture representations and Bayesian nonparametric inference for likelihood ratio ordered distributions"* (`https://arxiv.org/abs/2110.04852`) (`arXiv:2110.04852`) — The truncation mixture of monotone tilts.
- **Huangjun Zhu, Zihao Li, and Masahito Hayashi**, *"Nearly tight universal bounds for the binomial tail probabilities"* (`https://arxiv.org/abs/2211.01688`) (`arXiv:2211.01688`) — The binomial tail factor at a fixed frequency.
- **R. Kaas and J. M. Buhrman**, *"Mean, Median and Mode in Binomial Distributions"* (`https://doi.org/10.1111/j.1467-9574.1980.tb00681.x`) — The median of a binomial law with integer mean.
- **Lutz Duembgen, Richard Samworth, and Jon Wellner**, *"Bounding distributional errors via density ratios"* (`https://arxiv.org/abs/1905.03009`) (`arXiv:1905.03009`) — Density-ratio bounds for hypergeometric and binomial laws.
- **Boris Ryabko**, *"The time-adaptive statistical testing for random number generators"* (`https://arxiv.org/abs/2001.11838`) (`arXiv:2001.11838`) — A universal-code statistic has the p-value exponent of the most powerful test, used to choose tests from a battery within a time limit.
- **Boris Ryabko and Jaakko Astola**, *"Universal Codes as a Basis for Time Series Testing"* (`https://arxiv.org/abs/cs/0602084`) (`arXiv:cs/0602084`) — Consistent tests from universal codes for each fixed source.
- **Aytijhya Saha and Aaditya Ramdas**, *"Testing exchangeability by pairwise betting"* (`https://arxiv.org/abs/2310.14293`) (`arXiv:2310.14293`) — Growth rate of the wealth of a test of exchangeability for ergodic processes.
- **Senhan Yao**, *"Weak but Not Strong Asymptotic Testability"* (`https://arxiv.org/abs/2607.26476`) (`arXiv:2607.26476`) — Two notions of asymptotic testability for ergodic laws.
- **A. Garivier**, *"The Exhaustive Peres Transform: Extraction and Universal Coding"* (`https://arxiv.org/abs/2610.26396`) (`arXiv:2610.26396`) — A bijection that turns exchangeable bits into fair bits, and codes built from it.
- **Philip H. Dybvig**, *"Inefficient Dynamic Portfolio Strategies or How to Throw Away a Million Dollars in the Stock Market"* (`https://doi.org/10.1093/rfs/1.1.67`) (`doi:10.1093/rfs/1.1.67`) — The cost of inefficient strategies under known probabilities.
- **Steven Vanduffel, Andrew Chernih, Matheusz Maj, and Wim Schoutens**, *"A Note on the Suboptimality of Path-Dependent Pay-Offs in Lévy Markets"* (`https://doi.org/10.1080/13504860802639360`) (`doi:10.1080/13504860802639360`) — Payoff design for risk-averse investors with a fixed horizon.
- **Brendan K. Beare**, *"Optimal measure preserving derivatives revisited"* (`https://arxiv.org/abs/2201.09108`) (`arXiv:2201.09108`) — Pricing kernel monotonicity and stochastic arbitrage for known distributions.
- **Nick W. Koning**, *"Measuring evidence against exchangeability and group invariance with E-values"* (`https://doi.org/10.1214/26-AOS2627`) — E-values for group invariance.
- **Carole Bernard, Gero Junike, Thibaut Lux, and Steven Vanduffel**, *"Cost-efficient Payoffs under Model Ambiguity"* (`https://arxiv.org/abs/2207.02948`) (`arXiv:2207.02948`) — Cheapest payoffs under worst-case distributions.

`sources/litsearch.md` describes how these and other works differ from the results here. That at most
three points suffice may be standard once the problem is reduced to a minimum over measures on `[0,1]`.

## Verification

```sh
lake build OnePriceHistoryVersusEveryRisk Solution
lake env lean OnePriceHistoryVersusEveryRisk/Verify.lean
```

Archive page: https://mathdiscoveries.org/results/what-one-price-history-can-guarantee

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
