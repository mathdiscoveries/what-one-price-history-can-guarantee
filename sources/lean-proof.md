# How the Lean proof follows the written proof

The written proof is `proof.md` in this folder. The tables below go through it from start to end. A step
marked **proved** has a Lean theorem with the content of the step. A step marked **replaced** is not
stated in Lean in the written form, and the row says what Lean proves instead. All names are in the
namespace `OnePriceHistoryVersusEveryRisk`, partly in its sub-namespaces `Marker` and `LongHorizon`. The
column "Module" gives the file in the folder `OnePriceHistoryVersusEveryRisk`. No cited result is assumed.
Mathlib supplies the central limit theorem, the ergodicity of irrational rotations, the martingale
convergence theorem, Stirling's formula and the compactness of probability measures on a compact space.

Fixed throughout: `0 < d < 1`, `0 < q < 1` and `0 ≤ H ≤ h(q)`. The variable `det` is `true` for
deterministic tests and `false` for randomized ones. Lean's `n` is a natural number, and `Levels a α c`
says that `0 < a n < 1` for `n ≥ 1`, `a n → α ∈ [0,1)` and `-(log (a n))/n → c ∈ [0,∞]`.

## Routes that differ most

- **Shannon–McMillan–Breiman.** The written proof cites the theorem. Lean proves only the direction the
  converse needs, that `A_n(X_1^n) ≤ e^{-n(H - ε)}` eventually, almost surely. It bounds `A_n` by
  `(n + 1)²` times a product of conditional masses of the present move given the future, and applies the
  ergodic theorem to truncated logarithms.
- **The ergodic theorem.** Mathlib has no pointwise ergodic theorem, so `Birkhoff` proves it for
  integrable functions under an ergodic map.
- **The extension with entropy zero.** The written proof uses rational corner flows and Euler circuits.
  Lean writes the balanced law as a convex combination of closed walks of one common length through one
  common vertex.
- **Weak limits.** The written proof takes a weak limit `ρ` of the rejected mass. Lean tests with fixed
  continuous functions that converge pointwise on `[0,1]` to the cost `f_s`.
- **The exchangeable prefix bound.** Lean compares the two binomial coefficients directly through the
  constants `c_j` and `ψ`, without identity (16).
- **The binomial median.** For `k ≤ n - k` Lean uses the derivative of the binomial distribution function
  in its parameter, not the sign changes of `R_j`.

## Introduction and Section 1: finite windows

| Step of `proof.md` | Status | Lean theorem | Module |
|---|---|---|---|
| Thresholding a valid p-value gives a test at every level in `[0,1]` | proved | `IsTypedPValue.isTest` | `Sandwich` |
| `h_j` decreases, by conditioning and stationarity | proved | `antitone_nextEntropy` | `Entropy` |
| Chain rule, Cesàro means, and the entropy rate exists as the limit of `h_j` | proved | `nextEntropy_prefixLaw`, `tendsto_wordEntropy_div`, `exists_tendsto_nextEntropy`, `tendsto_nextEntropy` | `Entropy` |
| `J(μ) = h_{n-1} ≥ H` for the window law of a source | proved | `le_nextEntropy`, for windows of length `n + 1` | `Entropy` |
| Window laws are balanced | proved | `isBalanced_prefixLaw` | `Entropy` |
| Every positive edge lies on a cycle, so ergodicity gives one strongly connected component | **replaced** | `isStronglyConnected_prefixLaw`. Let `u` be a vertex on a positive edge. The histories whose first `n` moves lie in the set reachable from `u` are almost surely mapped into themselves by the shift. They have positive probability, because the word `u` has, so by ergodicity they have probability one. Cycles through single edges are not used | `Entropy` |
| Markov extension `P⁺` of a balanced law: stationary, with the given window law | proved | `exists_markov_extension`. The measure on infinite histories comes from compactness (`exists_measure_of_consistent`) | `MarkovExtension`, `PrefixExt` |
| `P⁺` is ergodic if the graph is strongly connected, even if periodic | proved | `ergodic_of_markov`, by a maximum principle for the conditional probability of an invariant event given the first `n` moves | `MarkovErgodic` |
| `P⁺` has entropy rate `J(μ)` | proved | `nextEntropy_markov`, `tendsto_wordEntropy_markov`, `exists_markov_source` | `StationaryMarkov`, `Realization` |
| Rational corner flows, common denominator, Euler circuits from one vertex | **replaced** | `exists_closed_walk_mixture`: a balanced law with strongly connected graph is a convex combination of the edge frequencies of closed walks of one common length through one common vertex. It rests on `exists_closed_walk`, `mem_of_balanced` and `mem_closedCone` | `ClosedWalks`, `ZeroEntropy` |
| Arcs of length `a_i` on the circle | proved | `arcIndex_eq`, `integral_arcIndex` | `RotationTower` |
| The step on offsets and circle points preserves the product measure | proved | `measurePreserving_towerStep` | `RotationTower` |
| That step is ergodic, through irrational rotation and Fourier coefficients | proved | `ergodic_rotation`, `ergodic_towerStep`, `ergodic_towerSource`. The rotation angle is `√2` modulo one, and Mathlib’s theorem on irrational rotations takes the place of the Fourier argument | `RotationTower`, `TowerEntropy` |
| The seams are legal and the current edge is the current window, so `P⁰` has window law `μ` | proved | `firstMoves_towerHistory`, `prefixLaw_towerSource`. Each edge emits its first bit, so the window starts at the current position and no shift to an ending block is needed | `TowerEntropy` |
| Block entropy of `P⁰` is `O(log(m + 1))`, so its rate is zero | proved | `card_words_le`, `wordEntropy_le_log`, `tendsto_entropy_towerSource`. With `ℓ + 1` offsets and `k` walks at most `(ℓ + 1)(3km + 1)` words of length `m` have positive mass | `TowerEntropy` |
| Conclusion for `H = 0` | proved | `exists_source_zero_entropy` | `ZeroEntropy` |
| Interpolation between `P⁰` and `P⁺` for `0 < H < J(μ)`, and `P⁺` for `H = J(μ)` | proved | `exists_source_of_pos`, for `0 < H ≤ J(μ)` | `Realization` |
| Shorter construction for positive exchangeable `μ` and `0 < H ≤ J(μ)`, with mixing | proved | `copyLaw`, `exists_markovSource_of_exchangeable`, `isMixing_of_markov_pos`. Lean defines the law of a word with its next letter under the mixed update and takes the Markov extension of that law | `Realization`, `MarkovErgodic` |
| Concavity of conditional entropy | proved | `nextEntropy_mix_ge` | `CondEntropy` |
| The laws with balance, mean `q` and `J ≥ H` form a closed set, and this set is the closure | proved | `isClosed_windows`, `finite_windows_proof` | `Windows` |
| `B_{n,q}` is a prefix law at every rate `H ∈ [0,h(q)]` | proved | `sources_nonempty` | `Frequency` |
| For `q ≤ d` the worst rejection probability is at most the level | proved | `hidden_rate_aux`, and `hidden_rate` for the full claim | `Power`, `Main` |

## Section 2: down fractions

| Step of `proof.md` | Status | Lean theorem | Module |
|---|---|---|---|
| Inequality (7) | **replaced** | `mul_le_wordEntropy`, `wordEntropy_le` and `entropyRate_le_integral` prove the first and the last expression of (7) in order, `n H ≤ H(X_1^n) ≤ log(n + 1) + n E h(U_n)`, for `n ≥ 1` in the upper bound. The middle expression with `log C(n,K)` is not stated. The upper bound is Gibbs’ inequality against the fitted product masses divided by `n + 1` | `Entropy`, `Frequency` |
| Weak subsequential limits of the laws of `U_n` lie in `ℱ(q,H)` | proved | `frequency_limits_proof`, first part | `Frequency` |
| `L_n(ν)` is exchangeable and `J(L_n(ν)) ≥ ∫ h dν` | proved | `isExchangeable_mixLaw`, `integral_binEntropy_le_nextEntropy` | `ProductMixture` |
| The smoothed prefix is realized at the exact rate | proved | `exists_source_smoothLaw`, for every smoothing weight in `(0,1]`, by a mixing Markov source of order at most the window length if `H > 0` | `ProductMixture` |
| `E[(U_n - u)²] ≤ 1/(4n)` and the estimate with the modulus of continuity | **replaced** | `sum_iidMass_sq` gives the exact variance `n u (1 - u)` of the count. `exists_forall_abs_sum_iidMass_sub_le` gives convergence of `E f(U_n)` to `f(u)`, uniformly in `u ∈ [0,1]`, for each bounded continuous `f`, without the displayed rate | `ProductMixture` |
| Every `ν ∈ ℱ(q,H)` is a full-sequence weak limit | proved | `frequency_limits_proof`, second part, with `ε_n = 1/(n + 1)` | `Frequency` |
| At fixed `n ≥ 1` the worst power is at most the power under `L_n(ν)`, also over the restricted sources if `H > 0` | proved | `worstPower_sources_le`, `worstPower_markovSources_le` | `Frequency` |
| `ℱ(q,H)` is compact, `f_s` is lower semicontinuous, so the minimum is attained | **replaced** | `three_frequencies_suffice_proof` minimizes a cost that is linear in the weights over a compact set of weights and points, with one point in `[0,z]` and one in `[z,1]`. It then passes from a minimizer to a mixture with at most one point in each cell and cost `mixValue`. Compactness of `ℱ(q,H)` is not stated | `ThreePoints` |
| On each cell replace `ν` by its conditional mean | proved | `cell_mean`, `exists_three_points` | `ThreePoints` |

## Section 3: upper bounds on power

| Step of `proof.md` | Status | Lean theorem | Module |
|---|---|---|---|
| `e_n(u) ≤ α_n` for `0 ≤ u ≤ d`, and `e_n(0) = 0` for deterministic tests | proved | `iidPower_le_level`, `iidPower_zero_of_det` (level below one) | `Upper` |
| `e_n(u) → 0` for `d < u ≤ 1` with `D(u‖d) < c` | proved | `eventually_iidPower_le`, uniformly over all functions with values in `[0,1]` and mean at most the level under `B_{n,d}`. The law of large numbers is Chebyshev’s inequality for the count, `sum_iidMass_far` | `Upper` |
| `D(·‖d)` is continuous and strictly increasing on `[d,1]` | proved | `continuousOn_klBin`, `strictMonoOn_klBin`. Strict convexity takes the place of the derivative | `Divergence` |
| `limsup e_n(u) ≤ f_s(u)` for `u ∈ [0,1]`, except at `u = z > d` | proved | `eventually_iidPower_le_cost` | `Upper` |
| Moving the atom at `z` and restoring the mean | proved | `exists_feasible_power_le`: outside the critical case, for each `ε > 0` one `ν ∈ ℱ(q,H)` has mixture power at most the minimum plus `ε` for all large `n` and all tests of level `α_n` | `UpperMix` |
| At `H = h(q)` only `ν = δ_q` is feasible, and an atom at `z = q > d` is the critical case | proved | `feasible_max_eq_dirac`, `critical_of_cutoff_eq` | `UpperMix` |
| Conclusion for the suprema | proved | `limit_of_subclass`, `bestPower_le` | `Sandwich` |

## Section 4: the p-values

| Step of `proof.md` | Status | Lean theorem | Module |
|---|---|---|---|
| A positive nonincreasing count tilt gives an upper tail at most its binomial probability | proved | `upperTail_tiltLaw_le`. Lean compares `g(K)` with its value at the threshold instead of using a covariance | `TailP` |
| `T_n` is valid | proved | `tailP_valid` | `TailP` |
| Bound (8) for `U_n ≥ d` | proved | `tailP_le_exp`, for `n ≥ 1`, from the likelihood ratio at the fitted parameter (`tailP_le_ratio_aux`, `ratio_fitted_eq_exp`) instead of a minimum over `v` | `PValue`, `TailP` |
| `B_n^*` is valid | proved | `codeP_valid`, for every positive word law in place of `Q_n` | `Combined` |
| `S_{n,det}` of (9) is valid, ties included | proved | `markerP_valid` | `Combined` |
| The combination (10) is valid | proved | `isTypedPValue_comboP`, and `isTypedPValue_univP` with the code of Section 7 | `PValue`, `Sandwich` |
| The numbers `a_j` are nonincreasing | proved | `antitone_firstCount`, for counts of words with a given down count, by cyclic rotation of the word | `Marker` |
| `a_1 ≤ 1/m` for `n ≥ 2m - 1` | proved | `mul_firstCount_zero_le` | `Marker` |
| Summation by parts bounds the excess mass by `L a_1` | **replaced** | `sum_residues_le`: for `L ≥ 1` and a nonincreasing sequence of natural numbers that vanishes from `N` on, the mass on the first `b` residues modulo `L` is at most `b/L` times the total plus `b` times the first term. Applied to counts of words and divided by their total, this is the written bound for `b ≤ L` | `Marker` |
| `k` is a mode of the binomial law at `k/n`, so conditioning costs at most `n + 1` | proved | `countMass_le_mode`, `one_le_mul_countMass`, for `0 < k < n` | `MarkerBound` |
| Bound on the probability of no marker | proved | `noBlock_mass_le`, `noBlockCount_le`, with `(1 - δ^m)^⌊n/m⌋` in place of the exponential | `MarkerBound` |
| Estimate (11), and the error tends to zero | proved | `markerP_le`, `tendsto_markerErr`, `tendsto_gridSize`, `tendsto_gridSize_div` | `MarkerBound`, `MarkerLimits` |
| A marker starts at a given position with probability at most `1/m` | proved | `mul_measureReal_absBlock_le` | `WindowScan` |
| The excluded starts cost at most `2L/m` | proved | `measureReal_badScan_le` | `WindowScan` |
| On the other paths the scores run through the grid or are all zero | **replaced** | `card_score_le`: for `b ≤ L`, at least `b` of the `L` windows have score at most `b/L` | `WindowScan` |
| Down fractions of the windows differ by at most `L/n` | proved | `abs_downFraction_shift_sub_le`, with bound `i/n` between the window shifted by `i` and the first one | `WindowScan` |
| Estimate (12), uniformly over stationary sources | proved | `window_average_step`, `window_average_det` (`α > 0`), `window_average` (both types, `α ≥ 0`) | `WindowAverage`, `PValue` |
| Estimate (12) for randomized tests, from the uniform component | proved | `le_rejectProb_random`, `window_average` | `Combined`, `PValue` |

## Section 5: lower bounds and the critical case

| Step of `proof.md` | Status | Lean theorem | Module |
|---|---|---|---|
| Subsequences along which the laws of `U_n` converge weakly | proved | `exists_subseq_tendsto` | `Lower` |
| The measures `ρ_n`, their limit `ρ`, and `ρ ≥ αν`, `ρ = ν` on the two cells | **replaced** | `eventually_power_ge` bounds the rejection probability below by the mean of a fixed continuous function `α · low + high` of `U_n`, up to `ε`. `tendsto_lowFun` shows that these functions tend to `f_s` pointwise on `[0,1]` | `Lower` |
| (8) forces rejection once `U_n ≥ z + δ`, for large `n` | proved | `eventually_comboP_le` | `Lower` |
| `α = 0` if `z > d`, in particular if `z = 1` | proved | `level_eq_zero_of_lt_cutoff` | `Divergence` |
| Inequality (13) | proved | `eventually_power_ge_of_tendsto`: along the subsequence the power is eventually at least `∫ f_s dν - ε` | `Lower` |
| Lower bound for the worst case, also for the restricted sources | proved | `eventually_forall_power_ge`, `limit_of_subclass`, `limit_sources`, `limit_markovSources` (`H > 0`) | `Lower`, `Sandwich` |
| At `H = h(q)` the source is iid with parameter `q` | proved | `prefixLaw_eq_iidMass`, `eq_iidSource_of_prefixLaw` | `Entropy`, `Power` |
| Critical case, `0 < d < q < 1` and `n ≥ 1`: the power at level `α_n` is at most `P_q(Z_n ≥ t) + e^t α_n` | proved | `iidPower_le_ratioTail`, `eventually_iidPower_le_criticalValue` (with `t = b_n - n^{1/4}`) | `Critical` |
| Critical case: `B_{n,d}(K ≥ k) ≤ e^{-Z_n(k)}` and the lower bound | proved | `tailP_le_ratio`, `eventually_criticalValue_le` | `PValue`, `Critical` |
| Uniform convergence of the distribution functions, also for left limits, and shifts of order `o(√n)` | proved | `eventually_stdCount_uniform`, `eventually_stdCount_tail`, `eventually_ratioTail`, `eventually_ratioTail_shift` | `Normal`, `Critical` |
| The answer (3) can oscillate | proved | `levels_oscLevel`, `criticalValue_oscLevel`, `not_tendsto_of_oscLevel` | `Critical` |
| Simultaneity: the chain of inequalities for one sequence, and its limits | proved | `worstPower_le_bestPower`, `IsTest.anti`, `sandwich`, `limit_of_subclass`. The sequence `univP det d n` is defined from `d` and the type alone | `Sandwich` |

## Section 6: explicit formulas

| Step of `proof.md` | Status | Lean theorem | Module |
|---|---|---|---|
| `α = 0` or randomized tests, `q ≤ z`: use `δ_q` | proved | `mixValue_eq_level`: the minimum is `α` | `VanishingLevel` |
| Lower bound `w ≥ (q - z)/(1 - z)`, and raising the lower mean to `z` raises the entropy integral | proved | `mass_mem_weightSet`, `entropy_le_of_spread`. Concavity on four points takes the place of the derivative | `VanishingLevel` |
| Two atoms realize each weight, and a smallest feasible weight exists | proved | `exists_of_mem_weightSet`, `exists_isLeast_weightSet`, `mixValue_eq_of_isLeast`, `vanishing_level_proof` | `VanishingLevel` |
| The largest entropy integral increases strictly with `w` | proved | `chord_height_lt`, for `0 < z < q < 1` and `w` in `[(q - z)/(1 - z), 1]` | `EntropyTriangle` |
| The example `d = z = 1/4`, `q = 1/2`, with values `1/3` and `1/2` | proved | `mixValue_quarter_half_zero`, `mixValue_quarter_half`, `quarter_limit` | `VanishingLevel`, `Power` |
| `α > 0` forces `c = 0` and `z = d`, and the randomized formula | proved | `exponent_eq_zero`, `cutoff_zero`, `positive_level_randomized_proof` | `Divergence`, `VanishingLevel` |
| Threshold lemma: the two formulas, continuity, strict decrease, `τ(d) = 1`, limit `d` at `1` | proved | `tau_split`, `continuousOn_tau`, `deriv_sign` (the sign of `G`), `strictAntiOn_tau`, `tau_self'`, `tendsto_tau`, `lt_tau`, `threshold_function_proof` | `Threshold` |
| `h(x)/x` and the secant slope from `P(d)` decrease strictly | proved | `ratio_lt`, `secant_lt` | `Threshold`, `EntropyTriangle` |
| The partition into four cases, and the triangle with its weights | proved | `above_base`, `mem_entropyTriangle_iff`, `mem_entropyTriangle_of_between`, `triangle_weights`, and `deterministic_rule_proof` for the whole rule | `DetRule`, `EntropyTriangle` |
| Unique scalar solutions in cases 1, 3 and 4 | proved | `existsUnique_ratio`, `existsUnique_secant` | `EntropyTriangle` |
| An affine bound (14) gives a lower bound for every feasible cost | proved | `certificate_le`, `isMinimizer_of_certificate` | `Moments`, `DetRule` |
| Case 1 | proved | `certificate_top` (for `v < 1`), `isMinimizer_case_one` | `DetRule` |
| Case 2, for `α > d` and for `α ≤ d` | proved | `isMinimizer_case_two`, `isMinimizer_case_two_low`, `isMinimizer_case_two_high` | `DetRule` |
| Case 3 | proved | `certificate_low`, `isMinimizer_case_three` | `DetRule` |
| Case 4 | proved | `denominator_pos`, `certificate_high`, `isMinimizer_case_four` | `DetRule` |
| Three points are necessary, and the minimizer is unique in the open triangle for `α > d` | proved | `exists_pos_weights`, `contact_points`, `eq_pointMix_of_isMinimizer`, `three_frequencies_necessary_proof` | `Necessary` |
| `G_s` is nondecreasing and continuous on `[0,1]` | proved | `monotoneOn_rateValue`, `continuousOn_rateValue`, for `0 ≤ α < 1` and `0 < z ≤ 1`. Continuity, and the next two rows, also need `α = 0` if `z = 1`, which holds for every level sequence (`level_eq_zero_of_lt_cutoff`) | `Moments`, `Divergence` |
| `G_s` is a convex minorant of `f_s`, so Jensen gives the bound | **replaced** | `rateValue_le_integral_cost`: `G_s` at the mean of `ν` is at most `∫ f_s dν`. A supporting line at the mean is used, and convexity of `G_s` is not stated | `Moments` |
| At `H = 0` the minimum equals `G_s(q)` | proved | `mixValue_zero_entropy` | `Moments` |
| The two bounds for `ℬ_r`, also for `p = 0` | proved | `limit_rateClass` | `Sandwich` |
| For `0 < α < d`, `0 < p < d` the guarantees are `αp/d` and `α` | proved | `rateValue_low` at cutoff `d`, with `limit_rateClass` | `Power`, `Sandwich` |

## Section 7: likelihood cost and evidence rates

| Step of `proof.md` | Status | Lean theorem | Module |
|---|---|---|---|
| Power tilts are exactly the product laws with parameter in `(0,d]` | proved | `iidMass_eq_tiltLaw_pow`, `tiltLaw_pow_mem_powerNull`, `market_model_proof` | `Nulls` |
| `C_n(x) = B_{n,min(k/n,d)}(x)` | proved | `iidMass_le_of_mode`, `iidMass_le_iidMass_min`, `supLikelihood_powerNull`. The inequality `1 + t ≤ e^t` takes the place of the derivative | `Truncation` |
| Truncation mixture, and truncations are limits of null laws | proved | `tiltLaw_eq_sum_truncLaw`, `tendsto_tiltLaw_truncLaw` | `Truncation` |
| `M_n(x) = B_{n,d}(x)/F_n(k)` | proved | `supLikelihood_monotoneNull`, by comparing `g` with its value at `k`. The mixture is not needed for this | `Truncation` |
| Formula (15), and ratio one at `k = 0` | proved | `likRatio_of_le`, `likRatio_of_ge` (`n ≥ 1`), `modeMass_zero` | `Likelihood`, `BinomialMode` |
| Backward ratios, and `S_{n,k} → 1/(1 - r(u))` for `u < d` | proved | `choose_sub_eq`, `lowerTail_eq_mul_tailSum`, `backRatio_eq_zero`, `backRatio_le`, `tendsto_backRatio`, `tendsto_tailSum` (`0 ≤ u < d`) | `BinomialMode` |
| Stirling limit and uniform bound for `1/b_{n,k}(k/n)` | proved | `inv_modeMass`, `tendsto_inv_modeMass` (`0 < u < 1`), `inv_modeMass_le` (`1 ≤ k < n`) | `BinomialMode` |
| `S_{n,k} ≥ 1`, and `S_{n,k} → ∞` for `k/n → d` | proved | `one_le_tailSum`, `tendsto_tailSum_atTop` | `BinomialMode` |
| `F_n(k) ≥ F_n(⌊nd⌋) → 1/2` for `k > nd` | proved | `lowerTail_mono`, `tendsto_lowerTail_floor`, `exists_le_lowerTail` | `Truncation`, `CountCLT` |
| The scaled ratio converges along subsequences, and the limit has a positive maximum | proved | `tendsto_likRatio_div_sqrt`, `exists_isMaxOn_kappaFun`, `kappaFun_pos` | `Likelihood` |
| `max_x M_n/C_n = (κ(d) + o(1)) √n`, and its logarithm | proved | `likelihood_cost_proof` | `Likelihood` |
| `1 ≤ M_n/C_n = O_d(√n)` | proved | `one_le_likRatio`, `exists_supLikelihood_le` (`n ≥ 1`) | `Likelihood` |
| The code `Q_n` is a positive word law | proved | `codeMass`, `codeMass_pos`, `sum_codeMass`, `orderMass_update_add` | `Code` |
| The code masses are integrals of Bernoulli factors | proved | `lap_eq_integral`: `1/((a + b + 1) C(a + b, a)) = ∫_0^1 u^a (1 - u)^b du`. Lean defines the mass at order `j` by the product on the left and does not construct the random parameters | `Code` |
| Length bound for `-log Q_n` | proved | `neg_log_codeMass_le`, with the entropy sum written through occurrence counts | `Code` |
| The ergodic theorem for finite words, and `U_n → q` | proved | `tendsto_average_of_ergodic`, `ae_tendsto_occ`, `ae_tendsto_downFraction` | `Birkhoff`, `CodeRate` |
| `limsup -n⁻¹ log Q_n ≤ H` almost surely | proved | `ae_code_length_le` | `CodeRate` |
| `-n⁻¹ log M_n → ℓ_d(q)` | **replaced** | `code_rate`: almost surely, for each `ε > 0`, eventually `M_n ≤ e^{-n(ℓ_d(q) - H - ε)} Q_n`. Only this upper bound on `M_n` is used | `CodeRate` |
| The evidence rate of (10) is at least `R(A)` | proved | `ae_evidenceRate_ge` | `Power` |
| `R(A) = h(q) - H + D(q‖t) ≥ 0`, and its zero set | proved | `surprisal_eq`, `rate_nonneg`, `evidence_rate_eq_zero_iff_proof` | `Rates` |
| Shannon–McMillan–Breiman | **replaced** | `ae_ownMass_le_exp`: almost surely, for each `ε > 0`, eventually `A_n(X_1^n) ≤ e^{-n(H - ε)}`. It uses `condExp_first`, `ae_tendsto_backMass`, `ae_futureMass_pos`, `integral_ownMass_ratio_le`, `ae_ownMass_le_prod` and `le_integral_min_futureMass` | `Converse` |
| `n⁻¹ log(A_n/B_{n,t}) → R(A)` | **replaced** | `ae_ownMass_le_iidMass`: for each `ε > 0`, almost surely eventually `A_n ≤ e^{n(R(A) + ε)} B_{n,t}`, with `t = min(q,d)` | `Rates` |
| `A(D_n ∩ E_n) ≤ e^{-nε/2}`, and Borel–Cantelli | proved | `measure_small_pvalue_le` with `δ = ε/2`, `evidence_rate_converse_proof`. The uniform draws at different horizons may have any joint law, independent of the history | `Rates` |
| (4) for the sequence (10) | proved | `ae_tendsto_evidenceRate` | `Power` |

## Section 8: longer horizon

| Step of `proof.md` | Status | Lean theorem | Module |
|---|---|---|---|
| `𝒫_n ⊆ 𝒩_{n,N} ⊆ 𝒩_n` | proved | `prefixMarginal_iidMass`, `prefixMarginal_tiltLaw`, `powerNull_subset_longNull`, `longNull_subset_monotoneNull` | `Nulls` |
| Power, validity and evidence rates follow by inclusion | proved | `sandwich`, for any null between `𝒫_n` and `𝒩_n`, and `longer_horizon_limits` | `Sandwich`, `Main` |
| Prefix probability of a word given the total count | **replaced** | `eq_of_downCount`, `prefixMarginal_eq` and `sum_downCount` write the prefix mass of an exchangeable law as a sum over the counts of the remaining moves | `ExchangeableBound` |
| Identity (16) and the maximizing `w` | **replaced** | `log_choose_sub_le` and `choose_le_mul`: `C(m,l) ≤ √(π/e) √((n + m)/m) B_{n,k/n}(x) C(n + m, k + l)` for `m ≥ 1`, `l ≤ m`. The Gibbs inequality `mul_log_add_le` takes the place of differentiation in `w` | `StirlingRatio`, `ExchangeableBound` |
| `c_j` is log-convex, decreases to one, and `c_0 = √(π/e)` | proved | `monotoneOn_incr`, `logC_succ`, `tendsto_logC`, `incr_nonpos`, `antitone_logC`, `le_logC`. The value of `c_0` is computed inside the proof of `log_choose_sub_le`. Here `logC j` is `log c_j - log √(2π)` | `StirlingRatio` |
| `ψ` is nonincreasing | proved | `antitoneOn_logPsi`, on the positive reals | `StirlingRatio` |
| The two-sided bound on `c_j c_{r-j}/E_r` | **replaced** | `le_logC` and `antitone_logC` for the lower bound, `logC_add_le` (`c_l c_r ≤ c_0 c_{l+r}`) for the upper bound, joined with the factorials by `log_factorial_add_logC` and `log_choose_eq` | `StirlingRatio` |
| The exchangeable prefix bound | proved | `prefixMarginal_le_of_isExchangeable`, for `m ≥ 1` | `ExchangeableBound` |
| The ratio is at most `2` for `k ≥ nd` | proved | `ratio_le_two`, for every `m ≥ 0` | `HorizonLimit` |
| Coupling: it suffices to treat the parameter `k/n` | **replaced** | `antitoneOn_lowerTail`, from the derivative `hasDerivAt_lowerTail` | `BinomialMedian` |
| Median property for `k ≤ n - k`, through the ratios `R_j` | **replaced** | `half_le_lowerTail_of_le`: for `p = k/n`, the sum of the distribution functions at parameters `p + y` and `p - y` is nonincreasing in `y ∈ [0,p]`. At `y = p` it is at least one, so at `y = 0` it gives `F(k) ≥ 1/2` | `BinomialMedian` |
| Median property for `k ≥ n - k`, by reflection and termwise comparison | proved | `half_le_lowerTail_of_ge`, stated after reflection | `BinomialMedian` |
| `F_n(k) ≥ 1/2` for `k ≥ nd` | proved | `half_le_lowerTail` | `BinomialMedian` |
| Upper bound on `Λ(n,m)` | proved | `likelihoodPrice_le`, for `m ≥ 1` | `HorizonLimit` |
| Truncation at horizon `N` gives a lower bound for the likelihood supremum | proved | `le_supLikelihood_longNull` | `HorizonSharp` |
| `F_N(k) ≤ b_{N,k}(d)/(1 - r)` for `k < N d`, where `r < 1` | proved | `lowerTail_mul_le`, in the form `F_N(i)(1 - r) ≤ b_{N,i}(d)` for `i ≤ k < N` | `HorizonSharp` |
| `nD(u‖w) → 0` and `(1 - w)^m → e^{-1/2}` | **replaced** | `choose_mul_fit_le` bounds both factors together by one explicit exponential, whose exponent is evaluated in `tendsto_likelihoodPrice` | `HorizonSharp`, `HorizonLimit` |
| Stirling for `b_{N,k}(w)` | proved | `binMass_fit` | `HorizonSharp` |
| The sharp limit for `m → ∞`, `m = o(n)` | proved | `le_likelihoodPrice`, `le_scaled_likelihoodPrice`, `tendsto_likelihoodPrice`. Lean takes `k = ⌊n/(2m)⌋` | `HorizonSharp`, `HorizonLimit` |

## The compared theorems

The 22 compared theorems are proved in `Main`. Each combines the theorems in the tables above. The
section "Relation to prior work" of `proof.md` contains no step of the proof.
