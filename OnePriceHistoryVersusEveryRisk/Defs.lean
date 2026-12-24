/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Definitions

The objects in the statements of `Challenge.lean`: words of up and down moves, the risk-averse and
power-utility nulls, stationary ergodic sources, tests and p-values, the limiting value and its
explicit formulas, finite windows, and likelihood ratios.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

/-! ## Words, down counts and the two nulls

A price history of `n` moves is a word `x : Fin n → Bool`, where `true` is a down move and `false`
an up move. A law on such words is given by its mass function `(Fin n → Bool) → ℝ`. Logarithms are
natural. -/

/-- The down count `K(x)`: the number of positions with a down move. -/
def downCount {n : ℕ} (x : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => x i = true).card

/-- The product mass `B_{n,u}(x) = u ^ K(x) * (1 - u) ^ (n - K(x))`, with `0 ^ 0 = 1`. -/
def iidMass (u : ℝ) {n : ℕ} (x : Fin n → Bool) : ℝ :=
  u ^ downCount x * (1 - u) ^ (n - downCount x)

/-- The count tilt `B_{n,d}(x) g(K(x)) / Z_g`, where `Z_g` is the sum of `B_{n,d}(y) g(K(y))` over
all words `y`. -/
def tiltLaw (d : ℝ) (g : ℕ → ℝ) {n : ℕ} (x : Fin n → Bool) : ℝ :=
  iidMass d x * g (downCount x) / ∑ y : Fin n → Bool, iidMass d y * g (downCount y)

/-- The risk-averse null `𝒩_n`: tilts of `B_{n,d}` by a positive nonincreasing function of the down
count. Only the values `g 0, …, g n` matter, and every positive nonincreasing choice of them extends
to all of `ℕ`. -/
def monotoneNull (d : ℝ) (n : ℕ) : Set ((Fin n → Bool) → ℝ) :=
  {P | ∃ g : ℕ → ℝ, (∀ k, 0 < g k) ∧ Antitone g ∧ ∀ x, P x = tiltLaw d g x}

/-- The power-utility null `𝒫_n`: the product laws `B_{n,u}` with `0 < u ≤ d`. -/
def powerNull (d : ℝ) (n : ℕ) : Set ((Fin n → Bool) → ℝ) :=
  {P | ∃ u : ℝ, 0 < u ∧ u ≤ d ∧ ∀ x, P x = iidMass u x}

/-- The law of the first `n` moves when the first `n + m` moves have law `Q`. -/
def prefixMarginal {n : ℕ} (m : ℕ) (Q : (Fin (n + m) → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ y : Fin (n + m) → Bool, if (fun i : Fin n => y (Fin.castAdd m i)) = x then Q y else 0

/-- The longer-horizon null `𝒩_{n,N}` with `N = n + m`: restrictions to the first `n` moves of laws
in the risk-averse null at horizon `n + m`. -/
def longNull (d : ℝ) (n m : ℕ) : Set ((Fin n → Bool) → ℝ) :=
  {P | ∃ Q ∈ monotoneNull d (n + m), ∀ x, P x = prefixMarginal m Q x}

/-! ## Stationary ergodic sources -/

/-- The left shift on one-sided infinite histories. -/
def shift (w : ℕ → Bool) : ℕ → Bool := fun i => w (i + 1)

/-- The first `n` moves of an infinite history. -/
def firstMoves (n : ℕ) (w : ℕ → Bool) : Fin n → Bool := fun i => w i

/-- The prefix law `A_n`: the mass that the first `n` moves give to each word. -/
def prefixLaw (μ : Measure (ℕ → Bool)) (n : ℕ) (x : Fin n → Bool) : ℝ :=
  μ.real {w | firstMoves n w = x}

/-- Shannon entropy, in nats, of a mass function on words, with `0 log 0 = 0`. -/
def wordEntropy {n : ℕ} (P : (Fin n → Bool) → ℝ) : ℝ := ∑ x, Real.negMulLog (P x)

/-- The class `𝒜(q,H)`: shift-stationary ergodic probability laws on infinite histories whose down
frequency is `q` and whose block entropies divided by the length converge to `H`. In Mathlib,
`Ergodic shift μ` includes invariance of `μ` under the shift. -/
def sources (q H : ℝ) : Set (Measure (ℕ → Bool)) :=
  {μ | IsProbabilityMeasure μ ∧ Ergodic shift μ ∧ μ.real {w | w 0 = true} = q ∧
    Tendsto (fun n : ℕ => wordEntropy (prefixLaw μ n) / n) atTop (𝓝 H)}

/-- Mixing: `μ(E ∩ T^{-j} F) → μ(E) μ(F)` for the shift `T` and all events `E, F`. -/
def IsMixing (μ : Measure (ℕ → Bool)) : Prop :=
  ∀ E F : Set (ℕ → Bool), MeasurableSet E → MeasurableSet F →
    Tendsto (fun j : ℕ => μ.real (E ∩ shift^[j] ⁻¹' F)) atTop (𝓝 (μ.real E * μ.real F))

/-- The Markov property of order at most `k` for a shift-stationary law, without division: given the
first `k + m` moves, the next move depends only on the last `k` of them. By stationarity the last `k`
of the first `k + m` moves have the law of the first `k` moves, and the last `k + 1` of the first
`k + m + 1` moves have the law of the first `k + 1` moves. -/
def IsMarkovOfOrder (k : ℕ) (μ : Measure (ℕ → Bool)) : Prop :=
  ∀ (m : ℕ) (w : ℕ → Bool),
    prefixLaw μ (k + m + 1) (firstMoves (k + m + 1) w) *
        prefixLaw μ k (firstMoves k (shift^[m] w)) =
      prefixLaw μ (k + m) (firstMoves (k + m) w) *
        prefixLaw μ (k + 1) (firstMoves (k + 1) (shift^[m] w))

/-- The restricted alternatives at horizon `n`: the mixing Markov sources of order at most `n` in
`𝒜(q,H)` for which every word of length `n + 1` has positive probability. For such a source this
positivity says that every length-`n` context occurs and has positive probabilities of both next
moves. -/
def markovSources (q H : ℝ) (n : ℕ) : Set (Measure (ℕ → Bool)) :=
  {μ | μ ∈ sources q H ∧ IsMixing μ ∧ IsMarkovOfOrder n μ ∧
    ∀ x : Fin (n + 1) → Bool, 0 < prefixLaw μ (n + 1) x}

/-! ## Tests and guaranteed power -/

/-- A test of level `a` for the null `N`, given by its rejection probability `φ x` on each word.
`det = true` means deterministic, so `φ` is `0` or `1`. `det = false` allows an independent uniform
draw `v` on `[0,1]`. A randomized event has conditional rejection probabilities `φ x ∈ [0,1]`, and
every such `φ` comes from the event `v ≤ φ x`. -/
def IsTest (det : Bool) {n : ℕ} (N : Set ((Fin n → Bool) → ℝ)) (a : ℝ)
    (φ : (Fin n → Bool) → ℝ) : Prop :=
  (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (det = true → ∀ x, φ x = 0 ∨ φ x = 1) ∧
    ∀ P ∈ N, ∑ x, P x * φ x ≤ a

/-- The infimum over the sources in `𝓑` of the rejection probability of `φ`. -/
def worstPower (𝓑 : Set (Measure (ℕ → Bool))) {n : ℕ} (φ : (Fin n → Bool) → ℝ) : ℝ :=
  sInf {r | ∃ μ ∈ 𝓑, r = ∑ x, prefixLaw μ n x * φ x}

/-- The best guaranteed rejection probability `V_{n,s}`: the supremum over the tests of the given
type and level of their worst rejection probability over `𝓑`. -/
def bestPower (det : Bool) {n : ℕ} (N : Set ((Fin n → Bool) → ℝ))
    (𝓑 : Set (Measure (ℕ → Bool))) (a : ℝ) : ℝ :=
  sSup {b | ∃ φ, IsTest det N a φ ∧ b = worstPower 𝓑 φ}

/-! ## The limiting value -/

/-- The Bernoulli divergence `D(u‖d)`, for `0 ≤ u ≤ 1` and `0 < d < 1`, with `0 log 0 = 0`. -/
def klBin (u d : ℝ) : ℝ := u * Real.log (u / d) + (1 - u) * Real.log ((1 - u) / (1 - d))

/-- The cutoff `z`: the largest `u ∈ [d,1]` with `D(u‖d) ≤ c`, where `c ∈ [0,∞]`. -/
def cutoff (d : ℝ) (c : ℝ≥0∞) : ℝ :=
  sSup {u | d ≤ u ∧ u ≤ 1 ∧ ENNReal.ofReal (klBin u d) ≤ c}

/-- The cost `f_s(u)`: `1` above `z`, `0` at `u = 0` for deterministic tests, and `α` otherwise. -/
def cost (det : Bool) (α z u : ℝ) : ℝ :=
  if z < u then 1 else if det = true ∧ u = 0 then 0 else α

/-- The set `ℱ(q,H)`: probability measures on `[0,1]` with mean `q` and `∫ h dν ≥ H`, where `h` is
the binary entropy. -/
def Feasible (q H : ℝ) (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ν (Set.Icc 0 1)ᶜ = 0 ∧ ∫ u, u ∂ν = q ∧
    H ≤ ∫ u, Real.binEntropy u ∂ν

/-- The infimum of `∫ f_s dν` over `ν ∈ ℱ(q,H)`. -/
def mixValue (det : Bool) (α z q H : ℝ) : ℝ :=
  sInf {r | ∃ ν, Feasible q H ν ∧ r = ∫ u, cost det α z u ∂ν}

/-- `ν` attains the minimum of `∫ f_s dν` over `ℱ(q,H)`. -/
def IsMinimizer (det : Bool) (α z q H : ℝ) (ν : Measure ℝ) : Prop :=
  Feasible q H ν ∧ ∫ u, cost det α z u ∂ν = mixValue det α z q H

/-- The measure with mass `wᵢ` at `xᵢ` for `i = 0, 1, 2`, for nonnegative weights. -/
def pointMix (w₀ w₁ w₂ x₀ x₁ x₂ : ℝ) : Measure ℝ :=
  ENNReal.ofReal w₀ • Measure.dirac x₀ + ENNReal.ofReal w₁ • Measure.dirac x₁ +
    ENNReal.ofReal w₂ • Measure.dirac x₂

/-- The level sequences of the main theorem: `0 < α_n < 1` for `n ≥ 1`, `α_n → α ∈ [0,1)` and
`-n⁻¹ log α_n → c ∈ [0,∞]`. -/
def Levels (a : ℕ → ℝ) (α : ℝ) (c : ℝ≥0∞) : Prop :=
  (∀ n, 1 ≤ n → 0 < a n ∧ a n < 1) ∧ 0 ≤ α ∧ α < 1 ∧ Tendsto a atTop (𝓝 α) ∧
    Tendsto (fun n : ℕ => ENNReal.ofReal (-Real.log (a n) / n)) atTop (𝓝 c)

/-- The critical case for independent moves: `H = h(q)`, `q > d` and `c = D(q‖d)`. -/
def Critical (d q H : ℝ) (c : ℝ≥0∞) : Prop :=
  H = Real.binEntropy q ∧ d < q ∧ c = ENNReal.ofReal (klBin q d)

/-- The normal probability of the critical case, for level `a` at horizon `n`:
`Φ((n D(q‖d) + log a) / (√(n q (1 - q)) log(q (1 - d) / (d (1 - q)))))`, where `Φ` is the standard
normal distribution function. -/
def criticalValue (d q : ℝ) (n : ℕ) (a : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
    ((n * klBin q d + Real.log a) /
      (√(n * q * (1 - q)) * Real.log (q * (1 - d) / (d * (1 - q)))))

open scoped Classical in
/-- The sequence `W_{n,s}(q,H)`: the normal probability in the critical case, and otherwise the
constant minimum over `ℱ(q,H)`. -/
def limitValue (det : Bool) (d q H α : ℝ) (c : ℝ≥0∞) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Critical d q H c then criticalValue d q n (a n) else mixValue det α (cutoff d c) q H

/-! ## P-values and evidence rates -/

/-- A deterministic p-value for the null `N`: a function of the word with values in `[0,1]` and
`P(p ≤ v) ≤ v` for every `v ∈ [0,1]` and `P ∈ N`. -/
def IsPValue {n : ℕ} (N : Set ((Fin n → Bool) → ℝ)) (p : (Fin n → Bool) → ℝ) : Prop :=
  (∀ x, 0 ≤ p x ∧ p x ≤ 1) ∧
    ∀ P ∈ N, ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∑ x, P x * (if p x ≤ v then 1 else 0) ≤ v

/-- The probability, over a uniform draw `t` on `[0,1]`, that `p x t ≤ a`. -/
def rejectProb {n : ℕ} (p : (Fin n → Bool) → ℝ → ℝ) (a : ℝ) (x : Fin n → Bool) : ℝ :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).real {t | p x t ≤ a}

/-- A p-value of either type for the null `N`. The value `p x t` may depend on the word `x` and on
an independent uniform draw `t` on `[0,1]`. A deterministic one (`det = true`) does not depend on
`t`. -/
def IsTypedPValue (det : Bool) {n : ℕ} (N : Set ((Fin n → Bool) → ℝ))
    (p : (Fin n → Bool) → ℝ → ℝ) : Prop :=
  (∀ x t, 0 ≤ p x t ∧ p x t ≤ 1) ∧ (∀ x, Measurable (p x)) ∧
    (det = true → ∀ x t t', p x t = p x t') ∧
    ∀ P ∈ N, ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∑ x, P x * rejectProb p v x ≤ v

/-- The evidence rate `-n⁻¹ log t` as an extended real, with `-log 0 = +∞`. -/
def evidenceRate (n : ℕ) (t : ℝ) : EReal := -ENNReal.log (ENNReal.ofReal t) / (n : EReal)

/-- `ℓ_d(q) = -q log t - (1 - q) log(1 - t)` with `t = min(q,d)`. A source in `𝒜(q,H)` has
`R(A) = ℓ_d(q) - H`. -/
def surprisal (d q : ℝ) : ℝ :=
  -q * Real.log (min q d) - (1 - q) * Real.log (1 - min q d)

/-! ## Explicit formulas -/

/-- The weights `w ∈ [(q - z)/(1 - z), 1]` with `(1 - w) h(z) + w h(z + (q - z)/w) ≥ H`. It is used
only for `z < q < 1`, when every such `w` is positive. -/
def weightSet (z q H : ℝ) : Set ℝ :=
  {w | (q - z) / (1 - z) ≤ w ∧ w ≤ 1 ∧
    H ≤ (1 - w) * Real.binEntropy z + w * Real.binEntropy (z + (q - z) / w)}

/-- The threshold function `τ(v) = (h(d) - d h'(v)) / (-log(1 - v))` for `0 < v < 1`, where
`h'(v) = log(1 - v) - log v`. -/
def tau (d v : ℝ) : ℝ :=
  (Real.binEntropy d - d * (Real.log (1 - v) - Real.log v)) / -Real.log (1 - v)

/-- `v` is the point `v_*` defined by `d` and `α`: it is `1` when `α ≤ d`, and a solution in `(d,1)`
of `τ(v) = α` when `α > d`. -/
def IsTopPoint (d α v : ℝ) : Prop :=
  (α ≤ d ∧ v = 1) ∨ (d < α ∧ d < v ∧ v < 1 ∧ tau d v = α)

/-- The closed triangle with vertices `P(0)`, `P(d)`, `P(v)`, where `P(u) = (u, h(u))`. -/
def entropyTriangle (d v : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {(0, Real.binEntropy 0), (d, Real.binEntropy d), (v, Real.binEntropy v)}

/-- The class `ℬ_r`: stationary ergodic sources with down frequency `q ∈ (0,1)` and entropy rate `H`
such that `ℓ_d(q) - H ≥ r`. -/
def rateClass (d r : ℝ) : Set (Measure (ℕ → Bool)) :=
  {μ | ∃ q H : ℝ, 0 < q ∧ q < 1 ∧ μ ∈ sources q H ∧ r ≤ surprisal d q - H}

/-- The number `p = inf {q ∈ (0,1) : ℓ_d(q) ≥ r}`. -/
def rateClassMean (d r : ℝ) : ℝ := sInf {q | 0 < q ∧ q < 1 ∧ r ≤ surprisal d q}

/-- The limits `G_s(p)` for the classes `ℬ_r`. For deterministic tests the value is `p` if `α ≥ z`,
and `α p / z` if `α < z` and `p ≤ z`. In all other cases it is `α + (1 - α) (p - z)₊ / (1 - z)`,
where the fraction is `0` at `z = 1`. -/
def rateValue (det : Bool) (α z p : ℝ) : ℝ :=
  if det = true ∧ z ≤ α then p
  else if det = true ∧ p ≤ z then α * p / z
  else α + (1 - α) * (max (p - z) 0 / (1 - z))

/-! ## Finite observations -/

/-- `P` is a probability mass function on words. -/
def IsWordLaw {n : ℕ} (P : (Fin n → Bool) → ℝ) : Prop := (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1

/-- Balance. Each word `x` of length `n + 1` is an edge of weight `P x` from its first `n` letters
`Fin.init x` to its last `n` letters `Fin.tail x`. At every vertex the outgoing and incoming weights
agree. -/
def IsBalanced {n : ℕ} (P : (Fin (n + 1) → Bool) → ℝ) : Prop :=
  ∀ u : Fin n → Bool,
    (∑ x : Fin (n + 1) → Bool, if (Fin.init x : Fin n → Bool) = u then P x else 0) =
      ∑ x : Fin (n + 1) → Bool, if (Fin.tail x : Fin n → Bool) = u then P x else 0

/-- Some word of positive mass is an edge from `u` to `v`. -/
def HasEdge {n : ℕ} (P : (Fin (n + 1) → Bool) → ℝ) (u v : Fin n → Bool) : Prop :=
  ∃ x : Fin (n + 1) → Bool, 0 < P x ∧ Fin.init x = u ∧ Fin.tail x = v

/-- Strong connectivity of the graph of positive-mass words: any vertex that is an endpoint of an
edge can be reached along directed edges from any other such vertex. -/
def IsStronglyConnected {n : ℕ} (P : (Fin (n + 1) → Bool) → ℝ) : Prop :=
  ∀ u v : Fin n → Bool, (∃ w, HasEdge P u w ∨ HasEdge P w u) →
    (∃ w, HasEdge P v w ∨ HasEdge P w v) → Relation.ReflTransGen (HasEdge P) u v

/-- The mass of the words whose first move is down. -/
def firstMean {n : ℕ} (P : (Fin (n + 1) → Bool) → ℝ) : ℝ :=
  ∑ x : Fin (n + 1) → Bool, if x 0 = true then P x else 0

/-- `J(P)`: the conditional entropy of the last letter given the earlier ones, written as the
entropy of `P` minus the entropy of its law on the first `n` letters. -/
def nextEntropy {n : ℕ} (P : (Fin (n + 1) → Bool) → ℝ) : ℝ :=
  wordEntropy P - wordEntropy fun u : Fin n → Bool =>
    ∑ x : Fin (n + 1) → Bool, if (Fin.init x : Fin n → Bool) = u then P x else 0

/-- Invariance under all permutations of the coordinates. -/
def IsExchangeable {n : ℕ} (P : (Fin n → Bool) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool), P (x ∘ σ) = P x

/-- The observed down fraction `U_n = K / n` of the first `n` moves. -/
def downFraction (n : ℕ) (w : ℕ → Bool) : ℝ := (downCount (firstMoves n w) : ℝ) / n

/-! ## Likelihood comparison -/

/-- The supremum over the laws `P ∈ N` of the likelihood `P x`. -/
def supLikelihood {n : ℕ} (N : Set ((Fin n → Bool) → ℝ)) (x : Fin n → Bool) : ℝ :=
  sSup {r | ∃ P ∈ N, r = P x}

/-- The maximum over words of the ratio of the likelihood supremum over `N` to the likelihood
supremum over the power-utility null. -/
def likelihoodPrice (d : ℝ) {n : ℕ} (N : Set ((Fin n → Bool) → ℝ)) : ℝ :=
  ⨆ x : Fin n → Bool, supLikelihood N x / supLikelihood (powerNull d n) x

/-- The function `√(2π u (1 - u)) (1 - u (1 - d) / ((1 - u) d))` whose maximum over `(0,d)` is
`κ(d)`. -/
def kappaFun (d u : ℝ) : ℝ :=
  √(2 * Real.pi * u * (1 - u)) * (1 - u * (1 - d) / ((1 - u) * d))

/-- The constant `κ(d)`: the supremum of `kappaFun d` over `(0,d)`. -/
def kappa (d : ℝ) : ℝ := sSup (kappaFun d '' Set.Ioo 0 d)

end

end OnePriceHistoryVersusEveryRisk
