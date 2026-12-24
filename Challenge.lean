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
# Worst-case power from one price history: statements

Fix `0 < d < 1`. For stationary ergodic binary sources with fixed down frequency `0 < q < 1` and entropy
rate `0 ≤ H ≤ h(q)`, where `h` is binary entropy, and for level sequences as in `Levels`, these theorems
determine the best worst-case probability of rejecting all risk-averse explanations of one price
history up to an error that tends to zero. This probability itself need not converge in the critical
case. The theorems also give a test that attains it up to such an error, explicit formulas, the possible
finite windows, and the likelihood cost of the null. The file imports only Mathlib. Its proofs are
placeholders.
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

/-! ## The main theorem -/

/-- **Sharp worst-case power from one price history.** Fix `0 < d < 1`.

1. Let `0 < q < 1`, `0 ≤ H ≤ h(q)` and let the levels have limit `α ∈ [0,1)` and exponent
   `c ∈ [0,∞]`. Outside the critical case, the best guaranteed rejection probability over `𝒜(q,H)`
   converges, for each type of test and for each of the two nulls, to the minimum of `∫ f_s dν` over
   `ℱ(q,H)`. That minimum is the cost of a mixture of at most three down frequencies: `0`, some
   `u₁ ∈ (0,z]` and, when its weight is not zero, some `u₂ ∈ (z,1]`.
2. For every `α ∈ (d,1)` all three can be necessary for deterministic tests: for some `q` and `H`,
   every minimizer gives positive mass to `{0}`, to `(0,d]` and to `(d,1]`. A positive limiting level
   has cutoff `z = d`.
3. One sequence of deterministic p-values, valid for the risk-averse null at every horizon and chosen
   before `q`, `H` and the levels, has worst-case power whose difference from the best guaranteed
   power of deterministic tests tends to zero. This includes the critical case. -/
theorem worst_case_power (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    (∀ (det : Bool) (q H α : ℝ) (c : ℝ≥0∞) (a : ℕ → ℝ), 0 < q → q < 1 → 0 ≤ H →
      H ≤ Real.binEntropy q → Levels a α c → ¬ Critical d q H c →
      Tendsto (fun n => bestPower det (monotoneNull d n) (sources q H) (a n)) atTop
        (𝓝 (mixValue det α (cutoff d c) q H)) ∧
      Tendsto (fun n => bestPower det (powerNull d n) (sources q H) (a n)) atTop
        (𝓝 (mixValue det α (cutoff d c) q H)) ∧
      ∃ w₀ w₁ w₂ u₁ u₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        0 < u₁ ∧ u₁ ≤ cutoff d c ∧ 0 ≤ u₂ ∧ u₂ ≤ 1 ∧ (w₂ = 0 ∨ cutoff d c < u₂) ∧
        w₁ * u₁ + w₂ * u₂ = q ∧
        H ≤ w₁ * Real.binEntropy u₁ + w₂ * Real.binEntropy u₂ ∧
        mixValue det α (cutoff d c) q H =
          w₀ * cost det α (cutoff d c) 0 + w₁ * cost det α (cutoff d c) u₁ +
            w₂ * cost det α (cutoff d c) u₂) ∧
    (∀ α : ℝ, d < α → α < 1 → ∃ q H : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ H ∧ H ≤ Real.binEntropy q ∧
      ∀ ν, Feasible q H ν → ∫ u, cost true α d u ∂ν = mixValue true α d q H →
        0 < ν {0} ∧ 0 < ν (Set.Ioc 0 d) ∧ 0 < ν (Set.Ioc d 1)) ∧
    (∃ p : ∀ n : ℕ, (Fin n → Bool) → ℝ, (∀ n, IsPValue (monotoneNull d n) (p n)) ∧
      ∀ (q H α : ℝ) (c : ℝ≥0∞) (a : ℕ → ℝ), 0 < q → q < 1 → 0 ≤ H →
        H ≤ Real.binEntropy q → Levels a α c →
        Tendsto (fun n => worstPower (sources q H) (fun x => if p n x ≤ a n then 1 else 0) -
          bestPower true (monotoneNull d n) (sources q H) (a n)) atTop (𝓝 0)) := by
  sorry

/-- **The limiting value in all cases, and for restricted alternatives.** For every type of test, all
`0 < q < 1`, `0 ≤ H ≤ h(q)` and every level sequence, the best guaranteed power over `𝒜(q,H)` minus
`W_{n,s}(q,H)` tends to zero, for the risk-averse null and for the power-utility null. The critical
case is included, with the normal probability as `W_{n,s}`. If `H > 0`, the same holds when the
alternatives at horizon `n` are only the mixing Markov sources of order at most `n` with positive
transitions. -/
theorem best_power_limit (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (det : Bool) (q H α : ℝ) (c : ℝ≥0∞)
    (a : ℕ → ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H) (hH1 : H ≤ Real.binEntropy q)
    (ha : Levels a α c) :
    Tendsto (fun n => bestPower det (monotoneNull d n) (sources q H) (a n) -
        limitValue det d q H α c a n) atTop (𝓝 0) ∧
      Tendsto (fun n => bestPower det (powerNull d n) (sources q H) (a n) -
        limitValue det d q H α c a n) atTop (𝓝 0) ∧
      (0 < H →
        Tendsto (fun n => bestPower det (monotoneNull d n) (markovSources q H n) (a n) -
          limitValue det d q H α c a n) atTop (𝓝 0) ∧
        Tendsto (fun n => bestPower det (powerNull d n) (markovSources q H n) (a n) -
          limitValue det d q H α c a n) atTop (𝓝 0)) := by
  sorry

/-- **At most three frequencies.** For `0 ≤ α < 1`, `0 < z ≤ 1`, `0 < q < 1` and `0 ≤ H ≤ h(q)`, the
minimum of `∫ f_s dν` over `ℱ(q,H)` is attained by a measure with masses `w₀` at `0`, `w₁` at some
`u₁ ∈ (0,z]` and `w₂` at some `u₂`, where `u₂ ∈ (z,1]` unless `w₂ = 0`. -/
theorem three_frequencies_suffice (det : Bool) (α z q H : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hz0 : 0 < z) (hz1 : z ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H)
    (hH1 : H ≤ Real.binEntropy q) :
    ∃ w₀ w₁ w₂ u₁ u₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
      0 < u₁ ∧ u₁ ≤ z ∧ 0 ≤ u₂ ∧ u₂ ≤ 1 ∧ (w₂ = 0 ∨ z < u₂) ∧
      IsMinimizer det α z q H (pointMix w₀ w₁ w₂ 0 u₁ u₂) := by
  sorry

/-- **The critical case for independent moves.** Let `0 < d < q < 1`.

1. The sources in `𝒜(q,h(q))` are exactly the probability laws under which every prefix has the
   product law `B_{n,q}`.
2. If the levels have limit `α` and exponent `c = D(q‖d)`, then for each type of test and each of the
   two nulls, the best guaranteed power over `𝒜(q,h(q))` minus
   `Φ((n D(q‖d) + log α_n) / (√(n q (1 - q)) log(q (1 - d) / (d (1 - q)))))` tends to zero.
3. This guaranteed power can oscillate: some level sequence with exponent `D(q‖d)` and limit `0`
   gives it no limit, for either type of test and either null. -/
theorem critical_case (d q : ℝ) (hd0 : 0 < d) (hdq : d < q) (hq1 : q < 1) :
    (∀ μ : Measure (ℕ → Bool), μ ∈ sources q (Real.binEntropy q) ↔
      IsProbabilityMeasure μ ∧ ∀ (n : ℕ) (x : Fin n → Bool), prefixLaw μ n x = iidMass q x) ∧
    (∀ (det : Bool) (α : ℝ) (a : ℕ → ℝ), Levels a α (ENNReal.ofReal (klBin q d)) →
      Tendsto (fun n => bestPower det (monotoneNull d n) (sources q (Real.binEntropy q)) (a n) -
        criticalValue d q n (a n)) atTop (𝓝 0) ∧
      Tendsto (fun n => bestPower det (powerNull d n) (sources q (Real.binEntropy q)) (a n) -
        criticalValue d q n (a n)) atTop (𝓝 0)) ∧
    (∃ a : ℕ → ℝ, Levels a 0 (ENNReal.ofReal (klBin q d)) ∧ ∀ det : Bool,
      (¬ ∃ l : ℝ, Tendsto (fun n => bestPower det (monotoneNull d n)
        (sources q (Real.binEntropy q)) (a n)) atTop (𝓝 l)) ∧
      ¬ ∃ l : ℝ, Tendsto (fun n => bestPower det (powerNull d n)
        (sources q (Real.binEntropy q)) (a n)) atTop (𝓝 l)) := by
  sorry

/-- **Simultaneous attainment and fixed-source rates.** Fix `0 < d < 1` and a type of test. One
sequence of p-values of that type is valid for the risk-averse null at every horizon and has all of
the following properties. It is chosen before `q`, `H`, the levels, the source and `r`.

1. For all `0 < q < 1`, `0 ≤ H ≤ h(q)` and every level sequence, its worst rejection probability over
   `𝒜(q,H)` at level `α_n` minus `W_{n,s}(q,H)` tends to zero. If `H > 0`, this also holds over the
   mixing Markov sources of order at most `n` with positive transitions.
2. For every source in `𝒜(q,H)` with `0 < q < 1`, almost surely over the history and one uniform draw
   used at all horizons, `-n⁻¹ log p_n` tends to `ℓ_d(q) - H`.
3. For every `r ≥ 0` for which `ℬ_r` is nonempty and every level sequence, its worst rejection
   probability over `ℬ_r` at level `α_n` tends to `G_s(p)`, where
   `p = inf {q ∈ (0,1) : ℓ_d(q) ≥ r}`. -/
theorem simultaneous_attainment (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (det : Bool) :
    ∃ p : ∀ n : ℕ, (Fin n → Bool) → ℝ → ℝ, (∀ n, IsTypedPValue det (monotoneNull d n) (p n)) ∧
      (∀ (q H α : ℝ) (c : ℝ≥0∞) (a : ℕ → ℝ), 0 < q → q < 1 → 0 ≤ H →
        H ≤ Real.binEntropy q → Levels a α c →
        Tendsto (fun n => worstPower (sources q H) (rejectProb (p n) (a n)) -
          limitValue det d q H α c a n) atTop (𝓝 0) ∧
        (0 < H → Tendsto (fun n => worstPower (markovSources q H n) (rejectProb (p n) (a n)) -
          limitValue det d q H α c a n) atTop (𝓝 0))) ∧
      (∀ (q H : ℝ) (μ : Measure (ℕ → Bool)), 0 < q → q < 1 → μ ∈ sources q H →
        ∀ᵐ s ∂(μ.prod (volume.restrict (Set.Icc (0 : ℝ) 1))),
          Tendsto (fun n => evidenceRate n (p n (firstMoves n s.1) s.2)) atTop
            (𝓝 ((surprisal d q - H : ℝ) : EReal))) ∧
      (∀ (r α : ℝ) (c : ℝ≥0∞) (a : ℕ → ℝ), 0 ≤ r → (rateClass d r).Nonempty → Levels a α c →
        Tendsto (fun n => worstPower (rateClass d r) (rejectProb (p n) (a n))) atTop
          (𝓝 (rateValue det α (cutoff d c) (rateClassMean d r)))) := by
  sorry

/-- **No valid sequence has a larger evidence rate.** Let `μ` be a source in `𝒜(q,H)` with
`0 < q < 1`, and let `v_n` be p-values of either type, valid for the power-utility null at every
horizon. The uniform draws `t_n` are independent of the history and may have any joint law `ρ` with
uniform marginals, for example one draw used at all horizons. Then almost surely
`limsup -n⁻¹ log v_n ≤ ℓ_d(q) - H`. -/
theorem evidence_rate_converse (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (q H : ℝ) (hq0 : 0 < q)
    (hq1 : q < 1) (μ : Measure (ℕ → Bool)) (hμ : μ ∈ sources q H)
    (v : ∀ n : ℕ, (Fin n → Bool) → ℝ → ℝ) (hv : ∀ n, IsTypedPValue false (powerNull d n) (v n))
    (ρ : Measure (ℕ → ℝ)) (hρ : IsProbabilityMeasure ρ)
    (hρu : ∀ n, ρ.map (fun t => t n) = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    ∀ᵐ s ∂(μ.prod ρ), limsup (fun n => evidenceRate n (v n (firstMoves n s.1) (s.2 n))) atTop ≤
      ((surprisal d q - H : ℝ) : EReal) := by
  sorry

/-- **When the evidence rate is zero.** For a source in `𝒜(q,H)` with `0 < q < 1`, the rate
`ℓ_d(q) - H` is nonnegative. It is zero exactly when `q ≤ d` and every prefix has the product law
`B_{n,q}`. -/
theorem evidence_rate_eq_zero_iff (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (q H : ℝ) (hq0 : 0 < q)
    (hq1 : q < 1) (μ : Measure (ℕ → Bool)) (hμ : μ ∈ sources q H) :
    0 ≤ surprisal d q - H ∧
      (surprisal d q - H = 0 ↔
        q ≤ d ∧ ∀ (n : ℕ) (x : Fin n → Bool), prefixLaw μ n x = iidMass q x) := by
  sorry

/-! ## Explicit consequences -/

/-- **Randomized tests at a positive limiting level.** Let `0 < d < 1` and `0 < α < 1`. Every level
sequence with limit `α` has cutoff `d`. For `0 < q < 1` and `0 ≤ H ≤ h(q)` the randomized value is
`α` if `q ≤ d`. If `q > d` it is `α + (1 - α) w`, where `w` is the smallest number in
`[(q - d)/(1 - d), 1]` with `(1 - w) h(d) + w h(d + (q - d)/w) ≥ H`. -/
theorem positive_level_randomized (d α : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (hα0 : 0 < α)
    (hα1 : α < 1) :
    (∀ (a : ℕ → ℝ) (c : ℝ≥0∞), Levels a α c → cutoff d c = d) ∧
      ∀ q H : ℝ, 0 < q → q < 1 → 0 ≤ H → H ≤ Real.binEntropy q →
        (q ≤ d → mixValue false α d q H = α) ∧
        (d < q → ∃ w, IsLeast (weightSet d q H) w ∧
          mixValue false α d q H = α + (1 - α) * w) := by
  sorry

/-- **The threshold function.** For `0 < d < 1` and `d ≤ v < 1`,
`τ(v) = d + (h(d) + d log v) / (-log(1 - v))`. On `[d,1)` the function `τ` is continuous and strictly
decreasing, with `τ(d) = 1` and limit `d` at `1`. For every `α ∈ (d,1)` the equation `τ(v) = α` has
exactly one solution in `(d,1)`. -/
theorem threshold_function (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    (∀ v, d ≤ v → v < 1 →
      tau d v = d + (Real.binEntropy d + d * Real.log v) / -Real.log (1 - v)) ∧
    ContinuousOn (tau d) (Set.Ico d 1) ∧ StrictAntiOn (tau d) (Set.Ico d 1) ∧ tau d d = 1 ∧
    Tendsto (tau d) (𝓝[<] 1) (𝓝 d) ∧
    ∀ α, d < α → α < 1 → ∃! v, d < v ∧ v < 1 ∧ tau d v = α := by
  sorry

/-- **A minimizing mixture for deterministic tests at a positive limiting level.** Let `0 < d < 1`,
`0 < α < 1`, `0 < q < 1`, `0 ≤ H ≤ h(q)` and let `v_*` be the point `vs` of `IsTopPoint d α`. Write
`P(u) = (u, h(u))`, `Q = (q,H)` and let `T` be the closed triangle with vertices `P(0)`, `P(d)`,
`P(v_*)`.

1. If `α > d` and `H ≤ q h(v_*)/v_*`, there is exactly one `v ∈ [max(q,v_*), 1]` with
   `q h(v)/v = H`, and the masses `1 - q/v` at `0` and `q/v` at `v` give a minimizer.
2. If `Q ∈ T` and `α > d`, there is exactly one choice of nonnegative weights with sum one that
   expresses `Q` through the three vertices, and these weights at `0`, `d`, `v_*` give a minimizer.
   If `Q ∈ T` and `α ≤ d`, a minimizer has mean `q` and is supported on `{0,d}` when `q ≤ d`, and on
   `{d,1}` when `q > d`.
3. If neither case applies and `q < d`, there is exactly one `u ∈ [q,d)` with `q h(u)/u = H`, and the
   masses `1 - q/u` at `0` and `q/u` at `u` give a minimizer.
4. If neither case applies and `q > d`, there is exactly one `v ∈ [q,v_*)` with
   `h(d) + (q - d)(h(v) - h(d))/(v - d) = H`, and the masses `(v - q)/(v - d)` at `d` and
   `(q - d)/(v - d)` at `v` give a minimizer.

If neither of the first two cases applies, then `q ≠ d`, so the four cases exhaust the domain. -/
theorem deterministic_rule (d α q H vs : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (hα0 : 0 < α)
    (hα1 : α < 1) (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H) (hH1 : H ≤ Real.binEntropy q)
    (hvs : IsTopPoint d α vs) :
    (d < α → H ≤ q * Real.binEntropy vs / vs →
      (∃! v, max q vs ≤ v ∧ v ≤ 1 ∧ q * Real.binEntropy v / v = H) ∧
        ∀ v, max q vs ≤ v → v ≤ 1 → q * Real.binEntropy v / v = H →
          IsMinimizer true α d q H (pointMix (1 - q / v) (q / v) 0 0 v 0)) ∧
    ((q, H) ∈ entropyTriangle d vs →
      (d < α → ∃! w : ℝ × ℝ × ℝ, 0 ≤ w.1 ∧ 0 ≤ w.2.1 ∧ 0 ≤ w.2.2 ∧ w.1 + w.2.1 + w.2.2 = 1 ∧
        w.2.1 * d + w.2.2 * vs = q ∧
        w.2.1 * Real.binEntropy d + w.2.2 * Real.binEntropy vs = H) ∧
      (d < α → ∀ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
        w₁ * d + w₂ * vs = q → w₁ * Real.binEntropy d + w₂ * Real.binEntropy vs = H →
        IsMinimizer true α d q H (pointMix w₀ w₁ w₂ 0 d vs)) ∧
      (α ≤ d → q ≤ d → IsMinimizer true α d q H (pointMix (1 - q / d) (q / d) 0 0 d 0)) ∧
      (α ≤ d → d < q →
        IsMinimizer true α d q H
          (pointMix ((1 - q) / (1 - d)) ((q - d) / (1 - d)) 0 d 1 0))) ∧
    (¬ (d < α ∧ H ≤ q * Real.binEntropy vs / vs) → (q, H) ∉ entropyTriangle d vs →
      q ≠ d ∧
      (q < d → (∃! u, q ≤ u ∧ u < d ∧ q * Real.binEntropy u / u = H) ∧
        ∀ u, q ≤ u → u < d → q * Real.binEntropy u / u = H →
          IsMinimizer true α d q H (pointMix (1 - q / u) (q / u) 0 0 u 0)) ∧
      (d < q →
        (∃! v, q ≤ v ∧ v < vs ∧ Real.binEntropy d +
          (q - d) * ((Real.binEntropy v - Real.binEntropy d) / (v - d)) = H) ∧
        ∀ v, q ≤ v → v < vs → Real.binEntropy d +
            (q - d) * ((Real.binEntropy v - Real.binEntropy d) / (v - d)) = H →
          IsMinimizer true α d q H
            (pointMix ((v - q) / (v - d)) ((q - d) / (v - d)) 0 d v 0))) := by
  sorry

/-- **Three frequencies are necessary.** Let `0 < d < α < 1` and let `v_* ∈ (d,1)` solve
`τ(v_*) = α`. The open triangle with vertices `P(0)`, `P(d)`, `P(v_*)` is not empty. Each of its
points `(q,H)` has `0 < q < 1` and `0 ≤ H ≤ h(q)`, and for it exactly one probability measure in
`ℱ(q,H)` minimizes the deterministic cost. That measure has positive mass at each of `0`, `d` and
`v_*`, and no other mass. -/
theorem three_frequencies_necessary (d α vs : ℝ) (hd0 : 0 < d) (hdα : d < α) (hα1 : α < 1)
    (hvs : IsTopPoint d α vs) :
    (interior (entropyTriangle d vs)).Nonempty ∧
      ∀ q H : ℝ, (q, H) ∈ interior (entropyTriangle d vs) →
        0 < q ∧ q < 1 ∧ 0 ≤ H ∧ H ≤ Real.binEntropy q ∧
        ∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          ∀ ν : Measure ℝ, IsMinimizer true α d q H ν ↔ ν = pointMix w₀ w₁ w₂ 0 d vs := by
  sorry

/-- **Vanishing levels.** Let `0 < z ≤ 1`, `0 < q < 1` and `0 ≤ H ≤ h(q)`. With `α = 0`, for both
types of test, the minimum over `ℱ(q,H)` is `0` if `q ≤ z`. If `q > z` it is the smallest number `w`
in `[(q - z)/(1 - z), 1]` with `(1 - w) h(z) + w h(z + (q - z)/w) ≥ H`. -/
theorem vanishing_level (det : Bool) (z q H : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hH0 : 0 ≤ H) (hH1 : H ≤ Real.binEntropy q) :
    (q ≤ z → mixValue det 0 z q H = 0) ∧
      (z < q → IsLeast (weightSet z q H) (mixValue det 0 z q H)) := by
  sorry

/-- **Classes defined by an evidence rate.** Let `r ≥ 0` with `ℬ_r` nonempty and let
`p = inf {q ∈ (0,1) : ℓ_d(q) ≥ r}`. For every level sequence, each type of test and each of the two
nulls, the best guaranteed power over `ℬ_r` tends to `G_s(p)`. -/
theorem rate_class_power (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (det : Bool) (r α : ℝ) (c : ℝ≥0∞)
    (a : ℕ → ℝ) (hr : 0 ≤ r) (hne : (rateClass d r).Nonempty) (ha : Levels a α c) :
    Tendsto (fun n => bestPower det (monotoneNull d n) (rateClass d r) (a n)) atTop
        (𝓝 (rateValue det α (cutoff d c) (rateClassMean d r))) ∧
      Tendsto (fun n => bestPower det (powerNull d n) (rateClass d r) (a n)) atTop
        (𝓝 (rateValue det α (cutoff d c) (rateClassMean d r))) := by
  sorry

/-- **An example.** For `d = 1/4`, `q = 1/2` and levels `1/(n + 1)`, the best guaranteed power tends,
for each type of test and each of the two nulls, to `1/3` at entropy rate `0` and to `1/2` at entropy
rate `h(1/4)`. -/
theorem quarter_half_example (det : Bool) :
    (Tendsto (fun n : ℕ => bestPower det (monotoneNull (1 / 4) n) (sources (1 / 2) 0)
        (1 / ((n : ℝ) + 1))) atTop (𝓝 (1 / 3)) ∧
      Tendsto (fun n : ℕ => bestPower det (powerNull (1 / 4) n) (sources (1 / 2) 0)
        (1 / ((n : ℝ) + 1))) atTop (𝓝 (1 / 3))) ∧
    Tendsto (fun n : ℕ => bestPower det (monotoneNull (1 / 4) n)
        (sources (1 / 2) (Real.binEntropy (1 / 4))) (1 / ((n : ℝ) + 1))) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun n : ℕ => bestPower det (powerNull (1 / 4) n)
        (sources (1 / 2) (Real.binEntropy (1 / 4))) (1 / ((n : ℝ) + 1))) atTop (𝓝 (1 / 2)) := by
  sorry

/-! ## Finite observations and possible frequency limits -/

/-- **The exact set of finite windows.** Let `0 < q < 1`, `0 ≤ H ≤ h(q)`, and consider words of length
`n + 1`.

1. The prefix laws of the sources in `𝒜(q,H)` are exactly the probability laws `P` on these words
   that are balanced, have a strongly connected graph, give the first move mean `q`, and satisfy
   `J(P) ≥ H`.
2. The closure of this set of laws drops only the connectivity condition. On a finite set,
   coordinatewise convergence is convergence in total variation.
3. If `H > 0`, every law in 1 is the prefix law of a source in `𝒜(q,H)` that is Markov of some finite
   order.
4. If `H > 0`, every strictly positive exchangeable probability law `P` on these words with first mean
   `q` and `J(P) ≥ H` is the prefix law of a mixing Markov source in `𝒜(q,H)` of order at most
   `n + 1` with positive transitions. -/
theorem finite_windows (n : ℕ) (q H : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H)
    (hH1 : H ≤ Real.binEntropy q) :
    {P : (Fin (n + 1) → Bool) → ℝ | ∃ μ ∈ sources q H, P = prefixLaw μ (n + 1)} =
        {P | IsWordLaw P ∧ IsBalanced P ∧ IsStronglyConnected P ∧ firstMean P = q ∧
          H ≤ nextEntropy P} ∧
      closure {P : (Fin (n + 1) → Bool) → ℝ | ∃ μ ∈ sources q H, P = prefixLaw μ (n + 1)} =
        {P | IsWordLaw P ∧ IsBalanced P ∧ firstMean P = q ∧ H ≤ nextEntropy P} ∧
      (0 < H → ∀ P : (Fin (n + 1) → Bool) → ℝ, IsWordLaw P → IsBalanced P →
        IsStronglyConnected P → firstMean P = q → H ≤ nextEntropy P →
        ∃ μ ∈ sources q H, prefixLaw μ (n + 1) = P ∧ ∃ k, IsMarkovOfOrder k μ) ∧
      (0 < H → ∀ P : (Fin (n + 1) → Bool) → ℝ, IsWordLaw P → (∀ x, 0 < P x) →
        IsExchangeable P → firstMean P = q → H ≤ nextEntropy P →
        ∃ μ ∈ markovSources q H (n + 1), prefixLaw μ (n + 1) = P) := by
  sorry

/-- **The possible limits of the observed down fraction.** Let `0 < q < 1` and `0 ≤ H ≤ h(q)`. The
sources may change with the horizon.

1. If sources `A j ∈ 𝒜(q,H)` are observed at strictly increasing horizons `k j` and the laws of
   `U_{k j}` converge weakly to a probability measure `ν`, then `ν ∈ ℱ(q,H)`.
2. Every `ν ∈ ℱ(q,H)` is the weak limit of the laws of `U_n`, along all `n`, for some sources
   `A n ∈ 𝒜(q,H)`. If `H > 0`, these can be chosen mixing and Markov of order at most `n` with
   positive transitions for every `n ≥ 1`. -/
theorem frequency_limits (q H : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H)
    (hH1 : H ≤ Real.binEntropy q) :
    (∀ (A : ℕ → Measure (ℕ → Bool)) (k : ℕ → ℕ) (ν : Measure ℝ), StrictMono k →
      (∀ j, A j ∈ sources q H) → IsProbabilityMeasure ν →
      (∀ f : ℝ →ᵇ ℝ, Tendsto (fun j => ∫ w, f (downFraction (k j) w) ∂(A j)) atTop
        (𝓝 (∫ u, f u ∂ν))) → Feasible q H ν) ∧
    ∀ ν, Feasible q H ν → ∃ A : ℕ → Measure (ℕ → Bool), (∀ n, A n ∈ sources q H) ∧
      (0 < H → ∀ n, 1 ≤ n → A n ∈ markovSources q H n) ∧
      ∀ f : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ w, f (downFraction n w) ∂(A n)) atTop
        (𝓝 (∫ u, f u ∂ν)) := by
  sorry

/-- **A source can hide its rate at any one horizon.** Let `0 < d < 1`, `0 < q < 1` and
`0 ≤ H ≤ h(q)`. At every horizon `n` some source in `𝒜(q,H)` has exactly the product prefix law
`B_{n,q}`. If moreover `q ≤ d` and `H < h(q)`, then the rate `ℓ_d(q) - H` is positive, and yet at
every horizon and every level `a ∈ (0,1)` the best guaranteed power over `𝒜(q,H)` is at most `a`, for
each type of test and each of the two nulls. -/
theorem hidden_rate (d q H : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hH0 : 0 ≤ H) (hH1 : H ≤ Real.binEntropy q) :
    (∀ n : ℕ, ∃ μ ∈ sources q H, ∀ x : Fin n → Bool, prefixLaw μ n x = iidMass q x) ∧
      (q ≤ d → H < Real.binEntropy q → 0 < surprisal d q - H ∧
        ∀ (n : ℕ) (det : Bool) (a : ℝ), 0 < a → a < 1 →
          bestPower det (monotoneNull d n) (sources q H) a ≤ a ∧
            bestPower det (powerNull d n) (sources q H) a ≤ a) := by
  sorry

/-! ## Likelihood comparison and the longer horizon -/

/-- **The likelihood cost of the risk-averse null.** For `0 < d < 1` the function
`√(2π u (1 - u)) (1 - u (1 - d) / ((1 - u) d))` attains its maximum `κ(d) > 0` over `0 < u < d`. The
maximum over words of length `n` of the ratio of the likelihood suprema over the risk-averse and the
power-utility null, divided by `√n`, tends to `κ(d)`. Its logarithm minus `(log n)/2` tends to
`log κ(d)`. -/
theorem likelihood_cost (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    (∃ u ∈ Set.Ioo 0 d, kappaFun d u = kappa d ∧ ∀ u' ∈ Set.Ioo 0 d, kappaFun d u' ≤ kappaFun d u) ∧
      0 < kappa d ∧
      Tendsto (fun n : ℕ => likelihoodPrice d (monotoneNull d n) / √n) atTop (𝓝 (kappa d)) ∧
      Tendsto (fun n : ℕ => Real.log (likelihoodPrice d (monotoneNull d n)) - Real.log n / 2) atTop
        (𝓝 (Real.log (kappa d))) := by
  sorry

/-- **A longer efficiency horizon leaves the limits unchanged.** Let `0 < d < 1` and let the null at
horizon `n` be the restriction to the first `n` moves of the risk-averse null at horizon `n + m n`,
for any choice of `m n ≥ 0`.

1. This null contains the power-utility null and is contained in the risk-averse null. So every
   p-value valid for the risk-averse null is valid for it.
2. The best guaranteed power over `𝒜(q,H)` minus `W_{n,s}(q,H)` tends to zero. The same holds over the
   restricted Markov alternatives if `H > 0`.
3. The best guaranteed power over a nonempty class `ℬ_r` with `r ≥ 0` has the same limit `G_s(p)`.
4. For p-values valid for this null, almost surely the limit superior of `-n⁻¹ log v_n` is at most
   `ℓ_d(q) - H`, where the uniform draws are as in `evidence_rate_converse`. -/
theorem longer_horizon_limits (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (m : ℕ → ℕ) :
    (∀ n, powerNull d n ⊆ longNull d n (m n) ∧ longNull d n (m n) ⊆ monotoneNull d n) ∧
    (∀ (det : Bool) (n : ℕ) (p : (Fin n → Bool) → ℝ → ℝ),
      IsTypedPValue det (monotoneNull d n) p → IsTypedPValue det (longNull d n (m n)) p) ∧
    (∀ (det : Bool) (q H α : ℝ) (c : ℝ≥0∞) (a : ℕ → ℝ), 0 < q → q < 1 → 0 ≤ H →
      H ≤ Real.binEntropy q → Levels a α c →
      Tendsto (fun n => bestPower det (longNull d n (m n)) (sources q H) (a n) -
        limitValue det d q H α c a n) atTop (𝓝 0) ∧
      (0 < H → Tendsto (fun n => bestPower det (longNull d n (m n)) (markovSources q H n) (a n) -
        limitValue det d q H α c a n) atTop (𝓝 0))) ∧
    (∀ (det : Bool) (r α : ℝ) (c : ℝ≥0∞) (a : ℕ → ℝ), 0 ≤ r → (rateClass d r).Nonempty →
      Levels a α c → Tendsto (fun n => bestPower det (longNull d n (m n)) (rateClass d r) (a n))
        atTop (𝓝 (rateValue det α (cutoff d c) (rateClassMean d r)))) ∧
    ∀ (q H : ℝ) (μ : Measure (ℕ → Bool)) (v : ∀ n : ℕ, (Fin n → Bool) → ℝ → ℝ)
      (ρ : Measure (ℕ → ℝ)), 0 < q → q < 1 → μ ∈ sources q H →
      (∀ n, IsTypedPValue false (longNull d n (m n)) (v n)) → IsProbabilityMeasure ρ →
      (∀ n, ρ.map (fun t => t n) = volume.restrict (Set.Icc (0 : ℝ) 1)) →
      ∀ᵐ s ∂(μ.prod ρ), limsup (fun n => evidenceRate n (v n (firstMoves n s.1) (s.2 n))) atTop ≤
        ((surprisal d q - H : ℝ) : EReal) := by
  sorry

/-- **An exchangeable prefix bound.** Let `m ≥ 1` and let `P` be an exchangeable probability law on
words of length `n + m`. The probability under `P` that the first `n` moves form the word `x` is at
most `√(π/e) √((n + m)/m) B_{n,K(x)/n}(x)`. -/
theorem exchangeable_prefix_bound (n m : ℕ) (hm : 1 ≤ m) (P : (Fin (n + m) → Bool) → ℝ)
    (hP : IsWordLaw P) (hex : IsExchangeable P) (x : Fin n → Bool) :
    prefixMarginal m P x ≤ √(Real.pi / Real.exp 1) * √(((n : ℝ) + m) / m) *
      iidMass ((downCount x : ℝ) / n) x := by
  sorry

/-- **The likelihood price of a longer horizon.** Let `0 < d < 1` and let the null be the restriction
to the first `n` moves of the risk-averse null at horizon `n + m`.

1. For every word with down count at least `n d`, the ratio of its likelihood supremum over this null
   to that over the power-utility null is at most `2`.
2. If `m ≥ 1`, the maximum `Λ(n,m)` of this ratio over all words is at most
   `max(2, √(π (n + m)/(e m)))`.
3. Along any `n_j ≥ 1` and `m_j → ∞` with `m_j / n_j → 0`, `Λ(n_j, m_j) / √(n_j / m_j)` tends to
   `√(π/e)`. -/
theorem longer_horizon_likelihood (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    (∀ (n m : ℕ) (x : Fin n → Bool), (n : ℝ) * d ≤ downCount x →
      supLikelihood (longNull d n m) x / supLikelihood (powerNull d n) x ≤ 2) ∧
    (∀ n m : ℕ, 1 ≤ m → likelihoodPrice d (longNull d n m) ≤
      max 2 √(Real.pi * ((n : ℝ) + m) / (Real.exp 1 * m))) ∧
    ∀ n m : ℕ → ℕ, (∀ j, 1 ≤ n j) → Tendsto m atTop atTop →
      Tendsto (fun j => (m j : ℝ) / n j) atTop (𝓝 0) →
      Tendsto (fun j => likelihoodPrice d (longNull d (n j) (m j)) / √((n j : ℝ) / m j)) atTop
        (𝓝 √(Real.pi / Real.exp 1)) := by
  sorry

/-! ## The market behind the two nulls -/

/-- **The up-and-down market.** For an up factor `a > 1` and a down factor `0 < b < 1` with zero
interest, `d = (a - 1)/(a - b)` lies in `(0,1)` and is the risk-neutral down probability. The
power-utility tilts `g(k) = (b/a) ^ (γ k)` with `γ ≥ 0` give exactly the product laws `B_{n,u}` with
`0 < u ≤ d`, and all of these belong to the risk-averse null. Every `d ∈ (0,1)` comes from such a
market. -/
theorem market_model :
    (∀ a b : ℝ, 1 < a → 0 < b → b < 1 →
      0 < (a - 1) / (a - b) ∧ (a - 1) / (a - b) < 1 ∧
      (a - 1) / (a - b) * b + (1 - (a - 1) / (a - b)) * a = 1 ∧
      ∀ n : ℕ, powerNull ((a - 1) / (a - b)) n =
          {P | ∃ γ : ℝ, 0 ≤ γ ∧
            ∀ x, P x = tiltLaw ((a - 1) / (a - b)) (fun k => (b / a) ^ (γ * k)) x} ∧
        powerNull ((a - 1) / (a - b)) n ⊆ monotoneNull ((a - 1) / (a - b)) n) ∧
    ∀ d : ℝ, 0 < d → d < 1 → ∃ a b : ℝ, 1 < a ∧ 0 < b ∧ b < 1 ∧ d = (a - 1) / (a - b) := by
  sorry

end

end OnePriceHistoryVersusEveryRisk
