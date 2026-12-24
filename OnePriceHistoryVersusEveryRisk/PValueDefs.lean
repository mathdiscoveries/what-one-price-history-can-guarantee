/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Basic

/-!
# The p-values: definitions

The binomial tail, the likelihood p-value for a word law `Q`, the marker score with its conditional
p-value, and their combination.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

/-- The binomial tail `T_n(x) = P(Bin(n,d) ≥ K(x))`. -/
def tailP (d : ℝ) {n : ℕ} (x : Fin n → Bool) : ℝ :=
  ∑ y : Fin n → Bool, if downCount x ≤ downCount y then iidMass d y else 0

/-- The weight `w_n = 1 / (n + 3)`. -/
def wgt (n : ℕ) : ℝ := 1 / ((n : ℝ) + 3)

/-- The marker length `m = min(n, 4 + ⌊√log(n + 1)⌋)`. -/
def markerLen (n : ℕ) : ℕ := min n (4 + ⌊√(Real.log ((n : ℝ) + 1))⌋₊)

/-- The number `L = ⌊√m⌋` of positive grid values `1/L, 2/L, …, 1` of the score, for `n ≥ 1`.
The score is `0` for a word without marker. -/
def gridSize (n : ℕ) : ℕ := Nat.sqrt (markerLen n)

/-- The marker, a down move followed by `m - 1` up moves, starts at position `j` (counted from `0`). -/
def MarkerAt {n : ℕ} (x : Fin n → Bool) (j : ℕ) : Prop :=
  j + markerLen n ≤ n ∧ ∀ i : Fin n, j ≤ i → (i : ℕ) < j + markerLen n → x i = decide ((i : ℕ) = j)

open scoped Classical in
/-- The score `Y(x)`: `(1 + j mod L) / L` if the first marker starts at `j`, and `0` without marker. -/
def markerScore {n : ℕ} (x : Fin n → Bool) : ℝ :=
  if h : ∃ j, MarkerAt x j then (1 + (Nat.find h % gridSize n : ℕ) : ℝ) / gridSize n else 0

open scoped Classical in
/-- The conditional p-value of the score: among the words with the down count of `x`, the proportion
whose score is at most the score of `x`. -/
def markerP {n : ℕ} (x : Fin n → Bool) : ℝ :=
  ((Finset.univ.filter fun y : Fin n → Bool =>
      downCount y = downCount x ∧ markerScore y ≤ markerScore x).card : ℝ) /
    (Finset.univ.filter fun y : Fin n → Bool => downCount y = downCount x).card

/-- The third p-value: the marker p-value, or the uniform draw clipped to `[0,1]`. -/
def scoreP (det : Bool) {n : ℕ} (x : Fin n → Bool) (t : ℝ) : ℝ :=
  if det = true then markerP x else max 0 (min 1 t)

/-- The likelihood p-value `min(1, M_n / Q)` for a positive word law `Q`. -/
def codeP (d : ℝ) {n : ℕ} (Q : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  min 1 (supLikelihood (monotoneNull d n) x / Q x)

/-- The combined p-value `min{1, T/w, B/w, S/(1 - 2w)}`. -/
def comboP (det : Bool) (d : ℝ) {n : ℕ} (Q : (Fin n → Bool) → ℝ) (x : Fin n → Bool) (t : ℝ) : ℝ :=
  min 1 (min (tailP d x / wgt n) (min (codeP d Q x / wgt n) (scoreP det x t / (1 - 2 * wgt n))))

end

end OnePriceHistoryVersusEveryRisk
