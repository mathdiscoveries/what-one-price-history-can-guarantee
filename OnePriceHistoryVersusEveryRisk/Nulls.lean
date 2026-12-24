/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The nulls, their inclusions and the market

Laws in the risk-averse null are positive probability laws. The null at a longer horizon lies between
the power-utility null and the risk-averse null. The power-utility tilts of an up-and-down market with
zero interest are the product laws whose down probability is positive and at most the risk-neutral one.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {d : ℝ} {n : ℕ}

/-- The normalizing sum of a positive tilt is positive. -/
lemma tiltSum_pos (h0 : 0 < d) (h1 : d < 1) {g : ℕ → ℝ} (hg : ∀ k, 0 < g k) :
    0 < ∑ y : Fin n → Bool, iidMass d y * g (downCount y) :=
  Finset.sum_pos (fun y _ => mul_pos (iidMass_pos h0 h1 y) (hg _)) Finset.univ_nonempty

lemma isWordLaw_of_mem_monotoneNull (h0 : 0 < d) (h1 : d < 1) {P : (Fin n → Bool) → ℝ}
    (hP : P ∈ monotoneNull d n) : IsWordLaw P := by
  obtain ⟨g, hg, -, h⟩ := hP
  have hZ := tiltSum_pos (n := n) h0 h1 hg
  refine ⟨fun x => ?_, ?_⟩
  · rw [h x]
    exact div_nonneg (mul_nonneg (iidMass_nonneg h0.le h1.le x) (hg _).le) hZ.le
  · simp_rw [h, tiltLaw, ← Finset.sum_div]
    exact div_self hZ.ne'

lemma monotoneNull_pos (h0 : 0 < d) (h1 : d < 1) {P : (Fin n → Bool) → ℝ}
    (hP : P ∈ monotoneNull d n) (x : Fin n → Bool) : 0 < P x := by
  obtain ⟨g, hg, -, h⟩ := hP
  rw [h x]
  exact div_pos (mul_pos (iidMass_pos h0 h1 x) (hg _)) (tiltSum_pos h0 h1 hg)

/-- A probability law proportional to a tilt is that tilt. -/
lemma eq_tiltLaw_of_proportional {P : (Fin n → Bool) → ℝ} {g : ℕ → ℝ} {C : ℝ}
    (hs : ∑ x, P x = 1) (h : ∀ x, P x = C * (iidMass d x * g (downCount x))) (x : Fin n → Bool) :
    P x = tiltLaw d g x := by
  have h2 : C * ∑ y : Fin n → Bool, iidMass d y * g (downCount y) = 1 := by
    rw [Finset.mul_sum, ← hs]
    exact Finset.sum_congr rfl fun y _ => (h y).symm
  have hZ : (∑ y : Fin n → Bool, iidMass d y * g (downCount y)) ≠ 0 := by
    intro h3; rw [h3, mul_zero] at h2; exact zero_ne_one h2
  rw [tiltLaw, eq_div_iff hZ, h x]
  linear_combination (iidMass d x * g (downCount x)) * h2

/-- A geometric tilt of `B_{n,d}` is the product law with down odds multiplied by the ratio. -/
lemma iidMass_eq_tiltLaw_pow (h0 : 0 < d) (h1 : d < 1) {u r : ℝ} (hu1 : u < 1)
    (hr : r = u * (1 - d) / (d * (1 - u))) (x : Fin n → Bool) :
    iidMass u x = tiltLaw d (fun k => r ^ k) x := by
  have hd : (1 - d) ≠ 0 := by linarith
  have hu : (1 - u) ≠ 0 := by linarith
  refine eq_tiltLaw_of_proportional (C := ((1 - u) / (1 - d)) ^ n) (sum_iidMass u n) (fun y => ?_) x
  have hk := downCount_le y
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
  have hj' : n - downCount y = j := by omega
  simp only [iidMass]
  rw [hj']
  rw [show ((1 - u) / (1 - d)) ^ n = ((1 - u) / (1 - d)) ^ (downCount y + j) from congrArg _ hj]
  rw [hr, pow_add, div_pow, div_pow, div_pow, mul_pow, mul_pow]
  field_simp

lemma iidMass_mem_monotoneNull (_h0 : 0 < d) (_h1 : d < 1) :
    (iidMass d : (Fin n → Bool) → ℝ) ∈ monotoneNull d n := by
  refine ⟨fun _ => 1, fun _ => one_pos, antitone_const, fun x => ?_⟩
  simp [tiltLaw, sum_iidMass]

lemma powerNull_subset_monotoneNull (h0 : 0 < d) (h1 : d < 1) : powerNull d n ⊆ monotoneNull d n := by
  rintro P ⟨u, hu0, hud, h⟩
  have hu1 : u < 1 := by linarith
  have hr0 : 0 < u * (1 - d) / (d * (1 - u)) :=
    div_pos (mul_pos hu0 (by linarith)) (mul_pos h0 (by linarith))
  have hr1 : u * (1 - d) / (d * (1 - u)) ≤ 1 := by
    rw [div_le_one (mul_pos h0 (by linarith))]; nlinarith
  exact ⟨fun k => _ ^ k, fun k => pow_pos hr0 k, pow_right_anti₀ hr0.le hr1,
    fun x => (h x).trans (iidMass_eq_tiltLaw_pow h0 h1 hu1 rfl x)⟩

/-! ### Longer horizons -/

/-- Summing over the words of length `n + m` by their first `n` and last `m` letters. -/
lemma sum_words_append {m : ℕ} (f : (Fin (n + m) → Bool) → ℝ) :
    ∑ y, f y = ∑ x : Fin n → Bool, ∑ z : Fin m → Bool, f (Fin.append x z) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv n m) _ _ fun _ => rfl).symm

lemma downCount_append {m : ℕ} (x : Fin n → Bool) (z : Fin m → Bool) :
    downCount (Fin.append x z) = downCount x + downCount z := by
  simp only [downCount, Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp

lemma iidMass_append {m : ℕ} (u : ℝ) (x : Fin n → Bool) (z : Fin m → Bool) :
    iidMass u (Fin.append x z) = iidMass u x * iidMass u z := by
  simp [iidMass_eq_prod, Fin.prod_univ_add]

/-- The prefix marginal sums over the last `m` letters. -/
lemma prefixMarginal_eq_sum {m : ℕ} (Q : (Fin (n + m) → Bool) → ℝ) (x : Fin n → Bool) :
    prefixMarginal m Q x = ∑ z : Fin m → Bool, Q (Fin.append x z) := by
  rw [prefixMarginal, sum_words_append]
  simp only [Fin.append_left]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    refine Finset.sum_eq_zero fun z _ => ite_eq_right ?_
    exact fun h => hy h
  · simp

/-- Product laws extend by the same product. -/
lemma prefixMarginal_iidMass (u : ℝ) (m : ℕ) (x : Fin n → Bool) :
    prefixMarginal m (iidMass u) x = iidMass u x := by
  rw [prefixMarginal_eq_sum]
  simp_rw [iidMass_append, ← Finset.mul_sum, sum_iidMass, mul_one]

lemma powerNull_subset_longNull (h0 : 0 < d) (h1 : d < 1) (m : ℕ) :
    powerNull d n ⊆ longNull d n m := by
  rintro P ⟨u, hu0, hud, h⟩
  exact ⟨iidMass u, powerNull_subset_monotoneNull h0 h1 ⟨u, hu0, hud, fun _ => rfl⟩,
    fun x => (h x).trans (prefixMarginal_iidMass u m x).symm⟩

/-- The tilt `g` at horizon `n + m` induces on the first `n` moves the tilt
`k ↦ E g(k + Y)` with `Y` binomial with parameters `m` and `d`. -/
lemma prefixMarginal_tiltLaw (g : ℕ → ℝ) (m : ℕ) (x : Fin n → Bool) :
    prefixMarginal m (tiltLaw d g) x =
      tiltLaw d (fun k => ∑ z : Fin m → Bool, iidMass d z * g (k + downCount z)) x := by
  have h : ∀ y : Fin n → Bool, ∑ z : Fin m → Bool,
      iidMass d (Fin.append y z) * g (downCount (Fin.append y z)) =
      iidMass d y * ∑ z : Fin m → Bool, iidMass d z * g (downCount y + downCount z) := by
    intro y
    simp_rw [iidMass_append, downCount_append, mul_assoc, ← Finset.mul_sum]
  rw [prefixMarginal_eq_sum]
  simp only [tiltLaw]
  rw [← Finset.sum_div, sum_words_append, h x]
  simp_rw [h]

lemma longNull_subset_monotoneNull (h0 : 0 < d) (h1 : d < 1) (m : ℕ) :
    longNull d n m ⊆ monotoneNull d n := by
  rintro P ⟨Q, ⟨g, hg, hga, hQ⟩, h⟩
  refine ⟨fun k => ∑ z : Fin m → Bool, iidMass d z * g (k + downCount z), fun k => ?_, ?_,
    fun x => ?_⟩
  · exact Finset.sum_pos (fun z _ => mul_pos (iidMass_pos h0 h1 z) (hg _)) Finset.univ_nonempty
  · intro i j hij
    exact Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (hga (by omega)) (iidMass_nonneg h0.le h1.le z)
  · rw [h x, ← prefixMarginal_tiltLaw, show Q = tiltLaw d g from funext hQ]

/-! ### Likelihood suprema -/

lemma le_supLikelihood (h0 : 0 < d) (h1 : d < 1) {N : Set ((Fin n → Bool) → ℝ)}
    (hN : N ⊆ monotoneNull d n) {P : (Fin n → Bool) → ℝ} (hP : P ∈ N) (x : Fin n → Bool) :
    P x ≤ supLikelihood N x := by
  refine le_csSup ⟨1, ?_⟩ ⟨P, hP, rfl⟩
  rintro r ⟨R, hR, rfl⟩
  have h := isWordLaw_of_mem_monotoneNull h0 h1 (hN hR)
  rw [← h.2]
  exact Finset.single_le_sum (fun y _ => h.1 y) (Finset.mem_univ x)

lemma supLikelihood_le {N : Set ((Fin n → Bool) → ℝ)} (hN : N.Nonempty) {x : Fin n → Bool} {b : ℝ}
    (h : ∀ P ∈ N, P x ≤ b) : supLikelihood N x ≤ b := by
  obtain ⟨P, hP⟩ := hN
  refine csSup_le ⟨_, P, hP, rfl⟩ ?_
  rintro r ⟨R, hR, rfl⟩
  exact h R hR

lemma supLikelihood_monotoneNull_pos (h0 : 0 < d) (h1 : d < 1) (x : Fin n → Bool) :
    0 < supLikelihood (monotoneNull d n) x :=
  (iidMass_pos h0 h1 x).trans_le
    (le_supLikelihood h0 h1 subset_rfl (iidMass_mem_monotoneNull h0 h1) x)

/-! ### The market -/

/-- For `0 < r ≤ 1`, the geometric tilt with ratio `r` is the product law with down probability
`d r / (1 - d + d r)`, which lies in `(0,d]`. -/
lemma tiltLaw_pow_mem_powerNull (h0 : 0 < d) (h1 : d < 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (tiltLaw d (fun k => r ^ k) : (Fin n → Bool) → ℝ) ∈ powerNull d n := by
  have hp : 0 < 1 - d + d * r := by nlinarith
  have hu : 1 - d * r / (1 - d + d * r) = (1 - d) / (1 - d + d * r) := by field_simp; ring
  have hu1 : d * r / (1 - d + d * r) < 1 := by rw [div_lt_one hp]; linarith
  refine ⟨d * r / (1 - d + d * r), by positivity, ?_, fun x =>
    (iidMass_eq_tiltLaw_pow h0 h1 hu1 ?_ x).symm⟩
  · rw [div_le_iff₀ hp]; nlinarith [mul_nonneg h0.le (sub_nonneg.2 hr1), mul_pos h0 (sub_pos.2 h1)]
  · have : (1 - d) ≠ 0 := by linarith
    rw [hu]; field_simp

theorem market_model_proof :
    (∀ a b : ℝ, 1 < a → 0 < b → b < 1 →
      0 < (a - 1) / (a - b) ∧ (a - 1) / (a - b) < 1 ∧
      (a - 1) / (a - b) * b + (1 - (a - 1) / (a - b)) * a = 1 ∧
      ∀ n : ℕ, powerNull ((a - 1) / (a - b)) n =
          {P | ∃ γ : ℝ, 0 ≤ γ ∧
            ∀ x, P x = tiltLaw ((a - 1) / (a - b)) (fun k => (b / a) ^ (γ * k)) x} ∧
        powerNull ((a - 1) / (a - b)) n ⊆ monotoneNull ((a - 1) / (a - b)) n) ∧
    ∀ d : ℝ, 0 < d → d < 1 → ∃ a b : ℝ, 1 < a ∧ 0 < b ∧ b < 1 ∧ d = (a - 1) / (a - b) := by
  refine ⟨fun a b ha hb0 hb1 => ?_, fun d h0 h1 => ?_⟩
  · have hab : 0 < a - b := by linarith
    have h0 : 0 < (a - 1) / (a - b) := div_pos (by linarith) hab
    have h1 : (a - 1) / (a - b) < 1 := by rw [div_lt_one hab]; linarith
    refine ⟨h0, h1, by field_simp; ring, fun n => ⟨?_, powerNull_subset_monotoneNull h0 h1⟩⟩
    have hba0 : 0 < b / a := by positivity
    have hba1 : b / a < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hpow : ∀ γ : ℝ, (fun k : ℕ => (b / a) ^ (γ * k)) = fun k : ℕ => ((b / a) ^ γ) ^ k := by
      intro γ; funext k; rw [Real.rpow_mul hba0.le, Real.rpow_natCast]
    generalize (a - 1) / (a - b) = d at h0 h1 ⊢
    ext P
    constructor
    · rintro ⟨u, hu0, hud, h⟩
      have hu1 : u < 1 := by linarith
      set r := u * (1 - d) / (d * (1 - u)) with hr
      have hr0 : 0 < r := div_pos (mul_pos hu0 (by linarith)) (mul_pos h0 (by linarith))
      have hr1 : r ≤ 1 := by rw [hr, div_le_one (mul_pos h0 (by linarith))]; nlinarith
      refine ⟨Real.logb (b / a) r, Real.logb_nonneg_of_base_lt_one hba0 hba1 hr0 hr1, fun x => ?_⟩
      rw [hpow, Real.rpow_logb hba0 hba1.ne hr0, h x]
      exact iidMass_eq_tiltLaw_pow h0 h1 hu1 hr x
    · rintro ⟨γ, hγ, h⟩
      rw [hpow] at h
      rw [show P = tiltLaw d fun k => ((b / a) ^ γ) ^ k from funext h]
      exact tiltLaw_pow_mem_powerNull h0 h1 (Real.rpow_pos_of_pos hba0 γ)
        (Real.rpow_le_one hba0.le hba1.le hγ)
  · refine ⟨1 + d, d, by linarith, h0, h1, ?_⟩
    ring_nf

end

end OnePriceHistoryVersusEveryRisk
