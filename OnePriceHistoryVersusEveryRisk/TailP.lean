/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.PValueDefs

/-!
# The binomial tail p-value

Upper tails of the down count under a nonincreasing tilt are at most the binomial ones, so the
binomial tail is a valid p-value. The file also proves the likelihood-ratio bound for the tail and
the identity at the fitted parameter from which `PValue` derives the Chernoff bound.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

namespace Marker

variable {d : ℝ} {n : ℕ}

lemma tailP_nonneg (h0 : 0 ≤ d) (h1 : d ≤ 1) (x : Fin n → Bool) : 0 ≤ tailP d x :=
  Finset.sum_nonneg fun y _ => by split_ifs; exacts [iidMass_nonneg h0 h1 y, le_rfl]

/-- For a nonincreasing positive tilt, the probability of an upper tail of the down count is at most
its probability under `B_{n,d}`. -/
lemma upperTail_tiltLaw_le (h0 : 0 < d) (h1 : d < 1) {g : ℕ → ℝ} (hg : ∀ k, 0 < g k)
    (ha : Antitone g) (x : Fin n → Bool) :
    ∑ y : Fin n → Bool, (if downCount x ≤ downCount y then tiltLaw d g y else 0) ≤ tailP d x := by
  set c := g (downCount x)
  have hB : ∀ y : Fin n → Bool, 0 ≤ iidMass d y := iidMass_nonneg h0.le h1.le
  set A := ∑ y : Fin n → Bool, if downCount x ≤ downCount y then iidMass d y * g (downCount y) else 0
  set A' := ∑ y : Fin n → Bool, if downCount x ≤ downCount y then 0 else iidMass d y * g (downCount y)
  set b := tailP d x with hb
  have hZ : ∑ y : Fin n → Bool, iidMass d y * g (downCount y) = A + A' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  have hZpos : 0 < ∑ y : Fin n → Bool, iidMass d y * g (downCount y) :=
    Finset.sum_pos (fun y _ => mul_pos (iidMass_pos h0 h1 y) (hg _)) ⟨x, Finset.mem_univ x⟩
  have hb0 : 0 ≤ b := tailP_nonneg h0.le h1.le x
  have hbc : ∑ y : Fin n → Bool, (if downCount x ≤ downCount y then 0 else iidMass d y) = 1 - b := by
    rw [← sum_iidMass d n, hb, tailP, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  have hb1 : 0 ≤ 1 - b := by
    rw [← hbc]
    exact Finset.sum_nonneg fun y _ => by split_ifs; exacts [le_rfl, hB y]
  have hA : A ≤ c * b := by
    rw [hb, tailP, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs with h
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (ha h) (hB y)
    · simp
  have hA' : c * (1 - b) ≤ A' := by
    rw [← hbc, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs with h
    · simp
    · rw [mul_comm c]; exact mul_le_mul_of_nonneg_left (ha (by omega)) (hB y)
  have hsum : ∑ y : Fin n → Bool, (if downCount x ≤ downCount y then tiltLaw d g y else 0) =
      A / (A + A') := by
    rw [Finset.sum_div, ]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · rw [tiltLaw, hZ]
    · simp
  rw [hsum, div_le_iff₀ (hZ ▸ hZpos)]
  nlinarith [mul_le_mul_of_nonneg_right hA hb1, mul_le_mul_of_nonneg_right hA' hb0]

/-- **Validity of the binomial tail** under every law of the risk-averse null. -/
lemma tailP_valid (h0 : 0 < d) (h1 : d < 1) {P : (Fin n → Bool) → ℝ} (hP : P ∈ monotoneNull d n)
    {s : ℝ} (hs : 0 ≤ s) : ∑ x, P x * (if tailP d x ≤ s then 1 else 0) ≤ s := by
  obtain ⟨g, hg, ha, hPg⟩ := hP
  by_cases hne : (Finset.univ.filter fun x : Fin n → Bool => tailP d x ≤ s).Nonempty
  · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image _ (fun x => downCount x) hne
    rw [Finset.mem_filter] at hx
    refine le_trans ?_ ((upperTail_tiltLaw_le h0 h1 hg ha x).trans hx.2)
    refine Finset.sum_le_sum fun y _ => ?_
    have hnn : 0 ≤ tiltLaw d g y :=
      div_nonneg (mul_nonneg (iidMass_nonneg h0.le h1.le y) (hg _).le)
        (Finset.sum_nonneg fun z _ => mul_nonneg (iidMass_nonneg h0.le h1.le z) (hg _).le)
    rw [hPg y]
    by_cases hy : tailP d y ≤ s
    · rw [ite_eq_left (hmin y (by simp [hy]))]; simp [hy]
    · simp only [hy, ite_false, mul_zero]; split_ifs; exacts [hnn, le_rfl]
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    rw [Finset.sum_eq_zero fun x _ => by rw [ite_eq_right (hne (Finset.mem_univ x)), mul_zero]]
    exact hs

/-- The binomial tail is at most the likelihood ratio of `B_{n,d}` to `B_{n,q}` for `d ≤ q ≤ 1`,
provided the word is all-down when `q = 1`. -/
lemma tailP_le_ratio_aux (h0 : 0 < d) {q : ℝ} (hq : d ≤ q) (h1 : q ≤ 1) (x : Fin n → Bool)
    (hx : q = 1 → downCount x = n) : tailP d x ≤ iidMass d x / iidMass q x := by
  have hq0 : 0 < q := h0.trans_le hq
  have hpos : 0 < iidMass q x := by
    rcases h1.eq_or_lt with h | h
    · simp [iidMass, h, hx h]
    · exact iidMass_pos hq0 h x
  have key : ∀ y : Fin n → Bool, downCount x ≤ downCount y →
      iidMass d y * iidMass q x ≤ iidMass d x * iidMass q y := by
    intro y hy
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hy
    have hyn := downCount_le y
    have hn : n - downCount x = (n - downCount y) + j := by omega
    unfold iidMass
    rw [hn, hj, pow_add, pow_add, pow_add]
    have h2 : d ^ j * (1 - q) ^ j ≤ q ^ j * (1 - d) ^ j := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg h0.le (by linarith)) (by nlinarith) _
    have h3 : 0 ≤ d ^ downCount x * q ^ downCount x * (1 - d) ^ (n - (downCount x + j)) *
        (1 - q) ^ (n - (downCount x + j)) := by
      have : 0 ≤ 1 - q := by linarith
      have : 0 ≤ 1 - d := by linarith
      positivity
    calc _ = d ^ downCount x * q ^ downCount x * (1 - d) ^ (n - (downCount x + j)) *
          (1 - q) ^ (n - (downCount x + j)) * (d ^ j * (1 - q) ^ j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 h3
      _ = _ := by ring
  calc tailP d x ≤ ∑ y : Fin n → Bool, iidMass d x / iidMass q x * iidMass q y := by
        refine Finset.sum_le_sum fun y _ => ?_
        split_ifs with h
        · rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; exact key y h
        · exact mul_nonneg (div_nonneg (iidMass_nonneg h0.le (hq.trans h1) x) hpos.le)
            (iidMass_nonneg hq0.le h1 y)
    _ = iidMass d x / iidMass q x := by rw [← Finset.mul_sum, sum_iidMass, mul_one]

/-- At the fitted parameter the likelihood ratio is `exp(-n D(k/n‖d))`. -/
lemma ratio_fitted_eq_exp (h0 : 0 < d) (h1 : d < 1) (hn : 1 ≤ n) (x : Fin n → Bool)
    (hk : 0 < downCount x) :
    iidMass d x / iidMass ((downCount x : ℝ) / n) x =
      Real.exp (-(n * klBin ((downCount x : ℝ) / n) d)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < downCount x := by exact_mod_cast hk
  have hkn := downCount_le x
  set u : ℝ := (downCount x : ℝ) / n with hu
  have hu0 : 0 < u := div_pos hk0 hn0
  have e1 : (n : ℝ) * u = downCount x := by rw [hu]; field_simp
  have e2 : (n : ℝ) * (1 - u) = (n - downCount x : ℕ) := by
    rw [mul_sub, e1, Nat.cast_sub hkn, mul_one]
  have hkl : (n : ℝ) * klBin u d =
      downCount x * Real.log (u / d) + (n - downCount x : ℕ) * Real.log ((1 - u) / (1 - d)) := by
    rw [klBin, mul_add, ← mul_assoc, ← mul_assoc, e1, e2]
  have hpow : ∀ (k : ℕ) (r : ℝ), 0 < r → Real.exp (k * Real.log r) = r ^ k := fun k r hr => by
    rw [Real.exp_nat_mul, Real.exp_log hr]
  rw [hkl, neg_add, Real.exp_add, ← mul_neg, ← mul_neg, ← Real.log_inv, ← Real.log_inv, inv_div,
    inv_div, hpow _ _ (div_pos h0 hu0)]
  unfold iidMass
  rcases Nat.eq_zero_or_pos (n - downCount x) with h | h
  · simp [h, div_pow]
  · have h3 : 0 < 1 - u := by
      have : (0 : ℝ) < n * (1 - u) := by rw [e2]; exact_mod_cast h
      exact (mul_pos_iff_of_pos_left hn0).1 this
    rw [hpow _ _ (div_pos (by linarith) h3), div_pow d u, div_pow (1 - d) (1 - u), div_mul_div_comm]

end Marker

end

end OnePriceHistoryVersusEveryRisk
