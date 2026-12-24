/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.HorizonSharp

/-!
# Bounds and limit for the longer-horizon likelihood price

The bound `2` for words with down count at least `n d`, the bound for all words, and the exact
constant `√(π/e)` when `m → ∞` and `m/n → 0`.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk.LongHorizon

open MeasureTheory Filter Topology

noncomputable section

variable {d : ℝ} {n m : ℕ}

lemma powerNull_nonempty (h0 : 0 < d) (n : ℕ) : (powerNull d n).Nonempty :=
  ⟨iidMass d, d, h0, le_rfl, fun _ => rfl⟩

lemma supLikelihood_powerNull_pos (h0 : 0 < d) (h1 : d < 1) (x : Fin n → Bool) :
    0 < supLikelihood (powerNull d n) x :=
  (iidMass_pos h0 h1 x).trans_le
    (le_supLikelihood h0 h1 (powerNull_subset_monotoneNull h0 h1) ⟨d, h0, le_rfl, fun _ => rfl⟩ x)

/-- For `0 < d < 1` and a word with down count at least `n d`, the likelihood ratio is at most `2`,
by the inclusion of the nulls and the binomial median. -/
theorem ratio_le_two (h0 : 0 < d) (h1 : d < 1) (m : ℕ) (x : Fin n → Bool)
    (hx : (n : ℝ) * d ≤ downCount x) :
    supLikelihood (longNull d n m) x / supLikelihood (powerNull d n) x ≤ 2 := by
  have hB := iidMass_pos h0 h1 x
  have hF := lowerTail_pos h0 h1 n (downCount x)
  have hmed := half_le_lowerTail h0.le h1.le hx
  have hC : supLikelihood (powerNull d n) x = iidMass d x := by
    rw [supLikelihood_powerNull h0 h1]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have : downCount x = 0 := Nat.le_zero.1 (downCount_le x)
      simp [iidMass, this]
    · have hn : (0 : ℝ) < n := by exact_mod_cast h
      rw [min_eq_right (by rw [le_div_iff₀ hn]; linarith)]
  have hM : supLikelihood (longNull d n m) x ≤ iidMass d x / lowerTail d n (downCount x) := by
    rw [← supLikelihood_monotoneNull h0 h1]
    exact supLikelihood_le ((powerNull_nonempty h0 n).mono (powerNull_subset_longNull h0 h1 m))
      fun P hP => le_supLikelihood h0 h1 subset_rfl (longNull_subset_monotoneNull h0 h1 m hP) x
  rw [hC, div_le_iff₀ hB]
  refine hM.trans ?_
  rw [div_le_iff₀ hF]
  nlinarith

lemma isExchangeable_of_mem_monotoneNull {N : ℕ} {Q : (Fin N → Bool) → ℝ}
    (hQ : Q ∈ monotoneNull d N) : IsExchangeable Q := by
  obtain ⟨g, -, -, hg⟩ := hQ
  intro σ x
  have h : downCount (x ∘ σ) = downCount x := by
    simp only [downCount, Finset.card_filter, Function.comp]
    exact Equiv.sum_comp σ fun i => if x i = true then 1 else 0
  simp only [hg, tiltLaw, iidMass, h]

/-- For `0 < d < 1` and `m ≥ 1`, the likelihood price of the horizon `n + m` is at most
`max(2, √(π (n + m)/(e m)))`. -/
theorem likelihoodPrice_le (h0 : 0 < d) (h1 : d < 1) (hm : 1 ≤ m) :
    likelihoodPrice d (longNull d n m) ≤ max 2 √(Real.pi * ((n : ℝ) + m) / (Real.exp 1 * m)) := by
  refine ciSup_le fun x => ?_
  rcases le_total ((n : ℝ) * d) (downCount x) with hx | hx
  · exact (ratio_le_two h0 h1 m x hx).trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  rw [div_le_iff₀ (supLikelihood_powerNull_pos h0 h1 x), supLikelihood_powerNull h0 h1]
  have hmin : min ((downCount x : ℝ) / n) d = (downCount x : ℝ) / n := by
    refine min_eq_left ?_
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simpa using h0.le
    · rw [div_le_iff₀ (by exact_mod_cast h)]; linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsq : √(Real.pi * ((n : ℝ) + m) / (Real.exp 1 * m)) =
      √(Real.pi / Real.exp 1) * √(((n : ℝ) + m) / m) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  rw [hmin, hsq]
  refine supLikelihood_le ((powerNull_nonempty h0 n).mono (powerNull_subset_longNull h0 h1 m)) ?_
  rintro P ⟨Q, hQ, hPQ⟩
  have hw : IsWordLaw Q := isWordLaw_of_mem_monotoneNull h0 h1 hQ
  rw [hPQ]
  exact prefixMarginal_le_of_isExchangeable n m hm Q hw (isExchangeable_of_mem_monotoneNull hQ) x

/-- **Sharpness.** For `0 < d < 1`, `n_j ≥ 1`, `m_j → ∞` and `m_j/n_j → 0`, the likelihood price
divided by `√(n_j/m_j)` tends to `√(π/e)`. -/
theorem tendsto_likelihoodPrice (h0 : 0 < d) (h1 : d < 1) {n m : ℕ → ℕ} (hn : ∀ j, 1 ≤ n j)
    (hm : Tendsto m atTop atTop) (hmn : Tendsto (fun j => (m j : ℝ) / n j) atTop (𝓝 0)) :
    Tendsto (fun j => likelihoodPrice d (longNull d (n j) (m j)) / √((n j : ℝ) / m j)) atTop
      (𝓝 √(Real.pi / Real.exp 1)) := by
  have hn0 : ∀ j, (0 : ℝ) < n j := fun j => by exact_mod_cast hn j
  have hm1 : ∀ᶠ j in atTop, 1 ≤ m j := hm.eventually_ge_atTop 1
  have hmR : Tendsto (fun j => (m j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  -- the ratio `n/m` tends to infinity
  have hinv : Tendsto (fun j => (n j : ℝ) / m j) atTop atTop := by
    have h : Tendsto (fun j => (m j : ℝ) / n j) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hmn, ?_⟩
      filter_upwards [hm1] with j hj
      have : (0 : ℝ) < m j := by exact_mod_cast hj
      exact div_pos this (hn0 j)
    refine h.inv_tendsto_nhdsGT_zero.congr fun j => ?_
    simp
  let k : ℕ → ℕ := fun j => ⌊(n j : ℝ) / m j / 2⌋₊
  have hk_le : ∀ j, (k j : ℝ) ≤ (n j : ℝ) / m j / 2 := fun j => Nat.floor_le (by positivity)
  have hk_gt : ∀ j, (n j : ℝ) / m j / 2 - 1 < k j := fun j => by
    have := Nat.lt_floor_add_one ((n j : ℝ) / m j / 2); linarith
  have hkR : Tendsto (fun j => (k j : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun j => (hk_gt j).le)
      (tendsto_atTop_add_const_right _ (-1) (hinv.atTop_div_const two_pos))
  have hkt : Tendsto k atTop atTop := tendsto_natCast_atTop_iff.1 hkR
  -- the three parameters
  have hp : Tendsto (fun j => (k j : ℝ) * m j / n j) atTop (𝓝 (1 / 2)) := by
    have hlow : Tendsto (fun j => 1 / 2 - (m j : ℝ) / n j) atTop (𝓝 (1 / 2)) := by
      have h := hmn.const_sub (1 / 2)
      rwa [sub_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hm1] with j hj
      have hj0 : (0 : ℝ) < m j := by exact_mod_cast hj
      have h := mul_le_mul_of_nonneg_right (hk_gt j).le (div_pos hj0 (hn0 j)).le
      have hnj := hn0 j
      calc 1 / 2 - (m j : ℝ) / n j = ((n j : ℝ) / m j / 2 - 1) * (m j / n j) := by field_simp
        _ ≤ _ := h
        _ = _ := by ring
    · filter_upwards [hm1] with j hj
      have hj0 : (0 : ℝ) < m j := by exact_mod_cast hj
      have h := mul_le_mul_of_nonneg_right (hk_le j) (div_pos hj0 (hn0 j)).le
      have hnj := hn0 j
      calc (k j : ℝ) * m j / n j = k j * (m j / n j) := by ring
        _ ≤ _ := h
        _ = 1 / 2 := by field_simp
  have hu : Tendsto (fun j => (k j : ℝ) / n j) atTop (𝓝 0) := by
    have hup : Tendsto (fun j => 1 / (2 * (m j : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hmR.const_mul_atTop two_pos)
    refine squeeze_zero' (Eventually.of_forall fun j => by positivity) ?_ hup
    filter_upwards [hm1] with j hj
    have hj0 : (0 : ℝ) < m j := by exact_mod_cast hj
    have hnj := hn0 j
    rw [div_le_iff₀ hnj]
    refine (hk_le j).trans (le_of_eq ?_)
    field_simp
  -- Stirling factors
  have hs : Tendsto (fun j => Stirling.stirlingSeq (k j) * Stirling.stirlingSeq (n j + m j - k j) /
      Stirling.stirlingSeq (n j + m j)) atTop (𝓝 √Real.pi) := by
    have hN : Tendsto (fun j => n j + m j) atTop atTop :=
      tendsto_atTop_mono (fun j => Nat.le_add_left _ _) hm
    have hNk : Tendsto (fun j => n j + m j - k j) atTop atTop := by
      refine tendsto_atTop_mono' _ ?_ hm
      filter_upwards [hm1] with j hj
      have : k j ≤ n j := by
        have hj1 : (1 : ℝ) ≤ m j := by exact_mod_cast hj
        have h2 : (n j : ℝ) / m j / 2 ≤ n j := by
          rw [div_div, div_le_iff₀ (by positivity)]
          nlinarith [hn0 j]
        exact_mod_cast (hk_le j).trans h2
      omega
    have hpi : √Real.pi ≠ 0 := by positivity
    have h := ((Stirling.tendsto_stirlingSeq_sqrt_pi.comp hkt).mul
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hNk)).div
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hN) hpi
    rwa [mul_div_assoc, div_self hpi, mul_one] at h
  have hden : Tendsto (fun j => 1 + (m j : ℝ) / n j - (k j : ℝ) / n j) atTop (𝓝 1) := by
    simpa using (hmn.const_add 1).sub hu
  have hr : Tendsto (fun j => (k j : ℝ) / n j / (1 + (m j : ℝ) / n j - (k j : ℝ) / n j) *
      ((1 - d) / d)) atTop (𝓝 0) := by
    simpa using (hu.div hden one_ne_zero).mul_const ((1 - d) / d)
  have hq := hp.div hden one_ne_zero
  have hexp : Tendsto (fun j => Real.exp (-((k j : ℝ) * m j / n j -
      (1 - (k j : ℝ) / n j) * ((k j : ℝ) * m j / n j / (1 + (m j : ℝ) / n j - (k j : ℝ) / n j)) +
      (k j : ℝ) * m j / n j / (1 + (m j : ℝ) / n j - (k j : ℝ) / n j)))) atTop
      (𝓝 (Real.exp (-(1 / 2)))) := by
    have h := ((hp.sub ((hu.const_sub 1).mul hq)).add hq).neg.rexp
    simpa using h
  have hsqrt : Tendsto (fun j => √(2 * ((k j : ℝ) * m j / n j) *
      (1 + (m j : ℝ) / n j - (k j : ℝ) / n j) / (1 + (m j : ℝ) / n j))) atTop (𝓝 1) := by
    have h := (((hp.const_mul 2).mul hden).div (hmn.const_add 1) (by norm_num)).sqrt
    simpa using h
  have hlow := (((hr.const_sub 1).mul hs).mul hsqrt).mul hexp
  have hval : (1 - 0) * √Real.pi * 1 * Real.exp (-(1 / 2)) = √(Real.pi / Real.exp 1) := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.exp_neg, Real.exp_half]; ring
  rw [hval] at hlow
  -- the upper bound
  have hupp : Tendsto (fun j => max (2 / √((n j : ℝ) / m j))
      (√(Real.pi / Real.exp 1) * √(1 + (m j : ℝ) / n j))) atTop (𝓝 √(Real.pi / Real.exp 1)) := by
    have h1' : Tendsto (fun j => 2 / √((n j : ℝ) / m j)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hinv)
    have h2' : Tendsto (fun j => √(Real.pi / Real.exp 1) * √(1 + (m j : ℝ) / n j)) atTop
        (𝓝 √(Real.pi / Real.exp 1)) := by
      simpa using ((hmn.const_add 1).sqrt).const_mul √(Real.pi / Real.exp 1)
    have h := h1'.max h2'
    rwa [max_eq_right (Real.sqrt_nonneg _)] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [hm1, hkt.eventually_ge_atTop 1, hu.eventually_lt_const h0,
      hr.eventually_le_const one_pos, hu.eventually_lt_const one_pos] with j hj hkj hud hrj hu1
    have hkn : k j < n j := by
      rw [div_lt_one (hn0 j)] at hu1; exact_mod_cast hu1
    exact le_scaled_likelihoodPrice h0 h1 hkj hkn hj rfl rfl rfl hud hrj
  · filter_upwards [hm1] with j hj
    have hj0 : (0 : ℝ) < m j := by exact_mod_cast hj
    have hnj := hn0 j
    have hS : 0 < √((n j : ℝ) / m j) := Real.sqrt_pos.2 (by positivity)
    rw [div_le_iff₀ hS, max_mul_of_nonneg _ _ hS.le, div_mul_cancel₀ _ hS.ne', mul_assoc,
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    refine (likelihoodPrice_le h0 h1 hj).trans (le_of_eq ?_)
    congr 2
    field_simp

end

end OnePriceHistoryVersusEveryRisk.LongHorizon
