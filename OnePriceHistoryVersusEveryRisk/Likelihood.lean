/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.CountCLT
public import OnePriceHistoryVersusEveryRisk.BinomialMode

/-!
# The likelihood cost of the risk-averse null

The ratio of the likelihood suprema over the risk-averse and the power-utility null, its uniform
bound of order `√n`, and the limit `κ(d)` of its maximum over words divided by `√n`.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {d : ℝ} {n : ℕ}

/-! ### The ratio of the two likelihood suprema -/

/-- The ratio of the likelihood supremum over the risk-averse null to the one over the power-utility
null at the word `x`. -/
def likRatio (d : ℝ) {n : ℕ} (x : Fin n → Bool) : ℝ :=
  supLikelihood (monotoneNull d n) x / supLikelihood (powerNull d n) x

lemma supLikelihood_powerNull_pos (h0 : 0 < d) (h1 : d < 1) (x : Fin n → Bool) :
    0 < supLikelihood (powerNull d n) x :=
  (iidMass_pos h0 h1 x).trans_le (le_supLikelihood h0 h1 (powerNull_subset_monotoneNull h0 h1)
    ⟨d, h0, le_rfl, fun _ => rfl⟩ x)

/-- The risk-averse null contains the power-utility null, so the ratio is at least one. -/
lemma one_le_likRatio (h0 : 0 < d) (h1 : d < 1) (x : Fin n → Bool) : 1 ≤ likRatio d x := by
  rw [likRatio, one_le_div (supLikelihood_powerNull_pos h0 h1 x)]
  exact supLikelihood_le (N := powerNull d n) ⟨iidMass d, d, h0, le_rfl, fun _ => rfl⟩ fun P hP =>
    le_supLikelihood h0 h1 subset_rfl (powerNull_subset_monotoneNull h0 h1 hP) x

/-- The ratio for `n ≥ 1` and a down count `k ≥ n d`: it equals `1 / F_n(k)`. -/
lemma likRatio_of_ge (h0 : 0 < d) (h1 : d < 1) (hn : 1 ≤ n) (x : Fin n → Bool)
    (hx : (n : ℝ) * d ≤ downCount x) : likRatio d x = (lowerTail d n (downCount x))⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : d ≤ (downCount x : ℝ) / n := by rw [le_div_iff₀ hn']; linarith
  have hB := iidMass_pos h0 h1 x
  rw [likRatio, supLikelihood_monotoneNull h0 h1, supLikelihood_powerNull h0 h1, min_eq_right h]
  field_simp

/-- The ratio for `n ≥ 1` and a down count `k ≤ n d`: it equals `1 / (b_{n,k}(k/n) S_{n,k})`. -/
lemma likRatio_of_le (h0 : 0 < d) (h1 : d < 1) (hn : 1 ≤ n) (x : Fin n → Bool)
    (hx : (downCount x : ℝ) ≤ n * d) :
    likRatio d x = (modeMass n (downCount x))⁻¹ * (tailSum d n (downCount x))⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk := downCount_le x
  have h : (downCount x : ℝ) / n ≤ d := by rw [div_le_iff₀ hn']; linarith
  have hd : 0 < 1 - d := by linarith
  have hB := iidMass_pos h0 h1 x
  have hS := zero_lt_one.trans_le (one_le_tailSum h0 h1 n (downCount x))
  have hc : (0 : ℝ) < n.choose (downCount x) := by exact_mod_cast Nat.choose_pos hk
  have hm : modeMass n (downCount x) =
      n.choose (downCount x) * iidMass ((downCount x : ℝ) / n) x := by
    rw [modeMass, iidMass, mul_assoc]
  have hf : lowerTail d n (downCount x) =
      n.choose (downCount x) * iidMass d x * tailSum d n (downCount x) := by
    rw [lowerTail_eq_mul_tailSum h0 hk, iidMass, mul_assoc (n.choose (downCount x) : ℝ)]
  have hC : 0 < iidMass ((downCount x : ℝ) / n) x := by
    have := modeMass_pos hk
    rw [hm] at this
    exact (mul_pos_iff_of_pos_left hc).1 this
  rw [likRatio, supLikelihood_monotoneNull h0 h1, supLikelihood_powerNull h0 h1, min_eq_left h, hf,
    hm]
  field_simp

/-- One bound for every down count `k`: for a constant `C > 0` independent of `n ≥ 1` and of the word,
the ratio is at most `C` if `k ≥ n d`, and always at most `C + 1/(b_{n,k}(k/n) S_{n,k})`. -/
lemma exists_likRatio_le (h0 : 0 < d) (h1 : d < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ x : Fin n → Bool,
      ((n : ℝ) * d ≤ downCount x → likRatio d x ≤ C) ∧
      likRatio d x ≤ C + (modeMass n (downCount x))⁻¹ * (tailSum d n (downCount x))⁻¹ := by
  obtain ⟨c, hc, h⟩ := exists_le_lowerTail h0 h1
  refine ⟨c⁻¹, inv_pos.2 hc, fun n hn x => ?_⟩
  have hge : (n : ℝ) * d ≤ downCount x → likRatio d x ≤ c⁻¹ := by
    intro hx
    rw [likRatio_of_ge h0 h1 hn x hx]
    exact inv_anti₀ hc (h n _ hx)
  refine ⟨hge, ?_⟩
  have h2 : 0 ≤ (modeMass n (downCount x))⁻¹ * (tailSum d n (downCount x))⁻¹ :=
    mul_nonneg (inv_nonneg.2 (modeMass_pos (downCount_le x)).le)
      (inv_nonneg.2 (zero_le_one.trans (one_le_tailSum h0 h1 _ _)))
  rcases le_total ((n : ℝ) * d) (downCount x) with hx | hx
  · linarith [hge hx]
  · rw [likRatio_of_le h0 h1 hn x hx]
    linarith [inv_pos.2 hc]

/-- The bound of `inv_modeMass_le`, divided by `√n` and with `1/√n` added, holds for all
`0 ≤ k ≤ n` with `n ≥ 1`, endpoints included. -/
lemma inv_modeMass_div_sqrt_le {k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (modeMass n k)⁻¹ / √n ≤ Real.exp 1 ^ 2 / (√2 * √Real.pi) *
      √((k : ℝ) / n * (1 - (k : ℝ) / n)) + 1 / √n := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h2 : 0 ≤ Real.exp 1 ^ 2 / (√2 * √Real.pi) * √((k : ℝ) / n * (1 - (k : ℝ) / n)) := by
    positivity
  have h3 : 0 ≤ 1 / √(n : ℝ) := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [modeMass_zero, inv_one]; linarith
  rcases hk.eq_or_lt with rfl | hkn
  · rw [modeMass_self hn, inv_one]; linarith
  have h := inv_modeMass_le hk0 hkn
  rw [div_le_iff₀ hsn]
  nlinarith

lemma sqrt_mul_one_sub_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : √(t * (1 - t)) ≤ 1 := by
  rw [Real.sqrt_le_left zero_le_one]
  nlinarith

lemma downCount_div_mem (x : Fin n → Bool) :
    0 ≤ (downCount x : ℝ) / n ∧ (downCount x : ℝ) / n ≤ 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast downCount_le x) (by positivity)⟩

/-- For `n ≥ 1` the likelihood supremum over the risk-averse null is at most `C √n` times the one over
the power-utility null, which is `B_{n,t}(x)` with `t = min(K(x)/n, d)`. The constant `C` depends only
on `d`. -/
lemma exists_supLikelihood_le (h0 : 0 < d) (h1 : d < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ x : Fin n → Bool,
      supLikelihood (monotoneNull d n) x ≤ C * √n * iidMass (min ((downCount x : ℝ) / n) d) x := by
  obtain ⟨C, hC, h⟩ := exists_likRatio_le h0 h1
  set A := Real.exp 1 ^ 2 / (√2 * √Real.pi) with hA
  have hA0 : 0 < A := by have := Real.pi_pos; positivity
  refine ⟨C + (A + 1), by positivity, fun n hn x => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn1
  have hmem := downCount_div_mem x
  have h2 := inv_modeMass_div_sqrt_le hn (downCount_le x)
  have h3 : (modeMass n (downCount x))⁻¹ ≤ (A + 1) * √n := by
    rw [← div_le_iff₀ (by linarith)]
    refine h2.trans (add_le_add ?_ (div_le_one_of_le₀ hsn (by linarith)))
    exact mul_le_of_le_one_right hA0.le (sqrt_mul_one_sub_le hmem.1 hmem.2)
  have h4 : (tailSum d n (downCount x))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_tailSum h0 h1 _ _)
  have h5 : likRatio d x ≤ (C + (A + 1)) * √n := by
    refine (h n hn x).2.trans ?_
    have h6 : (modeMass n (downCount x))⁻¹ * (tailSum d n (downCount x))⁻¹ ≤
        (modeMass n (downCount x))⁻¹ :=
      mul_le_of_le_one_right (inv_nonneg.2 (modeMass_pos (downCount_le x)).le) h4
    nlinarith
  rw [likRatio, div_le_iff₀ (supLikelihood_powerNull_pos h0 h1 x),
    supLikelihood_powerNull h0 h1] at h5
  exact h5

/-! ### Limits along sequences of words -/

open scoped Classical in
/-- `kappaFun d` on `(0,d)`, extended by zero. -/
def kappaExt (d u : ℝ) : ℝ := if 0 < u ∧ u < d then kappaFun d u else 0

/-- If the down fractions of words of lengths `n j → ∞` tend to `u`, the likelihood ratio divided by
`√(n j)` tends to `kappaFun d u` for `0 < u < d`, and to zero for every other `u`. -/
theorem tendsto_likRatio_div_sqrt (h0 : 0 < d) (h1 : d < 1) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (x : ∀ j, Fin (n j) → Bool) {u : ℝ}
    (hu : Tendsto (fun j => (downCount (x j) : ℝ) / n j) atTop (𝓝 u)) :
    Tendsto (fun j => likRatio d (x j) / √(n j)) atTop (𝓝 (kappaExt d u)) := by
  have hkn : ∀ j, downCount (x j) ≤ n j := fun j => downCount_le _
  have hu0 : 0 ≤ u := ge_of_tendsto' hu fun j => (downCount_div_mem (x j)).1
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hsR : Tendsto (fun j => √(n j : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp hnR
  have hz : ∀ C : ℝ, Tendsto (fun j => C / √(n j : ℝ)) atTop (𝓝 0) := fun C =>
    tendsto_const_nhds.div_atTop hsR
  obtain ⟨C, hC, hb⟩ := exists_likRatio_le h0 h1
  set A := Real.exp 1 ^ 2 / (√2 * √Real.pi) with hA
  have hA0 : 0 < A := by have := Real.pi_pos; positivity
  have hpos : ∀ j, 0 ≤ likRatio d (x j) / √(n j : ℝ) := fun j =>
    div_nonneg (zero_le_one.trans (one_le_likRatio h0 h1 _)) (Real.sqrt_nonneg _)
  -- the bound by the binomial part, for all large `j`
  have hbd : ∀ᶠ j in atTop, likRatio d (x j) / √(n j) ≤ C / √(n j) +
      (A * √((downCount (x j) : ℝ) / n j * (1 - (downCount (x j) : ℝ) / n j)) + 1 / √(n j)) *
        (tailSum d (n j) (downCount (x j)))⁻¹ := by
    filter_upwards [hn.eventually_ge_atTop 1] with j hj
    have hS : 0 ≤ (tailSum d (n j) (downCount (x j)))⁻¹ :=
      inv_nonneg.2 (zero_le_one.trans (one_le_tailSum h0 h1 _ _))
    have h2 := mul_le_mul_of_nonneg_right (inv_modeMass_div_sqrt_le hj (hkn j)) hS
    refine (div_le_div_of_nonneg_right (hb _ hj (x j)).2 (Real.sqrt_nonneg _)).trans ?_
    rw [add_div, mul_div_right_comm]
    exact add_le_add_right h2 _
  rcases lt_trichotomy u d with hud | rfl | hud
  · rcases hu0.eq_or_lt with rfl | hu0'
    · -- vanishing down fraction
      have hk : kappaExt d 0 = 0 := by simp [kappaExt]
      rw [hk]
      have hlim : Tendsto (fun j => C / √(n j : ℝ) +
          (A * √((downCount (x j) : ℝ) / n j * (1 - (downCount (x j) : ℝ) / n j)) +
            1 / √(n j : ℝ))) atTop (𝓝 0) := by
        have h2 := (hz C).add (((hu.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hu)).sqrt.const_mul A).add (hz 1))
        simpa using h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall hpos) ?_
      filter_upwards [hbd] with j hj
      refine hj.trans (add_le_add_right ?_ _)
      exact mul_le_of_le_one_right (by positivity)
        (inv_le_one_of_one_le₀ (one_le_tailSum h0 h1 _ _))
    · -- interior down fraction
      have hk : kappaExt d u = √(2 * Real.pi * u * (1 - u)) *
          ((1 - u * (1 - d) / ((1 - u) * d))⁻¹)⁻¹ := by
        rw [kappaExt, ite_eq_left ⟨hu0', hud⟩, kappaFun, inv_inv]
      rw [hk]
      have hr : (1 - u * (1 - d) / ((1 - u) * d))⁻¹ ≠ 0 := by
        have hd : 0 < (1 - u) * d := mul_pos (by linarith) h0
        have : u * (1 - d) / ((1 - u) * d) < 1 := by rw [div_lt_one hd]; nlinarith
        exact inv_ne_zero (by linarith)
      refine ((tendsto_inv_modeMass hn hu hu0' (hud.trans h1)).mul
        ((tendsto_tailSum h0 h1 hn hkn hu hu0 hud).inv₀ hr)).congr' ?_
      filter_upwards [hn.eventually_ge_atTop 1, hu.eventually (gt_mem_nhds hud)] with j hj h2
      have hnj : (0 : ℝ) < n j := by exact_mod_cast hj
      rw [div_lt_iff₀ hnj] at h2
      rw [likRatio_of_le h0 h1 hj (x j) (by linarith), mul_div_right_comm]
  · -- down fraction tending to `d`
    have hk : kappaExt u u = 0 := by simp [kappaExt]
    rw [hk]
    have hlim : Tendsto (fun j => C / √(n j : ℝ) +
        (A + 1) * (tailSum u (n j) (downCount (x j)))⁻¹) atTop (𝓝 0) := by
      have h2 := (hz C).add
        ((tendsto_inv_atTop_zero.comp (tendsto_tailSum_atTop h0 h1 hn hkn hu)).const_mul (A + 1))
      simpa using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall hpos) ?_
    filter_upwards [hbd, hn.eventually_ge_atTop 1] with j hj h2
    refine hj.trans (add_le_add_right ?_ _)
    refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_)
      (inv_nonneg.2 (zero_le_one.trans (one_le_tailSum h0 h1 _ _)))
    · have hmem := downCount_div_mem (x j)
      exact mul_le_of_le_one_right hA0.le (sqrt_mul_one_sub_le hmem.1 hmem.2)
    · exact div_le_one_of_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast h2)) (Real.sqrt_nonneg _)
  · -- larger down fractions
    have hk : kappaExt d u = 0 := ite_eq_right (fun h => absurd h.2 hud.le.not_gt)
    rw [hk]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hz C)
      (Eventually.of_forall hpos) ?_
    filter_upwards [hn.eventually_ge_atTop 1, hu.eventually (lt_mem_nhds hud)] with j hj h2
    have hnj : (0 : ℝ) < n j := by exact_mod_cast hj
    rw [lt_div_iff₀ hnj] at h2
    exact div_le_div_of_nonneg_right ((hb _ hj (x j)).1 (by linarith)) (Real.sqrt_nonneg _)

/-! ### The constant and the maximum over words -/

lemma kappaFun_pos (h1 : d < 1) {u : ℝ} (hu : u ∈ Set.Ioo 0 d) : 0 < kappaFun d u := by
  have h0 : 0 < d := hu.1.trans hu.2
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  have hp := Real.pi_pos
  have hu0 := hu.1
  refine mul_pos (Real.sqrt_pos.2 (by positivity)) ?_
  rw [sub_pos, div_lt_one (by positivity)]
  nlinarith [hu.2]

/-- The function defining `κ(d)` extends continuously by zero to `0` and `d`, so it has an interior
maximizer. -/
lemma exists_isMaxOn_kappaFun (h0 : 0 < d) (h1 : d < 1) :
    ∃ u ∈ Set.Ioo 0 d, ∀ u' ∈ Set.Ioo 0 d, kappaFun d u' ≤ kappaFun d u := by
  have hc : ContinuousOn (kappaFun d) (Set.Icc 0 d) := by
    unfold kappaFun
    refine ContinuousOn.mul (by fun_prop) (continuousOn_const.sub ?_)
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => ?_
    exact mul_ne_zero (by linarith [hu.2]) h0.ne'
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 h0.le) hc
  have hmid : d / 2 ∈ Set.Ioo 0 d := ⟨by linarith, by linarith⟩
  have hpos : 0 < kappaFun d u :=
    (kappaFun_pos h1 hmid).trans_le (hmax (Set.Ioo_subset_Icc_self hmid))
  refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, fun u' hu' =>
    hmax (Set.Ioo_subset_Icc_self hu')⟩
  · rintro rfl
    simp [kappaFun] at hpos
  · rintro rfl
    have : u * (1 - u) / ((1 - u) * u) = 1 := by
      have : 1 - u ≠ 0 := by linarith
      field_simp
    simp [kappaFun, this] at hpos

lemma likRatio_le_likelihoodPrice (x : Fin n → Bool) :
    likRatio d x ≤ likelihoodPrice d (monotoneNull d n) :=
  le_ciSup (f := fun x : Fin n → Bool => likRatio d x) (Set.finite_range _).bddAbove x

lemma exists_likRatio_eq (d : ℝ) (n : ℕ) :
    ∃ x : Fin n → Bool, likRatio d x = likelihoodPrice d (monotoneNull d n) :=
  exists_eq_ciSup_of_finite (f := fun x : Fin n → Bool => likRatio d x)

lemma exists_downCount_eq {k : ℕ} (hk : k ≤ n) : ∃ x : Fin n → Bool, downCount x = k := by
  have h : 0 < (Finset.univ.filter fun y : Fin n → Bool => downCount y = k).card := by
    rw [card_downCount_eq]; exact Nat.choose_pos hk
  obtain ⟨x, hx⟩ := Finset.card_pos.1 h
  exact ⟨x, (Finset.mem_filter.1 hx).2⟩

/-- **The likelihood cost of the risk-averse null.** For `0 < d < 1` the function
`√(2π u (1 - u)) (1 - u (1 - d) / ((1 - u) d))` attains its maximum `κ(d) > 0` over `0 < u < d`. The
maximum over words of length `n` of the ratio of the likelihood suprema over the risk-averse and the
power-utility null, divided by `√n`, tends to `κ(d)`. Its logarithm minus `(log n)/2` tends to
`log κ(d)`. -/
theorem likelihood_cost_proof (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    (∃ u ∈ Set.Ioo 0 d, kappaFun d u = kappa d ∧ ∀ u' ∈ Set.Ioo 0 d, kappaFun d u' ≤ kappaFun d u) ∧
      0 < kappa d ∧
      Tendsto (fun n : ℕ => likelihoodPrice d (monotoneNull d n) / √n) atTop (𝓝 (kappa d)) ∧
      Tendsto (fun n : ℕ => Real.log (likelihoodPrice d (monotoneNull d n)) - Real.log n / 2) atTop
        (𝓝 (Real.log (kappa d))) := by
  have h0 := hd0
  have h1 := hd1
  obtain ⟨u, hu, hmax⟩ := exists_isMaxOn_kappaFun h0 h1
  have hk : kappaFun d u = kappa d := by
    refine le_antisymm (le_csSup ⟨kappaFun d u, ?_⟩ ⟨u, hu, rfl⟩)
      (csSup_le ⟨_, u, hu, rfl⟩ ?_)
    · rintro _ ⟨u', hu', rfl⟩; exact hmax u' hu'
    · rintro _ ⟨u', hu', rfl⟩; exact hmax u' hu'
  have hkpos : 0 < kappa d := hk ▸ kappaFun_pos h1 hu
  -- words whose down fractions tend to the maximizer
  have hy : ∀ n : ℕ, ∃ y : Fin n → Bool, downCount y = ⌊u * n⌋₊ := fun n => by
    refine exists_downCount_eq (Nat.floor_le_of_le ?_)
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith [hu.1, hu.2]
  choose y hy using hy
  have hlow : Tendsto (fun n : ℕ => likRatio d (y n) / √n) atTop (𝓝 (kappa d)) := by
    have h := tendsto_likRatio_div_sqrt h0 h1 (n := fun n => n) tendsto_id y (u := u) (by
      simp_rw [hy]
      exact (tendsto_nat_floor_mul_div_atTop hu.1.le).comp tendsto_natCast_atTop_atTop)
    rwa [kappaExt, ite_eq_left ⟨hu.1, hu.2⟩, hk] at h
  choose x hx using exists_likRatio_eq d
  have hmain : Tendsto (fun n : ℕ => likelihoodPrice d (monotoneNull d n) / √n) atTop
      (𝓝 (kappa d)) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨v, -, φ, hφ, hv⟩ := isCompact_Icc.tendsto_subseq
      (x := fun j => (downCount (x (ns j)) : ℝ) / ns j) (s := Set.Icc (0 : ℝ) 1)
      fun j => downCount_div_mem (x (ns j))
    refine ⟨φ, ?_⟩
    have hns' : Tendsto (fun j => ns (φ j)) atTop atTop := hns.comp hφ.tendsto_atTop
    have h := tendsto_likRatio_div_sqrt h0 h1 hns' (fun j => x (ns (φ j))) hv
    simp_rw [hx] at h
    have hle : kappaExt d v ≤ kappa d := by
      rw [kappaExt]
      split_ifs with hv2
      · rw [← hk]; exact hmax v hv2
      · exact hkpos.le
    have hge : kappa d ≤ kappaExt d v :=
      le_of_tendsto_of_tendsto' (hlow.comp hns') h fun j =>
        div_le_div_of_nonneg_right (likRatio_le_likelihoodPrice _) (Real.sqrt_nonneg _)
    rwa [le_antisymm hle hge] at h
  refine ⟨⟨u, hu, hk, hmax⟩, hkpos, hmain, ?_⟩
  refine (hmain.log hkpos.ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < likelihoodPrice d (monotoneNull d n) := by
    rw [← hx n]; exact zero_lt_one.trans_le (one_le_likRatio h0 h1 _)
  rw [Real.log_div hp.ne' (Real.sqrt_pos.2 hn').ne', Real.log_sqrt hn'.le]

end

end OnePriceHistoryVersusEveryRisk
