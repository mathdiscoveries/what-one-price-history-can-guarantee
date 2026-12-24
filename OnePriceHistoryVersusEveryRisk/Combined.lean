/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.MarkerBound
public import OnePriceHistoryVersusEveryRisk.Nulls
public import OnePriceHistoryVersusEveryRisk.TailP

/-!
# Validity of the combined p-value

Each of the three p-values is valid for the risk-averse null, and the weights `w`, `w` and `1 - 2 w`
make their combination valid by the union bound.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

namespace Marker

variable {d : ℝ} {n : ℕ}

lemma wgt_pos (n : ℕ) : 0 < wgt n := by unfold wgt; positivity

lemma wgt_le (n : ℕ) : wgt n ≤ 1 / 3 := by
  unfold wgt
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma one_sub_two_wgt_pos (n : ℕ) : 0 < 1 - 2 * wgt n := by linarith [wgt_le n]

lemma isProbabilityMeasure_drawLaw :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩

lemma rejectProb_nonneg (p : (Fin n → Bool) → ℝ → ℝ) (a : ℝ) (x : Fin n → Bool) :
    0 ≤ rejectProb p a x := measureReal_nonneg

lemma rejectProb_le_one (p : (Fin n → Bool) → ℝ → ℝ) (a : ℝ) (x : Fin n → Bool) :
    rejectProb p a x ≤ 1 := by
  have := isProbabilityMeasure_drawLaw
  exact measureReal_le_one

lemma markerP_nonneg (x : Fin n → Bool) : 0 ≤ markerP x := by unfold markerP; positivity

/-- The likelihood p-value is valid for the risk-averse null, for every positive word law `Q`. -/
lemma codeP_valid (h0 : 0 < d) (h1 : d < 1) {Q : (Fin n → Bool) → ℝ} (hQ : ∀ x, 0 < Q x)
    (hQ1 : ∑ x, Q x = 1) {P : (Fin n → Bool) → ℝ} (hP : P ∈ monotoneNull d n) {s : ℝ} (hs : 0 ≤ s) :
    ∑ x, P x * (if codeP d Q x ≤ s then 1 else 0) ≤ s := by
  have hW := isWordLaw_of_mem_monotoneNull h0 h1 hP
  rcases le_or_gt 1 s with h | h
  · calc _ ≤ ∑ x, P x := Finset.sum_le_sum fun x _ => by
          have := hW.1 x
          split_ifs <;> simp [this]
      _ = 1 := hW.2
      _ ≤ s := h
  · calc _ ≤ ∑ x, s * Q x := Finset.sum_le_sum fun x _ => by
          have hx := hQ x
          split_ifs with hc
          · rw [mul_one]
            have h2 : supLikelihood (monotoneNull d n) x / Q x ≤ s := by
              rcases min_le_iff.1 hc with h3 | h3
              · linarith
              · exact h3
            exact (le_supLikelihood h0 h1 subset_rfl hP x).trans ((div_le_iff₀ hx).1 h2)
          · rw [mul_zero]; positivity
      _ = s := by rw [← Finset.mul_sum, hQ1, mul_one]

/-- The conditional p-value of the score is valid for the risk-averse null, whose laws depend on a word
only through its down count. -/
lemma markerP_valid (h0 : 0 < d) (h1 : d < 1) {P : (Fin n → Bool) → ℝ} (hP : P ∈ monotoneNull d n)
    {s : ℝ} (hs : 0 ≤ s) : ∑ x, P x * (if markerP x ≤ s then 1 else 0) ≤ s := by
  classical
  have hW := isWordLaw_of_mem_monotoneNull h0 h1 hP
  have hcount : ∀ x y : Fin n → Bool, downCount x = downCount y → P x = P y := by
    obtain ⟨g, -, -, hPg⟩ := hP
    intro x y hxy
    rw [hPg, hPg, tiltLaw, tiltLaw, iidMass, iidMass, hxy]
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)), downCount x ∈ Finset.range (n + 1) :=
    fun x _ => Finset.mem_range.2 (Nat.lt_succ_of_le (downCount_le x))
  calc ∑ x, P x * (if markerP x ≤ s then 1 else 0)
      = ∑ k ∈ Finset.range (n + 1), ∑ x ∈ countWords n k, P x * (if markerP x ≤ s then 1 else 0) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ k ∈ Finset.range (n + 1), ∑ x ∈ countWords n k, s * P x := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hne : ((countWords n k).filter fun x => markerP x ≤ s).Nonempty
        · obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image _ (fun x => markerScore x) hne
          rw [Finset.mem_filter, mem_countWords] at hx
          have hC : (0 : ℝ) < (countWords n k).card := by
            exact_mod_cast Finset.card_pos.2 ⟨x, mem_countWords.2 hx.1⟩
          have hxP : ((Finset.univ.filter fun y : Fin n → Bool =>
              downCount y = downCount x ∧ markerScore y ≤ markerScore x).card : ℝ) ≤
              s * (countWords n k).card := by
            rw [← div_le_iff₀ hC]
            refine le_trans (le_of_eq ?_) hx.2
            unfold markerP countWords
            rw [hx.1]
          have hcard : (((countWords n k).filter fun x => markerP x ≤ s).card : ℝ) ≤
              s * (countWords n k).card := by
            refine le_trans ?_ hxP
            exact_mod_cast Finset.card_le_card fun y hy => by
              have h3 := hmax y hy
              rw [Finset.mem_filter, mem_countWords] at hy
              simp [hy.1, hx.1, h3]
          have hPk : ∀ y ∈ countWords n k, P y = P x := fun y hy =>
            hcount y x (by rw [mem_countWords.1 hy, hx.1])
          calc _ = ∑ y ∈ countWords n k, P x * (if markerP y ≤ s then 1 else 0) :=
                Finset.sum_congr rfl fun y hy => by rw [hPk y hy]
            _ = P x * ((countWords n k).filter fun x => markerP x ≤ s).card := by
                rw [← Finset.mul_sum, Finset.sum_boole]
            _ ≤ P x * (s * (countWords n k).card) := mul_le_mul_of_nonneg_left hcard (hW.1 x)
            _ = ∑ y ∈ countWords n k, s * P x := by rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ = _ := Finset.sum_congr rfl fun y hy => by rw [hPk y hy]
        · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
          rw [Finset.sum_eq_zero fun x hx => by rw [ite_eq_right (hne hx), mul_zero]]
          exact Finset.sum_nonneg fun x _ => mul_nonneg hs (hW.1 x)
    _ = ∑ x, s * P x := Finset.sum_fiberwise_of_maps_to hmaps _
    _ = s := by rw [← Finset.mul_sum, hW.2, mul_one]

lemma scoreP_nonneg (det : Bool) (x : Fin n → Bool) (t : ℝ) : 0 ≤ scoreP det x t := by
  unfold scoreP; split_ifs; exacts [markerP_nonneg x, le_max_left _ _]

lemma measurable_scoreP (det : Bool) (x : Fin n → Bool) : Measurable (scoreP det x) := by
  unfold scoreP
  split_ifs
  · exact measurable_const
  · fun_prop

/-- A small score p-value alone already gives a small combined p-value. -/
lemma comboP_le_score (det : Bool) (d : ℝ) (Q : (Fin n → Bool) → ℝ) (x : Fin n → Bool) (t : ℝ) :
    comboP det d Q x t ≤ scoreP det x t / (1 - 2 * wgt n) :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

lemma comboP_le_tail (det : Bool) (d : ℝ) (Q : (Fin n → Bool) → ℝ) (x : Fin n → Bool) (t : ℝ) :
    comboP det d Q x t ≤ tailP d x / wgt n := (min_le_right _ _).trans (min_le_left _ _)

lemma comboP_le_code (det : Bool) (d : ℝ) (Q : (Fin n → Bool) → ℝ) (x : Fin n → Bool) (t : ℝ) :
    comboP det d Q x t ≤ codeP d Q x / wgt n :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

lemma rejectProb_eq_one {p : (Fin n → Bool) → ℝ → ℝ} {a : ℝ} {x : Fin n → Bool}
    (h : ∀ t, p x t ≤ a) : rejectProb p a x = 1 := by
  have := isProbabilityMeasure_drawLaw
  have : {t | p x t ≤ a} = Set.univ := Set.eq_univ_of_forall h
  rw [rejectProb, this, probReal_univ]

/-- For randomized tests the uniform component alone rejects with probability at least
`(1 - 2 w) a` at every level `a` in `[0,1]`. -/
lemma le_rejectProb_random (d : ℝ) (Q : (Fin n → Bool) → ℝ) (x : Fin n → Bool) {a : ℝ}
    (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    (1 - 2 * wgt n) * a ≤ rejectProb (comboP false d Q) a x := by
  have := isProbabilityMeasure_drawLaw
  have hw := one_sub_two_wgt_pos n
  have hw' := wgt_pos n
  set s := (1 - 2 * wgt n) * a
  have hs0 : 0 ≤ s := mul_nonneg hw.le h0
  have hs1 : s ≤ 1 := by nlinarith
  have hsub : Set.Icc 0 s ⊆ {t | comboP false d Q x t ≤ a} := fun t ht => by
    refine (comboP_le_score false d Q x t).trans ?_
    rw [div_le_iff₀ hw, mul_comm]
    simp only [scoreP, Bool.false_eq_true, ite_false]
    exact max_le hs0 ((min_le_right _ _).trans ht.2)
  calc s = (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Icc 0 s) := by
        rw [measureReal_restrict_apply measurableSet_Icc,
          Set.inter_eq_left.2 (Set.Icc_subset_Icc_right hs1)]
        simp [hs0]
    _ ≤ _ := measureReal_mono hsub

/-- **Validity of the combined p-value** for the risk-averse null, by the union bound. -/
theorem isTypedPValue_comboP_aux (h0 : 0 < d) (h1 : d < 1) (det : Bool) (Q : (Fin n → Bool) → ℝ)
    (hQ : ∀ x, 0 < Q x) (hQ1 : ∑ x, Q x = 1) :
    IsTypedPValue det (monotoneNull d n) (comboP det d Q) := by
  classical
  have := isProbabilityMeasure_drawLaw
  have hw := one_sub_two_wgt_pos n
  have hw' := wgt_pos n
  refine ⟨fun x t => ⟨?_, min_le_left _ _⟩, fun x => ?_, ?_, ?_⟩
  · refine le_min zero_le_one (le_min ?_ (le_min ?_ ?_))
    · exact div_nonneg (tailP_nonneg h0.le h1.le x) hw'.le
    · exact div_nonneg (le_min zero_le_one
        (div_nonneg (supLikelihood_monotoneNull_pos h0 h1 x).le (hQ x).le)) hw'.le
    · exact div_nonneg (scoreP_nonneg det x t) hw.le
  · unfold comboP
    have := measurable_scoreP det x
    fun_prop
  · rintro rfl x t t'
    simp [comboP, scoreP]
  · intro P hP v hv0 hv1
    have hW := isWordLaw_of_mem_monotoneNull h0 h1 hP
    rcases hv1.eq_or_lt with rfl | hv1
    · calc _ ≤ ∑ x, P x := Finset.sum_le_sum fun x _ =>
            mul_le_of_le_one_right (hW.1 x) (rejectProb_le_one _ _ x)
        _ = 1 := hW.2
    set s := (1 - 2 * wgt n) * v
    have hs0 : 0 ≤ s := mul_nonneg hw.le hv0
    set r : (Fin n → Bool) → ℝ := fun x =>
      if det = true then (if markerP x ≤ s then 1 else 0) else s with hr
    have hr0 : ∀ x, 0 ≤ r x := fun x => by
      simp only [hr]
      split_ifs
      exacts [zero_le_one, le_rfl, hs0]
    have hrs : ∑ x, P x * r x ≤ s := by
      cases det
      · simp only [hr, Bool.false_eq_true, ite_false]
        rw [← Finset.sum_mul, hW.2, one_mul]
      · simpa only [hr, ite_true] using markerP_valid h0 h1 hP hs0
    have hbound : ∀ x, rejectProb (comboP det d Q) v x ≤
        (if tailP d x ≤ wgt n * v then 1 else 0) + (if codeP d Q x ≤ wgt n * v then 1 else 0) +
          r x := by
      intro x
      by_cases hT : tailP d x ≤ wgt n * v
      · rw [ite_eq_left hT]
        have h2 : (0 : ℝ) ≤ if codeP d Q x ≤ wgt n * v then 1 else 0 := by split_ifs <;> norm_num
        linarith [rejectProb_le_one (comboP det d Q) v x, hr0 x]
      by_cases hC : codeP d Q x ≤ wgt n * v
      · rw [ite_eq_left hC, ite_eq_right hT]
        linarith [rejectProb_le_one (comboP det d Q) v x, hr0 x]
      rw [ite_eq_right hT, ite_eq_right hC, zero_add, zero_add]
      have hset : ∀ t, comboP det d Q x t ≤ v → scoreP det x t ≤ s := fun t ht => by
        rcases min_le_iff.1 ht with h | h
        · linarith
        rcases min_le_iff.1 h with h | h
        · rw [div_le_iff₀ hw', mul_comm] at h; exact absurd h hT
        rcases min_le_iff.1 h with h | h
        · rw [div_le_iff₀ hw', mul_comm] at h; exact absurd h hC
        · rwa [div_le_iff₀ hw, mul_comm] at h
      cases det
      · simp only [hr, Bool.false_eq_true, ite_false]
        calc rejectProb (comboP false d Q) v x
            ≤ (volume.restrict (Set.Icc (0 : ℝ) 1)).real {t | min 1 t ≤ s} :=
              measureReal_mono fun t ht => by
                have := hset t ht
                simp only [scoreP, Bool.false_eq_true, ite_false] at this
                exact (le_max_right _ _).trans this
          _ ≤ volume.real (Set.Icc 0 s) := by
              rw [measureReal_restrict_apply (measurableSet_le (by fun_prop) measurable_const)]
              refine measureReal_mono (fun t ht => ⟨ht.2.1, ?_⟩) (by simp)
              have h4 : min 1 t ≤ s := ht.1
              rwa [min_eq_right ht.2.2] at h4
          _ = s := by simp [hs0]
      · simp only [hr, ite_true]
        by_cases hM : markerP x ≤ s
        · rw [ite_eq_left hM]; exact rejectProb_le_one _ _ _
        · have : {t | comboP true d Q x t ≤ v} = ∅ :=
            Set.eq_empty_of_forall_notMem fun t ht => hM (by simpa [scoreP] using hset t ht)
          rw [rejectProb, this, ite_eq_right hM]; simp
    calc ∑ x, P x * rejectProb (comboP det d Q) v x
        ≤ ∑ x, (P x * (if tailP d x ≤ wgt n * v then 1 else 0) +
            P x * (if codeP d Q x ≤ wgt n * v then 1 else 0) + P x * r x) :=
          Finset.sum_le_sum fun x _ => by
            rw [← mul_add, ← mul_add]; exact mul_le_mul_of_nonneg_left (hbound x) (hW.1 x)
      _ ≤ wgt n * v + wgt n * v + s := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          exact add_le_add (add_le_add (tailP_valid h0 h1 hP (by positivity))
            (codeP_valid h0 h1 hQ hQ1 hP (by positivity))) hrs
      _ = v := by ring

end Marker

end

end OnePriceHistoryVersusEveryRisk
