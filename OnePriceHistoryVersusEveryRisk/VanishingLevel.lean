/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.ThreePoints

/-!
# Vanishing levels and randomized tests

In both cases the cost is an increasing affine function of the mass above the cutoff `z`. For
`0 < z < q < 1` the possible values of that mass over `ℱ(q,H)` are the weights in `weightSet z q H`.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {det : Bool} {α z q H : ℝ} {ν : Measure ℝ}

/-- Between `u` and `v` the graph of `h` lies on or above its chord. -/
lemma chord_le {u v x : ℝ} (hu : 0 ≤ u) (hux : u ≤ x) (hxv : x ≤ v) (hv : v ≤ 1) :
    (v - x) * Real.binEntropy u + (x - u) * Real.binEntropy v ≤ (v - u) * Real.binEntropy x := by
  rcases (hux.trans hxv).eq_or_lt with rfl | huv
  · have : x = u := le_antisymm hxv hux
    subst this; simp
  have hvu : 0 < v - u := by linarith
  have h := Real.strictConcave_binEntropy.concaveOn.2
    (show u ∈ Set.Icc (0 : ℝ) 1 from ⟨hu, by linarith⟩)
    (show v ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, hv⟩)
    (div_nonneg (sub_nonneg.2 hxv) hvu.le) (div_nonneg (sub_nonneg.2 hux) hvu.le)
    (by field_simp; ring)
  have e : ((v - x) / (v - u)) • u + ((x - u) / (v - u)) • v = x := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e] at h
  simp only [smul_eq_mul] at h
  have h2 := mul_le_mul_of_nonneg_left h hvu.le
  refine le_trans (le_of_eq ?_) h2
  field_simp

/-- Moving two atoms of `[0,1]` towards each other, with the same weights and the same mean, does not
decrease the entropy integral. -/
lemma entropy_le_of_spread {u z z' v w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hu : 0 ≤ u) (huz : u ≤ z)
    (hzz : z ≤ z') (hzv : z' ≤ v) (hv : v ≤ 1)
    (hm : (1 - w) * u + w * v = (1 - w) * z + w * z') :
    (1 - w) * Real.binEntropy u + w * Real.binEntropy v ≤
      (1 - w) * Real.binEntropy z + w * Real.binEntropy z' := by
  rcases (huz.trans (hzz.trans hzv)).eq_or_lt with rfl | huv
  · have e1 : z = u := le_antisymm (hzz.trans hzv) huz
    have e2 : z' = u := le_antisymm hzv (huz.trans hzz)
    rw [e1, e2]
  have h1 := mul_le_mul_of_nonneg_left (chord_le hu huz (hzz.trans hzv) hv) (sub_nonneg.2 hw1)
  have h2 := mul_le_mul_of_nonneg_left (chord_le hu (huz.trans hzz) hzv hv) hw0
  have hvu : 0 < v - u := by linarith
  refine le_of_mul_le_mul_left ?_ hvu
  have e : (v - u) * ((1 - w) * Real.binEntropy u + w * Real.binEntropy v) =
      (1 - w) * ((v - z) * Real.binEntropy u + (z - u) * Real.binEntropy v) +
        w * ((v - z') * Real.binEntropy u + (z' - u) * Real.binEntropy v) := by
    linear_combination (Real.binEntropy v - Real.binEntropy u) * hm
  rw [e]
  linarith

/-- For `0 < z < q < 1`, the mass above `z` of every measure in `ℱ(q,H)` lies in `weightSet z q H`. -/
lemma mass_mem_weightSet (hz0 : 0 < z) (hzq : z < q) (hq1 : q < 1) (hν : Feasible q H ν) :
    ν.real (Set.Ioc z 1) ∈ weightSet z q H := by
  have hz1 : z < 1 := hzq.trans hq1
  obtain ⟨u₁, u₂, h1, h2, h3, h4, -, h6, h7⟩ := exists_three_points hz0 hz1.le hν
  have hp := hν.1
  have hs := mass_cells hν.2.1 hz0.le hz1.le
  have hw0 : 0 ≤ ν.real {0} := measureReal_nonneg
  have hw1 : 0 ≤ ν.real (Set.Ioc 0 z) := measureReal_nonneg
  have hw2 : 0 ≤ ν.real (Set.Ioc z 1) := measureReal_nonneg
  have hw3 : ν.real (Set.Ioc z 1) ≤ 1 := measureReal_le_one
  generalize ν.real (Set.Ioc z 1) = w at *
  generalize ν.real (Set.Ioc 0 z) = w₁ at *
  generalize ν.real {0} = w₀ at *
  have hwpos : 0 < w := by
    refine lt_of_le_of_ne hw2 fun h => ?_
    rw [← h] at h6 hs
    nlinarith
  have hlow : q - z ≤ w * (1 - z) := by nlinarith
  refine ⟨by rw [div_le_iff₀ (by linarith)]; exact hlow, hw3, ?_⟩
  have ew : w * ((q - z) / w) = q - z := by field_simp
  have hz'1 : z + (q - z) / w ≤ 1 := by
    have : (q - z) / w ≤ 1 - z := by rw [div_le_iff₀ hwpos]; linarith
    linarith
  have hz' : z ≤ z + (q - z) / w := by
    have := div_pos (sub_pos.2 hzq) hwpos
    linarith
  -- the mass on `[0,z]` is moved to its mean
  obtain ⟨u, hu0, huz, hum, hue⟩ : ∃ u, 0 ≤ u ∧ u ≤ z ∧ w₁ * u₁ = (1 - w) * u ∧
      w₁ * Real.binEntropy u₁ ≤ (1 - w) * Real.binEntropy u := by
    rcases hw3.eq_or_lt with hw | hw
    · have : w₁ = 0 := by linarith
      exact ⟨z, hz0.le, le_rfl, by rw [this, hw]; ring, by rw [this, hw]; simp⟩
    have hd : 0 < 1 - w := by linarith
    have hr0 : 0 ≤ w₁ / (1 - w) := by positivity
    have hr1 : w₁ / (1 - w) ≤ 1 := (div_le_one hd).2 (by linarith)
    have hle : w₁ / (1 - w) * u₁ ≤ u₁ := mul_le_of_le_one_left h1.le hr1
    refine ⟨w₁ / (1 - w) * u₁, by positivity, by linarith, by field_simp, ?_⟩
    have h := chord_le le_rfl (by positivity : 0 ≤ w₁ / (1 - w) * u₁) hle (h2.trans hz1.le)
    simp only [Real.binEntropy_zero, mul_zero, zero_add, sub_zero] at h
    have h' : w₁ / (1 - w) * Real.binEntropy u₁ ≤ Real.binEntropy (w₁ / (1 - w) * u₁) := by
      refine le_of_mul_le_mul_left ?_ h1
      linarith
    have h'' := mul_le_mul_of_nonneg_left h' hd.le
    refine le_trans (le_of_eq ?_) h''
    field_simp
  have hzu : z + (q - z) / w ≤ u₂ := by
    refine le_of_mul_le_mul_left ?_ hwpos
    nlinarith
  refine h7.trans (le_trans (add_le_add_left hue _) ?_)
  exact entropy_le_of_spread hwpos.le hw3 hu0 huz hz' hzu h4 (by linarith)

/-- For `0 < z < q < 1` and `w` in `weightSet z q H`, the masses `1 - w` at `z` and `w` at
`z + (q - z)/w` give a measure in `ℱ(q,H)` of cost `α + (1 - α) w`. -/
lemma exists_of_mem_weightSet (hz0 : 0 < z) (hzq : z < q) (hq1 : q < 1) {w : ℝ}
    (hw : w ∈ weightSet z q H) :
    ∃ ν, Feasible q H ν ∧ ∫ u, cost det α z u ∂ν = α + (1 - α) * w := by
  obtain ⟨h1, h2, h3⟩ := hw
  have hz1 : z < 1 := hzq.trans hq1
  have hw0 : 0 < w := (div_pos (by linarith) (by linarith)).trans_le h1
  rw [div_le_iff₀ (by linarith)] at h1
  have hz' : z < z + (q - z) / w := by
    have := div_pos (sub_pos.2 hzq) hw0
    linarith
  have hz'1 : z + (q - z) / w ≤ 1 := by
    have : (q - z) / w ≤ 1 - z := by rw [div_le_iff₀ hw0]; linarith
    linarith
  refine ⟨pointMix (1 - w) w 0 z (z + (q - z) / w) 0, feasible_pointMix (by linarith) hw0.le le_rfl
    (by ring) ⟨hz0.le, hz1.le⟩ ⟨by linarith, hz'1⟩ (by simp) (by field_simp; ring)
    (by linarith), ?_⟩
  rw [integral_pointMix (by linarith) hw0.le le_rfl]
  have e1 : cost det α z z = α := by simp [cost, hz0.ne']
  have e2 : cost det α z (z + (q - z) / w) = 1 := by rw [cost, ite_eq_left hz']
  rw [e1, e2]; ring

/-- For `z < q < 1` and `H ≤ h(q)` the set `weightSet z q H` has a smallest element. -/
lemma exists_isLeast_weightSet (hzq : z < q) (hq1 : q < 1)
    (hH1 : H ≤ Real.binEntropy q) : ∃ w, IsLeast (weightSet z q H) w := by
  have hl : 0 < (q - z) / (1 - z) := div_pos (by linarith) (by linarith)
  have hl1 : (q - z) / (1 - z) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hbin := Real.binEntropy_continuous
  have hc : ContinuousOn (fun w : ℝ => (1 - w) * Real.binEntropy z +
      w * Real.binEntropy (z + (q - z) / w)) (Set.Icc ((q - z) / (1 - z)) 1) := by
    refine ContinuousOn.add (by fun_prop) (continuousOn_id.mul (hbin.comp_continuousOn ?_))
    exact continuousOn_const.add (continuousOn_const.div continuousOn_id fun w hw =>
      (hl.trans_le hw.1).ne')
  have hcl := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := H))
  have hcomp : IsCompact (weightSet z q H) := by
    have e : weightSet z q H = Set.Icc ((q - z) / (1 - z)) 1 ∩
        (fun w : ℝ => (1 - w) * Real.binEntropy z + w * Real.binEntropy (z + (q - z) / w)) ⁻¹'
          Set.Ici H := by
      ext w; exact and_assoc.symm
    rw [e]
    exact isCompact_Icc.of_isClosed_subset hcl Set.inter_subset_left
  refine hcomp.exists_isLeast ⟨1, hl1, le_rfl, ?_⟩
  simpa using hH1

/-- Let `0 ≤ α < 1`, `0 < z < q < 1` and `H ≤ h(q)`. For randomized tests, and for deterministic tests
if `α = 0`, the minimum over `ℱ(q,H)` is `α + (1 - α) w`, where `w` is the smallest element of
`weightSet z q H`. -/
lemma mixValue_eq_of_isLeast (hα0 : 0 ≤ α) (hα1 : α < 1) (hdet : det = false ∨ α = 0)
    (hz0 : 0 < z) (hzq : z < q) (hq1 : q < 1) (hH1 : H ≤ Real.binEntropy q) {w : ℝ}
    (hw : IsLeast (weightSet z q H) w) : mixValue det α z q H = α + (1 - α) * w := by
  have hz1 : z ≤ 1 := (hzq.trans hq1).le
  refine le_antisymm ?_ (le_mixValue (hz0.trans hzq).le hq1.le hH1 fun ν hν => ?_)
  · obtain ⟨ν, hν, he⟩ := exists_of_mem_weightSet (det := det) (α := α) hz0 hzq hq1 hw.1
    exact he ▸ mixValue_le hα0 hν
  · have hp := hν.1
    have h := hw.2 (mass_mem_weightSet hz0 hzq hq1 hν)
    have hs := mass_cells hν.2.1 hz0.le hz1
    have hc : cost det α z 0 = α := by rcases hdet with h | h <;> simp [cost, h, hz0.le]
    rw [integral_cost_cells hν.2.1 hα0 hα1.le hz0.le hz1, hc]
    nlinarith

lemma mixValue_eq_level (hα0 : 0 ≤ α) (hα1 : α < 1) (hdet : det = false ∨ α = 0)
    (hz0 : 0 < z) (hz1 : z ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) (hqz : q ≤ z)
    (hH1 : H ≤ Real.binEntropy q) : mixValue det α z q H = α := by
  have hc : cost det α z 0 = α := by rcases hdet with h | h <;> simp [cost, h, hz0.le]
  refine le_antisymm ?_ (le_mixValue hq0.le hq1.le hH1 fun ν hν => ?_)
  · refine (mixValue_le hα0 (feasible_dirac hq0.le hq1.le hH1)).trans (le_of_eq ?_)
    rw [integral_dirac]
    simp [cost, hqz.not_gt, hq0.ne']
  · have hp := hν.1
    have hs := mass_cells hν.2.1 hz0.le hz1
    have h2 : 0 ≤ ν.real (Set.Ioc z 1) := measureReal_nonneg
    rw [integral_cost_cells hν.2.1 hα0 hα1.le hz0.le hz1, hc]
    nlinarith

/-- Formula (5): the value at vanishing levels. -/
theorem vanishing_level_proof (det : Bool) (z q H : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hH0 : 0 ≤ H) (hH1 : H ≤ Real.binEntropy q) :
    (q ≤ z → mixValue det 0 z q H = 0) ∧
      (z < q → IsLeast (weightSet z q H) (mixValue det 0 z q H)) := by
  refine ⟨fun h => mixValue_eq_level le_rfl one_pos (Or.inr rfl) hz0 hz1 hq0 hq1 h hH1, fun h => ?_⟩
  obtain ⟨w, hw⟩ := exists_isLeast_weightSet h hq1 hH1
  rw [mixValue_eq_of_isLeast le_rfl one_pos (Or.inr rfl) hz0 h hq1 hH1 hw]
  simpa using hw

/-- The value of randomized tests at a positive limiting level. -/
theorem positive_level_randomized_proof (d α : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (hα0 : 0 < α)
    (hα1 : α < 1) :
    (∀ (a : ℕ → ℝ) (c : ℝ≥0∞), Levels a α c → cutoff d c = d) ∧
      ∀ q H : ℝ, 0 < q → q < 1 → 0 ≤ H → H ≤ Real.binEntropy q →
        (q ≤ d → mixValue false α d q H = α) ∧
        (d < q → ∃ w, IsLeast (weightSet d q H) w ∧
          mixValue false α d q H = α + (1 - α) * w) := by
  refine ⟨fun a c ha => by rw [exponent_eq_zero ha hα0, cutoff_zero hd0 hd1],
    fun q H hq0 hq1 hH0 hH1 => ⟨fun h => mixValue_eq_level hα0.le hα1 (Or.inl rfl) hd0 hd1.le hq0 hq1
      h hH1, fun h => ?_⟩⟩
  obtain ⟨w, hw⟩ := exists_isLeast_weightSet h hq1 hH1
  exact ⟨w, hw, mixValue_eq_of_isLeast hα0.le hα1 (Or.inl rfl) hd0 h hq1 hH1 hw⟩

/-- For `z = 1/4` and `q = 1/2` the value at vanishing levels is `1/3` at entropy rate `0`. -/
lemma mixValue_quarter_half_zero (det : Bool) : mixValue det 0 (1 / 4) (1 / 2) 0 = 1 / 3 := by
  have h : IsLeast (weightSet (1 / 4) (1 / 2) 0) (1 / 3) := by
    refine ⟨⟨by norm_num, by norm_num, ?_⟩, fun w hw => ?_⟩
    · have := Real.binEntropy_nonneg (p := 1 / 4) (by norm_num) (by norm_num)
      norm_num
      linarith
    · have := hw.1; norm_num at this; linarith
  rw [mixValue_eq_of_isLeast le_rfl one_pos (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num)
    (Real.binEntropy_nonneg (by norm_num) (by norm_num)) h]
  ring

/-- For `z = 1/4` and `q = 1/2` the value at vanishing levels is `1/2` at entropy rate `h(1/4)`. -/
lemma mixValue_quarter_half (det : Bool) :
    mixValue det 0 (1 / 4) (1 / 2) (Real.binEntropy (1 / 4)) = 1 / 2 := by
  have e : Real.binEntropy (3 / 4) = Real.binEntropy (1 / 4) := by
    rw [← Real.binEntropy_one_sub]; norm_num
  have h : IsLeast (weightSet (1 / 4) (1 / 2) (Real.binEntropy (1 / 4))) (1 / 2) := by
    refine ⟨⟨by norm_num, by norm_num, ?_⟩, fun w hw => ?_⟩
    · have : (1 / 4 + (1 / 2 - 1 / 4) / (1 / 2) : ℝ) = 3 / 4 := by norm_num
      rw [this, e]; linarith
    · obtain ⟨h1, h2, h3⟩ := hw
      by_contra! hlt
      norm_num at h1
      have hw0 : 0 < w := by linarith
      have h4 : 3 / 4 < 1 / 4 + (1 / 2 - 1 / 4) / w := by
        have : 1 / 2 < (1 / 2 - 1 / 4) / w := by rw [lt_div_iff₀ hw0]; linarith
        linarith
      have h5 : 1 / 4 + (1 / 2 - 1 / 4) / w ≤ 1 := by
        have : (1 / 2 - 1 / 4) / w ≤ 3 / 4 := by rw [div_le_iff₀ hw0]; linarith
        linarith
      have h6 := Real.binEntropy_strictAntiOn (a := 3 / 4) (by constructor <;> norm_num)
        (show 1 / 4 + (1 / 2 - 1 / 4) / w ∈ Set.Icc (2⁻¹ : ℝ) 1 from ⟨by linarith, h5⟩) h4
      rw [e] at h6
      nlinarith
  have hle : Real.binEntropy (1 / 4) ≤ Real.binEntropy (1 / 2) := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
    exact Real.binEntropy_le_log_two
  rw [mixValue_eq_of_isLeast le_rfl one_pos (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num)
    hle h]
  ring

end

end OnePriceHistoryVersusEveryRisk
