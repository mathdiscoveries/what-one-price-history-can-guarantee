/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.DetRule

/-!
# Three frequencies are necessary

Consider deterministic tests with `0 < d < α < 1`. In the open triangle the dual certificate touches
the cost only at `0`, `d` and `v_*`, so a minimizer is supported there, and its weights are the barycentric coordinates of `(q,H)`.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {d α q H v : ℝ} {ν : Measure ℝ}

/-- A nonconstant affine function that is nonnegative on a set is positive on its interior. -/
lemma pos_of_mem_interior {T : Set (ℝ × ℝ)} {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (h : ∀ p ∈ T, 0 ≤ a * p.1 + b * p.2 + c) {p : ℝ × ℝ} (hp : p ∈ interior T) :
    0 < a * p.1 + b * p.2 + c := by
  have hc : Tendsto (fun t : ℝ => (p.1 - t * a, p.2 - t * b)) (𝓝[>] 0) (𝓝 p) := by
    have h1 : Continuous fun t : ℝ => (p.1 - t * a, p.2 - t * b) := by fun_prop
    have h2 := h1.tendsto 0
    simp only [zero_mul, sub_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((hc.eventually (mem_interior_iff_mem_nhds.1 hp)).and
    self_mem_nhdsWithin).exists
  have h3 := h _ ht
  have ht0' : (0 : ℝ) < t := ht0
  have h4 : 0 < a * a + b * b := by
    rcases hab with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg b]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg a]
  simp only at h3
  nlinarith [mul_pos ht0' h4]

/-- Points of the open triangle are convex combinations of the vertices with positive weights. -/
lemma exists_pos_weights (h0 : 0 < d) (hv : d < v) (h1 : v ≤ 1)
    (h : (q, H) ∈ interior (entropyTriangle d v)) :
    ∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧ w₁ * d + w₂ * v = q ∧
      w₁ * Real.binEntropy d + w₂ * Real.binEntropy v = H := by
  have hD := triangle_det_pos h0 hv h1
  have hv0 := h0.trans hv
  obtain ⟨w₀, w₁, w₂, a0, a1, a2, hs, hq, hH⟩ := mem_entropyTriangle_iff.1 (interior_subset h)
  have hw := triangle_weights h0 hv h1 hq hH
  have key : ∀ p ∈ entropyTriangle d v,
      0 ≤ v * p.2 - p.1 * Real.binEntropy v ∧ 0 ≤ p.1 * Real.binEntropy d - d * p.2 ∧
        (v * p.2 - p.1 * Real.binEntropy v) + (p.1 * Real.binEntropy d - d * p.2) ≤
          v * Real.binEntropy d - d * Real.binEntropy v := by
    rintro ⟨x, y⟩ hp
    obtain ⟨b₀, b₁, b₂, c0, c1, c2, ks, kq, kH⟩ := mem_entropyTriangle_iff.1 hp
    obtain ⟨e1, e2⟩ := triangle_weights h0 hv h1 kq kH
    rw [eq_div_iff hD.ne'] at e1 e2
    simp only
    rw [← e1, ← e2]
    refine ⟨by positivity, by positivity, ?_⟩
    nlinarith
  have p1 := pos_of_mem_interior (a := -Real.binEntropy v) (b := v) (c := 0) (Or.inr hv0.ne')
    (fun p hp => by linarith [(key p hp).1]) h
  have p2 := pos_of_mem_interior (a := Real.binEntropy d) (b := -d) (c := 0)
    (Or.inr (neg_ne_zero.2 h0.ne')) (fun p hp => by linarith [(key p hp).2.1]) h
  have p0 := pos_of_mem_interior (a := Real.binEntropy v - Real.binEntropy d) (b := d - v)
    (c := v * Real.binEntropy d - d * Real.binEntropy v) (Or.inr (sub_ne_zero.2 hv.ne))
    (fun p hp => by linarith [(key p hp).2.2]) h
  simp only at p0 p1 p2
  have q1 : 0 < w₁ := by rw [hw.1]; exact div_pos (by linarith) hD
  have q2 : 0 < w₂ := by rw [hw.2]; exact div_pos (by linarith) hD
  refine ⟨w₀, w₁, w₂, ?_, q1, q2, hs, hq, hH⟩
  have e : w₀ * (v * Real.binEntropy d - d * Real.binEntropy v) =
      (Real.binEntropy v - Real.binEntropy d) * q + (d - v) * H +
        (v * Real.binEntropy d - d * Real.binEntropy v) := by
    have : w₀ = 1 - w₁ - w₂ := by linarith
    rw [this, ← hq, ← hH]; ring
  by_contra! hneg
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hneg (neg_nonpos.2 hD.le)]

/-- The open triangle is not empty: it contains the centroid. -/
lemma interior_entropyTriangle_nonempty (h0 : 0 < d) (hv : d < v) (h1 : v ≤ 1) :
    (interior (entropyTriangle d v)).Nonempty := by
  have hD := triangle_det_pos h0 hv h1
  let D := v * Real.binEntropy d - d * Real.binEntropy v
  let U : Set (ℝ × ℝ) := {p | 0 < v * p.2 - p.1 * Real.binEntropy v} ∩
    ({p | 0 < p.1 * Real.binEntropy d - d * p.2} ∩
      {p | (v * p.2 - p.1 * Real.binEntropy v) + (p.1 * Real.binEntropy d - d * p.2) < D})
  have o1 : IsOpen {p : ℝ × ℝ | 0 < v * p.2 - p.1 * Real.binEntropy v} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have o2 : IsOpen {p : ℝ × ℝ | 0 < p.1 * Real.binEntropy d - d * p.2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have o3 : IsOpen {p : ℝ × ℝ | (v * p.2 - p.1 * Real.binEntropy v) +
      (p.1 * Real.binEntropy d - d * p.2) < D} := isOpen_lt (by fun_prop) (by fun_prop)
  have hU : IsOpen U := o1.inter (o2.inter o3)
  have hsub : U ⊆ entropyTriangle d v := by
    rintro ⟨x, y⟩ ⟨u1, u2, u3⟩
    change 0 < v * y - x * Real.binEntropy v at u1
    change 0 < x * Real.binEntropy d - d * y at u2
    change (v * y - x * Real.binEntropy v) + (x * Real.binEntropy d - d * y) < D at u3
    have hD' : 0 < D := hD
    refine mem_entropyTriangle_iff.2 ⟨1 - ((v * y - x * Real.binEntropy v) +
      (x * Real.binEntropy d - d * y)) / D, (v * y - x * Real.binEntropy v) / D,
      (x * Real.binEntropy d - d * y) / D, ?_, by positivity, by positivity, by ring, ?_, ?_⟩
    · have := (div_le_one hD').2 u3.le
      linarith
    · have : (v * y - x * Real.binEntropy v) * d + (x * Real.binEntropy d - d * y) * v = x * D := by
        simp only [D]; ring
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, this, mul_div_cancel_right₀ _ hD'.ne']
    · have : (v * y - x * Real.binEntropy v) * Real.binEntropy d +
          (x * Real.binEntropy d - d * y) * Real.binEntropy v = y * D := by
        simp only [D]; ring
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, this, mul_div_cancel_right₀ _ hD'.ne']
  refine ⟨((d + v) / 3, (Real.binEntropy d + Real.binEntropy v) / 3),
    interior_maximal hsub hU ⟨?_, ?_, ?_⟩⟩
  · change 0 < v * ((Real.binEntropy d + Real.binEntropy v) / 3) - (d + v) / 3 * Real.binEntropy v
    linarith
  · change 0 < (d + v) / 3 * Real.binEntropy d - d * ((Real.binEntropy d + Real.binEntropy v) / 3)
    linarith
  · change v * ((Real.binEntropy d + Real.binEntropy v) / 3) - (d + v) / 3 * Real.binEntropy v +
      ((d + v) / 3 * Real.binEntropy d - d * ((Real.binEntropy d + Real.binEntropy v) / 3)) < D
    simp only [D]
    linarith

/-- The certificate of case 2 touches the cost on `[0,1]` only at `0`, `d` and `v`, if `τ(v) = α`
with `0 < d < v < 1`. -/
lemma contact_points {x : ℝ} (hd0 : 0 < d) (hv : d < v) (hv1 : v < 1) (hα : tau d v = α)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h : 0 + -(entropySlope v / intercept v) * x + 1 / intercept v * Real.binEntropy x =
      cost true α d x) : x = 0 ∨ x = d ∨ x = v := by
  have hL := intercept_pos (hd0.trans hv) hv1
  have e : 0 + -(entropySlope v / intercept v) * x + 1 / intercept v * Real.binEntropy x =
      (Real.binEntropy x - entropySlope v * x) / intercept v := by ring
  rw [e, div_eq_iff hL.ne'] at h
  rcases hx0.eq_or_lt with rfl | hx0'
  · exact Or.inl rfl
  rcases le_or_gt x d with hxd | hxd
  · refine Or.inr (Or.inl ?_)
    by_contra hne
    have h1 := gap_lt hd0 hv hv1 hx0 (lt_of_le_of_ne hxd hne)
    rw [cost_low hx0' hxd] at h
    rw [gap_eq_tau (d := d) (hd0.trans hv) hv1, hα] at h1
    exact h1.ne h
  · refine Or.inr (Or.inr ?_)
    by_contra hne
    have h1 := binEntropy_lt_tangent (hd0.trans hv) hv1 hx0 hx1 hne
    rw [cost_high hxd] at h
    linarith

/-- A measure supported on three distinct points is the mixture with the masses of these points. -/
lemma eq_pointMix_of_support [IsFiniteMeasure ν] {x₀ x₁ x₂ : ℝ} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂)
    (h12 : x₁ ≠ x₂) (h : ∀ᵐ x ∂ν, x = x₀ ∨ x = x₁ ∨ x = x₂) :
    ν = pointMix (ν.real {x₀}) (ν.real {x₁}) (ν.real {x₂}) x₀ x₁ x₂ := by
  have h1 : ν = ν.restrict (({x₀} ∪ {x₁}) ∪ {x₂}) := by
    refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
    filter_upwards [h] with x hx
    rcases hx with rfl | rfl | rfl <;> simp
  have d1 : Disjoint ({x₀} ∪ {x₁} : Set ℝ) {x₂} := by simp [h02, h12, eq_comm]
  have d2 : Disjoint ({x₀} : Set ℝ) {x₁} := by simp [h01]
  rw [Measure.restrict_union d1 (measurableSet_singleton _),
    Measure.restrict_union d2 (measurableSet_singleton _), Measure.restrict_singleton,
    Measure.restrict_singleton, Measure.restrict_singleton] at h1
  simp only [pointMix, ofReal_measureReal (measure_ne_top ν _)]
  exact h1

/-- In the open triangle the three-point mixture is the only minimizer. -/
lemma eq_pointMix_of_isMinimizer (hd0 : 0 < d) (hd1 : d < 1) (hα1 : α < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hH1 : H ≤ Real.binEntropy q) (hdα : d < α) (hvs : IsTopPoint d α v)
    {w₀ w₁ w₂ : ℝ} (h0 : 0 ≤ w₀) (h1 : 0 ≤ w₁) (h2 : 0 ≤ w₂) (hs : w₀ + w₁ + w₂ = 1)
    (hq : w₁ * d + w₂ * v = q) (hH : w₁ * Real.binEntropy d + w₂ * Real.binEntropy v = H)
    (hν : IsMinimizer true α d q H ν) : ν = pointMix w₀ w₁ w₂ 0 d v := by
  obtain ⟨hdv, hv1, hvα⟩ : d < v ∧ v < 1 ∧ tau d v = α := by
    rcases hvs with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd hdα h.not_gt
    · exact h
  have hα0 : 0 < α := hd0.trans hdα
  have hv0 := hd0.trans hdv
  have hL := intercept_pos hv0 hv1
  have hmin := isMinimizer_case_two hd0 hd1 hα0 hα1 hq0 hq1 hH1 hdα hvs h0 h1 h2 hs hq hH
  obtain ⟨⟨hp, hsupp, hm, hent⟩, hval⟩ := hν
  have hcost : ∫ u, cost true α d u ∂ν = w₁ * α + w₂ := by
    rw [hval, ← hmin.2, integral_pointMix h0 h1 h2, cost_zero hd0.le, cost_low hd0 le_rfl,
      cost_high hdv]
    ring
  have hg := gap_eq_tau (d := d) hv0 hv1
  rw [hvα] at hg
  have hvt := binEntropy_eq_intercept v
  -- the value of the certificate at `(q,H)`
  have hcert : -(entropySlope v / intercept v) * q + 1 / intercept v * H = w₁ * α + w₂ := by
    have hg' : Real.binEntropy d = α * intercept v + entropySlope v * d := by linarith
    rw [← hq, ← hH, hg', hvt]
    field_simp
    ring
  let g : ℝ → ℝ := fun x => cost true α d x -
    (0 + -(entropySlope v / intercept v) * x + 1 / intercept v * Real.binEntropy x)
  have i1 : Integrable (cost true α d) ν := integrable_cost hα0.le hα1.le
  have i2 : Integrable (fun x => 0 + -(entropySlope v / intercept v) * x) ν :=
    integrable_of_continuous hsupp (by fun_prop)
  have i3 : Integrable (fun x => 1 / intercept v * Real.binEntropy x) ν :=
    integrable_of_continuous hsupp (by fun_prop)
  have i4 : Integrable (fun x => 0 + -(entropySlope v / intercept v) * x +
      1 / intercept v * Real.binEntropy x) ν := i2.add i3
  have hgi : ∫ x, g x ∂ν = w₁ * α + w₂ - (-(entropySlope v / intercept v) * q +
      1 / intercept v * ∫ x, Real.binEntropy x ∂ν) := by
    simp only [g]
    rw [integral_sub i1 i4, integral_add i2 i3, hcost]
    simp only [zero_add]
    rw [integral_const_mul, integral_const_mul, hm]
  have hg0 : 0 ≤ᵐ[ν] g := (ae_mem_Icc hsupp).mono fun x hx =>
    sub_nonneg.2 (certificate_top hd0 hdv hv1 hvα.le hx.1 hx.2)
  have hl : 0 < 1 / intercept v := by positivity
  have hg1 : 0 ≤ ∫ x, g x ∂ν := integral_nonneg_of_ae hg0
  have hentH : ∫ x, Real.binEntropy x ∂ν = H := by
    refine le_antisymm ?_ hent
    refine le_of_mul_le_mul_left ?_ hl
    linarith
  have hgz : ∫ x, g x ∂ν = 0 := by rw [hgi, hentH, hcert]; ring
  have hae := (integral_eq_zero_iff_of_nonneg_ae hg0 (i1.sub i4)).1 hgz
  have hsup : ∀ᵐ x ∂ν, x = 0 ∨ x = d ∨ x = v := by
    filter_upwards [hae, ae_mem_Icc hsupp] with x hx hx2
    exact contact_points hd0 hdv hv1 hvα hx2.1 hx2.2 (sub_eq_zero.1 hx).symm
  have hν := eq_pointMix_of_support hd0.ne hv0.ne hdv.ne hsup
  have n0 : 0 ≤ ν.real {0} := measureReal_nonneg
  have n1 : 0 ≤ ν.real {d} := measureReal_nonneg
  have n2 : 0 ≤ ν.real {v} := measureReal_nonneg
  generalize ν.real {0} = a₀ at *
  generalize ν.real {d} = a₁ at *
  generalize ν.real {v} = a₂ at *
  subst hν
  rw [integral_pointMix n0 n1 n2 _ _ _ fun u => u] at hm
  rw [integral_pointMix n0 n1 n2] at hentH
  have hmass : a₀ + a₁ + a₂ = 1 := by
    have := integral_pointMix n0 n1 n2 0 d v fun _ => 1
    simpa using this.symm
  simp only [mul_zero, zero_add, Real.binEntropy_zero] at hm hentH
  obtain ⟨e1, e2⟩ := triangle_weights hd0 hdv hv1.le hq hH
  obtain ⟨f1, f2⟩ := triangle_weights hd0 hdv hv1.le hm hentH
  have g1 : a₁ = w₁ := f1.trans e1.symm
  have g2 : a₂ = w₂ := f2.trans e2.symm
  have g0 : a₀ = w₀ := by linarith
  rw [g0, g1, g2]

/-- In the open triangle the unique minimizer has three atoms. -/
theorem three_frequencies_necessary_proof (d α vs : ℝ) (hd0 : 0 < d) (hdα : d < α) (hα1 : α < 1)
    (hvs : IsTopPoint d α vs) :
    (interior (entropyTriangle d vs)).Nonempty ∧
      ∀ q H : ℝ, (q, H) ∈ interior (entropyTriangle d vs) →
        0 < q ∧ q < 1 ∧ 0 ≤ H ∧ H ≤ Real.binEntropy q ∧
        ∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          ∀ ν : Measure ℝ, IsMinimizer true α d q H ν ↔ ν = pointMix w₀ w₁ w₂ 0 d vs := by
  have hd1 : d < 1 := hdα.trans hα1
  have hα0 : 0 < α := hd0.trans hdα
  obtain ⟨hdv, hv1⟩ := topPoint_pos hd1 hvs
  have hv0 := hd0.trans hdv
  refine ⟨interior_entropyTriangle_nonempty hd0 hdv hv1, fun q H hQ => ?_⟩
  obtain ⟨w₀, w₁, w₂, h0, h1, h2, hs, hq, hH⟩ := exists_pos_weights hd0 hdv hv1 hQ
  have hq0 : 0 < q := by rw [← hq]; positivity
  have hq1 : q < 1 := by nlinarith
  have hd := Real.binEntropy_nonneg hd0.le hd1.le
  have hv := Real.binEntropy_nonneg hv0.le hv1
  have hH0 : 0 ≤ H := by rw [← hH]; positivity
  have hH1 : H ≤ Real.binEntropy q := by
    have t0 := binEntropy_le_tangent hq0 hq1 le_rfl zero_le_one
    have t1 := binEntropy_le_tangent hq0 hq1 hd0.le hd1.le
    have t2 := binEntropy_le_tangent hq0 hq1 hv0.le hv1
    rw [Real.binEntropy_zero] at t0
    have s0 := mul_le_mul_of_nonneg_left t0 h0.le
    have s1 := mul_le_mul_of_nonneg_left t1 h1.le
    have s2 := mul_le_mul_of_nonneg_left t2 h2.le
    have e : w₀ * (intercept q + entropySlope q * 0) + w₁ * (intercept q + entropySlope q * d) +
        w₂ * (intercept q + entropySlope q * vs) = Real.binEntropy q := by
      rw [binEntropy_eq_intercept q]
      linear_combination intercept q * hs + entropySlope q * hq
    linarith
  refine ⟨hq0, hq1, hH0, hH1, w₀, w₁, w₂, h0, h1, h2, hs, fun ν => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact eq_pointMix_of_isMinimizer hd0 hd1 hα1 hq0 hq1 hH1 hdα hvs h0.le h1.le h2.le hs hq hH h
  · rw [h]
    exact isMinimizer_case_two hd0 hd1 hα0 hα1 hq0 hq1 hH1 hdα hvs h0.le h1.le h2.le hs hq hH

end

end OnePriceHistoryVersusEveryRisk
