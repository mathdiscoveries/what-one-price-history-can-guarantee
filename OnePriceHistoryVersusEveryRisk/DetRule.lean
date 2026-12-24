/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.EntropyTriangle

/-!
# A minimizing mixture for deterministic tests

In each of the four cases a linear combination of `1`, `x` and the entropy `h(x)` lies below the cost on
`[0,1]`. This is a dual certificate, and the stated mixture attains it.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {d α q H vs : ℝ}

lemma cost_low {x : ℝ} (hx0 : 0 < x) (hx : x ≤ d) : cost true α d x = α := by
  simp [cost, hx.not_gt, hx0.ne']

lemma cost_high {x : ℝ} (hx : d < x) (det : Bool) : cost det α d x = 1 := by simp [cost, hx]

lemma cost_zero (hd0 : 0 ≤ d) : cost true α d 0 = 0 := by simp [cost, hd0]

/-- The certificate of cases 1 and 2: for `0 < d < v < 1` and `τ(v) ≤ α`, the line through the origin
that touches `1 - h/L(v)` at `v`. -/
lemma certificate_top {v x : ℝ} (hd0 : 0 < d) (hv : d < v) (hv1 : v < 1) (hα : tau d v ≤ α)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 + -(entropySlope v / intercept v) * x + 1 / intercept v * Real.binEntropy x ≤ cost true α d x := by
  have hL := intercept_pos (hd0.trans hv) hv1
  have e : 0 + -(entropySlope v / intercept v) * x + 1 / intercept v * Real.binEntropy x =
      (Real.binEntropy x - entropySlope v * x) / intercept v := by ring
  rw [e, div_le_iff₀ hL]
  rcases hx0.eq_or_lt with rfl | hx0'
  · rw [cost_zero hd0.le]; simp
  rcases le_or_gt x d with hxd | hxd
  · rw [cost_low hx0' hxd]
    have h1 := gap_le hd0 hv.le hv1 hx0 hxd
    rw [gap_eq_tau (d := d) (hd0.trans hv) hv1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hα hL.le)
  · rw [cost_high hxd]
    linarith [binEntropy_le_tangent (hd0.trans hv) hv1 hx0 hx1]

/-- The certificate of case 3: for `0 < u < 1`, the line through the origin that touches
`α - α h/L(u)` at `u`. -/
lemma certificate_low {u x : ℝ} (hd0 : 0 < d) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 + -(α * entropySlope u / intercept u) * x + α / intercept u * Real.binEntropy x ≤
      cost true α d x := by
  have hL := intercept_pos hu0 hu1
  have e : 0 + -(α * entropySlope u / intercept u) * x + α / intercept u * Real.binEntropy x =
      α * ((Real.binEntropy x - entropySlope u * x) / intercept u) := by ring
  rw [e]
  rcases hx0.eq_or_lt with rfl | hx0'
  · rw [cost_zero hd0.le]; simp
  have h1 : (Real.binEntropy x - entropySlope u * x) / intercept u ≤ 1 := by
    rw [div_le_one hL]
    linarith [binEntropy_le_tangent hu0 hu1 hx0 hx1]
  have h2 : α * ((Real.binEntropy x - entropySlope u * x) / intercept u) ≤ α :=
    mul_le_of_le_one_right hα0 h1
  rcases le_or_gt x d with hxd | hxd
  · rwa [cost_low hx0' hxd]
  · rw [cost_high hxd]; linarith

/-- The scale `λ` of the certificate of case 4 has a positive denominator. -/
lemma denominator_pos {v : ℝ} (hd0 : 0 < d) (hv : d < v) (hv1 : v < 1) :
    0 < intercept v + entropySlope v * d - Real.binEntropy d :=
  sub_pos.2 (binEntropy_lt_tangent (hd0.trans hv) hv1 hd0.le (hv.trans hv1).le hv.ne)

/-- The certificate of case 4: for `0 < d < v < 1` and `α ≤ τ(v)`, the tangent at `v` to `1 - λ h`,
with `λ` chosen so that the line touches `α - λ h` at `d`. -/
lemma certificate_high {v x : ℝ} (hd0 : 0 < d) (hv : d < v) (hv1 : v < 1) (hα1 : α < 1)
    (hα : α ≤ tau d v) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (1 - α) / (intercept v + entropySlope v * d - Real.binEntropy d) * intercept v +
        -((1 - α) / (intercept v + entropySlope v * d - Real.binEntropy d) * entropySlope v) * x +
        (1 - α) / (intercept v + entropySlope v * d - Real.binEntropy d) * Real.binEntropy x ≤
      cost true α d x := by
  have hv0 := hd0.trans hv
  have hD := denominator_pos hd0 hv hv1
  have hL := intercept_pos hv0 hv1
  have hgap := gap_eq_tau (d := d) hv0 hv1
  have hlam : (1 - α) / (intercept v + entropySlope v * d - Real.binEntropy d) *
      (intercept v + entropySlope v * d - Real.binEntropy d) = 1 - α := div_mul_cancel₀ _ hD.ne'
  have hlpos : 0 < (1 - α) / (intercept v + entropySlope v * d - Real.binEntropy d) :=
    div_pos (by linarith) hD
  generalize (1 - α) / (intercept v + entropySlope v * d - Real.binEntropy d) = l at *
  rcases hx0.eq_or_lt with rfl | hx0'
  · rw [cost_zero hd0.le]
    simp only [mul_zero, add_zero, Real.binEntropy_zero]
    have h1 : α * intercept v ≤ tau d v * intercept v := mul_le_mul_of_nonneg_right hα hL.le
    have h2 : (intercept v + entropySlope v * d - Real.binEntropy d) * (l * intercept v - 1) =
        tau d v * intercept v - α * intercept v := by
      rw [← hgap]; linear_combination intercept v * hlam
    have h3 : 0 ≤ l * intercept v - 1 := by
      by_contra! h
      have := mul_neg_of_pos_of_neg hD h
      linarith
    linarith
  rcases le_or_gt x d with hxd | hxd
  · rw [cost_low hx0' hxd]
    have h1 := mul_le_mul_of_nonneg_left (gap_le hd0 hv.le hv1 hx0 hxd) hlpos.le
    linarith
  · rw [cost_high hxd]
    have h1 := mul_le_mul_of_nonneg_left (binEntropy_le_tangent hv0 hv1 hx0 hx1) hlpos.le
    linarith

/-- A feasible three-point mixture whose cost equals the value of a certificate is a minimizer. -/
lemma isMinimizer_of_certificate {w₀ w₁ w₂ x₀ x₁ x₂ a b l : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hH1 : H ≤ Real.binEntropy q)
    (h0 : 0 ≤ w₀) (h1 : 0 ≤ w₁) (h2 : 0 ≤ w₂) (hs : w₀ + w₁ + w₂ = 1)
    (hx0 : x₀ ∈ Set.Icc (0 : ℝ) 1) (hx1 : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx2 : x₂ ∈ Set.Icc (0 : ℝ) 1)
    (hq : w₀ * x₀ + w₁ * x₁ + w₂ * x₂ = q)
    (hH : H ≤ w₀ * Real.binEntropy x₀ + w₁ * Real.binEntropy x₁ + w₂ * Real.binEntropy x₂)
    (hl : 0 ≤ l)
    (hc : ∀ x, 0 ≤ x → x ≤ 1 → a + b * x + l * Real.binEntropy x ≤ cost true α d x)
    (he : w₀ * cost true α d x₀ + w₁ * cost true α d x₁ + w₂ * cost true α d x₂ ≤
      a + b * q + l * H) :
    IsMinimizer true α d q H (pointMix w₀ w₁ w₂ x₀ x₁ x₂) := by
  have hf := feasible_pointMix h0 h1 h2 hs hx0 hx1 hx2 hq hH
  refine ⟨hf, mixValue_eq_of_certificate hα0 hα1 hq0 hq1 hH1 hf hl hc ?_⟩
  rwa [integral_pointMix h0 h1 h2]

lemma topPoint_pos (hd1 : d < 1) (hvs : IsTopPoint d α vs) : d < vs ∧ vs ≤ 1 := by
  rcases hvs with ⟨-, rfl⟩ | ⟨-, h1, h2, -⟩
  · exact ⟨hd1, le_rfl⟩
  · exact ⟨h1, h2.le⟩

/-- Outside case 1 the point `(q,H)` lies on or above the base of the triangle, and `q < v_*`. -/
lemma above_base (hd0 : 0 < d) (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H)
    (hH1 : H ≤ Real.binEntropy q) (hvs : IsTopPoint d α vs)
    (h : ¬ (d < α ∧ H ≤ q * Real.binEntropy vs / vs)) :
    q * Real.binEntropy vs / vs ≤ H ∧ q < vs := by
  rcases hvs with ⟨-, rfl⟩ | ⟨h1, h2, h3, -⟩
  · simpa using ⟨hH0, hq1⟩
  · have h4 : q * Real.binEntropy vs / vs < H := by
      by_contra! h5; exact h ⟨h1, h5⟩
    refine ⟨h4.le, ?_⟩
    by_contra! h5
    have h6 := ratio_anti (hd0.trans h2) h5 hq1.le
    have h7 := mul_le_mul_of_nonneg_left h6 hq0.le
    rw [mul_div_cancel₀ _ hq0.ne', ← mul_div_assoc] at h7
    linarith

/-- Case 1: the masses `1 - q/v` at `0` and `q/v` at `v` give a minimizer. -/
lemma isMinimizer_case_one {v : ℝ} (hd0 : 0 < d) (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hH1 : H ≤ Real.binEntropy q) (hdα : d < α) (hvs : IsTopPoint d α vs)
    (hv : max q vs ≤ v) (hv1 : v ≤ 1) (he : q * Real.binEntropy v / v = H) :
    IsMinimizer true α d q H (pointMix (1 - q / v) (q / v) 0 0 v 0) := by
  obtain ⟨hv1', hv2, hvα⟩ : d < vs ∧ vs < 1 ∧ tau d vs = α := by
    rcases hvs with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd hdα h.not_gt
    · exact h
  have hqv : q ≤ v := (le_max_left _ _).trans hv
  have hvv : vs ≤ v := (le_max_right _ _).trans hv
  have hv0 : 0 < v := hq0.trans_le hqv
  have hdv : d < v := hv1'.trans_le hvv
  have hr0 : 0 ≤ q / v := by positivity
  have hr1 : q / v ≤ 1 := (div_le_one hv0).2 hqv
  have key : ∀ b l : ℝ, 0 ≤ l →
      (∀ x, 0 ≤ x → x ≤ 1 → 0 + b * x + l * Real.binEntropy x ≤ cost true α d x) →
      q / v ≤ 0 + b * q + l * H →
      IsMinimizer true α d q H (pointMix (1 - q / v) (q / v) 0 0 v 0) := by
    intro b l hl hc h
    refine isMinimizer_of_certificate hα0.le hα1.le hq0.le hq1.le hH1 (by linarith) hr0 le_rfl
      (by ring) (by simp) ⟨hv0.le, hv1⟩ (by simp) (by field_simp; ring) (le_of_eq ?_) hl hc ?_
    · rw [← he]; simp only [Real.binEntropy_zero]; ring
    · rw [cost_zero hd0.le, cost_high hdv]
      linarith
  rcases hv1.eq_or_lt with rfl | hv1
  · refine key 1 0 le_rfl (fun x hx0 hx1 => ?_) (by simp)
    rcases hx0.eq_or_lt with rfl | hx0'
    · rw [cost_zero hd0.le]; simp
    rcases le_or_gt x d with hxd | hxd
    · rw [cost_low hx0' hxd]; linarith
    · rw [cost_high hxd]; linarith
  · have hL := intercept_pos hv0 hv1
    have hτ : tau d v ≤ α := hvα ▸ (strictAntiOn_tau hd0).antitoneOn ⟨hv1'.le, hv2⟩ ⟨hdv.le, hv1⟩ hvv
    refine key _ _ (by positivity) (fun x => certificate_top hd0 hdv hv1 hτ) (le_of_eq ?_)
    rw [← he, binEntropy_eq_intercept v]
    field_simp
    ring

/-- Case 2 for `α > d`: every representation of `(q,H)` through the three vertices gives a
minimizer. -/
lemma isMinimizer_case_two (hd0 : 0 < d) (hd1 : d < 1) (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hH1 : H ≤ Real.binEntropy q) (hdα : d < α) (hvs : IsTopPoint d α vs)
    {w₀ w₁ w₂ : ℝ} (h0 : 0 ≤ w₀) (h1 : 0 ≤ w₁) (h2 : 0 ≤ w₂) (hs : w₀ + w₁ + w₂ = 1)
    (hq : w₁ * d + w₂ * vs = q) (hH : w₁ * Real.binEntropy d + w₂ * Real.binEntropy vs = H) :
    IsMinimizer true α d q H (pointMix w₀ w₁ w₂ 0 d vs) := by
  obtain ⟨hv1', hv2, hvα⟩ : d < vs ∧ vs < 1 ∧ tau d vs = α := by
    rcases hvs with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd hdα h.not_gt
    · exact h
  have hv0 := hd0.trans hv1'
  have hL := intercept_pos hv0 hv2
  refine isMinimizer_of_certificate hα0.le hα1.le hq0.le hq1.le hH1 h0 h1 h2 hs (by simp)
    ⟨hd0.le, hd1.le⟩ ⟨hv0.le, hv2.le⟩ (by linarith) (by simp [hH]) (by positivity)
    (fun x => certificate_top hd0 hv1' hv2 hvα.le) (le_of_eq ?_)
  rw [cost_zero hd0.le, cost_low hd0 le_rfl, cost_high hv1', ← hq, ← hH, binEntropy_eq_intercept vs]
  have hg := gap_eq_tau (d := d) hv0 hv2
  rw [hvα] at hg
  have hg' : Real.binEntropy d = α * intercept vs + entropySlope vs * d := by linarith
  rw [hg']
  field_simp
  ring

/-- Points of the triangle with third vertex `P(1) = (1,0)` lie on or below its two upper sides. -/
lemma triangle_one_le (hd0 : 0 < d) (hd1 : d < 1) (h : (q, H) ∈ entropyTriangle d 1) :
    H * d ≤ q * Real.binEntropy d ∧ H * (1 - d) ≤ (1 - q) * Real.binEntropy d := by
  obtain ⟨w₀, w₁, w₂, h0, h1, h2, hs, hq, hH⟩ := mem_entropyTriangle_iff.1 h
  have hd := Real.binEntropy_nonneg hd0.le hd1.le
  rw [Real.binEntropy_one, mul_zero, add_zero] at hH
  rw [← hq, ← hH]
  constructor
  · nlinarith [mul_nonneg h2 hd]
  · have : 1 - (w₁ * d + w₂ * 1) = w₁ * (1 - d) + w₀ := by linear_combination -hs
    rw [this]
    nlinarith [mul_nonneg h0 hd]

/-- Case 2 for `α ≤ d` and `q ≤ d`. -/
lemma isMinimizer_case_two_low (hd0 : 0 < d) (hd1 : d < 1) (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hH1 : H ≤ Real.binEntropy q) (hαd : α ≤ d) (hqd : q ≤ d) (hT : (q, H) ∈ entropyTriangle d 1) :
    IsMinimizer true α d q H (pointMix (1 - q / d) (q / d) 0 0 d 0) := by
  have hr0 : 0 ≤ q / d := by positivity
  have hr1 : q / d ≤ 1 := (div_le_one hd0).2 hqd
  have hf : Feasible q H (pointMix (1 - q / d) (q / d) 0 0 d 0) := by
    refine feasible_pointMix (by linarith) hr0 le_rfl (by ring) (by simp) ⟨hd0.le, hd1.le⟩ (by simp)
      (by field_simp; ring) ?_
    have h := (triangle_one_le hd0 hd1 hT).1
    have h' : H ≤ q * Real.binEntropy d / d := by rwa [le_div_iff₀ hd0]
    simp only [Real.binEntropy_zero]
    refine h'.trans (le_of_eq (by ring))
  refine ⟨hf, le_antisymm ?_ (mixValue_le hα0.le hf)⟩
  have hv : rateValue true α d q = q / d * α := by
    unfold rateValue
    split_ifs with h1 h2
    · rw [le_antisymm hαd h1.2]; field_simp
    · ring
    · exact absurd ⟨rfl, hqd⟩ h2
  rw [integral_pointMix (by linarith) hr0 le_rfl, cost_zero hd0.le, cost_low hd0 le_rfl]
  have hle : rateValue true α d q ≤ mixValue true α d q H :=
    le_mixValue hq0.le hq1.le hH1 fun ν hν => by
      have hp := hν.1
      rw [← hν.2.2.1]
      exact rateValue_le_integral_cost hα0.le hα1 hd0 hd1.le (fun h => absurd h hd1.ne) hν.2.1
  rw [hv] at hle
  linarith

/-- Case 2 for `α ≤ d` and `q > d`. -/
lemma isMinimizer_case_two_high (hd0 : 0 < d) (hd1 : d < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hH1 : H ≤ Real.binEntropy q) (hαd : α ≤ d) (hqd : d < q)
    (hT : (q, H) ∈ entropyTriangle d 1) :
    IsMinimizer true α d q H
      (pointMix ((1 - q) / (1 - d)) ((q - d) / (1 - d)) 0 d 1 0) := by
  have h1d : 0 < 1 - d := by linarith
  have hr0 : 0 ≤ (1 - q) / (1 - d) := div_nonneg (by linarith) h1d.le
  have hr1 : 0 ≤ (q - d) / (1 - d) := div_nonneg (by linarith) h1d.le
  have hf : Feasible q H (pointMix ((1 - q) / (1 - d)) ((q - d) / (1 - d)) 0 d 1 0) := by
    refine feasible_pointMix hr0 hr1 le_rfl (by field_simp; ring) ⟨hd0.le, hd1.le⟩ (by simp)
      (by simp) (by field_simp; ring) ?_
    have h := (triangle_one_le hd0 hd1 hT).2
    have h' : H ≤ (1 - q) * Real.binEntropy d / (1 - d) := by rwa [le_div_iff₀ h1d]
    simp only [Real.binEntropy_zero, Real.binEntropy_one]
    refine h'.trans (le_of_eq (by ring))
  refine ⟨hf, le_antisymm ?_ (mixValue_le hα0.le hf)⟩
  have hv : rateValue true α d q = (1 - q) / (1 - d) * α + (q - d) / (1 - d) := by
    unfold rateValue
    split_ifs with h1 h2
    · rw [le_antisymm hαd h1.2]; field_simp; ring
    · exact absurd h2.2 hqd.not_ge
    · rw [max_eq_left (by linarith)]; field_simp; ring
  rw [integral_pointMix hr0 hr1 le_rfl, cost_low hd0 le_rfl, cost_high hd1]
  have hle : rateValue true α d q ≤ mixValue true α d q H :=
    le_mixValue hq0.le hq1.le hH1 fun ν hν => by
      have hp := hν.1
      rw [← hν.2.2.1]
      exact rateValue_le_integral_cost hα0.le hα1 hd0 hd1.le (fun h => absurd h hd1.ne) hν.2.1
  rw [hv] at hle
  linarith

/-- Case 3: the masses `1 - q/u` at `0` and `q/u` at `u` give a minimizer. -/
lemma isMinimizer_case_three {u : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hH1 : H ≤ Real.binEntropy q) (hqu : q ≤ u) (hud : u < d)
    (he : q * Real.binEntropy u / u = H) :
    IsMinimizer true α d q H (pointMix (1 - q / u) (q / u) 0 0 u 0) := by
  have hu0 : 0 < u := hq0.trans_le hqu
  have hu1 : u < 1 := hud.trans hd1
  have hr0 : 0 ≤ q / u := by positivity
  have hr1 : q / u ≤ 1 := (div_le_one hu0).2 hqu
  have hL := intercept_pos hu0 hu1
  refine isMinimizer_of_certificate hα0.le hα1.le hq0.le hq1.le hH1 (by linarith) hr0 le_rfl
    (by ring) (by simp) ⟨hu0.le, hu1.le⟩ (by simp) (by field_simp; ring) (le_of_eq ?_)
    (by positivity) (fun x => certificate_low hd0 hα0.le hα1.le hu0 hu1) (le_of_eq ?_)
  · rw [← he]; simp only [Real.binEntropy_zero]; ring
  · rw [cost_zero hd0.le, cost_low hu0 hud.le, ← he, binEntropy_eq_intercept u]
    field_simp
    ring

/-- Case 4: the masses `(v - q)/(v - d)` at `d` and `(q - d)/(v - d)` at `v` give a minimizer. -/
lemma isMinimizer_case_four {v : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hH1 : H ≤ Real.binEntropy q) (hvs : IsTopPoint d α vs)
    (hdq : d < q) (hqv : q ≤ v) (hvv : v < vs)
    (he : Real.binEntropy d + (q - d) * ((Real.binEntropy v - Real.binEntropy d) / (v - d)) = H) :
    IsMinimizer true α d q H (pointMix ((v - q) / (v - d)) ((q - d) / (v - d)) 0 d v 0) := by
  have hdv : d < v := hdq.trans_le hqv
  have hv0 := hd0.trans hdv
  have hvd : 0 < v - d := by linarith
  have hv1 : v < 1 := hvv.trans_le (topPoint_pos hd1 hvs).2
  have hr0 : 0 ≤ (v - q) / (v - d) := div_nonneg (by linarith) hvd.le
  have hr1 : 0 ≤ (q - d) / (v - d) := div_nonneg (by linarith) hvd.le
  have hsum : (v - q) / (v - d) + (q - d) / (v - d) = 1 := by field_simp; ring
  have hmean : (v - q) / (v - d) * d + (q - d) / (v - d) * v = q := by field_simp; ring
  have hent : (v - q) / (v - d) * Real.binEntropy d + (q - d) / (v - d) * Real.binEntropy v = H := by
    rw [← he]; field_simp; ring
  have hα : α ≤ tau d v := by
    rcases hvs with ⟨h, -⟩ | ⟨-, h1, h2, h3⟩
    · exact h.trans (lt_tau hd0 hdv.le hv1).le
    · rw [← h3]; exact (strictAntiOn_tau hd0 ⟨hdv.le, hv1⟩ ⟨h1.le, h2⟩ hvv).le
  have hD := denominator_pos hd0 hdv hv1
  refine isMinimizer_of_certificate hα0.le hα1.le hq0.le hq1.le hH1 hr0 hr1 le_rfl
    (by linarith) ⟨hd0.le, hd1.le⟩ ⟨hv0.le, hv1.le⟩ (by simp) (by linarith)
    (by simp only [Real.binEntropy_zero]; linarith) (div_nonneg (by linarith) hD.le)
    (fun x => certificate_high hd0 hdv hv1 hα1 hα) (le_of_eq ?_)
  rw [cost_low hd0 le_rfl, cost_high hdv]
  have hlam : (1 - α) / (intercept v + entropySlope v * d - Real.binEntropy d) *
      (intercept v + entropySlope v * d - Real.binEntropy d) = 1 - α := div_mul_cancel₀ _ hD.ne'
  generalize (1 - α) / (intercept v + entropySlope v * d - Real.binEntropy d) = l at *
  have hv' := binEntropy_eq_intercept v
  generalize (v - q) / (v - d) = a at *
  generalize (q - d) / (v - d) = b at *
  have ha : a = 1 - b := by linarith
  subst ha
  rw [← hent, ← hmean, hv']
  linear_combination (1 - b) * hlam

/-- The four cases of the deterministic rule. -/
theorem deterministic_rule_proof (d α q H vs : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (hα0 : 0 < α)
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
  obtain ⟨hdv, hv1⟩ := topPoint_pos hd1 hvs
  have hv0 := hd0.trans hdv
  refine ⟨fun hdα hH => ⟨?_, fun v hv hv1' he =>
      isMinimizer_case_one hd0 hα0 hα1 hq0 hq1 hH1 hdα hvs hv hv1' he⟩,
    fun hT => ⟨fun hdα => ?_, fun hdα w₀ w₁ w₂ h0 h1 h2 hs hq hH =>
      isMinimizer_case_two hd0 hd1 hα0 hα1 hq0 hq1 hH1 hdα hvs h0 h1 h2 hs hq hH, ?_, ?_⟩,
    fun hn hT => ?_⟩
  · -- the root in case 1
    have hm0 : 0 < max q vs := lt_max_of_lt_left hq0
    have hm1 : max q vs ≤ 1 := max_le hq1.le hv1
    have hup : H ≤ q * Real.binEntropy (max q vs) / max q vs := by
      rcases max_cases q vs with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h, mul_div_cancel_left₀ _ hq0.ne']; exact hH1
      · rw [h]; exact hH
    obtain ⟨v, ⟨hv, he⟩, hu⟩ := existsUnique_ratio hq0 hm0 hm1 le_rfl (by simpa using hH0) hup
    exact ⟨v, ⟨hv.1, hv.2, he⟩, fun w hw => hu w ⟨⟨hw.1, hw.2.1⟩, hw.2.2⟩⟩
  · -- the unique weights in case 2
    obtain ⟨w₀, w₁, w₂, h0, h1, h2, hs, hq, hH⟩ := mem_entropyTriangle_iff.1 hT
    refine ⟨(w₀, w₁, w₂), ⟨h0, h1, h2, hs, hq, hH⟩, ?_⟩
    rintro ⟨a₀, a₁, a₂⟩ ⟨-, -, -, ks, kq, kH⟩
    obtain ⟨e1, e2⟩ := triangle_weights hd0 hdv hv1 hq hH
    obtain ⟨f1, f2⟩ := triangle_weights hd0 hdv hv1 kq kH
    simp only at ks kq kH f1 f2
    have g1 : a₁ = w₁ := f1.trans e1.symm
    have g2 : a₂ = w₂ := f2.trans e2.symm
    have g0 : a₀ = w₀ := by linarith
    rw [g0, g1, g2]
  · intro hαd hqd
    rcases hvs with ⟨-, rfl⟩ | ⟨h, -⟩
    · exact isMinimizer_case_two_low hd0 hd1 hα0 hα1 hq0 hq1 hH1 hαd hqd hT
    · exact absurd hαd h.not_ge
  · intro hαd hqd
    rcases hvs with ⟨-, rfl⟩ | ⟨h, -⟩
    · exact isMinimizer_case_two_high hd0 hd1 hα0 hα1 hq0 hq1 hH1 hαd hqd hT
    · exact absurd hαd h.not_ge
  obtain ⟨hbase, hqv⟩ := above_base hd0 hq0 hq1 hH0 hH1 hvs hn
  have hbaseT : (q, q * Real.binEntropy vs / vs) ∈ entropyTriangle d vs := by
    refine mem_entropyTriangle_iff.2 ⟨1 - q / vs, 0, q / vs, ?_, le_rfl, by positivity, by ring, ?_,
      by ring⟩
    · have := (div_le_one hv0).2 hqv.le; linarith
    · field_simp; ring
  -- the upper sides
  have hlow : q ≤ d → q * Real.binEntropy d / d < H := by
    intro hqd
    by_contra! h
    refine hT (mem_entropyTriangle_of_between hbaseT ?_ hbase h)
    refine mem_entropyTriangle_iff.2 ⟨1 - q / d, q / d, 0, ?_, by positivity, le_rfl, by ring, ?_,
      by ring⟩
    · have := (div_le_one hd0).2 hqd; linarith
    · field_simp; ring
  have hhigh : d < q →
      Real.binEntropy d + (q - d) * ((Real.binEntropy vs - Real.binEntropy d) / (vs - d)) < H := by
    intro hdq
    by_contra! h
    refine hT (mem_entropyTriangle_of_between hbaseT ?_ hbase h)
    have hvd : 0 < vs - d := by linarith
    refine mem_entropyTriangle_iff.2 ⟨0, (vs - q) / (vs - d), (q - d) / (vs - d), le_rfl,
      div_nonneg (by linarith) hvd.le, div_nonneg (by linarith) hvd.le, ?_, ?_, ?_⟩
    · field_simp; ring
    · field_simp; ring
    · field_simp; ring
  refine ⟨?_, fun hqd => ⟨?_, fun u hu hud he =>
      isMinimizer_case_three hd0 hd1 hα0 hα1 hq0 hq1 hH1 hu hud he⟩,
    fun hdq => ⟨?_, fun v hv hvv he =>
      isMinimizer_case_four hd0 hd1 hα0 hα1 hq0 hq1 hH1 hvs hdq hv hvv he⟩⟩
  · rintro rfl
    have h := hlow le_rfl
    rw [mul_div_cancel_left₀ _ hq0.ne'] at h
    linarith
  · obtain ⟨u, ⟨hu, he⟩, huniq⟩ := existsUnique_ratio hq0 hq0 hqd.le hd1.le (hlow hqd.le).le
      (by rw [mul_div_cancel_left₀ _ hq0.ne']; exact hH1)
    refine ⟨u, ⟨hu.1, lt_of_le_of_ne hu.2 ?_, he⟩, fun w hw => huniq w ⟨⟨hw.1, hw.2.1.le⟩, hw.2.2⟩⟩
    rintro rfl
    exact (hlow hqd.le).ne he
  · obtain ⟨v, ⟨hv, he⟩, huniq⟩ := existsUnique_secant hd0 hdq hdq hqv.le hv1 (hhigh hdq).le (by
      have : q - d ≠ 0 := by linarith
      rw [mul_div_cancel₀ _ this]; linarith)
    refine ⟨v, ⟨hv.1, lt_of_le_of_ne hv.2 ?_, he⟩, fun w hw => huniq w ⟨⟨hw.1, hw.2.1.le⟩, hw.2.2⟩⟩
    rintro rfl
    exact (hhigh hdq).ne he

end

end OnePriceHistoryVersusEveryRisk
