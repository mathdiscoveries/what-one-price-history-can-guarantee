/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.VanishingLevel

/-!
# The entropy triangle and chords of the entropy graph

Barycentric coordinates in the triangle with vertices `P(0)`, `P(d)`, `P(v)`, where `P(u) = (u, h(u))`,
and the heights of chords as functions of an end point.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {d v q H : ℝ}

/-- A point lies in the closed triangle exactly when it is a convex combination of the vertices. -/
lemma mem_entropyTriangle_iff : (q, H) ∈ entropyTriangle d v ↔
    ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧ w₁ * d + w₂ * v = q ∧
      w₁ * Real.binEntropy d + w₂ * Real.binEntropy v = H := by
  constructor
  · intro h
    let C : Set (ℝ × ℝ) := {p | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
      w₁ * d + w₂ * v = p.1 ∧ w₁ * Real.binEntropy d + w₂ * Real.binEntropy v = p.2}
    have hC : Convex ℝ C := by
      rintro x ⟨a₀, a₁, a₂, h1, h2, h3, h4, h5, h6⟩ y ⟨b₀, b₁, b₂, k1, k2, k3, k4, k5, k6⟩ s t hs ht
        hst
      refine ⟨s * a₀ + t * b₀, s * a₁ + t * b₁, s * a₂ + t * b₂, by positivity, by positivity,
        by positivity, ?_, ?_, ?_⟩
      · linear_combination s * h4 + t * k4 + hst
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ← h5, ← k5]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ← h6, ← k6]; ring
    have hsub : ({(0, Real.binEntropy 0), (d, Real.binEntropy d), (v, Real.binEntropy v)} :
        Set (ℝ × ℝ)) ⊆ C := by
      rintro p (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
    exact convexHull_min hsub hC h
  · rintro ⟨w₀, w₁, w₂, h0, h1, h2, hs, rfl, rfl⟩
    have hT := convex_convexHull ℝ ({(0, Real.binEntropy 0), (d, Real.binEntropy d),
      (v, Real.binEntropy v)} : Set (ℝ × ℝ))
    have h := hT.sum_mem (t := Finset.univ) (w := ![w₀, w₁, w₂])
      (z := ![(0, Real.binEntropy 0), (d, Real.binEntropy d), (v, Real.binEntropy v)])
      (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, hs])
      (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
    simpa [Fin.sum_univ_three, entropyTriangle] using h

/-- The vertices `P(0)`, `P(d)`, `P(v)` are affinely independent for `0 < d < v ≤ 1`. -/
lemma triangle_det_pos (h0 : 0 < d) (hv : d < v) (h1 : v ≤ 1) :
    0 < v * Real.binEntropy d - d * Real.binEntropy v := by
  have h := ratio_lt h0 hv h1
  rw [div_lt_div_iff₀ (h0.trans hv) h0] at h
  linarith

/-- The weights at `d` and `v` are determined by the point. -/
lemma triangle_weights (h0 : 0 < d) (hv : d < v) (h1 : v ≤ 1) {w₁ w₂ : ℝ}
    (hq : w₁ * d + w₂ * v = q) (hH : w₁ * Real.binEntropy d + w₂ * Real.binEntropy v = H) :
    w₁ = (v * H - q * Real.binEntropy v) / (v * Real.binEntropy d - d * Real.binEntropy v) ∧
      w₂ = (q * Real.binEntropy d - d * H) / (v * Real.binEntropy d - d * Real.binEntropy v) := by
  have hD := (triangle_det_pos h0 hv h1).ne'
  constructor
  · rw [eq_div_iff hD, ← hq, ← hH]; ring
  · rw [eq_div_iff hD, ← hq, ← hH]; ring

/-- If two points of a vertical line lie in the triangle, so does every point between them. -/
lemma mem_entropyTriangle_of_between {a b : ℝ} (ha : (q, a) ∈ entropyTriangle d v)
    (hb : (q, b) ∈ entropyTriangle d v) (h1 : a ≤ H) (h2 : H ≤ b) :
    (q, H) ∈ entropyTriangle d v := by
  rcases (h1.trans h2).eq_or_lt with h | h
  · have : H = a := le_antisymm (h2.trans h.ge) h1
    rwa [this]
  have hT : Convex ℝ (entropyTriangle d v) := convex_convexHull ℝ _
  have hba : 0 < b - a := by linarith
  have h3 := hT ha hb (div_nonneg (sub_nonneg.2 h2) hba.le) (div_nonneg (sub_nonneg.2 h1) hba.le)
    (by field_simp; ring)
  have e : ((b - H) / (b - a)) • (q, a) + ((H - a) / (b - a)) • (q, b) = (q, H) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp; ring
  rwa [e] at h3

/-- On `(0,1]` the ratio `h(x)/x` is antitone. -/
lemma ratio_anti {x y : ℝ} (hy0 : 0 < y) (hyx : y ≤ x) (hx1 : x ≤ 1) :
    Real.binEntropy x / x ≤ Real.binEntropy y / y := by
  rcases hyx.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (ratio_lt hy0 h hx1).le

/-- On an interval `[a,b] ⊆ (0,1]`, every height `H` between `q h(b)/b` and `q h(a)/a` is `q h(v)/v`
for exactly one `v`. -/
lemma existsUnique_ratio {a b : ℝ} (hq : 0 < q) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (h1 : q * Real.binEntropy b / b ≤ H) (h2 : H ≤ q * Real.binEntropy a / a) :
    ∃! v, (a ≤ v ∧ v ≤ b) ∧ q * Real.binEntropy v / v = H := by
  have hbin := Real.binEntropy_continuous
  have hc : ContinuousOn (fun v => q * Real.binEntropy v / v) (Set.Icc a b) :=
    ContinuousOn.div (by fun_prop) continuousOn_id fun v hv => (ha.trans_le hv.1).ne'
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc' hab hc ⟨h1, h2⟩
  have hanti : ∀ x y, a ≤ y → y < x → x ≤ b → q * Real.binEntropy x / x < q * Real.binEntropy y / y := by
    intro x y hy hyx hx
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_lt_mul_of_pos_left (ratio_lt (ha.trans_le hy) hyx (hx.trans hb)) hq
  refine ⟨v, ⟨hv, he⟩, ?_⟩
  rintro w ⟨hw, hwe⟩
  rcases lt_trichotomy w v with h | h | h
  · have := hanti v w hw.1 h hv.2
    simp only at he; linarith
  · exact h
  · have := hanti w v hv.1 h hw.2
    simp only at he; linarith

/-- The slope of the chord of `h` from `d` to `x` decreases strictly with `x ∈ (d,1]`. -/
lemma secant_lt {x y : ℝ} (h0 : 0 < d) (hy : d < y) (hyx : y < x) (hx1 : x ≤ 1) :
    (Real.binEntropy x - Real.binEntropy d) / (x - d) <
      (Real.binEntropy y - Real.binEntropy d) / (y - d) :=
  Real.strictConcave_binEntropy.secant_strict_mono (show d ∈ Set.Icc (0 : ℝ) 1 from
    ⟨h0.le, by linarith⟩) ⟨by linarith, by linarith⟩ ⟨by linarith, hx1⟩ hy.ne' (hy.trans hyx).ne' hyx

/-- For `d < a ≤ b ≤ 1` and `q > d`, every height `H` between the values at `q` of the lines through
`P(d)`, `P(b)` and through `P(d)`, `P(a)` belongs to exactly one line through `P(d)` and `P(v)` with
`v ∈ [a,b]`. -/
lemma existsUnique_secant {a b : ℝ} (h0 : 0 < d) (hq : d < q) (ha : d < a) (hab : a ≤ b) (hb : b ≤ 1)
    (h1 : Real.binEntropy d + (q - d) * ((Real.binEntropy b - Real.binEntropy d) / (b - d)) ≤ H)
    (h2 : H ≤ Real.binEntropy d + (q - d) * ((Real.binEntropy a - Real.binEntropy d) / (a - d))) :
    ∃! v, (a ≤ v ∧ v ≤ b) ∧
      Real.binEntropy d + (q - d) * ((Real.binEntropy v - Real.binEntropy d) / (v - d)) = H := by
  have hbin := Real.binEntropy_continuous
  have hc : ContinuousOn (fun v => Real.binEntropy d +
      (q - d) * ((Real.binEntropy v - Real.binEntropy d) / (v - d))) (Set.Icc a b) :=
    continuousOn_const.add (continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun v hv => by have := hv.1; intro h; linarith))
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc' hab hc ⟨h1, h2⟩
  have hanti : ∀ x y, a ≤ y → y < x → x ≤ b →
      Real.binEntropy d + (q - d) * ((Real.binEntropy x - Real.binEntropy d) / (x - d)) <
        Real.binEntropy d + (q - d) * ((Real.binEntropy y - Real.binEntropy d) / (y - d)) := by
    intro x y hy hyx hx
    have := mul_lt_mul_of_pos_left (secant_lt h0 (ha.trans_le hy) hyx (hx.trans hb)) (sub_pos.2 hq)
    linarith
  refine ⟨v, ⟨hv, he⟩, ?_⟩
  rintro w ⟨hw, hwe⟩
  rcases lt_trichotomy w v with h | h | h
  · have := hanti v w hw.1 h hv.2
    simp only at he; linarith
  · exact h
  · have := hanti w v hv.1 h hw.2
    simp only at he; linarith

/-- For `0 < z < q < 1` the largest entropy integral at mass `w` above `z`, which is the height at `q`
of the chord of `h` from `z` to `z + (q - z) / w`, increases strictly with `w ∈ [(q - z)/(1 - z), 1]`. -/
lemma chord_height_lt {z w w' : ℝ} (hz0 : 0 < z) (hzq : z < q) (hq1 : q < 1)
    (hw : (q - z) / (1 - z) ≤ w) (hww : w < w') (hw1 : w' ≤ 1) :
    (1 - w) * Real.binEntropy z + w * Real.binEntropy (z + (q - z) / w) <
      (1 - w') * Real.binEntropy z + w' * Real.binEntropy (z + (q - z) / w') := by
  have hqz : 0 < q - z := sub_pos.2 hzq
  have h1z : 0 < 1 - z := by linarith
  have hw0 : 0 < w := (div_pos hqz h1z).trans_le hw
  have hw0' : 0 < w' := hw0.trans hww
  have h1 : (q - z) / w ≤ 1 - z := by
    rw [div_le_iff₀ h1z] at hw
    rw [div_le_iff₀ hw0]; linarith
  have h2 : (q - z) / w' < (q - z) / w := div_lt_div_of_pos_left hqz hw0 hww
  have h3 : 0 < (q - z) / w' := div_pos hqz hw0'
  have h := secant_lt (d := z) hz0 (y := z + (q - z) / w') (x := z + (q - z) / w) (by linarith)
    (by linarith) (by linarith)
  have key : ∀ t : ℝ, 0 < t → (1 - t) * Real.binEntropy z + t * Real.binEntropy (z + (q - z) / t) =
      Real.binEntropy z + (q - z) *
        ((Real.binEntropy (z + (q - z) / t) - Real.binEntropy z) / (z + (q - z) / t - z)) := by
    intro t ht
    have : q - z ≠ 0 := hqz.ne'
    rw [add_sub_cancel_left]
    field_simp
    ring
  rw [key w hw0, key w' hw0']
  have := mul_lt_mul_of_pos_left h hqz
  linarith

end

end OnePriceHistoryVersusEveryRisk
