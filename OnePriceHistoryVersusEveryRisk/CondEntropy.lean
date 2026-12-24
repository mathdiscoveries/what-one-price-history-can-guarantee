/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Basic

/-!
# Conditional entropy of the last letter

The conditional entropy `nextEntropy` as a sum over contexts of a concave function of two masses.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

/-- The entropy contribution of one context whose two continuations have masses `a` and `b`. -/
def pairEntropy (a b : ℝ) : ℝ := Real.negMulLog a + Real.negMulLog b - Real.negMulLog (a + b)

lemma continuous_pairEntropy : Continuous fun p : ℝ × ℝ => pairEntropy p.1 p.2 := by
  unfold pairEntropy; fun_prop

lemma pairEntropy_mul (t a b : ℝ) : pairEntropy (t * a) (t * b) = t * pairEntropy a b := by
  unfold pairEntropy
  rw [← mul_add, Real.negMulLog_mul, Real.negMulLog_mul, Real.negMulLog_mul]
  unfold Real.negMulLog; ring

lemma pairEntropy_one_sub (p : ℝ) : pairEntropy p (1 - p) = Real.binEntropy p := by
  simp [pairEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

lemma negMulLog_gibbs {a s p : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hp : 0 < p) :
    Real.negMulLog a ≤ -a * Real.log s - a * Real.log p + (s * p - a) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp; positivity
  have h := Real.log_le_sub_one_of_pos (show 0 < s * p / a by positivity)
  rw [Real.log_div (by positivity) ha.ne', Real.log_mul hs.ne' hp.ne'] at h
  have := mul_le_mul_of_nonneg_left h ha.le
  have e : a * (s * p / a - 1) = s * p - a := by field_simp
  unfold Real.negMulLog; linarith

lemma eq_of_negMulLog_gibbs {a s p : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hp : 0 < p)
    (h : Real.negMulLog a = -a * Real.log s - a * Real.log p + (s * p - a)) : a = s * p := by
  rcases ha.eq_or_lt with rfl | ha
  · simp at h; rcases h with h | h <;> simp [h]
  by_contra hne
  have h1 : s * p / a ≠ 1 := by
    intro h1; rw [div_eq_one_iff_eq ha.ne'] at h1; exact hne h1.symm
  have h2 := Real.log_lt_sub_one_of_pos (show 0 < s * p / a by positivity) h1
  rw [Real.log_div (by positivity) ha.ne', Real.log_mul hs.ne' hp.ne'] at h2
  have := mul_lt_mul_of_pos_left h2 ha
  have e : a * (s * p / a - 1) = s * p - a := by field_simp
  unfold Real.negMulLog at h; linarith

/-- Gibbs' inequality for one context, for a prediction `p ∈ (0,1)`. -/
lemma pairEntropy_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp0 : 0 < p) (hp1 : p < 1) :
    pairEntropy a b ≤ -a * Real.log p - b * Real.log (1 - p) := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · obtain rfl : a = 0 := by linarith
    obtain rfl : b = 0 := by linarith
    simp [pairEntropy]
  have h1 := negMulLog_gibbs ha h hp0
  have h2 := negMulLog_gibbs hb h (sub_pos.2 hp1)
  have h3 : Real.negMulLog (a + b) = -a * Real.log (a + b) - b * Real.log (a + b) := by
    unfold Real.negMulLog; ring
  unfold pairEntropy; linarith

/-- Equality in Gibbs' inequality forces the masses to be split in the predicted proportion. -/
lemma eq_of_pairEntropy_eq {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp0 : 0 < p) (hp1 : p < 1)
    (h : pairEntropy a b = -a * Real.log p - b * Real.log (1 - p)) : a = (a + b) * p := by
  rcases (add_nonneg ha hb).eq_or_lt with h0 | h0
  · rw [← h0]; linarith
  have h1 := negMulLog_gibbs ha h0 hp0
  have h2 := negMulLog_gibbs hb h0 (sub_pos.2 hp1)
  have h3 : Real.negMulLog (a + b) = -a * Real.log (a + b) - b * Real.log (a + b) := by
    unfold Real.negMulLog; ring
  refine eq_of_negMulLog_gibbs ha h0 hp0 (le_antisymm h1 ?_)
  unfold pairEntropy at h; linarith

lemma pairEntropy_self_prediction {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    pairEntropy a b = -a * Real.log (a / (a + b)) - b * Real.log (1 - a / (a + b)) := by
  have h : 1 - a / (a + b) = b / (a + b) := by field_simp; ring
  rw [h, Real.log_div ha.ne' (by positivity), Real.log_div hb.ne' (by positivity)]
  unfold pairEntropy Real.negMulLog; ring

lemma pairEntropy_zero_left (b : ℝ) : pairEntropy 0 b = 0 := by simp [pairEntropy]
lemma pairEntropy_zero_right (a : ℝ) : pairEntropy a 0 = 0 := by simp [pairEntropy]

lemma pairEntropy_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ pairEntropy a b := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [pairEntropy_zero_left]
  rcases hb.eq_or_lt with rfl | hb
  · simp [pairEntropy_zero_right]
  rw [pairEntropy_self_prediction ha hb]
  have h1 : a / (a + b) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h2 := Real.log_nonpos (by positivity) h1
  have h3 : 0 ≤ a / (a + b) := by positivity
  have h4 := Real.log_nonpos (sub_nonneg.2 h1) (by linarith)
  nlinarith [mul_nonneg ha.le (neg_nonneg.2 h2), mul_nonneg hb.le (neg_nonneg.2 h4)]

/-- Concavity in integral form: the entropy contribution of averaged masses is at least the average
of the contributions. -/
lemma integral_pairEntropy_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hf0 : ∀ᵐ u ∂ν, 0 ≤ f u) (hg0 : ∀ᵐ u ∂ν, 0 ≤ g u)
    (hi : Integrable (fun u => pairEntropy (f u) (g u)) ν) :
    ∫ u, pairEntropy (f u) (g u) ∂ν ≤ pairEntropy (∫ u, f u ∂ν) (∫ u, g u ∂ν) := by
  rcases (integral_nonneg_of_ae hf0).eq_or_lt with h | hA
  · have h' := (integral_eq_zero_iff_of_nonneg_ae hf0 hf).1 h.symm
    rw [← h, pairEntropy_zero_left]
    refine le_of_eq (integral_eq_zero_of_ae ?_)
    filter_upwards [h'] with u hu
    simp only [Pi.zero_apply] at hu
    simp [hu, pairEntropy_zero_left]
  rcases (integral_nonneg_of_ae hg0).eq_or_lt with h | hB
  · have h' := (integral_eq_zero_iff_of_nonneg_ae hg0 hg).1 h.symm
    rw [← h, pairEntropy_zero_right]
    refine le_of_eq (integral_eq_zero_of_ae ?_)
    filter_upwards [h'] with u hu
    simp only [Pi.zero_apply] at hu
    simp [hu, pairEntropy_zero_right]
  rw [pairEntropy_self_prediction hA hB]
  set p := (∫ u, f u ∂ν) / ((∫ u, f u ∂ν) + ∫ u, g u ∂ν) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by rw [hp, div_lt_one (by positivity)]; linarith
  calc ∫ u, pairEntropy (f u) (g u) ∂ν
      ≤ ∫ u, (-Real.log p * f u + -Real.log (1 - p) * g u) ∂ν := by
        refine integral_mono_ae hi ((hf.const_mul _).add (hg.const_mul _)) ?_
        filter_upwards [hf0, hg0] with u h1 h2
        have := pairEntropy_le h1 h2 hp0 hp1
        linarith
    _ = _ := by
        rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul]
        ring

/-- Superadditivity: merging two contexts does not decrease the entropy contribution. -/
lemma pairEntropy_add_le {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b') :
    pairEntropy a b + pairEntropy a' b' ≤ pairEntropy (a + a') (b + b') := by
  rcases (add_nonneg ha ha').eq_or_lt with h | hA
  · obtain rfl : a = 0 := by linarith
    obtain rfl : a' = 0 := by linarith
    simp [pairEntropy_zero_left]
  rcases (add_nonneg hb hb').eq_or_lt with h | hB
  · obtain rfl : b = 0 := by linarith
    obtain rfl : b' = 0 := by linarith
    simp [pairEntropy_zero_right]
  rw [pairEntropy_self_prediction hA hB]
  set p := (a + a') / ((a + a') + (b + b')) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by rw [hp, div_lt_one (by positivity)]; linarith
  have h1 := pairEntropy_le ha hb hp0 hp1
  have h2 := pairEntropy_le ha' hb' hp0 hp1
  linarith

/-! ## Words with a last letter -/

variable {n : ℕ}

lemma sum_words_snoc (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, f x = ∑ u : Fin n → Bool, (f (Fin.snoc u true) + f (Fin.snoc u false)) := by
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => Bool).sum_comp f, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_bool]
  rfl

lemma sum_init_eq (P : (Fin (n + 1) → Bool) → ℝ) (u : Fin n → Bool) :
    (∑ x : Fin (n + 1) → Bool, if (Fin.init x : Fin n → Bool) = u then P x else 0) =
      P (Fin.snoc u true) + P (Fin.snoc u false) := by
  rw [sum_words_snoc, Finset.sum_eq_single u]
  · simp [Fin.init_snoc]
  · intro v _ hv; simp [Fin.init_snoc, hv]
  · simp

lemma sum_tail_eq (P : (Fin (n + 1) → Bool) → ℝ) (u : Fin n → Bool) :
    (∑ x : Fin (n + 1) → Bool, if (Fin.tail x : Fin n → Bool) = u then P x else 0) =
      P (Fin.cons true u) + P (Fin.cons false u) := by
  rw [sum_words_succ, Fintype.sum_bool]
  simp [Fin.tail_cons]

/-- The conditional entropy of the last letter is the sum of the contributions of the contexts. -/
lemma nextEntropy_eq_sum (P : (Fin (n + 1) → Bool) → ℝ) :
    nextEntropy P = ∑ u : Fin n → Bool, pairEntropy (P (Fin.snoc u true)) (P (Fin.snoc u false)) := by
  unfold nextEntropy wordEntropy pairEntropy
  simp_rw [sum_init_eq]
  rw [sum_words_snoc, ← Finset.sum_sub_distrib]

lemma nextEntropy_nonneg {P : (Fin (n + 1) → Bool) → ℝ} (hP : ∀ x, 0 ≤ P x) : 0 ≤ nextEntropy P := by
  rw [nextEntropy_eq_sum]
  exact Finset.sum_nonneg fun u _ => pairEntropy_nonneg (hP _) (hP _)

lemma continuous_nextEntropy : Continuous (nextEntropy : ((Fin (n + 1) → Bool) → ℝ) → ℝ) := by
  have h : (nextEntropy : ((Fin (n + 1) → Bool) → ℝ) → ℝ) = fun P =>
      ∑ u : Fin n → Bool, pairEntropy (P (Fin.snoc u true)) (P (Fin.snoc u false)) :=
    funext nextEntropy_eq_sum
  rw [h]
  unfold pairEntropy
  fun_prop

/-- The conditional entropy of the last letter is concave on nonnegative mass functions. -/
lemma nextEntropy_mix_ge {P Q : (Fin (n + 1) → Bool) → ℝ} (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) * nextEntropy P + t * nextEntropy Q ≤
      nextEntropy fun x => (1 - t) * P x + t * Q x := by
  simp only [nextEntropy_eq_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← pairEntropy_mul, ← pairEntropy_mul]
  have h1' : 0 ≤ 1 - t := by linarith
  exact pairEntropy_add_le (mul_nonneg h1' (hP _)) (mul_nonneg h1' (hP _)) (mul_nonneg h0 (hQ _))
    (mul_nonneg h0 (hQ _))

/-- Forgetting the first letter of the context does not decrease the conditional entropy. -/
lemma nextEntropy_le_tail {P : (Fin (n + 2) → Bool) → ℝ} (hP : ∀ x, 0 ≤ P x) :
    nextEntropy P ≤ nextEntropy fun y : Fin (n + 1) → Bool =>
      P (Fin.cons true y) + P (Fin.cons false y) := by
  simp only [nextEntropy_eq_sum]
  rw [sum_words_succ, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  simp only [Fin.cons_snoc_eq_snoc_cons]
  exact pairEntropy_add_le (hP _) (hP _) (hP _) (hP _)

lemma iidMass_snoc (q : ℝ) (b : Bool) (x : Fin n → Bool) :
    iidMass q (Fin.snoc x b : Fin (n + 1) → Bool) = iidMass q x * coinMass q b := by
  simp [iidMass_eq_prod, Fin.prod_univ_castSucc]

lemma nextEntropy_iidMass (q : ℝ) (n : ℕ) :
    nextEntropy (iidMass q : (Fin (n + 1) → Bool) → ℝ) = Real.binEntropy q := by
  rw [nextEntropy_eq_sum]
  simp_rw [iidMass_snoc, pairEntropy_mul]
  rw [← Finset.sum_mul, sum_iidMass, one_mul]
  simp [coinMass, pairEntropy_one_sub]

end

end OnePriceHistoryVersusEveryRisk
