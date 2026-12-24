/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Moments

/-!
# Upper bounds on the rejection probability at a fixed down frequency

For a test whose level holds on the power-utility null, the rejection probability under the product
law `B_{n,u}` is asymptotically at most the cost `f_s(u)`, except at `u = z > d`.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {d : ℝ} {n : ℕ}

/-- The rejection probability of `φ` under the product law `B_{n,u}`. -/
def iidPower (u : ℝ) (φ : (Fin n → Bool) → ℝ) : ℝ := ∑ x, iidMass u x * φ x

lemma continuous_iidPower (φ : (Fin n → Bool) → ℝ) : Continuous fun u => iidPower u φ := by
  unfold iidPower iidMass; fun_prop

lemma iidPower_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) {φ : (Fin n → Bool) → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) : 0 ≤ iidPower u φ :=
  Finset.sum_nonneg fun x _ => mul_nonneg (iidMass_nonneg h0 h1 x) (hφ x)

lemma iidPower_le_one {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) {φ : (Fin n → Bool) → ℝ}
    (hφ : ∀ x, φ x ≤ 1) : iidPower u φ ≤ 1 := by
  rw [← sum_iidMass u n]
  exact Finset.sum_le_sum fun x _ =>
    (mul_le_mul_of_nonneg_left (hφ x) (iidMass_nonneg h0 h1 x)).trans_eq (mul_one _)

lemma downCount_cons (b : Bool) (x : Fin n → Bool) :
    (downCount (Fin.cons b x : Fin (n + 1) → Bool) : ℝ) = (if b = true then 1 else 0) + downCount x := by
  have h : ∀ {m : ℕ} (y : Fin m → Bool),
      (downCount y : ℝ) = ∑ i, if y i = true then (1 : ℝ) else 0 := by
    intro m y; simp [downCount]
  rw [h, h, Fin.sum_univ_succ]
  simp

/-- The first two centred moments of the down count under a product law. -/
lemma sum_iidMass_moments (u : ℝ) (n : ℕ) :
    ∑ x : Fin n → Bool, iidMass u x * ((downCount x : ℝ) - n * u) = 0 ∧
      ∑ x : Fin n → Bool, iidMass u x * ((downCount x : ℝ) - n * u) ^ 2 = n * (u * (1 - u)) := by
  induction n with
  | zero => simp [downCount]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have h0 := sum_iidMass u n
    have e1 : ∀ b : Bool, ∑ x : Fin n → Bool, iidMass u (Fin.cons b x : Fin (n + 1) → Bool) *
        ((downCount (Fin.cons b x : Fin (n + 1) → Bool) : ℝ) - (n + 1 : ℕ) * u) =
        coinMass u b * ((if b = true then 1 else 0) - u) := by
      intro b
      calc _ = ∑ x : Fin n → Bool, (coinMass u b * ((if b = true then 1 else 0) - u) * iidMass u x +
            coinMass u b * (iidMass u x * ((downCount x : ℝ) - n * u))) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [iidMass_cons, downCount_cons]; push_cast; ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0, h1]; ring
    have e2 : ∀ b : Bool, ∑ x : Fin n → Bool, iidMass u (Fin.cons b x : Fin (n + 1) → Bool) *
        ((downCount (Fin.cons b x : Fin (n + 1) → Bool) : ℝ) - (n + 1 : ℕ) * u) ^ 2 =
        coinMass u b * (((if b = true then 1 else 0) - u) ^ 2 + n * (u * (1 - u))) := by
      intro b
      calc _ = ∑ x : Fin n → Bool, (coinMass u b * ((if b = true then 1 else 0) - u) ^ 2 * iidMass u x +
            2 * coinMass u b * ((if b = true then 1 else 0) - u) *
              (iidMass u x * ((downCount x : ℝ) - n * u)) +
            coinMass u b * (iidMass u x * ((downCount x : ℝ) - n * u) ^ 2)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [iidMass_cons, downCount_cons]; push_cast; ring
        _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                ← Finset.mul_sum, ← Finset.mul_sum, h0, h1, h2]; ring
    constructor
    · rw [sum_words_succ]; simp_rw [e1]; simp [coinMass]; ring
    · rw [sum_words_succ]; simp_rw [e2]; simp [coinMass]; ring

/-- Chebyshev's inequality for the down fraction under a product law. -/
lemma sum_iidMass_far {u δ : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (hδ : 0 < δ) (hn : 1 ≤ n) :
    ∑ x : Fin n → Bool, (if δ ≤ |(downCount x : ℝ) / n - u| then iidMass u x else 0) ≤
      1 / (n * δ ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := (sum_iidMass_moments u n).2
  have h : ∀ x : Fin n → Bool, (if δ ≤ |(downCount x : ℝ) / n - u| then iidMass u x else 0) ≤
      (1 / ((n : ℝ) ^ 2 * δ ^ 2)) * (iidMass u x * ((downCount x : ℝ) - n * u) ^ 2) := by
    intro x
    have hm := iidMass_nonneg h0 h1 x
    split_ifs with hx
    · have e : (downCount x : ℝ) - n * u = n * ((downCount x : ℝ) / n - u) := by field_simp
      rw [e, mul_pow, ← sq_abs ((downCount x : ℝ) / n - u)]
      have : δ ^ 2 ≤ |(downCount x : ℝ) / n - u| ^ 2 := pow_le_pow_left₀ hδ.le hx 2
      calc iidMass u x = (1 / ((n : ℝ) ^ 2 * δ ^ 2)) * (iidMass u x * (n ^ 2 * δ ^ 2)) := by field_simp
        _ ≤ _ := by gcongr
    · positivity
  refine (Finset.sum_le_sum fun x _ => h x).trans ?_
  rw [← Finset.mul_sum, h2]
  have : u * (1 - u) ≤ 1 := by nlinarith
  calc (1 / ((n : ℝ) ^ 2 * δ ^ 2)) * (n * (u * (1 - u))) = u * (1 - u) * (1 / (n * δ ^ 2)) := by
        field_simp
    _ ≤ 1 * (1 / (n * δ ^ 2)) := by gcongr
    _ = _ := one_mul _

/-- Below any exponent `b < c` the levels are eventually at most `exp (-n b)`. -/
lemma eventually_level_le {a : ℕ → ℝ} {α b : ℝ} {c : ℝ≥0∞} (ha : Levels a α c) (hb0 : 0 ≤ b)
    (hb : ENNReal.ofReal b < c) : ∀ᶠ n : ℕ in atTop, a n ≤ Real.exp (-(n * b)) := by
  filter_upwards [ha.2.2.2.2.eventually_const_lt hb, eventually_ge_atTop 1] with n hn h1
  have hp := (ha.1 n h1).1
  have hn' : (0 : ℝ) < n := by exact_mod_cast h1
  have : b < -Real.log (a n) / n := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb0).1 hn
  rw [lt_div_iff₀ hn'] at this
  rw [← Real.log_le_iff_le_exp hp]; linarith

/-- Above any exponent `b > c` the levels are eventually at least `exp (-n b)`. -/
lemma eventually_le_level {a : ℕ → ℝ} {α b : ℝ} {c : ℝ≥0∞} (ha : Levels a α c)
    (hb : c < ENNReal.ofReal b) : ∀ᶠ n : ℕ in atTop, Real.exp (-(n * b)) ≤ a n := by
  filter_upwards [ha.2.2.2.2.eventually_lt_const hb, eventually_ge_atTop 1] with n hn h1
  have hp := (ha.1 n h1).1
  have hn' : (0 : ℝ) < n := by exact_mod_cast h1
  have : -Real.log (a n) / n < b := (ENNReal.ofReal_lt_ofReal_iff'.1 hn).1
  rw [div_lt_iff₀ hn'] at this
  rw [← Real.le_log_iff_exp_le hp]; linarith

/-- The likelihood ratio of two product laws in terms of the down fraction. -/
lemma iidMass_eq_exp_mul (h0 : 0 < d) (h1 : d < 1) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hn : 1 ≤ n)
    (x : Fin n → Bool) :
    iidMass u x = Real.exp (n * (klBin u d + ((downCount x : ℝ) / n - u) *
      Real.log (u * (1 - d) / (d * (1 - u))))) * iidMass d x := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h1d : 0 < 1 - d := by linarith
  have h1u : 0 < 1 - u := by linarith
  have key : (n : ℝ) * (klBin u d + ((downCount x : ℝ) / n - u) *
      Real.log (u * (1 - d) / (d * (1 - u)))) =
      Real.log (iidMass u x) - Real.log (iidMass d x) := by
    have hk : ((n - downCount x : ℕ) : ℝ) = n - downCount x := by
      rw [Nat.cast_sub (downCount_le x)]
    unfold iidMass klBin
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, hk,
      Real.log_div hu0.ne' h0.ne', Real.log_div h1u.ne' h1d.ne',
      Real.log_div (by positivity) (by positivity), Real.log_mul hu0.ne' h1d.ne',
      Real.log_mul h0.ne' h1u.ne']
    field_simp
    ring
  rw [key, Real.exp_sub, Real.exp_log (iidMass_pos hu0 hu1 x), Real.exp_log (iidMass_pos h0 h1 x),
    div_mul_cancel₀ _ (iidMass_pos h0 h1 x).ne']

/-- Let `d < u ≤ 1` and `D(u‖d) < c`. For tests that reject with probability at most `α_n` under
`B_{n,d}`, the rejection probability under `B_{n,u}` tends to zero, uniformly over such tests. -/
lemma eventually_iidPower_le (h0 : 0 < d) (h1 : d < 1) {a : ℕ → ℝ} {α : ℝ} {c : ℝ≥0∞}
    (ha : Levels a α c) {u : ℝ} (hu : d < u) (hu1 : u ≤ 1) (hc : ENNReal.ofReal (klBin u d) < c)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ φ : (Fin n → Bool) → ℝ, (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → iidPower d φ ≤ a n →
      iidPower u φ ≤ ε := by
  have hu0 : 0 < u := h0.trans hu
  have hkl := klBin_nonneg h0 h1 hu0.le hu1
  obtain ⟨b₂, hb2, hb2c⟩ : ∃ b₂ : ℝ, klBin u d < b₂ ∧ ENNReal.ofReal b₂ < c := by
    obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    refine ⟨r, ?_, by rwa [ENNReal.ofReal_coe_nnreal]⟩
    simpa using (ENNReal.ofReal_lt_iff_lt_toReal hkl ENNReal.coe_ne_top).1 hr1
  set b₁ := (klBin u d + b₂) / 2 with hb1
  have h12 : b₁ < b₂ := by rw [hb1]; linarith
  have hk1 : klBin u d < b₁ := by rw [hb1]; linarith
  -- words on which the likelihood ratio is large have small probability
  have hbad : ∀ᶠ n : ℕ in atTop, ∑ x : Fin n → Bool,
      (if Real.exp (n * b₁) * iidMass d x < iidMass u x then iidMass u x else 0) ≤ ε / 2 := by
    rcases hu1.eq_or_lt with rfl | hu1
    · filter_upwards with n
      refine (Finset.sum_nonpos fun x _ => ?_).trans (by linarith)
      split_ifs with h
      · exfalso
        rcases (downCount_le x).eq_or_lt with hk | hk
        · have e1 : iidMass 1 x = 1 := by simp [iidMass, hk]
          have e2 : iidMass d x = d ^ n := by simp [iidMass, hk]
          have e3 : klBin 1 d = -Real.log d := by simp [klBin]
          rw [e1, e2] at h
          have : (1 : ℝ) ≤ Real.exp (n * b₁) * d ^ n := by
            rw [← Real.exp_log (pow_pos h0 n), ← Real.exp_add, Real.log_pow, Real.one_le_exp_iff]
            rw [e3] at hk1
            have : (0 : ℝ) ≤ n := by positivity
            nlinarith
          linarith
        · have : iidMass 1 x = 0 := by
            simp [iidMass, Nat.sub_ne_zero_of_lt hk]
          rw [this] at h
          exact absurd h (not_lt.2 (mul_nonneg (Real.exp_pos _).le (iidMass_nonneg h0.le h1.le x)))
      · rfl
    · set s := Real.log (u * (1 - d) / (d * (1 - u))) with hs
      have hspos : 0 < s := by
        refine Real.log_pos ?_
        rw [one_lt_div (by nlinarith)]; nlinarith
      have hδ : 0 < (b₁ - klBin u d) / s := div_pos (by linarith) hspos
      have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) * ((b₁ - klBin u d) / s) ^ 2)) atTop (𝓝 0) := by
        simp_rw [one_div]
        exact (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).inv_tendsto_atTop
      filter_upwards [ht.eventually_le_const (half_pos hε), eventually_ge_atTop 1] with n hn hn1
      refine (Finset.sum_le_sum fun x _ => ?_).trans ((sum_iidMass_far hu0.le hu1.le hδ hn1).trans hn)
      have hm := iidMass_nonneg hu0.le hu1.le x
      by_cases h : Real.exp (n * b₁) * iidMass d x < iidMass u x
      · rw [ite_eq_left h, ite_eq_left]
        rw [iidMass_eq_exp_mul h0 h1 hu0 hu1 hn1 x, mul_lt_mul_iff_left₀ (iidMass_pos h0 h1 x),
          Real.exp_lt_exp, mul_lt_mul_iff_right₀ (by exact_mod_cast hn1)] at h
        refine le_trans ?_ (le_abs_self _)
        rw [div_le_iff₀ hspos]; linarith
      · rw [ite_eq_right h]; split_ifs <;> [exact hm; rfl]
  have hsmall : Tendsto (fun n : ℕ => Real.exp (n * (b₁ - b₂))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (by linarith))
  filter_upwards [hbad, hsmall.eventually_le_const (half_pos hε),
    eventually_level_le ha (by linarith) hb2c] with n h1n h2n h3n φ hφ hlev
  have hsplit : iidPower u φ ≤ Real.exp (n * b₁) * iidPower d φ + ∑ x : Fin n → Bool,
      (if Real.exp (n * b₁) * iidMass d x < iidMass u x then iidMass u x else 0) := by
    unfold iidPower
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hm := iidMass_nonneg hu0.le hu1 x
    have hd := iidMass_nonneg h0.le h1.le x
    have he := (Real.exp_pos (n * b₁)).le
    split_ifs with h
    · have := mul_nonneg he (mul_nonneg hd (hφ x).1)
      nlinarith [(hφ x).2]
    · push Not at h
      nlinarith [(hφ x).1]
  have h4 : Real.exp (n * b₁) * iidPower d φ ≤ Real.exp (n * (b₁ - b₂)) := by
    calc _ ≤ Real.exp (n * b₁) * Real.exp (-(n * b₂)) := by gcongr; exact hlev.trans h3n
      _ = _ := by rw [← Real.exp_add]; ring_nf
  linarith

/-- Every test of level `a` for the power-utility null has rejection probability at most `a` under
`B_{n,u}` for all `0 ≤ u ≤ d`, also for `u = 0`. -/
lemma iidPower_le_level (h0 : 0 < d) {det : Bool} {a : ℝ} {φ : (Fin n → Bool) → ℝ}
    (hφ : IsTest det (powerNull d n) a φ) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ d) :
    iidPower u φ ≤ a := by
  have hcl : IsClosed {u : ℝ | iidPower u φ ≤ a} :=
    isClosed_le (continuous_iidPower φ) continuous_const
  have hsub : Set.Ioc 0 d ⊆ {u : ℝ | iidPower u φ ≤ a} := fun v hv =>
    hφ.2.2 _ ⟨v, hv.1, hv.2, fun _ => rfl⟩
  have := hcl.closure_subset_iff.2 hsub
  rw [closure_Ioc h0.ne] at this
  exact this ⟨hu0, hu⟩

lemma iidPower_zero_of_det (h0 : 0 < d) {a : ℝ} (ha : a < 1) {φ : (Fin n → Bool) → ℝ}
    (hφ : IsTest true (powerNull d n) a φ) : iidPower 0 φ = 0 := by
  have h := iidPower_le_level h0 hφ le_rfl h0.le
  have e : iidPower 0 φ = φ fun _ => false := by
    unfold iidPower
    rw [Finset.sum_eq_single fun _ => false]
    · simp [iidMass, downCount]
    · intro x _ hx
      have : downCount x ≠ 0 := by
        intro h
        apply hx
        funext i
        simp only [downCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
          forall_true_left] at h
        simpa using @h i
      simp [iidMass, this]
    · simp
  rcases hφ.2.1 rfl fun _ => false with h' | h'
  · rw [e, h']
  · rw [e, h'] at h; linarith

/-- **The pointwise upper bound.** At every frequency `u ∈ [0,1]` other than `u = z > d`, tests of
level `α_n` for the power-utility null reject under `B_{n,u}` with probability at most `f_s(u)` up to
an error that tends to zero uniformly over the tests. -/
theorem eventually_iidPower_le_cost (h0 : 0 < d) (h1 : d < 1) {a : ℕ → ℝ} {α : ℝ} {c : ℝ≥0∞}
    (ha : Levels a α c) (det : Bool) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hne : ¬ (d < u ∧ u = cutoff d c)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ φ : (Fin n → Bool) → ℝ, IsTest det (powerNull d n) (a n) φ →
      iidPower u φ ≤ cost det α (cutoff d c) u + ε := by
  have hz := le_cutoff (c := c) h0 h1
  rcases le_or_gt u d with hud | hud
  · have hcost : cost det α (cutoff d c) u = if det = true ∧ u = 0 then 0 else α := by
      rw [cost, ite_eq_right (not_lt.2 (hud.trans hz))]
    rw [hcost]
    by_cases hdet : det = true ∧ u = 0
    · obtain ⟨rfl, rfl⟩ := hdet
      filter_upwards [eventually_ge_atTop 1] with n hn φ hφ
      rw [iidPower_zero_of_det h0 (ha.1 n hn).2 hφ]
      simp [hε.le]
    · rw [ite_eq_right hdet]
      filter_upwards [ha.2.2.2.1.eventually_le_const (show α < α + ε by linarith)] with n hn φ hφ
      exact (iidPower_le_level h0 hφ hu0 hud).trans hn
  · rcases lt_trichotomy u (cutoff d c) with h | h | h
    · filter_upwards [eventually_iidPower_le h0 h1 ha hud hu1 (klBin_lt_of_lt_cutoff h0 h1 hud.le h) hε]
        with n hn φ hφ
      have := hn φ hφ.1 (iidPower_le_level h0 hφ h0.le le_rfl)
      have := cost_nonneg (det := det) (z := cutoff d c) ha.2.1 u
      linarith
    · exact absurd ⟨hud, h⟩ hne
    · filter_upwards with n φ hφ
      rw [cost, ite_eq_left h]
      have := iidPower_le_one hu0 hu1 fun x => (hφ.1 x).2
      linarith

end

end OnePriceHistoryVersusEveryRisk
