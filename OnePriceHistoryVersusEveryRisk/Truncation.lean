/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Nulls

/-!
# Truncated tilts and the likelihood suprema

The likelihood suprema over the risk-averse and the power-utility null at a word. The first uses the
product law conditioned on a bounded down count, the second the best product fit with parameter at
most `d`.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {d : ℝ} {n : ℕ}

/-- The binomial distribution function `F_n(k) = P(Bin(n,d) ≤ k)`. -/
def lowerTail (d : ℝ) (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * d ^ j * (1 - d) ^ (n - j)

/-- There are `n.choose j` words of length `n` with down count `j`. -/
lemma card_downCount_eq (n j : ℕ) :
    (Finset.univ.filter fun y : Fin n → Bool => downCount y = j).card = n.choose j := by
  conv_rhs => rw [← Finset.card_fin n, ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun y => Finset.univ.filter fun i => y i = true)
    (fun s i => decide (i ∈ s)) ?_ ?_ ?_ ?_
  · intro y hy
    have h : downCount y = j := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    exact Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, h⟩)
  · intro s hs
    have h := (Finset.mem_powersetCard.1 (Finset.mem_coe.1 hs)).2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    simpa [downCount] using h
  · intro y _
    funext i
    simp
  · intro s _
    ext i
    simp

/-- A sum over words of a function of the down count, taken count by count. -/
lemma sum_downCount (n : ℕ) (f : ℕ → ℝ) :
    ∑ y : Fin n → Bool, f (downCount y) = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * f j := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := fun y : Fin n → Bool => downCount y)
    (fun y _ => Finset.mem_range.2 (Nat.lt_succ_of_le (downCount_le y)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f j) fun y hy => by rw [(Finset.mem_filter.1 hy).2],
    Finset.sum_const, card_downCount_eq, nsmul_eq_mul]

/-- The distribution function as a sum of product masses over words, for every `k`. -/
lemma lowerTail_eq_sum_words (d : ℝ) (n k : ℕ) :
    lowerTail d n k = ∑ y : Fin n → Bool, if downCount y ≤ k then iidMass d y else 0 := by
  have h := sum_downCount n fun j => if j ≤ k then d ^ j * (1 - d) ^ (n - j) else 0
  simp only [iidMass]
  rw [h, lowerTail]
  have h1 : ∀ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * d ^ j * (1 - d) ^ (n - j) =
      (n.choose j : ℝ) * (if j ≤ k then d ^ j * (1 - d) ^ (n - j) else 0) := by
    intro j hj
    rw [ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), mul_assoc]
  rw [Finset.sum_congr rfl h1]
  rcases le_total k n with hkn | hkn
  · refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    rw [ite_eq_right (fun hjk => hj (Finset.mem_range.2 (by omega))), mul_zero]
  · refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_).symm
    rw [Nat.choose_eq_zero_of_lt (by simpa using hj)]
    simp

lemma lowerTail_pos (h0 : 0 < d) (h1 : d < 1) (n k : ℕ) : 0 < lowerTail d n k := by
  have h1' : 0 < 1 - d := by linarith
  refine Finset.sum_pos' (fun j _ => by positivity) ⟨0, by simp, ?_⟩
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul]
  positivity

lemma lowerTail_mono (h0 : 0 < d) (h1 : d < 1) (n : ℕ) : Monotone (lowerTail d n) := by
  intro i j hij
  have h1' : 0 < 1 - d := by linarith
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    fun l _ _ => by positivity

lemma lowerTail_le_one (h0 : 0 < d) (h1 : d < 1) (n k : ℕ) : lowerTail d n k ≤ 1 := by
  rw [lowerTail_eq_sum_words, ← sum_iidMass d n]
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs
  · exact le_rfl
  · exact iidMass_nonneg h0.le h1.le y

/-- The product law `B_{n,d}` conditioned on a down count of at most `j`. -/
def truncLaw (d : ℝ) {n : ℕ} (j : ℕ) (x : Fin n → Bool) : ℝ :=
  if downCount x ≤ j then iidMass d x / lowerTail d n j else 0

/-- The conditional laws `B_{n,d}(· | K ≤ j)` are limits of laws in the risk-averse null: the tilts by
`k ↦ 1_{k ≤ j} + ε` converge to it at every word as `ε` decreases to `0`. -/
lemma tendsto_tiltLaw_truncLaw (h0 : 0 < d) (h1 : d < 1) (j : ℕ) (x : Fin n → Bool) :
    (∀ ε : ℝ, 0 < ε →
      (tiltLaw d (fun k => (if k ≤ j then 1 else 0) + ε) : (Fin n → Bool) → ℝ) ∈
        monotoneNull d n) ∧
    Tendsto (fun ε : ℝ => tiltLaw d (fun k => (if k ≤ j then 1 else 0) + ε) x) (𝓝[>] 0)
      (𝓝 (truncLaw d j x)) := by
  refine ⟨fun ε hε => ⟨_, fun k => ?_, ?_, fun _ => rfl⟩, ?_⟩
  · split_ifs <;> linarith
  · intro a b hab
    dsimp only
    split_ifs with h2 h3
    · exact le_rfl
    · exact absurd (hab.trans h2) h3
    · linarith
    · exact le_rfl
  · have hZ : ∀ ε : ℝ, ∑ y : Fin n → Bool, iidMass d y * ((if downCount y ≤ j then 1 else 0) + ε) =
        lowerTail d n j + ε := by
      intro ε
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_iidMass, one_mul,
        lowerTail_eq_sum_words, mul_ite, mul_one, mul_zero]
    simp_rw [tiltLaw, hZ]
    have hF := lowerTail_pos h0 h1 n j
    have hc : ContinuousAt (fun ε : ℝ => iidMass d x * ((if downCount x ≤ j then 1 else 0) + ε) /
        (lowerTail d n j + ε)) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simpa using hF.ne'
    have h2 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [add_zero, mul_ite, mul_one, mul_zero, ite_div, zero_div] at h2
    simpa only [truncLaw] using h2

lemma sum_truncLaw (h0 : 0 < d) (h1 : d < 1) (j : ℕ) : ∑ x : Fin n → Bool, truncLaw d j x = 1 := by
  have h : ∀ x : Fin n → Bool, truncLaw d j x =
      (if downCount x ≤ j then iidMass d x else 0) / lowerTail d n j := by
    intro x; rw [truncLaw]; split_ifs <;> simp
  simp_rw [h, ← Finset.sum_div, ← lowerTail_eq_sum_words]
  exact div_self (lowerTail_pos h0 h1 n j).ne'

/-- Summation by differences from `i` on. -/
lemma sum_range_ite_sub (h : ℕ → ℝ) {i m : ℕ} (hi : i ≤ m) :
    ∑ j ∈ Finset.range (m + 1), (if i ≤ j then h j - h (j + 1) else 0) = h i - h (m + 1) := by
  induction m, hi using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, ite_eq_left le_rfl, zero_add]
    intro j hj
    exact ite_eq_right (by simpa using hj)
  | succ N hN ih =>
    rw [Finset.sum_range_succ, ih, ite_eq_left (by omega)]
    ring

/-- Every positive nonincreasing tilt is a mixture of the conditional laws `B_{n,d}(· | K ≤ j)`,
`0 ≤ j ≤ n`. With `g(n+1)` replaced by `0`, the weight of `j` is `(g j - g (j+1)) F_n(j) / Z_g`. -/
lemma tiltLaw_eq_sum_truncLaw (h0 : 0 < d) (h1 : d < 1) {g : ℕ → ℝ} (hg : ∀ k, 0 < g k)
    (hga : Antitone g) :
    ∃ w : ℕ → ℝ, (∀ j, w j = (g j - if j < n then g (j + 1) else 0) * lowerTail d n j /
        ∑ y : Fin n → Bool, iidMass d y * g (downCount y)) ∧
      (∀ j, 0 ≤ w j) ∧ ∑ j ∈ Finset.range (n + 1), w j = 1 ∧
      ∀ x : Fin n → Bool, tiltLaw d g x = ∑ j ∈ Finset.range (n + 1), w j * truncLaw d j x := by
  set Z := ∑ y : Fin n → Bool, iidMass d y * g (downCount y) with hZdef
  have hZ : 0 < Z := tiltSum_pos h0 h1 hg
  set e : ℕ → ℝ := fun j => g j - if j < n then g (j + 1) else 0 with he
  have he0 : ∀ j, 0 ≤ e j := by
    intro j
    simp only [he]
    split_ifs
    · exact sub_nonneg.2 (hga (Nat.le_succ j))
    · simpa using (hg j).le
  have htel : ∀ i, i ≤ n → ∑ j ∈ Finset.range (n + 1), (if i ≤ j then e j else 0) = g i := by
    intro i hi
    have h := sum_range_ite_sub (fun j => if j ≤ n then g j else 0) hi
    simp only [hi, ite_true, Nat.not_succ_le_self, ite_false, sub_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    simp only [he, hj', ite_true, Nat.succ_le_iff]
  have hx : ∀ x : Fin n → Bool, tiltLaw d g x =
      ∑ j ∈ Finset.range (n + 1), e j * lowerTail d n j / Z * truncLaw d j x := by
    intro x
    have h2 : ∀ j ∈ Finset.range (n + 1), e j * lowerTail d n j / Z * truncLaw d j x =
        iidMass d x / Z * (if downCount x ≤ j then e j else 0) := by
      intro j _
      have hF := (lowerTail_pos h0 h1 n j).ne'
      rw [truncLaw]
      split_ifs
      · field_simp
      · simp
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, htel _ (downCount_le x), tiltLaw]
    ring
  refine ⟨fun j => e j * lowerTail d n j / Z, fun _ => rfl, fun j =>
    div_nonneg (mul_nonneg (he0 j) (lowerTail_pos h0 h1 n j).le) hZ.le, ?_, hx⟩
  have h3 := (isWordLaw_of_mem_monotoneNull (n := n) h0 h1 ⟨g, hg, hga, fun _ => rfl⟩).2
  simp_rw [hx] at h3
  rw [Finset.sum_comm] at h3
  simp_rw [← Finset.mul_sum, sum_truncLaw h0 h1, mul_one] at h3
  exact h3

lemma supLikelihood_monotoneNull (h0 : 0 < d) (h1 : d < 1) (x : Fin n → Bool) :
    supLikelihood (monotoneNull d n) x = iidMass d x / lowerTail d n (downCount x) := by
  have hF := lowerTail_pos h0 h1 n (downCount x)
  refine le_antisymm ?_ ?_
  · refine supLikelihood_le ⟨_, iidMass_mem_monotoneNull h0 h1⟩ ?_
    rintro P ⟨g, hg, hga, h⟩
    have hZ := tiltSum_pos (n := n) h0 h1 hg
    rw [h x, tiltLaw, div_le_div_iff₀ hZ hF, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (iidMass_nonneg h0.le h1.le x)
    rw [lowerTail_eq_sum_words, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs with hy
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hga hy) (iidMass_nonneg h0.le h1.le y)
    · rw [mul_zero]
      exact mul_nonneg (iidMass_nonneg h0.le h1.le y) (hg _).le
  · obtain ⟨hm, ht⟩ := tendsto_tiltLaw_truncLaw h0 h1 (downCount x) x
    rw [truncLaw, ite_eq_left le_rfl] at ht
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact le_supLikelihood h0 h1 subset_rfl (hm ε hε) x

/-- Moving the parameter `v` of a product law away from the observed down fraction lowers the mass of
the word. -/
lemma iidMass_le_of_mode {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 < v) (hv1 : v < 1)
    (x : Fin n → Bool) (h : (u - v) * (downCount x - n * v) ≤ 0) : iidMass u x ≤ iidMass v x := by
  have hk := downCount_le x
  have hv1' : 0 < 1 - v := by linarith
  set k := downCount x with hkdef
  have hnk : ((n - k : ℕ) : ℝ) = n - k := by push_cast [hk]; ring
  have e1 : u ^ k ≤ v ^ k * Real.exp (k * (u / v - 1)) := by
    rw [Real.exp_nat_mul, ← mul_pow]
    refine pow_le_pow_left₀ hu0 ?_ k
    have := Real.add_one_le_exp (u / v - 1)
    calc u = v * (u / v - 1 + 1) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hv0.le
  have e2 : (1 - u) ^ (n - k) ≤ (1 - v) ^ (n - k) *
      Real.exp ((n - k : ℕ) * ((1 - u) / (1 - v) - 1)) := by
    rw [Real.exp_nat_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by linarith) ?_ _
    have := Real.add_one_le_exp ((1 - u) / (1 - v) - 1)
    calc 1 - u = (1 - v) * ((1 - u) / (1 - v) - 1 + 1) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hv1'.le
  have hexp : (k : ℝ) * (u / v - 1) + (n - k : ℕ) * ((1 - u) / (1 - v) - 1) =
      (u - v) * (k - n * v) / (v * (1 - v)) := by
    rw [hnk]; field_simp; ring
  calc iidMass u x ≤ (v ^ k * Real.exp (k * (u / v - 1))) *
        ((1 - v) ^ (n - k) * Real.exp ((n - k : ℕ) * ((1 - u) / (1 - v) - 1))) :=
        mul_le_mul e1 e2 (pow_nonneg (by linarith) _)
          (mul_nonneg (pow_nonneg hv0.le _) (Real.exp_pos _).le)
    _ = iidMass v x * Real.exp ((u - v) * (k - n * v) / (v * (1 - v))) := by
        rw [← hexp, Real.exp_add, iidMass]; ring
    _ ≤ iidMass v x * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (iidMass_nonneg hv0.le hv1.le x)
        exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg h (mul_pos hv0 hv1').le)
    _ = iidMass v x := mul_one _

lemma iidMass_zero_eq_one {x : Fin n → Bool} (hx : downCount x = 0) : iidMass 0 x = 1 := by
  simp [iidMass, hx]

/-- Among the parameters in `[0,d]`, the product law of parameter `min(K(x)/n, d)` gives the word `x`
the largest mass. -/
lemma iidMass_le_iidMass_min (h1 : d < 1) {u : ℝ} (hu0 : 0 ≤ u) (hud : u ≤ d) (x : Fin n → Bool) :
    iidMass u x ≤ iidMass (min ((downCount x : ℝ) / n) d) x := by
  have hk := downCount_le x
  rcases Nat.eq_zero_or_pos (downCount x) with hx | hx
  · rw [hx, Nat.cast_zero, zero_div, min_eq_left (hu0.trans hud), iidMass_zero_eq_one hx,
      iidMass, hx, pow_zero, one_mul]
    exact pow_le_one₀ (by linarith) (by linarith)
  have hn : (0 : ℝ) < n := by exact_mod_cast hx.trans_le hk
  have hx' : (0 : ℝ) < downCount x := by exact_mod_cast hx
  rcases hu0.eq_or_lt with rfl | hu0'
  · rw [iidMass, zero_pow hx.ne', zero_mul]
    exact iidMass_nonneg (le_min (by positivity) hud) ((min_le_right _ _).trans h1.le) x
  have h0 : 0 < d := hu0'.trans_le hud
  refine iidMass_le_of_mode hu0 (by linarith) (lt_min (by positivity) h0)
    ((min_le_right _ _).trans_lt h1) x ?_
  rcases le_total ((downCount x : ℝ) / n) d with h | h
  · rw [min_eq_left h, mul_div_cancel₀ _ hn.ne', sub_self, mul_zero]
  · rw [min_eq_right h]
    rw [le_div_iff₀ hn] at h
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

lemma supLikelihood_powerNull (h0 : 0 < d) (h1 : d < 1) (x : Fin n → Bool) :
    supLikelihood (powerNull d n) x = iidMass (min ((downCount x : ℝ) / n) d) x := by
  have hsub := powerNull_subset_monotoneNull (n := n) h0 h1
  refine le_antisymm ?_ ?_
  · refine supLikelihood_le (N := powerNull d n) ⟨iidMass d, d, h0, le_rfl, fun _ => rfl⟩ ?_
    rintro P ⟨u, hu0, hud, h⟩
    rw [h x]
    exact iidMass_le_iidMass_min h1 hu0.le hud x
  · rcases (le_min (by positivity) h0.le :
      (0 : ℝ) ≤ min ((downCount x : ℝ) / n) d).eq_or_lt with hz | hz
    · rw [← hz]
      have hc : Continuous fun u : ℝ => iidMass u x := by unfold iidMass; fun_prop
      refine le_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
      filter_upwards [Ioo_mem_nhdsGT h0] with u hu
      exact le_supLikelihood h0 h1 hsub ⟨u, hu.1, hu.2.le, fun _ => rfl⟩ x
    · exact le_supLikelihood h0 h1 hsub ⟨_, hz, min_le_right _ _, fun _ => rfl⟩ x

end

end OnePriceHistoryVersusEveryRisk
