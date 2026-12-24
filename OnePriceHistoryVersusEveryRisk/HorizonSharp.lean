/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.BinomialMedian
public import OnePriceHistoryVersusEveryRisk.ExchangeableBound

/-!
# Sharpness of the longer-horizon likelihood price

Truncated tilts at the longer horizon give a lower bound for the likelihood supremum over the prefix
null. For words with about `n/(2m)` down moves this bound matches the upper bound for exchangeable
laws when `m → ∞` and `m/n → 0`.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk.LongHorizon

open MeasureTheory Filter Topology

noncomputable section

/-- The step `F_N(k) ≤ b_{N,k}(d)/(1 - r)` of the written proof, where `r = k (1 - d) / ((N - k) d)` is less
than one. The form without division does not need `r < 1`. -/
lemma lowerTail_mul_le {d : ℝ} (h0 : 0 < d) (h1 : d < 1) {N k : ℕ} (hk : k < N) (i : ℕ)
    (hi : i ≤ k) :
    lowerTail d N i * (1 - k * (1 - d) / (((N : ℝ) - k) * d)) ≤ binMass d N i := by
  set r := (k : ℝ) * (1 - d) / (((N : ℝ) - k) * d) with hr
  have hd1 : 0 < 1 - d := by linarith
  have hNk : (0 : ℝ) < (N : ℝ) - k := sub_pos.2 (by exact_mod_cast hk)
  have hr0 : 0 ≤ r := by positivity
  induction i with
  | zero =>
    have e : lowerTail d N 0 = binMass d N 0 := by simp [lowerTail_eq]
    rw [e]
    nlinarith [binMass_nonneg h0.le h1.le N 0]
  | succ i ih =>
    have ih := ih (by omega)
    rw [lowerTail_succ, add_mul]
    have hb : binMass d N i ≤ r * binMass d N (i + 1) := by
      have h2 : (N.choose (i + 1) : ℝ) * (i + 1) = N.choose i * ((N : ℝ) - i) := by
        have := Nat.choose_succ_right_eq N i
        rw [← Nat.cast_sub (by omega)]; exact_mod_cast this
      have h3 : N - i = N - (i + 1) + 1 := by omega
      have h4 : binMass d N (i + 1) * ((i + 1) * (1 - d)) = binMass d N i * (((N : ℝ) - i) * d) := by
        unfold binMass
        rw [h3, pow_succ d, pow_succ (1 - d)]
        linear_combination (d ^ i * d * (1 - d) ^ (N - (i + 1)) * (1 - d)) * h2
      have hik : ((i : ℝ) + 1) ≤ k := by exact_mod_cast hi
      have hB := binMass_nonneg h0.le h1.le N i
      have hB' := binMass_nonneg h0.le h1.le N (i + 1)
      rw [hr, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc binMass d N i * (((N : ℝ) - k) * d) ≤ binMass d N i * (((N : ℝ) - i) * d) := by
            gcongr; linarith
        _ = binMass d N (i + 1) * ((i + 1) * (1 - d)) := h4.symm
        _ ≤ binMass d N (i + 1) * (k * (1 - d)) := by gcongr
        _ = _ := by ring
    linarith

lemma lowerTail_pos {d : ℝ} (h0 : 0 < d) (h1 : d < 1) (n k : ℕ) : 0 < lowerTail d n k := by
  have hd1 : 0 < 1 - d := by linarith
  rw [lowerTail_eq]
  refine Finset.sum_pos' (fun j _ => binMass_nonneg h0.le h1.le n j) ⟨0, by simp, ?_⟩
  simp only [binMass, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
  positivity

/-- The truncated tilts at horizon `n + m`: the likelihood supremum over the prefix null at a word
`x` with `k` down moves is at least `B_{n,d}(x) (1 - d) ^ m / P(Bin(n+m,d) ≤ k)`. -/
lemma le_supLikelihood_longNull {d : ℝ} (h0 : 0 < d) (h1 : d < 1) (n m : ℕ) (x : Fin n → Bool) :
    iidMass d x * (1 - d) ^ m / lowerTail d (n + m) (downCount x) ≤
      supLikelihood (longNull d n m) x := by
  have hd1 : 0 < 1 - d := by linarith
  set k := downCount x with hk
  set F := lowerTail d (n + m) k with hF
  set B := iidMass d x * (1 - d) ^ m with hB
  have hF0 : 0 < F := lowerTail_pos h0 h1 _ _
  have hB0 : 0 < B := mul_pos (iidMass_pos h0 h1 x) (by positivity)
  set M := supLikelihood (longNull d n m) x with hM
  have hkn : k ≤ n := downCount_le x
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 → B ≤ M * (F + ε) := by
    intro ε hε0 hε1
    let g : ℕ → ℝ := fun j => if j ≤ k then 1 else ε
    have hg0 : ∀ j, 0 < g j := fun j => by simp only [g]; split_ifs <;> linarith
    have hg : Antitone g := by
      intro i j hij
      simp only [g]
      split_ifs <;> first | linarith | omega
    have hQ : (tiltLaw d g : (Fin (n + m) → Bool) → ℝ) ∈ monotoneNull d (n + m) :=
      ⟨g, hg0, hg, fun _ => rfl⟩
    have hP : prefixMarginal m (tiltLaw d g : (Fin (n + m) → Bool) → ℝ) ∈ longNull d n m :=
      ⟨_, hQ, fun _ => rfl⟩
    have h2 := le_supLikelihood h0 h1 (longNull_subset_monotoneNull h0 h1 m) hP x
    rw [← hM] at h2
    -- the word extended by up moves
    set y : Fin (n + m) → Bool := Fin.append x fun _ => false with hy
    have hyk : downCount y = k := by
      rw [hy, downCount_append]; simp [downCount, hk]
    have hyB : iidMass d y = B := by
      rw [iidMass, hyk, hB, iidMass, ← hk, show n + m - k = n - k + m by omega, pow_add]; ring
    set Z := ∑ y : Fin (n + m) → Bool, iidMass d y * g (downCount y) with hZ
    have hZ0 : 0 < Z := Finset.sum_pos (fun z _ => mul_pos (iidMass_pos h0 h1 z) (hg0 _))
      Finset.univ_nonempty
    have h3 : B / Z ≤ prefixMarginal m (tiltLaw d g : (Fin (n + m) → Bool) → ℝ) x := by
      rw [prefixMarginal_eq]
      have h4 : tiltLaw d g y = B / Z := by
        rw [tiltLaw, hyB, hyk, ← hZ]; simp [g]
      rw [← h4]
      exact Finset.single_le_sum
        (f := fun z : Fin m → Bool => tiltLaw d g (Fin.append x z))
        (fun z _ => (isWordLaw_of_mem_monotoneNull h0 h1 hQ).1 _) (Finset.mem_univ fun _ => false)
    have hZle : Z ≤ F + ε := by
      have e1 : Z = ∑ j ∈ Finset.range (n + m + 1), binMass d (n + m) j * g j := by
        rw [hZ]
        refine (sum_downCount (n + m) fun j => d ^ j * (1 - d) ^ (n + m - j) * g j).trans ?_
        exact Finset.sum_congr rfl fun j _ => by rw [binMass]; ring
      have e2 : F = ∑ j ∈ Finset.range (n + m + 1), binMass d (n + m) j * (if j ≤ k then 1 else 0) := by
        rw [hF, lowerTail_eq]
        simp only [mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
      have e3 : ε = ∑ j ∈ Finset.range (n + m + 1), binMass d (n + m) j * ε := by
        rw [← Finset.sum_mul, sum_binMass, one_mul]
      rw [e1, e2]
      conv_rhs => rw [e3]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (binMass_nonneg h0.le h1.le _ _)
      simp only [g]
      split_ifs <;> linarith
    have h5 := h3.trans h2
    rw [div_le_iff₀ hZ0] at h5
    have hM0 : 0 ≤ M := by
      by_contra hneg
      push Not at hneg
      nlinarith
    exact h5.trans (mul_le_mul_of_nonneg_left hZle hM0)
  have hlim : Tendsto (fun ε : ℝ => M * (F + ε)) (𝓝[>] 0) (𝓝 (M * F)) := by
    have : Tendsto (fun ε : ℝ => M * (F + ε)) (𝓝 0) (𝓝 (M * (F + 0))) :=
      (continuous_const.mul (continuous_const.add continuous_id)).tendsto 0
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [div_le_iff₀ hF0]
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
  exact key ε hε.1 hε.2

/-- The fitted binomial mass at `k` successes and `t` failures through the Stirling sequence. -/
lemma binMass_fit {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    binMass ((k : ℝ) / (k + t : ℕ)) (k + t) k =
      Stirling.stirlingSeq (k + t) / (Stirling.stirlingSeq k * Stirling.stirlingSeq t) *
        √(((k : ℝ) + t) / (2 * k * t)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hf : ∀ j : ℕ, 1 ≤ j → (j.factorial : ℝ) =
      Stirling.stirlingSeq j * (√(2 * j) * ((j : ℝ) / Real.exp 1) ^ j) := by
    intro j hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    rw [Stirling.stirlingSeq]; field_simp
  have hs : ∀ j : ℕ, 1 ≤ j → 0 < Stirling.stirlingSeq j := by
    intro j hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    rw [Stirling.stirlingSeq]; positivity
  have h1 := hs k hk
  have h2 := hs t ht
  have e1 : √(((k : ℝ) + t) / (2 * k * t)) = √(2 * ((k + t : ℕ) : ℝ)) / (√(2 * (k : ℝ)) * √(2 * (t : ℝ))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
    congr 1; push_cast; field_simp
  have e2 : 1 - (k : ℝ) / (k + t : ℕ) = t / (k + t : ℕ) := by push_cast; field_simp; ring
  rw [binMass, e2, Nat.add_sub_cancel_left, Nat.cast_add_choose, hf (k + t) (by omega), hf k hk,
    hf t ht, e1]
  have hkt : (0 : ℝ) < ((k + t : ℕ) : ℝ) := by push_cast; positivity
  have a1 : √(2 * (k : ℝ)) ≠ 0 := by positivity
  have a2 : √(2 * (t : ℝ)) ≠ 0 := by positivity
  simp only [div_pow, pow_add]
  field_simp

/-- Changing the fitted parameter from `k/n` to `k/(n + m)`, for `1 ≤ k < n`. -/
lemma choose_mul_fit_le {n m k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ((n + m).choose k : ℝ) * (((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k)) ≤
      binMass ((k : ℝ) / (n + m : ℕ)) (n + m) k *
        Real.exp (k * m / n - (n - k) * (k * m / (n * (n + m - k))) + m * (k / (n + m - k))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hnk : (0 : ℝ) < (n : ℝ) - k := sub_pos.2 (by exact_mod_cast hkn)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hn0 : (0 : ℝ) < n := by linarith
  have hNk : (0 : ℝ) < (n : ℝ) + m - k := by linarith
  have hN : (0 : ℝ) < (n : ℝ) + m := by linarith
  set w : ℝ := (k : ℝ) / (n + m : ℕ) with hw
  have hw' : w = k / (n + m) := by rw [hw]; push_cast; rfl
  have hw1 : 1 - w = (n + m - k) / (n + m) := by rw [hw']; field_simp
  have hw0 : 0 < w := by rw [hw']; positivity
  have hw10 : 0 < 1 - w := by rw [hw1]; positivity
  have a1 : (k : ℝ) / n ≤ w * Real.exp (m / n) := by
    have := Real.add_one_le_exp ((m : ℝ) / n)
    calc (k : ℝ) / n = w * (m / n + 1) := by rw [hw']; field_simp; ring
      _ ≤ _ := by gcongr
  have a2 : 1 - (k : ℝ) / n ≤ (1 - w) * Real.exp (-(k * m / (n * (n + m - k)))) := by
    have := Real.add_one_le_exp (-((k : ℝ) * m / (n * (n + m - k))))
    calc 1 - (k : ℝ) / n = (1 - w) * (-(k * m / (n * (n + m - k))) + 1) := by
          rw [hw1]; field_simp; ring
      _ ≤ _ := by gcongr
  have a3 : 1 ≤ (1 - w) * Real.exp (k / (n + m - k)) := by
    have := Real.add_one_le_exp ((k : ℝ) / (n + m - k))
    calc (1 : ℝ) = (1 - w) * (k / (n + m - k) + 1) := by rw [hw1]; field_simp; ring
      _ ≤ _ := by gcongr
  have b1 : ((k : ℝ) / n) ^ k ≤ w ^ k * Real.exp (k * m / n) := by
    calc ((k : ℝ) / n) ^ k ≤ (w * Real.exp (m / n)) ^ k := pow_le_pow_left₀ (by positivity) a1 k
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have b2 : (1 - (k : ℝ) / n) ^ (n - k) ≤
      (1 - w) ^ (n - k) * Real.exp (-((n - k) * (k * m / (n * (n + m - k))))) := by
    have h0 : 0 ≤ 1 - (k : ℝ) / n := by
      rw [sub_nonneg, div_le_one hn0]; linarith
    calc (1 - (k : ℝ) / n) ^ (n - k)
        ≤ ((1 - w) * Real.exp (-(k * m / (n * (n + m - k))))) ^ (n - k) :=
          pow_le_pow_left₀ h0 a2 _
      _ = _ := by
          rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_sub hkn.le]; congr 2; ring
  have b3 : 1 ≤ (1 - w) ^ m * Real.exp (m * (k / (n + m - k))) := by
    calc (1 : ℝ) ≤ ((1 - w) * Real.exp (k / (n + m - k))) ^ m := one_le_pow₀ a3
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]
  have e : n + m - k = n - k + m := by omega
  rw [binMass, e, pow_add, Real.exp_add, sub_eq_add_neg ((k : ℝ) * m / n), Real.exp_add]
  have hC : (0 : ℝ) ≤ ((n + m).choose k : ℝ) := by positivity
  have hfit0 : 0 ≤ (1 - (k : ℝ) / n) ^ (n - k) :=
    pow_nonneg (by rw [sub_nonneg, div_le_one hn0]; linarith) _
  calc ((n + m).choose k : ℝ) * (((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k))
      ≤ ((n + m).choose k : ℝ) * ((w ^ k * Real.exp (k * m / n)) *
          ((1 - w) ^ (n - k) * Real.exp (-((n - k) * (k * m / (n * (n + m - k))))))) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        exact mul_le_mul b1 b2 hfit0 (by positivity)
    _ ≤ ((n + m).choose k : ℝ) * ((w ^ k * Real.exp (k * m / n)) *
          ((1 - w) ^ (n - k) * Real.exp (-((n - k) * (k * m / (n * (n + m - k))))))) *
          ((1 - w) ^ m * Real.exp (m * (k / (n + m - k)))) :=
        le_mul_of_one_le_right (by positivity) b3
    _ = _ := by ring

lemma exists_downCount {n k : ℕ} (hk : k ≤ n) : ∃ x : Fin n → Bool, downCount x = k := by
  refine ⟨fun i => decide ((i : ℕ) < k), ?_⟩
  simp only [downCount, decide_eq_true_eq]
  rw [Fin.card_filter_val_lt]
  omega

/-- The finite lower bound for the price of a longer horizon, for a word with `k` down moves, where
`1 ≤ k < n`, `k/n < d` and `k (1 - d) ≤ (n + m - k) d`. -/
lemma le_likelihoodPrice {d : ℝ} (h0 : 0 < d) (h1 : d < 1) {n m k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hkd : (k : ℝ) / n < d) (hr : (k : ℝ) * (1 - d) / (((n : ℝ) + m - k) * d) ≤ 1) :
    (1 - (k : ℝ) * (1 - d) / (((n : ℝ) + m - k) * d)) /
        (binMass ((k : ℝ) / (n + m : ℕ)) (n + m) k *
          Real.exp (k * m / n - (n - k) * (k * m / (n * (n + m - k))) + m * (k / (n + m - k)))) ≤
      likelihoodPrice d (longNull d n m) := by
  have hd1 : 0 < 1 - d := by linarith
  obtain ⟨x, hx⟩ := exists_downCount hkn.le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hnk : (0 : ℝ) < (n : ℝ) - k := sub_pos.2 (by exact_mod_cast hkn)
  have hn0 : (0 : ℝ) < n := by linarith
  have hu1 : 0 < 1 - (k : ℝ) / n := by linarith
  set r := (k : ℝ) * (1 - d) / (((n : ℝ) + m - k) * d) with hrdef
  have hsupP : supLikelihood (powerNull d n) x =
      ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) := by
    rw [supLikelihood_powerNull h0 h1, hx, min_eq_left hkd.le, iidMass, hx]
  have hfit : 0 < ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) := by positivity
  have hC : (0 : ℝ) < ((n + m).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hF := lowerTail_pos h0 h1 (n + m) k
  have hB : 0 < iidMass d x * (1 - d) ^ m := mul_pos (iidMass_pos h0 h1 x) (by positivity)
  have hbd : binMass d (n + m) k = ((n + m).choose k : ℝ) * (iidMass d x * (1 - d) ^ m) := by
    rw [binMass, iidMass, hx, show n + m - k = n - k + m by omega, pow_add]; ring
  have hF2 := lowerTail_mul_le h0 h1 (show k < n + m by omega) k le_rfl
  push_cast at hF2
  rw [← hrdef, hbd] at hF2
  have hs := le_supLikelihood_longNull h0 h1 n m x
  rw [hx] at hs
  have h5 : (1 - r) / ((n + m).choose k : ℝ) ≤
      iidMass d x * (1 - d) ^ m / lowerTail d (n + m) k := by
    rw [div_le_div_iff₀ hC hF]; linarith
  calc _ ≤ (1 - r) / (((n + m).choose k : ℝ) *
          (((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k))) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (choose_mul_fit_le hk hkn)
    _ = (1 - r) / ((n + m).choose k : ℝ) / (((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k)) := by
        rw [div_div]
    _ ≤ supLikelihood (longNull d n m) x / supLikelihood (powerNull d n) x := by
        rw [hsupP]
        exact div_le_div_of_nonneg_right (h5.trans hs) hfit.le
    _ ≤ likelihoodPrice d (longNull d n m) :=
        le_ciSup (f := fun x => supLikelihood (longNull d n m) x / supLikelihood (powerNull d n) x)
          (Set.finite_range _).bddAbove x

/-- The lower bound, divided by `√(n/m)`, in terms of `u = k/n`, `δ = m/n` and `p = k m/n`. -/
lemma le_scaled_likelihoodPrice {d : ℝ} (h0 : 0 < d) (h1 : d < 1) {n m k : ℕ} (hk : 1 ≤ k)
    (hkn : k < n) (hm : 1 ≤ m) {u δ p : ℝ} (hu : u = k / n) (hδ : δ = m / n) (hp : p = k * m / n)
    (hkd : u < d) (hr : u / (1 + δ - u) * ((1 - d) / d) ≤ 1) :
    (1 - u / (1 + δ - u) * ((1 - d) / d)) *
        (Stirling.stirlingSeq k * Stirling.stirlingSeq (n + m - k) / Stirling.stirlingSeq (n + m)) *
        √(2 * p * (1 + δ - u) / (1 + δ)) *
        Real.exp (-(p - (1 - u) * (p / (1 + δ - u)) + p / (1 + δ - u))) ≤
      likelihoodPrice d (longNull d n m) / √((n : ℝ) / m) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hnk : (0 : ℝ) < (n : ℝ) - k := sub_pos.2 (by exact_mod_cast hkn)
  have hn0 : (0 : ℝ) < n := by linarith
  have hNk : (0 : ℝ) < (n : ℝ) + m - k := by linarith
  have er : (k : ℝ) * (1 - d) / (((n : ℝ) + m - k) * d) = u / (1 + δ - u) * ((1 - d) / d) := by
    rw [hu, hδ]
    have : 1 + (m : ℝ) / n - k / n = (n + m - k) / n := by field_simp
    rw [this]; field_simp
  have eδ : 1 + δ - u = (n + m - k) / n := by rw [hu, hδ]; field_simp
  have eδ' : 1 + δ = (n + m) / n := by rw [hδ]; field_simp
  have eE : (k : ℝ) * m / n - (n - k) * (k * m / (n * (n + m - k))) + m * (k / (n + m - k)) =
      p - (1 - u) * (p / (1 + δ - u)) + p / (1 + δ - u) := by
    rw [eδ, hp, hu]; field_simp
  have h := le_likelihoodPrice h0 h1 (m := m) hk hkn (by rw [← hu]; exact hkd) (by rw [er]; exact hr)
  rw [er, eE] at h
  obtain ⟨t, ht⟩ : ∃ t, n + m = k + t := ⟨n + m - k, by omega⟩
  have ht1 : 1 ≤ t := by omega
  have ht' : (n : ℝ) + m - k = t := by
    have : (n : ℝ) + m = k + t := by exact_mod_cast ht
    linarith
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
  have hNt : (n : ℝ) + m = k + t := by linarith
  have es : n + m - k = t := by omega
  rw [ht, binMass_fit hk ht1] at h
  rw [es, ht, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h
  have hs : ∀ j : ℕ, 1 ≤ j → 0 < Stirling.stirlingSeq j := by
    intro j hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    rw [Stirling.stirlingSeq]; positivity
  have s1 := hs k hk
  have s2 := hs t ht1
  have s3 := hs (k + t) (by omega)
  have hsq : √(2 * p * (1 + δ - u) / (1 + δ)) * √((n : ℝ) / m) = (√(((k : ℝ) + t) / (2 * k * t)))⁻¹ := by
    rw [← Real.sqrt_mul (by rw [hp, eδ, eδ']; positivity), ← Real.sqrt_inv]
    congr 1
    rw [hp, eδ, eδ', ht', hNt]; field_simp
  rw [Real.exp_neg]
  calc _ = (1 - u / (1 + δ - u) * ((1 - d) / d)) *
        (Stirling.stirlingSeq k * Stirling.stirlingSeq t / Stirling.stirlingSeq (k + t)) *
        (√(2 * p * (1 + δ - u) / (1 + δ)) * √((n : ℝ) / m)) *
        (Real.exp (p - (1 - u) * (p / (1 + δ - u)) + p / (1 + δ - u)))⁻¹ := by ring
    _ = _ := by
        rw [hsq]
        have : √(((k : ℝ) + t) / (2 * k * t)) ≠ 0 := by positivity
        field_simp

end

end OnePriceHistoryVersusEveryRisk.LongHorizon
