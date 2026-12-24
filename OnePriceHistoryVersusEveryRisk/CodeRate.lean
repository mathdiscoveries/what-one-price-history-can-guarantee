/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Birkhoff
public import OnePriceHistoryVersusEveryRisk.Code
public import OnePriceHistoryVersusEveryRisk.Entropy
public import OnePriceHistoryVersusEveryRisk.Likelihood

/-!
# The rate of the universal code

For a stationary ergodic source, word frequencies converge almost surely, so the code length per move is
asymptotically at most the entropy rate. Together with the bound on the likelihood supremum over the
risk-averse null this gives `code_rate`.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {q H : ℝ} {μ : Measure (ℕ → Bool)}

/-! ### Word frequencies -/

/-- Almost surely every finite word `v` has its probability as limiting frequency, for all words at
once and with any fixed number `j` of positions left out at the end. -/
lemma ae_tendsto_occ [IsProbabilityMeasure μ] (hμ : Ergodic shift μ) :
    ∀ᵐ w ∂μ, ∀ (k j : ℕ) (v : Fin k → Bool),
      Tendsto (fun n : ℕ => (occ k (n - j) w v : ℝ) / n) atTop (𝓝 (prefixLaw μ k v)) := by
  have h : ∀ (k : ℕ) (v : Fin k → Bool), ∀ᵐ w ∂μ,
      Tendsto (fun n : ℕ => (occ k n w v : ℝ) / n) atTop (𝓝 (prefixLaw μ k v)) := by
    intro k v
    have h1 := tendsto_average_of_ergodic hμ
      (f := ({w | firstMoves k w = v} : Set (ℕ → Bool)).indicator fun _ => (1 : ℝ))
      ((integrable_const _).indicator (measurableSet_firstMoves_eq k v))
    rw [integral_indicator_const _ (measurableSet_firstMoves_eq k v), smul_eq_mul, mul_one] at h1
    filter_upwards [h1] with w hw
    refine hw.congr fun n => ?_
    congr 1
    simp only [occ, Set.indicator, Set.mem_ofPred_eq, Finset.sum_boole]
  filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 (h k)] with w hw k j v
  have h1 := (hw k v).comp (tendsto_sub_atTop_nat j)
  have h2 : Tendsto (fun n : ℕ => ((n - j : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h3 : Tendsto (fun n : ℕ => 1 - (j : ℝ) / n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (j + 1)] with n hn
    have : (n : ℝ) ≠ 0 := by norm_cast; omega
    rw [Nat.cast_sub (by omega)]
    field_simp
  have h4 := h1.mul h2
  rw [mul_one] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop (j + 1)] with n hn
  have : ((n - j : ℕ) : ℝ) ≠ 0 := by
    have : n - j ≠ 0 := by omega
    exact_mod_cast this
  simp only [Function.comp]
  field_simp

/-- Almost surely the observed down fraction tends to the down frequency. -/
lemma ae_tendsto_downFraction (hμ : μ ∈ sources q H) :
    ∀ᵐ w ∂μ, Tendsto (fun n : ℕ => downFraction n w) atTop (𝓝 q) := by
  have := hμ.1
  have h1 := tendsto_average_of_ergodic hμ.2.1
    (f := ({w | w 0 = true} : Set (ℕ → Bool)).indicator fun _ => (1 : ℝ))
    ((integrable_const _).indicator (measurableSet_down 0))
  rw [integral_indicator_const _ (measurableSet_down 0), smul_eq_mul, mul_one, hμ.2.2.1] at h1
  filter_upwards [h1] with w hw
  refine hw.congr fun n => ?_
  rw [downFraction, downCount_firstMoves]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Set.indicator, shift_iterate]

/-! ### Limits of the code length and of the product likelihoods -/

lemma negMulLog_scale {n : ℝ} (hn : 0 < n) (a b c : ℝ) (h : a + b = c) :
    Real.negMulLog a + Real.negMulLog b - Real.negMulLog c =
      n * (Real.negMulLog (a / n) + Real.negMulLog (b / n) - Real.negMulLog (c / n)) := by
  have key : ∀ t : ℝ, Real.negMulLog t = t / n * Real.negMulLog n + n * Real.negMulLog (t / n) := by
    intro t
    conv_lhs => rw [show t = n * (t / n) by field_simp]
    rw [Real.negMulLog_mul]
  rw [key a, key b, key c, ← h]
  ring

lemma tendsto_log_div_nat : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
    (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
  have h3 := h.mul h2
  rw [zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, id]
  field_simp

/-- The conditional entropy of the next move after `j` moves as a sum over words of length `j`. -/
lemma nextEntropy_prefixLaw_eq_sum [IsProbabilityMeasure μ] (j : ℕ) :
    nextEntropy (prefixLaw μ (j + 1)) = ∑ w : Fin j → Bool,
      (Real.negMulLog (prefixLaw μ (j + 1) (Fin.snoc w true)) +
        Real.negMulLog (prefixLaw μ (j + 1) (Fin.snoc w false)) -
        Real.negMulLog (prefixLaw μ j w)) := by
  rw [nextEntropy_prefixLaw, Finset.sum_sub_distrib]
  unfold wordEntropy
  rw [sum_words_snoc_add]

/-- **The code reaches the entropy rate.** Almost surely the code length per move is eventually at
most `H + ε`, for every `ε > 0`. -/
theorem ae_code_length_le (hμ : μ ∈ sources q H) :
    ∀ᵐ w ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      -Real.log (codeMass (firstMoves n w)) ≤ n * (H + ε) := by
  have := hμ.1
  filter_upwards [ae_tendsto_occ hμ.2.1] with w hw ε hε
  obtain ⟨j, hj⟩ := ((tendsto_nextEntropy hμ).eventually
    (gt_mem_nhds (show H < H + ε / 2 by linarith))).exists
  have hsum : Tendsto (fun n : ℕ => ∑ v : Fin j → Bool,
      (Real.negMulLog ((occ (j + 1) (n - j) w (Fin.snoc v true) : ℝ) / n) +
        Real.negMulLog ((occ (j + 1) (n - j) w (Fin.snoc v false) : ℝ) / n) -
        Real.negMulLog ((occ j (n - j) w v : ℝ) / n))) atTop
      (𝓝 (nextEntropy (prefixLaw μ (j + 1)))) := by
    rw [nextEntropy_prefixLaw_eq_sum]
    refine tendsto_finsetSum _ fun v _ => ?_
    exact (((Real.continuous_negMulLog.tendsto _).comp (hw _ j _)).add
      ((Real.continuous_negMulLog.tendsto _).comp (hw _ j _))).sub
      ((Real.continuous_negMulLog.tendsto _).comp (hw _ j _))
  have hlim : Tendsto (fun n : ℕ => (2 * j + 1) * Real.log 2 / (n : ℝ) +
      2 ^ j * (Real.log ((n : ℝ) + 1) / n) + ∑ v : Fin j → Bool,
      (Real.negMulLog ((occ (j + 1) (n - j) w (Fin.snoc v true) : ℝ) / n) +
        Real.negMulLog ((occ (j + 1) (n - j) w (Fin.snoc v false) : ℝ) / n) -
        Real.negMulLog ((occ j (n - j) w v : ℝ) / n))) atTop
      (𝓝 (0 + 2 ^ j * 0 + nextEntropy (prefixLaw μ (j + 1)))) :=
    ((tendsto_const_div_atTop_nhds_zero_nat _).add
      (tendsto_log_div_nat.const_mul _)).add hsum
  rw [mul_zero, add_zero, zero_add] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hj), eventually_gt_atTop 0] with n h1 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := neg_log_codeMass_le j (firstMoves n w) w fun t ht => by
    simp [extendWord, ht, firstMoves]
  have h3 : ∑ v : Fin j → Bool, (Real.negMulLog (occ (j + 1) (n - j) w (Fin.snoc v true)) +
        Real.negMulLog (occ (j + 1) (n - j) w (Fin.snoc v false)) -
        Real.negMulLog (occ j (n - j) w v)) = n * ∑ v : Fin j → Bool,
      (Real.negMulLog ((occ (j + 1) (n - j) w (Fin.snoc v true) : ℝ) / n) +
        Real.negMulLog ((occ (j + 1) (n - j) w (Fin.snoc v false) : ℝ) / n) -
        Real.negMulLog ((occ j (n - j) w v : ℝ) / n)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => negMulLog_scale hn' _ _ _ ?_
    exact_mod_cast occ_snoc_add j (n - j) w v
  rw [h3] at h2
  refine h2.trans ?_
  have h4 := mul_le_mul_of_nonneg_left h1.le hn'.le
  have h5 : (n : ℝ) * ((2 * j + 1) * Real.log 2 / (n : ℝ)) = (2 * j + 1) * Real.log 2 := by
    field_simp
  have h6 : (n : ℝ) * (2 ^ j * (Real.log ((n : ℝ) + 1) / n)) = 2 ^ j * Real.log ((n : ℝ) + 1) := by
    field_simp
  rw [mul_add, mul_add, h5, h6] at h4
  nlinarith

lemma log_iidMass_firstMoves {u : ℝ} (h0 : 0 < u) (h1 : u < 1) {n : ℕ} (hn : 0 < n)
    (w : ℕ → Bool) : Real.log (iidMass u (firstMoves n w)) =
      n * (downFraction n w * Real.log u + (1 - downFraction n w) * Real.log (1 - u)) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h1' : 0 < 1 - u := by linarith
  rw [iidMass, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Nat.cast_sub (downCount_le _), downFraction]
  field_simp

/-- If the down fraction tends to `q` and the parameters `u n` tend to `t ∈ (0,1)`, then the log
likelihoods of the product laws per move tend to `q log t + (1 - q) log(1 - t)`. -/
lemma tendsto_log_iidMass {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {w : ℕ → Bool}
    (hw : Tendsto (fun n : ℕ => downFraction n w) atTop (𝓝 q)) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => Real.log (iidMass (u n) (firstMoves n w)) / n) atTop
      (𝓝 (q * Real.log t + (1 - q) * Real.log (1 - t))) := by
  have h2 : Tendsto (fun n => 1 - u n) atTop (𝓝 (1 - t)) := tendsto_const_nhds.sub hu
  have h3 : Tendsto (fun n : ℕ => 1 - downFraction n w) atTop (𝓝 (1 - q)) :=
    tendsto_const_nhds.sub hw
  have h := (hw.mul (hu.log h0.ne')).add
    (h3.mul (h2.log (sub_pos.2 h1).ne'))
  refine h.congr' ?_
  filter_upwards [hu.eventually (lt_mem_nhds h0), hu.eventually (gt_mem_nhds h1),
    eventually_gt_atTop 0] with n ha hb hn
  rw [log_iidMass_firstMoves ha hb hn]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- The rate of the likelihood p-value with the universal code. It takes the place of the limit
`-n⁻¹ log M_n → ℓ_d(q)` in the written proof, of which only an upper bound on `M_n` is needed. -/
theorem code_rate {d q H : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hq0 : 0 < q) (hq1 : q < 1)
    {μ : Measure (ℕ → Bool)} (hμ : μ ∈ sources q H) :
    ∀ᵐ w ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      supLikelihood (monotoneNull d n) (firstMoves n w) ≤
        Real.exp (-(n * (surprisal d q - H - ε))) * codeMass (firstMoves n w) := by
  obtain ⟨C, hC, hM⟩ := exists_supLikelihood_le hd0 hd1
  filter_upwards [ae_code_length_le hμ, ae_tendsto_downFraction hμ] with w h1 h2 ε hε
  have ht0 : 0 < min q d := lt_min hq0 hd0
  have ht1 : min q d < 1 := (min_le_left _ _).trans_lt hq1
  have hu : Tendsto (fun n : ℕ => min (downFraction n w) d) atTop (𝓝 (min q d)) :=
    h2.min tendsto_const_nhds
  have hB := tendsto_log_iidMass ht0 ht1 h2 hu
  have hS : q * Real.log (min q d) + (1 - q) * Real.log (1 - min q d) = -surprisal d q := by
    unfold surprisal; ring
  rw [hS] at hB
  have hC' : Tendsto (fun n : ℕ => Real.log C / (n : ℝ) + 1 / 2 * (Real.log ((n : ℝ) + 1) / n)) atTop
      (𝓝 (0 + 1 / 2 * 0)) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).add (tendsto_log_div_nat.const_mul _)
  rw [mul_zero, add_zero] at hC'
  filter_upwards [h1 (ε / 3) (by positivity), eventually_gt_atTop 0,
    hB.eventually (gt_mem_nhds (show -surprisal d q < -surprisal d q + ε / 3 by linarith)),
    hC'.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity)),
    hu.eventually (lt_mem_nhds ht0), hu.eventually (gt_mem_nhds ht1)] with n a1 hn a2 a3 a4 a5
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hBpos : 0 < iidMass (min (downFraction n w) d) (firstMoves n w) := iidMass_pos a4 a5 _
  refine (hM n hn (firstMoves n w)).trans ?_
  change C * √n * iidMass (min (downFraction n w) d) (firstMoves n w) ≤ _
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  rw [← Real.log_le_log_iff (by positivity) (mul_pos (Real.exp_pos _) (codeMass_pos _)),
    Real.log_mul (by positivity) hBpos.ne', Real.log_mul hC.ne' hsq.ne',
    Real.log_mul (Real.exp_pos _).ne' (codeMass_pos _).ne', Real.log_exp, Real.log_sqrt hn'.le]
  have hl : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log hn' (by linarith)
  rw [div_lt_iff₀ hn'] at a2
  have a3' := mul_lt_mul_of_pos_left a3 hn'
  have e1 : (n : ℝ) * (Real.log C / n + 1 / 2 * (Real.log ((n : ℝ) + 1) / n)) =
      Real.log C + 1 / 2 * Real.log ((n : ℝ) + 1) := by field_simp
  rw [e1] at a3'
  nlinarith


end

end OnePriceHistoryVersusEveryRisk
