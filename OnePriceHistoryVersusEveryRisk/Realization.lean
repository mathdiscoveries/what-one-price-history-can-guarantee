/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.ZeroEntropy
public import OnePriceHistoryVersusEveryRisk.MarkovErgodic

/-!
# Sources with a prescribed prefix law and entropy rate

Interpolation between the extension with entropy rate zero and the Markov extension, and the shorter
construction for strictly positive exchangeable laws.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {n : ℕ}

/-! ## Balanced laws -/

/-- Strong connectivity depends only on the set of words of positive mass. -/
lemma IsStronglyConnected.of_support {P P' : (Fin (n + 1) → Bool) → ℝ} (h : IsStronglyConnected P)
    (hs : ∀ x, 0 < P x ↔ 0 < P' x) : IsStronglyConnected P' := by
  have he : ∀ u v, HasEdge P u v ↔ HasEdge P' u v := fun u v =>
    exists_congr fun x => and_congr (hs x) Iff.rfl
  intro u v hu hv
  have h1 := h u v (hu.imp fun w hw => hw.imp (he _ _).2 (he _ _).2)
    (hv.imp fun w hw => hw.imp (he _ _).2 (he _ _).2)
  exact Relation.ReflTransGen.mono (fun a b => (he a b).1) _ _ h1

lemma prefixLaw_iid_half_pos (n : ℕ) (x : Fin n → Bool) : 0 < prefixLaw (iidSource (1 / 2)) n x := by
  rw [prefixLaw_iidSource (by norm_num) (by norm_num)]
  exact iidMass_pos (by norm_num) (by norm_num) x

/-- The graph of a strictly positive law is strongly connected. -/
lemma isStronglyConnected_of_pos {P : (Fin (n + 1) → Bool) → ℝ} (h : ∀ x, 0 < P x) :
    IsStronglyConnected P := by
  have := isProbabilityMeasure_iidSource (q := 1 / 2) (by norm_num) (by norm_num)
  have hs := (iidSource_mem_sources (q := 1 / 2) (by norm_num) (by norm_num)).2.1
  exact (isStronglyConnected_prefixLaw hs n).of_support fun x =>
    ⟨fun _ => h x, fun _ => prefixLaw_iid_half_pos _ x⟩

lemma isBalanced_iff {P : (Fin (n + 1) → Bool) → ℝ} : IsBalanced P ↔ ∀ u : Fin n → Bool,
    P (Fin.snoc u true) + P (Fin.snoc u false) = P (Fin.cons true u) + P (Fin.cons false u) := by
  unfold IsBalanced
  simp_rw [sum_init_eq, sum_tail_eq]

lemma IsBalanced.mix {P Q : (Fin (n + 1) → Bool) → ℝ} (hP : IsBalanced P) (hQ : IsBalanced Q)
    (t : ℝ) : IsBalanced fun x => (1 - t) * P x + t * Q x := by
  rw [isBalanced_iff] at *
  intro u
  linear_combination (1 - t) * hP u + t * hQ u

lemma IsWordLaw.mix {P Q : (Fin n → Bool) → ℝ} (hP : IsWordLaw P) (hQ : IsWordLaw Q) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : IsWordLaw fun x => (1 - t) * P x + t * Q x := by
  refine ⟨fun x => ?_, ?_⟩
  · have := hP.1 x; have := hQ.1 x
    have : 0 ≤ 1 - t := by linarith
    positivity
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP.2, hQ.2]; ring

lemma firstMean_mix (P Q : (Fin (n + 1) → Bool) → ℝ) (t : ℝ) :
    firstMean (fun x => (1 - t) * P x + t * Q x) = (1 - t) * firstMean P + t * firstMean Q := by
  unfold firstMean
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

lemma isBalanced_iidMass (q : ℝ) : IsBalanced (iidMass q : (Fin (n + 1) → Bool) → ℝ) := by
  rw [isBalanced_iff]
  intro u
  simp only [iidMass_snoc, iidMass_cons]; ring

lemma firstMean_iidMass (q : ℝ) : firstMean (iidMass q : (Fin (n + 1) → Bool) → ℝ) = q := by
  unfold firstMean
  rw [sum_words_succ, Fintype.sum_bool]
  simp [iidMass_cons, coinMass, ← Finset.mul_sum, sum_iidMass]

/-- The prefix law at a shorter horizon is a marginal of the prefix law at a longer one. -/
lemma prefixLaw_marginal {μ : Measure (ℕ → Bool)} [IsProbabilityMeasure μ] {k l : ℕ} (h : k ≤ l)
    (y : Fin k → Bool) :
    prefixLaw μ k y = ∑ x : Fin l → Bool,
      if firstMoves k (wordExt x) = y then prefixLaw μ l x else 0 := by
  have h1 := integral_firstMoves (μ := μ) (n := l)
    fun x => if firstMoves k (wordExt x) = y then 1 else 0
  have h2 := integral_firstMoves (μ := μ) (n := k) fun x => if x = y then 1 else 0
  have h3 : (fun w => if firstMoves k (wordExt (firstMoves l w)) = y then (1 : ℝ) else 0) =
      fun w => if firstMoves k w = y then 1 else 0 := by
    funext w
    rw [firstMoves_eq_of_le h (firstMoves_wordExt (firstMoves l w))]
  rw [h3, h2] at h1
  simpa using h1

lemma prefixLaw_congr_of_le {μ ρ : Measure (ℕ → Bool)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] {k l : ℕ} (h : k ≤ l) (he : prefixLaw μ l = prefixLaw ρ l) :
    prefixLaw μ k = prefixLaw ρ k := by
  funext y; rw [prefixLaw_marginal h, prefixLaw_marginal h, he]

/-! ## Interpolation -/

/-- The Markov extension of a balanced law with a strongly connected graph is a source with the
conditional entropy of the last letter as its entropy rate. -/
theorem exists_markov_source {P : (Fin (n + 1) → Bool) → ℝ} (hP : IsWordLaw P) (hb : IsBalanced P)
    (hc : IsStronglyConnected P) :
    ∃ μ ∈ sources (firstMean P) (nextEntropy P), prefixLaw μ (n + 1) = P ∧ IsMarkovOfOrder n μ := by
  obtain ⟨μ, hμ, hs, he, hM⟩ := exists_markov_extension hP hb
  have h := markov_mem_sources hs hM (he ▸ hc)
  rw [he] at h
  exact ⟨μ, h, he, hM⟩

/-- **Interpolation with the window fixed.** Let `P` be a balanced probability law on words of length
`n + 1` with a strongly connected graph. Every positive entropy rate up to the conditional entropy of
its last letter is the rate of a source that is Markov of some finite order and has prefix law `P`. -/
theorem exists_source_of_pos {P : (Fin (n + 1) → Bool) → ℝ} (hP : IsWordLaw P) (hb : IsBalanced P)
    (hc : IsStronglyConnected P) {H : ℝ} (hH0 : 0 < H) (hH : H ≤ nextEntropy P) :
    ∃ μ ∈ sources (firstMean P) H, prefixLaw μ (n + 1) = P ∧ ∃ k, IsMarkovOfOrder k μ := by
  obtain ⟨μ₁, hμ₁, he₁, hM₁⟩ := exists_markov_source hP hb hc
  obtain ⟨μ₀, hμ₀, he₀⟩ := exists_source_zero_entropy P hP hb hc rfl
  have hp₁ := isProbabilityMeasure_of_mem hμ₁
  have hp₀ := isProbabilityMeasure_of_mem hμ₀
  have hs₁ := measurePreserving_of_mem hμ₁
  have hs₀ := measurePreserving_of_mem hμ₀
  obtain ⟨m, hmH, hnm⟩ := ((tendsto_nextEntropy hμ₀).eventually (eventually_lt_nhds hH0)).and
    (eventually_ge_atTop n) |>.exists
  let W : ℝ → (Fin (m + 1) → Bool) → ℝ := fun t x =>
    (1 - t) * prefixLaw μ₀ (m + 1) x + t * prefixLaw μ₁ (m + 1) x
  have hcont : Continuous fun t => nextEntropy (W t) :=
    continuous_nextEntropy.comp (by unfold W; fun_prop)
  have hW0 : nextEntropy (W 0) < H := by simpa [W] using hmH
  have hW1 : H ≤ nextEntropy (W 1) := by
    refine (hH.trans (le_nextEntropy hμ₁ m)).trans (le_of_eq ?_)
    congr 1; funext x; simp [W]
  obtain ⟨t, ⟨ht0, ht1⟩, htH⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
    ⟨hW0.le, hW1⟩
  have htH : nextEntropy (W t) = H := htH
  have ht : 0 < t := by
    refine lt_of_le_of_ne ht0 fun h => ?_
    rw [← h] at htH; exact hW0.ne htH
  have hsub : ∀ x, 0 < prefixLaw μ₀ (m + 1) x → 0 < prefixLaw μ₁ (m + 1) x := by
    intro x hx
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have h := cylMass_pos_of_subwords hM₁ (wordExt x) j fun i hi => ?_
    · rwa [cylMass_wordExt] at h
    · rw [cylMass, he₁, ← he₀]
      have h1 : cylMass μ₀ (n + 1 + i) (wordExt x) ≤ cylMass μ₀ (n + 1) (shift^[i] (wordExt x)) :=
        cylMass_le_shift hs₀ (n + 1) i (wordExt x)
      refine lt_of_lt_of_le ?_ h1
      refine lt_of_lt_of_le ?_ (cylMass_antitone (show n + 1 + i ≤ n + j + 1 by omega) _)
      rwa [cylMass_wordExt]
  have hWc : IsStronglyConnected (W t) := by
    refine (isStronglyConnected_prefixLaw hμ₁.2.1 m).of_support fun x => ?_
    have h0 := prefixLaw_nonneg μ₀ (m + 1) x
    have h1 := prefixLaw_nonneg μ₁ (m + 1) x
    have h2 : 0 ≤ 1 - t := by linarith
    constructor
    · intro hx
      exact add_pos_of_nonneg_of_pos (mul_nonneg h2 h0) (mul_pos ht hx)
    · intro hx
      by_contra hcon
      have h3 : prefixLaw μ₁ (m + 1) x = 0 := le_antisymm (not_lt.1 hcon) h1
      have h4 : prefixLaw μ₀ (m + 1) x = 0 :=
        le_antisymm (not_lt.1 fun h => hcon (hsub x h)) h0
      simp [W, h3, h4] at hx
  have hWb : IsBalanced (W t) := (isBalanced_prefixLaw hs₀ m).mix (isBalanced_prefixLaw hs₁ m) t
  obtain ⟨μ, hμ, he, hM⟩ := exists_markov_source
    ((isWordLaw_prefixLaw (m + 1)).mix (isWordLaw_prefixLaw (m + 1)) ht0 ht1) hWb hWc
  have hp := isProbabilityMeasure_of_mem hμ
  have hmean : firstMean (W t) = firstMean P := by
    rw [show firstMean (W t) = _ from firstMean_mix _ _ t, firstMean_prefixLaw, firstMean_prefixLaw,
      hμ₀.2.2.1, hμ₁.2.2.1]
    ring
  refine ⟨μ, ?_, ?_, m, hM⟩
  · rw [← hmean, ← htH]; exact hμ
  · funext y
    have hle : n + 1 ≤ m + 1 := by omega
    rw [prefixLaw_marginal hle, he]
    have h0 := prefixLaw_marginal (μ := μ₀) hle y
    have h1 := prefixLaw_marginal (μ := μ₁) hle y
    rw [he₀] at h0
    rw [he₁] at h1
    calc _ = (1 - t) * P y + t * P y := by
          conv_rhs => rw [h0]
          conv_rhs =>
            arg 2
            rw [← h0, h1]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> ring
      _ = P y := by ring

/-! ## Positive exchangeable laws -/

lemma IsExchangeable.snoc_eq_cons {P : (Fin (n + 1) → Bool) → ℝ} (h : IsExchangeable P)
    (u : Fin n → Bool) (b : Bool) : P (Fin.snoc u b) = P (Fin.cons b u) := by
  have h1 := h (finRotate (n + 1)) (Fin.cons b u)
  rw [← h1]
  exact congrArg P (Fin.snoc_eq_cons_rotate u b)

lemma IsExchangeable.isBalanced {P : (Fin (n + 1) → Bool) → ℝ} (h : IsExchangeable P) :
    IsBalanced P := by
  rw [isBalanced_iff]
  intro u
  rw [h.snoc_eq_cons, h.snoc_eq_cons]

lemma init_cons_snoc (a b : Bool) (u : Fin n → Bool) :
    (Fin.init (Fin.cons a (Fin.snoc u b : Fin (n + 1) → Bool) : Fin (n + 2) → Bool) :
      Fin (n + 1) → Bool) = Fin.cons a u := by
  rw [Fin.cons_snoc_eq_snoc_cons, Fin.init_snoc]

/-- The update of the shorter construction: after a word of law `P`, copy its first letter with
probability `1 - t`, and otherwise draw the next letter from `P` given the last `n` letters. -/
def copyLaw (P : (Fin (n + 1) → Bool) → ℝ) (t : ℝ) (x : Fin (n + 2) → Bool) : ℝ :=
  P (Fin.init x) * ((1 - t) * (if x (Fin.last (n + 1)) = x 0 then 1 else 0) +
    t * (P (Fin.tail x) / initMass P (Fin.tail (Fin.init x : Fin (n + 1) → Bool))))

lemma copyLaw_snoc (P : (Fin (n + 1) → Bool) → ℝ) (t : ℝ) (y : Fin (n + 1) → Bool) (b : Bool) :
    copyLaw P t (Fin.snoc y b) = P y * ((1 - t) * (if b = y 0 then 1 else 0) +
      t * (P (Fin.snoc (Fin.tail y) b) / initMass P (Fin.tail y))) := by
  have h1 : (Fin.tail (Fin.snoc y b : Fin (n + 2) → Bool) : Fin (n + 1) → Bool) =
      Fin.snoc (Fin.tail y) b := by
    conv_lhs => rw [← Fin.cons_self_tail y, ← Fin.cons_snoc_eq_snoc_cons, Fin.tail_cons]
  have h2 : (Fin.snoc y b : Fin (n + 2) → Bool) 0 = y 0 := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  unfold copyLaw
  rw [Fin.init_snoc, Fin.snoc_last, h1, h2]

/-- **The shorter construction for positive exchangeable laws.** Let `P` be a strictly positive
exchangeable probability law on words of length `n + 1`. Every positive entropy rate up to the
conditional entropy of its last letter is the rate of a mixing Markov source of order at most `n + 1`
with positive transitions and prefix law `P`. -/
theorem exists_markovSource_of_exchangeable {P : (Fin (n + 1) → Bool) → ℝ} (hP : IsWordLaw P)
    (hpos : ∀ x, 0 < P x) (hex : IsExchangeable P) {H : ℝ} (hH0 : 0 < H) (hH : H ≤ nextEntropy P) :
    ∃ μ ∈ markovSources (firstMean P) H (n + 1), prefixLaw μ (n + 1) = P := by
  have hm : ∀ u : Fin n → Bool, 0 < initMass P u := fun u => add_pos (hpos _) (hpos _)
  have hb := hex.isBalanced
  have hadd : ∀ t y, copyLaw P t (Fin.snoc y true) + copyLaw P t (Fin.snoc y false) = P y := by
    intro t y
    rw [copyLaw_snoc, copyLaw_snoc]
    have h := (hm (Fin.tail y)).ne'
    have h1 : P (Fin.snoc (Fin.tail y) true) / initMass P (Fin.tail y) +
        P (Fin.snoc (Fin.tail y) false) / initMass P (Fin.tail y) = 1 := by
      rw [← add_div]; exact div_self h
    have h2 : ((if true = y 0 then 1 else 0) + (if false = y 0 then 1 else 0) : ℝ) = 1 := by
      cases y 0 <;> simp
    linear_combination P y * (1 - t) * h2 + P y * t * h1
  have hbal : ∀ t, IsBalanced (copyLaw P t) := by
    intro t
    rw [isBalanced_iff]
    intro y
    rw [hadd, ← Fin.snoc_init_self y]
    set u : Fin n → Bool := Fin.init y
    set b := y (Fin.last n)
    have h1 : ∀ a, copyLaw P t (Fin.cons a (Fin.snoc u b : Fin (n + 1) → Bool)) =
        P (Fin.cons a u) * ((1 - t) * (if b = a then 1 else 0) +
          t * (P (Fin.snoc u b) / initMass P u)) := by
      intro a
      unfold copyLaw
      rw [init_cons_snoc, Fin.tail_cons, Fin.tail_cons, Fin.cons_zero,
        Fin.cons_snoc_eq_snoc_cons, Fin.snoc_last]
    have h2 : P (Fin.cons true u) / initMass P u + P (Fin.cons false u) / initMass P u = 1 := by
      rw [← add_div, ← initMass_eq_cons hb]; exact div_self (hm u).ne'
    have h3 : P (Fin.cons true u) * (if b = true then 1 else 0) +
        P (Fin.cons false u) * (if b = false then 1 else 0) = P (Fin.snoc u b) := by
      rw [hex.snoc_eq_cons]; cases b <;> simp
    rw [h1, h1]
    linear_combination -(1 - t) * h3 - t * P (Fin.snoc u b) * h2
  have hent : ∀ t, nextEntropy (copyLaw P t) = ∑ y, P y * pairEntropy
      ((1 - t) * (if true = y 0 then 1 else 0) +
        t * (P (Fin.snoc (Fin.tail y) true) / initMass P (Fin.tail y)))
      ((1 - t) * (if false = y 0 then 1 else 0) +
        t * (P (Fin.snoc (Fin.tail y) false) / initMass P (Fin.tail y))) := by
    intro t
    rw [nextEntropy_eq_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [copyLaw_snoc, copyLaw_snoc, pairEntropy_mul]
  have hE0 : nextEntropy (copyLaw P 0) = 0 := by
    rw [hent]
    refine Finset.sum_eq_zero fun y _ => ?_
    cases y 0 <;> simp [pairEntropy]
  have hE1 : nextEntropy (copyLaw P 1) = nextEntropy P := by
    rw [hent, sum_words_succ, Fintype.sum_bool, nextEntropy_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Fin.tail_cons, sub_self, zero_mul, one_mul, zero_add]
    have h := (hm u).ne'
    rw [← add_mul, ← initMass_eq_cons hb, ← pairEntropy_mul]
    congr 1 <;> field_simp
  have hcont : Continuous fun t => nextEntropy (copyLaw P t) :=
    continuous_nextEntropy.comp (by unfold copyLaw; fun_prop)
  obtain ⟨t, ⟨ht0, ht1⟩, htH⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
    (show H ∈ Set.Icc _ _ from ⟨hE0.le.trans hH0.le, hH.trans hE1.ge⟩)
  have htH : nextEntropy (copyLaw P t) = H := htH
  have ht : 0 < t := by
    refine lt_of_le_of_ne ht0 fun h => ?_
    rw [← h, hE0] at htH; exact hH0.ne htH
  have hposW : ∀ x, 0 < copyLaw P t x := by
    intro x
    refine mul_pos (hpos _) (add_pos_of_nonneg_of_pos ?_ (mul_pos ht (div_pos (hpos _) (hm _))))
    exact mul_nonneg (by linarith) (by split_ifs <;> norm_num)
  have hlaw : IsWordLaw (copyLaw P t) := by
    refine ⟨fun x => (hposW x).le, ?_⟩
    rw [sum_words_snoc, ← hP.2]
    exact Finset.sum_congr rfl fun y _ => hadd t y
  obtain ⟨μ, hμ, hs, he, hM⟩ := exists_markov_extension hlaw (hbal t)
  have hpre : prefixLaw μ (n + 1) = P := by
    funext y
    rw [← prefixLaw_snoc_add, show prefixLaw μ (n + 1 + 1) = copyLaw P t from he, hadd]
  have h := markov_mem_markovSources hs hM (he ▸ hposW)
  rw [he, htH, show firstMean (copyLaw P t) = firstMean P by
    rw [← he, ← hpre, firstMean_prefixLaw, firstMean_prefixLaw]] at h
  exact ⟨μ, h, hpre⟩

end

end OnePriceHistoryVersusEveryRisk
