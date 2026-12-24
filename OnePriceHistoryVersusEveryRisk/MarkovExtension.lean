/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.PrefixExt

/-!
# The Markov extension of a balanced word law

A balanced probability law on words of length `n + 1` is the prefix law of a stationary Markov measure
of order at most `n`.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {n : ℕ}

/-- The mass that `P` gives to the first `n` letters. -/
def initMass (P : (Fin (n + 1) → Bool) → ℝ) (u : Fin n → Bool) : ℝ :=
  P (Fin.snoc u true) + P (Fin.snoc u false)

/-- The mass of the first `n + m` moves of `w` under the Markov extension of `P`. -/
def chainMass (P : (Fin (n + 1) → Bool) → ℝ) (w : ℕ → Bool) (m : ℕ) : ℝ :=
  initMass P (firstMoves n w) * ∏ i ∈ Finset.range m,
    (P (firstMoves (n + 1) (shift^[i] w)) / initMass P (firstMoves n (shift^[i] w)))

lemma firstMoves_succ_eq_snoc (n : ℕ) (w : ℕ → Bool) :
    firstMoves (n + 1) w = Fin.snoc (firstMoves n w) (w n) := by
  rw [← Fin.snoc_init_self (firstMoves (n + 1) w)]
  rfl

lemma firstMoves_shift_iterate_congr {k i N : ℕ} {w w' : ℕ → Bool} (h : ∀ j < N, w j = w' j)
    (hk : k + i ≤ N) : firstMoves k (shift^[i] w) = firstMoves k (shift^[i] w') :=
  firstMoves_eq_of_agree fun j hj => by
    rw [shift_iterate, shift_iterate]; exact h _ (by omega)

lemma chainMass_congr (P : (Fin (n + 1) → Bool) → ℝ) {w w' : ℕ → Bool} {m : ℕ}
    (h : ∀ j < n + m, w j = w' j) : chainMass P w m = chainMass P w' m := by
  unfold chainMass
  have h0 := firstMoves_shift_iterate_congr (k := n) (i := 0) h (by omega)
  simp only [Function.iterate_zero, id] at h0
  rw [h0]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [firstMoves_shift_iterate_congr (k := n + 1) (i := i) h (by omega),
    firstMoves_shift_iterate_congr (k := n) (i := i) h (by omega)]

lemma chainMass_succ (P : (Fin (n + 1) → Bool) → ℝ) (w : ℕ → Bool) (m : ℕ) :
    chainMass P w (m + 1) = chainMass P w m *
      (P (firstMoves (n + 1) (shift^[m] w)) / initMass P (firstMoves n (shift^[m] w))) := by
  unfold chainMass; rw [Finset.prod_range_succ]; ring

section

variable {P : (Fin (n + 1) → Bool) → ℝ}

lemma initMass_nonneg (hP : ∀ x, 0 ≤ P x) (u : Fin n → Bool) : 0 ≤ initMass P u :=
  add_nonneg (hP _) (hP _)

lemma chainMass_nonneg (hP : ∀ x, 0 ≤ P x) (w : ℕ → Bool) (m : ℕ) : 0 ≤ chainMass P w m :=
  mul_nonneg (initMass_nonneg hP _)
    (Finset.prod_nonneg fun _ _ => div_nonneg (hP _) (initMass_nonneg hP _))

lemma initMass_eq_cons (hb : IsBalanced P) (u : Fin n → Bool) :
    initMass P u = P (Fin.cons true u) + P (Fin.cons false u) := by
  have := hb u
  rwa [sum_init_eq, sum_tail_eq] at this

lemma le_initMass_init (hP : ∀ x, 0 ≤ P x) (x : Fin (n + 1) → Bool) :
    P x ≤ initMass P (Fin.init x) := by
  unfold initMass
  have h : P x = P (Fin.snoc (Fin.init x) (x (Fin.last n))) := by rw [Fin.snoc_init_self]
  rw [h]
  cases x (Fin.last n)
  · exact le_add_of_nonneg_left (hP _)
  · exact le_add_of_nonneg_right (hP _)

lemma le_initMass_tail (hP : ∀ x, 0 ≤ P x) (hb : IsBalanced P) (x : Fin (n + 1) → Bool) :
    P x ≤ initMass P (Fin.tail x) := by
  rw [initMass_eq_cons hb]
  have h : P x = P (Fin.cons (x 0) (Fin.tail x)) := by rw [Fin.cons_self_tail]
  rw [h]
  cases x 0
  · exact le_add_of_nonneg_left (hP _)
  · exact le_add_of_nonneg_right (hP _)

lemma chainMass_eq_zero (hP : ∀ x, 0 ≤ P x) (hb : IsBalanced P) (w : ℕ → Bool) (m : ℕ)
    (h : initMass P (firstMoves n (shift^[m] w)) = 0) : chainMass P w m = 0 := by
  cases m with
  | zero => simp only [Function.iterate_zero, id] at h; simp [chainMass, h]
  | succ m =>
    have h1 := le_initMass_tail hP hb (firstMoves (n + 1) (shift^[m] w))
    rw [tail_firstMoves, ← Function.iterate_succ_apply' shift m w, h] at h1
    rw [chainMass_succ, le_antisymm h1 (hP _)]
    simp

lemma chainMass_one (hP : ∀ x, 0 ≤ P x) (w : ℕ → Bool) :
    chainMass P w 1 = P (firstMoves (n + 1) w) := by
  have h := le_initMass_init hP (firstMoves (n + 1) w)
  rw [init_firstMoves] at h
  rcases (initMass_nonneg hP (firstMoves n w)).eq_or_lt with h0 | h0
  · rw [← h0] at h
    simp [chainMass, ← h0, le_antisymm h (hP _)]
  · simp only [chainMass, Finset.prod_range_one, Function.iterate_zero, id]
    field_simp

lemma chainMass_snoc (hP : ∀ x, 0 ≤ P x) (hb : IsBalanced P) (m : ℕ) (x : Fin (n + m) → Bool) :
    chainMass P (wordExt (Fin.snoc x true : Fin (n + m + 1) → Bool)) (m + 1) +
      chainMass P (wordExt (Fin.snoc x false : Fin (n + m + 1) → Bool)) (m + 1) =
        chainMass P (wordExt x) m := by
  have hag : ∀ b, ∀ j < n + m, wordExt (Fin.snoc x b : Fin (n + m + 1) → Bool) j = wordExt x j :=
    fun b j hj => wordExt_snoc_of_lt x b hj
  have h1 : ∀ b, firstMoves (n + 1) (shift^[m] (wordExt (Fin.snoc x b : Fin (n + m + 1) → Bool))) =
      Fin.snoc (firstMoves n (shift^[m] (wordExt x))) b := by
    intro b
    rw [firstMoves_succ_eq_snoc, firstMoves_shift_iterate_congr (hag b) le_rfl, shift_iterate,
      wordExt_snoc_last]
  have h2 : ∀ b, firstMoves n (shift^[m] (wordExt (Fin.snoc x b : Fin (n + m + 1) → Bool))) =
      firstMoves n (shift^[m] (wordExt x)) := fun b => firstMoves_shift_iterate_congr (hag b) le_rfl
  rw [chainMass_succ, chainMass_succ, chainMass_congr P (hag true), chainMass_congr P (hag false),
    h1, h1, h2, h2, ← mul_add, ← add_div]
  change _ * (initMass P _ / initMass P _) = _
  by_cases h0 : initMass P (firstMoves n (shift^[m] (wordExt x))) = 0
  · rw [chainMass_eq_zero hP hb _ _ h0, zero_mul]
  · rw [div_self h0, mul_one]

lemma chainMass_cons (hP : ∀ x, 0 ≤ P x) (hb : IsBalanced P) (w w₁ w₀ : ℕ → Bool)
    (h1 : shift w₁ = w) (h1' : w₁ 0 = true) (h0 : shift w₀ = w) (h0' : w₀ 0 = false) (m : ℕ) :
    chainMass P w₁ (m + 1) + chainMass P w₀ (m + 1) = chainMass P w m := by
  have key : ∀ v : ℕ → Bool, shift v = w → chainMass P v (m + 1) =
      P (Fin.cons (v 0) (firstMoves n w)) * ∏ i ∈ Finset.range m,
        (P (firstMoves (n + 1) (shift^[i] w)) / initMass P (firstMoves n (shift^[i] w))) := by
    intro v hv
    have hc : firstMoves (n + 1) v = Fin.cons (v 0) (firstMoves n w) := by
      rw [← Fin.cons_self_tail (firstMoves (n + 1) v), tail_firstMoves, hv]; rfl
    have h2 := chainMass_one hP v
    simp only [chainMass, Finset.prod_range_one, Function.iterate_zero, id] at h2
    unfold chainMass
    rw [Finset.prod_range_succ', ← hc, ← h2]
    simp only [Function.iterate_succ_apply, hv, Function.iterate_zero, id]
    ring
  rw [key w₁ h1, key w₀ h0, h1', h0', ← add_mul, ← initMass_eq_cons hb]
  rfl

/-- **The Markov extension.** Every balanced probability law `P` on words of length `n + 1` is the
prefix law of a shift-invariant probability measure that is Markov of order at most `n`. -/
theorem exists_markov_extension (hP : IsWordLaw P) (hb : IsBalanced P) :
    ∃ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ ∧ MeasurePreserving shift μ μ ∧
      prefixLaw μ (n + 1) = P ∧ IsMarkovOfOrder n μ := by
  obtain ⟨μ, hμ, hG⟩ := exists_measure_of_consistent n (fun m x => chainMass P (wordExt x) m)
    (fun m x => chainMass_nonneg hP.1 _ _) (by
      rw [← hP.2, sum_words_snoc]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [chainMass, Finset.range_zero, Finset.prod_empty, mul_one]
      rw [show firstMoves n (wordExt u) = u from firstMoves_wordExt u]
      rfl) (chainMass_snoc hP.1 hb)
  have hw : ∀ m w, prefixLaw μ (n + m) (firstMoves (n + m) w) = chainMass P w m := by
    intro m w
    rw [hG]
    refine chainMass_congr P fun j hj => ?_
    exact eq_of_firstMoves_eq (firstMoves_wordExt (firstMoves (n + m) w)) hj
  have hone : prefixLaw μ (n + 1) = P := by
    funext x
    have := hw 1 (wordExt x)
    rwa [chainMass_one hP.1, firstMoves_wordExt] at this
  refine ⟨μ, hμ, measurePreserving_shift_of_cons n fun k hk x => ?_, hone, fun m w => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hx : x = firstMoves (n + m) (wordExt x) := (firstMoves_wordExt x).symm
    let e : Bool → ℕ → Bool := fun b i => Nat.casesOn i b (wordExt x)
    have he : ∀ b, (Fin.cons b x : Fin (n + m + 1) → Bool) = firstMoves (n + (m + 1)) (e b) := by
      intro b
      funext i
      refine Fin.cases rfl (fun i => ?_) i
      rw [Fin.cons_succ]
      exact congrFun hx i
    have h1 := hw (m + 1) (e true)
    have h2 := hw (m + 1) (e false)
    rw [← he] at h1 h2
    have h3 := hw m (wordExt x)
    rw [← hx] at h3
    rw [h3, ← chainMass_cons hP.1 hb (wordExt x) (e true) (e false) rfl rfl rfl rfl, ← h1, ← h2]
    rfl
  · have h1 := hw (m + 1) w
    have h2 := hw 0 (shift^[m] w)
    have h3 := hw m w
    have h4 := hw 1 (shift^[m] w)
    rw [chainMass_one hP.1] at h4
    have h2' : prefixLaw μ n (firstMoves n (shift^[m] w)) =
        initMass P (firstMoves n (shift^[m] w)) := by
      simpa [chainMass] using h2
    rw [h2', h3, h4, show prefixLaw μ (n + m + 1) (firstMoves (n + m + 1) w) = chainMass P w (m + 1)
      from h1, chainMass_succ]
    by_cases h0 : initMass P (firstMoves n (shift^[m] w)) = 0
    · rw [chainMass_eq_zero hP.1 hb _ _ h0]; ring
    · field_simp

end

end

end OnePriceHistoryVersusEveryRisk
