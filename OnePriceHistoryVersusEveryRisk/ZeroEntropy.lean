/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.ClosedWalks
public import OnePriceHistoryVersusEveryRisk.Entropy
public import OnePriceHistoryVersusEveryRisk.TowerEntropy

/-!
# Ergodic extensions with entropy rate zero

A balanced word law with a strongly connected graph is a mixture, with nonnegative weights, of the
edge frequencies of closed walks of one common length through one common vertex. Reading these walks
along a tower over an irrational rotation gives a source with entropy rate zero.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

lemma exists_walk_of_reflTransGen {n : ℕ} {P : (Fin (n + 1) → Bool) → ℝ} {u v : Fin n → Bool}
    (h : Relation.ReflTransGen (HasEdge P) u v) :
    ∃ l, IsWalk (Fin.init : (Fin (n + 1) → Bool) → Fin n → Bool) Fin.tail (fun x => 0 < P x) u l v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl⟩
  | head h _ ih =>
    obtain ⟨x, hx, h1, h2⟩ := h
    obtain ⟨l, hl⟩ := ih
    exact ⟨x :: l, hx, h1, by rw [h2]; exact hl⟩

/-- A balanced word law with a strongly connected graph is a mixture of the edge frequencies of
finitely many closed walks with the same number `ℓ + 1` of steps and the same starting vertex `v₀`.
The mixture uses the walks `F i` with the weights `a i` for `i < k` only. -/
lemma exists_closed_walk_mixture {n : ℕ} (P : (Fin (n + 1) → Bool) → ℝ) (hP : IsWordLaw P)
    (hb : IsBalanced P) (hc : IsStronglyConnected P) :
    ∃ (ℓ k : ℕ) (F : ℕ → Fin (ℓ + 1) → Fin (n + 1) → Bool) (a : ℕ → ℝ) (v₀ : Fin n → Bool),
      (∀ i, 0 ≤ a i) ∧ ∑ i ∈ Finset.range k, a i = 1 ∧
      (∀ i, (Fin.init (F i 0) : Fin n → Bool) = v₀) ∧
      (∀ i, (Fin.tail (F i (Fin.last ℓ)) : Fin n → Bool) = v₀) ∧
      (∀ i (j : Fin ℓ), (Fin.tail (F i j.castSucc) : Fin n → Bool) = Fin.init (F i j.succ)) ∧
      ∀ x, ∑ i ∈ Finset.range k, a i * ((∑ r, if F i r = x then 1 else 0) / (ℓ + 1)) = P x := by
  classical
  obtain ⟨e₀, he₀⟩ : ∃ e, 0 < P e := by
    by_contra h
    push Not at h
    have : ∑ x, P x ≤ 0 := Finset.sum_nonpos fun x _ => h x
    linarith [hP.2]
  set v₀ : Fin n → Bool := Fin.init e₀ with hv₀
  have hv : ∃ w, HasEdge P v₀ w ∨ HasEdge P w v₀ := ⟨_, Or.inl ⟨e₀, he₀, rfl, rfl⟩⟩
  have hmem := mem_closedCone (s := (Fin.init : (Fin (n + 1) → Bool) → Fin n → Bool))
    (t := Fin.tail) hP.1 hb v₀
    (fun e he => exists_walk_of_reflTransGen (hc _ _ hv ⟨_, Or.inl ⟨e, he, rfl, rfl⟩⟩))
    (fun e he => exists_walk_of_reflTransGen (hc _ _ ⟨_, Or.inr ⟨e, he, rfl, rfl⟩⟩ hv))
  obtain ⟨k, c, g, hsum⟩ := Submodule.mem_span_set'.1 hmem
  choose l hl hw hg using fun i => (g i).2
  have hlen : ∀ i, 0 < (l i).length := fun i => List.length_pos_iff.2 (hl i)
  have hPx : ∀ x, ∑ i, (c i : ℝ) * edgeCount (l i) x = P x := by
    intro x
    rw [← hsum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, ← hg i]
    rfl
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · have := hPx e₀
      simp at this
      linarith
    · exact h
  -- the common length
  let N : ℕ := ∏ i, (l i).length
  have hN : 0 < N := Finset.prod_pos fun i _ => hlen i
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, N = ℓ + 1 := ⟨N - 1, by omega⟩
  have hdvd : ∀ i, (l i).length ∣ N := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hlen2 : ∀ i, (turns (l i) (N / (l i).length)).length = ℓ + 1 := fun i => by
    rw [length_turns, Nat.div_mul_cancel (hdvd i), hℓ]
  choose F h1 h2 h3 h4 using fun i => ((hw i).turns (N / (l i).length)).exists_steps (hlen2 i)
  let ix : ℕ → Fin k := fun i => if h : i < k then ⟨i, h⟩ else ⟨0, hk⟩
  have hix : ∀ i : Fin k, ix i = i := fun i => by simp [ix]
  refine ⟨ℓ, k, fun i => F (ix i), fun i => (c (ix i) : ℝ) * (l (ix i)).length, v₀,
    fun i => by positivity, ?_, fun i => h1 _, fun i => h2 _, fun i j => h3 _ j, fun x => ?_⟩
  · rw [Finset.sum_range fun i => (c (ix i) : ℝ) * (l (ix i)).length]
    simp_rw [hix, ← sum_edgeCount, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hPx]
    exact hP.2
  · rw [Finset.sum_range fun i => (c (ix i) : ℝ) * (l (ix i)).length *
      ((∑ r, if F (ix i) r = x then 1 else 0) / ((ℓ : ℝ) + 1)), ← hPx x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hix, h4 i x, edgeCount_turns, Pi.smul_apply, smul_eq_mul, Nat.cast_div_charZero (hdvd i)]
    have e1 : ((ℓ : ℝ) + 1) = N := by rw [hℓ]; push_cast; ring
    have e2 : ((l i).length : ℝ) ≠ 0 := by exact_mod_cast (hlen i).ne'
    have e3 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [e1]
    field_simp

/-- Every balanced word law with a strongly connected graph is the prefix law of a stationary ergodic
source with entropy rate zero. -/
theorem exists_source_zero_entropy {n : ℕ} {q : ℝ} (P : (Fin (n + 1) → Bool) → ℝ)
    (hP : IsWordLaw P) (hb : IsBalanced P) (hc : IsStronglyConnected P) (hq : firstMean P = q) :
    ∃ μ ∈ sources q 0, prefixLaw μ (n + 1) = P := by
  obtain ⟨ℓ, k, F, a, v₀, ha, h1, hs, ht, hst, hPx⟩ := exists_closed_walk_mixture P hP hb hc
  have hE : ∀ p : Fin (ℓ + 1) × UnitAddCircle,
      (Fin.tail (towerWord F a k p) : Fin n → Bool) = Fin.init (towerWord F a k (towerStep p)) := by
    rintro ⟨r, y⟩
    by_cases hr : r = Fin.last ℓ
    · subst hr
      simp only [towerStep, towerWord, ite_true, Fin.last_add_one]
      rw [ht, hs]
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hr
      simp only [towerStep, towerWord, ite_eq_right hr, Fin.coeSucc_eq_succ]
      exact hst _ j
  have hprefix : prefixLaw (towerSource F a k) (n + 1) = P := by
    funext x
    rw [prefixLaw_towerSource ha h1 hE, hPx]
  refine ⟨towerSource F a k, ⟨inferInstance, ergodic_towerSource F a k, ?_,
    tendsto_entropy_towerSource⟩, hprefix⟩
  have h2 := integral_firstMoves (μ := towerSource F a k) (n := n + 1)
    fun x => if x 0 = true then 1 else 0
  have h3 := integral_indicator_const (μ := towerSource F a k) (1 : ℝ) (measurableSet_down 0)
  rw [smul_eq_mul, mul_one] at h3
  rw [← h3, ← hq, firstMean, ← hprefix]
  refine Eq.trans ?_ (h2.trans (Finset.sum_congr rfl fun x _ => by simp))
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  by_cases h : w 0 = true <;> simp [Set.indicator, firstMoves, h]

end

end OnePriceHistoryVersusEveryRisk
