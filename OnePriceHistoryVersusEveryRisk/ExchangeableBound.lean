/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.StirlingRatio
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Prefix probabilities under exchangeable laws

An exchangeable law depends on a word only through its down count. Splitting by the total count and
applying the comparison of binomial coefficients bounds every prefix probability.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk.LongHorizon

open MeasureTheory Filter Topology

noncomputable section

/-- A sum over words of a function of the down count. -/
lemma sum_downCount (n : ℕ) (f : ℕ → ℝ) :
    ∑ x : Fin n → Bool, f (downCount x) = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * f j := by
  have h1 : ∑ x : Fin n → Bool, f (downCount x) = ∑ s : Finset (Fin n), f s.card := by
    refine Fintype.sum_equiv
      { toFun := fun x => Finset.univ.filter fun i => x i = true
        invFun := fun s i => decide (i ∈ s)
        left_inv := fun x => by funext i; simp
        right_inv := fun s => by ext i; simp } _ _ fun x => rfl
  rw [h1, ← Finset.powerset_univ, Finset.sum_powerset_apply_card]
  simp

lemma downCount_append {n m : ℕ} (x : Fin n → Bool) (z : Fin m → Bool) :
    downCount (Fin.append x z) = downCount x + downCount z := by
  simp only [downCount, Finset.card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- The prefix mass of `x` sums the masses of all words that extend `x`. -/
lemma prefixMarginal_eq {n : ℕ} (m : ℕ) (P : (Fin (n + m) → Bool) → ℝ) (x : Fin n → Bool) :
    prefixMarginal m P x = ∑ z : Fin m → Bool, P (Fin.append x z) := by
  have h : ∀ y : Fin (n + m) → Bool, y = Fin.append (fun i => y (Fin.castAdd m i))
      fun i => y (Fin.natAdd n i) := fun y => (Fin.append_castAdd_natAdd (f := y)).symm
  unfold prefixMarginal
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij' (fun z _ => Fin.append x z) (fun y _ i => y (Fin.natAdd n i)) ?_ ?_ ?_ ?_ ?_
  · intro z _; simp
  · intro y _; simp
  · intro z _; funext i; simp
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    conv_rhs => rw [h y]
    rw [← hy]
  · intro z _; rfl

/-- An exchangeable law takes the same value on words with the same down count. -/
lemma eq_of_downCount {n : ℕ} {P : (Fin n → Bool) → ℝ} (h : IsExchangeable P)
    {x y : Fin n → Bool} (hxy : downCount x = downCount y) : P x = P y := by
  have e : Fintype.card {i // y i = true} = Fintype.card {i // x i = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]; exact hxy.symm
  let σ : Equiv.Perm (Fin n) := (Fintype.equivOfCardEq e).extendSubtype
  have hσ : x ∘ σ = y := by
    funext i
    by_cases hi : y i = true
    · have := (Fintype.equivOfCardEq e).extendSubtype_mem i hi
      simp only [Function.comp, σ, hi]; exact this
    · have := (Fintype.equivOfCardEq e).extendSubtype_not_mem i hi
      simp only [Function.comp, σ]
      rw [Bool.not_eq_true] at hi this
      rw [hi]; exact this
  rw [← hσ, h σ x]

/-- The fitted product mass as an exponential, with `0 log 0 = 0`. -/
lemma iidMass_fit_eq_exp {n : ℕ} (x : Fin n → Bool) :
    iidMass ((downCount x : ℝ) / n) x =
      Real.exp ((downCount x : ℝ) * Real.log (downCount x / n) +
        ((n - downCount x : ℕ) : ℝ) * Real.log (((n - downCount x : ℕ) : ℝ) / n)) := by
  have hk := downCount_le x
  have key : ∀ j : ℕ, j ≤ n → ((j : ℝ) / n) ^ j = Real.exp (j * Real.log ((j : ℝ) / n)) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp
    · have : (0 : ℝ) < (j : ℝ) / n := by
        have : 0 < n := by omega
        positivity
      rw [Real.exp_nat_mul, Real.exp_log this]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have : downCount x = 0 := by omega
    simp [iidMass, this]
  · have e : 1 - (downCount x : ℝ) / n = ((n - downCount x : ℕ) : ℝ) / n := by
      rw [Nat.cast_sub hk]; field_simp
    rw [iidMass, e, key _ hk, key _ (Nat.sub_le _ _), ← Real.exp_add]

/-- Conditional on a total of `k + l` down moves among `n + m`, a word with `k` down moves has prefix
probability `(m choose l) / (n + m choose k + l)`. That is at most
`√(π/e) √((n + m)/m) B_{n,k/n}(x)`. -/
lemma choose_le_mul {n m : ℕ} (hm : 1 ≤ m) (x : Fin n → Bool) {l : ℕ} (hl : l ≤ m) :
    (m.choose l : ℝ) ≤ √(Real.pi / Real.exp 1) * √(((n : ℝ) + m) / m) *
      iidMass ((downCount x : ℝ) / n) x * ((n + m).choose (downCount x + l) : ℝ) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (downCount_le x)
  have hN : n + (l + t) = downCount x + l + (s + t) := by omega
  have hs' : n - downCount x = s := by omega
  have h := log_choose_sub_le (downCount x) s l t hm
  have hC1 : (0 : ℝ) < ((l + t).choose l : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hC2 : (0 : ℝ) < ((downCount x + l + (s + t)).choose (downCount x + l) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hm0 : (0 : ℝ) < (l : ℝ) + t := by exact_mod_cast hm
  have hN0 : (0 : ℝ) < (downCount x : ℝ) + l + (s + t) := by
    linarith [Nat.cast_nonneg (α := ℝ) (downCount x), Nat.cast_nonneg (α := ℝ) s]
  have hnk : (n : ℝ) = downCount x + s := by exact_mod_cast hs
  have hNr : ((n : ℝ) + ((l + t : ℕ) : ℝ)) / ((l + t : ℕ) : ℝ) =
      ((downCount x : ℝ) + l + (s + t)) / (l + t) := by rw [hnk]; push_cast; ring
  have e1 : √(Real.pi / Real.exp 1) = Real.exp ((Real.log Real.pi - 1) / 2) := by
    rw [Real.exp_half, Real.exp_sub, Real.exp_log Real.pi_pos]
  have e2 : √(((downCount x : ℝ) + l + (s + t)) / (l + t)) =
      Real.exp ((Real.log ((downCount x : ℝ) + l + (s + t)) - Real.log ((l : ℝ) + t)) / 2) := by
    rw [Real.exp_half, Real.exp_sub, Real.exp_log hN0, Real.exp_log hm0]
  rw [hNr, iidMass_fit_eq_exp, hs', hN, e1, e2, hnk, ← Real.exp_add, ← Real.exp_add]
  have h3 := Real.exp_le_exp.2 (sub_le_iff_le_add.1 h)
  rw [Real.exp_add, Real.exp_log hC1, Real.exp_log hC2] at h3
  exact h3

/-- The bound for exchangeable laws, by averaging over the total down count. -/
theorem prefixMarginal_le_of_isExchangeable (n m : ℕ) (hm : 1 ≤ m) (P : (Fin (n + m) → Bool) → ℝ)
    (hP : IsWordLaw P) (hex : IsExchangeable P) (x : Fin n → Bool) :
    prefixMarginal m P x ≤ √(Real.pi / Real.exp 1) * √(((n : ℝ) + m) / m) *
      iidMass ((downCount x : ℝ) / n) x := by
  classical
  set K := √(Real.pi / Real.exp 1) * √(((n : ℝ) + m) / m) * iidMass ((downCount x : ℝ) / n) x
    with hK
  have hK0 : 0 ≤ K := by
    refine mul_nonneg (by positivity) ?_
    rw [iidMass_fit_eq_exp]; positivity
  -- the common value on words with a given count
  let p : ℕ → ℝ := fun j => if h : ∃ y : Fin (n + m) → Bool, downCount y = j then P h.choose else 0
  have hp : ∀ y, P y = p (downCount y) := by
    intro y
    have h : ∃ y' : Fin (n + m) → Bool, downCount y' = downCount y := ⟨y, rfl⟩
    simp only [p, dite_eq_left h]
    exact eq_of_downCount hex h.choose_spec.symm
  have hp0 : ∀ j, 0 ≤ p j := by
    intro j
    simp only [p]
    split_ifs
    · exact hP.1 _
    · exact le_rfl
  have hsum : ∑ j ∈ Finset.range (n + m + 1), ((n + m).choose j : ℝ) * p j = 1 := by
    rw [← sum_downCount, ← hP.2]
    exact Finset.sum_congr rfl fun y _ => (hp y).symm
  rw [prefixMarginal_eq]
  simp_rw [hp, downCount_append]
  rw [sum_downCount m fun l => p (downCount x + l)]
  calc ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) * p (downCount x + l)
      ≤ ∑ l ∈ Finset.range (m + 1),
          K * (((n + m).choose (downCount x + l) : ℝ) * p (downCount x + l)) := by
        refine Finset.sum_le_sum fun l hl => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (choose_le_mul hm x (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))) (hp0 _)
    _ = K * ∑ l ∈ Finset.range (m + 1),
          ((n + m).choose (downCount x + l) : ℝ) * p (downCount x + l) := by rw [Finset.mul_sum]
    _ ≤ K * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hK0
        rw [← hsum]
        have hk := downCount_le x
        rw [← Finset.sum_image (s := Finset.range (m + 1)) (g := fun l => downCount x + l)
          (f := fun j => ((n + m).choose j : ℝ) * p j) (fun a _ b _ h => by simpa using h)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ =>
          mul_nonneg (by positivity) (hp0 j)
        intro j hj
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hj
        have := Finset.mem_range.1 hl
        exact Finset.mem_range.2 (by omega)
    _ = K := mul_one K

end

end OnePriceHistoryVersusEveryRisk.LongHorizon
