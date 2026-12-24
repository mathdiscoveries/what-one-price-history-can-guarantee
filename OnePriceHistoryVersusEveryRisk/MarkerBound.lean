/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Marker

/-!
# A bound for the conditional p-value of the score

For down fractions in `[δ, 1 - δ]` with `δ > 0`, the proportion of words of a given down count without a
marker is bounded explicitly. Conditioning on the down count costs at most a factor `n + 1`, because the
count is at its mode when the parameter is the down fraction. Together with the counts of first markers
this bounds the conditional p-value of the score by the score itself plus an explicit error. For fixed
`δ < 1` this error tends to zero, as shown in `MarkerLimits`.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

namespace Marker

variable {n : ℕ}

lemma iidMass_append_block (u : ℝ) {m N : ℕ} (p : Fin m → Bool) (y : Fin N → Bool) :
    iidMass u (Fin.append p y) = iidMass u p * iidMass u y := by
  simp [iidMass_eq_prod, Fin.prod_univ_add]

lemma sum_words_append_block {m N : ℕ} (f : (Fin (m + N) → Bool) → ℝ) :
    ∑ x, f x = ∑ p : Fin m → Bool, ∑ y : Fin N → Bool, f (Fin.append p y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv m N) _ _ fun _ => rfl).symm

/-- The block pattern of length `m`. -/
def blockPattern (m : ℕ) : Fin m → Bool := fun i => decide ((i : ℕ) = 0)

lemma le_iidMass_blockPattern {δ u : ℝ} (hδ : 0 ≤ δ) (h0 : δ ≤ u) (h1 : u ≤ 1 - δ) (m : ℕ) :
    δ ^ m ≤ iidMass u (blockPattern m) := by
  rw [iidMass_eq_prod]
  calc δ ^ m = ∏ _i : Fin m, δ := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hδ) fun i _ => by
      unfold coinMass; split_ifs <;> linarith

lemma blockAt_append_zero {m N : ℕ} (y : Fin N → Bool) :
    BlockAt m (Fin.append (blockPattern m) y) 0 := by
  refine ⟨by omega, fun i _ hi => ?_⟩
  obtain ⟨i, hi'⟩ := i
  have h : (⟨i, hi'⟩ : Fin (m + N)) = Fin.castAdd N ⟨i, by simpa using hi⟩ := rfl
  rw [h, Fin.append_left]
  rfl

lemma blockAt_append_add {m N : ℕ} (p : Fin m → Bool) (y : Fin N → Bool) {j : ℕ}
    (h : BlockAt m y j) : BlockAt m (Fin.append p y) (m + j) := by
  refine ⟨by have := h.1; omega, fun i hi hi' => ?_⟩
  obtain ⟨i, hiN⟩ := i
  simp only at hi hi'
  have e : (⟨i, hiN⟩ : Fin (m + N)) = Fin.natAdd m ⟨i - m, by omega⟩ := by
    ext; simp; omega
  rw [e, Fin.append_right, h.2 _ (by simp; omega) (by simp; omega)]
  simp only [decide_eq_decide, Fin.val_natAdd]
  omega

open scoped Classical in
/-- Under `N` independent moves with down probability `u`, where `0 ≤ δ ≤ u ≤ 1 - δ` and `t m ≤ N`, the
probability of no block of length `m` is at most `(1 - δ ^ m) ^ t`. The proof cuts the first `t m`
places into `t` disjoint pieces. -/
lemma noBlock_mass_le {δ u : ℝ} (hδ : 0 ≤ δ) (h0 : δ ≤ u) (h1 : u ≤ 1 - δ) (m t : ℕ) :
    ∀ {N : ℕ}, t * m ≤ N →
      ∑ y : Fin N → Bool, (if ∀ j, ¬ BlockAt m y j then iidMass u y else 0) ≤ (1 - δ ^ m) ^ t := by
  have hu0 : 0 ≤ u := hδ.trans h0
  have hu1 : u ≤ 1 := by linarith
  have hδm : δ ^ m ≤ 1 := pow_le_one₀ hδ (by linarith)
  induction t with
  | zero =>
    intro N _
    rw [pow_zero, ← sum_iidMass u N]
    exact Finset.sum_le_sum fun y _ => by split_ifs; exacts [le_rfl, iidMass_nonneg hu0 hu1 y]
  | succ t ih =>
    intro N hN
    obtain ⟨N, rfl⟩ : ∃ N', N = m + N' := ⟨N - m, by rw [Nat.succ_mul] at hN; omega⟩
    rw [sum_words_append_block]
    calc _ ≤ ∑ p : Fin m → Bool, ∑ y : Fin N → Bool,
          (if p = blockPattern m then 0 else iidMass u p) *
            (if ∀ j, ¬ BlockAt m y j then iidMass u y else 0) := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun y _ => ?_
          have hp := iidMass_nonneg hu0 hu1 p
          have hy := iidMass_nonneg hu0 hu1 y
          by_cases hc : ∀ j, ¬ BlockAt m (Fin.append p y) j
          · have hc1 : p ≠ blockPattern m := by
              rintro rfl; exact hc 0 (blockAt_append_zero y)
            have hc2 : ∀ j, ¬ BlockAt m y j := fun j hj => hc _ (blockAt_append_add p y hj)
            rw [ite_eq_left hc, ite_eq_right hc1, ite_eq_left hc2, iidMass_append_block]
          · rw [ite_eq_right hc]
            refine mul_nonneg ?_ ?_ <;> split_ifs <;> first | exact le_rfl | assumption
      _ = (∑ p : Fin m → Bool, if p = blockPattern m then 0 else iidMass u p) *
            ∑ y : Fin N → Bool, (if ∀ j, ¬ BlockAt m y j then iidMass u y else 0) := by
          rw [Finset.sum_mul_sum]
      _ ≤ (1 - δ ^ m) * (1 - δ ^ m) ^ t := by
          have e : (∑ p : Fin m → Bool, if p = blockPattern m then 0 else iidMass u p) =
              1 - iidMass u (blockPattern m) := by
            rw [← sum_iidMass u m, ← Finset.add_sum_erase _ _ (Finset.mem_univ (blockPattern m)),
              ← Finset.add_sum_erase _ (iidMass u) (Finset.mem_univ (blockPattern m))]
            simp only [ite_true, zero_add, add_sub_cancel_left]
            exact Finset.sum_congr rfl fun p hp => ite_eq_right (Finset.ne_of_mem_erase hp)
          have h3 := le_iidMass_blockPattern hδ h0 h1 m
          refine mul_le_mul (by rw [e]; linarith) (ih (by rw [Nat.succ_mul] at hN; omega)) ?_
            (by linarith)
          exact Finset.sum_nonneg fun y _ => by
            split_ifs; exacts [iidMass_nonneg hu0 hu1 y, le_rfl]
      _ = (1 - δ ^ m) ^ (t + 1) := by ring

/-- The binomial mass `P(Bin(n,u) = j)`. -/
def countMass (u : ℝ) (n j : ℕ) : ℝ := n.choose j * u ^ j * (1 - u) ^ (n - j)

lemma countMass_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (n j : ℕ) : 0 ≤ countMass u n j := by
  have : 0 ≤ 1 - u := by linarith
  unfold countMass; positivity

lemma sum_countMass (u : ℝ) (n : ℕ) : ∑ j ∈ Finset.range (n + 1), countMass u n j = 1 := by
  have h := add_pow u (1 - u) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  exact Finset.sum_congr rfl fun j _ => by unfold countMass; ring

lemma countMass_succ (u : ℝ) {n j : ℕ} (h : j < n) :
    countMass u n (j + 1) * ((j + 1) * (1 - u)) = countMass u n j * ((n - j) * u) := by
  have h1 : (n.choose (j + 1) : ℝ) * (j + 1) = n.choose j * (n - j) := by
    have := Nat.choose_succ_right_eq n j
    rw [← Nat.cast_sub h.le]
    exact_mod_cast this
  have h2 : n - j = n - (j + 1) + 1 := by omega
  unfold countMass
  rw [h2, pow_succ, pow_succ]
  linear_combination u ^ j * u * (1 - u) ^ (n - (j + 1)) * (1 - u) * h1

/-- A count `k` with `0 < k < n` is a mode of the binomial law with parameter `k / n`. -/
lemma countMass_le_mode {n k : ℕ} (hk : 0 < k) (hkn : k < n) {j : ℕ} (hj : j ≤ n) :
    countMass ((k : ℝ) / n) n j ≤ countMass ((k : ℝ) / n) n k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  set u : ℝ := (k : ℝ) / n with hu
  have hu0 : 0 < u := div_pos hk0 hn0
  have hu1 : u < 1 := (div_lt_one hn0).2 hkn'
  have hnu : (n : ℝ) * u = k := by rw [hu]; field_simp
  have hb := fun i => countMass_nonneg hu0.le hu1.le n i
  have hup : ∀ i, i < k → countMass u n i ≤ countMass u n (i + 1) := fun i hi => by
    have h := countMass_succ u (hi.trans hkn)
    have hi' : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    have hle : ((i : ℝ) + 1) * (1 - u) ≤ (n - i) * u := by nlinarith
    have hpos : 0 < ((i : ℝ) + 1) * (1 - u) := by
      have : 0 < 1 - u := by linarith
      positivity
    refine le_of_mul_le_mul_right ?_ hpos
    rw [h]
    exact mul_le_mul_of_nonneg_left hle (hb i)
  have hdown : ∀ i, k ≤ i → i < n → countMass u n (i + 1) ≤ countMass u n i := fun i hi hin => by
    have h := countMass_succ u hin
    have hi' : (k : ℝ) ≤ i := by exact_mod_cast hi
    have hle : ((n : ℝ) - i) * u ≤ (i + 1) * (1 - u) := by nlinarith
    have hpos : 0 < ((i : ℝ) + 1) * (1 - u) := by
      have : 0 < 1 - u := by linarith
      positivity
    refine le_of_mul_le_mul_right ?_ hpos
    rw [h]
    exact mul_le_mul_of_nonneg_left hle (hb i)
  rcases le_total j k with h | h
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih => exact (hup i (by omega)).trans (ih (by omega))
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (hdown i hi (by omega)).trans (ih (by omega))

/-- For `0 < k < n`, at its fitted parameter `k / n` a binomial count `k` has probability at least `1 / (n + 1)`. -/
lemma one_le_mul_countMass {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    1 ≤ (n + 1) * countMass ((k : ℝ) / n) n k := by
  calc 1 = ∑ j ∈ Finset.range (n + 1), countMass ((k : ℝ) / n) n j := (sum_countMass _ n).symm
    _ ≤ ∑ _j ∈ Finset.range (n + 1), countMass ((k : ℝ) / n) n k :=
        Finset.sum_le_sum fun j hj =>
          countMass_le_mode hk hkn (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl

lemma card_countWords (n k : ℕ) : (countWords n k).card = n.choose k := by
  classical
  have h := Finset.card_powersetCard k (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [← h]
  refine Finset.card_bij (fun y _ => Finset.univ.filter fun i => y i = true) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    exact mem_countWords.1 hy
  · intro y _ z _ hyz
    funext i
    have := Finset.ext_iff.1 hyz i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact Bool.eq_iff_iff.2 this
  · intro s hs
    refine ⟨fun i => decide (i ∈ s), mem_countWords.2 ?_, by simp⟩
    simpa [downCount] using (Finset.mem_powersetCard.1 hs).2

/-- **Absence of the marker.** Let `0 < k < n`, `δ > 0` and `δ ≤ k / n ≤ 1 - δ`. Among the words with down count `k`, the
proportion without a block of length `m` is at most `(n + 1) (1 - δ ^ m) ^ ⌊n / m⌋`. -/
lemma noBlockCount_le {δ : ℝ} (hδ : 0 < δ) {m k : ℕ} (hk : 0 < k) (hkn : k < n)
    (h0 : δ ≤ (k : ℝ) / n) (h1 : (k : ℝ) / n ≤ 1 - δ) :
    (noBlockCount m n k : ℝ) ≤
      (n + 1) * (1 - δ ^ m) ^ (n / m) * (countWords n k).card := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  set u : ℝ := (k : ℝ) / n with hu
  have hu0 : 0 < u := hδ.trans_le h0
  have hu1 : u < 1 := by linarith
  have hB := noBlock_mass_le hδ.le h0 h1 m (n / m) (Nat.div_mul_le_self n m)
  set c : ℝ := u ^ k * (1 - u) ^ (n - k) with hc
  have hcpos : 0 < c := mul_pos (pow_pos hu0 _) (pow_pos (by linarith) _)
  have h2 : (noBlockCount m n k : ℝ) * c ≤ (1 - δ ^ m) ^ (n / m) := by
    refine le_trans ?_ hB
    calc (noBlockCount m n k : ℝ) * c
        = ∑ y ∈ (countWords n k).filter (fun y => ∀ j, ¬ BlockAt m y j), iidMass u y := by
          rw [noBlockCount, ← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun y hy => ?_
          have : downCount y = k := by
            simpa [countWords] using (Finset.mem_filter.1 hy).1
          rw [iidMass, this]
      _ ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => ∀ j, ¬ BlockAt m y j), iidMass u y :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun y hy => Finset.mem_filter.2 ⟨Finset.mem_univ y, (Finset.mem_filter.1 hy).2⟩)
            fun y _ _ => iidMass_nonneg hu0.le hu1.le y
      _ = _ := by rw [Finset.sum_filter]
  have h3 : 1 ≤ (n + 1) * ((countWords n k).card * c) := by
    have := one_le_mul_countMass hk hkn
    rw [card_countWords, hc, ← mul_assoc (n.choose k : ℝ)]
    exact this
  have hZ : (0 : ℝ) ≤ noBlockCount m n k := Nat.cast_nonneg _
  have hC : (0 : ℝ) ≤ (n + 1) * (countWords n k).card := by positivity
  calc (noBlockCount m n k : ℝ) ≤ noBlockCount m n k * ((n + 1) * ((countWords n k).card * c)) :=
        le_mul_of_one_le_right hZ h3
    _ = (n + 1) * (countWords n k).card * (noBlockCount m n k * c) := by ring
    _ ≤ (n + 1) * (countWords n k).card * (1 - δ ^ m) ^ (n / m) := mul_le_mul_of_nonneg_left h2 hC
    _ = _ := by ring

lemma markerLen_pos (hn : 1 ≤ n) : 1 ≤ markerLen n := le_min hn (by omega)

lemma markerLen_le (n : ℕ) : markerLen n ≤ n := min_le_left _ _

lemma gridSize_pos (hn : 1 ≤ n) : 1 ≤ gridSize n := Nat.sqrt_pos.2 (markerLen_pos hn)

lemma gridSize_mul_self_le (n : ℕ) : gridSize n * gridSize n ≤ markerLen n := Nat.sqrt_le _

lemma gridSize_le_markerLen (n : ℕ) : gridSize n ≤ markerLen n := Nat.sqrt_le_self _

lemma markerScore_of_first {x : Fin n → Bool} {j : ℕ} (h : FirstBlockAt (markerLen n) x j) :
    markerScore x = (1 + (j % gridSize n : ℕ) : ℝ) / gridSize n := by
  classical
  have hex : ∃ j, MarkerAt x j := ⟨j, h.1⟩
  have hj : Nat.find hex = j := (Nat.find_eq_iff hex).2 ⟨h.1, h.2⟩
  unfold markerScore
  rw [dite_eq_left hex]
  congr!

lemma markerScore_of_none {x : Fin n → Bool} (h : ∀ j, ¬ BlockAt (markerLen n) x j) :
    markerScore x = 0 := by
  unfold markerScore
  rw [dite_eq_right]
  rintro ⟨j, hj⟩
  exact h j hj

lemma none_or_first (m : ℕ) (x : Fin n → Bool) :
    (∀ j, ¬ BlockAt m x j) ∨ ∃ j, FirstBlockAt m x j := by
  classical
  by_cases h : ∃ j, BlockAt m x j
  · exact Or.inr ⟨Nat.find h, Nat.find_spec h, fun i hi => Nat.find_min h hi⟩
  · exact Or.inl fun j hj => h ⟨j, hj⟩

/-- The score lies on the grid `{0, 1/L, …, 1}`. -/
lemma exists_markerScore_eq (hn : 1 ≤ n) (x : Fin n → Bool) :
    ∃ b : ℕ, b ≤ gridSize n ∧ markerScore x = (b : ℝ) / gridSize n := by
  rcases none_or_first (markerLen n) x with h | ⟨j, h⟩
  · exact ⟨0, Nat.zero_le _, by rw [markerScore_of_none h]; simp⟩
  · refine ⟨1 + j % gridSize n, ?_, by rw [markerScore_of_first h]; push_cast; rfl⟩
    have := Nat.mod_lt j (gridSize_pos hn)
    omega

/-- **A bound for the conditional p-value of the score.** If `n ≥ 1`, `2 m ≤ n + 1` for
the marker length `m` and the down fraction of `x` lies in `[δ, 1 - δ]` with `δ > 0`,
then the conditional p-value of the score is at most the score plus `L / m + (n + 1) (1 - δ ^ m) ^ ⌊n / m⌋`. -/
theorem markerP_le (hn : 1 ≤ n) (hm : 2 * markerLen n ≤ n + 1) {δ : ℝ} (hδ : 0 < δ)
    (x : Fin n → Bool) (h0 : δ ≤ (downCount x : ℝ) / n) (h1 : (downCount x : ℝ) / n ≤ 1 - δ) :
    markerP x ≤ markerScore x + ((gridSize n : ℝ) / markerLen n +
      (n + 1) * (1 - δ ^ markerLen n) ^ (n / markerLen n)) := by
  classical
  set k := downCount x with hk
  set m := markerLen n with hmdef
  set L := gridSize n with hLdef
  have hL : 0 < L := gridSize_pos hn
  have hm0 : 0 < m := markerLen_pos hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at h0; simp at h0; linarith
    · exact h
  have hkn : k < n := by
    refine lt_of_le_of_ne (downCount_le x) fun h => ?_
    rw [h, div_self hn0.ne'] at h1; linarith
  obtain ⟨b, hbL, hb⟩ := exists_markerScore_eq hn x
  set C := (countWords n k).card with hC
  have hCpos : 0 < C := Finset.card_pos.2 ⟨x, by simp [countWords, hk]⟩
  have hcount : (Finset.univ.filter fun y : Fin n → Bool =>
      downCount y = k ∧ markerScore y ≤ markerScore x).card ≤
      noBlockCount m n k + ∑ j ∈ Finset.range n, if j % L < b then firstCount m n k j else 0 := by
    rw [← Finset.sum_filter]
    calc _ ≤ (((countWords n k).filter fun y => ∀ j, ¬ BlockAt m y j) ∪
          ((Finset.range n).filter fun j => j % L < b).biUnion fun j =>
            (countWords n k).filter fun y => FirstBlockAt m y j).card := by
          refine Finset.card_le_card fun y hy => ?_
          rw [Finset.mem_filter] at hy
          have hyk : y ∈ countWords n k := by simp [countWords, hy.2.1]
          rcases none_or_first m y with h | ⟨j, h⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hyk, h⟩)
          · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, ?_, Finset.mem_filter.2 ⟨hyk, h⟩⟩)
            have hjn := h.1.1
            refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
            have h3 := hy.2.2
            rw [hb, markerScore_of_first h, div_le_div_iff_of_pos_right (by exact_mod_cast hL)] at h3
            have : 1 + j % L ≤ b := by exact_mod_cast h3
            omega
      _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hres := sum_residues_le (antitone_firstCount (n := n) (m := m) k) hL b n
    fun j hj => firstCount_eq_zero (by omega)
  have hsum := sum_firstCount_le (n := n) m k
  have hfirst := mul_firstCount_zero_le (k := k) hm
  have hZ := noBlockCount_le (m := m) hδ hk0 hkn h0 h1
  have hCr : (0 : ℝ) < C := by exact_mod_cast hCpos
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  set Sb := ∑ j ∈ Finset.range n, if j % L < b then firstCount m n k j else 0
  set a0 := firstCount m n k 0
  have h4 : (Sb : ℝ) ≤ b / L * C + L / m * C := by
    have e1 : (L : ℝ) * Sb ≤ b * C + L * (b * a0) := by
      have : L * Sb ≤ b * C + L * (b * a0) := hres.trans (by gcongr)
      exact_mod_cast this
    have e2 : (a0 : ℝ) ≤ C / m := by
      rw [le_div_iff₀ hmr, mul_comm]; exact_mod_cast hfirst
    have e3 : (b : ℝ) * a0 ≤ L * (C / m) :=
      mul_le_mul (by exact_mod_cast hbL) e2 (Nat.cast_nonneg _) hLr.le
    have e4 : (L : ℝ) * Sb ≤ L * (b / L * C + L / m * C) := by
      calc _ ≤ b * C + L * (b * a0 : ℝ) := e1
        _ ≤ b * C + L * (L * (C / m)) := by gcongr
        _ = _ := by field_simp
    exact le_of_mul_le_mul_left e4 hLr
  have h5 : markerP x = ((Finset.univ.filter fun y : Fin n → Bool =>
      downCount y = k ∧ markerScore y ≤ markerScore x).card : ℝ) / C := by
    unfold markerP
    rw [hC]
    congr!
  rw [h5, div_le_iff₀ hCr]
  calc _ ≤ (noBlockCount m n k : ℝ) + Sb := by exact_mod_cast hcount
    _ ≤ (n + 1) * (1 - δ ^ m) ^ (n / m) * C + (b / L * C + L / m * C) := add_le_add hZ h4
    _ = _ := by rw [hb, ← hLdef]; ring

end Marker

end

end OnePriceHistoryVersusEveryRisk
