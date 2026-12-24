/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.MarkerBound

/-!
# Scanning neighbouring windows

Consider the `L` windows of length `n` that start in the first `L` places, where `n ≥ 1`
and the marker length `m` satisfies `2 m ≤ n + 1`. Outside an event that has probability at most
`2 L / m` under every stationary probability law, at least `b` of these windows have score at most
`b / L`, for every `b ≤ L`. The down fraction of each window differs from that of the first
one by at most `L / n`.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

namespace Marker

variable {μ : Measure (ℕ → Bool)} {n : ℕ}

/-- A down move followed by `m - 1` up moves starts at position `j` of the infinite history `w`. -/
def AbsBlock (m : ℕ) (w : ℕ → Bool) (j : ℕ) : Prop := ∀ i < m, w (j + i) = decide (i = 0)

/-- The window of length `n` that starts at position `i`. -/
def window (n i : ℕ) (w : ℕ → Bool) : Fin n → Bool := firstMoves n (shift^[i] w)

lemma window_apply (n i : ℕ) (w : ℕ → Bool) (j : Fin n) : window n i w j = w (j + i) := by
  rw [window, firstMoves, shift_iterate]

lemma blockAt_window (m i j : ℕ) (w : ℕ → Bool) :
    BlockAt m (window n i w) j ↔ j + m ≤ n ∧ AbsBlock m w (i + j) := by
  refine and_congr_right fun hjm => ⟨fun h r hr => ?_, fun h r hr hr' => ?_⟩
  · have := h ⟨j + r, by omega⟩ (by simp) (by simpa using hr)
    rw [window_apply] at this
    simp only at this
    rw [show i + j + r = j + r + i by omega, this]
    simp
  · obtain ⟨r, hrn⟩ := r
    simp only at hr hr'
    have := h (r - j) (by omega)
    rw [show i + j + (r - j) = r + i by omega] at this
    rw [window_apply, this]
    simp only [decide_eq_decide]
    omega

lemma measurableSet_absBlock (m j : ℕ) : MeasurableSet {w | AbsBlock m w j} := by
  have : {w | AbsBlock m w j} =
      ⋂ i ∈ Finset.range m, {w : ℕ → Bool | w (j + i) = decide (i = 0)} := by
    ext w; simp [AbsBlock]
  rw [this]
  refine Finset.measurableSet_biInter _ fun i _ => ?_
  have h : Measurable fun w : ℕ → Bool => w (j + i) := measurable_pi_apply _
  exact h (measurableSet_singleton _)

lemma AbsBlock.not_overlap {m i j : ℕ} {w : ℕ → Bool} (hi : AbsBlock m w i) (hj : AbsBlock m w j)
    (hij : i < j) : i + m ≤ j := by
  by_contra h
  have h1 := hi (j - i) (by omega)
  have h2 := hj 0 (by omega)
  rw [show i + (j - i) = j by omega] at h1
  rw [add_zero, h1] at h2
  simp at h2
  omega

lemma measureReal_absBlock (hs : MeasurePreserving shift μ μ) (m j : ℕ) :
    μ.real {w | AbsBlock m w j} = μ.real {w | AbsBlock m w 0} := by
  have h := (hs.iterate j).measureReal_preimage (s := {w | AbsBlock m w 0})
    (measurableSet_absBlock m 0).nullMeasurableSet
  rw [← h]
  congr 1
  ext w
  simp only [AbsBlock, Set.mem_preimage, Set.mem_ofPred_eq, shift_iterate, Nat.zero_add]
  exact forall₂_congr fun i _ => by rw [Nat.add_comm]

/-- Under a stationary law a marker starts at a given position with probability at most `1 / m`. -/
lemma mul_measureReal_absBlock_le [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ)
    (m j : ℕ) : m * μ.real {w | AbsBlock m w j} ≤ 1 := by
  rw [measureReal_absBlock hs]
  calc _ = ∑ j ∈ Finset.range m, μ.real {w | AbsBlock m w j} := by
        rw [Finset.sum_congr rfl fun j _ => measureReal_absBlock hs m j]; simp
    _ = μ.real (⋃ j ∈ Finset.range m, {w | AbsBlock m w j}) := by
        rw [measureReal_biUnion_finset]
        · intro i hi j hj hij
          have hi := Finset.mem_range.1 hi
          have hj := Finset.mem_range.1 hj
          change Disjoint _ _
          rw [Set.disjoint_left]
          intro w hw hw'
          rcases lt_or_gt_of_ne hij with h | h
          · have := AbsBlock.not_overlap hw hw' h; omega
          · have := AbsBlock.not_overlap hw' hw h; omega
        · exact fun j _ => measurableSet_absBlock m j
    _ ≤ 1 := measureReal_le_one

/-- The excluded histories: a marker starts at one of the positions `0, …, L - 2` or
`n - m + 1, …, n - m + L - 1`. -/
def badScan (n : ℕ) : Set (ℕ → Bool) :=
  ⋃ j ∈ Finset.range (gridSize n - 1) ∪
    Finset.Ico (n - markerLen n + 1) (n - markerLen n + gridSize n), {w | AbsBlock (markerLen n) w j}

lemma measurableSet_badScan (n : ℕ) : MeasurableSet (badScan n) :=
  Finset.measurableSet_biUnion _ fun j _ => measurableSet_absBlock _ j

/-- Under a stationary law and for `n ≥ 1` the excluded histories have probability at most
`2 L / m`. -/
lemma measureReal_badScan_le [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ)
    (hn : 1 ≤ n) : μ.real (badScan n) ≤ 2 * ((gridSize n : ℝ) / markerLen n) := by
  have hm : (0 : ℝ) < markerLen n := by exact_mod_cast markerLen_pos hn
  have hL : 1 ≤ gridSize n := gridSize_pos hn
  calc μ.real (badScan n) ≤ ∑ j ∈ Finset.range (gridSize n - 1) ∪
        Finset.Ico (n - markerLen n + 1) (n - markerLen n + gridSize n),
          μ.real {w | AbsBlock (markerLen n) w j} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range (gridSize n - 1) ∪
        Finset.Ico (n - markerLen n + 1) (n - markerLen n + gridSize n), 1 / (markerLen n : ℝ) :=
        Finset.sum_le_sum fun j _ => by
          rw [le_div_iff₀ hm, mul_comm]; exact mul_measureReal_absBlock_le hs _ j
    _ ≤ (2 * gridSize n : ℕ) * (1 / (markerLen n : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_range, Nat.card_Ico]
        omega
    _ = _ := by push_cast; ring

/-- **Low scores among neighbouring windows.** This count takes the place of the step in the written proof
that the scores of the `L` windows run once through the grid or are all zero. -/
lemma card_score_le (hn : 1 ≤ n) (hm : 2 * markerLen n ≤ n + 1) {w : ℕ → Bool} (hw : w ∉ badScan n)
    {b : ℕ} (hb : b ≤ gridSize n) :
    b ≤ ((Finset.range (gridSize n)).filter fun i =>
      markerScore (window n i w) ≤ (b : ℝ) / gridSize n).card := by
  classical
  have hL := gridSize_pos hn
  have hLm := gridSize_le_markerLen n
  have hmn := markerLen_le n
  set m := markerLen n with hmdef
  set L := gridSize n with hLdef
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hbad : ∀ j, AbsBlock m w j → ¬ j < L - 1 ∧ ¬ (n - m + 1 ≤ j ∧ j < n - m + L) := by
    intro j hj
    by_contra h
    refine hw (Set.mem_biUnion (x := j) ?_ hj)
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_range, Finset.mem_Ico]
    tauto
  by_cases hex : ∃ J, J ≤ n - m ∧ AbsBlock m w J
  · obtain ⟨hJn, hJ⟩ := Nat.find_spec hex
    have hmin := fun i (hi : i < Nat.find hex) => Nat.find_min hex hi
    set J := Nat.find hex
    have hJL := (hbad J hJ).1
    have hfirst : ∀ i < L, FirstBlockAt m (window n i w) (J - i) := fun i hi => by
      refine ⟨(blockAt_window m i _ w).2 ⟨by omega, ?_⟩, fun j hj hjb => ?_⟩
      · rw [show i + (J - i) = J by omega]; exact hJ
      · exact hmin (i + j) (by omega) ⟨by omega, ((blockAt_window m i j w).1 hjb).2⟩
    have hinv : ∀ r < L, (J - (J - r) % L) % L = r := fun r hr => by
      have h1 := Nat.div_add_mod (J - r) L
      have h2 : J - (J - r) % L = r + L * ((J - r) / L) := by omega
      rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    calc b = (Finset.range b).card := (Finset.card_range b).symm
      _ ≤ _ := by
        refine Finset.card_le_card_of_injOn (fun r => (J - r) % L) ?_ ?_
        · intro r hr
          have hr : r < b := by simpa using hr
          have hi : (J - r) % L < L := Nat.mod_lt _ hL
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
          refine ⟨hi, ?_⟩
          rw [markerScore_of_first (hfirst _ hi), ← hLdef, hinv r (by omega),
            div_le_div_iff_of_pos_right hLr]
          exact_mod_cast (by omega : 1 + r ≤ b)
        · intro r hr s hs hrs
          have hr : r < b := by simpa using hr
          have hs : s < b := by simpa using hs
          simp only at hrs
          rw [← hinv r (by omega), ← hinv s (by omega), hrs]
  · push Not at hex
    rw [Finset.filter_eq_self.2]
    · rwa [Finset.card_range]
    · intro i hi
      have hi := Finset.mem_range.1 hi
      rw [markerScore_of_none]
      · positivity
      · intro j hj
        obtain ⟨h1, h2⟩ := (blockAt_window m i j w).1 hj
        rcases le_or_gt (i + j) (n - m) with h | h
        · exact hex _ h h2
        · exact (hbad _ h2).2 ⟨by omega, by omega⟩

lemma downCount_window (n i : ℕ) (w : ℕ → Bool) :
    (downCount (window n i w) : ℝ) = ∑ j ∈ Finset.range n, if w (i + j) = true then 1 else 0 := by
  rw [window, downCount_firstMoves]
  simp only [shift_iterate, Nat.add_comm]

/-- The down fractions of the windows starting at `i` and at `0` differ by at most `i / n`. -/
lemma abs_downFraction_shift_sub_le (n i : ℕ) (w : ℕ → Bool) :
    |downFraction n (shift^[i] w) - downFraction n w| ≤ (i : ℝ) / n := by
  have h0 := downCount_firstMoves n w
  have h1 := downCount_window n i w
  set f : ℕ → ℝ := fun j => if w j = true then 1 else 0 with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j => by simp only [hf]; split_ifs <;> norm_num
  have hf1 : ∀ j, f j ≤ 1 := fun j => by simp only [hf]; split_ifs <;> norm_num
  have hsum : ∑ j ∈ Finset.range i, f j + ∑ j ∈ Finset.range n, f (i + j) =
      ∑ j ∈ Finset.range n, f j + ∑ j ∈ Finset.range i, f (n + j) := by
    rw [← Finset.sum_range_add, ← Finset.sum_range_add, Nat.add_comm]
  have hb : ∀ g : ℕ → ℕ, 0 ≤ ∑ j ∈ Finset.range i, f (g j) ∧
      ∑ j ∈ Finset.range i, f (g j) ≤ i := fun g =>
    ⟨Finset.sum_nonneg fun j _ => hf0 _, by
      calc _ ≤ ∑ _j ∈ Finset.range i, (1 : ℝ) := Finset.sum_le_sum fun j _ => hf1 _
        _ = i := by simp⟩
  have b1 := hb id
  have b2 := hb fun j => n + j
  simp only [id] at b1
  have hd : |(downCount (window n i w) : ℝ) - downCount (firstMoves n w)| ≤ i := by
    rw [h1, h0, abs_le]
    constructor <;> linarith
  unfold downFraction
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact div_le_div_of_nonneg_right hd (Nat.cast_nonneg n)

end Marker

end

end OnePriceHistoryVersusEveryRisk
