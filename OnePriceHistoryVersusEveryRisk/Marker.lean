/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.PValueDefs

/-!
# The first marker in a uniformly random word of given down count

A block is a down move followed by `m - 1` up moves. Among the words with a given down count, the
number whose first block starts at `j` is nonincreasing in `j`, and for `m ≥ 1` and `2 m ≤ n + 1` at most a
proportion `1 / m` has a block at the start. Words without a block are treated in `MarkerBound`.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

namespace Marker

variable {n : ℕ}

/-- A down move followed by `m - 1` up moves starts at position `j` of the word `x`. -/
def BlockAt (m : ℕ) {n : ℕ} (x : Fin n → Bool) (j : ℕ) : Prop :=
  j + m ≤ n ∧ ∀ i : Fin n, j ≤ i → (i : ℕ) < j + m → x i = decide ((i : ℕ) = j)

/-- The first block starts at `j`. -/
def FirstBlockAt (m : ℕ) {n : ℕ} (x : Fin n → Bool) (j : ℕ) : Prop :=
  BlockAt m x j ∧ ∀ i < j, ¬ BlockAt m x i

lemma markerAt_iff_blockAt (x : Fin n → Bool) (j : ℕ) :
    MarkerAt x j ↔ BlockAt (markerLen n) x j := Iff.rfl

/-- Two different blocks are at least `m` positions apart. -/
lemma BlockAt.not_overlap {m : ℕ} {x : Fin n → Bool} {i j : ℕ} (hi : BlockAt m x i)
    (hj : BlockAt m x j) (hij : i < j) : i + m ≤ j := by
  by_contra h
  have hjn : j < n := by have := hi.1; omega
  have h1 := hi.2 ⟨j, hjn⟩ hij.le (by simpa using h)
  have h2 := hj.2 ⟨j, hjn⟩ le_rfl (by simp; omega)
  simp only [decide_true] at h2
  rw [h2] at h1
  simp at h1
  omega

lemma downCount_comp_perm (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    downCount (x ∘ σ) = downCount x := by
  unfold downCount
  simp only [Finset.card_filter, Function.comp_apply]
  exact Equiv.sum_comp σ fun i => if x i = true then 1 else 0

/-- Cyclic rotation by one place. -/
def rotateWord {N : ℕ} (x : Fin (N + 1) → Bool) : Fin (N + 1) → Bool := x ∘ finRotate (N + 1)

lemma rotateWord_apply {N : ℕ} (x : Fin (N + 1) → Bool) {i : ℕ} (h : i < N) :
    rotateWord x ⟨i, by omega⟩ = x ⟨i + 1, by omega⟩ := by
  unfold rotateWord
  rw [Function.comp_apply, finRotate_of_lt h]

lemma rotateWord_injective {N : ℕ} : Function.Injective (rotateWord (N := N)) := fun x y h => by
  funext i
  simpa [rotateWord] using congrFun h ((finRotate (N + 1)).symm i)

lemma downCount_rotateWord {N : ℕ} (x : Fin (N + 1) → Bool) :
    downCount (rotateWord x) = downCount x := downCount_comp_perm _ x

/-- A block that stays clear of the last place of the rotated word is the block one place further on
in the original word. -/
lemma blockAt_rotateWord {N m : ℕ} (x : Fin (N + 1) → Bool) {j : ℕ} (h : j + 1 + m ≤ N + 1) :
    BlockAt m (rotateWord x) j ↔ BlockAt m x (j + 1) := by
  constructor
  · rintro ⟨-, h2⟩
    refine ⟨h, fun i hi hi' => ?_⟩
    obtain ⟨i, hiN⟩ := i
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by simp at hi; omega⟩
    simp only at hi hi'
    rw [← rotateWord_apply x (by omega), h2 _ (by simp; omega) (by simp; omega)]
    simp
  · rintro ⟨-, h2⟩
    refine ⟨by omega, fun i hi hi' => ?_⟩
    obtain ⟨i, hiN⟩ := i
    simp only at hi hi'
    rw [rotateWord_apply x (by omega), h2 _ (by simp; omega) (by simp; omega)]
    simp

open scoped Classical in
/-- The words with down count `k`. -/
def countWords (n k : ℕ) : Finset (Fin n → Bool) := Finset.univ.filter fun y => downCount y = k

lemma mem_countWords {k : ℕ} {y : Fin n → Bool} : y ∈ countWords n k ↔ downCount y = k := by
  simp [countWords]

open scoped Classical in
/-- The number of words of down count `k` whose first block starts at `j`. -/
def firstCount (m n k j : ℕ) : ℕ := ((countWords n k).filter fun y => FirstBlockAt m y j).card

open scoped Classical in
/-- The number of words of down count `k` with a block at `j`. -/
def blockCount (m n k j : ℕ) : ℕ := ((countWords n k).filter fun y => BlockAt m y j).card

open scoped Classical in
/-- The number of words of down count `k` without a block. -/
def noBlockCount (m n k : ℕ) : ℕ := ((countWords n k).filter fun y => ∀ j, ¬ BlockAt m y j).card

lemma firstCount_eq_zero {m k j : ℕ} (h : n < j + m) : firstCount m n k j = 0 := by
  classical
  rw [firstCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun y _ hy => absurd hy.1.1 (by omega)

/-- The number of words whose first block starts at `j` is nonincreasing in `j`. -/
lemma antitone_firstCount {m : ℕ} (k : ℕ) : Antitone (firstCount m n k) := by
  classical
  refine antitone_nat_of_succ_le fun j => ?_
  by_cases h : j + 1 + m ≤ n
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    refine Finset.card_le_card_of_injOn rotateWord ?_ rotateWord_injective.injOn
    intro y hy
    simp only [countWords, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hy ⊢
    refine ⟨by rw [downCount_rotateWord]; exact hy.1, (blockAt_rotateWord y h).2 hy.2.1, ?_⟩
    intro i hi hb
    exact hy.2.2 (i + 1) (by omega) ((blockAt_rotateWord y (by omega)).1 hb)
  · rw [firstCount_eq_zero (by omega)]; exact Nat.zero_le _

/-- For every start `j` with `j + m ≤ n`, at least as many words of down count `k` have a block at `j`
as at `0`. -/
lemma blockCount_zero_le {m k j : ℕ} (h : j + m ≤ n) : blockCount m n k 0 ≤ blockCount m n k j := by
  classical
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    refine (ih (by omega)).trans ?_
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    have hr : ∀ y : Fin (N + 1) → Bool, rotateWord (y ∘ (finRotate (N + 1)).symm) = y := fun y => by
      funext i; simp [rotateWord]
    refine Finset.card_le_card_of_injOn (fun y => y ∘ (finRotate (N + 1)).symm) ?_ ?_
    · intro y hy
      simp only [countWords, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hy ⊢
      refine ⟨by rw [downCount_comp_perm]; exact hy.1, ?_⟩
      rw [← blockAt_rotateWord _ h, hr]
      exact hy.2
    · intro y _ z _ hyz
      rw [← hr y, ← hr z]
      exact congrArg rotateWord hyz

/-- If `2 m ≤ n + 1`, at most a proportion `1 / m` of the words of down count `k` has a block at the
start. -/
lemma mul_firstCount_zero_le {m k : ℕ} (h : 2 * m ≤ n + 1) :
    m * firstCount m n k 0 ≤ (countWords n k).card := by
  classical
  have h1 : firstCount m n k 0 ≤ blockCount m n k 0 :=
    Finset.card_le_card (Finset.monotone_filter_right _ fun y _ hy => hy.1)
  calc m * firstCount m n k 0 ≤ ∑ j ∈ Finset.range m, blockCount m n k j := by
        rw [← smul_eq_mul, ← Finset.card_range m, ← Finset.sum_const, Finset.card_range]
        refine Finset.sum_le_sum fun j hj => h1.trans (blockCount_zero_le ?_)
        have := Finset.mem_range.1 hj
        omega
    _ = ((Finset.range m).biUnion fun j => (countWords n k).filter fun y => BlockAt m y j).card := by
        rw [Finset.card_biUnion]
        · rfl
        · intro i hi j hj hij
          have hi := Finset.mem_range.1 hi
          have hj := Finset.mem_range.1 hj
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro y hy hy'
          rcases lt_or_gt_of_ne hij with h | h
          · have := (Finset.mem_filter.1 hy).2.not_overlap (Finset.mem_filter.1 hy').2 h; omega
          · have := (Finset.mem_filter.1 hy').2.not_overlap (Finset.mem_filter.1 hy).2 h; omega
    _ ≤ (countWords n k).card :=
        Finset.card_le_card (Finset.biUnion_subset.2 fun j _ => Finset.filter_subset _ _)

lemma sum_firstCount_le (m k : ℕ) :
    ∑ j ∈ Finset.range n, firstCount m n k j ≤ (countWords n k).card := by
  classical
  calc _ = ((Finset.range n).biUnion fun j =>
        (countWords n k).filter fun y => FirstBlockAt m y j).card := by
        rw [Finset.card_biUnion]
        · rfl
        · intro i _ j _ hij
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro y hy hy'
          have hy := (Finset.mem_filter.1 hy).2
          have hy' := (Finset.mem_filter.1 hy').2
          rcases lt_or_gt_of_ne hij with h | h
          · exact hy'.2 _ h hy.1
          · exact hy.2 _ h hy'.1
    _ ≤ _ := Finset.card_le_card (Finset.biUnion_subset.2 fun j _ => Finset.filter_subset _ _)

lemma sum_range_mul_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (L m : ℕ) :
    ∑ j ∈ Finset.range (m * L), f j = ∑ i ∈ Finset.range m, ∑ r ∈ Finset.range L, f (i * L + r) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- For a nonincreasing sequence of natural numbers that vanishes from `N` on and `L > 0`, the mass on the residues `< b` modulo `L` exceeds the proportion
`b / L` of the total mass by at most `b` times the first term. -/
lemma sum_residues_le {a : ℕ → ℕ} (ha : Antitone a) {L : ℕ} (hL : 0 < L) (b N : ℕ)
    (hN : ∀ j, N ≤ j → a j = 0) :
    L * ∑ j ∈ Finset.range N, (if j % L < b then a j else 0) ≤
      b * ∑ j ∈ Finset.range N, a j + L * (b * a 0) := by
  have hext : ∀ f : ℕ → ℕ, (∀ j, N ≤ j → f j = 0) →
      ∑ j ∈ Finset.range N, f j = ∑ j ∈ Finset.range ((N + 1) * L), f j := fun f hf =>
    Finset.sum_subset (Finset.range_subset_range.2 (by nlinarith)) fun j _ hj =>
      hf j (by simpa using hj)
  rw [hext a hN, hext (fun j => if j % L < b then a j else 0) fun j hj => by simp [hN j hj],
    sum_range_mul_blocks, sum_range_mul_blocks]
  set R : ℕ → ℕ := fun r => ∑ i ∈ Finset.range (N + 1), a (i * L + r) with hR
  have hRR : ∀ r s, s < L → R r ≤ R s + a 0 := by
    intro r s hs
    simp only [hR]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h1 : ∑ i ∈ Finset.range N, a ((i + 1) * L + r) ≤ ∑ i ∈ Finset.range N, a (i * L + s) :=
      Finset.sum_le_sum fun i _ => ha (by nlinarith)
    have h2 : a (0 * L + r) ≤ a 0 := ha (Nat.zero_le _)
    omega
  have e1 : ∑ i ∈ Finset.range (N + 1), ∑ r ∈ Finset.range L,
      (if (i * L + r) % L < b then a (i * L + r) else 0) =
      ∑ r ∈ (Finset.range L).filter (· < b), R r := by
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r hr => ?_
    have : ∀ i, (i * L + r) % L = r := fun i => by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.1 hr)]
    simp only [this]
    split_ifs <;> simp [hR]
  have e2 : ∑ i ∈ Finset.range (N + 1), ∑ r ∈ Finset.range L, a (i * L + r) =
      ∑ s ∈ Finset.range L, R s := Finset.sum_comm
  rw [e1, e2]
  have hc : ((Finset.range L).filter (· < b)).card ≤ b := by
    calc _ ≤ (Finset.range b).card := Finset.card_le_card fun r hr => by
          simp only [Finset.mem_filter] at hr; exact Finset.mem_range.2 hr.2
      _ = b := Finset.card_range b
  calc L * ∑ r ∈ (Finset.range L).filter (· < b), R r
      = ∑ r ∈ (Finset.range L).filter (· < b), ∑ s ∈ Finset.range L, R r := by
        simp [Finset.mul_sum]
    _ ≤ ∑ r ∈ (Finset.range L).filter (· < b), ∑ s ∈ Finset.range L, (R s + a 0) :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s hs => hRR r s (Finset.mem_range.1 hs)
    _ = ((Finset.range L).filter (· < b)).card * (∑ s ∈ Finset.range L, R s + L * a 0) := by
        simp [Finset.sum_add_distrib]
    _ ≤ b * (∑ s ∈ Finset.range L, R s + L * a 0) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

end Marker

end

end OnePriceHistoryVersusEveryRisk
