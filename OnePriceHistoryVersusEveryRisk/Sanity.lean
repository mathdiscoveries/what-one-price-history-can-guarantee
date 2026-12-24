/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import OnePriceHistoryVersusEveryRisk.Main
public import OnePriceHistoryVersusEveryRisk.Periodic

/-!
# Tests of the definitions and witnesses for the hypotheses

Every definition of `Challenge.lean` has a test that holds and a test that fails. Every theorem of
`Challenge.lean` with variables has a witness that satisfies all its hypotheses. Further theorems
show that the main hypotheses inside the longer statements also occur. The concrete sources are
independent moves and the source that alternates between down and up.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk.Sanity

open OnePriceHistoryVersusEveryRisk
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

/-! ## Helpers -/

private lemma sum_word_one (f : (Fin 1 → Bool) → ℝ) : ∑ x, f x = f ![true] + f ![false] := by
  rw [sum_words_succ]
  simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton]
  congr 2

private lemma word_one (x : Fin 1 → Bool) : x = ![true] ∨ x = ![false] := by
  rcases h : x 0 with _ | _
  · right; funext i; fin_cases i; simpa using h
  · left; funext i; fin_cases i; simpa using h

lemma downCount_t : downCount ![true] = 1 := by decide
lemma downCount_f : downCount ![false] = 0 := by decide

lemma iidMass_t (u : ℝ) : iidMass u ![true] = u := by simp [iidMass, downCount_t]
lemma iidMass_f (u : ℝ) : iidMass u ![false] = 1 - u := by simp [iidMass, downCount_f]

lemma rate_unique {q q' H H' : ℝ} {μ : Measure (ℕ → Bool)} (h : μ ∈ sources q H)
    (h' : μ ∈ sources q' H') : q = q' ∧ H = H' :=
  ⟨h.2.2.1.symm.trans h'.2.2.1, tendsto_nhds_unique h.2.2.2 h'.2.2.2⟩

private lemma sum_word_two (f : (Fin 2 → Bool) → ℝ) :
    ∑ x, f x = f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
  rw [sum_words_succ]
  simp only [Fintype.sum_bool, sum_word_one]
  have e : ∀ a b : Bool, (Fin.cons a ![b] : Fin 2 → Bool) = ![a, b] := fun a b => by
    funext i; fin_cases i <;> rfl
  rw [e, e, e, e]; ring

private lemma init_two (a b : Bool) : (Fin.init ![a, b] : Fin 1 → Bool) = ![a] := by
  funext i; fin_cases i; rfl

private lemma tail_two (a b : Bool) : (Fin.tail ![a, b] : Fin 1 → Bool) = ![b] := by
  funext i; fin_cases i; rfl

private lemma init_sum (P : (Fin (1 + 1) → Bool) → ℝ) (u : Fin 1 → Bool) :
    (∑ x, if (Fin.init x : Fin 1 → Bool) = u then P x else 0) =
      (if ![true] = u then P ![true, true] + P ![true, false] else 0) +
        if ![false] = u then P ![false, true] + P ![false, false] else 0 := by
  refine (sum_word_two fun x : Fin 2 → Bool =>
    if (Fin.init x : Fin 1 → Bool) = u then P x else 0).trans ?_
  simp only [init_two]
  split_ifs <;> ring

/-! ## 1. Words and nulls -/

/-- The word down, up, down has two down moves. -/
theorem downCount_holds : downCount ![true, false, true] = 2 := by decide

/-- The word down, up, down does not have three down moves. -/
theorem downCount_fails : downCount ![true, false, true] ≠ 3 := by decide

/-- `B_{2,1/3}` gives the word down, up the mass `2/9`. -/
theorem iidMass_holds : iidMass (1 / 3) ![true, false] = 2 / 9 := by
  simp [iidMass_eq_prod, coinMass, Fin.prod_univ_two]; norm_num

/-- `B_{2,1/3}` does not give the word down, up the mass `1/9` of two down moves. -/
theorem iidMass_fails : iidMass (1 / 3) ![true, false] ≠ 1 / 9 := by
  rw [iidMass_holds]; norm_num

/-- The tilt used in the tests: `2` at down count zero and `1` afterwards. -/
def testTilt (k : ℕ) : ℝ := if k = 0 then 2 else 1

/-- Doubling the weight of the up move gives the down move the mass `1/3`. -/
theorem tiltLaw_holds : tiltLaw (1 / 2) testTilt ![true] = 1 / 3 := by
  rw [tiltLaw, sum_word_one]
  simp [iidMass_t, iidMass_f, downCount_t, downCount_f, testTilt]; norm_num

/-- The same tilt does not leave the down move at its untilted mass `1/2`. -/
theorem tiltLaw_fails : tiltLaw (1 / 2) testTilt ![true] ≠ 1 / 2 := by
  rw [tiltLaw_holds]; norm_num

private lemma testTilt_pos (k : ℕ) : 0 < testTilt k := by unfold testTilt; split_ifs <;> norm_num

private lemma testTilt_antitone : Antitone testTilt := by
  intro i j hij
  unfold testTilt
  split_ifs with h1 h2 h2
  · exact le_rfl
  · omega
  · norm_num
  · exact le_rfl

/-- A law with a nonincreasing positive tilt belongs to the risk-averse null. -/
theorem monotoneNull_holds : tiltLaw (1 / 2) testTilt ∈ monotoneNull (1 / 2) 3 :=
  ⟨testTilt, testTilt_pos, testTilt_antitone, fun _ => rfl⟩

/-- For `d = 1/2`, a one-move law with down probability `2/3` is not in the risk-averse null. -/
theorem monotoneNull_fails :
    ¬ (fun x : Fin 1 → Bool => iidMass (2 / 3) x) ∈ monotoneNull (1 / 2) 1 := by
  rintro ⟨g, hg, hanti, h⟩
  have h1 := h ![true]
  rw [tiltLaw, sum_word_one] at h1
  simp only [iidMass_t, iidMass_f, downCount_t, downCount_f] at h1
  have h0 := hanti (Nat.zero_le 1)
  have hp0 := hg 0
  have hp1 := hg 1
  rw [eq_div_iff (by positivity)] at h1
  nlinarith

/-- `B_{2,1/3}` belongs to the power-utility null with ceiling `d = 1/2`. -/
theorem powerNull_holds : (fun x : Fin 2 → Bool => iidMass (1 / 3) x) ∈ powerNull (1 / 2) 2 :=
  ⟨1 / 3, by norm_num, by norm_num, fun _ => rfl⟩

/-- A down probability above the ceiling `d = 1/2` is not in the power-utility null. -/
theorem powerNull_fails :
    ¬ (fun x : Fin 1 → Bool => iidMass (2 / 3) x) ∈ powerNull (1 / 2) 1 := by
  rintro ⟨u, -, hu, h⟩
  have h1 := h ![true]
  simp only [iidMass_t] at h1
  linarith

/-- If the two moves are down, up with certainty, the first move is down with mass one. -/
theorem prefixMarginal_holds :
    prefixMarginal 1 (fun y : Fin (1 + 1) → Bool => if y = ![true, false] then 1 else 0)
      ![true] = 1 := by
  rw [prefixMarginal, Finset.sum_eq_single ![true, false]]
  · have h : (fun i : Fin 1 => (![true, false] : Fin (1 + 1) → Bool) (Fin.castAdd 1 i)) =
        ![true] := by
      funext i; fin_cases i; rfl
    simp [h]
  · intro b _ hb; simp [hb]
  · simp

/-- In the same case the first move is not up with mass one. -/
theorem prefixMarginal_fails :
    prefixMarginal 1 (fun y : Fin (1 + 1) → Bool => if y = ![true, false] then 1 else 0)
      ![false] ≠ 1 := by
  rw [prefixMarginal, Finset.sum_eq_zero]
  · norm_num
  · intro y _
    by_cases hy : y = ![true, false]
    · have h : (fun i : Fin 1 => (![true, false] : Fin (1 + 1) → Bool) (Fin.castAdd 1 i)) ≠
          ![false] := fun h => by simpa using congrFun h 0
      simp [hy, h]
    · simp [hy]

lemma prefixMarginal_zero {n : ℕ} (Q : (Fin (n + 0) → Bool) → ℝ) (x : Fin n → Bool) :
    prefixMarginal 0 Q x = Q x := by
  refine (Finset.sum_eq_single (M := ℝ) (x : Fin (n + 0) → Bool) ?_ ?_).trans ?_
  · intro b _ hb
    exact ite_eq_right fun h => hb h
  · simp
  · exact ite_eq_left rfl

/-- The first move of a tilted two-move law belongs to the longer-horizon null. -/
theorem longNull_holds :
    prefixMarginal 1 (tiltLaw (1 / 2) testTilt : (Fin (1 + 1) → Bool) → ℝ) ∈
      longNull (1 / 2) 1 1 :=
  ⟨_, ⟨testTilt, testTilt_pos, testTilt_antitone, fun _ => rfl⟩, fun _ => rfl⟩

/-- With no extra moves, a down probability above the ceiling is not in the longer-horizon null. -/
theorem longNull_fails :
    ¬ (fun x : Fin 1 → Bool => iidMass (2 / 3) x) ∈ longNull (1 / 2) 1 0 := by
  rintro ⟨Q, hQ, h⟩
  refine monotoneNull_fails ?_
  have : (fun x : Fin 1 → Bool => iidMass (2 / 3) x) = Q := by
    funext x; exact (h x).trans (prefixMarginal_zero Q x)
  rw [this]; exact hQ

/-! ## 2. Sources -/

/-- The shift removes the first move. -/
theorem shift_holds : shift (fun i => decide (i = 1)) = fun i => decide (i = 0) := by
  funext i; simp [shift]

/-- The shift does not fix the alternating history. -/
theorem shift_fails : shift (alternating true) ≠ alternating true := by
  rw [shift_alternating]; intro h; simpa [alternating] using congrFun h 0

/-- The alternating history starts with down, up. -/
theorem firstMoves_holds : firstMoves 2 (alternating true) = ![true, false] := by
  funext i; fin_cases i <;> rfl

/-- The alternating history does not start with two down moves. -/
theorem firstMoves_fails : firstMoves 2 (alternating true) ≠ ![true, true] := fun h => by
  simpa [firstMoves, alternating] using congrFun h 1

lemma firstMoves_false : firstMoves 2 (alternating false) = ![false, true] := by
  funext i; fin_cases i <;> rfl

/-- The alternating source gives the word down, up probability `1/2`. -/
theorem prefixLaw_holds : prefixLaw altSource 2 ![true, false] = 1 / 2 := by
  rw [prefixLaw_altSource, firstMoves_holds, firstMoves_false]; simp

/-- The alternating source does not give two down moves the product probability `1/4`. -/
theorem prefixLaw_fails : prefixLaw altSource 2 ![true, true] ≠ 1 / 4 := by
  rw [prefixLaw_altSource, firstMoves_holds, firstMoves_false]; simp

/-- A fair move has entropy `log 2`. -/
theorem wordEntropy_holds : wordEntropy (fun _ : Fin 1 → Bool => 1 / 2) = Real.log 2 := by
  rw [wordEntropy, sum_word_one, Real.negMulLog, one_div, Real.log_inv]; ring

/-- A certain move does not have entropy `log 2`. -/
theorem wordEntropy_fails :
    wordEntropy (fun x : Fin 1 → Bool => if x = ![true] then 1 else 0) ≠ Real.log 2 := by
  rw [wordEntropy, sum_word_one]
  simpa using (Real.log_pos one_lt_two).ne

/-- Independent fair moves have down frequency `1/2` and entropy rate `h(1/2)`. -/
theorem sources_holds : iidSource (1 / 2) ∈ sources (1 / 2) (Real.binEntropy (1 / 2)) :=
  iidSource_mem_sources (by norm_num) (by norm_num)

/-- The alternating source has entropy rate `0`, so it is not in the class with rate `h(1/2)`. -/
theorem sources_fails : ¬ altSource ∈ sources (1 / 2) (Real.binEntropy (1 / 2)) := fun h =>
  (Real.binEntropy_pos (by norm_num) (by norm_num)).ne (rate_unique altSource_mem_sources h).2

/-- Independent moves are mixing. -/
theorem isMixing_holds : IsMixing (iidSource (1 / 3)) :=
  isMixing_iidSource (by norm_num) (by norm_num)

/-- The alternating source is not mixing. -/
theorem isMixing_fails : ¬ IsMixing altSource := not_isMixing_altSource

/-- Independent moves are Markov of order `0`. -/
theorem isMarkovOfOrder_holds : IsMarkovOfOrder 0 (iidSource (1 / 3)) :=
  isMarkovOfOrder_iidSource (by norm_num) (by norm_num) 0

/-- The alternating source is not Markov of order `0`: two down moves in a row never occur. -/
theorem isMarkovOfOrder_fails : ¬ IsMarkovOfOrder 0 altSource := fun h => by
  have h1 := h 1 fun _ => true
  have e2 : firstMoves (0 + 1 + 1) (fun _ : ℕ => true) = ![true, true] := by
    funext i; fin_cases i <;> rfl
  have z : prefixLaw altSource (0 + 1 + 1) ![true, true] = 0 := by
    have := prefixLaw_altSource 2 ![true, true]
    rw [firstMoves_holds, firstMoves_false] at this
    simpa using this
  rw [e2, z, zero_mul] at h1
  have hs : shift^[1] (fun _ : ℕ => true) = fun _ => true := by funext i; simp [shift]
  rw [hs, prefixLaw_altSource] at h1
  have a1 : firstMoves (0 + 1) (alternating true) = firstMoves (0 + 1) fun _ => true := by
    funext i; fin_cases i; rfl
  have a2 : firstMoves (0 + 1) (alternating false) ≠ firstMoves (0 + 1) fun _ => true := fun h => by
    simpa [firstMoves, alternating] using congrFun h 0
  simp only [a1, a2, ite_true, ite_false] at h1
  norm_num at h1

/-- Independent moves belong to the restricted class of every order. -/
theorem markovSources_holds :
    iidSource (1 / 3) ∈ markovSources (1 / 3) (Real.binEntropy (1 / 3)) 4 :=
  iidSource_mem_markovSources (by norm_num) (by norm_num) 4

/-- The alternating source belongs to `𝒜(1/2,0)` but not to its restricted class. -/
theorem markovSources_fails : ¬ altSource ∈ markovSources (1 / 2) 0 4 := fun h =>
  not_isMixing_altSource h.2.1

/-- The alternating source has the strongly connected window law with masses `1/2` at down, up and
up, down. -/
def altWord (x : Fin 2 → Bool) : ℝ := if x 0 = x 1 then 0 else 1 / 2

/-! ## 3. Finite windows -/

/-- The alternating window law is a probability law. -/
theorem isWordLaw_holds : IsWordLaw altWord := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold altWord; split_ifs <;> norm_num
  · rw [sum_word_two]; simp [altWord]; norm_num

/-- Mass one at each of the two one-letter words is not a probability law. -/
theorem isWordLaw_fails : ¬ IsWordLaw (fun _ : Fin 1 → Bool => (1 : ℝ)) := fun h => by
  have := h.2; rw [sum_word_one] at this; norm_num at this

/-- The certain word down, up, as a law on two moves. -/
def downUp (x : Fin 2 → Bool) : ℝ := if x = ![true, false] then 1 else 0

/-- The alternating window law is balanced. -/
theorem isBalanced_holds : IsBalanced altWord := by
  intro u
  rcases word_one u with rfl | rfl <;>
    (rw [sum_word_two, sum_word_two]; simp [init_two, altWord])

/-- The certain word down, up is not balanced: mass leaves the vertex down and never returns. -/
theorem isBalanced_fails : ¬ IsBalanced downUp := fun h => by
  have := h ![true]
  rw [sum_word_two, sum_word_two] at this
  simp [init_two, downUp] at this

/-- The word down, up is an edge from down to up. -/
theorem hasEdge_holds : HasEdge downUp ![true] ![false] :=
  ⟨![true, false], by simp [downUp], init_two _ _, tail_two _ _⟩

/-- The word down, up is not an edge from up to down. -/
theorem hasEdge_fails : ¬ HasEdge downUp ![false] ![true] := by
  rintro ⟨x, hx, h, -⟩
  by_cases e : x = ![true, false]
  · rw [e, init_two] at h; simpa using congrFun h 0
  · simp [downUp, e] at hx

lemma altWord_edge (b : Bool) : HasEdge altWord ![b] ![!b] :=
  ⟨![b, !b], by cases b <;> simp [altWord], init_two _ _, tail_two _ _⟩

/-- The graph of the alternating window law is strongly connected. -/
theorem isStronglyConnected_holds : IsStronglyConnected altWord := by
  intro u v _ _
  rcases word_one u with rfl | rfl <;> rcases word_one v with rfl | rfl
  · exact .refl
  · exact .single (altWord_edge true)
  · exact .single (altWord_edge false)
  · exact .refl

/-- The law with masses `1/2` at two equal down moves and at two equal up moves. -/
def twoLoops (x : Fin 2 → Bool) : ℝ := if x 0 = x 1 then 1 / 2 else 0

/-- Two separate loops are not strongly connected. -/
theorem isStronglyConnected_fails : ¬ IsStronglyConnected twoLoops := fun h => by
  have e : ∀ b : Bool, HasEdge twoLoops ![b] ![b] := fun b =>
    ⟨![b, b], by simp [twoLoops], init_two _ _, tail_two _ _⟩
  have hr := h ![true] ![false] ⟨_, .inl (e true)⟩ ⟨_, .inl (e false)⟩
  have inv : ∀ v, Relation.ReflTransGen (HasEdge twoLoops) ![true] v → v = ![true] := by
    intro v hv
    induction hv with
    | refl => rfl
    | tail _ hs ih =>
      obtain ⟨x, hx, h1, h2⟩ := hs
      have h01 : x 0 = x 1 := by
        by_contra hne; simp [twoLoops, hne] at hx
      rw [ih] at h1
      rw [← h2]
      funext i; fin_cases i
      have := congrFun h1 0
      simp only [Fin.init, Fin.tail] at this ⊢
      exact (h01.symm.trans this)
  simpa using congrFun (inv _ hr) 0

/-- Under the certain word down, up the first move is down with mass one. -/
theorem firstMean_holds : firstMean downUp = 1 := by
  rw [firstMean, sum_word_two]; simp [downUp]

/-- Under the same law the first mean is not the average down fraction `1/2`. -/
theorem firstMean_fails : firstMean downUp ≠ 1 / 2 := by rw [firstMean_holds]; norm_num

/-- In the alternating window law the second move is determined by the first. -/
theorem nextEntropy_holds : nextEntropy altWord = 0 := by
  rw [nextEntropy, wordEntropy, wordEntropy, sum_word_two, sum_word_one, init_sum, init_sum]
  simp [altWord]

/-- A fair second move after a fair first move has positive conditional entropy. -/
theorem nextEntropy_fails : nextEntropy (fun _ : Fin 2 → Bool => 1 / 4) ≠ 0 := by
  rw [nextEntropy, wordEntropy, wordEntropy, sum_word_two, sum_word_one, init_sum, init_sum]
  have h2 := Real.log_pos one_lt_two
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  simp [Real.negMulLog]
  norm_num [h4]
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  intro h; linarith

/-- Product laws are exchangeable. -/
theorem isExchangeable_holds : IsExchangeable (fun x : Fin 3 → Bool => iidMass (1 / 3) x) := by
  intro σ x
  simp only [iidMass_eq_prod, Function.comp_apply]
  exact Equiv.prod_comp σ fun i => coinMass (1 / 3) (x i)

/-- The certain word down, up is not exchangeable. -/
theorem isExchangeable_fails : ¬ IsExchangeable downUp := fun h => by
  have := h (Equiv.swap 0 1) ![true, false]
  have e : (![true, false] : Fin 2 → Bool) ∘ Equiv.swap 0 1 = ![false, true] := by
    funext i; fin_cases i <;> rfl
  rw [e] at this
  simp [downUp] at this

/-- Half of the first two moves of the alternating history are down. -/
theorem downFraction_holds : downFraction 2 (alternating true) = 1 / 2 := by
  rw [downFraction, firstMoves_holds, show downCount ![true, false] = 1 by decide]; norm_num

/-- The down fraction is not the down count. -/
theorem downFraction_fails : downFraction 2 (alternating true) ≠ 1 := by
  rw [downFraction_holds]; norm_num

/-! ## 4. Tests and guaranteed power -/

/-- The constant `1/2` is a randomized test of level `1/2`. -/
theorem isTest_holds : IsTest false (powerNull (1 / 2) 1) (1 / 2) fun _ => 1 / 2 := by
  refine ⟨fun _ => by norm_num, by simp, ?_⟩
  rintro P ⟨u, -, -, h⟩
  rw [sum_word_one, h, h, iidMass_t, iidMass_f]; linarith

/-- The constant `1/2` is not a deterministic test. -/
theorem isTest_fails : ¬ IsTest true (powerNull (1 / 2) 1) (1 / 2) fun _ => 1 / 2 := fun h => by
  have := h.2.1 rfl ![true]; norm_num at this

/-- The source that always goes up. -/
def upSource : Measure (ℕ → Bool) := Measure.dirac fun _ => false

lemma prefixLaw_upSource (n : ℕ) (x : Fin n → Bool) :
    prefixLaw upSource n x = if firstMoves n (fun _ => false) = x then 1 else 0 := by
  rw [prefixLaw, measureReal_def, upSource,
    Measure.dirac_apply' _ (measurableSet_firstMoves_eq n x)]
  by_cases h : firstMoves n (fun _ => false) = x <;> simp [h]

lemma firstMoves_up : firstMoves 1 (fun _ => false) = ![false] := by
  funext i; fin_cases i; rfl

lemma power_upSource (φ : (Fin 1 → Bool) → ℝ) :
    ∑ x, prefixLaw upSource 1 x * φ x = φ ![false] := by
  rw [sum_word_one]; simp [prefixLaw_upSource, firstMoves_up]

lemma power_altSource (φ : (Fin 1 → Bool) → ℝ) :
    ∑ x, prefixLaw altSource 1 x * φ x = (φ ![true] + φ ![false]) / 2 := by
  have a : firstMoves 1 (alternating true) = ![true] := by funext i; fin_cases i; rfl
  have b : firstMoves 1 (alternating false) = ![false] := by funext i; fin_cases i; rfl
  rw [sum_word_one]; simp [prefixLaw_altSource, a, b]; ring

/-- Rejecting on a first down move, the worst of the all-up and the alternating source has rejection
probability `0`. -/
theorem worstPower_holds :
    worstPower {upSource, altSource} (fun x : Fin 1 → Bool => if x = ![true] then 1 else 0) =
      0 := by
  have : {r | ∃ μ ∈ ({upSource, altSource} : Set (Measure (ℕ → Bool))),
      r = ∑ x, prefixLaw μ 1 x * (if x = ![true] then (1 : ℝ) else 0)} = {0, 1 / 2} := by
    ext r
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      Set.mem_ofPred_eq, power_upSource, power_altSource]
    simp
  rw [worstPower, this, csInf_pair]; norm_num

/-- The worst rejection probability is not the larger value `1/2` of the alternating source. -/
theorem worstPower_fails :
    worstPower {upSource, altSource} (fun x : Fin 1 → Bool => if x = ![true] then 1 else 0) ≠
      1 / 2 := by
  rw [worstPower_holds]; norm_num

lemma worstPower_up (φ : (Fin 1 → Bool) → ℝ) : worstPower {upSource} φ = φ ![false] := by
  have : {r | ∃ μ ∈ ({upSource} : Set (Measure (ℕ → Bool))),
      r = ∑ x, prefixLaw μ 1 x * φ x} = {φ ![false]} := by
    ext r; simp [power_upSource]
  rw [worstPower, this, csInf_singleton]

lemma up_le {det : Bool} {φ : (Fin 1 → Bool) → ℝ}
    (h : IsTest det (powerNull (1 / 2) 1) (1 / 4) φ) : φ ![false] ≤ 1 / 4 := by
  by_contra hlt
  push Not at hlt
  have h1 := h.1 ![false]
  have h2 := h.1 ![true]
  have h3 := h.2.2 (fun x => iidMass ((φ ![false] - 1 / 4) / 2) x)
    ⟨_, by linarith, by linarith, fun _ => rfl⟩
  simp only [sum_word_one, iidMass_t, iidMass_f] at h3
  nlinarith

/-- For `d = 1/2` and level `1/4`, the best randomized power against the all-up source is `1/4`. -/
theorem bestPower_holds : bestPower false (powerNull (1 / 2) 1) {upSource} (1 / 4) = 1 / 4 := by
  refine IsGreatest.csSup_eq ⟨⟨fun _ => 1 / 4, ⟨fun _ => by norm_num, by simp, ?_⟩, ?_⟩, ?_⟩
  · rintro P ⟨u, -, -, h⟩
    rw [sum_word_one, h, h, iidMass_t, iidMass_f]; linarith
  · rw [worstPower_up]
  · rintro b ⟨φ, hφ, rfl⟩
    rw [worstPower_up]; exact up_le hφ

/-- For deterministic tests of the same level it is not `1/4`, because no such test can reject the
all-up word. -/
theorem bestPower_fails : bestPower true (powerNull (1 / 2) 1) {upSource} (1 / 4) ≠ 1 / 4 := by
  have : bestPower true (powerNull (1 / 2) 1) {upSource} (1 / 4) = 0 := by
    refine IsGreatest.csSup_eq ⟨⟨fun _ => 0, ⟨fun _ => by norm_num, by simp, ?_⟩, ?_⟩, ?_⟩
    · intro P _; simp
    · rw [worstPower_up]
    · rintro b ⟨φ, hφ, rfl⟩
      rw [worstPower_up]
      rcases hφ.2.1 rfl ![false] with h | h
      · exact h.le
      · have := up_le hφ; rw [h] at this; norm_num at this
  rw [this]; norm_num

/-! ## 5. The limiting value -/

lemma klBin_pos {u d : ℝ} (hd0 : 0 < d) (hdu : d < u) (hu : u ≤ 1) : 0 < klBin u d := by
  have hu0 : 0 < u := hd0.trans hdu
  have h1 : u - d < u * Real.log (u / d) := by
    have := Real.log_lt_sub_one_of_pos (x := d / u) (by positivity)
      (by rw [ne_eq, div_eq_one_iff_eq hu0.ne']; exact hdu.ne)
    have h : Real.log (u / d) = -Real.log (d / u) := by rw [← Real.log_inv, inv_div]
    rw [h]
    have := mul_lt_mul_of_pos_left this hu0
    have e : u * (d / u - 1) = d - u := by field_simp
    linarith
  have h2 : d - u ≤ (1 - u) * Real.log ((1 - u) / (1 - d)) := by
    rcases hu.eq_or_lt with rfl | hu1
    · simp; linarith
    · have p : 0 < 1 - u := by linarith
      have p' : 0 < 1 - d := by linarith
      have := Real.log_le_sub_one_of_pos (x := (1 - d) / (1 - u)) (by positivity)
      have h : Real.log ((1 - u) / (1 - d)) = -Real.log ((1 - d) / (1 - u)) := by
        rw [← Real.log_inv, inv_div]
      rw [h]
      have := mul_le_mul_of_nonneg_left this p.le
      have e : (1 - u) * ((1 - d) / (1 - u) - 1) = u - d := by field_simp; ring
      linarith
  unfold klBin; linarith

lemma cutoff_top {d : ℝ} (hd : d ≤ 1) : cutoff d ⊤ = 1 := by
  have : {u | d ≤ u ∧ u ≤ 1 ∧ ENNReal.ofReal (klBin u d) ≤ ⊤} = Set.Icc d 1 := by
    ext u; simp
  rw [cutoff, this, csSup_Icc hd]

lemma cutoff_zero {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) : cutoff d 0 = d := by
  have : {u | d ≤ u ∧ u ≤ 1 ∧ ENNReal.ofReal (klBin u d) ≤ 0} = {d} := by
    ext u
    simp only [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_contra hne
      exact (klBin_pos hd0 (lt_of_le_of_ne h1 (Ne.symm hne)) h2).not_ge h3
    · rintro rfl
      refine ⟨le_rfl, hd1.le, ?_⟩
      rw [klBin, div_self hd0.ne', div_self (by linarith)]; simp
  rw [cutoff, this, csSup_singleton]

/-- The divergence of a certain down move from a fair move is `log 2`. -/
theorem klBin_holds : klBin 1 (1 / 2) = Real.log 2 := by simp [klBin]

/-- The divergence from a fair move does not vanish at `u = 1`. -/
theorem klBin_fails : klBin 1 (1 / 2) ≠ 0 := by
  rw [klBin_holds]; exact (Real.log_pos one_lt_two).ne'

/-- With exponent `c = ∞` the cutoff is `1`. -/
theorem cutoff_holds : cutoff (1 / 2) ⊤ = 1 := cutoff_top (by norm_num)

/-- With exponent `c = 0` the cutoff is `d`, not `1`. -/
theorem cutoff_fails : cutoff (1 / 2) 0 ≠ 1 := by
  rw [cutoff_zero (by norm_num) (by norm_num)]; norm_num

/-- A deterministic test pays nothing at down frequency zero. -/
theorem cost_holds : cost true (1 / 3) (1 / 2) 0 = 0 := by norm_num [cost]

/-- A randomized test pays the level at down frequency zero. -/
theorem cost_fails : cost false (1 / 3) (1 / 2) 0 ≠ 0 := by norm_num [cost]

lemma feasible_dirac {q H : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hH : H ≤ Real.binEntropy q) :
    Feasible q H (Measure.dirac q) := by
  refine ⟨inferInstance, ?_, by simp, by simpa using hH⟩
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
  simp [h0, h1]

/-- Mass one at `1/2` has mean `1/2` and entropy integral `h(1/2)`. -/
theorem feasible_holds : Feasible (1 / 2) (Real.binEntropy (1 / 2)) (Measure.dirac (1 / 2)) :=
  feasible_dirac (by norm_num) (by norm_num) le_rfl

/-- Mass one at `1/3` does not have mean `1/2`. -/
theorem feasible_fails : ¬ Feasible (1 / 2) 0 (Measure.dirac (1 / 3)) := fun h => by
  have := h.2.2.1; norm_num at this

lemma cost_nonneg {det : Bool} {α z u : ℝ} (hα : 0 ≤ α) : 0 ≤ cost det α z u := by
  unfold cost; split_ifs <;> linarith

lemma mixValue_zero (det : Bool) {z q H : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hqz : q ≤ z)
    (hH : H ≤ Real.binEntropy q) : mixValue det 0 z q H = 0 := by
  refine IsLeast.csInf_eq ⟨⟨_, feasible_dirac h0 h1 hH, ?_⟩, ?_⟩
  · simp [cost, hqz.not_gt]
  · rintro r ⟨ν, -, rfl⟩
    exact integral_nonneg fun u => cost_nonneg le_rfl

/-- At level zero, a source whose down frequency is at most the cutoff costs nothing. -/
theorem mixValue_holds : mixValue true 0 (1 / 2) (1 / 4) 0 = 0 :=
  mixValue_zero true (by norm_num) (by norm_num) (by norm_num)
    (Real.binEntropy_nonneg (by norm_num) (by norm_num))

/-- With cutoff `1` and limiting level `1/2`, the randomized value is `1/2` and not `0`. -/
theorem mixValue_fails : mixValue false (1 / 2) 1 (1 / 2) 0 ≠ 0 := by
  have : mixValue false (1 / 2) 1 (1 / 2) 0 = 1 / 2 := by
    refine IsLeast.csInf_eq ⟨⟨_, feasible_dirac (by norm_num) (by norm_num)
      (Real.binEntropy_nonneg (by norm_num) (by norm_num)), ?_⟩, ?_⟩
    · norm_num [cost]
    · rintro r ⟨ν, hν, rfl⟩
      have := hν.1
      have h : (fun u => cost false (1 / 2) 1 u) =ᵐ[ν] fun _ => 1 / 2 := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν.2.1] with u hu
        simp only [Set.mem_compl_iff, not_not] at hu
        simp [cost, hu.2.not_gt]
      rw [integral_congr_ae h]; simp
  rw [this]; norm_num

/-- Mass one at `1/4` is a minimizer at level zero with cutoff `1/2`. -/
theorem isMinimizer_holds : IsMinimizer true 0 (1 / 2) (1 / 4) 0 (Measure.dirac (1 / 4)) := by
  refine ⟨feasible_dirac (by norm_num) (by norm_num)
    (Real.binEntropy_nonneg (by norm_num) (by norm_num)), ?_⟩
  rw [mixValue_holds]; norm_num [cost]

/-- Mass one at `1/4` is not a minimizer for mean `1/2`. -/
theorem isMinimizer_fails :
    ¬ IsMinimizer true 0 (1 / 2) (1 / 2) 0 (Measure.dirac (1 / 4)) := fun h => by
  have := h.1.2.2.1; norm_num at this

/-- The first mass of a mixture sits at the first point. -/
theorem pointMix_holds :
    pointMix (1 / 2) (1 / 4) (1 / 4) 0 (1 / 2) 1 {0} = ENNReal.ofReal (1 / 2) := by
  simp [pointMix]

/-- The mixture does not give its middle mass to the first point. -/
theorem pointMix_fails :
    pointMix (1 / 2) (1 / 4) (1 / 4) 0 (1 / 2) 1 {0} ≠ ENNReal.ofReal (1 / 4) := by
  rw [pointMix_holds, ne_eq, ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)]
  norm_num

lemma levels_const {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : Levels (fun _ => α) α 0 := by
  refine ⟨fun _ _ => ⟨h0, h1⟩, h0.le, h1, tendsto_const_nhds, ?_⟩
  rw [← ENNReal.ofReal_zero]
  exact (ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

/-- A constant level has exponent `0`. -/
theorem levels_holds : Levels (fun _ => 1 / 2) (1 / 2) 0 := levels_const (by norm_num) (by norm_num)

/-- A constant level does not have exponent `∞`. -/
theorem levels_fails : ¬ Levels (fun _ => 1 / 2) (1 / 2) ⊤ := fun h =>
  ENNReal.zero_ne_top (tendsto_nhds_unique levels_holds.2.2.2.2 h.2.2.2.2)

/-- Independent fair moves with `d = 1/4` and exponent `D(1/2‖1/4)` are critical. -/
theorem critical_holds : Critical (1 / 4) (1 / 2) (Real.binEntropy (1 / 2))
    (ENNReal.ofReal (klBin (1 / 2) (1 / 4))) := ⟨rfl, by norm_num, rfl⟩

/-- A down frequency below `d` is never critical. -/
theorem critical_fails (c : ℝ≥0∞) :
    ¬ Critical (1 / 2) (1 / 4) (Real.binEntropy (1 / 4)) c := fun h => by
  have := h.2.1; norm_num at this

/-- If the level is exactly `exp(-n D(q‖d))`, the critical value is `Φ(0)`. -/
theorem criticalValue_holds : criticalValue (1 / 4) (1 / 2) 4
    (Real.exp (-(4 * klBin (1 / 2) (1 / 4)))) =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 0 := by
  simp [criticalValue]

private lemma cdf_gaussian_pos (x : ℝ) :
    0 < ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨pos_iff_ne_zero.2 fun h => ?_, measure_lt_top _ _⟩
  have := ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := NNReal)) h
  simp at this

/-- The critical value is a positive normal probability, never `0`. -/
theorem criticalValue_fails (n : ℕ) (a : ℝ) : criticalValue (1 / 4) (1 / 2) n a ≠ 0 :=
  (cdf_gaussian_pos _).ne'

/-- Below the ceiling `d` the limiting value is the mixture value, here `0`. -/
theorem limitValue_holds (a : ℕ → ℝ) (n : ℕ) :
    limitValue true (1 / 2) (1 / 4) (Real.binEntropy (1 / 4)) 0 ⊤ a n = 0 := by
  rw [limitValue, ite_eq_right (critical_fails ⊤), cutoff_holds]
  exact mixValue_zero true (by norm_num) (by norm_num) (by norm_num) le_rfl

/-- In the critical case the limiting value is not `0`. -/
theorem limitValue_fails (a : ℕ → ℝ) (n : ℕ) :
    limitValue true (1 / 4) (1 / 2) (Real.binEntropy (1 / 2)) 0
      (ENNReal.ofReal (klBin (1 / 2) (1 / 4))) a n ≠ 0 := by
  rw [limitValue, ite_eq_left critical_holds]; exact criticalValue_fails n _

/-! ## 6. P-values and evidence rates -/

lemma sum_powerNull {d : ℝ} {n : ℕ} {P : (Fin n → Bool) → ℝ} (h : P ∈ powerNull d n) :
    ∑ x, P x = 1 := by
  obtain ⟨u, -, -, h⟩ := h
  simp only [h, sum_iidMass]

/-- The constant `1` is a p-value. -/
theorem isPValue_holds : IsPValue (powerNull (1 / 2) 3) fun _ => 1 := by
  refine ⟨fun _ => by norm_num, fun P hP v h0 _ => ?_⟩
  by_cases h : (1 : ℝ) ≤ v
  · simp only [h, ite_true, mul_one, sum_powerNull hP]
  · simpa [h] using h0

/-- The constant `0` is not a p-value. -/
theorem isPValue_fails : ¬ IsPValue (powerNull (1 / 2) 3) fun _ => 0 := fun h => by
  have := h.2 (fun x => iidMass (1 / 2) x) ⟨1 / 2, by norm_num, le_rfl, fun _ => rfl⟩ 0 le_rfl
    zero_le_one
  simp only [le_refl, ite_true, mul_one, sum_iidMass] at this
  norm_num at this

/-- A uniform draw is at most `1/2` with probability `1/2`. -/
theorem rejectProb_holds : rejectProb (fun (_ : Fin 1 → Bool) t => t) (1 / 2) ![true] = 1 / 2 := by
  have hs : {t : ℝ | t ≤ 1 / 2} = Set.Iic (1 / 2) := rfl
  rw [rejectProb, hs, measureReal_def, Measure.restrict_apply measurableSet_Iic,
    show Set.Iic (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Icc 0 (1 / 2) by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨a, b, -⟩; exact ⟨b, a⟩
      · rintro ⟨a, b⟩; exact ⟨b, a, by linarith⟩]
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num

/-- A uniform draw is not at most `1/2` with certainty. -/
theorem rejectProb_fails : rejectProb (fun (_ : Fin 1 → Bool) t => t) (1 / 2) ![true] ≠ 1 := by
  rw [rejectProb_holds]; norm_num

lemma isTypedPValue_one (det : Bool) {n : ℕ} {N : Set ((Fin n → Bool) → ℝ)}
    (hN : ∀ P ∈ N, ∑ x, P x = 1) : IsTypedPValue det N fun _ _ => 1 := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by constructor; simp
  refine ⟨fun _ _ => by norm_num, fun _ => measurable_const, fun _ _ _ _ => rfl,
    fun P hP v h0 _ => ?_⟩
  by_cases h : (1 : ℝ) ≤ v
  · have e : ∀ x : Fin n → Bool, rejectProb (fun (_ : Fin n → Bool) _ => (1 : ℝ)) v x = 1 :=
      fun x => by simp [rejectProb, h]
    simp only [e, mul_one, hN P hP, h]
  · have e : ∀ x : Fin n → Bool, rejectProb (fun (_ : Fin n → Bool) _ => (1 : ℝ)) v x = 0 :=
      fun x => by simp [rejectProb, h]
    simpa [e] using h0

/-- The constant `1` is a p-value of the deterministic type. -/
theorem isTypedPValue_holds : IsTypedPValue true (powerNull (1 / 2) 3) fun _ _ => 1 :=
  isTypedPValue_one true fun _ h => sum_powerNull h

/-- A clipped uniform draw is not of the deterministic type. -/
theorem isTypedPValue_fails :
    ¬ IsTypedPValue true (powerNull (1 / 2) 3) fun _ t => max 0 (min t 1) := fun h => by
  have := h.2.2.1 rfl (fun _ => true) 0 1
  norm_num at this

/-- The value `0` carries infinite evidence. -/
theorem evidenceRate_holds : evidenceRate 1 0 = ⊤ := by simp [evidenceRate]

/-- The value `1` does not carry infinite evidence. -/
theorem evidenceRate_fails : evidenceRate 1 1 ≠ ⊤ := by simp [evidenceRate]

/-- For `q ≤ d` the surprisal is the binary entropy. -/
theorem surprisal_holds : surprisal (1 / 2) (1 / 4) = Real.binEntropy (1 / 4) := by
  rw [surprisal, min_eq_left (by norm_num), Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog]
  ring

lemma surprisal_quarter_half :
    surprisal (1 / 4) (1 / 2) = Real.binEntropy (1 / 2) + klBin (1 / 2) (1 / 4) := by
  have e1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have e2 := Real.log_div (x := 1 / 2) (y := 1 / 4) (by norm_num) (by norm_num)
  have e3 := Real.log_div (x := 1 / 2) (y := 1 - 1 / 4) (by norm_num) (by norm_num)
  rw [surprisal, min_eq_right (by norm_num), Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog, klBin, e1, e2, e3]
  linarith

/-- For `q > d` the surprisal is not the binary entropy. -/
theorem surprisal_fails : surprisal (1 / 4) (1 / 2) ≠ Real.binEntropy (1 / 2) := by
  have := klBin_pos (u := 1 / 2) (d := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  rw [surprisal_quarter_half]; linarith

/-! ## 7. Explicit formulas -/

/-- The weight `1` satisfies the constraint when `H = h(q)`. -/
theorem weightSet_holds : 1 ∈ weightSet (1 / 4) (1 / 2) (Real.binEntropy (1 / 2)) := by
  refine ⟨by norm_num, le_rfl, le_of_eq ?_⟩
  norm_num

/-- The weight `0` is below the lower end `1/3` of the interval. -/
theorem weightSet_fails : ¬ (0 : ℝ) ∈ weightSet (1 / 4) (1 / 2) 0 := fun h => by
  have := h.1; norm_num at this

lemma tau_self {d : ℝ} (h0 : 0 < d) (h1 : d < 1) : tau d d = 1 := by
  have hl : Real.log (1 - d) < 0 := Real.log_neg (by linarith) (by linarith)
  rw [tau, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
    div_eq_one_iff_eq (by linarith)]
  ring

/-- The threshold function is `1` at `d`. -/
theorem tau_holds : tau (1 / 3) (1 / 3) = 1 := tau_self (by norm_num) (by norm_num)

/-- It is not `d` at `d`. -/
theorem tau_fails : tau (1 / 3) (1 / 3) ≠ 1 / 3 := by rw [tau_holds]; norm_num

/-- For `α ≤ d` the top point is `1`. -/
theorem isTopPoint_holds : IsTopPoint (1 / 2) (1 / 4) 1 := .inl ⟨by norm_num, rfl⟩

/-- For `α > d` the top point is not `1`. -/
theorem isTopPoint_fails : ¬ IsTopPoint (1 / 2) (3 / 4) 1 := by
  rintro (⟨h, -⟩ | ⟨-, -, h, -⟩) <;> norm_num at h

/-- The vertex over `d` belongs to the triangle. -/
theorem entropyTriangle_holds :
    ((1 / 4, Real.binEntropy (1 / 4)) : ℝ × ℝ) ∈ entropyTriangle (1 / 4) (1 / 2) :=
  subset_convexHull ℝ _ (by simp)

/-- No point of the triangle has height `1`, which is larger than `log 2`. -/
theorem entropyTriangle_fails : ¬ ((1 / 4, 1) : ℝ × ℝ) ∈ entropyTriangle (1 / 4) (1 / 2) := by
  intro h
  have hc : Convex ℝ {p : ℝ × ℝ | p.2 ≤ Real.log 2} :=
    (convex_Iic (Real.log 2)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
  have hs : ({(0, Real.binEntropy 0), (1 / 4, Real.binEntropy (1 / 4)),
      (1 / 2, Real.binEntropy (1 / 2))} : Set (ℝ × ℝ)) ⊆ {p | p.2 ≤ Real.log 2} := by
    rintro p (rfl | rfl | rfl) <;> exact Real.binEntropy_le_log_two
  have h1 : (1 : ℝ) ≤ Real.log 2 := convexHull_min hs hc h
  linarith [Real.log_two_lt_d9]

lemma surprisal_nonneg {d q : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (h0 : 0 < q) (h1 : q < 1) :
    0 ≤ surprisal d q := by
  have hm0 : 0 < min q d := lt_min h0 hd0
  have hm1 : min q d < 1 := (min_le_left _ _).trans_lt h1
  have a := Real.log_nonpos hm0.le hm1.le
  have b := Real.log_nonpos (x := 1 - min q d) (by linarith) (by linarith)
  rw [surprisal]; nlinarith

/-- The alternating source has evidence rate at least `0`. -/
theorem rateClass_holds : altSource ∈ rateClass (1 / 4) 0 :=
  ⟨1 / 2, 0, by norm_num, by norm_num, altSource_mem_sources, by
    rw [sub_zero]; exact surprisal_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- For `d = 1/2`, independent fair moves have evidence rate `0`, so they are not in the class with
rate at least `1`. -/
theorem rateClass_fails : ¬ iidSource (1 / 2) ∈ rateClass (1 / 2) 1 := by
  rintro ⟨q, H, -, -, h, hr⟩
  obtain ⟨rfl, rfl⟩ := rate_unique (iidSource_mem_sources (by norm_num) (by norm_num)) h
  rw [surprisal, min_self, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
    Real.negMulLog] at hr
  linarith

/-- With `r = 0` the class contains every down frequency, so the infimum is `0`. -/
theorem rateClassMean_holds : rateClassMean (1 / 4) 0 = 0 := by
  have : {q | 0 < q ∧ q < 1 ∧ 0 ≤ surprisal (1 / 4) q} = Set.Ioo 0 1 := by
    ext q
    constructor
    · rintro ⟨a, b, -⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨a, b, surprisal_nonneg (by norm_num) (by norm_num) a b⟩
  rw [rateClassMean, this, csInf_Ioo one_pos]

/-- For `d = 1/2` and `r = log 2` no down frequency below `1/2` qualifies. -/
theorem rateClassMean_fails : rateClassMean (1 / 2) (Real.log 2) ≠ 0 := by
  have hne : {q | 0 < q ∧ q < 1 ∧ Real.log 2 ≤ surprisal (1 / 2) q}.Nonempty := by
    refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    rw [surprisal, min_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]
    linarith
  have hb : ∀ q ∈ {q | 0 < q ∧ q < 1 ∧ Real.log 2 ≤ surprisal (1 / 2) q}, 1 / 2 ≤ q := by
    rintro q ⟨h0, h1, h⟩
    by_contra hlt
    push Not at hlt
    have e : surprisal (1 / 2) q = Real.binEntropy q := by
      rw [surprisal, min_eq_left hlt.le, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
        Real.negMulLog, Real.negMulLog]; ring
    rw [e] at h
    exact h.not_gt (Real.binEntropy_lt_log_two.2 (by rw [← one_div]; exact hlt.ne))
  have := le_csInf hne hb
  rw [rateClassMean]; linarith

/-- For deterministic tests with `α < z` and `p ≤ z` the value is `α p / z`. -/
theorem rateValue_holds : rateValue true (1 / 4) (1 / 2) (1 / 4) = 1 / 8 := by
  norm_num [rateValue]

/-- Randomized tests have the larger value `α` there. -/
theorem rateValue_fails : rateValue false (1 / 4) (1 / 2) (1 / 4) ≠ 1 / 8 := by
  norm_num [rateValue]

/-! ## 8. Likelihood comparison -/

lemma supLikelihood_power_t {d : ℝ} (h0 : 0 < d) :
    supLikelihood (powerNull d 1) ![true] = d := by
  refine IsGreatest.csSup_eq ⟨⟨fun x => iidMass d x, ⟨d, h0, le_rfl, fun _ => rfl⟩,
    (iidMass_t d).symm⟩, ?_⟩
  rintro r ⟨P, ⟨u, -, hu, h⟩, rfl⟩
  rw [h, iidMass_t]; exact hu

lemma supLikelihood_power_f {d : ℝ} (h0 : 0 < d) :
    supLikelihood (powerNull d 1) ![false] = 1 := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨_, fun x => iidMass d x, ⟨d, h0, le_rfl, fun _ => rfl⟩, rfl⟩ ?_ ?_
  · rintro r ⟨P, ⟨u, hu, -, h⟩, rfl⟩
    rw [h, iidMass_f]; linarith
  · intro w hw
    refine ⟨_, ⟨fun x => iidMass (min d ((1 - w) / 2)) x,
      ⟨_, lt_min h0 (by linarith), min_le_left _ _, fun _ => rfl⟩, rfl⟩, ?_⟩
    simp only [iidMass_f]
    linarith [min_le_right d ((1 - w) / 2)]

/-- For one down move the likelihood supremum over the power-utility null is `d`. -/
theorem supLikelihood_holds : supLikelihood (powerNull (1 / 2) 1) ![true] = 1 / 2 :=
  supLikelihood_power_t (by norm_num)

/-- For one up move the supremum is `1`, approached as `u → 0`, and not the value at `u = d`. -/
theorem supLikelihood_fails : supLikelihood (powerNull (1 / 2) 1) ![false] ≠ 1 / 2 := by
  rw [supLikelihood_power_f (by norm_num)]; norm_num

/-- The power-utility null has likelihood price `1` against itself. -/
theorem likelihoodPrice_holds : likelihoodPrice (1 / 2) (powerNull (1 / 2) 1) = 1 := by
  have : ∀ x : Fin 1 → Bool, supLikelihood (powerNull (1 / 2) 1) x /
      supLikelihood (powerNull (1 / 2) 1) x = 1 := by
    intro x
    rcases word_one x with rfl | rfl
    · rw [supLikelihood_power_t (by norm_num)]; norm_num
    · rw [supLikelihood_power_f (by norm_num)]; norm_num
  rw [likelihoodPrice]; simp only [this, ciSup_const]

/-- A law that is certain of a down move costs a factor `2` when `d = 1/2`. -/
theorem likelihoodPrice_fails :
    likelihoodPrice (1 / 2) {fun x : Fin 1 → Bool => if x = ![true] then (1 : ℝ) else 0} ≠ 1 := by
  have h := le_ciSup (f := fun x : Fin 1 → Bool =>
    supLikelihood {fun x : Fin 1 → Bool => if x = ![true] then (1 : ℝ) else 0} x /
      supLikelihood (powerNull (1 / 2) 1) x) (Set.finite_range _).bddAbove ![true]
  have e : supLikelihood {fun x : Fin 1 → Bool => if x = ![true] then (1 : ℝ) else 0} ![true] =
      1 := by
    simp [supLikelihood]
  simp only [e, supLikelihood_power_t (show (0 : ℝ) < 1 / 2 by norm_num)] at h
  rw [likelihoodPrice]
  intro h'
  rw [h'] at h; norm_num at h

/-- The function vanishes at the endpoint `u = d`. -/
theorem kappaFun_holds : kappaFun (1 / 2) (1 / 2) = 0 := by norm_num [kappaFun]

lemma kappaFun_quarter_pos : 0 < kappaFun (1 / 2) (1 / 4) := by
  have : 0 < √(2 * Real.pi * (1 / 4) * (1 - 1 / 4)) :=
    Real.sqrt_pos.2 (by have := Real.pi_pos; nlinarith)
  rw [kappaFun]; exact mul_pos this (by norm_num)

/-- It does not vanish at an interior point. -/
theorem kappaFun_fails : kappaFun (1 / 2) (1 / 4) ≠ 0 := kappaFun_quarter_pos.ne'

/-- The constant is at least every interior value. -/
theorem kappa_holds : kappaFun (1 / 2) (1 / 4) ≤ kappa (1 / 2) := by
  refine le_csSup ⟨√(2 * Real.pi), ?_⟩ ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
  rintro _ ⟨u, ⟨h0, h1⟩, rfl⟩
  have hpi := Real.pi_pos
  have a : √(2 * Real.pi * u * (1 - u)) ≤ √(2 * Real.pi) := by
    refine Real.sqrt_le_sqrt ?_
    have : u * (1 - u) ≤ 1 := by nlinarith
    nlinarith
  have b : 0 ≤ u * (1 - 1 / 2) / ((1 - u) * (1 / 2)) :=
    div_nonneg (by linarith) (by nlinarith)
  have c := Real.sqrt_nonneg (2 * Real.pi * u * (1 - u))
  rw [kappaFun]; nlinarith

/-- The constant is not `0`. -/
theorem kappa_fails : kappa (1 / 2) ≠ 0 := (kappaFun_quarter_pos.trans_le kappa_holds).ne'

/-! ## 9. Hypothesis witnesses

For each theorem of `Challenge.lean` with hypotheses, one choice of all its variables that satisfies
every hypothesis. -/

private lemma entropy_nonneg_half : 0 ≤ Real.binEntropy (1 / 2) :=
  Real.binEntropy_nonneg (by norm_num) (by norm_num)

lemma sum_longNull {d : ℝ} (h0 : 0 < d) (h1 : d < 1) {n m : ℕ} {P : (Fin n → Bool) → ℝ}
    (h : P ∈ longNull d n m) : ∑ x, P x = 1 := by
  obtain ⟨Q, ⟨g, hg, -, hQ⟩, hP⟩ := h
  have e : ∑ x, P x = ∑ y, Q y := by
    simp only [hP, prefixMarginal]
    rw [Finset.sum_comm]; simp
  have hpos : 0 < ∑ y : Fin (n + m) → Bool, iidMass d y * g (downCount y) :=
    Finset.sum_pos (fun y _ => mul_pos (by
      rw [iidMass_eq_prod]; exact Finset.prod_pos fun i _ => coinMass_pos h0 h1 _) (hg _))
      Finset.univ_nonempty
  rw [e]
  simp only [hQ, tiltLaw]
  rw [← Finset.sum_div, div_self hpos.ne']

/-- Witness for `worst_case_power`. -/
theorem worst_case_power_nonvacuous : ∃ d : ℝ, ∃ _ : 0 < d, ∃ _ : d < 1, True :=
  ⟨1 / 2, by norm_num, by norm_num, trivial⟩

lemma levels_witness : Levels (fun _ => 1 / 3) (1 / 3) 0 :=
  levels_const (by norm_num) (by norm_num)

/-- Witness for `best_power_limit`, with a positive entropy rate. -/
theorem best_power_limit_nonvacuous : ∃ d : ℝ, ∃ _ : 0 < d, ∃ _ : d < 1, ∃ _ : Bool, ∃ q H α : ℝ,
    ∃ c : ℝ≥0∞, ∃ a : ℕ → ℝ, ∃ _ : 0 < q, ∃ _ : q < 1, ∃ _ : 0 ≤ H,
    ∃ _ : H ≤ Real.binEntropy q, ∃ _ : Levels a α c, True :=
  ⟨1 / 4, by norm_num, by norm_num, true, 1 / 2, Real.binEntropy (1 / 2), 1 / 3, 0, _,
    by norm_num, by norm_num, entropy_nonneg_half, le_rfl, levels_witness, trivial⟩

/-- Witness for `three_frequencies_suffice`. -/
theorem three_frequencies_suffice_nonvacuous : ∃ _ : Bool, ∃ α z q H : ℝ, ∃ _ : 0 ≤ α,
    ∃ _ : α < 1, ∃ _ : 0 < z, ∃ _ : z ≤ 1, ∃ _ : 0 < q, ∃ _ : q < 1, ∃ _ : 0 ≤ H,
    ∃ _ : H ≤ Real.binEntropy q, True :=
  ⟨true, 1 / 3, 1 / 4, 1 / 2, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, le_rfl, entropy_nonneg_half, trivial⟩

/-- Witness for `critical_case`. -/
theorem critical_case_nonvacuous : ∃ d q : ℝ, ∃ _ : 0 < d, ∃ _ : d < q, ∃ _ : q < 1, True :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, trivial⟩

/-- The levels `exp(-n D(1/2‖1/4))` have the critical exponent and limit `0`, so the critical case
of `critical_case`, `best_power_limit` and `simultaneous_attainment` occurs. -/
theorem critical_levels_exist : ∃ a : ℕ → ℝ,
    Levels a 0 (ENNReal.ofReal (klBin (1 / 2) (1 / 4))) ∧
      Critical (1 / 4) (1 / 2) (Real.binEntropy (1 / 2))
        (ENNReal.ofReal (klBin (1 / 2) (1 / 4))) := by
  have hD : 0 < klBin (1 / 2) (1 / 4) := by
    have h : klBin (1 / 2) (1 / 4) = 1 / 2 * Real.log (4 / 3) := by
      rw [klBin, show (1 / 2 : ℝ) / (1 / 4) = 2 by norm_num,
        show ((1 : ℝ) - 1 / 2) / (1 - 1 / 4) = 2 / 3 by norm_num,
        show (4 / 3 : ℝ) = 2 * (2 / 3) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    rw [h]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  refine ⟨fun n => Real.exp (-(n * klBin (1 / 2) (1 / 4))),
    ⟨fun n hn => ⟨Real.exp_pos _, ?_⟩, le_rfl, one_pos, ?_, ?_⟩, rfl, by norm_num, rfl⟩
  · rw [Real.exp_lt_one_iff]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  · exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hD)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    rw [Real.log_exp, neg_neg, mul_div_cancel_left₀ _ this]

/-- Witness for `simultaneous_attainment`. -/
theorem simultaneous_attainment_nonvacuous :
    ∃ d : ℝ, ∃ _ : 0 < d, ∃ _ : d < 1, ∃ _ : Bool, True :=
  ⟨1 / 2, by norm_num, by norm_num, true, trivial⟩

/-- One uniform draw used at every horizon. -/
def commonDraw : Measure (ℕ → ℝ) := (volume.restrict (Set.Icc (0 : ℝ) 1)).map fun t _ => t

private lemma measurable_diag : Measurable fun (t : ℝ) (_ : ℕ) => t := by fun_prop

private lemma commonDraw_prob : IsProbabilityMeasure commonDraw := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by constructor; simp
  constructor
  rw [commonDraw, Measure.map_apply measurable_diag .univ, Set.preimage_univ, measure_univ]

private lemma commonDraw_marginal (n : ℕ) :
    commonDraw.map (fun t => t n) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [commonDraw, Measure.map_map (measurable_pi_apply n) measurable_diag]
  exact Measure.map_id

/-- Witness for `evidence_rate_converse`: the alternating source, the constant p-value `1` and one
draw used at all horizons. -/
theorem evidence_rate_converse_nonvacuous : ∃ d : ℝ, ∃ _ : 0 < d, ∃ _ : d < 1, ∃ q H : ℝ,
    ∃ _ : 0 < q, ∃ _ : q < 1, ∃ μ : Measure (ℕ → Bool), ∃ _ : μ ∈ sources q H,
    ∃ v : ∀ n : ℕ, (Fin n → Bool) → ℝ → ℝ,
    ∃ _ : ∀ n, IsTypedPValue false (powerNull d n) (v n),
    ∃ ρ : Measure (ℕ → ℝ), ∃ _ : IsProbabilityMeasure ρ,
    ∃ _ : ∀ n, ρ.map (fun t => t n) = volume.restrict (Set.Icc (0 : ℝ) 1), True :=
  ⟨1 / 4, by norm_num, by norm_num, 1 / 2, 0, by norm_num, by norm_num, altSource,
    altSource_mem_sources, fun _ _ _ => 1,
    fun _ => isTypedPValue_one false fun _ h => sum_powerNull h,
    commonDraw, commonDraw_prob, commonDraw_marginal, trivial⟩

/-- Witness for `evidence_rate_eq_zero_iff`. -/
theorem evidence_rate_eq_zero_iff_nonvacuous : ∃ d : ℝ, ∃ _ : 0 < d, ∃ _ : d < 1, ∃ q H : ℝ,
    ∃ _ : 0 < q, ∃ _ : q < 1, ∃ μ : Measure (ℕ → Bool), ∃ _ : μ ∈ sources q H, True :=
  ⟨1 / 4, by norm_num, by norm_num, 1 / 2, 0, by norm_num, by norm_num, altSource,
    altSource_mem_sources, trivial⟩

/-- Witness for `positive_level_randomized`. -/
theorem positive_level_randomized_nonvacuous : ∃ d α : ℝ, ∃ _ : 0 < d, ∃ _ : d < 1, ∃ _ : 0 < α,
    ∃ _ : α < 1, True :=
  ⟨1 / 4, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

/-- Witness for `threshold_function`. -/
theorem threshold_function_nonvacuous : ∃ d : ℝ, ∃ _ : 0 < d, ∃ _ : d < 1, True :=
  ⟨1 / 2, by norm_num, by norm_num, trivial⟩

/-- For `d = 1/4` and `α = h(1/4)/log 2`, which is larger than `d`, the top point is `1/2`. -/
lemma topPoint_witness : 1 / 4 < Real.binEntropy (1 / 4) / Real.log 2 ∧
    Real.binEntropy (1 / 4) / Real.log 2 < 1 ∧
    IsTopPoint (1 / 4) (Real.binEntropy (1 / 4) / Real.log 2) (1 / 2) := by
  have h2 := Real.log_pos one_lt_two
  have h4 : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; norm_num
  have hlow : 1 / 4 < Real.binEntropy (1 / 4) / Real.log 2 := by
    rw [lt_div_iff₀ h2, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
      Real.negMulLog, h4]
    have := Real.log_nonpos (x := 1 - 1 / 4) (by norm_num) (by norm_num)
    linarith
  refine ⟨hlow, ?_, .inr ⟨hlow, by norm_num, by norm_num, ?_⟩⟩
  · rw [div_lt_one h2]; exact Real.binEntropy_lt_log_two.2 (by norm_num)
  · rw [tau, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self, mul_zero, sub_zero, one_div 2,
      Real.log_inv, neg_neg]

/-- Witness for `deterministic_rule`, with `α > d`. -/
theorem deterministic_rule_nonvacuous : ∃ d α q H vs : ℝ, ∃ _ : 0 < d, ∃ _ : d < 1, ∃ _ : 0 < α,
    ∃ _ : α < 1, ∃ _ : 0 < q, ∃ _ : q < 1, ∃ _ : 0 ≤ H, ∃ _ : H ≤ Real.binEntropy q,
    ∃ _ : IsTopPoint d α vs, True :=
  ⟨1 / 4, _, 1 / 2, 0, 1 / 2, by norm_num, by norm_num,
    lt_trans (by norm_num) topPoint_witness.1, topPoint_witness.2.1, by norm_num, by norm_num,
    le_rfl, entropy_nonneg_half, topPoint_witness.2.2, trivial⟩

/-- Witness for `three_frequencies_necessary`. -/
theorem three_frequencies_necessary_nonvacuous : ∃ d α vs : ℝ, ∃ _ : 0 < d, ∃ _ : d < α,
    ∃ _ : α < 1, ∃ _ : IsTopPoint d α vs, True :=
  ⟨1 / 4, _, 1 / 2, by norm_num, topPoint_witness.1, topPoint_witness.2.1, topPoint_witness.2.2,
    trivial⟩

/-- Witness for `vanishing_level`. -/
theorem vanishing_level_nonvacuous : ∃ _ : Bool, ∃ z q H : ℝ, ∃ _ : 0 < z, ∃ _ : z ≤ 1,
    ∃ _ : 0 < q, ∃ _ : q < 1, ∃ _ : 0 ≤ H, ∃ _ : H ≤ Real.binEntropy q, True :=
  ⟨true, 1 / 4, 1 / 2, 0, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl,
    entropy_nonneg_half, trivial⟩

/-- Witness for `rate_class_power`. -/
theorem rate_class_power_nonvacuous : ∃ d : ℝ, ∃ _ : 0 < d, ∃ _ : d < 1, ∃ _ : Bool,
    ∃ r α : ℝ, ∃ c : ℝ≥0∞, ∃ a : ℕ → ℝ, ∃ _ : 0 ≤ r, ∃ _ : (rateClass d r).Nonempty,
    ∃ _ : Levels a α c, True :=
  ⟨1 / 4, by norm_num, by norm_num, true, 0, 1 / 3, 0, _, le_rfl, ⟨_, rateClass_holds⟩,
    levels_witness, trivial⟩

/-- Witness for `quarter_half_example`, whose only variable is the type of test. -/
theorem quarter_half_example_nonvacuous : ∃ _ : Bool, True := ⟨true, trivial⟩

/-- Witness for `finite_windows`. -/
theorem finite_windows_nonvacuous : ∃ _ : ℕ, ∃ q H : ℝ, ∃ _ : 0 < q, ∃ _ : q < 1, ∃ _ : 0 ≤ H,
    ∃ _ : H ≤ Real.binEntropy q, True :=
  ⟨3, 1 / 2, 0, by norm_num, by norm_num, le_rfl, entropy_nonneg_half, trivial⟩

/-- The uniform law on two moves satisfies every condition placed on a window law in
`finite_windows`, at the positive entropy rate `h(1/2)`: it is a probability law, balanced, strongly
connected, positive and exchangeable, with first mean `1/2` and `J ≥ h(1/2)`. -/
theorem window_conditions_occur : 0 < Real.binEntropy (1 / 2) ∧
    ∃ P : (Fin (1 + 1) → Bool) → ℝ, IsWordLaw P ∧ IsBalanced P ∧ IsStronglyConnected P ∧
      (∀ x, 0 < P x) ∧ IsExchangeable P ∧ firstMean P = 1 / 2 ∧
      Real.binEntropy (1 / 2) ≤ nextEntropy P := by
  refine ⟨Real.binEntropy_pos (by norm_num) (by norm_num), fun _ => 1 / 4,
    ⟨fun _ => by norm_num, ?_⟩, ?_, ?_, fun _ => by norm_num, fun _ _ => rfl, ?_, ?_⟩
  · exact (sum_word_two fun _ => 1 / 4).trans (by norm_num)
  · intro u
    rw [init_sum]
    refine Eq.trans ?_ (sum_word_two fun x : Fin 2 → Bool =>
      if (Fin.tail x : Fin 1 → Bool) = u then (1 / 4 : ℝ) else 0).symm
    simp only [tail_two]
    rcases word_one u with rfl | rfl <;> norm_num
  · intro u v _ _
    refine .single ⟨![u 0, v 0], by norm_num, ?_, ?_⟩
    · rw [init_two]; funext i; fin_cases i; rfl
    · rw [tail_two]; funext i; fin_cases i; rfl
  · refine (sum_word_two fun x : Fin 2 → Bool => if x 0 = true then (1 / 4 : ℝ) else 0).trans ?_
    norm_num
  · rw [nextEntropy, wordEntropy, wordEntropy, sum_word_one, init_sum, init_sum]
    have e : ∑ _x : Fin (1 + 1) → Bool, Real.negMulLog (1 / 4) = 4 * Real.negMulLog (1 / 4) :=
      (sum_word_two fun _ => Real.negMulLog (1 / 4)).trans (by ring)
    rw [e]
    have h4 : Real.log (1 / 4) = -(2 * Real.log 2) := by
      rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; norm_num
    have hb : Real.binEntropy (1 / 2) = Real.log 2 := by
      rw [one_div]; exact Real.binEntropy_two_inv
    rw [hb]
    norm_num [Real.negMulLog, h4, Real.log_inv]
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    linarith

/-- Witness for `frequency_limits`. -/
theorem frequency_limits_nonvacuous : ∃ q H : ℝ, ∃ _ : 0 < q, ∃ _ : q < 1, ∃ _ : 0 ≤ H,
    ∃ _ : H ≤ Real.binEntropy q, True :=
  ⟨1 / 2, 0, by norm_num, by norm_num, le_rfl, entropy_nonneg_half, trivial⟩

lemma downCount_alternating (b : Bool) (j : ℕ) :
    downCount (firstMoves (2 * j) (alternating b)) = j := by
  have h : ∀ n (w : ℕ → Bool), downCount (firstMoves n w) =
      ∑ i ∈ Finset.range n, if w i = true then 1 else 0 := fun n w => by
    rw [downCount, Finset.card_filter, Finset.sum_range]; rfl
  rw [h]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have e1 : alternating b (2 * j) = b := by simp [alternating]
    have e2 : alternating b (2 * j + 1) = !b := by simp [alternating, Nat.add_mod]
    rw [e1, e2]; cases b <;> simp

/-- The hypotheses of the first part of `frequency_limits` hold for the alternating source at the
horizons `2 j`, whose down fractions converge to `1/2`. -/
theorem frequency_limit_hypotheses_occur : ∃ (A : ℕ → Measure (ℕ → Bool)) (k : ℕ → ℕ)
    (ν : Measure ℝ), StrictMono k ∧ (∀ j, A j ∈ sources (1 / 2) 0) ∧ IsProbabilityMeasure ν ∧
      ∀ f : ℝ →ᵇ ℝ, Tendsto (fun j => ∫ w, f (downFraction (k j) w) ∂(A j)) atTop
        (𝓝 (∫ u, f u ∂ν)) := by
  refine ⟨fun _ => altSource, fun j => 2 * j, Measure.dirac (1 / 2),
    fun _ _ h => by simpa using h, fun _ => altSource_mem_sources, inferInstance, fun f => ?_⟩
  rw [integral_dirac]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  have e : ∀ b, downFraction (2 * j) (alternating b) = 1 / 2 := fun b => by
    have : (j : ℝ) ≠ 0 := by positivity
    rw [downFraction, downCount_alternating]; push_cast; field_simp
  have h : (fun w => f (downFraction (2 * j) w)) =ᵐ[altSource] fun _ => f (1 / 2) :=
    ae_altSource_iff.2 ⟨by simp only [e], by simp only [e]⟩
  rw [integral_congr_ae h]; simp

/-- Witness for `hidden_rate`, with `q ≤ d` and `H < h(q)`. -/
theorem hidden_rate_nonvacuous : ∃ d q H : ℝ, ∃ _ : 0 < d, ∃ _ : d < 1, ∃ _ : 0 < q, ∃ _ : q < 1,
    ∃ _ : 0 ≤ H, ∃ _ : H ≤ Real.binEntropy q, True :=
  ⟨1 / 2, 1 / 2, 0, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl,
    entropy_nonneg_half, trivial⟩

/-- Witness for `likelihood_cost`. -/
theorem likelihood_cost_nonvacuous : ∃ d : ℝ, ∃ _ : 0 < d, ∃ _ : d < 1, True :=
  ⟨1 / 2, by norm_num, by norm_num, trivial⟩

/-- Witness for `longer_horizon_limits`, with a proportional extension of the horizon. -/
theorem longer_horizon_limits_nonvacuous : ∃ d : ℝ, ∃ _ : 0 < d, ∃ _ : d < 1, ∃ _ : ℕ → ℕ, True :=
  ⟨1 / 2, by norm_num, by norm_num, fun n => n, trivial⟩

/-- The constant `1` is a p-value for every longer-horizon null, as the last part of
`longer_horizon_limits` assumes of its sequence. -/
theorem longNull_pvalue_exists (n m : ℕ) :
    IsTypedPValue false (longNull (1 / 2) n m) fun _ _ => 1 :=
  isTypedPValue_one false fun _ h => sum_longNull (by norm_num) (by norm_num) h

/-- Witness for `exchangeable_prefix_bound`: a product law on `2 + 3` moves. -/
theorem exchangeable_prefix_bound_nonvacuous : ∃ n m : ℕ, ∃ _ : 1 ≤ m,
    ∃ P : (Fin (n + m) → Bool) → ℝ, ∃ _ : IsWordLaw P, ∃ _ : IsExchangeable P,
    ∃ _ : Fin n → Bool, True := by
  refine ⟨2, 3, by norm_num, fun x => iidMass (1 / 3) x, ⟨fun x => ?_, sum_iidMass _ _⟩, ?_,
    fun _ => true, trivial⟩
  · simp only [iidMass_eq_prod]
    exact Finset.prod_nonneg fun i _ => coinMass_nonneg (by norm_num) (by norm_num) _
  · intro σ x
    simp only [iidMass_eq_prod, Function.comp_apply]
    exact Equiv.prod_comp σ fun i => coinMass (1 / 3) (x i)

/-- Witness for `longer_horizon_likelihood`. -/
theorem longer_horizon_likelihood_nonvacuous : ∃ d : ℝ, ∃ _ : 0 < d, ∃ _ : d < 1, True :=
  ⟨1 / 2, by norm_num, by norm_num, trivial⟩

/-- Horizons as in the last part of `longer_horizon_likelihood` exist: `n_j = (j + 1)²` and
`m_j = j`. Along them the scaled likelihood price for `d = 1/2` tends to `√(π/e)`. -/
theorem sublinear_extensions_exist : ∃ n m : ℕ → ℕ, (∀ j, 1 ≤ n j) ∧ Tendsto m atTop atTop ∧
    Tendsto (fun j => (m j : ℝ) / n j) atTop (𝓝 0) ∧
    Tendsto (fun j => likelihoodPrice (1 / 2) (longNull (1 / 2) (n j) (m j)) /
      √((n j : ℝ) / m j)) atTop (𝓝 √(Real.pi / Real.exp 1)) := by
  have hn : ∀ j : ℕ, 1 ≤ (j + 1) ^ 2 := fun j => Nat.one_le_pow _ _ j.succ_pos
  have h : Tendsto (fun j : ℕ => (j : ℝ) / ((j + 1) ^ 2 : ℕ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => by positivity) (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  exact ⟨fun j => (j + 1) ^ 2, fun j => j, hn, tendsto_id, h,
    LongHorizon.tendsto_likelihoodPrice (n := fun j => (j + 1) ^ 2) (m := fun j => j) (by norm_num)
      (by norm_num) hn tendsto_id h⟩

end

end OnePriceHistoryVersusEveryRisk.Sanity
