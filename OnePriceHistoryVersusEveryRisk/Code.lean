/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A universal code for binary words

The code is a mixture over all orders `j` of Markov laws whose parameters have the uniform law. The file
proves that it is a positive probability law on words and bounds its code length.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

/-- The infinite history that starts with the word `x` and continues with up moves. -/
def extendWord {n : ℕ} (x : Fin n → Bool) : ℕ → Bool := fun i =>
  if h : i < n then x ⟨i, h⟩ else false

/-- The number of positions `i < m` at which the word `v` starts in the history `y`. -/
def occ (k m : ℕ) (y : ℕ → Bool) (v : Fin k → Bool) : ℕ :=
  ((Finset.range m).filter fun i => firstMoves k (shift^[i] y) = v).card

/-- The integral `∫ u ^ a (1 - u) ^ b du` over `[0,1]`, in closed form. -/
def lap (a b : ℕ) : ℝ := 1 / (((a : ℝ) + b + 1) * (a + b).choose a)

/-- The mass of the first `n` moves of `y` under the order-`j` law: `min(j,n)` fair moves, and then for
each word `w` of length `j` a down parameter with uniform law on `[0,1]`, used after each occurrence
of `w`. The parameters are integrated out. -/
def orderMass (j n : ℕ) (y : ℕ → Bool) : ℝ :=
  (1 / 2) ^ min j n * ∏ w : Fin j → Bool,
    lap (occ (j + 1) (n - j) y (Fin.snoc w true)) (occ (j + 1) (n - j) y (Fin.snoc w false))

/-- The universal code: the mixture of the order-`j` laws with weights `2 ^ (-j - 1)`. -/
def codeMass {n : ℕ} (x : Fin n → Bool) : ℝ :=
  ∑' j : ℕ, (1 / 2) ^ (j + 1) * orderMass j n (extendWord x)

lemma lap_pos (a b : ℕ) : 0 < lap a b := by
  have : 0 < (a + b).choose a := Nat.choose_pos (by omega)
  unfold lap; positivity

lemma lap_le_one (a b : ℕ) : lap a b ≤ 1 := by
  have h : (1 : ℝ) ≤ (a + b).choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have h' : (1 : ℝ) ≤ (a : ℝ) + b + 1 := by
    have : (0 : ℝ) ≤ (a : ℝ) + b := by positivity
    linarith
  unfold lap
  rw [div_le_one (by positivity)]
  nlinarith

lemma lap_succ_add (a b : ℕ) : lap (a + 1) b + lap a (b + 1) = lap a b := by
  have h1 : ((a + b + 1 : ℕ) : ℝ) * (a + b).choose a =
      (a + b + 1).choose (a + 1) * ((a + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (a + b) a
  have h2 : ((a + b + 1).choose a : ℝ) * ((b + 1 : ℕ) : ℝ) =
      ((a + b + 1 : ℕ) : ℝ) * (a + b).choose a := by
    have := Nat.choose_mul_succ_eq (a + b) a
    rw [show a + b + 1 - a = b + 1 by omega] at this
    have h : (a + b + 1).choose a * (b + 1) = (a + b + 1) * (a + b).choose a := by
      rw [← this]; ring
    exact_mod_cast h
  have p0 : (0 : ℝ) < (a + b).choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have p1 : (0 : ℝ) < (a + b + 1).choose (a + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have p2 : (0 : ℝ) < (a + b + 1).choose a := by exact_mod_cast Nat.choose_pos (by omega)
  unfold lap
  rw [show a + 1 + b = a + b + 1 by omega, show a + (b + 1) = a + b + 1 by omega]
  push_cast at h1 h2 ⊢
  have e1 : (((a + b + 1).choose (a + 1) : ℕ) : ℝ) = (a + b + 1) * (a + b).choose a / (a + 1) := by
    rw [eq_div_iff (by positivity)]; exact h1.symm
  have e2 : (((a + b + 1).choose a : ℕ) : ℝ) = (a + b + 1) * (a + b).choose a / (b + 1) := by
    rw [eq_div_iff (by positivity)]; exact h2
  rw [e1, e2]
  field_simp
  ring

/-- `lap a b` is the mass of a fixed word with `a` down and `b` up moves when the moves are independent
given a down probability with uniform law on `[0,1]`. -/
lemma lap_eq_integral (a b : ℕ) : lap a b = ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ b := by
  induction b generalizing a with
  | zero => simp [lap, integral_pow]
  | succ b ih =>
    have h1 : lap a (b + 1) = lap a b - lap (a + 1) b := by linarith [lap_succ_add a b]
    have hi : ∀ c, IntervalIntegrable (fun u : ℝ => u ^ c * (1 - u) ^ b) volume 0 1 := fun c =>
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [h1, ih, ih, ← intervalIntegral.integral_sub (hi a) (hi (a + 1))]
    refine intervalIntegral.integral_congr fun u _ => ?_
    ring

lemma firstMoves_shift_congr {k i n : ℕ} {y y' : ℕ → Bool} (h : ∀ t, t < n → y t = y' t)
    (hik : i + k ≤ n) : firstMoves k (shift^[i] y) = firstMoves k (shift^[i] y') := by
  funext t
  simp only [firstMoves, shift_iterate]
  exact h _ (by omega)

lemma occ_congr {k m n : ℕ} {y y' : ℕ → Bool} (h : ∀ t, t < n → y t = y' t) (hm : m + k ≤ n + 1)
    (v : Fin k → Bool) : occ k m y v = occ k m y' v := by
  unfold occ
  congr 1
  refine Finset.filter_congr fun i hi => ?_
  rw [firstMoves_shift_congr h (by have := Finset.mem_range.1 hi; omega)]

lemma orderMass_congr {j n : ℕ} {y y' : ℕ → Bool} (h : ∀ t, t < n → y t = y' t) :
    orderMass j n y = orderMass j n y' := by
  unfold orderMass
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  rcases le_or_gt n j with hj | hj
  · simp [Nat.sub_eq_zero_of_le hj, occ]
  · rw [occ_congr h (by omega), occ_congr h (by omega)]

lemma orderMass_pos (j n : ℕ) (y : ℕ → Bool) : 0 < orderMass j n y :=
  mul_pos (by positivity) (Finset.prod_pos fun _ _ => lap_pos _ _)

lemma orderMass_le_one (j n : ℕ) (y : ℕ → Bool) : orderMass j n y ≤ 1 :=
  mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num))
    (Finset.prod_nonneg fun _ _ => (lap_pos _ _).le)
    (Finset.prod_le_one₀ (fun _ _ => (lap_pos _ _).le) fun _ _ => lap_le_one _ _)

lemma occ_succ (k m : ℕ) (y : ℕ → Bool) (v : Fin k → Bool) :
    occ k (m + 1) y v = occ k m y v + if firstMoves k (shift^[m] y) = v then 1 else 0 := by
  unfold occ
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

/-- The order-`j` masses of the two continuations of the first `n` moves add up. -/
lemma orderMass_update_add (j n : ℕ) (y : ℕ → Bool) :
    orderMass j (n + 1) (Function.update y n true) +
      orderMass j (n + 1) (Function.update y n false) = orderMass j n y := by
  rcases lt_or_ge n j with hj | hj
  · simp only [orderMass, Nat.sub_eq_zero_of_le hj.le, Nat.sub_eq_zero_of_le (show n + 1 ≤ j from hj),
      min_eq_right hj.le, min_eq_right (show n + 1 ≤ j from hj), occ, Finset.range_zero,
      Finset.filter_empty, Finset.card_empty, pow_succ]
    ring
  · set w₀ : Fin j → Bool := firstMoves j (shift^[n - j] y) with hw
    have hword : ∀ b : Bool, firstMoves (j + 1) (shift^[n - j] (Function.update y n b)) =
        Fin.snoc w₀ b := by
      intro b
      funext t
      refine Fin.lastCases ?_ (fun t => ?_) t
      · simp only [firstMoves, shift_iterate, Fin.snoc_last, Fin.val_last]
        rw [show j + (n - j) = n by omega, Function.update_self]
      · simp only [firstMoves, shift_iterate, Fin.snoc_castSucc, Fin.val_castSucc, hw]
        rw [Function.update_of_ne (by omega)]
    have hocc : ∀ (b c : Bool) (w : Fin j → Bool),
        occ (j + 1) (n + 1 - j) (Function.update y n b) (Fin.snoc w c) =
          occ (j + 1) (n - j) y (Fin.snoc w c) + if w₀ = w ∧ b = c then 1 else 0 := by
      intro b c w
      rw [show n + 1 - j = n - j + 1 by omega, occ_succ, hword,
        occ_congr (y := Function.update y n b) (y' := y) (n := n)
          (fun t ht => Function.update_of_ne (by omega) _ _) (by omega)]
      congr 1
      simp only [Fin.snoc_inj]
    have hne : ∀ (b : Bool), ∏ w ∈ Finset.univ.erase w₀,
        lap (occ (j + 1) (n + 1 - j) (Function.update y n b) (Fin.snoc w true))
          (occ (j + 1) (n + 1 - j) (Function.update y n b) (Fin.snoc w false)) =
        ∏ w ∈ Finset.univ.erase w₀,
          lap (occ (j + 1) (n - j) y (Fin.snoc w true))
            (occ (j + 1) (n - j) y (Fin.snoc w false)) := by
      intro b
      refine Finset.prod_congr rfl fun w hw' => ?_
      have : w₀ ≠ w := (Finset.ne_of_mem_erase hw').symm
      simp [hocc, this]
    unfold orderMass
    rw [min_eq_left hj, min_eq_left (show j ≤ n + 1 by omega)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀), ← Finset.mul_prod_erase _ _
      (Finset.mem_univ w₀), ← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀), hne, hne]
    simp only [hocc]
    simp only [true_and, reduceCtorEq, ite_true, ite_false, add_zero]
    rw [← lap_succ_add (occ (j + 1) (n - j) y (Fin.snoc w₀ true))
      (occ (j + 1) (n - j) y (Fin.snoc w₀ false))]
    ring

lemma extendWord_snoc {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    extendWord (Fin.snoc x b : Fin (n + 1) → Bool) = Function.update (extendWord x) n b := by
  funext i
  rcases lt_trichotomy i n with h | h | h
  · rw [Function.update_of_ne h.ne]
    simp only [extendWord, h, show i < n + 1 by omega, dite_true]
    exact Fin.snoc_castSucc (α := fun _ => Bool) b x ⟨i, h⟩
  · subst h
    rw [Function.update_self]
    simp only [extendWord, Nat.lt_succ_self, dite_true]
    exact Fin.snoc_last (α := fun _ => Bool) b x
  · rw [Function.update_of_ne h.ne']
    simp [extendWord, show ¬ i < n + 1 by omega, show ¬ i < n by omega]

lemma sum_words_snoc_add {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, f x = ∑ x : Fin n → Bool, (f (Fin.snoc x true) + f (Fin.snoc x false)) := by
  rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ => Bool) (fun p => f (Fin.snoc p.2 p.1)) f
    fun _ => rfl, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun x _ => by simp

lemma sum_orderMass (j n : ℕ) : ∑ x : Fin n → Bool, orderMass j n (extendWord x) = 1 := by
  induction n with
  | zero => simp [orderMass, occ, lap]
  | succ n ih =>
    rw [sum_words_snoc_add, ← ih]
    exact Finset.sum_congr rfl fun x _ => by
      rw [extendWord_snoc, extendWord_snoc, orderMass_update_add]

lemma summable_code (n : ℕ) (y : ℕ → Bool) :
    Summable fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * orderMass j n y := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (orderMass_pos j n y).le)
    (fun j => mul_le_of_le_one_right (by positivity) (orderMass_le_one j n y)) ?_
  exact (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- The code mass is at least the weighted mass of each order. -/
lemma le_codeMass {n : ℕ} (x : Fin n → Bool) (j : ℕ) :
    (1 / 2) ^ (j + 1) * orderMass j n (extendWord x) ≤ codeMass x :=
  (summable_code n _).le_tsum j fun i _ => mul_nonneg (by positivity) (orderMass_pos i n _).le

lemma codeMass_pos {n : ℕ} (x : Fin n → Bool) : 0 < codeMass x :=
  (mul_pos (by positivity) (orderMass_pos 0 n _)).trans_le (le_codeMass x 0)

lemma sum_codeMass (n : ℕ) : ∑ x : Fin n → Bool, codeMass x = 1 := by
  unfold codeMass
  rw [← Summable.tsum_finsetSum fun x _ => summable_code n _]
  simp_rw [← Finset.mul_sum, sum_orderMass, mul_one, pow_succ, tsum_mul_right]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-! ### Length of the code -/

/-- The binomial coefficient is at most the reciprocal of the largest Bernoulli mass. -/
lemma log_choose_le (a b : ℕ) :
    Real.log ((a + b).choose a) ≤
      Real.negMulLog a + Real.negMulLog b - Real.negMulLog ((a : ℝ) + b) := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc : (0 : ℝ) < (a + b).choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have h1 : (a : ℝ) ^ a * (b : ℝ) ^ b * (a + b).choose a ≤ ((a : ℝ) + b) ^ (a + b) := by
    rw [add_pow]
    have := Finset.single_le_sum (f := fun m => (a : ℝ) ^ m * (b : ℝ) ^ (a + b - m) *
      ((a + b).choose m : ℝ)) (s := Finset.range (a + b + 1)) (fun i _ => by positivity)
      (Finset.mem_range.2 (show a < a + b + 1 by omega))
    simpa using this
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) hc.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at h2
  simp only [Real.negMulLog]
  push_cast at h2
  linarith

lemma neg_log_lap_le {a b n : ℕ} (h : a + b ≤ n) :
    -Real.log (lap a b) ≤ Real.log ((n : ℝ) + 1) +
      (Real.negMulLog a + Real.negMulLog b - Real.negMulLog ((a : ℝ) + b)) := by
  have hc : (0 : ℝ) < (a + b).choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have h1 : Real.log ((a : ℝ) + b + 1) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by
      have : ((a + b : ℕ) : ℝ) ≤ n := by exact_mod_cast h
      push_cast at this; linarith)
  rw [lap, one_div, Real.log_inv, neg_neg, Real.log_mul (by positivity) hc.ne']
  linarith [log_choose_le a b]

lemma occ_le (k m : ℕ) (y : ℕ → Bool) (v : Fin k → Bool) : occ k m y v ≤ m := by
  simpa [occ] using Finset.card_filter_le (Finset.range m) fun i => firstMoves k (shift^[i] y) = v

lemma occ_snoc_add (j m : ℕ) (y : ℕ → Bool) (w : Fin j → Bool) :
    occ (j + 1) m y (Fin.snoc w true) + occ (j + 1) m y (Fin.snoc w false) = occ j m y w := by
  induction m with
  | zero => simp [occ]
  | succ m ih =>
    rw [occ_succ, occ_succ, occ_succ, ← ih]
    have h : firstMoves (j + 1) (shift^[m] y) =
        Fin.snoc (firstMoves j (shift^[m] y)) (shift^[m] y j) := by
      funext t
      refine Fin.lastCases ?_ (fun t => ?_) t <;> simp [firstMoves]
    rw [h]
    simp only [Fin.snoc_inj]
    cases shift^[m] y j <;> by_cases hw : firstMoves j (shift^[m] y) = w <;> simp [hw] <;> omega

/-- **Length of the code.** With `N_{w,b}` the number of occurrences of `w` followed by `b` among the
first `n` moves, the negative logarithm of the code mass is at most
`(2j + 1) log 2 + 2^j log(n + 1) + ∑_w N_w h(N_{w,1}/N_w)`, where `N_w h(N_{w,1}/N_w)` is written as
`η(N_{w,1}) + η(N_{w,0}) - η(N_w)` with `η(t) = -t log t`. -/
lemma neg_log_codeMass_le (j : ℕ) {n : ℕ} (x : Fin n → Bool) (y : ℕ → Bool)
    (hy : ∀ t, t < n → extendWord x t = y t) :
    -Real.log (codeMass x) ≤ (2 * j + 1) * Real.log 2 + 2 ^ j * Real.log ((n : ℝ) + 1) +
      ∑ w : Fin j → Bool, (Real.negMulLog (occ (j + 1) (n - j) y (Fin.snoc w true)) +
        Real.negMulLog (occ (j + 1) (n - j) y (Fin.snoc w false)) -
        Real.negMulLog (occ j (n - j) y w)) := by
  have h0 := le_codeMass x j
  rw [orderMass_congr hy] at h0
  have hpos : 0 < (1 / 2 : ℝ) ^ (j + 1) * orderMass j n y :=
    mul_pos (by positivity) (orderMass_pos j n y)
  have h1 := Real.log_le_log hpos h0
  have hprod : (0 : ℝ) < ∏ w : Fin j → Bool, lap (occ (j + 1) (n - j) y (Fin.snoc w true))
      (occ (j + 1) (n - j) y (Fin.snoc w false)) := Finset.prod_pos fun _ _ => lap_pos _ _
  have hhalf : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [Real.log_mul (by positivity) (orderMass_pos j n y).ne', orderMass,
    Real.log_mul (by positivity) hprod.ne', Real.log_pow, Real.log_pow, hhalf,
    Real.log_prod fun _ _ => (lap_pos _ _).ne'] at h1
  have h2 : ∑ w : Fin j → Bool, -Real.log (lap (occ (j + 1) (n - j) y (Fin.snoc w true))
      (occ (j + 1) (n - j) y (Fin.snoc w false))) ≤ ∑ w : Fin j → Bool, (Real.log ((n : ℝ) + 1) +
      (Real.negMulLog (occ (j + 1) (n - j) y (Fin.snoc w true)) +
        Real.negMulLog (occ (j + 1) (n - j) y (Fin.snoc w false)) -
        Real.negMulLog (occ j (n - j) y w))) := by
    refine Finset.sum_le_sum fun w _ => ?_
    have h3 := occ_snoc_add j (n - j) y w
    have h4 := occ_le j (n - j) y w
    have h5 := neg_log_lap_le (n := n) (a := occ (j + 1) (n - j) y (Fin.snoc w true))
      (b := occ (j + 1) (n - j) y (Fin.snoc w false)) (by omega)
    rw [← h3]
    push_cast
    exact h5
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul] at h2
  have h6 : ((min j n : ℕ) : ℝ) * Real.log 2 ≤ j * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left j n) (Real.log_nonneg (by norm_num))
  push_cast at h1 h2 h6 ⊢
  linarith


end

end OnePriceHistoryVersusEveryRisk
