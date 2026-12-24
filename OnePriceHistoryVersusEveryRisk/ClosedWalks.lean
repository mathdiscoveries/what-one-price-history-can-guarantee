/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Balanced weights as combinations of closed walks

A finite directed graph has edges `E` with source `s` and target `t`. A nonnegative balanced weight
whose positive edges are strongly connected is a nonnegative combination of the edge counts of
closed walks along positive edges that all start at one chosen vertex.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open scoped NNReal

noncomputable section

variable {V E : Type*} (s t : E → V)

/-- `IsWalk s t G u l v`: the list `l` of edges satisfying `G` leads from `u` to `v`. -/
def IsWalk (G : E → Prop) : V → List E → V → Prop
  | u, [], v => u = v
  | u, e :: l, v => G e ∧ s e = u ∧ IsWalk G (t e) l v

variable {s t} {G : E → Prop}

lemma IsWalk.append {u v w : V} {l l' : List E} (h : IsWalk s t G u l v)
    (h' : IsWalk s t G v l' w) : IsWalk s t G u (l ++ l') w := by
  induction l generalizing u with
  | nil => obtain rfl : u = v := h; exact h'
  | cons e l ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

lemma IsWalk.mono {G' : E → Prop} (hG : ∀ e, G e → G' e) {u v : V} {l : List E}
    (h : IsWalk s t G u l v) : IsWalk s t G' u l v := by
  induction l generalizing u with
  | nil => exact h
  | cons e l ih => exact ⟨hG _ h.1, h.2.1, ih h.2.2⟩

/-- The closed walk `l` repeated `k` times. -/
def turns (l : List E) (k : ℕ) : List E := (List.replicate k l).flatten

lemma turns_succ (l : List E) (k : ℕ) : turns l (k + 1) = l ++ turns l k := by
  simp [turns, List.replicate_succ]

lemma IsWalk.turns {u : V} {l : List E} (h : IsWalk s t G u l u) (k : ℕ) :
    IsWalk s t G u (turns l k) u := by
  induction k with
  | zero => simp [OnePriceHistoryVersusEveryRisk.turns, IsWalk]
  | succ k ih => rw [turns_succ]; exact h.append ih

lemma length_turns (l : List E) (k : ℕ) : (turns l k).length = k * l.length := by
  simp [turns]

variable [DecidableEq E]

/-- The number of times that a list passes each edge, as a real function. -/
def edgeCount (l : List E) : E → ℝ := fun e => (l.count e : ℝ)

lemma edgeCount_append (l l' : List E) : edgeCount (l ++ l') = edgeCount l + edgeCount l' := by
  funext e; simp [edgeCount]

lemma edgeCount_cons (e : E) (l : List E) :
    edgeCount (e :: l) = Pi.single e 1 + edgeCount l := by
  funext e'
  simp only [edgeCount, List.count_cons, Pi.add_apply, Pi.single_apply, beq_iff_eq]
  by_cases h : e = e'
  · subst h; simp [add_comm]
  · simp [h, Ne.symm h]

lemma edgeCount_turns (l : List E) (k : ℕ) : edgeCount (turns l k) = (k : ℝ) • edgeCount l := by
  induction k with
  | zero => funext e; simp [turns, edgeCount]
  | succ k ih => rw [turns_succ, edgeCount_append, ih]; push_cast; module

lemma edgeCount_nonneg (l : List E) (e : E) : 0 ≤ edgeCount l e := by unfold edgeCount; positivity

lemma IsWalk.pos_of_count {u v : V} {l : List E} (h : IsWalk s t G u l v) {e : E} (he : e ∈ l) :
    G e := by
  induction l generalizing u with
  | nil => simp at he
  | cons a l ih =>
    rcases List.mem_cons.1 he with rfl | he
    · exact h.1
    · exact ih h.2.2 he

variable [Fintype E] [DecidableEq V]

lemma sum_edgeCount (l : List E) : ∑ e, edgeCount l e = l.length := by
  induction l with
  | nil => simp [edgeCount]
  | cons a l ih =>
    simp only [edgeCount_cons, Pi.add_apply, Finset.sum_add_distrib, ih, Finset.sum_pi_single',
      Finset.mem_univ, ite_true, List.length_cons]
    push_cast; ring

omit [Fintype E] [DecidableEq V] in
/-- A nonempty walk written as a function of the step. -/
lemma IsWalk.exists_steps {u v : V} {ℓ : ℕ} {l : List E} (h : IsWalk s t G u l v)
    (hl : l.length = ℓ + 1) : ∃ F : Fin (ℓ + 1) → E, s (F 0) = u ∧ t (F (Fin.last ℓ)) = v ∧
      (∀ i : Fin ℓ, t (F i.castSucc) = s (F i.succ)) ∧
      ∀ x, (∑ r, if F r = x then (1 : ℝ) else 0) = edgeCount l x := by
  induction ℓ generalizing u l with
  | zero =>
    obtain ⟨e, rfl⟩ := List.length_eq_one_iff.1 hl
    refine ⟨fun _ => e, h.2.1, h.2.2, fun i => i.elim0, fun x => ?_⟩
    simp [edgeCount, List.count_singleton]
  | succ ℓ ih =>
    match l, h, hl with
    | e :: l', h, hl =>
      obtain ⟨F, h1, h2, h3, h4⟩ := ih h.2.2 (by simpa using hl)
      refine ⟨Fin.cons e F, h.2.1, ?_, fun i => ?_, fun x => ?_⟩
      · rw [← Fin.succ_last, Fin.cons_succ]; exact h2
      · refine Fin.cases ?_ (fun j => ?_) i
        · simpa using h1.symm
        · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]; exact h3 j
      · rw [Fin.sum_univ_succ, edgeCount_cons, Pi.add_apply, ← h4 x]
        simp [Pi.single_apply, eq_comm]

/-- Outgoing minus incoming count along a walk. -/
lemma IsWalk.sum_out_sub_in {u v : V} {l : List E} (h : IsWalk s t G u l v) (x : V) :
    (∑ e, if s e = x then edgeCount l e else 0) - (∑ e, if t e = x then edgeCount l e else 0) =
      (if u = x then 1 else 0) - if v = x then 1 else 0 := by
  induction l generalizing u with
  | nil => obtain rfl : u = v := h; simp [edgeCount]
  | cons a l ih =>
    have key : ∀ f : E → V, (∑ e, if f e = x then edgeCount (a :: l) e else 0) =
        (if f a = x then 1 else 0) + ∑ e, if f e = x then edgeCount l e else 0 := by
      intro f
      have : ∀ e, (if f e = x then edgeCount (a :: l) e else 0) =
          (if e = a then (if f a = x then (1 : ℝ) else 0) else 0) +
            if f e = x then edgeCount l e else 0 := by
        intro e
        rw [edgeCount_cons, Pi.add_apply, Pi.single_apply]
        by_cases h1 : e = a
        · subst h1; by_cases h2 : f e = x <;> simp [h2]
        · simp [h1]
      simp_rw [this]
      rw [Finset.sum_add_distrib]
      simp
    have h3 := ih h.2.2
    rw [key s, key t, h.2.1]
    linarith

/-- A weight is balanced if outgoing and incoming weights agree at every vertex. -/
def Balanced (s t : E → V) (f : E → ℝ) : Prop :=
  ∀ x : V, (∑ e, if s e = x then f e else 0) = ∑ e, if t e = x then f e else 0

lemma IsWalk.balanced {u : V} {l : List E} (h : IsWalk s t G u l u) :
    Balanced s t (edgeCount l) := fun x => by
  have := h.sum_out_sub_in x
  linarith

/-- A nonzero nonnegative balanced weight has a closed walk along its positive edges. -/
lemma exists_closed_walk {f : E → ℝ} (h0 : ∀ e, 0 ≤ f e) (hb : Balanced s t f)
    (hne : ∃ e, 0 < f e) : ∃ u l, l ≠ [] ∧ IsWalk s t (fun e => 0 < f e) u l u := by
  have hnext : ∀ e : {e // 0 < f e}, ∃ e' : {e // 0 < f e}, s e'.1 = t e.1 := by
    intro e
    have h1 : 0 < ∑ a, if t a = t e.1 then f a else 0 :=
      Finset.sum_pos' (fun a _ => by split_ifs <;> simp [h0]) ⟨e.1, Finset.mem_univ _, by simp [e.2]⟩
    rw [← hb] at h1
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1.ne'
    have h2 : s a = t e.1 := by by_contra h; simp [h] at ha
    exact ⟨⟨a, lt_of_le_of_ne (h0 a) fun h => ha (by simp [h2, ← h])⟩, h2⟩
  choose next hs using hnext
  have hw : ∀ (k : ℕ) (e : {e // 0 < f e}),
      IsWalk s t (fun e => 0 < f e) (s e.1) ((List.iterate next e k).map Subtype.val)
        (s (next^[k] e).1) := by
    intro k
    induction k with
    | zero => intro e; simp [IsWalk]
    | succ k ih =>
      intro e
      refine ⟨e.2, rfl, ?_⟩
      have := ih (next e)
      rw [hs e] at this
      exact this
  obtain ⟨e0, he0⟩ := hne
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite fun i => next^[i] ⟨e0, he0⟩
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm h.symm (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  refine ⟨s (next^[i] ⟨e0, he0⟩).1, (List.iterate next (next^[i] ⟨e0, he0⟩) (k + 1)).map Subtype.val,
    by simp [List.iterate], ?_⟩
  have h2 := hw (k + 1) (next^[i] ⟨e0, he0⟩)
  rw [← Function.iterate_add_apply, show k + 1 + i = i + k + 1 by ring] at h2
  have h' : next^[i] ⟨e0, he0⟩ = next^[i + k + 1] ⟨e0, he0⟩ := h
  rwa [← h'] at h2

/-- **Decomposition into closed walks.** A nonnegative balanced weight whose positive edges satisfy
`G` lies in every cone that contains the edge counts of the nonempty closed walks in `G`. -/
lemma mem_of_balanced (M : Submodule ℝ≥0 (E → ℝ))
    (hM : ∀ u l, l ≠ [] → IsWalk s t G u l u → edgeCount l ∈ M) (f : E → ℝ) (h0 : ∀ e, 0 ≤ f e)
    (hb : Balanced s t f) (hG : ∀ e, 0 < f e → G e) : f ∈ M := by
  classical
  induction hc : (Finset.univ.filter fun e => 0 < f e).card using Nat.strong_induction_on
    generalizing f with
  | _ N ih =>
  by_cases hne : ∃ e, 0 < f e
  swap
  · have : f = 0 := by
      funext e
      exact le_antisymm (not_lt.1 fun h => hne ⟨e, h⟩) (h0 e)
    rw [this]; exact M.zero_mem
  obtain ⟨u, l, hl, hw⟩ := exists_closed_walk h0 hb hne
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image l.toFinset (fun e => f e / edgeCount l e)
    (by simpa using hl)
  have hcp : ∀ e ∈ l, 0 < edgeCount l e := fun e he => by
    unfold edgeCount; exact_mod_cast List.count_pos_iff.2 he
  have hal : a ∈ l := by simpa using ha
  have hfa : 0 < f a := hw.pos_of_count hal
  set c : ℝ := f a / edgeCount l a with hcdef
  have hcpos : 0 < c := div_pos hfa (hcp a hal)
  let f' : E → ℝ := fun e => f e - c * edgeCount l e
  have hz : ∀ e, e ∉ l → edgeCount l e = 0 := fun e he => by
    simp [edgeCount, List.count_eq_zero.2 he]
  have h0' : ∀ e, 0 ≤ f' e := by
    intro e
    by_cases he : e ∈ l
    · have := hmin e (by simpa using he)
      have h2 : c * edgeCount l e ≤ f e := (le_div_iff₀ (hcp e he)).1 this
      simp only [f']; linarith
    · simp [f', hz e he, h0 e]
  have hle : ∀ e, f' e ≤ f e := fun e => by
    have := mul_nonneg hcpos.le (edgeCount_nonneg l e)
    simp only [f']; linarith
  have hb' : Balanced s t f' := by
    intro x
    have e1 : ∀ g : E → V, (∑ e, if g e = x then f' e else 0) =
        (∑ e, if g e = x then f e else 0) - c * ∑ e, if g e = x then edgeCount l e else 0 := by
      intro g
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> simp [f']
    rw [e1, e1, hb x, hw.balanced x]
  have hlt : (Finset.univ.filter fun e => 0 < f' e).card < N := by
    rw [← hc]
    refine Finset.card_lt_card ⟨fun e he => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact lt_of_lt_of_le he (hle e)
    · have := hsub (show a ∈ _ by simp [hfa])
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f', hcdef] at this
      rw [div_mul_cancel₀ _ (hcp a hal).ne'] at this
      simp at this
  have h1 := ih _ hlt f' h0' hb' (fun e he => hG e (lt_of_lt_of_le he (hle e))) rfl
  have h2 := M.smul_mem ⟨c, hcpos.le⟩ (hM u l hl (hw.mono hG))
  have h3 := M.add_mem h1 h2
  convert h3 using 1
  funext e
  change f e = f e - c * edgeCount l e + c * edgeCount l e
  ring

/-- The cone generated by the edge counts of the nonempty closed walks in `G` from `v₀` to `v₀`. -/
def closedCone (s t : E → V) (G : E → Prop) (v₀ : V) : Submodule ℝ≥0 (E → ℝ) :=
  Submodule.span ℝ≥0 {f | ∃ l, l ≠ [] ∧ IsWalk s t G v₀ l v₀ ∧ f = edgeCount l}

/-- **Closed walks through one vertex.** A nonnegative balanced weight is a nonnegative combination of
edge counts of closed walks from `v₀` along positive edges, if from `v₀` one can walk along positive
edges to the source of every positive edge, and back from its target. -/
theorem mem_closedCone {f : E → ℝ} (h0 : ∀ e, 0 ≤ f e) (hb : Balanced s t f) (v₀ : V)
    (hto : ∀ e, 0 < f e → ∃ l, IsWalk s t (fun e => 0 < f e) v₀ l (s e))
    (hfrom : ∀ e, 0 < f e → ∃ l, IsWalk s t (fun e => 0 < f e) (t e) l v₀) :
    f ∈ closedCone s t (fun e => 0 < f e) v₀ := by
  classical
  set G : E → Prop := fun e => 0 < f e with hG
  set C := closedCone s t G v₀ with hC
  have hD : ∀ e, ∃ p r : List E, G e → IsWalk s t G v₀ p (s e) ∧ IsWalk s t G (t e) r v₀ := by
    intro e
    by_cases he : G e
    · obtain ⟨p, hp⟩ := hto e he
      obtain ⟨r, hr⟩ := hfrom e he
      exact ⟨p, r, fun _ => ⟨hp, hr⟩⟩
    · exact ⟨[], [], fun h => absurd h he⟩
  choose p r hpr using hD
  let D : E → List E := fun e => p e ++ e :: r e
  have hmem : ∀ l, l ≠ [] → IsWalk s t G v₀ l v₀ → edgeCount l ∈ C := fun l hl hw =>
    Submodule.subset_span ⟨l, hl, hw, rfl⟩
  have hDw : ∀ e, G e → IsWalk s t G v₀ (D e) v₀ := fun e he =>
    (hpr e he).1.append ⟨he, rfl, (hpr e he).2⟩
  have hDmem : ∀ e, G e → edgeCount (D e) ∈ C := fun e he => hmem _ (by simp [D]) (hDw e he)
  let g : E → ℝ := ∑ e ∈ Finset.univ.filter G, edgeCount (D e)
  have hg : g ∈ C := C.sum_mem fun e he => hDmem e (by simpa using he)
  have hsm : ∀ (c : ℝ), 0 ≤ c → ∀ h ∈ C, c • h ∈ C := fun c hc h hh => by
    exact C.smul_mem ⟨c, hc⟩ hh
  -- weights that enter the cone after adding any positive multiple of `g`
  let M : Submodule ℝ≥0 (E → ℝ) :=
    { carrier := {h | ∀ ε : ℝ, 0 < ε → ε • g + h ∈ C}
      zero_mem' := fun ε hε => by simpa using hsm ε hε.le g hg
      add_mem' := fun {a b} ha hb ε hε => by
        have := C.add_mem (ha (ε / 2) (by positivity)) (hb (ε / 2) (by positivity))
        convert this using 1
        module
      smul_mem' := fun c h hh ε hε => by
        rcases eq_or_lt_of_le c.2 with hc | hc
        · have : c = 0 := Subtype.ext hc.symm
          subst this
          simpa using hsm ε hε.le g hg
        · replace hc : (0 : ℝ) < (c : ℝ) := hc
          have := hsm c hc.le _ (hh (ε / c) (div_pos hε hc))
          convert this using 1
          rw [NNReal.smul_def, smul_add, smul_smul, mul_div_cancel₀ ε hc.ne'] }
  have hMw : ∀ u l, l ≠ [] → IsWalk s t G u l u → edgeCount l ∈ M := by
    rintro u (_ | ⟨e, l⟩) hl hw ε hε
    · exact absurd rfl hl
    have he : G e := hw.1
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
    have hk1 : 0 ≤ ε - 1 / k := by
      rw [sub_nonneg, div_le_iff₀ hk0]
      rw [div_lt_iff₀ hε] at hk
      linarith
    have hu : s e = u := hw.2.1
    have hw2 : IsWalk s t G v₀ (p e ++ (turns (e :: l) k ++ e :: r e)) v₀ :=
      (hpr e he).1.append ((hu ▸ hw.turns k).append ⟨he, rfl, (hpr e he).2⟩)
    have hcount : edgeCount (p e ++ (turns (e :: l) k ++ e :: r e)) =
        edgeCount (D e) + (k : ℝ) • edgeCount (e :: l) := by
      simp only [D, edgeCount_append, edgeCount_turns]; module
    have h1 := hsm (1 / k) (by positivity) _ (hmem _ (by simp) hw2)
    rw [hcount] at h1
    have h2 := hsm _ hk1 _ (hDmem e he)
    have h3 : ε • ∑ e' ∈ (Finset.univ.filter G).erase e, edgeCount (D e') ∈ C :=
      hsm ε hε.le _ (C.sum_mem fun e' he' => hDmem e' (by simpa using Finset.mem_of_mem_erase he'))
    have h4 := C.add_mem (C.add_mem h1 h2) h3
    convert h4 using 1
    have h5 : g = edgeCount (D e) + ∑ e' ∈ (Finset.univ.filter G).erase e, edgeCount (D e') :=
      (Finset.add_sum_erase _ _ (by simpa using he)).symm
    rw [h5]
    have h6 : (1 / (k : ℝ)) • (k : ℝ) • edgeCount (e :: l) = edgeCount (e :: l) := by
      rw [smul_smul, one_div_mul_cancel hk0.ne', one_smul]
    rw [smul_add (1 / (k : ℝ)), h6]
    module
  -- subtract a small multiple of `g`
  obtain ⟨ε, hε, hsmall⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ e, 0 < f e → ε * g e ≤ f e := by
    have h1 : ∀ e ∈ (Finset.univ : Finset E), ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        0 < f e → ε * g e ≤ f e := by
      intro e _
      by_cases he : 0 < f e
      · have : Filter.Tendsto (fun ε : ℝ => ε * g e) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * g e)) :=
          ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
        rw [zero_mul] at this
        filter_upwards [this.eventually (gt_mem_nhds he)] with ε h _ using h.le
      · exact Filter.Eventually.of_forall fun ε h => absurd h he
    obtain ⟨ε, h2, h3⟩ := (((Filter.eventually_all_finset _).2 h1).and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, fun e => h2 e (Finset.mem_univ e)⟩
  have hgz : ∀ e, ¬ 0 < f e → g e = 0 := by
    intro e he
    simp only [g, Finset.sum_apply]
    refine Finset.sum_eq_zero fun e' he' => ?_
    have : e ∉ D e' := fun h => he ((hDw e' (by simpa using he')).pos_of_count h)
    simp [edgeCount, List.count_eq_zero.2 this]
  have hgb : Balanced s t g := by
    intro x
    have e1 : ∀ h : E → V, (∑ e, if h e = x then g e else 0) =
        ∑ e' ∈ Finset.univ.filter G, ∑ e, if h e = x then edgeCount (D e') e else 0 := by
      intro h
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> simp [g, Finset.sum_apply]
    rw [e1, e1]
    exact Finset.sum_congr rfl fun e' he' => (hDw e' (by simpa using he')).balanced x
  have hrest : (fun e => f e - ε * g e) ∈ M := by
    refine mem_of_balanced M hMw _ (fun e => ?_) (fun x => ?_) (fun e he => ?_)
    · by_cases he : 0 < f e
      · linarith [hsmall e he]
      · simp [hgz e he, h0 e]
    · have e1 : ∀ h : E → V, (∑ e, if h e = x then f e - ε * g e else 0) =
          (∑ e, if h e = x then f e else 0) - ε * ∑ e, if h e = x then g e else 0 := by
        intro h
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      rw [e1, e1, hb x, hgb x]
    · by_contra hn
      have h2 : f e = 0 := le_antisymm (not_lt.1 hn) (h0 e)
      simp only [hgz e hn, h2] at he
      simp at he
  have := hrest ε hε
  convert this using 1
  funext e
  simp

end

end OnePriceHistoryVersusEveryRisk
