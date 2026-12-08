import TuzaBound.Decomposition

open Finset

namespace TuzaBound

namespace TwoStageDecomp

section OppEdgeHelpers

variable {V : Type*} [DecidableEq V]

/-- Helper: given two distinct triangles `s, t` sharing an edge `e = s(u, v)`, construct
their opposite edge `s(x, y)` (where `s = {u, v, x}` and `t = {u, v, y}`).
Returned as a singleton `{s(x, y)}` (or `∅` if degenerate). -/
noncomputable def oppEdgePair (s t : Finset V) (e : Sym2 V) : Finset (Sym2 V) := by
  classical
  exact if h : s.card = 3 ∧ t.card = 3 ∧ e ∈ triEdges s ∧ e ∈ triEdges t ∧ s ≠ t then
    let x := Classical.choose (show ∃ x ∈ s, x ∉ e by
      induction e using Sym2.ind with
      | _ u v =>
        rcases exists_third_vertex h.1 h.2.2.1 with ⟨x, hxu, hxv, hs⟩
        exact ⟨x, by rw [hs]; simp, by simp [hxu, hxv]⟩)
    let y := Classical.choose (show ∃ y ∈ t, y ∉ e by
      induction e using Sym2.ind with
      | _ u v =>
        rcases exists_third_vertex h.2.1 h.2.2.2.1 with ⟨y, hyu, hyv, ht⟩
        exact ⟨y, by rw [ht]; simp, by simp [hyu, hyv]⟩)
    {s(x, y)}
  else ∅

lemma oppEdgePair_card_le_one (s t : Finset V) (e : Sym2 V) :
    (oppEdgePair s t e).card ≤ 1 := by
  unfold oppEdgePair
  classical
  split_ifs <;> simp

/-- Key geometric property of `oppEdgePair`: if a triangle `w` avoids `e` and contains
both an edge of `triEdges s` and an edge of `triEdges t`, then `w` hits `oppEdgePair s t e`. -/
lemma hits_oppEdgePair_of_hits_both {s t w : Finset V} {e : Sym2 V}
    (hs : s.card = 3) (ht : t.card = 3) (hw : w.card = 3)
    (hes : e ∈ triEdges s) (het : e ∈ triEdges t) (hst : s ≠ t)
    (he_not_w : e ∉ triEdges w)
    (hws : ¬ Disjoint (triEdges w) (triEdges s))
    (hwt : ¬ Disjoint (triEdges w) (triEdges t)) :
    ¬ Disjoint (triEdges w) (oppEdgePair s t e) := by
  unfold oppEdgePair
  classical
  have hcond : s.card = 3 ∧ t.card = 3 ∧ e ∈ triEdges s ∧ e ∈ triEdges t ∧ s ≠ t :=
    ⟨hs, ht, hes, het, hst⟩
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := (pair_mem_triEdges.mp hes).2.2
    rcases exists_third_vertex hs hes with ⟨x₀, hx₀u, hx₀v, hs_eq⟩
    rcases exists_third_vertex ht het with ⟨y₀, hy₀u, hy₀v, ht_eq⟩
    have hx_prop := Classical.choose_spec (show ∃ x ∈ s, x ∉ s(u, v) by
      exact ⟨x₀, by rw [hs_eq]; simp, by simp [hx₀u, hx₀v]⟩)
    have hy_prop := Classical.choose_spec (show ∃ y ∈ t, y ∉ s(u, v) by
      exact ⟨y₀, by rw [ht_eq]; simp, by simp [hy₀u, hy₀v]⟩)
    set x := Classical.choose (show ∃ x ∈ s, x ∉ s(u, v) by
      exact ⟨x₀, by rw [hs_eq]; simp, by simp [hx₀u, hx₀v]⟩)
    set y := Classical.choose (show ∃ y ∈ t, y ∉ s(u, v) by
      exact ⟨y₀, by rw [ht_eq]; simp, by simp [hy₀u, hy₀v]⟩)
    have hx_eq : x = x₀ := by
      have hm := hx_prop.1; rw [hs_eq] at hm
      simp only [mem_insert, mem_singleton] at hm
      have hnot := hx_prop.2; simp only [Sym2.mem_iff, not_or] at hnot
      rcases hm with h | h | h
      · exact absurd h hnot.1
      · exact absurd h hnot.2
      · exact h
    have hy_eq : y = y₀ := by
      have hm := hy_prop.1; rw [ht_eq] at hm
      simp only [mem_insert, mem_singleton] at hm
      have hnot := hy_prop.2; simp only [Sym2.mem_iff, not_or] at hnot
      rcases hm with h | h | h
      · exact absurd h hnot.1
      · exact absurd h hnot.2
      · exact h
    have hxy : x ≠ y := by
      intro hxy'; apply hst; rw [hs_eq, ht_eq, ← hx_eq, ← hy_eq, hxy']
    rw [Finset.not_disjoint_iff] at hws hwt ⊢
    rcases hws with ⟨e₁, he₁w, he₁s⟩
    rcases hwt with ⟨e₂, he₂w, he₂t⟩
    have he₁_form : e₁ = s(u, x) ∨ e₁ = s(v, x) := by
      rw [hs_eq, ← hx_eq, triEdges_triple huv (by rw [hx_eq]; exact hx₀u.symm)
        (by rw [hx_eq]; exact hx₀v.symm)] at he₁s
      simp only [mem_insert, mem_singleton] at he₁s
      rcases he₁s with rfl | rfl | rfl
      · exact absurd he₁w he_not_w
      · exact Or.inl rfl
      · exact Or.inr rfl
    have he₂_form : e₂ = s(u, y) ∨ e₂ = s(v, y) := by
      rw [ht_eq, ← hy_eq, triEdges_triple huv (by rw [hy_eq]; exact hy₀u.symm)
        (by rw [hy_eq]; exact hy₀v.symm)] at he₂t
      simp only [mem_insert, mem_singleton] at he₂t
      rcases he₂t with rfl | rfl | rfl
      · exact absurd he₂w he_not_w
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hmem := opp_edge_mem_of_hits_both (t₁ := s) (t₂ := t)
      (by rw [hs_eq, hx_eq]) (by rw [ht_eq, hy_eq]) hw huv
      (by rw [hx_eq]; exact hx₀u.symm) (by rw [hx_eq]; exact hx₀v.symm)
      (by rw [hy_eq]; exact hy₀u.symm) (by rw [hy_eq]; exact hy₀v.symm)
      hxy ⟨e₁, he₁w, he₁_form⟩ ⟨e₂, he₂w, he₂_form⟩ he_not_w
    exact ⟨s(x, y), hmem, mem_singleton_self _⟩

/-- **Three-page book lemma**: if three pairwise distinct triangles `s, t, t'` share an edge `e`,
and a triangle `w` avoids `e`, hits `triEdges s`, and hits `triEdges t`, then `w` is completely
edge-disjoint from `t'` (and every edge of `w` is in `triEdges s ∪ triEdges t ∪ oppEdgePair s t e`). -/
lemma disjoint_third_page_of_hits_two {s t t' w : Finset V} {e : Sym2 V}
    (hs : s.card = 3) (ht : t.card = 3) (ht' : t'.card = 3) (hw : w.card = 3)
    (hes : e ∈ triEdges s) (het : e ∈ triEdges t) (het' : e ∈ triEdges t')
    (hst : s ≠ t) (hst' : s ≠ t') (htt' : t ≠ t')
    (he_not_w : e ∉ triEdges w)
    (hws : ¬ Disjoint (triEdges w) (triEdges s))
    (hwt : ¬ Disjoint (triEdges w) (triEdges t)) :
    Disjoint (triEdges w) (triEdges t') := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := (pair_mem_triEdges.mp hes).2.2
    rcases exists_third_vertex hs hes with ⟨x, hxu, hxv, rfl⟩
    rcases exists_third_vertex ht het with ⟨y, hyu, hyv, rfl⟩
    rcases exists_third_vertex ht' het' with ⟨z, hzu, hzv, rfl⟩
    have hxy : x ≠ y := fun h => hst (by rw [h])
    have hxz : x ≠ z := fun h => hst' (by rw [h])
    have hyz : y ≠ z := fun h => htt' (by rw [h])
    -- First show `w = {u, x, y}` or `w = {v, x, y}`
    rw [Finset.not_disjoint_iff] at hws hwt
    rcases hws with ⟨e₁, he₁w, he₁s⟩
    rcases hwt with ⟨e₂, he₂w, he₂t⟩
    rw [triEdges_triple huv hxu.symm hxv.symm] at he₁s
    rw [triEdges_triple huv hyu.symm hyv.symm] at he₂t
    simp only [mem_insert, mem_singleton] at he₁s he₂t
    have he₁_form : e₁ = s(u, x) ∨ e₁ = s(v, x) := by
      rcases he₁s with rfl | rfl | rfl
      · exact absurd he₁w he_not_w
      · exact Or.inl rfl
      · exact Or.inr rfl
    have he₂_form : e₂ = s(u, y) ∨ e₂ = s(v, y) := by
      rcases he₂t with rfl | rfl | rfl
      · exact absurd he₂w he_not_w
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hw_eq : w = {u, x, y} ∨ w = {v, x, y} := by
      rcases he₁_form with rfl | rfl <;> rcases he₂_form with rfl | rfl
      · left
        have hu : u ∈ w := (pair_mem_triEdges.mp he₁w).1
        have hx : x ∈ w := (pair_mem_triEdges.mp he₁w).2.1
        have hy : y ∈ w := (pair_mem_triEdges.mp he₂w).2.1
        have hsub : ({u, x, y} : Finset V) ⊆ w := by
          intro a ha; simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl | rfl <;> assumption
        have hc : ({u, x, y} : Finset V).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [hxy]
          · simp [hxu.symm, hyu.symm]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      · exfalso
        have hu : u ∈ w := (pair_mem_triEdges.mp he₁w).1
        have hx : x ∈ w := (pair_mem_triEdges.mp he₁w).2.1
        have hv : v ∈ w := (pair_mem_triEdges.mp he₂w).1
        have hy : y ∈ w := (pair_mem_triEdges.mp he₂w).2.1
        have hsub : ({u, v, x, y} : Finset V) ⊆ w := by
          intro a ha; simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl <;> assumption
        have hc4 : ({u, v, x, y} : Finset V).card = 4 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [hxy]
          · simp [hxv.symm, hyv.symm]
          · simp [huv, hxu.symm, hyu.symm]
        have := card_le_card hsub; omega
      · exfalso
        have hv : v ∈ w := (pair_mem_triEdges.mp he₁w).1
        have hx : x ∈ w := (pair_mem_triEdges.mp he₁w).2.1
        have hu : u ∈ w := (pair_mem_triEdges.mp he₂w).1
        have hy : y ∈ w := (pair_mem_triEdges.mp he₂w).2.1
        have hsub : ({u, v, x, y} : Finset V) ⊆ w := by
          intro a ha; simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl <;> assumption
        have hc4 : ({u, v, x, y} : Finset V).card = 4 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [hxy]
          · simp [hxv.symm, hyv.symm]
          · simp [huv, hxu.symm, hyu.symm]
        have := card_le_card hsub; omega
      · right
        have hv : v ∈ w := (pair_mem_triEdges.mp he₁w).1
        have hx : x ∈ w := (pair_mem_triEdges.mp he₁w).2.1
        have hy : y ∈ w := (pair_mem_triEdges.mp he₂w).2.1
        have hsub : ({v, x, y} : Finset V) ⊆ w := by
          intro a ha; simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl | rfl <;> assumption
        have hc : ({v, x, y} : Finset V).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [hxy]
          · simp [hxv.symm, hyv.symm]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hz_not_w : z ∉ w := by
      rcases hw_eq with rfl | rfl <;> simp [hzu, hzv, hxz.symm, hyz.symm]
    rw [Finset.disjoint_left]
    intro e' he'w he't'
    rw [triEdges_triple huv hzu.symm hzv.symm] at he't'
    simp only [mem_insert, mem_singleton] at he't'
    rcases he't' with rfl | rfl | rfl
    · exact he_not_w he'w
    · exact hz_not_w (pair_mem_triEdges.mp he'w).2.1
    · exact hz_not_w (pair_mem_triEdges.mp he'w).2.1

/-- Same 2-page geometry: if `w` avoids `e`, hits `triEdges s`, and hits `triEdges t`, then
every edge of `w` is one of `s(u, x), s(v, x), s(u, y), s(v, y), s(x, y)`; in particular,
if `w` is edge-disjoint from `triEdges t'`, Wait — even simpler: `w ⊆ s ∪ t` and `triEdges w`
contains ONLY edges in `triEdges s ∪ triEdges t ∪ oppEdgePair s t e`! -/
lemma triEdges_subset_of_hits_two {s t w : Finset V} {e : Sym2 V}
    (hs : s.card = 3) (ht : t.card = 3) (hw : w.card = 3)
    (hes : e ∈ triEdges s) (het : e ∈ triEdges t) (hst : s ≠ t)
    (he_not_w : e ∉ triEdges w)
    (hws : ¬ Disjoint (triEdges w) (triEdges s))
    (hwt : ¬ Disjoint (triEdges w) (triEdges t)) :
    triEdges w ⊆ triEdges s ∪ triEdges t ∪ oppEdgePair s t e := by
  -- Actually we know `w = {u, x, y}` or `w = {v, x, y}`, whose 3 edges are in `triEdges s`, `triEdges t`, and `oppEdgePair s t e`!
  unfold oppEdgePair
  classical
  have hcond : s.card = 3 ∧ t.card = 3 ∧ e ∈ triEdges s ∧ e ∈ triEdges t ∧ s ≠ t :=
    ⟨hs, ht, hes, het, hst⟩
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := (pair_mem_triEdges.mp hes).2.2
    rcases exists_third_vertex hs hes with ⟨x₀, hx₀u, hx₀v, hs_eq⟩
    rcases exists_third_vertex ht het with ⟨y₀, hy₀u, hy₀v, ht_eq⟩
    have hx_prop := Classical.choose_spec (show ∃ x ∈ s, x ∉ s(u, v) by
      exact ⟨x₀, by rw [hs_eq]; simp, by simp [hx₀u, hx₀v]⟩)
    have hy_prop := Classical.choose_spec (show ∃ y ∈ t, y ∉ s(u, v) by
      exact ⟨y₀, by rw [ht_eq]; simp, by simp [hy₀u, hy₀v]⟩)
    set x := Classical.choose (show ∃ x ∈ s, x ∉ s(u, v) by
      exact ⟨x₀, by rw [hs_eq]; simp, by simp [hx₀u, hx₀v]⟩)
    set y := Classical.choose (show ∃ y ∈ t, y ∉ s(u, v) by
      exact ⟨y₀, by rw [ht_eq]; simp, by simp [hy₀u, hy₀v]⟩)
    have hx_eq : x = x₀ := by
      have hm := hx_prop.1; rw [hs_eq] at hm
      simp only [mem_insert, mem_singleton] at hm
      have hnot := hx_prop.2; simp only [Sym2.mem_iff, not_or] at hnot
      rcases hm with h | h | h
      · exact absurd h hnot.1
      · exact absurd h hnot.2
      · exact h
    have hy_eq : y = y₀ := by
      have hm := hy_prop.1; rw [ht_eq] at hm
      simp only [mem_insert, mem_singleton] at hm
      have hnot := hy_prop.2; simp only [Sym2.mem_iff, not_or] at hnot
      rcases hm with h | h | h
      · exact absurd h hnot.1
      · exact absurd h hnot.2
      · exact h
    have hxy : x ≠ y := fun h => hst (by rw [hs_eq, ht_eq, ← hx_eq, ← hy_eq, h])
    have hux : u ≠ x := by rw [hx_eq]; exact hx₀u.symm
    have hvx : v ≠ x := by rw [hx_eq]; exact hx₀v.symm
    have huy : u ≠ y := by rw [hy_eq]; exact hy₀u.symm
    have hvy : v ≠ y := by rw [hy_eq]; exact hy₀v.symm
    rw [Finset.not_disjoint_iff] at hws hwt
    rcases hws with ⟨e₁, he₁w, he₁s⟩
    rcases hwt with ⟨e₂, he₂w, he₂t⟩
    rw [hs_eq, ← hx_eq, triEdges_triple huv hux hvx] at he₁s
    rw [ht_eq, ← hy_eq, triEdges_triple huv huy hvy] at he₂t
    simp only [mem_insert, mem_singleton] at he₁s he₂t
    have he₁_form : e₁ = s(u, x) ∨ e₁ = s(v, x) := by
      rcases he₁s with rfl | rfl | rfl
      · exact absurd he₁w he_not_w
      · exact Or.inl rfl
      · exact Or.inr rfl
    have he₂_form : e₂ = s(u, y) ∨ e₂ = s(v, y) := by
      rcases he₂t with rfl | rfl | rfl
      · exact absurd he₂w he_not_w
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hw_eq : w = {u, x, y} ∨ w = {v, x, y} := by
      rcases he₁_form with rfl | rfl <;> rcases he₂_form with rfl | rfl
      · left
        have hsub : ({u, x, y} : Finset V) ⊆ w := by
          intro a ha; simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl | rfl
          · exact (pair_mem_triEdges.mp he₁w).1
          · exact (pair_mem_triEdges.mp he₁w).2.1
          · exact (pair_mem_triEdges.mp he₂w).2.1
        have hc : ({u, x, y} : Finset V).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [hxy]
          · simp [hux, huy]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      · exfalso
        have hsub : ({u, v, x, y} : Finset V) ⊆ w := by
          intro a ha; simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl
          · exact (pair_mem_triEdges.mp he₁w).1
          · exact (pair_mem_triEdges.mp he₂w).1
          · exact (pair_mem_triEdges.mp he₁w).2.1
          · exact (pair_mem_triEdges.mp he₂w).2.1
        have hc4 : ({u, v, x, y} : Finset V).card = 4 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [hxy]
          · simp [hvx, hvy]
          · simp [huv, hux, huy]
        have := card_le_card hsub; omega
      · exfalso
        have hsub : ({u, v, x, y} : Finset V) ⊆ w := by
          intro a ha; simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl
          · exact (pair_mem_triEdges.mp he₂w).1
          · exact (pair_mem_triEdges.mp he₁w).1
          · exact (pair_mem_triEdges.mp he₁w).2.1
          · exact (pair_mem_triEdges.mp he₂w).2.1
        have hc4 : ({u, v, x, y} : Finset V).card = 4 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [hxy]
          · simp [hvx, hvy]
          · simp [huv, hux, huy]
        have := card_le_card hsub; omega
      · right
        have hsub : ({v, x, y} : Finset V) ⊆ w := by
          intro a ha; simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl | rfl
          · exact (pair_mem_triEdges.mp he₁w).1
          · exact (pair_mem_triEdges.mp he₁w).2.1
          · exact (pair_mem_triEdges.mp he₂w).2.1
        have hc : ({v, x, y} : Finset V).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [hxy]
          · simp [hvx, hvy]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    intro e' he'
    rw [hs_eq, ← hx_eq, ht_eq, ← hy_eq,
      triEdges_triple huv hux hvx, triEdges_triple huv huy hvy]
    rcases hw_eq with rfl | rfl
    · rw [triEdges_triple hux huy hxy] at he'
      simp only [mem_insert, mem_singleton, mem_union] at he' ⊢
      rcases he' with rfl | rfl | rfl <;> simp
    · rw [triEdges_triple hvx hvy hxy] at he'
      simp only [mem_insert, mem_singleton, mem_union] at he' ⊢
      rcases he' with rfl | rfl | rfl <;> simp

end OppEdgeHelpers

section DeterministicBounds

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (D : TwoStageDecomp G)

-- =========================================================================
-- INEQUALITY (I4-SIMPLE): τ(G) + b ≤ 3a + 3m + 2c + d
-- =========================================================================

/-- **Inequality (I4-SIMPLE)** (3-line cover `E(A) ∪ B(Pp) ∪ B(Q) ∪ R(Q1)`):
`τ(G) + b ≤ 3a + 3m + 2c + d`. -/
theorem bound_I4 :
    triangleTransversalNumber G + D.Bstar.card ≤
      3 * D.A.card + 3 * D.Pp.card + 2 * D.Q.card + D.Q1.card := by
  classical
  let RQ1 := D.Q1.biUnion (fun t => triEdges t ∩ D.NBstar)
  let C4 := D.EA ∪ D.BPp ∪ D.BQ ∪ RQ1
  have hRQ1_card : RQ1.card ≤ D.Q1.card := by
    calc RQ1.card ≤ ∑ t ∈ D.Q1, (triEdges t ∩ D.NBstar).card := card_biUnion_le
      _ = ∑ _t ∈ D.Q1, 1 := by
          apply sum_congr rfl
          intro t ht
          have htQ : t ∈ D.Q := by
            unfold Q1 at ht; classical exact (mem_filter.mp ht).1
          exact (D.mem_STris_props (D.Q_subset_STris htQ)).2.2.2.2.1
      _ = D.Q1.card := by simp
  have hC4_card : C4.card + D.Bstar.card ≤
      3 * D.A.card + 3 * D.Pp.card + 2 * D.Q.card + D.Q1.card := by
    have h1 : C4.card ≤ D.EA.card + D.BPp.card + D.BQ.card + RQ1.card := by
      calc C4.card ≤ (D.EA ∪ D.BPp ∪ D.BQ).card + RQ1.card := card_union_le _ _
        _ ≤ (D.EA ∪ D.BPp).card + D.BQ.card + RQ1.card := by gcongr; exact card_union_le _ _
        _ ≤ D.EA.card + D.BPp.card + D.BQ.card + RQ1.card := by gcongr; exact card_union_le _ _
    have hEA := D.EA_card
    have hBPp := D.BPp_card
    have hBQ := D.BQ_card
    omega
  have hC4_hits : ∀ w ∈ triangles G, ¬ Disjoint (triEdges w) C4 := by
    intro w hw
    by_cases hEA : ¬ Disjoint (triEdges w) D.EA
    · rw [Finset.not_disjoint_iff] at hEA ⊢
      rcases hEA with ⟨e, hew, he⟩
      exact ⟨e, hew, mem_union_left _ (mem_union_left _ (mem_union_left _ he))⟩
    push Not at hEA
    by_cases hBPp : ¬ Disjoint (triEdges w) D.BPp
    · rw [Finset.not_disjoint_iff] at hBPp ⊢
      rcases hBPp with ⟨e, hew, he⟩
      exact ⟨e, hew, mem_union_left _ (mem_union_left _ (mem_union_right _ he))⟩
    push Not at hBPp
    have hwS : w ∈ D.STris := mem_filter.mpr ⟨hw, hEA, hBPp⟩
    by_cases hBQ : ¬ Disjoint (triEdges w) D.BQ
    · rw [Finset.not_disjoint_iff] at hBQ ⊢
      rcases hBQ with ⟨e, hew, he⟩
      exact ⟨e, hew, mem_union_left _ (mem_union_right _ he)⟩
    push Not at hBQ
    have hhitEQ : ¬ Disjoint (triEdges w) D.EQ := by
      intro hdisj
      have hw_not : w ∉ D.Q := by
        intro hm
        have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles hw)
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges w).card)
        exact Finset.disjoint_left.mp hdisj he (subset_biUnion_of_mem triEdges hm he)
      have hpack : IsTrianglePacking G (insert w D.Q) :=
        D.hQ.insert_of_disjoint hw fun s hs => hdisj.mono_right (subset_biUnion_of_mem triEdges hs)
      have hle := D.hQ_max (insert w D.Q) hpack (by
        intro s hs; rw [mem_insert] at hs
        rcases hs with rfl | hs; exact ⟨hEA, hBPp⟩; exact D.hQ_in_S s hs)
      rw [card_insert_of_notMem hw_not] at hle
      omega
    rw [Finset.not_disjoint_iff] at hhitEQ ⊢
    rcases hhitEQ with ⟨r, hrw, hrEQ⟩
    have hrNB : r ∈ D.NBstar := by
      by_contra hnot
      exact Finset.disjoint_left.mp hBQ hrw (mem_sdiff.mpr ⟨hrEQ, hnot⟩)
    rw [EQ, mem_biUnion] at hrEQ
    rcases hrEQ with ⟨t, htQ, hrt⟩
    have htQ1 : t ∈ D.Q1 := by
      unfold Q1; classical
      exact mem_filter.mpr ⟨htQ, r, mem_inter.mpr ⟨hrt, hrNB⟩, w, hwS, hBQ, hrw⟩
    exact ⟨r, hrw, mem_union_right _ (mem_biUnion.mpr ⟨t, htQ1, mem_inter.mpr ⟨hrt, hrNB⟩⟩)⟩
  have htau := triangleTransversalNumber_le_of_hits hC4_hits
  omega

-- =========================================================================
-- INEQUALITY (I1): τ(G) + a ≤ 3n
-- =========================================================================

/-- **Inequality (I1)**: `τ(G) + a ≤ 3n`, via `(O \ B(P_A)) ∪ opp(A)`. -/
theorem bound_I1 :
    triangleTransversalNumber G + D.A.card ≤ 3 * D.P.card := by
  classical
  let PA := D.P.filter (fun s => ∃ t ∈ D.A, ¬ Disjoint (triEdges t) (triEdges s))
  -- For each `t ∈ A`, get its unique `O`-edge and unique partner `s ∈ P`
  let oppA : Finset V → Finset (Sym2 V) := fun t =>
    if h : t ∈ D.A then
      let e := Classical.choose (D.unique_O_edge_of_A h)
      let he := (Classical.choose_spec (D.unique_O_edge_of_A h)).1
      let s := Classical.choose (D.unique_P_of_edge_in_O he.2)
      oppEdgePair s t e
    else ∅
  let B_PA_drop := PA.biUnion (fun s => triEdges s \ D.OA)
  let C1 := (D.O \ B_PA_drop) ∪ D.A.biUnion oppA
  -- Step 1: `PA.card = D.A.card` via bijection `t ↦ partner s ∈ PA`
  have hPA_card : PA.card = D.A.card := by
    symm
    refine Finset.card_bij
      (fun t ht => Classical.choose (D.unique_P_of_edge_in_O
        (Classical.choose_spec (D.unique_O_edge_of_A ht)).1.2)) ?_ ?_ ?_
    · intro t ht
      set e := Classical.choose (D.unique_O_edge_of_A ht)
      have he := (Classical.choose_spec (D.unique_O_edge_of_A ht)).1
      set s := Classical.choose (D.unique_P_of_edge_in_O he.2)
      have hs := (Classical.choose_spec (D.unique_P_of_edge_in_O he.2)).1
      exact mem_filter.mpr ⟨hs.1, t, ht, Finset.not_disjoint_iff.mpr ⟨e, he.1, hs.2⟩⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      set e₁ := Classical.choose (D.unique_O_edge_of_A ht₁)
      have he₁ := (Classical.choose_spec (D.unique_O_edge_of_A ht₁)).1
      set s₁ := Classical.choose (D.unique_P_of_edge_in_O he₁.2)
      have hs₁ := (Classical.choose_spec (D.unique_P_of_edge_in_O he₁.2)).1
      set e₂ := Classical.choose (D.unique_O_edge_of_A ht₂)
      have he₂ := (Classical.choose_spec (D.unique_O_edge_of_A ht₂)).1
      set s₂ := Classical.choose (D.unique_P_of_edge_in_O he₂.2)
      have hs₂ := (Classical.choose_spec (D.unique_P_of_edge_in_O he₂.2)).1
      have hs_eq : s₁ = s₂ := heq
      have he₂s₁ : e₂ ∈ triEdges s₁ := by
        have h : e₂ ∈ triEdges s₂ := hs₂.2
        rwa [← hs_eq] at h
      exact D.A_to_P_injective ht₁ ht₂ hs₁.1
        (Finset.not_disjoint_iff.mpr ⟨e₁, he₁.1, hs₁.2⟩)
        (Finset.not_disjoint_iff.mpr ⟨e₂, he₂.1, he₂s₁⟩)
    · intro s hs
      rw [mem_filter] at hs
      rcases hs with ⟨hsP, t, htA, hhit⟩
      refine ⟨t, htA, ?_⟩
      set e := Classical.choose (D.unique_O_edge_of_A htA)
      have he := (Classical.choose_spec (D.unique_O_edge_of_A htA)).1
      have huniq_e := (Classical.choose_spec (D.unique_O_edge_of_A htA)).2
      rw [Finset.not_disjoint_iff] at hhit
      rcases hhit with ⟨e', he't, he's⟩
      have he'_eq : e' = e := huniq_e e' ⟨he't, mem_biUnion.mpr ⟨s, hsP, he's⟩⟩
      subst he'_eq
      have huniq_s := (Classical.choose_spec (D.unique_P_of_edge_in_O he.2)).2
      exact (huniq_s s ⟨hsP, he's⟩).symm
  -- Step 2: `B_PA_drop.card = 2 * D.A.card` and `B_PA_drop ⊆ D.O`
  have hB_sub : B_PA_drop ⊆ D.O := by
    intro e he
    rw [mem_biUnion] at he
    rcases he with ⟨s, hs, hes⟩
    exact mem_biUnion.mpr ⟨s, (mem_filter.mp hs).1, (mem_sdiff.mp hes).1⟩
  have hB_card : B_PA_drop.card = 2 * D.A.card := by
    rw [card_biUnion]
    · have h2 : ∀ s ∈ PA, (triEdges s \ D.OA).card = 2 := by
        intro s hs
        rw [mem_filter] at hs
        rcases hs with ⟨hsP, t, htA, hhit⟩
        rw [Finset.not_disjoint_iff] at hhit
        rcases hhit with ⟨e₀, he₀t, he₀s⟩
        have he₀OA : e₀ ∈ D.OA :=
          mem_inter.mpr ⟨mem_biUnion.mpr ⟨t, htA, he₀t⟩, mem_biUnion.mpr ⟨s, hsP, he₀s⟩⟩
        have hinter1 : triEdges s ∩ D.OA = {e₀} := by
          ext e
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨hes, heOA⟩
            have heEA := (mem_inter.mp heOA).1
            rw [EA, mem_biUnion] at heEA
            rcases heEA with ⟨t', ht'A, het'⟩
            have ht'_eq : t' = t := D.A_to_P_injective ht'A htA hsP
              (Finset.not_disjoint_iff.mpr ⟨e, het', hes⟩)
              (Finset.not_disjoint_iff.mpr ⟨e₀, he₀t, he₀s⟩)
            subst ht'_eq
            obtain ⟨u, _, hu⟩ := D.unique_O_edge_of_A htA
            exact (hu e ⟨het', (mem_inter.mp heOA).2⟩).trans
              (hu e₀ ⟨he₀t, (mem_inter.mp he₀OA).2⟩).symm
          · rintro rfl; exact ⟨he₀s, he₀OA⟩
        have hcard3 := triEdges_card_of_card_three (card_eq_three_of_mem_triangles (D.hP.1 hsP))
        have hsum := Finset.card_sdiff_add_card_inter (triEdges s) D.OA
        rw [hinter1, card_singleton] at hsum
        omega
      rw [sum_congr rfl h2, sum_const, smul_eq_mul, hPA_card, mul_comm]
    · intro s₁ hs₁ s₂ hs₂ hne
      exact (D.hP.2 (mem_filter.mp hs₁).1 (mem_filter.mp hs₂).1 hne).mono sdiff_subset sdiff_subset
  -- Step 3: `C1.card + D.A.card ≤ 3 * D.P.card`
  have hC1_card : C1.card + D.A.card ≤ 3 * D.P.card := by
    have hopp_card : (D.A.biUnion oppA).card ≤ D.A.card := by
      calc (D.A.biUnion oppA).card ≤ ∑ t ∈ D.A, (oppA t).card := card_biUnion_le
        _ ≤ ∑ _t ∈ D.A, 1 := by
            apply sum_le_sum
            intro t ht
            dsimp only [oppA]
            simp only [ht, ↓reduceDIte]
            exact oppEdgePair_card_le_one _ _ _
        _ = D.A.card := by simp
    have hsdiff : (D.O \ B_PA_drop).card + B_PA_drop.card = D.O.card := by
      have := Finset.card_sdiff_add_card_inter D.O B_PA_drop
      rwa [Finset.inter_eq_right.mpr hB_sub] at this
    have hO := D.O_card
    have hle : C1.card ≤ (D.O \ B_PA_drop).card + (D.A.biUnion oppA).card :=
      card_union_le (D.O \ B_PA_drop) (D.A.biUnion oppA)
    omega
  -- Step 4: `C1` hits every triangle `w ∈ triangles G`
  have hC1_hits : ∀ w ∈ triangles G, ¬ Disjoint (triEdges w) C1 := by
    intro w hw
    by_cases hkeep : ¬ Disjoint (triEdges w) (D.O \ B_PA_drop)
    · rw [Finset.not_disjoint_iff] at hkeep ⊢
      rcases hkeep with ⟨e, hew, he⟩
      exact ⟨e, hew, mem_union_left _ he⟩
    push Not at hkeep
    -- `w` avoids `O \ B_PA_drop`, so since `w` hits `O`, `w` must hit `B_PA_drop`!
    have hhitB : ¬ Disjoint (triEdges w) B_PA_drop := by
      have hO := D.tri_not_disjoint_O hw
      rw [Finset.not_disjoint_iff] at hO ⊢
      rcases hO with ⟨e, hew, heO⟩
      refine ⟨e, hew, ?_⟩
      by_contra hnot
      exact Finset.disjoint_left.mp hkeep hew (mem_sdiff.mpr ⟨heO, hnot⟩)
    -- Every edge of `w` in `O` lies in `B_PA_drop` (hence avoids `OA`, and belongs to some `s ∈ PA`)!
    have hw_not_OA : Disjoint (triEdges w) D.OA := by
      rw [Finset.disjoint_left]
      intro e hew heOA
      have heO : e ∈ D.O := (mem_inter.mp heOA).2
      have he_not_B : e ∉ B_PA_drop := by
        intro hm; rw [mem_biUnion] at hm
        rcases hm with ⟨s, _, hes⟩; exact (mem_sdiff.mp hes).2 heOA
      exact Finset.disjoint_left.mp hkeep hew (mem_sdiff.mpr ⟨heO, he_not_B⟩)
    -- Helper: if `s ∈ PA` is hit by `w`, let `t ∈ A` be its mate; if `w` ALSO hits `t`, we win via `oppA t`!
    have hwin_if_hits_mate : ∀ s ∈ PA, ∀ t ∈ D.A,
        ¬ Disjoint (triEdges t) (triEdges s) →
        ¬ Disjoint (triEdges w) (triEdges s) →
        ¬ Disjoint (triEdges w) (triEdges t) →
        ¬ Disjoint (triEdges w) C1 := by
      intro s hsPA t htA hts hws hwt
      have hsP : s ∈ D.P := (mem_filter.mp hsPA).1
      set e := Classical.choose (D.unique_O_edge_of_A htA)
      have he := (Classical.choose_spec (D.unique_O_edge_of_A htA)).1
      have huniq_e := (Classical.choose_spec (D.unique_O_edge_of_A htA)).2
      rw [Finset.not_disjoint_iff] at hts
      rcases hts with ⟨e₀, he₀t, he₀s⟩
      have he₀_eq : e₀ = e := huniq_e e₀ ⟨he₀t, mem_biUnion.mpr ⟨s, hsP, he₀s⟩⟩
      subst he₀_eq
      set s' := Classical.choose (D.unique_P_of_edge_in_O he.2)
      have huniq_s := (Classical.choose_spec (D.unique_P_of_edge_in_O he.2)).2
      have hs'_eq : s' = s := (huniq_s s ⟨hsP, he₀s⟩).symm
      have heOA : e ∈ D.OA := mem_inter.mpr ⟨mem_biUnion.mpr ⟨t, htA, he.1⟩, he.2⟩
      have he_not_w : e ∉ triEdges w := fun hm => Finset.disjoint_left.mp hw_not_OA hm heOA
      have hst_ne : s ≠ t := by
        intro hEq; subst hEq
        have hcard3 := triEdges_card_of_card_three (card_eq_three_of_mem_triangles (D.hP.1 hsP))
        have hsub : triEdges s ⊆ D.O := subset_biUnion_of_mem triEdges hsP
        have hinter : triEdges s ∩ D.O = triEdges s := Finset.inter_eq_left.mpr hsub
        have h1 : (triEdges s ∩ D.O).card = 1 := D.hA_type1 s htA
        rw [hinter, hcard3] at h1; omega
      have hhit_opp : ¬ Disjoint (triEdges w) (oppA t) := by
        dsimp only [oppA]
        simp only [htA, ↓reduceDIte]
        change ¬ Disjoint (triEdges w) (oppEdgePair s' t e)
        rw [hs'_eq]
        exact hits_oppEdgePair_of_hits_both
          (card_eq_three_of_mem_triangles (D.hP.1 hsP))
          (card_eq_three_of_mem_triangles (D.hA.1 htA))
          (card_eq_three_of_mem_triangles hw) he₀s he.1 hst_ne he_not_w hws hwt
      rw [Finset.not_disjoint_iff] at hhit_opp ⊢
      rcases hhit_opp with ⟨e', he'w, he'opp⟩
      exact ⟨e', he'w, mem_union_right _ (mem_biUnion.mpr ⟨t, htA, he'opp⟩)⟩
    -- Collect the set `H ⊆ PA` of triangles of `P` hit by `w`!
    let H := D.P.filter (fun s => ¬ Disjoint (triEdges w) (triEdges s))
    have hH_sub_PA : H ⊆ PA := by
      intro s hs
      rw [mem_filter] at hs
      rw [Finset.not_disjoint_iff] at hs
      rcases hs.2 with ⟨e, hew, hes⟩
      have heO : e ∈ D.O := mem_biUnion.mpr ⟨s, hs.1, hes⟩
      have heB : e ∈ B_PA_drop := by
        by_contra hnot
        exact Finset.disjoint_left.mp hkeep hew (mem_sdiff.mpr ⟨heO, hnot⟩)
      rw [mem_biUnion] at heB
      rcases heB with ⟨s', hs'PA, hes'⟩
      have hs'_eq : s' = s := by
        have h1 := (D.unique_P_of_edge_in_O heO).choose_spec
        by_contra hne
        exact Finset.disjoint_left.mp (D.hP.2 (mem_filter.mp hs'PA).1 hs.1 hne) (mem_sdiff.mp hes').1 hes
      rwa [← hs'_eq]
    have hH_ne : H.Nonempty := by
      rw [Finset.not_disjoint_iff] at hhitB
      rcases hhitB with ⟨e, hew, heB⟩
      rw [mem_biUnion] at heB
      rcases heB with ⟨s, hsPA, hes⟩
      exact ⟨s, mem_filter.mpr ⟨(mem_filter.mp hsPA).1,
        Finset.not_disjoint_iff.mpr ⟨e, hew, (mem_sdiff.mp hes).1⟩⟩⟩
    -- Each `s ∈ H` has a unique mate `mate s ∈ D.A`
    let mate : Finset V → Finset V := fun s =>
      if h : s ∈ PA then Classical.choose (mem_filter.mp h).2 else ∅
    have hmate_spec : ∀ s ∈ H, mate s ∈ D.A ∧ ¬ Disjoint (triEdges (mate s)) (triEdges s) := by
      intro s hs
      have hsPA : s ∈ PA := hH_sub_PA hs
      dsimp only [mate]
      simp only [hsPA, ↓reduceDIte]
      exact Classical.choose_spec (mem_filter.mp hsPA).2
    -- If `w` hits `mate s` for ANY `s ∈ H`, we immediately win!
    by_cases hhit_mate : ∃ s ∈ H, ¬ Disjoint (triEdges w) (triEdges (mate s))
    · rcases hhit_mate with ⟨s, hsH, hwm⟩
      exact hwin_if_hits_mate s (hH_sub_PA hsH) (mate s) (hmate_spec s hsH).1
        (hmate_spec s hsH).2 (mem_filter.mp hsH).2 hwm
    push Not at hhit_mate
    -- Otherwise `w` is disjoint from EVERY `mate s` (`s ∈ H`) AND from every `s' ∈ P \ H`!
    -- So `(P \ H) ∪ (H.image mate) ∪ {w}` is a packing of size `n + 1`, contradiction!
    exfalso
    let M := H.image mate
    have hmate_inj : ∀ s₁ ∈ H, ∀ s₂ ∈ H, mate s₁ = mate s₂ → s₁ = s₂ := by
      intro s₁ hs₁ s₂ hs₂ heq
      have hm₁ := hmate_spec s₁ hs₁
      have hm₂ := hmate_spec s₂ hs₂
      rw [← heq] at hm₂
      rw [Finset.not_disjoint_iff] at hm₁ hm₂
      rcases hm₁.2 with ⟨e₁, he₁m, he₁s₁⟩
      rcases hm₂.2 with ⟨e₂, he₂m, he₂s₂⟩
      obtain ⟨u, _, hu⟩ := D.unique_O_edge_of_A hm₁.1
      have he_eq : e₁ = e₂ :=
        (hu e₁ ⟨he₁m, mem_biUnion.mpr ⟨s₁, (mem_filter.mp hs₁).1, he₁s₁⟩⟩).trans
        (hu e₂ ⟨he₂m, mem_biUnion.mpr ⟨s₂, (mem_filter.mp hs₂).1, he₂s₂⟩⟩).symm
      subst he_eq
      by_contra hne
      exact Finset.disjoint_left.mp (D.hP.2 (mem_filter.mp hs₁).1 (mem_filter.mp hs₂).1 hne) he₁s₁ he₂s₂
    have hM_card : M.card = H.card := Finset.card_image_of_injOn fun s₁ hs₁ s₂ hs₂ h =>
      hmate_inj s₁ hs₁ s₂ hs₂ h
    have hM_sub_A : M ⊆ D.A := by
      intro t ht; rw [mem_image] at ht
      rcases ht with ⟨s, hs, rfl⟩; exact (hmate_spec s hs).1
    have hM_disj_PH : ∀ t ∈ M, ∀ s' ∈ D.P \ H, Disjoint (triEdges t) (triEdges s') := by
      intro t htM s' hs'
      rw [mem_image] at htM; rcases htM with ⟨s, hsH, rfl⟩
      have hs'_P : s' ∈ D.P := (mem_sdiff.mp hs').1
      have hs'_ne : s' ≠ s := fun h => (mem_sdiff.mp hs').2 (h ▸ hsH)
      have hm := hmate_spec s hsH
      rw [Finset.not_disjoint_iff] at hm
      rcases hm.2 with ⟨e₀, he₀m, he₀s⟩
      rw [Finset.disjoint_left]
      intro e hem hes'
      obtain ⟨u, _, hu⟩ := D.unique_O_edge_of_A hm.1
      have he_eq : e = e₀ :=
        (hu e ⟨hem, mem_biUnion.mpr ⟨s', hs'_P, hes'⟩⟩).trans
        (hu e₀ ⟨he₀m, mem_biUnion.mpr ⟨s, (mem_filter.mp hsH).1, he₀s⟩⟩).symm
      subst he_eq
      exact Finset.disjoint_left.mp (D.hP.2 hs'_P (mem_filter.mp hsH).1 hs'_ne) hes' he₀s
    have hdisj_sets : Disjoint (D.P \ H) M := by
      rw [Finset.disjoint_left]
      intro t htPH htM
      have hd := hM_disj_PH t htM t htPH
      have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles (D.hP.1 (mem_sdiff.mp htPH).1))
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges t).card)
      exact Finset.disjoint_left.mp hd he he
    have hbase_pack : IsTrianglePacking G ((D.P \ H) ∪ M) := by
      refine ⟨union_subset (sdiff_subset.trans D.hP.1) (hM_sub_A.trans D.hA.1), ?_⟩
      rw [coe_union]
      intro x hx y hy hne
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact D.hP.2 (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 hne
      · exact (hM_disj_PH y hy x hx).symm
      · exact hM_disj_PH x hx y hy
      · exact D.hA.2 (hM_sub_A hx) (hM_sub_A hy) hne
    have hw_disj_base : ∀ x ∈ (D.P \ H) ∪ M, Disjoint (triEdges w) (triEdges x) := by
      intro x hx
      rw [mem_union] at hx
      rcases hx with hx | hx
      · by_contra hnd
        exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, hnd⟩)
      · rw [mem_image] at hx; rcases hx with ⟨s, hsH, rfl⟩
        exact hhit_mate s hsH
    have hw_not_base : w ∉ (D.P \ H) ∪ M := by
      intro hm
      have hd := hw_disj_base w hm
      have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles hw)
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges w).card)
      exact Finset.disjoint_left.mp hd he he
    have hpack_big := hbase_pack.insert_of_disjoint hw hw_disj_base
    have hle := card_le_trianglePackingNumber hpack_big
    rw [card_insert_of_notMem hw_not_base, card_union_of_disjoint hdisj_sets, hM_card, ← D.hP_max] at hle
    have hH_sub_P : H ⊆ D.P := filter_subset _ _
    have hsum : (D.P \ H).card + H.card = D.P.card := by
      have := Finset.card_sdiff_add_card_inter D.P H
      rwa [Finset.inter_eq_right.mpr hH_sub_P] at this
    omega
  have htau := triangleTransversalNumber_le_of_hits hC1_hits
  omega

-- =========================================================================
-- INEQUALITY (I3-EXACT): τ(G) + c + d ≤ 3a + 3m
-- =========================================================================

/-- **Inequality (I3-EXACT)**: `τ(G) + c + d ≤ 3a + 3m`, via
`E(A) ∪ (E(Pp) \ B(B*_Q)) ∪ opp(Q \ Q1)`. -/
theorem bound_I3 :
    triangleTransversalNumber G + D.Q.card + D.Q1.card ≤
      3 * D.A.card + 3 * D.Pp.card := by
  classical
  let BstarQ := D.Bstar.filter (fun s => ∃ t ∈ D.Q, ¬ Disjoint (triEdges t) (triEdges s))
  let B_BQ_drop := BstarQ.biUnion (fun s => triEdges s ∩ D.O')
  let oppQ : Finset V → Finset (Sym2 V) := fun t =>
    if h : t ∈ D.Q then
      let r := Classical.choose (D.unique_NBstar_edge_of_Q h)
      let hr := (Classical.choose_spec (D.unique_NBstar_edge_of_Q h)).1
      let s := Classical.choose (D.unique_Bstar_of_edge_in_NBstar hr.2)
      oppEdgePair s t r
    else ∅
  let C3 := D.EA ∪ (D.EPp \ B_BQ_drop) ∪ (D.Q \ D.Q1).biUnion oppQ
  -- Step 1: `BstarQ.card = D.Q.card`
  have hBQ_card : BstarQ.card = D.Q.card := by
    symm
    refine Finset.card_bij
      (fun t ht => Classical.choose (D.unique_Bstar_of_edge_in_NBstar
        (Classical.choose_spec (D.unique_NBstar_edge_of_Q ht)).1.2)) ?_ ?_ ?_
    · intro t ht
      set r := Classical.choose (D.unique_NBstar_edge_of_Q ht)
      have hr := (Classical.choose_spec (D.unique_NBstar_edge_of_Q ht)).1
      set s := Classical.choose (D.unique_Bstar_of_edge_in_NBstar hr.2)
      have hs := (Classical.choose_spec (D.unique_Bstar_of_edge_in_NBstar hr.2)).1
      exact mem_filter.mpr ⟨hs.1, t, ht, Finset.not_disjoint_iff.mpr ⟨r, hr.1, hs.2⟩⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      set r₁ := Classical.choose (D.unique_NBstar_edge_of_Q ht₁)
      have hr₁ := (Classical.choose_spec (D.unique_NBstar_edge_of_Q ht₁)).1
      set s₁ := Classical.choose (D.unique_Bstar_of_edge_in_NBstar hr₁.2)
      have hs₁ := (Classical.choose_spec (D.unique_Bstar_of_edge_in_NBstar hr₁.2)).1
      set r₂ := Classical.choose (D.unique_NBstar_edge_of_Q ht₂)
      have hr₂ := (Classical.choose_spec (D.unique_NBstar_edge_of_Q ht₂)).1
      set s₂ := Classical.choose (D.unique_Bstar_of_edge_in_NBstar hr₂.2)
      have hs₂ := (Classical.choose_spec (D.unique_Bstar_of_edge_in_NBstar hr₂.2)).1
      have hs_eq : s₁ = s₂ := heq
      -- Both `r₁` and `r₂` are in `triEdges s₁ \ D.O'`, which has card 1!
      have hr₁_sd : r₁ ∈ triEdges s₁ \ D.O' := mem_sdiff.mpr ⟨hs₁.2, (mem_sdiff.mp hr₁.2).2⟩
      have hr₂_sd : r₂ ∈ triEdges s₁ \ D.O' := mem_sdiff.mpr ⟨hs_eq ▸ hs₂.2, (mem_sdiff.mp hr₂.2).2⟩
      have h1 := D.mem_Bstar_sdiff_O'_card hs₁.1
      rw [Finset.card_eq_one] at h1
      rcases h1 with ⟨r₀, hr₀⟩
      have hr_eq : r₁ = r₂ := by
        have h1' : r₁ ∈ ({r₀} : Finset (Sym2 V)) := hr₀ ▸ hr₁_sd
        have h2' : r₂ ∈ ({r₀} : Finset (Sym2 V)) := hr₀ ▸ hr₂_sd
        rw [mem_singleton] at h1' h2'; exact h1'.trans h2'.symm
      by_contra hne
      have hr₁t₂ : r₁ ∈ triEdges t₂ := by
        have h : r₂ ∈ triEdges t₂ := hr₂.1
        rwa [← hr_eq] at h
      exact Finset.disjoint_left.mp (D.hQ.2 ht₁ ht₂ hne) hr₁.1 hr₁t₂
    · intro s hs
      rw [mem_filter] at hs
      rcases hs with ⟨hsB, t, htQ, hhit⟩
      refine ⟨t, htQ, ?_⟩
      set r := Classical.choose (D.unique_NBstar_edge_of_Q htQ)
      have hr := (Classical.choose_spec (D.unique_NBstar_edge_of_Q htQ)).1
      have huniq_r := (Classical.choose_spec (D.unique_NBstar_edge_of_Q htQ)).2
      rw [Finset.not_disjoint_iff] at hhit
      rcases hhit with ⟨r', hr't, hr's⟩
      have hr'NB : r' ∈ D.NBstar := by
        have hr'EPp : r' ∈ D.EPp := mem_biUnion.mpr ⟨s, (mem_filter.mp hsB).1, hr's⟩
        refine mem_sdiff.mpr ⟨hr'EPp, fun hO' => ?_⟩
        exact Finset.disjoint_left.mp (D.hQ_in_S t htQ).2 hr't (mem_inter.mpr ⟨hr'EPp, hO'⟩)
      have hr'_eq : r' = r := huniq_r r' ⟨hr't, hr'NB⟩
      subst hr'_eq
      have huniq_s := (Classical.choose_spec (D.unique_Bstar_of_edge_in_NBstar hr.2)).2
      exact (huniq_s s ⟨hsB, hr's⟩).symm
  -- Step 2: `B_BQ_drop ⊆ D.EPp` and `B_BQ_drop.card = 2 * D.Q.card`
  have hBdrop_sub : B_BQ_drop ⊆ D.EPp := by
    intro e he
    rw [mem_biUnion] at he
    rcases he with ⟨s, hs, hes⟩
    exact mem_biUnion.mpr ⟨s, (mem_filter.mp (mem_filter.mp hs).1).1, (mem_inter.mp hes).1⟩
  have hBdrop_card : B_BQ_drop.card = 2 * D.Q.card := by
    rw [card_biUnion]
    · have h2 : ∀ s ∈ BstarQ, (triEdges s ∩ D.O').card = 2 := fun s hs =>
        (mem_filter.mp (mem_filter.mp hs).1).2
      rw [sum_congr rfl h2, sum_const, smul_eq_mul, hBQ_card, mul_comm]
    · intro s₁ hs₁ s₂ hs₂ hne
      exact (D.hPp.2 (mem_filter.mp (mem_filter.mp hs₁).1).1
        (mem_filter.mp (mem_filter.mp hs₂).1).1 hne).mono inter_subset_left inter_subset_left
  -- Step 3: Cardinality bound `C3.card + D.Q.card + D.Q1.card ≤ 3 * D.A.card + 3 * D.Pp.card`
  have hC3_card : C3.card + D.Q.card + D.Q1.card ≤ 3 * D.A.card + 3 * D.Pp.card := by
    have hopp_card : ((D.Q \ D.Q1).biUnion oppQ).card ≤ (D.Q \ D.Q1).card := by
      calc ((D.Q \ D.Q1).biUnion oppQ).card ≤ ∑ t ∈ D.Q \ D.Q1, (oppQ t).card := card_biUnion_le
        _ ≤ ∑ _t ∈ D.Q \ D.Q1, 1 := by
            apply sum_le_sum; intro t ht
            dsimp only [oppQ]; simp only [(mem_sdiff.mp ht).1, ↓reduceDIte]
            exact oppEdgePair_card_le_one _ _ _
        _ = (D.Q \ D.Q1).card := by simp
    have hQ1_sub : D.Q1 ⊆ D.Q := by unfold Q1; classical exact filter_subset _ _
    have hQsplit : (D.Q \ D.Q1).card + D.Q1.card = D.Q.card := by
      have := Finset.card_sdiff_add_card_inter D.Q D.Q1
      rwa [Finset.inter_eq_right.mpr hQ1_sub] at this
    have hEPp_split : (D.EPp \ B_BQ_drop).card + B_BQ_drop.card = D.EPp.card := by
      have := Finset.card_sdiff_add_card_inter D.EPp B_BQ_drop
      rwa [Finset.inter_eq_right.mpr hBdrop_sub] at this
    have hEA := D.EA_card
    have hEPp := D.EPp_card
    have hle : C3.card ≤ D.EA.card + (D.EPp \ B_BQ_drop).card + ((D.Q \ D.Q1).biUnion oppQ).card := by
      calc C3.card ≤ (D.EA ∪ (D.EPp \ B_BQ_drop)).card + ((D.Q \ D.Q1).biUnion oppQ).card := card_union_le _ _
        _ ≤ _ := by gcongr; exact card_union_le _ _
    omega
  -- Step 4: `C3` hits every triangle `w ∈ triangles G`
  have hC3_hits : ∀ w ∈ triangles G, ¬ Disjoint (triEdges w) C3 := by
    intro w hw
    by_cases hEA : ¬ Disjoint (triEdges w) D.EA
    · rw [Finset.not_disjoint_iff] at hEA ⊢
      rcases hEA with ⟨e, hew, he⟩
      exact ⟨e, hew, mem_union_left _ (mem_union_left _ he)⟩
    push Not at hEA
    by_cases hkeep : ¬ Disjoint (triEdges w) (D.EPp \ B_BQ_drop)
    · rw [Finset.not_disjoint_iff] at hkeep ⊢
      rcases hkeep with ⟨e, hew, he⟩
      exact ⟨e, hew, mem_union_left _ (mem_union_right _ he)⟩
    push Not at hkeep
    -- Note `w` avoids `NBstar` (since `NBstar ⊆ EPp \ B_BQ_drop`)!
    have hw_disj_NB : Disjoint (triEdges w) D.NBstar := by
      rw [Finset.disjoint_left]
      intro e hew heNB
      have he_not_drop : e ∉ B_BQ_drop := by
        intro hm; rw [mem_biUnion] at hm
        rcases hm with ⟨s, _, hes⟩
        exact (mem_sdiff.mp heNB).2 (mem_inter.mp hes).2
      exact Finset.disjoint_left.mp hkeep hew (mem_sdiff.mpr ⟨(mem_sdiff.mp heNB).1, he_not_drop⟩)
    -- Every `s ∈ Pp` hit by `w` must lie in `BstarQ`!
    let H := D.Pp.filter (fun s => ¬ Disjoint (triEdges w) (triEdges s))
    have hH_sub_BQ : H ⊆ BstarQ := by
      intro s hs
      rw [mem_filter] at hs
      rw [Finset.not_disjoint_iff] at hs
      rcases hs.2 with ⟨e, hew, hes⟩
      have heEPp : e ∈ D.EPp := mem_biUnion.mpr ⟨s, hs.1, hes⟩
      have hedrop : e ∈ B_BQ_drop := by
        by_contra hnot
        exact Finset.disjoint_left.mp hkeep hew (mem_sdiff.mpr ⟨heEPp, hnot⟩)
      rw [mem_biUnion] at hedrop
      rcases hedrop with ⟨s', hs'BQ, hes'⟩
      have hs'_eq : s' = s := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (D.hPp.2 (mem_filter.mp (mem_filter.mp hs'BQ).1).1 hs.1 hne) (mem_inter.mp hes').1 hes
      rwa [← hs'_eq]
    -- Each `s ∈ H` has a unique mate `mate s ∈ D.Q`!
    let mate : Finset V → Finset V := fun s =>
      if h : s ∈ BstarQ then Classical.choose (mem_filter.mp h).2 else ∅
    have hmate_spec : ∀ s ∈ H, mate s ∈ D.Q ∧ ¬ Disjoint (triEdges (mate s)) (triEdges s) := by
      intro s hs
      have hsBQ : s ∈ BstarQ := hH_sub_BQ hs
      dsimp only [mate]; simp only [hsBQ, ↓reduceDIte]
      exact Classical.choose_spec (mem_filter.mp hsBQ).2
    -- Helper: if `t = mate s` is hit by `w`, EITHER `t ∉ Q1` (win via `oppQ t`!) OR `t ∈ Q1` (we can
    -- replace `t` by a second page `t' ∈ STris` avoiding `BQ` and disjoint from `w`!).
    by_cases hwin : ∃ s ∈ H, mate s ∉ D.Q1 ∧ ¬ Disjoint (triEdges w) (triEdges (mate s))
    · rcases hwin with ⟨s, hsH, ht_notQ1, hwt⟩
      have hsBQ : s ∈ BstarQ := hH_sub_BQ hsH
      have hsB : s ∈ D.Bstar := (mem_filter.mp hsBQ).1
      have hsPp : s ∈ D.Pp := (mem_filter.mp hsB).1
      have htQ : mate s ∈ D.Q := (hmate_spec s hsH).1
      have hts : ¬ Disjoint (triEdges (mate s)) (triEdges s) := (hmate_spec s hsH).2
      set r := Classical.choose (D.unique_NBstar_edge_of_Q htQ)
      have hr := (Classical.choose_spec (D.unique_NBstar_edge_of_Q htQ)).1
      have huniq_r := (Classical.choose_spec (D.unique_NBstar_edge_of_Q htQ)).2
      rw [Finset.not_disjoint_iff] at hts
      rcases hts with ⟨r₀, hr₀t, hr₀s⟩
      have hr₀NB : r₀ ∈ D.NBstar := by
        have hr₀EPp : r₀ ∈ D.EPp := mem_biUnion.mpr ⟨s, hsPp, hr₀s⟩
        refine mem_sdiff.mpr ⟨hr₀EPp, fun hO' => ?_⟩
        exact Finset.disjoint_left.mp (D.hQ_in_S (mate s) htQ).2 hr₀t (mem_inter.mpr ⟨hr₀EPp, hO'⟩)
      have hr₀_eq : r₀ = r := huniq_r r₀ ⟨hr₀t, hr₀NB⟩
      subst hr₀_eq
      set s' := Classical.choose (D.unique_Bstar_of_edge_in_NBstar hr.2)
      have huniq_s := (Classical.choose_spec (D.unique_Bstar_of_edge_in_NBstar hr.2)).2
      have hs'_eq : s' = s := (huniq_s s ⟨hsB, hr₀s⟩).symm
      have hr_not_w : r ∉ triEdges w := fun hm => Finset.disjoint_left.mp hw_disj_NB hm hr.2
      have hst_ne : s ≠ mate s := by
        intro hEq
        have h2 : (triEdges s ∩ D.O').card = 2 := (mem_filter.mp hsB).2
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges s ∩ D.O').card)
        have heBPp : e ∈ D.BPp := mem_inter.mpr ⟨mem_biUnion.mpr ⟨s, hsPp, (mem_inter.mp he).1⟩, (mem_inter.mp he).2⟩
        exact Finset.disjoint_left.mp (D.hQ_in_S (mate s) htQ).2 (hEq ▸ (mem_inter.mp he).1) heBPp
      have hhit_opp : ¬ Disjoint (triEdges w) (oppQ (mate s)) := by
        dsimp only [oppQ]; simp only [htQ, ↓reduceDIte]
        change ¬ Disjoint (triEdges w) (oppEdgePair s' (mate s) r)
        rw [hs'_eq]
        exact hits_oppEdgePair_of_hits_both
          (card_eq_three_of_mem_triangles (D.hPp.1 hsPp))
          (card_eq_three_of_mem_triangles (D.hQ.1 htQ))
          (card_eq_three_of_mem_triangles hw) hr₀s hr.1 hst_ne hr_not_w (mem_filter.mp hsH).2 hwt
      rw [Finset.not_disjoint_iff] at hhit_opp ⊢
      rcases hhit_opp with ⟨e', he'w, he'opp⟩
      exact ⟨e', he'w, mem_union_right _ (mem_biUnion.mpr ⟨mate s, mem_sdiff.mpr ⟨htQ, ht_notQ1⟩, he'opp⟩)⟩
    push Not at hwin
    -- Otherwise, EVERY `s ∈ H` hit by `w` either has `w` disjoint from `mate s`, OR `mate s ∈ Q1`!
    -- Even better: `w` can hit `mate s` for AT MOST ONE `s ∈ H` (or if we pick `rep s` for each `s ∈ H`:
    -- if `w` hits `mate s` (so `mate s ∈ Q1`), pick a second page `t' ∈ STris` avoiding `BQ` on `r`;
    -- Wait: can TWO distinct `s₁, s₂ ∈ H` BOTH have `w` hitting `mate s₁` AND `mate s₂`?
    -- CHECK: if `w` hits `s₁` and `mate s₁`, by `triEdges_subset_of_hits_two`, every edge of `w` is in
    -- `triEdges s₁ ∪ triEdges (mate s₁) ∪ oppEdgePair s₁ (mate s₁) r₁`.
    -- `triEdges s₁` has `O'`-edges in `BPp` (disjoint from `mate s₂`!), `triEdges (mate s₁)` is disjoint
    -- from `mate s₂` (both in `Q`!), and `oppEdgePair` has only 1 edge — wait: could `oppEdgePair` be in `mate s₂`?
    -- NO! If `w` ALSO hits `s₂`, that 3rd edge of `w` is ALREADY in `triEdges s₂ ⊆ BPp`, hence NOT in `mate s₂`!!
    -- SO `w` HITS `mate s` FOR *AT MOST ONE* `s ∈ H`!!
    exfalso
    -- Helper: for any `s ∈ H` with `¬ Disjoint (triEdges w) (triEdges (mate s))`, `s` is UNIQUE in `H`!
    have hhit_mate_unique : ∀ s₁ ∈ H, ∀ s₂ ∈ H,
        ¬ Disjoint (triEdges w) (triEdges (mate s₁)) →
        ¬ Disjoint (triEdges w) (triEdges (mate s₂)) → s₁ = s₂ := by
      intro s₁ hs₁ s₂ hs₂ hwm₁ hwm₂
      by_contra hne
      have hs₁B : s₁ ∈ D.Bstar := (mem_filter.mp (hH_sub_BQ hs₁)).1
      have hs₂B : s₂ ∈ D.Bstar := (mem_filter.mp (hH_sub_BQ hs₂)).1
      have hm₁ := hmate_spec s₁ hs₁
      have hm₂ := hmate_spec s₂ hs₂
      have hm_ne : mate s₁ ≠ mate s₂ := by
        intro hEq
        have hdisj := D.Q_disjoint_Pp_erase hm₁.1 hs₁B hm₁.2 s₂ (mem_erase.mpr ⟨Ne.symm hne, (mem_filter.mp hs₂).1⟩)
        exact hm₂.2 (hEq ▸ hdisj)
      -- Get `r₁` shared by `s₁` and `mate s₁`
      rw [Finset.not_disjoint_iff] at hm₁
      rcases hm₁.2 with ⟨r₁, hr₁m, hr₁s₁⟩
      have hr₁NB : r₁ ∈ D.NBstar := by
        have hEPp : r₁ ∈ D.EPp := mem_biUnion.mpr ⟨s₁, (mem_filter.mp hs₁).1, hr₁s₁⟩
        exact mem_sdiff.mpr ⟨hEPp, fun hO' =>
          Finset.disjoint_left.mp (D.hQ_in_S (mate s₁) hm₁.1).2 hr₁m (mem_inter.mpr ⟨hEPp, hO'⟩)⟩
      have hr₁_not_w : r₁ ∉ triEdges w := fun hm => Finset.disjoint_left.mp hw_disj_NB hm hr₁NB
      have hs₁_ne_m₁ : s₁ ≠ mate s₁ := by
        intro hEq
        have h2 : (triEdges s₁ ∩ D.O').card = 2 := (mem_filter.mp hs₁B).2
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges s₁ ∩ D.O').card)
        exact Finset.disjoint_left.mp (D.hQ_in_S (mate s₁) hm₁.1).2 (hEq ▸ (mem_inter.mp he).1)
          (mem_inter.mpr ⟨mem_biUnion.mpr ⟨s₁, (mem_filter.mp hs₁).1, (mem_inter.mp he).1⟩, (mem_inter.mp he).2⟩)
      have hsub := triEdges_subset_of_hits_two
        (card_eq_three_of_mem_triangles (D.hPp.1 (mem_filter.mp hs₁).1))
        (card_eq_three_of_mem_triangles (D.hQ.1 hm₁.1))
        (card_eq_three_of_mem_triangles hw) hr₁s₁ hr₁m hs₁_ne_m₁ hr₁_not_w (mem_filter.mp hs₁).2 hwm₁
      -- Pick `e₂ ∈ triEdges w ∩ triEdges s₂` and `e₃ ∈ triEdges w ∩ triEdges (mate s₂)`!
      have hws₂ := (mem_filter.mp hs₂).2
      rw [Finset.not_disjoint_iff] at hws₂ hwm₂
      rcases hws₂ with ⟨e₂, he₂w, he₂s₂⟩
      rcases hwm₂ with ⟨e₃, he₃w, he₃m₂⟩
      -- `e₂ ∉ triEdges s₁` (disjoint in Pp) and `e₂ ∉ triEdges (mate s₁)` (disjoint from Pp.erase s₁)!
      have he₂_opp : e₂ ∈ oppEdgePair s₁ (mate s₁) r₁ := by
        have h1 := hsub he₂w
        simp only [mem_union] at h1
        rcases h1 with (h1 | h1) | h1
        · exact absurd he₂s₂ (Finset.disjoint_left.mp (D.hPp.2 (mem_filter.mp hs₁).1 (mem_filter.mp hs₂).1 hne) h1)
        · have hd := D.Q_disjoint_Pp_erase hm₁.1 hs₁B (Finset.not_disjoint_iff.mpr ⟨r₁, hr₁m, hr₁s₁⟩)
            s₂ (mem_erase.mpr ⟨Ne.symm hne, (mem_filter.mp hs₂).1⟩)
          exact absurd he₂s₂ (Finset.disjoint_left.mp hd h1)
        · exact h1
      -- `e₃ ∉ triEdges s₁` (since `mate s₂` is disjoint from `Pp.erase s₂`, which contains `s₁`!)
      -- and `e₃ ∉ triEdges (mate s₁)` (since `mate s₁ ≠ mate s₂` in `Q`)!
      have he₃_opp : e₃ ∈ oppEdgePair s₁ (mate s₁) r₁ := by
        have h1 := hsub he₃w
        simp only [mem_union] at h1
        rcases h1 with (h1 | h1) | h1
        · have hd := D.Q_disjoint_Pp_erase hm₂.1 hs₂B hm₂.2
            s₁ (mem_erase.mpr ⟨hne, (mem_filter.mp hs₁).1⟩)
          exact absurd h1 (Finset.disjoint_left.mp hd he₃m₂)
        · exact absurd he₃m₂ (Finset.disjoint_left.mp (D.hQ.2 hm₁.1 hm₂.1 hm_ne) h1)
        · exact h1
      -- Since `oppEdgePair` has card ≤ 1, `e₂ = e₃`!
      have hcard1 := oppEdgePair_card_le_one s₁ (mate s₁) r₁
      have he23 : e₂ = e₃ := by
        by_contra hne23
        have h2 : ({e₂, e₃} : Finset (Sym2 V)) ⊆ oppEdgePair s₁ (mate s₁) r₁ := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have := card_le_card h2
        rw [card_pair hne23] at this; omega
      -- So `e₂ ∈ triEdges s₂ ∩ triEdges (mate s₂)`, which forces `e₂ ∈ NBstar`, contradicting `hw_disj_NB`!
      subst he23
      have he₂EPp : e₂ ∈ D.EPp := mem_biUnion.mpr ⟨s₂, (mem_filter.mp hs₂).1, he₂s₂⟩
      have he₂NB : e₂ ∈ D.NBstar := mem_sdiff.mpr ⟨he₂EPp, fun hO' =>
        Finset.disjoint_left.mp (D.hQ_in_S (mate s₂) hm₂.1).2 he₃m₂ (mem_inter.mpr ⟨he₂EPp, hO'⟩)⟩
      exact Finset.disjoint_left.mp hw_disj_NB he₂w he₂NB
    -- Now define `rep : Finset V → Finset V` on `H`:
    -- If `w` is disjoint from `mate s`, `rep s := mate s`.
    -- Otherwise (at most ONE `s ∈ H`!), `mate s ∈ Q1`, so pick `t' ∈ STris` avoiding `BQ` on `r_s`!
    have hex_alt : ∀ s ∈ H, ¬ Disjoint (triEdges w) (triEdges (mate s)) →
        ∃ t' ∈ D.STris, Disjoint (triEdges t') D.BQ ∧
          (∀ s' ∈ D.Pp.erase s, Disjoint (triEdges t') (triEdges s')) ∧
          Disjoint (triEdges w) (triEdges t') ∧
          ∀ s₂ ∈ H, s₂ ≠ s → Disjoint (triEdges t') (triEdges (mate s₂)) := by
      intro s hsH hwm
      have hm := hmate_spec s hsH
      have htQ1 : mate s ∈ D.Q1 := by
        by_contra hnot
        exact hwm (hwin s hsH hnot)
      unfold Q1 at htQ1
      classical
      rw [mem_filter] at htQ1
      rcases htQ1.2 with ⟨r, hr, t', ht'S, ht'BQ, hrt'⟩
      have hr_t : r ∈ triEdges (mate s) := (mem_inter.mp hr).1
      have hr_NB : r ∈ D.NBstar := (mem_inter.mp hr).2
      have hsB : s ∈ D.Bstar := (mem_filter.mp (hH_sub_BQ hsH)).1
      -- Show `r ∈ triEdges s`
      have hrs : r ∈ triEdges s := by
        rw [Finset.not_disjoint_iff] at hm
        rcases hm.2 with ⟨r₀, hr₀t, hr₀s⟩
        have hr₀NB : r₀ ∈ D.NBstar := by
          have hEPp : r₀ ∈ D.EPp := mem_biUnion.mpr ⟨s, (mem_filter.mp hsB).1, hr₀s⟩
          exact mem_sdiff.mpr ⟨hEPp, fun hO' =>
            Finset.disjoint_left.mp (D.hQ_in_S (mate s) hm.1).2 hr₀t (mem_inter.mpr ⟨hEPp, hO'⟩)⟩
        obtain ⟨u, _, hu⟩ := D.unique_NBstar_edge_of_Q hm.1
        have heq : r = r₀ := (hu r ⟨hr_t, hr_NB⟩).trans (hu r₀ ⟨hr₀t, hr₀NB⟩).symm
        rwa [heq]
      -- `t' ≠ mate s` (since `mate s` has 2 edges in `BQ`, while `t'` avoids `BQ`), and `t' ≠ s`, `s ≠ mate s`!
      have ht'_ne_m : mate s ≠ t' := by
        intro hEq; subst hEq
        have hprops := D.mem_STris_props ht'S
        have hcard3 := triEdges_card_of_card_three (card_eq_three_of_mem_triangles hprops.1)
        have hsd : (triEdges (mate s) \ D.NBstar).card = 2 := by
          rw [hprops.2.2.2.2.2]; exact hprops.2.2.2.1
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges (mate s) \ D.NBstar).card)
        have heBQ : e ∈ D.BQ := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨mate s, hm.1, (mem_sdiff.mp he).1⟩, (mem_sdiff.mp he).2⟩
        exact Finset.disjoint_left.mp ht'BQ (mem_sdiff.mp he).1 heBQ
      have hs_ne_m : s ≠ mate s := by
        intro hEq
        have h2 : (triEdges s ∩ D.O').card = 2 := (mem_filter.mp hsB).2
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges s ∩ D.O').card)
        exact Finset.disjoint_left.mp (D.hQ_in_S (mate s) hm.1).2 (hEq ▸ (mem_inter.mp he).1)
          (mem_inter.mpr ⟨mem_biUnion.mpr ⟨s, (mem_filter.mp hsB).1, (mem_inter.mp he).1⟩, (mem_inter.mp he).2⟩)
      have hs_ne_t' : s ≠ t' := by
        intro hEq
        have h2 : (triEdges s ∩ D.O').card = 2 := (mem_filter.mp hsB).2
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges s ∩ D.O').card)
        exact Finset.disjoint_left.mp (D.mem_STris_props ht'S).2.2.1 (hEq ▸ (mem_inter.mp he).1)
          (mem_inter.mpr ⟨mem_biUnion.mpr ⟨s, (mem_filter.mp hsB).1, (mem_inter.mp he).1⟩, (mem_inter.mp he).2⟩)
      have hr_not_w : r ∉ triEdges w := fun hmem => Finset.disjoint_left.mp hw_disj_NB hmem hr_NB
      refine ⟨t', ht'S, ht'BQ, D.STris_disjoint_Pp_erase ht'S hsB hr_NB hrt' hrs, ?_, ?_⟩
      · exact disjoint_third_page_of_hits_two
          (card_eq_three_of_mem_triangles (D.hPp.1 (mem_filter.mp hsB).1))
          (card_eq_three_of_mem_triangles (D.hQ.1 hm.1))
          (card_eq_three_of_mem_triangles (D.mem_STris_props ht'S).1)
          (card_eq_three_of_mem_triangles hw)
          hrs hr_t hrt' hs_ne_m hs_ne_t' ht'_ne_m hr_not_w (mem_filter.mp hsH).2 hwm
      · intro s₂ hs₂ hne2
        -- `t'` avoids `BQ ⊇ triEdges (mate s₂) \ NBstar`, and `t'` hits `NBstar` ONLY at `r ∈ triEdges s`,
        -- while `mate s₂` hits `NBstar` ONLY inside `triEdges s₂` (disjoint from `triEdges s`)!
        have hm₂ := hmate_spec s₂ hs₂
        rw [Finset.disjoint_left]
        intro e het' hem₂
        by_cases heNB : e ∈ D.NBstar
        · -- `e` must equal `r`, and also `e` must lie in `triEdges s₂`, impossible!
          have h1 := (D.mem_STris_props ht'S).2.2.2.2.1
          rw [Finset.card_eq_one] at h1
          rcases h1 with ⟨r₀, hr₀⟩
          have he_eq : e = r := by
            have h1' : e ∈ ({r₀} : Finset (Sym2 V)) := hr₀ ▸ mem_inter.mpr ⟨het', heNB⟩
            have h2' : r ∈ ({r₀} : Finset (Sym2 V)) := hr₀ ▸ mem_inter.mpr ⟨hrt', hr_NB⟩
            rw [mem_singleton] at h1' h2'; exact h1'.trans h2'.symm
          subst he_eq
          have hd := D.Q_disjoint_Pp_erase hm₂.1 (mem_filter.mp (hH_sub_BQ hs₂)).1 hm₂.2
            s (mem_erase.mpr ⟨hne2.symm, (mem_filter.mp hsH).1⟩)
          exact Finset.disjoint_left.mp hd hem₂ hrs
        · exact Finset.disjoint_left.mp ht'BQ het'
            (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨mate s₂, hm₂.1, hem₂⟩, heNB⟩)
    let rep : Finset V → Finset V := fun s =>
      if h : s ∈ H ∧ ¬ Disjoint (triEdges w) (triEdges (mate s)) then
        Classical.choose (hex_alt s h.1 h.2)
      else mate s
    have hrep_props : ∀ s ∈ H,
        rep s ∈ D.STris ∧
        (∀ s' ∈ D.Pp.erase s, Disjoint (triEdges (rep s)) (triEdges s')) ∧
        Disjoint (triEdges w) (triEdges (rep s)) := by
      intro s hsH
      dsimp only [rep]
      by_cases hc : ¬ Disjoint (triEdges w) (triEdges (mate s))
      · have hcond : s ∈ H ∧ ¬ Disjoint (triEdges w) (triEdges (mate s)) := ⟨hsH, hc⟩
        rw [dite_eq_left_of_eq_true (eq_true hcond)]
        have hsp := Classical.choose_spec (hex_alt s hsH hc)
        exact ⟨hsp.1, hsp.2.2.1, hsp.2.2.2.1⟩
      · have hcond : ¬ (s ∈ H ∧ ¬ Disjoint (triEdges w) (triEdges (mate s))) := fun h => hc h.2
        rw [dite_eq_right_of_eq_false (eq_false hcond)]
        push Not at hc
        have hm := hmate_spec s hsH
        exact ⟨D.Q_subset_STris hm.1,
          D.Q_disjoint_Pp_erase hm.1 (mem_filter.mp (hH_sub_BQ hsH)).1 hm.2, hc⟩
    have hrep_disj : ∀ s₁ ∈ H, ∀ s₂ ∈ H, s₁ ≠ s₂ →
        Disjoint (triEdges (rep s₁)) (triEdges (rep s₂)) := by
      intro s₁ hs₁ s₂ hs₂ hne
      by_cases hc₁ : ¬ Disjoint (triEdges w) (triEdges (mate s₁))
      · have hc₂ : Disjoint (triEdges w) (triEdges (mate s₂)) := by
          by_contra hnd; exact hne (hhit_mate_unique s₁ hs₁ s₂ hs₂ hc₁ hnd)
        have h1 : s₁ ∈ H ∧ ¬ Disjoint (triEdges w) (triEdges (mate s₁)) := ⟨hs₁, hc₁⟩
        have h2 : ¬ (s₂ ∈ H ∧ ¬ Disjoint (triEdges w) (triEdges (mate s₂))) := fun h => h.2 hc₂
        dsimp only [rep]
        rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)]
        exact (Classical.choose_spec (hex_alt s₁ hs₁ hc₁)).2.2.2.2 s₂ hs₂ hne.symm
      · by_cases hc₂ : ¬ Disjoint (triEdges w) (triEdges (mate s₂))
        · have h1 : ¬ (s₁ ∈ H ∧ ¬ Disjoint (triEdges w) (triEdges (mate s₁))) := fun h => hc₁ h.2
          have h2 : s₂ ∈ H ∧ ¬ Disjoint (triEdges w) (triEdges (mate s₂)) := ⟨hs₂, hc₂⟩
          dsimp only [rep]
          rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
          exact ((Classical.choose_spec (hex_alt s₂ hs₂ hc₂)).2.2.2.2 s₁ hs₁ hne).symm
        · have h1 : ¬ (s₁ ∈ H ∧ ¬ Disjoint (triEdges w) (triEdges (mate s₁))) := fun h => hc₁ h.2
          have h2 : ¬ (s₂ ∈ H ∧ ¬ Disjoint (triEdges w) (triEdges (mate s₂))) := fun h => hc₂ h.2
          dsimp only [rep]
          rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
          have hm₁ := hmate_spec s₁ hs₁
          have hm₂ := hmate_spec s₂ hs₂
          have hne_m : mate s₁ ≠ mate s₂ := by
            intro hEq
            have hd := D.Q_disjoint_Pp_erase hm₁.1 (mem_filter.mp (hH_sub_BQ hs₁)).1 hm₁.2
              s₂ (mem_erase.mpr ⟨Ne.symm hne, (mem_filter.mp hs₂).1⟩)
            exact hm₂.2 (hEq ▸ hd)
          exact D.hQ.2 hm₁.1 hm₂.1 hne_m
    -- Now `Pp_new := insert w ((D.Pp \ H) ∪ H.image rep)` is a packing in `G'` with
    -- `b_new ≥ b` and `m_new = m + 1`, contradicting `D.hPp_max`!!
    let R := H.image rep
    have hrep_inj : ∀ s₁ ∈ H, ∀ s₂ ∈ H, rep s₁ = rep s₂ → s₁ = s₂ := by
      intro s₁ hs₁ s₂ hs₂ heq
      by_contra hne
      have hd := hrep_disj s₁ hs₁ s₂ hs₂ hne
      rw [heq] at hd
      have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles (D.mem_STris_props (hrep_props s₂ hs₂).1).1)
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges (rep s₂)).card)
      exact Finset.disjoint_left.mp hd he he
    have hR_card : R.card = H.card := Finset.card_image_of_injOn fun s₁ hs₁ s₂ hs₂ h => hrep_inj s₁ hs₁ s₂ hs₂ h
    have hR_disj_PpH : ∀ t ∈ R, ∀ s' ∈ D.Pp \ H, Disjoint (triEdges t) (triEdges s') := by
      intro t htR s' hs'
      rw [mem_image] at htR; rcases htR with ⟨s, hsH, rfl⟩
      exact (hrep_props s hsH).2.1 s' (mem_erase.mpr ⟨fun h => (mem_sdiff.mp hs').2 (h ▸ hsH), (mem_sdiff.mp hs').1⟩)
    have hdisj_sets : Disjoint (D.Pp \ H) R := by
      rw [Finset.disjoint_left]
      intro t htPp htR
      have hd := hR_disj_PpH t htR t htPp
      have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles (D.hPp.1 (mem_sdiff.mp htPp).1))
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges t).card)
      exact Finset.disjoint_left.mp hd he he
    have hbase_pack : IsTrianglePacking G ((D.Pp \ H) ∪ R) := by
      refine ⟨union_subset (sdiff_subset.trans D.hPp.1) ?_, ?_⟩
      · intro t ht; rw [mem_image] at ht; rcases ht with ⟨s, hs, rfl⟩
        exact (D.mem_STris_props (hrep_props s hs).1).1
      · rw [coe_union]
        intro x hx y hy hne
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact D.hPp.2 (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 hne
        · exact (hR_disj_PpH y hy x hx).symm
        · exact hR_disj_PpH x hx y hy
        · rw [mem_coe, mem_image] at hx hy
          rcases hx with ⟨s₁, hs₁, rfl⟩; rcases hy with ⟨s₂, hs₂, rfl⟩
          exact hrep_disj s₁ hs₁ s₂ hs₂ (fun h => hne (by rw [h]))
    have hw_disj_base : ∀ x ∈ (D.Pp \ H) ∪ R, Disjoint (triEdges w) (triEdges x) := by
      intro x hx; rw [mem_union] at hx
      rcases hx with hx | hx
      · by_contra hnd; exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, hnd⟩)
      · rw [mem_image] at hx; rcases hx with ⟨s, hsH, rfl⟩; exact (hrep_props s hsH).2.2
    have hw_not_base : w ∉ (D.Pp \ H) ∪ R := by
      intro hm
      have hd := hw_disj_base w hm
      have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles hw)
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges w).card)
      exact Finset.disjoint_left.mp hd he he
    let Pp_new := insert w ((D.Pp \ H) ∪ R)
    have hPp_new_pack := hbase_pack.insert_of_disjoint hw hw_disj_base
    have hPp_new_disjA : ∀ x ∈ Pp_new, Disjoint (triEdges x) D.EA := by
      intro x hx; rw [mem_insert, mem_union] at hx
      rcases hx with rfl | hx | hx
      · exact hEA
      · exact D.hPp_disj_A x (mem_sdiff.mp hx).1
      · rw [mem_image] at hx; rcases hx with ⟨s, hsH, rfl⟩
        exact (D.mem_STris_props (hrep_props s hsH).1).2.1
    -- Every `s ∈ H` is in `Bstar`, AND every `t ∈ R` is in `STris` hence has `(triEdges t ∩ O').card = 2`!
    -- Therefore `B_new.card ≥ (Bstar \ H).card + R.card = Bstar.card`!
    have hB_ge : D.Bstar.card ≤ (Pp_new.filter (fun t => (triEdges t ∩ D.O').card = 2)).card := by
      have hsub : (D.Bstar \ H) ∪ R ⊆ Pp_new.filter (fun t => (triEdges t ∩ D.O').card = 2) := by
        intro x hx; rw [mem_union] at hx; rw [mem_filter]
        rcases hx with hx | hx
        · refine ⟨mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩)),
            (mem_filter.mp (mem_sdiff.mp hx).1).2⟩
        · rw [mem_image] at hx; rcases hx with ⟨s, hsH, rfl⟩
          exact ⟨mem_insert_of_mem (mem_union_right _ (mem_image_of_mem rep hsH)),
            (D.mem_STris_props (hrep_props s hsH).1).2.2.2.1⟩
      have hdisj_BR : Disjoint (D.Bstar \ H) R :=
        hdisj_sets.mono (sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)) (Subset.refl _)
      have hH_sub_B : H ⊆ D.Bstar := hH_sub_BQ.trans (filter_subset _ _)
      have hBsplit : (D.Bstar \ H).card + H.card = D.Bstar.card := by
        have := Finset.card_sdiff_add_card_inter D.Bstar H
        rwa [Finset.inter_eq_right.mpr hH_sub_B] at this
      calc D.Bstar.card = (D.Bstar \ H).card + R.card := by rw [hR_card, hBsplit]
        _ = ((D.Bstar \ H) ∪ R).card := (card_union_of_disjoint hdisj_BR).symm
        _ ≤ _ := card_le_card hsub
    have hm_gt : D.Pp.card < Pp_new.card := by
      have hH_sub_Pp : H ⊆ D.Pp := filter_subset _ _
      have hPsplit : (D.Pp \ H).card + H.card = D.Pp.card := by
        have := Finset.card_sdiff_add_card_inter D.Pp H
        rwa [Finset.inter_eq_right.mpr hH_sub_Pp] at this
      rw [card_insert_of_notMem hw_not_base, card_union_of_disjoint hdisj_sets, hR_card, hPsplit]
      omega
    have hmax := D.hPp_max Pp_new hPp_new_pack hPp_new_disjA
    change (Pp_new.filter (fun t => (triEdges t ∩ D.O').card = 2)).card < D.Bstar.card ∨
      ((Pp_new.filter (fun t => (triEdges t ∩ D.O').card = 2)).card = D.Bstar.card ∧
        Pp_new.card ≤ D.Pp.card) at hmax
    rcases hmax with hlt | ⟨_, hle⟩ <;> omega
  have htau := triangleTransversalNumber_le_of_hits hC3_hits
  omega

end DeterministicBounds

end TwoStageDecomp

end TuzaBound
