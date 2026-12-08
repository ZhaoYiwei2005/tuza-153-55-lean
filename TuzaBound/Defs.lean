import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic

open Finset

namespace TuzaBound

section Basics

variable {V : Type*} [DecidableEq V]

/-- The set of undirected edges (non-diagonal pairs) inside a vertex set `t`. -/
def triEdges (t : Finset V) : Finset (Sym2 V) :=
  t.offDiag.image (fun p => s(p.1, p.2))

lemma mem_triEdges {t : Finset V} {e : Sym2 V} :
    e ∈ triEdges t ↔ ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ e = s(x, y) := by
  simp only [triEdges, mem_image, mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hne⟩, rfl⟩
    exact ⟨x, hx, y, hy, hne, rfl⟩
  · rintro ⟨x, hx, y, hy, hne, rfl⟩
    exact ⟨x, y, ⟨hx, hy, hne⟩, rfl⟩

lemma pair_mem_triEdges {t : Finset V} {x y : V} :
    s(x, y) ∈ triEdges t ↔ x ∈ t ∧ y ∈ t ∧ x ≠ y := by
  rw [mem_triEdges]
  constructor
  · rintro ⟨a, ha, b, hb, hab, h⟩
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, hab.symm⟩
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨x, hx, y, hy, hxy, rfl⟩

lemma not_isDiag_of_mem_triEdges {t : Finset V} {e : Sym2 V} (he : e ∈ triEdges t) :
    ¬ e.IsDiag := by
  rw [mem_triEdges] at he
  rcases he with ⟨x, _, y, _, hne, rfl⟩
  simpa [Sym2.mk_isDiag_iff] using hne

lemma mem_of_mem_of_mem_triEdges {t : Finset V} {e : Sym2 V} {v : V}
    (he : e ∈ triEdges t) (hv : v ∈ e) : v ∈ t := by
  rw [mem_triEdges] at he
  rcases he with ⟨x, hx, y, hy, _, rfl⟩
  rw [Sym2.mem_iff] at hv
  rcases hv with rfl | rfl <;> assumption

lemma triEdges_triple {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    triEdges ({u, v, w} : Finset V) = {s(u, v), s(u, w), s(v, w)} := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [pair_mem_triEdges, mem_insert, mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨ha, hb, hab⟩
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      all_goals try exact absurd rfl hab
      · left; left; exact ⟨rfl, rfl⟩
      · right; left; left; exact ⟨rfl, rfl⟩
      · left; right; exact ⟨rfl, rfl⟩
      · right; right; left; exact ⟨rfl, rfl⟩
      · right; left; right; exact ⟨rfl, rfl⟩
      · right; right; right; exact ⟨rfl, rfl⟩
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
      · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl), huv⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl, huv.symm⟩
      · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl), huw⟩
      · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl, huw.symm⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hvw⟩
      · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hvw.symm⟩

lemma triEdges_card_of_card_three {t : Finset V} (ht : t.card = 3) :
    (triEdges t).card = 3 := by
  rw [Finset.card_eq_three] at ht
  rcases ht with ⟨u, v, w, huv, huw, hvw, rfl⟩
  rw [triEdges_triple huv huw hvw]
  have h1 : s(u, v) ≠ s(u, w) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hvw rfl
    · exact huw rfl
  have h2 : s(u, v) ≠ s(v, w) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨huv', _⟩ | ⟨huw', _⟩
    · exact huv huv'
    · exact huw huw'
  have h3 : s(u, w) ≠ s(v, w) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨huv', _⟩ | ⟨huw', _⟩
    · exact huv huv'
    · exact huw huw'
  rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp [h3]
  · simp [h1, h2]

/-- Given a 3-element vertex set `t` containing a non-diagonal edge `s(u, v)`,
there is a unique third vertex `w` such that `t = {u, v, w}`. -/
lemma exists_third_vertex {t : Finset V} {u v : V}
    (ht : t.card = 3) (he : s(u, v) ∈ triEdges t) :
    ∃ w : V, w ≠ u ∧ w ≠ v ∧ t = {u, v, w} := by
  rw [pair_mem_triEdges] at he
  rcases he with ⟨hu, hv, huv⟩
  have hsub : ({u, v} : Finset V) ⊆ t := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard2 : ({u, v} : Finset V).card = 2 := card_pair huv
  have hsdiff : (t \ {u, v}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, ht, hcard2]
  rw [Finset.card_eq_one] at hsdiff
  rcases hsdiff with ⟨w, hw⟩
  have hw_mem : w ∈ t \ {u, v} := by rw [hw]; exact mem_singleton_self w
  rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hw_mem
  refine ⟨w, hw_mem.2.1, hw_mem.2.2, ?_⟩
  ext x
  by_cases hxu : x = u
  · subst hxu; simp [hu]
  by_cases hxv : x = v
  · subst hxv; simp [hv]
  have hxnot : x ∉ ({u, v} : Finset V) := by simp [hxu, hxv]
  constructor
  · intro hxt
    have : x ∈ t \ {u, v} := mem_sdiff.mpr ⟨hxt, hxnot⟩
    rw [hw, mem_singleton] at this
    simp [this]
  · intro hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hu
    · exact hv
    · exact hw_mem.1

/-- Two 3-element vertex sets sharing two distinct edges must be equal. -/
lemma eq_of_two_mem_triEdges {t₁ t₂ : Finset V} {e₁ e₂ : Sym2 V}
    (ht₁ : t₁.card = 3) (ht₂ : t₂.card = 3)
    (he₁₁ : e₁ ∈ triEdges t₁) (he₁₂ : e₁ ∈ triEdges t₂)
    (he₂₁ : e₂ ∈ triEdges t₁) (he₂₂ : e₂ ∈ triEdges t₂)
    (hne : e₁ ≠ e₂) : t₁ = t₂ := by
  induction e₁ using Sym2.ind with
  | _ u v =>
    rcases exists_third_vertex ht₁ he₁₁ with ⟨w₁, hw₁u, hw₁v, rfl⟩
    rcases exists_third_vertex ht₂ he₁₂ with ⟨w₂, hw₂u, hw₂v, rfl⟩
    have huv : u ≠ v := (pair_mem_triEdges.mp he₁₁).2.2
    rw [triEdges_triple huv hw₁u.symm hw₁v.symm] at he₂₁
    rw [triEdges_triple huv hw₂u.symm hw₂v.symm] at he₂₂
    simp only [mem_insert, mem_singleton] at he₂₁ he₂₂
    rcases he₂₁ with rfl | rfl | rfl
    · exact absurd rfl hne
    · rcases he₂₂ with h | h | h
      · exact absurd h.symm hne
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd rfl hw₁u
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl huv
        · exact absurd rfl hw₁v
    · rcases he₂₂ with h | h | h
      · exact absurd h.symm hne
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl huv
        · exact absurd rfl hw₁u
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd rfl hw₁v

/-- If two triangles share an edge `e = s(u, v)` and another triangle `w` contains
an edge of `t₁` other than `e` and an edge of `t₂` other than `e`, then `w` contains
the opposite edge `s(x, y)`. -/
lemma opp_edge_mem_of_hits_both {t₁ t₂ w : Finset V} {u v x y : V}
    (ht₁ : t₁ = {u, v, x}) (ht₂ : t₂ = {u, v, y})
    (hw : w.card = 3)
    (huv : u ≠ v) (hux : u ≠ x) (hvx : v ≠ x) (huy : u ≠ y) (hvy : v ≠ y) (hxy : x ≠ y)
    (he₁ : ∃ e ∈ triEdges w, e = s(u, x) ∨ e = s(v, x))
    (he₂ : ∃ e ∈ triEdges w, e = s(u, y) ∨ e = s(v, y))
    (hnotuv : s(u, v) ∉ triEdges w) :
    s(x, y) ∈ triEdges w := by
  rcases he₁ with ⟨e₁, he₁w, rfl | rfl⟩ <;> rcases he₂ with ⟨e₂, he₂w, rfl | rfl⟩
  · have hx : x ∈ w := (pair_mem_triEdges.mp he₁w).2.1
    have hy : y ∈ w := (pair_mem_triEdges.mp he₂w).2.1
    exact pair_mem_triEdges.mpr ⟨hx, hy, hxy⟩
  · -- w contains s(u, x) and s(v, y), so {u, v, x, y} ⊆ w, impossible since w.card = 3!
    have hu : u ∈ w := (pair_mem_triEdges.mp he₁w).1
    have hx : x ∈ w := (pair_mem_triEdges.mp he₁w).2.1
    have hv : v ∈ w := (pair_mem_triEdges.mp he₂w).1
    have hy : y ∈ w := (pair_mem_triEdges.mp he₂w).2.1
    have hsub : ({u, v, x, y} : Finset V) ⊆ w := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hc4 : ({u, v, x, y} : Finset V).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hxy]
      · simp [hvx, hvy]
      · simp [huv, hux, huy]
    have := card_le_card hsub
    omega
  · have hv : v ∈ w := (pair_mem_triEdges.mp he₁w).1
    have hx : x ∈ w := (pair_mem_triEdges.mp he₁w).2.1
    have hu : u ∈ w := (pair_mem_triEdges.mp he₂w).1
    have hy : y ∈ w := (pair_mem_triEdges.mp he₂w).2.1
    have hsub : ({u, v, x, y} : Finset V) ⊆ w := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hc4 : ({u, v, x, y} : Finset V).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hxy]
      · simp [hvx, hvy]
      · simp [huv, hux, huy]
    have := card_le_card hsub
    omega
  · have hx : x ∈ w := (pair_mem_triEdges.mp he₁w).2.1
    have hy : y ∈ w := (pair_mem_triEdges.mp he₂w).2.1
    exact pair_mem_triEdges.mpr ⟨hx, hy, hxy⟩

end Basics

section GraphDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite set of triangles (3-cliques) of a simple graph `G`. -/
noncomputable def triangles (G : SimpleGraph V) : Finset (Finset V) :=
  open Classical in G.cliqueFinset 3

/-- The finite set of edges of a simple graph `G`. -/
noncomputable def edges (G : SimpleGraph V) : Finset (Sym2 V) :=
  open Classical in G.edgeFinset

lemma mem_triangles {G : SimpleGraph V} {t : Finset V} :
    t ∈ triangles G ↔ G.IsNClique 3 t := by
  classical
  simp [triangles]

lemma card_eq_three_of_mem_triangles {G : SimpleGraph V} {t : Finset V}
    (ht : t ∈ triangles G) : t.card = 3 := by
  rw [mem_triangles] at ht
  exact ht.card_eq

lemma triEdges_subset_edges {G : SimpleGraph V} {t : Finset V}
    (ht : t ∈ triangles G) : triEdges t ⊆ edges G := by
  classical
  intro e he
  rw [mem_triEdges] at he
  rcases he with ⟨x, hx, y, hy, hne, rfl⟩
  rw [mem_triangles] at ht
  simp only [edges, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact ht.1 hx hy hne

/-- A set `P` of triangles is an edge-disjoint triangle packing in `G`. -/
def IsTrianglePacking (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  P ⊆ triangles G ∧ (P : Set (Finset V)).PairwiseDisjoint triEdges

/-- A set `C` of edges of `G` meets every triangle of `G`. -/
def IsTriangleTransversal (G : SimpleGraph V) (C : Finset (Sym2 V)) : Prop :=
  C ⊆ edges G ∧ ∀ t ∈ triangles G, ¬ Disjoint (triEdges t) C

/-- The triangle packing number `ν(G)`: maximum cardinality of an edge-disjoint triangle packing. -/
noncomputable def trianglePackingNumber (G : SimpleGraph V) : ℕ :=
  open Classical in ((triangles G).powerset.filter (IsTrianglePacking G)).sup Finset.card

/-- The triangle transversal number `τ(G)`: minimum cardinality of a triangle transversal. -/
noncomputable def triangleTransversalNumber (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ C : Finset (Sym2 V), IsTriangleTransversal G C ∧ C.card = k }

lemma exists_max_trianglePacking (G : SimpleGraph V) :
    ∃ P : Finset (Finset V), IsTrianglePacking G P ∧ P.card = trianglePackingNumber G := by
  classical
  let S := (triangles G).powerset.filter (IsTrianglePacking G)
  have hne : S.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), empty_subset _, ?_⟩⟩
    simp
  obtain ⟨P, hPS, hPmax⟩ := Finset.exists_max_image S Finset.card hne
  refine ⟨P, (mem_filter.mp hPS).2, ?_⟩
  have hsup : S.sup Finset.card = P.card := by
    apply le_antisymm
    · exact Finset.sup_le fun Q hQ => hPmax Q hQ
    · exact Finset.le_sup (f := Finset.card) hPS
  exact hsup.symm

lemma card_le_trianglePackingNumber {G : SimpleGraph V}
    {P : Finset (Finset V)} (hP : IsTrianglePacking G P) :
    P.card ≤ trianglePackingNumber G := by
  classical
  have hmem : P ∈ (triangles G).powerset.filter (IsTrianglePacking G) :=
    mem_filter.mpr ⟨mem_powerset.mpr hP.1, hP⟩
  exact Finset.le_sup (f := Finset.card) hmem

lemma triangleTransversalNumber_le_of_isTransversal {G : SimpleGraph V}
    {C : Finset (Sym2 V)} (hC : IsTriangleTransversal G C) :
    triangleTransversalNumber G ≤ C.card := by
  exact Nat.sInf_le ⟨C, hC, rfl⟩

/-- Any edge set `C` (not necessarily a subset of `edges G`) hitting every triangle of `G`
gives an upper bound `τ(G) ≤ C.card` by intersecting with `edges G`. -/
lemma triangleTransversalNumber_le_of_hits {G : SimpleGraph V}
    {C : Finset (Sym2 V)} (hC : ∀ t ∈ triangles G, ¬ Disjoint (triEdges t) C) :
    triangleTransversalNumber G ≤ C.card := by
  have htr : IsTriangleTransversal G (C ∩ edges G) := by
    refine ⟨inter_subset_right, fun t ht => ?_⟩
    have h1 := hC t ht
    rw [Finset.not_disjoint_iff] at h1 ⊢
    rcases h1 with ⟨e, het, heC⟩
    exact ⟨e, het, mem_inter.mpr ⟨heC, triEdges_subset_edges ht het⟩⟩
  exact (triangleTransversalNumber_le_of_isTransversal htr).trans (card_le_card inter_subset_left)

/-- The union of `triEdges` over an edge-disjoint packing `P` has cardinality `3 * P.card`. -/
lemma packing_biUnion_triEdges_card {G : SimpleGraph V}
    {P : Finset (Finset V)} (hP : IsTrianglePacking G P) :
    (P.biUnion triEdges).card = 3 * P.card := by
  rw [card_biUnion hP.2]
  have h3 : ∀ t ∈ P, (triEdges t).card = 3 := fun t ht =>
    triEdges_card_of_card_three (card_eq_three_of_mem_triangles (hP.1 ht))
  rw [sum_congr rfl h3, sum_const, smul_eq_mul, mul_comm]

/-- A subset of a triangle packing is a triangle packing. -/
lemma IsTrianglePacking.subset {G : SimpleGraph V}
    {P Q : Finset (Finset V)} (hP : IsTrianglePacking G P) (hQP : Q ⊆ P) :
    IsTrianglePacking G Q :=
  ⟨hQP.trans hP.1, hP.2.subset hQP⟩

/-- Inserting a triangle edge-disjoint from `P` preserves `IsTrianglePacking`. -/
lemma IsTrianglePacking.insert_of_disjoint {G : SimpleGraph V}
    {P : Finset (Finset V)} {t : Finset V}
    (hP : IsTrianglePacking G P) (ht : t ∈ triangles G)
    (hdisj : ∀ s ∈ P, Disjoint (triEdges t) (triEdges s)) :
    IsTrianglePacking G (insert t P) := by
  refine ⟨insert_subset ht hP.1, ?_⟩
  rw [coe_insert]
  exact hP.2.insert fun s hs _ => hdisj s hs

end GraphDefs

end TuzaBound
