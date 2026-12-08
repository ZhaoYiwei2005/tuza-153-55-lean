import TuzaBound.Defs

open Finset

namespace TuzaBound

section Decomposition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A complete two-stage decomposition `(P, A, Pp, Q)` of a finite simple graph `G`:
- `P` is a maximum triangle packing (`|P| = n = ν(G)`), with `O = E(P)`;
- `A` is a maximum packing of type-1 triangles (`|E(t) ∩ O| = 1`), with `|A| = a`, `O' = O \ E(A)`;
- `Pp` is a packing in `G' = G - E(A)` maximizing lexicographically `(b, m)` where
  `b = |B*|` (type-2 triangles in `Pp`) and `m = |Pp|`;
- `Q` is a maximum packing in `S = G' - B(Pp)` (`|Q| = c`). -/
structure TwoStageDecomp (G : SimpleGraph V) where
  P : Finset (Finset V)
  hP : IsTrianglePacking G P
  hP_max : P.card = trianglePackingNumber G
  A : Finset (Finset V)
  hA : IsTrianglePacking G A
  hA_type1 : ∀ t ∈ A, (triEdges t ∩ P.biUnion triEdges).card = 1
  hA_max : ∀ A' : Finset (Finset V), IsTrianglePacking G A' →
    (∀ t ∈ A', (triEdges t ∩ P.biUnion triEdges).card = 1) → A'.card ≤ A.card
  Pp : Finset (Finset V)
  hPp : IsTrianglePacking G Pp
  hPp_disj_A : ∀ t ∈ Pp, Disjoint (triEdges t) (A.biUnion triEdges)
  hPp_max : ∀ Pp' : Finset (Finset V), IsTrianglePacking G Pp' →
    (∀ t ∈ Pp', Disjoint (triEdges t) (A.biUnion triEdges)) →
    (Pp'.filter (fun t => (triEdges t ∩ (P.biUnion triEdges \ A.biUnion triEdges)).card = 2)).card <
      (Pp.filter (fun t => (triEdges t ∩ (P.biUnion triEdges \ A.biUnion triEdges)).card = 2)).card ∨
    ((Pp'.filter (fun t => (triEdges t ∩ (P.biUnion triEdges \ A.biUnion triEdges)).card = 2)).card =
      (Pp.filter (fun t => (triEdges t ∩ (P.biUnion triEdges \ A.biUnion triEdges)).card = 2)).card ∧
      Pp'.card ≤ Pp.card)
  Q : Finset (Finset V)
  hQ : IsTrianglePacking G Q
  hQ_in_S : ∀ t ∈ Q, Disjoint (triEdges t) (A.biUnion triEdges) ∧
    Disjoint (triEdges t) (Pp.biUnion triEdges ∩ (P.biUnion triEdges \ A.biUnion triEdges))
  hQ_max : ∀ Q' : Finset (Finset V), IsTrianglePacking G Q' →
    (∀ t ∈ Q', Disjoint (triEdges t) (A.biUnion triEdges) ∧
      Disjoint (triEdges t) (Pp.biUnion triEdges ∩ (P.biUnion triEdges \ A.biUnion triEdges))) →
    Q'.card ≤ Q.card

namespace TwoStageDecomp

variable {G : SimpleGraph V} (D : TwoStageDecomp G)

def O : Finset (Sym2 V) := D.P.biUnion triEdges
def EA : Finset (Sym2 V) := D.A.biUnion triEdges
def OA : Finset (Sym2 V) := D.EA ∩ D.O
def NA : Finset (Sym2 V) := D.EA \ D.O
def O' : Finset (Sym2 V) := D.O \ D.EA
def EPp : Finset (Sym2 V) := D.Pp.biUnion triEdges
def Bstar : Finset (Finset V) := D.Pp.filter (fun t => (triEdges t ∩ D.O').card = 2)
def T3 : Finset (Finset V) := D.Pp.filter (fun t => (triEdges t ∩ D.O').card ≠ 2)
def BPp : Finset (Sym2 V) := D.EPp ∩ D.O'
def NBstar : Finset (Sym2 V) := D.EPp \ D.O'
def EBstar : Finset (Sym2 V) := D.Bstar.biUnion triEdges
def OBstar : Finset (Sym2 V) := D.EBstar ∩ D.O'
noncomputable def GpTris : Finset (Finset V) :=
  (triangles G).filter (fun t => Disjoint (triEdges t) D.EA)
noncomputable def STris : Finset (Finset V) :=
  (triangles G).filter (fun t => Disjoint (triEdges t) D.EA ∧ Disjoint (triEdges t) D.BPp)
def EQ : Finset (Sym2 V) := D.Q.biUnion triEdges
def RQ : Finset (Sym2 V) := D.EQ ∩ D.NBstar
def BQ : Finset (Sym2 V) := D.EQ \ D.NBstar

/-- `Q1`: triangles `t ∈ Q` whose unique red edge `r ∈ triEdges t ∩ NBstar` lies in some
triangle `t' ∈ S` avoiding `BQ`. -/
noncomputable def Q1 : Finset (Finset V) := by
  classical
  exact D.Q.filter (fun t =>
    ∃ r ∈ triEdges t ∩ D.NBstar, ∃ t' ∈ D.STris, Disjoint (triEdges t') D.BQ ∧ r ∈ triEdges t')

/-- `U`: triangles `t ∈ Q` whose unique red edge `r ∈ triEdges t ∩ NBstar` lies in no
other triangle of `S`. -/
noncomputable def U : Finset (Finset V) := by
  classical
  exact D.Q.filter (fun t =>
    ∀ r ∈ triEdges t ∩ D.NBstar, ∀ t' ∈ D.STris, r ∈ triEdges t' → t' = t)

lemma exists_decomp (G : SimpleGraph V) : Nonempty (TwoStageDecomp G) := by
  classical
  obtain ⟨P, hP, hP_max⟩ := exists_max_trianglePacking G
  let O := P.biUnion triEdges
  let SA := (triangles G).powerset.filter
    (fun A' => IsTrianglePacking G A' ∧ ∀ t ∈ A', (triEdges t ∩ O).card = 1)
  have hSA_ne : SA.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    ⟨empty_subset _, by simp⟩, by simp⟩⟩
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image SA Finset.card hSA_ne
  have hA_prop := (mem_filter.mp hA_mem).2
  let EA := A.biUnion triEdges
  let O' := O \ EA
  let SPp := (triangles G).powerset.filter
    (fun Pp' => IsTrianglePacking G Pp' ∧ ∀ t ∈ Pp', Disjoint (triEdges t) EA)
  have hSPp_ne : SPp.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    ⟨empty_subset _, by simp⟩, by simp⟩⟩
  let score : Finset (Finset V) → ℕ := fun Pp' =>
    (Pp'.filter (fun t => (triEdges t ∩ O').card = 2)).card * ((triangles G).card + 1) + Pp'.card
  obtain ⟨Pp, hPp_mem, hPp_max⟩ := Finset.exists_max_image SPp score hSPp_ne
  have hPp_prop := (mem_filter.mp hPp_mem).2
  let BPp := Pp.biUnion triEdges ∩ O'
  let SQ := (triangles G).powerset.filter
    (fun Q' => IsTrianglePacking G Q' ∧
      ∀ t ∈ Q', Disjoint (triEdges t) EA ∧ Disjoint (triEdges t) BPp)
  have hSQ_ne : SQ.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    ⟨empty_subset _, by simp⟩, by simp⟩⟩
  obtain ⟨Q, hQ_mem, hQ_max⟩ := Finset.exists_max_image SQ Finset.card hSQ_ne
  have hQ_prop := (mem_filter.mp hQ_mem).2
  refine ⟨⟨P, hP, hP_max, A, hA_prop.1, hA_prop.2, ?_, Pp, hPp_prop.1, hPp_prop.2, ?_,
    Q, hQ_prop.1, hQ_prop.2, ?_⟩⟩
  · intro A' hA' ht1
    exact hA_max A' (mem_filter.mpr ⟨mem_powerset.mpr hA'.1, hA', ht1⟩)
  · intro Pp' hPp' hdisj
    have hle := hPp_max Pp' (mem_filter.mpr ⟨mem_powerset.mpr hPp'.1, hPp', hdisj⟩)
    have hcard_le : Pp'.card ≤ (triangles G).card := card_le_card hPp'.1
    have hcard_le2 : Pp.card ≤ (triangles G).card := card_le_card hPp_prop.1.1
    dsimp only [score] at hle
    by_cases hlt :
        (Pp'.filter (fun t => (triEdges t ∩ O').card = 2)).card <
        (Pp.filter (fun t => (triEdges t ∩ O').card = 2)).card
    · exact Or.inl hlt
    · right
      have hge : (Pp.filter (fun t => (triEdges t ∩ O').card = 2)).card ≤
          (Pp'.filter (fun t => (triEdges t ∩ O').card = 2)).card := Nat.le_of_not_lt hlt
      by_cases heq :
          (Pp'.filter (fun t => (triEdges t ∩ O').card = 2)).card =
          (Pp.filter (fun t => (triEdges t ∩ O').card = 2)).card
      · refine ⟨heq, ?_⟩
        rw [heq] at hle
        omega
      · exfalso
        have hgt : (Pp.filter (fun t => (triEdges t ∩ O').card = 2)).card + 1 ≤
            (Pp'.filter (fun t => (triEdges t ∩ O').card = 2)).card := by omega
        nlinarith
  · intro Q' hQ' hQS
    exact hQ_max Q' (mem_filter.mpr ⟨mem_powerset.mpr hQ'.1, hQ', hQS⟩)

/-- Every triangle in `G` shares at least one edge with `O = E(P)` (i.e. `N` is triangle-free). -/
lemma tri_not_disjoint_O {t : Finset V} (ht : t ∈ triangles G) :
    ¬ Disjoint (triEdges t) D.O := by
  intro hdisj
  have ht_not : t ∉ D.P := by
    intro hmem
    have hsub : triEdges t ⊆ D.O := subset_biUnion_of_mem triEdges hmem
    have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles ht)
    have hemp := Finset.disjoint_left.mp hdisj
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges t).card)
    exact hemp he (hsub he)
  have hpack : IsTrianglePacking G (insert t D.P) :=
    D.hP.insert_of_disjoint ht fun s hs =>
      hdisj.mono_right (subset_biUnion_of_mem triEdges hs)
  have hle := card_le_trianglePackingNumber hpack
  rw [card_insert_of_notMem ht_not, ← D.hP_max] at hle
  omega

lemma tri_inter_O_pos {t : Finset V} (ht : t ∈ triangles G) :
    1 ≤ (triEdges t ∩ D.O).card := by
  have h := D.tri_not_disjoint_O ht
  rw [Finset.not_disjoint_iff] at h
  rcases h with ⟨e, het, heO⟩
  exact Finset.one_le_card.mpr ⟨e, mem_inter.mpr ⟨het, heO⟩⟩

lemma tri_inter_O_le_three {t : Finset V} (ht : t ∈ triangles G) :
    (triEdges t ∩ D.O).card ≤ 3 := by
  calc (triEdges t ∩ D.O).card ≤ (triEdges t).card := card_le_card inter_subset_left
    _ = 3 := triEdges_card_of_card_three (card_eq_three_of_mem_triangles ht)

/-- For any triangle `t` edge-disjoint from `E(A)`, its intersection with `O'` equals its
intersection with `O`. -/
lemma tri_inter_O'_eq_O {t : Finset V} (hdisj : Disjoint (triEdges t) D.EA) :
    triEdges t ∩ D.O' = triEdges t ∩ D.O := by
  ext e
  simp only [O', mem_inter, mem_sdiff]
  constructor
  · rintro ⟨ht, hO, _⟩; exact ⟨ht, hO⟩
  · rintro ⟨ht, hO⟩; exact ⟨ht, hO, Finset.disjoint_left.mp hdisj ht⟩

/-- `G' = G - E(A)` contains NO type-1 triangles: every triangle in `G'` has 2 or 3 edges in `O'`. -/
lemma tri_gp_card_inter_O' {t : Finset V} (ht : t ∈ triangles G)
    (hdisj : Disjoint (triEdges t) D.EA) :
    (triEdges t ∩ D.O').card = 2 ∨ (triEdges t ∩ D.O').card = 3 := by
  rw [D.tri_inter_O'_eq_O hdisj]
  have h1 := D.tri_inter_O_pos ht
  have h3 := D.tri_inter_O_le_three ht
  by_cases hEq1 : (triEdges t ∩ D.O).card = 1
  · exfalso
    have ht_not : t ∉ D.A := by
      intro hmem
      have hsub : triEdges t ⊆ D.EA := subset_biUnion_of_mem triEdges hmem
      have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles ht)
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges t).card)
      exact Finset.disjoint_left.mp hdisj he (hsub he)
    have hpack : IsTrianglePacking G (insert t D.A) :=
      D.hA.insert_of_disjoint ht fun s hs =>
        hdisj.mono_right (subset_biUnion_of_mem triEdges hs)
    have hle := D.hA_max (insert t D.A) hpack (by
      intro s hs
      rw [mem_insert] at hs
      rcases hs with rfl | hs
      · exact hEq1
      · exact D.hA_type1 s hs)
    rw [card_insert_of_notMem ht_not] at hle
    omega
  · omega

/-- Every triangle in `Pp` has 2 or 3 edges in `O'`. -/
lemma mem_Pp_card_inter_O' {t : Finset V} (ht : t ∈ D.Pp) :
    (triEdges t ∩ D.O').card = 2 ∨ (triEdges t ∩ D.O').card = 3 :=
  D.tri_gp_card_inter_O' (D.hPp.1 ht) (D.hPp_disj_A t ht)

lemma mem_T3_triEdges_subset_O' {t : Finset V} (ht : t ∈ D.T3) :
    triEdges t ⊆ D.O' := by
  rw [T3, mem_filter] at ht
  have h23 := D.mem_Pp_card_inter_O' ht.1
  have h3 : (triEdges t ∩ D.O').card = 3 := by omega
  have hcard : (triEdges t).card = 3 :=
    triEdges_card_of_card_three (card_eq_three_of_mem_triangles (D.hPp.1 ht.1))
  have heq : triEdges t ∩ D.O' = triEdges t :=
    Finset.eq_of_subset_of_card_le inter_subset_left (by omega)
  intro e he
  rw [← heq] at he
  exact (mem_inter.mp he).2

lemma mem_Bstar_sdiff_O'_card {t : Finset V} (ht : t ∈ D.Bstar) :
    (triEdges t \ D.O').card = 1 := by
  rw [Bstar, mem_filter] at ht
  have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles (D.hPp.1 ht.1))
  have h := Finset.card_sdiff_add_card_inter (triEdges t) D.O'
  omega

/-- `NBstar = EPp \ O'` is precisely the union of the unique non-`O'` edges of `B*`. -/
lemma NBstar_eq_Bstar_sdiff_O' :
    D.NBstar = D.Bstar.biUnion (fun t => triEdges t \ D.O') := by
  ext e
  simp only [NBstar, EPp, mem_sdiff, mem_biUnion, Bstar, mem_filter]
  constructor
  · rintro ⟨⟨t, ht, het⟩, henot⟩
    refine ⟨t, ⟨ht, ?_⟩, het, henot⟩
    rcases D.mem_Pp_card_inter_O' ht with h2 | h3
    · exact h2
    · exfalso
      have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles (D.hPp.1 ht))
      have heq : triEdges t ∩ D.O' = triEdges t :=
        Finset.eq_of_subset_of_card_le inter_subset_left (by omega)
      rw [← heq] at het
      exact henot (mem_inter.mp het).2
  · rintro ⟨t, ⟨ht, _⟩, het, henot⟩
    exact ⟨⟨t, ht, het⟩, henot⟩

/-- Cardinality of `A ∪ Pp` is at most `ν(G) = |P|`. -/
lemma a_add_m_le_n : D.A.card + D.Pp.card ≤ D.P.card := by
  have hdisj : Disjoint D.A D.Pp := by
    rw [Finset.disjoint_left]
    intro t htA htPp
    have hd := D.hPp_disj_A t htPp
    have hsub : triEdges t ⊆ D.EA := subset_biUnion_of_mem triEdges htA
    have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles (D.hA.1 htA))
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges t).card)
    exact Finset.disjoint_left.mp hd he (hsub he)
  have hpack : IsTrianglePacking G (D.A ∪ D.Pp) := by
    refine ⟨union_subset D.hA.1 D.hPp.1, ?_⟩
    rw [coe_union]
    intro t₁ ht₁ t₂ ht₂ hne
    rcases ht₁ with ht₁ | ht₁ <;> rcases ht₂ with ht₂ | ht₂
    · exact D.hA.2 ht₁ ht₂ hne
    · exact (D.hPp_disj_A t₂ ht₂).symm.mono_left (subset_biUnion_of_mem triEdges ht₁)
    · exact (D.hPp_disj_A t₁ ht₁).mono_right (subset_biUnion_of_mem triEdges ht₂)
    · exact D.hPp.2 ht₁ ht₂ hne
  have hle := card_le_trianglePackingNumber hpack
  rw [card_union_of_disjoint hdisj, ← D.hP_max] at hle
  exact hle

lemma O_card : D.O.card = 3 * D.P.card := packing_biUnion_triEdges_card D.hP
lemma EA_card : D.EA.card = 3 * D.A.card := packing_biUnion_triEdges_card D.hA
lemma EPp_card : D.EPp.card = 3 * D.Pp.card := packing_biUnion_triEdges_card D.hPp
lemma EQ_card : D.EQ.card = 3 * D.Q.card := packing_biUnion_triEdges_card D.hQ

lemma OA_card : D.OA.card = D.A.card := by
  have heq : D.OA = D.A.biUnion (fun t => triEdges t ∩ D.O) := by
    ext e; simp only [OA, EA, mem_inter, mem_biUnion]
    exact ⟨fun ⟨⟨t, ht, het⟩, hO⟩ => ⟨t, ht, het, hO⟩, fun ⟨t, ht, het, hO⟩ => ⟨⟨t, ht, het⟩, hO⟩⟩
  rw [heq, card_biUnion]
  · have h1 : ∀ t ∈ D.A, (triEdges t ∩ D.O).card = 1 := fun t ht => D.hA_type1 t ht
    rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]
  · intro t₁ ht₁ t₂ ht₂ hne
    exact (D.hA.2 ht₁ ht₂ hne).mono inter_subset_left inter_subset_left

lemma NA_card : D.NA.card = 2 * D.A.card := by
  have h := Finset.card_sdiff_add_card_inter D.EA D.O
  have h1 := D.EA_card
  have h2 := D.OA_card
  change D.NA.card + D.OA.card = D.EA.card at h
  omega

lemma NBstar_card : D.NBstar.card = D.Bstar.card := by
  rw [D.NBstar_eq_Bstar_sdiff_O', card_biUnion]
  · rw [sum_congr rfl (fun t ht => D.mem_Bstar_sdiff_O'_card ht), sum_const, smul_eq_mul, mul_one]
  · intro t₁ ht₁ t₂ ht₂ hne
    have ht₁' : t₁ ∈ D.Pp := (mem_filter.mp ht₁).1
    have ht₂' : t₂ ∈ D.Pp := (mem_filter.mp ht₂).1
    exact (D.hPp.2 ht₁' ht₂' hne).mono sdiff_subset sdiff_subset

lemma BPp_card : D.BPp.card + D.Bstar.card = 3 * D.Pp.card := by
  have h := Finset.card_sdiff_add_card_inter D.EPp D.O'
  have h1 := D.EPp_card
  have h2 := D.NBstar_card
  change D.NBstar.card + D.BPp.card = D.EPp.card at h
  omega

lemma OBstar_card : D.OBstar.card = 2 * D.Bstar.card := by
  have heq : D.OBstar = D.Bstar.biUnion (fun t => triEdges t ∩ D.O') := by
    ext e; simp only [OBstar, EBstar, mem_inter, mem_biUnion]
    exact ⟨fun ⟨⟨t, ht, het⟩, hO⟩ => ⟨t, ht, het, hO⟩, fun ⟨t, ht, het, hO⟩ => ⟨⟨t, ht, het⟩, hO⟩⟩
  rw [heq, card_biUnion]
  · have h2 : ∀ t ∈ D.Bstar, (triEdges t ∩ D.O').card = 2 := fun t ht => (mem_filter.mp ht).2
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  · intro t₁ ht₁ t₂ ht₂ hne
    exact (D.hPp.2 (mem_filter.mp ht₁).1 (mem_filter.mp ht₂).1 hne).mono
      inter_subset_left inter_subset_left

lemma b_le_m : D.Bstar.card ≤ D.Pp.card := card_le_card (filter_subset _ _)

/-- Every type-2 triangle `w` in `G'` must hit `EBstar = E(B*)`.
Proof: otherwise deleting the `≤ 2` triangles of `T3` hit by `w` and adding `w` strictly
increases `|B*|`. -/
lemma type2_gp_not_disjoint_EBstar {w : Finset V} (hw : w ∈ triangles G)
    (hwA : Disjoint (triEdges w) D.EA) (hw2 : (triEdges w ∩ D.O').card = 2) :
    ¬ Disjoint (triEdges w) D.EBstar := by
  intro hdisj
  let Pp_keep := D.Pp.filter (fun s => Disjoint (triEdges w) (triEdges s))
  have hBsub : D.Bstar ⊆ Pp_keep := by
    intro s hs
    exact mem_filter.mpr ⟨(mem_filter.mp hs).1, hdisj.mono_right (subset_biUnion_of_mem triEdges hs)⟩
  have hw_not : w ∉ Pp_keep := by
    intro hmem
    have hd := (mem_filter.mp hmem).2
    have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles hw)
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges w).card)
    exact Finset.disjoint_left.mp hd he he
  let Pp' := insert w Pp_keep
  have hPp'_pack : IsTrianglePacking G Pp' :=
    (D.hPp.subset (filter_subset _ _)).insert_of_disjoint hw fun s hs => (mem_filter.mp hs).2
  have hPp'_disjA : ∀ s ∈ Pp', Disjoint (triEdges s) D.EA := by
    intro s hs
    rw [mem_insert] at hs
    rcases hs with rfl | hs
    · exact hwA
    · exact D.hPp_disj_A s (mem_filter.mp hs).1
  have hB'_sub : insert w D.Bstar ⊆ Pp'.filter (fun t => (triEdges t ∩ D.O').card = 2) := by
    intro s hs
    rw [mem_insert] at hs
    rcases hs with rfl | hs
    · exact mem_filter.mpr ⟨mem_insert_self _ _, hw2⟩
    · exact mem_filter.mpr ⟨mem_insert_of_mem (hBsub hs), (mem_filter.mp hs).2⟩
  have hw_not_B : w ∉ D.Bstar := fun h => hw_not (hBsub h)
  have hgt : D.Bstar.card < (Pp'.filter (fun t => (triEdges t ∩ D.O').card = 2)).card := by
    calc D.Bstar.card < (insert w D.Bstar).card := by rw [card_insert_of_notMem hw_not_B]; omega
      _ ≤ _ := card_le_card hB'_sub
  have hmax := D.hPp_max Pp' hPp'_pack hPp'_disjA
  change (Pp'.filter (fun t => (triEdges t ∩ D.O').card = 2)).card < D.Bstar.card ∨
    ((Pp'.filter (fun t => (triEdges t ∩ D.O').card = 2)).card = D.Bstar.card ∧
      Pp'.card ≤ D.Pp.card) at hmax
  rcases hmax with hlt | ⟨heq, _⟩ <;> omega

/-- Every triangle `t ∈ S = G' - B(Pp)` is type-2, hits `NBstar` in exactly 1 edge,
and its other 2 edges lie in `O' \ BPp`. -/
lemma mem_STris_props {t : Finset V} (ht : t ∈ D.STris) :
    t ∈ triangles G ∧ Disjoint (triEdges t) D.EA ∧ Disjoint (triEdges t) D.BPp ∧
    (triEdges t ∩ D.O').card = 2 ∧ (triEdges t ∩ D.NBstar).card = 1 ∧
    triEdges t \ D.NBstar = triEdges t ∩ D.O' := by
  rw [STris, mem_filter] at ht
  rcases ht with ⟨htG, htA, htB⟩
  have h23 := D.tri_gp_card_inter_O' htG htA
  have h2 : (triEdges t ∩ D.O').card = 2 := by
    rcases h23 with h2 | h3
    · exact h2
    · exfalso
      -- If `t` were type-3, `triEdges t ⊆ O'`, so `Disjoint (triEdges t) BPp` means `Disjoint (triEdges t) EPp`!
      have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles htG)
      have hsubO' : triEdges t ⊆ D.O' := by
        have heq := Finset.eq_of_subset_of_card_le inter_subset_left (by omega : (triEdges t).card ≤ (triEdges t ∩ D.O').card)
        intro e he; rw [← heq] at he; exact (mem_inter.mp he).2
      have hdisjEPp : Disjoint (triEdges t) D.EPp := by
        rw [Finset.disjoint_left]
        intro e het heEPp
        exact Finset.disjoint_left.mp htB het (mem_inter.mpr ⟨heEPp, hsubO' het⟩)
      have ht_not : t ∉ D.Pp := by
        intro hmem
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges t).card)
        exact Finset.disjoint_left.mp hdisjEPp he (subset_biUnion_of_mem triEdges hmem he)
      have hpack : IsTrianglePacking G (insert t D.Pp) :=
        D.hPp.insert_of_disjoint htG fun s hs =>
          hdisjEPp.mono_right (subset_biUnion_of_mem triEdges hs)
      have hdisjA : ∀ s ∈ insert t D.Pp, Disjoint (triEdges s) D.EA := by
        intro s hs; rw [mem_insert] at hs
        rcases hs with rfl | hs; exact htA; exact D.hPp_disj_A s hs
      have hB_eq : (insert t D.Pp).filter (fun s => (triEdges s ∩ D.O').card = 2) = D.Bstar := by
        ext s; simp only [Bstar, mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hs, h2'⟩; omega; exact ⟨hs, h2'⟩
        · rintro ⟨hs, h2'⟩; exact ⟨Or.inr hs, h2'⟩
      have hmax := D.hPp_max (insert t D.Pp) hpack hdisjA
      change ((insert t D.Pp).filter (fun s => (triEdges s ∩ D.O').card = 2)).card < D.Bstar.card ∨
        (((insert t D.Pp).filter (fun s => (triEdges s ∩ D.O').card = 2)).card = D.Bstar.card ∧
          (insert t D.Pp).card ≤ D.Pp.card) at hmax
      rw [hB_eq, card_insert_of_notMem ht_not] at hmax
      rcases hmax with hlt | ⟨_, hle⟩ <;> omega
  -- Since `t` is type-2 in `G'`, it hits `EBstar`, hence hits `NBstar` (since it avoids `BPp ⊇ OBstar`)!
  have hhitB := D.type2_gp_not_disjoint_EBstar htG htA h2
  rw [Finset.not_disjoint_iff] at hhitB
  rcases hhitB with ⟨r, hrt, hrEB⟩
  have hrNB : r ∈ D.NBstar := by
    have hrEPp : r ∈ D.EPp := by
      rw [EBstar, mem_biUnion] at hrEB
      rcases hrEB with ⟨s, hs, hrs⟩
      exact mem_biUnion.mpr ⟨s, (mem_filter.mp hs).1, hrs⟩
    refine mem_sdiff.mpr ⟨hrEPp, fun hrO' => ?_⟩
    exact Finset.disjoint_left.mp htB hrt (mem_inter.mpr ⟨hrEPp, hrO'⟩)
  -- `triEdges t \ O'` has card 1, and `triEdges t ∩ NBstar ⊆ triEdges t \ O'` is nonempty!
  have hcard3 := triEdges_card_of_card_three (card_eq_three_of_mem_triangles htG)
  have hsdiff1 : (triEdges t \ D.O').card = 1 := by
    have h := Finset.card_sdiff_add_card_inter (triEdges t) D.O'; omega
  have hsub : triEdges t ∩ D.NBstar ⊆ triEdges t \ D.O' := by
    intro e he; rw [mem_inter] at he; exact mem_sdiff.mpr ⟨he.1, (mem_sdiff.mp he.2).2⟩
  have hpos : 1 ≤ (triEdges t ∩ D.NBstar).card := Finset.one_le_card.mpr ⟨r, mem_inter.mpr ⟨hrt, hrNB⟩⟩
  have hle1 : (triEdges t ∩ D.NBstar).card ≤ 1 := by
    calc (triEdges t ∩ D.NBstar).card ≤ (triEdges t \ D.O').card := card_le_card hsub
      _ = 1 := hsdiff1
  have hNB1 : (triEdges t ∩ D.NBstar).card = 1 := by omega
  have heq_sdiff : triEdges t ∩ D.NBstar = triEdges t \ D.O' :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hsdiff_eq : triEdges t \ D.NBstar = triEdges t ∩ D.O' := by
    ext e
    simp only [mem_sdiff, mem_inter]
    constructor
    · rintro ⟨het, henNB⟩
      refine ⟨het, ?_⟩
      by_contra henO'
      have : e ∈ triEdges t \ D.O' := mem_sdiff.mpr ⟨het, henO'⟩
      rw [← heq_sdiff, mem_inter] at this
      exact henNB this.2
    · rintro ⟨het, heO'⟩
      exact ⟨het, fun heNB => (mem_sdiff.mp heNB).2 heO'⟩
  exact ⟨htG, htA, htB, h2, hNB1, hsdiff_eq⟩

lemma Q_subset_STris : D.Q ⊆ D.STris := by
  intro t ht
  exact mem_filter.mpr ⟨D.hQ.1 ht, D.hQ_in_S t ht⟩

lemma RQ_card : D.RQ.card = D.Q.card := by
  have heq : D.RQ = D.Q.biUnion (fun t => triEdges t ∩ D.NBstar) := by
    ext e; simp only [RQ, EQ, mem_inter, mem_biUnion]
    exact ⟨fun ⟨⟨t, ht, het⟩, hN⟩ => ⟨t, ht, het, hN⟩, fun ⟨t, ht, het, hN⟩ => ⟨⟨t, ht, het⟩, hN⟩⟩
  rw [heq, card_biUnion]
  · rw [sum_congr rfl (fun t ht => (D.mem_STris_props (D.Q_subset_STris ht)).2.2.2.2.1),
        sum_const, smul_eq_mul, mul_one]
  · intro t₁ ht₁ t₂ ht₂ hne
    exact (D.hQ.2 ht₁ ht₂ hne).mono inter_subset_left inter_subset_left

lemma BQ_card : D.BQ.card = 2 * D.Q.card := by
  have h := Finset.card_sdiff_add_card_inter D.EQ D.NBstar
  have h1 := D.EQ_card
  have h2 := D.RQ_card
  change D.BQ.card + D.RQ.card = D.EQ.card at h
  omega

lemma h_le_c : D.U.card ≤ D.Q.card := by
  unfold U; classical exact card_le_card (filter_subset _ _)

lemma c_le_b : D.Q.card ≤ D.Bstar.card := by
  rw [← D.RQ_card, ← D.NBstar_card]
  exact card_le_card inter_subset_right

/-- Every triangle `t ∈ A` has a unique `O`-edge `o_t`, which belongs to a unique `s_t ∈ P`.
Moreover, `t ↦ s_t` is INJECTIVE (no two triangles in `A` share the same triangle of `P`,
otherwise replacing `s` by those two triangles gives a packing of size `n + 1`). -/
lemma unique_O_edge_of_A {t : Finset V} (ht : t ∈ D.A) :
    ∃! e : Sym2 V, e ∈ triEdges t ∧ e ∈ D.O := by
  have h1 : (triEdges t ∩ D.O).card = 1 := D.hA_type1 t ht
  rw [Finset.card_eq_one] at h1
  rcases h1 with ⟨e, he⟩
  refine ⟨e, mem_inter.mp (by rw [he]; exact mem_singleton_self e), fun e' he' => ?_⟩
  have : e' ∈ ({e} : Finset (Sym2 V)) := by rw [← he]; exact mem_inter.mpr he'
  exact mem_singleton.mp this

lemma unique_P_of_edge_in_O {e : Sym2 V} (he : e ∈ D.O) :
    ∃! s ∈ D.P, e ∈ triEdges s := by
  rw [O, mem_biUnion] at he
  rcases he with ⟨s, hs, hes⟩
  refine ⟨s, ⟨hs, hes⟩, fun s' ⟨hs', hes'⟩ => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (D.hP.2 hs' hs hne) hes' hes

lemma A_to_P_injective {t₁ t₂ : Finset V} {s : Finset V}
    (ht₁ : t₁ ∈ D.A) (ht₂ : t₂ ∈ D.A) (hs : s ∈ D.P)
    (h1 : ¬ Disjoint (triEdges t₁) (triEdges s))
    (h2 : ¬ Disjoint (triEdges t₂) (triEdges s)) : t₁ = t₂ := by
  by_contra hne
  -- Both `t₁` and `t₂` hit `O` ONLY inside `triEdges s` (since each has only 1 edge in `O`)!
  have hdisj_other : ∀ t ∈ ({t₁, t₂} : Finset (Finset V)), ∀ s' ∈ D.P.erase s,
      Disjoint (triEdges t) (triEdges s') := by
    intro t ht s' hs'
    have hs'_ne : s' ≠ s := (mem_erase.mp hs').1
    have hs'_P : s' ∈ D.P := (mem_erase.mp hs').2
    rw [mem_insert, mem_singleton] at ht
    have hhit : ¬ Disjoint (triEdges t) (triEdges s) := by rcases ht with rfl | rfl <;> assumption
    have htA : t ∈ D.A := by rcases ht with rfl | rfl <;> assumption
    rw [Finset.not_disjoint_iff] at hhit
    rcases hhit with ⟨e₀, he₀t, he₀s⟩
    have he₀O : e₀ ∈ D.O := mem_biUnion.mpr ⟨s, hs, he₀s⟩
    rw [Finset.disjoint_left]
    intro e het hes'
    have heO : e ∈ D.O := mem_biUnion.mpr ⟨s', hs'_P, hes'⟩
    obtain ⟨u, _, hu⟩ := D.unique_O_edge_of_A htA
    have he_eq : e = e₀ := (hu e ⟨het, heO⟩).trans (hu e₀ ⟨he₀t, he₀O⟩).symm
    subst he_eq
    exact Finset.disjoint_left.mp (D.hP.2 hs'_P hs hs'_ne) hes' he₀s
  have ht₁_not : t₁ ∉ D.P.erase s := by
    intro hm; exact absurd (hdisj_other t₁ (mem_insert_self _ _) t₁ hm) (by
      rw [Finset.not_disjoint_iff]
      have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles (D.hA.1 ht₁))
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges t₁).card)
      exact ⟨e, he, he⟩)
  have ht₂_not : t₂ ∉ D.P.erase s := by
    intro hm; exact absurd (hdisj_other t₂ (mem_insert_of_mem (mem_singleton_self _)) t₂ hm) (by
      rw [Finset.not_disjoint_iff]
      have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles (D.hA.1 ht₂))
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges t₂).card)
      exact ⟨e, he, he⟩)
  let Pnew := insert t₁ (insert t₂ (D.P.erase s))
  have hPnew : IsTrianglePacking G Pnew := by
    apply IsTrianglePacking.insert_of_disjoint
    · apply IsTrianglePacking.insert_of_disjoint (D.hP.subset (erase_subset _ _)) (D.hA.1 ht₂)
      intro s' hs'; exact hdisj_other t₂ (mem_insert_of_mem (mem_singleton_self _)) s' hs'
    · exact D.hA.1 ht₁
    · intro s' hs'
      rw [mem_insert] at hs'
      rcases hs' with rfl | hs'
      · exact D.hA.2 ht₁ ht₂ hne
      · exact hdisj_other t₁ (mem_insert_self _ _) s' hs'
  have hle := card_le_trianglePackingNumber hPnew
  have ht₁_not2 : t₁ ∉ insert t₂ (D.P.erase s) := by simp [hne, ht₁_not]
  rw [card_insert_of_notMem ht₁_not2, card_insert_of_notMem ht₂_not,
      card_erase_of_mem hs, ← D.hP_max] at hle
  have hPpos : 1 ≤ D.P.card := Finset.one_le_card.mpr ⟨s, hs⟩
  omega

/-- Every triangle `t ∈ Q` has a unique red edge `r_t ∈ NBstar`, belonging to a unique `s_t ∈ B*`. -/
lemma unique_NBstar_edge_of_Q {t : Finset V} (ht : t ∈ D.Q) :
    ∃! r : Sym2 V, r ∈ triEdges t ∧ r ∈ D.NBstar := by
  have h1 := (D.mem_STris_props (D.Q_subset_STris ht)).2.2.2.2.1
  rw [Finset.card_eq_one] at h1
  rcases h1 with ⟨r, hr⟩
  refine ⟨r, mem_inter.mp (by rw [hr]; exact mem_singleton_self r), fun r' hr' => ?_⟩
  have : r' ∈ ({r} : Finset (Sym2 V)) := by rw [← hr]; exact mem_inter.mpr hr'
  exact mem_singleton.mp this

lemma unique_Bstar_of_edge_in_NBstar {r : Sym2 V} (hr : r ∈ D.NBstar) :
    ∃! s ∈ D.Bstar, r ∈ triEdges s := by
  rw [D.NBstar_eq_Bstar_sdiff_O', mem_biUnion] at hr
  rcases hr with ⟨s, hs, hrs⟩
  refine ⟨s, ⟨hs, (mem_sdiff.mp hrs).1⟩, fun s' ⟨hs', hrs'⟩ => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp
    (D.hPp.2 (mem_filter.mp hs').1 (mem_filter.mp hs).1 hne) hrs' (mem_sdiff.mp hrs).1

/-- For any `t ∈ Q` with unique red edge `r ∈ NBstar` and partner `s ∈ B*`,
`t` is edge-disjoint from every other triangle `s' ∈ Pp.erase s`. -/
lemma Q_disjoint_Pp_erase {t s : Finset V} (ht : t ∈ D.Q) (hs : s ∈ D.Bstar)
    (hr : ¬ Disjoint (triEdges t) (triEdges s)) :
    ∀ s' ∈ D.Pp.erase s, Disjoint (triEdges t) (triEdges s') := by
  intro s' hs'
  have hs'_ne : s' ≠ s := (mem_erase.mp hs').1
  have hs'_Pp : s' ∈ D.Pp := (mem_erase.mp hs').2
  have hprops := D.mem_STris_props (D.Q_subset_STris ht)
  rw [Finset.not_disjoint_iff] at hr
  rcases hr with ⟨r₀, hr₀t, hr₀s⟩
  have hr₀NB : r₀ ∈ D.NBstar := by
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨s, (mem_filter.mp hs).1, hr₀s⟩, fun hO' => ?_⟩
    exact Finset.disjoint_left.mp hprops.2.2.1 hr₀t
      (mem_inter.mpr ⟨mem_biUnion.mpr ⟨s, (mem_filter.mp hs).1, hr₀s⟩, hO'⟩)
  rw [Finset.disjoint_left]
  intro e het hes'
  have heEPp : e ∈ D.EPp := mem_biUnion.mpr ⟨s', hs'_Pp, hes'⟩
  have heNB : e ∈ D.NBstar := by
    refine mem_sdiff.mpr ⟨heEPp, fun hO' => ?_⟩
    exact Finset.disjoint_left.mp hprops.2.2.1 het (mem_inter.mpr ⟨heEPp, hO'⟩)
  obtain ⟨u, _, hu⟩ := D.unique_NBstar_edge_of_Q ht
  have he_eq : e = r₀ := (hu e ⟨het, heNB⟩).trans (hu r₀ ⟨hr₀t, hr₀NB⟩).symm
  subst he_eq
  exact Finset.disjoint_left.mp (D.hPp.2 hs'_Pp (mem_filter.mp hs).1 hs'_ne) hes' hr₀s

/-- Same property for ANY triangle `t' ∈ S = G' - B(Pp)` sharing `r ∈ NBstar` with `s ∈ B*`. -/
lemma STris_disjoint_Pp_erase {t' s : Finset V} {r : Sym2 V}
    (ht' : t' ∈ D.STris) (hs : s ∈ D.Bstar) (hrNB : r ∈ D.NBstar)
    (hrt' : r ∈ triEdges t') (hrs : r ∈ triEdges s) :
    ∀ s' ∈ D.Pp.erase s, Disjoint (triEdges t') (triEdges s') := by
  intro s' hs'
  have hs'_ne : s' ≠ s := (mem_erase.mp hs').1
  have hs'_Pp : s' ∈ D.Pp := (mem_erase.mp hs').2
  have hprops := D.mem_STris_props ht'
  rw [Finset.disjoint_left]
  intro e het' hes'
  have heEPp : e ∈ D.EPp := mem_biUnion.mpr ⟨s', hs'_Pp, hes'⟩
  have heNB : e ∈ D.NBstar := by
    refine mem_sdiff.mpr ⟨heEPp, fun hO' => ?_⟩
    exact Finset.disjoint_left.mp hprops.2.2.1 het' (mem_inter.mpr ⟨heEPp, hO'⟩)
  have h1 := hprops.2.2.2.2.1
  rw [Finset.card_eq_one] at h1
  rcases h1 with ⟨r₀, hr₀⟩
  have he_eq : e = r := by
    have h1' : e ∈ ({r₀} : Finset (Sym2 V)) := by rw [← hr₀]; exact mem_inter.mpr ⟨het', heNB⟩
    have h2' : r ∈ ({r₀} : Finset (Sym2 V)) := by rw [← hr₀]; exact mem_inter.mpr ⟨hrt', hrNB⟩
    rw [mem_singleton] at h1' h2'
    exact h1'.trans h2'.symm
  subst he_eq
  exact Finset.disjoint_left.mp (D.hPp.2 hs'_Pp (mem_filter.mp hs).1 hs'_ne) hes' hrs

end TwoStageDecomp

end Decomposition

end TuzaBound
