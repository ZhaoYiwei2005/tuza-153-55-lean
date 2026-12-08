import TuzaBound.BooleanCounting
import TuzaBound.DeterministicBounds

open Finset

namespace TuzaBound

namespace TwoStageDecomp

section RandomCutBound

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (D : TwoStageDecomp G)

/-- Double-counting over `σ : V → Bool`: the sum of `#(E.filter (isMono σ))` over all 2-colorings
equals `E.card * |V → Bool| / 2`. -/
lemma sum_card_filter_isMono (E : Finset (Sym2 V)) (hnd : ∀ e ∈ E, ¬ e.IsDiag) :
    2 * ∑ σ : V → Bool, (E.filter (fun e => isMono σ e = true)).card =
      E.card * Fintype.card (V → Bool) := by
  have hswap : ∑ σ : V → Bool, (E.filter (fun e => isMono σ e = true)).card =
      ∑ e ∈ E, (Finset.univ.filter (fun σ : V → Bool => isMono σ e = true)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap, Finset.mul_sum, Finset.sum_congr rfl (fun e he => card_filter_isMono (hnd e he))]
  simp

/-- Double-counting over `σ : V → Bool`: the sum of `#(E.filter (isCross σ))` over all 2-colorings
equals `E.card * |V → Bool| / 2`. -/
lemma sum_card_filter_isCross (E : Finset (Sym2 V)) (hnd : ∀ e ∈ E, ¬ e.IsDiag) :
    2 * ∑ σ : V → Bool, (E.filter (fun e => isCross σ e = true)).card =
      E.card * Fintype.card (V → Bool) := by
  have hswap : ∑ σ : V → Bool, (E.filter (fun e => isCross σ e = true)).card =
      ∑ e ∈ E, (Finset.univ.filter (fun σ : V → Bool => isCross σ e = true)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap, Finset.mul_sum, Finset.sum_congr rfl (fun e he => card_filter_isCross (hnd e he))]
  simp

/-- Every edge of `D.O` is non-diagonal. -/
lemma O_not_isDiag {e : Sym2 V} (he : e ∈ D.O) : ¬ e.IsDiag := by
  rw [O, mem_biUnion] at he; rcases he with ⟨t, _, het⟩
  exact not_isDiag_of_mem_triEdges het

/-- Every edge of `D.EA` is non-diagonal. -/
lemma EA_not_isDiag {e : Sym2 V} (he : e ∈ D.EA) : ¬ e.IsDiag := by
  rw [EA, mem_biUnion] at he; rcases he with ⟨t, _, het⟩
  exact not_isDiag_of_mem_triEdges het

/-- Every edge of `D.EPp` is non-diagonal. -/
lemma EPp_not_isDiag {e : Sym2 V} (he : e ∈ D.EPp) : ¬ e.IsDiag := by
  rw [EPp, mem_biUnion] at he; rcases he with ⟨t, _, het⟩
  exact not_isDiag_of_mem_triEdges het

/-- If a triangle `w = {a, b, c}` has all edges in `O` (type-3), then `w` hits `O_mono σ`. -/
lemma type3_hits_O_mono (σ : V → Bool) {w : Finset V} (hw : w ∈ triangles G)
    (hw3 : (triEdges w ∩ D.O).card = 3) :
    ¬ Disjoint (triEdges w) (D.O.filter (fun e => isMono σ e = true)) := by
  have hcard3 := triEdges_card_of_card_three (card_eq_three_of_mem_triangles hw)
  have hsubO : triEdges w ⊆ D.O := by
    have heq := Finset.eq_of_subset_of_card_le inter_subset_left (by omega : (triEdges w).card ≤ (triEdges w ∩ D.O).card)
    intro e he; rw [← heq] at he; exact (mem_inter.mp he).2
  have hw_card := card_eq_three_of_mem_triangles hw
  rw [Finset.card_eq_three] at hw_card
  rcases hw_card with ⟨a, b, c, hab, hac, hbc, rfl⟩
  rw [Finset.not_disjoint_iff]
  have hnot := not_all_cross σ a b c
  by_cases h1 : σ a = σ b
  · refine ⟨s(a, b), pair_mem_triEdges.mpr ⟨by simp, by simp, hab⟩,
      mem_filter.mpr ⟨hsubO (pair_mem_triEdges.mpr ⟨by simp, by simp, hab⟩), by simp [h1]⟩⟩
  by_cases h2 : σ a = σ c
  · refine ⟨s(a, c), pair_mem_triEdges.mpr ⟨by simp, by simp, hac⟩,
      mem_filter.mpr ⟨hsubO (pair_mem_triEdges.mpr ⟨by simp, by simp, hac⟩), by simp [h2]⟩⟩
  by_cases h3 : σ b = σ c
  · refine ⟨s(b, c), pair_mem_triEdges.mpr ⟨by simp, by simp, hbc⟩,
      mem_filter.mpr ⟨hsubO (pair_mem_triEdges.mpr ⟨by simp, by simp, hbc⟩), by simp [h3]⟩⟩
  exact absurd ⟨h1, h2, h3⟩ hnot

lemma bool_eq_of_ne_ne {a b c : Bool} (h1 : a ≠ b) (h2 : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- If a type-2 triangle `w` avoids `O_mono σ`, then BOTH its `O`-edges are crossing and its
unique non-`O` edge is MONOCHROMATIC! -/
lemma type2_nonO_edge_isMono (σ : V → Bool) {w : Finset V} (hw : w ∈ triangles G)
    (hw2 : (triEdges w ∩ D.O).card = 2)
    (hdisj : Disjoint (triEdges w) (D.O.filter (fun e => isMono σ e = true)))
    {r : Sym2 V} (hrw : r ∈ triEdges w) (hrnotO : r ∉ D.O) :
    isMono σ r = true := by
  induction r using Sym2.ind with
  | _ u v =>
    rcases exists_third_vertex (card_eq_three_of_mem_triangles hw) hrw with ⟨x, hxu, hxv, rfl⟩
    have huv : u ≠ v := (pair_mem_triEdges.mp hrw).2.2
    have htri := triEdges_triple huv hxu.symm hxv.symm
    have hsdiff1 : (triEdges ({u, v, x} : Finset V) \ D.O).card = 1 := by
      have hcard3 := triEdges_card_of_card_three (card_eq_three_of_mem_triangles hw)
      have := Finset.card_sdiff_add_card_inter (triEdges ({u, v, x} : Finset V)) D.O
      omega
    have hsdiff_eq : triEdges ({u, v, x} : Finset V) \ D.O = {s(u, v)} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · rw [Finset.singleton_subset_iff]; exact mem_sdiff.mpr ⟨hrw, hrnotO⟩
      · rw [card_singleton]; exact hsdiff1.le
    have hux_O : s(u, x) ∈ D.O := by
      by_contra hnot
      have hm : s(u, x) ∈ triEdges ({u, v, x} : Finset V) \ D.O :=
        mem_sdiff.mpr ⟨by rw [htri]; simp, hnot⟩
      rw [hsdiff_eq, mem_singleton, Sym2.eq_iff] at hm
      rcases hm with ⟨_, hxv'⟩ | ⟨_, hxu'⟩
      · exact hxv hxv'
      · exact hxu hxu'
    have hvx_O : s(v, x) ∈ D.O := by
      by_contra hnot
      have hm : s(v, x) ∈ triEdges ({u, v, x} : Finset V) \ D.O :=
        mem_sdiff.mpr ⟨by rw [htri]; simp, hnot⟩
      rw [hsdiff_eq, mem_singleton, Sym2.eq_iff] at hm
      rcases hm with ⟨huv', _⟩ | ⟨_, hxu'⟩
      · exact huv huv'.symm
      · exact hxu hxu'
    have hux_cross : σ u ≠ σ x := by
      intro heq
      exact Finset.disjoint_left.mp hdisj (by rw [htri]; simp)
        (mem_filter.mpr ⟨hux_O, by simp [heq]⟩)
    have hvx_cross : σ v ≠ σ x := by
      intro heq
      exact Finset.disjoint_left.mp hdisj (by rw [htri]; simp)
        (mem_filter.mpr ⟨hvx_O, by simp [heq]⟩)
    rw [isMono_iff]
    exact bool_eq_of_ne_ne hux_cross.symm hvx_cross.symm

-- =========================================================================
-- THE 10-LINE PRIVATE-BOOK THEOREM (a_i2 = 2.00)
-- =========================================================================

/-- **Private-Book Theorem (`a_i2 = 2.00`)**:
For each `t ∈ A`, there exists a coloring-dependent edge subset `F : (V → Bool) → Finset (Sym2 V)`
with average cardinality `≤ 1/2` (`8 * ∑ σ, (F σ).card ≤ 4 * |V → Bool|`) that hits EVERY
private type-1 triangle of `t` surviving `O_mono σ ∪ OA_cross σ ∪ NA_mono σ`! -/
lemma exists_private_book_cover (t : Finset V) (ht : t ∈ D.A) :
    ∃ F : (V → Bool) → Finset (Sym2 V),
      (8 * ∑ σ : V → Bool, (F σ).card ≤ 4 * Fintype.card (V → Bool)) ∧
      (∀ (σ : V → Bool) (w : Finset V), w ∈ triangles G →
        (triEdges w ∩ D.O).card = 1 →
        Disjoint (triEdges w ∩ D.O) D.EA →
        Disjoint (triEdges w \ (triEdges t \ D.O)) D.EA →
        ¬ Disjoint (triEdges w) (triEdges t \ D.O) →
        Disjoint (triEdges w) (D.O.filter (fun e => isMono σ e = true)) →
        Disjoint (triEdges w) (D.OA.filter (fun e => isCross σ e = true)) →
        Disjoint (triEdges w) (D.NA.filter (fun e => isMono σ e = true)) →
        ¬ Disjoint (triEdges w) (F σ)) := by
  classical
  -- Extract unique `O`-edge `o = s(u, v)` of `t` and third vertex `x` so `t = {u, v, x}`
  obtain ⟨o, ⟨hot, hoO⟩, ho_uniq⟩ := D.unique_O_edge_of_A ht
  induction o using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := (pair_mem_triEdges.mp hot).2.2
    rcases exists_third_vertex (card_eq_three_of_mem_triangles (D.hA.1 ht)) hot with ⟨x, hxu, hxv, ht_eq⟩
    have hux : u ≠ x := hxu.symm
    have hvx : v ≠ x := hxv.symm
    have htri_t : triEdges t = {s(u, v), s(u, x), s(v, x)} := by
      rw [ht_eq, triEdges_triple huv hux hvx]
    have hux_notO : s(u, x) ∉ D.O := by
      intro hO
      have heq := ho_uniq s(u, x) ⟨by rw [htri_t]; simp, hO⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hxv'⟩ | ⟨huv', hxu'⟩
      · exact hxv hxv'
      · exact hxu hxu'
    have hvx_notO : s(v, x) ∉ D.O := by
      intro hO
      have heq := ho_uniq s(v, x) ⟨by rw [htri_t]; simp, hO⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨huv', _⟩ | ⟨_, hxu'⟩
      · exact huv huv'.symm
      · exact hxu hxu'
    have hsdiff_t : triEdges t \ D.O = {s(u, x), s(v, x)} := by
      ext e
      simp only [mem_sdiff, htri_t, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hnotO⟩
        · exact absurd hoO hnotO
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hux_notO⟩
        · exact ⟨Or.inr (Or.inr rfl), hvx_notO⟩
    have hux_NA : s(u, x) ∈ D.NA :=
      mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨t, ht, by rw [htri_t]; simp⟩, hux_notO⟩
    have hvx_NA : s(v, x) ∈ D.NA :=
      mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨t, ht, by rw [htri_t]; simp⟩, hvx_notO⟩
    -- Define the private type-1 triangles of `t` on `s(u, x)` and on `s(v, x)`
    let isPriv (w : Finset V) : Prop :=
      w ∈ triangles G ∧ (triEdges w ∩ D.O).card = 1 ∧
      Disjoint (triEdges w ∩ D.O) D.EA ∧
      Disjoint (triEdges w \ (triEdges t \ D.O)) D.EA
    let priv1 := (triangles G).filter (fun w => isPriv w ∧ s(u, x) ∈ triEdges w)
    let priv2 := (triangles G).filter (fun w => isPriv w ∧ s(v, x) ∈ triEdges w)
    -- Every `w` in `priv1 ∪ priv2` is edge-disjoint from every `t' ∈ D.A.erase t`!
    have hpriv_disj_A : ∀ w, isPriv w → ∀ t' ∈ D.A.erase t, Disjoint (triEdges w) (triEdges t') := by
      intro w hw t' ht'
      have ht'_ne : t' ≠ t := (mem_erase.mp ht').1
      have ht'_A : t' ∈ D.A := (mem_erase.mp ht').2
      rw [Finset.disjoint_left]
      intro e hew het'
      have heEA : e ∈ D.EA := mem_biUnion.mpr ⟨t', ht'_A, het'⟩
      by_cases he_in : e ∈ triEdges t \ D.O
      · exact Finset.disjoint_left.mp (D.hA.2 ht'_A ht ht'_ne) het' (mem_sdiff.mp he_in).1
      · exact Finset.disjoint_left.mp hw.2.2.2 (mem_sdiff.mpr ⟨hew, he_in⟩) heEA
    -- By maximality of `A`, NO `w₁ ∈ priv1` and `w₂ ∈ priv2` can be edge-disjoint!
    have hpriv_intersect : ∀ w₁ ∈ priv1, ∀ w₂ ∈ priv2, ¬ Disjoint (triEdges w₁) (triEdges w₂) := by
      intro w₁ hw₁ w₂ hw₂ hdisj
      have hp₁ := (mem_filter.mp hw₁).2
      have hp₂ := (mem_filter.mp hw₂).2
      have hw₁_not : w₁ ∉ D.A.erase t := by
        intro hm
        have hd := hpriv_disj_A w₁ hp₁.1 w₁ hm
        have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles hp₁.1.1)
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges w₁).card)
        exact Finset.disjoint_left.mp hd he he
      have hw₂_not : w₂ ∉ D.A.erase t := by
        intro hm
        have hd := hpriv_disj_A w₂ hp₂.1 w₂ hm
        have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles hp₂.1.1)
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges w₂).card)
        exact Finset.disjoint_left.mp hd he he
      have hw₁_ne_w₂ : w₁ ≠ w₂ := by
        intro hEq; subst hEq
        have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles hp₁.1.1)
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges w₁).card)
        exact Finset.disjoint_left.mp hdisj he he
      let Anew := insert w₁ (insert w₂ (D.A.erase t))
      have hAnew_pack : IsTrianglePacking G Anew := by
        apply IsTrianglePacking.insert_of_disjoint
        · exact (D.hA.subset (erase_subset _ _)).insert_of_disjoint hp₂.1.1
            (hpriv_disj_A w₂ hp₂.1)
        · exact hp₁.1.1
        · intro s hs; rw [mem_insert] at hs
          rcases hs with rfl | hs
          · exact hdisj
          · exact hpriv_disj_A w₁ hp₁.1 s hs
      have hAnew_t1 : ∀ s ∈ Anew, (triEdges s ∩ D.O).card = 1 := by
        intro s hs; rw [mem_insert, mem_insert] at hs
        rcases hs with rfl | rfl | hs
        · exact hp₁.1.2.1
        · exact hp₂.1.2.1
        · exact D.hA_type1 s (mem_erase.mp hs).2
      have hle := D.hA_max Anew hAnew_pack hAnew_t1
      have hw₁_not2 : w₁ ∉ insert w₂ (D.A.erase t) := by simp [hw₁_ne_w₂, hw₁_not]
      rw [card_insert_of_notMem hw₁_not2, card_insert_of_notMem hw₂_not, card_erase_of_mem ht] at hle
      have hApos : 1 ≤ D.A.card := Finset.one_le_card.mpr ⟨t, ht⟩
      omega
    -- Also note NO `w ∈ priv1 ∪ priv2` can equal `t` (since `w`'s `O`-edge avoids `EA`, while `t`'s `O`-edge is in `EA`)!
    have hpriv_ne_t : ∀ w, isPriv w → w ≠ t := by
      intro w hw hEq; subst hEq
      exact Finset.disjoint_left.mp hw.2.2.1 (mem_inter.mpr ⟨hot, hoO⟩)
        (mem_biUnion.mpr ⟨w, ht, hot⟩)
    -- NOW CASE SPLIT: Case 1a (`priv2 = ∅`), Case 1b (`priv1 = ∅`), Case 2 (both nonempty)!
    by_cases hp2_empty : priv2 = ∅
    · -- CASE 1a: every surviving private triangle of `t` uses `s(u, x)` (which is crossing)!
      refine ⟨fun σ => if isCross σ s(u, x) = true then {s(u, x)} else ∅, ?_, ?_⟩
      · have hsum : ∑ σ : V → Bool, (if isCross σ s(u, x) = true then ({s(u, x)} : Finset (Sym2 V)) else ∅).card =
            (Finset.univ.filter (fun σ : V → Bool => isCross σ s(u, x) = true)).card := by
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl; intro σ _
          split_ifs <;> simp
        rw [hsum]
        have hhalf := card_filter_isCross (e := s(u, x)) (by simpa [Sym2.mk_isDiag_iff] using hux)
        omega
      · intro σ w hwG hw1 hwO hwRest hhit hOmono _ hNAmono
        have hpriv_w : isPriv w := ⟨hwG, hw1, hwO, hwRest⟩
        rw [Finset.not_disjoint_iff] at hhit
        rcases hhit with ⟨r, hrw, hrt⟩
        rw [hsdiff_t, mem_insert, mem_singleton] at hrt
        have hux_w : s(u, x) ∈ triEdges w := by
          rcases hrt with rfl | rfl
          · exact hrw
          · exfalso
            have hm : w ∈ priv2 := mem_filter.mpr ⟨hwG, hpriv_w, hrw⟩
            rw [hp2_empty] at hm; exact Finset.notMem_empty w hm
        have hux_cross : isCross σ s(u, x) = true := by
          rw [isCross_iff]
          intro heq
          exact Finset.disjoint_left.mp hNAmono hux_w (mem_filter.mpr ⟨hux_NA, by simp [heq]⟩)
        dsimp only
        simp only [hux_cross, ↓reduceIte]
        exact Finset.not_disjoint_iff.mpr ⟨s(u, x), hux_w, mem_singleton_self _⟩
    · by_cases hp1_empty : priv1 = ∅
      · -- CASE 1b: every surviving private triangle of `t` uses `s(v, x)` (which is crossing)!
        refine ⟨fun σ => if isCross σ s(v, x) = true then {s(v, x)} else ∅, ?_, ?_⟩
        · have hsum : ∑ σ : V → Bool, (if isCross σ s(v, x) = true then ({s(v, x)} : Finset (Sym2 V)) else ∅).card =
              (Finset.univ.filter (fun σ : V → Bool => isCross σ s(v, x) = true)).card := by
            rw [Finset.card_filter]
            apply Finset.sum_congr rfl; intro σ _
            split_ifs <;> simp
          rw [hsum]
          have hhalf := card_filter_isCross (e := s(v, x)) (by simpa [Sym2.mk_isDiag_iff] using hvx)
          omega
        · intro σ w hwG hw1 hwO hwRest hhit hOmono _ hNAmono
          have hpriv_w : isPriv w := ⟨hwG, hw1, hwO, hwRest⟩
          rw [Finset.not_disjoint_iff] at hhit
          rcases hhit with ⟨r, hrw, hrt⟩
          rw [hsdiff_t, mem_insert, mem_singleton] at hrt
          have hvx_w : s(v, x) ∈ triEdges w := by
            rcases hrt with rfl | rfl
            · exfalso
              have hm : w ∈ priv1 := mem_filter.mpr ⟨hwG, hpriv_w, hrw⟩
              rw [hp1_empty] at hm; exact Finset.notMem_empty w hm
            · exact hrw
          have hvx_cross : isCross σ s(v, x) = true := by
            rw [isCross_iff]
            intro heq
            exact Finset.disjoint_left.mp hNAmono hvx_w (mem_filter.mpr ⟨hvx_NA, by simp [heq]⟩)
          dsimp only
          simp only [hvx_cross, ↓reduceIte]
          exact Finset.not_disjoint_iff.mpr ⟨s(v, x), hvx_w, mem_singleton_self _⟩
      · -- CASE 2: BOTH `priv1` and `priv2` are nonempty!
        obtain ⟨w₁, hw₁⟩ := Finset.nonempty_iff_ne_empty.mpr hp1_empty
        obtain ⟨w₂, hw₂⟩ := Finset.nonempty_iff_ne_empty.mpr hp2_empty
        have hp₁ := (mem_filter.mp hw₁).2
        have hp₂ := (mem_filter.mp hw₂).2
        rcases exists_third_vertex (card_eq_three_of_mem_triangles hp₁.1.1) hp₁.2 with ⟨y, hyu, hyx, hw₁_eq⟩
        rcases exists_third_vertex (card_eq_three_of_mem_triangles hp₂.1.1) hp₂.2 with ⟨z, hzv, hzx, hw₂_eq⟩
        -- Helper: if `{u, x, a}` and `{v, x, b}` share an edge with `a ∉ {u,v,x}` and `b ∉ {u,v,x}`, then `a = b`.
        have hshared_eq : ∀ {a b : V}, a ≠ u → a ≠ v → a ≠ x → b ≠ u → b ≠ v → b ≠ x →
            ¬ Disjoint (triEdges ({u, x, a} : Finset V)) (triEdges ({v, x, b} : Finset V)) → a = b := by
          intro a b hau hav hax hbu hbv hbx hhit
          rw [Finset.not_disjoint_iff] at hhit
          rcases hhit with ⟨e, he₁, he₂⟩
          rw [triEdges_triple hux hau.symm hax.symm] at he₁
          rw [triEdges_triple hvx hbv.symm hbx.symm] at he₂
          simp only [mem_insert, mem_singleton] at he₁ he₂
          rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with h | h | h <;>
            rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          all_goals grind
        -- `y ≠ v` (else `w₁ = {u, x, v} = t`, impossible!) and `z ≠ u` (else `w₂ = {v, x, u} = t`, impossible!)
        have hyv : y ≠ v := by
          intro hEq; subst hEq
          apply hpriv_ne_t w₁ hp₁.1
          rw [hw₁_eq, ht_eq]; ext a; simp [or_comm]
        have hzu : z ≠ u := by
          intro hEq; subst hEq
          apply hpriv_ne_t w₂ hp₂.1
          rw [hw₂_eq, ht_eq]; ext a; simp [or_comm, or_left_comm]
        -- Since `w₁` and `w₂` share an edge, we MUST have `y = z`!
        have hy_eq_z : y = z :=
          hshared_eq hyu hyv hyx hzu hzv hzx (by rw [← hw₁_eq, ← hw₂_eq]; exact hpriv_intersect w₁ hw₁ w₂ hw₂)
        subst hy_eq_z
        -- Furthermore, EVERY `w ∈ priv1` equals `{u, x, y}` and EVERY `w ∈ priv2` equals `{v, x, y}`!
        have hall_priv1 : ∀ w ∈ priv1, w = {u, x, y} := by
          intro w hw
          have hp := (mem_filter.mp hw).2
          rcases exists_third_vertex (card_eq_three_of_mem_triangles hp.1.1) hp.2 with ⟨y', hy'u, hy'x, hw_eq⟩
          have hy'v : y' ≠ v := by
            intro hEq; subst hEq; apply hpriv_ne_t w hp.1
            rw [hw_eq, ht_eq]; ext a; simp [or_comm]
          have hy'_eq : y' = y :=
            hshared_eq hy'u hy'v hy'x hzu hyv hyx (by rw [← hw_eq, ← hw₂_eq]; exact hpriv_intersect w hw w₂ hw₂)
          rw [hw_eq, hy'_eq]
        have hall_priv2 : ∀ w ∈ priv2, w = {v, x, y} := by
          intro w hw
          have hp := (mem_filter.mp hw).2
          rcases exists_third_vertex (card_eq_three_of_mem_triangles hp.1.1) hp.2 with ⟨z', hz'v, hz'x, hw_eq⟩
          have hz'u : z' ≠ u := by
            intro hEq; subst hEq; apply hpriv_ne_t w hp.1
            rw [hw_eq, ht_eq]; ext a; simp [or_comm, or_left_comm]
          have hz'_eq : z' = y :=
            (hshared_eq hyu hyv hyx hz'u hz'v hz'x (by rw [← hw₁_eq, ← hw_eq]; exact hpriv_intersect w₁ hw₁ w hw)).symm
          rw [hw_eq, hz'_eq]
        -- Now split on whether the shared edge `s(x, y)` lies in `D.O` (Subcase 2a vs 2b)!
        by_cases hxy_O : s(x, y) ∈ D.O
        · -- SUBCASE 2a: `s(x, y) ∈ D.O`! Cover with `s(x, y)` whenever `σ x ≠ σ y ∧ (σ u = σ y ∨ σ v = σ y)`.
          refine ⟨fun σ => if decide (σ x ≠ σ y ∧ (σ u = σ y ∨ σ v = σ y)) = true then {s(x, y)} else ∅, ?_, ?_⟩
          · have hsum : ∑ σ : V → Bool,
                (if decide (σ x ≠ σ y ∧ (σ u = σ y ∨ σ v = σ y)) = true then ({s(x, y)} : Finset (Sym2 V)) else ∅).card =
                (Finset.univ.filter (fun σ : V → Bool =>
                  decide (σ x ≠ σ y ∧ (σ u = σ y ∨ σ v = σ y)) = true)).card := by
              rw [Finset.card_filter]
              apply Finset.sum_congr rfl; intro σ _; split_ifs <;> simp
            rw [hsum, card_filter_opp_ne huv hux hyu.symm hvx hyv.symm hyx.symm]
            omega
          · intro σ w hwG hw1 hwO hwRest hhit hOmono _ hNAmono
            have hpriv_w : isPriv w := ⟨hwG, hw1, hwO, hwRest⟩
            rw [Finset.not_disjoint_iff] at hhit
            rcases hhit with ⟨r, hrw, hrt⟩
            rw [hsdiff_t, mem_insert, mem_singleton] at hrt
            rcases hrt with rfl | rfl
            · have hw_eq : w = {u, x, y} := hall_priv1 w (mem_filter.mpr ⟨hwG, hpriv_w, hrw⟩)
              have hxy_w : s(x, y) ∈ triEdges w := by
                rw [hw_eq, triEdges_triple hux hyu.symm hyx.symm]; simp
              have hxy_ne : σ x ≠ σ y := by
                intro heq; exact Finset.disjoint_left.mp hOmono hxy_w (mem_filter.mpr ⟨hxy_O, by simp [heq]⟩)
              have hux_ne : σ u ≠ σ x := by
                intro heq; exact Finset.disjoint_left.mp hNAmono hrw (mem_filter.mpr ⟨hux_NA, by simp [heq]⟩)
              have huy_eq : σ u = σ y := bool_eq_of_ne_ne hux_ne.symm hxy_ne
              have hdec : decide (σ x ≠ σ y ∧ (σ u = σ y ∨ σ v = σ y)) = true :=
                decide_eq_true ⟨hxy_ne, Or.inl huy_eq⟩
              dsimp only
              simp only [hdec, ↓reduceIte]
              exact Finset.not_disjoint_iff.mpr ⟨s(x, y), hxy_w, mem_singleton_self _⟩
            · have hw_eq : w = {v, x, y} := hall_priv2 w (mem_filter.mpr ⟨hwG, hpriv_w, hrw⟩)
              have hxy_w : s(x, y) ∈ triEdges w := by
                rw [hw_eq, triEdges_triple hvx hyv.symm hyx.symm]; simp
              have hxy_ne : σ x ≠ σ y := by
                intro heq; exact Finset.disjoint_left.mp hOmono hxy_w (mem_filter.mpr ⟨hxy_O, by simp [heq]⟩)
              have hvx_ne : σ v ≠ σ x := by
                intro heq; exact Finset.disjoint_left.mp hNAmono hrw (mem_filter.mpr ⟨hvx_NA, by simp [heq]⟩)
              have hvy_eq : σ v = σ y := bool_eq_of_ne_ne hvx_ne.symm hxy_ne
              have hdec : decide (σ x ≠ σ y ∧ (σ u = σ y ∨ σ v = σ y)) = true :=
                decide_eq_true ⟨hxy_ne, Or.inr hvy_eq⟩
              dsimp only
              simp only [hdec, ↓reduceIte]
              exact Finset.not_disjoint_iff.mpr ⟨s(x, y), hxy_w, mem_singleton_self _⟩
        · -- SUBCASE 2b: `s(x, y) ∉ D.O`! Then `s(u, y) ∈ D.O` (from `w₁`) and `s(v, y) ∈ D.O` (from `w₂`)!
          have huy_O : s(u, y) ∈ D.O := by
            have h1 := hp₁.1.2.1
            obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges w₁ ∩ D.O).card)
            have hew₁ := (mem_inter.mp he).1
            have heO := (mem_inter.mp he).2
            rw [hw₁_eq, triEdges_triple hux hyu.symm hyx.symm] at hew₁
            simp only [mem_insert, mem_singleton] at hew₁
            rcases hew₁ with rfl | rfl | rfl
            · exact absurd heO hux_notO
            · exact heO
            · exact absurd heO hxy_O
          have hvy_O : s(v, y) ∈ D.O := by
            have h1 := hp₂.1.2.1
            obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges w₂ ∩ D.O).card)
            have hew₂ := (mem_inter.mp he).1
            have heO := (mem_inter.mp he).2
            rw [hw₂_eq, triEdges_triple hvx hyv.symm hyx.symm] at hew₂
            simp only [mem_insert, mem_singleton] at hew₂
            rcases hew₂ with rfl | rfl | rfl
            · exact absurd heO hvx_notO
            · exact heO
            · exact absurd heO hxy_O
          refine ⟨fun σ => if decide (σ x = σ y ∧ (σ u ≠ σ x ∨ σ v ≠ σ x)) = true then {s(x, y)} else ∅, ?_, ?_⟩
          · have hsum : ∑ σ : V → Bool,
                (if decide (σ x = σ y ∧ (σ u ≠ σ x ∨ σ v ≠ σ x)) = true then ({s(x, y)} : Finset (Sym2 V)) else ∅).card =
                (Finset.univ.filter (fun σ : V → Bool =>
                  decide (σ x = σ y ∧ (σ u ≠ σ x ∨ σ v ≠ σ x)) = true)).card := by
              rw [Finset.card_filter]
              apply Finset.sum_congr rfl; intro σ _; split_ifs <;> simp
            rw [hsum, card_filter_opp_eq huv hux hyu.symm hvx hyv.symm hyx.symm]
            omega
          · intro σ w hwG hw1 hwO hwRest hhit hOmono _ hNAmono
            have hpriv_w : isPriv w := ⟨hwG, hw1, hwO, hwRest⟩
            rw [Finset.not_disjoint_iff] at hhit
            rcases hhit with ⟨r, hrw, hrt⟩
            rw [hsdiff_t, mem_insert, mem_singleton] at hrt
            rcases hrt with rfl | rfl
            · have hw_eq : w = {u, x, y} := hall_priv1 w (mem_filter.mpr ⟨hwG, hpriv_w, hrw⟩)
              have hxy_w : s(x, y) ∈ triEdges w := by
                rw [hw_eq, triEdges_triple hux hyu.symm hyx.symm]; simp
              have huy_w : s(u, y) ∈ triEdges w := by
                rw [hw_eq, triEdges_triple hux hyu.symm hyx.symm]; simp
              have huy_ne : σ u ≠ σ y := by
                intro heq; exact Finset.disjoint_left.mp hOmono huy_w (mem_filter.mpr ⟨huy_O, by simp [heq]⟩)
              have hux_ne : σ u ≠ σ x := by
                intro heq; exact Finset.disjoint_left.mp hNAmono hrw (mem_filter.mpr ⟨hux_NA, by simp [heq]⟩)
              have hxy_eq : σ x = σ y := bool_eq_of_ne_ne hux_ne huy_ne
              have hdec : decide (σ x = σ y ∧ (σ u ≠ σ x ∨ σ v ≠ σ x)) = true :=
                decide_eq_true ⟨hxy_eq, Or.inl hux_ne⟩
              dsimp only
              simp only [hdec, ↓reduceIte]
              exact Finset.not_disjoint_iff.mpr ⟨s(x, y), hxy_w, mem_singleton_self _⟩
            · have hw_eq : w = {v, x, y} := hall_priv2 w (mem_filter.mpr ⟨hwG, hpriv_w, hrw⟩)
              have hxy_w : s(x, y) ∈ triEdges w := by
                rw [hw_eq, triEdges_triple hvx hyv.symm hyx.symm]; simp
              have hvy_w : s(v, y) ∈ triEdges w := by
                rw [hw_eq, triEdges_triple hvx hyv.symm hyx.symm]; simp
              have hvy_ne : σ v ≠ σ y := by
                intro heq; exact Finset.disjoint_left.mp hOmono hvy_w (mem_filter.mpr ⟨hvy_O, by simp [heq]⟩)
              have hvx_ne : σ v ≠ σ x := by
                intro heq; exact Finset.disjoint_left.mp hNAmono hrw (mem_filter.mpr ⟨hvx_NA, by simp [heq]⟩)
              have hxy_eq : σ x = σ y := bool_eq_of_ne_ne hvx_ne hvy_ne
              have hdec : decide (σ x = σ y ∧ (σ u ≠ σ x ∨ σ v ≠ σ x)) = true :=
                decide_eq_true ⟨hxy_eq, Or.inr hvx_ne⟩
              dsimp only
              simp only [hdec, ↓reduceIte]
              exact Finset.not_disjoint_iff.mpr ⟨s(x, y), hxy_w, mem_singleton_self _⟩

-- =========================================================================
-- STAGE-2 OPPOSITE EDGE COVER FOR PRIVATE RED EDGES U (3/8 per T ∈ U)
-- =========================================================================

/-- For each `t ∈ U` (paired with `s ∈ B*`), there exists a coloring-dependent edge subset
`F : (V → Bool) → Finset (Sym2 V)` with exact average `3/8` (`8 * ∑ σ, (F σ).card = 3 * |V → Bool|`)
that hits every surviving type-2 triangle `w` in `G'` hitting both `s` and `t`. -/
lemma exists_stage2_opp_cover (t : Finset V) (ht : t ∈ D.U) :
    ∃ F : (V → Bool) → Finset (Sym2 V),
      (8 * ∑ σ : V → Bool, (F σ).card = 3 * Fintype.card (V → Bool)) ∧
      (∀ (σ : V → Bool) (w : Finset V), w ∈ triangles G →
        Disjoint (triEdges w) D.EA →
        Disjoint (triEdges w) (D.O.filter (fun e => isMono σ e = true)) →
        Disjoint (triEdges w) (D.NBstar.filter (fun e => isMono σ e = true)) →
        (∃ s ∈ D.Bstar, ¬ Disjoint (triEdges t) (triEdges s) ∧ ¬ Disjoint (triEdges w) (triEdges s)) →
        ¬ Disjoint (triEdges w) (triEdges t) →
        ¬ Disjoint (triEdges w) (F σ)) := by
  classical
  have htQ : t ∈ D.Q := by unfold U at ht; classical exact (mem_filter.mp ht).1
  obtain ⟨r, ⟨hrt, hrNB⟩, hr_uniq⟩ := D.unique_NBstar_edge_of_Q htQ
  obtain ⟨s, ⟨hsB, hrs⟩, hs_uniq⟩ := D.unique_Bstar_of_edge_in_NBstar hrNB
  induction r using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := (pair_mem_triEdges.mp hrt).2.2
    rcases exists_third_vertex (card_eq_three_of_mem_triangles (D.hPp.1 (mem_filter.mp hsB).1)) hrs
      with ⟨x, hxu, hxv, hs_eq⟩
    rcases exists_third_vertex (card_eq_three_of_mem_triangles (D.hQ.1 htQ)) hrt
      with ⟨y, hyu, hyv, ht_eq⟩
    have hux : u ≠ x := hxu.symm
    have hvx : v ≠ x := hxv.symm
    have huy : u ≠ y := hyu.symm
    have hvy : v ≠ y := hyv.symm
    have hst_ne : s ≠ t := by
      intro hEq
      have h2 : (triEdges s ∩ D.O').card = 2 := (mem_filter.mp hsB).2
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges s ∩ D.O').card)
      exact Finset.disjoint_left.mp (D.hQ_in_S t htQ).2 (hEq ▸ (mem_inter.mp he).1)
        (mem_inter.mpr ⟨mem_biUnion.mpr ⟨s, (mem_filter.mp hsB).1, (mem_inter.mp he).1⟩, (mem_inter.mp he).2⟩)
    have hxy : x ≠ y := fun h => hst_ne (by rw [hs_eq, ht_eq, h])
    -- Both `s(u, x), s(v, x) ∈ D.O` and `s(u, y), s(v, y) ∈ D.O`!
    have hrv_notO' : s(u, v) ∉ D.O' := (mem_sdiff.mp hrNB).2
    have hs_edges_O : s(u, x) ∈ D.O ∧ s(v, x) ∈ D.O := by
      have hsdiff1 := D.mem_Bstar_sdiff_O'_card hsB
      have hsdiff_eq : triEdges s \ D.O' = {s(u, v)} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · rw [Finset.singleton_subset_iff]; exact mem_sdiff.mpr ⟨hrs, hrv_notO'⟩
        · rw [card_singleton]; exact hsdiff1.le
      have hsub : ∀ e ∈ triEdges s, e ≠ s(u, v) → e ∈ D.O := by
        intro e hes hne
        have heO' : e ∈ D.O' := by
          by_contra hnot
          have hm : e ∈ triEdges s \ D.O' := mem_sdiff.mpr ⟨hes, hnot⟩
          rw [hsdiff_eq, mem_singleton] at hm
          exact hne hm
        exact (mem_sdiff.mp heO').1
      have h1 : s(u, x) ≠ s(u, v) := by
        intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hxv h'
        · exact huv h'
      have h2 : s(v, x) ≠ s(u, v) := by
        intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨_, h'⟩
        · exact huv h'.symm
        · exact hxu h'
      exact ⟨hsub s(u, x) (by rw [hs_eq, triEdges_triple huv hux hvx]; simp) h1,
             hsub s(v, x) (by rw [hs_eq, triEdges_triple huv hux hvx]; simp) h2⟩
    have ht_edges_O : s(u, y) ∈ D.O ∧ s(v, y) ∈ D.O := by
      have hprops := D.mem_STris_props (D.Q_subset_STris htQ)
      have hsub : ∀ e ∈ triEdges t, e ≠ s(u, v) → e ∈ D.O := by
        intro e het hne
        have he_notNB : e ∉ D.NBstar := fun hNB => hne (hr_uniq e ⟨het, hNB⟩)
        have hm : e ∈ triEdges t \ D.NBstar := mem_sdiff.mpr ⟨het, he_notNB⟩
        rw [hprops.2.2.2.2.2] at hm
        exact (mem_sdiff.mp (mem_inter.mp hm).2).1
      have h1 : s(u, y) ≠ s(u, v) := by
        intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hyv h'
        · exact huv h'
      have h2 : s(v, y) ≠ s(u, v) := by
        intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨_, h'⟩
        · exact huv h'.symm
        · exact hyu h'
      exact ⟨hsub s(u, y) (by rw [ht_eq, triEdges_triple huv huy hvy]; simp) h1,
             hsub s(v, y) (by rw [ht_eq, triEdges_triple huv huy hvy]; simp) h2⟩
    refine ⟨fun σ => if decide (σ x = σ y ∧ (σ u ≠ σ x ∨ σ v ≠ σ x)) = true then {s(x, y)} else ∅, ?_, ?_⟩
    · have hsum : ∑ σ : V → Bool,
          (if decide (σ x = σ y ∧ (σ u ≠ σ x ∨ σ v ≠ σ x)) = true then ({s(x, y)} : Finset (Sym2 V)) else ∅).card =
          (Finset.univ.filter (fun σ : V → Bool =>
            decide (σ x = σ y ∧ (σ u ≠ σ x ∨ σ v ≠ σ x)) = true)).card := by
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl; intro σ _; split_ifs <;> simp
      rw [hsum, card_filter_opp_eq huv hux huy hvx hvy hxy]
    · intro σ w hwG hwA hOmono hNBmono ⟨s', hs'B, hts', hws'⟩ hwt
      -- First show `s' = s` (since `t` hits `NBstar` ONLY at `s(u, v) ∈ triEdges s`!)
      have hs'_eq : s' = s := by
        rw [Finset.not_disjoint_iff] at hts'
        rcases hts' with ⟨r', hr't, hr's'⟩
        have hr'NB : r' ∈ D.NBstar := by
          have hEPp : r' ∈ D.EPp := mem_biUnion.mpr ⟨s', (mem_filter.mp hs'B).1, hr's'⟩
          exact mem_sdiff.mpr ⟨hEPp, fun hO' =>
            Finset.disjoint_left.mp (D.hQ_in_S t htQ).2 hr't (mem_inter.mpr ⟨hEPp, hO'⟩)⟩
        have hr'_eq : r' = s(u, v) := hr_uniq r' ⟨hr't, hr'NB⟩
        subst hr'_eq
        exact hs_uniq s' ⟨hs'B, hr's'⟩
      subst hs'_eq
      -- `s(u, v) ∉ triEdges w`! (If `s(u, v) ∈ triEdges w`, since `w` is type-2 in `G'`, `s(u, v)` is MONO,
      -- contradicting `hNBmono`!)
      have hr_not_w : s(u, v) ∉ triEdges w := by
        intro hrw
        have h23 := D.tri_gp_card_inter_O' hwG hwA
        have hw_notO : s(u, v) ∉ D.O := fun hO => hrv_notO' (mem_sdiff.mpr ⟨hO, fun hEA =>
          Finset.disjoint_left.mp hwA hrw hEA⟩)
        have hw2 : (triEdges w ∩ D.O).card = 2 := by
          rw [← D.tri_inter_O'_eq_O hwA]
          rcases h23 with h2 | h3
          · exact h2
          · exfalso
            have hcard3 := triEdges_card_of_card_three (card_eq_three_of_mem_triangles hwG)
            have heq := Finset.eq_of_subset_of_card_le inter_subset_left (by omega : (triEdges w).card ≤ (triEdges w ∩ D.O').card)
            rw [← heq] at hrw
            exact hrv_notO' (mem_inter.mp hrw).2
        have hmono := D.type2_nonO_edge_isMono σ hwG hw2 hOmono hrw hw_notO
        exact Finset.disjoint_left.mp hNBmono hrw (mem_filter.mpr ⟨hrNB, hmono⟩)
      -- Since `w` avoids `s(u, v)` and hits both `s = {u, v, x}` and `t = {u, v, y}`,
      -- either `w = {u, x, y}` or `w = {v, x, y}`!
      rw [Finset.not_disjoint_iff] at hws' hwt
      rcases hws' with ⟨e₁, he₁w, he₁s⟩
      rcases hwt with ⟨e₂, he₂w, he₂t⟩
      rw [hs_eq, triEdges_triple huv hux hvx] at he₁s
      rw [ht_eq, triEdges_triple huv huy hvy] at he₂t
      simp only [mem_insert, mem_singleton] at he₁s he₂t
      have he₁_form : e₁ = s(u, x) ∨ e₁ = s(v, x) := by
        rcases he₁s with rfl | rfl | rfl
        · exact absurd he₁w hr_not_w
        · exact Or.inl rfl
        · exact Or.inr rfl
      have he₂_form : e₂ = s(u, y) ∨ e₂ = s(v, y) := by
        rcases he₂t with rfl | rfl | rfl
        · exact absurd he₂w hr_not_w
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hw_card := card_eq_three_of_mem_triangles hwG
      rcases he₁_form with rfl | rfl <;> rcases he₂_form with rfl | rfl
      · -- `s(u, x), s(u, y) ∈ triEdges w` ⇒ `s(x, y) ∈ triEdges w`, `σ u ≠ σ x`, `σ u ≠ σ y` ⇒ `σ x = σ y`!
        have hxy_w : s(x, y) ∈ triEdges w :=
          pair_mem_triEdges.mpr ⟨(pair_mem_triEdges.mp he₁w).2.1, (pair_mem_triEdges.mp he₂w).2.1, hxy⟩
        have hux_ne : σ u ≠ σ x := fun heq =>
          Finset.disjoint_left.mp hOmono he₁w (mem_filter.mpr ⟨hs_edges_O.1, by simp [heq]⟩)
        have huy_ne : σ u ≠ σ y := fun heq =>
          Finset.disjoint_left.mp hOmono he₂w (mem_filter.mpr ⟨ht_edges_O.1, by simp [heq]⟩)
        have hxy_eq : σ x = σ y := bool_eq_of_ne_ne hux_ne huy_ne
        have hdec : decide (σ x = σ y ∧ (σ u ≠ σ x ∨ σ v ≠ σ x)) = true :=
          decide_eq_true ⟨hxy_eq, Or.inl hux_ne⟩
        dsimp only
        simp only [hdec, ↓reduceIte]
        exact Finset.not_disjoint_iff.mpr ⟨s(x, y), hxy_w, mem_singleton_self _⟩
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
      · have hxy_w : s(x, y) ∈ triEdges w :=
          pair_mem_triEdges.mpr ⟨(pair_mem_triEdges.mp he₁w).2.1, (pair_mem_triEdges.mp he₂w).2.1, hxy⟩
        have hvx_ne : σ v ≠ σ x := fun heq =>
          Finset.disjoint_left.mp hOmono he₁w (mem_filter.mpr ⟨hs_edges_O.2, by simp [heq]⟩)
        have hvy_ne : σ v ≠ σ y := fun heq =>
          Finset.disjoint_left.mp hOmono he₂w (mem_filter.mpr ⟨ht_edges_O.2, by simp [heq]⟩)
        have hxy_eq : σ x = σ y := bool_eq_of_ne_ne hvx_ne hvy_ne
        have hdec : decide (σ x = σ y ∧ (σ u ≠ σ x ∨ σ v ≠ σ x)) = true :=
          decide_eq_true ⟨hxy_eq, Or.inr hvx_ne⟩
        dsimp only
        simp only [hdec, ↓reduceIte]
        exact Finset.not_disjoint_iff.mpr ⟨s(x, y), hxy_w, mem_singleton_self _⟩

-- =========================================================================
-- INEQUALITY (I2-NEW): 8*τ(G) + 8*c ≤ 12*n + 16*a + 12*b + 3*h
-- =========================================================================

/-- **Inequality (I2-NEW)** (Random bipartition + our 10-line Private-Book Theorem `a_i2 = 2`):
`8 * τ(G) + 8 * c ≤ 12 * n + 16 * a + 12 * b + 3 * h`. -/
theorem bound_I2 :
    8 * triangleTransversalNumber G + 8 * D.Q.card ≤
      12 * D.P.card + 16 * D.A.card + 12 * D.Bstar.card + 3 * D.U.card := by
  classical
  -- Choose the per-triangle random covers for `A` and `U`
  let F3_t : Finset V → (V → Bool) → Finset (Sym2 V) := fun t =>
    if h : t ∈ D.A then Classical.choose (D.exists_private_book_cover t h) else fun _ => ∅
  let oppU_t : Finset V → (V → Bool) → Finset (Sym2 V) := fun t =>
    if h : t ∈ D.U then Classical.choose (D.exists_stage2_opp_cover t h) else fun _ => ∅
  let BstarQ := D.Bstar.filter (fun s => ∃ t ∈ D.Q, ¬ Disjoint (triEdges t) (triEdges s))
  let Bstar_unp := D.Bstar.filter (fun s => ∀ t ∈ D.Q, Disjoint (triEdges t) (triEdges s))
  let O_unp := Bstar_unp.biUnion (fun s => triEdges s ∩ D.O')
  -- Define the random transversal `C2 σ` as the union of all 7 pieces:
  let C2 : (V → Bool) → Finset (Sym2 V) := fun σ =>
    D.O.filter (fun e => isMono σ e = true) ∪
    D.OA.filter (fun e => isCross σ e = true) ∪
    D.NA.filter (fun e => isMono σ e = true) ∪
    D.A.biUnion (fun t => F3_t t σ) ∪
    O_unp.filter (fun e => isCross σ e = true) ∪
    D.NBstar.filter (fun e => isMono σ e = true) ∪
    D.U.biUnion (fun t => oppU_t t σ)
  -- Step 1: `O_unp.card + 2 * D.Q.card = 2 * D.Bstar.card`
  have hBstar_split : Bstar_unp.card + BstarQ.card = D.Bstar.card := by
    have hdisj : Disjoint Bstar_unp BstarQ := by
      rw [Finset.disjoint_filter]
      intro s _ h1 ⟨t, ht, h2⟩; exact h2 (h1 t ht)
    have hunion : Bstar_unp ∪ BstarQ = D.Bstar := by
      ext s; simp only [Bstar_unp, BstarQ, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
      · intro hs
        by_cases hex : ∃ t ∈ D.Q, ¬ Disjoint (triEdges t) (triEdges s)
        · exact Or.inr ⟨hs, hex⟩
        · push Not at hex; exact Or.inl ⟨hs, hex⟩
    rw [← card_union_of_disjoint hdisj, hunion]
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
  have hOunp_card : O_unp.card + 2 * D.Q.card = 2 * D.Bstar.card := by
    have hc : O_unp.card = 2 * Bstar_unp.card := by
      rw [card_biUnion]
      · have h2 : ∀ s ∈ Bstar_unp, (triEdges s ∩ D.O').card = 2 := fun s hs =>
          (mem_filter.mp (mem_filter.mp hs).1).2
        rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
      · intro s₁ hs₁ s₂ hs₂ hne
        exact (D.hPp.2 (mem_filter.mp (mem_filter.mp hs₁).1).1
          (mem_filter.mp (mem_filter.mp hs₂).1).1 hne).mono inter_subset_left inter_subset_left
    omega
  -- Step 2: Double-counting upper bound on `8 * ∑ σ, (C2 σ).card`!
  have hsum_bound :
      8 * ∑ σ : V → Bool, (C2 σ).card + 8 * D.Q.card * Fintype.card (V → Bool) ≤
        (12 * D.P.card + 16 * D.A.card + 12 * D.Bstar.card + 3 * D.U.card) *
          Fintype.card (V → Bool) := by
    -- Pointwise union bound for each `σ`
    have hpt : ∀ σ : V → Bool, (C2 σ).card ≤
        (D.O.filter (fun e => isMono σ e = true)).card +
        (D.OA.filter (fun e => isCross σ e = true)).card +
        (D.NA.filter (fun e => isMono σ e = true)).card +
        (∑ t ∈ D.A, (F3_t t σ).card) +
        (O_unp.filter (fun e => isCross σ e = true)).card +
        (D.NBstar.filter (fun e => isMono σ e = true)).card +
        (∑ t ∈ D.U, (oppU_t t σ).card) := by
      intro σ
      calc (C2 σ).card
          ≤ (D.O.filter (fun e => isMono σ e = true) ∪
              D.OA.filter (fun e => isCross σ e = true) ∪
              D.NA.filter (fun e => isMono σ e = true) ∪
              D.A.biUnion (fun t => F3_t t σ) ∪
              O_unp.filter (fun e => isCross σ e = true) ∪
              D.NBstar.filter (fun e => isMono σ e = true)).card +
              (D.U.biUnion (fun t => oppU_t t σ)).card := card_union_le _ _
        _ ≤ _ := by
            have h1 := card_union_le
              (D.O.filter (fun e => isMono σ e = true) ∪ D.OA.filter (fun e => isCross σ e = true) ∪
               D.NA.filter (fun e => isMono σ e = true) ∪ D.A.biUnion (fun t => F3_t t σ) ∪
               O_unp.filter (fun e => isCross σ e = true))
              (D.NBstar.filter (fun e => isMono σ e = true))
            have h2 := card_union_le
              (D.O.filter (fun e => isMono σ e = true) ∪ D.OA.filter (fun e => isCross σ e = true) ∪
               D.NA.filter (fun e => isMono σ e = true) ∪ D.A.biUnion (fun t => F3_t t σ))
              (O_unp.filter (fun e => isCross σ e = true))
            have h3 := card_union_le
              (D.O.filter (fun e => isMono σ e = true) ∪ D.OA.filter (fun e => isCross σ e = true) ∪
               D.NA.filter (fun e => isMono σ e = true))
              (D.A.biUnion (fun t => F3_t t σ))
            have h4 := card_union_le
              (D.O.filter (fun e => isMono σ e = true) ∪ D.OA.filter (fun e => isCross σ e = true))
              (D.NA.filter (fun e => isMono σ e = true))
            have h5 := card_union_le
              (D.O.filter (fun e => isMono σ e = true))
              (D.OA.filter (fun e => isCross σ e = true))
            have hF3 : (D.A.biUnion (fun t => F3_t t σ)).card ≤ ∑ t ∈ D.A, (F3_t t σ).card := card_biUnion_le
            have hU : (D.U.biUnion (fun t => oppU_t t σ)).card ≤ ∑ t ∈ D.U, (oppU_t t σ).card := card_biUnion_le
            omega
    have hsum_le : ∑ σ : V → Bool, (C2 σ).card ≤
        (∑ σ : V → Bool, (D.O.filter (fun e => isMono σ e = true)).card) +
        (∑ σ : V → Bool, (D.OA.filter (fun e => isCross σ e = true)).card) +
        (∑ σ : V → Bool, (D.NA.filter (fun e => isMono σ e = true)).card) +
        (∑ σ : V → Bool, ∑ t ∈ D.A, (F3_t t σ).card) +
        (∑ σ : V → Bool, (O_unp.filter (fun e => isCross σ e = true)).card) +
        (∑ σ : V → Bool, (D.NBstar.filter (fun e => isMono σ e = true)).card) +
        (∑ σ : V → Bool, ∑ t ∈ D.U, (oppU_t t σ).card) := by
      have := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => hpt σ)
      simpa only [Finset.sum_add_distrib] using this
    -- Evaluate each of the 7 sums!
    have hs1 := sum_card_filter_isMono D.O (fun e he => D.O_not_isDiag he)
    rw [D.O_card] at hs1
    have hs2 := sum_card_filter_isCross D.OA (fun e he => D.EA_not_isDiag (mem_inter.mp he).1)
    rw [D.OA_card] at hs2
    have hs3 := sum_card_filter_isMono D.NA (fun e he => D.EA_not_isDiag (mem_sdiff.mp he).1)
    rw [D.NA_card] at hs3
    have hs4 : 8 * ∑ σ : V → Bool, ∑ t ∈ D.A, (F3_t t σ).card ≤
        4 * D.A.card * Fintype.card (V → Bool) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      calc ∑ t ∈ D.A, 8 * ∑ σ : V → Bool, (F3_t t σ).card
          ≤ ∑ _t ∈ D.A, 4 * Fintype.card (V → Bool) := by
            apply Finset.sum_le_sum
            intro t ht
            dsimp only [F3_t]
            simp only [ht, ↓reduceDIte]
            exact (Classical.choose_spec (D.exists_private_book_cover t ht)).1
        _ = 4 * D.A.card * Fintype.card (V → Bool) := by simp; ring
    have hs5 := sum_card_filter_isCross O_unp (fun e he => by
      rw [mem_biUnion] at he; rcases he with ⟨s, _, hes⟩
      exact not_isDiag_of_mem_triEdges (mem_inter.mp hes).1)
    have hs6 := sum_card_filter_isMono D.NBstar (fun e he => D.EPp_not_isDiag (mem_sdiff.mp he).1)
    rw [D.NBstar_card] at hs6
    have hs7 : 8 * ∑ σ : V → Bool, ∑ t ∈ D.U, (oppU_t t σ).card =
        3 * D.U.card * Fintype.card (V → Bool) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      have heq : ∀ t ∈ D.U, 8 * ∑ σ : V → Bool, (oppU_t t σ).card = 3 * Fintype.card (V → Bool) := by
        intro t ht
        dsimp only [oppU_t]
        simp only [ht, ↓reduceDIte]
        exact (Classical.choose_spec (D.exists_stage2_opp_cover t ht)).1
      rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul]
      ring
    -- Combine all 7 terms via linear arithmetic!
    have hmul : 8 * ∑ σ : V → Bool, (C2 σ).card ≤
        8 * (∑ σ : V → Bool, (D.O.filter (fun e => isMono σ e = true)).card) +
        8 * (∑ σ : V → Bool, (D.OA.filter (fun e => isCross σ e = true)).card) +
        8 * (∑ σ : V → Bool, (D.NA.filter (fun e => isMono σ e = true)).card) +
        8 * (∑ σ : V → Bool, ∑ t ∈ D.A, (F3_t t σ).card) +
        8 * (∑ σ : V → Bool, (O_unp.filter (fun e => isCross σ e = true)).card) +
        8 * (∑ σ : V → Bool, (D.NBstar.filter (fun e => isMono σ e = true)).card) +
        8 * (∑ σ : V → Bool, ∑ t ∈ D.U, (oppU_t t σ).card) := by omega
    have h5' : 8 * (∑ σ : V → Bool, (O_unp.filter (fun e => isCross σ e = true)).card) +
        8 * D.Q.card * Fintype.card (V → Bool) = 8 * D.Bstar.card * Fintype.card (V → Bool) := by
      have h1 : 8 * ∑ σ : V → Bool, (O_unp.filter (fun e => isCross σ e = true)).card =
          4 * O_unp.card * Fintype.card (V → Bool) := by linarith
      rw [h1]
      have : (4 * O_unp.card + 8 * D.Q.card) * Fintype.card (V → Bool) =
          8 * D.Bstar.card * Fintype.card (V → Bool) := by
        congr 1; omega
      linarith
    nlinarith
  -- Step 3: For EVERY `σ : V → Bool`, `C2 σ` hits EVERY triangle `w ∈ triangles G`!
  have hC2_hits : ∀ (σ : V → Bool) (w : Finset V), w ∈ triangles G → ¬ Disjoint (triEdges w) (C2 σ) := by
    intro σ w hw
    -- Pull out the 7 pieces if any hits `w`:
    by_cases h1 : ¬ Disjoint (triEdges w) (D.O.filter (fun e => isMono σ e = true))
    · rw [Finset.not_disjoint_iff] at h1 ⊢; rcases h1 with ⟨e, hew, he⟩
      exact ⟨e, hew, mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ he)))))⟩
    push Not at h1
    by_cases h2 : ¬ Disjoint (triEdges w) (D.OA.filter (fun e => isCross σ e = true))
    · rw [Finset.not_disjoint_iff] at h2 ⊢; rcases h2 with ⟨e, hew, he⟩
      exact ⟨e, hew, mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ he)))))⟩
    push Not at h2
    by_cases h3 : ¬ Disjoint (triEdges w) (D.NA.filter (fun e => isMono σ e = true))
    · rw [Finset.not_disjoint_iff] at h3 ⊢; rcases h3 with ⟨e, hew, he⟩
      exact ⟨e, hew, mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ he))))⟩
    push Not at h3
    -- Now `w` avoids `O_mono σ`, `OA_cross σ`, and `NA_mono σ`!
    -- Therefore `w` cannot be type-3 (`|triEdges w ∩ O| = 3`)!
    have hO_pos := D.tri_inter_O_pos hw
    have hO_le3 := D.tri_inter_O_le_three hw
    have hw_not3 : (triEdges w ∩ D.O).card ≠ 3 := fun h3' => D.type3_hits_O_mono σ hw h3' h1
    -- Also `w` avoids `OA` completely (every edge of `w` in `O` is crossing, so if in `OA` it's in `OA_cross`)!
    have hw_disj_OA : Disjoint (triEdges w) D.OA := by
      rw [Finset.disjoint_left]
      intro e hew heOA
      have heO : e ∈ D.O := (mem_inter.mp heOA).2
      have hcross : isCross σ e = true := by
        simp only [isCross, Bool.not_eq_true']
        by_contra hmono
        simp only [Bool.not_eq_false] at hmono
        exact Finset.disjoint_left.mp h1 hew (mem_filter.mpr ⟨heO, hmono⟩)
      exact Finset.disjoint_left.mp h2 hew (mem_filter.mpr ⟨heOA, hcross⟩)
    -- Split on whether `w` is type-1 (`|triEdges w ∩ O| = 1`) or type-2 (`|triEdges w ∩ O| = 2`)!
    by_cases hw1 : (triEdges w ∩ D.O).card = 1
    · -- TYPE-1 TRIANGLE `w`: cannot avoid `EA` (maximality of `A`!), so must hit `NA`!
      have hhit_EA : ¬ Disjoint (triEdges w) D.EA := by
        intro hdisj
        have h23 := D.tri_gp_card_inter_O' hw hdisj
        rw [D.tri_inter_O'_eq_O hdisj] at h23
        omega
      -- Every edge of `w` is either its unique `O`-edge (crossing, not in `EA`), its unique mono non-`O` edge
      -- (NOT in `NA` because `h3`!), or its unique crossing non-`O` edge (MUST be in `NA`, hence in a UNIQUE `t ∈ A`!)!
      have hcard_w := card_eq_three_of_mem_triangles hw
      obtain ⟨eO, heO⟩ := Finset.card_eq_one.mp hw1
      have heO_mem : eO ∈ triEdges w ∧ eO ∈ D.O := mem_inter.mp (by rw [heO]; exact mem_singleton_self _)
      induction eO using Sym2.ind with
      | _ a b =>
        rcases exists_third_vertex hcard_w heO_mem.1 with ⟨c, hca, hcb, hw_eq⟩
        have hab : a ≠ b := (pair_mem_triEdges.mp heO_mem.1).2.2
        have htri_w : triEdges w = {s(a, b), s(a, c), s(b, c)} := by
          rw [hw_eq, triEdges_triple hab hca.symm hcb.symm]
        have hac_notO : s(a, c) ∉ D.O := by
          intro hO
          have : s(a, c) ∈ ({s(a, b)} : Finset (Sym2 V)) := by
            rw [← heO]; exact mem_inter.mpr ⟨by rw [htri_w]; simp, hO⟩
          rw [mem_singleton, Sym2.eq_iff] at this
          rcases this with ⟨_, h'⟩ | ⟨_, h'⟩
          · exact hcb h'
          · exact hca h'
        have hbc_notO : s(b, c) ∉ D.O := by
          intro hO
          have : s(b, c) ∈ ({s(a, b)} : Finset (Sym2 V)) := by
            rw [← heO]; exact mem_inter.mpr ⟨by rw [htri_w]; simp, hO⟩
          rw [mem_singleton, Sym2.eq_iff] at this
          rcases this with ⟨h', _⟩ | ⟨_, h'⟩
          · exact hab h'.symm
          · exact hca h'
        have hab_cross : σ a ≠ σ b := fun heq =>
          Finset.disjoint_left.mp h1 heO_mem.1 (mem_filter.mpr ⟨heO_mem.2, by simp [heq]⟩)
        -- Since `σ a ≠ σ b`, EXACTLY ONE of `s(a, c)` and `s(b, c)` is monochromatic, and the OTHER is crossing!
        have hcases : (σ a = σ c ∧ σ b ≠ σ c) ∨ (σ b = σ c ∧ σ a ≠ σ c) := by
          cases ha : σ a <;> cases hb : σ b <;> cases hc : σ c <;> simp_all
        -- Helper: given `e_mono` (mono, non-O) and `e_cross` (crossing, non-O) with `triEdges w = {s(a,b), e_mono, e_cross}`,
        -- `e_mono ∉ EA` and `s(a,b) ∉ EA`, so `e_cross ∈ NA`, belonging to a unique `t ∈ A`, and `F3_t t σ` hits `w`!
        have htype1_finish : ∀ (e_m e_c : Sym2 V),
            triEdges w = {s(a, b), e_m, e_c} →
            e_m ∉ D.O → e_c ∉ D.O → isMono σ e_m = true →
            ¬ Disjoint (triEdges w) (C2 σ) := by
          intro e_m e_c htw hm_notO hc_notO hm_mono
          have hm_notEA : e_m ∉ D.EA := fun hmEA =>
            Finset.disjoint_left.mp h3 (by rw [htw]; simp)
              (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hmEA, hm_notO⟩, hm_mono⟩)
          have hab_notEA : s(a, b) ∉ D.EA := fun habEA =>
            Finset.disjoint_left.mp hw_disj_OA heO_mem.1 (mem_inter.mpr ⟨habEA, heO_mem.2⟩)
          have hc_EA : e_c ∈ D.EA := by
            rw [Finset.not_disjoint_iff] at hhit_EA
            rcases hhit_EA with ⟨e, hew, heEA⟩
            rw [htw, mem_insert, mem_insert, mem_singleton] at hew
            rcases hew with rfl | rfl | rfl
            · exact absurd heEA hab_notEA
            · exact absurd heEA hm_notEA
            · exact heEA
          rw [EA, mem_biUnion] at hc_EA
          rcases hc_EA with ⟨t, htA, hct⟩
          have hc_sdiff : e_c ∈ triEdges t \ D.O := mem_sdiff.mpr ⟨hct, hc_notO⟩
          have hwO_disj : Disjoint (triEdges w ∩ D.O) D.EA := by
            rw [heO, Finset.disjoint_singleton_left]; exact hab_notEA
          have hwRest_disj : Disjoint (triEdges w \ (triEdges t \ D.O)) D.EA := by
            rw [Finset.disjoint_left]
            intro e he heEA
            have hew := (mem_sdiff.mp he).1
            have he_not := (mem_sdiff.mp he).2
            rw [htw, mem_insert, mem_insert, mem_singleton] at hew
            rcases hew with rfl | rfl | rfl
            · exact hab_notEA heEA
            · exact hm_notEA heEA
            · exact he_not hc_sdiff
          have hhit_t : ¬ Disjoint (triEdges w) (triEdges t \ D.O) :=
            Finset.not_disjoint_iff.mpr ⟨e_c, by rw [htw]; simp, hc_sdiff⟩
          have hhit_F3 : ¬ Disjoint (triEdges w) (F3_t t σ) := by
            dsimp only [F3_t]
            simp only [htA, ↓reduceDIte]
            exact (Classical.choose_spec (D.exists_private_book_cover t htA)).2 σ w hw hw1 hwO_disj hwRest_disj hhit_t h1 h2 h3
          rw [Finset.not_disjoint_iff] at hhit_F3 ⊢
          rcases hhit_F3 with ⟨e, hew, heF⟩
          exact ⟨e, hew, mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨t, htA, heF⟩))))⟩
        rcases hcases with ⟨hac_m, _⟩ | ⟨hbc_m, _⟩
        · exact htype1_finish s(a, c) s(b, c) htri_w hac_notO hbc_notO (by simp [hac_m])
        · exact htype1_finish s(b, c) s(a, c) (by rw [htri_w]; ext e; simp [or_comm])
            hbc_notO hac_notO (by simp [hbc_m])
    · -- TYPE-2 TRIANGLE `w` (`(triEdges w ∩ D.O).card = 2`)!
      have hw2 : (triEdges w ∩ D.O).card = 2 := by omega
      -- First: `w` MUST be disjoint from `EA`!
      -- (`w` avoids `OA`; and its unique non-`O` edge is MONO by `type2_nonO_edge_isMono`, hence avoids `NA` by `h3`!)
      have hw_disj_EA : Disjoint (triEdges w) D.EA := by
        rw [Finset.disjoint_left]
        intro e hew heEA
        by_cases heO : e ∈ D.O
        · exact Finset.disjoint_left.mp hw_disj_OA hew (mem_inter.mpr ⟨heEA, heO⟩)
        · have hm := D.type2_nonO_edge_isMono σ hw hw2 h1 hew heO
          exact Finset.disjoint_left.mp h3 hew (mem_filter.mpr ⟨mem_sdiff.mpr ⟨heEA, heO⟩, hm⟩)
      have hw2' : (triEdges w ∩ D.O').card = 2 := by rw [D.tri_inter_O'_eq_O hw_disj_EA]; exact hw2
      -- Now check pieces 5 (`O_unp_cross`) and 6 (`NBstar_mono`):
      by_cases h5 : ¬ Disjoint (triEdges w) (O_unp.filter (fun e => isCross σ e = true))
      · rw [Finset.not_disjoint_iff] at h5 ⊢; rcases h5 with ⟨e, hew, he⟩
        exact ⟨e, hew, mem_union_left _ (mem_union_left _ (mem_union_right _ he))⟩
      push Not at h5
      by_cases h6 : ¬ Disjoint (triEdges w) (D.NBstar.filter (fun e => isMono σ e = true))
      · rw [Finset.not_disjoint_iff] at h6 ⊢; rcases h6 with ⟨e, hew, he⟩
        exact ⟨e, hew, mem_union_left _ (mem_union_right _ he)⟩
      push Not at h6
      -- Since `w` avoids `O_mono σ`, `O_unp_cross σ`, and `NBstar_mono σ`, `w` avoids `O_unp` and `NBstar`!
      have hw_disj_Ounp : Disjoint (triEdges w) O_unp := by
        rw [Finset.disjoint_left]
        intro e hew heU
        have heO : e ∈ D.O := by
          rw [mem_biUnion] at heU; rcases heU with ⟨s, _, hes⟩
          exact (mem_sdiff.mp (mem_inter.mp hes).2).1
        have hcross : isCross σ e = true := by
          simp only [isCross, Bool.not_eq_true']
          by_contra hm; simp only [Bool.not_eq_false] at hm
          exact Finset.disjoint_left.mp h1 hew (mem_filter.mpr ⟨heO, hm⟩)
        exact Finset.disjoint_left.mp h5 hew (mem_filter.mpr ⟨heU, hcross⟩)
      have hw_disj_NB : Disjoint (triEdges w) D.NBstar := by
        rw [Finset.disjoint_left]
        intro e hew heNB
        have he_notO : e ∉ D.O := fun hO => (mem_sdiff.mp heNB).2 (mem_sdiff.mpr ⟨hO, fun hEA =>
          Finset.disjoint_left.mp hw_disj_EA hew hEA⟩)
        have hmono := D.type2_nonO_edge_isMono σ hw hw2 h1 hew he_notO
        exact Finset.disjoint_left.mp h6 hew (mem_filter.mpr ⟨heNB, hmono⟩)
      -- Since `w` is type-2 in `G'`, `w` hits `EBstar`, hence hits some `s ∈ BstarQ` (on `O'`)!
      let H := D.Bstar.filter (fun s => ¬ Disjoint (triEdges w) (triEdges s))
      have hH_sub_BQ : H ⊆ BstarQ := by
        intro s hs
        rw [mem_filter] at hs
        by_contra hnot
        have hs_unp : s ∈ Bstar_unp := by
          refine mem_filter.mpr ⟨hs.1, fun t ht => ?_⟩
          by_contra hnd; exact hnot (mem_filter.mpr ⟨hs.1, t, ht, hnd⟩)
        rw [Finset.not_disjoint_iff] at hs
        rcases hs.2 with ⟨e, hew, hes⟩
        by_cases heO' : e ∈ D.O'
        · exact Finset.disjoint_left.mp hw_disj_Ounp hew
            (mem_biUnion.mpr ⟨s, hs_unp, mem_inter.mpr ⟨hes, heO'⟩⟩)
        · exact Finset.disjoint_left.mp hw_disj_NB hew
            (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨s, (mem_filter.mp hs.1).1, hes⟩, heO'⟩)
      have hH_ne : H.Nonempty := by
        have hhit := D.type2_gp_not_disjoint_EBstar hw hw_disj_EA hw2'
        rw [Finset.not_disjoint_iff] at hhit
        rcases hhit with ⟨e, hew, heEB⟩
        rw [EBstar, mem_biUnion] at heEB
        rcases heEB with ⟨s, hsB, hes⟩
        exact ⟨s, mem_filter.mpr ⟨hsB, Finset.not_disjoint_iff.mpr ⟨e, hew, hes⟩⟩⟩
      -- Helper: `w` CANNOT be disjoint from `mate s` for ALL `s ∈ H` (else `(Bstar \ H) ∪ mate(H) ∪ {w}`
      -- is a packing of `b + 1` type-2 triangles in `G'`, contradicting `D.hPp_max`!!)!
      let mate : Finset V → Finset V := fun s =>
        if h : s ∈ BstarQ then Classical.choose (mem_filter.mp h).2 else ∅
      have hmate_spec : ∀ s ∈ H, mate s ∈ D.Q ∧ ¬ Disjoint (triEdges (mate s)) (triEdges s) := by
        intro s hs
        have hsBQ : s ∈ BstarQ := hH_sub_BQ hs
        dsimp only [mate]; simp only [hsBQ, ↓reduceDIte]
        exact Classical.choose_spec (mem_filter.mp hsBQ).2
      have hhit_some_mate : ∃ s ∈ H, ¬ Disjoint (triEdges w) (triEdges (mate s)) := by
        by_contra hnot
        push Not at hnot
        let M := H.image mate
        have hmate_inj : ∀ s₁ ∈ H, ∀ s₂ ∈ H, mate s₁ = mate s₂ → s₁ = s₂ := by
          intro s₁ hs₁ s₂ hs₂ heq
          by_contra hne
          have hm₁ := hmate_spec s₁ hs₁
          have hm₂ := hmate_spec s₂ hs₂
          have hd := D.Q_disjoint_Pp_erase hm₁.1 (mem_filter.mp hs₁).1 hm₁.2
            s₂ (mem_erase.mpr ⟨Ne.symm hne, (mem_filter.mp (mem_filter.mp hs₂).1).1⟩)
          exact hm₂.2 (heq ▸ hd)
        have hM_card : M.card = H.card := Finset.card_image_of_injOn fun s₁ hs₁ s₂ hs₂ h => hmate_inj s₁ hs₁ s₂ hs₂ h
        have hM_disj_BH : ∀ t ∈ M, ∀ s' ∈ D.Bstar \ H, Disjoint (triEdges t) (triEdges s') := by
          intro t htM s' hs'
          rw [mem_image] at htM; rcases htM with ⟨s, hsH, rfl⟩
          exact D.Q_disjoint_Pp_erase (hmate_spec s hsH).1 (mem_filter.mp hsH).1 (hmate_spec s hsH).2
            s' (mem_erase.mpr ⟨fun h => (mem_sdiff.mp hs').2 (h ▸ hsH), (mem_filter.mp (mem_sdiff.mp hs').1).1⟩)
        have hdisj_sets : Disjoint (D.Bstar \ H) M := by
          rw [Finset.disjoint_left]
          intro t htB htM
          have hd := hM_disj_BH t htM t htB
          have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles (D.hPp.1 (mem_filter.mp (mem_sdiff.mp htB).1).1))
          obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges t).card)
          exact Finset.disjoint_left.mp hd he he
        have hbase_pack : IsTrianglePacking G ((D.Bstar \ H) ∪ M) := by
          refine ⟨union_subset ((sdiff_subset.trans (filter_subset _ _)).trans D.hPp.1) ?_, ?_⟩
          · intro t ht; rw [mem_image] at ht; rcases ht with ⟨s, hs, rfl⟩
            exact D.hQ.1 (hmate_spec s hs).1
          · rw [coe_union]
            intro x hx y hy hne
            rcases hx with hx | hx <;> rcases hy with hy | hy
            · exact D.hPp.2 (mem_filter.mp (mem_sdiff.mp hx).1).1 (mem_filter.mp (mem_sdiff.mp hy).1).1 hne
            · exact (hM_disj_BH y hy x hx).symm
            · exact hM_disj_BH x hx y hy
            · rw [mem_coe, mem_image] at hx hy
              rcases hx with ⟨s₁, hs₁, rfl⟩; rcases hy with ⟨s₂, hs₂, rfl⟩
              exact D.hQ.2 (hmate_spec s₁ hs₁).1 (hmate_spec s₂ hs₂).1 hne
        have hw_disj_base : ∀ x ∈ (D.Bstar \ H) ∪ M, Disjoint (triEdges w) (triEdges x) := by
          intro x hx; rw [mem_union] at hx
          rcases hx with hx | hx
          · by_contra hnd; exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, hnd⟩)
          · rw [mem_image] at hx; rcases hx with ⟨s, hsH, rfl⟩; exact hnot s hsH
        have hw_not_base : w ∉ (D.Bstar \ H) ∪ M := by
          intro hm
          have hd := hw_disj_base w hm
          have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles hw)
          obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges w).card)
          exact Finset.disjoint_left.mp hd he he
        let Pp_new := insert w ((D.Bstar \ H) ∪ M)
        have hPp_new_pack := hbase_pack.insert_of_disjoint hw hw_disj_base
        have hPp_new_disjA : ∀ x ∈ Pp_new, Disjoint (triEdges x) D.EA := by
          intro x hx; rw [mem_insert, mem_union] at hx
          rcases hx with rfl | hx | hx
          · exact hw_disj_EA
          · exact D.hPp_disj_A x (mem_filter.mp (mem_sdiff.mp hx).1).1
          · rw [mem_image] at hx; rcases hx with ⟨s, hsH, rfl⟩
            exact (D.hQ_in_S (mate s) (hmate_spec s hsH).1).1
        -- EVERY triangle in `Pp_new` is type-2! So its type-2 count equals `Pp_new.card = b + 1`!
        have hall_t2 : Pp_new.filter (fun t => (triEdges t ∩ D.O').card = 2) = Pp_new := by
          rw [Finset.filter_eq_self]
          intro x hx; rw [mem_insert, mem_union] at hx
          rcases hx with rfl | hx | hx
          · exact hw2'
          · exact (mem_filter.mp (mem_sdiff.mp hx).1).2
          · rw [mem_image] at hx; rcases hx with ⟨s, hsH, rfl⟩
            exact (D.mem_STris_props (D.Q_subset_STris (hmate_spec s hsH).1)).2.2.2.1
        have hH_sub_B : H ⊆ D.Bstar := filter_subset _ _
        have hBsplit : (D.Bstar \ H).card + H.card = D.Bstar.card := by
          have := Finset.card_sdiff_add_card_inter D.Bstar H
          rwa [Finset.inter_eq_right.mpr hH_sub_B] at this
        have hgt : D.Bstar.card < (Pp_new.filter (fun t => (triEdges t ∩ D.O').card = 2)).card := by
          rw [hall_t2, card_insert_of_notMem hw_not_base, card_union_of_disjoint hdisj_sets, hM_card, hBsplit]
          omega
        have hmax := D.hPp_max Pp_new hPp_new_pack hPp_new_disjA
        change (Pp_new.filter (fun t => (triEdges t ∩ D.O').card = 2)).card < D.Bstar.card ∨
          ((Pp_new.filter (fun t => (triEdges t ∩ D.O').card = 2)).card = D.Bstar.card ∧
            Pp_new.card ≤ D.Pp.card) at hmax
        rcases hmax with hlt | ⟨heq, _⟩ <;> omega
      -- Pick `s ∈ H` such that `w` hits `t = mate s`!
      rcases hhit_some_mate with ⟨s, hsH, hwt⟩
      have hsB : s ∈ D.Bstar := (mem_filter.mp hsH).1
      have htQ : mate s ∈ D.Q := (hmate_spec s hsH).1
      have hts : ¬ Disjoint (triEdges (mate s)) (triEdges s) := (hmate_spec s hsH).2
      -- KEY: since `w` is TYPE-2, `w` hits `Bstar` ONLY at `s` (NOT at any other `s₂ ∈ Bstar.erase s`!)
      -- Proof: `w` has 2 edges in `O'`: one in `triEdges s ∩ O' ⊆ BPp`, one in `triEdges (mate s) ∩ O' ⊆ O' \ BPp`,
      -- and its 3rd edge is NOT in `O'` and NOT in `NBstar`, so NOT in `EPp` at all!
      have hw_only_s : ∀ s' ∈ D.Bstar.erase s, Disjoint (triEdges w) (triEdges s') := by
        intro s' hs'
        have hs'_ne : s' ≠ s := (mem_erase.mp hs').1
        have hs'_B : s' ∈ D.Bstar := (mem_erase.mp hs').2
        -- First show `w` has 1 edge in `triEdges s ∩ O'` and 1 edge in `triEdges (mate s) ∩ O'`
        have hws := (mem_filter.mp hsH).2
        rw [Finset.not_disjoint_iff] at hws hwt
        rcases hws with ⟨e₁, he₁w, he₁s⟩
        rcases hwt with ⟨e₂, he₂w, he₂t⟩
        have he₁_O' : e₁ ∈ D.O' := by
          by_contra hnot
          exact Finset.disjoint_left.mp hw_disj_NB he₁w
            (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨s, (mem_filter.mp hsB).1, he₁s⟩, hnot⟩)
        have he₂_O' : e₂ ∈ D.O' := by
          have hprops := D.mem_STris_props (D.Q_subset_STris htQ)
          have he₂_notNB : e₂ ∉ D.NBstar := fun hNB => Finset.disjoint_left.mp hw_disj_NB he₂w hNB
          have hm : e₂ ∈ triEdges (mate s) \ D.NBstar := mem_sdiff.mpr ⟨he₂t, he₂_notNB⟩
          rw [hprops.2.2.2.2.2] at hm
          exact (mem_inter.mp hm).2
        have he₁_ne_e₂ : e₁ ≠ e₂ := by
          intro hEq; subst hEq
          have he₁BPp : e₁ ∈ D.BPp := mem_inter.mpr ⟨mem_biUnion.mpr ⟨s, (mem_filter.mp hsB).1, he₁s⟩, he₁_O'⟩
          exact Finset.disjoint_left.mp (D.hQ_in_S (mate s) htQ).2 he₂t he₁BPp
        have hinter2 : triEdges w ∩ D.O' = {e₁, e₂} := by
          apply (Finset.eq_of_subset_of_card_le _ (by rw [card_pair he₁_ne_e₂, hw2'])).symm
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl
          · exact mem_inter.mpr ⟨he₁w, he₁_O'⟩
          · exact mem_inter.mpr ⟨he₂w, he₂_O'⟩
        rw [Finset.disjoint_left]
        intro e hew hes'
        by_cases heO' : e ∈ D.O'
        · have hm : e ∈ ({e₁, e₂} : Finset (Sym2 V)) := by rw [← hinter2]; exact mem_inter.mpr ⟨hew, heO'⟩
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact Finset.disjoint_left.mp (D.hPp.2 (mem_filter.mp hsB).1 (mem_filter.mp hs'_B).1 hs'_ne.symm) he₁s hes'
          · have heBPp : e ∈ D.BPp := mem_inter.mpr ⟨mem_biUnion.mpr ⟨s', (mem_filter.mp hs'_B).1, hes'⟩, heO'⟩
            exact Finset.disjoint_left.mp (D.hQ_in_S (mate s) htQ).2 he₂t heBPp
        · exact Finset.disjoint_left.mp hw_disj_NB hew
            (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨s', (mem_filter.mp hs'_B).1, hes'⟩, heO'⟩)
      -- NOW SHOW `mate s ∈ D.U`!
      -- If `mate s ∉ D.U`, there is `t' ∈ D.STris` with `t' ≠ mate s` sharing `r ∈ NBstar`!
      -- Then `(Bstar.erase s) ∪ {t', w}` is a packing of `b + 1` type-2 triangles in `G'`, contradiction!
      have htU : mate s ∈ D.U := by
        unfold U; classical
        refine mem_filter.mpr ⟨htQ, fun r hr t' ht'S hrt' => ?_⟩
        by_contra hne_t'
        have hr_t := (mem_inter.mp hr).1
        have hr_NB := (mem_inter.mp hr).2
        have hrs : r ∈ triEdges s := by
          rw [Finset.not_disjoint_iff] at hts
          rcases hts with ⟨r₀, hr₀t, hr₀s⟩
          have hr₀NB : r₀ ∈ D.NBstar := by
            have hEPp : r₀ ∈ D.EPp := mem_biUnion.mpr ⟨s, (mem_filter.mp hsB).1, hr₀s⟩
            exact mem_sdiff.mpr ⟨hEPp, fun hO' =>
              Finset.disjoint_left.mp (D.hQ_in_S (mate s) htQ).2 hr₀t (mem_inter.mpr ⟨hEPp, hO'⟩)⟩
          obtain ⟨u, _, hu⟩ := D.unique_NBstar_edge_of_Q htQ
          have heq : r = r₀ := (hu r ⟨hr_t, hr_NB⟩).trans (hu r₀ ⟨hr₀t, hr₀NB⟩).symm
          rwa [heq]
        have hs_ne_m : s ≠ mate s := by
          intro hEq
          have h2 : (triEdges s ∩ D.O').card = 2 := (mem_filter.mp hsB).2
          obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges s ∩ D.O').card)
          exact Finset.disjoint_left.mp (D.hQ_in_S (mate s) htQ).2 (hEq ▸ (mem_inter.mp he).1)
            (mem_inter.mpr ⟨mem_biUnion.mpr ⟨s, (mem_filter.mp hsB).1, (mem_inter.mp he).1⟩, (mem_inter.mp he).2⟩)
        have hs_ne_t' : s ≠ t' := by
          intro hEq
          have h2 : (triEdges s ∩ D.O').card = 2 := (mem_filter.mp hsB).2
          obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges s ∩ D.O').card)
          exact Finset.disjoint_left.mp (D.mem_STris_props ht'S).2.2.1 (hEq ▸ (mem_inter.mp he).1)
            (mem_inter.mpr ⟨mem_biUnion.mpr ⟨s, (mem_filter.mp hsB).1, (mem_inter.mp he).1⟩, (mem_inter.mp he).2⟩)
        have hr_not_w : r ∉ triEdges w := fun hm => Finset.disjoint_left.mp hw_disj_NB hm hr_NB
        have hw_disj_t' : Disjoint (triEdges w) (triEdges t') :=
          disjoint_third_page_of_hits_two
            (card_eq_three_of_mem_triangles (D.hPp.1 (mem_filter.mp hsB).1))
            (card_eq_three_of_mem_triangles (D.hQ.1 htQ))
            (card_eq_three_of_mem_triangles (D.mem_STris_props ht'S).1)
            (card_eq_three_of_mem_triangles hw)
            hrs hr_t hrt' hs_ne_m hs_ne_t' (Ne.symm hne_t') hr_not_w (mem_filter.mp hsH).2 hwt
        have ht'_disj_B : ∀ s' ∈ D.Bstar.erase s, Disjoint (triEdges t') (triEdges s') := fun s' hs' =>
          D.STris_disjoint_Pp_erase ht'S hsB hr_NB hrt' hrs s'
            (mem_erase.mpr ⟨(mem_erase.mp hs').1, (mem_filter.mp (mem_erase.mp hs').2).1⟩)
        have ht'_not_B : t' ∉ D.Bstar.erase s := by
          intro hm
          have hd := ht'_disj_B t' hm
          have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles (D.mem_STris_props ht'S).1)
          obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges t').card)
          exact Finset.disjoint_left.mp hd he he
        have hw_not_B : w ∉ D.Bstar.erase s := by
          intro hm
          have hd := hw_only_s w hm
          have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles hw)
          obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges w).card)
          exact Finset.disjoint_left.mp hd he he
        have hw_ne_t' : w ≠ t' := by
          intro hEq; subst hEq
          have hcard := triEdges_card_of_card_three (card_eq_three_of_mem_triangles hw)
          obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triEdges w).card)
          exact Finset.disjoint_left.mp hw_disj_t' he he
        let Pp_new := insert w (insert t' (D.Bstar.erase s))
        have hPp_new_pack : IsTrianglePacking G Pp_new := by
          apply IsTrianglePacking.insert_of_disjoint
          · exact (D.hPp.subset ((erase_subset _ _).trans (filter_subset _ _))).insert_of_disjoint
              (D.mem_STris_props ht'S).1 ht'_disj_B
          · exact hw
          · intro x hx; rw [mem_insert] at hx
            rcases hx with rfl | hx
            · exact hw_disj_t'
            · exact hw_only_s x hx
        have hPp_new_disjA : ∀ x ∈ Pp_new, Disjoint (triEdges x) D.EA := by
          intro x hx; rw [mem_insert, mem_insert] at hx
          rcases hx with rfl | rfl | hx
          · exact hw_disj_EA
          · exact (D.mem_STris_props ht'S).2.1
          · exact D.hPp_disj_A x (mem_filter.mp (mem_erase.mp hx).2).1
        have hall_t2 : Pp_new.filter (fun t => (triEdges t ∩ D.O').card = 2) = Pp_new := by
          rw [Finset.filter_eq_self]
          intro x hx; rw [mem_insert, mem_insert] at hx
          rcases hx with rfl | rfl | hx
          · exact hw2'
          · exact (D.mem_STris_props ht'S).2.2.2.1
          · exact (mem_filter.mp (mem_erase.mp hx).2).2
        have hw_not2 : w ∉ insert t' (D.Bstar.erase s) := by simp [hw_ne_t', hw_not_B]
        have hBpos : 1 ≤ D.Bstar.card := Finset.one_le_card.mpr ⟨s, hsB⟩
        have hgt : D.Bstar.card < (Pp_new.filter (fun t => (triEdges t ∩ D.O').card = 2)).card := by
          rw [hall_t2, card_insert_of_notMem hw_not2, card_insert_of_notMem ht'_not_B, card_erase_of_mem hsB]
          omega
        have hmax := D.hPp_max Pp_new hPp_new_pack hPp_new_disjA
        change (Pp_new.filter (fun t => (triEdges t ∩ D.O').card = 2)).card < D.Bstar.card ∨
          ((Pp_new.filter (fun t => (triEdges t ∩ D.O').card = 2)).card = D.Bstar.card ∧
            Pp_new.card ≤ D.Pp.card) at hmax
        rcases hmax with hlt | ⟨heq, _⟩ <;> omega
      -- Since `mate s ∈ D.U`, `oppU_t (mate s) σ` hits `w`!!
      have hhit_U : ¬ Disjoint (triEdges w) (oppU_t (mate s) σ) := by
        dsimp only [oppU_t]
        simp only [htU, ↓reduceDIte]
        exact (Classical.choose_spec (D.exists_stage2_opp_cover (mate s) htU)).2
          σ w hw hw_disj_EA h1 h6 ⟨s, hsB, hts, (mem_filter.mp hsH).2⟩ hwt
      rw [Finset.not_disjoint_iff] at hhit_U ⊢
      rcases hhit_U with ⟨e, hew, heU⟩
      exact ⟨e, hew, mem_union_right _ (mem_biUnion.mpr ⟨mate s, htU, heU⟩)⟩
  -- Step 4: Averaging over `σ : V → Bool` yields `∃ σ` with `8 * (C2 σ).card + 8*c ≤ 12*n + 16*a + 12*b + 3*h`!
  have hsum_adj : 8 * ∑ σ : V → Bool, ((C2 σ).card + D.Q.card) ≤
      (12 * D.P.card + 16 * D.A.card + 12 * D.Bstar.card + 3 * D.U.card) *
        Fintype.card (V → Bool) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_add]
    have hmul_comm : 8 * (Fintype.card (V → Bool) * D.Q.card) =
        8 * D.Q.card * Fintype.card (V → Bool) := by ring
    rw [hmul_comm]
    exact hsum_bound
  obtain ⟨σ, hσ⟩ := exists_le_of_sum_le hsum_adj
  have htau := triangleTransversalNumber_le_of_hits (hC2_hits σ)
  omega

end RandomCutBound

end TwoStageDecomp

end TuzaBound
