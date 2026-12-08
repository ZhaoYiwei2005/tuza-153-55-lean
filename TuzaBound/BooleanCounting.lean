import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic

open Finset

namespace TuzaBound

section BooleanBasic

variable {V : Type*}

/-- Whether an edge `e` is monochromatic under a 2-coloring `σ : V → Bool`. -/
def isMono (σ : V → Bool) (e : Sym2 V) : Bool :=
  Sym2.lift ⟨fun u v => decide (σ u = σ v), fun _ _ => by simp [eq_comm]⟩ e

/-- Whether an edge `e` is crossing (bichromatic) under `σ : V → Bool`. -/
def isCross (σ : V → Bool) (e : Sym2 V) : Bool :=
  !isMono σ e

@[simp]
lemma isMono_mk (σ : V → Bool) (u v : V) :
    isMono σ s(u, v) = decide (σ u = σ v) := rfl

@[simp]
lemma isCross_mk (σ : V → Bool) (u v : V) :
    isCross σ s(u, v) = decide (σ u ≠ σ v) := by
  simp [isCross, isMono_mk]

lemma isMono_iff (σ : V → Bool) (u v : V) :
    isMono σ s(u, v) = true ↔ σ u = σ v := by
  simp

lemma isCross_iff (σ : V → Bool) (u v : V) :
    isCross σ s(u, v) = true ↔ σ u ≠ σ v := by
  simp

/-- A triangle `{u, v, w}` cannot have all three edges crossing under a 2-coloring `σ`. -/
lemma not_all_cross (σ : V → Bool) (u v w : V) :
    ¬ (σ u ≠ σ v ∧ σ u ≠ σ w ∧ σ v ≠ σ w) := by
  cases h1 : σ u <;> cases h2 : σ v <;> cases h3 : σ w <;> simp

end BooleanBasic

section BooleanCounting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any single vertex `u` and target color `b`, flipping/fixing `u` shows
half of all 2-colorings satisfy `σ u = b`. -/
lemma card_filter_apply_eq (u : V) (b : Bool) :
    2 * (Finset.univ.filter (fun σ : V → Bool => σ u = b)).card = Fintype.card (V → Bool) := by
  let flip : (V → Bool) → (V → Bool) := fun σ x => if x = u then !σ x else σ x
  have hflip_inv : Function.Involutive flip := by
    intro σ; ext x; by_cases h : x = u <;> simp [flip, h]
  have hdisj : Disjoint
      (Finset.univ.filter (fun σ : V → Bool => σ u = b))
      (Finset.univ.filter (fun σ : V → Bool => σ u = !b)) := by
    rw [Finset.disjoint_filter]
    intro σ _ h1 h2; rw [h1] at h2; cases b <;> simp at h2
  have hunion :
      (Finset.univ.filter (fun σ : V → Bool => σ u = b)) ∪
      (Finset.univ.filter (fun σ : V → Bool => σ u = !b)) = Finset.univ := by
    ext σ; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    cases h : σ u <;> cases b <;> simp
  have hbij :
      (Finset.univ.filter (fun σ : V → Bool => σ u = b)).card =
      (Finset.univ.filter (fun σ : V → Bool => σ u = !b)).card := by
    refine Finset.card_bij (fun σ _ => flip σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      simp [flip, hσ]
    · intro σ₁ _ σ₂ _ h
      have := congrArg flip h
      rwa [hflip_inv σ₁, hflip_inv σ₂] at this
    · intro τ hτ
      refine ⟨flip τ, ?_, hflip_inv τ⟩
      simp only [mem_filter, mem_univ, true_and] at hτ ⊢
      simp [flip, hτ]
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, ← hbij, ← two_mul] at htot
  exact htot.symm

/-- For `u ≠ v`, exactly half of all 2-colorings make `σ u = σ v`. -/
lemma card_filter_eq_of_ne {u v : V} (huv : u ≠ v) :
    2 * (Finset.univ.filter (fun σ : V → Bool => σ u = σ v)).card = Fintype.card (V → Bool) := by
  let flip : (V → Bool) → (V → Bool) := fun σ x => if x = u then !σ x else σ x
  have hflip_inv : Function.Involutive flip := by
    intro σ; ext x; by_cases h : x = u <;> simp [flip, h]
  have hdisj : Disjoint
      (Finset.univ.filter (fun σ : V → Bool => σ u = σ v))
      (Finset.univ.filter (fun σ : V → Bool => σ u ≠ σ v)) := by
    rw [Finset.disjoint_filter]; intro σ _ h1 h2; exact h2 h1
  have hunion :
      (Finset.univ.filter (fun σ : V → Bool => σ u = σ v)) ∪
      (Finset.univ.filter (fun σ : V → Bool => σ u ≠ σ v)) = Finset.univ := by
    ext σ; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
  have hbij :
      (Finset.univ.filter (fun σ : V → Bool => σ u = σ v)).card =
      (Finset.univ.filter (fun σ : V → Bool => σ u ≠ σ v)).card := by
    refine Finset.card_bij (fun σ _ => flip σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      simp [flip, huv.symm, hσ]
    · intro σ₁ _ σ₂ _ h
      have := congrArg flip h
      rwa [hflip_inv σ₁, hflip_inv σ₂] at this
    · intro τ hτ
      refine ⟨flip τ, ?_, hflip_inv τ⟩
      simp only [mem_filter, mem_univ, true_and] at hτ ⊢
      have hne : τ u ≠ τ v := hτ
      simp only [flip, ↓reduceIte, huv.symm]
      cases h1 : τ u <;> cases h2 : τ v <;> simp_all
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, ← hbij, ← two_mul] at htot
  exact htot.symm

/-- For `u ≠ v`, exactly half of all 2-colorings make `σ u ≠ σ v`. -/
lemma card_filter_ne_of_ne {u v : V} (huv : u ≠ v) :
    2 * (Finset.univ.filter (fun σ : V → Bool => σ u ≠ σ v)).card = Fintype.card (V → Bool) := by
  have h1 := card_filter_eq_of_ne huv
  have htot :
      (Finset.univ.filter (fun σ : V → Bool => σ u = σ v)).card +
      (Finset.univ.filter (fun σ : V → Bool => σ u ≠ σ v)).card = Fintype.card (V → Bool) := by
    rw [← Finset.card_union_of_disjoint]
    · convert Finset.card_univ
      ext σ; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
    · rw [Finset.disjoint_filter]; intro σ _ h1 h2; exact h2 h1
  omega

/-- For any non-diagonal edge `e`, exactly half of all 2-colorings satisfy `isMono σ e = true`. -/
lemma card_filter_isMono {e : Sym2 V} (he : ¬ e.IsDiag) :
    2 * (Finset.univ.filter (fun σ : V → Bool => isMono σ e = true)).card =
      Fintype.card (V → Bool) := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
    simpa [isMono_iff] using card_filter_eq_of_ne huv

/-- For any non-diagonal edge `e`, exactly half of all 2-colorings satisfy `isCross σ e = true`. -/
lemma card_filter_isCross {e : Sym2 V} (he : ¬ e.IsDiag) :
    2 * (Finset.univ.filter (fun σ : V → Bool => isCross σ e = true)).card =
      Fintype.card (V → Bool) := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
    simpa [isCross_iff] using card_filter_ne_of_ne huv

/-- Helper: given 4 pairwise distinct vertices `a, b, c, d`, the restriction map
`σ ↦ (σ a, σ b, σ c, σ d)` has fibers all of equal cardinality, so for any Boolean
predicate `P : Bool → Bool → Bool → Bool → Bool`,
`16 * #{σ | P (σ a) (σ b) (σ c) (σ d)} = (#{(x,y,z,w) | P x y z w}) * Fintype.card (V → Bool)`. -/
lemma card_filter_four_distinct {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (P : Bool → Bool → Bool → Bool → Bool) :
    16 * (Finset.univ.filter (fun σ : V → Bool => P (σ a) (σ b) (σ c) (σ d) = true)).card =
      (Finset.univ.filter (fun q : Bool × Bool × Bool × Bool =>
        P q.1 q.2.1 q.2.2.1 q.2.2.2 = true)).card * Fintype.card (V → Bool) := by
  let eval : (V → Bool) → Bool × Bool × Bool × Bool :=
    fun σ => (σ a, σ b, σ c, σ d)
  let fiber (q : Bool × Bool × Bool × Bool) : Finset (V → Bool) :=
    Finset.univ.filter (fun σ => eval σ = q)
  let q0 : Bool × Bool × Bool × Bool := (false, false, false, false)
  have hfiber_eq : ∀ q : Bool × Bool × Bool × Bool, (fiber q).card = (fiber q0).card := by
    intro q
    let shift : (V → Bool) → (V → Bool) := fun σ x =>
      if x = a then xor (σ x) q.1
      else if x = b then xor (σ x) q.2.1
      else if x = c then xor (σ x) q.2.2.1
      else if x = d then xor (σ x) q.2.2.2
      else σ x
    have hshift_inv : Function.Involutive shift := by
      intro σ; ext x
      by_cases h1 : x = a
      · subst h1; simp [shift]
      by_cases h2 : x = b
      · subst h2; simp [shift, hab.symm]
      by_cases h3 : x = c
      · subst h3; simp [shift, hac.symm, hbc.symm]
      by_cases h4 : x = d
      · subst h4; simp [shift, had.symm, hbd.symm, hcd.symm]
      simp [shift, h1, h2, h3, h4]
    refine Finset.card_bij (fun σ _ => shift σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [fiber, mem_filter, mem_univ, true_and, eval] at hσ ⊢
      have h1 : σ a = q.1 := congrArg Prod.fst hσ
      have h2 : σ b = q.2.1 := congrArg (fun p => p.2.1) hσ
      have h3 : σ c = q.2.2.1 := congrArg (fun p => p.2.2.1) hσ
      have h4 : σ d = q.2.2.2 := congrArg (fun p => p.2.2.2) hσ
      simp [shift, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm, q0, h1, h2, h3, h4]
    · intro σ₁ _ σ₂ _ h
      have := congrArg shift h
      rwa [hshift_inv σ₁, hshift_inv σ₂] at this
    · intro τ hτ
      refine ⟨shift τ, ?_, hshift_inv τ⟩
      simp only [fiber, mem_filter, mem_univ, true_and, eval] at hτ ⊢
      have h1 : τ a = false := congrArg Prod.fst hτ
      have h2 : τ b = false := congrArg (fun p => p.2.1) hτ
      have h3 : τ c = false := congrArg (fun p => p.2.2.1) hτ
      have h4 : τ d = false := congrArg (fun p => p.2.2.2) hτ
      simp [shift, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm, h1, h2, h3, h4]
  have htot : Fintype.card (V → Bool) = 16 * (fiber q0).card := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (V → Bool)))
      (t := (Finset.univ : Finset (Bool × Bool × Bool × Bool)))
      (f := eval) (fun _ _ => mem_univ _)
    rw [Finset.card_univ] at hpart
    rw [hpart]
    have hsum : ∑ q : Bool × Bool × Bool × Bool, (fiber q).card = 16 * (fiber q0).card := by
      rw [Finset.sum_congr rfl (fun q _ => hfiber_eq q), Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hcard16 : Fintype.card (Bool × Bool × Bool × Bool) = 16 := by decide
      rw [hcard16]
    exact hsum
  let Q := Finset.univ.filter (fun q : Bool × Bool × Bool × Bool => P q.1 q.2.1 q.2.2.1 q.2.2.2 = true)
  have hfilt : (Finset.univ.filter (fun σ : V → Bool => P (σ a) (σ b) (σ c) (σ d) = true)).card =
      Q.card * (fiber q0).card := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun σ : V → Bool => P (σ a) (σ b) (σ c) (σ d) = true))
      (t := Q)
      (f := eval) (by
        intro σ hσ
        have hσ' : P (σ a) (σ b) (σ c) (σ d) = true := (mem_filter.mp hσ).2
        exact mem_filter.mpr ⟨mem_univ _, hσ'⟩)
    rw [hpart]
    have heq : ∀ q ∈ Q,
        ((Finset.univ.filter (fun σ : V → Bool => P (σ a) (σ b) (σ c) (σ d) = true)).filter
          (fun σ => eval σ = q)).card = (fiber q0).card := by
      intro q hq
      rw [← hfiber_eq q]
      congr 1
      ext σ
      simp only [fiber, Q, mem_filter, mem_univ, true_and, eval] at hq ⊢
      constructor
      · exact fun h => h.2
      · intro hev
        refine ⟨?_, hev⟩
        have h1 : σ a = q.1 := congrArg Prod.fst hev
        have h2 : σ b = q.2.1 := congrArg (fun p => p.2.1) hev
        have h3 : σ c = q.2.2.1 := congrArg (fun p => p.2.2.1) hev
        have h4 : σ d = q.2.2.2 := congrArg (fun p => p.2.2.2) hev
        simpa [h1, h2, h3, h4] using hq
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul]
  rw [hfilt, htot]
  ring

/-- Exact 3/8 count (Subcase 2b & Stage-2 opposite edge):
`#{σ | σ x = σ y ∧ (σ u ≠ σ x ∨ σ v ≠ σ x)} * 8 = 3 * |V → Bool|`. -/
lemma card_filter_opp_eq {u v x y : V}
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    8 * (Finset.univ.filter (fun σ : V → Bool =>
      decide (σ x = σ y ∧ (σ u ≠ σ x ∨ σ v ≠ σ x)) = true)).card =
      3 * Fintype.card (V → Bool) := by
  let P : Bool → Bool → Bool → Bool → Bool :=
    fun a b c d => decide (c = d ∧ (a ≠ c ∨ b ≠ c))
  have h := card_filter_four_distinct huv hux huy hvx hvy hxy P
  have hQ : (Finset.univ.filter (fun q : Bool × Bool × Bool × Bool =>
      P q.1 q.2.1 q.2.2.1 q.2.2.2 = true)).card = 6 := by decide
  rw [hQ] at h
  dsimp only [P] at h
  omega

/-- Exact 3/8 count (Subcase 2a of Private-Book Theorem):
`#{σ | σ x ≠ σ y ∧ (σ u = σ y ∨ σ v = σ y)} * 8 = 3 * |V → Bool|`. -/
lemma card_filter_opp_ne {u v x y : V}
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    8 * (Finset.univ.filter (fun σ : V → Bool =>
      decide (σ x ≠ σ y ∧ (σ u = σ y ∨ σ v = σ y)) = true)).card =
      3 * Fintype.card (V → Bool) := by
  let P : Bool → Bool → Bool → Bool → Bool :=
    fun a b c d => decide (c ≠ d ∧ (a = d ∨ b = d))
  have h := card_filter_four_distinct huv hux huy hvx hvy hxy P
  have hQ : (Finset.univ.filter (fun q : Bool × Bool × Bool × Bool =>
      P q.1 q.2.1 q.2.2.1 q.2.2.2 = true)).card = 6 := by decide
  rw [hQ] at h
  dsimp only [P] at h
  omega

/-- Averaging / pigeonhole over all 2-colorings `σ : V → Bool`:
if `8 * ∑ σ, f σ ≤ M * Fintype.card (V → Bool)`, then `∃ σ, 8 * f σ ≤ M`. -/
lemma exists_le_of_sum_le {f : (V → Bool) → ℕ} {M : ℕ}
    (h : 8 * ∑ σ : V → Bool, f σ ≤ M * Fintype.card (V → Bool)) :
    ∃ σ : V → Bool, 8 * f σ ≤ M := by
  by_contra hnot
  push Not at hnot
  have hsum : ∑ σ : V → Bool, (M + 1) ≤ ∑ σ : V → Bool, 8 * f σ := by
    apply Finset.sum_le_sum
    intro σ _
    exact hnot σ
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum] at hsum
  have hpos : 0 < Fintype.card (V → Bool) := Fintype.card_pos
  have : Fintype.card (V → Bool) * (M + 1) ≤ M * Fintype.card (V → Bool) := hsum.trans h
  nlinarith

end BooleanCounting

end TuzaBound
