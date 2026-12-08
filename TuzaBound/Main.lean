import TuzaBound.DeterministicBounds
import TuzaBound.RandomCutBound

namespace TuzaBound

section MainTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Main Theorem (Integer Form):** For every finite simple graph `G`,
`55 * τ(G) ≤ 153 * ν(G)`, i.e. `τ(G) ≤ (153 / 55) * ν(G) ≈ 2.781818 * ν(G)`.

Proof combines our four inequalities via the exact integer Farkas certificate `(16, 1, 19, 12)`:
- `16 × (I1)`:  `τ + a ≤ 3n`
- ` 1 × (I2)`:  `8τ + 8c ≤ 12n + 16a + 12b + 3h`
- `19 × (I3)`:  `τ + c + d ≤ 3a + 3m`
- `12 × (I4)`:  `τ + b ≤ 3a + 3m + 2c + d`
together with `a + m ≤ n` and `h ≤ c`. -/
theorem tuza_bound_153_55 (G : SimpleGraph V) :
    55 * triangleTransversalNumber G ≤ 153 * trianglePackingNumber G := by
  obtain ⟨D⟩ := TwoStageDecomp.exists_decomp G
  have h1 := D.bound_I1
  have h2 := D.bound_I2
  have h3 := D.bound_I3
  have h4 := D.bound_I4
  have ham := D.a_add_m_le_n
  have hhc := D.h_le_c
  have hP := D.hP_max
  omega

/-- **Main Theorem (Rational Form):** For every finite simple graph `G`,
`τ(G) ≤ (153 / 55) * ν(G)`. -/
theorem tuza_bound_153_55_rat (G : SimpleGraph V) :
    (triangleTransversalNumber G : ℚ) ≤ (153 / 55 : ℚ) * (trianglePackingNumber G : ℚ) := by
  have h : (55 : ℚ) * (triangleTransversalNumber G : ℚ) ≤
      (153 : ℚ) * (trianglePackingNumber G : ℚ) := by
    exact_mod_cast tuza_bound_153_55 G
  linarith

end MainTheorem

end TuzaBound
