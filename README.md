# Tuza's Conjecture: $\tau(G) \le \frac{153}{55}\nu(G)$ (Lean 4 + Mathlib)

A self-contained, elementary, unconditionally **Lean 4 + Mathlib**–verified proof that for every finite simple graph $G$,
$$55\,\tau(G) \;\le\; 153\,\nu(G), \qquad \text{i.e.} \qquad \tau(G) \;\le\; \frac{153}{55}\,\nu(G) \;\approx\; 2.781818\,\nu(G),$$
where $\nu(G)$ is the triangle packing number (maximum number of pairwise edge-disjoint triangles) and $\tau(G)$ is the triangle transversal number (minimum number of edges meeting every triangle).

## Comparison with Prior Bounds

| Year / Author | Universal Bound | Decimal | Lean 4 Verified? |
|---|---|---|---|
| Haxell (1999) | $\frac{66}{23}\nu(G)$ | $2.869565$ | No |
| Lixing Yi (Aug 2026, `arXiv:2608.23010`) | $\frac{162+4\sqrt{3}}{59}\nu(G)$ | $2.863190$ | No |
| Sichen Wang (Sep 2026, `arXiv:2609.13831`) | $\frac{165}{59}\nu(G)$ | $2.796610$ | Yes (`tuza-lean`) |
| Tyler B. Hughes et al. (Nov 2026) | $\frac{81}{29}\nu(G)$ | $2.793103$ | Yes |
| *Wang 4-inequality theoretical wall* ($\alpha = 2$) | $\frac{39}{14}\nu(G)$ | $2.785714$ | *(LP barrier)* |
| **This work** | **$\frac{153}{55}\nu(G)$** | **$2.781818$** | **Yes (zero `sorry`, standard axioms only)** |
| Ali Uyar (Dec 2026, `aliuyar.dev`) | $< \frac{27}{10}\nu(G)$ | $2.699961$ | No (62-ineq Python LP + backtracking) |

This proof decisively sets a new **Lean 4–verified universal record** (improving Hughes's $\frac{81}{29}$ by $0.0113$, more than $3\times$ the improvement from Wang to Hughes) and **breaks through Wang's 4-inequality theoretical hard wall** ($\frac{39}{14} \approx 2.7857$), while simultaneously simplifying the entire proof by eliminating both Wang's 1-red-edge exchange lemma and Hughes's helper-arborescence coupling.

## Proof Overview

Fix a finite simple graph $G$ and form the standard two-stage decomposition:
1. Let $P$ be a maximum triangle packing ($|P| = n = \nu(G)$), $O = E(P)$ ($|O| = 3n$), $N = E(G) \setminus O$ (triangle-free).
2. Let $A$ be a maximum packing of type-1($O$) triangles ($|A| = a$), and set $G' = G - E(A)$, $O' = O \setminus E(A)$, $N' = N \setminus E(A)$.
3. Let $P'$ be a triangle packing in $G'$ maximizing first $b = |B^*|$ (number of type-2($O'$) triangles in $P'$) and then $m = |P'|$. Note $a + m \le n$ since $A \cup P'$ is a packing in $G$.
4. Set $B(P') = E(P') \cap O'$ ($|B(P')| = 3m - b$) and $\mathcal{S} = G' - B(P')$. Let $Q$ be a maximum packing of $\mathcal{S}$ ($|Q| = c$). Every $T \in Q$ shares its unique $N'$-edge $r(T)$ with a unique $S \in B^*$.
5. Let $Q_1 \subseteq Q$ ($|Q_1| = d$) be the triangles $T \in Q$ whose red edge $r(T)$ appears in some triangle of $\mathcal{S} - B(Q)$, and let $U = Q \setminus Q_1$ ($|U| = h \le c$).

We establish four elementary inequalities:

- **(I1)** $\tau(G) + a \le 3n$ — via $(O \setminus B(P_A)) \cup \mathrm{opp}(A)$ (`TuzaBound/DeterministicBounds.lean`).
- **(I2-NEW)** $8\tau(G) + 8c \le 12n + 16a + 12b + 3h$ — via uniform random vertex 2-coloring $\sigma : V \to \mathrm{Bool}$ combined with our **Private-Book Theorem** (`exists_private_book_cover` in `TuzaBound/RandomCutBound.lean`), which unconditionally lowers the per-triangle Stage-1 random-cut cost on $A$ from $\frac{5}{2}a$ down to $2a$:
  - $O_{\mathrm{mono}}(\sigma)$: $\frac{3}{2}n$
  - $O(A)_{\mathrm{cross}}(\sigma) \cup N(A)_{\mathrm{mono}}(\sigma)$: $\frac{3}{2}a$
  - Private $N(A)$-hitting triangles $F_3(T, \sigma)$ for each $T = \{u, v, x\} \in A$: $\le \frac{1}{2}a$ (Case 1: all private triangles share one leg of $T$, hit by that crossing leg with prob $\frac{1}{2}$; Case 2: private triangles exist on both legs $ux, vx$, so maximality of $A$ forces every pair to share an edge, collapsing all private triangles to $\{u, x, y\}$ and $\{v, x, y\}$ for a unique $y$, covered by the single edge $xy$ with exact prob $\frac{3}{8} < \frac{1}{2}$ in both $xy \in O$ and $xy \notin O$!)
  - Stage-2 cover: $B(B^* \setminus B^*_Q)_{\mathrm{cross}}(\sigma) \cup R(B^*)_{\mathrm{mono}}(\sigma) \cup \mathrm{opp}_U(\sigma)$: $\frac{3}{2}b - c + \frac{3}{8}h$.
- **(I3-EXACT)** $\tau(G) + c + d \le 3a + 3m$ — via $E(A) \cup (E(P') \setminus B(B^*_Q)) \cup \mathrm{opp}(Q \setminus Q_1)$ (`TuzaBound/DeterministicBounds.lean`).
- **(I4-SIMPLE)** $\tau(G) + b \le 3a + 3m + 2c + d$ — via the 3-line cover $E(A) \cup B(P') \cup B(Q) \cup R(Q_1)$ (`TuzaBound/DeterministicBounds.lean`), which achieves the optimal $c$-coefficient $2$ directly.

### Exact Integer Farkas Certificate

Summing with integer multipliers $(16, 1, 19, 12)$:
$$16(\text{I1}) + 1(\text{I2-NEW}) + 19(\text{I3-EXACT}) + 12(\text{I4-SIMPLE})$$
yields:
$$55\,\tau(G) \;\le\; 60n + 93(a + m) - 3(c - h) - 7d \;\le\; 153n \;=\; 153\,\nu(G)$$
using only $a + m \le n$, $h \le c$, and $d \ge 0$.

## Project Structure

- `TuzaBound/Defs.lean` (339 lines): `triEdges`, `IsTrianglePacking`, `IsTriangleTransversal`, `trianglePackingNumber` ($\nu$), `triangleTransversalNumber` ($\tau$), and basic triangle-intersection geometry.
- `TuzaBound/BooleanCounting.lean` (297 lines): Exact finite sums over `V → Bool` ($\frac{1}{2}$ for monochromatic/crossing edges, $\frac{3}{8}$ for the two 4-vertex opposite-edge events) and averaging pigeonhole.
- `TuzaBound/Decomposition.lean` (625 lines): `TwoStageDecomp` structure, `exists_decomp`, cardinalities, type-2/type-3 classification, and unique mate bijections `A ↪ P` and `Q ↪ B*`.
- `TuzaBound/DeterministicBounds.lean` (1239 lines): `bound_I1`, `bound_I3`, and `bound_I4`.
- `TuzaBound/RandomCutBound.lean` (1324 lines): Private-Book Theorem (`exists_private_book_cover`), Stage-2 opposite-edge cover (`exists_stage2_opp_cover`), and `bound_I2`.
- `TuzaBound/Main.lean` (42 lines): `tuza_bound_153_55` (`55 * τ(G) ≤ 153 * ν(G)`) and `tuza_bound_153_55_rat` (`(τ(G) : ℚ) ≤ (153 / 55) * ν(G)`).
- `scripts/verify_153_55.py` (350 lines): Exact rational/integer Farkas verification + adversarial finite-graph stress suite (explicit $a \ge 1, d \ge 1$ gadgets, mutations, $K_3$–$K_7$, and 455 random graphs with exact $2^{|V|}$ expectations).

## Build & Verification

```bash
# Build the Lean 4 + Mathlib project
lake build

# Verify zero sorry / admit / custom axioms
grep -rnE "\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b" TuzaBound/
lake env lean --stdin << 'EOF'
import TuzaBound
#print axioms TuzaBound.tuza_bound_153_55
#print axioms TuzaBound.tuza_bound_153_55_rat
EOF

# Run the standalone exact-Farkas & adversarial Python verifier
python3 scripts/verify_153_55.py
```

Both main theorems depend **exclusively** on Lean's three standard axioms:
`[propext, Classical.choice, Quot.sound]`.
