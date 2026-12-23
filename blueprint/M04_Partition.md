# M04 Partitions (Proposition 2.3; theorem of Gigante and Leopardi [18, Theorem 2])

The paper quotes [18] and [28]. Here is a direct proof. The leftovers of the cells are organized by an integer flow on a graph (no recursion on the sets), and closed sets are obtained as closures of sets with null boundary.
## `Partition/Tree`: `exists_integer_flow`
Induct on the number of vertices. `|V| = 1`: `a = N ∈ ℤ`, `par v = v`, `φ = 0`. `|V| > 1`: a finite connected graph has a vertex `v` such that `V \ {v}` is connected (`SimpleGraph.Connected.exists_connected_induce_compl_singleton_of_finite_nontrivial`). Let `w` be a neighbour of `v`, `φ v = fract(a v)`, `par v = w`; on `V \ {v}` put `a' = a` except `a' w = a w + φ v`. The sum of `a'` is `N - ⌊a v⌋ ∈ ℤ`.
Apply the induction hypothesis to `G.induce {v}ᶜ`, extend `par`, `φ`. At `v`: `a v - fract(a v) + 0 ∈ ℤ`, because no `u` has `par u = v` (values in `{v}ᶜ`, and `par v = w ≠ v`). At `u ≠ v`: the same number as for `a'`. (For the induction generalize over types of cardinality `k` in the same universe.)
## `Partition/Slices`
**`exists_null_hyperplanes`.** For `v ∈ E` put `S(v) = (μ×μ){(x,y) : ⟨v, x-y⟩ = 0}`. Tonelli for a finite measure `λ` on `E` (Lebesgue measure on the unit ball): `∫S(v)dλ(v) = ∬λ{v : ⟨v,x-y⟩ = 0}dμdμ`. For `x ≠ y` the hyperplane `{v : ⟨v,x-y⟩=0}` is a proper subspace, null for Lebesgue measure (`Measure.addHaar_submodule`); the diagonal is null for `μ×μ` because the points are null (`NullSingletonClass`; in this Mathlib `NoAtoms` is another notion). So the integral is `0` and there is `v` with `S(v) = 0`
(`λ ≠ 0`). For `c ∈ ℝ`, `H = {x : ⟨v,x⟩ = c}` satisfies `H × H ⊆ {⟨v,x-y⟩=0}`, `μ(H)² ≤ S(v) = 0`. (The set is closed, so measurable.) If `E` is trivial, `μ` is zero, as the only point is null.
**`exists_slices`.** `F(c) = μ.real(S ∩ {g ≤ c})` is continuous (level sets are null: right continuity by decreasing intersections, left limits `μ(S ∩ {g < c}) = F(c)`; or: it is the cdf of the image measure `g_*(μ|_S)`, without atoms), nondecreasing, tends to `0` and `μ.real S` at `∓∞`.
Induct on `q`: for `q = 0`, `μ(S) = 0`. For `q+1`: `0 ≤ m_0 ≤ μ.real S`. If `0 < m_0 < μ.real S` choose `c` with `F(c) = m_0` (`intermediate_value_univ`), `T_0 = S ∩ {g ≤ c}`, `S' = S ∩ {g > c}`; if `m_0 = 0`, `T_0 = ∅`, `S' = S`; if `m_0 = μ.real S`, `T_0 = S`, `S' = ∅`. The boundary of `{g ≤ c}` is contained in the null set `{g = c}` (`frontier_le_subset_eq`), and `∂(A∩B) ⊆ ∂A ∪ ∂B` (`frontier_inter_subset`). Apply induction to `S'`.
## `Partition/Ahlfors`: `exists_partition_of_ahlfors`
Call *good* a measurable set with null boundary. Good sets are an algebra (`frontier_inter_subset`, `frontier_union_subset`, `frontier_compl`). For each `x` all but countably many `r` have `μ(sphere x r) = 0` (disjoint sets of a finite measure: `Measure.countable_meas_pos_of_disjoint_iUnion` or `Set.Countable` of the atoms of the image of `μ` by `dist x`), and then `ball x r` is good.
Note `a ≤ b` (evaluate at a small `r`), so `b > 0`. `ν = N^{-1/d}`, so `ν^d = 1/N`. Constants, in this order (all depend only on `a, b, d`):
* `c_3 ≥ 1` with `a(c_3/8)^d ≥ 2`; `δ = c_3ν`; take `N_0 ≥ 1` so that `4δ ≤ 1` for `N ≥ N_0`.
* `D` a bound for the number of `δ`-separated points in a ball of radius `6δ`: the balls of radius `δ/2` are disjoint, `D·a(δ/2)^d ≤ b(7δ)^d`, `D = ⌈14^db/a⌉`. `Q = ⌈b(2c_3)^d⌉ + D + 1`, a bound for the numbers `q_k` below.
* `c_1 ≤ c_3/100` so small that every ball of radius `δ/16` contains `Q` points with mutual distances `> 4c_1ν`, and `Qb(2c_1)^d ≤ 1/2`. (Distances `≥ 4c_1ν` are enough below.) (A maximal `4c_1ν`-separated subset `T` of `ball(y,δ/16)`: the closed balls of radius `4c_1ν` with centres in `T` cover it, so `|T|b(4c_1ν)^d ≥ a(δ/16)^d`, `|T| ≥ (a/b)(c_3/(64c_1))^d ≥ Q`.)
Steps for `N ≥ N_0`:
1. *Net.* `Y` a maximal `δ`-separated finite set (`X` compact; Mathlib `Metric.exists_…IsSeparated…` or `RealSampling.exists_finset_separated_cover`, in `../MR3805019/RealSampling/Estimates/Carleson.lean`, to be copied as a private lemma with provenance): distances `≥ δ`, and the balls `B(y,δ)`, `y ∈ Y`, cover (`dist < δ`).
2. *Cells.* Choose `δ' ∈ (δ, 2δ)` and `δ'' ∈ (δ/8, δ/4)` with `μ(sphere y δ') = μ(sphere y δ'') = 0` for all `y ∈ Y` (countably many exceptions: `Measure.countable_meas_level_set_pos` with `dist · y`; `frontier_ball_subset_sphere`). Number `Y = {y_1..y_K}`; `core_k = B(y_k,δ'')` (disjoint), `V_k = core_k ∪ (B(y_k,δ') \ (∪_jcore_j ∪ ∪_{j<k}B(y_j,δ')))`. The `V_k` are good, disjoint, cover `X`, `B(y_k,δ/8) ⊆ core_k ⊆ V_k ⊆ B(y_k,2δ)`, `μ(V_k) ≥ a(δ/8)^d ≥ 2/N`.
3. *Graph* on `{1..K}`: `k ~ j` if `k ≠ j` and `d(y_k,y_j) < 2δ`. It is connected: if `A` is a set of vertices closed under adjacency, `∪_{k∈A}B(y_k,δ)` and `∪_{k∉A}B(y_k,δ)` are open, cover `X` and are disjoint, so one is empty.
4. *Flow.* `a_k = Nμ(V_k)`, sum `N`. `exists_integer_flow` gives `par`, `φ` and integers `q_k = a_k - φ_k + Σ_{par u=k}φ_u ≥ a_k - 1 ≥ 1`. The number of `u ≠ k` with `par u = k` is `≤ D`, so `q_k ≤ b(2c_3)^d + D ≤ Q`. `Σq_k = N` (sum the identities).
5. *Nuclei.* In `B(y_k,δ/16)` choose `Q` points `z_{k,1..Q}` with distances `> 4c_1ν`, and `ρ_1 ∈ (c_1ν, 2c_1ν)` with all the spheres `S(z_{k,l},ρ_1)` null. `K_{k,l} = B(z_{k,l},ρ_1)`, `l ≤ q_k`, are disjoint, contained in `core_k`, of total measure `≤ Qb(2c_1)^d/N ≤ 1/(2N)`, good.
6. *Leftovers.* `V_k' = V_k \ ∪_{l≤q_k}K_{k,l}` is good, `μ(V_k') ≥ 2/N - 1/(2N) > φ_k/N`. `exists_slices` with two pieces: a good `L_k ⊆ V_k'` with `μ(L_k) = φ_k/N`.
7. *Pieces.* `W_k = (V_k \ L_k) ∪ ∪_{u≠k, par u=k}L_u`, `μ(W_k) = q_k/N`. The `W_k` are disjoint and cover `X` up to a null set (up to nothing except the `L_k` with `par k = k`, which have measure `φ_k/N = 0`). `S_k = W_k \ ∪_{l≤q_k}K_{k,l}` is good, of measure `Σ_{l≤q_k}(1/N - μ(K_{k,l}))` with positive terms; cut it with `exists_slices` in `T_{k,l}`, `μ(T_{k,l}) = 1/N - μ(K_{k,l})`. `A_{k,l} = K_{k,l} ∪ T_{k,l}`.
8. *Closures.* `R_{k,l} = closure(A_{k,l})`: closed; `μ(R) = μ(A) = 1/N` as `A` is good; `R ∩ R' ⊆ (A∩A') ∪ ∂A ∪ ∂A'` is null; the union is closed and has full measure, and `μ` is positive on open sets (`hlb`), so it is `X`. `B(z_{k,l},c_1ν) ⊆ R_{k,l}`. `V_k ⊆ B(y_k,2δ)` and `L_u ⊆ B(y_u,2δ) ⊆ B(y_k,4δ)`, so `R_{k,l} ⊆ closedBall(z_{k,l},5δ)`, `c_2 = 5c_3`.
9. *Numbering*: `Σ_kFin q_k ≃ Fin N` (`Fintype.equivFinOfCardEq`).
## `Partition/Basic`: `proposition2_3`
`X = M` with the distance of `ℝⁿ`, `μ = normVol d M`: Ahlfors regular by `exists_normVol_ball`. Points are null: `nullSingletonClass_normVol`; the same holds for the image of `μ` in `ℝⁿ` (`Measure.map_apply`, `Set.Subsingleton.measure_zero`): `exists_null_hyperplanes` gives `v`, `g(x) = ⟨v,x⟩`. From balls of `ℝⁿ` to geodesic balls: `exists_geodesicDist_le`: `geodesicBall x r ⊆ ball x r`, `closedBall x r ⊆ geodesicBall x (2Cr)`. New constants `c_1`, `2Cc_2`.
For `d = 0` the proposition is false for `N ≥ 2` (`M` is a point).

## Implementation notes
* `exists_null_hyperplanes` needs no separate case for the trivial space.
* `exists_slices`: continuity of `F` follows from dominated convergence; the three cases of the
  first cut are the private lemma `exists_slice`.
* The degree bound is `D ≥ b 6^d / a` (balls of radius `δ / 2` around the neighbours lie in the
  closed ball of radius `3 δ`).
* It is not used that the `W k` cover the space up to a null set (the `N` final sets are disjoint
  of measure `1 / N`), nor that the integers `q k` are positive.
