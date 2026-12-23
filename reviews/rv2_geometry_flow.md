# rv2: M03 (Geodesic, Volume), M04 (Partition), M07 (Flow), and geodesicDist, geodesicBall, IsAreaRegularPartition, meanZeroSpace

Statements read against the PDF. Checks: `scratch/rv2_a.lean` (library names, topology of `meanZeroSpace`, axioms of Brouwer, complete proofs of `geodesicDist_self`, `dist_integralCurve_le`, null points of `normVol`, the modified partition of Lemma 3.3), `scratch/rv2_partition.py` (flow, constants, a simulation).

## Verdicts
| Module | Statements | Written proof |
|---|---|---|
| Defs (four definitions) | correct, faithful | – |
| M03 Geodesic, Volume | correct | correct; needs private lemmas (finding 2) |
| M04 Partition | true; one wrong type class (finding 1) | correct, all constants verified |
| M07 Flow | correct | correct after finding 3; uses a lemma that has no declaration (finding 4) |

No blocker. No false statement found.

## Findings
1. **`exists_null_hyperplanes` (Partition/Slices) — major.** In this Mathlib `NoAtoms μ` no longer means `μ {x} = 0`. It is now the measure-theoretic notion (every set of positive measure has a subset of strictly smaller positive measure); null points are the class `NullSingletonClass μ`. There is no instance from `NoAtoms` to `NullSingletonClass` (`inferInstance` fails, `measure_singleton` does not apply).
   So the written proof ("the diagonal is null because `μ` has no atoms") does not start, and `proposition2_3` cannot supply the hypothesis: it only knows `μ{x} ≤ b r^d → 0`. The statement is true, but the hypothesis is too strong.
   *Fix*: replace `[NoAtoms μ]` by `[NullSingletonClass μ]`, and write "with null points" in the docstring and in M04. Checked in the scratch file: with this class the function `g` of `proposition2_3` follows for `normVol d M`. STATE.md says that the agent `slices` is already working on this file: tell it now.
2. **Private lemmas of `RealSampling/Geometry/Charts` — major (interface; M03, M07, also M02).** `IsGraphChart.tangentSpaceAt_eq`, `hasFDerivAt`, `proj_fderiv`, `fderiv_mem_tangentConeAt`, `fderiv_eval` and `isOpen_openCube` are `private`, so they are not visible, and the folder must not be changed. M02 names two of them; M03 (`abs_polyFun_sub_le`, step 1: `Dg(0)w ∈ T_xM`) and M07 (tangency, step 3: `T_xM = range Dg(0)`) need them without saying so.
   Public and usable: `IsGraphChart.norm_tangentialGradient_le`, `norm_fderiv_le`, `continuous_tangentialGradient`, `proj_mem_cube`.
   *Fix*: a new file `AlgebraicDesigns/Geometry/Chart.lean` with public copies in the namespace `AlgebraicDesigns`, imported by `Geometry/Geodesic` and `Geometry/Normal`. Otherwise three agents copy the same 70 lines.
3. **`lemma3_3`, written proof — minor (gap).** The statement is for every `P` with `polyFun M P = f`, with no bound for the degree of `P`; `corollary2_6` needs `totalDegree ≤ t`. The proof applies it to `P`.
   *Fix*: add "replace `P` by `s(f)`, of degree `≤ t`: same restriction, and same `∇_M` by step 1 of `exists_gradientFlow`". State that step as a public lemma (it compiles as a statement):
   `theorem tangentialGradient_congr (hM : IsCompact M) (hs : IsSmoothSubmanifold d M) (h : polyFun M P = polyFun M Q) : tangentialGradient M P = tangentialGradient M Q`.
   It is also what the case `t = 0` uses.
4. **The lemma "recorded in M06" has no declaration — major (interface).** Step 1 of `lemma3_3` uses `|(1/N)ΣP(x_i) - ∫P| ≤ 2r(1/N)Σ‖∇_MP(x_i')‖`; `MZ/Basic.lean` does not contain it.
   *Fix*: add to `MZ/Basic.lean`, before `theorem2_4` (statement checked to compile; Theorem 2.4 follows from the first estimate, Lemma 3.3 from the second):
   ```lean
   theorem abs_sum_sub_integral_le (hM : IsCompact M) (hc : IsConnected M)
       (hs : IsSmoothSubmanifold d M) (P : MvPolynomial (Fin n) ℝ) {N : ℕ} {R : Fin N → Set M}
       (hR : IsAreaRegularPartition d M R) {r : ℝ} {y : Fin N → M}
       (hy : ∀ i, R i ⊆ geodesicBall (y i) r) {x : Fin N → M} (hx : ∀ i, x i ∈ R i) :
       ∃ x' : Fin N → M, (∀ i, geodesicDist M (y i) (x' i) ≤ 3 * r) ∧
         ∑ i, ∫ z in R i, |polyFun M P (x i) - polyFun M P z| ∂normVol d M ≤
           2 * r * ((N : ℝ)⁻¹ * ∑ i, ‖tangentialGradient M P (x' i)‖) ∧
         |(N : ℝ)⁻¹ * ∑ i, polyFun M P (x i) - ∫ z, polyFun M P z ∂normVol d M| ≤
           2 * r * ((N : ℝ)⁻¹ * ∑ i, ‖tangentialGradient M P (x' i)‖)
   ```
5. **Null points of `normVol` — minor (shared lemma missing).** Used in M04 (`proposition2_3`) and in M07 (twice). *Fix*: in `Geometry/Volume.lean`, `theorem nullSingletonClass_normVol (hM : IsCompact M) (hne : M.Nonempty) (hs : IsSmoothSubmanifold d M) (hd : 0 < d) : NullSingletonClass (normVol d M)`. Proof from `exists_normVol_ball` in the scratch file.
6. **Modified partition — minor.** Used twice in `lemma3_3`. *Fix*: one lemma, `IsAreaRegularPartition d M R → IsAreaRegularPartition d M fun i ↦ R i ∪ {x i}` under `[NullSingletonClass (normVol d M)]`; complete proof in the scratch file.
7. **`Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le` (M07) — minor.** Deprecated (2026-10-31). *Fix*: `Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le`.
8. **`exists_finset_separated_cover` (M04, step 1) — minor.** It is not in the vendored folder, only in `../MR3805019/RealSampling/Estimates/Carleson.lean`, which cannot be imported. *Fix*: say "copy it as a private lemma in `Partition/Ahlfors`". It gives distances `≥ δ` and a cover with `<`; for the nuclei (step 5, distances `> 4c_1ν`) apply it with `5c_1ν` and put `5` for `4` in the choice of `c_1`, or note that `≥ 4c_1ν` is enough: the open balls of radius `ρ_1 < 2c_1ν` are still disjoint.
9. **M04, small points — minor.** (a) "`δ` is less than whatever is needed below": `4δ ≤ 1` and `N_0 ≥ 1` are enough; write this (for `N = 0` the conclusion is false). (b) For the null spheres use `Measure.countable_meas_level_set_pos` with `g = dist · x`, and `frontier_ball_subset_sphere`. (c) "Tutte-type leftovers" means nothing here; delete.
10. **M07 — minor.** The retraction `x/max(1,|x|)` of Viability and `v/max(|v|,ε)` of Moving have the same Lipschitz estimate (`2/ε`). *Fix*: one public lemma in `Flow/Viability`.
11. **`geodesicDist`, docstring — minor.** Say that the value is `0` if no curve of finite length joins the points. It does not occur for the compact connected `M` of the statements.

## What was verified
**Definitions.** `geodesicDist`: the infimum over continuous curves of the variation is the Riemannian distance; `geodesicDist_self` and `geodesicDist_comm` are true without hypotheses, the triangle inequality needs finiteness and has the hypotheses for it. `IsAreaRegularPartition` is the definition of p. 239–240. `meanZeroSpace` carries the subtype topology of the product topology (`rfl`); it is Hausdorff and finite-dimensional, so every linear map from it is continuous (checked). So `Continuous x` in `lemma3_3` is the continuity of the paper and is what M08 needs.

**M03.** `C = max(2, D_0/ρ)`, `D_0 = 2ρ + max D(a_i,a_j)`: correct. The mean value inequality is right with the bound in the ball of radius `r` around `x`, because curves of length `< r` from `x` stay in it. `d = 0` and `r ≤ 0` give no problem.

**M04.** Each step was done by hand, and the inequalities also with 20000 random `(a,b,d)`:
* order `c_3 → D → Q → c_1 → N_0`, dependence only on `a, b, d`; `a ≤ b`; all the radii where the lower bound is used are `≤ 1`;
* `Nμ(V_k) ≥ 2`, `q_k ≥ 1`, `q_k ≤ b(2c_3)^d + D ≤ Q`; nuclei in `B(y_k, 0.083δ) ⊆ core_k`, disjoint, total measure `≤ 1/(2N)`; room for the leftovers `3/(2N) > φ_k/N`;
* the cells are disjoint and cover; the graph is connected (here connectedness of `X` is used); the pieces `W_k` have measure `q_k/N`, and lose only the `L_k` with `par k = k`, which are null;
* closures: null intersections, measure `1/N`, union `X`; outer radius `(4 + 1/16)δ ≤ 5δ`.
* Flow: 3000 random connected graphs with exact rational weights, no failure. Simulation on the circle (`c_3 = 16`, `N = 40, 100, 333`): all the pieces have integer weight, total `N`, and stay within `2.75δ` of the centre (bound `4δ`). The simulation checks the flow, the cells and the leftovers, not the nuclei and the slices.

**M07.** `theorem2_7`: correct, also for `n = 0`. `TauCeti.brouwerFixedPoint_closedBall` exists, with the three standard axioms only. Viability: the extension, Picard–Lindelöf on `[0,T]` with `a = T`, the Dini estimate and the Gronwall lemma fit the hypotheses of the Mathlib lemmas; `T = 0` is fine. `dist_integralCurve_le`: proved in the scratch file.
Lemma 3.3: the order is `K` (independent of `c_2`), then `c_1, c_2, N_0`, then `c_2' = (6K²+4)c_2`, then `A_1(c_2')`, then `A`; it is legitimate because `corollary2_6` has `∃ K, ∀ c₂, ∃ A`. Distances: `x_i'` at `≤ 3ρ`, `y_i(s)` at `≤ 6K²ρ`, both `< c_2'N^{-1/d}` strictly. `s_0/(2K) - 2Kρ = Kρ > 0`; `v²/max(v,ε) ≥ v - ε`.

**Library names.** All the names in M03, M04, M07 exist, except as said in 2, 7 and 8.

## For NOTEBOOK.md
* **New: Lemma 3.3, p. 245, order of the constants.** Corollary 2.6 is applied to partitions with outer constant `c_2'`, which depends on `K_M` (`s_0 = 3K_M²‖R‖`), but `A` is taken from Corollary 2.6 for the original partition, and in Theorem 2.4 `A = (4Cc_2)^d` depends on `c_2` (p. 242). *Fix*: `K_M` does not depend on `c_2`; choose `A` after `c_2'`.
* Optional precision: in (2), p. 240, the centres of the balls are not specified; `proposition2_3` proves it with the same centre for both.
* Items 6, 7 and 8 of the present Section 1 agree with my reading. In item 3.4, `max(s,ε)` is confirmed.
