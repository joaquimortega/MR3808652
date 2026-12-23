# M10 `Examples/Grassmannian`
`G = grassmannian k m ⊂ ℝ^{m²}` via `toMatrix` (a linear isometry for the Frobenius norm); `d = k(m-k)`. Work with matrices `A : Matrix (Fin m) (Fin m) ℝ` or with operators; transfer at the end.
**`grassmannian_eq_zeroSet`**: evaluate the polynomials entry by entry.
1. *Compact*: closed; bounded: `Σ_{ij}A_{ij}² = tr(AᵀA) = tr A = k`.
2. *Nonempty*: `diag(1,…,1,0,…,0)` with `k` ones (`k ≤ m`).
3. *Connected*. For `v ≠ 0` let `r_v` be the reflection. *Claim*: `A` and `r_vAr_v` are joined by a path in `G`. Write `v = b + c`, `b ∈ V = range A`, `c ∈ Vᗮ`. If `b = 0` or `c = 0`, `r_vAr_v = A`. Otherwise with `b₀ = b/|b|`, `c₀ = c/|c|`, `w_θ = cos θ b₀ + sin θ c₀`, `A_θ = A - b₀b₀ᵀ + w_θw_θᵀ ∈ G` (projection on `(V∩b^⊥) ⊕ ℝw_θ`), and `r_vb₀ = w_θ` up to sign for some `θ`, and `r_v` fixes `V ∩ b^⊥` pointwise, so `r_vAr_v = A_θ`.
   Every orthogonal matrix is a product of reflections (Mathlib `LinearIsometryEquiv.reflections_generate`), so by induction `A` and `OAOᵀ` are joined. If `A, C ∈ G`, their ranges have the same dimension `k` (rank = trace for a projection), an isometry between the ranges extends to `O : ℝᵐ → ℝᵐ` (`LinearIsometry.extend`), and `C = OAOᵀ`; so `G` is path connected (`IsPathConnected`, `JoinedIn.trans`).
4. *Submanifold of dimension `k(m-k)`* (no blocks, no transport to `diag(1,…,1,0,…,0)`). Fix `A ∈ G` and `H_A = {B : B = (1-A)BA}`. For `B ∈ H_A`: `J = A + B`, `S = 1 + BᵀB` (positive definite, so invertible), `g(B) = J S⁻¹ Jᵀ`.
   - `AB = 0`, `BA = B`, so `JᵀJ = A + BᵀB = SA = AS`; hence `g(B)² = g(B)`, `g(B)ᵀ = g(B)`, `tr g(B) = tr(S⁻¹SA) = k`. `g` is smooth (matrix inverse, `det S ≠ 0`), `g(0) = A`.
   - `U = {X : det(AXA + 1 - A) ≠ 0}` is open, contains `A`; `h(X) = (1-A)XA(AXA + 1 - A)⁻¹ ∈ H_A` is smooth on `U`, and `h(g(B)) = B`, `g(B) ∈ U` (`Ag(B)A + 1 - A = S⁻¹A + 1 - A`, with inverse `SA + 1 - A`). So `Dg` is injective.
   - *Image* `g(H_A) = G ∩ U`: if `X ∈ G ∩ U`, `T = AXA + 1 - A`, `B = h(X)`: `JT = XA`, so `XJ = XXAT⁻¹ = J`, `X g(B) = g(B) = g(B)X`. `X - g(B)` is symmetric and idempotent with trace `0`; the sum of the squares of its entries is its trace, so `X = g(B)`.
   - *Dimension*: `B ↦ (1-A)BA` is a projection on `H_A` with trace `tr(1-A)tr(A) = (m-k)k` (`LinearMap.IsProj.trace`). Choose a linear isomorphism `ℝ^d ≅ H_A`.
5. *Rank*. The gradients of the equations at `A` span the orthogonal of the kernel of the differential `H ↦ (Hᵀ - H, AH + HA - H, tr H)`. For `T = {H = Hᵀ : AH + HA = H}`: `AHA = 0` and `(1-A)H(1-A) = 0`, so `tr H = 0` automatically, and `H ↦ (1-A)HA` is a bijection of `T` with `H_A`, with inverse `B ↦ B + Bᵀ`. So `dim T = k(m-k)` and the span has dimension `m² - k(m-k)`.
`k(m-k)` in `ℕ`; the cases `k = 0`, `k = m` (one point, dimension `0`) are included.
**`exists_isDesign_grassmannian`**: `theorem2_2` and `proposition2_1`.

## Implementation notes
- Files: matrix facts (chart, tangent space) in `Examples/GrassmannianChart`, path connectedness in `Examples/GrassmannianConnected`, the theorems in `Examples/Grassmannian`.
- SIMPLIFICATION (step 3): `r_v b₀ = w_θ` exactly for a suitable `θ`; no sign is needed.
- Step 4: the chart is defined on all of `H_A`, so the parameter domain is `univ`.
- Names: `fderiv_{symm,idem,trace}_eq` are now `fderiv_grassmannianPoly_{inl,inr_inl,inr_inr}`; `finrank_span_gradient` is `finrank_span_gradient_grassmannianPoly`; `one_sub_mul_self` and `inv_chartGram_mul` are gone (Mathlib `IsIdempotentElem.one_sub`, private `inv_mul_comm`).
