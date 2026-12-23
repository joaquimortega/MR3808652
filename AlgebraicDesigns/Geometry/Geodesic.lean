/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Defs
public import RealSampling.Geometry.Volume

/-!
# The geodesic distance

On a compact connected submanifold the geodesic distance is finite and comparable to the distance
of `ℝⁿ`, and a polynomial satisfies the mean value inequality with its tangential gradient along
the curves of `M`. See `blueprint/M03_Geodesic.md`.

## Implementation notes

* The proofs work with the infimum `pathDist` of the lengths in `[0, ∞]`; `geodesicDist` is its
  real part.
* NOTEBOOK: in (5) of the paper the inequality `|∇_M P(x_i')| ≥ |∇_M P|` is needed on a geodesic
  between points of `R_i`, not only on `R_i`. The maximum on a ball that contains `R_i` is enough:
  `abs_polyFun_sub_le` asks for the bound on the whole geodesic ball.
* SIMPLIFICATION: `tangentialGradient_congr` compares the differentials of `P ∘ g` and `Q ∘ g` in
  a chart, without linearity of `tangentialGradient`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n d : ℕ} {M : Set (Rn n)}

/-- `γ` is a curve of `M` from `x` to `y`, parametrized by `[0, 1]`. -/
private def IsPath (M : Set (Rn n)) (x y : M) (γ : ℝ → Rn n) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) M ∧ γ 0 = x ∧ γ 1 = y

/-- The infimum in `[0, ∞]` of the lengths of the curves of `M` from `x` to `y`. -/
private def pathDist (M : Set (Rn n)) (x y : M) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → Rn n) (_ : IsPath M x y γ), eVariationOn γ (Icc 0 1)

private theorem geodesicDist_eq (x y : M) : geodesicDist M x y = (pathDist M x y).toReal := rfl

private theorem pathDist_le {x y : M} {γ : ℝ → Rn n} (h : IsPath M x y γ) :
    pathDist M x y ≤ eVariationOn γ (Icc 0 1) := iInf₂_le γ h

private theorem edist_le_pathDist (x y : M) : edist x y ≤ pathDist M x y := by
  refine le_iInf₂ fun γ h ↦ ?_
  have := eVariationOn.edist_le γ (s := Icc (0 : ℝ) 1) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  rwa [h.2.2.1, h.2.2.2] at this

private theorem pathDist_self (x : M) : pathDist M x x = 0 := by
  refine le_antisymm ((pathDist_le (γ := fun _ ↦ (x : Rn n))
    ⟨continuousOn_const, fun _ _ ↦ x.property, rfl, rfl⟩).trans_eq
    (eVariationOn.constant_on ?_)) bot_le
  rintro a ⟨_, _, h⟩ b ⟨_, _, h'⟩
  exact h.symm.trans h'

private theorem pathDist_comm_le (x y : M) : pathDist M x y ≤ pathDist M y x := by
  refine le_iInf₂ fun γ h ↦ ?_
  set φ : ℝ → ℝ := fun s ↦ 1 - s
  have hφ : MapsTo φ (Icc 0 1) (Icc 0 1) := fun s hs ↦
    ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
  have hp : IsPath M x y (γ ∘ φ) := by
    refine ⟨h.1.comp (continuous_const.sub continuous_id).continuousOn hφ, h.2.1.comp hφ, ?_, ?_⟩
    · simp [φ, h.2.2.2]
    · simp [φ, h.2.2.1]
  refine (pathDist_le hp).trans ?_
  rw [eVariationOn.comp_eq_of_antitoneOn γ φ fun a _ b _ hab ↦ sub_le_sub_left hab 1]
  exact eVariationOn.mono γ hφ.image_subset

private theorem pathDist_triangle (x y z : M) :
    pathDist M x z ≤ pathDist M x y + pathDist M y z := by
  conv_rhs => unfold pathDist
  simp only [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun γ₂ h₂ ↦ le_iInf₂ fun γ₁ h₁ ↦ ?_
  set γ : ℝ → Rn n := fun s ↦ if s ≤ 1 / 2 then γ₁ (2 * s) else γ₂ (2 * s - 1) with hγ
  have e₁ : EqOn γ (γ₁ ∘ fun s ↦ 2 * s) (Icc 0 (1 / 2)) := fun s hs ↦ ite_eq_left hs.2
  have e₂ : EqOn γ (γ₂ ∘ fun s ↦ 2 * s - 1) (Icc (1 / 2) 1) := fun s hs ↦ by
    rcases hs.1.eq_or_lt with h | h
    · subst h
      norm_num [hγ, h₁.2.2.2, h₂.2.2.1]
    · exact ite_eq_right h.not_ge
  have m₁ : MapsTo (fun s : ℝ ↦ 2 * s) (Icc 0 (1 / 2)) (Icc 0 1) := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have m₂ : MapsTo (fun s : ℝ ↦ 2 * s - 1) (Icc (1 / 2) 1) (Icc 0 1) := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hu : Icc (0 : ℝ) (1 / 2) ∪ Icc (1 / 2) 1 = Icc 0 1 :=
    Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  have hp : IsPath M x z γ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hu]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact (h₁.1.comp (continuous_const.mul continuous_id).continuousOn m₁).congr e₁
      · exact (h₂.1.comp ((continuous_const.mul continuous_id).sub
          continuous_const).continuousOn m₂).congr e₂
    · rw [← hu]
      rintro s (hs | hs)
      · rw [e₁ hs]; exact h₁.2.1 (m₁ hs)
      · rw [e₂ hs]; exact h₂.2.1 (m₂ hs)
    · rw [e₁ (left_mem_Icc.2 (by norm_num))]
      simp [h₁.2.2.1]
    · rw [e₂ (right_mem_Icc.2 (by norm_num))]
      norm_num [h₂.2.2.2]
  have key := eVariationOn.Icc_add_Icc γ (s := univ) (a := 0) (b := 1 / 2) (c := 1)
    (by norm_num) (by norm_num) (mem_univ _)
  simp only [univ_inter] at key
  refine (pathDist_le hp).trans ?_
  rw [← key, eVariationOn.eq_of_eqOn e₁, eVariationOn.eq_of_eqOn e₂,
    eVariationOn.comp_eq_of_monotoneOn γ₁ _ fun a _ b _ hab ↦ by
      exact mul_le_mul_of_nonneg_left hab zero_le_two,
    eVariationOn.comp_eq_of_monotoneOn γ₂ _ fun a _ b _ hab ↦ by
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left hab zero_le_two) 1]
  exact add_le_add (eVariationOn.mono γ₁ m₁.image_subset) (eVariationOn.mono γ₂ m₂.image_subset)

/-- The length of a Lipschitz curve. -/
private theorem eVariationOn_le_of_lipschitzOnWith {γ : ℝ → Rn n} {K : ℝ≥0} {s : ℝ}
    (hγ : LipschitzOnWith K γ (Icc 0 s)) :
    eVariationOn γ (Icc 0 s) ≤ K * ENNReal.ofReal s := by
  refine (hγ.comp_eVariationOn_le (g := id) (s := Icc 0 s) (mapsTo_id _)).trans
    (mul_le_mul' le_rfl ?_)
  simp

/-- Two close points of `M` are joined by a short curve. -/
private theorem exists_pathDist_le_local (hM : IsCompact M) (hs : IsSmoothSubmanifold d M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y : M, dist x y ≤ ρ → pathDist M x y ≤ ENNReal.ofReal (2 * dist x y) := by
  obtain ⟨ρ, hρ, -, hchart⟩ := exists_graphChart hM hs
  refine ⟨ρ, hρ, fun x y hxy ↦ ?_⟩
  obtain ⟨P, g, h⟩ := hchart x x.property
  have hya : dist (y : Rn n) x ≤ dist x y := by rw [dist_comm x, Subtype.dist_eq]
  obtain ⟨-, hgu⟩ := h.proj_mem_cube y.property le_rfl (hya.trans hxy)
  set u := P ((y : Rn n) - x)
  have hun : ‖u‖ ≤ dist x y := by
    calc ‖u‖ ≤ 1 * ‖(y : Rn n) - x‖ := P.le_of_opNorm_le h.norm_le _
      _ ≤ dist x y := by rwa [one_mul, ← dist_eq_norm]
  have hcube : ∀ t ∈ Icc (0 : ℝ) 1, t • u ∈ cube d ρ := fun t ht i ↦ by
    refine (PiLp.norm_apply_le (t • u) i).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hun.trans hxy)
  have hlip : LipschitzOnWith (2 * dist x y).toNNReal (fun t : ℝ ↦ g (t • u)) (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    refine (h.dist_le _ (hcube a ha) _ (hcube b hb)).trans ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, mul_assoc,
      mul_comm (dist x y)]
    gcongr
  have hp : IsPath M x y (fun t : ℝ ↦ g (t • u)) := by
    refine ⟨hlip.continuousOn, fun t ht ↦ h.mem _ (hcube t ht), ?_, ?_⟩
    · simp [h.map_zero]
    · simp [hgu]
  refine (pathDist_le hp).trans ((eVariationOn_le_of_lipschitzOnWith hlip).trans_eq ?_)
  rw [ENNReal.ofReal_one, mul_one]
  rfl

/-- The infimum of the lengths is finite, and at most a constant times the distance of `ℝⁿ`. -/
private theorem exists_pathDist_le (hM : IsCompact M) (hc : IsConnected M)
    (hs : IsSmoothSubmanifold d M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : M, pathDist M x y ≤ ENNReal.ofReal (C * dist x y) := by
  obtain ⟨ρ, hρ, hloc⟩ := exists_pathDist_le_local hM hs
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have : ConnectedSpace M := isConnected_iff_connectedSpace.1 hc
  have hnear : ∀ x y : M, dist x y < ρ → pathDist M x y < (∞ : ℝ≥0∞) := fun x y h ↦
    (hloc x y h.le).trans_lt ENNReal.ofReal_lt_top
  have htrans : ∀ x y z : M, pathDist M x y < (∞ : ℝ≥0∞) → pathDist M y z < (∞ : ℝ≥0∞) →
      pathDist M x z < (∞ : ℝ≥0∞) :=
    fun x y z h h' ↦ (pathDist_triangle x y z).trans_lt (ENNReal.add_lt_top.2 ⟨h, h'⟩)
  have hfin : ∀ x y : M, pathDist M x y < (∞ : ℝ≥0∞) := fun x y ↦ by
    have hclopen : IsClopen {z : M | pathDist M x z < (∞ : ℝ≥0∞)} := by
      constructor
      · rw [← isOpen_compl_iff, Metric.isOpen_iff]
        refine fun z hz ↦ ⟨ρ, hρ, fun w hw hxw ↦ hz ?_⟩
        exact htrans x w z hxw (hnear w z hw)
      · rw [Metric.isOpen_iff]
        refine fun z hz ↦ ⟨ρ, hρ, fun w hw ↦ htrans x z w hz (hnear z w ?_)⟩
        rwa [dist_comm]
    have h := hclopen.eq_univ ⟨x, show pathDist M x x < (∞ : ℝ≥0∞) by simp [pathDist_self]⟩
    exact h.symm.subset (mem_univ y)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun a : M ↦ ball a ρ)
    (fun _ ↦ isOpen_ball) fun x _ ↦ mem_iUnion.2 ⟨x, mem_ball_self hρ⟩
  set S := ∑ a ∈ t, ∑ b ∈ t, pathDist M a b with hS
  have hSfin : S ≠ (∞ : ℝ≥0∞) :=
    ENNReal.sum_ne_top.2 fun a _ ↦ ENNReal.sum_ne_top.2 fun b _ ↦ (hfin a b).ne
  set D := 2 * ρ + S.toReal + 2 * ρ with hD
  have hbound : ∀ x y : M, pathDist M x y ≤ ENNReal.ofReal D := fun x y ↦ by
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    have h1 : pathDist M x a ≤ ENNReal.ofReal (2 * ρ) :=
      (hloc x a (le_of_lt hxa)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_of_lt hxa) zero_le_two))
    have hby : dist b y ≤ ρ := by rw [dist_comm]; exact le_of_lt hyb
    have h3 : pathDist M b y ≤ ENNReal.ofReal (2 * ρ) :=
      (hloc b y hby).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hby zero_le_two))
    have h2 : pathDist M a b ≤ ENNReal.ofReal S.toReal := by
      rw [ENNReal.ofReal_toReal hSfin, hS]
      exact (Finset.single_le_sum (f := fun b ↦ pathDist M a b) (fun _ _ ↦ zero_le) hb).trans
        (Finset.single_le_sum (f := fun a ↦ ∑ b ∈ t, pathDist M a b) (fun _ _ ↦ zero_le) ha)
    rw [hD, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (pathDist_triangle x b y).trans
      (add_le_add ((pathDist_triangle x a b).trans (add_le_add h1 h2)) h3)
  refine ⟨max 2 (D / ρ), one_le_two.trans (le_max_left _ _), fun x y ↦ ?_⟩
  rcases le_or_gt (dist x y) ρ with h | h
  · exact (hloc x y h).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
  · refine (hbound x y).trans (ENNReal.ofReal_le_ofReal ?_)
    calc D = D / ρ * ρ := (div_mul_cancel₀ _ hρ.ne').symm
      _ ≤ max 2 (D / ρ) * dist x y :=
        mul_le_mul (le_max_right _ _) h.le hρ.le (zero_le_two.trans (le_max_left _ _))

private theorem pathDist_ne_top (hM : IsCompact M) (hc : IsConnected M)
    (hs : IsSmoothSubmanifold d M) (x y : M) : pathDist M x y ≠ (∞ : ℝ≥0∞) := by
  obtain ⟨C, -, h⟩ := exists_pathDist_le hM hc hs
  exact ((h x y).trans_lt ENNReal.ofReal_lt_top).ne

/-- The geodesic distance is comparable to the distance of `ℝⁿ`. -/
theorem exists_geodesicDist_le (hM : IsCompact M) (hc : IsConnected M)
    (hs : IsSmoothSubmanifold d M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : M, dist x y ≤ geodesicDist M x y ∧
      geodesicDist M x y ≤ C * dist x y := by
  obtain ⟨C, hC, h⟩ := exists_pathDist_le hM hc hs
  refine ⟨C, hC, fun x y ↦ ⟨?_, ?_⟩⟩
  · rw [dist_edist, geodesicDist_eq]
    exact ENNReal.toReal_mono (pathDist_ne_top hM hc hs x y) (edist_le_pathDist x y)
  · exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (zero_le_one.trans hC) dist_nonneg) (h x y)

/-- The tangential gradient of a polynomial depends only on its restriction to `M`. -/
theorem tangentialGradient_congr (hM : IsCompact M) (hs : IsSmoothSubmanifold d M)
    {P Q : MvPolynomial (Fin n) ℝ} (h : polyFun M P = polyFun M Q) :
    tangentialGradient M P = tangentialGradient M Q := by
  obtain ⟨ρ, hρ, -, hchart⟩ := exists_graphChart hM hs
  funext x
  obtain ⟨L, g, hg⟩ := hchart x x.property
  have h0 : ∀ i, |(0 : Rn d) i| < ρ := fun i ↦ by simpa using hρ
  have hPQ : (fun u ↦ evalAt P (g u)) =ᶠ[𝓝 0] fun u ↦ evalAt Q (g u) := by
    filter_upwards [(isOpen_openCube d ρ).mem_nhds h0] with u hu
    exact congrFun h ⟨g u, hg.mem u fun i ↦ (hu i).le⟩
  set v := tangentialGradient M P x - tangentialGradient M Q x with hv
  have horth : ∀ w, inner ℝ v (fderiv ℝ g 0 w) = 0 := fun w ↦ by
    rw [hv, inner_sub_left, ← hg.fderiv_eval P h0 hg.map_zero w,
      ← hg.fderiv_eval Q h0 hg.map_zero w]
    exact sub_eq_zero.2 congr($(hPQ.fderiv_eq) w)
  have hmem : v ∈ tangentSpaceAt M x :=
    Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _)
      (Submodule.starProjection_apply_mem _ _)
  have heq := hg.tangentSpaceAt_eq h0 (by rwa [hg.map_zero, dist_self])
  rw [hg.map_zero] at heq
  rw [heq] at hmem
  obtain ⟨w, hw⟩ := hmem
  have : inner ℝ v v = 0 := by
    nth_rw 2 [← hw]
    exact horth w
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

/-- The geodesic distance of a point to itself is zero. -/
theorem geodesicDist_self (x : M) : geodesicDist M x x = 0 := by
  rw [geodesicDist_eq, pathDist_self, ENNReal.toReal_zero]

/-- The geodesic distance is symmetric. -/
theorem geodesicDist_comm (x y : M) : geodesicDist M x y = geodesicDist M y x := by
  rw [geodesicDist_eq, geodesicDist_eq,
    le_antisymm (pathDist_comm_le x y) (pathDist_comm_le y x)]

/-- The triangle inequality for the geodesic distance. -/
theorem geodesicDist_triangle (hM : IsCompact M) (hc : IsConnected M)
    (hs : IsSmoothSubmanifold d M) (x y z : M) :
    geodesicDist M x z ≤ geodesicDist M x y + geodesicDist M y z := by
  have h1 := pathDist_ne_top hM hc hs x y
  have h2 := pathDist_ne_top hM hc hs y z
  simp only [geodesicDist_eq]
  rw [← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩) (pathDist_triangle x y z)

/-- Reparametrizing `[0, 1]` linearly onto `[0, s]` does not increase the length of a curve. -/
private theorem eVariationOn_comp_mul_le (γ : ℝ → Rn n) {s : ℝ} (hs : 0 ≤ s) {t : Set ℝ}
    (hm : MapsTo (fun τ : ℝ ↦ s * τ) (Icc 0 1) t) :
    eVariationOn (γ ∘ fun τ ↦ s * τ) (Icc 0 1) ≤ eVariationOn γ t := by
  rw [eVariationOn.comp_eq_of_monotoneOn γ _ fun a _ b _ hab ↦ by
    exact mul_le_mul_of_nonneg_left hab hs]
  exact eVariationOn.mono γ hm.image_subset

/-- The initial piece of a curve is not longer than the curve. -/
private theorem pathDist_le_of_mem {x y : M} {γ : ℝ → Rn n} (h : IsPath M x y γ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    pathDist M x ⟨γ s, h.2.1 hs⟩ ≤ eVariationOn γ (Icc 0 1) := by
  have hm : MapsTo (fun τ : ℝ ↦ s * τ) (Icc 0 1) (Icc 0 1) := fun τ hτ ↦
    ⟨mul_nonneg hs.1 hτ.1, (mul_le_mul hs.2 hτ.2 hτ.1 zero_le_one).trans_eq (one_mul 1)⟩
  have hp : IsPath M x ⟨γ s, h.2.1 hs⟩ (γ ∘ fun τ ↦ s * τ) := by
    refine ⟨h.1.comp (continuous_const.mul continuous_id).continuousOn hm, h.2.1.comp hm, ?_, ?_⟩
    · simp [h.2.2.1]
    · simp
  exact (pathDist_le hp).trans (eVariationOn_comp_mul_le γ hs.1 hm)

/-- The end points of a curve of `M` with speed at most `1`, defined in `[0, s]`, are at geodesic
distance at most `s`. -/
theorem geodesicDist_le_of_lipschitzOnWith {s : ℝ} (hs : 0 ≤ s) {γ : ℝ → Rn n}
    (hγ : LipschitzOnWith 1 γ (Icc 0 s)) (hγM : MapsTo γ (Icc 0 s) M) {x y : M} (hx : γ 0 = x)
    (hy : γ s = y) : geodesicDist M x y ≤ s := by
  have hm : MapsTo (fun τ : ℝ ↦ s * τ) (Icc 0 1) (Icc 0 s) := fun τ hτ ↦
    ⟨mul_nonneg hs hτ.1, mul_le_of_le_one_right hs hτ.2⟩
  have hp : IsPath M x y (γ ∘ fun τ ↦ s * τ) := by
    refine ⟨hγ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hm,
      hγM.comp hm, ?_, ?_⟩
    · simp [hx]
    · simp [hy]
  refine ENNReal.toReal_le_of_le_ofReal hs
    ((pathDist_le hp).trans ((eVariationOn_comp_mul_le γ hs hm).trans
      ((eVariationOn_le_of_lipschitzOnWith hγ).trans_eq ?_)))
  rw [ENNReal.coe_one, one_mul]

/-- The infinitesimal version of the mean value inequality. -/
private theorem exists_abs_evalAt_sub_le (hM : IsCompact M) (hs : IsSmoothSubmanifold d M)
    (P : MvPolynomial (Fin n) ℝ) (x : M) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ y ∈ M, ∀ z ∈ M, dist y x < δ → dist z x < δ →
      |evalAt P y - evalAt P z| ≤ (‖tangentialGradient M P x‖ + η) * dist y z := by
  obtain ⟨ρ, hρ, -, hchart⟩ := exists_graphChart hM hs
  obtain ⟨L, g, hg⟩ := hchart x x.property
  have h0 : ∀ i, |(0 : Rn d) i| < ρ := fun i ↦ by simpa using hρ
  set q : Rn n → ℝ := fun y ↦ evalAt P y
  set G := gradient q x with hG
  set T := tangentialGradient M P x with hT
  have hTG : ‖T‖ ≤ ‖G‖ := Submodule.norm_starProjection_apply_le _ _
  set ε := η / (1 + 2 * ‖G‖)
  have hε0 : 0 < ε := by positivity
  have hq : HasStrictFDerivAt q (fderiv ℝ q x) (x : Rn n) :=
    (contDiff_eval P).contDiffAt.hasStrictFDerivAt
      ((contDiff_eval P).differentiable (by simp) _).hasFDerivAt (by simp)
  have hgs : HasStrictFDerivAt g (fderiv ℝ g 0) 0 := by
    obtain ⟨V, hVo, hVc, hV⟩ := hg.contDiffOn
    exact (hV.contDiffAt (hVo.mem_nhds (hVc fun i ↦ (h0 i).le))).hasStrictFDerivAt
      (hg.hasFDerivAt h0) (by simp)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1 (hq.isLittleO.def hε0)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.1 (hgs.isLittleO.def hε0)
  refine ⟨min ρ (min δ₁ δ₂), lt_min hρ (lt_min hδ₁ hδ₂), fun y hy z hz hyx hzx ↦ ?_⟩
  obtain ⟨hyρ, hyδ⟩ := lt_min_iff.1 hyx
  obtain ⟨hzρ, hzδ⟩ := lt_min_iff.1 hzx
  obtain ⟨hy1, hy2⟩ := lt_min_iff.1 hyδ
  obtain ⟨hz1, hz2⟩ := lt_min_iff.1 hzδ
  have hLx : ∀ w : Rn n, ‖L w‖ ≤ ‖w‖ := fun w ↦ by
    simpa using L.le_of_opNorm_le hg.norm_le w
  obtain ⟨-, hgu⟩ := hg.proj_mem_cube hy le_rfl hyρ.le
  obtain ⟨-, hgv⟩ := hg.proj_mem_cube hz le_rfl hzρ.le
  set u := L (y - x) with hu
  set v := L (z - x) with hv
  have huv : ‖u - v‖ ≤ dist y z := by
    rw [hu, hv, ← map_sub, sub_sub_sub_cancel_right, dist_eq_norm]
    exact hLx _
  have hA : ‖q y - q z - fderiv ℝ q x (y - z)‖ ≤ ε * ‖y - z‖ := by
    refine h1 (y := (y, z)) ?_
    rw [Prod.dist_eq]
    exact max_lt hy1 hz1
  have hB : ‖g u - g v - fderiv ℝ g 0 (u - v)‖ ≤ ε * ‖u - v‖ := by
    refine h2 (y := (u, v)) ?_
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [dist_zero_right]
      exact (hLx _).trans_lt (by rwa [← dist_eq_norm])
    · rw [dist_zero_right]
      exact (hLx _).trans_lt (by rwa [← dist_eq_norm])
  rw [hgu, hgv] at hB
  set w := fderiv ℝ g 0 (u - v)
  set e := y - z - w with he
  have hen : ‖e‖ ≤ ε * dist y z := hB.trans (mul_le_mul_of_nonneg_left huv hε0.le)
  have hGw : inner ℝ G w = inner ℝ T w := by
    have hmem : w ∈ tangentSpaceAt M x := by
      have := hg.fderiv_mem_tangentConeAt h0 (u - v)
      rw [hg.map_zero] at this
      exact Submodule.subset_span this
    rw [hT, tangentialGradient, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 hmem]
  have hsplit : q y - q z =
      (q y - q z - fderiv ℝ q x (y - z)) + inner ℝ T (y - z) + inner ℝ (G - T) e := by
    have h3 : fderiv ℝ q x (y - z) = inner ℝ G (y - z) := by rw [hG, inner_gradient_left]
    have h4 : y - z = w + e := by rw [he]; abel
    rw [h3, h4, inner_add_right, inner_add_right, inner_sub_left, hGw]
    ring
  rw [← dist_eq_norm y z] at hA
  have hC : |inner ℝ T (y - z)| ≤ ‖T‖ * dist y z := by
    rw [dist_eq_norm]; exact abs_real_inner_le_norm _ _
  have hD : |inner ℝ (G - T) e| ≤ (2 * ‖G‖) * (ε * dist y z) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ hen (norm_nonneg _) (by positivity))
    exact (norm_sub_le _ _).trans (by linarith)
  have hεη : ε * (1 + 2 * ‖G‖) = η := div_mul_cancel₀ _ (by positivity)
  change |q y - q z| ≤ _
  rw [hsplit]
  refine (abs_add_three _ _ _).trans ((add_le_add_three hA hC hD).trans_eq ?_)
  rw [← hεη]
  ring

/-- A function that is locally `K`-Lipschitz on `M` at the points of a curve of `M` varies between
the end points at most `K` times the length of the curve. -/
private theorem abs_sub_le_of_curve {f : Rn n → ℝ} {γ : ℝ → Rn n} (hγ : ContinuousOn γ (Icc 0 1))
    (hγM : MapsTo γ (Icc 0 1) M) {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hlen : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal L)
    (hloc : ∀ s ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ y ∈ M, ∀ z ∈ M, dist y (γ s) < δ →
      dist z (γ s) < δ → |f y - f z| ≤ K * dist y z) :
    |f (γ 1) - f (γ 0)| ≤ K * L := by
  choose δ hδ hδf using fun s : Icc (0 : ℝ) 1 ↦ hloc s s.property
  have hcont : Continuous fun s : Icc (0 : ℝ) 1 ↦ γ s := hγ.domRestrict
  obtain ⟨ε, hε, hleb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set (Icc (0 : ℝ) 1)))
    (c := fun s : Icc (0 : ℝ) 1 ↦ (fun t : Icc (0 : ℝ) 1 ↦ γ t) ⁻¹' ball (γ s) (δ s))
    isCompact_univ (fun s ↦ isOpen_ball.preimage hcont)
    (fun s _ ↦ mem_iUnion.2 ⟨s, mem_ball_self (hδ s)⟩)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hN0 : (0 : ℝ) < k + 1 := by positivity
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ, ∀ j, σ j = min ((j : ℝ) / (k + 1)) 1 := ⟨_, fun _ ↦ rfl⟩
  have hσm : Monotone σ := fun a b hab ↦ by
    rw [hσ, hσ]
    exact min_le_min_right _ (div_le_div_of_nonneg_right (Nat.cast_le.2 hab) hN0.le)
  have hσI : ∀ j, σ j ∈ Icc (0 : ℝ) 1 := fun j ↦ by
    rw [hσ]
    exact ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hσ0 : σ 0 = 0 := by simp [hσ]
  have hσk : σ (k + 1) = 1 := by
    rw [hσ, Nat.cast_add, Nat.cast_one, div_self hN0.ne', min_self]
  have hσs : ∀ j, σ (j + 1) - σ j ≤ 1 / (k + 1) := fun j ↦ by
    have h3 : ((j + 1 : ℕ) : ℝ) / (k + 1) = j / (k + 1) + 1 / (k + 1) := by push_cast; ring
    have h4 : (0 : ℝ) ≤ 1 / (k + 1) := by positivity
    rw [sub_le_iff_le_add', hσ, hσ, h3, ← min_add_add_right]
    exact min_le_min_left _ (by linarith)
  have hstep : ∀ j, |f (γ (σ (j + 1))) - f (γ (σ j))| ≤ K * dist (γ (σ (j + 1))) (γ (σ j)) := by
    intro j
    obtain ⟨s, hsub⟩ := hleb ⟨σ j, hσI j⟩ (mem_univ _)
    have h0 : (⟨σ (j + 1), hσI (j + 1)⟩ : Icc (0 : ℝ) 1) ∈ ball ⟨σ j, hσI j⟩ ε := by
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.2 (hσm j.le_succ))]
      exact (hσs j).trans_lt hk
    have h1 := hsub (mem_ball_self hε)
    have h2 := hsub h0
    simp only [mem_preimage, mem_ball] at h1 h2
    exact hδf s _ (hγM (hσI (j + 1))) _ (hγM (hσI j)) h2 h1
  have hsum : ∑ j ∈ Finset.range (k + 1), dist (γ (σ (j + 1))) (γ (σ j)) ≤ L := by
    have h1 := (eVariationOn.sum_le (f := γ) (n := k + 1) hσm hσI).trans hlen
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_sum fun _ _ ↦ edist_ne_top _ _, ENNReal.toReal_ofReal hL] at h2
    simpa only [← dist_edist] using h2
  have htel : f (γ 1) - f (γ 0) =
      ∑ j ∈ Finset.range (k + 1), (f (γ (σ (j + 1))) - f (γ (σ j))) := by
    rw [Finset.sum_range_sub fun j ↦ f (γ (σ j)), hσk, hσ0]
  rw [htel]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ ↦ hstep j).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hsum hK

/-- **Mean value inequality**: if `|∇_M P| ≤ B` in the geodesic ball of centre `x` and radius
`r`, then `|P(x) - P(y)| ≤ B d(x, y)` in this ball. -/
theorem abs_polyFun_sub_le (hM : IsCompact M) (hc : IsConnected M) (hs : IsSmoothSubmanifold d M)
    (P : MvPolynomial (Fin n) ℝ) {x y : M} {r B : ℝ} (hy : y ∈ geodesicBall x r)
    (hB : ∀ z ∈ geodesicBall x r, ‖tangentialGradient M P z‖ ≤ B) :
    |polyFun M P x - polyFun M P y| ≤ B * geodesicDist M x y := by
  have hfin := pathDist_ne_top hM hc hs x y
  have key : ∀ η > 0, |polyFun M P x - polyFun M P y| ≤ (B + η) * (geodesicDist M x y + η) := by
    intro η hη
    have hlt : pathDist M x y < min (ENNReal.ofReal r) (pathDist M x y + ENNReal.ofReal η) :=
      lt_min ((ENNReal.lt_ofReal_iff_toReal_lt hfin).2 hy)
        (ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.2 hη).ne')
    conv_lhs at hlt => unfold pathDist
    simp only [iInf_lt_iff] at hlt
    obtain ⟨γ, hγ, hlen⟩ := hlt
    obtain ⟨hlenr, hlenη⟩ := lt_min_iff.1 hlen
    have hmem : ∀ s : Icc (0 : ℝ) 1, (⟨γ s, hγ.2.1 s.property⟩ : M) ∈ geodesicBall x r := fun s ↦
      (ENNReal.lt_ofReal_iff_toReal_lt ((pathDist_le_of_mem hγ s.property).trans_lt
        (hlenr.trans ENNReal.ofReal_lt_top)).ne).1
        ((pathDist_le_of_mem hγ s.property).trans_lt hlenr)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ (hmem ⟨0, left_mem_Icc.2 zero_le_one⟩))
    have hd0 : 0 ≤ geodesicDist M x y := ENNReal.toReal_nonneg
    have hL : pathDist M x y + ENNReal.ofReal η = ENNReal.ofReal (geodesicDist M x y + η) := by
      rw [ENNReal.ofReal_add hd0 hη.le, geodesicDist_eq, ENNReal.ofReal_toReal hfin]
    have h := abs_sub_le_of_curve (f := fun z ↦ evalAt P z) hγ.1 hγ.2.1 (add_nonneg hB0 hη.le)
      (add_nonneg hd0 hη.le) (hlenη.le.trans_eq hL) fun s hs' ↦ by
        obtain ⟨δ, hδ, h⟩ := exists_abs_evalAt_sub_le hM hs P ⟨γ s, hγ.2.1 hs'⟩ hη
        refine ⟨δ, hδ, fun a ha b hb h1 h2 ↦ (h a ha b hb h1 h2).trans ?_⟩
        exact mul_le_mul_of_nonneg_right (add_le_add_left (hB _ (hmem ⟨s, hs'⟩)) η) dist_nonneg
    rw [hγ.2.2.1, hγ.2.2.2] at h
    rw [abs_sub_comm]
    exact h
  have ht : Tendsto (fun η : ℝ ↦ (B + η) * (geodesicDist M x y + η)) (𝓝[>] 0)
      (𝓝 ((B + 0) * (geodesicDist M x y + 0))) :=
    (((continuous_const.add continuous_id).mul
      (continuous_const.add continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [add_zero, add_zero] at ht
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun η hη ↦ key η hη)

end AlgebraicDesigns
