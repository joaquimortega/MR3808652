/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.OneVariable.Tube
public import RealSampling.Tube.BernsteinWalsh

/-!
# The tube estimate in a chart

The integral of `|p| ^ q` in a tube of radius `a / k`, in a complex chart, is at most
`C ^ q k⁻ⁿ ∫_M |p| ^ q`: this is Theorem 10 of M. Berman and J. Ortega-Cerdà (MR3805019) in
local coordinates. It follows from the tube estimate in one variable (`OneVariable/Tube`),
iterated over the variables, and from the Bernstein–Walsh inequality (`Tube/BernsteinWalsh`), which
controls the error term. See `blueprint/M08_Tube.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff Pointwise

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- The section `{z : |re z| < r / 2, |im z| < min (r / 2) (a / k)}` of the tube in one
variable. -/
def tubeSection (r a : ℝ) (k : ℕ) : Set ℂ :=
  {z | |z.re| < r / 2 ∧ |z.im| < r / 2 ∧ |z.im| < a / k}

/-- The tube `{x + iy : |xᵢ| < r / 2, |yᵢ| < min (r / 2) (a / k)}` in `ℂⁿ`. -/
def tube (n : ℕ) (r a : ℝ) (k : ℕ) : Set (Cn n) :=
  {z | ∀ i, |(z i).re| < r / 2 ∧ |(z i).im| < r / 2 ∧ |(z i).im| < a / k}

/-- The tube is the product of its sections. -/
theorem tube_eq_preimage_pi (n : ℕ) (r a : ℝ) (k : ℕ) :
    tube n r a k = WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin n ↦ tubeSection r a k) := by
  ext z
  simp [tube, tubeSection]

/-- The section of the tube is measurable. -/
theorem measurableSet_tubeSection (r a : ℝ) (k : ℕ) : MeasurableSet (tubeSection r a k) :=
  (measurableSet_lt Complex.measurable_re.norm measurable_const).inter
    ((measurableSet_lt Complex.measurable_im.norm measurable_const).inter
      (measurableSet_lt Complex.measurable_im.norm measurable_const))

/-- The tube is measurable. -/
theorem measurableSet_tube (r a : ℝ) (k : ℕ) : MeasurableSet (tube n r a k) := by
  rw [tube_eq_preimage_pi]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_tubeSection r a k).preimage
    (WithLp.measurable_ofLp _ _)

/-- The points of the section of the tube lie in the disc of radius `r`. -/
theorem norm_le_of_mem_tubeSection {r a : ℝ} {k : ℕ} {z : ℂ} (hz : z ∈ tubeSection r a k) :
    ‖z‖ ≤ r :=
  (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith [hz.1, hz.2.1])

/-- The tube of size `R` lies in the polydisc of any radius `ρ ≥ R`. -/
theorem tube_subset_polydisc {R ρ a : ℝ} (hRρ : R ≤ ρ) (k : ℕ) :
    tube n R a k ⊆ polydisc n ρ := fun z hz j ↦
  (norm_le_of_mem_tubeSection (z := z j) (a := a) (k := k) (hz j)).trans hRρ

/-- The area of the section of the tube is at most `4 a r / k`, halved. -/
private theorem volume_tubeSection_le {r a : ℝ} (ha : 0 < a) (hr : 0 < r) {k : ℕ}
    (hk : (0 : ℝ) < k) : volume (tubeSection r a k) ≤ ENNReal.ofReal (2 * a * r / k) := by
  have h1 : tubeSection r a k ⊆ Complex.measurableEquivRealProd ⁻¹'
      (Ioo (-(r / 2)) (r / 2) ×ˢ Ioo (-(a / k)) (a / k)) := fun z hz ↦
    ⟨abs_lt.1 hz.1, abs_lt.1 hz.2.2⟩
  have : 0 ≤ a / k := (div_pos ha hk).le
  refine (measure_mono h1).trans_eq ?_
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

/-- The tube estimate in one variable in a disc of radius `r`. -/
private theorem exists_setIntegral_strip_le {E a r : ℝ} (hE : 1 ≤ E) (ha : 0 < a) (hr : 0 < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ q : ℝ, 1 ≤ q → ∀ (f : ℂ → ℂ) (I : ℝ), 0 ≤ I →
      AnalyticOnNhd ℂ f (closedBall 0 r) → (∀ z ∈ closedBall (0 : ℂ) r, ‖f z‖ ≤ E ^ k * I) →
      ∫ z in tubeSection r a k, ‖f z‖ ^ q ≤
        C ^ q / k * ((∫ t in -r..r, ‖f t‖ ^ q) + I ^ q) := by
  obtain ⟨C, hC1, hC⟩ := exists_setIntegral_tube_le hE (div_pos ha hr)
  set D : ℝ := max 1 (max r (r ^ 2))
  have hD1 : 1 ≤ D := le_max_left _ _
  refine ⟨C * D, one_le_mul_of_one_le_of_one_le hC1 hD1, fun k hk q hq f I hI hf hfb ↦ ?_⟩
  have hmem : ∀ w ∈ closedBall (0 : ℂ) 1, r • w ∈ closedBall (0 : ℂ) r := fun w hw ↦ by
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hw
  set g : ℂ → ℂ := fun w ↦ f (r • w) with hg
  have hga : AnalyticOnNhd ℂ g (closedBall 0 1) := fun w hw ↦
    (hf _ (hmem w hw)).comp_of_eq
      ((analyticAt_const.mul analyticAt_id : AnalyticAt ℂ (fun w : ℂ ↦ (r : ℂ) * w) w).congr
        (Eventually.of_forall fun _ ↦ Complex.real_smul.symm)) rfl
  have h1 := hC k hk q hq g I hI hga fun w hw ↦ hfb _ (hmem w hw)
  set T : Set ℂ := tubeSection r a k with hT
  set S : Set ℂ := {z : ℂ | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2 ∧ |z.im| < a / r / k} with hS
  have hST : r • S = T := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    have h2 : ∀ x y : ℝ, |r⁻¹ * x| < y ↔ |x| < r * y := fun x y ↦ by
      rw [abs_mul, abs_inv, abs_of_pos hr, inv_mul_lt_iff₀ hr]
    have h3 : r * (a / r / k) = a / k := by field_simp
    simp only [hS, hT, tubeSection, mem_ofPred_eq, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      h2, h3, mul_one_div]
  have h4 : ∫ w in S, ‖g w‖ ^ q = (r ^ 2)⁻¹ * ∫ z in T, ‖f z‖ ^ q := by
    have := Measure.setIntegral_comp_smul_of_pos volume (fun z ↦ ‖f z‖ ^ q) S hr
    rw [Complex.finrank_real_complex, hST] at this
    exact this
  have h5 : ∫ t in (-1 : ℝ)..1, ‖g t‖ ^ q = r⁻¹ * ∫ t in -r..r, ‖f t‖ ^ q := by
    have := intervalIntegral.integral_comp_mul_left (a := -1) (b := 1) (fun t : ℝ ↦ ‖f t‖ ^ q)
      hr.ne'
    simpa [hg, Complex.real_smul] using this
  rw [h4, h5, inv_mul_le_iff₀ (by positivity)] at h1
  set J := ∫ t in -r..r, ‖f t‖ ^ q
  have hJ : 0 ≤ J :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
  have hIq : 0 ≤ I ^ q := by positivity
  have hDq : D ≤ D ^ q := Real.self_le_rpow_of_one_le hD1 hq
  have hr2 : r ^ 2 ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hr' : r ^ 2 * r⁻¹ ≤ D := by
    have : r ^ 2 * r⁻¹ = r := by field_simp
    rw [this]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have h6 : r ^ 2 * (r⁻¹ * J + I ^ q) ≤ D ^ q * (J + I ^ q) := by
    rw [mul_add, mul_add, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (hr'.trans hDq) hJ)
      (mul_le_mul_of_nonneg_right (hr2.trans hDq) hIq)
  calc ∫ z in T, ‖f z‖ ^ q ≤ r ^ 2 * (C ^ q / k * (r⁻¹ * J + I ^ q)) := h1
    _ = C ^ q / k * (r ^ 2 * (r⁻¹ * J + I ^ q)) := by ring
    _ ≤ C ^ q / k * (D ^ q * (J + I ^ q)) := by
      have : 0 ≤ C ^ q := Real.rpow_nonneg (zero_le_one.trans hC1) _
      gcongr
    _ = (C * D) ^ q / k * (J + I ^ q) := by
      rw [Real.mul_rpow (zero_le_one.trans hC1) (zero_le_one.trans hD1)]
      ring

/-- The product of measures in which the variables of `s` are integrated for `ν` and the others
for `σ`. -/
private def mixed (ν σ : Measure ℂ) (s : Finset (Fin n)) (i : Fin n) : Measure ℂ :=
  if i ∈ s then ν else σ

private instance (ν σ : Measure ℂ) [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (s : Finset (Fin n)) (i : Fin n) : IsFiniteMeasure (mixed ν σ s i) := by
  unfold mixed
  split_ifs <;> assumption

/-- One step of the iteration: passing the variable `i` from `σ` to `ν`. -/
private theorem lintegral_mixed_insert_le {G : (Fin n → ℂ) → ℝ≥0∞} (hGm : Measurable G)
    (ν σ : Measure ℂ) [IsFiniteMeasure ν] [IsFiniteMeasure σ] {K I : ℝ}
    (hone : ∀ (i : Fin n) (y : Fin n → ℂ), ∫⁻ z, G (Function.update y i z) ∂ν ≤
      ENNReal.ofReal K * ((∫⁻ t, G (Function.update y i t) ∂σ) + ENNReal.ofReal I))
    (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
    ∫⁻ x, G x ∂Measure.pi (mixed ν σ (insert i s)) ≤
      ENNReal.ofReal K * ((∫⁻ x, G x ∂Measure.pi (mixed ν σ s)) +
        ENNReal.ofReal I * ∏ l ∈ Finset.univ.erase i, mixed ν σ s l univ) := by
  have huniv : (Finset.univ : Finset (Fin n)) = insert i (Finset.univ.erase i) :=
    (Finset.insert_erase (Finset.mem_univ i)).symm
  have hsplit : ∀ t : Finset (Fin n), ∫⁻ x, G x ∂Measure.pi (mixed ν σ t) =
      (∫⋯∫⁻_Finset.univ.erase i, (fun y ↦ ∫⁻ z, G (Function.update y i z) ∂mixed ν σ t i)
        ∂mixed ν σ t) 0 := by
    intro t
    have e := congrFun (MeasureTheory.lmarginal_univ (μ := mixed ν σ t) (f := G)) 0
    rw [← e]
    conv_lhs => rw [huniv]
    rw [MeasureTheory.lmarginal_insert' _ hGm (Finset.notMem_erase _ _)]
  have hagree : ∀ f : (Fin n → ℂ) → ℝ≥0∞,
      (∫⋯∫⁻_Finset.univ.erase i, f ∂mixed ν σ (insert i s)) 0 =
        (∫⋯∫⁻_Finset.univ.erase i, f ∂mixed ν σ s) 0 := by
    intro f
    have : (fun l : (Finset.univ.erase i : Finset (Fin n)) ↦ mixed ν σ (insert i s) l) =
        fun l : (Finset.univ.erase i : Finset (Fin n)) ↦ mixed ν σ s l := by
      funext l
      have hl : (l : Fin n) ≠ i := Finset.ne_of_mem_erase l.property
      simp [mixed, hl]
    simp only [lmarginal, this]
  have h1 : mixed ν σ (insert i s) i = ν := by simp [mixed]
  have h2 : mixed ν σ s i = σ := by simp [mixed, hi]
  rw [hsplit, hsplit s, hagree, h1, h2]
  have : Measurable fun y : Fin n → ℂ ↦ ∫⁻ t, G (Function.update y i t) ∂σ :=
    (hGm.comp measurable_update').lintegral_prod_right'
  refine (lmarginal_mono (fun y ↦ hone i y) 0).trans_eq ?_
  simp only [lmarginal]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_right _ measurable_const, lintegral_const, Measure.pi_univ]
  congr 3
  exact Finset.prod_coe_sort (Finset.univ.erase i) fun l ↦ mixed ν σ s l univ

/-- The mass of the factors other than `i`, when the variables of `s` have small mass. -/
private theorem prod_erase_mixed_univ_le {ν σ : Measure ℂ} {B b : ℝ} (hB1 : 1 ≤ B) (hb0 : 0 ≤ b)
    (hνb : ν univ ≤ ENNReal.ofReal b) (hσB : σ univ ≤ ENNReal.ofReal B)
    (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
    ∏ l ∈ Finset.univ.erase i, mixed ν σ s l univ ≤ ENNReal.ofReal (b ^ s.card * B ^ n) := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hsub : s ⊆ Finset.univ.erase i := fun l hl ↦
    Finset.mem_erase.2 ⟨fun h ↦ hi (h ▸ hl), Finset.mem_univ _⟩
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hb0, ENNReal.ofReal_pow hB0,
    ← Finset.prod_sdiff hsub, mul_comm]
  refine mul_le_mul' ?_ ?_
  · refine Finset.prod_le_pow_card _ _ _ fun l hl ↦ ?_
    simpa [mixed, hl] using hνb
  · refine (Finset.prod_le_pow_card _ _ (ENNReal.ofReal B) fun l hl ↦ ?_).trans
      (pow_le_pow_right₀ (ENNReal.one_le_ofReal.2 hB1) ?_)
    · simpa [mixed, (Finset.mem_sdiff.1 hl).2] using hσB
    · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Iteration over the variables: if in each variable the integral for `ν` is bounded by `K`
times the integral for `σ` plus `I`, so are the integrals for the product measures. -/
private theorem lintegral_pi_le_of_update {G : (Fin n → ℂ) → ℝ≥0∞} (hGm : Measurable G)
    (ν σ : Measure ℂ) [IsFiniteMeasure ν] [IsFiniteMeasure σ] {K B b I : ℝ} (hK0 : 0 ≤ K)
    (hB1 : 1 ≤ B) (hb0 : 0 ≤ b) (hbK : b ≤ K) (hI : 0 ≤ I) (hνb : ν univ ≤ ENNReal.ofReal b)
    (hσB : σ univ ≤ ENNReal.ofReal B)
    (hone : ∀ (i : Fin n) (y : Fin n → ℂ), ∫⁻ z, G (Function.update y i z) ∂ν ≤
      ENNReal.ofReal K * ((∫⁻ t, G (Function.update y i t) ∂σ) + ENNReal.ofReal I)) :
    ∫⁻ x, G x ∂Measure.pi (fun _ : Fin n ↦ ν) ≤
      ENNReal.ofReal (K ^ n) *
        ((∫⁻ x, G x ∂Measure.pi (fun _ : Fin n ↦ σ)) + ENNReal.ofReal (n * B ^ n * I)) := by
  have hind : ∀ s : Finset (Fin n), ∫⁻ x, G x ∂Measure.pi (mixed ν σ s) ≤
      ENNReal.ofReal (K ^ s.card) *
        ((∫⁻ x, G x ∂Measure.pi (mixed ν σ ∅)) + ENNReal.ofReal (s.card * B ^ n * I)) := by
    have : 0 ≤ B := zero_le_one.trans hB1
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have h1 : ENNReal.ofReal I * ∏ l ∈ Finset.univ.erase i, mixed ν σ s l univ ≤
          ENNReal.ofReal (K ^ s.card) * ENNReal.ofReal (B ^ n * I) := by
        refine (mul_le_mul_right (prod_erase_mixed_univ_le hB1 hb0 hνb hσB s i hi) _).trans ?_
        rw [← ENNReal.ofReal_mul hI, ← ENNReal.ofReal_mul (pow_nonneg hK0 _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_comm, mul_assoc]
        gcongr
      refine (lintegral_mixed_insert_le hGm ν σ hone s i hi).trans
        ((mul_le_mul_right (add_le_add ih h1) _).trans_eq ?_)
      rw [Finset.card_insert_of_notMem hi, ← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hK0,
        ← pow_succ', add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 3
      push_cast
      ring
  have h0 : mixed (n := n) ν σ ∅ = fun _ ↦ σ := by
    funext i
    simp [mixed]
  have h1 : mixed (n := n) ν σ Finset.univ = fun _ ↦ ν := by
    funext i
    simp [mixed]
  have h2 := hind Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h2
  simpa only [h0, h1] using h2

/-- The one-variable tube estimate for the integrals in one of the variables of a function of
several variables, composed with the retraction onto the polydisc. -/
private theorem lintegral_tubeSection_update_le {a r C₀ K E I q : ℝ} {k : ℕ} (hr : 0 < r)
    (hq : 1 ≤ q) (hI : 0 ≤ I) (hC₀ : 0 ≤ C₀) (hK : C₀ ^ q / k ≤ K)
    (H : ∀ (f : ℂ → ℂ) (I : ℝ), 0 ≤ I → AnalyticOnNhd ℂ f (closedBall 0 r) →
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z‖ ≤ E ^ k * I) →
      ∫ z in tubeSection r a k, ‖f z‖ ^ q ≤
        C₀ ^ q / k * ((∫ t in -r..r, ‖f t‖ ^ q) + I ^ q))
    {F : Cn n → ℂ} (hF : AnalyticOnNhd ℂ F (polydisc n r))
    (hFb : ∀ z ∈ polydisc n r, ‖F z‖ ≤ E ^ k * I) (i : Fin n) (y : Fin n → ℂ) :
    ∫⁻ z in tubeSection r a k, ENNReal.ofReal (‖F (polyRetract 0 r (Function.update y i z))‖ ^ q) ≤
      ENNReal.ofReal K *
        ((∫⁻ t, ENNReal.ofReal (‖F (polyRetract 0 r (Function.update y i t))‖ ^ q)
          ∂segmentMeasure r) + ENNReal.ofReal (I ^ q)) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hK0 : 0 ≤ K := (div_nonneg (Real.rpow_nonneg hC₀ _) (Nat.cast_nonneg _)).trans hK
  set x : Cn n := polyRetract 0 r y
  set f : ℂ → ℂ := fun z ↦ F (slice x i z)
  have hxr : ∀ j, ‖x j‖ ≤ r := fun j ↦ by simpa using norm_polyRetract_sub_le 0 hr.le y j
  have hmem : ∀ z ∈ closedBall (0 : ℂ) r, slice x i z ∈ polydisc n r := fun z hz ↦
    slice_mem_polydisc (fun l _ ↦ hxr l) (mem_closedBall_zero_iff.1 hz)
  have hfa : AnalyticOnNhd ℂ f (closedBall 0 r) := fun z hz ↦
    (hF _ (hmem z hz)).comp (analyticAt_coordSlice _ i z)
  have hGf : ∀ z : ℂ, ‖z‖ ≤ r →
      F (polyRetract 0 r (Function.update y i z)) = f z := fun z hz ↦ by
    rw [polyRetract_update hr y i (by simpa using hz)]
  have hfint : IntegrableOn (fun z ↦ ‖f z‖ ^ q) (closedBall 0 r) :=
    (hfa.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hq0).integrableOn_compact
      (isCompact_closedBall _ _)
  have hTint : IntegrableOn (fun z ↦ ‖f z‖ ^ q) (tubeSection r a k) :=
    hfint.mono_set fun z hz ↦ mem_closedBall_zero_iff.2 (norm_le_of_mem_tubeSection hz)
  have h1 : ∫⁻ z in tubeSection r a k,
      ENNReal.ofReal (‖F (polyRetract 0 r (Function.update y i z))‖ ^ q) =
      ENNReal.ofReal (∫ z in tubeSection r a k, ‖f z‖ ^ q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hTint (Eventually.of_forall fun _ ↦ by positivity)]
    exact setLIntegral_congr_fun (measurableSet_tubeSection r a k) fun z hz ↦ by
      simp only [hGf z (norm_le_of_mem_tubeSection hz)]
  have hreal : ∀ t ∈ Icc (-r) r, ‖(t : ℂ)‖ ≤ r := fun t ht ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ht
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖f t‖ ^ q) (Icc (-r) r) :=
    (hfa.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦
      mem_closedBall_zero_iff.2 (hreal t ht)).norm.rpow_const fun _ _ ↦ Or.inr hq0
  have h2 : ∫⁻ t, ENNReal.ofReal (‖F (polyRetract 0 r (Function.update y i t))‖ ^ q)
      ∂segmentMeasure r = ENNReal.ofReal (∫ t in -r..r, ‖f t‖ ^ q) :=
    lintegral_segmentMeasure hr.le hcont (fun _ ↦ by positivity)
      fun t ht ↦ by simp only [hGf _ (hreal t ht)]
  have hJ : 0 ≤ ∫ t in -r..r, ‖f t‖ ^ q :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
  have h3 := H f I hI hfa fun z hz ↦ hFb _ (hmem z hz)
  rw [h1, h2, ← ENNReal.ofReal_add hJ (by positivity), ← ENNReal.ofReal_mul hK0]
  exact ENNReal.ofReal_le_ofReal
    (h3.trans (mul_le_mul_of_nonneg_right hK (add_nonneg hJ (by positivity))))

/-- The integral on the product of the sections is the integral on the tube. -/
private theorem lintegral_pi_tubeSection {r a q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (k : ℕ)
    {F : Cn n → ℂ} (hF : AnalyticOnNhd ℂ F (polydisc n r)) :
    ∫⁻ x, ENNReal.ofReal (‖F (polyRetract 0 r x)‖ ^ q)
        ∂Measure.pi (fun _ : Fin n ↦ volume.restrict (tubeSection r a k)) =
      ENNReal.ofReal (∫ z in tube n r a k, ‖F z‖ ^ q) := by
  have htr : tube n r a k ⊆ polydisc n r := tube_subset_polydisc le_rfl k
  have hint : IntegrableOn (fun z ↦ ‖F z‖ ^ q) (tube n r a k) :=
    ((hF.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hq).integrableOn_compact
      (isCompact_polydisc n r)).mono_set htr
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity),
    ← Measure.restrict_pi_pi, ← volume_pi, tube_eq_preimage_pi, setLIntegral_eq_pi]
  refine setLIntegral_congr_fun
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_tubeSection r a k) fun x hx ↦ ?_
  have h2 : polyRetract 0 r x = WithLp.toLp 2 x :=
    polyRetract_of_le hr fun j ↦ by
      simpa using norm_le_of_mem_tubeSection (hx j (mem_univ j))
  simp only [h2]

/-- The tube estimate for functions with exponential bounds in a polydisc. -/
theorem exists_setIntegral_tube_le_pi (n : ℕ) {E a r : ℝ} (hE : 1 ≤ E) (ha : 0 < a) (hr : 0 < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ q : ℝ, 1 ≤ q → ∀ (F : Cn n → ℂ) (I : ℝ), 0 ≤ I →
      AnalyticOnNhd ℂ F (polydisc n r) → (∀ z ∈ polydisc n r, ‖F z‖ ≤ E ^ k * I) →
      ∫ z in tube n r a k, ‖F z‖ ^ q ≤
        C ^ q * ((k : ℝ) ^ n)⁻¹ * ((∫ u in cube n r, ‖F (toCn u)‖ ^ q) + I ^ q) := by
  obtain ⟨C₀, hC₀1, hC₀⟩ := exists_setIntegral_strip_le hE ha hr
  set B : ℝ := max 1 (max (2 * r) (2 * a * r))
  have hB1 : 1 ≤ B := le_max_left _ _
  set C : ℝ := max C₀ B
  have hC1 : 1 ≤ C := hC₀1.trans (le_max_left _ _)
  set W : ℝ := max 1 (n * B ^ n)
  have hW1 : 1 ≤ W := le_max_left _ _
  refine ⟨C ^ n * W, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC1) hW1,
    fun k hk q hq F I hI hF hFb ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hq
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  -- the integrand, extended by the retraction onto the polydisc
  set G : (Fin n → ℂ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖F (polyRetract 0 r x)‖ ^ q) with hG
  have hGm : Measurable G :=
    ((hF.continuousOn.comp_continuous (continuous_polyRetract _ _) fun x j ↦ by
      simpa using norm_polyRetract_sub_le 0 hr.le x j).norm.rpow_const
        fun _ ↦ Or.inr hq0).measurable.ennreal_ofReal
  set ν : Measure ℂ := volume.restrict (tubeSection r a k) with hν
  -- the masses of the two measures
  have h2r : 2 * r ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h2ar : 2 * a * r ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hνk : ν univ ≤ ENNReal.ofReal (B / k) := by
    rw [hν, Measure.restrict_apply_univ]
    exact (volume_tubeSection_le ha hr hk0).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h2ar hk0.le))
  have hσmass : segmentMeasure r univ ≤ ENNReal.ofReal B :=
    (segmentMeasure_univ r).trans_le (ENNReal.ofReal_le_ofReal h2r)
  have hνfin : IsFiniteMeasure ν := ⟨hνk.trans_lt ENNReal.ofReal_lt_top⟩
  -- the one-variable estimate
  set K : ℝ := C ^ q / k with hK
  have hK0 : 0 ≤ K := div_nonneg (Real.rpow_nonneg hC0 _) hk0.le
  have hBK : B / k ≤ K := by
    refine div_le_div_of_nonneg_right ?_ hk0.le
    exact (le_max_right _ _).trans (Real.self_le_rpow_of_one_le hC1 hq)
  have hC₀K : C₀ ^ q / k ≤ K := div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (zero_le_one.trans hC₀1) (le_max_left _ _) hq0) hk0.le
  have h2 := lintegral_pi_le_of_update hGm ν (segmentMeasure r) hK0 hB1
    (div_nonneg (zero_le_one.trans hB1) hk0.le) hBK (Real.rpow_nonneg hI q) hνk hσmass
    (lintegral_tubeSection_update_le hr hq hI (zero_le_one.trans hC₀1) hC₀K
      (hC₀ k hk q hq) hF hFb)
  -- translation of the two extreme cases
  have hmaps : ∀ u ∈ cube n r, toCn u ∈ polydisc n r := fun u hu i ↦ by
    simpa [toCn] using hu i
  have hJint : IntegrableOn (fun u ↦ ‖F (toCn u)‖ ^ q) (cube n r) :=
    ((hF.continuousOn.comp continuous_toCn.continuousOn hmaps).norm.rpow_const
      fun _ _ ↦ Or.inr hq0).integrableOn_compact (isCompact_cube n r)
  set J := ∫ u in cube n r, ‖F (toCn u)‖ ^ q with hJdef
  have hJ : 0 ≤ J := integral_nonneg fun _ ↦ by positivity
  have h0 : ∫⁻ x, G x ∂Measure.pi (fun _ : Fin n ↦ segmentMeasure r) = ENNReal.ofReal J := by
    rw [lintegral_pi_segmentMeasure r hGm, hJdef,
      ofReal_integral_eq_lintegral_ofReal hJint (Eventually.of_forall fun _ ↦ by positivity)]
    refine setLIntegral_congr_fun (measurableSet_cube n r) fun u hu ↦ ?_
    have h3 : polyRetract 0 r (fun i ↦ (u i : ℂ)) = toCn u :=
      polyRetract_of_le hr fun i ↦ by simpa [toCn] using hmaps u hu i
    simp only [hG, h3]
  have h1 : ∫⁻ x, G x ∂Measure.pi (fun _ : Fin n ↦ ν) =
      ENNReal.ofReal (∫ z in tube n r a k, ‖F z‖ ^ q) := lintegral_pi_tubeSection hr hq0 k hF
  rw [h0, h1, ← ENNReal.ofReal_add hJ (by positivity),
    ← ENNReal.ofReal_mul (pow_nonneg hK0 _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hK0 _)
      (add_nonneg hJ (by positivity)))] at h2
  -- the constants
  have hIq : 0 ≤ I ^ q := by positivity
  have h3 : J + n * B ^ n * I ^ q ≤ W ^ q * (J + I ^ q) := by
    have hWq : W ≤ W ^ q := Real.self_le_rpow_of_one_le hW1 hq
    rw [mul_add]
    refine add_le_add (le_mul_of_one_le_left hJ (hW1.trans hWq)) ?_
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hWq) hIq
  have h4 : (C ^ n * W) ^ q * ((k : ℝ) ^ n)⁻¹ = K ^ n * W ^ q := by
    rw [hK, Real.mul_rpow (pow_nonneg hC0 _) (zero_le_one.trans hW1), div_pow,
      Real.rpow_pow_comm hC0]
    ring
  rw [h4, mul_assoc]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (pow_nonneg hK0 _))

/-- `(∫ |f|) ^ q` is at most `max 1 (μ X) ^ q` times `∫ |f| ^ q` on a finite measure space. -/
theorem rpow_integral_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} {q : ℝ} (hq : 1 ≤ q) (hf : Integrable (fun x ↦ |f x|) μ)
    (hfq : Integrable (fun x ↦ |f x| ^ q) μ) :
    (∫ x, |f x| ∂μ) ^ q ≤ max 1 (μ.real univ) ^ q * ∫ x, |f x| ^ q ∂μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hJ : 0 ≤ ∫ x, |f x| ^ q ∂μ := integral_nonneg fun _ ↦ by positivity
  rcases eq_or_ne μ 0 with h | h
  · simp [h, Real.zero_rpow hq0.ne']
  have : NeZero μ := ⟨h⟩
  set V := μ.real univ with hV
  have hV0 : 0 < V := measureReal_univ_pos
  have h1 := (convexOn_rpow hq).map_average_le (μ := μ) (f := fun x ↦ |f x|)
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq0.le) isClosed_Ici
    (Eventually.of_forall fun x ↦ abs_nonneg (f x)) hf hfq
  rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul, ← hV,
    Real.mul_rpow (inv_nonneg.2 hV0.le) (integral_nonneg fun _ ↦ abs_nonneg _),
    Real.inv_rpow hV0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hV0 q)] at h1
  refine h1.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hJ
  have h2 : V ^ q * V⁻¹ ≤ V ^ q ∨ V ^ q * V⁻¹ ≤ 1 := by
    rcases le_total 1 V with h3 | h3
    · exact Or.inl (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ h3))
    · right
      rw [mul_inv_le_iff₀ hV0, one_mul]
      exact Real.rpow_le_self_of_le_one hV0.le h3 hq
  rcases h2 with h2 | h2
  · exact h2.trans (Real.rpow_le_rpow hV0.le (le_max_right _ _) hq0.le)
  · exact h2.trans (Real.one_le_rpow (le_max_left _ _) hq0.le)

/-- The integral of `‖F‖ ^ q` on a real cube, where `‖F‖ = |p ∘ g|`, is at most a multiple of
the integral of `|p| ^ q` on `M`. -/
private theorem setIntegral_cube_chart_le (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    {ρ r q : ℝ} {g : Rn n → Rn m}
    {C : ℝ≥0} (hC : ∀ S ⊆ cube n ρ, MeasurableSet S → ∀ F : Rn m → ℝ≥0∞, Measurable F →
      ∫⁻ u in S, F (g u) ≤ C * ∫⁻ y in {y : M | (y : Rn m) ∈ g '' S}, F y ∂vol n M)
    (hr : cube n r ⊆ cube n ρ) (hq : 0 ≤ q) (p : MvPolynomial (Fin m) ℝ) {F : Cn n → ℂ}
    (hF : AnalyticOnNhd ℂ F (polydisc n r))
    (hFe : ∀ u ∈ cube n r, ‖F (toCn u)‖ = |MvPolynomial.eval (fun i ↦ g u i) p|) :
    ∫ u in cube n r, ‖F (toCn u)‖ ^ q ≤ C * ∫ x, |polyFun M p x| ^ q ∂vol n M := by
  have : IsFiniteMeasure (vol n M) := isFiniteMeasure_vol hM hs
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  set J := ∫ x, |polyFun M p x| ^ q ∂vol n M
  have hJ0 : 0 ≤ J := integral_nonneg fun _ ↦ by positivity
  set e : Rn m → ℝ := fun y ↦ MvPolynomial.eval (fun i ↦ y i) p
  have hec : Continuous e := (contDiff_eval p).continuous
  have hpq : Continuous fun x : M ↦ |polyFun M p x| ^ q :=
    (continuous_polyFun p).abs.rpow_const fun _ ↦ Or.inr hq
  have hcint : IntegrableOn (fun u ↦ ‖F (toCn u)‖ ^ q) (cube n r) := by
    refine ((hF.continuousOn.comp continuous_toCn.continuousOn fun u hu i ↦ ?_).norm.rpow_const
      fun _ _ ↦ Or.inr hq).integrableOn_compact (isCompact_cube n _)
    simpa [toCn] using hu i
  set Q : Rn m → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (|e y| ^ q)
  have hQm : Measurable Q := (hec.abs.rpow_const fun _ ↦ Or.inr hq).measurable.ennreal_ofReal
  have h3 : ∫⁻ u in cube n r, Q (g u) ≤ C * ∫⁻ x, Q x ∂vol n M :=
    (hC _ hr (measurableSet_cube n _) Q hQm).trans
      (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
  have h4 : ∫⁻ x : M, Q x ∂vol n M = ENNReal.ofReal J :=
    (ofReal_integral_eq_lintegral_ofReal
      (hpq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun _ ↦ by positivity)).symm
  have h5 : ∫⁻ u in cube n r, Q (g u) = ENNReal.ofReal (∫ u in cube n r, ‖F (toCn u)‖ ^ q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hcint (Eventually.of_forall fun _ ↦ by positivity)]
    exact setLIntegral_congr_fun (measurableSet_cube n _) fun u hu ↦ by
      simp only [hFe u hu, Q, e]
  rw [h4, h5, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg hJ0)).1 h3

/-- **Theorem 10** in a chart: the integral of `|p| ^ q` in the tube of radius `a / k` is at most
`C ^ q k⁻ⁿ ∫_M |p| ^ q`. -/
theorem exists_setIntegral_tube_chart_le (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ ρ : ℝ, 0 < ρ → ∀ b > (0 : ℝ), ∃ C : ℝ, 1 ≤ C ∧
      ∀ (a : Rn m) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m) (G : Cn n → Cn m),
        IsComplexChart M a ρ P g G → ∀ k : ℕ, 1 ≤ k →
          ∀ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k →
          ∀ q : ℝ, 1 ≤ q → ∫ z in tube n (θ * ρ) b k, ‖cEval p (G z)‖ ^ q ≤
            C ^ q * ((k : ℝ) ^ n)⁻¹ * ∫ x, |polyFun M p x| ^ q ∂vol n M := by
  obtain ⟨θ, hθ0, hθ1, H1⟩ := exists_norm_chart_le hM hs ha
  obtain ⟨C₃, H3⟩ := exists_lintegral_chart_le m n
  have : IsFiniteMeasure (vol n M) := isFiniteMeasure_vol hM hs
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  set V : ℝ := max 1 ((vol n M).real univ)
  set D : ℝ := max 1 (C₃ : ℝ) + V
  have hV1 : 1 ≤ V := le_max_left _ _
  have hC₃1 : (1 : ℝ) ≤ max 1 (C₃ : ℝ) := le_max_left _ _
  have hD1 : 1 ≤ D := hV1.trans (le_add_of_nonneg_left (zero_le_one.trans hC₃1))
  refine ⟨θ, hθ0, hθ1, fun ρ hρ b hb ↦ ?_⟩
  obtain ⟨C₁, hC₁, H⟩ := H1 ρ hρ
  obtain ⟨C₂, hC₂, H2⟩ := exists_setIntegral_tube_le_pi n hC₁ hb (mul_pos hθ0 hρ)
  refine ⟨C₂ * D, one_le_mul_of_one_le_of_one_le hC₂ hD1, fun a P g G h k hk p hp q hq ↦ ?_⟩
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hsub : polydisc n (θ * ρ) ⊆ polydisc n ρ := fun z hz i ↦
    (hz i).trans (mul_le_of_le_one_left hρ.le hθ1.le)
  set F : Cn n → ℂ := fun z ↦ cEval p (G z) with hF
  have hFa : AnalyticOnNhd ℂ F (polydisc n (θ * ρ)) := fun z hz ↦
    analyticAt_cEval (h.analyticOnNhd z (hsub hz)) p
  set I := ∫ x, |polyFun M p x| ∂vol n M
  set J := ∫ x, |polyFun M p x| ^ q ∂vol n M
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
  have hJ0 : 0 ≤ J := integral_nonneg fun _ ↦ by positivity
  have h1 := H2 k hk q hq F I hI0 hFa (H a P g G h k hk p hp)
  have hcube : ∀ u ∈ cube n (θ * ρ), u ∈ cube n ρ := fun u hu i ↦
    (hu i).trans (mul_le_of_le_one_left hρ.le hθ1.le)
  -- the integral on the real cube
  have hint : ∀ f : M → ℝ, Continuous f → Integrable f (vol n M) := fun f hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpq : Continuous fun x : M ↦ |polyFun M p x| ^ q :=
    (continuous_polyFun p).abs.rpow_const fun _ ↦ Or.inr hq0
  have hIq : I ^ q ≤ V ^ q * J :=
    rpow_integral_abs_le hq (hint _ (continuous_polyFun p).abs) (hint _ hpq)
  have h2 : ∫ u in cube n (θ * ρ), ‖F (toCn u)‖ ^ q ≤ C₃ * J :=
    setIntegral_cube_chart_le hM hs (H3 M a ρ P g h.toIsGraphChart) hcube hq0 p
      hFa fun u hu ↦ by
        simp only [hF, h.real u (hcube u hu), cEval_toCn, Complex.norm_real, Real.norm_eq_abs]
  have h6 : (∫ u in cube n (θ * ρ), ‖F (toCn u)‖ ^ q) + I ^ q ≤ D ^ q * J := by
    refine (add_le_add h2 hIq).trans ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hJ0
    refine le_trans (add_le_add ?_ le_rfl)
      (Real.add_rpow_le_rpow_add (zero_le_one.trans hC₃1) (zero_le_one.trans hV1) hq)
    exact (le_max_right _ _).trans (Real.self_le_rpow_of_one_le hC₃1 hq)
  have hC₂0 : 0 ≤ C₂ := zero_le_one.trans hC₂
  have h7 : 0 ≤ C₂ ^ q * ((k : ℝ) ^ n)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg hC₂0 _) (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg _) _))
  refine h1.trans ((mul_le_mul_of_nonneg_left h6 h7).trans_eq ?_)
  rw [Real.mul_rpow hC₂0 (zero_le_one.trans hD1)]
  ring

end RealSampling
