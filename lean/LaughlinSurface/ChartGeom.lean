-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Jets

@[expose] public section

/-!
# A physical frame as a measurable parametrization

The parametrization `P.pt` of a disc by the physical coordinate, extended by a constant to the whole
plane, and the density of the normalized physical area in this coordinate.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

namespace ChartGeom

/-- Integrals of nonnegative functions over a coordinate region. -/
lemma setLIntegral_eq {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [MeasurableSpace X] [BorelSpace X] {h : SurfMetric X}
    {μ : Measure X} (hμ : h.IsArea μ) {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c) {B : Set ℂ}
    (hB : IsOpen B) (hBt : B ⊆ c.target) {f : X → ENNReal} (hf : Measurable f) :
    ∫⁻ x in c.symm '' B, f x ∂μ = ∫⁻ z in B, ENNReal.ofReal (h.dens c z) * f (c.symm z) := by
  have hcm : AEMeasurable c (μ.restrict c.source) :=
    c.continuousOn.aemeasurable c.open_source.measurableSet
  have himg : c.symm '' B = c.source ∩ c ⁻¹' B := c.symm_image_eq_source_inter_preimage hBt
  have hSm : MeasurableSet (c.source ∩ c ⁻¹' B) :=
    (c.isOpen_inter_preimage hB).measurableSet
  have hd : ContinuousOn (h.dens c) B := (h.smooth c hc).continuousOn.mono hBt
  have e1 : (μ.restrict (c.source ∩ c ⁻¹' B)).map c =
      (volume.restrict B).withDensity (fun z => ENNReal.ofReal (h.dens c z)) := by
    have h1 := congrArg (fun ν : Measure ℂ => ν.restrict B) (hμ c hc)
    rwa [Measure.restrict_map_of_aemeasurable hcm hB.measurableSet,
      restrict_withDensity hB.measurableSet, Measure.restrict_restrict hB.measurableSet,
      inter_eq_left.2 hBt, Measure.restrict_restrict' c.open_source.measurableSet,
      inter_comm] at h1
  have hgm : AEMeasurable (fun z => f (c.symm z)) (volume.restrict B) :=
    hf.comp_aemeasurable ((c.continuousOn_symm.mono hBt).aemeasurable hB.measurableSet)
  have h2 : AEMeasurable (fun z => f (c.symm z)) ((μ.restrict (c.source ∩ c ⁻¹' B)).map c) := by
    rw [e1]; exact hgm.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [himg]
  calc ∫⁻ x in c.source ∩ c ⁻¹' B, f x ∂μ
      = ∫⁻ x in c.source ∩ c ⁻¹' B, (fun z => f (c.symm z)) (c x) ∂μ :=
        setLIntegral_congr_fun hSm fun x hx => by simp only [c.left_inv hx.1]
    _ = ∫⁻ z, f (c.symm z) ∂((μ.restrict (c.source ∩ c ⁻¹' B)).map c) :=
        (lintegral_map' h2 (hcm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))).symm
    _ = _ := by
        rw [e1, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
          (hd.aemeasurable hB.measurableSet).ennreal_ofReal
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        rfl

/-- An affine change of variable `z = a + ζ / l` in the plane. -/
lemma setLIntegral_affine {l : ℝ} (hl : 0 < l) (a : ℂ) {S : Set ℂ} (hS : MeasurableSet S)
    (g : ℂ → ENNReal) :
    ∫⁻ z in (fun ζ : ℂ => a + ζ / l) '' S, g z =
      ∫⁻ ζ in S, ENNReal.ofReal ((l ^ 2)⁻¹) * g (a + ζ / l) := by
  have hl' : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  have hd (ζ : ℂ) : HasFDerivAt (fun ζ : ℂ => a + ζ / l) (l⁻¹ • ContinuousLinearMap.id ℝ ℂ) ζ := by
    have h1 := ((hasFDerivAt_id (𝕜 := ℝ) ζ).const_smul l⁻¹).const_add a
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [id, Pi.smul_apply, real_smul, ofReal_inv]
    ring
  have hinj : InjOn (fun ζ : ℂ => a + ζ / l) S := fun ζ _ ξ _ he => by
    simpa [div_left_inj' hl'] using he
  have hdet : |(l⁻¹ • ContinuousLinearMap.id ℝ ℂ).det| = (l ^ 2)⁻¹ := by
    have h1 : (l⁻¹ • ContinuousLinearMap.id ℝ ℂ).det = (l⁻¹) ^ 2 := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
        finrank_real_complex]
      simp
    rw [h1, inv_pow, abs_of_pos (by positivity)]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun ζ _ => (hd ζ).hasFDerivWithinAt) hinj]
  simp only [hdet]

section frame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}
  {w : E.HermWeight} {h : SurfMetric X} {L m R δ : ℝ} {o : X}

/-- The coordinate of the chart in terms of the physical coordinate. -/
lemma aff_mem_ball (P : HolLine.PhysFrame w h L m R δ o) {ζ : ℂ} {R₁ : ℝ} :
    P.c o + ζ / P.lam ∈ Metric.ball (P.c o) (R₁ / P.lam) ↔ ‖ζ‖ < R₁ := by
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_div, norm_real, Real.norm_eq_abs,
    abs_of_pos P.lam_pos, div_lt_div_iff_of_pos_right P.lam_pos]

lemma aff_mem (P : HolLine.PhysFrame w h L m R δ o) {ζ : ℂ} (hζ : ‖ζ‖ < R) :
    P.c o + ζ / P.lam ∈ P.c.target :=
  P.sub (Metric.ball_subset_closedBall ((aff_mem_ball P).2 hζ))

lemma aff_image_ball (P : HolLine.PhysFrame w h L m R δ o) (R₁ : ℝ) :
    (fun ζ : ℂ => P.c o + ζ / P.lam) '' Metric.ball 0 R₁ =
      Metric.ball (P.c o) (R₁ / P.lam) := by
  have hl : (P.lam : ℂ) ≠ 0 := ofReal_ne_zero.2 P.lam_pos.ne'
  ext z
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    exact (aff_mem_ball P).2 (mem_ball_zero_iff.1 hζ)
  · intro hz
    have e : P.c o + (z - P.c o) * P.lam / P.lam = z := by
      rw [mul_div_cancel_right₀ _ hl]; ring
    exact ⟨(z - P.c o) * P.lam, mem_ball_zero_iff.2 ((aff_mem_ball P).1 (by rwa [e])), e⟩

lemma continuousOn_pt (P : HolLine.PhysFrame w h L m R δ o) :
    ContinuousOn P.pt (Metric.ball 0 R) :=
  P.c.continuousOn_symm.comp (f := fun ζ : ℂ => P.c o + ζ / P.lam) (by fun_prop)
    fun _ hζ => aff_mem P (mem_ball_zero_iff.1 hζ)

lemma dens_center_pos (P : HolLine.PhysFrame w h L m R δ o) : 0 < h.dens P.c (P.c o) :=
  h.pos P.c P.c_hol _ (P.c.map_source P.mem)

/-- The square of `r` is the ratio of the densities. -/
lemma r_sq (P : HolLine.PhysFrame w h L m R δ o) {ζ : ℂ} (hζ : ‖ζ‖ < R) :
    P.r ζ ^ 2 = h.dens P.c (P.c o + ζ / P.lam) / h.dens P.c (P.c o) :=
  Real.sq_sqrt (div_pos (h.pos P.c P.c_hol _ (aff_mem P hζ)) (dens_center_pos P)).le

lemma continuousOn_r (P : HolLine.PhysFrame w h L m R δ o) :
    ContinuousOn P.r (Metric.ball 0 R) := by
  have h1 : ContinuousOn (fun ζ : ℂ => h.dens P.c (P.c o + ζ / P.lam)) (Metric.ball 0 R) :=
    (h.smooth P.c P.c_hol).continuousOn.comp (f := fun ζ : ℂ => P.c o + ζ / P.lam) (by fun_prop)
      fun _ hζ => aff_mem P (mem_ball_zero_iff.1 hζ)
  exact (h1.div_const _).sqrt

lemma ball_sub_target (P : HolLine.PhysFrame w h L m R δ o) {R₁ : ℝ} (hR : R₁ ≤ R) :
    Metric.ball (P.c o) (R₁ / P.lam) ⊆ P.c.target :=
  (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
    (div_le_div_of_nonneg_right hR P.lam_pos.le))).trans P.sub

end frame

end ChartGeom

namespace HolLine

namespace PhysFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}
  {w : E.HermWeight} {h : SurfMetric X} {L m R δ : ℝ} {o : X}

open Classical in
/-- The parametrization of the disc, extended by the constant `o`. -/
def chi (P : PhysFrame w h L m R δ o) (ζ : ℂ) : X := if ‖ζ‖ < R then P.pt ζ else o

open Classical in
/-- The density of the normalized physical area against `dx dy / π`, extended by one. -/
def cdens (P : PhysFrame w h L m R δ o) (ζ : ℂ) : ℝ := if ‖ζ‖ < R then P.r ζ ^ 2 else 1

theorem chi_zero (P : PhysFrame w h L m R δ o) : P.chi 0 = o := by
  unfold chi
  split_ifs
  · rw [pt, zero_div, add_zero, P.c.left_inv P.mem]
  · rfl

theorem chi_of_lt (P : PhysFrame w h L m R δ o) {ζ : ℂ} (hζ : ‖ζ‖ < R) : P.chi ζ = P.pt ζ :=
  ite_eq_left hζ

theorem chi_measurable [MeasurableSpace X] [BorelSpace X] (P : PhysFrame w h L m R δ o) :
    Measurable P.chi := by
  classical
  have h1 : P.chi = (Metric.ball (0 : ℂ) R).piecewise P.pt fun _ => o := by
    funext ζ
    simp only [chi, Set.piecewise, mem_ball_zero_iff]
  rw [h1]
  exact (ChartGeom.continuousOn_pt P).measurable_piecewise continuousOn_const measurableSet_ball

theorem cdens_measurable (P : PhysFrame w h L m R δ o) : Measurable P.cdens := by
  classical
  have h1 : P.cdens = (Metric.ball (0 : ℂ) R).piecewise (fun ζ => P.r ζ ^ 2) fun _ => 1 := by
    funext ζ
    simp only [cdens, Set.piecewise, mem_ball_zero_iff]
  rw [h1]
  exact ((ChartGeom.continuousOn_r P).pow 2).measurable_piecewise continuousOn_const
    measurableSet_ball

theorem cdens_near (P : PhysFrame w h L m R δ o) {ζ : ℂ} (hζ : ‖ζ‖ < R) : |P.cdens ζ - 1| ≤ δ := by
  rw [cdens, ite_eq_left hζ, ChartGeom.r_sq P hζ]
  exact P.dens_near ζ hζ

/-- The image of a disc is a coordinate disc. -/
lemma chi_image (P : PhysFrame w h L m R δ o) {R₁ : ℝ} (hR : R₁ ≤ R) :
    P.chi '' Metric.ball 0 R₁ = P.c.symm '' Metric.ball (P.c o) (R₁ / P.lam) := by
  rw [← ChartGeom.aff_image_ball P, image_image]
  exact image_congr fun ζ hζ => P.chi_of_lt ((mem_ball_zero_iff.1 hζ).trans_le hR)

lemma chi_image_isOpen (P : PhysFrame w h L m R δ o) {R₁ : ℝ} (hR : R₁ ≤ R) :
    IsOpen (P.chi '' Metric.ball 0 R₁) := by
  rw [P.chi_image hR]
  exact P.c.isOpen_image_symm_of_subset_target Metric.isOpen_ball (ChartGeom.ball_sub_target P hR)

theorem chi_image_measurable [MeasurableSpace X] [BorelSpace X] (P : PhysFrame w h L m R δ o)
    {R₁ : ℝ} (hR : R₁ ≤ R) : MeasurableSet (P.chi '' Metric.ball 0 R₁) :=
  (P.chi_image_isOpen hR).measurableSet

/-- Integrals over the image of a disc, for the normalized physical area. -/
theorem lintegral_chi [MeasurableSpace X] [BorelSpace X] (P : PhysFrame w h L m R δ o)
    (hL : 0 < L ^ 2) {μ : Measure X} (hμ : h.IsArea μ) {R₁ : ℝ} (hR : R₁ ≤ R) (f : X → ENNReal)
    (hf : Measurable f) :
    ∫⁻ x in P.chi '' Metric.ball 0 R₁, f x ∂(ENNReal.ofReal (L ^ 2 / (2 * Real.pi)) • μ) =
      ∫⁻ ζ in Metric.ball (0 : ℂ) R₁, ENNReal.ofReal (P.cdens ζ / Real.pi) * f (P.chi ζ) := by
  have hd0 := ChartGeom.dens_center_pos P
  have hl := P.lam_pos
  rw [P.chi_image hR, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ChartGeom.setLIntegral_eq hμ P.c_hol Metric.isOpen_ball (ChartGeom.ball_sub_target P hR) hf,
    ← ChartGeom.aff_image_ball P, ChartGeom.setLIntegral_affine hl _ measurableSet_ball,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_ball fun ζ hζ => ?_
  have hζ' : ‖ζ‖ < R := (mem_ball_zero_iff.1 hζ).trans_le hR
  have h1 : L ^ 2 = 2 * P.lam ^ 2 / h.dens P.c (P.c o) := by
    rw [P.lam_sq]; field_simp
  have h2 : L ^ 2 / (2 * Real.pi) * ((P.lam ^ 2)⁻¹ * h.dens P.c (P.c o + ζ / P.lam)) =
      P.cdens ζ / Real.pi := by
    rw [cdens, ite_eq_left hζ', ChartGeom.r_sq P hζ', h1]
    field_simp
  rw [P.chi_of_lt hζ', pt, ← h2, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  ring

end PhysFrame

end HolLine

end LaughlinSurface
