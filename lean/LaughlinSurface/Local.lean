-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Geometry
public import LaughlinSurface.Poisson
public import LaughlinSurface.Frame

@[expose] public section

/-!
# The local limit of the Bergman kernel

At the scale `L`, and in suitable coordinates and frames, a line whose curvature is close to `m`
times the area looks like the plane with the weight `exp (-m |ζ|²)`. The vectors that represent
evaluations then converge to `exp (m ζ conj ζ')` on bounded sets, uniformly over all surfaces of the
same bounded geometry.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

namespace Planar

/-! ### Radial weights and holomorphic functions -/

/-- Integration in polar coordinates of a continuous function that vanishes outside a disc. -/
lemma integral_polar {G : ℂ → ℂ} (hG : Continuous G) {r : ℝ}
    (h0 : ∀ z : ℂ, r ≤ ‖z‖ → G z = 0) :
    ∫ z, G z = ∫ s in Ioo (0 : ℝ) r, (s : ℂ) * ∫ θ in (-Real.pi)..Real.pi, G (s * exp (θ * I)) := by
  rw [← Complex.integral_comp_polarCoord_symm]
  have hset : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := polarCoord_target
  have hsub : Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rw [hset]; exact prod_mono Ioo_subset_Ioi_self subset_rfl
  set g : ℝ × ℝ → ℂ := fun p => p.1 • G (Complex.polarCoord.symm p) with hg
  have hg2 : ∀ p ∈ polarCoord.target \ (Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi), g p = 0 := by
    rintro ⟨s, θ⟩ ⟨h1, h3⟩
    rw [hset] at h1
    have hs : 0 < s := h1.1
    have hsr : r ≤ s := by
      by_contra hlt
      exact h3 ⟨⟨hs, not_le.1 hlt⟩, h1.2⟩
    have hz : G (Complex.polarCoord.symm (s, θ)) = 0 := by
      refine h0 _ ?_
      rw [Complex.norm_polarCoord_symm, abs_of_pos hs]; exact hsr
    simp only [hg, hz, smul_zero]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero polarCoord.open_target.measurableSet hsub
    hg2]
  have hgc : EqOn g (fun p => (p.1 : ℂ) * G (p.1 * exp (p.2 * I)))
      (Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi) := by
    rintro ⟨s, θ⟩ ⟨hs, _⟩
    have h3 : Complex.polarCoord.symm (s, θ) = s * exp (θ * I) := by
      rw [Complex.polarCoord_symm_apply, exp_mul_I, ofReal_cos, ofReal_sin]
    simp only [hg]
    rw [h3, real_smul]
  have hcont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * G (p.1 * exp (p.2 * I))) :=
    (continuous_ofReal.comp continuous_fst).mul (hG.comp (by fun_prop))
  have hint : IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * G (p.1 * exp (p.2 * I)))
      (Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hgc,
    Measure.volume_eq_prod, setIntegral_prod _ hint]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
  simp only
  rw [integral_const_mul, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo]

/-- The mean value property on a circle. -/
lemma circle_mean {F : ℂ → ℂ} {r s : ℝ} (hs : 0 < s) (hsr : s < r)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 r)) :
    ∫ θ in (-Real.pi)..Real.pi, F (s * exp (θ * I)) = 2 * Real.pi * F 0 := by
  have h1 : Real.circleAverage F 0 s = F 0 := by
    refine DiffContOnCl.circleAverage ?_
    refine DifferentiableOn.diffContOnCl (hF.mono ?_)
    rw [abs_of_pos hs]
    exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hsr)
  rw [Real.circleAverage_eq_integral_add (-Real.pi)] at h1
  have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * Real.pi)
    (fun θ => F (circleMap 0 s θ)) (-Real.pi)
  rw [h2, show (0 : ℝ) + -Real.pi = -Real.pi by ring,
    show 2 * Real.pi + -Real.pi = Real.pi by ring] at h1
  have h3 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [inv_smul_eq_iff₀ h3] at h1
  simp only [circleMap, zero_add] at h1
  rw [h1, real_smul]
  push_cast; ring

/-- A radial weight with support in a disc sees only the value of a holomorphic function at the
centre. -/
lemma integral_radial_mul {W : ℂ → ℝ} (hW : Continuous W) (hrad : ∀ z z' : ℂ, ‖z‖ = ‖z'‖ → W z = W z')
    {r r' : ℝ} (hr : r' < r) (hW0 : ∀ z, r' ≤ ‖z‖ → W z = 0) {F : ℂ → ℂ} {a : ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball a r)) :
    ∫ z, (W (z - a) : ℂ) * F z = (∫ z, (W z : ℂ)) * F a := by
  have h1 : ∫ z, (W (z - a) : ℂ) * F z = ∫ z, (W z : ℂ) * F (z + a) := by
    rw [← integral_add_right_eq_self (fun z => (W (z - a) : ℂ) * F z) a]
    simp only [add_sub_cancel_right]
  rw [h1, ← integral_mul_const]
  set F₁ : ℂ → ℂ := fun z => F (z + a) with hF₁
  have hFd : DifferentiableOn ℂ F₁ (Metric.ball 0 r) := by
    refine hF.comp (by fun_prop) fun z hz => ?_
    rw [mem_ball_zero_iff] at hz
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]; exact hz
  have hWc : Continuous fun z => (W z : ℂ) := continuous_ofReal.comp hW
  have hc : Continuous fun z => (W z : ℂ) * F₁ z := by
    rw [continuous_iff_continuousAt]
    intro z
    rcases lt_or_ge ‖z‖ r with hz | hz
    · exact hWc.continuousAt.mul
        (hFd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)))
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show r' < ‖z‖ from hr.trans_le hz)] with w hw
      have hw' : r' < ‖w‖ := hw
      simp [hW0 w hw'.le]
  have h0 : F a = F₁ 0 := by simp [hF₁]
  rw [h0, integral_polar (r := r') hc (fun z hz => by simp [hW0 z hz]),
    integral_polar (r := r') (G := fun z => (W z : ℂ) * F₁ 0) (hWc.mul continuous_const)
      (fun z hz => by simp [hW0 z hz])]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have hn (θ : ℝ) : ‖(s : ℂ) * exp (θ * I)‖ = ‖(s : ℂ)‖ := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hWs (θ : ℝ) : W (s * exp (θ * I)) = W s := hrad _ _ (hn θ)
  simp only [hWs]
  rw [intervalIntegral.integral_const_mul, circle_mean hs.1 (hs.2.trans hr) hFd,
    intervalIntegral.integral_const, real_smul]
  push_cast; ring

/-! ### A radial cutoff -/

/-- A smooth radial function that is one on the disc of radius `ρ` and zero outside the disc of
radius `2ρ`. -/
def rcut (ρ : ℝ) (z : ℂ) : ℝ := Real.smoothTransition ((4 - ‖z‖ ^ 2 / ρ ^ 2) / 3)

lemma rcut_smooth (ρ : ℝ) : ContDiff ℝ ∞ (rcut ρ) := by
  refine Real.smoothTransition.contDiff.comp ?_
  exact (contDiff_const.sub ((contDiff_id.norm_sq ℂ).div_const _)).div_const _

lemma rcut_rad (ρ : ℝ) (z z' : ℂ) (h : ‖z‖ = ‖z'‖) : rcut ρ z = rcut ρ z' := by
  simp only [rcut, h]

lemma rcut_nonneg (ρ : ℝ) (z : ℂ) : 0 ≤ rcut ρ z := Real.smoothTransition.nonneg _
lemma rcut_le_one (ρ : ℝ) (z : ℂ) : rcut ρ z ≤ 1 := Real.smoothTransition.le_one _

lemma rcut_one {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ ≤ ρ) : rcut ρ z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : ‖z‖ ^ 2 / ρ ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  linarith

lemma rcut_zero {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : 2 * ρ ≤ ‖z‖) : rcut ρ z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : 4 ≤ ‖z‖ ^ 2 / ρ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc 4 * ρ ^ 2 = (2 * ρ) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hz 2
  linarith

lemma one_sub_rcut_le {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) : 1 - rcut ρ z ≤ ‖z‖ ^ 2 / ρ ^ 2 := by
  rcases le_or_gt ‖z‖ ρ with hz | hz
  · rw [rcut_one hρ hz, sub_self]; positivity
  · have h1 : 1 ≤ ‖z‖ ^ 2 / ρ ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hρ.le hz.le 2
    linarith [rcut_nonneg ρ z]

lemma dbarC_normSq (z : ℂ) : dbarC (fun ζ => ((‖ζ‖ ^ 2 : ℝ) : ℂ)) z = z := by
  have h1 : (fun ζ : ℂ => ((‖ζ‖ ^ 2 : ℝ) : ℂ)) = fun ζ => ζ * conj ζ := by
    funext ζ; push_cast; rw [mul_conj']
  have h2 : DifferentiableAt ℂ (fun ζ : ℂ => ζ) z := differentiableAt_id
  rw [h1, dbarC_mul (F := fun ζ => ζ) (G := fun ζ => conj ζ) (h2.restrictScalars ℝ) conjCLE.differentiableAt,
    dbarC_of_hol h2, dbarC_conj_hol (φ := fun ζ => ζ) h2]
  simp

/-- The gradient of the cutoff. -/
lemma dbarC_rcut {T ρ : ℝ} (hT : ∀ s, |deriv Real.smoothTransition s| ≤ T) (hρ : 1 ≤ ρ) (z : ℂ) :
    ‖dbarC (fun ζ => (rcut ρ ζ : ℂ)) z‖ ^ 2 ≤ T ^ 2 * (‖z‖ ^ 2 / ρ ^ 2) := by
  have hρ0 : 0 < ρ := by linarith
  have hT0 : 0 ≤ T := (abs_nonneg _).trans (hT 0)
  have hsq : DifferentiableAt ℝ (fun ζ : ℂ => ‖ζ‖ ^ 2) z :=
    ((contDiff_id.norm_sq ℂ (n := 1)).differentiable (by norm_num)) z
  have hG : DifferentiableAt ℝ (fun ζ : ℂ => (4 - ‖ζ‖ ^ 2 / ρ ^ 2) / 3) z := by
    have h0 : ContDiff ℝ 1 (fun ζ : ℂ => (4 - ‖ζ‖ ^ 2 / ρ ^ 2) / 3) :=
      (contDiff_const.sub ((contDiff_id.norm_sq ℂ).div_const _)).div_const _
    exact (h0.differentiable (by norm_num)) z
  have h1 := dbarC_comp_real (θ := Real.smoothTransition)
    (G := fun ζ : ℂ => (4 - ‖ζ‖ ^ 2 / ρ ^ 2) / 3) (z := z)
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _) hG
  have h2 : dbarC (fun ζ : ℂ => (((4 - ‖ζ‖ ^ 2 / ρ ^ 2) / 3 : ℝ) : ℂ)) z =
      -(1 / (3 * ρ ^ 2) : ℝ) * z := by
    have e1 : (fun ζ : ℂ => (((4 - ‖ζ‖ ^ 2 / ρ ^ 2) / 3 : ℝ) : ℂ)) =
        fun ζ => (4 / 3 : ℂ) + (-(1 / (3 * ρ ^ 2) : ℝ) : ℂ) * ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by
      funext ζ; push_cast; field_simp; ring
    have hsqc : DifferentiableAt ℝ (fun ζ : ℂ => ((‖ζ‖ ^ 2 : ℝ) : ℂ)) z :=
      ofRealCLM.differentiableAt.comp z hsq
    rw [e1, dbarC_add (F := fun _ => (4 / 3 : ℂ)) (differentiableAt_const _)
      (hsqc.const_mul _), dbarC_const,
      dbarC_mul (F := fun _ => (-(1 / (3 * ρ ^ 2) : ℝ) : ℂ)) (differentiableAt_const _) hsqc,
      dbarC_const, dbarC_normSq]
    ring
  have h3 : dbarC (fun ζ => (rcut ρ ζ : ℂ)) z = _ := h1
  rw [h3, h2, norm_mul, norm_mul, norm_real, norm_neg, norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (3 * ρ ^ 2))]
  have h4 : 1 / (3 * ρ ^ 2) * ‖z‖ ≤ ‖z‖ / ρ := by
    rw [one_div, ← div_eq_inv_mul]
    refine div_le_div_of_nonneg_left (norm_nonneg _) hρ0 ?_
    nlinarith
  calc _ ≤ (T * (‖z‖ / ρ)) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        exact mul_le_mul (hT _) h4 (by positivity) hT0
    _ = _ := by rw [mul_pow, div_pow]

/-! ### The Gaussian weight and the planar kernel -/

/-- The planar weight. -/
def gw (m : ℝ) (z : ℂ) : ℝ := Real.exp (-(m * ‖z‖ ^ 2))

/-- The planar kernel. -/
def pk (m : ℝ) (a z : ℂ) : ℂ := exp (m * (z * conj a))

variable {m : ℝ}

lemma gw_pos (m : ℝ) (z : ℂ) : 0 < gw m z := Real.exp_pos _

lemma gw_continuous (m : ℝ) : Continuous (gw m) := by unfold gw; fun_prop

lemma pk_smooth (m : ℝ) (a : ℂ) : ContDiff ℝ ∞ (pk m a) := by
  have h1 : ContDiff ℂ ∞ (pk m a) :=
    contDiff_exp.comp (contDiff_const.mul (contDiff_id.mul contDiff_const))
  exact h1.restrict_scalars ℝ

lemma pk_hol (m : ℝ) (a : ℂ) : Differentiable ℂ (pk m a) := by unfold pk; fun_prop

lemma integral_gw (hm : 0 < m) : ∫ z, gw m z = Real.pi / m := by
  have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) hm
  rw [finrank_real_complex] at h1
  norm_num at h1
  rw [← h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp [gw]

lemma integrable_gw (hm : 0 < m) : Integrable (gw m) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_gw hm]
  have := Real.pi_pos
  positivity

lemma integrable_sq_gw (hm : 0 < m) : Integrable (fun z => ‖z‖ ^ 2 * gw m z) := by
  refine ((integrable_gw (half_pos hm)).const_mul (2 / m)).mono'
    ((by fun_prop : Continuous fun z : ℂ => ‖z‖ ^ 2).mul (gw_continuous m)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have h1 := gw_pos m z
  rw [Real.norm_of_nonneg (by positivity)]
  have h2 : m / 2 * ‖z‖ ^ 2 ≤ Real.exp (m / 2 * ‖z‖ ^ 2) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have h3 : gw (m / 2) z = Real.exp (m / 2 * ‖z‖ ^ 2) * gw m z := by
    simp only [gw]; rw [← Real.exp_add]; congr 1; ring
  rw [h3]
  calc ‖z‖ ^ 2 * gw m z = 2 / m * (m / 2 * ‖z‖ ^ 2 * gw m z) := by field_simp
    _ ≤ _ := by gcongr

/-- The second moment of the normalized weight. -/
def M2 (m : ℝ) : ℝ := m / Real.pi * ∫ z, ‖z‖ ^ 2 * gw m z

lemma M2_nonneg (hm : 0 < m) : 0 ≤ M2 m := by
  have := Real.pi_pos
  refine mul_nonneg (by positivity) (integral_nonneg fun z => ?_)
  have := gw_pos m z
  positivity

lemma normSq_sub_eq (a z : ℂ) : ‖z - a‖ ^ 2 = ‖z‖ ^ 2 + ‖a‖ ^ 2 - 2 * (z * conj a).re := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_sub]

lemma gw_mul_pk (m : ℝ) (a z : ℂ) :
    gw m z * ‖pk m a z‖ ^ 2 = Real.exp (m * ‖a‖ ^ 2) * gw m (z - a) := by
  simp only [gw, pk]
  rw [norm_exp, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, normSq_sub_eq, re_ofReal_mul]
  congr 1; push_cast; ring

lemma gw_mul_conj_pk (m : ℝ) (a z : ℂ) :
    (gw m z : ℂ) * conj (pk m a z) = (gw m (z - a) : ℂ) * exp (-(m * ((z - a) * conj a))) := by
  simp only [gw, pk]
  push_cast
  rw [← exp_conj, ← exp_add, ← exp_add, ← mul_conj', ← mul_conj']
  congr 1
  simp only [map_mul, map_sub, conj_conj, conj_ofReal]
  ring

lemma pk_self (m : ℝ) (a : ℂ) : pk m a a = (Real.exp (m * ‖a‖ ^ 2) : ℂ) := by
  simp only [pk]; push_cast; rw [mul_conj']

/-! ### The cut off kernel -/

/-- The planar kernel, cut off around its centre. -/
def cpk (m ρ : ℝ) (a z : ℂ) : ℂ := (rcut ρ (z - a) : ℂ) * pk m a z

lemma cpk_smooth (m ρ : ℝ) (a : ℂ) : ContDiff ℝ ∞ (cpk m ρ a) :=
  (ofRealCLM.contDiff.comp ((rcut_smooth ρ).comp (contDiff_id.sub contDiff_const))).mul
    (pk_smooth m a)

lemma cpk_zero {ρ : ℝ} (hρ : 0 < ρ) {a z : ℂ} (hz : 2 * ρ ≤ ‖z - a‖) : cpk m ρ a z = 0 := by
  simp [cpk, rcut_zero hρ hz]

lemma cpk_eq {ρ : ℝ} (hρ : 0 < ρ) {a z : ℂ} (hz : ‖z - a‖ ≤ ρ) : cpk m ρ a z = pk m a z := by
  simp [cpk, rcut_one hρ hz]

lemma norm_cpk_le (m ρ : ℝ) (a z : ℂ) : ‖cpk m ρ a z‖ ≤ ‖pk m a z‖ := by
  rw [cpk, norm_mul, norm_real, Real.norm_of_nonneg (rcut_nonneg _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (rcut_le_one _ _)

/-- The product of a function with compact support in a disc and a function that is continuous on a
larger disc. -/
lemma continuous_mul_of_support {W f : ℂ → ℂ} (hW : Continuous W) {a : ℂ} {r r' : ℝ} (hr : r' < r)
    (hW0 : ∀ z, r' ≤ ‖z - a‖ → W z = 0) (hf : ContinuousOn f (Metric.ball a r)) :
    Continuous fun z => W z * f z := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases lt_or_ge ‖z - a‖ r with hz | hz
  · refine hW.continuousAt.mul (hf.continuousAt (Metric.isOpen_ball.mem_nhds ?_))
    rwa [Metric.mem_ball, dist_eq_norm]
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [(isOpen_lt continuous_const
      (continuous_id.sub continuous_const).norm).mem_nhds
      (show r' < ‖z - a‖ from hr.trans_le hz)] with w hw
    have hw' : r' < ‖w - a‖ := hw
    simp [hW0 w hw'.le]

/-- The mass of the cutoff. -/
def mass (m ρ : ℝ) : ℝ := ∫ z, rcut ρ z * gw m z

lemma integrable_mass (hm : 0 < m) (ρ : ℝ) : Integrable (fun z => rcut ρ z * gw m z) := by
  refine (integrable_gw hm).mono'
    ((rcut_smooth ρ).continuous.mul (gw_continuous m)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have h1 := gw_pos m z
  rw [Real.norm_of_nonneg (mul_nonneg (rcut_nonneg _ _) h1.le)]
  exact mul_le_of_le_one_left h1.le (rcut_le_one _ _)

lemma mass_le (hm : 0 < m) (ρ : ℝ) : m / Real.pi * mass m ρ ≤ 1 := by
  have hpi := Real.pi_pos
  have h1 : mass m ρ ≤ Real.pi / m := by
    rw [← integral_gw hm]
    refine integral_mono (integrable_mass hm ρ) (integrable_gw hm) fun z => ?_
    exact mul_le_of_le_one_left (gw_pos m z).le (rcut_le_one _ _)
  calc m / Real.pi * mass m ρ ≤ m / Real.pi * (Real.pi / m) := by gcongr
    _ = 1 := by field_simp

lemma le_mass (hm : 0 < m) {ρ : ℝ} (hρ : 0 < ρ) : 1 - M2 m / ρ ^ 2 ≤ m / Real.pi * mass m ρ := by
  have hpi := Real.pi_pos
  have h1 : Real.pi / m - (∫ z, ‖z‖ ^ 2 * gw m z) / ρ ^ 2 ≤ mass m ρ := by
    rw [← integral_gw hm, ← integral_div,
      ← integral_sub (integrable_gw hm) ((integrable_sq_gw hm).div_const _)]
    refine integral_mono ((integrable_gw hm).sub ((integrable_sq_gw hm).div_const _))
      (integrable_mass hm ρ) fun z => ?_
    have h2 := one_sub_rcut_le hρ z
    have h3 := mul_le_mul_of_nonneg_right h2 (gw_pos m z).le
    simp only
    have h4 : ‖z‖ ^ 2 * gw m z / ρ ^ 2 = ‖z‖ ^ 2 / ρ ^ 2 * gw m z := by ring
    rw [h4]; linarith
  calc 1 - M2 m / ρ ^ 2
      = m / Real.pi * (Real.pi / m - (∫ z, ‖z‖ ^ 2 * gw m z) / ρ ^ 2) := by
        rw [M2]; field_simp
    _ ≤ _ := by gcongr

/-- **The reproducing property** of the cut off kernel. -/
lemma reproducing {a : ℂ} {R' ρ : ℝ} (hρ : 0 < ρ) (hR' : ‖a‖ + 2 * ρ < R')
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 R')) :
    Integrable (fun z => (gw m z : ℂ) * (conj (cpk m ρ a z) * f z)) ∧
    ∫ z in Metric.ball (0 : ℂ) R', gw m z * (conj (cpk m ρ a z) * f z).re = mass m ρ * (f a).re := by
  have hr : 2 * ρ < R' - ‖a‖ := by linarith
  have hsub : Metric.ball a (R' - ‖a‖) ⊆ Metric.ball 0 R' := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    have := norm_add_le (z - a) a
    rw [sub_add_cancel] at this
    linarith
  have hfa := hf.mono hsub
  have hWc : Continuous fun z => (gw m z : ℂ) * conj (cpk m ρ a z) :=
    (continuous_ofReal.comp (gw_continuous m)).mul
      (continuous_conj.comp (cpk_smooth m ρ a).continuous)
  have hW0 : ∀ z, 2 * ρ ≤ ‖z - a‖ → (gw m z : ℂ) * conj (cpk m ρ a z) = 0 := fun z hz => by
    simp [cpk_zero hρ hz]
  have hc := continuous_mul_of_support hWc hr hW0 hfa.continuousOn
  have hint : Integrable (fun z => (gw m z : ℂ) * (conj (cpk m ρ a z) * f z)) := by
    simp only [← mul_assoc]
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall a (2 * ρ)) fun z hz => ?_)
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz
    simp only [hW0 z hz.le, zero_mul]
  refine ⟨hint, ?_⟩
  have h1 : ∫ z, (gw m z : ℂ) * (conj (cpk m ρ a z) * f z) = (mass m ρ : ℂ) * f a := by
    have h2 := integral_radial_mul (W := fun z => rcut ρ z * gw m z)
      ((rcut_smooth ρ).continuous.mul (gw_continuous m))
      (fun z z' h => by simp only [rcut_rad ρ z z' h, gw, h]) hr
      (fun z hz => by simp [rcut_zero hρ hz])
      (F := fun z => exp (-(m * ((z - a) * conj a))) * f z) (a := a)
      ((by fun_prop : Differentiable ℂ fun z => exp (-(m * ((z - a) * conj a)))).differentiableOn.mul
        hfa)
    rw [integral_complex_ofReal] at h2
    simp only [sub_self, zero_mul, mul_zero, neg_zero, exp_zero, one_mul] at h2
    rw [mass]
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)) h2
    simp only [cpk, map_mul, conj_ofReal]
    have h3 := gw_mul_conj_pk m a z
    push_cast
    linear_combination ((rcut ρ (z - a) : ℂ) * f z) * h3
  have h4 : ∫ z in Metric.ball (0 : ℂ) R', gw m z * (conj (cpk m ρ a z) * f z).re =
      ∫ z, gw m z * (conj (cpk m ρ a z) * f z).re := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    rw [cpk_zero hρ]
    · simp
    · rw [mem_ball_zero_iff, not_lt] at hz
      have := norm_sub_norm_le z a
      linarith
  have h5 := integral_re hint
  simp only [RCLike.re_eq_complex_re] at h5
  rw [h4, ← re_ofReal_mul, ← h1, ← h5]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [re_ofReal_mul]

/-- The norm of the cut off kernel. -/
lemma integral_cpk_le (hm : 0 < m) (ρ : ℝ) (a : ℂ) (S : Set ℂ) :
    m / Real.pi * ∫ z in S, gw m z * ‖cpk m ρ a z‖ ^ 2 ≤ Real.exp (m * ‖a‖ ^ 2) := by
  have hpi := Real.pi_pos
  have hi : Integrable (fun z => Real.exp (m * ‖a‖ ^ 2) * gw m (z - a)) :=
    ((integrable_gw hm).comp_sub_right a).const_mul _
  have h1 : ∫ z in S, gw m z * ‖cpk m ρ a z‖ ^ 2 ≤ Real.exp (m * ‖a‖ ^ 2) * (Real.pi / m) := by
    calc ∫ z in S, gw m z * ‖cpk m ρ a z‖ ^ 2
        ≤ ∫ z in S, Real.exp (m * ‖a‖ ^ 2) * gw m (z - a) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => ?_) hi.integrableOn
            (Filter.Eventually.of_forall fun z => ?_)
          · exact mul_nonneg (gw_pos m z).le (sq_nonneg _)
          · simp only
            rw [← gw_mul_pk]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (norm_cpk_le _ _ _ _) 2) (gw_pos m z).le
      _ ≤ ∫ z, Real.exp (m * ‖a‖ ^ 2) * gw m (z - a) :=
          setIntegral_le_integral hi (Filter.Eventually.of_forall fun z =>
            mul_nonneg (Real.exp_pos _).le (gw_pos m _).le)
      _ = _ := by rw [integral_const_mul, integral_sub_right_eq_self (gw m) a, integral_gw hm]
  calc m / Real.pi * ∫ z in S, gw m z * ‖cpk m ρ a z‖ ^ 2
      ≤ m / Real.pi * (Real.exp (m * ‖a‖ ^ 2) * (Real.pi / m)) := by gcongr
    _ = _ := by field_simp

/-- The gradient of the cut off kernel. -/
lemma dbarC_cpk (m ρ : ℝ) (a z : ℂ) :
    dbarC (cpk m ρ a) z = dbarC (fun ζ => (rcut ρ ζ : ℂ)) (z - a) * pk m a z := by
  have h1 : Differentiable ℝ (fun ζ => (rcut ρ ζ : ℂ)) :=
    (ofRealCLM.contDiff.comp (rcut_smooth ρ)).differentiable (by simp)
  have h2 : DifferentiableAt ℂ (fun ζ : ℂ => ζ - a) z := by fun_prop
  have h3 : DifferentiableAt ℝ (fun ζ => (rcut ρ (ζ - a) : ℂ)) z :=
    DifferentiableAt.comp (g := fun ζ => (rcut ρ ζ : ℂ)) (f := fun ζ : ℂ => ζ - a) z (h1 _)
      (h2.restrictScalars ℝ)
  have h4 : dbarC (cpk m ρ a) z = _ :=
    dbarC_mul (F := fun ζ => (rcut ρ (ζ - a) : ℂ)) (G := pk m a) h3
      ((pk_hol m a z).restrictScalars ℝ)
  rw [h4, dbarC_of_hol (pk_hol m a z),
    dbarC_comp_hol (F := fun ζ => (rcut ρ ζ : ℂ)) (φ := fun ζ => ζ - a) (h1 _) h2]
  simp

lemma integral_dbarC_cpk_le (hm : 0 < m) {T ρ : ℝ} (hT : ∀ s, |deriv Real.smoothTransition s| ≤ T)
    (hρ : 1 ≤ ρ) (a : ℂ) {S : Set ℂ} (hS : MeasurableSet S) {p : ℂ → ℝ} (hp0 : ∀ z ∈ S, 0 ≤ p z)
    (hp : ∀ z ∈ S, p z ≤ 2 * gw m z) :
    m / Real.pi * ∫ z in S, ‖dbarC (cpk m ρ a) z‖ ^ 2 * p z ≤
      2 * Real.exp (m * ‖a‖ ^ 2) * T ^ 2 * (M2 m / ρ ^ 2) := by
  have hpi := Real.pi_pos
  have hρ0 : 0 < ρ := by linarith
  set K := 2 * Real.exp (m * ‖a‖ ^ 2) * T ^ 2 / ρ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hi : Integrable (fun z => K * (‖z - a‖ ^ 2 * gw m (z - a))) :=
    ((integrable_sq_gw hm).comp_sub_right a).const_mul _
  have h1 : ∫ z in S, ‖dbarC (cpk m ρ a) z‖ ^ 2 * p z ≤ K * ∫ z, ‖z‖ ^ 2 * gw m z := by
    calc ∫ z in S, ‖dbarC (cpk m ρ a) z‖ ^ 2 * p z
        ≤ ∫ z in S, K * (‖z - a‖ ^ 2 * gw m (z - a)) := by
          refine integral_mono_of_nonneg ?_ hi.integrableOn ?_
          · filter_upwards [ae_restrict_mem hS] with z hz
            exact mul_nonneg (sq_nonneg _) (hp0 z hz)
          · filter_upwards [ae_restrict_mem hS] with z hz
            rw [dbarC_cpk, norm_mul, mul_pow]
            have h2 := dbarC_rcut hT hρ (z - a)
            calc _ ≤ T ^ 2 * (‖z - a‖ ^ 2 / ρ ^ 2) * ‖pk m a z‖ ^ 2 * (2 * gw m z) := by
                  have h5 := hp0 z hz
                  have h6 := hp z hz
                  gcongr
              _ = 2 * T ^ 2 / ρ ^ 2 * ‖z - a‖ ^ 2 * (gw m z * ‖pk m a z‖ ^ 2) := by ring
              _ = _ := by rw [gw_mul_pk, hK]; ring
      _ ≤ ∫ z, K * (‖z - a‖ ^ 2 * gw m (z - a)) :=
          setIntegral_le_integral hi (Filter.Eventually.of_forall fun z =>
            mul_nonneg hK0 (mul_nonneg (sq_nonneg _) (gw_pos m _).le))
      _ = _ := by
          rw [integral_const_mul, integral_sub_right_eq_self (fun z => ‖z‖ ^ 2 * gw m z) a]
  calc _ ≤ m / Real.pi * (K * ∫ z, ‖z‖ ^ 2 * gw m z) := by gcongr
    _ = _ := by rw [M2, hK]; ring

/-- The value of a holomorphic function is bounded by its weighted norm. -/
lemma point_bound (hm : 0 < m) (R : ℝ) : ∃ C, 0 < C ∧ ∀ (R' : ℝ) (q : ℂ → ℝ) (F : ℂ → ℂ) (ζ : ℂ),
    R + 1 ≤ R' → ‖ζ‖ < R → (∀ z, ‖z‖ < R' → gw m z ≤ 2 * q z) →
    DifferentiableOn ℂ F (Metric.ball ζ 1) →
    IntegrableOn (fun z => q z * ‖F z‖ ^ 2) (Metric.ball 0 R') →
    ‖F ζ‖ ^ 2 ≤ C * (m / Real.pi * ∫ z in Metric.ball (0 : ℂ) R', q z * ‖F z‖ ^ 2) := by
  have hpi := Real.pi_pos
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  have hWc := (rcut_smooth (1 / 4)).continuous
  have hW0 (z : ℂ) (hz : 1 / 2 ≤ ‖z‖) : rcut (1 / 4) z = 0 := rcut_zero h4 (by linarith)
  set W₀ := ∫ z, rcut (1 / 4) z with hW₀
  have hWpos : 0 < W₀ := by
    refine hWc.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.intro (isCompact_closedBall 0 (1 / 2)) fun z hz => ?_)
      (fun z => rcut_nonneg _ z) (x := 0) ?_
    · rw [mem_closedBall_zero_iff, not_le] at hz
      exact hW0 z hz.le
    · rw [rcut_one h4 (by rw [norm_zero]; exact h4.le)]; exact one_ne_zero
  set K := 2 * Real.exp (m * (R + 1) ^ 2) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K * (Real.pi / m) / W₀, by positivity, ?_⟩
  intro R' q F ζ hR' hζ hq hF hint
  have h1 := integral_radial_mul hWc (rcut_rad _) (show (1 / 2 : ℝ) < 1 by norm_num) hW0
    (F := fun z => F z ^ 2) (hF.pow 2)
  rw [integral_complex_ofReal, ← hW₀] at h1
  have h2 : W₀ * ‖F ζ‖ ^ 2 ≤ ∫ z in Metric.ball (0 : ℂ) R', K * (q z * ‖F z‖ ^ 2) := by
    have h3 := congrArg norm h1
    rw [norm_mul, norm_real, Real.norm_of_nonneg hWpos.le, norm_pow] at h3
    rw [← h3, ← integral_indicator Metric.isOpen_ball.measurableSet]
    refine norm_integral_le_of_norm_le
      ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 (hint.const_mul K))
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (rcut_nonneg _ _), norm_pow]
    by_cases hz : ‖z - ζ‖ < 1
    · have hzR : ‖z‖ < R + 1 := by
        have := norm_add_le (z - ζ) ζ
        rw [sub_add_cancel] at this
        linarith
      rw [indicator_of_mem (mem_ball_zero_iff.2 (hzR.trans_le hR'))]
      have h5 := hq z (hzR.trans_le hR')
      have h6 : 1 ≤ Real.exp (m * (R + 1) ^ 2) * gw m z := by
        rw [gw, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have : ‖z‖ ^ 2 ≤ (R + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzR.le 2
        have := mul_le_mul_of_nonneg_left this hm.le
        linarith
      calc rcut (1 / 4) (z - ζ) * ‖F z‖ ^ 2 ≤ 1 * ‖F z‖ ^ 2 := by
            gcongr; exact rcut_le_one _ _
        _ ≤ Real.exp (m * (R + 1) ^ 2) * gw m z * ‖F z‖ ^ 2 := by gcongr
        _ ≤ Real.exp (m * (R + 1) ^ 2) * (2 * q z) * ‖F z‖ ^ 2 := by gcongr
        _ = _ := by rw [hK]; ring
    · rw [hW0 _ (by linarith [not_lt.1 hz]), zero_mul]
      by_cases hz' : z ∈ Metric.ball (0 : ℂ) R'
      · rw [indicator_of_mem hz']
        have h5 := hq z (mem_ball_zero_iff.1 hz')
        have h6 := gw_pos m z
        have : 0 ≤ q z := by linarith
        positivity
      · rw [indicator_of_notMem hz']
  rw [integral_const_mul] at h2
  calc ‖F ζ‖ ^ 2 = W₀ * ‖F ζ‖ ^ 2 / W₀ := by field_simp
    _ ≤ K * (∫ z in Metric.ball (0 : ℂ) R', q z * ‖F z‖ ^ 2) / W₀ := by gcongr
    _ = _ := by field_simp

/-- **The basic estimate.** If the norm `T` of `f` is given by the product with the cut off kernel
minus the value at the centre, then it is small, because the reproducing property holds up to small
errors. -/
lemma small_of_identity (hm : 0 < m) {a : ℂ} {R' ρ δ C T : ℝ} {q : ℂ → ℝ} {f : ℂ → ℂ}
    (hρ : 0 < ρ) (hR' : ‖a‖ + 2 * ρ < R') (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 16)
    (hqc : ContinuousOn q (Metric.ball 0 R'))
    (hq : ∀ z, ‖z‖ < R' → |q z - gw m z| ≤ 4 * δ * gw m z)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R'))
    (hint : IntegrableOn (fun z => q z * ‖f z‖ ^ 2) (Metric.ball 0 R'))
    (hS : m / Real.pi * ∫ z in Metric.ball (0 : ℂ) R', q z * ‖f z‖ ^ 2 ≤ T)
    (hT : T = m / Real.pi * (∫ z in Metric.ball (0 : ℂ) R', q z * (conj (cpk m ρ a z) * f z).re) -
      (f a).re)
    (hC : ‖f a‖ ^ 2 ≤ C * T) (hM : M2 m / ρ ^ 2 * C ≤ 1 / 2) :
    T ≤ 4 * δ * Real.exp (m * ‖a‖ ^ 2) + M2 m / ρ ^ 2 := by
  have hpi := Real.pi_pos
  set B := Metric.ball (0 : ℂ) R' with hB
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  set Q := Real.exp (m * ‖a‖ ^ 2) with hQ
  set η := M2 m / ρ ^ 2 with hη
  have hη0 : 0 ≤ η := div_nonneg (M2_nonneg hm) (sq_nonneg _)
  have hq2 (z : ℂ) (hz : z ∈ B) : gw m z ≤ 2 * q z := by
    have h1 := (abs_le.1 (hq z (mem_ball_zero_iff.1 hz))).1
    have h2 := gw_pos m z
    nlinarith
  have hq0 (z : ℂ) (hz : z ∈ B) : 0 ≤ q z := by
    have := hq2 z hz; have := gw_pos m z; linarith
  obtain ⟨hr1, hr2⟩ := reproducing (m := m) hρ hR' hf
  have hT0 : 0 ≤ T := by
    refine le_trans (mul_nonneg (by positivity) (setIntegral_nonneg hBm fun z hz => ?_)) hS
    exact mul_nonneg (hq0 z hz) (sq_nonneg _)
  set gg : ℂ → ℝ := fun z => (conj (cpk m ρ a z) * f z).re with hgg
  have hgc : ContinuousOn gg B := by
    refine continuous_re.comp_continuousOn (ContinuousOn.mul ?_ hf.continuousOn)
    exact (continuous_conj.comp (cpk_smooth m ρ a).continuous).continuousOn
  have hiG : IntegrableOn (fun z => gw m z * ‖cpk m ρ a z‖ ^ 2) B := by
    refine (Integrable.mono' (((integrable_gw hm).comp_sub_right a).const_mul Q)
      ((gw_continuous m).mul ((cpk_smooth m ρ a).continuous.norm.pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)).integrableOn
    change ‖gw m z * ‖cpk m ρ a z‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (gw_pos m z).le (sq_nonneg _)), hQ, ← gw_mul_pk]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_cpk_le _ _ _ _) 2) (gw_pos m z).le
  have hgabs (z : ℂ) : |gg z| ≤ (‖cpk m ρ a z‖ ^ 2 + ‖f z‖ ^ 2) / 2 := by
    have h1 := abs_re_le_norm (conj (cpk m ρ a z) * f z)
    rw [norm_mul, norm_conj] at h1
    nlinarith [sq_nonneg (‖cpk m ρ a z‖ - ‖f z‖)]
  have hdom (z : ℂ) (hz : z ∈ B) : gw m z * |gg z| ≤
      (gw m z * ‖cpk m ρ a z‖ ^ 2 + 2 * (q z * ‖f z‖ ^ 2)) / 2 := by
    have h1 := gw_pos m z
    calc gw m z * |gg z| ≤ gw m z * ((‖cpk m ρ a z‖ ^ 2 + ‖f z‖ ^ 2) / 2) := by
          gcongr; exact hgabs z
      _ = (gw m z * ‖cpk m ρ a z‖ ^ 2 + gw m z * ‖f z‖ ^ 2) / 2 := by ring
      _ ≤ (gw m z * ‖cpk m ρ a z‖ ^ 2 + 2 * q z * ‖f z‖ ^ 2) / 2 := by
          gcongr; exact hq2 z hz
      _ = _ := by ring
  have hiD : IntegrableOn (fun z => (gw m z * ‖cpk m ρ a z‖ ^ 2 + 2 * (q z * ‖f z‖ ^ 2)) / 2) B :=
    (hiG.add (hint.const_mul 2)).div_const 2
  have hi1 : IntegrableOn (fun z => (q z - gw m z) * gg z) B := by
    refine Integrable.mono' hiD
      (((hqc.sub (gw_continuous m).continuousOn).mul hgc).aestronglyMeasurable hBm) ?_
    filter_upwards [ae_restrict_mem hBm] with z hz
    refine le_trans ?_ (hdom z hz)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 := hq z (mem_ball_zero_iff.1 hz)
    have h2 := gw_pos m z
    nlinarith
  have hi0 : IntegrableOn (fun z => gw m z * gg z) B := by
    have h1 := hr1.re.integrableOn (s := B)
    simp only [RCLike.re_eq_complex_re, re_ofReal_mul] at h1
    exact h1
  have hsum : ∫ z in B, q z * gg z =
      (∫ z in B, (q z - gw m z) * gg z) + mass m ρ * (f a).re := by
    rw [← hr2, ← integral_add hi1 hi0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hgg]; ring
  have herr : m / Real.pi * (∫ z in B, (q z - gw m z) * gg z) ≤ 2 * δ * (Q + 2 * T) := by
    have h1 : ∫ z in B, (q z - gw m z) * gg z ≤ ∫ z in B, 4 * δ *
        ((gw m z * ‖cpk m ρ a z‖ ^ 2 + 2 * (q z * ‖f z‖ ^ 2)) / 2) := by
      refine setIntegral_mono_on hi1 (hiD.const_mul _) hBm fun z hz => ?_
      calc (q z - gw m z) * gg z ≤ |q z - gw m z| * |gg z| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ 4 * δ * gw m z * |gg z| := by
            gcongr; exact hq z (mem_ball_zero_iff.1 hz)
        _ = 4 * δ * (gw m z * |gg z|) := by ring
        _ ≤ _ := by gcongr; exact hdom z hz
    rw [integral_const_mul, integral_div, integral_add hiG (hint.const_mul 2),
      integral_const_mul] at h1
    have h2 := integral_cpk_le hm ρ a B
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ m / Real.pi by positivity)
    refine h3.trans ?_
    calc _ = 2 * δ * (m / Real.pi * (∫ z in B, gw m z * ‖cpk m ρ a z‖ ^ 2) +
          2 * (m / Real.pi * ∫ z in B, q z * ‖f z‖ ^ 2)) := by ring
      _ ≤ _ := by gcongr
  have hmass1 := mass_le hm ρ
  have hmass2 := le_mass hm hρ
  have hfa : (m / Real.pi * mass m ρ - 1) * (f a).re ≤ η * ((1 + C * T) / 2) := by
    have h1 : |(f a).re| ≤ (1 + C * T) / 2 := by
      have h2 := abs_re_le_norm (f a)
      nlinarith [sq_nonneg (‖f a‖ - 1)]
    calc _ ≤ |m / Real.pi * mass m ρ - 1| * |(f a).re| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ _ := by
          refine mul_le_mul ?_ h1 (abs_nonneg _) hη0
          rw [abs_le]; constructor <;> linarith
  have hfin : T ≤ 2 * δ * (Q + 2 * T) + η * ((1 + C * T) / 2) := by
    calc T = m / Real.pi * (∫ z in B, (q z - gw m z) * gg z) +
          (m / Real.pi * mass m ρ - 1) * (f a).re := by
          have h1 : T = m / Real.pi * (∫ z in B, q z * gg z) - (f a).re := hT
          rw [h1, hsum]; ring
      _ ≤ _ := add_le_add herr hfa
  have h5 : η * (C * T) ≤ 1 / 2 * T := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hM hT0
  have h6 : 4 * δ * T ≤ 1 / 4 * T := by
    refine mul_le_mul_of_nonneg_right ?_ hT0; linarith
  nlinarith

end Planar

namespace HolLine

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}

/-- The components of a holomorphic section are holomorphic in every holomorphic chart. -/
lemma IsHol.analyticAt {s : E.ι → X → ℂ} (hs : E.IsHol s) {c : OpenPartialHomeomorph X ℂ}
    (hc : HolChart c) {i : E.ι} {z : ℂ} (hz : z ∈ c.target) (hi : c.symm z ∈ (E.chart i).source) :
    AnalyticAt ℂ (fun ζ => s i (c.symm ζ)) z := by
  have key : ∀ z ∈ c.target, c.symm z ∈ (E.chart i).source →
      DifferentiableAt ℂ (fun ζ => s i (c.symm ζ)) z := by
    intro z hz hi
    have hyc := c.map_target hz
    have han := trans_analyticAt hc (E.chart_hol i) hyc hi
    have hev := ev_trans (c' := E.chart i) hyc hi
    rw [c.right_inv hz] at han hev
    have h7 : DifferentiableAt ℝ (fun ξ => s i ((E.chart i).symm ξ)) (E.chart i (c.symm z)) :=
      hs.1.differentiableAt i hi
    have h8 : (fun ζ => s i (c.symm ζ)) =ᶠ[𝓝 z]
        fun ζ => (fun ξ => s i ((E.chart i).symm ξ)) (E.chart i (c.symm ζ)) := by
      filter_upwards [hev] with ξ hξ
      simp only [hξ.2]
    have h9 : DifferentiableAt ℝ
        (fun ζ => (fun ξ => s i ((E.chart i).symm ξ)) (E.chart i (c.symm ζ))) z :=
      DifferentiableAt.comp (g := fun ξ => s i ((E.chart i).symm ξ))
        (f := fun ζ => E.chart i (c.symm ζ)) z h7 (han.differentiableAt.restrictScalars ℝ)
    refine hol_of_dbarC (h9.congr_of_eventuallyEq h8) ?_
    have h10 : E.dbar s i (c.symm z) = 0 := by rw [hs.2]; rfl
    rw [dbar_of_mem s hi] at h10
    rw [dbarC_congr h8, dbarC_comp_hol h7 han.differentiableAt, h10, mul_zero]
  have hO : IsOpen (c.symm.trans (E.chart i)).source := (c.symm.trans (E.chart i)).open_source
  refine DifferentiableOn.analyticAt (s := (c.symm.trans (E.chart i)).source) (fun ζ hζ => ?_)
    (hO.mem_nhds (by simp [hz, hi]))
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, mem_inter_iff,
    mem_preimage] at hζ
  exact (key ζ hζ.1 hζ.2).differentiableWithinAt

/-- `k` is a holomorphic section that represents the functional `ℓ` for the product
`∫ ⟪s, t⟫ dν`. -/
def IsRepr [MeasurableSpace X] (w : E.HermWeight) (ν : Measure X) (ℓ : (E.ι → X → ℂ) → ℂ)
    (k : E.ι → X → ℂ) : Prop :=
  E.IsHol k ∧ ∀ t, E.IsHol t → ∫ x, w.ip k t x ∂ν = ℓ t

/-- Physical coordinates of radius `R` around `o`, with a holomorphic frame whose squared length is
`exp (-φ)`, where `φ` is within `δ` of `m |ζ|²`. -/
structure PhysFrame (w : E.HermWeight) (h : SurfMetric X) (L m R δ : ℝ) (o : X) where
  c : OpenPartialHomeomorph X ℂ
  c_hol : HolChart c
  mem : o ∈ c.source
  lam : ℝ
  lam_pos : 0 < lam
  lam_sq : lam ^ 2 = L ^ 2 * h.dens c (c o) / 2
  sub : Metric.closedBall (c o) (R / lam) ⊆ c.target
  φ : ℂ → ℝ
  frame : LocalFrame w c (Metric.ball (c o) (R / lam)) φ
  near : ∀ ζ : ℂ, ‖ζ‖ < R → |φ (c o + ζ / lam) - m * ‖ζ‖ ^ 2| ≤ δ
  dens_near : ∀ ζ : ℂ, ‖ζ‖ < R → |h.dens c (c o + ζ / lam) / h.dens c (c o) - 1| ≤ δ

namespace PhysFrame

variable {w : E.HermWeight} {h : SurfMetric X} {L m R δ : ℝ} {o : X}

/-- The point with the physical coordinate `ζ`. -/
def pt (P : PhysFrame w h L m R δ o) (ζ : ℂ) : X := P.c.symm (P.c o + ζ / P.lam)

/-- The coefficient of a section in the frame, as a function of the physical coordinate. -/
def coef (P : PhysFrame w h L m R δ o) (s : E.ι → X → ℂ) (ζ : ℂ) : ℂ :=
  s (E.idx (P.pt ζ)) (P.pt ζ) / P.frame.t (E.idx (P.pt ζ)) (P.pt ζ)

lemma ball_mem (P : PhysFrame w h L m R δ o) {ζ : ℂ} (hζ : ‖ζ‖ < R) :
    P.c o + ζ / P.lam ∈ Metric.ball (P.c o) (R / P.lam) := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_div, norm_real,
    Real.norm_of_nonneg P.lam_pos.le]
  exact div_lt_div_of_pos_right hζ P.lam_pos

lemma target_mem (P : PhysFrame w h L m R δ o) {ζ : ℂ} (hζ : ‖ζ‖ < R) :
    P.c o + ζ / P.lam ∈ P.c.target := P.sub (Metric.ball_subset_closedBall (P.ball_mem hζ))

lemma pt_source (P : PhysFrame w h L m R δ o) {ζ : ℂ} (hζ : ‖ζ‖ < R) : P.pt ζ ∈ P.c.source :=
  P.c.map_target (P.target_mem hζ)

lemma chart_pt (P : PhysFrame w h L m R δ o) {ζ : ℂ} (hζ : ‖ζ‖ < R) :
    P.c (P.pt ζ) = P.c o + ζ / P.lam := P.c.right_inv (P.target_mem hζ)

lemma t_ne (P : PhysFrame w h L m R δ o) {ζ : ℂ} (hζ : ‖ζ‖ < R) {i : E.ι}
    (hi : P.pt ζ ∈ (E.chart i).source) : P.frame.t i (P.pt ζ) ≠ 0 := by
  intro h0
  have h1 := P.frame.norm i _ (P.ball_mem hζ) hi
  have h2 : P.frame.t i (P.c.symm (P.c o + ζ / P.lam)) = 0 := h0
  rw [h2] at h1
  have := Real.exp_pos (-P.φ (P.c o + ζ / P.lam))
  simp at h1
  linarith

/-- The coefficient does not depend on the trivialization. -/
theorem coef_eq (P : PhysFrame w h L m R δ o) {s : E.ι → X → ℂ} (hs : E.IsSection s) {ζ : ℂ}
    (hζ : ‖ζ‖ < R) {i : E.ι} (hi : P.pt ζ ∈ (E.chart i).source) :
    P.coef s ζ = s i (P.pt ζ) / P.frame.t i (P.pt ζ) := by
  have hj := E.idx_mem (P.pt ζ)
  have h1 := P.frame.change i (E.idx (P.pt ζ)) _ (P.ball_mem hζ) hi hj
  change P.frame.t i (P.pt ζ) = E.g i _ (P.pt ζ) * P.frame.t _ (P.pt ζ) at h1
  rw [coef, hs.change i _ _ ⟨hi, hj⟩, h1, mul_div_mul_left _ _ (E.g_ne i _ _ ⟨hi, hj⟩)]

lemma continuousAt_pt (P : PhysFrame w h L m R δ o) {ζ : ℂ} (hζ : ‖ζ‖ < R) :
    ContinuousAt P.pt ζ := by
  have h1 : ContinuousAt P.c.symm (P.c o + ζ / P.lam) := P.c.continuousAt_symm (P.target_mem hζ)
  exact ContinuousAt.comp (g := P.c.symm) (f := fun ζ : ℂ => P.c o + ζ / P.lam) h1 (by fun_prop)

/-- The coefficient of a holomorphic section is holomorphic. -/
theorem coef_hol (P : PhysFrame w h L m R δ o) {s : E.ι → X → ℂ} (hs : E.IsHol s) :
    DifferentiableOn ℂ (P.coef s) (Metric.ball 0 R) := by
  intro ζ₀ hζ₀
  rw [mem_ball_zero_iff] at hζ₀
  have hi := E.idx_mem (P.pt ζ₀)
  set i := E.idx (P.pt ζ₀) with hidx
  have h1 : DifferentiableAt ℂ (fun ζ => s i (P.pt ζ)) ζ₀ := by
    have h2 := (hs.analyticAt P.c_hol (P.target_mem hζ₀) hi).differentiableAt
    exact DifferentiableAt.comp (g := fun z => s i (P.c.symm z))
      (f := fun ζ : ℂ => P.c o + ζ / P.lam) ζ₀ h2 (by fun_prop)
  have h3 : DifferentiableAt ℂ (fun ζ => P.frame.t i (P.pt ζ)) ζ₀ := by
    have h2 := (P.frame.hol i _ (P.ball_mem hζ₀) hi).differentiableAt
    exact DifferentiableAt.comp (g := fun z => P.frame.t i (P.c.symm z))
      (f := fun ζ : ℂ => P.c o + ζ / P.lam) ζ₀ h2 (by fun_prop)
  refine DifferentiableAt.differentiableWithinAt ?_
  refine (h1.fun_div h3 (P.t_ne hζ₀ hi)).congr_of_eventuallyEq ?_
  filter_upwards [(P.continuousAt_pt hζ₀).preimage_mem_nhds ((E.chart i).open_source.mem_nhds hi),
    Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hζ₀)] with ζ h4 h5
  exact P.coef_eq hs.1 (mem_ball_zero_iff.1 h5) h4

/-- The product of two sections in terms of their coefficients. -/
lemma ip_eq (P : PhysFrame w h L m R δ o) (s t : E.ι → X → ℂ) {ζ : ℂ} (hζ : ‖ζ‖ < R) :
    w.ip s t (P.pt ζ) =
      (Real.exp (-P.φ (P.c o + ζ / P.lam)) : ℂ) * (conj (P.coef s ζ) * P.coef t ζ) := by
  have hi := E.idx_mem (P.pt ζ)
  have h1 := P.frame.norm _ _ (P.ball_mem hζ) hi
  have h2 := P.t_ne hζ hi
  change w.w _ (P.pt ζ) * ‖P.frame.t _ (P.pt ζ)‖ ^ 2 = _ at h1
  rw [← h1, HermWeight.ip, coef, coef]
  push_cast
  rw [← conj_mul', map_div₀]
  have h3 : conj (P.frame.t (E.idx (P.pt ζ)) (P.pt ζ)) ≠ 0 := (map_ne_zero _).2 h2
  field_simp

lemma nsq_eq' (P : PhysFrame w h L m R δ o) (s : E.ι → X → ℂ) {ζ : ℂ} (hζ : ‖ζ‖ < R) :
    w.nsq s (P.pt ζ) = ‖P.coef s ζ‖ ^ 2 * Real.exp (-P.φ (P.c o + ζ / P.lam)) := by
  have h1 := P.ip_eq s s hζ
  rw [w.ip_self, conj_mul'] at h1
  have h2 : ((w.nsq s (P.pt ζ) : ℝ) : ℂ) =
      ((‖P.coef s ζ‖ ^ 2 * Real.exp (-P.φ (P.c o + ζ / P.lam)) : ℝ) : ℂ) := by
    rw [h1]; push_cast; ring
  exact ofReal_injective h2

/-- The squared length of a section in terms of its coefficient. -/
theorem nsq_eq (P : PhysFrame w h L m R δ o) {s : E.ι → X → ℂ} (hs : E.IsSection s) {ζ : ℂ}
    (hζ : ‖ζ‖ < R) :
    w.nsq s (P.pt ζ) = ‖P.coef s ζ‖ ^ 2 * Real.exp (-P.φ (P.c o + ζ / P.lam)) := by
  rw [P.coef_eq hs hζ (E.idx_mem _)]
  exact P.nsq_eq' s hζ

/-! ### Sections with a prescribed coefficient -/

/-- The disc of the physical coordinates. -/
def disc (P : PhysFrame w h L m R δ o) : Set X :=
  P.c.source ∩ P.c ⁻¹' Metric.ball (P.c o) (R / P.lam)

/-- The physical coordinate. -/
def phys (P : PhysFrame w h L m R δ o) (x : X) : ℂ := P.lam * (P.c x - P.c o)

lemma isOpen_disc (P : PhysFrame w h L m R δ o) : IsOpen P.disc :=
  P.c.isOpen_inter_preimage Metric.isOpen_ball

lemma lam_ne_zero (P : PhysFrame w h L m R δ o) : (P.lam : ℂ) ≠ 0 := by
  exact_mod_cast P.lam_pos.ne'

lemma pt_disc (P : PhysFrame w h L m R δ o) {ζ : ℂ} (hζ : ‖ζ‖ < R) : P.pt ζ ∈ P.disc :=
  ⟨P.pt_source hζ, by rw [mem_preimage, P.chart_pt hζ]; exact P.ball_mem hζ⟩

lemma phys_pt (P : PhysFrame w h L m R δ o) {ζ : ℂ} (hζ : ‖ζ‖ < R) : P.phys (P.pt ζ) = ζ := by
  have := P.lam_ne_zero
  rw [phys, P.chart_pt hζ]; field_simp; ring

lemma norm_phys (P : PhysFrame w h L m R δ o) {x : X} (hx : x ∈ P.disc) : ‖P.phys x‖ < R := by
  have h1 := Metric.mem_ball.1 hx.2
  rw [dist_eq_norm, lt_div_iff₀ P.lam_pos] at h1
  rw [phys, norm_mul, norm_real, Real.norm_of_nonneg P.lam_pos.le]
  linarith

lemma pt_phys (P : PhysFrame w h L m R δ o) {x : X} (hx : x ∈ P.disc) : P.pt (P.phys x) = x := by
  have h0 := P.lam_ne_zero
  have h1 : P.c o + P.phys x / P.lam = P.c x := by rw [phys]; field_simp; ring
  rw [pt, h1, P.c.left_inv hx.1]

open Classical in
/-- The section with the coefficient `G`, extended by zero. -/
def ofCoef (P : PhysFrame w h L m R δ o) (G : ℂ → ℂ) (i : E.ι) (x : X) : ℂ :=
  if x ∈ (E.chart i).source ∧ x ∈ P.disc then G (P.phys x) * P.frame.t i x else 0

lemma coef_ofCoef (P : PhysFrame w h L m R δ o) (G : ℂ → ℂ) {ζ : ℂ} (hζ : ‖ζ‖ < R) :
    P.coef (P.ofCoef G) ζ = G ζ := by
  have hi := E.idx_mem (P.pt ζ)
  rw [coef, ofCoef, ite_eq_left ⟨hi, P.pt_disc hζ⟩, P.phys_pt hζ, mul_div_cancel_right₀ _ (P.t_ne hζ hi)]

/-- The section vanishes near every point outside the disc. -/
lemma ofCoef_ev_zero [T2Space X] (P : PhysFrame w h L m R δ o) {G : ℂ → ℂ} {R₁ : ℝ} (hR₁ : R₁ < R)
    (hG0 : ∀ ζ, R₁ ≤ ‖ζ‖ → G ζ = 0) {x : X} (hx : x ∉ P.disc) :
    ∀ᶠ y in 𝓝 x, ∀ i, P.ofCoef G i y = 0 := by
  have hlam := P.lam_pos
  have hsub : Metric.closedBall (P.c o) (R₁ / P.lam) ⊆ Metric.ball (P.c o) (R / P.lam) :=
    Metric.closedBall_subset_ball (div_lt_div_of_pos_right hR₁ hlam)
  have hK : IsCompact (P.c.symm '' Metric.closedBall (P.c o) (R₁ / P.lam)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (P.c.continuousOn_symm.mono ((hsub.trans Metric.ball_subset_closedBall).trans P.sub))
  have hxK : x ∉ P.c.symm '' Metric.closedBall (P.c o) (R₁ / P.lam) := by
    rintro ⟨z, hz, rfl⟩
    have hzt : z ∈ P.c.target := P.sub (Metric.ball_subset_closedBall (hsub hz))
    exact hx ⟨P.c.map_target hzt, by rw [mem_preimage, P.c.right_inv hzt]; exact hsub hz⟩
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy i
  unfold ofCoef
  split_ifs with h1
  · rw [hG0 _ ?_, zero_mul]
    by_contra hlt
    refine hy ⟨P.c y, ?_, P.c.left_inv h1.2.1⟩
    rw [phys, norm_mul, norm_real, Real.norm_of_nonneg hlam.le, not_le] at hlt
    rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hlam]
    linarith
  · rfl

/-- Near a point of the disc the section is the product of the coefficient and the frame, in every
trivialization. -/
lemma ofCoef_ev (P : PhysFrame w h L m R δ o) (G : ℂ → ℂ) {x : X} (hx : x ∈ P.disc) {i : E.ι}
    (hi : x ∈ (E.chart i).source) :
    (fun z => P.ofCoef G i ((E.chart i).symm z)) =ᶠ[𝓝 (E.chart i x)]
      fun z => G (P.lam * (P.c ((E.chart i).symm z) - P.c o)) *
        P.frame.t i ((E.chart i).symm z) := by
  have hz := (E.chart i).map_source hi
  have h1 : ContinuousAt (E.chart i).symm (E.chart i x) := (E.chart i).continuousAt_symm hz
  have h2 : ∀ᶠ z in 𝓝 (E.chart i x), (E.chart i).symm z ∈ P.disc := by
    refine h1.preimage_mem_nhds (P.isOpen_disc.mem_nhds ?_)
    rwa [(E.chart i).left_inv hi]
  filter_upwards [h2, (E.chart i).open_target.mem_nhds hz] with z h3 h4
  rw [ofCoef, ite_eq_left ⟨(E.chart i).map_target h4, h3⟩, phys]

/-- The change of coordinates to the physical coordinate. -/
lemma phys_analyticAt (P : PhysFrame w h L m R δ o) {x : X} (hx : x ∈ P.disc) {i : E.ι}
    (hi : x ∈ (E.chart i).source) :
    AnalyticAt ℂ (fun z => (P.lam : ℂ) * (P.c ((E.chart i).symm z) - P.c o)) (E.chart i x) :=
  analyticAt_const.mul
    ((trans_analyticAt (E.chart_hol i) P.c_hol hi hx.1).sub analyticAt_const)

/-- The frame is holomorphic in the charts of the line. -/
lemma t_analyticAt (P : PhysFrame w h L m R δ o) {x : X} (hx : x ∈ P.disc) {i : E.ι}
    (hi : x ∈ (E.chart i).source) :
    AnalyticAt ℂ (fun z => P.frame.t i ((E.chart i).symm z)) (E.chart i x) := by
  have h1 := trans_analyticAt (E.chart_hol i) P.c_hol hi hx.1
  have h2 : AnalyticAt ℂ (fun ζ => P.frame.t i (P.c.symm ζ))
      (P.c ((E.chart i).symm (E.chart i x))) := by
    rw [(E.chart i).left_inv hi]
    exact P.frame.hol i _ hx.2 (by rw [P.c.left_inv hx.1]; exact hi)
  refine (AnalyticAt.comp (g := fun ζ => P.frame.t i (P.c.symm ζ))
    (f := fun z => P.c ((E.chart i).symm z)) h2 h1).congr ?_
  filter_upwards [ev_trans (c' := P.c) hi hx.1] with z hz
  simp only [Function.comp_apply, hz.2]

lemma ofCoef_isSection [T2Space X] (P : PhysFrame w h L m R δ o) {G : ℂ → ℂ}
    (hG : ContDiff ℝ ∞ G) {R₁ : ℝ} (hR₁ : R₁ < R) (hG0 : ∀ ζ, R₁ ≤ ‖ζ‖ → G ζ = 0) :
    E.IsSection (P.ofCoef G) where
  smooth i z hz := by
    refine ContDiffAt.contDiffWithinAt ?_
    have hi := (E.chart i).map_target hz
    have hzz := (E.chart i).right_inv hz
    by_cases hx : (E.chart i).symm z ∈ P.disc
    · have h1 := P.ofCoef_ev G hx hi
      have h2 := P.phys_analyticAt hx hi
      have h3 := P.t_analyticAt hx hi
      rw [hzz] at h1 h2 h3
      refine ContDiffAt.congr_of_eventuallyEq ?_ h1
      exact (ContDiffAt.comp (g := G) z hG.contDiffAt
        ((h2.contDiffAt (n := ∞)).restrict_scalars ℝ)).mul
        ((h3.contDiffAt (n := ∞)).restrict_scalars ℝ)
    · have h1 := P.ofCoef_ev_zero hR₁ hG0 hx
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [((E.chart i).continuousAt_symm hz).eventually h1] with y hy
      exact hy i
  change i j x hx := by
    unfold ofCoef
    by_cases hd : x ∈ P.disc
    · rw [ite_eq_left ⟨hx.1, hd⟩, ite_eq_left ⟨hx.2, hd⟩]
      have h1 := P.frame.change i j (P.c x) hd.2
      rw [P.c.left_inv hd.1] at h1
      rw [h1 hx.1 hx.2]; ring
    · rw [ite_eq_right fun h => hd h.2, ite_eq_right fun h => hd h.2, mul_zero]
  zero i x hx := ite_eq_right fun h => hx h.1

/-- The density of the area form relative to its value at the centre. -/
def ratio (P : PhysFrame w h L m R δ o) (ζ : ℂ) : ℝ :=
  h.dens P.c (P.c o + ζ / P.lam) / h.dens P.c (P.c o)

lemma dens_centre_pos (P : PhysFrame w h L m R δ o) : 0 < h.dens P.c (P.c o) :=
  h.pos _ P.c_hol _ (P.c.map_source P.mem)

lemma ratio_pos (P : PhysFrame w h L m R δ o) {ζ : ℂ} (hζ : ‖ζ‖ < R) : 0 < P.ratio ζ :=
  div_pos (h.pos _ P.c_hol _ (P.target_mem hζ)) P.dens_centre_pos

/-- The squared length of `∂̄` of a section with a prescribed coefficient. -/
lemma nsqForm_ofCoef (P : PhysFrame w h L m R δ o) (hL : 0 < L ^ 2) {G : ℂ → ℂ}
    (hG : ContDiff ℝ ∞ G) {ζ : ℂ} (hζ : ‖ζ‖ < R) :
    P.ratio ζ * w.nsqForm (h.scale (L ^ 2) hL) (E.dbar (P.ofCoef G)) (P.pt ζ) =
      ‖dbarC G ζ‖ ^ 2 * Real.exp (-P.φ (P.c o + ζ / P.lam)) := by
  have hi := E.idx_mem (P.pt ζ)
  have hx := P.pt_disc hζ
  set x := P.pt ζ with hxdef
  set i := E.idx x with hidx
  have h2 := P.phys_analyticAt hx hi
  have h3 := P.t_analyticAt hx hi
  set ψ : ℂ → ℂ := fun z => (P.lam : ℂ) * (P.c ((E.chart i).symm z) - P.c o) with hψ
  have hψx : ψ (E.chart i x) = ζ := by
    simp only [hψ, (E.chart i).left_inv hi]; exact P.phys_pt hζ
  have hGd : DifferentiableAt ℝ G (ψ (E.chart i x)) := (hG.differentiable (by simp)) _
  have hGc : DifferentiableAt ℝ (fun z => G (ψ z)) (E.chart i x) :=
    hGd.comp _ (h2.differentiableAt.restrictScalars ℝ)
  have hD : deriv ψ (E.chart i x) =
      P.lam * deriv (fun z => P.c ((E.chart i).symm z)) (E.chart i x) := by
    have h4 := (trans_analyticAt (E.chart_hol i) P.c_hol hi hx.1).differentiableAt
    rw [hψ, deriv_const_mul _ (h4.sub_const _), deriv_sub_const]
  have hdb : E.dbar (P.ofCoef G) i x = conj (deriv ψ (E.chart i x)) * dbarC G ζ *
      P.frame.t i x := by
    rw [dbar_of_mem _ hi, dbarC_congr (P.ofCoef_ev G hx hi),
      dbarC_mul (F := fun z => G (ψ z)) (G := fun z => P.frame.t i ((E.chart i).symm z)) hGc
        (h3.differentiableAt.restrictScalars ℝ), dbarC_of_hol h3.differentiableAt,
      dbarC_comp_hol hGd h2.differentiableAt, hψx]
    simp only [(E.chart i).left_inv hi, mul_zero, add_zero]
  have hch := h.change _ _ (E.chart_hol i) P.c_hol x ⟨hi, hx.1⟩
  have hne := norm_ne_zero_iff.2 (deriv_trans_ne h (E.chart_hol i) P.c_hol hi hx.1)
  have hnorm := P.frame.norm i _ (P.ball_mem hζ) hi
  change w.w i x * ‖P.frame.t i x‖ ^ 2 = _ at hnorm
  have hd1 := (h.pos _ P.c_hol _ (P.target_mem hζ)).ne'
  have hd2 := P.dens_centre_pos.ne'
  have hcx : P.c x = P.c o + ζ / P.lam := P.chart_pt hζ
  have hlam := P.lam_sq
  have hL' : L ≠ 0 := fun h0 => by simp [h0] at hL
  simp only [HermWeight.nsqForm, ← hidx, SurfMetric.scale]
  rw [hdb, hD, norm_mul, norm_mul, norm_conj, norm_mul, norm_real, Real.norm_of_nonneg P.lam_pos.le,
    hch, hcx, ← hnorm, ratio]
  set D := ‖deriv (fun z => P.c ((E.chart i).symm z)) (E.chart i x)‖
  set d₁ := h.dens P.c (P.c o + ζ / P.lam)
  set d₂ := h.dens P.c (P.c o)
  have e1 : (P.lam * D * ‖dbarC G ζ‖ * ‖P.frame.t i x‖) ^ 2 =
      L ^ 2 * d₂ / 2 * D ^ 2 * ‖dbarC G ζ‖ ^ 2 * ‖P.frame.t i x‖ ^ 2 := by rw [← hlam]; ring
  rw [e1]
  field_simp

lemma nsqForm_ofCoef_zero [T2Space X] (P : PhysFrame w h L m R δ o) {h' : SurfMetric X} {G : ℂ → ℂ}
    {R₁ : ℝ} (hR₁ : R₁ < R) (hG0 : ∀ ζ, R₁ ≤ ‖ζ‖ → G ζ = 0) {x : X} (hx : x ∉ P.disc) :
    w.nsqForm h' (E.dbar (P.ofCoef G)) x = 0 := by
  have hi := E.idx_mem x
  have h1 := P.ofCoef_ev_zero hR₁ hG0 hx
  have h2 : E.dbar (P.ofCoef G) (E.idx x) x = 0 := by
    rw [dbar_of_mem _ hi]
    have h3 : (fun z => P.ofCoef G (E.idx x) ((E.chart (E.idx x)).symm z)) =ᶠ[𝓝 (E.chart (E.idx x) x)]
        fun _ => 0 := by
      have h4 := (E.chart (E.idx x)).continuousAt_symm ((E.chart (E.idx x)).map_source hi)
      rw [ContinuousAt, (E.chart (E.idx x)).left_inv hi] at h4
      filter_upwards [h4.eventually h1] with y hy using hy _
    rw [dbarC_congr h3, dbarC_const]
  simp [HermWeight.nsqForm, h2]

/-! ### Integrals over the disc -/

/-- Integration over the disc in the physical coordinate. -/
lemma setIntegral_disc [MeasurableSpace X] [BorelSpace X] (P : PhysFrame w h L m R δ o)
    {μ : Measure X} (hμ : h.IsArea μ) (hm : 0 ≤ m) {f : X → ℝ} (hf : Continuous f) :
    ∫ x in P.disc, f x ∂(ENNReal.ofReal (m * L ^ 2 / (2 * Real.pi)) • μ) =
      m / Real.pi * ∫ ζ in Metric.ball (0 : ℂ) R, P.ratio ζ * f (P.pt ζ) := by
  have hpi := Real.pi_pos
  have hlam := P.lam_pos
  have hd2 := P.dens_centre_pos
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    disc, hμ.setIntegral_eq P.c_hol Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans P.sub) hf]
  set F : ℂ → ℝ := fun z => h.dens P.c z * f (P.c.symm z) with hF
  have h1 : ∫ z in Metric.ball (P.c o) (R / P.lam), F z =
      (P.lam ^ 2)⁻¹ * ∫ ζ in Metric.ball (0 : ℂ) R, F (P.c o + ζ / P.lam) := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_indicator Metric.isOpen_ball.measurableSet]
    set H := (Metric.ball (P.c o) (R / P.lam)).indicator F with hH
    have h2 : (Metric.ball (0 : ℂ) R).indicator (fun ζ => F (P.c o + ζ / P.lam)) =
        fun ζ => H (P.c o + (P.lam⁻¹ : ℝ) • ζ) := by
      funext ζ
      have e1 : (P.lam⁻¹ : ℝ) • ζ = ζ / P.lam := by
        rw [real_smul]; push_cast; ring
      rw [e1, hH]
      by_cases hζ : ‖ζ‖ < R
      · rw [indicator_of_mem (mem_ball_zero_iff.2 hζ), indicator_of_mem (P.ball_mem hζ)]
      · rw [indicator_of_notMem (fun h => hζ (mem_ball_zero_iff.1 h)), indicator_of_notMem]
        intro h3
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_div, norm_real,
          Real.norm_of_nonneg hlam.le, div_lt_div_iff_of_pos_right hlam] at h3
        exact hζ h3
    rw [h2, Measure.integral_comp_smul volume (fun ζ => H (P.c o + ζ)) (P.lam⁻¹ : ℝ),
      integral_add_left_eq_self H (P.c o), finrank_real_complex, inv_pow, inv_inv,
      abs_of_pos (by positivity), smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
  have h4 : ∀ ζ, P.ratio ζ * f (P.pt ζ) = (h.dens P.c (P.c o))⁻¹ * F (P.c o + ζ / P.lam) := by
    intro ζ; simp only [ratio, hF, pt]; ring
  simp only [h4]
  rw [h1, integral_const_mul, P.lam_sq, smul_eq_mul]
  generalize (∫ ζ in Metric.ball (0 : ℂ) R, F (P.c o + ζ / P.lam)) = q
  have hL : L ^ 2 ≠ 0 := by
    intro h0
    have := P.lam_sq
    rw [h0] at this
    have h5 : 0 < P.lam ^ 2 := by positivity
    rw [this] at h5; simp at h5
  have h6 : L ≠ 0 := fun h0 => hL (by rw [h0]; ring)
  field_simp

/-- The weight in the physical coordinate: the density of the area times the squared length of the
frame. -/
def wt (P : PhysFrame w h L m R δ o) (ζ : ℂ) : ℝ :=
  P.ratio ζ * Real.exp (-P.φ (P.c o + ζ / P.lam))

lemma coef_sub (P : PhysFrame w h L m R δ o) (s t : E.ι → X → ℂ) (ζ : ℂ) :
    P.coef (s - t) ζ = P.coef s ζ - P.coef t ζ := by
  simp only [coef, Pi.sub_apply, sub_div]

lemma continuousOn_ratio (P : PhysFrame w h L m R δ o) :
    ContinuousOn P.ratio (Metric.closedBall 0 R) := by
  refine ContinuousOn.div_const (((h.smooth _ P.c_hol).continuousOn.mono P.sub).comp
    (by fun_prop) fun ζ hζ => ?_) _
  rw [mem_closedBall_zero_iff] at hζ
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_div, norm_real,
    Real.norm_of_nonneg P.lam_pos.le]
  exact div_le_div_of_nonneg_right hζ P.lam_pos.le

lemma continuousOn_pt (P : PhysFrame w h L m R δ o) :
    ContinuousOn P.pt (Metric.closedBall 0 R) := by
  refine (P.c.continuousOn_symm.mono P.sub).comp (by fun_prop) fun ζ hζ => ?_
  rw [mem_closedBall_zero_iff] at hζ
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_div, norm_real,
    Real.norm_of_nonneg P.lam_pos.le]
  exact div_le_div_of_nonneg_right hζ P.lam_pos.le

lemma integrableOn_disc (P : PhysFrame w h L m R δ o) {f : X → ℝ} (hf : Continuous f) :
    IntegrableOn (fun ζ => P.ratio ζ * f (P.pt ζ)) (Metric.ball 0 R) :=
  ((P.continuousOn_ratio.mul (hf.comp_continuousOn P.continuousOn_pt)).integrableOn_compact
    (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall

lemma continuousOn_wt (P : PhysFrame w h L m R δ o) :
    ContinuousOn P.wt (Metric.ball 0 R) := by
  refine (P.continuousOn_ratio.mono Metric.ball_subset_closedBall).mul fun ζ₀ hζ₀ => ?_
  rw [mem_ball_zero_iff] at hζ₀
  refine ContinuousAt.continuousWithinAt ?_
  have hi := E.idx_mem (P.pt ζ₀)
  set i := E.idx (P.pt ζ₀) with hidx
  have hp := P.continuousAt_pt hζ₀
  have h1 : ContinuousAt (fun ζ => w.w i (P.pt ζ)) ζ₀ :=
    ContinuousAt.comp (g := w.w i) (f := P.pt) ((w.w_continuousOn i).continuousAt
      ((E.chart i).open_source.mem_nhds hi)) hp
  have h2 : ContinuousAt (fun ζ => P.frame.t i (P.pt ζ)) ζ₀ := by
    have h3 := (P.frame.hol i _ (P.ball_mem hζ₀) hi).continuousAt
    exact ContinuousAt.comp (g := fun z => P.frame.t i (P.c.symm z))
      (f := fun ζ : ℂ => P.c o + ζ / P.lam) h3 (by fun_prop)
  refine (h1.mul (h2.norm.pow 2)).congr ?_
  filter_upwards [hp.preimage_mem_nhds ((E.chart i).open_source.mem_nhds hi),
    Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hζ₀)] with ζ h4 h5
  exact P.frame.norm i _ (P.ball_mem (mem_ball_zero_iff.1 h5)) h4

lemma wt_mul_coef (P : PhysFrame w h L m R δ o) (s : E.ι → X → ℂ) {ζ : ℂ} (hζ : ‖ζ‖ < R) :
    P.wt ζ * ‖P.coef s ζ‖ ^ 2 = P.ratio ζ * w.nsq s (P.pt ζ) := by
  rw [P.nsq_eq' s hζ, wt]; ring

/-- The length of the frame is close to the planar weight. -/
lemma exp_near (P : PhysFrame w h L m R δ o) (hδ : δ ≤ 1 / 16) {ζ : ℂ} (hζ : ‖ζ‖ < R) :
    (1 - δ) * Planar.gw m ζ ≤ Real.exp (-P.φ (P.c o + ζ / P.lam)) ∧
      Real.exp (-P.φ (P.c o + ζ / P.lam)) ≤ (1 + 2 * δ) * Planar.gw m ζ := by
  have h1 := P.near ζ hζ
  set x := P.φ (P.c o + ζ / P.lam) - m * ‖ζ‖ ^ 2 with hx
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h1
  have h4 : Real.exp (-P.φ (P.c o + ζ / P.lam)) = Real.exp (-x) * Planar.gw m ζ := by
    rw [Planar.gw, ← Real.exp_add, hx]; congr 1; ring
  rw [h4]
  have hg := Planar.gw_pos m ζ
  have h5 : 1 - δ ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h6 : Real.exp (-x) ≤ 1 + 2 * δ := by
    have h7 : 1 - δ ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h8 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have h9 := Real.exp_pos (-x)
    have h10 := mul_le_mul_of_nonneg_left h7 h9.le
    rw [h8] at h10
    have h11 : 1 ≤ (1 + 2 * δ) * (1 - δ) := by nlinarith
    exact le_of_mul_le_mul_right (h10.trans h11) (by linarith)
  exact ⟨mul_le_mul_of_nonneg_right h5 hg.le, mul_le_mul_of_nonneg_right h6 hg.le⟩

lemma wt_near (P : PhysFrame w h L m R δ o) (hδ : δ ≤ 1 / 16) {ζ : ℂ} (hζ : ‖ζ‖ < R) :
    |P.wt ζ - Planar.gw m ζ| ≤ 4 * δ * Planar.gw m ζ := by
  obtain ⟨h1, h2⟩ := P.exp_near hδ hζ
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (P.near ζ hζ)
  have hg := Planar.gw_pos m ζ
  have h3 : |P.ratio ζ - 1| ≤ δ := P.dens_near ζ hζ
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  set g := Planar.gw m ζ
  set e := Real.exp (-P.φ (P.c o + ζ / P.lam)) with he
  have hw : P.wt ζ = P.ratio ζ * e := rfl
  set r := P.ratio ζ
  have h6 : (1 - δ) * ((1 - δ) * g) ≤ r * e :=
    mul_le_mul (by linarith) h1 (mul_nonneg (by linarith) hg.le) (by linarith)
  have h7 : r * e ≤ (1 + δ) * ((1 + 2 * δ) * g) :=
    mul_le_mul (by linarith) h2 (Real.exp_pos _).le (by linarith)
  have h8 : (1 - 4 * δ) * g ≤ (1 - δ) * ((1 - δ) * g) := by
    rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ hg.le; nlinarith
  have h9 : (1 + δ) * ((1 + 2 * δ) * g) ≤ (1 + 4 * δ) * g := by
    rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ hg.le; nlinarith
  rw [hw, abs_le]
  constructor <;> linarith

section integral

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

/-- The part of the squared norm in the disc. -/
lemma integral_coef_le (P : PhysFrame w h L m R δ o) {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : h.IsArea μ) (hm : 0 ≤ m) {s : E.ι → X → ℂ} (hs : E.IsSection s) :
    IntegrableOn (fun ζ => P.wt ζ * ‖P.coef s ζ‖ ^ 2) (Metric.ball 0 R) ∧
    m / Real.pi * ∫ ζ in Metric.ball (0 : ℂ) R, P.wt ζ * ‖P.coef s ζ‖ ^ 2 ≤
      ∫ x, w.nsq s x ∂(ENNReal.ofReal (m * L ^ 2 / (2 * Real.pi)) • μ) := by
  have hc := w.continuous_nsq hs
  have hcongr : EqOn (fun ζ => P.ratio ζ * w.nsq s (P.pt ζ)) (fun ζ => P.wt ζ * ‖P.coef s ζ‖ ^ 2)
      (Metric.ball 0 R) := fun ζ hζ => (P.wt_mul_coef s (mem_ball_zero_iff.1 hζ)).symm
  refine ⟨(P.integrableOn_disc hc).congr_fun hcongr Metric.isOpen_ball.measurableSet, ?_⟩
  rw [← setIntegral_congr_fun Metric.isOpen_ball.measurableSet hcongr,
    ← P.setIntegral_disc hμ hm hc]
  have : IsFiniteMeasure (ENNReal.ofReal (m * L ^ 2 / (2 * Real.pi)) • μ) :=
    Measure.smul_finite μ ENNReal.ofReal_ne_top
  exact setIntegral_le_integral (integrable_nsq w _ hs)
    (Filter.Eventually.of_forall fun x => w.nsq_nonneg s x)

omit [CompactSpace X] in
/-- The product with a section that is given by its coefficient. -/
lemma integral_ip_ofCoef [T2Space X] (P : PhysFrame w h L m R δ o) {μ : Measure X}
    (hμ : h.IsArea μ) (hm : 0 ≤ m) {G : ℂ → ℂ} (hG : ContDiff ℝ ∞ G) {R₁ : ℝ} (hR₁ : R₁ < R)
    (hG0 : ∀ ζ, R₁ ≤ ‖ζ‖ → G ζ = 0) {t : E.ι → X → ℂ} (ht : E.IsSection t) :
    ∫ x, (w.ip (P.ofCoef G) t x).re ∂(ENNReal.ofReal (m * L ^ 2 / (2 * Real.pi)) • μ) =
      m / Real.pi * ∫ ζ in Metric.ball (0 : ℂ) R, P.wt ζ * (conj (G ζ) * P.coef t ζ).re := by
  have hc : Continuous fun x => (w.ip (P.ofCoef G) t x).re :=
    continuous_re.comp (w.continuous_ip (P.ofCoef_isSection hG hR₁ hG0) ht)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := P.disc) fun x hx => ?_,
    P.setIntegral_disc hμ hm hc]
  · congr 1
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ζ hζ => ?_
    rw [mem_ball_zero_iff] at hζ
    rw [P.ip_eq _ _ hζ, P.coef_ofCoef G hζ, re_ofReal_mul, wt]; ring
  · have h1 : P.ofCoef G (E.idx x) x = 0 := by
      rw [ofCoef, ite_eq_right fun h => hx h.2]
    simp [HermWeight.ip, h1]

omit [CompactSpace X] in
/-- The norm of `∂̄` of a section that is given by its coefficient. -/
lemma integral_nsqForm_ofCoef [T2Space X] (P : PhysFrame w h L m R δ o) {μ : Measure X}
    (hμ : h.IsArea μ) (hm : 0 ≤ m) (hL : 0 < L ^ 2) {G : ℂ → ℂ} (hG : ContDiff ℝ ∞ G) {R₁ : ℝ}
    (hR₁ : R₁ < R) (hG0 : ∀ ζ, R₁ ≤ ‖ζ‖ → G ζ = 0) :
    ∫ x, w.nsqForm (h.scale (L ^ 2) hL) (E.dbar (P.ofCoef G)) x
        ∂(ENNReal.ofReal (m * L ^ 2 / (2 * Real.pi)) • μ) =
      m / Real.pi * ∫ ζ in Metric.ball (0 : ℂ) R,
        ‖dbarC G ζ‖ ^ 2 * Real.exp (-P.φ (P.c o + ζ / P.lam)) := by
  have hc := w.continuous_nsqForm (h.scale (L ^ 2) hL) (P.ofCoef_isSection hG hR₁ hG0).dbar_isForm
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := P.disc) fun x hx =>
    P.nsqForm_ofCoef_zero hR₁ hG0 hx, P.setIntegral_disc hμ hm hc]
  congr 1
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ζ hζ => ?_
  exact P.nsqForm_ofCoef hL hG (mem_ball_zero_iff.1 hζ)

end integral

end PhysFrame

section smallest

variable [T2Space X] [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X]
  [MeasurableSpace X] [BorelSpace X]

/-- The smallest solution of a `∂̄` equation: `∫ |u|² ≤ 16 ∫ |∂̄ u|²`. -/
lemma smallest_solution (F2 : DbarL2Estimate) {h : SurfMetric X} {μ : Measure X}
    (hμ : h.IsArea μ) (w : E.HermWeight) (hcurv : w.TwistedCurvGE h (1 / 2))
    {u : E.ι → X → ℂ} (hu : E.IsSection u)
    (horth : ∀ t, E.IsHol t → ∫ x, w.ip t u x ∂μ = 0) :
    ∫ x, w.nsq u x ∂μ ≤ 16 * ∫ x, w.nsqForm h (E.dbar u) x ∂μ := by
  have h1 := weighted_estimate F2 hμ w (c₀ := 1 / 2) (by norm_num) hcurv (ψ := fun _ => 0)
    (fun c _ => contDiffOn_const)
    (fun c hc z hz => by
      have := h.pos c hc z hz
      have h2 : 0 ≤ 1 / 2 / 8 * h.dens c z := by positivity
      simp only [ofReal_zero, dbarC_const, norm_zero]
      linarith)
    (fun c hc z hz => by
      have := h.pos c hc z hz
      rw [InnerProductSpace.laplacian_const]
      simp only [Pi.zero_apply, mul_zero]
      linarith) hu horth
  simp only [Real.exp_zero, mul_one] at h1
  norm_num at h1
  exact h1

end smallest

end HolLine

lemma contDiffOn_laplacian {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (Δ f) U := by
  have h1 : ContDiffOn ℝ ∞ (fun z => (4 * dC (dbarC (fun ζ => (f ζ : ℂ))) z).re) U := by
    have h2 := contDiffOn_dC hU (contDiffOn_dbarC hU (ofRealCLM.contDiff.comp_contDiffOn hf))
    exact reCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul h2)
  refine h1.congr fun z hz => ?_
  have h3 : ContDiffAt ℝ 2 f z := (hf.contDiffAt (hU.mem_nhds hz)).of_le (by simp)
  rw [← laplacian_eq_dC_dbarC (contDiffAt_ofReal h3), ← laplacian_ofReal h3, ofReal_re]

namespace HolLine

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}

/-! ### The curvature density in an arbitrary holomorphic chart -/

/-- The curvature density in the chart `c`, computed in the `i`-th trivialization. -/
lemma curv_chart (w : E.HermWeight) {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c) {i : E.ι}
    {z : ℂ} (hz : z ∈ c.target) (hi : c.symm z ∈ (E.chart i).source) :
    w.curv i (E.chart i (c.symm z)) * ‖deriv (fun ζ => E.chart i (c.symm ζ)) z‖ ^ 2 =
      (1 / 2) * Δ (fun ζ => -Real.log (w.w i (c.symm ζ))) z := by
  have hyc := c.map_target hz
  have han := trans_analyticAt hc (E.chart_hol i) hyc hi
  have hev := ev_trans (c' := E.chart i) hyc hi
  rw [c.right_inv hz] at han hev
  have hz' := (E.chart i).map_source hi
  have hw : ContDiffAt ℝ 2 (fun ξ => -Real.log (w.w i ((E.chart i).symm ξ)))
      (E.chart i (c.symm z)) :=
    ((((w.smooth i).contDiffAt ((E.chart i).open_target.mem_nhds hz')).log
      (w.pos i _ ((E.chart i).map_target hz')).ne').neg).of_le (by simp)
  have h1 := laplacian_comp_hol (f := fun ξ => -Real.log (w.w i ((E.chart i).symm ξ)))
    (φ := fun ζ => E.chart i (c.symm ζ)) hw han
  have h2 : (fun ζ => -Real.log (w.w i (c.symm ζ))) =ᶠ[𝓝 z]
      fun ζ => (fun ξ => -Real.log (w.w i ((E.chart i).symm ξ))) (E.chart i (c.symm ζ)) := by
    filter_upwards [hev] with ζ hζ
    simp only [hζ.2]
  rw [(InnerProductSpace.laplacian_congr_nhds h2).eq_of_nhds, h1, HermWeight.curv]
  ring

/-- The logarithm of the metric is smooth in every chart. -/
lemma contDiffAt_neg_log_w (w : E.HermWeight) {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c)
    {i : E.ι} {z : ℂ} (hz : z ∈ c.target) (hi : c.symm z ∈ (E.chart i).source) :
    ContDiffAt ℝ ∞ (fun ζ => -Real.log (w.w i (c.symm ζ))) z := by
  have hyc := c.map_target hz
  have han := trans_analyticAt hc (E.chart_hol i) hyc hi
  have hev := ev_trans (c' := E.chart i) hyc hi
  rw [c.right_inv hz] at han hev
  have hz' := (E.chart i).map_source hi
  have hw : ContDiffAt ℝ ∞ (fun ξ => -Real.log (w.w i ((E.chart i).symm ξ)))
      (E.chart i (c.symm z)) :=
    (((w.smooth i).contDiffAt ((E.chart i).open_target.mem_nhds hz')).log
      (w.pos i _ ((E.chart i).map_target hz')).ne').neg
  have h1 : ContDiffAt ℝ ∞
      (fun ζ => (fun ξ => -Real.log (w.w i ((E.chart i).symm ξ))) (E.chart i (c.symm ζ))) z :=
    ContDiffAt.comp (g := fun ξ => -Real.log (w.w i ((E.chart i).symm ξ)))
      (f := fun ζ => E.chart i (c.symm ζ)) z hw ((han.contDiffAt (n := ∞)).restrict_scalars ℝ)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hev] with ζ hζ
  simp only [hζ.2]

/-- The curvature density does not depend on the trivialization. -/
lemma laplacian_log_w (w : E.HermWeight) {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c)
    {i j : E.ι} {z : ℂ} (hz : z ∈ c.target) (hi : c.symm z ∈ (E.chart i).source)
    (hj : c.symm z ∈ (E.chart j).source) :
    Δ (fun ζ => -Real.log (w.w j (c.symm ζ))) z = Δ (fun ζ => -Real.log (w.w i (c.symm ζ))) z := by
  have hyc := c.map_target hz
  have han := trans_analyticAt hc (E.chart_hol i) hyc hi
  have hevi := ev_trans (c' := E.chart i) hyc hi
  have hevj := ev_trans (c' := E.chart j) hyc hj
  rw [c.right_inv hz] at han hevi hevj
  -- the transition function is holomorphic in the chart `c`
  have hg : AnalyticAt ℂ (fun ζ => E.g i j (c.symm ζ)) z := by
    have h1 : AnalyticAt ℂ (fun ξ => E.g i j ((E.chart i).symm ξ)) (E.chart i (c.symm z)) :=
      (E.g_hol i j).analyticAt (((E.chart i).symm.trans (E.chart j)).open_source.mem_nhds
        (mem_trans_source hi hj))
    refine (AnalyticAt.comp (g := fun ξ => E.g i j ((E.chart i).symm ξ))
      (f := fun ζ => E.chart i (c.symm ζ)) h1 han).congr ?_
    filter_upwards [hevi] with ζ hζ
    simp only [Function.comp_apply, hζ.2]
  have hne := E.g_ne i j _ ⟨hi, hj⟩
  have hharm := AnalyticAt.harmonicAt_log_norm hg hne
  have hsm : ContDiffAt ℝ 2 ((-2 : ℝ) • fun ζ => Real.log ‖E.g i j (c.symm ζ)‖) z :=
    hharm.1.const_smul (-2 : ℝ)
  have hev : (fun ζ => -Real.log (w.w j (c.symm ζ))) =ᶠ[𝓝 z]
      (fun ζ => -Real.log (w.w i (c.symm ζ))) +
        (-2 : ℝ) • fun ζ => Real.log ‖E.g i j (c.symm ζ)‖ := by
    filter_upwards [hevi, hevj] with ζ h1 h2
    have h3 : c.symm ζ ∈ (E.chart i).source ∩ (E.chart j).source := ⟨h1.1.2, h2.1.2⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [w.change i j _ h3, Real.log_mul (w.pos i _ h3.1).ne'
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (E.g_ne i j _ h3))), Real.log_pow]
    push_cast; ring
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
    ContDiffAt.laplacian_add ((contDiffAt_neg_log_w w hc hz hi).of_le (by simp)) hsm,
    InnerProductSpace.laplacian_smul _ hharm.1, hharm.2.eq_of_nhds]
  simp

/-- The curvature density in the chart `c`. -/
def HermWeight.curvC (w : E.HermWeight) (c : OpenPartialHomeomorph X ℂ) (z : ℂ) : ℝ :=
  w.curv (E.idx (c.symm z)) (E.chart (E.idx (c.symm z)) (c.symm z)) *
    ‖deriv (fun ζ => E.chart (E.idx (c.symm z)) (c.symm ζ)) z‖ ^ 2

lemma curvC_eq (w : E.HermWeight) {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c) {i : E.ι}
    {z : ℂ} (hz : z ∈ c.target) (hi : c.symm z ∈ (E.chart i).source) :
    w.curvC c z = (1 / 2) * Δ (fun ζ => -Real.log (w.w i (c.symm ζ))) z := by
  rw [HermWeight.curvC, curv_chart w hc hz (E.idx_mem _),
    laplacian_log_w w hc hz hi (E.idx_mem _)]

lemma curvC_smooth (w : E.HermWeight) {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c) :
    ContDiffOn ℝ ∞ (w.curvC c) c.target := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  set i := E.idx (c.symm z)
  have hi : c.symm z ∈ (E.chart i).source := E.idx_mem _
  set U := (c.symm.trans (E.chart i)).source with hU
  have hUo : IsOpen U := (c.symm.trans (E.chart i)).open_source
  have hmem (ζ : ℂ) (hζ : ζ ∈ U) : ζ ∈ c.target ∧ c.symm ζ ∈ (E.chart i).source := by
    simpa [hU] using hζ
  have hzU : z ∈ U := by simp [hU, hz, hi]
  have h1 : ContDiffOn ℝ ∞ (fun ζ => -Real.log (w.w i (c.symm ζ))) U := fun ζ hζ =>
    (contDiffAt_neg_log_w w hc (hmem ζ hζ).1 (hmem ζ hζ).2).contDiffWithinAt
  have h2 := (contDiffOn_laplacian hUo h1).contDiffAt (hUo.mem_nhds hzU)
  refine ((contDiffAt_const (c := (1 / 2 : ℝ))).mul h2).congr_of_eventuallyEq ?_
  filter_upwards [hUo.mem_nhds hzU] with ζ hζ
  exact curvC_eq w hc (hmem ζ hζ).1 (hmem ζ hζ).2

lemma curvC_bounds {w : E.HermWeight} {h : SurfMetric X} {a b : ℝ} (hw : w.CurvIn h a b)
    {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c) {z : ℂ} (hz : z ∈ c.target) :
    a * h.dens c z ≤ w.curvC c z ∧ w.curvC c z ≤ b * h.dens c z := by
  set i := E.idx (c.symm z) with hidx
  have hi : c.symm z ∈ (E.chart i).source := E.idx_mem _
  have hyc := c.map_target hz
  have h1 := h.change c _ hc (E.chart_hol i) _ ⟨hyc, hi⟩
  rw [c.right_inv hz] at h1
  obtain ⟨h2, h3⟩ := hw i _ ((E.chart i).map_source hi)
  have h4 := sq_nonneg ‖deriv (fun ζ => E.chart i (c.symm ζ)) z‖
  rw [HermWeight.curvC, ← hidx, h1, ← mul_assoc, ← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right h2 h4, mul_le_mul_of_nonneg_right h3 h4⟩

end HolLine

/-- Physical frames exist, uniformly over bounded geometry. -/
theorem exists_physFrame (A : ℝ) {m R δ : ℝ} (hm : 1 ≤ m) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ L₀ δ₀ : ℝ, 1 ≤ L₀ ∧ 0 < δ₀ ∧
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
      (h : SurfMetric X) (μ : Measure X) (_ : h.IsArea μ) (_ : BoundedGeom A h μ)
      (L : ℝ) (hL : 0 < L ^ 2), L₀ ≤ L → ∀ (E : HolLine X) (w : E.HermWeight),
        w.CurvIn (h.scale (L ^ 2) hL) (m - δ₀) (m + δ₀) →
        ∀ o, Nonempty (HolLine.PhysFrame w h L m R δ o) := by
  by_cases hA : 1 ≤ A
  swap
  · refine ⟨1, 1, le_rfl, one_pos, ?_⟩
    intro X _ _ _ _ _ _ _ _ h μ _ g
    exact absurd g.A_one hA
  have hA0 : 0 < A := by linarith
  have hm0 : 0 < m := by linarith
  obtain ⟨C, hC0, hC⟩ := exists_poisson hR
  -- the allowed relative change of the density
  set σ : ℝ := min 1 (min δ (δ / (8 * C * m))) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hσδ : σ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hσC : C * (4 * (m * σ)) ≤ δ / 2 := by
    have h1 : σ ≤ δ / (8 * C * m) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set s₀ : ℝ := min 1 (σ / A ^ 2) with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  set Λ₀ : ℝ := 2 * R / s₀ with hΛ₀
  have hΛ₀0 : 0 < Λ₀ := by positivity
  refine ⟨max 1 (2 * A * Λ₀), δ / (16 * C), le_max_left _ _, by positivity, ?_⟩
  intro X _ _ _ _ _ _ _ _ h μ _ geo L hL hLL E w hw o
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hLL
  have hLΛ : 2 * A * Λ₀ ≤ L := (le_max_right _ _).trans hLL
  obtain ⟨k, hok, hob⟩ := geo.cover o
  set c := geo.ch k with hck
  have hc : HolChart c := geo.ch_hol k
  set z₀ := c o with hz₀
  have hz₀n : ‖z₀‖ < 1 := mem_ball_zero_iff.1 hob
  have hz₀3 : z₀ ∈ Metric.closedBall (0 : ℂ) 3 := by
    rw [mem_closedBall_zero_iff]; linarith
  have hd0 : 1 / A ≤ h.dens c z₀ := geo.dens_lower k z₀ hz₀3
  have hdp : 0 < h.dens c z₀ := lt_of_lt_of_le (by positivity) hd0
  set lam := √(L ^ 2 * h.dens c z₀ / 2) with hlam
  have hlamsq : lam ^ 2 = L ^ 2 * h.dens c z₀ / 2 := Real.sq_sqrt (by positivity)
  have hlamΛ : Λ₀ ≤ lam := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (2 * A * Λ₀) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hLΛ 2
    have h2 : (2 * A * Λ₀) ^ 2 * (1 / A) ≤ L ^ 2 * h.dens c z₀ := by gcongr
    have h3 : (2 * A * Λ₀) ^ 2 * (1 / A) = 4 * A * Λ₀ ^ 2 := by field_simp; ring
    rw [h3] at h2
    have h4 : 1 * Λ₀ ^ 2 ≤ A * Λ₀ ^ 2 := by gcongr
    have h5 : 0 ≤ Λ₀ ^ 2 := sq_nonneg _
    linarith
  have hlam0 : 0 < lam := hΛ₀0.trans_le hlamΛ
  have hrad : 2 * R / lam ≤ s₀ := by
    rw [div_le_iff₀ hlam0]
    have h1 : s₀ * Λ₀ = 2 * R := by rw [hΛ₀]; field_simp
    rw [← h1]; gcongr
  have hball3 : Metric.ball z₀ (2 * R / lam) ⊆ Metric.closedBall (0 : ℂ) 3 := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [mem_closedBall_zero_iff]
    have h1 := norm_add_le (z - z₀) z₀
    rw [sub_add_cancel] at h1
    have h2 : s₀ ≤ 1 := min_le_left _ _
    linarith
  have hballt : Metric.ball z₀ (2 * R / lam) ⊆ c.target := hball3.trans (geo.disc k)
  have hRR : R / lam < 2 * R / lam := by
    rw [div_lt_div_iff_of_pos_right hlam0]; linarith
  -- the physical coordinate
  have hpt (ζ : ℂ) (hζ : ‖ζ‖ < 2 * R) : z₀ + ζ / lam ∈ Metric.ball z₀ (2 * R / lam) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_div, norm_real,
      Real.norm_of_nonneg hlam0.le]
    exact div_lt_div_of_pos_right hζ hlam0
  have hratio (ζ : ℂ) (hζ : ‖ζ‖ < 2 * R) :
      |h.dens c (z₀ + ζ / lam) / h.dens c z₀ - 1| ≤ σ := by
    have h1 := geo.dens_lip k _ (hball3 (hpt ζ hζ)) z₀ hz₀3
    rw [add_sub_cancel_left] at h1
    have h2 : ‖ζ / (lam : ℂ)‖ ≤ σ / A ^ 2 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hlam0.le]
      have h3 : ‖ζ‖ / lam ≤ 2 * R / lam := by gcongr
      exact h3.trans (hrad.trans (min_le_right _ _))
    have h4 : h.dens c (z₀ + ζ / lam) / h.dens c z₀ - 1 =
        (h.dens c (z₀ + ζ / lam) - h.dens c z₀) / h.dens c z₀ := by field_simp
    rw [h4, abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
    calc _ ≤ A * ‖ζ / (lam : ℂ)‖ := h1
      _ ≤ A * (σ / A ^ 2) := by gcongr
      _ = σ * (1 / A) := by field_simp
      _ ≤ _ := by gcongr
  -- the right hand side of the Poisson equation
  set f : ℂ → ℝ := fun ζ => 2 * w.curvC c (z₀ + ζ / lam) / lam ^ 2 - 4 * m with hf
  have hfs : ContDiffOn ℝ ∞ f (Metric.ball 0 (2 * R)) := by
    refine ContDiffOn.sub (ContDiffOn.div_const (contDiffOn_const.mul ?_) _) contDiffOn_const
    refine (HolLine.curvC_smooth w hc).comp ?_ fun ζ hζ => hballt (hpt ζ (mem_ball_zero_iff.1 hζ))
    exact (contDiff_const.add (contDiff_id.div_const _)).contDiffOn
  have hfb : ∀ ζ ∈ Metric.ball (0 : ℂ) (2 * R), |f ζ| ≤ 8 * (δ / (16 * C)) + 4 * (m * σ) := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ
    obtain ⟨h1, h2⟩ := HolLine.curvC_bounds hw hc (hballt (hpt ζ hζ))
    have h3 := hratio ζ hζ
    set r := h.dens c (z₀ + ζ / lam) / h.dens c z₀ with hr
    set K := w.curvC c (z₀ + ζ / lam)
    set δ₀ := δ / (16 * C) with hδ₀
    have hδ₀0 : 0 < δ₀ := by positivity
    have h4 : (h.scale (L ^ 2) hL).dens c (z₀ + ζ / lam) = 2 * lam ^ 2 * r := by
      simp only [SurfMetric.scale, hlamsq, hr]; field_simp
    rw [h4] at h1 h2
    have hl2 : 0 < lam ^ 2 := by positivity
    have h5 : 4 * (m - δ₀) * r ≤ 2 * K / lam ^ 2 := by
      rw [le_div_iff₀ hl2]; linarith
    have h6 : 2 * K / lam ^ 2 ≤ 4 * (m + δ₀) * r := by
      rw [div_le_iff₀ hl2]; linarith
    obtain ⟨h7, h8⟩ := abs_le.1 h3
    have h9 : δ₀ * r ≤ δ₀ * 2 := by gcongr; linarith
    have h10 : m * r ≤ m * (1 + σ) := by gcongr; linarith
    have h11 : m * (1 - σ) ≤ m * r := by gcongr; linarith
    simp only [hf]
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨g, hgs, hgΔ, hgb⟩ := hC f _ hfs hfb
  have hgδ : ∀ ζ ∈ Metric.ball (0 : ℂ) R, |g ζ| ≤ δ := by
    intro ζ hζ
    refine (hgb ζ hζ).trans ?_
    rw [mul_add]
    have h1 : C * (8 * (δ / (16 * C))) = δ / 2 := by field_simp; ring
    linarith
  -- the potential
  set ψ : ℂ → ℂ := fun z => (lam : ℂ) * (z - z₀) with hψ
  set Φ : ℂ → ℝ := (m • fun ζ : ℂ => ‖ζ - 0‖ ^ 2) + g with hΦ
  have hlamc : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam0.ne'
  have hq : ContDiff ℝ ∞ (fun ζ : ℂ => ‖ζ - 0‖ ^ 2) := (contDiff_id.sub contDiff_const).norm_sq ℂ
  have hΦs : ContDiff ℝ ∞ Φ := (hq.const_smul m).add hgs
  have hψs : ContDiff ℝ ∞ ψ := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hpot : HolLine.IsPotential w c (Metric.ball z₀ (R / lam)) (fun z => Φ (ψ z)) := by
    refine ⟨(hΦs.comp hψs).contDiffOn, fun z hz i hi => ?_⟩
    have hzt : z ∈ c.target := hballt (Metric.ball_subset_ball hRR.le hz)
    have h1 := laplacian_comp_hol (f := Φ) (φ := ψ) (z := z) (hΦs.contDiffAt.of_le (by simp))
      (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
    have h2 : deriv ψ z = lam := by
      have h3 : HasDerivAt ψ ((lam : ℂ) * 1) z := ((hasDerivAt_id z).sub_const z₀).const_mul _
      rw [h3.deriv, mul_one]
    have h3 : ψ z ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ hlam0] at hz
      rw [mem_ball_zero_iff, hψ, norm_mul, norm_real, Real.norm_of_nonneg hlam0.le]
      linarith
    have h4 : Δ Φ (ψ z) = 4 * m + f (ψ z) := by
      have hq2 : ContDiffAt ℝ 2 (m • fun ζ : ℂ => ‖ζ - 0‖ ^ 2) (ψ z) :=
        (hq.const_smul m).contDiffAt.of_le (by simp)
      rw [hΦ, ContDiffAt.laplacian_add hq2 (hgs.contDiffAt.of_le (by simp)), hgΔ _ h3,
        InnerProductSpace.laplacian_smul _ (hq.contDiffAt.of_le (by simp)), laplacian_normSq_sub,
        smul_eq_mul]
      ring
    have h5 : z₀ + ψ z / lam = z := by simp only [hψ]; field_simp; ring
    rw [h1, h2, norm_real, Real.norm_of_nonneg hlam0.le, h4, hf]
    simp only [h5]
    rw [HolLine.curv_chart w hc hzt hi, ← HolLine.curvC_eq w hc hzt hi]
    field_simp
    ring
  obtain ⟨fr⟩ := HolLine.exists_localFrame w hc
    ((Metric.ball_subset_ball hRR.le).trans hballt) hpot
  have hψpt (ζ : ℂ) : ψ (z₀ + ζ / lam) = ζ := by simp only [hψ]; field_simp; ring
  exact ⟨{ c := c
           c_hol := hc
           mem := hok
           lam := lam
           lam_pos := hlam0
           lam_sq := hlamsq
           sub := (Metric.closedBall_subset_ball hRR).trans hballt
           φ := fun z => Φ (ψ z)
           frame := fr
           near := fun ζ hζ => by
             have h1 : Φ (ψ (z₀ + ζ / lam)) - m * ‖ζ‖ ^ 2 = g ζ := by
               rw [hψpt]; simp [hΦ]
             change |Φ (ψ (z₀ + ζ / lam)) - m * ‖ζ‖ ^ 2| ≤ δ
             rw [h1]
             exact hgδ ζ (mem_ball_zero_iff.2 hζ)
           dens_near := fun ζ hζ => (hratio ζ (by linarith)).trans hσδ }⟩

/-- **The local limit of the Bergman kernel.** The measure is `m` times the normalized physical
area. -/
theorem kernel_local (F2 : DbarL2Estimate) (A : ℝ) {m R ε : ℝ} (hm : 1 ≤ m) (hR : 0 < R)
    (hε : 0 < ε) :
    ∃ L₀ δ₀ R' : ℝ, 1 ≤ L₀ ∧ 0 < δ₀ ∧ R ≤ R' ∧
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
      (h : SurfMetric X) (μ : Measure X) (_ : h.IsArea μ) (_ : BoundedGeom A h μ)
      (L : ℝ) (hL : 0 < L ^ 2), L₀ ≤ L → ∀ (E : HolLine X) (w : E.HermWeight),
        w.CurvIn (h.scale (L ^ 2) hL) (m - δ₀) (m + δ₀) →
        ∀ (o : X) (P : HolLine.PhysFrame w h L m R' δ₀ o) (ζ' : ℂ), ‖ζ'‖ < R →
        ∀ k, HolLine.IsRepr w (ENNReal.ofReal (m * L ^ 2 / (2 * Real.pi)) • μ)
            (fun s => P.coef s ζ') k →
          ∀ ζ : ℂ, ‖ζ‖ < R → ‖P.coef k ζ - exp (m * (ζ * conj ζ'))‖ ≤ ε := by
  have hm0 : 0 < m := by linarith
  have hpi := Real.pi_pos
  obtain ⟨Cp, hCp0, hCp⟩ := Planar.point_bound hm0 R
  obtain ⟨T₀, hT₀0, hT₀⟩ := Embedding.exists_transition_deriv
  set Q := Real.exp (m * R ^ 2) with hQ
  have hQ0 : 0 < Q := Real.exp_pos _
  -- the cutoff radius
  set η : ℝ := min (1 / (2 * Cp)) (min (ε ^ 2 / (8 * Cp)) (ε ^ 2 / (4 * Cp * (32 * Q * T₀ ^ 2))))
    with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η * Cp ≤ 1 / 2 := by
    have h1 : η ≤ 1 / (2 * Cp) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hη2 : η ≤ ε ^ 2 / (8 * Cp) := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : 32 * Q * T₀ ^ 2 * η ≤ ε ^ 2 / (4 * Cp) := by
    have h1 : η ≤ ε ^ 2 / (4 * Cp * (32 * Q * T₀ ^ 2)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hM0 := Planar.M2_nonneg hm0
  set ρ : ℝ := 2 * R + 1 + Planar.M2 m / η with hρ
  have hρR : 2 * R + 1 ≤ ρ := le_add_of_nonneg_right (by positivity)
  have hρ1 : 1 ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hρη : Planar.M2 m / ρ ^ 2 ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : Planar.M2 m / η ≤ ρ := by rw [hρ]; linarith
    rw [div_le_iff₀ hη0] at h1
    have h2 : ρ * η ≤ ρ ^ 2 * η := by
      refine mul_le_mul_of_nonneg_right ?_ hη0.le
      nlinarith
    linarith
  set δ₀ : ℝ := min (1 / 16) (ε ^ 2 / (32 * Cp * Q)) with hδ₀
  have hδ₀0 : 0 < δ₀ := by positivity
  have hδ₀1 : δ₀ ≤ 1 / 16 := min_le_left _ _
  have hδ₀2 : 4 * δ₀ * Q ≤ ε ^ 2 / (8 * Cp) := by
    have h1 : δ₀ ≤ ε ^ 2 / (32 * Cp * Q) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ (by positivity)]
    linarith
  set R' : ℝ := R + 2 * ρ + 1 with hR'
  refine ⟨max 1 (2 * A), δ₀, R', le_max_left _ _, hδ₀0, by linarith, ?_⟩
  intro X _ _ _ _ _ _ _ _ h μ hμ geo L hL hLL E w hw o P a ha k hk ζ hζ
  have hA : 1 ≤ A := geo.A_one
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hLL
  have hLA : 2 * A ≤ L ^ 2 := by
    have h1 : 2 * A ≤ L := (le_max_right _ _).trans hLL
    nlinarith
  have : Nonempty X := ⟨o⟩
  have : IsFiniteMeasure μ := h.finite_area hμ
  set h' := h.scale (L ^ 2) hL with hh'
  set ν' : Measure X := ENNReal.ofReal (L ^ 2) • μ with hν'
  have hνa : h'.IsArea ν' := hμ.scale hL
  have : IsFiniteMeasure ν' := h'.finite_area hνa
  set ν : Measure X := ENNReal.ofReal (m * L ^ 2 / (2 * Real.pi)) • μ with hν
  have : IsFiniteMeasure ν := Measure.smul_finite μ ENNReal.ofReal_ne_top
  have hνν' : ν = ENNReal.ofReal (m / (2 * Real.pi)) • ν' := by
    rw [hν, hν', smul_smul, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  -- the pointwise bound that gives the projection
  obtain ⟨e⟩ := exists_embedding (X := X)
  obtain ⟨Cb, hCb0, hCb⟩ := local_bound h hμ e (Λ := m + δ₀) (by positivity)
  have hLB (s : HolLine.HolSpace E) (p : X) : w.nsq s.val p ≤ Cb * ∫ q, w.nsq s.val q ∂ν' := by
    have h1 := hCb L hL1 E w (fun i z hz => by
      have := (hw i z hz).2; simp only [hh', SurfMetric.scale] at this; linarith) s.val s.hol.1 p
      fun q _ i => by rw [s.hol.2]; rfl
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hCb0.le)
    rw [hν', integral_smul_measure, ENNReal.toReal_ofReal hL.le, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hL.le
    exact setIntegral_le_integral (HolLine.integrable_nsq w μ s.hol.1)
      (Filter.Eventually.of_forall fun q => w.nsq_nonneg s.val q)
  -- the cut off planar kernel as a section, and its projection
  set G := Planar.cpk m ρ a with hG
  have hGs : ContDiff ℝ ∞ G := Planar.cpk_smooth m ρ a
  have hR₁ : R + 2 * ρ < R' := by linarith
  have hG0 (z : ℂ) (hz : R + 2 * ρ ≤ ‖z‖) : G z = 0 := by
    refine Planar.cpk_zero hρ0 ?_
    have := norm_sub_norm_le z a
    linarith
  set g := P.ofCoef G with hg
  have hgs : E.IsSection g := P.ofCoef_isSection hGs hR₁ hG0
  obtain ⟨s, hsh, hso⟩ := HolLine.exists_projection w ν' hCb0.le hLB hgs
  set u := g - s with hu
  have hus : E.IsSection u := hgs.sub hsh.1
  have hdu : E.dbar u = E.dbar g := by rw [hu, HolLine.dbar_sub hgs hsh.1, hsh.2, sub_zero]
  have hso' (t : E.ι → X → ℂ) (ht : E.IsHol t) : ∫ x, w.ip t u x ∂ν = 0 := by
    rw [hνν', integral_smul_measure, hso t ht, smul_zero]
  -- the difference `u` is small in norm
  have hU : ∫ x, w.nsq u x ∂ν ≤ ε ^ 2 / (4 * Cp) := by
    have htw : w.TwistedCurvGE h' (1 / 2) :=
      HolLine.twisted_of_curvIn (C₃ := A) (fun c hc z hz => (le_abs_self _).trans (geo.gauss c hc z hz))
        hL hLA w fun i z hz => by
          refine le_trans ?_ (hw i z hz).1
          exact mul_le_mul_of_nonneg_right (by linarith) (h'.pos _ (E.chart_hol i) z hz).le
    have h1 := HolLine.smallest_solution F2 hνa w htw hus hso
    have h2 : ∫ x, w.nsq u x ∂ν ≤ 16 * ∫ x, w.nsqForm h' (E.dbar g) x ∂ν := by
      have hconv (f : X → ℝ) : ∫ x, f x ∂ν =
          (ENNReal.ofReal (m / (2 * Real.pi))).toReal * ∫ x, f x ∂ν' := by
        rw [hνν', integral_smul_measure, smul_eq_mul]
      have h3 : 0 ≤ (ENNReal.ofReal (m / (2 * Real.pi))).toReal := ENNReal.toReal_nonneg
      rw [hconv, hconv, ← hdu, mul_left_comm]
      exact mul_le_mul_of_nonneg_left h1 h3
    rw [hg, P.integral_nsqForm_ofCoef hμ hm0.le hL hGs hR₁ hG0] at h2
    have h5 := Planar.integral_dbarC_cpk_le hm0 hT₀ hρ1 a (S := Metric.ball (0 : ℂ) R')
      Metric.isOpen_ball.measurableSet
      (p := fun ζ => Real.exp (-P.φ (P.c o + ζ / P.lam))) (fun z _ => (Real.exp_pos _).le)
      fun z hz => by
        refine (P.exp_near hδ₀1 (mem_ball_zero_iff.1 hz)).2.trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith) (Planar.gw_pos m z).le
    have h6 : Real.exp (m * ‖a‖ ^ 2) ≤ Q := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hm0.le)
      exact pow_le_pow_left₀ (norm_nonneg _) ha.le 2
    calc _ ≤ 16 * (2 * Real.exp (m * ‖a‖ ^ 2) * T₀ ^ 2 * (Planar.M2 m / ρ ^ 2)) :=
          h2.trans (mul_le_mul_of_nonneg_left h5 (by norm_num))
      _ ≤ 16 * (2 * Q * T₀ ^ 2 * η) := by gcongr
      _ = 32 * Q * T₀ ^ 2 * η := by ring
      _ ≤ _ := hη3
  have hwt2 (z : ℂ) (hz : ‖z‖ < R') : Planar.gw m z ≤ 2 * P.wt z := by
    have h1 := (abs_le.1 (P.wt_near hδ₀1 hz)).1
    have h2 := Planar.gw_pos m z
    nlinarith
  -- the pointwise bound for coefficients
  have hpoint {t : E.ι → X → ℂ} (ht : E.IsSection t) {z : ℂ} (hz : ‖z‖ < R)
      (hd : DifferentiableOn ℂ (P.coef t) (Metric.ball z 1)) :
      ‖P.coef t z‖ ^ 2 ≤ Cp * ∫ x, w.nsq t x ∂ν := by
    obtain ⟨h1, h2⟩ := P.integral_coef_le hμ hm0.le ht
    refine (hCp R' P.wt (P.coef t) z (by linarith) hz hwt2 hd h1).trans ?_
    exact mul_le_mul_of_nonneg_left h2 hCp0.le
  have hball {z : ℂ} (hz : ‖z‖ < R) : Metric.ball z 1 ⊆ Metric.ball 0 R' := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [mem_ball_zero_iff]
    have := norm_add_le (y - z) z
    rw [sub_add_cancel] at this
    linarith
  -- the difference of the projection and the representing vector
  set t := s - k with ht
  have hth : E.IsHol t :=
    ⟨hsh.1.sub hk.1.1, by rw [ht, HolLine.dbar_sub hsh.1 hk.1.1, hsh.2, hk.1.2, sub_zero]⟩
  set T := ∫ x, w.nsq t x ∂ν with hT
  have hTeq : T = m / Real.pi * (∫ z in Metric.ball (0 : ℂ) R',
      P.wt z * (conj (Planar.cpk m ρ a z) * P.coef t z).re) - (P.coef t a).re := by
    have hig := HolLine.integrable_ip w ν hgs hth.1
    have hiu := HolLine.integrable_ip w ν hus hth.1
    have hik := HolLine.integrable_ip w ν hk.1.1 hth.1
    have h1 : ∫ x, w.ip u t x ∂ν = 0 := by
      have h2 := hso' t hth
      have h3 : ∀ x, w.ip u t x = conj (w.ip t u x) := fun x => (w.conj_ip t u x).symm
      simp only [h3]
      rw [integral_conj, h2, map_zero]
    have h4 : ∀ x, ((w.nsq t x : ℝ) : ℂ) = w.ip g t x - w.ip u t x - w.ip k t x := fun x => by
      rw [← w.ip_self]
      simp only [HolLine.HermWeight.ip, hu, ht, Pi.sub_apply, map_sub]
      ring
    have h5 : ((T : ℝ) : ℂ) = ∫ x, w.ip g t x ∂ν - P.coef t a := by
      rw [hT, ← integral_complex_ofReal]
      simp only [h4]
      rw [integral_sub (f := fun x => w.ip g t x - w.ip u t x) (hig.sub hiu) hik, integral_sub hig hiu, h1, sub_zero, hk.2 t hth]
    have h6 := congrArg Complex.re h5
    have h7 := integral_re hig
    simp only [RCLike.re_eq_complex_re] at h7
    rw [ofReal_re, sub_re, ← h7, hg, P.integral_ip_ofCoef hμ hm0.le hGs hR₁ hG0 hth.1] at h6
    exact h6
  have hTsmall : T ≤ ε ^ 2 / (4 * Cp) := by
    obtain ⟨h1, h2⟩ := P.integral_coef_le hμ hm0.le hth.1
    have h3 := Planar.small_of_identity hm0 (a := a) (R' := R') hρ0 (by linarith) hδ₀0.le hδ₀1
      P.continuousOn_wt (fun z hz => P.wt_near hδ₀1 hz) (P.coef_hol hth) h1 h2 hTeq
      (hpoint hth.1 ha ((P.coef_hol hth).mono (hball ha)))
      ((mul_le_mul_of_nonneg_right hρη hCp0.le).trans hη1)
    have h6 : Real.exp (m * ‖a‖ ^ 2) ≤ Q := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hm0.le)
      exact pow_le_pow_left₀ (norm_nonneg _) ha.le 2
    calc T ≤ 4 * δ₀ * Real.exp (m * ‖a‖ ^ 2) + Planar.M2 m / ρ ^ 2 := h3
      _ ≤ 4 * δ₀ * Q + η := by gcongr
      _ ≤ ε ^ 2 / (8 * Cp) + ε ^ 2 / (8 * Cp) := add_le_add hδ₀2 hη2
      _ = _ := by field_simp; ring
  -- the pointwise estimates
  have hroot {x : ℂ} {B : ℝ} (h1 : ‖x‖ ^ 2 ≤ Cp * B) (h2 : B ≤ ε ^ 2 / (4 * Cp)) : ‖x‖ ≤ ε / 2 := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    calc ‖x‖ ^ 2 ≤ Cp * (ε ^ 2 / (4 * Cp)) := h1.trans (mul_le_mul_of_nonneg_left h2 hCp0.le)
      _ = _ := by field_simp; ring
  have ht1 : ‖P.coef t ζ‖ ≤ ε / 2 :=
    hroot (hpoint hth.1 hζ ((P.coef_hol hth).mono (hball hζ))) hTsmall
  have hcu (z : ℂ) (hz : z ∈ Metric.ball ζ 1) : P.coef u z = Planar.pk m a z - P.coef s z := by
    have h1 := mem_ball_zero_iff.1 (hball hζ hz)
    rw [hu, P.coef_sub, hg, P.coef_ofCoef G h1, hG, Planar.cpk_eq hρ0]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h2 := norm_add_le (z - ζ) (ζ - a)
    rw [sub_add_sub_cancel] at h2
    have h3 := norm_sub_le ζ a
    linarith
  have hu1 : ‖P.coef u ζ‖ ≤ ε / 2 := by
    refine hroot (hpoint hus hζ ?_) hU
    exact ((Planar.pk_hol m a).differentiableOn.sub ((P.coef_hol hsh).mono (hball hζ))).congr hcu
  have hfin : P.coef k ζ - exp (m * (ζ * conj a)) = -(P.coef t ζ) - P.coef u ζ := by
    rw [hcu ζ (Metric.mem_ball_self one_pos), ht, P.coef_sub, Planar.pk]; ring
  rw [hfin]
  calc _ ≤ ‖-(P.coef t ζ)‖ + ‖P.coef u ζ‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := by rw [norm_neg]; exact add_le_add ht1 hu1
    _ = ε := by ring

end LaughlinSurface
