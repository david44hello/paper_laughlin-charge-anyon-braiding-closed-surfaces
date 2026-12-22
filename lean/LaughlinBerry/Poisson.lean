-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Poisson
public import LaughlinSurface.PointWeight
public import LaughlinSurface.Local
public import LaughlinBerry.TwoForm

@[expose] public section

/-!
# The Poisson equation on a compact surface

A smooth function with mean zero is the Laplacian of a smooth function with mean zero, and the supremum of
the solution is bounded by the one of the given function.

* In the plane the logarithm, cut off outside the unit disc, inverts the Laplacian up to a smooth kernel. So a weak
  solution on the disc of radius two is smooth on the unit disc, and bounded by its integral and the right hand side.
* On the surface the Poincaré inequality bounds a function with mean zero in `L²` by its Laplacian, so the
  Hahn-Banach theorem gives a weak solution in `L²`.
-/

open scoped Laplacian
open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

namespace Poisson

/-! ### Integration by parts in the plane -/

section Plane

variable {m g : ℂ → ℝ}

theorem second_eq (hg : ContDiff ℝ ∞ g) (z : ℂ) :
    Δ g z = fderiv ℝ (fun w => fderiv ℝ g w 1) z 1 + fderiv ℝ (fun w => fderiv ℝ g w I) z I := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) z
  have hv (v u : ℂ) : fderiv ℝ (fun w => fderiv ℝ g w v) z u = fderiv ℝ (fderiv ℝ g) z u v := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, hv, hv]
  simp [iteratedFDeriv_two_apply]

theorem contDiff_dir (hg : ContDiff ℝ ∞ g) (v : ℂ) : ContDiff ℝ ∞ fun w => fderiv ℝ g w v :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

theorem contDiff_lap (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (Δ g) :=
  contDiffOn_univ.1 (contDiffOn_laplacian isOpen_univ hg.contDiffOn)

theorem lap_off {z : ℂ} (hz : z ∉ tsupport g) : Δ g z = 0 := by
  rw [(InnerProductSpace.laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.1 hz)).eq_of_nhds]
  exact PointWeight.laplacian_const_real 0 z

theorem lap_compact (hc : HasCompactSupport g) : HasCompactSupport (Δ g) :=
  HasCompactSupport.intro hc.isCompact fun _ hz => lap_off hz

theorem integrable_mul_compact (hm : Continuous m) (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable fun z => m z * g z :=
  (hm.mul hg).integrable_of_hasCompactSupport hc.mul_left

theorem parts_dir (hm : ContDiff ℝ ∞ m) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (v : ℂ) :
    ∫ z, m z * fderiv ℝ (fun w => fderiv ℝ g w v) z v = ∫ z, fderiv ℝ (fun w => fderiv ℝ m w v) z v * g z := by
  have hg1 := contDiff_dir hg v
  have hm1 := contDiff_dir hm v
  have hc1 : HasCompactSupport fun w => fderiv ℝ g w v := hc.fderiv_apply ℝ v
  have hc2 : HasCompactSupport fun w => fderiv ℝ (fun w => fderiv ℝ g w v) w v := hc1.fderiv_apply ℝ v
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (integrable_mul_compact hm1.continuous hg1.continuous hc1)
      (integrable_mul_compact hm.continuous (contDiff_dir hg1 v).continuous hc2)
      (integrable_mul_compact hm.continuous hg1.continuous hc1)
      (fun x _ => hm.differentiable (by simp) x) (fun x _ => hg1.differentiable (by simp) x),
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (integrable_mul_compact (contDiff_dir hm1 v).continuous hg.continuous hc)
      (integrable_mul_compact hm1.continuous hg1.continuous hc1)
      (integrable_mul_compact hm1.continuous hg.continuous hc)
      (fun x _ => hm1.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x), neg_neg]

/-- Green's identity in the plane, one function with compact support. -/
theorem green (hm : ContDiff ℝ ∞ m) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∫ z, m z * Δ g z = ∫ z, Δ m z * g z := by
  have hc2 (v : ℂ) : HasCompactSupport fun w => fderiv ℝ (fun w => fderiv ℝ g w v) w v :=
    HasCompactSupport.fderiv_apply ℝ (hc.fderiv_apply ℝ v) v
  have i1 (v : ℂ) := integrable_mul_compact hm.continuous (contDiff_dir (contDiff_dir hg v) v).continuous (hc2 v)
  have i2 (v : ℂ) := integrable_mul_compact (contDiff_dir (contDiff_dir hm v) v).continuous hg.continuous hc
  simp only [second_eq hm, second_eq hg, mul_add, add_mul]
  rw [integral_add (i1 1) (i1 I), integral_add (i2 1) (i2 I), parts_dir hm hg hc, parts_dir hm hg hc]

theorem integral_lap_eq_zero (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : ∫ z, Δ g z = 0 := by
  have h := green (m := fun _ => 1) contDiff_const hg hc
  simpa [PointWeight.laplacian_const_real] using h

/-! ### The logarithm, cut off -/

/-- The difference of the cut-off logarithm and the logarithm; it vanishes near the origin. -/
def rest (z : ℂ) : ℝ := PointWeight.logProf z - 2 * Real.log ‖z‖

theorem rest_small {z : ℂ} (h : ‖z‖ < 1 / 2) : rest z = 0 := by
  have h4 : ‖z‖ ^ 2 ≤ 1 / 2 := by nlinarith [norm_nonneg z]
  rw [rest, PointWeight.logProf, PointWeight.prof_small h4, Real.log_pow]
  push_cast; ring

theorem rest_contDiff : ContDiff ℝ ∞ rest := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := (0 : ℂ)) (ε := 1 / 2) (by norm_num))]
      with w hw using rest_small (mem_ball_zero_iff.1 hw)
  · exact (PointWeight.logProf_contDiffAt hz).sub
      (contDiffAt_const.mul ((contDiffAt_id.norm ℝ hz).log (norm_ne_zero_iff.2 hz)))

theorem lap_rest_large {z : ℂ} (h : 1 < ‖z‖) : Δ rest z = 0 := by
  have hz : z ≠ 0 := by rintro rfl; norm_num at h
  have h1 : InnerProductSpace.HarmonicAt (fun ξ : ℂ => Real.log ‖ξ‖) z :=
    AnalyticAt.harmonicAt_log_norm (f := fun ξ : ℂ => ξ) analyticAt_id hz
  have h2 := h1.add h1
  have hev : rest =ᶠ[𝓝 z] -((fun ξ : ℂ => Real.log ‖ξ‖) + fun ξ : ℂ => Real.log ‖ξ‖) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with ξ hξ
    have h3 : 1 < ‖ξ‖ := hξ
    simp only [rest, PointWeight.logProf, Pi.neg_apply, Pi.add_apply]
    rw [PointWeight.prof_large (by nlinarith), Real.log_one]
    ring
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds, InnerProductSpace.laplacian_neg, Pi.neg_apply,
    h2.2.eq_of_nhds]
  simp

/-- The parametrix: the logarithm, cut off outside the unit disc. -/
def kk (z : ℂ) : ℝ := (4 * Real.pi)⁻¹ * PointWeight.logProf z

/-- The smooth error of the parametrix. -/
def ss (z : ℂ) : ℝ := -(4 * Real.pi)⁻¹ * Δ rest z

theorem ss_contDiff : ContDiff ℝ ∞ ss := contDiff_const.mul (contDiff_lap rest_contDiff)

theorem ss_off {z : ℂ} (h : 1 < ‖z‖) : ss z = 0 := by rw [ss, lap_rest_large h, mul_zero]

theorem kk_off {z : ℂ} (h : 1 ≤ ‖z‖) : kk z = 0 := by
  rw [kk, PointWeight.logProf, PointWeight.prof_large (by nlinarith), Real.log_one, mul_zero]

theorem ss_compact : HasCompactSupport ss :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz => ss_off (by simpa using hz)

theorem kk_eq (z : ℂ) : kk z = (2 * Real.pi)⁻¹ * Real.log ‖z‖ + (4 * Real.pi)⁻¹ * rest z := by
  have := Real.pi_pos
  rw [kk, rest]; field_simp; ring

theorem kk_locInt : LocallyIntegrable kk := by
  have h1 : kk = fun z => (2 * Real.pi)⁻¹ * Real.log ‖z‖ + (4 * Real.pi)⁻¹ * rest z := funext kk_eq
  rw [h1]
  exact (locallyIntegrable_log_norm.smul (2 * Real.pi)⁻¹).add
    (continuous_const.mul rest_contDiff.continuous).locallyIntegrable

theorem kk_integrable : Integrable kk := by
  refine (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall (0 : ℂ) 1) fun z hz => ?_).1
    (kk_locInt.integrableOn_isCompact (isCompact_closedBall _ _))
  by_contra h
  exact hz (kk_off (by simpa using (not_le.1 fun h' => h (mem_closedBall_zero_iff.2 h')).le))

theorem ss_integrable : Integrable ss := ss_contDiff.continuous.integrable_of_hasCompactSupport ss_compact

/-- The parametrix inverts the Laplacian up to the smooth kernel. -/
theorem kk_identity (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∫ z, kk z * Δ g z = g 0 - ∫ z, ss z * g z := by
  have hpi := Real.pi_pos
  have h1 := integral_log_mul_laplacian hg hc
  have h2 := green rest_contDiff hg hc
  have hL := contDiff_lap hg
  have i1 : Integrable fun z : ℂ => Real.log ‖z‖ * Δ g z :=
    (locallyIntegrable_log_norm.integrable_smul_right_of_hasCompactSupport hL.continuous (lap_compact hc))
  have i2 := integrable_mul_compact rest_contDiff.continuous hL.continuous (lap_compact hc)
  have e1 : ∀ z, kk z * Δ g z =
      (2 * Real.pi)⁻¹ * (Real.log ‖z‖ * Δ g z) + (4 * Real.pi)⁻¹ * (rest z * Δ g z) := fun z => by
    rw [kk_eq]; ring
  have e2 : ∀ z, ss z * g z = -(4 * Real.pi)⁻¹ * (Δ rest z * g z) := fun z => by rw [ss]; ring
  simp only [e1, e2]
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, h1, h2]
  field_simp
  ring

end Plane

/-! ### Local regularity -/

section Regular

open scoped Convolution

variable {a F k ψ : ℂ → ℝ}

/-- The convolution of two functions. -/
def conv (k ψ : ℂ → ℝ) : ℂ → ℝ := k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ

theorem conv_apply (k ψ : ℂ → ℝ) (w : ℂ) : conv k ψ w = ∫ v, k v * ψ (w - v) := rfl

theorem conv_apply' (k ψ : ℂ → ℝ) (w : ℂ) : conv k ψ w = ∫ ζ, ψ ζ * k (w - ζ) := by
  rw [conv_apply, ← integral_sub_left_eq_self (fun v => k v * ψ (w - v)) volume w]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  simp only [sub_sub_cancel]
  ring

theorem conv_contDiff (hk : LocallyIntegrable k) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ContDiff ℝ ∞ (conv k ψ) :=
  hc.contDiff_convolution_right (n := ⊤) _ hk hψ

theorem fderiv_conv (hk : LocallyIntegrable k) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (z v : ℂ) :
    fderiv ℝ (conv k ψ) z v = conv k (fun w => fderiv ℝ ψ w v) z := by
  have h := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hk (hψ.of_le (by simp)) z
  unfold conv
  rw [h.fderiv]
  exact convolution_precompR_apply _ hk (hc.fderiv ℝ) (hψ.continuous_fderiv (by simp)) z v

theorem conv_integrand (hk : LocallyIntegrable k) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (z : ℂ) :
    Integrable fun w => k w * ψ (z - w) :=
  hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hk hψ z

theorem lap_conv (hk : LocallyIntegrable k) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (z : ℂ) :
    Δ (conv k ψ) z = conv k (Δ ψ) z := by
  have hc1 (v : ℂ) : HasCompactSupport (fun w => fderiv ℝ ψ w v) := hc.fderiv_apply ℝ v
  have hc2 (v : ℂ) : HasCompactSupport (fun w => fderiv ℝ (fun w => fderiv ℝ ψ w v) w v) :=
    (hc1 v).fderiv_apply ℝ v
  have h1 (v : ℂ) : fderiv ℝ (fun w => fderiv ℝ (conv k ψ) w v) z v =
      conv k (fun w => fderiv ℝ (fun w => fderiv ℝ ψ w v) w v) z := by
    rw [funext fun w => fderiv_conv hk hψ hc w v, fderiv_conv hk (contDiff_dir hψ v) (hc1 v)]
  rw [second_eq (conv_contDiff hk hψ hc), h1, h1, conv_apply, conv_apply, conv_apply,
    ← integral_add (conv_integrand hk (contDiff_dir (contDiff_dir hψ 1) 1).continuous (hc2 1) z)
      (conv_integrand hk (contDiff_dir (contDiff_dir hψ I) I).continuous (hc2 I) z)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only
  rw [second_eq hψ, mul_add]

theorem lap_reflect (hψ : ContDiff ℝ ∞ ψ) (w v : ℂ) : Δ (fun v => ψ (w - v)) v = Δ ψ (w - v) := by
  have h1 := laplacian_comp_hol (f := ψ) (φ := fun v => w - v) (z := v)
    (hψ.contDiffAt.of_le (by simp)) (by fun_prop)
  have h2 : deriv (fun v => w - v) v = -1 := by simp
  rw [h2] at h1
  simpa using h1

/-- The parametrix solves the Poisson equation up to a smooth kernel. -/
theorem lap_conv_kk (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (w : ℂ) :
    Δ (conv kk ψ) w = ψ w - conv ss ψ w := by
  rw [lap_conv kk_locInt hψ hc, conv_apply, conv_apply]
  have h1 : ContDiff ℝ ∞ fun v => ψ (w - v) := hψ.comp (contDiff_const.sub contDiff_id)
  have h2 : HasCompactSupport fun v => ψ (w - v) := hc.comp_homeomorph (Homeomorph.subLeft w)
  have h3 := kk_identity h1 h2
  simp only [lap_reflect hψ, sub_zero] at h3
  exact h3

theorem conv_kk_off (hs : tsupport ψ ⊆ Metric.ball 0 1) : tsupport (conv kk ψ) ⊆ Metric.closedBall 0 2 := by
  refine closure_minimal (fun w hw => ?_) Metric.isClosed_closedBall
  by_contra h
  refine hw ?_
  rw [mem_closedBall_zero_iff, not_le] at h
  rw [conv_apply]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun v => ?_)
  rcases le_or_gt 1 ‖v‖ with h1 | h1
  · simp [kk_off h1]
  · have h2 : w - v ∉ tsupport ψ := fun h3 => by
      have h4 := mem_ball_zero_iff.1 (hs h3)
      have h5 := norm_sub_norm_le w v
      linarith
    simp [image_eq_zero_of_notMem_tsupport h2]

theorem fub (hi : Integrable (fun p : ℂ × ℂ => a p.1 * (ψ p.2 * k (p.1 - p.2))) (volume.prod volume)) :
    ∫ w, a w * conv k ψ w = ∫ ζ, ψ ζ * ∫ w, a w * k (w - ζ) := by
  have h1 : ∀ w, a w * conv k ψ w = ∫ ζ, a w * (ψ ζ * k (w - ζ)) := fun w => by
    rw [conv_apply', integral_const_mul]
  have h2 : ∀ ζ, ψ ζ * ∫ w, a w * k (w - ζ) = ∫ w, a w * (ψ ζ * k (w - ζ)) := fun ζ => by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => by simp only; ring)
  simp only [h1, h2]
  exact integral_integral_swap hi

theorem fub_ss (ha : Integrable a) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun p : ℂ × ℂ => a p.1 * (ψ p.2 * ss (p.1 - p.2))) (volume.prod volume) := by
  obtain ⟨M, hM⟩ := ss_compact.exists_bound_of_continuous ss_contDiff.continuous
  have h0 : Integrable ψ := hψ.integrable_of_hasCompactSupport hc
  have h1 := ha.mul_prod h0
  have h2 : Continuous fun p : ℂ × ℂ => ss (p.1 - p.2) := ss_contDiff.continuous.comp (by fun_prop)
  refine (h1.mul_bdd h2.aestronglyMeasurable (Filter.Eventually.of_forall fun p => hM _)).congr
    (Filter.Eventually.of_forall fun p => ?_)
  simp only
  ring

theorem fub_kk (hF : Continuous F) (hFc : HasCompactSupport F) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun p : ℂ × ℂ => F p.1 * (ψ p.2 * kk (p.1 - p.2))) (volume.prod volume) := by
  obtain ⟨M, hM⟩ := hFc.exists_bound_of_continuous hF
  have h1 : Integrable (fun p : ℂ × ℂ => ψ p.2 * kk (p.1 - p.2)) (volume.prod volume) :=
    (hψ.integrable_of_hasCompactSupport hc).convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) kk_integrable
  have h2 : Continuous fun p : ℂ × ℂ => F p.1 := hF.comp continuous_fst
  exact h1.bdd_mul h2.aestronglyMeasurable (Filter.Eventually.of_forall fun p => hM _)

/-- The smooth representative of a weak solution of `Δ a = F`. -/
def pot (a F : ℂ → ℝ) (ζ : ℂ) : ℝ := (∫ w, a w * ss (w - ζ)) + ∫ w, F w * kk (w - ζ)

theorem kk_neg (z : ℂ) : kk (-z) = kk z := by rw [kk, kk, PointWeight.logProf, PointWeight.logProf, norm_neg]

theorem pot_contDiff (ha : Integrable a) (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    ContDiff ℝ ∞ (pot a F) := by
  have h1 : pot a F = fun ζ => conv a (fun x => ss (-x)) ζ + conv kk F ζ := by
    funext ζ
    rw [conv_apply, conv_apply', pot]
    simp only [neg_sub]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only
    rw [← kk_neg, neg_sub]
  rw [h1]
  exact (conv_contDiff ha.locallyIntegrable (ss_contDiff.comp contDiff_neg)
    (ss_compact.comp_homeomorph (Homeomorph.neg ℂ))).add (conv_contDiff kk_locInt hF hFc)

/-- The representative is bounded by the integral of the weak solution and the supremum of the right hand side. -/
theorem exists_pot_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ a F : ℂ → ℝ, Integrable a → ∀ η : ℝ, (∀ z, |F z| ≤ η) → ∀ ζ,
    |pot a F ζ| ≤ M * ((∫ z, |a z|) + η) := by
  obtain ⟨M, hM⟩ := ss_compact.exists_bound_of_continuous ss_contDiff.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hJ : 0 ≤ ∫ z, |kk z| := integral_nonneg fun _ => abs_nonneg _
  refine ⟨M + ∫ z, |kk z|, by positivity, fun a F ha η hη ζ => ?_⟩
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη 0)
  have hA : 0 ≤ ∫ z, |a z| := integral_nonneg fun _ => abs_nonneg _
  have h1 : |∫ w, a w * ss (w - ζ)| ≤ (∫ z, |a z|) * M := by
    rw [← Real.norm_eq_abs, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (ha.abs.mul_const M) (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have h2 : |∫ w, F w * kk (w - ζ)| ≤ η * ∫ z, |kk z| := by
    rw [← integral_sub_right_eq_self (fun z => |kk z|) ζ, ← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((kk_integrable.abs.comp_sub_right ζ).const_mul η)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hη _) (norm_nonneg _)
  have h3 := abs_add_le (∫ w, a w * ss (w - ζ)) (∫ w, F w * kk (w - ζ))
  rw [pot]
  nlinarith [mul_nonneg hA hJ, mul_nonneg hM0 hη0]

/-- **Regularity**: a weak solution on the disc of radius two is smooth on the unit disc. -/
theorem weak_ae (ha : Integrable a) (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    (hw : ∀ Ψ : ℂ → ℝ, ContDiff ℝ ∞ Ψ → tsupport Ψ ⊆ Metric.closedBall 0 2 →
      ∫ z, a z * Δ Ψ z = ∫ z, F z * Ψ z) :
    ∀ᵐ z, z ∈ Metric.ball (0 : ℂ) 1 → a z = pot a F z := by
  have hU := pot_contDiff ha hF hFc
  have key := Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero (U := Metric.ball (0 : ℂ) 1)
    (μ := volume) (f := fun z => a z - pot a F z)
    ((ha.locallyIntegrable.sub hU.continuous.locallyIntegrable).locallyIntegrableOn _) ?_
  · filter_upwards [key] with z hz hzb using sub_eq_zero.1 (hz hzb)
  intro ψ hψ hc hs
  have h1 := hw (conv kk ψ) (conv_contDiff kk_locInt hψ hc) (conv_kk_off hs)
  have hcc : Continuous (conv ss ψ) := (conv_contDiff ss_contDiff.continuous.locallyIntegrable hψ hc).continuous
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hψ.continuous
  have i1 : Integrable fun z => a z * ψ z :=
    ha.mul_bdd hψ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hM)
  have i2 : Integrable fun z => a z * conv ss ψ z := by
    obtain ⟨M', hM'⟩ := (HasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ) ss_compact
      hc).exists_bound_of_continuous hcc
    exact ha.mul_bdd hcc.aestronglyMeasurable (Filter.Eventually.of_forall hM')
  simp only [lap_conv_kk hψ hc, mul_sub] at h1
  rw [integral_sub i1 i2, fub (fub_ss ha hψ.continuous hc), fub (fub_kk hF.continuous hFc hψ.continuous hc)] at h1
  have i3 : Integrable fun z => ψ z * pot a F z :=
    (hψ.continuous.mul hU.continuous).integrable_of_hasCompactSupport hc.mul_right
  have h2 : ∀ z, ψ z • (a z - pot a F z) = a z * ψ z - ψ z * pot a F z := fun z => by
    rw [smul_eq_mul]; ring
  simp only [h2]
  rw [integral_sub i1 i3]
  have i4 : Integrable fun ζ => ψ ζ * ∫ w, a w * ss (w - ζ) := by
    have h3 := (fub_ss ha hψ.continuous hc).integral_prod_right
    refine h3.congr (Filter.Eventually.of_forall fun ζ => ?_)
    simp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => by simp only; ring)
  have i5 : Integrable fun ζ => ψ ζ * ∫ w, F w * kk (w - ζ) := by
    have h3 := (fub_kk hF.continuous hFc hψ.continuous hc).integral_prod_right
    refine h3.congr (Filter.Eventually.of_forall fun ζ => ?_)
    simp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => by simp only; ring)
  have h4 : ∫ z, ψ z * pot a F z = (∫ ζ, ψ ζ * ∫ w, a w * ss (w - ζ)) + ∫ ζ, ψ ζ * ∫ w, F w * kk (w - ζ) := by
    rw [← integral_add i4 i5]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ζ => by simp only [pot]; ring)
  rw [h4]
  linarith

/-- The smooth representative solves the equation on the unit disc. -/
theorem weak_lap (ha : Integrable a) (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    (hw : ∀ Ψ : ℂ → ℝ, ContDiff ℝ ∞ Ψ → tsupport Ψ ⊆ Metric.closedBall 0 2 →
      ∫ z, a z * Δ Ψ z = ∫ z, F z * Ψ z) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : Δ (pot a F) z = F z := by
  have hU := pot_contDiff ha hF hFc
  have hae := weak_ae ha hF hFc hw
  have hL := (contDiff_lap hU).continuous
  have key := Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero (U := Metric.ball (0 : ℂ) 1)
    (μ := volume) (f := fun z => Δ (pot a F) z - F z)
    ((hL.sub hF.continuous).locallyIntegrable.locallyIntegrableOn _) ?_
  · have h1 : (fun z => Δ (pot a F) z - F z) =ᵐ[volume.restrict (Metric.ball (0 : ℂ) 1)] fun _ => 0 :=
      (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 key
    have h2 := Measure.eqOn_open_of_ae_eq h1 Metric.isOpen_ball (hL.sub hF.continuous).continuousOn
      continuousOn_const
    exact sub_eq_zero.1 (h2 hz)
  intro ψ hψ hc hs
  have h1 := hw ψ hψ (hs.trans (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))))
  have h2 : ∫ z, a z * Δ ψ z = ∫ z, pot a F z * Δ ψ z := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    by_cases h : z ∈ tsupport ψ
    · rw [hz (hs h)]
    · rw [lap_off h, mul_zero, mul_zero]
  rw [h2, green hU hψ hc] at h1
  have h3 : ∀ z, ψ z • (Δ (pot a F) z - F z) = Δ (pot a F) z * ψ z - F z * ψ z := fun z => by
    rw [smul_eq_mul]; ring
  simp only [h3]
  rw [integral_sub (integrable_mul_compact hL hψ.continuous hc)
    (integrable_mul_compact hF.continuous hψ.continuous hc), h1, sub_self]

end Regular

/-! ### The Poincaré inequality on a square -/

section Square

theorem sq_integral_le {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν] {φ : α → ℝ}
    (h1 : Integrable φ ν) (h2 : Integrable (fun x => φ x ^ 2) ν) :
    (∫ x, φ x ∂ν) ^ 2 ≤ ν.real univ * ∫ x, φ x ^ 2 ∂ν := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  have : NeZero ν := ⟨hν⟩
  set V := ν.real univ with hV
  set K := ∫ x, φ x ∂ν with hK
  have hV0 : 0 < V := measureReal_univ_pos
  have h3 : 0 ≤ ∫ x, (V * φ x - K) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  have h4 : ∀ x, (V * φ x - K) ^ 2 = (V ^ 2 * φ x ^ 2 - 2 * V * K * φ x) + K ^ 2 := fun x => by ring
  have i1 : Integrable (fun x => V ^ 2 * φ x ^ 2) ν := h2.const_mul _
  have i2 : Integrable (fun x => 2 * V * K * φ x) ν := h1.const_mul _
  have i3 : Integrable (fun x => V ^ 2 * φ x ^ 2 - 2 * V * K * φ x) ν := i1.sub i2
  simp only [h4] at h3
  rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul, integral_const_mul, integral_const,
    smul_eq_mul, ← hV, ← hK] at h3
  have h5 : 0 ≤ V * (V * ∫ x, φ x ^ 2 ∂ν - K ^ 2) := by linarith
  linarith [nonneg_of_mul_nonneg_right h5 hV0]

/-- The increment of a function on `[-1, 1]` is bounded by the square integral of the derivative. -/
theorem one_dim {p p' : ℝ → ℝ} (hp : ∀ t, HasDerivAt p (p' t) t) (hc : Continuous p') {x x' : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hx' : x' ∈ Icc (-1 : ℝ) 1) :
    (p x - p x') ^ 2 ≤ 2 * ∫ s in (-1 : ℝ)..1, p' s ^ 2 := by
  wlog h : x' ≤ x generalizing x x'
  · rw [sub_sq_comm]; exact this hx' hx (not_le.1 h).le
  have h1 : p x - p x' = ∫ s in Ioc x' x, p' s := by
    rw [← intervalIntegral.integral_of_le h, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hp t)
      (hc.intervalIntegrable _ _)]
  have hc2 : Continuous fun s => p' s ^ 2 := hc.pow 2
  have h2 := sq_integral_le (ν := volume.restrict (Ioc x' x)) (hc.integrableOn_Ioc) (hc2.integrableOn_Ioc)
  have h3 : ∫ s in Ioc x' x, p' s ^ 2 ≤ ∫ s in Ioc (-1 : ℝ) 1, p' s ^ 2 :=
    setIntegral_mono_set hc2.integrableOn_Ioc (Filter.Eventually.of_forall fun s => sq_nonneg _)
      (Filter.Eventually.of_forall (Ioc_subset_Ioc hx'.1 hx.2))
  have h4 : (volume.restrict (Ioc x' x)).real univ ≤ 2 := by
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le h]
    linarith [hx.2, hx'.1]
  have h5 : 0 ≤ ∫ s in Ioc x' x, p' s ^ 2 := integral_nonneg fun s => sq_nonneg _
  rw [h1, intervalIntegral.integral_of_le (by norm_num)]
  calc _ ≤ _ := h2
    _ ≤ 2 * ∫ s in Ioc x' x, p' s ^ 2 := mul_le_mul_of_nonneg_right h4 h5
    _ ≤ _ := by linarith

/-- The closed square with centre zero and side two. -/
def qq : Set ℂ := Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1

theorem qq_measurable : MeasurableSet qq := (isClosed_Icc.reProdIm isClosed_Icc).measurableSet

theorem integral_qq {f : ℂ → ℝ} (hf : Continuous f) :
    ∫ z in qq, f z = ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, f (x + y * I) := by
  have h1 := Complex.volume_preserving_equiv_real_prod.symm
  have h2 := h1.setIntegral_preimage_emb measurableEquivRealProd.symm.measurableEmbedding f qq
  have h3 : measurableEquivRealProd.symm ⁻¹' qq = Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    ext p
    simp [qq, mem_reProdIm, measurableEquivRealProd, -Icc_prod_Icc]
  have h4 : ∀ p : ℝ × ℝ, f (measurableEquivRealProd.symm p) = f (p.1 + p.2 * I) := fun p => by
    congr 1
    apply Complex.ext <;> simp [measurableEquivRealProd]
  have h5 : Continuous fun p : ℝ × ℝ => f (p.1 + p.2 * I) := hf.comp (by fun_prop)
  rw [← h2, h3]
  simp only [h4]
  rw [Measure.volume_eq_prod, setIntegral_prod _
    (h5.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
  simp only [intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num), integral_Icc_eq_integral_Ioc]

theorem qq_sub : qq ⊆ Metric.ball 0 2 := by
  intro z hz
  rw [qq, mem_reProdIm, mem_Icc, mem_Icc] at hz
  rw [mem_ball_zero_iff]
  have h1 : ‖z‖ ^ 2 < 2 ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h1

theorem sub_qq : Metric.ball (0 : ℂ) 1 ⊆ qq := by
  intro z hz
  have hz := (mem_ball_zero_iff.1 hz).le
  rw [qq, mem_reProdIm, mem_Icc, mem_Icc, ← abs_le, ← abs_le]
  exact ⟨(abs_re_le_norm z).trans hz, (abs_im_le_norm z).trans hz⟩

/-- **The Poincaré inequality** between two concentric discs. -/
theorem ball_poincare {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) : ∃ m : ℝ, ∫ z in Metric.ball (0 : ℂ) 1, (g z - m) ^ 2 ≤
    8 * ∫ z in Metric.ball (0 : ℂ) 2, (fderiv ℝ g z 1 ^ 2 + fderiv ℝ g z I ^ 2) := by
  have c1 := (contDiff_dir hg 1).continuous
  have cI := (contDiff_dir hg I).continuous
  have hd (z : ℂ) : HasFDerivAt g (fderiv ℝ g z) z := (hg.differentiable (by simp) z).hasFDerivAt
  have d1 (y t : ℝ) : HasDerivAt (fun t : ℝ => g (t + y * I)) (fderiv ℝ g (t + y * I) 1) t :=
    (hd _).comp_hasDerivAt t ((ofRealCLM.hasDerivAt (x := t)).add_const _)
  have dI (x t : ℝ) : HasDerivAt (fun t : ℝ => g (x + t * I)) (fderiv ℝ g (x + t * I) I) t := by
    refine (hd _).comp_hasDerivAt t ?_
    simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (x : ℂ)
  have k1 : Continuous fun p : ℝ × ℝ => fderiv ℝ g (p.1 + p.2 * I) 1 ^ 2 :=
    (c1.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + p.2 * I : ℂ))).pow 2
  have kI : Continuous fun p : ℝ × ℝ => fderiv ℝ g (p.1 + p.2 * I) I ^ 2 :=
    (cI.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + p.2 * I : ℂ))).pow 2
  set P : ℝ → ℝ := fun y => ∫ s in (-1 : ℝ)..1, fderiv ℝ g (s + y * I) 1 ^ 2 with hP
  set Q : ℝ → ℝ := fun x => ∫ s in (-1 : ℝ)..1, fderiv ℝ g (x + s * I) I ^ 2 with hQ
  have cP : Continuous P := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y s : ℝ => fderiv ℝ g (s + y * I) 1 ^ 2) (k1.comp continuous_swap) _ _
  have cQ : Continuous Q := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x s : ℝ => fderiv ℝ g (x + s * I) I ^ 2) kI _ _
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (show (-1 : ℝ) ≤ 1 by norm_num))
    cQ.continuousOn
  have hQ0 : 2 * Q x₀ ≤ ∫ x in (-1 : ℝ)..1, Q x := by
    have h1 := intervalIntegral.integral_mono_on (a := (-1 : ℝ)) (b := 1) (by norm_num)
      (μ := volume) (f := fun _ => Q x₀) (g := Q) intervalIntegrable_const (cQ.intervalIntegrable _ _)
      fun x hx => hmin hx
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  set m := g (x₀ + (0 : ℝ) * I) with hm
  have hpt : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, (g (x + y * I) - m) ^ 2 ≤ 4 * P y + 4 * Q x₀ := by
    intro x hx y hy
    have e1 := one_dim (d1 y) (c1.comp (by fun_prop)) hx hx₀
    have e2 := one_dim (dI x₀) (cI.comp (by fun_prop)) hy (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
    change _ ≤ 2 * P y at e1
    change _ ≤ 2 * Q x₀ at e2
    rw [← hm] at e2
    nlinarith [sq_nonneg ((g (x + y * I) - g (x₀ + y * I)) - (g (x₀ + y * I) - m))]
  have cg : Continuous fun z => (g z - m) ^ 2 := (hg.continuous.sub continuous_const).pow 2
  have cG : Continuous fun z => fderiv ℝ g z 1 ^ 2 + fderiv ℝ g z I ^ 2 := (c1.pow 2).add (cI.pow 2)
  have hsum : ∫ z in qq, (fderiv ℝ g z 1 ^ 2 + fderiv ℝ g z I ^ 2) =
      (∫ y in (-1 : ℝ)..1, P y) + ∫ x in (-1 : ℝ)..1, Q x := by
    have i1 : IntegrableOn (fun z => fderiv ℝ g z 1 ^ 2) qq :=
      (c1.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)
    have i2 : IntegrableOn (fun z => fderiv ℝ g z I ^ 2) qq :=
      (cI.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)
    rw [integral_add i1 i2, integral_qq (f := fun z => fderiv ℝ g z 1 ^ 2) (c1.pow 2),
      integral_qq (f := fun z => fderiv ℝ g z I ^ 2) (cI.pow 2),
      intervalIntegral_intervalIntegral_swap]
    exact (k1.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hmain : ∫ z in qq, (g z - m) ^ 2 ≤ 8 * ∫ z in qq, (fderiv ℝ g z 1 ^ 2 + fderiv ℝ g z I ^ 2) := by
    have cg2 : Continuous fun p : ℝ × ℝ => (g (p.1 + p.2 * I) - m) ^ 2 := cg.comp (by fun_prop)
    have h1 : ∀ x ∈ Icc (-1 : ℝ) 1, ∫ y in (-1 : ℝ)..1, (g (x + y * I) - m) ^ 2 ≤
        4 * (∫ y in (-1 : ℝ)..1, P y) + 8 * Q x₀ := by
      intro x hx
      have h2 := intervalIntegral.integral_mono_on (a := (-1 : ℝ)) (b := 1) (μ := volume) (by norm_num)
        (f := fun y => (g (x + y * I) - m) ^ 2) (g := fun y => 4 * P y + 4 * Q x₀)
        ((cg.comp (by fun_prop : Continuous fun y : ℝ => (x + y * I : ℂ))).intervalIntegrable _ _)
        (((continuous_const.mul cP).add continuous_const).intervalIntegrable _ _)
        fun y hy => hpt x hx y hy
      have i1 : IntervalIntegrable (fun y => 4 * P y) volume (-1) 1 :=
        (continuous_const.mul cP).intervalIntegrable _ _
      rw [intervalIntegral.integral_add i1 intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        smul_eq_mul] at h2
      refine h2.trans (le_of_eq ?_)
      ring
    have h3 := intervalIntegral.integral_mono_on (a := (-1 : ℝ)) (b := 1) (μ := volume) (by norm_num)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y : ℝ => (g (x + y * I) - m) ^ 2) cg2 (-1) 1).intervalIntegrable _ _)
      (intervalIntegrable_const (c := 4 * (∫ y in (-1 : ℝ)..1, P y) + 8 * Q x₀)) h1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h3
    rw [integral_qq cg, hsum]
    linarith
  refine ⟨m, ?_⟩
  have h1 : ∫ z in Metric.ball (0 : ℂ) 1, (g z - m) ^ 2 ≤ ∫ z in qq, (g z - m) ^ 2 :=
    setIntegral_mono_set (cg.continuousOn.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc))
      (Filter.Eventually.of_forall fun s => sq_nonneg _) (Filter.Eventually.of_forall sub_qq)
  have h2 : ∫ z in qq, (fderiv ℝ g z 1 ^ 2 + fderiv ℝ g z I ^ 2) ≤
      ∫ z in Metric.ball (0 : ℂ) 2, (fderiv ℝ g z 1 ^ 2 + fderiv ℝ g z I ^ 2) :=
    setIntegral_mono_set ((cG.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set
        Metric.ball_subset_closedBall)
      (Filter.Eventually.of_forall fun s => by positivity) (Filter.Eventually.of_forall qq_sub)
  linarith

end Square

/-! ### The Hahn-Banach step -/

/-- If `‖i v‖ ≤ C ‖T v‖` for all `v`, then the adjoint equation `T* w = i* F` has a solution, with a bound. -/
theorem hilbert {V H : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (i T : V →ₗ[ℝ] H) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ v, ‖i v‖ ≤ C * ‖T v‖) (F : H) :
    ∃ w : H, ‖w‖ ≤ C * ‖F‖ ∧ ∀ v, ⟪w, T v⟫_ℝ = ⟪F, i v⟫_ℝ := by
  let φ : V →ₗ[ℝ] ℝ := (innerSL ℝ F).toLinearMap ∘ₗ i
  have hφ : ∀ v, φ v = ⟪F, i v⟫_ℝ := fun v => rfl
  have hk : LinearMap.ker T ≤ LinearMap.ker φ := by
    intro v hv
    have h1 := hb v
    rw [LinearMap.mem_ker.1 hv, norm_zero, mul_zero] at h1
    rw [LinearMap.mem_ker, hφ, norm_le_zero_iff.1 h1, inner_zero_right]
  let ψ : LinearMap.range T →ₗ[ℝ] ℝ := ((LinearMap.ker T).liftQ φ hk) ∘ₗ T.quotKerEquivRange.symm.toLinearMap
  have hψ : ∀ v, ψ ⟨T v, LinearMap.mem_range_self T v⟩ = ⟪F, i v⟫_ℝ := by
    intro v
    change (LinearMap.ker T).liftQ φ hk (T.quotKerEquivRange.symm ⟨T v, _⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hbd : ∀ y, ‖ψ y‖ ≤ (C * ‖F‖) * ‖y‖ := by
    rintro ⟨_, v, rfl⟩
    rw [hψ v]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖F‖ * ‖i v‖ ≤ ‖F‖ * (C * ‖T v‖) := mul_le_mul_of_nonneg_left (hb v) (norm_nonneg _)
      _ = (C * ‖F‖) * ‖T v‖ := by ring
  obtain ⟨g, hg, hn⟩ := exists_extension_norm_eq (LinearMap.range T) (ψ.mkContinuous _ hbd)
  refine ⟨(InnerProductSpace.toDual ℝ H).symm g, ?_, fun v => ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hn]
    exact LinearMap.mkContinuous_norm_le _ (by positivity) _
  · rw [InnerProductSpace.toDual_symm_apply]
    exact (hg ⟨T v, LinearMap.mem_range_self T v⟩).trans (hψ v)

/-! ### The Laplacian of the metric -/

section Surf

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The Laplacian of the metric. -/
def Lap (h : SurfMetric X) (u : X → ℝ) (x : X) : ℝ :=
  Δ (fun ζ => u ((chartAt ℂ x).symm ζ)) (chartAt ℂ x x) / h.dens (chartAt ℂ x) (chartAt ℂ x x)

variable [IsManifold 𝓘(ℂ) ω X] {h : SurfMetric X} {c : OpenPartialHomeomorph X ℂ} {u v : X → ℝ} {x : X}

theorem Lap_chart (hu : SmoothFun u) (hc : HolChart c) (hx : x ∈ c.source) :
    Lap h u x = Δ (fun ζ => u (c.symm ζ)) (c x) / h.dens c (c x) := by
  have hx0 := mem_chart_source ℂ x
  have hc0 := holChart_chartAt (X := X) x
  have hne := norm_ne_zero_iff.2 (deriv_trans_ne h hc0 hc hx0 hx)
  have hd := (h.pos c hc _ (c.map_source hx)).ne'
  rw [Lap, laplacian_change hu hc0 hc hx0 hx, h.change _ c hc0 hc x ⟨hx0, hx⟩]
  field_simp

theorem Lap_smooth (hu : SmoothFun u) : SmoothFun (Lap h u) := by
  intro c hc
  refine ((contDiffOn_laplacian c.open_target (hu c hc)).div (h.smooth c hc)
    fun z hz => (h.pos c hc z hz).ne').congr fun z hz => ?_
  rw [Lap_chart hu hc (c.map_target hz), c.right_inv hz]
  rfl

theorem contDiffAt_two (hu : SmoothFun u) (x : X) :
    ContDiffAt ℝ 2 (fun ζ => u ((chartAt ℂ x).symm ζ)) (chartAt ℂ x x) :=
  (hu.contDiffAt (holChart_chartAt x) ((chartAt ℂ x).map_source (mem_chart_source ℂ x))).of_le (by simp)

theorem Lap_add (hu : SmoothFun u) (hv : SmoothFun v) (x : X) :
    Lap h (fun x => u x + v x) x = Lap h u x + Lap h v x := by
  rw [Lap, Lap, Lap, ← add_div]
  exact congrArg (· / _) (ContDiffAt.laplacian_add (contDiffAt_two hu x) (contDiffAt_two hv x))

theorem Lap_smul (hu : SmoothFun u) (t : ℝ) (x : X) : Lap h (fun x => t * u x) x = t * Lap h u x := by
  rw [Lap, Lap, mul_div_assoc']
  exact congrArg (· / _) (InnerProductSpace.laplacian_smul t (contDiffAt_two hu x))

omit [IsManifold 𝓘(ℂ) ω X] in
theorem Lap_const (t : ℝ) (x : X) : Lap h (fun _ => t) x = 0 := by
  rw [Lap, PointWeight.laplacian_const_real, zero_div]

omit [IsManifold 𝓘(ℂ) ω X] in
theorem smooth_const (t : ℝ) : SmoothFun fun _ : X => t := fun _ _ => contDiffOn_const

theorem Lap_sum {ι : Type*} {F : ι → X → ℝ} (s : Finset ι) (hF : ∀ i, SmoothFun (F i)) (x : X) :
    Lap h (fun x => ∑ i ∈ s, F i x) x = ∑ i ∈ s, Lap h (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Lap_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [Lap_add (hF i) (TwoForm.smooth_sum fun j _ => hF j), ih]

omit [IsManifold 𝓘(ℂ) ω X] in
theorem Lap_congr {v : X → ℝ} (huv : u =ᶠ[𝓝 x] v) : Lap h u x = Lap h v x := by
  have h1 : (fun ζ => u ((chartAt ℂ x).symm ζ)) =ᶠ[𝓝 (chartAt ℂ x x)] fun ζ => v ((chartAt ℂ x).symm ζ) := by
    have h2 := (chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source (mem_chart_source ℂ x))
    rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at h2
    exact h2.eventually huv
  rw [Lap, Lap, (InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds]

omit [IsManifold 𝓘(ℂ) ω X] in
theorem smooth_sq (hu : SmoothFun u) : SmoothFun fun x => u x ^ 2 := fun c hc => (hu c hc).pow 2

/-- The square of the gradient, in terms of the Laplacian. -/
theorem Lap_sq (hu : SmoothFun u) (hc : HolChart c) (hx : x ∈ c.source) :
    Lap h (fun x => u x ^ 2) x / 2 - u x * Lap h u x =
      4 * ‖dbarC (fun ζ => (u (c.symm ζ) : ℂ)) (c x)‖ ^ 2 / h.dens c (c x) := by
  have hd := (h.pos c hc _ (c.map_source hx)).ne'
  have hG : ContDiffAt ℝ 2 (fun ζ => u (c.symm ζ)) (c x) := (hu.contDiffAt hc (c.map_source hx)).of_le (by simp)
  have h1 := laplacian_comp_real (θ := fun s : ℝ => s ^ 2) (G := fun ζ => u (c.symm ζ)) (z := c x)
    (contDiff_id.pow 2).contDiffAt hG
  have h2 : deriv (fun s : ℝ => s ^ 2) = fun s => 2 * s := by funext s; simp
  have h3 : ∀ s : ℝ, deriv (fun s : ℝ => 2 * s) s = 2 := fun s => by simp
  rw [h2, h3, c.left_inv hx] at h1
  rw [Lap_chart (smooth_sq hu) hc hx, Lap_chart hu hc hx, h1]
  field_simp
  ring

section Compact

variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

omit [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X] in
/-- Integrals over a coordinate region, for measurable functions. -/
theorem setInt (hμ : h.IsArea μ) (hc : HolChart c) {B : Set ℂ} (hB : IsOpen B) (hBt : B ⊆ c.target)
    {f : X → ℝ} (hf : Measurable f) :
    ∫ x in c.source ∩ c ⁻¹' B, f x ∂μ = ∫ z in B, h.dens c z * f (c.symm z) := by
  have hcm : AEMeasurable c (μ.restrict c.source) := c.continuousOn.aemeasurable c.open_source.measurableSet
  have hSm : MeasurableSet (c.source ∩ c ⁻¹' B) := (c.isOpen_inter_preimage hB).measurableSet
  have hd : ContinuousOn (h.dens c) B := (h.smooth c hc).continuousOn.mono hBt
  have e1 : (μ.restrict (c.source ∩ c ⁻¹' B)).map c =
      (volume.restrict B).withDensity (fun z => ENNReal.ofReal (h.dens c z)) := by
    have h1 := congrArg (fun ν : Measure ℂ => ν.restrict B) (hμ c hc)
    rwa [Measure.restrict_map_of_aemeasurable hcm hB.measurableSet,
      restrict_withDensity hB.measurableSet, Measure.restrict_restrict hB.measurableSet,
      inter_eq_left.2 hBt, Measure.restrict_restrict' c.open_source.measurableSet, inter_comm] at h1
  have hgm : AEStronglyMeasurable (fun z => f (c.symm z)) (volume.restrict B) :=
    (hf.comp_aemeasurable ((c.continuousOn_symm.mono hBt).aemeasurable hB.measurableSet)).aestronglyMeasurable
  calc ∫ x in c.source ∩ c ⁻¹' B, f x ∂μ
      = ∫ x in c.source ∩ c ⁻¹' B, (fun z => f (c.symm z)) (c x) ∂μ :=
        setIntegral_congr_fun hSm fun x hx => by simp only [c.left_inv hx.1]
    _ = ∫ z, f (c.symm z) ∂((μ.restrict (c.source ∩ c ⁻¹' B)).map c) := by
        have h2 : AEStronglyMeasurable (fun z => f (c.symm z)) ((μ.restrict (c.source ∩ c ⁻¹' B)).map c) := by
          rw [e1]; exact hgm.mono_ac (withDensity_absolutelyContinuous _ _)
        exact (integral_map (μ := μ.restrict (c.source ∩ c ⁻¹' B)) (φ := c) (f := fun z => f (c.symm z))
          (hcm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)) h2).symm
    _ = ∫ z in B, (ENNReal.ofReal (h.dens c z)).toReal • f (c.symm z) := by
        rw [e1]
        exact integral_withDensity_eq_integral_toReal_smul₀ (hd.aemeasurable hB.measurableSet).ennreal_ofReal
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _
    _ = _ := setIntegral_congr_fun hB.measurableSet fun z hz => by
        simp only [smul_eq_mul]
        rw [ENNReal.toReal_ofReal (h.pos c hc z (hBt hz)).le]

/-- The cutoff: one on the disc of radius two, zero off the disc of radius `5/2`. -/
def bump : ContDiffBump (0 : ℂ) := ⟨2, 5 / 2, by norm_num, by norm_num⟩

theorem bump_one {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 2) : bump z = 1 := bump.one_of_mem_closedBall hz

theorem bump_off {z : ℂ} (hz : z ∉ Metric.closedBall (0 : ℂ) (5 / 2)) : bump z = 0 := by
  refine bump.zero_of_le_dist ?_
  rw [Metric.mem_closedBall, not_le] at hz
  exact hz.le

theorem ball_sub : Metric.closedBall (0 : ℂ) (5 / 2) ⊆ Metric.ball 0 3 :=
  Metric.closedBall_subset_ball (by norm_num)

/-- A function on a chart, cut off. -/
def cut (φ : ℂ → ℝ) (z : ℂ) : ℝ := bump z * φ z

theorem cut_off {φ : ℂ → ℝ} {z : ℂ} (hz : z ∉ Metric.closedBall (0 : ℂ) (5 / 2)) : cut φ z = 0 := by
  rw [cut, bump_off hz, zero_mul]

theorem cut_eq {φ : ℂ → ℝ} {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 2) : cut φ z = φ z := by
  rw [cut, bump_one hz, one_mul]

theorem cut_contDiff {φ : ℂ → ℝ} {O : Set ℂ} (hO : IsOpen O) (hφ : ContDiffOn ℝ ∞ φ O)
    (hs : Metric.closedBall (0 : ℂ) 3 ⊆ O) : ContDiff ℝ ∞ (cut φ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ O
  · exact bump.contDiffAt.mul (hφ.contDiffAt (hO.mem_nhds hz))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have h1 : z ∉ Metric.closedBall (0 : ℂ) (5 / 2) :=
      fun h => hz (hs (Metric.ball_subset_closedBall (ball_sub h)))
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h1] with ζ hζ using cut_off hζ

theorem cut_compact (φ : ℂ → ℝ) : HasCompactSupport (cut φ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (5 / 2)) fun _ hz => cut_off hz

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem ext_smooth' (hc : HolChart c) (hs : Metric.closedBall (0 : ℂ) 3 ⊆ c.target) {V : ℂ → ℝ}
    (hV : ContDiff ℝ ∞ V) (hV0 : ∀ z ∉ Metric.closedBall (0 : ℂ) (5 / 2), V z = 0) :
    SmoothFun (LaughlinSurface.ext c V) :=
  ext_smooth hc hV (isCompact_closedBall _ _) ((ball_sub.trans Metric.ball_subset_closedBall).trans hs) hV0

omit [CompactSpace X] in
/-- The Laplacian of a function that is supported in one coordinate disc, tested with a measurable function. -/
theorem integral_Lap_ext (hμ : h.IsArea μ) (hc : HolChart c) (hs : Metric.closedBall (0 : ℂ) 3 ⊆ c.target)
    {V : ℂ → ℝ} (hV : ContDiff ℝ ∞ V) (hV0 : ∀ z ∉ Metric.closedBall (0 : ℂ) (5 / 2), V z = 0)
    {f : X → ℝ} (hf : Measurable f) :
    ∫ x, f x * Lap h (LaughlinSurface.ext c V) x ∂μ =
      ∫ z in Metric.ball (0 : ℂ) 3, f (c.symm z) * Δ V z := by
  have hsm := ext_smooth' hc hs hV hV0
  have hbt : Metric.ball (0 : ℂ) 3 ⊆ c.target := Metric.ball_subset_closedBall.trans hs
  have hL (x : X) (hx : x ∈ c.source) : Lap h (LaughlinSurface.ext c V) x = Δ V (c x) / h.dens c (c x) := by
    rw [Lap_chart hsm hc hx]
    congr 1
    refine (InnerProductSpace.laplacian_congr_nhds ?_).eq_of_nhds
    filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with ζ hζ
    rw [ext_of_mem V (c.map_target hζ), c.right_inv hζ]
  have hVt : tsupport V ⊆ Metric.closedBall (0 : ℂ) (5 / 2) :=
    closure_minimal (fun z hz => by by_contra h; exact hz (hV0 z h)) Metric.isClosed_closedBall
  have hoff : ∀ x ∉ c.source ∩ c ⁻¹' Metric.ball (0 : ℂ) 3, f x * Lap h (LaughlinSurface.ext c V) x = 0 := by
    intro x hx
    by_cases hxc : x ∈ c.source
    · have h1 : c x ∉ tsupport V := fun h' => hx ⟨hxc, ball_sub (hVt h')⟩
      rw [hL x hxc, Poisson.lap_off h1, zero_div, mul_zero]
    · have h1 : LaughlinSurface.ext c V =ᶠ[𝓝 x] fun _ => 0 := by
        refine notMem_tsupport_iff_eventuallyEq.1 fun h' => hxc ?_
        obtain ⟨z, hz, rfl⟩ := TwoForm.tsupport_ext (isCompact_closedBall (0 : ℂ) (5 / 2))
          ((ball_sub.trans Metric.ball_subset_closedBall).trans hs) hV0 h'
        exact c.map_target (hbt (ball_sub hz))
      rw [Lap_congr h1, Lap_const, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
    setInt hμ hc Metric.isOpen_ball hbt (f := fun x => f x * Lap h (LaughlinSurface.ext c V) x)
      (hf.mul (Lap_smooth hsm).continuous.measurable)]
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => ?_
  have hd := (h.pos c hc z (hbt hz)).ne'
  rw [hL _ (c.map_target (hbt hz)), c.right_inv (hbt hz)]
  field_simp

/-- **Green's theorem**: the integral of a Laplacian over the surface is zero. -/
theorem integral_Lap {A : ℝ} (g : BoundedGeom A h μ) (hμ : h.IsArea μ) (hu : SmoothFun u) :
    ∫ x, Lap h u x ∂μ = 0 := by
  have hb (k : g.K) : SmoothFun (LaughlinSurface.ext (g.ch k) bump) :=
    ext_smooth' (g.ch_hol k) (g.disc k) bump.contDiff fun z hz => bump_off hz
  have hb0 (k : g.K) (x : X) : 0 ≤ LaughlinSurface.ext (g.ch k) bump x := by
    unfold LaughlinSurface.ext
    split_ifs
    · exact bump.nonneg
    · exact le_rfl
  set S : X → ℝ := fun x => ∑ k, LaughlinSurface.ext (g.ch k) bump x with hS
  have hSs : SmoothFun S := TwoForm.smooth_sum fun k _ => hb k
  have hSpos : ∀ x, 0 < S x := by
    intro x
    obtain ⟨k, hk, hkx⟩ := g.cover x
    refine Finset.sum_pos' (fun k _ => hb0 k x) ⟨k, Finset.mem_univ _, ?_⟩
    rw [ext_of_mem _ hk, bump_one (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by norm_num)) hkx)]
    exact one_pos
  have hq : SmoothFun fun x => u x / S x := TwoForm.smooth_div hu hSs fun x => (hSpos x).ne'
  set V : g.K → ℂ → ℝ := fun k => cut fun z => u ((g.ch k).symm z) / S ((g.ch k).symm z) with hV
  have hVs (k : g.K) : ContDiff ℝ ∞ (V k) := cut_contDiff (g.ch k).open_target (hq _ (g.ch_hol k)) (g.disc k)
  have hV0 (k : g.K) : ∀ z ∉ Metric.closedBall (0 : ℂ) (5 / 2), V k z = 0 := fun z hz => cut_off hz
  have hE (k : g.K) := ext_smooth' (g.ch_hol k) (g.disc k) (hVs k) (hV0 k)
  have hsum : u = fun x => ∑ k, LaughlinSurface.ext (g.ch k) (V k) x := by
    funext x
    have h1 : ∀ k, LaughlinSurface.ext (g.ch k) (V k) x = LaughlinSurface.ext (g.ch k) bump x * (u x / S x) := by
      intro k
      unfold LaughlinSurface.ext
      split_ifs with hx
      · simp only [hV, cut, (g.ch k).left_inv hx]
      · rw [zero_mul]
    simp only [h1]
    rw [← Finset.sum_mul]
    exact (mul_div_cancel₀ _ (hSpos x).ne').symm
  have h1 : ∀ x, Lap h u x = ∑ k, Lap h (LaughlinSurface.ext (g.ch k) (V k)) x := fun x => by
    conv_lhs => rw [hsum]
    exact Lap_sum _ hE x
  simp only [h1]
  rw [integral_finsetSum _ fun k _ => TwoForm.integrable_smooth h hμ (Lap_smooth (hE k))]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h2 := integral_Lap_ext hμ (g.ch_hol k) (g.disc k) (hVs k) (hV0 k) (f := fun _ => 1) measurable_const
  simp only [one_mul] at h2
  rw [h2, setIntegral_eq_integral_of_forall_compl_eq_zero, integral_lap_eq_zero (hVs k) (cut_compact _)]
  intro z hz
  refine Poisson.lap_off fun h' => hz (ball_sub ?_)
  exact closure_minimal (fun z hz => by by_contra h; exact hz (hV0 k z h)) Metric.isClosed_closedBall h'

/-! ### The Poincaré inequality on the surface -/

/-- The square of the gradient. -/
def grad (h : SurfMetric X) (u : X → ℝ) (x : X) : ℝ := Lap h (fun x => u x ^ 2) x / 2 - u x * Lap h u x

omit [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem grad_nonneg (hu : SmoothFun u) (x : X) : 0 ≤ grad h u x := by
  have hx := mem_chart_source ℂ x
  have hc := holChart_chartAt (X := X) x
  have hd := h.pos _ hc _ ((chartAt ℂ x).map_source hx)
  rw [grad, Lap_sq hu hc hx]
  positivity

omit [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem grad_continuous (hu : SmoothFun u) : Continuous (grad h u) :=
  ((Lap_smooth (smooth_sq hu)).continuous.div_const 2).sub (hu.continuous.mul (Lap_smooth hu).continuous)

theorem integrable_cont (hμ : h.IsArea μ) {f : X → ℝ} (hf : Continuous f) : Integrable f μ := by
  have : IsFiniteMeasure μ := h.finite_area hμ
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The energy is the integral of the function against its Laplacian. -/
theorem integral_grad {A : ℝ} (g : BoundedGeom A h μ) (hμ : h.IsArea μ) (hu : SmoothFun u) :
    ∫ x, grad h u x ∂μ = -∫ x, u x * Lap h u x ∂μ := by
  have i1 : Integrable (fun x => Lap h (fun x => u x ^ 2) x / 2) μ :=
    integrable_cont hμ ((Lap_smooth (smooth_sq hu)).continuous.div_const 2)
  have i2 : Integrable (fun x => u x * Lap h u x) μ :=
    integrable_cont hμ (hu.continuous.mul (Lap_smooth hu).continuous)
  simp only [grad]
  rw [integral_sub i1 i2, integral_div, integral_Lap g hμ (smooth_sq hu)]
  ring

theorem four_dbar {G : ℂ → ℝ} {z : ℂ} (hG : DifferentiableAt ℝ G z) :
    4 * ‖dbarC (fun ζ => (G ζ : ℂ)) z‖ ^ 2 = fderiv ℝ G z 1 ^ 2 + fderiv ℝ G z I ^ 2 := by
  rw [dbarC, TwoForm.fderiv_coe hG, TwoForm.fderiv_coe hG, ← normSq_eq_norm_sq, normSq_apply]
  simp
  ring

/-- The inequality on one coordinate disc. -/
theorem chart_poincare {A : ℝ} (g : BoundedGeom A h μ) (hμ : h.IsArea μ) (k : g.K) (hu : SmoothFun u) :
    ∃ m : ℝ, ∫ x in (g.ch k).source ∩ g.ch k ⁻¹' Metric.ball 0 1, (u x - m) ^ 2 ∂μ ≤
      8 * A * ∫ x, grad h u x ∂μ := by
  set c := g.ch k with hcdef
  have hc : HolChart c := g.ch_hol k
  have hs : Metric.closedBall (0 : ℂ) 3 ⊆ c.target := g.disc k
  have hA : 0 < A := one_pos.trans_le g.A_one
  have b13 : Metric.ball (0 : ℂ) 1 ⊆ Metric.closedBall 0 3 :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have b23 : Metric.ball (0 : ℂ) 2 ⊆ Metric.closedBall 0 3 :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have b12 : Metric.ball (0 : ℂ) 1 ⊆ Metric.closedBall 0 2 :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  set G : ℂ → ℝ := cut fun z => u (c.symm z) with hG
  have hGs : ContDiff ℝ ∞ G := cut_contDiff c.open_target (hu c hc) hs
  obtain ⟨m, hm⟩ := ball_poincare hGs
  refine ⟨m, ?_⟩
  have h1 : ∫ x in c.source ∩ c ⁻¹' Metric.ball 0 1, (u x - m) ^ 2 ∂μ ≤
      A * ∫ z in Metric.ball (0 : ℂ) 1, (G z - m) ^ 2 := by
    rw [setInt hμ hc Metric.isOpen_ball (b13.trans hs) (f := fun x => (u x - m) ^ 2)
      ((hu.continuous.sub continuous_const).pow 2).measurable, ← integral_const_mul]
    have cG : Continuous fun z => (G z - m) ^ 2 := (hGs.continuous.sub continuous_const).pow 2
    have cd : ContinuousOn (fun z => h.dens c z * (u (c.symm z) - m) ^ 2) (Metric.closedBall 0 3) :=
      ((h.smooth c hc).continuousOn.mul (((hu c hc).continuousOn.sub continuousOn_const).pow 2)).mono hs
    refine setIntegral_mono_on ((cd.integrableOn_compact (isCompact_closedBall _ _)).mono_set b13)
      (((continuous_const.mul cG).continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 3)).mono_set b13)
      Metric.isOpen_ball.measurableSet fun z hz => ?_
    rw [hG, cut_eq (b12 hz)]
    exact mul_le_mul_of_nonneg_right (g.dens_upper k z (b13 hz)) (sq_nonneg _)
  have h2 : ∫ z in Metric.ball (0 : ℂ) 2, (fderiv ℝ G z 1 ^ 2 + fderiv ℝ G z I ^ 2) ≤ ∫ x, grad h u x ∂μ := by
    have h3 : ∫ z in Metric.ball (0 : ℂ) 2, (fderiv ℝ G z 1 ^ 2 + fderiv ℝ G z I ^ 2) =
        ∫ x in c.source ∩ c ⁻¹' Metric.ball 0 2, grad h u x ∂μ := by
      rw [setInt hμ hc Metric.isOpen_ball (b23.trans hs) (grad_continuous hu).measurable]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => ?_
      have hzt := hs (b23 hz)
      have hd := (h.pos c hc z hzt).ne'
      have h4 : (fun ζ => (u (c.symm ζ) : ℂ)) =ᶠ[𝓝 z] fun ζ => (G ζ : ℂ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with ζ hζ
        rw [hG, cut_eq (Metric.ball_subset_closedBall hζ)]
      rw [grad, Lap_sq hu hc (c.map_target hzt), c.right_inv hzt, dbarC_congr h4,
        four_dbar (hGs.differentiable (by simp) z)]
      field_simp
    rw [h3]
    exact setIntegral_le_integral (integrable_cont hμ (grad_continuous hu))
      (Filter.Eventually.of_forall fun x => grad_nonneg hu x)
  nlinarith

/-- A set on which every smooth function is close to a constant, up to its energy. -/
def Good (h : SurfMetric X) (μ : Measure X) (W : Set X) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X → ℝ, SmoothFun u → ∃ m : ℝ, ∫ x in W, (u x - m) ^ 2 ∂μ ≤ C * ∫ x, grad h u x ∂μ

/-- Two overlapping good sets have a good union. -/
theorem Good.union (hμ : h.IsArea μ) {W W' : Set X} (hW : IsOpen W) (hW' : IsOpen W') (hne : (W ∩ W').Nonempty)
    (g1 : Good h μ W) (g2 : Good h μ W') : Good h μ (W ∪ W') := by
  have : IsFiniteMeasure μ := h.finite_area hμ
  have := TwoForm.isOpenPos hμ
  obtain ⟨C, hC, H⟩ := g1
  obtain ⟨C', hC', H'⟩ := g2
  set a := μ.real (W ∩ W') with ha
  have ha0 : 0 < a := ENNReal.toReal_pos ((hW.inter hW').measure_ne_zero μ hne) (measure_ne_top _ _)
  set V := μ.real univ with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine ⟨C + 2 * C' + 4 * V / a * (C + C'), by positivity, fun u hu => ?_⟩
  obtain ⟨m, hm⟩ := H u hu
  obtain ⟨m', hm'⟩ := H' u hu
  have hE : 0 ≤ ∫ x, grad h u x ∂μ := integral_nonneg fun x => grad_nonneg hu x
  set E := ∫ x, grad h u x ∂μ with hEdef
  have hi (m : ℝ) : Integrable (fun x => (u x - m) ^ 2) μ :=
    integrable_cont hμ ((hu.continuous.sub continuous_const).pow 2)
  have h0 (m : ℝ) (s : Set X) : 0 ≤ᵐ[μ.restrict s] fun x => (u x - m) ^ 2 :=
    Filter.Eventually.of_forall fun x => sq_nonneg _
  have h1 : a * (m - m') ^ 2 ≤ 2 * (C * E) + 2 * (C' * E) := by
    have e1 : ∫ _ in W ∩ W', (m - m') ^ 2 ∂μ = a * (m - m') ^ 2 := by
      rw [setIntegral_const, smul_eq_mul]
    have e2 : ∫ _ in W ∩ W', (m - m') ^ 2 ∂μ ≤
        ∫ x in W ∩ W', (2 * (u x - m) ^ 2 + 2 * (u x - m') ^ 2) ∂μ := by
      refine setIntegral_mono (integrable_const _).integrableOn
        (((hi m).const_mul 2).add ((hi m').const_mul 2)).integrableOn fun x => ?_
      nlinarith [sq_nonneg ((u x - m) + (u x - m'))]
    have i1 : IntegrableOn (fun x => 2 * (u x - m) ^ 2) (W ∩ W') μ := ((hi m).const_mul 2).integrableOn
    have i2 : IntegrableOn (fun x => 2 * (u x - m') ^ 2) (W ∩ W') μ := ((hi m').const_mul 2).integrableOn
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, e1] at e2
    have e3 := setIntegral_mono_set (hi m).integrableOn (h0 m W)
      (Filter.Eventually.of_forall (inter_subset_left : W ∩ W' ⊆ W))
    have e4 := setIntegral_mono_set (hi m').integrableOn (h0 m' W')
      (Filter.Eventually.of_forall (inter_subset_right : W ∩ W' ⊆ W'))
    linarith
  have h2 : ∫ x in W', (u x - m) ^ 2 ∂μ ≤ 2 * (C' * E) + 2 * (m - m') ^ 2 * V := by
    have e2 : ∫ x in W', (u x - m) ^ 2 ∂μ ≤ ∫ x in W', (2 * (u x - m') ^ 2 + 2 * (m - m') ^ 2) ∂μ := by
      refine setIntegral_mono (hi m).integrableOn
        (((hi m').const_mul 2).add (integrable_const _)).integrableOn fun x => ?_
      nlinarith [sq_nonneg ((u x - m') + (m - m'))]
    have i1 : IntegrableOn (fun x => 2 * (u x - m') ^ 2) W' μ := ((hi m').const_mul 2).integrableOn
    rw [integral_add i1 (integrable_const _).integrableOn, integral_const_mul, setIntegral_const, smul_eq_mul] at e2
    have e3 : μ.real W' ≤ V := measureReal_mono (subset_univ _)
    nlinarith [sq_nonneg (m - m')]
  have h3 : (m - m') ^ 2 ≤ (2 * (C * E) + 2 * (C' * E)) / a := by
    rw [le_div_iff₀ ha0]; linarith
  refine ⟨m, ?_⟩
  have h4 : ∫ x in W ∪ W', (u x - m) ^ 2 ∂μ ≤ (∫ x in W, (u x - m) ^ 2 ∂μ) + ∫ x in W', (u x - m) ^ 2 ∂μ := by
    have i1 : Integrable (fun x => (u x - m) ^ 2) (μ.restrict W) := (hi m).integrableOn
    have i2 : Integrable (fun x => (u x - m) ^ 2) (μ.restrict W') := (hi m).integrableOn
    rw [← integral_add_measure i1 i2]
    exact integral_mono_measure (Measure.restrict_union_le _ _) (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (i1.add_measure i2)
  have h5 : 2 * (m - m') ^ 2 * V ≤ 2 * ((2 * (C * E) + 2 * (C' * E)) / a) * V := by gcongr
  calc _ ≤ C * E + (2 * (C' * E) + 2 * ((2 * (C * E) + 2 * (C' * E)) / a) * V) := by linarith
    _ = _ := by field_simp; ring

/-- **The Poincaré inequality** on a compact connected surface. -/
theorem poincare [ConnectedSpace X] {A : ℝ} (g : BoundedGeom A h μ) (hμ : h.IsArea μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X → ℝ, SmoothFun u → ∫ x, u x ∂μ = 0 →
      ∫ x, u x ^ 2 ∂μ ≤ C * ∫ x, grad h u x ∂μ := by
  have : IsFiniteMeasure μ := h.finite_area hμ
  have hA : 0 < A := one_pos.trans_le g.A_one
  let P : X → X → Prop := fun p q => ∃ W, IsOpen W ∧ p ∈ W ∧ q ∈ W ∧ Good h μ W
  have hsymm : Std.Symm P := ⟨fun p q ⟨W, h1, h2, h3, h4⟩ => ⟨W, h1, h3, h2, h4⟩⟩
  have htrans : IsTrans X P := ⟨fun p q r ⟨W, h1, h2, h3, h4⟩ ⟨W', k1, k2, k3, k4⟩ =>
    ⟨W ∪ W', h1.union k1, Or.inl h2, Or.inr k3, h4.union hμ h1 k1 ⟨q, h3, k2⟩ k4⟩⟩
  have hloc : ∀ p, ∀ᶠ q in 𝓝 p, P p q := by
    intro p
    obtain ⟨k, hk, hkp⟩ := g.cover p
    have hO := (g.ch k).isOpen_inter_preimage (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1))
    filter_upwards [hO.mem_nhds ⟨hk, hkp⟩] with q hq
    exact ⟨_, hO, ⟨hk, hkp⟩, hq, 8 * A, by positivity, fun u hu => chart_poincare g hμ k hu⟩
  have hall := PreconnectedSpace.induction₂ P hloc htrans
  obtain ⟨p₀⟩ : Nonempty X := inferInstance
  choose W hWo hWp hWq hWg using hall p₀
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover W fun q => (hWo q).mem_nhds (hWq q)
  have hfin : ∀ s : Finset X, ∃ U, IsOpen U ∧ p₀ ∈ U ∧ (∀ q ∈ s, W q ⊆ U) ∧ Good h μ U := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨W p₀, hWo p₀, hWp p₀, by simp, hWg p₀⟩
    | insert q s _ ih =>
      obtain ⟨U, h1, h2, h3, h4⟩ := ih
      refine ⟨U ∪ W q, h1.union (hWo q), Or.inl h2, fun r hr => ?_, h4.union hμ h1 (hWo q) ⟨p₀, h2, hWp q⟩ (hWg q)⟩
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact subset_union_right
      · exact (h3 r hr).trans subset_union_left
  obtain ⟨U, -, -, hU, C, hC, H⟩ := hfin t
  have hUu : U = univ := by
    refine eq_univ_of_forall fun x => ?_
    have hx : x ∈ ⋃ q ∈ t, W q := by rw [ht]; trivial
    exact iUnion₂_subset hU hx
  refine ⟨C, hC, fun u hu h0 => ?_⟩
  obtain ⟨m, hm⟩ := H u hu
  rw [hUu, setIntegral_univ] at hm
  have i1 : Integrable (fun x => u x ^ 2) μ := integrable_cont hμ (hu.continuous.pow 2)
  have i2 : Integrable (fun x => 2 * m * u x) μ := (integrable_cont hμ hu.continuous).const_mul _
  have i3 : Integrable (fun x => u x ^ 2 - 2 * m * u x) μ := i1.sub i2
  have h1 : ∀ x, (u x - m) ^ 2 = u x ^ 2 - 2 * m * u x + m ^ 2 := fun x => by ring
  simp only [h1] at hm
  rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul, h0, integral_const,
    smul_eq_mul] at hm
  have h2 : 0 ≤ μ.real univ * m ^ 2 := mul_nonneg measureReal_nonneg (sq_nonneg _)
  linarith

/-! ### The weak solution -/

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X] in
theorem memLp_cont [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) : MemLp f 2 μ :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **A weak solution** in `L²`, with a bound. -/
theorem exists_weak [ConnectedSpace X] {A : ℝ} (g : BoundedGeom A h μ) (hμ : h.IsArea μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ, SmoothFun f → ∫ x, f x ∂μ = 0 → ∃ w : X → ℝ, Measurable w ∧ MemLp w 2 μ ∧
      ∫ x, w x ^ 2 ∂μ ≤ C ^ 2 * ∫ x, f x ^ 2 ∂μ ∧
      ∀ ψ : X → ℝ, SmoothFun ψ → ∫ x, w x * Lap h ψ x ∂μ = ∫ x, f x * ψ x ∂μ := by
  have : IsFiniteMeasure μ := h.finite_area hμ
  have := TwoForm.isOpenPos hμ
  obtain ⟨C, hC, hP⟩ := poincare g hμ
  refine ⟨C, hC, fun f hf hf0 => ?_⟩
  have hin {a b : X → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
      ⟪ha.toLp a, hb.toLp b⟫_ℝ = ∫ x, a x * b x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    simp [mul_comm]
  let D : Submodule ℝ (X → ℝ) :=
    { carrier := {u | SmoothFun u ∧ ∫ x, u x ∂μ = 0}
      zero_mem' := ⟨smooth_const 0, by simp⟩
      add_mem' := fun {u v} hu hv => ⟨TwoForm.smooth_add hu.1 hv.1, by
        change ∫ x, (u x + v x) ∂μ = 0
        rw [integral_add (integrable_cont hμ hu.1.continuous) (integrable_cont hμ hv.1.continuous), hu.2, hv.2,
          add_zero]⟩
      smul_mem' := fun t u hu => ⟨TwoForm.smooth_smul hu.1 t, by
        change ∫ x, t * u x ∂μ = 0
        rw [integral_const_mul, hu.2, mul_zero]⟩ }
  let i : D →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun u => (memLp_cont (μ := μ) u.2.1.continuous).toLp u.1
      map_add' := fun u v => MemLp.toLp_add _ _
      map_smul' := fun t u => MemLp.toLp_const_smul t _ }
  let T : D →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun u => (memLp_cont (μ := μ) (Lap_smooth (h := h) u.2.1).continuous).toLp (Lap h u.1)
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        exact (MemLp.toLp_eq_toLp_iff _ _).2
          (Filter.Eventually.of_forall fun x => Lap_add u.2.1 v.2.1 x)
      map_smul' := fun t u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact (MemLp.toLp_eq_toLp_iff _ _).2
          (Filter.Eventually.of_forall fun x => Lap_smul u.2.1 t x) }
  have hb : ∀ v, ‖i v‖ ≤ C * ‖T v‖ := by
    intro v
    have m1 : MemLp v.1 2 μ := memLp_cont v.2.1.continuous
    have m2 : MemLp (Lap h v.1) 2 μ := memLp_cont (Lap_smooth v.2.1).continuous
    have h1 := hP v.1 v.2.1 v.2.2
    rw [integral_grad g hμ v.2.1] at h1
    have h2 : ‖i v‖ ^ 2 = ∫ x, v.1 x ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq]
      exact (hin m1 m1).trans (integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [sq]))
    have h3 : ⟪i v, T v⟫_ℝ = ∫ x, v.1 x * Lap h v.1 x ∂μ := hin m1 m2
    have h4 := abs_real_inner_le_norm (i v) (T v)
    rw [← h2, ← h3] at h1
    have h5 : ‖i v‖ ^ 2 ≤ C * (‖i v‖ * ‖T v‖) :=
      h1.trans (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h4) hC)
    rcases (norm_nonneg (i v)).eq_or_lt with h6 | h6
    · rw [← h6]; positivity
    · exact le_of_mul_le_mul_left (by nlinarith) h6
  obtain ⟨w, hw, hwT⟩ := hilbert i T hC hb ((memLp_cont (μ := μ) hf.continuous).toLp f)
  have hwm := (Lp.stronglyMeasurable w).measurable
  have hw2 : MemLp w 2 μ := Lp.memLp w
  have hww : hw2.toLp w = w := Lp.toLp_coeFn w hw2
  refine ⟨w, hwm, hw2, ?_, fun ψ hψ => ?_⟩
  · have h1 : ∫ x, w x ^ 2 ∂μ = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← hww, hin]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [sq, hww])
    have h2 : ∫ x, f x ^ 2 ∂μ = ‖(memLp_cont (μ := μ) hf.continuous).toLp f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hin]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [sq])
    rw [h1, h2, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  · set V := μ.real univ with hV
    have hV0 : 0 < V := ENNReal.toReal_pos (isOpen_univ.measure_ne_zero μ univ_nonempty) (measure_ne_top _ _)
    set t := (∫ x, ψ x ∂μ) / V with ht
    have h1 : SmoothFun fun x => ψ x - t := TwoForm.smooth_sub hψ (smooth_const t)
    have h2 : ∫ x, (ψ x - t) ∂μ = 0 := by
      rw [integral_sub (integrable_cont hμ hψ.continuous) (integrable_const _), integral_const, smul_eq_mul, ← hV, ht,
        mul_div_cancel₀ _ hV0.ne', sub_self]
    have h3 := hwT ⟨_, h1, h2⟩
    have h4 : ⟪w, T ⟨_, h1, h2⟩⟫_ℝ = ∫ x, w x * Lap h (fun x => ψ x - t) x ∂μ := by
      conv_lhs => rw [← hww]
      exact hin hw2 (memLp_cont (Lap_smooth h1).continuous)
    have h5 : ∀ x, Lap h (fun x => ψ x - t) x = Lap h ψ x := fun x => by
      have := Lap_add (h := h) hψ (smooth_const (-t)) x
      rw [Lap_const, add_zero] at this
      simpa [sub_eq_add_neg] using this
    rw [h4] at h3
    simp only [h5] at h3
    rw [h3]
    refine (hin (memLp_cont hf.continuous) (memLp_cont h1.continuous)).trans ?_
    have i1 : Integrable (fun x => f x * ψ x) μ := integrable_cont hμ (hf.continuous.mul hψ.continuous)
    have i2 : Integrable (fun x => f x * t) μ := (integrable_cont hμ hf.continuous).mul_const t
    simp only [mul_sub]
    rw [integral_sub i1 i2, integral_mul_const, hf0, zero_mul, sub_zero]

/-! ### The weak solution in a chart -/

omit [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X] in
theorem map_restrict (hμ : h.IsArea μ) (hc : HolChart c) {B : Set ℂ} (hB : IsOpen B) (hBt : B ⊆ c.target) :
    (μ.restrict (c.source ∩ c ⁻¹' B)).map c =
      (volume.restrict B).withDensity (fun z => ENNReal.ofReal (h.dens c z)) := by
  have hcm : AEMeasurable c (μ.restrict c.source) := c.continuousOn.aemeasurable c.open_source.measurableSet
  have h1 := congrArg (fun ν : Measure ℂ => ν.restrict B) (hμ c hc)
  rwa [Measure.restrict_map_of_aemeasurable hcm hB.measurableSet,
    restrict_withDensity hB.measurableSet, Measure.restrict_restrict hB.measurableSet,
    inter_eq_left.2 hBt, Measure.restrict_restrict' c.open_source.measurableSet, inter_comm] at h1

omit [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X] in
/-- An integrable function on the surface is integrable in a chart. -/
theorem integrable_chart (hμ : h.IsArea μ) (hc : HolChart c) {B : Set ℂ} (hB : IsOpen B) (hBt : B ⊆ c.target)
    {w : X → ℝ} (hwm : Measurable w) (hw : Integrable w μ) :
    IntegrableOn (fun z => h.dens c z * w (c.symm z)) B := by
  have hSm : MeasurableSet (c.source ∩ c ⁻¹' B) := (c.isOpen_inter_preimage hB).measurableSet
  have hcm : AEMeasurable c (μ.restrict (c.source ∩ c ⁻¹' B)) :=
    (c.continuousOn.mono inter_subset_left).aemeasurable hSm
  have hd : ContinuousOn (h.dens c) B := (h.smooth c hc).continuousOn.mono hBt
  have hgm : AEStronglyMeasurable (fun z => w (c.symm z)) (volume.restrict B) :=
    (hwm.comp_aemeasurable ((c.continuousOn_symm.mono hBt).aemeasurable hB.measurableSet)).aestronglyMeasurable
  have h1 : Integrable (fun z => w (c.symm z)) ((μ.restrict (c.source ∩ c ⁻¹' B)).map c) := by
    refine (integrable_map_measure ?_ hcm).2 ?_
    · rw [map_restrict hμ hc hB hBt]; exact hgm.mono_ac (withDensity_absolutelyContinuous _ _)
    · refine (hw.integrableOn (s := c.source ∩ c ⁻¹' B)).congr ?_
      filter_upwards [ae_restrict_mem hSm] with x hx
      simp only [Function.comp, c.left_inv hx.1]
  rw [map_restrict hμ hc hB hBt, integrable_withDensity_iff_integrable_smul₀'
    (hd.aemeasurable hB.measurableSet).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
  refine h1.congr ?_
  filter_upwards [ae_restrict_mem hB.measurableSet] with z hz
  rw [ENNReal.toReal_ofReal (h.pos c hc z (hBt hz)).le, smul_eq_mul]

omit [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X] in
/-- A property that holds almost everywhere in the coordinate holds almost everywhere on the surface. -/
theorem ae_chart (hμ : h.IsArea μ) (hc : HolChart c) {B : Set ℂ} (hB : IsOpen B) (hBt : B ⊆ c.target)
    {p : ℂ → Prop} (hp : ∀ᵐ z, z ∈ B → p z) : ∀ᵐ x ∂μ.restrict (c.source ∩ c ⁻¹' B), p (c x) := by
  have hcm : AEMeasurable c (μ.restrict (c.source ∩ c ⁻¹' B)) :=
    (c.continuousOn.mono inter_subset_left).aemeasurable (c.isOpen_inter_preimage hB).measurableSet
  refine ae_of_ae_map hcm ?_
  rw [map_restrict hμ hc hB hBt]
  exact (withDensity_absolutelyContinuous _ _).ae_le ((ae_restrict_iff' hB.measurableSet).2 hp)

/-! ### The smooth solution -/

/-- The weak solution in the coordinate disc of radius three. -/
def loc (c : OpenPartialHomeomorph X ℂ) (w : X → ℝ) : ℂ → ℝ :=
  (Metric.ball (0 : ℂ) 3).indicator fun z => w (c.symm z)

/-- The right hand side in the chart, cut off. -/
def rhs (h : SurfMetric X) (c : OpenPartialHomeomorph X ℂ) (f : X → ℝ) : ℂ → ℝ :=
  cut fun z => h.dens c z * f (c.symm z)

omit [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X] in
theorem loc_bound {A : ℝ} (g : BoundedGeom A h μ) (hμ : h.IsArea μ) (k : g.K) {w : X → ℝ} (hwm : Measurable w)
    (hw : Integrable w μ) : Integrable (loc (g.ch k) w) ∧ ∫ z, |loc (g.ch k) w z| ≤ A * ∫ x, |w x| ∂μ := by
  set c := g.ch k with hcdef
  have hc : HolChart c := g.ch_hol k
  have hbt : Metric.ball (0 : ℂ) 3 ⊆ c.target := Metric.ball_subset_closedBall.trans (g.disc k)
  have hA : 0 < A := one_pos.trans_le g.A_one
  have hB : MeasurableSet (Metric.ball (0 : ℂ) 3) := Metric.isOpen_ball.measurableSet
  have h1 := integrable_chart hμ hc Metric.isOpen_ball hbt hwm.abs hw.abs
  have h2 : ∀ z ∈ Metric.ball (0 : ℂ) 3, |w (c.symm z)| ≤ A * (h.dens c z * |w (c.symm z)|) := by
    intro z hz
    have h3 := g.dens_lower k z (Metric.ball_subset_closedBall hz)
    rw [div_le_iff₀ hA] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (w (c.symm z)))
    rw [one_mul] at h4
    refine h4.trans (le_of_eq ?_)
    ring
  have hgm : AEStronglyMeasurable (fun z => w (c.symm z)) (volume.restrict (Metric.ball (0 : ℂ) 3)) :=
    (hwm.comp_aemeasurable ((c.continuousOn_symm.mono hbt).aemeasurable hB)).aestronglyMeasurable
  have h3 : IntegrableOn (fun z => w (c.symm z)) (Metric.ball (0 : ℂ) 3) := by
    refine (h1.const_mul A).mono' hgm ?_
    filter_upwards [ae_restrict_mem hB] with z hz using h2 z hz
  refine ⟨(integrable_indicator_iff hB).2 h3, ?_⟩
  have h4 : ∀ z, |loc c w z| = (Metric.ball (0 : ℂ) 3).indicator (fun z => |w (c.symm z)|) z := fun z => by
    unfold loc
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 3
    · rw [indicator_of_mem hz, indicator_of_mem hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, abs_zero]
  simp only [h4]
  rw [integral_indicator hB]
  calc ∫ z in Metric.ball (0 : ℂ) 3, |w (c.symm z)|
      ≤ ∫ z in Metric.ball (0 : ℂ) 3, A * (h.dens c z * |w (c.symm z)|) :=
        setIntegral_mono_on h3.abs (h1.const_mul A) hB h2
    _ = A * ∫ x in c.source ∩ c ⁻¹' Metric.ball (0 : ℂ) 3, |w x| ∂μ := by
        rw [integral_const_mul, setInt hμ hc Metric.isOpen_ball hbt hwm.abs]
    _ ≤ A * ∫ x, |w x| ∂μ := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hw.abs (Filter.Eventually.of_forall fun x => abs_nonneg _)) hA.le

omit [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X] [BorelSpace X] in
theorem rhs_props {A : ℝ} (g : BoundedGeom A h μ) (k : g.K) {f : X → ℝ} (hf : SmoothFun f) :
    ContDiff ℝ ∞ (rhs h (g.ch k) f) ∧ ∀ b, (∀ x, |f x| ≤ b) → ∀ z, |rhs h (g.ch k) f z| ≤ A * b := by
  have hA : 0 < A := one_pos.trans_le g.A_one
  refine ⟨cut_contDiff (g.ch k).open_target ((h.smooth _ (g.ch_hol k)).mul (hf _ (g.ch_hol k))) (g.disc k),
    fun b hb z => ?_⟩
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb ((g.ch k).symm z))
  by_cases hz : z ∈ Metric.closedBall (0 : ℂ) (5 / 2)
  · have hz3 := Metric.ball_subset_closedBall (ball_sub hz)
    have hd := h.pos _ (g.ch_hol k) z (g.disc k hz3)
    have hd' := g.dens_upper k z hz3
    rw [rhs, cut, abs_mul, abs_mul, abs_of_nonneg bump.nonneg, abs_of_pos hd]
    calc bump z * (h.dens (g.ch k) z * |f ((g.ch k).symm z)|)
        ≤ 1 * (h.dens (g.ch k) z * |f ((g.ch k).symm z)|) :=
          mul_le_mul_of_nonneg_right bump.le_one (by positivity)
      _ ≤ A * b := by
          rw [one_mul]
          exact mul_le_mul hd' (hb _) (abs_nonneg _) hA.le
  · rw [rhs, cut_off hz, abs_zero]
    positivity

omit [CompactSpace X] in
/-- The weak equation in the chart. -/
theorem weak_chart {A : ℝ} (g : BoundedGeom A h μ) (hμ : h.IsArea μ) (k : g.K) {w f : X → ℝ} (hwm : Measurable w)
    (hf : SmoothFun f)
    (hw : ∀ ψ : X → ℝ, SmoothFun ψ → ∫ x, w x * Lap h ψ x ∂μ = ∫ x, f x * ψ x ∂μ) {Ψ : ℂ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : tsupport Ψ ⊆ Metric.closedBall 0 2) :
    ∫ z, loc (g.ch k) w z * Δ Ψ z = ∫ z, rhs h (g.ch k) f z * Ψ z := by
  set c := g.ch k with hcdef
  have hc : HolChart c := g.ch_hol k
  have hbt : Metric.ball (0 : ℂ) 3 ⊆ c.target := Metric.ball_subset_closedBall.trans (g.disc k)
  have hB : MeasurableSet (Metric.ball (0 : ℂ) 3) := Metric.isOpen_ball.measurableSet
  have b25 : Metric.closedBall (0 : ℂ) 2 ⊆ Metric.closedBall 0 (5 / 2) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hΨ0 : ∀ z ∉ Metric.closedBall (0 : ℂ) 2, Ψ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h' => hz (hs h')
  have hΨ1 : ∀ z ∉ Metric.closedBall (0 : ℂ) (5 / 2), Ψ z = 0 := fun z hz => hΨ0 z fun h' => hz (b25 h')
  have hsm := ext_smooth' hc (g.disc k) hΨ hΨ1
  have h1 := integral_Lap_ext hμ hc (g.disc k) hΨ hΨ1 hwm
  have h2 : ∫ z, loc c w z * Δ Ψ z = ∫ z in Metric.ball (0 : ℂ) 3, w (c.symm z) * Δ Ψ z := by
    rw [← integral_indicator hB]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [loc]
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 3
    · rw [indicator_of_mem hz, indicator_of_mem hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
  have h3 : ∫ x, f x * LaughlinSurface.ext c Ψ x ∂μ = ∫ z, rhs h c f z * Ψ z := by
    have hoff : ∀ x ∉ c.source ∩ c ⁻¹' Metric.ball (0 : ℂ) 3, f x * LaughlinSurface.ext c Ψ x = 0 := by
      intro x hx
      unfold LaughlinSurface.ext
      split_ifs with hxc
      · rw [hΨ1 _ fun h' => hx ⟨hxc, ball_sub h'⟩, mul_zero]
      · rw [mul_zero]
    have hoff' : ∀ z ∉ Metric.ball (0 : ℂ) 3, rhs h c f z * Ψ z = 0 := fun z hz => by
      rw [hΨ1 _ fun h' => hz (ball_sub h'), mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hoff',
      setInt hμ hc Metric.isOpen_ball hbt (f := fun x => f x * LaughlinSurface.ext c Ψ x)
        (hf.continuous.mul hsm.continuous).measurable]
    refine setIntegral_congr_fun hB fun z hz => ?_
    rw [ext_of_mem Ψ (c.map_target (hbt hz)), c.right_inv (hbt hz)]
    by_cases hz2 : z ∈ Metric.closedBall (0 : ℂ) 2
    · rw [rhs, cut_eq hz2]; ring
    · rw [hΨ0 z hz2]; ring
  rw [h2, ← h1, hw _ hsm, h3]

/-- **The solution**, before its mean value is subtracted. -/
theorem exists_solution [ConnectedSpace X] {A : ℝ} (g : BoundedGeom A h μ) (hμ : h.IsArea μ) :
    ∃ C : ℝ, ∀ f : X → ℝ, SmoothFun f → ∫ x, f x ∂μ = 0 → ∃ u : X → ℝ, SmoothFun u ∧ (∀ x, Lap h u x = f x) ∧
      ∀ b : ℝ, (∀ x, |f x| ≤ b) → ∀ x, |u x| ≤ C * b := by
  have : IsFiniteMeasure μ := h.finite_area hμ
  have := TwoForm.isOpenPos hμ
  have hA : 0 < A := one_pos.trans_le g.A_one
  obtain ⟨C, hC, hW⟩ := exists_weak g hμ
  obtain ⟨M, hM, hpot⟩ := exists_pot_bound
  set V := μ.real univ with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine ⟨M * (A * (V * C) + A), fun f hf hf0 => ?_⟩
  obtain ⟨w, hwm, hw2, hwn, hweak⟩ := hW f hf hf0
  have hwi : Integrable w μ := hw2.integrable (by norm_num)
  have hloc := fun k => loc_bound g hμ k hwm hwi
  have hrhs := fun k => rhs_props g k hf
  have hrc := fun k => (cut_compact _ : HasCompactSupport (rhs h (g.ch k) f))
  have hwk := fun (k : g.K) (Ψ : ℂ → ℝ) hΨ hs => weak_chart g hμ k hwm hf hweak (Ψ := Ψ) hΨ hs
  set U : g.K → ℂ → ℝ := fun k => pot (loc (g.ch k) w) (rhs h (g.ch k) f) with hU
  have hUs (k : g.K) : ContDiff ℝ ∞ (U k) := pot_contDiff (hloc k).1 (hrhs k).1 (hrc k)
  have b13 : Metric.ball (0 : ℂ) 1 ⊆ Metric.ball 0 3 := Metric.ball_subset_ball (by norm_num)
  have b1t (k : g.K) : Metric.ball (0 : ℂ) 1 ⊆ (g.ch k).target :=
    b13.trans (Metric.ball_subset_closedBall.trans (g.disc k))
  set W : g.K → Set X := fun k => (g.ch k).source ∩ g.ch k ⁻¹' Metric.ball 0 1 with hWdef
  have hWo (k : g.K) : IsOpen (W k) := (g.ch k).isOpen_inter_preimage Metric.isOpen_ball
  -- the weak solution is smooth almost everywhere
  have hae (k : g.K) : ∀ᵐ x ∂μ.restrict (W k), w x = U k (g.ch k x) := by
    have h1 := weak_ae (hloc k).1 (hrhs k).1 (hrc k) (hwk k)
    have h2 : ∀ᵐ z, z ∈ Metric.ball (0 : ℂ) 1 → w ((g.ch k).symm z) = U k z := by
      filter_upwards [h1] with z hz hzb
      have h3 := hz hzb
      rwa [loc, indicator_of_mem (b13 hzb)] at h3
    filter_upwards [ae_chart hμ (g.ch_hol k) Metric.isOpen_ball (b1t k) h2, ae_restrict_mem (hWo k).measurableSet]
      with x hx hxW
    rwa [(g.ch k).left_inv hxW.1] at hx
  have hUc (k : g.K) : ContinuousOn (fun x => U k (g.ch k x)) (W k) :=
    (hUs k).continuous.comp_continuousOn ((g.ch k).continuousOn.mono inter_subset_left)
  have hglue (j k : g.K) (x : X) (hj : x ∈ W j) (hk : x ∈ W k) : U j (g.ch j x) = U k (g.ch k x) := by
    have h1 : (fun x => U j (g.ch j x)) =ᵐ[μ.restrict (W j ∩ W k)] fun x => U k (g.ch k x) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae j),
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae k)] with y h2 h3
      rw [← h2, ← h3]
    exact Measure.eqOn_open_of_ae_eq h1 ((hWo j).inter (hWo k)) ((hUc j).mono inter_subset_left)
      ((hUc k).mono inter_subset_right) ⟨hj, hk⟩
  choose κ hκ using fun x => g.cover x
  have hκW (x : X) : x ∈ W (κ x) := hκ x
  set u : X → ℝ := fun x => U (κ x) (g.ch (κ x) x) with hu
  have huU (k : g.K) (x : X) (hx : x ∈ W k) : u x = U k (g.ch k x) := hglue _ _ x (hκW x) hx
  have hev (k : g.K) (x : X) (hx : x ∈ W k) : (fun z => u ((g.ch k).symm z)) =ᶠ[𝓝 (g.ch k x)] U k := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show g.ch k x ∈ Metric.ball (0 : ℂ) 1 from hx.2)] with z hz
    have h1 := b1t k hz
    rw [huU k _ ⟨(g.ch k).map_target h1, by rw [mem_preimage, (g.ch k).right_inv h1]; exact hz⟩,
      (g.ch k).right_inv h1]
  have hus : SmoothFun u := smoothFun_of_local fun x =>
    ⟨g.ch (κ x), g.ch_hol _, (hκW x).1, (hUs _).contDiffAt.congr_of_eventuallyEq (hev _ x (hκW x))⟩
  refine ⟨u, hus, fun x => ?_, fun b hb x => ?_⟩
  · set k := κ x with hk
    have hx : x ∈ W k := hκW x
    have hd := (h.pos _ (g.ch_hol k) _ ((g.ch k).map_source hx.1)).ne'
    have h12 : g.ch k x ∈ Metric.closedBall (0 : ℂ) 2 :=
      Metric.closedBall_subset_closedBall (by norm_num) (Metric.ball_subset_closedBall hx.2)
    rw [Lap_chart hus (g.ch_hol k) hx.1, (InnerProductSpace.laplacian_congr_nhds (hev k x hx)).eq_of_nhds,
      weak_lap (hloc k).1 (hrhs k).1 (hrc k) (hwk k) hx.2, rhs, cut_eq h12, (g.ch k).left_inv hx.1,
      mul_div_cancel_left₀ _ hd]
  · have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb x)
    have h1 := hpot _ _ (hloc (κ x)).1 (A * b) ((hrhs (κ x)).2 b hb) (g.ch (κ x) x)
    have h2 : ∫ x, |w x| ∂μ ≤ V * C * b := by
      have i2 : Integrable (fun x => |w x| ^ 2) μ := by
        simp only [sq_abs]; exact hw2.integrable_sq
      have e1 := sq_integral_le hwi.abs i2
      simp only [sq_abs] at e1
      have e2 : ∫ x, f x ^ 2 ∂μ ≤ V * b ^ 2 := by
        have e3 := integral_mono (integrable_cont hμ (hf.continuous.pow 2)) (integrable_const (b ^ 2))
          fun x => sq_le_sq' (abs_le.1 (hb x)).1 (abs_le.1 (hb x)).2
        rwa [integral_const, smul_eq_mul] at e3
      refine le_of_sq_le_sq ?_ (by positivity)
      calc (∫ x, |w x| ∂μ) ^ 2 ≤ V * ∫ x, w x ^ 2 ∂μ := e1
        _ ≤ V * (C ^ 2 * (V * b ^ 2)) := by gcongr; exact hwn.trans (by gcongr)
        _ = (V * C * b) ^ 2 := by ring
    refine h1.trans ?_
    calc M * ((∫ z, |loc (g.ch (κ x)) w z|) + A * b) ≤ M * (A * (V * C * b) + A * b) := by
          gcongr
          exact (hloc (κ x)).2.trans (by gcongr)
      _ = _ := by ring

end Compact

end Surf

end Poisson

/-- **The Poisson equation** on a compact connected surface. -/
theorem exists_poisson_surface {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
    (h : SurfMetric X) (μ : Measure X) (hμ : h.IsArea μ) : ∃ C : ℝ, ∀ f : X → ℝ, SmoothFun f →
      ∫ x, f x ∂μ = 0 → ∃ u : X → ℝ, SmoothFun u ∧ ∫ x, u x ∂μ = 0 ∧
        (∀ χ, HolChart χ → ∀ z ∈ χ.target,
          Δ (fun ζ => u (χ.symm ζ)) z = h.dens χ z * f (χ.symm z)) ∧
        ∀ b : ℝ, (∀ x, |f x| ≤ b) → ∀ x, |u x| ≤ C * b := by
  have : IsFiniteMeasure μ := h.finite_area hμ
  have := TwoForm.isOpenPos hμ
  obtain ⟨A, ⟨g⟩⟩ := exists_boundedGeom h hμ
  obtain ⟨C, hC⟩ := Poisson.exists_solution g hμ
  have hV0 : 0 < μ.real univ := ENNReal.toReal_pos (isOpen_univ.measure_ne_zero μ univ_nonempty) (measure_ne_top _ _)
  refine ⟨2 * C, fun f hf hf0 => ?_⟩
  obtain ⟨u, hu, hLu, hub⟩ := hC f hf hf0
  set t := (∫ x, u x ∂μ) / μ.real univ with ht
  have hs : SmoothFun fun x => u x + -t := TwoForm.smooth_add hu (Poisson.smooth_const (-t))
  have hi : Integrable u μ := Poisson.integrable_cont hμ hu.continuous
  refine ⟨fun x => u x + -t, hs, ?_, fun χ hχ z hz => ?_, fun b hb x => ?_⟩
  · rw [integral_add hi (integrable_const _), integral_const, smul_eq_mul, mul_neg, ht, mul_div_cancel₀ _ hV0.ne',
      add_neg_cancel]
  · have h1 := Poisson.Lap_add (h := h) hu (Poisson.smooth_const (-t)) (χ.symm z)
    rw [Poisson.Lap_const, add_zero, hLu, Poisson.Lap_chart hs hχ (χ.map_target hz), χ.right_inv hz,
      div_eq_iff (h.pos χ hχ z hz).ne'] at h1
    rw [h1, mul_comm]
  · have h1 : |t| ≤ C * b := by
      rw [ht, abs_div, abs_of_pos hV0, div_le_iff₀ hV0]
      have h2 := norm_integral_le_of_norm_le_const (μ := μ) (f := u) (C := C * b)
        (Filter.Eventually.of_forall fun x => hub b hb x)
      exact h2
    have h3 := abs_add_le (u x) (-t)
    rw [abs_neg] at h3
    linarith [hub b hb x]

end LaughlinBerry
