-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.SubMean

@[expose] public section

/-!
# The Poisson equation on a disc

The logarithm is the fundamental solution of the Laplacian in the plane. Convolution with it solves
the Poisson equation for a right hand side that is cut off outside a disc.
-/

open scoped ContDiff Topology Laplacian
open MeasureTheory Set Complex Filter

noncomputable section

namespace LaughlinSurface

section radial

variable {G : ℂ → ℝ}

/-- The flux of the gradient through a circle grows by the integral of the Laplacian over the
circle: `(ρ ∫ ∂G/∂ρ dθ)' = ρ ∫ ΔG dθ`. -/
lemma hasDerivAt_flux (hG : ContDiff ℝ ∞ G) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r : ℝ => r * ∫ θ in (-Real.pi)..Real.pi,
        fderiv ℝ G (r * exp (θ * I)) (exp (θ * I)))
      (ρ * ∫ θ in (-Real.pi)..Real.pi, Δ G (ρ * exp (θ * I))) ρ := by
  -- the function in logarithmic coordinates
  set W : ℂ → ℝ := fun ζ => G (exp ζ) with hW
  have hexp : ContDiff ℝ ∞ (exp : ℂ → ℂ) := (contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ
  have hWs : ContDiff ℝ ∞ W := hG.comp hexp
  have hΔW (ζ : ℂ) : Δ W ζ = Δ G (exp ζ) * ‖exp ζ‖ ^ 2 := by
    have := laplacian_comp_hol (f := G) (φ := exp) (z := ζ) (hG.contDiffAt.of_le (by simp))
      analyticAt_cexp
    simpa using this
  have hW1 : ContDiff ℝ ∞ (fderiv ℝ W) := hWs.fderiv_right (by simp)
  have hW2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ W)) := hW1.fderiv_right (by simp)
  let P : ℝ → ℝ → ℂ := fun τ θ => (τ : ℂ) + θ * I
  have hP : Continuous (fun p : ℝ × ℝ => P p.1 p.2) := by fun_prop
  have hPτ (τ θ : ℝ) : HasDerivAt (fun t : ℝ => P t θ) 1 τ := by
    simpa [P] using (ofRealCLM.hasDerivAt (x := τ)).add_const ((θ : ℂ) * I)
  have hPθ (τ θ : ℝ) : HasDerivAt (fun t : ℝ => P τ t) I θ := by
    simpa [P] using ((ofRealCLM.hasDerivAt (x := θ)).mul_const I).const_add (τ : ℂ)
  have hd2 (τ θ : ℝ) : HasDerivAt (fun t => fderiv ℝ W (P t θ) 1)
      (fderiv ℝ (fderiv ℝ W) (P τ θ) 1 1) τ := by
    have h1 := ((hW1.differentiable (by simp)) (P τ θ)).hasFDerivAt.comp_hasDerivAt τ (hPτ τ θ)
    simpa using h1.clm_apply (hasDerivAt_const τ (1 : ℂ))
  have hd3 (τ θ : ℝ) : HasDerivAt (fun t => fderiv ℝ W (P τ t) I)
      (fderiv ℝ (fderiv ℝ W) (P τ θ) I I) θ := by
    have h1 := ((hW1.differentiable (by simp)) (P τ θ)).hasFDerivAt.comp_hasDerivAt θ (hPθ τ θ)
    simpa using h1.clm_apply (hasDerivAt_const θ I)
  have c1 (u : ℂ) : Continuous (fun p : ℝ × ℝ => fderiv ℝ W (P p.1 p.2) u) :=
    (hW1.continuous.comp hP).clm_apply continuous_const
  have c2 (u u' : ℂ) : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ W) (P p.1 p.2) u u') :=
    ((hW2.continuous.comp hP).clm_apply continuous_const).clm_apply continuous_const
  have hsec {F : ℝ → ℝ → ℝ} (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) (τ : ℝ) :
      Continuous (F τ) := hF.comp (continuous_const.prodMk continuous_id)
  set A₁ : ℝ → ℝ := fun τ => ∫ θ in (-Real.pi)..Real.pi, fderiv ℝ W (P τ θ) 1 with hA₁
  set A₂ : ℝ → ℝ := fun τ => ∫ θ in (-Real.pi)..Real.pi, fderiv ℝ (fderiv ℝ W) (P τ θ) 1 1
    with hA₂
  have hA₁' (τ : ℝ) : HasDerivAt A₁ (A₂ τ) τ :=
    hasDerivAt_intervalIntegral (G := fun τ θ => fderiv ℝ W (P τ θ) 1)
      (G' := fun τ θ => fderiv ℝ (fderiv ℝ W) (P τ θ) 1 1) _ _ (c1 1) (c2 1 1) hd2 τ
  -- periodicity
  have hper (u : ℂ) (τ : ℝ) : fderiv ℝ W (P τ Real.pi) u = fderiv ℝ W (P τ (-Real.pi)) u := by
    have h2 : (fun ζ => W (ζ + 2 * Real.pi * I)) = W := by
      funext ζ; simp only [hW]; rw [exp_periodic]
    have h3 : fderiv ℝ W (P τ (-Real.pi) + 2 * Real.pi * I) = fderiv ℝ W (P τ (-Real.pi)) := by
      rw [← fderiv_comp_add_right (f := W) (2 * Real.pi * I), h2]
    have h4 : P τ (-Real.pi) + 2 * Real.pi * I = P τ Real.pi := by simp only [P]; push_cast; ring
    rw [← h3, h4]
  have hzero (τ : ℝ) : ∫ θ in (-Real.pi)..Real.pi, fderiv ℝ (fderiv ℝ W) (P τ θ) I I = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd3 τ θ)
      ((hsec (F := fun τ θ => fderiv ℝ (fderiv ℝ W) (P τ θ) I I) (c2 I I) τ).intervalIntegrable _ _),
      hper I τ, sub_self]
  have hA₂Δ (τ : ℝ) : A₂ τ = ∫ θ in (-Real.pi)..Real.pi, Δ W (P τ θ) := by
    have h2 (θ : ℝ) : Δ W (P τ θ) = fderiv ℝ (fderiv ℝ W) (P τ θ) 1 1 +
        fderiv ℝ (fderiv ℝ W) (P τ θ) I I := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
      simp [iteratedFDeriv_two_apply]
    simp only [h2]
    rw [intervalIntegral.integral_add
      ((hsec (F := fun τ θ => fderiv ℝ (fderiv ℝ W) (P τ θ) 1 1) (c2 1 1) τ).intervalIntegrable _ _)
      ((hsec (F := fun τ θ => fderiv ℝ (fderiv ℝ W) (P τ θ) I I) (c2 I I) τ).intervalIntegrable _ _),
      hzero, add_zero]
  have hfW (ζ : ℂ) : fderiv ℝ W ζ 1 = fderiv ℝ G (exp ζ) (exp ζ) := by
    have h1 : HasFDerivAt W ((fderiv ℝ G (exp ζ)).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (exp ζ)).restrictScalars ℝ)) ζ :=
      ((hG.differentiable (by simp)) _).hasFDerivAt.comp ζ
        ((hasDerivAt_exp ζ).hasFDerivAt.restrictScalars ℝ)
    rw [h1.fderiv]; simp
  have hPexp {r : ℝ} (hr : 0 < r) (θ : ℝ) : exp (P (Real.log r) θ) = r * exp (θ * I) := by
    simp only [P, exp_add, ← ofReal_exp, Real.exp_log hr]
  -- return to the radius
  have hA₁r {r : ℝ} (hr : 0 < r) : A₁ (Real.log r) = r * ∫ θ in (-Real.pi)..Real.pi,
      fderiv ℝ G (r * exp (θ * I)) (exp (θ * I)) := by
    simp only [hA₁]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hfW, hPexp hr]
    rw [← smul_eq_mul (r : ℝ), ← map_smul, real_smul]
  have hA₂r : A₂ (Real.log ρ) = ρ ^ 2 * ∫ θ in (-Real.pi)..Real.pi, Δ G (ρ * exp (θ * I)) := by
    rw [hA₂Δ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hΔW, hPexp hρ]
    have : ‖(ρ : ℂ) * exp (θ * I)‖ = ρ := by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hρ.le]
    rw [this, mul_comm]
  have hmain := (hA₁' (Real.log ρ)).comp ρ (Real.hasDerivAt_log hρ.ne')
  have hval : A₂ (Real.log ρ) * ρ⁻¹ =
      ρ * ∫ θ in (-Real.pi)..Real.pi, Δ G (ρ * exp (θ * I)) := by
    rw [hA₂r]
    generalize (∫ θ in (-Real.pi)..Real.pi, Δ G (ρ * exp (θ * I))) = q
    field_simp
  rw [hval] at hmain
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hρ] with r hr
  exact (hA₁r hr).symm

/-- The integral of `log ρ` against the Laplacian over a large disc, in polar coordinates. -/
lemma integral_radial (hG : ContDiff ℝ ∞ G) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ z : ℂ, R ≤ ‖z‖ → G z = 0) (hsupp' : ∀ z : ℂ, R ≤ ‖z‖ → fderiv ℝ G z = 0) :
    ∫ r in (0 : ℝ)..R, r * Real.log r * ∫ θ in (-Real.pi)..Real.pi, Δ G (r * exp (θ * I)) =
      2 * Real.pi * G 0 := by
  have hΔc : Continuous (Δ G) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    have h2 : Continuous (iteratedFDeriv ℝ 2 G) := hG.continuous_iteratedFDeriv (by simp)
    exact ((continuous_eval_const _).comp h2).add ((continuous_eval_const _).comp h2)
  have hG1 : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
  set B : ℝ → ℝ := fun r => ∫ θ in (-Real.pi)..Real.pi, G (r * exp (θ * I)) with hB
  set B₁ : ℝ → ℝ := fun r => ∫ θ in (-Real.pi)..Real.pi,
    fderiv ℝ G (r * exp (θ * I)) (exp (θ * I)) with hB₁
  set D : ℝ → ℝ := fun r => ∫ θ in (-Real.pi)..Real.pi, Δ G (r * exp (θ * I)) with hD
  have cB : Continuous (fun p : ℝ × ℝ => G (p.1 * exp (p.2 * I))) :=
    hG.continuous.comp (by fun_prop)
  have cB₁ : Continuous (fun p : ℝ × ℝ => fderiv ℝ G (p.1 * exp (p.2 * I)) (exp (p.2 * I))) :=
    (hG1.comp (by fun_prop)).clm_apply (by fun_prop)
  have cD : Continuous (fun p : ℝ × ℝ => Δ G (p.1 * exp (p.2 * I))) := hΔc.comp (by fun_prop)
  have hBc : Continuous B :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cB _ _
  have hB₁c : Continuous B₁ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cB₁ _ _
  have hDc : Continuous D :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cD _ _
  have hB' (r : ℝ) : HasDerivAt B (B₁ r) r := by
    refine hasDerivAt_intervalIntegral (G := fun r θ => G (r * exp (θ * I)))
      (G' := fun r θ => fderiv ℝ G (r * exp (θ * I)) (exp (θ * I))) _ _ cB cB₁ (fun τ θ => ?_) r
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * exp (θ * I)) (exp (θ * I)) τ := by
      simpa using (ofRealCLM.hasDerivAt (x := τ)).mul_const (exp (θ * I))
    exact ((hG.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt τ h1
  have hder : ∀ r ∈ Ioo (0 : ℝ) R, HasDerivAt (fun r => r * Real.log r * B₁ r - B r)
      (r * Real.log r * D r) r := by
    intro r hr
    have h1 := ((Real.hasDerivAt_log hr.1.ne').mul (hasDerivAt_flux hG hr.1)).sub (hB' r)
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · have := hr.1.ne'
      change r⁻¹ * (r * B₁ r) + Real.log r * (r * D r) - B₁ r = r * Real.log r * D r
      generalize B₁ r = q, D r = q'
      field_simp
      ring
    · simp only [hB₁, Pi.sub_apply, Pi.mul_apply]
      ring
  have hcont : Continuous (fun r => r * Real.log r * B₁ r - B r) :=
    (Real.continuous_mul_log.mul hB₁c).sub hBc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hcont.continuousOn hder
    ((Real.continuous_mul_log.mul hDc).intervalIntegrable _ _)]
  have hn (θ : ℝ) : R ≤ ‖(R : ℂ) * exp (θ * I)‖ := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hR.le]
  have hBR : B R = 0 := by simp only [hB, hsupp _ (hn _), intervalIntegral.integral_zero]
  have hB₁R : B₁ R = 0 := by
    simp only [hB₁, hsupp' _ (hn _), _root_.zero_apply, intervalIntegral.integral_zero]
  have hB0 : B 0 = 2 * Real.pi * G 0 := by
    simp only [hB, ofReal_zero, zero_mul, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hBR, hB₁R, hB0]
  ring

end radial

/-- The logarithm is the fundamental solution of the Laplacian in the plane. -/
theorem integral_log_mul_laplacian {G : ℂ → ℝ} (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) :
    ∫ z : ℂ, Real.log ‖z‖ * Δ G z = 2 * Real.pi * G 0 := by
  obtain ⟨R, hR, hRs⟩ : ∃ R : ℝ, 0 < R ∧ tsupport G ⊆ Metric.ball 0 R := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball (0 : ℂ)
    exact ⟨max R 1, by positivity, hR.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  have hout (z : ℂ) (hz : R ≤ ‖z‖) : z ∉ tsupport G := fun h => by
    have := hRs h
    rw [mem_ball_zero_iff] at this
    exact absurd this (not_lt.2 hz)
  have hev (z : ℂ) (hz : R ≤ ‖z‖) : G =ᶠ[𝓝 z] fun _ => 0 :=
    notMem_tsupport_iff_eventuallyEq.1 (hout z hz)
  have h0 (z : ℂ) (hz : R ≤ ‖z‖) : G z = 0 := (hev z hz).self_of_nhds
  have h1 (z : ℂ) (hz : R ≤ ‖z‖) : fderiv ℝ G z = 0 := by
    rw [(hev z hz).fderiv_eq]; simp
  have h2 (z : ℂ) (hz : R ≤ ‖z‖) : Δ G z = 0 := by
    rw [(InnerProductSpace.laplacian_congr_nhds (hev z hz)).self_of_nhds]; simp
  have hΔc : Continuous (Δ G) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    have h2 : Continuous (iteratedFDeriv ℝ 2 G) := hG.continuous_iteratedFDeriv (by simp)
    exact ((continuous_eval_const _).comp h2).add ((continuous_eval_const _).comp h2)
  rw [← integral_radial hG hR h0 h1, ← Complex.integral_comp_polarCoord_symm]
  have hset : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := polarCoord_target
  have hsub : Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rw [hset]; exact prod_mono Ioo_subset_Ioi_self subset_rfl
  set g : ℝ × ℝ → ℝ := fun p => p.1 • (Real.log ‖Complex.polarCoord.symm p‖ *
    Δ G (Complex.polarCoord.symm p)) with hg
  have hg2 : ∀ p ∈ polarCoord.target \ (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi), g p = 0 := by
    rintro ⟨r, θ⟩ ⟨h1, h3⟩
    rw [hset] at h1
    have hr : 0 < r := h1.1
    have hrR : R ≤ r := by
      by_contra hlt
      exact h3 ⟨⟨hr, not_le.1 hlt⟩, h1.2⟩
    have hz : Δ G (Complex.polarCoord.symm (r, θ)) = 0 := by
      refine h2 _ ?_
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]; exact hrR
    simp only [hg, hz, mul_zero, smul_zero]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero polarCoord.open_target.measurableSet hsub
    hg2]
  have hgc : EqOn g (fun p => p.1 * Real.log p.1 * Δ G (p.1 * exp (p.2 * I)))
      (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    have h3 : Complex.polarCoord.symm (r, θ) = r * exp (θ * I) := by
      rw [Complex.polarCoord_symm_apply, exp_mul_I, ofReal_cos, ofReal_sin]
    have h4 : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr.1]
    simp only [hg]
    rw [h4, h3, smul_eq_mul, mul_assoc]
  have hcont : Continuous (fun p : ℝ × ℝ => p.1 * Real.log p.1 * Δ G (p.1 * exp (p.2 * I))) :=
    (Real.continuous_mul_log.comp continuous_fst).mul (hΔc.comp (by fun_prop))
  have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 * Real.log p.1 * Δ G (p.1 * exp (p.2 * I)))
      (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hgc,
    Measure.volume_eq_prod, setIntegral_prod _ hint, intervalIntegral.integral_of_le hR.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  simp only
  rw [integral_const_mul, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo]

/-- The logarithm is integrable over every disc centred at the origin. -/
lemma integrableOn_log_norm_ball (R : ℝ) :
    IntegrableOn (fun z : ℂ => Real.log ‖z‖) (Metric.ball 0 R) := by
  rw [integrableOn_fun_norm_addHaar (μ := (volume : Measure ℂ)) (f := Real.log)]
  simp only [finrank_real_complex, Nat.add_one_sub_one, pow_one, smul_eq_mul]
  exact (Real.continuous_mul_log.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Ioo_subset_Icc_self

/-- The logarithm is locally integrable in the plane. -/
lemma locallyIntegrable_log_norm : LocallyIntegrable (fun z : ℂ => Real.log ‖z‖) := fun z =>
  ⟨Metric.ball 0 (‖z‖ + 1), Metric.isOpen_ball.mem_nhds (by simp),
    integrableOn_log_norm_ball _⟩

section potential

open scoped Convolution

variable {F : ℂ → ℝ}

/-- The logarithmic potential `∫ log ‖w‖ F(z - w) dw`. -/
def logPot (F : ℂ → ℝ) : ℂ → ℝ :=
  (fun z : ℂ => Real.log ‖z‖) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F

lemma logPot_apply (F : ℂ → ℝ) (z : ℂ) : logPot F z = ∫ w : ℂ, Real.log ‖w‖ * F (z - w) := rfl

lemma contDiff_logPot (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ContDiff ℝ ∞ (logPot F) :=
  hc.contDiff_convolution_right (n := ⊤) _ locallyIntegrable_log_norm hF

lemma fderiv_logPot (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (z v : ℂ) :
    fderiv ℝ (logPot F) z v = logPot (fun w => fderiv ℝ F w v) z := by
  have h := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    locallyIntegrable_log_norm (hF.of_le (by simp)) z
  unfold logPot
  rw [h.fderiv]
  exact convolution_precompR_apply _ locallyIntegrable_log_norm (hc.fderiv ℝ)
    (hF.continuous_fderiv (by simp)) z v

/-- The logarithmic potential solves the Poisson equation. -/
lemma laplacian_logPot (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (z : ℂ) :
    Δ (logPot F) z = 2 * Real.pi * F z := by
  have hF1 (v : ℂ) : ContDiff ℝ ∞ (fun w => fderiv ℝ F w v) :=
    (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have hc1 (v : ℂ) : HasCompactSupport (fun w => fderiv ℝ F w v) := hc.fderiv_apply ℝ v
  have hF2 (v u : ℂ) : ContDiff ℝ ∞ (fun w => fderiv ℝ (fun w => fderiv ℝ F w v) w u) :=
    ((hF1 v).fderiv_right (by simp)).clm_apply contDiff_const
  have hc2 (v u : ℂ) : HasCompactSupport (fun w => fderiv ℝ (fun w => fderiv ℝ F w v) w u) :=
    (hc1 v).fderiv_apply ℝ u
  have hsecond {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (ζ : ℂ) :
      Δ f ζ = fderiv ℝ (fun w => fderiv ℝ f w 1) ζ 1 + fderiv ℝ (fun w => fderiv ℝ f w I) ζ I := by
    have hd : DifferentiableAt ℝ (fderiv ℝ f) ζ :=
      ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) ζ
    have hv (v u : ℂ) : fderiv ℝ (fun w => fderiv ℝ f w v) ζ u = fderiv ℝ (fderiv ℝ f) ζ u v := by
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, hv, hv]
    simp [iteratedFDeriv_two_apply]
  have hpot (v : ℂ) : fderiv ℝ (fun w => fderiv ℝ (logPot F) w v) z v =
      logPot (fun w => fderiv ℝ (fun w => fderiv ℝ F w v) w v) z := by
    have h1 : (fun w => fderiv ℝ (logPot F) w v) = logPot (fun w => fderiv ℝ F w v) :=
      funext fun w => fderiv_logPot hF hc w v
    rw [h1, fderiv_logPot (hF1 v) (hc1 v)]
  have hint {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
      Integrable (fun w : ℂ => Real.log ‖w‖ * f (z - w)) :=
    (hfc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) locallyIntegrable_log_norm
      hf.continuous z)
  rw [hsecond (contDiff_logPot hF hc), hpot, hpot, logPot_apply, logPot_apply,
    ← integral_add (hint (hF2 1 1) (hc2 1 1)) (hint (hF2 I I) (hc2 I I))]
  -- reflect the argument
  set K : ℂ → ℝ := fun w => F (z - w) with hK
  have hKs : ContDiff ℝ ∞ K := hF.comp (contDiff_const.sub contDiff_id)
  have hKc : HasCompactSupport K := hc.comp_homeomorph (Homeomorph.subLeft z)
  have hΔK (w : ℂ) : Δ K w = Δ F (z - w) := by
    have h1 := laplacian_comp_hol (f := F) (φ := fun w => z - w) (z := w)
      (hF.contDiffAt.of_le (by simp)) (by fun_prop)
    have h2 : deriv (fun w => z - w) w = -1 := by simp
    rw [h2] at h1
    simpa using h1
  have hfin := integral_log_mul_laplacian hKs hKc
  have hK0 : K 0 = F z := by simp [hK]
  rw [hK0] at hfin
  rw [← hfin]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [hΔK, hsecond hF, mul_add]

end potential

/-- The Poisson equation on a disc has a smooth solution that is bounded by the right hand side. -/
theorem exists_poisson {R : ℝ} (hR : 0 < R) : ∃ C, 0 < C ∧ ∀ (f : ℂ → ℝ) (η : ℝ),
    ContDiffOn ℝ ∞ f (Metric.ball 0 (2 * R)) → (∀ z ∈ Metric.ball (0 : ℂ) (2 * R), |f z| ≤ η) →
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ (∀ z ∈ Metric.ball (0 : ℂ) R, Δ g z = f z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, |g z| ≤ C * η := by
  set J : ℝ := ∫ w in Metric.ball (0 : ℂ) (3 * R), |Real.log ‖w‖| with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun _ => abs_nonneg _
  have hpi := Real.pi_pos
  refine ⟨(2 * Real.pi)⁻¹ * J + 1, by positivity, fun f η hf hfη => ?_⟩
  have hη : 0 ≤ η := (abs_nonneg _).trans (hfη 0 (by simp [hR]))
  -- cut off the right hand side
  let χ : ContDiffBump (0 : ℂ) := ⟨R, 3 / 2 * R, hR, by linarith⟩
  set F : ℂ → ℝ := fun z => χ z * f z with hF
  have hχt : tsupport χ ⊆ Metric.ball (0 : ℂ) (2 * R) := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by change 3 / 2 * R < 2 * R; linarith)
  have hFs : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Metric.ball (0 : ℂ) (2 * R)
    · exact χ.contDiffAt.mul (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hz))
    · have h1 : F =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hχt h)] with w hw
        simp [hF, hw]
      exact contDiffAt_const.congr_of_eventuallyEq h1
  have hFc : HasCompactSupport F := χ.hasCompactSupport.mul_right
  have hFη (z : ℂ) : |F z| ≤ η := by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) (2 * R)
    · rw [hF, abs_mul, abs_of_nonneg χ.nonneg]
      exact (mul_le_mul χ.le_one (hfη z hz) (abs_nonneg _) zero_le_one).trans_eq (one_mul η)
    · have : χ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hχt h)
      simpa [hF, this] using hη
  have hF0 (z : ℂ) (hz : 2 * R ≤ ‖z‖) : F z = 0 := by
    have : χ z = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      have := hχt h
      rw [mem_ball_zero_iff] at this
      linarith
    simp [hF, this]
  refine ⟨(2 * Real.pi)⁻¹ • logPot F, contDiff_const.smul (contDiff_logPot hFs hFc), fun z hz => ?_,
    fun z hz => ?_⟩
  · rw [InnerProductSpace.laplacian_smul _ ((contDiff_logPot hFs hFc).contDiffAt.of_le (by simp)),
      laplacian_logPot hFs hFc, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have : χ z = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    simp [hF, this]
  · rw [mem_ball_zero_iff] at hz
    have hlog : IntegrableOn (fun w : ℂ => |Real.log ‖w‖|) (Metric.ball 0 (3 * R)) :=
      (integrableOn_log_norm_ball _).abs
    have hb : |logPot F z| ≤ J * η := by
      rw [logPot_apply, ← Real.norm_eq_abs, hJ, ← integral_mul_const,
        ← integral_indicator Metric.isOpen_ball.measurableSet]
      refine norm_integral_le_of_norm_le
        ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 (hlog.mul_const η))
        (Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ Metric.ball (0 : ℂ) (3 * R)
      · rw [indicator_of_mem hw, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hFη _) (abs_nonneg _)
      · rw [indicator_of_notMem hw]
        rw [mem_ball_zero_iff, not_lt] at hw
        have h1 : ‖w‖ - ‖z‖ ≤ ‖z - w‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
        rw [hF0 (z - w) (by linarith)]
        simp
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
    calc (2 * Real.pi)⁻¹ * |logPot F z| ≤ (2 * Real.pi)⁻¹ * (J * η) := by gcongr
      _ ≤ ((2 * Real.pi)⁻¹ * J + 1) * η := by nlinarith

end LaughlinSurface
