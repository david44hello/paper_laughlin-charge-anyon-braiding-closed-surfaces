-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Calculus

@[expose] public section

/-!
# The mean value inequality for smooth subharmonic functions in the plane
-/

open scoped ContDiff Topology Laplacian
open MeasureTheory Set Complex Filter

noncomputable section

namespace LaughlinSurface

section param

/-- Differentiation of `∫ G(τ, θ) dθ` over a bounded interval, for `G` with a continuous derivative
in `τ`. -/
lemma hasDerivAt_intervalIntegral {G G' : ℝ → ℝ → ℝ} (a b : ℝ)
    (hG : Continuous (fun p : ℝ × ℝ => G p.1 p.2)) (hG' : Continuous (fun p : ℝ × ℝ => G' p.1 p.2))
    (hd : ∀ τ θ, HasDerivAt (fun t => G t θ) (G' τ θ) τ) (τ₀ : ℝ) :
    HasDerivAt (fun τ => ∫ θ in a..b, G τ θ) (∫ θ in a..b, G' τ₀ θ) τ₀ := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall τ₀ 1).prod (isCompact_uIcc (a := a) (b := b))
    ).exists_bound_of_continuousOn hG'.continuousOn
  have hsec (G : ℝ → ℝ → ℝ) (hG : Continuous (fun p : ℝ × ℝ => G p.1 p.2)) (τ : ℝ) :
      Continuous (G τ) := hG.comp (continuous_const.prodMk continuous_id)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := G) (F' := G') (bound := fun _ => M) (Metric.ball_mem_nhds τ₀ one_pos)
    (Eventually.of_forall fun τ => (hsec G hG τ).aestronglyMeasurable)
    ((hsec G hG τ₀).intervalIntegrable a b) (hsec G' hG' τ₀).aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · refine Eventually.of_forall fun θ hθ τ hτ => hM (τ, θ) ⟨Metric.ball_subset_closedBall hτ, ?_⟩
    exact uIoc_subset_uIcc hθ
  · exact Eventually.of_forall fun θ _ τ _ => hd τ θ

end param

variable {v : ℂ → ℝ}

/-- The mean over circles is at least the value at the centre. -/
lemma circle_mean_ge (hv : ContDiff ℝ ∞ v) {R : ℝ} (hΔ : ∀ z, ‖z‖ < R → 0 ≤ Δ v z) {ρ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) :
    2 * Real.pi * v 0 ≤ ∫ θ in (-Real.pi)..Real.pi, v (ρ * exp (θ * I)) := by
  -- the function in logarithmic coordinates
  set W : ℂ → ℝ := fun ζ => v (exp ζ) with hW
  have hexp : ContDiff ℝ ∞ (exp : ℂ → ℂ) := (contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ
  have hWs : ContDiff ℝ ∞ W := hv.comp hexp
  have hΔW (ζ : ℂ) : Δ W ζ = Δ v (exp ζ) * ‖exp ζ‖ ^ 2 := by
    have := laplacian_comp_hol (f := v) (φ := exp) (z := ζ) (hv.contDiffAt.of_le (by simp))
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
  -- first derivatives
  have hd1 (τ θ : ℝ) : HasDerivAt (fun t => W (P t θ)) (fderiv ℝ W (P τ θ) 1) τ :=
    ((hWs.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt τ (hPτ τ θ)
  have hd2 (τ θ : ℝ) : HasDerivAt (fun t => fderiv ℝ W (P t θ) 1)
      (fderiv ℝ (fderiv ℝ W) (P τ θ) 1 1) τ := by
    have h1 := ((hW1.differentiable (by simp)) (P τ θ)).hasFDerivAt.comp_hasDerivAt τ (hPτ τ θ)
    simpa using h1.clm_apply (hasDerivAt_const τ (1 : ℂ))
  have hd3 (τ θ : ℝ) : HasDerivAt (fun t => fderiv ℝ W (P τ t) I)
      (fderiv ℝ (fderiv ℝ W) (P τ θ) I I) θ := by
    have h1 := ((hW1.differentiable (by simp)) (P τ θ)).hasFDerivAt.comp_hasDerivAt θ (hPθ τ θ)
    simpa using h1.clm_apply (hasDerivAt_const θ I)
  have c0 : Continuous (fun p : ℝ × ℝ => W (P p.1 p.2)) := hWs.continuous.comp hP
  have c1 (u : ℂ) : Continuous (fun p : ℝ × ℝ => fderiv ℝ W (P p.1 p.2) u) :=
    (hW1.continuous.comp hP).clm_apply continuous_const
  have c2 (u u' : ℂ) : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ W) (P p.1 p.2) u u') :=
    ((hW2.continuous.comp hP).clm_apply continuous_const).clm_apply continuous_const
  set A : ℝ → ℝ := fun τ => ∫ θ in (-Real.pi)..Real.pi, W (P τ θ) with hA
  set A₁ : ℝ → ℝ := fun τ => ∫ θ in (-Real.pi)..Real.pi, fderiv ℝ W (P τ θ) 1 with hA₁
  set A₂ : ℝ → ℝ := fun τ => ∫ θ in (-Real.pi)..Real.pi, fderiv ℝ (fderiv ℝ W) (P τ θ) 1 1
    with hA₂
  have hA' (τ : ℝ) : HasDerivAt A (A₁ τ) τ :=
    hasDerivAt_intervalIntegral (G := fun τ θ => W (P τ θ))
      (G' := fun τ θ => fderiv ℝ W (P τ θ) 1) _ _ c0 (c1 1) hd1 τ
  have hA₁' (τ : ℝ) : HasDerivAt A₁ (A₂ τ) τ :=
    hasDerivAt_intervalIntegral (G := fun τ θ => fderiv ℝ W (P τ θ) 1)
      (G' := fun τ θ => fderiv ℝ (fderiv ℝ W) (P τ θ) 1 1) _ _ (c1 1) (c2 1 1) hd2 τ
  have hsec {G : ℝ → ℝ → ℝ} (hG : Continuous (fun p : ℝ × ℝ => G p.1 p.2)) (τ : ℝ) :
      Continuous (G τ) := hG.comp (continuous_const.prodMk continuous_id)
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
      ((hsec (G := fun τ θ => fderiv ℝ (fderiv ℝ W) (P τ θ) I I) (c2 I I) τ).intervalIntegrable _ _),
      hper I τ, sub_self]
  -- the second derivative is nonnegative
  have hA₂nn {τ : ℝ} (hτ : Real.exp τ < R) : 0 ≤ A₂ τ := by
    have h1 : A₂ τ = ∫ θ in (-Real.pi)..Real.pi, Δ W (P τ θ) := by
      have h2 (θ : ℝ) : Δ W (P τ θ) = fderiv ℝ (fderiv ℝ W) (P τ θ) 1 1 +
          fderiv ℝ (fderiv ℝ W) (P τ θ) I I := by
        rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
        simp [iteratedFDeriv_two_apply]
      simp only [h2]
      rw [intervalIntegral.integral_add
        ((hsec (G := fun τ θ => fderiv ℝ (fderiv ℝ W) (P τ θ) 1 1) (c2 1 1) τ).intervalIntegrable _ _)
        ((hsec (G := fun τ θ => fderiv ℝ (fderiv ℝ W) (P τ θ) I I) (c2 I I) τ).intervalIntegrable _ _),
        hzero, add_zero]
    rw [h1]
    refine intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ => ?_
    rw [hΔW]
    refine mul_nonneg (hΔ _ ?_) (sq_nonneg _)
    simpa [P, norm_exp] using hτ
  -- `A₁` tends to zero at `-∞`
  have hfW (ζ : ℂ) : fderiv ℝ W ζ 1 = fderiv ℝ v (exp ζ) (exp ζ) := by
    have h1 : HasFDerivAt W ((fderiv ℝ v (exp ζ)).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (exp ζ)).restrictScalars ℝ)) ζ :=
      ((hv.differentiable (by simp)) _).hasFDerivAt.comp ζ
        ((hasDerivAt_exp ζ).hasFDerivAt.restrictScalars ℝ)
    rw [h1.fderiv]; simp
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    ((hv.continuous_fderiv (by simp)).continuousOn (s := Metric.closedBall (0 : ℂ) 1))
  have hA₁lim : Tendsto A₁ atBot (𝓝 0) := by
    have hb : ∀ᶠ τ in atBot, ‖A₁ τ‖ ≤ (M * |Real.pi - -Real.pi|) * Real.exp τ := by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with τ hτ
      have : ‖A₁ τ‖ ≤ (M * Real.exp τ) * |Real.pi - -Real.pi| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
        rw [hfW]
        have hn : ‖exp (P τ θ)‖ = Real.exp τ := by simp [P, norm_exp]
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [hn]
        refine mul_le_mul_of_nonneg_right (hM _ ?_) (Real.exp_pos _).le
        rw [mem_closedBall_zero_iff, hn]
        exact Real.exp_le_one_iff.2 hτ
      linarith
    refine squeeze_zero_norm' hb ?_
    simpa using Real.tendsto_exp_atBot.const_mul (M * |Real.pi - -Real.pi|)
  set T := Real.log ρ with hT
  have hTR : Real.exp T < R := by rw [hT, Real.exp_log hρ]; exact hρR
  have hmono₁ : MonotoneOn A₁ (Iic T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic T)
      (fun τ _ => (hA₁' τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hA₁' τ).differentiableAt.differentiableWithinAt) fun τ hτ => ?_
    rw [(hA₁' τ).deriv]
    rw [interior_Iic] at hτ
    exact hA₂nn ((Real.exp_lt_exp.2 hτ).trans hTR)
  have hA₁nn {τ : ℝ} (hτ : τ ≤ T) : 0 ≤ A₁ τ := by
    refine le_of_tendsto hA₁lim ?_
    filter_upwards [eventually_le_atBot τ] with σ hσ
    exact hmono₁ (hσ.trans hτ) hτ hσ
  have hmono : MonotoneOn A (Iic T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic T)
      (fun τ _ => (hA' τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hA' τ).differentiableAt.differentiableWithinAt) fun τ hτ => ?_
    rw [(hA' τ).deriv]
    rw [interior_Iic] at hτ
    exact hA₁nn (le_of_lt hτ)
  -- the limit of `A` at `-∞`
  have hAlim : Tendsto A atBot (𝓝 (2 * Real.pi * v 0)) := by
    let B : ℝ → ℝ := fun r => ∫ θ in (-Real.pi)..Real.pi, v (r * exp (θ * I))
    have hB : Continuous B := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
      exact hv.continuous.comp (by fun_prop)
    have hB0 : B 0 = 2 * Real.pi * v 0 := by
      simp only [B, ofReal_zero, zero_mul, intervalIntegral.integral_const, smul_eq_mul]; ring
    have hAB : A = fun τ => B (Real.exp τ) := by
      funext τ
      simp only [hA, B, hW, P, exp_add, ofReal_exp]
    rw [hAB, ← hB0]
    exact (hB.tendsto 0).comp Real.tendsto_exp_atBot
  have hfin : 2 * Real.pi * v 0 ≤ A T := by
    refine le_of_tendsto hAlim ?_
    filter_upwards [eventually_le_atBot T] with σ hσ
    exact hmono hσ self_mem_Iic hσ
  refine hfin.trans (le_of_eq ?_)
  simp only [hA, hW, P, exp_add, ← ofReal_exp, hT, Real.exp_log hρ]

/-- The mean value inequality over a disc, for a nonnegative smooth function that is subharmonic
there. -/
theorem subharmonic_disc_mean (hv : ContDiff ℝ ∞ v) {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hΔ : ∀ z ∈ Metric.ball z₀ R, 0 ≤ Δ v z) :
    Real.pi * R ^ 2 * v z₀ ≤ ∫ z in Metric.ball z₀ R, v z := by
  -- move the centre to the origin
  set u : ℂ → ℝ := fun z => v (z + z₀) with hu
  have hus : ContDiff ℝ ∞ u := hv.comp (contDiff_id.add contDiff_const)
  have hΔu (z : ℂ) (hz : ‖z‖ < R) : 0 ≤ Δ u z := by
    have h1 := laplacian_comp_hol (f := v) (φ := fun z => z + z₀) (z := z)
      (hv.contDiffAt.of_le (by simp)) (by fun_prop)
    have h2 : deriv (fun z => z + z₀) z = 1 := by simp
    rw [h2] at h1
    simp only [norm_one, one_pow, mul_one] at h1
    rw [hu, h1]
    exact hΔ _ (by simpa [dist_eq_norm] using hz)
  have hshift : ∫ z in Metric.ball z₀ R, v z = ∫ z in Metric.ball (0 : ℂ) R, u z := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_add_right_eq_self _ z₀]
    congr 1; funext z
    simp only [indicator, Metric.mem_ball, dist_eq_norm, hu, add_sub_cancel_right, sub_zero]
  rw [hshift]
  have hu0 : v z₀ = u 0 := by simp [hu]
  rw [hu0, ← integral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  set g : ℝ × ℝ → ℝ := fun p => p.1 • (Metric.ball (0 : ℂ) R).indicator u
    (Complex.polarCoord.symm p) with hg
  have hset : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := polarCoord_target
  have hsub : Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rw [hset]; exact prod_mono Ioo_subset_Ioi_self subset_rfl
  have hg2 : ∀ p ∈ polarCoord.target \ (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi), g p = 0 := by
    rintro ⟨r, θ⟩ ⟨h1, h2⟩
    rw [hset] at h1
    have hr : 0 < r := h1.1
    have hrR : R ≤ r := by
      by_contra hlt
      exact h2 ⟨⟨hr, not_le.1 hlt⟩, h1.2⟩
    have hnm : Complex.polarCoord.symm (r, θ) ∉ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr]; exact not_lt.2 hrR
    simp only [hg, indicator_of_notMem hnm, smul_zero]
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero polarCoord.open_target.measurableSet hsub
    hg2]
  have hgc : EqOn g (fun p => p.1 * u (p.1 * exp (p.2 * I)))
      (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    have hm : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr.1]; exact hr.2
    have h3 : Complex.polarCoord.symm (r, θ) = r * exp (θ * I) := by
      rw [Complex.polarCoord_symm_apply, exp_mul_I, ofReal_cos, ofReal_sin]
    rw [hg]
    simp only
    rw [indicator_of_mem hm, h3, smul_eq_mul]
  have hcont : Continuous (fun p : ℝ × ℝ => p.1 * u (p.1 * exp (p.2 * I))) :=
    continuous_fst.mul (hus.continuous.comp (by fun_prop))
  have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 * u (p.1 * exp (p.2 * I)))
      (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hgc,
    Measure.volume_eq_prod, setIntegral_prod _ hint]
  have hin (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) R) :
      r * (2 * Real.pi * u 0) ≤ ∫ θ in Ioo (-Real.pi) Real.pi, r * u (r * exp (θ * I)) := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hr.1.le
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact circle_mean_ge hus hΔu hr.1 hr.2
  have hcalc : ∫ r in Ioo (0 : ℝ) R, r * (2 * Real.pi * u 0) = Real.pi * R ^ 2 * u 0 := by
    rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR.le, integral_id]
    ring
  rw [← hcalc]
  have hint' : Integrable (fun p : ℝ × ℝ => p.1 * u (p.1 * exp (p.2 * I)))
      ((volume.restrict (Ioo (0 : ℝ) R)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]; exact hint
  refine setIntegral_mono_on ?_ hint'.integral_prod_left measurableSet_Ioo hin
  exact ((continuous_id.mul continuous_const).continuousOn.integrableOn_compact
    isCompact_Icc).mono_set Ioo_subset_Icc_self

end LaughlinSurface
