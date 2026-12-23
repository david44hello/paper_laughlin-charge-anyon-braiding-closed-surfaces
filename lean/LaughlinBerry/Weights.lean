-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Three weights for time averages

* `w`: its Fourier transform is one at zero and vanishes outside of `(-δ, δ)`;
* `W`: its Fourier transform is `i / ω` for `|ω| ≥ δ` and zero at zero;
* `f`: its Fourier transform is `1 / ω` for `ω ≥ δ` and zero for `ω ≤ 0`.

All of them decrease faster than any power.

Construction. Let `S` be a smooth step from zero to one on `[0, δ]`, and let `F` be the Schwartz
function with the transform `S'`. Then `f t = ∫_1^∞ λ⁻¹ F (λ t) dλ` has the transform
`∫_1^∞ λ⁻² S' (ω / λ) dλ = S ω / ω`, and its moments are finite by Fubini. The weight `W` is
`i f` plus its conjugate, and `w` is the real part of a Schwartz function whose transform is a bump.
-/

open MeasureTheory Set Complex

noncomputable section

namespace LaughlinBerry

/-- All moments of the weight are finite, with the bounds `M`. -/
def Moments (M : ℕ → ℝ) (w : ℝ → ℂ) : Prop :=
  AEStronglyMeasurable w volume ∧
    ∀ m : ℕ, Integrable (fun t => |t| ^ m * ‖w t‖) ∧ ∫ t, |t| ^ m * ‖w t‖ ≤ M m

namespace Weights

open SchwartzMap FourierTransform

/-- Every smooth function with compact support is the transform of a Schwartz function. -/
theorem exists_schwartz {φ : ℝ → ℂ} (hc : HasCompactSupport φ) (hs : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ∃ F : 𝓢(ℝ, ℂ), ∀ ω : ℝ, ∫ t, F t * exp (I * t * ω) = φ ω := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hc' : HasCompactSupport (fun x : ℝ => φ ((2 * Real.pi) • x)) := hc.comp_smul hpi
  have hs' : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => φ ((2 * Real.pi) • x)) :=
    hs.comp (contDiff_const_smul (2 * Real.pi))
  refine ⟨𝓕 (hc'.toSchwartzMap hs'), fun ω => ?_⟩
  have key : 𝓕⁻ (𝓕 (hc'.toSchwartzMap hs')) = hc'.toSchwartzMap hs' :=
    FourierTransform.fourierInv_fourier_eq _
  have key2 := congrArg (fun G : 𝓢(ℝ, ℂ) => G (ω / (2 * Real.pi))) key
  simp only [fourierInv_coe, Real.fourierInv_eq', HasCompactSupport.toSchwartzMap_toFun,
    smul_eq_mul] at key2
  have e : 2 * Real.pi * (ω / (2 * Real.pi)) = ω := by field_simp
  rw [e] at key2
  rw [← key2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have e2 : 2 * Real.pi * inner ℝ t (ω / (2 * Real.pi)) = t * ω := by
    simp only [RCLike.inner_apply, conj_trivial]
    field_simp
  simp only [e2]
  rw [mul_comm]
  congr 2
  push_cast
  ring

/-- All moments of the dilates `λ⁻¹ F (λ t)` are integrable in `(t, λ)`, for `λ > 1`. -/
theorem dilate_integrable (F : 𝓢(ℝ, ℂ)) (m : ℕ) :
    Integrable (fun p : ℝ × ℝ => ((|p.1| ^ m : ℝ) : ℂ) * ((p.2 : ℂ)⁻¹ * F (p.2 * p.1)))
      (volume.prod (volume.restrict (Ioi 1))) := by
  have hF := F.continuous
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ => ((|p.1| ^ m : ℝ) : ℂ) * ((p.2 : ℂ)⁻¹ * F (p.2 * p.1)))
      (volume.prod (volume.restrict (Ioi 1))) := by
    apply Measurable.aestronglyMeasurable
    have h1 : Measurable fun p : ℝ × ℝ => F (p.2 * p.1) :=
      (hF.comp (continuous_snd.mul continuous_fst)).measurable
    have h2 : Measurable fun p : ℝ × ℝ => ((|p.1| ^ m : ℝ) : ℂ) := by fun_prop
    have h3 : Measurable fun p : ℝ × ℝ => (p.2 : ℂ)⁻¹ := by fun_prop
    exact h2.mul (h3.mul h1)
  have hmom : Integrable (fun t : ℝ => |t| ^ m * ‖F t‖) := by
    simpa using F.integrable_pow_mul volume m
  have hnorm : ∀ y : ℝ, 0 < y → ∀ t : ℝ,
      ‖((|t| ^ m : ℝ) : ℂ) * ((y : ℂ)⁻¹ * F (y * t))‖ =
        (y ^ (m + 1))⁻¹ * (|y * t| ^ m * ‖F (y * t)‖) := by
    intro y hy t
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, abs_mul, mul_pow,
      Real.norm_of_nonneg hy.le, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ |t| ^ m),
      abs_of_pos hy]
    field_simp
    ring
  rw [integrable_prod_iff' hmeas]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : (0 : ℝ) < y := lt_trans one_pos hy
    have h1 : Integrable fun t : ℝ => (y ^ (m + 1))⁻¹ * (|y * t| ^ m * ‖F (y * t)‖) :=
      (hmom.comp_mul_left' hy0.ne').const_mul _
    refine (integrable_norm_iff ?_).1 (h1.congr
      (Filter.Eventually.of_forall fun t => (hnorm y hy0 t).symm))
    have h2 : Continuous fun t : ℝ => ((|t| ^ m : ℝ) : ℂ) * ((y : ℂ)⁻¹ * F (y * t)) := by
      fun_prop
    exact h2.aestronglyMeasurable
  · have h1 : IntegrableOn
        (fun y : ℝ => y ^ (-((m : ℝ) + 2)) * ∫ t, |t| ^ m * ‖F t‖) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by have : (0 : ℝ) ≤ m := m.cast_nonneg
                                       linarith) one_pos).mul_const _
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : (0 : ℝ) < y := lt_trans one_pos hy
    simp only [hnorm y hy0]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun t => |t| ^ m * ‖F t‖) y,
      abs_of_pos (inv_pos.2 hy0), smul_eq_mul, ← mul_assoc]
    congr 1
    rw [Real.rpow_neg hy0.le, show ((m : ℝ) + 2) = ((m + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, ← mul_inv, ← pow_succ]

/-- The superposition of the dilates of `F`. -/
def superpose (F : 𝓢(ℝ, ℂ)) (t : ℝ) : ℂ := ∫ y in Ioi (1 : ℝ), (y : ℂ)⁻¹ * F (y * t)

theorem superpose_aestronglyMeasurable (F : 𝓢(ℝ, ℂ)) :
    AEStronglyMeasurable (superpose F) volume := by
  have h := (dilate_integrable F 0).integral_prod_left.aestronglyMeasurable
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp [superpose]

theorem superpose_moment (F : 𝓢(ℝ, ℂ)) (m : ℕ) :
    Integrable (fun t => |t| ^ m * ‖superpose F t‖) := by
  have h := (dilate_integrable F m).integral_prod_left.norm
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [superpose]
  rw [integral_const_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ |t| ^ m)]

/-- The transform of the superposition is the superposition of the dilated transforms. -/
theorem superpose_transform {F : 𝓢(ℝ, ℂ)} {φ : ℝ → ℂ}
    (hF : ∀ ω : ℝ, ∫ t, F t * exp (I * t * ω) = φ ω) (ω : ℝ) :
    ∫ t, superpose F t * exp (I * t * ω) =
      ∫ y in Ioi (1 : ℝ), ((y : ℂ) ^ 2)⁻¹ * φ (ω / y) := by
  have h0 : Integrable (Function.uncurry fun t y : ℝ =>
      ((y : ℂ)⁻¹ * F (y * t)) * exp (I * t * ω)) (volume.prod (volume.restrict (Ioi 1))) := by
    have h1 : Integrable (fun p : ℝ × ℝ => (p.2 : ℂ)⁻¹ * F (p.2 * p.1))
        (volume.prod (volume.restrict (Ioi 1))) := by
      simpa using dilate_integrable F 0
    refine h1.mul_bdd (c := 1) ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have : Continuous fun p : ℝ × ℝ => exp (I * p.1 * ω) := by fun_prop
      exact this.aestronglyMeasurable
    · have : I * (p.1 : ℂ) * ω = ((p.1 * ω : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
  calc ∫ t, superpose F t * exp (I * t * ω)
      = ∫ t, ∫ y in Ioi (1 : ℝ), ((y : ℂ)⁻¹ * F (y * t)) * exp (I * t * ω) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only [superpose]
        rw [integral_mul_const]
    _ = ∫ y in Ioi (1 : ℝ), ∫ t, ((y : ℂ)⁻¹ * F (y * t)) * exp (I * t * ω) :=
        integral_integral_swap h0
    _ = _ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
        have hy0 : (0 : ℝ) < y := lt_trans one_pos hy
        have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
        have h2 := Measure.integral_comp_mul_left
          (fun s : ℝ => F s * exp (I * s * ((ω / y : ℝ) : ℂ))) y
        rw [hF (ω / y), abs_of_pos (inv_pos.2 hy0)] at h2
        have h3 : ∀ t : ℝ, ((y : ℂ)⁻¹ * F (y * t)) * exp (I * t * ω) =
            (y : ℂ)⁻¹ * (F (y * t) * exp (I * ((y * t : ℝ) : ℂ) * ((ω / y : ℝ) : ℂ))) := by
          intro t
          have : I * ((y * t : ℝ) : ℂ) * ((ω / y : ℝ) : ℂ) = I * t * ω := by
            push_cast
            field_simp
          rw [this, mul_assoc]
        simp only [h3]
        rw [integral_const_mul, h2, Complex.real_smul]
        push_cast
        rw [← mul_assoc, pow_two, mul_inv]

/-- The smooth step from zero to one on the interval `[0, δ]`. -/
def step (δ x : ℝ) : ℝ := Real.smoothTransition (x / δ)

theorem step_contDiff (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (step δ) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ)

theorem step_monotone {δ : ℝ} (hδ : 0 < δ) : Monotone (step δ) := fun _ _ h =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right h hδ.le)

theorem step_zero {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ 0) : step δ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hδ.le)

theorem step_one {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) : step δ x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 hx)

theorem deriv_step_contDiff (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (deriv (step δ)) :=
  (contDiff_infty_iff_deriv.1 (step_contDiff δ)).2

theorem step_hasDerivAt (δ x : ℝ) : HasDerivAt (step δ) (deriv (step δ) x) x :=
  ((step_contDiff δ).differentiable (by simp) x).hasDerivAt

theorem deriv_step_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 ≤ deriv (step δ) x :=
  (step_monotone hδ).deriv_nonneg

theorem deriv_step_zero {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ 0) : deriv (step δ) x = 0 := by
  have h : IsLocalMin (step δ) x := Filter.Eventually.of_forall fun y => by
    rw [step_zero hδ hx]
    exact Real.smoothTransition.nonneg _
  exact h.deriv_eq_zero

theorem deriv_step_zero' {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) : deriv (step δ) x = 0 := by
  have h : IsLocalMax (step δ) x := Filter.Eventually.of_forall fun y => by
    rw [step_one hδ hx]
    exact Real.smoothTransition.le_one _
  exact h.deriv_eq_zero

theorem deriv_step_hasCompactSupport {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (deriv (step δ)) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := 0) (b := δ)) fun x hx => ?_
  by_cases h0 : x ≤ 0
  · exact deriv_step_zero hδ h0
  · refine deriv_step_zero' hδ ?_
    by_contra h1
    exact hx ⟨(not_le.1 h0).le, (not_le.1 h1).le⟩

/-- The superposition of the dilated derivatives of the step is `1 / ω` for `ω ≥ δ`. -/
theorem integral_step {δ ω : ℝ} (hδ : 0 < δ) (hω : δ ≤ ω) :
    ∫ y in Ioi (1 : ℝ), (y ^ 2)⁻¹ * deriv (step δ) (ω / y) = 1 / ω := by
  have hω0 : 0 < ω := lt_of_lt_of_le hδ hω
  have hd : ∀ y ∈ Ici (1 : ℝ), HasDerivAt (fun y => -(1 / ω) * step δ (ω / y))
      ((y ^ 2)⁻¹ * deriv (step δ) (ω / y)) y := by
    intro y hy
    have hy0 : y ≠ 0 := (lt_of_lt_of_le one_pos hy).ne'
    have h1 : HasDerivAt (fun y : ℝ => ω / y) (-ω / y ^ 2) y := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hy0).const_mul ω
    have h2 := ((step_hasDerivAt δ (ω / y)).comp y h1).const_mul (-(1 / ω))
    refine h2.congr_deriv ?_
    field_simp
  have hlim : Filter.Tendsto (fun y => -(1 / ω) * step δ (ω / y)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun y : ℝ => ω / y) Filter.atTop (nhds 0) :=
      Filter.Tendsto.const_div_atTop Filter.tendsto_id ω
    have h2 := (((step_contDiff δ).continuous.tendsto 0).comp h1).const_mul (-(1 / ω))
    simpa [step_zero hδ le_rfl] using h2
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun y _ => mul_nonneg (by positivity) (deriv_step_nonneg hδ _)) hlim]
  rw [div_one, step_one hδ hω]
  ring

/-- The one-sided weight. -/
theorem exists_onesided {δ : ℝ} (hδ : 0 < δ) : ∃ f : ℝ → ℂ,
    AEStronglyMeasurable f volume ∧ (∀ m : ℕ, Integrable (fun t => |t| ^ m * ‖f t‖)) ∧
    (∀ ω : ℝ, ω ≤ 0 → ∫ t, f t * exp (I * t * ω) = 0) ∧
    ∀ ω : ℝ, δ ≤ ω → ∫ t, f t * exp (I * t * ω) = 1 / ω := by
  obtain ⟨F, hF⟩ := exists_schwartz (φ := fun x => ((deriv (step δ) x : ℝ) : ℂ))
    ((deriv_step_hasCompactSupport hδ).comp_left (g := fun x : ℝ => (x : ℂ)) (by simp))
    (Complex.ofRealCLM.contDiff.comp (deriv_step_contDiff δ))
  refine ⟨superpose F, superpose_aestronglyMeasurable F, superpose_moment F, ?_, ?_⟩
  · intro ω hω
    rw [superpose_transform hF ω]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have hy0 : (0 : ℝ) < y := lt_trans one_pos hy
    simp [deriv_step_zero hδ (div_nonpos_of_nonpos_of_nonneg hω hy0.le)]
  · intro ω hω
    rw [superpose_transform hF ω]
    have h := congrArg (fun x : ℝ => (x : ℂ)) (integral_step hδ hω)
    rw [← integral_complex_ofReal] at h
    push_cast at h
    exact h

/-- A Schwartz function whose transform is one at zero and vanishes for `|ω| ≥ δ`. -/
theorem exists_even {δ : ℝ} (hδ : 0 < δ) : ∃ F : 𝓢(ℝ, ℂ),
    (∫ t, F t * exp (I * t * (0 : ℝ)) = 1) ∧
    ∀ ω : ℝ, δ ≤ |ω| → ∫ t, F t * exp (I * t * ω) = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by linarith, by linarith⟩
  obtain ⟨F, hF⟩ := exists_schwartz (φ := fun x => ((b x : ℝ) : ℂ))
    (b.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp))
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨F, ?_, fun ω hω => ?_⟩
  · rw [hF 0, b.one_of_mem_closedBall (Metric.mem_closedBall_self (by simp [b]; linarith))]
    simp
  · rw [hF ω, b.zero_of_le_dist (by simpa [b] using hω)]
    simp

/-- The transform of the conjugate weight. -/
theorem transform_conj (f : ℝ → ℂ) (ω : ℝ) :
    ∫ t, (starRingEnd ℂ) (f t) * exp (I * t * ω) =
      (starRingEnd ℂ) (∫ t, f t * exp (I * t * ((-ω : ℝ) : ℂ))) := by
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
  congr 2
  push_cast
  ring

/-- A weight with finite moments is integrable against the exponentials. -/
theorem integrable_transform {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume)
    (hm : ∀ m : ℕ, Integrable (fun t => |t| ^ m * ‖f t‖)) (ω : ℝ) :
    Integrable fun t : ℝ => f t * exp (I * t * ω) := by
  have h0 : Integrable f := (integrable_norm_iff hf).1 (by simpa using hm 0)
  refine h0.mul_bdd (c := 1) ?_ (Filter.Eventually.of_forall fun t => ?_)
  · have : Continuous fun t : ℝ => exp (I * t * ω) := by fun_prop
    exact this.aestronglyMeasurable
  · have : I * (t : ℂ) * ω = ((t * ω : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]

/-- Twice the real part of a multiple of a weight: measurability, moments, transform. -/
theorem realPart {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume)
    (hm : ∀ m : ℕ, Integrable (fun t => |t| ^ m * ‖f t‖)) (c : ℂ) :
    ∃ g : ℝ → ℂ, AEStronglyMeasurable g volume ∧
      (∀ m : ℕ, Integrable (fun t => |t| ^ m * ‖g t‖)) ∧ (∀ t, (g t).im = 0) ∧
      ∀ ω : ℝ, ∫ t, g t * exp (I * t * ω) = c * (∫ t, f t * exp (I * t * ω)) +
        (starRingEnd ℂ) (c * ∫ t, f t * exp (I * t * ((-ω : ℝ) : ℂ))) := by
  have hfc : AEStronglyMeasurable (fun t => (starRingEnd ℂ) (f t)) volume :=
    Complex.continuous_conj.comp_aestronglyMeasurable hf
  have hmc : ∀ m : ℕ, Integrable (fun t => |t| ^ m * ‖(starRingEnd ℂ) (f t)‖) := by
    simpa using hm
  have hg : AEStronglyMeasurable
      (fun t => c * f t + (starRingEnd ℂ) c * (starRingEnd ℂ) (f t)) volume :=
    (hf.const_mul c).add (hfc.const_mul _)
  refine ⟨fun t => c * f t + (starRingEnd ℂ) c * (starRingEnd ℂ) (f t), hg, fun m => ?_,
    fun t => ?_, fun ω => ?_⟩
  · refine ((hm m).const_mul (2 * ‖c‖)).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · have : Continuous fun t : ℝ => |t| ^ m := by fun_prop
      exact this.aestronglyMeasurable.mul hg.norm
    · rw [Real.norm_of_nonneg (by positivity)]
      have h1 : ‖c * f t + (starRingEnd ℂ) c * (starRingEnd ℂ) (f t)‖ ≤ 2 * ‖c‖ * ‖f t‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul, RCLike.norm_conj]
        ring
      calc _ ≤ |t| ^ m * (2 * ‖c‖ * ‖f t‖) := by gcongr
        _ = _ := by ring
  · simp only [add_im, mul_im, conj_re, conj_im]
    ring
  · have h1 := (integrable_transform hf hm ω).const_mul c
    have h2 := (integrable_transform hfc hmc ω).const_mul ((starRingEnd ℂ) c)
    calc _ = ∫ t, (c * (f t * exp (I * t * ω)) +
          (starRingEnd ℂ) c * ((starRingEnd ℂ) (f t) * exp (I * t * ω))) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          simp only
          ring
      _ = _ := by
          rw [integral_add h1 h2, integral_const_mul, integral_const_mul, transform_conj, map_mul]

end Weights

/-- The three weights exist. The first two are real. -/
theorem exists_weights {δ : ℝ} (hδ : 0 < δ) : ∃ (M : ℕ → ℝ) (w W f : ℝ → ℂ),
    Moments M w ∧ Moments M W ∧ Moments M f ∧ (∀ t, (w t).im = 0) ∧ (∀ t, (W t).im = 0) ∧
    (∫ t, w t = 1) ∧ (∀ ω : ℝ, δ ≤ |ω| → ∫ t, w t * exp (I * t * ω) = 0) ∧
    (∫ t, W t = 0) ∧ (∀ ω : ℝ, δ ≤ |ω| → ∫ t, W t * exp (I * t * ω) = I / ω) ∧
    (∀ ω : ℝ, ω ≤ 0 → ∫ t, f t * exp (I * t * ω) = 0) ∧
    ∀ ω : ℝ, δ ≤ ω → ∫ t, f t * exp (I * t * ω) = 1 / ω := by
  obtain ⟨F, hF0, hF⟩ := Weights.exists_even hδ
  obtain ⟨f, hfm, hf, hfneg, hfpos⟩ := Weights.exists_onesided hδ
  obtain ⟨w, hwm, hw, hwr, hwt⟩ := Weights.realPart F.continuous.aestronglyMeasurable
    (fun m => by simpa using F.integrable_pow_mul volume m) (1 / 2)
  obtain ⟨W, hWm, hW, hWr, hWt⟩ := Weights.realPart hfm hf I
  have pos : ∀ (g : ℝ → ℂ) (m : ℕ), 0 ≤ ∫ t, |t| ^ m * ‖g t‖ := fun g m =>
    integral_nonneg fun t => by positivity
  refine ⟨fun m => (∫ t, |t| ^ m * ‖w t‖) + (∫ t, |t| ^ m * ‖W t‖) + ∫ t, |t| ^ m * ‖f t‖,
    w, W, f, ⟨hwm, fun m => ⟨hw m, ?_⟩⟩, ⟨hWm, fun m => ⟨hW m, ?_⟩⟩, ⟨hfm, fun m => ⟨hf m, ?_⟩⟩,
    hwr, hWr, ?_, ?_, ?_, ?_, hfneg, hfpos⟩
  · linarith [pos w m, pos W m, pos f m]
  · linarith [pos w m, pos W m, pos f m]
  · linarith [pos w m, pos W m, pos f m]
  · have h := hwt 0
    rw [neg_zero, hF0] at h
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    rw [h, map_div₀, map_one, map_ofNat]
    norm_num
  · intro ω hω
    rw [hwt ω, hF ω hω, hF (-ω) (by rwa [abs_neg])]
    simp
  · have h := hWt 0
    rw [neg_zero, hfneg 0 le_rfl] at h
    simpa using h
  · intro ω hω
    rw [hWt ω]
    rcases le_abs.1 hω with h | h
    · rw [hfpos ω h, hfneg (-ω) (by linarith)]
      simp [div_eq_mul_inv]
    · rw [hfneg ω (by linarith), hfpos (-ω) h]
      simp [div_eq_mul_inv]

end LaughlinBerry
