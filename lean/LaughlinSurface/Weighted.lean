-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Surface
public import LaughlinDefs

@[expose] public section

/-!
# The exponentially weighted estimate

A section `u` orthogonal to all holomorphic sections is the smallest solution of its own `∂̄`
equation. Multiplying it by `exp ψ` gives the smallest solution of a changed equation for the metric
multiplied by `exp (-ψ)`. The `L²` estimate for the changed metric then bounds `u` with the weight
`exp ψ`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

namespace HolLine

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}

/-- A real function times a section. -/
def fmul (ρ : X → ℝ) (s : E.ι → X → ℂ) (i : E.ι) (x : X) : ℂ := (ρ x : ℂ) * s i x

lemma IsSection.fmul {ρ : X → ℝ} (hρ : SmoothFun ρ) {s : E.ι → X → ℂ} (hs : E.IsSection s) :
    E.IsSection (HolLine.fmul ρ s) where
  smooth i := (ofRealCLM.contDiff.comp_contDiffOn (hρ _ (E.chart_hol i))).mul (hs.smooth i)
  change i j x hx := by simp only [HolLine.fmul, hs.change i j x hx]; ring
  zero i x hx := by simp [HolLine.fmul, hs.zero i x hx]

lemma IsSection.sub {s t : E.ι → X → ℂ} (hs : E.IsSection s) (ht : E.IsSection t) :
    E.IsSection (s - t) where
  smooth i := (hs.smooth i).sub (ht.smooth i)
  change i j x hx := by simp only [Pi.sub_apply, hs.change i j x hx, ht.change i j x hx]; ring
  zero i x hx := by simp [hs.zero i x hx, ht.zero i x hx]

lemma dbar_sub {s t : E.ι → X → ℂ} (hs : E.IsSection s) (ht : E.IsSection t) :
    E.dbar (s - t) = E.dbar s - E.dbar t := by
  funext i x
  by_cases hx : x ∈ (E.chart i).source
  · simp only [Pi.sub_apply, dbar_of_mem _ hx]
    exact dbarC_sub (hs.differentiableAt i hx) (ht.differentiableAt i hx)
  · simp [dbar_of_notMem _ hx]

/-- `∂̄ (ρ s) = ρ ∂̄ s + (∂̄ ρ) s`. -/
lemma dbar_fmul {ρ : X → ℝ} (hρ : SmoothFun ρ) {s : E.ι → X → ℂ} (hs : E.IsSection s) {i : E.ι}
    {x : X} (hx : x ∈ (E.chart i).source) :
    E.dbar (fmul ρ s) i x = (ρ x : ℂ) * E.dbar s i x +
      dbarC (fun z => (ρ ((E.chart i).symm z) : ℂ)) (E.chart i x) * s i x := by
  have hd : DifferentiableAt ℝ (fun z => (ρ ((E.chart i).symm z) : ℂ)) (E.chart i x) :=
    ofRealCLM.differentiableAt.comp _ ((hρ.contDiffAt (E.chart_hol i)
      ((E.chart i).map_source hx)).differentiableAt (by simp))
  rw [dbar_of_mem _ hx, dbar_of_mem _ hx]
  have := dbarC_mul hd (hs.differentiableAt i hx)
  simp only [fmul]
  rw [this, (E.chart i).left_inv hx]
  ring

lemma dbarC_exp {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbarC (fun ζ => ((Real.exp (f ζ) : ℝ) : ℂ)) z =
      (Real.exp (f z) : ℂ) * dbarC (fun ζ => (f ζ : ℂ)) z := by
  have h1 : HasFDerivAt (fun ζ => ((Real.exp (f ζ) : ℝ) : ℂ))
      (ofRealCLM.comp (Real.exp (f z) • fderiv ℝ f z)) z :=
    ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt.exp
  have h2 : HasFDerivAt (fun ζ => (f ζ : ℂ)) (ofRealCLM.comp (fderiv ℝ f z)) z :=
    ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt
  simp only [dbarC, h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, _root_.smul_apply,
    ofRealCLM_apply, smul_eq_mul]
  push_cast; ring

namespace HermWeight

variable (w : E.HermWeight)

/-- The metric multiplied by `exp (-ψ)`. -/
def tw (ψ : X → ℝ) (hψ : SmoothFun ψ) : E.HermWeight where
  w i x := w.w i x * Real.exp (-ψ x)
  pos i x hx := mul_pos (w.pos i x hx) (Real.exp_pos _)
  smooth i := (w.smooth i).mul (Real.contDiff_exp.comp_contDiffOn (hψ _ (E.chart_hol i)).neg)
  change i j x hx := by rw [w.change i j x hx]; ring

lemma nsq_tw_fmul (ψ : X → ℝ) (hψ : SmoothFun ψ) (u : E.ι → X → ℂ) (x : X) :
    (w.tw ψ hψ).nsq (fmul (fun x => Real.exp (ψ x)) u) x = w.nsq u x * Real.exp (ψ x) := by
  simp only [nsq, tw, fmul, norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_neg]
  have := (Real.exp_pos (ψ x)).ne'
  field_simp

lemma ip_tw_fmul (ψ : X → ℝ) (hψ : SmoothFun ψ) (t u : E.ι → X → ℂ) (x : X) :
    (w.tw ψ hψ).ip t (fmul (fun x => Real.exp (ψ x)) u) x = w.ip t u x := by
  simp only [ip, tw, fmul, Real.exp_neg]
  have : ((Real.exp (ψ x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (ψ x)).ne'
  push_cast at this ⊢
  field_simp

lemma nsq_add (t v : E.ι → X → ℂ) (x : X) :
    w.nsq (t + v) x = w.nsq t x + w.nsq v x + 2 * (w.ip t v x).re := by
  simp only [nsq, ip, Pi.add_apply]
  rw [re_ofReal_mul, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_add,
    ← conj_re (t _ x * _)]
  simp only [map_mul, conj_conj]
  ring

lemma ip_self (s : E.ι → X → ℂ) (x : X) : w.ip s s x = (w.nsq s x : ℂ) := by
  simp only [ip, nsq]; push_cast; rw [conj_mul']

/-- The curvature of the changed metric. -/
lemma tw_twistedCurvGE {h : SurfMetric X} {c₀ : ℝ} (hc : w.TwistedCurvGE h c₀) {ψ : X → ℝ}
    (hψ : SmoothFun ψ) {b : ℝ}
    (h2 : ∀ c, HolChart c → ∀ z ∈ c.target,
      -b * h.dens c z ≤ (1 / 2) * Δ (fun ζ => ψ (c.symm ζ)) z) :
    (w.tw ψ hψ).TwistedCurvGE h (c₀ - b) := by
  intro i z hz
  have h3 := hc i z hz
  have h4 := h2 _ (E.chart_hol i) z hz
  have hnhds := (E.chart i).open_target.mem_nhds hz
  have hw : ContDiffAt ℝ 2 (fun ζ => -Real.log (w.w i ((E.chart i).symm ζ))) z :=
    ((((w.smooth i).contDiffAt hnhds).log
      (w.pos i _ ((E.chart i).map_target hz)).ne').neg).of_le (by simp)
  have hp : ContDiffAt ℝ 2 (fun ζ => ψ ((E.chart i).symm ζ)) z :=
    (hψ.contDiffAt (E.chart_hol i) hz).of_le (by simp)
  have key : (w.tw ψ hψ).curv i z = w.curv i z +
      (1 / 2) * Δ (fun ζ => ψ ((E.chart i).symm ζ)) z := by
    have hev : (fun ζ => -Real.log ((w.tw ψ hψ).w i ((E.chart i).symm ζ))) =ᶠ[𝓝 z]
        (fun ζ => -Real.log (w.w i ((E.chart i).symm ζ))) + fun ζ => ψ ((E.chart i).symm ζ) := by
      filter_upwards [hnhds] with ζ hζ
      simp only [tw, Pi.add_apply]
      rw [Real.log_mul (w.pos i _ ((E.chart i).map_target hζ)).ne' (Real.exp_pos _).ne',
        Real.log_exp]
      ring
    rw [curv, InnerProductSpace.laplacian_congr_nhds hev |>.eq_of_nhds,
      ContDiffAt.laplacian_add hw hp, curv]
    ring
  rw [key]
  linarith

/-- The squared length of `∂̄ (exp ψ · u)` for the changed metric. -/
lemma nsqForm_tw_le (h : SurfMetric X) {ψ : X → ℝ} (hψ : SmoothFun ψ) {a : ℝ}
    (h1 : ∀ c, HolChart c → ∀ z ∈ c.target,
      2 * ‖dbarC (fun ζ => (ψ (c.symm ζ) : ℂ)) z‖ ^ 2 ≤ a * h.dens c z)
    {u : E.ι → X → ℂ} (hu : E.IsSection u) (hψe : SmoothFun fun x => Real.exp (ψ x)) (x : X) :
    (w.tw ψ hψ).nsqForm h (E.dbar (fmul (fun x => Real.exp (ψ x)) u)) x ≤
      2 * (w.nsqForm h (E.dbar u) x * Real.exp (ψ x)) +
        2 * a * (w.nsq u x * Real.exp (ψ x)) := by
  set i := E.idx x with hi
  have hx : x ∈ (E.chart i).source := E.idx_mem x
  have hz := (E.chart i).map_source hx
  have hd := h.pos _ (E.chart_hol i) _ hz
  have hw := w.pos i x hx
  have hψd : DifferentiableAt ℝ (fun ζ => ψ ((E.chart i).symm ζ)) (E.chart i x) :=
    (hψ.contDiffAt (E.chart_hol i) hz).differentiableAt (by simp)
  have h1x := h1 _ (E.chart_hol i) _ hz
  simp only [nsqForm, nsq, tw, ← hi]
  rw [dbar_fmul hψe hu hx, dbarC_exp hψd, (E.chart i).left_inv hx]
  set D := dbarC (fun ζ => (ψ ((E.chart i).symm ζ) : ℂ)) (E.chart i x)
  set f := E.dbar u i x
  set d := h.dens (E.chart i) (E.chart i x)
  have hexp : ‖(Real.exp (ψ x) : ℂ) * f + (Real.exp (ψ x) : ℂ) * D * u i x‖ ^ 2 ≤
      Real.exp (ψ x) ^ 2 * (2 * ‖f‖ ^ 2 + 2 * (‖D‖ ^ 2 * ‖u i x‖ ^ 2)) := by
    have e1 : (Real.exp (ψ x) : ℂ) * f + (Real.exp (ψ x) : ℂ) * D * u i x =
        (Real.exp (ψ x) : ℂ) * (f + D * u i x) := by ring
    rw [e1, norm_mul, mul_pow, norm_real, Real.norm_eq_abs, Real.abs_exp]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h5 := norm_add_le f (D * u i x)
    rw [norm_mul] at h5
    have h6 : ‖f + D * u i x‖ ^ 2 ≤ (‖f‖ + ‖D‖ * ‖u i x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h5 2
    nlinarith [sq_nonneg (‖f‖ - ‖D‖ * ‖u i x‖)]
  have hD : ‖D‖ ^ 2 * (2 / d) ≤ a := by
    rw [mul_div_assoc', div_le_iff₀ hd]; linarith
  have hexpn : Real.exp (-ψ x) * Real.exp (ψ x) ^ 2 = Real.exp (ψ x) := by
    rw [sq, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  calc w.w i x * Real.exp (-ψ x) *
        ‖(Real.exp (ψ x) : ℂ) * f + (Real.exp (ψ x) : ℂ) * D * u i x‖ ^ 2 * (2 / d)
      ≤ w.w i x * Real.exp (-ψ x) *
        (Real.exp (ψ x) ^ 2 * (2 * ‖f‖ ^ 2 + 2 * (‖D‖ ^ 2 * ‖u i x‖ ^ 2))) * (2 / d) := by
        gcongr
    _ = 2 * (w.w i x * ‖f‖ ^ 2 * (2 / d) * (Real.exp (-ψ x) * Real.exp (ψ x) ^ 2)) +
        2 * (‖D‖ ^ 2 * (2 / d)) *
          (w.w i x * ‖u i x‖ ^ 2 * (Real.exp (-ψ x) * Real.exp (ψ x) ^ 2)) := by ring
    _ ≤ _ := by
        rw [hexpn]
        gcongr

end HermWeight

variable [T2Space X] [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X]
  [MeasurableSpace X] [BorelSpace X]

/-- **The weighted estimate.** Let the twisted curvature be at least `c₀` times the area form, and
let `ψ` be a smooth real function with small gradient and with Laplacian not too negative. If the
smooth section `u` is orthogonal to all holomorphic sections, then
`∫ |u|² exp ψ ≤ (8 / c₀) ∫ |∂̄ u|² exp ψ`. -/
theorem weighted_estimate (F2 : DbarL2Estimate) {h : SurfMetric X} {μ : Measure X}
    (hμ : h.IsArea μ) (w : E.HermWeight) {c₀ : ℝ} (hc₀ : 0 < c₀) (hcurv : w.TwistedCurvGE h c₀)
    {ψ : X → ℝ} (hψ : SmoothFun ψ)
    (h1 : ∀ c, HolChart c → ∀ z ∈ c.target,
      2 * ‖dbarC (fun ζ => (ψ (c.symm ζ) : ℂ)) z‖ ^ 2 ≤ (c₀ / 8) * h.dens c z)
    (h2 : ∀ c, HolChart c → ∀ z ∈ c.target,
      -(c₀ / 2) * h.dens c z ≤ (1 / 2) * Δ (fun ζ => ψ (c.symm ζ)) z)
    {u : E.ι → X → ℂ} (hu : E.IsSection u)
    (horth : ∀ t, E.IsHol t → ∫ x, w.ip t u x ∂μ = 0) :
    ∫ x, w.nsq u x * Real.exp (ψ x) ∂μ ≤
      (8 / c₀) * ∫ x, w.nsqForm h (E.dbar u) x * Real.exp (ψ x) ∂μ := by
  have : IsFiniteMeasure μ := h.finite_area hμ
  have hint {F : X → ℝ} (hF : Continuous F) : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have hψe : SmoothFun fun x => Real.exp (ψ x) :=
    fun c hc => Real.contDiff_exp.comp_contDiffOn (hψ c hc)
  have hec : Continuous fun x => Real.exp (ψ x) := Real.continuous_exp.comp hψ.continuous
  set v := fmul (fun x => Real.exp (ψ x)) u with hv
  have hvs : E.IsSection v := hu.fmul hψe
  set w' := w.tw ψ hψ with hw'
  have hcurv' : w'.TwistedCurvGE h (c₀ / 2) := by
    have := w.tw_twistedCurvGE hcurv hψ (b := c₀ / 2) h2
    rwa [sub_half] at this
  obtain ⟨s, hs, hsv, hsn⟩ := F2 X h μ hμ E w' (c₀ / 2) (by positivity) hcurv' (E.dbar v)
    hvs.dbar_isForm
  -- the difference is holomorphic, hence orthogonal to `v`
  have ht : E.IsHol (s - v) := ⟨hs.sub hvs, by rw [dbar_sub hs hvs, hsv, sub_self]⟩
  have hort : ∫ x, w'.ip (s - v) v x ∂μ = 0 := by
    simp only [hw', hv, w.ip_tw_fmul ψ hψ]
    exact horth _ ht
  have hI : ∫ x, w'.nsq v x ∂μ ≤ ∫ x, w'.nsq s x ∂μ := by
    have hip : Integrable (w'.ip (s - v) v) μ :=
      (w'.continuous_ip ht.1 hvs).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre : ∫ x, (w'.ip (s - v) v x).re ∂μ = 0 := by
      have := integral_re hip
      simp only [RCLike.re_eq_complex_re] at this
      rw [this, hort, zero_re]
    have hsum : ∀ x, w'.nsq s x = (w'.nsq (s - v) x + w'.nsq v x) +
        2 * (w'.ip (s - v) v x).re := fun x => by
      rw [← w'.nsq_add, sub_add_cancel]
    have hrei : Integrable (fun x => (w'.ip (s - v) v x).re) μ := hip.re
    simp only [hsum]
    have e1 := integral_add ((hint (w'.continuous_nsq ht.1)).add (hint (w'.continuous_nsq hvs)))
      (hrei.const_mul 2)
    simp only [Pi.add_apply] at e1
    rw [e1, integral_add (hint (w'.continuous_nsq ht.1))
      (hint (w'.continuous_nsq hvs)), integral_const_mul, hre]
    have : 0 ≤ ∫ x, w'.nsq (s - v) x ∂μ := integral_nonneg fun x => w'.nsq_nonneg _ x
    linarith
  set I₀ := ∫ x, w.nsq u x * Real.exp (ψ x) ∂μ with hI₀
  set J := ∫ x, w.nsqForm h (E.dbar u) x * Real.exp (ψ x) ∂μ with hJ
  have hIv : ∫ x, w'.nsq v x ∂μ = I₀ := by
    simp only [hw', hv, w.nsq_tw_fmul ψ hψ, hI₀]
  have i1 : Integrable (fun x => w.nsqForm h (E.dbar u) x * Real.exp (ψ x)) μ :=
    hint ((w.continuous_nsqForm h hu.dbar_isForm).mul hec)
  have i2 : Integrable (fun x => w.nsq u x * Real.exp (ψ x)) μ :=
    hint ((w.continuous_nsq hu).mul hec)
  have hform : ∫ x, w'.nsqForm h (E.dbar v) x ∂μ ≤ 2 * J + 2 * (c₀ / 8) * I₀ := by
    rw [hJ, hI₀, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul _) (i2.const_mul _)]
    exact integral_mono (hint (w'.continuous_nsqForm h hvs.dbar_isForm))
      ((i1.const_mul _).add (i2.const_mul _)) fun x => w.nsqForm_tw_le h hψ h1 hu hψe x
  have hfin : I₀ ≤ (c₀ / 2)⁻¹ * (2 * J + 2 * (c₀ / 8) * I₀) := by
    rw [← hIv]
    refine (hI.trans hsn).trans ?_
    rw [hIv]
    exact mul_le_mul_of_nonneg_left hform (by positivity)
  have : (c₀ / 2)⁻¹ * (2 * J + 2 * (c₀ / 8) * I₀) = 4 / c₀ * J + I₀ / 2 := by
    field_simp; ring
  rw [this] at hfin
  have h8 : 8 / c₀ * J = 2 * (4 / c₀ * J) := by ring
  rw [h8]; linarith

end HolLine

end LaughlinSurface
