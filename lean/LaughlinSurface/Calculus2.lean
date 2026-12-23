-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Weighted

@[expose] public section

/-!
# Second order rules: functions of a real function, and `|f|² exp H` for holomorphic `f`
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

lemma dC_add {F G : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    dC (fun ζ => F ζ + G ζ) z = dC F z + dC G z := by
  simp only [dC, fderiv_fun_add hF hG, _root_.add_apply]; ring

/-- `∂̄ (θ ∘ G) = θ'(G) ∂̄ G` for real functions. -/
lemma dbarC_comp_real {θ : ℝ → ℝ} {G : ℂ → ℝ} {z : ℂ} (hθ : DifferentiableAt ℝ θ (G z))
    (hG : DifferentiableAt ℝ G z) :
    dbarC (fun ζ => (θ (G ζ) : ℂ)) z = ((deriv θ (G z) : ℝ) : ℂ) * dbarC (fun ζ => (G ζ : ℂ)) z := by
  have h1 : HasFDerivAt (fun ζ => (θ (G ζ) : ℂ))
      (ofRealCLM.comp (deriv θ (G z) • fderiv ℝ G z)) z :=
    ofRealCLM.hasFDerivAt.comp z (hθ.hasDerivAt.comp_hasFDerivAt z hG.hasFDerivAt)
  have h2 : HasFDerivAt (fun ζ => (G ζ : ℂ)) (ofRealCLM.comp (fderiv ℝ G z)) z :=
    ofRealCLM.hasFDerivAt.comp z hG.hasFDerivAt
  simp only [dbarC, h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, _root_.smul_apply,
    ofRealCLM_apply, smul_eq_mul]
  push_cast; ring

/-- `∂ (θ ∘ G) = θ'(G) ∂ G` for real functions. -/
lemma dC_comp_real {θ : ℝ → ℝ} {G : ℂ → ℝ} {z : ℂ} (hθ : DifferentiableAt ℝ θ (G z))
    (hG : DifferentiableAt ℝ G z) :
    dC (fun ζ => (θ (G ζ) : ℂ)) z = ((deriv θ (G z) : ℝ) : ℂ) * dC (fun ζ => (G ζ : ℂ)) z := by
  have h1 : HasFDerivAt (fun ζ => (θ (G ζ) : ℂ))
      (ofRealCLM.comp (deriv θ (G z) • fderiv ℝ G z)) z :=
    ofRealCLM.hasFDerivAt.comp z (hθ.hasDerivAt.comp_hasFDerivAt z hG.hasFDerivAt)
  have h2 : HasFDerivAt (fun ζ => (G ζ : ℂ)) (ofRealCLM.comp (fderiv ℝ G z)) z :=
    ofRealCLM.hasFDerivAt.comp z hG.hasFDerivAt
  simp only [dC, h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, _root_.smul_apply,
    ofRealCLM_apply, smul_eq_mul]
  push_cast; ring

/-- For a real function `∂ G` is the conjugate of `∂̄ G`. -/
lemma dC_real {G : ℂ → ℝ} {z : ℂ} (hG : DifferentiableAt ℝ G z) :
    dC (fun ζ => (G ζ : ℂ)) z = conj (dbarC (fun ζ => (G ζ : ℂ)) z) := by
  have h2 : HasFDerivAt (fun ζ => (G ζ : ℂ)) (ofRealCLM.comp (fderiv ℝ G z)) z :=
    ofRealCLM.hasFDerivAt.comp z hG.hasFDerivAt
  simp only [dC, dbarC, h2.fderiv, ContinuousLinearMap.comp_apply, ofRealCLM_apply, map_mul,
    map_add, conj_ofReal, conj_I, map_div₀, map_one, map_ofNat]
  ring

lemma contDiffAt_dbarC {F : ℂ → ℂ} {z : ℂ} (hF : ContDiffAt ℝ 2 F z) :
    ContDiffAt ℝ 1 (dbarC F) z := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ F) z := hF.fderiv_right (by norm_num)
  have hv (v : ℂ) : ContDiffAt ℝ 1 (fun ζ => fderiv ℝ F ζ v) z := hd.clm_apply contDiffAt_const
  exact contDiffAt_const.mul ((hv 1).add (contDiffAt_const.mul (hv I)))

lemma contDiffAt_ofReal {G : ℂ → ℝ} {z : ℂ} {n : WithTop ℕ∞} (hG : ContDiffAt ℝ n G z) :
    ContDiffAt ℝ n (fun ζ => (G ζ : ℂ)) z := ofRealCLM.contDiff.contDiffAt.comp z hG

/-- `Δ (θ ∘ G) = 4 θ''(G) |∂̄ G|² + θ'(G) Δ G`. -/
lemma laplacian_comp_real {θ : ℝ → ℝ} {G : ℂ → ℝ} {z : ℂ} (hθ : ContDiffAt ℝ 2 θ (G z))
    (hG : ContDiffAt ℝ 2 G z) :
    Δ (fun ζ => θ (G ζ)) z =
      4 * deriv (deriv θ) (G z) * ‖dbarC (fun ζ => (G ζ : ℂ)) z‖ ^ 2 +
        deriv θ (G z) * Δ G z := by
  have hc : ContDiffAt ℝ 2 (fun ζ => θ (G ζ)) z := hθ.comp z hG
  have hGc := contDiffAt_ofReal hG
  have hGd : DifferentiableAt ℝ G z := hG.differentiableAt (by norm_num)
  have hθ' : DifferentiableAt ℝ (deriv θ) (G z) := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ θ) (G z) := hθ.fderiv_right (by norm_num)
    have h2 : ContDiffAt ℝ 1 (fun s => fderiv ℝ θ s 1) (G z) := h1.clm_apply contDiffAt_const
    simpa using h2.differentiableAt (by norm_num)
  apply Complex.ofReal_injective
  rw [laplacian_ofReal hc, laplacian_eq_dC_dbarC (contDiffAt_ofReal hc)]
  have hev : dbarC (fun ζ => ((θ (G ζ) : ℝ) : ℂ)) =ᶠ[𝓝 z]
      fun ζ => ((deriv θ (G ζ) : ℝ) : ℂ) * dbarC (fun ζ => (G ζ : ℂ)) ζ := by
    have e1 : ∀ᶠ ζ in 𝓝 z, ContDiffAt ℝ 2 G ζ := hG.eventually (by simp)
    have e2 : ∀ᶠ s in 𝓝 (G z), ContDiffAt ℝ 2 θ s := hθ.eventually (by simp)
    filter_upwards [e1, hG.continuousAt.eventually e2] with ζ h1 h2
    exact dbarC_comp_real (h2.differentiableAt (by norm_num)) (h1.differentiableAt (by norm_num))
  have hd1 : DifferentiableAt ℝ (fun ζ => ((deriv θ (G ζ) : ℝ) : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z (hθ'.comp z hGd)
  have hd2 : DifferentiableAt ℝ (dbarC (fun ζ => (G ζ : ℂ))) z :=
    (contDiffAt_dbarC hGc).differentiableAt (by norm_num)
  rw [dC_congr hev, dC_mul hd1 hd2, dC_comp_real hθ' hGd, dC_real hGd]
  push_cast
  rw [laplacian_ofReal hG, laplacian_eq_dC_dbarC hGc, ← conj_mul']
  ring

lemma dbarC_conj_hol {φ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℂ φ z) :
    dbarC (fun ζ => conj (φ ζ)) z = conj (deriv φ z) := by
  have h1 : fderiv ℝ (fun ζ => conj (φ ζ)) z = (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ φ z) :=
    ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z (hφ.restrictScalars ℝ).hasFDerivAt).fderiv
  have h2 : (fderiv ℂ φ z) I = I * (fderiv ℂ φ z) 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  simp only [dbarC, h1, ContinuousLinearMap.comp_apply, hφ.fderiv_restrictScalars ℝ,
    ContinuousLinearMap.coe_restrictScalars', h2]
  simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_mul, conj_I,
    fderiv_apply_one_eq_deriv]
  linear_combination (-1 / 2 * conj (deriv φ z)) * I_mul_I

/-- `|f|² exp H` is subharmonic where `f` is holomorphic and `H` is subharmonic. -/
lemma laplacian_normSq_exp_nonneg {f : ℂ → ℂ} {H : ℂ → ℝ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hH : ContDiffAt ℝ 2 H z) (hΔ : 0 ≤ Δ H z) :
    0 ≤ Δ (fun ζ => ‖f ζ‖ ^ 2 * Real.exp (H ζ)) z := by
  have hf2 : ContDiffAt ℝ 2 f z := (hf.contDiffAt (n := 2)).restrict_scalars ℝ
  have hE : ContDiffAt ℝ 2 (fun ζ => Real.exp (H ζ)) z := hH.exp
  have hv : ContDiffAt ℝ 2 (fun ζ => ‖f ζ‖ ^ 2 * Real.exp (H ζ)) z := (hf2.norm_sq ℂ).mul hE
  have hfd := hf.differentiableAt
  have hfd' : DifferentiableAt ℂ (deriv f) z := hf.deriv.differentiableAt
  have hHd : DifferentiableAt ℝ H z := hH.differentiableAt (by norm_num)
  have hHc := contDiffAt_ofReal hH
  have hcj {g : ℂ → ℂ} (hg : DifferentiableAt ℂ g z) :
      DifferentiableAt ℝ (fun ζ => conj (g ζ)) z :=
    (conjCLE.differentiableAt).comp z (hg.restrictScalars ℝ)
  have hEd : DifferentiableAt ℝ (fun ζ => ((Real.exp (H ζ) : ℝ) : ℂ)) z :=
    (contDiffAt_ofReal hE).differentiableAt (by norm_num)
  have hHb : DifferentiableAt ℝ (dbarC (fun ζ => (H ζ : ℂ))) z :=
    (contDiffAt_dbarC hHc).differentiableAt (by norm_num)
  have hev : dbarC (fun ζ => ((‖f ζ‖ ^ 2 * Real.exp (H ζ) : ℝ) : ℂ)) =ᶠ[𝓝 z]
      fun ζ => (f ζ * ((Real.exp (H ζ) : ℝ) : ℂ)) *
        (conj (deriv f ζ) + conj (f ζ) * dbarC (fun ζ => (H ζ : ℂ)) ζ) := by
    have e1 : ∀ᶠ ζ in 𝓝 z, AnalyticAt ℂ f ζ := hf.eventually_analyticAt
    have e2 : ∀ᶠ ζ in 𝓝 z, ContDiffAt ℝ 2 H ζ := hH.eventually (by simp)
    filter_upwards [e1, e2] with ζ h1 h2
    have hg : (fun ζ => ((‖f ζ‖ ^ 2 * Real.exp (H ζ) : ℝ) : ℂ)) =
        fun ζ => f ζ * (conj (f ζ) * ((Real.exp (H ζ) : ℝ) : ℂ)) := by
      funext ξ; push_cast; rw [← mul_conj']; ring
    have d1 := h1.differentiableAt
    have d2 : DifferentiableAt ℝ (fun ζ => conj (f ζ)) ζ :=
      (conjCLE.differentiableAt).comp ζ (d1.restrictScalars ℝ)
    have d3 : DifferentiableAt ℝ H ζ := h2.differentiableAt (by norm_num)
    have d4 : DifferentiableAt ℝ (fun ζ => ((Real.exp (H ζ) : ℝ) : ℂ)) ζ :=
      (contDiffAt_ofReal h2.exp).differentiableAt (by norm_num)
    rw [hg, dbarC_mul (d1.restrictScalars ℝ) (d2.fun_mul d4), dbarC_mul d2 d4, dbarC_of_hol d1,
      dbarC_conj_hol d1, HolLine.dbarC_exp d3]
    ring
  have key : ((Δ (fun ζ => ‖f ζ‖ ^ 2 * Real.exp (H ζ)) z : ℝ) : ℂ) =
      ((Real.exp (H z) * (4 * ‖deriv f z + f z * dC (fun ζ => (H ζ : ℂ)) z‖ ^ 2 +
        ‖f z‖ ^ 2 * Δ H z) : ℝ) : ℂ) := by
    rw [laplacian_ofReal hv, laplacian_eq_dC_dbarC (contDiffAt_ofReal hv), dC_congr hev,
      dC_mul (F := fun ζ => f ζ * ((Real.exp (H ζ) : ℝ) : ℂ))
        (G := fun ζ => conj (deriv f ζ) + conj (f ζ) * dbarC (fun ζ => (H ζ : ℂ)) ζ)
        ((hfd.restrictScalars ℝ).fun_mul hEd) ((hcj hfd').fun_add ((hcj hfd).fun_mul hHb)),
      dC_mul (hfd.restrictScalars ℝ) hEd, dC_of_hol hfd]
    have e3 : dC (fun ζ => conj (deriv f ζ) + conj (f ζ) * dbarC (fun ζ => (H ζ : ℂ)) ζ) z =
        conj (f z) * dC (dbarC (fun ζ => (H ζ : ℂ))) z := by
      rw [dC_add (G := fun ζ => conj (f ζ) * dbarC (fun ζ => (H ζ : ℂ)) ζ) (hcj hfd')
        ((hcj hfd).fun_mul hHb), dC_conj_hol hfd', dC_mul (hcj hfd) hHb, dC_conj_hol hfd]; ring
    have e4 : dC (fun ζ => ((Real.exp (H ζ) : ℝ) : ℂ)) z =
        (Real.exp (H z) : ℂ) * dC (fun ζ => (H ζ : ℂ)) z := by
      have := dC_comp_real (θ := Real.exp) Real.differentiableAt_exp hHd
      rwa [Real.deriv_exp] at this
    rw [e3, e4]
    push_cast
    rw [laplacian_ofReal hH, laplacian_eq_dC_dbarC hHc, ← mul_conj', ← mul_conj', dC_real hHd]
    simp only [map_add, map_mul, conj_conj]
    ring
  rw [Complex.ofReal_injective key]
  positivity

end LaughlinSurface
