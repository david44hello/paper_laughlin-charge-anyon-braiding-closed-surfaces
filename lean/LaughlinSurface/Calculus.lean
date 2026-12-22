-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import LaughlinDefs

@[expose] public section

/-!
# Rules for `∂̄`, `∂` and the Laplacian in the plane
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

section rules

variable {F G : ℂ → ℂ} {z : ℂ}

lemma dbarC_congr (h : F =ᶠ[𝓝 z] G) : dbarC F z = dbarC G z := by
  simp only [dbarC, h.fderiv_eq]

lemma dC_congr (h : F =ᶠ[𝓝 z] G) : dC F z = dC G z := by
  simp only [dC, h.fderiv_eq]

lemma dbarC_sub (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    dbarC (fun ζ => F ζ - G ζ) z = dbarC F z - dbarC G z := by
  simp only [dbarC, fderiv_fun_sub hF hG, _root_.sub_apply]; ring

lemma dC_mul (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    dC (fun ζ => F ζ * G ζ) z = dC F z * G z + F z * dC G z := by
  simp only [dC, fderiv_fun_mul hF hG, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]; ring

/-- `∂̄` vanishes on holomorphic functions. -/
lemma dbarC_of_hol (hF : DifferentiableAt ℂ F z) : dbarC F z = 0 := by
  have h := hF.fderiv_restrictScalars ℝ
  simp only [dbarC, h, ContinuousLinearMap.coe_restrictScalars']
  have : (fderiv ℂ F z) I = I * (fderiv ℂ F z) 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [this, ← mul_assoc, I_mul_I]; ring

lemma dC_of_hol (hF : DifferentiableAt ℂ F z) : dC F z = deriv F z := by
  have h := hF.fderiv_restrictScalars ℝ
  simp only [dC, h, ContinuousLinearMap.coe_restrictScalars']
  have : (fderiv ℂ F z) I = I * (fderiv ℂ F z) 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [this, ← mul_assoc, I_mul_I, fderiv_apply_one_eq_deriv]; ring

lemma fderiv_comp_hol {φ : ℂ → ℂ} (hF : DifferentiableAt ℝ F (φ z)) (hφ : DifferentiableAt ℂ φ z)
    (v : ℂ) : fderiv ℝ (fun ζ => F (φ ζ)) z v = fderiv ℝ F (φ z) (deriv φ z * v) := by
  have h1 : fderiv ℝ (fun ζ => F (φ ζ)) z = (fderiv ℝ F (φ z)).comp (fderiv ℝ φ z) :=
    fderiv_comp z hF (hφ.restrictScalars ℝ)
  rw [h1, hφ.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  congr 1
  rw [← fderiv_apply_one_eq_deriv, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

lemma real_lin (T : ℂ →L[ℝ] ℂ) (a : ℂ) : T a = a.re * T 1 + a.im * T I := by
  conv_lhs => rw [← re_add_im a]
  have h1 : ((a.re : ℂ)) = a.re • (1 : ℂ) := by simp
  have h2 : (a.im : ℂ) * I = a.im • I := by simp
  rw [map_add, h2, map_smul, h1, map_smul]
  simp

/-- The chain rule for `∂̄` and a holomorphic change of variable. -/
lemma dbarC_comp_hol {φ : ℂ → ℂ} (hF : DifferentiableAt ℝ F (φ z)) (hφ : DifferentiableAt ℂ φ z) :
    dbarC (fun ζ => F (φ ζ)) z = conj (deriv φ z) * dbarC F (φ z) := by
  simp only [dbarC, fderiv_comp_hol hF hφ]
  rw [real_lin (fderiv ℝ F (φ z)) (deriv φ z * 1), real_lin (fderiv ℝ F (φ z)) (deriv φ z * I)]
  have : conj (deriv φ z) = (deriv φ z).re - (deriv φ z).im * I := by
    apply Complex.ext <;> simp
  rw [this]
  simp only [mul_one, mul_re, mul_im, I_re, I_im, mul_zero, zero_sub, add_zero, zero_add]
  push_cast
  linear_combination (1 / 2 * ((deriv φ z).im : ℂ) * (fderiv ℝ F (φ z)) I) * I_mul_I

/-- The chain rule for `∂` and a holomorphic change of variable. -/
lemma dC_comp_hol {φ : ℂ → ℂ} (hF : DifferentiableAt ℝ F (φ z)) (hφ : DifferentiableAt ℂ φ z) :
    dC (fun ζ => F (φ ζ)) z = deriv φ z * dC F (φ z) := by
  simp only [dC, fderiv_comp_hol hF hφ]
  rw [real_lin (fderiv ℝ F (φ z)) (deriv φ z * 1), real_lin (fderiv ℝ F (φ z)) (deriv φ z * I)]
  have : deriv φ z = (deriv φ z).re + (deriv φ z).im * I := (re_add_im _).symm
  conv_rhs => rw [this]
  simp only [mul_one, mul_re, mul_im, I_re, I_im, mul_zero, zero_sub, add_zero, zero_add]
  push_cast
  linear_combination (1 / 2 * ((deriv φ z).im : ℂ) * (fderiv ℝ F (φ z)) I) * I_mul_I

lemma dC_conj_hol {φ : ℂ → ℂ} (hφ : DifferentiableAt ℂ φ z) :
    dC (fun ζ => conj (φ ζ)) z = 0 := by
  have h1 : fderiv ℝ (fun ζ => conj (φ ζ)) z = (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ φ z) :=
    ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z (hφ.restrictScalars ℝ).hasFDerivAt).fderiv
  have h2 : (fderiv ℂ φ z) I = I * (fderiv ℂ φ z) 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  simp only [dC, h1, ContinuousLinearMap.comp_apply, hφ.fderiv_restrictScalars ℝ,
    ContinuousLinearMap.coe_restrictScalars', h2]
  simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_mul, conj_I]
  linear_combination (1 / 2 * conj ((fderiv ℂ φ z) 1)) * I_mul_I

end rules

section smooth

variable {F : ℂ → ℂ} {U : Set ℂ}

lemma contDiffOn_dbarC (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) : ContDiffOn ℝ ∞ (dbarC F) U := by
  have h1 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ F z) U :=
    hF.fderiv_of_isOpen hU (by simp)
  have h2 (v : ℂ) : ContDiffOn ℝ ∞ (fun z => fderiv ℝ F z v) U := h1.clm_apply contDiffOn_const
  exact contDiffOn_const.mul ((h2 1).add (contDiffOn_const.mul (h2 I)))

lemma contDiffOn_dC (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) : ContDiffOn ℝ ∞ (dC F) U := by
  have h1 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ F z) U :=
    hF.fderiv_of_isOpen hU (by simp)
  have h2 (v : ℂ) : ContDiffOn ℝ ∞ (fun z => fderiv ℝ F z v) U := h1.clm_apply contDiffOn_const
  exact contDiffOn_const.mul ((h2 1).sub (contDiffOn_const.mul (h2 I)))

/-- `Δ = 4 ∂∂̄` for complex functions. -/
lemma laplacian_eq_dC_dbarC {z : ℂ} (hF : ContDiffAt ℝ 2 F z) :
    Δ F z = 4 * dC (dbarC F) z := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ F) z := hF.fderiv_right (by norm_num)
  have hd' : DifferentiableAt ℝ (fderiv ℝ F) z := hd.differentiableAt (by norm_num)
  have hv (v : ℂ) : DifferentiableAt ℝ (fun ζ => fderiv ℝ F ζ v) z :=
    hd'.clm_apply (differentiableAt_const _)
  have hv2 (v u : ℂ) : fderiv ℝ (fun ζ => fderiv ℝ F ζ v) z u = fderiv ℝ (fderiv ℝ F) z u v := by
    rw [fderiv_clm_apply hd' (differentiableAt_const _)]
    simp
  have hsymm : fderiv ℝ (fderiv ℝ F) z 1 I = fderiv ℝ (fderiv ℝ F) z I 1 :=
    (hF.isSymmSndFDerivAt (by simp)) 1 I
  have hdb (u : ℂ) : fderiv ℝ (dbarC F) z u =
      (1 / 2) * (fderiv ℝ (fderiv ℝ F) z u 1 + I * fderiv ℝ (fderiv ℝ F) z u I) := by
    have h1 : HasFDerivAt (dbarC F) ((1 / 2 : ℂ) • (fderiv ℝ (fun ζ => fderiv ℝ F ζ 1) z +
        I • fderiv ℝ (fun ζ => fderiv ℝ F ζ I) z)) z :=
      ((hv 1).hasFDerivAt.add ((hv I).hasFDerivAt.const_mul I)).const_mul (1 / 2 : ℂ)
    rw [h1.fderiv]
    simp only [_root_.smul_apply, _root_.add_apply, hv2, smul_eq_mul]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, dC, hdb]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsymm]
  linear_combination (fderiv ℝ (fderiv ℝ F) z I I) * I_mul_I

lemma laplacian_ofReal {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    ((Δ f z : ℝ) : ℂ) = Δ (fun ζ => (f ζ : ℂ)) z := by
  have := ContDiffAt.laplacian_CLM_comp_left hf (l := ofRealCLM)
  simpa [Function.comp_def] using this.symm

/-- The Laplacian under a holomorphic change of variable. -/
lemma laplacian_comp_hol {f : ℂ → ℝ} {φ : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f (φ z))
    (hφ : AnalyticAt ℂ φ z) :
    Δ (fun ζ => f (φ ζ)) z = Δ f (φ z) * ‖deriv φ z‖ ^ 2 := by
  have hφ2 : ContDiffAt ℝ 2 φ z := (hφ.contDiffAt (n := 2)).restrict_scalars ℝ
  have hfc : ContDiffAt ℝ 2 (fun ζ => (f ζ : ℂ)) (φ z) := ofRealCLM.contDiff.contDiffAt.comp _ hf
  have hcomp : ContDiffAt ℝ 2 (fun ζ => f (φ ζ)) z := hf.comp z hφ2
  have hcompc : ContDiffAt ℝ 2 (fun ζ => ((f (φ ζ) : ℝ) : ℂ)) z := hfc.comp z hφ2
  apply Complex.ofReal_injective
  rw [laplacian_ofReal hcomp]
  push_cast
  rw [laplacian_ofReal hf, laplacian_eq_dC_dbarC hcompc, laplacian_eq_dC_dbarC hfc]
  have hev : dbarC (fun ζ => ((f (φ ζ) : ℝ) : ℂ)) =ᶠ[𝓝 z]
      fun ζ => conj (deriv φ ζ) * dbarC (fun ζ => (f ζ : ℂ)) (φ ζ) := by
    have e1 : ∀ᶠ ζ in 𝓝 z, AnalyticAt ℂ φ ζ := hφ.eventually_analyticAt
    have e2 : ∀ᶠ ζ in 𝓝 (φ z), DifferentiableAt ℝ (fun ζ => (f ζ : ℂ)) ζ :=
      (hfc.eventually (by simp)).mono fun ζ h => h.differentiableAt (by norm_num)
    filter_upwards [e1, hφ.continuousAt.eventually e2] with ζ h1 h2
    exact dbarC_comp_hol (F := fun ζ => (f ζ : ℂ)) h2 h1.differentiableAt
  have hdb : DifferentiableAt ℝ (dbarC (fun ζ => (f ζ : ℂ))) (φ z) := by
    have hd : ContDiffAt ℝ 1 (fderiv ℝ (fun ζ => (f ζ : ℂ))) (φ z) := hfc.fderiv_right (by norm_num)
    have hd' := hd.differentiableAt (by norm_num)
    have hv (v : ℂ) : DifferentiableAt ℝ (fun ζ => fderiv ℝ (fun ζ => (f ζ : ℂ)) ζ v) (φ z) :=
      hd'.clm_apply (differentiableAt_const _)
    exact ((hv 1).add ((hv I).const_mul I)).const_mul (1 / 2)
  have hderiv : DifferentiableAt ℂ (deriv φ) z := hφ.deriv.differentiableAt
  rw [dC_congr hev, dC_mul (F := fun ζ => conj (deriv φ ζ))
    (G := fun ζ => dbarC (fun ζ => (f ζ : ℂ)) (φ ζ))
    ((conjCLE.differentiableAt).comp z (hderiv.restrictScalars ℝ))
    (hdb.comp z (hφ.differentiableAt.restrictScalars ℝ)), dC_conj_hol hderiv,
    dC_comp_hol hdb hφ.differentiableAt]
  have : ((‖deriv φ z‖ : ℂ)) ^ 2 = conj (deriv φ z) * deriv φ z := by
    rw [conj_mul']
  rw [this]; ring

end smooth

end LaughlinSurface
