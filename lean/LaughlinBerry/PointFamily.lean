-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.DivFun

@[expose] public section

/-!
# Functions with one zero and one pole

For two points `o`, `x` there is a function `m` with a simple zero at `x` and a simple pole at `o`, and with
`∂̄ m = 2πi b⁰¹ m` for a closed real form `b`. Multiplication by `m` moves a zero of the sections of a line
from `o` to `x` and changes the flux by `b`. Near every point `x` these functions form a smooth family.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace Laplacian
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

/-- The bounded functions on `X`, with the supremum norm. -/
abbrev Bdd (X : Type) : Type := lp (fun _ : X => ℂ) ⊤

/-- A smooth local family of functions with one zero, at the point with the coordinate `ζ`. The period
coordinates of the form are `β ζ`, and `n ζ = r · m ζ` is bounded. -/
structure PointFamily (R : RefSurface) (o : R.X) (r : R.X → ℝ) where
  χ : OpenPartialHomeomorph R.X ℂ
  hol : HolChart χ
  β : ℂ → Fin R.g ⊕ Fin R.g → ℝ
  m : ℂ → R.X → ℂ
  n : ℂ → Bdd R.X
  β_smooth : ContDiffOn ℝ ∞ β χ.target
  n_smooth : ContDiffOn ℝ ∞ n χ.target
  div : ∀ ζ ∈ χ.target, IsDivFun o (χ.symm ζ) (∑ l, β ζ l • R.basis.e l) (m ζ)
  n_eq : ∀ ζ ∈ χ.target, ∀ y, y ≠ o → n ζ y = r y * m ζ y

namespace PointFamily

/-! ### Forms of type `(0,1)` that live in one chart -/

section Push

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {χ χ' : OpenPartialHomeomorph X ℂ}

theorem trans_an (hχ : HolChart χ) (hχ' : HolChart χ') {z : ℂ} (hz : z ∈ χ'.target)
    (hx : χ'.symm z ∈ χ.source) : AnalyticAt ℂ (fun w => χ (χ'.symm w)) z := by
  have h := trans_analyticAt hχ' hχ (χ'.map_target hz) hx
  rwa [χ'.right_inv hz] at h

omit [ChartedSpace ℂ X] in
theorem ev_mem {z : ℂ} (hz : z ∈ χ'.target) {U : Set X} (hU : IsOpen U)
    (hx : χ'.symm z ∈ U) : ∀ᶠ w in 𝓝 z, w ∈ χ'.target ∧ χ'.symm w ∈ U :=
  (χ'.symm.isOpen_inter_preimage hU).mem_nhds ⟨hz, hx⟩

open Classical in
/-- The `(0,1)`-form with the coefficient `k` in the chart `χ`, extended by zero. This is its coefficient in
the chart `χ'`. -/
def push (χ : OpenPartialHomeomorph X ℂ) (k : ℂ → ℂ) (χ' : OpenPartialHomeomorph X ℂ) (z : ℂ) : ℂ :=
  if χ'.symm z ∈ χ.source then k (χ (χ'.symm z)) * conj (deriv (fun w => χ (χ'.symm w)) z) else 0

omit [ChartedSpace ℂ X] in
theorem push_of_mem {k : ℂ → ℂ} {z : ℂ} (h : χ'.symm z ∈ χ.source) :
    push χ k χ' z = k (χ (χ'.symm z)) * conj (deriv (fun w => χ (χ'.symm w)) z) := by
  classical
  exact ite_eq_left h

omit [ChartedSpace ℂ X] in
theorem push_self (k : ℂ → ℂ) {z : ℂ} (hz : z ∈ χ.target) : push χ k χ z = k z := by
  have h := deriv_trans_self (χ.map_target hz)
  rw [χ.right_inv hz] at h
  rw [push_of_mem (χ.map_target hz), χ.right_inv hz, h, map_one, mul_one]

omit [ChartedSpace ℂ X] in
theorem push_off {k : ℂ → ℂ} {K : Set ℂ} (hk : ∀ z ∉ K, k z = 0) {z : ℂ}
    (hz : χ'.symm z ∉ χ.symm '' K) : push χ k χ' z = 0 := by
  classical
  unfold push
  split_ifs with h
  · rw [hk _ fun h' => hz ⟨_, h', χ.left_inv h⟩, zero_mul]
  · rfl

omit [ChartedSpace ℂ X] in
theorem isClosed_disc [T2Space X] {K : Set ℂ} (hK : IsCompact K) (hKc : K ⊆ χ.target) :
    IsClosed (χ.symm '' K) :=
  (hK.image_of_continuousOn (χ.continuousOn_symm.mono hKc)).isClosed

variable (hχ : HolChart χ) (hχ' : HolChart χ')

include hχ hχ' in
theorem push_smooth [T2Space X] {k : ℂ → ℂ} (hk : ContDiff ℝ ∞ k) {K : Set ℂ} (hK : IsCompact K)
    (hKc : K ⊆ χ.target) (hk0 : ∀ z ∉ K, k z = 0) : ContDiffOn ℝ ∞ (push χ k χ') χ'.target := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hx : χ'.symm z ∈ χ.source
  · have h1 := trans_an hχ hχ' hz hx
    have h2 : ContDiffAt ℝ ∞ (fun w => χ (χ'.symm w)) z := (h1.contDiffAt (n := ∞)).restrict_scalars ℝ
    have h3 : ContDiffAt ℝ ∞ (deriv fun w => χ (χ'.symm w)) z :=
      (h1.deriv.contDiffAt (n := ∞)).restrict_scalars ℝ
    have h4 : ContDiffAt ℝ ∞ (fun w => k (χ (χ'.symm w)) * conj (deriv (fun w => χ (χ'.symm w)) w)) z :=
      (hk.contDiffAt.comp z h2).mul (conjCLE.contDiff.contDiffAt.comp z h3)
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [ev_mem hz χ.open_source hx] with w hw
    exact push_of_mem hw.2
  · have hxK : χ'.symm z ∈ (χ.symm '' K)ᶜ := by
      rintro ⟨w, hw, h⟩
      exact hx (h ▸ χ.map_target (hKc hw))
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [ev_mem hz (isClosed_disc hK hKc).isOpen_compl hxK] with w hw
    exact push_off hk0 hw.2

/-- The change of the chart. -/
theorem push_change' {χ₁ χ₂ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) (h₁ : HolChart χ₁)
    (h₂ : HolChart χ₂) (k : ℂ → ℂ) {x : X} (hx : x ∈ χ₁.source ∩ χ₂.source) :
    push χ k χ₁ (χ₁ x) = push χ k χ₂ (χ₂ x) * conj (deriv (fun z => χ₂ (χ₁.symm z)) (χ₁ x)) := by
  classical
  unfold push
  rw [χ₁.left_inv hx.1, χ₂.left_inv hx.2]
  by_cases h : x ∈ χ.source
  · rw [ite_eq_left h, ite_eq_left h, deriv_trans_trans h₁ h₂ hχ hx.1 hx.2 h, map_mul]
    ring
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

include hχ hχ' in
theorem dC_push {k : ℂ → ℂ} (hk : ContDiff ℝ ∞ k) {z : ℂ} (hz : z ∈ χ'.target)
    (hx : χ'.symm z ∈ χ.source) :
    dC (push χ k χ') z = dC k (χ (χ'.symm z)) * ((‖deriv (fun w => χ (χ'.symm w)) z‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := trans_an hχ hχ' hz hx
  have h2 : push χ k χ' =ᶠ[𝓝 z] fun w => k (χ (χ'.symm w)) * conj (deriv (fun w => χ (χ'.symm w)) w) := by
    filter_upwards [ev_mem hz χ.open_source hx] with w hw
    exact push_of_mem hw.2
  have h3 : DifferentiableAt ℝ k (χ (χ'.symm z)) := hk.differentiable (by simp) _
  have h4 : DifferentiableAt ℝ (fun w => k (χ (χ'.symm w))) z :=
    h3.comp z (h1.differentiableAt.restrictScalars ℝ)
  have h5 : DifferentiableAt ℝ (fun w => conj (deriv (fun w => χ (χ'.symm w)) w)) z :=
    conjCLE.differentiableAt.comp z (h1.deriv.differentiableAt.restrictScalars ℝ)
  rw [dC_congr h2, dC_mul h4 h5, dC_conj_hol h1.deriv.differentiableAt,
    dC_comp_hol (F := k) (φ := fun w => χ (χ'.symm w)) h3 h1.differentiableAt]
  have h6 : (((‖deriv (fun w => χ (χ'.symm w)) z‖ ^ 2 : ℝ)) : ℂ) =
      conj (deriv (fun w => χ (χ'.symm w)) z) * deriv (fun w => χ (χ'.symm w)) z := by
    rw [conj_mul']; push_cast; rfl
  rw [h6]
  ring

omit [ChartedSpace ℂ X] in
theorem dC_push_off [T2Space X] {k : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hKc : K ⊆ χ.target) (hk0 : ∀ z ∉ K, k z = 0) {z : ℂ} (hz : z ∈ χ'.target)
    (hx : χ'.symm z ∉ χ.source) : dC (push χ k χ') z = 0 := by
  have hxK : χ'.symm z ∈ (χ.symm '' K)ᶜ := by
    rintro ⟨w, hw, h⟩
    exact hx (h ▸ χ.map_target (hKc hw))
  have h2 : push χ k χ' =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [ev_mem hz (isClosed_disc hK hKc).isOpen_compl hxK] with w hw
    exact push_off hk0 hw.2
  rw [dC_congr h2]
  simp [dC]

end Push

/-! ### Harmonic functions are constant -/

section Harmonic

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

theorem differentiableAt_coe {f : X → ℝ} (hf : SmoothFun f) {χ : OpenPartialHomeomorph X ℂ}
    (hχ : HolChart χ) {z : ℂ} (hz : z ∈ χ.target) :
    DifferentiableAt ℝ (fun ζ => (f (χ.symm ζ) : ℂ)) z :=
  (contDiffAt_ofReal ((hf.contDiffAt hχ hz).of_le (m := 1) (n := ∞) (by simp))).differentiableAt one_ne_zero

theorem dC_dForm {f : X → ℝ} (hf : SmoothFun f) {χ : OpenPartialHomeomorph X ℂ}
    (hχ : HolChart χ) {z : ℂ} (hz : z ∈ χ.target) :
    dC (dbarC fun ζ => (f (χ.symm ζ) : ℂ)) z = ((Δ (fun ζ => f (χ.symm ζ)) z / 4 : ℝ) : ℂ) := by
  have h3 : ContDiffAt ℝ 2 (fun ζ => f (χ.symm ζ)) z := (hf.contDiffAt hχ hz).of_le (by simp)
  have h4 := laplacian_eq_dC_dbarC (contDiffAt_ofReal h3)
  rw [← laplacian_ofReal h3] at h4
  push_cast
  rw [h4]
  ring

theorem dbar_smooth {f : X → ℝ} (hf : SmoothFun f) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) :
    ContDiffOn ℝ ∞ (dbarC fun ζ => (f (χ.symm ζ) : ℂ)) χ.target :=
  contDiffOn_dbarC χ.open_target (ofRealCLM.contDiff.comp_contDiffOn (hf χ hχ))

theorem dC_const_mul (a : ℂ) {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z) :
    dC (fun ζ => a * F ζ) z = a * dC F z := by
  rw [dC_mul (F := fun _ => a) (differentiableAt_const _) hF]
  simp [dC]

/-- **Harmonic functions are constant.** -/
theorem const_of_harmonic [T2Space X] [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X]
    {u : X → ℝ} (hu : SmoothFun u)
    (h : ∀ χ, HolChart χ → ∀ z ∈ χ.target, Δ (fun ζ => u (χ.symm ζ)) z = 0) (p q : X) : u p = u q := by
  let a : closedForms X := ⟨fun χ z => (2 * Real.pi * I)⁻¹ * dbarC (fun ζ => (u (χ.symm ζ) : ℂ)) z, by
    refine ⟨fun χ hχ => contDiffOn_const.mul (dbar_smooth hu hχ), fun χ χ' hχ hχ' x hx => ?_,
      fun χ hχ z hz => ?_⟩
    · change _ * _ = _ * _ * _
      rw [dbarC_change hu hχ hχ' hx.1 hx.2]
      ring
    · change (dC (fun z => (2 * Real.pi * I)⁻¹ * dbarC (fun ζ => (u (χ.symm ζ) : ℂ)) z) z).im = 0
      rw [dC_const_mul _ (((dbar_smooth hu hχ).contDiffAt
        (χ.open_target.mem_nhds hz)).differentiableAt (by simp)), dC_dForm hu hχ hz, h χ hχ z hz]
      simp⟩
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  obtain ⟨p₀, hp₀⟩ := DivFun.norm_const (a := a) (G := fun x => cexp (u x))
    (fun χ hχ => (Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ |>.comp_contDiffOn
      (ofRealCLM.contDiff.comp_contDiffOn (hu χ hχ))) (fun χ hχ z hz => by
      have h1 := differentiableAt_coe hu hχ hz
      have h2 : HasFDerivAt (fun ζ => cexp (u (χ.symm ζ)))
          (cexp (u (χ.symm z)) • fderiv ℝ (fun ζ => (u (χ.symm ζ) : ℂ)) z) z := h1.hasFDerivAt.cexp
      have h3 : a.1 χ z = (2 * Real.pi * I)⁻¹ * dbarC (fun ζ => (u (χ.symm ζ) : ℂ)) z := rfl
      rw [h3, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
      simp only [dbarC, h2.fderiv, _root_.smul_apply, smul_eq_mul]
      ring)
  have h5 : ∀ x, u x = u p₀ := fun x => by
    have h6 := hp₀ x
    rw [Complex.norm_exp, Complex.norm_exp, ofReal_re, ofReal_re] at h6
    exact Real.exp_injective h6
  rw [h5 p, h5 q]

theorem lap_add {u v : X → ℝ} (hu : SmoothFun u) (hv : SmoothFun v) {χ : OpenPartialHomeomorph X ℂ}
    (hχ : HolChart χ) {z : ℂ} (hz : z ∈ χ.target) : Δ (fun ζ => u (χ.symm ζ) + v (χ.symm ζ)) z =
      Δ (fun ζ => u (χ.symm ζ)) z + Δ (fun ζ => v (χ.symm ζ)) z :=
  ContDiffAt.laplacian_add ((hu.contDiffAt hχ hz).of_le (by simp)) ((hv.contDiffAt hχ hz).of_le (by simp))

theorem lap_smul {u : X → ℝ} (hu : SmoothFun u) (t : ℝ) {χ : OpenPartialHomeomorph X ℂ}
    (hχ : HolChart χ) {z : ℂ} (hz : z ∈ χ.target) : Δ (fun ζ => t * u (χ.symm ζ)) z =
      t * Δ (fun ζ => u (χ.symm ζ)) z :=
  InnerProductSpace.laplacian_smul t ((hu.contDiffAt hχ hz).of_le (by simp))

end Harmonic

/-! ### The Poisson equation as a bounded linear operator -/

section Poisson

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
  (h : SurfMetric X) {μ : Measure X} (hμ : h.IsArea μ)

/-- The smooth functions with mean zero. -/
def meanZero : Submodule ℝ (X → ℝ) where
  carrier := {f | SmoothFun f ∧ ∫ x, f x ∂μ = 0}
  zero_mem' := ⟨fun _ _ => contDiffOn_const, by simp⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨TwoForm.smooth_add hf hg, ?_⟩
    change ∫ x, f x + g x ∂μ = 0
    rw [integral_add (TwoForm.integrable_smooth h hμ hf) (TwoForm.integrable_smooth h hμ hg), hf', hg', add_zero]
  smul_mem' := by
    rintro t f ⟨hf, hf'⟩
    refine ⟨TwoForm.smooth_smul hf t, ?_⟩
    change ∫ x, t * f x ∂μ = 0
    rw [integral_const_mul, hf', mul_zero]

include h hμ in
theorem eq_zero_of_harmonic {u : X → ℝ} (hu : SmoothFun u) (h0 : ∫ x, u x ∂μ = 0)
    (hΔ : ∀ χ, HolChart χ → ∀ z ∈ χ.target, Δ (fun ζ => u (χ.symm ζ)) z = 0) (x : X) : u x = 0 := by
  have := h.finite_area hμ
  have := TwoForm.isOpenPos hμ
  have h1 : ∫ y, u y ∂μ = μ.real univ * u x := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun y => const_of_harmonic hu hΔ y x), integral_const,
      smul_eq_mul]
  rw [h1] at h0
  refine (mul_eq_zero.1 h0).resolve_left ?_
  have h2 : 0 < μ.real univ := ENNReal.toReal_pos (isOpen_univ.measure_ne_zero μ univ_nonempty)
    (measure_ne_top μ univ)
  exact h2.ne'

/-- **The solution operator** of the Poisson equation. -/
theorem exists_poissonOp : ∃ (C : ℝ) (P : meanZero h hμ →ₗ[ℝ] (X → ℝ)), 0 ≤ C ∧ ∀ f,
    SmoothFun (P f) ∧ (∀ χ, HolChart χ → ∀ z ∈ χ.target,
      Δ (fun ζ => P f (χ.symm ζ)) z = h.dens χ z * f.1 (χ.symm z)) ∧
    ∀ b : ℝ, (∀ x, |f.1 x| ≤ b) → ∀ x, |P f x| ≤ C * b := by
  obtain ⟨C, hC⟩ := exists_poisson_surface h μ hμ
  choose! P h1 h2 h3 h4 using hC
  have uniq : ∀ {u v : X → ℝ}, SmoothFun u → SmoothFun v → ∫ x, u x ∂μ = 0 → ∫ x, v x ∂μ = 0 →
      (∀ χ, HolChart χ → ∀ z ∈ χ.target, Δ (fun ζ => u (χ.symm ζ)) z = Δ (fun ζ => v (χ.symm ζ)) z) →
      u = v := by
    intro u v hu hv hu0 hv0 huv
    funext x
    have hw : SmoothFun fun x => u x + (-1) * v x := TwoForm.smooth_add hu (TwoForm.smooth_smul hv (-1))
    have h5 := eq_zero_of_harmonic h hμ hw (by
      rw [integral_add (TwoForm.integrable_smooth h hμ hu)
        (TwoForm.integrable_smooth h hμ (TwoForm.smooth_smul hv (-1))), integral_const_mul, hu0, hv0]
      ring) (fun χ hχ z hz => by
        rw [lap_add hu (TwoForm.smooth_smul hv (-1)) hχ hz, lap_smul hv (-1) hχ hz, huv χ hχ z hz]
        ring) x
    linarith
  refine ⟨|C|, {
    toFun := fun f => P f.1
    map_add' := fun f g => ?_
    map_smul' := fun t f => ?_ }, abs_nonneg _, fun f => ⟨h1 _ f.2.1 f.2.2, h3 _ f.2.1 f.2.2,
      fun b hb x => (h4 _ f.2.1 f.2.2 b hb x).trans ?_⟩⟩
  · have hs := (f + g).2
    refine uniq (h1 _ hs.1 hs.2) (TwoForm.smooth_add (h1 _ f.2.1 f.2.2) (h1 _ g.2.1 g.2.2)) (h2 _ hs.1 hs.2) ?_
      fun χ hχ z hz => ?_
    · change ∫ x, P f.1 x + P g.1 x ∂μ = 0
      rw [integral_add (TwoForm.integrable_smooth h hμ (h1 _ f.2.1 f.2.2))
        (TwoForm.integrable_smooth h hμ (h1 _ g.2.1 g.2.2)), h2 _ f.2.1 f.2.2, h2 _ g.2.1 g.2.2, add_zero]
    · change _ = Δ (fun ζ => P f.1 (χ.symm ζ) + P g.1 (χ.symm ζ)) z
      rw [h3 _ hs.1 hs.2 χ hχ z hz, lap_add (h1 _ f.2.1 f.2.2) (h1 _ g.2.1 g.2.2) hχ hz,
        h3 _ f.2.1 f.2.2 χ hχ z hz, h3 _ g.2.1 g.2.2 χ hχ z hz]
      exact mul_add _ _ _
  · have hs := (t • f).2
    refine uniq (h1 _ hs.1 hs.2) (TwoForm.smooth_smul (h1 _ f.2.1 f.2.2) t) (h2 _ hs.1 hs.2) ?_
      fun χ hχ z hz => ?_
    · change ∫ x, t * P f.1 x ∂μ = 0
      rw [integral_const_mul, h2 _ f.2.1 f.2.2, mul_zero]
    · change _ = Δ (fun ζ => t * P f.1 (χ.symm ζ)) z
      rw [h3 _ hs.1 hs.2 χ hχ z hz, lap_smul (h1 _ f.2.1 f.2.2) t hχ hz, h3 _ f.2.1 f.2.2 χ hχ z hz]
      exact mul_left_comm _ _ _
  · have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb x)
    exact mul_le_mul_of_nonneg_right (le_abs_self C) hb0

end Poisson

/-! ### Bounded functions -/

section Bounded

variable {Y : Type}

/-- A bounded function as an element of `Bdd Y`. -/
def toBdd (f : Y → ℂ) (h : ∃ C, ∀ y, ‖f y‖ ≤ C) : Bdd Y :=
  ⟨f, memℓp_infty (by obtain ⟨C, hC⟩ := h; exact ⟨C, by rintro _ ⟨y, rfl⟩; exact hC y⟩)⟩

@[simp] theorem toBdd_apply (f : Y → ℂ) (h : ∃ C, ∀ y, ‖f y‖ ≤ C) (y : Y) : toBdd f h y = f y := rfl

theorem apply_le (f : Bdd Y) (y : Y) : ‖f y‖ ≤ ‖f‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero f y

/-- The value at a point. -/
def evalR (y : Y) : Bdd Y →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => f y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun f => by rw [one_mul]; exact apply_le f y

@[simp] theorem evalR_apply (y : Y) (f : Bdd Y) : evalR y f = f y := rfl

/-- **Extension** of a family of bounded linear functionals, by the theorem of Hahn and Banach. -/
theorem exists_extension {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (D : Submodule ℝ V)
    (T : D →ₗ[ℝ] (Y → ℂ)) {C : ℝ} (hC : 0 ≤ C) (hT : ∀ k y, ‖T k y‖ ≤ C * ‖k‖) :
    ∃ L : V →L[ℝ] Bdd Y, ∀ (k : D) (y : Y), L k y = T k y := by
  let f : Y → D →L[ℝ] ℝ := fun y => LinearMap.mkContinuous
    { toFun := fun k => (T k y).re
      map_add' := fun k k' => by simp
      map_smul' := fun t k => by simp } C fun k => by
        exact (Complex.abs_re_le_norm _).trans (hT k y)
  let g : Y → D →L[ℝ] ℝ := fun y => LinearMap.mkContinuous
    { toFun := fun k => (T k y).im
      map_add' := fun k k' => by simp
      map_smul' := fun t k => by simp } C fun k => by
        exact (Complex.abs_im_le_norm _).trans (hT k y)
  have hf : ∀ y, ‖f y‖ ≤ C := fun y => LinearMap.mkContinuous_norm_le _ hC _
  have hg : ∀ y, ‖g y‖ ≤ C := fun y => LinearMap.mkContinuous_norm_le _ hC _
  choose F hF hF' using fun y => exists_extension_norm_eq D (f y)
  choose G hG hG' using fun y => exists_extension_norm_eq D (g y)
  have key : ∀ v y, ‖((F y v : ℝ) : ℂ) + ((G y v : ℝ) : ℂ) * I‖ ≤ (2 * C) * ‖v‖ := by
    intro v y
    have h1 : ‖F y v‖ ≤ C * ‖v‖ := ((F y).le_opNorm v).trans (by rw [hF' y]; gcongr; exact hf y)
    have h2 : ‖G y v‖ ≤ C * ‖v‖ := ((G y).le_opNorm v).trans (by rw [hG' y]; gcongr; exact hg y)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real]
    linarith
  refine ⟨LinearMap.mkContinuous
    { toFun := fun v => toBdd (fun y => ((F y v : ℝ) : ℂ) + ((G y v : ℝ) : ℂ) * I) ⟨_, key v⟩
      map_add' := fun v v' => by
        ext y
        rw [lp.coeFn_add, Pi.add_apply]
        simp only [toBdd_apply, map_add, ofReal_add]
        ring
      map_smul' := fun t v => by
        ext y
        rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply]
        simp only [toBdd_apply, map_smul, smul_eq_mul, ofReal_mul, real_smul]
        ring } (2 * C) fun v => lp.norm_le_of_forall_le (by positivity) (key v), fun k y => ?_⟩
  change ((F y k : ℝ) : ℂ) + ((G y k : ℝ) : ℂ) * I = T k y
  rw [hF y k, hG y k]
  exact Complex.re_add_im _

/-- The exponential series in `Bdd Y` is the exponential function at every point. -/
theorem exp_apply (f : Bdd Y) (y : Y) : (NormedSpace.exp f : Bdd Y) y = cexp (f y) := by
  let ev : Bdd Y →+* ℂ :=
    { toFun := fun f => f y
      map_one' := by rw [lp.infty_coeFn_one]; rfl
      map_mul' := fun f g => by rw [lp.infty_coeFn_mul]; rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h1 := NormedSpace.map_exp ev (evalR y).continuous f
  rw [Complex.exp_eq_exp_ℂ]
  exact h1

theorem contDiff_expB : ContDiff ℝ ∞ (NormedSpace.exp : Bdd Y → Bdd Y) := by
  have h : AnalyticOnNhd ℝ (NormedSpace.exp : Bdd Y → Bdd Y) univ := fun f _ => NormedSpace.exp_analytic f
  exact contDiffOn_univ.1 (h.contDiffOn (n := ∞) uniqueDiffOn_univ)

/-- The inverse of an element close to one. -/
theorem inverse_near {f : Bdd Y} (hf : ‖f‖ < 1) : ContDiffAt ℝ ∞ Ring.inverse (1 + f) ∧
    ∀ y, (1 + f y) * (Ring.inverse (1 + f) : Bdd Y) y = 1 := by
  have h1 : ‖-f‖ < 1 := by rwa [norm_neg]
  have h2 : IsUnit (1 + f) := by
    have := isUnit_one_sub_of_norm_lt_one h1
    rwa [sub_neg_eq_add] at this
  constructor
  · obtain ⟨u, hu⟩ := h2
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  · intro y
    have h3 := congrArg (fun F : Bdd Y => F y) (Ring.mul_inverse_cancel _ h2)
    simp only [lp.infty_coeFn_mul, lp.infty_coeFn_one, lp.coeFn_add, Pi.mul_apply, Pi.add_apply,
      Pi.one_apply] at h3
    exact h3

end Bounded

/-! ### Harmonic one-forms -/

section HarmForms

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

theorem isDiff_zero : IsDiff (0 : closedForms X) fun _ => 0 := by
  refine ⟨fun χ _ => contDiffOn_const, fun χ _ z _ => ?_⟩
  have h : (0 : closedForms X).1 χ z = 0 := rfl
  rw [h, dbarC_const]

theorem isDiff_add {a b : closedForms X} {f g : X → ℝ} (ha : IsDiff a f) (hb : IsDiff b g) :
    IsDiff (a + b) fun x => f x + g x := by
  refine ⟨fun χ hχ => (ha.1 χ hχ).add (hb.1 χ hχ), fun χ hχ z hz => ?_⟩
  have h1 : (a + b).1 χ z = a.1 χ z + b.1 χ z := rfl
  rw [h1, ha.2 χ hχ z hz, hb.2 χ hχ z hz,
    ← dbarC_add (differentiableAt_coe ha.1 hχ hz) (differentiableAt_coe hb.1 hχ hz)]
  congr 1
  funext ζ
  push_cast
  rfl

theorem isDiff_smul {a : closedForms X} {f : X → ℝ} (ha : IsDiff a f) (r : ℝ) :
    IsDiff (r • a) fun x => r * f x := by
  refine ⟨fun χ hχ => contDiffOn_const.mul (ha.1 χ hχ), fun χ hχ z hz => ?_⟩
  have h1 : (r • a).1 χ z = (r : ℂ) * a.1 χ z := Complex.real_smul
  have h2 := dbarC_mul (F := fun _ => (r : ℂ)) (differentiableAt_const _) (differentiableAt_coe ha.1 hχ hz)
  rw [dbarC_const] at h2
  rw [h1, ha.2 χ hχ z hz]
  have h3 : (fun ζ => ((r * f (χ.symm ζ) : ℝ) : ℂ)) = fun ζ => (r : ℂ) * (f (χ.symm ζ) : ℂ) := by
    funext ζ; push_cast; rfl
  rw [h3, h2]
  ring

variable (X) in
/-- The harmonic forms: in every chart the coefficient is antiholomorphic. The values that have no meaning
are set to zero. -/
def harm : Submodule ℝ (closedForms X) where
  carrier := {c | (∀ χ, HolChart χ → ∀ z ∈ χ.target, dC (c.1 χ) z = 0) ∧
    ∀ χ z, ¬(HolChart χ ∧ z ∈ χ.target) → c.1 χ z = 0}
  zero_mem' := ⟨fun χ _ z _ => by
    have : (0 : closedForms X).1 χ = fun _ => (0 : ℂ) := rfl
    rw [this]
    simp [dC], fun _ _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun χ hχ z hz => ?_, fun χ z hz => ?_⟩
    · have h1 : DifferentiableAt ℝ (a.1 χ) z :=
        ((a.2.1 χ hχ).contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ (b.1 χ) z :=
        ((b.2.1 χ hχ).contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp)
      have h3 : (a + b).1 χ = fun ζ => a.1 χ ζ + b.1 χ ζ := rfl
      rw [h3, dC_add h1 h2, ha χ hχ z hz, hb χ hχ z hz, add_zero]
    · change a.1 χ z + b.1 χ z = 0
      rw [ha' χ z hz, hb' χ z hz, add_zero]
  smul_mem' := by
    rintro t a ⟨ha, ha'⟩
    refine ⟨fun χ hχ z hz => ?_, fun χ z hz => ?_⟩
    · have h1 : DifferentiableAt ℝ (a.1 χ) z :=
        ((a.2.1 χ hχ).contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp)
      have h3 : (t • a).1 χ = fun ζ => (t : ℂ) * a.1 χ ζ := funext fun ζ => Complex.real_smul
      rw [h3, dC_const_mul _ h1, ha χ hχ z hz, mul_zero]
    · change t • a.1 χ z = 0
      rw [ha' χ z hz, smul_zero]

theorem harm_ext {a b : harm X} (H : ∀ χ, HolChart χ → ∀ z ∈ χ.target, a.1.1 χ z = b.1.1 χ z) : a = b := by
  refine Subtype.ext (Subtype.ext ?_)
  funext χ z
  by_cases hz : HolChart χ ∧ z ∈ χ.target
  · exact H χ hz.1 z hz.2
  · rw [a.2.2 χ z hz, b.2.2 χ z hz]

/-- A family of antiholomorphic coefficients is a harmonic form. -/
theorem exists_harm (c : OpenPartialHomeomorph X ℂ → ℂ → ℂ)
    (h1 : ∀ χ, HolChart χ → ContDiffOn ℝ ∞ (c χ) χ.target)
    (h2 : ∀ χ χ', HolChart χ → HolChart χ' → ∀ x ∈ χ.source ∩ χ'.source,
      c χ (χ x) = c χ' (χ' x) * conj (deriv (fun z => χ' (χ.symm z)) (χ x)))
    (h3 : ∀ χ, HolChart χ → ∀ z ∈ χ.target, dC (c χ) z = 0) :
    ∃ a : harm X, ∀ χ, HolChart χ → ∀ z ∈ χ.target, a.1.1 χ z = c χ z := by
  classical
  let c' : OpenPartialHomeomorph X ℂ → ℂ → ℂ := fun χ z => if HolChart χ ∧ z ∈ χ.target then c χ z else 0
  have hc : ∀ χ, HolChart χ → ∀ z ∈ χ.target, c' χ z = c χ z := fun χ hχ z hz => ite_eq_left ⟨hχ, hz⟩
  have hd : ∀ χ, HolChart χ → ∀ z ∈ χ.target, dC (c' χ) z = 0 := fun χ hχ z hz => by
    rw [dC_congr (G := c χ) ?_, h3 χ hχ z hz]
    filter_upwards [χ.open_target.mem_nhds hz] with w hw using hc χ hχ w hw
  refine ⟨⟨⟨c', fun χ hχ => (h1 χ hχ).congr (hc χ hχ), fun χ χ' hχ hχ' x hx => ?_, fun χ hχ z hz => ?_⟩,
    fun χ hχ z hz => hd χ hχ z hz, fun χ z hz => ite_eq_right hz⟩, hc⟩
  · rw [hc χ hχ _ (χ.map_source hx.1), hc χ' hχ' _ (χ'.map_source hx.2), h2 χ χ' hχ hχ' x hx]
  · rw [hd χ hχ z hz, zero_im]

/-- An exact harmonic form is zero. -/
theorem harm_exact [T2Space X] [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X]
    {c : harm X} {f : X → ℝ} (h : IsDiff c.1 f) : c = 0 := by
  have hΔ : ∀ χ, HolChart χ → ∀ z ∈ χ.target, Δ (fun ζ => f (χ.symm ζ)) z = 0 := by
    intro χ hχ z hz
    have h1 := dC_dForm h.1 hχ hz
    have h2 : c.1.1 χ =ᶠ[𝓝 z] dbarC fun ζ => (f (χ.symm ζ) : ℂ) := by
      filter_upwards [χ.open_target.mem_nhds hz] with w hw using h.2 χ hχ w hw
    rw [← dC_congr h2, c.2.1 χ hχ z hz] at h1
    have h3 : (0 : ℝ) = Δ (fun ζ => f (χ.symm ζ)) z / 4 := by exact_mod_cast h1
    linarith
  obtain ⟨p⟩ : Nonempty X := inferInstance
  refine harm_ext fun χ hχ z hz => ?_
  have h4 : (fun ζ => (f (χ.symm ζ) : ℂ)) = fun _ => (f p : ℂ) :=
    funext fun ζ => by rw [const_of_harmonic h.1 hΔ (χ.symm ζ) p]
  rw [h.2 χ hχ z hz, h4, dbarC_const]
  rfl

variable {ι : Type} [Fintype ι] (e : ι → closedForms X)
  (span : ∀ c : closedForms X, ∃ (t : ι → ℝ) (f : X → ℝ), IsDiff (c - ∑ l, t l • e l) f)

include span in
/-- The period coordinates of a harmonic form and the difference to the combination of the basis, as linear
functions of the form. -/
theorem exists_coord : ∃ σ : harm X →ₗ[ℝ] (ι → ℝ) × (X → ℝ),
    ∀ c, IsDiff (c.1 - ∑ l, (σ c).1 l • e l) (σ c).2 := by
  let W : Submodule ℝ (harm X × (ι → ℝ) × (X → ℝ)) :=
    { carrier := {p | IsDiff (p.1.1 - ∑ l, p.2.1 l • e l) p.2.2}
      zero_mem' := by
        have h : ((0 : harm X × (ι → ℝ) × (X → ℝ)).1.1 - ∑ l, (0 : harm X × (ι → ℝ) × (X → ℝ)).2.1 l • e l) =
            (0 : closedForms X) := by simp
        change IsDiff _ _
        rw [h]
        exact isDiff_zero
      add_mem' := by
        intro p q hp hq
        have h : (p + q).1.1 - ∑ l, (p + q).2.1 l • e l =
            (p.1.1 - ∑ l, p.2.1 l • e l) + (q.1.1 - ∑ l, q.2.1 l • e l) := by
          simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
          abel
        change IsDiff _ _
        rw [h]
        exact isDiff_add hp hq
      smul_mem' := by
        intro t p hp
        have h : (t • p).1.1 - ∑ l, (t • p).2.1 l • e l = t • (p.1.1 - ∑ l, p.2.1 l • e l) := by
          simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
            smul_sub, Finset.smul_sum]
        change IsDiff _ _
        rw [h]
        exact isDiff_smul hp t }
  let π : W →ₗ[ℝ] harm X := (LinearMap.fst ℝ _ _).comp W.subtype
  have hπ : LinearMap.range π = ⊤ := LinearMap.range_eq_top.2 fun c => by
    obtain ⟨t, f, h⟩ := span c.1
    exact ⟨⟨(c, t, f), h⟩, rfl⟩
  have : Module.Free ℝ (harm X) := Module.Free.of_basis (Module.Basis.ofVectorSpace ℝ (harm X))
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective hπ
  refine ⟨((LinearMap.snd ℝ _ _).comp W.subtype).comp s, fun c => ?_⟩
  have h1 := (s c).2
  have h2 : (s c).1.1 = c := LinearMap.congr_fun hs c
  change IsDiff ((s c).1.1.1 - _) _ at h1
  rw [h2] at h1
  exact h1

include span in
/-- The harmonic forms are a space of finite dimension. -/
theorem harm_finite [T2Space X] [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X] :
    Module.Finite ℝ (harm X) := by
  obtain ⟨σ, hσ⟩ := exists_coord e span
  refine Module.Finite.of_injective ((LinearMap.fst ℝ _ _).comp σ) ?_
  intro c c' h
  have h2 : (σ c).1 = (σ c').1 := h
  have h1 := isDiff_add (hσ c) (isDiff_smul (hσ c') (-1))
  rw [h2] at h1
  have h3 : (c.1 - ∑ l, (σ c').1 l • e l) + (-1 : ℝ) • (c'.1 - ∑ l, (σ c').1 l • e l) = (c - c').1 := by
    rw [Submodule.coe_sub]
    module
  rw [h3] at h1
  exact sub_eq_zero.1 (harm_exact h1)

end HarmForms

/-! ### Bounded functionals -/

section Functionals

/-- If a separating family of functionals of a linear map is bounded, all functionals are bounded. -/
theorem functional_bounded {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup H]
    [Module ℝ H] [Module.Finite ℝ H] (c : E →ₗ[ℝ] H)
    (sep : ∀ a : H, (∀ ℓ : Module.Dual ℝ H, (∃ C, ∀ k, |ℓ (c k)| ≤ C * ‖k‖) → ℓ a = 0) → a = 0)
    (ℓ : Module.Dual ℝ H) : ∃ C, ∀ k, |ℓ (c k)| ≤ C * ‖k‖ := by
  let Φ : Submodule ℝ (Module.Dual ℝ H) :=
    { carrier := {ℓ | ∃ C, ∀ k, |ℓ (c k)| ≤ C * ‖k‖}
      zero_mem' := ⟨0, fun k => by simp⟩
      add_mem' := by
        rintro ℓ ℓ' ⟨C, hC⟩ ⟨C', hC'⟩
        refine ⟨C + C', fun k => ?_⟩
        rw [LinearMap.add_apply, add_mul]
        exact (abs_add_le _ _).trans (add_le_add (hC k) (hC' k))
      smul_mem' := by
        rintro t ℓ ⟨C, hC⟩
        refine ⟨|t| * C, fun k => ?_⟩
        rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC k) (abs_nonneg t) }
  have h1 : Φ.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    rw [Submodule.mem_dualCoannihilator] at ha
    exact sep a fun ℓ hℓ => ha ℓ hℓ
  have h2 : Φ = ⊤ := by
    have h3 := Subspace.dualCoannihilator_dualAnnihilator_eq (W := Φ)
    rw [← h3, h1, Submodule.dualAnnihilator_bot]
  exact (h2 ▸ Submodule.mem_top : ℓ ∈ Φ)

/-- The same for a family of functions, with one constant. -/
theorem family_bounded {E H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup H]
    [Module ℝ H] [Module.Finite ℝ H] (c : E →ₗ[ℝ] H)
    (hc : ∀ ℓ : Module.Dual ℝ H, ∃ C, ∀ k, |ℓ (c k)| ≤ C * ‖k‖) (σ : H →ₗ[ℝ] (Y → ℝ))
    (hσ : ∀ a, ∃ M, ∀ y, |σ a y| ≤ M) : ∃ C, 0 ≤ C ∧ ∀ k y, |σ (c k) y| ≤ C * ‖k‖ := by
  let b := Module.finBasis ℝ H
  choose C hC using fun j => hc (b.coord j)
  choose M hM using fun j => hσ (b j)
  refine ⟨∑ j, |C j| * |M j|, by positivity, fun k y => ?_⟩
  have h1 : σ (c k) y = ∑ j, b.coord j (c k) * σ (b j) y := by
    conv_lhs => rw [← b.sum_repr (c k)]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.coord_apply]
  rw [h1, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  calc |b.coord j (c k)| * |σ (b j) y| ≤ (|C j| * ‖k‖) * |M j| :=
        mul_le_mul ((hC j k).trans (by gcongr; exact le_abs_self _)) ((hM j y).trans (le_abs_self _))
          (abs_nonneg _) (by positivity)
    _ = _ := by ring

end Functionals

/-! ### Integration by parts in the plane -/

section Plane

theorem integral_fderiv_zero {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (v : ℂ) :
    Integrable (fun z => fderiv ℝ u z v) ∧ ∫ z, fderiv ℝ u z v = 0 := by
  have h1 : Continuous fun z => fderiv ℝ u z v :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : Integrable fun z => fderiv ℝ u z v :=
    h1.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  refine ⟨h2, ?_⟩
  have h3 : Integrable u := hu.continuous.integrable_of_hasCompactSupport hc
  have h4 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ))
    (f := fun _ : ℂ => (1 : ℂ)) (g := u) (v := v) (by simp) (by simpa using h2) (by simpa using h3)
    (fun z _ => differentiableAt_const _) (fun z _ => hu.differentiable (by simp) z)
  simpa using h4

theorem integral_dbarC_zero {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∫ z, dbarC u z = 0 := by
  obtain ⟨a1, a2⟩ := integral_fderiv_zero hu hc 1
  obtain ⟨b1, b2⟩ := integral_fderiv_zero hu hc I
  simp only [dbarC]
  rw [integral_const_mul, integral_add a1 (b1.const_mul I), integral_const_mul, a2, b2]
  simp

theorem integral_dC_zero {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Integrable (dC u) ∧ ∫ z, dC u z = 0 := by
  obtain ⟨a1, a2⟩ := integral_fderiv_zero hu hc 1
  obtain ⟨b1, b2⟩ := integral_fderiv_zero hu hc I
  refine ⟨(a1.sub (b1.const_mul I)).const_mul _, ?_⟩
  simp only [dC]
  rw [integral_const_mul, integral_sub a1 (b1.const_mul I), integral_const_mul, a2, b2]
  simp

variable {φ g : ℂ → ℂ} {T : Set ℂ}

theorem cut_smooth (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hT : IsOpen T) (hs : tsupport φ ⊆ T)
    (hg : ContDiffOn ℝ ∞ g T) :
    ContDiff ℝ ∞ (fun z => φ z * g z) ∧ HasCompactSupport fun z => φ z * g z := by
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, hc.mul_right⟩
  by_cases hz : z ∈ T
  · exact hφ.contDiffAt.mul (hg.contDiffAt (hT.mem_nhds hz))
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds fun h => hz (hs h)] with ζ hζ
    rw [image_eq_zero_of_notMem_tsupport hζ, zero_mul]

theorem dbarC_off {z : ℂ} (hz : z ∉ tsupport φ) : dbarC φ z = 0 := by
  have h : φ =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with ζ hζ
    exact image_eq_zero_of_notMem_tsupport hζ
  rw [dbarC_congr h, dbarC_const]

theorem tsupport_dbarC : tsupport (dbarC φ) ⊆ tsupport φ :=
  closure_minimal (fun z hz => by by_contra h; exact hz (dbarC_off h)) (isClosed_tsupport φ)

theorem smooth_dbarC (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (dbarC φ) :=
  contDiffOn_univ.1 (contDiffOn_dbarC isOpen_univ hφ.contDiffOn)

theorem smooth_dC (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (dC φ) :=
  contDiffOn_univ.1 (contDiffOn_dC isOpen_univ hφ.contDiffOn)

theorem integral_parts (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hT : IsOpen T)
    (hs : tsupport φ ⊆ T) (hg : ContDiffOn ℝ ∞ g T) :
    ∫ z, φ z * dbarC g z = -∫ z, dbarC φ z * g z := by
  obtain ⟨h1, h2⟩ := cut_smooth hφ hc hT hs hg
  obtain ⟨h3, h4⟩ := cut_smooth hφ hc hT hs (contDiffOn_dbarC hT hg)
  have hc' : HasCompactSupport (dbarC φ) := hc.mono' ((subset_tsupport _).trans tsupport_dbarC)
  obtain ⟨h5, h6⟩ := cut_smooth (smooth_dbarC hφ) hc' hT (tsupport_dbarC.trans hs) hg
  have h7 : ∀ z, dbarC (fun z => φ z * g z) z = dbarC φ z * g z + φ z * dbarC g z := fun z => by
    by_cases hz : z ∈ T
    · exact dbarC_mul (hφ.differentiable (by simp) z)
        ((hg.contDiffAt (hT.mem_nhds hz)).differentiableAt (by simp))
    · have hz' : z ∉ tsupport φ := fun h => hz (hs h)
      have h8 : (fun z => φ z * g z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz'] with ζ hζ
        rw [image_eq_zero_of_notMem_tsupport hζ, zero_mul]
      rw [dbarC_congr h8, dbarC_const, dbarC_off hz', image_eq_zero_of_notMem_tsupport hz']
      ring
  have h9 := integral_dbarC_zero h1 h2
  simp only [h7] at h9
  rw [integral_add (h5.continuous.integrable_of_hasCompactSupport h6)
    (h3.continuous.integrable_of_hasCompactSupport h4)] at h9
  linear_combination h9

theorem norm_integral_mul_le (hφ : Continuous φ) (hc : HasCompactSupport φ) {M : ℝ}
    (hM : ∀ z ∈ tsupport φ, ‖g z‖ ≤ M) : ‖∫ z, φ z * g z‖ ≤ (∫ z, ‖φ z‖) * M := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hφ.integrable_of_hasCompactSupport hc).norm.mul_const M)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  by_cases hz : z ∈ tsupport φ
  · exact mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero, zero_mul, zero_mul]

end Plane

/-! ### The coefficients in one chart -/

section Coefs

/-- The pairs of a smooth function that vanishes off `K` and its derivative `∂`, as bounded functions. -/
def coefs (K : Set ℂ) : Submodule ℝ (Bdd ℂ × Bdd ℂ) where
  carrier := {p | ContDiff ℝ ∞ (fun z => p.1 z) ∧ (∀ z ∉ K, p.1 z = 0) ∧ ∀ z, p.2 z = dC (fun w => p.1 w) z}
  zero_mem' := ⟨contDiff_const, fun _ _ => rfl, fun z => by
    have : (fun w => (0 : Bdd ℂ × Bdd ℂ).1 w) = fun _ => (0 : ℂ) := rfl
    rw [this]
    simp [dC]⟩
  add_mem' := by
    rintro p q ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨h1.add h1', fun z hz => ?_, fun z => ?_⟩
    · change p.1 z + q.1 z = 0
      rw [h2 z hz, h2' z hz, add_zero]
    · change p.2 z + q.2 z = dC (fun w => p.1 w + q.1 w) z
      rw [dC_add (h1.differentiable (by simp) z) (h1'.differentiable (by simp) z), h3, h3']
  smul_mem' := by
    rintro t p ⟨h1, h2, h3⟩
    refine ⟨h1.const_smul t, fun z hz => ?_, fun z => ?_⟩
    · change t • p.1 z = 0
      rw [h2 z hz, smul_zero]
    · change t • p.2 z = dC (fun w => t • p.1 w) z
      have h4 : (fun w => t • p.1 w) = fun w => (t : ℂ) * p.1 w := funext fun w => Complex.real_smul
      rw [h4, dC_const_mul _ (h1.differentiable (by simp) z), h3, Complex.real_smul]

theorem coefs_compact {K : Set ℂ} (hK : IsCompact K) (p : coefs K) :
    HasCompactSupport fun z => p.1.1 z := HasCompactSupport.intro hK p.2.2.1

theorem coefs_off {K : Set ℂ} (hK : IsClosed K) (p : coefs K) {z : ℂ} (hz : z ∉ K) : p.1.2 z = 0 := by
  have h : (fun w => p.1.1 w) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hK.isOpen_compl.mem_nhds hz] with w hw using p.2.2.1 w hw
  rw [p.2.2.2 z, dC_congr h]
  simp [dC]

theorem coefs_norm₁ {K : Set ℂ} (p : coefs K) (z : ℂ) : ‖p.1.1 z‖ ≤ ‖p‖ :=
  (apply_le p.1.1 z).trans (norm_fst_le p.1)

theorem coefs_norm₂ {K : Set ℂ} (p : coefs K) (z : ℂ) : ‖p.1.2 z‖ ≤ ‖p‖ :=
  (apply_le p.1.2 z).trans (norm_snd_le p.1)

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The right side of the Poisson equation for one real part of the coefficient. -/
def src (h : SurfMetric X) (χ : OpenPartialHomeomorph X ℂ) (ℓ : ℂ →L[ℝ] ℝ) (b : ℂ → ℂ) : X → ℝ :=
  LaughlinSurface.ext χ fun z => ℓ (4 * b z) / h.dens χ z

theorem src_add (h : SurfMetric X) (χ : OpenPartialHomeomorph X ℂ) (ℓ : ℂ →L[ℝ] ℝ) (b b' : ℂ → ℂ) (x : X) :
    src h χ ℓ (fun z => b z + b' z) x = src h χ ℓ b x + src h χ ℓ b' x := by
  unfold src LaughlinSurface.ext
  split_ifs
  · beta_reduce
    rw [mul_add, map_add, add_div]
  · rw [add_zero]

theorem src_smul (h : SurfMetric X) (χ : OpenPartialHomeomorph X ℂ) (ℓ : ℂ →L[ℝ] ℝ) (t : ℝ) (b : ℂ → ℂ) (x : X) :
    src h χ ℓ (fun z => t • b z) x = t * src h χ ℓ b x := by
  unfold src LaughlinSurface.ext
  split_ifs
  · beta_reduce
    rw [mul_smul_comm, map_smul, smul_eq_mul, mul_div_assoc]
  · rw [mul_zero]

theorem src_bound (h : SurfMetric X) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {K : Set ℂ}
    (hK : IsCompact K) (hKc : K ⊆ χ.target) (ℓ : ℂ →L[ℝ] ℝ) : ∃ C, 0 ≤ C ∧ ∀ (p : coefs K) (x : X),
      |src h χ ℓ (fun z => p.1.2 z) x| ≤ C * ‖p‖ := by
  obtain ⟨m, hm0, hm⟩ := hK.exists_forall_le' ((h.smooth χ hχ).continuousOn.mono hKc) (a := 0)
    fun z hz => h.pos χ hχ z (hKc hz)
  refine ⟨‖ℓ‖ * 4 / m, by positivity, fun p x => ?_⟩
  unfold src LaughlinSurface.ext
  split_ifs with hx
  · beta_reduce
    by_cases hz : χ x ∈ K
    · have h1 : |ℓ (4 * p.1.2 (χ x))| ≤ ‖ℓ‖ * 4 * ‖p‖ := by
        refine (ℓ.le_opNorm _).trans ?_
        rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num, ← mul_assoc]
        gcongr
        exact coefs_norm₂ p _
      rw [abs_div, abs_of_pos (h.pos χ hχ _ (hKc hz)), div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) h1 hm0 (hm _ hz)
    · rw [coefs_off hK.isClosed p hz]
      simp only [mul_zero, map_zero, zero_div, abs_zero]
      positivity
  · rw [abs_zero]
    positivity

variable [T2Space X] [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X]
  [BorelSpace X] (h : SurfMetric X) {μ : Measure X} (hμ : h.IsArea μ)

omit [ConnectedSpace X] in
theorem src_mem {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {K : Set ℂ}
    (hK : IsCompact K) (hKc : K ⊆ χ.target) (ℓ : ℂ →L[ℝ] ℝ) (p : coefs K) :
    src h χ ℓ (fun z => p.1.2 z) ∈ meanZero h hμ := by
  have hp2 : (fun z => p.1.2 z) = dC fun w => p.1.1 w := funext p.2.2.2
  have hs2 : ContDiff ℝ ∞ fun z => p.1.2 z := by rw [hp2]; exact smooth_dC p.2.1
  have h0 : ∀ z ∉ K, ℓ (4 * p.1.2 z) / h.dens χ z = 0 := fun z hz => by
    rw [coefs_off hK.isClosed p hz]; simp
  have hsm : SmoothFun (src h χ ℓ fun z => p.1.2 z) := by
    refine ext_smooth hχ (contDiff_iff_contDiffAt.2 fun z => ?_) hK hKc h0
    by_cases hz : z ∈ χ.target
    · exact (ℓ.contDiff.contDiffAt.comp z (contDiff_const.mul hs2).contDiffAt).div (h.contDiffAt hχ hz)
        (h.pos χ hχ z hz).ne'
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKc h)] with w hw using h0 w hw
  refine ⟨hsm, ?_⟩
  have h1 : ∫ x in χ.source ∩ χ ⁻¹' χ.target, src h χ ℓ (fun z => p.1.2 z) x ∂μ =
      ∫ x, src h χ ℓ (fun z => p.1.2 z) x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      ite_eq_right fun hx' => hx ⟨hx', χ.map_source hx'⟩
  rw [← h1, hμ.setIntegral_eq hχ χ.open_target subset_rfl hsm.continuous]
  have h2 : ∫ z in χ.target, h.dens χ z * src h χ ℓ (fun z => p.1.2 z) (χ.symm z) =
      ∫ z in χ.target, ℓ (4 * p.1.2 z) := by
    refine setIntegral_congr_fun χ.open_target.measurableSet fun z hz => ?_
    simp only [src]
    rw [ext_of_mem _ (χ.map_target hz), χ.right_inv hz, mul_div_cancel₀ _ (h.pos χ hχ z hz).ne']
  have h3 : ∫ z in χ.target, ℓ (4 * p.1.2 z) = ∫ z, ℓ (4 * p.1.2 z) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [coefs_off hK.isClosed p fun h => hz (hKc h)]; simp
  obtain ⟨h4, h5⟩ := integral_dC_zero p.2.1 (coefs_compact hK p)
  rw [← hp2] at h4 h5
  rw [h2, h3, ℓ.integral_comp_comm (h4.const_mul 4), integral_const_mul, h5, mul_zero, map_zero]

end Coefs

/-! ### The decomposition of Hodge for the coefficients in one chart -/

section Hodge

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
  (h : SurfMetric X) {μ : Measure X} (hμ : h.IsArea μ)

include h hμ in
/-- The form with the coefficient `k` is `∂̄ v` plus `2πi` times a harmonic form, with `v` bounded by `k` and
`∂ k`. -/
theorem exists_split {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {K : Set ℂ}
    (hK : IsCompact K) (hKc : K ⊆ χ.target) :
    ∃ (C : ℝ) (v : coefs K →ₗ[ℝ] (X → ℂ)) (c : coefs K →ₗ[ℝ] harm X), 0 ≤ C ∧
      (∀ k x, ‖v k x‖ ≤ C * ‖k‖) ∧
      (∀ k χ', HolChart χ' → ContDiffOn ℝ ∞ (fun z => v k (χ'.symm z)) χ'.target) ∧
      ∀ k χ', HolChart χ' → ∀ z ∈ χ'.target, 2 * Real.pi * I * (c k).1.1 χ' z =
        push χ (fun z => k.1.1 z) χ' z - dbarC (fun ζ => v k (χ'.symm ζ)) z := by
  obtain ⟨C₀, P, hC₀, hP⟩ := exists_poissonOp h hμ
  let q : (ℂ →L[ℝ] ℝ) → coefs K →ₗ[ℝ] meanZero h hμ := fun ℓ =>
    { toFun := fun p => ⟨src h χ ℓ fun z => p.1.2 z, src_mem h hμ hχ hK hKc ℓ p⟩
      map_add' := fun p p' => Subtype.ext (funext fun x => src_add h χ ℓ _ _ x)
      map_smul' := fun t p => Subtype.ext (funext fun x => src_smul h χ ℓ t _ x) }
  obtain ⟨C₁, hC₁, b₁⟩ := src_bound h hχ hK hKc reCLM
  obtain ⟨C₂, hC₂, b₂⟩ := src_bound h hχ hK hKc imCLM
  let v₁ : coefs K →ₗ[ℝ] (X → ℝ) := P.comp (q reCLM)
  let v₂ : coefs K →ₗ[ℝ] (X → ℝ) := P.comp (q imCLM)
  have s₁ : ∀ k, SmoothFun (v₁ k) := fun k => (hP (q reCLM k)).1
  have s₂ : ∀ k, SmoothFun (v₂ k) := fun k => (hP (q imCLM k)).1
  have l₁ : ∀ k χ', HolChart χ' → ∀ z ∈ χ'.target, Δ (fun ζ => v₁ k (χ'.symm ζ)) z =
      h.dens χ' z * src h χ reCLM (fun z => k.1.2 z) (χ'.symm z) := fun k => (hP (q reCLM k)).2.1
  have l₂ : ∀ k χ', HolChart χ' → ∀ z ∈ χ'.target, Δ (fun ζ => v₂ k (χ'.symm ζ)) z =
      h.dens χ' z * src h χ imCLM (fun z => k.1.2 z) (χ'.symm z) := fun k => (hP (q imCLM k)).2.1
  let v : coefs K →ₗ[ℝ] (X → ℂ) :=
    { toFun := fun k x => (v₁ k x : ℂ) + I * (v₂ k x : ℂ)
      map_add' := fun k k' => by
        funext x
        simp only [map_add, Pi.add_apply, ofReal_add]
        ring
      map_smul' := fun t k => by
        funext x
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, ofReal_mul, RingHom.id_apply, real_smul]
        ring }
  have hvd : ∀ k χ', HolChart χ' → ∀ z ∈ χ'.target, dbarC (fun ζ => v k (χ'.symm ζ)) z =
      dbarC (fun ζ => (v₁ k (χ'.symm ζ) : ℂ)) z + I * dbarC (fun ζ => (v₂ k (χ'.symm ζ) : ℂ)) z := by
    intro k χ' hχ' z hz
    have d1 := differentiableAt_coe (s₁ k) hχ' hz
    have d2 := differentiableAt_coe (s₂ k) hχ' hz
    change dbarC (fun ζ => (v₁ k (χ'.symm ζ) : ℂ) + I * (v₂ k (χ'.symm ζ) : ℂ)) z = _
    rw [dbarC_add d1 (d2.const_mul I), dbarC_mul (F := fun _ => I) (differentiableAt_const _) d2, dbarC_const]
    ring
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  let raw : coefs K → OpenPartialHomeomorph X ℂ → ℂ → ℂ := fun k χ' z =>
    (2 * Real.pi * I)⁻¹ * (push χ (fun z => k.1.1 z) χ' z - (dbarC (fun ζ => (v₁ k (χ'.symm ζ) : ℂ)) z +
      I * dbarC (fun ζ => (v₂ k (χ'.symm ζ) : ℂ)) z))
  have hraw : ∀ k, ∃ a : harm X, ∀ χ', HolChart χ' → ∀ z ∈ χ'.target, a.1.1 χ' z = raw k χ' z := by
    intro k
    refine exists_harm (raw k) (fun χ' hχ' => ?_) (fun χ₁ χ₂ h₁ h₂ x hx => ?_) fun χ' hχ' z hz => ?_
    · exact contDiffOn_const.mul ((push_smooth hχ hχ' k.2.1 hK hKc k.2.2.1).sub
        ((dbar_smooth (s₁ k) hχ').add (contDiffOn_const.mul (dbar_smooth (s₂ k) hχ'))))
    · simp only [raw]
      rw [push_change' hχ h₁ h₂ _ hx, dbarC_change (s₁ k) h₁ h₂ hx.1 hx.2, dbarC_change (s₂ k) h₁ h₂ hx.1 hx.2]
      ring
    · have e1 : DifferentiableAt ℝ (push χ (fun z => k.1.1 z) χ') z :=
        ((push_smooth hχ hχ' k.2.1 hK hKc k.2.2.1).contDiffAt (χ'.open_target.mem_nhds hz)).differentiableAt
          (by simp)
      have e2 : DifferentiableAt ℝ (dbarC fun ζ => (v₁ k (χ'.symm ζ) : ℂ)) z :=
        ((dbar_smooth (s₁ k) hχ').contDiffAt (χ'.open_target.mem_nhds hz)).differentiableAt (by simp)
      have e3 : DifferentiableAt ℝ (dbarC fun ζ => (v₂ k (χ'.symm ζ) : ℂ)) z :=
        ((dbar_smooth (s₂ k) hχ').contDiffAt (χ'.open_target.mem_nhds hz)).differentiableAt (by simp)
      have e4 : raw k χ' = fun z => (2 * Real.pi * I)⁻¹ * (push χ (fun z => k.1.1 z) χ' z +
          (-1 : ℂ) * (dbarC (fun ζ => (v₁ k (χ'.symm ζ) : ℂ)) z +
            I * dbarC (fun ζ => (v₂ k (χ'.symm ζ) : ℂ)) z)) := by
        funext w; simp only [raw]; ring
      have e5 : DifferentiableAt ℝ (fun z => dbarC (fun ζ => (v₁ k (χ'.symm ζ) : ℂ)) z +
          I * dbarC (fun ζ => (v₂ k (χ'.symm ζ) : ℂ)) z) z := e2.add (e3.const_mul I)
      have e10 : DifferentiableAt ℝ (fun z => (-1 : ℂ) * (dbarC (fun ζ => (v₁ k (χ'.symm ζ) : ℂ)) z +
          I * dbarC (fun ζ => (v₂ k (χ'.symm ζ) : ℂ)) z)) z := e5.const_mul (-1)
      have e11 : DifferentiableAt ℝ (fun z => push χ (fun z => k.1.1 z) χ' z +
          (-1 : ℂ) * (dbarC (fun ζ => (v₁ k (χ'.symm ζ) : ℂ)) z +
            I * dbarC (fun ζ => (v₂ k (χ'.symm ζ) : ℂ)) z)) z := e1.add e10
      rw [e4, dC_const_mul _ e11, dC_add e1 e10,
        dC_const_mul _ e5, dC_add e2 (e3.const_mul I), dC_const_mul _ e3, dC_dForm (s₁ k) hχ' hz,
        dC_dForm (s₂ k) hχ' hz, l₁ k χ' hχ' z hz, l₂ k χ' hχ' z hz]
      by_cases hx : χ'.symm z ∈ χ.source
      · have hd := h.change χ' χ hχ' hχ (χ'.symm z) ⟨χ'.map_target hz, hx⟩
        rw [χ'.right_inv hz] at hd
        have hd0 := (h.pos χ hχ _ (χ.map_source hx)).ne'
        rw [dC_push hχ hχ' k.2.1 hz hx, ← k.2.2.2]
        unfold src
        rw [ext_of_mem _ hx, ext_of_mem _ hx, hd]
        have e6 : ∀ r : ℝ, h.dens χ (χ (χ'.symm z)) * ‖deriv (fun z => χ (χ'.symm z)) z‖ ^ 2 *
            (r / h.dens χ (χ (χ'.symm z))) / 4 = ‖deriv (fun z => χ (χ'.symm z)) z‖ ^ 2 * (r / 4) := by
          intro r; field_simp
        rw [e6, e6]
        set b := k.1.2 (χ (χ'.symm z))
        have e7 : (reCLM (4 * b) : ℝ) / 4 = b.re := by simp
        have e8 : (imCLM (4 * b) : ℝ) / 4 = b.im := by simp
        rw [e7, e8]
        push_cast
        have e9 := Complex.re_add_im b
        linear_combination (-(2 * Real.pi * I)⁻¹ * (‖deriv (fun z => χ (χ'.symm z)) z‖ : ℂ) ^ 2) * e9
      · rw [dC_push_off hK hKc k.2.2.1 hz hx]
        unfold src LaughlinSurface.ext
        rw [ite_eq_right hx, ite_eq_right hx]
        simp
  choose c hc using hraw
  have hcv : ∀ k χ', HolChart χ' → ∀ z ∈ χ'.target, 2 * Real.pi * I * (c k).1.1 χ' z =
      push χ (fun z => k.1.1 z) χ' z - dbarC (fun ζ => v k (χ'.symm ζ)) z := by
    intro k χ' hχ' z hz
    rw [hc k χ' hχ' z hz, hvd k χ' hχ' z hz, mul_inv_cancel_left₀ hpi]
  have hvs : ∀ k χ', HolChart χ' → ContDiffOn ℝ ∞ (fun z => v k (χ'.symm z)) χ'.target := fun k χ' hχ' =>
    (ofRealCLM.contDiff.comp_contDiffOn (s₁ k χ' hχ')).add
      (contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn (s₂ k χ' hχ')))
  have hvdf : ∀ k χ', HolChart χ' → ∀ z ∈ χ'.target, DifferentiableAt ℝ (fun z => v k (χ'.symm z)) z :=
    fun k χ' hχ' z hz => ((hvs k χ' hχ').contDiffAt (χ'.open_target.mem_nhds hz)).differentiableAt (by simp)
  have push_add : ∀ (f g : ℂ → ℂ) χ' z, push χ (fun z => f z + g z) χ' z = push χ f χ' z + push χ g χ' z := by
    intro f g χ' z
    unfold push
    split_ifs
    · ring
    · rw [add_zero]
  have push_smul : ∀ (t : ℝ) (f : ℂ → ℂ) χ' z, push χ (fun z => t • f z) χ' z = t * push χ f χ' z := by
    intro t f χ' z
    unfold push
    split_ifs
    · beta_reduce
      rw [real_smul]; ring
    · rw [mul_zero]
  refine ⟨C₀ * C₁ + C₀ * C₂, v, {
    toFun := c
    map_add' := fun k k' => harm_ext fun χ' hχ' z hz => mul_left_cancel₀ hpi ?_
    map_smul' := fun t k => harm_ext fun χ' hχ' z hz => mul_left_cancel₀ hpi ?_ }, by positivity, fun k x => ?_, hvs,
      hcv⟩
  · have e1 : (c k + c k').1.1 χ' z = (c k).1.1 χ' z + (c k').1.1 χ' z := rfl
    have e2 : (fun ζ => v (k + k') (χ'.symm ζ)) = fun ζ => v k (χ'.symm ζ) + v k' (χ'.symm ζ) := by
      rw [map_add]; rfl
    rw [e1, mul_add, hcv (k + k') χ' hχ' z hz, hcv k χ' hχ' z hz, hcv k' χ' hχ' z hz, e2,
      dbarC_add (hvdf k χ' hχ' z hz) (hvdf k' χ' hχ' z hz)]
    have e3 := push_add (fun z => k.1.1 z) (fun z => k'.1.1 z) χ' z
    change push χ (fun z => k.1.1 z + k'.1.1 z) χ' z - _ = _
    rw [e3]
    ring
  · have e1 : (t • c k).1.1 χ' z = (t : ℂ) * (c k).1.1 χ' z := Complex.real_smul
    have e2 : (fun ζ => v (t • k) (χ'.symm ζ)) = fun ζ => (t : ℂ) * v k (χ'.symm ζ) := by
      rw [map_smul]; funext ζ; exact Complex.real_smul
    rw [RingHom.id_apply, e1, hcv (t • k) χ' hχ' z hz, mul_left_comm, hcv k χ' hχ' z hz, e2,
      dbarC_mul (F := fun _ => (t : ℂ)) (differentiableAt_const _) (hvdf k χ' hχ' z hz), dbarC_const]
    have e3 := push_smul t (fun z => k.1.1 z) χ' z
    change push χ (fun z => t • k.1.1 z) χ' z - _ = _
    rw [e3]
    ring
  · have f1 := (hP (q reCLM k)).2.2 _ (b₁ k) x
    have f2 := (hP (q imCLM k)).2.2 _ (b₂ k) x
    change ‖(v₁ k x : ℂ) + I * (v₂ k x : ℂ)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |v₁ k x| + |v₂ k x| ≤ C₀ * (C₁ * ‖k‖) + C₀ * (C₂ * ‖k‖) := add_le_add f1 f2
      _ = _ := by ring

end Hodge

section HodgeBound

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The product of a harmonic form with a test function in one chart is integrable. -/
theorem test_integrable (a : harm X) {χ' : OpenPartialHomeomorph X ℂ} (hχ' : HolChart χ') {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ χ'.target) :
    Integrable fun z => φ z * a.1.1 χ' z := by
  obtain ⟨h1, h2⟩ := cut_smooth hφ hc χ'.open_target hs (a.1.2.1 χ' hχ')
  exact h1.continuous.integrable_of_hasCompactSupport h2

/-- The integral of a harmonic form against a test function in one chart. -/
def test {χ' : OpenPartialHomeomorph X ℂ} (hχ' : HolChart χ') {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ χ'.target) : harm X →ₗ[ℝ] ℂ where
  toFun a := ∫ z, φ z * a.1.1 χ' z
  map_add' a b := by
    rw [← integral_add (test_integrable a hχ' hφ hc hs) (test_integrable b hχ' hφ hc hs)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    exact mul_add _ _ _
  map_smul' t a := by
    rw [RingHom.id_apply, ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    exact mul_smul_comm t (φ z) _

/-- A harmonic form with vanishing integrals against all test functions in an open set vanishes there. -/
theorem harm_zero_on (a : harm X) {χ' : OpenPartialHomeomorph X ℂ} (hχ' : HolChart χ') {O : Set ℂ}
    (hO : IsOpen O) (hOt : O ⊆ χ'.target) (h : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ O → ∫ z, (φ z : ℂ) * a.1.1 χ' z = 0) : ∀ z ∈ O, a.1.1 χ' z = 0 := by
  have hcont : ContinuousOn (a.1.1 χ') O := (a.1.2.1 χ' hχ').continuousOn.mono hOt
  have h1 := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := a.1.1 χ')
    (hcont.locallyIntegrableOn hO.measurableSet) fun φ h1 h2 h3 => by
      rw [← h φ h1 h2 h3]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => Complex.real_smul)
  have h2 : a.1.1 χ' =ᵐ[volume.restrict O] fun _ => 0 := (ae_restrict_iff' hO.measurableSet).2 h1
  exact Measure.eqOn_open_of_ae_eq h2 hO hcont continuousOn_const

variable [T2Space X] [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X]
  [BorelSpace X] (h : SurfMetric X) {μ : Measure X} (hμ : h.IsArea μ)
  {ι : Type} [Fintype ι] (e : ι → closedForms X)
  (span : ∀ c : closedForms X, ∃ (t : ι → ℝ) (f : X → ℝ), IsDiff (c - ∑ l, t l • e l) f)

include h hμ span in
/-- **The decomposition of Hodge, with bounds**: the form with the coefficient `k` is `∂̄ F` plus `2πi` times a
combination of the basis, where `F` and the coefficients are bounded by `k` and `∂ k`. -/
theorem exists_hodge {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {K : Set ℂ}
    (hK : IsCompact K) (hKc : K ⊆ χ.target) :
    ∃ (C : ℝ) (β : coefs K →ₗ[ℝ] (ι → ℝ)) (F : coefs K →ₗ[ℝ] (X → ℂ)), 0 ≤ C ∧
      (∀ k l, |β k l| ≤ C * ‖k‖) ∧ (∀ k x, ‖F k x‖ ≤ C * ‖k‖) ∧
      (∀ k χ', HolChart χ' → ContDiffOn ℝ ∞ (fun z => F k (χ'.symm z)) χ'.target) ∧
      ∀ k χ', HolChart χ' → ∀ z ∈ χ'.target, push χ (fun z => k.1.1 z) χ' z =
        dbarC (fun ζ => F k (χ'.symm ζ)) z + 2 * Real.pi * I * (∑ l, β k l • e l).1 χ' z := by
  obtain ⟨C₀, v, c, hC₀, hv, hvs, hvc⟩ := exists_split h hμ hχ hK hKc
  obtain ⟨σ, hσ⟩ := exists_coord e span
  have hfin := harm_finite e span
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  -- the integrals against test functions are bounded where the form is bounded
  have key : ∀ (χ' : OpenPartialHomeomorph X ℂ) (hχ' : HolChart χ') (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ)
      (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ χ'.target),
      (∀ (k : coefs K), ∀ z ∈ tsupport φ, ‖push χ (fun z => k.1.1 z) χ' z‖ ≤ ‖k‖) →
      ∃ C, ∀ k, ‖test hχ' hφ hc hs (c k)‖ ≤ C * ‖k‖ := by
    intro χ' hχ' φ hφ hc hs hb
    refine ⟨‖(2 * Real.pi * I : ℂ)⁻¹‖ * ((∫ z, ‖φ z‖) + (∫ z, ‖dbarC φ z‖) * C₀), fun k => ?_⟩
    have hsm := push_smooth hχ hχ' k.2.1 hK hKc k.2.2.1
    obtain ⟨a1, a2⟩ := cut_smooth hφ hc χ'.open_target hs hsm
    obtain ⟨a3, a4⟩ := cut_smooth hφ hc χ'.open_target hs (contDiffOn_dbarC χ'.open_target (hvs k χ' hχ'))
    have e1 : test hχ' hφ hc hs (c k) = (2 * Real.pi * I)⁻¹ *
        ((∫ z, φ z * push χ (fun z => k.1.1 z) χ' z) + ∫ z, dbarC φ z * v k (χ'.symm z)) := by
      have e2 := integral_parts hφ hc χ'.open_target hs (hvs k χ' hχ')
      rw [← neg_eq_iff_eq_neg] at e2
      rw [← e2, ← sub_eq_add_neg, ← integral_sub (a1.continuous.integrable_of_hasCompactSupport a2)
        (a3.continuous.integrable_of_hasCompactSupport a4), ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      change φ z * (c k).1.1 χ' z = _
      by_cases hz : z ∈ χ'.target
      · beta_reduce
        rw [← mul_sub, ← hvc k χ' hχ' z hz]
        field_simp
      · beta_reduce
        rw [image_eq_zero_of_notMem_tsupport fun h' => hz (hs h')]
        ring
    have hc' : HasCompactSupport (dbarC φ) := hc.mono' ((subset_tsupport _).trans tsupport_dbarC)
    have e3 := norm_integral_mul_le (g := push χ (fun z => k.1.1 z) χ') hφ.continuous hc (hb k)
    have e4 := norm_integral_mul_le (g := fun z => v k (χ'.symm z)) (smooth_dbarC hφ).continuous hc'
      (M := C₀ * ‖k‖) fun z _ => hv k _
    rw [e1, norm_mul, mul_assoc ‖(2 * Real.pi * I : ℂ)⁻¹‖]
    have e5 := (norm_add_le (∫ z, φ z * push χ (fun z => k.1.1 z) χ' z)
      (∫ z, dbarC φ z * v k (χ'.symm z))).trans (add_le_add e3 e4)
    refine mul_le_mul_of_nonneg_left (e5.trans (le_of_eq ?_)) (norm_nonneg _)
    ring
  have sep : ∀ a : harm X, (∀ ℓ : Module.Dual ℝ (harm X), (∃ C, ∀ k, |ℓ (c k)| ≤ C * ‖k‖) → ℓ a = 0) →
      a = 0 := by
    intro a ha
    have real : ∀ (χ' : OpenPartialHomeomorph X ℂ) (hχ' : HolChart χ') (O : Set ℂ), IsOpen O → O ⊆ χ'.target →
        (∀ (k : coefs K), ∀ z ∈ O, ‖push χ (fun z => k.1.1 z) χ' z‖ ≤ ‖k‖) → ∀ z ∈ O, a.1.1 χ' z = 0 := by
      intro χ' hχ' O hO hOt hb
      refine harm_zero_on a hχ' hO hOt fun φ h1 h2 h3 => ?_
      have g1 : ContDiff ℝ ∞ fun z => (φ z : ℂ) := ofRealCLM.contDiff.comp h1
      have g0 : tsupport (fun z => (φ z : ℂ)) ⊆ tsupport φ :=
        closure_mono fun z hz hz' => hz (by simp only [hz', ofReal_zero])
      have g2 : HasCompactSupport fun z => (φ z : ℂ) := h2.mono' ((subset_tsupport _).trans g0)
      have g3 := (g0.trans h3).trans hOt
      obtain ⟨C, hC⟩ := key χ' hχ' _ g1 g2 g3 fun k z hz => hb k z (h3 (g0 hz))
      have r1 := ha (reCLM.toLinearMap.comp (test hχ' g1 g2 g3)) ⟨C, fun k =>
        (Complex.abs_re_le_norm _).trans (hC k)⟩
      have r2 := ha (imCLM.toLinearMap.comp (test hχ' g1 g2 g3)) ⟨C, fun k =>
        (Complex.abs_im_le_norm _).trans (hC k)⟩
      exact Complex.ext r1 r2
    have r1 := real χ hχ χ.target χ.open_target subset_rfl fun k z hz => by
      rw [push_self _ hz]; exact coefs_norm₁ k z
    refine harm_ext fun χ' hχ' z hz => ?_
    change _ = (0 : ℂ)
    by_cases hx : χ'.symm z ∈ χ.source
    · have r2 := a.1.2.2.1 χ' χ hχ' hχ (χ'.symm z) ⟨χ'.map_target hz, hx⟩
      rw [χ'.right_inv hz, r1 _ (χ.map_source hx), zero_mul] at r2
      exact r2
    · refine real χ' hχ' (χ'.target ∩ χ'.symm ⁻¹' (χ.symm '' K)ᶜ)
        (χ'.symm.isOpen_inter_preimage (isClosed_disc hK hKc).isOpen_compl) inter_subset_left
        (fun k w hw => ?_) z ⟨hz, ?_⟩
      · rw [push_off k.2.2.1 hw.2, norm_zero]
        exact norm_nonneg _
      · rintro ⟨w, hw, h'⟩
        exact hx (h' ▸ χ.map_target (hKc hw))
  have all := functional_bounded (E := coefs K) (H := harm X) c sep
  obtain ⟨C₁, hC₁, b₁⟩ := family_bounded (E := coefs K) (H := harm X) c all ((LinearMap.fst ℝ _ _).comp σ) fun a =>
    ⟨‖(σ a).1‖, fun l => norm_le_pi_norm (σ a).1 l⟩
  obtain ⟨C₂, hC₂, b₂⟩ := family_bounded (E := coefs K) (H := harm X) c all ((LinearMap.snd ℝ _ _).comp σ) fun a => by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hσ a).1.continuous.continuousOn
    exact ⟨M, fun y => hM y (mem_univ y)⟩
  let f : coefs K →ₗ[ℝ] (X → ℝ) := ((LinearMap.snd ℝ (ι → ℝ) (X → ℝ)).comp σ).comp c
  have fs : ∀ k, SmoothFun (f k) := fun k => (hσ (c k)).1
  let F : coefs K →ₗ[ℝ] (X → ℂ) :=
    { toFun := fun k x => v k x + 2 * Real.pi * I * (f k x : ℂ)
      map_add' := fun k k' => by
        funext x
        simp only [map_add, Pi.add_apply, ofReal_add]
        ring
      map_smul' := fun t k => by
        funext x
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, ofReal_mul, RingHom.id_apply, real_smul]
        ring }
  refine ⟨C₁ + (C₀ + 2 * Real.pi * C₂), ((LinearMap.fst ℝ (ι → ℝ) (X → ℝ)).comp σ).comp c, F, by positivity,
    fun k l => ?_, fun k x => ?_, fun k χ' hχ' => ?_, fun k χ' hχ' z hz => ?_⟩
  · refine (b₁ k l).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := Real.pi_pos
    have : 0 ≤ C₀ + 2 * Real.pi * C₂ := by positivity
    linarith
  · have g1 : ‖F k x‖ ≤ C₀ * ‖k‖ + 2 * Real.pi * (C₂ * ‖k‖) := by
      refine (norm_add_le _ _).trans (add_le_add (hv k x) ?_)
      rw [norm_mul, Complex.norm_real]
      have : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
        simp [abs_of_pos Real.pi_pos]
      rw [this]
      exact mul_le_mul_of_nonneg_left (b₂ k x) (by positivity)
    calc ‖F k x‖ ≤ _ := g1
      _ ≤ (C₁ + (C₀ + 2 * Real.pi * C₂)) * ‖k‖ := by
        have : 0 ≤ C₁ * ‖k‖ := by positivity
        nlinarith
  · exact (hvs k χ' hχ').add (contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn (fs k χ' hχ')))
  · have d1 : DifferentiableAt ℝ (fun ζ => v k (χ'.symm ζ)) z :=
      ((hvs k χ' hχ').contDiffAt (χ'.open_target.mem_nhds hz)).differentiableAt (by simp)
    have d2 := differentiableAt_coe (fs k) hχ' hz
    have g1 := (hσ (c k)).2 χ' hχ' z hz
    have g2 : (c k).1.1 χ' z - (∑ l, (σ (c k)).1 l • e l).1 χ' z = dbarC (fun ζ => (f k (χ'.symm ζ) : ℂ)) z := g1
    have g3 := hvc k χ' hχ' z hz
    change _ = dbarC (fun ζ => v k (χ'.symm ζ) + 2 * Real.pi * I * (f k (χ'.symm ζ) : ℂ)) z +
      2 * Real.pi * I * (∑ l, (σ (c k)).1 l • e l).1 χ' z
    rw [dbarC_add d1 (d2.const_mul _), dbarC_mul (F := fun _ => (2 * Real.pi * I : ℂ))
      (differentiableAt_const _) d2, dbarC_const, ← g2]
    linear_combination -g3

include h hμ span in
/-- The same with continuous linear maps on all pairs of bounded functions. -/
theorem exists_hodgeCLM {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {K : Set ℂ}
    (hK : IsCompact K) (hKc : K ⊆ χ.target) :
    ∃ (β : Bdd ℂ × Bdd ℂ →L[ℝ] (ι → ℝ)) (F : Bdd ℂ × Bdd ℂ →L[ℝ] Bdd X), ∀ k ∈ coefs K,
      (∀ χ', HolChart χ' → ContDiffOn ℝ ∞ (fun z => F k (χ'.symm z)) χ'.target) ∧
      ∀ χ', HolChart χ' → ∀ z ∈ χ'.target, push χ (fun z => k.1 z) χ' z =
        dbarC (fun ζ => F k (χ'.symm ζ)) z + 2 * Real.pi * I * (∑ l, β k l • e l).1 χ' z := by
  obtain ⟨C, β, F, hC, h1, h2, h3, h4⟩ := exists_hodge h hμ e span hχ hK hKc
  obtain ⟨F', hF'⟩ := exists_extension (coefs K) F hC h2
  obtain ⟨β', hβ'⟩ := exists_extension (coefs K) (Y := ι)
    { toFun := fun k l => (β k l : ℂ)
      map_add' := fun k k' => by funext l; simp
      map_smul' := fun t k => by funext l; simp } hC (fun k l => by
        change ‖((β k l : ℝ) : ℂ)‖ ≤ _
        rw [Complex.norm_real]; exact h1 k l)
  refine ⟨ContinuousLinearMap.pi fun l => reCLM.comp ((evalR l).comp β'), F', fun k hk => ?_⟩
  have g1 : ∀ x, F' k x = F ⟨k, hk⟩ x := fun x => hF' ⟨k, hk⟩ x
  have g2 : (ContinuousLinearMap.pi fun l => reCLM.comp ((evalR l).comp β')) k = β ⟨k, hk⟩ := by
    funext l
    have := hβ' ⟨k, hk⟩ l
    change (β' k l).re = _
    rw [this]
    exact ofReal_re _
  refine ⟨fun χ' hχ' => ?_, fun χ' hχ' z hz => ?_⟩
  · simp only [g1]
    exact h3 ⟨k, hk⟩ χ' hχ'
  · rw [g2]
    simp only [g1]
    exact h4 ⟨k, hk⟩ χ' hχ' z hz

end HodgeBound

/-! ### A criterion in one chart around every point -/

section Criterion

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The punctured neighbourhoods correspond under a change of the chart, and the order does not change. -/
theorem order_change {χ χ' : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) (hχ' : HolChart χ') {p : X}
    (hp : p ∈ χ.source) (hp' : p ∈ χ'.source) {m : X → ℂ} {e : ℤ} {v : ℂ → ℂ} (hv : ContDiffAt ℝ ∞ v (χ p))
    (hv0 : v (χ p) ≠ 0) (h : ∀ᶠ z in 𝓝[≠] (χ p), m (χ.symm z) = (z - χ p) ^ e * v z) :
    ∃ w : ℂ → ℂ, ContDiffAt ℝ ∞ w (χ' p) ∧ w (χ' p) ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (χ' p), m (χ'.symm z) = (z - χ' p) ^ e * w z := by
  set t : ℂ → ℂ := fun z => χ (χ'.symm z) with ht
  have han : AnalyticAt ℂ t (χ' p) := trans_analyticAt hχ' hχ hp' hp
  have ht0 : t (χ' p) = χ p := by simp only [ht, χ'.left_inv hp']
  have hd : AnalyticAt ℂ (dslope t (χ' p)) (χ' p) := by
    obtain ⟨P, hP⟩ := han
    exact ⟨_, hP.has_fpower_series_dslope_fslope⟩
  have hd0 : dslope t (χ' p) (χ' p) ≠ 0 := by
    rw [dslope_same]
    exact deriv_trans_ne_zero hχ' hχ hp' hp
  have hfac : ∀ z, t z - χ p = (z - χ' p) * dslope t (χ' p) z := fun z => by
    have := sub_smul_dslope t (χ' p) z
    rw [ht0, smul_eq_mul] at this
    exact this.symm
  have hcont : Filter.Tendsto t (𝓝 (χ' p)) (𝓝 (χ p)) := by
    have := han.continuousAt.tendsto
    rwa [ht0] at this
  have hne : ∀ᶠ z in 𝓝[≠] (χ' p), t z ≠ χ p := by
    have h1 : ∀ᶠ z in 𝓝 (χ' p), dslope t (χ' p) z ≠ 0 := hd.continuousAt.eventually_ne hd0
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hz' h2
    have h3 := hfac z
    rw [h2, sub_self] at h3
    exact mul_ne_zero (sub_ne_zero.2 hz') hz h3.symm
  have ht2 : Filter.Tendsto t (𝓝[≠] (χ' p)) (𝓝[≠] (χ p)) :=
    tendsto_nhdsWithin_iff.2 ⟨hcont.mono_left nhdsWithin_le_nhds, hne⟩
  refine ⟨fun z => dslope t (χ' p) z ^ e * v (t z), ?_, ?_, ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun z => dslope t (χ' p) z ^ e) (χ' p) :=
      ((hd.zpow (n := e) hd0).contDiffAt (n := ∞)).restrict_scalars ℝ
    have h2 : ContDiffAt ℝ ∞ (fun z => v (t z)) (χ' p) := by
      refine ContDiffAt.comp (g := v) (χ' p) ?_ ((han.contDiffAt (n := ∞)).restrict_scalars ℝ)
      rw [ht0]; exact hv
    exact h1.mul h2
  · change dslope t (χ' p) (χ' p) ^ e * v (t (χ' p)) ≠ 0
    rw [ht0]
    exact mul_ne_zero (zpow_ne_zero _ hd0) hv0
  · filter_upwards [ht2.eventually h, nhdsWithin_le_nhds (ev_trans hp' hp)] with z hz hz'
    change m (χ.symm (χ (χ'.symm z))) = (t z - χ p) ^ e * v (t z) at hz
    rw [hz'.2] at hz
    rw [hz, hfac, mul_zpow, mul_assoc]

open Classical in
/-- It suffices to check the conditions in one chart around each point, and the equation in a punctured
neighbourhood. -/
theorem isDivFun_of_local {o x : X} {b : closedForms X} {m : X → ℂ}
    (H : ∀ p, ∃ χ, HolChart χ ∧ p ∈ χ.source ∧ (p ≠ o → ContDiffAt ℝ ∞ (fun z => m (χ.symm z)) (χ p)) ∧
      (∃ v : ℂ → ℂ, ContDiffAt ℝ ∞ v (χ p) ∧ v (χ p) ≠ 0 ∧ ∀ᶠ z in 𝓝[≠] (χ p), m (χ.symm z) =
        (z - χ p) ^ ((if p = x then 1 else 0 : ℤ) - (if p = o then 1 else 0)) * v z) ∧
      ∀ᶠ z in 𝓝[≠] (χ p), dbarC (fun z => m (χ.symm z)) z = 2 * Real.pi * I * b.1 χ z * m (χ.symm z)) :
    IsDivFun o x b m := by
  constructor
  · intro χ' hχ' y hy hyo
    obtain ⟨χ, hχ, hyχ, h1, -, h3⟩ := H y
    have h1 := h1 hyo
    have hz := χ.map_source hyχ
    have han := trans_analyticAt hχ' hχ hy hyχ
    have hcomp : (fun z => m (χ'.symm z)) =ᶠ[𝓝 (χ' y)] fun z => (fun ζ => m (χ.symm ζ)) (χ (χ'.symm z)) := by
      filter_upwards [ev_trans hy hyχ] with z hz
      simp only [hz.2]
    have h1' : ContDiffAt ℝ ∞ (fun ζ => m (χ.symm ζ)) (χ (χ'.symm (χ' y))) := by rwa [χ'.left_inv hy]
    refine ⟨(ContDiffAt.comp (g := fun ζ => m (χ.symm ζ)) (χ' y) h1'
      ((han.contDiffAt (n := ∞)).restrict_scalars ℝ)).congr_of_eventuallyEq hcomp, ?_⟩
    have c1 : ContinuousAt (dbarC fun z => m (χ.symm z)) (χ y) :=
      (contDiffAt_dbarC (h1.of_le (by simp))).continuousAt
    have c2 : ContinuousAt (fun z => 2 * Real.pi * I * b.1 χ z * m (χ.symm z)) (χ y) :=
      (continuousAt_const.mul ((b.2.1 χ hχ).continuousOn.continuousAt (χ.open_target.mem_nhds hz))).mul
        h1.continuousAt
    have h4 : dbarC (fun z => m (χ.symm z)) (χ y) = 2 * Real.pi * I * b.1 χ (χ y) * m (χ.symm (χ y)) :=
      tendsto_nhds_unique_of_eventuallyEq (c1.tendsto.mono_left nhdsWithin_le_nhds)
        (c2.tendsto.mono_left nhdsWithin_le_nhds) h3
    rw [dbarC_congr hcomp, dbarC_comp_hol (F := fun ζ => m (χ.symm ζ)) (h1'.differentiableAt (by simp))
      han.differentiableAt, χ'.left_inv hy, h4, χ.left_inv hyχ, b.2.2.1 χ' χ hχ' hχ y ⟨hy, hyχ⟩]
    ring
  · intro χ' hχ' p hp'
    obtain ⟨χ, hχ, hp, -, ⟨v, hv, hv0, h2⟩, -⟩ := H p
    exact order_change hχ hχ' hp hp' hv hv0 h2

/-- The trivial case: no zero and no pole. -/
theorem isDivFun_one (o : X) : IsDivFun o o (0 : closedForms X) fun _ => 1 := by
  classical
  refine ⟨fun χ _ y _ _ => ⟨contDiffAt_const, ?_⟩, fun χ _ p _ =>
    ⟨fun _ => 1, contDiffAt_const, one_ne_zero, Filter.Eventually.of_forall fun z => ?_⟩⟩
  · have h : (0 : closedForms X).1 χ (χ y) = 0 := rfl
    rw [h, dbarC_const]
    ring
  · by_cases h : p = o <;> simp [h]

end Criterion

/-! ### The local move of a zero, in the plane -/

section PlaneMove

/-- A cutoff function: one on the disc of radius `ρ / 2`, zero off the disc of radius `ρ`. -/
structure Cutoff (z₁ : ℂ) (ρ : ℝ) (φ : ℂ → ℂ) : Prop where
  pos : 0 < ρ
  smooth : ContDiff ℝ ∞ φ
  one : ∀ z, ‖z - z₁‖ ≤ ρ / 2 → φ z = 1
  zero : ∀ z ∉ Metric.closedBall z₁ ρ, φ z = 0
  le : ∀ z, ‖φ z‖ ≤ 1

theorem exists_cutoff (z₁ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ φ, Cutoff z₁ ρ φ := by
  let β : ContDiffBump z₁ := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  refine ⟨fun z => (β z : ℂ), hρ, ofRealCLM.contDiff.comp β.contDiff, fun z hz => ?_, fun z hz => ?_, fun z => ?_⟩
  · rw [β.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, dist_eq_norm]), ofReal_one]
  · rw [β.zero_of_le_dist (not_le.1 fun h => hz (Metric.mem_closedBall.2 h)).le, ofReal_zero]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg β.nonneg]
    exact β.le_one

/-- The function `z - ζ₀ + (ζ₀ - ζ) φ`: it is `z - ζ` where `φ = 1` and `z - ζ₀` where `φ = 0`. -/
def Dn (φ : ℂ → ℂ) (ζ₀ ζ z : ℂ) : ℂ := z - ζ₀ + (ζ₀ - ζ) * φ z

/-- The logarithmic derivative `∂̄ D / D`. -/
def kf (φ : ℂ → ℂ) (ζ₀ ζ z : ℂ) : ℂ := (ζ₀ - ζ) * dbarC φ z * (Dn φ ζ₀ ζ z)⁻¹

variable {z₁ : ℂ} {ρ : ℝ} {φ : ℂ → ℂ} (H : Cutoff z₁ ρ φ) {ζ₀ ζ : ℂ} (h₀ : ζ₀ ∈ Metric.ball z₁ (ρ / 8))
  (h : ζ ∈ Metric.ball z₁ (ρ / 8))

include H in
theorem Dn_near {z : ℂ} (hz : ‖z - z₁‖ ≤ ρ / 2) : Dn φ ζ₀ ζ z = z - ζ := by
  rw [Dn, H.one z hz]; ring

include h₀ h in
theorem sub_lt : ‖ζ₀ - ζ‖ < ρ / 4 := by
  rw [mem_ball_iff_norm] at h₀ h
  calc ‖ζ₀ - ζ‖ = ‖(ζ₀ - z₁) - (ζ - z₁)‖ := by ring_nf
    _ ≤ ‖ζ₀ - z₁‖ + ‖ζ - z₁‖ := norm_sub_le _ _
    _ < ρ / 4 := by linarith

include H h₀ h in
theorem Dn_eq_zero {z : ℂ} (hz : Dn φ ζ₀ ζ z = 0) : z = ζ := by
  have hρ := H.pos
  have h1 := sub_lt h₀ h
  have h2 : ‖z - ζ₀‖ ≤ ‖ζ₀ - ζ‖ := by
    have h3 : z - ζ₀ = -((ζ₀ - ζ) * φ z) := by rw [Dn] at hz; linear_combination hz
    rw [h3, norm_neg, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (H.le z)
  have h4 : ‖z - z₁‖ ≤ ρ / 2 := by
    rw [mem_ball_iff_norm] at h₀
    calc ‖z - z₁‖ = ‖(z - ζ₀) + (ζ₀ - z₁)‖ := by ring_nf
      _ ≤ ‖z - ζ₀‖ + ‖ζ₀ - z₁‖ := norm_add_le _ _
      _ ≤ ρ / 2 := by linarith
  rw [Dn_near H h4] at hz
  exact sub_eq_zero.1 hz

include H in
theorem Dn_smooth : ContDiff ℝ ∞ (Dn φ ζ₀ ζ) :=
  (contDiff_id.sub contDiff_const).add (contDiff_const.mul H.smooth)

include H in
theorem dbarC_Dn (z : ℂ) : dbarC (Dn φ ζ₀ ζ) z = (ζ₀ - ζ) * dbarC φ z := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ => z - ζ₀) z := by fun_prop
  have h2 : DifferentiableAt ℝ φ z := H.smooth.differentiable (by simp) z
  change dbarC (fun z => (z - ζ₀) + (ζ₀ - ζ) * φ z) z = _
  rw [dbarC_add (h1.restrictScalars ℝ) (h2.const_mul _), dbarC_of_hol h1,
    dbarC_mul (F := fun _ => ζ₀ - ζ) (differentiableAt_const _) h2, dbarC_const]
  ring

include H in
theorem dC_Dn (z : ℂ) : dC (Dn φ ζ₀ ζ) z = 1 + (ζ₀ - ζ) * dC φ z := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ => z - ζ₀) z := by fun_prop
  have h2 : DifferentiableAt ℝ φ z := H.smooth.differentiable (by simp) z
  change dC (fun z => (z - ζ₀) + (ζ₀ - ζ) * φ z) z = _
  rw [dC_add (h1.restrictScalars ℝ) (h2.const_mul _), dC_of_hol h1, dC_const_mul _ h2]
  simp

include H in
theorem dbar_inner {z : ℂ} (hz : ‖z - z₁‖ < ρ / 2) : dbarC φ z = 0 := by
  have h1 : φ =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_iff_norm.2 hz)] with w hw
    exact H.one w (mem_ball_iff_norm.1 hw).le
  rw [dbarC_congr h1, dbarC_const]

include H in
theorem dbar_outer {z : ℂ} (hz : z ∉ Metric.closedBall z₁ ρ) : dbarC φ z = 0 := by
  have h1 : φ =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
    exact H.zero w hw
  rw [dbarC_congr h1, dbarC_const]

include H h₀ h in
/-- `∂̄ D = k D`. -/
theorem kf_mul (z : ℂ) : kf φ ζ₀ ζ z * Dn φ ζ₀ ζ z = dbarC (Dn φ ζ₀ ζ) z := by
  rw [dbarC_Dn H, kf]
  by_cases hz : Dn φ ζ₀ ζ z = 0
  · have h1 := Dn_eq_zero H h₀ h hz
    have h2 : ‖z - z₁‖ < ρ / 2 := by
      have := mem_ball_iff_norm.1 h
      have := H.pos
      rw [h1]; linarith
    rw [dbar_inner H h2]
    ring
  · rw [inv_mul_cancel_right₀ hz]

include H h₀ h in
theorem kf_smooth : ContDiff ℝ ∞ (kf φ ζ₀ ζ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : Dn φ ζ₀ ζ z = 0
  · have h1 := Dn_eq_zero H h₀ h hz
    have h2 : ‖z - z₁‖ < ρ / 2 := by
      have := mem_ball_iff_norm.1 h
      have := H.pos
      rw [h1]; linarith
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_iff_norm.2 h2)] with w hw
    rw [kf, dbar_inner H (mem_ball_iff_norm.1 hw)]
    ring
  · exact (contDiffAt_const.mul (smooth_dbarC H.smooth).contDiffAt).mul ((Dn_smooth H).contDiffAt.inv hz)

theorem dC_inv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (h0 : f z ≠ 0) :
    dC (fun w => (f w)⁻¹) z = -(dC f z * (f z)⁻¹ * (f z)⁻¹) := by
  have h1 : (fun w => f w * (f w)⁻¹) =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [hf.continuousAt.eventually_ne h0] with w hw using mul_inv_cancel₀ hw
  have h2 := dC_congr h1
  rw [dC_mul hf (hf.fun_inv h0), show dC (fun _ : ℂ => (1 : ℂ)) z = 0 by simp [dC]] at h2
  have h3 : dC (fun w => (f w)⁻¹) z = (f z)⁻¹ * (f z * dC (fun w => (f w)⁻¹) z) := by
    rw [inv_mul_cancel_left₀ h0]
  rw [h3]
  linear_combination (f z)⁻¹ * h2

include H h₀ in
/-- **The coefficient is a smooth function of `ζ` in the supremum norm**, together with its derivative. -/
theorem exists_curve : ∃ κ : ℂ → Bdd ℂ × Bdd ℂ, ContDiffOn ℝ ∞ κ (Metric.ball z₁ (ρ / 8)) ∧
    ∀ ζ ∈ Metric.ball z₁ (ρ / 8), κ ζ ∈ coefs (Metric.closedBall z₁ ρ) ∧
      ∀ z, (κ ζ).1 z = kf φ ζ₀ ζ z := by
  classical
  have hρ := H.pos
  have bd : ∀ {f : ℂ → ℂ}, Continuous f → (∀ z ∉ Metric.closedBall z₁ ρ, f z = 0) → ∃ C, ∀ z, ‖f z‖ ≤ C :=
    fun hf h0 => (HasCompactSupport.intro (isCompact_closedBall z₁ ρ) h0).exists_bound_of_continuous hf
  have sb := smooth_dbarC H.smooth
  have sd := smooth_dC H.smooth
  have sdb := smooth_dC sb
  have off : ∀ {f : ℂ → ℂ}, (∀ z ∉ Metric.closedBall z₁ ρ, f z = 0) → ∀ z ∉ Metric.closedBall z₁ ρ, dC f z = 0 := by
    intro f h0 z hz
    have h1 : f =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw using h0 w hw
    rw [dC_congr h1]
    simp [dC]
  have inn : ∀ z, ‖z - z₁‖ < ρ / 2 → dC (dbarC φ) z = 0 := by
    intro z hz
    have h1 : dbarC φ =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_iff_norm.2 hz)] with w hw
      exact dbar_inner H (mem_ball_iff_norm.1 hw)
    rw [dC_congr h1]
    simp [dC]
  have hζ₀ := mem_ball_iff_norm.1 h₀
  have far : ∀ z, ρ / 2 ≤ ‖z - z₁‖ → 3 * ρ / 8 ≤ ‖z - ζ₀‖ := by
    intro z hz
    have : ‖z - z₁‖ ≤ ‖z - ζ₀‖ + ‖ζ₀ - z₁‖ := by
      calc ‖z - z₁‖ = ‖(z - ζ₀) + (ζ₀ - z₁)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  let g : ℂ → ℂ := fun z => if ρ / 2 ≤ ‖z - z₁‖ then (z - ζ₀)⁻¹ else 0
  have hg : ∀ z, ‖g z‖ ≤ 8 / (3 * ρ) := by
    intro z
    simp only [g]
    split_ifs with hz
    · rw [norm_inv]
      calc ‖z - ζ₀‖⁻¹ ≤ (3 * ρ / 8)⁻¹ := inv_anti₀ (by positivity) (far z hz)
        _ = _ := inv_div _ _
    · rw [norm_zero]; positivity
  let G : Bdd ℂ := toBdd g ⟨_, hg⟩
  let Φ : Bdd ℂ := toBdd φ ⟨1, H.le⟩
  let Φb : Bdd ℂ := toBdd (dbarC φ) (bd sb.continuous fun z hz => dbar_outer H hz)
  let Φd : Bdd ℂ := toBdd (dC φ) (bd sd.continuous (off H.zero))
  let Φdb : Bdd ℂ := toBdd (dC (dbarC φ)) (bd sdb.continuous (off fun z hz => dbar_outer H hz))
  let J : ℂ → Bdd ℂ := fun ζ => G * Ring.inverse (1 + (ζ₀ - ζ) • (Φ * G))
  let κ₁ : ℂ → Bdd ℂ := fun ζ => (ζ₀ - ζ) • (Φb * J ζ)
  let κ₂ : ℂ → Bdd ℂ := fun ζ => (ζ₀ - ζ) • (Φdb * J ζ) -
    (ζ₀ - ζ) • (Φb * (1 + (ζ₀ - ζ) • Φd) * J ζ * J ζ)
  have small : ∀ ζ ∈ Metric.ball z₁ (ρ / 8), ‖(ζ₀ - ζ) • (Φ * G)‖ < 1 := by
    intro ζ hζ
    have h1 : ‖(ζ₀ - ζ) • (Φ * G)‖ ≤ ρ / 4 * (8 / (3 * ρ)) := by
      refine lp.norm_le_of_forall_le (by positivity) fun z => ?_
      rw [lp.coeFn_smul, Pi.smul_apply, lp.infty_coeFn_mul, Pi.mul_apply, norm_smul, norm_mul]
      have h2 : ‖φ z‖ * ‖g z‖ ≤ 1 * (8 / (3 * ρ)) := mul_le_mul (H.le z) (hg z) (norm_nonneg _) zero_le_one
      rw [one_mul] at h2
      exact mul_le_mul (sub_lt h₀ hζ).le h2 (by positivity) (by positivity)
    refine h1.trans_lt ?_
    have : ρ / 4 * (8 / (3 * ρ)) = 2 / 3 := by field_simp; norm_num
    rw [this]; norm_num
  have sm0 : ContDiff ℝ ∞ fun ζ : ℂ => ζ₀ - ζ := contDiff_const.sub contDiff_id
  have smJ : ContDiffOn ℝ ∞ J (Metric.ball z₁ (ρ / 8)) := by
    intro ζ hζ
    refine ContDiffAt.contDiffWithinAt ?_
    have h1 : ContDiffAt ℝ ∞ (fun ζ : ℂ => (1 : Bdd ℂ) + (ζ₀ - ζ) • (Φ * G)) ζ :=
      contDiffAt_const.add (sm0.contDiffAt.smul contDiffAt_const)
    exact contDiffAt_const.mul (ContDiffAt.comp (g := Ring.inverse) ζ (inverse_near (small ζ hζ)).1 h1)
  have sm1 : ContDiffOn ℝ ∞ κ₁ (Metric.ball z₁ (ρ / 8)) :=
    sm0.contDiffOn.smul (contDiffOn_const.mul smJ)
  have sm2 : ContDiffOn ℝ ∞ κ₂ (Metric.ball z₁ (ρ / 8)) :=
    (sm0.contDiffOn.smul (contDiffOn_const.mul smJ)).sub (sm0.contDiffOn.smul
      (((contDiffOn_const.mul (contDiffOn_const.add (sm0.contDiffOn.smul contDiffOn_const))).mul smJ).mul smJ))
  refine ⟨fun ζ => (κ₁ ζ, κ₂ ζ), sm1.prodMk sm2, fun ζ hζ => ?_⟩
  have hJ : ∀ z, ρ / 2 ≤ ‖z - z₁‖ → J ζ z = (Dn φ ζ₀ ζ z)⁻¹ := by
    intro z hz
    have h1 := (inverse_near (small ζ hζ)).2 z
    have h2 : J ζ z = g z * (Ring.inverse (1 + (ζ₀ - ζ) • (Φ * G)) : Bdd ℂ) z := by
      simp only [J]; rw [lp.infty_coeFn_mul]; rfl
    have h3 : ((ζ₀ - ζ) • (Φ * G) : Bdd ℂ) z = (ζ₀ - ζ) * (φ z * g z) := by
      rw [lp.coeFn_smul, Pi.smul_apply, lp.infty_coeFn_mul]; rfl
    have h4 : g z = (z - ζ₀)⁻¹ := ite_eq_left hz
    have h5 : z - ζ₀ ≠ 0 := by
      rw [← norm_pos_iff]; have := far z hz; linarith
    rw [h3, h4] at h1
    refine eq_inv_of_mul_eq_one_left ?_
    rw [h2, h4, Dn]
    calc (z - ζ₀)⁻¹ * _ * (z - ζ₀ + (ζ₀ - ζ) * φ z) =
        ((z - ζ₀)⁻¹ * (z - ζ₀) + (ζ₀ - ζ) * (φ z * (z - ζ₀)⁻¹)) *
          (Ring.inverse (1 + (ζ₀ - ζ) • (Φ * G)) : Bdd ℂ) z := by ring
      _ = 1 := by rw [inv_mul_cancel₀ h5, h1]
  have v1 : ∀ z, κ₁ ζ z = kf φ ζ₀ ζ z := by
    intro z
    have h1 : κ₁ ζ z = (ζ₀ - ζ) * (dbarC φ z * J ζ z) := by
      simp only [κ₁]; rw [lp.coeFn_smul, Pi.smul_apply, lp.infty_coeFn_mul]; rfl
    rw [h1, kf]
    by_cases hz : ρ / 2 ≤ ‖z - z₁‖
    · rw [hJ z hz]; ring
    · rw [dbar_inner H (not_le.1 hz)]; ring
  have v2 : ∀ z, κ₂ ζ z = dC (kf φ ζ₀ ζ) z := by
    intro z
    have h1 : κ₂ ζ z = (ζ₀ - ζ) * (dC (dbarC φ) z * J ζ z) -
        (ζ₀ - ζ) * (dbarC φ z * (1 + (ζ₀ - ζ) * dC φ z) * J ζ z * J ζ z) := by
      simp only [κ₂]
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply,
        lp.infty_coeFn_mul, lp.infty_coeFn_mul, lp.infty_coeFn_mul, lp.infty_coeFn_mul]
      rfl
    rw [h1]
    by_cases hz : ρ / 2 ≤ ‖z - z₁‖
    · have h2 : Dn φ ζ₀ ζ z ≠ 0 := fun h0 => by
        have h3 := Dn_eq_zero H h₀ hζ h0
        have h4 := mem_ball_iff_norm.1 hζ
        rw [h3] at hz; linarith
      have d1 : DifferentiableAt ℝ (dbarC φ) z := sb.differentiable (by simp) z
      have d2 : DifferentiableAt ℝ (Dn φ ζ₀ ζ) z := (Dn_smooth H).differentiable (by simp) z
      have d3 : DifferentiableAt ℝ (fun z => (ζ₀ - ζ) * dbarC φ z) z := d1.const_mul _
      change _ = dC (fun z => (ζ₀ - ζ) * dbarC φ z * (Dn φ ζ₀ ζ z)⁻¹) z
      rw [dC_mul d3 (d2.fun_inv h2), dC_const_mul _ d1, dC_inv d2 h2, dC_Dn H, hJ z hz]
      ring
    · have hz' := not_le.1 hz
      have h2 : kf φ ζ₀ ζ =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_iff_norm.2 hz')] with w hw
        rw [kf, dbar_inner H (mem_ball_iff_norm.1 hw)]; ring
      rw [inn z hz', dbar_inner H hz', dC_congr h2]
      simp [dC]
  have v1' : (fun z => κ₁ ζ z) = kf φ ζ₀ ζ := funext v1
  refine ⟨⟨?_, fun z hz => ?_, fun z => ?_⟩, v1⟩
  · change ContDiff ℝ ∞ fun z => κ₁ ζ z
    rw [v1']; exact kf_smooth H h₀ hζ
  · change κ₁ ζ z = 0
    rw [v1, kf, dbar_outer H hz]; ring
  · change κ₂ ζ z = dC (fun z => κ₁ ζ z) z
    rw [v1', v2]

end PlaneMove

/-! ### Boundedness near the pole -/

section PoleBound

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

omit [ChartedSpace ℂ X] in
theorem bdd_of_local [CompactSpace X] {f : X → ℂ} (h : ∀ p, ∃ C, ∀ᶠ y in 𝓝 p, ‖f y‖ ≤ C) :
    ∃ C, ∀ y, ‖f y‖ ≤ C := by
  choose C hC using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun p => {y | ‖f y‖ ≤ C p}) fun p _ => hC p
  refine ⟨∑ p ∈ t, |C p|, fun y => ?_⟩
  have h1 := ht (mem_univ y)
  simp only [mem_iUnion, exists_prop] at h1
  obtain ⟨p, hp, hy⟩ := h1
  exact (show ‖f y‖ ≤ C p from hy).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun p => |C p|) (fun _ _ => abs_nonneg _) hp))

omit [ChartedSpace ℂ X] in
theorem bdd_of_continuousAt {f : X → ℂ} {p : X} (h : ContinuousAt f p) : ∃ C, ∀ᶠ y in 𝓝 p, ‖f y‖ ≤ C :=
  ⟨‖f p‖ + 1, (h.norm.eventually_lt continuousAt_const (lt_add_one _)).mono fun _ hy => hy.le⟩

variable {o : X} {r : X → ℝ}

theorem weight_continuous [IsManifold 𝓘(ℂ) ω X] (hr : IsPoleWeight o r) : Continuous r := by
  have h1 : r = fun y => √(r y ^ 2) := funext fun y => by
    refine (Real.sqrt_sq ?_).symm
    by_cases h : y = o
    · rw [h, hr.1]
    · exact (hr.2.1 y h).le
  rw [h1]
  exact Real.continuous_sqrt.comp hr.2.2.1.continuous

omit [ChartedSpace ℂ X] in
/-- A statement near `χ p` off the point gives one near `p` off the point. -/
theorem ev_pull {χ : OpenPartialHomeomorph X ℂ} {p : X} (hp : p ∈ χ.source) {Q : X → Prop}
    (h : ∀ᶠ z in 𝓝[≠] (χ p), Q (χ.symm z)) : ∀ᶠ y in 𝓝 p, y ≠ p → Q y := by
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [(χ.continuousAt hp).eventually h, χ.open_source.mem_nhds hp] with y hy hy' hne
  have := hy fun h' => hne (χ.injOn hy' hp h')
  rwa [χ.left_inv hy'] at this

/-- The weight compensates a simple pole. -/
theorem bdd_near_pole (hr : IsPoleWeight o r) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ)
    (ho : o ∈ χ.source) {f : X → ℂ} {v : ℂ → ℂ} (hv : ContinuousAt v (χ o)) {n : ℤ} (hn : n = 0 ∨ n = -1)
    (h : ∀ᶠ z in 𝓝[≠] (χ o), f (χ.symm z) = (z - χ o) ^ n * v z) :
    ∃ C, ∀ᶠ y in 𝓝 o, ‖(r y : ℂ) * f y‖ ≤ C := by
  obtain ⟨C, hC, h1⟩ := hr.2.2.2 χ hχ ho
  have h2 : ∀ᶠ z in 𝓝 (χ o), ‖v z‖ ≤ ‖v (χ o)‖ + 1 :=
    (hv.norm.eventually_lt continuousAt_const (lt_add_one _)).mono fun _ hy => hy.le
  have h3 : ∀ᶠ z in 𝓝 (χ o), ‖z - χ o‖ ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (χ o) one_pos] with z hz using mem_closedBall_iff_norm.1 hz
  refine ⟨C * (‖v (χ o)‖ + 1), ?_⟩
  have h4 : ∀ᶠ z in 𝓝[≠] (χ o), ‖(r (χ.symm z) : ℂ) * f (χ.symm z)‖ ≤ C * (‖v (χ o)‖ + 1) := by
    filter_upwards [h, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3,
      self_mem_nhdsWithin] with z e1 e2 e3 e4 e5
    have h5 : 0 < ‖z - χ o‖ := norm_pos_iff.2 (sub_ne_zero.2 e5)
    have h6 : 0 ≤ r (χ.symm z) := le_trans (by positivity) e2.1
    rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h6, norm_mul]
    have h7 : ‖z - χ o‖ * ‖(z - χ o) ^ n‖ ≤ 1 := by
      rcases hn with rfl | rfl
      · rw [zpow_zero, norm_one, mul_one]; exact e4
      · rw [zpow_neg_one, norm_inv, mul_inv_cancel₀ h5.ne']
    calc r (χ.symm z) * (‖(z - χ o) ^ n‖ * ‖v z‖) ≤ (C * ‖z - χ o‖) * (‖(z - χ o) ^ n‖ * (‖v (χ o)‖ + 1)) :=
          mul_le_mul e2.2 (by gcongr) (by positivity) (by positivity)
      _ = C * (‖z - χ o‖ * ‖(z - χ o) ^ n‖) * (‖v (χ o)‖ + 1) := by ring
      _ ≤ C * 1 * (‖v (χ o)‖ + 1) := by gcongr
      _ = _ := by rw [mul_one]
  filter_upwards [ev_pull (Q := fun y => ‖(r y : ℂ) * f y‖ ≤ C * (‖v (χ o)‖ + 1)) ho h4] with y hy
  by_cases hyo : y = o
  · rw [hyo, hr.1, ofReal_zero, zero_mul, norm_zero]; positivity
  · exact hy hyo

omit [ChartedSpace ℂ X] in
/-- A function of a chart is continuous at the point if its coordinate expression is. -/
theorem continuousAt_of {χ : OpenPartialHomeomorph X ℂ} {p : X} (hp : p ∈ χ.source) {f : X → ℂ}
    (h : ContinuousAt (fun z => f (χ.symm z)) (χ p)) : ContinuousAt f p := by
  have h1 : ContinuousAt (fun y => f (χ.symm (χ y))) p := ContinuousAt.comp (g := fun z => f (χ.symm z)) h
    (χ.continuousAt hp)
  refine h1.congr ?_
  filter_upwards [χ.open_source.mem_nhds hp] with y hy
  rw [χ.left_inv hy]

end PoleBound

/-! ### The local move of a zero, on the surface -/

section SurfaceMove

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The data of a move: a chart, a disc with a cutoff function in it, and a function `m₀` with a zero in the
disc. -/
structure Move (o : X) (χ : OpenPartialHomeomorph X ℂ) (z₁ : ℂ) (ρ : ℝ) (φ : ℂ → ℂ) (ζ₀ : ℂ)
    (b₀ : closedForms X) (m₀ : X → ℂ) : Prop where
  hol : HolChart χ
  cut : Cutoff z₁ ρ φ
  sub : Metric.closedBall z₁ ρ ⊆ χ.target
  mem : ζ₀ ∈ Metric.ball z₁ (ρ / 8)
  div : IsDivFun o (χ.symm ζ₀) b₀ m₀

variable {o : X} {χ : OpenPartialHomeomorph X ℂ} {z₁ : ℂ} {ρ : ℝ} {φ : ℂ → ℂ} {ζ₀ : ℂ}
    {b₀ : closedForms X} {m₀ : X → ℂ}

theorem small_mem (hρ : 0 < ρ) {ζ : ℂ} (h : ζ ∈ Metric.ball z₁ (ρ / 8)) : ζ ∈ Metric.closedBall z₁ ρ :=
  Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) h)

open Classical in
/-- The function `φ m₀ / (z - ζ₀)`, with the value `V` at the zero of `m₀`. -/
def tail (χ : OpenPartialHomeomorph X ℂ) (φ : ℂ → ℂ) (ζ₀ : ℂ) (m₀ : X → ℂ) (V : ℂ) (y : X) : ℂ :=
  if y ∈ χ.source then if y = χ.symm ζ₀ then V else φ (χ y) * m₀ y / (χ y - ζ₀) else 0

variable (M : Move o χ z₁ ρ φ ζ₀ b₀ m₀) {V : ℂ}

include M

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem Move.mem_target : ζ₀ ∈ χ.target := M.sub (small_mem M.cut.pos M.mem)

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem Move.tail_off {y : X} (hy : y ∉ χ.symm '' Metric.closedBall z₁ ρ) : tail χ φ ζ₀ m₀ V y = 0 := by
  classical
  unfold tail
  split_ifs with h1 h2
  · exact absurd ⟨ζ₀, small_mem M.cut.pos M.mem, h2.symm⟩ hy
  · rw [M.cut.zero _ fun h => hy ⟨_, h, χ.left_inv h1⟩]; simp
  · rfl

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem Move.tail_chart {z : ℂ} (hz : z ∈ χ.target) (hne : z ≠ ζ₀) :
    tail χ φ ζ₀ m₀ V (χ.symm z) = φ z * m₀ (χ.symm z) / (z - ζ₀) := by
  classical
  have h1 : χ.symm z ≠ χ.symm ζ₀ := fun h => hne (χ.symm.injOn hz M.mem_target h)
  unfold tail
  rw [ite_eq_left (χ.map_target hz), ite_eq_right h1, χ.right_inv hz]

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
/-- The moved function in the chart: `m₀ D / (z - ζ₀)`. -/
theorem Move.sum_chart (ζ : ℂ) {z : ℂ} (hz : z ∈ χ.target) (hne : z ≠ ζ₀) :
    m₀ (χ.symm z) + (ζ₀ - ζ) * tail χ φ ζ₀ m₀ V (χ.symm z) =
      m₀ (χ.symm z) * Dn φ ζ₀ ζ z * (z - ζ₀)⁻¹ := by
  have h1 := sub_ne_zero.2 hne
  rw [M.tail_chart hz hne, Dn]
  field_simp

omit [IsManifold 𝓘(ℂ) ω X] in
theorem Move.off_point {y : X} (hy : y ∉ χ.symm '' Metric.closedBall z₁ ρ) :
    ∀ᶠ y' in 𝓝 y, y' ∉ χ.symm '' Metric.closedBall z₁ ρ :=
  (isClosed_disc (isCompact_closedBall _ _) M.sub).isOpen_compl.mem_nhds hy

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
/-- A good value at the zero of `m₀`: the tail is then smooth there. -/
theorem Move.exists_value : ∃ V : ℂ, χ.symm ζ₀ ≠ o → ∃ v : ℂ → ℂ, ContDiffAt ℝ ∞ v ζ₀ ∧
    ∀ᶠ z in 𝓝 ζ₀, tail χ φ ζ₀ m₀ V (χ.symm z) = v z := by
  classical
  have hζ := M.mem_target
  by_cases ho : χ.symm ζ₀ = o
  · exact ⟨0, fun h => absurd ho h⟩
  obtain ⟨v, v1, -, v3⟩ := M.div.2 χ M.hol (χ.symm ζ₀) (χ.map_target hζ)
  rw [χ.right_inv hζ] at v1 v3
  refine ⟨v ζ₀, fun _ => ⟨v, v1, ?_⟩⟩
  rw [eventually_nhdsWithin_iff] at v3
  have h1 : ∀ᶠ z in 𝓝 ζ₀, ‖z - z₁‖ ≤ ρ / 2 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds M.mem] with z hz
    have := mem_ball_iff_norm.1 hz
    have := M.cut.pos
    linarith
  filter_upwards [v3, h1, χ.open_target.mem_nhds hζ] with z e1 e2 e3
  by_cases hz : z = ζ₀
  · rw [hz]
    unfold tail
    rw [ite_eq_left (χ.map_target hζ), ite_eq_left rfl]
  · have h2 := sub_ne_zero.2 hz
    rw [M.tail_chart e3 hz, M.cut.one z e2, e1 hz, ite_eq_left rfl, ite_eq_right ho, sub_zero, zpow_one, one_mul,
      mul_div_cancel_left₀ _ h2]

variable (hV : χ.symm ζ₀ ≠ o → ∃ v : ℂ → ℂ, ContDiffAt ℝ ∞ v ζ₀ ∧
    ∀ᶠ z in 𝓝 ζ₀, tail χ φ ζ₀ m₀ V (χ.symm z) = v z)

include hV in
/-- The two parts of the moved function are bounded after the multiplication by the weight. -/
theorem Move.bounded [CompactSpace X] {r : X → ℝ} (hr : IsPoleWeight o r) :
    (∃ C, ∀ y, ‖(r y : ℂ) * m₀ y‖ ≤ C) ∧ ∃ C, ∀ y, ‖(r y : ℂ) * tail χ φ ζ₀ m₀ V y‖ ≤ C := by
  classical
  have hrc : Continuous fun y => (r y : ℂ) := continuous_ofReal.comp (weight_continuous hr)
  have cm : ∀ p, p ≠ o → ContinuousAt m₀ p := fun p hp =>
    continuousAt_of (mem_chart_source ℂ p) (M.div.1 _ (holChart_chartAt p) p (mem_chart_source ℂ p) hp).1.continuousAt
  constructor
  · refine bdd_of_local fun p => ?_
    by_cases hp : p = o
    · subst hp
      obtain ⟨v, v1, -, v3⟩ := M.div.2 _ (holChart_chartAt p) p (mem_chart_source ℂ p)
      refine bdd_near_pole hr (holChart_chartAt p) (mem_chart_source ℂ p) v1.continuousAt ?_ v3
      rw [ite_eq_left rfl]
      split_ifs <;> simp
    · exact bdd_of_continuousAt (hrc.continuousAt.mul (cm p hp))
  · refine bdd_of_local fun p => ?_
    by_cases hpK : p ∈ χ.symm '' Metric.closedBall z₁ ρ
    swap
    · refine ⟨0, ?_⟩
      filter_upwards [M.off_point hpK] with y hy
      rw [M.tail_off hy, mul_zero, norm_zero]
    obtain ⟨w, hw, rfl⟩ := hpK
    have hwt := M.sub hw
    have hws := χ.map_target hwt
    have ev0 : ∀ {q : ℂ}, q ∈ χ.target → ∀ᶠ z in 𝓝[≠] q, z ∈ χ.target ∧ z ≠ q := fun hq => by
      filter_upwards [nhdsWithin_le_nhds (χ.open_target.mem_nhds hq), self_mem_nhdsWithin] with z h1 h2
      exact ⟨h1, h2⟩
    by_cases hp : χ.symm w = o
    · -- at the pole
      obtain ⟨v, v1, -, v3⟩ := M.div.2 χ M.hol (χ.symm w) hws
      have ho : o ∈ χ.source := hp ▸ hws
      have how : χ o = w := by rw [← hp, χ.right_inv hwt]
      rw [χ.right_inv hwt] at v1 v3
      rw [hp] at v3 ⊢
      by_cases hz : w = ζ₀
      · -- the zero of `m₀` cancels with the pole
        refine bdd_near_pole hr M.hol ho (v := fun z => φ z * v z) (n := -1) ?_ (Or.inr rfl) ?_
        · rw [how]; exact M.cut.smooth.continuous.continuousAt.mul v1.continuousAt
        · rw [how]
          filter_upwards [v3, ev0 hwt] with z e1 e2
          rw [M.tail_chart e2.1 (hz ▸ e2.2), e1, ite_eq_left (by rw [← hz, hp]), ite_eq_left rfl, sub_self, zpow_zero,
            zpow_neg_one, hz]
          ring
      · refine bdd_near_pole hr M.hol ho (v := fun z => φ z * v z * (z - ζ₀)⁻¹) (n := -1) ?_ (Or.inr rfl) ?_
        · rw [how]
          exact (M.cut.smooth.continuous.continuousAt.mul v1.continuousAt).mul
            ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 hz))
        · rw [how]
          have h1 : o ≠ χ.symm ζ₀ := fun h => hz (χ.symm.injOn hwt M.mem_target (hp.trans h))
          have h2 : ∀ᶠ z in 𝓝[≠] w, z ≠ ζ₀ := nhdsWithin_le_nhds (continuousAt_id.eventually_ne hz)
          filter_upwards [v3, ev0 hwt, h2] with z e1 e2 e3
          rw [M.tail_chart e2.1 e3, e1, ite_eq_right h1, ite_eq_left rfl, zero_sub]
          ring
    · refine bdd_of_continuousAt (hrc.continuousAt.mul (continuousAt_of hws ?_))
      rw [χ.right_inv hwt]
      by_cases hz : w = ζ₀
      · subst hz
        obtain ⟨v, v1, v2⟩ := hV hp
        exact v1.continuousAt.congr_of_eventuallyEq v2
      · have h1 := (M.div.1 χ M.hol (χ.symm w) hws hp).1.continuousAt
        rw [χ.right_inv hwt] at h1
        have h2 : ContinuousAt (fun z => φ z * m₀ (χ.symm z) / (z - ζ₀)) w :=
          (M.cut.smooth.continuous.continuousAt.mul h1).div (continuousAt_id.sub continuousAt_const)
            (sub_ne_zero.2 hz)
        refine h2.congr_of_eventuallyEq ?_
        filter_upwards [χ.open_target.mem_nhds hwt, continuousAt_id.eventually_ne hz] with z e1 e2
        exact M.tail_chart e1 e2

include hV in
/-- **The moved function** has its zero at the new point. -/
theorem Move.isDivFun {ζ : ℂ} (hζ : ζ ∈ Metric.ball z₁ (ρ / 8)) {F : X → ℂ} {b : closedForms X}
    (hF : ∀ χ', HolChart χ' → ContDiffOn ℝ ∞ (fun z => F (χ'.symm z)) χ'.target)
    (hb : ∀ χ', HolChart χ' → ∀ z ∈ χ'.target, push χ (kf φ ζ₀ ζ) χ' z =
      dbarC (fun ζ => F (χ'.symm ζ)) z + 2 * Real.pi * I * b.1 χ' z) :
    IsDivFun o (χ.symm ζ) (b₀ + b) fun y => cexp (-F y) * (m₀ y + (ζ₀ - ζ) * tail χ φ ζ₀ m₀ V y) := by
  classical
  have hKc := isClosed_disc (χ := χ) (isCompact_closedBall z₁ ρ) M.sub
  have hζK := small_mem M.cut.pos hζ
  have hζt := M.sub hζK
  -- the exponential factor
  have hE : ∀ χ', HolChart χ' → ∀ z ∈ χ'.target, ContDiffAt ℝ ∞ (fun z => cexp (-F (χ'.symm z))) z ∧
      dbarC (fun z => cexp (-F (χ'.symm z))) z = -dbarC (fun ζ => F (χ'.symm ζ)) z * cexp (-F (χ'.symm z)) := by
    intro χ' hχ' z hz
    have h1 := (hF χ' hχ').contDiffAt (χ'.open_target.mem_nhds hz)
    have h2 : DifferentiableAt ℝ (fun ζ => F (χ'.symm ζ)) z := h1.differentiableAt (by simp)
    refine ⟨((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).contDiffAt.comp z h1.neg, ?_⟩
    have h3 : HasFDerivAt (fun z => cexp (-F (χ'.symm z)))
        (cexp (-F (χ'.symm z)) • -fderiv ℝ (fun ζ => F (χ'.symm ζ)) z) z := h2.hasFDerivAt.neg.cexp
    simp only [dbarC, h3.fderiv, _root_.smul_apply, _root_.neg_apply, smul_eq_mul]
    ring
  -- the equation, for a product with a function that satisfies the first equation
  have hsum : ∀ χ' z, (b₀ + b).1 χ' z = b₀.1 χ' z + b.1 χ' z := fun _ _ => rfl
  refine isDivFun_of_local fun p => ?_
  by_cases hp : p ∈ χ.symm '' Metric.closedBall z₁ ρ
  swap
  · -- off the disc nothing changes but the exponential factor
    set χ' := chartAt ℂ p with hχ'def
    have hχ' : HolChart χ' := holChart_chartAt p
    have hps : p ∈ χ'.source := mem_chart_source ℂ p
    have hpt := χ'.map_source hps
    have near : ∀ᶠ z in 𝓝 (χ' p), z ∈ χ'.target ∧ χ'.symm z ∉ χ.symm '' Metric.closedBall z₁ ρ :=
      ev_mem hpt hKc.isOpen_compl (by rw [χ'.left_inv hps]; exact hp)
    have eqn : (fun z => cexp (-F (χ'.symm z)) * (m₀ (χ'.symm z) + (ζ₀ - ζ) * tail χ φ ζ₀ m₀ V (χ'.symm z))) =ᶠ[𝓝 (χ' p)]
        fun z => cexp (-F (χ'.symm z)) * m₀ (χ'.symm z) := by
      filter_upwards [near] with z hz
      rw [M.tail_off hz.2, mul_zero, add_zero]
    have hpζ : p ≠ χ.symm ζ := fun h => hp ⟨ζ, hζK, h.symm⟩
    have hpζ₀ : p ≠ χ.symm ζ₀ := fun h => hp ⟨ζ₀, small_mem M.cut.pos M.mem, h.symm⟩
    refine ⟨χ', hχ', hps, fun hpo => ?_, ?_, ?_⟩
    · exact ((hE χ' hχ' _ hpt).1.mul (M.div.1 χ' hχ' p hps hpo).1).congr_of_eventuallyEq eqn
    · obtain ⟨v, v1, v2, v3⟩ := M.div.2 χ' hχ' p hps
      refine ⟨fun z => cexp (-F (χ'.symm z)) * v z, (hE χ' hχ' _ hpt).1.mul v1, mul_ne_zero (Complex.exp_ne_zero _) v2, ?_⟩
      filter_upwards [v3, nhdsWithin_le_nhds eqn] with z e1 e2
      rw [e2, e1, ite_eq_right hpζ, ite_eq_right hpζ₀]
      ring
    · have h1 := DivFun.eventually_ne χ' hps o
      filter_upwards [h1, nhdsWithin_le_nhds near, nhdsWithin_le_nhds eqn.eventuallyEq_nhds] with z e1 e2 e3
      have g1 := M.div.1 χ' hχ' (χ'.symm z) (χ'.map_target e1.1) e1.2
      rw [χ'.right_inv e1.1] at g1
      have g2 := hE χ' hχ' z e1.1
      have g3 := hb χ' hχ' z e1.1
      rw [push_off (k := kf φ ζ₀ ζ) (fun z hz => by rw [kf, dbar_outer M.cut hz]; ring) e2.2] at g3
      rw [dbarC_congr e3, dbarC_mul (g2.1.differentiableAt (by simp)) (g1.1.differentiableAt (by simp)), g2.2, g1.2,
        hsum]
      have e4 : cexp (-F (χ'.symm z)) * (m₀ (χ'.symm z) + (ζ₀ - ζ) * tail χ φ ζ₀ m₀ V (χ'.symm z)) =
          cexp (-F (χ'.symm z)) * m₀ (χ'.symm z) := e3.eq_of_nhds
      rw [e4]
      linear_combination (cexp (-F (χ'.symm z)) * m₀ (χ'.symm z)) * g3
  · obtain ⟨w, hw, rfl⟩ := hp
    have hwt := M.sub hw
    have hws := χ.map_target hwt
    have formula : ∀ z ∈ χ.target, z ≠ ζ₀ →
        cexp (-F (χ.symm z)) * (m₀ (χ.symm z) + (ζ₀ - ζ) * tail χ φ ζ₀ m₀ V (χ.symm z)) =
          cexp (-F (χ.symm z)) * (m₀ (χ.symm z) * (Dn φ ζ₀ ζ z * (z - ζ₀)⁻¹)) := fun z hz hne => by
      rw [M.sum_chart ζ hz hne, mul_assoc]
    have formula' : ∀ z ∈ χ.target, z ≠ ζ₀ →
        (fun z => cexp (-F (χ.symm z)) * (m₀ (χ.symm z) + (ζ₀ - ζ) * tail χ φ ζ₀ m₀ V (χ.symm z))) =ᶠ[𝓝 z]
          fun z => cexp (-F (χ.symm z)) * (m₀ (χ.symm z) * (Dn φ ζ₀ ζ z * (z - ζ₀)⁻¹)) := fun z hz hne => by
      filter_upwards [χ.open_target.mem_nhds hz, continuousAt_id.eventually_ne hne] with z' h1 h2
      exact formula z' h1 h2
    have hD := Dn_smooth (ζ₀ := ζ₀) (ζ := ζ) M.cut
    have hinv : ∀ z, z ≠ ζ₀ → ContDiffAt ℝ ∞ (fun z : ℂ => (z - ζ₀)⁻¹) z ∧ dbarC (fun z : ℂ => (z - ζ₀)⁻¹) z = 0 :=
      fun z hz => ⟨(contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.2 hz),
        dbarC_of_hol ((differentiableAt_id.sub_const ζ₀).fun_inv (sub_ne_zero.2 hz))⟩
    refine ⟨χ, M.hol, hws, fun hpo => ?_, ?_, ?_⟩
    · rw [χ.right_inv hwt]
      by_cases hz : w = ζ₀
      · subst hz
        obtain ⟨v, v1, v2⟩ := hV hpo
        have g1 := (M.div.1 χ M.hol _ hws hpo).1
        rw [χ.right_inv hwt] at g1
        have g2 : ContDiffAt ℝ ∞ (fun z => tail χ φ w m₀ V (χ.symm z)) w := v1.congr_of_eventuallyEq v2
        exact (hE χ M.hol _ hwt).1.mul (g1.add (contDiffAt_const.mul g2))
      · have g1 := (M.div.1 χ M.hol _ hws hpo).1
        rw [χ.right_inv hwt] at g1
        exact ((hE χ M.hol _ hwt).1.mul (g1.mul (hD.contDiffAt.mul (hinv w hz).1))).congr_of_eventuallyEq
          (formula' w hwt hz)
    · obtain ⟨v, v1, v2, v3⟩ := M.div.2 χ M.hol _ hws
      rw [χ.right_inv hwt] at v1 v2 v3 ⊢
      have iff1 : ∀ {q : ℂ}, q ∈ χ.target → (χ.symm w = χ.symm q ↔ w = q) := fun hq =>
        ⟨fun h => χ.symm.injOn hwt hq h, fun h => by rw [h]⟩
      -- the factor `D`
      have fD : ∃ d : ℂ → ℂ, ContDiffAt ℝ ∞ d w ∧ d w ≠ 0 ∧ ∀ᶠ z in 𝓝 w, Dn φ ζ₀ ζ z =
          (z - w) ^ (if χ.symm w = χ.symm ζ then 1 else 0 : ℤ) * d z := by
        by_cases h1 : w = ζ
        · refine ⟨fun _ => 1, contDiffAt_const, one_ne_zero, ?_⟩
          rw [ite_eq_left ((iff1 hζt).2 h1), h1]
          filter_upwards [Metric.isOpen_ball.mem_nhds hζ] with z hz
          have e1 := mem_ball_iff_norm.1 hz
          have e2 := M.cut.pos
          rw [Dn_near M.cut (by linarith), zpow_one, mul_one]
        · refine ⟨Dn φ ζ₀ ζ, hD.contDiffAt, fun h0 => h1 (Dn_eq_zero M.cut M.mem hζ h0), ?_⟩
          rw [ite_eq_right fun h => h1 ((iff1 hζt).1 h)]
          exact Filter.Eventually.of_forall fun z => by rw [zpow_zero, one_mul]
      -- the factor `z - ζ₀`
      have fE : ∃ d : ℂ → ℂ, ContDiffAt ℝ ∞ d w ∧ d w ≠ 0 ∧ ∀ᶠ z in 𝓝[≠] w, (z - ζ₀)⁻¹ =
          ((z - w) ^ (if χ.symm w = χ.symm ζ₀ then 1 else 0 : ℤ))⁻¹ * d z ∧ z ≠ ζ₀ := by
        by_cases h1 : w = ζ₀
        · refine ⟨fun _ => 1, contDiffAt_const, one_ne_zero, ?_⟩
          rw [ite_eq_left ((iff1 M.mem_target).2 h1), h1]
          filter_upwards [self_mem_nhdsWithin] with z hz
          exact ⟨by rw [zpow_one, mul_one], hz⟩
        · refine ⟨fun z => (z - ζ₀)⁻¹, (hinv w h1).1, inv_ne_zero (sub_ne_zero.2 h1), ?_⟩
          rw [ite_eq_right fun h => h1 ((iff1 M.mem_target).1 h)]
          filter_upwards [nhdsWithin_le_nhds (continuousAt_id.eventually_ne h1)] with z hz
          exact ⟨by rw [zpow_zero, inv_one, one_mul], hz⟩
      obtain ⟨d, d1, d2, d3⟩ := fD
      obtain ⟨d', d1', d2', d3'⟩ := fE
      refine ⟨fun z => cexp (-F (χ.symm z)) * (v z * (d z * d' z)), (hE χ M.hol _ hwt).1.mul (v1.mul (d1.mul d1')),
        mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero v2 (mul_ne_zero d2 d2')), ?_⟩
      filter_upwards [v3, nhdsWithin_le_nhds d3, d3', self_mem_nhdsWithin,
        nhdsWithin_le_nhds (χ.open_target.mem_nhds hwt)] with z e1 e2 e3 e4 e5
      have hzw : z - w ≠ 0 := sub_ne_zero.2 e4
      rw [formula z e5 e3.2, e1, e2, e3.1, zpow_sub₀ hzw, zpow_sub₀ hzw]
      have h1 : (z - w) ^ (if χ.symm w = χ.symm ζ₀ then 1 else 0 : ℤ) ≠ 0 := zpow_ne_zero _ hzw
      field_simp
    · rw [χ.right_inv hwt]
      have h1 := DivFun.eventually_ne χ hws o
      have h2 := DivFun.eventually_ne χ hws (χ.symm ζ₀)
      rw [χ.right_inv hwt] at h1 h2
      filter_upwards [h1, h2] with z e1 e2
      have hz : z ≠ ζ₀ := fun h => e2.2 (by rw [h])
      have g1 := M.div.1 χ M.hol (χ.symm z) (χ.map_target e1.1) e1.2
      rw [χ.right_inv e1.1] at g1
      have g2 := hE χ M.hol z e1.1
      have g3 := hb χ M.hol z e1.1
      rw [push_self _ e1.1] at g3
      have g4 := hinv z hz
      have d1 : DifferentiableAt ℝ (Dn φ ζ₀ ζ) z := hD.differentiable (by simp) z
      have d2 := g4.1.differentiableAt (n := ∞) (by simp)
      have d3 := g1.1.differentiableAt (n := ∞) (by simp)
      have k1 := kf_mul M.cut M.mem hζ z
      have d4 : DifferentiableAt ℝ (fun z => Dn φ ζ₀ ζ z * (z - ζ₀)⁻¹) z := d1.mul d2
      have d5 : DifferentiableAt ℝ (fun z => m₀ (χ.symm z) * (Dn φ ζ₀ ζ z * (z - ζ₀)⁻¹)) z := d3.mul d4
      rw [dbarC_congr (formula' z e1.1 hz), dbarC_mul (g2.1.differentiableAt (by simp)) d5,
        dbarC_mul d3 d4, dbarC_mul d1 d2, g2.2, g1.2, g4.2, ← k1, hsum, formula z e1.1 hz]
      linear_combination (cexp (-F (χ.symm z)) * m₀ (χ.symm z) * Dn φ ζ₀ ζ z * (z - ζ₀)⁻¹) * g3

end SurfaceMove

section Assembly

variable (R : RefSurface) {o : R.X} {r : R.X → ℝ}

/-- **The smooth family over a disc**, from one function with a zero in this disc. -/
theorem exists_disc_family (hr : IsPoleWeight o r) {χ : OpenPartialHomeomorph R.X ℂ} {z₁ : ℂ} {ρ : ℝ}
    {φ : ℂ → ℂ} {ζ₀ : ℂ} {β₀ : Fin R.g ⊕ Fin R.g → ℝ} {m₀ : R.X → ℂ}
    (M : Move o χ z₁ ρ φ ζ₀ (∑ l, β₀ l • R.basis.e l) m₀) :
    ∃ (β : ℂ → Fin R.g ⊕ Fin R.g → ℝ) (m : ℂ → R.X → ℂ) (n : ℂ → Bdd R.X),
      ContDiffOn ℝ ∞ β (Metric.ball z₁ (ρ / 8)) ∧ ContDiffOn ℝ ∞ n (Metric.ball z₁ (ρ / 8)) ∧
      ∀ ζ ∈ Metric.ball z₁ (ρ / 8), IsDivFun o (χ.symm ζ) (∑ l, β ζ l • R.basis.e l) (m ζ) ∧
        ∀ y, n ζ y = r y * m ζ y := by
  obtain ⟨V, hV⟩ := M.exists_value
  obtain ⟨κ, hκ, hκ'⟩ := exists_curve M.cut M.mem
  obtain ⟨B, F, hBF⟩ := exists_hodgeCLM R.h R.isArea R.basis.e R.basis.span M.hol (isCompact_closedBall z₁ ρ) M.sub
  obtain ⟨b₁, b₂⟩ := M.bounded hV hr
  let N₀ : Bdd R.X := toBdd _ b₁
  let N₁ : Bdd R.X := toBdd _ b₂
  refine ⟨fun ζ => β₀ + B (κ ζ), fun ζ y => cexp (-F (κ ζ) y) * (m₀ y + (ζ₀ - ζ) * tail χ φ ζ₀ m₀ V y),
    fun ζ => NormedSpace.exp (-F (κ ζ)) * (N₀ + (ζ₀ - ζ) • N₁), ?_, ?_, fun ζ hζ => ⟨?_, fun y => ?_⟩⟩
  · exact contDiffOn_const.add (B.contDiff.comp_contDiffOn hκ)
  · have h1 : ContDiffOn ℝ ∞ (fun ζ => NormedSpace.exp (-F (κ ζ))) (Metric.ball z₁ (ρ / 8)) :=
      contDiff_expB.comp_contDiffOn (F.contDiff.comp_contDiffOn hκ).neg
    have h2 : ContDiff ℝ ∞ fun ζ : ℂ => ζ₀ - ζ := contDiff_const.sub contDiff_id
    exact h1.mul (contDiffOn_const.add (h2.contDiffOn.smul contDiffOn_const))
  · obtain ⟨h1, h2⟩ := hκ' ζ hζ
    obtain ⟨h3, h4⟩ := hBF _ h1
    have h5 : (fun z => (κ ζ).1 z) = kf φ ζ₀ ζ := funext h2
    rw [h5] at h4
    have h6 : ∑ l, (β₀ + B (κ ζ)) l • R.basis.e l =
        ∑ l, β₀ l • R.basis.e l + ∑ l, B (κ ζ) l • R.basis.e l := by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [h6]
    exact M.isDivFun hV hζ h3 h4
  · rw [lp.infty_coeFn_mul, Pi.mul_apply, exp_apply, lp.coeFn_neg, Pi.neg_apply, lp.coeFn_add, Pi.add_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    change _ * ((r y : ℂ) * m₀ y + (ζ₀ - ζ) * ((r y : ℂ) * tail χ φ ζ₀ m₀ V y)) = _
    ring

/-- The points that are the zero of a function with the pole `o`. -/
def reach (o : R.X) : Set R.X :=
  {x | ∃ (β₀ : Fin R.g ⊕ Fin R.g → ℝ) (m₀ : R.X → ℂ), IsDivFun o x (∑ l, β₀ l • R.basis.e l) m₀}

theorem exists_disc (x : R.X) : ∃ ρ : ℝ, 0 < ρ ∧
    Metric.closedBall (chartAt ℂ x x) ρ ⊆ (chartAt ℂ x).target :=
  Metric.nhds_basis_closedBall.mem_iff.1 ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))

/-- In a small disc either all points are reached or none. -/
theorem reach_local (hr : IsPoleWeight o r) (x₁ : R.X) :
    ∃ U ∈ 𝓝 x₁, ∀ x ∈ U, x ∈ reach R o → ∀ x' ∈ U, x' ∈ reach R o := by
  obtain ⟨ρ, hρ, hsub⟩ := exists_disc R x₁
  obtain ⟨φ, hφ⟩ := exists_cutoff (chartAt ℂ x₁ x₁) hρ
  have hx := mem_chart_source ℂ x₁
  refine ⟨(chartAt ℂ x₁).source ∩ chartAt ℂ x₁ ⁻¹' Metric.ball (chartAt ℂ x₁ x₁) (ρ / 8),
    ((chartAt ℂ x₁).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨hx, Metric.mem_ball_self (by positivity)⟩, ?_⟩
  rintro x hxU ⟨β₀, m₀, h₀⟩ x' hxU'
  have M : Move o (chartAt ℂ x₁) (chartAt ℂ x₁ x₁) ρ φ (chartAt ℂ x₁ x) (∑ l, β₀ l • R.basis.e l) m₀ :=
    { hol := holChart_chartAt x₁
      cut := hφ
      sub := hsub
      mem := hxU.2
      div := by rw [(chartAt ℂ x₁).left_inv hxU.1]; exact h₀ }
  obtain ⟨β, m, n, -, -, h⟩ := exists_disc_family R hr M
  have h1 := (h _ hxU'.2).1
  rw [(chartAt ℂ x₁).left_inv hxU'.1] at h1
  exact ⟨_, _, h1⟩

/-- **Every point is reached**, since the surface is connected. -/
theorem reach_univ (hr : IsPoleWeight o r) : reach R o = univ := by
  refine IsClopen.eq_univ ⟨⟨?_⟩, ?_⟩ ⟨o, 0, fun _ => 1, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hU, h⟩ := reach_local R hr x
    filter_upwards [hU] with y hy hy'
    exact hx (h y hy hy' x (mem_of_mem_nhds hU))
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hU, h⟩ := reach_local R hr x
    filter_upwards [hU] with y hy
    exact h x (mem_of_mem_nhds hU) hx y hy
  · have h : ∑ l, (0 : Fin R.g ⊕ Fin R.g → ℝ) l • R.basis.e l = 0 := by simp
    rw [h]
    exact isDivFun_one o

end Assembly

end PointFamily

/-- **Such families exist** near every point. -/
theorem exists_pointFamily (R : RefSurface) (o : R.X) (r : R.X → ℝ) (hr : IsPoleWeight o r) (x₀ : R.X) :
    ∃ p : PointFamily R o r, x₀ ∈ p.χ.source := by
  obtain ⟨β₀, m₀, h₀⟩ := (PointFamily.reach_univ R hr ▸ mem_univ x₀ : x₀ ∈ PointFamily.reach R o)
  obtain ⟨ρ, hρ, hsub⟩ := PointFamily.exists_disc R x₀
  obtain ⟨φ, hφ⟩ := PointFamily.exists_cutoff (chartAt ℂ x₀ x₀) hρ
  have hx := mem_chart_source ℂ x₀
  set χ := chartAt ℂ x₀ with hχ
  have hball : χ x₀ ∈ Metric.ball (χ x₀) (ρ / 8) := Metric.mem_ball_self (by positivity)
  obtain ⟨β, m, n, h1, h2, h3⟩ := PointFamily.exists_disc_family R hr
    { hol := holChart_chartAt x₀
      cut := hφ
      sub := hsub
      mem := hball
      div := by rw [χ.left_inv hx]; exact h₀ }
  have hU : IsOpen (χ.source ∩ χ ⁻¹' Metric.ball (χ x₀) (ρ / 8)) := χ.isOpen_inter_preimage Metric.isOpen_ball
  have ht : ∀ ζ ∈ (χ.restr (χ.source ∩ χ ⁻¹' Metric.ball (χ x₀) (ρ / 8))).target,
      ζ ∈ Metric.ball (χ x₀) (ρ / 8) := by
    intro ζ hζ
    rw [OpenPartialHomeomorph.restr_target, hU.interior_eq] at hζ
    have := hζ.2.2
    rwa [mem_preimage, χ.right_inv hζ.1] at this
  refine ⟨{
    χ := χ.restr (χ.source ∩ χ ⁻¹' Metric.ball (χ x₀) (ρ / 8))
    hol := PointLine.holChart_restr (holChart_chartAt x₀) hU
    β := β
    m := m
    n := n
    β_smooth := h1.mono ht
    n_smooth := h2.mono ht
    div := fun ζ hζ => (h3 ζ (ht ζ hζ)).1
    n_eq := fun ζ hζ y _ => (h3 ζ (ht ζ hζ)).2 y }, ?_⟩
  rw [OpenPartialHomeomorph.restr_source, hU.interior_eq]
  exact ⟨hx, hx, hball⟩

end LaughlinBerry
