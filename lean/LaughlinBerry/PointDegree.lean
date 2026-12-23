-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.PinBundle
public import LaughlinBerry.Reciprocity

@[expose] public section

/-!
# The degree of the line of the functions with a moving zero

The functions with a zero at `x` form a line over the surface of all `x`. Its curvature is minus the normalized
area form, up to an exact form (`exists_pointCurv`).

Proof. The imaginary part of the connection form is a real one-form with the coefficient `cf`, and
`4 Im ∂(cf)` is the curvature up to the factor `-1/2π`. It does not depend on the family, so it is a function
`Kf` on the surface times the area form. Fix a point `zs`. Off `zs` the form `cf - Im d log n(zs)` does not
depend on the family either. With a cutoff near `zs` it becomes a smooth global form, so the integral of its
curl vanishes. What remains is an integral near `zs`, which gives `∫ Kf = 2π`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

namespace PointDegree

open HigherGenus Harmonic Reciprocity PinBundleAux

/-! ### The integral as a functional -/

section Functional

/-- The integral of measurable bounded functions extends to a bounded functional. -/
theorem exists_functional (R : RefSurface) : ∃ Λ : Bdd R.X →L[ℂ] ℂ, ∀ f ∈ Meas R.X, Λ f = ∫ y, f y ∂R.area := by
  have hfin := area_finite R
  have hint : ∀ f : Meas R.X, Integrable (fun y => (f : Bdd R.X) y) R.area := fun f =>
    Integrable.of_bound (C := ‖(f : Bdd R.X)‖) (Measurable.aestronglyMeasurable f.2)
      (Filter.Eventually.of_forall fun y => PointFamily.apply_le _ y)
  let L : Meas R.X →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ y, (f : Bdd R.X) y ∂R.area
      map_add' := fun f g => integral_add (hint f) (hint g)
      map_smul' := fun c f => integral_const_mul c _ }
  obtain ⟨Λ, h, -⟩ := exists_extension_norm_eq (Meas R.X) (L.mkContinuous (R.area.real univ) fun f => by
    have h1 := norm_integral_le_of_norm_le_const (μ := R.area) (C := ‖(f : Bdd R.X)‖)
      (Filter.Eventually.of_forall fun y => PointFamily.apply_le (f : Bdd R.X) y)
    rw [mul_comm] at h1
    exact h1)
  exact ⟨Λ, fun f hf => h ⟨f, hf⟩⟩

/-- The integral, as a functional on all bounded functions. -/
def Lam (R : RefSurface) : Bdd R.X →L[ℂ] ℂ := (exists_functional R).choose

theorem Lam_eq {R : RefSurface} {f : Bdd R.X} (hf : f ∈ Meas R.X) : Lam R f = ∫ y, f y ∂R.area :=
  (exists_functional R).choose_spec f hf

variable {X : Type}

/-- Complex conjugation of bounded functions. -/
def cj : Bdd X →L[ℝ] Bdd X :=
  LinearMap.mkContinuous
    { toFun := fun f => PointFamily.toBdd (fun y => conj (f y))
        ⟨‖f‖, fun y => by rw [RCLike.norm_conj]; exact PointFamily.apply_le f y⟩
      map_add' := fun f g => by
        ext y
        change conj ((f + g : Bdd X) y) = conj (f y) + conj (g y)
        rw [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun t f => by
        ext y
        change conj ((t • f : Bdd X) y) = t • conj (f y)
        rw [lp.coeFn_smul, Pi.smul_apply, real_smul, real_smul, map_mul, conj_ofReal] } 1 fun f => by
    rw [one_mul]
    exact lp.norm_le_of_forall_le (norm_nonneg f) fun y => by
      change ‖conj (f y)‖ ≤ ‖f‖
      rw [RCLike.norm_conj]
      exact PointFamily.apply_le f y

theorem cj_apply (f : Bdd X) (y : X) : cj f y = conj (f y) := rfl

theorem mul_apply (f g : Bdd X) (y : X) : (f * g : Bdd X) y = f y * g y := by
  rw [lp.infty_coeFn_mul]; rfl

theorem cj_mul_mem {R : RefSurface} {f g : Bdd R.X} (hf : f ∈ Meas R.X) (hg : g ∈ Meas R.X) :
    cj f * g ∈ Meas R.X := by
  have h1 : ((cj f * g : Bdd R.X) : R.X → ℂ) = fun y => conj (f y) * g y := by
    funext y; rw [mul_apply, cj_apply]
  change Measurable ((cj f * g : Bdd R.X) : R.X → ℂ)
  rw [h1]
  exact (continuous_conj.measurable.comp hf).mul hg

end Functional

/-! ### The connection form is smooth -/

section Conn

variable {R : RefSurface} {o : R.X} {r : R.X → ℝ}

/-- The numerator of the connection form. -/
def co (p : PointFamily R o r) (z ξ : ℂ) : ℂ := Lam R (cj (p.n z) * fderiv ℝ p.n z ξ)

/-- The square of the norm. -/
def nn (p : PointFamily R o r) (z : ℂ) : ℂ := Lam R (cj (p.n z) * p.n z)

variable {p : PointFamily R o r} {z : ℂ}

theorem co_eq (hr : IsPoleWeight o r) (hz : z ∈ p.χ.target) (ξ : ℂ) :
    co p z ξ = ∫ y, conj (p.n z y) * (fderiv ℝ p.n z ξ : Bdd R.X) y ∂R.area := by
  rw [co, Lam_eq (cj_mul_mem (n_measurable hr hz) (fderiv_measurable hr p hz ξ))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp only [mul_apply, cj_apply])

theorem nn_eq (hr : IsPoleWeight o r) (hz : z ∈ p.χ.target) :
    nn p z = ((∫ y, ‖p.n z y‖ ^ 2 ∂R.area : ℝ) : ℂ) := by
  rw [nn, Lam_eq (cj_mul_mem (n_measurable hr hz) (n_measurable hr hz)), ← normSq_integral]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp only [mul_apply, cj_apply])

theorem conn_eq (hr : IsPoleWeight o r) (hz : z ∈ p.χ.target) (ξ : ℂ) : p.conn z ξ = co p z ξ / nn p z := by
  rw [PointFamily.conn, co_eq hr hz, nn_eq hr hz]

theorem nn_ne (hr : IsPoleWeight o r) (hz : z ∈ p.χ.target) : nn p z ≠ 0 := by
  rw [nn_eq hr hz]
  exact ofReal_ne_zero.2 (norm_integral_ne hr p hz)

theorem nn_re (hr : IsPoleWeight o r) (hz : z ∈ p.χ.target) : nn p z = ((nn p z).re : ℂ) ∧ 0 < (nn p z).re := by
  have h1 := nn_eq hr hz
  have h2 : 0 ≤ ∫ y, ‖p.n z y‖ ^ 2 ∂R.area := integral_nonneg fun y => by positivity
  constructor
  · rw [h1, ofReal_re]
  · rw [h1, ofReal_re]
    exact lt_of_le_of_ne h2 (norm_integral_ne hr p hz).symm

theorem n_contDiffAt (hz : z ∈ p.χ.target) : ContDiffAt ℝ ∞ p.n z :=
  p.n_smooth.contDiffAt (p.χ.open_target.mem_nhds hz)

theorem dn_contDiffAt (hz : z ∈ p.χ.target) (ξ : ℂ) : ContDiffAt ℝ ∞ (fun w => fderiv ℝ p.n w ξ) z :=
  ((n_contDiffAt hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem co_smooth (hz : z ∈ p.χ.target) (ξ : ℂ) : ContDiffAt ℝ ∞ (fun w => co p w ξ) z :=
  ((Lam R).restrictScalars ℝ).contDiff.contDiffAt.comp z
    ((cj.contDiff.contDiffAt.comp z (n_contDiffAt hz)).mul (dn_contDiffAt hz ξ))

theorem nn_smooth (hz : z ∈ p.χ.target) : ContDiffAt ℝ ∞ (nn p) z :=
  ((Lam R).restrictScalars ℝ).contDiff.contDiffAt.comp z
    ((cj.contDiff.contDiffAt.comp z (n_contDiffAt hz)).mul (n_contDiffAt hz))

theorem conn_smooth (hr : IsPoleWeight o r) (hz : z ∈ p.χ.target) (ξ : ℂ) :
    ContDiffAt ℝ ∞ (fun w => p.conn w ξ) z := by
  refine ((co_smooth hz ξ).mul ((nn_smooth hz).inv (nn_ne hr hz))).congr_of_eventuallyEq ?_
  filter_upwards [p.χ.open_target.mem_nhds hz] with w hw
  rw [conn_eq hr hw, div_eq_mul_inv]
  rfl

theorem co_lin (z ξ : ℂ) : co p z ξ = ξ.re * co p z 1 + ξ.im * co p z I := by
  have h1 : fderiv ℝ p.n z ξ = ξ.re • fderiv ℝ p.n z 1 + ξ.im • fderiv ℝ p.n z I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp only [real_smul, mul_one]
    exact (re_add_im ξ).symm
  have h2 : ∀ (t : ℝ) (f : Bdd R.X), Lam R (t • f) = t * Lam R f := fun t f => by
    have := ((Lam R).restrictScalars ℝ).map_smul t f
    rw [real_smul] at this
    exact this
  rw [co, h1, mul_add, mul_smul_comm, mul_smul_comm, map_add, h2, h2]
  rfl

theorem conn_lin (hr : IsPoleWeight o r) (hz : z ∈ p.χ.target) (ξ : ℂ) :
    p.conn z ξ = ξ.re * p.conn z 1 + ξ.im * p.conn z I := by
  rw [conn_eq hr hz, conn_eq hr hz, conn_eq hr hz, co_lin z ξ]
  ring

/-- The real part of the connection form is exact. -/
theorem conn_re (hr : IsPoleWeight o r) (hz : z ∈ p.χ.target) (ξ : ℂ) :
    (p.conn z ξ).re = fderiv ℝ (fun w => 1 / 2 * Real.log (nn p w).re) z ξ := by
  have h1 : HasFDerivAt p.n (fderiv ℝ p.n z) z := ((n_contDiffAt hz).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun w => cj (p.n w)) (cj.comp (fderiv ℝ p.n z)) z := cj.hasFDerivAt.comp z h1
  have h3 := (h2.mul h1)
  have h4 : HasFDerivAt (nn p) (((Lam R).restrictScalars ℝ).comp
      (cj (p.n z) • fderiv ℝ p.n z + p.n z • cj.comp (fderiv ℝ p.n z))) z :=
    ((Lam R).restrictScalars ℝ).hasFDerivAt.comp z h3
  have hm := n_measurable hr hz
  have hm' := fderiv_measurable hr p hz ξ
  have h5 : Lam R (cj (fderiv ℝ p.n z ξ) * p.n z) = conj (co p z ξ) := by
    rw [Lam_eq (cj_mul_mem hm' hm), co_eq hr hz, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [mul_apply, cj_apply, map_mul, conj_conj]
    ring
  have h6 : (((Lam R).restrictScalars ℝ).comp
      (cj (p.n z) • fderiv ℝ p.n z + p.n z • cj.comp (fderiv ℝ p.n z))) ξ = co p z ξ + conj (co p z ξ) := by
    rw [← h5, mul_comm (cj (fderiv ℝ p.n z ξ)), co, ← map_add]
    rfl
  obtain ⟨h7, h8⟩ := nn_re hr hz
  have h9 : HasFDerivAt (fun w => (nn p w).re) (reCLM.comp (((Lam R).restrictScalars ℝ).comp
      (cj (p.n z) • fderiv ℝ p.n z + p.n z • cj.comp (fderiv ℝ p.n z)))) z := reCLM.hasFDerivAt.comp z h4
  have h10 := (h9.log h8.ne').const_mul (1 / 2)
  rw [h10.fderiv, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, h6,
    conn_eq hr hz, h7, div_ofReal_re]
  simp only [reCLM_apply, add_re, conj_re, smul_eq_mul, ofReal_re]
  field_simp
  ring

theorem logn_smooth (hr : IsPoleWeight o r) (hz : z ∈ p.χ.target) :
    ContDiffAt ℝ ∞ (fun w => 1 / 2 * Real.log (nn p w).re) z :=
  contDiffAt_const.mul ((reCLM.contDiff.contDiffAt.comp z (nn_smooth hz)).log (nn_re hr hz).2.ne')

theorem symm2 {ℓ : ℂ → ℝ} (h : ContDiffAt ℝ ∞ ℓ z) (u v : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ ℓ w u) z v = fderiv ℝ (fun w => fderiv ℝ ℓ w v) z u := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ ℓ) z := (h.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have h2 : ∀ u, HasFDerivAt (fun w => fderiv ℝ ℓ w u) ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ ℓ) z)) z :=
    fun u => (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp z h1.hasFDerivAt
  rw [(h2 u).fderiv, (h2 v).fderiv]
  exact h.isSymmSndFDerivAt (by simp) v u

/-- The coefficient of the imaginary part of the connection form. -/
def cf (p : PointFamily R o r) (z : ℂ) : ℂ := 1 / 2 * (((p.conn z 1).im : ℂ) + I * ((p.conn z I).im : ℂ))

theorem cf_val (hr : IsPoleWeight o r) (hz : z ∈ p.χ.target) (ξ : ℂ) :
    (p.conn z ξ).im = 2 * (conj (cf p z) * ξ).re := by
  rw [conn_lin hr hz ξ, cf]
  simp [mul_re, mul_im]
  ring

theorem cf_smooth (hr : IsPoleWeight o r) (hz : z ∈ p.χ.target) : ContDiffAt ℝ ∞ (cf p) z := by
  have h1 := fun ξ => (ofRealCLM.contDiff.comp imCLM.contDiff).contDiffAt.comp z (conn_smooth hr hz ξ)
  exact contDiffAt_const.mul ((h1 1).add (contDiffAt_const.mul (h1 I)))

/-- **The curvature** in terms of the coefficient. -/
theorem curv_eq (hr : IsPoleWeight o r) (hz : z ∈ p.χ.target) (ξ ξ' : ℂ) :
    p.curv z ξ ξ' = ((-(4 * (dC (cf p) z).im * (conj ξ * ξ').im / (2 * Real.pi)) : ℝ) : ℂ) := by
  have hU : HasFDerivAt (fun w => p.conn w 1) (fderiv ℝ (fun w => p.conn w 1) z) z :=
    ((conn_smooth hr hz 1).differentiableAt (by simp)).hasFDerivAt
  have hV : HasFDerivAt (fun w => p.conn w I) (fderiv ℝ (fun w => p.conn w I) z) z :=
    ((conn_smooth hr hz I).differentiableAt (by simp)).hasFDerivAt
  set U := fderiv ℝ (fun w => p.conn w 1) z
  set V := fderiv ℝ (fun w => p.conn w I) z
  have h1 : ∀ η v : ℂ, fderiv ℝ (fun w => p.conn w η) z v = η.re * U v + η.im * V v := by
    intro η v
    have h2 : (fun w => p.conn w η) =ᶠ[𝓝 z] fun w => (η.re : ℂ) * p.conn w 1 + (η.im : ℂ) * p.conn w I := by
      filter_upwards [p.χ.open_target.mem_nhds hz] with w hw using conn_lin hr hw η
    have h3 : HasFDerivAt (fun w => (η.re : ℂ) * p.conn w 1 + (η.im : ℂ) * p.conn w I) _ z :=
      (hU.const_mul (η.re : ℂ)).add (hV.const_mul (η.im : ℂ))
    rw [h2.fderiv_eq, h3.fderiv]
    simp
  -- the real parts
  have hre : ∀ η v : ℂ, (fderiv ℝ (fun w => p.conn w η) z v).re =
      fderiv ℝ (fun w => fderiv ℝ (fun w => 1 / 2 * Real.log (nn p w).re) w η) z v := by
    intro η v
    have h2 : HasFDerivAt (fun w => (p.conn w η).re) (reCLM.comp (fderiv ℝ (fun w => p.conn w η) z)) z :=
      reCLM.hasFDerivAt.comp z ((conn_smooth hr hz η).differentiableAt (by simp)).hasFDerivAt
    have h3 : (fun w => (p.conn w η).re) =ᶠ[𝓝 z]
        fun w => fderiv ℝ (fun w => 1 / 2 * Real.log (nn p w).re) w η := by
      filter_upwards [p.χ.open_target.mem_nhds hz] with w hw using conn_re hr hw η
    rw [← h3.fderiv_eq, h2.fderiv]
    rfl
  have hsym : (V 1).re = (U I).re := by
    have h2 := hre I 1
    have h3 := hre 1 I
    rw [symm2 (logn_smooth hr hz) I 1] at h2
    exact h2.trans h3.symm
  -- the derivative of the coefficient
  have hc : (dC (cf p) z).im = 1 / 4 * ((V 1).im - (U I).im) := by
    have h2 : HasFDerivAt (fun w => ((p.conn w 1).im : ℂ)) ((ofRealCLM.comp imCLM).comp U) z :=
      (ofRealCLM.comp imCLM).hasFDerivAt.comp z hU
    have h3 : HasFDerivAt (fun w => ((p.conn w I).im : ℂ)) ((ofRealCLM.comp imCLM).comp V) z :=
      (ofRealCLM.comp imCLM).hasFDerivAt.comp z hV
    have h4 : HasFDerivAt (cf p) _ z := (h2.add (h3.const_mul I)).const_mul (1 / 2)
    rw [dC, h4.fderiv]
    simp [mul_re, mul_im]
    ring
  rw [PointFamily.curv, h1 ξ' ξ, h1 ξ ξ', real_lin U ξ, real_lin V ξ, real_lin U ξ', real_lin V ξ', hc]
  have h5 : V 1 - U I = I * (((V 1).im - (U I).im : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [hsym]
    · simp
  have h6 : (ξ'.re * (ξ.re * U 1 + ξ.im * U I) + ξ'.im * (ξ.re * V 1 + ξ.im * V I)) -
      (ξ.re * (ξ'.re * U 1 + ξ'.im * U I) + ξ.im * (ξ'.re * V 1 + ξ'.im * V I)) =
      ((ξ.re * ξ'.im - ξ.im * ξ'.re : ℝ) : ℂ) * (V 1 - U I) := by push_cast; ring
  have h7 : (conj ξ * ξ').im = ξ.re * ξ'.im - ξ.im * ξ'.re := by simp [mul_im]; ring
  rw [h6, h5, h7]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  linear_combination ((ξ.re : ℂ) * ξ'.im - ξ.im * ξ'.re) * (((V 1).im : ℂ) - (U I).im) * I_sq

end Conn

/-! ### The form `Im d log N` -/

section Om

variable {N : ℂ → ℂ} {z : ℂ}

/-- The coefficient of the form `Im (dN / N)`. -/
def om (N : ℂ → ℂ) (z : ℂ) : ℂ :=
  1 / 2 * (((fderiv ℝ N z 1 / N z).im : ℂ) + I * ((fderiv ℝ N z I / N z).im : ℂ))

theorem om_val (N : ℂ → ℂ) (z ξ : ℂ) : (fderiv ℝ N z ξ / N z).im = 2 * (conj (om N z) * ξ).re := by
  have h1 : fderiv ℝ N z ξ / N z = ξ.re * (fderiv ℝ N z 1 / N z) + ξ.im * (fderiv ℝ N z I / N z) := by
    rw [real_lin (fderiv ℝ N z) ξ]; ring
  rw [h1, om]
  simp [mul_re, mul_im]
  ring

theorem coef_ext {w w' : ℂ} (h : ∀ ξ, (conj w * ξ).re = (conj w' * ξ).re) : w = w' := by
  have h1 := h 1
  have h2 := h I
  simp [mul_re] at h1 h2
  exact Complex.ext h1 h2

theorem om_smooth (hN : ContDiffAt ℝ ∞ N z) (h0 : N z ≠ 0) : ContDiffAt ℝ ∞ (om N) z := by
  have h1 : ∀ ξ : ℂ, ContDiffAt ℝ ∞ (fun w => ((fderiv ℝ N w ξ / N w).im : ℂ)) z := fun ξ => by
    have h2 : ContDiffAt ℝ ∞ (fun w => fderiv ℝ N w ξ * (N w)⁻¹) z :=
      ((hN.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).mul (hN.inv h0)
    exact (ofRealCLM.contDiff.comp imCLM.contDiff).contDiffAt.comp z h2
  exact contDiffAt_const.mul ((h1 1).add (contDiffAt_const.mul (h1 I)))

/-- The form is closed. -/
theorem om_closed (hN : ContDiffAt ℝ ∞ N z) (h0 : N z ≠ 0) : (dC (om N) z).im = 0 := by
  let ℓ : ℂ → ℝ := fun w => (Complex.log (N w / N z)).im
  have hs : N z / N z ∈ slitPlane := by rw [div_self h0]; exact one_mem_slitPlane
  have hd : ContDiffAt ℝ ∞ (fun w => N w / N z) z := hN.div_const _
  have hlog : ContDiffAt ℝ ∞ Complex.log (N z / N z) := (Complex.contDiffAt_log hs).restrict_scalars ℝ
  have hlog' : ContDiffAt ℝ ∞ (fun w => Complex.log (N w / N z)) z :=
    ContDiffAt.comp (g := Complex.log) (f := fun w => N w / N z) z hlog hd
  have hℓ : ContDiffAt ℝ ∞ ℓ z := imCLM.contDiff.contDiffAt.comp z hlog'
  have h1 : om N =ᶠ[𝓝 z] dbarC fun w => (ℓ w : ℂ) := by
    have h2 : ∀ᶠ w in 𝓝 z, N w / N z ∈ slitPlane :=
      hd.continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds hs)
    have h3 : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 N w := (hN.of_le (m := 1) (by simp)).eventually (by simp)
    filter_upwards [h2, h3, hN.continuousAt.eventually_ne h0] with w hw hw' hw0
    have h4 : HasFDerivAt (fun w => N w / N z) ((N z)⁻¹ • fderiv ℝ N w) w := by
      simpa [div_eq_inv_mul] using (hw'.differentiableAt one_ne_zero).hasFDerivAt.const_mul (N z)⁻¹
    have h5 := (hasStrictFDerivAt_log_real hw).hasFDerivAt.comp w h4
    have h6 : HasFDerivAt (fun w => (ℓ w : ℂ)) ((ofRealCLM.comp imCLM).comp
        (((N w / N z)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp ((N z)⁻¹ • fderiv ℝ N w))) w :=
      (ofRealCLM.comp imCLM).hasFDerivAt.comp w h5
    have h7 : ∀ ξ : ℂ, (((N w / N z)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp ((N z)⁻¹ • fderiv ℝ N w)) ξ =
        fderiv ℝ N w ξ / N w := by
      intro ξ
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
        smul_eq_mul]
      field_simp
    have h8 : ∀ ξ : ℂ, ((ofRealCLM.comp imCLM).comp
        (((N w / N z)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp ((N z)⁻¹ • fderiv ℝ N w))) ξ = ((fderiv ℝ N w ξ / N w).im : ℂ) := by
      intro ξ
      rw [← h7]
      rfl
    rw [om, dbarC, h6.fderiv, h8, h8]
  have h3 : ContDiffAt ℝ 2 ℓ z := hℓ.of_le (by simp)
  have h4 := laplacian_eq_dC_dbarC (contDiffAt_ofReal h3)
  rw [← laplacian_ofReal h3] at h4
  have h5 := congrArg Complex.im h4
  have h6 : (4 * dC (dbarC fun ζ => (ℓ ζ : ℂ)) z).im = 4 * (dC (dbarC fun ζ => (ℓ ζ : ℂ)) z).im := by
    rw [Complex.mul_im]; norm_num
  rw [ofReal_im, h6] at h5
  rw [dC_congr h1]
  linarith

end Om

/-! ### Two families at the same point -/

section Change

variable {R : RefSurface} {o : R.X} {r : R.X → ℝ}

/-- The value at a fixed point. -/
def Nz (p : PointFamily R o r) (zs : R.X) (w : ℂ) : ℂ := p.n w zs

/-- The global part of the connection form. -/
def Df (p : PointFamily R o r) (zs : R.X) (z : ℂ) : ℂ := cf p z - om (Nz p zs) z

theorem Nz_smooth {p : PointFamily R o r} {z : ℂ} (hz : z ∈ p.χ.target) (zs : R.X) : ContDiffAt ℝ ∞ (Nz p zs) z :=
  (PointFamily.evalR zs).contDiff.contDiffAt.comp z (n_contDiffAt hz)

theorem Nz_ne (hr : IsPoleWeight o r) {p : PointFamily R o r} {z : ℂ} (hz : z ∈ p.χ.target) {zs : R.X} (h : zs ≠ o)
    (h' : p.χ.symm z ≠ zs) : Nz p zs z ≠ 0 := n_ne hr p hz h h'.symm

theorem tr_analytic (p p' : PointFamily R o r) {z : ℂ} (hz : z ∈ p.χ.target) (hz' : p.χ.symm z ∈ p'.χ.source) :
    AnalyticAt ℂ (tr p p') z := by
  have h1 := trans_analyticAt p.hol p'.hol (p.χ.map_target hz) hz'
  rwa [p.χ.right_inv hz] at h1

theorem exists_change (hr : IsPoleWeight o r) (p p' : PointFamily R o r) {z : ℂ} (hz : z ∈ p.χ.target)
    (hz' : p.χ.symm z ∈ p'.χ.source) : ∃ lam : ℂ → ℂ, lam z ≠ 0 ∧ ContDiffAt ℝ ∞ lam z ∧
      (∀ᶠ w in 𝓝 z, cf p w = cf p' (tr p p' w) * conj (deriv (tr p p') w) - om lam w) ∧
      ∀ zs, zs ≠ o → p.χ.symm z ≠ zs →
        om (Nz p zs) z = om (Nz p' zs) (tr p p' z) * conj (deriv (tr p p') z) - om lam z := by
  obtain ⟨κ, G, lam, hG, hl0, hl, h1⟩ := exists_compare hr p p' hz hz'
  have h2 : ∀ᶠ w in 𝓝 z, ∀ y, y ≠ o → p'.n (tr p p' w) y = lam w * G y * p.n w y := h1.mono fun w hw => hw.2
  have h3 : ∀ᶠ w in 𝓝 z, w ∈ p.χ.target ∧ p.χ.symm w ∈ p'.χ.source :=
    (show ∀ᶠ w in 𝓝 z, w ∈ p.χ.target from p.χ.open_target.mem_nhds hz).and
      ((p.χ.symm.continuousAt hz).eventually_mem (p'.χ.open_source.mem_nhds hz'))
  have h4 : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 lam w := (hl.of_le (m := 1) (by simp)).eventually (by simp)
  refine ⟨lam, hl0, hl, ?_, fun zs hzs hne => ?_⟩
  · filter_upwards [h2.eventually_nhds, h3, h4, hl.continuousAt.eventually_ne hl0] with w w1 w2 w3 w4
    have h5 := conn_change hr p p' w2.1 w2.2 hG.1 w4 (w3.differentiableAt one_ne_zero) w1
    refine coef_ext fun ξ => ?_
    have h6 := congrArg Complex.im (h5 ξ)
    rw [add_im, cf_val hr (z := tr p p' w) (p'.χ.map_source w2.2), cf_val hr w2.1, om_val] at h6
    have h7 : conj (cf p' (tr p p' w) * conj (deriv (tr p p') w) - om lam w) * ξ =
        conj (cf p' (tr p p' w)) * (deriv (tr p p') w * ξ) - conj (om lam w) * ξ := by
      rw [map_sub, map_mul, conj_conj]; ring
    rw [h7, sub_re]
    linarith
  · have hN' : Nz p' zs (tr p p' z) = lam z * G zs * Nz p zs z := h2.self_of_nhds zs hzs
    have hN0 := Nz_ne hr hz hzs hne
    have hG0 : G zs ≠ 0 := hG.ne_zero zs
    have e1 : (fun w => Nz p' zs (tr p p' w)) =ᶠ[𝓝 z] fun w => lam w * (G zs * Nz p zs w) := by
      filter_upwards [h2] with w hw
      change p'.n (tr p p' w) zs = _
      rw [hw zs hzs, mul_assoc]
      rfl
    have d1 : HasFDerivAt lam (fderiv ℝ lam z) z := (hl.differentiableAt (by simp)).hasFDerivAt
    have d2 : HasFDerivAt (Nz p zs) (fderiv ℝ (Nz p zs) z) z := ((Nz_smooth hz zs).differentiableAt (by simp)).hasFDerivAt
    have d3 := d1.mul (d2.const_mul (G zs))
    refine coef_ext fun ξ => ?_
    have h5 := fderiv_comp_hol (F := Nz p' zs) (φ := tr p p')
      ((Nz_smooth (p'.χ.map_source hz') zs).differentiableAt (by simp)) (tr_analytic p p' hz hz').differentiableAt ξ
    rw [e1.fderiv_eq] at h5
    have h6 : fderiv ℝ (fun w => lam w * (G zs * Nz p zs w)) z ξ =
        lam z * (G zs * fderiv ℝ (Nz p zs) z ξ) + G zs * Nz p zs z * fderiv ℝ lam z ξ := by
      have h8 : HasFDerivAt (fun w => lam w * (G zs * Nz p zs w)) _ z := d3
      rw [h8.fderiv]
      simp
    rw [h6] at h5
    have h7 : fderiv ℝ (Nz p' zs) (tr p p' z) (deriv (tr p p') z * ξ) / Nz p' zs (tr p p' z) =
        fderiv ℝ (Nz p zs) z ξ / Nz p zs z + fderiv ℝ lam z ξ / lam z := by
      rw [← h5, hN']
      field_simp
    have h8 := congrArg Complex.im h7
    rw [add_im, om_val, om_val, om_val] at h8
    have h9 : conj (om (Nz p' zs) (tr p p' z) * conj (deriv (tr p p') z) - om lam z) * ξ =
        conj (om (Nz p' zs) (tr p p' z)) * (deriv (tr p p') z * ξ) - conj (om lam z) * ξ := by
      rw [map_sub, map_mul, conj_conj]; ring
    rw [h9, sub_re]
    linarith

/-- The global part does not depend on the family. -/
theorem Df_change (hr : IsPoleWeight o r) (p p' : PointFamily R o r) {z : ℂ} (hz : z ∈ p.χ.target)
    (hz' : p.χ.symm z ∈ p'.χ.source) {zs : R.X} (hzs : zs ≠ o) (hne : p.χ.symm z ≠ zs) :
    Df p zs z = Df p' zs (tr p p' z) * conj (deriv (tr p p') z) := by
  obtain ⟨lam, -, -, h1, h2⟩ := exists_change hr p p' hz hz'
  rw [Df, Df, h1.self_of_nhds, h2 zs hzs hne]
  ring

/-- The curvature does not depend on the family. -/
theorem curl_change (hr : IsPoleWeight o r) (p p' : PointFamily R o r) {z : ℂ} (hz : z ∈ p.χ.target)
    (hz' : p.χ.symm z ∈ p'.χ.source) :
    (dC (cf p) z).im = ‖deriv (tr p p') z‖ ^ 2 * (dC (cf p') (tr p p' z)).im := by
  obtain ⟨lam, hl0, hl, h1, -⟩ := exists_change hr p p' hz hz'
  have h2 := tr_analytic p p' hz hz'
  have h3 : DifferentiableAt ℝ (cf p') (tr p p' z) :=
    (cf_smooth hr (p'.χ.map_source hz')).differentiableAt (by simp)
  have h4 : DifferentiableAt ℝ (fun w => cf p' (tr p p' w) * conj (deriv (tr p p') w)) z :=
    (DifferentiableAt.comp (g := cf p') z h3 (h2.differentiableAt.restrictScalars ℝ)).mul
      (conjCLE.differentiableAt.comp z (h2.deriv.differentiableAt.restrictScalars ℝ))
  have h5 : DifferentiableAt ℝ (om lam) z := (om_smooth hl hl0).differentiableAt (by simp)
  have h6 : dC (fun w => cf p' (tr p p' w) * conj (deriv (tr p p') w) - om lam w) z =
      dC (fun w => cf p' (tr p p' w) * conj (deriv (tr p p') w)) z - dC (om lam) z := by
    rw [dC, dC, dC, fderiv_fun_sub h4 h5]
    simp only [ContinuousLinearMap.sub_apply]
    ring
  rw [dC_congr h1, h6, dC_pull h3 h2, sub_im, om_closed hl hl0, sub_zero, im_ofReal_mul]

end Change

/-! ### The curvature as a function on the surface -/

section Global

variable {R : RefSurface} {o : R.X} {r : R.X → ℝ}

/-- A family near each point. -/
def Pf (hr : IsPoleWeight o r) (x : R.X) : PointFamily R o r := (exists_pointFamily R o r hr x).choose

theorem Pf_mem (hr : IsPoleWeight o r) (x : R.X) : x ∈ (Pf hr x).χ.source := (exists_pointFamily R o r hr x).choose_spec

/-- The curvature, divided by the area form. -/
def Kf (hr : IsPoleWeight o r) (x : R.X) : ℝ :=
  4 * (dC (cf (Pf hr x)) ((Pf hr x).χ x)).im / R.h.dens (Pf hr x).χ ((Pf hr x).χ x)

theorem Kf_eq (hr : IsPoleWeight o r) (p : PointFamily R o r) {x : R.X} (hx : x ∈ p.χ.source) :
    4 * (dC (cf p) (p.χ x)).im = R.h.dens p.χ (p.χ x) * Kf hr x := by
  have hx' := Pf_mem hr x
  have hz := p.χ.map_source hx
  have hxz := p.χ.left_inv hx
  have h1 := curl_change hr p (Pf hr x) hz (by rwa [hxz])
  have h2 := R.h.change p.χ (Pf hr x).χ p.hol (Pf hr x).hol x ⟨hx, hx'⟩
  have h3 : tr p (Pf hr x) (p.χ x) = (Pf hr x).χ x := by rw [tr, hxz]
  have h4 := (R.h.pos _ (Pf hr x).hol _ ((Pf hr x).χ.map_source hx')).ne'
  have h5 : deriv (tr p (Pf hr x)) (p.χ x) = deriv (fun z => (Pf hr x).χ (p.χ.symm z)) (p.χ x) := rfl
  rw [h1, h3, h2, h5, Kf]
  field_simp

theorem cf_smoothOn (hr : IsPoleWeight o r) (p : PointFamily R o r) : ContDiffOn ℝ ∞ (cf p) p.χ.target :=
  fun _ hz => (cf_smooth hr hz).contDiffWithinAt

theorem Kf_smooth (hr : IsPoleWeight o r) : SmoothFun (Kf hr) := by
  refine smoothFun_of_local fun x => ⟨(Pf hr x).χ, (Pf hr x).hol, Pf_mem hr x, ?_⟩
  set p := Pf hr x
  have hz := p.χ.map_source (Pf_mem hr x)
  have h1 : ContDiffOn ℝ ∞ (fun z => 4 * (dC (cf p) z).im / R.h.dens p.χ z) p.χ.target :=
    (contDiffOn_const.mul (imCLM.contDiff.comp_contDiffOn (contDiffOn_dC p.χ.open_target (cf_smoothOn hr p)))).div
      (R.h.smooth p.χ p.hol) fun z hz => (R.h.pos p.χ p.hol z hz).ne'
  refine (h1.contDiffAt (p.χ.open_target.mem_nhds hz)).congr_of_eventuallyEq ?_
  filter_upwards [p.χ.open_target.mem_nhds hz] with w hw
  have h2 := Kf_eq hr p (p.χ.map_target hw)
  rw [p.χ.right_inv hw] at h2
  rw [h2, mul_div_cancel_left₀ _ (R.h.pos p.χ p.hol w hw).ne']

/-! ### The global form -/

/-- The conjugate derivative of the change of coordinates. -/
def T (p : PointFamily R o r) (χ : OpenPartialHomeomorph R.X ℂ) (z : ℂ) : ℂ :=
  conj (deriv (fun w => p.χ (χ.symm w)) z)

theorem T_smooth (p : PointFamily R o r) {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {z : ℂ}
    (hz : z ∈ χ.target) (hx : χ.symm z ∈ p.χ.source) :
    ContDiffAt ℝ ∞ (T p χ) z ∧ ContDiffAt ℝ ∞ (fun w => p.χ (χ.symm w)) z := by
  have h1 := trans_analyticAt hχ p.hol (χ.map_target hz) hx
  rw [χ.right_inv hz] at h1
  exact ⟨conjCLE.contDiff.contDiffAt.comp z ((h1.deriv.contDiffAt (n := ∞)).restrict_scalars ℝ),
    (h1.contDiffAt (n := ∞)).restrict_scalars ℝ⟩

theorem T_change (p : PointFamily R o r) {χ χ' : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ)
    (hχ' : HolChart χ') {x : R.X} (hx : x ∈ χ.source) (hx' : x ∈ χ'.source) (hp : x ∈ p.χ.source) :
    T p χ (χ x) = T p χ' (χ' x) * conj (deriv (fun z => χ' (χ.symm z)) (χ x)) := by
  rw [T, T, ← map_mul, deriv_trans_trans hχ hχ' p.hol hx hx' hp]

variable (hr : IsPoleWeight o r) (zs : R.X) (ρ : ℝ)

/-- The part with the cutoff. -/
def Sf (χ : OpenPartialHomeomorph R.X ℂ) (z : ℂ) : ℂ :=
  open Classical in if χ.symm z ∈ (Pf hr zs).χ.source then
    (cut ρ (‖(Pf hr zs).χ (χ.symm z) - (Pf hr zs).χ zs‖ ^ 2) : ℂ) * om (Nz (Pf hr zs) zs) ((Pf hr zs).χ (χ.symm z)) *
      T (Pf hr zs) χ z else 0

/-- **The global form.** -/
def Af (χ : OpenPartialHomeomorph R.X ℂ) (z : ℂ) : ℂ :=
  open Classical in if χ.symm z = zs then cf (Pf hr zs) ((Pf hr zs).χ (χ.symm z)) * T (Pf hr zs) χ z
  else Df (Pf hr (χ.symm z)) zs ((Pf hr (χ.symm z)).χ (χ.symm z)) * T (Pf hr (χ.symm z)) χ z + Sf hr zs ρ χ z

variable {zs ρ}

include hr in
/-- The first part, with any family. -/
theorem Df_eq (hzs : zs ≠ o) (p p' : PointFamily R o r) {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {x : R.X}
    (hx : x ∈ χ.source) (hp : x ∈ p.χ.source) (hp' : x ∈ p'.χ.source) (hne : x ≠ zs) :
    Df p zs (p.χ x) * T p χ (χ x) = Df p' zs (p'.χ x) * T p' χ (χ x) := by
  have hz := p.χ.map_source hp
  have hxz := p.χ.left_inv hp
  have h1 := Df_change hr p p' hz (by rwa [hxz]) hzs (by rwa [hxz])
  have h3 : tr p p' (p.χ x) = p'.χ x := by rw [tr, hxz]
  have h5 : deriv (tr p p') (p.χ x) = deriv (fun z => p'.χ (p.χ.symm z)) (p.χ x) := rfl
  rw [h1, h3, h5, T, T, deriv_trans_trans hχ p.hol p'.hol hx hp hp', map_mul]
  ring

/-- Off the point `zs`. -/
theorem Af_off (hzs : zs ≠ o) (p : PointFamily R o r) {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {z : ℂ}
    (hz : z ∈ χ.target) (hp : χ.symm z ∈ p.χ.source) (hne : χ.symm z ≠ zs) :
    Af hr zs ρ χ z = Df p zs (p.χ (χ.symm z)) * T p χ z + Sf hr zs ρ χ z := by
  have h1 := Df_eq hr hzs (Pf hr (χ.symm z)) p hχ (χ.map_target hz) (Pf_mem hr _) hp hne
  rw [χ.right_inv hz] at h1
  rw [Af, if_neg hne, h1]

/-- Near the point `zs`. -/
theorem Af_in (hzs : zs ≠ o) (hρ : 0 < ρ) {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {z : ℂ}
    (hz : z ∈ χ.target) (hp : χ.symm z ∈ (Pf hr zs).χ.source)
    (hn : ‖(Pf hr zs).χ (χ.symm z) - (Pf hr zs).χ zs‖ < 3 * ρ) :
    Af hr zs ρ χ z = cf (Pf hr zs) ((Pf hr zs).χ (χ.symm z)) * T (Pf hr zs) χ z := by
  by_cases hne : χ.symm z = zs
  · rw [Af, if_pos hne]
  · rw [Af_off hr hzs (Pf hr zs) hχ hz hp hne, Sf, if_pos hp,
      cut_one hρ (by nlinarith [norm_nonneg ((Pf hr zs).χ (χ.symm z) - (Pf hr zs).χ zs)]), Df, ofReal_one, one_mul]
    ring

/-- The cutoff vanishes far away. -/
theorem Sf_off (hρ : 0 < ρ) {χ : OpenPartialHomeomorph R.X ℂ} {z : ℂ}
    (h : χ.symm z ∉ (Pf hr zs).χ.symm '' Metric.closedBall ((Pf hr zs).χ zs) (4 * ρ)) : Sf hr zs ρ χ z = 0 := by
  unfold Sf
  split_ifs with hp
  · have h1 : (Pf hr zs).χ (χ.symm z) ∉ Metric.closedBall ((Pf hr zs).χ zs) (4 * ρ) := fun h2 =>
      h ⟨_, h2, (Pf hr zs).χ.left_inv hp⟩
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h1
    rw [cut_zero (by nlinarith), ofReal_zero, zero_mul, zero_mul]
  · rfl

theorem ev_symm {χ : OpenPartialHomeomorph R.X ℂ} {z : ℂ} (hz : z ∈ χ.target) {P : R.X → Prop}
    (h : ∀ᶠ y in 𝓝 (χ.symm z), P y) : ∀ᶠ w in 𝓝 z, P (χ.symm w) := (χ.symm.continuousAt hz).eventually h

theorem Af_isForm (hzs : zs ≠ o) (hρ : 0 < ρ)
    (hb : Metric.closedBall ((Pf hr zs).χ zs) (5 * ρ) ⊆ (Pf hr zs).χ.target) : IsForm (Af hr zs ρ) := by
  set q := Pf hr zs with hq
  have hb4 : Metric.closedBall (q.χ zs) (4 * ρ) ⊆ q.χ.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hb
  have hcl : IsClosed (q.χ.symm '' Metric.closedBall (q.χ zs) (4 * ρ)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (q.χ.continuousOn_symm.mono hb4)).isClosed
  refine ⟨fun χ hχ z hz => ?_, fun χ χ' hχ hχ' x hx => ?_⟩
  · refine ContDiffAt.contDiffWithinAt ?_
    have hzt : ∀ᶠ w in 𝓝 z, w ∈ χ.target := χ.open_target.mem_nhds hz
    by_cases hA : χ.symm z ∈ q.χ.source ∧ ‖q.χ (χ.symm z) - q.χ zs‖ < 3 * ρ
    · obtain ⟨h1, h2⟩ := hA
      obtain ⟨h3, h4⟩ := T_smooth q hχ hz h1
      have h5 : ContDiffAt ℝ ∞ (fun w => cf q (q.χ (χ.symm w)) * T q χ w) z :=
        (ContDiffAt.comp (g := cf q) z (cf_smooth hr (q.χ.map_source h1)) h4).mul h3
      refine h5.congr_of_eventuallyEq ?_
      have h6 : ∀ᶠ w in 𝓝 z, ‖q.χ (χ.symm w) - q.χ zs‖ < 3 * ρ :=
        (h4.continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const h2
      filter_upwards [hzt, ev_symm hz (q.χ.open_source.mem_nhds h1), h6] with w w1 w2 w3
      exact Af_in hr hzs hρ hχ w1 w2 w3
    · have hne : χ.symm z ≠ zs := fun h => hA (by
        rw [h, sub_self, norm_zero]
        exact ⟨Pf_mem hr zs, by positivity⟩)
      set p := Pf hr (χ.symm z)
      have hp : χ.symm z ∈ p.χ.source := Pf_mem hr _
      obtain ⟨h3, h4⟩ := T_smooth p hχ hz hp
      have hpz := p.χ.map_source hp
      have hN0 : Nz p zs (p.χ (χ.symm z)) ≠ 0 := Nz_ne hr hpz hzs (by rwa [p.χ.left_inv hp])
      have h5 : ContDiffAt ℝ ∞ (Df p zs) (p.χ (χ.symm z)) :=
        (cf_smooth hr hpz).sub (om_smooth (Nz_smooth hpz zs) hN0)
      have h6 : ContDiffAt ℝ ∞ (fun w => Df p zs (p.χ (χ.symm w)) * T p χ w) z :=
        (ContDiffAt.comp (g := Df p zs) z h5 h4).mul h3
      have h7 : ContDiffAt ℝ ∞ (Sf hr zs ρ χ) z := by
        by_cases hqs : χ.symm z ∈ q.χ.source
        · obtain ⟨k3, k4⟩ := T_smooth q hχ hz hqs
          have hqz := q.χ.map_source hqs
          have hM0 : Nz q zs (q.χ (χ.symm z)) ≠ 0 := Nz_ne hr hqz hzs (by rwa [q.χ.left_inv hqs])
          have k5 : ContDiffAt ℝ ∞ (fun w => (cut ρ (‖w - q.χ zs‖ ^ 2) : ℂ) * om (Nz q zs) w) (q.χ (χ.symm z)) :=
            (ofRealCLM.contDiff.comp (cutC_contDiff ρ (q.χ zs))).contDiffAt.mul (om_smooth (Nz_smooth hqz zs) hM0)
          refine ((ContDiffAt.comp (g := fun w => (cut ρ (‖w - q.χ zs‖ ^ 2) : ℂ) * om (Nz q zs) w) z k5 k4).mul
            k3).congr_of_eventuallyEq ?_
          filter_upwards [ev_symm hz (q.χ.open_source.mem_nhds hqs)] with w hw
          have hw' : χ.symm w ∈ (Pf hr zs).χ.source := hw
          rw [Sf, if_pos hw']
          rfl
        · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
          have k1 : χ.symm z ∉ q.χ.symm '' Metric.closedBall (q.χ zs) (4 * ρ) := by
            rintro ⟨w, hw, hwz⟩
            exact hqs (hwz ▸ q.χ.map_target (hb4 hw))
          filter_upwards [ev_symm hz (hcl.isOpen_compl.mem_nhds k1)] with w hw using Sf_off hr hρ hw
      refine (h6.add h7).congr_of_eventuallyEq ?_
      filter_upwards [hzt, ev_symm hz (p.χ.open_source.mem_nhds hp), ev_symm hz (isOpen_ne.mem_nhds hne)]
        with w w1 w2 w3 using Af_off hr hzs p hχ w1 w2 w3
  · have e1 := χ.left_inv hx.1
    have e2 := χ'.left_inv hx.2
    have hS : Sf hr zs ρ χ (χ x) = Sf hr zs ρ χ' (χ' x) * conj (deriv (fun z => χ' (χ.symm z)) (χ x)) := by
      rw [Sf, Sf, e1, e2]
      split_ifs with h
      · rw [T_change (Pf hr zs) hχ hχ' hx.1 hx.2 h]
        ring
      · rw [zero_mul]
    by_cases hne : x = zs
    · have h1 : x ∈ q.χ.source := hne ▸ Pf_mem hr zs
      rw [Af, Af, e1, e2, if_pos hne, if_pos hne, T_change (Pf hr zs) hχ hχ' hx.1 hx.2 h1]
      ring
    · rw [Af, Af, e1, e2, if_neg hne, if_neg hne, T_change (Pf hr x) hχ hχ' hx.1 hx.2 (Pf_mem hr x), hS]
      ring

end Global

/-! ### The integral of the curvature -/

section Integral

variable {R : RefSurface} {o : R.X} {r : R.X → ℝ}

theorem isForm_mul {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {a : OpenPartialHomeomorph X ℂ → ℂ → ℂ}
    (ha : IsForm a) (c : ℂ) : IsForm fun χ z => c * a χ z :=
  ⟨fun χ hχ => contDiffOn_const.mul (ha.smooth χ hχ), fun χ χ' hχ hχ' x hx => by
    rw [ha.change χ χ' hχ hχ' x hx, mul_assoc]⟩

theorem dC_mul_left {F : ℂ → ℂ} {z : ℂ} (c : ℂ) (hF : DifferentiableAt ℝ F z) :
    dC (fun w => c * F w) z = c * dC F z := by
  have h2 : dC (fun _ : ℂ => c) z = 0 := by simp [dC]
  rw [dC_mul (F := fun _ => c) (differentiableAt_const _) hF, h2, zero_mul, zero_add]

/-- The term with the derivative of the cutoff. -/
def gt (ρ : ℝ) (N : ℂ → ℂ) (ζ₀ z : ℂ) : ℝ := 4 * (conj ((dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * (z - ζ₀)) * om N z).im

theorem dC_cut (ρ : ℝ) (ζ₀ z : ℂ) : dC (fun w => (cut ρ (‖w - ζ₀‖ ^ 2) : ℂ)) z =
    conj ((dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * (z - ζ₀)) := by
  have h1 : DifferentiableAt ℝ (fun w : ℂ => cut ρ (‖w - ζ₀‖ ^ 2)) z :=
    (cutC_contDiff ρ ζ₀).differentiable (by simp) z
  rw [← dbarC_cut, dC, dbarC]
  simp only [TwoForm.fderiv_coe h1, map_mul, map_add, conj_I, conj_ofReal, map_div₀, map_one, map_ofNat]
  ring

variable (hr : IsPoleWeight o r) {zs : R.X} {ρ : ℝ}

/-- The curl of the global form. -/
theorem curl_Af (hzs : zs ≠ o) (hρ : 0 < ρ)
    (hb : Metric.closedBall ((Pf hr zs).χ zs) (5 * ρ) ⊆ (Pf hr zs).χ.target) (x : R.X) :
    (x ∈ (Pf hr zs).χ.source → div R.h (fun χ z => -I * Af hr zs ρ χ z) x - Kf hr x =
      gt ρ (Nz (Pf hr zs) zs) ((Pf hr zs).χ zs) ((Pf hr zs).χ x) / R.h.dens (Pf hr zs).χ ((Pf hr zs).χ x)) ∧
    (x ∉ (Pf hr zs).χ.symm '' Metric.closedBall ((Pf hr zs).χ zs) (4 * ρ) →
      div R.h (fun χ z => -I * Af hr zs ρ χ z) x - Kf hr x = 0) := by
  have hA := Af_isForm hr hzs hρ hb
  set q := Pf hr zs with hq
  have hb4 : Metric.closedBall (q.χ zs) (4 * ρ) ⊆ q.χ.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hb
  have hcl : IsClosed (q.χ.symm '' Metric.closedBall (q.χ zs) (4 * ρ)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (q.χ.continuousOn_symm.mono hb4)).isClosed
  have hdiv : ∀ (p : PointFamily R o r), x ∈ p.χ.source → div R.h (fun χ z => -I * Af hr zs ρ χ z) x =
      4 * (dC (Af hr zs ρ p.χ) (p.χ x)).im / R.h.dens p.χ (p.χ x) := by
    intro p hp
    have h1 := hA.differentiableAt p.hol (p.χ.map_source hp)
    rw [(isForm_mul hA (-I)).div_chart R.h p.hol hp, dC_mul_left _ h1]
    congr 2
    simp [mul_re]
  have hT1 : ∀ (p : PointFamily R o r) {w : ℂ}, w ∈ p.χ.target → T p p.χ w = 1 := by
    intro p w hw
    have h1 := deriv_trans_self (c := p.χ) (p.χ.map_target hw)
    rw [p.χ.right_inv hw] at h1
    rw [T, h1, map_one]
  constructor
  · intro hx
    set z := q.χ x with hzdef
    have hz : z ∈ q.χ.target := q.χ.map_source hx
    have hd := (R.h.pos q.χ q.hol z hz).ne'
    have hK := Kf_eq hr q hx
    rw [hdiv q hx, ← hzdef]
    rw [← hzdef] at hK
    have hKf : Kf hr x = 4 * (dC (cf q) z).im / R.h.dens q.χ z := by rw [hK, mul_div_cancel_left₀ _ hd]
    rw [hKf, ← sub_div]
    congr 1
    have hzt : ∀ᶠ w in 𝓝 z, w ∈ q.χ.target := q.χ.open_target.mem_nhds hz
    rcases lt_or_ge ‖z - q.χ zs‖ (3 * ρ) with h | h
    · have h1 : Af hr zs ρ q.χ =ᶠ[𝓝 z] cf q := by
        have h6 : ∀ᶠ w in 𝓝 z, ‖w - q.χ zs‖ < 3 * ρ :=
          (continuous_id.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const h
        filter_upwards [hzt, h6] with w w1 w2
        have h2 := Af_in hr hzs hρ q.hol w1 (q.χ.map_target w1) (by rwa [q.χ.right_inv w1])
        rw [h2, ← hq, q.χ.right_inv w1, hT1 q w1, mul_one]
      rw [dC_congr h1, gt, deriv_cut_one hρ (by nlinarith [norm_nonneg (z - q.χ zs)]), ofReal_zero, zero_mul, map_zero,
        zero_mul, zero_im, mul_zero, sub_self]
    · have hne : x ≠ zs := by
        rintro rfl
        rw [← hzdef, sub_self, norm_zero] at h
        linarith
      have hxz : q.χ.symm z = x := q.χ.left_inv hx
      have hN0 : Nz q zs z ≠ 0 := Nz_ne hr hz hzs (by rwa [hxz])
      have hos := om_smooth (Nz_smooth hz zs) hN0
      have h1 : Af hr zs ρ q.χ =ᶠ[𝓝 z] fun w =>
          (cf q w - om (Nz q zs) w) + (cut ρ (‖w - q.χ zs‖ ^ 2) : ℂ) * om (Nz q zs) w := by
        have h6 : ∀ᶠ w in 𝓝 z, q.χ.symm w ≠ zs := ev_symm hz (isOpen_ne.mem_nhds (by rwa [hxz]))
        filter_upwards [hzt, h6] with w w1 w2
        have h2 := Af_off hr (ρ := ρ) hzs q q.hol w1 (q.χ.map_target w1) w2
        rw [h2, Sf, ← hq, if_pos (q.χ.map_target w1), q.χ.right_inv w1, hT1 q w1, mul_one, mul_one, Df]
      have d1 : DifferentiableAt ℝ (cf q) z := (cf_smooth hr hz).differentiableAt (by simp)
      have d2 : DifferentiableAt ℝ (om (Nz q zs)) z := hos.differentiableAt (by simp)
      have d3 : DifferentiableAt ℝ (fun w => (cut ρ (‖w - q.χ zs‖ ^ 2) : ℂ)) z :=
        ofRealCLM.differentiableAt.comp z ((cutC_contDiff ρ (q.χ zs)).differentiable (by simp) z)
      have h3 : dC (fun w => cf q w - om (Nz q zs) w) z = dC (cf q) z - dC (om (Nz q zs)) z := by
        rw [dC, dC, dC, fderiv_fun_sub d1 d2]
        simp only [ContinuousLinearMap.sub_apply]
        ring
      have hcl0 := om_closed (Nz_smooth hz zs) hN0
      rw [dC_congr h1, dC_add (F := fun w => cf q w - om (Nz q zs) w)
        (G := fun w => (cut ρ (‖w - q.χ zs‖ ^ 2) : ℂ) * om (Nz q zs) w) (d1.sub d2) (d3.mul d2), h3,
        dC_mul (F := fun w => (cut ρ (‖w - q.χ zs‖ ^ 2) : ℂ)) d3 d2, dC_cut, gt, add_im, sub_im, add_im, hcl0,
        im_ofReal_mul, hcl0]
      ring
  · intro hx
    set p := Pf hr x
    have hp : x ∈ p.χ.source := Pf_mem hr x
    have hz := p.χ.map_source hp
    have hxz : p.χ.symm (p.χ x) = x := p.χ.left_inv hp
    have hd := (R.h.pos p.χ p.hol _ hz).ne'
    have hne : x ≠ zs := by
      rintro rfl
      exact hx ⟨_, Metric.mem_closedBall_self (by positivity), q.χ.left_inv (Pf_mem hr x)⟩
    have hKf : Kf hr x = 4 * (dC (cf p) (p.χ x)).im / R.h.dens p.χ (p.χ x) := rfl
    rw [hdiv p hp, hKf, ← sub_div]
    have h1 : Af hr zs ρ p.χ =ᶠ[𝓝 (p.χ x)] fun w => cf p w - om (Nz p zs) w := by
      have h6 : ∀ᶠ w in 𝓝 (p.χ x), p.χ.symm w ≠ zs := ev_symm hz (isOpen_ne.mem_nhds (by rwa [hxz]))
      have h7 : ∀ᶠ w in 𝓝 (p.χ x), p.χ.symm w ∉ q.χ.symm '' Metric.closedBall (q.χ zs) (4 * ρ) :=
        ev_symm hz (hcl.isOpen_compl.mem_nhds (by rwa [hxz]))
      filter_upwards [p.χ.open_target.mem_nhds hz, h6, h7] with w w1 w2 w3
      have h2 := Af_off hr (ρ := ρ) hzs p p.hol w1 (p.χ.map_target w1) w2
      rw [h2, Sf_off hr hρ w3, p.χ.right_inv w1, hT1 p w1, mul_one, add_zero, Df]
    have hN0 : Nz p zs (p.χ x) ≠ 0 := Nz_ne hr hz hzs (by rwa [hxz])
    have d1 : DifferentiableAt ℝ (cf p) (p.χ x) := (cf_smooth hr hz).differentiableAt (by simp)
    have d2 : DifferentiableAt ℝ (om (Nz p zs)) (p.χ x) :=
      (om_smooth (Nz_smooth hz zs) hN0).differentiableAt (by simp)
    have h3 : dC (fun w => cf p w - om (Nz p zs) w) (p.χ x) = dC (cf p) (p.χ x) - dC (om (Nz p zs)) (p.χ x) := by
      rw [dC, dC, dC, fderiv_fun_sub d1 d2]
      simp only [ContinuousLinearMap.sub_apply]
      ring
    rw [dC_congr h1, h3, sub_im, om_closed (Nz_smooth hz zs) hN0, sub_zero, sub_self, zero_div]

/-- **Stokes**: the integral of the curvature is an integral near the point `zs`. -/
theorem integral_Kf (hzs : zs ≠ o) (hρ : 0 < ρ)
    (hb : Metric.closedBall ((Pf hr zs).χ zs) (5 * ρ) ⊆ (Pf hr zs).χ.target) :
    ∫ x, Kf hr x ∂R.area = -∫ z, gt ρ (Nz (Pf hr zs) zs) ((Pf hr zs).χ zs) z := by
  have hA := isForm_mul (Af_isForm hr hzs hρ hb) (-I)
  have hfin := area_finite R
  have c1 := (hA.div_smooth R.h).continuous
  have c2 := (Kf_smooth hr).continuous
  have i1 : Integrable (div R.h fun χ z => -I * Af hr zs ρ χ z) R.area :=
    c1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (Kf hr) R.area := c2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb4 : Metric.closedBall ((Pf hr zs).χ zs) (4 * ρ) ⊆ (Pf hr zs).χ.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hb
  have h1 := integral_chart R (Pf hr zs).hol hb4 (F := fun x => div R.h (fun χ z => -I * Af hr zs ρ χ z) x - Kf hr x)
    (c1.sub c2) (fun x hx => (curl_Af hr hzs hρ hb x).2 hx) (G := gt ρ (Nz (Pf hr zs) zs) ((Pf hr zs).χ zs))
    (fun z hz => by
      have h2 := (curl_Af hr hzs hρ hb ((Pf hr zs).χ.symm z)).1 ((Pf hr zs).χ.map_target hz)
      rw [(Pf hr zs).χ.right_inv hz] at h2
      rw [h2, mul_div_cancel₀ _ (R.h.pos _ (Pf hr zs).hol z hz).ne'])
    (fun z hz => by
      have h2 : z ∉ Metric.closedBall ((Pf hr zs).χ zs) (4 * ρ) := fun h => hz (hb4 h)
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h2
      rw [gt, deriv_cut_zero (by nlinarith), ofReal_zero, zero_mul, map_zero, zero_mul, zero_im, mul_zero])
  rw [integral_sub i1 i2, integral_div R hA] at h1
  linarith

/-! ### The integral near the point -/

include hr in
/-- The value of the functions at the point `zs`, as a function of the zero, vanishes to the first order. -/
theorem exists_linear (p : PointFamily R o r) {ζ₀ : ℂ} (h₀ : ζ₀ ∈ p.χ.target) (h0 : p.χ.symm ζ₀ ≠ o) :
    ∃ (a : ℂ) (C δ : ℝ), a ≠ 0 ∧ 0 < C ∧ 0 < δ ∧ Nz p (p.χ.symm ζ₀) ζ₀ = 0 ∧
      ∀ v : ℂ, ‖v‖ < δ → ‖Nz p (p.χ.symm ζ₀) (ζ₀ + v) - a * v‖ ≤ C * ‖v‖ ^ 2 := by
  classical
  set x := p.χ.symm ζ₀ with hxdef
  have hxs : x ∈ p.χ.source := p.χ.map_target h₀
  have hxz : p.χ x = ζ₀ := p.χ.right_inv h₀
  obtain ⟨u, u1, u2, u3⟩ := (p.div ζ₀ h₀).2 p.χ p.hol x hxs
  rw [if_pos hxdef, if_neg h0, sub_zero, hxz] at u3
  rw [hxz] at u1 u2
  obtain ⟨ρ, C, δ, hρ, hC, hδ, hδρ, hb, H⟩ := exists_near hr p h₀
  have hrx : (r x : ℂ) ≠ 0 := ofReal_ne_zero.2 (hr.2.1 x h0).ne'
  have hzero : Nz p x ζ₀ = 0 := by
    rw [Nz, p.n_eq ζ₀ h₀ x h0, (DivFun.value (p.div ζ₀ h₀) p.hol hxs h0).1 hxdef, mul_zero]
  refine ⟨-(r x * u ζ₀), ‖(r x : ℂ) * u ζ₀‖ * C, δ, neg_ne_zero.2 (mul_ne_zero hrx u2),
    mul_pos (norm_pos_iff.2 (mul_ne_zero hrx u2)) hC, hδ, hzero, fun v hv => ?_⟩
  by_cases hv0 : v = 0
  · rw [hv0, add_zero, hzero]; simp
  obtain ⟨-, G, hG, hid, hG1⟩ := H v hv0 hv
  have h : Near p ρ ζ₀ v := ⟨hρ, hb, hv0, by linarith⟩
  have hx' : x ≠ p.χ.symm (ζ₀ + v) := by
    intro h1
    have h2 := congrArg p.χ h1
    rw [hxz, p.χ.right_inv h.mem] at h2
    exact hv0 (by simpa using h2)
  -- the limit of the product formula at the point
  have key : p.m (ζ₀ + v) x = G x * (u ζ₀ * -v) := by
    have hs : Filter.Tendsto p.χ.symm (𝓝 ζ₀) (𝓝 x) := p.χ.symm.continuousAt h₀
    have l1 : Filter.Tendsto (fun w => p.m (ζ₀ + v) (p.χ.symm w)) (𝓝[≠] ζ₀) (𝓝 (p.m (ζ₀ + v) x)) :=
      ((Reciprocity.m_continuousAt h.mem h0).tendsto.comp hs).mono_left nhdsWithin_le_nhds
    have l2 : Filter.Tendsto (fun w => G (p.χ.symm w) * (u w * (w - (ζ₀ + v)))) (𝓝[≠] ζ₀) (𝓝 (G x * (u ζ₀ * -v))) := by
      have k1 : Filter.Tendsto (fun w => G (p.χ.symm w)) (𝓝 ζ₀) (𝓝 (G x)) :=
        ((smoothC_continuous hG).tendsto x).comp hs
      have k2 : Filter.Tendsto (fun w : ℂ => w - (ζ₀ + v)) (𝓝 ζ₀) (𝓝 (-v)) := by
        have k3 : ContinuousAt (fun w : ℂ => w - (ζ₀ + v)) ζ₀ := by fun_prop
        have k4 := k3.tendsto
        rwa [show ζ₀ - (ζ₀ + v) = -v by ring] at k4
      exact (k1.mul (u1.continuousAt.tendsto.mul k2)).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique_of_eventuallyEq l1 l2 ?_
    have k5 : ∀ᶠ w in 𝓝[≠] ζ₀, ‖w - ζ₀‖ < 3 * ρ := by
      have : ∀ᶠ w in 𝓝 ζ₀, ‖w - ζ₀‖ < 3 * ρ :=
        (continuous_id.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const (by
          change ‖ζ₀ - ζ₀‖ < 3 * ρ
          rw [sub_self, norm_zero]; positivity)
      exact nhdsWithin_le_nhds this
    have hTt : ∀ᶠ w in 𝓝[≠] ζ₀, w ∈ p.χ.target := nhdsWithin_le_nhds (p.χ.open_target.mem_nhds h₀)
    filter_upwards [u3, k5, hTt, self_mem_nhdsWithin, nhdsWithin_le_nhds (hs.eventually_ne h0),
      nhdsWithin_le_nhds (hs.eventually_ne hx')] with w w1 w2 w3 w4 w5 w6
    have hw0 : w ≠ ζ₀ := w4
    have w7 : p.χ.symm w ≠ x := fun h1 => hw0 (by rw [← p.χ.right_inv w3, h1, hxz])
    have k6 : w - ζ₀ ≠ 0 := sub_ne_zero.2 hw0
    rw [hid _ w5 w6 w7, facX_symm w3, fac_inner hρ w2.le hw0, w1, zpow_one]
    field_simp
  have hN : Nz p x (ζ₀ + v) = r x * (G x * (u ζ₀ * -v)) := by
    rw [Nz, p.n_eq _ h.mem x h0, key]
  have h5 : Nz p x (ζ₀ + v) - -(r x * u ζ₀) * v = -((r x * u ζ₀) * (G x - 1) * v) := by rw [hN]; ring
  rw [h5, norm_neg, norm_mul, norm_mul]
  calc ‖(r x : ℂ) * u ζ₀‖ * ‖G x - 1‖ * ‖v‖ ≤ ‖(r x : ℂ) * u ζ₀‖ * (C * ‖v‖) * ‖v‖ := by gcongr; exact hG1 x
    _ = _ := by ring

/-- Near a simple zero the form `Im d log N` is the one of the angle, up to a bounded form. -/
theorem om_near {N : ℂ → ℂ} {ζ₀ a : ℂ} {C δ : ℝ} (hN : ContDiffAt ℝ ∞ N ζ₀) (ha : a ≠ 0) (hC : 0 < C) (hδ : 0 < δ)
    (h0 : N ζ₀ = 0) (h : ∀ v : ℂ, ‖v‖ < δ → ‖N (ζ₀ + v) - a * v‖ ≤ C * ‖v‖ ^ 2) :
    ∃ E η : ℝ, 0 < E ∧ 0 < η ∧ ∀ v : ℂ, v ≠ 0 → ‖v‖ < η →
      N (ζ₀ + v) ≠ 0 ∧ ‖om N (ζ₀ + v) - I / 2 * conj v⁻¹‖ ≤ E := by
  -- the derivative at the zero
  have hd : HasFDerivAt N (ContinuousLinearMap.mul ℝ ℂ a) ζ₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h2 : (fun v => N (ζ₀ + v) - N ζ₀ - ContinuousLinearMap.mul ℝ ℂ a v) =O[𝓝 0] fun v : ℂ => ‖v‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with v hv
      rw [mem_ball_zero_iff] at hv
      rw [h0, sub_zero, ContinuousLinearMap.mul_apply', Real.norm_of_nonneg (by positivity)]
      exact h v hv
    exact h2.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  have hfd : DifferentiableAt ℝ (fderiv ℝ N) ζ₀ := (hN.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  obtain ⟨C', hC', h1⟩ := hfd.isBigO_sub.exists_pos
  obtain ⟨δ', hδ', h2⟩ := Metric.eventually_nhds_iff.1 h1.bound
  have hap : 0 < ‖a‖ := norm_pos_iff.2 ha
  refine ⟨2 * (C + C') / ‖a‖, min (min δ δ') (‖a‖ / (2 * C)), by positivity, by positivity, fun v hv0 hv => ?_⟩
  have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hv1 : ‖v‖ < δ := hv.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hv2 : ‖v‖ < δ' := hv.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hv3 : C * ‖v‖ ≤ ‖a‖ / 2 := by
    have h3 := (hv.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  have h3 := h v hv1
  have h4 := h2 (y := ζ₀ + v) (by rwa [dist_eq_norm, add_sub_cancel_left])
  rw [add_sub_cancel_left, hd.fderiv] at h4
  set M := N (ζ₀ + v)
  have h5 : ‖a‖ / 2 * ‖v‖ ≤ ‖M‖ := by
    have h6 := norm_sub_norm_le (a * v) (a * v - M)
    rw [sub_sub_cancel, norm_sub_rev, norm_mul] at h6
    nlinarith
  have hMp : 0 < ‖M‖ := lt_of_lt_of_le (by positivity) h5
  have hM0 : M ≠ 0 := norm_pos_iff.1 hMp
  refine ⟨hM0, ?_⟩
  have key : ∀ ξ : ℂ, ‖ξ‖ = 1 → ‖fderiv ℝ N (ζ₀ + v) ξ / M - ξ * v⁻¹‖ ≤ 2 * (C + C') / ‖a‖ := by
    intro ξ hξ
    set L := fderiv ℝ N (ζ₀ + v)
    have h6 : ‖L ξ - a * ξ‖ ≤ C' * ‖v‖ := by
      have h7 := (L - ContinuousLinearMap.mul ℝ ℂ a).le_opNorm ξ
      rw [hξ, mul_one, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply'] at h7
      exact h7.trans h4
    have h7 : L ξ / M - ξ * v⁻¹ = ((L ξ - a * ξ) * v - (M - a * v) * ξ) / (M * v) := by
      field_simp
      ring
    rw [h7, norm_div, norm_mul M v, div_le_iff₀ (by positivity)]
    have h8 : ‖(L ξ - a * ξ) * v - (M - a * v) * ξ‖ ≤ C' * ‖v‖ * ‖v‖ + C * ‖v‖ ^ 2 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]; gcongr
      · rw [norm_mul, hξ, mul_one]; exact h3
    calc _ ≤ C' * ‖v‖ * ‖v‖ + C * ‖v‖ ^ 2 := h8
      _ = 2 * (C + C') / ‖a‖ * (‖a‖ / 2 * ‖v‖ * ‖v‖) := by field_simp; ring
      _ ≤ _ := by gcongr
  have k1 := (abs_im_le_norm _).trans (key 1 norm_one)
  have k2 := (abs_im_le_norm _).trans (key I norm_I)
  set A := (fderiv ℝ N (ζ₀ + v) 1 / M - 1 * v⁻¹).im
  set B := (fderiv ℝ N (ζ₀ + v) I / M - I * v⁻¹).im
  have h9 : om N (ζ₀ + v) - I / 2 * conj v⁻¹ = 1 / 2 * ((A : ℂ) + I * (B : ℂ)) := by
    have h10 : I / 2 * conj v⁻¹ = 1 / 2 * (((1 * v⁻¹).im : ℂ) + I * ((I * v⁻¹).im : ℂ)) := by
      apply Complex.ext
      · simp [mul_re, mul_im] <;> ring
      · simp [mul_re, mul_im]
    rw [h10, om]
    simp only [A, B, sub_im, ofReal_sub]
    ring
  rw [h9, norm_mul]
  have h11 : ‖(A : ℂ) + I * (B : ℂ)‖ ≤ |A| + |B| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h12]
  linarith

theorem dcut_scale {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) : dcut ρ s = dcut 1 (s / ρ ^ 2) / ρ ^ 2 := by
  have h1 : cut ρ = fun s => cut 1 (s / ρ ^ 2) := by
    funext s
    rw [cut, cut]
    congr 1
    field_simp
  have h2 : HasDerivAt (fun s : ℝ => s / ρ ^ 2) (1 / ρ ^ 2) s := (hasDerivAt_id s).div_const _
  have h3 : HasDerivAt (cut 1) (dcut 1 (s / ρ ^ 2)) (s / ρ ^ 2) :=
    ((cut_contDiff 1).differentiable (by simp) _).hasDerivAt
  have h4 := h3.comp s h2
  rw [dcut, h1]
  refine h4.deriv.trans ?_
  ring

/-- **The integral of the curvature is `2π`.** -/
theorem integral_Kf_eq : ∫ x, Kf hr x ∂R.area = 2 * Real.pi := by
  obtain ⟨zs, hzs, -⟩ := exists_other o o
  set q := Pf hr zs with hq
  have hqs : zs ∈ q.χ.source := Pf_mem hr zs
  have hζ : q.χ zs ∈ q.χ.target := q.χ.map_source hqs
  have hxz : q.χ.symm (q.χ zs) = zs := q.χ.left_inv hqs
  obtain ⟨a, C, δ, ha, hC, hδ, hN0, hN⟩ := exists_linear hr q hζ (by rwa [hxz])
  rw [hxz] at hN0 hN
  obtain ⟨E, η, hE, hη, hom⟩ := om_near (Nz_smooth hζ zs) ha hC hδ hN0 hN
  obtain ⟨B, hB0, hB⟩ := exists_deriv_bound one_pos
  obtain ⟨σ, hσ, hbσ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (q.χ.open_target.mem_nhds hζ)
  set ζ₀ := q.χ zs
  have hπ := Real.pi_pos
  have main : ∀ ρ : ℝ, 0 < ρ → ρ < min (σ / 5) (η / 5) →
      |∫ x, Kf hr x ∂R.area - 2 * Real.pi| ≤ 256 * Real.pi * B * E * ρ := by
    intro ρ hρ hρ'
    have h1 : 5 * ρ ≤ σ := by have := hρ'.trans_le (min_le_left _ _); linarith
    have h2 : 5 * ρ ≤ η := by have := hρ'.trans_le (min_le_right _ _); linarith
    have hb : Metric.closedBall ζ₀ (5 * ρ) ⊆ q.χ.target := (Metric.closedBall_subset_closedBall h1).trans hbσ
    have hb4 : Metric.closedBall ζ₀ (4 * ρ) ⊆ q.χ.target :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans hb
    have h3 := integral_Kf hr hzs hρ hb
    set N := Nz q zs with hNdef
    -- the main term
    have h4 : ∫ z : ℂ, (dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) = -Real.pi := by
      have h5 := integral_wgt_mul hρ (ζ₀ := ζ₀) (ε := fun _ => 1) (differentiableOn_const 1)
      simpa using h5
    have h5 : ∫ z : ℂ, dcut ρ (‖z - ζ₀‖ ^ 2) = -Real.pi := by
      rw [integral_complex_ofReal] at h4
      exact_mod_cast h4
    have hdc : Continuous fun z : ℂ => dcut ρ (‖z - ζ₀‖ ^ 2) :=
      (deriv_cut_continuous ρ).comp ((continuous_id.sub continuous_const).norm.pow 2)
    have hout : ∀ z ∉ Metric.closedBall ζ₀ (4 * ρ), dcut ρ (‖z - ζ₀‖ ^ 2) = 0 := fun z hz => by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz
      exact deriv_cut_zero (by nlinarith)
    have hgout : ∀ z, dcut ρ (‖z - ζ₀‖ ^ 2) = 0 → gt ρ N ζ₀ z = 0 := fun z hz => by
      rw [gt, hz, ofReal_zero, zero_mul, map_zero, zero_mul, zero_im, mul_zero]
    have i1 : Integrable fun z : ℂ => dcut ρ (‖z - ζ₀‖ ^ 2) :=
      hdc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall _ _) hout)
    -- the pointwise estimate
    have hpt : ∀ z, ‖gt ρ N ζ₀ z - 2 * dcut ρ (‖z - ζ₀‖ ^ 2)‖ ≤ 16 * B * E / ρ := by
      intro z
      by_cases hz : dcut ρ (‖z - ζ₀‖ ^ 2) = 0
      · rw [hgout z hz, hz, mul_zero, sub_zero, norm_zero]; positivity
      have hz4 : ‖z - ζ₀‖ ≤ 4 * ρ := by
        by_contra h6
        exact hz (hout z (by rwa [Metric.mem_closedBall, dist_eq_norm]))
      have hv0 : z - ζ₀ ≠ 0 := fun h6 => hz (by
        rw [h6, norm_zero]
        exact deriv_cut_one hρ (by have := sq_pos_of_pos hρ; nlinarith))
      obtain ⟨-, h6⟩ := hom (z - ζ₀) hv0 (by linarith)
      rw [add_sub_cancel] at h6
      set v := z - ζ₀
      set d := dcut ρ (‖v‖ ^ 2)
      have h7 : gt ρ N ζ₀ z - 2 * d = 4 * (conj ((d : ℂ) * v) * (om N z - I / 2 * conj v⁻¹)).im := by
        have h8 : (conj ((d : ℂ) * v) * (I / 2 * conj v⁻¹)).im = d / 2 := by
          have h9 : conj ((d : ℂ) * v) * (I / 2 * conj v⁻¹) = ((d / 2 : ℝ) : ℂ) * I := by
            have h10 : conj v * conj v⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hv0, map_one]
            rw [map_mul, conj_ofReal]
            push_cast
            linear_combination (d : ℂ) * I / 2 * h10
          rw [h9]; simp
        rw [mul_sub, sub_im, h8, gt]
        ring
      have h8 : |d| ≤ B / ρ ^ 2 := by
        change |dcut ρ _| ≤ _
        rw [dcut_scale hρ, abs_div, abs_of_pos (by positivity : 0 < ρ ^ 2)]
        gcongr
        exact hB _
      rw [h7, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have h9 := abs_im_le_norm (conj ((d : ℂ) * v) * (om N z - I / 2 * conj v⁻¹))
      rw [norm_mul, RCLike.norm_conj, norm_mul, norm_real, Real.norm_eq_abs] at h9
      calc 4 * |(conj ((d : ℂ) * v) * (om N z - I / 2 * conj v⁻¹)).im|
          ≤ 4 * (|d| * ‖v‖ * ‖om N z - I / 2 * conj v⁻¹‖) := by gcongr
        _ ≤ 4 * (B / ρ ^ 2 * (4 * ρ) * E) := by gcongr
        _ = _ := by field_simp; ring
    -- integrability
    have i2 : Integrable (gt ρ N ζ₀) := by
      have hs : ContDiffOn ℝ ∞ (gt ρ N ζ₀) (Metric.ball ζ₀ (5 * ρ)) := by
        intro z hz
        refine ContDiffAt.contDiffWithinAt ?_
        rw [Metric.mem_ball, dist_eq_norm] at hz
        by_cases hz3 : ‖z - ζ₀‖ < 3 * ρ
        · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
          have h6 : ∀ᶠ w in 𝓝 z, ‖w - ζ₀‖ < 3 * ρ :=
            (continuous_id.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const hz3
          filter_upwards [h6] with w hw
          exact hgout w (deriv_cut_one hρ (by nlinarith [norm_nonneg (w - ζ₀)]))
        · have hv0 : z - ζ₀ ≠ 0 := fun h6 => hz3 (by rw [h6, norm_zero]; positivity)
          obtain ⟨h6, -⟩ := hom (z - ζ₀) hv0 (by linarith)
          rw [add_sub_cancel] at h6
          have hzt : z ∈ q.χ.target := hb (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.le)
          have h7 : ContDiff ℝ ∞ fun z : ℂ => dcut ρ (‖z - ζ₀‖ ^ 2) :=
            (contDiff_infty_iff_deriv.1 (cut_contDiff ρ)).2.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)
          have h8 : ContDiff ℝ ∞ fun z : ℂ => conj ((dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * (z - ζ₀)) :=
            conjCLE.contDiff.comp ((ofRealCLM.contDiff.comp h7).mul (contDiff_id.sub contDiff_const))
          exact contDiffAt_const.mul (imCLM.contDiff.contDiffAt.comp z
            (h8.contDiffAt.mul (om_smooth (Nz_smooth hzt zs) h6)))
      obtain ⟨p1, p2, -, -⟩ := zero_ext Metric.isOpen_ball (isCompact_closedBall ζ₀ (4 * ρ))
        (Metric.closedBall_subset_ball (by linarith)) hs fun z _ hz => hgout z (hout z hz)
      have h6 : (Metric.ball ζ₀ (5 * ρ)).indicator (gt ρ N ζ₀) = gt ρ N ζ₀ :=
        indicator_eq_self.2 fun z hz => by
          by_contra h7
          exact hz (hgout z (hout z fun h8 => h7 (Metric.closedBall_subset_ball (by linarith) h8)))
      rw [h6] at p1 p2
      exact p1.continuous.integrable_of_hasCompactSupport p2
    have h6 : ∫ z, (gt ρ N ζ₀ z - 2 * dcut ρ (‖z - ζ₀‖ ^ 2)) = (∫ z, gt ρ N ζ₀ z) + 2 * Real.pi := by
      rw [integral_sub i2 (i1.const_mul 2), integral_const_mul, h5]
      ring
    have h7 : ∫ z in Metric.closedBall ζ₀ (4 * ρ), (gt ρ N ζ₀ z - 2 * dcut ρ (‖z - ζ₀‖ ^ 2)) =
        ∫ z, (gt ρ N ζ₀ z - 2 * dcut ρ (‖z - ζ₀‖ ^ 2)) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [hgout z (hout z hz), hout z hz, mul_zero, sub_zero]
    have h8 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Metric.closedBall ζ₀ (4 * ρ))
      (isCompact_closedBall _ _).measure_lt_top fun z _ => hpt z
    rw [h7, h6, Real.norm_eq_abs, Measure.real, Complex.volume_closedBall] at h8
    have h9 : ((ENNReal.ofReal (4 * ρ) ^ 2 * NNReal.pi : ENNReal)).toReal = 16 * ρ ^ 2 * Real.pi := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
      simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
      ring
    rw [h9] at h8
    rw [h3]
    have h10 : |-(∫ z, gt ρ N ζ₀ z) - 2 * Real.pi| = |(∫ z, gt ρ N ζ₀ z) + 2 * Real.pi| := by
      rw [← abs_neg]; congr 1; ring
    rw [h10]
    refine h8.trans (le_of_eq ?_)
    field_simp
    ring
  -- the limit
  have h1 : |∫ x, Kf hr x ∂R.area - 2 * Real.pi| ≤ 0 := by
    have h2 : Filter.Tendsto (fun ρ : ℝ => 256 * Real.pi * B * E * ρ) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Continuous fun ρ : ℝ => 256 * Real.pi * B * E * ρ := by fun_prop
      have h4 := h3.tendsto 0
      rw [mul_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h2 ?_
    have h5 : 0 < min (σ / 5) (η / 5) := by positivity
    filter_upwards [Ioo_mem_nhdsGT h5] with ρ hρ using main ρ hρ.1 hρ.2
  linarith [abs_nonpos_iff.1 h1]

end Integral

end PointDegree

/-- **The degree is `-1`**: the curvature is minus the normalized area form, up to an exact form. -/
theorem exists_pointCurv (R : RefSurface) (o : R.X) (r : R.X → ℝ) (hr : IsPoleWeight o r) :
    ∃ (q : ℕ) (f h : Fin q → R.X → ℝ), (∀ i, SmoothFun (f i)) ∧ (∀ i, SmoothFun (h i)) ∧
      ∀ (p : PointFamily R o r) (ζ : ℂ), ζ ∈ p.χ.target → ContDiffAt ℝ ∞ (fun z => p.conn z 1) ζ ∧
        ContDiffAt ℝ ∞ (fun z => p.conn z I) ζ ∧ ∀ ξ ξ' : ℂ, p.curv ζ ξ ξ' =
          ((-(R.h.dens p.χ ζ * (conj ξ * ξ').im / (2 * Real.pi)) + ∑ i,
            (fderiv ℝ (fun z => f i (p.χ.symm z)) ζ ξ * fderiv ℝ (fun z => h i (p.χ.symm z)) ζ ξ' -
              fderiv ℝ (fun z => f i (p.χ.symm z)) ζ ξ' * fderiv ℝ (fun z => h i (p.χ.symm z)) ζ ξ) : ℝ) :
            ℂ) := by
  have hfin := PinBundleAux.area_finite R
  have hπ := Real.pi_pos
  have hK := PointDegree.Kf_smooth hr
  let F : R.X → ℝ := fun x => 1 / (2 * Real.pi) * (1 - PointDegree.Kf hr x)
  have hF : SmoothFun F := fun χ hχ => contDiffOn_const.mul (contDiffOn_const.sub (hK χ hχ))
  have h0 : ∫ x, F x ∂R.area = 0 := by
    have i2 : Integrable (PointDegree.Kf hr) R.area :=
      hK.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change ∫ x, 1 / (2 * Real.pi) * (1 - PointDegree.Kf hr x) ∂R.area = 0
    rw [integral_const_mul, integral_sub (integrable_const _) i2, PointDegree.integral_Kf_eq hr, integral_const,
      R.area_eq, smul_eq_mul, mul_one, sub_self, mul_zero]
  obtain ⟨q, c, c', f, h, hf, hh, hsum⟩ := TwoForm.exists_sum R.h (TwoForm.mem_exSpan R.h R.isArea hF h0)
  refine ⟨q, f, h, fun i => (hf i).1, fun i => (hh i).1, fun p ζ hζ =>
    ⟨PointDegree.conn_smooth hr hζ 1, PointDegree.conn_smooth hr hζ I, fun ξ ξ' => ?_⟩⟩
  rw [PointDegree.curv_eq hr hζ]
  congr 1
  have hx := p.χ.map_target hζ
  have hd := (R.h.pos p.χ p.hol ζ hζ).ne'
  have h1 := PointDegree.Kf_eq hr p hx
  rw [p.χ.right_inv hζ] at h1
  have h2 : ∀ i, fderiv ℝ (fun z => f i (p.χ.symm z)) ζ ξ * fderiv ℝ (fun z => h i (p.χ.symm z)) ζ ξ' -
      fderiv ℝ (fun z => f i (p.χ.symm z)) ζ ξ' * fderiv ℝ (fun z => h i (p.χ.symm z)) ζ ξ =
      R.h.dens p.χ ζ * (conj ξ * ξ').im * wedge R.h (c i) (c' i) (p.χ.symm ζ) := by
    intro i
    have e1 : ∀ η, fderiv ℝ (fun z => f i (p.χ.symm z)) ζ η = 2 * (conj ((c i).1 p.χ ζ) * η).re := fun η => by
      rw [(hf i).2 p.χ p.hol ζ hζ]
      exact (Reciprocity.formAt_dForm (hf i).1 p.hol hζ η).symm
    have e2 : ∀ η, fderiv ℝ (fun z => h i (p.χ.symm z)) ζ η = 2 * (conj ((c' i).1 p.χ ζ) * η).re := fun η => by
      rw [(hh i).2 p.χ p.hol ζ hζ]
      exact (Reciprocity.formAt_dForm (hh i).1 p.hol hζ η).symm
    rw [e1, e1, e2, e2, HigherGenus.wedge_chart R.h p.hol hx, p.χ.right_inv hζ]
    field_simp
    simp only [mul_re, mul_im, conj_re, conj_im]
    ring
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum, ← hsum, h1]
  change _ = _ + R.h.dens p.χ ζ * (conj ξ * ξ').im * (1 / (2 * Real.pi) * (1 - PointDegree.Kf hr (p.χ.symm ζ)))
  field_simp
  ring

end LaughlinBerry
