-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Solve
public import LaughlinSurface.ChartGeom
public import LaughlinSurface.Compare
public import LaughlinSurface.System

@[expose] public section

/-!
# Local test vectors for values, derivatives and zeros

The value of a section of the lowest level at a point `y`, its first derivative, and the value of its
quotient by a product of zeros are integrals of the section against vectors that live in a fixed physical
ball around `y`. The rows of the interaction and of the pins are the projections of these test vectors to
the lowest level. A change of the flux by `c = dψ` near `y` multiplies the test vectors by `exp (2πi ψ)`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

variable {R : RefSurface} {A : ℝ}

/-! ### Kernels in the plane -/

namespace TestVec

/-- A continuous radial weight with support in the disc of radius `ρ`. -/
def wgt (ρ : ℝ) (z : ℂ) : ℝ := max 0 (ρ ^ 2 - ‖z‖ ^ 2)

lemma wgt_cont (ρ : ℝ) : Continuous (wgt ρ) := by unfold wgt; fun_prop

lemma wgt_nonneg (ρ : ℝ) (z : ℂ) : 0 ≤ wgt ρ z := le_max_left _ _

lemma wgt_zero {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : ρ ≤ ‖z‖) : wgt ρ z = 0 := by
  refine max_eq_left ?_
  have := pow_le_pow_left₀ hρ.le hz 2
  linarith

lemma wgt_radial (ρ : ℝ) (z z' : ℂ) (h : ‖z‖ = ‖z'‖) : wgt ρ z = wgt ρ z' := by
  rw [wgt, wgt, h]

lemma wgt_pos {ρ : ℝ} {z : ℂ} (hz : ‖z‖ < ρ) : 0 < wgt ρ z := by
  refine lt_max_of_lt_right ?_
  have := pow_lt_pow_left₀ hz (norm_nonneg z) two_ne_zero
  linarith

lemma compactSupport_of_zero {E : Type} [Zero E] {f : ℂ → E} {ρ : ℝ} (h : ∀ z : ℂ, ρ ≤ ‖z‖ → f z = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) ρ) fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  exact hz (h z (not_le.1 hlt).le)

/-- A weight with support in a disc times a function that is continuous on a larger disc. -/
lemma continuous_wgt_mul {ρ r : ℝ} (hρ : 0 < ρ) (hr : ρ < r) {a : ℂ} {H : ℂ → ℂ}
    (hH : ContinuousOn H (Metric.ball a r)) : Continuous fun z => (wgt ρ (z - a) : ℂ) * H z := by
  rw [continuous_iff_continuousAt]
  intro z
  have h1 : Continuous fun z => (wgt ρ (z - a) : ℂ) :=
    continuous_ofReal.comp ((wgt_cont ρ).comp (by fun_prop))
  rcases lt_or_ge ‖z - a‖ r with hz | hz
  · exact h1.continuousAt.mul
      (hH.continuousAt (Metric.isOpen_ball.mem_nhds (mem_ball_iff_norm.2 hz)))
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    have h2 : Continuous fun z : ℂ => ‖z - a‖ := by fun_prop
    filter_upwards [(isOpen_lt continuous_const h2).mem_nhds (show ρ < ‖z - a‖ from hr.trans_le hz)]
      with w hw
    have hw' : ρ < ‖w - a‖ := hw
    simp [wgt_zero hρ hw'.le]

lemma integrable_wgt_mul {ρ r : ℝ} (hρ : 0 < ρ) (hr : ρ < r) {a : ℂ} {H : ℂ → ℂ}
    (hH : ContinuousOn H (Metric.ball a r)) : Integrable fun z => (wgt ρ (z - a) : ℂ) * H z := by
  refine (continuous_wgt_mul hρ hr hH).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a ρ) fun z hz => ?_
  rw [mem_closedBall_iff_norm]
  by_contra hlt
  exact hz (by simp [wgt_zero hρ (not_le.1 hlt).le])

/-- The weight has a positive integral, also with the factor `|z|²`. -/
lemma integral_wgt_pos {ρ : ℝ} (hρ : 0 < ρ) {q : ℂ → ℝ} (hq : Continuous q) (hq0 : ∀ z, 0 ≤ q z)
    (hq1 : ∀ z, z ≠ 0 → 0 < q z) : 0 < ∫ z, wgt ρ z * q z := by
  have hc : Continuous fun z => wgt ρ z * q z := (wgt_cont ρ).mul hq
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := ((ρ / 2 : ℝ) : ℂ)) ?_ ?_ ?_
  · exact compactSupport_of_zero (ρ := ρ) fun z hz => by rw [wgt_zero hρ hz, zero_mul]
  · exact fun z => mul_nonneg (wgt_nonneg ρ z) (hq0 z)
  · refine (mul_pos (wgt_pos ?_) (hq1 _ ?_)).ne'
    · rw [norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    · exact ofReal_ne_zero.2 (by positivity)

lemma integral_wgt_value {ρ r : ℝ} (hρ : 0 < ρ) (hr : ρ < r) {a : ℂ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball a r)) :
    ∫ z, (wgt ρ (z - a) : ℂ) * F z = (∫ z, wgt ρ z : ℝ) * F a := by
  rw [Planar.integral_radial_mul (wgt_cont ρ) (wgt_radial ρ) hr (fun z hz => wgt_zero hρ hz) hF]
  congr 1
  exact integral_ofReal

lemma integral_wgt_deriv {ρ r : ℝ} (hρ : 0 < ρ) (hr : ρ < r) {a : ℂ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball a r)) :
    ∫ z, (wgt ρ (z - a) : ℂ) * (conj (z - a) * F z) =
      (∫ z, wgt ρ z * ‖z‖ ^ 2 : ℝ) * deriv F a := by
  have ha : a ∈ Metric.ball a r := Metric.mem_ball_self (hρ.trans hr)
  set G : ℂ → ℂ := dslope F a with hG
  have hGd : DifferentiableOn ℂ G (Metric.ball a r) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds ha)).2 hF
  have hsub : DifferentiableOn ℂ (fun z => z - a) (Metric.ball a r) := by fun_prop
  -- the weight times the coordinate has the integral zero
  have h0 : ∫ z, (wgt ρ (z - a) : ℂ) * (conj (z - a) * F a) = 0 := by
    have h1 := integral_wgt_value hρ hr hsub
    rw [sub_self, mul_zero] at h1
    have h2 := congrArg conj h1
    rw [← integral_conj, map_zero] at h2
    have h3 : (fun z => (wgt ρ (z - a) : ℂ) * (conj (z - a) * F a)) =
        fun z => conj ((wgt ρ (z - a) : ℂ) * (z - a)) * F a := by
      funext z
      rw [map_mul, conj_ofReal, mul_assoc]
    rw [h3, integral_mul_const, h2, zero_mul]
  -- the weight `wgt · |z|²`
  have h4 : ∫ z, (((wgt ρ (z - a)) * ‖z - a‖ ^ 2 : ℝ) : ℂ) * G z =
      (∫ z, ((wgt ρ z * ‖z‖ ^ 2 : ℝ) : ℂ)) * G a :=
    Planar.integral_radial_mul (W := fun z => wgt ρ z * ‖z‖ ^ 2)
      ((wgt_cont ρ).mul (by fun_prop)) (fun z z' h => by rw [wgt_radial ρ z z' h, h]) hr
      (fun z hz => by rw [wgt_zero hρ hz, zero_mul]) hGd
  have h5 : (fun z => (wgt ρ (z - a) : ℂ) * (conj (z - a) * F z)) = fun z =>
      (wgt ρ (z - a) : ℂ) * (conj (z - a) * F a) +
        (((wgt ρ (z - a)) * ‖z - a‖ ^ 2 : ℝ) : ℂ) * G z := by
    funext z
    have h6 : F z = F a + (z - a) * G z := by
      have := sub_smul_dslope F a z
      rw [smul_eq_mul] at this
      rw [hG, this]; ring
    have h7 : ((‖z - a‖ ^ 2 : ℝ) : ℂ) = conj (z - a) * (z - a) := by
      rw [conj_mul']; push_cast; rfl
    rw [h6, ofReal_mul, h7]
    ring
  have hi1 : Integrable fun z => (wgt ρ (z - a) : ℂ) * (conj (z - a) * F a) :=
    integrable_wgt_mul hρ hr
      (Continuous.continuousOn (by fun_prop))
  have hi2 : Integrable fun z => (((wgt ρ (z - a)) * ‖z - a‖ ^ 2 : ℝ) : ℂ) * G z := by
    have h8 := integrable_wgt_mul hρ hr (a := a) (H := fun z => ((‖z - a‖ ^ 2 : ℝ) : ℂ) * G z)
      (ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) hGd.continuousOn)
    refine h8.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [ofReal_mul, mul_assoc]
  rw [h5, integral_add hi1 hi2, h0, zero_add, h4, hG, dslope_same]
  congr 1
  exact integral_ofReal

/-- **Kernels for the value and the derivative** of a holomorphic function at the centre of a disc. -/
theorem exists_kernel {ρ : ℝ} (hρ : 0 < ρ) : ∃ (k : Fin 2 → ℂ → ℂ) (K : ℝ), 0 < K ∧
    (∀ i, Continuous (k i)) ∧ (∀ i z, ‖k i z‖ ≤ K) ∧ (∀ i z, ρ ≤ ‖z‖ → k i z = 0) ∧
    ∀ (r : ℝ) (a : ℂ) (F : ℂ → ℂ), ρ < r → DifferentiableOn ℂ F (Metric.ball a r) →
      ∫ z, k 0 (z - a) * F z = F a ∧ ∫ z, k 1 (z - a) * F z = deriv F a := by
  set I₀ : ℝ := ∫ z, wgt ρ z with hI₀
  set I₁ : ℝ := ∫ z : ℂ, wgt ρ z * ‖z‖ ^ 2 with hI₁
  have h0 : 0 < I₀ := by
    have := integral_wgt_pos hρ (q := fun _ => 1) continuous_const (fun _ => zero_le_one)
      fun _ _ => zero_lt_one
    simpa using this
  have h1 : 0 < I₁ := integral_wgt_pos hρ (q := fun z => ‖z‖ ^ 2) (by fun_prop)
    (fun z => by positivity) fun z hz => by positivity
  have h0' : (I₀ : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
  have h1' : (I₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 h1.ne'
  have hw : Continuous fun z => (wgt ρ z : ℂ) := continuous_ofReal.comp (wgt_cont ρ)
  let k : Fin 2 → ℂ → ℂ := ![fun z => (I₀ : ℂ)⁻¹ * wgt ρ z, fun z => (I₁ : ℂ)⁻¹ * (wgt ρ z * conj z)]
  have hk0 (z : ℂ) : k 0 z = (I₀ : ℂ)⁻¹ * wgt ρ z := rfl
  have hk1 (z : ℂ) : k 1 z = (I₁ : ℂ)⁻¹ * (wgt ρ z * conj z) := rfl
  have hc : ∀ i, Continuous (k i) := by
    intro i
    fin_cases i
    · exact continuous_const.mul hw
    · exact continuous_const.mul (hw.mul continuous_conj)
  have hz : ∀ i z, ρ ≤ ‖z‖ → k i z = 0 := by
    intro i z hz
    fin_cases i
    · change k 0 z = 0
      rw [hk0, wgt_zero hρ hz]; simp
    · change k 1 z = 0
      rw [hk1, wgt_zero hρ hz]; simp
  have hb : ∀ i, ∃ K, ∀ z, ‖k i z‖ ≤ K := fun i =>
    (hc i).bounded_above_of_compact_support (compactSupport_of_zero (hz i))
  choose K hK using hb
  refine ⟨k, max 1 (max (K 0) (K 1)), by positivity, hc, fun i z => (hK i z).trans ?_, hz, ?_⟩
  · fin_cases i
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  · intro r a F hr hF
    constructor
    · simp only [hk0, mul_assoc]
      rw [integral_const_mul, integral_wgt_value hρ hr hF, inv_mul_cancel_left₀ h0']
    · simp only [hk1, mul_assoc]
      rw [integral_const_mul, integral_wgt_deriv hρ hr hF, inv_mul_cancel_left₀ h1']

end TestVec

namespace TestVec

/-! ### The phase of a local primitive -/

lemma exp_rule {u : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z) :
    DifferentiableAt ℝ (fun w => exp (u w)) z ∧
      dbarC (fun w => exp (u w)) z = exp (u z) * dbarC u z ∧
      dC (fun w => exp (u w)) z = exp (u z) * dC u z := by
  have h := hu.hasFDerivAt.cexp
  refine ⟨h.differentiableAt, ?_, ?_⟩
  · simp only [dbarC, h.fderiv, _root_.smul_apply, smul_eq_mul]; ring
  · simp only [dC, h.fderiv, _root_.smul_apply, smul_eq_mul]; ring

lemma const_mul_rule {u : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z) (c : ℂ) :
    DifferentiableAt ℝ (fun w => c * u w) z ∧ dbarC (fun w => c * u w) z = c * dbarC u z ∧
      dC (fun w => c * u w) z = c * dC u z := by
  have h := hu.hasFDerivAt.const_mul c
  refine ⟨h.differentiableAt, ?_, ?_⟩
  · simp only [dbarC, h.fderiv, _root_.smul_apply, smul_eq_mul]; ring
  · simp only [dC, h.fderiv, _root_.smul_apply, smul_eq_mul]; ring

section gauge

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The primitive `ψ` in another chart. -/
lemma prim_chart (a : closedForms X) {ψ : X → ℝ} {χ χ' : OpenPartialHomeomorph X ℂ} {O : Set ℂ}
    (hχ : HolChart χ) (hχ' : HolChart χ') (hO : IsOpen O)
    (hψ : ContDiffOn ℝ ∞ (fun z => ψ (χ.symm z)) O)
    (ha : ∀ z ∈ O, a.1 χ z = dbarC (fun ζ => (ψ (χ.symm ζ) : ℂ)) z) {x : X} (hx : x ∈ χ.source)
    (hxO : χ x ∈ O) (hx' : x ∈ χ'.source) :
    DifferentiableAt ℝ (fun w => (ψ (χ'.symm w) : ℂ)) (χ' x) ∧
      dbarC (fun w => (ψ (χ'.symm w) : ℂ)) (χ' x) = a.1 χ' (χ' x) := by
  have hφ := (trans_analyticAt hχ' hχ hx' hx).differentiableAt
  have hG : DifferentiableAt ℝ (fun w => (ψ (χ.symm w) : ℂ)) (χ (χ'.symm (χ' x))) := by
    rw [χ'.left_inv hx']
    exact ofRealCLM.differentiableAt.comp (χ x)
      ((hψ.contDiffAt (hO.mem_nhds hxO)).differentiableAt (by simp))
  have hev : (fun w => (ψ (χ'.symm w) : ℂ)) =ᶠ[𝓝 (χ' x)]
      fun w => (fun ζ => (ψ (χ.symm ζ) : ℂ)) (χ (χ'.symm w)) := by
    filter_upwards [ev_trans (c' := χ) hx' hx] with w hw
    simp only [hw.2]
  constructor
  · refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact DifferentiableAt.comp (g := fun ζ => (ψ (χ.symm ζ) : ℂ)) (f := fun w => χ (χ'.symm w))
      (χ' x) hG (hφ.restrictScalars ℝ)
  · rw [dbarC_congr hev, dbarC_comp_hol (F := fun ζ => (ψ (χ.symm ζ) : ℂ)) hG hφ, χ'.left_inv hx',
      ← ha _ hxO, a.2.2.1 χ' χ hχ' hχ x ⟨hx', hx⟩, mul_comm]

variable [MeasurableSpace X]

/-- A section of the lowest level at the flux `a = dψ`, multiplied by `exp (-2πi ψ)`, is holomorphic. -/
lemma gauge_hol (M : LineData X) (a : closedForms X) {ψ : X → ℝ} {χ : OpenPartialHomeomorph X ℂ}
    {O : Set ℂ} (hχ : HolChart χ) (hO : IsOpen O) (hψ : ContDiffOn ℝ ∞ (fun z => ψ (χ.symm z)) O)
    (ha : ∀ z ∈ O, a.1 χ z = dbarC (fun ζ => (ψ (χ.symm ζ) : ℂ)) z) {x : X} (hx : x ∈ χ.source)
    (hxO : χ x ∈ O) {i : M.E.ι} (hi : x ∈ (M.E.chart i).source) {s : M.E.ι → X → ℂ}
    (hs : M.IsTwisted a s) :
    HasDerivAt (fun w => exp (-(2 * Real.pi * I) * ψ ((M.E.chart i).symm w)) *
        s i ((M.E.chart i).symm w))
      (exp (-(2 * Real.pi * I) * ψ x) * (dC (fun w => s i ((M.E.chart i).symm w)) (M.E.chart i x) -
        2 * Real.pi * I * dC (fun w => (ψ ((M.E.chart i).symm w) : ℂ)) (M.E.chart i x) * s i x))
      (M.E.chart i x) := by
  obtain ⟨h1, h2⟩ := prim_chart a hχ (M.E.chart_hol i) hO hψ ha hx hxO hi
  obtain ⟨h3, h4, h4'⟩ := const_mul_rule h1 (-(2 * Real.pi * I))
  obtain ⟨h5, h6, h6'⟩ := exp_rule h3
  have h7 := hs.1.differentiableAt i hi
  have h8 := hs.2 i x hi
  rw [HolLine.dbar_of_mem _ hi] at h8
  have h9 := h5.mul h7
  have hl := (M.E.chart i).left_inv hi
  have h10 : DifferentiableAt ℂ (fun w => exp (-(2 * Real.pi * I) * ψ ((M.E.chart i).symm w)) *
      s i ((M.E.chart i).symm w)) (M.E.chart i x) := by
    refine hol_of_dbarC h9 ?_
    rw [dbarC_mul (F := fun w => exp (-(2 * Real.pi * I) * ψ ((M.E.chart i).symm w)))
      (G := fun w => s i ((M.E.chart i).symm w)) h5 h7, h6, h4, h2, h8, hl]
    ring
  convert h10.hasDerivAt using 1
  rw [← dC_of_hol h10, dC_mul (F := fun w => exp (-(2 * Real.pi * I) * ψ ((M.E.chart i).symm w)))
    (G := fun w => s i ((M.E.chart i).symm w)) h5 h7, h6', h4', hl]
  ring

end gauge

section frame

open HolLine

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X} {w : E.HermWeight}
  {h : SurfMetric X} {L m R δ : ℝ} {o : X}

/-- The change from the physical coordinate to a chart of the line. -/
lemma chart_pt_deriv (P : PhysFrame w h L m R δ o) (hL : 0 < L) {ζ : ℂ} (hζ : ‖ζ‖ < R) {i : E.ι}
    (hi : P.pt ζ ∈ (E.chart i).source) :
    DifferentiableAt ℂ (fun z => E.chart i (P.pt z)) ζ ∧
      ‖deriv (fun z => E.chart i (P.pt z)) ζ‖ =
        P.r ζ * √(2 / (L ^ 2 * h.dens (E.chart i) (E.chart i (P.pt ζ)))) := by
  have hx := P.pt_mem hζ
  have hc := P.c_pt hζ
  have h1 := (trans_analyticAt P.c_hol (E.chart_hol i) hx hi).differentiableAt
  rw [hc] at h1
  have h2 : HasDerivAt (fun z : ℂ => P.c o + z / P.lam) (1 / P.lam) ζ :=
    ((hasDerivAt_id ζ).div_const _).const_add _
  have h3 : HasDerivAt (fun z => E.chart i (P.pt z))
      (deriv (fun z => E.chart i (P.c.symm z)) (P.c o + ζ / P.lam) * (1 / P.lam)) ζ :=
    HasDerivAt.comp ζ (h₂ := fun z => E.chart i (P.c.symm z)) h1.hasDerivAt h2
  refine ⟨h3.differentiableAt, ?_⟩
  rw [h3.deriv]
  have h4 := h.change P.c (E.chart i) P.c_hol (E.chart_hol i) _ ⟨hx, hi⟩
  rw [hc] at h4
  have hdi : 0 < h.dens (E.chart i) (E.chart i (P.pt ζ)) :=
    h.pos _ (E.chart_hol i) _ ((E.chart i).map_source hi)
  have hd0 := P.dens_pos
  have hlam := P.lam_pos
  have hr := P.r_sq hζ
  have hls := P.lam_sq
  refine (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (P.r_nonneg _) (Real.sqrt_nonneg _))
    two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), hr, norm_mul, mul_pow, norm_div, norm_one, norm_real,
    Real.norm_of_nonneg hlam.le, div_pow, one_pow, hls, h4]
  field_simp

end frame

end TestVec

namespace TestVec

/-! ### Physical balls in fixed charts -/

/-- A smooth function on a convex coordinate region changes at most by its gradient times the distance. -/
lemma smooth_sub_sq_le {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {f : X → ℝ} (hf : SmoothFun f)
    {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c) {S : Set ℂ} (hS : Convex ℝ S) (hSc : S ⊆ c.target)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ z ∈ S, ‖dbarC (fun ζ => (f (c.symm ζ) : ℂ)) z‖ ^ 2 ≤ K) {z z' : ℂ}
    (hz : z ∈ S) (hz' : z' ∈ S) : (f (c.symm z) - f (c.symm z')) ^ 2 ≤ 4 * K * ‖z - z'‖ ^ 2 := by
  have hd (q : ℂ) (hq : q ∈ S) : DifferentiableAt ℝ (fun ζ => f (c.symm ζ)) q :=
    (hf.contDiffAt hc (hSc hq)).differentiableAt (by simp)
  have h1 (q : ℂ) (hq : q ∈ S) : ‖fderiv ℝ (fun ζ => f (c.symm ζ)) q‖ ≤ √(4 * K) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine (fderiv_sq_le (hd q hq) v).trans ?_
    gcongr
    exact hb q hq
  have h2 := hS.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hd h1 hz' hz
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rwa [mul_pow, Real.sq_sqrt (by positivity), Real.norm_eq_abs, sq_abs] at h3

/-- **Physical balls are small in fixed charts.** For the reference metric there are finitely many
coordinate discs, such that at large `L` every point lies in the unit disc of one of them, together with its
physical ball of radius `ρ`, whose size in the chart is at most `C / L`. -/
theorem exists_fixedCharts (R : RefSurface) (A ρ : ℝ) : ∃ (K : Type) (_ : Fintype K)
    (ch : K → OpenPartialHomeomorph R.X ℂ) (C L₀ : ℝ), (∀ k, HolChart (ch k)) ∧
    (∀ k, Metric.closedBall 0 3 ⊆ (ch k).target) ∧ 0 < C ∧ 1 ≤ L₀ ∧
    ∀ M : MagLine R A, L₀ ≤ M.L → ∀ y : R.X, ∃ k, y ∈ (ch k).source ∧ ch k y ∈ Metric.ball 0 1 ∧
      ∀ x, M.dist.r y x ≤ ρ → x ∈ (ch k).source ∧ ‖ch k x - ch k y‖ ≤ C / M.L ∧
        ‖ch k x - ch k y‖ < 1 := by
  obtain ⟨A₀, ⟨g⟩⟩ := exists_boundedGeom R.h R.isArea
  have hA₀ : 0 < A₀ := one_pos.trans_le g.A_one
  set B : ℝ := |A| + 1 with hB
  have hB0 : 0 < B := by positivity
  -- the constant in the bound of the square of the coordinate distance
  set Q : ℝ := A₀ * (A₀ * (4 * (A₀ * (B * B)) * (B * (ρ ^ 2 + 1)))) with hQ
  have hQ0 : 0 < Q := by positivity
  refine ⟨g.K, g.fK, g.ch, √Q, max 1 (max (√(B * (ρ ^ 2 + 1))) (√(2 * Q + A₀ * Q))), g.ch_hol, g.disc,
    Real.sqrt_pos.2 hQ0, le_max_left _ _, fun M hM y => ?_⟩
  have hL1 : 1 ≤ M.L := (le_max_left _ _).trans hM
  have hL0 := M.L_pos
  have hL2 : B * (ρ ^ 2 + 1) ≤ M.L ^ 2 := by
    have h1 := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
    exact (Real.sqrt_le_left hL0.le).1 h1
  have hL3 : 2 * Q + A₀ * Q ≤ M.L ^ 2 := by
    have h1 := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
    exact (Real.sqrt_le_left hL0.le).1 h1
  have hA1 := M.geom.A_one
  have hA0 : 0 < A := one_pos.trans_le hA1
  have hAB : A ≤ B := by rw [hB]; linarith [le_abs_self A]
  obtain ⟨k, hky, hkb⟩ := g.cover y
  refine ⟨k, hky, hkb, fun x hx => ?_⟩
  -- the point in a disc of the geometry of the physical metric
  have hD : M.geom.D y x ≤ ρ ^ 2 / M.L ^ 2 := M.geom.D_le_of_dist_le hL0 hx
  obtain ⟨p, hpy, hpb⟩ := M.geom.cover y
  have hD1 : M.geom.D y x ≤ 1 / A := by
    refine hD.trans ?_
    rw [div_le_div_iff₀ (by positivity) hA0]
    calc ρ ^ 2 * A ≤ B * (ρ ^ 2 + 1) := by nlinarith [sq_nonneg ρ]
      _ ≤ 1 * M.L ^ 2 := by linarith
  obtain ⟨hpx, hpx2, hpd⟩ := M.geom.near p y hpy (Metric.ball_subset_closedBall hpb) x hD1
  set c := M.geom.ch p with hc
  have h23 : Metric.closedBall (0 : ℂ) 2 ⊆ Metric.closedBall (0 : ℂ) 3 :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hsub : Metric.closedBall (0 : ℂ) 2 ⊆ c.target := h23.trans (M.geom.disc p)
  have hpy2 : c y ∈ Metric.closedBall (0 : ℂ) 2 :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))) hpb
  have hpd' : ‖c y - c x‖ ^ 2 ≤ B * (ρ ^ 2 + 1) / M.L ^ 2 := by
    refine hpd.trans ?_
    calc A * ∑ j, (M.geom.F j y - M.geom.F j x) ^ 2 ≤ A * (ρ ^ 2 / M.L ^ 2) :=
          mul_le_mul_of_nonneg_left hD hA0.le
      _ ≤ B * ((ρ ^ 2 + 1) / M.L ^ 2) := by gcongr; linarith
      _ = _ := by ring
  -- the functions of the reference geometry change little
  have hF (j : g.J) : (g.F j y - g.F j x) ^ 2 ≤ 4 * (A₀ * (B * B)) * ‖c y - c x‖ ^ 2 := by
    have h1 := smooth_sub_sq_le (g.smooth j) (M.geom.ch_hol p) (convex_closedBall (0 : ℂ) 2) hsub
      (K := A₀ * (B * B)) (by positivity) (fun z hz => ?_) hpy2 hpx2
    · rwa [c.left_inv hpy, c.left_inv hpx] at h1
    · have h2 := g.grad c (M.geom.ch_hol p) z (hsub hz)
      have h3 := (M.cmp c (M.geom.ch_hol p) z (hsub hz)).1
      have h4 := M.geom.dens_upper p z (h23 hz)
      have h5 := Finset.single_le_sum
        (f := fun j => ‖dbarC (fun ζ => (g.F j (c.symm ζ) : ℂ)) z‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j)
      refine h5.trans (h2.trans ?_)
      gcongr
      refine h3.trans ?_
      have h6 : 0 < M.h.dens c z := M.h.pos _ (M.geom.ch_hol p) _ (hsub hz)
      have h7 : M.h.dens c z ≤ B := h4.trans hAB
      gcongr
  have hD₀ : ∑ j, (g.F j y - g.F j x) ^ 2 ≤ Q / A₀ / M.L ^ 2 := by
    calc ∑ j, (g.F j y - g.F j x) ^ 2
        ≤ ∑ _j : g.J, 4 * (A₀ * (B * B)) * (B * (ρ ^ 2 + 1) / M.L ^ 2) := by
          refine Finset.sum_le_sum fun j _ => (hF j).trans ?_
          gcongr
      _ = (Fintype.card g.J : ℝ) * (4 * (A₀ * (B * B)) * (B * (ρ ^ 2 + 1) / M.L ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ A₀ * (4 * (A₀ * (B * B)) * (B * (ρ ^ 2 + 1) / M.L ^ 2)) := by
          gcongr; exact g.card
      _ = _ := by rw [hQ]; field_simp
  have hD₁ : ∑ j, (g.F j y - g.F j x) ^ 2 ≤ 1 / A₀ := by
    refine hD₀.trans ?_
    have h1 : Q ≤ M.L ^ 2 := by linarith [mul_pos hA₀ hQ0]
    rw [div_div, div_le_div_iff₀ (by positivity) hA₀, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left h1 hA₀.le
  obtain ⟨h1, -, h3⟩ := g.near k y hky (Metric.ball_subset_closedBall hkb) x hD₁
  have h4 : ‖g.ch k x - g.ch k y‖ ^ 2 ≤ Q / M.L ^ 2 := by
    rw [norm_sub_rev]
    refine h3.trans ((mul_le_mul_of_nonneg_left hD₀ hA₀.le).trans (le_of_eq ?_))
    field_simp
  refine ⟨h1, ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ (by positivity)
    rwa [div_pow, Real.sq_sqrt hQ0.le]
  · refine lt_of_pow_lt_pow_left₀ 2 zero_le_one (h4.trans_lt ?_)
    rw [one_pow, div_lt_one (by positivity)]
    nlinarith

/-- The value of a combination of forms in a chart. -/
lemma sum_apply_chart {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ} (t : Fin n → ℝ)
    (b : Fin n → closedForms X) (χ : OpenPartialHomeomorph X ℂ) (z : ℂ) :
    (∑ i, t i • b i : closedForms X).1 χ z = ∑ i, (t i : ℂ) * (b i).1 χ z := by
  have h1 : (∑ i, t i • b i : closedForms X).1 = ∑ i, t i • (b i).1 := by
    simp
  rw [h1, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change t i • (b i).1 χ z = _
  rw [real_smul]

/-- A form that vanishes at a point in the physical frame vanishes there in every chart. -/
lemma form_zero {M : MagLine R A} {b : closedForms R.X} {y : R.X} (h : M.formFun b y = 0)
    {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) (hy : y ∈ χ.source) : b.1 χ (χ y) = 0 := by
  have hj := M.j_mem y
  have hd : 0 < M.h.dens (M.E.chart (M.j y)) (M.E.chart (M.j y) y) :=
    M.h.pos _ (M.E.chart_hol _) _ ((M.E.chart _).map_source hj)
  have hL := M.L_pos
  have h1 : (√(2 / (M.L ^ 2 * M.h.dens (M.E.chart (M.j y)) (M.E.chart (M.j y) y))) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have h3 : b.1 (M.E.chart (M.j y)) (M.E.chart (M.j y) y) = 0 := by
    rw [MagLine.formFun] at h
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_right h1)).resolve_left h2
  rw [b.2.2.1 χ _ hχ (M.E.chart_hol _) y ⟨hy, hj⟩, h3, zero_mul]

/-- The fixed forms in finitely many charts are bounded and Lipschitz on compact discs. -/
lemma exists_form_bound {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ}
    (b : Fin n → closedForms X) {K : Type} [Fintype K] {ch : K → OpenPartialHomeomorph X ℂ}
    (hh : ∀ k, HolChart (ch k)) (hd : ∀ k, Metric.closedBall 0 3 ⊆ (ch k).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : K) (t : Fin n → ℝ), (∀ i, |t i| ≤ 1) → ∀ z ∈ Metric.closedBall (0 : ℂ) 3,
      ∀ z' ∈ Metric.closedBall (0 : ℂ) 3, ‖(∑ i, t i • b i : closedForms X).1 (ch k) z‖ ≤ C ∧
        ‖(∑ i, t i • b i : closedForms X).1 (ch k) z - (∑ i, t i • b i : closedForms X).1 (ch k) z'‖ ≤
          C * ‖z - z'‖ := by
  have h1 : ∀ (k : K) (i : Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 3,
      ∀ z' ∈ Metric.closedBall (0 : ℂ) 3, ‖(b i).1 (ch k) z‖ ≤ C ∧
        ‖(b i).1 (ch k) z - (b i).1 (ch k) z'‖ ≤ C * ‖z - z'‖ := by
    intro k i
    have hs := (b i).2.1 (ch k) (hh k)
    have hc := isCompact_closedBall (0 : ℂ) 3
    obtain ⟨C₁, hC₁⟩ := hc.exists_bound_of_continuousOn (hs.continuousOn.mono (hd k))
    have hs1 : ContinuousOn (fderiv ℝ ((b i).1 (ch k))) (Metric.closedBall (0 : ℂ) 3) :=
      (hs.continuousOn_fderiv_of_isOpen (ch k).open_target (by simp)).mono (hd k)
    obtain ⟨C₂, hC₂⟩ := hc.exists_bound_of_continuousOn hs1
    refine ⟨max 0 (max C₁ C₂), le_max_left _ _, fun z hz z' hz' =>
      ⟨(hC₁ z hz).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩⟩
    refine (convex_closedBall (0 : ℂ) 3).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun q hq => ?_) (fun q hq => (hC₂ q hq).trans ((le_max_right _ _).trans (le_max_right _ _)))
      hz' hz
    exact (hs.contDiffAt ((ch k).open_target.mem_nhds (hd k hq))).differentiableAt (by simp)
  choose C hC0 hC using h1
  have h0 : 0 ≤ ∑ k, ∑ i, C k i := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => hC0 k i
  refine ⟨∑ k, ∑ i, C k i + 1, by linarith, fun k t ht z hz z' hz' => ?_⟩
  have h2 : ∑ i, C k i ≤ ∑ k, ∑ i, C k i + 1 := by
    have := Finset.single_le_sum (f := fun k => ∑ i, C k i)
      (fun k _ => Finset.sum_nonneg fun i _ => hC0 k i) (Finset.mem_univ k)
    linarith
  have hn (i : Fin n) : ‖(t i : ℂ)‖ ≤ 1 := by rw [norm_real]; exact ht i
  simp only [sum_apply_chart]
  constructor
  · refine le_trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) h2
    rw [norm_mul]
    calc ‖(t i : ℂ)‖ * ‖(b i).1 (ch k) z‖ ≤ 1 * C k i :=
          mul_le_mul (hn i) (hC k i z hz z hz).1 (norm_nonneg _) zero_le_one
      _ = C k i := one_mul _
  · rw [← Finset.sum_sub_distrib]
    refine le_trans ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun i => C k i * ‖z - z'‖)
      fun i _ => ?_)) ?_
    · rw [← mul_sub, norm_mul]
      calc ‖(t i : ℂ)‖ * ‖(b i).1 (ch k) z - (b i).1 (ch k) z'‖ ≤ 1 * (C k i * ‖z - z'‖) :=
            mul_le_mul (hn i) (hC k i z hz z' hz').2 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [← Finset.sum_mul]
      gcongr

end TestVec

namespace TestVec

/-! ### Kernels in a physical frame as vectors of the one-particle space -/

section vectors

open HolLine
open scoped BoundedContinuousFunction

/-- The physical frames of radius two. -/
abbrev Fr (M : MagLine R A) (o : R.X) := HolLine.PhysFrame M.w M.h M.L 1 2 (1 / 2) o

variable {M : MagLine R A} {o : R.X}

instance (M : MagLine R A) : IsFiniteMeasure M.ν := by
  have h1 : IsFiniteMeasure M.area := M.h.finite_area M.isArea
  rw [M.ν_eq]
  exact M.area.smul_finite ENNReal.ofReal_ne_top

/-- The frame in the measurable unit frame of the line. -/
def eta (P : Fr M o) (x : R.X) : ℂ := (√(M.w.w (M.j x) x) : ℂ) * P.frame.t (M.j x) x

/-- The disc of physical radius two. -/
def dsk (P : Fr M o) : Set R.X := P.chi '' Metric.ball 0 2

lemma pt_mem_dsk (P : Fr M o) {ζ : ℂ} (hζ : ‖ζ‖ < 2) : P.pt ζ ∈ dsk P :=
  ⟨ζ, mem_ball_zero_iff.2 hζ, P.chi_of_lt hζ⟩

lemma mem_dsk (P : Fr M o) {x : R.X} (hx : x ∈ dsk P) :
    ‖P.coord x‖ < 2 ∧ P.pt (P.coord x) = x ∧ x ∈ P.c.source ∧ x ∈ P.disc := by
  obtain ⟨ζ, hζ, rfl⟩ := hx
  have h1 := mem_ball_zero_iff.1 hζ
  rw [P.chi_of_lt h1, P.coord_pt h1]
  exact ⟨h1, rfl, P.pt_mem h1, P.pt_disc h1⟩

lemma dsk_open (P : Fr M o) : IsOpen (dsk P) := P.chi_image_isOpen le_rfl

lemma pot_le (P : Fr M o) {ζ : ℂ} (hζ : ‖ζ‖ < 2) : |P.pot ζ| ≤ 5 := by
  have h1 := P.near ζ hζ
  have h2 : ‖ζ‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg ζ]
  have h3 : 0 ≤ ‖ζ‖ ^ 2 := sq_nonneg _
  rw [HolLine.PhysFrame.pot, abs_le]
  rw [abs_le] at h1
  constructor <;> linarith [h1.1, h1.2]

lemma eta_norm (P : Fr M o) {ζ : ℂ} (hζ : ‖ζ‖ < 2) :
    ‖eta P (P.pt ζ)‖ = Real.exp (-P.pot ζ / 2) := by
  have hj := M.j_mem (P.pt ζ)
  have h1 := P.frame.norm _ _ (P.ball_mem hζ) hj
  change M.w.w _ (P.pt ζ) * ‖P.frame.t _ (P.pt ζ)‖ ^ 2 = Real.exp (-P.pot ζ) at h1
  have hw := (M.w.pos _ _ hj).le
  refine (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 ?_
  rw [eta, norm_mul, mul_pow, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hw, h1,
    ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma eta_ne (P : Fr M o) {ζ : ℂ} (hζ : ‖ζ‖ < 2) : eta P (P.pt ζ) ≠ 0 := by
  rw [← norm_ne_zero_iff, eta_norm P hζ]
  exact (Real.exp_pos _).ne'

lemma flat_pt (P : Fr M o) {s : M.E.ι → R.X → ℂ} (hs : M.E.IsSection s) {ζ : ℂ} (hζ : ‖ζ‖ < 2) :
    M.flat s (P.pt ζ) = eta P (P.pt ζ) * P.coef s ζ := by
  have hj := M.j_mem (P.pt ζ)
  rw [LineData.flat, eta, P.coef_eq hs hζ hj]
  have := P.t_ne hζ hj
  field_simp

lemma cdens_bd (P : Fr M o) {ζ : ℂ} (hζ : ‖ζ‖ < 2) : 1 / 2 ≤ P.cdens ζ ∧ P.cdens ζ ≤ 3 / 2 := by
  have := abs_le.1 (P.cdens_near hζ)
  constructor <;> linarith [this.1, this.2]

/-- The function that represents the integral against the kernel `u` in the frame. -/
def vec (P : Fr M o) (u : ℂ → ℂ) : R.X → ℂ := (dsk P).indicator fun x =>
  conj (u (P.coord x)) * ((Real.pi / P.cdens (P.coord x) : ℝ) : ℂ) * (conj (eta P x))⁻¹

lemma eta_meas (P : Fr M o) : Measurable ((dsk P).indicator (eta P)) := by
  classical
  have hfin : Finite (Set.range M.j) := M.j_fin.to_subtype
  let κ : R.X → Set.range M.j := fun x => ⟨M.j x, mem_range_self x⟩
  have hκ : ∀ k, MeasurableSet (κ ⁻¹' {k}) := by
    rintro ⟨i, hi⟩
    have : κ ⁻¹' {⟨i, hi⟩} = M.j ⁻¹' {i} := by
      ext x; simp [κ]
    rw [this]; exact M.j_meas i
  refine JetAux.measurable_pieces hκ (fun i => (dsk P ∩ (M.E.chart i).source).piecewise
    (fun x => (√(M.w.w i x) : ℂ) * P.frame.t i x) fun _ => 0) (fun i => ?_) fun x => ?_
  · refine ContinuousOn.measurable_piecewise ?_ continuousOn_const
      ((dsk_open P).inter (M.E.chart i).open_source).measurableSet
    refine ContinuousOn.mul ?_ ?_
    · exact continuous_ofReal.comp_continuousOn
        (((M.w.w_continuousOn i).mono inter_subset_right).sqrt)
    · rintro x ⟨hx, hi⟩
      refine ContinuousAt.continuousWithinAt ?_
      have h1 := (P.t_analyticAt (mem_dsk P hx).2.2.2 hi).continuousAt
      have h2 : ContinuousAt (fun y => P.frame.t i ((M.E.chart i).symm (M.E.chart i y))) x :=
        ContinuousAt.comp (g := fun z => P.frame.t i ((M.E.chart i).symm z)) h1
          ((M.E.chart i).continuousAt hi)
      refine h2.congr ?_
      filter_upwards [(M.E.chart i).open_source.mem_nhds hi] with y hy
      rw [(M.E.chart i).left_inv hy]
  · by_cases hx : x ∈ dsk P
    · have hx' : x ∈ dsk P ∩ (M.E.chart (κ x)).source := ⟨hx, M.j_mem x⟩
      rw [indicator_of_mem hx, piecewise_eq_of_mem _ _ _ hx']
      rfl
    · rw [indicator_of_notMem hx, piecewise_eq_of_notMem _ _ _ fun h => hx h.1]

lemma coord_meas (P : Fr M o) : Measurable ((dsk P).indicator P.coord) := by
  classical
  have h1 : (dsk P).indicator P.coord = (dsk P).piecewise P.coord fun _ => 0 := by
    ext x
    by_cases hx : x ∈ dsk P
    · rw [indicator_of_mem hx, piecewise_eq_of_mem _ _ _ hx]
    · rw [indicator_of_notMem hx, piecewise_eq_of_notMem _ _ _ hx]
  rw [h1]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const (dsk_open P).measurableSet
  exact continuousOn_const.mul
    ((P.c.continuousOn.mono fun x hx => (mem_dsk P hx).2.2.1).sub continuousOn_const)

lemma vec_meas (P : Fr M o) {u : ℂ → ℂ} (hu : Continuous u) : Measurable (vec P u) := by
  have h1 : vec P u = (dsk P).indicator fun x => conj (u ((dsk P).indicator P.coord x)) *
      ((Real.pi / P.cdens ((dsk P).indicator P.coord x) : ℝ) : ℂ) *
        (conj ((dsk P).indicator (eta P) x))⁻¹ := by
    refine indicator_congr fun x hx => ?_
    rw [indicator_of_mem hx, indicator_of_mem hx]
  rw [h1]
  refine Measurable.indicator ?_ (dsk_open P).measurableSet
  refine Measurable.mul (Measurable.mul ?_ ?_) ?_
  · exact (continuous_conj.comp hu).measurable.comp (coord_meas P)
  · exact measurable_ofReal.comp (measurable_const.div (P.cdens_measurable.comp (coord_meas P)))
  · exact (continuous_conj.measurable.comp (eta_meas P)).inv

/-- The numerical bound of the factors in `vec`. -/
def cst : ℝ := 2 * Real.pi * Real.exp 3

lemma cst_pos : 0 < cst := by unfold cst; positivity

lemma vec_norm_le (P : Fr M o) {u : ℂ → ℂ} {K : ℝ} (hK : ∀ ζ, ‖u ζ‖ ≤ K) (x : R.X) :
    ‖vec P u x‖ ≤ K * cst := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  by_cases hx : x ∈ dsk P
  · obtain ⟨h1, h2, -, -⟩ := mem_dsk P hx
    have h3 := (cdens_bd P h1).1
    have h4 := (abs_le.1 (pot_le P h1)).2
    rw [vec, indicator_of_mem hx, norm_mul, norm_mul, norm_inv, RCLike.norm_conj, RCLike.norm_conj,
      norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]
    refine mul_le_mul (hK _) ?_ (by positivity) hK0
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.pi_pos]
    · conv_lhs => rw [← h2]
      rw [eta_norm P h1, ← Real.exp_neg]
      exact Real.exp_le_exp.2 (by linarith)
  · rw [vec, indicator_of_notMem hx, norm_zero]
    exact mul_nonneg hK0 cst_pos.le

lemma vec_memLp (P : Fr M o) (u : ℂ →ᵇ ℂ) : MemLp (vec P u) 2 M.ν :=
  MemLp.of_bound (vec_meas P u.continuous).aestronglyMeasurable (‖u‖ * cst)
    (Filter.Eventually.of_forall (vec_norm_le P u.norm_coe_le_norm))

/-- The vector of the one-particle space for the kernel `u`. -/
def T (P : Fr M o) (u : ℂ →ᵇ ℂ) : M.Space := (vec_memLp P u).toLp _

lemma T_coe (P : Fr M o) (u : ℂ →ᵇ ℂ) : T P u =ᵐ[M.ν] vec P u := (vec_memLp P u).coeFn_toLp

lemma measure_dsk (P : Fr M o) : M.ν.real (dsk P) ≤ 9 := by
  have h1 := P.lintegral_chi (pow_pos M.L_pos 2) M.isArea le_rfl (fun _ => 1) measurable_const
  rw [← M.ν_eq] at h1
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul,
    mul_one] at h1
  have h2 : ∫⁻ ζ in Metric.ball (0 : ℂ) 2, ENNReal.ofReal (P.cdens ζ / Real.pi) ≤ ENNReal.ofReal 6 := by
    calc ∫⁻ ζ in Metric.ball (0 : ℂ) 2, ENNReal.ofReal (P.cdens ζ / Real.pi)
        ≤ ∫⁻ _ in Metric.ball (0 : ℂ) 2, ENNReal.ofReal (3 / 2 / Real.pi) := by
          refine setLIntegral_mono' measurableSet_ball fun ζ hζ => ENNReal.ofReal_le_ofReal ?_
          have := (cdens_bd P (mem_ball_zero_iff.1 hζ)).2
          gcongr
      _ = ENNReal.ofReal 6 := by
          rw [setLIntegral_const, Complex.volume_ball, ← ENNReal.ofReal_pow (by norm_num)]
          have h3 : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
            rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
          rw [h3, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
          norm_num
  have h4 : M.ν (dsk P) ≤ ENNReal.ofReal 6 := by
    have : M.ν (dsk P) = _ := h1
    rw [this]; exact h2
  calc M.ν.real (dsk P) ≤ (ENNReal.ofReal 6).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h4
    _ = 6 := ENNReal.toReal_ofReal (by norm_num)
    _ ≤ 9 := by norm_num

/-- The vectors are bounded, independently of the scale. -/
lemma T_norm_le (P : Fr M o) (u : ℂ →ᵇ ℂ) : ‖T P u‖ ≤ 3 * cst * ‖u‖ := by
  refine le_of_sq_le_sq ?_ (by have := cst_pos; positivity)
  rw [Tame.norm_sq_eq]
  have h1 : ∫ x, ‖T P u x‖ ^ 2 ∂M.ν ≤ ∫ x, (dsk P).indicator (fun _ => (‖u‖ * cst) ^ 2) x ∂M.ν := by
    refine integral_mono_ae (Tame.integrable_sq _)
      ((integrable_const _).indicator (dsk_open P).measurableSet) ?_
    filter_upwards [T_coe P u] with x hx
    rw [hx]
    by_cases hxd : x ∈ dsk P
    · rw [indicator_of_mem hxd]
      exact pow_le_pow_left₀ (norm_nonneg _) (vec_norm_le P u.norm_coe_le_norm x) 2
    · rw [indicator_of_notMem hxd, vec, indicator_of_notMem hxd]; simp
  refine h1.trans ?_
  rw [integral_indicator_const _ (dsk_open P).measurableSet, smul_eq_mul]
  calc M.ν.real (dsk P) * (‖u‖ * cst) ^ 2 ≤ 9 * (‖u‖ * cst) ^ 2 := by
        gcongr; exact measure_dsk P
    _ = _ := by ring

lemma T_sub (P : Fr M o) (u u' : ℂ →ᵇ ℂ) : T P (u - u') = T P u - T P u' := by
  refine Lp.ext ?_
  filter_upwards [T_coe P u, T_coe P u', T_coe P (u - u'), Lp.coeFn_sub (T P u) (T P u')]
    with x h1 h2 h3 h4
  rw [h3, h4, Pi.sub_apply, h1, h2]
  by_cases hx : x ∈ dsk P
  · simp only [vec, indicator_of_mem hx, BoundedContinuousFunction.coe_sub, Pi.sub_apply, map_sub]
    ring
  · simp only [vec, indicator_of_notMem hx, sub_zero]

lemma T_continuous (P : Fr M o) : Continuous (T P) := by
  have h1 : LipschitzWith (Real.toNNReal (3 * cst)) (T P) :=
    LipschitzWith.of_dist_le' fun u u' => by
      rw [dist_eq_norm, dist_eq_norm, ← T_sub]
      exact T_norm_le P _
  exact h1.continuous

/-- The kernel moved to the point `z`. -/
def shift (k : ℂ →ᵇ ℂ) (z : ℂ) : ℂ →ᵇ ℂ :=
  k.compContinuous ⟨fun ζ => ζ - z, by fun_prop⟩

lemma shift_apply (k : ℂ →ᵇ ℂ) (z ζ : ℂ) : shift k z ζ = k (ζ - z) := rfl

lemma shift_norm_le (k : ℂ →ᵇ ℂ) (z : ℂ) : ‖shift k z‖ ≤ ‖k‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun _ => k.norm_coe_le_norm _

lemma shift_continuous {k : ℂ →ᵇ ℂ} (hk : UniformContinuous k) : Continuous (shift k) := by
  rw [Metric.continuous_iff]
  intro z ε hε
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuous_iff.1 hk (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun z' hz' => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun ζ => (H ?_).le
  change dist (ζ - z') (ζ - z) < δ
  rwa [dist_sub_left]

/-- The measure in the disc, in the physical coordinate. -/
lemma measure_eq (P : Fr M o) : M.ν.restrict (dsk P) =
    Measure.map P.chi ((volume.restrict (Metric.ball 0 2)).withDensity
      fun ζ => ENNReal.ofReal (P.cdens ζ / Real.pi)) := by
  ext S hS
  have h := P.lintegral_chi (pow_pos M.L_pos 2) M.isArea le_rfl (S.indicator 1)
    (measurable_one.indicator hS)
  rw [← M.ν_eq, lintegral_indicator_one hS] at h
  change (M.ν.restrict (dsk P)) S = _ at h
  rw [h, Measure.map_apply P.chi_measurable hS, withDensity_apply _ (P.chi_measurable hS),
    ← lintegral_indicator (P.chi_measurable hS)]
  refine lintegral_congr fun ζ => ?_
  by_cases hζ : P.chi ζ ∈ S
  · rw [indicator_of_mem hζ, indicator_of_mem (show ζ ∈ P.chi ⁻¹' S from hζ)]
    simp
  · rw [indicator_of_notMem hζ, indicator_of_notMem (show ζ ∉ P.chi ⁻¹' S from hζ)]
    simp

lemma setIntegral_dsk (P : Fr M o) {G : R.X → ℂ} (hG : AEStronglyMeasurable G M.ν) :
    ∫ x in dsk P, G x ∂M.ν =
      ∫ ζ in Metric.ball (0 : ℂ) 2, ((P.cdens ζ / Real.pi : ℝ) : ℂ) * G (P.pt ζ) := by
  have h1 : AEStronglyMeasurable G (M.ν.restrict (dsk P)) := hG.mono_measure Measure.restrict_le_self
  rw [measure_eq] at h1 ⊢
  rw [integral_map P.chi_measurable.aemeasurable h1,
    integral_withDensity_eq_integral_toReal_smul
      (P.cdens_measurable.div_const _).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_ball fun ζ hζ => ?_
  have hζ' := mem_ball_zero_iff.1 hζ
  have h2 := (cdens_bd P hζ').1
  rw [ENNReal.toReal_ofReal (by positivity), P.chi_of_lt hζ', real_smul]

/-- **The product with a section** is the integral of its coefficient against the kernel. -/
theorem inner_T (P : Fr M o) (u : ℂ →ᵇ ℂ) {ψ : R.X → ℝ} {v f : M.Space} {s : M.E.ι → R.X → ℂ}
    (hv : v =ᵐ[M.ν] fun x => exp (2 * Real.pi * I * ψ x) * T P u x) (hf : f =ᵐ[M.ν] M.flat s)
    (hs : M.E.IsSection s) :
    ⟪v, f⟫_ℂ = ∫ ζ in Metric.ball (0 : ℂ) 2,
      u ζ * (exp (-(2 * Real.pi * I) * ψ (P.pt ζ)) * P.coef s ζ) := by
  set G : R.X → ℂ := fun x => conj (exp (2 * Real.pi * I * ψ x) * vec P u x) * M.flat s x with hG
  have h1 : (fun x => conj (v x) * f x) =ᵐ[M.ν] G := by
    filter_upwards [hv, hf, T_coe P u] with x h2 h3 h4
    rw [hG, h2, h3, h4]
  have h2 : AEStronglyMeasurable G M.ν :=
    ((continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)).mul
      (Lp.aestronglyMeasurable f)).congr h1
  have h3 : ⟪v, f⟫_ℂ = ∫ x, G x ∂M.ν := by
    rw [L2.inner_def]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans (integral_congr_ae h1)
    simp only [RCLike.inner_apply, mul_comm]
  rw [h3, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := dsk P), setIntegral_dsk P h2]
  · refine setIntegral_congr_fun measurableSet_ball fun ζ hζ => ?_
    have hζ' := mem_ball_zero_iff.1 hζ
    have h4 := (cdens_bd P hζ').1
    have h5 : (P.cdens ζ : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
    have h6 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have h7 := eta_ne P hζ'
    have h8 : conj (exp (2 * Real.pi * I * ψ (P.pt ζ))) = exp (-(2 * Real.pi * I) * ψ (P.pt ζ)) := by
      rw [← exp_conj]
      congr 1
      rw [map_mul, map_mul, map_mul, conj_I, conj_ofReal, conj_ofReal, map_ofNat]
      ring
    simp only [hG]
    rw [flat_pt P hs hζ', vec, indicator_of_mem (pt_mem_dsk P hζ'), P.coord_pt hζ', map_mul, h8, map_mul,
      map_mul, conj_conj, map_inv₀, conj_conj, conj_ofReal]
    push_cast
    field_simp
  · intro x hx
    simp only [hG, vec, indicator_of_notMem hx, mul_zero, map_zero, zero_mul]

end vectors

end TestVec

/-- `v` is the vector `u`, multiplied by the function `exp (2πi ψ)`. -/
def IsPhase {X : Type} [MeasurableSpace X] {ν : Measure X} (ψ : X → ℝ) (u v : Lp ℂ 2 ν) : Prop :=
  v =ᵐ[ν] fun x => exp (2 * Real.pi * I * ψ x) * u x

namespace MagLine

/-- The form `a` is `dψ` in the physical ball of radius `ρ` around `y`. -/
def PrimNear (M : MagLine R A) (a : closedForms R.X) (y : R.X) (ρ : ℝ) (ψ : R.X → ℝ) : Prop :=
  Measurable ψ ∧ ∃ (χ : OpenPartialHomeomorph R.X ℂ) (O : Set ℂ), HolChart χ ∧ IsOpen O ∧ Convex ℝ O ∧
    O ⊆ χ.target ∧ y ∈ χ.source ∧ χ y ∈ O ∧ (∀ x, M.dist.r y x ≤ ρ → x ∈ χ.source ∧ χ x ∈ O) ∧
    ContDiffOn ℝ ∞ (fun z => ψ (χ.symm z)) O ∧
    ∀ z ∈ O, a.1 χ z = dbarC (fun ζ => (ψ (χ.symm ζ) : ℂ)) z

/-- The vectors `u₀`, `u₁` are normalized representatives of the value and the first derivative at `y`, in
a unit frame and in the physical coordinate `ζ` with `L² dens |dz|² = 2 |dζ|²`: `u₀` up to a phase, and
`u₁` up to a phase and a multiple of `u₀`. -/
def NJet (M : MagLine R A) (a : closedForms R.X) (y : R.X) (u₀ u₁ : M.Space) : Prop :=
  u₀ ∈ M.U a ∧ u₁ ∈ M.U a ∧ ∃ (i : M.E.ι) (θ₀ θ₁ c : ℂ), y ∈ (M.E.chart i).source ∧ ‖θ₀‖ = 1 ∧ ‖θ₁‖ = 1 ∧
    ∀ f s, M.Rep a f s → ⟪u₀, f⟫_ℂ = θ₀ * (√(M.w.w i y) : ℂ) * s i y ∧
      ⟪u₁, f⟫_ℂ = θ₁ * (√(M.w.w i y) : ℂ) * (√(2 / (M.L ^ 2 * M.h.dens (M.E.chart i) (M.E.chart i y))) : ℂ) *
        dC (fun z => s i ((M.E.chart i).symm z)) (M.E.chart i y) + c * s i y

end MagLine

/-! ### The jets as projections of the test vectors -/

namespace TestVec

section coefficient

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

/-- The coefficient of a section of the lowest level at the flux `a = dψ`, multiplied by `exp (-2πi ψ)`, is
holomorphic in the physical coordinate, and its derivative. -/
lemma coef_gauge (M : LineData X) (a : closedForms X) {ψ : X → ℝ} {χ : OpenPartialHomeomorph X ℂ}
    {O : Set ℂ} (hχ : HolChart χ) (hO : IsOpen O) (hψ : ContDiffOn ℝ ∞ (fun z => ψ (χ.symm z)) O)
    (ha : ∀ z ∈ O, a.1 χ z = dbarC (fun ζ => (ψ (χ.symm ζ) : ℂ)) z)
    {h : SurfMetric X} {L m R δ : ℝ} {o : X} (P : HolLine.PhysFrame M.w h L m R δ o) (hL : 0 < L)
    {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ < R) (hx : P.pt ζ₀ ∈ χ.source) (hxO : χ (P.pt ζ₀) ∈ O) {i : M.E.ι}
    (hi : P.pt ζ₀ ∈ (M.E.chart i).source) {s : M.E.ι → X → ℂ} (hs : M.IsTwisted a s) :
    HasDerivAt (fun ζ => exp (-(2 * Real.pi * I) * ψ (P.pt ζ)) * P.coef s ζ)
      (exp (-(2 * Real.pi * I) * ψ (P.pt ζ₀)) *
          (dC (fun w => s i ((M.E.chart i).symm w)) (M.E.chart i (P.pt ζ₀)) -
            2 * Real.pi * I * dC (fun w => (ψ ((M.E.chart i).symm w) : ℂ)) (M.E.chart i (P.pt ζ₀)) *
              s i (P.pt ζ₀)) * deriv (fun z => M.E.chart i (P.pt z)) ζ₀ * (P.frame.t i (P.pt ζ₀))⁻¹ +
        exp (-(2 * Real.pi * I) * ψ (P.pt ζ₀)) * s i (P.pt ζ₀) *
          deriv (fun ζ => (P.frame.t i (P.pt ζ))⁻¹) ζ₀) ζ₀ := by
  have hg := gauge_hol M a hχ hO hψ ha hx hxO hi hs
  have hq := (chart_pt_deriv P hL hζ₀ hi).1.hasDerivAt
  have h1 := HasDerivAt.comp ζ₀ (h₂ := fun w => exp (-(2 * Real.pi * I) * ψ ((M.E.chart i).symm w)) *
    s i ((M.E.chart i).symm w)) hg hq
  have h2 : DifferentiableAt ℂ (fun ζ => P.frame.t i (P.pt ζ)) ζ₀ := by
    have h3 := (P.frame.hol i _ (P.ball_mem hζ₀) hi).differentiableAt
    exact DifferentiableAt.comp (g := fun z => P.frame.t i (P.c.symm z))
      (f := fun ζ : ℂ => P.c o + ζ / P.lam) ζ₀ h3 (by fun_prop)
  have h4 := (h2.fun_inv (P.t_ne hζ₀ hi)).hasDerivAt
  have h5 := h1.mul h4
  simp only [Function.comp_apply, (M.E.chart i).left_inv hi] at h5
  refine h5.congr_of_eventuallyEq ?_
  filter_upwards [(P.continuousAt_pt hζ₀).preimage_mem_nhds ((M.E.chart i).open_source.mem_nhds hi),
    Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hζ₀)] with ζ h6 h7
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [P.coef_eq hs.1 (mem_ball_zero_iff.1 h7) h6, (M.E.chart i).left_inv h6, div_eq_mul_inv, ← mul_assoc]

end coefficient

section assembly

open scoped BoundedContinuousFunction

variable {M : MagLine R A} {o : R.X}

/-- The normalization of the kernels at the point with the physical coordinate `z`. -/
def sc (P : Fr M o) (i : Fin 2) (z : ℂ) : ℝ := Real.exp (-P.pot z / 2) * (P.r z)⁻¹ ^ (i : ℕ)

lemma r_bd (P : Fr M o) {z : ℂ} (hz : ‖z‖ < 2) : 1 / 2 ≤ P.r z := by
  linarith [(abs_le.1 (P.r_near hz)).1]

lemma sc_le (P : Fr M o) (i : Fin 2) {z : ℂ} (hz : ‖z‖ < 2) : |sc P i z| ≤ 2 * Real.exp 3 := by
  have h1 := r_bd P hz
  have h2 := (abs_le.1 (pot_le P hz)).1
  have h0 : 0 < P.r z := by linarith
  have h3 : (P.r z)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ h0 two_pos]; linarith
  have h4 : 0 < (P.r z)⁻¹ := inv_pos.2 h0
  have h5 : (P.r z)⁻¹ ^ (i : ℕ) ≤ 2 := by
    fin_cases i
    · simp
    · simpa using h3
  have h6 : Real.exp (-P.pot z / 2) ≤ Real.exp 3 := Real.exp_le_exp.2 (by linarith)
  rw [sc, abs_of_pos (by positivity), mul_comm]
  exact mul_le_mul h5 h6 (Real.exp_pos _).le two_pos.le

lemma sc_cont (P : Fr M o) (i : Fin 2) : ContinuousOn (sc P i) (Metric.ball 0 2) := by
  refine ContinuousOn.mul ?_ (ContinuousOn.pow (P.jets_continuousOn_r.inv₀ fun z hz => ?_) _)
  · exact Real.continuous_exp.comp_continuousOn (P.jets_continuousOn_pot.neg.div_const _)
  · have := r_bd P (mem_ball_zero_iff.1 hz)
    exact (by linarith : 0 < P.r z).ne'

/-- The test vectors in one frame. -/
def tau (P : Fr M o) (k : Fin 2 → ℂ →ᵇ ℂ) (i : Fin 2) (z : ℂ) : M.Space :=
  T P ((sc P i z : ℂ) • shift (k i) z)

lemma tau_norm_le (P : Fr M o) (k : Fin 2 → ℂ →ᵇ ℂ) (i : Fin 2) {z : ℂ} (hz : ‖z‖ < 2) :
    ‖tau P k i z‖ ≤ 3 * cst * (2 * Real.exp 3 * ‖k i‖) := by
  have hc := cst_pos
  refine (T_norm_le P _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [norm_smul, norm_real, Real.norm_eq_abs]
  exact mul_le_mul (sc_le P i hz) (shift_norm_le _ _) (norm_nonneg _) (by positivity)

/-- The test vectors live in a small disc. -/
lemma tau_zero (P : Fr M o) (k : Fin 2 → ℂ →ᵇ ℂ) {ρ : ℝ} (hk : ∀ i ζ, ρ ≤ ‖ζ‖ → k i ζ = 0) (i : Fin 2)
    (z : ℂ) : ∀ᵐ x ∂M.ν, (x ∈ dsk P → ρ ≤ ‖P.coord x - z‖) → tau P k i z x = 0 := by
  filter_upwards [T_coe P ((sc P i z : ℂ) • shift (k i) z)] with x hx h
  rw [tau, hx, vec]
  by_cases hd : x ∈ dsk P
  · rw [indicator_of_mem hd]
    simp only [BoundedContinuousFunction.coe_smul, shift_apply, hk i _ (h hd), smul_zero, map_zero,
      zero_mul]
  · rw [indicator_of_notMem hd]

lemma rep_mem {a : closedForms R.X} {f : M.Space} {s : M.E.ι → R.X → ℂ} (h : M.Rep a f s) :
    f ∈ M.U a := by
  refine Submodule.subset_span ⟨s, h, fun p => ?_⟩
  have h1 : ContinuousAt (fun x => s (M.E.idx p) x) p :=
    (h.1.1.continuousOn _).continuousAt ((M.E.chart _).open_source.mem_nhds (M.E.idx_mem p))
  simp only [LineData.VanishTo, Finsupp.coe_zero, Pi.zero_apply, pow_zero]
  exact h1.isBigO_one ℂ

lemma alg_zero (ε e S : ℂ) {t W : ℂ} (ht : t ≠ 0) (hW : W ≠ 0) :
    ε * (e * (S / t)) = ε * e * t⁻¹ * W⁻¹ * W * S := by
  field_simp

lemma alg_one (ε e r q t D p S t' : ℂ) {W N : ℂ} (hW : W ≠ 0) (hN : N ≠ 0) :
    ε * r⁻¹ * (e * (D - 2 * Real.pi * I * p * S) * q * t⁻¹ + e * S * t') =
      ε * r⁻¹ * e * q * t⁻¹ * W⁻¹ * N⁻¹ * W * N * D +
        ε * r⁻¹ * (-(e * (2 * Real.pi * I * p) * q * t⁻¹) + e * t') * S := by
  have h1 : ε * r⁻¹ * e * q * t⁻¹ * W⁻¹ * N⁻¹ * W * N * D =
      ε * r⁻¹ * e * q * t⁻¹ * D * (W⁻¹ * W) * (N⁻¹ * N) := by ring
  rw [h1, inv_mul_cancel₀ hW, inv_mul_cancel₀ hN]
  ring

/-- **The projections of the test vectors are the normalized jets.** -/
theorem njet (P : Fr M o) {z : ℂ} (hz : ‖z‖ < 1) {ρ r : ℝ} (hρr : ρ < r) (hr1 : r ≤ 1)
    (hd : ∀ ζ, ‖ζ - z‖ < r → M.dist.r (P.pt z) (P.pt ζ) ≤ 1) (k : Fin 2 → ℂ →ᵇ ℂ)
    (hk0 : ∀ i ζ, ρ ≤ ‖ζ‖ → k i ζ = 0)
    (hk : ∀ (r : ℝ) (a : ℂ) (F : ℂ → ℂ), ρ < r → DifferentiableOn ℂ F (Metric.ball a r) →
      ∫ z, k 0 (z - a) * F z = F a ∧ ∫ z, k 1 (z - a) * F z = deriv F a)
    {a : closedForms R.X} {ψ : R.X → ℝ} {v : Fin 2 → M.Space} {B : M.Space →L[ℂ] M.Space}
    (hψ : M.PrimNear a (P.pt z) 1 ψ) (hv : ∀ i, IsPhase ψ (tau P k i z) (v i))
    (hB : IsStarProjection B) (hBU : ∀ f, f ∈ M.U a ↔ B f = f) :
    M.NJet a (P.pt z) (B (v 0)) (B (v 1)) := by
  obtain ⟨-, χ, O, hχ, hO, -, -, -, -, hnear, hψs, hψa⟩ := hψ
  have hz2 : ‖z‖ < 2 := by linarith
  have hL := M.L_pos
  have hBB (w : M.Space) : B (B w) = B w := by
    have h1 := congrArg (fun S : M.Space →L[ℂ] M.Space => S w) hB.isIdempotentElem.eq
    exact h1
  -- the product with a section of the lowest level
  have key (i : Fin 2) (f : M.Space) (s : M.E.ι → R.X → ℂ) (hf : M.Rep a f s) :
      ⟪B (v i), f⟫_ℂ = (sc P i z : ℂ) *
        ∫ ζ, k i (ζ - z) * (exp (-(2 * Real.pi * I) * ψ (P.pt ζ)) * P.coef s ζ) := by
    have h1 : ⟪B (v i), f⟫_ℂ = ⟪v i, f⟫_ℂ := by
      have h2 : ContinuousLinearMap.adjoint B = B := hB.isSelfAdjoint.adjoint_eq
      conv_lhs => rw [← h2]
      rw [ContinuousLinearMap.adjoint_inner_left, (hBU f).1 (rep_mem hf)]
    rw [h1, inner_T P _ (hv i) hf.2 hf.1.1, ← integral_const_mul,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
      simp only [BoundedContinuousFunction.coe_smul, shift_apply, smul_eq_mul]
      ring
    · intro ζ hζ
      have h2 : 2 ≤ ‖ζ‖ := by
        by_contra hlt
        exact hζ (mem_ball_zero_iff.2 (not_le.1 hlt))
      have h3 : ρ ≤ ‖ζ - z‖ := by
        have := norm_sub_norm_le ζ z
        linarith
      simp only [BoundedContinuousFunction.coe_smul, shift_apply, hk0 i _ h3, smul_zero, zero_mul]
  have hx (ζ : ℂ) (hζ : ‖ζ - z‖ < r) : ‖ζ‖ < 2 ∧ P.pt ζ ∈ χ.source ∧ χ (P.pt ζ) ∈ O := by
    refine ⟨?_, hnear _ (hd ζ hζ)⟩
    have := norm_sub_norm_le ζ z
    linarith
  have hF (s : M.E.ι → R.X → ℂ) (hs : M.IsTwisted a s) : DifferentiableOn ℂ
      (fun ζ => exp (-(2 * Real.pi * I) * ψ (P.pt ζ)) * P.coef s ζ) (Metric.ball z r) := by
    intro ζ hζ
    obtain ⟨h1, h2, h3⟩ := hx ζ (mem_ball_iff_norm.1 hζ)
    exact (coef_gauge M.toLineData a hχ hO hψs hψa P hL h1 h2 h3 (M.E.idx_mem _)
      hs).differentiableAt.differentiableWithinAt
  -- the constants
  set y := P.pt z with hy
  set i := M.E.idx y with hidx
  have hi : y ∈ (M.E.chart i).source := M.E.idx_mem y
  have hzr : ‖z - z‖ < r := by
    by_contra hlt
    have h1 : ∀ ζ, k 0 ζ = 0 := fun ζ => hk0 0 ζ ((hρr.le.trans (not_lt.1 hlt)).trans
      (by rw [sub_self, norm_zero]; exact norm_nonneg ζ))
    have h2 := (hk (ρ + 1) 0 (fun _ => 1) (by linarith) (differentiableOn_const _)).1
    simp [h1] at h2
  obtain ⟨-, hyχ, hyO⟩ := hx z hzr
  set t := P.frame.t i y with ht
  have ht0 : t ≠ 0 := P.t_ne hz2 hi
  set W : ℝ := √(M.w.w i y) with hW
  have hw := M.w.pos i y hi
  have hW0 : 0 < W := Real.sqrt_pos.2 hw
  set N : ℝ := √(2 / (M.L ^ 2 * M.h.dens (M.E.chart i) (M.E.chart i y))) with hN
  have hdens : 0 < M.h.dens (M.E.chart i) (M.E.chart i y) :=
    M.h.pos _ (M.E.chart_hol i) _ ((M.E.chart i).map_source hi)
  have hN0 : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hr0 : 0 < P.r z := by linarith [r_bd P hz2]
  set ε : ℝ := Real.exp (-P.pot z / 2) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  set e : ℂ := exp (-(2 * Real.pi * I) * ψ y) with he
  have he1 : ‖e‖ = 1 := by
    rw [he, show -(2 * Real.pi * I) * (ψ y : ℂ) = ((-(2 * Real.pi) * ψ y : ℝ) : ℂ) * I by
      push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  set q : ℂ := deriv (fun ζ => M.E.chart i (P.pt ζ)) z with hq
  have hq1 : ‖q‖ = P.r z * N := (chart_pt_deriv P hL hz2 hi).2
  have hWt : W * ‖t‖ = ε := by
    refine (pow_left_inj₀ (by positivity) hε0.le two_ne_zero).1 ?_
    have h1 := P.frame.norm i _ (P.ball_mem hz2) hi
    change M.w.w i y * ‖t‖ ^ 2 = Real.exp (-P.pot z) at h1
    rw [mul_pow, hW, Real.sq_sqrt hw.le, h1, hε, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hWc : (W : ℂ) ≠ 0 := ofReal_ne_zero.2 hW0.ne'
  have hNc : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hN0.ne'
  have hrc : (P.r z : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
  have ht1 : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht0
  set ψ' : ℂ := dC (fun w => (ψ ((M.E.chart i).symm w) : ℂ)) (M.E.chart i y) with hψ'
  set t' : ℂ := deriv (fun ζ => (P.frame.t i (P.pt ζ))⁻¹) z with ht'
  refine ⟨(hBU _).2 (hBB _), (hBU _).2 (hBB _), i, ε * e * t⁻¹ * (W : ℂ)⁻¹,
    ε * (P.r z : ℂ)⁻¹ * e * q * t⁻¹ * (W : ℂ)⁻¹ * (N : ℂ)⁻¹,
    ε * (P.r z : ℂ)⁻¹ * (-(e * (2 * Real.pi * I * ψ') * q * t⁻¹) + e * t'), hi, ?_, ?_,
    fun f s hf => ⟨?_, ?_⟩⟩
  · simp only [norm_mul, norm_inv, norm_real, he1, Real.norm_of_nonneg hε0.le, Real.norm_of_nonneg hW0.le]
    rw [← hWt]
    field_simp
  · simp only [norm_mul, norm_inv, norm_real, he1, hq1, Real.norm_of_nonneg hε0.le,
      Real.norm_of_nonneg hW0.le, Real.norm_of_nonneg hN0.le, Real.norm_of_nonneg hr0.le]
    rw [← hWt]
    field_simp
  · have h1 : sc P 0 z = ε := by simp [sc, hε]
    rw [key 0 f s hf, (hk r z _ hρr (hF s hf.1)).1, h1]
    rw [P.coef_eq hf.1.1 hz2 hi]
    exact alg_zero _ _ _ ht0 hWc
  · have h1 : sc P 1 z = ε * (P.r z)⁻¹ := by simp [sc, hε]
    rw [key 1 f s hf, (hk r z _ hρr (hF s hf.1)).2, h1,
      (coef_gauge M.toLineData a hχ hO hψs hψa P hL hz2 hyχ hyO hi hf.1).deriv]
    rw [ofReal_mul, ofReal_inv]
    exact alg_one _ _ _ _ _ _ _ _ _ hWc hNc

/-- A field that agrees on each of finitely many measurable pieces with a strongly measurable field is
strongly measurable. -/
lemma stronglyMeasurable_pieces {Y K E : Type} [MeasurableSpace Y] [Fintype K] [NormedAddCommGroup E]
    {κ : Y → K} (hκ : ∀ k, MeasurableSet (κ ⁻¹' {k})) (f : K → Y → E)
    (hf : ∀ k, StronglyMeasurable (f k)) {g : Y → E} (hg : ∀ x, g x = f (κ x) x) :
    StronglyMeasurable g := by
  classical
  have h1 : g = fun x => ∑ k, (κ ⁻¹' {k}).indicator (f k) x := by
    funext x
    rw [Finset.sum_eq_single (κ x)]
    · rw [indicator_of_mem (by simp), hg]
    · intro k _ hk
      exact indicator_of_notMem (fun h => hk (by simpa using h.symm)) _
    · simp
  rw [h1]
  exact Finset.stronglyMeasurable_fun_sum _ fun k _ => (hf k).indicator (hκ k)

/-- The test vectors depend measurably on the point in every frame. -/
lemma tau_meas (P : Fr M o) {k : Fin 2 → ℂ →ᵇ ℂ} (hk : ∀ i, UniformContinuous (k i)) (i : Fin 2)
    {ζ : R.X → ℂ} (hζ : Measurable ζ) (hζ2 : ∀ x, ‖ζ x‖ < 2) :
    StronglyMeasurable fun x => tau P k i (ζ x) := by
  classical
  have h1 : Measurable fun x => (sc P i (ζ x) : ℂ) := by
    have h2 : Measurable ((Metric.ball (0 : ℂ) 2).piecewise (sc P i) fun _ => 0) :=
      (sc_cont P i).measurable_piecewise continuousOn_const measurableSet_ball
    have h3 : (fun x => (sc P i (ζ x) : ℂ)) =
        fun x => (((Metric.ball (0 : ℂ) 2).piecewise (sc P i) (fun _ => 0) (ζ x) : ℝ) : ℂ) := by
      funext x
      rw [piecewise_eq_of_mem _ _ _ (mem_ball_zero_iff.2 (hζ2 x))]
    rw [h3]
    exact measurable_ofReal.comp (h2.comp hζ)
  exact (T_continuous P).comp_stronglyMeasurable
    (h1.stronglyMeasurable.smul ((shift_continuous (hk i)).comp_stronglyMeasurable hζ.stronglyMeasurable))

/-- Finitely many frames, with a measurable choice of a frame at every point. -/
lemma exists_choice (P : ∀ o : R.X, Fr M o) : ∃ (K : Type) (_ : Fintype K) (c : K → R.X) (κ : R.X → K)
    (ζ : K → R.X → ℂ), (∀ k, MeasurableSet (κ ⁻¹' {k})) ∧ (∀ k, Measurable (ζ k)) ∧
      (∀ k x, ‖ζ k x‖ < 1) ∧ ∀ x, (P (c (κ x))).pt (ζ (κ x) x) = x := by
  classical
  let B : R.X → Set R.X := fun o =>
    (P o).c.source ∩ (P o).c ⁻¹' Metric.ball ((P o).c o) (1 / (P o).lam)
  have hBo : ∀ o, IsOpen (B o) := fun o => (P o).c.isOpen_inter_preimage Metric.isOpen_ball
  have hBm : ∀ o, o ∈ B o := fun o =>
    ⟨(P o).mem, Metric.mem_ball_self (one_div_pos.2 (P o).lam_pos)⟩
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover B fun o _ => (hBo o).mem_nhds (hBm o)
  obtain ⟨κ, hκ, hκm⟩ := JetAux.exists_choice (K := t) (fun k => B k)
    (fun k => (hBo k).measurableSet) fun x => by
      obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      exact ⟨⟨k, hk⟩, hx⟩
  refine ⟨t, inferInstance, fun k => k, κ, fun k => (B k).piecewise (P k).coord fun _ => 0, hκm,
    fun k => ?_, fun k x => ?_, fun x => ?_⟩
  · refine ContinuousOn.measurable_piecewise ?_ continuousOn_const (hBo k).measurableSet
    exact continuousOn_const.mul
      (((P k).c.continuousOn.mono inter_subset_left).sub continuousOn_const)
  · change ‖(B k).piecewise (P k).coord (fun _ => 0) x‖ < 1
    by_cases hx : x ∈ B k
    · rw [piecewise_eq_of_mem _ _ _ hx, HolLine.PhysFrame.coord, norm_mul, norm_real,
        Real.norm_of_nonneg (P k).lam_pos.le, mul_comm, ← lt_div_iff₀ (P k).lam_pos]
      exact mem_ball_iff_norm.1 hx.2
    · rw [piecewise_eq_of_notMem _ _ _ hx, norm_zero]; exact one_pos
  · change (P (κ x)).pt ((B (κ x)).piecewise (P (κ x)).coord (fun _ => 0) x) = x
    rw [piecewise_eq_of_mem _ _ _ (hκ x)]
    exact (P (κ x)).pt_coord (hκ x).1

end assembly

end TestVec

namespace MagLine

/-- **Test vectors for the jets.** They are bounded, live in the physical unit ball and depend measurably on
the point. Their projections are the normalized jets, at every flux, after the multiplication by the phase
of a local primitive. -/
theorem exists_testVec (A : ℝ) : ∃ C L₀ : ℝ, 0 < C ∧ 1 ≤ L₀ ∧ ∀ (R : RefSurface) (M : MagLine R A),
    L₀ ≤ M.L → ∃ τ : Fin 2 → R.X → M.Space, (∀ i, StronglyMeasurable (τ i)) ∧ (∀ i y, ‖τ i y‖ ≤ C) ∧
      (∀ i y, ∀ᵐ x ∂M.ν, 1 < M.dist.r y x → τ i y x = 0) ∧
      ∀ (a : closedForms R.X) (y : R.X) (ψ : R.X → ℝ) (v : Fin 2 → M.Space) (B : M.Space →L[ℂ] M.Space),
        M.PrimNear a y 1 ψ → (∀ i, IsPhase ψ (τ i y) (v i)) → IsStarProjection B →
        (∀ f, f ∈ M.U a ↔ B f = f) → M.NJet a y (B (v 0)) (B (v 1)) := by
  obtain ⟨Cd, hCd, Hd⟩ := dist_pt_le A
  obtain ⟨_, -, HP⟩ := exists_physFrame_sup A
  obtain ⟨L₀, δ₀, hL₀, hδ₀, HP⟩ := HP (R := 2) (δ := 1 / 2) two_pos (by norm_num)
  -- the radii
  set r : ℝ := min 1 (1 / Cd) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrC : Cd * r ≤ 1 := by
    calc Cd * r ≤ Cd * (1 / Cd) := mul_le_mul_of_nonneg_left (min_le_right _ _) hCd.le
      _ = 1 := mul_one_div_cancel hCd.ne'
  obtain ⟨k', K, hK, hkc, hkK, hk0, hk⟩ := TestVec.exists_kernel (ρ := r / 2) (by positivity)
  let k : Fin 2 → BoundedContinuousFunction ℂ ℂ := fun i =>
    BoundedContinuousFunction.ofNormedAddCommGroup (k' i) (hkc i) K (hkK i)
  have hkn (i : Fin 2) : ‖k i‖ ≤ K :=
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hK.le _
  have hku (i : Fin 2) : UniformContinuous (k i) :=
    (hkc i).uniformContinuous_of_tendsto_cocompact (x := 0)
      ((TestVec.compactSupport_of_zero (hk0 i)).is_zero_at_infty)
  have hcst := TestVec.cst_pos
  refine ⟨3 * TestVec.cst * (2 * Real.exp 3 * K), L₀, by positivity, hL₀, fun R M hM => ?_⟩
  have hL := M.L_pos
  -- the frames
  have hcurv : M.w.CurvIn (M.h.scale (M.L ^ 2) (pow_pos hL 2)) (1 - δ₀) (1 + δ₀) := by
    intro i z hz
    obtain ⟨h1, h2⟩ := M.curv i z hz
    have h3 := (M.h.scale (M.L ^ 2) (pow_pos hL 2)).pos _ (M.E.chart_hol i) z hz
    constructor
    · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) h3.le) h1
    · exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) h3.le)
  have hfr (o : R.X) : Nonempty (TestVec.Fr M o) := by
    obtain ⟨P, -⟩ := HP R.X M.h M.area M.isArea M.geom M.L (pow_pos hL 2) hM M.E M.w hcurv o
    exact ⟨P⟩
  obtain ⟨Kx, _, c, κ, ζ, hκ, hζm, hζ1, hζp⟩ := TestVec.exists_choice fun o => (hfr o).some
  set P : ∀ k, TestVec.Fr M (c k) := fun k => (hfr (c k)).some with hP
  have hζ2 (j : Kx) (x : R.X) : ‖ζ j x‖ < 2 := (hζ1 j x).trans one_lt_two
  -- the distance in the frames
  have hdist (j : Kx) (z z' : ℂ) (hz : ‖z‖ < 2) (hz' : ‖z'‖ < 2) :
      M.dist.r ((P j).pt z) ((P j).pt z') ≤ Cd * ‖z - z'‖ :=
    Hd R.X M.h M.area M.geom M.L hL M.E M.w 1 2 (1 / 2) (c j) (P j) le_rfl z z' hz hz'
  refine ⟨fun i y => TestVec.tau (P (κ y)) k i (ζ (κ y) y), fun i => ?_, fun i y => ?_, fun i y => ?_, ?_⟩
  · exact TestVec.stronglyMeasurable_pieces hκ (fun j y => TestVec.tau (P j) k i (ζ j y))
      (fun j => TestVec.tau_meas (P j) hku i (hζm j) (hζ2 j)) fun x => rfl
  · refine (TestVec.tau_norm_le (P (κ y)) k i (hζ2 _ y)).trans ?_
    gcongr
    exact hkn i
  · filter_upwards [TestVec.tau_zero (P (κ y)) k hk0 i (ζ (κ y) y)] with x hx hxy
    refine hx fun hxd => ?_
    obtain ⟨h1, h2, -, -⟩ := TestVec.mem_dsk _ hxd
    by_contra hlt
    have h3 := hdist (κ y) (ζ (κ y) y) _ (hζ2 _ y) h1
    rw [h2, hζp y, norm_sub_rev] at h3
    have h4 : Cd * ‖(P (κ y)).coord x - ζ (κ y) y‖ ≤ Cd * r :=
      mul_le_mul_of_nonneg_left (by linarith [not_le.1 hlt]) hCd.le
    linarith
  · intro a y ψ v B hψ hv hB hBU
    have h1 := TestVec.njet (P (κ y)) (hζ1 (κ y) y) (ρ := r / 2) (r := r) (by linarith) hr1
      (fun z hz => ?_) k hk0 hk (a := a) (ψ := ψ) (v := v) (B := B) (by rw [hζp y]; exact hψ) hv hB hBU
    · rwa [hζp y] at h1
    · have h2 : ‖z‖ < 2 := by
        have := norm_sub_norm_le z (ζ (κ y) y)
        have := hζ1 (κ y) y
        linarith
      refine (hdist (κ y) _ z (hζ2 _ y) h2).trans (le_trans ?_ hrC)
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left hz.le hCd.le

/-- **Local primitives**: at large `L` every form of a finite list has a primitive in the physical ball of
radius `ρ` around every point, which vanishes at the point and grows at most like `C r / L`; if the form
vanishes at the point, like `C r² / L²`. -/
theorem exists_primNear (R : RefSurface) (A ρ : ℝ) {n : ℕ} (b : Fin n → closedForms R.X) : ∃ C L₀ : ℝ,
    0 < C ∧ 1 ≤ L₀ ∧ ∀ M : MagLine R A, L₀ ≤ M.L → ∀ (t : Fin n → ℝ) (y : R.X), (∀ i, |t i| ≤ 1) →
      ∃ ψ, M.PrimNear (∑ i, t i • b i) y ρ ψ ∧ ψ y = 0 ∧ (∀ x, M.dist.r y x ≤ ρ → |ψ x| ≤ C / M.L) ∧
        (M.formFun (∑ i, t i • b i) y = 0 → ∀ x, M.dist.r y x ≤ ρ → |ψ x| ≤ C / M.L ^ 2) := by
  classical
  obtain ⟨K, _, ch, C, L₀, hh, hd, hC, hL₀, H⟩ := TestVec.exists_fixedCharts R A ρ
  obtain ⟨C', hC', Hb⟩ := TestVec.exists_form_bound b hh hd
  refine ⟨2 * C' * C + 2 * C' * C ^ 2, L₀, by positivity, hL₀, fun M hM t y ht => ?_⟩
  obtain ⟨k, hky, hkb, Hx⟩ := H M hM y
  set a := ∑ i, t i • b i with ha
  set χ := ch k with hχ
  set z₀ := χ y with hz₀
  set O := Metric.ball z₀ 1 with hO
  have hL := M.L_pos
  have hL1 : 1 ≤ M.L := hL₀.trans hM
  have hO3 : O ⊆ Metric.closedBall (0 : ℂ) 3 := fun z hz => by
    rw [mem_closedBall_zero_iff]
    have h1 := mem_ball_zero_iff.1 hkb
    have h2 := mem_ball_iff_norm.1 hz
    calc ‖z‖ = ‖(z - z₀) + z₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ 3 := by linarith
  have hOt : O ⊆ χ.target := hO3.trans (hd k)
  have hz₀O : z₀ ∈ O := Metric.mem_ball_self one_pos
  obtain ⟨ψ₀, h0, hs, hp⟩ := LineData.exists_primitive a (hh k) one_pos hOt
  -- the bound of the primitive in terms of the form
  have hbd (z : ℂ) (hz : z ∈ O) (B : ℝ) (hB : 0 ≤ B) (hBa : ∀ q ∈ Metric.ball z₀ 1, ‖q - z₀‖ ≤ ‖z - z₀‖ →
      ‖a.1 χ q‖ ≤ B) : |ψ₀ z| ≤ 2 * B * ‖z - z₀‖ := by
    set S := O ∩ Metric.closedBall z₀ ‖z - z₀‖ with hS
    have hSc : Convex ℝ S := (convex_ball _ _).inter (convex_closedBall _ _)
    have h1 := hSc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ψ₀) (C := 2 * B) (x := z₀)
      (y := z)
      (fun q hq => (hs.contDiffAt (Metric.isOpen_ball.mem_nhds hq.1)).differentiableAt (by simp))
      (fun q hq => ?_) ⟨hz₀O, Metric.mem_closedBall_self (norm_nonneg _)⟩
      ⟨hz, mem_closedBall_iff_norm.2 le_rfl⟩
    · rwa [h0, sub_zero, Real.norm_eq_abs] at h1
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have h2 := fderiv_sq_le
        ((hs.contDiffAt (Metric.isOpen_ball.mem_nhds hq.1)).differentiableAt (by simp)) v
      rw [← hp q hq.1] at h2
      refine h2.trans ?_
      have h3 := hBa q hq.1 (mem_closedBall_iff_norm.1 hq.2)
      calc 4 * ‖a.1 χ q‖ ^ 2 * ‖v‖ ^ 2 ≤ 4 * B ^ 2 * ‖v‖ ^ 2 := by gcongr
        _ = _ := by ring
  set D : Set R.X := χ.source ∩ χ ⁻¹' O with hD
  have hDo : IsOpen D := χ.isOpen_inter_preimage Metric.isOpen_ball
  set ψ : R.X → ℝ := D.piecewise (fun x => ψ₀ (χ x)) fun _ => 0 with hψ
  have hψD (x : R.X) (hx : x ∈ D) : ψ x = ψ₀ (χ x) := piecewise_eq_of_mem _ _ _ hx
  have hyD : y ∈ D := ⟨hky, hz₀O⟩
  have hψO : ∀ z ∈ O, ψ (χ.symm z) = ψ₀ z := fun z hz => by
    rw [hψD _ ⟨χ.map_target (hOt hz), by rw [mem_preimage, χ.right_inv (hOt hz)]; exact hz⟩,
      χ.right_inv (hOt hz)]
  have hxD (x : R.X) (hx : M.dist.r y x ≤ ρ) : x ∈ D := by
    obtain ⟨h1, -, h3⟩ := Hx x hx
    exact ⟨h1, mem_ball_iff_norm.2 h3⟩
  refine ⟨ψ, ⟨?_, χ, O, hh k, Metric.isOpen_ball, convex_ball _ _, hOt, hky, hz₀O, hxD, ?_, ?_⟩, ?_, ?_,
    ?_⟩
  · refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hDo.measurableSet
    exact hs.continuousOn.comp (χ.continuousOn.mono inter_subset_left) fun x hx => hx.2
  · exact hs.congr hψO
  · intro z hz
    rw [hp z hz]
    refine dbarC_congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with q hq
    rw [hψO q hq]
  · rw [hψD y hyD, ← hz₀, h0]
  · intro x hx
    obtain ⟨-, h2, -⟩ := Hx x hx
    have hxO := (hxD x hx).2
    rw [hψD x (hxD x hx)]
    refine (hbd _ hxO C' hC'.le fun q hq _ => (Hb k t ht q (hO3 hq) q (hO3 hq)).1).trans ?_
    calc 2 * C' * ‖χ x - z₀‖ ≤ 2 * C' * (C / M.L) := by gcongr
      _ = 2 * C' * C / M.L := by ring
      _ ≤ _ := by
          gcongr
          have : 0 ≤ 2 * C' * C ^ 2 := by positivity
          linarith
  · intro hzero x hx
    obtain ⟨-, h2, -⟩ := Hx x hx
    have hxO := (hxD x hx).2
    have hz : a.1 χ z₀ = 0 := TestVec.form_zero hzero (hh k) hky
    rw [hψD x (hxD x hx)]
    refine (hbd _ hxO (C' * ‖χ x - z₀‖) (by positivity) fun q hq hqx => ?_).trans ?_
    · have h3 := (Hb k t ht q (hO3 hq) z₀ (hO3 hz₀O)).2
      rw [← ha, hz, sub_zero] at h3
      exact h3.trans (by gcongr)
    · calc 2 * (C' * ‖χ x - z₀‖) * ‖χ x - z₀‖ = 2 * C' * ‖χ x - z₀‖ ^ 2 := by ring
        _ ≤ 2 * C' * (C / M.L) ^ 2 := by gcongr
        _ = 2 * C' * C ^ 2 / M.L ^ 2 := by ring
        _ ≤ _ := by
            gcongr
            have : 0 ≤ 2 * C' * C := by positivity
            linarith

end MagLine

end LaughlinBerry
