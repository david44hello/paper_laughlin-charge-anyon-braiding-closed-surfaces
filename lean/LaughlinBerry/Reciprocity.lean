-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.PointFamily
public import LaughlinBerry.Harmonic
public import LaughlinBerry.PinVec

@[expose] public section

/-!
# How the flux depends on the zero

If the zero `x` of the function `m` moves, the period coordinates `β` of its form change with the derivatives
`d β (aᵢ) = bᵢ` and `d β (bᵢ) = - aᵢ` at `x`, up to the differentials of functions on the surface.

Proof. Compare the function `m` for the zero `ζ = ζ₀ + v` with the one for `ζ₀`. With a cutoff `θ` around `ζ₀`
the function `M = 1 - θ v / (z - ζ₀)` moves the zero from `ζ₀` to `ζ`. So `G = m_ζ / (m_ζ₀ M)` is a smooth
function on the surface without zeros and poles, `|G - 1| ≤ C |v|`, and
`∂̄G = (2πi (b_ζ - b_ζ₀)⁰¹ - ∂̄M / M) G`. Pair this with a harmonic form `e`: by Stokes the term `∂̄G` drops out.
What remains is an integral in the plane, which Cauchy's formula evaluates to `e(v)`, up to `C |v|²`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

namespace Reciprocity

open HigherGenus Harmonic Solve

/-! ### Removable points -/

section Removable

theorem tendsto_punct {α β : Type} [TopologicalSpace α] [TopologicalSpace β] {χ : OpenPartialHomeomorph α β}
    {p : α} (hp : p ∈ χ.source) : Filter.Tendsto χ (𝓝[≠] p) (𝓝[≠] (χ p)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(χ.continuousAt hp).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (χ.open_source.mem_nhds hp)] with y hy hys h
  exact hy (χ.injOn hys hp h)

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

theorem neBot_punct (p : X) : (𝓝[≠] p).NeBot := by
  have h := tendsto_punct (χ := (chartAt ℂ p).symm) (mem_chart_target ℂ p)
  rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)] at h
  exact h.neBot

/-- Near every point the function agrees off the point with a smooth function. -/
def Reg (g : X → ℂ) : Prop := ∀ p, ∃ χ : OpenPartialHomeomorph X ℂ, HolChart χ ∧ p ∈ χ.source ∧
  ∃ u : ℂ → ℂ, ContDiffAt ℝ ∞ u (χ p) ∧ ∀ᶠ z in 𝓝[≠] (χ p), g (χ.symm z) = u z

/-- Such a function has a smooth version. -/
theorem Reg.exists_ext {g : X → ℂ} (hg : Reg g) :
    ∃ G : X → ℂ, SmoothC G ∧ ∀ p, ContinuousAt g p → G p = g p := by
  refine ⟨fun p => Filter.limUnder (𝓝[≠] p) g, ?_, fun p hp => ?_⟩
  · refine smoothC_of_local fun p => ?_
    obtain ⟨χ, hχ, hp, u, hu, he⟩ := hg p
    refine ⟨χ, hχ, hp, hu.congr_of_eventuallyEq ?_⟩
    have h1 : ∀ᶠ z in 𝓝 (χ p), ContDiffAt ℝ 1 u z :=
      (hu.of_le (m := 1) (by simp)).eventually (by simp)
    have h2 := (eventually_nhdsWithin_iff.1 he).eventually_nhds
    filter_upwards [h1, h2, χ.open_target.mem_nhds (χ.map_source hp)] with z hz1 hz2 hzt
    have h3 : ∀ᶠ w in 𝓝[≠] z, g (χ.symm w) = u w := by
      by_cases hzp : z = χ p
      · rw [hzp]; exact he
      · filter_upwards [nhdsWithin_le_nhds hz2, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzp)] with w hw hw'
          using hw hw'
    have h4 : Filter.Tendsto (fun w => g (χ.symm w)) (𝓝[≠] z) (𝓝 (u z)) :=
      (hz1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (h3.mono fun w hw => hw.symm)
    have h5 : Filter.Tendsto g (𝓝[≠] (χ.symm z)) (𝓝 (u z)) := by
      have h6 := tendsto_punct (χ := χ) (χ.map_target hzt)
      rw [χ.right_inv hzt] at h6
      refine (h4.comp h6).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (χ.open_source.mem_nhds (χ.map_target hzt))] with y hy
      simp [χ.left_inv hy]
    have := neBot_punct (χ.symm z)
    exact h5.limUnder_eq
  · have := neBot_punct p
    exact (hp.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

theorem smoothC_continuous [IsManifold 𝓘(ℂ) ω X] {G : X → ℂ} (hG : SmoothC G) : Continuous G :=
  continuous_of_forall_chart fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x,
    continuousOn_of_chart (hG _ (holChart_chartAt x)).continuousOn⟩

end Removable

/-! ### The local factor -/

section Factor

/-- The cutoff, as a function of the square of the radius. -/
def cut (ρ s : ℝ) : ℝ := Real.smoothTransition ((16 * ρ ^ 2 - s) / (7 * ρ ^ 2))

variable {ρ : ℝ}

theorem cut_contDiff (ρ : ℝ) : ContDiff ℝ ∞ (cut ρ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem cut_one (hρ : 0 < ρ) {s : ℝ} (h : s ≤ 9 * ρ ^ 2) : cut ρ s = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith)

theorem cut_zero {s : ℝ} (h : 16 * ρ ^ 2 ≤ s) : cut ρ s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

theorem cut_nonneg (s : ℝ) : 0 ≤ cut ρ s := Real.smoothTransition.nonneg _

theorem cut_le_one (s : ℝ) : cut ρ s ≤ 1 := Real.smoothTransition.le_one _

/-- The derivative of the cutoff. -/
def dcut (ρ s : ℝ) : ℝ := deriv (cut ρ) s

theorem deriv_cut_one (hρ : 0 < ρ) {s : ℝ} (h : s < 9 * ρ ^ 2) : dcut ρ s = 0 := by
  have h1 : cut ρ =ᶠ[𝓝 s] fun _ => 1 := by
    filter_upwards [isOpen_Iio.mem_nhds h] with t ht using cut_one hρ (le_of_lt ht)
  rw [dcut, h1.deriv_eq, deriv_const]

theorem deriv_cut_zero {s : ℝ} (h : 16 * ρ ^ 2 < s) : dcut ρ s = 0 := by
  have h1 : cut ρ =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds h] with t ht using cut_zero (le_of_lt ht)
  rw [dcut, h1.deriv_eq, deriv_const]

theorem deriv_cut_continuous (ρ : ℝ) : Continuous (dcut ρ) :=
  (cut_contDiff ρ).continuous_deriv (by simp)

theorem exists_deriv_bound (hρ : 0 < ρ) : ∃ B : ℝ, 0 < B ∧ ∀ s, |dcut ρ s| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 16 * ρ ^ 2)).exists_bound_of_continuousOn
    (deriv_cut_continuous ρ).continuousOn
  refine ⟨|B| + 1, by positivity, fun s => ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) (16 * ρ ^ 2)
  · have h1 := hB s hs
    rw [Real.norm_eq_abs] at h1
    linarith [le_abs_self B]
  · have h1 : dcut ρ s = 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with hs | hs
      · exact deriv_cut_one hρ (hs.trans (by positivity))
      · exact deriv_cut_zero hs
    rw [h1, abs_zero]
    positivity

/-- The radial weight. -/
def wgt (ρ s : ℝ) : ℝ := dcut ρ ((max s 0) ^ 2)

theorem wgt_norm (ρ : ℝ) (z : ℂ) : wgt ρ ‖z‖ = dcut ρ (‖z‖ ^ 2) := by
  rw [wgt, max_eq_left (norm_nonneg z)]

theorem wgt_continuous (ρ : ℝ) : Continuous (wgt ρ) :=
  (deriv_cut_continuous ρ).comp ((continuous_id.max continuous_const).pow 2)

theorem wgt_inner (hρ : 0 < ρ) {s : ℝ} (h : s ≤ 2 * ρ) : wgt ρ s = 0 := by
  refine deriv_cut_one hρ ?_
  have h1 : max s 0 ≤ 2 * ρ := max_le h (by positivity)
  have h2 : 0 ≤ max s 0 := le_max_right _ _
  nlinarith

theorem wgt_outer (hρ : 0 < ρ) {s : ℝ} (h : 9 / 2 * ρ ≤ s) : wgt ρ s = 0 := by
  refine deriv_cut_zero ?_
  have h1 : 9 / 2 * ρ ≤ max s 0 := h.trans (le_max_left _ _)
  nlinarith

theorem integral_wgt (hρ : 0 < ρ) : ∫ z : ℂ, (wgt ρ ‖z‖ : ℂ) = -Real.pi := by
  have hc : Continuous fun z : ℂ => (wgt ρ ‖z‖ : ℂ) :=
    continuous_ofReal.comp ((wgt_continuous ρ).comp continuous_norm)
  rw [Planar.integral_polar (r := 5 * ρ) hc fun z hz => by rw [wgt_outer hρ (by linarith), ofReal_zero]]
  have h1 : ∀ s ∈ Ioo (0 : ℝ) (5 * ρ), (s : ℂ) * ∫ θ in (-Real.pi)..Real.pi, (wgt ρ ‖(s : ℂ) * exp (θ * I)‖ : ℂ) =
      ((Real.pi * (dcut ρ (s ^ 2) * (2 * s)) : ℝ) : ℂ) := by
    intro s hs
    have h2 (θ : ℝ) : ‖(s : ℂ) * exp (θ * I)‖ = s := by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hs.1.le]
    simp only [h2]
    rw [intervalIntegral.integral_const, wgt, max_eq_left hs.1.le, real_smul]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_complex_ofReal, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity)]
  have h3 : ∀ s ∈ uIcc (0 : ℝ) (5 * ρ), HasDerivAt (fun s => cut ρ (s ^ 2)) (dcut ρ (s ^ 2) * (2 * s)) s := by
    intro s _
    have h4 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    exact (((cut_contDiff ρ).differentiable (by simp) _).hasDerivAt).comp s h4
  have h5 : Continuous fun s => dcut ρ (s ^ 2) * (2 * s) :=
    ((deriv_cut_continuous ρ).comp (continuous_pow 2)).mul (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h3 (h5.intervalIntegrable _ _),
    cut_zero (by nlinarith), cut_one hρ (by nlinarith [sq_nonneg ρ])]
  push_cast
  ring

/-- **Cauchy's formula**, averaged with the derivative of the cutoff. -/
theorem integral_wgt_mul (hρ : 0 < ρ) {ζ₀ : ℂ} {ε : ℂ → ℂ} (hε : DifferentiableOn ℂ ε (Metric.ball ζ₀ (5 * ρ))) :
    ∫ z : ℂ, (dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * ε z = -Real.pi * ε ζ₀ := by
  have h1 := PinVec.cauchy_radial (wgt_continuous ρ) (r₁ := 2 * ρ) (r₂ := 9 / 2 * ρ) (R' := 5 * ρ)
    (fun s hs => wgt_inner hρ hs) (fun s hs => wgt_outer hρ hs) (by linarith) (N := fun z => ε (z + ζ₀))
    (hε.comp (differentiableOn_id.add_const ζ₀) fun z hz => by
      rw [mem_ball_zero_iff] at hz
      change z + ζ₀ ∈ _
      rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]) (ζ := 0) (by rw [norm_zero]; positivity)
  rw [integral_wgt hρ, zero_add] at h1
  rw [← h1, ← integral_add_right_eq_self (fun z : ℂ => (dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * ε z) ζ₀]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [add_sub_cancel_right, sub_zero]
  rw [wgt_norm]
  by_cases hz : z = 0
  · have : dcut ρ (‖z‖ ^ 2) = 0 := by
      rw [← wgt_norm]
      exact wgt_inner hρ (by rw [hz, norm_zero]; positivity)
    rw [this, ofReal_zero, zero_mul, zero_mul]
  · rw [div_self hz, one_mul]

/-- The factor that moves a zero from `ζ₀` to `ζ₀ + v`. -/
def fac (ρ : ℝ) (ζ₀ v z : ℂ) : ℂ := 1 - (cut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * (v * (z - ζ₀)⁻¹)

variable {ζ₀ v z : ℂ}

theorem fac_inner (hρ : 0 < ρ) (hz : ‖z - ζ₀‖ ≤ 3 * ρ) (h0 : z ≠ ζ₀) :
    fac ρ ζ₀ v z = (z - (ζ₀ + v)) * (z - ζ₀)⁻¹ := by
  have h1 : z - ζ₀ ≠ 0 := sub_ne_zero.2 h0
  have h2 : ‖z - ζ₀‖ ^ 2 ≤ 9 * ρ ^ 2 := by nlinarith [norm_nonneg (z - ζ₀)]
  rw [fac, cut_one hρ h2, ofReal_one, one_mul]
  field_simp
  ring

theorem fac_outer (hρ : 0 < ρ) (hz : 4 * ρ ≤ ‖z - ζ₀‖) : fac ρ ζ₀ v z = 1 := by
  rw [fac, cut_zero (by nlinarith), ofReal_zero, zero_mul, sub_zero]

theorem norm_fac_sub_one (hρ : 0 < ρ) (hz : ρ ≤ ‖z - ζ₀‖) : ‖fac ρ ζ₀ v z - 1‖ ≤ ‖v‖ / ρ := by
  have h1 : fac ρ ζ₀ v z - 1 = -((cut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * (v * (z - ζ₀)⁻¹)) := by rw [fac]; ring
  rw [h1, norm_neg, norm_mul, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (cut_nonneg _), ← div_eq_mul_inv]
  calc cut ρ (‖z - ζ₀‖ ^ 2) * (‖v‖ / ‖z - ζ₀‖) ≤ 1 * (‖v‖ / ρ) := by
        gcongr
        exact cut_le_one _
    _ = _ := one_mul _

theorem fac_ne (hρ : 0 < ρ) (hv : ‖v‖ < ρ) (h0 : z ≠ ζ₀) (h1 : z ≠ ζ₀ + v) : fac ρ ζ₀ v z ≠ 0 := by
  rcases le_total ‖z - ζ₀‖ (3 * ρ) with h | h
  · rw [fac_inner hρ h h0]
    exact mul_ne_zero (sub_ne_zero.2 h1) (inv_ne_zero (sub_ne_zero.2 h0))
  · intro h2
    have h3 := norm_fac_sub_one (v := v) hρ (by linarith : ρ ≤ ‖z - ζ₀‖)
    rw [h2, zero_sub, norm_neg, norm_one, le_div_iff₀ hρ] at h3
    linarith

theorem cutC_contDiff (ρ : ℝ) (ζ₀ : ℂ) : ContDiff ℝ ∞ fun z : ℂ => cut ρ (‖z - ζ₀‖ ^ 2) :=
  (cut_contDiff ρ).comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)

theorem contDiffAt_inv_sub (h0 : z ≠ ζ₀) : ContDiffAt ℝ ∞ (fun w : ℂ => (w - ζ₀)⁻¹) z :=
  (contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.2 h0)

theorem contDiffAt_fac (h0 : z ≠ ζ₀) : ContDiffAt ℝ ∞ (fac ρ ζ₀ v) z :=
  contDiffAt_const.sub ((ofRealCLM.contDiff.comp (cutC_contDiff ρ ζ₀)).contDiffAt.mul
    (contDiffAt_const.mul (contDiffAt_inv_sub h0)))

theorem dbarC_cut (z : ℂ) : dbarC (fun w => (cut ρ (‖w - ζ₀‖ ^ 2) : ℂ)) z =
    (dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * (z - ζ₀) := by
  have h1 : DifferentiableAt ℝ (fun w : ℂ => ‖w - ζ₀‖ ^ 2) z :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ (n := 1)).differentiable one_ne_zero z
  rw [dbarC_comp_real (θ := cut ρ) (G := fun w => ‖w - ζ₀‖ ^ 2) ((cut_contDiff ρ).differentiable (by simp) _) h1]
  change (dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * _ = _
  congr 1
  have h2 : DifferentiableAt ℂ (fun w : ℂ => w - ζ₀) z := differentiableAt_id.sub_const ζ₀
  have h3 : DifferentiableAt ℝ (fun ζ : ℂ => ((‖ζ‖ ^ 2 : ℝ) : ℂ)) (z - ζ₀) :=
    ofRealCLM.differentiableAt.comp _ ((contDiff_id.norm_sq ℝ (n := 1)).differentiable one_ne_zero _)
  have h4 : deriv (fun w : ℂ => w - ζ₀) z = 1 := by simp
  rw [dbarC_comp_hol (F := fun ζ : ℂ => ((‖ζ‖ ^ 2 : ℝ) : ℂ)) (φ := fun w => w - ζ₀) h3 h2, h4, map_one, one_mul,
    Ranks.dbarC_normSq]

theorem dbarC_fac (h0 : z ≠ ζ₀) : dbarC (fac ρ ζ₀ v) z = -((dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * v) := by
  have h1 : DifferentiableAt ℝ (fun w => (cut ρ (‖w - ζ₀‖ ^ 2) : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z ((cutC_contDiff ρ ζ₀).differentiable (by simp) z)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => v * (w - ζ₀)⁻¹) z :=
    ((differentiableAt_id.sub_const ζ₀).inv (sub_ne_zero.2 h0)).const_mul v
  have h3 := h2.restrictScalars ℝ
  have h4 : fac ρ ζ₀ v = fun w => 1 - (cut ρ (‖w - ζ₀‖ ^ 2) : ℂ) * (v * (w - ζ₀)⁻¹) := rfl
  rw [h4, dbarC_sub (F := fun _ => (1 : ℂ)) (G := fun w => (cut ρ (‖w - ζ₀‖ ^ 2) : ℂ) * (v * (w - ζ₀)⁻¹))
    (differentiableAt_const _) (h1.mul h3), dbarC_const,
    dbarC_mul (F := fun w => (cut ρ (‖w - ζ₀‖ ^ 2) : ℂ)) (G := fun w => v * (w - ζ₀)⁻¹) h1 h3, dbarC_of_hol h2,
    dbarC_cut]
  have h5 : z - ζ₀ ≠ 0 := sub_ne_zero.2 h0
  field_simp
  ring

/-- The coefficient `∂̄M / M`. -/
def kap (ρ : ℝ) (ζ₀ v z : ℂ) : ℂ := -((dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * v) / fac ρ ζ₀ v z

theorem kap_inner (hρ : 0 < ρ) (hz : ‖z - ζ₀‖ < 3 * ρ) : kap ρ ζ₀ v z = 0 := by
  rw [kap, deriv_cut_one hρ (by nlinarith [norm_nonneg (z - ζ₀)]), ofReal_zero, zero_mul, neg_zero, zero_div]

theorem kap_outer (hρ : 0 < ρ) (hz : 4 * ρ < ‖z - ζ₀‖) : kap ρ ζ₀ v z = 0 := by
  rw [kap, deriv_cut_zero (by nlinarith), ofReal_zero, zero_mul, neg_zero, zero_div]

theorem ne_of_outer (hρ : 0 < ρ) (hv : ‖v‖ < ρ) (h : 3 * ρ ≤ ‖z - ζ₀‖) : z ≠ ζ₀ ∧ z ≠ ζ₀ + v := by
  constructor
  · rintro rfl
    rw [sub_self, norm_zero] at h
    linarith
  · rintro rfl
    rw [add_sub_cancel_left] at h
    linarith

theorem kap_continuousAt (hρ : 0 < ρ) (hv : ‖v‖ < ρ) (z : ℂ) : ContinuousAt (kap ρ ζ₀ v) z := by
  rcases lt_or_ge ‖z - ζ₀‖ (3 * ρ) with h | h
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    have h1 : ∀ᶠ w in 𝓝 z, ‖w - ζ₀‖ < 3 * ρ :=
      (continuous_id.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const h
    filter_upwards [h1] with w hw using (kap_inner hρ hw).symm
  · obtain ⟨h0, h1⟩ := ne_of_outer hρ hv h
    have h2 : ContinuousAt (fun w => -((dcut ρ (‖w - ζ₀‖ ^ 2) : ℂ) * v)) z := ?_
    · exact h2.div (contDiffAt_fac h0).continuousAt (fac_ne hρ hv h0 h1)
    exact ((continuous_ofReal.comp ((deriv_cut_continuous ρ).comp
      ((continuous_id.sub continuous_const).norm.pow 2))).mul continuous_const).neg.continuousAt

/-- The factor has a simple zero at `ζ₀ + v`, a simple pole at `ζ₀`, and no other zeros and poles. -/
theorem fac_local (hρ : 0 < ρ) (h0 : v ≠ 0) (hv : ‖v‖ < ρ) (z₁ : ℂ) : ∃ w : ℂ → ℂ, ContDiffAt ℝ ∞ w z₁ ∧ w z₁ ≠ 0 ∧
    ∀ᶠ z in 𝓝[≠] z₁, fac ρ ζ₀ v z =
      (z - z₁) ^ ((if z₁ = ζ₀ + v then 1 else 0 : ℤ) - (if z₁ = ζ₀ then 1 else 0)) * w z := by
  have hnear : ‖z₁ - ζ₀‖ < 3 * ρ → ∀ᶠ z in 𝓝 z₁, ‖z - ζ₀‖ < 3 * ρ := fun h =>
    (continuous_id.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const h
  by_cases h1 : z₁ = ζ₀ + v
  · have h2 : z₁ ≠ ζ₀ := fun h => h0 (by simpa [h] using h1.symm)
    refine ⟨fun z => (z - ζ₀)⁻¹, contDiffAt_inv_sub h2, inv_ne_zero (sub_ne_zero.2 h2), ?_⟩
    have h3 : ‖z₁ - ζ₀‖ < 3 * ρ := by rw [h1, add_sub_cancel_left]; linarith
    filter_upwards [nhdsWithin_le_nhds (hnear h3), nhdsWithin_le_nhds (isOpen_ne.mem_nhds h2)] with z hz hz'
    rw [fac_inner hρ hz.le hz', if_pos h1, if_neg h2, sub_zero, zpow_one, ← h1]
  · by_cases h2 : z₁ = ζ₀
    · refine ⟨fun z => z - (ζ₀ + v), contDiffAt_id.sub contDiffAt_const, sub_ne_zero.2 h1, ?_⟩
      have h3 : ‖z₁ - ζ₀‖ < 3 * ρ := by rw [h2, sub_self, norm_zero]; positivity
      filter_upwards [nhdsWithin_le_nhds (hnear h3), self_mem_nhdsWithin] with z hz hz'
      have hz'' : z ≠ ζ₀ := fun h => hz' (by rw [mem_singleton_iff, h, h2])
      rw [fac_inner hρ hz.le hz'', if_neg h1, if_pos h2, zero_sub, zpow_neg_one, h2, mul_comm]
    · refine ⟨fac ρ ζ₀ v, contDiffAt_fac h2, fac_ne hρ hv h2 h1, Filter.Eventually.of_forall fun z => ?_⟩
      rw [if_neg h1, if_neg h2, sub_zero, zpow_zero, one_mul]

end Factor

/-! ### The quotient -/

section Quotient

open Classical in
/-- The factor on the surface. -/
def facX {X : Type} [TopologicalSpace X] (χ : OpenPartialHomeomorph X ℂ) (ρ : ℝ) (ζ₀ v : ℂ) (y : X) : ℂ :=
  if y ∈ χ.source then fac ρ ζ₀ v (χ y) else 1

theorem facX_symm {X : Type} [TopologicalSpace X] {χ : OpenPartialHomeomorph X ℂ} {ρ : ℝ} {ζ₀ v z : ℂ}
    (hz : z ∈ χ.target) : facX χ ρ ζ₀ v (χ.symm z) = fac ρ ζ₀ v z := by
  rw [facX, if_pos (χ.map_target hz), χ.right_inv hz]

theorem facX_off {X : Type} [TopologicalSpace X] [T2Space X] {χ : OpenPartialHomeomorph X ℂ} {ρ : ℝ} {ζ₀ : ℂ}
    (v : ℂ) (hρ : 0 < ρ) (hball : Metric.closedBall ζ₀ (4 * ρ) ⊆ χ.target) {q : X}
    (hq : q ∉ χ.symm '' Metric.closedBall ζ₀ (4 * ρ)) : ∀ᶠ y in 𝓝 q, facX χ ρ ζ₀ v y = 1 := by
  have hc : IsClosed (χ.symm '' Metric.closedBall ζ₀ (4 * ρ)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (χ.continuousOn_symm.mono hball)).isClosed
  filter_upwards [hc.isOpen_compl.mem_nhds hq] with y hy
  unfold facX
  split_ifs with h
  · refine fac_outer hρ (le_of_lt (not_le.1 fun h1 => hy ⟨χ y, ?_, χ.left_inv h⟩))
    rwa [Metric.mem_closedBall, dist_eq_norm]
  · rfl

variable {R : RefSurface} {o : R.X} {r : R.X → ℝ}

/-- The closed form with the period coordinates `t`. -/
def bf (R : RefSurface) (t : Fin R.g ⊕ Fin R.g → ℝ) : closedForms R.X := ∑ l, t l • R.basis.e l

theorem bf_val (t : Fin R.g ⊕ Fin R.g → ℝ) (χ : OpenPartialHomeomorph R.X ℂ) (z : ℂ) :
    (bf R t).1 χ z = ∑ l, (t l : ℂ) * (R.basis.e l).1 χ z := by
  rw [bf, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => Complex.real_smul

theorem bf_sub_val (t s : Fin R.g ⊕ Fin R.g → ℝ) (χ : OpenPartialHomeomorph R.X ℂ) (z : ℂ) :
    (bf R (t - s)).1 χ z = (bf R t).1 χ z - (bf R s).1 χ z := by
  simp only [bf_val, Pi.sub_apply, ofReal_sub, sub_mul, Finset.sum_sub_distrib]

/-- The parameters `ζ₀` and `ζ₀ + v` lie in a small disc of the chart. -/
structure Near (p : PointFamily R o r) (ρ : ℝ) (ζ₀ v : ℂ) : Prop where
  pos : 0 < ρ
  ball : Metric.closedBall ζ₀ (5 * ρ) ⊆ p.χ.target
  ne : v ≠ 0
  lt : ‖v‖ < ρ

variable {p : PointFamily R o r} {ρ : ℝ} {ζ₀ v : ℂ}

theorem Near.sub (h : Near p ρ ζ₀ v) {s : ℝ} (hs : s ≤ 5 * ρ) : Metric.closedBall ζ₀ s ⊆ p.χ.target :=
  (Metric.closedBall_subset_closedBall hs).trans h.ball

theorem Near.mem₀ (h : Near p ρ ζ₀ v) : ζ₀ ∈ p.χ.target :=
  h.ball (Metric.mem_closedBall_self (by linarith [h.pos]))

theorem Near.mem (h : Near p ρ ζ₀ v) : ζ₀ + v ∈ p.χ.target :=
  h.ball (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith [h.pos, h.lt])

theorem cancel_aux {t a b c : ℂ} (ht : t ≠ 0) (i j k : ℤ) :
    t ^ (i - k) * a * (t ^ (j - k) * b * (t ^ (i - j) * c))⁻¹ = a * (b * c)⁻¹ := by
  have h1 : t ^ (i - k) = t ^ (j - k) * t ^ (i - j) := by rw [← zpow_add₀ ht]; congr 1; ring
  have h2 : t ^ (j - k) * t ^ (i - j) ≠ 0 := mul_ne_zero (zpow_ne_zero _ ht) (zpow_ne_zero _ ht)
  rw [h1, show t ^ (j - k) * b * (t ^ (i - j) * c) = t ^ (j - k) * t ^ (i - j) * (b * c) by ring, mul_inv,
    mul_mul_mul_comm, mul_inv_cancel₀ h2, one_mul]

theorem m_continuousAt {ζ : ℂ} (hζ : ζ ∈ p.χ.target) {y : R.X} (hy : y ≠ o) : ContinuousAt (p.m ζ) y :=
  Twist.continuousAt_of_chart (mem_chart_source ℂ y)
    ((p.div ζ hζ).1 _ (holChart_chartAt y) y (mem_chart_source ℂ y) hy).1.continuousAt

theorem symm_ne {ζ : ℂ} (hζ : ζ ∈ p.χ.target) {q : R.X} (hq : q ∈ p.χ.source) :
    p.χ q = ζ ↔ q = p.χ.symm ζ :=
  ⟨fun h1 => by rw [← h1, p.χ.left_inv hq], fun h1 => by rw [h1, p.χ.right_inv hζ]⟩

theorem facX_ne (h : Near p ρ ζ₀ v) {y : R.X} (h1 : y ≠ p.χ.symm (ζ₀ + v)) (h2 : y ≠ p.χ.symm ζ₀) :
    facX p.χ ρ ζ₀ v y ≠ 0 := by
  unfold facX
  split_ifs with hy
  · exact fac_ne h.pos h.lt (fun h3 => h2 ((symm_ne h.mem₀ hy).1 h3)) fun h3 => h1 ((symm_ne h.mem hy).1 h3)
  · exact one_ne_zero

theorem not_mem_image {q : R.X} (hq : q ∉ p.χ.source) {S : Set ℂ} (hS : S ⊆ p.χ.target) : q ∉ p.χ.symm '' S := by
  rintro ⟨w, hw, rfl⟩
  exact hq (p.χ.map_target (hS hw))

theorem facX_continuousAt (h : Near p ρ ζ₀ v) {y : R.X} (h2 : y ≠ p.χ.symm ζ₀) :
    ContinuousAt (facX p.χ ρ ζ₀ v) y := by
  by_cases hy : y ∈ p.χ.source
  · refine Twist.continuousAt_of_chart hy ?_
    refine (contDiffAt_fac (ρ := ρ) (v := v) fun h3 => h2 ((symm_ne h.mem₀ hy).1 h3)).continuousAt.congr ?_
    · filter_upwards [p.χ.open_target.mem_nhds (p.χ.map_source hy)] with z hz using (facX_symm hz).symm
  · refine (continuousAt_const (y := (1 : ℂ))).congr ?_
    have h3 := h.sub (s := 4 * ρ) (by linarith [h.pos])
    filter_upwards [facX_off v h.pos h3 (not_mem_image hy h3)] with z hz using hz.symm

/-- **The quotient** of the two functions and the factor is smooth. -/
theorem exists_quot (h : Near p ρ ζ₀ v) : ∃ G : R.X → ℂ, SmoothC G ∧
    ∀ y, y ≠ o → y ≠ p.χ.symm (ζ₀ + v) → y ≠ p.χ.symm ζ₀ →
      p.m (ζ₀ + v) y = G y * (p.m ζ₀ y * facX p.χ ρ ζ₀ v y) := by
  classical
  have hd := p.div _ h.mem
  have hd₀ := p.div _ h.mem₀
  let g : R.X → ℂ := fun y => p.m (ζ₀ + v) y * (p.m ζ₀ y * facX p.χ ρ ζ₀ v y)⁻¹
  have hreg : Reg g := by
    intro q
    by_cases hq : q ∈ p.χ.source
    · obtain ⟨u, u1, u2, u3⟩ := hd.2 p.χ p.hol q hq
      obtain ⟨u', w1, w2, w3⟩ := hd₀.2 p.χ p.hol q hq
      obtain ⟨w, f1, f2, f3⟩ := fac_local (ζ₀ := ζ₀) h.pos h.ne h.lt (p.χ q)
      refine ⟨p.χ, p.hol, hq, fun z => u z * (u' z * w z)⁻¹, u1.mul ((w1.mul f1).inv (mul_ne_zero w2 f2)), ?_⟩
      have e1 : (if p.χ q = ζ₀ + v then 1 else 0 : ℤ) = if q = p.χ.symm (ζ₀ + v) then 1 else 0 :=
        if_congr (symm_ne h.mem hq) rfl rfl
      have e2 : (if p.χ q = ζ₀ then 1 else 0 : ℤ) = if q = p.χ.symm ζ₀ then 1 else 0 :=
        if_congr (symm_ne h.mem₀ hq) rfl rfl
      have hT : ∀ᶠ z in 𝓝[≠] (p.χ q), z ∈ p.χ.target :=
        nhdsWithin_le_nhds (p.χ.open_target.mem_nhds (p.χ.map_source hq))
      filter_upwards [u3, w3, f3, hT, self_mem_nhdsWithin] with z h1 h2 h3 h4 h5
      simp only [g]
      rw [facX_symm h4, h1, h2, h3, e1, e2]
      exact cancel_aux (sub_ne_zero.2 h5) _ _ _
    · have hc := holChart_chartAt (X := R.X) q
      have hqs := mem_chart_source ℂ q
      obtain ⟨u, u1, u2, u3⟩ := hd.2 _ hc q hqs
      obtain ⟨u', w1, w2, w3⟩ := hd₀.2 _ hc q hqs
      refine ⟨_, hc, hqs, fun z => u z * (u' z * 1)⁻¹,
        u1.mul ((w1.mul contDiffAt_const).inv (mul_ne_zero w2 one_ne_zero)), ?_⟩
      have h3 := h.sub (s := 4 * ρ) (by linarith [h.pos])
      have h4 := facX_off v h.pos h3 (not_mem_image hq h3)
      have h5 : Filter.Tendsto (chartAt ℂ q).symm (𝓝 (chartAt ℂ q q)) (𝓝 q) := by
        have := (chartAt ℂ q).continuousAt_symm (mem_chart_target ℂ q)
        rwa [ContinuousAt, (chartAt ℂ q).left_inv hqs] at this
      have e1 : q ≠ p.χ.symm (ζ₀ + v) := fun h => hq (h ▸ p.χ.map_target (Near.mem ‹_›))
      have e2 : q ≠ p.χ.symm ζ₀ := fun h => hq (h ▸ p.χ.map_target (Near.mem₀ ‹_›))
      filter_upwards [u3, w3, nhdsWithin_le_nhds (h5.eventually h4), self_mem_nhdsWithin] with z h1 h2 h3 h6
      simp only [g]
      rw [h1, h2, h3, if_neg e1, if_neg e2]
      have h7 := cancel_aux (a := u z) (b := u' z) (c := 1) (sub_ne_zero.2 h6) 0 0 (if q = o then 1 else 0)
      rwa [sub_self, zpow_zero, one_mul] at h7
  obtain ⟨G, hG, hGg⟩ := hreg.exists_ext
  refine ⟨G, hG, fun y h1 h2 h3 => ?_⟩
  have h4 : p.m ζ₀ y ≠ 0 := (DivFun.value hd₀ (holChart_chartAt y) (mem_chart_source ℂ y) h1).2 h3
  have h5 := facX_ne h h2 h3
  have h6 : ContinuousAt g y := (m_continuousAt h.mem h1).mul
    (((m_continuousAt h.mem₀ h1).mul (facX_continuousAt h h3)).inv₀ (mul_ne_zero h4 h5))
  rw [hGg y h6]
  simp only [g]
  rw [inv_mul_cancel_right₀ (mul_ne_zero h4 h5)]

theorem ev_ne (z₁ a : ℂ) : ∀ᶠ z in 𝓝[≠] z₁, z ≠ a := by
  by_cases h : z₁ = a
  · rw [← h]; exact self_mem_nhdsWithin
  · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)

theorem pde_point {m m₀ N G : ℂ → ℂ} {z c c₀ k : ℂ} (hG : DifferentiableAt ℝ G z)
    (hm₀ : DifferentiableAt ℝ m₀ z) (hN : DifferentiableAt ℝ N z)
    (h : m =ᶠ[𝓝 z] fun w => G w * (m₀ w * N w)) (e : dbarC m z = c * m z) (e₀ : dbarC m₀ z = c₀ * m₀ z)
    (eN : dbarC N z = k * N z) (h0 : m₀ z ≠ 0) (hN0 : N z ≠ 0) : dbarC G z = (c - c₀ - k) * G z := by
  have h1 := dbarC_congr h
  rw [dbarC_mul (F := G) (G := fun w => m₀ w * N w) hG (hm₀.mul hN), dbarC_mul (F := m₀) (G := N) hm₀ hN, e, e₀, eN, h.eq_of_nhds] at h1
  refine mul_right_cancel₀ (mul_ne_zero h0 hN0) ?_
  linear_combination -h1

/-- The equation of the quotient, in any chart. -/
theorem quot_pde (h : Near p ρ ζ₀ v) {G : R.X → ℂ} (hG : SmoothC G)
    (hid : ∀ y, y ≠ o → y ≠ p.χ.symm (ζ₀ + v) → y ≠ p.χ.symm ζ₀ →
      p.m (ζ₀ + v) y = G y * (p.m ζ₀ y * facX p.χ ρ ζ₀ v y))
    {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {q : R.X} (hq : q ∈ χ.source) {N k : ℂ → ℂ}
    (hN : ∀ᶠ z in 𝓝 (χ q), facX p.χ ρ ζ₀ v (χ.symm z) = N z)
    (hNd : ∀ᶠ z in 𝓝[≠] (χ q), DifferentiableAt ℝ N z ∧ dbarC N z = k z * N z ∧ N z ≠ 0)
    (hk : ContinuousAt k (χ q)) :
    dbarC (fun w => G (χ.symm w)) (χ q) =
      (2 * Real.pi * I * (bf R (p.β (ζ₀ + v) - p.β ζ₀)).1 χ (χ q) - k (χ q)) * G q := by
  have hqt := χ.map_source hq
  have hev : (fun z => dbarC (fun w => G (χ.symm w)) z) =ᶠ[𝓝[≠] (χ q)]
      fun z => (2 * Real.pi * I * (bf R (p.β (ζ₀ + v) - p.β ζ₀)).1 χ z - k z) * G (χ.symm z) := by
    filter_upwards [DivFun.eventually_ne χ hq o, DivFun.eventually_ne χ hq (p.χ.symm (ζ₀ + v)),
      DivFun.eventually_ne χ hq (p.χ.symm ζ₀), hNd, nhdsWithin_le_nhds hN.eventually_nhds] with z h1 h2 h3 h4 h5
    have hz := h1.1
    have hzs := χ.map_target hz
    have hc := χ.symm.continuousAt hz
    have e1 := (p.div _ h.mem).1 χ hχ _ hzs h1.2
    have e2 := (p.div _ h.mem₀).1 χ hχ _ hzs h1.2
    rw [χ.right_inv hz] at e1 e2
    have h6 : (fun w => p.m (ζ₀ + v) (χ.symm w)) =ᶠ[𝓝 z] fun w => G (χ.symm w) * (p.m ζ₀ (χ.symm w) * N w) := by
      filter_upwards [hc.eventually_ne h1.2, hc.eventually_ne h2.2, hc.eventually_ne h3.2, h5] with w w1 w2 w3 w4
      rw [hid _ w1 w2 w3, w4]
    have h7 := pde_point (((hG χ hχ).contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp))
      (e2.1.differentiableAt (by simp)) h4.1 h6 e1.2 e2.2 h4.2.1
      ((DivFun.value (p.div _ h.mem₀) hχ hzs h1.2).2 h3.2) h4.2.2
    rw [h7, bf_sub_val]
    have e3 : (∑ l, p.β (ζ₀ + v) l • R.basis.e l) = bf R (p.β (ζ₀ + v)) := rfl
    have e4 : (∑ l, p.β ζ₀ l • R.basis.e l) = bf R (p.β ζ₀) := rfl
    rw [e3, e4]
    ring
  have c1 : ContinuousAt (dbarC fun w => G (χ.symm w)) (χ q) :=
    (contDiffOn_dbarC χ.open_target (hG χ hχ)).continuousOn.continuousAt (χ.open_target.mem_nhds hqt)
  have c2 : ContinuousAt (fun z => (2 * Real.pi * I * (bf R (p.β (ζ₀ + v) - p.β ζ₀)).1 χ z - k z) * G (χ.symm z))
      (χ q) :=
    ((continuousAt_const.mul (((bf R (p.β (ζ₀ + v) - p.β ζ₀)).2.1 χ hχ).continuousOn.continuousAt
      (χ.open_target.mem_nhds hqt))).sub hk).mul
      ((hG χ hχ).continuousOn.continuousAt (χ.open_target.mem_nhds hqt))
  have h8 := tendsto_nhds_unique_of_eventuallyEq (c1.tendsto.mono_left nhdsWithin_le_nhds)
    (c2.tendsto.mono_left nhdsWithin_le_nhds) hev
  rw [χ.left_inv hq] at h8
  exact h8

theorem quot_pde_in (h : Near p ρ ζ₀ v) {G : R.X → ℂ} (hG : SmoothC G)
    (hid : ∀ y, y ≠ o → y ≠ p.χ.symm (ζ₀ + v) → y ≠ p.χ.symm ζ₀ →
      p.m (ζ₀ + v) y = G y * (p.m ζ₀ y * facX p.χ ρ ζ₀ v y)) {z : ℂ} (hz : z ∈ p.χ.target) :
    dbarC (fun w => G (p.χ.symm w)) z =
      (2 * Real.pi * I * (bf R (p.β (ζ₀ + v) - p.β ζ₀)).1 p.χ z - kap ρ ζ₀ v z) * G (p.χ.symm z) := by
  have h1 := quot_pde h hG hid p.hol (p.χ.map_target hz) (N := fac ρ ζ₀ v) (k := kap ρ ζ₀ v)
    (by
      rw [p.χ.right_inv hz]
      filter_upwards [p.χ.open_target.mem_nhds hz] with w hw using facX_symm hw)
    (by
      filter_upwards [ev_ne _ ζ₀, ev_ne _ (ζ₀ + v)] with w h1 h2
      have h3 : fac ρ ζ₀ v w ≠ 0 := fac_ne h.pos h.lt h1 h2
      exact ⟨(contDiffAt_fac h1).differentiableAt (by simp), by rw [dbarC_fac h1, kap, div_mul_cancel₀ _ h3], h3⟩)
    (kap_continuousAt h.pos h.lt _)
  rwa [p.χ.right_inv hz] at h1

theorem quot_pde_off (h : Near p ρ ζ₀ v) {G : R.X → ℂ} (hG : SmoothC G)
    (hid : ∀ y, y ≠ o → y ≠ p.χ.symm (ζ₀ + v) → y ≠ p.χ.symm ζ₀ →
      p.m (ζ₀ + v) y = G y * (p.m ζ₀ y * facX p.χ ρ ζ₀ v y)) {q : R.X} (hq : q ∉ p.χ.source) :
    dbarC (fun w => G ((chartAt ℂ q).symm w)) (chartAt ℂ q q) =
      2 * Real.pi * I * (bf R (p.β (ζ₀ + v) - p.β ζ₀)).1 (chartAt ℂ q) (chartAt ℂ q q) * G q := by
  have hqs := mem_chart_source ℂ q
  have h3 := h.sub (s := 4 * ρ) (by linarith [h.pos])
  have h4 := facX_off v h.pos h3 (not_mem_image hq h3)
  have h5 : Filter.Tendsto (chartAt ℂ q).symm (𝓝 (chartAt ℂ q q)) (𝓝 q) := by
    have := (chartAt ℂ q).continuousAt_symm (mem_chart_target ℂ q)
    rwa [ContinuousAt, (chartAt ℂ q).left_inv hqs] at this
  have h1 := quot_pde h hG hid (holChart_chartAt q) hqs (N := fun _ => 1) (k := fun _ => 0) (h5.eventually h4)
    (Filter.Eventually.of_forall fun w => ⟨differentiableAt_const _, by rw [dbarC_const, zero_mul], one_ne_zero⟩)
    continuousAt_const
  rwa [sub_zero] at h1

end Quotient

/-! ### The quotient is close to one -/

section Estimate

variable {R : RefSurface} {o : R.X} {r : R.X → ℝ}

theorem weight_nonneg (hr : IsPoleWeight o r) (y : R.X) : 0 ≤ r y := by
  by_cases h : y = o
  · rw [h, hr.1]
  · exact (hr.2.1 y h).le

theorem weight_continuous (hr : IsPoleWeight o r) : Continuous r := by
  have h1 : r = fun y => √(r y ^ 2) := funext fun y => (Real.sqrt_sq (weight_nonneg hr y)).symm
  rw [h1]
  exact Real.continuous_sqrt.comp hr.2.2.1.continuous

/-- Off its zero the function times the weight is bounded from below. -/
theorem exists_lower (hr : IsPoleWeight o r) {b : closedForms R.X} {x : R.X} {m : R.X → ℂ} (h : IsDivFun o x b m)
    {K : Set R.X} (hK : IsCompact K) (hx : x ∉ K) : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, y ≠ o → c ≤ r y * ‖m y‖ := by
  classical
  refine hK.induction_on (p := fun s => ∃ c : ℝ, 0 < c ∧ ∀ y ∈ s, y ≠ o → c ≤ r y * ‖m y‖)
    ⟨1, one_pos, fun y hy => absurd hy (notMem_empty y)⟩ ?_ ?_ ?_
  · rintro s t hst ⟨c, hc, h1⟩
    exact ⟨c, hc, fun y hy => h1 y (hst hy)⟩
  · rintro s t ⟨c, hc, h1⟩ ⟨c', hc', h2⟩
    refine ⟨min c c', lt_min hc hc', fun y hy hyo => ?_⟩
    rcases hy with hy | hy
    · exact (min_le_left _ _).trans (h1 y hy hyo)
    · exact (min_le_right _ _).trans (h2 y hy hyo)
  · intro q hq
    have hqx : q ≠ x := fun h1 => hx (h1 ▸ hq)
    have hqs := mem_chart_source ℂ q
    have hc := holChart_chartAt (X := R.X) q
    have key : ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 q, y ≠ o → c ≤ r y * ‖m y‖ := by
      by_cases hqo : q = o
      · obtain ⟨u, u1, u2, u3⟩ := h.2 _ hc q hqs
        obtain ⟨C, hC, h1⟩ := hr.2.2.2 _ hc (hqo ▸ hqs)
        have hu : 0 < ‖u (chartAt ℂ q q)‖ := norm_pos_iff.2 u2
        have h2 : ∀ᶠ z in 𝓝 (chartAt ℂ q q), ‖u (chartAt ℂ q q)‖ / 2 < ‖u z‖ :=
          u1.continuousAt.norm.eventually_const_lt (half_lt_self hu)
        refine ⟨C⁻¹ * (‖u (chartAt ℂ q q)‖ / 2), by positivity, ?_⟩
        rw [eventually_nhdsWithin_iff] at u3
        have h3 := (chartAt ℂ q).continuousAt hqs
        have h1' : ∀ᶠ z in 𝓝 (chartAt ℂ q q), C⁻¹ * ‖z - chartAt ℂ q q‖ ≤ r ((chartAt ℂ q).symm z) := by
          have h4 := h1.mono fun z hz => hz.1
          rwa [← hqo] at h4
        filter_upwards [h3.eventually u3, h3.eventually h2, h3.eventually h1',
          (chartAt ℂ q).open_source.mem_nhds hqs] with y y1 y2 y3 y4 hyo
        have hne : chartAt ℂ q y ≠ chartAt ℂ q q := fun h4 => hyo (((chartAt ℂ q).injOn y4 hqs h4).trans hqo)
        have y5 := y1 hne
        rw [(chartAt ℂ q).left_inv y4] at y3 y5
        rw [y5, if_neg hqx, if_pos hqo, zero_sub, zpow_neg_one, norm_mul, norm_inv]
        have h5 : 0 < ‖chartAt ℂ q y - chartAt ℂ q q‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
        calc C⁻¹ * (‖u (chartAt ℂ q q)‖ / 2) ≤ C⁻¹ * ‖u (chartAt ℂ q y)‖ := by gcongr
          _ = C⁻¹ * ‖chartAt ℂ q y - chartAt ℂ q q‖ *
              (‖chartAt ℂ q y - chartAt ℂ q q‖⁻¹ * ‖u (chartAt ℂ q y)‖) := by field_simp
          _ ≤ _ := by gcongr
      · have h1 : m q ≠ 0 := (DivFun.value h hc hqs hqo).2 hqx
        have h2 : 0 < r q * ‖m q‖ := mul_pos (hr.2.1 q hqo) (norm_pos_iff.2 h1)
        have h3 : ContinuousAt m q := Twist.continuousAt_of_chart hqs (h.1 _ hc q hqs hqo).1.continuousAt
        refine ⟨r q * ‖m q‖ / 2, by positivity, ?_⟩
        filter_upwards [((weight_continuous hr).continuousAt.mul h3.norm).eventually_const_lt (half_lt_self h2)]
          with y hy _ using hy.le
    obtain ⟨c, hc0, h1⟩ := key
    exact ⟨{y | y ≠ o → c ≤ r y * ‖m y‖}, nhdsWithin_le_nhds h1, c, hc0, fun y hy => hy⟩

variable {p : PointFamily R o r} {ρ : ℝ} {ζ₀ v : ℂ}

theorem est_outer (hr : IsPoleWeight o r) (h : Near p ρ ζ₀ v) {G : R.X → ℂ} (hG : SmoothC G)
    (hid : ∀ y, y ≠ o → y ≠ p.χ.symm (ζ₀ + v) → y ≠ p.χ.symm ζ₀ →
      p.m (ζ₀ + v) y = G y * (p.m ζ₀ y * facX p.χ ρ ζ₀ v y)) (hhalf : ‖v‖ ≤ ρ / 2) {c D : ℝ} (hc : 0 < c)
    (hlow : ∀ y ∉ p.χ.symm '' Metric.ball ζ₀ ρ, y ≠ o → c ≤ r y * ‖p.m ζ₀ y‖)
    (hD : ‖p.n (ζ₀ + v) - p.n ζ₀‖ ≤ D) :
    ∀ y ∉ p.χ.symm '' Metric.closedBall ζ₀ ρ, ‖G y - 1‖ ≤ 2 * (D + ‖p.n ζ₀‖ * (‖v‖ / ρ)) / c := by
  have hρ := h.pos
  have hsub := h.sub (s := ρ) (by linarith)
  have main : ∀ y ∉ p.χ.symm '' Metric.closedBall ζ₀ ρ, y ≠ o →
      ‖G y - 1‖ ≤ 2 * (D + ‖p.n ζ₀‖ * (‖v‖ / ρ)) / c := by
    intro y hy hyo
    have hy' : y ∉ p.χ.symm '' Metric.ball ζ₀ ρ := fun h1 => hy (image_mono Metric.ball_subset_closedBall h1)
    have h1 : y ≠ p.χ.symm (ζ₀ + v) := fun h2 => hy ⟨_, by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact h.lt.le, h2.symm⟩
    have h2 : y ≠ p.χ.symm ζ₀ := fun h3 => hy ⟨_, Metric.mem_closedBall_self hρ.le, h3.symm⟩
    have h3 := hid y hyo h1 h2
    have e1 := p.n_eq _ h.mem y hyo
    have e2 := p.n_eq _ h.mem₀ y hyo
    set M := facX p.χ ρ ζ₀ v y with hM
    have h4 : ‖M - 1‖ ≤ ‖v‖ / ρ := by
      rw [hM]
      unfold facX
      split_ifs with hs
      · refine norm_fac_sub_one hρ (le_of_lt (not_le.1 fun h5 => hy ⟨_, ?_, p.χ.left_inv hs⟩))
        rwa [Metric.mem_closedBall, dist_eq_norm]
      · rw [sub_self, norm_zero]; positivity
    have h5 : ‖v‖ / ρ ≤ 1 / 2 := by rw [div_le_iff₀ hρ]; linarith
    have h6 : 1 / 2 ≤ ‖M‖ := by
      have h7 := norm_sub_norm_le (1 : ℂ) (1 - M)
      rw [sub_sub_cancel, norm_one, norm_sub_rev] at h7
      linarith
    have h7 : c ≤ ‖p.n ζ₀ y‖ := by
      rw [e2, norm_mul, norm_real, Real.norm_of_nonneg (weight_nonneg hr y)]
      exact hlow y hy' hyo
    have h8 : (G y - 1) * (p.n ζ₀ y * M) = (p.n (ζ₀ + v) y - p.n ζ₀ y) - p.n ζ₀ y * (M - 1) := by
      rw [e1, e2, h3]; ring
    have h9 : ‖p.n (ζ₀ + v) y - p.n ζ₀ y‖ ≤ D := by
      have h10 := lp.norm_apply_le_norm ENNReal.top_ne_zero (p.n (ζ₀ + v) - p.n ζ₀) y
      rw [lp.coeFn_sub, Pi.sub_apply] at h10
      exact h10.trans hD
    have h10 : ‖p.n ζ₀ y‖ ≤ ‖p.n ζ₀‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (p.n ζ₀) y
    have h11 : ‖G y - 1‖ * (‖p.n ζ₀ y‖ * ‖M‖) ≤ D + ‖p.n ζ₀‖ * (‖v‖ / ρ) := by
      rw [← norm_mul, ← norm_mul, h8]
      refine (norm_sub_le _ _).trans (add_le_add h9 ?_)
      rw [norm_mul]
      gcongr
    have h12 : ‖G y - 1‖ * (c * (1 / 2)) ≤ ‖G y - 1‖ * (‖p.n ζ₀ y‖ * ‖M‖) := by gcongr
    rw [le_div_iff₀ hc]
    linarith
  intro y hy
  by_cases hyo : y = o
  · subst hyo
    have hcl : IsClosed (p.χ.symm '' Metric.closedBall ζ₀ ρ) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (p.χ.continuousOn_symm.mono hsub)).isClosed
    have := neBot_punct y
    have h1 : Filter.Tendsto (fun q => ‖G q - 1‖) (𝓝[≠] y) (𝓝 ‖G y - 1‖) :=
      (((smoothC_continuous hG).sub continuous_const).norm.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h1 ?_
    filter_upwards [nhdsWithin_le_nhds (hcl.isOpen_compl.mem_nhds hy), self_mem_nhdsWithin] with q hq hq'
      using main q hq hq'
  · exact main y hy hyo

theorem norm_e_sub_one (t : ℝ) : ‖Twist.e t - 1‖ ≤ 2 * Real.pi * |t| := by
  have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * t)
  rw [mul_comm I] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]

/-- The maximum principle in the inner disc. -/
theorem est_inner (h : Near p ρ ζ₀ v) {G : R.X → ℂ} (hG : SmoothC G)
    (hid : ∀ y, y ≠ o → y ≠ p.χ.symm (ζ₀ + v) → y ≠ p.χ.symm ζ₀ →
      p.m (ζ₀ + v) y = G y * (p.m ζ₀ y * facX p.χ ρ ζ₀ v y)) {ψ : ℂ → ℝ} {A E : ℝ}
    (hψ : ∀ z ∈ Metric.ball ζ₀ (5 * ρ), DifferentiableAt ℝ ψ z)
    (hψd : ∀ z ∈ Metric.ball ζ₀ (5 * ρ), dbarC (fun w => (ψ w : ℂ)) z = (bf R (p.β (ζ₀ + v) - p.β ζ₀)).1 p.χ z)
    (hψb : ∀ z ∈ Metric.closedBall ζ₀ (2 * ρ), |ψ z| ≤ E)
    (hA : ∀ y ∉ p.χ.symm '' Metric.closedBall ζ₀ ρ, ‖G y - 1‖ ≤ A) :
    ∀ z ∈ Metric.closedBall ζ₀ (2 * ρ), ‖G (p.χ.symm z) - 1‖ ≤ A + 4 * Real.pi * E := by
  have hρ := h.pos
  let H : ℂ → ℂ := fun z => G (p.χ.symm z) * Twist.e (-ψ z)
  have hsub5 : Metric.ball ζ₀ (3 * ρ) ⊆ Metric.ball ζ₀ (5 * ρ) := Metric.ball_subset_ball (by linarith)
  have hT : Metric.ball ζ₀ (5 * ρ) ⊆ p.χ.target := Metric.ball_subset_closedBall.trans h.ball
  have hH : DifferentiableOn ℂ H (Metric.ball ζ₀ (3 * ρ)) := by
    intro z hz
    have hz5 := hsub5 hz
    have hzt := hT hz5
    have h1 : DifferentiableAt ℝ (fun w => G (p.χ.symm w)) z :=
      ((hG p.χ p.hol).contDiffAt (p.χ.open_target.mem_nhds hzt)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun w => -ψ w) z := (hψ z hz5).neg
    have h3 : DifferentiableAt ℝ (fun w => Twist.e (-ψ w)) z :=
      DifferentiableAt.comp (g := Twist.e) z (Twist.contDiff_e.differentiable (by simp) _) h2
    refine (hol_of_dbarC (h1.mul h3) ?_).differentiableWithinAt
    have h4 : dbarC (fun w => ((-ψ w : ℝ) : ℂ)) z = -(bf R (p.β (ζ₀ + v) - p.β ζ₀)).1 p.χ z := by
      have h5 : (fun w => ((-ψ w : ℝ) : ℂ)) = fun w => (-1 : ℂ) * (ψ w : ℂ) := by funext w; push_cast; ring
      have h6 : DifferentiableAt ℝ (fun w => (ψ w : ℂ)) z := ofRealCLM.differentiableAt.comp z (hψ z hz5)
      rw [h5, dbarC_mul (differentiableAt_const _) h6, dbarC_const, hψd z hz5]
      ring
    have h7 : kap ρ ζ₀ v z = 0 := kap_inner hρ (by rwa [Metric.mem_ball, dist_eq_norm] at hz)
    change dbarC (fun w => G (p.χ.symm w) * Twist.e (-ψ w)) z = 0
    rw [dbarC_mul h1 h3, quot_pde_in h hG hid hzt, Twist.dbarC_e h2, h4, h7]
    ring
  have hsub : Metric.closedBall ζ₀ (2 * ρ) ⊆ Metric.ball ζ₀ (3 * ρ) := Metric.closedBall_subset_ball (by linarith)
  have hE : 0 ≤ E := (abs_nonneg _).trans (hψb ζ₀ (Metric.mem_closedBall_self (by positivity)))
  have hsphere : ∀ z ∈ frontier (Metric.ball ζ₀ (2 * ρ)), ‖H z - 1‖ ≤ A + 2 * Real.pi * E := by
    intro z hz
    rw [frontier_ball _ (by positivity)] at hz
    have hzc := Metric.sphere_subset_closedBall hz
    have hzt := hT (hsub5 (hsub hzc))
    have h1 : p.χ.symm z ∉ p.χ.symm '' Metric.closedBall ζ₀ ρ := by
      rintro ⟨w, hw, hwz⟩
      have h2 : w = z := by
        rw [← p.χ.right_inv hzt, ← hwz, p.χ.right_inv (h.sub (by linarith) hw)]
      rw [h2, Metric.mem_closedBall, Metric.mem_sphere.1 hz] at hw
      linarith
    have h3 : H z - 1 = (G (p.χ.symm z) - 1) * Twist.e (-ψ z) + (Twist.e (-ψ z) - 1) := by
      simp only [H]; ring
    rw [h3]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Twist.norm_e, mul_one]
      exact hA _ h1
    · refine (norm_e_sub_one _).trans ?_
      rw [abs_neg]
      gcongr
      exact hψb z hzc
  intro z hz
  have h1 : ‖H z - 1‖ ≤ A + 2 * Real.pi * E := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => H z - 1) Metric.isBounded_ball
      (DifferentiableOn.diffContOnCl ?_) hsphere ?_
    · rw [closure_ball _ (by positivity : 2 * ρ ≠ 0)]
      exact (hH.mono hsub).sub_const 1
    · rwa [closure_ball _ (by positivity : 2 * ρ ≠ 0)]
  have h2 : G (p.χ.symm z) - 1 = (H z - 1) * Twist.e (ψ z) + (Twist.e (ψ z) - 1) := by
    have h3 := Twist.e_neg_mul (ψ z)
    simp only [H]
    linear_combination (-G (p.χ.symm z)) * h3
  rw [h2]
  have h4 := norm_add_le ((H z - 1) * Twist.e (ψ z)) (Twist.e (ψ z) - 1)
  rw [norm_mul, Twist.norm_e, mul_one] at h4
  have h5 := norm_e_sub_one (ψ z)
  have h6 : 2 * Real.pi * |ψ z| ≤ 2 * Real.pi * E := by gcongr; exact hψb z hz
  linarith

/-- **The quotient is close to one**, uniformly on the surface. -/
theorem exists_near (hr : IsPoleWeight o r) (p : PointFamily R o r) {ζ₀ : ℂ} (h₀ : ζ₀ ∈ p.χ.target) :
    ∃ ρ C δ : ℝ, 0 < ρ ∧ 0 < C ∧ 0 < δ ∧ δ ≤ ρ / 2 ∧ Metric.closedBall ζ₀ (5 * ρ) ⊆ p.χ.target ∧
      ∀ v : ℂ, v ≠ 0 → ‖v‖ < δ → ‖p.β (ζ₀ + v) - p.β ζ₀‖ ≤ C * ‖v‖ ∧ ∃ G : R.X → ℂ, SmoothC G ∧
        (∀ y, y ≠ o → y ≠ p.χ.symm (ζ₀ + v) → y ≠ p.χ.symm ζ₀ →
          p.m (ζ₀ + v) y = G y * (p.m ζ₀ y * facX p.χ ρ ζ₀ v y)) ∧ ∀ y, ‖G y - 1‖ ≤ C * ‖v‖ := by
  obtain ⟨ρ', hρ', hb'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (p.χ.open_target.mem_nhds h₀)
  set ρ := ρ' / 5 with hρdef
  have hρ : 0 < ρ := by positivity
  have hb : Metric.closedBall ζ₀ (5 * ρ) ⊆ p.χ.target := by rwa [hρdef, mul_div_cancel₀ _ (by norm_num : (5 : ℝ) ≠ 0)]
  have hbo : Metric.ball ζ₀ (5 * ρ) ⊆ p.χ.target := Metric.ball_subset_closedBall.trans hb
  choose ψ hψ0 hψs hψd using fun l => LineData.exists_primitive (R.basis.e l) p.hol (r := 5 * ρ) (by positivity) hbo
  have hψa : ∀ l, ∀ z ∈ Metric.ball ζ₀ (5 * ρ), DifferentiableAt ℝ (ψ l) z := fun l z hz =>
    ((hψs l).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  choose P hP using fun l => (isCompact_closedBall ζ₀ (2 * ρ)).exists_bound_of_continuousOn
    ((hψs l).continuousOn.mono (Metric.closedBall_subset_ball (by linarith)))
  have big : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F}, ContDiffOn ℝ ∞ f p.χ.target →
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ v : ℂ, ‖v‖ < δ → ‖f (ζ₀ + v) - f ζ₀‖ ≤ C * ‖v‖ := by
    intro F _ _ f hf
    obtain ⟨C, hC, h1⟩ := ((hf.contDiffAt (p.χ.open_target.mem_nhds h₀)).differentiableAt
      (by simp)).isBigO_sub.exists_pos
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1.bound
    refine ⟨C, δ, hC, hδ, fun v hv => ?_⟩
    have h3 := h2 (y := ζ₀ + v) (by rwa [dist_eq_norm, add_sub_cancel_left])
    rwa [add_sub_cancel_left] at h3
  obtain ⟨Cβ, δβ, hCβ, hδβ, hβ⟩ := big p.β_smooth
  obtain ⟨Cn, δn, hCn, hδn, hn⟩ := big p.n_smooth
  have hopen : IsOpen (p.χ.symm '' Metric.ball ζ₀ ρ) :=
    p.χ.symm.isOpen_image_of_subset_source Metric.isOpen_ball ((Metric.ball_subset_ball (by linarith)).trans hbo)
  obtain ⟨c, hc, hlow⟩ := exists_lower hr (p.div ζ₀ h₀) (K := (p.χ.symm '' Metric.ball ζ₀ ρ)ᶜ)
    hopen.isClosed_compl.isCompact fun h1 => h1 ⟨ζ₀, Metric.mem_ball_self hρ, rfl⟩
  set S := ∑ l, |P l| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => abs_nonneg _
  set C₁ := 2 * (Cn + ‖p.n ζ₀‖ / ρ) / c with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨ρ, C₁ + 4 * Real.pi * (Cβ * S) + Cβ, min (ρ / 2) (min δβ δn), hρ, by positivity,
    lt_min (by positivity) (lt_min hδβ hδn), min_le_left _ _, hb, fun v hv0 hv => ?_⟩
  have hv1 : ‖v‖ < ρ / 2 := hv.trans_le (min_le_left _ _)
  have hv2 := hβ v (hv.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hv3 := hn v (hv.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have h : Near p ρ ζ₀ v := ⟨hρ, hb, hv0, by linarith⟩
  have hv' : 0 ≤ ‖v‖ := norm_nonneg v
  obtain ⟨G, hG, hid⟩ := exists_quot h
  have h1 : ∀ y ∉ p.χ.symm '' Metric.closedBall ζ₀ ρ, ‖G y - 1‖ ≤ C₁ * ‖v‖ := by
    intro y hy
    refine (est_outer hr h hG hid hv1.le hc (fun y hy hyo => hlow y hy hyo) hv3 y hy).trans (le_of_eq ?_)
    rw [hC₁]
    field_simp
  let Ψ : ℂ → ℝ := fun z => ∑ l, (p.β (ζ₀ + v) - p.β ζ₀) l * ψ l z
  have h2 : ∀ z ∈ Metric.ball ζ₀ (5 * ρ), HasFDerivAt Ψ
      (∑ l, (p.β (ζ₀ + v) - p.β ζ₀) l • fderiv ℝ (ψ l) z) z := fun z hz =>
    HasFDerivAt.fun_sum fun l _ => (hψa l z hz).hasFDerivAt.const_mul _
  have h3 : ∀ z ∈ Metric.ball ζ₀ (5 * ρ),
      dbarC (fun w => (Ψ w : ℂ)) z = (bf R (p.β (ζ₀ + v) - p.β ζ₀)).1 p.χ z := by
    intro z hz
    have e1 : HasFDerivAt (fun w => (Ψ w : ℂ)) (ofRealCLM.comp
        (∑ l, (p.β (ζ₀ + v) - p.β ζ₀) l • fderiv ℝ (ψ l) z)) z := ofRealCLM.hasFDerivAt.comp z (h2 z hz)
    have e2 : ∀ l, (R.basis.e l).1 p.χ z = 1 / 2 * ((fderiv ℝ (ψ l) z 1 : ℂ) + I * (fderiv ℝ (ψ l) z I : ℂ)) := by
      intro l
      have e3 : HasFDerivAt (fun w => (ψ l w : ℂ)) (ofRealCLM.comp (fderiv ℝ (ψ l) z)) z :=
        ofRealCLM.hasFDerivAt.comp z (hψa l z hz).hasFDerivAt
      rw [hψd l z hz, dbarC, e3.fderiv]
      rfl
    rw [dbarC, e1.fderiv, bf_val]
    simp only [e2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply, smul_apply, smul_eq_mul,
      ofRealCLM_apply, ofReal_sum, ofReal_mul]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h4 : ∀ z ∈ Metric.closedBall ζ₀ (2 * ρ), |Ψ z| ≤ Cβ * ‖v‖ * S := by
    intro z hz
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [abs_mul]
    refine mul_le_mul ?_ ((hP l z hz).trans (le_abs_self _)) (abs_nonneg _) (by positivity)
    exact (norm_le_pi_norm (p.β (ζ₀ + v) - p.β ζ₀) l).trans hv2
  have h5 := est_inner h hG hid (fun z hz => (h2 z hz).differentiableAt) h3 h4 h1
  have hπ := Real.pi_pos
  refine ⟨hv2.trans ?_, G, hG, hid, fun y => ?_⟩
  · gcongr
    have : 0 ≤ 4 * Real.pi * (Cβ * S) := by positivity
    linarith
  · by_cases hy : y ∈ p.χ.symm '' Metric.closedBall ζ₀ ρ
    · obtain ⟨z, hz, rfl⟩ := hy
      refine (h5 z (Metric.closedBall_subset_closedBall (by linarith) hz)).trans ?_
      nlinarith [mul_nonneg hCβ.le hv']
    · refine (h1 y hy).trans ?_
      gcongr
      have : 0 ≤ 4 * Real.pi * (Cβ * S) := by positivity
      linarith

end Estimate

/-! ### The integral over the surface -/

section Core

theorem dbarC_conj {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z) :
    dbarC (fun ζ => conj (F ζ)) z = conj (dC F z) := by
  have h1 : fderiv ℝ (fun ζ => conj (F ζ)) z = (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ F z) :=
    ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hF.hasFDerivAt).fderiv
  simp only [dC, dbarC, h1, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_mul,
    map_sub, conj_I, map_div₀, map_one, map_ofNat]
  ring

section Star

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The conjugate form of a harmonic form is closed. -/
def star (e : closedForms X) (he : ∀ χ, HolChart χ → ∀ z ∈ χ.target, dC (e.1 χ) z = 0) : closedForms X :=
  ⟨fun χ z => I * e.1 χ z, by
    refine ⟨fun χ hχ => contDiffOn_const.mul (e.2.1 χ hχ), fun χ χ' hχ hχ' x hx => ?_, fun χ hχ z hz => ?_⟩
    · change I * e.1 χ (χ x) = I * e.1 χ' (χ' x) * _
      rw [e.2.2.1 χ χ' hχ hχ' x hx, mul_assoc]
    · have h1 : dC (fun ζ => I * e.1 χ ζ) z = 0 := by
        have h2 : dC (fun _ : ℂ => I) z = 0 := by simp [dC]
        rw [dC_mul (F := fun _ => I) (G := e.1 χ) (differentiableAt_const _) (form_differentiableAt e hχ hz),
          he χ hχ z hz, h2]
        ring
      change (dC (fun ζ => I * e.1 χ ζ) z).im = 0
      rw [h1, zero_im]⟩

theorem wedge_star (h : SurfMetric X) (a e : closedForms X)
    (he : ∀ χ, HolChart χ → ∀ z ∈ χ.target, dC (e.1 χ) z = 0) (x : X) : wedge h a (star e he) x = ip h a e x := by
  have h1 : (star e he).1 (chartAt ℂ x) (chartAt ℂ x x) = I * e.1 (chartAt ℂ x) (chartAt ℂ x x) := rfl
  rw [wedge, ip, h1, ← mul_assoc, mul_comm _ I, mul_assoc, I_mul_im]

variable {G : X → ℂ}

theorem smooth_re (hG : SmoothC G) : SmoothFun fun y => (G y).re := fun χ hχ =>
  reCLM.contDiff.comp_contDiffOn (hG χ hχ)

theorem smooth_im (hG : SmoothC G) : SmoothFun fun y => (G y).im := fun χ hχ =>
  imCLM.contDiff.comp_contDiffOn (hG χ hχ)

theorem dbarC_split (hG : SmoothC G) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {z : ℂ}
    (hz : z ∈ χ.target) : dbarC (fun w => G (χ.symm w)) z =
      (dForm (smooth_re hG)).1 χ z + I * (dForm (smooth_im hG)).1 χ z := by
  have h1 := differentiableAt_coe (smooth_re hG) hχ hz
  have h2 := differentiableAt_coe (smooth_im hG) hχ hz
  have h3 : (fun w => G (χ.symm w)) = fun w => ((G (χ.symm w)).re : ℂ) + I * ((G (χ.symm w)).im : ℂ) := by
    funext w
    rw [mul_comm]
    exact (re_add_im _).symm
  rw [h3, dbarC_add (F := fun w => ((G (χ.symm w)).re : ℂ)) (G := fun w => I * ((G (χ.symm w)).im : ℂ)) h1
    (h2.const_mul I), dbarC_mul (F := fun _ => I) (G := fun w => ((G (χ.symm w)).im : ℂ)) (differentiableAt_const _) h2,
    dbarC_const, zero_mul, zero_add]
  rfl

end Star

variable {R : RefSurface} {o : R.X} {r : R.X → ℝ}

/-- The integrand after Stokes. -/
def err (b e : closedForms R.X) {G : R.X → ℂ} (hG : SmoothC G) (x : R.X) : ℝ :=
  2 * Real.pi * wedge R.h b e x - ip R.h (dForm (smooth_re hG)) e x - wedge R.h (dForm (smooth_im hG)) e x

theorem err_chart (b e : closedForms R.X) {G : R.X → ℂ} (hG : SmoothC G) {χ : OpenPartialHomeomorph R.X ℂ}
    (hχ : HolChart χ) {x : R.X} (hx : x ∈ χ.source) : err b e hG x =
      4 * (conj (2 * Real.pi * I * b.1 χ (χ x) - dbarC (fun w => G (χ.symm w)) (χ x)) * e.1 χ (χ x)).re /
        R.h.dens χ (χ x) := by
  rw [err, HigherGenus.wedge_chart R.h hχ hx, HigherGenus.wedge_chart R.h hχ hx, ip_chart R.h hχ hx,
    dbarC_split hG hχ (χ.map_source hx)]
  set a := b.1 χ (χ x)
  set u := (dForm (smooth_re hG)).1 χ (χ x)
  set w := (dForm (smooth_im hG)).1 χ (χ x)
  set c := e.1 χ (χ x)
  have h1 : (conj (2 * Real.pi * I * a - (u + I * w)) * c).re =
      2 * Real.pi * (conj a * c).im - (conj u * c).re - (conj w * c).im := by
    simp only [map_sub, map_add, map_mul, conj_I, conj_ofReal, map_ofNat, mul_re, mul_im, sub_re, sub_im, add_re,
      add_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im, conj_re, conj_im, re_ofNat, im_ofNat]
    ring
  rw [h1]
  ring

theorem err_continuous (b e : closedForms R.X) {G : R.X → ℂ} (hG : SmoothC G) : Continuous (err b e hG) :=
  ((continuous_const.mul (wedge_continuous R.h b e)).sub (ip_continuous R.h _ e)).sub (wedge_continuous R.h _ e)

theorem integral_err (b e : closedForms R.X) (he : ∀ χ, HolChart χ → ∀ z ∈ χ.target, dC (e.1 χ) z = 0)
    {G : R.X → ℂ} (hG : SmoothC G) : ∫ x, err b e hG x ∂R.area = 2 * Real.pi * pairing R.h R.area b e := by
  have h1 := pairing_exact R (dForm_isDiff (smooth_re hG)) (star e he)
  have h2 := pairing_exact R (dForm_isDiff (smooth_im hG)) e
  have i1 := wedge_integrable R b e
  have i2 := wedge_integrable R (dForm (smooth_re hG)) (star e he)
  have i3 := wedge_integrable R (dForm (smooth_im hG)) e
  have h3 : ∀ x, err b e hG x = 2 * Real.pi * wedge R.h b e x - wedge R.h (dForm (smooth_re hG)) (star e he) x -
      wedge R.h (dForm (smooth_im hG)) e x := fun x => by rw [err, wedge_star]
  have e1 : ∫ x, (2 * Real.pi * wedge R.h b e x - wedge R.h (dForm (smooth_re hG)) (star e he) x -
      wedge R.h (dForm (smooth_im hG)) e x) ∂R.area = ∫ x, (2 * Real.pi * wedge R.h b e x -
      wedge R.h (dForm (smooth_re hG)) (star e he) x) ∂R.area - ∫ x, wedge R.h (dForm (smooth_im hG)) e x ∂R.area :=
    integral_sub ((i1.const_mul _).sub i2) i3
  have e2 : ∫ x, (2 * Real.pi * wedge R.h b e x - wedge R.h (dForm (smooth_re hG)) (star e he) x) ∂R.area =
      ∫ x, 2 * Real.pi * wedge R.h b e x ∂R.area - ∫ x, wedge R.h (dForm (smooth_re hG)) (star e he) x ∂R.area :=
    integral_sub (i1.const_mul _) i2
  rw [integral_congr_ae (Filter.Eventually.of_forall h3), e1, e2, integral_const_mul]
  change 2 * Real.pi * pairing R.h R.area b e - pairing R.h R.area _ _ - pairing R.h R.area _ _ = _
  rw [h1, h2, sub_zero, sub_zero]

/-- The coefficient of the main term. -/
def kap₀ (ρ : ℝ) (ζ₀ v z : ℂ) : ℂ := -((dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * v)

theorem kap₀_outer {ρ : ℝ} (hρ : 0 < ρ) {ζ₀ v z : ℂ} (hz : 4 * ρ < ‖z - ζ₀‖) : kap₀ ρ ζ₀ v z = 0 := by
  rw [kap₀, deriv_cut_zero (by nlinarith), ofReal_zero, zero_mul, neg_zero]

theorem kap_est {ρ B : ℝ} (hρ : 0 < ρ) (hB0 : 0 < B) (hB : ∀ s, |dcut ρ s| ≤ B) {ζ₀ v : ℂ} (hv : ‖v‖ ≤ ρ / 2)
    (z : ℂ) : ‖kap ρ ζ₀ v z‖ ≤ 2 * B * ‖v‖ ∧ ‖kap ρ ζ₀ v z - kap₀ ρ ζ₀ v z‖ ≤ 2 * B * ‖v‖ * (‖v‖ / ρ) := by
  have hv0 := norm_nonneg v
  rcases lt_or_ge ‖z - ζ₀‖ (3 * ρ) with h | h
  · have h1 : kap₀ ρ ζ₀ v z = 0 := by
      rw [kap₀, deriv_cut_one hρ (by nlinarith [norm_nonneg (z - ζ₀)]), ofReal_zero, zero_mul, neg_zero]
    rw [kap_inner hρ h, h1, sub_zero, norm_zero]
    exact ⟨by positivity, by positivity⟩
  · have h1 := norm_fac_sub_one (v := v) hρ (by linarith : ρ ≤ ‖z - ζ₀‖)
    have h2 : ‖v‖ / ρ ≤ 1 / 2 := by rw [div_le_iff₀ hρ]; linarith
    have h3 : 1 / 2 ≤ ‖fac ρ ζ₀ v z‖ := by
      have h7 := norm_sub_norm_le (1 : ℂ) (1 - fac ρ ζ₀ v z)
      rw [sub_sub_cancel, norm_one, norm_sub_rev] at h7
      linarith
    have h4 : fac ρ ζ₀ v z ≠ 0 := norm_pos_iff.1 (by linarith)
    have h5 : ‖kap₀ ρ ζ₀ v z‖ ≤ B * ‖v‖ := by
      rw [kap₀, norm_neg, norm_mul, norm_real, Real.norm_eq_abs]
      gcongr
      exact hB _
    have h6 : kap ρ ζ₀ v z = kap₀ ρ ζ₀ v z / fac ρ ζ₀ v z := rfl
    have h7 : ‖kap ρ ζ₀ v z‖ ≤ 2 * B * ‖v‖ := by
      rw [h6, norm_div, div_le_iff₀ (by linarith)]
      have : 0 ≤ B * ‖v‖ := by positivity
      nlinarith
    refine ⟨h7, ?_⟩
    have h8 : kap ρ ζ₀ v z - kap₀ ρ ζ₀ v z = -(kap ρ ζ₀ v z * (fac ρ ζ₀ v z - 1)) := by
      rw [h6]; field_simp; ring
    rw [h8, norm_neg, norm_mul]
    gcongr

/-- The coefficients of the forms are bounded by the metric. -/
theorem exists_cross (e : closedForms R.X) : ∃ S : ℝ, 0 < S ∧ ∀ (t : Fin R.g ⊕ Fin R.g → ℝ) (χ), HolChart χ →
    ∀ z ∈ χ.target, ‖(bf R t).1 χ z‖ * ‖e.1 χ z‖ ≤ ‖t‖ * S * R.h.dens χ z := by
  obtain ⟨Ce, hCe, he⟩ := coef_bdd R.h e
  choose C hC h1 using fun l => coef_bdd R.h (R.basis.e l)
  have hS : 0 ≤ ∑ l, (C l + Ce) := Finset.sum_nonneg fun l _ => (add_pos (hC l) hCe).le
  refine ⟨∑ l, (C l + Ce) + 1, by positivity, fun t χ hχ z hz => ?_⟩
  have hd := (R.h.pos χ hχ z hz).le
  have h2 : ∀ l, ‖(R.basis.e l).1 χ z‖ * ‖e.1 χ z‖ ≤ (C l + Ce) * R.h.dens χ z := by
    intro l
    have h3 := h1 l χ hχ z hz
    have h4 := he χ hχ z hz
    nlinarith [sq_nonneg (‖(R.basis.e l).1 χ z‖ - ‖e.1 χ z‖), sq_nonneg ‖(R.basis.e l).1 χ z‖, sq_nonneg ‖e.1 χ z‖]
  have h5 : ‖(bf R t).1 χ z‖ ≤ ∑ l, ‖t‖ * ‖(R.basis.e l).1 χ z‖ := by
    rw [bf_val]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul, norm_real]
    gcongr
    exact norm_le_pi_norm t l
  calc ‖(bf R t).1 χ z‖ * ‖e.1 χ z‖ ≤ (∑ l, ‖t‖ * ‖(R.basis.e l).1 χ z‖) * ‖e.1 χ z‖ := by gcongr
    _ = ‖t‖ * ∑ l, ‖(R.basis.e l).1 χ z‖ * ‖e.1 χ z‖ := by
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ ≤ ‖t‖ * ∑ l, (C l + Ce) * R.h.dens χ z :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => h2 l) (norm_nonneg _)
    _ = ‖t‖ * ((∑ l, (C l + Ce)) * R.h.dens χ z) := by rw [Finset.sum_mul]
    _ ≤ ‖t‖ * ((∑ l, (C l + Ce) + 1) * R.h.dens χ z) := by gcongr; linarith
    _ = _ := by ring

/-- The main term: a function on the surface with support in the disc. Its integral is the value of the form. -/
theorem exists_main {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {ρ : ℝ} (hρ : 0 < ρ) {ζ₀ : ℂ}
    (hb : Metric.closedBall ζ₀ (5 * ρ) ⊆ χ.target) (e : closedForms R.X)
    (he : ∀ χ, HolChart χ → ∀ z ∈ χ.target, dC (e.1 χ) z = 0) (v : ℂ) :
    ∃ K : R.X → ℝ, Continuous K ∧ (∀ z ∈ χ.target, K (χ.symm z) =
        4 * (conj (kap₀ ρ ζ₀ v z) * e.1 χ z).re / R.h.dens χ z) ∧ (∀ x ∉ χ.source, K x = 0) ∧
      ∫ x, K x ∂R.area = 2 * Real.pi * formAt e χ (χ.symm ζ₀) v := by
  have hK4 : Metric.closedBall ζ₀ (4 * ρ) ⊆ χ.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hb
  have hKc := isCompact_closedBall ζ₀ (4 * ρ)
  have hcutsm : ContDiff ℝ ∞ fun z : ℂ => dcut ρ (‖z - ζ₀‖ ^ 2) := by
    have h1 : ContDiff ℝ ∞ (deriv (cut ρ)) := (contDiff_infty_iff_deriv.1 (cut_contDiff ρ)).2
    exact h1.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hksm : ContDiff ℝ ∞ (kap₀ ρ ζ₀ v) := ((ofRealCLM.contDiff.comp hcutsm).mul contDiff_const).neg
  have hout : ∀ z ∉ Metric.closedBall ζ₀ (4 * ρ), kap₀ ρ ζ₀ v z = 0 := fun z hz =>
    kap₀_outer hρ (by rwa [Metric.mem_closedBall, dist_eq_norm, not_le] at hz)
  have hsm : ContDiffOn ℝ ∞ (fun z => 4 * (conj (kap₀ ρ ζ₀ v z) * e.1 χ z).re) χ.target :=
    contDiffOn_const.mul (reCLM.contDiff.comp_contDiffOn
      ((conjCLE.contDiff.comp hksm).contDiffOn.mul (e.2.1 χ hχ)))
  have hsm' : ContDiffOn ℝ ∞ (fun z => 4 * (conj (kap₀ ρ ζ₀ v z) * e.1 χ z).re / R.h.dens χ z) χ.target :=
    hsm.div (R.h.smooth χ hχ) fun z hz => (R.h.pos χ hχ z hz).ne'
  obtain ⟨q1, q2, q3, q4⟩ := zero_ext χ.open_target hKc hK4 hsm' fun z _ hz => by
    rw [hout z hz, map_zero, zero_mul, zero_re, mul_zero, zero_div]
  set k := χ.target.indicator fun z => 4 * (conj (kap₀ ρ ζ₀ v z) * e.1 χ z).re / R.h.dens χ z with hk
  have hk0 : ∀ z ∉ Metric.closedBall ζ₀ (4 * ρ), k z = 0 := fun z hz => by
    by_cases h : z ∈ χ.target
    · rw [hk, indicator_of_mem h, hout z hz, map_zero, zero_mul, zero_re, mul_zero, zero_div]
    · exact indicator_of_notMem h _
  have hKs : SmoothFun (LaughlinSurface.ext χ k) := ext_smooth hχ q1 hKc hK4 hk0
  have hval : ∀ z ∈ χ.target, LaughlinSurface.ext χ k (χ.symm z) =
      4 * (conj (kap₀ ρ ζ₀ v z) * e.1 χ z).re / R.h.dens χ z := fun z hz => by
    rw [ext_of_mem _ (χ.map_target hz), χ.right_inv hz, hk, indicator_of_mem hz]
  refine ⟨LaughlinSurface.ext χ k, hKs.continuous, hval, fun x hx => if_neg hx, ?_⟩
  -- the integral in the plane
  let ε : ℂ → ℂ := fun z => conj (e.1 χ z) * v
  have hεd : DifferentiableOn ℂ ε (Metric.ball ζ₀ (5 * ρ)) := fun z hz => by
    have hzt := hb (Metric.ball_subset_closedBall hz)
    have h1 := form_differentiableAt e hχ hzt
    have h2 : DifferentiableAt ℂ (fun ζ => conj (e.1 χ ζ)) z :=
      hol_of_dbarC (conjCLE.differentiableAt.comp z h1) (by rw [dbarC_conj h1, he χ hχ z hzt, map_zero])
    exact (h2.mul_const v).differentiableWithinAt
  have hG : ∀ z, χ.target.indicator (fun z => 4 * (conj (kap₀ ρ ζ₀ v z) * e.1 χ z).re) z =
      -4 * ((dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * ε z).re := by
    intro z
    by_cases hz : z ∈ χ.target
    · rw [indicator_of_mem hz]
      have h1 : (conj (kap₀ ρ ζ₀ v z) * e.1 χ z).re = -((dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * ε z).re := by
        have h2 : conj (conj (kap₀ ρ ζ₀ v z) * e.1 χ z) = -((dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * ε z) := by
          simp only [ε, kap₀, map_mul, map_neg, conj_conj]
          ring
        rw [← neg_re, ← h2, conj_re]
      rw [h1]; ring
    · rw [indicator_of_notMem hz]
      have h1 : dcut ρ (‖z - ζ₀‖ ^ 2) = 0 := by
        have h2 : z ∉ Metric.closedBall ζ₀ (4 * ρ) := fun h => hz (hK4 h)
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h2
        exact deriv_cut_zero (by nlinarith)
      rw [h1, ofReal_zero, zero_mul, zero_re, mul_zero]
  have hint : Integrable fun z => (dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * ε z := by
    have h1 : ContDiffOn ℝ ∞ (fun z => (dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * ε z) χ.target :=
      (ofRealCLM.contDiff.comp hcutsm).contDiffOn.mul
        ((conjCLE.contDiff.comp_contDiffOn (e.2.1 χ hχ)).mul contDiffOn_const)
    have h0 : ∀ z ∉ Metric.closedBall ζ₀ (4 * ρ), (dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * ε z = 0 := fun z hz => by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz
      rw [show dcut ρ (‖z - ζ₀‖ ^ 2) = 0 from deriv_cut_zero (by nlinarith), ofReal_zero, zero_mul]
    obtain ⟨p1, p2, -, -⟩ := zero_ext χ.open_target hKc hK4 h1 fun z _ hz => h0 z hz
    have h2 : χ.target.indicator (fun z => (dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * ε z) =
        fun z => (dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * ε z :=
      indicator_eq_self.2 fun z hz => by
        by_contra h3
        exact hz (h0 z fun h4 => h3 (hK4 h4))
    rw [h2] at p1 p2
    exact p1.continuous.integrable_of_hasCompactSupport p2
  have hoff : ∀ x ∉ χ.symm '' Metric.closedBall ζ₀ (4 * ρ), LaughlinSurface.ext χ k x = 0 := by
    intro x hx
    unfold LaughlinSurface.ext
    split_ifs with h
    · exact hk0 _ fun hm => hx ⟨_, hm, χ.left_inv h⟩
    · rfl
  rw [integral_chart R hχ hK4 hKs.continuous hoff
    (G := χ.target.indicator fun z => 4 * (conj (kap₀ ρ ζ₀ v z) * e.1 χ z).re)
    (fun z hz => by
      rw [hval z hz, indicator_of_mem hz, mul_div_cancel₀ _ (R.h.pos χ hχ z hz).ne'])
    fun z hz => indicator_of_notMem hz _, integral_congr_ae (Filter.Eventually.of_forall hG), integral_const_mul]
  have h3 : ∫ z, ((dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * ε z).re = (∫ z, (dcut ρ (‖z - ζ₀‖ ^ 2) : ℂ) * ε z).re :=
    reCLM.integral_comp_comm hint
  have hζ₀ : ζ₀ ∈ χ.target := hb (Metric.mem_closedBall_self (by positivity))
  rw [h3, integral_wgt_mul hρ hεd, formAt, χ.right_inv hζ₀, ← ofReal_neg, re_ofReal_mul]
  ring

/-- **The change of the pairing** with a harmonic form, up to a quadratic error. -/
theorem exists_core (hr : IsPoleWeight o r) (p : PointFamily R o r) {ζ₀ : ℂ} (h₀ : ζ₀ ∈ p.χ.target)
    (e : closedForms R.X) (he : ∀ χ, HolChart χ → ∀ z ∈ χ.target, dC (e.1 χ) z = 0) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ v : ℂ, ‖v‖ < δ →
      |pairing R.h R.area (bf R (p.β (ζ₀ + v) - p.β ζ₀)) e - formAt e p.χ (p.χ.symm ζ₀) v| ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨ρ, C, δ, hρ, hC, hδ, hδρ, hb, hnear⟩ := exists_near hr p h₀
  obtain ⟨B, hB0, hB⟩ := exists_deriv_bound hρ
  obtain ⟨S, hS, hcross⟩ := exists_cross e
  have hK4 : Metric.closedBall ζ₀ (4 * ρ) ⊆ p.χ.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hb
  obtain ⟨E, hE⟩ := (isCompact_closedBall ζ₀ (4 * ρ)).exists_bound_of_continuousOn
    (f := fun z => ‖e.1 p.χ z‖ / R.h.dens p.χ z)
    ((((e.2.1 p.χ p.hol).continuousOn.mono hK4).norm).div ((R.h.smooth p.χ p.hol).continuousOn.mono hK4)
      fun z hz => (R.h.pos p.χ p.hol z (hK4 hz)).ne')
  have : IsFiniteMeasure R.area := R.h.finite_area R.isArea
  have hπ := Real.pi_pos
  set Q := 4 * (2 * Real.pi * (C * S) * C) + 4 * ((2 * B * C + 2 * B / ρ) * |E|) with hQ
  have hQ0 : 0 < Q := by positivity
  refine ⟨Q, δ, hQ0, hδ, fun v hv => ?_⟩
  have hv0 := norm_nonneg v
  by_cases hvz : v = 0
  · subst hvz
    have h1 : bf R (p.β (ζ₀ + 0) - p.β ζ₀) = (0 : ℝ) • (0 : closedForms R.X) := by
      rw [add_zero, sub_self, bf, smul_zero]
      exact Finset.sum_eq_zero fun l _ => zero_smul ℝ _
    rw [h1, pairing_smul_left, zero_mul, formAt, mul_zero, zero_re, mul_zero, sub_zero, abs_zero]
    positivity
  obtain ⟨hβ, G, hG, hid, hG1⟩ := hnear v hvz hv
  have h : Near p ρ ζ₀ v := ⟨hρ, hb, hvz, by linarith⟩
  obtain ⟨K, hK, hK1, hK2, hK3⟩ := exists_main p.hol hρ hb e he v
  set b := bf R (p.β (ζ₀ + v) - p.β ζ₀) with hbdef
  -- the pointwise estimate
  have hfirst : ∀ (χ : OpenPartialHomeomorph R.X ℂ), HolChart χ → ∀ z ∈ χ.target, ∀ y : R.X,
      ‖2 * Real.pi * I * b.1 χ z * (1 - G y)‖ * ‖e.1 χ z‖ ≤
        2 * Real.pi * (C * S) * C * ‖v‖ ^ 2 * R.h.dens χ z := by
    intro χ hχ z hz y
    have h1 := hcross (p.β (ζ₀ + v) - p.β ζ₀) χ hχ z hz
    have h2 := hG1 y
    have hd := (R.h.pos χ hχ z hz).le
    have h3 : ‖2 * Real.pi * I * b.1 χ z * (1 - G y)‖ = 2 * Real.pi * ‖b.1 χ z‖ * ‖G y - 1‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_I, norm_real, Real.norm_of_nonneg hπ.le, norm_sub_rev]
      norm_num
    rw [h3]
    calc 2 * Real.pi * ‖b.1 χ z‖ * ‖G y - 1‖ * ‖e.1 χ z‖
        = 2 * Real.pi * (‖b.1 χ z‖ * ‖e.1 χ z‖) * ‖G y - 1‖ := by ring
      _ ≤ 2 * Real.pi * (C * ‖v‖ * S * R.h.dens χ z) * (C * ‖v‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (by positivity)) h2 (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  have hreb : ∀ (T c : ℂ) (d m : ℝ), 0 < d → ‖T‖ * ‖c‖ ≤ m * d → |4 * (conj T * c).re / d| ≤ 4 * m := by
    intro T c d m hd h1
    rw [abs_div, abs_mul, abs_of_pos hd, div_le_iff₀ hd, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h2 := abs_re_le_norm (conj T * c)
    rw [norm_mul, norm_conj] at h2
    linarith
  have hpt : ∀ x, ‖err b e hG x - K x‖ ≤ Q * ‖v‖ ^ 2 := by
    intro x
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ p.χ.source
    · set z := p.χ x with hzdef
      have hz : z ∈ p.χ.target := p.χ.map_source hx
      have hxz : p.χ.symm z = x := p.χ.left_inv hx
      have hd := R.h.pos p.χ p.hol z hz
      obtain ⟨k1, k2⟩ := kap_est hρ hB0 hB (ζ₀ := ζ₀) (hv.le.trans hδρ) z
      have e1 := err_chart b e hG p.hol hx
      have e2 := hK1 z hz
      rw [← hzdef, quot_pde_in h hG hid hz, hxz, ← hbdef] at e1
      rw [hxz] at e2
      set T₁ := 2 * Real.pi * I * b.1 p.χ z * (1 - G x) with hT₁
      set T₂ := kap ρ ζ₀ v z * (G x - 1) + (kap ρ ζ₀ v z - kap₀ ρ ζ₀ v z) with hT₂
      have e3 : err b e hG x - K x = 4 * (conj T₁ * e.1 p.χ z).re / R.h.dens p.χ z +
          4 * (conj T₂ * e.1 p.χ z).re / R.h.dens p.χ z := by
        rw [e1, e2, ← sub_div, ← add_div, ← mul_sub, ← mul_add, ← sub_re, ← add_re, ← sub_mul, ← add_mul, ← map_sub,
          ← map_add]
        congr 4
        rw [hT₁, hT₂]
        congr 1
        ring
      have e4 := hreb T₁ (e.1 p.χ z) _ _ hd (hfirst p.χ p.hol z hz x)
      have e5 : ‖T₂‖ * ‖e.1 p.χ z‖ ≤ (2 * B * C + 2 * B / ρ) * |E| * ‖v‖ ^ 2 * R.h.dens p.χ z := by
        by_cases hz4 : z ∈ Metric.closedBall ζ₀ (4 * ρ)
        · have h1 := hE z hz4
          rw [Real.norm_eq_abs, abs_div, abs_norm, abs_of_pos hd, div_le_iff₀ hd] at h1
          have h2 : ‖T₂‖ ≤ (2 * B * C + 2 * B / ρ) * ‖v‖ ^ 2 := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul]
            calc ‖kap ρ ζ₀ v z‖ * ‖G x - 1‖ + ‖kap ρ ζ₀ v z - kap₀ ρ ζ₀ v z‖
                ≤ 2 * B * ‖v‖ * (C * ‖v‖) + 2 * B * ‖v‖ * (‖v‖ / ρ) := by
                  gcongr
                  exact hG1 x
              _ = _ := by field_simp
          have h3 : E * R.h.dens p.χ z ≤ |E| * R.h.dens p.χ z := by gcongr; exact le_abs_self E
          calc ‖T₂‖ * ‖e.1 p.χ z‖ ≤ (2 * B * C + 2 * B / ρ) * ‖v‖ ^ 2 * (|E| * R.h.dens p.χ z) := by
                gcongr
                exact h1.trans h3
            _ = _ := by ring
        · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz4
          rw [hT₂, kap_outer hρ hz4, kap₀_outer hρ hz4, zero_mul, sub_zero, add_zero, norm_zero, zero_mul]
          positivity
      have e6 := hreb T₂ (e.1 p.χ z) _ _ hd e5
      rw [e3]
      refine (abs_add_le _ _).trans ((add_le_add e4 e6).trans (le_of_eq ?_))
      rw [hQ]
      ring
    · have hz := mem_chart_target ℂ x
      have hd := R.h.pos _ (holChart_chartAt x) _ hz
      have e1 := err_chart b e hG (holChart_chartAt x) (mem_chart_source ℂ x)
      rw [quot_pde_off h hG hid hx, ← hbdef] at e1
      have e2 : 2 * Real.pi * I * b.1 (chartAt ℂ x) (chartAt ℂ x x) -
          2 * Real.pi * I * b.1 (chartAt ℂ x) (chartAt ℂ x x) * G x =
          2 * Real.pi * I * b.1 (chartAt ℂ x) (chartAt ℂ x x) * (1 - G x) := by ring
      rw [hK2 x hx, sub_zero, e1, e2]
      refine (hreb _ _ _ _ hd (hfirst _ (holChart_chartAt x) _ hz x)).trans ?_
      have h1 : 0 ≤ 4 * ((2 * B * C + 2 * B / ρ) * |E|) * ‖v‖ ^ 2 := by positivity
      rw [hQ, add_mul]
      linarith
  have hi := norm_integral_le_of_norm_le_const (μ := R.area) (Filter.Eventually.of_forall hpt)
  have j1 : Integrable (err b e hG) R.area :=
    (err_continuous b e hG).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have j2 : Integrable K R.area := hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub j1 j2, integral_err b e he hG, hK3, R.area_eq, ← mul_sub, Real.norm_eq_abs, abs_mul,
    abs_of_pos Real.two_pi_pos, mul_comm] at hi
  exact le_of_mul_le_mul_right hi Real.two_pi_pos

/-- The derivative of the pairing with a harmonic form. -/
theorem hasFDerivAt_pairing (hr : IsPoleWeight o r) (p : PointFamily R o r) {ζ₀ : ℂ} (h₀ : ζ₀ ∈ p.χ.target)
    (e : closedForms R.X) (he : ∀ χ, HolChart χ → ∀ z ∈ χ.target, dC (e.1 χ) z = 0) :
    HasFDerivAt (fun ζ => pairing R.h R.area (bf R (p.β ζ)) e) (Twist.formCLM (e.1 p.χ ζ₀)) ζ₀ := by
  obtain ⟨C, δ, hC, hδ, h1⟩ := exists_core hr p h₀ e he
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h2 : (fun v => pairing R.h R.area (bf R (p.β (ζ₀ + v))) e - pairing R.h R.area (bf R (p.β ζ₀)) e -
      Twist.formCLM (e.1 p.χ ζ₀) v) =O[𝓝 0] fun v : ℂ => ‖v‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with v hv
    rw [mem_ball_zero_iff] at hv
    have h3 := h1 v hv
    have h4 : bf R (p.β (ζ₀ + v)) = bf R (p.β (ζ₀ + v) - p.β ζ₀) + bf R (p.β ζ₀) := by
      simp only [bf, ← Finset.sum_add_distrib, ← add_smul, Pi.sub_apply, sub_add_cancel]
    have h5 : formAt e p.χ (p.χ.symm ζ₀) v = Twist.formCLM (e.1 p.χ ζ₀) v := by
      rw [formAt, p.χ.right_inv h₀, Twist.formCLM_apply, mul_re, conj_re, conj_im]
      ring
    rw [h4, pairing_add_left, add_sub_cancel_right, ← h5, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact h3
  refine h2.trans_isLittleO ?_
  exact Asymptotics.isLittleO_norm_pow_id one_lt_two

theorem formAt_dForm {f : R.X → ℝ} (hf : SmoothFun f) {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {z : ℂ}
    (hz : z ∈ χ.target) (ξ : ℂ) : 2 * (conj ((dForm hf).1 χ z) * ξ).re = fderiv ℝ (fun w => f (χ.symm w)) z ξ := by
  have h1 : HasFDerivAt (fun w => (f (χ.symm w) : ℂ)) (ofRealCLM.comp (fderiv ℝ (fun w => f (χ.symm w)) z)) z :=
    ofRealCLM.hasFDerivAt.comp z ((hf.contDiffAt hχ hz).differentiableAt (by simp)).hasFDerivAt
  change 2 * (conj (dbarC (fun w => (f (χ.symm w) : ℂ)) z) * ξ).re = _
  set L := fderiv ℝ (fun w => f (χ.symm w)) z
  have h2 : L ξ = ξ.re * L 1 + ξ.im * L I := by
    have h3 : ξ = ξ.re • (1 : ℂ) + ξ.im • I := by simp [re_add_im]
    conv_lhs => rw [h3]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [dbarC, h1.fderiv, h2]
  simp [mul_re, mul_im]
  ring

theorem bf_inl (t : Fin R.g ⊕ Fin R.g → ℝ) (i : Fin R.g) :
    pairing R.h R.area (bf R t) (R.basis.e (.inr i)) = t (.inl i) := by
  rw [bf, pairing_sum_left]
  simp only [pairing_smul_left, Fintype.sum_sum_type, R.basis.ab, R.basis.bb, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero]

theorem bf_inr (t : Fin R.g ⊕ Fin R.g → ℝ) (i : Fin R.g) :
    pairing R.h R.area (bf R t) (R.basis.e (.inl i)) = -t (.inr i) := by
  have h1 : ∀ j, pairing R.h R.area (R.basis.e (.inr j)) (R.basis.e (.inl i)) = if j = i then -1 else 0 := by
    intro j
    rw [pairing_swap, R.basis.ab]
    by_cases h : j = i
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h), neg_zero]
  rw [bf, pairing_sum_left]
  simp only [pairing_smul_left, Fintype.sum_sum_type, h1, R.basis.aa, mul_ite, mul_neg, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, zero_add]

/-- One coordinate: `a` is the closed form that is paired with the flux. -/
theorem deriv_coord (hr : IsPoleWeight o r) (p : PointFamily R o r) {ζ₀ : ℂ} (h₀ : ζ₀ ∈ p.χ.target)
    (a : closedForms R.X) {f : R.X → ℝ} (hf : SmoothFun f)
    (he : ∀ χ, HolChart χ → ∀ z ∈ χ.target, dC ((a + dForm hf).1 χ) z = 0) {l : Fin R.g ⊕ Fin R.g} {s : ℝ}
    (hs : ∀ t, pairing R.h R.area (bf R t) a = s * t l) (ξ : ℂ) :
    s * fderiv ℝ p.β ζ₀ ξ l = formAt a p.χ (p.χ.symm ζ₀) ξ + fderiv ℝ (fun z => f (p.χ.symm z)) ζ₀ ξ := by
  have h1 := hasFDerivAt_pairing hr p h₀ _ he
  have h2 : (fun ζ => pairing R.h R.area (bf R (p.β ζ)) (a + dForm hf)) = fun ζ => s * p.β ζ l := by
    funext ζ
    rw [pairing_add_right, pairing_exact_right R (dForm_isDiff hf), add_zero, hs]
  rw [h2] at h1
  have h3 : HasFDerivAt p.β (fderiv ℝ p.β ζ₀) ζ₀ :=
    ((p.β_smooth.contDiffAt (p.χ.open_target.mem_nhds h₀)).differentiableAt (by simp)).hasFDerivAt
  have h4 := ((hasFDerivAt_pi'.1 h3) l).const_mul s
  have h5 := congrArg (fun L : ℂ →L[ℝ] ℝ => L ξ) (h4.unique h1)
  have h6 : (a + dForm hf).1 p.χ ζ₀ = a.1 p.χ ζ₀ + (dForm hf).1 p.χ ζ₀ := rfl
  have h7 : Twist.formCLM ((a + dForm hf).1 p.χ ζ₀) ξ =
      2 * (conj (a.1 p.χ ζ₀) * ξ).re + 2 * (conj ((dForm hf).1 p.χ ζ₀) * ξ).re := by
    rw [Twist.formCLM_apply, h6]
    simp only [mul_re, conj_re, conj_im, add_re, add_im]
    ring
  rw [formAt, p.χ.right_inv h₀, ← formAt_dForm hf p.hol h₀, ← h7]
  simpa using h5

end Core

end Reciprocity

/-- **The derivative of the flux** in the position of the zero. -/
theorem exists_abel (R : RefSurface) (o : R.X) (r : R.X → ℝ) (hr : IsPoleWeight o r) :
    ∃ f : Fin R.g ⊕ Fin R.g → R.X → ℝ, (∀ l, SmoothFun (f l)) ∧
      ∀ (p : PointFamily R o r) (ζ : ℂ), ζ ∈ p.χ.target → ∀ (ξ : ℂ) (i : Fin R.g),
        fderiv ℝ p.β ζ ξ (.inl i) = formAt (R.basis.e (.inr i)) p.χ (p.χ.symm ζ) ξ +
          fderiv ℝ (fun z => f (.inl i) (p.χ.symm z)) ζ ξ ∧
        fderiv ℝ p.β ζ ξ (.inr i) = -formAt (R.basis.e (.inl i)) p.χ (p.χ.symm ζ) ξ +
          fderiv ℝ (fun z => f (.inr i) (p.χ.symm z)) ζ ξ := by
  choose f hf h using fun l => Harmonic.exists_harmonic R
    (Sum.elim (fun i => R.basis.e (.inr i)) (fun i => R.basis.e (.inl i)) l)
  refine ⟨Sum.elim (fun i => f (.inl i)) (fun i y => -f (.inr i) y), fun l => ?_, fun p ζ hζ ξ i => ⟨?_, ?_⟩⟩
  · rcases l with i | i
    · exact hf (.inl i)
    · exact fun χ hχ => (hf (.inr i) χ hχ).neg
  · have h1 := Reciprocity.deriv_coord hr p hζ (R.basis.e (.inr i)) (hf (.inl i)) (h (.inl i)) (l := .inl i) (s := 1)
      (fun t => by rw [Reciprocity.bf_inl, one_mul]) ξ
    rw [one_mul] at h1
    exact h1
  · have h1 := Reciprocity.deriv_coord hr p hζ (R.basis.e (.inl i)) (hf (.inr i)) (h (.inr i)) (l := .inr i) (s := -1)
      (fun t => by rw [Reciprocity.bf_inr, neg_one_mul]) ξ
    have h2 : fderiv ℝ (fun z => -f (.inr i) (p.χ.symm z)) ζ ξ = -fderiv ℝ (fun z => f (.inr i) (p.χ.symm z)) ζ ξ := by
      rw [fderiv_fun_neg]
      rfl
    change _ = _ + fderiv ℝ (fun z => -f (.inr i) (p.χ.symm z)) ζ ξ
    rw [h2]
    linarith

end LaughlinBerry
