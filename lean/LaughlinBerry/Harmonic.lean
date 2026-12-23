-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.HigherGenus
public import LaughlinBerry.Poisson

@[expose] public section

/-!
# Harmonic representatives

Every closed one-form on a compact surface becomes harmonic if the differential of a suitable function is
added. A closed form `c dz̄ + conj c dz` is harmonic exactly if `∂c/∂z = 0`; then `conj c` is holomorphic.

* `ip h a b`: the density of the inner product of two forms.
* `div h a`: the density of the divergence of a smooth form. Its integral vanishes (`integral_div`).
* `exists_harmonic`: the harmonic representative, by the Poisson equation.
-/

open scoped Laplacian
open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

namespace Harmonic

open HigherGenus

section Density

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A smooth real one-form `c dz̄ + conj c dz`, given by its coefficients in all holomorphic charts. -/
structure IsForm (c : OpenPartialHomeomorph X ℂ → ℂ → ℂ) : Prop where
  smooth : ∀ χ, HolChart χ → ContDiffOn ℝ ∞ (c χ) χ.target
  change : ∀ χ χ', HolChart χ → HolChart χ' → ∀ x ∈ χ.source ∩ χ'.source,
    c χ (χ x) = c χ' (χ' x) * conj (deriv (fun z => χ' (χ.symm z)) (χ x))

theorem isForm (a : closedForms X) : IsForm a.1 := ⟨a.2.1, a.2.2.1⟩

/-- The density of the inner product of two forms. -/
def ip (h : SurfMetric X) (a b : OpenPartialHomeomorph X ℂ → ℂ → ℂ) (x : X) : ℝ :=
  4 * (conj (a (chartAt ℂ x) (chartAt ℂ x x)) * b (chartAt ℂ x) (chartAt ℂ x x)).re /
    h.dens (chartAt ℂ x) (chartAt ℂ x x)

theorem IsForm.ip_chart [IsManifold 𝓘(ℂ) ω X] {a b : OpenPartialHomeomorph X ℂ → ℂ → ℂ} (ha : IsForm a)
    (hb : IsForm b) (h : SurfMetric X) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {x : X}
    (hx : x ∈ χ.source) : ip h a b x = 4 * (conj (a χ (χ x)) * b χ (χ x)).re / h.dens χ (χ x) := by
  set c := chartAt ℂ x with hc
  have hch : HolChart c := holChart_chartAt x
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hd := h.pos χ hχ _ (χ.map_source hx)
  set d := deriv (fun z => χ (c.symm z)) (c x) with hdd
  have hd0 : d ≠ 0 := deriv_trans_ne h hch hχ hcx hx
  have hd1 : 0 < ‖d‖ ^ 2 := by have := norm_pos_iff.2 hd0; positivity
  rw [ip, ← hc, ha.change c χ hch hχ x ⟨hcx, hx⟩, hb.change c χ hch hχ x ⟨hcx, hx⟩,
    h.change c χ hch hχ x ⟨hcx, hx⟩, ← hdd]
  have h1 : conj (a χ (χ x) * conj d) * (b χ (χ x) * conj d) =
      ((‖d‖ ^ 2 : ℝ) : ℂ) * (conj (a χ (χ x)) * b χ (χ x)) := by
    rw [map_mul, conj_conj]
    have : d * conj d = ((‖d‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj']; push_cast; rfl
    rw [← this]; ring
  rw [h1, re_ofReal_mul]
  field_simp

theorem ip_chart [IsManifold 𝓘(ℂ) ω X] (h : SurfMetric X) {χ : OpenPartialHomeomorph X ℂ}
    (hχ : HolChart χ) {x : X} (hx : x ∈ χ.source) (a b : closedForms X) :
    ip h a b x = 4 * (conj (a.1 χ (χ x)) * b.1 χ (χ x)).re / h.dens χ (χ x) :=
  (isForm a).ip_chart (isForm b) h hχ hx

theorem IsForm.ip_continuous [IsManifold 𝓘(ℂ) ω X] {a b : OpenPartialHomeomorph X ℂ → ℂ → ℂ} (ha : IsForm a)
    (hb : IsForm b) (h : SurfMetric X) : Continuous (ip h a b) := by
  refine continuous_of_forall_chart fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x, continuousOn_of_chart ?_⟩
  set c := chartAt ℂ x with hc
  have hch : HolChart c := holChart_chartAt x
  have h1 : ContinuousOn (fun z => 4 * (conj (a c z) * b c z).re / h.dens c z) c.target := by
    refine ContinuousOn.div ?_ (h.smooth c hch).continuousOn fun z hz => (h.pos c hch z hz).ne'
    exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn (ha.smooth c hch).continuousOn).mul (hb.smooth c hch).continuousOn))
  refine h1.congr fun z hz => ?_
  have h2 := ha.ip_chart hb h hch (c.map_target hz)
  rwa [c.right_inv hz] at h2

theorem ip_continuous [IsManifold 𝓘(ℂ) ω X] (h : SurfMetric X) (a b : closedForms X) :
    Continuous (ip h a b) := (isForm a).ip_continuous (isForm b) h

/-- The coefficients of a form are bounded by the metric, in all charts at once. -/
theorem coef_bdd [IsManifold 𝓘(ℂ) ω X] [CompactSpace X] (h : SurfMetric X) (a : closedForms X) :
    ∃ C : ℝ, 0 < C ∧ ∀ χ, HolChart χ → ∀ z ∈ χ.target, ‖a.1 χ z‖ ^ 2 ≤ C * h.dens χ z := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (ip_continuous h a a).continuousOn
  refine ⟨|C| + 1, by positivity, fun χ hχ z hz => ?_⟩
  have h1 := hC (χ.symm z) (mem_univ _)
  have hd := h.pos χ hχ z hz
  rw [ip_chart h hχ (χ.map_target hz), χ.right_inv hz, Real.norm_eq_abs] at h1
  have h2 := (le_abs_self _).trans h1
  rw [div_le_iff₀ hd, conj_mul', ← ofReal_pow, ofReal_re] at h2
  have h3 := le_abs_self C
  have h4 : 0 ≤ ‖a.1 χ z‖ ^ 2 := by positivity
  nlinarith

/-- The density of the divergence of a form. -/
def div (h : SurfMetric X) (a : OpenPartialHomeomorph X ℂ → ℂ → ℂ) (x : X) : ℝ :=
  4 * (dC (a (chartAt ℂ x)) (chartAt ℂ x x)).re / h.dens (chartAt ℂ x) (chartAt ℂ x x)

theorem IsForm.differentiableAt {a : OpenPartialHomeomorph X ℂ → ℂ → ℂ} (ha : IsForm a)
    {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {z : ℂ} (hz : z ∈ χ.target) : DifferentiableAt ℝ (a χ) z :=
  ((ha.smooth χ hχ).contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp)

theorem form_differentiableAt (a : closedForms X) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {z : ℂ}
    (hz : z ∈ χ.target) : DifferentiableAt ℝ (a.1 χ) z :=
  ((a.2.1 χ hχ).contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp)

/-- The derivative `∂` of a coefficient after a holomorphic change of the coordinate. -/
theorem dC_pull {F φ : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F (φ z)) (hφ : AnalyticAt ℂ φ z) :
    dC (fun w => F (φ w) * conj (deriv φ w)) z = ((‖deriv φ z‖ ^ 2 : ℝ) : ℂ) * dC F (φ z) := by
  have h4 : DifferentiableAt ℝ (fun w => F (φ w)) z :=
    DifferentiableAt.comp (g := F) z hF (hφ.differentiableAt.restrictScalars ℝ)
  have h5 : DifferentiableAt ℝ (fun w => conj (deriv φ w)) z :=
    conjCLE.differentiableAt.comp z (hφ.deriv.differentiableAt.restrictScalars ℝ)
  rw [dC_mul h4 h5, dC_comp_hol hF hφ.differentiableAt, dC_conj_hol hφ.deriv.differentiableAt, mul_zero, add_zero]
  have h6 : deriv φ z * conj (deriv φ z) = ((‖deriv φ z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_conj']; push_cast; rfl
  rw [← h6]
  ring

theorem IsForm.dC_change {a : OpenPartialHomeomorph X ℂ → ℂ → ℂ} (ha : IsForm a) {χ χ' : OpenPartialHomeomorph X ℂ}
    (hχ : HolChart χ) (hχ' : HolChart χ') {x : X} (hx : x ∈ χ.source) (hx' : x ∈ χ'.source) :
    dC (a χ) (χ x) = ((‖deriv (fun z => χ' (χ.symm z)) (χ x)‖ ^ 2 : ℝ) : ℂ) * dC (a χ') (χ' x) := by
  have hφx : (fun z => χ' (χ.symm z)) (χ x) = χ' x := by simp only [χ.left_inv hx]
  have h1 : a χ =ᶠ[𝓝 (χ x)] fun z => a χ' ((fun z => χ' (χ.symm z)) z) * conj (deriv (fun z => χ' (χ.symm z)) z) := by
    filter_upwards [ev_trans hx hx', χ.open_target.mem_nhds (χ.map_source hx)] with z hz hzt
    have h2 := ha.change χ χ' hχ hχ' _ hz.1
    rwa [χ.right_inv hzt] at h2
  have h3 : DifferentiableAt ℝ (a χ') ((fun z => χ' (χ.symm z)) (χ x)) := by
    rw [hφx]; exact ha.differentiableAt hχ' (χ'.map_source hx')
  rw [dC_congr h1, dC_pull h3 (trans_analyticAt hχ hχ' hx hx'), χ.left_inv hx]

theorem IsForm.div_chart [IsManifold 𝓘(ℂ) ω X] {a : OpenPartialHomeomorph X ℂ → ℂ → ℂ} (ha : IsForm a)
    (h : SurfMetric X) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {x : X} (hx : x ∈ χ.source) :
    div h a x = 4 * (dC (a χ) (χ x)).re / h.dens χ (χ x) := by
  have hch : HolChart (chartAt ℂ x) := holChart_chartAt x
  have hcx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have hd := h.pos χ hχ _ (χ.map_source hx)
  have hd0 := deriv_trans_ne h hch hχ hcx hx
  have hd1 := norm_pos_iff.2 hd0
  rw [div, ha.dC_change hch hχ hcx hx, h.change _ χ hch hχ x ⟨hcx, hx⟩, re_ofReal_mul]
  field_simp

theorem IsForm.div_smooth [IsManifold 𝓘(ℂ) ω X] {a : OpenPartialHomeomorph X ℂ → ℂ → ℂ} (ha : IsForm a)
    (h : SurfMetric X) : SmoothFun (div h a) := by
  intro χ hχ
  have h1 : ContDiffOn ℝ ∞ (fun z => 4 * (dC (a χ) z).re / h.dens χ z) χ.target :=
    (contDiffOn_const.mul (reCLM.contDiff.comp_contDiffOn (contDiffOn_dC χ.open_target (ha.smooth χ hχ)))).div
      (h.smooth χ hχ) fun z hz => (h.pos χ hχ z hz).ne'
  refine h1.congr fun z hz => ?_
  rw [ha.div_chart h hχ (χ.map_target hz), χ.right_inv hz]

end Density

/-! ### Integrals in one chart -/

section Local

/-- A smooth function with compact support in an open set, extended by zero. -/
theorem zero_ext {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {T K : Set ℂ} (hT : IsOpen T)
    (hK : IsCompact K) (hKT : K ⊆ T) {f : ℂ → E} (hf : ContDiffOn ℝ ∞ f T)
    (h0 : ∀ z ∈ T, z ∉ K → f z = 0) :
    ContDiff ℝ ∞ (T.indicator f) ∧ HasCompactSupport (T.indicator f) ∧
      (∀ z ∈ T, T.indicator f =ᶠ[𝓝 z] f) ∧ ∀ z ∉ T, T.indicator f =ᶠ[𝓝 z] fun _ => 0 := by
  have h1 : ∀ z ∈ T, T.indicator f =ᶠ[𝓝 z] f := fun z hz => by
    filter_upwards [hT.mem_nhds hz] with w hw using indicator_of_mem hw f
  have h2 : ∀ z ∉ K, T.indicator f z = 0 := fun z hz => by
    by_cases h : z ∈ T
    · rw [indicator_of_mem h, h0 z h hz]
    · exact indicator_of_notMem h f
  have h3 : ∀ z ∉ T, T.indicator f =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKT h)] with w hw using h2 w hw
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, HasCompactSupport.intro hK h2, h1, h3⟩
  by_cases hz : z ∈ T
  · exact (hf.contDiffAt (hT.mem_nhds hz)).congr_of_eventuallyEq (h1 z hz)
  · exact contDiffAt_const.congr_of_eventuallyEq (h3 z hz)

/-- The divergence of a field with compact support has integral zero. -/
theorem integral_dC {q : ℂ → ℂ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    ∫ z, (dC q z).re = 0 := by
  have h1 : ContDiff ℝ ∞ fun z => (q z).re := reCLM.contDiff.comp hq
  have h2 : ContDiff ℝ ∞ fun z => (q z).im := imCLM.contDiff.comp hq
  have c1 : HasCompactSupport fun z => (q z).re := hc.comp_left (g := Complex.re) rfl
  have c2 : HasCompactSupport fun z => (q z).im := hc.comp_left (g := Complex.im) rfl
  obtain ⟨i1, e1⟩ := integral_deriv_zero h1 c1 1
  obtain ⟨i2, e2⟩ := integral_deriv_zero h2 c2 I
  have h3 : ∀ z, (dC q z).re = 1 / 2 * (fderiv ℝ (fun z => (q z).re) z 1 + fderiv ℝ (fun z => (q z).im) z I) := by
    intro z
    have hd : HasFDerivAt q (fderiv ℝ q z) z := (hq.differentiable (by simp) z).hasFDerivAt
    have e3 : fderiv ℝ (fun z => (q z).re) z = reCLM.comp (fderiv ℝ q z) := (reCLM.hasFDerivAt.comp z hd).fderiv
    have e4 : fderiv ℝ (fun z => (q z).im) z = imCLM.comp (fderiv ℝ q z) := (imCLM.hasFDerivAt.comp z hd).fderiv
    rw [e3, e4]
    simp [dC, Complex.mul_re]
  simp only [h3]
  rw [integral_const_mul, integral_add i1 i2, e1, e2]
  simp

variable (R : RefSurface)

/-- The integral of a function with support in a compact part of a chart. -/
theorem integral_chart {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {K : Set ℂ} (hKt : K ⊆ χ.target)
    {F : R.X → ℝ} (hF : Continuous F) (h0 : ∀ x ∉ χ.symm '' K, F x = 0) {G : ℂ → ℝ}
    (hG : ∀ z ∈ χ.target, G z = R.h.dens χ z * F (χ.symm z)) (hG0 : ∀ z ∉ χ.target, G z = 0) :
    ∫ x, F x ∂R.area = ∫ z, G z := by
  have hoff : ∀ x ∉ χ.source ∩ χ ⁻¹' χ.target, F x = 0 := fun x hx => h0 x (by
    rintro ⟨z, hz, rfl⟩
    exact hx ⟨χ.map_target (hKt hz), χ.map_source (χ.map_target (hKt hz))⟩)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
    R.isArea.setIntegral_eq hχ χ.open_target subset_rfl hF,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hG0]
  exact setIntegral_congr_fun χ.open_target.measurableSet fun z hz => (hG z hz).symm

/-- A finite partition of unity by functions with compact support in the charts. -/
theorem exists_partition : ∃ (t : Finset R.X) (K : R.X → Set ℂ) (φ : R.X → R.X → ℝ),
    (∀ p, IsCompact (K p) ∧ K p ⊆ (chartAt ℂ p).target ∧ SmoothFun (φ p) ∧
      ∀ x ∉ (chartAt ℂ p).symm '' K p, φ p x = 0) ∧ ∀ x, ∑ p ∈ t, φ p x = 1 := by
  classical
  have hr (p : R.X) : ∃ r > 0, Metric.closedBall (chartAt ℂ p p) (2 * r) ⊆ (chartAt ℂ p).target := by
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))
    exact ⟨r / 2, by positivity, by rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]⟩
  choose r hr0 hrt using hr
  let U : R.X → Set R.X := fun p =>
    (chartAt ℂ p).source ∩ chartAt ℂ p ⁻¹' Metric.ball (chartAt ℂ p p) (r p)
  have hU (p : R.X) : U p ∈ 𝓝 p := Filter.inter_mem (chart_source_mem_nhds ℂ p)
    (((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).preimage_mem_nhds
      (Metric.ball_mem_nhds _ (hr0 p)))
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  let β : (p : R.X) → ContDiffBump (chartAt ℂ p p) := fun p =>
    ⟨r p, 2 * r p, hr0 p, by linarith [hr0 p]⟩
  let φ : R.X → R.X → ℝ := fun p => LaughlinSurface.ext (chartAt ℂ p) (β p)
  have hβ0 : ∀ p, ∀ z ∉ Metric.closedBall (chartAt ℂ p p) (2 * r p), β p z = 0 := fun p z hz =>
    (β p).zero_of_le_dist (not_le.1 fun h => hz (Metric.mem_closedBall.2 h)).le
  have hφ : ∀ p, SmoothFun (φ p) := fun p =>
    ext_smooth (holChart_chartAt p) (β p).contDiff (isCompact_closedBall _ _) (hrt p) (hβ0 p)
  have hφ0 : ∀ p x, 0 ≤ φ p x := fun p x => by
    simp only [φ, LaughlinSurface.ext]
    split_ifs
    · exact (β p).nonneg
    · exact le_rfl
  let S : R.X → ℝ := fun x => ∑ p ∈ t, φ p x
  have hS : ∀ x, S x ≠ 0 := fun x => by
    have hx : x ∈ ⋃ p ∈ t, U p := by rw [ht]; trivial
    simp only [mem_iUnion] at hx
    obtain ⟨p, hp, h1, h2⟩ := hx
    have h3 : φ p x = 1 := by
      simp only [φ]
      rw [ext_of_mem _ h1]
      exact (β p).one_of_mem_closedBall (Metric.ball_subset_closedBall h2)
    have h4 : φ p x ≤ S x := Finset.single_le_sum (f := fun p => φ p x) (fun q _ => hφ0 q x) hp
    rw [h3] at h4
    linarith
  refine ⟨t, fun p => Metric.closedBall (chartAt ℂ p p) (2 * r p), fun p x => φ p x / S x,
    fun p => ⟨isCompact_closedBall _ _, hrt p, fun χ hχ => ?_, fun x hx => ?_⟩, fun x => ?_⟩
  · exact (hφ p χ hχ).div (ContDiffOn.sum fun q _ => hφ q χ hχ) fun z _ => hS _
  · have h1 : φ p x = 0 := by
      simp only [φ, LaughlinSurface.ext]
      split_ifs with h
      · exact hβ0 p _ fun hm => hx ⟨_, hm, (chartAt ℂ p).left_inv h⟩
      · rfl
    change φ p x / S x = 0
    rw [h1, zero_div]
  · rw [← Finset.sum_div]
    exact div_self (hS x)

/-- One term of the partition. -/
theorem integral_piece {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {K : Set ℂ} (hK : IsCompact K)
    (hKt : K ⊆ χ.target) {φ : R.X → ℝ} (hφ : SmoothFun φ) (h0 : ∀ x ∉ χ.symm '' K, φ x = 0)
    {a : OpenPartialHomeomorph R.X ℂ → ℂ → ℂ} (ha : IsForm a) :
    ∫ x, (φ x * div R.h a x + ip R.h (dForm hφ).1 a x) ∂R.area = 0 := by
  have hKc : IsClosed (χ.symm '' K) := (hK.image_of_continuousOn (χ.continuousOn_symm.mono hKt)).isClosed
  have hf : ContDiffOn ℝ ∞ (fun z => (φ (χ.symm z) : ℂ) * a χ z) χ.target :=
    (ofRealCLM.contDiff.comp_contDiffOn (hφ χ hχ)).mul (ha.smooth χ hχ)
  have hf0 : ∀ z ∈ χ.target, z ∉ K → (φ (χ.symm z) : ℂ) * a χ z = 0 := fun z hz hzK => by
    rw [h0 _ ?_, ofReal_zero, zero_mul]
    rintro ⟨w, hw, hwz⟩
    rw [← χ.right_inv hz, ← hwz, χ.right_inv (hKt hw)] at hzK
    exact hzK hw
  obtain ⟨q1, q2, q3, q4⟩ := zero_ext χ.open_target hK hKt hf hf0
  have hoff : ∀ x ∉ χ.symm '' K, φ x * div R.h a x + ip R.h (dForm hφ).1 a x = 0 := fun x hx => by
    have h1 : (dForm hφ).1 (chartAt ℂ x) (chartAt ℂ x x) = 0 :=
      coef_zero (dForm_isDiff hφ) (by filter_upwards [hKc.isOpen_compl.mem_nhds hx] with y hy using h0 y hy)
        (holChart_chartAt x) (mem_chart_source ℂ x)
    rw [h0 x hx, ip, h1]
    simp
  have hcont : Continuous fun x => φ x * div R.h a x + ip R.h (dForm hφ).1 a x :=
    (hφ.continuous.mul (ha.div_smooth R.h).continuous).add ((isForm _).ip_continuous ha R.h)
  rw [integral_chart R hχ hKt hcont hoff
    (G := fun z => 4 * (dC (χ.target.indicator fun z => (φ (χ.symm z) : ℂ) * a χ z) z).re), integral_const_mul,
    integral_dC q1 q2, mul_zero]
  · intro z hz
    have hd := (R.h.pos χ hχ z hz).ne'
    have e1 := differentiableAt_coe hφ hχ hz
    have e2 := ha.differentiableAt hχ hz
    have e3 : dC (fun ζ => (φ (χ.symm ζ) : ℂ)) z = conj ((dForm hφ).1 χ z) := by
      have h1 : HasFDerivAt (fun ζ => (φ (χ.symm ζ) : ℂ)) (ofRealCLM.comp (fderiv ℝ (fun ζ => φ (χ.symm ζ)) z)) z :=
        ofRealCLM.hasFDerivAt.comp z ((hφ.contDiffAt hχ hz).differentiableAt (by simp)).hasFDerivAt
      change _ = conj (dbarC (fun ζ => (φ (χ.symm ζ) : ℂ)) z)
      rw [dC, dbarC, h1.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply, map_mul, map_add, conj_I, conj_ofReal,
        map_div₀, map_one, map_ofNat]
      ring
    rw [dC_congr (q3 z hz), dC_mul e1 e2, e3, ha.div_chart R.h hχ (χ.map_target hz),
      (isForm _).ip_chart ha R.h hχ (χ.map_target hz), χ.right_inv hz, add_re, re_ofReal_mul]
    field_simp
    ring
  · intro z hz
    rw [dC_congr (q4 z hz)]
    simp [dC]

/-- **The integral of a divergence vanishes.** -/
theorem integral_div {a : OpenPartialHomeomorph R.X ℂ → ℂ → ℂ} (ha : IsForm a) : ∫ x, div R.h a x ∂R.area = 0 := by
  obtain ⟨t, K, φ, h1, h2⟩ := exists_partition R
  have : IsFiniteMeasure R.area := R.h.finite_area R.isArea
  have hs := fun p => (h1 p).2.2.1
  have h3 : ∀ x, div R.h a x = ∑ p ∈ t, (φ p x * div R.h a x + ip R.h (dForm (hs p)).1 a x) := by
    intro x
    have h4 := isDiff_sum t (a := fun p => dForm (hs p)) fun p _ => dForm_isDiff (hs p)
    have h5 : (∑ p ∈ t, dForm (hs p)).1 (chartAt ℂ x) (chartAt ℂ x x) = 0 := by
      rw [h4.2 _ (holChart_chartAt x) _ (mem_chart_target ℂ x)]
      simp only [h2, ofReal_one, dbarC_const]
    have h6 : (∑ p ∈ t, dForm (hs p)).1 (chartAt ℂ x) (chartAt ℂ x x) =
        ∑ p ∈ t, (dForm (hs p)).1 (chartAt ℂ x) (chartAt ℂ x x) := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_apply]
    have h7 : ∑ p ∈ t, ip R.h (dForm (hs p)).1 a x = 0 := by
      have h8 : ∑ p ∈ t, ip R.h (dForm (hs p)).1 a x =
          4 * (conj ((∑ p ∈ t, dForm (hs p)).1 (chartAt ℂ x) (chartAt ℂ x x)) *
            a (chartAt ℂ x) (chartAt ℂ x x)).re / R.h.dens (chartAt ℂ x) (chartAt ℂ x x) := by
        rw [h6, map_sum, Finset.sum_mul, Complex.re_sum, Finset.mul_sum, Finset.sum_div]
        rfl
      rw [h8, h5, map_zero, zero_mul, zero_re, mul_zero, zero_div]
    rw [Finset.sum_add_distrib, h7, add_zero, ← Finset.sum_mul, h2, one_mul]
  have hint : ∀ p, Integrable (fun x => φ p x * div R.h a x + ip R.h (dForm (hs p)).1 a x) R.area := fun p =>
    (((hs p).continuous.mul (ha.div_smooth R.h).continuous).add
      ((isForm _).ip_continuous ha R.h)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_congr_ae (Filter.Eventually.of_forall h3), integral_finsetSum t fun p _ => hint p]
  exact Finset.sum_eq_zero fun p _ =>
    integral_piece R (holChart_chartAt p) (h1 p).1 (h1 p).2.1 (hs p) (h1 p).2.2.2 ha

/-- **The harmonic representative** of a closed form. -/
theorem exists_harmonic (a : closedForms R.X) : ∃ (f : R.X → ℝ) (hf : SmoothFun f),
    ∀ χ, HolChart χ → ∀ z ∈ χ.target, dC ((a + dForm hf).1 χ) z = 0 := by
  obtain ⟨C, hC⟩ := exists_poisson_surface R.h R.area R.isArea
  obtain ⟨u, h1, -, h2, -⟩ := hC (fun x => -div R.h a.1 x) (fun χ hχ => ((isForm a).div_smooth R.h χ hχ).neg)
    (by rw [integral_neg, integral_div R (isForm a), neg_zero])
  refine ⟨u, h1, fun χ hχ z hz => ?_⟩
  have h3 : (a + dForm h1).1 χ = fun ζ => a.1 χ ζ + (dForm h1).1 χ ζ := rfl
  rw [h3, dC_add (form_differentiableAt a hχ hz) (form_differentiableAt _ hχ hz)]
  have h4 : ContDiffAt ℝ 2 (fun ζ => u (χ.symm ζ)) z := (h1.contDiffAt hχ hz).of_le (by simp)
  have h5 := laplacian_eq_dC_dbarC (contDiffAt_ofReal h4)
  rw [← laplacian_ofReal h4, h2 χ hχ z hz, (isForm a).div_chart R.h hχ (χ.map_target hz), χ.right_inv hz] at h5
  have hd := (R.h.pos χ hχ z hz).ne'
  have h6 : R.h.dens χ z * -(4 * (dC (a.1 χ) z).re / R.h.dens χ z) = -(4 * (dC (a.1 χ) z).re) := by
    field_simp
  rw [h6] at h5
  have h7 : dC (a.1 χ) z = ((dC (a.1 χ) z).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using a.2.2.2 χ hχ z hz
  change dC (a.1 χ) z + dC (dbarC fun ζ => (u (χ.symm ζ) : ℂ)) z = 0
  push_cast at h5
  rw [h7]
  linear_combination (-1 / 4 : ℂ) * h5

end Local

end Harmonic

end LaughlinBerry
