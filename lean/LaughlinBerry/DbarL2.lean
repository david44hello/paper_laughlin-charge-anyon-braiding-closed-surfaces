-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import LaughlinDefs
public import LaughlinSurface.Surface
public import LaughlinSurface.Calculus
public import LaughlinSurface.Calculus2
public import LaughlinSurface.PointWeight
public import LaughlinBerry.Harmonic
public import LaughlinBerry.Solve
public import LaughlinBerry.Poisson
public import LaughlinBerry.PointFamily

@[expose] public section

/-!
# The `L²` estimate for `∂̄` on a compact Riemann surface

The proof of `DbarL2Estimate`: if the curvature of the line twisted by the inverse of the canonical line is at least
`c > 0` times the area form, then every smooth `(0,1)`-form `f` with values in the line is `∂̄ s` for a smooth section
`s` with `‖s‖² ≤ c⁻¹ ‖f‖²`. The proof has three steps.

1. **The inequality for the formal adjoint** (`adjBound`): `c ∫ |g|² ≤ ∫ |adj g|²` for every smooth form `g`. It
   follows from the identity of Bochner and Kodaira in one chart (`plane_identity`), because the integral of the
   divergence of a smooth scalar `(0,1)`-form is zero (`integral_sdiv`). The line `E ⊗ K⁻¹` is not constructed, two
   scalar forms do its work. The same divergence gives `∫ ⟨∂̄ s, g⟩ = ∫ ⟨s, adj g⟩` (`adjoint`).
2. **The weak solution** (`weakSolution`): by the inequality and the Hahn-Banach theorem there is a
   square-integrable `u` with `‖u‖² ≤ c⁻¹ ‖f‖²` and `⟨u, adj g⟩ = ⟨f, g⟩` for every smooth form `g`.
3. **Regularity** (`dbarL2Estimate`): in every chart `u` solves `∂̄ u = f` weakly (`weak_chart`), so it is smooth
   there (`planar`), and the smooth components fit together to a section (`exists_section`).

`dbarL2Estimate_holds` is the result, without a hypothesis.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace Laplacian
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

namespace DbarL2

/-! ### The formal adjoint -/

section Adj

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}

open Classical in
/-- The formal adjoint of `∂̄`: `adj g = -(2 / (w dens)) ∂_z (w g)`, in components. -/
def adj (w : E.HermWeight) (h : SurfMetric X) (g : E.ι → X → ℂ) (i : E.ι) (x : X) : ℂ :=
  if x ∈ (E.chart i).source then
    ((-(2 / (w.w i x * h.dens (E.chart i) (E.chart i x))) : ℝ) : ℂ) *
      dC (fun z => (w.w i ((E.chart i).symm z) : ℂ) * g i ((E.chart i).symm z)) (E.chart i x)
  else 0

theorem adj_of_mem (w : E.HermWeight) (h : SurfMetric X) (g : E.ι → X → ℂ) {i : E.ι} {x : X}
    (hx : x ∈ (E.chart i).source) : adj w h g i x =
      ((-(2 / (w.w i x * h.dens (E.chart i) (E.chart i x))) : ℝ) : ℂ) *
        dC (fun z => (w.w i ((E.chart i).symm z) : ℂ) * g i ((E.chart i).symm z)) (E.chart i x) := ite_eq_left hx

theorem adj_of_notMem (w : E.HermWeight) (h : SurfMetric X) (g : E.ι → X → ℂ) {i : E.ι} {x : X}
    (hx : x ∉ (E.chart i).source) : adj w h g i x = 0 := ite_eq_right hx

/-- The product of weight and form in a chart, as a smooth function. -/
theorem weight_form_smooth (w : E.HermWeight) {g : E.ι → X → ℂ} (hg : E.IsForm g) (i : E.ι) :
    ContDiffOn ℝ ∞ (fun z => (w.w i ((E.chart i).symm z) : ℂ) * g i ((E.chart i).symm z)) (E.chart i).target :=
  (ofRealCLM.contDiff.comp_contDiffOn (w.smooth i)).mul (hg.smooth i)

/-- `adj g` is a smooth section. -/
theorem adj_isSection (w : E.HermWeight) (h : SurfMetric X) {g : E.ι → X → ℂ} (hg : E.IsForm g) :
    E.IsSection (adj w h g) where
  smooth i := by
    have hc := E.chart_hol i
    have h1 : ContDiffOn ℝ ∞ (fun z => ((-(2 / (w.w i ((E.chart i).symm z) * h.dens (E.chart i) z)) : ℝ) : ℂ) *
        dC (fun z => (w.w i ((E.chart i).symm z) : ℂ) * g i ((E.chart i).symm z)) z) (E.chart i).target := by
      refine (ofRealCLM.contDiff.comp_contDiffOn ?_).mul
        (contDiffOn_dC (E.chart i).open_target (weight_form_smooth w hg i))
      refine (contDiffOn_const.div ((w.smooth i).mul (h.smooth _ hc)) fun z hz => ?_).neg
      exact (mul_pos (w.pos i _ ((E.chart i).map_target hz)) (h.pos _ hc z hz)).ne'
    refine h1.congr fun z hz => ?_
    rw [adj_of_mem w h g ((E.chart i).map_target hz), (E.chart i).right_inv hz]
  change i j x hx := by
    obtain ⟨hi, hj⟩ := hx
    set c := E.chart i with hcdef
    set c' := E.chart j with hcdef'
    set φ : ℂ → ℂ := fun z => c' (c.symm z) with hφ
    set G : ℂ → ℂ := fun z => E.g i j (c.symm z) with hG
    set P : ℂ → ℂ := fun z => (w.w j (c'.symm z) : ℂ) * g j (c'.symm z) with hP
    have han : AnalyticAt ℂ φ (c x) := trans_analyticAt (E.chart_hol i) (E.chart_hol j) hi hj
    have hφx : φ (c x) = c' x := by simp only [hφ, c.left_inv hi]
    have hO := (c.symm.trans c').open_source.mem_nhds (mem_trans_source hi hj)
    have hGa : AnalyticAt ℂ G (c x) := (E.g_hol i j).analyticAt hO
    have hG0 : G (c x) ≠ 0 := by
      simp only [hG, c.left_inv hi]; exact E.g_ne i j x ⟨hi, hj⟩
    have hPd : DifferentiableAt ℝ P (φ (c x)) := by
      rw [hφx]
      exact ((weight_form_smooth w hg j).contDiffAt (c'.open_target.mem_nhds (c'.map_source hj))).differentiableAt
        (by simp)
    have hq : DifferentiableAt ℂ (fun z => deriv φ z * (G z)⁻¹) (c x) :=
      han.deriv.differentiableAt.mul (hGa.differentiableAt.inv hG0)
    have hev : (fun z => (w.w i (c.symm z) : ℂ) * g i (c.symm z)) =ᶠ[𝓝 (c x)]
        fun z => conj (deriv φ z * (G z)⁻¹) * P (φ z) := by
      filter_upwards [ev_trans (c' := c') hi hj, hGa.continuousAt.eventually_ne hG0, c.open_target.mem_nhds
        (c.map_source hi)] with z hz hz0 hzt
      have e1 := w.change i j _ hz.1
      have e2 := hg.change i j _ hz.1
      rw [c.right_inv hzt] at e2
      have e3 : (‖E.g i j (c.symm z)‖ : ℂ) ^ 2 = conj (G z) * G z := by rw [conj_mul']
      have hz1 : conj (G z) ≠ 0 := (map_ne_zero _).2 hz0
      simp only [hP, hφ, hz.2, e1, e2]
      push_cast
      rw [e3]
      simp only [map_mul, map_inv₀]
      change _ = _ * (_ * g j (c.symm z))
      simp only [hG] at hz1 ⊢
      field_simp
      ring
    have hcomp : DifferentiableAt ℝ (fun z => P (φ z)) (c x) :=
      DifferentiableAt.comp (g := P) (c x) hPd (han.differentiableAt.restrictScalars ℝ)
    rw [adj_of_mem w h g hi, adj_of_mem w h g hj, dC_congr hev,
      dC_mul (F := fun z => conj (deriv φ z * (G z)⁻¹)) (G := fun z => P (φ z))
        (conjCLE.differentiableAt.comp (c x) (hq.restrictScalars ℝ)) hcomp,
      dC_conj_hol hq, dC_comp_hol hPd han.differentiableAt, hφx, w.change i j x ⟨hi, hj⟩,
      h.change _ _ (E.chart_hol i) (E.chart_hol j) x ⟨hi, hj⟩]
    have hd := (h.pos _ (E.chart_hol j) _ (c'.map_source hj)).ne'
    have hw := (w.pos i x hi).ne'
    have hdφ : deriv φ (c x) ≠ 0 := deriv_trans_ne h (E.chart_hol i) (E.chart_hol j) hi hj
    have hGx : G (c x) = E.g i j x := by simp only [hG, c.left_inv hi]
    rw [hGx] at hG0 ⊢
    have hd' : (h.dens c' (c' x) : ℂ) ≠ 0 := by exact_mod_cast hd
    have hw' : (w.w i x : ℂ) ≠ 0 := by exact_mod_cast hw
    have c1 : conj (E.g i j x) ≠ 0 := (map_ne_zero _).2 hG0
    have c2 : conj (deriv φ (c x)) ≠ 0 := (map_ne_zero _).2 hdφ
    push_cast
    rw [← conj_mul' (E.g i j x), ← conj_mul' (deriv φ (c x))]
    simp only [map_mul, map_inv₀]
    field_simp
    ring
  zero i x hx := adj_of_notMem w h g hx

end Adj

/-- The statement of **the inequality for the formal adjoint**. It is proved in `adjBound`. -/
def AdjBound : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
    (h : SurfMetric X) (μ : Measure X) (_ : h.IsArea μ)
    (E : HolLine X) (w : E.HermWeight) (c : ℝ), 0 < c → w.TwistedCurvGE h c →
    ∀ g, E.IsForm g → c * ∫ x, w.nsqForm h g x ∂μ ≤ ∫ x, w.nsq (adj w h g) x ∂μ

/-! ### The divergence of a real form on a surface with an area measure

`Harmonic.integral_div` is the same for a `RefSurface`. Here is the proof for `X`, `h` and `μ`. -/

section Divergence

open Harmonic HigherGenus

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [MeasurableSpace X] [BorelSpace X] {h : SurfMetric X} {μ : Measure X}

omit [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] in
/-- The integral of a function with support in a compact part of a chart. -/
theorem chart_integral (hμ : h.IsArea μ) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {K : Set ℂ}
    (hKt : K ⊆ χ.target) {F : X → ℝ} (hF : Continuous F) (h0 : ∀ x ∉ χ.symm '' K, F x = 0) {G : ℂ → ℝ}
    (hG : ∀ z ∈ χ.target, G z = h.dens χ z * F (χ.symm z)) (hG0 : ∀ z ∉ χ.target, G z = 0) :
    ∫ x, F x ∂μ = ∫ z, G z := by
  have hoff : ∀ x ∉ χ.source ∩ χ ⁻¹' χ.target, F x = 0 := fun x hx => h0 x (by
    rintro ⟨z, hz, rfl⟩
    exact hx ⟨χ.map_target (hKt hz), χ.map_source (χ.map_target (hKt hz))⟩)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
    hμ.setIntegral_eq hχ χ.open_target subset_rfl hF,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hG0]
  exact setIntegral_congr_fun χ.open_target.measurableSet fun z hz => (hG z hz).symm

omit [MeasurableSpace X] [BorelSpace X] in
/-- A finite partition of unity by functions with compact support in the charts. -/
theorem partition (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] : ∃ (t : Finset X) (K : X → Set ℂ) (φ : X → X → ℝ),
    (∀ p, IsCompact (K p) ∧ K p ⊆ (chartAt ℂ p).target ∧ SmoothFun (φ p) ∧
      ∀ x ∉ (chartAt ℂ p).symm '' K p, φ p x = 0) ∧ ∀ x, ∑ p ∈ t, φ p x = 1 := by
  classical
  have hr (p : X) : ∃ r > 0, Metric.closedBall (chartAt ℂ p p) (2 * r) ⊆ (chartAt ℂ p).target := by
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))
    exact ⟨r / 2, by positivity, by rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]⟩
  choose r hr0 hrt using hr
  let U : X → Set X := fun p =>
    (chartAt ℂ p).source ∩ chartAt ℂ p ⁻¹' Metric.ball (chartAt ℂ p p) (r p)
  have hU (p : X) : U p ∈ 𝓝 p := Filter.inter_mem (chart_source_mem_nhds ℂ p)
    (((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).preimage_mem_nhds
      (Metric.ball_mem_nhds _ (hr0 p)))
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  let β : (p : X) → ContDiffBump (chartAt ℂ p p) := fun p =>
    ⟨r p, 2 * r p, hr0 p, by linarith [hr0 p]⟩
  let φ : X → X → ℝ := fun p => LaughlinSurface.ext (chartAt ℂ p) (β p)
  have hβ0 : ∀ p, ∀ z ∉ Metric.closedBall (chartAt ℂ p p) (2 * r p), β p z = 0 := fun p z hz =>
    (β p).zero_of_le_dist (not_le.1 fun h => hz (Metric.mem_closedBall.2 h)).le
  have hφ : ∀ p, SmoothFun (φ p) := fun p =>
    ext_smooth (holChart_chartAt p) (β p).contDiff (isCompact_closedBall _ _) (hrt p) (hβ0 p)
  have hφ0 : ∀ p x, 0 ≤ φ p x := fun p x => by
    simp only [φ, LaughlinSurface.ext]
    split_ifs
    · exact (β p).nonneg
    · exact le_rfl
  let S : X → ℝ := fun x => ∑ p ∈ t, φ p x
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

omit [CompactSpace X] in
/-- One term of the partition. -/
theorem div_piece (hμ : h.IsArea μ) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {K : Set ℂ}
    (hK : IsCompact K) (hKt : K ⊆ χ.target) {φ : X → ℝ} (hφ : SmoothFun φ) (h0 : ∀ x ∉ χ.symm '' K, φ x = 0)
    {a : OpenPartialHomeomorph X ℂ → ℂ → ℂ} (ha : Harmonic.IsForm a) :
    ∫ x, (φ x * div h a x + Harmonic.ip h (dForm hφ).1 a x) ∂μ = 0 := by
  have hKc : IsClosed (χ.symm '' K) := (hK.image_of_continuousOn (χ.continuousOn_symm.mono hKt)).isClosed
  have hf : ContDiffOn ℝ ∞ (fun z => (φ (χ.symm z) : ℂ) * a χ z) χ.target :=
    (ofRealCLM.contDiff.comp_contDiffOn (hφ χ hχ)).mul (ha.smooth χ hχ)
  have hf0 : ∀ z ∈ χ.target, z ∉ K → (φ (χ.symm z) : ℂ) * a χ z = 0 := fun z hz hzK => by
    rw [h0 _ ?_, ofReal_zero, zero_mul]
    rintro ⟨w, hw, hwz⟩
    rw [← χ.right_inv hz, ← hwz, χ.right_inv (hKt hw)] at hzK
    exact hzK hw
  obtain ⟨q1, q2, q3, q4⟩ := zero_ext χ.open_target hK hKt hf hf0
  have hoff : ∀ x ∉ χ.symm '' K, φ x * div h a x + Harmonic.ip h (dForm hφ).1 a x = 0 := fun x hx => by
    have h1 : (dForm hφ).1 (chartAt ℂ x) (chartAt ℂ x x) = 0 :=
      coef_zero (dForm_isDiff hφ) (by filter_upwards [hKc.isOpen_compl.mem_nhds hx] with y hy using h0 y hy)
        (holChart_chartAt x) (mem_chart_source ℂ x)
    rw [h0 x hx, Harmonic.ip, h1]
    simp
  have hcont : Continuous fun x => φ x * div h a x + Harmonic.ip h (dForm hφ).1 a x :=
    (hφ.continuous.mul (ha.div_smooth h).continuous).add ((isForm _).ip_continuous ha h)
  rw [chart_integral hμ hχ hKt hcont hoff
    (G := fun z => 4 * (dC (χ.target.indicator fun z => (φ (χ.symm z) : ℂ) * a χ z) z).re), integral_const_mul,
    integral_dC q1 q2, mul_zero]
  · intro z hz
    have hd := (h.pos χ hχ z hz).ne'
    have e1 := differentiableAt_coe hφ hχ hz
    have e2 := ha.differentiableAt hχ hz
    have e3 : dC (fun ζ => (φ (χ.symm ζ) : ℂ)) z = conj ((dForm hφ).1 χ z) :=
      dC_real ((hφ.contDiffAt hχ hz).differentiableAt (by simp))
    rw [dC_congr (q3 z hz), dC_mul e1 e2, e3, ha.div_chart h hχ (χ.map_target hz),
      (isForm _).ip_chart ha h hχ (χ.map_target hz), χ.right_inv hz, add_re, re_ofReal_mul]
    field_simp
    ring
  · intro z hz
    rw [dC_congr (q4 z hz)]
    simp [dC]

/-- The integral of the divergence of a real form vanishes. -/
theorem integral_div_area (hμ : h.IsArea μ) {a : OpenPartialHomeomorph X ℂ → ℂ → ℂ} (ha : Harmonic.IsForm a) :
    ∫ x, div h a x ∂μ = 0 := by
  obtain ⟨t, K, φ, h1, h2⟩ := partition X
  have : IsFiniteMeasure μ := h.finite_area hμ
  have hs := fun p => (h1 p).2.2.1
  have h3 : ∀ x, div h a x = ∑ p ∈ t, (φ p x * div h a x + Harmonic.ip h (dForm (hs p)).1 a x) := by
    intro x
    have h4 := isDiff_sum t (a := fun p => dForm (hs p)) fun p _ => dForm_isDiff (hs p)
    have h5 : (∑ p ∈ t, dForm (hs p)).1 (chartAt ℂ x) (chartAt ℂ x x) = 0 := by
      rw [h4.2 _ (holChart_chartAt x) _ (mem_chart_target ℂ x)]
      simp only [h2, ofReal_one, dbarC_const]
    have h6 : (∑ p ∈ t, dForm (hs p)).1 (chartAt ℂ x) (chartAt ℂ x x) =
        ∑ p ∈ t, (dForm (hs p)).1 (chartAt ℂ x) (chartAt ℂ x x) := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_apply]
    have h7 : ∑ p ∈ t, Harmonic.ip h (dForm (hs p)).1 a x = 0 := by
      have h8 : ∑ p ∈ t, Harmonic.ip h (dForm (hs p)).1 a x =
          4 * (conj ((∑ p ∈ t, dForm (hs p)).1 (chartAt ℂ x) (chartAt ℂ x x)) *
            a (chartAt ℂ x) (chartAt ℂ x x)).re / h.dens (chartAt ℂ x) (chartAt ℂ x x) := by
        rw [h6, map_sum, Finset.sum_mul, Complex.re_sum, Finset.mul_sum, Finset.sum_div]
        rfl
      rw [h8, h5, map_zero, zero_mul, zero_re, mul_zero, zero_div]
    rw [Finset.sum_add_distrib, h7, add_zero, ← Finset.sum_mul, h2, one_mul]
  have hint : ∀ p, Integrable (fun x => φ p x * div h a x + Harmonic.ip h (dForm (hs p)).1 a x) μ := fun p =>
    (((hs p).continuous.mul (ha.div_smooth h).continuous).add
      ((isForm _).ip_continuous ha h)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_congr_ae (Filter.Eventually.of_forall h3), integral_finsetSum t fun p _ => hint p]
  exact Finset.sum_eq_zero fun p _ =>
    div_piece hμ (holChart_chartAt p) (h1 p).1 (h1 p).2.1 (hs p) (h1 p).2.2.2 ha

end Divergence

/-! ### Scalar forms in the charts of a line -/

section Scalar

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}

variable (E) in
/-- A smooth scalar `(0,1)`-form `a i · dz̄`, given by its components in the charts of the line `E`. -/
structure IsScalarForm (a : E.ι → X → ℂ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun z => a i ((E.chart i).symm z)) (E.chart i).target
  change : ∀ i j, ∀ x ∈ (E.chart i).source ∩ (E.chart j).source, a i x =
    conj (deriv (fun z => E.chart j ((E.chart i).symm z)) (E.chart i x)) * a j x

variable (E) in
/-- The divergence `(2 / dens) ∂_z a` of a scalar form. For scalar forms it does not depend on the chart. -/
def sdiv (h : SurfMetric X) (a : E.ι → X → ℂ) (x : X) : ℂ :=
  ((2 / h.dens (E.chart (E.idx x)) (E.chart (E.idx x) x) : ℝ) : ℂ) *
    dC (fun z => a (E.idx x) ((E.chart (E.idx x)).symm z)) (E.chart (E.idx x) x)

variable (E) in
/-- The coefficients of a scalar form in all holomorphic charts. -/
def allCharts (a : E.ι → X → ℂ) (χ : OpenPartialHomeomorph X ℂ) (z : ℂ) : ℂ :=
  a (E.idx (χ.symm z)) (χ.symm z) * conj (deriv (fun ζ => E.chart (E.idx (χ.symm z)) (χ.symm ζ)) z)

/-- The coefficient can be computed with every chart of the line around the point: `IsScalarForm.change` and
`deriv_trans_trans`. -/
theorem allCharts_eq {a : E.ι → X → ℂ} (ha : IsScalarForm E a) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ)
    {i : E.ι} {x : X} (hx : x ∈ χ.source) (hi : x ∈ (E.chart i).source) :
    allCharts E a χ (χ x) = a i x * conj (deriv (fun ζ => E.chart i (χ.symm ζ)) (χ x)) := by
  have hk := E.idx_mem x
  rw [allCharts, χ.left_inv hx, ha.change (E.idx x) i x ⟨hk, hi⟩,
    deriv_trans_trans hχ (E.chart_hol (E.idx x)) (E.chart_hol i) hx hk hi, map_mul]
  ring

/-- In the charts of the line the coefficients are the given ones. -/
theorem allCharts_chart {a : E.ι → X → ℂ} (ha : IsScalarForm E a) (i : E.ι) {z : ℂ}
    (hz : z ∈ (E.chart i).target) : allCharts E a (E.chart i) z = a i ((E.chart i).symm z) := by
  have hx := (E.chart i).map_target hz
  have h1 := allCharts_eq ha (E.chart_hol i) hx hx
  rwa [deriv_trans_self hx, map_one, mul_one, (E.chart i).right_inv hz] at h1

theorem allCharts_isForm {a : E.ι → X → ℂ} (ha : IsScalarForm E a) : Harmonic.IsForm (allCharts E a) where
  smooth χ hχ z hz := by
    set x := χ.symm z with hx
    have hxs : x ∈ χ.source := χ.map_target hz
    have hzx : χ x = z := χ.right_inv hz
    have hi := E.idx_mem x
    set c := E.chart (E.idx x) with hc
    have han := trans_analyticAt hχ (E.chart_hol (E.idx x)) hxs hi
    rw [hzx] at han
    have h1 : ContDiffAt ℝ ∞ (fun ζ => a (E.idx x) (c.symm ζ)) ((fun ζ => c (χ.symm ζ)) z) :=
      (ha.smooth (E.idx x)).contDiffAt (c.open_target.mem_nhds (c.map_source hi))
    have h2 : ContDiffAt ℝ ∞ (fun ζ => (fun ξ => a (E.idx x) (c.symm ξ)) (c (χ.symm ζ)) *
        conj (deriv (fun ζ => c (χ.symm ζ)) ζ)) z :=
      (ContDiffAt.comp (g := fun ξ => a (E.idx x) (c.symm ξ)) z h1 ((han.contDiffAt (n := ∞)).restrict_scalars ℝ)).mul
        (conjCLE.contDiff.contDiffAt.comp z ((han.deriv.contDiffAt (n := ∞)).restrict_scalars ℝ))
    have hev := ev_trans (c' := c) hxs hi
    rw [hzx] at hev
    refine (h2.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hev, χ.open_target.mem_nhds hz] with ζ hζ hζt
    have h3 := allCharts_eq ha hχ hζ.1.1 hζ.1.2
    rw [χ.right_inv hζt] at h3
    simp only [hζ.2]
    exact h3
  change χ χ' hχ hχ' x hx := by
    have hi := E.idx_mem x
    rw [allCharts_eq ha hχ hx.1 hi, allCharts_eq ha hχ' hx.2 hi,
      deriv_trans_trans hχ hχ' (E.chart_hol (E.idx x)) hx.1 hx.2 hi, map_mul]
    ring

/-- The divergence in an arbitrary chart of the line: `Harmonic.IsForm.dC_change` and `SurfMetric.change`. -/
theorem sdiv_eq (h : SurfMetric X) {a : E.ι → X → ℂ} (ha : IsScalarForm E a) {i : E.ι} {x : X}
    (hx : x ∈ (E.chart i).source) : sdiv E h a x = ((2 / h.dens (E.chart i) (E.chart i x) : ℝ) : ℂ) *
      dC (fun z => a i ((E.chart i).symm z)) (E.chart i x) := by
  have key (k : E.ι) (hk : x ∈ (E.chart k).source) : dC (fun z => a k ((E.chart k).symm z)) (E.chart k x) =
      dC (allCharts E a (E.chart k)) (E.chart k x) := by
    refine dC_congr ?_
    filter_upwards [(E.chart k).open_target.mem_nhds ((E.chart k).map_source hk)] with z hz
      using (allCharts_chart ha k hz).symm
  have hk := E.idx_mem x
  have hd := (h.pos _ (E.chart_hol i) _ ((E.chart i).map_source hx)).ne'
  have hne := norm_ne_zero_iff.2 (deriv_trans_ne h (E.chart_hol (E.idx x)) (E.chart_hol i) hk hx)
  rw [sdiv, key _ hk, key _ hx, (allCharts_isForm ha).dC_change (E.chart_hol (E.idx x)) (E.chart_hol i) hk hx,
    h.change _ _ (E.chart_hol (E.idx x)) (E.chart_hol i) x ⟨hk, hx⟩, ← mul_assoc, ← ofReal_mul]
  congr 2
  field_simp

theorem sdiv_continuous (h : SurfMetric X) {a : E.ι → X → ℂ} (ha : IsScalarForm E a) : Continuous (sdiv E h a) :=
  continuous_of_forall_chart fun x => by
    obtain ⟨i, hi⟩ := E.cover x
    refine ⟨E.chart i, hi, continuousOn_of_chart ?_⟩
    have h1 : ContinuousOn (fun z => ((2 / h.dens (E.chart i) z : ℝ) : ℂ) *
        dC (fun z => a i ((E.chart i).symm z)) z) (E.chart i).target :=
      (continuous_ofReal.comp_continuousOn (continuousOn_const.div (h.smooth _ (E.chart_hol i)).continuousOn
        fun z hz => (h.pos _ (E.chart_hol i) z hz).ne')).mul
        (contDiffOn_dC (E.chart i).open_target (ha.smooth i)).continuousOn
    refine h1.congr fun z hz => ?_
    rw [sdiv_eq h ha ((E.chart i).map_target hz), (E.chart i).right_inv hz]

/-- The real part of the divergence is half of the real divergence of the library. -/
theorem sdiv_re [IsManifold 𝓘(ℂ) ω X] (h : SurfMetric X) {a : E.ι → X → ℂ} (ha : IsScalarForm E a) (x : X) :
    (sdiv E h a x).re = Harmonic.div h (allCharts E a) x / 2 := by
  have hk := E.idx_mem x
  have h1 : dC (fun z => a (E.idx x) ((E.chart (E.idx x)).symm z)) (E.chart (E.idx x) x) =
      dC (allCharts E a (E.chart (E.idx x))) (E.chart (E.idx x) x) := by
    refine dC_congr ?_
    filter_upwards [(E.chart (E.idx x)).open_target.mem_nhds ((E.chart (E.idx x)).map_source hk)] with z hz
      using (allCharts_chart ha _ hz).symm
  rw [sdiv, h1, re_ofReal_mul, (allCharts_isForm ha).div_chart h (E.chart_hol _) hk]
  ring

theorem IsScalarForm.const_mul {a : E.ι → X → ℂ} (ha : IsScalarForm E a) (t : ℂ) :
    IsScalarForm E fun i x => t * a i x where
  smooth i := contDiffOn_const.mul (ha.smooth i)
  change i j x hx := by simp only [ha.change i j x hx]; ring

theorem sdiv_const_mul (h : SurfMetric X) {a : E.ι → X → ℂ} (ha : IsScalarForm E a) (t : ℂ) (x : X) :
    sdiv E h (fun i x => t * a i x) x = t * sdiv E h a x := by
  have hk := E.idx_mem x
  have h1 : DifferentiableAt ℝ (fun z => a (E.idx x) ((E.chart (E.idx x)).symm z)) (E.chart (E.idx x) x) :=
    ((ha.smooth _).contDiffAt ((E.chart _).open_target.mem_nhds ((E.chart _).map_source hk))).differentiableAt
      (by simp)
  have h2 := dC_mul (F := fun _ => t) (differentiableAt_const _) h1
  have h3 : dC (fun _ => t) (E.chart (E.idx x) x) = 0 := by simp [dC]
  rw [sdiv, h2, h3, sdiv]
  ring

variable [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]

theorem integrable_of_continuous {h : SurfMetric X} {μ : Measure X} (hμ : h.IsArea μ) {V : Type}
    [NormedAddCommGroup V] {F : X → V} (hF : Continuous F) : Integrable F μ := by
  have : IsFiniteMeasure μ := h.finite_area hμ
  exact hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The integral of a divergence vanishes.** -/
theorem integral_sdiv {h : SurfMetric X} {μ : Measure X} (hμ : h.IsArea μ) {a : E.ι → X → ℂ}
    (ha : IsScalarForm E a) : ∫ x, sdiv E h a x ∂μ = 0 := by
  have key {b : E.ι → X → ℂ} (hb : IsScalarForm E b) : ∫ x, (sdiv E h b x).re ∂μ = 0 := by
    simp only [sdiv_re h hb]
    rw [integral_div, integral_div_area hμ (allCharts_isForm hb), zero_div]
  have hi := integrable_of_continuous hμ (sdiv_continuous h ha)
  have h1 := key ha
  have h2 := key (ha.const_mul I)
  simp only [sdiv_const_mul h ha, I_mul_re, integral_neg, neg_eq_zero] at h2
  have h3 := integral_re_add_im hi
  simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im] at h3
  rw [← h3, h1, h2]
  simp

end Scalar

/-! ### The adjoint lemma -/

section Adjoint

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}

/-- The Hermitian product of two line-valued forms at a point, linear in the second one. -/
def ipForm (w : E.HermWeight) (h : SurfMetric X) (f g : E.ι → X → ℂ) (x : X) : ℂ :=
  (w.w (E.idx x) x : ℂ) * (conj (f (E.idx x) x) * g (E.idx x) x) *
    ((2 / h.dens (E.chart (E.idx x)) (E.chart (E.idx x) x) : ℝ) : ℂ)

/-- The scalar form `w s̄ g dz̄` of a section `s` and a form `g`. -/
def pair (w : E.HermWeight) (s g : E.ι → X → ℂ) (i : E.ι) (x : X) : ℂ :=
  (w.w i x : ℂ) * (conj (s i x) * g i x)

/-- The factors `g i j` of `s`, `g` and `w` cancel, the factor of `dz̄` stays. -/
theorem pair_isScalarForm (w : E.HermWeight) {s g : E.ι → X → ℂ} (hs : E.IsSection s) (hg : E.IsForm g) :
    IsScalarForm E (pair w s g) where
  smooth i := (ofRealCLM.contDiff.comp_contDiffOn (w.smooth i)).mul
    ((conjCLE.contDiff.comp_contDiffOn (hs.smooth i)).mul (hg.smooth i))
  change i j x hx := by
    simp only [pair]
    rw [w.change i j x hx, hs.change i j x hx, hg.change i j x hx]
    push_cast
    rw [← conj_mul', map_mul]
    ring

/-- `∂ (conj F) = conj (∂̄ F)`. -/
theorem dC_conj {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z) :
    dC (fun ζ => conj (F ζ)) z = conj (dbarC F z) := by
  have h1 : fderiv ℝ (fun ζ => conj (F ζ)) z = (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ F z) :=
    ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hF.hasFDerivAt).fderiv
  simp only [dC, dbarC, h1, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_mul,
    map_add, conj_I, map_div₀, map_one, map_ofNat]
  ring

/-- `∂̄ (conj F) = conj (∂ F)`. -/
theorem dbarC_conj {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z) :
    dbarC (fun ζ => conj (F ζ)) z = conj (dC F z) := by
  have h1 : fderiv ℝ (fun ζ => conj (F ζ)) z = (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ F z) :=
    ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hF.hasFDerivAt).fderiv
  simp only [dC, dbarC, h1, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_mul,
    map_sub, conj_I, map_div₀, map_one, map_ofNat]
  ring

/-- `(2 / dens) ∂_z (w s̄ g) = ⟨∂̄ s, g⟩ - ⟨s, adj g⟩`: the product rule for `conj s` and `w g`. -/
theorem sdiv_pair (w : E.HermWeight) (h : SurfMetric X) {s g : E.ι → X → ℂ} (hs : E.IsSection s)
    (hg : E.IsForm g) (x : X) :
    sdiv E h (pair w s g) x = ipForm w h (E.dbar s) g x - w.ip s (adj w h g) x := by
  have hx := E.idx_mem x
  set i := E.idx x with hi
  set c := E.chart i with hc
  have hd : (h.dens c (c x) : ℂ) ≠ 0 := by exact_mod_cast (h.pos _ (E.chart_hol i) _ (c.map_source hx)).ne'
  have hw : (w.w i x : ℂ) ≠ 0 := by exact_mod_cast (w.pos i x hx).ne'
  have h1 := hs.differentiableAt i hx
  have h2 : DifferentiableAt ℝ (fun z => (w.w i (c.symm z) : ℂ) * g i (c.symm z)) (c x) :=
    ((weight_form_smooth w hg i).contDiffAt (c.open_target.mem_nhds (c.map_source hx))).differentiableAt (by simp)
  have h3 : (fun z => pair w s g i (c.symm z)) =
      fun z => conj (s i (c.symm z)) * ((w.w i (c.symm z) : ℂ) * g i (c.symm z)) := by
    funext z; simp only [pair]; ring
  rw [sdiv, ← hi, ← hc, h3, dC_mul (F := fun z => conj (s i (c.symm z))) (conjCLE.differentiableAt.comp (c x) h1) h2,
    dC_conj h1, ipForm, HolLine.HermWeight.ip, ← hi, ← hc, HolLine.dbar_of_mem s hx, adj_of_mem w h g hx, ← hc]
  simp only [c.left_inv hx]
  push_cast
  field_simp
  ring

/-- The product of `∂̄ s` and a form is continuous: it is the sum of a divergence and of the product of two
sections. -/
theorem ipForm_continuous (w : E.HermWeight) (h : SurfMetric X) {s g : E.ι → X → ℂ} (hs : E.IsSection s)
    (hg : E.IsForm g) : Continuous (ipForm w h (E.dbar s) g) := by
  have h1 : ipForm w h (E.dbar s) g = fun x => sdiv E h (pair w s g) x + w.ip s (adj w h g) x := by
    funext x; rw [sdiv_pair w h hs hg]; ring
  rw [h1]
  exact (sdiv_continuous h (pair_isScalarForm w hs hg)).add (w.continuous_ip hs (adj_isSection w h hg))

variable [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]

/-- **The adjoint lemma**: `adj` is the formal adjoint of `∂̄`, for every line and every metric on it. -/
theorem adjoint {h : SurfMetric X} {μ : Measure X} (hμ : h.IsArea μ) (w : E.HermWeight) {s g : E.ι → X → ℂ}
    (hs : E.IsSection s) (hg : E.IsForm g) :
    ∫ x, ipForm w h (E.dbar s) g x ∂μ = ∫ x, w.ip s (adj w h g) x ∂μ := by
  have h1 := integral_sdiv hμ (pair_isScalarForm w hs hg)
  simp only [sdiv_pair w h hs hg] at h1
  rw [integral_sub (integrable_of_continuous hμ (ipForm_continuous w h hs hg))
    (integrable_of_continuous hμ (w.continuous_ip hs (adj_isSection w h hg)))] at h1
  exact sub_eq_zero.1 h1

end Adjoint

/-! ### The identity in one chart -/

section Plane

/-- `∂̄ ∂ = ∂ ∂̄`: the second derivative is symmetric. Compare `laplacian_eq_dC_dbarC`. -/
theorem dbarC_dC {F : ℂ → ℂ} {z : ℂ} (hF : ContDiffAt ℝ ∞ F z) : dbarC (dC F) z = dC (dbarC F) z := by
  have hF2 : ContDiffAt ℝ 2 F z := hF.of_le (by simp)
  have hd' : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hv (v : ℂ) : DifferentiableAt ℝ (fun ζ => fderiv ℝ F ζ v) z := hd'.clm_apply (differentiableAt_const _)
  have hv2 (v u : ℂ) : fderiv ℝ (fun ζ => fderiv ℝ F ζ v) z u = fderiv ℝ (fderiv ℝ F) z u v := by
    rw [fderiv_clm_apply hd' (differentiableAt_const _)]
    simp
  have hsymm : fderiv ℝ (fderiv ℝ F) z 1 I = fderiv ℝ (fderiv ℝ F) z I 1 := (hF2.isSymmSndFDerivAt (by simp)) 1 I
  have hdb (u : ℂ) : fderiv ℝ (dbarC F) z u =
      (1 / 2) * (fderiv ℝ (fderiv ℝ F) z u 1 + I * fderiv ℝ (fderiv ℝ F) z u I) := by
    have h1 : HasFDerivAt (dbarC F) ((1 / 2 : ℂ) • (fderiv ℝ (fun ζ => fderiv ℝ F ζ 1) z +
        I • fderiv ℝ (fun ζ => fderiv ℝ F ζ I) z)) z :=
      ((hv 1).hasFDerivAt.add ((hv I).hasFDerivAt.const_mul I)).const_mul (1 / 2 : ℂ)
    rw [h1.fderiv]
    simp only [_root_.smul_apply, _root_.add_apply, hv2, smul_eq_mul]
  have hdc (u : ℂ) : fderiv ℝ (dC F) z u =
      (1 / 2) * (fderiv ℝ (fderiv ℝ F) z u 1 - I * fderiv ℝ (fderiv ℝ F) z u I) := by
    have h1 : HasFDerivAt (dC F) ((1 / 2 : ℂ) • (fderiv ℝ (fun ζ => fderiv ℝ F ζ 1) z -
        I • fderiv ℝ (fun ζ => fderiv ℝ F ζ I) z)) z :=
      ((hv 1).hasFDerivAt.sub ((hv I).hasFDerivAt.const_mul I)).const_mul (1 / 2 : ℂ)
    rw [h1.fderiv]
    simp only [_root_.smul_apply, _root_.sub_apply, hv2, smul_eq_mul]
  change (1 / 2) * (fderiv ℝ (dC F) z 1 + I * fderiv ℝ (dC F) z I) =
    (1 / 2) * (fderiv ℝ (dbarC F) z 1 - I * fderiv ℝ (dbarC F) z I)
  rw [hdb, hdb, hdc, hdc, hsymm]
  ring

/-- `¼ Δ log W = ∂∂̄W / W - |∂W|² / W²`: `laplacian_comp_real` with the logarithm, and `laplacian_eq_dC_dbarC`. -/
theorem laplacian_log {W : ℂ → ℝ} {z : ℂ} (hW : ContDiffAt ℝ ∞ W z) (h0 : 0 < W z) :
    ((Δ (fun ζ => Real.log (W ζ)) z : ℝ) : ℂ) = 4 * (dC (dbarC fun ζ => (W ζ : ℂ)) z / (W z : ℂ) -
      dC (fun ζ => (W ζ : ℂ)) z * dbarC (fun ζ => (W ζ : ℂ)) z / (W z : ℂ) ^ 2) := by
  have hW2 : ContDiffAt ℝ 2 W z := hW.of_le (by simp)
  have h1 := laplacian_comp_real (θ := Real.log) (Real.contDiffAt_log.2 h0.ne') hW2
  have h2 : deriv (deriv Real.log) (W z) = -(W z ^ 2)⁻¹ := by rw [Real.deriv_log', deriv_inv]
  have h3 : (W z : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [h1, h2, Real.deriv_log]
  push_cast
  rw [laplacian_ofReal hW2, laplacian_eq_dC_dbarC (contDiffAt_ofReal hW2), dC_real (hW2.differentiableAt (by norm_num)),
    ← conj_mul']
  field_simp
  ring

/-- **The identity in one chart.** Put `P = ∂ (W v)`. Then `|P|² / W - ∂ (v conj P) + conj (∂ (W v̄ ∂̄v)) =
W |∂̄v|² - ¼ (Δ log W) W |v|²`. Proof: write `W₁ = ∂W`, `W₂ = ∂̄W`, `W₃ = ∂∂̄W` and `v₁`, `v₂`, `v₃` in the same way.
Then `W₂ = conj W₁`, `P = W₁ v + W v₁`, `∂̄P = W₃ v + W₁ v₂ + W₂ v₁ + W v₃` by `dbarC_dC`,
`∂ (v conj P) = v₁ conj P + v conj (∂̄P)` and `conj (∂ (W v̄ v₂)) = W₂ v conj v₂ + W v₂ conj v₂ + W v conj v₃`. With
`laplacian_log` the claim is an identity of rational functions, by `field_simp` and `ring`. -/
theorem plane_identity {W : ℂ → ℝ} {v : ℂ → ℂ} {z : ℂ} (hW : ContDiffAt ℝ ∞ W z) (h0 : 0 < W z)
    (hv : ContDiffAt ℝ ∞ v z) :
    ((‖dC (fun ζ => (W ζ : ℂ) * v ζ) z‖ ^ 2 / W z : ℝ) : ℂ) -
        dC (fun ζ => v ζ * conj (dC (fun ξ => (W ξ : ℂ) * v ξ) ζ)) z +
        conj (dC (fun ζ => (W ζ : ℂ) * conj (v ζ) * dbarC v ζ) z) =
      ((W z * ‖dbarC v z‖ ^ 2 - 1 / 4 * Δ (fun ζ => Real.log (W ζ)) z * (W z * ‖v z‖ ^ 2) : ℝ) : ℂ) := by
  set V : ℂ → ℂ := fun ζ => (W ζ : ℂ) with hV
  have hVs : ContDiffAt ℝ ∞ V z := contDiffAt_ofReal hW
  have hV2 : ContDiffAt ℝ 2 V z := hVs.of_le (by simp)
  have hv2 : ContDiffAt ℝ 2 v z := hv.of_le (by simp)
  have hV0 : V z ≠ 0 := by simp only [hV]; exact_mod_cast h0.ne'
  have dV : DifferentiableAt ℝ V z := hV2.differentiableAt (by norm_num)
  have dv : DifferentiableAt ℝ v z := hv2.differentiableAt (by norm_num)
  have ddb {F : ℂ → ℂ} (hF : ContDiffAt ℝ 2 F z) : DifferentiableAt ℝ (dbarC F) z :=
    (contDiffAt_dbarC hF).differentiableAt (by norm_num)
  have ddc {F : ℂ → ℂ} (hF : ContDiffAt ℝ 2 F z) : DifferentiableAt ℝ (dC F) z := by
    have hd : ContDiffAt ℝ 1 (fderiv ℝ F) z := hF.fderiv_right (by norm_num)
    have hv (u : ℂ) : DifferentiableAt ℝ (fun ζ => fderiv ℝ F ζ u) z :=
      (hd.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)
    exact ((hv 1).sub ((hv I).const_mul I)).const_mul (1 / 2)
  set P : ℂ → ℂ := dC fun ζ => V ζ * v ζ with hP
  have hPev : P =ᶠ[𝓝 z] fun ζ => dC V ζ * v ζ + V ζ * dC v ζ := by
    filter_upwards [hV2.eventually (by simp), hv2.eventually (by simp)] with ζ h1 h2
    exact dC_mul (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num))
  have hPd : DifferentiableAt ℝ P z :=
    (((ddc hV2).mul dv).add (dV.mul (ddc hv2))).congr_of_eventuallyEq hPev
  have e1 : P z = dC V z * v z + V z * dC v z := hPev.eq_of_nhds
  have e2 : dbarC P z = dC (dbarC V) z * v z + dC V z * dbarC v z +
      (dbarC V z * dC v z + V z * dC (dbarC v) z) := by
    rw [dbarC_congr hPev, dbarC_add (F := fun ζ => dC V ζ * v ζ) (G := fun ζ => V ζ * dC v ζ) ((ddc hV2).mul dv)
      (dV.mul (ddc hv2)), dbarC_mul (ddc hV2) dv, dbarC_mul dV (ddc hv2), dbarC_dC hVs, dbarC_dC hv]
  have e3 : dC (fun ζ => v ζ * conj (P ζ)) z = dC v z * conj (P z) + v z * conj (dbarC P z) := by
    rw [dC_mul (G := fun ζ => conj (P ζ)) dv (conjCLE.differentiableAt.comp z hPd), dC_conj hPd]
  have e4 : dC (fun ζ => V ζ * conj (v ζ) * dbarC v ζ) z =
      (dC V z * conj (v z) + V z * conj (dbarC v z)) * dbarC v z + V z * conj (v z) * dC (dbarC v) z := by
    have h1 : DifferentiableAt ℝ (fun ζ => conj (v ζ)) z := conjCLE.differentiableAt.comp z dv
    rw [dC_mul (F := fun ζ => V ζ * conj (v ζ)) (dV.mul h1) (ddb hv2), dC_mul (G := fun ζ => conj (v ζ)) dV h1,
      dC_conj dv]
  have r1 : dC V z = conj (dbarC V z) := dC_real (hW.differentiableAt (by simp))
  have r2 : conj (dC (dbarC V) z) = dC (dbarC V) z := by
    have hW2 : ContDiffAt ℝ 2 W z := hW.of_le (by simp)
    have h1 := laplacian_eq_dC_dbarC hV2
    rw [← laplacian_ofReal hW2] at h1
    have h2 := congrArg conj h1
    rw [conj_ofReal, h1, map_mul, map_ofNat] at h2
    exact (mul_left_cancel₀ (by norm_num) h2).symm
  have r3 : conj (V z) = V z := conj_ofReal _
  have h1 : (W z : ℂ) = V z := rfl
  change _ - dC (fun ζ => v ζ * conj (P ζ)) z + conj (dC (fun ζ => V ζ * conj (v ζ) * dbarC v ζ) z) = _
  rw [ofReal_sub, ofReal_div, ofReal_mul, ofReal_mul, ofReal_mul, ofReal_mul, laplacian_log hW h0, e3, e4]
  push_cast
  rw [← conj_mul' (P z), ← conj_mul' (dbarC v z), ← conj_mul' (v z), e2, e1, h1]
  simp only [map_add, map_mul, conj_conj, r1, r2, r3]
  change _ = _ - 1 / 4 * (4 * (dC (dbarC V) z / V z - dC V z * dbarC V z / V z ^ 2)) * _
  rw [r1]
  field_simp
  ring

end Plane

/-! ### The inequality -/

section Bound

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}

open Classical in
/-- The scalar form `w ḡ ∂̄(2 g / dens) dz̄`. With `v = 2 g / dens` and `W = w dens / 2` it is `W v̄ ∂̄v dz̄`. -/
def beta (w : E.HermWeight) (h : SurfMetric X) (g : E.ι → X → ℂ) (i : E.ι) (x : X) : ℂ :=
  if x ∈ (E.chart i).source then
    (w.w i x : ℂ) * conj (g i x) *
      dbarC (fun z => ((2 / h.dens (E.chart i) z : ℝ) : ℂ) * g i ((E.chart i).symm z)) (E.chart i x)
  else 0

/-- Let `φ` be the change of the coordinate from `i` to `j`. Near the point `2 g i / dens i` is the product of the
holomorphic function `E.g i j / φ'` and of `(2 g j / dens j) ∘ φ` (`IsForm.change`, `SurfMetric.change`). So `∂̄` of it is
`E.g i j / φ' * conj φ' * (∂̄ (2 g j / dens j)) ∘ φ`, by `dbarC_mul`, `dbarC_of_hol` and `dbarC_comp_hol`. The factors of
`w i` and `conj (g i)` cancel all of this except `conj φ'`. Compare `IsSection.dbar_isForm`. -/
theorem beta_isScalarForm (w : E.HermWeight) (h : SurfMetric X) {g : E.ι → X → ℂ} (hg : E.IsForm g) :
    IsScalarForm E (beta w h g) := by
  classical
  have hv (i : E.ι) : ContDiffOn ℝ ∞ (fun z => ((2 / h.dens (E.chart i) z : ℝ) : ℂ) * g i ((E.chart i).symm z))
      (E.chart i).target :=
    (ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.div (h.smooth _ (E.chart_hol i)) fun z hz =>
      (h.pos _ (E.chart_hol i) z hz).ne')).mul (hg.smooth i)
  refine ⟨fun i => ?_, fun i j x hx => ?_⟩
  · refine (((ofRealCLM.contDiff.comp_contDiffOn (w.smooth i)).mul (conjCLE.contDiff.comp_contDiffOn (hg.smooth i))).mul
      (contDiffOn_dbarC (E.chart i).open_target (hv i))).congr fun z hz => ?_
    rw [beta, ite_eq_left ((E.chart i).map_target hz), (E.chart i).right_inv hz]
    rfl
  · obtain ⟨hi, hj⟩ := hx
    set c := E.chart i with hcdef
    set c' := E.chart j with hcdef'
    set φ : ℂ → ℂ := fun z => c' (c.symm z) with hφ
    set G : ℂ → ℂ := fun z => E.g i j (c.symm z) with hG
    set v : ℂ → ℂ := fun z => ((2 / h.dens c' z : ℝ) : ℂ) * g j (c'.symm z) with hvdef
    have han : AnalyticAt ℂ φ (c x) := trans_analyticAt (E.chart_hol i) (E.chart_hol j) hi hj
    have hφx : φ (c x) = c' x := by simp only [hφ, c.left_inv hi]
    have hO := (c.symm.trans c').open_source.mem_nhds (mem_trans_source hi hj)
    have hGa : AnalyticAt ℂ G (c x) := (E.g_hol i j).analyticAt hO
    have hdφ : deriv φ (c x) ≠ 0 := deriv_trans_ne h (E.chart_hol i) (E.chart_hol j) hi hj
    have hvd : DifferentiableAt ℝ v (φ (c x)) := by
      rw [hφx]
      exact ((hv j).contDiffAt (c'.open_target.mem_nhds (c'.map_source hj))).differentiableAt (by simp)
    have hq : DifferentiableAt ℂ (fun z => G z * (deriv φ z)⁻¹) (c x) :=
      hGa.differentiableAt.mul (han.deriv.differentiableAt.inv hdφ)
    have hev : (fun z => ((2 / h.dens c z : ℝ) : ℂ) * g i (c.symm z)) =ᶠ[𝓝 (c x)]
        fun z => (G z * (deriv φ z)⁻¹) * v (φ z) := by
      filter_upwards [ev_trans (c' := c') hi hj, han.deriv.continuousAt.eventually_ne hdφ, c.open_target.mem_nhds
        (c.map_source hi)] with z hz hz0 hzt
      have e1 := h.change _ _ (E.chart_hol i) (E.chart_hol j) _ hz.1
      have e2 := hg.change i j _ hz.1
      rw [← hcdef, ← hcdef', c.right_inv hzt] at e1 e2
      have e3 : (‖deriv φ z‖ : ℂ) ^ 2 = conj (deriv φ z) * deriv φ z := by rw [conj_mul']
      have hz1 : conj (deriv φ z) ≠ 0 := (map_ne_zero _).2 hz0
      have hd : (h.dens c' (φ z) : ℂ) ≠ 0 := by
        exact_mod_cast (h.pos _ (E.chart_hol j) _ (c'.map_source hz.1.2)).ne'
      have e4 : ((2 / h.dens c z : ℝ) : ℂ) = 2 / ((h.dens c' (φ z) : ℂ) * (conj (deriv φ z) * deriv φ z)) := by
        rw [e1]; push_cast; rw [← e3]
      have e5 : g i (c.symm z) = G z * conj (deriv φ z) * g j (c.symm z) := e2
      have e6 : v (φ z) = 2 / (h.dens c' (φ z) : ℂ) * g j (c.symm z) := by
        simp only [hvdef]
        rw [show c'.symm (φ z) = c.symm z from hz.2]
        push_cast
        rfl
      simp only [e4, e5, e6]
      field_simp
    have hcomp : DifferentiableAt ℝ (fun z => v (φ z)) (c x) :=
      DifferentiableAt.comp (g := v) (c x) hvd (han.differentiableAt.restrictScalars ℝ)
    rw [beta, beta, ite_eq_left hi, ite_eq_left hj, dbarC_congr hev,
      dbarC_mul (F := fun z => G z * (deriv φ z)⁻¹) (G := fun z => v (φ z)) (hq.restrictScalars ℝ) hcomp,
      dbarC_of_hol hq, dbarC_comp_hol hvd han.differentiableAt, hφx, w.change i j x ⟨hi, hj⟩, hg.change i j x ⟨hi, hj⟩]
    have hGx : G (c x) = E.g i j x := by simp only [hG, c.left_inv hi]
    change (w.w i x : ℂ) * conj (E.g i j x * conj (deriv φ (c x)) * g j x) * _ =
      conj (deriv φ (c x)) * (_ * dbarC v (c' x))
    rw [hGx]
    push_cast
    rw [← conj_mul' (E.g i j x)]
    simp only [map_mul, conj_conj]
    field_simp
    ring

/-- The curvature condition in terms of `W = w dens / 2`: `Δ log W = Δ log w + Δ log dens`. -/
theorem curv_log {w : E.HermWeight} {h : SurfMetric X} {c : ℝ} (hc : w.TwistedCurvGE h c) {i : E.ι} {z : ℂ}
    (hz : z ∈ (E.chart i).target) :
    Δ (fun ζ => Real.log (w.w i ((E.chart i).symm ζ) * h.dens (E.chart i) ζ / 2)) z ≤
      -2 * c * h.dens (E.chart i) z := by
  have hc' := E.chart_hol i
  have hO := (E.chart i).open_target.mem_nhds hz
  have p1 : ∀ ζ ∈ (E.chart i).target, 0 < w.w i ((E.chart i).symm ζ) := fun ζ hζ =>
    w.pos i _ ((E.chart i).map_target hζ)
  have p2 : ∀ ζ ∈ (E.chart i).target, 0 < h.dens (E.chart i) ζ := h.pos _ hc'
  have s1 : ContDiffAt ℝ 2 (fun ζ => Real.log (w.w i ((E.chart i).symm ζ))) z :=
    (((w.smooth i).contDiffAt hO).log (p1 z hz).ne').of_le (by simp)
  have s2 : ContDiffAt ℝ 2 (fun ζ => Real.log (h.dens (E.chart i) ζ)) z :=
    ((h.contDiffAt hc' hz).log (p2 z hz).ne').of_le (by simp)
  have hev : (fun ζ => Real.log (w.w i ((E.chart i).symm ζ) * h.dens (E.chart i) ζ / 2)) =ᶠ[𝓝 z]
      ((fun ζ => Real.log (w.w i ((E.chart i).symm ζ))) + fun ζ => Real.log (h.dens (E.chart i) ζ)) +
        fun _ => -Real.log 2 := by
    filter_upwards [hO] with ζ hζ
    simp only [Pi.add_apply]
    rw [Real.log_div (mul_pos (p1 ζ hζ) (p2 ζ hζ)).ne' (by norm_num), Real.log_mul (p1 ζ hζ).ne' (p2 ζ hζ).ne']
    ring
  have h1 := hc i z hz
  have h2 : (fun ζ => -Real.log (w.w i ((E.chart i).symm ζ))) = -fun ζ => Real.log (w.w i ((E.chart i).symm ζ)) := rfl
  rw [HolLine.HermWeight.curv, h2, InnerProductSpace.laplacian_neg, Pi.neg_apply] at h1
  have s3 : ContDiffAt ℝ 2 ((fun ζ => Real.log (w.w i ((E.chart i).symm ζ))) +
      fun ζ => Real.log (h.dens (E.chart i) ζ)) z := s1.add s2
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds, s3.laplacian_add contDiffAt_const, s1.laplacian_add s2,
    PointWeight.laplacian_const_real]
  linarith

/-- **The inequality at a point**: `κ |g|² ≤ |adj g|² + Re div (w conj(adj g) g dz̄) + Re div (w ḡ ∂̄(2g/dens) dz̄)`.
Proof: `plane_identity` in the chart `E.idx x`, at `z = E.chart (E.idx x) x`, with `W = w dens / 2` and `v = 2 g / dens`,
multiplied by `2 / dens`. There `W v = w g`, `adj g = - ∂(W v) / W`, so `w conj(adj g) g = - v conj(∂(W v))`, and
`W |v|² = nsqForm h g`. The term `W |∂̄v|²` is not negative, and `curv_log` bounds the last term. -/
theorem pointwise {w : E.HermWeight} {h : SurfMetric X} {κ : ℝ} (hc : w.TwistedCurvGE h κ) {g : E.ι → X → ℂ}
    (hg : E.IsForm g) (x : X) :
    κ * w.nsqForm h g x ≤ w.nsq (adj w h g) x + (sdiv E h (pair w (adj w h g) g) x).re +
      (sdiv E h (beta w h g) x).re := by
  have hx := E.idx_mem x
  have hs := adj_isSection w h hg
  have hch := E.chart_hol (E.idx x)
  set i := E.idx x with hi
  set c := E.chart i with hcdef
  set z := c x with hzdef
  have hz : z ∈ c.target := c.map_source hx
  have hO := c.open_target.mem_nhds hz
  have hzx : c.symm z = x := c.left_inv hx
  have p1 : ∀ ζ ∈ c.target, 0 < w.w i (c.symm ζ) := fun ζ hζ => w.pos i _ (c.map_target hζ)
  have p2 : ∀ ζ ∈ c.target, 0 < h.dens c ζ := h.pos _ hch
  set W : ℂ → ℝ := fun ζ => w.w i (c.symm ζ) * h.dens c ζ / 2 with hW
  set v : ℂ → ℂ := fun ζ => ((2 / h.dens c ζ : ℝ) : ℂ) * g i (c.symm ζ) with hv
  have sW : ContDiffAt ℝ ∞ W z := (((w.smooth i).contDiffAt hO).mul (h.contDiffAt hch hz)).div_const 2
  have sv : ContDiffAt ℝ ∞ v z :=
    (contDiffAt_ofReal (contDiffAt_const.div (h.contDiffAt hch hz) (p2 z hz).ne')).mul ((hg.smooth i).contDiffAt hO)
  have hW0 : 0 < W z := by have := p1 z hz; have := p2 z hz; simp only [hW]; positivity
  have hWv : ∀ ζ ∈ c.target, (W ζ : ℂ) * v ζ = (w.w i (c.symm ζ) : ℂ) * g i (c.symm ζ) := fun ζ hζ => by
    have h1 : (h.dens c ζ : ℂ) ≠ 0 := by exact_mod_cast (p2 ζ hζ).ne'
    simp only [hW, hv]
    push_cast
    field_simp
  have hP : ∀ ζ ∈ c.target, dC (fun ξ => (W ξ : ℂ) * v ξ) ζ =
      dC (fun ξ => (w.w i (c.symm ξ) : ℂ) * g i (c.symm ξ)) ζ := fun ζ hζ => by
    refine dC_congr ?_
    filter_upwards [c.open_target.mem_nhds hζ] with ξ hξ using hWv ξ hξ
  have hadj : ∀ ζ ∈ c.target, adj w h g i (c.symm ζ) = ((-(W ζ)⁻¹ : ℝ) : ℂ) * dC (fun ξ => (W ξ : ℂ) * v ξ) ζ :=
    fun ζ hζ => by
      rw [adj_of_mem w h g (c.map_target hζ), ← hcdef, c.right_inv hζ, hP ζ hζ]
      congr 2
      simp only [hW]
      have h1 := (p1 ζ hζ).ne'
      have h2 := (p2 ζ hζ).ne'
      field_simp
  have key := congrArg Complex.re (plane_identity sW hW0 sv)
  rw [add_re, sub_re, ofReal_re, ofReal_re, conj_re] at key
  have a1 : (sdiv E h (pair w (adj w h g) g) x).re =
      2 / h.dens c z * -(dC (fun ζ => v ζ * conj (dC (fun ξ => (W ξ : ℂ) * v ξ) ζ)) z).re := by
    have h1 : (fun ζ => pair w (adj w h g) g i (c.symm ζ)) =ᶠ[𝓝 z]
        fun ζ => (-1 : ℂ) * (v ζ * conj (dC (fun ξ => (W ξ : ℂ) * v ξ) ζ)) := by
      filter_upwards [hO] with ζ hζ
      have h2 : (W ζ : ℂ) ≠ 0 := by
        have := p1 ζ hζ; have := p2 ζ hζ
        have h3 : 0 < W ζ := by simp only [hW]; positivity
        exact_mod_cast h3.ne'
      rw [pair, hadj ζ hζ, map_mul, conj_ofReal]
      push_cast
      have h3 := hWv ζ hζ
      field_simp
      linear_combination conj (dC (fun ξ => (W ξ : ℂ) * v ξ) ζ) * h3
    have h2 : DifferentiableAt ℝ (fun ζ => v ζ * conj (dC (fun ξ => (W ξ : ℂ) * v ξ) ζ)) z := by
      have h3 : ContDiffAt ℝ ∞ (dC fun ξ => (w.w i (c.symm ξ) : ℂ) * g i (c.symm ξ)) z :=
        (contDiffOn_dC c.open_target (weight_form_smooth w hg i)).contDiffAt hO
      have h4 : DifferentiableAt ℝ (dC fun ξ => (W ξ : ℂ) * v ξ) z :=
        (h3.differentiableAt (by simp)).congr_of_eventuallyEq (by filter_upwards [hO] with ζ hζ using hP ζ hζ)
      exact (sv.differentiableAt (by simp)).mul (conjCLE.differentiableAt.comp z h4)
    have h3 : dC (fun _ => (-1 : ℂ)) z = 0 := by simp [dC]
    rw [sdiv, ← hi, ← hcdef, ← hzdef, dC_congr h1, dC_mul (F := fun _ => (-1 : ℂ)) (differentiableAt_const _) h2, h3,
      re_ofReal_mul]
    simp
  have a2 : (sdiv E h (beta w h g) x).re =
      2 / h.dens c z * (dC (fun ζ => (W ζ : ℂ) * conj (v ζ) * dbarC v ζ) z).re := by
    have h1 : (fun ζ => beta w h g i (c.symm ζ)) =ᶠ[𝓝 z] fun ζ => (W ζ : ℂ) * conj (v ζ) * dbarC v ζ := by
      filter_upwards [hO] with ζ hζ
      have h2 : (h.dens c ζ : ℂ) ≠ 0 := by exact_mod_cast (p2 ζ hζ).ne'
      rw [beta, ite_eq_left (c.map_target hζ), ← hcdef, c.right_inv hζ]
      have h3 : (W ζ : ℂ) * conj (v ζ) = (w.w i (c.symm ζ) : ℂ) * conj (g i (c.symm ζ)) := by
        simp only [hW, hv, map_mul, conj_ofReal]
        push_cast
        field_simp
      rw [h3]
    rw [sdiv, ← hi, ← hcdef, ← hzdef, dC_congr h1, re_ofReal_mul]
  have a3 : w.nsq (adj w h g) x = 2 / h.dens c z * (‖dC (fun ζ => (W ζ : ℂ) * v ζ) z‖ ^ 2 / W z) := by
    have h1 := hadj z hz
    rw [hzx] at h1
    have h2 := (p1 z hz).ne'
    have h3 := (p2 z hz).ne'
    rw [w.nsq_eq hs hx, h1, norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    have h4 : w.w i x = w.w i (c.symm z) := by rw [hzx]
    rw [h4]
    simp only [hW]
    field_simp
  have a4 : w.nsqForm h g x = W z * ‖v z‖ ^ 2 := by
    have h2 := (p2 z hz).ne'
    rw [w.nsqForm_eq h hg hx, ← hcdef, ← hzdef]
    simp only [hW, hv, hzx, norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
  have a5 := curv_log hc hz
  change Δ (fun ζ => Real.log (W ζ)) z ≤ -2 * κ * h.dens c z at a5
  have hd := p2 z hz
  have hn : 0 ≤ W z * ‖v z‖ ^ 2 := by positivity
  have hb : 0 ≤ W z * ‖dbarC v z‖ ^ 2 := by positivity
  rw [a1, a2, a3, a4]
  have e : 2 / h.dens c z * (‖dC (fun ζ => (W ζ : ℂ) * v ζ) z‖ ^ 2 / W z) +
      2 / h.dens c z * -(dC (fun ζ => v ζ * conj (dC (fun ξ => (W ξ : ℂ) * v ξ) ζ)) z).re +
      2 / h.dens c z * (dC (fun ζ => (W ζ : ℂ) * conj (v ζ) * dbarC v ζ) z).re =
      2 / h.dens c z * (W z * ‖dbarC v z‖ ^ 2 - 1 / 4 * Δ (fun ζ => Real.log (W ζ)) z * (W z * ‖v z‖ ^ 2)) := by
    rw [← key]; ring
  rw [e]
  generalize W z * ‖v z‖ ^ 2 = N at hn ⊢
  generalize W z * ‖dbarC v z‖ ^ 2 = B at hb ⊢
  generalize Δ (fun ζ => Real.log (W ζ)) z = L at a5 ⊢
  generalize h.dens c z = δ at a5 hd ⊢
  calc κ * N = 2 / δ * (0 - 1 / 4 * (-2 * κ * δ) * N) := by field_simp; ring
    _ ≤ 2 / δ * (B - 1 / 4 * L * N) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right a5 hn]) (by positivity)

end Bound

/-- **The inequality for the formal adjoint.** The integral of `pointwise`; the two divergences have integral zero by
`integral_sdiv`. -/
theorem adjBound : AdjBound := by
  intro X _ _ _ _ _ _ _ _ h μ hμ E w c _ hcurv g hg
  have hs := adj_isSection w h hg
  have a1 := pair_isScalarForm w hs hg
  have a2 := beta_isScalarForm w h hg
  have i0 := integrable_of_continuous hμ (w.continuous_nsqForm h hg)
  have i1 := integrable_of_continuous hμ (w.continuous_nsq hs)
  have i2 := integrable_of_continuous hμ (sdiv_continuous h a1)
  have i3 := integrable_of_continuous hμ (sdiv_continuous h a2)
  have h2 : ∫ x, (sdiv E h (pair w (adj w h g) g) x).re ∂μ = 0 := by
    have h4 := integral_re i2
    simp only [RCLike.re_eq_complex_re] at h4
    rw [h4, integral_sdiv hμ a1, zero_re]
  have h3 : ∫ x, (sdiv E h (beta w h g) x).re ∂μ = 0 := by
    have h4 := integral_re i3
    simp only [RCLike.re_eq_complex_re] at h4
    rw [h4, integral_sdiv hμ a2, zero_re]
  have h5 := integral_mono (i0.const_mul c) ((i1.add i2.re).add i3.re) fun x => pointwise hcurv hg x
  rw [integral_const_mul] at h5
  refine h5.trans (le_of_eq ?_)
  have h6 := integral_add (i1.add i2.re) i3.re
  have h7 := integral_add i1 i2.re
  simp only [RCLike.re_eq_complex_re, Pi.add_apply] at h6 h7 ⊢
  rw [h6, h7, h2, h3, add_zero, add_zero]

/-- The statement on **the weak solution**: there is a vector `u` of the space of square-integrable sections with
`‖u‖² ≤ c⁻¹ ‖f‖²` and `⟨u, adj g⟩ = ⟨f, g⟩` for every smooth form `g`. The measure `M.ν` is the area of `h`.
It is proved in `weakSolution`. -/
def WeakSolution : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
    (h : SurfMetric X) (M : LineData X) (_ : h.IsArea M.ν) (c : ℝ), 0 < c → M.w.TwistedCurvGE h c →
    ∀ f, M.E.IsForm f → ∃ u : M.Space, ‖u‖ ^ 2 ≤ c⁻¹ * ∫ x, M.w.nsqForm h f x ∂M.ν ∧
      ∀ g, M.E.IsForm g → ∫ x, conj (u x) * M.flat (adj M.w h g) x ∂M.ν =
        ∫ x, conj (M.flatForm h f x) * M.flatForm h g x ∂M.ν

/-! ### The Hahn-Banach step for complex spaces -/

/-- `Poisson.hilbert` for complex linear maps. The equation for `v` and for `I • v` gives the real and the imaginary
part. -/
theorem hilbert_complex {V H : Type} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (i T : V →ₗ[ℂ] H) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ v, ‖i v‖ ≤ C * ‖T v‖) (F : H) :
    ∃ w : H, ‖w‖ ≤ C * ‖F‖ ∧ ∀ v, ⟪w, T v⟫_ℂ = ⟪F, i v⟫_ℂ := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let : Module ℝ V := Module.complexToReal V
  obtain ⟨w, h1, h2⟩ := Poisson.hilbert (i.restrictScalars ℝ) (T.restrictScalars ℝ) hC hb F
  have h3 (v : V) : (⟪w, T v⟫_ℂ).re = (⟪F, i v⟫_ℂ).re := h2 v
  refine ⟨w, h1, fun v => Complex.ext (h3 v) ?_⟩
  have h4 := h3 (I • v)
  rw [map_smul, map_smul, inner_smul_right, inner_smul_right, I_mul_re, I_mul_re] at h4
  linarith

/-! ### The adjoint is linear -/

section Linear

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}

theorem weight_form_differentiableAt (w : E.HermWeight) {g : E.ι → X → ℂ} (hg : E.IsForm g) {i : E.ι} {x : X}
    (hx : x ∈ (E.chart i).source) :
    DifferentiableAt ℝ (fun z => (w.w i ((E.chart i).symm z) : ℂ) * g i ((E.chart i).symm z)) (E.chart i x) :=
  ((weight_form_smooth w hg i).contDiffAt ((E.chart i).open_target.mem_nhds
    ((E.chart i).map_source hx))).differentiableAt (by simp)

theorem adj_add (w : E.HermWeight) (h : SurfMetric X) {f g : E.ι → X → ℂ} (hf : E.IsForm f) (hg : E.IsForm g) :
    adj w h (f + g) = adj w h f + adj w h g := by
  funext i x
  by_cases hx : x ∈ (E.chart i).source
  · have h1 := dC_add (weight_form_differentiableAt w hf hx) (weight_form_differentiableAt w hg hx)
    simp only [Pi.add_apply, adj_of_mem w h _ hx, mul_add]
    rw [h1, mul_add]
  · simp only [Pi.add_apply, adj_of_notMem w h _ hx, add_zero]

theorem adj_smul (w : E.HermWeight) (h : SurfMetric X) (t : ℂ) {g : E.ι → X → ℂ} (hg : E.IsForm g) :
    adj w h (t • g) = t • adj w h g := by
  funext i x
  by_cases hx : x ∈ (E.chart i).source
  · have h1 := dC_mul (F := fun _ => t) (differentiableAt_const _) (weight_form_differentiableAt w hg hx)
    have h2 : dC (fun _ => t) (E.chart i x) = 0 := by simp [dC]
    have h3 : (fun z => (w.w i ((E.chart i).symm z) : ℂ) * (t • g) i ((E.chart i).symm z)) =
        fun z => t * ((w.w i ((E.chart i).symm z) : ℂ) * g i ((E.chart i).symm z)) := by
      funext z; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [Pi.smul_apply, Pi.smul_apply, adj_of_mem w h _ hx, adj_of_mem w h _ hx, h3, h1, h2, smul_eq_mul]
    ring
  · simp only [Pi.smul_apply, adj_of_notMem w h _ hx, smul_zero]

variable (E) in
/-- The smooth forms with values in the line, as a complex vector space. -/
def Frm : Submodule ℂ (E.ι → X → ℂ) where
  carrier := {g | E.IsForm g}
  add_mem' {f g} hf hg :=
    { smooth := fun i => (hf.smooth i).add (hg.smooth i)
      change := fun i j x hx => by simp only [Pi.add_apply, hf.change i j x hx, hg.change i j x hx]; ring
      zero := fun i x hx => by simp [hf.zero i x hx, hg.zero i x hx] }
  zero_mem' :=
    { smooth := fun _ => contDiffOn_const
      change := fun i j x hx => by simp
      zero := fun _ _ _ => rfl }
  smul_mem' t g hg :=
    { smooth := fun i => contDiffOn_const.mul (hg.smooth i)
      change := fun i j x hx => by simp only [Pi.smul_apply, smul_eq_mul, hg.change i j x hx]; ring
      zero := fun i x hx => by simp [hg.zero i x hx] }

end Linear

/-! ### The vectors of the forms and of their adjoints -/

section Vectors

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] [BorelSpace X]
  (M : LineData X) [IsFiniteMeasure M.ν]

/-- The vector of a form. -/
def vecForm (h : SurfMetric X) : Frm M.E →ₗ[ℂ] M.Space where
  toFun g := (Solve.memLp_flatForm M h g.2).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => Solve.flatForm_add M h _ _ x)
  map_smul' t g := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => Solve.flatForm_smul M h t _ x)

/-- The vector of the adjoint of a form. -/
def vecAdj (h : SurfMetric X) : Frm M.E →ₗ[ℂ] M.Space where
  toFun g := (Solve.memLp_flat M (adj_isSection M.w h g.2)).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => ?_)
    rw [Submodule.coe_add, adj_add M.w h f.2 g.2]
    exact Solve.flat_add M _ _ x
  map_smul' t g := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => ?_)
    rw [Submodule.coe_smul, adj_smul M.w h t g.2]
    exact Solve.flat_smul M t _ x

theorem vecForm_coe (h : SurfMetric X) (g : Frm M.E) : vecForm M h g =ᵐ[M.ν] M.flatForm h g.1 :=
  MemLp.coeFn_toLp (Solve.memLp_flatForm M h g.2)

theorem vecAdj_coe (h : SurfMetric X) (g : Frm M.E) : vecAdj M h g =ᵐ[M.ν] M.flat (adj M.w h g.1) :=
  MemLp.coeFn_toLp (Solve.memLp_flat M (adj_isSection M.w h g.2))

theorem vecForm_norm_sq (h : SurfMetric X) (g : Frm M.E) :
    ‖vecForm M h g‖ ^ 2 = ∫ x, M.w.nsqForm h g.1 x ∂M.ν := by
  rw [Solve.lp_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [vecForm_coe M h g] with x hx
  rw [hx, Solve.norm_flatForm_sq M h g.2]

theorem vecAdj_norm_sq (h : SurfMetric X) (g : Frm M.E) :
    ‖vecAdj M h g‖ ^ 2 = ∫ x, M.w.nsq (adj M.w h g.1) x ∂M.ν := by
  rw [Solve.lp_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [vecAdj_coe M h g] with x hx
  rw [hx, Solve.norm_flat_sq M (adj_isSection M.w h g.2)]

omit [TopologicalSpace X] [CompactSpace X] [ChartedSpace ℂ X] [BorelSpace X] in
/-- The inner product of `L²` as an integral of functions that represent the vectors. -/
theorem inner_eq_integral {ν : Measure X} (u v : Lp ℂ 2 ν) {F G : X → ℂ} (hu : u =ᵐ[ν] F) (hv : v =ᵐ[ν] G) :
    ⟪u, v⟫_ℂ = ∫ x, conj (F x) * G x ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

end Vectors

/-- **The weak solution** exists: `hilbert_complex` for `vecForm` and `vecAdj`, with the constant `C = 1 / √c` from the
inequality for the formal adjoint. -/
theorem weakSolution (hA : AdjBound) : WeakSolution := by
  intro X _ _ _ _ _ _ _ _ h M hμ c hc hcurv f hf
  have : IsFiniteMeasure M.ν := h.finite_area hμ
  have hb (g : Frm M.E) : ‖vecForm M h g‖ ≤ (√c)⁻¹ * ‖vecAdj M h g‖ := by
    have h1 := hA X h M.ν hμ M.E M.w c hc hcurv g.1 g.2
    rw [← vecForm_norm_sq M h g, ← vecAdj_norm_sq M h g] at h1
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, inv_pow, Real.sq_sqrt hc.le, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact h1
  obtain ⟨u, h1, h2⟩ := hilbert_complex (vecForm M h) (vecAdj M h) (by positivity) hb (vecForm M h ⟨f, hf⟩)
  refine ⟨u, ?_, fun g hg => ?_⟩
  · have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [mul_pow, inv_pow, Real.sq_sqrt hc.le, vecForm_norm_sq] at h3
  · have h3 := h2 ⟨g, hg⟩
    rwa [inner_eq_integral u _ (Filter.EventuallyEq.refl _ _) (vecAdj_coe M h ⟨g, hg⟩),
      inner_eq_integral _ _ (vecForm_coe M h ⟨f, hf⟩) (vecForm_coe M h ⟨g, hg⟩)] at h3

/-! ### A measurable choice of trivializations -/

section Choice

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Finitely many trivializations cover the compact surface; take the first one that contains the point. -/
theorem exists_choice [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (E : HolLine X) :
    ∃ j : X → E.ι, (∀ x, x ∈ (E.chart (j x)).source) ∧ (∀ i, MeasurableSet (j ⁻¹' {i})) ∧ (range j).Finite := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨E.idx, fun x => hX.elim x, fun i => by rw [Set.eq_empty_of_isEmpty (E.idx ⁻¹' {i})]; exact .empty,
      Set.finite_range _⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i => (E.chart i).source)
    (fun i => (E.chart i).open_source) fun x _ => mem_iUnion.2 (E.cover x)
  let J : ℕ → E.ι := fun k => t.toList.getD k (E.idx x₀)
  have hp (x : X) : ∃ k, k < t.toList.length ∧ x ∈ (E.chart (J k)).source := by
    have h1 := ht (mem_univ x)
    simp only [mem_iUnion] at h1
    obtain ⟨i, hi, hx⟩ := h1
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hi)
    refine ⟨k, hk, ?_⟩
    simp only [J, List.getD_eq_getElem _ _ hk]
    exact hx
  have hm : Measurable fun x => Nat.find (hp x) :=
    measurable_find hp fun k => (MeasurableSet.const _).inter (E.chart (J k)).open_source.measurableSet
  refine ⟨fun x => J (Nat.find (hp x)), fun x => (Nat.find_spec (hp x)).2, fun i => ?_, ?_⟩
  · exact hm (MeasurableSet.of_discrete (s := J ⁻¹' {i}))
  · refine ((finite_Iio t.toList.length).image J).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (Nat.find_spec (hp x)).1, rfl⟩

end Choice

/-! ### Test forms with support in one trivialization -/

section Test

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}

open Classical in
/-- The form `(conj η / w) dz̄ ⊗ e i`, in all trivializations, for a function `η` with compact support in the image of
the `i`-th chart. -/
def testForm (w : E.HermWeight) (i : E.ι) (η : ℂ → ℂ) (k : E.ι) (x : X) : ℂ :=
  if x ∈ (E.chart k).source ∧ x ∈ (E.chart i).source then
    E.g k i x * conj (deriv (fun z => E.chart i ((E.chart k).symm z)) (E.chart k x)) *
      (conj (η (E.chart i x)) / (w.w i x : ℂ))
  else 0

theorem g_self (E : HolLine X) {i : E.ι} {x : X} (hx : x ∈ (E.chart i).source) : E.g i i x = 1 := by
  have h1 := E.cocycle i i i x ⟨⟨hx, hx⟩, hx⟩
  exact mul_left_cancel₀ (E.g_ne i i x ⟨hx, hx⟩) (by rw [h1, mul_one])

theorem testForm_self (w : E.HermWeight) {i : E.ι} (η : ℂ → ℂ) {x : X} (hx : x ∈ (E.chart i).source) :
    testForm w i η i x = conj (η (E.chart i x)) / (w.w i x : ℂ) := by
  rw [testForm, ite_eq_left ⟨hx, hx⟩, g_self E hx, deriv_trans_self hx, map_one, one_mul, one_mul]

theorem testForm_off (w : E.HermWeight) {i : E.ι} {η : ℂ → ℂ} (k : E.ι) {x : X}
    (hx : x ∉ (E.chart i).symm '' tsupport η) : testForm w i η k x = 0 := by
  rw [testForm]
  split_ifs with h
  · rw [image_eq_zero_of_notMem_tsupport fun h' => hx ⟨_, h', (E.chart i).left_inv h.2⟩]
    simp
  · rfl

/-- The test form is a smooth form. The rule of change is `HolLine.cocycle` and `deriv_trans_trans`. Smooth: near a point
of the `i`-th chart it is a product of smooth functions, near any other point it is zero, because the image of
`tsupport η` is compact, hence closed. Compare `Solve.exists_section_dbar`. -/
theorem testForm_isForm [T2Space X] (w : E.HermWeight) {i : E.ι} {η : ℂ → ℂ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ (E.chart i).target) : E.IsForm (testForm w i η) where
  smooth k z hz := by
    have hK : IsClosed ((E.chart i).symm '' tsupport η) :=
      (hc.isCompact.image_of_continuousOn ((E.chart i).continuousOn_symm.mono hs)).isClosed
    set x := (E.chart k).symm z with hx
    have hxk : x ∈ (E.chart k).source := (E.chart k).map_target hz
    have hzx : E.chart k x = z := (E.chart k).right_inv hz
    by_cases hi : x ∈ (E.chart i).source
    · have han := trans_analyticAt (E.chart_hol k) (E.chart_hol i) hxk hi
      have hg := (E.g_hol k i).analyticAt (((E.chart k).symm.trans (E.chart i)).open_source.mem_nhds
        (mem_trans_source hxk hi))
      have hev := ev_trans (c' := E.chart i) hxk hi
      rw [hzx] at han hg hev
      have hφ : ContDiffAt ℝ ∞ (fun ζ => E.chart i ((E.chart k).symm ζ)) z :=
        (han.contDiffAt (n := ∞)).restrict_scalars ℝ
      have hw : ContDiffAt ℝ ∞ (fun ζ => w.w i ((E.chart i).symm (E.chart i ((E.chart k).symm ζ)))) z :=
        ContDiffAt.comp (g := fun ξ => w.w i ((E.chart i).symm ξ)) z
          ((w.smooth i).contDiffAt ((E.chart i).open_target.mem_nhds ((E.chart i).map_source hi))) hφ
      have hw0 : w.w i ((E.chart i).symm (E.chart i ((E.chart k).symm z))) ≠ 0 := by
        rw [← hx, (E.chart i).left_inv hi]; exact (w.pos i x hi).ne'
      have h1 : ContDiffAt ℝ ∞ (fun ζ => E.g k i ((E.chart k).symm ζ) *
          conj (deriv (fun z => E.chart i ((E.chart k).symm z)) ζ) * (conj (η (E.chart i ((E.chart k).symm ζ))) *
            (((w.w i ((E.chart i).symm (E.chart i ((E.chart k).symm ζ))))⁻¹ : ℝ) : ℂ))) z :=
        (((hg.contDiffAt (n := ∞)).restrict_scalars ℝ).mul
          (conjCLE.contDiff.contDiffAt.comp z ((han.deriv.contDiffAt (n := ∞)).restrict_scalars ℝ))).mul
          ((conjCLE.contDiff.contDiffAt.comp z (hη.contDiffAt.comp z hφ)).mul (contDiffAt_ofReal (hw.inv hw0)))
      refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hev, (E.chart k).open_target.mem_nhds hz] with ζ hζ hζt
      rw [testForm, ite_eq_left ⟨hζ.1.1, hζ.1.2⟩, (E.chart k).right_inv hζt, hζ.2, div_eq_mul_inv, ofReal_inv]
    · have h1 : x ∉ (E.chart i).symm '' tsupport η := by
        rintro ⟨y, hy, hyx⟩
        exact hi (hyx ▸ (E.chart i).map_target (hs hy))
      refine ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [((E.chart k).continuousAt_symm hz).eventually (hK.isOpen_compl.mem_nhds h1)] with ζ hζ
        using testForm_off w k hζ
  change k l x hx := by
    by_cases hi : x ∈ (E.chart i).source
    · rw [testForm, testForm, ite_eq_left ⟨hx.1, hi⟩, ite_eq_left ⟨hx.2, hi⟩, ← E.cocycle k l i x ⟨hx, hi⟩,
        deriv_trans_trans (E.chart_hol k) (E.chart_hol l) (E.chart_hol i) hx.1 hx.2 hi, map_mul]
      ring
    · rw [testForm, testForm, ite_eq_right fun h => hi h.2, ite_eq_right fun h => hi h.2, mul_zero]
  zero k x hx := by rw [testForm, ite_eq_right fun h => hx h.1]

/-- The adjoint of the test form: `w · conj η / w = conj η`, and `∂ (conj η) = conj (∂̄ η)`. -/
theorem adj_testForm (w : E.HermWeight) (h : SurfMetric X) {i : E.ι} {η : ℂ → ℂ} (hη : ContDiff ℝ ∞ η) {x : X}
    (hx : x ∈ (E.chart i).source) : adj w h (testForm w i η) i x =
      ((-(2 / (w.w i x * h.dens (E.chart i) (E.chart i x))) : ℝ) : ℂ) * conj (dbarC η (E.chart i x)) := by
  rw [adj_of_mem w h _ hx, ← dC_conj (hη.differentiable (by simp) _)]
  congr 1
  refine dC_congr ?_
  filter_upwards [(E.chart i).open_target.mem_nhds ((E.chart i).map_source hx)] with z hz
  have h1 : (w.w i ((E.chart i).symm z) : ℂ) ≠ 0 := by exact_mod_cast (w.pos i _ ((E.chart i).map_target hz)).ne'
  rw [testForm_self w η ((E.chart i).map_target hz), (E.chart i).right_inv hz]
  field_simp

/-- Off the support the adjoint of the test form vanishes in every trivialization. -/
theorem adj_testForm_off [T2Space X] (w : E.HermWeight) (h : SurfMetric X) {i : E.ι} {η : ℂ → ℂ}
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ (E.chart i).target) (k : E.ι) {x : X}
    (hx : x ∉ (E.chart i).symm '' tsupport η) : adj w h (testForm w i η) k x = 0 := by
  have hK : IsClosed ((E.chart i).symm '' tsupport η) :=
    (hc.isCompact.image_of_continuousOn ((E.chart i).continuousOn_symm.mono hs)).isClosed
  by_cases hk : x ∈ (E.chart k).source
  · have h1 : (fun z => (w.w k ((E.chart k).symm z) : ℂ) * testForm w i η k ((E.chart k).symm z)) =ᶠ[𝓝 (E.chart k x)]
        fun _ => 0 := by
      have h2 := (E.chart k).continuousAt_symm ((E.chart k).map_source hk)
      rw [ContinuousAt, (E.chart k).left_inv hk] at h2
      filter_upwards [h2.eventually (hK.isOpen_compl.mem_nhds hx)] with ζ hζ
      rw [testForm_off w k hζ, mul_zero]
    rw [adj_of_mem w h _ hk, dC_congr h1]
    simp [dC]
  · exact adj_of_notMem w h _ hk

end Test

/-! ### The components of a vector of `L²` -/

section Comp

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] (M : LineData X)

open Classical in
/-- The component in the trivialization `i` of the function `u`, which is given in the measurable unit frame. -/
def comp (u : X → ℂ) (i : M.E.ι) (x : X) : ℂ :=
  if x ∈ (M.E.chart i).source then M.E.g i (M.j x) x * (u x / (√(M.w.w (M.j x) x) : ℂ)) else 0

/-- The components satisfy the rule of change of a section at every point. -/
theorem comp_change (u : X → ℂ) (i k : M.E.ι) {x : X} (hi : x ∈ (M.E.chart i).source)
    (hk : x ∈ (M.E.chart k).source) : comp M u i x = M.E.g i k x * comp M u k x := by
  rw [comp, comp, ite_eq_left hi, ite_eq_left hk, ← M.E.cocycle i k (M.j x) x ⟨⟨hi, hk⟩, M.j_mem x⟩]
  ring

theorem comp_flat (u : X → ℂ) (x : X) : (√(M.w.w (M.j x) x) : ℂ) * comp M u (M.j x) x = u x := by
  have h1 : (√(M.w.w (M.j x) x) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (M.w.pos _ x (M.j_mem x))).ne'
  rw [comp, ite_eq_left (M.j_mem x), g_self M.E (M.j_mem x)]
  field_simp

/-- The weight and the component give the size of `u`, in every trivialization. -/
theorem comp_norm (u : X → ℂ) {i : M.E.ι} {x : X} (hi : x ∈ (M.E.chart i).source) :
    √(M.w.w i x) * ‖comp M u i x‖ = ‖u x‖ := by
  have hj := M.j_mem x
  have h1 := comp_flat M u x
  have h2 := M.w.change i (M.j x) x ⟨hi, hj⟩
  rw [comp_change M u i (M.j x) hi hj, norm_mul, ← h1, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), h2,
    Real.sqrt_mul (M.w.pos i x hi).le, Real.sqrt_sq (norm_nonneg _)]
  ring

/-- A sum over the finitely many values of `M.j`; on each piece the transition function and the weight are
continuous. -/
theorem comp_measurable [BorelSpace X] {u : X → ℂ} (hu : Measurable u) (i : M.E.ι) : Measurable (comp M u i) := by
  classical
  have h1 : comp M u i = fun x => ∑ k ∈ M.j_fin.toFinset, (M.j ⁻¹' {k}).indicator (fun x => u x *
      ((M.E.chart i).source ∩ (M.E.chart k).source).indicator
        (fun x => M.E.g i k x / (√(M.w.w k x) : ℂ)) x) x := by
    funext x
    rw [Finset.sum_eq_single (M.j x)]
    · rw [indicator_of_mem (by rfl)]
      by_cases hx : x ∈ (M.E.chart i).source
      · have h2 : x ∈ (M.E.chart i).source ∩ (M.E.chart (M.j x)).source := ⟨hx, M.j_mem x⟩
        rw [indicator_of_mem h2, comp, ite_eq_left hx]
        ring
      · rw [indicator_of_notMem fun h => hx h.1, comp, ite_eq_right hx, mul_zero]
    · intro k _ hk
      exact indicator_of_notMem (fun h => hk h.symm) _
    · intro h
      exact absurd (M.j_fin.mem_toFinset.2 (mem_range_self x)) h
  rw [h1]
  refine Finset.measurable_sum _ fun k _ => Measurable.indicator (hu.mul ?_) (M.j_meas k)
  have hO : IsOpen ((M.E.chart i).source ∩ (M.E.chart k).source) := (M.E.chart i).open_source.inter (M.E.chart k).open_source
  rw [← piecewise_eq_indicator]
  refine ContinuousOn.measurable_piecewise (ContinuousOn.div ?_ ?_ ?_) continuousOn_const hO.measurableSet
  · have h2 : ContinuousOn (fun x => M.E.g i k ((M.E.chart i).symm (M.E.chart i x)))
        ((M.E.chart i).source ∩ (M.E.chart k).source) :=
      (M.E.g_hol i k).continuousOn.comp ((M.E.chart i).continuousOn.mono inter_subset_left) fun x hx =>
        mem_trans_source hx.1 hx.2
    exact h2.congr fun x hx => by simp only [(M.E.chart i).left_inv hx.1]
  · exact continuous_ofReal.comp_continuousOn ((M.w.w_continuousOn k).mono inter_subset_right).sqrt
  · intro x hx
    exact_mod_cast (Real.sqrt_pos.2 (M.w.pos k x hx.2)).ne'

end Comp

/-! ### Integrals and null sets in a chart -/

section Charts

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] [BorelSpace X] {h : SurfMetric X}
  {μ : Measure X} {c : OpenPartialHomeomorph X ℂ}

/-- Integrals over a chart, for complex measurable functions. `Poisson.setInt` is the same for real functions. -/
theorem setInt_complex (hμ : h.IsArea μ) (hc : HolChart c) {F : X → ℂ} (hF : Measurable F) :
    ∫ x in c.source, F x ∂μ = ∫ z in c.target, (h.dens c z : ℂ) * F (c.symm z) := by
  have hcm : AEMeasurable c (μ.restrict c.source) := c.continuousOn.aemeasurable c.open_source.measurableSet
  have hd : ContinuousOn (h.dens c) c.target := (h.smooth c hc).continuousOn
  have hgm : AEStronglyMeasurable (fun z => F (c.symm z)) (volume.restrict c.target) :=
    (hF.comp_aemeasurable (c.continuousOn_symm.aemeasurable c.open_target.measurableSet)).aestronglyMeasurable
  calc ∫ x in c.source, F x ∂μ
      = ∫ x in c.source, (fun z => F (c.symm z)) (c x) ∂μ :=
        setIntegral_congr_fun c.open_source.measurableSet fun x hx => by simp only [c.left_inv hx]
    _ = ∫ z, F (c.symm z) ∂((μ.restrict c.source).map c) := by
        have h2 : AEStronglyMeasurable (fun z => F (c.symm z)) ((μ.restrict c.source).map c) := by
          rw [hμ c hc]; exact hgm.mono_ac (withDensity_absolutelyContinuous _ _)
        exact (integral_map (f := fun z => F (c.symm z)) hcm h2).symm
    _ = ∫ z in c.target, (ENNReal.ofReal (h.dens c z)).toReal • F (c.symm z) := by
        rw [hμ c hc]
        exact integral_withDensity_eq_integral_toReal_smul₀ (hd.aemeasurable c.open_target.measurableSet).ennreal_ofReal
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _
    _ = _ := setIntegral_congr_fun c.open_target.measurableSet fun z hz => by
        simp only [ENNReal.toReal_ofReal (h.pos c hc z hz).le, real_smul]

/-- A property that holds almost everywhere in the chart holds almost everywhere on the domain of the chart. -/
theorem ae_of_chart (hμ : h.IsArea μ) (hc : HolChart c) {P : X → Prop}
    (hP : ∀ᵐ z, z ∈ c.target → P (c.symm z)) : ∀ᵐ x ∂μ, x ∈ c.source → P x := by
  have hcm : AEMeasurable c (μ.restrict c.source) := c.continuousOn.aemeasurable c.open_source.measurableSet
  have h1 : ∀ᵐ z ∂(μ.restrict c.source).map c, P (c.symm z) := by
    rw [hμ c hc]
    exact (withDensity_absolutelyContinuous _ _).ae_le ((ae_restrict_iff' c.open_target.measurableSet).2 hP)
  have h2 := (ae_restrict_iff' c.open_source.measurableSet).1 (ae_of_ae_map hcm h1)
  filter_upwards [h2] with x hx hxc
  have h3 := hx hxc
  rwa [c.left_inv hxc] at h3

/-- An integrable function on the surface is integrable in the chart, with the density of the area. -/
theorem integrable_chart (hμ : h.IsArea μ) (hc : HolChart c) {u : X → ℂ} (hum : Measurable u) (hu : Integrable u μ) :
    IntegrableOn (fun z => h.dens c z • u (c.symm z)) c.target := by
  have hcm : AEMeasurable c (μ.restrict c.source) := c.continuousOn.aemeasurable c.open_source.measurableSet
  have hd : ContinuousOn (h.dens c) c.target := (h.smooth c hc).continuousOn
  have hgm : AEStronglyMeasurable (fun z => u (c.symm z)) (volume.restrict c.target) :=
    (hum.comp_aemeasurable (c.continuousOn_symm.aemeasurable c.open_target.measurableSet)).aestronglyMeasurable
  have h1 : Integrable (fun z => u (c.symm z)) ((μ.restrict c.source).map c) := by
    have h2 : AEStronglyMeasurable (fun z => u (c.symm z)) ((μ.restrict c.source).map c) := by
      rw [hμ c hc]; exact hgm.mono_ac (withDensity_absolutelyContinuous _ _)
    rw [integrable_map_measure h2 hcm]
    exact hu.integrableOn.congr_fun (fun x hx => by simp only [Function.comp_apply, c.left_inv hx])
      c.open_source.measurableSet
  rw [hμ c hc, integrable_withDensity_iff_integrable_smul₀' (hd.aemeasurable c.open_target.measurableSet).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
  exact IntegrableOn.congr_fun h1 (fun z hz => by simp only [ENNReal.toReal_ofReal (h.pos c hc z hz).le])
    c.open_target.measurableSet

/-- The component of an integrable `u` is integrable on compact parts of the chart: there the weight and the density are
bounded from below. -/
theorem comp_integrableOn (M : LineData X) (hμ : h.IsArea M.ν) {u : X → ℂ} (hum : Measurable u)
    (hu : Integrable u M.ν) (i : M.E.ι) {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ (M.E.chart i).target) :
    IntegrableOn (fun z => comp M u i ((M.E.chart i).symm z)) K := by
  have hc := M.E.chart_hol i
  set c := M.E.chart i with hcdef
  have hcont : ContinuousOn (fun z => (h.dens c z * √(M.w.w i (c.symm z)))⁻¹) K := by
    refine ContinuousOn.inv₀ ?_ fun z hz => ?_
    · exact (((h.smooth c hc).continuousOn).mul ((M.w.smooth i).continuousOn.sqrt)).mono hKt
    · exact (mul_pos (h.pos c hc z (hKt hz)) (Real.sqrt_pos.2 (M.w.pos i _ (c.map_target (hKt hz))))).ne'
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  have h1 := (integrable_chart hμ hc hum hu).mono_set hKt
  have hm : AEStronglyMeasurable (fun z => comp M u i (c.symm z)) (volume.restrict K) :=
    ((comp_measurable M hum i).comp_aemeasurable
      ((c.continuousOn_symm.mono hKt).aemeasurable hK.measurableSet)).aestronglyMeasurable
  refine Integrable.mono' (h1.norm.const_mul C) hm ((ae_restrict_iff' hK.measurableSet).2
    (Filter.Eventually.of_forall fun z hz => ?_))
  have hz' := hKt hz
  have hd := h.pos c hc z hz'
  have hw := Real.sqrt_pos.2 (M.w.pos i _ (c.map_target hz'))
  have h2 := comp_norm M u (i := i) (c.map_target hz')
  have h3 := (le_abs_self _).trans (hC z hz)
  rw [norm_smul, Real.norm_of_nonneg hd.le, ← h2]
  have h4 : ‖comp M u i (c.symm z)‖ = (h.dens c z * √(M.w.w i (c.symm z)))⁻¹ *
      (h.dens c z * (√(M.w.w i (c.symm z)) * ‖comp M u i (c.symm z)‖)) := by
    field_simp
  rw [h4]
  conv_rhs => rw [← h4]
  refine mul_le_mul_of_nonneg_right h3 (by positivity)

end Charts

/-! ### The weak equation in one chart -/

section Weak

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] (M : LineData X)

/-- The product of `u` with a section, in an arbitrary trivialization. -/
theorem flat_pair (u : X → ℂ) {s : M.E.ι → X → ℂ} (hs : M.E.IsSection s) {i : M.E.ι} {x : X}
    (hi : x ∈ (M.E.chart i).source) :
    conj (u x) * M.flat s x = (M.w.w i x : ℂ) * (conj (comp M u i x) * s i x) := by
  have hj := M.j_mem x
  have hw := (M.w.pos _ x hj).le
  have h1 : (√(M.w.w (M.j x) x) : ℂ) * (√(M.w.w (M.j x) x) : ℂ) = (M.w.w (M.j x) x : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt hw]
  have h2 : ((M.w.w (M.j x) x : ℝ) : ℂ) = (M.w.w i x : ℂ) * (conj (M.E.g i (M.j x) x) * M.E.g i (M.j x) x) := by
    rw [M.w.change i (M.j x) x ⟨hi, hj⟩, conj_mul']; push_cast; rfl
  conv_lhs => rw [← comp_flat M u x]
  rw [LineData.flat, comp_change M u i (M.j x) hi hj, hs.change i (M.j x) x ⟨hi, hj⟩, map_mul, map_mul, conj_ofReal]
  linear_combination (conj (comp M u (M.j x) x) * s (M.j x) x) * h1 +
    (conj (comp M u (M.j x) x) * s (M.j x) x) * h2

/-- The product of two forms, in an arbitrary trivialization. -/
theorem flatForm_pair (h : SurfMetric X) {f g : M.E.ι → X → ℂ} (hf : M.E.IsForm f) (hg : M.E.IsForm g) {i : M.E.ι}
    {x : X} (hi : x ∈ (M.E.chart i).source) : conj (M.flatForm h f x) * M.flatForm h g x =
      (M.w.w i x : ℂ) * (conj (f i x) * g i x) * ((2 / h.dens (M.E.chart i) (M.E.chart i x) : ℝ) : ℂ) := by
  have hj := M.j_mem x
  have hw := M.w.pos _ x hj
  have hd := Solve.dens_pos_at M h x
  have hne := deriv_trans_ne h (M.E.chart_hol i) (M.E.chart_hol (M.j x)) hi hj
  set d := deriv (fun z => M.E.chart (M.j x) ((M.E.chart i).symm z)) (M.E.chart i x) with hddef
  have hd0 : (h.dens (M.E.chart (M.j x)) (M.E.chart (M.j x) x) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : (√(M.w.w (M.j x) x * (2 / h.dens (M.E.chart (M.j x)) (M.E.chart (M.j x) x))) : ℂ) *
      (√(M.w.w (M.j x) x * (2 / h.dens (M.E.chart (M.j x)) (M.E.chart (M.j x) x))) : ℂ) =
      (M.w.w (M.j x) x : ℂ) * (2 / (h.dens (M.E.chart (M.j x)) (M.E.chart (M.j x) x) : ℂ)) := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  have h2 : ((M.w.w (M.j x) x : ℝ) : ℂ) = (M.w.w i x : ℂ) * (conj (M.E.g i (M.j x) x) * M.E.g i (M.j x) x) := by
    rw [M.w.change i (M.j x) x ⟨hi, hj⟩, conj_mul']; push_cast; rfl
  have h3 : ((h.dens (M.E.chart i) (M.E.chart i x) : ℝ) : ℂ) =
      (h.dens (M.E.chart (M.j x)) (M.E.chart (M.j x) x) : ℂ) * (conj d * d) := by
    rw [h.change _ _ (M.E.chart_hol i) (M.E.chart_hol (M.j x)) x ⟨hi, hj⟩, conj_mul']; push_cast; rfl
  have c1 : conj d ≠ 0 := (map_ne_zero _).2 hne
  have h4 : conj (M.flatForm h f x) * M.flatForm h g x =
      ((M.w.w (M.j x) x : ℂ) * (2 / (h.dens (M.E.chart (M.j x)) (M.E.chart (M.j x) x) : ℂ))) *
        (conj (f (M.j x) x) * g (M.j x) x) := by
    rw [← h1, LineData.flatForm, LineData.flatForm, map_mul, conj_ofReal]; ring
  rw [h4, h2, hf.change i (M.j x) x ⟨hi, hj⟩, hg.change i (M.j x) x ⟨hi, hj⟩, ofReal_div, h3, ← hddef]
  simp only [map_mul, conj_conj, ofReal_ofNat]
  field_simp

variable [T2Space X] [BorelSpace X]

/-- **The weak equation in one chart**: `∫ uᵢ ∂̄η = -∫ fᵢ η`. Test the weak equation with `testForm M.w i η`. -/
theorem weak_chart {h : SurfMetric X} (hμ : h.IsArea M.ν) {f : M.E.ι → X → ℂ} (hf : M.E.IsForm f) {u : X → ℂ}
    (hu : Measurable u) (hw : ∀ g, M.E.IsForm g → ∫ x, conj (u x) * M.flat (adj M.w h g) x ∂M.ν =
      ∫ x, conj (M.flatForm h f x) * M.flatForm h g x ∂M.ν) (i : M.E.ι) {η : ℂ → ℂ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ (M.E.chart i).target) :
    ∫ z, comp M u i ((M.E.chart i).symm z) * dbarC η z = -∫ z, f i ((M.E.chart i).symm z) * η z := by
  have hch := M.E.chart_hol i
  have hg := testForm_isForm M.w hη hc hs
  have hsec := adj_isSection M.w h hg
  have h0 := hw _ hg
  set c := M.E.chart i with hcdef
  have hoff (x : X) (hx : x ∉ c.source) : x ∉ c.symm '' tsupport η := by
    rintro ⟨y, hy, rfl⟩
    exact hx (c.map_target (hs hy))
  have a1 : ∀ x ∉ c.source, conj (u x) * M.flat (adj M.w h (testForm M.w i η)) x = 0 := fun x hx => by
    rw [LineData.flat, adj_testForm_off M.w h hc hs _ (hoff x hx), mul_zero, mul_zero]
  have a2 : ∀ x ∉ c.source, conj (M.flatForm h f x) * M.flatForm h (testForm M.w i η) x = 0 := fun x hx => by
    rw [LineData.flatForm, LineData.flatForm, testForm_off M.w _ (hoff x hx), mul_zero, mul_zero]
  have m1 : Measurable fun x => conj (u x) * M.flat (adj M.w h (testForm M.w i η)) x :=
    (continuous_conj.measurable.comp hu).mul (Solve.measurable_flat M hsec)
  have m2 : Measurable fun x => conj (M.flatForm h f x) * M.flatForm h (testForm M.w i η) x :=
    (continuous_conj.measurable.comp (Solve.measurable_flatForm M h hf)).mul (Solve.measurable_flatForm M h hg)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero a1, ← setIntegral_eq_integral_of_forall_compl_eq_zero a2,
    setInt_complex hμ hch m1, setInt_complex hμ hch m2] at h0
  have b1 : ∫ z in c.target, (h.dens c z : ℂ) * (conj (u (c.symm z)) *
      M.flat (adj M.w h (testForm M.w i η)) (c.symm z)) =
      ∫ z in c.target, (-2 : ℂ) * conj (comp M u i (c.symm z) * dbarC η z) := by
    refine setIntegral_congr_fun c.open_target.measurableSet fun z hz => ?_
    have hx := c.map_target hz
    have hd : (h.dens c z : ℂ) ≠ 0 := by exact_mod_cast (h.pos c hch z hz).ne'
    have hw0 : (M.w.w i (c.symm z) : ℂ) ≠ 0 := by exact_mod_cast (M.w.pos i _ hx).ne'
    rw [flat_pair M u hsec hx, adj_testForm M.w h hη hx, ← hcdef, c.right_inv hz, map_mul]
    push_cast
    field_simp
  have b2 : ∫ z in c.target, (h.dens c z : ℂ) * (conj (M.flatForm h f (c.symm z)) *
      M.flatForm h (testForm M.w i η) (c.symm z)) = ∫ z in c.target, (2 : ℂ) * conj (f i (c.symm z) * η z) := by
    refine setIntegral_congr_fun c.open_target.measurableSet fun z hz => ?_
    have hx := c.map_target hz
    have hd : (h.dens c z : ℂ) ≠ 0 := by exact_mod_cast (h.pos c hch z hz).ne'
    have hw0 : (M.w.w i (c.symm z) : ℂ) ≠ 0 := by exact_mod_cast (M.w.pos i _ hx).ne'
    rw [flatForm_pair M h hf hg hx, testForm_self M.w η hx, ← hcdef, c.right_inv hz, map_mul]
    push_cast
    field_simp
  rw [b1, b2, integral_const_mul, integral_const_mul, integral_conj, integral_conj] at h0
  have e1 : ∀ z ∉ c.target, comp M u i (c.symm z) * dbarC η z = 0 := fun z hz => by
    rw [PointFamily.dbarC_off fun h' => hz (hs h'), mul_zero]
  have e2 : ∀ z ∉ c.target, f i (c.symm z) * η z = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport fun h' => hz (hs h'), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero e1, setIntegral_eq_integral_of_forall_compl_eq_zero e2] at h0
  have h1 := congrArg conj h0
  simp only [map_mul, conj_conj, map_neg, map_ofNat] at h1
  linear_combination (-1 / 2 : ℂ) * h1

end Weak

/-! ### Regularity in the plane -/

section Regular

/-- **Regularity on the unit disc**: a weak solution of `∂̄ a = φ` on the disc of radius two is smooth on the unit disc.
Test with `η = 4 ∂Ψ` for real `Ψ`: then `∂̄ η = Δ Ψ` (`laplacian_eq_dC_dbarC`, `dC_real`), and one integration by parts
(`PointFamily.integral_parts` for the conjugates) gives `∫ a ΔΨ = ∫ 4 ∂φ Ψ`. Take real and imaginary parts, cut `4 ∂φ`
off with `Poisson.cut` and `a` with the indicator of the closed disc of radius three, and use `Poisson.weak_ae` twice:
`b = pot (re a) + i pot (im a)`. The equation `∂̄ b = φ` holds, because `∫ η (∂̄ b - φ) = 0` for all `η` with support in
the open unit disc (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`), and both sides are continuous. -/
theorem planar_unit {a φ : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hs : Metric.closedBall 0 3 ⊆ O)
    (ha : IntegrableOn a (Metric.closedBall 0 3)) (hφ : ContDiffOn ℝ ∞ φ O)
    (hw : ∀ η : ℂ → ℂ, ContDiff ℝ ∞ η → tsupport η ⊆ Metric.closedBall 0 2 →
      ∫ z, a z * dbarC η z = -∫ z, φ z * η z) :
    ∃ b : ℂ → ℂ, ContDiff ℝ ∞ b ∧ (∀ᵐ z, z ∈ Metric.ball (0 : ℂ) 1 → a z = b z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, dbarC b z = φ z := by
  -- the plane functions: `a` cut off, and the right hand side `4 ∂φ` cut off
  set D : Set ℂ := Metric.closedBall 0 3 with hD
  have hDm : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  have h12 : Metric.ball (0 : ℂ) 1 ⊆ Metric.closedBall 0 2 :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have h23 : Metric.closedBall (0 : ℂ) 2 ⊆ D := Metric.closedBall_subset_closedBall (by norm_num)
  have ha1 : Integrable (D.indicator a) := ha.integrable_indicator hDm
  have hφ1 : ContDiffOn ℝ ∞ (fun z => 4 * dC φ z) O := contDiffOn_const.mul (contDiffOn_dC hO hφ)
  -- the equation for a real test function
  have key (Ψ : ℂ → ℝ) (hΨ : ContDiff ℝ ∞ Ψ) (hΨs : tsupport Ψ ⊆ Metric.closedBall 0 2) :
      Integrable (fun z => D.indicator a z * (Δ Ψ z : ℂ)) ∧ Integrable (fun z => 4 * dC φ z * (Ψ z : ℂ)) ∧
      ∫ z, D.indicator a z * (Δ Ψ z : ℂ) = ∫ z, 4 * dC φ z * (Ψ z : ℂ) := by
    have hΨc : HasCompactSupport Ψ := (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset (isClosed_tsupport Ψ) hΨs
    set P : ℂ → ℂ := fun z => (Ψ z : ℂ) with hP
    have hPd : ContDiff ℝ ∞ P := ofRealCLM.contDiff.comp hΨ
    have hPs : tsupport P ⊆ tsupport Ψ := closure_mono fun z hz h0 => hz (by simp only [hP, h0, ofReal_zero])
    have hPc : HasCompactSupport P := hΨc.of_isClosed_subset (isClosed_tsupport P) hPs
    have hPO : tsupport P ⊆ O := hPs.trans (hΨs.trans (h23.trans hs))
    have hPr (z : ℂ) : dC P z = conj (dbarC P z) := dC_real (hΨ.differentiable (by simp) z)
    have hPr' (z : ℂ) : conj (dC P z) = dbarC P z := by rw [hPr, conj_conj]
    have hη : ContDiff ℝ ∞ fun z => 4 * dC P z := contDiff_const.mul (PointFamily.smooth_dC hPd)
    have hηs : tsupport (fun z => 4 * dC P z) ⊆ tsupport P := by
      refine closure_minimal (fun z hz => ?_) (isClosed_tsupport P)
      by_contra h0
      exact hz (by simp only [hPr, PointFamily.dbarC_off h0, map_zero, mul_zero])
    have hηd (z : ℂ) : dbarC (fun z => 4 * dC P z) z = (Δ Ψ z : ℂ) := by
      have h1 : ContDiffAt ℝ 2 Ψ z := hΨ.contDiffAt.of_le (by simp)
      have h2 := laplacian_eq_dC_dbarC (contDiffAt_ofReal h1)
      rw [← laplacian_ofReal h1] at h2
      have h3 : DifferentiableAt ℝ (dbarC P) z := (PointFamily.smooth_dbarC hPd).differentiable (by simp) z
      have h4 : DifferentiableAt ℝ (dC P) z := (PointFamily.smooth_dC hPd).differentiable (by simp) z
      have h5 : dbarC (dC P) z = conj (dC (dbarC P) z) := by rw [← dbarC_conj h3, funext hPr]
      rw [dbarC_mul (F := fun _ => (4 : ℂ)) (differentiableAt_const _) h4, dbarC_const, h5, zero_mul, zero_add]
      have h6 := congrArg conj h2
      rw [conj_ofReal, map_mul, map_ofNat] at h6
      exact h6.symm
    have h0 := hw _ hη (hηs.trans (hPs.trans hΨs))
    simp only [hηd] at h0
    have hoff (z : ℂ) (hz : z ∉ D) : (Δ Ψ z : ℂ) = 0 := by
      rw [Poisson.lap_off fun h => hz (h23 (hΨs h)), ofReal_zero]
    have hind (z : ℂ) : D.indicator a z * (Δ Ψ z : ℂ) = a z * (Δ Ψ z : ℂ) := by
      by_cases hz : z ∈ D
      · rw [indicator_of_mem hz]
      · rw [hoff z hz, mul_zero, mul_zero]
    -- integration by parts for `∂`, by conjugation
    have hφc : ContDiffOn ℝ ∞ (fun z => conj (φ z)) O := conjCLE.contDiff.comp_contDiffOn hφ
    have h1 := PointFamily.integral_parts hPd hPc hO hPO hφc
    have h2 : ∫ z, P z * dC φ z = -∫ z, dC P z * φ z := by
      have e1 : ∀ z, P z * dbarC (fun z => conj (φ z)) z = conj (P z * dC φ z) := fun z => by
        by_cases hz : z ∈ O
        · rw [dbarC_conj ((hφ.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)), map_mul]
          simp only [hP, conj_ofReal]
        · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hPO h), zero_mul, zero_mul, map_zero]
      have e2 : ∀ z, dbarC P z * conj (φ z) = conj (dC P z * φ z) := fun z => by rw [map_mul, hPr']
      simp only [e1, e2, integral_conj] at h1
      have h3 := congrArg conj h1
      rwa [conj_conj, map_neg, conj_conj] at h3
    have i2 : Integrable (fun z => 4 * dC φ z * (Ψ z : ℂ)) := by
      obtain ⟨c1, c2⟩ := PointFamily.cut_smooth hPd hPc hO hPO hφ1
      exact (c1.continuous.integrable_of_hasCompactSupport c2).congr (Filter.Eventually.of_forall fun z => mul_comm _ _)
    refine ⟨?_, i2, ?_⟩
    · have hL : Continuous fun z => (Δ Ψ z : ℂ) := continuous_ofReal.comp (Poisson.contDiff_lap hΨ).continuous
      have hLc : HasCompactSupport fun z => (Δ Ψ z : ℂ) := (Poisson.lap_compact hΨc).comp_left (g := fun t : ℝ => (t : ℂ)) ofReal_zero
      obtain ⟨B, hB⟩ := hLc.exists_bound_of_continuous hL
      exact ha1.mul_bdd hL.aestronglyMeasurable (Filter.Eventually.of_forall hB)
    · simp only [hind, h0]
      have e3 : ∀ z, φ z * (4 * dC P z) = 4 * (dC P z * φ z) := fun z => by ring
      have e4 : ∀ z, 4 * dC φ z * (Ψ z : ℂ) = 4 * (P z * dC φ z) := fun z => by simp only [hP]; ring
      simp only [e3, e4, integral_const_mul, h2]
      ring
  -- the two real parts
  have hs' : Metric.closedBall (0 : ℂ) 3 ⊆ O := hs
  have r1 : ContDiffOn ℝ ∞ (fun z => (4 * dC φ z).re) O := reCLM.contDiff.comp_contDiffOn hφ1
  have r2 : ContDiffOn ℝ ∞ (fun z => (4 * dC φ z).im) O := imCLM.contDiff.comp_contDiffOn hφ1
  have w1 := Poisson.weak_ae (a := fun z => (D.indicator a z).re) ha1.re (Poisson.cut_contDiff hO r1 hs')
    (Poisson.cut_compact _) fun Ψ hΨ hΨs => by
      obtain ⟨i1, i2, e⟩ := key Ψ hΨ hΨs
      have e1 := congrArg Complex.re e
      have f1 := integral_re i1
      have f2 := integral_re i2
      simp only [RCLike.re_eq_complex_re] at f1 f2
      rw [← f1, ← f2] at e1
      simp only [re_mul_ofReal] at e1
      rw [e1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ tsupport Ψ
      · simp only [Poisson.cut_eq (hΨs hz)]
      · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have w2 := Poisson.weak_ae (a := fun z => (D.indicator a z).im) ha1.im (Poisson.cut_contDiff hO r2 hs')
    (Poisson.cut_compact _) fun Ψ hΨ hΨs => by
      obtain ⟨i1, i2, e⟩ := key Ψ hΨ hΨs
      have e1 := congrArg Complex.im e
      have f1 := integral_im i1
      have f2 := integral_im i2
      simp only [RCLike.im_eq_complex_im] at f1 f2
      rw [← f1, ← f2] at e1
      simp only [im_mul_ofReal] at e1
      rw [e1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ tsupport Ψ
      · simp only [Poisson.cut_eq (hΨs hz)]
      · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  set p1 := Poisson.pot (fun z => (D.indicator a z).re) (Poisson.cut fun z => (4 * dC φ z).re) with hp1
  set p2 := Poisson.pot (fun z => (D.indicator a z).im) (Poisson.cut fun z => (4 * dC φ z).im) with hp2
  have s1 : ContDiff ℝ ∞ p1 := Poisson.pot_contDiff ha1.re (Poisson.cut_contDiff hO r1 hs') (Poisson.cut_compact _)
  have s2 : ContDiff ℝ ∞ p2 := Poisson.pot_contDiff ha1.im (Poisson.cut_contDiff hO r2 hs') (Poisson.cut_compact _)
  set b : ℂ → ℂ := fun z => (p1 z : ℂ) + (p2 z : ℂ) * I with hb
  have hbs : ContDiff ℝ ∞ b := (ofRealCLM.contDiff.comp s1).add ((ofRealCLM.contDiff.comp s2).mul contDiff_const)
  have hab : ∀ᵐ z, z ∈ Metric.ball (0 : ℂ) 1 → a z = b z := by
    filter_upwards [w1, w2] with z h1 h2 hz
    have h3 : D.indicator a z = a z := indicator_of_mem (h23 (h12 hz)) a
    simp only [hb, ← h1 hz, ← h2 hz, h3, re_add_im]
  refine ⟨b, hbs, hab, ?_⟩
  -- the equation for `b`
  have hbO : Metric.ball (0 : ℂ) 1 ⊆ O := h12.trans (h23.trans hs)
  have c1 : ContinuousOn (fun z => dbarC b z - φ z) (Metric.ball 0 1) :=
    (PointFamily.smooth_dbarC hbs).continuous.continuousOn.sub (hφ.continuousOn.mono hbO)
  have hz := Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero (U := Metric.ball (0 : ℂ) 1)
    (μ := volume) (f := fun z => dbarC b z - φ z)
    (c1.locallyIntegrableOn Metric.isOpen_ball.measurableSet) ?_
  · have h1 : (fun z => dbarC b z - φ z) =ᵐ[volume.restrict (Metric.ball (0 : ℂ) 1)] fun _ => 0 :=
      (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 hz
    have h2 := Measure.eqOn_open_of_ae_eq h1 Metric.isOpen_ball c1 continuousOn_const
    exact fun z hz => sub_eq_zero.1 (h2 hz)
  intro ψ hψ hψc hψs
  set P : ℂ → ℂ := fun z => (ψ z : ℂ) with hP
  have hPd : ContDiff ℝ ∞ P := ofRealCLM.contDiff.comp hψ
  have hPs : tsupport P ⊆ tsupport ψ := closure_mono fun z hz h0 => hz (by simp only [hP, h0, ofReal_zero])
  have hPc : HasCompactSupport P := hψc.of_isClosed_subset (isClosed_tsupport P) hPs
  have h1 := hw P hPd (hPs.trans (hψs.trans h12))
  have h2 : ∫ z, a z * dbarC P z = ∫ z, dbarC P z * b z := by
    refine integral_congr_ae ?_
    filter_upwards [hab] with z hz
    by_cases h : z ∈ tsupport P
    · rw [hz (hψs (hPs h)), mul_comm]
    · rw [PointFamily.dbarC_off h, mul_zero, zero_mul]
  have h3 := PointFamily.integral_parts hPd hPc isOpen_univ (subset_univ _) hbs.contDiffOn
  obtain ⟨g1, g2⟩ := PointFamily.cut_smooth hPd hPc isOpen_univ (subset_univ _)
    (PointFamily.smooth_dbarC hbs).contDiffOn
  obtain ⟨g3, g4⟩ := PointFamily.cut_smooth hPd hPc hO (hPs.trans (hψs.trans hbO)) hφ
  have h4 : ∀ z, ψ z • (dbarC b z - φ z) = P z * dbarC b z - P z * φ z := fun z => by
    rw [real_smul, mul_sub]
  simp only [h4]
  rw [integral_sub (g1.continuous.integrable_of_hasCompactSupport g2)
    (g3.continuous.integrable_of_hasCompactSupport g4), h3, ← h2, h1, neg_neg, sub_eq_zero]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => mul_comm _ _)

/-- The same for an arbitrary disc: `planar_unit` for `ζ ↦ a (z₀ + r ζ)` and `ζ ↦ r φ (z₀ + r ζ)`. -/
theorem planar {a φ : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (z₀ : ℂ) {r : ℝ} (hr : 0 < r)
    (hs : Metric.closedBall z₀ (3 * r) ⊆ O) (ha : IntegrableOn a (Metric.closedBall z₀ (3 * r)))
    (hφ : ContDiffOn ℝ ∞ φ O) (hw : ∀ η : ℂ → ℂ, ContDiff ℝ ∞ η → tsupport η ⊆ Metric.closedBall z₀ (2 * r) →
      ∫ z, a z * dbarC η z = -∫ z, φ z * η z) :
    ∃ b : ℂ → ℂ, ContDiff ℝ ∞ b ∧ (∀ᵐ z, z ∈ Metric.ball z₀ r → a z = b z) ∧
      ∀ z ∈ Metric.ball z₀ r, dbarC b z = φ z := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hL (ζ : ℂ) : HasDerivAt (fun ζ : ℂ => z₀ + r * ζ) (r : ℂ) ζ := by
    simpa using ((hasDerivAt_id ζ).const_mul (r : ℂ)).const_add z₀
  have hLs : ContDiff ℝ ∞ fun ζ : ℂ => z₀ + r * ζ := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hM (z : ℂ) : HasDerivAt (fun z : ℂ => (r : ℂ)⁻¹ * (z - z₀)) (r : ℂ)⁻¹ z := by
    simpa using ((hasDerivAt_id z).sub_const z₀).const_mul (r : ℂ)⁻¹
  have hMs : ContDiff ℝ ∞ fun z : ℂ => (r : ℂ)⁻¹ * (z - z₀) := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hLM (z : ℂ) : z₀ + r * ((r : ℂ)⁻¹ * (z - z₀)) = z := by field_simp; ring
  have hML (ζ : ℂ) : (r : ℂ)⁻¹ * (z₀ + r * ζ - z₀) = ζ := by field_simp; ring
  have hball {t : ℝ} {ζ : ℂ} (h : ζ ∈ Metric.closedBall (0 : ℂ) t) : z₀ + r * ζ ∈ Metric.closedBall z₀ (t * r) := by
    rw [mem_closedBall_zero_iff] at h
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hr.le, mul_comm]
    exact mul_le_mul_of_nonneg_right h hr.le
  have hball' {t : ℝ} {ζ : ℂ} (h : z₀ + r * ζ ∈ Metric.closedBall z₀ (t * r)) : ζ ∈ Metric.closedBall (0 : ℂ) t := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hr.le,
      mul_comm] at h
    rw [mem_closedBall_zero_iff]
    exact le_of_mul_le_mul_right h hr
  -- the change of the variable in integrals
  have hint (F : ℂ → ℂ) : ∫ ζ, F (z₀ + r * ζ) = ((r ^ 2)⁻¹ : ℝ) • ∫ z, F z := by
    have h1 := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ) (fun z => F (z₀ + z)) r (hR := hr.le)
    simp only [real_smul, finrank_real_complex] at h1
    rw [h1, integral_add_left_eq_self (fun z => F z) z₀, real_smul]
  have ha' : IntegrableOn (fun ζ => a (z₀ + r * ζ)) (Metric.closedBall 0 3) := by
    have hm : MeasurableSet (Metric.closedBall (0 : ℂ) 3) := Metric.isClosed_closedBall.measurableSet
    have h1 := (ha.integrable_indicator Metric.isClosed_closedBall.measurableSet).comp_add_left z₀
    have h2 := h1.comp_smul (R := r) hr.ne'
    rw [← integrable_indicator_iff hm]
    refine h2.congr (Filter.Eventually.of_forall fun ζ => ?_)
    simp only [real_smul]
    by_cases hζ : ζ ∈ Metric.closedBall (0 : ℂ) 3
    · rw [indicator_of_mem (hball hζ), indicator_of_mem hζ]
    · rw [indicator_of_notMem fun h => hζ (hball' h), indicator_of_notMem hζ]
  obtain ⟨b, hb1, hb2, hb3⟩ := planar_unit (a := fun ζ => a (z₀ + r * ζ)) (φ := fun ζ => r * φ (z₀ + r * ζ))
    (O := (fun ζ : ℂ => z₀ + r * ζ) ⁻¹' O) (hO.preimage hLs.continuous) (fun ζ hζ => hs (hball hζ)) ha'
    (contDiffOn_const.mul (hφ.comp hLs.contDiffOn fun ζ hζ => hζ)) fun η hη hηs => by
      have h1 : ContDiff ℝ ∞ fun z => η ((r : ℂ)⁻¹ * (z - z₀)) := hη.comp hMs
      have h2 : tsupport (fun z => η ((r : ℂ)⁻¹ * (z - z₀))) ⊆ Metric.closedBall z₀ (2 * r) := by
        refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
        have h3 := hball (hηs (subset_tsupport η hz))
        rwa [hLM] at h3
      have h3 (z : ℂ) : dbarC (fun z => η ((r : ℂ)⁻¹ * (z - z₀))) z = (r : ℂ)⁻¹ * dbarC η ((r : ℂ)⁻¹ * (z - z₀)) := by
        rw [dbarC_comp_hol (F := η) (φ := fun z => (r : ℂ)⁻¹ * (z - z₀)) (hη.differentiable (by simp) _)
          (hM z).differentiableAt, (hM z).deriv, map_inv₀, conj_ofReal]
      have h4 := congrArg (fun t : ℂ => ((r ^ 2)⁻¹ : ℝ) • t) (hw _ h1 h2)
      simp only [smul_neg] at h4
      rw [← hint, ← hint] at h4
      simp only [h3, hML] at h4
      have e1 : ∀ ζ, a (z₀ + r * ζ) * ((r : ℂ)⁻¹ * dbarC η ζ) = (r : ℂ)⁻¹ * (a (z₀ + r * ζ) * dbarC η ζ) := fun ζ => by
        ring
      have e2 : ∀ ζ, r * φ (z₀ + r * ζ) * η ζ = r * (φ (z₀ + r * ζ) * η ζ) := fun ζ => by ring
      simp only [e1, integral_const_mul] at h4
      simp only [e2, integral_const_mul]
      have h5 := congrArg (fun t : ℂ => (r : ℂ) * t) h4
      simp only [mul_inv_cancel_left₀ hr0] at h5
      rw [h5, mul_neg]
  have hmem {z : ℂ} (hz : z ∈ Metric.ball z₀ r) : (r : ℂ)⁻¹ * (z - z₀) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hr.le, inv_mul_eq_div, div_lt_one hr]
    exact hz
  refine ⟨fun z => b ((r : ℂ)⁻¹ * (z - z₀)), hb1.comp hMs, ?_, fun z hz => ?_⟩
  · have h1 : ∀ᵐ z : ℂ, r⁻¹ • z ∈ Metric.ball (0 : ℂ) 1 → a (z₀ + r * (r⁻¹ • z)) = b (r⁻¹ • z) := by
      refine ae_of_ae_map (f := fun z : ℂ => r⁻¹ • z)
        (p := fun ζ => ζ ∈ Metric.ball (0 : ℂ) 1 → a (z₀ + r * ζ) = b ζ) (measurable_const_smul r⁻¹).aemeasurable ?_
      rw [Measure.map_addHaar_smul volume (inv_ne_zero hr.ne')]
      exact Measure.ae_smul_measure hb2 _
    have h2 := (measurePreserving_sub_right (volume : Measure ℂ) z₀).quasiMeasurePreserving.ae h1
    filter_upwards [h2] with z h3 hz
    simp only [real_smul, ofReal_inv] at h3
    have h4 := h3 (hmem hz)
    rwa [hLM] at h4
  · rw [dbarC_comp_hol (F := b) (φ := fun z => (r : ℂ)⁻¹ * (z - z₀)) (hb1.differentiable (by simp) _)
      (hM z).differentiableAt, (hM z).deriv, hb3 _ (hmem hz), hLM, map_inv₀, conj_ofReal, inv_mul_cancel_left₀ hr0]

/-- Local solutions fit together: on the intersection of two discs they agree almost everywhere, so everywhere. -/
theorem planar_glue {T : Set ℂ} {a φ : ℂ → ℂ} (H : ∀ z₀ ∈ T, ∃ r > 0, Metric.ball z₀ r ⊆ T ∧ ∃ b : ℂ → ℂ,
      ContDiff ℝ ∞ b ∧ (∀ᵐ z, z ∈ Metric.ball z₀ r → a z = b z) ∧ ∀ z ∈ Metric.ball z₀ r, dbarC b z = φ z) :
    ∃ b : ℂ → ℂ, ContDiffOn ℝ ∞ b T ∧ (∀ᵐ z, z ∈ T → a z = b z) ∧ ∀ z ∈ T, dbarC b z = φ z := by
  classical
  choose! r hr hrT b hb1 hb2 hb3 using H
  have key (z₀ : ℂ) (h₀ : z₀ ∈ T) (z : ℂ) (hz : z ∈ Metric.ball z₀ (r z₀)) : b z z = b z₀ z := by
    have hzT := hrT z₀ h₀ hz
    have hO : IsOpen (Metric.ball z₀ (r z₀) ∩ Metric.ball z (r z)) := Metric.isOpen_ball.inter Metric.isOpen_ball
    have h1 : b z =ᵐ[volume.restrict (Metric.ball z₀ (r z₀) ∩ Metric.ball z (r z))] b z₀ := by
      refine (ae_restrict_iff' hO.measurableSet).2 ?_
      filter_upwards [hb2 z₀ h₀, hb2 z hzT] with ζ h2 h3 hζ
      rw [← h2 hζ.1, ← h3 hζ.2]
    exact Measure.eqOn_open_of_ae_eq h1 hO (hb1 z hzT).continuous.continuousOn (hb1 z₀ h₀).continuous.continuousOn
      ⟨hz, Metric.mem_ball_self (hr z hzT)⟩
  have hev (z₀ : ℂ) (h₀ : z₀ ∈ T) : (fun z => b z z) =ᶠ[𝓝 z₀] b z₀ := by
    filter_upwards [Metric.ball_mem_nhds z₀ (hr z₀ h₀)] with z hz using key z₀ h₀ z hz
  refine ⟨fun z => b z z, fun z₀ h₀ => ?_, ?_, fun z₀ h₀ => ?_⟩
  · exact ((hb1 z₀ h₀).contDiffAt.congr_of_eventuallyEq (hev z₀ h₀)).contDiffWithinAt
  · obtain ⟨t, htT, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := T)
      (f := fun z => Metric.ball z (r z)) fun z hz => mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z (hr z hz))
    have h1 : ∀ᵐ z, ∀ z₀ ∈ t, z ∈ Metric.ball z₀ (r z₀) → a z = b z₀ z :=
      (ae_ball_iff htc).2 fun z₀ h₀ => hb2 z₀ (htT h₀)
    filter_upwards [h1] with z hz hzT
    obtain ⟨z₀, h₀, h2⟩ := mem_iUnion₂.1 (ht hzT)
    rw [hz z₀ h₀ h2, key z₀ (htT h₀) z h2]
  · rw [dbarC_congr (hev z₀ h₀)]
    exact hb3 z₀ h₀ z₀ (Metric.mem_ball_self (hr z₀ h₀))

end Regular

/-! ### The smooth section -/

section Glue

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X]
  [BorelSpace X] (M : LineData X)

omit [IsManifold 𝓘(ℂ) ω X] in
/-- The smooth component in one trivialization, from `weak_chart`, `planar` and `planar_glue`. -/
theorem local_component {h : SurfMetric X} (hμ : h.IsArea M.ν) {f : M.E.ι → X → ℂ} (hf : M.E.IsForm f) {u : X → ℂ}
    (hum : Measurable u) (hu : Integrable u M.ν)
    (hw : ∀ g, M.E.IsForm g → ∫ x, conj (u x) * M.flat (adj M.w h g) x ∂M.ν =
      ∫ x, conj (M.flatForm h f x) * M.flatForm h g x ∂M.ν) (i : M.E.ι) :
    ∃ b : ℂ → ℂ, ContDiffOn ℝ ∞ b (M.E.chart i).target ∧
      (∀ᵐ z, z ∈ (M.E.chart i).target → comp M u i ((M.E.chart i).symm z) = b z) ∧
      ∀ z ∈ (M.E.chart i).target, dbarC b z = f i ((M.E.chart i).symm z) := by
  refine planar_glue fun z₀ hz₀ => ?_
  obtain ⟨r, hr, hrT⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((M.E.chart i).open_target.mem_nhds hz₀)
  have h3 : 3 * (r / 3) = r := by ring
  have hs : Metric.closedBall z₀ (3 * (r / 3)) ⊆ (M.E.chart i).target := by rwa [h3]
  have hr3 : 0 < r / 3 := by positivity
  refine ⟨r / 3, hr3, (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hrT,
    planar (M.E.chart i).open_target z₀ hr3 hs (comp_integrableOn M hμ hum hu i (isCompact_closedBall _ _) hs)
      (hf.smooth i) fun η hη hηs => ?_⟩
  refine weak_chart M hμ hf hum hw i hη ?_ (hηs.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans hs))
  exact (isCompact_closedBall z₀ (2 * (r / 3))).of_isClosed_subset (isClosed_tsupport η) hηs

omit [T2Space X] in
/-- The smooth components fit together to a section. On the intersection of two trivializations the rule of change holds
almost everywhere (`comp_change`, `ae_of_chart`), both sides are continuous, and nonempty open sets have positive measure
(`TwoForm.isOpenPos`). -/
theorem exists_section {h : SurfMetric X} (hμ : h.IsArea M.ν) {f : M.E.ι → X → ℂ} (hf : M.E.IsForm f) {u : X → ℂ}
    {b : M.E.ι → ℂ → ℂ} (hb1 : ∀ i, ContDiffOn ℝ ∞ (b i) (M.E.chart i).target)
    (hb2 : ∀ i, ∀ᵐ z, z ∈ (M.E.chart i).target → comp M u i ((M.E.chart i).symm z) = b i z)
    (hb3 : ∀ i, ∀ z ∈ (M.E.chart i).target, dbarC (b i) z = f i ((M.E.chart i).symm z)) :
    ∃ s, M.E.IsSection s ∧ M.E.dbar s = f ∧ M.flat s =ᵐ[M.ν] u := by
  classical
  have := TwoForm.isOpenPos hμ
  let s : M.E.ι → X → ℂ := fun i x => if x ∈ (M.E.chart i).source then b i (M.E.chart i x) else 0
  have hs (i : M.E.ι) {x : X} (hx : x ∈ (M.E.chart i).source) : s i x = b i (M.E.chart i x) := ite_eq_left hx
  have hsm (i : M.E.ι) : ContDiffOn ℝ ∞ (fun z => s i ((M.E.chart i).symm z)) (M.E.chart i).target :=
    (hb1 i).congr fun z hz => by rw [hs i ((M.E.chart i).map_target hz), (M.E.chart i).right_inv hz]
  have hae (i : M.E.ι) : ∀ᵐ x ∂M.ν, x ∈ (M.E.chart i).source → comp M u i x = s i x := by
    refine ae_of_chart hμ (M.E.chart_hol i) ?_
    filter_upwards [hb2 i] with z hz hzt
    rw [hs i ((M.E.chart i).map_target hzt), (M.E.chart i).right_inv hzt, hz hzt]
  have hcont (i : M.E.ι) : ContinuousOn (s i) (M.E.chart i).source := continuousOn_of_chart (hsm i).continuousOn
  refine ⟨s, ⟨hsm, fun i k x hx => ?_, fun i x hx => ite_eq_right hx⟩, ?_, ?_⟩
  · have hO : IsOpen ((M.E.chart i).source ∩ (M.E.chart k).source) :=
      (M.E.chart i).open_source.inter (M.E.chart k).open_source
    have hg : ContinuousOn (M.E.g i k) ((M.E.chart i).source ∩ (M.E.chart k).source) := by
      have h2 : ContinuousOn (fun x => M.E.g i k ((M.E.chart i).symm (M.E.chart i x)))
          ((M.E.chart i).source ∩ (M.E.chart k).source) :=
        (M.E.g_hol i k).continuousOn.comp ((M.E.chart i).continuousOn.mono inter_subset_left) fun x hx =>
          mem_trans_source hx.1 hx.2
      exact h2.congr fun x hx => by simp only [(M.E.chart i).left_inv hx.1]
    have h1 : s i =ᵐ[M.ν.restrict ((M.E.chart i).source ∩ (M.E.chart k).source)] fun x => M.E.g i k x * s k x := by
      refine (ae_restrict_iff' hO.measurableSet).2 ?_
      filter_upwards [hae i, hae k] with y h2 h3 hy
      rw [← h2 hy.1, ← h3 hy.2, comp_change M u i k hy.1 hy.2]
    exact Measure.eqOn_open_of_ae_eq h1 hO ((hcont i).mono inter_subset_left)
      (hg.mul ((hcont k).mono inter_subset_right)) hx
  · funext i x
    by_cases hx : x ∈ (M.E.chart i).source
    · have h1 : (fun z => s i ((M.E.chart i).symm z)) =ᶠ[𝓝 (M.E.chart i x)] b i := by
        filter_upwards [(M.E.chart i).open_target.mem_nhds ((M.E.chart i).map_source hx)] with z hz
        rw [hs i ((M.E.chart i).map_target hz), (M.E.chart i).right_inv hz]
      rw [HolLine.dbar_of_mem s hx, dbarC_congr h1, hb3 i _ ((M.E.chart i).map_source hx), (M.E.chart i).left_inv hx]
    · rw [HolLine.dbar_of_notMem s hx, hf.zero i x hx]
  · have h1 : ∀ᵐ x ∂M.ν, ∀ i ∈ range M.j, x ∈ (M.E.chart i).source → comp M u i x = s i x :=
      (ae_ball_iff M.j_fin.countable).2 fun i _ => hae i
    filter_upwards [h1] with x hx
    rw [LineData.flat, ← hx (M.j x) (mem_range_self x) (M.j_mem x), comp_flat]

end Glue

/-- **Regularity.** The weak solution is a smooth section `s` with `∂̄ s = f`, and `∫ |s|² = ‖u‖²`. -/
theorem dbarL2Estimate (hB : WeakSolution) : DbarL2Estimate := by
  intro X _ _ _ _ _ _ _ _ h μ hμ E w c hc hcurv f hf
  obtain ⟨j, j1, j2, j3⟩ := exists_choice E
  let M : LineData X := ⟨E, w, μ, j, j1, j2, j3⟩
  have hμ' : h.IsArea M.ν := hμ
  have : IsFiniteMeasure M.ν := h.finite_area hμ
  obtain ⟨u, hu1, hu2⟩ := hB X h M hμ' c hc hcurv f hf
  have hum : Measurable u := (Lp.stronglyMeasurable u).measurable
  have hui : Integrable u M.ν := (Lp.memLp u).integrable (by norm_num)
  choose b hb1 hb2 hb3 using local_component M hμ' hf hum hui hu2
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_section M hμ' hf hb1 hb2 hb3
  refine ⟨s, hs1, hs2, ?_⟩
  have h1 : ∫ x, w.nsq s x ∂μ = ‖u‖ ^ 2 := by
    rw [Solve.lp_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hs3] with x hx
    rw [← hx]
    exact (Solve.norm_flat_sq M hs1 x).symm
  rw [h1]
  exact hu1

/-- **The `L²` estimate for `∂̄` on a compact Riemann surface**, without a hypothesis. -/
theorem dbarL2Estimate_holds : DbarL2Estimate := dbarL2Estimate (weakSolution adjBound)

end DbarL2

end LaughlinBerry
