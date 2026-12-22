-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.HigherGenus
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-!
# The flat metric on a surface of genus one

A surface of genus one is the quotient of the plane by a lattice. The flat metric `|dz|²`, with the area
normalized to `2π`, is in its conformal class. The constant one-forms represent all closed forms modulo
exact ones, and the translations act on the surface.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

/-- A surface as the quotient of the plane by a lattice, with the flat metric of area `2π`, the constant
one-forms `w dz̄ + conj w dz`, and the translations. -/
structure FlatTorus (R : RefSurface) where
  π : ℂ → R.X
  ω₁ : ℂ
  ω₂ : ℂ
  orient : 0 < (conj ω₁ * ω₂).im
  cont : Continuous π
  surj : Function.Surjective π
  fib : ∀ z z', π z = π z' ↔ ∃ m n : ℤ, z' = z + m * ω₁ + n * ω₂
  hol : ∀ χ, HolChart χ → ∀ z, π z ∈ χ.source →
    DifferentiableAt ℂ (fun ζ => χ (π ζ)) z ∧ deriv (fun ζ => χ (π ζ)) z ≠ 0
  h : SurfMetric R.X
  area : Measure R.X
  isArea : h.IsArea area
  area_eq : area.real univ = 2 * Real.pi
  dens_eq : ∀ χ, HolChart χ → ∀ z, π z ∈ χ.source →
    h.dens χ (χ (π z)) * ‖deriv (fun ζ => χ (π ζ)) z‖ ^ 2 * (conj ω₁ * ω₂).im = 2 * Real.pi
  form : ℂ →ₗ[ℝ] closedForms R.X
  form_eq : ∀ w χ, HolChart χ → ∀ z, π z ∈ χ.source →
    (form w).1 χ (χ (π z)) * conj (deriv (fun ζ => χ (π ζ)) z) = w
  shift : ℂ → R.X ≃ₜ R.X
  shift_eq : ∀ c z, shift c (π z) = π (z + c)

namespace TorusMetric

/-- The projection of the plane onto the surface. -/
structure Cov (R : RefSurface) where
  π : ℂ → R.X
  ω₁ : ℂ
  ω₂ : ℂ
  li : LinearIndependent ℝ ![ω₁, ω₂]
  orient : 0 < (conj ω₁ * ω₂).im
  cont : Continuous π
  surj : Function.Surjective π
  fib : ∀ z z', π z = π z' ↔ ∃ m n : ℤ, z' = z + m * ω₁ + n * ω₂
  hol : ∀ χ, HolChart χ → ∀ z, π z ∈ χ.source →
    DifferentiableAt ℂ (fun ζ => χ (π ζ)) z ∧ deriv (fun ζ => χ (π ζ)) z ≠ 0

theorem im_ne_zero {ω₁ ω₂ : ℂ} (h : LinearIndependent ℝ ![ω₁, ω₂]) : (conj ω₁ * ω₂).im ≠ 0 := by
  intro h0
  have h1 : ω₁.re * ω₂.im - ω₁.im * ω₂.re = 0 := by
    simp only [mul_im, conj_re, conj_im] at h0
    linarith
  have h2 := LinearIndependent.pair_iff.1 h
  have h3 := h2 ω₂.im (-ω₁.im) (by
    apply Complex.ext <;> simp <;> linarith)
  have h4 := h2 ω₂.re (-ω₁.re) (by
    apply Complex.ext <;> simp <;> linarith)
  have h5 : ω₂ = 0 := Complex.ext h4.1 h3.1
  exact h.ne_zero 1 (by simpa using h5)

theorem exists_cov (TU : TorusUniformization) (R : RefSurface) (hg : R.g = 1) : Nonempty (Cov R) := by
  have B : SympBasis R.h R.area 1 := hg ▸ R.basis
  obtain ⟨π, ω₁, ω₂, hli, hc, hs, hf, hh⟩ := TU R.X R.h R.area R.isArea B
  rcases lt_or_gt_of_ne (im_ne_zero hli) with h | h
  · refine ⟨⟨π, ω₂, ω₁, LinearIndependent.pair_symm_iff.1 hli, ?_, hc, hs, fun z z' => ?_, hh⟩⟩
    · simp only [mul_im, conj_re, conj_im] at h ⊢
      linarith
    · rw [hf]
      constructor
      · rintro ⟨m, n, rfl⟩
        exact ⟨n, m, by ring⟩
      · rintro ⟨m, n, rfl⟩
        exact ⟨n, m, by ring⟩
  · exact ⟨⟨π, ω₁, ω₂, hli, h, hc, hs, hf, hh⟩⟩

namespace Cov

variable {R : RefSurface} (T : Cov R)

/-- The area of the period parallelogram. -/
def vol : ℝ := (conj T.ω₁ * T.ω₂).im

theorem vol_pos : 0 < T.vol := T.orient

variable {χ χ' : OpenPartialHomeomorph R.X ℂ}

theorem isOpen_dom : IsOpen {ζ | T.π ζ ∈ χ.source} := χ.open_source.preimage T.cont

theorem proj_analyticAt (hχ : HolChart χ) {z : ℂ} (hz : T.π z ∈ χ.source) :
    AnalyticAt ℂ (fun ζ => χ (T.π ζ)) z := by
  have h1 : DifferentiableOn ℂ (fun ζ => χ (T.π ζ)) {ζ | T.π ζ ∈ χ.source} :=
    fun ζ hζ => (T.hol χ hχ ζ hζ).1.differentiableWithinAt
  exact h1.analyticAt (T.isOpen_dom.mem_nhds hz)

/-- The projection has local holomorphic inverses. -/
theorem exists_inv (hχ : HolChart χ) {z : ℂ} (hz : T.π z ∈ χ.source) :
    ∃ κ : ℂ → ℂ, AnalyticAt ℂ κ (χ (T.π z)) ∧ κ (χ (T.π z)) = z ∧
      ∀ᶠ y in 𝓝 (χ (T.π z)), y ∈ χ.target ∧ T.π (κ y) = χ.symm y := by
  have h1 := T.proj_analyticAt hχ hz
  have h2 := (T.hol χ hχ z hz).2
  have h3 := h1.analyticAt_localInverse h2
  set κ := HasStrictDerivAt.localInverse _ _ z h1.hasStrictDerivAt h2 with hκ
  have h4 : κ (χ (T.π z)) = z := HasStrictFDerivAt.localInverse_apply_image _
  refine ⟨κ, h3, h4, ?_⟩
  have h5 : ∀ᶠ y in 𝓝 (χ (T.π z)), χ (T.π (κ y)) = y :=
    (h1.hasStrictDerivAt.hasStrictFDerivAt_equiv h2).eventually_right_inverse
  have h6 : ∀ᶠ y in 𝓝 (χ (T.π z)), T.π (κ y) ∈ χ.source := by
    have h7 : ContinuousAt (fun y => T.π (κ y)) (χ (T.π z)) :=
      T.cont.continuousAt.comp h3.continuousAt
    exact h7.eventually (χ.open_source.mem_nhds (by simp only [h4]; exact hz))
  filter_upwards [h5, h6, χ.open_target.mem_nhds (χ.map_source hz)] with y h7 h8 h9
  refine ⟨h9, ?_⟩
  conv_rhs => rw [← h7]
  rw [χ.left_inv h8]

/-- Two points over the same point differ by a period. -/
theorem exists_period {z z' : ℂ} (h : T.π z = T.π z') : ∃ c, z' = z + c ∧ ∀ ζ, T.π (ζ + c) = T.π ζ := by
  obtain ⟨m, n, h1⟩ := (T.fib z z').1 h
  refine ⟨m * T.ω₁ + n * T.ω₂, by rw [h1]; ring, fun ζ => ?_⟩
  exact ((T.fib ζ _).2 ⟨m, n, by ring⟩).symm

/-- A chosen point of the plane over a point of the surface. -/
def lift (x : R.X) : ℂ := Function.surjInv T.surj x

theorem π_lift (x : R.X) : T.π (T.lift x) = x := Function.surjInv_eq T.surj x

/-! ### The derivative of the projection as a function on the surface -/

/-- The derivative of the projection in the chart `χ`. -/
def lam (χ : OpenPartialHomeomorph R.X ℂ) (y : ℂ) : ℂ :=
  deriv (fun ζ => χ (T.π ζ)) (T.lift (χ.symm y))

theorem deriv_eq {z z' : ℂ} (h : T.π z = T.π z') :
    deriv (fun ζ => χ (T.π ζ)) z' = deriv (fun ζ => χ (T.π ζ)) z := by
  obtain ⟨c, rfl, hc⟩ := T.exists_period h
  have h1 : (fun ζ => χ (T.π (ζ + c))) = fun ζ => χ (T.π ζ) := funext fun ζ => by rw [hc]
  rw [← deriv_comp_add_const (fun ζ => χ (T.π ζ)) c z, h1]

theorem lam_eq {z : ℂ} (hz : T.π z ∈ χ.source) :
    T.lam χ (χ (T.π z)) = deriv (fun ζ => χ (T.π ζ)) z := by
  refine T.deriv_eq ?_
  rw [π_lift, χ.left_inv hz]

theorem exists_over {y : ℂ} (hy : y ∈ χ.target) : ∃ z, T.π z ∈ χ.source ∧ χ (T.π z) = y := by
  obtain ⟨z, hz⟩ := T.surj (χ.symm y)
  exact ⟨z, by rw [hz]; exact χ.map_target hy, by rw [hz, χ.right_inv hy]⟩

theorem lam_ne (hχ : HolChart χ) {y : ℂ} (hy : y ∈ χ.target) : T.lam χ y ≠ 0 := by
  obtain ⟨z, hz, rfl⟩ := T.exists_over hy
  rw [T.lam_eq hz]
  exact (T.hol χ hχ z hz).2

theorem lam_analyticAt (hχ : HolChart χ) {y : ℂ} (hy : y ∈ χ.target) : AnalyticAt ℂ (T.lam χ) y := by
  obtain ⟨z, hz, rfl⟩ := T.exists_over hy
  obtain ⟨κ, h1, h2, h3⟩ := T.exists_inv hχ hz
  have h4 : AnalyticAt ℂ (fun y => deriv (fun ζ => χ (T.π ζ)) (κ y)) (χ (T.π z)) := by
    refine AnalyticAt.comp (g := deriv fun ζ => χ (T.π ζ)) ?_ h1
    rw [h2]
    exact (T.proj_analyticAt hχ hz).deriv
  refine h4.congr ?_
  filter_upwards [h3] with y hy
  have h5 : T.π (κ y) ∈ χ.source := by rw [hy.2]; exact χ.map_target hy.1
  rw [← T.lam_eq h5, hy.2, χ.right_inv hy.1]

theorem lam_change (hχ : HolChart χ) (hχ' : HolChart χ') {x : R.X} (hx : x ∈ χ.source)
    (hx' : x ∈ χ'.source) :
    T.lam χ' (χ' x) = deriv (fun y => χ' (χ.symm y)) (χ x) * T.lam χ (χ x) := by
  obtain ⟨z, rfl⟩ := T.surj x
  rw [T.lam_eq hx, T.lam_eq hx']
  have h1 : HasDerivAt (fun y => χ' (χ.symm y)) (deriv (fun y => χ' (χ.symm y)) (χ (T.π z))) (χ (T.π z)) :=
    (trans_analyticAt hχ hχ' hx hx').differentiableAt.hasDerivAt
  have h2 := h1.comp z (T.hol χ hχ z hx).1.hasDerivAt
  rw [← h2.deriv]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [T.isOpen_dom.mem_nhds hx] with ζ hζ
  rw [Function.comp_apply, χ.left_inv hζ]

/-! ### The metric -/

/-- The flat metric of area `2π`. -/
def metric : SurfMetric R.X where
  dens χ y := 2 * Real.pi / T.vol / ‖T.lam χ y‖ ^ 2
  pos χ hχ y hy := by
    have h1 := T.vol_pos
    have h2 : 0 < ‖T.lam χ y‖ := norm_pos_iff.2 (T.lam_ne hχ hy)
    positivity
  smooth χ hχ y hy := by
    have h1 : ContDiffAt ℝ ∞ (T.lam χ) y := ((T.lam_analyticAt hχ hy).contDiffAt (n := ∞)).restrict_scalars ℝ
    have h2 : ‖T.lam χ y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (T.lam_ne hχ hy))
    exact (contDiffAt_const.div (h1.norm_sq ℝ) h2).contDiffWithinAt
  change χ χ' hχ hχ' x hx := by
    have h1 : ‖deriv (fun y => χ' (χ.symm y)) (χ x)‖ ≠ 0 :=
      norm_ne_zero_iff.2 (deriv_trans_ne R.h hχ hχ' hx.1 hx.2)
    have h2 : ‖T.lam χ (χ x)‖ ≠ 0 := norm_ne_zero_iff.2 (T.lam_ne hχ (χ.map_source hx.1))
    rw [T.lam_change hχ hχ' hx.1 hx.2, norm_mul, mul_pow]
    field_simp

/-! ### The area -/

/-- The basis of the plane that spans the lattice. -/
def bas : Module.Basis (Fin 2) ℝ ℂ :=
  basisOfLinearIndependentOfCardEqFinrank T.li (by simp [Complex.finrank_real_complex])

theorem bas_zero : T.bas 0 = T.ω₁ := by simp [bas]

theorem bas_one : T.bas 1 = T.ω₂ := by simp [bas]

/-- The image of the Lebesgue measure on the period parallelogram. -/
def push : Measure R.X := (volume.restrict (ZSpan.fundamentalDomain T.bas)).map T.π

theorem period_iff {z z' : ℂ} : T.π z = T.π z' ↔ ∃ g : Submodule.span ℤ (Set.range T.bas), z' = (g : ℂ) + z := by
  rw [T.fib]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨⟨m * T.ω₁ + n * T.ω₂, ?_⟩, by ring⟩
    have h1 : T.ω₁ ∈ Submodule.span ℤ (Set.range T.bas) := Submodule.subset_span ⟨0, T.bas_zero⟩
    have h2 : T.ω₂ ∈ Submodule.span ℤ (Set.range T.bas) := Submodule.subset_span ⟨1, T.bas_one⟩
    have h3 := Submodule.add_mem _ (Submodule.smul_mem _ m h1) (Submodule.smul_mem _ n h2)
    simpa [zsmul_eq_mul] using h3
  · rintro ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hg
    rw [Fin.sum_univ_two, T.bas_zero, T.bas_one, zsmul_eq_mul, zsmul_eq_mul] at hc
    refine ⟨c 0, c 1, ?_⟩
    change g + z = _
    rw [← hc]
    ring

/-- **The tiling**: the image of a set on which the projection is injective has the same measure. -/
theorem push_image {B : Set ℂ} (hB : MeasurableSet B) (hi : InjOn T.π B) (hm : MeasurableSet (T.π '' B)) :
    T.push (T.π '' B) = volume B := by
  have hF := ZSpan.isAddFundamentalDomain T.bas (volume : Measure ℂ)
  have hinv : VAddInvariantMeasure (Submodule.span ℤ (Set.range T.bas)) ℂ (volume : Measure ℂ) :=
    inferInstanceAs (VAddInvariantMeasure (Submodule.span ℤ (Set.range T.bas)).toAddSubgroup ℂ volume)
  have h1 : T.π ⁻¹' (T.π '' B) = ⋃ g : Submodule.span ℤ (Set.range T.bas), g +ᵥ B := by
    ext z
    rw [mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨g, hg⟩ := T.period_iff.1 h
      exact ⟨g, b, hb, hg.symm⟩
    · rintro ⟨g, b, hb, rfl⟩
      exact ⟨b, hb, T.period_iff.2 ⟨g, rfl⟩⟩
  have h2 : Pairwise fun g g' : Submodule.span ℤ (Set.range T.bas) =>
      Disjoint ((g +ᵥ B) ∩ ZSpan.fundamentalDomain T.bas) ((g' +ᵥ B) ∩ ZSpan.fundamentalDomain T.bas) := by
    intro g g' hne
    refine Disjoint.mono inter_subset_left inter_subset_left (disjoint_left.2 ?_)
    rintro _ ⟨b, hb, rfl⟩ ⟨b', hb', h⟩
    have h3 : (g' : ℂ) + b' = (g : ℂ) + b := h
    have h4 : T.π b = T.π b' := (T.period_iff.2 ⟨g, rfl⟩).trans
      ((congrArg T.π h3).symm.trans (T.period_iff.2 ⟨g', rfl⟩).symm)
    have h5 := hi hb hb' h4
    subst h5
    exact hne (Subtype.ext (add_right_cancel h3).symm)
  have hmg : ∀ g : Submodule.span ℤ (Set.range T.bas), MeasurableSet (g +ᵥ B) := fun g => by
    have : (g +ᵥ B : Set ℂ) = (fun z => (g : ℂ) + z) '' B := rfl
    rw [this]
    exact (MeasurableEquiv.addLeft (g : ℂ)).measurableSet_image.2 hB
  rw [push, Measure.map_apply T.cont.measurable hm, Measure.restrict_apply (T.cont.measurable hm), h1,
    iUnion_inter, measure_iUnion h2 fun g => (hmg g).inter (ZSpan.fundamentalDomain_measurableSet T.bas)]
  exact (hF.measure_eq_tsum B).symm

theorem push_univ : T.push univ = ENNReal.ofReal T.vol := by
  rw [push, Measure.map_apply T.cont.measurable MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
    ZSpan.measure_fundamentalDomain T.bas volume Complex.orthonormalBasisOneI.toBasis]
  have h1 : volume (ZSpan.fundamentalDomain Complex.orthonormalBasisOneI.toBasis) = 1 := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume)]
    exact Complex.orthonormalBasisOneI.volume_parallelepiped
  rw [h1, mul_one]
  congr 1
  have h2 : Complex.orthonormalBasisOneI.toBasis.det T.bas = T.vol := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp only [Module.Basis.toMatrix_apply, T.bas_zero, T.bas_one, Complex.toBasis_orthonormalBasisOneI,
      Complex.coe_basisOneI_repr, Matrix.cons_val_zero, Matrix.cons_val_one, vol, mul_im, conj_re, conj_im]
    ring
  rw [h2, abs_of_pos T.vol_pos]

/-- The area measure of the flat metric. -/
def area : Measure R.X := ENNReal.ofReal (2 * Real.pi / T.vol) • T.push

theorem area_univ : T.area univ = ENNReal.ofReal (2 * Real.pi) := by
  have h1 := T.vol_pos
  rw [area, Measure.smul_apply, push_univ, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
    div_mul_cancel₀ _ h1.ne']

/-- Near every point the area is given by the density. -/
theorem area_local (hχ : HolChart χ) {y₀ : ℂ} (hy₀ : y₀ ∈ χ.target) :
    ∃ V : Set ℂ, IsOpen V ∧ y₀ ∈ V ∧ ∀ B ⊆ V, MeasurableSet B →
      ((T.area.restrict χ.source).map χ) B =
        ((volume.restrict χ.target).withDensity fun y => ENNReal.ofReal (T.metric.dens χ y)) B := by
  obtain ⟨z₀, hz₀, rfl⟩ := T.exists_over hy₀
  obtain ⟨κ, h1, -, h3⟩ := T.exists_inv hχ hz₀
  obtain ⟨V, hV, hVo, hV₀⟩ := eventually_nhds_iff.1 (h3.and h1.eventually_analyticAt)
  have hVt : V ⊆ χ.target := fun y hy => (hV y hy).1.1
  have hπ : ∀ y ∈ V, T.π (κ y) = χ.symm y := fun y hy => (hV y hy).1.2
  have hsrc : ∀ y ∈ V, T.π (κ y) ∈ χ.source := fun y hy => by rw [hπ y hy]; exact χ.map_target (hVt hy)
  have hχπ : ∀ y ∈ V, χ (T.π (κ y)) = y := fun y hy => by rw [hπ y hy, χ.right_inv (hVt hy)]
  have hd : ∀ y ∈ V, HasDerivAt κ (T.lam χ y)⁻¹ y := by
    intro y hy
    have h4 := (hV y hy).2.differentiableAt.hasDerivAt
    have h5 := (T.hol χ hχ (κ y) (hsrc y hy)).1.hasDerivAt.comp y h4
    have h6 : HasDerivAt (fun y => χ (T.π (κ y))) 1 y := by
      refine (hasDerivAt_id y).congr_of_eventuallyEq ?_
      filter_upwards [hVo.mem_nhds hy] with w hw using hχπ w hw
    have h7 : T.lam χ y * deriv κ y = 1 := by
      have h8 := T.lam_eq (hsrc y hy)
      rw [hχπ y hy] at h8
      rw [h8]
      exact h5.unique h6
    rwa [eq_inv_of_mul_eq_one_right h7] at h4
  refine ⟨V, hVo, hV₀, fun B hB hBm => ?_⟩
  have hinj : InjOn κ B := fun y hy y' hy' h => by
    rw [← hχπ y (hB hy), ← hχπ y' (hB hy'), h]
  have hκm : MeasurableSet (κ '' B) := hBm.image_of_continuousOn_injOn
    (fun y hy => (hd y (hB hy)).continuousAt.continuousWithinAt) hinj
  have hset : T.π '' (κ '' B) = χ.source ∩ χ ⁻¹' B := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨hsrc y (hB hy), by rw [mem_preimage, hχπ y (hB hy)]; exact hy⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨_, ⟨χ x, hx', rfl⟩, by rw [hπ _ (hB hx'), χ.left_inv hx]⟩
  have hπi : InjOn T.π (κ '' B) := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ h
    rw [← hχπ y (hB hy), ← hχπ y' (hB hy'), h]
  have hm : MeasurableSet (T.π '' (κ '' B)) := hκm.image_of_continuousOn_injOn T.cont.continuousOn hπi
  have hc : AEMeasurable χ (T.area.restrict χ.source) :=
    χ.continuousOn.aemeasurable χ.open_source.measurableSet
  have hdet : ∀ y ∈ B, ENNReal.ofReal |((ContinuousLinearMap.toSpanSingleton ℂ (T.lam χ y)⁻¹
      ).restrictScalars ℝ).det| = ENNReal.ofReal (‖T.lam χ y‖ ^ 2)⁻¹ := by
    intro y _
    have h9 : ((ContinuousLinearMap.toSpanSingleton ℂ (T.lam χ y)⁻¹).restrictScalars ℝ).det =
        ‖(T.lam χ y)⁻¹‖ ^ 2 := by
      change LinearMap.det (((ContinuousLinearMap.toSpanSingleton ℂ (T.lam χ y)⁻¹ : ℂ →L[ℂ] ℂ) :
        ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ) = _
      rw [LinearMap.det_restrictScalars, LinearMap.det_ring, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
      simp
    rw [h9, abs_of_nonneg (by positivity), norm_inv, inv_pow]
  have hvol : volume (κ '' B) = ∫⁻ y in B, ENNReal.ofReal (‖T.lam χ y‖ ^ 2)⁻¹ := by
    rw [← setLIntegral_congr_fun hBm hdet]
    refine (lintegral_abs_det_fderiv_eq_addHaar_image volume hBm (fun y hy => ?_) hinj).symm
    exact ((hd y (hB hy)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [Measure.map_apply_of_aemeasurable hc hBm, Measure.restrict_apply' χ.open_source.measurableSet,
    inter_comm, ← hset, area, Measure.smul_apply, T.push_image hκm hπi hm, hvol,
    withDensity_apply _ hBm, Measure.restrict_restrict hBm, inter_eq_left.2 (hB.trans hVt), smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [← ENNReal.ofReal_mul (by have := T.vol_pos; positivity)]
  rfl

theorem isArea : T.metric.IsArea T.area := by
  intro χ hχ
  set m₁ := (T.area.restrict χ.source).map χ with hm₁
  set m₂ := (volume.restrict χ.target).withDensity fun y => ENNReal.ofReal (T.metric.dens χ y) with hm₂
  have ht := χ.open_target.measurableSet
  have hc : AEMeasurable χ (T.area.restrict χ.source) :=
    χ.continuousOn.aemeasurable χ.open_source.measurableSet
  choose! V hVo hV₀ hV using fun y (hy : y ∈ χ.target) => T.area_local hχ hy
  obtain ⟨t, htt, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := V) (s := χ.target)
    fun y hy => mem_nhdsWithin_of_mem_nhds ((hVo y hy).mem_nhds (hV₀ y hy))
  have h1 : m₁.restrict (⋃ y ∈ t, V y) = m₂.restrict (⋃ y ∈ t, V y) := by
    refine (Measure.restrict_biUnion_congr htc).2 fun y hy => ?_
    ext B hB
    rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
    exact hV y (htt hy) _ inter_subset_right (hB.inter (hVo y (htt hy)).measurableSet)
  have h2 : ∀ m : Measure ℂ, m (χ.target)ᶜ = 0 → m.restrict (⋃ y ∈ t, V y) = m := fun m hm =>
    Measure.restrict_eq_self_of_ae_mem (measure_mono_null (fun y hy h => hy (hcov h)) hm)
  have e1 : m₁ (χ.target)ᶜ = 0 := by
    rw [hm₁, Measure.map_apply_of_aemeasurable hc ht.compl, Measure.restrict_apply' χ.open_source.measurableSet]
    refine measure_mono_null (t := ∅) ?_ measure_empty
    rintro x ⟨hx, hx'⟩
    exact hx (χ.map_source hx')
  have e2 : m₂ (χ.target)ᶜ = 0 := by
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply ht.compl, compl_inter_self, measure_empty]
  rw [← h2 m₁ e1, h1, h2 m₂ e2]

/-! ### The constant forms -/

theorem form_mem (w : ℂ) : (fun (χ : OpenPartialHomeomorph R.X ℂ) y => w * conj (T.lam χ y)⁻¹) ∈
    closedForms R.X := by
  refine ⟨fun χ hχ y hy => ?_, fun χ χ' hχ hχ' x hx => ?_, fun χ hχ y hy => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun y => (T.lam χ y)⁻¹) y :=
      (((T.lam_analyticAt hχ hy).inv (T.lam_ne hχ hy)).contDiffAt (n := ∞)).restrict_scalars ℝ
    exact (contDiffAt_const.mul (conjCLE.contDiff.contDiffAt.comp y h1)).contDiffWithinAt
  · have h1 := deriv_trans_ne R.h hχ hχ' hx.1 hx.2
    have h2 := T.lam_ne hχ (χ.map_source hx.1)
    change w * conj (T.lam χ (χ x))⁻¹ = w * conj (T.lam χ' (χ' x))⁻¹ * _
    rw [T.lam_change hχ hχ' hx.1 hx.2, mul_inv, map_mul, mul_assoc, mul_right_comm, ← map_mul,
      inv_mul_cancel₀ h1, map_one, one_mul]
  · have h1 : DifferentiableAt ℂ (fun y => (T.lam χ y)⁻¹) y :=
      ((T.lam_analyticAt hχ hy).inv (T.lam_ne hχ hy)).differentiableAt
    set D := deriv (fun y => (T.lam χ y)⁻¹) y with hD
    have h2 := (h1.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    have h3 := ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp y h2).const_mul w
    have h4 : fderiv ℝ (fun y => w * conj (T.lam χ y)⁻¹) y = _ := h3.fderiv
    rw [dC, h4]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, smul_eq_mul,
      map_mul, map_one, conj_I, one_mul]
    have h5 : w * conj D - I * (w * (-I * conj D)) = 0 := by linear_combination (w * conj D) * I_sq
    rw [h5, mul_zero, zero_im]

/-- The form `w dz̄ + conj w dz`. -/
def form : ℂ →ₗ[ℝ] closedForms R.X where
  toFun w := ⟨_, T.form_mem w⟩
  map_add' w w' := Subtype.ext (funext fun χ => funext fun y => add_mul w w' _)
  map_smul' t w := Subtype.ext (funext fun χ => funext fun y => smul_mul_assoc t w _)

/-! ### Translations -/

theorem isOpenMap : IsOpenMap T.π := by
  refine IsOpenMap.of_nhds_le fun z s hs => ?_
  have hχ : HolChart (chartAt ℂ (T.π z)) := holChart_chartAt _
  have hz : T.π z ∈ (chartAt ℂ (T.π z)).source := mem_chart_source ℂ _
  obtain ⟨κ, h1, h2, h3⟩ := T.exists_inv hχ hz
  have h4 : ContinuousAt (chartAt ℂ (T.π z)) (T.π z) := (chartAt ℂ (T.π z)).continuousAt hz
  have h5 : ∀ᶠ y in 𝓝 (chartAt ℂ (T.π z) (T.π z)), T.π (κ y) ∈ s := by
    have h6 : ∀ᶠ ζ in 𝓝 (κ (chartAt ℂ (T.π z) (T.π z))), T.π ζ ∈ s := by rw [h2]; exact hs
    exact h1.continuousAt.eventually h6
  filter_upwards [h4.eventually (h3.and h5), (chartAt ℂ (T.π z)).open_source.mem_nhds hz] with x hx hx'
  have h7 := hx.2
  rwa [hx.1.2, (chartAt ℂ (T.π z)).left_inv hx'] at h7

theorem isQuotientMap : Topology.IsQuotientMap T.π := T.isOpenMap.isQuotientMap T.cont T.surj

/-- The translation by `c`. -/
def move (c : ℂ) (x : R.X) : R.X := T.π (T.lift x + c)

theorem move_eq (c z : ℂ) : T.move c (T.π z) = T.π (z + c) := by
  obtain ⟨p, h1, h2⟩ := T.exists_period (T.π_lift (T.π z))
  have h3 : z + c = T.lift (T.π z) + c + p := by
    conv_lhs => rw [h1]
    ring
  rw [move, h3, h2]

theorem move_cont (c : ℂ) : Continuous (T.move c) := by
  refine T.isQuotientMap.continuous_iff.2 ?_
  have h : T.move c ∘ T.π = fun z => T.π (z + c) := funext fun z => T.move_eq c z
  rw [h]
  exact T.cont.comp (by fun_prop)

/-- The translations as homeomorphisms. -/
def shift (c : ℂ) : R.X ≃ₜ R.X where
  toFun := T.move c
  invFun := T.move (-c)
  left_inv x := by
    obtain ⟨z, rfl⟩ := T.surj x
    rw [move_eq, move_eq, add_neg_cancel_right]
  right_inv x := by
    obtain ⟨z, rfl⟩ := T.surj x
    rw [move_eq, move_eq, neg_add_cancel_right]
  continuous_toFun := T.move_cont c
  continuous_invFun := T.move_cont (-c)

/-- The flat torus. -/
def flat : FlatTorus R where
  π := T.π
  ω₁ := T.ω₁
  ω₂ := T.ω₂
  orient := T.orient
  cont := T.cont
  surj := T.surj
  fib := T.fib
  hol := T.hol
  h := T.metric
  area := T.area
  isArea := T.isArea
  area_eq := by
    rw [Measure.real, area_univ, ENNReal.toReal_ofReal (by positivity)]
  dens_eq χ hχ z hz := by
    have h1 : ‖deriv (fun ζ => χ (T.π ζ)) z‖ ≠ 0 := norm_ne_zero_iff.2 (T.hol χ hχ z hz).2
    have h2 := T.vol_pos.ne'
    change 2 * Real.pi / T.vol / ‖T.lam χ (χ (T.π z))‖ ^ 2 * _ * T.vol = _
    rw [T.lam_eq hz]
    field_simp
  form := T.form
  form_eq w χ hχ z hz := by
    change w * conj (T.lam χ (χ (T.π z)))⁻¹ * _ = w
    rw [T.lam_eq hz, mul_assoc, ← map_mul, inv_mul_cancel₀ (T.hol χ hχ z hz).2, map_one, mul_one]
  shift := T.shift
  shift_eq := T.move_eq

end Cov

end TorusMetric

/-- **The flat metric exists** on every surface of genus one. -/
theorem exists_flatTorus (TU : TorusUniformization) (R : RefSurface) (hg : R.g = 1) :
    Nonempty (FlatTorus R) := by
  obtain ⟨T⟩ := TorusMetric.exists_cov TU R hg
  exact ⟨T.flat⟩

namespace TorusMetric

theorem li_of_im {ω₁ ω₂ : ℂ} (h : (conj ω₁ * ω₂).im ≠ 0) : LinearIndependent ℝ ![ω₁, ω₂] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have h1 : s * ω₁.re + t * ω₂.re = 0 := by simpa using congrArg re hst
  have h2 : s * ω₁.im + t * ω₂.im = 0 := by simpa using congrArg im hst
  have h3 : (conj ω₁ * ω₂).im = ω₁.re * ω₂.im - ω₁.im * ω₂.re := by
    simp only [mul_im, conj_re, conj_im]; ring
  rw [h3] at h
  refine ⟨(mul_eq_zero.1 (?_ : s * (ω₁.re * ω₂.im - ω₁.im * ω₂.re) = 0)).resolve_right h,
    (mul_eq_zero.1 (?_ : t * (ω₁.re * ω₂.im - ω₁.im * ω₂.re) = 0)).resolve_right h⟩
  · linear_combination ω₂.im * h1 - ω₂.re * h2
  · linear_combination ω₁.re * h2 - ω₁.im * h1

namespace Cov

variable {R : RefSurface} (T : Cov R) {χ : OpenPartialHomeomorph R.X ℂ}

/-- The local inverse of the projection, with its derivative. -/
theorem exists_inv' (hχ : HolChart χ) {z : ℂ} (hz : T.π z ∈ χ.source) :
    ∃ κ : ℂ → ℂ, AnalyticAt ℂ κ (χ (T.π z)) ∧ κ (χ (T.π z)) = z ∧
      deriv κ (χ (T.π z)) = (T.lam χ (χ (T.π z)))⁻¹ ∧ ∀ᶠ y in 𝓝 (χ (T.π z)), T.π (κ y) = χ.symm y := by
  obtain ⟨κ, h1, h2, h3⟩ := T.exists_inv hχ hz
  refine ⟨κ, h1, h2, ?_, h3.mono fun y hy => hy.2⟩
  have h4 := h1.differentiableAt.hasDerivAt
  have h5 : HasDerivAt (fun ζ => χ (T.π ζ)) (deriv (fun ζ => χ (T.π ζ)) z) (κ (χ (T.π z))) := by
    rw [h2]; exact (T.hol χ hχ z hz).1.hasDerivAt
  have h6 : HasDerivAt (fun y => χ (T.π (κ y))) 1 (χ (T.π z)) := by
    refine (hasDerivAt_id _).congr_of_eventuallyEq ?_
    filter_upwards [h3] with y hy
    rw [hy.2, χ.right_inv hy.1]
    rfl
  rw [T.lam_eq hz]
  exact eq_inv_of_mul_eq_one_right ((h5.comp _ h4).unique h6)

/-- **Periodic functions descend.** -/
theorem descend {g : R.X → ℂ} {Φ : ℂ → ℂ} (hg : ∀ z, g (T.π z) = Φ z) (hΦ : ContDiff ℝ ∞ Φ)
    (hχ : HolChart χ) {z : ℂ} (hz : T.π z ∈ χ.source) :
    ContDiffAt ℝ ∞ (fun y => g (χ.symm y)) (χ (T.π z)) ∧
      dbarC (fun y => g (χ.symm y)) (χ (T.π z)) = conj (T.lam χ (χ (T.π z)))⁻¹ * dbarC Φ z := by
  obtain ⟨κ, h1, h2, h3, h4⟩ := T.exists_inv' hχ hz
  have h5 : (fun y => g (χ.symm y)) =ᶠ[𝓝 (χ (T.π z))] fun y => Φ (κ y) := by
    filter_upwards [h4] with y hy
    rw [← hy, hg]
  refine ⟨ContDiffAt.congr_of_eventuallyEq ?_ h5, ?_⟩
  · exact ContDiffAt.comp (g := Φ) _ hΦ.contDiffAt ((h1.contDiffAt (n := ∞)).restrict_scalars ℝ)
  · rw [dbarC_congr h5, dbarC_comp_hol (F := Φ) ((hΦ.differentiable (by simp)) _) h1.differentiableAt, h3, h2]

end Cov

/-- **The Poincaré lemma on the plane**, for the form `c dz̄ + conj c dz`. -/
theorem exists_primitive {c : ℂ → ℂ} (hc : ContDiff ℝ ∞ c) (h0 : ∀ z, (dC c z).im = 0) :
    ∃ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ z, HasFDerivAt ψ (Twist.formCLM (c z)) z := by
  choose ψ h1 h2 h3 using fun n : ℕ => Twist.exists_primitive_ball (c := c) (z₀ := 0) (r := (n : ℝ) + 1)
    (by positivity) hc.contDiffOn fun z _ => h0 z
  -- the primitives on two discs agree on the smaller one
  have h4 : ∀ m n : ℕ, m ≤ n → ∀ z ∈ Metric.ball (0 : ℂ) (m + 1), ψ n z = ψ m z := by
    intro m n hmn z hz
    have hsub : Metric.ball (0 : ℂ) (m + 1) ⊆ Metric.ball 0 (n + 1) := Metric.ball_subset_ball (by gcongr)
    have h5 : ∀ w ∈ Metric.ball (0 : ℂ) (m + 1), HasFDerivWithinAt (fun w => ψ n w - ψ m w) (0 : ℂ →L[ℝ] ℝ)
        (Metric.ball (0 : ℂ) (m + 1)) w := fun w hw => by
      have := (h3 n w (hsub hw)).sub (h3 m w hw)
      rw [sub_self] at this
      exact this.hasFDerivWithinAt
    have h6 := (convex_ball (0 : ℂ) (m + 1)).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0) h5
      (fun w _ => by simp) (Metric.mem_ball_self (by positivity)) hz
    rw [zero_mul, norm_le_zero_iff, h1, h1, sub_self, sub_zero] at h6
    linarith
  let N : ℂ → ℕ := fun z => ⌈‖z‖⌉₊
  have hN : ∀ z, z ∈ Metric.ball (0 : ℂ) (N z + 1) := fun z => by
    rw [mem_ball_zero_iff]
    linarith [Nat.le_ceil ‖z‖]
  have h7 : ∀ z, (fun w => ψ (N w) w) =ᶠ[𝓝 z] ψ (N z + 1) := by
    intro z
    have h8 : Metric.ball (0 : ℂ) (N z + 1) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds (hN z)
    filter_upwards [h8] with w hw
    have h9 : N w ≤ N z + 1 := Nat.ceil_le.2 (by
      rw [mem_ball_zero_iff] at hw
      push_cast
      exact hw.le)
    exact (h4 _ _ h9 w (hN w)).symm
  have h10 : ∀ z, HasFDerivAt (fun w => ψ (N w) w) (Twist.formCLM (c z)) z := fun z =>
    (h3 (N z + 1) z (Metric.ball_subset_ball (by push_cast; linarith) (hN z))).congr_of_eventuallyEq (h7 z)
  refine ⟨fun w => ψ (N w) w, contDiff_infty_iff_fderiv.2 ⟨fun z => (h10 z).differentiableAt, ?_⟩, h10⟩
  have h11 : fderiv ℝ (fun w => ψ (N w) w) = fun z => Twist.formCLM (c z) := funext fun z => (h10 z).fderiv
  rw [h11]
  exact Twist.formCLM.contDiff.comp hc

end TorusMetric

namespace FlatTorus

open TorusMetric

variable {R : RefSurface} (T : FlatTorus R)

/-- The projection of the plane. -/
def cov : Cov R := ⟨T.π, T.ω₁, T.ω₂, li_of_im T.orient.ne', T.orient, T.cont, T.surj, T.fib, T.hol⟩

theorem form_val (w : ℂ) {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {z : ℂ} (hz : T.π z ∈ χ.source) :
    (T.form w).1 χ (χ (T.π z)) = conj (T.cov.lam χ (χ (T.π z)))⁻¹ * w := by
  have h1 : T.cov.lam χ (χ (T.π z)) = deriv (fun ζ => χ (T.π ζ)) z := T.cov.lam_eq hz
  have h2 : conj (deriv (fun ζ => χ (T.π ζ)) z) ≠ 0 := (map_ne_zero _).2 (T.hol χ hχ z hz).2
  rw [h1, map_inv₀, eq_inv_mul_iff_mul_eq₀ h2, mul_comm]
  exact T.form_eq w χ hχ z hz

/-- The wedge product of two constant forms is constant. -/
theorem wedge_form (w w' : ℂ) (x : R.X) : wedge T.h (T.form w) (T.form w') x =
    4 * (conj w * w').im * (conj T.ω₁ * T.ω₂).im / (2 * Real.pi) := by
  obtain ⟨z, rfl⟩ := T.surj x
  have hχ : HolChart (chartAt ℂ (T.π z)) := holChart_chartAt _
  have hz : T.π z ∈ (chartAt ℂ (T.π z)).source := mem_chart_source ℂ _
  have h1 := T.form_eq w _ hχ z hz
  have h2 := T.form_eq w' _ hχ z hz
  have h3 := T.dens_eq _ hχ z hz
  have h4 := T.h.pos _ hχ _ ((chartAt ℂ (T.π z)).map_source hz)
  rw [wedge]
  set d := deriv (fun ζ => chartAt ℂ (T.π z) (T.π ζ)) z with hd
  set u := (T.form w).1 (chartAt ℂ (T.π z)) (chartAt ℂ (T.π z) (T.π z)) with hu
  set u' := (T.form w').1 (chartAt ℂ (T.π z)) (chartAt ℂ (T.π z) (T.π z)) with hu'
  set D := T.h.dens (chartAt ℂ (T.π z)) (chartAt ℂ (T.π z) (T.π z)) with hD
  have h5 : (conj w * w').im = (conj u * u').im * ‖d‖ ^ 2 := by
    rw [← h1, ← h2, map_mul, conj_conj]
    have h6 : conj u * d * (u' * conj d) = (conj u * u') * ((‖d‖ ^ 2 : ℝ) : ℂ) := by
      have h7 : d * conj d = ((‖d‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj, normSq_eq_norm_sq]
      rw [← h7]; ring
    rw [h6, im_mul_ofReal]
  rw [h5, div_eq_div_iff h4.ne' (by positivity), ← h3]
  ring

/-- The pairing of two constant forms. -/
theorem pairing_form (w w' : ℂ) : pairing R.h R.area (T.form w) (T.form w') =
    4 * (conj w * w').im * (conj T.ω₁ * T.ω₂).im := by
  have h1 := Ranks.area_withDensity R.isArea T.isArea
  have h2 : ∫ x, wedge T.h (T.form w) (T.form w') x ∂T.area = pairing R.h R.area (T.form w) (T.form w') := by
    have hm : Measurable fun x => ENNReal.ofReal (Ranks.ratio R.h T.h x) :=
      (Ranks.ratio_smooth (h := R.h) (h' := T.h)).continuous.measurable.ennreal_ofReal
    rw [h1, integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top), pairing]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have h3 := T.h.pos _ (holChart_chartAt x) _ (mem_chart_target ℂ x)
    dsimp only
    rw [ENNReal.toReal_ofReal (Ranks.ratio_pos x).le, Ranks.ratio, wedge, wedge, smul_eq_mul]
    field_simp
  rw [← h2]
  simp only [wedge_form]
  rw [integral_const, T.area_eq, smul_eq_mul]
  field_simp

/-- The dual basis of the lattice. -/
theorem exists_dual : ∃ w₁ w₂ : ℂ, 2 * (conj w₁ * T.ω₁).re = 1 ∧ 2 * (conj w₁ * T.ω₂).re = 0 ∧
    2 * (conj w₂ * T.ω₁).re = 0 ∧ 2 * (conj w₂ * T.ω₂).re = 1 ∧
    pairing R.h R.area (T.form w₁) (T.form w₂) = 1 := by
  set V := (conj T.ω₁ * T.ω₂).im with hV
  have hV0 : V ≠ 0 := T.orient.ne'
  have hV' : V = T.ω₁.re * T.ω₂.im - T.ω₁.im * T.ω₂.re := by
    rw [hV]; simp only [mul_im, conj_re, conj_im]; ring
  refine ⟨((2 * V)⁻¹ : ℝ) * (-I * T.ω₂), ((2 * V)⁻¹ : ℝ) * (I * T.ω₁), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [map_mul, map_neg, conj_I, conj_ofReal, mul_re, mul_im, neg_re, neg_im, I_re, I_im, conj_re,
      conj_im, ofReal_re, ofReal_im]
    field_simp
    rw [hV']; ring
  · simp only [map_mul, map_neg, conj_I, conj_ofReal, mul_re, mul_im, neg_re, neg_im, I_re, I_im, conj_re,
      conj_im, ofReal_re, ofReal_im]
    ring
  · simp only [map_mul, conj_I, conj_ofReal, mul_re, mul_im, neg_re, neg_im, I_re, I_im, conj_re,
      conj_im, ofReal_re, ofReal_im]
    ring
  · simp only [map_mul, conj_I, conj_ofReal, mul_re, mul_im, neg_re, neg_im, I_re, I_im, conj_re,
      conj_im, ofReal_re, ofReal_im]
    field_simp
    rw [hV']; ring
  · rw [pairing_form, ← hV]
    simp only [map_mul, map_neg, conj_I, conj_ofReal, mul_re, mul_im, neg_re, neg_im, I_re, I_im, conj_re,
      conj_im, ofReal_re, ofReal_im]
    field_simp
    rw [hV']; ring

theorem lin_eq (w z : ℂ) : Twist.formCLM w z = 2 * (conj w * z).re := by
  rw [Twist.formCLM_apply]
  simp only [mul_re, conj_re, conj_im]
  ring

/-- A constant form with integral periods has the gauge `exp (2πi (conj w z + w conj z))`. -/
theorem exists_gauge {w : ℂ} {m n : ℤ} (h₁ : 2 * (conj w * T.ω₁).re = m) (h₂ : 2 * (conj w * T.ω₂).re = n) :
    ∃ G : R.X → ℂ, IsGauge (T.form w) G ∧
      ∀ z, G (T.π z) = exp (2 * Real.pi * I * (2 * (conj w * z).re : ℝ)) := by
  let Φ : ℂ → ℂ := fun z => Twist.e (Twist.formCLM w z)
  have hint : ∀ (t : ℝ) (k : ℤ), Twist.e (t + k) = Twist.e t := fun t k => by
    rw [Twist.e_add]
    have : Twist.e (k : ℝ) = 1 := by
      rw [Twist.e]
      have h : (((2 * Real.pi * (k : ℝ) : ℝ)) : ℂ) * I = k * (2 * Real.pi * I) := by push_cast; ring
      rw [h, Complex.exp_int_mul_two_pi_mul_I]
    rw [this, mul_one]
  have hG : ∀ z, Φ (T.cov.lift (T.π z)) = Φ z := by
    intro z
    obtain ⟨a, b, hab⟩ := (T.fib z (T.cov.lift (T.π z))).1 (T.cov.π_lift (T.π z)).symm
    have h3 : Twist.formCLM w (T.cov.lift (T.π z)) = Twist.formCLM w z + ((a * m + b * n : ℤ) : ℝ) := by
      have h4 : z + a * T.ω₁ + b * T.ω₂ = z + (a : ℝ) • T.ω₁ + (b : ℝ) • T.ω₂ := by simp
      rw [hab, h4, map_add, map_add, map_smul, map_smul, lin_eq w T.ω₁, lin_eq w T.ω₂, h₁, h₂]
      push_cast
      simp only [smul_eq_mul]
      ring
    change Twist.e _ = Twist.e _
    rw [h3, hint]
  have hΦ : ContDiff ℝ ∞ Φ := Twist.contDiff_e.comp (Twist.formCLM w).contDiff
  refine ⟨fun x => Φ (T.cov.lift x), ⟨fun x => Twist.norm_e _, fun χ hχ y hy => ?_, fun χ hχ y hy => ?_⟩,
    fun z => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := T.cov.exists_over hy
    exact (T.cov.descend (g := fun x => Φ (T.cov.lift x)) hG hΦ hχ hz).1.contDiffWithinAt
  · obtain ⟨z, hz, rfl⟩ := T.cov.exists_over hy
    refine (T.cov.descend (g := fun x => Φ (T.cov.lift x)) hG hΦ hχ hz).2.trans ?_
    rw [χ.left_inv hz]
    have h5 : dbarC Φ z = 2 * Real.pi * I * w * Φ z := by
      have h6 := Twist.dbarC_e ((Twist.formCLM w).differentiableAt (x := z))
      rw [Twist.dbarC_of_hasFDerivAt (Twist.formCLM w).hasFDerivAt] at h6
      exact h6
    have h7 := T.form_val w hχ hz
    have h8 : (fun x => Φ (T.cov.lift x)) (T.cov.π z) = Φ z := hG z
    rw [h5, h8]
    change _ = 2 * Real.pi * I * (T.form w).1 χ (χ (T.π z)) * Φ z
    rw [h7]
    change conj (T.cov.lam χ (χ (T.π z)))⁻¹ * _ = _
    ring
  · dsimp only
    rw [hG]
    change Twist.e _ = _
    rw [Twist.e, lin_eq]
    congr 1
    push_cast
    ring

/-- The pullback of a closed form to the plane. -/
def pull (a : closedForms R.X) (z : ℂ) : ℂ :=
  conj (T.cov.lam (chartAt ℂ (T.π z)) (chartAt ℂ (T.π z) (T.π z))) *
    a.1 (chartAt ℂ (T.π z)) (chartAt ℂ (T.π z) (T.π z))

theorem pull_eq (a : closedForms R.X) {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {z : ℂ}
    (hz : T.π z ∈ χ.source) : T.pull a z = conj (T.cov.lam χ (χ (T.π z))) * a.1 χ (χ (T.π z)) := by
  have hχ' : HolChart (chartAt ℂ (T.π z)) := holChart_chartAt _
  have hz' : T.π z ∈ (chartAt ℂ (T.π z)).source := mem_chart_source ℂ _
  rw [pull, T.cov.lam_change hχ hχ' hz hz', a.2.2.1 χ _ hχ hχ' _ ⟨hz, hz'⟩, map_mul]
  ring

/-- Locally the pullback has a primitive. -/
theorem pull_local (a : closedForms R.X) (z₀ : ℂ) : ∃ (O : Set ℂ) (u : ℂ → ℝ), IsOpen O ∧ z₀ ∈ O ∧
    ContDiffOn ℝ ∞ u O ∧ ∀ z ∈ O, T.pull a z = dbarC (fun ζ => (u ζ : ℂ)) z := by
  obtain ⟨V, ψ, hV, h0, hψ⟩ := Twist.exists_isPrim a (T.π z₀)
  have key : ∀ z, T.π z ∈ V → ContDiffAt ℝ ∞ (fun ζ => ψ (T.π ζ)) z ∧
      T.pull a z = dbarC (fun ζ => (ψ (T.π ζ) : ℂ)) z := by
    intro z hz
    set χ := chartAt ℂ (T.π z) with hχdef
    have hχ : HolChart χ := holChart_chartAt _
    have hz' : T.π z ∈ χ.source := mem_chart_source ℂ _
    obtain ⟨h1, h2⟩ := hψ χ hχ _ hz hz'
    have h3 : AnalyticAt ℂ (fun ζ => χ (T.π ζ)) z := T.cov.proj_analyticAt hχ hz'
    have h4 : (fun ζ => ψ (T.π ζ)) =ᶠ[𝓝 z] fun ζ => ψ (χ.symm (χ (T.π ζ))) := by
      filter_upwards [(χ.open_source.preimage T.cont).mem_nhds hz'] with ζ hζ
      rw [χ.left_inv hζ]
    refine ⟨ContDiffAt.congr_of_eventuallyEq (ContDiffAt.comp (g := fun y => ψ (χ.symm y)) z h1
      ((h3.contDiffAt (n := ∞)).restrict_scalars ℝ)) h4, ?_⟩
    have h5 : (fun ζ => (ψ (T.π ζ) : ℂ)) =ᶠ[𝓝 z] fun ζ => (ψ (χ.symm (χ (T.π ζ))) : ℂ) :=
      h4.mono fun ζ h => congrArg Complex.ofReal h
    have h6 : DifferentiableAt ℝ (fun y => (ψ (χ.symm y) : ℂ)) (χ (T.π z)) :=
      ofRealCLM.differentiableAt.comp _ (h1.differentiableAt (by simp))
    rw [dbarC_congr h5, dbarC_comp_hol (F := fun y => (ψ (χ.symm y) : ℂ)) h6 h3.differentiableAt, h2,
      T.pull_eq a hχ hz']
    congr 2
    exact T.cov.lam_eq hz'
  exact ⟨T.π ⁻¹' V, fun ζ => ψ (T.π ζ), hV.preimage T.cont, h0,
    fun z hz => (key z hz).1.contDiffWithinAt, fun z hz => (key z hz).2⟩

/-- Every closed form is constant modulo an exact form. -/
theorem exists_const (a : closedForms R.X) : ∃ (w : ℂ) (f : R.X → ℝ), IsDiff (a - T.form w) f := by
  have hc : ContDiff ℝ ∞ (T.pull a) := by
    refine contDiff_iff_contDiffAt.2 fun z₀ => ?_
    obtain ⟨O, u, hO, h0, hu, he⟩ := T.pull_local a z₀
    have h1 := (contDiffOn_dbarC hO (ofRealCLM.contDiff.comp_contDiffOn hu)).contDiffAt (hO.mem_nhds h0)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds h0] with z hz using he z hz
  have hcl : ∀ z, (dC (T.pull a) z).im = 0 := by
    intro z₀
    obtain ⟨O, u, hO, h0, hu, he⟩ := T.pull_local a z₀
    have h1 : ContDiffAt ℝ 2 u z₀ := (hu.contDiffAt (hO.mem_nhds h0)).of_le (by simp)
    have h2 : T.pull a =ᶠ[𝓝 z₀] dbarC fun ζ => (u ζ : ℂ) := by
      filter_upwards [hO.mem_nhds h0] with z hz using he z hz
    have h3 : dC (T.pull a) z₀ = dC (dbarC fun ζ => (u ζ : ℂ)) z₀ := by
      rw [dC, dC, h2.fderiv_eq]
    have h4 := laplacian_eq_dC_dbarC (F := fun ζ => (u ζ : ℂ)) (ofRealCLM.contDiff.contDiffAt.comp z₀ h1)
    have h5 := h1.laplacian_CLM_comp_left (l := ofRealCLM)
    obtain ⟨t, h6⟩ : ∃ t : ℝ, (4 : ℂ) * dC (dbarC fun ζ => (u ζ : ℂ)) z₀ = (t : ℂ) := ⟨_, h4.symm.trans h5⟩
    have h7 := congrArg im h6
    rw [h3]
    simp only [mul_im, ofReal_im] at h7
    norm_num at h7
    exact h7
  obtain ⟨Ψ, hΨ, hd⟩ := exists_primitive hc hcl
  -- the primitive changes by constants under the periods
  have hper : ∀ c, (∀ ζ, T.π (ζ + c) = T.π ζ) → ∃ k : ℝ, ∀ z, Ψ (z + c) = Ψ z + k := by
    intro c hcp
    have h1 : ∀ z, T.pull a (z + c) = T.pull a z := fun z => by rw [pull, hcp, pull]
    have h2 : ∀ z, HasFDerivAt (fun z => Ψ (z + c) - Ψ z) (0 : ℂ →L[ℝ] ℝ) z := fun z => by
      have h3 : HasFDerivAt (fun z => Ψ (z + c)) (Twist.formCLM (T.pull a (z + c))) z :=
        (HasFDerivAt.comp (f := fun z => z + c) z (hd (z + c)) ((hasFDerivAt_id z).add_const c)).congr_fderiv
          (ContinuousLinearMap.comp_id _)
      rw [h1] at h3
      have h4 := h3.sub (hd z)
      rwa [sub_self] at h4
    refine ⟨Ψ (0 + c) - Ψ 0, fun z => ?_⟩
    have h5 := is_const_of_fderiv_eq_zero (fun z => (h2 z).differentiableAt) (fun z => (h2 z).fderiv) z 0
    linarith
  obtain ⟨k₁, hk₁⟩ := hper T.ω₁ fun ζ => ((T.fib ζ _).2 ⟨1, 0, by push_cast; ring⟩).symm
  obtain ⟨k₂, hk₂⟩ := hper T.ω₂ fun ζ => ((T.fib ζ _).2 ⟨0, 1, by push_cast; ring⟩).symm
  obtain ⟨w₁, w₂, e1, e2, e3, e4, -⟩ := T.exists_dual
  set w : ℂ := k₁ • w₁ + k₂ • w₂ with hw
  have hw1 : Twist.formCLM w T.ω₁ = k₁ := by
    rw [hw, map_add, map_smul, map_smul, _root_.add_apply, smul_apply, smul_apply, lin_eq, lin_eq, e1, e3]
    simp
  have hw2 : Twist.formCLM w T.ω₂ = k₂ := by
    rw [hw, map_add, map_smul, map_smul, _root_.add_apply, smul_apply, smul_apply, lin_eq, lin_eq, e2, e4]
    simp
  let f₀ : ℂ → ℝ := fun z => Ψ z - Twist.formCLM w z
  have hf₀ : ContDiff ℝ ∞ f₀ := hΨ.sub (Twist.formCLM w).contDiff
  have q1 : Function.Periodic f₀ T.ω₁ := fun z => by
    change Ψ (z + T.ω₁) - Twist.formCLM w (z + T.ω₁) = _
    rw [hk₁, map_add, hw1]
    change _ = Ψ z - Twist.formCLM w z
    ring
  have q2 : Function.Periodic f₀ T.ω₂ := fun z => by
    change Ψ (z + T.ω₂) - Twist.formCLM w (z + T.ω₂) = _
    rw [hk₂, map_add, hw2]
    change _ = Ψ z - Twist.formCLM w z
    ring
  have hf : ∀ z, f₀ (T.cov.lift (T.π z)) = f₀ z := by
    intro z
    obtain ⟨m, n, hab⟩ := (T.fib z (T.cov.lift (T.π z))).1 (T.cov.π_lift (T.π z)).symm
    rw [hab, q2.int_mul n, q1.int_mul m]
  have hgC : ∀ z, (fun x => ((f₀ (T.cov.lift x) : ℝ) : ℂ)) (T.cov.π z) = ((f₀ z : ℝ) : ℂ) := fun z =>
    congrArg Complex.ofReal (hf z)
  have hΦC : ContDiff ℝ ∞ fun z => ((f₀ z : ℝ) : ℂ) := ofRealCLM.contDiff.comp hf₀
  refine ⟨w, fun x => f₀ (T.cov.lift x), fun χ hχ y hy => ?_, fun χ hχ y hy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := T.cov.exists_over hy
    have h1 := (T.cov.descend (g := fun x => ((f₀ (T.cov.lift x) : ℝ) : ℂ)) hgC hΦC hχ hz).1
    exact (reCLM.contDiff.contDiffAt.comp _ h1).contDiffWithinAt
  · obtain ⟨z, hz, rfl⟩ := T.cov.exists_over hy
    refine Eq.trans ?_ (T.cov.descend (g := fun x => ((f₀ (T.cov.lift x) : ℝ) : ℂ)) hgC hΦC hχ hz).2.symm
    have h2 : dbarC (fun z => ((f₀ z : ℝ) : ℂ)) z = T.pull a z - w := by
      refine Twist.dbarC_of_hasFDerivAt ?_
      rw [map_sub]
      exact (hd z).sub (Twist.formCLM w).hasFDerivAt
    have h3 : (a - T.form w).1 χ (χ (T.π z)) = a.1 χ (χ (T.π z)) - (T.form w).1 χ (χ (T.π z)) := rfl
    have h4 : conj (T.cov.lam χ (χ (T.π z))) ≠ 0 :=
      (map_ne_zero _).2 (T.cov.lam_ne hχ (χ.map_source hz))
    change (a - T.form w).1 χ (χ (T.π z)) = conj (T.cov.lam χ (χ (T.π z)))⁻¹ * _
    rw [h2, h3, T.form_val w hχ hz, T.pull_eq a hχ hz, mul_sub, map_inv₀, inv_mul_cancel_left₀ h4]

end FlatTorus

end LaughlinBerry
