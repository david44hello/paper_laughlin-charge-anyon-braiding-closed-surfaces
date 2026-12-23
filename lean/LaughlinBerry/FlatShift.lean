-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.FlatTorus
public import LaughlinBerry.Solve
public import LaughlinBerry.Lift

@[expose] public section

/-!
# Magnetic translations on the flat torus

On the flat torus the curvature of the line is constant. A translation by `1 / L²` times a lattice vector,
combined with the right factor, is a unitary on the one-particle space that commutes with the connection. The
two operators for a basis of the lattice map ground spaces to ground spaces, with the pins translated by a
distance of the order `1 / L`, and they commute up to the phase `exp (2πi N / Q)` on `N` electrons.

Outline. Let `β = 2π L² / vol` be the curvature in the flat coordinate `z`.
* `FlatShift.area_shift`: the translations are holomorphic and preserve the area measure.
* `FlatShift.exists_fr`: the pullback of the line to the plane has a holomorphic frame `ε` with the squared
  length `exp (-β |z|² / 2)`. A section has a coefficient `F = down s` in this frame. The functions `F` that occur
  are the smooth functions with the quasi-periods of the line (`Per`), and the lowest level at the flux `w` is
  given by `∂̄ F = 2πi w F` (`twisted_iff`).
* `FlatShift.tr`: `F(z) ↦ exp (β (conj c z - |c|² / 2) / 2) F(z - c)`. The factor is holomorphic, so the equation of
  the lowest level is preserved at every flux. The quasi-periods are preserved if
  `β Im (conj c ω)` is in `2πℤ` for all lattice vectors `ω` (`Quant`). This holds for `c = ω₁ / L²` and
  `c = ω₂ / L²` (`quant_cc`), and these two translations commute up to `exp (2πi / L²)` (`tr_comm`).
* `FlatShift.exists_mag`: the translation is a unitary of the one-particle space. Its second quantization maps
  ground states to ground states (`mag_ground_iff`), because the jets at a point go to the jets at the
  translated point (`jet_back`).
* `FlatShift.D_shift_le`: the functions that define the distance have bounded gradient in the flat
  coordinate, so a translation by `c` moves every point by at most a constant times `L |c|`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace Laplacian
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

namespace FlatShift

/-! ### The projection of the plane to the surface -/

section geometry

variable {R : RefSurface} (T : FlatTorus R)

/-- The area of the period parallelogram. -/
def vol : ℝ := (conj T.ω₁ * T.ω₂).im

lemma vol_pos : 0 < vol T := T.orient

variable {T} in
lemma isOpen_dom {χ : OpenPartialHomeomorph R.X ℂ} : IsOpen {ζ | T.π ζ ∈ χ.source} :=
  χ.open_source.preimage T.cont

variable {χ : OpenPartialHomeomorph R.X ℂ}

/-- The projection is holomorphic in every chart. -/
lemma proj_analyticAt (hχ : HolChart χ) {z : ℂ} (hz : T.π z ∈ χ.source) :
    AnalyticAt ℂ (fun ζ => χ (T.π ζ)) z := by
  have h1 : DifferentiableOn ℂ (fun ζ => χ (T.π ζ)) {ζ | T.π ζ ∈ χ.source} :=
    fun ζ hζ => (T.hol χ hχ ζ hζ).1.differentiableWithinAt
  exact h1.analyticAt (isOpen_dom.mem_nhds hz)

/-- The projection has local holomorphic inverses. -/
lemma exists_inv (hχ : HolChart χ) {z : ℂ} (hz : T.π z ∈ χ.source) :
    ∃ κ : ℂ → ℂ, AnalyticAt ℂ κ (χ (T.π z)) ∧ κ (χ (T.π z)) = z ∧
      ∀ᶠ y in 𝓝 (χ (T.π z)), y ∈ χ.target ∧ T.π (κ y) = χ.symm y := by
  have h1 := proj_analyticAt T hχ hz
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

lemma shift_symm (c z : ℂ) : (T.shift c).symm (T.π z) = T.π (z - c) := by
  rw [Homeomorph.symm_apply_eq, T.shift_eq, sub_add_cancel]

lemma shift_neg (c : ℂ) : T.shift (-c) = (T.shift c).symm := by
  ext x
  obtain ⟨z, rfl⟩ := T.surj x
  rw [T.shift_eq, shift_symm, sub_eq_add_neg]

/-- The translations are holomorphic. -/
lemma shift_analyticAt {χ' : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) (hχ' : HolChart χ')
    (c : ℂ) {y : ℂ} (hy : y ∈ χ.target) (hy' : T.shift c (χ.symm y) ∈ χ'.source) :
    AnalyticAt ℂ (fun y => χ' (T.shift c (χ.symm y))) y := by
  obtain ⟨z, hz⟩ := T.surj (χ.symm y)
  have hzs : T.π z ∈ χ.source := by rw [hz]; exact χ.map_target hy
  have hyz : χ (T.π z) = y := by rw [hz, χ.right_inv hy]
  obtain ⟨κ, h1, h2, h3⟩ := exists_inv T hχ hzs
  rw [hyz] at h1 h2 h3
  have h4 : T.π (κ y + c) ∈ χ'.source := by rwa [h2, ← T.shift_eq, hz]
  have h5 : AnalyticAt ℂ (fun y => χ' (T.π (κ y + c))) y :=
    AnalyticAt.comp (g := fun ζ => χ' (T.π ζ)) (f := fun y => κ y + c) (proj_analyticAt T hχ' h4)
      (h1.add analyticAt_const)
  refine h5.congr ?_
  filter_upwards [h3] with ζ hζ
  rw [← hζ.2, T.shift_eq]

/-- A chart composed with a translation. -/
def shiftChart (c : ℂ) (χ : OpenPartialHomeomorph R.X ℂ) : OpenPartialHomeomorph R.X ℂ :=
  (T.shift c).toOpenPartialHomeomorph.trans χ

lemma mem_shiftChart (c : ℂ) (x : R.X) :
    x ∈ (shiftChart T c χ).source ↔ T.shift c x ∈ χ.source := by
  simp [shiftChart]

lemma shiftChart_target (c : ℂ) : (shiftChart T c χ).target = χ.target := by
  simp [shiftChart]

lemma shiftChart_apply (c : ℂ) (x : R.X) : shiftChart T c χ x = χ (T.shift c x) := rfl

lemma shiftChart_symm (c y : ℂ) : (shiftChart T c χ).symm y = T.shift (-c) (χ.symm y) := by
  rw [shift_neg]; rfl

lemma shiftChart_hol (hχ : HolChart χ) (c : ℂ) : HolChart (shiftChart T c χ) := by
  have key {e e' : OpenPartialHomeomorph R.X ℂ} (he : HolChart e) (he' : HolChart e') (d : ℂ)
      {S : Set ℂ} (hS : ∀ y ∈ S, y ∈ e.target ∧ T.shift d (e.symm y) ∈ e'.source) :
      ContDiffOn ℂ ω (fun y => e' (T.shift d (e.symm y))) S := fun y hy =>
    (shift_analyticAt T he he' d (hS y hy).1 (hS y hy).2).contDiffAt.contDiffWithinAt
  rw [HolChart, IsManifold.maximalAtlas, mem_maximalAtlas_iff]
  intro e he
  have he' : HolChart e := (contDiffGroupoid ω 𝓘(ℂ)).subset_maximalAtlas he
  constructor <;> rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] <;>
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, preimage_id, range_id, inter_univ]
  · constructor
    · refine (key hχ he' (-c) (S := ((shiftChart T c χ).symm.trans e).source) fun y hy => ?_).congr
        fun y hy => ?_
      · rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, OpenPartialHomeomorph.symm_source,
          shiftChart_target, mem_preimage, shiftChart_symm] at hy
        exact hy
      · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, shiftChart_symm]
    · refine (key he' hχ c (S := ((shiftChart T c χ).symm.trans e).target) fun y hy => ?_).congr
        fun y hy => ?_
      · rw [OpenPartialHomeomorph.trans_target, mem_inter_iff, OpenPartialHomeomorph.symm_target,
          mem_preimage, mem_shiftChart] at hy
        exact hy
      · rfl
  · constructor
    · refine (key he' hχ c (S := (e.symm.trans (shiftChart T c χ)).source) fun y hy => ?_).congr
        fun y hy => ?_
      · rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, OpenPartialHomeomorph.symm_source,
          mem_preimage, mem_shiftChart] at hy
        exact hy
      · rfl
    · refine (key hχ he' (-c) (S := (e.symm.trans (shiftChart T c χ)).target) fun y hy => ?_).congr
        fun y hy => ?_
      · rw [OpenPartialHomeomorph.trans_target, mem_inter_iff, OpenPartialHomeomorph.symm_target,
          shiftChart_target, mem_preimage, shiftChart_symm] at hy
        exact hy
      · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
          Function.comp_apply, shiftChart_symm, OpenPartialHomeomorph.symm_symm]

/-! ### The translations preserve the area -/

lemma dens_eq (hχ : HolChart χ) {z : ℂ} (hz : T.π z ∈ χ.source) :
    T.h.dens χ (χ (T.π z)) * ‖deriv (fun ζ => χ (T.π ζ)) z‖ ^ 2 = 2 * Real.pi / vol T := by
  rw [eq_div_iff (vol_pos T).ne']
  exact T.dens_eq χ hχ z hz

lemma dens_shift (hχ : HolChart χ) (c : ℂ) {y : ℂ} (hy : y ∈ χ.target) :
    T.h.dens (shiftChart T c χ) y = T.h.dens χ y := by
  obtain ⟨z, hz⟩ := T.surj (χ.symm y)
  have hzs : T.π z ∈ χ.source := by rw [hz]; exact χ.map_target hy
  have hyz : χ (T.π z) = y := by rw [hz, χ.right_inv hy]
  have hs : T.π (z - c) ∈ (shiftChart T c χ).source := by
    rw [mem_shiftChart, T.shift_eq, sub_add_cancel]; exact hzs
  have h1 := dens_eq T hχ hzs
  have h2 := dens_eq T (shiftChart_hol T hχ c) hs
  have h3 : deriv (fun ζ => shiftChart T c χ (T.π ζ)) (z - c) = deriv (fun ζ => χ (T.π ζ)) z := by
    have h4 : (fun ζ => shiftChart T c χ (T.π ζ)) = fun ζ => χ (T.π (ζ + c)) := by
      funext ζ
      rw [shiftChart_apply, T.shift_eq]
    rw [h4, deriv_comp_add_const (fun ζ => χ (T.π ζ)), sub_add_cancel]
  rw [h3, shiftChart_apply, T.shift_eq, sub_add_cancel, ← h1, hyz] at h2
  exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 (T.hol χ hχ z hzs).2)) h2

/-- The area measure of a metric is unique. -/
lemma area_unique {h : SurfMetric R.X} {μ μ' : Measure R.X} (hμ : h.IsArea μ) (hμ' : h.IsArea μ') :
    μ = μ' := by
  have h1 (χ : OpenPartialHomeomorph R.X ℂ) (ν : Measure R.X) :
      ((ν.restrict χ.source).map χ).map χ.symm = ν.restrict χ.source := by
    have hc : AEMeasurable χ (ν.restrict χ.source) :=
      χ.continuousOn.aemeasurable χ.open_source.measurableSet
    have hm : MeasurableSet χ.target := χ.open_target.measurableSet
    have h2 : ∀ᵐ y ∂((ν.restrict χ.source).map χ), y ∈ χ.target := by
      refine (ae_map_iff hc (p := fun y => y ∈ χ.target) hm).2 ?_
      filter_upwards [ae_restrict_mem χ.open_source.measurableSet] with x hx using χ.map_source hx
    have h3 : AEMeasurable χ.symm ((ν.restrict χ.source).map χ) := by
      rw [← Measure.restrict_eq_self_of_ae_mem h2]
      exact χ.continuousOn_symm.aemeasurable hm
    rw [AEMeasurable.map_map_of_aemeasurable h3 hc]
    have h4 : (χ.symm ∘ χ) =ᵐ[ν.restrict χ.source] id := by
      filter_upwards [ae_restrict_mem χ.open_source.measurableSet] with x hx using χ.left_inv hx
    rw [Measure.map_congr h4, Measure.map_id]
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x : R.X => (chartAt ℂ x).source)
    fun x _ => chart_source_mem_nhds ℂ x
  refine (Measure.ext_iff_of_iUnion_eq_univ (ι := t) (s := fun x => (chartAt ℂ (x : R.X)).source)
    ?_).2 fun x => ?_
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩
  · have hc : HolChart (chartAt ℂ (x : R.X)) := holChart_chartAt _
    rw [← h1, hμ _ hc, ← hμ' _ hc, h1]

/-- The translations preserve the area of the flat metric. -/
lemma area_shift {μ : Measure R.X} (hμ : T.h.IsArea μ) (c : ℂ) : μ.map (T.shift c) = μ := by
  refine area_unique (h := T.h) (fun χ hχ => ?_) hμ
  have hτ : Measurable (T.shift c) := (T.shift c).continuous.measurable
  have hs : MeasurableSet χ.source := χ.open_source.measurableSet
  have h1 : (shiftChart T c χ).source = T.shift c ⁻¹' χ.source := by
    ext x; exact mem_shiftChart T c x
  have h2 := hμ _ (shiftChart_hol T hχ c)
  rw [h1, shiftChart_target] at h2
  have hc : AEMeasurable χ ((μ.restrict (T.shift c ⁻¹' χ.source)).map (T.shift c)) := by
    rw [← Measure.restrict_map hτ hs]
    exact χ.continuousOn.aemeasurable hs
  rw [Measure.restrict_map hτ hs, AEMeasurable.map_map_of_aemeasurable hc hτ.aemeasurable]
  refine Eq.trans h2 (withDensity_congr_ae ?_)
  filter_upwards [ae_restrict_mem χ.open_target.measurableSet] with y hy
  rw [dens_shift T hχ c hy]

end geometry

/-! ### A normalized frame over the whole plane -/

section frame

variable {R : RefSurface} (T : FlatTorus R) {A : ℝ} (M : MagLine R A)

/-- The curvature of the line in the flat coordinate. -/
def β : ℝ := 2 * Real.pi * M.L ^ 2 / vol T

/-- `ε` is a holomorphic frame over the part `V` of the plane for the pullback of the line, with the squared
length `exp (-β |z|² / 2)`. -/
abbrev IsFr (V : Set ℂ) (ε : M.E.ι → ℂ → ℂ) : Prop :=
  HolLine.Glue.IsFrame (fun i => {z | T.π z ∈ (M.E.chart i).source}) (fun i j z => M.E.g i j (T.π z))
    (fun i z => M.w.w i (T.π z)) (fun z => β T M / 2 * ‖z‖ ^ 2) V ε

variable {T M}

lemma curv_eq (hM : M.h = T.h) (i : M.E.ι) {z : ℂ} (hz : T.π z ∈ (M.E.chart i).source) :
    M.w.curv i (M.E.chart i (T.π z)) * ‖deriv (fun ζ => M.E.chart i (T.π ζ)) z‖ ^ 2 = β T M := by
  have h1 := M.curv i _ ((M.E.chart i).map_source hz)
  simp only [SurfMetric.scale, one_mul, hM] at h1
  rw [le_antisymm h1.2 h1.1, mul_assoc, dens_eq T (M.E.chart_hol i) hz, β]
  ring

lemma laplacian_quad (b : ℝ) (z : ℂ) : Δ (fun ζ : ℂ => (b / 2 * ‖ζ‖ ^ 2 : ℝ)) z = 2 * b := by
  have h1 := laplacian_normSq_sub 0 z
  simp only [sub_zero] at h1
  have h2 : ContDiffAt ℝ 2 (fun ζ : ℂ => ‖ζ‖ ^ 2) z := (contDiff_id.norm_sq ℂ).contDiffAt
  have h3 := InnerProductSpace.laplacian_smul (b / 2) h2
  simp only [Pi.smul_def, smul_eq_mul] at h3
  rw [h3, h1]
  ring

/-- The transition functions are holomorphic in the flat coordinate. -/
lemma g_analyticAt {i j : M.E.ι} {z : ℂ} (hi : T.π z ∈ (M.E.chart i).source)
    (hj : T.π z ∈ (M.E.chart j).source) : AnalyticAt ℂ (fun ζ => M.E.g i j (T.π ζ)) z := by
  have h1 := PointLine.g_analyticAt M.E (M.E.chart_hol i) hi hi hj
  refine (AnalyticAt.comp (g := fun y => M.E.g i j ((M.E.chart i).symm y))
    (f := fun ζ => M.E.chart i (T.π ζ)) h1 (proj_analyticAt T (M.E.chart_hol i) hi)).congr ?_
  filter_upwards [(isOpen_dom (T := T) (χ := M.E.chart i)).mem_nhds hi] with ζ hζ
  simp only [Function.comp_apply, (M.E.chart i).left_inv hζ]

/-- Near every point there is a normalized frame. -/
lemma exists_fr_near (hM : M.h = T.h) (z : ℂ) : ∃ r > 0, ∃ ε, IsFr T M (Metric.ball z r) ε := by
  obtain ⟨i₀, hi₀⟩ := M.E.cover (T.π z)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_dom (T := T) (χ := M.E.chart i₀)) z hi₀
  set φ : ℂ → ℝ := fun z => β T M / 2 * ‖z‖ ^ 2 with hφ
  have hharm : InnerProductSpace.HarmonicOnNhd
      ((fun ζ => -Real.log (M.w.w i₀ (T.π ζ))) - φ) (Metric.ball z r) := by
    have h1 (ζ : ℂ) (hζ : ζ ∈ Metric.ball z r) :
        ContDiffAt ℝ 2 (fun ζ => -Real.log (M.w.w i₀ (T.π ζ))) ζ ∧ ContDiffAt ℝ 2 φ ζ ∧
          Δ (fun ζ => -Real.log (M.w.w i₀ (T.π ζ))) ζ = Δ φ ζ := by
      have h2 : T.π ζ ∈ (M.E.chart i₀).source := hsub hζ
      have h3 := (M.E.chart i₀).map_source h2
      have h4 : ContDiffAt ℝ ∞ (fun ξ => -Real.log (M.w.w i₀ ((M.E.chart i₀).symm ξ)))
          (M.E.chart i₀ (T.π ζ)) :=
        (((M.w.smooth i₀).contDiffAt ((M.E.chart i₀).open_target.mem_nhds h3)).log
          (M.w.pos i₀ _ ((M.E.chart i₀).map_target h3)).ne').neg
      have h5 := proj_analyticAt T (M.E.chart_hol i₀) h2
      have hev : (fun ζ => -Real.log (M.w.w i₀ (T.π ζ))) =ᶠ[𝓝 ζ] fun ζ =>
          (fun ξ => -Real.log (M.w.w i₀ ((M.E.chart i₀).symm ξ))) (M.E.chart i₀ (T.π ζ)) := by
        filter_upwards [(isOpen_dom (T := T) (χ := M.E.chart i₀)).mem_nhds h2] with ξ hξ
        simp only [(M.E.chart i₀).left_inv hξ]
      refine ⟨?_, contDiffAt_const.mul (contDiff_id.norm_sq ℂ).contDiffAt, ?_⟩
      · refine ContDiffAt.congr_of_eventuallyEq ?_ hev
        exact ContDiffAt.comp (g := fun ξ => -Real.log (M.w.w i₀ ((M.E.chart i₀).symm ξ)))
          (f := fun ζ => M.E.chart i₀ (T.π ζ)) ζ (h4.of_le (by simp))
          ((h5.contDiffAt (n := 2)).restrict_scalars ℝ)
      · rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
          laplacian_comp_hol (f := fun ξ => -Real.log (M.w.w i₀ ((M.E.chart i₀).symm ξ)))
            (φ := fun ζ => M.E.chart i₀ (T.π ζ)) (h4.of_le (by simp)) h5, laplacian_quad,
          ← curv_eq hM i₀ h2, HolLine.HermWeight.curv]
        ring
    intro ζ hζ
    refine ⟨(h1 ζ hζ).1.sub (h1 ζ hζ).2.1, ?_⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds hζ] with ξ hξ
    obtain ⟨h2, h3, h4⟩ := h1 ξ hξ
    rw [ContDiffAt.laplacian_sub h2 h3, h4, sub_self]; rfl
  obtain ⟨F, hF, hFre⟩ := hharm.exists_analyticOnNhd_ball_re_eq
  refine ⟨r, hr, fun j ζ => M.E.g j i₀ (T.π ζ) * exp (F ζ / 2), ⟨?_, ?_, ?_⟩⟩
  · intro i j ζ hζ hi hj
    rw [← M.E.cocycle i j i₀ (T.π ζ) ⟨⟨hi, hj⟩, hsub hζ⟩]; ring
  · intro i ζ hζ hi
    exact (g_analyticAt hi (hsub hζ)).mul ((hF ζ hζ).div_const).cexp
  · intro i ζ hζ hi
    have h4 : T.π ζ ∈ (M.E.chart i₀).source := hsub hζ
    have h5 := M.w.change i i₀ (T.π ζ) ⟨hi, h4⟩
    have h6 : (F ζ).re = -Real.log (M.w.w i₀ (T.π ζ)) - φ ζ := hFre hζ
    have h7 := M.w.pos i₀ _ h4
    have h8 : ‖exp (F ζ / 2)‖ ^ 2 = Real.exp (F ζ).re := by
      rw [norm_exp, ← Real.exp_nat_mul]
      congr 1
      have : (F ζ / 2).re = (F ζ).re / 2 := by
        rw [show (F ζ / 2) = F ζ / ((2 : ℝ) : ℂ) by norm_num, div_ofReal_re]
      rw [this]; push_cast; ring
    rw [norm_mul, mul_pow, ← mul_assoc, ← h5, h8, h6, sub_eq_add_neg, Real.exp_add, Real.exp_neg,
      Real.exp_log h7, ← mul_assoc, mul_inv_cancel₀ h7.ne', one_mul]

/-- Two normalized frames differ by a constant. -/
lemma fr_unique {V : Set ℂ} (hV : IsOpen V) (hc : IsPreconnected V) {ε ε' : M.E.ι → ℂ → ℂ}
    (h : IsFr T M V ε) (h' : IsFr T M V ε') : ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ i, ∀ z ∈ V,
      T.π z ∈ (M.E.chart i).source → ε i z = a * ε' i z :=
  h.unique (fun _ => isOpen_dom) (fun z _ => M.E.cover (T.π z)) hV hc h'

/-- **A normalized frame over the whole plane.** -/
lemma exists_fr (hM : M.h = T.h) : ∃ ε, IsFr T M univ ε := by
  obtain ⟨i₀, hi₀⟩ := M.E.cover (T.π 0)
  have h0 (n : ℕ) : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (n + 1) := Metric.mem_ball_self (by positivity)
  have h1 (n : ℕ) : ∃ ε, IsFr T M (Metric.ball 0 (n + 1)) ε :=
    HolLine.Glue.IsFrame.exists_ball (fun _ => isOpen_dom) (fun z _ => M.E.cover (T.π z))
      fun z _ => exists_fr_near hM z
  choose ε₀ hε₀ using h1
  have h2 (n : ℕ) : ∃ ε, IsFr T M (Metric.ball 0 (n + 1)) ε ∧ ε i₀ 0 = ε₀ 0 i₀ 0 := by
    have hsub : Metric.ball (0 : ℂ) ((0 : ℕ) + 1) ⊆ Metric.ball 0 (n + 1) :=
      Metric.ball_subset_ball (by simp)
    obtain ⟨a, ha, h⟩ := fr_unique Metric.isOpen_ball (convex_ball _ _).isPreconnected (hε₀ 0)
      ((hε₀ n).mono hsub)
    exact ⟨_, (hε₀ n).smul ha, (h i₀ 0 (h0 0) hi₀).symm⟩
  choose ε hε hε0 using h2
  have h3 {n m : ℕ} (hnm : n ≤ m) (i : M.E.ι) (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) (n + 1))
      (hi : T.π z ∈ (M.E.chart i).source) : ε n i z = ε m i z := by
    have hsub : Metric.ball (0 : ℂ) (n + 1) ⊆ Metric.ball 0 (m + 1) :=
      Metric.ball_subset_ball (by have : (n : ℝ) ≤ m := by exact_mod_cast hnm
                                  linarith)
    obtain ⟨a, -, h⟩ := fr_unique Metric.isOpen_ball (convex_ball _ _).isPreconnected (hε n)
      ((hε m).mono hsub)
    have h4 := h i₀ 0 (h0 n) hi₀
    rw [hε0, hε0] at h4
    have h5 : ε₀ 0 i₀ 0 ≠ 0 := (hε₀ 0).ne_zero (h0 0) hi₀
    have h6 : a = 1 := (mul_right_cancel₀ h5 ((one_mul _).trans h4)).symm
    rw [h i z hz hi, h6, one_mul]
  have hmem (z : ℂ) : z ∈ Metric.ball (0 : ℂ) (⌈‖z‖⌉₊ + 1) := by
    rw [mem_ball_zero_iff]
    linarith [Nat.le_ceil ‖z‖]
  refine ⟨fun i z => ε ⌈‖z‖⌉₊ i z, HolLine.Glue.IsFrame.of_local (fun _ => isOpen_dom) fun z _ =>
    ⟨_, ε ⌈‖z‖⌉₊, hε _, Metric.isOpen_ball.mem_nhds (hmem z), fun i ζ hζ hi => ?_⟩⟩
  rcases le_total ⌈‖ζ‖⌉₊ ⌈‖z‖⌉₊ with hle | hle
  · exact h3 hle i ζ (hmem ζ) hi
  · exact (h3 hle i ζ hζ hi).symm

end frame

/-! ### Quasi-periodic functions and their magnetic translations -/

section functions

variable {R : RefSurface} (T : FlatTorus R) {A : ℝ} (M : MagLine R A) (ε : M.E.ι → ℂ → ℂ)

/-- The factor of the magnetic translation by `c`. -/
def ec (c z : ℂ) : ℂ := exp (β T M / 2 * (conj c * z - conj c * c / 2))

/-- The magnetic translation by `c`. -/
def tr (c : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ := ec T M c z * F (z - c)

/-- The function `F` is the coefficient of a section of the line in the frame `ε`. -/
def Per (F : ℂ → ℂ) : Prop := ∀ i z z', T.π z = T.π z' → T.π z ∈ (M.E.chart i).source →
  ε i z * F z = ε i z' * F z'

/-- The translation by `c` is compatible with the periods of the line. -/
def Quant (c : ℂ) : Prop := ∀ p, (∀ z, T.π (z + p) = T.π z) →
  exp (β T M / 2 * (conj c * p - conj p * c)) = 1

variable {T M ε}

lemma ec_ne (c z : ℂ) : ec T M c z ≠ 0 := Complex.exp_ne_zero _

lemma ec_analyticAt (c z : ℂ) : AnalyticAt ℂ (ec T M c) z := by
  unfold ec
  exact (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).sub analyticAt_const)).cexp

lemma per_of_eq {z z' : ℂ} (h : T.π z = T.π z') (ζ : ℂ) : T.π (ζ + (z' - z)) = T.π ζ := by
  obtain ⟨m, n, h1⟩ := (T.fib z z').1 h
  exact ((T.fib ζ (ζ + (z' - z))).2 ⟨m, n, by rw [h1]; ring⟩).symm

lemma proj_sub {z z' : ℂ} (h : T.π z = T.π z') (c : ℂ) : T.π (z - c) = T.π (z' - c) := by
  rw [← shift_symm, ← shift_symm, h]

/-- A lattice vector changes the frame by an exponential factor. -/
lemma exists_period (hε : IsFr T M univ ε) {p : ℂ} (hp : ∀ z, T.π (z + p) = T.π z) :
    ∃ k : ℂ, ∀ i z, T.π z ∈ (M.E.chart i).source →
      ε i (z + p) = k * exp (-(β T M / 2 * (conj p * z))) * ε i z := by
  have h1 : IsFr T M univ fun i z =>
      exp (β T M / 2 * (conj p * z) + (β T M / 4 * ‖p‖ ^ 2 : ℝ)) * ε i (z + p) := by
    refine ⟨fun i j z _ hi hj => ?_, fun i z _ hi => ?_, fun i z _ hi => ?_⟩
    · have h2 := hε.change i j (z + p) (mem_univ _) (by simpa only [mem_ofPred_eq, hp] using hi)
        (by simpa only [mem_ofPred_eq, hp] using hj)
      simp only [hp] at h2
      rw [h2]; ring
    · have h2 := hε.hol i (z + p) (mem_univ _) (by simpa only [mem_ofPred_eq, hp] using hi)
      refine AnalyticAt.mul (AnalyticAt.cexp ?_) ?_
      · exact (analyticAt_const.mul (analyticAt_const.mul analyticAt_id)).add analyticAt_const
      · exact AnalyticAt.comp (g := ε i) (f := fun z => z + p) h2 (analyticAt_id.add analyticAt_const)
    · have h2 := hε.norm i (z + p) (mem_univ _) (by simpa only [mem_ofPred_eq, hp] using hi)
      simp only [hp] at h2
      rw [norm_mul, mul_pow, mul_left_comm, h2, norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have h3 : ‖z + p‖ ^ 2 = ‖z‖ ^ 2 + 2 * (conj p * z).re + ‖p‖ ^ 2 := by
        simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re, conj_re, conj_im]
        ring
      have h4 : (β T M / 2 * (conj p * z) + (β T M / 4 * ‖p‖ ^ 2 : ℝ) : ℂ).re =
          β T M / 2 * (conj p * z).re + β T M / 4 * ‖p‖ ^ 2 := by
        rw [add_re, ofReal_re, show (β T M / 2 : ℂ) = ((β T M / 2 : ℝ) : ℂ) by push_cast; ring,
          re_ofReal_mul]
      rw [h3, h4]
      push_cast
      ring
  obtain ⟨a, -, h⟩ := fr_unique isOpen_univ isPreconnected_univ h1 hε
  refine ⟨a * exp (-((β T M / 4 * ‖p‖ ^ 2 : ℝ) : ℂ)), fun i z hi => ?_⟩
  have h2 := h i z (mem_univ _) hi
  simp only [Complex.exp_add] at h2
  rw [Complex.exp_neg, Complex.exp_neg]
  have h3 := Complex.exp_ne_zero (β T M / 2 * (conj p * z))
  have h4 := Complex.exp_ne_zero ((β T M / 4 * ‖p‖ ^ 2 : ℝ) : ℂ)
  generalize exp (β T M / 2 * (conj p * z)) = X at h2 h3 ⊢
  generalize exp ((β T M / 4 * ‖p‖ ^ 2 : ℝ) : ℂ) = Y at h2 h4 ⊢
  field_simp
  linear_combination h2

/-- The factor of the translation and the frame have the same quasi-periods. -/
lemma ratio (hε : IsFr T M univ ε) {c : ℂ} (hc : Quant T M c) {i j : M.E.ι} {z z' : ℂ}
    (h : T.π z = T.π z') (hi : T.π z ∈ (M.E.chart i).source)
    (hj : T.π (z - c) ∈ (M.E.chart j).source) :
    ec T M c z' * ε i z' * ε j (z - c) = ec T M c z * ε i z * ε j (z' - c) := by
  obtain ⟨k, hk⟩ := exists_period hε (per_of_eq h)
  have h1 := hk i z hi
  have h2 := hk j (z - c) hj
  have h3 := hc _ (per_of_eq h)
  rw [show z + (z' - z) = z' by ring] at h1
  rw [show z - c + (z' - z) = z' - c by ring] at h2
  set p := z' - z with hp
  have h4 : ec T M c z' = ec T M c z * exp (β T M / 2 * (conj c * p)) := by
    rw [ec, ec, ← Complex.exp_add, hp]
    congr 1; ring
  have h5 : exp (β T M / 2 * (conj c * p)) = exp (β T M / 2 * (conj p * c)) := by
    have h6 : (β T M / 2 * (conj c * p) : ℂ) =
        β T M / 2 * (conj c * p - conj p * c) + β T M / 2 * (conj p * c) := by ring
    rw [h6, Complex.exp_add, h3, one_mul]
  have h7 : exp (-(β T M / 2 * (conj p * (z - c)))) =
      exp (-(β T M / 2 * (conj p * z))) * exp (β T M / 2 * (conj p * c)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h1, h2, h4, h5, h7]
  ring

lemma tr_per (hε : IsFr T M univ ε) {c : ℂ} (hc : Quant T M c) {F : ℂ → ℂ} (hF : Per T M ε F) :
    Per T M ε (tr T M c F) := by
  intro i z z' h hi
  obtain ⟨j, hj⟩ := M.E.cover (T.π (z - c))
  have h1 := hF j _ _ (proj_sub h c) hj
  have h2 := ratio hε hc h hi hj
  have h3 : ε j (z - c) ≠ 0 := hε.ne_zero (mem_univ _) hj
  have h4 : ε j (z' - c) ≠ 0 := hε.ne_zero (mem_univ _) (by
    simp only [mem_ofPred_eq, ← proj_sub h c]; exact hj)
  refine mul_right_cancel₀ (mul_ne_zero h3 h4) ?_
  simp only [tr]
  linear_combination ec T M c z * ε i z * ε j (z' - c) * h1 - F (z' - c) * ε j (z' - c) * h2

lemma quant_neg {c : ℂ} (hc : Quant T M c) : Quant T M (-c) := by
  intro p hp
  have h1 := hc p hp
  have h2 : (β T M / 2 * (conj (-c) * p - conj p * -c) : ℂ) =
      -(β T M / 2 * (conj c * p - conj p * c)) := by rw [map_neg]; ring
  rw [h2, Complex.exp_neg, h1, inv_one]

lemma conj_mul_sub (a b : ℂ) : conj a * b - conj b * a = 2 * I * ((conj a * b).im : ℝ) := by
  apply Complex.ext <;> simp <;> ring

lemma lattice {p : ℂ} (hp : ∀ z, T.π (z + p) = T.π z) : ∃ m n : ℤ, p = m * T.ω₁ + n * T.ω₂ := by
  obtain ⟨m, n, h⟩ := (T.fib 0 (0 + p)).1 (hp 0).symm
  exact ⟨m, n, by simpa using h⟩

variable (T M) in
/-- The two translations. -/
def cc (i : Fin 2) : ℂ := ![T.ω₁, T.ω₂] i / ((M.L ^ 2 : ℝ) : ℂ)

lemma quant_cc (i : Fin 2) : Quant T M (cc T M i) := by
  intro p hp
  obtain ⟨m, n, rfl⟩ := lattice hp
  have hL : M.L ^ 2 ≠ 0 := (pow_pos M.L_pos 2).ne'
  have hv := (vol_pos T).ne'
  have key : ∃ q : ℤ, (conj (cc T M i) * (m * T.ω₁ + n * T.ω₂)).im = q * (vol T / M.L ^ 2) := by
    have h1 : (conj (cc T M i) * (m * T.ω₁ + n * T.ω₂)).im =
        (conj (![T.ω₁, T.ω₂] i) * (m * T.ω₁ + n * T.ω₂)).im / M.L ^ 2 := by
      rw [cc, map_div₀, conj_ofReal, div_mul_eq_mul_div, div_ofReal_im]
    have h2 (a b : ℂ) : (conj a * (m * T.ω₁ + n * T.ω₂)).im =
        m * (conj a * T.ω₁).im + n * (conj a * T.ω₂).im := by
      simp only [mul_im, mul_re, add_im, add_re, intCast_re, intCast_im]; ring
    have h3 (a : ℂ) : (conj a * a).im = 0 := by simp only [mul_im, conj_re, conj_im]; ring
    have h4 : (conj T.ω₂ * T.ω₁).im = -vol T := by
      simp only [vol, mul_im, conj_re, conj_im]; ring
    rw [h1, h2 _ 0]
    fin_cases i
    · refine ⟨n, ?_⟩
      change (m * (conj T.ω₁ * T.ω₁).im + n * (conj T.ω₁ * T.ω₂).im) / M.L ^ 2 = _
      rw [h3, ← vol]; ring
    · refine ⟨-m, ?_⟩
      change (m * (conj T.ω₂ * T.ω₁).im + n * (conj T.ω₂ * T.ω₂).im) / M.L ^ 2 = _
      rw [h3, h4]; push_cast; ring
  obtain ⟨q, hq⟩ := key
  rw [conj_mul_sub, hq, Complex.exp_eq_one_iff]
  refine ⟨q, ?_⟩
  have hL' : (M.L : ℂ) ≠ 0 := by exact_mod_cast M.L_pos.ne'
  have hv' : (vol T : ℂ) ≠ 0 := by exact_mod_cast hv
  rw [β]
  push_cast
  field_simp

/-- **The commutation relation.** -/
lemma tr_comm (F : ℂ → ℂ) : tr T M (cc T M 0) (tr T M (cc T M 1) F) =
    fun z => exp (2 * Real.pi * I * (1 / M.L ^ 2 : ℝ)) * tr T M (cc T M 1) (tr T M (cc T M 0) F) z := by
  funext z
  have hL' : (M.L : ℂ) ≠ 0 := by exact_mod_cast M.L_pos.ne'
  have hv' : (vol T : ℂ) ≠ 0 := by exact_mod_cast (vol_pos T).ne'
  set c := cc T M 0 with hc
  set d := cc T M 1 with hd
  have h1 : (conj c * d).im = vol T / M.L ^ 2 / M.L ^ 2 := by
    rw [hc, hd, cc, cc, map_div₀, conj_ofReal, div_mul_div_comm, ← ofReal_mul, div_ofReal_im,
      div_div]
    rfl
  have h2 : (β T M / 2 * (conj c * d - conj d * c) : ℂ) = 2 * Real.pi * I * (1 / M.L ^ 2 : ℝ) := by
    rw [conj_mul_sub, h1, β]
    push_cast
    field_simp
  simp only [tr, ec]
  rw [← h2, sub_right_comm z c d]
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

lemma tr_neg (c : ℂ) (F : ℂ → ℂ) : tr T M (-c) (tr T M c F) = F := by
  funext z
  simp only [tr, ec, sub_neg_eq_add, add_sub_cancel_right]
  rw [← mul_assoc, ← Complex.exp_add]
  have h1 : (β T M / 2 * (conj (-c) * z - conj (-c) * -c / 2) +
      β T M / 2 * (conj c * (z + c) - conj c * c / 2) : ℂ) = 0 := by rw [map_neg]; ring
  rw [h1, Complex.exp_zero, one_mul]

lemma tr_contDiff (c : ℂ) {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (tr T M c F) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  exact (((ec_analyticAt c z).contDiffAt (n := ∞)).restrict_scalars ℝ).mul
    (hF.comp (contDiff_id.sub contDiff_const)).contDiffAt

lemma dbarC_tr (c : ℂ) {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (z : ℂ) :
    dbarC (tr T M c F) z = ec T M c z * dbarC F (z - c) := by
  have h1 : DifferentiableAt ℝ F (z - c) := (hF.differentiable (by simp)).differentiableAt
  have h2 : DifferentiableAt ℂ (fun ζ : ℂ => ζ - c) z := by fun_prop
  have h3 := (ec_analyticAt (T := T) (M := M) c z).differentiableAt
  have h4 : dbarC (tr T M c F) z = dbarC (fun ζ => ec T M c ζ * (fun ζ => F (ζ - c)) ζ) z := rfl
  rw [h4, dbarC_mul (G := fun ζ => F (ζ - c)) (h3.restrictScalars ℝ)
    (h1.comp z (h2.restrictScalars ℝ)), dbarC_of_hol h3,
    dbarC_comp_hol (φ := fun ζ => ζ - c) h1 h2]
  simp

lemma dC_tr (c : ℂ) {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (z : ℂ) :
    dC (tr T M c F) z = deriv (ec T M c) z * F (z - c) + ec T M c z * dC F (z - c) := by
  have h1 : DifferentiableAt ℝ F (z - c) := (hF.differentiable (by simp)).differentiableAt
  have h2 : DifferentiableAt ℂ (fun ζ : ℂ => ζ - c) z := by fun_prop
  have h3 := (ec_analyticAt (T := T) (M := M) c z).differentiableAt
  have h4 : dC (tr T M c F) z = dC (fun ζ => ec T M c ζ * (fun ζ => F (ζ - c)) ζ) z := rfl
  rw [h4, dC_mul (G := fun ζ => F (ζ - c)) (h3.restrictScalars ℝ)
    (h1.comp z (h2.restrictScalars ℝ)), dC_of_hol h3,
    dC_comp_hol (φ := fun ζ => ζ - c) h1 h2]
  simp

end functions

/-! ### Sections of the line and quasi-periodic functions -/

section sections

variable {R : RefSurface} (T : FlatTorus R) {A : ℝ} (M : MagLine R A) (ε : M.E.ι → ℂ → ℂ)

/-- The coefficient of a section in the frame `ε`. -/
def down (s : M.E.ι → R.X → ℂ) (z : ℂ) : ℂ :=
  s (M.E.idx (T.π z)) (T.π z) / ε (M.E.idx (T.π z)) z

/-- A point of the plane over a point of the surface. -/
def lift (x : R.X) : ℂ := Function.surjInv T.surj x

lemma lift_eq (x : R.X) : T.π (lift T x) = x := Function.surjInv_eq T.surj x

open Classical in
/-- The section with the coefficient `F`. -/
def up (F : ℂ → ℂ) (i : M.E.ι) (x : R.X) : ℂ :=
  if x ∈ (M.E.chart i).source then ε i (lift T x) * F (lift T x) else 0

variable {T M ε}

lemma fr_ne (hε : IsFr T M univ ε) {i : M.E.ι} {z : ℂ} (hi : T.π z ∈ (M.E.chart i).source) :
    ε i z ≠ 0 := hε.ne_zero (mem_univ _) hi

lemma down_mul (hε : IsFr T M univ ε) {s : M.E.ι → R.X → ℂ} (hs : M.E.IsSection s) {i : M.E.ι}
    {z : ℂ} (hi : T.π z ∈ (M.E.chart i).source) : s i (T.π z) = ε i z * down T M ε s z := by
  have hk := M.E.idx_mem (T.π z)
  have h1 := fr_ne hε hk
  rw [hs.change i _ _ ⟨hi, hk⟩, hε.change i _ z (mem_univ _) hi hk, down]
  field_simp

lemma down_per (hε : IsFr T M univ ε) {s : M.E.ι → R.X → ℂ} (hs : M.E.IsSection s) :
    Per T M ε (down T M ε s) := by
  intro i z z' h hi
  rw [← down_mul hε hs hi, h, down_mul hε hs (h ▸ hi)]

lemma up_apply {F : ℂ → ℂ} (hF : Per T M ε F) {i : M.E.ι} {z : ℂ}
    (hi : T.π z ∈ (M.E.chart i).source) : up T M ε F i (T.π z) = ε i z * F z := by
  rw [up, ite_eq_left hi]
  exact hF i _ _ (lift_eq T _) (by rw [lift_eq]; exact hi)

/-- The components of a section in the flat coordinate are smooth. -/
lemma comp_contDiffAt {s : M.E.ι → R.X → ℂ} (hs : M.E.IsSection s) {i : M.E.ι} {z : ℂ}
    (hi : T.π z ∈ (M.E.chart i).source) :
    (fun ζ => s i (T.π ζ)) =ᶠ[𝓝 z]
      (fun ζ => (fun y => s i ((M.E.chart i).symm y)) (M.E.chart i (T.π ζ))) ∧
    ContDiffAt ℝ ∞ (fun ζ => s i (T.π ζ)) z := by
  have h1 := hs.contDiffAt i hi
  have h2 := ((proj_analyticAt T (M.E.chart_hol i) hi).contDiffAt (n := ∞)).restrict_scalars ℝ
  have h3 : (fun ζ => s i (T.π ζ)) =ᶠ[𝓝 z]
      (fun ζ => (fun y => s i ((M.E.chart i).symm y)) (M.E.chart i (T.π ζ))) := by
    filter_upwards [(isOpen_dom (T := T) (χ := M.E.chart i)).mem_nhds hi] with ζ hζ
    simp only [(M.E.chart i).left_inv hζ]
  exact ⟨h3, (ContDiffAt.comp (g := fun y => s i ((M.E.chart i).symm y))
    (f := fun ζ => M.E.chart i (T.π ζ)) z h1 h2).congr_of_eventuallyEq h3⟩

lemma down_ev (hε : IsFr T M univ ε) {s : M.E.ι → R.X → ℂ} (hs : M.E.IsSection s) {i : M.E.ι} {z : ℂ}
    (hi : T.π z ∈ (M.E.chart i).source) :
    down T M ε s =ᶠ[𝓝 z] fun ζ => s i (T.π ζ) * (ε i ζ)⁻¹ := by
  filter_upwards [(isOpen_dom (T := T) (χ := M.E.chart i)).mem_nhds hi] with ζ hζ
  have h1 := fr_ne hε hζ
  rw [down_mul hε hs hζ]
  field_simp

lemma down_contDiff (hε : IsFr T M univ ε) {s : M.E.ι → R.X → ℂ} (hs : M.E.IsSection s) :
    ContDiff ℝ ∞ (down T M ε s) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have hi := M.E.idx_mem (T.π z)
  refine ContDiffAt.congr_of_eventuallyEq ?_ (down_ev hε hs hi)
  exact (comp_contDiffAt hs hi).2.mul
    ((((hε.hol _ z (mem_univ _) hi).inv (fr_ne hε hi)).contDiffAt (n := ∞)).restrict_scalars ℝ)

lemma up_isSection (hε : IsFr T M univ ε) {F : ℂ → ℂ} (hF : Per T M ε F) (hs : ContDiff ℝ ∞ F) :
    M.E.IsSection (up T M ε F) where
  smooth i y hy := by
    refine ContDiffAt.contDiffWithinAt ?_
    obtain ⟨z, hz⟩ := T.surj ((M.E.chart i).symm y)
    have hi : T.π z ∈ (M.E.chart i).source := by rw [hz]; exact (M.E.chart i).map_target hy
    have hyz : M.E.chart i (T.π z) = y := by rw [hz, (M.E.chart i).right_inv hy]
    obtain ⟨κ, h1, h2, h3⟩ := exists_inv T (M.E.chart_hol i) hi
    rw [hyz] at h1 h2 h3
    have h4 : AnalyticAt ℂ (fun y => ε i (κ y)) y :=
      AnalyticAt.comp (g := ε i) (f := κ) (by rw [h2]; exact hε.hol i z (mem_univ _) hi) h1
    have h5 : ContDiffAt ℝ ∞ (fun y => ε i (κ y) * F (κ y)) y :=
      ((h4.contDiffAt (n := ∞)).restrict_scalars ℝ).mul
        (hs.contDiffAt.comp y ((h1.contDiffAt (n := ∞)).restrict_scalars ℝ))
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [h3] with ζ hζ
    rw [← hζ.2, up_apply hF (by rw [hζ.2]; exact (M.E.chart i).map_target hζ.1)]
  change i j x hx := by
    obtain ⟨z, rfl⟩ := T.surj x
    rw [up_apply hF hx.1, up_apply hF hx.2, hε.change i j z (mem_univ _) hx.1 hx.2, mul_assoc]
  zero i x hx := ite_eq_right hx

lemma down_up (hε : IsFr T M univ ε) {F : ℂ → ℂ} (hF : Per T M ε F) :
    down T M ε (up T M ε F) = F := by
  funext z
  have hi := M.E.idx_mem (T.π z)
  have h1 := fr_ne hε hi
  rw [down, up_apply hF hi]
  field_simp

lemma up_down (hε : IsFr T M univ ε) {s : M.E.ι → R.X → ℂ} (hs : M.E.IsSection s) :
    up T M ε (down T M ε s) = s := by
  funext i x
  by_cases hx : x ∈ (M.E.chart i).source
  · obtain ⟨z, rfl⟩ := T.surj x
    rw [up_apply (down_per hε hs) hx, down_mul hε hs hx]
  · rw [up, ite_eq_right hx, hs.zero i x hx]

/-- The derivatives of the components in the chart and in the flat coordinate. -/
lemma dbar_down (hε : IsFr T M univ ε) {s : M.E.ι → R.X → ℂ} (hs : M.E.IsSection s) {i : M.E.ι}
    {z : ℂ} (hi : T.π z ∈ (M.E.chart i).source) :
    conj (deriv (fun ζ => M.E.chart i (T.π ζ)) z) * M.E.dbar s i (T.π z) =
      ε i z * dbarC (down T M ε s) z := by
  have h1 := (hs.contDiffAt i hi).differentiableAt (by simp)
  have h2 := (hε.hol i z (mem_univ _) hi).differentiableAt
  have h3 : (fun ζ => s i (T.π ζ)) =ᶠ[𝓝 z] fun ζ => ε i ζ * down T M ε s ζ := by
    filter_upwards [(isOpen_dom (T := T) (χ := M.E.chart i)).mem_nhds hi] with ζ hζ
    exact down_mul hε hs hζ
  have h4 : DifferentiableAt ℝ (down T M ε s) z :=
    ((down_contDiff hε hs).differentiable (by simp)).differentiableAt
  rw [HolLine.dbar_of_mem s hi, ← dbarC_comp_hol (F := fun y => s i ((M.E.chart i).symm y))
    (φ := fun ζ => M.E.chart i (T.π ζ)) h1 (proj_analyticAt T (M.E.chart_hol i) hi).differentiableAt,
    ← dbarC_congr (comp_contDiffAt hs hi).1, dbarC_congr h3, dbarC_mul (h2.restrictScalars ℝ) h4,
    dbarC_of_hol h2, zero_mul, zero_add]

lemma dC_down (hε : IsFr T M univ ε) {s : M.E.ι → R.X → ℂ} (hs : M.E.IsSection s) {i : M.E.ι}
    {z : ℂ} (hi : T.π z ∈ (M.E.chart i).source) :
    deriv (fun ζ => M.E.chart i (T.π ζ)) z *
        dC (fun y => s i ((M.E.chart i).symm y)) (M.E.chart i (T.π z)) =
      deriv (ε i) z * down T M ε s z + ε i z * dC (down T M ε s) z := by
  have h1 := (hs.contDiffAt i hi).differentiableAt (by simp)
  have h2 := (hε.hol i z (mem_univ _) hi).differentiableAt
  have h3 : (fun ζ => s i (T.π ζ)) =ᶠ[𝓝 z] fun ζ => ε i ζ * down T M ε s ζ := by
    filter_upwards [(isOpen_dom (T := T) (χ := M.E.chart i)).mem_nhds hi] with ζ hζ
    exact down_mul hε hs hζ
  have h4 : DifferentiableAt ℝ (down T M ε s) z :=
    ((down_contDiff hε hs).differentiable (by simp)).differentiableAt
  rw [← dC_comp_hol (F := fun y => s i ((M.E.chart i).symm y))
    (φ := fun ζ => M.E.chart i (T.π ζ)) h1 (proj_analyticAt T (M.E.chart_hol i) hi).differentiableAt,
    ← dC_congr (comp_contDiffAt hs hi).1, dC_congr h3, dC_mul (h2.restrictScalars ℝ) h4,
    dC_of_hol h2]

/-- The equation of the lowest level in the flat coordinate. -/
lemma twisted_iff (hε : IsFr T M univ ε) (w : ℂ) {s : M.E.ι → R.X → ℂ} (hs : M.E.IsSection s) :
    M.IsTwisted (T.form w) s ↔
      ∀ z, dbarC (down T M ε s) z = 2 * Real.pi * I * w * down T M ε s z := by
  refine ⟨fun h z => ?_, fun h => ⟨hs, fun i x hx => ?_⟩⟩
  · have hi := M.E.idx_mem (T.π z)
    have h1 := dbar_down hε hs hi
    have h2 := T.form_eq w _ (M.E.chart_hol _) z hi
    rw [h.2 _ _ hi, down_mul hε hs hi] at h1
    refine mul_left_cancel₀ (fr_ne hε hi) ?_
    rw [← h1]
    conv_rhs => rw [← h2]
    ring
  · obtain ⟨z, rfl⟩ := T.surj x
    have h1 := dbar_down hε hs hx
    have h2 := T.form_eq w _ (M.E.chart_hol _) z hx
    rw [h z] at h1
    have h3 : conj (deriv (fun ζ => M.E.chart i (T.π ζ)) z) ≠ 0 :=
      (map_ne_zero _).2 (T.hol _ (M.E.chart_hol i) z hx).2
    refine mul_left_cancel₀ h3 ?_
    rw [h1, down_mul hε hs hx]
    conv_lhs => rw [← h2]
    ring

/-- The order of vanishing in the flat coordinate. -/
lemma vanish_iff (hε : IsFr T M univ ε) {s : M.E.ι → R.X → ℂ} (hs : M.E.IsSection s) (z : ℂ) (m : ℕ) :
    M.VanishTo s (T.π z) m ↔ down T M ε s =O[𝓝 z] fun ζ => (ζ - z) ^ m := by
  set i := M.E.idx (T.π z) with hidx
  have hi : T.π z ∈ (M.E.chart i).source := M.E.idx_mem (T.π z)
  have han := proj_analyticAt T (M.E.chart_hol i) hi
  rw [LineData.VanishTo, ← hidx]
  constructor
  · intro h
    have h1 := h.comp_tendsto T.cont.continuousAt
    have h2 : (fun ζ => M.E.chart i (T.π ζ) - M.E.chart i (T.π z)) =O[𝓝 z] fun ζ => ζ - z :=
      han.differentiableAt.isBigO_sub
    have h3 : (fun ζ => (ε i ζ)⁻¹) =O[𝓝 z] fun _ => (1 : ℂ) :=
      ((hε.hol i z (mem_univ _) hi).inv (fr_ne hε hi)).continuousAt.tendsto.isBigO_one ℂ
    have h4 := (h1.trans (h2.pow m)).mul h3
    refine h4.congr' ?_ (Filter.Eventually.of_forall fun ζ => mul_one _)
    exact (down_ev hε hs hi).symm
  · intro h
    obtain ⟨κ, h1, h2, h3⟩ := exists_inv T (M.E.chart_hol i) hi
    have h4 : ContinuousAt (M.E.chart i) (T.π z) := (M.E.chart i).continuousAt hi
    have h5 : Filter.Tendsto (fun x => κ (M.E.chart i x)) (𝓝 (T.π z)) (𝓝 z) := by
      have h6 : ContinuousAt (fun x => κ (M.E.chart i x)) (T.π z) :=
        ContinuousAt.comp (g := κ) h1.continuousAt h4
      have h7 := h6.tendsto
      simp only [h2] at h7
      exact h7
    have h6 : (fun x => κ (M.E.chart i x) - z) =O[𝓝 (T.π z)]
        fun x => M.E.chart i x - M.E.chart i (T.π z) := by
      have h7 := h1.differentiableAt.isBigO_sub.comp_tendsto h4.tendsto
      rw [h2] at h7
      exact h7
    have h7 : (fun x => ε i (κ (M.E.chart i x))) =O[𝓝 (T.π z)] fun _ => (1 : ℂ) :=
      ((hε.hol i z (mem_univ _) hi).continuousAt.tendsto.comp h5).isBigO_one ℂ
    have h8 := h7.mul ((h.comp_tendsto h5).trans (h6.pow m))
    refine h8.congr' ?_ (Filter.Eventually.of_forall fun ζ => one_mul _)
    filter_upwards [h4.tendsto.eventually h3, (M.E.chart i).open_source.mem_nhds hi] with x h9 h10
    rw [(M.E.chart i).left_inv h10] at h9
    have h11 : T.π (κ (M.E.chart i x)) ∈ (M.E.chart i).source := by rw [h9.2]; exact h10
    have h12 := down_mul hε hs h11
    rw [h9.2] at h12
    exact h12.symm

end sections

/-! ### The unitary operators on the one-particle space -/

/-- A measure-preserving bijection and a function of modulus one give a unitary. -/
lemma exists_unitary {X : Type} [MeasurableSpace X] {ν : Measure X} (τ : X ≃ᵐ X)
    (hτ : MeasurePreserving τ ν ν) {θ : X → ℂ} (hθ : Measurable θ) (hn : ∀ x, ‖θ x‖ = 1) :
    ∃ V : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν, ∀ f, V f =ᵐ[ν] fun x => θ x * f (τ.symm x) := by
  have h2 : MeasurePreserving τ.symm ν ν := hτ.symm τ
  have hm {η : X → ℂ} (hη : Measurable η) (hn : ∀ x, ‖η x‖ = 1) {σ : X → X}
      (hσ : MeasurePreserving σ ν ν) (f : Lp ℂ 2 ν) : MemLp (fun x => η x * f (σ x)) 2 ν ∧
        eLpNorm (fun x => η x * f (σ x)) 2 ν = eLpNorm f 2 ν := by
    have a1 : AEStronglyMeasurable (fun x => f (σ x)) ν :=
      (Lp.aestronglyMeasurable f).comp_measurePreserving hσ
    have a2 : eLpNorm (fun x => η x * f (σ x)) 2 ν = eLpNorm (fun x => f (σ x)) 2 ν :=
      eLpNorm_congr_norm_ae (hη.aestronglyMeasurable.mul a1) a1
        (Filter.Eventually.of_forall fun x => by rw [norm_mul, hn, one_mul])
    have a3 : eLpNorm (fun x => f (σ x)) 2 ν = eLpNorm f 2 ν :=
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) hσ
    refine ⟨?_, a2.trans a3⟩
    rw [MemLp, a2, a3]
    exact Lp.eLpNorm_lt_top f
  let V₀ : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν :=
    { toFun := fun f => (hm hθ hn h2 f).1.toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [(hm hθ hn h2 (f + g)).1.coeFn_toLp, (hm hθ hn h2 f).1.coeFn_toLp,
          (hm hθ hn h2 g).1.coeFn_toLp, Lp.coeFn_add ((hm hθ hn h2 f).1.toLp _)
            ((hm hθ hn h2 g).1.toLp _), h2.quasiMeasurePreserving.ae (Lp.coeFn_add f g)]
          with x a1 a2 a3 a4 a5
        rw [a1, a4, Pi.add_apply, a2, a3, a5, Pi.add_apply]
        ring
      map_smul' := fun r f => by
        refine Lp.ext ?_
        filter_upwards [(hm hθ hn h2 (r • f)).1.coeFn_toLp, (hm hθ hn h2 f).1.coeFn_toLp,
          Lp.coeFn_smul r ((hm hθ hn h2 f).1.toLp _),
          h2.quasiMeasurePreserving.ae (Lp.coeFn_smul r f)] with x a1 a2 a3 a4
        rw [RingHom.id_apply, a1, a3, Pi.smul_apply, a2, a4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring
      norm_map' := fun f => by
        change ‖(hm hθ hn h2 f).1.toLp _‖ = _
        rw [Lp.norm_toLp, (hm hθ hn h2 f).2, Lp.norm_def] }
  have hV (f : Lp ℂ 2 ν) : V₀ f =ᵐ[ν] fun x => θ x * f (τ.symm x) := (hm hθ hn h2 f).1.coeFn_toLp
  have hsurj : Function.Surjective V₀ := by
    intro g
    have hη : Measurable fun x => conj (θ (τ x)) :=
      continuous_conj.measurable.comp (hθ.comp τ.measurable)
    have hη' (x : X) : ‖conj (θ (τ x))‖ = 1 := by rw [norm_conj, hn]
    refine ⟨(hm hη hη' hτ g).1.toLp _, Lp.ext ?_⟩
    filter_upwards [hV ((hm hη hη' hτ g).1.toLp _),
      h2.quasiMeasurePreserving.ae (hm hη hη' hτ g).1.coeFn_toLp] with x a1 a2
    rw [a1, a2, τ.apply_symm_apply, ← mul_assoc, mul_conj', hn]
    simp
  exact ⟨LinearIsometryEquiv.ofSurjective V₀ hsurj, hV⟩

section operator

variable {R : RefSurface} (T : FlatTorus R) {A : ℝ} (M : MagLine R A) (ε : M.E.ι → ℂ → ℂ)

/-- The frame `ε` in the measurable unit frame. -/
def un (z : ℂ) : ℂ := (√(M.w.w (M.j (T.π z)) (T.π z)) : ℂ) * ε (M.j (T.π z)) z

/-- `V` is the magnetic translation by `c` on the one-particle space. -/
def IsMag (c : ℂ) (V : M.Space ≃ₗᵢ[ℂ] M.Space) : Prop :=
  ∃ θ : R.X → ℂ, (∀ z, θ (T.π z) = un T M ε z * ec T M c z / un T M ε (z - c)) ∧
    ∀ f, V f =ᵐ[M.ν] fun x => θ x * f ((T.shift c).symm x)

variable {T M ε}

lemma sqrt_w_ne (x : R.X) : (√(M.w.w (M.j x) x) : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (Real.sqrt_pos.2 (M.w.pos _ x (M.j_mem x))).ne'

lemma un_ne (hε : IsFr T M univ ε) (z : ℂ) : un T M ε z ≠ 0 :=
  mul_ne_zero (sqrt_w_ne _) (fr_ne hε (M.j_mem _))

lemma norm_un (hε : IsFr T M univ ε) (z : ℂ) : ‖un T M ε z‖ = Real.exp (-(β T M / 4 * ‖z‖ ^ 2)) := by
  have h1 := hε.norm _ z (mem_univ _) (M.j_mem (T.π z))
  have h2 : ‖un T M ε z‖ ^ 2 = Real.exp (-(β T M / 4 * ‖z‖ ^ 2)) ^ 2 := by
    rw [un, norm_mul, mul_pow, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (M.w.pos _ _ (M.j_mem _)).le, h1, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  exact (pow_left_inj₀ (norm_nonneg _) (Real.exp_nonneg _) two_ne_zero).1 h2

lemma flat_eq (hε : IsFr T M univ ε) {s : M.E.ι → R.X → ℂ} (hs : M.E.IsSection s) (z : ℂ) :
    M.flat s (T.π z) = un T M ε z * down T M ε s z := by
  rw [LineData.flat, down_mul hε hs (M.j_mem _), un, mul_assoc]

lemma un_meas (hε : IsFr T M univ ε) : Measurable (un T M ε) := by
  refine Solve.measurable_fibers (j := fun z => M.j (T.π z))
    (G := fun i z => (√(M.w.w i (T.π z)) : ℂ) * ε i z)
    (S := fun i => {z | T.π z ∈ (M.E.chart i).source}) (fun i => ?_) ?_ (fun i => ?_)
    fun z => M.j_mem _
  · exact T.cont.measurable (M.j_meas i)
  · exact M.j_fin.subset (by rintro _ ⟨z, rfl⟩; exact mem_range_self _)
  · refine (continuous_ofReal.comp_continuousOn ((M.w.w_continuousOn i).sqrt.comp
      T.cont.continuousOn fun z hz => hz)).mul fun z hz => ?_
    exact (hε.hol i z (mem_univ _) hz).continuousAt.continuousWithinAt

lemma nu_shift (hM : M.h = T.h) (c : ℂ) : MeasurePreserving (T.shift c) M.ν M.ν := by
  refine ⟨(T.shift c).continuous.measurable, ?_⟩
  rw [M.ν_eq, Measure.map_smul _ (T.shift c).continuous.measurable.aemeasurable,
    area_shift T (hM ▸ M.isArea) c]

/-- The factor of the magnetic translation depends only on the point of the surface. -/
lemma factor_eq (hε : IsFr T M univ ε) {c : ℂ} (hc : Quant T M c) {z z' : ℂ} (h : T.π z = T.π z') :
    un T M ε z * ec T M c z / un T M ε (z - c) = un T M ε z' * ec T M c z' / un T M ε (z' - c) := by
  rw [div_eq_div_iff (un_ne hε _) (un_ne hε _)]
  have h1 := ratio hε hc h (M.j_mem _) (M.j_mem (T.π (z - c)))
  simp only [un, ← h, ← proj_sub h c]
  linear_combination -((√(M.w.w (M.j (T.π z)) (T.π z)) : ℂ) *
    √(M.w.w (M.j (T.π (z - c))) (T.π (z - c)))) * h1

/-- The magnetic translations are unitary. -/
lemma exists_mag (hM : M.h = T.h) (hε : IsFr T M univ ε) {c : ℂ} (hc : Quant T M c) :
    ∃ V, IsMag T M ε c V := by
  have : SecondCountableTopology R.X := ChartedSpace.secondCountable_of_sigmaCompact ℂ R.X
  set θ : R.X → ℂ := fun x =>
    un T M ε (lift T x) * ec T M c (lift T x) / un T M ε (lift T x - c) with hθ
  have h1 (z : ℂ) : θ (T.π z) = un T M ε z * ec T M c z / un T M ε (z - c) :=
    factor_eq hε hc (lift_eq T _)
  have hec : Measurable (ec T M c) :=
    (continuous_iff_continuousAt.2 fun z => (ec_analyticAt c z).continuousAt).measurable
  have h2 : Measurable θ := by
    refine (Measurable.measurable_comp_iff_of_surjective T.cont.measurable T.surj).1 ?_
    have h3 : θ ∘ T.π = fun z => un T M ε z * ec T M c z / un T M ε (z - c) := funext h1
    rw [h3]
    exact ((un_meas hε).mul hec).div ((un_meas hε).comp (measurable_id.sub_const c))
  have h3 (x : R.X) : ‖θ x‖ = 1 := by
    obtain ⟨z, rfl⟩ := T.surj x
    rw [h1, norm_div, norm_mul, norm_un hε, norm_un hε, ec, norm_exp, ← Real.exp_add, ← Real.exp_sub,
      Real.exp_eq_one_iff]
    have h4 : ‖z - c‖ ^ 2 = ‖z‖ ^ 2 - 2 * (conj c * z).re + ‖c‖ ^ 2 := by
      simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, conj_re, conj_im]
      ring
    have h5 : (β T M / 2 * (conj c * z - conj c * c / 2) : ℂ).re =
        β T M / 2 * ((conj c * z).re - ‖c‖ ^ 2 / 2) := by
      rw [show (β T M / 2 : ℂ) = ((β T M / 2 : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul,
        conj_mul', sub_re]
      congr 2
      rw [show ((‖c‖ : ℂ) ^ 2 / 2) = ((‖c‖ ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
    rw [h4, h5]
    ring
  obtain ⟨V, hV⟩ := exists_unitary (T.shift c).toMeasurableEquiv (nu_shift hM c) h2 h3
  exact ⟨V, θ, h1, hV⟩

/-- The inverse is the translation by the opposite vector. -/
lemma IsMag.symm (hM : M.h = T.h) (hε : IsFr T M univ ε) {c : ℂ} {V : M.Space ≃ₗᵢ[ℂ] M.Space}
    (h : IsMag T M ε c V) : IsMag T M ε (-c) V.symm := by
  obtain ⟨θ, h1, h2⟩ := h
  have h3 (z : ℂ) : ec T M (-c) z * ec T M c (z + c) = 1 := by
    have h4 := congrFun (tr_neg (T := T) (M := M) c fun _ => 1) z
    simpa only [tr, mul_one, sub_neg_eq_add] using h4
  refine ⟨fun x => (θ (T.shift c x))⁻¹, fun z => ?_, fun f => ?_⟩
  · have h4 := un_ne hε z
    have h5 := un_ne hε (z + c)
    have h6 := ec_ne (T := T) (M := M) c (z + c)
    simp only [T.shift_eq, h1, add_sub_cancel_right, sub_neg_eq_add]
    field_simp
    linear_combination -h3 z
  · have h4 := (nu_shift hM c).quasiMeasurePreserving.ae (h2 (V.symm f))
    filter_upwards [h4] with x hx
    rw [V.apply_symm_apply, Homeomorph.symm_apply_apply] at hx
    have h5 : θ (T.shift c x) ≠ 0 := by
      obtain ⟨z, rfl⟩ := T.surj x
      rw [T.shift_eq, h1]
      exact div_ne_zero (mul_ne_zero (un_ne hε _) (ec_ne _ _)) (un_ne hε _)
    rw [shift_neg, Homeomorph.symm_symm, hx]
    field_simp

/-- The commutation relation on the one-particle space. -/
lemma mag_comm (hM : M.h = T.h) (hε : IsFr T M univ ε) {V₀ V₁ : M.Space ≃ₗᵢ[ℂ] M.Space}
    (h₀ : IsMag T M ε (cc T M 0) V₀) (h₁ : IsMag T M ε (cc T M 1) V₁) (f : M.Space) :
    V₀ (V₁ f) = exp (2 * Real.pi * I * (1 / M.L ^ 2 : ℝ)) • V₁ (V₀ f) := by
  obtain ⟨θ, h1, h2⟩ := h₀
  obtain ⟨η, k1, k2⟩ := h₁
  have hs (c : ℂ) : MeasurePreserving (T.shift c).symm M.ν M.ν := by
    rw [← shift_neg]; exact nu_shift hM _
  refine Lp.ext ?_
  filter_upwards [h2 (V₁ f), (hs (cc T M 0)).quasiMeasurePreserving.ae (k2 f), k2 (V₀ f),
    (hs (cc T M 1)).quasiMeasurePreserving.ae (h2 f),
    Lp.coeFn_smul (exp (2 * Real.pi * I * (1 / M.L ^ 2 : ℝ))) (V₁ (V₀ f))] with x a1 a2 a3 a4 a5
  rw [a5, Pi.smul_apply, a1, a2, a3, a4, smul_eq_mul]
  obtain ⟨z, rfl⟩ := T.surj x
  have h3 := congrFun (tr_comm (T := T) (M := M) fun _ => 1) z
  simp only [tr, mul_one] at h3
  simp only [shift_symm, h1, k1]
  rw [sub_right_comm z (cc T M 1) (cc T M 0)]
  have h4 := un_ne hε (z - cc T M 0)
  have h5 := un_ne hε (z - cc T M 1)
  have h6 := un_ne hε (z - cc T M 0 - cc T M 1)
  generalize exp (2 * Real.pi * I * (1 / M.L ^ 2 : ℝ)) = q at h3 ⊢
  field_simp
  linear_combination un T M ε z * f (T.π (z - cc T M 0 - cc T M 1)) * h3

/-- The magnetic translation of a section of the lowest level. -/
lemma mag_rep (hM : M.h = T.h) (hε : IsFr T M univ ε) {c : ℂ} (hc : Quant T M c)
    {V : M.Space ≃ₗᵢ[ℂ] M.Space} (h : IsMag T M ε c V) {w : ℂ} {f : M.Space} {s : M.E.ι → R.X → ℂ}
    (hs : M.Rep (T.form w) f s) :
    M.Rep (T.form w) (V f) (up T M ε (tr T M c (down T M ε s))) := by
  obtain ⟨θ, h1, h2⟩ := h
  have hd := down_contDiff hε hs.1.1
  have hp := tr_per hε hc (down_per hε hs.1.1)
  have hS := up_isSection hε hp (tr_contDiff c hd)
  refine ⟨(twisted_iff hε w hS).2 fun z => ?_, ?_⟩
  · rw [down_up hε hp, dbarC_tr c hd, (twisted_iff hε w hs.1.1).1 hs.1, tr]
    ring
  · have hq : MeasurePreserving (T.shift c).symm M.ν M.ν := by
      rw [← shift_neg]; exact nu_shift hM _
    filter_upwards [h2 f, hq.quasiMeasurePreserving.ae hs.2] with x a1 a2
    rw [a1, a2]
    obtain ⟨z, rfl⟩ := T.surj x
    have h3 := un_ne hε (z - c)
    rw [flat_eq hε hS, down_up hε hp, shift_symm, flat_eq hε hs.1.1, h1, tr]
    field_simp

end operator

/-! ### The action on the ground spaces -/

section ground

variable {R : RefSurface} {T : FlatTorus R} {A : ℝ} {M : MagLine R A} {ε : M.E.ι → ℂ → ℂ}

/-- The magnetic translation maps the sections that vanish on `D` to those that vanish on the translated
divisor. -/
lemma mag_Uvan (hM : M.h = T.h) (hε : IsFr T M univ ε) {c : ℂ} (hc : Quant T M c)
    {V : M.Space ≃ₗᵢ[ℂ] M.Space} (h : IsMag T M ε c V) {w : ℂ} {D : R.X →₀ ℕ} {f : M.Space}
    (hf : f ∈ M.Uvan (T.form w) D) : V f ∈ M.Uvan (T.form w) (D.mapDomain (T.shift c)) := by
  obtain ⟨s, hs, hD⟩ := (M.mem_Uvan_iff _ _ _).1 hf
  refine (M.mem_Uvan_iff _ _ _).2 ⟨_, mag_rep hM hε hc h hs, fun q => ?_⟩
  obtain ⟨z, rfl⟩ := T.surj q
  have hp := tr_per hε hc (down_per hε hs.1.1)
  have h1 : T.π z = T.shift c (T.π (z - c)) := by rw [T.shift_eq, sub_add_cancel]
  have h2 : D.mapDomain (T.shift c) (T.π z) = D (T.π (z - c)) := by
    rw [h1, Finsupp.mapDomain_apply_of_injective (T.shift c).injective]
  rw [h2, vanish_iff hε (mag_rep hM hε hc h hs).1.1, down_up hε hp]
  have h3 := (vanish_iff hε hs.1.1 (z - c) _).1 (hD (T.π (z - c)))
  have h4 : Filter.Tendsto (fun ζ : ℂ => ζ - c) (𝓝 z) (𝓝 (z - c)) :=
    (continuous_id.sub continuous_const).tendsto z
  have h5 : (ec T M c) =O[𝓝 z] fun _ => (1 : ℂ) :=
    (ec_analyticAt c z).continuousAt.tendsto.isBigO_one ℂ
  refine (h5.mul (h3.comp_tendsto h4)).congr (fun ζ => rfl) fun ζ => ?_
  simp only [Function.comp_apply, one_mul, sub_sub_sub_cancel_right]

lemma mag_U (hM : M.h = T.h) (hε : IsFr T M univ ε) {c : ℂ} (hc : Quant T M c)
    {V : M.Space ≃ₗᵢ[ℂ] M.Space} (h : IsMag T M ε c V) {w : ℂ} {f : M.Space}
    (hf : f ∈ M.U (T.form w)) : V f ∈ M.U (T.form w) := by
  have h1 := mag_Uvan hM hε hc h (D := 0) hf
  rwa [Finsupp.mapDomain_zero] at h1

/-- The value and the derivative of the translated section at `π z`, in terms of the value and the derivative
of the section at `π (z - c)`. -/
lemma jet_tr (hε : IsFr T M univ ε) {c : ℂ} (hc : Quant T M c) {i j : M.E.ι} {z : ℂ}
    (hi : T.π z ∈ (M.E.chart i).source) (hj : T.π (z - c) ∈ (M.E.chart j).source) :
    ∃ a b d : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ ∀ s, M.E.IsSection s →
      up T M ε (tr T M c (down T M ε s)) i (T.π z) = a * s j (T.π (z - c)) ∧
      dC (fun y => up T M ε (tr T M c (down T M ε s)) i ((M.E.chart i).symm y))
          (M.E.chart i (T.π z)) =
        b * dC (fun y => s j ((M.E.chart j).symm y)) (M.E.chart j (T.π (z - c))) +
          d * s j (T.π (z - c)) := by
  have e1 := fr_ne hε hi
  have e2 := fr_ne hε hj
  have e3 := ec_ne (T := T) (M := M) c z
  have p1 := (T.hol _ (M.E.chart_hol i) z hi).2
  have p2 := (T.hol _ (M.E.chart_hol j) (z - c) hj).2
  set φ := deriv (fun ζ => M.E.chart i (T.π ζ)) z with hφ
  set φ' := deriv (fun ζ => M.E.chart j (T.π ζ)) (z - c) with hφ'
  refine ⟨ε i z * ec T M c z / ε j (z - c), ε i z * ec T M c z * φ' / (φ * ε j (z - c)),
    (deriv (ε i) z * ec T M c z + ε i z * deriv (ec T M c) z -
      ε i z * ec T M c z * deriv (ε j) (z - c) / ε j (z - c)) / (φ * ε j (z - c)),
    div_ne_zero (mul_ne_zero e1 e3) e2, div_ne_zero (mul_ne_zero (mul_ne_zero e1 e3) p2)
      (mul_ne_zero p1 e2), fun s hs => ?_⟩
  have hd := down_contDiff hε hs
  have hp := tr_per hε hc (down_per hε hs)
  have hS := up_isSection hε hp (tr_contDiff c hd)
  have h1 := down_mul hε hs hj
  have h2 := dC_down hε hs hj
  have h3 := dC_down hε hS hi
  rw [down_up hε hp, dC_tr c hd, tr] at h3
  rw [← hφ] at h3
  rw [← hφ'] at h2
  generalize dC (fun y => up T M ε (tr T M c (down T M ε s)) i ((M.E.chart i).symm y))
    (M.E.chart i (T.π z)) = X at h3 ⊢
  generalize dC (fun y => s j ((M.E.chart j).symm y)) (M.E.chart j (T.π (z - c))) = Y at h2 ⊢
  constructor
  · rw [up_apply hp hi, tr, h1]
    field_simp
  · rw [h1]
    refine mul_left_cancel₀ p1 ?_
    rw [h3]
    field_simp
    linear_combination -(ε i z * ec T M c z) * h2

/-- The jets of the lowest level are carried to jets. -/
lemma jet_back (hM : M.h = T.h) (hε : IsFr T M univ ε) {c : ℂ} (hc : Quant T M c)
    {V : M.Space ≃ₗᵢ[ℂ] M.Space} (h : IsMag T M ε c V) {w : ℂ} {i j : M.E.ι} {z : ℂ}
    (hi : T.π z ∈ (M.E.chart i).source) (hj : T.π (z - c) ∈ (M.E.chart j).source)
    {u₀ u₁ : M.Space} (hu : M.IsJet (T.form w) i (T.π z) u₀ u₁) :
    ∃ (v₀ v₁ : M.Space) (r₀ r₁ r₂ : ℂ), M.IsJet (T.form w) j (T.π (z - c)) v₀ v₁ ∧
      V.symm u₀ = r₀ • v₀ ∧ V.symm u₁ = r₁ • v₁ + r₂ • v₀ := by
  obtain ⟨a, b, d, ha, hb, H⟩ := jet_tr hε hc hi hj
  have hV := h.symm hM hε
  have hc' := quant_neg hc
  have m₀ := mag_U hM hε hc' hV hu.1
  have m₁ := mag_U hM hε hc' hV hu.2.1
  have ha' : conj a ≠ 0 := (map_ne_zero _).2 ha
  have hb' : conj b ≠ 0 := (map_ne_zero _).2 hb
  refine ⟨(conj a)⁻¹ • V.symm u₀, (conj b)⁻¹ • (V.symm u₁ - (conj d * (conj a)⁻¹) • V.symm u₀),
    conj a, conj b, conj d, ⟨Submodule.smul_mem _ _ m₀, Submodule.smul_mem _ _
      (Submodule.sub_mem _ m₁ (Submodule.smul_mem _ _ m₀)), fun f s hs => ?_⟩, ?_, ?_⟩
  · obtain ⟨k0, k1⟩ := hu.2.2 _ _ (mag_rep hM hε hc h hs)
    obtain ⟨k2, k3⟩ := H s hs.1.1
    have i₀ : ⟪V.symm u₀, f⟫_ℂ = a * s j (T.π (z - c)) := by
      rw [← V.inner_map_map, V.apply_symm_apply, k0, k2]
    have i₁ : ⟪V.symm u₁, f⟫_ℂ = b * dC (fun y => s j ((M.E.chart j).symm y))
        (M.E.chart j (T.π (z - c))) + d * s j (T.π (z - c)) := by
      rw [← V.inner_map_map, V.apply_symm_apply, k1, k3]
    constructor
    · rw [inner_smul_left, i₀, map_inv₀, conj_conj]
      field_simp
    · rw [inner_smul_left, inner_sub_left, inner_smul_left, i₀, i₁]
      simp only [map_inv₀, map_mul, conj_conj]
      field_simp
      ring
  · rw [smul_smul, mul_inv_cancel₀ ha', one_smul]
  · rw [smul_smul, mul_inv_cancel₀ hb', one_smul, smul_smul, sub_add_cancel]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

lemma a_a_self {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (W : FockRep E F) (v : E)
    (ψ : F) : W.a v (W.a v ψ) = 0 := by
  have h1 := congrArg (fun B : F →L[ℂ] F => B ψ) (W.anti v v)
  have h2 : W.a v (W.a v ψ) + W.a v (W.a v ψ) = 0 := h1
  rw [← two_smul ℂ] at h2
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The second quantization of the magnetic translation maps ground states to ground states. -/
lemma mag_ground (hM : M.h = T.h) (hε : IsFr T M univ ε) {c : ℂ} (hc : Quant T M c)
    {V : M.Space ≃ₗᵢ[ℂ] M.Space} (h : IsMag T M ε c V) (W : FockRep M.Space F) {Γ : F ≃ₗᵢ[ℂ] F}
    (hΓ : W.IsLift V Γ) {w : ℂ} {D : R.X →₀ ℕ} {N : ℕ} {ψ : F}
    (hψ : ψ ∈ M.ground W (T.form w) D N) :
    Γ ψ ∈ M.ground W (T.form w) (D.mapDomain (T.shift c)) N := by
  obtain ⟨h1, h2, h3⟩ := hψ
  have ha (f : M.Space) (φ : F) : W.a f (Γ φ) = Γ (W.a (V.symm f) φ) := by
    rw [hΓ.2, V.apply_symm_apply]
  refine ⟨(FockRep.IsLift.sector W hΓ N ψ).2 h1, fun f hf => ?_, fun i x hx u₀ u₁ hu => ?_⟩
  · rw [ha, h2 _ ?_, map_zero]
    refine (Submodule.mem_orthogonal _ _).2 fun g hg => ?_
    rw [← V.inner_map_map, V.apply_symm_apply]
    exact (Submodule.mem_orthogonal _ _).1 hf _ (mag_Uvan hM hε hc h hg)
  · obtain ⟨z, rfl⟩ := T.surj x
    obtain ⟨j, hj⟩ := M.E.cover (T.π (z - c))
    obtain ⟨v₀, v₁, r₀, r₁, r₂, hv, e₀, e₁⟩ := jet_back hM hε hc h hx hj hu
    have h4 := h3 j _ hj v₀ v₁ hv
    have h5 := a_a_self W v₀ ψ
    rw [ha, ha, e₀, e₁]
    simp only [map_add, map_smulₛₗ, add_apply, smul_apply, h4, h5, smul_zero, add_zero, map_zero]

lemma mag_ground_iff (hM : M.h = T.h) (hε : IsFr T M univ ε) {c : ℂ} (hc : Quant T M c)
    {V : M.Space ≃ₗᵢ[ℂ] M.Space} (h : IsMag T M ε c V) (W : FockRep M.Space F) {Γ : F ≃ₗᵢ[ℂ] F}
    (hΓ : W.IsLift V Γ) (w : ℂ) (D : R.X →₀ ℕ) (N : ℕ) (ψ : F) :
    ψ ∈ M.ground W (T.form w) D N ↔
      Γ ψ ∈ M.ground W (T.form w) (D.mapDomain (T.shift c)) N := by
  refine ⟨mag_ground hM hε hc h W hΓ, fun hψ => ?_⟩
  have h1 := mag_ground hM hε (quant_neg hc) (h.symm hM hε) W (FockRep.IsLift.symm W hΓ) hψ
  rw [Γ.symm_apply_apply, ← Finsupp.mapDomain_comp] at h1
  have h2 : (T.shift (-c) : R.X → R.X) ∘ T.shift c = id := by
    funext x
    rw [Function.comp_apply, shift_neg, Homeomorph.symm_apply_apply, id]
  rwa [h2, Finsupp.mapDomain_id] at h1

/-- The commutation relation on the sectors. -/
lemma lift_comm (hM : M.h = T.h) (hε : IsFr T M univ ε) {V₀ V₁ : M.Space ≃ₗᵢ[ℂ] M.Space}
    (h₀ : IsMag T M ε (cc T M 0) V₀) (h₁ : IsMag T M ε (cc T M 1) V₁) (W : FockRep M.Space F)
    {Γ₀ Γ₁ : F ≃ₗᵢ[ℂ] F} (k₀ : W.IsLift V₀ Γ₀) (k₁ : W.IsLift V₁ Γ₁) {N : ℕ} {ψ : F}
    (hψ : ψ ∈ W.sector N) :
    Γ₀ (Γ₁ ψ) = exp (2 * Real.pi * I * (1 * N / M.L ^ 2 : ℝ)) • Γ₁ (Γ₀ ψ) := by
  set q := exp (2 * Real.pi * I * (1 / M.L ^ 2 : ℝ)) with hq
  -- the lift of the scalar `V₀ V₁ (V₁ V₀)⁻¹`
  have h1 := FockRep.IsLift.trans W (FockRep.IsLift.symm W (FockRep.IsLift.trans W k₀ k₁))
    (FockRep.IsLift.trans W k₁ k₀)
  have h2 (f : M.Space) : ((V₀.trans V₁).symm.trans (V₁.trans V₀)) f = q • f := by
    have h3 := mag_comm hM hε h₀ h₁ ((V₀.trans V₁).symm f)
    have h4 : V₁ (V₀ ((V₀.trans V₁).symm f)) = f := (V₀.trans V₁).apply_symm_apply f
    rw [h4] at h3
    exact h3
  have h5 : Γ₁ (Γ₀ ψ) ∈ W.sector N :=
    (FockRep.IsLift.sector W k₁ N _).2 ((FockRep.IsLift.sector W k₀ N ψ).2 hψ)
  have h6 := FockRep.IsLift.scalar W h1 h2 N _ h5
  have h7 : (Γ₀.trans Γ₁).symm (Γ₁ (Γ₀ ψ)) = ψ := (Γ₀.trans Γ₁).symm_apply_apply ψ
  rw [LinearIsometryEquiv.trans_apply, h7, LinearIsometryEquiv.trans_apply] at h6
  rw [h6, hq, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-! ### The length of the translations -/

/-- The substitute for the distance is Lipschitz in the flat coordinate. -/
lemma D_shift_le (hM : M.h = T.h) (x : R.X) (c : ℂ) :
    M.geom.D x (T.shift c x) ≤ A * (8 * Real.pi * A / vol T) * ‖c‖ ^ 2 := by
  have hA : 0 < A := one_pos.trans_le M.geom.A_one
  have hv := vol_pos T
  have hpi := Real.pi_pos
  obtain ⟨z, rfl⟩ := T.surj x
  have hj (j : M.geom.J) : (M.geom.F j (T.π z) - M.geom.F j (T.π (z + c))) ^ 2 ≤
      8 * Real.pi * A / vol T * ‖c‖ ^ 2 := by
    have key (ζ : ℂ) : DifferentiableAt ℝ (fun ξ => M.geom.F j (T.π ξ)) ζ ∧
        ‖fderiv ℝ (fun ξ => M.geom.F j (T.π ξ)) ζ‖ ≤ √(8 * Real.pi * A / vol T) := by
      set χ := chartAt ℂ (T.π ζ) with hχdef
      have hχ : HolChart χ := holChart_chartAt _
      have hζ : T.π ζ ∈ χ.source := mem_chart_source ℂ _
      have h1 := proj_analyticAt T hχ hζ
      have h2 := (M.geom.smooth j).contDiffAt hχ (χ.map_source hζ)
      have hev : (fun ξ => M.geom.F j (T.π ξ)) =ᶠ[𝓝 ζ]
          fun ξ => (fun y => M.geom.F j (χ.symm y)) (χ (T.π ξ)) := by
        filter_upwards [(isOpen_dom (T := T) (χ := χ)).mem_nhds hζ] with ξ hξ
        simp only [χ.left_inv hξ]
      have h3 : DifferentiableAt ℝ (fun ξ => M.geom.F j (T.π ξ)) ζ :=
        (DifferentiableAt.comp (g := fun y => M.geom.F j (χ.symm y)) (f := fun ξ => χ (T.π ξ)) ζ
          (h2.differentiableAt (by simp))
          (h1.differentiableAt.restrictScalars ℝ)).congr_of_eventuallyEq hev
      have h4 : DifferentiableAt ℝ (fun y => (M.geom.F j (χ.symm y) : ℂ)) (χ (T.π ζ)) :=
        ofRealCLM.differentiableAt.comp _ (h2.differentiableAt (by simp))
      have h5 : dbarC (fun ξ => (M.geom.F j (T.π ξ) : ℂ)) ζ = conj (deriv (fun ξ => χ (T.π ξ)) ζ) *
          dbarC (fun y => (M.geom.F j (χ.symm y) : ℂ)) (χ (T.π ζ)) := by
        rw [← dbarC_comp_hol (F := fun y => (M.geom.F j (χ.symm y) : ℂ)) (φ := fun ξ => χ (T.π ξ)) h4
          h1.differentiableAt]
        exact dbarC_congr (hev.fun_comp ofReal)
      have h6 : ‖dbarC (fun ξ => (M.geom.F j (T.π ξ) : ℂ)) ζ‖ ^ 2 ≤ 2 * Real.pi * A / vol T := by
        have h7 := M.geom.grad χ hχ _ (χ.map_source hζ)
        have h8 : ‖dbarC (fun y => (M.geom.F j (χ.symm y) : ℂ)) (χ (T.π ζ))‖ ^ 2 ≤
            ∑ j, ‖dbarC (fun y => (M.geom.F j (χ.symm y) : ℂ)) (χ (T.π ζ))‖ ^ 2 :=
          Finset.single_le_sum
            (f := fun j => ‖dbarC (fun y => (M.geom.F j (χ.symm y) : ℂ)) (χ (T.π ζ))‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have h9 := dens_eq T hχ hζ
        have h10 : M.h.dens χ (χ (T.π ζ)) = T.h.dens χ (χ (T.π ζ)) := by rw [hM]
        rw [h10] at h7
        rw [h5, norm_mul, norm_conj, mul_pow]
        calc _ ≤ ‖deriv (fun ξ => χ (T.π ξ)) ζ‖ ^ 2 * (A * T.h.dens χ (χ (T.π ζ))) :=
              mul_le_mul_of_nonneg_left (h8.trans h7) (sq_nonneg _)
          _ = A * (T.h.dens χ (χ (T.π ζ)) * ‖deriv (fun ξ => χ (T.π ξ)) ζ‖ ^ 2) := by ring
          _ = _ := by rw [h9]; ring
      refine ⟨h3, ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_⟩
      rw [Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      refine (fderiv_sq_le h3 v).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      calc _ ≤ 4 * (2 * Real.pi * A / vol T) := by gcongr
        _ = _ := by ring
    have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (x := z + c) (y := z)
      (fun ζ _ => (key ζ).1) (fun ζ _ => (key ζ).2) (mem_univ _) (mem_univ _)
    rw [Real.norm_eq_abs] at h1
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (le_of_eq ?_)
    rw [mul_pow, Real.sq_sqrt (by positivity), show z - (z + c) = -c by ring, norm_neg]
  rw [T.shift_eq]
  calc M.geom.D (T.π z) (T.π (z + c))
      ≤ ∑ _j : M.geom.J, 8 * Real.pi * A / vol T * ‖c‖ ^ 2 := Finset.sum_le_sum fun j _ => hj j
    _ = (Fintype.card M.geom.J : ℝ) * (8 * Real.pi * A / vol T * ‖c‖ ^ 2) := by simp
    _ ≤ A * (8 * Real.pi * A / vol T * ‖c‖ ^ 2) :=
        mul_le_mul_of_nonneg_right M.geom.card (by positivity)
    _ = _ := by ring

/-- The two translations move every point by a physical distance of the order `1 / L`. -/
lemma dist_shift_le (hM : M.h = T.h) (i : Fin 2) (x : R.X) :
    M.dist.r x (T.shift (cc T M i) x) ≤
      (√(A * (8 * Real.pi * A / vol T)) * (‖T.ω₁‖ + ‖T.ω₂‖) + 1) / M.L := by
  have hL := M.L_pos
  have h1 : ‖cc T M i‖ ≤ (‖T.ω₁‖ + ‖T.ω₂‖) / M.L ^ 2 := by
    rw [cc, norm_div, norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    gcongr
    fin_cases i
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  have h2 : √(M.geom.D x (T.shift (cc T M i) x)) ≤
      √(A * (8 * Real.pi * A / vol T)) * ((‖T.ω₁‖ + ‖T.ω₂‖) / M.L ^ 2) := by
    refine (Real.sqrt_le_sqrt (D_shift_le hM x _)).trans ?_
    rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  change M.L * √(M.geom.D x (T.shift (cc T M i) x)) ≤ _
  refine (mul_le_mul_of_nonneg_left h2 hL.le).trans ?_
  rw [le_div_iff₀ hL]
  have h3 : M.L * (√(A * (8 * Real.pi * A / vol T)) * ((‖T.ω₁‖ + ‖T.ω₂‖) / M.L ^ 2)) * M.L =
      √(A * (8 * Real.pi * A / vol T)) * (‖T.ω₁‖ + ‖T.ω₂‖) := by field_simp
  rw [h3]
  linarith

end ground

end FlatShift

/-- **The two magnetic translations.** -/
theorem exists_flatLoops {R : RefSurface} (T : FlatTorus R) (A : ℝ) : ∃ C L₀ : ℝ, 0 < C ∧
    ∀ M : MagLine R A, L₀ ≤ M.L → M.h = T.h → ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (W : FockRep M.Space F),
      ∃ (S : Fin 2 → F ≃ₗᵢ[ℂ] F) (τ : Fin 2 → R.X ≃ R.X) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
        (∀ i x, M.dist.r x (τ i x) ≤ C / M.L) ∧
        (∀ i N (w : ℂ) (D : R.X →₀ ℕ) (ψ : F), ψ ∈ M.ground W (T.form w) D N ↔
          S i ψ ∈ M.ground W (T.form w) (D.mapDomain (τ i)) N) ∧
        ∀ N, ∀ ψ ∈ W.sector N, S 0 (S 1 ψ) = exp (2 * Real.pi * I * (σ * N / M.L ^ 2 : ℝ)) • S 1 (S 0 ψ) := by
  refine ⟨√(A * (8 * Real.pi * A / FlatShift.vol T)) * (‖T.ω₁‖ + ‖T.ω₂‖) + 1, 0, by positivity,
    fun M _ hM F _ _ _ W => ?_⟩
  obtain ⟨ε, hε⟩ := FlatShift.exists_fr hM
  choose V hV using fun i => FlatShift.exists_mag hM hε (FlatShift.quant_cc (T := T) (M := M) i)
  choose S hS using fun i => W.exists_lift (V i)
  exact ⟨S, fun i => (T.shift (FlatShift.cc T M i)).toEquiv, 1, Or.inl rfl,
    fun i x => FlatShift.dist_shift_le hM i x,
    fun i N w D ψ => FlatShift.mag_ground_iff hM hε (FlatShift.quant_cc i) (hV i) W (hS i) w D N ψ,
    fun N ψ hψ => FlatShift.lift_comm hM hε (hV 0) (hV 1) W (hS 0) (hS 1) hψ⟩

end LaughlinBerry
