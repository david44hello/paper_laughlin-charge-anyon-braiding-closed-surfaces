-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.FlatTorus
public import LaughlinBerry.TorusPoisson
public import LaughlinBerry.FlatShift
public import LaughlinSurface.GeomDist
public import LaughlinSurface.FamilyGeom

@[expose] public section

/-!
# The path from the flat metric to a given metric

The holomorphic line stays fixed. The area forms are interpolated linearly and the weights geometrically, so
the curvature is the physical area form on the whole path. The geometry is bounded on the path, with a
constant that depends only on the surface and on the bound for the given metric.

Outline.
* `FlatPath.exists_chart`: the discs of a fixed small radius in the plane give holomorphic charts.
* `FlatPath.pull`: the density of a metric in the coordinate of the plane. It is smooth and periodic, and its
  integral over the period parallelogram is the area (`area_univ`).
* `FlatPath.exists_pot`: by the Poisson equation there is a function `U` on the surface with `½ ΔU` equal to
  `L²` times the difference of the two densities. The weight at the point `s` is `w exp (-(1 - s) U)`.
* `FlatPath.exists_grad_bound`: the gradient of `pull` is bounded by the geometry (Cauchy's estimate for the
  change of coordinate). Hence the Gauss curvature is bounded on the path (`gauss_mix`).
* `FlatPath.exists_geom`: bounded geometry on the path, in the flat charts.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace Laplacian
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

/-- A continuous path of metrics on the surface and on one holomorphic line; every point of the path is a
magnetic line. -/
structure MetricPath (R : RefSurface) (A : ℝ) where
  E : HolLine R.X
  j : R.X → E.ι
  j_mem : ∀ x, x ∈ (E.chart (j x)).source
  j_meas : ∀ i, MeasurableSet (j ⁻¹' {i})
  j_fin : (Set.range j).Finite
  w : unitInterval → E.HermWeight
  h : unitInterval → SurfMetric R.X
  area : unitInterval → Measure R.X
  isArea : ∀ s, (h s).IsArea (area s)
  area_eq : ∀ s, (area s).real univ = 2 * Real.pi
  geom : ∀ s, BoundedGeom A (h s) (area s)
  cmp : ∀ s χ, HolChart χ → ∀ z ∈ χ.target,
    R.h.dens χ z ≤ A * (h s).dens χ z ∧ (h s).dens χ z ≤ A * R.h.dens χ z
  L : ℝ
  L_pos : 0 < L
  curv : ∀ s, (w s).CurvIn ((h s).scale (L ^ 2) (pow_pos L_pos 2)) 1 1
  w_cont : ∀ i, ContinuousOn (fun q : unitInterval × ℂ => (w q.1).w i ((E.chart i).symm q.2))
    (univ ×ˢ (E.chart i).target)
  h_cont : ∀ χ, HolChart χ → ContinuousOn (fun q : unitInterval × ℂ => (h q.1).dens χ q.2) (univ ×ˢ χ.target)

/-- The magnetic line at the point `s` of the path. -/
def MetricPath.line {R : RefSurface} {A : ℝ} (p : MetricPath R A) (s : unitInterval) : MagLine R A where
  E := p.E
  w := p.w s
  ν := ENNReal.ofReal (p.L ^ 2 / (2 * Real.pi)) • p.area s
  j := p.j
  j_mem := p.j_mem
  j_meas := p.j_meas
  j_fin := p.j_fin
  h := p.h s
  area := p.area s
  isArea := p.isArea s
  area_eq := p.area_eq s
  geom := p.geom s
  cmp := p.cmp s
  L := p.L
  L_pos := p.L_pos
  curv := p.curv s
  ν_eq := rfl

namespace FlatPath

open FlatShift (vol vol_pos isOpen_dom proj_analyticAt exists_inv)

/-! ### Flat charts -/

section cover

variable {R : RefSurface} (T : FlatTorus R)

/-- The projection of the plane is an open map. -/
lemma isOpenMap_proj : IsOpenMap T.π := by
  rw [isOpenMap_iff_nhds_le]
  intro z U hU
  set χ := chartAt ℂ (T.π z)
  have hχ : HolChart χ := holChart_chartAt _
  have hz : T.π z ∈ χ.source := mem_chart_source ℂ _
  obtain ⟨κ, h1, h2, h3⟩ := exists_inv T hχ hz
  have h4 : ∀ᶠ y in 𝓝 (χ (T.π z)), T.π (κ y) ∈ U := by
    have h5 := h1.continuousAt
    rw [ContinuousAt, h2] at h5
    exact h5.eventually hU
  have h5 := (χ.continuousAt hz).eventually (h3.and h4)
  filter_upwards [h5, χ.open_source.mem_nhds hz] with x hx hxs
  have h6 := hx.2
  rwa [hx.1.2, χ.left_inv hxs] at h6

lemma per_shift {z z' : ℂ} (h : T.π z = T.π z') (ζ : ℂ) : T.π (ζ + (z' - z)) = T.π ζ := by
  obtain ⟨m, n, rfl⟩ := (T.fib z z').1 h
  symm
  exact (T.fib _ _).2 ⟨m, n, by ring⟩

/-- The projection is injective on all discs of a small radius. -/
lemma exists_inj : ∃ r : ℝ, 0 < r ∧ ∀ z₀, InjOn T.π (Metric.ball z₀ r) := by
  have hV := vol_pos T
  set V := vol T with hVdef
  set S := ‖T.ω₁‖ + ‖T.ω₂‖ + 1 with hS
  have hS0 : 0 < S := by positivity
  refine ⟨V / (2 * S), by positivity, fun z₀ z hz z' hz' h => ?_⟩
  obtain ⟨m, n, he⟩ := (T.fib z z').1 h
  have h1 : ‖z' - z‖ < V / S := by
    have h2 := mem_ball_iff_norm.1 hz
    have h3 := mem_ball_iff_norm.1 hz'
    have h4 : z' - z = (z' - z₀) - (z - z₀) := by ring
    rw [h4]
    refine (norm_sub_le _ _).trans_lt ?_
    have h5 : V / S = V / (2 * S) + V / (2 * S) := by field_simp; ring
    linarith
  have key (a : ℂ) (ha : ‖a‖ ≤ S) (l : ℤ) (hl : (conj a * (z' - z)).im = l * V) : l = 0 := by
    have h2 : |(l : ℝ)| * V < 1 * V := by
      calc |(l : ℝ)| * V = |(conj a * (z' - z)).im| := by rw [hl, abs_mul, abs_of_pos hV]
        _ ≤ ‖conj a * (z' - z)‖ := abs_im_le_norm _
        _ = ‖a‖ * ‖z' - z‖ := by rw [norm_mul, norm_conj]
        _ ≤ S * ‖z' - z‖ := by gcongr
        _ < S * (V / S) := by gcongr
        _ = 1 * V := by field_simp
    have h3 : |(l : ℝ)| < 1 := lt_of_mul_lt_mul_right h2 hV.le
    have h4 : |l| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 h4
  have hd : z' - z = m * T.ω₁ + n * T.ω₂ := by rw [he]; ring
  have hn : n = 0 := by
    refine key T.ω₁ (by rw [hS]; linarith [norm_nonneg T.ω₂]) n ?_
    rw [hd, hVdef, vol]
    simp
    ring
  have hm : -m = 0 := by
    refine key T.ω₂ (by rw [hS]; linarith [norm_nonneg T.ω₁]) (-m) ?_
    rw [hd, hVdef, vol]
    simp
    ring
  rw [neg_eq_zero] at hm
  rw [he, hm, hn]
  simp

/-- The inverse of the projection on a disc on which it is injective. -/
def disc (z₀ : ℂ) (r : ℝ) (hr : InjOn T.π (Metric.ball z₀ r)) : OpenPartialHomeomorph R.X ℂ :=
  (OpenPartialHomeomorph.ofContinuousOpen (hr.toPartialEquiv T.π (Metric.ball z₀ r))
    T.cont.continuousOn (isOpenMap_proj T) Metric.isOpen_ball).symm

variable {T} {z₀ : ℂ} {r : ℝ} (hr : InjOn T.π (Metric.ball z₀ r))

lemma disc_target : (disc T z₀ r hr).target = Metric.ball z₀ r := rfl

lemma disc_symm (z : ℂ) : (disc T z₀ r hr).symm z = T.π z := rfl

lemma disc_hol : HolChart (disc T z₀ r hr) := by
  set F := disc T z₀ r hr with hF
  have keyA {e : OpenPartialHomeomorph R.X ℂ} (he : HolChart e) {S : Set ℂ}
      (hS : ∀ y ∈ S, T.π y ∈ e.source) : ContDiffOn ℂ ω (fun y => e (T.π y)) S := fun y hy =>
    (proj_analyticAt T he (hS y hy)).contDiffAt.contDiffWithinAt
  have keyB {e : OpenPartialHomeomorph R.X ℂ} (he : HolChart e) {S : Set ℂ}
      (hS : ∀ y ∈ S, y ∈ e.target ∧ e.symm y ∈ F.source) :
      ContDiffOn ℂ ω (fun y => F (e.symm y)) S := fun y hy => by
    obtain ⟨h1, h2⟩ := hS y hy
    have h3 : F (e.symm y) ∈ Metric.ball z₀ r := F.map_source h2
    have h4 : T.π (F (e.symm y)) = e.symm y := F.left_inv h2
    have h5 : T.π (F (e.symm y)) ∈ e.source := by rw [h4]; exact e.map_target h1
    obtain ⟨κ, h6, h7, h8⟩ := exists_inv T he h5
    rw [h4, e.right_inv h1] at h6 h7 h8
    have h9 : ∀ᶠ y' in 𝓝 y, κ y' ∈ Metric.ball z₀ r :=
      h6.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (by rw [h7]; exact h3))
    refine (h6.congr ?_).contDiffAt.contDiffWithinAt
    filter_upwards [h8, h9] with y' h10 h11
    rw [← h10.2]
    exact (F.right_inv (x := κ y') h11).symm
  rw [HolChart, IsManifold.maximalAtlas, mem_maximalAtlas_iff]
  intro e he
  have he' : HolChart e := (contDiffGroupoid ω 𝓘(ℂ)).subset_maximalAtlas he
  constructor <;> rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] <;>
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, preimage_id, range_id, inter_univ]
  · constructor
    · refine keyA he' (S := (F.symm.trans e).source) fun y hy => ?_
      rw [OpenPartialHomeomorph.trans_source, mem_inter_iff] at hy
      exact hy.2
    · refine keyB he' (S := (F.symm.trans e).target) fun y hy => ?_
      rw [OpenPartialHomeomorph.trans_target, mem_inter_iff] at hy
      exact hy
  · constructor
    · refine keyB he' (S := (e.symm.trans F).source) fun y hy => ?_
      rw [OpenPartialHomeomorph.trans_source, mem_inter_iff] at hy
      exact hy
    · refine keyA he' (S := (e.symm.trans F).target) fun y hy => ?_
      rw [OpenPartialHomeomorph.trans_target, mem_inter_iff] at hy
      exact hy.2

/-- A flat disc of radius `4ρ`, in the coordinate `(z - z₀) / ρ`. -/
lemma exists_chart {ρ : ℝ} (hρ : 0 < ρ) (hr : InjOn T.π (Metric.ball z₀ (4 * ρ))) :
    ∃ χ : OpenPartialHomeomorph R.X ℂ, HolChart χ ∧ χ.target = Metric.ball 0 4 ∧
      ∀ w, χ.symm w = T.π (ρ * w + z₀) := by
  refine ⟨(disc T z₀ (4 * ρ) hr).transHomeomorph (affineHomeo z₀ ρ hρ), ?_, ?_, fun w => rfl⟩
  · refine (disc_hol hr).transHomeomorph _ ?_ ?_
    · exact contDiff_const.mul (contDiff_id.sub contDiff_const)
    · exact (contDiff_const.mul contDiff_id).add contDiff_const
  · ext w
    change ρ * w + z₀ ∈ Metric.ball z₀ (4 * ρ) ↔ _
    rw [mem_ball_iff_norm, add_sub_cancel_right, norm_mul, norm_real, Real.norm_of_nonneg hρ.le,
      mem_ball_zero_iff, mul_comm, mul_lt_mul_iff_left₀ hρ]

end cover

/-! ### Metrics and functions in the coordinate of the plane -/

section pull

variable {R : RefSurface} (T : FlatTorus R) (h : SurfMetric R.X)

/-- The density of a metric in the coordinate of the plane. -/
def pull (z : ℂ) : ℝ := h.dens (chartAt ℂ (T.π z)) (chartAt ℂ (T.π z) (T.π z)) *
  ‖deriv (fun ζ => chartAt ℂ (T.π z) (T.π ζ)) z‖ ^ 2

variable {T h} {χ : OpenPartialHomeomorph R.X ℂ} {z : ℂ}

lemma pull_eq (hχ : HolChart χ) (hz : T.π z ∈ χ.source) :
    pull T h z = h.dens χ (χ (T.π z)) * ‖deriv (fun ζ => χ (T.π ζ)) z‖ ^ 2 := by
  set c := chartAt ℂ (T.π z) with hc
  have hcm : T.π z ∈ c.source := mem_chart_source ℂ _
  have hch : HolChart c := holChart_chartAt _
  have h1 := h.change c χ hch hχ (T.π z) ⟨hcm, hz⟩
  have h2 : deriv (fun ζ => χ (T.π ζ)) z =
      deriv (fun y => χ (c.symm y)) (c (T.π z)) * deriv (fun ζ => c (T.π ζ)) z := by
    have h3 : (fun ζ => χ (T.π ζ)) =ᶠ[𝓝 z] fun ζ => (fun y => χ (c.symm y)) (c (T.π ζ)) := by
      filter_upwards [(isOpen_dom (T := T) (χ := c)).mem_nhds hcm] with ζ hζ
      simp only [c.left_inv hζ]
    rw [h3.deriv_eq]
    exact deriv_comp (h₂ := fun y => χ (c.symm y)) (h := fun ζ => c (T.π ζ)) z
      (trans_analyticAt hch hχ hcm hz).differentiableAt (proj_analyticAt T hch hcm).differentiableAt
  rw [pull, ← hc, h1, h2, norm_mul]
  ring

lemma deriv_ne (hχ : HolChart χ) (hz : T.π z ∈ χ.source) :
    0 < ‖deriv (fun ζ => χ (T.π ζ)) z‖ ^ 2 := by
  have := norm_pos_iff.2 (T.hol χ hχ z hz).2
  positivity

lemma pull_pos : 0 < pull T h z :=
  mul_pos (h.pos _ (holChart_chartAt _) _ ((chartAt ℂ (T.π z)).map_source (mem_chart_source ℂ _)))
    (deriv_ne (holChart_chartAt _) (mem_chart_source ℂ _))

lemma pull_flat : pull T T.h z = 2 * Real.pi / vol T :=
  FlatShift.dens_eq T (holChart_chartAt _) (mem_chart_source ℂ _)

lemma pull_per {z' : ℂ} (hz : T.π z = T.π z') : pull T h z = pull T h z' := by
  rw [pull_eq (T := T) (h := h) (holChart_chartAt (T.π z)) (mem_chart_source ℂ _),
    pull_eq (T := T) (h := h) (z := z') (holChart_chartAt (T.π z)) (hz ▸ mem_chart_source ℂ _), hz]
  congr 3
  have h1 : (fun ζ => chartAt ℂ (T.π z') (T.π ζ)) =
      fun ζ => (fun ξ => chartAt ℂ (T.π z') (T.π ξ)) (ζ + (z' - z)) := by
    funext ζ
    simp only [per_shift T hz]
  conv_lhs => rw [h1]
  rw [deriv_comp_add_const (fun ξ => chartAt ℂ (T.π z') (T.π ξ)), add_sub_cancel]

lemma pull_contDiff : ContDiff ℝ ∞ (pull T h) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  set c := chartAt ℂ (T.π z) with hc
  have hcm : T.π z ∈ c.source := mem_chart_source ℂ _
  have hch : HolChart c := holChart_chartAt _
  have h1 := proj_analyticAt T hch hcm
  have h2 : ContDiffAt ℝ ∞ (fun ζ => h.dens c (c (T.π ζ)) * ‖deriv (fun ξ => c (T.π ξ)) ζ‖ ^ 2) z := by
    refine ContDiffAt.mul ?_ ?_
    · exact ContDiffAt.comp (g := h.dens c) (f := fun ζ => c (T.π ζ)) z
        (h.contDiffAt hch (c.map_source hcm)) ((h1.contDiffAt (n := ∞)).restrict_scalars ℝ)
    · exact ((h1.deriv.contDiffAt (n := ∞)).restrict_scalars ℝ).norm_sq ℂ
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_dom (T := T) (χ := c)).mem_nhds hcm] with ζ hζ using pull_eq hch hζ

/-- The density in a flat chart. -/
lemma dens_flat {ρ : ℝ} (hρ : 0 < ρ) {z₀ : ℂ} (hχ : HolChart χ) (ht : χ.target = Metric.ball 0 4)
    (hs : ∀ w, χ.symm w = T.π (ρ * w + z₀)) {w : ℂ} (hw : w ∈ Metric.ball 0 4) :
    h.dens χ w = ρ ^ 2 * pull T h (ρ * w + z₀) := by
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hwt : w ∈ χ.target := by rw [ht]; exact hw
  have h1 : T.π (ρ * w + z₀) ∈ χ.source := by rw [← hs]; exact χ.map_target hwt
  have h2 : χ (T.π (ρ * w + z₀)) = w := by rw [← hs]; exact χ.right_inv hwt
  have h3 : (fun ζ => χ (T.π ζ)) =ᶠ[𝓝 (ρ * w + z₀)] fun ζ => (ζ - z₀) / ρ := by
    have h4 : ContinuousAt (fun ζ : ℂ => (ζ - z₀) / ρ) (ρ * w + z₀) := by fun_prop
    have h5 : (ρ * w + z₀ - z₀) / ρ = w := by field_simp; ring
    filter_upwards [h4.preimage_mem_nhds (by rw [h5]; exact Metric.isOpen_ball.mem_nhds hw)] with ζ hζ
    have h6 : ρ * ((ζ - z₀) / ρ) + z₀ = ζ := by field_simp; ring
    have h7 := χ.right_inv (x := (ζ - z₀) / ρ) (by rw [ht]; exact hζ)
    rwa [hs, h6] at h7
  have h4 : deriv (fun ζ : ℂ => (ζ - z₀) / ρ) (ρ * w + z₀) = 1 / ρ := by
    simp
  rw [pull_eq hχ h1, h2, h3.deriv_eq, h4, norm_div, norm_one, norm_real, Real.norm_of_nonneg hρ.le]
  field_simp

/-- A function on the plane that is invariant under the lattice is a function on the surface. -/
lemma exists_descend {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hp : ∀ z z', T.π z = T.π z' → u z = u z') :
    ∃ U : R.X → ℝ, SmoothFun U ∧ ∀ z, U (T.π z) = u z := by
  have h1 (z : ℂ) : u (Function.surjInv T.surj (T.π z)) = u z := hp _ _ (Function.surjInv_eq T.surj _)
  refine ⟨fun x => u (Function.surjInv T.surj x), smoothFun_of_local fun x => ?_, h1⟩
  obtain ⟨z₀, rfl⟩ := T.surj x
  obtain ⟨r, hr0, hr⟩ := exists_inj T
  obtain ⟨χ, hχ, ht, hs⟩ := exists_chart (T := T) (z₀ := z₀) (ρ := r / 4) (by positivity)
    (by rw [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]; exact hr z₀)
  have h2 : (0 : ℂ) ∈ χ.target := by rw [ht]; exact Metric.mem_ball_self (by norm_num)
  have h3 : χ.symm 0 = T.π z₀ := by rw [hs, mul_zero, zero_add]
  refine ⟨χ, hχ, by rw [← h3]; exact χ.map_target h2, ?_⟩
  simp only [hs, h1]
  exact hu.contDiffAt.comp _ (by fun_prop)

/-- The Laplacian in the coordinate of the plane and in a chart. -/
lemma laplacian_pull {U : R.X → ℝ} (hU : SmoothFun U) (hχ : HolChart χ) (hz : T.π z ∈ χ.source) :
    Δ (fun ζ => U (T.π ζ)) z =
      Δ (fun ζ => U (χ.symm ζ)) (χ (T.π z)) * ‖deriv (fun ζ => χ (T.π ζ)) z‖ ^ 2 := by
  have h1 : (fun ζ => U (T.π ζ)) =ᶠ[𝓝 z] fun ζ => (fun y => U (χ.symm y)) (χ (T.π ζ)) := by
    filter_upwards [(isOpen_dom (T := T) (χ := χ)).mem_nhds hz] with ζ hζ
    simp only [χ.left_inv hζ]
  rw [(InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds,
    laplacian_comp_hol (f := fun y => U (χ.symm y)) (φ := fun ζ => χ (T.π ζ))
      ((hU.contDiffAt hχ (χ.map_source hz)).of_le (by simp)) (proj_analyticAt T hχ hz)]

end pull

/-! ### The area as an integral over the period parallelogram -/

section area

variable {R : RefSurface} (T : FlatTorus R)

/-- The coordinates with respect to the lattice. -/
def lat : ℂ →L[ℝ] ℂ := reCLM.smulRight T.ω₁ + imCLM.smulRight T.ω₂

lemma lat_apply (ζ : ℂ) : lat T ζ = ζ.re * T.ω₁ + ζ.im * T.ω₂ := by
  simp [lat]

/-- The unit square. -/
def square : Set ℂ := {ζ | ζ.re ∈ Ico (0 : ℝ) 1 ∧ ζ.im ∈ Ico (0 : ℝ) 1}

lemma square_meas : MeasurableSet square :=
  (measurableSet_Ico.preimage measurable_re).inter (measurableSet_Ico.preimage measurable_im)

lemma lat_coord (a b : ℝ) : (conj T.ω₁ * (a * T.ω₁ + b * T.ω₂)).im = b * vol T ∧
    (conj T.ω₂ * (a * T.ω₁ + b * T.ω₂)).im = -(a * vol T) := by
  constructor <;> simp [vol] <;> ring

lemma lat_indep {a b : ℝ} (h : (a : ℂ) * T.ω₁ + b * T.ω₂ = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨h1, h2⟩ := lat_coord T a b
  rw [h, mul_zero, zero_im] at h1 h2
  have hV := (vol_pos T).ne'
  constructor
  · simpa [hV] using h2
  · simpa [hV] using h1

lemma linearIndependent : LinearIndependent ℝ ![T.ω₁, T.ω₂] := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  exact lat_indep T (by simpa [real_smul] using h)

lemma lat_surj (z : ℂ) : ∃ a b : ℝ, z = a * T.ω₁ + b * T.ω₂ := by
  have hV := (vol_pos T).ne'
  refine ⟨(conj z * T.ω₂).im / vol T, (conj T.ω₁ * z).im / vol T, ?_⟩
  have hV' : (vol T : ℂ) ≠ 0 := by exact_mod_cast hV
  have h1 : (vol T : ℂ) * z = (conj z * T.ω₂).im * T.ω₁ + (conj T.ω₁ * z).im * T.ω₂ := by
    apply Complex.ext <;> simp [vol] <;> ring
  rw [ofReal_div, ofReal_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hV',
    mul_comm]
  exact h1

lemma square_inj : InjOn (fun ζ => T.π (lat T ζ)) square := by
  intro ζ hζ ζ' hζ' h
  obtain ⟨m, n, he⟩ := (T.fib _ _).1 h
  rw [lat_apply, lat_apply] at he
  have h1 : ((ζ'.re - ζ.re - m : ℝ) : ℂ) * T.ω₁ + ((ζ'.im - ζ.im - n : ℝ) : ℂ) * T.ω₂ = 0 := by
    push_cast
    linear_combination he
  obtain ⟨h2, h3⟩ := lat_indep T h1
  have key {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1) (l : ℤ)
      (hl : b - a - l = 0) : a = b := by
    have h4 : (l : ℝ) < 1 := by linarith [ha.1, hb.2]
    have h5 : (-1 : ℝ) < l := by linarith [ha.2, hb.1]
    have h6 : l < 1 := by exact_mod_cast h4
    have h7 : -1 < l := by exact_mod_cast h5
    have h8 : l = 0 := by omega
    rw [h8] at hl
    push_cast at hl
    linarith
  exact Complex.ext (key hζ.1 hζ'.1 m h2) (key hζ.2 hζ'.2 n h3)

lemma square_surj (x : R.X) : ∃ ζ ∈ square, T.π (lat T ζ) = x := by
  obtain ⟨z, rfl⟩ := T.surj x
  obtain ⟨a, b, rfl⟩ := lat_surj T z
  refine ⟨⟨Int.fract a, Int.fract b⟩, ⟨⟨Int.fract_nonneg a, Int.fract_lt_one a⟩,
    ⟨Int.fract_nonneg b, Int.fract_lt_one b⟩⟩, ?_⟩
  refine (T.fib _ _).2 ⟨⌊a⌋, ⌊b⌋, ?_⟩
  rw [lat_apply]
  have h1 : (a : ℂ) = Int.fract a + ⌊a⌋ := by exact_mod_cast (Int.fract_add_floor a).symm
  have h2 : (b : ℂ) = Int.fract b + ⌊b⌋ := by exact_mod_cast (Int.fract_add_floor b).symm
  simp only
  linear_combination T.ω₁ * h1 + T.ω₂ * h2

lemma det_eq (S : ℂ →L[ℝ] ℂ) : S.det = (conj (S 1) * S I).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, coe_basisOneI]
  ring

variable {T} {h : SurfMetric R.X}

lemma pull_lat_cont : Continuous fun ζ => pull T h (lat T ζ) * vol T :=
  ((pull_contDiff (T := T) (h := h)).continuous.comp (lat T).continuous).mul continuous_const

/-- The area measure is the image of a measure on the unit square. -/
lemma area_eq_map {μ : Measure R.X} (hμ : h.IsArea μ) :
    ((volume.restrict square).withDensity
      fun ζ => ENNReal.ofReal (pull T h (lat T ζ) * vol T)).map (fun ζ => T.π (lat T ζ)) = μ := by
  have hm : Measurable fun ζ => T.π (lat T ζ) := (T.cont.comp (lat T).continuous).measurable
  refine FlatShift.area_unique (h := h) (fun c hc => ?_) hμ
  set ν := ((volume.restrict square).withDensity
    fun ζ => ENNReal.ofReal (pull T h (lat T ζ) * vol T)).map (fun ζ => T.π (lat T ζ)) with hν
  have hsm : MeasurableSet c.source := c.open_source.measurableSet
  have hcm : AEMeasurable c (ν.restrict c.source) := c.continuousOn.aemeasurable hsm
  ext S hS
  set B := c.source ∩ c ⁻¹' S with hB
  have hBm : MeasurableSet B := by
    have h1 : Measurable (c.source.domRestrict c) := c.continuousOn.domRestrict.measurable
    have h2 : B = Subtype.val '' (c.source.domRestrict c ⁻¹' S) := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
      · rintro ⟨⟨x, hx⟩, hx', rfl⟩
        exact ⟨hx, hx'⟩
    rw [h2]
    exact hsm.subtype_image (h1 hS)
  set Q := (fun ζ => T.π (lat T ζ)) ⁻¹' B ∩ square with hQ
  have hQm : MeasurableSet Q := (hm hBm).inter square_meas
  have himg : (fun ζ => c (T.π (lat T ζ))) '' Q = S ∩ c.target := by
    ext y
    constructor
    · rintro ⟨ζ, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1.2, c.map_source h1.1⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨ζ, h3, h4⟩ := square_surj T (c.symm y)
      refine ⟨ζ, ⟨?_, h3⟩, ?_⟩
      · change T.π (lat T ζ) ∈ B
        rw [h4]
        exact ⟨c.map_target h2, by rw [mem_preimage, c.right_inv h2]; exact h1⟩
      · simp only [h4, c.right_inv h2]
  have hinj : InjOn (fun ζ => c (T.π (lat T ζ))) Q := fun ζ hζ ζ' hζ' he =>
    square_inj T hζ.2 hζ'.2 (c.injOn hζ.1.1 hζ'.1.1 he)
  have hder : ∀ ζ ∈ Q, HasFDerivWithinAt (fun ζ => c (T.π (lat T ζ)))
      (((fderiv ℂ (fun z => c (T.π z)) (lat T ζ)).restrictScalars ℝ).comp (lat T)) Q ζ := fun ζ hζ =>
    (((proj_analyticAt T hc hζ.1.1).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp ζ
      (lat T).hasFDerivAt).hasFDerivWithinAt
  rw [Measure.map_apply_of_aemeasurable hcm hS, Measure.restrict_apply' hsm, inter_comm, ← hB, hν,
    Measure.map_apply hm hBm, withDensity_apply _ (hm hBm), Measure.restrict_restrict (hm hBm), ← hQ,
    withDensity_apply _ hS, Measure.restrict_restrict hS, ← himg,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hQm hder hinj]
  refine setLIntegral_congr_fun hQm fun ζ hζ => ?_
  have h1 : (((fderiv ℂ (fun z => c (T.π z)) (lat T ζ)).restrictScalars ℝ).comp (lat T)).det =
      ‖deriv (fun z => c (T.π z)) (lat T ζ)‖ ^ 2 * vol T := by
    rw [det_eq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      fderiv_eq_smul_deriv, lat_apply, one_re, one_im, I_re, I_im, ofReal_zero, ofReal_one, zero_mul,
      one_mul, add_zero, zero_add, smul_eq_mul, map_mul]
    rw [← normSq_eq_norm_sq, vol]
    set d := deriv (fun z => c (T.π z)) (ζ.re * T.ω₁ + ζ.im * T.ω₂)
    have h2 : conj T.ω₁ * conj d * (T.ω₂ * d) = (normSq d : ℂ) * (conj T.ω₁ * T.ω₂) := by
      rw [normSq_eq_conj_mul_self]; ring
    rw [h2, im_ofReal_mul]
  rw [h1, abs_of_nonneg (mul_nonneg (sq_nonneg _) (vol_pos T).le), pull_eq hc hζ.1.1,
    ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (vol_pos T).le)]
  congr 1
  ring

/-- The area is the integral over the unit square of the lattice coordinates. -/
lemma area_univ {μ : Measure R.X} (hμ : h.IsArea μ) :
    ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, pull T h (q.1 * T.ω₁ + q.2 * T.ω₂) =
      μ.real univ / vol T := by
  have h1 : μ.real univ = ∫ ζ in square, pull T h (lat T ζ) * vol T := by
    have h2 := area_eq_map (T := T) hμ
    have hm : Measurable fun ζ => T.π (lat T ζ) := (T.cont.comp (lat T).continuous).measurable
    rw [measureReal_def, ← h2, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, integral_eq_lintegral_of_nonneg_ae]
    · exact Filter.Eventually.of_forall fun ζ => mul_nonneg pull_pos.le (vol_pos T).le
    · exact pull_lat_cont.aestronglyMeasurable
  have h3 : ∫ ζ in square, pull T h (lat T ζ) =
      ∫ q in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, pull T h (q.1 * T.ω₁ + q.2 * T.ω₂) := by
    have h4 := volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      measurableEquivRealProd.measurableEmbedding
      (fun q : ℝ × ℝ => pull T h (q.1 * T.ω₁ + q.2 * T.ω₂)) (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)
    rw [← h4]
    simp only [measurableEquivRealProd_apply, lat_apply]
    rfl
  have h5 : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
    rw [Measure.volume_eq_prod]
    exact (Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc).symm
  rw [setIntegral_congr_set h5, ← h3, h1, integral_mul_const, mul_div_cancel_right₀ _ (vol_pos T).ne']

end area

/-! ### The potential, the metrics and the weights of the path -/

section path

variable {R : RefSurface} (T : FlatTorus R)

/-- The difference of the area forms of the flat metric and of a metric of the same area is the Laplacian of
a smooth function. -/
lemma exists_pot {h : SurfMetric R.X} {μ : Measure R.X} (hμ : h.IsArea μ)
    (hμ2 : μ.real univ = 2 * Real.pi) (t : ℝ) : ∃ U : R.X → ℝ, SmoothFun U ∧
      ∀ χ, HolChart χ → ∀ w ∈ χ.target, (1 / 2) * Δ (fun ζ => U (χ.symm ζ)) w =
        t * (T.h.dens χ w - h.dens χ w) := by
  have hV := (vol_pos T).ne'
  have hc : Continuous fun q : ℝ × ℝ => pull T h (q.1 * T.ω₁ + q.2 * T.ω₂) :=
    (pull_contDiff (T := T) (h := h)).continuous.comp (by fun_prop)
  obtain ⟨u, hu, hu1, hu2, hu3⟩ := exists_poisson (linearIndependent T)
    (f := fun z => 2 * t * (2 * Real.pi / vol T - pull T h z))
    (contDiff_const.mul (contDiff_const.sub pull_contDiff))
    (fun z => by
      have h1 : T.π (z + T.ω₁) = T.π z := ((T.fib _ _).2 ⟨1, 0, by push_cast; ring⟩).symm
      simp only [pull_per (T := T) (h := h) h1])
    (fun z => by
      have h1 : T.π (z + T.ω₂) = T.π z := ((T.fib _ _).2 ⟨0, 1, by push_cast; ring⟩).symm
      simp only [pull_per (T := T) (h := h) h1])
    (by
      have h1 : IntegrableOn (fun q : ℝ × ℝ => pull T h (q.1 * T.ω₁ + q.2 * T.ω₂))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
        hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [integral_const_mul, integral_sub (integrableOn_const
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne) h1, area_univ hμ, hμ2, setIntegral_const]
      have h2 : (volume : Measure (ℝ × ℝ)).real (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1 := by
        rw [Measure.volume_eq_prod, measureReal_prod_prod]
        simp
      rw [h2]
      simp)
  have hper (z z' : ℂ) (hz : T.π z = T.π z') : u z = u z' := by
    obtain ⟨m, n, rfl⟩ := (T.fib z z').1 hz
    have key (p : ℂ) (hp : ∀ z, u (z + p) = u z) (z : ℂ) (m : ℤ) : u (z + m * p) = u z := by
      have h1 : Function.Periodic u p := hp
      exact h1.int_mul m z
    rw [key _ hu2, key _ hu1]
  obtain ⟨U, hU, hU2⟩ := exists_descend hu hper
  refine ⟨U, hU, fun χ hχ w hw => ?_⟩
  obtain ⟨z, hz⟩ := T.surj (χ.symm w)
  have hzs : T.π z ∈ χ.source := by rw [hz]; exact χ.map_target hw
  have hzw : χ (T.π z) = w := by rw [hz, χ.right_inv hw]
  have h1 := laplacian_pull hU hχ hzs
  simp only [hU2] at h1
  rw [hu3, ← pull_flat (T := T) (z := z), pull_eq hχ hzs, pull_eq hχ hzs, hzw] at h1
  refine mul_right_cancel₀ (deriv_ne hχ hzs).ne' ?_
  linear_combination (-1 / 2) * h1

variable {T}

/-- The linear interpolation of two metrics. -/
def mix (h₀ h₁ : SurfMetric R.X) (s : unitInterval) : SurfMetric R.X where
  dens χ z := (1 - s) * h₀.dens χ z + s * h₁.dens χ z
  pos χ hχ z hz := by
    have h1 := h₀.pos χ hχ z hz
    have h2 := h₁.pos χ hχ z hz
    have h3 := s.2.1
    have h4 := s.2.2
    rcases h3.eq_or_lt with h5 | h5
    · rw [← h5]; linarith
    · have := mul_pos h5 h2
      have := mul_nonneg (sub_nonneg.2 h4) h1.le
      linarith
  smooth χ hχ := (contDiffOn_const.mul (h₀.smooth χ hχ)).add (contDiffOn_const.mul (h₁.smooth χ hχ))
  change χ χ' hχ hχ' x hx := by rw [h₀.change χ χ' hχ hχ' x hx, h₁.change χ χ' hχ hχ' x hx]; ring

/-- The linear interpolation of two measures. -/
def mixArea (μ₀ μ₁ : Measure R.X) (s : unitInterval) : Measure R.X :=
  ENNReal.ofReal (1 - s) • μ₀ + ENNReal.ofReal s • μ₁

lemma mix_dens (h₀ h₁ : SurfMetric R.X) (s : unitInterval) (χ : OpenPartialHomeomorph R.X ℂ) (z : ℂ) :
    (mix h₀ h₁ s).dens χ z = (1 - s) * h₀.dens χ z + s * h₁.dens χ z := rfl

lemma mix_zero (h₀ h₁ : SurfMetric R.X) : mix h₀ h₁ 0 = h₀ := by
  obtain ⟨d, _, _, _⟩ := h₀
  simp [mix]

lemma mixArea_one (μ₀ μ₁ : Measure R.X) : mixArea μ₀ μ₁ 1 = μ₁ := by
  simp [mixArea]

lemma mix_isArea {h₀ h₁ : SurfMetric R.X} {μ₀ μ₁ : Measure R.X} (hμ₀ : h₀.IsArea μ₀) (hμ₁ : h₁.IsArea μ₁)
    (s : unitInterval) : (mix h₀ h₁ s).IsArea (mixArea μ₀ μ₁ s) := by
  intro χ hχ
  have hm (μ : Measure R.X) : AEMeasurable χ (μ.restrict χ.source) :=
    χ.continuousOn.aemeasurable χ.open_source.measurableSet
  have ht : MeasurableSet χ.target := χ.open_target.measurableSet
  have hd (h : SurfMetric R.X) : AEMeasurable (fun z => ENNReal.ofReal (h.dens χ z))
      (volume.restrict χ.target) := ((h.smooth χ hχ).continuousOn.aemeasurable ht).ennreal_ofReal
  have h3 : (0 : ℝ) ≤ s := s.2.1
  have h4 : (0 : ℝ) ≤ 1 - s := sub_nonneg.2 s.2.2
  rw [mixArea, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    AEMeasurable.map_add₀ ((hm _).smul_measure _) ((hm _).smul_measure _),
    Measure.map_smul (hf := hm _), Measure.map_smul (hf := hm _), hμ₀ χ hχ, hμ₁ χ hχ]
  ext S hS
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, withDensity_apply _ hS,
    withDensity_apply _ hS, withDensity_apply _ hS, smul_eq_mul, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left' (((hd h₀).const_mul _).mono_measure Measure.restrict_le_self)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_restrict_mem ht)] with z hz
  have h1 := (h₀.pos χ hχ z hz).le
  have h2 := (h₁.pos χ hχ z hz).le
  rw [mix_dens, ENNReal.ofReal_add (mul_nonneg h4 h1) (mul_nonneg h3 h2), ENNReal.ofReal_mul h4,
    ENNReal.ofReal_mul h3]

lemma mixArea_univ {μ₀ μ₁ : Measure R.X} {a : ℝ} (ha : 0 < a) (hμ₀ : μ₀.real univ = a)
    (hμ₁ : μ₁.real univ = a) (s : unitInterval) : (mixArea μ₀ μ₁ s).real univ = a := by
  have h3 : (0 : ℝ) ≤ s := s.2.1
  have h4 : (0 : ℝ) ≤ 1 - s := sub_nonneg.2 s.2.2
  have hf {μ : Measure R.X} (hμ : μ.real univ = a) : μ univ ≠ ⊤ := by
    intro h
    rw [measureReal_def, h, ENNReal.toReal_top] at hμ
    exact ha.ne hμ
  rw [mixArea, measureReal_def, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf hμ₀))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf hμ₁)), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h4, ENNReal.toReal_ofReal h3, ← measureReal_def, ← measureReal_def, hμ₀, hμ₁]
  ring

/-- The weight multiplied by `exp (-t U)`. -/
def tilt {E : HolLine R.X} (w : E.HermWeight) {U : R.X → ℝ} (hU : SmoothFun U) (t : ℝ) :
    E.HermWeight where
  w i x := w.w i x * Real.exp (-(t * U x))
  pos i x hx := mul_pos (w.pos i x hx) (Real.exp_pos _)
  smooth i := (w.smooth i).mul
    (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul (hU _ (E.chart_hol i))).neg)
  change i j x hx := by rw [w.change i j x hx]; ring

lemma tilt_zero {E : HolLine R.X} (w : E.HermWeight) {U : R.X → ℝ} (hU : SmoothFun U) :
    tilt w hU 0 = w := by
  obtain ⟨d, _, _, _⟩ := w
  simp [tilt]

lemma tilt_curv {E : HolLine R.X} (w : E.HermWeight) {U : R.X → ℝ} (hU : SmoothFun U) (t : ℝ)
    (i : E.ι) {z : ℂ} (hz : z ∈ (E.chart i).target) : (tilt w hU t).curv i z =
      w.curv i z + t * ((1 / 2) * Δ (fun ζ => U ((E.chart i).symm ζ)) z) := by
  have h1 : (fun ζ => -Real.log ((tilt w hU t).w i ((E.chart i).symm ζ))) =ᶠ[𝓝 z]
      (fun ζ => -Real.log (w.w i ((E.chart i).symm ζ))) + t • fun ζ => U ((E.chart i).symm ζ) := by
    filter_upwards [(E.chart i).open_target.mem_nhds hz] with ζ hζ
    have h2 := w.pos i _ ((E.chart i).map_target hζ)
    simp only [tilt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Real.log_mul h2.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have h2 : ContDiffAt ℝ 2 (fun ζ => U ((E.chart i).symm ζ)) z :=
    (hU.contDiffAt (E.chart_hol i) hz).of_le (by simp)
  have h3 : ContDiffAt ℝ 2 (fun ζ => -Real.log (w.w i ((E.chart i).symm ζ))) z := by
    have h4 : ContDiffAt ℝ ∞ (fun ζ => w.w i ((E.chart i).symm ζ)) z :=
      (w.smooth i).contDiffAt ((E.chart i).open_target.mem_nhds hz)
    exact ((h4.log (w.pos i _ ((E.chart i).map_target hz)).ne').neg).of_le (by simp)
  have h4 : ContDiffAt ℝ 2 (t • fun ζ => U ((E.chart i).symm ζ)) z := h2.const_smul t
  rw [HolLine.HermWeight.curv, HolLine.HermWeight.curv,
    (InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds,
    ContDiffAt.laplacian_add h3 h4, InnerProductSpace.laplacian_smul _ h2, smul_eq_mul]
  ring

end path

/-! ### Bounds in the coordinate of the plane -/

section bounds

variable {R : RefSurface} {T : FlatTorus R}

/-- The end of a short segment in the chart `c'` lies in a disc of the chart `c`. -/
lemma seg_mem (h : SurfMetric R.X) {c c' : OpenPartialHomeomorph R.X ℂ} (hc : HolChart c)
    (hc' : HolChart c') {a b : ℂ} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ c'.target)
    (ha : c'.symm a ∈ c.source) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (c (c'.symm a)) r ⊆ c.target)
    (hsp : ∀ t ∈ Icc (0 : ℝ) 1, c'.symm (a + t * (b - a)) ∈ c.source →
      c (c'.symm (a + t * (b - a))) ∈ Metric.closedBall (c (c'.symm a)) r →
      h.dens c' (a + t * (b - a)) * ‖b - a‖ ^ 2 < r ^ 2 * h.dens c (c (c'.symm (a + t * (b - a))))) :
    c'.symm b ∈ c.source ∧ c (c'.symm b) ∈ Metric.closedBall (c (c'.symm a)) r := by
  have h1 := path_mem_disc (c := c) (o := c'.symm a) ha hr.le hsub
    (γ := fun t : ℝ => c'.symm (a + t * (b - a)))
    (c'.continuousOn_symm.comp (by fun_prop) hseg) (by simp) ?_
  · simpa using h1
  · intro t ht hts htb
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have h4 := hsp t ht' hts htb
    have hpt := hseg t ht'
    set p := a + t * (b - a) with hp
    set x := c'.symm p with hx
    have hxs' : x ∈ c'.source := c'.map_target hpt
    have hxp : c' x = p := c'.right_inv hpt
    set V := deriv (fun z => c (c'.symm z)) p with hV
    have h1 : HasDerivAt (fun z => c (c'.symm z)) V p := by
      have := (trans_analyticAt hc' hc hxs' hts).differentiableAt
      rw [hxp] at this
      exact this.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => a + (s : ℂ) * (b - a)) (b - a) t := by
      have := ((hasDerivAt_id (t : ℂ)).mul_const (b - a)).const_add a
      simpa using this.comp_ofReal
    refine ⟨V * (b - a), HasDerivAt.comp (h₂ := fun z => c (c'.symm z))
      (h := fun s : ℝ => a + (s : ℂ) * (b - a)) t h1 h2, ?_⟩
    have h3 := h.change c' c hc' hc x ⟨hxs', hts⟩
    rw [hxp, ← hV] at h3
    rw [h3] at h4
    have h5 := h.pos c hc _ (c.map_source hts)
    refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
    rw [norm_mul, mul_pow]
    refine lt_of_mul_lt_mul_left (a := h.dens c (c x)) ?_ h5.le
    linarith

/-- A comparison of metrics holds in the coordinate of the plane. -/
lemma pull_le {h h' : SurfMetric R.X} {C : ℝ}
    (H : ∀ χ, HolChart χ → ∀ z ∈ χ.target, h.dens χ z ≤ C * h'.dens χ z) (z : ℂ) :
    pull T h z ≤ C * pull T h' z := by
  rw [pull, pull, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (H _ (holChart_chartAt _) _
    ((chartAt ℂ (T.π z)).map_source (mem_chart_source ℂ _))) (sq_nonneg _)

variable (T) in
/-- The gradient of the density in the coordinate of the plane is bounded by the geometry. -/
lemma exists_grad_bound {A C : ℝ} (hA : 0 < A) (hC : 0 < C) : ∃ B, 0 < B ∧
    ∀ (h : SurfMetric R.X) (μ : Measure R.X), BoundedGeom A h μ → (∀ z, pull T h z ≤ C) →
      ∀ z, ‖fderiv ℝ (pull T h) z‖ ≤ B := by
  obtain ⟨r₀, hr₀, hinj⟩ := exists_inj T
  set ρ := r₀ / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  have h4ρ : 4 * ρ = r₀ := by rw [hρdef]; ring
  set K := √(A * C) with hK
  have hK0 : 0 < K := Real.sqrt_pos.2 (by positivity)
  have hK2 : K ^ 2 = A * C := Real.sq_sqrt (by positivity)
  set δ := 1 / (ρ * K + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith [mul_pos hρ hK0]
  have hδK : ρ * K * δ < 1 := by
    rw [hδ, mul_one_div, div_lt_one (by positivity)]
    linarith
  set r := ρ * δ with hr
  have hr0 : 0 < r := by positivity
  refine ⟨A * K * K ^ 2 + A * ((K / (r / 2)) * (2 * K)), by positivity, fun h μ g hpull z₀ => ?_⟩
  obtain ⟨k, hks, hkb⟩ := g.cover (T.π z₀)
  set c := g.ch k with hcdef
  have hc : HolChart c := g.ch_hol k
  obtain ⟨χ, hχ, ht, hs⟩ := exists_chart (T := T) (z₀ := z₀) hρ (by rw [h4ρ]; exact hinj z₀)
  have h23 : Metric.closedBall (0 : ℂ) 2 ⊆ Metric.closedBall 0 3 :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have h12 : Metric.closedBall (c (T.π z₀)) 1 ⊆ Metric.closedBall 0 2 := by
    refine Metric.closedBall_subset_closedBall' ?_
    have := Metric.mem_ball.1 hkb
    linarith
  have hsym0 : χ.symm 0 = T.π z₀ := by rw [hs, mul_zero, zero_add]
  -- the disc of radius `r` lies in the chart
  have hmem (z : ℂ) (hz : z ∈ Metric.closedBall z₀ r) :
      T.π z ∈ c.source ∧ c (T.π z) ∈ Metric.closedBall 0 2 := by
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    set w := (z - z₀) / ρ with hw
    have hwz : χ.symm w = T.π z := by
      rw [hs, hw, mul_div_cancel₀ _ hρ', sub_add_cancel]
    have hwn : ‖w‖ ≤ δ := by
      rw [hw, norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀ hρ, mul_comm]
      exact mem_closedBall_iff_norm.1 hz
    have hseg (t : ℝ) (ht' : t ∈ Icc (0 : ℝ) 1) : 0 + t * (w - 0) ∈ Metric.ball (0 : ℂ) 4 := by
      rw [zero_add, sub_zero, mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht'.1]
      calc t * ‖w‖ ≤ 1 * δ := mul_le_mul ht'.2 hwn (norm_nonneg _) zero_le_one
        _ < 4 := by linarith
    have h1 := seg_mem h hc hχ (a := 0) (b := w) (by rw [ht]; exact hseg) (by rw [hsym0]; exact hks)
      (r := 1) one_pos (by rw [hsym0]; exact (h12.trans h23).trans (g.disc k)) ?_
    · rw [hwz, hsym0] at h1
      exact ⟨h1.1, h12 h1.2⟩
    · intro t ht' hts htb
      rw [hsym0] at htb
      have h2 := g.dens_lower k _ (h23 (h12 htb))
      rw [dens_flat hρ hχ ht hs (hseg t ht'), one_pow, one_mul]
      simp only [sub_zero] at h2 ⊢
      refine lt_of_lt_of_le ?_ h2
      rw [lt_div_iff₀ hA]
      calc ρ ^ 2 * pull T h _ * ‖w‖ ^ 2 * A ≤ ρ ^ 2 * C * δ ^ 2 * A := by
            gcongr
            exact hpull _
        _ = (ρ * K * δ) ^ 2 := by rw [mul_pow, mul_pow, hK2]; ring
        _ < 1 := pow_lt_one₀ (by positivity) hδK two_ne_zero
  set φ : ℂ → ℂ := fun z => c (T.π z) with hφ
  have han (z : ℂ) (hz : z ∈ Metric.closedBall z₀ r) : AnalyticAt ℂ φ z :=
    proj_analyticAt T hc (hmem z hz).1
  have hdφ (z : ℂ) (hz : z ∈ Metric.closedBall z₀ r) : ‖deriv φ z‖ ≤ K := by
    obtain ⟨h1, h2⟩ := hmem z hz
    have h3 := hpull z
    rw [pull_eq hc h1] at h3
    have h4 := g.dens_lower k _ (h23 h2)
    refine le_of_sq_le_sq ?_ hK0.le
    rw [hK2]
    have h5 : 1 / A * ‖deriv φ z‖ ^ 2 ≤ C := (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)).trans h3
    rwa [one_div, inv_mul_le_iff₀ hA] at h5
  have hball : Metric.ball z₀ (r / 2) ⊆ Metric.closedBall z₀ r :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hddφ (z : ℂ) (hz : z ∈ Metric.ball z₀ (r / 2)) : ‖deriv (deriv φ) z‖ ≤ K / (r / 2) := by
    have h1 : Metric.closedBall z (r / 2) ⊆ Metric.closedBall z₀ r := by
      refine Metric.closedBall_subset_closedBall' ?_
      have := Metric.mem_ball.1 hz
      linarith
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ fun ζ hζ =>
      hdφ ζ (h1 (Metric.sphere_subset_closedBall hζ))
    exact DifferentiableOn.diffContOnCl_ball (U := Metric.closedBall z₀ r)
      (fun ζ hζ => (han ζ hζ).deriv.differentiableAt.differentiableWithinAt) h1
  have hz₀ : z₀ ∈ Metric.ball z₀ (r / 2) := Metric.mem_ball_self (by positivity)
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz₀] with z hz
  have h1 : ‖φ z - φ z₀‖ ≤ K * ‖z - z₀‖ :=
    (convex_ball z₀ (r / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun ζ hζ => (han ζ (hball hζ)).differentiableAt) (fun ζ hζ => hdφ ζ (hball hζ)) hz₀ hz
  have h2 : ‖deriv φ z - deriv φ z₀‖ ≤ K / (r / 2) * ‖z - z₀‖ :=
    (convex_ball z₀ (r / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun ζ hζ => (han ζ (hball hζ)).deriv.differentiableAt) hddφ hz₀ hz
  obtain ⟨h3, h4⟩ := hmem z (hball hz)
  obtain ⟨h5, h6⟩ := hmem z₀ (hball hz₀)
  have h7 : |h.dens c (φ z) - h.dens c (φ z₀)| ≤ A * (K * ‖z - z₀‖) :=
    (g.dens_lip k _ (h23 h4) _ (h23 h6)).trans (mul_le_mul_of_nonneg_left h1 hA.le)
  have h8 : |‖deriv φ z‖ ^ 2 - ‖deriv φ z₀‖ ^ 2| ≤ K / (r / 2) * ‖z - z₀‖ * (2 * K) := by
    rw [sq_sub_sq, abs_mul, mul_comm]
    have h9 := (abs_norm_sub_norm_le (deriv φ z) (deriv φ z₀)).trans h2
    refine mul_le_mul h9 ?_ (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (by positivity)]
    linarith [hdφ z (hball hz), hdφ z₀ (hball hz₀)]
  have h9 : 0 ≤ h.dens c (φ z₀) := (h.pos c hc _ (c.map_source h5)).le
  have h10 := g.dens_upper k _ (h23 h6)
  have h11 : ‖deriv φ z‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hdφ z (hball hz)) 2
  rw [pull_eq hc h3, pull_eq hc h5, Real.norm_eq_abs]
  change |h.dens c (φ z) * ‖deriv φ z‖ ^ 2 - h.dens c (φ z₀) * ‖deriv φ z₀‖ ^ 2| ≤ _
  have h12 : h.dens c (φ z) * ‖deriv φ z‖ ^ 2 - h.dens c (φ z₀) * ‖deriv φ z₀‖ ^ 2 =
      (h.dens c (φ z) - h.dens c (φ z₀)) * ‖deriv φ z‖ ^ 2 +
        h.dens c (φ z₀) * (‖deriv φ z‖ ^ 2 - ‖deriv φ z₀‖ ^ 2) := by ring
  rw [h12]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖deriv φ z‖), abs_of_nonneg h9]
  calc _ ≤ A * (K * ‖z - z₀‖) * K ^ 2 + A * (K / (r / 2) * ‖z - z₀‖ * (2 * K)) := by gcongr
    _ = _ := by ring

/-- The functions of the geometry are Lipschitz in the coordinate of the plane. -/
lemma F_lip {A C : ℝ} {h : SurfMetric R.X} {μ : Measure R.X} (g : BoundedGeom A h μ)
    (hpull : ∀ z, pull T h z ≤ C) (j : g.J) (z z' : ℂ) :
    (g.F j (T.π z) - g.F j (T.π z')) ^ 2 ≤ 4 * (A * C) * ‖z - z'‖ ^ 2 := by
  have hA : 0 < A := one_pos.trans_le g.A_one
  have hC : 0 < C := pull_pos.trans_le (hpull 0)
  have key (ζ : ℂ) : DifferentiableAt ℝ (fun ξ => g.F j (T.π ξ)) ζ ∧
      ‖fderiv ℝ (fun ξ => g.F j (T.π ξ)) ζ‖ ≤ √(4 * (A * C)) := by
    set χ := chartAt ℂ (T.π ζ) with hχdef
    have hχ : HolChart χ := holChart_chartAt _
    have hζ : T.π ζ ∈ χ.source := mem_chart_source ℂ _
    have h1 := proj_analyticAt T hχ hζ
    have h2 := (g.smooth j).contDiffAt hχ (χ.map_source hζ)
    have hev : (fun ξ => g.F j (T.π ξ)) =ᶠ[𝓝 ζ]
        fun ξ => (fun y => g.F j (χ.symm y)) (χ (T.π ξ)) := by
      filter_upwards [(isOpen_dom (T := T) (χ := χ)).mem_nhds hζ] with ξ hξ
      simp only [χ.left_inv hξ]
    have h3 : DifferentiableAt ℝ (fun ξ => g.F j (T.π ξ)) ζ :=
      (DifferentiableAt.comp (g := fun y => g.F j (χ.symm y)) (f := fun ξ => χ (T.π ξ)) ζ
        (h2.differentiableAt (by simp))
        (h1.differentiableAt.restrictScalars ℝ)).congr_of_eventuallyEq hev
    have h4 : DifferentiableAt ℝ (fun y => (g.F j (χ.symm y) : ℂ)) (χ (T.π ζ)) :=
      ofRealCLM.differentiableAt.comp _ (h2.differentiableAt (by simp))
    have h5 : dbarC (fun ξ => (g.F j (T.π ξ) : ℂ)) ζ = conj (deriv (fun ξ => χ (T.π ξ)) ζ) *
        dbarC (fun y => (g.F j (χ.symm y) : ℂ)) (χ (T.π ζ)) := by
      rw [← dbarC_comp_hol (F := fun y => (g.F j (χ.symm y) : ℂ)) (φ := fun ξ => χ (T.π ξ)) h4
        h1.differentiableAt]
      exact dbarC_congr (hev.fun_comp ofReal)
    have h6 : ‖dbarC (fun ξ => (g.F j (T.π ξ) : ℂ)) ζ‖ ^ 2 ≤ A * C := by
      have h7 := g.grad χ hχ _ (χ.map_source hζ)
      have h8 : ‖dbarC (fun y => (g.F j (χ.symm y) : ℂ)) (χ (T.π ζ))‖ ^ 2 ≤
          ∑ j, ‖dbarC (fun y => (g.F j (χ.symm y) : ℂ)) (χ (T.π ζ))‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun j => ‖dbarC (fun y => (g.F j (χ.symm y) : ℂ)) (χ (T.π ζ))‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have h9 := hpull ζ
      rw [pull_eq hχ hζ] at h9
      rw [h5, norm_mul, norm_conj, mul_pow]
      calc _ ≤ ‖deriv (fun ξ => χ (T.π ξ)) ζ‖ ^ 2 * (A * h.dens χ (χ (T.π ζ))) :=
            mul_le_mul_of_nonneg_left (h8.trans h7) (sq_nonneg _)
        _ = A * (h.dens χ (χ (T.π ζ)) * ‖deriv (fun ξ => χ (T.π ξ)) ζ‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h9 hA.le
    refine ⟨h3, ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_⟩
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine (fderiv_sq_le h3 v).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    gcongr
  have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (x := z') (y := z)
    (fun ζ _ => (key ζ).1) (fun ζ _ => (key ζ).2) (mem_univ _) (mem_univ _)
  rw [Real.norm_eq_abs] at h1
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (le_of_eq ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- Points that the functions of the geometry do not separate are close in the flat charts. -/
lemma near_flatChart {A c₁ : ℝ} {h : SurfMetric R.X} {μ : Measure R.X} (g : BoundedGeom A h μ)
    (hc₁ : 0 < c₁) (hlow : ∀ z, c₁ ≤ pull T h z) {ρ : ℝ} (hρ : 0 < ρ) {z₀ : ℂ}
    {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) (ht : χ.target = Metric.ball 0 4)
    (hs : ∀ w, χ.symm w = T.π (ρ * w + z₀)) {x y : R.X} (hx : x ∈ χ.source)
    (hxb : χ x ∈ Metric.closedBall 0 1) (hD : ∑ j, (g.F j x - g.F j y) ^ 2 ≤ 1 / A)
    (hZ : A * A / (ρ ^ 2 * c₁) * ∑ j, (g.F j x - g.F j y) ^ 2 < 1) :
    y ∈ χ.source ∧ χ y ∈ Metric.closedBall 0 2 ∧
      ‖χ x - χ y‖ ^ 2 ≤ A * A / (ρ ^ 2 * c₁) * ∑ j, (g.F j x - g.F j y) ^ 2 := by
  have hA : 0 < A := one_pos.trans_le g.A_one
  obtain ⟨k, hk, hkb⟩ := g.cover x
  obtain ⟨h1, h2, h3⟩ := g.near k x hk (Metric.ball_subset_closedBall hkb) y hD
  set D := ∑ j, (g.F j x - g.F j y) ^ 2 with hDdef
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set c' := g.ch k with hc'def
  have hc' : HolChart c' := g.ch_hol k
  have hkb' : c' x ∈ Metric.closedBall (0 : ℂ) 2 :=
    Metric.closedBall_subset_closedBall (by norm_num) (Metric.ball_subset_closedBall hkb)
  have hseg (t : ℝ) (ht' : t ∈ Icc (0 : ℝ) 1) :
      c' x + t * (c' y - c' x) ∈ Metric.closedBall (0 : ℂ) 3 := by
    have h4 := (convex_closedBall (0 : ℂ) 2).add_smul_sub_mem hkb' h2 ht'
    rw [real_smul] at h4
    exact Metric.closedBall_subset_closedBall (by norm_num) h4
  have hsub {r : ℝ} (hr : r ≤ 1) : Metric.closedBall (χ x) r ⊆ Metric.closedBall 0 2 := by
    refine Metric.closedBall_subset_closedBall' ?_
    have := Metric.mem_closedBall.1 hxb
    linarith
  have h24 : Metric.closedBall (0 : ℂ) 2 ⊆ χ.target := by
    rw [ht]; exact Metric.closedBall_subset_ball (by norm_num)
  have key (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (hr : A * A / (ρ ^ 2 * c₁) * D < r ^ 2) :
      y ∈ χ.source ∧ χ y ∈ Metric.closedBall (χ x) r := by
    have h4 := seg_mem h hχ hc' (a := c' x) (b := c' y) (fun t ht' => g.disc k (hseg t ht'))
      (by rw [c'.left_inv hk]; exact hx) hr0
      (by rw [c'.left_inv hk]; exact (hsub hr1).trans h24) ?_
    · rwa [c'.left_inv hk, c'.left_inv h1] at h4
    · intro t ht' hts _
      set q := c'.symm (c' x + t * (c' y - c' x)) with hq
      have h5 : χ q ∈ Metric.ball (0 : ℂ) 4 := by rw [← ht]; exact χ.map_source hts
      rw [dens_flat hρ hχ ht hs h5, norm_sub_rev]
      have h6 := g.dens_upper k _ (hseg t ht')
      have h7 : A * A * D < r ^ 2 * (ρ ^ 2 * c₁) := by
        rwa [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hr
      calc h.dens c' (c' x + t * (c' y - c' x)) * ‖c' x - c' y‖ ^ 2 ≤ A * (A * D) := by
            refine mul_le_mul h6 h3 (sq_nonneg _) hA.le
        _ = A * A * D := by ring
        _ < r ^ 2 * (ρ ^ 2 * c₁) := h7
        _ ≤ _ := by gcongr; exact hlow _
  obtain ⟨h4, h5⟩ := key 1 one_pos le_rfl (by rw [one_pow]; exact hZ)
  refine ⟨h4, hsub le_rfl h5, ?_⟩
  by_contra hn
  rw [not_le] at hn
  obtain ⟨q, hq1, hq2⟩ := exists_between hn
  have h6 : ‖χ x - χ y‖ ≤ 1 := by
    rw [norm_sub_rev]; exact mem_closedBall_iff_norm.1 h5
  have hq0 : 0 < q := lt_of_le_of_lt (by positivity) hq1
  have h7 : q ≤ 1 := hq2.le.trans (pow_le_one₀ (norm_nonneg _) h6)
  have h8 := (key (√q) (Real.sqrt_pos.2 hq0) (Real.sqrt_le_one.2 h7)
    (by rw [Real.sq_sqrt hq0.le]; exact hq1)).2
  rw [mem_closedBall_iff_norm, norm_sub_rev] at h8
  have h9 := pow_le_pow_left₀ (norm_nonneg _) h8 2
  rw [Real.sq_sqrt hq0.le] at h9
  exact absurd hq2 (not_lt.2 h9)

end bounds

/-! ### The Gauss curvature on the path -/

section gauss

variable {R : RefSurface} {T : FlatTorus R}

/-- The Laplacian of the logarithm of the density in the coordinate of the plane and in a chart. -/
lemma laplacian_log_pull {h : SurfMetric R.X} {χ : OpenPartialHomeomorph R.X ℂ} {z : ℂ}
    (hχ : HolChart χ) (hz : T.π z ∈ χ.source) :
    Δ (fun ζ => Real.log (pull T h ζ)) z =
      Δ (fun ζ => Real.log (h.dens χ ζ)) (χ (T.π z)) * ‖deriv (fun ζ => χ (T.π ζ)) z‖ ^ 2 := by
  have han := proj_analyticAt T hχ hz
  have hne := (T.hol χ hχ z hz).2
  set φ : ℂ → ℂ := fun ζ => χ (T.π ζ) with hφ
  have hharm := AnalyticAt.harmonicAt_log_norm han.deriv hne
  have hF : ContDiffAt ℝ 2 (fun ζ => Real.log (h.dens χ ζ)) (φ z) :=
    ((FamilyGeom.contDiffOn_log_dens h hχ).contDiffAt
      (χ.open_target.mem_nhds (χ.map_source hz))).of_le (by simp)
  have hFφ : ContDiffAt ℝ 2 (fun ζ => Real.log (h.dens χ (φ ζ))) z :=
    ContDiffAt.comp (g := fun ζ => Real.log (h.dens χ ζ)) (f := φ) z hF
      ((han.contDiffAt (n := 2)).restrict_scalars ℝ)
  have hev : (fun ζ => Real.log (pull T h ζ)) =ᶠ[𝓝 z]
      (fun ζ => Real.log (h.dens χ (φ ζ))) + (2 : ℝ) • fun ζ => Real.log ‖deriv φ ζ‖ := by
    filter_upwards [(isOpen_dom (T := T) (χ := χ)).mem_nhds hz] with ζ hζ
    have h1 := (T.hol χ hχ ζ hζ).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [pull_eq hχ hζ, Real.log_mul (h.pos χ hχ _ (χ.map_source hζ)).ne'
      (pow_ne_zero 2 (norm_ne_zero_iff.2 h1)), Real.log_pow]
    push_cast; rfl
  have hsm : ContDiffAt ℝ 2 ((2 : ℝ) • fun ζ => Real.log ‖deriv φ ζ‖) z := hharm.1.const_smul (2 : ℝ)
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
    ContDiffAt.laplacian_add hFφ hsm,
    InnerProductSpace.laplacian_smul _ hharm.1, hharm.2.eq_of_nhds,
    laplacian_comp_hol (f := fun ζ => Real.log (h.dens χ ζ)) hF han]
  simp only [Pi.zero_apply, smul_zero, add_zero]
  rfl

/-- A bound for the Gauss curvature in the coordinate of the plane is a bound in all charts. -/
lemma gauss_iff {h : SurfMetric R.X} {B : ℝ} :
    (∀ χ, HolChart χ → ∀ w ∈ χ.target, |Δ (fun ζ => Real.log (h.dens χ ζ)) w| ≤ B * h.dens χ w) ↔
      ∀ z, |Δ (fun ζ => Real.log (pull T h ζ)) z| ≤ B * pull T h z := by
  constructor
  · intro H z
    have hz : T.π z ∈ (chartAt ℂ (T.π z)).source := mem_chart_source ℂ _
    have hχ : HolChart (chartAt ℂ (T.π z)) := holChart_chartAt _
    rw [laplacian_log_pull hχ hz, pull_eq hχ hz, abs_mul, abs_of_nonneg (sq_nonneg ‖_‖), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (H _ hχ _ ((chartAt ℂ (T.π z)).map_source hz)) (sq_nonneg _)
  · intro H χ hχ w hw
    obtain ⟨z, hz⟩ := T.surj (χ.symm w)
    have hzs : T.π z ∈ χ.source := by rw [hz]; exact χ.map_target hw
    have hzw : χ (T.π z) = w := by rw [hz, χ.right_inv hw]
    have h1 := H z
    rw [laplacian_log_pull hχ hzs, pull_eq hχ hzs, abs_mul, abs_of_nonneg (sq_nonneg ‖_‖), ← mul_assoc,
      hzw] at h1
    exact le_of_mul_le_mul_right h1 (deriv_ne hχ hzs)

/-- The Laplacian of the logarithm of an affine function of `G`. -/
lemma laplacian_log_affine {a b : ℝ} {G : ℂ → ℝ} {z : ℂ} (hG : ContDiffAt ℝ 2 G z)
    (hpos : 0 < a + b * G z) : Δ (fun ζ => Real.log (a + b * G ζ)) z =
      b * Δ G z / (a + b * G z) - 4 * b ^ 2 * ‖dbarC (fun ζ => (G ζ : ℂ)) z‖ ^ 2 / (a + b * G z) ^ 2 := by
  have h0 : ContDiffAt ℝ 2 (fun x : ℝ => a + b * x) (G z) := by fun_prop
  have h1 : ContDiffAt ℝ 2 (fun x : ℝ => Real.log (a + b * x)) (G z) := h0.log hpos.ne'
  have h2 : ∀ᶠ x in 𝓝 (G z), 0 < a + b * x :=
    h0.continuousAt.eventually (lt_mem_nhds hpos)
  have h3 {x : ℝ} (hx : 0 < a + b * x) :
      HasDerivAt (fun x : ℝ => Real.log (a + b * x)) (b / (a + b * x)) x := by
    have h4 : HasDerivAt (fun x : ℝ => a + b * x) b x := by
      simpa using ((hasDerivAt_id x).const_mul b).const_add a
    exact h4.log hx.ne'
  have h4 : deriv (fun x : ℝ => Real.log (a + b * x)) =ᶠ[𝓝 (G z)] fun x => b / (a + b * x) := by
    filter_upwards [h2] with x hx using (h3 hx).deriv
  have h5 : HasDerivAt (fun x : ℝ => b / (a + b * x)) (-(b ^ 2) / (a + b * G z) ^ 2) (G z) := by
    have h6 : HasDerivAt (fun x : ℝ => a + b * x) b (G z) := by
      simpa using ((hasDerivAt_id (G z)).const_mul b).const_add a
    have h7 := (hasDerivAt_const (G z) b).div h6 hpos.ne'
    refine h7.congr_deriv ?_
    ring
  rw [laplacian_comp_real (θ := fun x : ℝ => Real.log (a + b * x)) h1 hG, h4.deriv_eq, h5.deriv,
    (h3 hpos).deriv]
  ring

lemma norm_dbarC_le {G : ℂ → ℝ} {z : ℂ} (hG : DifferentiableAt ℝ G z) :
    ‖dbarC (fun ζ => (G ζ : ℂ)) z‖ ≤ ‖fderiv ℝ G z‖ := by
  have h1 : HasFDerivAt (fun ζ => (G ζ : ℂ)) (ofRealCLM.comp (fderiv ℝ G z)) z :=
    ofRealCLM.hasFDerivAt.comp z hG.hasFDerivAt
  have h2 (v : ℂ) (hv : ‖v‖ = 1) : ‖((fderiv ℝ G z v : ℝ) : ℂ)‖ ≤ ‖fderiv ℝ G z‖ := by
    rw [norm_real]
    simpa [hv] using (fderiv ℝ G z).le_opNorm v
  rw [dbarC, h1.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  rw [norm_mul]
  have h3 := norm_add_le ((fderiv ℝ G z 1 : ℝ) : ℂ) (I * ((fderiv ℝ G z I : ℝ) : ℂ))
  rw [norm_mul I, norm_I, one_mul] at h3
  have h4 := h2 1 norm_one
  have h5 := h2 I norm_I
  have h6 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [h6]
  linarith

lemma mix_pull (h₀ h₁ : SurfMetric R.X) (s : unitInterval) (z : ℂ) :
    pull T (mix h₀ h₁ s) z = (1 - s) * pull T h₀ z + s * pull T h₁ z := by
  rw [pull, pull, pull, mix_dens]; ring

variable (T) in
/-- The Gauss curvature on the path is bounded by the bounds for the given metric. -/
lemma gauss_mix {A C c₁ G : ℝ} (hc₁ : 0 < c₁) (hA : 0 ≤ A) {h : SurfMetric R.X}
    (hg : ∀ χ, HolChart χ → ∀ z ∈ χ.target, |Δ (fun ζ => Real.log (h.dens χ ζ)) z| ≤ A * h.dens χ z)
    (hlow : ∀ z, c₁ ≤ pull T h z) (hup : ∀ z, pull T h z ≤ C)
    (hG : ∀ z, ‖fderiv ℝ (pull T h) z‖ ≤ G) (s : unitInterval)
    (hmix : ∀ z, c₁ ≤ pull T (mix T.h h s) z) :
    ∀ χ, HolChart χ → ∀ z ∈ χ.target, |Δ (fun ζ => Real.log ((mix T.h h s).dens χ ζ)) z| ≤
      ((A * C * C + 4 * G ^ 2 / c₁) / c₁ + 4 * G ^ 2 / c₁ ^ 2) / c₁ * (mix T.h h s).dens χ z := by
  rw [gauss_iff (T := T)] at hg ⊢
  intro z
  have h3 : (0 : ℝ) ≤ s := s.2.1
  have h4 : (s : ℝ) ≤ 1 := s.2.2
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG z)
  have hm : ContDiffAt ℝ 2 (pull T h) z := (pull_contDiff (T := T) (h := h)).contDiffAt.of_le (by simp)
  have hm0 : 0 < pull T h z := pull_pos
  have hC : 0 < C := hm0.trans_le (hup z)
  set N := ‖dbarC (fun ζ => (pull T h ζ : ℂ)) z‖ ^ 2 with hN
  have hN0 : 0 ≤ N := sq_nonneg _
  have hNG : N ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_dbarC_le (hm.differentiableAt (by norm_num))).trans (hG z)) 2
  -- the Laplacian of the density
  have hL : |Δ (pull T h) z| ≤ A * C * C + 4 * G ^ 2 / c₁ := by
    have h1 := laplacian_log_affine (a := 0) (b := 1) hm (by rw [zero_add, one_mul]; exact hm0)
    simp only [zero_add, one_mul, one_pow, mul_one] at h1
    have h2 : Δ (pull T h) z =
        pull T h z * Δ (fun ζ => Real.log (pull T h ζ)) z + 4 * N / pull T h z := by
      rw [h1, ← hN]; field_simp; ring
    rw [h2]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hm0]
      calc _ ≤ C * (A * C) := mul_le_mul (hup z)
            ((hg z).trans (mul_le_mul_of_nonneg_left (hup z) hA)) (abs_nonneg _) hC.le
        _ = _ := by ring
    · rw [abs_of_nonneg (by positivity)]
      exact div_le_div₀ (by positivity) (by linarith) hc₁ (hlow z)
  have hq := hmix z
  have hq2 (ζ : ℂ) : pull T (mix T.h h s) ζ = (1 - s) * (2 * Real.pi / vol T) + s * pull T h ζ := by
    rw [mix_pull, pull_flat]
  have h5 : (fun ζ => Real.log (pull T (mix T.h h s) ζ)) =
      fun ζ => Real.log ((1 - s) * (2 * Real.pi / vol T) + s * pull T h ζ) := by
    funext ζ; rw [hq2]
  rw [h5, laplacian_log_affine hm (by rw [← hq2]; exact hc₁.trans_le hq), ← hq2, ← hN]
  set q := pull T (mix T.h h s) z with hqdef
  have hq0 : 0 < q := hc₁.trans_le hq
  set E := A * C * C + 4 * G ^ 2 / c₁ with hE
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hL
  have h6 : |(s : ℝ) * Δ (pull T h) z / q| ≤ E / c₁ := by
    rw [abs_div, abs_mul, abs_of_nonneg h3, abs_of_pos hq0]
    refine div_le_div₀ hE0 ?_ hc₁ hq
    calc (s : ℝ) * |Δ (pull T h) z| ≤ 1 * E := mul_le_mul h4 hL (abs_nonneg _) zero_le_one
      _ = E := one_mul E
  have h7 : |4 * (s : ℝ) ^ 2 * N / q ^ 2| ≤ 4 * G ^ 2 / c₁ ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ hc₁.le hq 2)
    calc 4 * (s : ℝ) ^ 2 * N ≤ 4 * 1 * G ^ 2 := by
          gcongr
          exact pow_le_one₀ h3 h4
      _ = _ := by ring
  refine (abs_sub _ _).trans ((add_le_add h6 h7).trans ?_)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
  exact mul_le_mul_of_nonneg_left hq (by positivity)

end gauss

/-! ### Bounded geometry on the path -/

section geom

variable {R : RefSurface} (T : FlatTorus R)

/-- Two metrics on the surface are comparable. -/
lemma exists_cmp (h h' : SurfMetric R.X) : ∃ C, 0 < C ∧ ∀ χ, HolChart χ → ∀ z ∈ χ.target,
    h.dens χ z ≤ C * h'.dens χ z := by
  obtain ⟨C, hC, hb⟩ := bdd_of_invariant (fun χ z => h.dens χ z / h'.dens χ z)
    (fun c c' hc hc' x hx => FamilyGeom.dens_div_change h h' hc hc' hx.1 hx.2)
    fun c hc => (h.smooth c hc).continuousOn.div (h'.smooth c hc).continuousOn
      fun z hz => (h'.pos c hc z hz).ne'
  exact ⟨C, hC, fun χ hχ z hz => (div_le_iff₀ (h'.pos χ hχ z hz)).1 (hb χ hχ z hz)⟩

/-- Finitely many small flat discs cover the surface. -/
lemma exists_cover {ρ : ℝ} (hρ : 0 < ρ) : ∃ t : Finset ℂ,
    ∀ x : R.X, ∃ z₀ ∈ t, ∃ z ∈ Metric.ball z₀ ρ, T.π z = x := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z₀ : ℂ => T.π '' Metric.ball z₀ ρ)
    (fun z₀ => isOpenMap_proj T _ Metric.isOpen_ball) fun x _ => by
      obtain ⟨z, rfl⟩ := T.surj x
      exact mem_iUnion.2 ⟨z, z, Metric.mem_ball_self hρ, rfl⟩
  refine ⟨t, fun x => ?_⟩
  obtain ⟨z₀, hz₀, z, hz, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  exact ⟨z₀, hz₀, z, hz, hx⟩

/-- **Bounded geometry on the path**, with a constant that depends on the surface and on the bound for the
given metric only. -/
lemma exists_geom (A : ℝ) : ∃ A' : ℝ, ∀ (h : SurfMetric R.X) (μ : Measure R.X), BoundedGeom A h μ →
    h.IsArea μ → μ.real univ = 2 * Real.pi →
    (∀ χ, HolChart χ → ∀ z ∈ χ.target, R.h.dens χ z ≤ A * h.dens χ z ∧ h.dens χ z ≤ A * R.h.dens χ z) →
    ∀ s, Nonempty (BoundedGeom A' (mix T.h h s) (mixArea T.area μ s)) ∧
      ∀ χ, HolChart χ → ∀ z ∈ χ.target, R.h.dens χ z ≤ A' * (mix T.h h s).dens χ z ∧
        (mix T.h h s).dens χ z ≤ A' * R.h.dens χ z := by
  by_cases hA1 : 1 ≤ A
  swap
  · exact ⟨1, fun h μ g => absurd g.A_one hA1⟩
  have hA : 0 < A := one_pos.trans_le hA1
  have hpi := Real.pi_pos
  have hV := vol_pos T
  -- comparison with the reference metric
  obtain ⟨B₁, hB₁, hb₁⟩ := exists_cmp R.h T.h
  obtain ⟨B₂, hB₂, hb₂⟩ := exists_cmp T.h R.h
  set B := max 1 (max B₁ B₂) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBB₁ : B₁ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBB₂ : B₂ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  set C := A * B with hC
  have hAC : A ≤ C := le_mul_of_one_le_right hA.le hB1
  have hBC : B ≤ C := le_mul_of_one_le_left (by linarith) hA1
  have hC1 : 1 ≤ C := hA1.trans hAC
  have hC0 : 0 < C := one_pos.trans_le hC1
  set τ := 2 * Real.pi / vol T with hτ
  have hτ0 : 0 < τ := by positivity
  set c₁ := τ / C with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hc₁τ : c₁ ≤ τ := div_le_self hτ0.le hC1
  obtain ⟨G, hG0, hG⟩ := exists_grad_bound T hA (mul_pos hC0 hτ0)
  obtain ⟨r₀, hr₀, hinj⟩ := exists_inj T
  set ρ := r₀ / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  have h4ρ : 4 * ρ = r₀ := by rw [hρdef]; ring
  obtain ⟨t, ht⟩ := exists_cover T hρ
  set Γ := ((A * (C * τ) * (C * τ) + 4 * G ^ 2 / c₁) / c₁ + 4 * G ^ 2 / c₁ ^ 2) / c₁ with hΓ
  set Z := A * A / (ρ ^ 2 * c₁) with hZ
  have hZ0 : 0 < Z := by positivity
  obtain ⟨A', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ((Filter.eventually_ge_atTop (1 : ℝ)).and
    ((Filter.eventually_ge_atTop (1 / (ρ ^ 2 * c₁))).and
    ((Filter.eventually_ge_atTop (ρ ^ 2 * (C * τ))).and
    ((Filter.eventually_ge_atTop (ρ ^ 2 * G * ρ)).and ((Filter.eventually_ge_atTop Γ).and
    ((Filter.eventually_ge_atTop (2 * Real.pi)).and ((Filter.eventually_ge_atTop (A * C)).and
    ((Filter.eventually_ge_atTop (A * (4 * (A * (C * τ)) * ρ ^ 2))).and
      (Filter.eventually_gt_atTop Z))))))))).exists
  have hA'0 : 0 < A' := one_pos.trans_le h1
  have hCA' : C ≤ A' := (le_mul_of_one_le_left hC0.le hA1).trans h7
  have hAA' : A ≤ A' := hAC.trans hCA'
  refine ⟨A', fun h μ g hμ hμ2 hcmp s => ?_⟩
  have hs3 : (0 : ℝ) ≤ s := s.2.1
  have hs4 : (0 : ℝ) ≤ 1 - s := sub_nonneg.2 s.2.2
  have hs5 : (s : ℝ) ≤ 1 := s.2.2
  -- all metrics are comparable
  have hTh (χ) (hχ : HolChart χ) (z) (hz : z ∈ χ.target) : T.h.dens χ z ≤ C * h.dens χ z := by
    have e1 := (R.h.pos χ hχ z hz).le
    calc T.h.dens χ z ≤ B₂ * R.h.dens χ z := hb₂ χ hχ z hz
      _ ≤ B * (A * h.dens χ z) := mul_le_mul hBB₂ (hcmp χ hχ z hz).1 e1 (by linarith)
      _ = _ := by rw [hC]; ring
  have hhT (χ) (hχ : HolChart χ) (z) (hz : z ∈ χ.target) : h.dens χ z ≤ C * T.h.dens χ z := by
    have e1 := (T.h.pos χ hχ z hz).le
    calc h.dens χ z ≤ A * R.h.dens χ z := (hcmp χ hχ z hz).2
      _ ≤ A * (B * T.h.dens χ z) := by
          refine mul_le_mul_of_nonneg_left ((hb₁ χ hχ z hz).trans ?_) hA.le
          exact mul_le_mul_of_nonneg_right hBB₁ e1
      _ = _ := by rw [hC]; ring
  have hmix_ge {χ : OpenPartialHomeomorph R.X ℂ} {z a K : ℝ} {w : ℂ} (hK : 0 ≤ K)
      (e1 : a ≤ K * T.h.dens χ w) (e2 : a ≤ K * h.dens χ w) : a ≤ K * (mix T.h h s).dens χ w := by
    have e3 := mul_le_mul_of_nonneg_left e1 hs4
    have e4 := mul_le_mul_of_nonneg_left e2 hs3
    rw [mix_dens]
    calc a = (1 - s) * a + s * a := by ring
      _ ≤ (1 - s) * (K * T.h.dens χ w) + s * (K * h.dens χ w) := add_le_add e3 e4
      _ = _ := by ring
  have hhm (χ) (hχ : HolChart χ) (z) (hz : z ∈ χ.target) : h.dens χ z ≤ C * (mix T.h h s).dens χ z := by
    refine hmix_ge (z := 0) hC0.le (hhT χ hχ z hz) ?_
    exact le_mul_of_one_le_left (h.pos χ hχ z hz).le hC1
  have hup (z : ℂ) : pull T h z ≤ C * τ := by
    rw [hτ, ← pull_flat (T := T) (z := z)]; exact pull_le hhT z
  have hlow (z : ℂ) : c₁ ≤ pull T h z := by
    rw [hc₁, div_le_iff₀ hC0, mul_comm, hτ, ← pull_flat (T := T) (z := z)]; exact pull_le hTh z
  have hmp (z : ℂ) : pull T (mix T.h h s) z = (1 - s) * τ + s * pull T h z := by
    rw [mix_pull, pull_flat]
  have hmlow (z : ℂ) : c₁ ≤ pull T (mix T.h h s) z := by
    have e1 := mul_le_mul_of_nonneg_left hc₁τ hs4
    have e2 := mul_le_mul_of_nonneg_left (hlow z) hs3
    rw [hmp]; linarith
  have hmup (z : ℂ) : pull T (mix T.h h s) z ≤ C * τ := by
    have e1 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hτ0.le hC1) hs4
    have e2 := mul_le_mul_of_nonneg_left (hup z) hs3
    rw [hmp]; linarith
  have hGh := hG h μ g hup
  have hmlip (z z' : ℂ) : |pull T (mix T.h h s) z - pull T (mix T.h h s) z'| ≤ G * ‖z - z'‖ := by
    have e1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := pull T h) (x := z') (y := z)
      (fun ζ _ => (pull_contDiff (T := T) (h := h)).differentiable (by simp) ζ) (fun ζ _ => hGh ζ)
      (mem_univ _) (mem_univ _)
    rw [Real.norm_eq_abs] at e1
    rw [hmp, hmp, show (1 - (s : ℝ)) * τ + s * pull T h z - ((1 - s) * τ + s * pull T h z') =
      s * (pull T h z - pull T h z') by ring, abs_mul, abs_of_nonneg hs3]
    calc (s : ℝ) * |pull T h z - pull T h z'| ≤ 1 * (G * ‖z - z'‖) :=
          mul_le_mul hs5 e1 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine ⟨?_, fun χ hχ z hz => ⟨?_, ?_⟩⟩
  swap
  · have e1 := (R.h.pos χ hχ z hz).le
    have e3 := ((mix T.h h s).pos χ hχ z hz).le
    refine (hmix_ge (z := 0) hC0.le ?_ ?_).trans (mul_le_mul_of_nonneg_right hCA' e3)
    · exact (hb₁ χ hχ z hz).trans
        (mul_le_mul_of_nonneg_right (hBB₁.trans hBC) (T.h.pos χ hχ z hz).le)
    · exact (hcmp χ hχ z hz).1.trans (mul_le_mul_of_nonneg_right hAC (h.pos χ hχ z hz).le)
  swap
  · have e1 := (R.h.pos χ hχ z hz).le
    have e2 := mul_le_mul_of_nonneg_left ((hb₂ χ hχ z hz).trans
      (mul_le_mul_of_nonneg_right ((hBB₂.trans hBC).trans hCA') e1)) hs4
    have e3 := mul_le_mul_of_nonneg_left ((hcmp χ hχ z hz).2.trans
      (mul_le_mul_of_nonneg_right hAA' e1)) hs3
    rw [mix_dens]
    linarith
  -- the flat charts
  have hex (z₀ : ℂ) := exists_chart (T := T) (z₀ := z₀) hρ (by rw [h4ρ]; exact hinj z₀)
  choose ch hch htar hsym using hex
  have h34 : Metric.closedBall (0 : ℂ) 3 ⊆ Metric.ball 0 4 := Metric.closedBall_subset_ball (by norm_num)
  have hdens (z₀ : ℂ) {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 3) :
      (mix T.h h s).dens (ch z₀) w = ρ ^ 2 * pull T (mix T.h h s) (ρ * w + z₀) :=
    dens_flat hρ (hch z₀) (htar z₀) (hsym z₀) (h34 hw)
  have hgraddens (χ) (hχ : HolChart χ) (z) (hz : z ∈ χ.target) :
      A * h.dens χ z ≤ A' * (mix T.h h s).dens χ z := by
    calc A * h.dens χ z ≤ A * (C * (mix T.h h s).dens χ z) :=
          mul_le_mul_of_nonneg_left (hhm χ hχ z hz) hA.le
      _ = A * C * (mix T.h h s).dens χ z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h7 ((mix T.h h s).pos χ hχ z hz).le
  refine ⟨{
    K := t
    ch := fun z₀ => ch z₀
    ch_hol := fun z₀ => hch z₀
    disc := fun z₀ => by rw [htar]; exact h34
    cover := fun x => ?_
    A_one := h1
    dens_lower := fun z₀ w hw => ?_
    dens_upper := fun z₀ w hw => ?_
    dens_lip := fun z₀ w hw w' hw' => ?_
    gauss := fun χ hχ z hz => (gauss_mix T hc₁0 hA.le g.gauss hlow hup hGh s hmlow χ hχ z hz).trans
      (mul_le_mul_of_nonneg_right h5 ((mix T.h h s).pos χ hχ z hz).le)
    area := by rw [mixArea_univ (by positivity) T.area_eq hμ2]; exact h6
    J := g.J
    F := g.F
    smooth := g.smooth
    card := g.card.trans hAA'
    grad := fun χ hχ z hz => (g.grad χ hχ z hz).trans (hgraddens χ hχ z hz)
    lap := fun χ hχ z hz j => (g.lap χ hχ z hz j).trans (hgraddens χ hχ z hz)
    lip := fun z₀ w hw w' hw' => ?_
    near := fun z₀ x hx hxb y hD => ?_ }⟩
  · obtain ⟨z₀, hz₀, z, hz, hx⟩ := ht x
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have e1 : (z - z₀) / ρ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ]
      exact mem_ball_iff_norm.1 hz
    have e2 : (z - z₀) / ρ ∈ (ch z₀).target := by
      rw [htar]; exact Metric.ball_subset_ball (by norm_num) e1
    have e3 : (ch z₀).symm ((z - z₀) / ρ) = x := by
      rw [hsym, mul_div_cancel₀ _ hρ', sub_add_cancel, hx]
    refine ⟨⟨z₀, hz₀⟩, ?_, ?_⟩
    · rw [← e3]; exact (ch z₀).map_target e2
    · change ch z₀ x ∈ _
      rw [← e3, (ch z₀).right_inv e2]; exact e1
  · rw [hdens _ hw]
    calc 1 / A' ≤ 1 / (1 / (ρ ^ 2 * c₁)) := one_div_le_one_div_of_le (by positivity) h2
      _ = ρ ^ 2 * c₁ := one_div_one_div _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmlow _) (sq_nonneg _)
  · rw [hdens _ hw]
    exact (mul_le_mul_of_nonneg_left (hmup _) (sq_nonneg _)).trans h3
  · rw [hdens _ hw, hdens _ hw', ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have e1 := hmlip (ρ * w + z₀) (ρ * w' + z₀)
    rw [add_sub_add_right_eq_sub, ← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg hρ.le] at e1
    calc _ ≤ ρ ^ 2 * (G * (ρ * ‖w - w'‖)) := mul_le_mul_of_nonneg_left e1 (sq_nonneg _)
      _ = ρ ^ 2 * G * ρ * ‖w - w'‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
  · simp only [hsym]
    have e1 (j : g.J) : (g.F j (T.π (ρ * w + z₀)) - g.F j (T.π (ρ * w' + z₀))) ^ 2 ≤
        4 * (A * (C * τ)) * ρ ^ 2 * ‖w - w'‖ ^ 2 := by
      refine (F_lip g hup j _ _).trans (le_of_eq ?_)
      rw [add_sub_add_right_eq_sub, ← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
      ring
    calc _ ≤ ∑ _j : g.J, 4 * (A * (C * τ)) * ρ ^ 2 * ‖w - w'‖ ^ 2 := Finset.sum_le_sum fun j _ => e1 j
      _ = (Fintype.card g.J : ℝ) * (4 * (A * (C * τ)) * ρ ^ 2 * ‖w - w'‖ ^ 2) := by simp
      _ ≤ A * (4 * (A * (C * τ)) * ρ ^ 2 * ‖w - w'‖ ^ 2) :=
          mul_le_mul_of_nonneg_right g.card (by positivity)
      _ = A * (4 * (A * (C * τ)) * ρ ^ 2) * ‖w - w'‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
  · have e0 : 0 ≤ ∑ j, (g.F j x - g.F j y) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e1 : Z * ∑ j, (g.F j x - g.F j y) ^ 2 < 1 := by
      calc Z * ∑ j, (g.F j x - g.F j y) ^ 2 ≤ Z * (1 / A') := mul_le_mul_of_nonneg_left hD hZ0.le
        _ < 1 := by rw [mul_one_div, div_lt_one hA'0]; exact h9
    obtain ⟨e2, e3, e4⟩ := near_flatChart g hc₁0 hlow hρ (hch z₀) (htar z₀) (hsym z₀) hx hxb
      (hD.trans (one_div_le_one_div_of_le hA hAA')) e1
    exact ⟨e2, e3, e4.trans (mul_le_mul_of_nonneg_right h9.le e0)⟩

end geom

end FlatPath

/-- **The path from the flat metric.** -/
theorem exists_path {R : RefSurface} (T : FlatTorus R) (A : ℝ) : ∃ A' : ℝ, ∀ M : MagLine R A,
    ∃ p : MetricPath R A', p.L = M.L ∧ (p.line 1).toLineData = M.toLineData ∧ (p.line 0).h = T.h := by
  obtain ⟨A', hA'⟩ := FlatPath.exists_geom T A
  refine ⟨A', fun M => ?_⟩
  obtain ⟨U, hU, hU2⟩ := FlatPath.exists_pot T M.isArea M.area_eq (M.L ^ 2)
  have hG := hA' M.h M.area M.geom M.isArea M.area_eq M.cmp
  let p : MetricPath R A' :=
    { E := M.E
      j := M.j
      j_mem := M.j_mem
      j_meas := M.j_meas
      j_fin := M.j_fin
      w := fun s => FlatPath.tilt M.w hU (1 - s)
      h := fun s => FlatPath.mix T.h M.h s
      area := fun s => FlatPath.mixArea T.area M.area s
      isArea := fun s => FlatPath.mix_isArea T.isArea M.isArea s
      area_eq := fun s => FlatPath.mixArea_univ (by positivity) T.area_eq M.area_eq s
      geom := fun s => (hG s).1.some
      cmp := fun s => (hG s).2
      L := M.L
      L_pos := M.L_pos
      curv := fun s i z hz => by
        have h1 := M.curv i z hz
        have h2 := hU2 _ (M.E.chart_hol i) z hz
        simp only [SurfMetric.scale, one_mul] at h1 ⊢
        have h3 := le_antisymm h1.1 h1.2
        have h4 : (FlatPath.tilt M.w hU (1 - s)).curv i z =
            M.L ^ 2 * (FlatPath.mix T.h M.h s).dens (M.E.chart i) z := by
          rw [FlatPath.tilt_curv M.w hU _ i hz, h2, ← h3, FlatPath.mix_dens]
          ring
        exact ⟨h4.ge, h4.le⟩
      w_cont := fun i => by
        have h1 : ContinuousOn (fun q : unitInterval × ℂ => M.w.w i ((M.E.chart i).symm q.2))
            (univ ×ˢ (M.E.chart i).target) :=
          (M.w.smooth i).continuousOn.comp continuousOn_snd fun q hq => hq.2
        have h2 : ContinuousOn (fun q : unitInterval × ℂ => U ((M.E.chart i).symm q.2))
            (univ ×ˢ (M.E.chart i).target) :=
          (hU _ (M.E.chart_hol i)).continuousOn.comp continuousOn_snd fun q hq => hq.2
        have h3 : Continuous fun q : unitInterval × ℂ => (1 - (q.1 : ℝ)) := by fun_prop
        exact h1.mul (Real.continuous_exp.comp_continuousOn (h3.continuousOn.mul h2).neg)
      h_cont := fun χ hχ => by
        have h1 (h : SurfMetric R.X) : ContinuousOn (fun q : unitInterval × ℂ => h.dens χ q.2)
            (univ ×ˢ χ.target) :=
          (h.smooth χ hχ).continuousOn.comp continuousOn_snd fun q hq => hq.2
        have h2 : Continuous fun q : unitInterval × ℂ => (q.1 : ℝ) := by fun_prop
        exact ((continuous_const.sub h2).continuousOn.mul (h1 T.h)).add
          (h2.continuousOn.mul (h1 M.h)) }
  refine ⟨p, rfl, ?_, FlatPath.mix_zero T.h M.h⟩
  have hw : FlatPath.tilt M.w hU (1 - ((1 : unitInterval) : ℝ)) = M.w := by
    have h0 : 1 - ((1 : unitInterval) : ℝ) = 0 := by simp
    rw [h0]
    exact FlatPath.tilt_zero M.w hU
  have hν : ENNReal.ofReal (M.L ^ 2 / (2 * Real.pi)) • FlatPath.mixArea T.area M.area 1 = M.ν := by
    rw [FlatPath.mixArea_one, M.ν_eq]
  change (⟨M.E, FlatPath.tilt M.w hU (1 - ((1 : unitInterval) : ℝ)),
    ENNReal.ofReal (M.L ^ 2 / (2 * Real.pi)) • FlatPath.mixArea T.area M.area 1, M.j, M.j_mem, M.j_meas,
    M.j_fin⟩ : LineData R.X) = ⟨M.E, M.w, M.ν, M.j, M.j_mem, M.j_meas, M.j_fin⟩
  rw [hw, hν]

end LaughlinBerry
