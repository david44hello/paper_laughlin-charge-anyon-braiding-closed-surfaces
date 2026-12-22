-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Geometry

@[expose] public section

/-!
# Compact families of metrics have one common bound

A family of metrics in one conformal class that is continuous together with its derivatives up to order
two, and is parametrized by a compact space, has bounded geometry with one common constant.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

/-- A bound for the geometry can be replaced by a larger one. -/
theorem BoundedGeom.nonempty_mono {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [MeasurableSpace X] {A A' : ℝ} {h : SurfMetric X} {μ : Measure X} (g : BoundedGeom A h μ)
    (hA : A ≤ A') : Nonempty (BoundedGeom A' h μ) := by
  have hA0 : 0 < A := one_pos.trans_le g.A_one
  have hinv : 1 / A' ≤ 1 / A := one_div_le_one_div_of_le hA0 hA
  have hdens (c : OpenPartialHomeomorph X ℂ) (hc : HolChart c) (z : ℂ) (hz : z ∈ c.target) :
      A * h.dens c z ≤ A' * h.dens c z := mul_le_mul_of_nonneg_right hA (h.pos c hc z hz).le
  exact ⟨{
    K := g.K
    ch := g.ch
    ch_hol := g.ch_hol
    disc := g.disc
    cover := g.cover
    A_one := g.A_one.trans hA
    dens_lower := fun k z hz => hinv.trans (g.dens_lower k z hz)
    dens_upper := fun k z hz => (g.dens_upper k z hz).trans hA
    dens_lip := fun k z hz z' hz' => (g.dens_lip k z hz z' hz').trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    gauss := fun c hc z hz => (g.gauss c hc z hz).trans (hdens c hc z hz)
    area := g.area.trans hA
    J := g.J
    F := g.F
    smooth := g.smooth
    card := g.card.trans hA
    grad := fun c hc z hz => (g.grad c hc z hz).trans (hdens c hc z hz)
    lap := fun c hc z hz j => (g.lap c hc z hz j).trans (hdens c hc z hz)
    lip := fun k z hz z' hz' => (g.lip k z hz z' hz').trans
      (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
    near := fun k x hx hxb y hD => by
      obtain ⟨h1, h2, h3⟩ := g.near k x hx hxb y (hD.trans hinv)
      exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right hA
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩ }⟩

namespace FamilyGeom

section invariance

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

lemma contDiffOn_log_dens (h : SurfMetric X) {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c) :
    ContDiffOn ℝ ∞ (fun ζ => Real.log (h.dens c ζ)) c.target :=
  (h.smooth c hc).log fun z hz => (h.pos c hc z hz).ne'

/-- The Laplacian of the logarithm of the density changes like the density itself, because
`log |φ'|` is harmonic for a holomorphic change of coordinate `φ`. -/
lemma laplacian_log_dens_change (h : SurfMetric X) {c c' : OpenPartialHomeomorph X ℂ}
    (hc : HolChart c) (hc' : HolChart c') {x : X} (hx : x ∈ c.source) (hx' : x ∈ c'.source) :
    Δ (fun ζ => Real.log (h.dens c ζ)) (c x) =
      Δ (fun ζ => Real.log (h.dens c' ζ)) (c' x) *
        ‖deriv (fun z => c' (c.symm z)) (c x)‖ ^ 2 := by
  have hne := deriv_trans_ne h hc hc' hx hx'
  have hz' := c'.map_source hx'
  have han := trans_analyticAt hc hc' hx hx'
  set φ : ℂ → ℂ := fun z => c' (c.symm z) with hφ
  have hφx : φ (c x) = c' x := by simp only [hφ, c.left_inv hx]
  have hharm := AnalyticAt.harmonicAt_log_norm han.deriv hne
  have hF : ContDiffAt ℝ 2 (fun ζ => Real.log (h.dens c' ζ)) (φ (c x)) := by
    rw [hφx]
    exact ((contDiffOn_log_dens h hc').contDiffAt (c'.open_target.mem_nhds hz')).of_le (by simp)
  have hFφ : ContDiffAt ℝ 2 (fun ζ => Real.log (h.dens c' (φ ζ))) (c x) :=
    ContDiffAt.comp (g := fun ζ => Real.log (h.dens c' ζ)) (f := φ) (c x) hF
      ((han.contDiffAt (n := 2)).restrict_scalars ℝ)
  have hev : (fun ζ => Real.log (h.dens c ζ)) =ᶠ[𝓝 (c x)]
      (fun ζ => Real.log (h.dens c' (φ ζ))) + (2 : ℝ) • fun ζ => Real.log ‖deriv φ ζ‖ := by
    have hne' : ∀ᶠ ζ in 𝓝 (c x), deriv φ ζ ≠ 0 := han.deriv.continuousAt.eventually_ne hne
    filter_upwards [ev_trans (c' := c') hx hx', hne',
      c.open_target.mem_nhds (c.map_source hx)] with ζ h1 h2 h3
    have h4 := h.change c c' hc hc' _ h1.1
    rw [c.right_inv h3] at h4
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h4, Real.log_mul (h.pos c' hc' _ (c'.map_source h1.1.2)).ne'
      (pow_ne_zero 2 (norm_ne_zero_iff.2 h2)), Real.log_pow]
    push_cast; rfl
  have hsm : ContDiffAt ℝ 2 ((2 : ℝ) • fun ζ => Real.log ‖deriv φ ζ‖) (c x) :=
    hharm.1.const_smul (2 : ℝ)
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
    ContDiffAt.laplacian_add hFφ hsm,
    InnerProductSpace.laplacian_smul _ hharm.1, hharm.2.eq_of_nhds,
    laplacian_comp_hol (f := fun ζ => Real.log (h.dens c' ζ)) hF han, hφx]
  simp only [Pi.zero_apply, smul_zero, add_zero]

/-- The quotient of two densities does not depend on the chart. -/
lemma dens_div_change (h h' : SurfMetric X) {c c' : OpenPartialHomeomorph X ℂ}
    (hc : HolChart c) (hc' : HolChart c') {x : X} (hx : x ∈ c.source) (hx' : x ∈ c'.source) :
    h.dens c (c x) / h'.dens c (c x) = h.dens c' (c' x) / h'.dens c' (c' x) := by
  have hne := norm_ne_zero_iff.2 (deriv_trans_ne h hc hc' hx hx')
  rw [h.change c c' hc hc' x ⟨hx, hx'⟩, h'.change c c' hc hc' x ⟨hx, hx'⟩]
  exact mul_div_mul_right _ _ (pow_ne_zero 2 hne)

/-- A quantity that does not depend on the chart and is continuous in the parameter and the point is
bounded above, if the parameter space and the surface are compact. -/
lemma bdd_family_of_invariant [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] {P : Type}
    [TopologicalSpace P] [CompactSpace P] (Q : P → OpenPartialHomeomorph X ℂ → ℂ → ℝ)
    (inv : ∀ s c c', HolChart c → HolChart c' → ∀ x ∈ c.source ∩ c'.source,
      Q s c (c x) = Q s c' (c' x))
    (cont : ∀ c, HolChart c → ContinuousOn (fun q : P × ℂ => Q q.1 c q.2) (univ ×ˢ c.target)) :
    ∃ C, 0 < C ∧ ∀ s c, HolChart c → ∀ z ∈ c.target, Q s c z ≤ C := by
  have hq : Continuous fun q : P × X => Q q.1 (chartAt ℂ q.2) (chartAt ℂ q.2 q.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨s₀, x₀⟩
    set c := chartAt ℂ x₀ with hcdef
    have hc : HolChart c := holChart_chartAt x₀
    have hopen : IsOpen ((univ : Set P) ×ˢ c.source) := isOpen_univ.prod c.open_source
    have hmap : ContinuousOn (fun q : P × X => (q.1, c q.2)) (univ ×ˢ c.source) :=
      continuousOn_fst.prodMk (c.continuousOn.comp continuousOn_snd fun q hq => hq.2)
    have h1 : ContinuousOn (fun q : P × X => Q q.1 c (c q.2)) (univ ×ˢ c.source) :=
      (cont c hc).comp hmap fun q hq => ⟨mem_univ _, c.map_source hq.2⟩
    have h2 : ContinuousOn (fun q : P × X => Q q.1 (chartAt ℂ q.2) (chartAt ℂ q.2 q.2))
        (univ ×ˢ c.source) :=
      h1.congr fun q hq =>
        inv _ _ _ (holChart_chartAt q.2) hc q.2 ⟨mem_chart_source ℂ q.2, hq.2⟩
    exact h2.continuousAt (hopen.mem_nhds ⟨mem_univ _, mem_chart_source ℂ x₀⟩)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
  refine ⟨max C 1, by positivity, fun s c hc z hz => ?_⟩
  have hx := c.map_target hz
  have h1 := inv s c _ hc (holChart_chartAt (c.symm z)) (c.symm z) ⟨hx, mem_chart_source ℂ _⟩
  rw [c.right_inv hz] at h1
  rw [h1]
  exact ((le_abs_self _).trans (hC (s, c.symm z) (mem_univ _))).trans (le_max_left _ _)

end invariance

/-- The part of the surface that a chart maps to an open set `B` of finite area has area at most
`M · area B`, if the density is at most `M` on `B`. -/
lemma area_disc_le {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    [BorelSpace X] {h : SurfMetric X} {μ : Measure X} (hμ : h.IsArea μ)
    {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c) {B : Set ℂ} (hB : IsOpen B)
    (hBt : B ⊆ c.target) {M : ℝ} (hM : ∀ z ∈ B, h.dens c z ≤ M) :
    μ (c.source ∩ c ⁻¹' B) ≤ ENNReal.ofReal M * volume B := by
  have hcm : AEMeasurable c (μ.restrict c.source) :=
    c.continuousOn.aemeasurable c.open_source.measurableSet
  have e1 : (μ.restrict c.source).map c B = μ (c.source ∩ c ⁻¹' B) := by
    rw [Measure.map_apply_of_aemeasurable hcm hB.measurableSet, Measure.restrict_apply'
      c.open_source.measurableSet, inter_comm]
  rw [← e1, hμ c hc, withDensity_apply _ hB.measurableSet,
    Measure.restrict_restrict hB.measurableSet, inter_eq_left.2 hBt]
  calc ∫⁻ z in B, ENNReal.ofReal (h.dens c z)
      ≤ ∫⁻ _ in B, ENNReal.ofReal M :=
        setLIntegral_mono' hB.measurableSet fun z hz => ENNReal.ofReal_le_ofReal (hM z hz)
    _ = ENNReal.ofReal M * volume B := by simp

end FamilyGeom

/-- A family of metrics in one conformal class whose densities are continuous in the parameter and the
point, together with their derivatives up to the order that enters the curvature. -/
structure ContFamily {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {P : Type}
    [TopologicalSpace P] (H : P → SurfMetric X) : Prop where
  dens : ∀ c, HolChart c →
    ContinuousOn (fun q : P × ℂ => (H q.1).dens c q.2) (univ ×ˢ c.target)
  deriv : ∀ c, HolChart c →
    ContinuousOn (fun q : P × ℂ => fderiv ℝ ((H q.1).dens c) q.2) (univ ×ˢ c.target)
  lap : ∀ c, HolChart c →
    ContinuousOn (fun q : P × ℂ => Δ (fun ζ => Real.log ((H q.1).dens c ζ)) q.2) (univ ×ˢ c.target)

namespace FamilyGeom

section family

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {P : Type} [TopologicalSpace P]
  [CompactSpace P] {H : P → SurfMetric X}

/-- The densities of a compact family on a compact convex set in a chart: common bounds and a common
Lipschitz constant. -/
lemma eventually_dens (hH : ContFamily H) {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c)
    {K : Set ℂ} (hK : IsCompact K) (hconv : Convex ℝ K) (hKc : K ⊆ c.target) :
    ∀ᶠ A : ℝ in Filter.atTop, ∀ s, (∀ z ∈ K, 1 / A ≤ (H s).dens c z) ∧
      (∀ z ∈ K, (H s).dens c z ≤ A) ∧
      ∀ z ∈ K, ∀ z' ∈ K, |(H s).dens c z - (H s).dens c z'| ≤ A * ‖z - z'‖ := by
  have hPK : IsCompact ((univ : Set P) ×ˢ K) := isCompact_univ.prod hK
  have hsub : (univ : Set P) ×ˢ K ⊆ univ ×ˢ c.target := prod_mono_right hKc
  have hcont := (hH.dens c hc).mono hsub
  obtain ⟨m, hm0, hm⟩ := hPK.exists_forall_le' hcont (a := 0)
    fun q hq => (H q.1).pos c hc q.2 (hKc hq.2)
  obtain ⟨M, hM⟩ := hPK.exists_bound_of_continuousOn hcont
  obtain ⟨N, hN⟩ := hPK.exists_bound_of_continuousOn ((hH.deriv c hc).mono hsub)
  filter_upwards [Filter.eventually_ge_atTop (1 / m), Filter.eventually_ge_atTop M,
    Filter.eventually_ge_atTop N] with A h1 h2 h3 s
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz z' hz' => ?_⟩
  · refine le_trans ?_ (hm (s, z) ⟨mem_univ _, hz⟩)
    have h4 : 0 < 1 / m := by positivity
    calc 1 / A ≤ 1 / (1 / m) := one_div_le_one_div_of_le h4 h1
      _ = m := one_div_one_div m
  · exact (le_abs_self _).trans ((hM (s, z) ⟨mem_univ _, hz⟩).trans h2)
  · exact hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := (H s).dens c) (C := A)
      (fun ζ hζ => ((H s).contDiffAt hc (hKc hζ)).differentiableAt (by simp))
      (fun ζ hζ => (hN (s, ζ) ⟨mem_univ _, hζ⟩).trans h3) hz' hz

variable [CompactSpace X] [IsManifold 𝓘(ℂ) ω X]

/-- The Gauss curvatures of a compact family have a common bound, in all charts at once. -/
lemma exists_gauss (hH : ContFamily H) : ∃ C, 0 < C ∧ ∀ s c, HolChart c → ∀ z ∈ c.target,
    |Δ (fun ζ => Real.log ((H s).dens c ζ)) z| ≤ C * (H s).dens c z := by
  obtain ⟨C, hC, hb⟩ := bdd_family_of_invariant
    (fun s c z => |Δ (fun ζ => Real.log ((H s).dens c ζ)) z| / (H s).dens c z)
    (by
      rintro s c c' hc hc' x ⟨hx, hx'⟩
      have hne := norm_ne_zero_iff.2 (deriv_trans_ne (H s) hc hc' hx hx')
      rw [laplacian_log_dens_change (H s) hc hc' hx hx', (H s).change c c' hc hc' x ⟨hx, hx'⟩,
        abs_mul, abs_of_nonneg (sq_nonneg ‖_‖)]
      exact mul_div_mul_right _ _ (pow_ne_zero 2 hne))
    fun c hc => (hH.lap c hc).abs.div (hH.dens c hc) fun q hq => ((H q.1).pos c hc q.2 hq.2).ne'
  exact ⟨C, hC, fun s c hc z hz => (div_le_iff₀ ((H s).pos c hc z hz)).1 (hb s c hc z hz)⟩

/-- One metric is at most a constant times every metric of a compact family. -/
lemma exists_dens_le (hH : ContFamily H) (h : SurfMetric X) :
    ∃ C, 0 < C ∧ ∀ s c, HolChart c → ∀ z ∈ c.target, h.dens c z ≤ C * (H s).dens c z := by
  obtain ⟨C, hC, hb⟩ := bdd_family_of_invariant (fun s c z => h.dens c z / (H s).dens c z)
    (fun s c c' hc hc' x hx => dens_div_change h (H s) hc hc' hx.1 hx.2)
    fun c hc => ((h.smooth c hc).continuousOn.comp continuousOn_snd fun q hq => hq.2).div
      (hH.dens c hc) fun q hq => ((H q.1).pos c hc q.2 hq.2).ne'
  exact ⟨C, hC, fun s c hc z hz => (div_le_iff₀ ((H s).pos c hc z hz)).1 (hb s c hc z hz)⟩

/-- Every metric of a compact family is at most one common constant times a given metric. -/
lemma exists_le_dens (hH : ContFamily H) (h : SurfMetric X) :
    ∃ C, 0 < C ∧ ∀ s c, HolChart c → ∀ z ∈ c.target, (H s).dens c z ≤ C * h.dens c z := by
  obtain ⟨C, hC, hb⟩ := bdd_family_of_invariant (fun s c z => (H s).dens c z / h.dens c z)
    (fun s c c' hc hc' x hx => dens_div_change (H s) h hc hc' hx.1 hx.2)
    fun c hc => (hH.dens c hc).div ((h.smooth c hc).continuousOn.comp continuousOn_snd
      fun q hq => hq.2) fun q hq => (h.pos c hc q.2 hq.2).ne'
  exact ⟨C, hC, fun s c hc z hz => (div_le_iff₀ (h.pos c hc z hz)).1 (hb s c hc z hz)⟩

/-- The areas of a compact family are bounded. -/
lemma exists_area [T2Space X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] (hH : ContFamily H)
    {μ : P → Measure X} (hμ : ∀ s, (H s).IsArea (μ s)) : ∃ C, ∀ s, (μ s).real univ ≤ C := by
  obtain ⟨e⟩ := exists_embedding (X := X)
  have hdens := fun p : {p // p ∈ e.t} => eventually_dens hH (e.ch_hol p)
    (isCompact_closedBall (0 : ℂ) 3) (convex_closedBall 0 3) (e.ch_disc p)
  obtain ⟨M, hM⟩ := (Filter.eventually_all.2 hdens).exists
  have hB3 : Metric.ball (0 : ℂ) 1 ⊆ Metric.closedBall 0 3 :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  set T : ENNReal := ∑ _p : {p // p ∈ e.t},
    ENNReal.ofReal M * volume (Metric.ball (0 : ℂ) 1) with hT
  have hTfin : T ≠ ⊤ := by
    rw [hT]
    exact (ENNReal.sum_lt_top.2 fun _ _ =>
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top).ne
  refine ⟨T.toReal, fun s => ENNReal.toReal_mono hTfin ?_⟩
  have hcov : (univ : Set X) ⊆ ⋃ p : {p // p ∈ e.t},
      (e.ch p).source ∩ e.ch p ⁻¹' Metric.ball (0 : ℂ) 1 := by
    intro x _
    obtain ⟨p, hp, hx, hxb⟩ := e.ch_cover x
    exact mem_iUnion.2 ⟨⟨p, hp⟩, hx, hxb⟩
  calc μ s univ ≤ μ s (⋃ p : {p // p ∈ e.t},
        (e.ch p).source ∩ e.ch p ⁻¹' Metric.ball (0 : ℂ) 1) := measure_mono hcov
    _ ≤ ∑ p : {p // p ∈ e.t}, μ s ((e.ch p).source ∩ e.ch p ⁻¹' Metric.ball (0 : ℂ) 1) :=
        measure_iUnion_fintype_le _ _
    _ ≤ T := Finset.sum_le_sum fun p _ => area_disc_le (hμ s) (e.ch_hol p) Metric.isOpen_ball
        (hB3.trans (e.ch_disc p)) fun z hz => (hM p s).2.1 z (hB3 hz)

end family

end FamilyGeom

/-- **A compact family of metrics has one common bound** for the geometry, and with the same bound its metrics
are comparable with any given metric of the conformal class. -/
theorem exists_boundedGeom_family {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [Nonempty X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
    {P : Type} [TopologicalSpace P] [CompactSpace P] {H : P → SurfMetric X} (hH : ContFamily H)
    {μ : P → Measure X} (hμ : ∀ s, (H s).IsArea (μ s)) (h : SurfMetric X) :
    ∃ A, ∀ s, Nonempty (BoundedGeom A (H s) (μ s)) ∧ ∀ c, HolChart c → ∀ z ∈ c.target,
      h.dens c z ≤ A * (H s).dens c z ∧ (H s).dens c z ≤ A * h.dens c z := by
  rcases isEmpty_or_nonempty P with hP | ⟨⟨s₀⟩⟩
  · exact ⟨1, fun s => hP.elim s⟩
  obtain ⟨e⟩ := exists_embedding (X := X)
  obtain ⟨C₁, hb⟩ := e.exists_bound (H s₀)
  obtain ⟨R, hR0, hR⟩ := FamilyGeom.exists_dens_le hH (H s₀)
  obtain ⟨C₂, -, hC₂⟩ := FamilyGeom.exists_gauss hH
  obtain ⟨C₃, hC₃⟩ := FamilyGeom.exists_area hH hμ
  obtain ⟨C₄, -, hC₄⟩ := FamilyGeom.exists_dens_le hH h
  obtain ⟨C₅, -, hC₅⟩ := FamilyGeom.exists_le_dens hH h
  have hdens := fun p : {p // p ∈ e.t} => FamilyGeom.eventually_dens hH (e.ch_hol p)
    (isCompact_closedBall (0 : ℂ) 3) (convex_closedBall 0 3) (e.ch_disc p)
  have hlip := fun p : {p // p ∈ e.t} => e.eventually_lip (p : X)
  have hnear := fun p : {p // p ∈ e.t} => e.eventually_near (p : X) p.2
  obtain ⟨A, h1, h2, h3, h4, h9, h10, h5, h6, h7, h8⟩ := ((Filter.eventually_ge_atTop (1 : ℝ)).and
    ((Filter.eventually_ge_atTop (|C₁| * R)).and ((Filter.eventually_ge_atTop C₂).and
    ((Filter.eventually_ge_atTop C₃).and ((Filter.eventually_ge_atTop C₄).and
    ((Filter.eventually_ge_atTop C₅).and
    ((Filter.eventually_ge_atTop (Fintype.card e.J : ℝ)).and
    ((Filter.eventually_all.2 hdens).and ((Filter.eventually_all.2 hlip).and
      (Filter.eventually_all.2 hnear)))))))))).exists
  have hcomp (s : P) (c : OpenPartialHomeomorph X ℂ) (hc : HolChart c) (z : ℂ)
      (hz : z ∈ c.target) : C₁ * (H s₀).dens c z ≤ A * (H s).dens c z := by
    have hd := ((H s).pos c hc z hz).le
    calc C₁ * (H s₀).dens c z ≤ |C₁| * (H s₀).dens c z :=
          mul_le_mul_of_nonneg_right (le_abs_self _) ((H s₀).pos c hc z hz).le
      _ ≤ |C₁| * (R * (H s).dens c z) :=
          mul_le_mul_of_nonneg_left (hR s c hc z hz) (abs_nonneg _)
      _ = |C₁| * R * (H s).dens c z := by ring
      _ ≤ A * (H s).dens c z := mul_le_mul_of_nonneg_right h2 hd
  refine ⟨A, fun s => ⟨⟨?_⟩, fun c hc z hz =>
    ⟨(hC₄ s c hc z hz).trans (mul_le_mul_of_nonneg_right h9 ((H s).pos c hc z hz).le),
      (hC₅ s c hc z hz).trans (mul_le_mul_of_nonneg_right h10 (h.pos c hc z hz).le)⟩⟩⟩
  exact {
    K := {p // p ∈ e.t}
    ch := fun p => e.ch p
    ch_hol := fun p => e.ch_hol p
    disc := fun p => e.ch_disc p
    cover := fun x => by
      obtain ⟨p, hp, hx⟩ := e.ch_cover x
      exact ⟨⟨p, hp⟩, hx⟩
    A_one := h1
    dens_lower := fun p => (h6 p s).1
    dens_upper := fun p => (h6 p s).2.1
    dens_lip := fun p => (h6 p s).2.2
    gauss := fun c hc z hz => (hC₂ s c hc z hz).trans
      (mul_le_mul_of_nonneg_right h3 ((H s).pos c hc z hz).le)
    area := (hC₃ s).trans h4
    J := e.J
    F := e.F
    smooth := e.smooth
    card := h5
    grad := fun c hc z hz => (hb.grad c hc z hz).trans (hcomp s c hc z hz)
    lap := fun c hc z hz j => (hb.lap c hc z hz j).trans (hcomp s c hc z hz)
    lip := h7
    near := h8 }

end LaughlinSurface
