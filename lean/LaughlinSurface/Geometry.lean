-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Kernel
public import LaughlinSurface.Charts
public import LaughlinSurface.DecayFamily
public import LaughlinDefs

@[expose] public section

/-!
# Bounded geometry

One constant `A` controls everything that the estimates use about a surface with its metric. All
constants below depend on `A` only, so they are uniform over all surfaces and metrics with the same
`A`, in particular over compact smooth families in one conformal class.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

namespace BoundedGeom

attribute [instance] fK fJ

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
  {A : ℝ} {h : SurfMetric X} {μ : Measure X}

/-- The square of the substitute for the distance. -/
def D (g : BoundedGeom A h μ) (x y : X) : ℝ := ∑ j, (g.F j x - g.F j y) ^ 2

/-- The substitute for the distance at the scale `L`. -/
def dist (g : BoundedGeom A h μ) (L : ℝ) (x y : X) : ℝ := L * √(g.D x y)

/-- The functions of the structure as a family. -/
def family (g : BoundedGeom A h μ) : SmoothFamily X where
  J := g.J
  F := g.F
  smooth := g.smooth

lemma family_bound (g : BoundedGeom A h μ) : g.family.Bound h A where
  pos := one_pos.trans_le g.A_one
  grad := g.grad
  lap := g.lap

lemma D_nonneg (g : BoundedGeom A h μ) (x y : X) : 0 ≤ g.D x y := g.family.D_nonneg x y

lemma dist_lt_one_iff (g : BoundedGeom A h μ) {L : ℝ} (hL : 0 < L) (x y : X) :
    g.dist L x y < 1 ↔ L ^ 2 * g.D x y < 1 := by
  have h0 : 0 ≤ g.dist L x y := mul_nonneg hL.le (Real.sqrt_nonneg _)
  rw [← sq_lt_one_iff₀ h0, dist, mul_pow, Real.sq_sqrt (g.D_nonneg x y)]

end BoundedGeom

/-- Every compact surface with a metric has bounded geometry for some constant. -/
theorem exists_boundedGeom {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [Nonempty X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
    (h : SurfMetric X) {μ : Measure X} (hμ : h.IsArea μ) :
    ∃ A, Nonempty (BoundedGeom A h μ) := by
  obtain ⟨e⟩ := exists_embedding (X := X)
  obtain ⟨C₁, hb⟩ := e.exists_bound h
  obtain ⟨C₂, -, hC₂⟩ := h.abs_log_dens_bdd
  have hdens := fun p : {p // p ∈ e.t} => h.eventually_dens (e.ch_hol p)
    (isCompact_closedBall (0 : ℂ) 3) (convex_closedBall 0 3) (e.ch_disc p)
  have hlip := fun p : {p // p ∈ e.t} => e.eventually_lip (p : X)
  have hnear := fun p : {p // p ∈ e.t} => e.eventually_near (p : X) p.2
  obtain ⟨A, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ((Filter.eventually_ge_atTop (1 : ℝ)).and
    ((Filter.eventually_ge_atTop C₁).and ((Filter.eventually_ge_atTop C₂).and
    ((Filter.eventually_ge_atTop (μ.real univ)).and
    ((Filter.eventually_ge_atTop (Fintype.card e.J : ℝ)).and
    ((Filter.eventually_all.2 hdens).and ((Filter.eventually_all.2 hlip).and
      (Filter.eventually_all.2 hnear)))))))).exists
  exact ⟨A, ⟨{
    K := {p // p ∈ e.t}
    ch := fun p => e.ch p
    ch_hol := fun p => e.ch_hol p
    disc := fun p => e.ch_disc p
    cover := fun x => by
      obtain ⟨p, hp, hx⟩ := e.ch_cover x
      exact ⟨⟨p, hp⟩, hx⟩
    A_one := h1
    dens_lower := fun p => (h6 p).1
    dens_upper := fun p => (h6 p).2.1
    dens_lip := fun p => (h6 p).2.2
    gauss := fun c hc z hz => (hC₂ c hc z hz).trans
      (mul_le_mul_of_nonneg_right h3 (h.pos c hc z hz).le)
    area := h4
    J := e.J
    F := e.F
    smooth := e.smooth
    card := h5
    grad := fun c hc z hz => (hb.grad c hc z hz).trans
      (mul_le_mul_of_nonneg_right h2 (h.pos c hc z hz).le)
    lap := fun c hc z hz j => (hb.lap c hc z hz j).trans
      (mul_le_mul_of_nonneg_right h2 (h.pos c hc z hz).le)
    lip := h7
    near := h8 }⟩⟩

/-- The local mean value bound with a constant that depends on `A` and `Λ` only. -/
theorem local_bound_geom (A : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ C, 0 < C ∧ ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
      [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X] (h : SurfMetric X) (μ : Measure X)
      (_ : h.IsArea μ) (g : BoundedGeom A h μ) (L : ℝ), 1 ≤ L → ∀ (E : HolLine X) (w : E.HermWeight),
      (∀ i, ∀ z ∈ (E.chart i).target, w.curv i z ≤ Λ * L ^ 2 * h.dens (E.chart i) z) →
      ∀ s, E.IsSection s → ∀ x, (∀ y, g.dist L x y < 1 → ∀ i, E.dbar s i y = 0) →
        w.nsq s x ≤ C * (L ^ 2 * ∫ y in {y | g.dist L x y < 1}, w.nsq s y ∂μ) := by
  by_cases hA1 : 1 ≤ A
  swap
  · exact ⟨1, one_pos, fun X _ _ _ _ _ _ _ h μ hμ g => absurd g.A_one hA1⟩
  have hA0 : 0 < A := by linarith
  set a : ℝ := 1 / (1 + A) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by rw [ha, div_le_one (by positivity)]; linarith
  have haK : A * a ^ 2 < 1 := by
    rw [ha, div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
    nlinarith
  refine ⟨Real.exp (Λ * A / 2 * a ^ 2) * A / (Real.pi * a ^ 2), by positivity, ?_⟩
  intro X _ _ _ _ _ _ _ h μ hμ g L hL E w hcurv s hs x hhol
  have : IsFiniteMeasure μ := h.finite_area hμ
  obtain ⟨p, hxs, hxb⟩ := g.cover x
  set c := g.ch p with hcdef
  have hc : HolChart c := g.ch_hol p
  have hBt : Metric.closedBall 0 3 ⊆ c.target := g.disc p
  have hcomp := isCompact_closedBall (0 : ℂ) 3
  have hdc : ContinuousOn (h.dens c) (Metric.closedBall 0 3) :=
    (h.smooth c hc).continuousOn.mono hBt
  let b : ContDiffBump (0 : ℂ) := ⟨2, 3, by norm_num, by norm_num⟩
  have hL0 : 0 < L := by linarith
  set z₀ := c x with hz₀
  set R := a / L with hR
  have hR0 : 0 < R := by positivity
  have hRr : R ≤ 1 := by
    rw [hR, div_le_iff₀ hL0]
    linarith
  have hball2 : Metric.ball z₀ R ⊆ Metric.closedBall (0 : ℂ) 2 := by
    intro z hz
    rw [Metric.mem_closedBall]
    have h1 := Metric.mem_ball.1 hz
    have h2 := Metric.mem_ball.1 hxb
    linarith [dist_triangle z z₀ 0]
  have h23 : Metric.closedBall (0 : ℂ) 2 ⊆ Metric.closedBall (0 : ℂ) 3 :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hball3 := hball2.trans h23
  have hz₀3 : z₀ ∈ Metric.closedBall (0 : ℂ) 3 := hball3 (Metric.mem_ball_self hR0)
  have hD (z : ℂ) (hz : z ∈ Metric.ball z₀ R) : L ^ 2 * g.D x (c.symm z) < 1 := by
    have h1 : g.D (c.symm z₀) (c.symm z) ≤ A * ‖z₀ - z‖ ^ 2 := g.lip p z₀ hz₀3 z (hball3 hz)
    rw [hz₀, c.left_inv hxs] at h1
    have h2 : ‖c x - z‖ ≤ a / L := by
      rw [← dist_eq_norm, dist_comm]; exact (Metric.mem_ball.1 hz).le
    have h3 : ‖c x - z‖ ^ 2 ≤ (a / L) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    calc L ^ 2 * g.D x (c.symm z) ≤ L ^ 2 * (A * (a / L) ^ 2) := by gcongr; exact h1.trans (by gcongr)
      _ = A * a ^ 2 := by field_simp
      _ < 1 := haK
  set B := Λ * A / 2 * L ^ 2 with hB
  set f : ℂ → ℝ := fun ζ => w.nsq s (c.symm ζ) * Real.exp (B * ‖ζ - z₀‖ ^ 2) with hf
  have hfs : ContDiffOn ℝ ∞ f c.target := by
    refine (w.nsq_smooth hs c hc).mul (ContDiff.contDiffOn ?_)
    exact Real.contDiff_exp.comp
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℂ))
  set v : ℂ → ℝ := fun ζ => b ζ * f ζ with hv
  have hvs : ContDiff ℝ ∞ v := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ c.target
    · exact b.contDiffAt.mul (hfs.contDiffAt (c.open_target.mem_nhds hz))
    · have h1 : z ∉ Metric.closedBall (0 : ℂ) 3 := fun h => hz (hBt h)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h1] with ζ hζ
      have h2 : b ζ = 0 := by
        apply b.zero_of_le_dist
        simp only [mem_compl_iff, Metric.mem_closedBall, not_le] at hζ
        exact hζ.le
      simp only [hv, h2, zero_mul]
  have hvf (z : ℂ) (hz : z ∈ Metric.ball z₀ R) : v z = f z := by
    simp only [hv]
    rw [b.one_of_mem_closedBall (hball2 hz), one_mul]
  have hΔ : ∀ z ∈ Metric.ball z₀ R, 0 ≤ Δ v z := by
    intro z hz
    have hev : v =ᶠ[𝓝 z] f := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with ζ hζ using hvf ζ hζ
    rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds]
    refine HolLine.laplacian_nsq_nonneg w hs hc h hcurv (hBt (hball3 hz)) ?_ ?_
    · have h1 : h.dens c z ≤ A := g.dens_upper p z (hball3 hz)
      calc Λ * L ^ 2 * h.dens c z ≤ Λ * L ^ 2 * A := by gcongr
        _ = 2 * B := by rw [hB]; ring
    · filter_upwards [Metric.isOpen_ball.mem_nhds hz] with ζ hζ
      exact hhol _ ((g.dist_lt_one_iff hL0 _ _).2 (hD ζ hζ))
  have hmean := subharmonic_disc_mean hvs hR0 hΔ
  have hvz₀ : v z₀ = w.nsq s x := by
    rw [hvf z₀ (Metric.mem_ball_self hR0)]
    simp [hf, hz₀, c.left_inv hxs]
  rw [hvz₀] at hmean
  -- compare the integral with the integral over the surface
  set Q := Real.exp (Λ * A / 2 * a ^ 2) with hQ
  have hnc : Continuous (w.nsq s) := w.continuous_nsq hs
  have hcs : ContinuousOn (fun z => h.dens c z * w.nsq s (c.symm z))
      (Metric.closedBall (0 : ℂ) 3) :=
    hdc.mul (hnc.comp_continuousOn (c.continuousOn_symm.mono hBt))
  have hint1 : IntegrableOn (fun z => h.dens c z * w.nsq s (c.symm z)) (Metric.ball z₀ R) :=
    (hcs.integrableOn_compact hcomp).mono_set hball3
  have hint2 : IntegrableOn v (Metric.ball z₀ R) :=
    (hvs.continuous.continuousOn.integrableOn_compact (isCompact_closedBall z₀ R)).mono_set
      Metric.ball_subset_closedBall
  have h1 : ∫ z in Metric.ball z₀ R, v z ≤
      Q * A * ∫ z in Metric.ball z₀ R, h.dens c z * w.nsq s (c.symm z) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint2 (hint1.const_mul _) Metric.isOpen_ball.measurableSet
      fun z hz => ?_
    rw [hvf z hz]
    have h2 : B * ‖z - z₀‖ ^ 2 ≤ Λ * A / 2 * a ^ 2 := by
      have h3 : ‖z - z₀‖ ≤ a / L := by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hz).le
      calc B * ‖z - z₀‖ ^ 2 ≤ Λ * A / 2 * L ^ 2 * (a / L) ^ 2 := by rw [hB]; gcongr
        _ = _ := by field_simp
    have h4 : 1 ≤ A * h.dens c z := by
      have h6 := g.dens_lower p z (hball3 hz)
      rwa [div_le_iff₀ hA0, mul_comm] at h6
    have h5 := w.nsq_nonneg s (c.symm z)
    calc f z ≤ w.nsq s (c.symm z) * Q :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) h5
      _ = 1 * (w.nsq s (c.symm z) * Q) := (one_mul _).symm
      _ ≤ A * h.dens c z * (w.nsq s (c.symm z) * Q) := by gcongr
      _ = _ := by ring
  rw [← hμ.setIntegral_eq hc Metric.isOpen_ball (hball3.trans hBt) hnc] at h1
  have h2 : ∫ y in c.source ∩ c ⁻¹' Metric.ball z₀ R, w.nsq s y ∂μ ≤
      ∫ y in {y | g.dist L x y < 1}, w.nsq s y ∂μ := by
    have hi : Integrable (w.nsq s) μ :=
      hnc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine setIntegral_mono_set hi.integrableOn
      (Filter.Eventually.of_forall fun y => w.nsq_nonneg s y) (Filter.Eventually.of_forall ?_)
    rintro y ⟨hy, hyb⟩
    have h3 := hD (c y) hyb
    rw [c.left_inv hy] at h3
    exact (g.dist_lt_one_iff hL0 _ _).2 h3
  have h3 := hmean.trans (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  have h4 : 0 < Real.pi * R ^ 2 := by positivity
  have h5 : w.nsq s x ≤ (Q * A * ∫ y in {y | g.dist L x y < 1}, w.nsq s y ∂μ) /
      (Real.pi * R ^ 2) := by
    rw [le_div_iff₀ h4]; linarith
  refine h5.trans (le_of_eq ?_)
  rw [hR]; field_simp

/-- Decay of the Bergman kernel with constants that depend on `A` and `Λ` only. -/
theorem bergman_decay_geom (F2 : DbarL2Estimate) (A : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ ε C L₀ : ℝ, 0 < ε ∧ 0 < C ∧ 1 ≤ L₀ ∧
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
      (h : SurfMetric X) (μ : Measure X) (_ : h.IsArea μ) (g : BoundedGeom A h μ)
      (L : ℝ) (hL : 0 < L ^ 2), L₀ ≤ L → ∀ (E : HolLine X) (w : E.HermWeight),
        w.CurvIn (h.scale (L ^ 2) hL) (3 / 4) Λ →
        ∀ i y k, HolLine.IsBergmanVector w (ENNReal.ofReal (L ^ 2) • μ) i y k →
          ∀ x, √(w.nsq k x) ≤ C * Real.exp (-(ε * g.dist L x y)) := by
  by_cases hA1 : 1 ≤ A
  swap
  · exact ⟨1, 1, 1, one_pos, one_pos, le_rfl,
      fun X _ _ _ _ _ _ _ _ h μ hμ g => absurd g.A_one hA1⟩
  have hA0 : 0 < A := one_pos.trans_le hA1
  obtain ⟨Cb, hCb0, hCb⟩ := local_bound_geom A hΛ
  obtain ⟨ε, C, L₀, hε, hC, hL₀, H⟩ :=
    HolLine.bergman_decay_family F2 Λ (C₁ := A) (n := A) (Cb := Cb) A hA0 hA0.le hCb0
  refine ⟨ε, C, L₀, hε, hC, hL₀, ?_⟩
  intro X _ _ _ _ _ _ _ _ h μ hμ g L hL hLL E w hw
  have hL1 : 1 ≤ L := hL₀.trans hLL
  have hL0 : 0 < L := one_pos.trans_le hL1
  refine H X h μ hμ g.family g.family_bound g.card
    (fun c hc z hz => (le_abs_self _).trans (g.gauss c hc z hz)) L hL hLL E w hw
    fun s hs x hx => ?_
  have h1 := hCb X h μ hμ g L hL1 E w (fun i z hz => by
    have := (hw i z hz).2; simp only [SurfMetric.scale] at this; linarith) s hs x
    fun y hy => hx y ((g.dist_lt_one_iff hL0 x y).1 hy)
  simp only [g.dist_lt_one_iff hL0] at h1
  exact h1

end LaughlinSurface
