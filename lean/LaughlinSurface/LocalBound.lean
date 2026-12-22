-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Embed
public import LaughlinSurface.SubMean

@[expose] public section

/-!
# The local mean value bound

If a section is holomorphic on a disc of physical radius of order one, its squared length at the
centre is at most a constant times its squared `L²` norm on the disc. The constant depends only on
an upper bound for the curvature.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

lemma laplacian_normSq_sub (z₀ z : ℂ) : Δ (fun ζ : ℂ => ‖ζ - z₀‖ ^ 2) z = 4 := by
  have hs : ContDiff ℝ 2 (fun ζ : ℂ => ‖ζ - z₀‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℂ
  have hg (ζ : ℂ) : DifferentiableAt ℂ (fun ζ : ℂ => ζ - z₀) ζ := by fun_prop
  have hd (ζ : ℂ) : deriv (fun ζ : ℂ => ζ - z₀) ζ = 1 := by simp
  apply Complex.ofReal_injective
  rw [laplacian_ofReal hs.contDiffAt, laplacian_eq_dC_dbarC (contDiffAt_ofReal hs.contDiffAt)]
  have h1 : (fun ζ : ℂ => ((‖ζ - z₀‖ ^ 2 : ℝ) : ℂ)) = fun ζ => (ζ - z₀) * conj (ζ - z₀) := by
    funext ζ; push_cast; rw [mul_conj']
  have h2 : dbarC (fun ζ => (ζ - z₀) * conj (ζ - z₀)) = fun ζ => ζ - z₀ := by
    funext ζ
    have h3 : DifferentiableAt ℝ (fun ζ : ℂ => conj (ζ - z₀)) ζ :=
      (conjCLE.differentiableAt).comp ζ ((hg ζ).restrictScalars ℝ)
    rw [dbarC_mul (F := fun ζ => ζ - z₀) ((hg ζ).restrictScalars ℝ) h3, dbarC_of_hol (hg ζ),
      dbarC_conj_hol (hg ζ), hd]
    simp
  rw [h1, h2, dC_of_hol (hg z), hd]
  norm_num

/-- Integrals over a coordinate region. -/
lemma SurfMetric.IsArea.setIntegral_eq [MeasurableSpace X] [BorelSpace X] {h : SurfMetric X}
    {μ : Measure X} (hμ : h.IsArea μ) {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c) {B : Set ℂ}
    (hB : IsOpen B) (hBt : B ⊆ c.target) {f : X → ℝ} (hf : Continuous f) :
    ∫ x in c.source ∩ c ⁻¹' B, f x ∂μ = ∫ z in B, h.dens c z * f (c.symm z) := by
  have hcm : AEMeasurable c (μ.restrict c.source) :=
    c.continuousOn.aemeasurable c.open_source.measurableSet
  have hSm : MeasurableSet (c.source ∩ c ⁻¹' B) :=
    (c.isOpen_inter_preimage hB).measurableSet
  have hd : ContinuousOn (h.dens c) B := (h.smooth c hc).continuousOn.mono hBt
  have e1 : (μ.restrict (c.source ∩ c ⁻¹' B)).map c =
      (volume.restrict B).withDensity (fun z => ENNReal.ofReal (h.dens c z)) := by
    have h1 := congrArg (fun ν : Measure ℂ => ν.restrict B) (hμ c hc)
    rwa [Measure.restrict_map_of_aemeasurable hcm hB.measurableSet,
      restrict_withDensity hB.measurableSet, Measure.restrict_restrict hB.measurableSet,
      inter_eq_left.2 hBt, Measure.restrict_restrict' c.open_source.measurableSet,
      inter_comm] at h1
  have hgm : AEStronglyMeasurable (fun z => f (c.symm z)) (volume.restrict B) :=
    (hf.comp_continuousOn (c.continuousOn_symm.mono hBt)).aestronglyMeasurable hB.measurableSet
  calc ∫ x in c.source ∩ c ⁻¹' B, f x ∂μ
      = ∫ x in c.source ∩ c ⁻¹' B, (fun z => f (c.symm z)) (c x) ∂μ :=
        setIntegral_congr_fun hSm fun x hx => by simp only [c.left_inv hx.1]
    _ = ∫ z, f (c.symm z) ∂((μ.restrict (c.source ∩ c ⁻¹' B)).map c) := by
        have h2 : AEStronglyMeasurable (fun z => f (c.symm z))
            ((μ.restrict (c.source ∩ c ⁻¹' B)).map c) := by
          rw [e1]; exact hgm.mono_ac (withDensity_absolutelyContinuous _ _)
        exact (integral_map (μ := μ.restrict (c.source ∩ c ⁻¹' B)) (φ := c)
          (f := fun z => f (c.symm z))
          (hcm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)) h2).symm
    _ = ∫ z in B, (ENNReal.ofReal (h.dens c z)).toReal • f (c.symm z) := by
        rw [e1]
        exact integral_withDensity_eq_integral_toReal_smul₀
          (hd.aemeasurable hB.measurableSet).ennreal_ofReal
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _
    _ = _ := setIntegral_congr_fun hB.measurableSet fun z hz => by
        simp only [smul_eq_mul]
        rw [ENNReal.toReal_ofReal (h.pos c hc z (hBt hz)).le]

namespace HolLine

variable {E : HolLine X}

lemma HermWeight.nsq_smooth (w : E.HermWeight) {s : E.ι → X → ℂ} (hs : E.IsSection s) :
    SmoothFun (w.nsq s) := by
  refine smoothFun_of_local fun x => ?_
  obtain ⟨i, hi⟩ := E.cover x
  refine ⟨E.chart i, E.chart_hol i, hi, ?_⟩
  have hn := (E.chart i).open_target.mem_nhds ((E.chart i).map_source hi)
  refine ContDiffAt.congr_of_eventuallyEq
    (((w.smooth i).contDiffAt hn).mul ((hs.contDiffAt i hi).norm_sq ℂ)) ?_
  filter_upwards [hn] with z hz
  exact w.nsq_eq hs ((E.chart i).map_target hz)

/-- The function `|s|² exp (A |z - z₀|²)` is subharmonic where `s` is holomorphic, once `A` is large
compared with the curvature. -/
lemma laplacian_nsq_nonneg (w : E.HermWeight) {s : E.ι → X → ℂ} (hs : E.IsSection s)
    {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c) (h : SurfMetric X) {κ A : ℝ} {z₀ z : ℂ}
    (hcurv : ∀ i, ∀ z ∈ (E.chart i).target, w.curv i z ≤ κ * h.dens (E.chart i) z)
    (hz : z ∈ c.target) (hA : κ * h.dens c z ≤ 2 * A)
    (hhol : ∀ᶠ ζ in 𝓝 z, ∀ i, E.dbar s i (c.symm ζ) = 0) :
    0 ≤ Δ (fun ζ => w.nsq s (c.symm ζ) * Real.exp (A * ‖ζ - z₀‖ ^ 2)) z := by
  set y := c.symm z with hy
  have hyc : y ∈ c.source := c.map_target hz
  obtain ⟨i, hi⟩ := E.cover y
  set c' := E.chart i with hc'
  have hcz : c y = z := c.right_inv hz
  have han := trans_analyticAt hc (E.chart_hol i) hyc hi
  rw [hcz] at han
  have hev := ev_trans (c' := c') hyc hi
  rw [hcz] at hev
  set φ : ℂ → ℂ := fun ζ => c' (c.symm ζ) with hφ
  have hφz : φ z = c' y := rfl
  have hz' : c' y ∈ c'.target := c'.map_source hi
  -- the component is holomorphic in the chart `c`
  have hf : AnalyticAt ℂ (fun ζ => s i (c.symm ζ)) z := by
    have h1 : ∀ᶠ ζ in 𝓝 z, DifferentiableAt ℂ (fun ζ => s i (c.symm ζ)) ζ := by
      filter_upwards [hhol, hev.eventually_nhds, han.eventually_analyticAt,
        c.open_target.mem_nhds hz] with ζ h2 h3 h4 h5
      have h6 := h3.self_of_nhds
      have h7 : DifferentiableAt ℝ (fun ξ => s i (c'.symm ξ)) (φ ζ) := hs.differentiableAt i h6.1.2
      have h8 : (fun ζ => s i (c.symm ζ)) =ᶠ[𝓝 ζ] fun ζ => (fun ξ => s i (c'.symm ξ)) (φ ζ) := by
        filter_upwards [h3] with ξ hξ
        simp only [hφ, hξ.2]
      have h9 : DifferentiableAt ℝ (fun ζ => (fun ξ => s i (c'.symm ξ)) (φ ζ)) ζ :=
        DifferentiableAt.comp (g := fun ξ => s i (c'.symm ξ)) (f := φ) ζ h7
          (h4.differentiableAt.restrictScalars ℝ)
      refine hol_of_dbarC (h9.congr_of_eventuallyEq h8) ?_
      rw [dbarC_congr h8, dbarC_comp_hol h7 h4.differentiableAt]
      have h10 := h2 i
      rw [dbar_of_mem s h6.1.2] at h10
      rw [show dbarC (fun ξ => s i (c'.symm ξ)) (φ ζ) = 0 from h10, mul_zero]
    obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1 h1
    exact DifferentiableOn.analyticAt (s := V) (fun ζ hζ => (hV ζ hζ).differentiableWithinAt)
      (hVo.mem_nhds hzV)
  -- the logarithm of the metric
  have hw : ContDiffAt ℝ 2 (fun ξ => Real.log (w.w i (c'.symm ξ))) (φ z) :=
    (((w.smooth i).contDiffAt (c'.open_target.mem_nhds hz')).log
      (w.pos i _ (c'.map_target hz')).ne').of_le (by simp)
  have hwφ : ContDiffAt ℝ 2 (fun ζ => Real.log (w.w i (c'.symm (φ ζ)))) z :=
    ContDiffAt.comp (g := fun ξ => Real.log (w.w i (c'.symm ξ))) (f := φ) z hw
      ((han.contDiffAt (n := 2)).restrict_scalars ℝ)
  have hq : ContDiffAt ℝ 2 (fun ζ : ℂ => A * ‖ζ - z₀‖ ^ 2) z :=
    contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).norm_sq ℂ)
  set H : ℂ → ℝ := (fun ζ => Real.log (w.w i (c'.symm (φ ζ)))) + fun ζ => A * ‖ζ - z₀‖ ^ 2 with hH
  have hHΔ : 0 ≤ Δ H z := by
    have e1 : Δ (fun ζ => Real.log (w.w i (c'.symm (φ ζ)))) z =
        Δ (fun ξ => Real.log (w.w i (c'.symm ξ))) (φ z) * ‖deriv φ z‖ ^ 2 :=
      laplacian_comp_hol (f := fun ξ => Real.log (w.w i (c'.symm ξ))) hw han
    have e2 : Δ (fun ζ : ℂ => A * ‖ζ - z₀‖ ^ 2) z = A * 4 := by
      have := InnerProductSpace.laplacian_smul (x := z) A
        (f := fun ζ : ℂ => ‖ζ - z₀‖ ^ 2) ((contDiffAt_id.sub contDiffAt_const).norm_sq ℂ)
      rw [laplacian_normSq_sub] at this
      exact this
    have e3 : w.curv i (φ z) = -(1 / 2) * Δ (fun ξ => Real.log (w.w i (c'.symm ξ))) (φ z) := by
      have h1 : (fun ξ => -Real.log (w.w i (c'.symm ξ))) =
        -(fun ξ => Real.log (w.w i (c'.symm ξ))) := rfl
      rw [HermWeight.curv, h1, InnerProductSpace.laplacian_neg, Pi.neg_apply]; ring
    have e4 := hcurv i (φ z) hz'
    have e5 := h.change c c' hc (E.chart_hol i) y ⟨hyc, hi⟩
    rw [hcz] at e5
    rw [hH, ContDiffAt.laplacian_add hwφ hq, e1, e2]
    have e6 : -(2 * κ * h.dens c' (φ z)) ≤ Δ (fun ξ => Real.log (w.w i (c'.symm ξ))) (φ z) := by
      rw [e3] at e4; linarith
    have e7 := mul_le_mul_of_nonneg_right e6 (sq_nonneg ‖deriv φ z‖)
    have e8 : 2 * κ * h.dens c' (φ z) * ‖deriv φ z‖ ^ 2 = 2 * (κ * h.dens c z) := by
      rw [e5, hφz]; ring
    linarith
  have hcongr : (fun ζ => w.nsq s (c.symm ζ) * Real.exp (A * ‖ζ - z₀‖ ^ 2)) =ᶠ[𝓝 z]
      fun ζ => ‖s i (c.symm ζ)‖ ^ 2 * Real.exp (H ζ) := by
    filter_upwards [hev] with ζ h1
    simp only [hH, Pi.add_apply, hφ]
    rw [w.nsq_eq hs h1.1.2, h1.2, Real.exp_add, Real.exp_log (w.pos i _ h1.1.2)]
    ring
  rw [(InnerProductSpace.laplacian_congr_nhds hcongr).eq_of_nhds]
  exact laplacian_normSq_exp_nonneg hf (hwφ.add hq) hHΔ

end HolLine

variable [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]

/-- The mean value bound at the points of one coordinate disc. -/
lemma local_bound_disc (h : SurfMetric X) {μ : Measure X} (hμ : h.IsArea μ) (e : Embedding X)
    {Λ : ℝ} (hΛ : 0 < Λ) (p : X) :
    ∃ C, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ (E : HolLine X) (w : E.HermWeight),
      (∀ i, ∀ z ∈ (E.chart i).target, w.curv i z ≤ Λ * L ^ 2 * h.dens (E.chart i) z) →
      ∀ s, E.IsSection s → ∀ x ∈ (chartAt ℂ p).source,
        chartAt ℂ p x ∈ Metric.ball (chartAt ℂ p p) (e.r p) →
        (∀ y, L ^ 2 * e.D x y < 1 → ∀ i, E.dbar s i y = 0) →
        w.nsq s x ≤ C * (L ^ 2 * ∫ y in {y | L ^ 2 * e.D x y < 1}, w.nsq s y ∂μ) := by
  have : IsFiniteMeasure μ := h.finite_area hμ
  set c := chartAt ℂ p with hcdef
  have hc : HolChart c := holChart_chartAt p
  have hr := e.r_pos p
  obtain ⟨K, hK0, hK⟩ := e.exists_lipschitz p
  have hBt := e.disc p
  have hcomp := isCompact_closedBall (c p) (3 * e.r p)
  have hdc : ContinuousOn (h.dens c) (Metric.closedBall (c p) (3 * e.r p)) :=
    (h.smooth c hc).continuousOn.mono hBt
  have hneB : (Metric.closedBall (c p) (3 * e.r p)).Nonempty :=
    ⟨c p, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨zm, hzm, hm⟩ := hcomp.exists_isMinOn hneB hdc
  obtain ⟨zM, hzM, hM⟩ := hcomp.exists_isMaxOn hneB hdc
  set m := h.dens c zm with hmdef
  set M := h.dens c zM with hMdef
  have hm0 : 0 < m := h.pos c hc _ (hBt hzm)
  have hM0 : 0 < M := h.pos c hc _ (hBt hzM)
  set a := min (e.r p) (1 / (1 + K)) with ha
  have ha0 : 0 < a := lt_min hr (by positivity)
  have haK : K * a ^ 2 < 1 := by
    have h1 : a ≤ 1 / (1 + K) := min_le_right _ _
    have h2 : a ^ 2 ≤ (1 / (1 + K)) ^ 2 := pow_le_pow_left₀ ha0.le h1 2
    have h3 : K * (1 / (1 + K)) ^ 2 < 1 := by
      rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left h2 hK0.le).trans_lt h3
  let b : ContDiffBump (c p) := ⟨2 * e.r p, 3 * e.r p, by linarith, by linarith⟩
  refine ⟨Real.exp (Λ * M / 2 * a ^ 2) / m / (Real.pi * a ^ 2), by positivity, ?_⟩
  intro L hL E w hcurv s hs x hxs hxb hhol
  have hL0 : 0 < L := by linarith
  set z₀ := c x with hz₀
  set R := a / L with hR
  have hR0 : 0 < R := by positivity
  have hRr : R ≤ e.r p := by
    rw [hR, div_le_iff₀ hL0]
    have : a ≤ e.r p := min_le_left _ _
    nlinarith
  have hball2 : Metric.ball z₀ R ⊆ Metric.closedBall (c p) (2 * e.r p) := by
    intro z hz
    rw [Metric.mem_closedBall]
    have h1 := Metric.mem_ball.1 hz
    have h2 := Metric.mem_ball.1 hxb
    linarith [dist_triangle z z₀ (c p)]
  have h23 : Metric.closedBall (c p) (2 * e.r p) ⊆ Metric.closedBall (c p) (3 * e.r p) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hball3 := hball2.trans h23
  have hz₀3 : z₀ ∈ Metric.closedBall (c p) (3 * e.r p) := hball3 (Metric.mem_ball_self hR0)
  have hD (z : ℂ) (hz : z ∈ Metric.ball z₀ R) : L ^ 2 * e.D x (c.symm z) < 1 := by
    have h1 := hK z₀ hz₀3 z (hball3 hz) hc
    rw [hz₀, c.left_inv hxs] at h1
    have h2 : ‖c x - z‖ ≤ a / L := by
      rw [← dist_eq_norm, dist_comm]; exact (Metric.mem_ball.1 hz).le
    have h3 : ‖c x - z‖ ^ 2 ≤ (a / L) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    calc L ^ 2 * e.D x (c.symm z) ≤ L ^ 2 * (K * (a / L) ^ 2) := by gcongr; exact h1.trans (by gcongr)
      _ = K * a ^ 2 := by field_simp
      _ < 1 := haK
  set A := Λ * M / 2 * L ^ 2 with hA
  set g : ℂ → ℝ := fun ζ => w.nsq s (c.symm ζ) * Real.exp (A * ‖ζ - z₀‖ ^ 2) with hg
  have hgs : ContDiffOn ℝ ∞ g c.target := by
    refine (w.nsq_smooth hs c hc).mul (ContDiff.contDiffOn ?_)
    exact Real.contDiff_exp.comp
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℂ))
  set v : ℂ → ℝ := fun ζ => b ζ * g ζ with hv
  have hvs : ContDiff ℝ ∞ v := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ c.target
    · exact b.contDiffAt.mul (hgs.contDiffAt (c.open_target.mem_nhds hz))
    · have h1 : z ∉ Metric.closedBall (c p) (3 * e.r p) := fun h => hz (hBt h)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h1] with ζ hζ
      have h2 : b ζ = 0 := by
        apply b.zero_of_le_dist
        simp only [mem_compl_iff, Metric.mem_closedBall, not_le] at hζ
        exact hζ.le
      simp only [hv, h2, zero_mul]
  have hvg (z : ℂ) (hz : z ∈ Metric.ball z₀ R) : v z = g z := by
    simp only [hv]
    rw [b.one_of_mem_closedBall (hball2 hz), one_mul]
  have hΔ : ∀ z ∈ Metric.ball z₀ R, 0 ≤ Δ v z := by
    intro z hz
    have hev : v =ᶠ[𝓝 z] g := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with ζ hζ using hvg ζ hζ
    rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds]
    refine HolLine.laplacian_nsq_nonneg w hs hc h hcurv (hBt (hball3 hz)) ?_ ?_
    · have h1 : h.dens c z ≤ M := hM (hball3 hz)
      calc Λ * L ^ 2 * h.dens c z ≤ Λ * L ^ 2 * M := by gcongr
        _ = 2 * A := by rw [hA]; ring
    · filter_upwards [Metric.isOpen_ball.mem_nhds hz] with ζ hζ
      exact hhol _ (hD ζ hζ)
  have hmean := subharmonic_disc_mean hvs hR0 hΔ
  have hvz₀ : v z₀ = w.nsq s x := by
    rw [hvg z₀ (Metric.mem_ball_self hR0)]
    simp [hg, hz₀, c.left_inv hxs]
  rw [hvz₀] at hmean
  -- compare the integral with the integral over the surface
  set Q := Real.exp (Λ * M / 2 * a ^ 2) with hQ
  have hnc : Continuous (w.nsq s) := w.continuous_nsq hs
  have hcs : ContinuousOn (fun z => h.dens c z * w.nsq s (c.symm z))
      (Metric.closedBall (c p) (3 * e.r p)) :=
    hdc.mul (hnc.comp_continuousOn (c.continuousOn_symm.mono hBt))
  have hint1 : IntegrableOn (fun z => h.dens c z * w.nsq s (c.symm z)) (Metric.ball z₀ R) :=
    (hcs.integrableOn_compact hcomp).mono_set hball3
  have hint2 : IntegrableOn v (Metric.ball z₀ R) :=
    (hvs.continuous.continuousOn.integrableOn_compact (isCompact_closedBall z₀ R)).mono_set
      Metric.ball_subset_closedBall
  have h1 : ∫ z in Metric.ball z₀ R, v z ≤
      Q / m * ∫ z in Metric.ball z₀ R, h.dens c z * w.nsq s (c.symm z) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint2 (hint1.const_mul _) Metric.isOpen_ball.measurableSet
      fun z hz => ?_
    rw [hvg z hz]
    have h2 : A * ‖z - z₀‖ ^ 2 ≤ Λ * M / 2 * a ^ 2 := by
      have h3 : ‖z - z₀‖ ≤ a / L := by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hz).le
      calc A * ‖z - z₀‖ ^ 2 ≤ Λ * M / 2 * L ^ 2 * (a / L) ^ 2 := by rw [hA]; gcongr
        _ = _ := by field_simp
    have h4 : m ≤ h.dens c z := hm (hball3 hz)
    have h5 := w.nsq_nonneg s (c.symm z)
    calc g z ≤ w.nsq s (c.symm z) * Q :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) h5
      _ = Q / m * (m * w.nsq s (c.symm z)) := by field_simp
      _ ≤ _ := by gcongr
  rw [← hμ.setIntegral_eq hc Metric.isOpen_ball (hball3.trans hBt) hnc] at h1
  have h2 : ∫ y in c.source ∩ c ⁻¹' Metric.ball z₀ R, w.nsq s y ∂μ ≤
      ∫ y in {y | L ^ 2 * e.D x y < 1}, w.nsq s y ∂μ := by
    have hi : Integrable (w.nsq s) μ :=
      hnc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine setIntegral_mono_set hi.integrableOn
      (Filter.Eventually.of_forall fun y => w.nsq_nonneg s y) (Filter.Eventually.of_forall ?_)
    rintro y ⟨hy, hyb⟩
    have h3 := hD (c y) hyb
    rwa [c.left_inv hy] at h3
  have h3 := hmean.trans (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  have h4 : 0 < Real.pi * R ^ 2 := by positivity
  have h5 : w.nsq s x ≤ (Q / m * ∫ y in {y | L ^ 2 * e.D x y < 1}, w.nsq s y ∂μ) /
      (Real.pi * R ^ 2) := by
    rw [le_div_iff₀ h4]; linarith
  refine h5.trans (le_of_eq ?_)
  rw [hR]; field_simp

/-- **The local mean value bound**, uniformly over the surface, the scale `L`, and all metrics on
holomorphic lines whose curvature is at most `Λ L²` times the reference area form. -/
theorem local_bound (h : SurfMetric X) {μ : Measure X} (hμ : h.IsArea μ) (e : Embedding X)
    {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ C, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ (E : HolLine X) (w : E.HermWeight),
      (∀ i, ∀ z ∈ (E.chart i).target, w.curv i z ≤ Λ * L ^ 2 * h.dens (E.chart i) z) →
      ∀ s, E.IsSection s → ∀ x, (∀ y, L ^ 2 * e.D x y < 1 → ∀ i, E.dbar s i y = 0) →
        w.nsq s x ≤ C * (L ^ 2 * ∫ y in {y | L ^ 2 * e.D x y < 1}, w.nsq s y ∂μ) := by
  choose C hC0 hC using local_bound_disc h hμ e hΛ
  refine ⟨∑ p ∈ e.t, C p + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun p _ => (hC0 p).le) one_pos, ?_⟩
  intro L hL E w hcurv s hs x hhol
  obtain ⟨p, hp, hxs, hxb⟩ := e.cover x
  refine (hC p L hL E w hcurv s hs x hxs hxb hhol).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · linarith [Finset.single_le_sum (f := C) (fun p _ => (hC0 p).le) hp]
  · exact mul_nonneg (sq_nonneg _) (integral_nonneg fun y => w.nsq_nonneg s y)

end LaughlinSurface
