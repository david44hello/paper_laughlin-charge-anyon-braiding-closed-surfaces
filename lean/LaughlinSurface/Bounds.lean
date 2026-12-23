-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Calculus2

@[expose] public section

/-!
# Bounds that do not depend on the chart

The gradient and the Laplacian of a smooth function, measured with the metric, do not depend on the
holomorphic chart. On a compact surface they are therefore bounded in all charts at once.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {c c' : OpenPartialHomeomorph X ℂ}

/-- A function that is smooth near each point in one holomorphic chart is smooth in all. -/
lemma smoothFun_of_local {f : X → ℝ} (H : ∀ x, ∃ c, HolChart c ∧ x ∈ c.source ∧
    ContDiffAt ℝ ∞ (fun z => f (c.symm z)) (c x)) : SmoothFun f := by
  intro c' hc' z hz
  obtain ⟨c, hc, hx, hf⟩ := H (c'.symm z)
  have hx' : c'.symm z ∈ c'.source := c'.map_target hz
  have h1 := trans_analyticAt hc' hc hx' hx
  rw [c'.right_inv hz] at h1
  have h2 : ContDiffAt ℝ ∞ (fun ζ => (fun ξ => f (c.symm ξ)) (c (c'.symm ζ))) z :=
    ContDiffAt.comp (g := fun ξ => f (c.symm ξ)) (f := fun ζ => c (c'.symm ζ)) z hf
      ((h1.contDiffAt (n := ∞)).restrict_scalars ℝ)
  have hev := ev_trans (c' := c) hx' hx
  rw [c'.right_inv hz] at hev
  refine (h2.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hev] with ζ hζ
  simp only [hζ.2]

/-- The value of a function in one chart near a point is its value in another chart after the change
of coordinates. -/
lemma ev_comp (f : X → ℝ) {x : X} (hx : x ∈ c.source) (hx' : x ∈ c'.source) :
    (fun z => f (c.symm z)) =ᶠ[𝓝 (c x)] fun z => (fun ζ => f (c'.symm ζ)) (c' (c.symm z)) := by
  filter_upwards [ev_trans hx hx'] with z hz
  simp only [hz.2]

section inv

variable {f : X → ℝ} {x : X}

lemma dbarC_change (hf : SmoothFun f) (hc : HolChart c) (hc' : HolChart c') (hx : x ∈ c.source)
    (hx' : x ∈ c'.source) :
    dbarC (fun z => (f (c.symm z) : ℂ)) (c x) =
      conj (deriv (fun z => c' (c.symm z)) (c x)) *
        dbarC (fun z => (f (c'.symm z) : ℂ)) (c' x) := by
  have h1 := trans_analyticAt hc hc' hx hx'
  have hz' := c'.map_source hx'
  have hF : DifferentiableAt ℝ (fun z => (f (c'.symm z) : ℂ)) (c' (c.symm (c x))) := by
    rw [c.left_inv hx]
    exact (contDiffAt_ofReal (hf.contDiffAt hc' hz')).differentiableAt (by simp)
  have hev : (fun z => (f (c.symm z) : ℂ)) =ᶠ[𝓝 (c x)]
      fun z => (fun ζ => (f (c'.symm ζ) : ℂ)) (c' (c.symm z)) := by
    filter_upwards [ev_trans hx hx'] with z hz
    simp only [hz.2]
  rw [dbarC_congr hev, dbarC_comp_hol hF h1.differentiableAt, c.left_inv hx]

lemma laplacian_change (hf : SmoothFun f) (hc : HolChart c) (hc' : HolChart c')
    (hx : x ∈ c.source) (hx' : x ∈ c'.source) :
    Δ (fun z => f (c.symm z)) (c x) =
      Δ (fun z => f (c'.symm z)) (c' x) * ‖deriv (fun z => c' (c.symm z)) (c x)‖ ^ 2 := by
  have h1 := trans_analyticAt hc hc' hx hx'
  have hz' := c'.map_source hx'
  have hF : ContDiffAt ℝ 2 (fun z => f (c'.symm z)) (c' (c.symm (c x))) := by
    rw [c.left_inv hx]
    exact (hf.contDiffAt hc' hz').of_le (by simp)
  rw [(InnerProductSpace.laplacian_congr_nhds (ev_comp f hx hx')).eq_of_nhds,
    laplacian_comp_hol hF h1, c.left_inv hx]

end inv

variable [CompactSpace X] [IsManifold 𝓘(ℂ) ω X]

/-- A continuous quantity that does not depend on the chart is bounded above. -/
lemma bdd_of_invariant (Q : OpenPartialHomeomorph X ℂ → ℂ → ℝ)
    (inv : ∀ c c', HolChart c → HolChart c' → ∀ x ∈ c.source ∩ c'.source, Q c (c x) = Q c' (c' x))
    (cont : ∀ c, HolChart c → ContinuousOn (Q c) c.target) :
    ∃ C, 0 < C ∧ ∀ c, HolChart c → ∀ z ∈ c.target, Q c z ≤ C := by
  have hq : Continuous fun x => Q (chartAt ℂ x) (chartAt ℂ x x) := by
    refine continuous_of_forall_chart fun x₀ => ⟨chartAt ℂ x₀, mem_chart_source ℂ x₀, ?_⟩
    refine ((cont _ (holChart_chartAt x₀)).comp (chartAt ℂ x₀).continuousOn
      fun y hy => (chartAt ℂ x₀).map_source hy).congr fun y hy => ?_
    exact inv _ _ (holChart_chartAt y) (holChart_chartAt x₀) y ⟨mem_chart_source ℂ y, hy⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
  refine ⟨max C 1, by positivity, fun c hc z hz => ?_⟩
  have hx := c.map_target hz
  have h1 := inv c _ hc (holChart_chartAt (c.symm z)) (c.symm z) ⟨hx, mem_chart_source ℂ _⟩
  rw [c.right_inv hz] at h1
  rw [h1]
  exact ((le_abs_self _).trans (hC _ (mem_univ _))).trans (le_max_left _ _)

/-- Gradient bound for a smooth function, in all charts at once. -/
lemma SmoothFun.grad_bdd (h : SurfMetric X) {f : X → ℝ} (hf : SmoothFun f) :
    ∃ C, 0 < C ∧ ∀ c, HolChart c → ∀ z ∈ c.target,
      ‖dbarC (fun ζ => (f (c.symm ζ) : ℂ)) z‖ ^ 2 ≤ C * h.dens c z := by
  have key : ∃ C, 0 < C ∧ ∀ c, HolChart c → ∀ z ∈ c.target,
      ‖dbarC (fun ζ => (f (c.symm ζ) : ℂ)) z‖ ^ 2 / h.dens c z ≤ C := by
    refine bdd_of_invariant
      (fun c z => ‖dbarC (fun ζ => (f (c.symm ζ) : ℂ)) z‖ ^ 2 / h.dens c z) ?_ ?_
    · rintro c c' hc hc' x ⟨hx, hx'⟩
      have hne := norm_ne_zero_iff.2 (deriv_trans_ne h hc hc' hx hx')
      have hd := (h.pos c' hc' _ (c'.map_source hx')).ne'
      rw [dbarC_change hf hc hc' hx hx', h.change c c' hc hc' x ⟨hx, hx'⟩, norm_mul, norm_conj]
      field_simp
    · intro c hc
      refine ContinuousOn.div ?_ (h.smooth c hc).continuousOn fun z hz => (h.pos c hc z hz).ne'
      exact ((contDiffOn_dbarC c.open_target
        (ofRealCLM.contDiff.comp_contDiffOn (hf c hc))).continuousOn.norm).pow 2
  obtain ⟨C, hC, H⟩ := key
  exact ⟨C, hC, fun c hc z hz => (div_le_iff₀ (h.pos c hc z hz)).1 (H c hc z hz)⟩

lemma continuousOn_laplacian {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContinuousOn (Δ f) U := by
  have h1 : ContinuousOn (fun z => (4 * dC (dbarC (fun ζ => (f ζ : ℂ))) z).re) U := by
    have h2 := contDiffOn_dC hU (contDiffOn_dbarC hU (ofRealCLM.contDiff.comp_contDiffOn hf))
    exact continuous_re.comp_continuousOn (continuousOn_const.mul h2.continuousOn)
  refine h1.congr fun z hz => ?_
  have h3 : ContDiffAt ℝ 2 f z := (hf.contDiffAt (hU.mem_nhds hz)).of_le (by simp)
  simp only
  rw [← laplacian_eq_dC_dbarC (contDiffAt_ofReal h3), ← laplacian_ofReal h3, ofReal_re]

/-- Laplacian bound for a smooth function, in all charts at once. -/
lemma SmoothFun.laplacian_bdd (h : SurfMetric X) {f : X → ℝ} (hf : SmoothFun f) :
    ∃ C, 0 < C ∧ ∀ c, HolChart c → ∀ z ∈ c.target,
      |Δ (fun ζ => f (c.symm ζ)) z| ≤ C * h.dens c z := by
  have key : ∃ C, 0 < C ∧ ∀ c, HolChart c → ∀ z ∈ c.target,
      |Δ (fun ζ => f (c.symm ζ)) z| / h.dens c z ≤ C := by
    refine bdd_of_invariant
      (fun c z => |Δ (fun ζ => f (c.symm ζ)) z| / h.dens c z) ?_ ?_
    · rintro c c' hc hc' x ⟨hx, hx'⟩
      have hne := norm_ne_zero_iff.2 (deriv_trans_ne h hc hc' hx hx')
      have hd := (h.pos c' hc' _ (c'.map_source hx')).ne'
      rw [laplacian_change hf hc hc' hx hx', h.change c c' hc hc' x ⟨hx, hx'⟩, abs_mul,
        abs_of_nonneg (sq_nonneg ‖_‖)]
      field_simp
    · intro c hc
      exact ((continuousOn_laplacian c.open_target (hf c hc)).abs).div (h.smooth c hc).continuousOn
        fun z hz => (h.pos c hc z hz).ne'
  obtain ⟨C, hC, H⟩ := key
  exact ⟨C, hC, fun c hc z hz => (div_le_iff₀ (h.pos c hc z hz)).1 (H c hc z hz)⟩

/-- The Gauss curvature is bounded: `½ Δ log dens ≤ C · dens` in all charts at once. -/
lemma SurfMetric.log_dens_bdd (h : SurfMetric X) :
    ∃ C, 0 < C ∧ ∀ c, HolChart c → ∀ z ∈ c.target,
      Δ (fun ζ => Real.log (h.dens c ζ)) z ≤ C * h.dens c z := by
  have hlog (c : OpenPartialHomeomorph X ℂ) (hc : HolChart c) :
      ContDiffOn ℝ ∞ (fun ζ => Real.log (h.dens c ζ)) c.target :=
    (h.smooth c hc).log fun z hz => (h.pos c hc z hz).ne'
  have key : ∃ C, 0 < C ∧ ∀ c, HolChart c → ∀ z ∈ c.target,
      Δ (fun ζ => Real.log (h.dens c ζ)) z / h.dens c z ≤ C := by
    refine bdd_of_invariant
      (fun c z => Δ (fun ζ => Real.log (h.dens c ζ)) z / h.dens c z) ?_ ?_
    · rintro c c' hc hc' x ⟨hx, hx'⟩
      have hne := deriv_trans_ne h hc hc' hx hx'
      have hnen := norm_ne_zero_iff.2 hne
      have hz' := c'.map_source hx'
      have hd := (h.pos c' hc' _ hz').ne'
      have han := trans_analyticAt hc hc' hx hx'
      set φ : ℂ → ℂ := fun z => c' (c.symm z) with hφ
      have hφx : φ (c x) = c' x := by simp only [hφ, c.left_inv hx]
      have hharm := AnalyticAt.harmonicAt_log_norm han.deriv hne
      have hF : ContDiffAt ℝ 2 (fun ζ => Real.log (h.dens c' ζ)) (φ (c x)) := by
        rw [hφx]
        exact ((hlog c' hc').contDiffAt (c'.open_target.mem_nhds hz')).of_le (by simp)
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
      have hch := h.change c c' hc hc' x ⟨hx, hx'⟩
      rw [← hφ] at hch
      rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
        ContDiffAt.laplacian_add hFφ hsm,
        InnerProductSpace.laplacian_smul _ hharm.1, hharm.2.eq_of_nhds,
        laplacian_comp_hol (f := fun ζ => Real.log (h.dens c' ζ)) hF han, hφx, hch]
      simp only [Pi.zero_apply, smul_zero, add_zero]
      field_simp
    · intro c hc
      exact (continuousOn_laplacian c.open_target (hlog c hc)).div (h.smooth c hc).continuousOn
        fun z hz => (h.pos c hc z hz).ne'
  obtain ⟨C, hC, H⟩ := key
  exact ⟨C, hC, fun c hc z hz => (div_le_iff₀ (h.pos c hc z hz)).1 (H c hc z hz)⟩

end LaughlinSurface
