-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.SeparatedPins
public import LaughlinDefs

@[expose] public section

/-!
# The Riemannian distance, and separated pins in terms of it

The Riemannian distance is the infimum of the lengths of `C¹` paths. On a surface of bounded geometry it
is at most a constant times the substitute `BoundedGeom.dist`, for points that are close. So points
whose physical Riemannian distance is bounded below are separated in the sense of the theorem on
separated pins.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinGap

noncomputable section

namespace LaughlinSurface

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

namespace RiemDist

/-- The segment from `a` to `b` in the chart `c`. -/
def seg (c : OpenPartialHomeomorph X ℂ) (a b : ℂ) (t : ℝ) : X := c.symm (a + t * (b - a))

/-- The change between two holomorphic charts is analytic at each point of the common domain. -/
lemma analyticAt_trans {c c' : OpenPartialHomeomorph X ℂ} (hc : HolChart c) (hc' : HolChart c')
    {z : ℂ} (hz : z ∈ c.target) (hz' : c.symm z ∈ c'.source) :
    AnalyticAt ℂ (fun ζ => c' (c.symm ζ)) z := by
  have h1 := trans_analyticAt hc hc' (c.map_target hz) hz'
  rwa [c.right_inv hz] at h1

lemma hasDerivAt_line (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => a + (s : ℂ) * (b - a)) (b - a) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  simpa using (h1.mul_const (b - a)).const_add a

/-- The speed does not depend on the chart, so it can be computed in the chart of the segment. -/
lemma speed_seg [IsManifold 𝓘(ℂ) ω X] (h : SurfMetric X) {c : OpenPartialHomeomorph X ℂ}
    (hc : HolChart c) {a b : ℂ} {t : ℝ} (ht : a + t * (b - a) ∈ c.target) :
    h.speed (seg c a b) t = √(h.dens c (a + t * (b - a))) * ‖b - a‖ := by
  set z : ℂ := a + t * (b - a) with hz
  have hx : seg c a b t = c.symm z := rfl
  have hc' : HolChart (chartAt ℂ (c.symm z)) := holChart_chartAt _
  have hm : c.symm z ∈ (chartAt ℂ (c.symm z)).source := mem_chart_source ℂ _
  have hd := (analyticAt_trans hc hc' ht hm).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ => chartAt ℂ (c.symm z) (seg c a b s))
      (deriv (fun ζ => chartAt ℂ (c.symm z) (c.symm ζ)) z * (b - a)) t :=
    HasDerivAt.comp (𝕜' := ℂ) t (h₂ := fun ζ => chartAt ℂ (c.symm z) (c.symm ζ))
      (h := fun s : ℝ => a + (s : ℂ) * (b - a)) hd (hasDerivAt_line a b t)
  have h2 := h.change c (chartAt ℂ (c.symm z)) hc hc' (c.symm z) ⟨c.map_target ht, hm⟩
  rw [c.right_inv ht] at h2
  rw [SurfMetric.speed, hx, h1.deriv, h2, norm_mul,
    Real.sqrt_mul (h.pos _ hc' _ ((chartAt ℂ (c.symm z)).map_source hm)).le,
    Real.sqrt_sq (norm_nonneg _), mul_assoc]

/-- A segment inside the image of a holomorphic chart is a smooth path. -/
lemma contMDiffAt_seg [IsManifold 𝓘(ℂ) ω X] {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c)
    {a b : ℂ} {t : ℝ} (ht : a + t * (b - a) ∈ c.target) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (seg c a b) t := by
  have hline : ContDiff ℝ 1 (fun s : ℝ => a + (s : ℂ) * (b - a)) :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  rw [contMDiffAt_iff]
  constructor
  · exact ContinuousAt.comp (f := fun s : ℝ => a + (s : ℂ) * (b - a)) (g := c.symm)
      (c.symm.continuousAt ht) hline.continuous.continuousAt
  · have hd := analyticAt_trans hc (holChart_chartAt (c.symm (a + t * (b - a)))) ht
      (mem_chart_source ℂ _)
    have h1 : ContDiffAt ℝ 1 (fun ζ => chartAt ℂ (c.symm (a + t * (b - a))) (c.symm ζ))
        (a + t * (b - a)) := (hd.contDiffAt (n := 1)).restrict_scalars ℝ
    have h2 := h1.comp t hline.contDiffAt
    simpa [Function.comp_def, seg] using h2.contDiffWithinAt

/-- The Riemannian distance of the end points of a segment, if the density along it is at most `M`. -/
lemma riemDist_seg_le [IsManifold 𝓘(ℂ) ω X] (h : SurfMetric X) {c : OpenPartialHomeomorph X ℂ}
    (hc : HolChart c) {a b : ℂ} {M : ℝ} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ c.target)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, h.dens c (a + t * (b - a)) ≤ M) :
    h.riemDist (c.symm a) (c.symm b) ≤ ENNReal.ofReal (√M * ‖b - a‖) := by
  have h0 : seg c a b 0 = c.symm a := by simp [seg]
  have h1 : seg c a b 1 = c.symm b := by simp [seg]
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (seg c a b) (Icc (0 : ℝ) 1) :=
    fun t ht => (contMDiffAt_seg hc (hseg t ht)).contMDiffWithinAt
  have h3 : h.riemDist (c.symm a) (c.symm b) ≤ h.length (seg c a b) :=
    (iInf_le _ (seg c a b)).trans <| (iInf_le _ h0).trans <| (iInf_le _ h1).trans <| iInf_le _ h2
  refine h3.trans ?_
  calc h.length (seg c a b)
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (√M * ‖b - a‖) := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal ?_
        rw [speed_seg h hc (hseg t ht)]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hM t ht)) (norm_nonneg _)
    _ = ENNReal.ofReal (√M * ‖b - a‖) := by simp

end RiemDist

/-- Close points are joined by a segment in a coordinate disc of the geometry, whose physical length is
at most `A` times the substitute distance. -/
theorem riemDist_le {A : ℝ} [T2Space X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] {h : SurfMetric X}
    {μ : Measure X} (g : BoundedGeom A h μ) {L : ℝ} (hL : 0 < L) (hL2 : 0 < L ^ 2) {x y : X}
    (hxy : g.D x y ≤ 1 / A) :
    (h.scale (L ^ 2) hL2).riemDist x y ≤ ENNReal.ofReal (A * g.dist L x y) := by
  have hA : 0 < A := one_pos.trans_le g.A_one
  obtain ⟨k, hx, hx1⟩ := g.cover x
  obtain ⟨hy, hy2, hd⟩ := g.near k x hx (Metric.ball_subset_closedBall hx1) y hxy
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1,
      g.ch k x + t * (g.ch k y - g.ch k x) ∈ Metric.closedBall (0 : ℂ) 3 := by
    intro t ht
    have h1 := (convex_closedBall (0 : ℂ) 3).add_smul_sub_mem
      (Metric.closedBall_subset_closedBall (by norm_num) (Metric.ball_subset_closedBall hx1))
      (Metric.closedBall_subset_closedBall (by norm_num) hy2) ht
    simpa using h1
  have h4 := RiemDist.riemDist_seg_le (h.scale (L ^ 2) hL2) (g.ch_hol k)
    (a := g.ch k x) (b := g.ch k y) (M := L ^ 2 * A) (fun t ht => g.disc k (h3 t ht))
    (fun t ht => mul_le_mul_of_nonneg_left (g.dens_upper k _ (h3 t ht)) hL2.le)
  rw [(g.ch k).left_inv hx, (g.ch k).left_inv hy] at h4
  refine h4.trans (ENNReal.ofReal_le_ofReal ?_)
  have h5 : ‖g.ch k y - g.ch k x‖ ≤ √A * √(g.D x y) := by
    rw [← Real.sqrt_mul hA.le, norm_sub_rev]
    exact Real.le_sqrt_of_sq_le hd
  calc √(L ^ 2 * A) * ‖g.ch k y - g.ch k x‖
      ≤ √(L ^ 2 * A) * (√A * √(g.D x y)) := mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg _)
    _ = (√A * √A) * (L * √(g.D x y)) := by
        rw [Real.sqrt_mul hL2.le, Real.sqrt_sq hL.le]; ring
    _ = A * g.dist L x y := by rw [Real.mul_self_sqrt hA.le, BoundedGeom.dist]

/-- **The gap with separated pins**: `k` points at pairwise Riemannian distance at least `s` in physical
units. -/
theorem separated_pins_gap_riem (F2 : DbarL2Estimate) (A : ℝ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ γ L₀ δ₀ : ℝ, 0 < γ ∧ 1 ≤ L₀ ∧ 0 < δ₀ ∧
    ∀ S : SurfaceModel A, L₀ ≤ S.L → S.Near δ₀ → ∀ (p : Fin k → S.X) (e : Fin k → S.U),
      (∀ i j, i ≠ j → ENNReal.ofReal s ≤ (S.h.scale (S.L ^ 2) S.L_pos).riemDist (p i) (p j)) →
      (∀ i, S.IsEval (p i) (e i)) →
      ∀ ψ : FockSpace S.U,
        γ * (⟪ψ, (S.fockH + ∑ i, ContinuousLinearMap.adjoint ((fockCAR S.U).a (e i)) *
            (fockCAR S.U).a (e i)) ψ⟫_ℂ).re ≤
          ‖(S.fockH + ∑ i, ContinuousLinearMap.adjoint ((fockCAR S.U).a (e i)) *
            (fockCAR S.U).a (e i)) ψ‖ ^ 2 := by
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 < B ∧ (1 ≤ A → B = A) :=
    ⟨max A 1, one_pos.trans_le (le_max_right _ _), max_eq_left⟩
  obtain ⟨γ, L₀, δ₀, hγ, hL₀, hδ₀, H⟩ := separated_pins_gap F2 A k
    (s := min (s / (2 * B)) 1) (lt_min (by positivity) one_pos)
  refine ⟨γ, max L₀ B, δ₀, hγ, hL₀.trans (le_max_left _ _), hδ₀, ?_⟩
  intro S hL hS p e hsep heval ψ
  refine H S ((le_max_left _ _).trans hL) hS p e (fun i j hij => ?_) heval ψ
  by_contra hlt
  rw [not_le, lt_min_iff] at hlt
  obtain ⟨hlt, hlt1⟩ := hlt
  have hBA : B = A := hB S.geom.A_one
  have hA : 0 < A := one_pos.trans_le S.geom.A_one
  have hAL : A ≤ S.L := hBA.symm.le.trans ((le_max_right _ _).trans hL)
  have hL1 : 1 ≤ S.L := S.geom.A_one.trans hAL
  have hL0 : 0 < S.L := one_pos.trans_le hL1
  -- the two points are close for the metric that is not rescaled
  have hD : S.geom.D (p i) (p j) ≤ 1 / A := by
    rw [S.geom.dist_lt_one_iff hL0] at hlt1
    rw [le_div_iff₀ hA]
    have h1 : A ≤ S.L ^ 2 := by nlinarith
    nlinarith [S.geom.D_nonneg (p i) (p j)]
  have h2 := (hsep i j hij).trans (riemDist_le S.geom hL0 S.L_pos hD)
  have h3 : 0 ≤ A * S.geom.dist S.L (p i) (p j) :=
    mul_nonneg hA.le (S.geom.dist_nonneg hL0.le _ _)
  rw [ENNReal.ofReal_le_ofReal_iff h3] at h2
  rw [hBA, lt_div_iff₀ (by positivity)] at hlt
  nlinarith

end LaughlinSurface
