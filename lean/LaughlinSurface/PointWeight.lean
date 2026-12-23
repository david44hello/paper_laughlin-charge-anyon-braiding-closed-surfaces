-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.GeomDist

@[expose] public section

/-!
# The smoothing weight around one point

A smooth function `ω` on the surface that is a multiple of `|z|²` near the point `p`, positive away from
`p`, at most one, and equal to one outside a disc of physical radius of the order `R`. Away from `p`
the Laplacian of `log ω` is at most `C / R²` times the physical area.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- `wt` is smooth, positive away from `p`, and a multiple of `|z - z(p)|²` near `p` in the chart `c`. -/
structure IsPointWeight (p : X) (c : OpenPartialHomeomorph X ℂ) (wt : X → ℝ) : Prop where
  chart : HolChart c
  mem : p ∈ c.source
  smooth : SmoothFun wt
  pos : ∀ x, x ≠ p → 0 < wt x
  near : ∃ r t : ℝ, 0 < r ∧ 0 < t ∧ Metric.ball (c p) r ⊆ c.target ∧
    ∀ z ∈ Metric.ball (c p) r, wt (c.symm z) = t * ‖z - c p‖ ^ 2

namespace PointWeight

/-! ## The radial profile -/

/-- The profile: `s` for `s ≤ 1/2` and `1` for `s ≥ 1`. It is used with `s = |ζ|²`. -/
def prof (s : ℝ) : ℝ := s + (1 - s) * Real.smoothTransition (2 * s - 1)

lemma prof_contDiff : ContDiff ℝ ∞ prof :=
  contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

lemma prof_small {s : ℝ} (hs : s ≤ 1 / 2) : prof s = s := by
  rw [prof, Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

lemma prof_large {s : ℝ} (hs : 1 ≤ s) : prof s = 1 := by
  rw [prof, Real.smoothTransition.one_of_one_le (by linarith)]; ring

lemma prof_le_one (s : ℝ) : prof s ≤ 1 := by
  rcases le_total 1 s with h | h
  · exact (prof_large h).le
  · have h1 := Real.smoothTransition.le_one (2 * s - 1)
    unfold prof
    nlinarith

lemma min_le_prof (s : ℝ) : min s 1 ≤ prof s := by
  rcases le_total 1 s with h | h
  · rw [prof_large h]; exact min_le_right _ _
  · refine (min_le_left _ _).trans ?_
    have h1 := Real.smoothTransition.nonneg (2 * s - 1)
    unfold prof
    nlinarith

lemma prof_pos {s : ℝ} (hs : 0 < s) : 0 < prof s := (lt_min hs one_pos).trans_le (min_le_prof s)

/-- The logarithm of the radial weight in the plane. -/
def logProf (ζ : ℂ) : ℝ := Real.log (prof (‖ζ‖ ^ 2))

lemma contDiff_prof_normSq : ContDiff ℝ ∞ (fun ζ : ℂ => prof (‖ζ‖ ^ 2)) :=
  prof_contDiff.comp (contDiff_id.norm_sq ℂ)

lemma logProf_contDiffAt {ζ : ℂ} (hζ : ζ ≠ 0) : ContDiffAt ℝ ∞ logProf ζ :=
  contDiff_prof_normSq.contDiffAt.log (prof_pos (by positivity)).ne'

/-- Near the centre the weight is `|ζ|²`, whose logarithm is harmonic. -/
lemma laplacian_logProf_small {ζ : ℂ} (hζ : ζ ≠ 0) (h : ‖ζ‖ < 1 / 2) : Δ logProf ζ = 0 := by
  have h1 : InnerProductSpace.HarmonicAt (fun ξ : ℂ => Real.log ‖ξ‖) ζ :=
    AnalyticAt.harmonicAt_log_norm (f := fun ξ : ℂ => ξ) analyticAt_id hζ
  have h2 := h1.add h1
  have hev : logProf =ᶠ[𝓝 ζ] (fun ξ : ℂ => Real.log ‖ξ‖) + fun ξ : ℂ => Real.log ‖ξ‖ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h)] with ξ hξ
    have h3 : ‖ξ‖ < 1 / 2 := mem_ball_zero_iff.1 hξ
    have h4 : ‖ξ‖ ^ 2 ≤ 1 / 2 := by nlinarith [norm_nonneg ξ]
    simp only [logProf, Pi.add_apply]
    rw [prof_small h4, Real.log_pow]
    push_cast; ring
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds]
  exact h2.2.eq_of_nhds

lemma laplacian_const_real (a : ℝ) (z : ℂ) : Δ (fun _ : ℂ => a) z = 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply]

lemma laplacian_logProf_large {ζ : ℂ} (h : 1 < ‖ζ‖) : Δ logProf ζ = 0 := by
  have hev : logProf =ᶠ[𝓝 ζ] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with ξ hξ
    have h3 : 1 < ‖ξ‖ := hξ
    simp only [logProf]
    rw [prof_large (by nlinarith), Real.log_one]
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds, laplacian_const_real]

/-- The Laplacian of the logarithm is bounded off the centre. -/
lemma exists_laplacian_logProf_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ : ℂ, ζ ≠ 0 → |Δ logProf ζ| ≤ M := by
  have hU : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hc : ContinuousOn (Δ logProf) ({0}ᶜ : Set ℂ) :=
    continuousOn_laplacian hU fun ζ hζ => (logProf_contDiffAt hζ).contDiffWithinAt
  have hK : IsCompact (Metric.closedBall (0 : ℂ) 1 \ Metric.ball 0 (1 / 2)) :=
    (isCompact_closedBall _ _).diff Metric.isOpen_ball
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono fun ζ hζ h0 => hζ.2 (by
    rw [mem_singleton_iff.1 h0]; exact Metric.mem_ball_self (by norm_num)))
  refine ⟨max M 0, le_max_right _ _, fun ζ hζ => ?_⟩
  rcases lt_or_ge ‖ζ‖ (1 / 2) with h1 | h1
  · rw [laplacian_logProf_small hζ h1, abs_zero]; exact le_max_right _ _
  rcases lt_or_ge 1 ‖ζ‖ with h2 | h2
  · rw [laplacian_logProf_large h2, abs_zero]; exact le_max_right _ _
  · refine le_trans ?_ (le_max_left _ _)
    exact hM ζ ⟨mem_closedBall_zero_iff.2 h2, fun h3 => absurd (mem_ball_zero_iff.1 h3) h1.not_gt⟩

/-! ## The weight on the surface -/

section weight

variable {c c' : OpenPartialHomeomorph X ℂ} {p : X} {q : ℝ}

open Classical in
/-- The weight at the scale `q` in the chart `c`, equal to one off the domain of `c`. -/
def wt (c : OpenPartialHomeomorph X ℂ) (p : X) (q : ℝ) (x : X) : ℝ :=
  if x ∈ c.source then prof (‖(q : ℂ) * (c x - c p)‖ ^ 2) else 1

omit [ChartedSpace ℂ X] in
lemma wt_of_mem {x : X} (hx : x ∈ c.source) :
    wt c p q x = prof (‖(q : ℂ) * (c x - c p)‖ ^ 2) := ite_eq_left hx

omit [ChartedSpace ℂ X] in
lemma wt_of_notMem {x : X} (hx : x ∉ c.source) : wt c p q x = 1 := ite_eq_right hx

lemma norm_sq_scaled (hq : 0 < q) (u : ℂ) : ‖(q : ℂ) * u‖ ^ 2 = q ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hq, mul_pow]

omit [ChartedSpace ℂ X] in
lemma wt_le_one (x : X) : wt c p q x ≤ 1 := by
  by_cases hx : x ∈ c.source
  · rw [wt_of_mem hx]; exact prof_le_one _
  · rw [wt_of_notMem hx]

omit [ChartedSpace ℂ X] in
lemma scaled_ne (hq : 0 < q) (hp : p ∈ c.source) {x : X} (hx : x ∈ c.source) (hxp : x ≠ p) :
    (q : ℂ) * (c x - c p) ≠ 0 :=
  mul_ne_zero (by exact_mod_cast hq.ne') (sub_ne_zero.2 fun h => hxp (c.injOn hx hp h))

omit [ChartedSpace ℂ X] in
lemma wt_pos (hq : 0 < q) (hp : p ∈ c.source) {x : X} (hxp : x ≠ p) : 0 < wt c p q x := by
  by_cases hx : x ∈ c.source
  · rw [wt_of_mem hx]
    have := scaled_ne hq hp hx hxp
    exact prof_pos (by positivity)
  · rw [wt_of_notMem hx]; exact one_pos

omit [ChartedSpace ℂ X] in
/-- The weight is one at a point whose coordinate is at a distance at least `1 / q`. -/
lemma wt_eq_one (hq : 0 < q) {x : X} (h : x ∈ c.source → q⁻¹ ≤ ‖c x - c p‖) : wt c p q x = 1 := by
  by_cases hx : x ∈ c.source
  · rw [wt_of_mem hx, prof_large]
    have h1 : 1 ≤ q * ‖c x - c p‖ := by
      have := mul_le_mul_of_nonneg_left (h hx) hq.le
      rwa [mul_inv_cancel₀ hq.ne'] at this
    rw [norm_sq_scaled hq, ← mul_pow]
    exact one_le_pow₀ h1
  · exact wt_of_notMem hx

omit [ChartedSpace ℂ X] in
/-- Off a compact coordinate disc the weight is one, also near the point. -/
lemma wt_ev_one [T2Space X] (hq : 0 < q) (hb : Metric.closedBall (c p) q⁻¹ ⊆ c.target) {x : X}
    (hx : x ∉ c.symm '' Metric.closedBall (c p) q⁻¹) : ∀ᶠ y in 𝓝 x, wt c p q y = 1 := by
  have hK : IsClosed (c.symm '' Metric.closedBall (c p) q⁻¹) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hb)).isClosed
  filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
  refine wt_eq_one hq fun hys => ?_
  by_contra hlt
  exact hy ⟨c y, mem_closedBall_iff_norm.2 (not_le.1 hlt).le, c.left_inv hys⟩

omit [ChartedSpace ℂ X] in
lemma notMem_image (hb : Metric.closedBall (c p) q⁻¹ ⊆ c.target) {x : X} (hx : x ∉ c.source) :
    x ∉ c.symm '' Metric.closedBall (c p) q⁻¹ := by
  rintro ⟨z, hz, rfl⟩
  exact hx (c.map_target (hb hz))

/-- The scaled coordinate, seen in another chart. -/
lemma scaled_analyticAt (hc : HolChart c) (hc' : HolChart c') {x : X} (hx : x ∈ c.source)
    (hx' : x ∈ c'.source) :
    AnalyticAt ℂ (fun z => (q : ℂ) * (c (c'.symm z) - c p)) (c' x) :=
  analyticAt_const.mul ((trans_analyticAt hc' hc hx' hx).sub analyticAt_const)

lemma wt_ev_eq {x : X} (hx : x ∈ c.source) (hx' : x ∈ c'.source) :
    (fun z => wt c p q (c'.symm z)) =ᶠ[𝓝 (c' x)]
      fun z => prof (‖(q : ℂ) * (c (c'.symm z) - c p)‖ ^ 2) := by
  filter_upwards [ev_trans hx' hx] with z hz
  exact wt_of_mem hz.1.2

lemma wt_smooth [T2Space X] (hc : HolChart c) (hq : 0 < q)
    (hb : Metric.closedBall (c p) q⁻¹ ⊆ c.target) : SmoothFun (wt c p q) := by
  intro c' hc' z hz
  refine ContDiffAt.contDiffWithinAt ?_
  have hx' := c'.map_target hz
  by_cases hx : c'.symm z ∈ c.source
  · have h1 := wt_ev_eq (p := p) (q := q) hx hx'
    have h2 := (scaled_analyticAt (p := p) (q := q) hc hc' hx hx').contDiffAt (n := ∞)
    rw [c'.right_inv hz] at h1 h2
    exact (contDiff_prof_normSq.contDiffAt.comp z (h2.restrict_scalars ℝ)).congr_of_eventuallyEq h1
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    exact (c'.continuousAt_symm hz).eventually (wt_ev_one hq hb (notMem_image hb hx))

/-- The Laplacian of the logarithm of the weight in an arbitrary chart, at a point where the density
in the chart `c` is at least `1 / A`. -/
lemma laplacian_log_wt_le (h : SurfMetric X) (hc : HolChart c) (hc' : HolChart c') (hq : 0 < q)
    (hp : p ∈ c.source) {A M : ℝ} (hA : 0 < A) (hM0 : 0 ≤ M)
    (hM : ∀ ζ : ℂ, ζ ≠ 0 → |Δ logProf ζ| ≤ M)
    {x : X} (hx : x ∈ c.source) (hx' : x ∈ c'.source) (hxp : x ≠ p)
    (hd : 1 / A ≤ h.dens c (c x)) :
    |Δ (fun ζ => Real.log (wt c p q (c'.symm ζ))) (c' x)| ≤ M * A * q ^ 2 * h.dens c' (c' x) := by
  set φ : ℂ → ℂ := fun z => (q : ℂ) * (c (c'.symm z) - c p) with hφ
  have hφa : AnalyticAt ℂ φ (c' x) := scaled_analyticAt hc hc' hx hx'
  have hφx : φ (c' x) = (q : ℂ) * (c x - c p) := by simp only [hφ, c'.left_inv hx']
  have hne : φ (c' x) ≠ 0 := by rw [hφx]; exact scaled_ne hq hp hx hxp
  have hev : (fun ζ => Real.log (wt c p q (c'.symm ζ))) =ᶠ[𝓝 (c' x)] fun ζ => logProf (φ ζ) := by
    filter_upwards [wt_ev_eq (p := p) (q := q) hx hx'] with z hz
    rw [hz, logProf]
  have hder : deriv φ (c' x) = (q : ℂ) * deriv (fun z => c (c'.symm z)) (c' x) := by
    have h1 := (trans_analyticAt hc' hc hx' hx).differentiableAt.hasDerivAt
    exact ((h1.sub_const (c p)).const_mul (q : ℂ)).deriv
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
    laplacian_comp_hol ((logProf_contDiffAt hne).of_le (by simp)) hφa, hder, norm_sq_scaled hq,
    abs_mul, abs_of_nonneg (a := q ^ 2 * _) (by positivity),
    h.change c' c hc' hc x ⟨hx', hx⟩]
  have h2 : 1 ≤ A * h.dens c (c x) := by
    rwa [div_le_iff₀ hA, mul_comm] at hd
  set d := ‖deriv (fun z => c (c'.symm z)) (c' x)‖ ^ 2
  have hd0 : 0 ≤ d := by positivity
  calc |Δ logProf (φ (c' x))| * (q ^ 2 * d) ≤ M * (q ^ 2 * d) := by
        gcongr; exact hM _ hne
    _ = M * (q ^ 2 * d) * 1 := (mul_one _).symm
    _ ≤ M * (q ^ 2 * d) * (A * h.dens c (c x)) := by gcongr
    _ = _ := by ring

lemma wt_isPointWeight [T2Space X] (hc : HolChart c) (hq : 0 < q) (hp : p ∈ c.source)
    (hb : Metric.closedBall (c p) q⁻¹ ⊆ c.target) : IsPointWeight p c (wt c p q) where
  chart := hc
  mem := hp
  smooth := wt_smooth hc hq hb
  pos x hx := wt_pos hq hp hx
  near := by
    have hq' : 0 < q⁻¹ := inv_pos.2 hq
    have hsub : Metric.ball (c p) (q⁻¹ / 2) ⊆ c.target :=
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans
        hb
    refine ⟨q⁻¹ / 2, q ^ 2, by positivity, by positivity, hsub, fun z hz => ?_⟩
    rw [wt_of_mem (c.map_target (hsub hz)), c.right_inv (hsub hz), prof_small, norm_sq_scaled hq]
    have h1 : ‖z - c p‖ ≤ q⁻¹ / 2 := (mem_ball_iff_norm.1 hz).le
    have h2 : q * ‖z - c p‖ ≤ 1 / 2 := by
      calc q * ‖z - c p‖ ≤ q * (q⁻¹ / 2) := by gcongr
        _ = 1 / 2 := by field_simp
    rw [norm_sq_scaled hq, ← mul_pow]
    have h3 : 0 ≤ q * ‖z - c p‖ := by positivity
    nlinarith

end weight

end PointWeight

open PointWeight in
/-- **The smoothing weight**, with constants that depend only on `A`, `R` and `ρ`. -/
theorem exists_pointWeight (A : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∃ L₀ : ℝ, 1 ≤ L₀ ∧
    ∀ ρ : ℝ, 0 < ρ → ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
      (h : SurfMetric X) (μ : Measure X) (_ : h.IsArea μ) (g : BoundedGeom A h μ)
      (L : ℝ) (hL : 0 < L ^ 2), L₀ ≤ L → ∀ p : X,
        ∃ (c : OpenPartialHomeomorph X ℂ) (wt : X → ℝ), IsPointWeight p c wt ∧ (∀ x, wt x ≤ 1) ∧
          (∀ x, C * R ≤ g.dist L p x → wt x = 1) ∧ (∀ x, ρ ≤ g.dist L p x → c₀ ≤ wt x) ∧
          ∀ c', HolChart c' → ∀ z ∈ c'.target, c'.symm z ≠ p →
            |(1 / 2) * Δ (fun ζ => Real.log (wt (c'.symm ζ))) z| ≤
              C / R ^ 2 * (h.scale (L ^ 2) hL).dens c' z := by
  obtain ⟨M, hM0, hM⟩ := exists_laplacian_logProf_le
  by_cases hA1 : 1 ≤ A
  swap
  · exact ⟨1, le_rfl, fun R _ => ⟨1, le_rfl, fun ρ _ => ⟨1, one_pos,
      fun X _ _ _ _ _ _ _ _ h μ hμ g => absurd g.A_one hA1⟩⟩⟩
  have hA0 : 0 < A := one_pos.trans_le hA1
  refine ⟨A + M * A, by nlinarith [mul_nonneg hM0 hA0.le], fun R hR => ⟨R, hR, fun ρ hρ =>
    ⟨min (ρ ^ 2 / (A * R ^ 2)) 1, by positivity, ?_⟩⟩⟩
  intro X _ _ _ _ _ _ _ _ h μ hμ g L hL hLL p
  have hR0 : 0 < R := one_pos.trans_le hR
  have hL0 : 0 < L := hR0.trans_le hLL
  obtain ⟨k, hp, hpb⟩ := g.cover p
  set c := g.ch k with hcdef
  have hc : HolChart c := g.ch_hol k
  set q : ℝ := L / R with hqdef
  have hq : 0 < q := div_pos hL0 hR0
  have hq1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ((one_le_div hR0).2 hLL)
  have hp1 : ‖c p‖ < 1 := mem_ball_zero_iff.1 hpb
  have hp3 : c p ∈ Metric.closedBall (0 : ℂ) 3 := mem_closedBall_zero_iff.2 (by linarith)
  have h3 {z : ℂ} (hz : ‖z - c p‖ ≤ q⁻¹) : z ∈ Metric.closedBall (0 : ℂ) 3 := by
    rw [mem_closedBall_zero_iff]
    have := norm_add_le (z - c p) (c p)
    rw [sub_add_cancel] at this
    linarith
  have hb : Metric.closedBall (c p) q⁻¹ ⊆ c.target := fun z hz =>
    g.disc k (h3 (mem_closedBall_iff_norm.1 hz))
  -- the distance is controlled by the coordinates inside the disc
  have hdist {x : X} (hx : x ∈ c.source) (hxq : ‖c x - c p‖ ≤ q⁻¹) :
      g.dist L p x ^ 2 ≤ L ^ 2 * (A * ‖c x - c p‖ ^ 2) := by
    have h1 : g.D (c.symm (c p)) (c.symm (c x)) ≤ A * ‖c p - c x‖ ^ 2 :=
      g.lip k _ hp3 _ (h3 hxq)
    rw [c.left_inv hp, c.left_inv hx, norm_sub_rev] at h1
    rw [g.dist_sq]
    gcongr
  refine ⟨c, wt c p q, wt_isPointWeight hc hq hp hb, wt_le_one, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · refine wt_eq_one hq fun hxs => ?_
    by_contra hlt
    have hlt := not_le.1 hlt
    have h1 := hdist hxs hlt.le
    have h2 : ‖c x - c p‖ ^ 2 < q⁻¹ ^ 2 := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
    have h4 : g.dist L p x ^ 2 < A * R ^ 2 := by
      calc g.dist L p x ^ 2 ≤ L ^ 2 * (A * ‖c x - c p‖ ^ 2) := h1
        _ < L ^ 2 * (A * q⁻¹ ^ 2) := by gcongr
        _ = A * R ^ 2 := by rw [hqdef]; field_simp
    have h5 : A * R ≤ g.dist L p x := by
      refine le_trans ?_ hx
      have := mul_nonneg (mul_nonneg hM0 hA0.le) hR0.le
      nlinarith
    have h6 : (A * R) ^ 2 ≤ g.dist L p x ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
    have h7 : A * R ^ 2 ≤ (A * R) ^ 2 := by
      have : 0 ≤ A * R ^ 2 * (A - 1) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    linarith
  · rcases le_or_gt q⁻¹ ‖c x - c p‖ with hge | hlt
    · rw [wt_eq_one hq fun _ => hge]; exact min_le_right _ _
    by_cases hxs : x ∈ c.source
    swap
    · rw [wt_of_notMem hxs]; exact min_le_right _ _
    rw [wt_of_mem hxs]
    refine le_trans (min_le_min_right 1 ?_) (min_le_prof _)
    have h1 := hdist hxs hlt.le
    have h2 : ρ ^ 2 ≤ g.dist L p x ^ 2 := pow_le_pow_left₀ hρ.le hx 2
    rw [norm_sq_scaled hq, div_le_iff₀ (by positivity), hqdef]
    calc ρ ^ 2 ≤ L ^ 2 * (A * ‖c x - c p‖ ^ 2) := h2.trans h1
      _ = (L / R) ^ 2 * ‖c x - c p‖ ^ 2 * (A * R ^ 2) := by field_simp
  · intro c' hc' z hz hzp
    have hdpos := h.pos c' hc' z hz
    have hrhs : (A + M * A) / R ^ 2 * (h.scale (L ^ 2) hL).dens c' z =
        (A + M * A) * q ^ 2 * h.dens c' z := by
      simp only [SurfMetric.scale, hqdef]; field_simp
    rw [hrhs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    by_cases hxK : c'.symm z ∈ c.symm '' Metric.closedBall (c p) q⁻¹
    · obtain ⟨ξ, hξ, hξx⟩ := hxK
      have hx : c'.symm z ∈ c.source := by rw [← hξx]; exact c.map_target (hb hξ)
      have hcx : c (c'.symm z) = ξ := by rw [← hξx, c.right_inv (hb hξ)]
      have h1 := laplacian_log_wt_le h hc hc' hq hp hA0 hM0 hM hx (c'.map_target hz) hzp
        (by rw [hcx]; exact g.dens_lower k ξ (h3 (mem_closedBall_iff_norm.1 hξ)))
      rw [c'.right_inv hz] at h1
      have h2 : 0 ≤ M * A * q ^ 2 * h.dens c' z := by positivity
      have h4 : 0 ≤ A * q ^ 2 * h.dens c' z := by positivity
      nlinarith
    · have hev : (fun ζ => Real.log (wt c p q (c'.symm ζ))) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [(c'.continuousAt_symm hz).eventually (wt_ev_one hq hb hxK)] with ζ hζ
        rw [hζ, Real.log_one]
      rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds, laplacian_const_real, abs_zero,
        mul_zero]
      positivity

end LaughlinSurface
