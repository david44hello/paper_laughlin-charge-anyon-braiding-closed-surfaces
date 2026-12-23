-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Weights

@[expose] public section

/-!
# Normalized coordinate discs

An affine change of the coordinate keeps a chart holomorphic, so all discs of an embedding can be
given the centre `0` and the radius `3`. The bounds on one disc hold for every sufficiently large
constant, so finitely many of them hold with one common constant.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex Filter

noncomputable section

namespace LaughlinSurface

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The affine change of coordinate that moves the disc with centre `a` and radius `r` to the unit
disc. -/
def affineHomeo (a : ℂ) (r : ℝ) (hr : 0 < r) : ℂ ≃ₜ ℂ where
  toFun z := (r : ℂ)⁻¹ * (z - a)
  invFun w := r * w + a
  left_inv z := by
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only
    rw [mul_inv_cancel_left₀ this, sub_add_cancel]
  right_inv w := by
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only
    rw [add_sub_cancel_right, inv_mul_cancel_left₀ this]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A holomorphic change of the coordinate, defined on the whole plane, keeps a chart holomorphic. -/
lemma HolChart.transHomeomorph {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c) (φ : ℂ ≃ₜ ℂ)
    (h1 : ContDiff ℂ ω φ) (h2 : ContDiff ℂ ω φ.symm) : HolChart (c.transHomeomorph φ) := by
  have hφ : φ.toOpenPartialHomeomorph ∈ contDiffGroupoid ω 𝓘(ℂ) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, preimage_id, range_id, inter_univ]
    exact ⟨h1.contDiffOn, h2.contDiffOn⟩
  have hc' := hc
  rw [HolChart, IsManifold.maximalAtlas, mem_maximalAtlas_iff] at hc' ⊢
  intro e' he'
  obtain ⟨g1, g2⟩ := hc' e' he'
  rw [OpenPartialHomeomorph.transHomeomorph_eq_trans]
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ω 𝓘(ℂ)).trans ((contDiffGroupoid ω 𝓘(ℂ)).symm hφ) g1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ω 𝓘(ℂ)).trans g2 hφ

/-- The density of the metric on a compact convex set in a chart: bounds and Lipschitz constant. -/
lemma SurfMetric.eventually_dens (h : SurfMetric X) {c : OpenPartialHomeomorph X ℂ}
    (hc : HolChart c) {K : Set ℂ} (hK : IsCompact K) (hconv : Convex ℝ K) (hKc : K ⊆ c.target) :
    ∀ᶠ A : ℝ in atTop, (∀ z ∈ K, 1 / A ≤ h.dens c z) ∧ (∀ z ∈ K, h.dens c z ≤ A) ∧
      ∀ z ∈ K, ∀ z' ∈ K, |h.dens c z - h.dens c z'| ≤ A * ‖z - z'‖ := by
  have hs := h.smooth c hc
  have hcont : ContinuousOn (h.dens c) K := hs.continuousOn.mono hKc
  obtain ⟨m, hm0, hm⟩ := hK.exists_forall_le' hcont (a := 0) fun z hz => h.pos c hc z (hKc hz)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  have hcd : ContinuousOn (fderiv ℝ (h.dens c)) K :=
    (hs.continuousOn_fderiv_of_isOpen c.open_target (by simp)).mono hKc
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn hcd
  filter_upwards [eventually_ge_atTop (1 / m), eventually_ge_atTop M, eventually_ge_atTop N]
    with A h1 h2 h3
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz z' hz' => ?_⟩
  · refine le_trans ?_ (hm z hz)
    have h4 : 0 < 1 / m := by positivity
    calc 1 / A ≤ 1 / (1 / m) := one_div_le_one_div_of_le h4 h1
      _ = m := one_div_one_div m
  · exact (le_abs_self _).trans ((hM z hz).trans h2)
  · exact hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := h.dens c) (C := A)
      (fun ζ hζ => (h.contDiffAt hc (hKc hζ)).differentiableAt (by simp))
      (fun ζ hζ => (hN ζ hζ).trans h3) hz' hz

/-- The Gauss curvature is bounded on both sides, in all charts at once. -/
lemma SurfMetric.abs_log_dens_bdd [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] (h : SurfMetric X) :
    ∃ C, 0 < C ∧ ∀ c, HolChart c → ∀ z ∈ c.target,
      |Δ (fun ζ => Real.log (h.dens c ζ)) z| ≤ C * h.dens c z := by
  have hlog (c : OpenPartialHomeomorph X ℂ) (hc : HolChart c) :
      ContDiffOn ℝ ∞ (fun ζ => Real.log (h.dens c ζ)) c.target :=
    (h.smooth c hc).log fun z hz => (h.pos c hc z hz).ne'
  have key : ∃ C, 0 < C ∧ ∀ c, HolChart c → ∀ z ∈ c.target,
      |Δ (fun ζ => Real.log (h.dens c ζ)) z| / h.dens c z ≤ C := by
    refine bdd_of_invariant
      (fun c z => |Δ (fun ζ => Real.log (h.dens c ζ)) z| / h.dens c z) ?_ ?_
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
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖_‖)]
      field_simp
    · intro c hc
      exact (continuousOn_laplacian c.open_target (hlog c hc)).abs.div (h.smooth c hc).continuousOn
        fun z hz => (h.pos c hc z hz).ne'
  obtain ⟨C, hC, H⟩ := key
  exact ⟨C, hC, fun c hc z hz => (div_le_iff₀ (h.pos c hc z hz)).1 (H c hc z hz)⟩

namespace Embedding

variable (e : Embedding X) (p : X)

/-- The disc of the embedding around `p`, in the coordinate in which it has centre `0` and
radius `3`. -/
def ch : OpenPartialHomeomorph X ℂ :=
  (chartAt ℂ p).transHomeomorph (affineHomeo (chartAt ℂ p p) (e.r p) (e.r_pos p))

lemma ch_source : (e.ch p).source = (chartAt ℂ p).source := rfl

lemma ch_apply (x : X) :
    e.ch p x = (e.r p : ℂ)⁻¹ * (chartAt ℂ p x - chartAt ℂ p p) := rfl

lemma ch_symm (w : ℂ) :
    (e.ch p).symm w = (chartAt ℂ p).symm (e.r p * w + chartAt ℂ p p) := rfl

lemma mem_ch_target (w : ℂ) :
    w ∈ (e.ch p).target ↔ e.r p * w + chartAt ℂ p p ∈ (chartAt ℂ p).target := Iff.rfl

lemma ch_hol [IsManifold 𝓘(ℂ) ω X] : HolChart (e.ch p) := by
  refine (holChart_chartAt p).transHomeomorph _ ?_ ?_
  · exact contDiff_const.mul (contDiff_id.sub contDiff_const)
  · exact (contDiff_const.mul contDiff_id).add contDiff_const

lemma affine_mem {ρ : ℝ} {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) ρ) :
    e.r p * w + chartAt ℂ p p ∈ Metric.closedBall (chartAt ℂ p p) (ρ * e.r p) := by
  have hr := e.r_pos p
  rw [mem_closedBall_zero_iff] at hw
  rw [mem_closedBall_iff_norm, add_sub_cancel_right, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos hr, mul_comm]
  gcongr

lemma ch_disc : Metric.closedBall 0 3 ⊆ (e.ch p).target := fun w hw =>
  (e.mem_ch_target p w).2 (e.disc p (e.affine_mem p hw))

lemma norm_ch (x : X) :
    ‖chartAt ℂ p x - chartAt ℂ p p‖ = e.r p * ‖e.ch p x‖ := by
  have hr := e.r_pos p
  rw [ch_apply, norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hr]
  field_simp

lemma norm_ch_sub (x y : X) :
    ‖chartAt ℂ p x - chartAt ℂ p y‖ = e.r p * ‖e.ch p x - e.ch p y‖ := by
  have hr := e.r_pos p
  rw [ch_apply, ch_apply, ← mul_sub, sub_sub_sub_cancel_right, norm_mul, norm_inv, norm_real,
    Real.norm_eq_abs, abs_of_pos hr]
  field_simp

lemma chart_mem {x : X} {ρ : ℝ} (hx : e.ch p x ∈ Metric.closedBall 0 ρ) :
    chartAt ℂ p x ∈ Metric.closedBall (chartAt ℂ p p) (ρ * e.r p) := by
  have hr := e.r_pos p
  rw [mem_closedBall_zero_iff] at hx
  rw [mem_closedBall_iff_norm, norm_ch, mul_comm]
  gcongr

lemma ch_cover (x : X) : ∃ p ∈ e.t, x ∈ (e.ch p).source ∧ e.ch p x ∈ Metric.ball 0 1 := by
  obtain ⟨p, hp, hx, hb⟩ := e.cover x
  refine ⟨p, hp, hx, ?_⟩
  have hr := e.r_pos p
  rw [mem_ball_iff_norm, norm_ch] at hb
  rw [mem_ball_zero_iff]
  exact lt_of_mul_lt_mul_left (by linarith) hr.le

/-- The functions are Lipschitz on every disc. -/
lemma eventually_lip [IsManifold 𝓘(ℂ) ω X] : ∀ᶠ A : ℝ in atTop,
    ∀ z ∈ Metric.closedBall (0 : ℂ) 3, ∀ z' ∈ Metric.closedBall (0 : ℂ) 3,
      e.D ((e.ch p).symm z) ((e.ch p).symm z') ≤ A * ‖z - z'‖ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := e.exists_lipschitz p
  have hr := e.r_pos p
  filter_upwards [eventually_ge_atTop (K * e.r p ^ 2)] with A hA z hz z' hz'
  have h1 := hK _ (e.affine_mem p hz) _ (e.affine_mem p hz') (holChart_chartAt p)
  rw [ch_symm, ch_symm]
  refine h1.trans ?_
  rw [add_sub_add_right_eq_sub, ← mul_sub, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr,
    mul_pow, ← mul_assoc]
  gcongr

/-- Points that the functions do not separate are close in the coordinates. -/
lemma eventually_near [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] (hp : p ∈ e.t) :
    ∀ᶠ A : ℝ in atTop, ∀ x ∈ (e.ch p).source, e.ch p x ∈ Metric.closedBall 0 1 → ∀ y,
      e.D x y ≤ 1 / A → y ∈ (e.ch p).source ∧ e.ch p y ∈ Metric.closedBall 0 2 ∧
        ‖e.ch p x - e.ch p y‖ ^ 2 ≤ A * e.D x y := by
  have hr := e.r_pos p
  have hd := e.ch_disc p
  have h13 : Metric.closedBall (0 : ℂ) 1 ⊆ (e.ch p).target :=
    (Metric.closedBall_subset_closedBall (by norm_num)).trans hd
  have h23 : Metric.ball (0 : ℂ) 2 ⊆ (e.ch p).target :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))).trans hd
  set S := (e.ch p).symm '' Metric.closedBall 0 1 with hS
  set U := (e.ch p).symm '' Metric.ball 0 2 with hU
  have hSc : IsCompact S :=
    (isCompact_closedBall _ _).image_of_continuousOn ((e.ch p).continuousOn_symm.mono h13)
  have hUo : IsOpen U :=
    (e.ch p).symm.isOpen_image_of_subset_source Metric.isOpen_ball h23
  have hTc : IsCompact Uᶜ := hUo.isClosed_compl.isCompact
  have hSU : S ⊆ U := image_mono (Metric.closedBall_subset_ball (by norm_num))
  obtain ⟨δ, hδ0, hδ⟩ := (hSc.prod hTc).exists_forall_le' (e.D_continuous.continuousOn) (a := 0)
    (by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      refine lt_of_le_of_ne (e.D_nonneg x y) fun h0 => hy ?_
      have h1 : x = y := e.eq_of_D_eq_zero h0.symm
      exact h1 ▸ hSU hx)
  filter_upwards [eventually_gt_atTop (1 / δ), eventually_ge_atTop (2 / e.r p ^ 2)]
    with A h1 h2 x hx hxb y hD
  have hδ1 : 1 / A < δ := by
    have h3 : 0 < 1 / δ := by positivity
    calc 1 / A < 1 / (1 / δ) := one_div_lt_one_div_of_lt h3 h1
      _ = δ := one_div_one_div δ
  have hxS : x ∈ S := ⟨_, hxb, (e.ch p).left_inv hx⟩
  have hyU : y ∈ U := by
    by_contra hy
    exact absurd (hδ (x, y) ⟨hxS, hy⟩) (not_le.2 (hD.trans_lt hδ1))
  obtain ⟨z, hz, rfl⟩ := hyU
  have hys := (e.ch p).map_target (h23 hz)
  have hyb : e.ch p ((e.ch p).symm z) ∈ Metric.closedBall 0 2 := by
    rw [(e.ch p).right_inv (h23 hz)]; exact Metric.ball_subset_closedBall hz
  refine ⟨hys, hyb, ?_⟩
  have h3 := e.chart_le_D hp hx hys
    (e.chart_mem p (Metric.closedBall_subset_closedBall (by norm_num) hxb)) (e.chart_mem p hyb)
  rw [norm_ch_sub, mul_pow] at h3
  have h4 := e.D_nonneg x ((e.ch p).symm z)
  calc ‖e.ch p x - e.ch p ((e.ch p).symm z)‖ ^ 2
      ≤ 2 / e.r p ^ 2 * e.D x ((e.ch p).symm z) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    _ ≤ _ := by gcongr

end Embedding

end LaughlinSurface
