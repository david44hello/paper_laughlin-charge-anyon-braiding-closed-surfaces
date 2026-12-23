-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.TestVec
public import LaughlinSurface.SeparatedPins

@[expose] public section

/-!
# One more pin, through collisions

Let `Z` be a divisor of degree `k`, and let one more pin move near a point `y₀`. The sections that vanish on
`Z` and at the new pin `p` are the kernel of the functional `s ↦ (s / s_Z)(p)` on the sections that vanish on
`Z`, where `s_Z` is a local product of the zeros of `Z` near `y₀`. This functional is an integral of `s`
over an annulus around `y₀` in which `s_Z` is bounded below. It is bounded, depends smoothly on `p`, also
when `p` runs into `Z`, and its norm on the sections that vanish on `Z` is bounded below.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

variable {R : RefSurface} {A : ℝ}

/-- The projection `f ↦ ⟪w, f⟫ w / ‖w‖²` to the line of the vector `w`. -/
def lineProj {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (w : E) : E →L[ℂ] E :=
  ((‖w‖ ^ 2)⁻¹ : ℂ) • InnerProductSpace.rankOne ℂ w w

/-- `B` is the orthogonal projection to the sections that vanish on `D`. -/
def LineData.IsProjVan {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    (M : LineData X) (a : closedForms X) (D : X →₀ ℕ) (B : M.Space →L[ℂ] M.Space) : Prop :=
  IsStarProjection B ∧ ∀ f, f ∈ M.Uvan a D ↔ B f = f

namespace PinVec

/-! ### Projections to lines -/

section algebra

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma lineProj_apply (w f : E) : lineProj w f = ((‖w‖ ^ 2)⁻¹ : ℂ) • ⟪w, f⟫_ℂ • w := rfl

lemma lineProj_unit (w f : E) :
    lineProj w f = ⟪((‖w‖⁻¹ : ℝ) : ℂ) • w, f⟫_ℂ • ((‖w‖⁻¹ : ℝ) : ℂ) • w := by
  rw [lineProj_apply, inner_smul_left, conj_ofReal, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

lemma lineProj_self (w : E) : lineProj w w = w := by
  by_cases hw : w = 0
  · simp [hw]
  · have h1 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
    rw [lineProj_apply, inner_self_eq_norm_sq_to_K, smul_smul]
    have h2 : ((‖w‖ ^ 2)⁻¹ : ℂ) * (‖w‖ : ℂ) ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 h1)
    exact (congrArg (· • w) h2).trans (one_smul ℂ w)

lemma lineProj_symm (w f g : E) : ⟪lineProj w f, g⟫_ℂ = ⟪f, lineProj w g⟫_ℂ := by
  rw [lineProj_unit, lineProj_unit, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

lemma lineProj_lineProj (w f : E) : lineProj w (lineProj w f) = lineProj w f := by
  rw [lineProj_apply w f, map_smul, map_smul, lineProj_self]

variable [CompleteSpace E]

lemma proj_symm {B : E →L[ℂ] E} (hB : IsStarProjection B) (f g : E) : ⟪B f, g⟫_ℂ = ⟪f, B g⟫_ℂ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hB.isSelfAdjoint) f g

lemma proj_proj {B : E →L[ℂ] E} (hB : IsStarProjection B) (f : E) : B (B f) = B f :=
  congrArg (fun T : E →L[ℂ] E => T f) hB.isIdempotentElem

lemma lineProj_isStarProjection (w : E) : IsStarProjection (lineProj w) where
  isIdempotentElem := ContinuousLinearMap.ext fun f => lineProj_lineProj w f
  isSelfAdjoint := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun f g => lineProj_symm w f g

/-- Projections with the same fixed vectors are equal. -/
lemma eq_of_fixed {B B' : E →L[ℂ] E} (hB : IsStarProjection B) (hB' : IsStarProjection B')
    (h : ∀ f, B f = f ↔ B' f = f) : B = B' := by
  refine ContinuousLinearMap.ext fun f => ext_inner_right ℂ fun g => ?_
  have h1 : B' (B f) = B f := (h _).1 (proj_proj hB f)
  have h2 : B (B' g) = B' g := (h _).2 (proj_proj hB' g)
  rw [← h1, proj_symm hB', proj_symm hB, h2, proj_symm hB']

/-- Removing the line of a vector in the range. -/
lemma sub_lineProj {B : E →L[ℂ] E} (hB : IsStarProjection B) {u : E} (hu : B u = u) :
    IsStarProjection (B - lineProj u) ∧
      ∀ f, (B - lineProj u) f = f ↔ B f = f ∧ ⟪u, f⟫_ℂ = 0 := by
  have h1 (f : E) : B (lineProj u f) = lineProj u f := by
    rw [lineProj_apply, map_smul, map_smul, hu]
  have h2 (f : E) : lineProj u (B f) = lineProj u f := by
    rw [lineProj_apply, lineProj_apply, ← proj_symm hB, hu]
  have h3 (f : E) : (B - lineProj u) f = B f - lineProj u f := rfl
  refine ⟨⟨ContinuousLinearMap.ext fun f => ?_, ?_⟩, fun f => ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · change (B - lineProj u) ((B - lineProj u) f) = (B - lineProj u) f
    rw [h3, h3, map_sub, map_sub, h1, h2, proj_proj hB, lineProj_lineProj]
    abel
  · exact hB.isSelfAdjoint.sub (lineProj_isStarProjection u).isSelfAdjoint
  · rw [h3] at hf
    have h4 : B f = f := by
      have h5 : B (B f - lineProj u f) = B f - lineProj u f := by rw [map_sub, h1, proj_proj hB]
      rwa [hf] at h5
    have h5 : lineProj u f = 0 := by rwa [h4, sub_eq_self] at hf
    refine ⟨h4, ?_⟩
    rw [← lineProj_self u, lineProj_symm, h5, inner_zero_right]
  · rw [h3, hf.1, lineProj_apply, hf.2, zero_smul, smul_zero, sub_zero]

/-- If the difference of two projections is the projection to a line, then the line lies in the range of
the larger one. -/
lemma mem_of_sub {B B' : E →L[ℂ] E} (hB : IsStarProjection B) (hB' : IsStarProjection B') {w : E}
    (h : B' = B - lineProj w) : B w = w ∧ B' w = 0 := by
  have h3 (f : E) : B' f = B f - lineProj w f := by rw [h]; rfl
  have h0 := h3 w
  rw [lineProj_self] at h0
  have h1 : ⟪w, B' w⟫_ℂ = ⟪B' w, B' w⟫_ℂ := by
    rw [proj_symm hB' w (B' w), proj_proj hB']
  have h2 : ‖B w‖ ≤ ‖w‖ := by
    have h4 : ‖B w‖ ^ 2 ≤ ‖w‖ * ‖B w‖ := by
      have h5 : ((‖B w‖ ^ 2 : ℝ) : ℂ) = ⟪w, B w⟫_ℂ := by
        rw [← proj_proj hB w, ← proj_symm hB, proj_proj hB, inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      have h6 := norm_inner_le_norm (𝕜 := ℂ) w (B w)
      rwa [← h5, norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h6
    by_contra h5
    push Not at h5
    nlinarith [norm_nonneg w, norm_nonneg (B w)]
  -- `⟪w, B' w⟫ = ⟪w, B w⟫ - ‖w‖²` is at most zero
  have h4 : ‖B' w‖ ^ 2 ≤ 0 := by
    have h5 : ((‖B' w‖ ^ 2 : ℝ) : ℂ) = ((‖B w‖ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
      have h6 : ((‖B' w‖ ^ 2 : ℝ) : ℂ) = ⟪w, B' w⟫_ℂ := by
        rw [h1, inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      have h7 : ((‖B w‖ ^ 2 : ℝ) : ℂ) = ⟪w, B w⟫_ℂ := by
        rw [← proj_proj hB w, ← proj_symm hB, proj_proj hB, inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      have h8 : ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      rw [h6, h0, inner_sub_right, ofReal_sub, h7, h8]
    rw [ofReal_injective h5]
    have := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith
  have h5 : B' w = 0 := by
    rw [← norm_eq_zero]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _))
  exact ⟨by rw [h5] at h0; exact (sub_eq_zero.1 h0.symm), h5⟩

/-- In a decreasing sequence of projections the later ones are absorbed by the earlier ones. -/
lemma proj_absorb {k : ℕ} {B : ℕ → E →L[ℂ] E} {w : Fin k → E} (hB : ∀ j ≤ k, IsStarProjection (B j))
    (h : ∀ j : Fin k, B (j + 1) = B j - lineProj (w j)) (i d : ℕ) (hd : i + d ≤ k) :
    ∀ f, B i (B (i + d) f) = B (i + d) f := by
  induction d with
  | zero => exact fun f => proj_proj (hB i (by omega)) f
  | succ d ih =>
    intro f
    have h0 := h ⟨i + d, by omega⟩
    have h1 := mem_of_sub (hB (i + d) (by omega)) (hB (i + d + 1) (by omega)) h0
    have h2 : B (i + (d + 1)) f = B (i + d) f - lineProj (w ⟨i + d, by omega⟩) f := by
      rw [← add_assoc]
      exact congrArg (fun T : E →L[ℂ] E => T f) h0
    have h3 : B (i + d) (B (i + (d + 1)) f) = B (i + (d + 1)) f := by
      rw [h2, map_sub, proj_proj (hB (i + d) (by omega)), lineProj_apply, map_smul, map_smul, h1.1]
    have h4 := ih (by omega) (B (i + (d + 1)) f)
    rwa [h3] at h4

end algebra

/-! ### Holomorphic functions in a disc -/

section complexAnalysis

/-- Division of holomorphic functions. -/
lemma exists_quotient {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hg : DifferentiableOn ℂ g U) (hg0 : ∀ z ∈ U, analyticOrderAt g z ≠ ⊤)
    (h : ∀ z ∈ U, analyticOrderAt g z ≤ analyticOrderAt f z) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ ∀ z ∈ U, f z = H z * g z := by
  have hfa (z : ℂ) (hz : z ∈ U) : AnalyticAt ℂ f z := hf.analyticAt (hU.mem_nhds hz)
  have hga (z : ℂ) (hz : z ∈ U) : AnalyticAt ℂ g z := hg.analyticAt (hU.mem_nhds hz)
  have hm : MeromorphicOn (f / g) U := fun z hz =>
    (hfa z hz).meromorphicAt.div (hga z hz).meromorphicAt
  have hH (z : ℂ) (hz : z ∈ U) : AnalyticAt ℂ (toMeromorphicNFOn (f / g) U) z := by
    refine (meromorphicNFOn_toMeromorphicNFOn (f / g) U hz).meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_
    rw [meromorphicOrderAt_toMeromorphicNFOn hm hz, meromorphicOrderAt_div
      (hfa z hz).meromorphicAt (hga z hz).meromorphicAt, (hfa z hz).meromorphicOrderAt_eq,
      (hga z hz).meromorphicOrderAt_eq]
    have h1 := h z hz
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hg0 z hz)
    rw [← hn] at h1 ⊢
    cases hm : analyticOrderAt f z with
    | top => simp [sub_eq_add_neg]
    | coe m =>
      rw [hm] at h1
      have h2 : n ≤ m := by exact_mod_cast h1
      have h3 : (0 : ℤ) ≤ (m : ℤ) - n := by omega
      simp only [ENat.map_natCast]
      exact_mod_cast h3
  refine ⟨toMeromorphicNFOn (f / g) U, fun z hz => (hH z hz).differentiableAt.differentiableWithinAt,
    fun z hz => ?_⟩
  have h1 := hm.toMeromorphicNFOn_eq_self_on_nhdsNE hz
  have h2 : ∀ᶠ y in 𝓝[≠] z, g y ≠ 0 := by
    refine (hga z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h3 => ?_
    exact hg0 z hz (analyticOrderAt_eq_top.2 h3)
  have h3 : f =ᶠ[𝓝[≠] z] fun y => toMeromorphicNFOn (f / g) U y * g y := by
    filter_upwards [h1, h2] with y h4 h5
    rw [h4, Pi.div_apply, div_mul_cancel₀ _ h5]
  exact ((hfa z hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    ((hH z hz).continuousAt.mul (hga z hz).continuousAt)).1 h3 |>.eq_of_nhds

/-- **Comparison of two holomorphic functions.** If `N` has at most the zeros of `u`, and `|u| ≤ K |N|` near
the circle of radius `r₀`, then the same holds inside. -/
lemma quotient_bound {N u : ℂ → ℂ} {r₁ r₀ K η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hK0 : 0 ≤ K)
    (hN : DifferentiableOn ℂ N (Metric.ball 0 r₁)) (hu : DifferentiableOn ℂ u (Metric.ball 0 r₁))
    (h : ∀ z ∈ Metric.ball (0 : ℂ) r₁, analyticOrderAt N z ≤ analyticOrderAt u z) (hη : 0 < η)
    (hK : ∀ z : ℂ, |‖z‖ - r₀| < η → ‖u z‖ ≤ K * ‖N z‖) {ζ : ℂ} (hζ : ‖ζ‖ < r₀) :
    ‖u ζ‖ ≤ K * ‖N ζ‖ := by
  by_cases h0 : u ζ = 0
  · rw [h0, norm_zero]
    positivity
  have hU : IsOpen (Metric.ball (0 : ℂ) r₁) := Metric.isOpen_ball
  have hζ' : ζ ∈ Metric.ball (0 : ℂ) r₁ := mem_ball_zero_iff.2 (hζ.trans hr)
  have hNa : AnalyticOnNhd ℂ N (Metric.ball 0 r₁) := fun z hz => hN.analyticAt (hU.mem_nhds hz)
  have h1 : analyticOrderAt N ζ ≠ ⊤ := by
    have h2 : analyticOrderAt u ζ = 0 := analyticOrderAt_eq_zero.2 (Or.inr h0)
    have h3 := h ζ hζ'
    rw [h2] at h3
    exact ne_top_of_le_ne_top (by simp) h3
  have h2 : ∀ z ∈ Metric.ball (0 : ℂ) r₁, analyticOrderAt N z ≠ ⊤ := fun z hz =>
    hNa.analyticOrderAt_ne_top_of_isPreconnected (convex_ball (0 : ℂ) r₁).isPreconnected hζ' hz h1
  obtain ⟨H, hH, hHN⟩ := exists_quotient hU hu hN h2 h
  have hsub : Metric.closedBall (0 : ℂ) r₀ ⊆ Metric.ball 0 r₁ := Metric.closedBall_subset_ball hr
  have h3 : ∀ z ∈ frontier (Metric.ball (0 : ℂ) r₀), ‖H z‖ ≤ K := by
    intro z hz
    rw [frontier_ball (0 : ℂ) hr₀.ne', mem_sphere_zero_iff_norm] at hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) r₁ := mem_ball_zero_iff.2 (by rw [hz]; exact hr)
    have h4 : ∀ᶠ y in 𝓝[≠] z, N y ≠ 0 :=
      (hNa z hz1).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h5 =>
        h2 z hz1 (analyticOrderAt_eq_top.2 h5)
    have h5 : ∀ᶠ y in 𝓝 z, |‖y‖ - r₀| < η := by
      have h6 : ContinuousAt (fun y : ℂ => |‖y‖ - r₀|) z := by fun_prop
      exact h6.eventually (gt_mem_nhds (by simpa [hz] using hη))
    have h6 : ContinuousAt (fun y => ‖H y‖) z :=
      ((hH z hz1).differentiableAt (hU.mem_nhds hz1)).continuousAt.norm
    refine le_of_tendsto (h6.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))) ?_
    filter_upwards [h4, h5.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz1)] with y h7 h8 h9
    have h10 := hK y h8
    rw [hHN y h9, norm_mul] at h10
    exact le_of_mul_le_mul_right h10 (norm_pos_iff.2 h7)
  have h4 : DiffContOnCl ℂ H (Metric.ball 0 r₀) :=
    (hH.mono (Metric.closure_ball_subset_closedBall.trans hsub)).diffContOnCl
  have h5 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball h4 h3
    (subset_closure (mem_ball_zero_iff.2 hζ))
  rw [hHN ζ hζ', norm_mul]
  exact mul_le_mul_of_nonneg_right h5 (norm_nonneg _)

/-- The order of a zero as a growth condition. -/
lemma isBigO_iff_order {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) (m : ℕ) :
    f =O[𝓝 z₀] (fun z => (z - z₀) ^ m) ↔ (m : ℕ∞) ≤ analyticOrderAt f z₀ := by
  constructor
  · intro h
    by_contra h1
    push Not at h1
    have h2 : analyticOrderAt f z₀ ≠ ⊤ := ne_top_of_lt h1
    have h3 := hf.isTheta_pow_sub h2
    set n := analyticOrderNatAt f z₀ with hn
    have h4 : n < m := by
      have h5 : ((n : ℕ) : ℕ∞) = analyticOrderAt f z₀ := Nat.cast_analyticOrderNatAt h2
      rw [← h5] at h1
      exact_mod_cast h1
    have h5 : (fun z : ℂ => (z - z₀) ^ m) =o[𝓝 z₀] fun z => (z - z₀) ^ n := by
      have h6 := Asymptotics.isLittleO_pow_sub_pow_sub z₀ h4
      simp only [← norm_pow] at h6
      exact h6.of_norm_norm
    refine Asymptotics.isLittleO_irrefl ?_ ((h3.symm.isBigO.trans h).trans_isLittleO h5)
    have h6 : ∀ᶠ z in 𝓝[≠] z₀, (z - z₀) ^ n ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact pow_ne_zero _ (sub_ne_zero.2 hz)
    exact h6.frequently.filter_mono nhdsWithin_le_nhds
  · intro h
    obtain ⟨g, hg, hfg⟩ := (natCast_le_analyticOrderAt hf).1 h
    have h1 : g =O[𝓝 z₀] fun _ => (1 : ℂ) := hg.continuousAt.tendsto.isBigO_one ℂ
    have h2 := (Asymptotics.isBigO_refl (fun z : ℂ => (z - z₀) ^ m) (𝓝 z₀)).mul h1
    refine h2.congr' ?_ (Filter.Eventually.of_forall fun z => mul_one _)
    filter_upwards [hfg] with z hz
    rw [hz, smul_eq_mul]

/-- The Cauchy formula on a circle around `0`. -/
lemma circle_cauchy {F : ℂ → ℂ} {r s : ℝ} (hs : 0 < s) (hsr : s < r)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 r)) {ζ : ℂ} (hζ : ‖ζ‖ < s) :
    ∫ θ in (-Real.pi)..Real.pi, (s * exp (θ * I)) / (s * exp (θ * I) - ζ) * F (s * exp (θ * I)) =
      2 * Real.pi * F ζ := by
  have h1 : Real.circleAverage (fun z => ((z - 0) / (z - ζ)) • F z) 0 s = F ζ := by
    refine DiffContOnCl.circleAverage_smul_div ?_ ?_
    · refine DifferentiableOn.diffContOnCl (hF.mono ?_)
      rw [abs_of_pos hs]
      exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hsr)
    · rw [abs_of_pos hs]
      exact mem_ball_zero_iff.2 hζ
  rw [Real.circleAverage_eq_integral_add (-Real.pi)] at h1
  have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * Real.pi)
    (fun θ => ((circleMap 0 s θ - 0) / (circleMap 0 s θ - ζ)) • F (circleMap 0 s θ)) (-Real.pi)
  rw [h2, show (0 : ℝ) + -Real.pi = -Real.pi by ring,
    show 2 * Real.pi + -Real.pi = Real.pi by ring] at h1
  have h3 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [inv_smul_eq_iff₀ h3] at h1
  simp only [circleMap, zero_add, sub_zero, smul_eq_mul] at h1
  rw [h1, real_smul]
  push_cast
  ring

/-- The Cauchy formula averaged over circles, with a radial weight that vanishes on the disc of radius
`r₁` and outside the disc of radius `r₂`. -/
lemma cauchy_radial {b : ℝ → ℝ} (hb : Continuous b) {r₁ r₂ R' : ℝ}
    (hb1 : ∀ s, s ≤ r₁ → b s = 0) (hb2 : ∀ s, r₂ ≤ s → b s = 0) (hr₂ : r₂ < R') {N : ℂ → ℂ}
    (hN : DifferentiableOn ℂ N (Metric.ball 0 R')) {ζ : ℂ} (hζ : ‖ζ‖ < r₁) :
    ∫ z : ℂ, (b ‖z‖ : ℂ) * (z / (z - ζ) * N z) = (∫ z : ℂ, (b ‖z‖ : ℂ)) * N ζ := by
  have hbc : Continuous fun z : ℂ => (b ‖z‖ : ℂ) := continuous_ofReal.comp (hb.comp continuous_norm)
  have hc : Continuous fun z : ℂ => (b ‖z‖ : ℂ) * (z / (z - ζ) * N z) := by
    rw [continuous_iff_continuousAt]
    intro z
    rcases lt_or_ge ‖z‖ r₁ with hz | hz
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖z‖ < r₁ from hz)] with w hw
      have hw' : ‖w‖ < r₁ := hw
      simp [hb1 _ hw'.le]
    · rcases lt_or_ge ‖z‖ R' with hz' | hz'
      · have h1 : z - ζ ≠ 0 := by
          intro h2
          rw [sub_eq_zero.1 h2] at hz
          linarith
        have h2 : ContinuousAt N z :=
          hN.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz'))
        exact hbc.continuousAt.mul
          ((continuousAt_id.div (continuousAt_id.sub continuousAt_const) h1).mul h2)
      · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show r₂ < ‖z‖ from hr₂.trans_le hz')] with w hw
        have hw' : r₂ < ‖w‖ := hw
        simp [hb2 _ hw'.le]
  rw [← integral_mul_const, Planar.integral_polar (r := r₂) hc (fun z hz => by simp [hb2 _ hz]),
    Planar.integral_polar (r := r₂) (G := fun z => (b ‖z‖ : ℂ) * N ζ) (hbc.mul continuous_const)
      (fun z hz => by simp [hb2 _ hz])]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have hn (θ : ℝ) : ‖(s : ℂ) * exp (θ * I)‖ = s := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hs.1.le]
  simp only [hn]
  rcases le_or_gt s r₁ with h1 | h1
  · simp [hb1 s h1]
  · rw [intervalIntegral.integral_const_mul,
      circle_cauchy hs.1 (hs.2.trans hr₂) hN (hζ.trans h1), intervalIntegral.integral_const,
      real_smul]
    push_cast
    ring

/-- Among the radii `2, …, k + 2` one stays away from `k` given numbers. -/
lemma exists_radius {k : ℕ} {S : Finset ℝ} (hS : S.card ≤ k) :
    ∃ j : ℕ, j ≤ k ∧ ∀ x ∈ S, 1 / 2 ≤ |x - (j + 2)| := by
  by_contra h
  push Not at h
  choose! f hf hf' using h
  have h1 : (Finset.range (k + 1)).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn f (fun j hj => hf j ?_) fun i hi j hj hij => ?_
    · have := Finset.mem_range.1 hj
      omega
    · have h2 := hf' i (by have := Finset.mem_range.1 hi; omega)
      have h3 := hf' j (by have := Finset.mem_range.1 hj; omega)
      rw [hij] at h2
      rw [abs_lt] at h2 h3
      have h4 : (i : ℝ) < j + 1 := by linarith [h2.1, h3.2]
      have h5 : (j : ℝ) < i + 1 := by linarith [h2.2, h3.1]
      have h6 : i < j + 1 := by exact_mod_cast h4
      have h7 : j < i + 1 := by exact_mod_cast h5
      omega
  rw [Finset.card_range] at h1
  omega

/-- A product of zeros. -/
def zeros {ι : Type} (T : Finset ι) (z : ι → ℂ) (n : ι → ℕ) (w : ℂ) : ℂ := ∏ p ∈ T, (w - z p) ^ n p

lemma zeros_differentiable {ι : Type} (T : Finset ι) (z : ι → ℂ) (n : ι → ℕ) :
    Differentiable ℂ (zeros T z n) := by
  unfold zeros
  fun_prop

lemma zeros_order {ι : Type} (T : Finset ι) (z : ι → ℂ) (n : ι → ℕ) (w : ℂ) :
    analyticOrderAt (zeros T z n) w = ∑ p ∈ T, if z p = w then (n p : ℕ∞) else 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h1 : zeros (∅ : Finset ι) z n = fun _ => 1 := by funext w; simp [zeros]
    rw [h1, Finset.sum_empty]
    exact analyticOrderAt_eq_zero.2 (Or.inr one_ne_zero)
  | insert p T hp ih =>
    have h1 : zeros (insert p T) z n = (fun w => w - z p) ^ n p * zeros T z n := by
      funext w
      simp [zeros, Finset.prod_insert hp]
    have h2 : AnalyticAt ℂ (fun w => w - z p) w := by fun_prop
    rw [h1, analyticOrderAt_mul (h2.pow _) ((zeros_differentiable T z n).analyticAt w),
      analyticOrderAt_pow h2, ih, Finset.sum_insert hp]
    congr 1
    split_ifs with h3
    · subst h3
      simp
    · simp [analyticOrderAt_id_sub_const_of_ne (Ne.symm h3)]

lemma norm_zeros_le {ι : Type} (T : Finset ι) (z : ι → ℂ) (n : ι → ℕ) {w : ℂ} {B : ℝ} {k : ℕ}
    (hB : 1 ≤ B) (h : ∀ p ∈ T, ‖w - z p‖ ≤ B) (hk : ∑ p ∈ T, n p ≤ k) : ‖zeros T z n w‖ ≤ B ^ k := by
  calc ‖zeros T z n w‖ = ∏ p ∈ T, ‖w - z p‖ ^ n p := by simp [zeros, norm_prod]
    _ ≤ ∏ p ∈ T, B ^ n p := Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp =>
        pow_le_pow_left₀ (norm_nonneg _) (h p hp) _
    _ = B ^ ∑ p ∈ T, n p := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ B ^ k := pow_le_pow_right₀ hB hk

lemma le_norm_zeros {ι : Type} (T : Finset ι) (z : ι → ℂ) (n : ι → ℕ) {w : ℂ} {b : ℝ} {k : ℕ}
    (hb0 : 0 < b) (hb : b ≤ 1) (h : ∀ p ∈ T, b ≤ ‖w - z p‖) (hk : ∑ p ∈ T, n p ≤ k) :
    b ^ k ≤ ‖zeros T z n w‖ := by
  calc b ^ k ≤ b ^ ∑ p ∈ T, n p := pow_le_pow_of_le_one hb0.le hb hk
    _ = ∏ p ∈ T, b ^ n p := (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ p ∈ T, ‖w - z p‖ ^ n p := Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp =>
        pow_le_pow_left₀ hb0.le (h p hp) _
    _ = ‖zeros T z n w‖ := by simp [zeros, norm_prod]

end complexAnalysis

/-! ### A smooth family of vectors -/

section resolvent

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

lemma resolvent_spec {T : E →L[ℂ] E} (hT : ‖T‖ ≤ 4 / 7) (u : E) {z : ℂ} (hz : ‖z‖ < 3 / 2) :
    DifferentiableAt ℂ (fun z : ℂ => Ring.inverse (1 - z • T) u) z ∧
      Ring.inverse (1 - z • T) u = u + z • T (Ring.inverse (1 - z • T) u) ∧
      ‖Ring.inverse (1 - z • T) u‖ ≤ 7 * ‖u‖ := by
  have h1 : ‖z • T‖ ≤ 6 / 7 := by
    rw [norm_smul]
    calc ‖z‖ * ‖T‖ ≤ 3 / 2 * (4 / 7) := mul_le_mul hz.le hT (norm_nonneg _) (by norm_num)
      _ = 6 / 7 := by norm_num
  have hu : IsUnit (1 - z • T) := isUnit_one_sub_of_norm_lt_one (h1.trans_lt (by norm_num))
  have h2 : Ring.inverse (1 - z • T) u = u + z • T (Ring.inverse (1 - z • T) u) := by
    have h3 := congrArg (fun S : E →L[ℂ] E => S u) (Ring.mul_inverse_cancel _ hu)
    have h4 : Ring.inverse (1 - z • T) u - z • T (Ring.inverse (1 - z • T) u) = u := h3
    rw [← sub_eq_iff_eq_add]
    exact h4
  refine ⟨?_, h2, ?_⟩
  · have h3 : DifferentiableAt ℂ (fun z : ℂ => 1 - z • T) z :=
      (differentiableAt_const _).sub (differentiableAt_id.smul_const T)
    have h4 : DifferentiableAt ℂ (fun z : ℂ => Ring.inverse (1 - z • T)) z :=
      DifferentiableAt.comp (g := Ring.inverse) z (differentiableAt_inverse hu) h3
    exact h4.clm_apply (differentiableAt_const u)
  · have h3 : ‖z • T (Ring.inverse (1 - z • T) u)‖ ≤ 6 / 7 * ‖Ring.inverse (1 - z • T) u‖ :=
      ((z • T).le_opNorm _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    have h4 := norm_add_le u (z • T (Ring.inverse (1 - z • T) u))
    rw [← h2] at h4
    linarith

/-- The family `ζ ↦ (1 - conj ζ T)⁻¹ u` is smooth, with bounds. -/
lemma resolvent_family [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {T : E →L[ℂ] E} (hT : ‖T‖ ≤ 4 / 7)
    (u : E) :
    ContDiffOn ℝ ∞ (fun ζ : ℂ => Ring.inverse (1 - conj ζ • T) u) (Metric.ball 0 1) ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        ‖fderiv ℝ (fun ζ : ℂ => Ring.inverse (1 - conj ζ • T) u) ζ‖ ≤ 28 * ‖u‖ := by
  set G : ℂ → E := fun z => Ring.inverse (1 - z • T) u with hG
  have hd : DifferentiableOn ℂ G (Metric.ball 0 (3 / 2)) := fun z hz =>
    (resolvent_spec hT u (mem_ball_zero_iff.1 hz)).1.differentiableWithinAt
  have hmaps : MapsTo (fun ζ : ℂ => conj ζ) (Metric.ball 0 1) (Metric.ball 0 (3 / 2)) := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ ⊢
    rw [RCLike.norm_conj]
    linarith
  constructor
  · have h1 : ContDiffOn ℝ ∞ G (Metric.ball 0 (3 / 2)) :=
      (hd.contDiffOn Metric.isOpen_ball).restrict_scalars ℝ
    exact h1.comp (conjCLE.contDiff (n := ∞)).contDiffOn hmaps
  · intro ζ hζ
    have hz := mem_ball_zero_iff.1 hζ
    have hz' : ‖(starRingEnd ℂ) ζ‖ < 3 / 2 := mem_ball_zero_iff.1 (hmaps hζ)
    have hD : ‖deriv G (conj ζ)‖ ≤ 28 * ‖u‖ := by
      have h1 : Metric.closedBall (conj ζ) (1 / 4) ⊆ Metric.ball (0 : ℂ) (3 / 2) := by
        intro y hy
        rw [mem_closedBall_iff_norm] at hy
        rw [mem_ball_zero_iff]
        have h2 := norm_add_le (y - conj ζ) (conj ζ)
        rw [sub_add_cancel, RCLike.norm_conj] at h2
        linarith
      have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := conj ζ) (R := 1 / 4)
        (C := 7 * ‖u‖) (f := G) (by norm_num)
        ((hd.mono (Metric.closure_ball_subset_closedBall.trans h1)).diffContOnCl)
        fun y hy => (resolvent_spec hT u
          (mem_ball_zero_iff.1 (h1 (Metric.sphere_subset_closedBall hy)))).2.2
      linarith
    have h1 : HasFDerivAt G ((ContinuousLinearMap.toSpanSingleton ℂ (deriv G (conj ζ))).restrictScalars ℝ)
        (conj ζ) := (resolvent_spec hT u hz').1.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have h2 : HasFDerivAt (fun ζ : ℂ => conj ζ) (conjCLE : ℂ →L[ℝ] ℂ) ζ := conjCLE.hasFDerivAt
    have h3 := HasFDerivAt.comp (g := G) ζ h1 h2
    change ‖fderiv ℝ (G ∘ fun ζ : ℂ => conj ζ) ζ‖ ≤ _
    rw [h3.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
    change ‖conj ξ • deriv G (conj ζ)‖ ≤ _
    rw [norm_smul, RCLike.norm_conj, mul_comm]
    exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)

end resolvent

/-! ### Integrals over the disc of a frame -/

section measure

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] [BorelSpace X]
  {E : HolLine X} {w : E.HermWeight} {h : SurfMetric X} {L m R δ : ℝ} {o : X}

omit [MeasurableSpace X] [BorelSpace X] in
lemma chi_image_eq (P : HolLine.PhysFrame w h L m R δ o) :
    P.chi '' Metric.ball 0 R = P.disc := by
  rw [P.chi_image le_rfl]
  exact P.c.symm_image_eq_source_inter_preimage (Metric.ball_subset_closedBall.trans P.sub)

/-- Integration over the disc of a frame, for functions that are only measurable. -/
lemma setIntegral_disc (P : HolLine.PhysFrame w h L m R δ o) (hL : 0 < L ^ 2) {μ : Measure X}
    (hμ : h.IsArea μ) {f : X → ℂ}
    (hf : AEStronglyMeasurable f (ENNReal.ofReal (L ^ 2 / (2 * Real.pi)) • μ)) :
    ∫ x in P.disc, f x ∂(ENNReal.ofReal (L ^ 2 / (2 * Real.pi)) • μ) =
      ∫ ζ in Metric.ball (0 : ℂ) R, ((P.cdens ζ / Real.pi : ℝ) : ℂ) * f (P.pt ζ) := by
  set ν := ENNReal.ofReal (L ^ 2 / (2 * Real.pi)) • μ with hν
  have hchi := P.chi_measurable
  have hd : Measurable fun ζ => ENNReal.ofReal (P.cdens ζ / Real.pi) :=
    (P.cdens_measurable.div_const _).ennreal_ofReal
  have hmap : ν.restrict P.disc = Measure.map P.chi
      ((volume.restrict (Metric.ball (0 : ℂ) R)).withDensity
        fun ζ => ENNReal.ofReal (P.cdens ζ / Real.pi)) := by
    refine Measure.ext fun S hS => ?_
    have h1 := P.lintegral_chi hL hμ le_rfl (S.indicator 1) (measurable_one.indicator hS)
    rw [chi_image_eq P, ← hν, lintegral_indicator_one hS] at h1
    rw [h1, Measure.map_apply hchi hS, withDensity_apply _ (hchi hS),
      ← lintegral_indicator (hchi hS)]
    refine lintegral_congr fun ζ => ?_
    by_cases hζ : P.chi ζ ∈ S
    · rw [indicator_of_mem hζ, indicator_of_mem (show ζ ∈ P.chi ⁻¹' S from hζ)]
      simp
    · rw [indicator_of_notMem hζ, indicator_of_notMem (show ζ ∉ P.chi ⁻¹' S from hζ), mul_zero]
  have hf' : AEStronglyMeasurable f (ν.restrict P.disc) := hf.mono_measure Measure.restrict_le_self
  rw [hmap] at hf' ⊢
  rw [integral_map hchi.aemeasurable hf', integral_withDensity_eq_integral_toReal_smul hd
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_ball fun ζ hζ => ?_
  have hζ' := mem_ball_zero_iff.1 hζ
  have h2 : 0 ≤ P.cdens ζ / Real.pi := by
    refine div_nonneg ?_ Real.pi_pos.le
    rw [HolLine.PhysFrame.cdens, ite_eq_left hζ']
    positivity
  rw [P.chi_of_lt hζ', ENNReal.toReal_ofReal h2, real_smul]

end measure

/-! ### The one-particle space -/

section space

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] (M : LineData X)

/-- A function that is given by one measurable function for each trivialization is measurable. -/
lemma measurable_glue {G : M.E.ι → X → ℂ} (hG : ∀ i, Measurable (G i)) :
    Measurable fun x => G (M.j x) x := by
  intro S hS
  have h1 : (fun x => G (M.j x) x) ⁻¹' S = ⋃ i ∈ range M.j, M.j ⁻¹' {i} ∩ G i ⁻¹' S := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, exists_prop]
    constructor
    · exact fun hx => ⟨M.j x, mem_range_self x, rfl, hx⟩
    · rintro ⟨i, -, hi, hx⟩
      rwa [hi]
  rw [h1]
  exact MeasurableSet.biUnion M.j_fin.countable fun i _ => (M.j_meas i).inter (hG i hS)

lemma nsq_flat {s : M.E.ι → X → ℂ} (hs : M.E.IsSection s) (x : X) :
    M.w.nsq s x = ‖M.flat s x‖ ^ 2 := by
  have h1 := (M.w.pos _ x (M.j_mem x)).le
  rw [M.w.nsq_eq hs (M.j_mem x), LineData.flat, norm_mul, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt h1]

variable [BorelSpace X]

/-- The unit frame, times a component that is continuous on an open set, is measurable. -/
lemma measurable_comp {t : M.E.ι → X → ℂ} {D : Set X} (hD : IsOpen D)
    (ht : ∀ i, ContinuousOn (t i) (D ∩ (M.E.chart i).source)) :
    Measurable (D.indicator fun x => (√(M.w.w (M.j x) x) : ℂ) * t (M.j x) x) := by
  classical
  have h1 (i : M.E.ι) : Measurable ((D ∩ (M.E.chart i).source).indicator
      fun x => (√(M.w.w i x) : ℂ) * t i x) := by
    have ho : IsOpen (D ∩ (M.E.chart i).source) := hD.inter (M.E.chart i).open_source
    have h2 : ContinuousOn (fun x => (√(M.w.w i x) : ℂ) * t i x) (D ∩ (M.E.chart i).source) :=
      (continuous_ofReal.comp_continuousOn
        (((M.w.w_continuousOn i).mono inter_subset_right).sqrt)).mul (ht i)
    rw [← piecewise_eq_indicator]
    exact h2.measurable_piecewise continuousOn_const ho.measurableSet
  convert measurable_glue M h1 using 1
  funext x
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ D ∩ _ from ⟨hx, M.j_mem x⟩)]
  · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx h.1]

lemma measurable_flat {s : M.E.ι → X → ℂ} (hs : M.E.IsSection s) : Measurable (M.flat s) := by
  have h1 := measurable_comp M isOpen_univ fun i => by
    rw [univ_inter]
    exact hs.continuousOn i
  rwa [indicator_univ] at h1

variable [CompactSpace X] [IsFiniteMeasure M.ν]

lemma memLp_flat {s : M.E.ι → X → ℂ} (hs : M.E.IsSection s) : MemLp (M.flat s) 2 M.ν := by
  obtain ⟨B, hB⟩ := (isCompact_range (M.w.continuous_nsq hs)).bddAbove
  refine MemLp.of_bound (measurable_flat M hs).aestronglyMeasurable (√B)
    (Filter.Eventually.of_forall fun x => Real.le_sqrt_of_sq_le ?_)
  rw [← nsq_flat M hs]
  exact hB ⟨x, rfl⟩

/-- A section of the lowest level gives a vector, whose squared norm is the integral of the squared
length. -/
lemma exists_rep {a : closedForms X} {s : M.E.ι → X → ℂ} (hs : M.IsTwisted a s) :
    ∃ f : M.Space, M.Rep a f s ∧ ‖f‖ ^ 2 = ∫ x, M.w.nsq s x ∂M.ν := by
  have h1 := memLp_flat M hs.1
  refine ⟨h1.toLp _, ⟨hs, h1.coeFn_toLp⟩, ?_⟩
  rw [Tame.norm_sq_eq]
  refine integral_congr_ae ?_
  filter_upwards [h1.coeFn_toLp] with x hx
  rw [hx, nsq_flat M hs.1]

end space

section line

variable {R : RefSurface} {A : ℝ}

instance finite_ν (M : MagLine R A) : IsFiniteMeasure M.ν := by
  have := M.h.finite_area M.isArea
  rw [M.ν_eq]
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- The area is positive on open sets. -/
lemma isOpenPos_area {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [MeasurableSpace X] [BorelSpace X] {h : SurfMetric X} {μ : Measure X} (hμ : h.IsArea μ) :
    μ.IsOpenPosMeasure := by
  refine ⟨fun U hU hne h0 => ?_⟩
  obtain ⟨x, hx⟩ := hne
  set c := chartAt ℂ x with hc
  have hch : HolChart c := holChart_chartAt x
  have hxc : x ∈ c.source := mem_chart_source ℂ x
  set B := c.target ∩ c.symm ⁻¹' U with hB
  have hBo : IsOpen B := c.symm.isOpen_inter_preimage hU
  have hBx : c x ∈ B := ⟨c.map_source hxc, by rw [mem_preimage, c.left_inv hxc]; exact hx⟩
  have h1 : (∫⁻ z in B, ENNReal.ofReal (h.dens c z)) = 0 := by
    have h2 := ChartGeom.setLIntegral_eq hμ hch hBo inter_subset_left (f := fun _ => 1)
      measurable_const
    simp only [mul_one, lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
      univ_inter] at h2
    rw [← h2]
    refine measure_mono_null ?_ h0
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  have hd : AEMeasurable (fun z => ENNReal.ofReal (h.dens c z)) (volume.restrict B) :=
    (((h.smooth c hch).continuousOn.mono inter_subset_left).aemeasurable
      hBo.measurableSet).ennreal_ofReal
  rw [lintegral_eq_zero_iff' hd] at h1
  have h3 : volume B = 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hBo.measurableSet] at h1
    refine measure_mono_null (fun z hz => ?_) h1
    intro h4
    have h5 := h4 hz
    rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h5
    exact absurd (h.pos c hch z hz.1) (not_lt.2 h5)
  exact (hBo.measure_pos volume ⟨_, hBx⟩).ne' h3

instance isOpenPos_ν (M : MagLine R A) : M.ν.IsOpenPosMeasure := by
  have := isOpenPos_area M.isArea
  have hL := M.L_pos
  refine ⟨fun U hU hne => ?_⟩
  rw [M.ν_eq, Measure.smul_apply, smul_eq_mul]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' (hU.measure_ne_zero _ hne)

end line

/-! ### Orders of zeros on the surface -/

section orders

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

omit [ChartedSpace ℂ X] in
/-- The order of a zero as a growth condition, in a chart. -/
lemma isBigO_chart {c : OpenPartialHomeomorph X ℂ} {f : X → ℂ} {p : X} (hp : p ∈ c.source)
    (hf : AnalyticAt ℂ (fun z => f (c.symm z)) (c p)) (m : ℕ) :
    f =O[𝓝 p] (fun x => (c x - c p) ^ m) ↔
      (m : ℕ∞) ≤ analyticOrderAt (fun z => f (c.symm z)) (c p) := by
  rw [← isBigO_iff_order hf]
  constructor
  · intro h
    have h1 : Filter.Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
      have h2 := c.continuousAt_symm (c.map_source hp)
      rwa [ContinuousAt, c.left_inv hp] at h2
    refine (h.comp_tendsto h1).congr' (Filter.Eventually.of_forall fun z => rfl) ?_
    filter_upwards [c.open_target.mem_nhds (c.map_source hp)] with z hz
    simp only [Function.comp_apply, c.right_inv hz]
  · intro h
    refine (h.comp_tendsto (c.continuousAt hp)).congr' ?_ (Filter.Eventually.of_forall fun z => rfl)
    filter_upwards [c.eventually_left_inverse hp] with x hx
    simp only [Function.comp_apply, hx]

/-- Analyticity and orders do not depend on the chart. -/
lemma change_chart {χ χ' : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) (hχ' : HolChart χ') {x : X}
    (hx : x ∈ χ.source) (hx' : x ∈ χ'.source) {f : X → ℂ}
    (hf : AnalyticAt ℂ (fun z => f (χ.symm z)) (χ x)) :
    AnalyticAt ℂ (fun z => f (χ'.symm z)) (χ' x) ∧
      analyticOrderAt (fun z => f (χ'.symm z)) (χ' x) = analyticOrderAt (fun z => f (χ.symm z)) (χ x) := by
  have h1 := trans_analyticAt hχ' hχ hx' hx
  have h2 : AnalyticAt ℂ (fun z => f (χ.symm z)) (χ (χ'.symm (χ' x))) := by rwa [χ'.left_inv hx']
  have h3 : (fun z => f (χ'.symm z)) =ᶠ[𝓝 (χ' x)]
      (fun z => f (χ.symm z)) ∘ fun z => χ (χ'.symm z) := by
    filter_upwards [ev_trans (c' := χ) hx' hx] with z hz
    simp only [Function.comp_apply, hz.2]
  refine ⟨(AnalyticAt.comp (g := fun z => f (χ.symm z)) (f := fun z => χ (χ'.symm z)) h2 h1).congr
    h3.symm, ?_⟩
  rw [analyticOrderAt_congr h3, analyticOrderAt_comp_of_deriv_ne_zero h1
    (deriv_trans_ne_zero hχ' hχ hx' hx), χ'.left_inv hx']

/-- The same in the physical coordinate. -/
lemma change_phys {E : HolLine X} {w : E.HermWeight} {h : SurfMetric X} {L m R δ : ℝ} {o : X}
    (P : HolLine.PhysFrame w h L m R δ o) {w₀ : ℂ} (hw₀ : ‖w₀‖ < R)
    {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) (hx : P.pt w₀ ∈ χ.source) {f : X → ℂ}
    (hf : AnalyticAt ℂ (fun z => f (χ.symm z)) (χ (P.pt w₀))) :
    AnalyticAt ℂ (fun ζ => f (P.pt ζ)) w₀ ∧
      analyticOrderAt (fun ζ => f (P.pt ζ)) w₀ =
        analyticOrderAt (fun z => f (χ.symm z)) (χ (P.pt w₀)) := by
  obtain ⟨h1, h2⟩ := change_chart hχ P.c_hol hx (P.pt_source hw₀) hf
  rw [P.chart_pt hw₀] at h1 h2
  have h3 : AnalyticAt ℂ (fun ζ : ℂ => P.c o + ζ / P.lam) w₀ := by fun_prop
  have h4 : deriv (fun ζ : ℂ => P.c o + ζ / P.lam) w₀ ≠ 0 := by
    have h5 : HasDerivAt (fun ζ : ℂ => P.c o + ζ / P.lam) (1 / P.lam) w₀ :=
      ((hasDerivAt_id w₀).div_const _).const_add _
    rw [h5.deriv]
    exact one_div_ne_zero P.lam_ne_zero
  refine ⟨AnalyticAt.comp (g := fun z => f (P.c.symm z)) (f := fun ζ : ℂ => P.c o + ζ / P.lam) h1 h3,
    ?_⟩
  rw [← h2]
  exact analyticOrderAt_comp_of_deriv_ne_zero (f := fun z => f (P.c.symm z)) h3 h4

/-- The order of a holomorphic section as a growth condition. -/
lemma vanish_hol_iff {E : HolLine X} {s : E.ι → X → ℂ} (hs : E.IsHol s) (p : X) (m : ℕ) :
    (fun x => s (E.idx p) x) =O[𝓝 p] (fun x => (E.chart (E.idx p) x - E.chart (E.idx p) p) ^ m) ↔
      (m : ℕ∞) ≤ E.ordAt s p :=
  isBigO_chart (E.idx_mem p) (HolLine.Vanish.analyticAt_comp hs (E.idx_mem p)) m

/-- The coefficient of a holomorphic section in a physical frame has the order of the section. -/
lemma coef_order {E : HolLine X} {w : E.HermWeight} {h : SurfMetric X} {L m R δ : ℝ} {o : X}
    (P : HolLine.PhysFrame w h L m R δ o) {i : E.ι} {g : X → ℂ} {F : ℂ → ℂ}
    {w₀ : ℂ} (hw₀ : ‖w₀‖ < R) (hi : P.pt w₀ ∈ (E.chart i).source)
    (hg : AnalyticAt ℂ (fun z => g ((E.chart i).symm z)) (E.chart i (P.pt w₀)))
    (hF : F =ᶠ[𝓝 w₀] fun ζ => g (P.pt ζ) / P.frame.t i (P.pt ζ)) :
    AnalyticAt ℂ F w₀ ∧
      analyticOrderAt F w₀ = analyticOrderAt (fun z => g ((E.chart i).symm z)) (E.chart i (P.pt w₀)) := by
  obtain ⟨h1, h2⟩ := change_phys P hw₀ (E.chart_hol i) hi hg
  have h3 := (change_phys P hw₀ (E.chart_hol i) hi (P.t_analyticAt (P.pt_disc hw₀) hi)).1
  have h4 := P.t_ne hw₀ hi
  have h5 : AnalyticAt ℂ (fun ζ => (P.frame.t i (P.pt ζ))⁻¹) w₀ := h3.inv h4
  have h6 : F =ᶠ[𝓝 w₀] (fun ζ => g (P.pt ζ)) * fun ζ => (P.frame.t i (P.pt ζ))⁻¹ :=
    hF.trans (Filter.Eventually.of_forall fun ζ => div_eq_mul_inv _ _)
  have h7 : analyticOrderAt (fun ζ => (P.frame.t i (P.pt ζ))⁻¹) w₀ = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (inv_ne_zero h4))
  refine ⟨(h1.mul h5).congr h6.symm, ?_⟩
  rw [analyticOrderAt_congr h6, analyticOrderAt_mul h1 h5, h2, h7, add_zero]

/-- The coefficient of a section near a point, in one trivialization. -/
lemma coef_ev {E : HolLine X} {w : E.HermWeight} {h : SurfMetric X} {L m R δ : ℝ} {o : X}
    (P : HolLine.PhysFrame w h L m R δ o) {s : E.ι → X → ℂ} (hs : E.IsSection s) {i : E.ι} {w₀ : ℂ}
    (hw₀ : ‖w₀‖ < R) (hi : P.pt w₀ ∈ (E.chart i).source) :
    ∀ᶠ ζ in 𝓝 w₀, P.coef s ζ = s i (P.pt ζ) / P.frame.t i (P.pt ζ) := by
  filter_upwards [(P.continuousAt_pt hw₀).preimage_mem_nhds ((E.chart i).open_source.mem_nhds hi),
    Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw₀)] with ζ h1 h2
  exact P.coef_eq hs (mem_ball_zero_iff.1 h2) h1

end orders

/-! ### The phase of a local primitive -/

section phase

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

/-- A primitive in one chart is a primitive in all charts. -/
lemma prim_of_primNear {R : RefSurface} {A : ℝ} {M : MagLine R A} {a : closedForms R.X} {y : R.X}
    {ρ : ℝ} {ψ : R.X → ℝ} (h : M.PrimNear a y ρ ψ) :
    Measurable ψ ∧ ∃ V : Set R.X, IsOpen V ∧ (∀ x, M.dist.r y x ≤ ρ → x ∈ V) ∧ Twist.IsPrim a V ψ := by
  obtain ⟨hψ, χ, O, hχ, hO, -, hOt, -, -, hsub, hs, hd⟩ := h
  refine ⟨hψ, χ.source ∩ χ ⁻¹' O, χ.isOpen_inter_preimage hO, hsub, ?_⟩
  rintro χ' hχ' x ⟨hx, hxO⟩ hx'
  have han := trans_analyticAt hχ' hχ hx' hx
  have hxO' : χ (χ'.symm (χ' x)) ∈ O := by rw [χ'.left_inv hx']; exact hxO
  have hc : ContDiffAt ℝ ∞ (fun z => ψ (χ.symm z)) (χ (χ'.symm (χ' x))) :=
    hs.contDiffAt (hO.mem_nhds hxO')
  have hev : (fun z => ψ (χ'.symm z)) =ᶠ[𝓝 (χ' x)]
      fun z => (fun z => ψ (χ.symm z)) (χ (χ'.symm z)) := by
    filter_upwards [ev_trans (c' := χ) hx' hx] with z hz
    simp only [hz.2]
  have hev' : (fun z => (ψ (χ'.symm z) : ℂ)) =ᶠ[𝓝 (χ' x)]
      fun z => (fun z => (ψ (χ.symm z) : ℂ)) (χ (χ'.symm z)) := by
    filter_upwards [hev] with z hz
    simp only [hz]
  refine ⟨ContDiffAt.congr_of_eventuallyEq (ContDiffAt.comp (g := fun z => ψ (χ.symm z))
    (f := fun z => χ (χ'.symm z)) (χ' x) hc ((han.contDiffAt (n := ∞)).restrict_scalars ℝ)) hev, ?_⟩
  have h1 : DifferentiableAt ℝ (fun z => (ψ (χ.symm z) : ℂ)) (χ (χ'.symm (χ' x))) :=
    ofRealCLM.differentiableAt.comp _ (hc.differentiableAt (by simp))
  rw [dbarC_congr hev', dbarC_comp_hol (F := fun z => (ψ (χ.symm z) : ℂ))
    (φ := fun z => χ (χ'.symm z)) h1 han.differentiableAt, ← hd _ hxO', χ'.left_inv hx',
    a.2.2.1 χ' χ hχ' hχ x ⟨hx', hx⟩, mul_comm]

variable {M : LineData X}

/-- A section of the lowest level, multiplied by the phase of a primitive, is holomorphic. -/
lemma twisted_analytic {a : closedForms X} {V : Set X} (hV : IsOpen V) {ψ : X → ℝ}
    (hψ : Twist.IsPrim a V ψ) {s : M.E.ι → X → ℂ} (hs : M.IsTwisted a s) {i : M.E.ι} {x : X}
    (hx : x ∈ V) (hi : x ∈ (M.E.chart i).source) :
    AnalyticAt ℂ (fun z => Twist.e (-ψ ((M.E.chart i).symm z)) * s i ((M.E.chart i).symm z))
      (M.E.chart i x) := by
  set c := M.E.chart i with hc
  have hch : HolChart c := M.E.chart_hol i
  have key : ∀ x ∈ V, x ∈ c.source → DifferentiableAt ℂ
      (fun z => Twist.e (-ψ (c.symm z)) * s i (c.symm z)) (c x) := by
    intro x hx hi
    obtain ⟨h1, h2⟩ := hψ c hch x hx hi
    have h3 : ContDiffAt ℝ ∞ (fun z => -ψ (c.symm z)) (c x) := h1.neg
    have h4 : DifferentiableAt ℝ (fun z => Twist.e (-ψ (c.symm z))) (c x) :=
      ((Twist.contDiff_e.contDiffAt.comp _ h3).differentiableAt (by simp))
    have h5 : dbarC (fun z => ((-ψ (c.symm z) : ℝ) : ℂ)) (c x) = -a.1 c (c x) := by
      have h6 := dbarC_mul (F := fun _ => (-1 : ℂ)) (G := fun z => (ψ (c.symm z) : ℂ)) (z := c x)
        (differentiableAt_const _)
        (ofRealCLM.differentiableAt.comp _ (h1.differentiableAt (by simp)))
      rw [dbarC_const, zero_mul, zero_add, h2] at h6
      simp only [neg_one_mul] at h6
      rw [← h6]
      simp only [ofReal_neg]
    have h7 := hs.1.differentiableAt i hi
    refine hol_of_dbarC (h4.mul h7) ?_
    have h8 := hs.2 i x hi
    rw [HolLine.dbar_of_mem s hi] at h8
    rw [dbarC_mul (F := fun z => Twist.e (-ψ (c.symm z))) (G := fun z => s i (c.symm z)) h4 h7, h8,
      Twist.dbarC_e (h3.differentiableAt (by simp)), h5, c.left_inv hi]
    ring
  have hO : IsOpen (c.target ∩ c.symm ⁻¹' V) := c.symm.isOpen_inter_preimage hV
  refine DifferentiableOn.analyticAt (s := c.target ∩ c.symm ⁻¹' V) (fun z hz => ?_)
    (hO.mem_nhds ⟨c.map_source hi, by rw [mem_preimage, c.left_inv hi]; exact hx⟩)
  have h1 := key (c.symm z) hz.2 (c.map_target hz.1)
  rw [c.right_inv hz.1] at h1
  exact h1.differentiableWithinAt

variable {h : SurfMetric X} {L m R δ : ℝ} {o : X}

/-- The coefficient of a section of the lowest level in a physical frame, multiplied by the phase of a
primitive. -/
def pcoef (P : HolLine.PhysFrame M.w h L m R δ o) (ψ : X → ℝ) (s : M.E.ι → X → ℂ) (ζ : ℂ) : ℂ :=
  Twist.e (-ψ (P.pt ζ)) * P.coef s ζ

lemma norm_pcoef (P : HolLine.PhysFrame M.w h L m R δ o) (ψ : X → ℝ) (s : M.E.ι → X → ℂ) (ζ : ℂ) :
    ‖pcoef P ψ s ζ‖ = ‖P.coef s ζ‖ := by
  rw [pcoef, norm_mul, Twist.norm_e, one_mul]

/-- It is holomorphic, and its orders are the orders of the zeros of the section. -/
lemma pcoef_spec (P : HolLine.PhysFrame M.w h L m R δ o) {a : closedForms X} {V : Set X}
    (hV : IsOpen V) {ψ : X → ℝ} (hψ : Twist.IsPrim a V ψ) {s : M.E.ι → X → ℂ} (hs : M.IsTwisted a s)
    {w₀ : ℂ} (hw₀ : ‖w₀‖ < R) (hx : P.pt w₀ ∈ V) :
    AnalyticAt ℂ (pcoef P ψ s) w₀ ∧
      ∀ n : ℕ, M.VanishTo s (P.pt w₀) n ↔ (n : ℕ∞) ≤ analyticOrderAt (pcoef P ψ s) w₀ := by
  have hi := M.E.idx_mem (P.pt w₀)
  set i := M.E.idx (P.pt w₀) with hidx
  have hg := twisted_analytic hV hψ hs hx hi
  have hF : pcoef P ψ s =ᶠ[𝓝 w₀]
      fun ζ => (fun x => Twist.e (-ψ x) * s i x) (P.pt ζ) / P.frame.t i (P.pt ζ) := by
    filter_upwards [coef_ev P hs.1 hw₀ hi] with ζ hζ
    rw [pcoef, hζ, mul_div_assoc]
  obtain ⟨h1, h2⟩ := coef_order P (g := fun x => Twist.e (-ψ x) * s i x) hw₀ hi hg hF
  refine ⟨h1, fun n => ?_⟩
  rw [h2, ← isBigO_chart (f := fun x => Twist.e (-ψ x) * s i x) hi hg]
  have h3 : (fun x => ‖Twist.e (-ψ x) * s i x‖) = fun x => ‖s i x‖ := by
    funext x
    rw [norm_mul, Twist.norm_e, one_mul]
  rw [← Asymptotics.isBigO_norm_left, h3, Asymptotics.isBigO_norm_left]
  rfl

end phase

/-! ### Distances in a physical frame -/

section distances

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [MeasurableSpace X] {A : ℝ}
  {h : SurfMetric X} {μ : Measure X} {E : HolLine X} {w : E.HermWeight} {L R δ : ℝ} {o : X}

omit [T2Space X] [MeasurableSpace X] in
lemma pt_zero {m : ℝ} (P : HolLine.PhysFrame w h L m R δ o) : P.pt 0 = o := by
  rw [HolLine.PhysFrame.pt, zero_div, add_zero, P.c.left_inv P.mem]

/-- Points close to the point with the coordinate `w₀` have a coordinate close to `w₀`. -/
lemma near_of_dist (g : BoundedGeom A h μ) (hL : 0 < L ^ 2) {κ : ℝ}
    (P : HolLine.PhysFrame w h L 1 R δ o) (hδ : δ ≤ 1 / 4) {w₀ : ℂ} (hw₀ : ‖w₀‖ + 1 / 4 < R)
    (P' : HolLine.PhysFrame w h L 1 R δ (P.pt w₀))
    (hP' : ∀ R₁ : ℝ, 0 < R₁ → R₁ ≤ R → ∀ y, g.dist L (P.pt w₀) y ≤ R₁ / κ →
      ∃ ζ : ℂ, ‖ζ‖ < R₁ ∧ P'.pt ζ = y) {p : X} (hp : g.dist L p (P.pt w₀) < 1 / 16 / κ) :
    ∃ y : ℂ, ‖y - w₀‖ ≤ 1 / 8 ∧ P.pt y = p := by
  have h0 := norm_nonneg w₀
  obtain ⟨ζ, hζ, hζp⟩ := hP' (1 / 16) (by norm_num) (by linarith) p
    (by rw [g.dist_comm]; exact hp.le)
  obtain ⟨y, hy, hyp⟩ := P'.trans_mem P hL hδ (ρ := 1 / 16) (z := 0) (z' := w₀)
    (by rw [norm_zero]; linarith) (by linarith) (pt_zero P') (ζ := ζ) (mem_ball_zero_iff.2 hζ)
  rw [sub_zero] at hy
  exact ⟨y, by linarith, by rw [← hyp, hζp]⟩

end distances

/-! ### The radial weight -/

section weight

/-- A tent function around the radius `r₀`. -/
def tent (r₀ s : ℝ) : ℝ := max 0 (1 / 4 - |s - r₀|)

lemma tent_continuous (r₀ : ℝ) : Continuous (tent r₀) := by unfold tent; fun_prop

lemma tent_nonneg (r₀ s : ℝ) : 0 ≤ tent r₀ s := le_max_left _ _

lemma tent_le (r₀ s : ℝ) : tent r₀ s ≤ 1 / 4 :=
  max_le (by norm_num) (by linarith [abs_nonneg (s - r₀)])

lemma tent_ne {r₀ s : ℝ} (h : tent r₀ s ≠ 0) : |s - r₀| < 1 / 4 := by
  by_contra h1
  exact h (max_eq_left (by linarith [not_lt.1 h1]))

lemma tent_zero_left {r₀ s : ℝ} (h : s ≤ r₀ - 1 / 4) : tent r₀ s = 0 := by
  by_contra h1
  have := (abs_lt.1 (tent_ne h1)).1
  linarith

lemma tent_zero_right {r₀ s : ℝ} (h : r₀ + 1 / 4 ≤ s) : tent r₀ s = 0 := by
  by_contra h1
  have := (abs_lt.1 (tent_ne h1)).2
  linarith

/-- The total mass of the weight. -/
def tentMass (r₀ : ℝ) : ℝ := ∫ z : ℂ, tent r₀ ‖z‖

lemma tentMass_ge {r₀ : ℝ} (hr₀ : 0 ≤ r₀) : Real.pi / 512 ≤ tentMass r₀ := by
  have hc : Continuous fun z : ℂ => tent r₀ ‖z‖ := (tent_continuous r₀).comp continuous_norm
  have hi : Integrable fun z : ℂ => tent r₀ ‖z‖ := by
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r₀ + 1 / 4)) ?_)
    intro z hz
    rw [mem_closedBall_zero_iff]
    by_contra h1
    exact hz (tent_zero_right (not_le.1 h1).le)
  have h1 : ∫ z in Metric.ball (r₀ : ℂ) (1 / 8), (1 / 8 : ℝ) ≤ tentMass r₀ := by
    refine le_trans ?_ (setIntegral_le_integral (s := Metric.ball (r₀ : ℂ) (1 / 8)) hi
      (Filter.Eventually.of_forall fun z => tent_nonneg _ _))
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hi.integrableOn
      measurableSet_ball fun z hz => ?_
    have h2 : |‖z‖ - r₀| ≤ ‖z - r₀‖ := by
      have h3 := abs_norm_sub_norm_le z (r₀ : ℂ)
      rwa [norm_real, Real.norm_of_nonneg hr₀] at h3
    have h3 := mem_ball_iff_norm.1 hz
    exact le_max_of_le_right (by linarith)
  refine le_trans (le_of_eq ?_) h1
  rw [setIntegral_const, Measure.real, Complex.volume_ball, smul_eq_mul]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_real_pi]
  rw [ENNReal.toReal_ofReal (by norm_num)]
  ring

end weight

/-! ### The kernel of the moving pin -/

section kernel

variable {R : RefSurface} {A : ℝ} {M : MagLine R A} {R₀ δ : ℝ} {y₀ : R.X}

lemma setIntegral_disc_line (P : HolLine.PhysFrame M.w M.h M.L 1 R₀ δ y₀) {f : R.X → ℂ}
    (hf : AEStronglyMeasurable f M.ν) :
    ∫ x in P.disc, f x ∂M.ν =
      ∫ ζ in Metric.ball (0 : ℂ) R₀, ((P.cdens ζ / Real.pi : ℝ) : ℂ) * f (P.pt ζ) := by
  rw [M.ν_eq] at hf ⊢
  exact setIntegral_disc P (pow_pos M.L_pos 2) M.isArea hf

/-- The physical coordinate, extended by zero. -/
def coord (P : HolLine.PhysFrame M.w M.h M.L 1 R₀ δ y₀) : R.X → ℂ := P.disc.indicator P.phys

/-- The frame in the measurable unit frame, extended by zero. -/
def unitFrame (P : HolLine.PhysFrame M.w M.h M.L 1 R₀ δ y₀) : R.X → ℂ :=
  P.disc.indicator fun x => (√(M.w.w (M.j x) x) : ℂ) * P.frame.t (M.j x) x

lemma coord_measurable (P : HolLine.PhysFrame M.w M.h M.L 1 R₀ δ y₀) : Measurable (coord P) := by
  classical
  have h1 : ContinuousOn P.phys P.disc :=
    continuousOn_const.mul ((P.c.continuousOn.mono inter_subset_left).sub continuousOn_const)
  rw [coord, ← piecewise_eq_indicator]
  exact h1.measurable_piecewise continuousOn_const P.isOpen_disc.measurableSet

lemma unitFrame_measurable (P : HolLine.PhysFrame M.w M.h M.L 1 R₀ δ y₀) :
    Measurable (unitFrame P) :=
  measurable_comp M.toLineData P.isOpen_disc fun _ _ hx =>
    (Twist.continuousAt_of_chart hx.2 (P.t_analyticAt hx.1 hx.2).continuousAt).continuousWithinAt

lemma le_unitFrame (P : HolLine.PhysFrame M.w M.h M.L 1 R₀ δ y₀) (hδ : δ ≤ 1 / 4) {x : R.X}
    (hx : x ∈ P.disc) : Real.exp (-(R₀ ^ 2 + 1) / 2) ≤ ‖unitFrame P x‖ := by
  have hw := M.w.pos _ x (M.j_mem x)
  have h0 := P.norm_phys hx
  have h2 : ‖unitFrame P x‖ ^ 2 = Real.exp (-P.φ (P.c x)) := by
    have h3 := P.frame.norm (M.j x) (P.c x) hx.2 (by rw [P.c.left_inv hx.1]; exact M.j_mem x)
    rw [P.c.left_inv hx.1] at h3
    rw [← h3, unitFrame, indicator_of_mem hx, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hw.le]
  have h3 : P.φ (P.c x) ≤ R₀ ^ 2 + 1 := by
    have h4 := P.near (P.phys x) h0
    have h5 : P.c y₀ + P.phys x / P.lam = P.c x := by
      have h6 := P.lam_ne_zero
      rw [HolLine.PhysFrame.phys]
      field_simp
      ring
    rw [h5] at h4
    have h6 := (abs_le.1 h4).2
    have h7 := pow_le_pow_left₀ (norm_nonneg _) h0.le 2
    linarith
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h2, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  push_cast
  linarith

/-- The kernel at `ζ = 0`, up to complex conjugation. -/
def ker (P : HolLine.PhysFrame M.w M.h M.L 1 R₀ δ y₀) (r₀ : ℝ) (q : ℂ → ℂ) (x : R.X) : ℂ :=
  ((Real.pi * tent r₀ ‖coord P x‖ : ℝ) : ℂ) /
    (((tentMass r₀ * P.cdens (coord P x) : ℝ) : ℂ) * (q (coord P x) * unitFrame P x))

lemma ker_measurable (P : HolLine.PhysFrame M.w M.h M.L 1 R₀ δ y₀) (r₀ : ℝ) {q : ℂ → ℂ}
    (hq : Continuous q) : Measurable (ker P r₀ q) := by
  have h1 := coord_measurable P
  have h2 := unitFrame_measurable P
  have h3 := P.cdens_measurable.comp h1
  have h4 := (tent_continuous r₀).measurable.comp h1.norm
  have h5 := hq.measurable.comp h1
  exact (measurable_ofReal.comp (h4.const_mul _)).div
    ((measurable_ofReal.comp (h3.const_mul _)).mul (h5.mul h2))

/-- Where the kernel does not vanish. -/
lemma mem_of_tent {P : HolLine.PhysFrame M.w M.h M.L 1 R₀ δ y₀} {r₀ : ℝ} (hr₀ : 2 ≤ r₀) {x : R.X}
    (h : tent r₀ ‖coord P x‖ ≠ 0) :
    x ∈ P.disc ∧ coord P x = P.phys x ∧ |‖P.phys x‖ - r₀| < 1 / 4 := by
  by_cases hx : x ∈ P.disc
  · have h1 : coord P x = P.phys x := indicator_of_mem hx _
    rw [h1] at h
    exact ⟨hx, h1, tent_ne h⟩
  · refine absurd (tent_zero_left ?_) h
    rw [coord, indicator_of_notMem hx, norm_zero]
    linarith

lemma ker_zero {P : HolLine.PhysFrame M.w M.h M.L 1 R₀ δ y₀} {r₀ : ℝ} {q : ℂ → ℂ} {x : R.X}
    (h : tent r₀ ‖coord P x‖ = 0) : ker P r₀ q x = 0 := by
  rw [ker, h]
  simp

/-- The bound for the kernel. -/
def kerBound (R₀ b : ℝ) : ℝ := 512 / (b * Real.exp (-(R₀ ^ 2 + 1) / 2))

lemma ker_le (P : HolLine.PhysFrame M.w M.h M.L 1 R₀ δ y₀) (hδ : δ ≤ 1 / 4) {r₀ : ℝ} (hr₀ : 2 ≤ r₀)
    {q : ℂ → ℂ} {b : ℝ} (hb : 0 < b) (hq : ∀ ζ : ℂ, |‖ζ‖ - r₀| < 1 / 4 → b ≤ ‖q ζ‖) (x : R.X) :
    ‖ker P r₀ q x‖ ≤ kerBound R₀ b := by
  have hK : 0 ≤ kerBound R₀ b := by unfold kerBound; positivity
  by_cases h : tent r₀ ‖coord P x‖ = 0
  · rw [ker_zero h, norm_zero]
    exact hK
  obtain ⟨hx, h1, h2⟩ := mem_of_tent hr₀ h
  have h3 := le_unitFrame P hδ hx
  have h4 := tentMass_ge (by linarith : 0 ≤ r₀)
  have h5 : 3 / 4 ≤ P.cdens (P.phys x) := by
    have := (abs_le.1 (P.cdens_near (P.norm_phys hx))).1
    linarith
  have h6 := hq _ h2
  have h7 := tent_le r₀ ‖P.phys x‖
  have h8 := tent_nonneg r₀ ‖P.phys x‖
  have hpi := Real.pi_pos
  set e := Real.exp (-(R₀ ^ 2 + 1) / 2) with he
  have he0 : 0 < e := Real.exp_pos _
  rw [ker, h1, norm_div, norm_mul, norm_mul, norm_real, norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by nlinarith), kerBound,
    div_le_div_iff₀ (by
      have : 0 < tentMass r₀ * P.cdens (P.phys x) := by nlinarith
      have h9 : 0 < ‖q (P.phys x)‖ := by linarith
      have h10 : 0 < ‖unitFrame P x‖ := by linarith
      positivity) (by positivity)]
  have h9 : Real.pi / 512 * (3 / 4) ≤ tentMass r₀ * P.cdens (P.phys x) :=
    mul_le_mul h4 h5 (by norm_num) (by linarith)
  have h10 : b * e ≤ ‖q (P.phys x)‖ * ‖unitFrame P x‖ :=
    mul_le_mul h6 h3 he0.le (by linarith)
  have h11 : Real.pi / 512 * (3 / 4) * (b * e) ≤
      tentMass r₀ * P.cdens (P.phys x) * (‖q (P.phys x)‖ * ‖unitFrame P x‖) :=
    mul_le_mul h9 h10 (by positivity) (by linarith [mul_pos hpi (by norm_num : (0 : ℝ) < 1 / 512)])
  have h12 : Real.pi * tent r₀ ‖P.phys x‖ * (b * e) ≤ Real.pi * (1 / 4) * (b * e) := by gcongr
  nlinarith [mul_pos hpi (mul_pos hb he0)]

/-- The factor of the operator that moves the pin. -/
def shift (P : HolLine.PhysFrame M.w M.h M.L 1 R₀ δ y₀) (x : R.X) : ℂ :=
  {x : R.X | 7 / 4 ≤ ‖coord P x‖}.indicator (fun x => (conj (coord P x))⁻¹) x

lemma shift_measurable (P : HolLine.PhysFrame M.w M.h M.L 1 R₀ δ y₀) : Measurable (shift P) := by
  have h1 := coord_measurable P
  have h2 : MeasurableSet {x : R.X | 7 / 4 ≤ ‖coord P x‖} := measurableSet_le measurable_const h1.norm
  exact ((continuous_conj.measurable.comp h1).inv).indicator h2

lemma shift_le (P : HolLine.PhysFrame M.w M.h M.L 1 R₀ δ y₀) (x : R.X) : ‖shift P x‖ ≤ 4 / 7 := by
  by_cases h : 7 / 4 ≤ ‖coord P x‖
  · rw [shift, indicator_of_mem (show x ∈ {x : R.X | 7 / 4 ≤ ‖coord P x‖} from h), norm_inv,
      RCLike.norm_conj, inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  · rw [shift, indicator_of_notMem (show x ∉ {x : R.X | 7 / 4 ≤ ‖coord P x‖} from h), norm_zero]
    norm_num

/-- **The kernel of the moving pin**: a smooth family of vectors, with bounds, that live in the annulus
`| |ζ| - r₀ | < 1/4`. -/
lemma exists_kernel (P : HolLine.PhysFrame M.w M.h M.L 1 R₀ δ y₀) (hδ : δ ≤ 1 / 4) {r₀ : ℝ}
    (hr₀ : 2 ≤ r₀) {q : ℂ → ℂ} (hqc : Continuous q) {b : ℝ} (hb : 0 < b)
    (hq : ∀ ζ : ℂ, |‖ζ‖ - r₀| < 1 / 4 → b ≤ ‖q ζ‖) {ρ G : ℝ}
    (hρ : ∀ x ∈ P.disc, M.dist.r y₀ x ≤ ρ) (hG : M.ν.real {x | M.dist.r y₀ x ≤ ρ} ≤ G) :
    ∃ ℓ : ℂ → M.Space, ContDiffOn ℝ ∞ ℓ (Metric.ball 0 1) ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖ℓ ζ‖ ≤ 28 * (kerBound R₀ b * √G) ∧
        ‖fderiv ℝ ℓ ζ‖ ≤ 28 * (kerBound R₀ b * √G) ∧
        ℓ ζ =ᵐ[M.ν] fun x => conj (ker P r₀ q x * (coord P x / (coord P x - ζ))) := by
  have hK : 0 ≤ kerBound R₀ b := by unfold kerBound; positivity
  have hm := ker_measurable P r₀ hqc
  have hm' : Measurable fun x => conj (ker P r₀ q x) := continuous_conj.measurable.comp hm
  have hle := ker_le P hδ hr₀ hb hq
  have hmem : MemLp (fun x => conj (ker P r₀ q x)) 2 M.ν :=
    MemLp.of_bound hm'.aestronglyMeasurable (kerBound R₀ b)
      (Filter.Eventually.of_forall fun x => by rw [RCLike.norm_conj]; exact hle x)
  set u : M.Space := hmem.toLp _ with hu
  have hS : MeasurableSet {x | M.dist.r y₀ x ≤ ρ} := measurableSet_le (M.dist.meas y₀) measurable_const
  have hun : ‖u‖ ≤ kerBound R₀ b * √G := by
    have hG0 : 0 ≤ G := measureReal_nonneg.trans hG
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hG0, Tame.norm_sq_eq]
    calc ∫ x, ‖u x‖ ^ 2 ∂M.ν
        ≤ ∫ x, {x | M.dist.r y₀ x ≤ ρ}.indicator (fun _ => kerBound R₀ b ^ 2) x ∂M.ν := by
          refine integral_mono_ae (Tame.integrable_sq u)
            ((integrable_const _).indicator hS) ?_
          filter_upwards [hmem.coeFn_toLp] with x hx
          rw [hx, RCLike.norm_conj]
          by_cases h : tent r₀ ‖coord P x‖ = 0
          · rw [ker_zero h, norm_zero]
            have : 0 ≤ {x | M.dist.r y₀ x ≤ ρ}.indicator (fun _ => kerBound R₀ b ^ 2) x :=
              indicator_nonneg (fun _ _ => sq_nonneg _) x
            simpa using this
          · rw [indicator_of_mem (show x ∈ {x | M.dist.r y₀ x ≤ ρ} from hρ x (mem_of_tent hr₀ h).1)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hle x) 2
      _ = kerBound R₀ b ^ 2 * M.ν.real {x | M.dist.r y₀ x ≤ ρ} := by
          rw [integral_indicator_const _ hS, smul_eq_mul, mul_comm]
      _ ≤ kerBound R₀ b ^ 2 * G := mul_le_mul_of_nonneg_left hG (sq_nonneg _)
  obtain ⟨T, hT⟩ := exists_isMult (ν := M.ν) (shift_measurable P) (shift_le P)
  have hTn : ‖T‖ ≤ 4 / 7 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f => ?_
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hT f] with y hy
    rw [hy, norm_mul]
    exact mul_le_mul_of_nonneg_right (shift_le P y) (norm_nonneg _)
  obtain ⟨h1, h2⟩ := resolvent_family hTn u
  refine ⟨_, h1, fun ζ hζ => ?_⟩
  have hζ1 := mem_ball_zero_iff.1 hζ
  have hζ' : ‖(starRingEnd ℂ) ζ‖ < 1 := by rwa [RCLike.norm_conj]
  obtain ⟨-, h3, h4⟩ := resolvent_spec hTn u (z := conj ζ) (by linarith)
  have hu0 := norm_nonneg u
  refine ⟨by linarith, (h2 ζ hζ).trans (by linarith), ?_⟩
  set y : M.Space := Ring.inverse (1 - conj ζ • T) u with hy
  have h5 : y =ᵐ[M.ν] fun x => u x + conj ζ * (shift P x * y x) := by
    have h6 : (y : R.X → ℂ) =ᵐ[M.ν] ((u + conj ζ • T y : M.Space) : R.X → ℂ) := by rw [← h3]
    filter_upwards [h6, Lp.coeFn_add u (conj ζ • T y), Lp.coeFn_smul (conj ζ) (T y), hT y]
      with x e1 e2 e3 e4
    refine e1.trans ?_
    rw [e2, Pi.add_apply, e3, Pi.smul_apply, e4, smul_eq_mul]
  filter_upwards [h5, hmem.coeFn_toLp] with x e1 e2
  rw [e2] at e1
  have e3 : y x * (1 - conj ζ * shift P x) = conj (ker P r₀ q x) := by
    linear_combination e1
  by_cases h : tent r₀ ‖coord P x‖ = 0
  · rw [ker_zero h] at e3 ⊢
    rw [zero_mul, map_zero]
    rw [map_zero] at e3
    refine (mul_eq_zero.1 e3).resolve_right fun h7 => ?_
    have h8 : ‖conj ζ * shift P x‖ < 1 := by
      rw [norm_mul]
      have := shift_le P x
      nlinarith [norm_nonneg (shift P x), norm_nonneg (conj ζ)]
    rw [← sub_eq_zero.1 h7, norm_one] at h8
    exact lt_irrefl _ h8
  · obtain ⟨hx, h6, h7⟩ := mem_of_tent hr₀ h
    rw [← h6] at h7
    have h8 : 7 / 4 < ‖coord P x‖ := by linarith [(abs_lt.1 h7).1]
    have h9 : shift P x = (conj (coord P x))⁻¹ :=
      indicator_of_mem (show x ∈ {x : R.X | 7 / 4 ≤ ‖coord P x‖} from h8.le) _
    have h10 : coord P x ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h8
      linarith
    have h11 : coord P x - ζ ≠ 0 := by
      intro h0
      rw [sub_eq_zero.1 h0] at h8
      linarith
    have h12 : conj (coord P x) ≠ 0 := (map_ne_zero _).2 h10
    have h13 : conj (coord P x) - conj ζ ≠ 0 := by
      rw [← map_sub]
      exact (map_ne_zero _).2 h11
    rw [h9] at e3
    rw [map_mul, ← e3, map_div₀, map_sub]
    field_simp

/-- **The pairing with the kernel** is the value of the quotient at `ζ`. -/
lemma pairing (P : HolLine.PhysFrame M.w M.h M.L 1 R₀ δ y₀) (hδ : δ ≤ 1 / 4) {r₀ : ℝ}
    (hr₀ : 2 ≤ r₀) (hR₀ : r₀ + 1 / 2 ≤ R₀) {q : ℂ → ℂ}
    (hq : ∀ ζ : ℂ, |‖ζ‖ - r₀| < 1 / 4 → q ζ ≠ 0) {ζ : ℂ} (hζ : ‖ζ‖ < 1) {l v f : M.Space}
    (hl : l =ᵐ[M.ν] fun x => conj (ker P r₀ q x * (coord P x / (coord P x - ζ)))) {ψ : R.X → ℝ}
    (hv : IsPhase ψ l v) {N : ℂ → ℂ} (hN : DifferentiableOn ℂ N (Metric.ball 0 (r₀ + 1 / 2)))
    (hf : ∀ᵐ x ∂M.ν, x ∈ P.disc → |‖P.phys x‖ - r₀| < 1 / 4 →
      Twist.e (-ψ x) * f x = N (P.phys x) * q (P.phys x) * unitFrame P x) :
    ⟪v, f⟫_ℂ = N ζ := by
  have hm := tentMass_ge (by linarith : 0 ≤ r₀)
  have hpi := Real.pi_pos
  have hm0 : 0 < tentMass r₀ := lt_of_lt_of_le (by positivity) hm
  have hmc : (tentMass r₀ : ℂ) ≠ 0 := ofReal_ne_zero.2 hm0.ne'
  have hpic : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
  set H : R.X → ℂ := P.disc.indicator fun x =>
    ((Real.pi * tent r₀ ‖P.phys x‖ : ℝ) : ℂ) / ((tentMass r₀ * P.cdens (P.phys x) : ℝ) : ℂ) *
      (P.phys x / (P.phys x - ζ) * N (P.phys x)) with hH
  have hcd {x : ℂ} (hx : ‖x‖ < R₀) : (P.cdens x : ℂ) ≠ 0 := by
    have := (abs_le.1 (P.cdens_near hx)).1
    exact ofReal_ne_zero.2 (by linarith)
  have h1 : (fun x => ⟪v x, f x⟫_ℂ) =ᵐ[M.ν] H := by
    filter_upwards [hl, hv, hf] with x e1 e2 e3
    have e4 : ⟪v x, f x⟫_ℂ = ker P r₀ q x * (coord P x / (coord P x - ζ)) * (Twist.e (-ψ x) * f x) := by
      have e5 : conj (exp (2 * Real.pi * I * ψ x)) = Twist.e (-ψ x) := by
        rw [← exp_conj, Twist.e]
        congr 1
        simp only [map_mul, conj_I, conj_ofReal, map_ofNat]
        push_cast
        ring
      rw [RCLike.inner_apply, e2, e1, map_mul, e5, conj_conj]
      ring
    rw [e4]
    by_cases h : tent r₀ ‖coord P x‖ = 0
    · rw [ker_zero h, zero_mul, zero_mul, hH]
      by_cases hx : x ∈ P.disc
      · rw [coord, indicator_of_mem hx] at h
        rw [indicator_of_mem hx, h]
        simp
      · rw [indicator_of_notMem hx]
    · obtain ⟨hx, h6, h7⟩ := mem_of_tent hr₀ h
      have h8 := hq _ h7
      have h9 : unitFrame P x ≠ 0 := by
        rw [← norm_pos_iff]
        exact (Real.exp_pos _).trans_le (le_unitFrame P hδ hx)
      have h10 := hcd (P.norm_phys hx)
      rw [e3 hx h7, hH, indicator_of_mem hx, ker, h6]
      push_cast
      field_simp
  have hHm : AEStronglyMeasurable H M.ν :=
    ((Lp.aestronglyMeasurable v).inner (Lp.aestronglyMeasurable f)).congr h1
  rw [L2.inner_def, integral_congr_ae h1,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := P.disc)
      (fun x hx => indicator_of_notMem hx _), setIntegral_disc_line P hHm]
  have h2 : ∫ w in Metric.ball (0 : ℂ) R₀, ((P.cdens w / Real.pi : ℝ) : ℂ) * H (P.pt w) =
      ∫ w in Metric.ball (0 : ℂ) R₀, (tentMass r₀ : ℂ)⁻¹ *
        ((tent r₀ ‖w‖ : ℂ) * (w / (w - ζ) * N w)) := by
    refine setIntegral_congr_fun measurableSet_ball fun w hw => ?_
    have hw' := mem_ball_zero_iff.1 hw
    have h10 := hcd hw'
    simp only [hH]
    rw [indicator_of_mem (P.pt_disc hw'), P.phys_pt hw']
    push_cast
    field_simp
  rw [h2, setIntegral_eq_integral_of_forall_compl_eq_zero, integral_const_mul,
    cauchy_radial (tent_continuous r₀) (r₁ := r₀ - 1 / 4) (r₂ := r₀ + 1 / 4) (R' := r₀ + 1 / 2)
      (fun s hs => tent_zero_left hs) (fun s hs => tent_zero_right hs) (by linarith) hN
      (by linarith), integral_complex_ofReal, ← tentMass, inv_mul_cancel_left₀ hmc]
  intro w hw
  rw [mem_ball_zero_iff, not_lt] at hw
  rw [tent_zero_right (by linarith : r₀ + 1 / 4 ≤ ‖w‖)]
  simp

end kernel

/-! ### The pins near the centre of a frame -/

section pins

/-- A radius between `2` and `k + 2` whose circle stays away from all pins, and the product `q` of the
zeros inside. -/
lemma exists_pins {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X} {w : E.HermWeight}
    {h : SurfMetric X} {L m R δ : ℝ} {o : X} (P : HolLine.PhysFrame w h L m R δ o) {k : ℕ}
    (hR : R = k + 4) {Z : X →₀ ℕ} (hZ : Z.degree = k) :
    ∃ (r₀ : ℝ) (q : ℂ → ℂ), 2 ≤ r₀ ∧ r₀ ≤ k + 2 ∧ Differentiable ℂ q ∧
      (∀ ζ : ℂ, |‖ζ‖ - r₀| < 1 / 4 → (1 / 4) ^ k ≤ ‖q ζ‖ ∧ ‖q ζ‖ ≤ (2 * k + 6) ^ k) ∧
      (∀ ζ : ℂ, ‖ζ‖ < r₀ + 1 / 2 → analyticOrderAt q ζ = Z (P.pt ζ)) ∧
      ∀ y : ℂ, ‖y‖ < R → P.pt y ∈ Z.support → 1 / 2 ≤ |‖y‖ - r₀| := by
  classical
  set S : Finset X := Z.support.filter (· ∈ P.disc) with hS
  have hcard : (S.image fun p => ‖P.phys p‖).card ≤ k := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    rw [← hZ, Finsupp.degree_apply, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun p hp => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hp)
  obtain ⟨j, hj, hjS⟩ := exists_radius hcard
  have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  set T : Finset X := S.filter fun p => ‖P.phys p‖ < j + 2 with hT
  have hsum : ∑ p ∈ T, Z p ≤ k := by
    rw [← hZ, Finsupp.degree_apply]
    exact Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have haway (y : ℂ) (hy : ‖y‖ < R) (hp : P.pt y ∈ Z.support) : 1 / 2 ≤ |‖y‖ - (j + 2)| := by
    have h1 : P.pt y ∈ S := Finset.mem_filter.2 ⟨hp, P.pt_disc hy⟩
    have h2 := hjS _ (Finset.mem_image_of_mem (fun p => ‖P.phys p‖) h1)
    rwa [P.phys_pt hy] at h2
  have hnorm {ζ : ℂ} (hζ : |‖ζ‖ - (j + 2)| < 1 / 4) {p : X} (hp : p ∈ T) :
      1 / 4 ≤ ‖ζ - P.phys p‖ ∧ ‖ζ - P.phys p‖ ≤ 2 * k + 6 := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    have h3 := hjS _ (Finset.mem_image_of_mem (fun p => ‖P.phys p‖) h1)
    obtain ⟨h4, h5⟩ := abs_lt.1 hζ
    have h6 := norm_sub_norm_le ζ (P.phys p)
    have h7 := norm_sub_le ζ (P.phys p)
    have h8 : ‖P.phys p‖ ≤ j + 2 - 1 / 2 := by
      rw [abs_of_neg (by linarith)] at h3
      linarith
    constructor <;> linarith
  refine ⟨j + 2, zeros T P.phys Z, by linarith, by linarith, zeros_differentiable _ _ _,
    fun ζ hζ => ⟨le_norm_zeros T _ _ (by norm_num) (by norm_num) (fun p hp => (hnorm hζ hp).1) hsum,
      norm_zeros_le T _ _ (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
                              linarith) (fun p hp => (hnorm hζ hp).2) hsum⟩, fun ζ hζ => ?_, haway⟩
  have hζR : ‖ζ‖ < R := by linarith
  rw [zeros_order, Finset.sum_eq_single (P.pt ζ)]
  · rw [ite_eq_left (P.phys_pt hζR)]
  · intro p hp hne
    refine ite_eq_right fun h1 => hne ?_
    rw [← h1, P.pt_phys (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2]
  · intro hp
    rw [ite_eq_left (P.phys_pt hζR)]
    by_contra h1
    have h2 : P.pt ζ ∈ Z.support := Finsupp.mem_support_iff.2 fun h3 => h1 (by rw [h3]; rfl)
    have h3 := haway ζ hζR h2
    refine hp (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h2, P.pt_disc hζR⟩, ?_⟩)
    rw [P.phys_pt hζR]
    by_contra h4
    rw [abs_of_nonneg (by linarith)] at h3
    linarith

end pins

/-! ### The quotient of a section by the zeros -/

section quotient

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] {M : LineData X}
  {h : SurfMetric X} {L m R δ : ℝ} {o : X}

lemma vanishTo_mono {s : M.E.ι → X → ℂ} {p : X} {n d : ℕ} (hs : M.VanishTo s p (n + d)) :
    M.VanishTo s p n := by
  have h1 : (fun x => (M.E.chart (M.E.idx p) x - M.E.chart (M.E.idx p) p) ^ d) =O[𝓝 p]
      fun _ => (1 : ℂ) := by
    have h2 := (M.E.chart (M.E.idx p)).continuousAt (M.E.idx_mem p)
    exact ((h2.sub continuousAt_const).pow d).tendsto.isBigO_one ℂ
  refine Asymptotics.IsBigO.trans hs ?_
  have h2 := (Asymptotics.isBigO_refl
    (fun x => (M.E.chart (M.E.idx p) x - M.E.chart (M.E.idx p) p) ^ n) (𝓝 p)).mul h1
  simpa only [pow_add, mul_one] using h2

/-- The coefficient of a section that vanishes on `Z` is divisible by the product of the zeros. -/
lemma exists_quot (P : HolLine.PhysFrame M.w h L m R δ o) {a : closedForms X} {V : Set X}
    (hV : IsOpen V) {ψ : X → ℝ} (hψ : Twist.IsPrim a V ψ) {s : M.E.ι → X → ℂ} (hs : M.IsTwisted a s)
    {Z : X →₀ ℕ} (hsZ : ∀ p, M.VanishTo s p (Z p)) {r : ℝ} (hr : r ≤ R)
    (hrV : ∀ ζ : ℂ, ‖ζ‖ < r → P.pt ζ ∈ V) {q : ℂ → ℂ} (hq : Differentiable ℂ q)
    (hqo : ∀ ζ : ℂ, ‖ζ‖ < r → analyticOrderAt q ζ = Z (P.pt ζ)) :
    ∃ N : ℂ → ℂ, DifferentiableOn ℂ N (Metric.ball 0 r) ∧
      (∀ ζ : ℂ, ‖ζ‖ < r → pcoef P ψ s ζ = N ζ * q ζ) ∧
      ∀ ζ : ℂ, ‖ζ‖ < r → ∀ n : ℕ,
        M.VanishTo s (P.pt ζ) (Z (P.pt ζ) + n) ↔ (n : ℕ∞) ≤ analyticOrderAt N ζ := by
  have hspec {ζ : ℂ} (hζ : ‖ζ‖ < r) := pcoef_spec P hV hψ hs (hζ.trans_le hr) (hrV ζ hζ)
  obtain ⟨N, hN, hNq⟩ := exists_quotient (f := pcoef P ψ s) (g := q) (U := Metric.ball 0 r)
    Metric.isOpen_ball
    (fun ζ hζ => (hspec (mem_ball_zero_iff.1 hζ)).1.differentiableAt.differentiableWithinAt)
    hq.differentiableOn
    (fun ζ hζ => by rw [hqo ζ (mem_ball_zero_iff.1 hζ)]; exact ENat.natCast_ne_top _)
    fun ζ hζ => by
      have hζ' := mem_ball_zero_iff.1 hζ
      rw [hqo ζ hζ']
      exact ((hspec hζ').2 _).1 (hsZ _)
  refine ⟨N, hN, fun ζ hζ => hNq ζ (mem_ball_zero_iff.2 hζ), fun ζ hζ n => ?_⟩
  have hnhds := Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hζ)
  have h1 : pcoef P ψ s =ᶠ[𝓝 ζ] N * q := by
    filter_upwards [hnhds] with w hw using hNq w hw
  rw [(hspec hζ).2, analyticOrderAt_congr h1, analyticOrderAt_mul (hN.analyticAt hnhds)
    (hq.analyticAt ζ), hqo ζ hζ, Nat.cast_add, add_comm (Z (P.pt ζ) : ℕ∞)]
  exact ENat.add_le_add_iff_right (ENat.natCast_ne_top _)

end quotient

/-! ### Sections that vanish on `Z` and do not vanish at a given point -/

section peak

/-- The constant of the physical frames. -/
def kap (A : ℝ) : ℝ := (exists_physFrame_sup A).choose

lemma one_le_kap (A : ℝ) : 1 ≤ kap A := (exists_physFrame_sup A).choose_spec.1

lemma exists_frames (A : ℝ) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) : ∃ L₀ δ₀ : ℝ, 1 ≤ L₀ ∧ 0 < δ₀ ∧
    ∀ (Rs : RefSurface) (M : MagLine Rs A), L₀ ≤ M.L → ∀ (E : HolLine Rs.X) (w : E.HermWeight),
      w.CurvIn (M.h.scale (M.L ^ 2) (pow_pos M.L_pos 2)) (1 - δ₀) (1 + δ₀) →
      ∀ o, ∃ P : HolLine.PhysFrame w M.h M.L 1 R δ o, ∀ R₁ : ℝ, 0 < R₁ → R₁ ≤ R →
        ∀ y, M.dist.r o y ≤ R₁ / kap A → ∃ ζ : ℂ, ‖ζ‖ < R₁ ∧ P.pt ζ = y := by
  obtain ⟨L₀, δ₀, h1, h2, H⟩ := (exists_physFrame_sup A).choose_spec.2 hR hδ
  exact ⟨L₀, δ₀, h1, h2, fun Rs M hL E w hw o =>
    H Rs.X M.h M.area M.isArea M.geom M.L (pow_pos M.L_pos 2) hL E w hw o⟩

/-- **Sections of the lowest level that vanish on `Z`**, at any flux, given by a peak section `t` of a
line without the zeros. -/
lemma exists_vanishing_peak (F2 : DbarL2Estimate) (A : ℝ) (k : ℕ) {R' ρ' : ℝ} (hR' : 0 < R')
    (hρ' : 0 < ρ') : ∃ L₀ c : ℝ, 1 ≤ L₀ ∧ 0 < c ∧ ∀ (Rs : RefSurface) (M : MagLine Rs A), L₀ ≤ M.L →
      ∀ (a : closedForms Rs.X) (Z : Rs.X →₀ ℕ), Z.degree = k → ∀ y₀ x : Rs.X,
        ∃ (E' : HolLine Rs.X) (w' : E'.HermWeight) (P' : HolLine.PhysFrame w' M.h M.L 1 R' (1 / 4) y₀)
          (t : HolLine.HolSpace E') (s : M.E.ι → Rs.X → ℂ),
          (∀ y, M.dist.r y₀ y ≤ R' / kap A → ∃ ζ : ℂ, ‖ζ‖ < R' ∧ P'.pt ζ = y) ∧
          M.IsTwisted a s ∧ (∀ p, ∀ n : ℕ, M.VanishTo s p (Z p + n) ↔ (n : ℕ∞) ≤ E'.ordAt t.val p) ∧
          (∀ y, M.w.nsq s y ≤ w'.nsq t.val y) ∧
          (∀ y, (∀ p ∈ Z.support, ρ' ≤ M.dist.r p y) → c * w'.nsq t.val y ≤ M.w.nsq s y) ∧
          0 < w'.nsq t.val x ∧ ∫ y, w'.nsq t.val y ∂M.ν ≤ 2 * w'.nsq t.val x := by
  obtain ⟨Lp, δp, hLp, hδp, Hp⟩ := SeparatedPins.exists_peak F2 A
  obtain ⟨Lf, δf, hLf, hδf, Hf⟩ := exists_frames A hR' (δ := 1 / 4) (by norm_num)
  obtain ⟨Cr, hCr, Hr⟩ := exists_reduced A k
  set δ' := min δp δf with hδ'
  have hδ'0 : 0 < δ' := lt_min hδp hδf
  set Rr := max 1 (Cr / δ') with hRr
  have hRr1 : 1 ≤ Rr := le_max_left _ _
  have hsmall : Cr / Rr ^ 2 ≤ δ' := by
    have h1 : Cr / δ' ≤ Rr := le_max_right _ _
    rw [div_le_iff₀ hδ'0] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨Lr, hLr, Hr⟩ := Hr Rr hRr1
  obtain ⟨c, hc, Hr⟩ := Hr ρ' hρ'
  refine ⟨max Lp (max Lf Lr), c, hLp.trans (le_max_left _ _), hc, ?_⟩
  intro Rs M hL a Z hZ y₀ x
  have hL2 : 0 < M.L ^ 2 := pow_pos M.L_pos 2
  obtain ⟨W⟩ := M.toLineData.exists_twist a
  obtain ⟨Q, hQ, -, hlow⟩ := Hr Rs.X M.h M.area M.isArea M.geom M.L hL2
    ((le_max_right _ _).trans ((le_max_right _ _).trans hL)) W.M'.E W.M'.w 1 1
    (W.curv _ 1 1 M.curv) Z hZ
  have hQp : Q.w'.CurvIn (M.h.scale (M.L ^ 2) hL2) (1 - δp) (1 + δp) :=
    Reduced.curvIn_wider (by linarith [min_le_left δp δf]) (by linarith [min_le_left δp δf]) hQ
  have hQf : Q.w'.CurvIn (M.h.scale (M.L ^ 2) hL2) (1 - δf) (1 + δf) :=
    Reduced.curvIn_wider (by linarith [min_le_right δp δf]) (by linarith [min_le_right δp δf]) hQ
  obtain ⟨P', hP'⟩ := Hf Rs M ((le_max_left _ _).trans ((le_max_right _ _).trans hL)) Q.E' Q.w' hQf y₀
  obtain ⟨t, ht, ht'⟩ := Hp Rs.X M.h M.area M.isArea M.geom M.L hL2 ((le_max_left _ _).trans hL)
    Q.E' Q.w' hQp x
  rw [← M.ν_eq] at ht'
  obtain ⟨s, hs, hTs⟩ := W.surj (Q.j t).val (Q.j t).hol.1
  have hnsq (y : Rs.X) : M.w.nsq s y = Q.wt y * Q.w'.nsq t.val y := by
    rw [← Q.j_nsq, nsq_flat M.toLineData hs, ← hTs, nsq_flat W.M' (W.sec s hs), W.flat_T s hs,
      norm_mul, W.φ_norm, one_mul]
  refine ⟨Q.E', Q.w', P', t, s, fun y hy => hP' R' hR' le_rfl y hy,
    (W.hol s hs).1 (by rw [hTs]; exact (Q.j t).hol), fun p n => ?_, fun y => ?_, fun y hy => ?_,
    ht, ht'⟩
  · rw [← W.van s hs, hTs]
    refine (vanish_hol_iff (Q.j t).hol p (Z p + n)).trans ?_
    rw [Q.j_ord, Nat.cast_add, add_comm (Z p : ℕ∞)]
    exact ENat.add_le_add_iff_right (ENat.natCast_ne_top _)
  · rw [hnsq]
    exact mul_le_of_le_one_left (Q.w'.nsq_nonneg _ _) (Q.wt_le_one y)
  · rw [hnsq]
    exact mul_le_mul_of_nonneg_right (hlow y hy) (Q.w'.nsq_nonneg _ _)

end peak

/-! ### Comparison in a frame -/

section compare

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X} {w : E.HermWeight}
  {h : SurfMetric X} {L R δ : ℝ} {o : X}

/-- The squared length and the coefficient of a section are comparable. -/
lemma nsq_coef (P : HolLine.PhysFrame w h L 1 R δ o) (hδ : δ ≤ 1 / 4) (s : E.ι → X → ℂ) {ζ : ℂ}
    (hζ : ‖ζ‖ < R) :
    w.nsq s (P.pt ζ) ≤ Real.exp 1 * ‖P.coef s ζ‖ ^ 2 ∧
      ‖P.coef s ζ‖ ^ 2 ≤ Real.exp (R ^ 2 + 1) * w.nsq s (P.pt ζ) := by
  have h1 := abs_le.1 (P.near ζ hζ)
  have h2 := pow_le_pow_left₀ (norm_nonneg ζ) hζ.le 2
  have h3 := P.nsq_eq' s hζ
  have h4 := sq_nonneg ‖P.coef s ζ‖
  have h5 := sq_nonneg ‖ζ‖
  constructor
  · rw [h3, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [h1.1])) h4
  · rw [h3]
    have h6 : 1 ≤ Real.exp (R ^ 2 + 1) * Real.exp (-P.φ (P.c o + ζ / P.lam)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith [h1.2])
    nlinarith

/-- The coefficient in the frame of another line, as a function of the coordinate of `P`. -/
lemma other_coef {E' : HolLine X} {w' : E'.HermWeight} {R' δ' : ℝ} {o' : X}
    (P : HolLine.PhysFrame w h L 1 R δ o) (P' : HolLine.PhysFrame w' h L 1 R' δ' o')
    {t : E'.ι → X → ℂ} (ht : E'.IsHol t) {ζ : ℂ} (hζ : ‖ζ‖ < R) (hx : P.pt ζ ∈ P'.disc) :
    AnalyticAt ℂ (fun ζ => P'.coef t (P'.phys (P.pt ζ))) ζ ∧
      analyticOrderAt (fun ζ => P'.coef t (P'.phys (P.pt ζ))) ζ = E'.ordAt t (P.pt ζ) := by
  have hi := E'.idx_mem (P.pt ζ)
  set i := E'.idx (P.pt ζ) with hidx
  obtain ⟨h1, h2⟩ := change_phys P hζ (E'.chart_hol i) hi (HolLine.Vanish.analyticAt_comp ht hi)
  have h3 := (change_phys P hζ (E'.chart_hol i) hi (P'.t_analyticAt hx hi)).1
  have h4 : P'.frame.t i (P.pt ζ) ≠ 0 := by
    have h5 := P'.t_ne (P'.norm_phys hx) (i := i) (by rw [P'.pt_phys hx]; exact hi)
    rwa [P'.pt_phys hx] at h5
  have h5 : AnalyticAt ℂ (fun ζ => (P'.frame.t i (P.pt ζ))⁻¹) ζ := h3.inv h4
  have h6 : (fun ζ => P'.coef t (P'.phys (P.pt ζ))) =ᶠ[𝓝 ζ]
      (fun ζ => t i (P.pt ζ)) * fun ζ => (P'.frame.t i (P.pt ζ))⁻¹ := by
    filter_upwards [(P.continuousAt_pt hζ).preimage_mem_nhds ((E'.chart i).open_source.mem_nhds hi),
      (P.continuousAt_pt hζ).preimage_mem_nhds (P'.isOpen_disc.mem_nhds hx)] with y h7 h8
    have h9 := P'.coef_eq ht.1 (P'.norm_phys h8) (i := i) (by rw [P'.pt_phys h8]; exact h7)
    rw [P'.pt_phys h8] at h9
    rw [h9, Pi.mul_apply, div_eq_mul_inv]
  have h7 : analyticOrderAt (fun ζ => (P'.frame.t i (P.pt ζ))⁻¹) ζ = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (inv_ne_zero h4))
  refine ⟨(h1.mul h5).congr h6.symm, ?_⟩
  rw [analyticOrderAt_congr h6, analyticOrderAt_mul h1 h5, h2, h7, add_zero]
  rfl

end compare

/-! ### One more pin -/

section assembly

variable {R : RefSurface} {A : ℝ} {M : MagLine R A} {R₀ δ : ℝ} {y₀ : R.X}

/-- In the disc a section is its coefficient times the frame. -/
lemma flat_eq (P : HolLine.PhysFrame M.w M.h M.L 1 R₀ δ y₀) {s : M.E.ι → R.X → ℂ}
    (hs : M.E.IsSection s) (ψ : R.X → ℝ) {x : R.X} (hx : x ∈ P.disc) :
    Twist.e (-ψ x) * M.flat s x = pcoef P ψ s (P.phys x) * unitFrame P x := by
  have h1 := P.norm_phys hx
  have h2 : P.pt (P.phys x) ∈ (M.E.chart (M.j x)).source := by rw [P.pt_phys hx]; exact M.j_mem x
  have h3 := P.t_ne h1 h2
  rw [pcoef, P.coef_eq hs h1 h2, unitFrame, indicator_of_mem hx, LineData.flat]
  rw [P.pt_phys hx] at h3 ⊢
  field_simp

/-- The pairing of a section that vanishes on `Z` with the kernel of the moving pin. -/
lemma pin_step (P : HolLine.PhysFrame M.w M.h M.L 1 R₀ δ y₀) (hδ : δ ≤ 1 / 4) {r₀ : ℝ}
    (hr₀ : 2 ≤ r₀) (hR₀ : r₀ + 1 / 2 ≤ R₀) {q : ℂ → ℂ} (hqd : Differentiable ℂ q)
    (hq : ∀ ζ : ℂ, |‖ζ‖ - r₀| < 1 / 4 → q ζ ≠ 0) {Z : R.X →₀ ℕ}
    (hqo : ∀ ζ : ℂ, ‖ζ‖ < r₀ + 1 / 2 → analyticOrderAt q ζ = Z (P.pt ζ)) {a : closedForms R.X}
    {V : Set R.X} (hV : IsOpen V) {ψ : R.X → ℝ} (hψ : Twist.IsPrim a V ψ)
    (hrV : ∀ ζ : ℂ, ‖ζ‖ < r₀ + 1 / 2 → P.pt ζ ∈ V) {ζ : ℂ} (hζ : ‖ζ‖ < 1) {l v : M.Space}
    (hl : l =ᵐ[M.ν] fun x => conj (ker P r₀ q x * (coord P x / (coord P x - ζ))))
    (hv : IsPhase ψ l v) {f : M.Space} {s : M.E.ι → R.X → ℂ} (hf : M.Rep a f s)
    (hsZ : ∀ p, M.VanishTo s p (Z p)) :
    ∃ N : ℂ → ℂ, DifferentiableOn ℂ N (Metric.ball 0 (r₀ + 1 / 2)) ∧
      (∀ ζ : ℂ, ‖ζ‖ < r₀ + 1 / 2 → pcoef P ψ s ζ = N ζ * q ζ) ∧
      (∀ ζ : ℂ, ‖ζ‖ < r₀ + 1 / 2 → ∀ n : ℕ,
        M.VanishTo s (P.pt ζ) (Z (P.pt ζ) + n) ↔ (n : ℕ∞) ≤ analyticOrderAt N ζ) ∧
      ⟪v, f⟫_ℂ = N ζ := by
  obtain ⟨N, hN, hNq, hNo⟩ := exists_quot P hV hψ hf.1 hsZ hR₀ hrV hqd hqo
  refine ⟨N, hN, hNq, hNo, pairing P hδ hr₀ hR₀ hq hζ hl hv hN ?_⟩
  filter_upwards [hf.2] with x hx hxD hxa
  rw [hx, flat_eq P hf.1.1 ψ hxD, hNq _ (by linarith [(abs_lt.1 hxa).2])]

/-- One more condition removes one line. -/
lemma proj_step {a : closedForms R.X} {Z : R.X →₀ ℕ} {x : R.X} {B B' : M.Space →L[ℂ] M.Space}
    {v : M.Space} (hB : M.IsProjVan a Z B) (hB' : M.IsProjVan a (Z + Finsupp.single x 1) B')
    (hval : ∀ f s, M.Rep a f s → (∀ p, M.VanishTo s p (Z p)) →
      (⟪v, f⟫_ℂ = 0 ↔ M.VanishTo s x (Z x + 1))) : B' = B - lineProj (B v) := by
  classical
  obtain ⟨h1, h2⟩ := sub_lineProj hB.1 (proj_proj hB.1 v)
  refine eq_of_fixed hB'.1 h1 fun f => ?_
  rw [h2, ← hB'.2, M.toLineData.mem_Uvan_iff]
  constructor
  · rintro ⟨s, hs, hsv⟩
    have h3 : ∀ p, M.VanishTo s p (Z p) := fun p => vanishTo_mono (d := Finsupp.single x 1 p) (hsv p)
    have h4 : B f = f := (hB.2 f).1 ((M.toLineData.mem_Uvan_iff a Z f).2 ⟨s, hs, h3⟩)
    refine ⟨h4, ?_⟩
    rw [proj_symm hB.1, h4, hval f s hs h3]
    have h5 := hsv x
    rwa [Finsupp.add_apply, Finsupp.single_eq_same] at h5
  · rintro ⟨h3, h4⟩
    obtain ⟨s, hs, hsv⟩ := (M.toLineData.mem_Uvan_iff a Z f).1 ((hB.2 f).2 h3)
    rw [proj_symm hB.1, h3, hval f s hs hsv] at h4
    refine ⟨s, hs, fun p => ?_⟩
    by_cases hp : p = x
    · subst hp
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
      exact h4
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hp, add_zero]
      exact hsv p

/-- The constant in the comparison of the quotient with a peak section. -/
def cmpConst (R' c₀ Bq : ℝ) : ℝ := √(Real.exp (R' ^ 2 + 1) * c₀⁻¹ * Real.exp 1) * Bq

/-- The quotient is bounded below by the peak section. -/
lemma quot_lower (P : HolLine.PhysFrame M.w M.h M.L 1 R₀ δ y₀) (hδ : δ ≤ 1 / 4) {r₀ : ℝ}
    (hr₀ : 2 ≤ r₀) (hR₀ : r₀ + 1 / 2 ≤ R₀) {q : ℂ → ℂ} {Bq : ℝ} (hBq : 0 ≤ Bq)
    (hq : ∀ ζ : ℂ, |‖ζ‖ - r₀| < 1 / 4 → ‖q ζ‖ ≤ Bq) {ψ : R.X → ℝ} {s : M.E.ι → R.X → ℂ}
    {Z : R.X →₀ ℕ} {N : ℂ → ℂ} (hN : DifferentiableOn ℂ N (Metric.ball 0 (r₀ + 1 / 2)))
    (hNq : ∀ ζ : ℂ, ‖ζ‖ < r₀ + 1 / 2 → pcoef P ψ s ζ = N ζ * q ζ)
    (hNo : ∀ ζ : ℂ, ‖ζ‖ < r₀ + 1 / 2 → ∀ n : ℕ,
      M.VanishTo s (P.pt ζ) (Z (P.pt ζ) + n) ↔ (n : ℕ∞) ≤ analyticOrderAt N ζ)
    {E' : HolLine R.X} {w' : E'.HermWeight} {R' : ℝ}
    (P' : HolLine.PhysFrame w' M.h M.L 1 R' (1 / 4) y₀) (t : HolLine.HolSpace E')
    (hdisc : ∀ ζ : ℂ, ‖ζ‖ < R₀ → P.pt ζ ∈ P'.disc)
    (hord : ∀ p, ∀ n : ℕ, M.VanishTo s p (Z p + n) ↔ (n : ℕ∞) ≤ E'.ordAt t.val p) {c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hlow : ∀ ζ : ℂ, |‖ζ‖ - r₀| < 1 / 4 → c₀ * w'.nsq t.val (P.pt ζ) ≤ M.w.nsq s (P.pt ζ)) {ζ : ℂ}
    (hζ : ‖ζ‖ < 1) :
    w'.nsq t.val (P.pt ζ) ≤ Real.exp 1 * (cmpConst R' c₀ Bq * ‖N ζ‖) ^ 2 := by
  set u : ℂ → ℂ := fun ζ => P'.coef t.val (P'.phys (P.pt ζ)) with hu
  have hK : 0 ≤ cmpConst R' c₀ Bq := by unfold cmpConst; positivity
  have hcoef {w : ℂ} (hw : ‖w‖ < R₀) := by
    have h1 := nsq_coef P' le_rfl t.val (P'.norm_phys (hdisc w hw))
    rw [P'.pt_phys (hdisc w hw)] at h1
    exact h1
  have hou {w : ℂ} (hw : ‖w‖ < R₀) := other_coef P P' t.hol hw (hdisc w hw)
  have hbound : ‖u ζ‖ ≤ cmpConst R' c₀ Bq * ‖N ζ‖ := by
    refine quotient_bound (r₁ := r₀ + 1 / 2) (r₀ := r₀) (η := 1 / 4) (by linarith) (by linarith) hK hN
      (fun w hw => (hou ((mem_ball_zero_iff.1 hw).trans_le hR₀)).1.differentiableAt.differentiableWithinAt)
      (fun w hw => ?_) (by norm_num) (fun w hw => ?_) (by linarith)
    · have hw' := mem_ball_zero_iff.1 hw
      rw [(hou (hw'.trans_le hR₀)).2, ← ENat.forall_natCast_le_iff_le]
      intro n hn
      exact (hord _ n).1 ((hNo w hw' n).2 hn)
    · have hw1 : ‖w‖ < r₀ + 1 / 2 := by linarith [(abs_lt.1 hw).2]
      have hw2 := hw1.trans_le hR₀
      refine le_of_sq_le_sq ?_ (by positivity)
      have h1 := (hcoef hw2).2
      have h2 := (nsq_coef P hδ s hw2).1
      have h3 := hlow w hw
      have h4 : w'.nsq t.val (P.pt w) ≤ c₀⁻¹ * M.w.nsq s (P.pt w) := by
        rw [inv_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
        exact h3
      have h5 : ‖P.coef s w‖ ^ 2 ≤ (‖N w‖ * Bq) ^ 2 := by
        rw [← norm_pcoef P ψ s w, hNq w hw1, norm_mul]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (hq w hw) (norm_nonneg _)) 2
      calc ‖u w‖ ^ 2 ≤ Real.exp (R' ^ 2 + 1) * w'.nsq t.val (P.pt w) := h1
        _ ≤ Real.exp (R' ^ 2 + 1) * (c₀⁻¹ * (Real.exp 1 * (‖N w‖ * Bq) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (h4.trans ?_) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left (h2.trans
              (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le)) (inv_pos.2 hc₀).le
        _ = (cmpConst R' c₀ Bq * ‖N w‖) ^ 2 := by
            have h6 : √(Real.exp (R' ^ 2 + 1) * c₀⁻¹ * Real.exp 1) ^ 2 =
                Real.exp (R' ^ 2 + 1) * c₀⁻¹ * Real.exp 1 := Real.sq_sqrt (by positivity)
            rw [cmpConst]
            linear_combination (-(Bq ^ 2 * ‖N w‖ ^ 2)) * h6
  have hζR : ‖ζ‖ < R₀ := by linarith
  exact (hcoef hζR).1.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hbound 2) (Real.exp_pos _).le)

/-- A chart in which the physical coordinate is `L (χ - χ o)`. -/
lemma exists_scaledChart {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}
    {w : E.HermWeight} {h : SurfMetric X} {L m r δ : ℝ} {o : X} (P : HolLine.PhysFrame w h L m r δ o)
    (hL : 0 < L) : ∃ χ : OpenPartialHomeomorph X ℂ, HolChart χ ∧ o ∈ χ.source ∧
      L ^ 2 = L ^ 2 * h.dens χ (χ o) / 2 ∧
      ∀ ζ : ℂ, ‖ζ‖ < r → χ o + ζ / L ∈ χ.target ∧ χ.symm (χ o + ζ / L) = P.pt ζ := by
  have hlam := P.lam_pos
  have hlc := P.lam_ne_zero
  have hLc : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL.ne'
  have hr : 0 < L / P.lam := div_pos hL hlam
  set χ := P.c.transHomeomorph (affineHomeo 0 (L / P.lam) hr) with hχ
  have hol : HolChart χ := by
    refine P.c_hol.transHomeomorph _ ?_ ?_
    · exact contDiff_const.mul (contDiff_id.sub contDiff_const)
    · exact (contDiff_const.mul contDiff_id).add contDiff_const
  have happ (x : X) : χ x = ((L / P.lam : ℝ) : ℂ)⁻¹ * (P.c x - 0) := rfl
  have hsymm (z : ℂ) : χ.symm z = P.c.symm (((L / P.lam : ℝ) : ℂ) * z + 0) := rfl
  have htar (z : ℂ) : z ∈ χ.target ↔ ((L / P.lam : ℝ) : ℂ) * z + 0 ∈ P.c.target := Iff.rfl
  have hpt (ζ : ℂ) : ((L / P.lam : ℝ) : ℂ) * (χ o + ζ / L) + 0 = P.c o + ζ / P.lam := by
    rw [happ]
    push_cast
    field_simp
    ring
  refine ⟨χ, hol, P.mem, ?_, fun ζ hζ => ⟨?_, ?_⟩⟩
  · have h1 := h.change P.c χ P.c_hol hol o ⟨P.mem, P.mem⟩
    have h2 : HasDerivAt (fun z => χ (P.c.symm z)) (((L / P.lam : ℝ) : ℂ)⁻¹) (P.c o) := by
      have h3 : HasDerivAt (fun z : ℂ => ((L / P.lam : ℝ) : ℂ)⁻¹ * (z - 0))
          (((L / P.lam : ℝ) : ℂ)⁻¹ * 1) (P.c o) := ((hasDerivAt_id _).sub_const 0).const_mul _
      rw [mul_one] at h3
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [P.c.open_target.mem_nhds (P.c.map_source P.mem)] with z hz
      rw [happ, P.c.right_inv hz]
    rw [h2.deriv, norm_inv, norm_real, Real.norm_of_nonneg hr.le] at h1
    have h3 := P.lam_sq
    rw [h1] at h3
    have h4 : P.lam ^ 2 = P.lam ^ 2 * (h.dens χ (χ o) / 2) := by
      calc P.lam ^ 2 = L ^ 2 * (h.dens χ (χ o) * (L / P.lam)⁻¹ ^ 2) / 2 := h3
        _ = P.lam ^ 2 * (h.dens χ (χ o) / 2) := by field_simp
    have h5 : h.dens χ (χ o) / 2 = 1 := by
      have h6 : P.lam ^ 2 ≠ 0 := by positivity
      exact mul_left_cancel₀ h6 (by rw [← h4, mul_one])
    rw [mul_div_assoc, h5, mul_one]
  · rw [htar, hpt]
    exact P.target_mem hζ
  · rw [hsymm, hpt]
    rfl

end assembly

end PinVec

/-- **One more pin**, with the scale of the coordinate: `ζ` is a physical coordinate around `y₀`, that is
`lam² |dχ|² = L² dens |dχ|² / 2` at `y₀`. This determines the size of the derivative of the pin in any
other chart. -/
theorem exists_movingPin_dens (F2 : DbarL2Estimate) (A : ℝ) (k : ℕ) : ∃ C c ρ L₀ : ℝ, 0 < C ∧ 0 < c ∧
    1 ≤ ρ ∧ 1 ≤ L₀ ∧ ∀ (R : RefSurface) (M : MagLine R A), L₀ ≤ M.L → ∀ (Z : R.X →₀ ℕ), Z.degree = k →
    ∀ y₀ : R.X, ∃ (χ : OpenPartialHomeomorph R.X ℂ) (lam : ℝ) (ℓ : ℂ → M.Space),
      HolChart χ ∧ y₀ ∈ χ.source ∧ 0 < lam ∧ lam ≤ C * M.L ∧
      lam ^ 2 = M.L ^ 2 * M.h.dens χ (χ y₀) / 2 ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) 1, χ y₀ + ζ / lam ∈ χ.target ∧
        M.dist.r y₀ (χ.symm (χ y₀ + ζ / lam)) ≤ C) ∧
      ContDiffOn ℝ ∞ ℓ (Metric.ball 0 1) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖ℓ ζ‖ ≤ C ∧ ‖fderiv ℝ ℓ ζ‖ ≤ C ∧
        ∀ᵐ x ∂M.ν, ρ < M.dist.r y₀ x → ℓ ζ x = 0) ∧
      ∀ (a : closedForms R.X) (ψ : R.X → ℝ) (v : ℂ → M.Space) (B B' : M.Space →L[ℂ] M.Space),
        M.PrimNear a y₀ ρ ψ → (∀ ζ, IsPhase ψ (ℓ ζ) (v ζ)) → M.IsProjVan a Z B →
        ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
          M.IsProjVan a (Z + Finsupp.single (χ.symm (χ y₀ + ζ / lam)) 1) B' →
          c ≤ ‖B (v ζ)‖ ∧ B' = B - lineProj (B (v ζ)) := by
  classical
  obtain ⟨C₁, hC₁, Hdist⟩ := dist_pt_le A
  obtain ⟨Cg, hCg, Hgrow⟩ := growth_geom A
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkap := PinVec.one_le_kap A
  have hkap0 : 0 < PinVec.kap A := by linarith
  set R₀ : ℝ := k + 4 with hR₀
  have hR₀0 : 0 < R₀ := by linarith
  set ρ : ℝ := max 1 (C₁ * R₀) with hρ
  have hρ1 : 1 ≤ ρ := le_max_left _ _
  set G : ℝ := Cg * (1 + ρ) ^ 2 with hG
  set b : ℝ := (1 / 4) ^ k with hb
  have hb0 : 0 < b := by positivity
  set Bq : ℝ := (2 * k + 6) ^ k with hBq
  have hBq0 : 0 < Bq := by positivity
  set Ck : ℝ := 28 * (PinVec.kerBound R₀ b * √G) with hCk
  set R' : ℝ := PinVec.kap A * (C₁ * R₀) with hR'
  have hR'0 : 0 < R' := by positivity
  set ρ' : ℝ := 1 / 16 / PinVec.kap A with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  obtain ⟨Lf, δf, hLf, hδf, Hf⟩ := PinVec.exists_frames A hR₀0 (δ := 1 / 4) (by norm_num)
  obtain ⟨Lp, c₀, hLp, hc₀, Hp⟩ := PinVec.exists_vanishing_peak F2 A k hR'0 hρ'0
  set K : ℝ := PinVec.cmpConst R' c₀ Bq with hK
  have hK0 : 0 < K := by
    rw [hK, PinVec.cmpConst]
    positivity
  set K' : ℝ := √(2 * Real.exp 1) * K with hK'
  have hK'0 : 0 < K' := by positivity
  set C : ℝ := max 1 (max ρ Ck) with hC
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCρ : ρ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCCk : Ck ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, K'⁻¹, ρ, max Lf Lp, by linarith, inv_pos.2 hK'0, hρ1, hLf.trans (le_max_left _ _), ?_⟩
  intro R M hML Z hZ y₀
  have hL0 := M.L_pos
  have hL1 : 1 ≤ M.L := hLf.trans ((le_max_left _ _).trans hML)
  have hcurv : M.w.CurvIn (M.h.scale (M.L ^ 2) (pow_pos M.L_pos 2)) (1 - δf) (1 + δf) :=
    Reduced.curvIn_wider (by linarith) (by linarith) M.curv
  have HF := Hf R M ((le_max_left _ _).trans hML) M.E M.w hcurv
  obtain ⟨P, -⟩ := HF y₀
  obtain ⟨r₀, q, hr₀, hr₀k, hqd, hqb, hqo, haway⟩ := PinVec.exists_pins P hR₀ hZ
  have hr₀R : r₀ + 1 / 2 ≤ R₀ := by linarith
  have hdist {ζ : ℂ} (hζ : ‖ζ‖ < R₀) : M.dist.r y₀ (P.pt ζ) ≤ C₁ * ‖ζ‖ := by
    have h1 := Hdist R.X M.h M.area M.geom M.L hL0 M.E M.w 1 R₀ (1 / 4) y₀ P (by norm_num) 0 ζ
      (by rw [norm_zero]; exact hR₀0) hζ
    rw [PinVec.pt_zero P, zero_sub, norm_neg] at h1
    exact h1
  have hdistR {ζ : ℂ} (hζ : ‖ζ‖ < R₀) : M.dist.r y₀ (P.pt ζ) ≤ C₁ * R₀ :=
    (hdist hζ).trans (mul_le_mul_of_nonneg_left hζ.le hC₁.le)
  have hdistρ {ζ : ℂ} (hζ : ‖ζ‖ < R₀) : M.dist.r y₀ (P.pt ζ) ≤ ρ :=
    (hdistR hζ).trans (le_max_right _ _)
  have hdiscρ : ∀ x ∈ P.disc, M.dist.r y₀ x ≤ ρ := fun x hx => by
    have h1 := hdistρ (P.norm_phys hx)
    rwa [P.pt_phys hx] at h1
  have hvol : M.ν.real {x | M.dist.r y₀ x ≤ ρ} ≤ G := by
    have h1 := Hgrow R.X M.h M.area M.isArea M.geom M.L hL1 y₀ ρ (by linarith)
    rw [← M.ν_eq] at h1
    exact h1
  obtain ⟨ℓ, hℓs, hℓ⟩ := PinVec.exists_kernel P le_rfl hr₀ hqd.continuous hb0
    (fun ζ hζ => (hqb ζ hζ).1) hdiscρ hvol
  obtain ⟨χ, hχ, hχy, hχd, hχpt⟩ := PinVec.exists_scaledChart P hL0
  have hunit {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) : ‖ζ‖ < R₀ := by
    have := mem_ball_zero_iff.1 hζ
    linarith
  refine ⟨χ, M.L, ℓ, hχ, hχy, hL0, le_mul_of_one_le_left hL0.le hC1, hχd, fun ζ hζ => ?_, hℓs,
    fun ζ hζ => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hχpt ζ (hunit hζ)
    refine ⟨h1, ?_⟩
    rw [h2]
    exact (hdistρ (hunit hζ)).trans hCρ
  · obtain ⟨h1, h2, h3⟩ := hℓ ζ hζ
    refine ⟨h1.trans hCCk, h2.trans hCCk, ?_⟩
    filter_upwards [h3] with x hx hxρ
    have h4 : PinVec.tent r₀ ‖PinVec.coord P x‖ = 0 := by
      by_contra h5
      exact absurd (hdiscρ x (PinVec.mem_of_tent hr₀ h5).1) (not_le.2 hxρ)
    rw [hx, PinVec.ker_zero h4, zero_mul, map_zero]
  · intro a ψ v B B' hψ hv hB ζ hζ hB'
    rw [(hχpt ζ (hunit hζ)).2] at hB'
    have hζ1 := mem_ball_zero_iff.1 hζ
    obtain ⟨-, V, hV, hVρ, hψV⟩ := PinVec.prim_of_primNear hψ
    have hrV (w : ℂ) (hw : ‖w‖ < r₀ + 1 / 2) : P.pt w ∈ V := hVρ _ (hdistρ (hw.trans_le hr₀R))
    have hq0 (w : ℂ) (hw : |‖w‖ - r₀| < 1 / 4) : q w ≠ 0 := by
      rw [← norm_pos_iff]
      exact hb0.trans_le (hqb w hw).1
    have hstep {f : M.Space} {s : M.E.ι → R.X → ℂ} (hf : M.Rep a f s)
        (hsZ : ∀ p, M.VanishTo s p (Z p)) :=
      PinVec.pin_step P le_rfl hr₀ hr₀R hqd hq0 hqo hV hψV hrV hζ1 (hℓ ζ hζ).2.2 (hv ζ) hf hsZ
    have hζr : ‖ζ‖ < r₀ + 1 / 2 := by linarith
    constructor
    · -- the lower bound
      obtain ⟨E', w', P', t, s, hP', hs, hord, hle, hlow, hpos, hint⟩ :=
        Hp R M ((le_max_right _ _).trans hML) a Z hZ y₀ (P.pt ζ)
      obtain ⟨f, hf, hfn⟩ := PinVec.exists_rep M.toLineData hs
      have hsZ (p : R.X) : M.VanishTo s p (Z p) := (hord p 0).2 (by simp)
      obtain ⟨N, hN, hNq, hNo, hNv⟩ := hstep hf hsZ
      have hdisc (w : ℂ) (hw : ‖w‖ < R₀) : P.pt w ∈ P'.disc := by
        have h1 : M.dist.r y₀ (P.pt w) ≤ R' / PinVec.kap A := by
          rw [hR', mul_div_cancel_left₀ _ hkap0.ne']
          exact hdistR hw
        obtain ⟨y, hy, hyw⟩ := hP' _ h1
        rw [← hyw]
        exact P'.pt_disc hy
      have hann (w : ℂ) (hw : |‖w‖ - r₀| < 1 / 4) :
          c₀ * w'.nsq t.val (P.pt w) ≤ M.w.nsq s (P.pt w) := by
        refine hlow _ fun p hp => ?_
        by_contra h1
        have hw2 := (abs_lt.1 hw).2
        obtain ⟨P'', hP''⟩ := HF (P.pt w)
        obtain ⟨y, hy, hyp⟩ := PinVec.near_of_dist M.geom (pow_pos hL0 2) P le_rfl
          (by linarith : ‖w‖ + 1 / 4 < R₀) P'' hP'' (p := p) (not_le.1 h1)
        have h2 := abs_norm_sub_norm_le y w
        have hyR : ‖y‖ < R₀ := by linarith [(abs_le.1 (h2.trans hy)).2]
        have h3 := haway y hyR (by rw [hyp]; exact hp)
        have h4 : |‖y‖ - r₀| ≤ |‖y‖ - ‖w‖| + |‖w‖ - r₀| := abs_sub_le _ _ _
        linarith
      have h1 := PinVec.quot_lower P le_rfl hr₀ hr₀R hBq0.le (fun w hw => (hqb w hw).2) hN hNq hNo P' t
        hdisc hord hc₀ hann hζ1
      have h2 : ‖f‖ ≤ K' * ‖N ζ‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        have h3 : ∫ x, M.w.nsq s x ∂M.ν ≤ ∫ x, w'.nsq t.val x ∂M.ν :=
          integral_mono (HolLine.integrable_nsq M.w M.ν hs.1) (HolLine.integrable_nsq w' M.ν t.hol.1) hle
        rw [hfn, hK', mul_assoc, mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      have hN0 : 0 < ‖N ζ‖ := by
        rw [norm_pos_iff]
        intro h0
        rw [h0, norm_zero, mul_zero] at h1
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h1
        linarith
      have hBf : B f = f := (hB.2 f).1 ((M.toLineData.mem_Uvan_iff a Z f).2 ⟨s, hf, hsZ⟩)
      have h3 : ‖N ζ‖ ≤ ‖B (v ζ)‖ * ‖f‖ := by
        rw [← hNv, ← hBf, ← PinVec.proj_symm hB.1, hBf]
        exact norm_inner_le_norm _ _
      have h4 : ‖N ζ‖ ≤ ‖B (v ζ)‖ * K' * ‖N ζ‖ := by
        rw [mul_assoc]
        exact h3.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      have h5 : 1 ≤ ‖B (v ζ)‖ * K' := by
        by_contra h6
        nlinarith [not_le.1 h6]
      rw [inv_le_iff_one_le_mul₀ hK'0]
      exact h5
    · -- the projection
      refine PinVec.proj_step hB hB' fun f s hf hsZ => ?_
      obtain ⟨N, hN, -, hNo, hNv⟩ := hstep hf hsZ
      rw [hNv, hNo ζ hζr 1, Nat.cast_one, Order.one_le_iff_ne_zero]
      exact (hN.analyticAt (Metric.isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 hζr))).analyticOrderAt_ne_zero.symm

/-- **One more pin.** The coordinate `ζ` of the moving pin is a physical coordinate around `y₀`. -/
theorem exists_movingPin (F2 : DbarL2Estimate) (A : ℝ) (k : ℕ) : ∃ C c ρ L₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ ρ ∧
    1 ≤ L₀ ∧ ∀ (R : RefSurface) (M : MagLine R A), L₀ ≤ M.L → ∀ (Z : R.X →₀ ℕ), Z.degree = k →
    ∀ y₀ : R.X, ∃ (χ : OpenPartialHomeomorph R.X ℂ) (lam : ℝ) (ℓ : ℂ → M.Space),
      HolChart χ ∧ y₀ ∈ χ.source ∧ 0 < lam ∧ lam ≤ C * M.L ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) 1, χ y₀ + ζ / lam ∈ χ.target ∧
        M.dist.r y₀ (χ.symm (χ y₀ + ζ / lam)) ≤ C) ∧
      ContDiffOn ℝ ∞ ℓ (Metric.ball 0 1) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖ℓ ζ‖ ≤ C ∧ ‖fderiv ℝ ℓ ζ‖ ≤ C ∧
        ∀ᵐ x ∂M.ν, ρ < M.dist.r y₀ x → ℓ ζ x = 0) ∧
      ∀ (a : closedForms R.X) (ψ : R.X → ℝ) (v : ℂ → M.Space) (B B' : M.Space →L[ℂ] M.Space),
        M.PrimNear a y₀ ρ ψ → (∀ ζ, IsPhase ψ (ℓ ζ) (v ζ)) → M.IsProjVan a Z B →
        ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
          M.IsProjVan a (Z + Finsupp.single (χ.symm (χ y₀ + ζ / lam)) 1) B' →
          c ≤ ‖B (v ζ)‖ ∧ B' = B - lineProj (B (v ζ)) := by
  obtain ⟨C, c, ρ, L₀, hC, hc, hρ, hL₀, H⟩ := exists_movingPin_dens F2 A k
  refine ⟨C, c, ρ, L₀, hC, hc, hρ, hL₀, fun R M hM Z hZ y₀ => ?_⟩
  obtain ⟨χ, lam, ℓ, h1, h2, h3, h4, -, h5⟩ := H R M hM Z hZ y₀
  exact ⟨χ, lam, ℓ, h1, h2, h3, h4, h5⟩

/-- The number of conditions of a divisor: at large `L` a divisor of degree `k` has an orthonormal system of
`k` vectors, one for each pin in any order; the `j`-th vector is the normalized vector of the `j`-th step. -/
theorem lineProj_step {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {k : ℕ} {B : ℕ → E →L[ℂ] E} {w : Fin k → E} (hB : ∀ j ≤ k, IsStarProjection (B j))
    (hw : ∀ j : Fin k, w j ≠ 0) (h : ∀ j : Fin k, B (j + 1) = B j - lineProj (w j)) :
    Orthonormal ℂ (fun j => ((‖w j‖⁻¹ : ℝ) : ℂ) • w j) ∧
      B 0 - B k = ∑ j, lineProj (w j) ∧
      ∀ f, B 0 f = f → (B k f = f ↔ ∀ j, ⟪((‖w j‖⁻¹ : ℝ) : ℂ) • w j, f⟫_ℂ = 0) := by
  have hmem (j : Fin k) := PinVec.mem_of_sub (hB j (by omega)) (hB (j + 1) (by omega)) (h j)
  have habs := PinVec.proj_absorb hB h
  have hne (j : Fin k) : ‖w j‖ ≠ 0 := norm_ne_zero_iff.2 (hw j)
  have horth (i j : Fin k) (hij : i < j) : ⟪w i, w j⟫_ℂ = 0 := by
    have hij' : (i : ℕ) < j := hij
    have h1 : B (i + 1) (w j) = w j := by
      have h2 := habs (i + 1) (j - (i + 1)) (by omega) (w j)
      rwa [show (i : ℕ) + 1 + (j - (i + 1)) = j by omega, (hmem j).1] at h2
    rw [← h1, ← PinVec.proj_symm (hB (i + 1) (by omega)), (hmem i).2, inner_zero_left]
  have hon : Orthonormal ℂ (fun j => ((‖w j‖⁻¹ : ℝ) : ℂ) • w j) := by
    refine ⟨fun j => ?_, fun i j hij => ?_⟩
    · rw [norm_smul, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (hne j)]
    · change ⟪((‖w i‖⁻¹ : ℝ) : ℂ) • w i, ((‖w j‖⁻¹ : ℝ) : ℂ) • w j⟫_ℂ = 0
      rw [inner_smul_left, inner_smul_right]
      rcases lt_or_gt_of_ne hij with h1 | h1
      · rw [horth i j h1, mul_zero, mul_zero]
      · rw [← inner_conj_symm, horth j i h1, map_zero, mul_zero, mul_zero]
  have hsum : B 0 - B k = ∑ j, lineProj (w j) := by
    have h1 : ∑ j : Fin k, lineProj (w j) = ∑ j : Fin k, (B j - B (j + 1)) :=
      Finset.sum_congr rfl fun j _ => by rw [h j, sub_sub_cancel]
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => B j - B (j + 1)) k, Finset.sum_range_sub']
  refine ⟨hon, hsum, fun f hf => ?_⟩
  have h1 : B 0 f - B k f = ∑ j, ⟪((‖w j‖⁻¹ : ℝ) : ℂ) • w j, f⟫_ℂ • ((‖w j‖⁻¹ : ℝ) : ℂ) • w j := by
    have h2 := congrArg (fun T : E →L[ℂ] E => T f) hsum
    simp only [sub_apply, sum_apply] at h2
    rw [h2]
    exact Finset.sum_congr rfl fun j _ => PinVec.lineProj_unit _ _
  rw [hf] at h1
  constructor
  · intro h2 j
    rw [h2, sub_self] at h1
    have h3 := hon.inner_right_fintype (fun j => ⟪((‖w j‖⁻¹ : ℝ) : ℂ) • w j, f⟫_ℂ) j
    rw [← h1, inner_zero_right] at h3
    exact h3.symm
  · intro h2
    rw [Finset.sum_eq_zero fun j _ => by rw [h2 j, zero_smul]] at h1
    exact (sub_eq_zero.1 h1).symm

end LaughlinBerry
