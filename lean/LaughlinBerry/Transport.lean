-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Geometry
public import LaughlinBerry.Fock
public import LaughlinDefs

@[expose] public section

/-!
# Parallel transport and its dependence on the path

* `exists_parallel`: parallel transport exists along paths with finitely many corners; it preserves the
  norm and is unique.
* `transport_square`: if the curvature over a square is a scalar up to an error `ε`, the transports along
  the two halves of the boundary differ by the exponential of the integral, up to `ε`.
* `parallel_deriv`: the derivative of a compression along a parallel curve.

The proof of `transport_square` extends the parallel curve on the bottom by parallel curves in the second
variable. The family is differentiable in the first variable (`Transport.hasDerivAt_param`), and its
covariant derivative at the top is minus the integral of the curvature (`Transport.covariant_bound`).
-/

open MeasureTheory Set Complex
open scoped InnerProductSpace

noncomputable section

namespace LaughlinBerry

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-! ### Auxiliary lemmas -/

namespace Transport

omit [CompleteSpace F] in
/-- The length of a curve grows at most at the rate `ρ` if the component of its velocity along the curve
is at most `ρ`, off a finite set. -/
theorem norm_growth {ζ : ℝ → F} (hc : ContinuousOn ζ (Icc 0 1)) (S : Finset ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ S → ∃ ζ', HasDerivAt ζ ζ' t ∧ |(⟪ζ t, ζ'⟫_ℂ).re| ≤ ρ * ‖ζ t‖) :
    ∀ t ∈ Icc (0 : ℝ) 1, |‖ζ t‖ - ‖ζ 0‖| ≤ ρ * t := by
  intro t ht
  have key : ∀ κ : ℝ, 0 < κ → |√(‖ζ t‖ ^ 2 + κ ^ 2) - √(‖ζ 0‖ ^ 2 + κ ^ 2)| ≤ ρ * t := by
    intro κ hκ
    set N : ℝ → ℝ := fun s => √(‖ζ s‖ ^ 2 + κ ^ 2) with hN
    have hder : ∀ s ∈ Ioo (0 : ℝ) 1, s ∉ S → ∃ N', HasDerivAt N N' s ∧ |N'| ≤ ρ := by
      intro s hs hsS
      obtain ⟨ζ', h1, h2⟩ := h s hs hsS
      have hpos : 0 < ‖ζ s‖ ^ 2 + κ ^ 2 := by positivity
      have h3 : HasDerivAt (fun s => ‖ζ s‖ ^ 2 + κ ^ 2) (2 * (⟪ζ s, ζ'⟫_ℂ).re) s := by
        have h4 := (Complex.reCLM.hasFDerivAt (x := ⟪ζ s, ζ s⟫_ℂ)).comp_hasDerivAt s (h1.inner ℂ h1)
        have h5 : HasDerivAt (fun s => ‖ζ s‖ ^ 2) (2 * (⟪ζ s, ζ'⟫_ℂ).re) s := by
          convert h4 using 1
          · funext r
            exact (inner_self_eq_norm_sq (𝕜 := ℂ) (ζ r)).symm
          · have h6 : (⟪ζ', ζ s⟫_ℂ).re = (⟪ζ s, ζ'⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) ζ' (ζ s)
            simp only [Complex.reCLM_apply, Complex.add_re, h6]
            ring
        exact h5.add_const _
      refine ⟨_, h3.sqrt hpos.ne', ?_⟩
      have hsq : 0 < √(‖ζ s‖ ^ 2 + κ ^ 2) := Real.sqrt_pos.2 hpos
      have hle : ‖ζ s‖ ≤ √(‖ζ s‖ ^ 2 + κ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
      rw [mul_div_mul_left _ _ (two_ne_zero), abs_div, abs_of_pos hsq, div_le_iff₀ hsq]
      exact h2.trans (mul_le_mul_of_nonneg_left hle hρ)
    have hNc : ContinuousOn N (Icc 0 1) := ((hc.norm.pow 2).add continuousOn_const).sqrt
    set f' : ℝ → ℝ := (Ioo (0 : ℝ) 1 \ S).indicator (deriv N) with hf'
    have hb : ∀ s, ‖f' s‖ ≤ ρ := by
      intro s
      by_cases hs : s ∈ Ioo (0 : ℝ) 1 \ S
      · obtain ⟨N', h1, h2⟩ := hder s hs.1 hs.2
        rw [hf', indicator_of_mem hs, h1.deriv]
        exact h2
      · rw [hf', indicator_of_notMem hs, norm_zero]
        exact hρ
    have hm : Measurable f' :=
      (measurable_deriv N).indicator (measurableSet_Ioo.diff S.finite_toSet.measurableSet)
    have hint := integral_eq_of_hasDerivAt_off_countable N f' (a := 0) (b := t)
      (s := (S : Set ℝ)) S.countable_toSet
      (hNc.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))
      (by
        intro s hs
        rw [min_eq_left ht.1, max_eq_right ht.1] at hs
        have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.1, hs.1.2.trans_le ht.2⟩
        obtain ⟨N', h1, -⟩ := hder s hs' hs.2
        rw [hf', indicator_of_mem (show s ∈ Ioo (0 : ℝ) 1 \ S from ⟨hs', hs.2⟩), h1.deriv]
        exact h1)
      ((intervalIntegrable_const (c := ρ)).mono_fun hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun s => (hb s).trans (le_abs_self _)))
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (f := f')
      (C := ρ) (fun s _ => hb s)
    rw [hint, sub_zero, abs_of_nonneg ht.1, Real.norm_eq_abs] at this
    exact this
  have hs1 : ∀ x : F, ∀ κ : ℝ, 0 < κ → ‖x‖ ≤ √(‖x‖ ^ 2 + κ ^ 2) := fun x κ hκ =>
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hs2 : ∀ x : F, ∀ κ : ℝ, 0 < κ → √(‖x‖ ^ 2 + κ ^ 2) ≤ ‖x‖ + κ := fun x κ hκ => by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [norm_nonneg x]
  rw [abs_le]
  constructor
  · rw [neg_le_iff_add_nonneg]
    refine le_of_forall_pos_le_add fun κ hκ => ?_
    have := (abs_le.1 (key κ hκ)).1
    linarith [hs1 (ζ 0) κ hκ, hs2 (ζ t) κ hκ]
  · refine le_of_forall_pos_le_add fun κ hκ => ?_
    have := (abs_le.1 (key κ hκ)).2
    linarith [hs1 (ζ t) κ hκ, hs2 (ζ 0) κ hκ]

theorem inner_proj {P : F →L[ℂ] F} (hP : IsStarProjection P) (x y : F) :
    ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := by
  have := hP.isSelfAdjoint.star_eq
  rw [ContinuousLinearMap.star_eq_adjoint] at this
  conv_lhs => rw [← this]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

theorem proj_proj {P : F →L[ℂ] F} (hP : IsStarProjection P) (x : F) : P (P x) = P x := by
  have := hP.isIdempotentElem.eq
  exact congrArg (fun T : F →L[ℂ] F => T x) this

omit [CompleteSpace F] in
/-- The product rule for an operator applied to a vector, both depending on a real parameter. -/
theorem hasDerivAt_apply {A : ℝ → F →L[ℂ] F} {A' : F →L[ℂ] F} {x : ℝ → F} {x' : F} {t : ℝ}
    (hA : HasDerivAt A A' t) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => A s (x s)) (A' (x t) + A t x') t :=
  ((ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hA).clm_apply hx

/-- The linear integral equation with a bounded measurable coefficient has a continuous solution. -/
theorem exists_volterra {A : ℝ → F →L[ℂ] F} (hA : AEStronglyMeasurable A volume) {M : ℝ}
    (hM : ∀ t, ‖A t‖ ≤ M) {g : ℝ → F} (hg : Continuous g) :
    ∃ ψ : ℝ → F, Continuous ψ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ψ t = g t + ∫ s in (0 : ℝ)..t, A s (ψ s) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hmeas : ∀ u : ℝ → F, Continuous u → AEStronglyMeasurable (fun s => A s (u s)) volume :=
    fun u hu => (ContinuousLinearMap.id ℂ (F →L[ℂ] F)).aestronglyMeasurable_comp₂ hA
      hu.aestronglyMeasurable
  have hint : ∀ u : ℝ → F, Continuous u → ∀ a b, IntervalIntegrable (fun s => A s (u s)) volume a b :=
    fun u hu a b => by
      have hb : Continuous fun s => M * ‖u s‖ := continuous_const.mul hu.norm
      refine (hb.intervalIntegrable (μ := volume) a b).mono_fun (hmeas u hu).restrict
        (Filter.Eventually.of_forall fun s => ?_)
      exact (((A s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM s) (norm_nonneg _))).trans
        (le_abs_self _)
  set u : ℕ → ℝ → F := fun n => Nat.rec g (fun _ v t => ∫ s in (0 : ℝ)..t, A s (v s)) n with hu
  have hu0 : u 0 = g := rfl
  have hus : ∀ n t, u (n + 1) t = ∫ s in (0 : ℝ)..t, A s (u n s) := fun n t => rfl
  have hcont : ∀ n, Continuous (u n) := by
    intro n
    induction n with
    | zero => exact hg
    | succ n ih => exact intervalIntegral.continuous_primitive (hint _ ih) 0
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hg.continuousOn
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 (by simp))
  have hbd : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖u n t‖ ≤ G * M ^ n / n.factorial * t ^ n := by
    intro n
    induction n with
    | zero => intro t ht; rw [hu0]; simpa using hG t ht
    | succ n ih =>
      intro t ht
      rw [hus]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := 0) (b := t)
        (f := fun s => A s (u n s)) (g := fun s => M * (G * M ^ n / n.factorial) * s ^ n) ht.1
        (Filter.Eventually.of_forall fun s hs => by
          have := ih s ⟨hs.1.le, hs.2.trans ht.2⟩
          calc ‖A s (u n s)‖ ≤ ‖A s‖ * ‖u n s‖ := (A s).le_opNorm _
            _ ≤ M * (G * M ^ n / n.factorial * s ^ n) :=
              mul_le_mul (hM s) this (norm_nonneg _) hM0
            _ = _ := by ring)
        ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _)
      refine h1.trans (le_of_eq ?_)
      rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
      push_cast
      have : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
  have hbd' : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖u n t‖ ≤ G * (M ^ n / n.factorial) := by
    intro n t ht
    refine (hbd n t ht).trans ?_
    rw [← mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.1 ht.2)
  have hsum : Summable fun n : ℕ => G * (M ^ n / n.factorial) :=
    (Real.summable_pow_div_factorial M).mul_left G
  have hψc : ContinuousOn (fun t => ∑' n, u n t) (Icc 0 1) :=
    continuousOn_tsum (fun n => (hcont n).continuousOn) hsum hbd'
  have hψ : ∀ t ∈ Icc (0 : ℝ) 1,
      (∑' n, u n t) = g t + ∫ s in (0 : ℝ)..t, A s (∑' n, u n s) := by
    intro t ht
    have hs1 : Summable fun n => u n t := Summable.of_norm_bounded hsum fun n => hbd' n t ht
    rw [hs1.tsum_eq_zero_add]
    congr 1
    refine (intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun n s => A s (u n s)) (fun n _ => M * (G * (M ^ n / n.factorial)))
      (fun n => (hmeas _ (hcont n)).restrict) (fun n => Filter.Eventually.of_forall fun s hs => ?_)
      (Filter.Eventually.of_forall fun s _ => hsum.mul_left M) intervalIntegrable_const
      (Filter.Eventually.of_forall fun s hs => ?_)).tsum_eq
    · rw [uIoc_of_le ht.1] at hs
      exact ((A s).le_opNorm _).trans (mul_le_mul (hM s)
        (hbd' n s ⟨hs.1.le, hs.2.trans ht.2⟩) (norm_nonneg _) hM0)
    · rw [uIoc_of_le ht.1] at hs
      exact (A s).hasSum (Summable.of_norm_bounded hsum fun n =>
        hbd' n s ⟨hs.1.le, hs.2.trans ht.2⟩).hasSum
  refine ⟨IccExtend zero_le_one ((Icc (0 : ℝ) 1).domRestrict fun t => ∑' n, u n t),
    hψc.domRestrict.Icc_extend', fun t ht => ?_⟩
  rw [IccExtend_of_mem _ _ ht, domRestrict_apply, hψ t ht]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
  simp only [IccExtend_of_mem zero_le_one _ hs', domRestrict_apply]

/-- The linear differential equation `ψ' = g' + A ψ` over `[0, 1]`, for a bounded coefficient that is
continuous off a finite set. -/
theorem exists_ode {A : ℝ → F →L[ℂ] F} (Z : Finset ℝ) (hA : ContinuousOn A (Icc 0 1 \ Z)) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Z → ‖A t‖ ≤ M) {g : ℝ → F} (hg : Continuous g) :
    ∃ ψ : ℝ → F, Continuous ψ ∧ ψ 0 = g 0 ∧ ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ Z → ∀ g', HasDerivAt g g' t →
      HasDerivAt ψ (g' + A t (ψ t)) t := by
  have hms : MeasurableSet (Icc (0 : ℝ) 1 \ Z) :=
    measurableSet_Icc.diff Z.finite_toSet.measurableSet
  have hmA : AEStronglyMeasurable ((Icc (0 : ℝ) 1 \ Z).indicator A) volume :=
    (aestronglyMeasurable_indicator_iff hms).2 (hA.aestronglyMeasurable hms)
  have hbA : ∀ t, ‖(Icc (0 : ℝ) 1 \ Z).indicator A t‖ ≤ |M| := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1 \ Z
    · rw [indicator_of_mem ht]
      exact (hM t ht.1 ht.2).trans (le_abs_self _)
    · rw [indicator_of_notMem ht, norm_zero]
      exact abs_nonneg _
  obtain ⟨ψ, hψc, hψ⟩ := exists_volterra hmA hbA hg
  refine ⟨ψ, hψc, ?_, fun t ht htZ g' hg' => ?_⟩
  · simpa using hψ 0 (by simp)
  · have hnhds : Ioo (0 : ℝ) 1 \ Z ∈ nhds t :=
      (isOpen_Ioo.sdiff Z.finite_toSet.isClosed).mem_nhds ⟨ht, htZ⟩
    have hsub : Ioo (0 : ℝ) 1 \ Z ⊆ Icc (0 : ℝ) 1 \ Z := sdiff_subset_sdiff_left Ioo_subset_Icc_self
    have hAt : ContinuousAt ((Icc (0 : ℝ) 1 \ Z).indicator A) t :=
      (hA.continuousAt (Filter.mem_of_superset hnhds hsub)).congr
        (Filter.eventually_of_mem hnhds fun s hs => (indicator_of_mem (hsub hs) A).symm)
    have hm : AEStronglyMeasurable (fun s => (Icc (0 : ℝ) 1 \ Z).indicator A s (ψ s)) volume :=
      (ContinuousLinearMap.id ℂ (F →L[ℂ] F)).aestronglyMeasurable_comp₂ hmA hψc.aestronglyMeasurable
    have hint : IntervalIntegrable (fun s => (Icc (0 : ℝ) 1 \ Z).indicator A s (ψ s)) volume 0 t := by
      have hb : Continuous fun s => |M| * ‖ψ s‖ := continuous_const.mul hψc.norm
      refine (hb.intervalIntegrable (μ := volume) 0 t).mono_fun hm.restrict
        (Filter.Eventually.of_forall fun s => ?_)
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hbA s) (norm_nonneg _))).trans (le_abs_self _)
    have h1 := intervalIntegral.integral_hasDerivAt_right hint
      (hm.stronglyMeasurableAtFilter) (hAt.clm_apply hψc.continuousAt)
    rw [indicator_of_mem (hsub ⟨ht, htZ⟩)] at h1
    exact (hg'.add h1).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun s hs => hψ s (hsub hs).1)

/-- The derivative of a family of idempotents. -/
theorem deriv_idem {p : ℝ → F →L[ℂ] F} {p' : F →L[ℂ] F} {t : ℝ}
    (hp : ∀ᶠ s in nhds t, IsStarProjection (p s)) (h : HasDerivAt p p' t) :
    p' * p t + p t * p' = p' := by
  have h1 : HasDerivAt (fun s => p s * p s) (p' * p t + p t * p') t := h.mul h
  exact h1.unique (h.congr_of_eventuallyEq (hp.mono fun s hs => hs.isIdempotentElem.eq))

/-- Solutions of `ψ' = [p', p] ψ` that start in the range of the projection are parallel. -/
theorem isParallel_of_ode {p p' : ℝ → F →L[ℂ] F} {ψ : ℝ → F}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, IsStarProjection (p t)) (hc : ContinuousOn p (Icc 0 1)) (Z : Finset ℝ)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ Z → HasDerivAt p (p' t) t) (hψ : ContinuousOn ψ (Icc 0 1))
    (h0 : p 0 (ψ 0) = ψ 0)
    (ho : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ Z → HasDerivAt ψ ((p' t * p t - p t * p' t) (ψ t)) t) :
    IsParallel p ψ := by
  have halg : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ Z → ∀ x : F, p' t (p t x) + p t (p' t x) = p' t x := by
    intro t ht htZ x
    exact congrArg (fun T : F →L[ℂ] F => T x) (deriv_idem (Filter.eventually_of_mem
      (isOpen_Ioo.mem_nhds ht) fun s hs => hp s (Ioo_subset_Icc_self hs)) (hd t ht htZ))
  have hzero : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ Z → ∀ x : F, p t (p' t (p t x)) = 0 := by
    intro t ht htZ x
    have h1 := halg t ht htZ (p t x)
    rw [proj_proj (hp t (Ioo_subset_Icc_self ht))] at h1
    exact add_eq_left.1 h1
  have hran : ∀ t ∈ Icc (0 : ℝ) 1, p t (ψ t) = ψ t := by
    intro t ht
    have h1 := norm_growth (ζ := fun s => p s (ψ s) - ψ s) ((hc.clm_apply hψ).sub hψ) Z (ρ := 0)
      le_rfl (fun s hs hsZ => by
        refine ⟨_, (hasDerivAt_apply (hd s hs hsZ) (ho s hs hsZ)).sub (ho s hs hsZ), ?_⟩
        have hs' := Ioo_subset_Icc_self hs
        have hv : p' s (ψ s) + p s ((p' s * p s - p s * p' s) (ψ s)) - (p' s * p s - p s * p' s) (ψ s)
            = p s (p' s (ψ s)) := by
          have h2 := halg s hs hsZ (ψ s)
          simp only [sub_apply, mul_apply_eq_comp, map_sub,
            hzero s hs hsZ, proj_proj (hp s hs')]
          rw [← h2]
          simp only [map_add, hzero s hs hsZ, proj_proj (hp s hs')]
          abel
        rw [hv, ← inner_proj (hp s hs'), map_sub, proj_proj (hp s hs')]
        simp) t ht
    simp only [h0, sub_self, norm_zero, sub_zero, zero_mul] at h1
    simpa [sub_eq_zero] using h1
  refine ⟨hψ, hran, Z, fun t ht htZ => ⟨_, ho t ht htZ, ?_⟩⟩
  have hs' := Ioo_subset_Icc_self ht
  have h2 := hzero t ht htZ (ψ t)
  rw [hran t hs'] at h2
  simp only [sub_apply, mul_apply_eq_comp, map_sub,
    hzero t ht htZ, h2, map_zero, sub_self]

/-! ### Dependence on a parameter -/

/-- The derivative of a family of self-adjoint operators is self-adjoint. -/
theorem deriv_symm {p : ℝ → F →L[ℂ] F} {p' : F →L[ℂ] F} {t : ℝ} (hp : ∀ s, IsStarProjection (p s))
    (h : HasDerivAt p p' t) (x y : F) : ⟪p' x, y⟫_ℂ = ⟪x, p' y⟫_ℂ := by
  have h1 := (hasDerivAt_apply h (hasDerivAt_const t x)).inner ℂ (hasDerivAt_const t y)
  have h2 := (hasDerivAt_const t x).inner ℂ (hasDerivAt_apply h (hasDerivAt_const t y))
  have h3 := h1.unique (h2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => inner_proj (hp s) x y))
  simpa using h3

omit [CompleteSpace F] in
/-- The linear equation `R' = A R + r` with a skew coefficient: the length grows at most by the size
of the inhomogeneity. -/
theorem skew_growth {A : ℝ → F →L[ℂ] F} (hA : ∀ t x, (⟪x, A t x⟫_ℂ).re = 0) {R r : ℝ → F}
    (hR : ContinuousOn R (Icc 0 1)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ∀ t ∈ Ioo (0 : ℝ) 1, ‖r t‖ ≤ ρ)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt R (A t (R t) + r t) t) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖R t‖ ≤ ‖R 0‖ + ρ := by
  intro t ht
  have h1 := norm_growth hR ∅ hρ (fun s hs _ => by
    refine ⟨_, h s hs, ?_⟩
    rw [inner_add_right, Complex.add_re, hA, zero_add]
    calc |(⟪R s, r s⟫_ℂ).re| ≤ ‖⟪R s, r s⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖R s‖ * ‖r s‖ := norm_inner_le_norm _ _
      _ ≤ ρ * ‖R s‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hr s hs) (norm_nonneg _)) t ht
  have h2 : ρ * t ≤ ρ := mul_le_of_le_one_right hρ ht.2
  linarith [(abs_le.1 h1).2]

section plane

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem hasDerivAt_fst {f : ℝ × ℝ → G} (hf : Differentiable ℝ f) (s t : ℝ) :
    HasDerivAt (fun σ => f (σ, t)) (fderiv ℝ f (s, t) (1, 0)) s :=
  HasFDerivAt.comp_hasDerivAt (f := fun σ : ℝ => (σ, t)) s (hf (s, t)).hasFDerivAt
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))

theorem hasDerivAt_snd {f : ℝ × ℝ → G} (hf : Differentiable ℝ f) (s t : ℝ) :
    HasDerivAt (fun τ => f (s, τ)) (fderiv ℝ f (s, t) (0, 1)) t :=
  HasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ => (s, τ)) t (hf (s, t)).hasFDerivAt
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))

theorem continuous_partial {f : ℝ × ℝ → G} (hf : ContDiff ℝ 1 f) (v : ℝ × ℝ) :
    Continuous fun q => fderiv ℝ f q v :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The first order expansion in the first variable is uniform in the second one. -/
theorem uniform_deriv {f : ℝ × ℝ → G} (hf : ContDiff ℝ 1 f) (s₀ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, ∀ s, |s - s₀| < δ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖f (s, t) - f (s₀, t) - (s - s₀) • fderiv ℝ f (s₀, t) (1, 0)‖ ≤ κ * |s - s₀| := by
  have hu := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (s₀ - 1) (s₀ + 1) ×ˢ
    Icc (0 : ℝ) 1)).uniformContinuousOn_of_continuous (continuous_partial hf (1, 0)).continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.1 hu κ hκ
  refine ⟨min δ 1, lt_min hδ one_pos, fun s hs t ht => ?_⟩
  have hball : ∀ σ ∈ Metric.ball s₀ (min δ 1), σ ∈ Icc (s₀ - 1) (s₀ + 1) ∧ dist σ s₀ ≤ δ := by
    intro σ hσ
    have h1 := lt_min_iff.1 (Metric.mem_ball.1 hσ)
    have h2 := abs_lt.1 (Real.dist_eq σ s₀ ▸ h1.2)
    exact ⟨⟨by linarith, by linarith⟩, h1.1.le⟩
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun σ => f (σ, t) - (σ - s₀) • fderiv ℝ f (s₀, t) (1, 0))
    (f' := fun σ => fderiv ℝ f (σ, t) (1, 0) - (1 : ℝ) • fderiv ℝ f (s₀, t) (1, 0))
    (C := κ) (s := Metric.ball s₀ (min δ 1)) (x := s₀) (y := s)
    (fun σ _ => ((hasDerivAt_fst (hf.differentiable one_ne_zero) σ t).sub
      (((hasDerivAt_id σ).sub_const s₀).smul_const _)).hasDerivWithinAt)
    (fun σ hσ => by
      obtain ⟨h2, h3⟩ := hball σ hσ
      have := h (σ, t) ⟨h2, ht⟩ (s₀, t) ⟨⟨by simp, by simp⟩, ht⟩ (by
        rw [Prod.dist_eq, dist_self]
        exact max_le h3 hδ.le)
      rwa [dist_eq_norm, ← one_smul ℝ (fderiv ℝ f (s₀, t) (1, 0))] at this)
    (convex_ball _ _) (Metric.mem_ball_self (lt_min hδ one_pos))
    (by rw [Metric.mem_ball, Real.dist_eq]; exact hs)
  rw [Real.norm_eq_abs] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1
  simp only [sub_self, zero_smul, sub_zero]
  abel

end plane

section param

variable {a : ℝ × ℝ → F →L[ℂ] F} {Y : ℝ → ℝ → F}

omit [CompleteSpace F] in
/-- Solutions of a linear equation with a skew coefficient depend on the parameter continuously. -/
theorem param_bound (ha : ContDiff ℝ 1 a) (hs : ∀ q x, (⟪x, a q x⟫_ℂ).re = 0)
    (hYc : ∀ s, Continuous (Y s))
    (hY : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (Y s) (a (s, t) (Y s t)) t) (s₀ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∃ δ > 0, ∀ s, |s - s₀| < δ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖a (s, t) - a (s₀, t)‖ ≤ C * |s - s₀| ∧
      ‖Y s t - Y s₀ t‖ ≤ ‖Y s 0 - Y s₀ 0‖ + C * |s - s₀| := by
  obtain ⟨δ, hδ, h⟩ := uniform_deriv ha s₀ one_pos
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (f := fun t => fderiv ℝ a (s₀, t) (1, 0))
    ((continuous_partial ha (1, 0)).comp (Continuous.prodMk_right s₀)).continuousOn
  obtain ⟨m, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (hYc s₀).continuousOn
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (by simp))
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 (by simp))
  have hA : ∀ s, |s - s₀| < δ → ∀ t ∈ Icc (0 : ℝ) 1, ‖a (s, t) - a (s₀, t)‖ ≤ (L + 1) * |s - s₀| := by
    intro s hs' t ht
    calc ‖a (s, t) - a (s₀, t)‖ = ‖(a (s, t) - a (s₀, t) - (s - s₀) • fderiv ℝ a (s₀, t) (1, 0))
          + (s - s₀) • fderiv ℝ a (s₀, t) (1, 0)‖ := by rw [sub_add_cancel]
      _ ≤ 1 * |s - s₀| + |s - s₀| * L := by
          refine (norm_add_le _ _).trans (add_le_add (h s hs' t ht) ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hL t ht) (abs_nonneg _)
      _ = _ := by ring
  refine ⟨(L + 1) * (m + 1), by positivity, δ, hδ, fun s hs' t ht => ⟨?_, ?_⟩⟩
  · refine (hA s hs' t ht).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  · have h1 := skew_growth (A := fun t => a (s, t)) (fun t x => hs (s, t) x)
      (R := fun t => Y s t - Y s₀ t) (r := fun t => (a (s, t) - a (s₀, t)) (Y s₀ t))
      ((hYc s).sub (hYc s₀)).continuousOn (ρ := (L + 1) * |s - s₀| * m) (by positivity)
      (fun τ hτ => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        (hA s hs' τ (Ioo_subset_Icc_self hτ)) (hm τ (Ioo_subset_Icc_self hτ)) (norm_nonneg _)
        (by positivity)))
      (fun τ hτ => by
        convert (hY s τ hτ).sub (hY s₀ τ hτ) using 1
        simp only [map_sub, sub_apply]
        abel) t ht
    refine h1.trans (add_le_add le_rfl ?_)
    nlinarith [mul_nonneg (by positivity : 0 ≤ L + 1) (abs_nonneg (s - s₀))]

/-- **Differentiable dependence on the parameter** for a linear equation with a skew coefficient. -/
theorem hasDerivAt_param (ha : ContDiff ℝ 1 a) (hs : ∀ q x, (⟪x, a q x⟫_ℂ).re = 0)
    (hYc : ∀ s, Continuous (Y s))
    (hY : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (Y s) (a (s, t) (Y s t)) t) {s₀ : ℝ} {v : F}
    (hv : HasDerivAt (fun s => Y s 0) v s₀) :
    ∃ z : ℝ → F, Continuous z ∧ z 0 = v ∧ (∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt z (fderiv ℝ a (s₀, t) (1, 0) (Y s₀ t) + a (s₀, t) (z t)) t) ∧
      HasDerivAt (fun s => Y s 1) (z 1) s₀ := by
  have hac : Continuous fun t => a (s₀, t) := ha.continuous.comp (Continuous.prodMk_right s₀)
  have hbc : Continuous fun t => fderiv ℝ a (s₀, t) (1, 0) :=
    (continuous_partial ha (1, 0)).comp (Continuous.prodMk_right s₀)
  have hbY : Continuous fun t => fderiv ℝ a (s₀, t) (1, 0) (Y s₀ t) := hbc.clm_apply (hYc s₀)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hac.continuousOn
  have hg : ∀ t, HasDerivAt (fun t => v + ∫ τ in (0 : ℝ)..t, fderiv ℝ a (s₀, τ) (1, 0) (Y s₀ τ))
      (fderiv ℝ a (s₀, t) (1, 0) (Y s₀ t)) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hbY.intervalIntegrable _ _)
      (hbY.stronglyMeasurableAtFilter _ _) hbY.continuousAt).const_add v
  obtain ⟨z, hzc, hz0, hz⟩ := exists_ode (A := fun t => a (s₀, t)) ∅ hac.continuousOn
    (fun t ht _ => hM t ht) (continuous_iff_continuousAt.2 fun t => (hg t).continuousAt)
  have hz' : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt z (fderiv ℝ a (s₀, t) (1, 0) (Y s₀ t) + a (s₀, t) (z t)) t :=
    fun t ht => hz t ht (by simp) _ (hg t)
  have hzv : z 0 = v := by simpa using hz0
  refine ⟨z, hzc, hzv, hz', ?_⟩
  obtain ⟨C, hC, δ, hδ, hbd⟩ := param_bound ha hs hYc hY s₀
  obtain ⟨m, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (hYc s₀).continuousOn
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 (by simp))
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hv ⊢
  intro c hc
  set κ : ℝ := min 1 (c / (2 * (1 + m))) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκ2 : κ * (1 + m) ≤ c / 2 := by
    calc κ * (1 + m) ≤ c / (2 * (1 + m)) * (1 + m) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = c / 2 := by field_simp
  set D : ℝ := ‖v‖ + 1 + C with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨δ', hδ', hu⟩ := uniform_deriv ha s₀ hκ0
  have hball : ∀ r : ℝ, 0 < r → ∀ᶠ s in nhds s₀, |s - s₀| < r := fun r hr => by
    filter_upwards [Metric.ball_mem_nhds s₀ hr] with s hs'
    rwa [Metric.mem_ball, Real.dist_eq] at hs'
  filter_upwards [hv hκ0, hball δ hδ, hball δ' hδ', hball (c / (2 * (C * D + 1))) (by positivity)]
    with s h1 h2 h3 h4
  rw [Real.norm_eq_abs] at h1 ⊢
  set h : ℝ := |s - s₀| with hh
  have hh0 : 0 ≤ h := abs_nonneg _
  have h5 : ‖Y s 0 - Y s₀ 0‖ ≤ (‖v‖ + 1) * h := by
    calc ‖Y s 0 - Y s₀ 0‖ = ‖(Y s 0 - Y s₀ 0 - (s - s₀) • v) + (s - s₀) • v‖ := by
          rw [sub_add_cancel]
      _ ≤ κ * h + h * ‖v‖ := by
          refine (norm_add_le _ _).trans (add_le_add h1 ?_)
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (‖v‖ + 1) * h := by nlinarith
  have h6 : ∀ t ∈ Icc (0 : ℝ) 1, ‖Y s t - Y s₀ t‖ ≤ D * h := fun t ht => by
    have := (hbd s h2 t ht).2
    rw [hD]
    linarith
  have h7 := skew_growth (A := fun t => a (s₀, t)) (fun t x => hs (s₀, t) x)
    (R := fun t => Y s t - Y s₀ t - (s - s₀) • z t)
    (r := fun t => (a (s, t) - a (s₀, t)) (Y s t - Y s₀ t) +
      (a (s, t) - a (s₀, t) - (s - s₀) • fderiv ℝ a (s₀, t) (1, 0)) (Y s₀ t))
    (((hYc s).sub (hYc s₀)).sub (hzc.const_smul _)).continuousOn
    (ρ := C * h * (D * h) + κ * h * m) (by positivity)
    (fun τ hτ => by
      have hτ' := Ioo_subset_Icc_self hτ
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hbd s h2 τ hτ').1 (h6 τ hτ')
          (norm_nonneg _) (by positivity))
      · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hu s h3 τ hτ') (hm τ hτ')
          (norm_nonneg _) (by positivity)))
    (fun τ hτ => by
      convert ((hY s τ hτ).sub (hY s₀ τ hτ)).sub ((hz' τ hτ).const_smul (s - s₀)) using 1
      have hreal : ∀ (r : ℝ) (T : F →L[ℂ] F) (x : F), T (r • x) = r • T x := fun r T x =>
        T.map_smul_of_tower r x
      simp only [map_sub, sub_apply, smul_apply, smul_add, hreal]
      abel) 1 (by simp)
  simp only [hzv] at h7
  have h8 : h * (C * D + 1) ≤ c / 2 := by
    have := h4.le
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine h7.trans ((add_le_add h1 le_rfl).trans ?_)
  have h9 : h * (h * (C * D + 1)) ≤ h * (c / 2) := mul_le_mul_of_nonneg_left h8 hh0
  have h10 : h * (κ * (1 + m)) ≤ h * (c / 2) := mul_le_mul_of_nonneg_left hκ2 hh0
  nlinarith [mul_nonneg hh0 hh0]

end param

section square

variable {Φ : ℝ × ℝ → F →L[ℂ] F}

/-- The coefficient `[∂ₜΦ, Φ]` of the parallel transport in the second variable. -/
def coef (Φ : ℝ × ℝ → F →L[ℂ] F) (q : ℝ × ℝ) : F →L[ℂ] F :=
  fderiv ℝ Φ q (0, 1) * Φ q - Φ q * fderiv ℝ Φ q (0, 1)

omit [CompleteSpace F] in
theorem contDiff_partial (hΦ : ContDiff ℝ 2 Φ) (v : ℝ × ℝ) : ContDiff ℝ 1 fun q => fderiv ℝ Φ q v :=
  (hΦ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

omit [CompleteSpace F] in
theorem coef_contDiff (hΦ : ContDiff ℝ 2 Φ) : ContDiff ℝ 1 (coef Φ) :=
  ((contDiff_partial hΦ (0, 1)).mul (hΦ.of_le (by norm_num))).sub
    ((hΦ.of_le (by norm_num)).mul (contDiff_partial hΦ (0, 1)))

theorem coef_skew (hΦ : Differentiable ℝ Φ) (hP : ∀ p, IsStarProjection (Φ p)) (q : ℝ × ℝ) (x : F) :
    (⟪x, coef Φ q x⟫_ℂ).re = 0 := by
  obtain ⟨s, t⟩ := q
  have h1 := deriv_symm (fun τ => hP (s, τ)) (hasDerivAt_snd hΦ s t)
  have h2 : (⟪Φ (s, t) x, fderiv ℝ Φ (s, t) (0, 1) x⟫_ℂ).re =
    (⟪fderiv ℝ Φ (s, t) (0, 1) x, Φ (s, t) x⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
  simp only [coef, sub_apply, mul_apply_eq_comp, inner_sub_right, Complex.sub_re]
  rw [← h1 x, ← inner_proj (hP (s, t)) x, h2, sub_self]

omit [CompleteSpace F] in
/-- The derivative of the coefficient in the first variable. -/
theorem coef_deriv (hΦ : ContDiff ℝ 2 Φ) (s t : ℝ) :
    fderiv ℝ (coef Φ) (s, t) (1, 0) =
      (fderiv ℝ (fun q => fderiv ℝ Φ q (0, 1)) (s, t) (1, 0) * Φ (s, t) +
        fderiv ℝ Φ (s, t) (0, 1) * fderiv ℝ Φ (s, t) (1, 0)) -
      (fderiv ℝ Φ (s, t) (1, 0) * fderiv ℝ Φ (s, t) (0, 1) +
        Φ (s, t) * fderiv ℝ (fun q => fderiv ℝ Φ q (0, 1)) (s, t) (1, 0)) := by
  have h1 := hasDerivAt_fst ((contDiff_partial hΦ (0, 1)).differentiable one_ne_zero) s t
  have h2 := hasDerivAt_fst (hΦ.differentiable two_ne_zero) s t
  exact (hasDerivAt_fst ((coef_contDiff hΦ).differentiable one_ne_zero) s t).unique
    ((h1.mul h2).sub (h2.mul h1))

/-- The algebra behind the curvature: `Φ (∂ₛ[∂ₜΦ, Φ]) Φ = -Φ [∂ₛΦ, ∂ₜΦ] Φ`. -/
theorem coef_curvature (hΦ : ContDiff ℝ 2 Φ) (hP : ∀ p, IsStarProjection (Φ p)) (s t : ℝ) :
    Φ (s, t) * fderiv ℝ (coef Φ) (s, t) (1, 0) * Φ (s, t) = -curvature Φ (s, t) (1, 0) (0, 1) := by
  have hi : Φ (s, t) * Φ (s, t) = Φ (s, t) := (hP (s, t)).isIdempotentElem.eq
  rw [coef_deriv hΦ, curvature]
  generalize fderiv ℝ (fun q => fderiv ℝ Φ q (0, 1)) (s, t) (1, 0) = E at *
  generalize fderiv ℝ Φ (s, t) (0, 1) = T at *
  generalize fderiv ℝ Φ (s, t) (1, 0) = S at *
  generalize Φ (s, t) = P at *
  have h1 : P * (E * P) * P = P * E * P := by rw [mul_assoc, mul_assoc E, hi, mul_assoc]
  have h2 : P * (P * E) * P = P * E * P := by rw [← mul_assoc P P, hi]
  rw [mul_sub, sub_mul, mul_add, add_mul, mul_add, add_mul, h1, h2, mul_sub, sub_mul]
  abel

/-- `∂ₜΦ + Φ [∂ₜΦ, Φ] - [∂ₜΦ, Φ] Φ = 0`. -/
theorem coef_comm (hΦ : Differentiable ℝ Φ) (hP : ∀ p, IsStarProjection (Φ p)) (s t : ℝ) :
    fderiv ℝ Φ (s, t) (0, 1) + Φ (s, t) * coef Φ (s, t) = coef Φ (s, t) * Φ (s, t) := by
  have hi : Φ (s, t) * Φ (s, t) = Φ (s, t) := (hP (s, t)).isIdempotentElem.eq
  have h1 := deriv_idem (Filter.Eventually.of_forall fun τ => hP (s, τ)) (hasDerivAt_snd hΦ s t)
  rw [coef]
  generalize fderiv ℝ Φ (s, t) (0, 1) = T at *
  generalize Φ (s, t) = P at *
  have h2 : P * T * P = 0 := by
    have h3 : P * (T * P + P * T) = P * T := by rw [h1]
    rw [mul_add, ← mul_assoc P P, hi, ← mul_assoc] at h3
    exact add_eq_right.1 h3
  rw [mul_sub, sub_mul, ← mul_assoc, h2, ← mul_assoc, hi, mul_assoc T, hi]
  nth_rewrite 1 [← h1]
  abel

theorem re_integral {f : ℝ → ℂ} (hf : Continuous f) (h0 : ∀ s, (f s).re = 0) (a b : ℝ) :
    (∫ s in a..b, f s).re = 0 := by
  have h := Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable (μ := volume) a b)
  simp only [Complex.reCLM_apply, h0, intervalIntegral.integral_zero] at h
  exact h.symm

/-- The covariant derivative of the family of the parallel curves in the second variable, at the end of
the curves: it is minus the integral of the curvature. -/
theorem covariant_bound (hΦ : ContDiff ℝ 2 Φ) (hP : ∀ p, IsStarProjection (Φ p)) {c : ℝ × ℝ → ℂ}
    (hc : Continuous c) {ε : ℝ} (hε0 : 0 ≤ ε) {s m : ℝ} (hm0 : 0 ≤ m)
    (hε : ∀ t ∈ Icc (0 : ℝ) 1, ‖curvature Φ (s, t) (1, 0) (0, 1) - c (s, t) • Φ (s, t)‖ ≤ ε)
    {y z : ℝ → F} (hyc : Continuous y) (hzc : Continuous z) (hm : ∀ t ∈ Icc (0 : ℝ) 1, ‖y t‖ ≤ m)
    (hyP : ∀ t ∈ Icc (0 : ℝ) 1, Φ (s, t) (y t) = y t)
    (hy : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt y (coef Φ (s, t) (y t)) t)
    (hz : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt z (fderiv ℝ (coef Φ) (s, t) (1, 0) (y t) + coef Φ (s, t) (z t)) t)
    (h0 : Φ (s, 0) (z 0) = 0) :
    ‖Φ (s, 1) (z 1) + (∫ t in (0 : ℝ)..1, c (s, t)) • y 1‖ ≤ ε * m := by
  have hd : Differentiable ℝ Φ := hΦ.differentiable two_ne_zero
  have hcs : Continuous fun t => c (s, t) := hc.comp (Continuous.prodMk_right s)
  have hγ : ∀ t, HasDerivAt (fun t => ∫ τ in (0 : ℝ)..t, c (s, τ)) (c (s, t)) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hcs.intervalIntegrable _ _)
      (hcs.stronglyMeasurableAtFilter _ _) hcs.continuousAt
  have hγc : Continuous fun t => ∫ τ in (0 : ℝ)..t, c (s, τ) :=
    continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hΦc : Continuous fun t => Φ (s, t) := hΦ.continuous.comp (Continuous.prodMk_right s)
  have h := skew_growth (A := fun t => coef Φ (s, t)) (fun t x => coef_skew hd hP (s, t) x)
    (R := fun t => Φ (s, t) (z t) + (∫ τ in (0 : ℝ)..t, c (s, τ)) • y t)
    (r := fun t => -((curvature Φ (s, t) (1, 0) (0, 1) - c (s, t) • Φ (s, t)) (y t)))
    ((hΦc.clm_apply hzc).add (hγc.smul hyc)).continuousOn (ρ := ε * m) (by positivity)
    (fun t ht => by
      have ht' := Ioo_subset_Icc_self ht
      rw [norm_neg]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hε t ht') (hm t ht') (norm_nonneg _) hε0))
    (fun t ht => by
      have ht' := Ioo_subset_Icc_self ht
      convert (hasDerivAt_apply (hasDerivAt_snd hd s t) (hz t ht)).add ((hγ t).smul (hy t ht)) using 1
      have h1 : fderiv ℝ Φ (s, t) (0, 1) (z t) + Φ (s, t) (coef Φ (s, t) (z t)) =
          coef Φ (s, t) (Φ (s, t) (z t)) :=
        congrArg (fun T : F →L[ℂ] F => T (z t)) (coef_comm hd hP s t)
      have h2 : Φ (s, t) (fderiv ℝ (coef Φ) (s, t) (1, 0) (y t)) =
          -curvature Φ (s, t) (1, 0) (0, 1) (y t) := by
        have := congrArg (fun T : F →L[ℂ] F => T (y t)) (coef_curvature hΦ hP s t)
        simpa only [mul_apply_eq_comp, hyP t ht', neg_apply] using this
      simp only [map_add, h2, map_smul, sub_apply, smul_apply, hyP t ht', ← h1]
      abel) 1 (by simp)
  simpa [h0] using h

end square

end Transport

/-- Parallel curves have constant length. -/
theorem IsParallel.norm_eq {p : ℝ → F →L[ℂ] F} (hp : ∀ t ∈ Icc (0 : ℝ) 1, IsStarProjection (p t))
    {ψ : ℝ → F} (h : IsParallel p ψ) : ∀ t ∈ Icc (0 : ℝ) 1, ‖ψ t‖ = ‖ψ 0‖ := by
  obtain ⟨hc, hr, S, hS⟩ := h
  intro t ht
  have := Transport.norm_growth hc S (ρ := 0) le_rfl (fun s hs hsS => by
    obtain ⟨ψ', h1, h2⟩ := hS s hs hsS
    have hs' := Ioo_subset_Icc_self hs
    refine ⟨ψ', h1, ?_⟩
    rw [← hr s hs', Transport.inner_proj (hp s hs'), h2]
    simp) t ht
  rw [zero_mul] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

omit [CompleteSpace F] in
/-- Parallel transport is linear in the initial vector. -/
theorem IsParallel.sub {p : ℝ → F →L[ℂ] F} {ψ φ : ℝ → F} (h : IsParallel p ψ) (h' : IsParallel p φ)
    (c : ℂ) : IsParallel p (fun t => ψ t - c • φ t) := by
  classical
  obtain ⟨hc, hr, S, hS⟩ := h
  obtain ⟨hc', hr', S', hS'⟩ := h'
  refine ⟨hc.sub (hc'.const_smul c), fun t ht => ?_, S ∪ S', fun t ht htS => ?_⟩
  · rw [map_sub, map_smul, hr t ht, hr' t ht]
  · rw [Finset.mem_union, not_or] at htS
    obtain ⟨ψ', h1, h2⟩ := hS t ht htS.1
    obtain ⟨φ', h1', h2'⟩ := hS' t ht htS.2
    exact ⟨ψ' - c • φ', h1.sub (h1'.const_smul c), by rw [map_sub, map_smul, h2, h2']; simp⟩

/-- **Parallel transport exists** along a continuous path of projections that is continuously
differentiable, with a bounded derivative, off a finite set. -/
theorem exists_parallel {p : ℝ → F →L[ℂ] F} (hp : ∀ t ∈ Icc (0 : ℝ) 1, IsStarProjection (p t))
    (hc : ContinuousOn p (Icc 0 1)) {Z : Finset ℝ} {B : ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Z → ContDiffAt ℝ 1 p t ∧ ‖deriv p t‖ ≤ B) {ψ₀ : F}
    (h₀ : p 0 ψ₀ = ψ₀) : ∃ ψ, IsParallel p ψ ∧ ψ 0 = ψ₀ := by
  have hdc : ContinuousOn (deriv p) (Icc 0 1 \ Z) := fun t ht =>
    (((hd t ht.1 ht.2).1.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
      (continuousAt_const (y := (1 : ℝ)))).continuousWithinAt
  have hpc : ContinuousOn p (Icc 0 1 \ Z) := hc.mono sdiff_subset
  obtain ⟨ψ, hψc, hψ0, hψ⟩ := Transport.exists_ode (A := fun t => deriv p t * p t - p t * deriv p t)
    Z ((hdc.mul hpc).sub (hpc.mul hdc)) (M := B + B) (fun t ht htZ => by
      have h1 := (hp t ht).norm_le
      have h2 := (hd t ht htZ).2
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h1).trans h2)
      · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h1).trans h2))
    (continuous_const (y := ψ₀))
  refine ⟨ψ, Transport.isParallel_of_ode (p' := deriv p) hp hc Z (fun t ht htZ =>
    ((hd t (Ioo_subset_Icc_self ht) htZ).1.differentiableAt one_ne_zero).hasDerivAt)
    hψc.continuousOn (by rw [hψ0, h₀]) (fun t ht htZ => ?_), hψ0⟩
  simpa using hψ t ht htZ 0 (hasDerivAt_const t ψ₀)

/-- **Transport around a square.** The family `Φ` of projections depends on two parameters, and its
curvature is the scalar `c` up to an error `ε`. The transport along the bottom and the right side is
`exp (-∫ c)` times the transport along the left side and the top, up to `ε`. -/
theorem transport_square {Φ : ℝ × ℝ → F →L[ℂ] F} (hΦ : ContDiff ℝ 2 Φ)
    (hP : ∀ p, IsStarProjection (Φ p)) {c : ℝ × ℝ → ℂ} (hc : Continuous c) (hc0 : ∀ p, (c p).re = 0)
    {ε : ℝ} (hε : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖curvature Φ p (1, 0) (0, 1) - c p • Φ p‖ ≤ ε)
    {ψb ψr ψl ψt : ℝ → F} (hb : IsParallel (fun s => Φ (s, 0)) ψb)
    (hr : IsParallel (fun t => Φ (1, t)) ψr) (hl : IsParallel (fun t => Φ (0, t)) ψl)
    (ht : IsParallel (fun s => Φ (s, 1)) ψt) (h0 : ψb 0 = ψl 0) (h1 : ψr 0 = ψb 1) (h2 : ψt 0 = ψl 1) :
    ‖ψr 1 - exp (-∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, c (s, t)) • ψt 1‖ ≤ ε * ‖ψb 0‖ := by
  classical
  have hd : Differentiable ℝ Φ := hΦ.differentiable two_ne_zero
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε (0, 0) (by simp))
  have ha := Transport.coef_contDiff hΦ
  have hs := Transport.coef_skew hd hP
  -- the family of the vertical parallel curves that start on the bottom
  have hex : ∀ s : ℝ, ∃ y : ℝ → F, Continuous y ∧ y 0 = ψb s ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt y (Transport.coef Φ (s, t) (y t)) t := by
    intro s
    have hac : Continuous fun t => Transport.coef Φ (s, t) :=
      ha.continuous.comp (Continuous.prodMk_right s)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      hac.continuousOn
    obtain ⟨y, h1, h2, h3⟩ := Transport.exists_ode (A := fun t => Transport.coef Φ (s, t)) ∅
      hac.continuousOn (fun t ht _ => hM t ht) (continuous_const (y := ψb s))
    exact ⟨y, h1, h2, fun t ht => by simpa using h3 t ht (by simp) 0 (hasDerivAt_const t _)⟩
  choose Y hYc hY0 hY using hex
  have hYp : ∀ s ∈ Icc (0 : ℝ) 1, IsParallel (fun t => Φ (s, t)) (Y s) := fun s hs' =>
    Transport.isParallel_of_ode (p' := fun t => fderiv ℝ Φ (s, t) (0, 1)) (fun t _ => hP (s, t))
      (hΦ.continuous.comp (Continuous.prodMk_right s)).continuousOn ∅
      (fun t _ _ => Transport.hasDerivAt_snd hd s t) (hYc s).continuousOn
      (by rw [hY0]; exact hb.2.1 s hs') (fun t ht _ => hY s t ht)
  have huniq : ∀ {p : ℝ → F →L[ℂ] F} {φ φ' : ℝ → F}, (∀ t, IsStarProjection (p t)) →
      IsParallel p φ → IsParallel p φ' → φ 0 = φ' 0 → φ 1 = φ' 1 := by
    intro p φ φ' hp h h' h00
    have := (h.sub h' 1).norm_eq (fun t _ => hp t) 1 (by simp)
    simpa [h00, sub_eq_zero] using this
  have hYl : Y 0 1 = ψl 1 := huniq (fun t => hP (0, t)) (hYp 0 (by simp)) hl (by rw [hY0, h0])
  have hYr : Y 1 1 = ψr 1 := huniq (fun t => hP (1, t)) (hYp 1 (by simp)) hr (by rw [hY0, h1])
  have hnorm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Y s t‖ ≤ ‖ψb 0‖ := by
    intro s hs' t ht'
    rw [(hYp s hs').norm_eq (fun t _ => hP (s, t)) t ht', hY0]
    exact (hb.norm_eq (fun s _ => hP (s, 0)) s hs').le
  -- the scalar factor
  have hγ : Continuous fun s => ∫ t in (0 : ℝ)..1, c (s, t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t => c (s, t)) hc 0 1
  have hγ0 : ∀ s, (∫ t in (0 : ℝ)..1, c (s, t)).re = 0 := fun s =>
    Transport.re_integral (hc.comp (Continuous.prodMk_right s)) (fun t => hc0 (s, t)) 0 1
  have hΓ : ∀ s, HasDerivAt (fun s => ∫ σ in (0 : ℝ)..s, ∫ t in (0 : ℝ)..1, c (σ, t))
      (∫ t in (0 : ℝ)..1, c (s, t)) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hγ.intervalIntegrable _ _)
      (hγ.stronglyMeasurableAtFilter _ _) hγ.continuousAt
  have hΓ0 : ∀ s, (∫ σ in (0 : ℝ)..s, ∫ t in (0 : ℝ)..1, c (σ, t)).re = 0 := fun s =>
    Transport.re_integral hγ hγ0 0 s
  set Γ : ℝ → ℂ := fun s => ∫ σ in (0 : ℝ)..s, ∫ t in (0 : ℝ)..1, c (σ, t) with hΓdef
  have hΓc : Continuous Γ := continuous_iff_continuousAt.2 fun s => (hΓ s).continuousAt
  have hexp : ∀ s, ‖exp (Γ s)‖ = 1 := fun s => by rw [Complex.norm_exp, hΓ0, Real.exp_zero]
  -- the curve along the top, compared with the parallel one
  have hηc : ContinuousOn (fun s => Y s 1) (Icc 0 1) := by
    intro s₀ hs₀
    obtain ⟨C, -, δ, hδ, hbd⟩ := Transport.param_bound ha hs hYc hY s₀
    have hlim : Filter.Tendsto (fun s => ‖ψb s - ψb s₀‖ + C * |s - s₀|)
        (nhdsWithin s₀ (Icc 0 1)) (nhds 0) := by
      have h3 : Filter.Tendsto (fun s => ‖ψb s - ψb s₀‖) (nhdsWithin s₀ (Icc 0 1)) (nhds 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 (hb.1 s₀ hs₀)
      have h4 : Filter.Tendsto (fun s => C * |s - s₀|) (nhdsWithin s₀ (Icc 0 1)) (nhds 0) := by
        have : Continuous fun s : ℝ => C * |s - s₀| := by fun_prop
        simpa using (this.tendsto s₀).mono_left nhdsWithin_le_nhds
      simpa using h3.add h4
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Filter.Eventually.of_forall
      fun s => norm_nonneg _) ?_ hlim)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s₀ hδ)] with s hs'
    rw [Metric.mem_ball, Real.dist_eq] at hs'
    have := (hbd s hs' 1 (by simp)).2
    rwa [hY0, hY0] at this
  obtain ⟨Sb, hSb⟩ := hb.2.2
  obtain ⟨St, hSt⟩ := ht.2.2
  have hgrow := Transport.norm_growth (ζ := fun s => exp (Γ s) • Y s 1 - ψt s)
    (((Complex.continuous_exp.comp hΓc).continuousOn.smul hηc).sub ht.1) (Sb ∪ St)
    (ρ := ε * ‖ψb 0‖) (by positivity) (fun s hs' hsS => by
      rw [Finset.mem_union, not_or] at hsS
      have hsI := Ioo_subset_Icc_self hs'
      obtain ⟨v, hv, hv0⟩ := hSb s hs' hsS.1
      obtain ⟨w, hw, hw0⟩ := hSt s hs' hsS.2
      obtain ⟨z, hzc, hz0, hz, hη⟩ := Transport.hasDerivAt_param ha hs hYc hY (s₀ := s) (v := v)
        (hv.congr_of_eventuallyEq (Filter.Eventually.of_forall hY0))
      have hcov := Transport.covariant_bound hΦ hP hc hε0 (norm_nonneg (ψb 0))
        (fun t ht' => hε (s, t) ⟨hsI, ht'⟩) (hYc s) hzc (hnorm s hsI) (hYp s hsI).2.1 (hY s) hz
        (by rw [hz0]; exact hv0)
      have hran : Φ (s, 1) (exp (Γ s) • Y s 1 - ψt s) = exp (Γ s) • Y s 1 - ψt s := by
        rw [map_sub, map_smul, (hYp s hsI).2.1 1 (by simp), ht.2.1 s hsI]
      refine ⟨_, ((hΓ s).cexp.smul hη).sub hw, ?_⟩
      have hvel : Φ (s, 1) (exp (Γ s) • z 1 +
          (exp (Γ s) * ∫ t in (0 : ℝ)..1, c (s, t)) • Y s 1 - w) =
          exp (Γ s) • (Φ (s, 1) (z 1) + (∫ t in (0 : ℝ)..1, c (s, t)) • Y s 1) := by
        rw [map_sub, map_add, map_smul, map_smul, (hYp s hsI).2.1 1 (by simp), hw0, sub_zero,
          smul_add, smul_smul]
      calc |(⟪exp (Γ s) • Y s 1 - ψt s, exp (Γ s) • z 1 +
            (exp (Γ s) * ∫ t in (0 : ℝ)..1, c (s, t)) • Y s 1 - w⟫_ℂ).re|
          = |(⟪exp (Γ s) • Y s 1 - ψt s, exp (Γ s) • (Φ (s, 1) (z 1) +
            (∫ t in (0 : ℝ)..1, c (s, t)) • Y s 1)⟫_ℂ).re| := by
            rw [← hvel, ← Transport.inner_proj (hP (s, 1)), hran]
        _ ≤ ‖exp (Γ s) • Y s 1 - ψt s‖ * ‖exp (Γ s) • (Φ (s, 1) (z 1) +
            (∫ t in (0 : ℝ)..1, c (s, t)) • Y s 1)‖ :=
            (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ ‖exp (Γ s) • Y s 1 - ψt s‖ * (ε * ‖ψb 0‖) := by
            rw [norm_smul (exp (Γ s)) (Φ (s, 1) (z 1) + _), hexp, one_mul]
            exact mul_le_mul_of_nonneg_left hcov (norm_nonneg _)
        _ = _ := mul_comm _ _) 1 (by simp)
  have hstart : exp (Γ 0) • Y 0 1 - ψt 0 = 0 := by
    simp [hΓdef, hYl, h2]
  rw [hstart, norm_zero, sub_zero, abs_norm, mul_one, hYr] at hgrow
  have hfin : ψr 1 - exp (-Γ 1) • ψt 1 = exp (-Γ 1) • (exp (Γ 1) • ψr 1 - ψt 1) := by
    rw [smul_sub, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
  change ‖ψr 1 - exp (-Γ 1) • ψt 1‖ ≤ _
  rw [hfin, norm_smul, Complex.norm_exp, Complex.neg_re, hΓ0, neg_zero, Real.exp_zero, one_mul]
  exact hgrow

/-- The matrix element of an operator between two parallel curves changes by the covariant derivative
`p A' p + p A p' + p' A p`-part of the compression: if `p' = i [K, p]` and `p K p = 0`, then
`d/dt ⟪φ, A ψ⟫ = ⟪φ, (A' + i [A, K]) ψ⟫`. -/
theorem parallel_deriv {p A : ℝ → F →L[ℂ] F} {ψ φ : ℝ → F} {t : ℝ} {ψ' φ' : F} {A' K : F →L[ℂ] F}
    (hp : ∀ s, IsStarProjection (p s)) (hψ : ∀ s, p s (ψ s) = ψ s) (hφ : ∀ s, p s (φ s) = φ s)
    (dψ : HasDerivAt ψ ψ' t) (dφ : HasDerivAt φ φ' t) (hψ' : p t ψ' = 0) (hφ' : p t φ' = 0)
    (dA : HasDerivAt A A' t) (dp : HasDerivAt p (I • (K * p t - p t * K)) t) (hK : IsSelfAdjoint K)
    (hK0 : p t * K * p t = 0) :
    HasDerivAt (fun s => ⟪φ s, A s (ψ s)⟫_ℂ) ⟪φ t, (A' + I • (A t * K - K * A t)) (ψ t)⟫_ℂ t := by
  have hvel : ∀ {χ : ℝ → F} {χ' : F}, (∀ s, p s (χ s) = χ s) → HasDerivAt χ χ' t → p t χ' = 0 →
      χ' = I • K (χ t) := by
    intro χ χ' hχ dχ hχ'
    have h1 := Transport.hasDerivAt_apply dp dχ
    have h2 : HasDerivAt χ ((I • (K * p t - p t * K)) (χ t) + p t χ') t :=
      h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (hχ s).symm)
    have h3 : p t (K (χ t)) = 0 := by
      have := congrArg (fun T : F →L[ℂ] F => T (χ t)) hK0
      simpa [hχ t] using this
    rw [dχ.unique h2, hχ']
    simp [hχ t, h3]
  have hKs : ∀ x y : F, ⟪K x, y⟫_ℂ = ⟪x, K y⟫_ℂ := fun x y => by
    have := hK.star_eq
    rw [ContinuousLinearMap.star_eq_adjoint] at this
    conv_lhs => rw [← this]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  have h := dφ.inner ℂ (Transport.hasDerivAt_apply dA dψ)
  convert h using 1
  rw [hvel hψ dψ hψ', hvel hφ dφ hφ', inner_smul_left, hKs]
  simp only [add_apply, smul_apply,
    sub_apply, mul_apply_eq_comp, inner_add_right, inner_smul_right,
    inner_sub_right, map_smul, Complex.conj_I]
  ring

end LaughlinBerry
