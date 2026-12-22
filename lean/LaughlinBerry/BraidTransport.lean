-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Mass
public import LaughlinBerry.BraidForm

@[expose] public section

/-!
# Braiding from the mass of a collision

* `exists_symm_primitive`: the normalized trace curvature of `n` pins in a disc is a
  closed two-form that is invariant under permutations, so it has an invariant primitive.
* `exchange_transport`: the transport along a straight exchange of two pins is the identity.
* `braid_transport`: so the transport along a braid is the exponential of the integral of the invariant
  primitive.
* `braiding_of_protected`: braiding, from the response of the pins and the mass of a collision.

The steps of the proofs:

* `exists_local_primitive`: in a local frame `W` with `Φ W = W Φ(x₀)` the trace form is the exterior derivative
  of the trace of `W⁻¹ dW`. `radial_primitive`, `exists_primitive`: so it has a primitive on a convex set.
  `exists_symm`: the average over the permutations.
* `cone_transport`: the transport along a curve, compared with the transport along the segments from a fixed
  apex. `orbit_transport`: the segments between permuted configurations, by straight exchanges.
* `response_disc`, `single_disc`, `collision_disc`: the bounds for the curvature, uniform in the resting pins,
  by finite covers.
* `closed_small`, `period_small`: the primitive minus the calibrations of the single pins is closed up to a
  small error for separated pins, and has the periods `1/3` (`stokes_disc`).
* `CollisionMass`, `braiding_of_mass`: braiding, from protection and the property that the integral of the
  curvature over a disc grows by `1/3` if a second pin rests in the disc.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

/-- The ground projection for `n` pins in the disc of the chart `χ` and the others at `Y`. -/
def LineData.discPlot {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    (M : LineData X) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F) (N : ℕ) (a : closedForms X) (χ : OpenPartialHomeomorph X ℂ) (Y : X →₀ ℕ)
    {n : ℕ} (x : Fin n → ℂ) : F →L[ℂ] F := M.P W a (divisor (fun i => χ.symm (x i)) + Y) N

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The two-form `(i / 2πr) tr F` of a family of projections of rank `r`. -/
def traceForm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Φ : V → F →L[ℂ] F) (r : ℕ)
    (x u v : V) : ℝ :=
  (LinearMap.trace ℂ (LinearMap.range (Φ x : F →ₗ[ℂ] F)) (((Φ x * chern Φ x u v * Φ x :
    F →L[ℂ] F) : F →ₗ[ℂ] F).restrict (p := LinearMap.range (Φ x : F →ₗ[ℂ] F))
      (q := LinearMap.range (Φ x : F →ₗ[ℂ] F)) fun y _ => ⟨_, rfl⟩)).re / r

namespace BraidTransport

/-! ### Smooth integrals and the radial primitive of a closed two-form -/

section Param

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem hasFDerivAt_integral {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {W : Set (V × ℝ)} (hW : IsOpen W) {f : V × ℝ → G} (hf : ContDiffOn ℝ 1 f W) {x : V}
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W) :
    HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, f (x, t))
      (∫ t in (0 : ℝ)..1, (fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ V ℝ)) x := by
  have hd : ContinuousOn (fun q => (fderiv ℝ f q).comp (ContinuousLinearMap.inl ℝ V ℝ)) W :=
    (hf.continuousOn_fderiv_of_isOpen hW le_rfl).clm_comp continuousOn_const
  have hsub : ({x} : Set V) ×ˢ Icc (0 : ℝ) 1 ⊆ W := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    rw [mem_singleton_iff] at hz
    subst hz
    exact hx t ht
  have hcomp : IsCompact (({x} : Set V) ×ˢ Icc (0 : ℝ) 1) := isCompact_singleton.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hd.mono hsub)
  have hopen := hd.norm.isOpen_inter_preimage hW (isOpen_Iio (a := M + 1))
  obtain ⟨U, T, hU, -, hyU, hT, hUT⟩ := generalized_tube_lemma (isCompact_singleton (x := x))
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hopen fun z hz =>
      ⟨hsub hz, (hM z hz).trans_lt (lt_add_one M)⟩
  have hmem : ∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (z, t) ∈ W := fun z hz t ht =>
    (hUT (mk_mem_prod hz (hT ht))).1
  have hI : ∀ t ∈ uIoc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
  have huI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hslice : ∀ z : V, ContinuousOn (fun t : ℝ => (z, t)) (Icc 0 1) := fun z =>
    (Continuous.prodMk_right z).continuousOn
  have hxU := hyU rfl
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun z t => f (z, t))
    (F' := fun z t => (fderiv ℝ f (z, t)).comp (ContinuousLinearMap.inl ℝ V ℝ)) (x₀ := x)
    (a := (0 : ℝ)) (b := 1) (bound := fun _ => M + 1) (hU.mem_nhds hxU)
    (Filter.eventually_of_mem (hU.mem_nhds hxU) fun z hz => ?_) ?_ ?_
    (Filter.Eventually.of_forall fun t ht z hz => ?_) intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht z hz => ?_)
  · rw [uIoc_of_le zero_le_one]
    exact ((hf.continuousOn.comp (hslice z) (hmem z hz)).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · have := hf.continuousOn.comp (hslice x) (hmem x hxU)
    rw [← huI] at this
    exact this.intervalIntegrable
  · rw [uIoc_of_le zero_le_one]
    exact ((hd.comp (hslice x) (hmem x hxU)).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · exact (show ‖(fderiv ℝ f (z, t)).comp (ContinuousLinearMap.inl ℝ V ℝ)‖ < M + 1 from
      (hUT (mk_mem_prod hz (hT (hI t ht)))).2).le
  · have h1 : HasFDerivAt f (fderiv ℝ f (z, t)) (z, t) :=
      ((hf.differentiableOn one_ne_zero).differentiableAt
        (hW.mem_nhds (hmem z hz t (hI t ht)))).hasFDerivAt
    exact h1.comp z (hasFDerivAt_prodMk_left z t)

theorem contDiffOn_integral_nat {W : Set (V × ℝ)} (hW : IsOpen W) {O : Set V} (hO : IsOpen O)
    (hOW : ∀ x ∈ O, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W) (n : ℕ) :
    ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (f : V × ℝ → G),
      ContDiffOn ℝ (n + 1 : ℕ) f W → ContDiffOn ℝ n (fun x => ∫ t in (0 : ℝ)..1, f (x, t)) O := by
  induction n with
  | zero =>
    intro G _ _ _ f hf
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hasFDerivAt_integral hW (hf.of_le (by simp)) (hOW x hx)).continuousAt.continuousWithinAt
  | succ n ih =>
    intro G _ _ _ f hf
    have h1 : ContDiffOn ℝ 1 f W := hf.of_le (by exact_mod_cast (by omega : 1 ≤ n + 1 + 1))
    push_cast
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hO]
    refine ⟨fun x hx => (hasFDerivAt_integral hW h1 (hOW x hx)).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have h2 : ContDiffOn ℝ (n + 1 : ℕ)
        (fun q => (fderiv ℝ f q).comp (ContinuousLinearMap.inl ℝ V ℝ)) W :=
      (hf.fderiv_of_isOpen hW (by exact_mod_cast le_rfl)).clm_comp contDiffOn_const
    exact (ih (V →L[ℝ] G) _ h2).congr fun x hx => (hasFDerivAt_integral hW h1 (hOW x hx)).fderiv

/-- The integral over `[0, 1]` of a smooth family is smooth. -/
theorem contDiffOn_integral {W : Set (V × ℝ)} (hW : IsOpen W) {O : Set V} (hO : IsOpen O)
    (hOW : ∀ x ∈ O, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W) {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {f : V × ℝ → G} (hf : ContDiffOn ℝ ∞ f W) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, f (x, t)) O :=
  contDiffOn_infty.2 fun n => contDiffOn_integral_nat hW hO hOW n G f (contDiffOn_infty.1 hf (n + 1))

end Param

section Primitive

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem fderiv_apply_one {l : V → V →L[ℝ] ℝ} {x : V} (h : DifferentiableAt ℝ l x) (u v : V) :
    fderiv ℝ l x u v = fderiv ℝ (fun y => l y v) x u := by
  have h1 : HasFDerivAt (fun y => l y v) ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ l x)) x :=
    HasFDerivAt.comp (g := ContinuousLinearMap.apply ℝ ℝ v) x
      (ContinuousLinearMap.hasFDerivAt _) h.hasFDerivAt
  rw [h1.fderiv]
  rfl

theorem fderiv_apply_two {Ω : V → V →L[ℝ] V →L[ℝ] ℝ} {x : V} (h : DifferentiableAt ℝ Ω x)
    (u v w : V) : fderiv ℝ Ω x u v w = fderiv ℝ (fun y => Ω y v w) x u := by
  have h1 : HasFDerivAt (fun y => Ω y v)
      ((fderiv ℝ Ω x).flip v) x := by
    simpa using h.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  rw [← fderiv_apply_one h1.differentiableAt, h1.fderiv]
  rfl

/-- **The Poincaré lemma for two-forms**: the radial primitive of a closed two-form. -/
theorem radial_primitive {O : Set V} (hO : IsOpen O) {c : V} (hc : StarConvex ℝ c O)
    {Ω : V → V →L[ℝ] V →L[ℝ] ℝ} (hΩ : ContDiffOn ℝ ∞ Ω O) (halt : ∀ x ∈ O, ∀ u v, Ω x u v = -Ω x v u)
    (hcl : ∀ x ∈ O, ∀ u v w, fderiv ℝ (fun y => Ω y v w) x u + fderiv ℝ (fun y => Ω y w u) x v +
      fderiv ℝ (fun y => Ω y u v) x w = 0) :
    ∃ l : V → V →L[ℝ] ℝ, ContDiffOn ℝ ∞ l O ∧ ∀ x ∈ O, ∀ u v, extD l x u v = Ω x u v := by
  set W : Set (V × ℝ) := (fun q : V × ℝ => c + q.2 • (q.1 - c)) ⁻¹' O with hWdef
  have hpc : ContDiff ℝ ∞ (fun q : V × ℝ => c + q.2 • (q.1 - c)) := by fun_prop
  have hW : IsOpen W := hO.preimage hpc.continuous
  have hOW : ∀ x ∈ O, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W := fun x hx t ht =>
    hc.add_smul_sub_mem hx ht.1 ht.2
  set f : V × ℝ → V →L[ℝ] ℝ := fun q => q.2 • Ω (c + q.2 • (q.1 - c)) (q.1 - c) with hf
  have hfs : ContDiffOn ℝ ∞ f W := by
    have h1 : ContDiffOn ℝ ∞ (fun q : V × ℝ => Ω (c + q.2 • (q.1 - c))) W :=
      hΩ.comp hpc.contDiffOn fun q hq => hq
    exact contDiff_snd.contDiffOn.smul
      (h1.clm_apply (by fun_prop : ContDiff ℝ ∞ fun q : V × ℝ => q.1 - c).contDiffOn)
  have hfv : ∀ v, ContDiffOn ℝ 1 (fun q => f q v) W := fun v =>
    (hfs.of_le (by simp)).clm_apply contDiffOn_const
  have hls := contDiffOn_integral hW hO hOW hfs
  refine ⟨fun x => ∫ t in (0 : ℝ)..1, f (x, t), hls, fun x hx u v => ?_⟩
  have hd : DifferentiableAt ℝ (fun x => ∫ t in (0 : ℝ)..1, f (x, t)) x :=
    (hls.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx)
  have huI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hslice : ∀ x : V, ContinuousOn (fun t : ℝ => (x, t)) (Icc 0 1) := fun x =>
    (Continuous.prodMk_right x).continuousOn
  -- the derivative of the integrand
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v : V, fderiv ℝ (fun q => f q v) (x, t) (u, 0) =
      t * (t * fderiv ℝ (fun y => Ω y (x - c) v) (c + t • (x - c)) u + Ω (c + t • (x - c)) u v) := by
    intro t ht u v
    have h1 : HasFDerivAt Ω (fderiv ℝ Ω (c + t • (x - c))) (c + t • (x - c)) :=
      ((hΩ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds (hOW x hx t ht))).hasFDerivAt
    have h2 : HasFDerivAt (fun y : V => c + t • (y - c)) (t • ContinuousLinearMap.id ℝ V) x :=
      (((hasFDerivAt_id x).sub_const c).const_smul t).const_add c
    have h20 : HasFDerivAt (fun y : V => Ω (c + t • (y - c)))
        ((fderiv ℝ Ω (c + t • (x - c))).comp (t • ContinuousLinearMap.id ℝ V)) x :=
      HasFDerivAt.comp (g := Ω) x h1 h2
    have h3 := ((h20.clm_apply ((hasFDerivAt_id x).sub_const c)).const_smul t).clm_apply
      (hasFDerivAt_const v x)
    have h4 : HasFDerivAt (fun q => f q v) (fderiv ℝ (fun q => f q v) (x, t)) (x, t) :=
      (((hfv v).differentiableOn one_ne_zero).differentiableAt
        (hW.mem_nhds (hOW x hx t ht))).hasFDerivAt
    have h5 : HasFDerivAt (fun y => f (y, t) v)
        ((fderiv ℝ (fun q => f q v) (x, t)).comp (ContinuousLinearMap.inl ℝ V ℝ)) x :=
      HasFDerivAt.comp (g := fun q => f q v) x h4 (hasFDerivAt_prodMk_left x t)
    have h6 := congrArg (fun T : V →L[ℝ] ℝ => T u) (h5.unique h3)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at h6
    rw [h6, ← fderiv_apply_two h1.differentiableAt]
    simp
    ring
  have hlv : ∀ v, ∀ y ∈ O, (∫ t in (0 : ℝ)..1, f (y, t)) v = ∫ t in (0 : ℝ)..1, f (y, t) v := by
    intro v y hy
    have h0 : ContinuousOn (fun t : ℝ => f (y, t)) (uIcc 0 1) := by
      rw [huI]
      exact hfs.continuousOn.comp (hslice y) (hOW y hy)
    exact ((ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm h0.intervalIntegrable).symm
  have hcv : ∀ v : V, ContinuousOn (fun t : ℝ => (fderiv ℝ (fun q => f q v) (x, t)).comp
      (ContinuousLinearMap.inl ℝ V ℝ)) (uIcc 0 1) := fun v => by
    rw [huI]
    exact (((hfv v).continuousOn_fderiv_of_isOpen hW le_rfl).comp
      (hslice x) (hOW x hx)).clm_comp continuousOn_const
  have hint : ∀ u v : V, fderiv ℝ (fun x => ∫ t in (0 : ℝ)..1, f (x, t)) x u v =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fun q => f q v) (x, t) (u, 0) := by
    intro u v
    rw [fderiv_apply_one hd]
    have h1 := (hasFDerivAt_integral hW (hfv v) (hOW x hx)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hO.mem_nhds hx) (hlv v))
    rw [h1.fderiv]
    exact ((ContinuousLinearMap.apply ℝ ℝ u).intervalIntegral_comp_comm
      (hcv v).intervalIntegrable).symm
  have hintc : ∀ u v : V, IntervalIntegrable (fun t : ℝ => fderiv ℝ (fun q => f q v) (x, t) (u, 0))
      volume 0 1 := fun u v => ((hcv v).clm_apply
        (continuousOn_const (c := u))).intervalIntegrable
  rw [extD, hint, hint, ← intervalIntegral.integral_sub (hintc u v) (hintc v u)]
  -- the integrand is the derivative of `t² Ω(c + t (x - c))(u, v)`
  have hprim : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t ^ 2 * Ω (c + t • (x - c)) u v)
      (fderiv ℝ (fun q => f q v) (x, t) (u, 0) - fderiv ℝ (fun q => f q u) (x, t) (v, 0)) t := by
    intro t ht
    rw [huI] at ht
    have hm := hOW x hx t ht
    have hdφ : ∀ v w : V, DifferentiableAt ℝ (fun y => Ω y v w) (c + t • (x - c)) := fun v w =>
      (((hΩ.clm_apply contDiffOn_const).clm_apply contDiffOn_const).differentiableOn
        (by simp)).differentiableAt (hO.mem_nhds hm)
    have h2 : HasDerivAt (fun t : ℝ => c + t • (x - c)) (x - c) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - c)).const_add c
    have h4 : HasDerivAt (fun t : ℝ => Ω (c + t • (x - c)) u v)
        (fderiv ℝ (fun y => Ω y u v) (c + t • (x - c)) (x - c)) t :=
      HasFDerivAt.comp_hasDerivAt (l := fun y => Ω y u v) t (hdφ u v).hasFDerivAt h2
    refine ((hasDerivAt_pow 2 t).fun_mul h4).congr_deriv ?_
    have hneg : ∀ v w a : V, fderiv ℝ (fun y => Ω y v w) (c + t • (x - c)) a =
        -fderiv ℝ (fun y => Ω y w v) (c + t • (x - c)) a := fun v w a => by
      have h5 : (fun y => Ω y v w) =ᶠ[𝓝 (c + t • (x - c))] fun y => -Ω y w v :=
        Filter.eventually_of_mem (hO.mem_nhds hm) fun y hy => halt y hy v w
      have h6 := (hdφ w v).hasFDerivAt.neg.congr_of_eventuallyEq h5
      rw [h6.fderiv]
      rfl
    rw [hder t ht, hder t ht, halt _ hm v u]
    have h5 := hcl _ hm u (x - c) v
    have h6 := hneg v u (x - c)
    have h7 := hneg (x - c) u v
    push_cast
    linear_combination (-t ^ 2) * h5 + t ^ 2 * h6 + t ^ 2 * h7
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim ((hintc u v).sub (hintc v u))]
  simp

/-- A two-form that has a primitive near every point of a convex open set has a primitive. -/
theorem exists_primitive {O : Set V} (hO : IsOpen O) (hc : Convex ℝ O) {T : V → V → V → ℝ}
    (h : ∀ x₀ ∈ O, ∃ l : V → V →L[ℝ] ℝ, ContDiffAt ℝ ∞ l x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ u v, extD l x u v = T x u v) :
    ∃ l : V → V →L[ℝ] ℝ, ContDiffOn ℝ ∞ l O ∧ ∀ x ∈ O, ∀ u v, extD l x u v = T x u v := by
  classical
  rcases O.eq_empty_or_nonempty with rfl | ⟨c, hcO⟩
  · exact ⟨0, by simp, by simp⟩
  choose! l hl hlT using h
  set D : (V → V →L[ℝ] ℝ) → V → V →L[ℝ] V →L[ℝ] ℝ := fun l x => fderiv ℝ l x - (fderiv ℝ l x).flip
    with hD
  have hDa : ∀ l x u v, D l x u v = extD l x u v := fun l x u v => rfl
  set Ω : V → V →L[ℝ] V →L[ℝ] ℝ := fun x => D (l x) x with hΩ
  have hΩT : ∀ x ∈ O, ∀ u v, Ω x u v = T x u v := fun x hx u v => (hlT x hx).self_of_nhds u v
  have hΩl : ∀ x₀ ∈ O, Ω =ᶠ[𝓝 x₀] D (l x₀) := fun x₀ hx₀ => by
    filter_upwards [hlT x₀ hx₀, hO.mem_nhds hx₀] with x hx hxO
    ext u v
    rw [hΩT x hxO, hDa, hx]
  have hflip : ContDiff ℝ ∞ (fun T : V →L[ℝ] V →L[ℝ] ℝ => T.flip) := by
    exact LinearIsometryEquiv.contDiff (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] ℝ)
      (F := V →L[ℝ] V →L[ℝ] ℝ) (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ)
  have hDs : ∀ x₀ ∈ O, ContDiffAt ℝ ∞ (D (l x₀)) x₀ := fun x₀ hx₀ => by
    have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (l x₀)) x₀ := (hl x₀ hx₀).fderiv_right (by simp)
    exact h1.sub (hflip.contDiffAt.comp x₀ h1)
  obtain ⟨L, hL, hLΩ⟩ := radial_primitive hO (hc.starConvex hcO) (Ω := Ω)
    (fun x hx => ((hDs x hx).congr_of_eventuallyEq (hΩl x hx)).contDiffWithinAt)
    (fun x hx u v => by rw [hΩ]; simp only [hDa, extD]; ring)
    (fun x hx u v w => by
      have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (l x)) x := (hl x hx).fderiv_right (by simp)
      have h2 : DifferentiableAt ℝ (fderiv ℝ (l x)) x := h1.differentiableAt (by simp)
      have h3 : ∀ v w, DifferentiableAt ℝ (fun y => fderiv ℝ (l x) y v w) x := fun v w =>
        (h2.clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const w)
      have h4 : ∀ u v, fderiv ℝ (fderiv ℝ (l x)) x u v = fderiv ℝ (fderiv ℝ (l x)) x v u :=
        fun u v => ((hl x hx).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt (by simp) u v
      have h5 : ∀ u v w, fderiv ℝ (fun y => Ω y v w) x u = fderiv ℝ (fderiv ℝ (l x)) x u v w -
          fderiv ℝ (fderiv ℝ (l x)) x u w v := fun u v w => by
        have h7 : (fun y => Ω y v w) =ᶠ[𝓝 x] fun y => fderiv ℝ (l x) y v w - fderiv ℝ (l x) y w v :=
          (hΩl x hx).mono fun y hy => by simp only [hy]; rfl
        rw [(((h3 v w).hasFDerivAt.sub (h3 w v).hasFDerivAt).congr_of_eventuallyEq h7).fderiv,
          sub_apply, ← fderiv_apply_two h2, ← fderiv_apply_two h2]
      rw [h5, h5, h5, h4 u v, h4 u w, h4 v w]
      ring)
  exact ⟨L, hL, fun x hx u v => by rw [hLΩ x hx, hΩT x hx]⟩

end Primitive

section Trace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-! ### The trace on the range of a projection -/

/-- The trace of the compression of `A` to the range of `P`. -/
def trP (P A : F →L[ℂ] F) : ℂ :=
  LinearMap.trace ℂ (LinearMap.range (P : F →ₗ[ℂ] F)) (((P * A * P :
    F →L[ℂ] F) : F →ₗ[ℂ] F).restrict (p := LinearMap.range (P : F →ₗ[ℂ] F))
      (q := LinearMap.range (P : F →ₗ[ℂ] F)) fun _ _ => ⟨_, rfl⟩)

theorem traceForm_eq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Φ : V → F →L[ℂ] F) (r : ℕ)
    (x u v : V) : traceForm Φ r x u v = (trP (Φ x) (chern Φ x u v)).re / r := rfl

theorem trP_add (P A B : F →L[ℂ] F) : trP P (A + B) = trP P A + trP P B := by
  rw [trP, trP, trP, ← map_add]
  congr 1
  ext y
  simp

theorem trP_smul (P : F →L[ℂ] F) (c : ℂ) (A : F →L[ℂ] F) : trP P (c • A) = c * trP P A := by
  have h : ((P * (c • A) * P : F →L[ℂ] F) : F →ₗ[ℂ] F).restrict
      (p := LinearMap.range (P : F →ₗ[ℂ] F)) (q := LinearMap.range (P : F →ₗ[ℂ] F))
      (fun _ _ => ⟨_, rfl⟩) = c • ((P * A * P : F →L[ℂ] F) : F →ₗ[ℂ] F).restrict
      (p := LinearMap.range (P : F →ₗ[ℂ] F)) (q := LinearMap.range (P : F →ₗ[ℂ] F))
      (fun _ _ => ⟨_, rfl⟩) := by
    ext y
    simp
  exact (congrArg _ h).trans (map_smul _ _ _)

theorem trP_neg (P A : F →L[ℂ] F) : trP P (-A) = -trP P A := by
  rw [← neg_one_smul ℂ A, trP_smul, neg_one_mul]

theorem trP_sub (P A B : F →L[ℂ] F) : trP P (A - B) = trP P A - trP P B := by
  rw [sub_eq_add_neg, trP_add, trP_neg, sub_eq_add_neg]

theorem trP_mul_comm {P : F →L[ℂ] F} (hP : P * P = P) (A B : F →L[ℂ] F) :
    trP P (A * P * B) = trP P (B * P * A) := by
  have key : ∀ A B : F →L[ℂ] F, trP P (A * P * B) = LinearMap.trace ℂ (LinearMap.range (P : F →ₗ[ℂ] F))
      ((((P * A * P : F →L[ℂ] F) : F →ₗ[ℂ] F).restrict (p := LinearMap.range (P : F →ₗ[ℂ] F))
      (q := LinearMap.range (P : F →ₗ[ℂ] F)) fun _ _ => ⟨_, rfl⟩) *
      (((P * B * P : F →L[ℂ] F) : F →ₗ[ℂ] F).restrict (p := LinearMap.range (P : F →ₗ[ℂ] F))
      (q := LinearMap.range (P : F →ₗ[ℂ] F)) fun _ _ => ⟨_, rfl⟩)) := by
    intro A B
    rw [trP]
    congr 1
    ext y
    have hPP : ∀ z, P (P z) = P z := fun z => congrArg (fun T : F →L[ℂ] F => T z) hP
    simp [hPP]
  rw [key, key, LinearMap.trace_mul_comm]

theorem trP_compress {P : F →L[ℂ] F} (hP : P * P = P) (A : F →L[ℂ] F) :
    trP P (P * A * P) = trP P A := by
  rw [trP, trP]
  congr 1
  ext y
  have hPP : ∀ z, P (P z) = P z := fun z => congrArg (fun T : F →L[ℂ] F => T z) hP
  simp [hPP]

/-- The trace is invariant under conjugation. -/
theorem trP_conj {P P₀ W K : F →L[ℂ] F} (hP : P * P = P) (hP₀ : P₀ * P₀ = P₀) (h : P * W = W * P₀)
    (hKW : K * W = 1) (hWK : W * K = 1) (A : F →L[ℂ] F) : trP P A = trP P₀ (K * A * W) := by
  have hPP : ∀ z, P (P z) = P z := fun z => congrArg (fun T : F →L[ℂ] F => T z) hP
  have hPP₀ : ∀ z, P₀ (P₀ z) = P₀ z := fun z => congrArg (fun T : F →L[ℂ] F => T z) hP₀
  have hPW : ∀ z, P (W z) = W (P₀ z) := fun z => congrArg (fun T : F →L[ℂ] F => T z) h
  have h1 : ∀ z, K (W z) = z := fun z => congrArg (fun T : F →L[ℂ] F => T z) hKW
  have h2 : ∀ z, W (K z) = z := fun z => congrArg (fun T : F →L[ℂ] F => T z) hWK
  have hPK : ∀ z, P₀ (K z) = K (P z) := fun z => by
    rw [← h1 (P₀ (K z)), ← hPW, h2]
  let e : LinearMap.range (P₀ : F →ₗ[ℂ] F) ≃ₗ[ℂ] LinearMap.range (P : F →ₗ[ℂ] F) :=
    { toFun := fun y => ⟨W y, by
        obtain ⟨z, hz⟩ := y.2
        exact ⟨W z, by rw [← hz]; exact hPW z⟩⟩
      map_add' := fun y z => by ext; simp
      map_smul' := fun c y => by ext; simp
      invFun := fun y => ⟨K y, by
        obtain ⟨z, hz⟩ := y.2
        exact ⟨K z, by rw [← hz]; exact hPK z⟩⟩
      left_inv := fun y => by ext; exact h1 _
      right_inv := fun y => by ext; exact h2 _ }
  rw [trP, trP, ← LinearMap.trace_conj' _ e]
  congr 1
  ext y
  obtain ⟨y, z, rfl⟩ := y
  have he : ∀ y, ((e y : LinearMap.range (P : F →ₗ[ℂ] F)) : F) = W y := fun y => rfl
  have he' : ∀ y, ((e.symm y : LinearMap.range (P₀ : F →ₗ[ℂ] F)) : F) = K y := fun y => rfl
  rw [LinearEquiv.conj_apply_apply, he]
  simp [he', hPK, hPP, h2]

/-- The trace is continuous. -/
theorem exists_trP_clm {P : F →L[ℂ] F} (hf : FiniteDimensional ℂ (LinearMap.range (P : F →ₗ[ℂ] F))) : ∃ τ : (F →L[ℂ] F) →L[ℂ] ℂ, ∀ A, τ A = trP P A := by
  let R := LinearMap.range (P : F →ₗ[ℂ] F)
  let p : F →L[ℂ] R := P.codRestrict R fun z => ⟨z, rfl⟩
  let c : (F →L[ℂ] F) →L[ℂ] (R →L[ℂ] R) :=
    (ContinuousLinearMap.compL ℂ R F R p) ∘L ((ContinuousLinearMap.compL ℂ R F F).flip (P ∘L R.subtypeL))
  let t : (R →L[ℂ] R) →ₗ[ℂ] ℂ := LinearMap.trace ℂ R ∘ₗ ContinuousLinearMap.coeLM ℂ
  refine ⟨(LinearMap.toContinuousLinearMap t) ∘L c, fun A => ?_⟩
  rfl


/-! ### The local primitive of the trace form -/

/-- The algebra of a moving frame `W` with `P W = W Q`. -/
theorem frame_algebra {R : Type} [Ring R] {P Q W K Wu Wv Pu Pv : R} (hQ : Q * Q = Q)
    (h : P * W = W * Q) (hKW : K * W = 1) (hWK : W * K = 1) (hu : Pu * W + P * Wu = Wu * Q)
    (hv : Pv * W + P * Wv = Wv * Q) :
    K * (P * (Pu * Pv - Pv * Pu) * P) * W = Q * ((K * Wu) * Q * (K * Wv) - (K * Wu) * (K * Wv) -
      (K * Wv) * Q * (K * Wu) + (K * Wv) * (K * Wu)) * Q := by
  have hKP : K * P = Q * K := by
    calc K * P = K * (P * W) * K := by rw [mul_assoc, mul_assoc P, hWK, mul_one]
      _ = (K * W) * Q * K := by rw [h, ← mul_assoc]
      _ = _ := by rw [hKW, one_mul]
  have hgen : ∀ Wu Pu : R, Pu * W + P * Wu = Wu * Q → Pu = W * ((K * Wu) * Q - Q * (K * Wu)) * K := by
    intro Wu Pu hu
    have h1 : Pu * W = Wu * Q - P * Wu := eq_sub_of_add_eq hu
    calc Pu = (Pu * W) * K := by rw [mul_assoc, hWK, mul_one]
      _ = (Wu * Q - P * Wu) * K := by rw [h1]
      _ = ((W * K) * Wu * Q - (P * W) * K * Wu) * K := by
          rw [hWK, one_mul, mul_assoc P W K, hWK, mul_one]
      _ = _ := by rw [h]; simp only [mul_sub, sub_mul, mul_assoc]
  have hprod : ∀ A B : R, K * (P * ((W * A * K) * (W * B * K)) * P) * W = Q * (A * B) * Q := by
    intro A B
    calc K * (P * ((W * A * K) * (W * B * K)) * P) * W
        = (K * P) * W * A * (K * W) * B * K * (P * W) := by noncomm_ring
      _ = (Q * K) * W * A * 1 * B * K * (W * Q) := by rw [hKP, h, hKW]
      _ = Q * (K * W) * A * B * (K * W) * Q := by noncomm_ring
      _ = _ := by rw [hKW]; noncomm_ring
  have hQ' : ∀ x : R, Q * (Q * x) = Q * x := fun x => by rw [← mul_assoc, hQ]
  rw [hgen Wu Pu hu, hgen Wv Pv hv, mul_sub, sub_mul, mul_sub, sub_mul, hprod, hprod]
  generalize K * Wu = A
  generalize K * Wv = B
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, hQ, hQ']
  abel

variable [CompleteSpace F] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The trace form has a primitive near every point: the trace of the connection form in a local frame. -/
theorem exists_local_primitive {Φ : V → F →L[ℂ] F} {O : Set V} (hO : IsOpen O)
    (hΦ : ContDiffOn ℝ ∞ Φ O) (hP : ∀ x ∈ O, IsStarProjection (Φ x)) {x₀ : V} (hx₀ : x₀ ∈ O)
    (hf : FiniteDimensional ℂ (LinearMap.range (Φ x₀ : F →ₗ[ℂ] F))) (r : ℕ) :
    ∃ l : V → V →L[ℝ] ℝ, ContDiffAt ℝ ∞ l x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ u v, extD l x u v = traceForm Φ r x u v := by
  obtain ⟨τ, hτ⟩ := exists_trP_clm hf
  set Q := Φ x₀ with hQdef
  have hQ : Q * Q = Q := (hP x₀ hx₀).isIdempotentElem.eq
  have hPP : ∀ x ∈ O, Φ x * Φ x = Φ x := fun x hx => (hP x hx).isIdempotentElem.eq
  set W : V → F →L[ℂ] F := fun x => Φ x * Q + (1 - Φ x) * (1 - Q) with hWdef
  have hWs : ContDiffOn ℝ ∞ W O :=
    (hΦ.mul contDiffOn_const).add ((contDiffOn_const.sub hΦ).mul contDiffOn_const)
  have hW0 : W x₀ = 1 := by
    have : W x₀ = Q * Q + (1 - Q) * (1 - Q) := rfl
    rw [this, mul_sub, sub_mul, sub_mul, hQ]
    simp
  have hPW : ∀ x ∈ O, Φ x * W x = W x * Q := by
    intro x hx
    have h1 := hPP x hx
    simp only [hWdef, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, h1, mul_one, one_mul]
    simp only [mul_assoc, hQ]
    abel
  set O' : Set V := O ∩ W ⁻¹' {a | IsUnit a} with hO'def
  have hO' : IsOpen O' := hWs.continuousOn.isOpen_inter_preimage hO Units.isOpen
  have hx₀' : x₀ ∈ O' := ⟨hx₀, by rw [mem_preimage, hW0]; exact isUnit_one⟩
  set K : V → F →L[ℂ] F := fun x => Ring.inverse (W x) with hK
  have hKs : ContDiffOn ℝ ∞ K O' := fun x hx => by
    obtain ⟨w, hw⟩ := hx.2
    have h1 : ContDiffAt ℝ ∞ (Ring.inverse : (F →L[ℂ] F) → F →L[ℂ] F) (W x) := by
      rw [← hw]
      exact contDiffAt_ringInverse ℝ w
    exact (h1.comp x (hWs.contDiffAt (hO.mem_nhds hx.1))).contDiffWithinAt
  have hKW : ∀ x ∈ O', K x * W x = 1 := fun x hx => Ring.inverse_mul_cancel _ hx.2
  have hWK : ∀ x ∈ O', W x * K x = 1 := fun x hx => Ring.mul_inverse_cancel _ hx.2
  set g : (F →L[ℂ] F) →L[ℝ] ℝ :=
    reCLM ∘L (((I / (2 * Real.pi) / r : ℂ) • τ).restrictScalars ℝ) with hg
  have hga : ∀ A, g A = (I / (2 * Real.pi) / r * trP Q A).re := fun A => by
    simp [hg, hτ]
  set l : V → V →L[ℝ] ℝ := fun x =>
    (g ∘L (ContinuousLinearMap.mul ℝ (F →L[ℂ] F) (K x))) ∘L fderiv ℝ W x with hl
  have hW's : ContDiffOn ℝ ∞ (fderiv ℝ W) O' := (hWs.fderiv_of_isOpen hO (by simp)).mono inter_subset_left
  have hls : ContDiffOn ℝ ∞ l O' :=
    (contDiffOn_const.clm_comp ((ContinuousLinearMap.contDiff _).comp_contDiffOn hKs)).clm_comp hW's
  refine ⟨l, hls.contDiffAt (hO'.mem_nhds hx₀'), ?_⟩
  filter_upwards [hO'.mem_nhds hx₀'] with x hx u v
  have dW : HasFDerivAt W (fderiv ℝ W x) x :=
    ((hWs.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx.1)).hasFDerivAt
  have dK : HasFDerivAt K (fderiv ℝ K x) x :=
    ((hKs.differentiableOn (by simp)).differentiableAt (hO'.mem_nhds hx)).hasFDerivAt
  have dW' : HasFDerivAt (fderiv ℝ W) (fderiv ℝ (fderiv ℝ W) x) x :=
    ((hW's.differentiableOn (by simp)).differentiableAt (hO'.mem_nhds hx)).hasFDerivAt
  have dΦ : HasFDerivAt Φ (fderiv ℝ Φ x) x :=
    ((hΦ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx.1)).hasFDerivAt
  have dl : DifferentiableAt ℝ l x := (hls.differentiableOn (by simp)).differentiableAt (hO'.mem_nhds hx)
  have hsymm : fderiv ℝ (fderiv ℝ W) x u v = fderiv ℝ (fderiv ℝ W) x v u :=
    ((hWs.contDiffAt (hO.mem_nhds hx.1)).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt (by simp) u v
  -- the derivative of the inverse
  have hK' : ∀ u, fderiv ℝ K x u = -(K x * fderiv ℝ W x u * K x) := by
    intro u
    have h1 : HasFDerivAt (fun y => K y * W y) (0 : V →L[ℝ] F →L[ℂ] F) x :=
      (hasFDerivAt_const (1 : F →L[ℂ] F) x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hO'.mem_nhds hx) fun y hy => hKW y hy)
    have h2 := congrArg (fun T : V →L[ℝ] F →L[ℂ] F => T u) ((dK.mul' dW).unique h1)
    simp only [add_apply, smul_apply, zero_apply] at h2
    have h3 : K x * fderiv ℝ W x u + fderiv ℝ K x u * W x = 0 := h2
    have h4 : fderiv ℝ K x u * W x = -(K x * fderiv ℝ W x u) := eq_neg_of_add_eq_zero_right h3
    calc fderiv ℝ K x u = fderiv ℝ K x u * W x * K x := by rw [mul_assoc, hWK x hx, mul_one]
      _ = _ := by rw [h4, neg_mul]
  -- the derivative of the frame equation
  have hΦ' : ∀ u, fderiv ℝ Φ x u * W x + Φ x * fderiv ℝ W x u = fderiv ℝ W x u * Q := by
    intro u
    have h1 : HasFDerivAt (fun y => W y * Q) _ x := dW.mul' (hasFDerivAt_const Q x)
    have h2 := h1.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hO.mem_nhds hx.1) fun y hy => hPW y hy)
    have h3 := congrArg (fun T : V →L[ℝ] F →L[ℂ] F => T u) ((dΦ.mul' dW).unique h2)
    have h4 : Φ x * fderiv ℝ W x u + fderiv ℝ Φ x u * W x = W x * 0 + fderiv ℝ W x u * Q := h3
    rw [add_comm, h4, mul_zero, zero_add]
  -- the exterior derivative
  have hl' : ∀ u v, fderiv ℝ l x u v =
      g (-((K x * fderiv ℝ W x u) * (K x * fderiv ℝ W x v)) + K x * fderiv ℝ (fderiv ℝ W) x u v) := by
    intro u v
    rw [fderiv_apply_one dl]
    have h1 : HasFDerivAt (fun y => fderiv ℝ W y v) ((fderiv ℝ (fderiv ℝ W) x).flip v) x := by
      simpa using dW'.clm_apply (hasFDerivAt_const v x)
    have h2 : HasFDerivAt (fun y => l y v) _ x :=
      HasFDerivAt.comp (g := g) x g.hasFDerivAt (dK.mul' h1)
    rw [h2.fderiv]
    change g (K x * fderiv ℝ (fderiv ℝ W) x u v + fderiv ℝ K x u * fderiv ℝ W x v) = _
    rw [hK', add_comm, neg_mul]
    congr 3
  have hcurv : trP (Φ x) (curvature Φ x u v) = trP Q ((K x * fderiv ℝ W x v) * (K x * fderiv ℝ W x u)) -
      trP Q ((K x * fderiv ℝ W x u) * (K x * fderiv ℝ W x v)) := by
    rw [trP_conj (hPP x hx.1) hQ (hPW x hx.1) (hKW x hx) (hWK x hx), curvature,
      frame_algebra hQ (hPW x hx.1) (hKW x hx) (hWK x hx) (hΦ' u) (hΦ' v), trP_compress hQ,
      trP_add, trP_sub, trP_sub, trP_mul_comm hQ]
    ring
  rw [traceForm_eq, chern, trP_smul, hcurv, extD, hl', hl', ← map_sub, hsymm]
  have h5 : ∀ A B C : F →L[ℂ] F, -(A * B) + C - (-(B * A) + C) = B * A - A * B := fun A B C => by abel
  rw [h5, hga, trP_sub, div_mul_eq_mul_div]
  exact div_natCast_re _ _

end Trace

section Exchange

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-! ### Straight exchanges -/

theorem isOpen_polydisc (n : ℕ) : IsOpen (polydisc n) :=
  isOpen_set_pi finite_univ fun _ _ => Metric.isOpen_ball

theorem convex_polydisc (n : ℕ) : Convex ℝ (polydisc n) :=
  convex_pi fun _ _ => convex_ball _ _

theorem polydisc_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : Fin n → ℂ} (hx : x ∈ polydisc n) :
    x ∘ σ ∈ polydisc n := fun i _ => hx (σ i) (mem_univ _)

/-- A parallel curve that is run back is parallel. -/
theorem parallel_reverse {p : ℝ → F →L[ℂ] F} {ψ : ℝ → F} (h : IsParallel p ψ) :
    IsParallel (fun t => p (1 - t)) (fun t => ψ (1 - t)) := by
  classical
  obtain ⟨hc, hr, S, hS⟩ := h
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨hc.comp (by fun_prop) hI, fun t ht => hr _ (hI t ht), S.image fun t => 1 - t,
    fun t ht htS => ?_⟩
  obtain ⟨ψ', h1, h2⟩ := hS (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ fun h =>
    htS (Finset.mem_image.2 ⟨1 - t, h, by ring⟩)
  refine ⟨-ψ', ?_, by rw [map_neg, h2, neg_zero]⟩
  have h3 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h4 := h1.scomp t h3
  rw [neg_one_smul] at h4
  exact h4

/-- The path `x + t (x ∘ s - x)`. -/
theorem swap_path {n : ℕ} (x : Fin n → ℂ) (i j : Fin n) (t : ℝ) :
    x + ((1 - t : ℝ) : ℂ) • (x ∘ Equiv.swap i j - x) =
      (x + (t : ℂ) • (x ∘ Equiv.swap i j - x)) ∘ Equiv.swap i j := by
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Function.comp_apply, Equiv.swap_apply_self,
    smul_eq_mul]
  push_cast
  ring

theorem swap_path_mem {n : ℕ} {x : Fin n → ℂ} (hx : x ∈ polydisc n) (i j : Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : x + (t : ℂ) • (x ∘ Equiv.swap i j - x) ∈ polydisc n := by
  have h := (convex_polydisc n).add_smul_sub_mem hx (polydisc_perm (Equiv.swap i j) hx) ht
  convert h using 2

variable [CompleteSpace F]

theorem exchange_parallel {n : ℕ} {Φ : (Fin n → ℂ) → F →L[ℂ] F}
    (hP : ∀ x ∈ polydisc n, IsStarProjection (Φ x))
    (hσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ), Φ (x ∘ σ) = Φ x) {x : Fin n → ℂ}
    (hx : x ∈ polydisc n) (i j : Fin n) {ψ : ℝ → F}
    (h : IsParallel (fun t : ℝ => Φ (x + (t : ℂ) • (x ∘ Equiv.swap i j - x))) ψ) : ψ 1 = ψ 0 := by
  have h1 := parallel_reverse h
  have h2 : (fun t : ℝ => Φ (x + ((1 - t : ℝ) : ℂ) • (x ∘ Equiv.swap i j - x))) =
      fun t : ℝ => Φ (x + (t : ℂ) • (x ∘ Equiv.swap i j - x)) := by
    funext t
    rw [swap_path, hσ]
  have h3 : IsParallel (fun t : ℝ => Φ (x + (t : ℂ) • (x ∘ Equiv.swap i j - x))) fun t => ψ (1 - t) := by
    rw [← h2]
    exact h1
  have h4 := (h.sub h3 1).norm_eq fun t ht => hP _ (swap_path_mem hx i j ht)
  have h5 := h4 (1 / 2) (by constructor <;> norm_num)
  have h6 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [h6, one_smul, sub_self, norm_zero, sub_zero] at h5
  exact (sub_eq_zero.1 (norm_eq_zero.1 h5.symm)).symm

theorem exchange_integral {n : ℕ} {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} (hl : SymmForm l)
    (x : Fin n → ℂ) (i j : Fin n) :
    ∫ t in (0 : ℝ)..1, l (x + (t : ℂ) • (x ∘ Equiv.swap i j - x)) (x ∘ Equiv.swap i j - x) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ => l (x + (t : ℂ) • (x ∘ Equiv.swap i j - x)) (x ∘ Equiv.swap i j - x)) 1
  simp only [sub_self, sub_zero] at h
  have hv : (x ∘ Equiv.swap i j - x) = -((x ∘ Equiv.swap i j - x) ∘ Equiv.swap i j) := by
    funext k
    simp
  have h1 : ∀ t : ℝ, l (x + ((1 - t : ℝ) : ℂ) • (x ∘ Equiv.swap i j - x)) (x ∘ Equiv.swap i j - x) =
      -l (x + (t : ℂ) • (x ∘ Equiv.swap i j - x)) (x ∘ Equiv.swap i j - x) := by
    intro t
    rw [swap_path]
    generalize x + (t : ℂ) • (x ∘ Equiv.swap i j - x) = y
    generalize x ∘ Equiv.swap i j - x = v at hv
    conv_lhs => rw [hv]
    rw [map_neg, hl]
  simp only [h1, intervalIntegral.integral_neg] at h
  linarith

end Exchange

section Average

/-! ### Averages over permutations -/

/-- The permutation of the points as a linear map. -/
def permL {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (σ i)

theorem permL_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ) : permL σ x = x ∘ σ := rfl

/-- The exterior derivative of a pulled back form. -/
theorem extD_pullback {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {l : V' → V' →L[ℝ] ℝ} (S : V →L[ℝ] V') {x : V}
    (hl : DifferentiableAt ℝ l (S x)) (u v : V) :
    HasFDerivAt (fun x => (l (S x)).comp S) (((ContinuousLinearMap.compL ℝ V V' ℝ).flip S).comp
      ((fderiv ℝ l (S x)).comp S)) x ∧
    extD (fun x => (l (S x)).comp S) x u v = extD l (S x) (S u) (S v) := by
  have h1 : HasFDerivAt (fun x => l (S x)) ((fderiv ℝ l (S x)).comp S) x :=
    HasFDerivAt.comp (g := l) x hl.hasFDerivAt S.hasFDerivAt
  have h2 : HasFDerivAt (fun x => (l (S x)).comp S) (((ContinuousLinearMap.compL ℝ V V' ℝ).flip S).comp
      ((fderiv ℝ l (S x)).comp S)) x :=
    HasFDerivAt.comp (g := (ContinuousLinearMap.compL ℝ V V' ℝ).flip S) x
      (ContinuousLinearMap.hasFDerivAt _) h1
  refine ⟨h2, ?_⟩
  rw [extD, h2.fderiv]
  rfl

/-- The average over the permutations: it is symmetric, and has the same exterior derivative if that is
symmetric. -/
theorem exists_symm {n : ℕ} {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ}
    (hl : ContDiffOn ℝ ∞ l (polydisc n)) {T : (Fin n → ℂ) → (Fin n → ℂ) → (Fin n → ℂ) → ℝ}
    (hT : ∀ x ∈ polydisc n, ∀ u v, extD l x u v = T x u v)
    (hσ : ∀ (σ : Equiv.Perm (Fin n)), ∀ x ∈ polydisc n, ∀ u v, T (x ∘ σ) (u ∘ σ) (v ∘ σ) = T x u v) :
    ∃ l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ, ContDiffOn ℝ ∞ l (polydisc n) ∧ SymmForm l ∧
      ∀ x ∈ polydisc n, ∀ u v, extD l x u v = T x u v := by
  set c : ℝ := ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ)⁻¹ with hc
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun x => c • ∑ σ : Equiv.Perm (Fin n), (l (permL σ x)).comp (permL σ), ?_, ?_, ?_⟩
  · refine (contDiffOn_const (c := c)).smul (ContDiffOn.sum fun σ _ => ?_)
    exact (hl.comp (permL σ).contDiff.contDiffOn fun x hx => polydisc_perm σ hx).clm_comp
      contDiffOn_const
  · intro π x v
    simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, permL_apply]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ => ?_
    simp only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul]
    rfl
  · intro x hx u v
    have hd : ∀ σ : Equiv.Perm (Fin n), DifferentiableAt ℝ l (permL σ x) := fun σ =>
      (hl.differentiableOn (by simp)).differentiableAt
        ((isOpen_polydisc n).mem_nhds (polydisc_perm σ hx))
    have h1 : HasFDerivAt (fun x => c • ∑ σ : Equiv.Perm (Fin n), (l (permL σ x)).comp (permL σ)) _ x :=
      (HasFDerivAt.fun_sum (u := Finset.univ) fun (σ : Equiv.Perm (Fin n)) _ =>
        (extD_pullback (permL σ) (hd σ) u v).1).const_smul c
    have h2 : extD (fun x => c • ∑ σ : Equiv.Perm (Fin n), (l (permL σ x)).comp (permL σ)) x u v =
        c * ∑ σ : Equiv.Perm (Fin n), extD (fun x => (l (permL σ x)).comp (permL σ)) x u v := by
      simp only [extD]
      rw [h1.fderiv, Finset.sum_sub_distrib, mul_sub]
      simp only [smul_apply, sum_apply, smul_eq_mul, (extD_pullback (permL _) (hd _) u v).1.fderiv]
    rw [h2, Finset.sum_congr rfl fun σ _ => (extD_pullback (permL σ) (hd σ) u v).2.trans
      ((hT _ (polydisc_perm σ hx) _ _).trans (hσ σ x hx u v)), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← mul_assoc, hc, inv_mul_cancel₀ hcard, one_mul]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The curvature in other coordinates. -/
theorem chern_comp {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {Φ : V → F →L[ℂ] F} {f : V' → V} {f' : V' →L[ℝ] V} {p : V'}
    (hΦ : DifferentiableAt ℝ Φ (f p)) (hf : HasFDerivAt f f' p) (u v : V') :
    chern (fun q => Φ (f q)) p u v = chern Φ (f p) (f' u) (f' v) := by
  have h : HasFDerivAt (fun q => Φ (f q)) ((fderiv ℝ Φ (f p)).comp f') p := hΦ.hasFDerivAt.comp p hf
  simp only [chern, curvature, h.fderiv, ContinuousLinearMap.comp_apply]

theorem traceForm_comp {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {Φ : V → F →L[ℂ] F} {f : V' → V} {f' : V' →L[ℝ] V} {p : V'}
    (hΦ : DifferentiableAt ℝ Φ (f p)) (hf : HasFDerivAt f f' p) (r : ℕ) (u v : V') :
    traceForm (fun q => Φ (f q)) r p u v = traceForm Φ r (f p) (f' u) (f' v) := by
  simp only [traceForm, chern_comp hΦ hf]

theorem traceForm_perm {n : ℕ} {Φ : (Fin n → ℂ) → F →L[ℂ] F} (hΦ : ContDiffOn ℝ ∞ Φ (polydisc n))
    (hσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ), Φ (x ∘ σ) = Φ x) (r : ℕ) (σ : Equiv.Perm (Fin n))
    {x : Fin n → ℂ} (hx : x ∈ polydisc n) (u v : Fin n → ℂ) :
    traceForm Φ r (x ∘ σ) (u ∘ σ) (v ∘ σ) = traceForm Φ r x u v := by
  have hd : DifferentiableAt ℝ Φ (permL σ x) := (hΦ.differentiableOn (by simp)).differentiableAt
    ((isOpen_polydisc n).mem_nhds (polydisc_perm σ hx))
  have h := traceForm_comp hd (permL σ).hasFDerivAt r u v
  have h1 : (fun q => Φ (permL σ q)) = Φ := funext fun q => hσ σ q
  rw [h1] at h
  exact h.symm

end Average

/-! ### Transport along the cone over a curve -/

section Cone

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative of the integrals along the segments from `c`, with a smooth parameter on the segment
that rests at both ends. -/
theorem hasFDerivAt_seg_smooth {l : V → V →L[ℝ] ℝ} {O : Set V} (hO : IsOpen O) (hl : ContDiffOn ℝ 1 l O)
    {c y : V} (hc : ∀ t ∈ Icc (0 : ℝ) 1, c + t • (y - c) ∈ O) :
    ∃ g : V →L[ℝ] ℝ, HasFDerivAt (BraidForm.seg l c) g y ∧ ∀ v, g v - l y v =
      ∫ t in (0 : ℝ)..1, extD l (c + Real.smoothTransition t • (y - c)) (Real.smoothTransition t • v)
        (deriv Real.smoothTransition t • (y - c)) := by
  refine ⟨_, BraidForm.hasFDerivAt_seg_aux hO hl hc, fun v => ?_⟩
  obtain ⟨U, hU, M, hM, hG⟩ := BraidForm.radG_nhds hO hl hc
  have hGc := hG y (mem_of_mem_nhds hU)
  have huI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  obtain ⟨hyc, hly⟩ := BraidForm.radial_ftc hO hl hc v
  rw [← huI] at hGc hyc
  have hGv : (∫ t in (0 : ℝ)..1, BraidForm.radG l c y t) v = ∫ t in (0 : ℝ)..1, BraidForm.radG l c y t v :=
    ((ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm hGc.intervalIntegrable).symm
  set G : ℝ → ℝ := fun t => t * extD l (c + t • (y - c)) v (y - c) with hGdef
  have h1 : ∀ t, BraidForm.radG l c y t v - (l (c + t • (y - c)) v +
      t * fderiv ℝ l (c + t • (y - c)) (y - c) v) = G t := fun t => by
    rw [BraidForm.radG_apply, hGdef]
    simp only [extD]
    ring
  rw [hGv, ← hly, ← intervalIntegral.integral_sub
    (hGc.clm_apply continuousOn_const).intervalIntegrable hyc.intervalIntegrable]
  simp only [h1]
  have hGcont : ContinuousOn G (Icc 0 1) := by
    rw [← huI]
    exact ((hGc.clm_apply continuousOn_const).sub hyc).congr fun t _ => (h1 t).symm
  have hsm : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have h2 := intervalIntegral.integral_deriv_smul_comp' (a := (0 : ℝ)) (b := 1) (g := G)
    (f := Real.smoothTransition) (f' := deriv Real.smoothTransition)
    (fun t _ => (hsm.differentiable one_ne_zero t).hasDerivAt)
    (hsm.continuous_deriv le_rfl).continuousOn (hGcont.mono (by
      rintro _ ⟨t, _, rfl⟩
      exact ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩))
  rw [Real.smoothTransition.zero, Real.smoothTransition.one] at h2
  rw [← h2]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Function.comp_apply, hGdef, BraidForm.extD_smul, smul_eq_mul]
  ring

/-- A curve can be replaced by a curve that is smooth on the whole line and agrees with it near a point. -/
theorem exists_local_curve {γ : ℝ → V} {O : Set V} {t₀ : ℝ} (h : ContDiffAt ℝ 2 γ t₀)
    (hO : ∀ᶠ t in 𝓝 t₀, γ t ∈ O) :
    ∃ δ : ℝ → V, ContDiff ℝ 2 δ ∧ (∀ t, δ t ∈ O) ∧ δ =ᶠ[𝓝 t₀] γ := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((h.eventually (by simp)).and hO)
  let f : ContDiffBump t₀ := ⟨r / 3, r / 2, by positivity, by linarith⟩
  set g : ℝ → ℝ := fun s => t₀ + f s * (s - t₀) with hg
  have hgs : ContDiff ℝ 2 g := contDiff_const.add (f.contDiff.mul (contDiff_id.sub contDiff_const))
  have hgm : ∀ s, g s ∈ Metric.ball t₀ r := by
    intro s
    rw [Metric.mem_ball, Real.dist_eq, hg]
    simp only [add_sub_cancel_left]
    by_cases hs : s ∈ Metric.ball t₀ (r / 2)
    · rw [abs_mul, abs_of_nonneg f.nonneg]
      rw [Metric.mem_ball, Real.dist_eq] at hs
      calc f s * |s - t₀| ≤ 1 * |s - t₀| := mul_le_mul_of_nonneg_right f.le_one (abs_nonneg _)
        _ < r := by linarith
    · have : f s = 0 := by
        have h1 : s ∉ Function.support f := by rwa [f.support_eq]
        exact Function.notMem_support.1 h1
      rw [this]
      simpa using hr
  refine ⟨fun s => γ (g s), ?_, fun t => (hball _ (hgm t)).2, ?_⟩
  · exact contDiff_iff_contDiffAt.2 fun s => (hball _ (hgm s)).1.comp s hgs.contDiffAt
  · filter_upwards [f.eventuallyEq_one] with s hs
    simp only [hg, hs]
    simp

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The family of projections on the segments from `c` to the points of a curve. -/
def cone (Φ : V → F →L[ℂ] F) (c : V) (γ : ℝ → V) (q : ℝ × ℝ) : F →L[ℂ] F :=
  Φ (c + Real.smoothTransition q.2 • (γ q.1 - c))

/-- The coefficient of the parallel transport along the segment from `c` to `x`. -/
def radA (Φ : V → F →L[ℂ] F) (c x : V) (t : ℝ) : F →L[ℂ] F :=
  deriv Real.smoothTransition t •
    (fderiv ℝ Φ (c + Real.smoothTransition t • (x - c)) (x - c) * Φ (c + Real.smoothTransition t • (x - c)) -
      Φ (c + Real.smoothTransition t • (x - c)) * fderiv ℝ Φ (c + Real.smoothTransition t • (x - c)) (x - c))

theorem cone_mem {O : Set V} (hc : Convex ℝ O) {c x : V} (hcO : c ∈ O) (hx : x ∈ O) (t : ℝ) :
    c + Real.smoothTransition t • (x - c) ∈ O :=
  hc.add_smul_sub_mem hcO hx ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

theorem cone_contDiff {O : Set V} (hO : IsOpen O) (hc : Convex ℝ O) {Φ : V → F →L[ℂ] F}
    (hΦ : ContDiffOn ℝ ∞ Φ O) {c : V} (hcO : c ∈ O) {γ : ℝ → V} (hγ : ContDiff ℝ 2 γ)
    (hγO : ∀ t, γ t ∈ O) : ContDiff ℝ 2 (cone Φ c γ) := by
  have h1 : ContDiff ℝ 2 fun q : ℝ × ℝ => c + Real.smoothTransition q.2 • (γ q.1 - c) :=
    contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_snd).smul
      ((hγ.comp contDiff_fst).sub contDiff_const))
  exact contDiff_iff_contDiffAt.2 fun q => ((hΦ.contDiffAt (hO.mem_nhds
    (cone_mem hc hcO (hγO q.1) q.2))).of_le (by simp)).comp q h1.contDiffAt

theorem cone_fderiv {O : Set V} (hO : IsOpen O) (hc : Convex ℝ O) {Φ : V → F →L[ℂ] F}
    (hΦ : ContDiffOn ℝ ∞ Φ O) {c : V} (hcO : c ∈ O) {γ : ℝ → V} {γ' : V} {s : ℝ}
    (hγ : HasDerivAt γ γ' s) (hγO : γ s ∈ O) (t : ℝ) :
    fderiv ℝ (cone Φ c γ) (s, t) (1, 0) =
      fderiv ℝ Φ (c + Real.smoothTransition t • (γ s - c)) (Real.smoothTransition t • γ') ∧
    fderiv ℝ (cone Φ c γ) (s, t) (0, 1) = fderiv ℝ Φ (c + Real.smoothTransition t • (γ s - c))
      (deriv Real.smoothTransition t • (γ s - c)) := by
  have hsm : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t).hasDerivAt
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => c + Real.smoothTransition q.2 • (γ q.1 - c)) _ (s, t) :=
    ((HasDerivAt.comp_hasFDerivAt (h₂ := Real.smoothTransition) (s, t) hsm hasFDerivAt_snd).smul
      ((HasFDerivAt.comp (g := γ) (s, t) hγ.hasFDerivAt hasFDerivAt_fst).sub_const c)).const_add c
  have h2 : HasFDerivAt Φ (fderiv ℝ Φ (c + Real.smoothTransition t • (γ s - c)))
      (c + Real.smoothTransition t • (γ s - c)) := ((hΦ.differentiableOn (by simp)).differentiableAt
        (hO.mem_nhds (cone_mem hc hcO hγO t))).hasFDerivAt
  have h3 : HasFDerivAt (cone Φ c γ) _ (s, t) := HasFDerivAt.comp (g := Φ) (s, t) h2 h1
  rw [h3.fderiv]
  constructor <;> simp

theorem cone_coef {O : Set V} (hO : IsOpen O) (hc : Convex ℝ O) {Φ : V → F →L[ℂ] F}
    (hΦ : ContDiffOn ℝ ∞ Φ O) {c : V} (hcO : c ∈ O) {γ : ℝ → V} {γ' : V} {s : ℝ}
    (hγ : HasDerivAt γ γ' s) (hγO : γ s ∈ O) (t : ℝ) :
    Transport.coef (cone Φ c γ) (s, t) = radA Φ c (γ s) t := by
  rw [Transport.coef, (cone_fderiv hO hc hΦ hcO hγ hγO t).2, radA, cone, map_smul, smul_mul_assoc,
    mul_smul_comm, ← smul_sub]

theorem radA_continuousOn {O : Set V} (hO : IsOpen O) (hc : Convex ℝ O) {Φ : V → F →L[ℂ] F}
    (hΦ : ContDiffOn ℝ ∞ Φ O) {c : V} (hcO : c ∈ O) :
    ContinuousOn (fun q : V × ℝ => radA Φ c q.1 q.2) (O ×ˢ univ) := by
  have h1 : ContinuousOn (fun q : V × ℝ => c + Real.smoothTransition q.2 • (q.1 - c)) (O ×ˢ univ) :=
    (continuous_const.add ((Real.smoothTransition.continuous.comp continuous_snd).smul
      (continuous_fst.sub continuous_const))).continuousOn
  have h2 : MapsTo (fun q : V × ℝ => c + Real.smoothTransition q.2 • (q.1 - c)) (O ×ˢ univ) O :=
    fun q hq => cone_mem hc hcO hq.1 q.2
  have h3 := hΦ.continuousOn.comp h1 h2
  have h4 := ((hΦ.continuousOn_fderiv_of_isOpen hO (by simp)).comp h1 h2).clm_apply
    (continuous_fst.sub (continuous_const (y := c))).continuousOn
  have h5 : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  exact (h5.comp continuous_snd).continuousOn.smul ((h4.mul h3).sub (h3.mul h4))

variable [CompleteSpace F]

theorem radA_skew {O : Set V} (hO : IsOpen O) (hc : Convex ℝ O) {Φ : V → F →L[ℂ] F}
    (hΦ : ContDiffOn ℝ ∞ Φ O) (hP : ∀ x ∈ O, IsStarProjection (Φ x)) {c x : V} (hcO : c ∈ O) (hx : x ∈ O)
    (t : ℝ) (y : F) : (⟪y, radA Φ c x t y⟫_ℂ).re = 0 := by
  have h := Transport.coef_skew ((cone_contDiff hO hc hΦ hcO (contDiff_const (c := x))
    fun _ => hx).differentiable (by simp)) (fun p => hP _ (cone_mem hc hcO hx p.2)) (0, t) y
  rwa [cone_coef hO hc hΦ hcO (hasDerivAt_const (0 : ℝ) x) hx] at h

/-- `Y x` is the parallel transport of `v` along the segment from `c` to `x`, for all `x` in `O`. -/
def IsRadial (Φ : V → F →L[ℂ] F) (O : Set V) (c : V) (v : F) (Y : V → ℝ → F) : Prop :=
  ∀ x ∈ O, Continuous (Y x) ∧ Y x 0 = v ∧ ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (Y x) (radA Φ c x t (Y x t)) t

theorem exists_radial {O : Set V} (hO : IsOpen O) (hc : Convex ℝ O) {Φ : V → F →L[ℂ] F}
    (hΦ : ContDiffOn ℝ ∞ Φ O) {c : V} (hcO : c ∈ O) (v : F) : ∃ Y, IsRadial Φ O c v Y := by
  have h : ∀ x ∈ O, ∃ y : ℝ → F, Continuous y ∧ y 0 = v ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt y (radA Φ c x t (y t)) t := by
    intro x hx
    have hac : Continuous fun t => radA Φ c x t :=
      (radA_continuousOn hO hc hΦ hcO).comp_continuous (Continuous.prodMk_right x) fun t => ⟨hx, trivial⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hac.continuousOn
    obtain ⟨y, h1, h2, h3⟩ := Transport.exists_ode (A := fun t => radA Φ c x t) ∅
      hac.continuousOn (fun t ht _ => hM t ht) (continuous_const (y := v))
    exact ⟨y, h1, h2, fun t ht => by simpa using h3 t ht (by simp) 0 (hasDerivAt_const t _)⟩
  choose! Y hY using h
  exact ⟨Y, hY⟩

theorem IsRadial.parallel {O : Set V} (hO : IsOpen O) (hc : Convex ℝ O) {Φ : V → F →L[ℂ] F}
    (hΦ : ContDiffOn ℝ ∞ Φ O) (hP : ∀ x ∈ O, IsStarProjection (Φ x)) {c : V} (hcO : c ∈ O) {v : F}
    {Y : V → ℝ → F} (hY : IsRadial Φ O c v Y) (hv : Φ c v = v) {x : V} (hx : x ∈ O) :
    IsParallel (fun t => Φ (c + Real.smoothTransition t • (x - c))) (Y x) := by
  have hd := (cone_contDiff hO hc hΦ hcO (contDiff_const (c := x)) fun _ => hx).differentiable (by simp)
  refine Transport.isParallel_of_ode (p' := fun t => fderiv ℝ (cone Φ c fun _ => x) (0, t) (0, 1))
    (fun t _ => hP _ (cone_mem hc hcO hx t)) ?_ ∅
    (fun t _ _ => Transport.hasDerivAt_snd hd 0 t) (hY x hx).1.continuousOn ?_ (fun t ht _ => ?_)
  · exact (hd.continuous.comp (Continuous.prodMk_right (0 : ℝ))).continuousOn
  · rw [(hY x hx).2.1]
    simpa using hv
  · have h1 := (hY x hx).2.2 t ht
    rw [← cone_coef hO hc hΦ hcO (hasDerivAt_const (0 : ℝ) x) hx] at h1
    exact h1

theorem IsRadial.norm {O : Set V} (hO : IsOpen O) (hc : Convex ℝ O) {Φ : V → F →L[ℂ] F}
    (hΦ : ContDiffOn ℝ ∞ Φ O) (hP : ∀ x ∈ O, IsStarProjection (Φ x)) {c : V} (hcO : c ∈ O) {v : F}
    {Y : V → ℝ → F} (hY : IsRadial Φ O c v Y) (hv : Φ c v = v) {x : V} (hx : x ∈ O) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ‖Y x t‖ = ‖v‖ := by
  rw [(hY.parallel hO hc hΦ hP hcO hv hx).norm_eq (fun t _ => hP _ (cone_mem hc hcO hx t)) t ht,
    (hY x hx).2.1]

/-- The end point of the transport along the segment to `x` is continuous in `x`. -/
theorem IsRadial.continuousOn {O : Set V} (hO : IsOpen O) (hc : Convex ℝ O) {Φ : V → F →L[ℂ] F}
    (hΦ : ContDiffOn ℝ ∞ Φ O) (hP : ∀ x ∈ O, IsStarProjection (Φ x)) {c : V} (hcO : c ∈ O) {v : F}
    {Y : V → ℝ → F} (hY : IsRadial Φ O c v Y) (hv : Φ c v = v) : ContinuousOn (fun x => Y x 1) O := by
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff'.2 fun e he => ?_)
  have hκ : 0 < e / (‖v‖ + 1) := by positivity
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Icc (0 : ℝ) 1, ‖radA Φ c x t - radA Φ c x₀ t‖ < e / (‖v‖ + 1) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have h2 : ContinuousAt (fun q : V × ℝ => radA Φ c q.1 q.2) (x₀, t) :=
      (radA_continuousOn hO hc hΦ hcO).continuousAt ((hO.prod isOpen_univ).mem_nhds ⟨hx₀, trivial⟩)
    have h3 : ContinuousAt (fun q : V × ℝ => radA Φ c x₀ q.2) (x₀, t) :=
      ContinuousAt.comp (g := fun q : V × ℝ => radA Φ c q.1 q.2) (f := fun q : V × ℝ => (x₀, q.2))
        (x := (x₀, t)) h2 (by fun_prop)
    have h4 := (h2.sub h3).norm
    have h5 : ‖radA Φ c x₀ t - radA Φ c x₀ t‖ < e / (‖v‖ + 1) := by simpa using hκ
    exact h4.eventually (gt_mem_nhds h5)
  filter_upwards [h1, hO.mem_nhds hx₀] with x hx hxO
  have h2 := Transport.skew_growth (A := fun t => radA Φ c x t)
    (fun t y => radA_skew hO hc hΦ hP hcO hxO t y) (R := fun t => Y x t - Y x₀ t)
    (r := fun t => (radA Φ c x t - radA Φ c x₀ t) (Y x₀ t))
    ((hY x hxO).1.sub (hY x₀ hx₀).1).continuousOn (ρ := e / (‖v‖ + 1) * ‖v‖) (by positivity)
    (fun t ht => by
      have ht' := Ioo_subset_Icc_self ht
      have h3 := hY.norm hO hc hΦ hP hcO hv hx₀ ht'
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hx t ht').le h3.le
        (norm_nonneg _) hκ.le))
    (fun t ht => by
      convert ((hY x hxO).2.2 t ht).sub ((hY x₀ hx₀).2.2 t ht) using 1
      simp only [map_sub, sub_apply]
      abel) 1 (by simp)
  rw [(hY x hxO).2.1, (hY x₀ hx₀).2.1, sub_self, norm_zero, zero_add] at h2
  rw [dist_eq_norm]
  refine h2.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- The derivative of the transport along the segments to the points of a curve: its covariant part is
the integral of the curvature over the segment. -/
theorem IsRadial.hasDerivAt {O : Set V} (hO : IsOpen O) (hc : Convex ℝ O) {Φ : V → F →L[ℂ] F}
    (hΦ : ContDiffOn ℝ ∞ Φ O) (hP : ∀ x ∈ O, IsStarProjection (Φ x)) {c : V} (hcO : c ∈ O) {v : F}
    {Y : V → ℝ → F} (hY : IsRadial Φ O c v Y) (hv : Φ c v = v) {l : V → V →L[ℝ] ℝ}
    (hl : ContDiffOn ℝ ∞ l O) {γ : ℝ → V} {γ' : V} {s₀ : ℝ} (hγ : ContDiffAt ℝ 2 γ s₀)
    (hγ' : HasDerivAt γ γ' s₀) (hγO : ∀ᶠ s in 𝓝 s₀, γ s ∈ O) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ t ∈ Icc (0 : ℝ) 1, ‖curvature Φ (c + Real.smoothTransition t • (γ s₀ - c))
        (Real.smoothTransition t • γ') (deriv Real.smoothTransition t • (γ s₀ - c)) -
      (-(2 * Real.pi * I) * (extD l (c + Real.smoothTransition t • (γ s₀ - c))
        (Real.smoothTransition t • γ') (deriv Real.smoothTransition t • (γ s₀ - c)) : ℝ) : ℂ) •
        Φ (c + Real.smoothTransition t • (γ s₀ - c))‖ ≤ ε) :
    ∃ z, HasDerivAt (fun s => Y (γ s) 1) z s₀ ∧
      ‖Φ (γ s₀) z + (-(2 * Real.pi * I) * (∫ t in (0 : ℝ)..1,
        extD l (c + Real.smoothTransition t • (γ s₀ - c)) (Real.smoothTransition t • γ')
          (deriv Real.smoothTransition t • (γ s₀ - c)) : ℝ) : ℂ) • Y (γ s₀) 1‖ ≤ ε * ‖v‖ := by
  obtain ⟨δ, hδ, hδO, hδγ⟩ := exists_local_curve hγ hγO
  have hδs : δ s₀ = γ s₀ := hδγ.self_of_nhds
  have hδd : ∀ s, HasDerivAt δ (deriv δ s) s := fun s => (hδ.differentiable (by simp) s).hasDerivAt
  have hδ' : deriv δ s₀ = γ' := (hγ'.congr_of_eventuallyEq hδγ).deriv
  have hΨ := cone_contDiff hO hc hΦ hcO hδ hδO
  have hΨP : ∀ q, IsStarProjection (cone Φ c δ q) := fun q => hP _ (cone_mem hc hcO (hδO q.1) q.2)
  have hode : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (Y (δ s))
      (Transport.coef (cone Φ c δ) (s, t) (Y (δ s) t)) t := fun s t ht => by
    rw [cone_coef hO hc hΦ hcO (hδd s) (hδO s)]
    exact (hY _ (hδO s)).2.2 t ht
  have h0 : HasDerivAt (fun s => Y (δ s) 0) 0 s₀ :=
    (hasDerivAt_const s₀ v).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => (hY _ (hδO s)).2.1)
  obtain ⟨z, hzc, hz0, hz, hη⟩ := Transport.hasDerivAt_param (Y := fun s => Y (δ s))
    (Transport.coef_contDiff hΨ) (Transport.coef_skew (hΨ.differentiable (by simp)) hΨP)
    (fun s => (hY _ (hδO s)).1) hode h0
  have hsm : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hpt : Continuous fun q : ℝ × ℝ => c + Real.smoothTransition q.2 • (δ q.1 - c) :=
    continuous_const.add ((Real.smoothTransition.continuous.comp continuous_snd).smul
      ((hδ.continuous.comp continuous_fst).sub continuous_const))
  have hu : Continuous fun q : ℝ × ℝ => Real.smoothTransition q.2 • deriv δ q.1 :=
    (Real.smoothTransition.continuous.comp continuous_snd).smul
      ((hδ.continuous_deriv (by simp)).comp continuous_fst)
  have hw : Continuous fun q : ℝ × ℝ => deriv Real.smoothTransition q.2 • (δ q.1 - c) :=
    (hsm.comp continuous_snd).smul ((hδ.continuous.comp continuous_fst).sub continuous_const)
  have hdl : Continuous fun q : ℝ × ℝ => fderiv ℝ l (c + Real.smoothTransition q.2 • (δ q.1 - c)) :=
    (hl.continuousOn_fderiv_of_isOpen hO (by simp)).comp_continuous hpt
      fun q => cone_mem hc hcO (hδO q.1) q.2
  have hωc : Continuous fun q : ℝ × ℝ => extD l (c + Real.smoothTransition q.2 • (δ q.1 - c))
      (Real.smoothTransition q.2 • deriv δ q.1) (deriv Real.smoothTransition q.2 • (δ q.1 - c)) :=
    ((hdl.clm_apply hu).clm_apply hw).sub ((hdl.clm_apply hw).clm_apply hu)
  have hcov := Transport.covariant_bound hΨ hΨP (s := s₀) (m := ‖v‖) (y := Y (δ s₀)) (z := z)
    (c := fun q => (-(2 * Real.pi * I) * (extD l (c + Real.smoothTransition q.2 • (δ q.1 - c))
      (Real.smoothTransition q.2 • deriv δ q.1) (deriv Real.smoothTransition q.2 • (δ q.1 - c)) : ℝ) : ℂ))
    (continuous_const.mul (continuous_ofReal.comp hωc)) hε0 (norm_nonneg v)
    (fun t ht => by
      have h1 := cone_fderiv hO hc hΦ hcO (hδd s₀) (hδO s₀) t
      have h2 := hε t ht
      simp only [curvature, h1.1, h1.2, cone, hδs, hδ'] at h2 ⊢
      exact h2)
    (hY _ (hδO s₀)).1 hzc (fun t ht => (hY.norm hO hc hΦ hP hcO hv (hδO s₀) ht).le)
    (fun t ht => (hY.parallel hO hc hΦ hP hcO hv (hδO s₀)).2.1 t ht) (hode s₀) hz
    (by rw [hz0, map_zero])
  refine ⟨z 1, hη.congr_of_eventuallyEq (hδγ.symm.mono fun s hs => by simp only [hs]), ?_⟩
  simp only [cone, hδs, hδ', Real.smoothTransition.one, one_smul, add_sub_cancel] at hcov
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal] at hcov
  exact hcov

/-- **Transport along the cone over a curve.** The curvature is the scalar `-2πi dl`, up to `ε`. The
parallel transport along a curve is compared with the transport along the segments from the apex `c`. -/
theorem cone_transport {O : Set V} (hO : IsOpen O) (hc : Convex ℝ O) {Φ : V → F →L[ℂ] F}
    (hΦ : ContDiffOn ℝ ∞ Φ O) (hP : ∀ x ∈ O, IsStarProjection (Φ x)) {l : V → V →L[ℝ] ℝ}
    (hl : ContDiffOn ℝ ∞ l O) {D : Set V} (hDO : D ⊆ O) (hD : Convex ℝ D) {c : V} (hcD : c ∈ D) {v : F}
    {Y : V → ℝ → F} (hY : IsRadial Φ O c v Y) (hv : Φ c v = v) {ε H R B : ℝ} (hε0 : 0 ≤ ε)
    (hB0 : 0 ≤ B) (hcurv : ∀ x ∈ D, ∀ u w, ‖curvature Φ x u w -
      (-(2 * Real.pi * I) * (extD l x u w : ℝ) : ℂ) • Φ x‖ ≤ ε * ‖u‖ * ‖w‖)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv Real.smoothTransition t‖ ≤ H) (hR : ∀ x ∈ D, ‖x - c‖ ≤ R)
    {γ γ' : ℝ → V} (hγc : ContinuousOn γ (Icc 0 1)) (hγD : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) (S : Finset ℝ)
    (hγ : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ S → ContDiffAt ℝ 2 γ t ∧ HasDerivAt γ (γ' t) t ∧ ‖γ' t‖ ≤ B)
    (hm : AEStronglyMeasurable γ' volume) {ψ : ℝ → F} (hψ : IsParallel (fun t => Φ (γ t)) ψ) {w : ℂ}
    (hw : ‖w‖ = 1) :
    ‖ψ 1 - (w * exp (2 * Real.pi * I * ((∫ t in (0 : ℝ)..1, l (γ t) (γ' t)) -
        BraidForm.seg l c (γ 1) : ℝ))) • Y (γ 1) 1‖ ≤
      ‖ψ 0 - (w * exp (2 * Real.pi * I * (-BraidForm.seg l c (γ 0) : ℝ))) • Y (γ 0) 1‖ +
        ε * B * (H * R) * ‖v‖ := by
  classical
  have hcO := hDO hcD
  have hγO : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ O := fun t ht => hDO (hγD t ht)
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 (by simp))
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR c hcD)
  have hl1 : ContDiffOn ℝ 1 l O := hl.of_le (by simp)
  have huI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hseg : ∀ x ∈ O, ∀ t ∈ Icc (0 : ℝ) 1, c + t • (x - c) ∈ O := fun x hx t ht =>
    hc.add_smul_sub_mem hcO hx ht
  have hint : IntervalIntegrable (fun t => l (γ t) (γ' t)) volume 0 1 :=
    BraidForm.intervalIntegrable_form zero_le_one (hl.continuousOn.comp hγc hγO) hm S
      fun t ht htS => (hγ t ht htS).2.2
  obtain ⟨S', hS'⟩ := hψ.2.2
  -- the phase
  set Λ : ℝ → ℝ := fun t => (∫ τ in (0 : ℝ)..t, l (γ τ) (γ' τ)) - BraidForm.seg l c (γ t) with hΛ
  have hΛc : ContinuousOn Λ (Icc 0 1) := by
    refine ContinuousOn.sub ?_ fun t ht => ?_
    · rw [← huI]
      exact intervalIntegral.continuousOn_primitive_interval (by rw [huI]; exact
        (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hint)
    · obtain ⟨g, hg, -⟩ := hasFDerivAt_seg_smooth hO hl1 (hseg _ (hγO t ht))
      exact hg.continuousAt.comp_continuousWithinAt (hγc t ht)
  set E : ℝ → ℂ := fun t => w * exp (2 * Real.pi * I * (Λ t : ℝ)) with hE
  have hEn : ∀ t, ‖E t‖ = 1 := fun t => by
    have h1 : (2 * Real.pi * I * (Λ t : ℝ) : ℂ) = ((2 * Real.pi * Λ t : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [hE]
    simp only
    rw [norm_mul, hw, one_mul, h1, norm_exp_ofReal_mul_I]
  have hEc : ContinuousOn E (Icc 0 1) := continuousOn_const.mul
    (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (continuous_ofReal.comp_continuousOn hΛc)))
  have hYc : ContinuousOn (fun t => Y (γ t) 1) (Icc 0 1) :=
    (hY.continuousOn hO hc hΦ hP hcO hv).comp hγc hγO
  have hYP : ∀ x ∈ O, Φ x (Y x 1) = Y x 1 := fun x hx => by
    have h1 := (hY.parallel hO hc hΦ hP hcO hv hx).2.1 1 (by simp)
    simpa using h1
  have key := Transport.norm_growth (ζ := fun t => E t • Y (γ t) 1 - ψ t)
    ((hEc.smul hYc).sub hψ.1) (S ∪ S') (ρ := ε * B * (H * R) * ‖v‖) (by positivity)
    (fun t ht htS => by
      rw [Finset.mem_union, not_or] at htS
      have htI := Ioo_subset_Icc_self ht
      obtain ⟨hγ2, hγd, hγB⟩ := hγ t ht htS.1
      obtain ⟨ψ', hψ1, hψ2⟩ := hS' t ht htS.2
      have hnear : ∀ᶠ s in 𝓝 t, s ∈ Ioo (0 : ℝ) 1 ∧ s ∉ S := by
        have h1 : IsOpen (Ioo (0 : ℝ) 1 \ S) := isOpen_Ioo.sdiff S.finite_toSet.isClosed
        exact h1.mem_nhds ⟨ht, htS.1⟩
      obtain ⟨z, hz, hzb⟩ := hY.hasDerivAt hO hc hΦ hP hcO hv hl hγ2 hγd
        (hnear.mono fun s hs => hγO s (Ioo_subset_Icc_self hs.1)) (ε := ε * B * (H * R)) (by positivity)
        (fun τ hτ => by
          refine (hcurv _ (cone_mem hD hcD (hγD t htI) τ) _ _).trans ?_
          have h1 : ‖Real.smoothTransition τ • γ' t‖ ≤ B := by
            rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg τ)]
            exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one τ)).trans hγB
          have h2 : ‖deriv Real.smoothTransition τ • (γ t - c)‖ ≤ H * R := by
            rw [norm_smul]
            exact mul_le_mul (hH τ hτ) (hR _ (hγD t htI)) (norm_nonneg _) hH0
          gcongr)
      obtain ⟨g, hg, hgv⟩ := hasFDerivAt_seg_smooth hO hl1 (hseg _ (hγO t htI))
      set κ : ℝ := ∫ τ in (0 : ℝ)..1, extD l (c + Real.smoothTransition τ • (γ t - c))
        (Real.smoothTransition τ • γ' t) (deriv Real.smoothTransition τ • (γ t - c)) with hκ
      have hΛd : HasDerivAt Λ (-κ) t := by
        have h1 : HasDerivAt (fun t => ∫ τ in (0 : ℝ)..t, l (γ τ) (γ' τ)) (l (γ t) (γ' t)) t := by
          refine intervalIntegral.integral_hasDerivAt_right
            (hint.mono_set (by rw [huI, uIcc_of_le htI.1]; exact Icc_subset_Icc_right htI.2))
            ⟨Ioc 0 1, Ioc_mem_nhds ht.1 ht.2, by
              have := hint.aestronglyMeasurable
              exact this⟩ ?_
          have h2 : ContinuousAt (fun s => l (γ s) (deriv γ s)) t :=
            ((hl.continuousOn.continuousAt (hO.mem_nhds (hγO t htI))).comp hγd.continuousAt).clm_apply
              ((hγ2.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const)
          exact h2.congr (hnear.mono fun s hs => by simp only [(hγ s hs.1 hs.2).2.1.deriv])
        have h2 : HasDerivAt (fun t => BraidForm.seg l c (γ t)) (g (γ' t)) t :=
          HasFDerivAt.comp_hasDerivAt (l := BraidForm.seg l c) t hg hγd
        have h3 := hgv (γ' t)
        rw [← hκ] at h3
        exact (h1.sub h2).congr_deriv (by linarith)
      have hEd : HasDerivAt E (E t * (-(2 * Real.pi * I) * (κ : ℝ))) t := by
        have h1 : HasDerivAt (fun t => ((Λ t : ℝ) : ℂ)) ((-κ : ℝ) : ℂ) t := hΛd.ofReal_comp
        have h2 := ((h1.const_mul (2 * Real.pi * I : ℂ)).cexp).const_mul w
        exact h2.congr_deriv (by rw [hE]; push_cast; ring)
      have hran : Φ (γ t) (E t • Y (γ t) 1 - ψ t) = E t • Y (γ t) 1 - ψ t := by
        rw [map_sub, map_smul, hYP _ (hγO t htI), hψ.2.1 t htI]
      refine ⟨_, (hEd.smul hz).sub hψ1, ?_⟩
      have hvel : Φ (γ t) (E t • z + (E t * (-(2 * Real.pi * I) * (κ : ℝ))) • Y (γ t) 1 - ψ') =
          E t • (Φ (γ t) z + (-(2 * Real.pi * I) * (κ : ℝ) : ℂ) • Y (γ t) 1) := by
        rw [map_sub, map_add, map_smul, map_smul, hYP _ (hγO t htI), hψ2, sub_zero, smul_add, smul_smul]
      calc |(⟪E t • Y (γ t) 1 - ψ t, E t • z + (E t * (-(2 * Real.pi * I) * (κ : ℝ))) • Y (γ t) 1 -
            ψ'⟫_ℂ).re|
          = |(⟪E t • Y (γ t) 1 - ψ t, E t • (Φ (γ t) z + (-(2 * Real.pi * I) * (κ : ℝ) : ℂ) •
              Y (γ t) 1)⟫_ℂ).re| := by
            rw [← hvel, ← Transport.inner_proj (hP _ (hγO t htI)), hran]
        _ ≤ ‖E t • Y (γ t) 1 - ψ t‖ * ‖E t • (Φ (γ t) z + (-(2 * Real.pi * I) * (κ : ℝ) : ℂ) •
              Y (γ t) 1)‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ ‖E t • Y (γ t) 1 - ψ t‖ * (ε * B * (H * R) * ‖v‖) := by
            rw [norm_smul (E t) (Φ (γ t) z + _), hEn, one_mul]
            exact mul_le_mul_of_nonneg_left hzb (norm_nonneg _)
        _ = _ := mul_comm _ _) 1 (by simp)
  have h1 := (abs_le.1 key).2
  rw [mul_one] at h1
  have h0 : E 0 = w * exp (2 * Real.pi * I * (-BraidForm.seg l c (γ 0) : ℝ)) := by
    simp [hE, hΛ]
  simp only [h0] at h1
  rw [norm_sub_rev (ψ 1), norm_sub_rev (ψ 0)]
  change ‖E 1 • Y (γ 1) 1 - ψ 1‖ ≤ _
  linarith

end Cone

/-! ### Transport along a braid -/

section Along

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Parallel transport exists along a curve with finitely many corners. -/
theorem exists_transport {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {O : Set V} (hO : IsOpen O)
    {Φ : V → F →L[ℂ] F} (hΦ : ContDiffOn ℝ ∞ Φ O) (hP : ∀ x ∈ O, IsStarProjection (Φ x)) {B : ℝ}
    {γ γ' : ℝ → V} (hγc : ContinuousOn γ (Icc 0 1)) (hγO : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ O) (S : Finset ℝ)
    (hγ : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ S → ContDiffAt ℝ 2 γ t ∧ HasDerivAt γ (γ' t) t ∧ ‖γ' t‖ ≤ B) {ψ₀ : F}
    (h₀ : Φ (γ 0) ψ₀ = ψ₀) : ∃ ψ, IsParallel (fun t => Φ (γ t)) ψ ∧ ψ 0 = ψ₀ := by
  classical
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    ((hΦ.continuousOn_fderiv_of_isOpen hO (by simp)).comp hγc hγO)
  refine exists_parallel (Z := S ∪ {0, 1}) (B := M * B) (fun t ht => hP _ (hγO t ht))
    (hΦ.continuousOn.comp hγc hγO) (fun t ht htZ => ?_) h₀
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at htZ
  obtain ⟨h1, h2, h3⟩ := hγ t ⟨lt_of_le_of_ne ht.1 (Ne.symm htZ.2.1), lt_of_le_of_ne ht.2 htZ.2.2⟩ htZ.1
  have h4 : ContDiffAt ℝ ∞ Φ (γ t) := hΦ.contDiffAt (hO.mem_nhds (hγO t ht))
  refine ⟨(h4.of_le (by simp)).comp t (h1.of_le (by norm_num)), ?_⟩
  have h5 : HasDerivAt (fun t => Φ (γ t)) (fderiv ℝ Φ (γ t) (γ' t)) t :=
    HasFDerivAt.comp_hasDerivAt (l := Φ) t (h4.differentiableAt (by simp)).hasFDerivAt h2
  rw [h5.deriv]
  exact (fderiv ℝ Φ (γ t)).le_of_opNorm_le_of_le (hM t ht) h3

/-- The closed polydisc of radius `ρ`. -/
def closedPoly (n : ℕ) (ρ : ℝ) : Set (Fin n → ℂ) := {x | ∀ i, ‖x i‖ ≤ ρ}

theorem closedPoly_eq (n : ℕ) (ρ : ℝ) : closedPoly n ρ = univ.pi fun _ => Metric.closedBall 0 ρ := by
  ext x
  simp [closedPoly, Set.mem_pi]

theorem convex_closedPoly (n : ℕ) (ρ : ℝ) : Convex ℝ (closedPoly n ρ) := by
  rw [closedPoly_eq]
  exact convex_pi fun _ _ => convex_closedBall _ _

theorem closedPoly_subset {n : ℕ} {ρ : ℝ} (hρ : ρ < 1) : closedPoly n ρ ⊆ polydisc n := fun x hx i _ => by
  rw [mem_ball_zero_iff]
  exact (hx i).trans_lt hρ

/-- Every permutation is a product of transpositions. -/
theorem exists_swaps {n : ℕ} (σ : Equiv.Perm (Fin n)) : ∃ L : List (Fin n × Fin n),
    σ = (L.map fun p => Equiv.swap p.1 p.2).prod := by
  refine Equiv.Perm.swap_induction_on σ ⟨[], rfl⟩ fun f x y _ ⟨L, hL⟩ => ⟨(x, y) :: L, ?_⟩
  rw [List.map_cons, List.prod_cons, ← hL]

variable {n : ℕ} {Φ : (Fin n → ℂ) → F →L[ℂ] F} {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {ρ ε H : ℝ}

/-- The segments from `c` to the points of the orbit of `c` have the transport `exp (2πi ∫ l)`, up to a
multiple of `ε`: the orbit is reached by straight exchanges. -/
theorem orbit_transport (hΦ : ContDiffOn ℝ ∞ Φ (polydisc n))
    (hP : ∀ x ∈ polydisc n, IsStarProjection (Φ x))
    (hσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ), Φ (x ∘ σ) = Φ x)
    (hl : ContDiffOn ℝ ∞ l (polydisc n)) (hls : SymmForm l) (hρ : ρ < 1) (hε0 : 0 ≤ ε)
    (hcurv : ∀ x ∈ closedPoly n ρ, ∀ u w, ‖curvature Φ x u w -
      (-(2 * Real.pi * I) * (extD l x u w : ℝ) : ℂ) • Φ x‖ ≤ ε * ‖u‖ * ‖w‖)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv Real.smoothTransition t‖ ≤ H) {c : Fin n → ℂ}
    (hc : c ∈ closedPoly n ρ) {v : F} (hv : Φ c v = v) {Y : (Fin n → ℂ) → ℝ → F}
    (hY : IsRadial Φ (polydisc n) c v Y) (L : List (Fin n × Fin n)) :
    ‖v - exp (2 * Real.pi * I * (-BraidForm.seg l c (c ∘ (L.map fun p => Equiv.swap p.1 p.2).prod) : ℝ)) •
      Y (c ∘ (L.map fun p => Equiv.swap p.1 p.2).prod) 1‖ ≤ L.length * (ε * 2 * (H * 2) * ‖v‖) := by
  have hO := isOpen_polydisc n
  have hco := convex_polydisc n
  have hDO := closedPoly_subset (n := n) hρ
  have hcO := hDO hc
  have hdiam : ∀ x ∈ closedPoly n ρ, ∀ y ∈ closedPoly n ρ, ‖x - y‖ ≤ 2 := fun x hx y hy =>
    (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
      have h1 := norm_sub_le (x i) (y i)
      have h2 := hx i
      have h3 := hy i
      rw [Pi.sub_apply]
      linarith
  induction L using List.reverseRecOn with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Equiv.Perm.coe_one, Function.comp_id, BraidForm.seg_self,
      neg_zero, ofReal_zero, mul_zero, exp_zero, one_smul, List.length_nil, Nat.cast_zero, zero_mul]
    have h1 := hY.parallel hO hco hΦ hP hcO hv hcO
    have h2 : IsParallel (fun t => Φ (c + Real.smoothTransition t • (c - c))) fun _ => v := by
      simp only [sub_self, smul_zero, add_zero]
      exact ⟨continuousOn_const, fun _ _ => hv, ∅, fun t _ _ => ⟨0, hasDerivAt_const t v, map_zero _⟩⟩
    have h3 := (h2.sub h1 1).norm_eq (fun t _ => hP _ (cone_mem hco hcO hcO t)) 1 (by simp)
    rw [(hY c hcO).2.1] at h3
    simpa using h3.le
  | append_singleton L p ih =>
    set π := (L.map fun p => Equiv.swap p.1 p.2).prod with hπ
    have h0 : c ∘ ((L ++ [p]).map fun p => Equiv.swap p.1 p.2).prod = (c ∘ π) ∘ Equiv.swap p.1 p.2 := by
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ← hπ]
      rfl
    rw [h0]
    set y := c ∘ π with hy
    have hyD : y ∈ closedPoly n ρ := fun i => hc (π i)
    have hyD' : y ∘ Equiv.swap p.1 p.2 ∈ closedPoly n ρ := fun i => hyD (Equiv.swap p.1 p.2 i)
    set γ : ℝ → Fin n → ℂ := fun t => y + (t : ℂ) • (y ∘ Equiv.swap p.1 p.2 - y) with hγdef
    have hγr : ∀ t, γ t = y + t • (y ∘ Equiv.swap p.1 p.2 - y) := fun t => by
      rw [hγdef]
      simp only [Complex.coe_smul]
    have hγs : ContDiff ℝ 2 γ := by
      have : γ = fun t => y + t • (y ∘ Equiv.swap p.1 p.2 - y) := funext hγr
      rw [this]
      fun_prop
    have hγd : ∀ t, HasDerivAt γ (y ∘ Equiv.swap p.1 p.2 - y) t := fun t => by
      have : γ = fun t => y + t • (y ∘ Equiv.swap p.1 p.2 - y) := funext hγr
      rw [this]
      simpa using ((hasDerivAt_id t).smul_const (y ∘ Equiv.swap p.1 p.2 - y)).const_add y
    have hγD : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedPoly n ρ := fun t ht => by
      rw [hγr]
      exact (convex_closedPoly n ρ).add_smul_sub_mem hyD hyD' ht
    have hγ0 : γ 0 = y := by simp [hγdef]
    have hγ1 : γ 1 = y ∘ Equiv.swap p.1 p.2 := by simp [hγdef]
    have hcond : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ (∅ : Finset ℝ) → ContDiffAt ℝ 2 γ t ∧
        HasDerivAt γ ((fun _ => y ∘ Equiv.swap p.1 p.2 - y) t) t ∧
        ‖(fun _ : ℝ => y ∘ Equiv.swap p.1 p.2 - y) t‖ ≤ 2 := fun t _ _ =>
      ⟨hγs.contDiffAt, hγd t, hdiam _ hyD' _ hyD⟩
    have hyv : Φ (γ 0) v = v := by rw [hγ0, hy, hσ, hv]
    obtain ⟨ψ, hψ, hψ0⟩ := exists_transport hO hΦ hP hγs.continuous.continuousOn
      (fun t ht => hDO (hγD t ht)) ∅ hcond hyv
    have h1 := cone_transport hO hco hΦ hP hl hDO (convex_closedPoly n ρ) hc hY hv hε0 (by norm_num) hcurv hH
      (fun x hx => hdiam x hx c hc) hγs.continuous.continuousOn hγD ∅ hcond aestronglyMeasurable_const hψ
      (w := 1) norm_one
    have h2 : ψ 1 = v := by
      rw [← hψ0]
      exact exchange_parallel hP hσ (hDO hyD) p.1 p.2 hψ
    have h3 : ∫ t in (0 : ℝ)..1, l (γ t) (y ∘ Equiv.swap p.1 p.2 - y) = 0 :=
      exchange_integral hls y p.1 p.2
    rw [h2, hψ0, h3, hγ0, hγ1, one_mul, one_mul, zero_sub] at h1
    refine h1.trans ?_
    rw [List.length_append, List.length_singleton]
    rw [Nat.cast_add, Nat.cast_one]
    linarith

omit [CompleteSpace F] in
/-- The curvature is `-2πi` times the normalized curvature. -/
theorem curvature_eq_chern {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Φ : V → F →L[ℂ] F)
    (x u v : V) : curvature Φ x u v = (-(2 * Real.pi * I) : ℂ) • chern Φ x u v := by
  rw [chern, smul_smul]
  have h : (-(2 * Real.pi * I) * (I / (2 * Real.pi)) : ℂ) = 1 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    rw [I_sq]
    ring
  rw [h, one_smul]

omit [CompleteSpace F] in
/-- A bound for unit vectors gives a bound for all vectors. -/
theorem curvature_scale {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : V → F →L[ℂ] F}
    {l : V → V →L[ℝ] ℝ} {x : V} {ε : ℝ} (h : ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ‖chern Φ x u v - (extD l x u v : ℂ) • Φ x‖ ≤ ε) (u v : V) :
    ‖curvature Φ x u v - (-(2 * Real.pi * I) * (extD l x u v : ℝ) : ℂ) • Φ x‖ ≤
      2 * Real.pi * ε * ‖u‖ * ‖v‖ := by
  have h1 : ∀ u v, curvature Φ x u v - (-(2 * Real.pi * I) * (extD l x u v : ℝ) : ℂ) • Φ x =
      (-(2 * Real.pi * I) : ℂ) • (chern Φ x u v - (extD l x u v : ℂ) • Φ x) := fun u v => by
    rw [curvature_eq_chern, smul_sub, smul_smul]
  have hπ : ‖(-(2 * Real.pi * I) : ℂ)‖ = 2 * Real.pi := by
    rw [norm_neg, norm_mul, norm_I, mul_one, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    simp
  have h2 : ∀ (r r' : ℝ) (u v : V), curvature Φ x (r • u) (r' • v) -
      (-(2 * Real.pi * I) * (extD l x (r • u) (r' • v) : ℝ) : ℂ) • Φ x =
      (r * r') • (curvature Φ x u v - (-(2 * Real.pi * I) * (extD l x u v : ℝ) : ℂ) • Φ x) := by
    intro r r' u v
    have h3 : curvature Φ x (r • u) (r' • v) = (r * r') • curvature Φ x u v := by
      simp only [curvature, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, mul_sub,
        sub_mul, mul_comm r' r]
    rw [h3, BraidForm.extD_smul, smul_sub, ← Complex.coe_smul (r * r') ((_ : ℂ) • Φ x), smul_smul]
    congr 2
    push_cast
    ring
  rcases eq_or_ne u 0 with rfl | hu
  · have := h2 0 1 0 v
    rw [zero_smul, one_smul, zero_mul, zero_smul] at this
    rw [this]
    simp
  rcases eq_or_ne v 0 with rfl | hv
  · have := h2 1 0 u 0
    rw [zero_smul, one_smul, mul_zero, zero_smul] at this
    rw [this]
    simp
  have hu' := norm_pos_iff.2 hu
  have hv' := norm_pos_iff.2 hv
  have h4 := h (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu'.ne'])
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne'])
  have h5 := h2 ‖u‖ ‖v‖ (‖u‖⁻¹ • u) (‖v‖⁻¹ • v)
  rw [smul_smul, smul_smul, mul_inv_cancel₀ hu'.ne', mul_inv_cancel₀ hv'.ne', one_smul, one_smul] at h5
  rw [h5, h1, norm_smul, norm_smul, hπ, Real.norm_of_nonneg (by positivity)]
  have h6 : 0 ≤ ‖u‖ * ‖v‖ * (2 * Real.pi) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 h6]

end Along

/-! ### Traces of the curvature are real -/

section Real

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem trOn_eq (G : Submodule ℂ F) [G.HasOrthogonalProjection] (A : F →L[ℂ] F) :
    trOn G A = trP G.starProjection A := by
  have h : LinearMap.range (G.starProjection : F →ₗ[ℂ] F) = G := Submodule.range_starProjection G
  rw [trOn, trP, ← LinearMap.trace_conj' _ (LinearEquiv.ofEq G _ h.symm)]
  congr 1
  ext y
  have hy : (y : F) ∈ G := h.le y.2
  have h1 : G.starProjection (y : F) = y := Submodule.starProjection_eq_self_iff.2 hy
  change G.starProjection (A (y : F)) = G.starProjection (A (G.starProjection (y : F)))
  rw [h1]

theorem trP_im {P A : F →L[ℂ] F} (hf : FiniteDimensional ℂ (LinearMap.range (P : F →ₗ[ℂ] F)))
    (hP : IsStarProjection P) (hA : IsSelfAdjoint A) : (trP P A).im = 0 := by
  have hs : ∀ {T : F →L[ℂ] F}, IsSelfAdjoint T → ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := fun hT x y => by
    conv_lhs => rw [← hT.star_eq]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  rw [trP, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ _), Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  set b := stdOrthonormalBasis ℂ (LinearMap.range (P : F →ₗ[ℂ] F)) i
  have h1 : ⟪b, ((P * A * P : F →L[ℂ] F) : F →ₗ[ℂ] F).restrict (p := LinearMap.range (P : F →ₗ[ℂ] F))
      (q := LinearMap.range (P : F →ₗ[ℂ] F)) (fun _ _ => ⟨_, rfl⟩) b⟫_ℂ =
      ⟪P (b : F), A (P (b : F))⟫_ℂ := by
    rw [hs hP.isSelfAdjoint]
    rfl
  rw [h1]
  have h2 := inner_conj_symm (𝕜 := ℂ) (P (b : F)) (A (P (b : F)))
  rw [hs hA] at h2
  exact Complex.conj_eq_iff_im.1 h2

/-- The normalized curvature is self-adjoint. -/
theorem chern_selfAdjoint {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : V → F →L[ℂ] F}
    {x : V} (hd : DifferentiableAt ℝ Φ x) (hP : ∀ᶠ y in 𝓝 x, IsStarProjection (Φ y)) (u v : V) :
    IsSelfAdjoint (chern Φ x u v) := by
  have h1 : ∀ u, star (fderiv ℝ Φ x u) = fderiv ℝ Φ x u := by
    intro u
    have h2 : HasDerivAt (fun t : ℝ => Φ (x + t • u)) (fderiv ℝ Φ x u) 0 := by
      have h3 : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
      have h4 : HasFDerivAt Φ (fderiv ℝ Φ x) (x + (0 : ℝ) • u) := by simpa using hd.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (l := Φ) 0 h4 h3
    have h5 : (fun t : ℝ => star (Φ (x + t • u))) =ᶠ[𝓝 0] fun t : ℝ => Φ (x + t • u) := by
      have h6 : Filter.Tendsto (fun t : ℝ => x + t • u) (𝓝 0) (𝓝 x) := by
        have : Continuous fun t : ℝ => x + t • u := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [h6.eventually hP] with t ht using ht.isSelfAdjoint.star_eq
    exact (h2.star.congr_of_eventuallyEq h5.symm).unique h2
  have hc : star (I / (2 * Real.pi) : ℂ) = -(I / (2 * Real.pi)) := by
    rw [star_def, map_div₀, conj_I, map_mul, conj_ofReal, map_ofNat]
    ring
  rw [IsSelfAdjoint, chern, curvature, star_smul, hc, star_mul, star_mul, star_sub, star_mul, star_mul,
    h1, h1, hP.self_of_nhds.isSelfAdjoint.star_eq, neg_smul, ← smul_neg]
  congr 1
  noncomm_ring

/-- The trace of the normalized curvature is real. -/
theorem traceForm_coe {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : V → F →L[ℂ] F}
    {x : V} (hf : FiniteDimensional ℂ (LinearMap.range (Φ x : F →ₗ[ℂ] F)))
    (hd : DifferentiableAt ℝ Φ x) (hP : ∀ᶠ y in 𝓝 x, IsStarProjection (Φ y)) (r : ℕ) (u v : V) :
    (traceForm Φ r x u v : ℂ) = trP (Φ x) (chern Φ x u v) / r := by
  have h2 := trP_im hf hP.self_of_nhds (chern_selfAdjoint hd hP u v)
  rw [traceForm_eq]
  push_cast
  congr 1
  exact Complex.ext (by simp) (by simp [h2])

/-- If the curvature is a scalar up to `ε`, so is the normalized curvature, with the trace form as the
scalar. -/
theorem chern_scalar {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : V → F →L[ℂ] F}
    {x : V} (hf : FiniteDimensional ℂ (LinearMap.range (Φ x : F →ₗ[ℂ] F)))
    (hd : DifferentiableAt ℝ Φ x) (hP : ∀ᶠ y in 𝓝 x, IsStarProjection (Φ y)) {r : ℕ} {ε : ℝ} {u v : V}
    (h : ‖curvature Φ x u v - (trP (Φ x) (curvature Φ x u v) / r) • Φ x‖ ≤ ε) :
    ‖chern Φ x u v - (traceForm Φ r x u v : ℂ) • Φ x‖ ≤ ε := by
  have h1 := traceForm_coe hf hd hP r u v
  have h3 : chern Φ x u v - (traceForm Φ r x u v : ℂ) • Φ x =
      (I / (2 * Real.pi) : ℂ) • (curvature Φ x u v - (trP (Φ x) (curvature Φ x u v) / r) • Φ x) := by
    rw [h1, chern, trP_smul, smul_sub, smul_smul, mul_div_assoc]
  have h4 : ‖(I / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_I, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le, div_le_one (by simp [Real.pi_pos])]
    have := Real.pi_gt_three
    simp
    linarith
  rw [h3, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h4).trans h

/-- If the normalized curvature is small and a scalar, the scalar is small. -/
theorem scalar_small {P A : F →L[ℂ] F} (hP : IsStarProjection P) (h0 : P ≠ 0) {τ : ℝ} {ε ε' : ℝ}
    (h : ‖A - (τ : ℂ) • P‖ ≤ ε) (h' : ‖A‖ ≤ ε') : |τ| ≤ ε + ε' := by
  obtain ⟨y, hy⟩ : ∃ y, P y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h0 (ContinuousLinearMap.ext hcon)
  have h1 : P (P y) = P y := Transport.proj_proj hP y
  have h2 : ‖(τ : ℂ) • P‖ ≤ ε + ε' := by
    calc ‖(τ : ℂ) • P‖ = ‖A - (A - (τ : ℂ) • P)‖ := by rw [sub_sub_cancel]
      _ ≤ ε' + ε := (norm_sub_le _ _).trans (add_le_add h' h)
      _ = _ := add_comm _ _
  have h3 := ((τ : ℂ) • P).le_of_opNorm_le h2 (P y)
  rw [smul_apply, h1, norm_smul, norm_real, Real.norm_eq_abs] at h3
  exact le_of_mul_le_mul_right h3 (norm_pos_iff.2 hy)

theorem extD_real_lin (l : ℂ → ℂ →L[ℝ] ℝ) (z u v : ℂ) :
    extD l z u v = (u.re * v.im - u.im * v.re) * extD l z 1 I := by
  have h : ∀ u : ℂ, u = u.re • (1 : ℂ) + u.im • I := fun u => by
    apply Complex.ext <;> simp
  conv_lhs => rw [h u, h v]
  simp only [extD, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

end Real

/-! ### Small discs in a chart, and finite covers -/

section Discs

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The disc with centre `z₀` and radius `t` in a chart, as a chart onto the unit disc. -/
theorem exists_smallChart {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {z₀ : ℂ} {t : ℝ} (ht : 0 < t)
    (h : Metric.ball z₀ t ⊆ χ.target) : ∃ χ' : OpenPartialHomeomorph X ℂ, HolChart χ' ∧
      χ'.target = Metric.ball 0 1 ∧ (∀ ζ, χ'.symm ζ = χ.symm (z₀ + t * ζ)) ∧
      ∀ q ∈ χ'.source, ∃ w ∈ Metric.ball z₀ t, q = χ.symm w := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  set U : Set X := χ.symm '' Metric.ball z₀ t with hU
  have hUo : IsOpen U := χ.symm.isOpen_image_of_subset_source Metric.isOpen_ball h
  have h1 : HolChart (χ.transHomeomorph (affineHomeo z₀ t ht)) :=
    hχ.transHomeomorph _ (by
        change ContDiff ℂ ω fun z : ℂ => (t : ℂ)⁻¹ * (z - z₀)
        fun_prop) (by
        change ContDiff ℂ ω fun w : ℂ => (t : ℂ) * w + z₀
        fun_prop)
  have hsymm : ∀ ζ, ((χ.transHomeomorph (affineHomeo z₀ t ht)).restr U).symm ζ = χ.symm (z₀ + t * ζ) := by
    intro ζ
    change χ.symm (t * ζ + z₀) = _
    rw [add_comm]
  have hmem : ∀ ζ : ℂ, z₀ + t * ζ ∈ Metric.ball z₀ t ↔ ζ ∈ Metric.ball (0 : ℂ) 1 := by
    intro ζ
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
      Real.norm_of_nonneg ht.le, mem_ball_zero_iff]
    constructor
    · intro h; by_contra hcon; push Not at hcon; nlinarith
    · intro h; nlinarith
  refine ⟨(χ.transHomeomorph (affineHomeo z₀ t ht)).restr U, PointLine.holChart_restr h1 hUo, ?_, hsymm, ?_⟩
  · ext ζ
    rw [← hmem, OpenPartialHomeomorph.restr_target, hUo.interior_eq]
    have h2 : ζ ∈ (χ.transHomeomorph (affineHomeo z₀ t ht)).target ↔ z₀ + t * ζ ∈ χ.target := by
      change t * ζ + z₀ ∈ χ.target ↔ _
      rw [add_comm]
    have h3 : (χ.transHomeomorph (affineHomeo z₀ t ht)).symm ζ = χ.symm (z₀ + t * ζ) := hsymm ζ
    rw [mem_inter_iff, mem_preimage, h2, h3]
    constructor
    · rintro ⟨h4, w, hw, hw'⟩
      rwa [← χ.symm.injOn (h hw) h4 hw']
    · exact fun h4 => ⟨h h4, z₀ + t * ζ, h4, rfl⟩
  · intro q hq
    rw [OpenPartialHomeomorph.restr_source, hUo.interior_eq] at hq
    obtain ⟨w, hw, hw'⟩ := hq.2
    exact ⟨w, hw, hw'.symm⟩

/-- A compact surface is covered by finitely many compact sets in charts. -/
theorem exists_compact_cover [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] : ∃ (Q : Type) (_ : Fintype Q)
    (ch : Q → OpenPartialHomeomorph X ℂ) (K : Q → Set ℂ), (∀ q, HolChart (ch q)) ∧
      (∀ q, IsCompact (K q)) ∧ (∀ q, K q ⊆ (ch q).target) ∧ ∀ p : X, ∃ q, ∃ z ∈ K q, (ch q).symm z = p := by
  have h : ∀ p : X, ∃ K : Set ℂ, IsCompact K ∧ K ⊆ (chartAt ℂ p).target ∧
      (chartAt ℂ p).symm '' K ∈ 𝓝 p := by
    intro p
    have h1 : (chartAt ℂ p).target ∈ 𝓝 (chartAt ℂ p p) :=
      (chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)
    obtain ⟨r, hr, hrb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
    refine ⟨Metric.closedBall (chartAt ℂ p p) r, isCompact_closedBall _ _, hrb, ?_⟩
    have h2 := (chartAt ℂ p).symm.image_mem_nhds (x := chartAt ℂ p p) (mem_chart_target ℂ p)
      (Metric.closedBall_mem_nhds _ hr)
    rwa [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)] at h2
  choose K hK hKt hKn using h
  obtain ⟨T, hT⟩ := CompactSpace.elim_nhds_subcover (fun p => (chartAt ℂ p).symm '' K p) hKn
  refine ⟨T, inferInstance, fun q => chartAt ℂ (q : X), fun q => K q,
    fun q => IsManifold.chart_mem_maximalAtlas (q : X), fun q => hK q, fun q => hKt q, fun p => ?_⟩
  have h3 : p ∈ ⋃ x ∈ T, (chartAt ℂ x).symm '' K x := hT ▸ mem_univ p
  simp only [mem_iUnion] at h3
  obtain ⟨x, hx, z, hz, hzp⟩ := h3
  exact ⟨⟨x, hx⟩, z, hz, hzp⟩

/-- Finitely many constants have a common bound. -/
theorem finite_const {ι : Type} [Finite ι] {q : ι → ℝ → ℝ → Prop} (h : ∀ i, ∃ C L₀, q i C L₀)
    (hmono : ∀ i C C' L L', C ≤ C' → L ≤ L' → q i C L → q i C' L') : ∃ C L₀, 0 ≤ C ∧ ∀ i, q i C L₀ := by
  choose C L hq using h
  obtain ⟨C', hC'⟩ := (finite_range C).bddAbove
  obtain ⟨L', hL'⟩ := (finite_range L).bddAbove
  exact ⟨max C' 0, L', le_max_right _ _, fun i => hmono i _ _ _ _
    ((hC' ⟨i, rfl⟩).trans (le_max_left _ _)) (hL' ⟨i, rfl⟩) (hq i)⟩

/-- Finitely many small discs with centres in a disc cover the disc. -/
theorem exists_centers (ρ : ℝ) {t : ℝ} (ht : 0 < t) : ∃ T : Finset ℂ, (∀ z ∈ T, ‖z‖ ≤ ρ) ∧
    ∀ y : ℂ, ‖y‖ ≤ ρ → ∃ z ∈ T, ‖y - z‖ < t := by
  obtain ⟨T, hT, hf, hc⟩ := (isCompact_closedBall (0 : ℂ) ρ).finite_cover_balls ht
  refine ⟨hf.toFinset, fun z hz => ?_, fun y hy => ?_⟩
  · simpa using hT (hf.mem_toFinset.1 hz)
  · have h1 := hc (mem_closedBall_zero_iff.2 hy)
    simp only [mem_iUnion] at h1
    obtain ⟨z, hz, hyz⟩ := h1
    exact ⟨z, hf.mem_toFinset.2 hz, by rwa [Metric.mem_ball, dist_eq_norm] at hyz⟩

/-- Every divisor is the divisor of a list of points. -/
theorem exists_divisor {Y : Type} (D : Y →₀ ℕ) : ∃ y : Fin D.degree → Y, divisor y = D := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨fun i => absurd i.2 (by simp), by simp [divisor]⟩
  | add D D' h h' =>
    obtain ⟨y, hy⟩ := h
    obtain ⟨y', hy'⟩ := h'
    have hd : (D + D').degree = D.degree + D'.degree := map_add _ _ _
    refine ⟨fun i => Fin.append y y' (Fin.cast hd i), ?_⟩
    calc divisor (fun i => Fin.append y y' (Fin.cast hd i)) = divisor (Fin.append y y') := by
          rw [divisor, divisor]
          exact Fintype.sum_equiv (finCongr hd) _ _ fun i => rfl
      _ = D + D' := by
          rw [divisor, Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right]
          exact congrArg₂ (· + ·) hy hy'
  | single a m =>
    have hd : (Finsupp.single a m).degree = m := Finsupp.degree_single a m
    refine ⟨fun _ => a, ?_⟩
    rw [divisor, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hd, Finsupp.smul_single_one]

end Discs

/-! ### Stokes on a disc -/

section Stokes

/-- The integral over a disc in polar coordinates. -/
theorem integral_ball_polar {G : ℂ → ℝ} (hG : Continuous G) (z₀ : ℂ) {s : ℝ} (hs : 0 < s) :
    ∫ z in Metric.ball z₀ s, G z = ∫ τ in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      2 * Real.pi * s ^ 2 * τ * G (z₀ + (τ * s : ℝ) * exp (2 * Real.pi * I * t)) := by
  set u : ℂ → ℝ := fun z => G (z₀ + z) with hu
  have huc : Continuous u := hG.comp (continuous_const.add continuous_id)
  have hshift : ∫ z in Metric.ball z₀ s, G z = ∫ z in Metric.ball (0 : ℂ) s, u z := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_indicator Metric.isOpen_ball.measurableSet, ← integral_add_right_eq_self _ z₀]
    congr 1; funext z
    simp only [indicator, Metric.mem_ball, dist_eq_norm, hu, sub_zero, add_comm z, add_sub_cancel_left]
  rw [hshift, ← integral_indicator Metric.isOpen_ball.measurableSet, ← Complex.integral_comp_polarCoord_symm]
  set g : ℝ × ℝ → ℝ := fun p => p.1 • (Metric.ball (0 : ℂ) s).indicator u (Complex.polarCoord.symm p) with hg
  have hset : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := polarCoord_target
  have hsub : Ioo (0 : ℝ) s ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rw [hset]; exact prod_mono Ioo_subset_Ioi_self subset_rfl
  have hg2 : ∀ p ∈ polarCoord.target \ (Ioo (0 : ℝ) s ×ˢ Ioo (-Real.pi) Real.pi), g p = 0 := by
    rintro ⟨r, θ⟩ ⟨h1, h2⟩
    rw [hset] at h1
    have hr : 0 < r := h1.1
    have hrR : s ≤ r := by
      by_contra hlt
      exact h2 ⟨⟨hr, not_le.1 hlt⟩, h1.2⟩
    have hnm : Complex.polarCoord.symm (r, θ) ∉ Metric.ball (0 : ℂ) s := by
      rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr]; exact not_lt.2 hrR
    simp only [hg, indicator_of_notMem hnm, smul_zero]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero polarCoord.open_target.measurableSet hsub hg2]
  have hgc : EqOn g (fun p => p.1 * u (p.1 * exp (p.2 * I))) (Ioo (0 : ℝ) s ×ˢ Ioo (-Real.pi) Real.pi) := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    have hm : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) s := by
      rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr.1]; exact hr.2
    have h3 : Complex.polarCoord.symm (r, θ) = r * exp (θ * I) := by
      rw [Complex.polarCoord_symm_apply, exp_mul_I, ofReal_cos, ofReal_sin]
    simp only [hg]
    rw [indicator_of_mem hm, h3, smul_eq_mul]
  have hcont : Continuous (fun p : ℝ × ℝ => p.1 * u (p.1 * exp (p.2 * I))) :=
    continuous_fst.mul (huc.comp (by fun_prop))
  have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 * u (p.1 * exp (p.2 * I)))
      (Ioo (0 : ℝ) s ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hgc,
    Measure.volume_eq_prod, setIntegral_prod _ hint]
  have hin : ∀ r : ℝ, ∫ θ in Ioo (-Real.pi) Real.pi, r * u (r * exp (θ * I)) =
      ∫ t in (0 : ℝ)..1, 2 * Real.pi * r * u (r * exp (2 * Real.pi * I * t)) := by
    intro r
    set f : ℝ → ℝ := fun θ => r * u (r * exp (θ * I)) with hf
    have hper : Function.Periodic f (2 * Real.pi) := fun θ => by
      have h0 : exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = exp (θ * I) := by
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      simp only [hf, h0]
    have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
    have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [h2, zero_add] at h1
    have h3 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f
      (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    rw [mul_zero, mul_one, smul_eq_mul] at h3
    have h4 : ∫ θ in Ioo (-Real.pi) Real.pi, f θ = ∫ θ in (-Real.pi)..Real.pi, f θ := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
    rw [h4, h1, ← mul_inv_cancel_left₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ), ← h3, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hf]
    have h5 : (((2 * Real.pi * t : ℝ) : ℂ) * I) = 2 * Real.pi * I * t := by push_cast; ring
    rw [h5]
    ring
  simp only [hin]
  set K : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..1, 2 * Real.pi * r * u (r * exp (2 * Real.pi * I * t)) with hK
  have h5 := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1) K hs.ne'
  rw [zero_mul, one_mul, smul_eq_mul] at h5
  have h6 : ∫ r in Ioo (0 : ℝ) s, K r = ∫ r in (0 : ℝ)..s, K r := by
    rw [intervalIntegral.integral_of_le hs.le, integral_Ioc_eq_integral_Ioo]
  rw [h6, ← mul_inv_cancel_left₀ hs.ne' (∫ r in (0 : ℝ)..s, K r), ← h5, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [hK, hu]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

/-- The derivative of the integrals along the segments from `c`. -/
theorem hasFDerivAt_seg_exact {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : V → V →L[ℝ] ℝ}
    {O : Set V} (hO : IsOpen O) (hl : ContDiffOn ℝ 1 l O)
    {c y : V} (hc : ∀ t ∈ Icc (0 : ℝ) 1, c + t • (y - c) ∈ O) :
    ∃ g : V →L[ℝ] ℝ, HasFDerivAt (BraidForm.seg l c) g y ∧ ∀ v, g v - l y v =
      ∫ t in (0 : ℝ)..1, t * extD l (c + t • (y - c)) v (y - c) := by
  refine ⟨_, BraidForm.hasFDerivAt_seg_aux hO hl hc, fun v => ?_⟩
  obtain ⟨U, hU, M, hM, hG⟩ := BraidForm.radG_nhds hO hl hc
  have hGc := hG y (mem_of_mem_nhds hU)
  have huI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  obtain ⟨hyc, hly⟩ := BraidForm.radial_ftc hO hl hc v
  rw [← huI] at hGc hyc
  have hGv : (∫ t in (0 : ℝ)..1, BraidForm.radG l c y t) v = ∫ t in (0 : ℝ)..1, BraidForm.radG l c y t v :=
    ((ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm hGc.intervalIntegrable).symm
  rw [hGv, ← hly, ← intervalIntegral.integral_sub
    (hGc.clm_apply continuousOn_const).intervalIntegrable hyc.intervalIntegrable]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [BraidForm.radG_apply, extD]
  ring

/-- **Stokes on a disc.** -/
theorem stokes_disc {l : ℂ → ℂ →L[ℝ] ℝ} {O : Set ℂ} (hO : IsOpen O) (hl : ContDiffOn ℝ 1 l O) {z₀ : ℂ}
    {s : ℝ} (hs : 0 < s) (hB : Metric.closedBall z₀ s ⊆ O) :
    ∫ t in (0 : ℝ)..1, l (z₀ + s * exp (2 * Real.pi * I * t)) (2 * Real.pi * I * s * exp (2 * Real.pi * I * t)) =
      ∫ ζ in Metric.ball z₀ s, extD l ζ 1 I := by
  -- a continuous extension of the density
  have hfc : ContinuousOn (fun ζ => extD l ζ 1 I) (Metric.closedBall z₀ s) := by
    have h1 := (hl.continuousOn_fderiv_of_isOpen hO le_rfl).mono hB
    exact ((h1.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
      ((h1.clm_apply continuousOn_const).clm_apply continuousOn_const)
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (Metric.isClosed_closedBall (x := z₀) (ε := s))
    ⟨_, hfc.domRestrict⟩
  have hGe : ∀ ζ ∈ Metric.closedBall z₀ s, G ζ = extD l ζ 1 I := fun ζ hζ =>
    congrArg (fun f : C(Metric.closedBall z₀ s, ℝ) => f ⟨ζ, hζ⟩) hG
  rw [← setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ζ hζ =>
    hGe ζ (Metric.ball_subset_closedBall hζ), integral_ball_polar G.continuous z₀ hs]
  set e : ℝ → ℂ := fun t => exp (2 * Real.pi * I * t) with he
  have hec : Continuous e := by fun_prop
  have hen : ∀ t, ‖e t‖ = 1 := BraidForm.exp_turn_norm
  have hpt : ∀ t, ∀ τ ∈ Icc (0 : ℝ) 1, z₀ + τ • (z₀ + s * e t - z₀) ∈ Metric.closedBall z₀ s := by
    intro t τ hτ
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, add_sub_cancel_left, norm_smul, norm_mul, hen, mul_one,
      norm_real, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hτ.1]
    exact mul_le_of_le_one_left hs.le hτ.2
  have hFc : Continuous fun p : ℝ × ℝ => 2 * Real.pi * s ^ 2 * p.2 * G (z₀ + (p.2 * s : ℝ) * e p.1) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => 2 * Real.pi * s ^ 2 * p.2).mul
      (G.continuous.comp (by fun_prop))
  have hswap : ∫ τ in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, 2 * Real.pi * s ^ 2 * τ * G (z₀ + (τ * s : ℝ) * e t) =
      ∫ t in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, 2 * Real.pi * s ^ 2 * τ * G (z₀ + (τ * s : ℝ) * e t) := by
    refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
    rw [uIoc_of_le zero_le_one]
    exact ((hFc.comp continuous_swap).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [hswap]
  have hinner : Continuous fun t => ∫ τ in (0 : ℝ)..1, 2 * Real.pi * s ^ 2 * τ * G (z₀ + (τ * s : ℝ) * e t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t τ => 2 * Real.pi * s ^ 2 * τ * G (z₀ + (τ * s : ℝ) * e t)) hFc 0 1
  have hlc : Continuous fun t => l (z₀ + s * e t) (2 * Real.pi * I * s * e t) := by
    refine (hl.continuousOn.comp_continuous (by fun_prop) fun t => hB ?_).clm_apply (by fun_prop)
    have := hpt t 1 (by simp)
    rwa [one_smul, add_sub_cancel_left] at this
  have hder : ∀ t, HasDerivAt (fun t => BraidForm.seg l z₀ (z₀ + s * e t))
      (l (z₀ + s * e t) (2 * Real.pi * I * s * e t) -
        ∫ τ in (0 : ℝ)..1, 2 * Real.pi * s ^ 2 * τ * G (z₀ + (τ * s : ℝ) * e t)) t := by
    intro t
    obtain ⟨g, hg, hgv⟩ := hasFDerivAt_seg_exact hO hl (c := z₀) (y := z₀ + s * e t)
      fun τ hτ => hB (hpt t τ hτ)
    have h1 : HasDerivAt (fun t : ℝ => z₀ + s * e t) (2 * Real.pi * I * s * e t) t :=
      (((BraidForm.hasDerivAt_exp_turn t).const_mul (s : ℂ)).const_add z₀).congr_deriv (by rw [he]; ring)
    refine (HasFDerivAt.comp_hasDerivAt (l := BraidForm.seg l z₀) t hg h1).congr_deriv ?_
    have h2 := hgv (2 * Real.pi * I * s * e t)
    have h3 : ∫ τ in (0 : ℝ)..1, τ * extD l (z₀ + τ • (z₀ + s * e t - z₀)) (2 * Real.pi * I * s * e t)
        (z₀ + s * e t - z₀) = -∫ τ in (0 : ℝ)..1, 2 * Real.pi * s ^ 2 * τ * G (z₀ + (τ * s : ℝ) * e t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le zero_le_one] at hτ
      have h4 : z₀ + (τ * s : ℝ) * e t = z₀ + τ • (z₀ + s * e t - z₀) := by
        rw [add_sub_cancel_left, real_smul]; push_cast; ring
      rw [h4, hGe _ (hpt t τ hτ), extD_real_lin, add_sub_cancel_left]
      have h5 : (2 * Real.pi * I * s * e t).re * (s * e t).im - (2 * Real.pi * I * s * e t).im * (s * e t).re =
          -(2 * Real.pi * s ^ 2) := by
        have h6 : (e t).re ^ 2 + (e t).im ^ 2 = 1 := by
          have := Complex.sq_norm (e t)
          rw [hen, Complex.normSq_apply] at this
          nlinarith
        have h7 : (2 * Real.pi * I * s * e t : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * (I * e t) := by
          push_cast; ring
        rw [h7, re_ofReal_mul, im_ofReal_mul, re_ofReal_mul, im_ofReal_mul]
        simp only [mul_re, mul_im, I_re, I_im]
        linear_combination (-(2 * Real.pi * s ^ 2)) * h6
      rw [h5]
      ring
    linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) (fun t _ => hder t)
    ((hlc.sub hinner).intervalIntegrable _ _)
  have he1 : e 1 = e 0 := by
    have := BraidForm.exp_turn_add_one 0
    rwa [zero_add] at this
  rw [he1, sub_self, intervalIntegral.integral_sub (hlc.intervalIntegrable _ _)
    (hinner.intervalIntegrable _ _)] at hftc
  linarith

end Stokes

/-! ### Bounds for the curvature of moving pins, uniform in the resting pins -/

section Pins

variable {R : RefSurface} {A : ℝ}

/-- The ground projection for one pin in the chart `χ` and the others at `Z`. -/
def pinFam {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    (M : LineData X) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F) (N : ℕ) (a : closedForms X) (χ : OpenPartialHomeomorph X ℂ) (Z : X →₀ ℕ)
    (ζ : ℂ) : F →L[ℂ] F := M.P W a (Finsupp.single (χ.symm ζ) 1 + Z) N

theorem tr_eq {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    (M : LineData X) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F) (a : closedForms X) (D : X →₀ ℕ) (N : ℕ) (T : F →L[ℂ] F) :
    M.tr W a D N T = trP (M.P W a D N) T := trOn_eq _ _

theorem pinCurv_eq {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    (M : LineData X) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F) (N : ℕ) (a : closedForms X) (r : ℕ) (χ : OpenPartialHomeomorph X ℂ)
    (Z : X →₀ ℕ) (ζ : ℂ) :
    M.pinCurv W N a r χ Z ζ = traceForm (pinFam M W N a χ Z) r ζ 1 I := by
  rw [LineData.pinCurv, tr_eq]
  rfl

theorem isStarProjection_P {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    (M : LineData X) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F) (a : closedForms X) (D : X →₀ ℕ) (N : ℕ) :
    IsStarProjection (M.P W a D N) := isStarProjection_starProjection

/-- The ground projections with `k` pins are smooth in the pins and have the rank `3ᵍ`. -/
structure GoodSys (M : MagLine R A) (N k : ℕ) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (W : FockRep M.Space F) (a : closedForms R.X) : Prop where
  smooth : ∀ (n : ℕ) (χ : Fin n → OpenPartialHomeomorph R.X ℂ), (∀ j, HolChart (χ j)) → ∀ Y : R.X →₀ ℕ,
    n + Y.degree = k → ContDiffOn ℝ ∞ (fun x : Fin n → ℂ =>
      M.P W a (divisor (fun j => (χ j).symm (x j)) + Y) N) (univ.pi fun j => (χ j).target)
  rank : ∀ D : R.X →₀ ℕ, D.degree = k →
    Module.finrank ℂ (LinearMap.range (M.P W a D N : F →ₗ[ℂ] F)) = 3 ^ R.g

theorem exists_goodSys (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ) :
    ∃ L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X), GoodSys M N k W a := by
  obtain ⟨L₁, h1⟩ := plot_smooth F2 R A k
  obtain ⟨L₂, h2⟩ := rankStatement KZ R A k
  refine ⟨max L₁ L₂, fun M hM N hN F _ _ _ W a => ⟨fun n χ hχ Y hY => ?_, fun D hD => ?_⟩⟩
  · have h3 := h1 M ((le_max_left _ _).trans hM) F W N a 0 n (fun i => i.elim0) χ hχ Y hY
    have h4 : ContDiff ℝ ∞ fun x : Fin n → ℂ => ((0 : Fin 0 → ℝ), x) := contDiff_prodMk_right _
    refine (h3.comp h4.contDiffOn fun x hx => ⟨trivial, hx⟩).congr fun x _ => ?_
    simp [LineData.plot]
  · have h3 := h2 M ((le_max_right _ _).trans hM) N hN F W a D hD
    have hfin : FiniteDimensional ℂ (M.ground W a D N) :=
      FiniteDimensional.of_finrank_pos (by rw [h3]; positivity)
    have hcl : (M.ground W a D N).topologicalClosure = M.ground W a D N :=
      (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq
    have h4 : LinearMap.range (M.P W a D N : F →ₗ[ℂ] F) = M.ground W a D N :=
      (Submodule.range_starProjection _).trans hcl
    rw [h4, h3]

variable {M : MagLine R A} {N k : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {W : FockRep M.Space F} {a : closedForms R.X}

theorem GoodSys.finite (h : GoodSys M N k W a) {D : R.X →₀ ℕ} (hD : D.degree = k) :
    FiniteDimensional ℂ (LinearMap.range (M.P W a D N : F →ₗ[ℂ] F)) :=
  FiniteDimensional.of_finrank_pos (by rw [h.rank D hD]; positivity)

theorem GoodSys.ne_zero (h : GoodSys M N k W a) {D : R.X →₀ ℕ} (hD : D.degree = k) : M.P W a D N ≠ 0 := by
  intro h0
  have h1 := h.rank D hD
  have h2 : LinearMap.range (M.P W a D N : F →ₗ[ℂ] F) = ⊥ := by rw [h0]; exact LinearMap.range_zero
  rw [h2, finrank_bot] at h1
  exact absurd h1 (by positivity)

theorem GoodSys.pinFam_smooth (h : GoodSys M N k W a) {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ)
    {Z : R.X →₀ ℕ} (hZ : 1 + Z.degree = k) :
    ContDiffOn ℝ ∞ (pinFam M.toLineData W N a χ Z) χ.target := by
  have h1 := h.smooth 1 (fun _ => χ) (fun _ => hχ) Z hZ
  have h2 : ContDiff ℝ ∞ fun ζ : ℂ => fun _ : Fin 1 => ζ := contDiff_pi.2 fun _ => contDiff_id
  refine (h1.comp h2.contDiffOn fun ζ hζ _ _ => hζ).congr fun ζ _ => ?_
  simp [pinFam, divisor]

theorem GoodSys.disc_smooth (h : GoodSys M N k W a) {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) {n : ℕ} {Y : R.X →₀ ℕ} (hY : n + Y.degree = k) :
    ContDiffOn ℝ ∞ (M.discPlot W N a χ Y (n := n)) (polydisc n) := by
  have h1 := h.smooth n (fun _ => χ) (fun _ => hχ) Y hY
  rw [hdisc] at h1
  exact h1

theorem degree_divisor {Y : Type} {n : ℕ} (y : Fin n → Y) : (divisor y).degree = n := by
  rw [divisor, map_sum]
  simp

theorem curvature_comp {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {Φ : V → F →L[ℂ] F} {f : V' → V} {f' : V' →L[ℝ] V} {p : V'}
    (hΦ : DifferentiableAt ℝ Φ (f p)) (hf : HasFDerivAt f f' p) (u v : V') :
    curvature (fun q => Φ (f q)) p u v = curvature Φ (f p) (f' u) (f' v) := by
  have h : HasFDerivAt (fun q => Φ (f q)) ((fderiv ℝ Φ (f p)).comp f') p := hΦ.hasFDerivAt.comp p hf
  simp only [curvature, h.fderiv, ContinuousLinearMap.comp_apply]

theorem norm_chern_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Φ : V → F →L[ℂ] F)
    (x u v : V) : ‖chern Φ x u v‖ ≤ ‖curvature Φ x u v‖ := by
  have h4 : ‖(I / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_I, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      div_le_one (by simp [Real.pi_pos])]
    have := Real.pi_gt_three
    simp
    linarith
  rw [chern, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) h4

/-- The insertion of resting points, as a linear map. -/
def inclL (n d : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin 0 → ℝ) × (Fin (n + d) → ℂ) :=
  ContinuousLinearMap.prod 0 (ContinuousLinearMap.pi fun j =>
    Fin.addCases (fun i => ContinuousLinearMap.proj i) (fun _ => 0) j)

theorem inclL_apply {n d : ℕ} (u : Fin n → ℂ) : inclL n d u = (0, Fin.append u 0) := by
  refine Prod.ext rfl (funext fun j => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [inclL]
  · simp [inclL]

theorem hasFDerivAt_append {n d : ℕ} (w : Fin d → ℂ) (x : Fin n → ℂ) :
    HasFDerivAt (fun x : Fin n → ℂ => ((0 : Fin 0 → ℝ), Fin.append x w)) (inclL n d) x := by
  have h : (fun x : Fin n → ℂ => ((0 : Fin 0 → ℝ), Fin.append x w)) = fun x =>
      inclL n d x + (0, Fin.append 0 w) := by
    funext x
    rw [inclL_apply]
    refine Prod.ext (by simp) (funext fun j => ?_)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp
  rw [h]
  exact (inclL n d).hasFDerivAt.add_const _

theorem inclL_norm {n d : ℕ} {u : Fin n → ℂ} (hu : ‖u‖ ≤ 1) : ‖inclL n d u‖ ≤ 1 := by
  rw [inclL_apply, Prod.norm_def, norm_zero, max_le_iff]
  refine ⟨zero_le_one, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · change ‖Fin.append u (0 : Fin d → ℂ) (Fin.castAdd d i)‖ ≤ 1
    rw [Fin.append_left]
    exact (norm_le_pi_norm u i).trans hu
  · simp

theorem inclL_single {n d : ℕ} (i : Fin n) (ξ : ℂ) :
    inclL n d (Pi.single i ξ) = (0, Pi.single (Fin.castAdd d i) ξ) := by
  rw [inclL_apply]
  refine Prod.ext rfl (funext fun j => ?_)
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) j
  · simp only [Fin.append_left]
    by_cases h : i' = i
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun h' => h (Fin.castAdd_injective n d h'))]
  · simp only [Fin.append_right, Pi.zero_apply]
    rw [Pi.single_eq_of_ne]
    intro h'
    have := congrArg Fin.val h'
    simp at this
    omega

/-- The curvature of `n` pins in a compact part of the disc, with `d` pins anywhere else: it is a scalar, and
it vanishes for two pins at a distance, up to rapidly small errors. -/
theorem response_disc (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (n d : ℕ)
    (h : Protected R A (n + d)) {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) {ρ s : ℝ} (hρ : ρ < 1) (hs : 0 < s) (m : ℕ) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N (n + d) →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (Y : R.X →₀ ℕ), Y.degree = d →
      ∀ x : Fin n → ℂ, (∀ i, ‖x i‖ ≤ ρ) →
        (∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖chern (M.discPlot W N a χ Y) x u v -
          (traceForm (M.discPlot W N a χ Y) (3 ^ R.g) x u v : ℂ) • M.discPlot W N a χ Y x‖ ≤ C / M.L ^ m) ∧
        ∀ i j, i ≠ j → s ≤ ‖x i - x j‖ → ∀ ξ ξ' : ℂ, ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 →
          |traceForm (M.discPlot W N a χ Y) (3 ^ R.g) x (Pi.single i ξ) (Pi.single j ξ')| ≤ C / M.L ^ m := by
  obtain ⟨Q, hQ, ch, K, hch, hK, hKt, hcov⟩ := exists_compact_cover (X := R.X)
  obtain ⟨T, hTρ, hT⟩ := exists_centers ρ (by positivity : 0 < s / 5)
  let c : T ⊕ Q → OpenPartialHomeomorph R.X ℂ := Sum.elim (fun _ => χ) ch
  let S : T ⊕ Q → Set ℂ := Sum.elim (fun z => Metric.closedBall (z : ℂ) (s / 5) ∩ Metric.closedBall 0 ρ) K
  have hc : ∀ i, HolChart (c i) := by rintro (i | i); exacts [hχ, hch i]
  have hS : ∀ i, IsCompact (S i) := by
    rintro (i | i)
    exacts [(isCompact_closedBall _ _).inter_right Metric.isClosed_closedBall, hK i]
  have hSc : ∀ i, S i ⊆ (c i).target := by
    rintro (i | i)
    · change Metric.closedBall (i : ℂ) (s / 5) ∩ Metric.closedBall 0 ρ ⊆ χ.target
      rw [hdisc]
      exact inter_subset_right.trans (Metric.closedBall_subset_ball hρ)
    · exact hKt i
  obtain ⟨C, L₁, hC0, H⟩ := finite_const (q := fun (f : Fin (n + d) → T ⊕ Q) C L₀ =>
      ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N (n + d) →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (ζ : Fin (n + d) → ℂ), (∀ j, ζ j ∈ S (f j)) →
      let D := divisor fun j => (c (f j)).symm (ζ j)
      let Φ := M.plot W N a (fun i : Fin 0 => i.elim0) (fun j => c (f j)) 0
      (∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖curvature Φ (0, ζ) u v -
        (M.tr W a D N (curvature Φ (0, ζ) u v) / 3 ^ R.g) • M.P W a D N‖ ≤ C / M.L ^ m) ∧
      (∀ j l, Disjoint ((c (f j)).symm '' S (f j)) ((c (f l)).symm '' S (f l)) →
        ∀ ξ ξ' : ℂ, ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 →
        ‖curvature Φ (0, ζ) (0, Pi.single j ξ) (0, Pi.single l ξ')‖ ≤ C / M.L ^ m))
    (fun f => response_pins F2 KZ R A (n + d) 0 h (fun i => i.elim0) (fun j => c (f j)) (fun j => hc _)
      (fun j => S (f j)) (fun j => hS _) (fun j => hSc _) m)
    (fun f C C' L L' hCC hLL hq M hM N hN F _ _ _ W a ζ hζ => by
      have h1 := hq M (hLL.trans hM) N hN F W a ζ hζ
      have h2 : C / M.L ^ m ≤ C' / M.L ^ m := div_le_div_of_nonneg_right hCC (pow_nonneg M.L_pos.le m)
      exact ⟨fun u v hu hv => (h1.1 u v hu hv).trans h2,
        fun j l hd ξ ξ' hξ hξ' => (h1.2 j l hd ξ ξ' hξ hξ').trans h2⟩)
  obtain ⟨L₂, hgood⟩ := exists_goodSys F2 KZ R A (n + d)
  obtain ⟨L₃, hplot⟩ := plot_smooth F2 R A (n + d)
  refine ⟨2 * C, max L₁ (max L₂ L₃), by positivity, fun M hM N hN F _ _ _ W a Y hY x hx => ?_⟩
  have hg := hgood M ((le_max_left _ _).trans ((le_max_right _ _).trans hM)) N hN F W a
  have hLm : 0 < M.L ^ m := pow_pos M.L_pos m
  have hCL : 0 ≤ C / M.L ^ m := by positivity
  have h2C : 2 * C / M.L ^ m = C / M.L ^ m + C / M.L ^ m := by ring
  obtain ⟨y, hy⟩ : ∃ y : Fin d → R.X, divisor y = Y := by subst hY; exact exists_divisor Y
  choose z hzT hz using fun i => hT (x i) (hx i)
  choose q w hw hqw using fun j => hcov (y j)
  let f : Fin (n + d) → T ⊕ Q := Fin.append (fun i => Sum.inl ⟨z i, hzT i⟩) fun j => Sum.inr (q j)
  have hfl : ∀ i, f (Fin.castAdd d i) = Sum.inl ⟨z i, hzT i⟩ := fun i => Fin.append_left _ _ i
  have hfr : ∀ j, f (Fin.natAdd n j) = Sum.inr (q j) := fun j => Fin.append_right _ _ j
  have hζ : ∀ j, Fin.append x w j ∈ S (f j) := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [hfl, Fin.append_left]
      refine ⟨?_, mem_closedBall_zero_iff.2 (hx i)⟩
      rw [mem_closedBall_iff_norm]
      exact (hz i).le
    · rw [hfr, Fin.append_right]
      exact hw i
  have hdiv : ∀ x : Fin n → ℂ, divisor (fun j => (c (f j)).symm (Fin.append x w j)) =
      divisor (fun i => χ.symm (x i)) + Y := by
    intro x
    rw [← hy, divisor, Fin.sum_univ_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
    · rw [hfl, Fin.append_left]; rfl
    · rw [hfr, Fin.append_right, ← hqw]; rfl
  set Ψ := M.plot W N a (fun i : Fin 0 => i.elim0) (fun j => c (f j)) 0 with hΨ
  have hΦΨ : (M.discPlot W N a χ Y : (Fin n → ℂ) → F →L[ℂ] F) = fun x => Ψ (0, Fin.append x w) := by
    funext x
    rw [LineData.discPlot, ← hdiv x, hΨ, LineData.plot]
    simp
  have hdΨ : DifferentiableAt ℝ Ψ (0, Fin.append x w) := by
    have h1 := hplot M ((le_max_right _ _).trans ((le_max_right _ _).trans hM)) F W N a 0 (n + d)
      (fun i => i.elim0) (fun j => c (f j)) (fun j => hc _) 0 (by simp)
    exact (h1.differentiableOn (by simp)).differentiableAt ((isOpen_univ.prod (isOpen_set_pi finite_univ
      fun j _ => (c (f j)).open_target)).mem_nhds ⟨trivial, fun j _ => hSc _ (hζ j)⟩)
  have hcurv : ∀ u v, curvature (M.discPlot W N a χ Y) x u v =
      curvature Ψ (0, Fin.append x w) (inclL n d u) (inclL n d v) := fun u v => by
    rw [hΦΨ]
    exact curvature_comp (Φ := Ψ) (f := fun x : Fin n → ℂ => ((0 : Fin 0 → ℝ), Fin.append x w)) hdΨ
      (hasFDerivAt_append w x) u v
  have hxD : x ∈ polydisc n := closedPoly_subset hρ hx
  have hdeg : (divisor (fun i => χ.symm (x i)) + Y).degree = n + d := by
    rw [map_add, degree_divisor, hY]
  have hsm := hg.disc_smooth hχ hdisc (n := n) (Y := Y) (by rw [hY])
  have hdΦ : DifferentiableAt ℝ (M.discPlot W N a χ Y) x :=
    (hsm.differentiableOn (by simp)).differentiableAt ((isOpen_polydisc n).mem_nhds hxD)
  have hproj : ∀ x : Fin n → ℂ, IsStarProjection (M.discPlot W N a χ Y x) := fun x =>
    isStarProjection_P _ _ _ _ _
  have hfin : FiniteDimensional ℂ (LinearMap.range (M.discPlot W N a χ Y x : F →ₗ[ℂ] F)) := hg.finite hdeg
  have hne : M.discPlot W N a χ Y x ≠ 0 := hg.ne_zero hdeg
  obtain ⟨H1, H2⟩ := H f M ((le_max_left _ _).trans hM) N hN F W a (Fin.append x w) hζ
  have hs1 : ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖chern (M.discPlot W N a χ Y) x u v -
      (traceForm (M.discPlot W N a χ Y) (3 ^ R.g) x u v : ℂ) • M.discPlot W N a χ Y x‖ ≤ C / M.L ^ m := by
    intro u v hu hv
    refine chern_scalar (Φ := M.discPlot W N a χ Y) hfin hdΦ (Filter.Eventually.of_forall hproj) ?_
    have h1 := H1 _ _ (inclL_norm (d := d) hu) (inclL_norm (d := d) hv)
    rw [← hcurv, tr_eq, hdiv x] at h1
    push_cast
    exact h1
  refine ⟨fun u v hu hv => (hs1 u v hu hv).trans (by rw [h2C]; linarith), fun i j hij hsij ξ ξ' hξ hξ' => ?_⟩
  have hnorm : ∀ (i : Fin n) (ξ : ℂ), ‖ξ‖ ≤ 1 → ‖(Pi.single i ξ : Fin n → ℂ)‖ ≤ 1 := fun i ξ hξ =>
    (BraidForm.norm_single_le i ξ).trans hξ
  have hdisj : Disjoint ((c (f (Fin.castAdd d i))).symm '' S (f (Fin.castAdd d i)))
      ((c (f (Fin.castAdd d j))).symm '' S (f (Fin.castAdd d j))) := by
    rw [hfl, hfl, Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', hpp⟩
    have h1 : p' = p := by
      refine χ.symm.injOn ?_ ?_ hpp
      · exact hSc (Sum.inl ⟨z j, hzT j⟩) hp'
      · exact hSc (Sum.inl ⟨z i, hzT i⟩) hp
    subst h1
    have h2 : ‖p' - z i‖ ≤ s / 5 := mem_closedBall_iff_norm.1 hp.1
    have h3 : ‖p' - z j‖ ≤ s / 5 := mem_closedBall_iff_norm.1 hp'.1
    have h4 : ‖x i - x j‖ ≤ ‖x i - z i‖ + ‖p' - z i‖ + ‖p' - z j‖ + ‖x j - z j‖ := by
      calc ‖x i - x j‖ = ‖(x i - z i) - (p' - z i) + (p' - z j) - (x j - z j)‖ := by congr 1; ring
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    have h5 := (hz i).le
    have h6 := (hz j).le
    linarith
  have h1 := H2 _ _ hdisj ξ ξ' hξ hξ'
  rw [← inclL_single, ← inclL_single, ← hcurv] at h1
  rw [h2C]
  exact scalar_small (hproj x) hne (hs1 _ _ (hnorm i ξ hξ) (hnorm j ξ' hξ'))
    ((norm_chern_le _ _ _ _).trans h1)

end Pins

/-! ### One moving pin: small discs around any point -/

section Single

theorem traceForm_smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (Φ : V → F →L[ℂ] F) (r : ℕ) (x u v : V)
    (s t : ℝ) : traceForm Φ r x (s • u) (t • v) = s * t * traceForm Φ r x u v := by
  have h1 : chern Φ x (s • u) (t • v) = ((s * t : ℝ) : ℂ) • chern Φ x u v := by
    have h3 : curvature Φ x (s • u) (t • v) = (s * t) • curvature Φ x u v := by
      simp only [curvature, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, mul_sub,
        sub_mul, mul_comm t s]
    rw [chern, chern, h3, smul_comm, Complex.coe_smul]
  rw [traceForm_eq, traceForm_eq, h1, trP_smul, re_ofReal_mul, mul_div_assoc]

theorem hasFDerivAt_affine (z₀ : ℂ) (t : ℝ) (ζ : ℂ) :
    HasFDerivAt (fun ζ : ℂ => z₀ + t * ζ) (t • ContinuousLinearMap.id ℝ ℂ) ζ := by
  have h : (fun ζ : ℂ => z₀ + t * ζ) = fun ζ => z₀ + t • ζ := by
    funext ζ; rw [real_smul]
  rw [h]
  exact ((hasFDerivAt_id ζ).const_smul t).const_add z₀

/-- The integral over a disc in the coordinate of a small disc. -/
theorem integral_ball_affine (g : ℂ → ℝ) (z₀ : ℂ) {t r : ℝ} (ht : 0 < t) :
    ∫ ζ in Metric.ball (0 : ℂ) r, t ^ 2 * g (z₀ + t * ζ) = ∫ ζ in Metric.ball z₀ (t * r), g ζ := by
  have h1 := Measure.setIntegral_comp_smul_of_pos volume (fun w : ℂ => g (z₀ + w)) (Metric.ball (0 : ℂ) r) ht
  rw [Complex.finrank_real_complex, smul_ball ht.ne', smul_zero, Real.norm_of_nonneg ht.le,
    smul_eq_mul] at h1
  have hshift : ∫ z in Metric.ball z₀ (t * r), g z = ∫ z in Metric.ball (0 : ℂ) (t * r), g (z₀ + z) := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_indicator Metric.isOpen_ball.measurableSet, ← integral_add_right_eq_self _ z₀]
    congr 1; funext z
    simp only [indicator, Metric.mem_ball, dist_eq_norm, sub_zero, add_comm z, add_sub_cancel_left]
  simp only [real_smul] at h1
  rw [hshift, integral_const_mul, h1, mul_inv_cancel_left₀ (by positivity)]

variable {R : RefSurface} {A : ℝ}

/-- The density of the curvature of one pin in the coordinate of a small disc. -/
theorem GoodSys.pinCurv_small {M : MagLine R A} {N k : ℕ} {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F} {a : closedForms R.X}
    (h : GoodSys M N k W a) {χ χ' : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {z₀ : ℂ} {t : ℝ}
    (hχ' : ∀ ζ, χ'.symm ζ = χ.symm (z₀ + t * ζ)) {Z : R.X →₀ ℕ} (hZ : 1 + Z.degree = k) (r : ℕ) {ζ : ℂ}
    (hζ : z₀ + t * ζ ∈ χ.target) :
    M.pinCurv W N a r χ' Z ζ = t ^ 2 * traceForm (pinFam M.toLineData W N a χ Z) r (z₀ + t * ζ) 1 I := by
  have h1 : pinFam M.toLineData W N a χ' Z = fun ζ => pinFam M.toLineData W N a χ Z (z₀ + t * ζ) := by
    funext ζ
    rw [pinFam, pinFam, hχ']
  have h2 : DifferentiableAt ℝ (pinFam M.toLineData W N a χ Z) (z₀ + t * ζ) :=
    ((h.pinFam_smooth hχ hZ).differentiableOn (by simp)).differentiableAt (χ.open_target.mem_nhds hζ)
  rw [pinCurv_eq, h1, traceForm_comp (Φ := pinFam M.toLineData W N a χ Z) (f := fun ζ => z₀ + t * ζ) h2
    (hasFDerivAt_affine z₀ t ζ)]
  simp only [smul_apply, ContinuousLinearMap.id_apply]
  rw [traceForm_smul]
  ring

/-- The pins of `Z` have a distance of at least `s` from the point `y` of the disc. -/
def Remote {X : Type} [TopologicalSpace X] (χ : OpenPartialHomeomorph X ℂ) (y : ℂ) (s : ℝ) (Z : X →₀ ℕ) :
    Prop := ∀ q ∈ Z.support, ∀ w : ℂ, ‖w‖ < 1 → ‖w - y‖ < s → q ≠ χ.symm w

/-- The curvature of one pin does not depend on the others, as long as they are remote. -/
theorem single_disc (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (h : Protected R A (k + 1)) {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) {ρ s : ℝ} (hρ : ρ < 1) (hs : 0 < s) (m : ℕ) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N (k + 1) →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (Z Z' : R.X →₀ ℕ), Z.degree = k → Z'.degree = k →
      ∀ y : ℂ, ‖y‖ ≤ ρ → Remote χ y s Z → Remote χ y s Z' →
        |traceForm (pinFam M.toLineData W N a χ Z) (3 ^ R.g) y 1 I -
          traceForm (pinFam M.toLineData W N a χ Z') (3 ^ R.g) y 1 I| ≤ C / M.L ^ m := by
  set t : ℝ := min s (1 - ρ) / 2 with htdef
  have ht : 0 < t := by have : 0 < min s (1 - ρ) := lt_min hs (by linarith); positivity
  have hts : t ≤ s / 2 := by have := min_le_left s (1 - ρ); rw [htdef]; linarith
  have htρ : t ≤ (1 - ρ) / 2 := by have := min_le_right s (1 - ρ); rw [htdef]; linarith
  obtain ⟨T, hTρ, hT⟩ := exists_centers ρ (by positivity : 0 < t / 2)
  have hball : ∀ z : T, ∀ w ∈ Metric.ball (z : ℂ) t, ‖w‖ < 1 := fun z w hw => by
    have h1 := hTρ z z.2
    rw [mem_ball_iff_norm] at hw
    have h2 : ‖w‖ ≤ ‖w - z‖ + ‖(z : ℂ)‖ := by simpa using norm_add_le (w - z) (z : ℂ)
    linarith
  have hsub : ∀ z : T, Metric.ball (z : ℂ) t ⊆ χ.target := fun z w hw => by
    rw [hdisc, mem_ball_zero_iff]
    exact hball z w hw
  choose c hc hct hcs hcq using fun z : T => exists_smallChart hχ ht (hsub z)
  obtain ⟨o⟩ : Nonempty R.X := inferInstance
  obtain ⟨C, L₁, hC0, H⟩ := finite_const (q := fun (z : T) C L₀ =>
      ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N (k + 1) →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (Z Z' : R.X →₀ ℕ), Z.degree = k → Z'.degree = k →
        (∀ q ∈ Z.support, q ∉ (c z).symm '' Metric.ball 0 (3 / 4)) →
        (∀ q ∈ Z'.support, q ∉ (c z).symm '' Metric.ball 0 (3 / 4)) → ∀ ζ ∈ Metric.closedBall (0 : ℂ) (1 / 2),
        |M.pinCurv W N a (3 ^ R.g) (c z) Z ζ - M.pinCurv W N a (3 ^ R.g) (c z) Z' ζ| ≤ C / M.L ^ m)
    (fun z => by
      obtain ⟨C, L₀, h1⟩ := singlePin F2 KZ R A k h (c z) (hc z) (hct z) (r := 1 / 2) (r' := 3 / 4)
        (by norm_num) (by norm_num) (by norm_num) m
      exact ⟨C, L₀, fun M hM N hN F _ _ _ W a => h1 M hM N hN F W a (Finsupp.single o (k + 1)) (by simp)⟩)
    (fun z C C' L L' hCC hLL hq M hM N hN F _ _ _ W a Z Z' h1 h2 h3 h4 ζ hζ =>
      (hq M (hLL.trans hM) N hN F W a Z Z' h1 h2 h3 h4 ζ hζ).trans
        (div_le_div_of_nonneg_right hCC (pow_nonneg M.L_pos.le m)))
  obtain ⟨L₂, hgood⟩ := exists_goodSys F2 KZ R A (k + 1)
  refine ⟨C / t ^ 2, max L₁ L₂, by positivity, fun M hM N hN F _ _ _ W a Z Z' hZ hZ' y hy hr hr' => ?_⟩
  have hg := hgood M ((le_max_right _ _).trans hM) N hN F W a
  obtain ⟨z, hzT, hyz⟩ := hT y hy
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  set ζ : ℂ := (y - z) / t with hζ
  have hyζ : z + t * ζ = y := by rw [hζ]; field_simp; ring
  have hζn : ‖ζ‖ ≤ 1 / 2 := by
    rw [hζ, norm_div, norm_real, Real.norm_of_nonneg ht.le, div_le_iff₀ ht]
    linarith
  have hrem : ∀ Z : R.X →₀ ℕ, Remote χ y s Z → ∀ q ∈ Z.support,
      q ∉ (c ⟨z, hzT⟩).symm '' Metric.ball 0 (3 / 4) := by
    rintro Z hr q hq ⟨w, hw, hwq⟩
    rw [mem_ball_zero_iff] at hw
    have h1 : ‖(t * w : ℂ)‖ < t * (3 / 4) := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
      exact mul_lt_mul_of_pos_left hw ht
    refine hr q hq (z + t * w) (hball ⟨z, hzT⟩ _ ?_) ?_ (by rw [← hwq, hcs])
    · rw [mem_ball_iff_norm, add_sub_cancel_left]
      linarith
    · calc ‖z + t * w - y‖ = ‖t * w - (y - z)‖ := by congr 1; ring
        _ ≤ ‖(t * w : ℂ)‖ + ‖y - z‖ := norm_sub_le _ _
        _ < s := by linarith
  have h1 := H ⟨z, hzT⟩ M ((le_max_left _ _).trans hM) N hN F W a Z Z' hZ hZ' (hrem Z hr) (hrem Z' hr') ζ
    (mem_closedBall_zero_iff.2 hζn)
  have hyt : z + t * ζ ∈ χ.target := by
    rw [hyζ, hdisc, mem_ball_zero_iff]
    linarith
  rw [hg.pinCurv_small hχ (hcs ⟨z, hzT⟩) (by omega) _ hyt, hg.pinCurv_small hχ (hcs ⟨z, hzT⟩) (by omega) _ hyt,
    hyζ, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < t ^ 2)] at h1
  rw [div_right_comm, le_div_iff₀ (by positivity), mul_comm]
  exact h1

/-- **The mass of a collision is one third**, as a property of the surface: one pin moves in the disc of
radius `r`, a second one rests at a point of the compact set `K` inside, and the others are outside of the
chart. The integral of the curvature over the disc exceeds the one without the second pin by `1/3`. The number
`1/3` is subtracted from the integral, and does not belong to the integrand. -/
def CollisionMass (R : RefSurface) (A : ℝ) (k : ℕ) : Prop :=
  ∀ χ : OpenPartialHomeomorph R.X ℂ, HolChart χ → χ.target = Metric.ball 0 1 → ∀ r : ℝ, 0 < r → r < 1 →
    ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball 0 r → ∀ m : ℕ, ∃ C : ℝ,
      Eventually R A (k + 2) fun M N _ _ _ _ W a _ =>
        ∀ y ∈ K, ∀ Z Z₀ : R.X →₀ ℕ, Z.degree = k → Z₀.degree = k + 1 → (∀ q ∈ Z.support, q ∉ χ.source) →
          (∀ q ∈ Z₀.support, q ∉ χ.source) →
          |(∫ ζ in Metric.ball (0 : ℂ) r, (M.pinCurv W N a (3 ^ R.g) χ (Finsupp.single (χ.symm y) 1 + Z) ζ -
            M.pinCurv W N a (3 ^ R.g) χ Z₀ ζ)) - 1 / 3| ≤ C / M.L ^ m

/-- **The mass of a collision** at any point of the disc: the integral over a small disc is `1/3`. -/
theorem collision_disc (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (h : CollisionMass R A k) {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) {ρ s : ℝ} (hρ : ρ < 1) (hs : 0 < s) (m : ℕ) :
    ∃ t C L₀ : ℝ, 0 < t ∧ t ≤ s / 4 ∧ 0 ≤ C ∧ ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N (k + 2) →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (Z Z₀ : R.X →₀ ℕ), Z.degree = k → Z₀.degree = k + 1 →
      ∀ y : ℂ, ‖y‖ ≤ ρ → Remote χ y s Z → Remote χ y s Z₀ → ∃ z₀ : ℂ, ‖y - z₀‖ < t / 2 ∧
        |(∫ ζ in Metric.ball z₀ t, (traceForm (pinFam M.toLineData W N a χ
            (Finsupp.single (χ.symm y) 1 + Z)) (3 ^ R.g) ζ 1 I -
          traceForm (pinFam M.toLineData W N a χ Z₀) (3 ^ R.g) ζ 1 I)) - 1 / 3| ≤ C / M.L ^ m := by
  set t : ℝ := min s (1 - ρ) / 2 with htdef
  have ht : 0 < t := by have : 0 < min s (1 - ρ) := lt_min hs (by linarith); positivity
  have hts : t ≤ s / 2 := by have := min_le_left s (1 - ρ); rw [htdef]; linarith
  have htρ : t ≤ (1 - ρ) / 2 := by have := min_le_right s (1 - ρ); rw [htdef]; linarith
  obtain ⟨T, hTρ, hT⟩ := exists_centers ρ (by positivity : 0 < t / 4)
  have hball : ∀ z : T, ∀ w ∈ Metric.ball (z : ℂ) t, ‖w‖ < 1 := fun z w hw => by
    have h1 := hTρ z z.2
    rw [mem_ball_iff_norm] at hw
    have h2 : ‖w‖ ≤ ‖w - z‖ + ‖(z : ℂ)‖ := by simpa using norm_add_le (w - z) (z : ℂ)
    linarith
  have hsub : ∀ z : T, Metric.ball (z : ℂ) t ⊆ χ.target := fun z w hw => by
    rw [hdisc, mem_ball_zero_iff]
    exact hball z w hw
  choose c hc hct hcs hcq using fun z : T => exists_smallChart hχ ht (hsub z)
  obtain ⟨o⟩ : Nonempty R.X := inferInstance
  obtain ⟨C, L₁, hC0, H⟩ := finite_const (q := fun (z : T) C L₀ =>
      ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N (k + 2) →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X), ∀ y ∈ Metric.closedBall (0 : ℂ) (1 / 4),
        ∀ (Z Z₀ : R.X →₀ ℕ), Z.degree = k → Z₀.degree = k + 1 →
        (∀ q ∈ Z.support, q ∉ (c z).source) → (∀ q ∈ Z₀.support, q ∉ (c z).source) →
        |(∫ ζ in Metric.ball (0 : ℂ) (1 / 2), (M.pinCurv W N a (3 ^ R.g) (c z)
            (Finsupp.single ((c z).symm y) 1 + Z) ζ -
          M.pinCurv W N a (3 ^ R.g) (c z) Z₀ ζ)) - 1 / 3| ≤ C / M.L ^ m)
    (fun z => by
      obtain ⟨C, L₀, h1⟩ := h (c z) (hc z) (hct z) (1 / 2)
        (by norm_num) (by norm_num) (Metric.closedBall 0 (1 / 4)) (isCompact_closedBall _ _)
        (Metric.closedBall_subset_ball (by norm_num)) m
      exact ⟨C, L₀, fun M hM N hN F _ _ _ W a => h1 M hM N hN F W a (Finsupp.single o (k + 2)) (by simp)⟩)
    (fun z C C' L L' hCC hLL hq M hM N hN F _ _ _ W a y hy Z Z₀ h1 h2 h3 h4 =>
      (hq M (hLL.trans hM) N hN F W a y hy Z Z₀ h1 h2 h3 h4).trans
        (div_le_div_of_nonneg_right hCC (pow_nonneg M.L_pos.le m)))
  obtain ⟨L₂, hgood⟩ := exists_goodSys F2 KZ R A (k + 2)
  refine ⟨t * (1 / 2), C, max L₁ L₂, by positivity, by linarith, hC0,
    fun M hM N hN F _ _ _ W a Z Z₀ hZ hZ₀ y hy hr hr' => ?_⟩
  have hg := hgood M ((le_max_right _ _).trans hM) N hN F W a
  obtain ⟨z, hzT, hyz⟩ := hT y hy
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  set η : ℂ := (y - z) / t with hη
  have hyη : z + t * η = y := by rw [hη]; field_simp; ring
  have hηn : ‖η‖ ≤ 1 / 4 := by
    rw [hη, norm_div, norm_real, Real.norm_of_nonneg ht.le, div_le_iff₀ ht]
    linarith
  have hrem : ∀ Z : R.X →₀ ℕ, Remote χ y s Z → ∀ q ∈ Z.support, q ∉ (c ⟨z, hzT⟩).source := by
    intro Z hr q hq hqs
    obtain ⟨w, hw, hwq⟩ := hcq ⟨z, hzT⟩ q hqs
    refine hr q hq w (hball ⟨z, hzT⟩ _ hw) ?_ hwq
    rw [mem_ball_iff_norm] at hw
    calc ‖w - y‖ = ‖(w - z) - (y - z)‖ := by congr 1; ring
      _ ≤ ‖w - z‖ + ‖y - z‖ := norm_sub_le _ _
      _ < s := by
        have : ‖w - z‖ < t := hw
        linarith
  have h1 := H ⟨z, hzT⟩ M ((le_max_left _ _).trans hM) N hN F W a η (mem_closedBall_zero_iff.2 hηn) Z Z₀
    hZ hZ₀ (hrem Z hr) (hrem Z₀ hr')
  refine ⟨z, by linarith, ?_⟩
  rw [← integral_ball_affine _ z ht]
  rw [hcs, hyη] at h1
  rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ζ hζ => ?_] at h1
  · exact h1
  · have hzt : z + t * ζ ∈ χ.target := by
      refine hsub ⟨z, hzT⟩ ?_
      rw [mem_ball_zero_iff] at hζ
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg ht.le]
      nlinarith
    have hd : 1 + (Finsupp.single (χ.symm y) 1 + Z).degree = k + 2 := by
      rw [map_add, Finsupp.degree_single, hZ]; ring
    rw [hg.pinCurv_small hχ (hcs ⟨z, hzT⟩) hd _ hzt,
      hg.pinCurv_small hχ (hcs ⟨z, hzT⟩) (by rw [hZ₀]; ring) _ hzt, ← mul_sub]

end Single

/-! ### The calibrated form -/

section Calibrated

variable {R : RefSurface} {A : ℝ}

theorem exists_calibration {M : MagLine R A} {N k : ℕ} {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F} {a : closedForms R.X}
    (h : GoodSys M N k W a) {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) {Z : R.X →₀ ℕ} (hZ : 1 + Z.degree = k) :
    ∃ α, M.IsCalibration W N a χ Z α := by
  have hsm := h.pinFam_smooth hχ hZ
  rw [hdisc] at hsm
  have hdeg : ∀ ζ : ℂ, (Finsupp.single (χ.symm ζ) 1 + Z).degree = k := fun ζ => by
    rw [map_add, Finsupp.degree_single, hZ]
  have hP : ∀ ζ : ℂ, IsStarProjection (pinFam M.toLineData W N a χ Z ζ) := fun ζ =>
    isStarProjection_P _ _ _ _ _
  have hf : ∀ ζ : ℂ, FiniteDimensional ℂ
      (LinearMap.range (pinFam M.toLineData W N a χ Z ζ : F →ₗ[ℂ] F)) := fun ζ => h.finite (hdeg ζ)
  obtain ⟨α, h1, h2⟩ := exists_primitive (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)) (convex_ball _ _)
    (T := traceForm (pinFam M.toLineData W N a χ Z) (3 ^ R.g)) fun x₀ hx₀ =>
      exists_local_primitive Metric.isOpen_ball hsm (fun ζ _ => hP ζ) hx₀ (hf x₀) _
  refine ⟨α, h1.of_le (by simp), fun ζ hζ => ?_⟩
  have h3 : fderiv ℝ α ζ 1 I - fderiv ℝ α ζ I 1 =
      traceForm (pinFam M.toLineData W N a χ Z) (3 ^ R.g) ζ 1 I := h2 ζ hζ 1 I
  rw [h3, traceForm_coe (hf ζ) ((hsm.differentiableOn (by simp)).differentiableAt
    (Metric.isOpen_ball.mem_nhds hζ)) (Filter.Eventually.of_forall hP), tr_eq]
  push_cast
  rfl

theorem calibration_extD {M : MagLine R A} {N : ℕ} {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F} {a : closedForms R.X}
    {χ : OpenPartialHomeomorph R.X ℂ} {Z : R.X →₀ ℕ} {α : ℂ → ℂ →L[ℝ] ℝ}
    (h : M.IsCalibration W N a χ Z α) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    extD α ζ 1 I = traceForm (pinFam M.toLineData W N a χ Z) (3 ^ R.g) ζ 1 I := by
  have h1 := congrArg Complex.re (h.2 ζ hζ)
  rw [ofReal_re, tr_eq] at h1
  rw [extD, h1, traceForm_eq]
  have h2 : (3 ^ R.g : ℂ) = ((3 ^ R.g : ℕ) : ℂ) := by push_cast; rfl
  rw [h2, div_natCast_re]
  rfl

/-- The form `l` minus the sum of the pullbacks of `α` by the coordinates. -/
def subForm {n : ℕ} (l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ) (α : ℂ → ℂ →L[ℝ] ℝ) (x : Fin n → ℂ) :
    (Fin n → ℂ) →L[ℝ] ℝ :=
  l x - ∑ j, (α (x j)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j)

variable {n : ℕ} {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {α : ℂ → ℂ →L[ℝ] ℝ}

theorem subForm_apply (x v : Fin n → ℂ) : subForm l α x v = l x v - ∑ j, α (x j) (v j) := by
  simp [subForm]

theorem subForm_contDiffOn (hl : ContDiffOn ℝ ∞ l (polydisc n)) (hα : ContDiffOn ℝ 1 α (Metric.ball 0 1)) :
    ContDiffOn ℝ 1 (subForm l α) (polydisc n) := by
  have hmap : ∀ j : Fin n, MapsTo (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j)
      (polydisc n) (Metric.ball 0 1) := fun j x hx => hx j (mem_univ j)
  exact (hl.of_le (by simp)).sub (ContDiffOn.sum fun j _ => (hα.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).contDiff.contDiffOn
      (hmap j)).clm_comp contDiffOn_const)

theorem subForm_symm (hl : SymmForm l) : SymmForm (subForm l α) := fun σ x v => by
  rw [subForm_apply, subForm_apply, hl σ x v]
  congr 1
  exact Equiv.sum_comp σ fun j => α (x j) (v j)

theorem subForm_extD (hl : ContDiffOn ℝ ∞ l (polydisc n)) (hα : ContDiffOn ℝ 1 α (Metric.ball 0 1))
    {x : Fin n → ℂ} (hx : x ∈ polydisc n) (u v : Fin n → ℂ) :
    extD (subForm l α) x u v = extD l x u v - ∑ j, extD α (x j) (u j) (v j) := by
  have hd : ∀ j : Fin n, DifferentiableAt ℝ α
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j x) := fun j =>
    (hα.differentiableOn one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds (hx j (mem_univ j)))
  have h1 : HasFDerivAt (subForm l α) _ x :=
    ((hl.differentiableOn (by simp)).differentiableAt ((isOpen_polydisc n).mem_nhds hx)).hasFDerivAt.sub
      (HasFDerivAt.fun_sum (u := Finset.univ) fun (j : Fin n) _ =>
        (extD_pullback (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j) (hd j) u v).1)
  have h2 : ∀ j : Fin n, extD α (x j) (u j) (v j) = extD (fun x => (α (x j)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j)) x u v := fun j =>
    (extD_pullback (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j) (hd j) u v).2.symm
  have h3 : ∀ j : Fin n, fderiv ℝ (fun x : Fin n → ℂ => (α (x j)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j)) x = _ := fun j =>
    (extD_pullback (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j) (hd j) u v).1.fderiv
  rw [Finset.sum_congr rfl fun j _ => h2 j]
  simp only [extD, h3]
  rw [h1.fderiv, Finset.sum_sub_distrib]
  simp only [sub_apply, sum_apply]
  ring

theorem extD_single (l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ) (x : Fin n → ℂ) (i : Fin n) (ξ ξ' : ℂ) :
    extD l x (Pi.single i ξ) (Pi.single i ξ') =
      (ξ.re * ξ'.im - ξ.im * ξ'.re) * extD l x (Pi.single i 1) (Pi.single i I) := by
  have h : ∀ ξ : ℂ, (Pi.single i ξ : Fin n → ℂ) =
      ξ.re • (Pi.single i 1 : Fin n → ℂ) + ξ.im • (Pi.single i I : Fin n → ℂ) := fun ξ => by
    rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
    congr 1
    apply Complex.ext <;> simp
  conv_lhs => rw [h ξ, h ξ']
  simp only [extD, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The calibrated form is almost closed if the mixed components of `dl` are small, and its diagonal ones
agree with `dα`. -/
theorem subForm_small (hl : ContDiffOn ℝ ∞ l (polydisc n)) (hα : ContDiffOn ℝ 1 α (Metric.ball 0 1))
    {x : Fin n → ℂ} (hx : x ∈ polydisc n) {e : ℝ} (he : 0 ≤ e)
    (h1 : ∀ i j, i ≠ j → ∀ ξ ξ' : ℂ, ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 →
      |extD l x (Pi.single i ξ) (Pi.single j ξ')| ≤ e)
    (h2 : ∀ i, |extD l x (Pi.single i 1) (Pi.single i I) - extD α (x i) 1 I| ≤ e) {u v : Fin n → ℂ}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : |extD (subForm l α) x u v| ≤ 2 * n ^ 2 * e := by
  have hsplit : extD l x u v = ∑ i, ∑ j, extD l x (Pi.single i (u i)) (Pi.single j (v j)) := by
    have h : ∀ u : Fin n → ℂ, u = ∑ i, Pi.single i (u i) := fun u => (Finset.univ_sum_single u).symm
    conv_lhs => rw [h u, h v]
    simp only [extD, map_sum, sum_apply, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_comm
  have hdiag : ∑ j, extD α (x j) (u j) (v j) =
      ∑ i, ∑ j, if i = j then extD α (x i) (u i) (v i) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  rw [subForm_extD hl hα hx, hsplit, hdiag, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  have hui : ∀ i, ‖u i‖ ≤ 1 := fun i => (norm_le_pi_norm u i).trans hu
  have hvi : ∀ i, ‖v i‖ ≤ 1 := fun i => (norm_le_pi_norm v i).trans hv
  have hterm : ∀ i j, |extD l x (Pi.single i (u i)) (Pi.single j (v j)) -
      if i = j then extD α (x i) (u i) (v i) else 0| ≤ 2 * e := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, extD_single, extD_real_lin α, ← mul_sub, abs_mul]
      refine mul_le_mul ?_ (h2 i) (abs_nonneg _) (by norm_num)
      have a1 := (abs_re_le_norm (u i)).trans (hui i)
      have a2 := (abs_im_le_norm (u i)).trans (hui i)
      have a3 := (abs_re_le_norm (v i)).trans (hvi i)
      have a4 := (abs_im_le_norm (v i)).trans (hvi i)
      calc |(u i).re * (v i).im - (u i).im * (v i).re| ≤ |(u i).re| * |(v i).im| + |(u i).im| * |(v i).re| := by
            rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
        _ ≤ 1 * 1 + 1 * 1 := by gcongr
        _ = 2 := by norm_num
    · rw [ite_eq_right hij, sub_zero]
      exact (h1 i j hij _ _ (hui i) (hvi j)).trans (by linarith)
  calc |∑ i, ∑ j, (extD l x (Pi.single i (u i)) (Pi.single j (v j)) -
        if i = j then extD α (x i) (u i) (v i) else 0)|
      ≤ ∑ i : Fin n, ∑ j : Fin n, 2 * e := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => hterm i j))
    _ = _ := by simp; ring

/-- The restriction of a form to the motion of the point `i`. -/
theorem extD_update {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} (hl : ContDiffOn ℝ 1 l (polydisc n))
    {x : Fin n → ℂ} (i : Fin n) (hx : ∀ k, k ≠ i → ‖x k‖ < 1) :
    ContDiffOn ℝ 1 (fun ζ : ℂ => (l (Function.update x i ζ)).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℂ) i)) (Metric.ball 0 1) ∧
    ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ∀ ξ ξ', extD (fun ζ : ℂ => (l (Function.update x i ζ)).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℂ) i)) ζ ξ ξ' =
        extD l (Function.update x i ζ) (Pi.single i ξ) (Pi.single i ξ') := by
  set S := ContinuousLinearMap.single ℝ (fun _ : Fin n => ℂ) i with hS
  have hSa : ∀ ξ, S ξ = Pi.single i ξ := fun ξ => rfl
  have hupd : ∀ ζ : ℂ, Function.update x i ζ = Function.update x i 0 + S ζ := by
    intro ζ
    funext k
    by_cases hk : k = i
    · subst hk; simp [hSa]
    · simp [hSa, hk]
  have hmem : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, Function.update x i ζ ∈ polydisc n := by
    intro ζ hζ k _
    by_cases hk : k = i
    · subst hk; rwa [Function.update_self]
    · rw [Function.update_of_ne hk, mem_ball_zero_iff]
      exact hx k hk
  have hfun : (fun ζ : ℂ => Function.update x i ζ) = fun ζ => Function.update x i 0 + S ζ := funext hupd
  have hdu : ∀ ζ, HasFDerivAt (fun ζ : ℂ => Function.update x i ζ) S ζ := fun ζ => by
    rw [hfun]
    exact S.hasFDerivAt.const_add _
  have hcu : ContDiff ℝ 1 fun ζ : ℂ => Function.update x i ζ := by
    rw [hfun]
    exact contDiff_const.add S.contDiff
  refine ⟨(hl.comp hcu.contDiffOn hmem).clm_comp contDiffOn_const, fun ζ hζ ξ ξ' => ?_⟩
  have h1 : HasFDerivAt (fun ζ : ℂ => l (Function.update x i ζ))
      ((fderiv ℝ l (Function.update x i ζ)).comp S) ζ :=
    HasFDerivAt.comp (g := l) ζ ((hl.differentiableOn one_ne_zero).differentiableAt
      ((isOpen_polydisc n).mem_nhds (hmem ζ hζ))).hasFDerivAt (hdu ζ)
  have h2 : HasFDerivAt (fun ζ : ℂ => (l (Function.update x i ζ)).comp S)
      (((ContinuousLinearMap.compL ℝ ℂ (Fin n → ℂ) ℝ).flip S).comp
        ((fderiv ℝ l (Function.update x i ζ)).comp S)) ζ :=
    HasFDerivAt.comp (g := (ContinuousLinearMap.compL ℝ ℂ (Fin n → ℂ) ℝ).flip S) ζ
      (ContinuousLinearMap.hasFDerivAt _) h1
  rw [extD, h2.fderiv]
  rfl

/-- The pins other than the pin `i`. -/
def others {X : Type} [TopologicalSpace X] (χ : OpenPartialHomeomorph X ℂ) (Y : X →₀ ℕ) (i : Fin n)
    (x : Fin n → ℂ) : X →₀ ℕ := ∑ j ∈ Finset.univ.erase i, Finsupp.single (χ.symm (x j)) 1 + Y

/-- Pins at a distance in the disc, and pins outside of the disc, are remote. -/
theorem remote_pins {X : Type} [TopologicalSpace X] {χ : OpenPartialHomeomorph X ℂ}
    (hdisc : χ.target = Metric.ball 0 1) {Y : X →₀ ℕ} (hY : ∀ q ∈ Y.support, q ∉ χ.source) {x : Fin n → ℂ}
    (S : Finset (Fin n)) {y : ℂ} {s : ℝ} (hx : ∀ j ∈ S, ‖x j‖ < 1) (hS : ∀ j ∈ S, s ≤ ‖x j - y‖) :
    Remote χ y s (∑ j ∈ S, Finsupp.single (χ.symm (x j)) 1 + Y) := by
  classical
  intro q hq w hw hwy hqw
  have hwt : w ∈ χ.target := by rw [hdisc, mem_ball_zero_iff]; exact hw
  rcases Finset.mem_union.1 (Finsupp.support_add hq) with h | h
  · obtain ⟨j, hj, hqj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
    have h1 : q = χ.symm (x j) := by
      have := Finsupp.support_single_subset hqj
      exact Finset.mem_singleton.1 this
    have h2 : w = x j := by
      refine χ.symm.injOn hwt ?_ (hqw.symm.trans h1)
      change x j ∈ χ.target
      rw [hdisc, mem_ball_zero_iff]
      exact hx j hj
    have h3 := hS j hj
    rw [← h2] at h3
    linarith
  · exact hY q h (by rw [hqw]; exact χ.map_target hwt)

/-- The trace form for the motion of one pin is the density of that pin. -/
theorem GoodSys.traceForm_single {M : MagLine R A} {N k : ℕ} {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F} {a : closedForms R.X}
    (h : GoodSys M N k W a) {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) {Y : R.X →₀ ℕ} (hY : n + Y.degree = k) {x : Fin n → ℂ} (i : Fin n)
    {ζ : ℂ} (hx : Function.update x i ζ ∈ polydisc n) (r : ℕ) (ξ ξ' : ℂ) :
    traceForm (M.discPlot W N a χ Y) r (Function.update x i ζ) (Pi.single i ξ) (Pi.single i ξ') =
      traceForm (pinFam M.toLineData W N a χ (others χ Y i x)) r ζ ξ ξ' := by
  set S := ContinuousLinearMap.single ℝ (fun _ : Fin n => ℂ) i with hS
  have hSa : ∀ ξ, S ξ = Pi.single i ξ := fun ξ => rfl
  have hupd : ∀ ζ : ℂ, Function.update x i ζ = Function.update x i 0 + S ζ := by
    intro ζ
    funext k
    by_cases hk : k = i
    · subst hk; simp [hSa]
    · simp [hSa, hk]
  have hfun : (fun ζ : ℂ => Function.update x i ζ) = fun ζ => Function.update x i 0 + S ζ := funext hupd
  have hdu : HasFDerivAt (fun ζ : ℂ => Function.update x i ζ) S ζ := by
    rw [hfun]
    exact S.hasFDerivAt.const_add _
  have h1 : pinFam M.toLineData W N a χ (others χ Y i x) =
      fun ζ => (M.discPlot W N a χ Y : (Fin n → ℂ) → F →L[ℂ] F) (Function.update x i ζ) := by
    funext ζ
    rw [pinFam, LineData.discPlot]
    congr 1
    rw [others, ← add_assoc, divisor, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 2
    exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h1, traceForm_comp (Φ := M.discPlot W N a χ Y) (f := fun ζ => Function.update x i ζ)
    (((h.disc_smooth hχ hdisc hY).differentiableOn (by simp)).differentiableAt
      ((isOpen_polydisc n).mem_nhds hx)) hdu]
  rfl

theorem others_degree {X : Type} [TopologicalSpace X] (χ : OpenPartialHomeomorph X ℂ) (Y : X →₀ ℕ)
    (i : Fin n) (x : Fin n → ℂ) : 1 + (others χ Y i x).degree = n + Y.degree := by
  rw [others, map_add, map_sum]
  simp only [Finsupp.degree_single, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have := i.pos
  omega

end Calibrated

/-! ### The calibrated form is almost closed, with the periods one third -/

section Small

variable {R : RefSurface} {A : ℝ} {n : ℕ}

theorem exists_direction (d : ℂ) : ∃ t : ℝ, (‖d‖ : ℂ) * exp (2 * Real.pi * I * t) = d := by
  refine ⟨arg d / (2 * Real.pi), ?_⟩
  have h2 : (2 * Real.pi * I * (arg d / (2 * Real.pi) : ℝ) : ℂ) = arg d * I := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  rw [h2]
  exact norm_mul_exp_arg_mul_I d

/-- The geometry of a circle around the pin `j` that stays separated from the other pins. -/
theorem circle_geometry {i j : Fin n} (hij : i ≠ j) {x : Fin n → ℂ} {ρ s : ℝ} (hs : 0 < s)
    (hx : ∀ t : ℝ, Function.update x i (x j + s * exp (2 * Real.pi * I * t)) ∈ separated n ρ s) :
    ‖x j‖ + s ≤ ρ ∧ (∀ k, k ≠ i → ‖x k‖ ≤ ρ) ∧ ∀ k, k ≠ i → k ≠ j → 2 * s ≤ ‖x k - x j‖ := by
  refine ⟨?_, fun k hk => ?_, fun k hki hkj => ?_⟩
  · obtain ⟨t, ht⟩ := exists_direction (x j)
    have h1 := (hx t).1 i
    rw [Function.update_self] at h1
    have h2 : x j + s * exp (2 * Real.pi * I * t) = ((‖x j‖ + s : ℝ) : ℂ) * exp (2 * Real.pi * I * t) := by
      push_cast
      rw [add_mul, ht]
    rwa [h2, norm_mul, BraidForm.exp_turn_norm, mul_one, norm_real,
      Real.norm_of_nonneg (by positivity)] at h1
  · have h1 := (hx 0).1 k
    rwa [Function.update_of_ne hk] at h1
  · obtain ⟨t, ht⟩ := exists_direction (x k - x j)
    have h1 := (hx t).2 i k hki.symm
    have h0 := (hx t).2 k j hkj
    rw [Function.update_self, Function.update_of_ne hki] at h1
    rw [Function.update_of_ne hki, Function.update_of_ne hij.symm] at h0
    have h2 : x j + s * exp (2 * Real.pi * I * t) - x k =
        ((s - ‖x k - x j‖ : ℝ) : ℂ) * exp (2 * Real.pi * I * t) := by
      push_cast
      rw [sub_mul, ht]
      ring
    rw [h2, norm_mul, BraidForm.exp_turn_norm, mul_one, norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 h0)] at h1
    linarith

theorem remote_out {X : Type} [TopologicalSpace X] {χ : OpenPartialHomeomorph X ℂ}
    (hdisc : χ.target = Metric.ball 0 1) {Z : X →₀ ℕ} (hZ : ∀ q ∈ Z.support, q ∉ χ.source) (y : ℂ) (s : ℝ) :
    Remote χ y s Z := by
  have h := remote_pins (n := 0) hdisc hZ (x := fun i => i.elim0) ∅ (y := y) (s := s) (by simp) (by simp)
  simpa using h

/-- The calibrated form is closed up to a rapidly small error, for separated pins. -/
theorem closed_small (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (n d k : ℕ)
    (hk : n + d = k + 1) (h : ∀ k', Protected R A k') {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) {ρ s : ℝ} (hρ : ρ < 1) (hs : 0 < s) (m : ℕ) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N (n + d) →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (Y Z : R.X →₀ ℕ), Y.degree = d → Z.degree = k →
      (∀ q ∈ Y.support, q ∉ χ.source) → (∀ q ∈ Z.support, q ∉ χ.source) →
      ∀ (l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ) (α : ℂ → ℂ →L[ℝ] ℝ), ContDiffOn ℝ ∞ l (polydisc n) →
      (∀ x ∈ polydisc n, ∀ u v, extD l x u v = traceForm (M.discPlot W N a χ Y) (3 ^ R.g) x u v) →
      M.IsCalibration W N a χ Z α →
      ∀ x ∈ separated n ρ s, ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → |extD (subForm l α) x u v| ≤ C / M.L ^ m := by
  obtain ⟨C₁, L₁, hC₁, H₁⟩ := response_disc F2 KZ R A n d (h _) hχ hdisc hρ hs m
  obtain ⟨C₂, L₂, hC₂, H₂⟩ := single_disc F2 KZ R A k (h _) hχ hdisc hρ hs m
  obtain ⟨L₃, hgood⟩ := exists_goodSys F2 KZ R A (n + d)
  refine ⟨2 * n ^ 2 * max C₁ C₂, max L₁ (max L₂ L₃), by positivity,
    fun M hM N hN F _ _ _ W a Y Z hY hZ hYs hZs l α hl hlT hα x hx u v hu hv => ?_⟩
  have hg := hgood M ((le_max_right _ _).trans ((le_max_right _ _).trans hM)) N hN F W a
  have hxD : x ∈ polydisc n := closedPoly_subset hρ hx.1
  have hLm : 0 < M.L ^ m := pow_pos M.L_pos m
  have h1 := (H₁ M ((le_max_left _ _).trans hM) N hN F W a Y hY x hx.1).2
  have hmax₁ : C₁ / M.L ^ m ≤ max C₁ C₂ / M.L ^ m := div_le_div_of_nonneg_right (le_max_left _ _) hLm.le
  have hmax₂ : C₂ / M.L ^ m ≤ max C₁ C₂ / M.L ^ m := div_le_div_of_nonneg_right (le_max_right _ _) hLm.le
  have key := subForm_small hl hα.1 hxD (e := max C₁ C₂ / M.L ^ m) (by positivity)
    (fun i j hij ξ ξ' hξ hξ' => by
      rw [hlT x hxD]
      exact (h1 i j hij (hx.2 i j hij) ξ ξ' hξ hξ').trans hmax₁)
    (fun i => by
      have hxi : Function.update x i (x i) = x := Function.update_eq_self i x
      have h2 := hg.traceForm_single hχ hdisc (Y := Y) (by rw [hY]) (x := x) i (ζ := x i)
        (by rw [hxi]; exact hxD) (3 ^ R.g) 1 I
      rw [hxi] at h2
      rw [hlT x hxD, h2, calibration_extD hα (hxD i (mem_univ i))]
      refine (H₂ M ((le_max_left _ _).trans ((le_max_right _ _).trans hM)) N (by rwa [← hk]) F W a _ _ ?_ hZ
        (x i) (hx.1 i) ?_ (remote_out hdisc hZs _ _)).trans hmax₂
      · have := others_degree χ Y i x
        omega
      · exact remote_pins hdisc hYs _ (fun j _ => (hx.1 j).trans_lt hρ)
          fun j hj => hx.2 j i (Finset.ne_of_mem_erase hj)) hu hv
  refine key.trans (le_of_eq ?_)
  ring

/-- The periods of the calibrated form are one third, up to a rapidly small error. -/
theorem period_small (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (n d k : ℕ)
    (hk : n + d = k + 2) (h : ∀ k', Protected R A k') (hmass : CollisionMass R A k)
    {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) (hdisc : χ.target = Metric.ball 0 1) {ρ s : ℝ}
    (hρ : ρ < 1) (hs : 0 < s) (m : ℕ) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N (n + d) →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (Y Z : R.X →₀ ℕ), Y.degree = d → Z.degree = k + 1 →
      (∀ q ∈ Y.support, q ∉ χ.source) → (∀ q ∈ Z.support, q ∉ χ.source) →
      ∀ (l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ) (α : ℂ → ℂ →L[ℝ] ℝ), ContDiffOn ℝ ∞ l (polydisc n) →
      (∀ x ∈ polydisc n, ∀ u v, extD l x u v = traceForm (M.discPlot W N a χ Y) (3 ^ R.g) x u v) →
      M.IsCalibration W N a χ Z α →
      ∀ (i j : Fin n) (x : Fin n → ℂ), i ≠ j →
        (∀ t : ℝ, Function.update x i (x j + s * exp (2 * Real.pi * I * t)) ∈ separated n ρ s) →
        |(∫ t in (0 : ℝ)..1, subForm l α (Function.update x i (x j + s * exp (2 * Real.pi * I * t)))
          (Pi.single i (2 * Real.pi * I * s * exp (2 * Real.pi * I * t)))) - 1 / 3| ≤ C / M.L ^ m := by
  obtain ⟨τ, C₁, L₁, hτ, hτs, hC₁, H₁⟩ := collision_disc F2 KZ R A k hmass hχ hdisc hρ hs m
  obtain ⟨C₂, L₂, hC₂, H₂⟩ := single_disc F2 KZ R A (k + 1) (h _) hχ hdisc hρ (by positivity : 0 < τ / 2) m
  obtain ⟨L₃, hgood⟩ := exists_goodSys F2 KZ R A (n + d)
  refine ⟨C₁ + 4 * C₂, max L₁ (max L₂ L₃), by positivity,
    fun M hM N hN F _ _ _ W a Y Z hY hZ hYs hZs l α hl hlT hα i j x hij hx => ?_⟩
  have hg := hgood M ((le_max_right _ _).trans ((le_max_right _ _).trans hM)) N hN F W a
  have hN' : M.Filled N (k + 2) := by rwa [← hk]
  have hLm : 0 < M.L ^ m := pow_pos M.L_pos m
  obtain ⟨g1, g2, g3⟩ := circle_geometry hij hs hx
  have hs1 : s < 1 := by linarith [norm_nonneg (x j)]
  have hball : ∀ ζ ∈ Metric.closedBall (x j) s, ‖ζ‖ ≤ ρ := fun ζ hζ => by
    rw [mem_closedBall_iff_norm] at hζ
    have h2 : ‖ζ‖ ≤ ‖ζ - x j‖ + ‖x j‖ := by simpa using norm_add_le (ζ - x j) (x j)
    linarith
  have hBO : Metric.closedBall (x j) s ⊆ Metric.ball (0 : ℂ) 1 := fun ζ hζ => by
    rw [mem_ball_zero_iff]
    exact (hball ζ hζ).trans_lt hρ
  have hsub := subForm_contDiffOn (α := α) hl hα.1
  obtain ⟨e1, e2⟩ := extD_update hsub i (x := x) fun k hk => (g2 k hk).trans_lt hρ
  set lam : ℂ → ℂ →L[ℝ] ℝ := fun ζ => (subForm l α (Function.update x i ζ)).comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℂ) i) with hlam
  have hupdD : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, Function.update x i ζ ∈ polydisc n := by
    intro ζ hζ k _
    by_cases hk : k = i
    · subst hk; rwa [Function.update_self]
    · rw [Function.update_of_ne hk, mem_ball_zero_iff]
      exact (g2 k hk).trans_lt hρ
  -- the density of the curvature of `lam`
  have hdens : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, extD lam ζ 1 I =
      traceForm (pinFam M.toLineData W N a χ (others χ Y i x)) (3 ^ R.g) ζ 1 I -
        traceForm (pinFam M.toLineData W N a χ Z) (3 ^ R.g) ζ 1 I := by
    intro ζ hζ
    rw [e2 ζ hζ, subForm_extD hl hα.1 (hupdD ζ hζ), hlT _ (hupdD ζ hζ),
      hg.traceForm_single hχ hdisc (Y := Y) (by rw [hY]) i (hupdD ζ hζ), ← calibration_extD hα hζ]
    congr 1
    rw [Finset.sum_eq_single i]
    · rw [Function.update_self, Pi.single_eq_same, Pi.single_eq_same]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk]
      simp [extD]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hstokes := stokes_disc Metric.isOpen_ball e1 hs hBO
  have hleft : ∫ t in (0 : ℝ)..1, lam (x j + s * exp (2 * Real.pi * I * t))
      (2 * Real.pi * I * s * exp (2 * Real.pi * I * t)) =
      ∫ t in (0 : ℝ)..1, subForm l α (Function.update x i (x j + s * exp (2 * Real.pi * I * t)))
        (Pi.single i (2 * Real.pi * I * s * exp (2 * Real.pi * I * t))) := rfl
  rw [← hleft, hstokes]
  -- the other pins
  have hoth : others χ Y i x = Finsupp.single (χ.symm (x j)) 1 +
      (∑ k ∈ (Finset.univ.erase i).erase j, Finsupp.single (χ.symm (x k)) 1 + Y) := by
    rw [others, ← add_assoc, Finset.add_sum_erase _ (fun k => Finsupp.single (χ.symm (x k)) 1)
      (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
  have hodeg := others_degree χ Y i x
  have hodeg' : (∑ k ∈ (Finset.univ.erase i).erase j, Finsupp.single (χ.symm (x k)) 1 + Y).degree = k := by
    have h1 := congrArg Finsupp.degree hoth
    rw [map_add, Finsupp.degree_single] at h1
    omega
  obtain ⟨z₀, hz₀, hint⟩ := H₁ M ((le_max_left _ _).trans hM) N hN' F W a _ Z hodeg' hZ (x j) (g2 j hij.symm)
    (remote_pins hdisc hYs _ (fun k hk => (g2 k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))).trans_lt
      hρ) fun k hk => by
        have := g3 k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)
        linarith)
    (remote_out hdisc hZs _ _)
  rw [← hoth] at hint
  have hin : Metric.ball z₀ τ ⊆ Metric.ball (x j) s := fun ζ hζ => by
    rw [mem_ball_iff_norm] at hζ ⊢
    calc ‖ζ - x j‖ = ‖(ζ - z₀) - (x j - z₀)‖ := by congr 1; ring
      _ ≤ ‖ζ - z₀‖ + ‖x j - z₀‖ := norm_sub_le _ _
      _ < s := by linarith
  have hin' : Metric.ball (x j) s ⊆ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_closedBall.trans hBO
  rw [← setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ζ hζ => hdens ζ (hin' (hin hζ))] at hint
  have hgc : ContinuousOn (fun ζ => extD lam ζ 1 I) (Metric.closedBall (x j) s) := by
    have h1 := (e1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).mono hBO
    exact ((h1.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
      ((h1.clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hgi : IntegrableOn (fun ζ => extD lam ζ 1 I) (Metric.ball (x j) s) :=
    (hgc.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  have hsplit := integral_inter_add_sdiff (Metric.isOpen_ball (x := z₀) (ε := τ)).measurableSet hgi
  rw [inter_eq_self_of_subset_right hin] at hsplit
  have hvol : volume.real (Metric.ball (x j) s \ Metric.ball z₀ τ) ≤ 4 := by
    have h1 : volume.real (Metric.ball (x j) s \ Metric.ball z₀ τ) ≤ volume.real (Metric.ball (x j) s) :=
      measureReal_mono sdiff_subset (measure_ball_lt_top).ne
    have h2 : volume.real (Metric.ball (x j) s) = Real.pi * s ^ 2 := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hs.le]
      simp [mul_comm]
    have h3 : s ^ 2 ≤ 1 := by nlinarith
    have h4 := Real.pi_lt_four
    rw [h2] at h1
    nlinarith [Real.pi_pos]
  have hrest : ‖∫ ζ in Metric.ball (x j) s \ Metric.ball z₀ τ, extD lam ζ 1 I‖ ≤ C₂ / M.L ^ m *
      volume.real (Metric.ball (x j) s \ Metric.ball z₀ τ) := by
    refine norm_setIntegral_le_of_norm_le_const
      ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top) fun ζ hζ => ?_
    rw [hdens ζ (hin' hζ.1), Real.norm_eq_abs]
    have hζs : ‖ζ - x j‖ < s := mem_ball_iff_norm.1 hζ.1
    have hζτ : τ ≤ ‖ζ - z₀‖ := by
      have := hζ.2
      rw [mem_ball_iff_norm, not_lt] at this
      exact this
    refine H₂ M ((le_max_left _ _).trans ((le_max_right _ _).trans hM)) N hN' F W a _ Z (by omega) hZ ζ
      (hball ζ (Metric.ball_subset_closedBall hζ.1)) ?_ (remote_out hdisc hZs _ _)
    refine remote_pins hdisc hYs _ (fun k hk => (g2 k (Finset.ne_of_mem_erase hk)).trans_lt hρ) fun k hk => ?_
    by_cases hkj : k = j
    · subst hkj
      have : ‖ζ - z₀‖ ≤ ‖x k - ζ‖ + ‖x k - z₀‖ := by
        calc ‖ζ - z₀‖ = ‖(x k - z₀) - (x k - ζ)‖ := by congr 1; ring
          _ ≤ ‖x k - z₀‖ + ‖x k - ζ‖ := norm_sub_le _ _
          _ = _ := add_comm _ _
      linarith
    · have h1 := g3 k (Finset.ne_of_mem_erase hk) hkj
      have : ‖x k - x j‖ ≤ ‖x k - ζ‖ + ‖ζ - x j‖ := by
        calc ‖x k - x j‖ = ‖(x k - ζ) + (ζ - x j)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      linarith
  rw [← hsplit]
  have hC₂L : 0 ≤ C₂ / M.L ^ m := by positivity
  rw [Real.norm_eq_abs] at hrest
  calc |(∫ ζ in Metric.ball z₀ τ, extD lam ζ 1 I) +
        (∫ ζ in Metric.ball (x j) s \ Metric.ball z₀ τ, extD lam ζ 1 I) - 1 / 3|
      = |((∫ ζ in Metric.ball z₀ τ, extD lam ζ 1 I) - 1 / 3) +
        ∫ ζ in Metric.ball (x j) s \ Metric.ball z₀ τ, extD lam ζ 1 I| := by congr 1; ring
    _ ≤ C₁ / M.L ^ m + C₂ / M.L ^ m * 4 := (abs_add_le _ _).trans (add_le_add hint
        (hrest.trans (mul_le_mul_of_nonneg_left hvol hC₂L)))
    _ = _ := by ring

end Small

end BraidTransport

/-- **Invariant primitives.** Let `Φ` be a smooth family of projections of finite rank on `Dⁿ` that does not
change when the points are permuted. Its trace form has a primitive that is invariant under
permutations. -/
theorem exists_symm_primitive {n : ℕ} {Φ : (Fin n → ℂ) → F →L[ℂ] F}
    (hΦ : ContDiffOn ℝ ∞ Φ (polydisc n)) (hP : ∀ x ∈ polydisc n, IsStarProjection (Φ x))
    (hf : ∀ x ∈ polydisc n, FiniteDimensional ℂ (LinearMap.range (Φ x : F →ₗ[ℂ] F)))
    (hσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ), Φ (x ∘ σ) = Φ x) (r : ℕ) :
    ∃ l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ, ContDiffOn ℝ ∞ l (polydisc n) ∧ SymmForm l ∧
      ∀ x ∈ polydisc n, ∀ u v, extD l x u v = traceForm Φ r x u v := by
  obtain ⟨l, hl, hlT⟩ := BraidTransport.exists_primitive (BraidTransport.isOpen_polydisc n)
    (BraidTransport.convex_polydisc n) (T := traceForm Φ r) fun x₀ hx₀ =>
      BraidTransport.exists_local_primitive (BraidTransport.isOpen_polydisc n) hΦ hP hx₀ (hf x₀ hx₀) r
  exact BraidTransport.exists_symm hl hlT fun σ x hx u v => BraidTransport.traceForm_perm hΦ hσ r σ hx u v

/-- **A straight exchange** of two points has the identity as its transport, and an invariant form has the
integral zero along it. -/
theorem exchange_transport {n : ℕ} {Φ : (Fin n → ℂ) → F →L[ℂ] F}
    (hΦ : ContDiffOn ℝ ∞ Φ (polydisc n)) (hP : ∀ x ∈ polydisc n, IsStarProjection (Φ x))
    (hσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ), Φ (x ∘ σ) = Φ x) {l : (Fin n → ℂ) →
      (Fin n → ℂ) →L[ℝ] ℝ} (hl : SymmForm l) (hlc : ContinuousOn l (polydisc n)) {x : Fin n → ℂ}
    (hx : x ∈ polydisc n) (i j : Fin n) :
    let path := fun t : ℝ => x + (t : ℂ) • (x ∘ Equiv.swap i j - x)
    (∀ ψ, IsParallel (fun t => Φ (path t)) ψ → ψ 1 = ψ 0) ∧
      ∫ t in (0 : ℝ)..1, l (path t) (x ∘ Equiv.swap i j - x) = 0 :=
  ⟨fun _ h => BraidTransport.exchange_parallel hP hσ hx i j h,
    BraidTransport.exchange_integral hl x i j⟩

/-- **Transport along a braid**, for a family of projections of rank `r` on `Dⁿ` that is invariant under
permutations, and whose curvature is a scalar up to `ε` on compact parts of `Dⁿ`: it is the exponential of the
integral of an invariant primitive of the trace form. The constants depend only on the bounds for the
braid. -/
theorem braid_transport (n : ℕ) {s₀ ρ₀ B : ℝ} (hs : 0 < s₀) (hρ : ρ₀ < 1) : ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧
    0 < C ∧ ∀ β : Braid n, β.Within s₀ ρ₀ B → ∀ (F : Type)
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (Φ : (Fin n → ℂ) → F →L[ℂ] F)
    (r : ℕ) (l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ) (ε : ℝ), 0 ≤ ε → 0 < r →
    ContDiffOn ℝ ∞ Φ (polydisc n) → (∀ x ∈ polydisc n, IsStarProjection (Φ x)) →
    (∀ x ∈ polydisc n, Module.finrank ℂ (LinearMap.range (Φ x : F →ₗ[ℂ] F)) = r) →
    (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ), Φ (x ∘ σ) = Φ x) → ContDiffOn ℝ ∞ l (polydisc n) →
    SymmForm l → (∀ x ∈ polydisc n, ∀ u v, extD l x u v = traceForm Φ r x u v) →
    (∀ x, (∀ i, ‖x i‖ ≤ ρ) → ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ‖chern Φ x u v - (traceForm Φ r x u v : ℂ) • Φ x‖ ≤ ε) →
    ∀ ψ, IsParallel (fun t => Φ (fun i => β.x i t)) ψ →
      ‖ψ 1 - exp (2 * Real.pi * I * β.integral l) • ψ 0‖ ≤ C * ε * ‖ψ 0‖ := by
  classical
  obtain ⟨H, hH⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 (by simp))
  choose L hL using BraidTransport.exists_swaps (n := n)
  set B' : ℝ := max B 0 with hB'
  set C : ℝ := 2 * Real.pi * (B' * (H * 2) + ∑ σ, ((L σ).length : ℝ) * (2 * (H * 2))) + 1 with hC
  have hsum0 : ∀ σ, 0 ≤ ((L σ).length : ℝ) * (2 * (H * 2)) := fun σ => by positivity
  have hsum : 0 ≤ ∑ σ, ((L σ).length : ℝ) * (2 * (H * 2)) := Finset.sum_nonneg fun σ _ => hsum0 σ
  have hB0 : 0 ≤ B' := le_max_right _ _
  have hπ := Real.pi_pos
  refine ⟨max ρ₀ (1 / 2), C, by positivity, max_lt hρ (by norm_num), by positivity, ?_⟩
  intro β hβ F _ _ _ Φ r l ε hε0 _ hΦ hP _ hσ hl hls hlT hcurv ψ hψ
  set ρ : ℝ := max ρ₀ (1 / 2) with hρdef
  have hρ1 : ρ < 1 := max_lt hρ (by norm_num)
  have hO := BraidTransport.isOpen_polydisc n
  have hco := BraidTransport.convex_polydisc n
  have hDO := BraidTransport.closedPoly_subset (n := n) hρ1
  have hD : ∀ t ∈ Icc (0 : ℝ) 1, BraidForm.pos β t ∈ BraidTransport.closedPoly n ρ := fun t ht i =>
    ((hβ.1 t ht).1 i).trans (le_max_left _ _)
  have hcurv' : ∀ x ∈ BraidTransport.closedPoly n ρ, ∀ u w, ‖curvature Φ x u w -
      (-(2 * Real.pi * I) * (extD l x u w : ℝ) : ℂ) • Φ x‖ ≤ 2 * Real.pi * ε * ‖u‖ * ‖w‖ := fun x hx =>
    BraidTransport.curvature_scale fun u v hu hv => by
      rw [hlT x (hDO hx)]
      exact hcurv x hx u v hu hv
  have hcD := hD 0 (by simp)
  have hv : Φ (BraidForm.pos β 0) (ψ 0) = ψ 0 := hψ.2.1 0 (by simp)
  obtain ⟨Y, hY⟩ := BraidTransport.exists_radial hO hco hΦ (hDO hcD) (ψ 0)
  obtain ⟨σ, hσβ⟩ := β.perm
  have h1 : BraidForm.pos β 1 = BraidForm.pos β 0 ∘ ((L σ).map fun p => Equiv.swap p.1 p.2).prod := by
    rw [← hL σ]
    funext i
    exact hσβ i
  have horb := BraidTransport.orbit_transport hΦ hP hσ hl hls hρ1 (by positivity) hcurv' hH hcD hv hY
    (L σ)
  have hstart := BraidTransport.orbit_transport hΦ hP hσ hl hls hρ1 (by positivity) hcurv' hH hcD hv hY
    []
  rw [← h1] at horb
  have hdiam : ∀ x ∈ BraidTransport.closedPoly n ρ, ‖x - BraidForm.pos β 0‖ ≤ 2 := fun x hx =>
    (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
      have h1 := norm_sub_le (x i) (BraidForm.pos β 0 i)
      have h2 := hx i
      have h3 := hcD i
      rw [Pi.sub_apply]
      linarith
  have hcone := BraidTransport.cone_transport hO hco hΦ hP hl hDO (BraidTransport.convex_closedPoly n ρ) hcD
    hY hv (by positivity) hB0 hcurv' hH hdiam (γ' := BraidForm.vel β) (BraidForm.pos_continuousOn β) hD
    β.corners (fun t ht htc => ⟨contDiffAt_pi.2 fun i =>
        (β.smooth i t (Ioo_subset_Icc_self ht) htc).of_le (by simp),
      BraidForm.hasDerivAt_pos β (Ioo_subset_Icc_self ht) htc,
      (pi_norm_le_iff_of_nonneg hB0).2 fun i =>
        (hβ.2 i t (Ioo_subset_Icc_self ht) htc).trans (le_max_left _ _)⟩)
    (BraidForm.measurable_vel β).aestronglyMeasurable hψ (w := 1) norm_one
  have hint : ∫ t in (0 : ℝ)..1, l (BraidForm.pos β t) (BraidForm.vel β t) = β.integral l := rfl
  rw [hint, one_mul, one_mul] at hcone
  simp only [List.map_nil, List.prod_nil, Equiv.Perm.coe_one, Function.comp_id, List.length_nil,
    Nat.cast_zero, zero_mul] at hstart
  set z : F := exp (2 * Real.pi * I * (-BraidForm.seg l (BraidForm.pos β 0) (BraidForm.pos β 1) : ℝ)) •
    Y (BraidForm.pos β 1) 1 with hz
  have hphase : ‖exp (2 * Real.pi * I * β.integral l)‖ = 1 := by
    have : (2 * Real.pi * I * β.integral l : ℂ) = ((2 * Real.pi * β.integral l : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, norm_exp_ofReal_mul_I]
  have hsplit : exp (2 * Real.pi * I * ((β.integral l - BraidForm.seg l (BraidForm.pos β 0)
      (BraidForm.pos β 1) : ℝ) : ℂ)) • Y (BraidForm.pos β 1) 1 = exp (2 * Real.pi * I * β.integral l) • z := by
    rw [hz, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hsplit] at hcone
  have hfin : ψ 1 - exp (2 * Real.pi * I * β.integral l) • ψ 0 =
      (ψ 1 - exp (2 * Real.pi * I * β.integral l) • z) -
        exp (2 * Real.pi * I * β.integral l) • (ψ 0 - z) := by
    rw [smul_sub]
    abel
  rw [hfin]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, hphase, one_mul]
  have hσle : ((L σ).length : ℝ) * (2 * (H * 2)) ≤ ∑ σ, ((L σ).length : ℝ) * (2 * (H * 2)) :=
    Finset.single_le_sum (fun σ _ => hsum0 σ) (Finset.mem_univ σ)
  have hψ0 := norm_nonneg (ψ 0)
  have hεψ : 0 ≤ ε * ‖ψ 0‖ := by positivity
  calc ‖ψ 1 - exp (2 * Real.pi * I * β.integral l) • z‖ + ‖ψ 0 - z‖
      ≤ 2 * Real.pi * ε * B' * (H * 2) * ‖ψ 0‖ +
        (L σ).length * (2 * Real.pi * ε * 2 * (H * 2) * ‖ψ 0‖) := by
        refine add_le_add (hcone.trans ?_) horb
        linarith
    _ = 2 * Real.pi * (B' * (H * 2) + (L σ).length * (2 * (H * 2))) * (ε * ‖ψ 0‖) := by ring
    _ ≤ C * (ε * ‖ψ 0‖) := by
        refine mul_le_mul_of_nonneg_right ?_ hεψ
        rw [hC]
        have := mul_le_mul_of_nonneg_left hσle (by positivity : 0 ≤ 2 * Real.pi)
        linarith
    _ = _ := by ring

namespace BraidTransport

/-! ### Braiding from the mass of a collision -/

section Braiding

variable {n : ℕ}

theorem exp_phase_sub_le (x y : ℝ) :
    ‖exp (2 * Real.pi * I * x) - exp (2 * Real.pi * I * y)‖ ≤ 2 * Real.pi * |x - y| := by
  have h1 : exp (2 * Real.pi * I * x) - exp (2 * Real.pi * I * y) =
      exp (2 * Real.pi * I * y) * (exp (I * (2 * Real.pi * (x - y) : ℝ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h1, norm_mul, BraidForm.exp_turn_norm, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
  rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), Real.norm_eq_abs]

/-- The integral of the calibrated form along a braid. -/
theorem integral_subForm (β : Braid n) {s₀ ρ₀ B : ℝ} (hβ : β.Within s₀ ρ₀ B)
    {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {α : ℂ → ℂ →L[ℝ] ℝ} (hl : ContinuousOn l (polydisc n))
    (hα : ContinuousOn α (Metric.ball 0 1)) : β.integral (subForm l α) =
      β.integral l - ∑ i, ∫ t in (0 : ℝ)..1, α (β.x i t) (deriv (β.x i) t) := by
  have h1 : IntervalIntegrable (fun t => l (BraidForm.pos β t) (BraidForm.vel β t)) volume 0 1 :=
    BraidForm.intervalIntegrable_form (B := max B 0) zero_le_one
      (hl.comp (BraidForm.pos_continuousOn β) fun t ht i _ => β.mem i t ht)
      (BraidForm.measurable_vel β).aestronglyMeasurable β.corners fun t ht htc =>
        (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i =>
          (hβ.2 i t (Ioo_subset_Icc_self ht) htc).trans (le_max_left _ _)
  have h2 : ∀ i, IntervalIntegrable (fun t => α (β.x i t) (deriv (β.x i) t)) volume 0 1 := fun i =>
    BraidForm.intervalIntegrable_form zero_le_one (hα.comp (β.cont i) fun t ht => β.mem i t ht)
      (measurable_deriv _).aestronglyMeasurable β.corners fun t ht htc =>
        hβ.2 i t (Ioo_subset_Icc_self ht) htc
  have h3 : β.integral (subForm l α) = ∫ t in (0 : ℝ)..1, (l (BraidForm.pos β t) (BraidForm.vel β t) -
      ∑ i, α (β.x i t) (deriv (β.x i) t)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact subForm_apply _ _
  have h4 : IntervalIntegrable (fun t => ∑ i, α (β.x i t) (deriv (β.x i) t)) volume 0 1 := by
    have h5 := IntervalIntegrable.sum Finset.univ fun i _ => h2 i
    have h6 : (∑ i, fun t => α (β.x i t) (deriv (β.x i) t)) =
        fun t => ∑ i, α (β.x i t) (deriv (β.x i) t) := by
      funext t
      rw [Finset.sum_apply]
    rwa [h6] at h5
  rw [h3, intervalIntegral.integral_sub h1 h4, intervalIntegral.integral_finsetSum fun i _ => h2 i]
  rfl

theorem discPlot_perm {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    (M : LineData X) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F) (N : ℕ) (a : closedForms X) (χ : OpenPartialHomeomorph X ℂ) (Y : X →₀ ℕ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ) :
    M.discPlot W N a χ Y (x ∘ σ) = M.discPlot W N a χ Y x := by
  rw [LineData.discPlot, LineData.discPlot, divisor, divisor]
  congr 2
  exact Equiv.sum_comp σ fun i => Finsupp.single (χ.symm (x i)) 1

/-- **Braiding from protection and the mass of a collision.** -/
theorem braiding_of_mass (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ)
    (h : ∀ k', Protected R A k') (hmass : ∀ k', CollisionMass R A k') (k n : ℕ)
    (χ : OpenPartialHomeomorph R.X ℂ) (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) {s₀ ρ₀ B : ℝ} (hs : 0 < s₀) (hρ : ρ₀ < 1) (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ (β : Braid n) (b : ℤ), β.Within s₀ ρ₀ B → β.HasExponent b →
      ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (Y Z : R.X →₀ ℕ), n + Y.degree = k →
      1 + Z.degree = k → (∀ q ∈ Y.support, q ∉ χ.source) → (∀ q ∈ Z.support, q ∉ χ.source) →
      ∃ α, M.IsCalibration W N a χ Z α ∧
      ∀ α, M.IsCalibration W N a χ Z α →
      ∀ ψ₀ ∈ M.ground W a (divisor (fun i => χ.symm (β.x i 0)) + Y) N, ∃ ψ : ℝ → F, ψ 0 = ψ₀ ∧
        IsParallel (fun t => M.P W a (divisor (fun i => χ.symm (β.x i t)) + Y) N) ψ ∧
        ‖ψ 1 - (exp (I * Real.pi * b / 3) *
          exp (2 * Real.pi * I * ∑ i, ∫ t in (0 : ℝ)..1, α (β.x i t) (deriv (β.x i) t))) • ψ₀‖ ≤
            C / M.L ^ m * ‖ψ₀‖ := by
  by_cases hk : n ≤ k ∧ 1 ≤ k
  swap
  · exact ⟨0, 0, fun β b _ _ M _ N _ F _ _ _ W a Y Z hY hZ => absurd ⟨by omega, by omega⟩ hk⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk.1
  obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hk.2
  obtain ⟨ρ₁, s₁, C₁, hρ₁, hρ₁', hs₁, hC₁, H₁⟩ := braid_integral n (B := B) hs hρ
  obtain ⟨ρ₂, C₂, hρ₂, hρ₂', hC₂, H₂⟩ := braid_transport n (B := B) hs hρ
  obtain ⟨C₃, L₃, hC₃, H₃⟩ := response_disc F2 KZ R A n d (h _) hχ hdisc hρ₂' one_pos m
  obtain ⟨C₄, L₄, hC₄, H₄⟩ := closed_small F2 KZ R A n d k' hk' h hχ hdisc hρ₁' hs₁ m
  obtain ⟨L₆, hgood⟩ := exists_goodSys F2 KZ R A (n + d)
  -- the periods, also if there is no second pin
  obtain ⟨C₅, L₅, hC₅, H₅⟩ : ∃ C L₀ : ℝ, 0 ≤ C ∧ ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N (n + d) →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (Y Z : R.X →₀ ℕ), Y.degree = d → Z.degree = k' →
      (∀ q ∈ Y.support, q ∉ χ.source) → (∀ q ∈ Z.support, q ∉ χ.source) →
      ∀ (l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ) (α : ℂ → ℂ →L[ℝ] ℝ), ContDiffOn ℝ ∞ l (polydisc n) →
      (∀ x ∈ polydisc n, ∀ u v, extD l x u v = traceForm (M.discPlot W N a χ Y) (3 ^ R.g) x u v) →
      M.IsCalibration W N a χ Z α →
      ∀ (i j : Fin n) (x : Fin n → ℂ), i ≠ j →
        (∀ t : ℝ, Function.update x i (x j + s₁ * exp (2 * Real.pi * I * t)) ∈ separated n ρ₁ s₁) →
        |(∫ t in (0 : ℝ)..1, subForm l α (Function.update x i (x j + s₁ * exp (2 * Real.pi * I * t)))
          (Pi.single i (2 * Real.pi * I * s₁ * exp (2 * Real.pi * I * t)))) - 1 / 3| ≤ C / M.L ^ m := by
    rcases k' with _ | k''
    · refine ⟨0, 0, le_rfl, fun M _ N _ F _ _ _ W a Y Z _ _ _ _ l α _ _ _ i j x hij => ?_⟩
      exact absurd (Fin.ext (by omega)) hij
    · exact period_small F2 KZ R A n d k'' hk' h (hmass _) hχ hdisc hρ₁' hs₁ m
  refine ⟨C₂ * C₃ + 2 * Real.pi * (C₁ * (C₄ + C₅)), max (max L₃ L₄) (max L₅ L₆),
    fun β b hβ hb M hM N hN F _ _ _ W a Y Z hY hZ hYs hZs => ?_⟩
  have hYd : Y.degree = d := by omega
  have hZd : Z.degree = k' := by omega
  have hg := hgood M ((le_max_right _ _).trans ((le_max_right _ _).trans hM)) N hN F W a
  have hLm : 0 < M.L ^ m := pow_pos M.L_pos m
  obtain ⟨α₀, hα₀⟩ := exists_calibration hg hχ hdisc hZ
  refine ⟨α₀, hα₀, fun α hα ψ₀ hψ₀ => ?_⟩
  have hsm := hg.disc_smooth hχ hdisc (n := n) (Y := Y) hY
  have hP : ∀ x ∈ polydisc n, IsStarProjection (M.discPlot W N a χ Y x) := fun x _ =>
    isStarProjection_P _ _ _ _ _
  have hdeg : ∀ x : Fin n → ℂ, (divisor (fun i => χ.symm (x i)) + Y).degree = n + d := fun x => by
    rw [map_add, degree_divisor, hYd]
  have hperm := discPlot_perm (n := n) M.toLineData W N a χ Y
  obtain ⟨l, hl, hls, hlT⟩ := exists_symm_primitive hsm hP (fun x _ => hg.finite (hdeg x)) hperm (3 ^ R.g)
  -- the parallel curve
  have hψ₀' : M.discPlot W N a χ Y (BraidForm.pos β 0) ψ₀ = ψ₀ :=
    Submodule.starProjection_eq_self_iff.2 (Submodule.le_topologicalClosure _ hψ₀)
  obtain ⟨ψ, hψ, hψ0⟩ := exists_transport (isOpen_polydisc n) hsm hP (γ' := BraidForm.vel β)
    (B := max B 0) (BraidForm.pos_continuousOn β) (fun t ht i _ => β.mem i t ht) β.corners
    (fun t ht htc => ⟨contDiffAt_pi.2 fun i => (β.smooth i t (Ioo_subset_Icc_self ht) htc).of_le (by simp),
      BraidForm.hasDerivAt_pos β (Ioo_subset_Icc_self ht) htc,
      (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i =>
        (hβ.2 i t (Ioo_subset_Icc_self ht) htc).trans (le_max_left _ _)⟩) hψ₀'
  refine ⟨ψ, hψ0, hψ, ?_⟩
  -- the transport is the exponential of the integral of `l`
  have ht1 := H₂ β hβ F (M.discPlot W N a χ Y) (3 ^ R.g) l (C₃ / M.L ^ m) (by positivity) (by positivity)
    hsm hP (fun x _ => hg.rank _ (hdeg x)) hperm hl hls hlT
    (fun x hx => (H₃ M ((le_max_left _ _).trans ((le_max_left _ _).trans hM)) N hN F W a Y hYd x hx).1) ψ hψ
  -- the integral of the calibrated form is `b / 6`
  have hsub := subForm_contDiffOn (α := α) hl hα.1
  have h4 := H₄ M ((le_max_right _ _).trans ((le_max_left _ _).trans hM)) N hN F W a Y Z hYd hZd hYs hZs l α
    hl hlT hα
  have h5 := H₅ M ((le_max_left _ _).trans ((le_max_right _ _).trans hM)) N hN F W a Y Z hYd hZd hYs hZs l α
    hl hlT hα
  have he₄ : C₄ / M.L ^ m ≤ (C₄ + C₅) / M.L ^ m := div_le_div_of_nonneg_right (by linarith) hLm.le
  have he₅ : C₅ / M.L ^ m ≤ (C₄ + C₅) / M.L ^ m := div_le_div_of_nonneg_right (by linarith) hLm.le
  have hb1 := H₁ β b hβ hb (subForm l α) (1 / 3) ((C₄ + C₅) / M.L ^ m) (by positivity) hsub
    (subForm_symm hls) (fun x hx u v hu hv => (h4 x hx u v hu hv).trans he₄)
    (fun i j x hij hx => by
      have hi := (BraidForm.circle_continuous hρ₁' hs₁ (hsub.mono inter_subset_left) hx).intervalIntegrable
        (μ := volume) 0 1
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const,
        sub_zero, one_smul]
      exact (h5 i j x hij hx).trans he₅)
  rw [integral_subForm β hβ hl.continuousOn hα.1.continuousOn] at hb1
  set S : ℝ := ∑ i, ∫ t in (0 : ℝ)..1, α (β.x i t) (deriv (β.x i) t)
  have hscal : exp (I * Real.pi * b / 3) * exp (2 * Real.pi * I * (S : ℂ)) =
      exp (2 * Real.pi * I * ((1 / 3 * b / 2 + S : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hgoal : ‖ψ 1 - (exp (I * Real.pi * b / 3) * exp (2 * Real.pi * I * (S : ℂ))) • ψ₀‖ ≤
      (C₂ * C₃ + 2 * Real.pi * (C₁ * (C₄ + C₅))) / M.L ^ m * ‖ψ₀‖ := by
    rw [hscal]
    rw [hψ0] at ht1
    have hph := exp_phase_sub_le (β.integral l) (1 / 3 * b / 2 + S)
    have hb2 : |β.integral l - (1 / 3 * b / 2 + S)| ≤ C₁ * ((C₄ + C₅) / M.L ^ m) := by
      refine le_trans (le_of_eq ?_) hb1
      congr 1
      ring
    have hsplit : ψ 1 - exp (2 * Real.pi * I * ((1 / 3 * b / 2 + S : ℝ) : ℂ)) • ψ₀ =
        (ψ 1 - exp (2 * Real.pi * I * β.integral l) • ψ₀) +
          (exp (2 * Real.pi * I * β.integral l) - exp (2 * Real.pi * I * ((1 / 3 * b / 2 + S : ℝ) : ℂ))) •
            ψ₀ := by
      rw [sub_smul]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have hπ := Real.pi_pos
    calc _ ≤ C₂ * (C₃ / M.L ^ m) * ‖ψ₀‖ + 2 * Real.pi * (C₁ * ((C₄ + C₅) / M.L ^ m)) * ‖ψ₀‖ := by
          refine add_le_add ht1 (mul_le_mul_of_nonneg_right (hph.trans ?_) (norm_nonneg _))
          exact mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = _ := by ring
  exact hgoal

/-- **The mass of a collision is one third**: the property `CollisionMass` holds for every surface on
which all sectors are protected. -/
theorem collisionMass_of_protected (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ)
    (k : ℕ) (h : ∀ k', Protected R A k') : CollisionMass R A k :=
  fun χ hχ hdisc _ hr hr' K hK hKr m => collision_mass F2 KZ R A k h χ hχ hdisc hr hr' K hK hKr m

end Braiding

end BraidTransport

/-- **Braiding from protection.** The statement of Theorem 9.3, with constants that depend only on the bounds
for the braid. -/
theorem braiding_of_protected (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ)
    (h : ∀ k', Protected R A k') (k n : ℕ) (χ : OpenPartialHomeomorph R.X ℂ) (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) {s₀ ρ₀ B : ℝ} (hs : 0 < s₀) (hρ : ρ₀ < 1) (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ (β : Braid n) (b : ℤ), β.Within s₀ ρ₀ B → β.HasExponent b →
      ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (Y Z : R.X →₀ ℕ), n + Y.degree = k →
      1 + Z.degree = k → (∀ q ∈ Y.support, q ∉ χ.source) → (∀ q ∈ Z.support, q ∉ χ.source) →
      ∃ α, M.IsCalibration W N a χ Z α ∧
      ∀ α, M.IsCalibration W N a χ Z α →
      ∀ ψ₀ ∈ M.ground W a (divisor (fun i => χ.symm (β.x i 0)) + Y) N, ∃ ψ : ℝ → F, ψ 0 = ψ₀ ∧
        IsParallel (fun t => M.P W a (divisor (fun i => χ.symm (β.x i t)) + Y) N) ψ ∧
        ‖ψ 1 - (exp (I * Real.pi * b / 3) *
          exp (2 * Real.pi * I * ∑ i, ∫ t in (0 : ℝ)..1, α (β.x i t) (deriv (β.x i) t))) • ψ₀‖ ≤
            C / M.L ^ m * ‖ψ₀‖ :=
  BraidTransport.braiding_of_mass F2 KZ R A h
    (fun k' => BraidTransport.collisionMass_of_protected F2 KZ R A k' h) k n χ hχ hdisc hs hρ m

end LaughlinBerry
