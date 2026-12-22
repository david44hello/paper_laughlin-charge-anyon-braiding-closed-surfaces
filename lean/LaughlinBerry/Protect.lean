-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.HigherGenus

@[expose] public section

/-!
# Flux loops and protection

* `exists_loopOp`: the transport around a loop of fluxes is a unitary operator on the ground space.
* `loops_of_curv`: if the curvature over the square of two loops is a scalar up to `ε`, the two loops commute
  up to a phase and an error of the order `ε`.
* `protection_of_near`: if the curvature of one line is nearly a scalar, every measurement in a disc is a
  scalar on its ground space, up to rapidly small errors.
* `protection_of_scalar`: if the curvature tends to a scalar, every measurement in a disc is a scalar on the
  ground space, up to rapidly small errors.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

namespace Protect

/-! ### Gauges -/

section gauges

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {a b : closedForms X} {G G' : X → ℂ}

theorem gauge_diffAt (h : IsGauge a G) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {z : ℂ}
    (hz : z ∈ χ.target) : DifferentiableAt ℝ (fun ζ => G (χ.symm ζ)) z :=
  ((h.2.1 χ hχ).contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp)

theorem gauge_ne (h : IsGauge a G) (x : X) : G x ≠ 0 := by
  rw [← norm_ne_zero_iff, h.1]
  exact one_ne_zero

theorem gauge_mul (h : IsGauge a G) (h' : IsGauge b G') : IsGauge (a + b) fun x => G x * G' x := by
  refine ⟨fun x => by rw [norm_mul, h.1, h'.1, one_mul], fun χ hχ => (h.2.1 χ hχ).mul (h'.2.1 χ hχ),
    fun χ hχ z hz => ?_⟩
  have h1 := dbarC_mul (gauge_diffAt h hχ hz) (gauge_diffAt h' hχ hz)
  have h2 : (a + b).1 χ z = a.1 χ z + b.1 χ z := rfl
  rw [h1, h.2.2 χ hχ z hz, h'.2.2 χ hχ z hz, h2]
  ring

theorem gauge_conj (h : IsGauge a G) : IsGauge (-a) fun x => conj (G x) := by
  refine ⟨fun x => by rw [RCLike.norm_conj, h.1], fun χ hχ => conjCLE.contDiff.comp_contDiffOn (h.2.1 χ hχ),
    fun χ hχ z hz => ?_⟩
  have h0 := gauge_diffAt h hχ hz
  have hc : DifferentiableAt ℝ (fun ζ => conj (G (χ.symm ζ))) z := conjCLE.differentiableAt.comp z h0
  have h1 := dbarC_mul h0 hc
  have h2 : (fun ζ => G (χ.symm ζ) * conj (G (χ.symm ζ))) = fun _ => (1 : ℂ) := by
    funext ζ
    rw [mul_conj, normSq_eq_norm_sq, h.1]
    simp
  have h3 : (-a).1 χ z = -a.1 χ z := rfl
  rw [h2, dbarC_const, h.2.2 χ hχ z hz] at h1
  rw [h3]
  apply mul_left_cancel₀ (gauge_ne h (χ.symm z))
  linear_combination -h1

/-- The gauge of an exact form. -/
theorem gauge_diff {f : X → ℝ} (h : IsDiff a f) : IsGauge a fun x => Twist.e (f x) := by
  refine ⟨fun x => Twist.norm_e _, fun χ hχ => Twist.contDiff_e.comp_contDiffOn (h.1 χ hχ),
    fun χ hχ z hz => ?_⟩
  have h1 : DifferentiableAt ℝ (fun ζ => f (χ.symm ζ)) z :=
    ((h.1 χ hχ).contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp)
  rw [Twist.dbarC_e h1, h.2 χ hχ z hz]

theorem gauge_continuous [IsManifold 𝓘(ℂ) ω X] (h : IsGauge a G) : Continuous G :=
  continuous_iff_continuousAt.2 fun x => Twist.continuousAt_of_chart (mem_chart_source ℂ x)
    ((h.2.1 _ (holChart_chartAt x)).contDiffAt
      ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))).continuousAt

end gauges

/-! ### The multiplication by a gauge -/

section mult

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] {M : LineData X}
  {a b : closedForms X} {G : X → ℂ} {V V' : M.Space ≃ₗᵢ[ℂ] M.Space}

theorem exists_isMul [BorelSpace X] [IsManifold 𝓘(ℂ) ω X] (M : LineData X) (hG : IsGauge b G) :
    ∃ V : M.Space ≃ₗᵢ[ℂ] M.Space, M.IsMul G V := by
  obtain ⟨V, hV⟩ := FluxCurv.exists_mul M (f := fun x => arg (G x) / (2 * Real.pi))
    ((Complex.measurable_arg.comp (gauge_continuous hG).measurable).div_const _)
  refine ⟨V, fun f => (hV f).trans (Filter.Eventually.of_forall fun x => ?_)⟩
  have h1 : exp (2 * Real.pi * I * ((arg (G x) / (2 * Real.pi) : ℝ) : ℂ)) = G x := by
    have h := Complex.norm_mul_exp_arg_mul_I (G x)
    rw [hG.1, ofReal_one, one_mul] at h
    conv_rhs => rw [← h]
    congr 1
    have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  simp only [h1]

theorem isMul_symm (hV : M.IsMul G V) (h1 : ∀ x, ‖G x‖ = 1) : M.IsMul (fun x => conj (G x)) V.symm := by
  intro f
  have h := hV (V.symm f)
  rw [V.apply_symm_apply] at h
  filter_upwards [h] with x hx
  rw [hx, ← mul_assoc, mul_comm (conj _), mul_conj, normSq_eq_norm_sq, h1]
  simp

theorem isMul_unique (h : M.IsMul G V) (h' : M.IsMul G V') : V = V' :=
  LinearIsometryEquiv.ext fun f => Lp.ext ((h f).trans (h' f).symm)

/-- The product of a section of the lowest level at `a` with the gauge of `b` is one at `a + b`. -/
theorem rep_mul (hG : IsGauge b G) (hV : M.IsMul G V) {f : M.Space} {s : M.E.ι → X → ℂ}
    (h : M.Rep a f s) : M.Rep (a + b) (V f) fun i x => G x * s i x := by
  obtain ⟨⟨hs, hs'⟩, hf⟩ := h
  refine ⟨⟨⟨fun i => (hG.2.1 _ (M.E.chart_hol i)).mul (hs.smooth i), fun i j x hx => ?_, fun i x hx => ?_⟩,
    fun i x hx => ?_⟩, ?_⟩
  · rw [hs.change i j x hx]; ring
  · rw [hs.zero i x hx, mul_zero]
  · have hz := (M.E.chart i).map_source hx
    have h1 := dbarC_mul (gauge_diffAt hG (M.E.chart_hol i) hz)
      (((hs.smooth i).contDiffAt ((M.E.chart i).open_target.mem_nhds hz)).differentiableAt (by simp))
    have h2 := hs' i x hx
    rw [HolLine.dbar_of_mem _ hx] at h2 ⊢
    have h3 : (a + b).1 (M.E.chart i) (M.E.chart i x) =
      a.1 (M.E.chart i) (M.E.chart i x) + b.1 (M.E.chart i) (M.E.chart i x) := rfl
    rw [h1, h2, hG.2.2 _ (M.E.chart_hol i) _ hz, h3, (M.E.chart i).left_inv hx]
    ring
  · filter_upwards [hV f, hf] with x h1 h2
    rw [h1, h2]
    simp only [LineData.flat]
    ring

theorem vanish_mul (hG : IsGauge b G) {s : M.E.ι → X → ℂ} {p : X} {m : ℕ} (h : M.VanishTo s p m) :
    M.VanishTo (fun i x => G x * s i x) p m := by
  refine Asymptotics.IsBigO.of_norm_left ?_
  refine (Asymptotics.IsBigO.norm_left h).congr_left fun x => ?_
  rw [norm_mul, hG.1, one_mul]

variable [IsManifold 𝓘(ℂ) ω X]

theorem map_Uvan (hG : IsGauge b G) (hV : M.IsMul G V) {D : X →₀ ℕ} {f : M.Space} (hf : f ∈ M.Uvan a D) :
    V f ∈ M.Uvan (a + b) D := by
  obtain ⟨s, h1, h2⟩ := (M.mem_Uvan_iff a D f).1 hf
  exact (M.mem_Uvan_iff _ D _).2 ⟨_, rep_mul hG hV h1, fun p => vanish_mul hG (h2 p)⟩

theorem symm_Uvan (hG : IsGauge b G) (hV : M.IsMul G V) {D : X →₀ ℕ} {f : M.Space}
    (hf : f ∈ M.Uvan (a + b) D) : V.symm f ∈ M.Uvan a D := by
  have h := map_Uvan (gauge_conj hG) (isMul_symm hV hG.1) hf
  rwa [add_neg_cancel_right] at h

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {W : FockRep M.Space F} {Γ : F ≃ₗᵢ[ℂ] F}

/-- The representatives of the value and of the first derivative at `a`, in terms of those at `a + b`. -/
theorem exists_jet (hG : IsGauge b G) (hV : M.IsMul G V) {i : M.E.ι} {x : X}
    (hx : x ∈ (M.E.chart i).source) {u₀ u₁ : M.Space} (hu : M.IsJet (a + b) i x u₀ u₁) :
    ∃ (w₀ w₁ : M.Space) (g d : ℂ), M.IsJet a i x w₀ w₁ ∧ V.symm u₀ = g • w₀ ∧
      V.symm u₁ = g • w₁ + d • w₀ := by
  obtain ⟨h0, h1, h2⟩ := hu
  set z := M.E.chart i x with hz
  have hzt : z ∈ (M.E.chart i).target := (M.E.chart i).map_source hx
  have hxz : (M.E.chart i).symm z = x := (M.E.chart i).left_inv hx
  set d := dC (fun ζ => G ((M.E.chart i).symm ζ)) z with hd
  have hg : G x ≠ 0 := gauge_ne hG x
  have hgc : conj (G x) ≠ 0 := (map_ne_zero _).2 hg
  have hin : ∀ u f : M.Space, ⟪V.symm u, f⟫_ℂ = ⟪u, V f⟫_ℂ := fun u f => by
    rw [← V.inner_map_map, V.apply_symm_apply]
  have key : ∀ f s, M.Rep a f s → ⟪V.symm u₀, f⟫_ℂ = G x * s i x ∧ ⟪V.symm u₁, f⟫_ℂ =
      d * s i x + G x * dC (fun ζ => s i ((M.E.chart i).symm ζ)) z := fun f s hf => by
    obtain ⟨e0, e1⟩ := h2 _ _ (rep_mul hG hV hf)
    refine ⟨(hin _ _).trans e0, (hin _ _).trans (e1.trans ?_)⟩
    have e2 := dC_mul (gauge_diffAt hG (M.E.chart_hol i) hzt)
      (((hf.1.1.smooth i).contDiffAt ((M.E.chart i).open_target.mem_nhds hzt)).differentiableAt (by simp))
    rw [e2, hxz]
  have m0 : V.symm u₀ ∈ M.U a := symm_Uvan hG hV h0
  have m1 : V.symm u₁ ∈ M.U a := symm_Uvan hG hV h1
  refine ⟨(conj (G x))⁻¹ • V.symm u₀, (conj (G x))⁻¹ • (V.symm u₁ - (conj d * (conj (G x))⁻¹) • V.symm u₀),
    conj (G x), conj d, ⟨Submodule.smul_mem _ _ m0, Submodule.smul_mem _ _
      (Submodule.sub_mem _ m1 (Submodule.smul_mem _ _ m0)), fun f s hf => ?_⟩, ?_, ?_⟩
  · obtain ⟨e0, e1⟩ := key f s hf
    simp only [inner_smul_left, inner_sub_left, e0, e1, map_inv₀, map_mul, conj_conj]
    constructor
    · field_simp
    · field_simp
      ring
  · rw [smul_smul, mul_inv_cancel₀ hgc, one_smul]
  · rw [smul_smul, mul_inv_cancel₀ hgc, one_smul, smul_smul, sub_add_cancel]

theorem ground_map (hG : IsGauge b G) (hV : M.IsMul G V) (hΓ : W.IsLift V Γ) {D : X →₀ ℕ} {N : ℕ} {ψ : F}
    (hψ : ψ ∈ M.ground W a D N) : Γ ψ ∈ M.ground W (a + b) D N := by
  obtain ⟨h1, h2, h3⟩ := hψ
  have hmove : ∀ (u : M.Space) (φ : F), W.a u (Γ φ) = Γ (W.a (V.symm u) φ) := fun u φ => by
    rw [hΓ.2, V.apply_symm_apply]
  refine ⟨(FockRep.IsLift.sector W hΓ N ψ).2 h1, fun f hf => ?_, fun i x hx u₀ u₁ hu => ?_⟩
  · rw [hmove, h2 _ ?_, map_zero]
    refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
    rw [← V.inner_map_map, V.apply_symm_apply]
    exact (Submodule.mem_orthogonal _ _).1 hf _ (map_Uvan hG hV hu)
  · obtain ⟨w₀, w₁, g, d, hw, e0, e1⟩ := exists_jet hG hV hx hu
    have h4 : W.a w₀ (W.a w₀ ψ) = 0 := by
      have h5 := congrArg (fun T : F →L[ℂ] F => T ψ) (W.anti w₀ w₀)
      have h6 : W.a w₀ (W.a w₀ ψ) + W.a w₀ (W.a w₀ ψ) = 0 := h5
      rw [← two_smul ℂ] at h6
      exact (smul_eq_zero.1 h6).resolve_left two_ne_zero
    rw [hmove, hmove, e0, e1]
    simp only [map_add, map_smulₛₗ, add_apply, smul_apply, h3 i x hx w₀ w₁ hw, h4, smul_zero,
      add_zero, map_zero]

theorem ground_iff (hG : IsGauge b G) (hV : M.IsMul G V) (hΓ : W.IsLift V Γ) (D : X →₀ ℕ) (N : ℕ) (ψ : F) :
    ψ ∈ M.ground W a D N ↔ Γ ψ ∈ M.ground W (a + b) D N := by
  refine ⟨ground_map hG hV hΓ, fun h => ?_⟩
  have h1 := ground_map (gauge_conj hG) (isMul_symm hV hG.1) (FockRep.IsLift.symm W hΓ) h
  rwa [add_neg_cancel_right, Γ.symm_apply_apply] at h1

/-- The ground projections at `a` and `a + b` are conjugate. -/
theorem P_map (hG : IsGauge b G) (hV : M.IsMul G V) (hΓ : W.IsLift V Γ) (D : X →₀ ℕ) (N : ℕ) (ψ : F) :
    M.P W (a + b) D N (Γ ψ) = Γ (M.P W a D N ψ) := by
  have h1 : (M.ground W (a + b) D N).topologicalClosure =
      (M.ground W a D N).topologicalClosure.map (Γ.toLinearEquiv : F →ₗ[ℂ] F) := by
    apply SetLike.coe_injective
    have h2 : (M.ground W (a + b) D N : Set F) = Γ '' (M.ground W a D N : Set F) := by
      ext ψ
      constructor
      · intro hψ
        refine ⟨Γ.symm ψ, (ground_iff hG hV hΓ D N _).2 ?_, Γ.apply_symm_apply ψ⟩
        rw [Γ.apply_symm_apply]
        exact hψ
      · rintro ⟨φ, hφ, rfl⟩
        exact (ground_iff hG hV hΓ D N φ).1 hφ
    rw [Submodule.topologicalClosure_coe, Submodule.map_coe, Submodule.topologicalClosure_coe, h2]
    exact (Γ.toHomeomorph.image_closure _).symm
  have key : ∀ (K K' : Submodule ℂ F) [K.HasOrthogonalProjection] [K'.HasOrthogonalProjection], K = K' →
      K.starProjection = K'.starProjection := by
    intro K K' _ _ hK
    subst hK
    rfl
  rw [LineData.P, key _ _ h1]
  refine (Submodule.starProjection_map_apply Γ _ (Γ ψ)).trans ?_
  rw [Γ.symm_apply_apply]
  rfl

end mult

/-! ### Transport and gauges -/

section loops

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] {M : LineData X}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F}
  {V : M.Space ≃ₗᵢ[ℂ] M.Space} {Γ : F ≃ₗᵢ[ℂ] F} {b : closedForms X} {G : X → ℂ}

omit [CompleteSpace F] in
/-- A unitary that intertwines two paths of projections maps parallel curves to parallel curves. -/
theorem parallel_map {p p' : ℝ → F →L[ℂ] F} (Γ : F ≃ₗᵢ[ℂ] F) (h : ∀ t ψ, p' t (Γ ψ) = Γ (p t ψ))
    {c : ℝ → F} (hc : IsParallel p c) : IsParallel p' fun t => Γ (c t) := by
  obtain ⟨h1, h2, S, h3⟩ := hc
  refine ⟨Γ.continuous.comp_continuousOn h1, fun t ht => by rw [h, h2 t ht], S, fun t ht htS => ?_⟩
  obtain ⟨c', h4, h5⟩ := h3 t ht htS
  exact ⟨Γ c', ((Γ.toContinuousLinearEquiv : F →L[ℂ] F).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h4,
    by rw [h, h5, map_zero]⟩

/-- In the definition of a loop we may take any unitaries for the gauge. -/
theorem loop_iff (hV : M.IsMul G V) (hΓ : W.IsLift V Γ) {N : ℕ} {a : closedForms X} {D : X →₀ ℕ} {ψ φ : F} :
    M.Loop W N a D b G ψ φ ↔
      ∃ c : ℝ → F, IsParallel (fun t => M.P W (a + t • b) D N) c ∧ c 0 = ψ ∧ c 1 = Γ φ := by
  constructor
  · rintro ⟨c, V', Γ', h1, h2, h3, h4, h5⟩
    obtain rfl := isMul_unique hV h3
    obtain rfl := FockRep.IsLift.unique W hΓ h4
    exact ⟨c, h1, h2, h5⟩
  · rintro ⟨c, h1, h2, h3⟩
    exact ⟨c, V, Γ, h1, h2, hV, hΓ, h3⟩

end loops

/-! ### Families of ground projections in one and two directions -/

section family

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] {M : LineData X}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F}

omit [CompleteSpace F] in
/-- The curvature of a translated family. -/
theorem chern_translate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Φ : V → F →L[ℂ] F) (t u v : V) :
    chern (fun s => Φ (t + s)) 0 u v = chern Φ t u v := by
  have h1 : fderiv ℝ (fun s => Φ (t + s)) 0 = fderiv ℝ Φ (t + 0) := fderiv_comp_add_left t
  simp only [chern, curvature, h1, add_zero]

/-- The curvature at a flux of a family with two parameters. -/
theorem chernAt_shift (N : ℕ) (a b b' : closedForms X) (D : X →₀ ℕ) (t : ℝ × ℝ) :
    M.chernAt W N (a + t.1 • b + t.2 • b') D b b' =
      chern (fun t : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b') D N) t (1, 0) (0, 1) := by
  have h1 : (fun s : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b' + s.1 • b + s.2 • b') D N) =
      fun s => (fun t : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b') D N) (t + s) := by
    funext s
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    congr 1
    abel
  rw [LineData.chernAt, h1]
  exact chern_translate (fun t : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b') D N) t _ _

omit [CompleteSpace F] in
/-- From `(i/2π) F` to `F`. -/
theorem curvature_close {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : V → F →L[ℂ] F} {p u v : V}
    {c ε : ℝ} (h : ‖chern Φ p u v + (c : ℂ) • Φ p‖ ≤ ε) :
    ‖curvature Φ p u v - (2 * Real.pi * I * c : ℂ) • Φ p‖ ≤ 2 * Real.pi * ε := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : curvature Φ p u v - (2 * Real.pi * I * c : ℂ) • Φ p =
      (-(2 * Real.pi * I) : ℂ) • (chern Φ p u v + (c : ℂ) • Φ p) := by
    rw [chern, smul_add, smul_smul, smul_smul]
    have h2 : (-(2 * Real.pi * I) : ℂ) * (I / (2 * Real.pi)) = 1 := by
      field_simp
      rw [I_sq]
      ring
    rw [h2, one_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  have h3 : ‖(-(2 * Real.pi * I) : ℂ)‖ = 2 * Real.pi := by
    rw [norm_neg, norm_mul, norm_I, mul_one, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    simp
  rw [h1, norm_smul, h3]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Vectors of a finite-dimensional ground space. -/
theorem mem_ground {a : closedForms X} {D : X →₀ ℕ} {N : ℕ} [FiniteDimensional ℂ (M.ground W a D N)] {ψ : F} :
    M.P W a D N ψ = ψ ↔ ψ ∈ M.ground W a D N := by
  have hcl : (M.ground W a D N).topologicalClosure = M.ground W a D N :=
    (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq
  rw [LineData.P, Submodule.starProjection_eq_self_iff, hcl]

end family

section loopOp

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] [IsManifold 𝓘(ℂ) ω X]
  {M : LineData X} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {W : FockRep M.Space F} {a b : closedForms X} {G : X → ℂ} {D : X →₀ ℕ} {N : ℕ}

omit [IsManifold 𝓘(ℂ) ω X] in
theorem loop_sub {ψ ψ' φ φ' : F} (h : M.Loop W N a D b G ψ φ) (h' : M.Loop W N a D b G ψ' φ') (z : ℂ) :
    M.Loop W N a D b G (ψ - z • ψ') (φ - z • φ') := by
  obtain ⟨c, V, Γ, h1, h2, hV, hΓ, h3⟩ := h
  obtain ⟨c', h1', h2', h3'⟩ := (loop_iff hV hΓ).1 h'
  exact ⟨_, V, Γ, h1.sub h1' z, by rw [h2, h2'], hV, hΓ, by rw [h3, h3', map_sub, map_smul]⟩

omit [IsManifold 𝓘(ℂ) ω X] in
theorem loop_norm {ψ φ : F} (h : M.Loop W N a D b G ψ φ) : ‖φ‖ = ‖ψ‖ := by
  obtain ⟨c, V, Γ, h1, h2, hV, hΓ, h3⟩ := h
  have h4 := h1.norm_eq (fun t _ => FluxCurv.P_proj M W _ D N) 1 ⟨zero_le_one, le_rfl⟩
  rwa [h3, h2, Γ.norm_map] at h4

omit [IsManifold 𝓘(ℂ) ω X] in
theorem loop_unique {ψ φ φ' : F} (h : M.Loop W N a D b G ψ φ) (h' : M.Loop W N a D b G ψ φ') : φ = φ' := by
  have h1 := loop_norm (loop_sub h h' 1)
  rw [one_smul, one_smul, sub_self, norm_zero] at h1
  exact sub_eq_zero.1 (norm_eq_zero.1 h1)

/-- The initial and the final vector of a loop are ground vectors. -/
theorem loop_proj (hG : IsGauge b G) {ψ φ : F} (h : M.Loop W N a D b G ψ φ) :
    M.P W a D N ψ = ψ ∧ M.P W a D N φ = φ := by
  obtain ⟨c, V, Γ, h1, h2, hV, hΓ, h3⟩ := h
  have e0 := h1.2.1 0 ⟨le_rfl, zero_le_one⟩
  have e1 := h1.2.1 1 ⟨zero_le_one, le_rfl⟩
  simp only [zero_smul, add_zero, h2] at e0
  simp only [one_smul, h3] at e1
  rw [P_map hG hV hΓ] at e1
  exact ⟨e0, Γ.injective e1⟩

/-- Every ground vector can be transported around the loop. -/
theorem exists_loop [BorelSpace X] (hG : IsGauge b G) (hs : ContDiff ℝ 1 fun t : ℝ => M.P W (a + t • b) D N)
    {ψ : F} (hψ : M.P W a D N ψ = ψ) : ∃ φ, M.Loop W N a D b G ψ φ := by
  obtain ⟨V, hV⟩ := exists_isMul M hG
  obtain ⟨Γ, hΓ⟩ := W.exists_lift V
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hs.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨c, h1, h2⟩ := exists_parallel (p := fun t : ℝ => M.P W (a + t • b) D N)
    (fun t _ => FluxCurv.P_proj M W _ D N) hs.continuous.continuousOn (Z := ∅) (B := B)
    (fun t ht _ => ⟨hs.contDiffAt, hB t ht⟩) (ψ₀ := ψ) (by simpa using hψ)
  exact ⟨Γ.symm (c 1), c, V, Γ, h1, h2, hV, hΓ, (Γ.apply_symm_apply _).symm⟩

end loopOp

/-! ### Representatives that vanish near a compact set -/

section repOff

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {b : closedForms X} {G : X → ℂ}

/-- A gauge is locally constant where its form vanishes. -/
theorem gauge_fderiv_zero (h : IsGauge b G) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {z : ℂ}
    (hz : z ∈ χ.target) (h0 : b.1 χ z = 0) : fderiv ℝ (fun ζ => G (χ.symm ζ)) z = 0 := by
  have hd := gauge_diffAt h hχ hz
  set f' := fderiv ℝ (fun ζ => G (χ.symm ζ)) z with hf'
  have h1 := h.2.2 χ hχ z hz
  have h2 := (gauge_conj h).2.2 χ hχ z hz
  have h3 : (-b).1 χ z = 0 := by
    have : (-b).1 χ z = -b.1 χ z := rfl
    rw [this, h0, neg_zero]
  have h4 : fderiv ℝ (fun ζ => conj (G (χ.symm ζ))) z = (conjCLE : ℂ →L[ℝ] ℂ).comp f' :=
    ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  rw [h0, mul_zero, zero_mul, dbarC, ← hf'] at h1
  rw [h3, mul_zero, zero_mul, dbarC, h4] at h2
  have h5 : f' 1 + I * f' I = 0 := by simpa using h1
  have h6 : conj (f' 1) + I * conj (f' I) = 0 := by simpa using h2
  have h7 : f' 1 - I * f' I = 0 := by
    have := congrArg conj h6
    simp only [map_add, map_mul, conj_conj, conj_I, map_zero] at this
    rw [← this]; ring
  have h8 : f' 1 = 0 := by linear_combination (1 / 2 : ℂ) * h5 + (1 / 2 : ℂ) * h7
  have h9 : f' I = 0 := by
    have : I * f' I = 0 := by linear_combination (1 / 2 : ℂ) * h5 - (1 / 2 : ℂ) * h7
    exact (mul_eq_zero.1 this).resolve_left I_ne_zero
  refine ContinuousLinearMap.ext fun v => ?_
  have h10 : f' v = f' (v.re • (1 : ℂ) + v.im • I) := by
    congr 1
    simp only [real_smul, mul_one]
    exact (re_add_im v).symm
  rw [h10, map_add, map_smul, map_smul, h8, h9]
  simp

/-- A representative that vanishes near a compact set in a disc: subtract the differential of a primitive
that is cut off. -/
theorem rep_off [T2Space X] [IsManifold 𝓘(ℂ) ω X] {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) {K : Set X} (hK : IsCompact K) (hKχ : K ⊆ χ.source)
    (hG : IsGauge b G) :
    ∃ (b' : closedForms X) (G' : X → ℂ) (f : X → ℝ) (O : Set X) (c : ℂ), IsDiff (b' - b) f ∧
      IsGauge b' G' ∧ IsOpen O ∧ K ⊆ O ∧ (∀ x ∈ O, FluxCurv.Van b' x) ∧ ∀ x ∈ O, G' x = c := by
  have hK' : IsCompact (χ '' K) := hK.image_of_continuousOn (χ.continuousOn.mono hKχ)
  have hK1 : χ '' K ⊆ Metric.ball 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hdisc]
    exact χ.map_source (hKχ hx)
  obtain ⟨r, ⟨hr0, hr1⟩, hKr⟩ := exists_pos_lt_subset_ball one_pos hK'.isClosed hK1
  obtain ⟨ψ, -, hψs, hψ⟩ := LineData.exists_primitive b hχ one_pos hdisc.ge
  let β : ContDiffBump (0 : ℂ) := ⟨r, (1 + r) / 2, hr0, by linarith⟩
  have hβ0 : ∀ z, z ∉ Metric.closedBall (0 : ℂ) ((1 + r) / 2) → β z = 0 := fun z hz => by
    apply β.zero_of_le_dist
    simp only [Metric.mem_closedBall, not_le] at hz
    exact hz.le
  have hin : Metric.closedBall (0 : ℂ) ((1 + r) / 2) ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball (by linarith)
  have hs : ContDiff ℝ ∞ fun z => β z * ψ z := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · exact β.contDiff.contDiffAt.mul (hψs.contDiffAt (Metric.isOpen_ball.mem_nhds hz))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds fun h => hz (hin h)] with w hw
      rw [hβ0 w hw, zero_mul]
  have hf : SmoothFun (LaughlinSurface.ext χ fun z => β z * ψ z) :=
    ext_smooth hχ hs (isCompact_closedBall _ _) (hdisc ▸ hin) fun z hz => by rw [hβ0 z hz, zero_mul]
  have hd := FluxCurv.isDiff_smul (FluxCurv.dForm_isDiff hf) (-1)
  set b' : closedForms X := b + (-1 : ℝ) • FluxCurv.dForm hf with hb'
  have hG' := gauge_mul hG (gauge_diff hd)
  rw [← hb'] at hG'
  have hOt : ∀ z ∈ Metric.ball (0 : ℂ) r, z ∈ χ.target := fun z hz => by
    rw [hdisc]; exact Metric.ball_subset_ball hr1.le hz
  have hzero : ∀ z ∈ Metric.ball (0 : ℂ) r, b'.1 χ z = 0 := fun z hz => by
    have h1 : b'.1 χ z = b.1 χ z + ((-1 : ℝ) : ℂ) *
        dbarC (fun ζ => (LaughlinSurface.ext χ (fun z => β z * ψ z) (χ.symm ζ) : ℂ)) z := by
      rw [← real_smul]; rfl
    have h2 : (fun ζ => (LaughlinSurface.ext χ (fun z => β z * ψ z) (χ.symm ζ) : ℂ)) =ᶠ[𝓝 z]
        fun ζ => (ψ ζ : ℂ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with ζ hζ
      rw [ext_of_mem _ (χ.map_target (hOt ζ hζ)), χ.right_inv (hOt ζ hζ),
        β.one_of_mem_closedBall (Metric.ball_subset_closedBall hζ), one_mul]
    rw [h1, dbarC_congr h2, ← hψ z (Metric.ball_subset_ball hr1.le hz)]
    push_cast
    ring
  set G' : X → ℂ := fun x => G x * Twist.e (-1 * LaughlinSurface.ext χ (fun z => β z * ψ z) x) with hG'def
  refine ⟨b', G', fun x => -1 * LaughlinSurface.ext χ (fun z => β z * ψ z) x,
    χ.source ∩ χ ⁻¹' Metric.ball 0 r, G' (χ.symm 0), ?_, hG',
    χ.isOpen_inter_preimage Metric.isOpen_ball, fun x hx => ⟨hKχ hx, hKr ⟨x, hx, rfl⟩⟩,
    fun x hx => FluxCurv.van_of hχ hx.1 (hzero _ hx.2), fun x hx => ?_⟩
  · rw [hb', add_sub_cancel_left]
    exact hd
  · have h1 := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ)
      (convex_ball (0 : ℂ) r).isPreconnected
      (fun z hz => (gauge_diffAt hG' hχ (hOt z hz)).differentiableWithinAt)
      (fun z hz => gauge_fderiv_zero hG' hχ (hOt z hz) (hzero z hz)) hx.2 (Metric.mem_ball_self hr0)
    rwa [χ.left_inv hx.1] at h1

end repOff

/-! ### Loops and measurements far from the form -/

section fix

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] [BorelSpace X]
  [IsManifold 𝓘(ℂ) ω X] {M : LineData X} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {W : FockRep M.Space F} {V : M.Space ≃ₗᵢ[ℂ] M.Space} {Γ : F ≃ₗᵢ[ℂ] F} {G : X → ℂ}

/-- **A gauge that is constant on a set** does not change the measurements there, in every sector. -/
theorem lift_fix (hV : M.IsMul G V) (hΓ : W.IsLift V Γ) {K : Set X} {c : ℂ} (hc1 : ‖c‖ = 1)
    (hc : ∀ x ∈ K, G x = c) {A₀ : F →L[ℂ] F} (hA : A₀ ∈ W.fieldAlg (M.region K)) {N : ℕ} {φ φ' : F}
    (hφ : φ ∈ W.sector N) (hφ' : φ' ∈ W.sector N) : ⟪Γ φ', A₀ (Γ φ)⟫_ℂ = ⟪φ', A₀ φ⟫_ℂ := by
  have hg0 : IsGauge (0 : closedForms X) fun _ => c := by
    refine ⟨fun _ => hc1, fun _ _ => contDiffOn_const, fun χ _ z _ => ?_⟩
    have h : (0 : closedForms X).1 χ z = 0 := rfl
    rw [dbarC_const, h]
    ring
  have hcc : conj c * c = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, hc1]
    simp
  obtain ⟨S, hS⟩ := exists_isMul M hg0
  obtain ⟨ΓS, hΓS⟩ := W.exists_lift S
  have hSc : ∀ f, S f = c • f := fun f => Lp.ext (by
    filter_upwards [hS f, Lp.coeFn_smul c f] with x h1 h2
    rw [h1, h2, Pi.smul_apply, smul_eq_mul])
  have hSs := isMul_symm hS fun _ => hc1
  -- the gauge without the constant
  have hL := FockRep.IsLift.trans W hΓ (FockRep.IsLift.symm W hΓS)
  set Γ₂ := Γ.trans ΓS.symm with hΓ₂
  have hfix : ∀ f ∈ M.region K, V.trans S.symm f = f := fun f hf => Lp.ext (by
    have hf' : ∀ᵐ x ∂M.ν, x ∉ K → f x = 0 := hf
    change S.symm (V f) =ᵐ[M.ν] f
    filter_upwards [hSs (V f), hV f, hf'] with x h1 h2 h3
    rw [h1, h2]
    by_cases hx : x ∈ K
    · rw [hc x hx, ← mul_assoc, hcc, one_mul]
    · rw [h3 hx, mul_zero, mul_zero])
  have hcen : (Γ₂.toContinuousLinearEquiv : F →L[ℂ] F) ∈ (W.gens (M.region K)).centralizer := by
    refine Set.mem_centralizer_iff.2 ?_
    rintro _ ⟨f, hf, rfl | rfl⟩
    · refine ContinuousLinearMap.ext fun ψ => ?_
      have h1 := hL.2 f ψ
      rw [hfix f hf] at h1
      exact h1.symm
    · refine ContinuousLinearMap.ext fun ψ => ?_
      have h1 := Lift.lift_cr hL f ψ
      rw [hfix f hf] at h1
      exact h1.symm
  have hcomm : ∀ ψ, A₀ (Γ₂ ψ) = Γ₂ (A₀ ψ) := fun ψ =>
    (congrArg (fun T : F →L[ℂ] F => T ψ) (Set.mem_centralizer_iff.1 hA _ hcen)).symm
  have hmul : ∀ ψ ∈ W.sector N, Γ ψ = c ^ N • Γ₂ ψ := fun ψ hψ => by
    rw [← FockRep.IsLift.scalar W hΓS hSc N _ ((FockRep.IsLift.sector W hL N ψ).2 hψ), hΓ₂]
    exact (ΓS.apply_symm_apply (Γ ψ)).symm
  rw [hmul φ hφ, hmul φ' hφ', map_smul, hcomm, inner_smul_left, inner_smul_right, Γ₂.inner_map_map, ← mul_assoc,
    map_pow, ← mul_pow, hcc, one_pow, one_mul]

end fix

/-- **The generators of a form that vanishes near a set** almost commute with the measurements there. -/
theorem comm_gen (R : RefSurface) (A κ : ℝ) (hκ : 0 < κ) (C : ℕ → ℝ) (K O : Set R.X) (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) (m : ℕ) : ∃ Q L₁ : ℝ, 0 ≤ Q ∧ 1 ≤ L₁ ∧ ∀ M : MagLine R A, L₁ ≤ M.L →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F)
        (N : SurfNet M W κ) (ι : Type) [Fintype ι] (B : ι → closedForms R.X) (D : R.X →₀ ℕ) (Nel : ℕ)
        (E : (ℕ → ℝ) → ℕ → ℝ) (G : FluxCurv.Gen N B D Nel C E) (a : closedForms R.X) (σ : ι → ℝ),
        (∀ i, |σ i| ≤ 1) → (∀ y ∈ O, M.formFun (FluxCurv.form B σ) y = 0) →
        ∀ A₀ ∈ W.fieldAlg (M.region K),
          ‖A₀ * (∑ w, G.K a w σ) - (∑ w, G.K a w σ) * A₀‖ ≤ Q / M.L ^ m * ‖A₀‖ := by
  obtain ⟨c₁, hc₁, Hc⟩ := MagLine.ball_subset R A K O hK hO hKO
  set ρ : ℝ := c₁ / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  set j := m + 2 with hj
  set q₁ : ℝ := 2 * |C 2| * (|C j| * (1 / ρ) ^ j) with hq₁
  set q₂ : ℝ := Net.approxConst C j * (2 / ρ) ^ j with hq₂
  have hq₁0 : 0 ≤ q₁ := by positivity
  have hq₂0 : 0 ≤ q₂ := mul_nonneg (Net.approxConst_nonneg C j) (by positivity)
  refine ⟨κ * (2 * (q₁ + q₂)), max 1 (2 / ρ), by positivity, le_max_left _ _, ?_⟩
  intro M hM F _ _ _ W N ι _ B D Nel E G a σ hσ h0 A₀ hA
  have hL1 : 1 ≤ M.L := (le_max_left _ _).trans hM
  have hL := M.L_pos
  have hρL : 2 ≤ ρ * M.L := by
    have := (le_max_right _ _).trans hM
    rw [div_le_iff₀ hρ0] at this
    linarith
  -- if an operator is close to one that commutes with the measurement
  have hclose : ∀ (T S : F →L[ℂ] F) (q : ℝ), A₀ * S = S * A₀ → ‖T - S‖ ≤ q →
      ‖A₀ * T - T * A₀‖ ≤ 2 * q * ‖A₀‖ := fun T S q hS hq => by
    have h1 : A₀ * T - T * A₀ = A₀ * (T - S) - (T - S) * A₀ := by
      rw [mul_sub, sub_mul, hS]
      abel
    rw [h1]
    refine (norm_sub_le_of_le (norm_mul_le_of_le le_rfl hq) (norm_mul_le_of_le hq le_rfl)).trans_eq ?_
    ring
  have hcell : ∀ w, ‖A₀ * G.K a w σ - G.K a w σ * A₀‖ ≤ 2 * ((q₁ + q₂) / M.L ^ j) * ‖A₀‖ := by
    intro w
    by_cases hw : ∃ y ∈ K, M.dist.r (N.pt w) y ≤ ρ * M.L
    · obtain ⟨y, hy, hwy⟩ := hw
      have hr : 0 ≤ ρ * M.L := by positivity
      have h1 := G.remote a w σ (ρ * M.L) hσ hr (fun y' hy' => h0 y' (Hc M y hy y' (by
        have h2 := M.dist.tri y (N.pt w) y'
        rw [M.dist.symm y (N.pt w)] at h2
        rw [hρ] at hwy hy'
        linarith))) j
      have h2 : 0 ≤ C j / (1 + ρ * M.L) ^ j := (norm_nonneg _).trans (h1.1 0 fun i => by simp)
      have h3 := h1.2.norm_le h2
      refine hclose _ 0 _ (by rw [mul_zero, zero_mul]) ?_
      rw [sub_zero]
      refine h3.trans ?_
      have h4 : C j / (1 + ρ * M.L) ^ j ≤ |C j| * (1 / ρ) ^ j / M.L ^ j := by
        have h5 := Net.one_div_pow_le (u := 1 + ρ * M.L) (v := M.L) (c := 1 / ρ) (by positivity) hL (by
          rw [one_div, mul_add, inv_mul_cancel_left₀ hρ0.ne']
          have := inv_pos.2 hρ0
          linarith) j
        calc C j / (1 + ρ * M.L) ^ j ≤ |C j| * (1 / (1 + ρ * M.L) ^ j) := by
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |C j| * ((1 / ρ) ^ j / M.L ^ j) := by gcongr
          _ = _ := by ring
      calc 2 * C 2 * (C j / (1 + ρ * M.L) ^ j) ≤ 2 * |C 2| * (|C j| * (1 / ρ) ^ j / M.L ^ j) :=
            mul_le_mul (by linarith [le_abs_self (C 2)]) h4 h2 (by positivity)
        _ = q₁ / M.L ^ j := by rw [hq₁]; ring
        _ ≤ (q₁ + q₂) / M.L ^ j := div_le_div_of_nonneg_right (by linarith) (by positivity)
    · push Not at hw
      obtain ⟨S, hS1, hS2⟩ := (G.loc a w σ hσ).exists_approx (by positivity)
      set n := ⌊ρ * M.L / 2⌋₊ with hn
      have hn1 : (n : ℝ) ≤ ρ * M.L / 2 := Nat.floor_le (by positivity)
      have hn2 : ρ * M.L / 2 < 1 + n := by
        have := Nat.lt_floor_add_one (ρ * M.L / 2)
        rw [← hn] at this
        linarith
      have hmem : S n ∈ W.localAlg (LinearMap.range (N.Q (N.ball w n) : M.Space →ₗ[ℂ] M.Space)) := by
        rw [← N.A_eq]
        exact hS1 n
      refine hclose _ (S n) _ (FockAlg.comm_of_neutral W (N.region_comm K _ fun y hy hyb => ?_) hA hmem) ?_
      · have h1 : N.d w (N.cell y) ≤ n := hyb
        rw [N.d_eq] at h1
        have h2 := M.dist.tri (N.pt w) (N.pt (N.cell y)) y
        have h3 := N.near y
        have h4 := hw y hy
        linarith
      · refine (hS2 n j).trans ?_
        have h5 := Net.one_div_pow_le (u := 1 + (n : ℝ)) (v := M.L) (c := 2 / ρ) (by positivity) hL (by
          rw [div_mul_eq_mul_div, le_div_iff₀ hρ0]
          linarith) j
        have h6 : 1 / M.L ≤ 1 := (div_le_one hL).2 hL1
        have h7 := Net.approxConst_nonneg C j
        calc Net.approxConst C j * (1 / M.L) / (1 + (n : ℝ)) ^ j
            = Net.approxConst C j * (1 / M.L) * (1 / (1 + (n : ℝ)) ^ j) := by ring
          _ ≤ Net.approxConst C j * 1 * ((2 / ρ) ^ j / M.L ^ j) := by gcongr
          _ = q₂ / M.L ^ j := by rw [hq₂]; ring
          _ ≤ (q₁ + q₂) / M.L ^ j := div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (FluxCurv.norm_cells_le N hcell (by positivity)).trans_eq ?_
  rw [hj, pow_add]
  field_simp

section growth

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Transport and an operator that almost commutes with the generators.** -/
theorem parallel_inner_close {p : ℝ → F →L[ℂ] F} (hp : ∀ s, IsStarProjection (p s)) {K : ℝ → F →L[ℂ] F}
    (hK : ∀ s, IsSelfAdjoint (K s)) (hd : ∀ s, HasDerivAt p (I • (K s * p s - p s * K s)) s)
    (h0 : ∀ s, p s * K s * p s = 0) {A₀ : F →L[ℂ] F} {q : ℝ} (hq : ∀ s, ‖A₀ * K s - K s * A₀‖ ≤ q)
    {c c' : ℝ → F} (hc : IsParallel p c) (hc' : IsParallel p c') :
    ‖⟪c' 1, A₀ (c 1)⟫_ℂ - ⟪c' 0, A₀ (c 0)⟫_ℂ‖ ≤ q * ‖c 0‖ * ‖c' 0‖ := by
  classical
  have hq0 : 0 ≤ q := (norm_nonneg _).trans (hq 0)
  have hn := hc.norm_eq fun t _ => hp t
  have hn' := hc'.norm_eq fun t _ => hp t
  obtain ⟨h1, h2, S, h3⟩ := hc
  obtain ⟨h1', h2', S', h3'⟩ := hc'
  have key := Transport.norm_growth (ζ := fun t => ⟪c' t, A₀ (c t)⟫_ℂ - ⟪c' 0, A₀ (c 0)⟫_ℂ)
    ((h1'.inner (A₀.continuous.comp_continuousOn h1)).sub continuousOn_const) (S ∪ S')
    (ρ := q * ‖c 0‖ * ‖c' 0‖) (by positivity) (fun t ht htS => ?_) 1 ⟨zero_le_one, le_rfl⟩
  · simp only [sub_self, norm_zero, sub_zero, mul_one, abs_norm] at key
    exact key
  rw [Finset.mem_union, not_or] at htS
  obtain ⟨v, e1, e2⟩ := h3 t ht htS.1
  obtain ⟨v', e1', e2'⟩ := h3' t ht htS.2
  have ht' := Ioo_subset_Icc_self ht
  have hev : (fun s => p s (c s)) =ᶠ[𝓝 t] c := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using h2 s (Ioo_subset_Icc_self hs)
  have hev' : (fun s => p s (c' s)) =ᶠ[𝓝 t] c' := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using h2' s (Ioo_subset_Icc_self hs)
  have d := parallel_deriv (A := fun _ => A₀) hp (fun s => Transport.proj_proj (hp s) (c s))
    (fun s => Transport.proj_proj (hp s) (c' s)) (e1.congr_of_eventuallyEq hev)
    (e1'.congr_of_eventuallyEq hev') e2 e2' (hasDerivAt_const t A₀) (hd t) (hK t) (h0 t)
  have hev2 : (fun s => ⟪c' s, A₀ (c s)⟫_ℂ) =ᶠ[𝓝 t] fun s => ⟪p s (c' s), A₀ (p s (c s))⟫_ℂ := by
    filter_upwards [hev, hev'] with s hs hs'
    rw [hs, hs']
  refine ⟨_, (d.congr_of_eventuallyEq hev2).sub_const _, ?_⟩
  refine (abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [h2 t ht', h2' t ht', zero_add]
  refine (norm_inner_le_norm _ _).trans ?_
  have h4 : ‖(I • (A₀ * K t - K t * A₀)) (c t)‖ ≤ q * ‖c t‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [norm_smul, norm_I, one_mul]
    exact hq t
  rw [hn t ht'] at h4
  rw [hn' t ht', mul_comm]
  exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)

end growth

/-- The loop of a form that vanishes near a compact set commutes with the measurements there, up to rapidly
small errors. The constant `c` is the value of the gauge on the set. -/
theorem commutes (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ) (b : closedForms R.X)
    (G : R.X → ℂ) (hG : IsGauge b G) (K O : Set R.X) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hb : ∀ χ', HolChart χ' → ∀ z ∈ χ'.target, χ'.symm z ∈ O → b.1 χ' z = 0) (c : ℂ) (hc1 : ‖c‖ = 1)
    (hc : ∀ x ∈ K, G x = c) (m : ℕ) : ∃ C : ℝ, Eventually R A k fun M N F _ _ _ W a D =>
      ∀ A₀ ∈ W.fieldAlg (M.region K), ∀ ψ ψ' φ φ' : F, M.Loop W N a D b G ψ φ → M.Loop W N a D b G ψ' φ' →
        ‖⟪φ', A₀ φ⟫_ℂ - ⟪ψ', A₀ ψ⟫_ℂ‖ ≤ C / M.L ^ m * ‖A₀‖ * ‖ψ‖ * ‖ψ'‖ := by
  obtain ⟨κ, L₀, C, E, hκ, hL₀, H⟩ := FluxCurv.exists_gen F2 R A k (ι := Unit) fun _ => b
  obtain ⟨Q, L₁, hQ, hL₁, HQ⟩ := comm_gen R A κ hκ C K O hK hO hKO m
  refine ⟨Q, max L₀ L₁, ?_⟩
  intro M hM Nel _ F _ _ _ W a D hD A₀ hA ψ ψ' φ φ' h h'
  obtain ⟨N, HN⟩ := H M ((le_max_left _ _).trans hM) F W
  obtain ⟨Gn⟩ := HN D Nel hD
  set σ : Unit → ℝ := fun _ => 1 with hσ
  have hform : FluxCurv.form (fun _ : Unit => b) σ = b := by simp [FluxCurv.form, hσ]
  have hsec : ∀ {φ}, M.P W a D Nel φ = φ → φ ∈ W.sector Nel := fun {φ} hφ => hφ ▸ Gn.mem a φ
  have hφ := hsec (loop_proj hG h).2
  have hφ' := hsec (loop_proj hG h').2
  obtain ⟨c₁, V, Γ, p1, q1, hV, hΓ, r1⟩ := h
  obtain ⟨c₂, p2, q2, r2⟩ := (loop_iff hV hΓ).1 h'
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => M.P W (a + s • b) D Nel)
      (I • ((∑ w, Gn.K (a + s • b) w σ) * M.P W (a + s • b) D Nel -
        M.P W (a + s • b) D Nel * ∑ w, Gn.K (a + s • b) w σ)) s := fun s => by
    have h7 := Gn.flow (a + s • b) σ
    rw [hform] at h7
    refine FluxCurv.hasDerivAt_shift h7 fun s' => ?_
    congr 1
    rw [add_assoc, ← add_smul]
    congr 2
    ring
  have key := parallel_inner_close (p := fun s : ℝ => M.P W (a + s • b) D Nel)
    (fun s => FluxCurv.P_proj M.toLineData W _ D Nel) (K := fun s => ∑ w, Gn.K (a + s • b) w σ)
    (fun s => isSelfAdjoint_sum _ fun w _ => Gn.sa _ w σ) hd (fun s => Gn.compr _ σ) (A₀ := A₀)
    (fun s => HQ M ((le_max_right _ _).trans hM) F W N Unit _ D Nel E Gn _ σ (fun _ => by simp [hσ])
      (fun y hy => by
        rw [hform, MagLine.formFun, hb _ (M.E.chart_hol _) _ ((M.E.chart _).map_source (M.j_mem y))
          (by rwa [(M.E.chart _).left_inv (M.j_mem y)])]
        ring) A₀ hA) p1 p2
  rwa [r1, r2, q1, q2, lift_fix hV hΓ hc1 hc hA hφ hφ'] at key

/-! ### Stokes: the pairing does not change under exact forms -/

section stokes

section Wedge

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

theorem wedge_add_left (h : SurfMetric X) (a a' b : closedForms X) (x : X) :
    wedge h (a + a') b x = wedge h a b x + wedge h a' b x := by
  have h1 : (a + a').1 (chartAt ℂ x) (chartAt ℂ x x) =
    a.1 (chartAt ℂ x) (chartAt ℂ x x) + a'.1 (chartAt ℂ x) (chartAt ℂ x x) := rfl
  rw [wedge, wedge, wedge, h1, map_add, add_mul, Complex.add_im]
  ring

theorem wedge_smul_left (h : SurfMetric X) (r : ℝ) (a b : closedForms X) (x : X) :
    wedge h (r • a) b x = r * wedge h a b x := by
  have h1 : (r • a).1 (chartAt ℂ x) (chartAt ℂ x x) = (r : ℂ) * a.1 (chartAt ℂ x) (chartAt ℂ x x) :=
    Complex.real_smul
  rw [wedge, wedge, h1, map_mul, conj_ofReal, mul_assoc, im_ofReal_mul]
  ring

theorem wedge_swap (h : SurfMetric X) (a b : closedForms X) (x : X) : wedge h b a x = -wedge h a b x := by
  rw [wedge, wedge]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The density in any chart. -/
theorem wedge_chart [IsManifold 𝓘(ℂ) ω X] (h : SurfMetric X) {χ : OpenPartialHomeomorph X ℂ}
    (hχ : HolChart χ) {x : X} (hx : x ∈ χ.source) (a b : closedForms X) :
    wedge h a b x = 4 * (conj (a.1 χ (χ x)) * b.1 χ (χ x)).im / h.dens χ (χ x) := by
  set c := chartAt ℂ x with hc
  have hch : HolChart c := holChart_chartAt x
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hd := h.pos χ hχ _ (χ.map_source hx)
  set d := deriv (fun z => χ (c.symm z)) (c x) with hdd
  have hd0 : d ≠ 0 := deriv_trans_ne h hch hχ hcx hx
  have hd1 : 0 < ‖d‖ ^ 2 := by have := norm_pos_iff.2 hd0; positivity
  rw [wedge, ← hc, a.2.2.1 c χ hch hχ x ⟨hcx, hx⟩, b.2.2.1 c χ hch hχ x ⟨hcx, hx⟩,
    h.change c χ hch hχ x ⟨hcx, hx⟩, ← hdd]
  have h1 : conj (a.1 χ (χ x) * conj d) * (b.1 χ (χ x) * conj d) =
      ((‖d‖ ^ 2 : ℝ) : ℂ) * (conj (a.1 χ (χ x)) * b.1 χ (χ x)) := by
    rw [map_mul, conj_conj]
    have : d * conj d = ((‖d‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj']; push_cast; rfl
    rw [← this]; ring
  rw [h1, im_ofReal_mul]
  field_simp

theorem wedge_continuous [IsManifold 𝓘(ℂ) ω X] (h : SurfMetric X) (a b : closedForms X) :
    Continuous (wedge h a b) := by
  refine continuous_of_forall_chart fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x, continuousOn_of_chart ?_⟩
  set c := chartAt ℂ x with hc
  have hch : HolChart c := holChart_chartAt x
  have h1 : ContinuousOn (fun z => 4 * (conj (a.1 c z) * b.1 c z).im / h.dens c z) c.target := by
    refine ContinuousOn.div ?_ (h.smooth c hch).continuousOn fun z hz => (h.pos c hch z hz).ne'
    exact continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn (a.2.1 c hch).continuousOn).mul (b.2.1 c hch).continuousOn))
  refine h1.congr fun z hz => ?_
  have h2 := wedge_chart h hch (c.map_target hz) a b
  rwa [c.right_inv hz] at h2

end Wedge

section Pairing

variable (R : RefSurface)

theorem wedge_integrable (a b : closedForms R.X) : Integrable (wedge R.h a b) R.area := by
  have : IsFiniteMeasure R.area := R.h.finite_area R.isArea
  exact (wedge_continuous R.h a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem pairing_add_left (a a' b : closedForms R.X) :
    pairing R.h R.area (a + a') b = pairing R.h R.area a b + pairing R.h R.area a' b := by
  rw [pairing, pairing, pairing, ← integral_add (wedge_integrable R a b) (wedge_integrable R a' b)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => wedge_add_left R.h a a' b x)

theorem pairing_smul_left (r : ℝ) (a b : closedForms R.X) :
    pairing R.h R.area (r • a) b = r * pairing R.h R.area a b := by
  rw [pairing, pairing, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => wedge_smul_left R.h r a b x)

theorem pairing_swap (a b : closedForms R.X) : pairing R.h R.area b a = -pairing R.h R.area a b := by
  rw [pairing, pairing, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => wedge_swap R.h a b x)

theorem pairing_self (a : closedForms R.X) : pairing R.h R.area a a = 0 := by
  have := pairing_swap R a a
  linarith

theorem pairing_add_right (a b b' : closedForms R.X) :
    pairing R.h R.area a (b + b') = pairing R.h R.area a b + pairing R.h R.area a b' := by
  rw [pairing_swap R (b + b') a, pairing_add_left, pairing_swap R a b, pairing_swap R a b']
  ring

theorem pairing_sum_left {ι : Type} (s : Finset ι) (a : ι → closedForms R.X) (b : closedForms R.X) :
    pairing R.h R.area (∑ i ∈ s, a i) b = ∑ i ∈ s, pairing R.h R.area (a i) b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := pairing_smul_left R 0 0 b
    rw [zero_smul, zero_mul] at h
    simpa using h
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, pairing_add_left, ih]

end Pairing

section Exact

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

open FluxCurv (dForm dForm_isDiff)

theorem differentiableAt_coe {f : X → ℝ} (hf : SmoothFun f) {χ : OpenPartialHomeomorph X ℂ}
    (hχ : HolChart χ) {z : ℂ} (hz : z ∈ χ.target) :
    DifferentiableAt ℝ (fun ζ => (f (χ.symm ζ) : ℂ)) z :=
  (contDiffAt_ofReal ((hf.contDiffAt hχ hz).of_le (m := 1) (n := ∞) (by simp))).differentiableAt one_ne_zero

theorem isDiff_zero : IsDiff (0 : closedForms X) fun _ => 0 := by
  refine ⟨fun χ _ => contDiffOn_const, fun χ _ z _ => ?_⟩
  have h : (0 : closedForms X).1 χ z = 0 := rfl
  rw [h, dbarC_const]

theorem isDiff_add {a b : closedForms X} {f g : X → ℝ} (ha : IsDiff a f) (hb : IsDiff b g) :
    IsDiff (a + b) fun x => f x + g x := by
  refine ⟨fun χ hχ => (ha.1 χ hχ).add (hb.1 χ hχ), fun χ hχ z hz => ?_⟩
  have h1 : (a + b).1 χ z = a.1 χ z + b.1 χ z := rfl
  rw [h1, ha.2 χ hχ z hz, hb.2 χ hχ z hz,
    ← dbarC_add (differentiableAt_coe ha.1 hχ hz) (differentiableAt_coe hb.1 hχ hz)]
  congr 1
  funext ζ
  push_cast
  rfl

theorem isDiff_sum {ι : Type} (s : Finset ι) {a : ι → closedForms X} {f : ι → X → ℝ}
    (h : ∀ i ∈ s, IsDiff (a i) (f i)) : IsDiff (∑ i ∈ s, a i) fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDiff_zero (X := X)
  | insert i s hi ih =>
    have h1 := isDiff_add (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using h1

/-- Where the function is constant the form vanishes. -/
theorem coef_zero {a : closedForms X} {f : X → ℝ} (ha : IsDiff a f) {x : X} (h0 : ∀ᶠ y in 𝓝 x, f y = 0)
    {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) (hx : x ∈ χ.source) : a.1 χ (χ x) = 0 := by
  rw [ha.2 χ hχ _ (χ.map_source hx)]
  have h1 : Filter.Tendsto χ.symm (𝓝 (χ x)) (𝓝 x) := by
    have := χ.continuousAt_symm (χ.map_source hx)
    rwa [ContinuousAt, χ.left_inv hx] at this
  have h2 : (fun ζ => (f (χ.symm ζ) : ℂ)) =ᶠ[𝓝 (χ x)] fun _ => 0 := by
    filter_upwards [h1.eventually h0] with ζ hζ
    rw [hζ, ofReal_zero]
  rw [dbarC_congr h2, dbarC_const]

end Exact

section Stokes

open FluxCurv (dForm dForm_isDiff)

theorem integral_deriv_zero {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (v : ℂ) :
    Integrable (fun z => fderiv ℝ u z v) ∧ ∫ z, fderiv ℝ u z v = 0 := by
  have h1 : Continuous fun z => fderiv ℝ u z v :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : Integrable fun z => fderiv ℝ u z v :=
    h1.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  refine ⟨h2, ?_⟩
  have h3 : Integrable u := hu.continuous.integrable_of_hasCompactSupport hc
  have h4 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ))
    (f := fun _ : ℂ => (1 : ℝ)) (g := u) (v := v) (by simp) (by simpa using h2) (by simpa using h3)
    (fun z _ => differentiableAt_const _) (fun z _ => hu.differentiable (by simp) z)
  simpa using h4

/-- A bump function times a function that is smooth near its support. -/
theorem cut_smooth {z₀ : ℂ} (β : ContDiffBump z₀) {T : Set ℂ} (hT : IsOpen T)
    (hβ : Metric.closedBall z₀ β.rOut ⊆ T) {q : ℂ → ℝ} (hq : ContDiffOn ℝ ∞ q T) :
    ContDiff ℝ ∞ (fun z => β z * q z) ∧ HasCompactSupport fun z => β z * q z := by
  have h0 : ∀ z ∉ Metric.closedBall z₀ β.rOut, β z = 0 := fun z hz =>
    β.zero_of_le_dist (not_le.1 fun h => hz (Metric.mem_closedBall.2 h)).le
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ T
    · exact β.contDiff.contDiffAt.mul (hq.contDiffAt (hT.mem_nhds hz))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds fun h => hz (hβ h)] with ζ hζ
      rw [h0 ζ hζ, zero_mul]
  · refine HasCompactSupport.intro (isCompact_closedBall z₀ β.rOut) fun z hz => ?_
    rw [h0 z hz, zero_mul]

/-- The integrand in one chart is a divergence. -/
theorem divergence {F : ℂ → ℝ} {b : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z)
    (hb : DifferentiableAt ℝ b z) (h0 : (dC b z).im = 0) :
    4 * (conj (dbarC (fun ζ => (F ζ : ℂ)) z) * b z).im =
      2 * (fderiv ℝ (fun ζ => F ζ * (b ζ).im) z 1 - fderiv ℝ (fun ζ => F ζ * (b ζ).re) z I) := by
  have h1 : HasFDerivAt (fun ζ => (F ζ : ℂ)) (ofRealCLM.comp (fderiv ℝ F z)) z :=
    ofRealCLM.hasFDerivAt.comp z hF.hasFDerivAt
  have h2 : HasFDerivAt (fun ζ => (b ζ).im) (imCLM.comp (fderiv ℝ b z)) z :=
    imCLM.hasFDerivAt.comp z hb.hasFDerivAt
  have h3 : HasFDerivAt (fun ζ => (b ζ).re) (reCLM.comp (fderiv ℝ b z)) z :=
    reCLM.hasFDerivAt.comp z hb.hasFDerivAt
  have h4 : (fderiv ℝ b z 1).im - (fderiv ℝ b z I).re = 0 := by
    have h5 : (dC b z).im = 1 / 2 * ((fderiv ℝ b z 1).im - (fderiv ℝ b z I).re) := by
      simp [dC, Complex.mul_im, Complex.mul_re]
    rw [h5] at h0
    linarith
  have h7 : HasFDerivAt (fun ζ => F ζ * (b ζ).im) _ z := hF.hasFDerivAt.mul h2
  have h8 : HasFDerivAt (fun ζ => F ζ * (b ζ).re) _ z := hF.hasFDerivAt.mul h3
  rw [dbarC, h1.fderiv, h7.fderiv, h8.fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ofRealCLM_apply, imCLM_apply,
    reCLM_apply, smul_eq_mul]
  have h6 : (conj (1 / 2 * ((fderiv ℝ F z 1 : ℂ) + I * (fderiv ℝ F z I : ℂ))) * b z).im =
      1 / 2 * (fderiv ℝ F z 1 * (b z).im - fderiv ℝ F z I * (b z).re) := by
    simp [Complex.mul_im, Complex.mul_re]
    ring
  rw [h6]
  linear_combination -2 * F z * h4

variable (R : RefSurface)

theorem stokes_piece {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {z₀ : ℂ} (β : ContDiffBump z₀)
    (hβ : Metric.closedBall z₀ β.rOut ⊆ χ.target) {g : R.X → ℝ} (hg : SmoothFun g)
    {c : closedForms R.X} (hc : IsDiff c fun x => LaughlinSurface.ext χ β x * g x) (b : closedForms R.X) :
    pairing R.h R.area c b = 0 := by
  set K := Metric.closedBall z₀ β.rOut with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hK' : IsClosed (χ.symm '' K) := (hKc.image_of_continuousOn (χ.continuousOn_symm.mono hβ)).isClosed
  have h0 : ∀ z ∉ K, β z = 0 := fun z hz =>
    β.zero_of_le_dist (not_le.1 fun h => hz (Metric.mem_closedBall.2 h)).le
  -- the density vanishes off the chart
  have hoff : ∀ x ∉ χ.source ∩ χ ⁻¹' χ.target, wedge R.h c b x = 0 := by
    intro x hx
    have hxs : x ∉ χ.source := fun h => hx ⟨h, χ.map_source h⟩
    have hxK : x ∉ χ.symm '' K := by
      rintro ⟨z, hz, rfl⟩
      exact hxs (χ.map_target (hβ hz))
    have hev : ∀ᶠ y in 𝓝 x, LaughlinSurface.ext χ β y * g y = 0 := by
      filter_upwards [hK'.isOpen_compl.mem_nhds hxK] with y hy
      unfold LaughlinSurface.ext
      split_ifs with h
      · rw [h0 _ fun hm => hy ⟨_, hm, χ.left_inv h⟩, zero_mul]
      · rw [zero_mul]
    have h1 := coef_zero hc hev (holChart_chartAt x) (mem_chart_source ℂ x)
    rw [wedge, h1]
    simp
  have e1 : pairing R.h R.area c b = ∫ x in χ.source ∩ χ ⁻¹' χ.target, wedge R.h c b x ∂R.area :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hoff).symm
  rw [e1, R.isArea.setIntegral_eq hχ χ.open_target subset_rfl (wedge_continuous R.h c b)]
  -- the coefficients of the forms in the chart
  have hgχ : ContDiffOn ℝ ∞ (fun z => g (χ.symm z)) χ.target := hg χ hχ
  have hbχ : ContDiffOn ℝ ∞ (b.1 χ) χ.target := b.2.1 χ hχ
  obtain ⟨u1, u2⟩ := cut_smooth β χ.open_target hβ (q := fun z => g (χ.symm z) * (b.1 χ z).im)
    (hgχ.mul (imCLM.contDiff.comp_contDiffOn hbχ))
  obtain ⟨v1, v2⟩ := cut_smooth β χ.open_target hβ (q := fun z => g (χ.symm z) * (b.1 χ z).re)
    (hgχ.mul (reCLM.contDiff.comp_contDiffOn hbχ))
  have e2 : ∀ z ∈ χ.target, R.h.dens χ z * wedge R.h c b (χ.symm z) =
      2 * (fderiv ℝ (fun z => β z * (g (χ.symm z) * (b.1 χ z).im)) z 1 -
        fderiv ℝ (fun z => β z * (g (χ.symm z) * (b.1 χ z).re)) z I) := by
    intro z hz
    have hn := χ.open_target.mem_nhds hz
    have hFd : DifferentiableAt ℝ (fun ζ => β ζ * g (χ.symm ζ)) z :=
      ((β.contDiff.contDiffAt (n := ∞)).mul (hgχ.contDiffAt hn)).differentiableAt (by simp)
    have hbd : DifferentiableAt ℝ (b.1 χ) z := (hbχ.contDiffAt hn).differentiableAt (by simp)
    have h1 := divergence hFd hbd (b.2.2.2 χ hχ z hz)
    have h2 := wedge_chart R.h hχ (χ.map_target hz) c b
    rw [χ.right_inv hz, hc.2 χ hχ z hz] at h2
    have h3 : (fun ζ => ((LaughlinSurface.ext χ β (χ.symm ζ) * g (χ.symm ζ) : ℝ) : ℂ)) =ᶠ[𝓝 z]
        fun ζ => ((β ζ * g (χ.symm ζ) : ℝ) : ℂ) := by
      filter_upwards [hn] with ζ hζ
      rw [ext_of_mem _ (χ.map_target hζ), χ.right_inv hζ]
    rw [dbarC_congr h3] at h2
    rw [h2, mul_div_cancel₀ _ (R.h.pos χ hχ z hz).ne', h1]
    simp only [mul_assoc]
  rw [setIntegral_congr_fun χ.open_target.measurableSet e2]
  have hoff' : ∀ z ∉ χ.target, 2 * (fderiv ℝ (fun z => β z * (g (χ.symm z) * (b.1 χ z).im)) z 1 -
        fderiv ℝ (fun z => β z * (g (χ.symm z) * (b.1 χ z).re)) z I) = 0 := by
    intro z hz
    have hzK : Kᶜ ∈ 𝓝 z := Metric.isClosed_closedBall.isOpen_compl.mem_nhds fun h => hz (hβ h)
    have h1 : ∀ q : ℂ → ℝ, fderiv ℝ (fun z => β z * q z) z = 0 := fun q => by
      have h2 : (fun z => β z * q z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hzK] with ζ hζ
        rw [h0 ζ hζ, zero_mul]
      rw [h2.fderiv_eq]
      simp
    rw [h1, h1]
    simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hoff', integral_const_mul,
    integral_sub (integral_deriv_zero u1 u2 1).1 (integral_deriv_zero v1 v2 I).1,
    (integral_deriv_zero u1 u2 1).2, (integral_deriv_zero v1 v2 I).2]
  simp

/-- **Stokes.** The integral of `df ∧ b` vanishes for a closed form `b`. -/
theorem pairing_exact {c : closedForms R.X} {f : R.X → ℝ} (hc : IsDiff c f) (b : closedForms R.X) :
    pairing R.h R.area c b = 0 := by
  classical
  have hr (p : R.X) : ∃ r > 0, Metric.closedBall (chartAt ℂ p p) (2 * r) ⊆ (chartAt ℂ p).target := by
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))
    exact ⟨r / 2, by positivity, by rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]⟩
  choose r hr0 hrt using hr
  let U : R.X → Set R.X := fun p =>
    (chartAt ℂ p).source ∩ chartAt ℂ p ⁻¹' Metric.ball (chartAt ℂ p p) (r p)
  have hU (p : R.X) : U p ∈ 𝓝 p := Filter.inter_mem (chart_source_mem_nhds ℂ p)
    (((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).preimage_mem_nhds
      (Metric.ball_mem_nhds _ (hr0 p)))
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  let β : (p : R.X) → ContDiffBump (chartAt ℂ p p) := fun p =>
    ⟨r p, 2 * r p, hr0 p, by linarith [hr0 p]⟩
  let φ : R.X → R.X → ℝ := fun p => LaughlinSurface.ext (chartAt ℂ p) (β p)
  have hφ : ∀ p, SmoothFun (φ p) := fun p =>
    ext_smooth (holChart_chartAt p) (β p).contDiff (isCompact_closedBall _ _) (hrt p) fun z hz =>
      (β p).zero_of_le_dist (not_le.1 fun h => hz (Metric.mem_closedBall.2 h)).le
  have hφ0 : ∀ p x, 0 ≤ φ p x := fun p x => by
    simp only [φ, LaughlinSurface.ext]
    split_ifs
    · exact (β p).nonneg
    · exact le_rfl
  let S : R.X → ℝ := fun x => ∑ p ∈ t, φ p x
  have hS : ∀ x, S x ≠ 0 := fun x => by
    have hx : x ∈ ⋃ p ∈ t, U p := by rw [ht]; trivial
    simp only [mem_iUnion] at hx
    obtain ⟨p, hp, h1, h2⟩ := hx
    have h3 : φ p x = 1 := by
      simp only [φ]
      rw [ext_of_mem _ h1]
      exact (β p).one_of_mem_closedBall (Metric.ball_subset_closedBall h2)
    have h4 : φ p x ≤ S x := Finset.single_le_sum (f := fun p => φ p x) (fun q _ => hφ0 q x) hp
    rw [h3] at h4
    linarith
  have hg : SmoothFun fun x => f x / S x := fun χ hχ => by
    refine (hc.1 χ hχ).div ?_ fun z _ => hS _
    exact ContDiffOn.sum fun p _ => hφ p χ hχ
  have hF : ∀ p, SmoothFun fun x => φ p x * (f x / S x) := fun p χ hχ => (hφ p χ hχ).mul (hg χ hχ)
  have h1 := isDiff_sum t (a := fun p => dForm (hF p)) fun p _ => dForm_isDiff (hF p)
  have h2 : (fun x => ∑ p ∈ t, φ p x * (f x / S x)) = f := by
    funext x
    rw [← Finset.sum_mul]
    exact mul_div_cancel₀ _ (hS x)
  rw [h2] at h1
  have h3 : pairing R.h R.area c b = pairing R.h R.area (∑ p ∈ t, dForm (hF p)) b := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hx := mem_chart_target ℂ x
    simp only [wedge]
    rw [hc.2 _ (holChart_chartAt x) _ hx, h1.2 _ (holChart_chartAt x) _ hx]
  rw [h3, pairing_sum_left]
  exact Finset.sum_eq_zero fun p _ => stokes_piece R (holChart_chartAt p) (β p) (hrt p) hg (dForm_isDiff (hF p)) b

theorem pairing_exact_right {c : closedForms R.X} {f : R.X → ℝ} (hc : IsDiff c f) (b : closedForms R.X) :
    pairing R.h R.area b c = 0 := by
  rw [pairing_swap, pairing_exact R hc, neg_zero]

end Stokes

/-- The pairing of two closed forms does not change if exact forms are added. -/
theorem pairing_exact_shift (R : RefSurface) {a a' b b' : closedForms R.X} {f f' : R.X → ℝ}
    (h : IsDiff (a' - a) f) (h' : IsDiff (b' - b) f') :
    pairing R.h R.area a' b' = pairing R.h R.area a b := by
  have e1 : a' = a + (a' - a) := by abel
  have e2 : b' = b + (b' - b) := by abel
  rw [e1, e2, pairing_add_left, pairing_exact R h, pairing_add_right, pairing_exact_right R h']
  ring

/-- The symplectic form of two unit vectors is the pairing of the two forms of the basis. -/
theorem symp_single (R : RefSurface) (l l' : Fin R.g ⊕ Fin R.g) :
    symp (Pi.single l 1) (Pi.single l' 1) = pairing R.h R.area (R.basis.e l) (R.basis.e l') := by
  rcases l with i | i <;> rcases l' with j | j
  · rw [R.basis.aa]
    simp [symp, Pi.single_apply]
  · rw [R.basis.ab]
    simp [symp, Pi.single_apply, eq_comm]
  · rw [pairing_swap, R.basis.ab]
    simp [symp, Pi.single_apply, eq_comm]
  · rw [R.basis.bb]
    simp [symp, Pi.single_apply]

end stokes

end Protect

variable {R : RefSurface} {A : ℝ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- The multiplication by a gauge is a unitary, and maps the ground space at `a` to the one at `a + b`. -/
theorem gauge_ground {M : MagLine R A} (W : FockRep M.Space F) {b : closedForms R.X} {G : R.X → ℂ}
    (hG : IsGauge b G) : ∃ (V : M.Space ≃ₗᵢ[ℂ] M.Space) (Γ : F ≃ₗᵢ[ℂ] F), M.IsMul G V ∧ W.IsLift V Γ ∧
      ∀ a D N ψ, ψ ∈ M.ground W a D N ↔ Γ ψ ∈ M.ground W (a + b) D N := by
  obtain ⟨V, hV⟩ := Protect.exists_isMul M.toLineData hG
  obtain ⟨Γ, hΓ⟩ := W.exists_lift V
  exact ⟨V, Γ, hV, hΓ, fun a D N ψ => Protect.ground_iff hG hV hΓ D N ψ⟩

/-- **The loop operator.** -/
theorem exists_loopOp {M : MagLine R A} (W : FockRep M.Space F) (N : ℕ) (a : closedForms R.X)
    (D : R.X →₀ ℕ) [FiniteDimensional ℂ (M.ground W a D N)] {b : closedForms R.X} {G : R.X → ℂ}
    (hG : IsGauge b G) (hs : ContDiff ℝ 1 fun t : ℝ => M.P W (a + t • b) D N) :
    ∃ U : M.ground W a D N →L[ℂ] M.ground W a D N, U ∈ unitary (M.ground W a D N →L[ℂ] M.ground W a D N) ∧
      ∀ (ψ : M.ground W a D N) (φ : F), M.Loop W N a D b G ψ φ ↔ φ = U ψ := by
  have hex : ∀ ψ : M.ground W a D N, ∃ φ : M.ground W a D N, M.Loop W N a D b G ψ φ := fun ψ => by
    obtain ⟨φ, hφ⟩ := Protect.exists_loop hG hs (Protect.mem_ground.2 ψ.2)
    exact ⟨⟨φ, Protect.mem_ground.1 (Protect.loop_proj hG hφ).2⟩, hφ⟩
  choose u hu using hex
  have hsub : ∀ (ψ ψ' : M.ground W a D N) (z : ℂ), u (ψ - z • ψ') = u ψ - z • u ψ' := fun ψ ψ' z =>
    Subtype.ext (Protect.loop_unique (hu _) (Protect.loop_sub (hu ψ) (hu ψ') z))
  have h0 : u 0 = 0 := by simpa using hsub 0 0 1
  have hsm : ∀ (z : ℂ) (ψ : M.ground W a D N), u (z • ψ) = z • u ψ := fun z ψ => by
    simpa [h0] using hsub 0 ψ (-z)
  have hadd : ∀ ψ ψ' : M.ground W a D N, u (ψ + ψ') = u ψ + u ψ' := fun ψ ψ' => by
    simpa using hsub ψ ψ' (-1)
  let j : M.ground W a D N →ₗᵢ[ℂ] M.ground W a D N :=
    ⟨{ toFun := u, map_add' := hadd, map_smul' := hsm }, fun ψ => (Protect.loop_norm (hu ψ) : ‖(u ψ : F)‖ = ‖(ψ : F)‖)⟩
  let e : M.ground W a D N ≃ₗᵢ[ℂ] M.ground W a D N := j.toLinearIsometryEquiv rfl
  have he : ∀ ψ, e ψ = u ψ := fun ψ => rfl
  refine ⟨(e.toContinuousLinearEquiv : M.ground W a D N →L[ℂ] M.ground W a D N), ?_, fun ψ φ => ?_⟩
  · exact (Unitary.linearIsometryEquiv.symm e).2
  · constructor
    · intro h
      exact Protect.loop_unique h (hu ψ)
    · rintro rfl
      exact hu ψ

/-- **Two loops.** -/
theorem loops_of_curv {M : MagLine R A} (W : FockRep M.Space F) (N : ℕ) (a : closedForms R.X)
    (D : R.X →₀ ℕ) {b b' : closedForms R.X} {G G' : R.X → ℂ} (hG : IsGauge b G) (hG' : IsGauge b' G')
    (hs : ContDiff ℝ 2 fun t : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b') D N) {c ε : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖M.chernAt W N (a + t.1 • b + t.2 • b') D b b' +
      (c : ℂ) • M.P W (a + t.1 • b + t.2 • b') D N‖ ≤ ε)
    {ψ φ₁ φ₂ φ₁₂ φ₂₁ : F} (h₁ : M.Loop W N a D b G ψ φ₁) (h₂₁ : M.Loop W N a D b' G' φ₁ φ₂₁)
    (h₂ : M.Loop W N a D b' G' ψ φ₂) (h₁₂ : M.Loop W N a D b G φ₂ φ₁₂) :
    ‖φ₁₂ - exp (2 * Real.pi * I * c) • φ₂₁‖ ≤ 2 * Real.pi * ε * ‖ψ‖ := by
  obtain ⟨V, hV⟩ := Protect.exists_isMul M.toLineData hG
  obtain ⟨Γ, hΓ⟩ := W.exists_lift V
  obtain ⟨V', hV'⟩ := Protect.exists_isMul M.toLineData hG'
  obtain ⟨Γ', hΓ'⟩ := W.exists_lift V'
  obtain ⟨c₁, p1, q1, r1⟩ := (Protect.loop_iff hV hΓ).1 h₁
  obtain ⟨c₂₁, p21, q21, r21⟩ := (Protect.loop_iff hV' hΓ').1 h₂₁
  obtain ⟨c₂, p2, q2, r2⟩ := (Protect.loop_iff hV' hΓ').1 h₂
  obtain ⟨c₁₂, p12, q12, r12⟩ := (Protect.loop_iff hV hΓ).1 h₁₂
  have hcomm : ∀ φ, Γ (Γ' φ) = Γ' (Γ φ) := fun φ => by
    have e1 := FockRep.IsLift.trans W hΓ' hΓ
    have e2 := FockRep.IsLift.trans W hΓ hΓ'
    have e3 : V'.trans V = V.trans V' := LinearIsometryEquiv.ext fun f => by
      change V (V' f) = V' (V f)
      refine Lp.ext ?_
      filter_upwards [hV (V' f), hV' f, hV' (V f), hV f] with y h1 h2 h3 h4
      rw [h1, h2, h3, h4]; ring
    rw [e3] at e1
    exact congrArg (fun Z : F ≃ₗᵢ[ℂ] F => Z φ) (FockRep.IsLift.unique W e1 e2)
  have key := transport_square (Φ := fun t : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b') D N) hs
    (fun p => FluxCurv.P_proj M.toLineData W _ D N) (c := fun _ => (2 * Real.pi * I * c : ℂ)) continuous_const
    (fun p => by simp) (ε := 2 * Real.pi * ε) (fun p hp => Protect.curvature_close (by
      rw [← Protect.chernAt_shift]; exact h p hp))
    (ψb := c₁) (ψr := fun t => Γ (c₂₁ t)) (ψl := c₂) (ψt := fun t => Γ' (c₁₂ t))
    (by simpa using p1)
    (Protect.parallel_map (p := fun t : ℝ => M.P W (a + t • b') D N) Γ (fun t φ => by
      have e1 := Protect.P_map (a := a + t • b') hG hV hΓ D N φ
      rw [← e1]
      congr 2
      simp only [one_smul]
      abel) p21)
    (by simpa using p2)
    (Protect.parallel_map (p := fun t : ℝ => M.P W (a + t • b) D N) Γ' (fun t φ => by
      have e1 := Protect.P_map (a := a + t • b) hG' hV' hΓ' D N φ
      rw [← e1]
      congr 2
      simp only [one_smul]) p12)
    (by rw [q1, q2]) (by simp only [q21, r1]) (by simp only [q12, r2])
  simp only [r21, r12, intervalIntegral.integral_const, sub_zero, one_smul, q1, ← hcomm] at key
  rw [← map_smul, ← map_smul, ← map_sub, ← map_sub, Γ.norm_map, Γ'.norm_map] at key
  have hu : ‖exp (2 * Real.pi * I * c)‖ = 1 := by
    have : (2 * Real.pi * I * c : ℂ) = ((2 * Real.pi * c : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, norm_exp_ofReal_mul_I]
  have h5 : φ₁₂ - exp (2 * Real.pi * I * c) • φ₂₁ =
      -(exp (2 * Real.pi * I * c) • (φ₂₁ - exp (-(2 * Real.pi * I * c)) • φ₁₂)) := by
    rw [smul_sub, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul, neg_sub]
  rw [h5, norm_neg, norm_smul, hu, one_mul]
  exact key

/-- **Representatives away from a compact set.** Every closed form has a representative in its class,
modulo exact forms, that vanishes near a compact set in a disc; the gauge changes accordingly. -/
theorem exists_rep_off (R : RefSurface) {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) {K : Set R.X} (hK : IsCompact K) (hKχ : K ⊆ χ.source)
    {b : closedForms R.X} {G : R.X → ℂ} (hG : IsGauge b G) :
    ∃ (b' : closedForms R.X) (G' : R.X → ℂ) (f : R.X → ℝ) (O : Set R.X) (c : ℂ), IsDiff (b' - b) f ∧
      IsGauge b' G' ∧ IsOpen O ∧ K ⊆ O ∧ (∀ χ', HolChart χ' → ∀ z ∈ χ'.target, χ'.symm z ∈ O → b'.1 χ' z = 0) ∧
      ∀ x ∈ O, G' x = c := by
  obtain ⟨b', G', f, O, c, h1, h2, h3, h4, h5, h6⟩ := Protect.rep_off hχ hdisc hK hKχ hG
  refine ⟨b', G', f, O, c, h1, h2, h3, h4, fun χ' hχ' z hz hzO => ?_, h6⟩
  have h7 := h5 _ hzO χ' hχ' (χ'.map_target hz)
  rwa [χ'.right_inv hz] at h7

/-- **A loop away from a measurement** commutes with it up to a rapidly small error. -/
theorem loop_commutes (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ) (b : closedForms R.X)
    (G : R.X → ℂ) (hG : IsGauge b G) (K O : Set R.X) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hb : ∀ χ', HolChart χ' → ∀ z ∈ χ'.target, χ'.symm z ∈ O → b.1 χ' z = 0) (c : ℂ)
    (hc : ∀ x ∈ O, G x = c) (m : ℕ) : ∃ C : ℝ, Eventually R A k fun M N F _ _ _ W a D =>
      ∀ A₀ ∈ W.fieldAlg (M.region K), ∀ ψ ψ' φ φ' : F, M.Loop W N a D b G ψ φ → M.Loop W N a D b G ψ' φ' →
        ‖⟪φ', A₀ φ⟫_ℂ - ⟪ψ', A₀ ψ⟫_ℂ‖ ≤ C / M.L ^ m * ‖A₀‖ * ‖ψ‖ * ‖ψ'‖ := by
  rcases K.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Protect.commutes F2 R A k b G hG K O hK hO hKO hb 1 norm_one (by simp [h]) m
  · exact Protect.commutes F2 R A k b G hG K O hK hO hKO hb c (by rw [← hc x (hKO hx), hG.1])
      (fun y hy => hc y (hKO hy)) m

namespace Protect

/-! ### Large lines -/

section large

variable (R : RefSurface) (A : ℝ) (k : ℕ)

theorem ev_all {ι : Type} [Fintype ι] {p : ι → ∀ (M : MagLine R A) (N : ℕ) (F : Type) [NormedAddCommGroup F]
      [InnerProductSpace ℂ F] [CompleteSpace F] (_ : FockRep M.Space F) (_ : closedForms R.X)
      (_ : R.X →₀ ℕ), Prop} (h : ∀ i, Eventually R A k (p i)) :
    Eventually R A k fun M N F _ _ _ W a D => ∀ i, p i M N F W a D := by
  choose L₀ H using h
  refine ⟨∑ i, |L₀ i|, fun M hM N hN F _ _ _ W a D hD i => H i M (le_trans ?_ hM) N hN F W a D hD⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |L₀ i|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ i))

/-- The ground projections are smooth in two directions of the flux. -/
theorem smooth_pair (F2 : DbarL2Estimate) (b b' : closedForms R.X) : Eventually R A k fun M N F _ _ _ W a D =>
    ContDiff ℝ ∞ fun t : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b') D N := by
  obtain ⟨κ, hκ, Hnet⟩ := exists_surfNet A
  obtain ⟨δ, L₂, C', hδ, hL₂, Hham⟩ := exists_localHam F2 R A κ k 2 ![b, b']
  refine ⟨L₂, ?_⟩
  intro M hM N _ F _ _ _ W a D hD
  obtain ⟨net⟩ := Hnet R M (hL₂.trans hM) F W
  obtain ⟨z, rfl⟩ := FluxCurv.exists_divisor k D hD
  obtain ⟨H⟩ := Hham M hM F W net
  have h1 := P_contDiff F2 R A κ k 2 _ hδ H a z N
  have h2 : ContDiff ℝ ∞ fun t : ℝ × ℝ => (![t.1, t.2] : Fin 2 → ℝ) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd
  have h3 : (fun t : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b') (divisor z) N) =
      (fun t : Fin 2 → ℝ => M.P W (a + ∑ i, t i • ![b, b'] i) (divisor z) N) ∘ fun t : ℝ × ℝ => ![t.1, t.2] := by
    funext t
    simp [Fin.sum_univ_two, add_assoc]
  rw [h3]
  exact h1.comp h2

end large

/-! ### Compressions to a finite-dimensional space -/

section compress

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem trOn_congr {S S' : Submodule ℂ F} [S.HasOrthogonalProjection] [S'.HasOrthogonalProjection] (h : S = S')
    (T : F →L[ℂ] F) : trOn S T = trOn S' T := by
  subst h
  rfl

/-- The compression of an operator to a subspace. -/
def comp (S : Submodule ℂ F) [S.HasOrthogonalProjection] (T : F →L[ℂ] F) : S →L[ℂ] S :=
  S.orthogonalProjectionOnto ∘L T ∘L S.subtypeL

omit [CompleteSpace F] in
theorem inner_comp (S : Submodule ℂ F) [S.HasOrthogonalProjection] (T : F →L[ℂ] F) (x y : S) :
    ⟪x, comp S T y⟫_ℂ = ⟪(x : F), T y⟫_ℂ := by
  rw [comp, ContinuousLinearMap.comp_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rfl

omit [CompleteSpace F] in
/-- An operator whose compression is nearly a scalar. -/
theorem norm_compress_sub_le (S : Submodule ℂ F) [S.HasOrthogonalProjection] (T : F →L[ℂ] F) (z : ℂ) :
    ‖S.starProjection * T * S.starProjection - z • S.starProjection‖ ≤ ‖comp S T - z • (1 : S →L[ℂ] S)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (comp S T - z • (1 : S →L[ℂ] S))) fun ψ => ?_
  have h1 : (S.starProjection * T * S.starProjection - z • S.starProjection) ψ =
      ((comp S T - z • (1 : S →L[ℂ] S)) (S.orthogonalProjectionOnto ψ) : F) := rfl
  rw [h1]
  refine (ContinuousLinearMap.le_opNorm (comp S T - z • (1 : S →L[ℂ] S)) (S.orthogonalProjectionOnto ψ)).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact S.norm_orthogonalProjectionOnto_apply_le ψ

/-- If a unitary almost preserves the matrix elements of an operator, it almost commutes with it. -/
theorem comm_of_inner {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
    {U Z : S →L[ℂ] S} (hU : U ∈ unitary (S →L[ℂ] S)) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ x y, ‖⟪U y, Z (U x)⟫_ℂ - ⟪y, Z x⟫_ℂ‖ ≤ η * ‖x‖ * ‖y‖) : ‖Z * U - U * Z‖ ≤ η := by
  let e := Unitary.linearIsometryEquiv ⟨U, hU⟩
  have he : ∀ x, e x = U x := fun _ => rfl
  refine ContinuousLinearMap.opNorm_le_bound _ hη fun x => ?_
  set v := (Z * U - U * Z) x with hv
  have hv' : v = Z (e x) - e (Z x) := rfl
  set y := e.symm v with hy
  have hey : e y = v := e.apply_symm_apply v
  have hny : ‖y‖ = ‖v‖ := e.symm.norm_map v
  have h1 := h x y
  rw [← he, ← he, ← e.inner_map_map y (Z x), hey, ← inner_sub_right, ← hv', inner_self_eq_norm_sq_to_K, hny] at h1
  have h2 : ‖v‖ ^ 2 ≤ η * ‖x‖ * ‖v‖ := by
    refine le_trans (le_of_eq ?_) h1
    rw [norm_pow]
    simp
  rcases (norm_nonneg v).eq_or_lt with h3 | h3
  · rw [← h3]; positivity
  · rw [pow_two] at h2
    exact le_of_mul_le_mul_right h2 h3

end compress

/-- **Protection for one line.** The loops of representatives that vanish near `K` satisfy the Heisenberg
relations up to a small error, and they almost commute with the measurement. -/
theorem near_scalar (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (χ : OpenPartialHomeomorph R.X ℂ) (_ : HolChart χ)
      (_ : χ.target = Metric.ball 0 1) (K : Set R.X) (_ : IsCompact K) (_ : K ⊆ χ.source) (m : ℕ),
      ∃ C : ℝ, Eventually R A k fun M N F _ _ _ W a D => M.Near W N D ε₀ → ∀ A₀ ∈ W.fieldAlg (M.region K),
        ‖M.P W a D N * A₀ * M.P W a D N - (M.tr W a D N A₀ / 3 ^ R.g) • M.P W a D N‖ ≤
          C / M.L ^ m * ‖A₀‖ := by
  obtain ⟨ε, C₁, hε, hC₁, Hs⟩ := scalar_of_almost_commute R.g
  have hpi := Real.pi_pos
  set ε₀ : ℝ := ε / (6 * Real.pi) with hε₀
  have h0 : 0 < ε₀ := by positivity
  refine ⟨ε₀, h0, fun χ hχ hdisc K hK hKχ m => ?_⟩
  have hr := rankStatement KZ R A k
  choose b G f O c hbf hG hO hKO hb hGc using fun l => rep_off hχ hdisc hK hKχ (R.basis.gauge l)
  have hpair : ∀ l l', pairing R.h R.area (b l) (b l') = pairing R.h R.area (R.basis.e l) (R.basis.e l') :=
    fun l l' => pairing_exact_shift R (hbf l) (hbf l')
  have hcom : ∀ l, ∃ C : ℝ, Eventually R A k fun M N F _ _ _ W a D =>
      ∀ A₀ ∈ W.fieldAlg (M.region K), ∀ ψ ψ' φ φ' : F, M.Loop W N a D (b l) (G l) ψ φ →
        M.Loop W N a D (b l) (G l) ψ' φ' →
          ‖⟪φ', A₀ φ⟫_ℂ - ⟪ψ', A₀ ψ⟫_ℂ‖ ≤ C / M.L ^ m * ‖A₀‖ * ‖ψ‖ * ‖ψ'‖ := fun l => by
    have hb' : ∀ χ', HolChart χ' → ∀ z ∈ χ'.target, χ'.symm z ∈ O l → (b l).1 χ' z = 0 :=
      fun χ' hχ' z hz hzO => by
        have h7 := hb l _ hzO χ' hχ' (χ'.map_target hz)
        rwa [χ'.right_inv hz] at h7
    rcases K.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact commutes F2 R A k (b l) (G l) (hG l) K (O l) hK (hO l) (hKO l) hb' 1 norm_one (by simp [h]) m
    · exact commutes F2 R A k (b l) (G l) (hG l) K (O l) hK (hO l) (hKO l) hb' (c l)
        (by rw [← hGc l x (hKO l hx), (hG l).1]) (fun y hy => hGc l y (hKO l hy)) m
  choose Cl hCl using hcom
  -- the curvature for the new forms and for the forms of the basis
  have hcurv : ∀ p : (Fin R.g ⊕ Fin R.g) × (Fin R.g ⊕ Fin R.g), Eventually R A k fun M N F _ _ _ W a D =>
      ‖M.chernAt W N a D (b p.1) (b p.2) - M.chernAt W N a D (R.basis.e p.1) (R.basis.e p.2)‖ ≤ 2 * ε₀ :=
    fun p => by
      have hi : ∃ _ : Fin R.g, True := by
        rcases p.1 with i | i <;> exact ⟨i, trivial⟩
      obtain ⟨i, -⟩ := hi
      obtain ⟨L₁, h₁⟩ := chernAt_one_matrix F2 R A k hr i (b p.1) (b p.2) h0
      obtain ⟨L₂, h₂⟩ := chernAt_one_matrix F2 R A k hr i (R.basis.e p.1) (R.basis.e p.2) h0
      refine ⟨max L₁ L₂, fun M hM N hN F _ _ _ W a D hD => ?_⟩
      have e1 := h₁ M ((le_max_left _ _).trans hM) N hN F W a D hD
      have e2 := h₂ M ((le_max_right _ _).trans hM) N hN F W a D hD
      rw [hpair] at e1
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add e1 ?_).trans_eq (two_mul _).symm)
      rwa [norm_sub_rev]
  obtain ⟨L₁, h₁⟩ := ev_all R A k hcurv
  obtain ⟨L₂, h₂⟩ := ev_all R A k fun p : (Fin R.g ⊕ Fin R.g) × (Fin R.g ⊕ Fin R.g) =>
    smooth_pair R A k F2 (b p.1) (b p.2)
  obtain ⟨L₃, h₃⟩ := ev_all R A k hCl
  obtain ⟨L₄, h₄⟩ := hr
  refine ⟨C₁ * ∑ l, |Cl l|, max (max L₁ L₂) (max L₃ L₄), ?_⟩
  intro M hM N hN F _ _ _ W a D hD hnear A₀ hA
  have hM₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have hM₂ := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have hM₃ := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM₄ := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hL := M.L_pos
  have hrank : Module.finrank ℂ (M.ground W a D N) = 3 ^ R.g := h₄ M hM₄ N hN F W a D hD
  have hfin : FiniteDimensional ℂ (M.ground W a D N) :=
    FiniteDimensional.of_finrank_pos (by rw [hrank]; positivity)
  have hcl : (M.ground W a D N).topologicalClosure = M.ground W a D N :=
    (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq
  -- the loop operators
  have hs : ∀ l, ContDiff ℝ 1 fun t : ℝ => M.P W (a + t • b l) D N := fun l => by
    have e1 := h₂ M hM₂ N hN F W a D hD (l, l)
    have e2 : (fun t : ℝ => M.P W (a + t • b l) D N) =
        (fun t : ℝ × ℝ => M.P W (a + t.1 • b l + t.2 • b l) D N) ∘ fun t : ℝ => (t, (0 : ℝ)) := by
      funext t
      simp
    rw [e2]
    exact (e1.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  choose U hU hUl using fun l => exists_loopOp W N a D (hG l) (hs l)
  have hrel : ∀ l l', ‖U l * U l' - phase l l' • (U l' * U l)‖ ≤ ε := fun l l' => by
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun ψ => ?_
    have e₁ := (hUl l ψ _).2 rfl
    have e₂₁ := (hUl l' (U l ψ) _).2 rfl
    have e₂ := (hUl l' ψ _).2 rfl
    have e₁₂ := (hUl l (U l' ψ) _).2 rfl
    have h := loops_of_curv W N a D (hG l) (hG l') ((h₂ M hM₂ N hN F W a D hD (l, l')).of_le (by simp))
      (c := 1 / 3 * pairing R.h R.area (R.basis.e l) (R.basis.e l')) (ε := 3 * ε₀) (fun t _ => by
        have e3 := h₁ M hM₁ N hN F W (a + t.1 • b l + t.2 • b l') D hD (l, l')
        have e4 := hnear (a + t.1 • b l + t.2 • b l') l l'
        dsimp only at e3
        have e5 := norm_add_le_of_le e3 e4
        rw [← add_assoc, sub_add_cancel] at e5
        exact e5.trans_eq (by ring)) e₁ e₂₁ e₂ e₁₂
    have h5 : exp (2 * Real.pi * I * ((1 / 3 * pairing R.h R.area (R.basis.e l) (R.basis.e l') : ℝ) : ℂ)) =
        phase l l' := by
      rw [phase, symp_single]
      congr 1
      push_cast
      ring
    rw [h5] at h
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · rfl
    · rw [hε₀]
      field_simp
      norm_num
  -- the measurement in the ground space
  set S := ∑ l, |Cl l| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hη : 0 ≤ S / M.L ^ m * ‖A₀‖ := by positivity
  have hZ : ∀ l, ‖comp (M.ground W a D N) A₀ * U l - U l * comp (M.ground W a D N) A₀‖ ≤
      S / M.L ^ m * ‖A₀‖ := fun l => by
    refine comm_of_inner (hU l) hη fun x y => ?_
    rw [inner_comp, inner_comp]
    refine (h₃ M hM₃ N hN F W a D hD l A₀ hA x y _ _ ((hUl l x _).2 rfl) ((hUl l y _).2 rfl)).trans ?_
    have e1 : Cl l ≤ S := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun l => |Cl l|) (fun j _ => abs_nonneg _) (Finset.mem_univ l))
    have e2 : Cl l / M.L ^ m ≤ S / M.L ^ m := div_le_div_of_nonneg_right e1 (by positivity)
    gcongr
    · exact le_rfl
    · exact le_rfl
  have hfinal := Hs _ hrank U hU hrel (comp (M.ground W a D N) A₀) _ hη hZ
  have htr : M.tr W a D N A₀ = LinearMap.trace ℂ (M.ground W a D N)
      (comp (M.ground W a D N) A₀ : M.ground W a D N →ₗ[ℂ] M.ground W a D N) := trOn_congr hcl A₀
  have hP : M.P W a D N = (M.ground W a D N).starProjection := by
    have key : ∀ (K K' : Submodule ℂ F) [K.HasOrthogonalProjection] [K'.HasOrthogonalProjection], K = K' →
        K.starProjection = K'.starProjection := by
      intro K K' _ _ hK
      subst hK
      rfl
    exact key _ _ hcl
  rw [hP, htr]
  refine (norm_compress_sub_le _ _ _).trans (hfinal.trans (le_of_eq ?_))
  ring

end Protect

/-- **Protection from nearly scalar curvature, for one line.** There is an `ε` such that for every line whose
curvature is `-(1/3) ∫ b ∧ b'` up to `ε` the measurements in a disc are scalars up to rapidly small
errors. The constants do not depend on the line. -/
theorem protection_of_near (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (χ : OpenPartialHomeomorph R.X ℂ) (_ : HolChart χ)
      (_ : χ.target = Metric.ball 0 1) (K : Set R.X) (_ : IsCompact K) (_ : K ⊆ χ.source) (m : ℕ),
      ∃ C : ℝ, Eventually R A k fun M N F _ _ _ W a D => M.Near W N D ε₀ → ∀ A₀ ∈ W.fieldAlg (M.region K),
        ‖M.P W a D N * A₀ * M.P W a D N - (M.tr W a D N A₀ / 3 ^ R.g) • M.P W a D N‖ ≤
          C / M.L ^ m * ‖A₀‖ :=
  Protect.near_scalar F2 KZ R A k

/-- **Protection from scalar curvature.** -/
theorem protection_of_scalar (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ)
    (k : ℕ) (hs : FluxScalar R A k) (χ : OpenPartialHomeomorph R.X ℂ) (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) (K : Set R.X) (hK : IsCompact K) (hKχ : K ⊆ χ.source) (m : ℕ) :
    ∃ C : ℝ, Eventually R A k fun M N F _ _ _ W a D => ∀ A₀ ∈ W.fieldAlg (M.region K),
      ‖M.P W a D N * A₀ * M.P W a D N - (M.tr W a D N A₀ / 3 ^ R.g) • M.P W a D N‖ ≤ C / M.L ^ m * ‖A₀‖ := by
  obtain ⟨ε₀, h0, H⟩ := protection_of_near F2 KZ R A k
  obtain ⟨C, L₁, h₁⟩ := H χ hχ hdisc K hK hKχ m
  obtain ⟨L₂, h₂⟩ := Protect.ev_all R A k fun p : (Fin R.g ⊕ Fin R.g) × (Fin R.g ⊕ Fin R.g) =>
    hs (R.basis.e p.1) (R.basis.e p.2) ε₀ h0
  exact ⟨C, max L₁ L₂, fun M hM N hN F _ _ _ W a D hD A₀ hA =>
    h₁ M ((le_max_left _ _).trans hM) N hN F W a D hD
      (fun a' l l' => h₂ M ((le_max_right _ _).trans hM) N hN F W a' D hD (l, l')) A₀ hA⟩

end LaughlinBerry
