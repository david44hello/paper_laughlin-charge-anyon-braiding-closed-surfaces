-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Protect

@[expose] public section

/-!
# Gauges, and the covariance of the curvature

Gauges multiply, and every exact form has a gauge. If two fluxes differ by a form with a gauge, the ground
projections and the curvatures are conjugate by one unitary.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

section gauges

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {a b : closedForms X} {G G' : X → ℂ}

theorem IsGauge.differentiableAt (h : IsGauge a G) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {z : ℂ}
    (hz : z ∈ χ.target) : DifferentiableAt ℝ (fun ζ => G (χ.symm ζ)) z :=
  ((h.2.1 χ hχ).contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp)

theorem IsGauge.ne_zero (h : IsGauge a G) (x : X) : G x ≠ 0 := by
  rw [← norm_ne_zero_iff, h.1]
  exact one_ne_zero

theorem IsGauge.zero : IsGauge (0 : closedForms X) fun _ => 1 := by
  refine ⟨fun _ => norm_one, fun _ _ => contDiffOn_const, fun χ _ z _ => ?_⟩
  have h : (0 : closedForms X).1 χ z = 0 := rfl
  rw [dbarC_const, h]
  ring

theorem IsGauge.add (h : IsGauge a G) (h' : IsGauge b G') : IsGauge (a + b) fun x => G x * G' x := by
  refine ⟨fun x => by rw [norm_mul, h.1, h'.1, one_mul], fun χ hχ => (h.2.1 χ hχ).mul (h'.2.1 χ hχ),
    fun χ hχ z hz => ?_⟩
  have h1 := dbarC_mul (h.differentiableAt hχ hz) (h'.differentiableAt hχ hz)
  have h2 : (a + b).1 χ z = a.1 χ z + b.1 χ z := rfl
  rw [h1, h.2.2 χ hχ z hz, h'.2.2 χ hχ z hz, h2]
  ring

theorem IsGauge.neg (h : IsGauge a G) : IsGauge (-a) fun x => conj (G x) := by
  refine ⟨fun x => by rw [RCLike.norm_conj, h.1], fun χ hχ => conjCLE.contDiff.comp_contDiffOn (h.2.1 χ hχ),
    fun χ hχ z hz => ?_⟩
  have h0 := h.differentiableAt hχ hz
  have hc : DifferentiableAt ℝ (fun ζ => conj (G (χ.symm ζ))) z :=
    conjCLE.differentiableAt.comp z h0
  have h1 := dbarC_mul h0 hc
  have h2 : (fun ζ => G (χ.symm ζ) * conj (G (χ.symm ζ))) = fun _ => (1 : ℂ) := by
    funext ζ
    rw [mul_conj, normSq_eq_norm_sq, h.1]
    simp
  have h3 : (-a).1 χ z = -a.1 χ z := rfl
  have h4 : G (χ.symm z) * conj (G (χ.symm z)) = 1 := congrFun h2 z
  rw [h2, dbarC_const, h.2.2 χ hχ z hz] at h1
  rw [h3]
  have h5 := h.ne_zero (χ.symm z)
  apply mul_left_cancel₀ h5
  linear_combination -h1 + 2 * Real.pi * I * a.1 χ z * G (χ.symm z) * h4 -
    2 * Real.pi * I * a.1 χ z * G (χ.symm z) * h4

theorem IsGauge.int (h : IsGauge a G) (n : ℤ) : IsGauge ((n : ℝ) • a) fun x => G x ^ n := by
  induction n using Int.induction_on with
  | zero => simpa using IsGauge.zero (X := X)
  | succ n ih =>
    have h1 := ih.add h
    have h2 : (((n : ℤ) + 1 : ℤ) : ℝ) • a = ((n : ℤ) : ℝ) • a + a := by
      push_cast
      rw [add_smul, one_smul]
    rw [h2]
    convert h1 using 2 with x
    rw [zpow_add₀ (h.ne_zero x), zpow_one]
  | pred n ih =>
    have h1 := ih.add h.neg
    have h2 : ((-(n : ℤ) - 1 : ℤ) : ℝ) • a = ((-(n : ℤ) : ℤ) : ℝ) • a + -a := by
      push_cast
      module
    rw [h2]
    convert h1 using 2 with x
    have h3 : G x * conj (G x) = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, h.1]
      simp
    rw [zpow_sub₀ (h.ne_zero x), zpow_one, div_eq_mul_inv, eq_inv_of_mul_eq_one_right h3]

theorem IsGauge.sum {ι : Type*} (s : Finset ι) {a : ι → closedForms X} {G : ι → X → ℂ}
    (h : ∀ i ∈ s, IsGauge (a i) (G i)) : IsGauge (∑ i ∈ s, a i) fun x => ∏ i ∈ s, G i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsGauge.zero (X := X)
  | insert i s hi ih =>
    have h1 := (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi, Finset.prod_insert hi] using h1

/-- The gauge of an exact form. -/
theorem IsDiff.gauge {f : X → ℝ} (h : IsDiff a f) : IsGauge a fun x => Twist.e (f x) := by
  refine ⟨fun x => Twist.norm_e _, fun χ hχ => Twist.contDiff_e.comp_contDiffOn (h.1 χ hχ),
    fun χ hχ z hz => ?_⟩
  have h1 : DifferentiableAt ℝ (fun ζ => f (χ.symm ζ)) z :=
    ((h.1 χ hχ).contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp)
  rw [Twist.dbarC_e h1, h.2 χ hχ z hz]

end gauges

/-! ### Conjugation by a unitary -/

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem norm_conjStar (Γ : F ≃ₗᵢ[ℂ] F) (T : F →L[ℂ] F) : ‖Γ.conjStarAlgEquiv T‖ = ‖T‖ :=
  NonUnitalStarAlgHom.norm_map Γ.conjStarAlgEquiv Γ.conjStarAlgEquiv.injective T

/-- The conjugation as a continuous real linear equivalence. -/
def conjCLE' (Γ : F ≃ₗᵢ[ℂ] F) : (F →L[ℂ] F) ≃L[ℝ] (F →L[ℂ] F) :=
  LinearIsometryEquiv.toContinuousLinearEquiv
    { toLinearEquiv := (Γ.conjStarAlgEquiv.toAlgEquiv.toLinearEquiv).restrictScalars ℝ
      norm_map' := fun T => norm_conjStar Γ T }

theorem conjCLE'_apply (Γ : F ≃ₗᵢ[ℂ] F) (T : F →L[ℂ] F) : conjCLE' Γ T = Γ.conjStarAlgEquiv T := rfl

/-- The curvature of a conjugate family. -/
theorem chern_conj {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Γ : F ≃ₗᵢ[ℂ] F)
    (Φ : V → F →L[ℂ] F) (p u v : V) :
    chern (fun q => Γ.conjStarAlgEquiv (Φ q)) p u v = Γ.conjStarAlgEquiv (chern Φ p u v) := by
  have h : fderiv ℝ (fun q => Γ.conjStarAlgEquiv (Φ q)) p =
      ((conjCLE' Γ : (F →L[ℂ] F) →L[ℝ] (F →L[ℂ] F))).comp (fderiv ℝ Φ p) :=
    (conjCLE' Γ).comp_fderiv (f := Φ) (x := p)
  simp only [chern, curvature, h, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE'_apply, map_smul, map_mul, map_sub]

variable {R : RefSurface} {A : ℝ}

/-- **Covariance of the ground projections.** -/
theorem P_gauge {M : MagLine R A} (W : FockRep M.Space F) {b : closedForms R.X} {G : R.X → ℂ}
    (hG : IsGauge b G) : ∃ Γ : F ≃ₗᵢ[ℂ] F, ∀ a D N,
      M.P W (a + b) D N = Γ.conjStarAlgEquiv (M.P W a D N) := by
  obtain ⟨V, Γ, -, -, h⟩ := gauge_ground W hG
  refine ⟨Γ, fun a D N => ?_⟩
  have h1 : (M.ground W (a + b) D N).topologicalClosure =
      (M.ground W a D N).topologicalClosure.map (Γ.toLinearEquiv : F →ₗ[ℂ] F) := by
    apply SetLike.coe_injective
    have h2 : (M.ground W (a + b) D N : Set F) = Γ '' (M.ground W a D N : Set F) := by
      ext ψ
      constructor
      · intro hψ
        refine ⟨Γ.symm ψ, (h a D N _).2 ?_, Γ.apply_symm_apply ψ⟩
        rw [Γ.apply_symm_apply]
        exact hψ
      · rintro ⟨φ, hφ, rfl⟩
        exact (h a D N φ).1 hφ
    rw [Submodule.topologicalClosure_coe, Submodule.map_coe, Submodule.topologicalClosure_coe, h2]
    exact (Γ.toHomeomorph.image_closure _).symm
  have key : ∀ (K K' : Submodule ℂ F) [K.HasOrthogonalProjection] [K'.HasOrthogonalProjection], K = K' →
      K.starProjection = K'.starProjection := by
    intro K K' _ _ hK
    subst hK
    rfl
  ext ψ
  rw [LineData.P, key _ _ h1, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  exact Submodule.starProjection_map_apply Γ _ ψ

/-- **Covariance of the curvature.** -/
theorem chernAt_gauge {M : MagLine R A} (W : FockRep M.Space F) {c : closedForms R.X} {G : R.X → ℂ}
    (hG : IsGauge c G) : ∃ Γ : F ≃ₗᵢ[ℂ] F, (∀ a D N,
      M.P W (a + c) D N = Γ.conjStarAlgEquiv (M.P W a D N)) ∧ ∀ N a D b b',
        M.chernAt W N (a + c) D b b' = Γ.conjStarAlgEquiv (M.chernAt W N a D b b') := by
  obtain ⟨Γ, h⟩ := P_gauge W hG
  refine ⟨Γ, h, fun N a D b b' => ?_⟩
  rw [LineData.chernAt, LineData.chernAt, ← chern_conj]
  congr 1
  funext t
  rw [← h]
  congr 1
  abel

theorem norm_chernAt_gauge {M : MagLine R A} (W : FockRep M.Space F) {c : closedForms R.X} {G : R.X → ℂ}
    (hG : IsGauge c G) (N : ℕ) (a : closedForms R.X) (D : R.X →₀ ℕ) (b b' : closedForms R.X) (r : ℂ) :
    ‖M.chernAt W N (a + c) D b b' + r • M.P W (a + c) D N‖ = ‖M.chernAt W N a D b b' + r • M.P W a D N‖ := by
  obtain ⟨Γ, h1, h2⟩ := chernAt_gauge W hG
  rw [h1, h2, ← map_smul, ← map_add, norm_conjStar]

end LaughlinBerry
