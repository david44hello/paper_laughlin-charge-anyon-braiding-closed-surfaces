-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Lift
public import LaughlinBerry.FockAlg
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

/-!
# The second quantization of a contraction

A contraction `T` between two one-particle spaces acts on the products of creation operators applied to the
vacuum. This extends to a contraction of the Fock spaces. For an isometry the map preserves the inner product,
and the general case follows with the isometry `f ↦ (T f, √(1 - T* T) f)` into the direct sum.
-/

open scoped InnerProductSpace

noncomputable section

namespace LaughlinBerry

namespace Contraction

open Lift

variable {E F K H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Isometries -/

section Isometry

variable (W : FockRep E F) (W' : FockRep K H) (V : E →ₗᵢ[ℂ] K)

/-- The map `f₁ ∧ … ∧ fₙ ↦ a(V f₁)* ⋯ a(V fₙ)* Ω`. -/
def along : Alg E →ₗ[ℂ] H :=
  (ContinuousLinearMap.apply ℂ H W'.vac : (H →L[ℂ] H) →ₗ[ℂ] H).comp
    (ExteriorAlgebra.lift ℂ ⟨(crₗ W').comp V.toLinearMap, fun f => crₗ_mul_self W' (V f)⟩).toLinearMap

theorem along_one : along W' V (one E) = W'.vac := by
  change (ExteriorAlgebra.lift ℂ ⟨(crₗ W').comp V.toLinearMap, fun f => crₗ_mul_self W' (V f)⟩
    (1 : ExteriorAlgebra ℂ E)) W'.vac = W'.vac
  rw [map_one]
  rfl

theorem along_wedge (u : E) (x : Alg E) : along W' V (Lift.wedge u x) = W'.cr (V u) (along W' V x) := by
  let y : ExteriorAlgebra ℂ E := x
  change (ExteriorAlgebra.lift ℂ ⟨(crₗ W').comp V.toLinearMap, fun f => crₗ_mul_self W' (V f)⟩
      (ExteriorAlgebra.ι ℂ u * y)) W'.vac =
    W'.cr (V u) ((ExteriorAlgebra.lift ℂ ⟨(crₗ W').comp V.toLinearMap,
      fun f => crₗ_mul_self W' (V f)⟩ y) W'.vac)
  rw [map_mul, ExteriorAlgebra.lift_ι_apply]
  rfl

/-- The annihilation operator of any vector `v`; the vector `f` is the image of `v` under the adjoint
of `V`. -/
theorem along_contr {v : K} {f : E} (h : ∀ g, ⟪v, V g⟫_ℂ = ⟪f, g⟫_ℂ) (x : Alg E) :
    along W' V (contr f x) = W'.a v (along W' V x) := by
  induction x using alg_induction with
  | h1 => rw [contr_one, map_zero, along_one, W'.a_vac]
  | hs r x hx => rw [map_smul, map_smul, map_smul, map_smul, hx]
  | ha x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | hw u x hx => rw [contr_wedge, map_sub, map_smul, along_wedge, along_wedge, hx, a_cr, h]

theorem inner_along (x y : Alg E) : ⟪along W' V x, along W' V y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction x using alg_induction generalizing y with
  | h1 =>
    rw [along_one]
    induction y using alg_induction with
    | h1 => rw [along_one, inner_one, inner_self_eq_norm_sq_to_K, W'.norm_vac]; simp
    | hs r x hx => rw [map_smul, inner_smul_right, inner_smul_right, hx]
    | ha x y hx hy => rw [map_add, inner_add_right, inner_add_right, hx, hy]
    | hw v x hx =>
      rw [along_wedge, Lift.inner_cr_right, W'.a_vac, inner_wedge', contr_one, inner_zero_left,
        inner_zero_left]
  | hs r x hx => rw [map_smul, inner_smul_left, inner_smul_left, hx]
  | ha x x' hx hy => rw [map_add, inner_add_left, inner_add_left, hx, hy]
  | hw v x hx =>
    rw [along_wedge, Lift.inner_cr_left, ← along_contr W' V (fun g => V.inner_map_map v g), hx,
      inner_wedge]

theorem norm_along (x : Alg E) : ‖along W' V x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_along]

/-- The second quantization of an isometry. -/
theorem exists_isometry : ∃ Γ : F →L[ℂ] H, (∀ ψ φ, ⟪Γ ψ, Γ φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) ∧ Γ W.vac = W'.vac ∧
    (∀ f ψ, Γ (W.cr f ψ) = W'.cr (V f) (Γ ψ)) ∧
    ∀ v f, (∀ g, ⟪v, V g⟫_ℂ = ⟪f, g⟫_ℂ) → ∀ ψ, W'.a v (Γ ψ) = Γ (W.a f ψ) := by
  have hb : ∀ x, ‖along W' V x‖ ≤ 1 * ‖toFock W x‖ := fun x => by
    rw [one_mul, norm_along, norm_toFock]
  let Γ : F →L[ℂ] H := (along W' V).extendOfNorm (toFock W)
  have hΓ : ∀ x, Γ (toFock W x) = along W' V x := fun x =>
    LinearMap.extendOfNorm_eq (toFock_dense W) ⟨1, hb⟩ x
  have hd := toFock_dense W
  refine ⟨Γ, fun ψ φ => ?_, by rw [← toFock_one W, hΓ, along_one], fun f ψ => ?_, fun v f h ψ => ?_⟩
  · refine hd.induction_on₂ (p := fun ψ φ => ⟪Γ ψ, Γ φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun x y => ?_) ψ φ
    rw [hΓ, hΓ, inner_along, inner_toFock]
  · refine congrFun (hd.equalizer (g := fun ψ => Γ (W.cr f ψ)) (h := fun ψ => W'.cr (V f) (Γ ψ))
      (by fun_prop) (by fun_prop) (funext fun x => ?_)) ψ
    change Γ (W.cr f (toFock W x)) = W'.cr (V f) (Γ (toFock W x))
    rw [← toFock_wedge, hΓ, hΓ, along_wedge]
  · refine congrFun (hd.equalizer (g := fun ψ => W'.a v (Γ ψ)) (h := fun ψ => Γ (W.a f ψ))
      (by fun_prop) (by fun_prop) (funext fun x => ?_)) ψ
    change W'.a v (Γ (toFock W x)) = Γ (W.a f (toFock W x))
    rw [← toFock_contr, hΓ, hΓ, along_contr W' V h]

end Isometry

/-! ### The dilation of a contraction -/

variable {E' F' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [NormedAddCommGroup F']
  [InnerProductSpace ℂ F'] [CompleteSpace F'] [CompleteSpace E] [CompleteSpace E']

/-- An operator `S` with `‖T f‖² + ‖S f‖² = ‖f‖²`. -/
theorem exists_defect (T : E →L[ℂ] E') (hT : ‖T‖ ≤ 1) :
    ∃ S : E →L[ℂ] E, ∀ f, ‖T f‖ ^ 2 + ‖S f‖ ^ 2 = ‖f‖ ^ 2 := by
  have h0 : (0 : E →L[ℂ] E) ≤ 1 - ContinuousLinearMap.adjoint T ∘L T := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    refine ContinuousLinearMap.isPositive_def'.2 ⟨?_, fun f => ?_⟩
    · rw [ContinuousLinearMap.isSelfAdjoint_iff', map_sub, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint]
      congr 1
      exact star_one _
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.one_apply, inner_self_eq_norm_sq, inner_self_eq_norm_sq, sub_nonneg]
      have h1 : ‖T f‖ ≤ ‖f‖ := by simpa using T.le_of_opNorm_le hT f
      gcongr
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h0
  refine ⟨S, fun f => ?_⟩
  have h2 : ⟪(1 - ContinuousLinearMap.adjoint T ∘L T) f, f⟫_ℂ = ⟪S f, S f⟫_ℂ := by
    rw [hS]
    exact ContinuousLinearMap.adjoint_inner_left S f (S f)
  rw [sub_apply, inner_sub_left, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.one_apply,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
  have h3 : ‖f‖ ^ 2 - ‖T f‖ ^ 2 = ‖S f‖ ^ 2 := by exact_mod_cast h2
  linarith

/-- The isometry `f ↦ (T f, S f)`. -/
def dilation (T : E →L[ℂ] E') (S : E →L[ℂ] E) (h : ∀ f, ‖T f‖ ^ 2 + ‖S f‖ ^ 2 = ‖f‖ ^ 2) :
    E →ₗᵢ[ℂ] WithLp 2 (E' × E) where
  toLinearMap := (WithLp.linearEquiv 2 ℂ (E' × E)).symm.toLinearMap.comp
    ((T : E →ₗ[ℂ] E').prod (S : E →ₗ[ℂ] E))
  norm_map' f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact h f

/-- The isometry `f ↦ (f, 0)`. -/
def first : E' →ₗᵢ[ℂ] WithLp 2 (E' × E) where
  toLinearMap := (WithLp.linearEquiv 2 ℂ (E' × E)).symm.toLinearMap.comp (LinearMap.inl ℂ E' E)
  norm_map' f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖f‖ ^ 2 + ‖(0 : E)‖ ^ 2 = ‖f‖ ^ 2
    simp

theorem inner_first (T : E →L[ℂ] E') (S : E →L[ℂ] E) (h : ∀ f, ‖T f‖ ^ 2 + ‖S f‖ ^ 2 = ‖f‖ ^ 2)
    (u : E') (f : E) : ⟪(first (E := E) u), dilation T S h f⟫_ℂ = ⟪u, T f⟫_ℂ := by
  rw [WithLp.prod_inner_apply]
  change ⟪u, T f⟫_ℂ + ⟪(0 : E), S f⟫_ℂ = _
  rw [inner_zero_left, add_zero]

end Contraction

open Contraction in
/-- **The second quantization of a contraction** between two one-particle spaces. It maps products of
creation operators applied to the vacuum to the products for the transformed vectors. -/
theorem FockRep.exists_secondQuant {E F E' F' : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E'] [NormedAddCommGroup F']
    [InnerProductSpace ℂ F'] [CompleteSpace F'] (W : FockRep E F) (W' : FockRep E' F')
    (T : E →L[ℂ] E') (hT : ‖T‖ ≤ 1) : ∃ Λ : F →L[ℂ] F', ‖Λ‖ ≤ 1 ∧ Λ W.vac = W'.vac ∧
      (∀ f ψ, Λ (W.cr f ψ) = W'.cr (T f) (Λ ψ)) ∧
      ∀ f ψ, W'.a f (Λ ψ) = Λ (W.a (ContinuousLinearMap.adjoint T f) ψ) := by
  obtain ⟨S, hS⟩ := exists_defect T hT
  let W₂ := Lift.rep (WithLp 2 (E' × E))
  obtain ⟨Γ, hΓ, hΓv, hΓc, hΓa⟩ := exists_isometry W W₂ (dilation T S hS)
  obtain ⟨Γ', hΓ', hΓv', hΓc', hΓa'⟩ := exists_isometry W' W₂ (first (E := E))
  have hn : ‖Γ‖ ≤ 1 := Γ.opNorm_le_bound zero_le_one fun ψ => le_of_eq (by
    rw [one_mul, norm_eq_sqrt_re_inner (𝕜 := ℂ), hΓ, ← norm_eq_sqrt_re_inner])
  have hn' : ‖Γ'‖ ≤ 1 := Γ'.opNorm_le_bound zero_le_one fun ψ => le_of_eq (by
    rw [one_mul, norm_eq_sqrt_re_inner (𝕜 := ℂ), hΓ', ← norm_eq_sqrt_re_inner])
  refine ⟨ContinuousLinearMap.adjoint Γ' ∘L Γ, ?_, ?_, fun f ψ => ?_, fun f ψ => ?_⟩
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) hn').trans hn
  · refine ext_inner_right ℂ fun φ => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, hΓv, ← hΓv', hΓ']
  · refine ext_inner_right ℂ fun φ => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, hΓc,
      Lift.inner_cr_left, hΓa' _ (T f), Lift.inner_cr_left, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left]
    intro g
    rw [← inner_conj_symm, inner_first, inner_conj_symm]
  · refine ext_inner_right ℂ fun φ => ?_
    rw [← Lift.inner_cr_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, hΓc',
      Lift.inner_cr_right, hΓa _ (ContinuousLinearMap.adjoint T f)]
    intro g
    rw [inner_first, ContinuousLinearMap.adjoint_inner_left]

/-- The second quantization of a contraction of one space. -/
theorem FockRep.exists_contraction {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep E F)
    (B : E →L[ℂ] E) (hB : ‖B‖ ≤ 1) : ∃ Λ : F →L[ℂ] F, ‖Λ‖ ≤ 1 ∧ Λ W.vac = W.vac ∧
      (∀ f ψ, Λ (W.cr f ψ) = W.cr (B f) (Λ ψ)) ∧
      ∀ f ψ, W.a f (Λ ψ) = Λ (W.a (ContinuousLinearMap.adjoint B f) ψ) :=
  W.exists_secondQuant W B hB

end LaughlinBerry
