-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Fock
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

@[expose] public section

/-!
# Projections to images of moving spaces

Let `V x` be orthogonal projections with ranges of finite dimension, and let the operators `S x` be injective
on these ranges. If both depend smoothly on `x`, so does the orthogonal projection to the image of the
range of `V x` under `S x`.
-/

open scoped ContDiff InnerProductSpace Topology

noncomputable section

namespace LaughlinBerry

namespace RangeProj

variable {G F : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The Gram operator of `S` on the range of `V`, and the identity on the complement. -/
def gram (S : G →L[ℂ] F) (V : G →L[ℂ] G) : G →L[ℂ] G :=
  ContinuousLinearMap.adjoint (S ∘L V) ∘L (S ∘L V) + (1 - V)

/-- The formula for the projection. -/
def proj (S : G →L[ℂ] F) (V : G →L[ℂ] G) : F →L[ℂ] F :=
  (S ∘L V) ∘L (Ring.inverse (gram S V) ∘L ContinuousLinearMap.adjoint (S ∘L V))

variable {S : G →L[ℂ] F} {V : G →L[ℂ] G}

theorem gram_apply (ψ : G) :
    gram S V ψ = ContinuousLinearMap.adjoint (S ∘L V) (S (V ψ)) + (ψ - V ψ) := rfl

theorem V_V (hV : IsStarProjection V) (ψ : G) : V (V ψ) = V ψ :=
  congrArg (fun B : G →L[ℂ] G => B ψ) hV.isIdempotentElem

theorem V_inner (hV : IsStarProjection V) (ψ φ : G) : ⟪V ψ, φ⟫_ℂ = ⟪ψ, V φ⟫_ℂ := by
  have h := ContinuousLinearMap.adjoint_inner_left V φ ψ
  rwa [show ContinuousLinearMap.adjoint V = V from hV.isSelfAdjoint] at h

theorem V_adj (hV : IsStarProjection V) (φ : F) : V (ContinuousLinearMap.adjoint (S ∘L V) φ) =
    ContinuousLinearMap.adjoint (S ∘L V) φ := by
  refine ext_inner_right ℂ fun ψ => ?_
  rw [V_inner hV, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  change ⟪φ, S (V (V ψ))⟫_ℂ = _
  rw [V_V hV]
  rfl

theorem isUnit_gram (hV : IsStarProjection V)
    [FiniteDimensional ℂ (LinearMap.range (V : G →ₗ[ℂ] G))]
    (hS : ∀ ψ, V ψ = ψ → S ψ = 0 → ψ = 0) : IsUnit (gram S V) := by
  have hinj : ∀ ψ, gram S V ψ = 0 → ψ = 0 := by
    intro ψ h
    have h1 : ⟪gram S V ψ, ψ⟫_ℂ = ⟪S (V ψ), S (V ψ)⟫_ℂ + ⟪ψ - V ψ, ψ - V ψ⟫_ℂ := by
      rw [gram_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left]
      congr 1
      have h2 : ⟪ψ - V ψ, V ψ⟫_ℂ = 0 := by
        rw [inner_sub_left, V_inner hV, V_V hV, sub_self]
      rw [inner_sub_right, h2, sub_zero]
    have h3 := congrArg (RCLike.re : ℂ → ℝ) h1
    rw [h, inner_zero_left, map_zero, map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h3
    have h4 : ‖S (V ψ)‖ = 0 := by nlinarith [sq_nonneg ‖S (V ψ)‖, sq_nonneg ‖ψ - V ψ‖]
    have h5 : ‖ψ - V ψ‖ = 0 := by nlinarith [sq_nonneg ‖S (V ψ)‖, sq_nonneg ‖ψ - V ψ‖]
    have h6 : V ψ = ψ := (sub_eq_zero.1 (norm_eq_zero.1 h5)).symm
    exact hS ψ h6 (by rw [← h6]; exact norm_eq_zero.1 h4)
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ⟨?_, fun η => ?_⟩
  · exact (injective_iff_map_eq_zero (gram S V)).2 hinj
  · let K := LinearMap.range (V : G →ₗ[ℂ] G)
    have hK : ∀ ψ : K, V ψ = ψ := by
      rintro ⟨_, φ, rfl⟩
      exact V_V hV φ
    have hm : ∀ ψ ∈ K, (gram S V : G →ₗ[ℂ] G) ψ ∈ K := by
      intro ψ hψ
      refine ⟨gram S V ψ, ?_⟩
      change V (gram S V ψ) = gram S V ψ
      rw [gram_apply, map_add, V_adj hV, hK ⟨ψ, hψ⟩, sub_self, map_zero]
    let T : K →ₗ[ℂ] K := (gram S V : G →ₗ[ℂ] G).restrict hm
    have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun ψ h =>
      Subtype.ext (hinj ψ (congrArg Subtype.val h))
    obtain ⟨g, hg⟩ := (LinearMap.injective_iff_surjective.1 hT) ⟨V η, η, rfl⟩
    have hg' : gram S V g = V η := congrArg Subtype.val hg
    refine ⟨g + (η - V η), ?_⟩
    have h7 : gram S V (η - V η) = η - V η := by
      rw [gram_apply, map_sub V, V_V hV, sub_self, map_zero, map_zero, zero_add, sub_zero]
    rw [map_add, hg', h7]
    abel

/-- The formula gives the projection to the image. -/
theorem proj_eq (hV : IsStarProjection V) [FiniteDimensional ℂ (LinearMap.range (V : G →ₗ[ℂ] G))]
    (hS : ∀ ψ, V ψ = ψ → S ψ = 0 → ψ = 0) (K : Submodule ℂ F) [K.HasOrthogonalProjection]
    (hK : ∀ φ, φ ∈ K ↔ ∃ ψ, V ψ = ψ ∧ S ψ = φ) : K.starProjection = proj S V := by
  have hu := isUnit_gram hV hS
  ext φ
  set u : G := Ring.inverse (gram S V) (ContinuousLinearMap.adjoint (S ∘L V) φ) with hudef
  have h1 : gram S V u = ContinuousLinearMap.adjoint (S ∘L V) φ :=
    congrArg (fun B : G →L[ℂ] G => B (ContinuousLinearMap.adjoint (S ∘L V) φ))
      (Ring.mul_inverse_cancel _ hu)
  change _ = S (V u)
  refine (Submodule.eq_starProjection_of_mem_orthogonal ((hK _).2 ⟨V u, V_V hV u, rfl⟩) ?_)
  refine (Submodule.mem_orthogonal _ _).2 fun χ hχ => ?_
  obtain ⟨ψ, hψ, rfl⟩ := (hK χ).1 hχ
  have h2 : S ψ = (S ∘L V) ψ := by rw [ContinuousLinearMap.comp_apply, hψ]
  rw [h2, ← ContinuousLinearMap.adjoint_inner_right, map_sub, ← h1, gram_apply]
  have h3 : ContinuousLinearMap.adjoint (S ∘L V) (S (V u)) + (u - V u) -
      ContinuousLinearMap.adjoint (S ∘L V) (S (V u)) = u - V u := by abel
  rw [h3, ← hψ, V_inner hV, map_sub, V_V hV, sub_self, inner_zero_right]

/-! ### Smoothness -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The adjoint as a real linear map. -/
def adjR : (G →L[ℂ] F) →L[ℝ] F →L[ℂ] G :=
  AddMonoidHom.toRealLinearMap
    (AddMonoidHom.mk' (fun B : G →L[ℂ] F => ContinuousLinearMap.adjoint B) fun B B' => map_add _ B B')
    (ContinuousLinearMap.adjoint : (G →L[ℂ] F) ≃ₗᵢ⋆[ℂ] F →L[ℂ] G).continuous

theorem adjR_apply (B : G →L[ℂ] F) : adjR B = ContinuousLinearMap.adjoint B := rfl

theorem contDiffAt_comp {G₁ G₂ G₃ : Type} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [NormedAddCommGroup G₃] [NormedSpace ℂ G₃]
    {f : E → G₂ →L[ℂ] G₃} {g : E → G₁ →L[ℂ] G₂} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) : ContDiffAt ℝ ∞ (fun y => f y ∘L g y) x := by
  have h : ContDiff ℝ ∞ fun p : (G₂ →L[ℂ] G₃) × (G₁ →L[ℂ] G₂) => p.1 ∘L p.2 :=
    (isBoundedBilinearMap_comp (𝕜 := ℂ)).contDiff.restrict_scalars ℝ
  exact h.contDiffAt.comp x (hf.prodMk hg)

/-- **The projection to a smooth image is smooth.** -/
theorem contDiffAt_proj {S : E → G →L[ℂ] F} {V : E → G →L[ℂ] G} {x : E} (hS : ContDiffAt ℝ ∞ S x)
    (hV : ContDiffAt ℝ ∞ V x) (hu : IsUnit (gram (S x) (V x))) :
    ContDiffAt ℝ ∞ (fun y => proj (S y) (V y)) x := by
  have h1 := contDiffAt_comp hS hV
  have h2 : ContDiffAt ℝ ∞ (fun y => ContinuousLinearMap.adjoint (S y ∘L V y)) x :=
    ContDiffAt.comp (g := adjR) x (ContinuousLinearMap.contDiff _).contDiffAt h1
  have h3 : ContDiffAt ℝ ∞ (fun y => gram (S y) (V y)) x :=
    (contDiffAt_comp h2 h1).add (contDiffAt_const.sub hV)
  obtain ⟨u, hu⟩ := hu
  have h4 : ContDiffAt ℝ ∞ (Ring.inverse : (G →L[ℂ] G) → G →L[ℂ] G) (gram (S x) (V x)) :=
    hu ▸ contDiffAt_ringInverse ℝ u
  have h5 : ContDiffAt ℝ ∞ (fun y => Ring.inverse (gram (S y) (V y))) x :=
    ContDiffAt.comp (g := Ring.inverse) x h4 h3
  exact contDiffAt_comp h1 (contDiffAt_comp h5 h2)

end RangeProj

end LaughlinBerry
