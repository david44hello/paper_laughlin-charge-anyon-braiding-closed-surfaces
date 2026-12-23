-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Final
public import LaughlinBerry.DbarL2

@[expose] public section

/-!
# The flux loops act irreducibly

The transports around the loops of the symplectic basis satisfy the relations of the finite Heisenberg group
up to a small error, and the ground space has the dimension `3ᵍ`. So an operator that commutes with all of
them is a scalar. For the projection to an invariant subspace this means that the subspace is trivial.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

open Protect

/-- The projection to an invariant subspace commutes with a unitary operator. -/
theorem Irreducible.proj_comm {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
    {U : G →L[ℂ] G} (hU : U ∈ unitary (G →L[ℂ] G)) (T : Submodule ℂ G) (hT : ∀ x ∈ T, U x ∈ T) :
    T.starProjection * U = U * T.starProjection := by
  let e := Unitary.linearIsometryEquiv ⟨U, hU⟩
  have he : ∀ x, e x = U x := fun _ => rfl
  have hsur : ∀ y ∈ T, ∃ y' ∈ T, U y' = y := by
    let u : T →ₗ[ℂ] T := (U : G →ₗ[ℂ] G).restrict hT
    have hinj : Function.Injective u := fun x y h => by
      have h1 : U x = U y := congrArg Subtype.val h
      rw [← he, ← he] at h1
      exact Subtype.ext (e.injective h1)
    intro y hy
    obtain ⟨y', h⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨y, hy⟩
    exact ⟨y', y'.2, congrArg Subtype.val h⟩
  ext x
  change T.starProjection (U x) = U (T.starProjection x)
  refine Submodule.eq_starProjection_of_mem_orthogonal (hT _ (T.starProjection_apply_mem x)) ?_
  rw [Submodule.mem_orthogonal]
  intro y hy
  obtain ⟨y', hy', rfl⟩ := hsur y hy
  rw [← map_sub, ← he, ← he, e.inner_map_map]
  exact Submodule.sub_starProjection_mem_orthogonal x y' hy'

/-- **The flux loops act irreducibly** (Section 8): at the filling `L² = 3 (N + g - 1) + k` and for large
`L`, a subspace of the ground space that the transports around all loops of the symplectic basis preserve is zero or the whole ground space. -/
theorem flux_irreducible (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
    (R : RefSurface) (A : ℝ) (k : ℕ) :
    ∃ L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (D : R.X →₀ ℕ), D.degree = k →
      ∀ S ≤ M.ground W a D N,
        (∀ l, ∀ ψ ∈ S, ∀ φ, M.Loop W N a D (R.basis.e l) (R.basis.G l) ψ φ → φ ∈ S) →
          S = ⊥ ∨ S = M.ground W a D N := by
  obtain ⟨ε, C₁, hε, hC₁, Hs⟩ := scalar_of_almost_commute R.g
  have hpi := Real.pi_pos
  have hcurv : ∀ p : (Fin R.g ⊕ Fin R.g) × (Fin R.g ⊕ Fin R.g), Eventually R A k fun M N F _ _ _ W a D =>
      ‖M.chernAt W N a D (R.basis.e p.1) (R.basis.e p.2) +
        ((1 / 3 * pairing R.h R.area (R.basis.e p.1) (R.basis.e p.2) : ℝ) : ℂ) • M.P W a D N‖ ≤
          ε / (2 * Real.pi) := fun p => by
    obtain ⟨C, L₁, h₁⟩ := response_flux DbarL2.dbarL2Estimate_holds KZ R A k
      (protected_all DbarL2.dbarL2Estimate_holds KZ TU R A k) (R.basis.e p.1) (R.basis.e p.2) 1
    refine ⟨max L₁ (|C| * (2 * Real.pi / ε)), fun M hM N hN F _ _ _ W a D hD =>
      (h₁ M ((le_max_left _ _).trans hM) N hN F W a D hD).trans ?_⟩
    rw [pow_one, div_le_iff₀ M.L_pos]
    have h2 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hM) (by positivity : 0 ≤ ε / (2 * Real.pi))
    refine (le_abs_self C).trans (le_trans (le_of_eq ?_) h2)
    field_simp
  obtain ⟨L₁, h₁⟩ := ev_all R A k hcurv
  obtain ⟨L₂, h₂⟩ := ev_all R A k fun p : (Fin R.g ⊕ Fin R.g) × (Fin R.g ⊕ Fin R.g) =>
    smooth_pair R A k DbarL2.dbarL2Estimate_holds (R.basis.e p.1) (R.basis.e p.2)
  obtain ⟨L₄, h₄⟩ := rankStatement KZ R A k
  refine ⟨max L₁ (max L₂ L₄), ?_⟩
  intro M hM N hN F _ _ _ W a D hD S hS hinv
  have hM₁ := (le_max_left _ _).trans hM
  have hM₂ := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM₄ := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hrank : Module.finrank ℂ (M.ground W a D N) = 3 ^ R.g := h₄ M hM₄ N hN F W a D hD
  have hfin : FiniteDimensional ℂ (M.ground W a D N) :=
    FiniteDimensional.of_finrank_pos (by rw [hrank]; positivity)
  have hs : ∀ l, ContDiff ℝ 1 fun t : ℝ => M.P W (a + t • R.basis.e l) D N := fun l => by
    have e1 := h₂ M hM₂ N hN F W a D hD (l, l)
    have e2 : (fun t : ℝ => M.P W (a + t • R.basis.e l) D N) =
        (fun t : ℝ × ℝ => M.P W (a + t.1 • R.basis.e l + t.2 • R.basis.e l) D N) ∘
          fun t : ℝ => (t, (0 : ℝ)) := by
      funext t
      simp
    rw [e2]
    exact (e1.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  choose U hU hUl using fun l => exists_loopOp W N a D (R.basis.gauge l) (hs l)
  have hrel : ∀ l l', ‖U l * U l' - phase l l' • (U l' * U l)‖ ≤ ε := fun l l' => by
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun ψ => ?_
    have h := loops_of_curv W N a D (R.basis.gauge l) (R.basis.gauge l')
      ((h₂ M hM₂ N hN F W a D hD (l, l')).of_le (by simp))
      (c := 1 / 3 * pairing R.h R.area (R.basis.e l) (R.basis.e l')) (ε := ε / (2 * Real.pi))
      (fun t _ => h₁ M hM₁ N hN F W (a + t.1 • R.basis.e l + t.2 • R.basis.e l') D hD (l, l'))
      ((hUl l ψ _).2 rfl) ((hUl l' (U l ψ) _).2 rfl) ((hUl l' ψ _).2 rfl) ((hUl l (U l' ψ) _).2 rfl)
    have h5 : exp (2 * Real.pi * I * ((1 / 3 * pairing R.h R.area (R.basis.e l) (R.basis.e l') : ℝ) : ℂ)) =
        phase l l' := by
      rw [phase, symp_single]
      congr 1
      push_cast
      ring
    rw [h5] at h
    refine le_trans (le_of_eq rfl) (h.trans (le_of_eq ?_))
    change 2 * Real.pi * (ε / (2 * Real.pi)) * ‖ψ‖ = ε * ‖ψ‖
    field_simp
  -- the projection to the invariant subspace is a scalar
  let T : Submodule ℂ (M.ground W a D N) := S.comap (M.ground W a D N).subtype
  have hT : ∀ l, ∀ x ∈ T, U l x ∈ T := fun l x hx => hinv l x hx _ ((hUl l x _).2 rfl)
  obtain ⟨c, hZ'⟩ : ∃ c : ℂ, ∀ x, T.starProjection x = c • x := by
    refine ⟨LinearMap.trace ℂ (M.ground W a D N)
      (T.starProjection : M.ground W a D N →ₗ[ℂ] M.ground W a D N) / 3 ^ R.g, fun x => ?_⟩
    have hZ := Hs _ hrank U hU hrel T.starProjection 0 le_rfl fun l => by
      rw [Irreducible.proj_comm (hU l) T (hT l), sub_self, norm_zero]
    rw [mul_zero] at hZ
    have h := (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_mul_of_nonneg_right hZ (norm_nonneg x))
    rw [zero_mul, norm_le_zero_iff] at h
    exact sub_eq_zero.1 h
  by_cases h0 : S = ⊥
  · exact Or.inl h0
  · obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    have hyT : (⟨y, hS hy⟩ : M.ground W a D N) ∈ T := hy
    have h1 := Submodule.starProjection_eq_self_iff.2 hyT
    have h2 : c • (⟨y, hS hy⟩ : M.ground W a D N) = ⟨y, hS hy⟩ := by
      rwa [hZ'] at h1
    have h3 : c = 1 := by
      have h4 : (c - 1) • y = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]
        exact congrArg Subtype.val h2
      exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right hy0)
    refine Or.inr (le_antisymm hS fun x hx => ?_)
    have h5 : T.starProjection ⟨x, hx⟩ = ⟨x, hx⟩ := by
      rw [hZ', h3, one_smul]
    have h6 := T.starProjection_apply_mem ⟨x, hx⟩
    rw [h5] at h6
    exact h6

end LaughlinBerry
