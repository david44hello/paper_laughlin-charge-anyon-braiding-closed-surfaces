-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Transfer
public import LaughlinBerry.DbarL2
public import LaughlinDefs

@[expose] public section

/-!
# The gap with pins in every representation

The gap of the pinned Hamiltonian, for the projection to the pins and for separated points, was proved on
the exterior algebra of the lowest level. Here it is stated in any Hilbert space with annihilation
operators that satisfy the anticommutation relations.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface LaughlinGap

noncomputable section

namespace LaughlinSurface.SurfaceModel

variable {A : ℝ}

end LaughlinSurface.SurfaceModel

namespace LaughlinBerry

namespace Transfer

/-- A gap inequality goes over to every representation. -/
theorem Inter.gap {U F : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {c : CAR U F}
    {A : FockSpace U →L[ℂ] FockSpace U} {B : F →L[ℂ] F} (hI : Inter c A B) {γ : ℝ}
    (h : ∀ φ : FockSpace U, γ * (⟪φ, A φ⟫_ℂ).re ≤ ‖A φ‖ ^ 2) (ψ : F) :
    γ * (⟪ψ, B ψ⟫_ℂ).re ≤ ‖B ψ‖ ^ 2 := by
  obtain ⟨m, g, y, hg, hv, rfl⟩ := exists_decomp c ψ
  have h1 : B (∑ k, J c (g k) (y k)) = ∑ k, J c (g k) (A (y k)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => (hI (g k) (hv k) (y k)).1.symm
  rw [h1, ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_decomp c hg hv, inner_decomp c hg hv, Complex.re_sum,
    map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => (h (y k)).trans_eq ?_
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

end Transfer

/-- **The gap with pins** (Theorem 5.1). For magnetic lines, with one constant `γ` and one threshold for
all surfaces of geometry bounded by `A`, all lines and all divisors `D` of degree `k`:
`H_D² ≥ γ H_D`. For points with pairwise physical distance at least `s`, normalized evaluation vectors
`e i` exist, and the same holds with the sum of their occupations in place of `dΓ(Π_D)`. -/
theorem pins_gap (A : ℝ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ γ L₀ : ℝ, 0 < γ ∧ 1 ≤ L₀ ∧ ∀ S : SurfaceModel A, L₀ ≤ S.L → S.Near 0 →
      (∀ D : S.X →₀ ℕ, D.degree = k → ∀ ψ : S.F, γ * (⟪ψ, S.HPin D ψ⟫_ℂ).re ≤ ‖S.HPin D ψ‖ ^ 2) ∧
      ∀ p : Fin k → S.X,
        (∀ i j, i ≠ j → ENNReal.ofReal s ≤ (S.h.scale (S.L ^ 2) S.L_pos).riemDist (p i) (p j)) →
        (∃ e : Fin k → S.U, ∀ i, S.IsEval (p i) (e i)) ∧
        ∀ e : Fin k → S.U, (∀ i, S.IsEval (p i) (e i)) →
          ∀ ψ : S.F, γ * (⟪ψ, S.HOcc e ψ⟫_ℂ).re ≤ ‖S.HOcc e ψ‖ ^ 2 := by
  obtain ⟨γ, L₀, hγ, hL₀, H⟩ := magnetic_pins_gap DbarL2.dbarL2Estimate_holds A k hs
  refine ⟨γ, L₀, hγ, hL₀, fun S hL hS => ⟨fun D hD ψ => ?_, fun p hp => ⟨((H S hL hS).2 p hp).1, ?_⟩⟩⟩
  · exact (Transfer.Inter.pinned S.T (S.vanish D)ᗮ).gap ((H S hL hS).1 D hD) ψ
  · intro e he ψ
    have h1 : ∀ w, Transfer.Inter S.car (pairAnn (fockCAR S.U) S.T w) (pairAnn S.car S.T w) := fun w =>
      Transfer.Inter.sum _ fun k => Transfer.Inter.sum _ fun l =>
        ((Transfer.Inter.a _).mul (Transfer.Inter.a _)).smul _
    have hI : Transfer.Inter S.car (S.fockH + ∑ i, ContinuousLinearMap.adjoint ((fockCAR S.U).a (e i)) *
        (fockCAR S.U).a (e i)) (S.HOcc e) :=
      (Transfer.Inter.sum _ fun m => (h1 _).adj.mul (h1 _)).add
        (Transfer.Inter.sum _ fun i => (Transfer.Inter.a _).adj.mul (Transfer.Inter.a _))
    exact hI.gap (((H S hL hS).2 p hp).2 e he) ψ

end LaughlinBerry
