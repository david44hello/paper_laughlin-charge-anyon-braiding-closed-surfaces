-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.PairJets
public import LaughlinSurface.Constrained

@[expose] public section

/-!
# The gap with pins

The pinned Hamiltonian `H_D = H + dΓ(Π_D)` has a gap that depends only on the degree `k` of `D` and on
the bound `A` of the geometry.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinGap

noncomputable section

namespace LaughlinSurface

variable {A : ℝ}

/-- **The gap with pins**, for all divisors of degree `k`. -/
theorem pins_gap (F2 : DbarL2Estimate) (A : ℝ) (k : ℕ) : ∃ γ L₀ δ₀ : ℝ, 0 < γ ∧ 1 ≤ L₀ ∧ 0 < δ₀ ∧
    ∀ S : SurfaceModel A, L₀ ≤ S.L → S.Near δ₀ → ∀ D : S.X →₀ ℕ, D.degree = k →
      ∀ ψ : FockSpace S.U, γ * (⟪ψ, S.pinned D ψ⟫_ℂ).re ≤ ‖S.pinned D ψ‖ ^ 2 := by
  obtain ⟨K, B, L₁, δ₁, hK, hB, hL₁, hδ₁, H1⟩ := exists_pair_jets F2 A
  obtain ⟨c₁, c₂, L₂, δ₂, hc₁, hc₂, hL₂, hδ₂, H2⟩ := exists_constrained F2 A k
  obtain ⟨γ, hγ, H⟩ := pinned_gap (γ := 1 / 25) (by norm_num) hc₁ hc₂ hK hB k
  refine ⟨γ, max L₁ L₂, min δ₁ δ₂, hγ, hL₁.trans (le_max_left _ _), lt_min hδ₁ hδ₂, ?_⟩
  intro S hL hS D hD ψ
  obtain ⟨u₀, u₁, m0, m1, b0, b1, s0, s1, hH⟩ :=
    H1 S ((le_max_left _ _).trans hL) (S.near_mono (min_le_left _ _) hS)
  obtain ⟨S₀, j, J, hr, hT, hj, hc1, hc2, hg⟩ :=
    H2 S ((le_max_right _ _).trans hL) (S.near_mono (min_le_right _ _) hS) D hD
  haveI : IsFiniteMeasure S.area := S.h.finite_area S.isArea
  haveI : IsFiniteMeasure (ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area) :=
    S.area.smul_finite ENNReal.ofReal_ne_top
  have hf : Module.finrank ℂ (LinearMap.range j)ᗮ ≤ k := by
    rw [hr, ← hD]
    exact S.finrank_vanish_le D
  have h1 := H S.U S.V S₀.U S₀.V S.T S₀.T j J hT hj hc1 hc2 hg hf S.X
    (ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area) u₀ u₁ m0 m1 b0 b1 s0 s1 hH ψ
  rw [hr] at h1
  exact h1

end LaughlinSurface
