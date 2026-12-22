-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Planarity
public import LaughlinGap.Assembly

@[expose] public section

/-!
# The gap on closed surfaces
-/

open scoped InnerProductSpace

noncomputable section

namespace LaughlinSurface

/-- **The gap on surfaces of bounded geometry.** For every bound `A` there are `L₀` and `δ₀ > 0` such
that `H² ≥ H / 25` for every surface with geometry bounded by `A`, every scale `L ≥ L₀`, and every line
whose curvature is within `δ₀` of the physical area form, relatively. The argument `F2` is the textbook
`L²` estimate for `∂̄` (J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VIII,
Theorem 4.5 with Remarks 4.6 and 4.8), see `DbarL2Estimate`. It is proved in `LaughlinBerry/DbarL2.lean`.
Its curvature condition is proved for large `L` in `twisted_of_curvIn`. -/
theorem surface_gap (F2 : DbarL2Estimate) (A : ℝ) : ∃ L₀ δ₀ : ℝ, 1 ≤ L₀ ∧ 0 < δ₀ ∧
    ∀ S : SurfaceModel A, L₀ ≤ S.L → S.Near δ₀ →
      ∀ ψ : S.F, (1 / 25) * (inner ℂ ψ (S.H ψ)).re ≤ ‖S.H ψ‖ ^ 2 := by
  obtain ⟨κ, Cg, CU, CV, hκ, H⟩ := system_planar F2 A
  choose R δ L₀ δ₀ hR hδ _ hL₀ hδ₀ H using H
  by_contra hcon
  push Not at hcon
  choose S hSL hS ψ hψ using fun q : ℕ => hcon (L₀ q) (δ₀ q) (hL₀ q) (hδ₀ q)
  have hD : ∀ q, Nonempty (JetData (S q) (R q) (δ q)) := fun q =>
    exists_jetData (S q) (hR q).le (H q (S q) (hSL q) (hS q)).1
  let D := fun q => (hD q).some
  have hP : ∀ q, Nonempty (LaughlinGap.PlanarUpTo CU CV Cg κ q ((D q).system (hR q) (hδ q))) :=
    fun q => (H q (S q) (hSL q) (hS q)).2 (D q)
  have hG := LaughlinGap.gap (fun q => (D q).system (hR q) (hδ q))
    (LaughlinGap.asymptoticallyPlanar_of_upTo hκ fun q => (hP q).some)
  obtain ⟨q, hq⟩ := hG.exists
  have h1 := hq (ψ q)
  rw [(D q).system_h (hR q) (hδ q) (ψ q), (D q).system_H (hR q) (hδ q)] at h1
  exact absurd h1 (not_le.2 (hψ q))

end LaughlinSurface
