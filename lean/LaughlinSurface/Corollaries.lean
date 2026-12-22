-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Gap
public import LaughlinSurface.PinnedModel
public import LaughlinBerry.DbarL2

@[expose] public section

/-!
# The gap for magnetic lines, and along sequences of auxiliary metrics

The two forms in which the gap is used. For a magnetic line the curvature is exactly the physical area
form, and the threshold for `L` depends only on the bound of the geometry, not on the line, so it is
uniform over all flat twists. For auxiliary metrics whose curvature is `b_L` times the area form, with
`b_L → 1`, the bound holds eventually.

Both use the textbook `L²` estimate for `∂̄` (`DbarL2Estimate`), which is proved in `LaughlinBerry/DbarL2.lean`.
-/

open scoped InnerProductSpace
open Filter Topology

noncomputable section

namespace LaughlinSurface

/-- **The gap for magnetic lines** (Theorem 3.1): `H² ≥ H / 25` on the whole Fock space, for all `L ≥ L₀`, with one
threshold for all surfaces of geometry bounded by `A` and all lines of curvature equal to the physical
area form. -/
theorem magnetic_gap (A : ℝ) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧
    ∀ S : SurfaceModel A, L₀ ≤ S.L → S.Near 0 →
      ∀ ψ : S.F, (1 / 25) * (⟪ψ, S.H ψ⟫_ℂ).re ≤ ‖S.H ψ‖ ^ 2 := by
  obtain ⟨L₀, δ₀, hL₀, hδ₀, H⟩ := surface_gap LaughlinBerry.DbarL2.dbarL2Estimate_holds A
  exact ⟨L₀, hL₀, fun S hL hS => H S hL (S.near_mono hδ₀.le hS)⟩

/-- **The gap along sequences of auxiliary metrics** (Theorem 3.1): if the geometry of the
surfaces is bounded by one `A`, `L → ∞`, and the curvature divided by the physical area form tends to one
uniformly, then `H² ≥ H / 25` holds eventually. -/
theorem eventual_gap {A : ℝ} (S : ℕ → SurfaceModel A) (δ : ℕ → ℝ)
    (hL : Tendsto (fun n => (S n).L) atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (hS : ∀ n, (S n).Near (δ n)) :
    ∀ᶠ n in atTop, ∀ ψ : (S n).F,
      (1 / 25) * (⟪ψ, (S n).H ψ⟫_ℂ).re ≤ ‖(S n).H ψ‖ ^ 2 := by
  obtain ⟨L₀, δ₀, hL₀, hδ₀, H⟩ := surface_gap LaughlinBerry.DbarL2.dbarL2Estimate_holds A
  filter_upwards [hL.eventually_ge_atTop L₀, hδ.eventually_le_const hδ₀] with n h1 h2
  exact H (S n) h1 ((S n).near_mono h2 (hS n))

end LaughlinSurface
