-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinGap.Setup

@[expose] public section

/-!
# Jet systems that are planar up to order `q`

A sequence of jet systems, the `q`-th of which is planar up to order `q` with constants that do not
depend on `q`, is asymptotically planar.
-/

open scoped ComplexConjugate InnerProductSpace
open MeasureTheory Complex Filter Topology

noncomputable section

namespace LaughlinGap

/-- The system `S` is planar up to order `q`: all charts of radius at most `q`, for jets up to order
`q` and with errors down to `1 / (q + 1)`, exist around every point. The decay and the growth have the
given constants. -/
structure PlanarUpTo (CU CV : ℕ → ℕ → ℝ) (Cg κ : ℝ) (q : ℕ) (S : JetSystem) where
  d : S.X → S.X → ℝ
  d_meas : Measurable fun p : S.X × S.X => d p.1 p.2
  d_self : ∀ x, d x x = 0
  d_nonneg : ∀ x y, 0 ≤ d x y
  d_comm : ∀ x y, d x y = d y x
  d_tri : ∀ x y z, d x z ≤ d x y + d y z
  growth : ∀ x r, 0 ≤ r → S.μ.real {y | d x y ≤ r} ≤ Cg * (1 + r) ^ 2
  decayU : ∀ j m x y, ‖⟪S.u 0 x, S.u j y⟫_ℂ‖ ≤ CU j m / (1 + d x y) ^ m
  decayV : ∀ p m x y, ‖⟪S.v 0 x, S.v p y⟫_ℂ‖ ≤ CV p m / (1 + d x y) ^ m
  chart : ∀ N ≤ q, ∀ R ε : ℝ, 0 < R → R ≤ q → 1 / ((q : ℝ) + 1) ≤ ε →
    ∀ o, Nonempty (PlanarChart S d κ N R ε o)

/-- Systems that are planar up to growing orders are asymptotically planar. -/
def asymptoticallyPlanar_of_upTo {CU CV : ℕ → ℕ → ℝ} {Cg κ : ℝ} (hκ : 1 ≤ κ) {S : ℕ → JetSystem}
    (P : ∀ q, PlanarUpTo CU CV Cg κ q (S q)) : AsymptoticallyPlanar S where
  d q := (P q).d
  d_meas q := (P q).d_meas
  d_self q := (P q).d_self
  d_nonneg q := (P q).d_nonneg
  d_comm q := (P q).d_comm
  d_tri q := (P q).d_tri
  κ := κ
  κ_pos := hκ
  growth := ⟨Cg, fun q => (P q).growth⟩
  decayU j m := ⟨CU j m, fun q => (P q).decayU j m⟩
  decayV p m := ⟨CV p m, fun q => (P q).decayV p m⟩
  chart N R ε hR hε := by
    filter_upwards [eventually_ge_atTop N,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop R,
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hε] with q h1 h2 h3
    exact (P q).chart N h1 R ε hR h2 h3

end LaughlinGap
