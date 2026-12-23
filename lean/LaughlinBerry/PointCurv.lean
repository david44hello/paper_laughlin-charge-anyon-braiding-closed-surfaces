-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.PointFamily

@[expose] public section

/-!
# The line of the functions with a zero at a moving point

The functions with a zero at `x` form a line in the Hilbert space of square-integrable functions. Over the
surface of all `x` it has the degree `-1`. This file has the definitions of the connection form and of
the curvature; the degree is in PointDegree.lean.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

/-- The connection form of the line spanned by `n ζ` in `L²`: `⟪n, ∂n⟫ / ‖n‖²`. -/
def PointFamily.conn {R : RefSurface} {o : R.X} {r : R.X → ℝ} (p : PointFamily R o r) (ζ ξ : ℂ) : ℂ :=
  (∫ y, conj (p.n ζ y) * (fderiv ℝ p.n ζ ξ : Bdd R.X) y ∂R.area) /
    ((∫ y, ‖p.n ζ y‖ ^ 2 ∂R.area : ℝ) : ℂ)

/-- `(i/2π)` times the curvature of this line, on two tangent vectors. -/
def PointFamily.curv {R : RefSurface} {o : R.X} {r : R.X → ℝ} (p : PointFamily R o r) (ζ ξ ξ' : ℂ) : ℂ :=
  I / (2 * Real.pi) * (fderiv ℝ (fun z => p.conn z ξ') ζ ξ - fderiv ℝ (fun z => p.conn z ξ) ζ ξ')

end LaughlinBerry
