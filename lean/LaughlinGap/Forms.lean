-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinGap.Coeff

@[expose] public section

/-!
# The two-, three- and four-body forms
-/

open scoped ComplexConjugate InnerProductSpace
open MeasureTheory Complex Finset Filter Topology

noncomputable section

namespace LaughlinGap

namespace JetSystem

variable (S : JetSystem)

/-- `⟪u i x, u j y⟫` -/
def KU (i j : ℕ) (x y : S.X) : ℂ := ⟪S.u i x, S.u j y⟫_ℂ

/-- Two-body part of `‖H ψ‖²`. -/
def T2 (ψ : S.F) : ℝ := 4 * ∫ x, ∫ y,
  ((S.KU 0 0 x y * S.KU 1 1 x y - S.KU 0 1 x y * S.KU 1 0 x y) *
    ⟪S.b 0 x ψ, S.b 0 y ψ⟫_ℂ).re ∂S.μ ∂S.μ

/-- Three-body part of `‖H ψ‖²`. -/
def T3 (ψ : S.F) : ℝ := -4 * ∫ x, ∫ y,
  (S.KU 0 0 x y * ⟪S.c 1 y (S.b 0 x ψ), S.c 1 x (S.b 0 y ψ)⟫_ℂ
    + S.KU 1 1 x y * ⟪S.c 0 y (S.b 0 x ψ), S.c 0 x (S.b 0 y ψ)⟫_ℂ
    - S.KU 0 1 x y * ⟪S.c 0 y (S.b 0 x ψ), S.c 1 x (S.b 0 y ψ)⟫_ℂ
    - S.KU 1 0 x y * ⟪S.c 1 y (S.b 0 x ψ), S.c 0 x (S.b 0 y ψ)⟫_ℂ).re ∂S.μ ∂S.μ

/-- Four-body part of `‖H ψ‖²`. -/
def T4 (ψ : S.F) : ℝ := 4 * ∫ x, ∫ y, ‖S.b 0 y (S.b 0 x ψ)‖ ^ 2 ∂S.μ ∂S.μ

/-- The operator of one row at a point. -/
def Frow (R : Row) (x : S.X) : S.F →L[ℂ] S.F :=
  (R.lam : ℂ) • S.b R.t x + ∑ p ∈ range 8, ∑ j ∈ range 9,
    (R.al p j : ℂ) • (ContinuousLinearMap.adjoint (S.c (p + j - R.t) x) * S.c j x * S.b p x)

/-- The comparison form, a sum of squares. -/
def Kform (ψ : S.F) : ℝ := (rows.map fun R => 2 * ∫ x, ‖S.Frow R x ψ‖ ^ 2 ∂S.μ).sum

/-- Its two-body part. -/
def K2 (ψ : S.F) : ℝ := (rows.map fun R => R.lam ^ 2 * (2 * ∫ x, ‖S.b R.t x ψ‖ ^ 2 ∂S.μ)).sum

/-- Its three-body part. -/
def K3 (ψ : S.F) : ℝ := (rows.map fun R => 2 * ∫ x,
  (∑ p ∈ range 8, ∑ j ∈ range 9, 2 * R.lam * R.al p j *
      (⟪S.c (p + j - R.t) x (S.b R.t x ψ), S.c j x (S.b p x ψ)⟫_ℂ).re
    + ∑ p ∈ range 8, ∑ j ∈ range 9, ∑ q ∈ range 8, ∑ h ∈ range 9, R.al p j * R.al q h *
      (S.KU (p + j - R.t) (q + h - R.t) x x *
        ⟪S.c j x (S.b p x ψ), S.c h x (S.b q x ψ)⟫_ℂ).re) ∂S.μ).sum

/-- Its four-body part. -/
def K4 (ψ : S.F) : ℝ := (rows.map fun R => -2 * ∫ x,
  ∑ p ∈ range 8, ∑ j ∈ range 9, ∑ q ∈ range 8, ∑ h ∈ range 9, R.al p j * R.al q h *
    (⟪S.c (q + h - R.t) x (S.c j x (S.b p x ψ)),
      S.c (p + j - R.t) x (S.c h x (S.b q x ψ))⟫_ℂ).re ∂S.μ).sum

/-- The annihilator of the three-body vector with total level `T` and relative level `z`. -/
def Xi (T z : ℕ) (x : S.X) : S.F →L[ℂ] S.F :=
  ∑ p ∈ range (T + 1), (s3 z T p : ℂ) • (S.c (T - p) x * S.b p x)

/-- The triples `(p, j, k)` with `p + j + k = T` and `j < k`. -/
def triples (T : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (T + 1) ×ˢ range (T + 1) ×ˢ range (T + 1)).filter fun a =>
    a.1 + a.2.1 + a.2.2 = T ∧ a.2.1 < a.2.2

/-- The annihilator of the four-body vector with total level `T`, relative level `D` and electron
pair level `r`. -/
def Om (T D r : ℕ) (x : S.X) : S.F →L[ℂ] S.F :=
  ∑ a ∈ triples T, (s4 D r a.1 a.2.1 a.2.2 : ℂ) • (S.c a.2.2 x * S.c a.2.1 x * S.b a.1 x)

/-- The three-body form of relative level `z`. -/
def r3 (z : ℕ) (ψ : S.F) : ℝ := 3 * ∫ x, ‖S.Xi z z x ψ‖ ^ 2 ∂S.μ

end JetSystem

/-- A family of forms that is small relative to the energy along the sequence. -/
def SmallForm (S : ℕ → JetSystem) (Q : ∀ n, (S n).F → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ψ, |Q n ψ| ≤ ε * (S n).h ψ

end LaughlinGap
