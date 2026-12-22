-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import LaughlinDefs

@[expose] public section

/-!
# Jet systems

The proof of the gap uses only a few facts about the surface. They are collected here.

* `CAR U F`: annihilation operators `a u` on a Hilbert space `F`, conjugate linear in `u`, with the
  canonical anticommutation relations.
* `JetSystem`: a finite measure space `X`, two finite-dimensional Hilbert spaces `U` and `V`, vector
  fields `u j : X → U` and `v p : X → V` ("jets"), resolutions of the identity by `u 0` and `v 0`, and
  the pair annihilators `B w` for `w ∈ V`, which are given on jets by the planar formula.
* `JetSystem.h`: the energy `⟨ψ, H ψ⟩ = 2 ∫ ‖B (v 0 x) ψ‖² dμ`, and `JetSystem.H` the operator.
* `AsymptoticallyPlanar`: along a sequence of jet systems the inner products `⟪u 0 y, u j x⟫` and
  `⟪v 0 y, v p x⟫` decay rapidly and converge locally to the planar ones, up to phases.
-/

open scoped ComplexConjugate InnerProductSpace
open MeasureTheory Complex Filter Topology

noncomputable section

namespace LaughlinGap

/-- The coefficient of `u i ∧ u j`, for `i < j` and `i + j = p + 1`, in the pair vector of level `p`. -/
def pairCoeff (p i j : ℕ) : ℝ :=
  ((j : ℝ) - i) * √(p.factorial / (2 ^ p * i.factorial * j.factorial))

/-- One finite system. -/
structure JetSystem where
  X : Type
  [mX : MeasurableSpace X]
  μ : Measure X
  [fin : IsFiniteMeasure μ]
  U : Type
  [nU : NormedAddCommGroup U]
  [iU : InnerProductSpace ℂ U]
  [dU : FiniteDimensional ℂ U]
  V : Type
  [nV : NormedAddCommGroup V]
  [iV : InnerProductSpace ℂ V]
  [dV : FiniteDimensional ℂ V]
  F : Type
  [nF : NormedAddCommGroup F]
  [iF : InnerProductSpace ℂ F]
  [cF : CompleteSpace F]
  car : CAR U F
  u : ℕ → X → U
  v : ℕ → X → V
  u_meas : ∀ j, StronglyMeasurable (u j)
  v_meas : ∀ p, StronglyMeasurable (v p)
  u_bdd : ∀ j, ∃ C, ∀ x, ‖u j x‖ ≤ C
  v_bdd : ∀ p, ∃ C, ∀ x, ‖v p x‖ ≤ C
  resU : ∀ w w', ∫ x, ⟪w, u 0 x⟫_ℂ * ⟪u 0 x, w'⟫_ℂ ∂μ = ⟪w, w'⟫_ℂ
  resV : ∀ w w', 2 * ∫ x, ⟪w, v 0 x⟫_ℂ * ⟪v 0 x, w'⟫_ℂ ∂μ = ⟪w, w'⟫_ℂ
  /-- the pair annihilator of a vector of `V`, conjugate linear -/
  B : V →ₗ⋆[ℂ] (F →L[ℂ] F)
  B_jet : ∀ p x, B (v p x) = ∑ i ∈ Finset.range (p + 2),
    if i < p + 1 - i then ((pairCoeff p i (p + 1 - i) : ℝ) : ℂ) •
      (car.a (u (p + 1 - i) x) * car.a (u i x)) else 0

namespace JetSystem

attribute [instance] mX fin nU iU dU nV iV dV nF iF cF

variable (S : JetSystem)

/-- one-particle annihilator of a jet -/
def c (j : ℕ) (x : S.X) : S.F →L[ℂ] S.F := S.car.a (S.u j x)

/-- pair annihilator of a jet -/
def b (p : ℕ) (x : S.X) : S.F →L[ℂ] S.F := S.B (S.v p x)

/-- The Hamiltonian `H = 2 ∫ b₀(x)* b₀(x) dμ`. -/
def H : S.F →L[ℂ] S.F :=
  (2 : ℂ) • ∫ x, ContinuousLinearMap.adjoint (S.b 0 x) * S.b 0 x ∂S.μ

/-- The energy `⟨ψ, H ψ⟩`. -/
def h (ψ : S.F) : ℝ := 2 * ∫ x, ‖S.b 0 x ψ‖ ^ 2 ∂S.μ

end JetSystem

/-- `⟪u 0 a, u j b⟫` in the plane, in unit frames. -/
def planarU (j : ℕ) (a b : ℂ) : ℂ :=
  exp (a * conj b - (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2) * (a - b) ^ j / √(j.factorial)

/-- `⟪v 0 a, v p b⟫` in the plane, in unit frames. -/
def planarV (p : ℕ) (a b : ℂ) : ℂ :=
  exp (2 * (a * conj b) - (‖a‖ ^ 2 + ‖b‖ ^ 2)) * (√2 * (a - b)) ^ p / √(p.factorial)

/-- Coordinates of radius `R` around the point `o`, with phases, in which the system differs from
the plane by at most `ε` for all jets up to order `N`. -/
structure PlanarChart (S : JetSystem) (d : S.X → S.X → ℝ) (κ : ℝ) (N : ℕ) (R ε : ℝ) (o : S.X) where
  χ : ℂ → S.X
  dens : ℂ → ℝ
  gauge : ℂ → ℂ
  rot : ℂ → ℂ
  center : χ 0 = o
  χ_meas : Measurable χ
  dens_meas : Measurable dens
  gauge_norm : ∀ z, ‖gauge z‖ = 1
  rot_norm : ∀ z, ‖rot z‖ = 1
  dens_near : ∀ z, ‖z‖ < R → |dens z - 1| ≤ ε
  /-- integrals over the image of the disc -/
  integral : ∀ f : S.X → ENNReal, Measurable f →
    ∫⁻ x in χ '' Metric.ball 0 R, f x ∂S.μ =
      ∫⁻ z in Metric.ball (0 : ℂ) R, ENNReal.ofReal (dens z / Real.pi) * f (χ z)
  image_meas : MeasurableSet (χ '' Metric.ball 0 R)
  /-- distances from the centre are comparable with the coordinate -/
  sup : ∀ y, d o y ≤ R / κ → y ∈ χ '' Metric.ball 0 R
  sub : ∀ z, ‖z‖ < R → d o (χ z) ≤ κ * (1 + ‖z‖)
  kerU : ∀ j ≤ N, ∀ z z', ‖z‖ < R → ‖z'‖ < R →
    ‖⟪S.u 0 (χ z), S.u j (χ z')⟫_ℂ -
      conj (gauge z) * gauge z' * rot z' ^ j * planarU j z z'‖ ≤ ε
  kerV : ∀ p ≤ N, ∀ z z', ‖z‖ < R → ‖z'‖ < R →
    ‖⟪S.v 0 (χ z), S.v p (χ z')⟫_ℂ -
      conj (gauge z ^ 2 * rot z) * gauge z' ^ 2 * rot z' ^ (p + 1) * planarV p z z'‖ ≤ ε

/-- A sequence of jet systems that looks like the plane at every fixed scale, uniformly in the
centre, with rapidly decaying inner products. -/
structure AsymptoticallyPlanar (S : ℕ → JetSystem) where
  d : ∀ n, (S n).X → (S n).X → ℝ
  d_meas : ∀ n, Measurable fun p : (S n).X × (S n).X => d n p.1 p.2
  d_self : ∀ n x, d n x x = 0
  d_nonneg : ∀ n x y, 0 ≤ d n x y
  d_comm : ∀ n x y, d n x y = d n y x
  d_tri : ∀ n x y z, d n x z ≤ d n x y + d n y z
  κ : ℝ
  κ_pos : 1 ≤ κ
  growth : ∃ C : ℝ, ∀ n x r, 0 ≤ r → (S n).μ.real {y | d n x y ≤ r} ≤ C * (1 + r) ^ 2
  decayU : ∀ j m : ℕ, ∃ C : ℝ, ∀ n x y, ‖⟪(S n).u 0 x, (S n).u j y⟫_ℂ‖ ≤ C / (1 + d n x y) ^ m
  decayV : ∀ p m : ℕ, ∃ C : ℝ, ∀ n x y, ‖⟪(S n).v 0 x, (S n).v p y⟫_ℂ‖ ≤ C / (1 + d n x y) ^ m
  chart : ∀ (N : ℕ) (R ε : ℝ), 0 < R → 0 < ε → ∀ᶠ n in atTop, ∀ o,
    Nonempty (PlanarChart (S n) (d n) κ N R ε o)

/-- **The abstract gap theorem.** -/
def GapStatement : Prop := ∀ S : ℕ → JetSystem, AsymptoticallyPlanar S →
    ∀ᶠ n in atTop, ∀ ψ : (S n).F, (1 / 25) * (S n).h ψ ≤ ‖(S n).H ψ‖ ^ 2

end LaughlinGap
