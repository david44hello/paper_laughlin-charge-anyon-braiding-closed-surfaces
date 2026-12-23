-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Decay

@[expose] public section

/-!
# The vectors that represent evaluations exist
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

namespace HolLine

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}
  [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Every evaluation of holomorphic sections is represented by a holomorphic section, given the
pointwise bound. -/
theorem exists_bergmanVector (w : E.HermWeight) (μ : Measure X) [IsFiniteMeasure μ] {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ s : HolSpace E, ∀ x, w.nsq s.val x ≤ C * ∫ y, w.nsq s.val y ∂μ)
    {i : E.ι} {y : X} (hy : y ∈ (E.chart i).source) : ∃ k, IsBergmanVector w μ i y k := by
  have hfin := finiteDimensional_holSpace w μ hC0 hC
  letI core := holCore w μ C hC
  letI : NormedAddCommGroup (HolSpace E) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ (HolSpace E) := InnerProductSpace.ofCore core.toCore
  haveI : FiniteDimensional ℂ (HolSpace E) := hfin
  haveI : CompleteSpace (HolSpace E) := FiniteDimensional.complete ℂ _
  let ℓ : HolSpace E →ₗ[ℂ] ℂ :=
    { toFun := fun t => ((2 * Real.pi : ℝ) : ℂ) * ((√(w.w i y) : ℂ) * t.val i y)
      map_add' := fun s t => by simp only [HolSpace.val_add, Pi.add_apply]; ring
      map_smul' := fun a s => by
        simp only [HolSpace.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let b : HolSpace E :=
    (InnerProductSpace.toDual ℂ (HolSpace E)).symm (LinearMap.toContinuousLinearMap ℓ)
  have hb (t : HolSpace E) : ∫ x, w.ip b.val t.val x ∂μ =
      ((2 * Real.pi : ℝ) : ℂ) * ((√(w.w i y) : ℂ) * t.val i y) :=
    InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := t) (y := LinearMap.toContinuousLinearMap ℓ)
  refine ⟨b.val, hy, b.hol, fun t ht => ?_⟩
  have h1 : ∫ x, w.ip b.val t x ∂μ = _ := hb ⟨t, ht⟩
  have h2 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  rw [h1, inv_mul_cancel_left₀ h2]
  rfl

/-- On a compact surface the vectors exist at every scale `L ≥ 1`, for every line whose curvature is
at most `Λ` times the area form of `L² h`. -/
theorem exists_bergmanVector_of_curvIn [T2Space X] [Nonempty X] [IsManifold 𝓘(ℂ) ω X]
    (h : SurfMetric X) {μ : Measure X} (hμ : h.IsArea μ) {L : ℝ} (hL : 0 < L ^ 2) (hL1 : 1 ≤ L)
    (w : E.HermWeight) {a Λ : ℝ} (hΛ : 0 < Λ) (hw : w.CurvIn (h.scale (L ^ 2) hL) a Λ) {i : E.ι} {y : X}
    (hy : y ∈ (E.chart i).source) :
    ∃ k, IsBergmanVector w (ENNReal.ofReal (L ^ 2) • μ) i y k := by
  obtain ⟨e⟩ := exists_embedding (X := X)
  obtain ⟨Cb, hCb0, hCb⟩ := local_bound h hμ e (Λ := Λ) hΛ
  have : IsFiniteMeasure (ENNReal.ofReal (L ^ 2) • μ) := (h.scale (L ^ 2) hL).finite_area (hμ.scale hL)
  refine exists_bergmanVector w _ hCb0.le (fun s p => ?_) hy
  have h1 := hCb L hL1 E w (fun i z hz => by
    have := (hw i z hz).2; simp only [SurfMetric.scale] at this; linarith) s.val s.hol.1 p
    fun q _ i => by rw [s.hol.2]; rfl
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hCb0.le)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hL.le, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ hL.le
  have : IsFiniteMeasure μ := h.finite_area hμ
  exact setIntegral_le_integral (integrable_nsq w μ s.hol.1)
    (Filter.Eventually.of_forall fun q => w.nsq_nonneg s.val q)

end HolLine

end LaughlinSurface
