-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.RiemDist

@[expose] public section

/-!
# The gap with pins for magnetic lines

For large `L` there is a normalized evaluation at every point, and it is unique up to a phase. With this
the gap with pins is stated for lines whose curvature is exactly the physical area form.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinGap

noncomputable section

namespace LaughlinSurface

variable {A : ℝ}

/-- A section vanishes on the divisor `D` exactly if at every point `p` its derivatives of order
`0, ..., D p - 1` vanish. -/
theorem SurfaceModel.mem_vanish_iff_taylor (S : SurfaceModel A) (D : S.X →₀ ℕ) (s : S.U) :
    s ∈ S.vanish D ↔ ∀ p n, n < D p → PinnedModel.taylor S.E p n (S.toU s) = 0 :=
  forall_congr' fun p =>
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (PinnedModel.analyticAt_component (S.toU s) p)

/-- If some section does not vanish at `p`, there is a normalized evaluation at `p`. -/
theorem SurfaceModel.exists_isEval_of_ne {S : SurfaceModel A} {p : S.X} {s : S.U}
    (hs : SeparatedPins.val S p s ≠ 0) : ∃ e : S.U, S.IsEval p e := by
  have h1 : (S.vanish (Finsupp.single p 1))ᗮ ≠ ⊥ := by
    intro h
    rw [Submodule.orthogonal_eq_bot_iff] at h
    exact hs ((SeparatedPins.mem_vanish_single_iff S p s).1 (h ▸ Submodule.mem_top))
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  refine ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, ?_, fun t ht => ?_⟩
  · rw [norm_smul, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
  · rw [inner_smul_left, Submodule.inner_left_of_mem_orthogonal ht hu, mul_zero]

/-- **Normalized evaluations exist** at every point, for all large `L`. -/
theorem exists_isEval (F2 : DbarL2Estimate) (A : ℝ) : ∃ L₀ δ₀ : ℝ, 1 ≤ L₀ ∧ 0 < δ₀ ∧
    ∀ S : SurfaceModel A, L₀ ≤ S.L → S.Near δ₀ → ∀ p : S.X, ∃ e : S.U, S.IsEval p e := by
  obtain ⟨L₀, δ₀, hL₀, hδ₀, H⟩ := SeparatedPins.exists_peak_model F2 A
  refine ⟨L₀, δ₀, hL₀, hδ₀, fun S hL hS p => ?_⟩
  obtain ⟨s, hs, -⟩ := H S hL hS p
  refine SurfaceModel.exists_isEval_of_ne (s := s) fun h => ?_
  rw [SeparatedPins.nsq_eq_val, h] at hs
  simp at hs

/-- Two normalized evaluations at the same point differ by a phase. -/
theorem SurfaceModel.IsEval.eq_phase {S : SurfaceModel A} {p : S.X} {e e' : S.U}
    (he : S.IsEval p e) (he' : S.IsEval p e') : ∃ c : ℂ, ‖c‖ = 1 ∧ e' = c • e := by
  have h1 : e' - ⟪e, e'⟫_ℂ • e ∈ S.vanish (Finsupp.single p 1) := by
    rw [SeparatedPins.mem_vanish_single_iff, map_sub, map_smul, smul_eq_mul,
      ← SeparatedPins.val_eq_inner_mul he, sub_self]
  have h2 : e' - ⟪e, e'⟫_ℂ • e = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_smul_left, he'.2 _ h1, he.2 _ h1,
      mul_zero, sub_zero]
  have h3 : e' = ⟪e, e'⟫_ℂ • e := sub_eq_zero.1 h2
  refine ⟨⟪e, e'⟫_ℂ, ?_, h3⟩
  have h4 := congrArg norm h3
  rw [norm_smul, he.1, he'.1, mul_one] at h4
  exact h4.symm

/-- **The gap with pins for magnetic lines.** For every degree `k` and every separation `s > 0` there are
`γ > 0` and `L₀` such that for all surfaces of geometry bounded by `A`, all `L ≥ L₀` and all lines of
curvature equal to the physical area form:

* `H_D² ≥ γ H_D` on the whole Fock space, for every effective divisor `D` of degree `k`, also with
  multiplicities;
* for `k` points at pairwise Riemannian distance at least `s`, measured in the physical metric, there are
  normalized evaluations `e i`, and `H + ∑ i, a(e i)* a(e i)` has the same gap for every choice of them. -/
theorem magnetic_pins_gap (F2 : DbarL2Estimate) (A : ℝ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ γ L₀ : ℝ, 0 < γ ∧ 1 ≤ L₀ ∧ ∀ S : SurfaceModel A, L₀ ≤ S.L → S.Near 0 →
      (∀ D : S.X →₀ ℕ, D.degree = k → ∀ ψ : FockSpace S.U,
        γ * (⟪ψ, S.pinned D ψ⟫_ℂ).re ≤ ‖S.pinned D ψ‖ ^ 2) ∧
      ∀ p : Fin k → S.X,
        (∀ i j, i ≠ j → ENNReal.ofReal s ≤ (S.h.scale (S.L ^ 2) S.L_pos).riemDist (p i) (p j)) →
        (∃ e : Fin k → S.U, ∀ i, S.IsEval (p i) (e i)) ∧
        ∀ e : Fin k → S.U, (∀ i, S.IsEval (p i) (e i)) → ∀ ψ : FockSpace S.U,
          γ * (⟪ψ, (S.fockH + ∑ i, ContinuousLinearMap.adjoint ((fockCAR S.U).a (e i)) *
              (fockCAR S.U).a (e i)) ψ⟫_ℂ).re ≤
            ‖(S.fockH + ∑ i, ContinuousLinearMap.adjoint ((fockCAR S.U).a (e i)) *
              (fockCAR S.U).a (e i)) ψ‖ ^ 2 := by
  obtain ⟨γ₁, L₁, δ₁, hγ₁, hL₁, hδ₁, H₁⟩ := pins_gap F2 A k
  obtain ⟨γ₂, L₂, δ₂, hγ₂, hL₂, hδ₂, H₂⟩ := separated_pins_gap_riem F2 A k hs
  obtain ⟨L₃, δ₃, hL₃, hδ₃, H₃⟩ := exists_isEval F2 A
  -- a smaller positive constant keeps the inequality, because the right side is nonnegative
  have key : ∀ {γ g x y : ℝ}, 0 < g → γ ≤ g → 0 ≤ y → g * x ≤ y → γ * x ≤ y ∨ γ ≤ 0 := by
    intro γ g x y hg h hy hxy
    by_cases hγ : γ ≤ 0
    · exact Or.inr hγ
    · refine Or.inl ?_
      rcases le_total 0 x with hx | hx
      · exact (mul_le_mul_of_nonneg_right h hx).trans hxy
      · exact (mul_nonpos_of_nonneg_of_nonpos (not_le.1 hγ).le hx).trans hy
  have hγ : 0 < min γ₁ γ₂ := lt_min hγ₁ hγ₂
  refine ⟨min γ₁ γ₂, max L₁ (max L₂ L₃), hγ, hL₁.trans (le_max_left _ _), fun S hL hS => ?_⟩
  simp only [max_le_iff] at hL
  refine ⟨fun D hD ψ => ?_, fun p hp => ⟨?_, fun e he ψ => ?_⟩⟩
  · exact (key hγ₁ (min_le_left _ _) (sq_nonneg _)
      (H₁ S hL.1 (S.near_mono hδ₁.le hS) D hD ψ)).resolve_right (not_le.2 hγ)
  · choose e he using fun i => H₃ S hL.2.2 (S.near_mono hδ₃.le hS) (p i)
    exact ⟨e, he⟩
  · exact (key hγ₂ (min_le_right _ _) (sq_nonneg _)
      (H₂ S hL.2.1 (S.near_mono hδ₂.le hS) p e hp he ψ)).resolve_right (not_le.2 hγ)

end LaughlinSurface
