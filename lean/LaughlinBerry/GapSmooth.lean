-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Spectral
public import LaughlinBerry.Calculus

@[expose] public section

/-!
# Ground projections of a smooth family with a gap

If the Hamiltonians `H v` depend smoothly on a parameter and have the same ground energy and a common gap in
the subspace `S`, the ground projections are smooth.

Let `E` be the projection to `S` and `G v = (H v - e) E + δ (1 - E)`. Then `G v` vanishes on the range of
`P v` and is bounded below by `δ` on its complement. Fix `v₀`, let `P₀ = P v₀`, and for `v` near `v₀` let
`Y v = δ (G v + δ P₀)⁻¹ P₀`. This is an idempotent with the same range as `P v`, so
`P v = Y v (Y v + (Y v)* - 1)⁻¹`, and the right side is a smooth function of `v`.
-/

open scoped InnerProductSpace ContDiff
open Set

noncomputable section

namespace LaughlinBerry

variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F]

namespace GapSmooth

/-- The operator `H - e` on the range of `E`, and `δ` on the complement. -/
def shifted (E : F →L[ℂ] F) (e δ : ℝ) (H : F →L[ℂ] F) : F →L[ℂ] F :=
  (H - (e : ℂ) • 1) * E + (δ : ℂ) • (1 - E)

section Bounds

variable {S : Submodule ℂ F} {E H P : F →L[ℂ] F} {e δ : ℝ}

omit [CompleteSpace F] in
theorem shifted_apply (ψ : F) :
    shifted E e δ H ψ = H (E ψ) - (e : ℂ) • E ψ + (δ : ℂ) • (ψ - E ψ) := by
  simp [shifted]

/-- The shifted operator vanishes on the ground vectors. -/
theorem shifted_mul (hE : ∀ ψ ∈ S, E ψ = ψ) (h : Gapped S H P e δ) : shifted E e δ H * P = 0 := by
  ext ψ
  have h1 : H (P ψ) = (e : ℂ) • P ψ := congrArg (fun B : F →L[ℂ] F => B ψ) h.eig
  change shifted E e δ H (P ψ) = 0
  rw [shifted_apply, hE _ (h.sub ψ), h1, sub_self, sub_self, smul_zero, add_zero]

/-- The projection vanishes on the range of the shifted operator. -/
theorem mul_shifted (hE0 : IsStarProjection E) (hE : ∀ ψ ∈ S, E ψ = ψ) (h : Gapped S H P e δ) :
    P * shifted E e δ H = 0 := by
  have hEP : E * P = P := by
    ext ψ
    exact hE _ (h.sub ψ)
  have hPE : P * E = P := by
    have := congrArg star hEP
    rwa [star_mul, hE0.isSelfAdjoint.star_eq, h.proj.isSelfAdjoint.star_eq] at this
  have hPH : P * H = (e : ℂ) • P := by
    have := congrArg star h.eig
    rw [star_mul, star_smul, h.proj.isSelfAdjoint.star_eq, h.sa.star_eq] at this
    simpa using this
  have hK : P * (H - (e : ℂ) • 1) = 0 := by
    rw [mul_sub, hPH, mul_smul_comm, mul_one, sub_self]
  rw [shifted, mul_add, ← mul_assoc, hK, zero_mul, zero_add, mul_smul_comm, mul_sub, mul_one, hPE,
    sub_self, smul_zero]

/-- A projection moves to the other side of the inner product. -/
theorem inner_proj (hP : IsStarProjection P) (φ ψ : F) : ⟪φ, P ψ⟫_ℂ = ⟪P φ, ψ⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    hP.isSelfAdjoint.star_eq]

/-- The shifted operator with `δ` on the ground vectors is bounded below by `δ` as a form. -/
theorem coercive (hE0 : IsStarProjection E) (hE1 : ∀ ψ, E ψ ∈ S) (hE : ∀ ψ ∈ S, E ψ = ψ)
    (h : Gapped S H P e δ) (ψ : F) :
    δ * ‖ψ‖ ^ 2 ≤ (⟪ψ, (shifted E e δ H + (δ : ℂ) • P) ψ⟫_ℂ).re := by
  have hPP : ∀ φ, P (P φ) = P φ := fun φ =>
    congrArg (fun B : F →L[ℂ] F => B φ) h.proj.isIdempotentElem.eq
  have hPH : ∀ φ, P (H φ) = (e : ℂ) • P φ := by
    have h1 := congrArg star h.eig
    rw [star_mul, star_smul, h.proj.isSelfAdjoint.star_eq, h.sa.star_eq] at h1
    intro φ
    have h2 := congrArg (fun B : F →L[ℂ] F => B φ) h1
    simpa using h2
  have hPE : ∀ φ, P (E φ) = P φ := by
    have hEP : E * P = P := by
      ext φ
      exact hE _ (h.sub φ)
    have h1 := congrArg star hEP
    rw [star_mul, hE0.isSelfAdjoint.star_eq, h.proj.isSelfAdjoint.star_eq] at h1
    exact fun φ => congrArg (fun B : F →L[ℂ] F => B φ) h1
  obtain ⟨aa, haa⟩ : ∃ aa, aa = P ψ := ⟨_, rfl⟩
  obtain ⟨bb, hbb⟩ : ∃ bb, bb = E ψ - P ψ := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc, cc = ψ - E ψ := ⟨_, rfl⟩
  have hsum : ψ = aa + bb + cc := by rw [haa, hbb, hcc]; abel
  have haS : aa ∈ S := haa ▸ h.sub ψ
  have hbS : bb ∈ S := hbb ▸ S.sub_mem (hE1 ψ) (h.sub ψ)
  have hPa : P aa = aa := by rw [haa, hPP]
  have hPb : P bb = 0 := by rw [hbb, map_sub, hPE, hPP, sub_self]
  have hEc : E cc = 0 := by rw [hcc, map_sub, hE _ (hE1 ψ), sub_self]
  have hHa : H aa = (e : ℂ) • aa := by
    rw [haa]
    exact congrArg (fun B : F →L[ℂ] F => B ψ) h.eig
  obtain ⟨kk, hkk⟩ : ∃ kk, kk = H bb - (e : ℂ) • bb := ⟨_, rfl⟩
  have hkS : kk ∈ S := hkk ▸ S.sub_mem (h.keeps _ hbS).1 (S.smul_mem _ hbS)
  have hPk : P kk = 0 := by rw [hkk, map_sub, hPH, map_smul, sub_self]
  have hval : (shifted E e δ H + (δ : ℂ) • P) ψ = kk + (δ : ℂ) • cc + (δ : ℂ) • aa := by
    have h1 : E ψ = aa + bb := by rw [haa, hbb]; abel
    rw [add_apply, shifted_apply, smul_apply, ← haa, ← hcc,
      h1, map_add, hHa, hkk, smul_add]
    abel
  -- the parts are orthogonal
  have orthS : ∀ s ∈ S, ⟪s, cc⟫_ℂ = 0 := fun s hs => by
    rw [← hE s hs, ← inner_proj hE0, hEc, inner_zero_right]
  have orthS' : ∀ s ∈ S, ⟪cc, s⟫_ℂ = 0 := fun s hs => by
    rw [← inner_conj_symm, orthS s hs, map_zero]
  have hab : ⟪aa, bb⟫_ℂ = 0 := by rw [← hPa, ← inner_proj h.proj, hPb, inner_zero_right]
  have hba : ⟪bb, aa⟫_ℂ = 0 := by rw [← inner_conj_symm, hab, map_zero]
  have hak : ⟪aa, kk⟫_ℂ = 0 := by rw [← hPa, ← inner_proj h.proj, hPk, inner_zero_right]
  have hsq : ∀ φ : F, ⟪φ, φ⟫_ℂ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := fun φ => by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hnorm : ‖ψ‖ ^ 2 = ‖aa‖ ^ 2 + ‖bb‖ ^ 2 + ‖cc‖ ^ 2 := by
    have h1 : ⟪ψ, ψ⟫_ℂ = ⟪aa, aa⟫_ℂ + ⟪bb, bb⟫_ℂ + ⟪cc, cc⟫_ℂ := by
      nth_rw 1 [hsum]
      nth_rw 1 [hsum]
      simp only [inner_add_left, inner_add_right, hab, hba, orthS _ haS, orthS _ hbS,
        orthS' _ haS, orthS' _ hbS]
      ring
    rw [hsq, hsq, hsq, hsq] at h1
    exact_mod_cast h1
  have hform : ⟪ψ, (shifted E e δ H + (δ : ℂ) • P) ψ⟫_ℂ =
      ⟪bb, kk⟫_ℂ + ((δ * ‖cc‖ ^ 2 + δ * ‖aa‖ ^ 2 : ℝ) : ℂ) := by
    rw [hval]
    nth_rw 1 [hsum]
    simp only [inner_add_left, inner_add_right, inner_smul_right, hba, hak, orthS _ haS,
      orthS _ hbS, orthS' _ haS, orthS' _ hkS]
    rw [hsq, hsq]
    push_cast
    ring
  have hgap := h.gap bb hbS hPb
  have hbk : (⟪bb, kk⟫_ℂ).re = (⟪bb, H bb⟫_ℂ).re - e * ‖bb‖ ^ 2 := by
    rw [hkk, inner_sub_right, inner_smul_right, hsq, Complex.sub_re, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [hform, Complex.add_re, Complex.ofReal_re, hbk, hnorm]
  linarith

/-- The shifted operator is bounded below on the complement of the ground vectors. -/
theorem lower (hE0 : IsStarProjection E) (hE1 : ∀ ψ, E ψ ∈ S) (hE : ∀ ψ ∈ S, E ψ = ψ)
    (h : Gapped S H P e δ) {ψ : F} (hψ : P ψ = 0) : δ * ‖ψ‖ ≤ ‖shifted E e δ H ψ‖ := by
  have h1 := coercive hE0 hE1 hE h ψ
  rw [add_apply, smul_apply, hψ, smul_zero, add_zero] at h1
  have h2 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) ψ (shifted E e δ H ψ))
  rcases eq_or_ne ψ 0 with rfl | h0
  · simp
  · have h3 : 0 < ‖ψ‖ := norm_pos_iff.2 h0
    refine le_of_mul_le_mul_left ?_ h3
    calc ‖ψ‖ * (δ * ‖ψ‖) = δ * ‖ψ‖ ^ 2 := by ring
      _ ≤ _ := h1.trans h2

/-- The shifted operator with `δ` on the ground vectors is invertible. -/
theorem isUnit_shifted (hδ : 0 < δ) (hE0 : IsStarProjection E) (hE1 : ∀ ψ, E ψ ∈ S)
    (hE : ∀ ψ ∈ S, E ψ = ψ) (h : Gapped S H P e δ) : IsUnit (shifted E e δ H + (δ : ℂ) • P) := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := ⟨δ, hδ.le⟩) hδ fun ψ => ?_
  rw [norm_inner_symm]
  calc ‖ψ‖ ^ 2 * δ = δ * ‖ψ‖ ^ 2 := by ring
    _ ≤ _ := (coercive hE0 hE1 hE h ψ).trans (Complex.re_le_norm _)

end Bounds

/-- The idempotent with the range of the ground vectors of `G`, when `G` is near an operator with ground
projection `P₀`. -/
def idem (δ : ℝ) (P₀ G : F →L[ℂ] F) : F →L[ℂ] F :=
  (δ : ℂ) • (Ring.inverse (G + (δ : ℂ) • P₀) * P₀)

/-- **The projection as a function of the operator.** -/
theorem formula {G G₀ P P₀ : F →L[ℂ] F} {δ : ℝ} (hδ : 0 < δ) (hP : IsStarProjection P)
    (hP₀ : IsStarProjection P₀) (hGP : G * P = 0) (hPG : P * G = 0) (hGP₀ : G₀ * P₀ = 0)
    (low : ∀ ψ, P ψ = 0 → δ * ‖ψ‖ ≤ ‖G ψ‖) (hu : IsUnit (G + (δ : ℂ) • P₀)) (hn : ‖G - G₀‖ < δ)
    (hz : IsUnit (idem δ P₀ G + star (idem δ P₀ G) - 1)) :
    P = idem δ P₀ G * Ring.inverse (idem δ P₀ G + star (idem δ P₀ G) - 1) := by
  have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hPP : P * P = P := hP.isIdempotentElem
  have hPP₀ : P₀ * P₀ = P₀ := hP₀.isIdempotentElem
  have hMX := Ring.mul_inverse_cancel _ hu
  have hXM := Ring.inverse_mul_cancel _ hu
  obtain ⟨Y, hY⟩ : ∃ Y, Y = idem δ P₀ G := ⟨_, rfl⟩
  rw [← hY] at hz ⊢
  -- `Y` is the identity on the range of `P`
  have hYP : Y * P = P := by
    have h1 : (G + (δ : ℂ) • P₀) * P = (δ : ℂ) • (P₀ * P) := by
      rw [add_mul, hGP, zero_add, smul_mul_assoc]
    rw [hY, idem, smul_mul_assoc, mul_assoc, ← mul_smul_comm, ← h1, ← mul_assoc, hXM, one_mul]
  have hGY : G * Y = (δ : ℂ) • (P₀ - P₀ * Y) := by
    have h1 : (G + (δ : ℂ) • P₀) * Y = (δ : ℂ) • P₀ := by
      rw [hY, idem, mul_smul_comm, ← mul_assoc, hMX, one_mul]
    rw [smul_sub, ← h1, add_mul, smul_mul_assoc, add_sub_cancel_right]
  -- the defect vanishes
  have hD : P₀ - P₀ * Y = 0 := by
    have h1 : P * (P₀ - P₀ * Y) = 0 := by
      have h2 : P * (G * Y) = 0 := by rw [← mul_assoc, hPG, zero_mul]
      rw [hGY, mul_smul_comm] at h2
      exact (smul_eq_zero.1 h2).resolve_left hδ'
    have h3 : G₀ * (P₀ - P₀ * Y) = 0 := by
      rw [mul_sub, ← mul_assoc, hGP₀, zero_mul, sub_zero]
    ext ψ
    have h4 := low _ (congrArg (fun B : F →L[ℂ] F => B ψ) h1)
    have h5 : G₀ ((P₀ - P₀ * Y) ψ) = 0 := congrArg (fun B : F →L[ℂ] F => B ψ) h3
    have h6 := (G - G₀).le_opNorm ((P₀ - P₀ * Y) ψ)
    rw [sub_apply G G₀, h5, sub_zero] at h6
    by_contra h7
    have h8 : 0 < ‖(P₀ - P₀ * Y) ψ‖ := norm_pos_iff.2 h7
    exact absurd (h4.trans h6) (not_le.2 (mul_lt_mul_of_pos_right hn h8))
  rw [hD, smul_zero] at hGY
  have hPY : P * Y = Y := by
    have h1 : P * (Y - P * Y) = 0 := by rw [mul_sub, ← mul_assoc, hPP, sub_self]
    have h2 : G * (Y - P * Y) = 0 := by rw [mul_sub, hGY, ← mul_assoc, hGP, zero_mul, sub_zero]
    have h3 : Y - P * Y = 0 := by
      refine ContinuousLinearMap.ext fun ψ => ?_
      have h4 := low _ (congrArg (fun B : F →L[ℂ] F => B ψ) h1)
      have h5 : G ((Y - P * Y) ψ) = 0 := congrArg (fun B : F →L[ℂ] F => B ψ) h2
      have h7 : ‖G ((Y - P * Y) ψ)‖ = 0 := by rw [h5, norm_zero]
      replace h4 := h4.trans h7.le
      have h6 : ‖(Y - P * Y) ψ‖ ≤ 0 := by
        by_contra h8
        exact absurd h4 (not_le.2 (mul_pos hδ (not_le.1 h8)))
      exact norm_le_zero_iff.1 h6
    exact (sub_eq_zero.1 h3).symm
  have hPY' : P * star Y = P := by
    have := congrArg star hYP
    rwa [star_mul, hP.isSelfAdjoint.star_eq] at this
  have key : P * (Y + star Y - 1) = Y := by
    rw [mul_sub, mul_add, hPY, hPY', mul_one, add_sub_cancel_right]
  calc P = P * ((Y + star Y - 1) * Ring.inverse (Y + star Y - 1)) := by
        rw [Ring.mul_inverse_cancel _ hz, mul_one]
    _ = _ := by rw [← mul_assoc, key]

/-- At the base point the idempotent is the projection. -/
theorem idem_base {G₀ P₀ : F →L[ℂ] F} {δ : ℝ} (hP₀ : IsStarProjection P₀) (hGP₀ : G₀ * P₀ = 0)
    (hu : IsUnit (G₀ + (δ : ℂ) • P₀)) : idem δ P₀ G₀ = P₀ := by
  have h1 : (G₀ + (δ : ℂ) • P₀) * P₀ = (δ : ℂ) • P₀ := by
    rw [add_mul, hGP₀, zero_add, smul_mul_assoc, hP₀.isIdempotentElem.eq]
  calc idem δ P₀ G₀ = Ring.inverse (G₀ + (δ : ℂ) • P₀) * ((δ : ℂ) • P₀) := (mul_smul_comm _ _ _).symm
    _ = Ring.inverse (G₀ + (δ : ℂ) • P₀) * ((G₀ + (δ : ℂ) • P₀) * P₀) := by rw [h1]
    _ = P₀ := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

/-- The reflection `2 P - 1` is invertible. -/
theorem isUnit_reflection {P₀ : F →L[ℂ] F} (hP₀ : IsStarProjection P₀) :
    IsUnit (P₀ + star P₀ - 1) := by
  have h1 : (P₀ + star P₀ - 1) * (P₀ + star P₀ - 1) = 1 := by
    rw [hP₀.isSelfAdjoint.star_eq]
    simp only [mul_sub, sub_mul, mul_add, add_mul, hP₀.isIdempotentElem.eq, mul_one, one_mul]
    abel
  exact ⟨⟨_, _, h1, h1⟩, rfl⟩

/-! ### Smoothness of the formula -/

theorem contDiffAt_inverse {f : V → F →L[ℂ] F} {v : V} (hf : ContDiffAt ℝ ∞ f v)
    (hu : IsUnit (f v)) : ContDiffAt ℝ ∞ (fun w => Ring.inverse (f w)) v := by
  obtain ⟨uu, hu⟩ := hu
  have h1 : ContDiffAt ℝ ∞ (Ring.inverse : (F →L[ℂ] F) → F →L[ℂ] F) (f v) :=
    hu ▸ contDiffAt_ringInverse ℝ uu
  exact h1.comp v hf

theorem contDiffAt_shifted {H : V → F →L[ℂ] F} {v : V} (E : F →L[ℂ] F) (e δ : ℝ)
    (hH : ContDiffAt ℝ ∞ H v) : ContDiffAt ℝ ∞ (fun w => shifted E e δ (H w)) v :=
  ((hH.sub contDiffAt_const).mul contDiffAt_const).add contDiffAt_const

theorem contDiffAt_idem {G : V → F →L[ℂ] F} {v : V} (δ : ℝ) (P₀ : F →L[ℂ] F)
    (hG : ContDiffAt ℝ ∞ G v) (hu : IsUnit (G v + (δ : ℂ) • P₀)) :
    ContDiffAt ℝ ∞ (fun w => idem δ P₀ (G w)) v := by
  have h1 := contDiffAt_inverse (hG.add (contDiffAt_const (c := (δ : ℂ) • P₀))) hu
  have h2 := h1.mul (contDiffAt_const (c := (δ : ℂ) • P₀))
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  exact (mul_smul_comm _ _ _).symm

theorem contDiffAt_star {f : V → F →L[ℂ] F} {v : V} (hf : ContDiffAt ℝ ∞ f v) :
    ContDiffAt ℝ ∞ (fun w => star (f w)) v := by
  have h1 : ContDiff ℝ ∞ (KernelFamily.Calculus.adj F) := ContinuousLinearMap.contDiff _
  exact h1.contDiffAt.comp v hf

end GapSmooth

open GapSmooth in
/-- **Ground projections are smooth.** -/
theorem gapped_contDiffOn {S : Submodule ℂ F} {H P : V → F →L[ℂ] F} {e δ : ℝ} (hδ : 0 < δ) {O : Set V}
    (hO : IsOpen O) (h : ∀ v ∈ O, Gapped S (H v) (P v) e δ) (hH : ContDiffOn ℝ ∞ H O) :
    ContDiffOn ℝ ∞ P O := by
  intro v₀ hv₀
  refine ContDiffAt.contDiffWithinAt ?_
  have h₀ := h v₀ hv₀
  obtain ⟨E, hE0, hE1, hE⟩ := Spectral.exists_proj h₀.closed
  have smoothG := contDiffAt_shifted E e δ (hH.contDiffAt (hO.mem_nhds hv₀))
  have base := shifted_mul hE h₀
  have unit₀ := isUnit_shifted hδ hE0 hE1 hE h₀
  have smoothY := contDiffAt_idem δ (P v₀) smoothG unit₀
  have smoothZ := (smoothY.add (contDiffAt_star smoothY)).sub
    (contDiffAt_const (c := (1 : F →L[ℂ] F)))
  have unitZ : IsUnit (idem δ (P v₀) (shifted E e δ (H v₀)) +
      star (idem δ (P v₀) (shifted E e δ (H v₀))) - 1) := by
    rw [idem_base h₀.proj base unit₀]
    exact isUnit_reflection h₀.proj
  have smooth := smoothY.mul (contDiffAt_inverse smoothZ unitZ)
  refine smooth.congr_of_eventuallyEq ?_
  have near₁ : ∀ᶠ v in nhds v₀, IsUnit (shifted E e δ (H v) + (δ : ℂ) • P v₀) :=
    (smoothG.continuousAt.add continuousAt_const).eventually (Units.isOpen.mem_nhds unit₀)
  have near₂ : ∀ᶠ v in nhds v₀, ‖shifted E e δ (H v) - shifted E e δ (H v₀)‖ < δ := by
    have h1 : ContinuousAt (fun v => ‖shifted E e δ (H v) - shifted E e δ (H v₀)‖) v₀ :=
      (smoothG.continuousAt.sub continuousAt_const).norm
    refine h1.eventually_lt continuousAt_const ?_
    simpa using hδ
  have near₃ := smoothZ.continuousAt.eventually (Units.isOpen.mem_nhds unitZ)
  filter_upwards [hO.mem_nhds hv₀, near₁, near₂, near₃] with v hv h1 h2 h3
  exact formula hδ (h v hv).proj h₀.proj (shifted_mul hE (h v hv)) (mul_shifted hE0 hE (h v hv))
    base (fun ψ hψ => lower hE0 hE1 hE (h v hv) hψ) h1 h2 h3

end LaughlinBerry
