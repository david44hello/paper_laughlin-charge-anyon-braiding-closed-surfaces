-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.FlatShift
public import LaughlinBerry.PinShift
public import LaughlinBerry.HigherGenus
public import LaughlinBerry.Gauge

@[expose] public section

/-!
# The curvature on the flat torus

On the flat torus the curvature for constant forms commutes, up to small errors, with the two magnetic
translations. They satisfy the relation of the Heisenberg group up to small errors, so the curvature is a
scalar up to small errors, and its trace is known.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

namespace FlatStart

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-! ### Two projections close to each other -/

/-- In the algebra of bounded operators: `(P' P + (1 - P') (1 - P)) (1 - (P' - P)²)^(-1/2)`. -/
theorem exists_unitary {P P' : F →L[ℂ] F} (hP : IsStarProjection P) (hP' : IsStarProjection P')
    (h : ‖P' - P‖ ≤ 1 / 2) : ∃ U ∈ unitary (F →L[ℂ] F), U * P = P' * U ∧
      ∀ ψ, ‖U ψ - ψ‖ ≤ 4 * ‖P' - P‖ * ‖ψ‖ := by
  have e1 : P * P = P := hP.isIdempotentElem
  have e2 : P' * P' = P' := hP'.isIdempotentElem
  have s1 : star P = P := hP.isSelfAdjoint
  have s2 : star P' = P' := hP'.isSelfAdjoint
  set d : F →L[ℂ] F := P' - P with hd
  set T : F →L[ℂ] F := P' * P + (1 - P') * (1 - P) with hT
  set q : F →L[ℂ] F := 1 - d * d with hq
  have sd : star d = d := by rw [hd, star_sub, s1, s2]
  have hdd : ‖d * d‖ ≤ 1 / 4 := by
    refine (norm_mul_le _ _).trans ?_
    nlinarith [norm_nonneg d]
  have sT : star T = P * P' + (1 - P) * (1 - P') := by
    rw [hT, star_add, star_mul, star_mul, star_sub, star_sub, star_one, s1, s2]
  have h1 : star T * T = q := by
    rw [sT, hT, hq, hd]
    have : (P * P' + (1 - P) * (1 - P')) * (P' * P + (1 - P') * (1 - P)) =
        P * (P' * P') * P + P * P' * (1 - P) - P * (P' * P') * (1 - P) + (1 - P) * P' * P -
          (1 - P) * (P' * P') * P + (1 - P) * (1 - P' - P' + P' * P') * (1 - P) := by noncomm_ring
    rw [this, e2]
    have h3 : (1 - P) * (1 - P' - P' + P') * (1 - P) = 1 - P - P + P * P - (1 - P) * P' * (1 - P) := by
      noncomm_ring
    have h4 : 1 - (P' - P) * (P' - P) = 1 - P' * P' + P' * P + P * P' - P * P := by noncomm_ring
    rw [h3, h4, e1, e2]
    noncomm_ring
  have h2 : T * star T = q := by
    rw [sT, hT, hq, hd]
    have : (P' * P + (1 - P') * (1 - P)) * (P * P' + (1 - P) * (1 - P')) =
        P' * (P * P) * P' + P' * P * (1 - P') - P' * (P * P) * (1 - P') + (1 - P') * P * P' -
          (1 - P') * (P * P) * P' + (1 - P') * (1 - P - P + P * P) * (1 - P') := by noncomm_ring
    rw [this, e1]
    have h3 : (1 - P') * (1 - P - P + P) * (1 - P') = 1 - P' - P' + P' * P' - (1 - P') * P * (1 - P') := by
      noncomm_ring
    have h4 : 1 - (P' - P) * (P' - P) = 1 - P' * P' + P' * P + P * P' - P * P := by noncomm_ring
    rw [h3, h4, e1, e2]
    noncomm_ring
  have hTP : T * P = P' * T := by
    have h3 : T * P = P' * (P * P) + (1 - P') * (P - P * P) := by rw [hT]; noncomm_ring
    have h4 : P' * T = P' * P' * P + (P' - P' * P') * (1 - P) := by rw [hT]; noncomm_ring
    rw [h3, h4, e1, e2, sub_self, sub_self, mul_zero, zero_mul]
  have hq0 : 0 ≤ q := h1 ▸ star_mul_self_nonneg T
  set s : F →L[ℂ] F := CFC.sqrt q with hs
  have hs0 : 0 ≤ s := CFC.sqrt_nonneg q
  have ss : s * s = q := CFC.sqrt_mul_sqrt_self q hq0
  have hss : star s = s := (IsSelfAdjoint.of_nonneg hs0)
  have hqu : IsUnit q := isUnit_one_sub_of_norm_lt_one (hdd.trans_lt (by norm_num))
  have hsu : IsUnit s := by
    have : IsUnit (s ^ 2) := by rw [sq, ss]; exact hqu
    exact (isUnit_pow_iff two_ne_zero).1 this
  obtain ⟨u, hu⟩ := hsu
  have c1 : Commute s P := by
    have h3 : Commute q P := by
      have h4 : d * d * P = P * (d * d) := by
        have h5 : d * d * P = P' * P' * P - P' * (P * P) - P * P' * P + P * P * P := by rw [hd]; noncomm_ring
        have h6 : P * (d * d) = P * (P' * P') - P * P' * P - P * P * P' + P * P * P := by rw [hd]; noncomm_ring
        rw [h5, h6, e1, e2]
        abel
      change q * P = P * q
      rw [hq, sub_mul (1 : F →L[ℂ] F) (d * d) P, mul_sub P (1 : F →L[ℂ] F) (d * d), one_mul, mul_one, h4]
    exact h3.cfcₙ_nnreal NNReal.sqrt
  have c2 : Commute s (star T) := by
    have h3 : Commute q (star T) := by
      change q * star T = star T * q
      rw [← h2, ← h1.trans h2.symm, mul_assoc, h2, h1]
    exact h3.cfcₙ_nnreal NNReal.sqrt
  have i1 : (↑u⁻¹ : F →L[ℂ] F) * s = 1 := by rw [← hu]; exact u.inv_mul
  have i2 : s * (↑u⁻¹ : F →L[ℂ] F) = 1 := by rw [← hu]; exact u.mul_inv
  have su : star (↑u⁻¹ : F →L[ℂ] F) = ↑u⁻¹ := by
    have h3 : star (↑u⁻¹ : F →L[ℂ] F) * s = 1 := by
      calc star (↑u⁻¹ : F →L[ℂ] F) * s = star (↑u⁻¹ : F →L[ℂ] F) * star s := by rw [hss]
        _ = star (s * ↑u⁻¹) := (star_mul _ _).symm
        _ = 1 := by rw [i2, star_one]
    calc star (↑u⁻¹ : F →L[ℂ] F) = star (↑u⁻¹ : F →L[ℂ] F) * (s * ↑u⁻¹) := by rw [i2, mul_one]
      _ = ↑u⁻¹ := by rw [← mul_assoc, h3, one_mul]
  have ci : ∀ B : F →L[ℂ] F, Commute s B → (↑u⁻¹ : F →L[ℂ] F) * B = B * ↑u⁻¹ := fun B hB => by
    calc (↑u⁻¹ : F →L[ℂ] F) * B = ↑u⁻¹ * (B * s) * ↑u⁻¹ := by rw [mul_assoc, mul_assoc, i2, mul_one]
      _ = B * ↑u⁻¹ := by rw [← hB.eq, ← mul_assoc, i1, one_mul]
  have hUs : T * (↑u⁻¹ : F →L[ℂ] F) * s = T := by rw [mul_assoc, i1, mul_one]
  have hU : T * (↑u⁻¹ : F →L[ℂ] F) ∈ unitary (F →L[ℂ] F) := by
    rw [Unitary.mem_iff, star_mul, su]
    constructor
    · calc (↑u⁻¹ : F →L[ℂ] F) * star T * (T * ↑u⁻¹) = ↑u⁻¹ * (star T * T) * ↑u⁻¹ := by noncomm_ring
        _ = 1 := by rw [h1, ← ss, ← mul_assoc, i1, one_mul, i2]
    · calc T * (↑u⁻¹ : F →L[ℂ] F) * (↑u⁻¹ * star T) = T * (↑u⁻¹ * (↑u⁻¹ * star T)) := by noncomm_ring
        _ = T * star T * (↑u⁻¹ * ↑u⁻¹) := by rw [ci _ c2, ← mul_assoc _ (star T), ci _ c2]; noncomm_ring
        _ = s * (s * ↑u⁻¹) * ↑u⁻¹ := by rw [h2, ← ss]; noncomm_ring
        _ = 1 := by rw [i2, mul_one, i2]
  refine ⟨_, hU, ?_, fun ψ => ?_⟩
  · rw [mul_assoc, ci _ c1, ← mul_assoc, hTP, mul_assoc]
  · set U : F →L[ℂ] F := T * (↑u⁻¹ : F →L[ℂ] F) with hUdef
    have hn : ∀ φ, ‖U φ‖ = ‖φ‖ := fun φ => ContinuousLinearMap.norm_map_of_mem_unitary hU φ
    -- the distance of `s` from one
    have h3 : ‖ψ - s ψ‖ ≤ ‖d‖ * (1 / 2) * ‖ψ‖ := by
      set φ := ψ - s ψ with hφ
      have h4 : φ + s φ = (d * d) ψ := by
        have h5 : (d * d) ψ = ψ - (s * s) ψ := by
          rw [ss, hq, sub_apply]
          simp
        rw [h5, hφ, map_sub]
        change ψ - s ψ + (s ψ - s (s ψ)) = ψ - s (s ψ)
        abel
      have h6 : 0 ≤ (⟪s φ, φ⟫_ℂ).re :=
        (ContinuousLinearMap.nonneg_iff_isPositive.1 hs0).re_inner_nonneg_left φ
      have h7 : ‖φ‖ * ‖φ‖ ≤ ‖(d * d) ψ‖ * ‖φ‖ := by
        rw [← h4]
        refine le_trans ?_ (re_inner_le_norm (𝕜 := ℂ) (φ + s φ) φ)
        rw [inner_add_left, map_add, inner_self_eq_norm_sq]
        have h8 : RCLike.re ⟪s φ, φ⟫_ℂ = (⟪s φ, φ⟫_ℂ).re := rfl
        rw [h8]
        nlinarith
      have h9 : ‖φ‖ ≤ ‖(d * d) ψ‖ := by
        by_cases h0 : ‖φ‖ = 0
        · rw [h0]; positivity
        · exact le_of_mul_le_mul_right h7 ((norm_nonneg _).lt_of_ne (Ne.symm h0))
      refine h9.trans (((d * d).le_opNorm ψ).trans ?_)
      gcongr
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    have h4 : ‖T ψ - ψ‖ ≤ 2 * ‖d‖ * ‖ψ‖ := by
      have h5 : T - 1 = d * P - P' * d := by
        have h6 : T - 1 = P' * P + P' * P - P' - P := by rw [hT]; noncomm_ring
        have h7 : d * P - P' * d = P' * P + P' * P - P * P - P' * P' := by rw [hd]; noncomm_ring
        rw [h6, h7, e1, e2]
        abel
      have h8 : ‖T - 1‖ ≤ 2 * ‖d‖ := by
        rw [h5]
        have h9 := norm_mul_le d P
        have h10 := norm_mul_le P' d
        have h11 := hP.norm_le
        have h12 := hP'.norm_le
        refine (norm_sub_le _ _).trans ?_
        nlinarith [norm_nonneg d]
      have h13 : T ψ - ψ = (T - 1) ψ := by rw [sub_apply]; simp
      rw [h13]
      exact (T - 1).le_of_opNorm_le h8 ψ
    have h5 : U ψ - ψ = U (ψ - s ψ) + (T ψ - ψ) := by
      have h6 : U (s ψ) = T ψ := congrArg (fun B : F →L[ℂ] F => B ψ) hUs
      rw [map_sub, h6]
      abel
    rw [h5]
    refine (norm_add_le _ _).trans ?_
    rw [hn]
    nlinarith [norm_nonneg d, norm_nonneg ψ, mul_nonneg (norm_nonneg d) (norm_nonneg ψ)]

end FlatStart

/-- Two orthogonal projections that are close to each other are conjugate by a unitary close to one. -/
theorem exists_unitary_near {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {P P' : F →L[ℂ] F} (hP : IsStarProjection P) (hP' : IsStarProjection P') (h : ‖P' - P‖ ≤ 1 / 2) :
    ∃ U : F ≃ₗᵢ[ℂ] F, (∀ ψ, U (P ψ) = P' (U ψ)) ∧ ∀ ψ, ‖U ψ - ψ‖ ≤ 4 * ‖P' - P‖ * ‖ψ‖ := by
  obtain ⟨U, hU, h1, h2⟩ := FlatStart.exists_unitary hP hP' h
  exact ⟨Unitary.linearIsometryEquiv ⟨U, hU⟩, fun ψ => congrArg (fun B : F →L[ℂ] F => B ψ) h1, h2⟩

namespace FlatStart

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-! ### The compression to a subspace -/

section Compression

variable (K : Submodule ℂ F) [K.HasOrthogonalProjection]

/-- The compression of an operator to `K`. -/
def comp (B : F →L[ℂ] F) : K →L[ℂ] K := K.orthogonalProjection ∘L B ∘L K.subtypeL

variable {K}

theorem comp_apply {B : F →L[ℂ] F} (hB : ∀ ψ ∈ K, B ψ ∈ K) (ψ : K) : ((comp K B ψ : K) : F) = B ψ :=
  Submodule.starProjection_eq_self_iff.2 (hB ψ ψ.2)

/-- A unitary that commutes with the projection to `K` is unitary on `K`. -/
theorem comp_unitary [CompleteSpace K] {V : F ≃ₗᵢ[ℂ] F} (hV : ∀ ψ, ψ ∈ K ↔ V ψ ∈ K) :
    comp K (V.toContinuousLinearEquiv : F →L[ℂ] F) ∈ unitary (K →L[ℂ] K) := by
  have h1 : ∀ ψ ∈ K, V ψ ∈ K := fun ψ => (hV ψ).1
  have h2 : ∀ ψ ∈ K, V.symm ψ ∈ K := fun ψ hψ => (hV _).2 (by rwa [V.apply_symm_apply])
  have h3 : star (comp K (V.toContinuousLinearEquiv : F →L[ℂ] F)) =
      comp K (V.symm.toContinuousLinearEquiv : F →L[ℂ] F) := by
    refine ContinuousLinearMap.ext fun ψ => ext_inner_right ℂ fun φ => ?_
    refine (ContinuousLinearMap.adjoint_inner_left _ φ ψ).trans ?_
    rw [Submodule.coe_inner, Submodule.coe_inner, comp_apply h1, comp_apply h2]
    change ⟪(ψ : F), V φ⟫_ℂ = ⟪V.symm ψ, (φ : F)⟫_ℂ
    rw [← V.inner_map_map (V.symm ψ), V.apply_symm_apply]
  rw [Unitary.mem_iff, h3]
  constructor
  · ext ψ
    change ((comp K (V.symm.toContinuousLinearEquiv : F →L[ℂ] F)
      (comp K (V.toContinuousLinearEquiv : F →L[ℂ] F) ψ) : K) : F) = ψ
    rw [comp_apply h2, comp_apply h1]
    exact V.symm_apply_apply _
  · ext ψ
    change ((comp K (V.toContinuousLinearEquiv : F →L[ℂ] F)
      (comp K (V.symm.toContinuousLinearEquiv : F →L[ℂ] F) ψ) : K) : F) = ψ
    rw [comp_apply h1, comp_apply h2]
    exact V.apply_symm_apply _

end Compression

theorem phase_same (l : Fin 1 ⊕ Fin 1) : phase l l = 1 :=
  Heisenberg.phase_of_ne (by rcases l with i | i <;> simp)

theorem phase_lr : phase (Sum.inl 0 : Fin 1 ⊕ Fin 1) (Sum.inr 0) = exp (2 * Real.pi * I / 3) := by
  simp [phase, symp]

theorem phase_rl : phase (Sum.inr 0 : Fin 1 ⊕ Fin 1) (Sum.inl 0) = (exp (2 * Real.pi * I / 3))⁻¹ := by
  rw [← Complex.exp_neg]
  simp [phase, symp]
  ring_nf

/-- **An operator on a space of dimension three** that commutes up to `η` with two unitaries that satisfy the
relation of the Heisenberg group up to `ε₀` is a scalar up to `C η`. -/
theorem exists_scalar : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (F : Type) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (K : Submodule ℂ F) [K.HasOrthogonalProjection],
    Module.finrank ℂ K = 3 → ∀ V V' : F ≃ₗᵢ[ℂ] F, (∀ ψ, ψ ∈ K ↔ V ψ ∈ K) → (∀ ψ, ψ ∈ K ↔ V' ψ ∈ K) →
      (∀ ψ ∈ K, ‖V (V' ψ) - exp (2 * Real.pi * I / 3) • V' (V ψ)‖ ≤ ε₀ * ‖ψ‖) →
      ∀ (Z : F →L[ℂ] F) (η : ℝ), (∀ ψ, Z ψ ∈ K) → Z * K.starProjection = Z → 0 ≤ η →
        (∀ ψ ∈ K, ‖Z (V ψ) - V (Z ψ)‖ ≤ η * ‖ψ‖) → (∀ ψ ∈ K, ‖Z (V' ψ) - V' (Z ψ)‖ ≤ η * ‖ψ‖) →
        ‖Z - (trOn K Z / 3) • K.starProjection‖ ≤ C * η := by
  obtain ⟨ε₀, C, h0, hC, H⟩ := scalar_of_almost_commute 1
  refine ⟨ε₀, C, h0, hC, fun F _ _ _ K _ hK V V' hV hV' hr Z η hZ hZP hη hc hc' => ?_⟩
  have : FiniteDimensional ℂ K := Module.finite_of_finrank_pos (by omega)
  have : CompleteSpace K := FiniteDimensional.complete ℂ K
  set w : ℂ := exp (2 * Real.pi * I / 3) with hw
  have hw1 : ‖w‖ = 1 := by
    have : 2 * Real.pi * I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
    rw [hw, this, Complex.norm_exp_ofReal_mul_I]
  have hw0 : w ≠ 0 := exp_ne_zero _
  let Y : F →L[ℂ] F := V.toContinuousLinearEquiv
  let Y' : F →L[ℂ] F := V'.toContinuousLinearEquiv
  have hY : ∀ ψ ∈ K, Y ψ ∈ K := fun ψ => (hV ψ).1
  have hY' : ∀ ψ ∈ K, Y' ψ ∈ K := fun ψ => (hV' ψ).1
  let U : Fin 1 ⊕ Fin 1 → K →L[ℂ] K := Sum.elim (fun _ => comp K Y) fun _ => comp K Y'
  have h1 : ∀ l, U l ∈ unitary (K →L[ℂ] K) := by
    rintro (i | i)
    exacts [comp_unitary hV, comp_unitary hV']
  have h2 : ‖comp K Y * comp K Y' - w • (comp K Y' * comp K Y)‖ ≤ ε₀ := by
    refine ContinuousLinearMap.opNorm_le_bound _ h0.le fun ψ => ?_
    refine le_trans (le_of_eq ?_) (hr ψ ψ.2)
    rw [Submodule.coe_norm]
    congr 1
    change ((comp K Y (comp K Y' ψ) : K) : F) - w • ((comp K Y' (comp K Y ψ) : K) : F) = _
    rw [comp_apply hY, comp_apply hY', comp_apply hY', comp_apply hY]
    rfl
  have h3 : ∀ l l', ‖U l * U l' - phase l l' • (U l' * U l)‖ ≤ ε₀ := by
    rintro (i | i) (j | j)
    · rw [Subsingleton.elim i j, phase_same, one_smul, sub_self]
      exact ContinuousLinearMap.opNorm_le_bound _ h0.le fun ψ => by
        rw [zero_apply, norm_zero]; positivity
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0, phase_lr]; exact h2
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0, phase_rl]
      change ‖comp K Y' * comp K Y - w⁻¹ • (comp K Y * comp K Y')‖ ≤ ε₀
      have h4 : comp K Y' * comp K Y - w⁻¹ • (comp K Y * comp K Y') =
          -(w⁻¹ • (comp K Y * comp K Y' - w • (comp K Y' * comp K Y))) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hw0, one_smul, neg_sub]
      rw [h4]
      refine ContinuousLinearMap.opNorm_le_bound _ h0.le fun ψ => ?_
      change ‖-(w⁻¹ • (comp K Y * comp K Y' - w • (comp K Y' * comp K Y)) ψ)‖ ≤ _
      rw [norm_neg, norm_smul, norm_inv, hw1, inv_one, one_mul]
      exact ContinuousLinearMap.le_of_opNorm_le _ h2 ψ
    · rw [Subsingleton.elim i j, phase_same, one_smul, sub_self]
      exact ContinuousLinearMap.opNorm_le_bound _ h0.le fun ψ => by
        rw [zero_apply, norm_zero]; positivity
  have hcomm : ∀ {B : F →L[ℂ] F}, (∀ ψ ∈ K, B ψ ∈ K) → (∀ ψ ∈ K, ‖Z (B ψ) - B (Z ψ)‖ ≤ η * ‖ψ‖) →
      ‖comp K Z * comp K B - comp K B * comp K Z‖ ≤ η := by
    intro B hB hB'
    refine ContinuousLinearMap.opNorm_le_bound _ hη fun ψ => ?_
    refine le_trans (le_of_eq ?_) (hB' ψ ψ.2)
    rw [Submodule.coe_norm]
    congr 1
    change ((comp K Z (comp K B ψ) : K) : F) - ((comp K B (comp K Z ψ) : K) : F) = _
    rw [comp_apply (fun φ _ => hZ φ), comp_apply hB, comp_apply hB, comp_apply (fun φ _ => hZ φ)]
  have h5 := H K (by rw [hK]; norm_num) U h1 h3 (comp K Z) η hη (by
    rintro (i | i)
    exacts [hcomm hY hc, hcomm hY' hc'])
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => ?_
  let φ : K := K.orthogonalProjection ψ
  have h6 : (Z - (trOn K Z / 3) • K.starProjection) ψ = ((comp K Z -
      (LinearMap.trace ℂ K (comp K Z : K →ₗ[ℂ] K) / 3 ^ 1) • (1 : K →L[ℂ] K)) φ : K) := by
    change Z ψ - (trOn K Z / 3) • K.starProjection ψ = ((comp K Z φ : K) : F) -
      (LinearMap.trace ℂ K (comp K Z : K →ₗ[ℂ] K) / 3 ^ 1) • (φ : F)
    rw [comp_apply (fun φ _ => hZ φ), pow_one]
    have h7 : Z ψ = Z (K.starProjection ψ) := (congrArg (fun B : F →L[ℂ] F => B ψ) hZP).symm
    rw [h7]
    rfl
  rw [h6, ← Submodule.coe_norm]
  refine (ContinuousLinearMap.le_of_opNorm_le _ h5 φ).trans ?_
  gcongr
  exact K.norm_orthogonalProjection_apply_le ψ

/-- The same with either sign in the relation. -/
theorem exists_scalar_sign : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (F : Type) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (K : Submodule ℂ F) [K.HasOrthogonalProjection],
    Module.finrank ℂ K = 3 → ∀ V : Fin 2 → F ≃ₗᵢ[ℂ] F, (∀ i ψ, ψ ∈ K ↔ V i ψ ∈ K) →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (∀ ψ ∈ K, ‖V 0 (V 1 ψ) - exp (2 * Real.pi * I * (σ / 3 : ℝ)) • V 1 (V 0 ψ)‖ ≤ ε₀ * ‖ψ‖) →
      ∀ (Z : F →L[ℂ] F) (η : ℝ), (∀ ψ, Z ψ ∈ K) → Z * K.starProjection = Z → 0 ≤ η →
        (∀ i, ∀ ψ ∈ K, ‖Z (V i ψ) - V i (Z ψ)‖ ≤ η * ‖ψ‖) →
        ‖Z - (trOn K Z / 3) • K.starProjection‖ ≤ C * η := by
  obtain ⟨ε₀, C, h0, hC, H⟩ := exists_scalar
  refine ⟨ε₀, C, h0, hC, fun F _ _ _ K _ hK V hV σ hσ hr Z η hZ hZP hη hc => ?_⟩
  rcases hσ with rfl | rfl
  · refine H F K hK (V 0) (V 1) (hV 0) (hV 1) (fun ψ hψ => ?_) Z η hZ hZP hη (hc 0) (hc 1)
    have h1 : 2 * Real.pi * I * ((1 / 3 : ℝ) : ℂ) = 2 * Real.pi * I / 3 := by push_cast; ring
    rw [← h1]
    exact hr ψ hψ
  · refine H F K hK (V 1) (V 0) (hV 1) (hV 0) (fun ψ hψ => ?_) Z η hZ hZP hη (hc 1) (hc 0)
    refine le_trans (le_of_eq ?_) (hr ψ hψ)
    set w : ℂ := exp (2 * Real.pi * I / 3) with hw
    have hw1 : ‖w‖ = 1 := by
      have : 2 * Real.pi * I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
      rw [hw, this, Complex.norm_exp_ofReal_mul_I]
    have h1 : exp (2 * Real.pi * I * ((-1 / 3 : ℝ) : ℂ)) = w⁻¹ := by
      rw [hw, ← Complex.exp_neg]; congr 1; push_cast; ring
    have h2 : V 1 (V 0 ψ) - w • V 0 (V 1 ψ) = -(w • (V 0 (V 1 ψ) - w⁻¹ • V 1 (V 0 ψ))) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ (exp_ne_zero _), one_smul, neg_sub]
    rw [h1, h2, norm_neg, norm_smul, hw1, one_mul]

/-! ### Covariance -/

variable {R : RefSurface} {A : ℝ}

/-- A unitary between two ground spaces conjugates the projections. -/
theorem P_conj {M : MagLine R A} (W : FockRep M.Space F) (Γ : F ≃ₗᵢ[ℂ] F) {a b : closedForms R.X}
    {D D' : R.X →₀ ℕ} {N : ℕ} (h : ∀ ψ, ψ ∈ M.ground W a D N ↔ Γ ψ ∈ M.ground W b D' N) :
    M.P W b D' N = Γ.conjStarAlgEquiv (M.P W a D N) := by
  have h1 : (M.ground W b D' N).topologicalClosure =
      (M.ground W a D N).topologicalClosure.map (Γ.toLinearEquiv : F →ₗ[ℂ] F) := by
    apply SetLike.coe_injective
    have h2 : (M.ground W b D' N : Set F) = Γ '' (M.ground W a D N : Set F) := by
      ext ψ
      constructor
      · intro hψ
        refine ⟨Γ.symm ψ, (h _).2 ?_, Γ.apply_symm_apply ψ⟩
        rw [Γ.apply_symm_apply]
        exact hψ
      · rintro ⟨φ, hφ, rfl⟩
        exact (h φ).1 hφ
    rw [Submodule.topologicalClosure_coe, Submodule.map_coe, Submodule.topologicalClosure_coe, h2]
    exact (Γ.toHomeomorph.image_closure _).symm
  have key : ∀ (K K' : Submodule ℂ F) [K.HasOrthogonalProjection] [K'.HasOrthogonalProjection], K = K' →
      K.starProjection = K'.starProjection := by
    intro K K' _ _ hK
    subst hK
    rfl
  ext ψ
  rw [LineData.P, key _ _ h1, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  exact Submodule.starProjection_map_apply Γ _ ψ

/-- The curvature is compressed to the ground space. -/
theorem chernAt_comp {M : MagLine R A} (W : FockRep M.Space F) (N : ℕ) (a : closedForms R.X)
    (D : R.X →₀ ℕ) (b b' : closedForms R.X) :
    ∃ B : F →L[ℂ] F, M.chernAt W N a D b b' = M.P W a D N * B * M.P W a D N := by
  let Φ : ℝ × ℝ → F →L[ℂ] F := fun t => M.P W (a + t.1 • b + t.2 • b') D N
  have h : Φ 0 = M.P W a D N := by simp [Φ]
  refine ⟨(I / (2 * Real.pi)) • (fderiv ℝ Φ 0 (1, 0) * fderiv ℝ Φ 0 (0, 1) -
    fderiv ℝ Φ 0 (0, 1) * fderiv ℝ Φ 0 (1, 0)), ?_⟩
  change chern Φ 0 (1, 0) (0, 1) = _
  rw [chern, curvature, h, mul_smul_comm, smul_mul_assoc]

theorem norm_exp_sub (x y : ℝ) :
    ‖exp (2 * Real.pi * I * (x : ℂ)) - exp (2 * Real.pi * I * (y : ℂ))‖ ≤ 2 * Real.pi * |x - y| := by
  have h1 : exp (2 * Real.pi * I * (x : ℂ)) - exp (2 * Real.pi * I * (y : ℂ)) =
      exp (((2 * Real.pi * y : ℝ) : ℂ) * I) * (exp (I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2 <;> · push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]

theorem mapDomain_divisor {X : Type} {k : ℕ} (f : X → X) (z : Fin k → X) :
    (divisor z).mapDomain f = divisor (f ∘ z) := by
  rw [divisor, divisor, Finsupp.mapDomain_finset_sum]
  simp [Finsupp.mapDomain_single]

/-- **One line at a constant flux**: a quantitative form of the statement. The numbers `δ` and `B` bound the
change under the translations and the curvature, and `x` is the exponent of their relation. -/
theorem curv_of_loops {ε₀ C₅ : ℝ} (core : ∀ (F : Type) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (K : Submodule ℂ F) [K.HasOrthogonalProjection],
    Module.finrank ℂ K = 3 → ∀ V : Fin 2 → F ≃ₗᵢ[ℂ] F, (∀ i ψ, ψ ∈ K ↔ V i ψ ∈ K) →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (∀ ψ ∈ K, ‖V 0 (V 1 ψ) - exp (2 * Real.pi * I * (σ / 3 : ℝ)) • V 1 (V 0 ψ)‖ ≤ ε₀ * ‖ψ‖) →
      ∀ (Z : F →L[ℂ] F) (η : ℝ), (∀ ψ, Z ψ ∈ K) → Z * K.starProjection = Z → 0 ≤ η →
        (∀ i, ∀ ψ ∈ K, ‖Z (V i ψ) - V i (Z ψ)‖ ≤ η * ‖ψ‖) →
        ‖Z - (trOn K Z / 3) • K.starProjection‖ ≤ C₅ * η)
    {M : MagLine R A} (W : FockRep M.Space F) {N : ℕ} {a b b' : closedForms R.X} {D : R.X →₀ ℕ}
    (hK : Module.finrank ℂ (M.ground W a D N) = 3) (S : Fin 2 → F ≃ₗᵢ[ℂ] F) (D' : Fin 2 → R.X →₀ ℕ)
    (hP : ∀ i, M.P W a (D' i) N = (S i).conjStarAlgEquiv (M.P W a D N))
    (hZ : ∀ i, M.chernAt W N a (D' i) b b' = (S i).conjStarAlgEquiv (M.chernAt W N a D b b'))
    {δ B : ℝ} (hB0 : 0 ≤ B) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hP' : ∀ i, ‖M.P W a (D' i) N - M.P W a D N‖ ≤ δ)
    (hZ' : ∀ i, ‖M.chernAt W N a (D' i) b b' - M.chernAt W N a D b b'‖ ≤ δ)
    (hB : ‖M.chernAt W N a D b b'‖ ≤ B) {σ x : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hS : ∀ ψ ∈ W.sector N, S 0 (S 1 ψ) = exp (2 * Real.pi * I * (x : ℝ)) • S 1 (S 0 ψ))
    (hx : 16 * δ + 2 * Real.pi * |x - σ / 3| ≤ ε₀) :
    ‖M.chernAt W N a D b b' - (M.tr W a D N (M.chernAt W N a D b b') / 3) • M.P W a D N‖ ≤
      C₅ * ((8 * B + 1) * δ) := by
  set Z := M.chernAt W N a D b b' with hZdef
  set P := M.P W a D N with hPdef
  have hproj : ∀ D, IsStarProjection (M.P W a D N) := fun D => isStarProjection_starProjection
  choose U hU hU' using fun i => exists_unitary_near (hproj (D' i)) (hproj D)
    ((norm_sub_rev _ _).trans_le ((hP' i).trans hδ))
  have hUn : ∀ i ψ, ‖U i ψ - ψ‖ ≤ 4 * δ * ‖ψ‖ := fun i ψ => (hU' i ψ).trans (by
    gcongr
    exact (norm_sub_rev _ _).trans_le (hP' i))
  have : FiniteDimensional ℂ (M.ground W a D N) := Module.finite_of_finrank_pos (by omega)
  have hcl : (M.ground W a D N).topologicalClosure = M.ground W a D N :=
    (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq
  have hSP : ∀ i ψ, S i (P ψ) = M.P W a (D' i) N (S i ψ) := fun i ψ => by
    rw [hP, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, (S i).symm_apply_apply]
  have hSZ : ∀ i ψ, S i (Z ψ) = M.chernAt W N a (D' i) b b' (S i ψ) := fun i ψ => by
    rw [hZ, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, (S i).symm_apply_apply]
  let V : Fin 2 → F ≃ₗᵢ[ℂ] F := fun i => (S i).trans (U i)
  have hVdef : ∀ i ψ, V i ψ = U i (S i ψ) := fun _ _ => rfl
  have hmem : ∀ ψ, ψ ∈ (M.ground W a D N).topologicalClosure ↔ P ψ = ψ := fun ψ =>
    Submodule.starProjection_eq_self_iff.symm
  have hVP : ∀ i ψ, V i (P ψ) = P (V i ψ) := fun i ψ => by rw [hVdef, hSP, hU, hVdef]
  have hV : ∀ i ψ, ψ ∈ (M.ground W a D N).topologicalClosure ↔
      V i ψ ∈ (M.ground W a D N).topologicalClosure := fun i ψ => by
    rw [hmem, hmem, ← hVP, (V i).injective.eq_iff]
  obtain ⟨T, hT⟩ := chernAt_comp W N a D b b'
  have hPP : P * P = P := (hproj D).isIdempotentElem
  -- the relation of the two unitaries
  have hrel : ∀ ψ ∈ (M.ground W a D N).topologicalClosure,
      ‖V 0 (V 1 ψ) - exp (2 * Real.pi * I * (σ / 3 : ℝ)) • V 1 (V 0 ψ)‖ ≤ ε₀ * ‖ψ‖ := by
    intro ψ hψ
    have h1 : ∀ i j, ‖V i (V j ψ) - S i (S j ψ)‖ ≤ 8 * δ * ‖ψ‖ := by
      intro i j
      have h2 := hUn i (S i (V j ψ))
      have h3 := hUn j (S j ψ)
      rw [(S i).norm_map, (V j).norm_map] at h2
      rw [(S j).norm_map] at h3
      have h4 : V i (V j ψ) - S i (S j ψ) = (U i (S i (V j ψ)) - S i (V j ψ)) +
          S i (U j (S j ψ) - S j ψ) := by
        rw [map_sub, hVdef i, hVdef j]
        abel
      rw [h4]
      refine (norm_add_le _ _).trans ?_
      rw [(S i).norm_map]
      linarith
    have h5 := hS ψ (by rw [hcl] at hψ; exact hψ.1)
    set u : ℂ := exp (2 * Real.pi * I * (σ / 3 : ℝ)) with hu
    set v : ℂ := exp (2 * Real.pi * I * (x : ℝ)) with hv
    have hu1 : ‖u‖ = 1 := by
      have : 2 * Real.pi * I * ((σ / 3 : ℝ) : ℂ) = ((2 * Real.pi * (σ / 3) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [hu, this, Complex.norm_exp_ofReal_mul_I]
    have h6 : V 0 (V 1 ψ) - u • V 1 (V 0 ψ) = (V 0 (V 1 ψ) - S 0 (S 1 ψ)) -
        u • (V 1 (V 0 ψ) - S 1 (S 0 ψ)) + (v - u) • S 1 (S 0 ψ) := by
      rw [h5, smul_sub, sub_smul]
      abel
    rw [h6]
    refine (norm_add_le _ _).trans ?_
    have h7 := norm_sub_le (V 0 (V 1 ψ) - S 0 (S 1 ψ)) (u • (V 1 (V 0 ψ) - S 1 (S 0 ψ)))
    rw [norm_smul, hu1, one_mul] at h7
    have h8 : ‖(v - u) • S 1 (S 0 ψ)‖ ≤ 2 * Real.pi * |x - σ / 3| * ‖ψ‖ := by
      rw [norm_smul, (S 1).norm_map, (S 0).norm_map]
      gcongr
      exact norm_exp_sub x (σ / 3)
    have h9 := mul_le_mul_of_nonneg_right hx (norm_nonneg ψ)
    linarith [h1 0 1, h1 1 0]
  -- the curvature almost commutes with them
  have hcomm : ∀ i, ∀ ψ ∈ (M.ground W a D N).topologicalClosure,
      ‖Z (V i ψ) - V i (Z ψ)‖ ≤ (8 * B + 1) * δ * ‖ψ‖ := by
    intro i ψ _
    set φ := S i ψ with hφ
    set Z' := M.chernAt W N a (D' i) b b' with hZ'def
    have hφn : ‖φ‖ = ‖ψ‖ := (S i).norm_map ψ
    have h1 : Z (V i ψ) - V i (Z ψ) = Z (U i φ - φ) - (Z' - Z) φ - (U i (Z' φ) - Z' φ) := by
      rw [hVdef, hVdef, hSZ, map_sub, sub_apply]
      abel
    have h2 : ‖Z (U i φ - φ)‖ ≤ B * (4 * δ * ‖φ‖) :=
      (Z.le_of_opNorm_le hB _).trans (by gcongr; exact hUn i φ)
    have h3 : ‖(Z' - Z) φ‖ ≤ δ * ‖φ‖ := (Z' - Z).le_of_opNorm_le (hZ' i) φ
    have h4 : ‖U i (Z' φ) - Z' φ‖ ≤ 4 * δ * (B * ‖φ‖) := by
      refine (hUn i _).trans ?_
      have h5 : ‖Z'‖ ≤ B := by rw [hZ'def, hZ i, norm_conjStar]; exact hB
      gcongr
      exact Z'.le_of_opNorm_le h5 φ
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    have h6 := norm_sub_le (Z (U i φ - φ)) ((Z' - Z) φ)
    rw [hφn] at h2 h3 h4
    linarith
  refine core F (M.ground W a D N).topologicalClosure (by rw [hcl]; exact hK) V hV σ hσ hrel Z
    ((8 * B + 1) * δ) (fun ψ => ?_) ?_ (by positivity) hcomm
  · rw [hmem]
    change (P * Z) ψ = Z ψ
    rw [hZdef, hT, ← mul_assoc, ← mul_assoc, hPP]
  · change Z * P = Z
    rw [hZdef, hT, mul_assoc, hPP]

end FlatStart

open FlatStart in
/-- **The flat torus.** -/
theorem near_flat (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (hg : R.g = 1)
    (T : FlatTorus R) (A : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Eventually R A k fun M N F _ _ _ W _ D => M.h = T.h → M.Near W N D ε := by
  obtain ⟨w₁, w₂, -, -, -, -, hw⟩ := T.exists_dual
  set b₁ := T.form w₁ with hb₁
  set b₂ := T.form w₂ with hb₂
  obtain ⟨ε₀, C₅, h0, hC5, core⟩ := exists_scalar_sign
  obtain ⟨C₃, L₃, hC3, loops⟩ := exists_flatLoops T A
  obtain ⟨C₁, L₁, hC1, shift⟩ := pin_shift F2 R A k b₁ b₂
  obtain ⟨B, L₂, hB⟩ := chernAt_bounded F2 R A k b₁ b₂
  obtain ⟨L₄, hrank⟩ := rankStatement KZ R A k
  obtain ⟨C₆, L₆, htr⟩ := trace_value F2 KZ R A k b₁ b₂ 1
  let i₀ : Fin R.g := ⟨0, by omega⟩
  let p : Fin R.g ⊕ Fin R.g → Fin R.g ⊕ Fin R.g → ℝ := fun l l' =>
    pairing R.h R.area (R.basis.e l) (R.basis.e l')
  set S₀ : ℝ := ∑ l, ∑ l', |p l l'| with hS₀
  have hS₀0 : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpS : ∀ l l', |p l l'| ≤ S₀ := fun l l' =>
    (Finset.single_le_sum (f := fun l' => |p l l'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l')).trans
      (Finset.single_le_sum (f := fun l => ∑ l', |p l l'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ l))
  set ε₇ : ℝ := ε / (3 * (S₀ + 1)) with hε₇
  have hε₇0 : 0 < ε₇ := by positivity
  obtain ⟨L₇, h₇⟩ := chernAt_one_matrix F2 R A k (rankStatement KZ R A k) i₀ b₁ b₂ hε₇0
  choose L₈ h₈ using fun l l' =>
    chernAt_one_matrix F2 R A k (rankStatement KZ R A k) i₀ (R.basis.e l) (R.basis.e l') hε₇0
  let δ : ℝ → ℝ := fun L => C₁ * √(C₃ / L)
  have hinv : ∀ C : ℝ, Filter.Tendsto (fun L : ℝ => C / L) Filter.atTop (𝓝 0) := fun C =>
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hδ : Filter.Tendsto δ Filter.atTop (𝓝 0) := by
    have h1 := ((Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp (hinv C₃)).const_mul C₁
    rwa [mul_zero] at h1
  have ev : ∀ᶠ L : ℝ in Filter.atTop, ((1 ≤ L ∧ L₁ ≤ L ∧ L₂ ≤ L ∧ L₃ ≤ L ∧ L₄ ≤ L ∧ L₆ ≤ L ∧ L₇ ≤ L) ∧
      ∀ l l', L₈ l l' ≤ L) ∧ C₃ / L * C₁ ≤ 1 ∧ δ L ≤ 1 / 2 ∧
      16 * δ L + 2 * Real.pi * k / 3 / L ≤ ε₀ ∧
      C₅ * ((8 * |B| + 1) * δ L) + |C₆| / 3 / L ≤ ε₇ := by
    have h1 : ∀ c : ℝ, ∀ᶠ L : ℝ in Filter.atTop, c ≤ L := fun c => Filter.eventually_ge_atTop c
    have h2 : Filter.Tendsto (fun L => C₃ / L * C₁) Filter.atTop (𝓝 0) := by
      simpa using (hinv C₃).mul_const C₁
    have h3 : Filter.Tendsto (fun L => 16 * δ L + 2 * Real.pi * k / 3 / L) Filter.atTop (𝓝 0) := by
      simpa using (hδ.const_mul 16).add (hinv (2 * Real.pi * k / 3))
    have h4 : Filter.Tendsto (fun L => C₅ * ((8 * |B| + 1) * δ L) + |C₆| / 3 / L) Filter.atTop (𝓝 0) := by
      simpa using ((hδ.const_mul (8 * |B| + 1)).const_mul C₅).add (hinv (|C₆| / 3))
    refine (((h1 1).and ((h1 _).and ((h1 _).and ((h1 _).and ((h1 _).and ((h1 _).and (h1 _))))))).and
      (Filter.eventually_all.2 fun l => Filter.eventually_all.2 fun l' => h1 _)).and
      ((h2.eventually_le_const one_pos).and ((hδ.eventually_le_const (by norm_num)).and
        ((h3.eventually_le_const h0).and (h4.eventually_le_const hε₇0))))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨L₀, fun M hM N hN F _ _ _ W _ D hD hh => ?_⟩
  obtain ⟨⟨⟨m1, mL₁, mL₂, mL₃, mL₄, mL₆, mL₇⟩, mL₈⟩, n1, n2, n3, n4⟩ := hL₀ M.L hM
  have hLpos : 0 < M.L := by linarith
  obtain ⟨z, hz⟩ := FluxCurv.exists_divisor k D hD
  obtain ⟨S, τ, σ, hσ, hdist, hS, hSS⟩ := loops M mL₃ hh F W
  have hδ0 : 0 ≤ δ M.L := by positivity
  -- the bound at a constant flux
  have hconst : ∀ w, ‖M.chernAt W N (T.form w) D b₁ b₂ + (1 / 3 : ℂ) • M.P W (T.form w) D N‖ ≤ ε₇ := by
    intro w
    set a := T.form w with ha
    have hform : ∀ t : ℝ × ℝ, a + t.1 • b₁ + t.2 • b₂ = T.form (w + t.1 • w₁ + t.2 • w₂) := fun t => by
      rw [map_add, map_add, map_smul, map_smul]
    have hP : ∀ i, M.P W a (D.mapDomain (τ i)) N = (S i).conjStarAlgEquiv (M.P W a D N) := fun i =>
      P_conj W (S i) fun ψ => hS i N w D ψ
    have hZ : ∀ i, M.chernAt W N a (D.mapDomain (τ i)) b₁ b₂ =
        (S i).conjStarAlgEquiv (M.chernAt W N a D b₁ b₂) := by
      intro i
      rw [LineData.chernAt, LineData.chernAt, ← chern_conj]
      congr 1
      funext t
      rw [hform]
      exact P_conj W (S i) fun ψ => hS i N _ D ψ
    have hsh := fun i => shift M mL₁ N F W a z (τ i ∘ z) (C₃ / M.L) (by positivity) n1
      fun j => hdist i (z j)
    have hD' : ∀ i, D.mapDomain (τ i) = divisor (τ i ∘ z) := fun i => by rw [← hz, mapDomain_divisor]
    have hQ : M.L ^ 2 = 3 * (N : ℝ) + k := by
      have h1 : M.L ^ 2 = 3 * ((N : ℝ) + R.g - 1) + k := hN
      rw [h1, hg]
      push_cast
      ring
    have hx : 16 * δ M.L + 2 * Real.pi * |σ * N / M.L ^ 2 - σ / 3| ≤ ε₀ := by
      refine le_trans ?_ n3
      have h1 : |σ * N / M.L ^ 2 - σ / 3| = k / 3 / M.L ^ 2 := by
        have h2 : σ * N / M.L ^ 2 - σ / 3 = -σ * (k / 3 / M.L ^ 2) := by
          have h3 : (N : ℝ) = (M.L ^ 2 - k) / 3 := by rw [hQ]; ring
          rw [h3]
          field_simp
          ring
        have h4 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
        rw [h2, abs_mul, abs_neg, h4, one_mul, abs_of_nonneg (by positivity)]
      have h5 : (k : ℝ) / 3 / M.L ^ 2 ≤ k / 3 / M.L := by
        gcongr
        nlinarith
      rw [h1]
      have h6 : 2 * Real.pi * k / 3 / M.L = 2 * Real.pi * (k / 3 / M.L) := by ring
      rw [h6]
      gcongr
    have hmain := curv_of_loops core W (a := a) (b := b₁) (b' := b₂) (D := D)
      (by rw [hrank M mL₄ N hN F W a D hD, hg]; norm_num) S (fun i => D.mapDomain (τ i)) hP hZ
      (abs_nonneg B) hδ0 n2 (fun i => by rw [hD', ← hz]; exact (hsh i).1)
      (fun i => by rw [hD', ← hz]; exact (hsh i).2)
      ((hB M mL₂ N hN F W a D hD).trans (le_abs_self B)) hσ (hSS N) hx
    have htr' := htr M mL₆ N hN F W a D hD
    set Z := M.chernAt W N a D b₁ b₂ with hZdef
    set P := M.P W a D N with hPdef
    set t := M.tr W a D N Z with ht
    have h1 : ‖t + 1‖ ≤ |C₆| / M.L := by
      rw [hw, hg, pow_one, pow_one] at htr'
      have h2 : t + 1 = t + 3 * (((1 / 3 * 1 : ℝ)) : ℂ) := by push_cast; ring
      rw [h2]
      refine htr'.trans ?_
      gcongr
      exact le_abs_self C₆
    have h3 : Z + (1 / 3 : ℂ) • P = (Z - (t / 3) • P) + ((t + 1) / 3) • P := by
      rw [add_div, add_smul]
      abel
    have h4 : ‖P‖ ≤ 1 := Submodule.starProjection_norm_le _
    have h5 : ‖((t + 1) / 3) • P‖ ≤ |C₆| / 3 / M.L := by
      rw [norm_smul, norm_div]
      have h6 : ‖(3 : ℂ)‖ = 3 := by norm_num
      rw [h6]
      calc ‖t + 1‖ / 3 * ‖P‖ ≤ |C₆| / M.L / 3 * 1 := by gcongr
        _ = |C₆| / 3 / M.L := by ring
    rw [h3]
    exact (norm_add_le _ _).trans ((add_le_add hmain h5).trans n4)
  -- every flux
  intro a l l'
  obtain ⟨w, f, hf⟩ := T.exists_const a
  have ha : a = T.form w + (a - T.form w) := by abel
  have h1 : ‖M.chernAt W N a D b₁ b₂ + (1 / 3 : ℂ) • M.P W a D N‖ ≤ ε₇ := by
    rw [ha, norm_chernAt_gauge W hf.gauge]
    exact hconst w
  have h2 := h₇ M mL₇ N hN F W a D hD
  have h3 := h₈ l l' M (mL₈ l l') N hN F W a D hD
  rw [hw, Complex.ofReal_one, one_smul] at h2
  set Z₀ := M.chernAt W N a D (R.basis.e (.inl i₀)) (R.basis.e (.inr i₀)) with hZ₀
  set Z₁ := M.chernAt W N a D b₁ b₂ with hZ₁
  set P := M.P W a D N with hP
  have h4 : M.chernAt W N a D (R.basis.e l) (R.basis.e l') + ((1 / 3 * p l l' : ℝ) : ℂ) • P =
      (M.chernAt W N a D (R.basis.e l) (R.basis.e l') - ((p l l' : ℝ) : ℂ) • Z₀) +
        (((p l l' : ℝ) : ℂ) • (Z₁ + (1 / 3 : ℂ) • P) - ((p l l' : ℝ) : ℂ) • (Z₁ - Z₀)) := by
    have h5 : ((1 / 3 * p l l' : ℝ) : ℂ) = ((p l l' : ℝ) : ℂ) * (1 / 3) := by push_cast; ring
    rw [h5, smul_add, smul_sub, smul_smul]
    abel
  change ‖_ + ((1 / 3 * p l l' : ℝ) : ℂ) • P‖ ≤ ε
  rw [h4]
  refine (norm_add_le _ _).trans ((add_le_add h3 (norm_sub_le _ _)).trans ?_)
  rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc ε₇ + (|p l l'| * ‖Z₁ + (1 / 3 : ℂ) • P‖ + |p l l'| * ‖Z₁ - Z₀‖) ≤ ε₇ + (S₀ * ε₇ + S₀ * ε₇) := by
        gcongr
        exacts [hpS l l', hpS l l']
    _ ≤ 3 * (S₀ + 1) * ε₇ := by nlinarith
    _ = ε := by rw [hε₇]; field_simp

end LaughlinBerry
