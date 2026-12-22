-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Families of kernels of operators with bounded solution operators

Let `D v = D 0 - β v` be operators that depend affinely on a parameter `v`. Let `B v` be the projection to
the kernel of `D v`, and `R v g` the solution of `D v u = g` that is orthogonal to the kernel. Then

* `B v B v' = B v' + R v β(v - v') B v'`, because `D v f = -β(v - v') f` for `f` in the kernel of `D v'`,
* `R v' = B v R v' + R v (1 - β(v - v') R v')`, because `D v R v' g = g - β(v - v') R v' g`.

These two identities between bounded operators, with a uniform bound for `R`, are enough to show that `B`
and `R` are smooth, and to compute their derivatives.
-/

open scoped InnerProductSpace ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace LaughlinBerry

variable {V E E' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']

/-- The projections `B v` to the kernels and the solution operators `R v`. -/
structure KernelFamily (B : V → E →L[ℂ] E) (R : V → E' →L[ℂ] E) (β : V →L[ℝ] E →L[ℂ] E') (C : ℝ) :
    Prop where
  proj : ∀ v, IsStarProjection (B v)
  bound : ∀ v, ‖R v‖ ≤ C
  B_R : ∀ v, B v ∘L R v = 0
  B_B : ∀ v v', B v ∘L B v' = B v' + R v ∘L β (v - v') ∘L B v'
  R_eq : ∀ v v', R v' = B v ∘L R v' + R v ∘L (1 - β (v - v') ∘L R v')

namespace KernelFamily

variable {B : V → E →L[ℂ] E} {R : V → E' →L[ℂ] E} {β : V →L[ℝ] E →L[ℂ] E'} {C : ℝ}

/-- The constant is nonnegative. -/
theorem Calculus.const_nonneg (h : KernelFamily B R β C) (v : V) : 0 ≤ C :=
  (norm_nonneg _).trans (h.bound v)

/-- A projection has norm at most one. -/
theorem Calculus.norm_B_le (h : KernelFamily B R β C) (v : V) : ‖B v‖ ≤ 1 := by
  have key : ‖B v‖ * ‖B v‖ = ‖B v‖ := by
    rw [← CStarRing.norm_star_mul_self (x := B v), (h.proj v).isSelfAdjoint.star_eq,
      (h.proj v).isIdempotentElem.eq]
  nlinarith [norm_nonneg (B v)]

/-- The projections are self-adjoint. -/
theorem Calculus.adjoint_B (h : KernelFamily B R β C) (v : V) :
    ContinuousLinearMap.adjoint (B v) = B v := by
  rw [← ContinuousLinearMap.star_eq_adjoint, (h.proj v).isSelfAdjoint.star_eq]

/-- The difference of two projections. -/
theorem B_sub (h : KernelFamily B R β C) (v v' : V) : B v' - B v =
    R v ∘L β (v' - v) ∘L B v' + ContinuousLinearMap.adjoint (R v' ∘L β (v' - v) ∘L B v) := by
  have first : R v ∘L β (v' - v) ∘L B v' = B v' - B v ∘L B v' := by
    rw [h.B_B v v', ← neg_sub v v', map_neg, ContinuousLinearMap.neg_comp,
      ContinuousLinearMap.comp_neg]
    abel
  have second : R v' ∘L β (v' - v) ∘L B v = B v' ∘L B v - B v := by
    rw [h.B_B v' v]
    abel
  rw [first, second, map_sub, ContinuousLinearMap.adjoint_comp, Calculus.adjoint_B h,
    Calculus.adjoint_B h]
  abel

/-- The norm of a product of three factors, the first bounded by `C`. -/
theorem Calculus.norm_comp3_le {F G : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {S : E' →L[ℂ] G} {T : E →L[ℂ] E'} {Q : F →L[ℂ] E}
    {c d : ℝ} (hc : ‖S‖ ≤ c) (hd : ‖Q‖ ≤ d) : ‖S ∘L T ∘L Q‖ ≤ c * ‖T‖ * d := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  calc ‖S ∘L T ∘L Q‖ ≤ ‖S‖ * (‖T‖ * ‖Q‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ c * (‖T‖ * d) := by gcongr
    _ = c * ‖T‖ * d := by ring

/-- The projections are Lipschitz in the parameter. -/
theorem B_lip (h : KernelFamily B R β C) (v v' : V) : ‖B v' - B v‖ ≤ 2 * C * ‖β (v' - v)‖ := by
  rw [h.B_sub v v']
  refine (norm_add_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  have first := Calculus.norm_comp3_le (T := β (v' - v)) (h.bound v) (Calculus.norm_B_le h v')
  have second := Calculus.norm_comp3_le (T := β (v' - v)) (h.bound v') (Calculus.norm_B_le h v)
  linarith

/-- The difference of two solution operators. -/
theorem Calculus.R_sub (h : KernelFamily B R β C) (v v' : V) :
    R v' - R v = R v ∘L β (v' - v) ∘L R v' - (B v' - B v) ∘L R v' := by
  have key := h.R_eq v v'
  rw [← neg_sub v' v, map_neg, ContinuousLinearMap.neg_comp, sub_neg_eq_add,
    ContinuousLinearMap.comp_add] at key
  have one : R v ∘L (1 : E' →L[ℂ] E') = R v := ContinuousLinearMap.comp_id _
  rw [one] at key
  rw [ContinuousLinearMap.sub_comp, h.B_R v', zero_sub, sub_neg_eq_add]
  nth_rewrite 1 [key]
  abel

/-- The solution operators are Lipschitz in the parameter. -/
theorem Calculus.R_lip (h : KernelFamily B R β C) (v v' : V) :
    ‖R v' - R v‖ ≤ 3 * C ^ 2 * ‖β (v' - v)‖ := by
  rw [Calculus.R_sub h v v']
  refine (norm_sub_le _ _).trans ?_
  have first := Calculus.norm_comp3_le (T := β (v' - v)) (h.bound v) (h.bound v')
  have second : ‖(B v' - B v) ∘L R v'‖ ≤ 2 * C * ‖β (v' - v)‖ * C := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := Calculus.const_nonneg h v
    exact mul_le_mul (h.B_lip v v') (h.bound v') (norm_nonneg _) (by positivity)
  nlinarith

/-- Composition from the left, as a real linear map between spaces of real linear maps. -/
def Calculus.leftComp (F G H : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H] :
    (G →L[ℂ] H) →L[ℝ] (F →L[ℂ] G) →L[ℝ] (F →L[ℂ] H) :=
  (ContinuousLinearMap.restrictScalarsL ℂ (F →L[ℂ] G) (F →L[ℂ] H) ℝ ℝ) ∘L
    ((ContinuousLinearMap.compL ℂ F G H).restrictScalars ℝ)

/-- Composition from the right, as a real linear map between spaces of real linear maps. -/
def Calculus.rightComp (F G H : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H] :
    (F →L[ℂ] G) →L[ℝ] (G →L[ℂ] H) →L[ℝ] (F →L[ℂ] H) :=
  (ContinuousLinearMap.restrictScalarsL ℂ (G →L[ℂ] H) (F →L[ℂ] H) ℝ ℝ) ∘L
    ((ContinuousLinearMap.compL ℂ F G H).flip.restrictScalars ℝ)

/-- Composition from the left and from the right with fixed operators, after `β`. -/
def Calculus.sandwich {F G : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (β : V →L[ℝ] E →L[ℂ] E')
    (S : E' →L[ℂ] G) (Q : F →L[ℂ] E) : V →L[ℝ] F →L[ℂ] G :=
  Calculus.leftComp F E' G S ∘L Calculus.rightComp F E E' Q ∘L β

@[simp] theorem Calculus.sandwich_apply {F G : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (β : V →L[ℝ] E →L[ℂ] E')
    (S : E' →L[ℂ] G) (Q : F →L[ℂ] E) (b : V) :
    Calculus.sandwich β S Q b = S ∘L β b ∘L Q := rfl

/-- The adjoint as a real linear map. -/
def Calculus.adj (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E) := (starL' ℝ : (E →L[ℂ] E) ≃L[ℝ] (E →L[ℂ] E))

@[simp] theorem Calculus.adj_apply (T : E →L[ℂ] E) :
    Calculus.adj E T = ContinuousLinearMap.adjoint T := rfl

/-- The derivative of the projections as a linear map of the direction. -/
def Calculus.derivB (B : V → E →L[ℂ] E) (R : V → E' →L[ℂ] E) (β : V →L[ℝ] E →L[ℂ] E') (v : V) :
    V →L[ℝ] E →L[ℂ] E :=
  Calculus.sandwich β (R v) (B v) + Calculus.adj E ∘L Calculus.sandwich β (R v) (B v)

theorem Calculus.derivB_apply (v b : V) : Calculus.derivB B R β v b =
    R v ∘L β b ∘L B v + ContinuousLinearMap.adjoint (R v ∘L β b ∘L B v) := rfl

/-- The derivative of the solution operators as a linear map of the direction. -/
def Calculus.derivR (B : V → E →L[ℂ] E) (R : V → E' →L[ℂ] E) (β : V →L[ℝ] E →L[ℂ] E') (v : V) :
    V →L[ℝ] E' →L[ℂ] E :=
  Calculus.sandwich β (R v) (R v) -
    Calculus.rightComp E' E E (R v) ∘L Calculus.derivB B R β v

theorem Calculus.derivR_apply (v b : V) : Calculus.derivR B R β v b =
    R v ∘L β b ∘L R v - Calculus.derivB B R β v b ∘L R v := rfl

/-- A map with a quadratic remainder is differentiable. -/
theorem Calculus.hasFDerivAt_of_quadratic {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → W} {f' : V →L[ℝ] W} {v : V} {K : ℝ}
    (hf : ∀ b, ‖f (v + b) - f v - f' b‖ ≤ K * ‖b‖ ^ 2) : HasFDerivAt f f' v := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun b : V => ‖b‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound K (Filter.Eventually.of_forall fun b => ?_)
  simpa using hf b

/-- The remainder of the first order expansion of the projections. -/
theorem Calculus.remainder_B (h : KernelFamily B R β C) (v b : V) :
    ‖B (v + b) - B v - Calculus.derivB B R β v b‖ ≤ 5 * C ^ 2 * ‖β b‖ ^ 2 := by
  have split : B (v + b) - B v - Calculus.derivB B R β v b =
      R v ∘L β b ∘L (B (v + b) - B v) +
        ContinuousLinearMap.adjoint ((R (v + b) - R v) ∘L β b ∘L B v) := by
    have key := h.B_sub v (v + b)
    rw [add_sub_cancel_left] at key
    simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, map_sub]
    rw [key, Calculus.derivB_apply]
    abel
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  have lipB := h.B_lip v (v + b)
  have lipR := Calculus.R_lip h v (v + b)
  rw [add_sub_cancel_left] at lipB lipR
  have first := Calculus.norm_comp3_le (T := β b) (h.bound v) lipB
  have second := Calculus.norm_comp3_le (T := β b) lipR (Calculus.norm_B_le h v)
  calc _ ≤ _ := add_le_add first second
    _ = _ := by ring

/-- The bound of the derivative of the projections. -/
theorem Calculus.norm_derivB_le (h : KernelFamily B R β C) (v b : V) :
    ‖Calculus.derivB B R β v b‖ ≤ 2 * C * ‖β b‖ := by
  rw [Calculus.derivB_apply]
  refine (norm_add_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  have first := Calculus.norm_comp3_le (T := β b) (h.bound v) (Calculus.norm_B_le h v)
  linarith

/-- The remainder of the first order expansion of the solution operators. -/
theorem Calculus.remainder_R (h : KernelFamily B R β C) (v b : V) :
    ‖R (v + b) - R v - Calculus.derivR B R β v b‖ ≤ 14 * C ^ 3 * ‖β b‖ ^ 2 := by
  have split : R (v + b) - R v - Calculus.derivR B R β v b =
      R v ∘L β b ∘L (R (v + b) - R v) -
        (B (v + b) - B v - Calculus.derivB B R β v b) ∘L R (v + b) -
        Calculus.derivB B R β v b ∘L (R (v + b) - R v) := by
    rw [Calculus.derivR_apply]
    nth_rewrite 1 [Calculus.R_sub h v (v + b)]
    rw [add_sub_cancel_left]
    simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
    abel
  rw [split]
  have hC := Calculus.const_nonneg h v
  have lipR := Calculus.R_lip h v (v + b)
  rw [add_sub_cancel_left] at lipR
  have first := Calculus.norm_comp3_le (T := β b) (h.bound v) lipR
  have second : ‖(B (v + b) - B v - Calculus.derivB B R β v b) ∘L R (v + b)‖ ≤
      5 * C ^ 2 * ‖β b‖ ^ 2 * C :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (Calculus.remainder_B h v b) (h.bound _) (norm_nonneg _) (by positivity))
  have third : ‖Calculus.derivB B R β v b ∘L (R (v + b) - R v)‖ ≤
      2 * C * ‖β b‖ * (3 * C ^ 2 * ‖β b‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (Calculus.norm_derivB_le h v b) lipR (norm_nonneg _) (by positivity))
  calc _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ _ := add_le_add (add_le_add first second) third
    _ = _ := by ring

theorem Calculus.norm_sq_le (β : V →L[ℝ] E →L[ℂ] E') (b : V) :
    ‖β b‖ ^ 2 ≤ ‖β‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (β.le_opNorm b) 2

/-- The derivative of the projections, as a statement about `HasFDerivAt`. -/
theorem Calculus.hasFDerivAt_derivB (h : KernelFamily B R β C) (v : V) :
    HasFDerivAt B (Calculus.derivB B R β v) v := by
  refine Calculus.hasFDerivAt_of_quadratic (K := 5 * C ^ 2 * ‖β‖ ^ 2) fun b => ?_
  refine (Calculus.remainder_B h v b).trans ?_
  rw [mul_assoc (5 * C ^ 2)]
  exact mul_le_mul_of_nonneg_left (Calculus.norm_sq_le β b) (by positivity)

/-- The derivative of the solution operators, as a statement about `HasFDerivAt`. -/
theorem Calculus.hasFDerivAt_derivR (h : KernelFamily B R β C) (v : V) :
    HasFDerivAt R (Calculus.derivR B R β v) v := by
  have hC := Calculus.const_nonneg h v
  refine Calculus.hasFDerivAt_of_quadratic (K := 14 * C ^ 3 * ‖β‖ ^ 2) fun b => ?_
  refine (Calculus.remainder_R h v b).trans ?_
  rw [mul_assoc (14 * C ^ 3)]
  exact mul_le_mul_of_nonneg_left (Calculus.norm_sq_le β b) (by positivity)

/-- **The derivative of the projections**: `∂_b B = R β(b) B` plus its adjoint. -/
theorem hasFDerivAt_B (h : KernelFamily B R β C) (v : V) : DifferentiableAt ℝ B v ∧ ∀ b,
    fderiv ℝ B v b = R v ∘L β b ∘L B v + ContinuousLinearMap.adjoint (R v ∘L β b ∘L B v) := by
  have key := Calculus.hasFDerivAt_derivB h v
  refine ⟨key.differentiableAt, fun b => ?_⟩
  rw [key.fderiv, Calculus.derivB_apply]

/-- **The derivative of the solution operators**: `∂_b R = R β(b) R - (∂_b B) R`. -/
theorem hasFDerivAt_R (h : KernelFamily B R β C) (v : V) : DifferentiableAt ℝ R v ∧ ∀ b,
    fderiv ℝ R v b = R v ∘L β b ∘L R v - fderiv ℝ B v b ∘L R v := by
  have key := Calculus.hasFDerivAt_derivR h v
  refine ⟨key.differentiableAt, fun b => ?_⟩
  rw [key.fderiv, (Calculus.hasFDerivAt_derivB h v).fderiv, Calculus.derivR_apply]

/-- Composition from both sides depends smoothly on the two outer factors. -/
theorem Calculus.contDiff_sandwich {F G : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (β : V →L[ℝ] E →L[ℂ] E') {n : WithTop ℕ∞}
    {S : V → E' →L[ℂ] G} {Q : V → F →L[ℂ] E} (hS : ContDiff ℝ n S) (hQ : ContDiff ℝ n Q) :
    ContDiff ℝ n fun v => Calculus.sandwich β (S v) (Q v) := by
  have left : ContDiff ℝ n fun v => Calculus.leftComp F E' G (S v) := by
    have smooth : ContDiff ℝ n (Calculus.leftComp F E' G) := ContinuousLinearMap.contDiff _
    exact smooth.comp hS
  have right : ContDiff ℝ n fun v => Calculus.rightComp F E E' (Q v) := by
    have smooth : ContDiff ℝ n (Calculus.rightComp F E E') := ContinuousLinearMap.contDiff _
    exact smooth.comp hQ
  exact left.clm_comp (right.clm_comp contDiff_const)

theorem Calculus.contDiff_derivB {n : WithTop ℕ∞} (hB : ContDiff ℝ n B) (hR : ContDiff ℝ n R) :
    ContDiff ℝ n (Calculus.derivB B R β) := by
  have key := Calculus.contDiff_sandwich β hR hB
  exact key.add (contDiff_const.clm_comp key)

theorem Calculus.contDiff_derivR {n : WithTop ℕ∞} (hB : ContDiff ℝ n B) (hR : ContDiff ℝ n R) :
    ContDiff ℝ n (Calculus.derivR B R β) := by
  have right : ContDiff ℝ n fun v => Calculus.rightComp E' E E (R v) := by
    have smooth : ContDiff ℝ n (Calculus.rightComp E' E E) := ContinuousLinearMap.contDiff _
    exact smooth.comp hR
  exact (Calculus.contDiff_sandwich β hR hR).sub
    (right.clm_comp (Calculus.contDiff_derivB hB hR))

/-- The projections and the solution operators have continuous derivatives of each order. -/
theorem Calculus.contDiff_nat (h : KernelFamily B R β C) (n : ℕ) :
    ContDiff ℝ n B ∧ ContDiff ℝ n R := by
  have dB : Differentiable ℝ B := fun v => (h.hasFDerivAt_B v).1
  have dR : Differentiable ℝ R := fun v => (h.hasFDerivAt_R v).1
  have eB : fderiv ℝ B = Calculus.derivB B R β :=
    funext fun v => (Calculus.hasFDerivAt_derivB h v).fderiv
  have eR : fderiv ℝ R = Calculus.derivR B R β :=
    funext fun v => (Calculus.hasFDerivAt_derivR h v).fderiv
  induction n with
  | zero => exact ⟨contDiff_zero.2 dB.continuous, contDiff_zero.2 dR.continuous⟩
  | succ n ih =>
    push_cast
    refine ⟨contDiff_succ_iff_fderiv.2 ⟨dB, by simp, ?_⟩,
      contDiff_succ_iff_fderiv.2 ⟨dR, by simp, ?_⟩⟩
    · rw [eB]
      exact Calculus.contDiff_derivB ih.1 ih.2
    · rw [eR]
      exact Calculus.contDiff_derivR ih.1 ih.2

/-- The projections and the solution operators are smooth in the parameter. -/
theorem contDiff (h : KernelFamily B R β C) : ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ R :=
  ⟨contDiff_infty.2 fun n => (Calculus.contDiff_nat h n).1,
    contDiff_infty.2 fun n => (Calculus.contDiff_nat h n).2⟩

end KernelFamily

end LaughlinBerry
