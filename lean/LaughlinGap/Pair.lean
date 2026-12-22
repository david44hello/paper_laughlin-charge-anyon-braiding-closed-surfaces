-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinGap.Fock
public import LaughlinDefs

@[expose] public section

/-!
# The Hamiltonian of a pair map

For an alternating bilinear map `T : U × U → V`, that is, a linear map from `⋀² U` to `V`, the pair
annihilator of `w ∈ V` is `b (T* w)`, and the Hamiltonian is the positive linear lift of `T* T` to the
Fock space.
-/

open scoped ComplexConjugate InnerProductSpace
open MeasureTheory Complex Finset

noncomputable section

namespace LaughlinGap

variable {U V F : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

namespace PairAux

variable {M : Type} [AddCommGroup M] [Module ℂ M]

omit [FiniteDimensional ℂ U] in
/-- A conjugate linear map is recovered from its values on an orthonormal basis. -/
theorem sum_inner_smul {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℂ U) (A : U →ₗ⋆[ℂ] M)
    (g : U) : ∑ k, ⟪g, e k⟫_ℂ • A (e k) = A g := by
  conv_rhs => rw [← e.sum_repr' g]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.map_smulₛₗ, inner_conj_symm]

/-- The contraction of a linear functional with a conjugate linear map is basis independent. -/
theorem sum_smul_basis {κ κ' : Type} [Fintype κ] [Fintype κ'] (e : OrthonormalBasis κ ℂ U)
    (e' : OrthonormalBasis κ' ℂ U) (G : U →ₗ[ℂ] ℂ) (A : U →ₗ⋆[ℂ] M) :
    ∑ k, G (e k) • A (e k) = ∑ k, G (e' k) • A (e' k) := by
  have hG : ∀ s, G s = ⟪(InnerProductSpace.toDual ℂ U).symm (LinearMap.toContinuousLinearMap G),
      s⟫_ℂ := fun s => by
    rw [InnerProductSpace.toDual_symm_apply]; rfl
  simp only [hG]
  rw [sum_inner_smul, sum_inner_smul]

omit [FiniteDimensional ℂ V] in
/-- Expansion of a form, linear in the first and conjugate linear in the second argument, in an
orthonormal basis. -/
theorem form_expand {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℂ V)
    (β : V →ₗ[ℂ] V →ₗ⋆[ℂ] M) (s t : V) :
    β s t = ∑ j, ∑ k, (⟪t, e k⟫_ℂ * ⟪e j, s⟫_ℂ) • β (e j) (e k) := by
  conv_lhs => rw [← e.sum_repr' s]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, ← sum_inner_smul e (β (e j)) t, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, mul_comm]

omit [FiniteDimensional ℂ V] in
/-- The trace of such a form is basis independent. -/
theorem trace_basis {κ κ' : Type} [Fintype κ] [Fintype κ'] (e : OrthonormalBasis κ ℂ V)
    (e' : OrthonormalBasis κ' ℂ V) (β : V →ₗ[ℂ] V →ₗ⋆[ℂ] M) :
    ∑ m, β (e m) (e m) = ∑ m, β (e' m) (e' m) := by
  have h0 : ∀ s t, β s t = ∑ j, ⟪e' j, s⟫_ℂ • β (e' j) t := fun s t => by
    conv_lhs => rw [← e'.sum_repr' s]
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, LinearMap.smul_apply]
  have h1 : ∀ m, β (e m) (e m) = ∑ j, ⟪e' j, e m⟫_ℂ • β (e' j) (e m) := fun m => h0 _ _
  rw [Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => sum_inner_smul e (β (e' j)) (e' j)

/-- Double contraction of a bilinear form with the product of two annihilators, in one basis. -/
def contr (C : CAR U F) {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℂ U)
    (G : U →ₗ[ℂ] U →ₗ[ℂ] ℂ) : F →L[ℂ] F :=
  ∑ k, ∑ l, G (e k) (e l) • (C.a (e l) * C.a (e k))

/-- right multiplication by a fixed operator, after `a` -/
def aMulR (C : CAR U F) (Q : F →L[ℂ] F) : U →ₗ⋆[ℂ] (F →L[ℂ] F) where
  toFun s := C.a s * Q
  map_add' s t := by rw [map_add, add_mul]
  map_smul' z s := by rw [LinearMap.map_smulₛₗ, smul_mul_assoc]

/-- left multiplication by a fixed operator, after `a` -/
def aMulL (C : CAR U F) (Q : F →L[ℂ] F) : U →ₗ⋆[ℂ] (F →L[ℂ] F) where
  toFun s := Q * C.a s
  map_add' s t := by rw [map_add, mul_add]
  map_smul' z s := by rw [LinearMap.map_smulₛₗ, mul_smul_comm]

theorem contr_basis (C : CAR U F) {κ κ' : Type} [Fintype κ] [Fintype κ']
    (e : OrthonormalBasis κ ℂ U) (e' : OrthonormalBasis κ' ℂ U) (G : U →ₗ[ℂ] U →ₗ[ℂ] ℂ) :
    contr C e G = contr C e' G := by
  unfold contr
  have h1 : ∀ k, ∑ l, G (e k) (e l) • (C.a (e l) * C.a (e k)) =
      ∑ l, G (e k) (e' l) • (C.a (e' l) * C.a (e k)) := fun k =>
    sum_smul_basis e e' (G (e k)) (aMulR C (C.a (e k)))
  have h2 : ∀ l, ∑ k, G (e k) (e' l) • (C.a (e' l) * C.a (e k)) =
      ∑ k, G (e' k) (e' l) • (C.a (e' l) * C.a (e' k)) := fun l =>
    sum_smul_basis e e' (G.flip (e' l)) (aMulL C (C.a (e' l)))
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm,
    Finset.sum_congr rfl fun l _ => h2 l, Finset.sum_comm]

omit [FiniteDimensional ℂ U] in
/-- The contraction of a product of two functionals. -/
theorem contr_inner (C : CAR U F) {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℂ U) (g g' : U) :
    ∑ k, ∑ l, (⟪g, e k⟫_ℂ * ⟪g', e l⟫_ℂ) • (C.a (e l) * C.a (e k)) = C.a g' * C.a g := by
  have h1 : ∀ k, ∑ l, (⟪g, e k⟫_ℂ * ⟪g', e l⟫_ℂ) • (C.a (e l) * C.a (e k)) =
      ⟪g, e k⟫_ℂ • (C.a g' * C.a (e k)) := fun k => by
    have h := sum_inner_smul e (aMulR C (C.a (e k))) g'
    simp only [mul_smul, ← Finset.smul_sum]
    exact congrArg _ h
  rw [Finset.sum_congr rfl fun k _ => h1 k]
  exact sum_inner_smul e (aMulL C (C.a g')) g

/-- the bilinear form `½ ⟪w, T s t⟫` -/
def halfForm (T : U →ₗ[ℂ] U →ₗ[ℂ] V) (w : V) : U →ₗ[ℂ] U →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun s t => (1 / 2 : ℂ) * ⟪w, T s t⟫_ℂ)
    (fun s s' t => by rw [map_add, LinearMap.add_apply, inner_add_right, mul_add])
    (fun z s t => by rw [map_smul, LinearMap.smul_apply, inner_smul_right, smul_eq_mul]; ring)
    (fun s t t' => by rw [map_add, inner_add_right, mul_add])
    (fun z s t => by rw [map_smul, inner_smul_right, smul_eq_mul]; ring)

end PairAux

open PairAux

/-- The pair annihilator does not depend on the basis. -/
theorem pairAnn_eq (C : CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V) (w : V) {κ : Type} [Fintype κ]
    (e : OrthonormalBasis κ ℂ U) :
    pairAnn C T w = ∑ k, ∑ l, ((1 / 2 : ℂ) * ⟪w, T (e k) (e l)⟫_ℂ) • (C.a (e l) * C.a (e k)) :=
  contr_basis C (stdOrthonormalBasis ℂ U) e (halfForm T w)

omit [FiniteDimensional ℂ V] in
theorem pairAnn_add (C : CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V) (w w' : V) :
    pairAnn C T (w + w') = pairAnn C T w + pairAnn C T w' := by
  simp only [pairAnn, inner_add_left, mul_add, add_smul, Finset.sum_add_distrib]

omit [FiniteDimensional ℂ V] in
theorem pairAnn_smul (C : CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V) (z : ℂ) (w : V) :
    pairAnn C T (z • w) = conj z • pairAnn C T w := by
  simp only [pairAnn, inner_smul_left, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  ring

/-- The form `(s, t) ↦ b(T* s)* b(T* t)`, linear in `s` and conjugate linear in `t`. -/
def pairForm (C : CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V) : V →ₗ[ℂ] V →ₗ⋆[ℂ] (F →L[ℂ] F) :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun s t => ContinuousLinearMap.adjoint (pairAnn C T s) * pairAnn C T t)
    (fun s s' t => by rw [pairAnn_add, map_add, add_mul])
    (fun z s t => by
      rw [pairAnn_smul, LinearIsometryEquiv.map_smulₛₗ, Complex.conj_conj, smul_mul_assoc]; rfl)
    (fun s t t' => by rw [pairAnn_add, mul_add])
    (fun z s t => by rw [pairAnn_smul, mul_smul_comm])

/-- The Hamiltonian does not depend on the basis. -/
theorem hamiltonian_eq (C : CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V) {κ : Type} [Fintype κ]
    (v : OrthonormalBasis κ ℂ V) :
    hamiltonian C T = ∑ m, ContinuousLinearMap.adjoint (pairAnn C T (v m)) * pairAnn C T (v m) :=
  trace_basis (stdOrthonormalBasis ℂ V) v (pairForm C T)

/-- The pair annihilator as a conjugate linear map. -/
def pairAnnL (C : CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V) : V →ₗ⋆[ℂ] (F →L[ℂ] F) where
  toFun := pairAnn C T
  map_add' := pairAnn_add C T
  map_smul' := pairAnn_smul C T

/-- The Hamiltonian as an integral over a resolution of the identity. -/
theorem hamiltonian_eq_integral (C : CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V) {X : Type}
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (v : X → V) (hv : StronglyMeasurable v)
    (hb : ∃ K, ∀ x, ‖v x‖ ≤ K)
    (hres : ∀ w w', 2 * ∫ x, ⟪w, v x⟫_ℂ * ⟪v x, w'⟫_ℂ ∂μ = ⟪w, w'⟫_ℂ) :
    hamiltonian C T =
      (2 : ℂ) • ∫ x, ContinuousLinearMap.adjoint (pairAnn C T (v x)) * pairAnn C T (v x) ∂μ := by
  classical
  obtain ⟨K, hK⟩ := hb
  set e := stdOrthonormalBasis ℂ V with he
  have hint : ∀ j k, Integrable (fun x => ⟪v x, e k⟫_ℂ * ⟪e j, v x⟫_ℂ) μ := fun j k => by
    refine Integrable.of_bound
      ((hv.inner stronglyMeasurable_const).mul (stronglyMeasurable_const.inner hv)).aestronglyMeasurable
      (K * K) (Filter.Eventually.of_forall fun x => ?_)
    have h1 : ‖⟪v x, e k⟫_ℂ‖ ≤ K := (norm_inner_le_norm _ _).trans (by
      rw [e.norm_eq_one, mul_one]; exact hK x)
    have h2 : ‖⟪e j, v x⟫_ℂ‖ ≤ K := (norm_inner_le_norm _ _).trans (by
      rw [e.norm_eq_one, one_mul]; exact hK x)
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  have hval : ∀ j k, (2 : ℂ) * ∫ x, ⟪v x, e k⟫_ℂ * ⟪e j, v x⟫_ℂ ∂μ = if j = k then 1 else 0 :=
    fun j k => by
      rw [← orthonormal_iff_ite.mp e.orthonormal j k, ← hres (e j) (e k)]
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have hexp : ∀ x, ContinuousLinearMap.adjoint (pairAnn C T (v x)) * pairAnn C T (v x) =
      ∑ j, ∑ k, (⟪v x, e k⟫_ℂ * ⟪e j, v x⟫_ℂ) • pairForm C T (e j) (e k) := fun x =>
    form_expand e (pairForm C T) (v x) (v x)
  simp only [hexp]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (hint j k).smul_const _,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => (hint j k).smul_const _, Finset.smul_sum]
  have hk : ∀ k, (2 : ℂ) • ∫ x, (⟪v x, e k⟫_ℂ * ⟪e j, v x⟫_ℂ) • pairForm C T (e j) (e k) ∂μ =
      if j = k then pairForm C T (e j) (e k) else 0 := fun k => by
    rw [integral_smul_const, smul_smul, hval j k, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j)]
  rfl

/-- The pair annihilator of a jet of level `p`, from the Taylor coefficients of a Wronskian. -/
theorem pairAnn_jet (C : CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V) (u : ℕ → U) (p : ℕ) (w : V)
    (h : ∀ s t, ⟪w, T s t⟫_ℂ = ∑ i ∈ range (p + 2), if i < p + 1 - i then
      ((pairCoeff p i (p + 1 - i) : ℝ) : ℂ) *
        (⟪u i, s⟫_ℂ * ⟪u (p + 1 - i), t⟫_ℂ - ⟪u (p + 1 - i), s⟫_ℂ * ⟪u i, t⟫_ℂ) else 0) :
    pairAnn C T w = ∑ i ∈ range (p + 2), if i < p + 1 - i then
      ((pairCoeff p i (p + 1 - i) : ℝ) : ℂ) • (C.a (u (p + 1 - i)) * C.a (u i)) else 0 := by
  set e := stdOrthonormalBasis ℂ U with he
  -- one antisymmetric term
  have hterm : ∀ (r : ℂ) (g g' : U), ∑ k, ∑ l,
      ((1 / 2 : ℂ) * (r * (⟪g, e k⟫_ℂ * ⟪g', e l⟫_ℂ - ⟪g', e k⟫_ℂ * ⟪g, e l⟫_ℂ))) •
        (C.a (e l) * C.a (e k)) = r • (C.a g' * C.a g) := fun r g g' => by
    have h1 : ∀ k l, ((1 / 2 : ℂ) * (r * (⟪g, e k⟫_ℂ * ⟪g', e l⟫_ℂ - ⟪g', e k⟫_ℂ * ⟪g, e l⟫_ℂ))) •
        (C.a (e l) * C.a (e k)) =
        ((1 / 2 : ℂ) * r) • ((⟪g, e k⟫_ℂ * ⟪g', e l⟫_ℂ) • (C.a (e l) * C.a (e k))) -
        ((1 / 2 : ℂ) * r) • ((⟪g', e k⟫_ℂ * ⟪g, e l⟫_ℂ) • (C.a (e l) * C.a (e k))) := fun k l => by
      rw [smul_smul, smul_smul, ← sub_smul]
      congr 1
      ring
    simp only [h1, Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [contr_inner C e g g', contr_inner C e g' g, eq_neg_of_add_eq_zero_left (C.anti g g'),
      smul_neg, sub_neg_eq_add, ← add_smul]
    congr 1
    ring
  have hsum : pairAnn C T w = ∑ i ∈ range (p + 2), ∑ k, ∑ l,
      ((1 / 2 : ℂ) * (if i < p + 1 - i then ((pairCoeff p i (p + 1 - i) : ℝ) : ℂ) *
        (⟪u i, e k⟫_ℂ * ⟪u (p + 1 - i), e l⟫_ℂ - ⟪u (p + 1 - i), e k⟫_ℂ * ⟪u i, e l⟫_ℂ) else 0)) •
        (C.a (e l) * C.a (e k)) := by
    unfold pairAnn
    simp only [h, Finset.mul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [← he]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => Finset.sum_comm) Finset.sum_comm
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i < p + 1 - i
  · simp only [ite_eq_left hi]
    exact hterm _ _ _
  · simp only [ite_eq_right hi, mul_zero, zero_smul, Finset.sum_const_zero]

end LaughlinGap
