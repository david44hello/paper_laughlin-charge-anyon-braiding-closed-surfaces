-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinGap.Setup

@[expose] public section

/-!
# The fermionic Fock space

The exterior algebra of a finite-dimensional complex Hilbert space `U`, with the inner product in
which wedges of orthonormal vectors have norm one. The annihilator `a u` is contraction by `u`, and
its adjoint is exterior multiplication by `u`.

The inner product is defined by declaring the basis of the exterior algebra that is induced by an
orthonormal basis of `U` to be orthonormal (`FockAux.coreOfBasis`). The inner product of two wedges
is then the Gram determinant, so it does not depend on the orthonormal basis
(`fockCore_inner_eq_sum`).
-/

open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace LaughlinGap

namespace FockAux

open Module Set.powersetCard

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
variable {I : Type*} [LinearOrder I] [Fintype I]

/-- The inner product on the exterior algebra for which the basis induced by an orthonormal basis
of `U` is orthonormal. -/
@[instance_reducible]
def coreOfBasis (b : OrthonormalBasis I ℂ U) : InnerProductSpace.Core ℂ (ExteriorAlgebra ℂ U) where
  inner x y := ∑ s, conj (b.toBasis.ExteriorAlgebra.repr x s) * b.toBasis.ExteriorAlgebra.repr y s
  conj_inner_symm x y := by simp [map_sum, mul_comm]
  re_inner_nonneg x := by
    rw [map_sum]
    refine Finset.sum_nonneg fun s _ => ?_
    rw [← Complex.normSq_eq_conj_mul_self]
    exact Complex.normSq_nonneg _
  add_left x y z := by simp [add_mul, Finset.sum_add_distrib]
  smul_left x y r := by simp [Finset.mul_sum, mul_assoc]
  definite x hx := by
    have h1 : ∑ s, Complex.normSq (b.toBasis.ExteriorAlgebra.repr x s) = 0 := by
      have h2 : ((∑ s, Complex.normSq (b.toBasis.ExteriorAlgebra.repr x s) : ℝ) : ℂ) = 0 := by
        rw [← hx, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun s _ => Complex.normSq_eq_conj_mul_self
      exact_mod_cast h2
    rw [Finset.sum_eq_zero_iff_of_nonneg fun s _ => Complex.normSq_nonneg _] at h1
    refine b.toBasis.ExteriorAlgebra.repr.map_eq_zero_iff.mp (Finsupp.ext fun s => ?_)
    exact Complex.normSq_eq_zero.mp (h1 s (Finset.mem_univ s))

theorem coreOfBasis_inner (b : OrthonormalBasis I ℂ U) (x y : ExteriorAlgebra ℂ U) :
    (coreOfBasis b).inner x y =
      ∑ s, conj (b.toBasis.ExteriorAlgebra.repr x s) * b.toBasis.ExteriorAlgebra.repr y s := rfl

omit [Fintype I] in
/-- Coordinates of a homogeneous element, at a set of the same size. -/
theorem repr_of_card (b : Basis I ℂ U) {n : ℕ} (x : ⋀[ℂ]^n U) (s : Set.powersetCard I n) :
    b.ExteriorAlgebra.repr (x : ExteriorAlgebra ℂ U) s.1 = (b.exteriorPower n).repr x s := by
  obtain ⟨s, rfl⟩ := s
  exact DirectSum.IsInternal.collectedBasis_repr_of_mem _ _ x.2

omit [Fintype I] in
/-- Coordinates of a homogeneous element, at a set of different size. -/
theorem repr_of_card_ne (b : Basis I ℂ U) {n : ℕ} (x : ⋀[ℂ]^n U) (s : Finset I) (hs : n ≠ s.card) :
    b.ExteriorAlgebra.repr (x : ExteriorAlgebra ℂ U) s = 0 :=
  DirectSum.IsInternal.collectedBasis_repr_of_mem_ne _ _ hs x.2

/-- Homogeneous elements of different degrees are orthogonal. -/
theorem coreOfBasis_ne (b : OrthonormalBasis I ℂ U) {n m : ℕ} (hnm : n ≠ m) (x : ⋀[ℂ]^n U)
    (y : ⋀[ℂ]^m U) :
    (coreOfBasis b).inner (x : ExteriorAlgebra ℂ U) (y : ExteriorAlgebra ℂ U) = 0 := by
  rw [coreOfBasis_inner]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : n = s.card
  · rw [repr_of_card_ne b.toBasis y s fun h => hnm (hs.trans h.symm), mul_zero]
  · rw [repr_of_card_ne b.toBasis x s hs, map_zero, zero_mul]

/-- Pairing with a vector of the induced basis gives the conjugate coordinate. -/
theorem coreOfBasis_basis (b : OrthonormalBasis I ℂ U) (x : ExteriorAlgebra ℂ U) (s : Finset I) :
    (coreOfBasis b).inner x (b.toBasis.ExteriorAlgebra s) =
      conj (b.toBasis.ExteriorAlgebra.repr x s) := by
  rw [coreOfBasis_inner, Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    simp [Finsupp.single_eq_of_ne hts]
  · simp

/-- `y ↦ ⟨x, y⟩` as a linear map, for any inner product on the exterior algebra. -/
def innerRight (c : InnerProductSpace.Core ℂ (ExteriorAlgebra ℂ U)) (x : ExteriorAlgebra ℂ U) :
    ExteriorAlgebra ℂ U →ₗ[ℂ] ℂ where
  toFun y := c.inner x y
  map_add' y z := by
    rw [← c.conj_inner_symm x, c.add_left, map_add, c.conj_inner_symm, c.conj_inner_symm]
  map_smul' r y := by
    rw [← c.conj_inner_symm x, c.smul_left, map_mul, c.conj_inner_symm, Complex.conj_conj]
    rfl

theorem innerRight_apply (c : InnerProductSpace.Core ℂ (ExteriorAlgebra ℂ U))
    (x y : ExteriorAlgebra ℂ U) : innerRight c x y = c.inner x y := rfl

/-- The inner product of two wedges is the Gram determinant. -/
theorem coreOfBasis_wedge (b : OrthonormalBasis I ℂ U) (n : ℕ) (e f : Fin n → U) :
    (coreOfBasis b).inner (ExteriorAlgebra.ιMulti ℂ n e) (ExteriorAlgebra.ιMulti ℂ n f) =
      (Matrix.of fun i j => ⟪e i, f j⟫_ℂ).det := by
  have key : (innerRight (coreOfBasis b) (ExteriorAlgebra.ιMulti ℂ n e)).comp (⋀[ℂ]^n U).subtype =
      exteriorPower.pairingDual ℂ U n
        (exteriorPower.ιMulti ℂ n fun i => (innerSL ℂ (e i) : U →ₗ[ℂ] ℂ)) := by
    refine (b.toBasis.exteriorPower n).ext fun s => ?_
    have h1 : (innerRight (coreOfBasis b) (ExteriorAlgebra.ιMulti ℂ n e)).comp (⋀[ℂ]^n U).subtype
        (b.toBasis.exteriorPower n s) =
        conj (b.toBasis.ExteriorAlgebra.repr (ExteriorAlgebra.ιMulti ℂ n e) s.1) := by
      rw [LinearMap.comp_apply, Submodule.subtype_apply, ← ExteriorAlgebra.basis_eq_coe_basis]
      exact coreOfBasis_basis b _ _
    rw [h1, ← exteriorPower.ιMulti_apply_coe, repr_of_card, exteriorPower.basis_repr_apply,
      exteriorPower.ιMultiDual_apply_ιMulti, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      exteriorPower.pairingDual_ιMulti_ιMulti, RingHom.map_det, ← Matrix.det_transpose]
    congr 1
    ext i j
    simp [OrthonormalBasis.repr_apply_apply]
  have h := congrArg (fun L => L (exteriorPower.ιMulti ℂ n f)) key
  simp only [exteriorPower.pairingDual_ιMulti_ιMulti] at h
  rw [← Matrix.det_transpose]
  exact h

/-- Contraction of a product with a vector on the left. -/
theorem contractLeft_ι_mul (d : Dual ℂ U) (v : U) (x : ExteriorAlgebra ℂ U) :
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ U)) d
      (ExteriorAlgebra.ι ℂ v * x : ExteriorAlgebra ℂ U) : ExteriorAlgebra ℂ U) =
      d v • x - ExteriorAlgebra.ι ℂ v *
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ U)) d x : ExteriorAlgebra ℂ U) :=
  CliffordAlgebra.contractLeft_ι_mul d v x

/-- Contraction of a wedge. -/
theorem contractLeft_ιMulti (d : Dual ℂ U) (n : ℕ) (f : Fin (n + 1) → U) :
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ U)) d
      (ExteriorAlgebra.ιMulti ℂ (n + 1) f) : ExteriorAlgebra ℂ U) =
      ∑ j : Fin (n + 1), ((-1) ^ (j : ℕ) * d (f j)) •
        ExteriorAlgebra.ιMulti ℂ n (fun i => f (j.succAbove i)) := by
  induction n with
  | zero =>
    have h1 : (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ U)) d
        (1 : ExteriorAlgebra ℂ U) : ExteriorAlgebra ℂ U) = 0 :=
      CliffordAlgebra.contractLeft_one _ d
    rw [ExteriorAlgebra.ιMulti_succ_apply, contractLeft_ι_mul, ExteriorAlgebra.ιMulti_zero_apply,
      h1]
    simp
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, contractLeft_ι_mul, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    have h0 : (fun i => f ((0 : Fin (n + 2)).succAbove i)) = Matrix.vecTail f := by
      ext i; simp [Matrix.vecTail]
    rw [h0, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ExteriorAlgebra.ιMulti ℂ (n + 1) (fun i => f (j.succ.succAbove i)) =
          ExteriorAlgebra.ι ℂ (f 0) *
            ExteriorAlgebra.ιMulti ℂ n (fun i => Matrix.vecTail f (j.succAbove i)) := by
        rw [ExteriorAlgebra.ιMulti_succ_apply]
        congr 2
        ext i
        simp [Matrix.vecTail]
      rw [h1, mul_smul_comm, ← neg_smul]
      congr 1
      simp [Matrix.vecTail, pow_succ]

/-- Two linear maps on the exterior algebra that agree on wedges are equal. -/
theorem ext_wedge {N : Type*} [AddCommMonoid N] [Module ℂ N] {L L' : ExteriorAlgebra ℂ U →ₗ[ℂ] N}
    (h : ∀ (n : ℕ) (f : Fin n → U),
      L (ExteriorAlgebra.ιMulti ℂ n f) = L' (ExteriorAlgebra.ιMulti ℂ n f)) : L = L' := by
  refine LinearMap.ext_on (ExteriorAlgebra.ιMulti_span ℂ U) ?_
  rintro _ ⟨⟨n, f⟩, rfl⟩
  exact h n f

/-- Two inner products on the exterior algebra that agree on wedges are equal. -/
theorem core_ext {c c' : InnerProductSpace.Core ℂ (ExteriorAlgebra ℂ U)}
    (h : ∀ (n m : ℕ) (e : Fin n → U) (f : Fin m → U),
      c.inner (ExteriorAlgebra.ιMulti ℂ n e) (ExteriorAlgebra.ιMulti ℂ m f) =
        c'.inner (ExteriorAlgebra.ιMulti ℂ n e) (ExteriorAlgebra.ιMulti ℂ m f))
    (x y : ExteriorAlgebra ℂ U) : c.inner x y = c'.inner x y := by
  have h1 : ∀ (n : ℕ) (e : Fin n → U) (z : ExteriorAlgebra ℂ U),
      c.inner (ExteriorAlgebra.ιMulti ℂ n e) z = c'.inner (ExteriorAlgebra.ιMulti ℂ n e) z :=
    fun n e z => LinearMap.congr_fun (f := innerRight c _) (g := innerRight c' _)
      (ext_wedge fun m f => h n m e f) z
  refine LinearMap.congr_fun (f := innerRight c x) (g := innerRight c' x)
    (ext_wedge fun m f => ?_) y
  rw [innerRight_apply, innerRight_apply, ← c.conj_inner_symm, ← c'.conj_inner_symm, h1]

/-- Exterior multiplication by `v` is adjoint to contraction by `v`, on wedges. -/
theorem coreOfBasis_ι_mul_wedge (b : OrthonormalBasis I ℂ U) (v : U) (n m : ℕ) (e : Fin n → U)
    (f : Fin m → U) :
    (coreOfBasis b).inner (ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ιMulti ℂ n e)
        (ExteriorAlgebra.ιMulti ℂ m f) =
      (coreOfBasis b).inner (ExteriorAlgebra.ιMulti ℂ n e)
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ U)) (innerSL ℂ v : U →ₗ[ℂ] ℂ)
          (ExteriorAlgebra.ιMulti ℂ m f)) := by
  have hcons : ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ιMulti ℂ n e =
      ExteriorAlgebra.ιMulti ℂ (n + 1) (Fin.cons v e : Fin (n + 1) → U) := by
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    congr 2
  have hne : ∀ {k l : ℕ} (_ : k ≠ l) (g : Fin k → U) (g' : Fin l → U),
      (coreOfBasis b).inner (ExteriorAlgebra.ιMulti ℂ k g) (ExteriorAlgebra.ιMulti ℂ l g') = 0 :=
    fun hkl g g' => coreOfBasis_ne b hkl (exteriorPower.ιMulti ℂ _ g) (exteriorPower.ιMulti ℂ _ g')
  rw [hcons]
  cases m with
  | zero =>
    have h1 : (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ U))
        (innerSL ℂ v : U →ₗ[ℂ] ℂ) (1 : ExteriorAlgebra ℂ U) : ExteriorAlgebra ℂ U) = 0 :=
      CliffordAlgebra.contractLeft_one _ _
    rw [hne (Nat.succ_ne_zero n), ExteriorAlgebra.ιMulti_zero_apply f, h1]
    exact (map_zero (innerRight (coreOfBasis b) _)).symm
  | succ m =>
    rw [contractLeft_ιMulti, ← innerRight_apply (coreOfBasis b) (ExteriorAlgebra.ιMulti ℂ n e),
      map_sum]
    simp only [map_smul, innerRight_apply, smul_eq_mul]
    by_cases hnm : n = m
    · subst hnm
      rw [coreOfBasis_wedge, Matrix.det_succ_row_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [coreOfBasis_wedge]
      rfl
    · rw [hne fun h => hnm (Nat.succ_injective h)]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [hne hnm, mul_zero]

/-- Exterior multiplication by `v` is adjoint to contraction by `v`. -/
theorem coreOfBasis_ι_mul (b : OrthonormalBasis I ℂ U) (v : U) (x y : ExteriorAlgebra ℂ U) :
    (coreOfBasis b).inner (ExteriorAlgebra.ι ℂ v * x) y =
      (coreOfBasis b).inner x
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ U)) (innerSL ℂ v : U →ₗ[ℂ] ℂ)
          y) := by
  set c := coreOfBasis b
  let A : ExteriorAlgebra ℂ U →ₗ[ℂ] ExteriorAlgebra ℂ U :=
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ U)) (innerSL ℂ v : U →ₗ[ℂ] ℂ)
  have h1 : ∀ (m : ℕ) (f : Fin m → U) (z : ExteriorAlgebra ℂ U),
      c.inner (ExteriorAlgebra.ιMulti ℂ m f) (ExteriorAlgebra.ι ℂ v * z) =
        c.inner (A (ExteriorAlgebra.ιMulti ℂ m f)) z := fun m f z =>
    LinearMap.congr_fun
      (f := (innerRight c (ExteriorAlgebra.ιMulti ℂ m f)).comp
        (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v)))
      (g := innerRight c (A (ExteriorAlgebra.ιMulti ℂ m f)))
      (ext_wedge fun n e => by
        change c.inner _ (ExteriorAlgebra.ι ℂ v * _) = c.inner _ _
        rw [← c.conj_inner_symm, ← c.conj_inner_symm (A _)]
        exact congrArg _ (coreOfBasis_ι_mul_wedge b v n m e f)) z
  refine LinearMap.congr_fun (f := innerRight c (ExteriorAlgebra.ι ℂ v * x))
    (g := (innerRight c x).comp A) (ext_wedge fun m f => ?_) y
  change c.inner _ _ = c.inner _ (A _)
  rw [← c.conj_inner_symm, ← c.conj_inner_symm x, h1]

end FockAux

variable (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]

/-- The inner product on the exterior algebra. -/
@[instance_reducible]
def fockCore : InnerProductSpace.Core ℂ (ExteriorAlgebra ℂ U) :=
  FockAux.coreOfBasis (stdOrthonormalBasis ℂ U)

/-- The inner product of two wedges of the same degree is the Gram determinant. -/
theorem fockCore_wedge (n : ℕ) (e f : Fin n → U) :
    (fockCore U).inner (ExteriorAlgebra.ιMulti ℂ n e) (ExteriorAlgebra.ιMulti ℂ n f) =
      (Matrix.of fun i j => ⟪e i, f j⟫_ℂ).det :=
  FockAux.coreOfBasis_wedge _ n e f

/-- Wedges of different degrees are orthogonal. -/
theorem fockCore_wedge_ne {n m : ℕ} (hnm : n ≠ m) (e : Fin n → U) (f : Fin m → U) :
    (fockCore U).inner (ExteriorAlgebra.ιMulti ℂ n e) (ExteriorAlgebra.ιMulti ℂ m f) = 0 :=
  FockAux.coreOfBasis_ne _ hnm (exteriorPower.ιMulti ℂ n e) (exteriorPower.ιMulti ℂ m f)

variable {U} in
/-- The Gram determinants characterize the inner product. -/
theorem fockCore_unique (c : InnerProductSpace.Core ℂ (ExteriorAlgebra ℂ U))
    (h : ∀ (n : ℕ) (e f : Fin n → U),
      c.inner (ExteriorAlgebra.ιMulti ℂ n e) (ExteriorAlgebra.ιMulti ℂ n f) =
        (Matrix.of fun i j => ⟪e i, f j⟫_ℂ).det)
    (h0 : ∀ (n m : ℕ), n ≠ m → ∀ (e : Fin n → U) (f : Fin m → U),
      c.inner (ExteriorAlgebra.ιMulti ℂ n e) (ExteriorAlgebra.ιMulti ℂ m f) = 0)
    (x y : ExteriorAlgebra ℂ U) : c.inner x y = (fockCore U).inner x y := by
  refine FockAux.core_ext (fun n m e f => ?_) x y
  by_cases hnm : n = m
  · subst hnm
    rw [h, fockCore_wedge]
  · rw [h0 n m hnm, fockCore_wedge_ne U hnm]

variable {U} in
/-- The basis of the exterior algebra induced by any orthonormal basis of `U` is orthonormal. -/
theorem fockCore_inner_eq_sum {I : Type*} [LinearOrder I] [Fintype I] (b : OrthonormalBasis I ℂ U)
    (x y : ExteriorAlgebra ℂ U) :
    (fockCore U).inner x y =
      ∑ s, conj (b.toBasis.ExteriorAlgebra.repr x s) * b.toBasis.ExteriorAlgebra.repr y s :=
  (fockCore_unique (FockAux.coreOfBasis b) (FockAux.coreOfBasis_wedge b)
    (fun _ _ hnm e f => FockAux.coreOfBasis_ne b hnm (exteriorPower.ιMulti ℂ _ e)
      (exteriorPower.ιMulti ℂ _ f)) x y).symm

/-- The Fock space of `U`. -/
def FockSpace : Type := ExteriorAlgebra ℂ U

instance : NormedAddCommGroup (FockSpace U) := (fockCore U).toNormedAddCommGroup

instance : InnerProductSpace ℂ (FockSpace U) := InnerProductSpace.ofCore (fockCore U).toCore

instance : FiniteDimensional ℂ (FockSpace U) :=
  Module.Finite.of_basis (stdOrthonormalBasis ℂ U).toBasis.ExteriorAlgebra

instance : CompleteSpace (FockSpace U) := FiniteDimensional.complete ℂ _

theorem FockSpace.inner_def (φ ψ : FockSpace U) : ⟪φ, ψ⟫_ℂ = (fockCore U).inner φ ψ := rfl

variable {U} in
/-- Contraction by `u` as an operator on the Fock space. -/
def FockSpace.contract (u : U) : FockSpace U →L[ℂ] FockSpace U :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ U))
        (innerSL ℂ u : U →ₗ[ℂ] ℂ) (ψ : ExteriorAlgebra ℂ U)
      map_add' := fun φ ψ => map_add (CliffordAlgebra.contractLeft
        (Q := (0 : QuadraticForm ℂ U)) (innerSL ℂ u : U →ₗ[ℂ] ℂ)) φ ψ
      map_smul' := fun r ψ => map_smul (CliffordAlgebra.contractLeft
        (Q := (0 : QuadraticForm ℂ U)) (innerSL ℂ u : U →ₗ[ℂ] ℂ)) r ψ }

variable {U} in
theorem FockSpace.contract_apply (u : U) (ψ : FockSpace U) :
    FockSpace.contract u ψ = CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ U))
      (innerSL ℂ u : U →ₗ[ℂ] ℂ) (ψ : ExteriorAlgebra ℂ U) := rfl

variable {U} in
/-- Exterior multiplication by `u` on the Fock space. -/
def FockSpace.wedge (u : U) (ψ : FockSpace U) : FockSpace U :=
  let φ : ExteriorAlgebra ℂ U := ψ
  (ExteriorAlgebra.ι ℂ u * φ : ExteriorAlgebra ℂ U)

variable {U} in
/-- The adjoint of contraction by `u` is exterior multiplication by `u`. -/
theorem FockSpace.adjoint_contract (u : U) (ψ : FockSpace U) :
    ContinuousLinearMap.adjoint (FockSpace.contract u) ψ = FockSpace.wedge u ψ := by
  refine ext_inner_right ℂ fun φ => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (FockAux.coreOfBasis_ι_mul (stdOrthonormalBasis ℂ U) u ψ φ).symm

/-- The annihilators, with their anticommutation relations. -/
def fockCAR : CAR U (FockSpace U) where
  a :=
    { toFun := FockSpace.contract
      map_add' := fun u v => by
        ext ψ
        have h : ((innerSL ℂ (u + v) : U →L[ℂ] ℂ) : U →ₗ[ℂ] ℂ) =
            (innerSL ℂ u : U →ₗ[ℂ] ℂ) + (innerSL ℂ v : U →ₗ[ℂ] ℂ) := by
          ext w; simp
        change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ U)) _ _ = _
        rw [h, map_add]
        rfl
      map_smul' := fun r u => by
        ext ψ
        have h : ((innerSL ℂ (r • u) : U →L[ℂ] ℂ) : U →ₗ[ℂ] ℂ) =
            conj r • (innerSL ℂ u : U →ₗ[ℂ] ℂ) := by
          ext w; simp
        change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ U)) _ _ = _
        rw [h, map_smul]
        rfl }
  anti u v := by
    ext ψ
    have h := CliffordAlgebra.contractLeft_comm (Q := (0 : QuadraticForm ℂ U))
      (innerSL ℂ u : U →ₗ[ℂ] ℂ) (innerSL ℂ v : U →ₗ[ℂ] ℂ) (ψ : ExteriorAlgebra ℂ U)
    exact eq_neg_iff_add_eq_zero.mp h
  car u v := by
    ext ψ
    change FockSpace.contract u (ContinuousLinearMap.adjoint (FockSpace.contract v) ψ) +
      ContinuousLinearMap.adjoint (FockSpace.contract v) (FockSpace.contract u ψ) = ⟪u, v⟫_ℂ • ψ
    rw [FockSpace.adjoint_contract, FockSpace.adjoint_contract]
    have h := FockAux.contractLeft_ι_mul (innerSL ℂ u : U →ₗ[ℂ] ℂ) v (ψ : ExteriorAlgebra ℂ U)
    exact eq_sub_iff_add_eq.mp h

/-- The annihilator of `u` is contraction by `u`. -/
theorem fockCAR_a (u : U) (ψ : FockSpace U) :
    (fockCAR U).a u ψ = CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ U))
      (innerSL ℂ u : U →ₗ[ℂ] ℂ) (ψ : ExteriorAlgebra ℂ U) := rfl

/-- Its adjoint is exterior multiplication by `u`. -/
theorem fockCAR_adjoint (u : U) (ψ : FockSpace U) :
    ContinuousLinearMap.adjoint ((fockCAR U).a u) ψ = FockSpace.wedge u ψ :=
  FockSpace.adjoint_contract u ψ

end LaughlinGap
