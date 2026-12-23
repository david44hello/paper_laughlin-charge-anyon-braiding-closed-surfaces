-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.PinsForms
public import LaughlinBerry.FockAlg
public import LaughlinBerry.Spectral
public import LaughlinBerry.TestVec

@[expose] public section

/-!
# The gap in the Fock space over all sections

The gap of the pinned Hamiltonian was proved on the exterior algebra of the lowest level. It holds in
every representation of the relations, in particular in the Fock space over all square-integrable
sections. There the operator `H_B + dΓ(Π_D) - dΓ(B)` has the ground energy `-N` in the sector of `N`
particles, and the ground space is the common zero space of the interaction and the pin penalty.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface LaughlinGap

noncomputable section

namespace LaughlinBerry

/-- The restriction of a representation to a subspace, along an isometry. -/
def compCAR {U E F : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (c : CAR E F) (ι : U →ₗᵢ[ℂ] E) : CAR U F where
  a := c.a.comp (ι.toLinearMap)
  anti u v := c.anti _ _
  car u v := by
    have h := c.car (ι u) (ι v)
    rw [ι.inner_map_map] at h
    exact h

/-! ### Representations on vectors that all annihilators kill -/

namespace Transfer

open ContinuousLinearMap (adjoint)

section Vacua

variable {U F : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (c : CAR U F)

/-- The creators as a linear map. -/
def crL : U →ₗ[ℂ] (F →L[ℂ] F) where
  toFun u := adjoint (c.a u)
  map_add' u v := by rw [map_add, map_add]
  map_smul' z u := by
    rw [LinearMap.map_smulₛₗ, LinearIsometryEquiv.map_smulₛₗ, RingHom.id_apply, Complex.conj_conj]

theorem a_sq (u : U) : c.a u * c.a u = 0 := by
  have h := c.anti u u
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

theorem crL_sq (u : U) : crL c u * crL c u = 0 := by
  have h := congrArg star (a_sq c u)
  rw [star_mul, star_zero] at h
  exact h

/-- Products of creators, as a representation of the exterior algebra. -/
def creat : ExteriorAlgebra ℂ U →ₐ[ℂ] (F →L[ℂ] F) :=
  ExteriorAlgebra.lift ℂ ⟨crL c, crL_sq c⟩

theorem creat_ι (u : U) : creat c (ExteriorAlgebra.ι ℂ u) = adjoint (c.a u) :=
  ExteriorAlgebra.lift_ι_apply ℂ (crL c) (crL_sq c) u

/-- The vectors that all annihilators kill. -/
def vacS : Submodule ℂ F := ⨅ u, LinearMap.ker (c.a u : F →ₗ[ℂ] F)

theorem mem_vacS {φ : F} : φ ∈ vacS c ↔ ∀ u, c.a u φ = 0 := by
  simp [vacS, Submodule.mem_iInf]

theorem a_cr_apply (u v : U) (ψ : F) :
    c.a u (adjoint (c.a v) ψ) = ⟪u, v⟫_ℂ • ψ - adjoint (c.a v) (c.a u ψ) := by
  have h := congrArg (fun A : F →L[ℂ] F => A ψ) (c.car u v)
  exact eq_sub_of_add_eq h

theorem a_anti_apply (u v : U) (ψ : F) : c.a u (c.a v ψ) = -c.a v (c.a u ψ) := by
  have h := congrArg (fun A : F →L[ℂ] F => A ψ) (c.anti u v)
  exact eq_neg_of_add_eq_zero_left h

variable [FiniteDimensional ℂ U]

/-- The vector `u₁ ∧ ... ∧ uₙ` goes to `a(u₁)* ... a(uₙ)* φ`. -/
def J (φ : F) (x : FockSpace U) : F := creat c (show ExteriorAlgebra ℂ U from x) φ

omit [FiniteDimensional ℂ U] in
theorem J_wedge (φ : F) (u : U) (x : FockSpace U) :
    J c φ (FockSpace.wedge u x) = adjoint (c.a u) (J c φ x) := by
  change creat c (ExteriorAlgebra.ι ℂ u * (show ExteriorAlgebra ℂ U from x)) φ = _
  rw [map_mul, creat_ι]
  rfl

theorem J_add (φ : F) (x y : FockSpace U) : J c φ (x + y) = J c φ x + J c φ y := by
  change creat c ((show ExteriorAlgebra ℂ U from x) + (show ExteriorAlgebra ℂ U from y)) φ = _
  rw [map_add]
  rfl

theorem J_smul (φ : F) (z : ℂ) (x : FockSpace U) : J c φ (z • x) = z • J c φ x := by
  change creat c (z • (show ExteriorAlgebra ℂ U from x)) φ = _
  rw [map_smul]
  rfl

/-- The map as a linear map. -/
def JL (φ : F) : FockSpace U →ₗ[ℂ] F where
  toFun := J c φ
  map_add' := J_add c φ
  map_smul' := J_smul c φ

/-- The vacuum of the exterior algebra. -/
def one : FockSpace U := (1 : ExteriorAlgebra ℂ U)

omit [FiniteDimensional ℂ U] in
theorem J_one (φ : F) : J c φ (one (U := U)) = φ := by
  change creat c 1 φ = φ
  rw [map_one]
  rfl

omit [CompleteSpace F] [NormedAddCommGroup F] [InnerProductSpace ℂ F] in
/-- Induction over products from the left. -/
theorem fock_induction {P : FockSpace U → Prop} (h1 : ∀ r : ℂ, P (r • one))
    (h2 : ∀ x y, P x → P y → P (x + y)) (h3 : ∀ x u, P x → P (FockSpace.wedge u x))
    (x : FockSpace U) : P x := by
  refine CliffordAlgebra.left_induction (Q := (0 : QuadraticForm ℂ U)) (P := P) (fun r => ?_)
    (fun x y hx hy => h2 x y hx hy) (fun x u hx => h3 x u hx) x
  have h := h1 r
  have h4 : algebraMap ℂ (ExteriorAlgebra ℂ U) r = r • (1 : ExteriorAlgebra ℂ U) :=
    Algebra.algebraMap_eq_smul_one r
  change P (algebraMap ℂ (ExteriorAlgebra ℂ U) r)
  rw [h4]
  exact h

omit [CompleteSpace F] [NormedAddCommGroup F] [InnerProductSpace ℂ F] in
theorem contract_one (u : U) : FockSpace.contract u (one (U := U)) = 0 :=
  CliffordAlgebra.contractLeft_one _ _

omit [CompleteSpace F] [NormedAddCommGroup F] [InnerProductSpace ℂ F] in
theorem contract_wedge (u v : U) (x : FockSpace U) : FockSpace.contract u (FockSpace.wedge v x) =
    ⟪u, v⟫_ℂ • x - FockSpace.wedge v (FockSpace.contract u x) :=
  FockAux.contractLeft_ι_mul (innerSL ℂ u : U →ₗ[ℂ] ℂ) v (show ExteriorAlgebra ℂ U from x)

theorem J_sub (φ : F) (x y : FockSpace U) : J c φ (x - y) = J c φ x - J c φ y :=
  map_sub (JL c φ) x y

theorem J_contract {φ : F} (hφ : φ ∈ vacS c) (u : U) (x : FockSpace U) :
    J c φ (FockSpace.contract u x) = c.a u (J c φ x) := by
  refine fock_induction (P := fun x => J c φ (FockSpace.contract u x) = c.a u (J c φ x))
    (fun r => ?_) (fun x y hx hy => ?_) (fun x v hx => ?_) x
  · rw [map_smul, contract_one, smul_zero, J_smul, J_one, map_smul, (mem_vacS c).1 hφ u, smul_zero]
    exact map_zero (JL c φ)
  · rw [map_add, J_add, hx, hy, J_add, map_add]
  · rw [contract_wedge, J_sub, J_smul, J_wedge, J_wedge, hx, a_cr_apply]

omit [CompleteSpace F] [NormedAddCommGroup F] [InnerProductSpace ℂ F] in
theorem inner_wedge_left (u : U) (x y : FockSpace U) :
    ⟪FockSpace.wedge u x, y⟫_ℂ = ⟪x, FockSpace.contract u y⟫_ℂ := by
  rw [← FockSpace.adjoint_contract]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

omit [CompleteSpace F] [NormedAddCommGroup F] [InnerProductSpace ℂ F] in
theorem inner_one_one : ⟪(one : FockSpace U), one⟫_ℂ = 1 := by
  have h := fockCore_wedge U 0 (fun i => i.elim0) (fun i => i.elim0)
  rw [ExteriorAlgebra.ιMulti_zero_apply, Matrix.det_isEmpty] at h
  exact h

/-- On vacua the map preserves inner products. -/
theorem inner_J {φ φ' : F} (hφ : φ ∈ vacS c) (hφ' : φ' ∈ vacS c) (x : FockSpace U) :
    ∀ y, ⟪J c φ x, J c φ' y⟫_ℂ = ⟪x, y⟫_ℂ * ⟪φ, φ'⟫_ℂ := by
  refine fock_induction (P := fun x => ∀ y, ⟪J c φ x, J c φ' y⟫_ℂ = ⟪x, y⟫_ℂ * ⟪φ, φ'⟫_ℂ)
    (fun r y => ?_) (fun x x' hx hx' y => ?_) (fun x v hx y => ?_) x
  · have h0 : ⟪r • one, y⟫_ℂ = conj r * ⟪one, y⟫_ℂ := inner_smul_left _ _ _
    rw [J_smul, J_one, inner_smul_left, h0, mul_assoc]
    congr 1
    refine fock_induction (P := fun y => ⟪φ, J c φ' y⟫_ℂ = ⟪one, y⟫_ℂ * ⟪φ, φ'⟫_ℂ)
      (fun r => ?_) (fun y y' hy hy' => ?_) (fun y v _ => ?_) y
    · have h0 : ⟪(one : FockSpace U), r • one⟫_ℂ = r * ⟪(one : FockSpace U), one⟫_ℂ :=
        inner_smul_right _ _ _
      rw [J_smul, J_one, inner_smul_right, h0, inner_one_one, mul_one]
    · have h0 : ⟪(one : FockSpace U), y + y'⟫_ℂ = ⟪one, y⟫_ℂ + ⟪one, y'⟫_ℂ := inner_add_right _ _ _
      rw [J_add, inner_add_right, h0, hy, hy', add_mul]
    · have h0 : ⟪(one : FockSpace U), FockSpace.wedge v y⟫_ℂ = 0 := by
        refine (inner_conj_symm _ _).symm.trans
          ((congrArg _ ((inner_wedge_left v y one).trans ?_)).trans (map_zero _))
        rw [contract_one]
        exact inner_zero_right _
      rw [J_wedge, ContinuousLinearMap.adjoint_inner_right, (mem_vacS c).1 hφ v, inner_zero_left,
        h0, zero_mul]
  · have h0 : ⟪x + x', y⟫_ℂ = ⟪x, y⟫_ℂ + ⟪x', y⟫_ℂ := inner_add_left _ _ _
    rw [J_add, inner_add_left, h0, hx, hx', add_mul]
  · rw [J_wedge, ContinuousLinearMap.adjoint_inner_left, ← J_contract c hφ', hx, inner_wedge_left]

/-! ### Every vector is a sum of images of vacua -/

/-- The span of the images of the vectors that the first annihilators kill. -/
def imgS {n : ℕ} (e : Fin n → U) (s : Finset (Fin n)) : Submodule ℂ F :=
  Submodule.span ℂ {v | ∃ (x : FockSpace U) (φ : F), (∀ i ∈ s, c.a (e i) φ = 0) ∧ v = J c φ x}

omit [FiniteDimensional ℂ U] in
theorem J_mul_wedge (φ : F) (u : U) (x : FockSpace U) :
    J c (adjoint (c.a u) φ) x =
      J c φ ((show ExteriorAlgebra ℂ U from x) * ExteriorAlgebra.ι ℂ u : ExteriorAlgebra ℂ U) := by
  change _ = creat c ((show ExteriorAlgebra ℂ U from x) * ExteriorAlgebra.ι ℂ u) φ
  rw [map_mul, creat_ι]
  rfl

omit [FiniteDimensional ℂ U] in
theorem J_add_left (φ φ' : F) (x : FockSpace U) : J c (φ + φ') x = J c φ x + J c φ' x :=
  map_add (creat c (show ExteriorAlgebra ℂ U from x)) φ φ'

omit [FiniteDimensional ℂ U] in
theorem mem_imgS {n : ℕ} {e : Fin n → U} (he : Orthonormal ℂ e) (s : Finset (Fin n)) (ψ : F) :
    ψ ∈ imgS c e s := by
  classical
  induction s using Finset.induction_on generalizing ψ with
  | empty => exact Submodule.subset_span ⟨one, ψ, by simp, (J_one c ψ).symm⟩
  | insert j s hj ih =>
    refine (Submodule.span_le.2 ?_ : imgS c e s ≤ imgS c e (insert j s)) (ih ψ)
    rintro _ ⟨x, φ, hφ, rfl⟩
    have h1 : φ = c.a (e j) (adjoint (c.a (e j)) φ) + adjoint (c.a (e j)) (c.a (e j) φ) := by
      rw [a_cr_apply, inner_self_eq_norm_sq_to_K, he.1 j]
      simp
    have h2 : ∀ χ, c.a (e j) (c.a (e j) χ) = 0 := fun χ =>
      congrArg (fun A : F →L[ℂ] F => A χ) (a_sq c (e j))
    rw [h1, J_add_left, J_mul_wedge]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨_, _, fun i hi => ?_, rfl⟩)
      (Submodule.subset_span ⟨_, _, fun i hi => ?_, rfl⟩)
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h2 _
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        rw [a_anti_apply, a_cr_apply, he.2 hij, hφ i hi, map_zero, zero_smul, sub_zero, map_zero,
          neg_zero]
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h2 _
      · rw [a_anti_apply, hφ i hi, map_zero, neg_zero]

/-- **Decomposition**: every vector is a sum of images of orthonormal vacua. -/
theorem exists_decomp (ψ : F) : ∃ (m : ℕ) (g : Fin m → F) (y : Fin m → FockSpace U),
    Orthonormal ℂ g ∧ (∀ k, g k ∈ vacS c) ∧ ψ = ∑ k, J c (g k) (y k) := by
  let e := stdOrthonormalBasis ℂ U
  have h1 := mem_imgS c e.orthonormal Finset.univ ψ
  obtain ⟨n, r, v, h2⟩ := (Submodule.mem_span_set' (R := ℂ)).1 h1
  choose x φ hφ hv using fun i => (v i).2
  have hvac : ∀ i, φ i ∈ vacS c := fun i => (mem_vacS c).2 fun u => by
    have h3 := PairAux.sum_inner_smul e c.a u
    rw [← h3, sum_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [smul_apply, hφ i k (Finset.mem_univ k), smul_zero]
  let G := Submodule.span ℂ (Set.range φ)
  have hG : G ≤ vacS c := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hvac i)
  have : FiniteDimensional ℂ G := FiniteDimensional.span_of_finite ℂ (Set.finite_range φ)
  let b := stdOrthonormalBasis ℂ G
  refine ⟨_, fun k => (b k : F), fun k => ∑ i, (r i * ⟪(b k : F), φ i⟫_ℂ) • x i,
    b.orthonormal.comp_linearIsometry G.subtypeₗᵢ, fun k => hG (b k).2, ?_⟩
  have h4 : ∀ i, φ i = ∑ k, ⟪(b k : F), φ i⟫_ℂ • (b k : F) := fun i => by
    have h5 := congrArg G.subtype (b.sum_repr' ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩)
    rw [map_sum] at h5
    exact h5.symm
  have h6 : ∀ i, J c (φ i) (x i) = ∑ k, ⟪(b k : F), φ i⟫_ℂ • J c (b k : F) (x i) := fun i => by
    conv_lhs => rw [h4 i]
    change creat c _ _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  have h7 : ∀ k, J c (b k : F) (∑ i, (r i * ⟪(b k : F), φ i⟫_ℂ) • x i) =
      ∑ i, (r i * ⟪(b k : F), φ i⟫_ℂ) • J c (b k : F) (x i) := fun k => by
    change JL c (b k : F) _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  simp only [h7]
  rw [Finset.sum_comm, ← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hv i, h6 i, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => smul_smul _ _ _

/-! ### Operators that are built from annihilators -/

/-- The operator `A` on the exterior algebra corresponds to `B`, and so do the adjoints. -/
def Inter (A : FockSpace U →L[ℂ] FockSpace U) (B : F →L[ℂ] F) : Prop :=
  ∀ φ ∈ vacS c, ∀ x, J c φ (A x) = B (J c φ x) ∧ J c φ (adjoint A x) = adjoint B (J c φ x)

variable {c}

theorem Inter.a (u : U) : Inter c ((fockCAR U).a u) (c.a u) := fun φ hφ x =>
  ⟨J_contract c hφ u x, by rw [fockCAR_adjoint, J_wedge]⟩

theorem Inter.adj {A : FockSpace U →L[ℂ] FockSpace U} {B : F →L[ℂ] F} (h : Inter c A B) :
    Inter c (adjoint A) (adjoint B) := fun φ hφ x =>
  ⟨(h φ hφ x).2, by
    rw [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint]
    exact (h φ hφ x).1⟩

theorem adjoint_mul' {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A B : E →L[ℂ] E) : adjoint (A * B) = adjoint B * adjoint A := star_mul A B

theorem Inter.mul {A A' : FockSpace U →L[ℂ] FockSpace U} {B B' : F →L[ℂ] F} (h : Inter c A B)
    (h' : Inter c A' B') : Inter c (A * A') (B * B') := fun φ hφ x => by
  constructor
  · rw [mul_apply_eq_comp, (h φ hφ _).1, (h' φ hφ _).1]; rfl
  · rw [adjoint_mul', adjoint_mul', mul_apply_eq_comp, (h' φ hφ _).2, (h φ hφ _).2]; rfl

theorem Inter.smul {A : FockSpace U →L[ℂ] FockSpace U} {B : F →L[ℂ] F} (z : ℂ) (h : Inter c A B) :
    Inter c (z • A) (z • B) := fun φ hφ x => by
  constructor
  · rw [smul_apply, J_smul, (h φ hφ x).1]; rfl
  · rw [LinearIsometryEquiv.map_smulₛₗ, LinearIsometryEquiv.map_smulₛₗ, smul_apply, J_smul,
      (h φ hφ x).2]; rfl

theorem Inter.add {A A' : FockSpace U →L[ℂ] FockSpace U} {B B' : F →L[ℂ] F} (h : Inter c A B)
    (h' : Inter c A' B') : Inter c (A + A') (B + B') := fun φ hφ x => by
  constructor
  · rw [add_apply, J_add, (h φ hφ _).1, (h' φ hφ _).1]; rfl
  · rw [map_add, map_add, add_apply, J_add, (h φ hφ _).2, (h' φ hφ _).2]; rfl

theorem Inter.zero : Inter c (0 : FockSpace U →L[ℂ] FockSpace U) (0 : F →L[ℂ] F) :=
  fun φ _ x => by
    rw [map_zero, map_zero]
    exact ⟨map_zero (JL c φ), map_zero (JL c φ)⟩

theorem Inter.sum {κ : Type} (s : Finset κ) {A : κ → FockSpace U →L[ℂ] FockSpace U}
    {B : κ → F →L[ℂ] F} (h : ∀ k, Inter c (A k) (B k)) :
    Inter c (∑ k ∈ s, A k) (∑ k ∈ s, B k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Inter.zero
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (h k).add ih

theorem Inter.pinned {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (T : U →ₗ[ℂ] U →ₗ[ℂ] V) (D : Submodule ℂ U) :
    Inter c (hamiltonian (fockCAR U) T + numberOn (fockCAR U) D)
      (hamiltonian c T + numberOn c D) := by
  have h1 : ∀ w, Inter c (pairAnn (fockCAR U) T w) (pairAnn c T w) := fun w =>
    Inter.sum _ fun k => Inter.sum _ fun l => ((Inter.a _).mul (Inter.a _)).smul _
  exact (Inter.sum _ fun m => (h1 _).adj.mul (h1 _)).add
    (Inter.sum _ fun i => (Inter.a _).adj.mul (Inter.a _))

variable (c)

/-- Inner products of sums of images of orthonormal vacua. -/
theorem inner_decomp {m : ℕ} {g : Fin m → F} (hg : Orthonormal ℂ g) (hv : ∀ k, g k ∈ vacS c)
    (x y : Fin m → FockSpace U) :
    ⟪∑ k, J c (g k) (x k), ∑ k, J c (g k) (y k)⟫_ℂ = ∑ k, ⟪x k, y k⟫_ℂ := by
  classical
  rw [sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_sum, Finset.sum_eq_single k]
  · rw [inner_J c (hv k) (hv k), inner_self_eq_norm_sq_to_K, hg.1 k]
    simp
  · intro l _ hl
    rw [inner_J c (hv k) (hv l), hg.2 hl.symm, mul_zero]
  · exact fun h => absurd (Finset.mem_univ k) h

end Vacua

end Transfer

/-- **Every representation has the gap** of the exterior algebra. -/
theorem gap_transfer {U V F : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (T : U →ₗ[ℂ] U →ₗ[ℂ] V)
    (D : Submodule ℂ U) {γ : ℝ}
    (h : ∀ φ : FockSpace U, γ * (⟪φ, (hamiltonian (fockCAR U) T + numberOn (fockCAR U) D) φ⟫_ℂ).re ≤
      ‖(hamiltonian (fockCAR U) T + numberOn (fockCAR U) D) φ‖ ^ 2) (c : CAR U F) (ψ : F) :
    γ * (⟪ψ, (hamiltonian c T + numberOn c D) ψ⟫_ℂ).re ≤
      ‖(hamiltonian c T + numberOn c D) ψ‖ ^ 2 := by
  obtain ⟨m, g, y, hg, hv, rfl⟩ := Transfer.exists_decomp c ψ
  have h1 : (hamiltonian c T + numberOn c D) (∑ k, Transfer.J c (g k) (y k)) =
      ∑ k, Transfer.J c (g k) ((hamiltonian (fockCAR U) T + numberOn (fockCAR U) D) (y k)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => ((Transfer.Inter.pinned T D) (g k) (hv k) (y k)).1.symm
  rw [h1, ← inner_self_eq_norm_sq (𝕜 := ℂ), Transfer.inner_decomp c hg hv,
    Transfer.inner_decomp c hg hv, Complex.re_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => (h (y k)).trans_eq ?_
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

/-- A gap `K² ≥ γ K` of a positive operator is a lower bound off the kernel. -/
theorem lower_of_gap {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {K : F →L[ℂ] F} (hK : IsSelfAdjoint K) (hp : ∀ ψ, 0 ≤ (⟪ψ, K ψ⟫_ℂ).re) {γ : ℝ} (hγ : 0 < γ)
    (h : ∀ ψ, γ * (⟪ψ, K ψ⟫_ℂ).re ≤ ‖K ψ‖ ^ 2) {ψ : F} (hψ : ∀ φ, K φ = 0 → ⟪φ, ψ⟫_ℂ = 0) :
    γ * ‖ψ‖ ^ 2 ≤ (⟪ψ, K ψ⟫_ℂ).re := by
  have hs : ∀ φ χ, ⟪K φ, χ⟫_ℂ = ⟪φ, K χ⟫_ℂ := fun φ χ => hK.isSymmetric φ χ
  -- the inequality on the range
  have h1 : ∀ φ, γ * ‖K φ‖ ^ 2 ≤ (⟪K φ, K (K φ)⟫_ℂ).re := fun φ => by
    have h2 := hp (φ - ((γ⁻¹ : ℝ) : ℂ) • K φ)
    have h3 := h φ
    have h4 : (⟪φ - ((γ⁻¹ : ℝ) : ℂ) • K φ, K (φ - ((γ⁻¹ : ℝ) : ℂ) • K φ)⟫_ℂ).re =
        (⟪φ, K φ⟫_ℂ).re - 2 * γ⁻¹ * ‖K φ‖ ^ 2 + γ⁻¹ ^ 2 * (⟪K φ, K (K φ)⟫_ℂ).re := by
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
        inner_smul_left, inner_smul_right, inner_smul_right, ← hs φ (K φ), Complex.conj_ofReal,
        ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      simp only [Complex.sub_re, Complex.re_ofReal_mul]
      change _ = _ - 2 * γ⁻¹ * (⟪K φ, K φ⟫_ℂ).re + _
      ring
    rw [h4] at h2
    have h5 : 0 ≤ γ ^ 2 * ((⟪φ, K φ⟫_ℂ).re - 2 * γ⁻¹ * ‖K φ‖ ^ 2 +
        γ⁻¹ ^ 2 * (⟪K φ, K (K φ)⟫_ℂ).re) := mul_nonneg (sq_nonneg _) h2
    have h6 : γ ^ 2 * ((⟪φ, K φ⟫_ℂ).re - 2 * γ⁻¹ * ‖K φ‖ ^ 2 +
        γ⁻¹ ^ 2 * (⟪K φ, K (K φ)⟫_ℂ).re) =
        γ * (γ * (⟪φ, K φ⟫_ℂ).re) - 2 * γ * ‖K φ‖ ^ 2 + (⟪K φ, K (K φ)⟫_ℂ).re := by
      field_simp
    rw [h6] at h5
    have h7 := mul_le_mul_of_nonneg_left h3 hγ.le
    linarith
  -- the range is dense in the complement of the kernel
  have h2 : ψ ∈ (LinearMap.range (K : F →ₗ[ℂ] F)).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro φ hφ
    refine hψ φ ?_
    rw [← inner_self_eq_zero (𝕜 := ℂ), hs]
    exact Submodule.inner_left_of_mem_orthogonal (K := LinearMap.range (K : F →ₗ[ℂ] F))
      ⟨K φ, rfl⟩ hφ
  have h3 : IsClosed {χ : F | γ * ‖χ‖ ^ 2 ≤ (⟪χ, K χ⟫_ℂ).re} :=
    isClosed_le (by fun_prop) (Complex.continuous_re.comp
      (continuous_id.inner (K.continuous.comp continuous_id)))
  have h4 : ((LinearMap.range (K : F →ₗ[ℂ] F)).topologicalClosure : Set F) ⊆
      {χ : F | γ * ‖χ‖ ^ 2 ≤ (⟪χ, K χ⟫_ℂ).re} :=
    closure_minimal (by rintro _ ⟨φ, rfl⟩; exact h1 φ) h3
  exact h4 h2

/-! ### The number of particles in a finite-dimensional space -/

namespace Transfer

section Number

variable {E F κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Fintype κ]
  (W : FockRep E F) (f : κ → E)

/-- The number of particles in the span of the orthonormal family `f`. -/
def num : F →L[ℂ] F := ∑ i, W.cr (f i) * W.a (f i)

theorem num_apply (ψ : F) : num W f ψ = ∑ i, W.cr (f i) (W.a (f i) ψ) := by
  rw [num, sum_apply]
  rfl

theorem crW_add (g g' : E) : W.cr (g + g') = W.cr g + W.cr g' := by
  simp only [FockRep.cr, map_add]

theorem crW_smul (z : ℂ) (g : E) : W.cr (z • g) = z • W.cr g := map_smul (crL W.toCAR) z g

theorem crW_sum {κ' : Type} (s : Finset κ') (g : κ' → E) : W.cr (∑ i ∈ s, g i) = ∑ i ∈ s, W.cr (g i) :=
  map_sum (crL W.toCAR) g s

theorem aW_smul (z : ℂ) (g : E) : W.a (z • g) = conj z • W.a g := LinearMap.map_smulₛₗ _ _ _

theorem crW_anti_apply (g g' : E) (ψ : F) : W.cr g (W.cr g' ψ) = -W.cr g' (W.cr g ψ) := by
  have h := congrArg star (W.anti g' g)
  rw [star_add, star_mul, star_mul, star_zero] at h
  exact eq_neg_of_add_eq_zero_left (congrArg (fun A : F →L[ℂ] F => A ψ) h)

theorem a_crW_apply (u v : E) (ψ : F) : W.a u (W.cr v ψ) = ⟪u, v⟫_ℂ • ψ - W.cr v (W.a u ψ) :=
  a_cr_apply W.toCAR u v ψ

theorem inner_crW (g : E) (φ ψ : F) : ⟪W.cr g φ, ψ⟫_ℂ = ⟪φ, W.a g ψ⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem num_cr (g : E) (ψ : F) :
    num W f (W.cr g ψ) = W.cr g (num W f ψ) + W.cr (∑ i, ⟪f i, g⟫_ℂ • f i) ψ := by
  rw [num_apply, num_apply, map_sum, crW_sum, sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [a_crW_apply, map_sub, map_smul, crW_anti_apply, crW_smul, smul_apply, sub_neg_eq_add, add_comm]

theorem num_a (g : E) (ψ : F) :
    num W f (W.a g ψ) = W.a g (num W f ψ) - W.a (∑ i, ⟪f i, g⟫_ℂ • f i) ψ := by
  rw [num_apply, num_apply, map_sum, map_sum, sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [a_crW_apply, aW_smul, inner_conj_symm, smul_apply, a_anti_apply W.toCAR g (f i), map_neg]
  abel

theorem num_symm (φ ψ : F) : ⟪num W f φ, ψ⟫_ℂ = ⟪φ, num W f ψ⟫_ℂ := by
  rw [num_apply, num_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_crW, ← inner_conj_symm φ, inner_crW, inner_conj_symm]

/-- Products of creators applied to the vacuum, in which every factor is one of the `f i` or orthogonal to
all of them: `N` factors, and `n` of them are of the first kind. -/
inductive Pure : ℕ → ℕ → F → Prop
  | vac : Pure 0 0 W.vac
  | inn {N n : ℕ} {ψ : F} (i : κ) (h : Pure N n ψ) : Pure (N + 1) (n + 1) (W.cr (f i) ψ)
  | out {N n : ℕ} {ψ : F} (g : E) (hg : ∀ i, ⟪f i, g⟫_ℂ = 0) (h : Pure N n ψ) : Pure (N + 1) n (W.cr g ψ)

variable {W f}

theorem vac_mem : W.vac ∈ W.sector 0 :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨[], rfl, rfl⟩)

omit [Fintype κ] in
theorem Pure.mem {N n : ℕ} {ψ : F} (h : Pure W f N n ψ) : ψ ∈ W.sector N := by
  induction h with
  | vac => exact vac_mem
  | inn i _ ih => exact W.cr_mem_sector _ _ _ ih
  | out g _ _ ih => exact W.cr_mem_sector _ _ _ ih

omit [Fintype κ] in
theorem Pure.le {N n : ℕ} {ψ : F} (h : Pure W f N n ψ) : n ≤ N := by
  induction h with
  | vac => exact le_rfl
  | inn i _ ih => omega
  | out g _ _ ih => omega

omit [CompleteSpace F] [NormedAddCommGroup F] [InnerProductSpace ℂ F] in
theorem sum_f (hf : Orthonormal ℂ f) (j : κ) : ∑ i, ⟪f i, f j⟫_ℂ • f i = f j := by
  classical
  rw [Finset.sum_eq_single j]
  · rw [inner_self_eq_norm_sq_to_K, hf.1 j]
    simp
  · intro i _ hi
    rw [hf.2 hi, zero_smul]
  · exact fun h => absurd (Finset.mem_univ j) h

theorem Pure.num (hf : Orthonormal ℂ f) {N n : ℕ} {ψ : F} (h : Pure W f N n ψ) :
    num W f ψ = (n : ℂ) • ψ := by
  induction h with
  | vac =>
    rw [num_apply, Nat.cast_zero, zero_smul]
    exact Finset.sum_eq_zero fun i _ => by rw [W.a_vac, map_zero]
  | inn i _ ih =>
    rw [num_cr, ih, sum_f hf, map_smul, Nat.cast_succ, add_smul, one_smul]
  | out g hg _ ih =>
    have h0 : ∑ i, ⟪f i, g⟫_ℂ • f i = 0 := Finset.sum_eq_zero fun i _ => by rw [hg i, zero_smul]
    have h1 : W.cr (0 : E) = 0 := map_zero (crL W.toCAR)
    rw [num_cr, ih, h0, h1, map_smul, zero_apply, add_zero]

/-- The products of creators are sums of such products. -/
theorem word_mem (hf : Orthonormal ℂ f) (l : List E) :
    (l.map W.cr).prod W.vac ∈ Submodule.span ℂ {ψ | ∃ n, Pure W f l.length n ψ} := by
  induction l with
  | nil => exact Submodule.subset_span ⟨0, Pure.vac⟩
  | cons g l ih =>
    have h1 : ((g :: l).map W.cr).prod W.vac = W.cr g ((l.map W.cr).prod W.vac) := by
      rw [List.map_cons, List.prod_cons]
      rfl
    rw [h1]
    have h2 : g = ∑ i, ⟪f i, g⟫_ℂ • f i + (g - ∑ i, ⟪f i, g⟫_ℂ • f i) := by abel
    have h3 : ∀ i, ⟪f i, g - ∑ i, ⟪f i, g⟫_ℂ • f i⟫_ℂ = 0 := fun i => by
      rw [inner_sub_right, hf.inner_right_fintype, sub_self]
    refine Submodule.span_induction (p := fun ψ _ => W.cr g ψ ∈
      Submodule.span ℂ {ψ | ∃ n, Pure W f (g :: l).length n ψ}) ?_ ?_ ?_ ?_ ih
    · rintro ψ ⟨n, hψ⟩
      rw [h2, crW_add, crW_sum, add_apply, sum_apply]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_)
        (Submodule.subset_span ⟨n, hψ.out _ h3⟩)
      rw [crW_smul, smul_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n + 1, hψ.inn i⟩)
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro z x _ hx
      rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- A vector with `N` particles that is orthogonal to all products vanishes. -/
theorem eq_zero_of_pure (hf : Orthonormal ℂ f) {N : ℕ} {x : F} (hx : x ∈ W.sector N)
    (h : ∀ n ψ, Pure W f N n ψ → ⟪x, ψ⟫_ℂ = 0) : x = 0 := by
  have h1 : IsClosed {ψ : F | ⟪x, ψ⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have h2 : ((W.sector N : Submodule ℂ F) : Set F) ⊆ {ψ : F | ⟪x, ψ⟫_ℂ = 0} := by
    refine closure_minimal ?_ h1
    have h3 : Submodule.span ℂ {ψ | ∃ l : List E, l.length = N ∧ ψ = (l.map W.cr).prod W.vac} ≤
        LinearMap.ker (innerSL ℂ x : F →ₗ[ℂ] ℂ) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨l, rfl, rfl⟩
      refine (Submodule.span_le.2 ?_ : Submodule.span ℂ {ψ | ∃ n, Pure W f l.length n ψ} ≤ _)
        (word_mem hf l)
      rintro ψ ⟨n, hψ⟩
      exact h n ψ hψ
    exact fun ψ hψ => h3 hψ
  exact inner_self_eq_zero.1 (h2 hx)

omit [CompleteSpace F] in
/-- Eigenvectors with different eigenvalues are orthogonal. -/
theorem eig_orth {T : F →L[ℂ] F} (hT : ∀ φ ψ, ⟪T φ, ψ⟫_ℂ = ⟪φ, T ψ⟫_ℂ) {n m : ℕ} (hnm : n ≠ m)
    {x y : F} (hx : T x = (n : ℂ) • x) (hy : T y = (m : ℂ) • y) : ⟪x, y⟫_ℂ = 0 := by
  have h := hT x y
  rw [hx, hy, inner_smul_left, inner_smul_right, Complex.conj_natCast] at h
  have h1 : ((n : ℂ) - m) * ⟪x, y⟫_ℂ = 0 := by rw [sub_mul, h, sub_self]
  exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (Nat.cast_injective.ne hnm))

omit [CompleteSpace F] in
/-- On sums of eigenvectors with eigenvalues at most `m` the form is at most `m`. -/
theorem eig_le {T : F →L[ℂ] F} (hT : ∀ φ ψ, ⟪T φ, ψ⟫_ℂ = ⟪φ, T ψ⟫_ℂ) (m : ℕ) : ∀ x : F,
    x ∈ Submodule.span ℂ {ψ | ∃ n : ℕ, n ≤ m ∧ T ψ = (n : ℂ) • ψ} →
      (⟪x, T x⟫_ℂ).re ≤ m * ‖x‖ ^ 2 := by
  have hself : ∀ (k : ℕ) (z : F), T z = (k : ℂ) • z → (⟪z, T z⟫_ℂ).re = k * ‖z‖ ^ 2 := by
    intro k z hz
    rw [hz, inner_smul_right, ← inner_self_eq_norm_sq (𝕜 := ℂ) z, ← Complex.ofReal_natCast,
      Complex.re_ofReal_mul]
    rfl
  have hker : ∀ (k : ℕ) (x : F),
      x ∈ Submodule.span ℂ {ψ | T ψ = (k : ℂ) • ψ} → T x = (k : ℂ) • x := by
    intro k x hx
    have h1 : Submodule.span ℂ {ψ | T ψ = (k : ℂ) • ψ} ≤
        LinearMap.ker ((T - (k : ℂ) • 1 : F →L[ℂ] F) : F →ₗ[ℂ] F) :=
      Submodule.span_le.2 fun ψ hψ => sub_eq_zero.2 hψ
    exact sub_eq_zero.1 (h1 hx)
  induction m with
  | zero =>
    intro x hx
    have h1 : {ψ : F | ∃ n : ℕ, n ≤ 0 ∧ T ψ = (n : ℂ) • ψ} = {ψ | T ψ = ((0 : ℕ) : ℂ) • ψ} := by
      ext ψ
      simp
    rw [h1] at hx
    exact (hself 0 x (hker 0 x hx)).le
  | succ m ih =>
    intro x hx
    have h1 : {ψ : F | ∃ n : ℕ, n ≤ m + 1 ∧ T ψ = (n : ℂ) • ψ} =
        {ψ | ∃ n : ℕ, n ≤ m ∧ T ψ = (n : ℂ) • ψ} ∪ {ψ | T ψ = ((m + 1 : ℕ) : ℂ) • ψ} := by
      ext ψ
      constructor
      · rintro ⟨n, hn, h⟩
        rcases Nat.lt_or_ge m n with h2 | h2
        · obtain rfl : n = m + 1 := by omega
          exact Or.inr h
        · exact Or.inl ⟨n, h2, h⟩
      · rintro (⟨n, hn, h⟩ | h)
        · exact ⟨n, by omega, h⟩
        · exact ⟨m + 1, le_rfl, h⟩
    rw [h1, Submodule.span_union, Submodule.mem_sup] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    have hz' := hker _ z hz
    have hyz : ⟪y, z⟫_ℂ = 0 := by
      refine Submodule.span_induction (p := fun y _ => ⟪y, z⟫_ℂ = 0) ?_ ?_ ?_ ?_ hy
      · rintro ψ ⟨n, hn, h⟩
        exact eig_orth hT (by omega) h hz'
      · exact inner_zero_left _
      · intro a b _ _ ha hb
        rw [inner_add_left, ha, hb, add_zero]
      · intro r a _ ha
        rw [inner_smul_left, ha, mul_zero]
    have hzy : ⟪z, y⟫_ℂ = 0 := by rw [← inner_conj_symm, hyz, map_zero]
    have h2 : ⟪y, T z⟫_ℂ = 0 := by rw [hz', inner_smul_right, hyz, mul_zero]
    have h3 : ⟪z, T y⟫_ℂ = 0 := by rw [← hT, hz', inner_smul_left, hzy, mul_zero]
    have h4 : ‖y + z‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
      have := norm_add_sq (𝕜 := ℂ) y z
      rw [hyz, map_zero, mul_zero, add_zero] at this
      exact this
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, h2, h3, add_zero, zero_add, add_re,
      hself _ z hz', h4]
    have h5 := ih y hy
    push_cast
    nlinarith [sq_nonneg ‖y‖]

omit [CompleteSpace F] in
/-- The same on the closure. -/
theorem eig_le_closure {T : F →L[ℂ] F} (hT : ∀ φ ψ, ⟪T φ, ψ⟫_ℂ = ⟪φ, T ψ⟫_ℂ) {m : ℕ} {S : Set F}
    (hS : ∀ ψ ∈ S, ∃ n : ℕ, n ≤ m ∧ T ψ = (n : ℂ) • ψ) {x : F}
    (hx : x ∈ (Submodule.span ℂ S).topologicalClosure) : (⟪x, T x⟫_ℂ).re ≤ m * ‖x‖ ^ 2 := by
  have h1 : IsClosed {x : F | (⟪x, T x⟫_ℂ).re ≤ m * ‖x‖ ^ 2} :=
    isClosed_le (Complex.continuous_re.comp (continuous_id.inner (T.continuous.comp continuous_id)))
      (by fun_prop)
  exact closure_minimal (fun x hx => eig_le hT m x (Submodule.span_mono hS hx)) h1 hx

/-- The splitting of a vector with `N` particles, along the closed span of some products. -/
theorem split_pure (hf : Orthonormal ℂ f) {N : ℕ} (Z : ℕ → Prop) {x : F} (hx : x ∈ W.sector N)
    (h : ∀ n ψ, ¬Z n → Pure W f N n ψ → ⟪x, ψ⟫_ℂ = 0) :
    x ∈ (Submodule.span ℂ {ψ | ∃ n, Z n ∧ Pure W f N n ψ}).topologicalClosure := by
  set S := Submodule.span ℂ {ψ | ∃ n, Z n ∧ Pure W f N n ψ} with hS
  have hc : CompleteSpace S.topologicalClosure :=
    S.isClosed_topologicalClosure.completeSpace_coe
  have hle : S.topologicalClosure ≤ W.sector N := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro ψ ⟨n, -, hψ⟩
    exact hψ.mem
  obtain ⟨p, hp, q, hq, rfl⟩ := S.topologicalClosure.exists_add_mem_mem_orthogonal x
  have hq' : q ∈ W.sector N := by
    have := Submodule.sub_mem _ hx (hle hp)
    rwa [add_sub_cancel_left] at this
  have h0 : q = 0 := by
    refine eq_zero_of_pure hf hq' fun n ψ hψ => ?_
    by_cases hn : Z n
    · exact Submodule.inner_left_of_mem_orthogonal
        (S.le_topologicalClosure (Submodule.subset_span ⟨n, hn, hψ⟩)) hq
    · have h1 := h n ψ hn hψ
      have h2 : ⟪p, ψ⟫_ℂ = 0 := by
        have h3 : IsClosed {p : F | ⟪p, ψ⟫_ℂ = 0} :=
          isClosed_eq (continuous_id.inner continuous_const) continuous_const
        refine closure_minimal (fun y hy => ?_) h3 hp
        refine Submodule.span_induction (p := fun y _ => ⟪y, ψ⟫_ℂ = 0) ?_ ?_ ?_ ?_ hy
        · rintro φ ⟨n', hn', hφ⟩
          exact eig_orth (num_symm W f) (by rintro rfl; exact hn hn') (hφ.num hf) (hψ.num hf)
        · exact inner_zero_left _
        · intro a b _ _ ha hb
          rw [inner_add_left, ha, hb, add_zero]
        · intro r a _ ha
          rw [inner_smul_left, ha, mul_zero]
      rw [inner_add_left, h2, zero_add] at h1
      exact h1
  rw [h0, add_zero]
  exact hp

/-- At most `N` of `N` particles are in the space. -/
theorem num_le (hf : Orthonormal ℂ f) {N : ℕ} {x : F} (hx : x ∈ W.sector N) :
    (⟪x, num W f x⟫_ℂ).re ≤ N * ‖x‖ ^ 2 := by
  refine eig_le_closure (num_symm W f) ?_ (split_pure hf (fun _ => True) hx
    fun n ψ h => absurd trivial h)
  rintro ψ ⟨n, -, hψ⟩
  exact ⟨n, hψ.le, hψ.num hf⟩

/-- On the complement of the states with all `N` particles in the space, at most `N - 1` are there. -/
theorem num_le_sub_one (hf : Orthonormal ℂ f) {N : ℕ} {x : F} (hx : x ∈ W.sector N)
    (h : ∀ ψ ∈ W.sector N, num W f ψ = (N : ℂ) • ψ → ⟪x, ψ⟫_ℂ = 0) :
    (⟪x, num W f x⟫_ℂ).re ≤ ((N : ℝ) - 1) * ‖x‖ ^ 2 := by
  have h1 := split_pure hf (fun n => n < N) hx fun n ψ hn hψ => by
    obtain rfl : n = N := le_antisymm hψ.le (not_lt.1 hn)
    exact h ψ hψ.mem (hψ.num hf)
  cases N with
  | zero =>
    have h2 : x = 0 := by
      have h3 : {ψ : F | ∃ n, n < 0 ∧ Pure W f 0 n ψ} = ∅ := by
        ext ψ; simp
      rw [h3, Submodule.span_empty] at h1
      have h4 : (⊥ : Submodule ℂ F).topologicalClosure ≤ ⊥ :=
        Submodule.topologicalClosure_minimal _ le_rfl isClosed_singleton
      exact (Submodule.mem_bot ℂ).1 (h4 h1)
    rw [h2]; simp
  | succ N =>
    have h2 := eig_le_closure (m := N) (num_symm W f) (by
      rintro ψ ⟨n, hn, hψ⟩
      exact ⟨n, by omega, hψ.num hf⟩) h1
    push_cast
    rw [add_sub_cancel_right]
    exact h2

/-- If all particles are in the space, the annihilators of orthogonal vectors vanish. -/
theorem kill_of_num (hf : Orthonormal ℂ f) {N : ℕ} {ψ : F} (hψ : ψ ∈ W.sector N)
    (h : num W f ψ = (N : ℂ) • ψ) {g : E} (hg : ∀ i, ⟪f i, g⟫_ℂ = 0) : W.a g ψ = 0 := by
  cases N with
  | zero => exact W.a_sector_zero g ψ hψ
  | succ N =>
    have h0 : ∑ i, ⟪f i, g⟫_ℂ • f i = 0 := Finset.sum_eq_zero fun i _ => by rw [hg i, zero_smul]
    have h1 : num W f (W.a g ψ) = ((N + 1 : ℕ) : ℂ) • W.a g ψ := by
      rw [num_a, h0, map_zero, zero_apply, sub_zero, h, map_smul]
    have h2 := num_le hf (W.a_mem_sector g N ψ hψ)
    rw [h1, inner_smul_right, ← Complex.ofReal_natCast, Complex.re_ofReal_mul] at h2
    have h3 : (⟪W.a g ψ, W.a g ψ⟫_ℂ).re = ‖W.a g ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [h3] at h2
    push_cast at h2
    have h4 : ‖W.a g ψ‖ ^ 2 ≤ 0 := by linarith
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _)))

omit [Fintype κ] in
theorem pure_orth {N n : ℕ} {φ : F} (hφ : Pure W f N n φ) : n < N → ∀ ψ : F,
    (∀ g, (∀ i, ⟪f i, g⟫_ℂ = 0) → W.a g ψ = 0) → ⟪φ, ψ⟫_ℂ = 0 := by
  induction hφ with
  | vac => exact fun h => absurd h (lt_irrefl 0)
  | inn i _ ih =>
    intro hn ψ hψ
    rw [inner_crW]
    refine ih (by omega) _ fun g hg => ?_
    rw [a_anti_apply W.toCAR, hψ g hg, map_zero, neg_zero]
  | out g hg _ _ =>
    intro _ ψ hψ
    rw [inner_crW, hψ g hg, inner_zero_right]

/-- If the annihilators of all orthogonal vectors vanish, all particles are in the space. -/
theorem num_of_kill (hf : Orthonormal ℂ f) {N : ℕ} {ψ : F} (hψ : ψ ∈ W.sector N)
    (h : ∀ g, (∀ i, ⟪f i, g⟫_ℂ = 0) → W.a g ψ = 0) : num W f ψ = (N : ℂ) • ψ := by
  have h1 := split_pure hf (fun n => n = N) hψ fun n φ hn hφ => by
    rw [← inner_conj_symm, pure_orth hφ (lt_of_le_of_ne hφ.le hn) ψ h, map_zero]
  have h2 : IsClosed {ψ : F | num W f ψ = (N : ℂ) • ψ} :=
    isClosed_eq (num W f).continuous (continuous_const_smul _)
  refine closure_minimal (fun x hx => ?_) h2 h1
  have h3 : Submodule.span ℂ {ψ | ∃ n, n = N ∧ Pure W f N n ψ} ≤
      LinearMap.ker ((num W f - (N : ℂ) • 1 : F →L[ℂ] F) : F →ₗ[ℂ] F) := by
    refine Submodule.span_le.2 ?_
    rintro φ ⟨n, rfl, hφ⟩
    exact sub_eq_zero.2 (hφ.num hf)
  exact sub_eq_zero.1 (h3 hx)

/-! ### The gap in one sector -/

/-- The states with `N` particles, all of them in the space. -/
def full (W : FockRep E F) (f : κ → E) (N : ℕ) : Submodule ℂ F :=
  W.sector N ⊓ LinearMap.ker ((num W f - (N : ℂ) • 1 : F →L[ℂ] F) : F →ₗ[ℂ] F)

theorem mem_full {N : ℕ} {ψ : F} :
    ψ ∈ full W f N ↔ ψ ∈ W.sector N ∧ num W f ψ = (N : ℂ) • ψ := by
  rw [full, Submodule.mem_inf]
  exact and_congr_right fun _ => sub_eq_zero

theorem isClosed_full (N : ℕ) : IsClosed (full W f N : Set F) :=
  (Submodule.isClosed_topologicalClosure _).inter
    (num W f - (N : ℂ) • 1 : F →L[ℂ] F).isClosed_ker

/-- **The gap in a sector.** -/
theorem gap_sector (hf : Orthonormal ℂ f) {K : F →L[ℂ] F} (hK : IsSelfAdjoint K)
    (hp : ∀ ψ, 0 ≤ (⟪ψ, K ψ⟫_ℂ).re) {γ : ℝ} (hγ : 0 < γ)
    (h : ∀ ψ, γ * (⟪ψ, K ψ⟫_ℂ).re ≤ ‖K ψ‖ ^ 2) (hc : ∀ ψ, K (num W f ψ) = num W f (K ψ)) {N : ℕ}
    (hk : ∀ ψ ∈ W.sector N, K ψ ∈ W.sector N) {ψ : F} (hψ : ψ ∈ W.sector N)
    (h0 : ∀ φ ∈ W.sector N, num W f φ = (N : ℂ) • φ → K φ = 0 → ⟪φ, ψ⟫_ℂ = 0) :
    (-(N : ℝ) + min γ 1) * ‖ψ‖ ^ 2 ≤ (⟪ψ, (K - num W f) ψ⟫_ℂ).re := by
  have hs : ∀ φ χ, ⟪K φ, χ⟫_ℂ = ⟪φ, K χ⟫_ℂ := fun φ χ => hK.isSymmetric φ χ
  have hcomp : CompleteSpace (full W f N) := (isClosed_full N).completeSpace_coe
  have hKG : ∀ g ∈ full W f N, K g ∈ full W f N := fun g hg => by
    obtain ⟨h1, h2⟩ := mem_full.1 hg
    exact mem_full.2 ⟨hk g h1, by rw [← hc, h2, map_smul]⟩
  obtain ⟨g, hg, χ, hχ, rfl⟩ := (full W f N).exists_add_mem_mem_orthogonal ψ
  obtain ⟨hg1, hg2⟩ := mem_full.1 hg
  have hχ1 : χ ∈ W.sector N := by
    have := Submodule.sub_mem _ hψ hg1
    rwa [add_sub_cancel_left] at this
  -- the part with all particles in the space
  have h1 : γ * ‖g‖ ^ 2 ≤ (⟪g, K g⟫_ℂ).re := by
    refine lower_of_gap hK hp hγ h fun φ hφ => ?_
    obtain ⟨p, hp', q, hq, rfl⟩ := (full W f N).exists_add_mem_mem_orthogonal φ
    have h2 : K p = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), ← hs]
      have h3 : ⟪K (K p), p + q⟫_ℂ = 0 := by rw [hs, hφ, inner_zero_right]
      rwa [inner_add_right, Submodule.inner_right_of_mem_orthogonal (hKG _ (hKG _ hp')) hq,
        add_zero] at h3
    obtain ⟨h4, h5⟩ := mem_full.1 hp'
    have h6 := h0 p h4 h5 h2
    rw [inner_add_right, Submodule.inner_right_of_mem_orthogonal hp' hχ, add_zero] at h6
    rw [inner_add_left, h6, Submodule.inner_left_of_mem_orthogonal hg hq, add_zero]
  -- the other part
  have h2 : (⟪χ, num W f χ⟫_ℂ).re ≤ ((N : ℝ) - 1) * ‖χ‖ ^ 2 :=
    num_le_sub_one hf hχ1 fun φ hφ hφ' =>
      Submodule.inner_left_of_mem_orthogonal (mem_full.2 ⟨hφ, hφ'⟩) hχ
  have h3 : ⟪g, χ⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hg hχ
  have h3' : ⟪χ, g⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal hg hχ
  have h4 : ⟪χ, K g⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal (hKG g hg) hχ
  have h5 : ⟪g, K χ⟫_ℂ = 0 := by
    rw [← hs]; exact Submodule.inner_right_of_mem_orthogonal (hKG g hg) hχ
  have h6 : ⟪χ, num W f g⟫_ℂ = 0 := by rw [hg2, inner_smul_right, h3', mul_zero]
  have h7 : ⟪g, num W f χ⟫_ℂ = 0 := by rw [← num_symm, hg2, inner_smul_left, h3, mul_zero]
  have h8 : (⟪g, num W f g⟫_ℂ).re = N * ‖g‖ ^ 2 := by
    rw [hg2, inner_smul_right, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,
      ← inner_self_eq_norm_sq (𝕜 := ℂ) g]
    rfl
  have h9 : ‖g + χ‖ ^ 2 = ‖g‖ ^ 2 + ‖χ‖ ^ 2 := by
    have := norm_add_sq (𝕜 := ℂ) g χ
    rw [h3, map_zero, mul_zero, add_zero] at this
    exact this
  have h10 : (⟪g + χ, (K - num W f) (g + χ)⟫_ℂ).re =
      (⟪g, K g⟫_ℂ).re - (⟪g, num W f g⟫_ℂ).re + ((⟪χ, K χ⟫_ℂ).re - (⟪χ, num W f χ⟫_ℂ).re) := by
    rw [sub_apply, map_add, map_add, inner_sub_right, inner_add_left, inner_add_left, inner_add_right,
      inner_add_right, inner_add_right, inner_add_right, h4, h5, h6, h7]
    simp only [add_zero, zero_add, Complex.sub_re, Complex.add_re]
    ring
  rw [h10, h8, h9]
  have h11 := hp χ
  have h12 : min γ 1 * ‖g‖ ^ 2 ≤ γ * ‖g‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h13 : min γ 1 * ‖χ‖ ^ 2 ≤ 1 * ‖χ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  linarith

/-- The gap, in the form with the projection to the ground space. -/
theorem gapped_of (hf : Orthonormal ℂ f) {K : F →L[ℂ] F} (hK : IsSelfAdjoint K)
    (hp : ∀ ψ, 0 ≤ (⟪ψ, K ψ⟫_ℂ).re) {γ : ℝ} (hγ : 0 < γ)
    (h : ∀ ψ, γ * (⟪ψ, K ψ⟫_ℂ).re ≤ ‖K ψ‖ ^ 2) (hc : ∀ ψ, K (num W f ψ) = num W f (K ψ)) {N : ℕ}
    (hk : ∀ ψ ∈ W.sector N, K ψ ∈ W.sector N) {G : Submodule ℂ F}
    (hG : ∀ ψ, ψ ∈ G ↔ ψ ∈ W.sector N ∧ num W f ψ = (N : ℂ) • ψ ∧ K ψ = 0) :
    Gapped (W.sector N) (K - num W f) G.topologicalClosure.starProjection (-N) (min γ 1) := by
  have hnum : IsSelfAdjoint (num W f) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    exact num_symm W f
  have hsa : IsSelfAdjoint (K - num W f) := hK.sub hnum
  have hsec : ∀ ψ ∈ W.sector N, (K - num W f) ψ ∈ W.sector N := fun ψ hψ => by
    rw [sub_apply]
    refine Submodule.sub_mem _ (hk ψ hψ) ?_
    rw [num_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    cases N with
    | zero => rw [W.a_sector_zero _ _ hψ, map_zero]; exact Submodule.zero_mem _
    | succ N => exact W.cr_mem_sector _ _ _ (W.a_mem_sector _ _ _ hψ)
  have hGcl : IsClosed (G : Set F) := by
    have h1 : G = full W f N ⊓ LinearMap.ker (K : F →ₗ[ℂ] F) := by
      ext ψ
      rw [hG, Submodule.mem_inf, mem_full, and_assoc]
      rfl
    rw [h1]
    exact (isClosed_full N).inter K.isClosed_ker
  have hGc : G.topologicalClosure = G := hGcl.submodule_topologicalClosure_eq
  have hPG : ∀ ψ, G.topologicalClosure.starProjection ψ ∈ G := fun ψ =>
    hGc.le (Submodule.starProjection_apply_mem G.topologicalClosure ψ)
  refine ⟨Submodule.isClosed_topologicalClosure _, hsa, fun ψ hψ => ⟨hsec ψ hψ, ?_⟩,
    isStarProjection_starProjection, fun ψ => ((hG _).1 (hPG ψ)).1, ?_, fun ψ hψ h0 => ?_⟩
  · rw [hsa.adjoint_eq]; exact hsec ψ hψ
  · ext ψ
    obtain ⟨-, h2, h3⟩ := (hG _).1 (hPG ψ)
    rw [mul_apply_eq_comp, smul_apply, sub_apply, h2, h3]
    push_cast
    rw [zero_sub, neg_smul]
  · refine gap_sector hf hK hp hγ h hc hk hψ fun φ hφ h1 h2 => ?_
    have h3 : φ ∈ G.topologicalClosure := G.le_topologicalClosure ((hG φ).2 ⟨hφ, h1, h2⟩)
    rw [Submodule.starProjection_apply_eq_zero_iff] at h0
    exact Submodule.inner_right_of_mem_orthogonal h3 h0

end Number

end Transfer

/-! ### Operators of the space that preserve the number of particles -/

namespace Transfer

open ContinuousLinearMap (adjoint)

section Ops

variable {E F κ U : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Fintype κ]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- The operator removes `k` particles from the space of the family `f`. -/
def Lowers (W : FockRep E F) (f : κ → E) (k : ℕ) (A : F →L[ℂ] F) : Prop :=
  (∀ ψ, num W f (A ψ) = A (num W f ψ) - (k : ℂ) • A ψ) ∧
  (∀ N, ∀ ψ ∈ W.sector N, N < k → A ψ = 0) ∧ (∀ M, ∀ ψ ∈ W.sector (M + k), A ψ ∈ W.sector M) ∧
  ∀ N, ∀ ψ ∈ W.sector N, adjoint A ψ ∈ W.sector (N + k)

variable {W : FockRep E F} {f : κ → E}

theorem Lowers.zero (k : ℕ) : Lowers W f k 0 := by
  refine ⟨fun ψ => ?_, fun N ψ _ _ => rfl, fun M ψ _ => Submodule.zero_mem _, fun N ψ _ => ?_⟩
  · rw [zero_apply, map_zero, zero_apply, smul_zero, sub_zero]
  · rw [map_zero]; exact Submodule.zero_mem _

theorem Lowers.add {k : ℕ} {A B : F →L[ℂ] F} (hA : Lowers W f k A) (hB : Lowers W f k B) :
    Lowers W f k (A + B) := by
  obtain ⟨a1, a2, a3, a4⟩ := hA
  obtain ⟨b1, b2, b3, b4⟩ := hB
  refine ⟨fun ψ => ?_, fun N ψ h h' => ?_, fun M ψ h => ?_, fun N ψ h => ?_⟩
  · rw [add_apply, add_apply, map_add, a1, b1, smul_add]; abel
  · rw [add_apply, a2 N ψ h h', b2 N ψ h h', add_zero]
  · exact Submodule.add_mem _ (a3 M ψ h) (b3 M ψ h)
  · rw [map_add]; exact Submodule.add_mem _ (a4 N ψ h) (b4 N ψ h)

theorem Lowers.smul {k : ℕ} {A : F →L[ℂ] F} (z : ℂ) (hA : Lowers W f k A) : Lowers W f k (z • A) := by
  obtain ⟨a1, a2, a3, a4⟩ := hA
  refine ⟨fun ψ => ?_, fun N ψ h h' => ?_, fun M ψ h => ?_, fun N ψ h => ?_⟩
  · rw [smul_apply, smul_apply, map_smul, a1, smul_sub, smul_comm z]
  · rw [smul_apply, a2 N ψ h h', smul_zero]
  · exact Submodule.smul_mem _ _ (a3 M ψ h)
  · rw [LinearIsometryEquiv.map_smulₛₗ]; exact Submodule.smul_mem _ _ (a4 N ψ h)

theorem Lowers.sum {k : ℕ} {κ' : Type} (s : Finset κ') {A : κ' → F →L[ℂ] F}
    (h : ∀ i, Lowers W f k (A i)) : Lowers W f k (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lowers.zero k
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

/-- A square of such an operator commutes with the number of particles. -/
theorem Lowers.comm {k : ℕ} {A : F →L[ℂ] F} (h : Lowers W f k A) (ψ : F) :
    (adjoint A * A) (num W f ψ) = num W f ((adjoint A * A) ψ) := by
  have h1 : ∀ φ, A (num W f φ) = num W f (A φ) + (k : ℂ) • A φ := fun φ => by
    rw [h.1 φ, sub_add_cancel]
  refine ext_inner_left ℂ fun φ => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right, ← num_symm,
    ContinuousLinearMap.adjoint_inner_right, h1, h1, inner_add_right, inner_add_left, num_symm,
    inner_smul_left, inner_smul_right, Complex.conj_natCast]

/-- A square of such an operator preserves the sectors. -/
theorem Lowers.mem {k : ℕ} {A : F →L[ℂ] F} (h : Lowers W f k A) {N : ℕ} {ψ : F}
    (hψ : ψ ∈ W.sector N) : (adjoint A * A) ψ ∈ W.sector N := by
  rw [mul_apply_eq_comp]
  rcases Nat.lt_or_ge N k with hN | hN
  · rw [h.2.1 N ψ hψ hN, map_zero]; exact Submodule.zero_mem _
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
    exact h.2.2.2 M _ (h.2.2.1 M ψ hψ)

variable (W) (ι : U →ₗᵢ[ℂ] E) (b : OrthonormalBasis κ ℂ U)

/-- The image of the basis. -/
def fam : κ → E := fun i => ι (b i)

theorem fam_orthonormal : Orthonormal ℂ (fam ι b) := b.orthonormal.comp_linearIsometry ι

theorem sum_fam (u : U) : ∑ i, ⟪fam ι b i, ι u⟫_ℂ • fam ι b i = ι u := by
  have h := congrArg ι (b.sum_repr' u)
  rw [map_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, fam, h, ι.inner_map_map]

theorem lowers_one (u : U) : Lowers W (fam ι b) 1 (W.a (ι u)) := by
  refine ⟨fun ψ => ?_, fun N ψ h h' => ?_, fun M ψ h => W.a_mem_sector _ _ _ h,
    fun N ψ h => W.cr_mem_sector _ _ _ h⟩
  · rw [num_a, sum_fam, Nat.cast_one, one_smul]
  · obtain rfl : N = 0 := by omega
    exact W.a_sector_zero _ _ h

theorem lowers_two (u v : U) : Lowers W (fam ι b) 2 (W.a (ι u) * W.a (ι v)) := by
  obtain ⟨a1, a2, a3, a4⟩ := lowers_one W ι b u
  obtain ⟨b1, b2, b3, b4⟩ := lowers_one W ι b v
  refine ⟨fun ψ => ?_, fun N ψ h h' => ?_, fun M ψ h => a3 M _ (b3 (M + 1) ψ h), fun N ψ h => ?_⟩
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, a1, b1, map_sub, map_smul, sub_sub, ← add_smul]
    norm_num
  · rw [mul_apply_eq_comp]
    rcases Nat.lt_or_ge N 1 with h1 | h1
    · rw [b2 N ψ h h1, map_zero]
    · obtain rfl : N = 0 + 1 := by omega
      exact a2 0 _ (b3 0 ψ h) one_pos
  · rw [adjoint_mul', mul_apply_eq_comp]
    exact b4 (N + 1) _ (a4 N ψ h)

variable {V : Type} [FiniteDimensional ℂ U] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem lowers_pair (T : U →ₗ[ℂ] U →ₗ[ℂ] V) (w : V) :
    Lowers W (fam ι b) 2 (pairAnn (compCAR W.toCAR ι) T w) :=
  Lowers.sum _ fun _ => Lowers.sum _ fun _ => (lowers_two W ι b _ _).smul _

variable [FiniteDimensional ℂ V] (T : U →ₗ[ℂ] U →ₗ[ℂ] V) (D : Submodule ℂ U)

/-- The Hamiltonian with pins, on the Fock space over all sections. -/
def Kop : F →L[ℂ] F := hamiltonian (compCAR W.toCAR ι) T + numberOn (compCAR W.toCAR ι) D

theorem Kop_comm (ψ : F) : Kop W ι T D (num W (fam ι b) ψ) = num W (fam ι b) (Kop W ι T D ψ) := by
  rw [Kop, hamiltonian, numberOn, add_apply, add_apply, map_add, sum_apply, sum_apply, sum_apply,
    sum_apply, map_sum, map_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ => (lowers_pair W ι b T _).comm ψ)
    (Finset.sum_congr rfl fun i _ => (lowers_one W ι b _).comm ψ)

include b in
theorem Kop_mem {N : ℕ} {ψ : F} (hψ : ψ ∈ W.sector N) : Kop W ι T D ψ ∈ W.sector N := by
  rw [Kop, hamiltonian, numberOn, add_apply, sum_apply, sum_apply]
  exact Submodule.add_mem _ (Submodule.sum_mem _ fun m _ => (lowers_pair W ι b T _).mem hψ)
    (Submodule.sum_mem _ fun i _ => (lowers_one W ι b _).mem hψ)

theorem Kop_sa : IsSelfAdjoint (Kop W ι T D) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ ψ
  change ⟪Kop W ι T D φ, ψ⟫_ℂ = ⟪φ, Kop W ι T D ψ⟫_ℂ
  rw [Kop, add_apply, add_apply, inner_add_left, inner_add_right]
  exact congrArg₂ (· + ·) (SeparatedPins.symm_sum_sq _ _ _) (SeparatedPins.symm_sum_sq _ _ _)

theorem Kop_re (ψ : F) : (⟪ψ, Kop W ι T D ψ⟫_ℂ).re =
    (⟪ψ, hamiltonian (compCAR W.toCAR ι) T ψ⟫_ℂ).re +
      (⟪ψ, numberOn (compCAR W.toCAR ι) D ψ⟫_ℂ).re := by
  rw [Kop, add_apply, inner_add_right, add_re]

theorem ham_pos (ψ : F) : 0 ≤ (⟪ψ, hamiltonian (compCAR W.toCAR ι) T ψ⟫_ℂ).re :=
  (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans_eq (SeparatedPins.re_sum_sq _ ψ).symm

theorem numberOn_pos (ψ : F) : 0 ≤ (⟪ψ, numberOn (compCAR W.toCAR ι) D ψ⟫_ℂ).re :=
  (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans_eq (SeparatedPins.re_sum_sq _ ψ).symm

/-- The kernel of the Hamiltonian with pins. -/
theorem Kop_ker {ψ : F} (h : Kop W ι T D ψ = 0) :
    (∀ w, pairAnn (compCAR W.toCAR ι) T w ψ = 0) ∧ ∀ u ∈ D, W.a (ι u) ψ = 0 := by
  have h0 := Kop_re W ι T D ψ
  rw [h, inner_zero_right, zero_re] at h0
  have h1 := ham_pos W ι T ψ
  have h2 := numberOn_pos W ι D ψ
  have h3 : ∀ m, pairAnn (compCAR W.toCAR ι) T (stdOrthonormalBasis ℂ V m) ψ = 0 :=
    SeparatedPins.zero_of_re_sum_sq
      (by change (⟪ψ, hamiltonian (compCAR W.toCAR ι) T ψ⟫_ℂ).re ≤ 0; linarith)
  have h4 : ∀ m, (compCAR W.toCAR ι).a (stdOrthonormalBasis ℂ D m) ψ = 0 :=
    SeparatedPins.zero_of_re_sum_sq
      (B := fun m => (compCAR W.toCAR ι).a (stdOrthonormalBasis ℂ D m))
      (by change (⟪ψ, numberOn (compCAR W.toCAR ι) D ψ⟫_ℂ).re ≤ 0; linarith)
  constructor
  · intro w
    have h5 := PairAux.sum_inner_smul (stdOrthonormalBasis ℂ V) (pairAnnL (compCAR W.toCAR ι) T) w
    change _ = pairAnn (compCAR W.toCAR ι) T w at h5
    rw [← h5, sum_apply]
    exact Finset.sum_eq_zero fun m _ => by
      rw [smul_apply]
      exact (congrArg _ (h3 m)).trans (smul_zero _)
  · intro u hu
    have h5 := PairAux.sum_inner_smul (stdOrthonormalBasis ℂ D)
      ((compCAR W.toCAR ι).a.comp D.subtype) ⟨u, hu⟩
    change _ = (compCAR W.toCAR ι).a u at h5
    change (compCAR W.toCAR ι).a u ψ = 0
    rw [← h5, sum_apply]
    exact Finset.sum_eq_zero fun m _ => by
      rw [smul_apply]
      exact (congrArg _ (h4 m)).trans (smul_zero _)

/-- **The gap for the Hamiltonian with pins minus the number of particles in the space.** -/
theorem gapped_model {γ : ℝ} (hγ : 0 < γ)
    (h : ∀ φ : FockSpace U, γ * (⟪φ, (hamiltonian (fockCAR U) T + numberOn (fockCAR U) D) φ⟫_ℂ).re ≤
      ‖(hamiltonian (fockCAR U) T + numberOn (fockCAR U) D) φ‖ ^ 2) {N : ℕ} {G : Submodule ℂ F}
    (hG : ∀ ψ, ψ ∈ G ↔ ψ ∈ W.sector N ∧ num W (fam ι b) ψ = (N : ℂ) • ψ ∧ Kop W ι T D ψ = 0) :
    Gapped (W.sector N) (Kop W ι T D - num W (fam ι b)) G.topologicalClosure.starProjection (-N)
      (min γ 1) :=
  gapped_of (fam_orthonormal ι b) (Kop_sa W ι T D)
    (fun ψ => by
      rw [Kop_re]; exact add_nonneg (ham_pos W ι T ψ) (numberOn_pos W ι D ψ)) hγ
    (gap_transfer T D h (compCAR W.toCAR ι)) (Kop_comm W ι b T D) (fun _ hψ => Kop_mem W ι b T D hψ) hG

end Ops

/-! ### Sums of squares as integrals -/

section Integral

variable {F V κ X : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype κ] [MeasurableSpace X]

/-- The form `(s, t) ↦ A(s)* A(t)`. -/
def sqForm (A : V →ₗ⋆[ℂ] (F →L[ℂ] F)) : V →ₗ[ℂ] V →ₗ⋆[ℂ] (F →L[ℂ] F) :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun s t => adjoint (A s) * A t)
    (fun s s' t => by rw [map_add, map_add, add_mul])
    (fun z s t => by
      rw [LinearMap.map_smulₛₗ, LinearIsometryEquiv.map_smulₛₗ, Complex.conj_conj, smul_mul_assoc]
      rfl)
    (fun s t t' => by rw [map_add, mul_add])
    (fun z s t => by rw [LinearMap.map_smulₛₗ, mul_smul_comm])

/-- A sum of squares over an orthonormal basis is an integral over a resolution of the identity. -/
theorem sum_sq_integral (A : V →ₗ⋆[ℂ] (F →L[ℂ] F)) (e : OrthonormalBasis κ ℂ V) (μ : Measure X)
    (v : X → V) (r : ℂ) (hint : ∀ w w', Integrable (fun x => ⟪w, v x⟫_ℂ * ⟪v x, w'⟫_ℂ) μ)
    (hres : ∀ w w', r * ∫ x, ⟪w, v x⟫_ℂ * ⟪v x, w'⟫_ℂ ∂μ = ⟪w, w'⟫_ℂ) :
    Integrable (fun x => adjoint (A (v x)) * A (v x)) μ ∧
      ∑ m, adjoint (A (e m)) * A (e m) = r • ∫ x, adjoint (A (v x)) * A (v x) ∂μ := by
  classical
  have hexp : ∀ x, adjoint (A (v x)) * A (v x) =
      ∑ j, ∑ k, (⟪e j, v x⟫_ℂ * ⟪v x, e k⟫_ℂ) • sqForm A (e j) (e k) := fun x => by
    refine (PairAux.form_expand e (sqForm A) (v x) (v x)).trans ?_
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]
  simp only [hexp]
  have h1 : ∀ j k, Integrable (fun x => (⟪e j, v x⟫_ℂ * ⟪v x, e k⟫_ℂ) • sqForm A (e j) (e k)) μ :=
    fun j k => (hint _ _).smul_const _
  refine ⟨integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => h1 j k, ?_⟩
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => h1 j k, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => h1 j k, Finset.smul_sum]
  have hk : ∀ k, r • ∫ x, (⟪e j, v x⟫_ℂ * ⟪v x, e k⟫_ℂ) • sqForm A (e j) (e k) ∂μ =
      if j = k then sqForm A (e j) (e k) else 0 := fun k => by
    rw [integral_smul_const, smul_smul, hres, orthonormal_iff_ite.mp e.orthonormal j k, ite_smul,
      one_smul, zero_smul]
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j)]
  rfl

end Integral

end Transfer

/-! ### The frames of a line and of the twisted line -/

namespace Transfer

section Frames

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

/-- In every trivialization the components in the unit frame are the components of the section, up to a
factor whose square is the weight. -/
theorem flat_eq (M : LineData X) {i : M.E.ι} {x : X} (hx : x ∈ (M.E.chart i).source) :
    ∃ q : ℂ, q ≠ 0 ∧ ‖q‖ ^ 2 = M.w.w i x ∧ ∀ s, M.E.IsSection s → M.flat s x = q * s i x := by
  have hj := M.j_mem x
  have hw := M.w.pos (M.j x) x hj
  refine ⟨(√(M.w.w (M.j x) x) : ℂ) * M.E.g (M.j x) i x, ?_, ?_, fun s hs => ?_⟩
  · exact mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 hw).ne') (M.E.g_ne _ _ x ⟨hj, hx⟩)
  · rw [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hw.le,
      M.w.change _ _ x ⟨hj, hx⟩]
  · rw [LineData.flat, hs.change _ _ x ⟨hj, hx⟩, mul_assoc]

/-- The product of two sections in the unit frame is their Hermitian product. -/
theorem flat_mul (M : LineData X) {s t : M.E.ι → X → ℂ} (hs : M.E.IsSection s) (ht : M.E.IsSection t)
    (x : X) : conj (M.flat s x) * M.flat t x = M.w.ip s t x := by
  obtain ⟨q, -, hq, h⟩ := flat_eq M (M.E.idx_mem x)
  rw [h s hs, h t ht, HolLine.HermWeight.ip, ← hq, map_mul, ofReal_pow, ← conj_mul']
  ring

variable {M : LineData X} {a : closedForms X}

/-- The components of a section in the twisted line. -/
theorem twist_eq (Tw : M.Twist a) {i : M.E.ι} {i' : Tw.M'.E.ι} {x : X}
    (hx : x ∈ (M.E.chart i).source) (hx' : x ∈ (Tw.M'.E.chart i').source) :
    ∃ m : ℂ, m ≠ 0 ∧ M.w.w i x = Tw.M'.w.w i' x * ‖m‖ ^ 2 ∧
      ∀ s, M.E.IsSection s → Tw.T s i' x = m * s i x := by
  obtain ⟨q, hq0, hq, h⟩ := flat_eq M hx
  obtain ⟨q', hq0', hq', h'⟩ := flat_eq Tw.M' hx'
  have hφ : Tw.φ x ≠ 0 := norm_ne_zero_iff.1 (by rw [Tw.φ_norm]; exact one_ne_zero)
  refine ⟨Tw.φ x * q / q', div_ne_zero (mul_ne_zero hφ hq0) hq0', ?_, fun s hs => ?_⟩
  · have h1 : ‖q'‖ ≠ 0 := norm_ne_zero_iff.2 hq0'
    rw [← hq, ← hq', norm_div, norm_mul, Tw.φ_norm]
    field_simp
  · have h1 := Tw.flat_T s hs x
    rw [h s hs, h' _ (Tw.sec s hs)] at h1
    field_simp
    linear_combination h1

/-- **The pair map of the twisted line** is the pair map of the line, up to a factor. -/
theorem wronsk [IsManifold 𝓘(ℂ) ω X] (Tw : M.Twist a) (h : SurfMetric X) {i : M.E.ι} {i' : Tw.M'.E.ι}
    {x : X} (hx : x ∈ (M.E.chart i).source) (hx' : x ∈ (Tw.M'.E.chart i').source) :
    ∃ ρ : ℂ, ‖ρ‖ ^ 2 * (M.w.w i x ^ 2 / h.dens (M.E.chart i) (M.E.chart i x)) =
        Tw.M'.w.w i' x ^ 2 / h.dens (Tw.M'.E.chart i') (Tw.M'.E.chart i' x) ∧
      ∀ s t, M.IsTwisted a s → M.IsTwisted a t →
        s i x * dC (fun z => t i ((M.E.chart i).symm z)) (M.E.chart i x) -
          t i x * dC (fun z => s i ((M.E.chart i).symm z)) (M.E.chart i x) =
        ρ * HolLine.wronskian (Tw.T s) (Tw.T t) i' x := by
  have hc := M.E.chart_hol i
  have hc' := Tw.M'.E.chart_hol i'
  obtain ⟨m, hm0, hm, hT⟩ := twist_eq Tw hx hx'
  have hφ : DifferentiableAt ℂ (fun z => Tw.M'.E.chart i' ((M.E.chart i).symm z)) (M.E.chart i x) :=
    (trans_analyticAt hc hc' hx hx').differentiableAt
  set p := deriv (fun z => Tw.M'.E.chart i' ((M.E.chart i).symm z)) (M.E.chart i x) with hp
  have hp0 : p ≠ 0 := deriv_trans_ne_zero hc hc' hx hx'
  have hd := h.pos _ hc _ ((M.E.chart i).map_source hx)
  have hd' := h.pos _ hc' _ ((Tw.M'.E.chart i').map_source hx')
  refine ⟨p / m ^ 2, ?_, fun s t hs ht => ?_⟩
  · have h1 : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp0
    have h2 : ‖m‖ ≠ 0 := norm_ne_zero_iff.2 hm0
    rw [hm, h.change _ _ hc hc' x ⟨hx, hx'⟩, ← hp, norm_div, norm_pow]
    field_simp
  · -- the derivative of a component in the twisted line
    have hol : ∀ s, M.IsTwisted a s → Tw.M'.E.IsHol (Tw.T s) := fun s hs => (Tw.hol s hs.1).2 hs
    have hD : ∀ s, M.IsTwisted a s →
        dC (fun z => Tw.T s i' ((Tw.M'.E.chart i').symm (Tw.M'.E.chart i' ((M.E.chart i).symm z))))
          (M.E.chart i x) =
        p * deriv (fun z => Tw.T s i' ((Tw.M'.E.chart i').symm z)) (Tw.M'.E.chart i' x) := by
      intro s hs
      have h1 : DifferentiableAt ℂ (fun z => Tw.T s i' ((Tw.M'.E.chart i').symm z))
          (Tw.M'.E.chart i' ((M.E.chart i).symm (M.E.chart i x))) := by
        rw [(M.E.chart i).left_inv hx]; exact (hol s hs).differentiableAt hx'
      rw [dC_comp_hol (F := fun z => Tw.T s i' ((Tw.M'.E.chart i').symm z))
        (h1.restrictScalars ℝ) hφ, dC_of_hol h1, (M.E.chart i).left_inv hx]
    rw [HolLine.wronskian_of_mem _ _ hx', hT s hs.1, hT t ht.1]
    by_cases hz : ∃ s₀, M.IsTwisted a s₀ ∧ s₀ i x ≠ 0
    · obtain ⟨s₀, hs₀, hne⟩ := hz
      -- the factor is a smooth function near the point
      set G : ℂ → ℂ := fun z => Tw.T s₀ i' ((Tw.M'.E.chart i').symm (Tw.M'.E.chart i' ((M.E.chart i).symm z)))
        with hG
      set S₀ : ℂ → ℂ := fun z => s₀ i ((M.E.chart i).symm z) with hS₀
      have hGd : DifferentiableAt ℝ G (M.E.chart i x) := by
        have h1 : DifferentiableAt ℂ (fun z => Tw.T s₀ i' ((Tw.M'.E.chart i').symm z))
            (Tw.M'.E.chart i' ((M.E.chart i).symm (M.E.chart i x))) := by
          rw [(M.E.chart i).left_inv hx]; exact (hol s₀ hs₀).differentiableAt hx'
        exact (DifferentiableAt.comp (g := fun z => Tw.T s₀ i' ((Tw.M'.E.chart i').symm z))
          (f := fun z => Tw.M'.E.chart i' ((M.E.chart i).symm z)) (M.E.chart i x) h1 hφ).restrictScalars ℝ
      have hSd : DifferentiableAt ℝ S₀ (M.E.chart i x) := hs₀.1.differentiableAt i hx
      have hS0 : S₀ (M.E.chart i x) ≠ 0 := by
        simp only [hS₀, (M.E.chart i).left_inv hx]; exact hne
      have hQd : DifferentiableAt ℝ (fun z => G z * (S₀ z)⁻¹) (M.E.chart i x) := hGd.mul (hSd.inv hS0)
      have hQ : G (M.E.chart i x) * (S₀ (M.E.chart i x))⁻¹ = m := by
        simp only [hG, hS₀, (M.E.chart i).left_inv hx, (Tw.M'.E.chart i').left_inv hx']
        rw [hT s₀ hs₀.1, mul_assoc, mul_inv_cancel₀ hne, mul_one]
      have key : ∀ s, M.IsTwisted a s →
          p * deriv (fun z => Tw.T s i' ((Tw.M'.E.chart i').symm z)) (Tw.M'.E.chart i' x) =
            dC (fun z => G z * (S₀ z)⁻¹) (M.E.chart i x) * s i x +
              m * dC (fun z => s i ((M.E.chart i).symm z)) (M.E.chart i x) := by
        intro s hs
        rw [← hD s hs]
        have hev : (fun z => Tw.T s i'
              ((Tw.M'.E.chart i').symm (Tw.M'.E.chart i' ((M.E.chart i).symm z)))) =ᶠ[𝓝 (M.E.chart i x)]
            fun z => (G z * (S₀ z)⁻¹) * s i ((M.E.chart i).symm z) := by
          filter_upwards [ev_trans (c' := Tw.M'.E.chart i') hx hx',
            hSd.continuousAt.eventually_ne hS0] with z hz hz0
          obtain ⟨m', -, -, hT'⟩ := twist_eq Tw hz.1.1 hz.1.2
          have hz0' : s₀ i ((M.E.chart i).symm z) ≠ 0 := hz0
          simp only [hG, hS₀, hz.2]
          rw [hT' s hs.1, hT' s₀ hs₀.1]
          field_simp
        rw [dC_congr hev, dC_mul hQd (hs.1.differentiableAt i hx), hQ, (M.E.chart i).left_inv hx]
      have k1 := key s hs
      have k2 := key t ht
      field_simp
      linear_combination (t i x) * k1 - (s i x) * k2
    · push Not at hz
      rw [hz s hs, hz t ht]
      ring

/-- Vanishing to the order `m` is a condition on the analytic order. -/
theorem vanishTo_iff (M : LineData X) {s : M.E.ι → X → ℂ} (hs : M.E.IsHol s) (p : X) (m : ℕ) :
    M.VanishTo s p m ↔ (m : ℕ∞) ≤ M.E.ordAt s p := by
  have hp := M.E.idx_mem p
  set c := M.E.chart (M.E.idx p) with hc
  have hA : AnalyticAt ℂ (fun z => s (M.E.idx p) (c.symm z)) (c p) :=
    HolLine.Vanish.analyticAt_comp hs hp
  -- the condition in the coordinate
  have h1 : M.VanishTo s p m ↔
      (fun z => s (M.E.idx p) (c.symm z)) =O[𝓝 (c p)] fun z => (z - c p) ^ m := by
    constructor
    · intro h
      have h2 : Filter.Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
        have := c.continuousAt_symm (c.map_source hp)
        rwa [ContinuousAt, c.left_inv hp] at this
      refine (Asymptotics.IsBigO.comp_tendsto h h2).congr' (Filter.EventuallyEq.refl _ _) ?_
      filter_upwards [c.open_target.mem_nhds (c.map_source hp)] with z hz
      simp only [Function.comp_apply]
      rw [← hc, c.right_inv hz]
    · intro h
      refine (Asymptotics.IsBigO.comp_tendsto h (c.continuousAt hp)).congr' ?_
        (Filter.EventuallyEq.refl _ _)
      filter_upwards [c.open_source.mem_nhds hp] with y hy
      simp only [Function.comp_apply]
      rw [c.left_inv hy]
  rw [h1, HolLine.ordAt, natCast_le_analyticOrderAt hA]
  constructor
  · intro h
    by_contra hcon
    rw [← natCast_le_analyticOrderAt hA, not_le] at hcon
    have hne : analyticOrderAt (fun z => s (M.E.idx p) (c.symm z)) (c p) ≠ ⊤ := hcon.ne_top
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne
    rw [← hn, Nat.cast_lt] at hcon
    obtain ⟨g, hg, hg0, hev⟩ := (hA.analyticOrderAt_eq_natCast).1 hn.symm
    -- then `(z - p)ⁿ` is at most a multiple of `(z - p)ᵐ`, with `n < m`
    have h2 : (fun z : ℂ => (z - c p) ^ n) =O[𝓝 (c p)] fun z => (z - c p) ^ m := by
      have h3 : (fun z => (g z)⁻¹) =O[𝓝 (c p)] fun _ => (1 : ℂ) :=
        ((hg.continuousAt.inv₀ hg0).norm.isBoundedUnder_le).isBigO_one ℂ
      refine (h3.mul h).congr' ?_ (by simp)
      filter_upwards [hev, hg.continuousAt.eventually_ne hg0] with z hz hz0
      rw [hz, smul_eq_mul]
      field_simp
    have h4 : (fun z : ℂ => (z - c p) ^ m) =o[𝓝 (c p)] fun z => (z - c p) ^ n := by
      have h5 := (Asymptotics.isLittleO_pow_pow (𝕜 := ℂ) hcon).comp_tendsto
        (show Filter.Tendsto (fun z : ℂ => z - c p) (𝓝 (c p)) (𝓝 0) by
          have : ContinuousAt (fun z : ℂ => z - c p) (c p) := by fun_prop
          simpa [ContinuousAt] using this)
      exact h5
    have h6 := h2.trans_isLittleO h4
    have h7 : ∀ᶠ z in 𝓝[≠] (c p), (z - c p) ^ n = 0 := by
      have h8 := (Asymptotics.isLittleO_irrefl' (l := 𝓝[≠] (c p)) (f' := fun z : ℂ => (z - c p) ^ n)
        (Filter.Eventually.frequently ?_))
      · exact absurd (h6.mono nhdsWithin_le_nhds) h8
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact norm_ne_zero_iff.2 (pow_ne_zero _ (sub_ne_zero.2 hz))
    obtain ⟨z, hz, hz'⟩ := (h7.and self_mem_nhdsWithin).exists
    exact pow_ne_zero _ (sub_ne_zero.2 hz') hz
  · rintro ⟨g, hg, hev⟩
    have h3 : g =O[𝓝 (c p)] fun _ => (1 : ℂ) := (hg.continuousAt.norm.isBoundedUnder_le).isBigO_one ℂ
    refine ((Asymptotics.isBigO_refl (fun z : ℂ => (z - c p) ^ m) (𝓝 (c p))).mul h3).congr' ?_ (by simp)
    filter_upwards [hev] with z hz
    rw [hz, smul_eq_mul]

/-- Sections are measurable in the unit frame. -/
theorem flat_meas [BorelSpace X] (M : LineData X) {s : M.E.ι → X → ℂ} (hs : M.E.IsSection s) :
    Measurable (M.flat s) := by
  classical
  have : Finite (Set.range M.j) := M.j_fin
  refine JetAux.measurable_pieces (K := Set.range M.j) (κ := fun x => ⟨M.j x, x, rfl⟩) (fun k => ?_)
    (fun k => ((M.E.chart k).source).piecewise (fun x => (√(M.w.w k x) : ℂ) * s k x) fun _ => 0)
    (fun k => ?_) fun x => ?_
  · convert M.j_meas k using 1
    ext x
    simp [Subtype.ext_iff]
  · refine ContinuousOn.measurable_piecewise ?_ continuousOn_const
      (M.E.chart k).open_source.measurableSet
    exact (continuous_ofReal.comp_continuousOn
      (Real.continuous_sqrt.comp_continuousOn (M.w.w_continuousOn k))).mul (hs.continuousOn k)
  · rw [piecewise_eq_of_mem _ _ _ (M.j_mem x)]
    rfl

/-- Sections are bounded in the unit frame. -/
theorem flat_bdd [CompactSpace X] (M : LineData X) {s : M.E.ι → X → ℂ} (hs : M.E.IsSection s) :
    ∃ C : ℝ, ∀ x, ‖M.flat s x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (M.w.continuous_ip hs hs).continuousOn
  refine ⟨√C, fun x => Real.le_sqrt_of_sq_le ?_⟩
  have h1 := hC x (mem_univ x)
  rwa [← flat_mul M hs hs, norm_mul, RCLike.norm_conj, ← sq] at h1

end Frames

end Transfer

/-! ### The Hilbert spaces of the twisted line -/

namespace Transfer

/-- Hilbert spaces for the holomorphic sections of a line `𝓛` and of `𝓛² ⊗ K`, with the pair map. -/
structure Level {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    (M' : LineData X) (h' : SurfMetric X) where
  U : Type
  [nU : NormedAddCommGroup U]
  [iU : InnerProductSpace ℂ U]
  [dU : FiniteDimensional ℂ U]
  V : Type
  [nV : NormedAddCommGroup V]
  [iV : InnerProductSpace ℂ V]
  [dV : FiniteDimensional ℂ V]
  toU : U ≃ₗ[ℂ] HolLine.HolSpace M'.E
  innerU : ∀ s t, ⟪s, t⟫_ℂ = ∫ x, M'.w.ip (toU s).val (toU t).val x ∂M'.ν
  toV : V ≃ₗ[ℂ] HolLine.HolSpace M'.E.sqK
  innerV : ∀ s t, ⟪s, t⟫_ℂ = 2 * ∫ x, (M'.w.sqK h').ip (toV s).val (toV t).val x ∂M'.ν
  T : U →ₗ[ℂ] U →ₗ[ℂ] V
  T_eq : ∀ s t, (toV (T s t)).val = HolLine.wronskian (toU s).val (toU t).val

attribute [instance] Level.nU Level.iU Level.dU Level.nV Level.iV Level.dV

/-- The sections that vanish on `D`. -/
def Level.van {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    {M' : LineData X} {h' : SurfMetric X} (Lv : Level M' h') (D : X →₀ ℕ) : Submodule ℂ Lv.U :=
  (M'.E.vanish D).comap Lv.toU.toLinearMap

/-- The gap with pins for the twisted line, at every flux. -/
theorem exists_level (F2 : DbarL2Estimate) (A : ℝ) (k : ℕ) : ∃ γ L₀ : ℝ, 0 < γ ∧ 1 ≤ L₀ ∧
    ∀ (R : RefSurface) (M : MagLine R A), L₀ ≤ M.L → ∀ (a : closedForms R.X)
      (Tw : M.toLineData.Twist a),
      ∃ Lv : Level Tw.M' (M.h.scale (M.L ^ 2) (pow_pos M.L_pos 2)), ∀ D : R.X →₀ ℕ, D.degree = k →
        ∀ φ : FockSpace Lv.U,
          γ * (⟪φ, (hamiltonian (fockCAR Lv.U) Lv.T + numberOn (fockCAR Lv.U) (Lv.van D)ᗮ) φ⟫_ℂ).re ≤
            ‖(hamiltonian (fockCAR Lv.U) Lv.T + numberOn (fockCAR Lv.U) (Lv.van D)ᗮ) φ‖ ^ 2 := by
  obtain ⟨γ, L₀, δ₀, hγ, hL₀, hδ₀, H⟩ := pins_gap F2 A k
  refine ⟨γ, L₀, hγ, hL₀, fun R M hL a Tw => ?_⟩
  have hcurv := Tw.curv _ _ _ M.curv
  let S : SurfaceModel A := SurfaceModel.ofLine M.isArea M.geom M.L (pow_pos M.L_pos 2)
    (hL₀.trans hL) Tw.M'.E Tw.M'.w hcurv
  have hν : Tw.M'.ν = ENNReal.ofReal (M.L ^ 2 / (2 * Real.pi)) • M.area := Tw.ν_eq.trans M.ν_eq
  have hS : S.Near δ₀ := by
    refine S.near_mono hδ₀.le ?_
    intro i z hz
    have h1 := hcurv i z hz
    rw [sub_zero, add_zero]
    exact h1
  refine ⟨{
    U := S.U
    V := S.V
    toU := S.toU
    innerU := fun s t => ?_
    toV := S.toV
    innerV := fun s t => ?_
    T := S.T
    T_eq := S.T_eq }, fun D hD φ => H S hL hS D hD φ⟩
  · rw [hν]
    exact S.innerU s t
  · have h0 : 0 ≤ M.L ^ 2 / (2 * Real.pi) := by positivity
    have h1 : 2 * M.L ^ 2 / (2 * Real.pi) = 2 * (M.L ^ 2 / (2 * Real.pi)) := by ring
    have h2 : ⟪s, t⟫_ℂ = ∫ x : R.X, (Tw.M'.w.sqK (M.h.scale (M.L ^ 2) (pow_pos M.L_pos 2))).ip
        (S.toV s).val (S.toV t).val x ∂(ENNReal.ofReal (2 * M.L ^ 2 / (2 * Real.pi)) • M.area) :=
      S.innerV s t
    refine h2.trans ?_
    rw [hν, integral_smul_measure, integral_smul_measure, h1, ENNReal.toReal_ofReal h0,
      ENNReal.toReal_ofReal (mul_nonneg zero_le_two h0), real_smul, real_smul, ofReal_mul, ofReal_ofNat,
      mul_assoc]
    rfl

section Iso

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] [CompactSpace X]
  [BorelSpace X] {M : LineData X} {a : closedForms X} (Tw : M.Twist a) {h' : SurfMetric X}
  (Lv : Level Tw.M' h') [IsFiniteMeasure M.ν]

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure M.ν] in
theorem isHol (s : Lv.U) : Tw.M'.E.IsHol (Lv.toU s).val := HolLine.Vanish.isHol_val _

/-- A holomorphic section of the twisted line in the unit frame of the line itself. -/
def isoFun (s : Lv.U) (x : X) : ℂ := conj (Tw.φ x) * Tw.M'.flat (Lv.toU s).val x

theorem isoFun_memLp (s : Lv.U) : MemLp (isoFun Tw Lv s) 2 M.ν := by
  obtain ⟨C, hC⟩ := flat_bdd Tw.M' (isHol Tw Lv s).1
  refine MemLp.of_bound (((continuous_conj.measurable.comp Tw.φ_meas).mul
    (flat_meas Tw.M' (isHol Tw Lv s).1)).aestronglyMeasurable) C (Filter.Eventually.of_forall fun x => ?_)
  rw [isoFun, norm_mul, RCLike.norm_conj, Tw.φ_norm, one_mul]
  exact hC x

/-- The linear map from the holomorphic sections of the twisted line to the one-particle space. -/
def isoL : Lv.U →ₗ[ℂ] M.Space where
  toFun s := (isoFun_memLp Tw Lv s).toLp _
  map_add' s t := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => ?_)
    simp only [isoFun, LineData.flat, map_add, HolLine.HolSpace.val_add, Pi.add_apply]
    ring
  map_smul' z s := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => ?_)
    simp only [isoFun, LineData.flat, map_smul, HolLine.HolSpace.val_smul, Pi.smul_apply, smul_eq_mul]
    ring

theorem isoL_ae (s : Lv.U) : isoL Tw Lv s =ᵐ[M.ν] isoFun Tw Lv s := (isoFun_memLp Tw Lv s).coeFn_toLp

theorem isoL_inner (s t : Lv.U) : ⟪isoL Tw Lv s, isoL Tw Lv t⟫_ℂ = ⟪s, t⟫_ℂ := by
  rw [L2.inner_def, Lv.innerU, Tw.ν_eq]
  refine integral_congr_ae ?_
  filter_upwards [isoL_ae Tw Lv s, isoL_ae Tw Lv t] with x h1 h2
  rw [h1, h2, ← flat_mul Tw.M' (isHol Tw Lv s).1 (isHol Tw Lv t).1]
  have h3 : Tw.φ x * conj (Tw.φ x) = 1 := by
    rw [mul_conj', Tw.φ_norm]; norm_num
  simp only [isoFun, RCLike.inner_apply, map_mul, conj_conj]
  linear_combination (Tw.M'.flat (Lv.toU t).val x * conj (Tw.M'.flat (Lv.toU s).val x)) * h3

/-- The holomorphic sections of the twisted line are the lowest level at the flux `a`. -/
def iso : Lv.U →ₗᵢ[ℂ] M.Space := (isoL Tw Lv).isometryOfInner (isoL_inner Tw Lv)

theorem iso_ae (s : Lv.U) : iso Tw Lv s =ᵐ[M.ν] isoFun Tw Lv s := isoL_ae Tw Lv s

theorem exists_rep (s : Lv.U) : ∃ s₀, M.IsTwisted a s₀ ∧ Tw.T s₀ = (Lv.toU s).val ∧
    M.Rep a (iso Tw Lv s) s₀ := by
  obtain ⟨s₀, h1, h2⟩ := Tw.surj _ (isHol Tw Lv s).1
  have h3 : M.IsTwisted a s₀ := (Tw.hol s₀ h1).1 (h2 ▸ isHol Tw Lv s)
  refine ⟨s₀, h3, h2, h3, (iso_ae Tw Lv s).trans (Filter.Eventually.of_forall fun x => ?_)⟩
  rw [isoFun, ← h2, Tw.flat_T s₀ h1, ← mul_assoc, conj_mul', Tw.φ_norm]
  norm_num

theorem rep_iso {f : M.Space} {s₀ : M.E.ι → X → ℂ} (h : M.Rep a f s₀) :
    ∃ s : Lv.U, iso Tw Lv s = f ∧ (Lv.toU s).val = Tw.T s₀ := by
  have h1 : Tw.M'.E.IsHol (Tw.T s₀) := (Tw.hol s₀ h.1.1).2 h.1
  let t : HolLine.HolSpace Tw.M'.E := ⟨Tw.T s₀, h1⟩
  have h2 : (Lv.toU (Lv.toU.symm t)).val = Tw.T s₀ := by
    rw [LinearEquiv.apply_symm_apply]; rfl
  refine ⟨Lv.toU.symm t, ?_, h2⟩
  refine Lp.ext ((iso_ae Tw Lv _).trans (Filter.EventuallyEq.trans
    (Filter.Eventually.of_forall fun x => ?_) h.2.symm))
  rw [isoFun, h2, Tw.flat_T s₀ h.1.1, ← mul_assoc, conj_mul', Tw.φ_norm]
  norm_num

variable [IsManifold 𝓘(ℂ) ω X]

theorem iso_mem (D : X →₀ ℕ) (s : Lv.U) : iso Tw Lv s ∈ M.Uvan a D ↔ s ∈ Lv.van D := by
  have key : ∀ s₀, M.E.IsSection s₀ → Tw.T s₀ = (Lv.toU s).val →
      ((∀ p, M.VanishTo s₀ p (D p)) ↔ s ∈ Lv.van D) := fun s₀ h1 h2 => by
    change _ ↔ ∀ p, (D p : ℕ∞) ≤ Tw.M'.E.ordAt (Lv.toU s).val p
    refine forall_congr' fun p => ?_
    rw [← vanishTo_iff Tw.M' (isHol Tw Lv s), ← h2, Tw.van s₀ h1]
  rw [M.mem_Uvan_iff]
  constructor
  · rintro ⟨s₀, h1, h2⟩
    obtain ⟨t, h3, h4⟩ := rep_iso Tw Lv h1
    obtain rfl : t = s := (iso Tw Lv).injective h3
    exact (key s₀ h1.1.1 h4.symm).1 h2
  · intro h
    obtain ⟨s₀, h1, h2, h3⟩ := exists_rep Tw Lv s
    exact ⟨s₀, h3, (key s₀ h1.1 h2).2 h⟩

theorem iso_surj (D : X →₀ ℕ) {f : M.Space} (hf : f ∈ M.Uvan a D) : ∃ s : Lv.U, iso Tw Lv s = f := by
  obtain ⟨s₀, h1, -⟩ := (M.mem_Uvan_iff a D f).1 hf
  obtain ⟨s, h2, -⟩ := rep_iso Tw Lv h1
  exact ⟨s, h2⟩

theorem iso_mem_U (s : Lv.U) : iso Tw Lv s ∈ M.U a := by
  refine (iso_mem Tw Lv 0 s).2 fun p => ?_
  simp

/-- The value and the first derivative at a point, up to factors, are given by vectors for which the pair
map has the value of its image at the point. -/
theorem exists_pair {i : M.E.ι} {x : X} (hx : x ∈ (M.E.chart i).source) {u₀ u₁ : M.Space}
    (h0 : u₀ ∈ M.U a) (h1 : u₁ ∈ M.U a) (α β c : ℂ)
    (H : ∀ f s, M.Rep a f s → ⟪u₀, f⟫_ℂ = α * s i x ∧
      ⟪u₁, f⟫_ℂ = β * dC (fun z => s i ((M.E.chart i).symm z)) (M.E.chart i x) + c * s i x) :
    ∃ (p₀ p₁ : Lv.U) (v : Lv.V) (ρ : ℂ), iso Tw Lv p₀ = u₀ ∧ iso Tw Lv p₁ = u₁ ∧
      ‖ρ‖ ^ 2 * (M.w.w i x ^ 2 / h'.dens (M.E.chart i) (M.E.chart i x)) =
        Tw.M'.w.w (Tw.M'.E.idx x) x ^ 2 /
          h'.dens (Tw.M'.E.chart (Tw.M'.E.idx x)) (Tw.M'.E.chart (Tw.M'.E.idx x) x) ∧
      (∀ w, ⟪v, w⟫_ℂ = α * β * ρ * (Lv.toV w).val (Tw.M'.E.idx x) x) ∧
      ∀ s t, ⟪v, Lv.T s t⟫_ℂ = ⟪p₀, s⟫_ℂ * ⟪p₁, t⟫_ℂ - ⟪p₁, s⟫_ℂ * ⟪p₀, t⟫_ℂ := by
  obtain ⟨p₀, rfl⟩ := iso_surj Tw Lv 0 h0
  obtain ⟨p₁, rfl⟩ := iso_surj Tw Lv 0 h1
  obtain ⟨ρ, hρ, hw⟩ := wronsk Tw h' hx (Tw.M'.E.idx_mem x)
  let ℓ : Lv.V →ₗ[ℂ] ℂ :=
    { toFun := fun w => α * β * ρ * (Lv.toV w).val (Tw.M'.E.idx x) x
      map_add' := fun w w' => by
        rw [map_add, HolLine.HolSpace.val_add]
        exact mul_add _ _ _
      map_smul' := fun z w => by
        rw [map_smul, HolLine.HolSpace.val_smul]
        change α * β * ρ * (z * (Lv.toV w).val (Tw.M'.E.idx x) x) =
          z * (α * β * ρ * (Lv.toV w).val (Tw.M'.E.idx x) x)
        ring }
  have : CompleteSpace Lv.V := FiniteDimensional.complete ℂ _
  have hv : ∀ w, ⟪(InnerProductSpace.toDual ℂ Lv.V).symm (LinearMap.toContinuousLinearMap ℓ), w⟫_ℂ =
      α * β * ρ * (Lv.toV w).val (Tw.M'.E.idx x) x := fun w =>
    InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := w) (y := LinearMap.toContinuousLinearMap ℓ)
  refine ⟨p₀, p₁, _, ρ, rfl, rfl, hρ, hv, fun s t => ?_⟩
  obtain ⟨s₀, hs, hs', hsr⟩ := exists_rep Tw Lv s
  obtain ⟨t₀, ht, ht', htr⟩ := exists_rep Tw Lv t
  rw [hv, Lv.T_eq, ← hs', ← ht', ← (iso Tw Lv).inner_map_map p₀, ← (iso Tw Lv).inner_map_map p₁,
    ← (iso Tw Lv).inner_map_map p₁ s, ← (iso Tw Lv).inner_map_map p₀ t, (H _ _ hsr).1, (H _ _ hsr).2,
    (H _ _ htr).1, (H _ _ htr).2]
  linear_combination (-(α * β)) * hw s₀ t₀ hs ht

end Iso

end Transfer

/-- The density of the energy at a point: `2 a(u₀)* a(u₁)* a(u₁) a(u₀) - a(u₀)* a(u₀)`. -/
def energyAt {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep E F) (u₀ u₁ : E) : F →L[ℂ] F :=
  (2 : ℂ) • (W.cr u₀ * W.cr u₁ * W.a u₁ * W.a u₀) - W.cr u₀ * W.a u₀

/-! ### The energy and the ground space in the model -/

namespace Transfer

open ContinuousLinearMap (adjoint)

/-- The pair annihilator at a point. -/
theorem pairAnn_two {U V F : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (C : CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V) {p₀ p₁ : U} {v : V}
    (h : ∀ s t, ⟪v, T s t⟫_ℂ = ⟪p₀, s⟫_ℂ * ⟪p₁, t⟫_ℂ - ⟪p₁, s⟫_ℂ * ⟪p₀, t⟫_ℂ) :
    pairAnn C T v = C.a p₁ * C.a p₀ := by
  have hp : pairCoeff 0 0 1 = 1 := by simp [pairCoeff]
  have h1 := pairAnn_jet C T (fun j => if j = 0 then p₀ else p₁) 0 v fun s t => by
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ]
    simp [hp]
  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
  simp [hp]

/-- The number of particles in a subspace, in any orthonormal basis of the subspace. -/
theorem numberOn_eq {U F : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (C : CAR U F) (D : Submodule ℂ U) {k : ℕ} {e : Fin k → U} (he : Orthonormal ℂ e)
    (hm : ∀ j, e j ∈ D) (hs : ∀ x ∈ D, (∀ j, ⟪e j, x⟫_ℂ = 0) → x = 0) :
    numberOn C D = ∑ j, adjoint (C.a (e j)) * C.a (e j) := by
  let g : Fin k → D := fun j => ⟨e j, hm j⟩
  have hg : Orthonormal ℂ g := (D.subtypeₗᵢ.orthonormal_comp_iff).1 he
  have hsp : (Submodule.span ℂ (Set.range g))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    refine Subtype.ext (hs x x.2 fun j => ?_)
    have h2 : g j ∈ Submodule.span ℂ (Set.range g) := Submodule.subset_span (Set.mem_range_self j)
    have h3 : ⟪g j, x⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal h2 hx
    exact h3
  have h1 := PairAux.trace_basis (stdOrthonormalBasis ℂ D)
    (OrthonormalBasis.mkOfOrthogonalEqBot hg hsp) (sqForm (C.a.comp D.subtype))
  rw [OrthonormalBasis.coe_of_orthogonal_eq_bot_mk] at h1
  exact h1

section Ground

variable {R : RefSurface} {A : ℝ} {M : MagLine R A} {a : closedForms R.X}
  (Tw : M.toLineData.Twist a) (Lv : Level Tw.M' (M.h.scale (M.L ^ 2) (pow_pos M.L_pos 2)))
  [IsFiniteMeasure M.ν]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F)

/-- Normalized jets in the model: they resolve the identity. -/
theorem exists_njet {y : R.X} {u₀ u₁ : M.Space} (hj : M.NJet a y u₀ u₁) :
    ∃ (p₀ p₁ : Lv.U) (v : Lv.V), iso Tw Lv p₀ = u₀ ∧ iso Tw Lv p₁ = u₁ ∧
      (∀ s t, ⟪s, p₀⟫_ℂ * ⟪p₀, t⟫_ℂ = Tw.M'.w.ip (Lv.toU s).val (Lv.toU t).val y) ∧
      (∀ w w', ⟪w, v⟫_ℂ * ⟪v, w'⟫_ℂ =
        (Tw.M'.w.sqK (M.h.scale (M.L ^ 2) (pow_pos M.L_pos 2))).ip (Lv.toV w).val (Lv.toV w').val y) ∧
      ∀ s t, ⟪v, Lv.T s t⟫_ℂ = ⟪p₀, s⟫_ℂ * ⟪p₁, t⟫_ℂ - ⟪p₁, s⟫_ℂ * ⟪p₀, t⟫_ℂ := by
  obtain ⟨h0, h1, i, θ₀, θ₁, c, hy, hθ₀, hθ₁, H⟩ := hj
  obtain ⟨p₀, p₁, v, ρ, e0, e1, hρ, hv, hT⟩ := exists_pair Tw Lv hy h0 h1 _ _ c H
  have hw := M.w.pos i y hy
  have hd := M.h.pos _ (M.E.chart_hol i) _ ((M.E.chart i).map_source hy)
  have hL := pow_pos M.L_pos 2
  refine ⟨p₀, p₁, v, e0, e1, fun s t => ?_, fun w w' => ?_, hT⟩
  · obtain ⟨s₀, hs, hs', hsr⟩ := exists_rep Tw Lv s
    obtain ⟨t₀, ht, ht', htr⟩ := exists_rep Tw Lv t
    rw [← inner_conj_symm s, ← (iso Tw Lv).inner_map_map p₀ s, ← (iso Tw Lv).inner_map_map p₀ t, e0,
      (H _ _ hsr).1, (H _ _ htr).1, ← hs', ← ht', ← flat_mul Tw.M' (Tw.sec _ hs.1) (Tw.sec _ ht.1),
      Tw.flat_T _ hs.1, Tw.flat_T _ ht.1]
    have h2 : conj (Tw.φ y * M.flat s₀ y) * (Tw.φ y * M.flat t₀ y) =
        (conj (Tw.φ y) * Tw.φ y) * (conj (M.flat s₀ y) * M.flat t₀ y) := by
      rw [map_mul]; ring
    have h3 : (√(M.w.w i y) : ℂ) * (√(M.w.w i y) : ℂ) = (M.w.w i y : ℂ) := by
      rw [← ofReal_mul, Real.mul_self_sqrt hw.le]
    have h4 : conj θ₀ * θ₀ = 1 := by rw [conj_mul', hθ₀]; norm_num
    rw [h2, conj_mul', Tw.φ_norm, flat_mul M.toLineData hs.1 ht.1, M.w.ip_eq hs.1 ht.1 hy]
    simp only [map_mul, conj_ofReal, ofReal_one, one_pow, one_mul]
    linear_combination ((√(M.w.w i y) : ℂ) * (√(M.w.w i y) : ℂ) * (conj (s₀ i y) * t₀ i y)) * h4 +
      (conj (s₀ i y) * t₀ i y) * h3
  · rw [← inner_conj_symm w, hv, hv]
    set z : ℂ := θ₀ * (√(M.w.w i y) : ℂ) * (θ₁ * (√(M.w.w i y) : ℂ) *
      (√(2 / (M.L ^ 2 * M.h.dens (M.E.chart i) (M.E.chart i y))) : ℂ)) * ρ with hz
    have h2 : ‖z‖ ^ 2 = Tw.M'.w.w (Tw.M'.E.idx y) y ^ 2 * (2 / (M.L ^ 2 *
        M.h.dens (Tw.M'.E.chart (Tw.M'.E.idx y)) (Tw.M'.E.chart (Tw.M'.E.idx y) y))) := by
      change ‖ρ‖ ^ 2 * (M.w.w i y ^ 2 / (M.L ^ 2 * M.h.dens (M.E.chart i) (M.E.chart i y))) =
        Tw.M'.w.w (Tw.M'.E.idx y) y ^ 2 / (M.L ^ 2 *
          M.h.dens (Tw.M'.E.chart (Tw.M'.E.idx y)) (Tw.M'.E.chart (Tw.M'.E.idx y) y)) at hρ
      have h3 : ‖z‖ ^ 2 = 2 * (‖ρ‖ ^ 2 *
          (M.w.w i y ^ 2 / (M.L ^ 2 * M.h.dens (M.E.chart i) (M.E.chart i y)))) := by
        rw [hz]
        simp only [norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hθ₀, hθ₁]
        rw [Real.sq_sqrt hw.le, Real.sq_sqrt (by positivity)]
        ring
      rw [h3, hρ]
      ring
    have h5 : (Tw.M'.w.sqK (M.h.scale (M.L ^ 2) (pow_pos M.L_pos 2))).ip
        (Lv.toV w).val (Lv.toV w').val y = ((Tw.M'.w.w (Tw.M'.E.idx y) y ^ 2 * (2 / (M.L ^ 2 *
          M.h.dens (Tw.M'.E.chart (Tw.M'.E.idx y)) (Tw.M'.E.chart (Tw.M'.E.idx y) y))) : ℝ) : ℂ) *
        (conj ((Lv.toV w).val (Tw.M'.E.idx y) y) * (Lv.toV w').val (Tw.M'.E.idx y) y) := rfl
    rw [h5, ← h2, ofReal_pow, ← conj_mul', map_mul]
    ring

/-- The interaction and the number of particles of the space as integrals over the jets. -/
theorem energy_eq {κ : Type} [Fintype κ] (b : OrthonormalBasis κ ℂ Lv.U) {u : Fin 2 → R.X → M.Space}
    (hj : ∀ y, M.NJet a y (u 0 y) (u 1 y)) :
    ∫ y, energyAt W (u 0 y) (u 1 y) ∂M.ν =
      hamiltonian (compCAR W.toCAR (iso Tw Lv)) Lv.T - num W (fam (iso Tw Lv) b) ∧
    ∀ ψ, (∀ y, W.a (u 1 y) (W.a (u 0 y) ψ) = 0) →
      hamiltonian (compCAR W.toCAR (iso Tw Lv)) Lv.T ψ = 0 := by
  have hfin : IsFiniteMeasure Tw.M'.ν := by rw [Tw.ν_eq]; infer_instance
  choose p₀ p₁ v e0 e1 hU hV hT using fun y => exists_njet Tw Lv (hj y)
  have hP : ∀ y, pairAnnL (compCAR W.toCAR (iso Tw Lv)) Lv.T (v y) = W.a (u 1 y) * W.a (u 0 y) :=
    fun y => by
      rw [← e0 y, ← e1 y]
      exact pairAnn_two _ _ (hT y)
  obtain ⟨I1, E1⟩ := sum_sq_integral (compCAR W.toCAR (iso Tw Lv)).a b M.ν p₀ 1
    (fun w w' => by
      simp only [hU]
      rw [← Tw.ν_eq]
      exact HolLine.integrable_ip _ _ (isHol Tw Lv w).1 (isHol Tw Lv w').1)
    (fun w w' => by
      simp only [hU]
      rw [one_mul, Lv.innerU, Tw.ν_eq])
  obtain ⟨I2, E2⟩ := sum_sq_integral (pairAnnL (compCAR W.toCAR (iso Tw Lv)) Lv.T)
    (stdOrthonormalBasis ℂ Lv.V) M.ν v 2
    (fun w w' => by
      simp only [hV]
      rw [← Tw.ν_eq]
      exact HolLine.integrable_ip _ _ (HolLine.Vanish.isHol_val (Lv.toV w)).1
        (HolLine.Vanish.isHol_val (Lv.toV w')).1)
    (fun w w' => by
      simp only [hV]
      rw [Lv.innerV, Tw.ν_eq])
  have E1' : num W (fam (iso Tw Lv) b) = ∫ y, W.cr (u 0 y) * W.a (u 0 y) ∂M.ν := by
    rw [one_smul] at E1
    refine E1.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
    change adjoint (W.a (iso Tw Lv (p₀ y))) * W.a (iso Tw Lv (p₀ y)) = _
    rw [e0 y]
    rfl
  have I1' : Integrable (fun y => W.cr (u 0 y) * W.a (u 0 y)) M.ν := by
    refine I1.congr (Filter.Eventually.of_forall fun y => ?_)
    change adjoint (W.a (iso Tw Lv (p₀ y))) * W.a (iso Tw Lv (p₀ y)) = _
    rw [e0 y]
    rfl
  have hq : ∀ y, adjoint (pairAnnL (compCAR W.toCAR (iso Tw Lv)) Lv.T (v y)) *
      pairAnnL (compCAR W.toCAR (iso Tw Lv)) Lv.T (v y) =
        W.cr (u 0 y) * W.cr (u 1 y) * W.a (u 1 y) * W.a (u 0 y) := fun y => by
    rw [hP y, adjoint_mul', mul_assoc (W.cr (u 0 y) * W.cr (u 1 y))]
    rfl
  simp only [hq] at I2 E2
  have E2' : hamiltonian (compCAR W.toCAR (iso Tw Lv)) Lv.T =
      (2 : ℂ) • ∫ y, W.cr (u 0 y) * W.cr (u 1 y) * W.a (u 1 y) * W.a (u 0 y) ∂M.ν := E2
  constructor
  · simp only [energyAt]
    have I2' : Integrable (fun y => (2 : ℂ) • (W.cr (u 0 y) * W.cr (u 1 y) * W.a (u 1 y) * W.a (u 0 y)))
      M.ν := I2.smul (2 : ℂ)
    rw [integral_sub I2' I1', integral_smul, E1', E2']
  · intro ψ hψ
    rw [E2', smul_apply, ContinuousLinearMap.integral_apply I2]
    have h0 : ∀ y, (W.cr (u 0 y) * W.cr (u 1 y) * W.a (u 1 y) * W.a (u 0 y)) ψ = 0 := fun y => by
      simp only [mul_apply_eq_comp, hψ y, map_zero]
    simp only [h0, integral_zero, smul_zero]

omit [IsFiniteMeasure M.ν] in
/-- On the ground space the interaction vanishes at the normalized jets. -/
theorem njet_kill {y : R.X} {u₀ u₁ : M.Space} (hj : M.NJet a y u₀ u₁) {ψ : F}
    (h : ∀ i, ∀ x ∈ (M.E.chart i).source, ∀ u₀ u₁, M.IsJet a i x u₀ u₁ → W.a u₁ (W.a u₀ ψ) = 0) :
    W.a u₁ (W.a u₀ ψ) = 0 := by
  obtain ⟨h0, h1, i, θ₀, θ₁, c, hy, hθ₀, hθ₁, H⟩ := hj
  have hw := M.w.pos i y hy
  have hd := M.h.pos _ (M.E.chart_hol i) _ ((M.E.chart i).map_source hy)
  have hL := pow_pos M.L_pos 2
  have ht0 : θ₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hθ₀]; exact one_ne_zero)
  have ht1 : θ₁ ≠ 0 := norm_ne_zero_iff.1 (by rw [hθ₁]; exact one_ne_zero)
  have hsw : (√(M.w.w i y) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hw).ne'
  have hsd : (√(2 / (M.L ^ 2 * M.h.dens (M.E.chart i) (M.E.chart i y))) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  set α : ℂ := θ₀ * (√(M.w.w i y) : ℂ) with hα
  set β : ℂ := θ₁ * (√(M.w.w i y) : ℂ) *
    (√(2 / (M.L ^ 2 * M.h.dens (M.E.chart i) (M.E.chart i y))) : ℂ) with hβ
  have hα0 : α ≠ 0 := mul_ne_zero ht0 hsw
  have hβ0 : β ≠ 0 := mul_ne_zero (mul_ne_zero ht1 hsw) hsd
  have hJ : M.IsJet a i y (conj α⁻¹ • u₀) (conj β⁻¹ • (u₁ - conj (c / α) • u₀)) := by
    refine ⟨Submodule.smul_mem _ _ h0, Submodule.smul_mem _ _
      (Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ h0)), fun f s hf => ?_⟩
    obtain ⟨H0, H1⟩ := H f s hf
    rw [inner_smul_left, inner_smul_left, inner_sub_left, inner_smul_left, conj_conj, conj_conj,
      conj_conj, H0, H1]
    constructor
    · field_simp
    · field_simp
      ring
  have h2 := h i y hy _ _ hJ
  have h3 : W.a u₀ (W.a u₀ ψ) = 0 := congrArg (fun B : F →L[ℂ] F => B ψ) (a_sq W.toCAR u₀)
  rw [aW_smul, aW_smul, map_sub, aW_smul, smul_apply, smul_apply, map_smul, sub_apply, smul_apply, h3,
    smul_zero, sub_zero, smul_smul, conj_conj, conj_conj] at h2
  exact (smul_eq_zero.1 h2).resolve_left (mul_ne_zero (inv_ne_zero hβ0) (inv_ne_zero hα0))

/-- **The ground space** consists of the states with all `N` particles in the lowest level on which the
Hamiltonian with pins vanishes. -/
theorem mem_ground {κ : Type} [Fintype κ] (b : OrthonormalBasis κ ℂ Lv.U) {u : Fin 2 → R.X → M.Space}
    (hj : ∀ y, M.NJet a y (u 0 y) (u 1 y)) (D : R.X →₀ ℕ) (N : ℕ) (ψ : F) :
    ψ ∈ M.ground W a D N ↔ ψ ∈ W.sector N ∧ num W (fam (iso Tw Lv) b) ψ = (N : ℂ) • ψ ∧
      Kop W (iso Tw Lv) Lv.T (Lv.van D)ᗮ ψ = 0 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, num_of_kill (fam_orthonormal _ b) h1 fun g hg => h2 g ?_, ?_⟩
    · rw [Submodule.mem_orthogonal]
      intro f hf
      obtain ⟨s, rfl⟩ := iso_surj Tw Lv D hf
      rw [← sum_fam (iso Tw Lv) b s, sum_inner]
      exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_left, hg i, mul_zero]
    · rw [Kop, add_apply, (energy_eq Tw Lv W b hj).2 ψ fun y => njet_kill W (hj y) h3, zero_add,
        numberOn, sum_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      have h4 : W.a (iso Tw Lv (stdOrthonormalBasis ℂ ((Lv.van D)ᗮ : Submodule ℂ Lv.U) m)) ψ = 0 := by
        refine h2 _ ?_
        rw [Submodule.mem_orthogonal]
        intro f hf
        obtain ⟨s, rfl⟩ := iso_surj Tw Lv D hf
        rw [(iso Tw Lv).inner_map_map]
        exact Submodule.inner_right_of_mem_orthogonal ((iso_mem Tw Lv D s).1 hf)
          (stdOrthonormalBasis ℂ ((Lv.van D)ᗮ : Submodule ℂ Lv.U) m).2
      rw [mul_apply_eq_comp]
      exact (congrArg _ h4).trans (map_zero _)
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨k1, k2⟩ := Kop_ker W (iso Tw Lv) Lv.T _ h3
    refine ⟨h1, fun f hf => ?_, fun i x hx u₀ u₁ hJ => ?_⟩
    · obtain ⟨p, ⟨s, rfl⟩, q, hq, rfl⟩ :=
        (LinearMap.range (iso Tw Lv).toLinearMap).exists_add_mem_mem_orthogonal f
      have hs : s ∈ (Lv.van D)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro t ht
        have h4 := Submodule.inner_right_of_mem_orthogonal ((iso_mem Tw Lv D t).2 ht) hf
        have h5 : ⟪iso Tw Lv t, q⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal
          (K := LinearMap.range (iso Tw Lv).toLinearMap) ⟨t, rfl⟩ hq
        rw [inner_add_right, h5, add_zero] at h4
        exact ((iso Tw Lv).inner_map_map t s).symm.trans h4
      have h5 : W.a q ψ = 0 := kill_of_num (fam_orthonormal _ b) h1 h2 fun i =>
        Submodule.inner_right_of_mem_orthogonal
          (K := LinearMap.range (iso Tw Lv).toLinearMap) ⟨b i, rfl⟩ hq
      rw [map_add, add_apply, h5, add_zero]
      exact k2 s hs
    · obtain ⟨j0, j1, H⟩ := hJ
      obtain ⟨p₀, p₁, v, ρ, e0, e1, -, -, hT⟩ := exists_pair Tw Lv hx j0 j1 1 1 0 fun f s hf => by
        rw [one_mul, one_mul, zero_mul, add_zero]
        exact H f s hf
      have h4 := k1 v
      rw [pairAnn_two _ _ hT] at h4
      rw [← e0, ← e1]
      exact h4

end Ground

end Transfer

/-- **The Hamiltonian with a gap**, in terms of normalized jets `u i y` at all points and an orthonormal
basis `e j` of the complement of the sections that vanish on the divisor. -/
theorem exists_gapped (F2 : DbarL2Estimate) (A : ℝ) (k : ℕ) : ∃ δ L₀ : ℝ, 0 < δ ∧ 1 ≤ L₀ ∧
    ∀ (R : RefSurface) (M : MagLine R A), L₀ ≤ M.L →
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F)
      (a : closedForms R.X) (D : R.X →₀ ℕ), D.degree = k →
    ∀ (u : Fin 2 → R.X → M.Space), (∀ i, StronglyMeasurable (u i)) → (∃ C, ∀ i y, ‖u i y‖ ≤ C) →
      (∀ y, M.NJet a y (u 0 y) (u 1 y)) →
    ∀ e : Fin k → M.Space, Orthonormal ℂ e → (∀ j, e j ∈ M.U a) →
      (∀ f ∈ M.U a, f ∈ M.Uvan a D ↔ ∀ j, ⟪e j, f⟫_ℂ = 0) →
    ∀ N : ℕ, Gapped (W.sector N)
      ((∫ y, energyAt W (u 0 y) (u 1 y) ∂M.ν) + ∑ j, W.cr (e j) * W.a (e j)) (M.P W a D N) (-N) δ := by
  obtain ⟨γ, L₀, hγ, hL₀, H⟩ := Transfer.exists_level F2 A k
  refine ⟨min γ 1, L₀, lt_min hγ one_pos, hL₀, ?_⟩
  intro R M hL F _ _ _ W a D hD u _ _ hj e he heU heD N
  obtain ⟨Tw⟩ := M.toLineData.exists_twist a
  obtain ⟨Lv, hgap⟩ := H R M hL a Tw
  have : IsFiniteMeasure M.area := M.h.finite_area M.isArea
  have : IsFiniteMeasure M.ν := by
    rw [M.ν_eq]; exact M.area.smul_finite ENNReal.ofReal_ne_top
  let b := stdOrthonormalBasis ℂ Lv.U
  -- the pins in the model
  choose p hp using fun j => Transfer.iso_surj Tw Lv 0 (heU j)
  have h1 : Orthonormal ℂ p := by
    refine ((Transfer.iso Tw Lv).orthonormal_comp_iff).1 ?_
    have h2 : (Transfer.iso Tw Lv) ∘ p = e := funext hp
    rw [h2]
    exact he
  have h3 : ∀ s, s ∈ Lv.van D ↔ ∀ j, ⟪p j, s⟫_ℂ = 0 := fun s => by
    rw [← Transfer.iso_mem Tw Lv D s, heD _ (Transfer.iso_mem_U Tw Lv s)]
    refine forall_congr' fun j => ?_
    rw [← hp j, (Transfer.iso Tw Lv).inner_map_map]
  have h4 := Transfer.numberOn_eq (compCAR W.toCAR (Transfer.iso Tw Lv)) (Lv.van D)ᗮ h1
    (fun j => by
      rw [Submodule.mem_orthogonal']
      exact fun s hs => (h3 s).1 hs j)
    (fun x hx h => by
      have h5 := Submodule.inner_right_of_mem_orthogonal ((h3 x).2 h) hx
      exact inner_self_eq_zero.1 h5)
  have h5 : ∑ j, W.cr (e j) * W.a (e j) =
      numberOn (compCAR W.toCAR (Transfer.iso Tw Lv)) (Lv.van D)ᗮ := by
    rw [h4]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hp j]
    rfl
  have h6 : (∫ y, energyAt W (u 0 y) (u 1 y) ∂M.ν) + ∑ j, W.cr (e j) * W.a (e j) =
      Transfer.Kop W (Transfer.iso Tw Lv) Lv.T (Lv.van D)ᗮ -
        Transfer.num W (Transfer.fam (Transfer.iso Tw Lv) b) := by
    rw [(Transfer.energy_eq Tw Lv W b hj).1, h5, Transfer.Kop]
    abel
  rw [h6]
  exact Transfer.gapped_model W (Transfer.iso Tw Lv) b Lv.T _ hγ (hgap D hD)
    (Transfer.mem_ground Tw Lv W b hj D N)

end LaughlinBerry
