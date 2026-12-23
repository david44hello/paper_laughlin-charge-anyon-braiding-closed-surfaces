-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Fock
public import LaughlinGap.Exterior

@[expose] public section

/-!
# Existence of Fock representations and of second quantizations

* `exists_fockRep`: every Hilbert space has a Fock representation.
* `exists_lift`: every unitary of the one-particle space has a second quantization, and it is unique.
* `Lift.exists_equiv`: two Fock representations of the same space are unitarily equivalent.
* `IsLift.conj_a`, `IsLift.conj`: conjugation with a second quantization transforms the annihilation
  operators and the algebras.
-/

open scoped InnerProductSpace

noncomputable section

namespace LaughlinBerry

/-! ### The inner product on the exterior algebra of a space of any dimension

Every element of the exterior algebra comes from a finite-dimensional subspace. The inner products of
the finite-dimensional Fock spaces are compatible, so they define an inner product on the union. -/

namespace Lift

open LaughlinGap

section Gram

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The inclusion of the exterior algebra of a subspace. -/
def inc (S : Submodule ℂ E) : ExteriorAlgebra ℂ S →ₐ[ℂ] ExteriorAlgebra ℂ E :=
  ExteriorAlgebra.map S.subtype

theorem inc_injective (S : Submodule ℂ E) : Function.Injective (inc S) :=
  ExteriorAlgebra.map_injective_field S.ker_subtype

theorem inc_ι (S : Submodule ℂ E) (u : S) :
    inc S (ExteriorAlgebra.ι ℂ u) = ExteriorAlgebra.ι ℂ (u : E) :=
  ExteriorAlgebra.map_apply_ι _ _

/-- The inclusion for two nested subspaces. -/
def inc₂ {S T : Submodule ℂ E} (h : S ≤ T) : ExteriorAlgebra ℂ S →ₐ[ℂ] ExteriorAlgebra ℂ T :=
  ExteriorAlgebra.map (Submodule.inclusion h)

theorem inc_inc₂ {S T : Submodule ℂ E} (h : S ≤ T) (x : ExteriorAlgebra ℂ S) :
    inc T (inc₂ h x) = inc S x :=
  AlgHom.congr_fun (ExteriorAlgebra.map_comp_map (Submodule.inclusion h) T.subtype) x

/-- An isometry of finite-dimensional spaces preserves the inner product of the exterior algebras. -/
theorem fockCore_map {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (j : U →ₗ[ℂ] V) (hj : ∀ u u', ⟪j u, j u'⟫_ℂ = ⟪u, u'⟫_ℂ) (x y : ExteriorAlgebra ℂ U) :
    (fockCore V).inner (ExteriorAlgebra.map j x) (ExteriorAlgebra.map j y) =
      (fockCore U).inner x y := by
  have h1 : (LinearMap.adjoint j).comp j = LinearMap.id := by
    refine LinearMap.ext fun u => ext_inner_right ℂ fun u' => ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, hj, LinearMap.id_apply]
  have h2 : wedgeMap (LinearMap.adjoint j) (wedgeMap j y) = y := by
    refine (ExteriorAux.wedgeMap_comp (LinearMap.adjoint j) j y).trans ?_
    rw [h1]
    exact AlgHom.congr_fun (ExteriorAlgebra.map_id (R := ℂ) (M := U)) y
  exact (ExteriorAux.inner_wedgeMap_left j x (wedgeMap j y)).trans
    (congrArg (fun z : FockSpace U => (fockCore U).inner x z) h2)

theorem inner_inc₂ {S T : Submodule ℂ E} [FiniteDimensional ℂ S] [FiniteDimensional ℂ T] (h : S ≤ T)
    (x y : ExteriorAlgebra ℂ S) :
    (fockCore T).inner (inc₂ h x) (inc₂ h y) = (fockCore S).inner x y :=
  fockCore_map (Submodule.inclusion h) (fun _ _ => rfl) x y

theorem range_mono {S T : Submodule ℂ E} (h : S ≤ T) {x : ExteriorAlgebra ℂ E}
    (hx : x ∈ (inc S).range) : x ∈ (inc T).range := by
  obtain ⟨x', rfl⟩ := hx
  exact ⟨inc₂ h x', inc_inc₂ h x'⟩

/-- Every element comes from a finite-dimensional subspace. -/
theorem exists_mem_range (x : ExteriorAlgebra ℂ E) :
    ∃ S : Submodule ℂ E, FiniteDimensional ℂ S ∧ x ∈ (inc S).range := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => exact ⟨⊥, inferInstance, Subalgebra.algebraMap_mem _ r⟩
  | ι u =>
    exact ⟨ℂ ∙ u, inferInstance, ExteriorAlgebra.ι ℂ ⟨u, Submodule.mem_span_singleton_self u⟩,
      inc_ι _ _⟩
  | mul x y hx hy =>
    obtain ⟨S, hS, hx⟩ := hx
    obtain ⟨T, hT, hy⟩ := hy
    exact ⟨S ⊔ T, inferInstance, Subalgebra.mul_mem _ (range_mono le_sup_left hx)
      (range_mono le_sup_right hy)⟩
  | add x y hx hy =>
    obtain ⟨S, hS, hx⟩ := hx
    obtain ⟨T, hT, hy⟩ := hy
    exact ⟨S ⊔ T, inferInstance, Subalgebra.add_mem _ (range_mono le_sup_left hx)
      (range_mono le_sup_right hy)⟩

/-- A vector and three elements come from one finite-dimensional subspace. -/
theorem exists_common (u : E) (x y z : ExteriorAlgebra ℂ E) :
    ∃ (S : Submodule ℂ E) (_ : FiniteDimensional ℂ S) (u' : S) (x' y' z' : ExteriorAlgebra ℂ S),
      (u' : E) = u ∧ inc S x' = x ∧ inc S y' = y ∧ inc S z' = z := by
  obtain ⟨S₁, h₁, hx⟩ := exists_mem_range x
  obtain ⟨S₂, h₂, hy⟩ := exists_mem_range y
  obtain ⟨S₃, h₃, hz⟩ := exists_mem_range z
  obtain ⟨x', hx'⟩ := range_mono (T := (ℂ ∙ u) ⊔ (S₁ ⊔ (S₂ ⊔ S₃)))
    (le_sup_left.trans le_sup_right) hx
  obtain ⟨y', hy'⟩ := range_mono (T := (ℂ ∙ u) ⊔ (S₁ ⊔ (S₂ ⊔ S₃)))
    ((le_sup_left.trans le_sup_right).trans le_sup_right) hy
  obtain ⟨z', hz'⟩ := range_mono (T := (ℂ ∙ u) ⊔ (S₁ ⊔ (S₂ ⊔ S₃)))
    ((le_sup_right.trans le_sup_right).trans le_sup_right) hz
  exact ⟨_, inferInstance, ⟨u, le_sup_left (α := Submodule ℂ E)
    (Submodule.mem_span_singleton_self u)⟩, x', y', z', rfl, hx', hy', hz'⟩

theorem exists_pair (x y : ExteriorAlgebra ℂ E) :
    ∃ (S : Submodule ℂ E) (_ : FiniteDimensional ℂ S) (x' y' : ExteriorAlgebra ℂ S),
      inc S x' = x ∧ inc S y' = y := by
  obtain ⟨S, hS, -, x', y', -, -, hx, hy, -⟩ := exists_common 0 x y 0
  exact ⟨S, hS, x', y', hx, hy⟩

/-- The inner product of two elements, computed in a finite-dimensional subspace. -/
def gram (x y : ExteriorAlgebra ℂ E) : ℂ :=
  have := (exists_pair x y).choose_spec.choose
  (fockCore (exists_pair x y).choose).inner (exists_pair x y).choose_spec.choose_spec.choose
    (exists_pair x y).choose_spec.choose_spec.choose_spec.choose

/-- It does not depend on the subspace. -/
theorem gram_inc (S : Submodule ℂ E) [FiniteDimensional ℂ S] (x y : ExteriorAlgebra ℂ S) :
    gram (inc S x) (inc S y) = (fockCore S).inner x y := by
  let T := (exists_pair (inc S x) (inc S y)).choose
  have hT : FiniteDimensional ℂ T := (exists_pair (inc S x) (inc S y)).choose_spec.choose
  let x' : ExteriorAlgebra ℂ T := (exists_pair (inc S x) (inc S y)).choose_spec.choose_spec.choose
  let y' : ExteriorAlgebra ℂ T :=
    (exists_pair (inc S x) (inc S y)).choose_spec.choose_spec.choose_spec.choose
  have hx : inc T x' = inc S x :=
    (exists_pair (inc S x) (inc S y)).choose_spec.choose_spec.choose_spec.choose_spec.1
  have hy : inc T y' = inc S y :=
    (exists_pair (inc S x) (inc S y)).choose_spec.choose_spec.choose_spec.choose_spec.2
  change (fockCore T).inner x' y' = _
  have h1 : ∀ {s : ExteriorAlgebra ℂ S} {t : ExteriorAlgebra ℂ T}, inc T t = inc S s →
      inc₂ (le_sup_left : T ≤ T ⊔ S) t = inc₂ (le_sup_right : S ≤ T ⊔ S) s := fun h =>
    inc_injective (T ⊔ S) (by rw [inc_inc₂, inc_inc₂, h])
  rw [← inner_inc₂ (le_sup_left : T ≤ T ⊔ S), h1 hx, h1 hy, inner_inc₂]

variable (E) in
/-- The inner product on the exterior algebra. -/
@[instance_reducible]
def core : InnerProductSpace.Core ℂ (ExteriorAlgebra ℂ E) where
  inner := gram
  conj_inner_symm x y := by
    obtain ⟨S, hS, x, y, rfl, rfl⟩ := exists_pair x y
    rw [gram_inc, gram_inc]
    exact (fockCore S).conj_inner_symm x y
  re_inner_nonneg x := by
    obtain ⟨S, hS, x, -, rfl, -⟩ := exists_pair x x
    rw [gram_inc]
    exact (fockCore S).re_inner_nonneg x
  add_left x y z := by
    obtain ⟨S, hS, -, x, y, z, -, rfl, rfl, rfl⟩ := exists_common 0 x y z
    rw [← map_add, gram_inc, gram_inc, gram_inc]
    exact (fockCore S).add_left x y z
  smul_left x y r := by
    obtain ⟨S, hS, x, y, rfl, rfl⟩ := exists_pair x y
    rw [← map_smul, gram_inc, gram_inc]
    exact (fockCore S).smul_left x y r
  definite x hx := by
    obtain ⟨S, hS, x, -, rfl, -⟩ := exists_pair x x
    rw [gram_inc] at hx
    rw [(fockCore S).definite x hx, map_zero]

end Gram

/-! ### The algebraic Fock space -/

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The algebraic Fock space of `E`: the exterior algebra with its inner product. -/
def Alg : Type := ExteriorAlgebra ℂ E

instance : AddCommGroup (Alg E) := inferInstanceAs (AddCommGroup (ExteriorAlgebra ℂ E))

instance : Module ℂ (Alg E) := inferInstanceAs (Module ℂ (ExteriorAlgebra ℂ E))

/-- The inner product on the algebraic Fock space. -/
@[instance_reducible]
def algCore : InnerProductSpace.Core ℂ (Alg E) := core E

instance : NormedAddCommGroup (Alg E) := (algCore E).toNormedAddCommGroup

instance : InnerProductSpace ℂ (Alg E) := InnerProductSpace.ofCore (algCore E).toCore

instance : Inner ℂ (Alg E) := InnerProductSpace.toInner

variable {E}

/-- Exterior multiplication by `u`. -/
def wedge (u : E) : Alg E →ₗ[ℂ] Alg E := LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ u)

/-- Contraction by `u`. -/
def contr (u : E) : Alg E →ₗ[ℂ] Alg E :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ E)) (innerSL ℂ u : E →ₗ[ℂ] ℂ)

variable (E) in
/-- The vacuum. -/
def one : Alg E := (1 : ExteriorAlgebra ℂ E)

/-- Induction: the vacuum, linear combinations, and exterior multiplication. -/
theorem alg_induction {P : Alg E → Prop} (h1 : P (one E)) (hs : ∀ (r : ℂ) x, P x → P (r • x))
    (ha : ∀ x y, P x → P y → P (x + y)) (hw : ∀ u x, P x → P (wedge u x)) (x : Alg E) : P x :=
  CliffordAlgebra.left_induction (0 : QuadraticForm ℂ E) (P := P)
    (fun r => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact hs r _ h1)
    ha (fun x u hx => hw u x hx) x

theorem contr_one (u : E) : contr u (one E) = 0 := CliffordAlgebra.contractLeft_one _ _

theorem contr_wedge (u v : E) (x : Alg E) :
    contr u (wedge v x) = ⟪u, v⟫_ℂ • x - wedge v (contr u x) :=
  FockAux.contractLeft_ι_mul (innerSL ℂ u : E →ₗ[ℂ] ℂ) v x

theorem contr_inc (S : Submodule ℂ E) (u : S) (x : ExteriorAlgebra ℂ S) :
    contr (u : E) (inc S x) = inc S (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ S))
      (innerSL ℂ u : S →ₗ[ℂ] ℂ) x) := by
  refine LinearMap.congr_fun (f := (contr (u : E)).comp (inc S).toLinearMap)
    (g := (inc S).toLinearMap.comp (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ S))
      (innerSL ℂ u : S →ₗ[ℂ] ℂ))) ?_ x
  refine FockAux.ext_wedge fun n f => ?_
  have h1 : ∀ (n : ℕ) (f : Fin n → S), inc S (ExteriorAlgebra.ιMulti ℂ n f) =
      ExteriorAlgebra.ιMulti ℂ n (fun i => (f i : E)) := fun n f =>
    ExteriorAlgebra.map_apply_ιMulti _ f
  change contr (u : E) (inc S _) = inc S (CliffordAlgebra.contractLeft _ _)
  rw [h1]
  cases n with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply, ExteriorAlgebra.ιMulti_zero_apply]
    have h2 : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ S))
      (innerSL ℂ u : S →ₗ[ℂ] ℂ) 1 = 0 := CliffordAlgebra.contractLeft_one _ _
    exact (contr_one (u : E)).trans ((congrArg _ h2).trans (map_zero _)).symm
  | succ n =>
    have h2 := FockAux.contractLeft_ιMulti (innerSL ℂ (u : E) : E →ₗ[ℂ] ℂ) n (fun i => (f i : E))
    have h3 := FockAux.contractLeft_ιMulti (innerSL ℂ u : S →ₗ[ℂ] ℂ) n f
    refine h2.trans ?_
    refine Eq.trans ?_ (congrArg _ h3).symm
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, h1]
    rfl

/-- Exterior multiplication is adjoint to contraction. -/
theorem inner_wedge (u : E) (x y : Alg E) : ⟪wedge u x, y⟫_ℂ = ⟪x, contr u y⟫_ℂ := by
  obtain ⟨S, hS, u, x, y, -, rfl, rfl, rfl, -⟩ := exists_common u x y 0
  change gram (ExteriorAlgebra.ι ℂ (u : E) * inc S x) (inc S y) = gram (inc S x) (contr (u : E) (inc S y))
  rw [contr_inc, ← inc_ι, ← map_mul, gram_inc, gram_inc]
  exact FockAux.coreOfBasis_ι_mul (stdOrthonormalBasis ℂ S) u x y

theorem inner_wedge' (u : E) (x y : Alg E) : ⟪x, wedge u y⟫_ℂ = ⟪contr u x, y⟫_ℂ := by
  rw [← inner_conj_symm, inner_wedge, inner_conj_symm]

theorem inner_one : ⟪one E, one E⟫_ℂ = 1 := by
  have h1 : inc (⊥ : Submodule ℂ E) 1 = 1 := map_one _
  change gram (1 : ExteriorAlgebra ℂ E) 1 = 1
  rw [← h1, gram_inc]
  have h2 := fockCore_wedge (⊥ : Submodule ℂ E) 0 (fun _ => 0) (fun _ => 0)
  rwa [ExteriorAlgebra.ιMulti_zero_apply, Matrix.det_fin_zero] at h2

theorem norm_sq_wedge (u : E) (x : Alg E) :
    ‖wedge u x‖ ^ 2 + ‖contr u x‖ ^ 2 = ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
  have h := congrArg (fun y : Alg E => ⟪x, y⟫_ℂ) (contr_wedge u u x)
  simp only [inner_sub_right, inner_smul_right] at h
  rw [← inner_wedge u x (wedge u x), inner_wedge' u x (contr u x), inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, eq_sub_iff_add_eq] at h
  exact_mod_cast h

theorem norm_wedge_le (u : E) (x : Alg E) : ‖wedge u x‖ ≤ ‖u‖ * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← norm_sq_wedge]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-! ### Its completion is a Fock representation -/

variable (E) in
/-- The Fock space of `E`. -/
abbrev Hilb : Type := UniformSpace.Completion (Alg E)

variable (E) in
/-- The inclusion of the algebraic Fock space. -/
def coe : Alg E →ₗᵢ[ℂ] Hilb E := UniformSpace.Completion.toComplₗᵢ

theorem coe_dense : DenseRange (coe E) := UniformSpace.Completion.denseRange_coe

/-- Continuous linear maps that agree on the range of a dense map are equal. -/
theorem ext_dense {P H H' : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup H']
    [NormedSpace ℂ H'] {e : P → H} (he : DenseRange e) {S T : H →L[ℂ] H'}
    (h : ∀ x, S (e x) = T (e x)) : S = T :=
  ContinuousLinearMap.ext fun x =>
    congrFun (he.equalizer S.continuous T.continuous (funext h)) x

/-- The creation operator on the Fock space. -/
def create (u : E) : Hilb E →L[ℂ] Hilb E :=
  ((coe E).toLinearMap.comp (wedge u)).extendOfNorm (coe E).toLinearMap

theorem create_coe (u : E) (x : Alg E) : create u (coe E x) = coe E (wedge u x) := by
  refine LinearMap.extendOfNorm_eq (f := (coe E).toLinearMap.comp (wedge u))
    (e := (coe E).toLinearMap) coe_dense ⟨‖u‖, fun x => ?_⟩ x
  change ‖coe E (wedge u x)‖ ≤ ‖u‖ * ‖coe E x‖
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
  exact norm_wedge_le u x

theorem adjoint_create_coe (u : E) (x : Alg E) :
    ContinuousLinearMap.adjoint (create u) (coe E x) = coe E (contr u x) := by
  refine ext_inner_left ℂ fun φ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  refine congrFun (coe_dense.equalizer (g := fun φ : Hilb E => ⟪create u φ, coe E x⟫_ℂ)
    (h := fun φ : Hilb E => ⟪φ, coe E (contr u x)⟫_ℂ) (by fun_prop) (by fun_prop)
    (funext fun y => ?_)) φ
  change ⟪create u (coe E y), coe E x⟫_ℂ = ⟪coe E y, coe E (contr u x)⟫_ℂ
  rw [create_coe, LinearIsometry.inner_map_map, LinearIsometry.inner_map_map, inner_wedge]

theorem wedge_add (u v : E) (x : Alg E) : wedge (u + v) x = wedge u x + wedge v x := by
  let y : ExteriorAlgebra ℂ E := x
  change ExteriorAlgebra.ι ℂ (u + v) * y = ExteriorAlgebra.ι ℂ u * y + ExteriorAlgebra.ι ℂ v * y
  rw [map_add, add_mul]

theorem wedge_smul (r : ℂ) (u : E) (x : Alg E) : wedge (r • u) x = r • wedge u x := by
  let y : ExteriorAlgebra ℂ E := x
  change ExteriorAlgebra.ι ℂ (r • u) * y = r • (ExteriorAlgebra.ι ℂ u * y)
  rw [map_smul, smul_mul_assoc]

theorem contr_contr (u v : E) (x : Alg E) : contr u (contr v x) + contr v (contr u x) = 0 :=
  eq_neg_iff_add_eq_zero.mp (CliffordAlgebra.contractLeft_comm (Q := (0 : QuadraticForm ℂ E))
    (innerSL ℂ u : E →ₗ[ℂ] ℂ) (innerSL ℂ v : E →ₗ[ℂ] ℂ) x)

variable (E) in
/-- The annihilation operators, with their anticommutation relations. -/
def car : CAR E (Hilb E) where
  a :=
    { toFun := fun u => ContinuousLinearMap.adjoint (create u)
      map_add' := fun u v => by
        rw [← map_add]
        congr 1
        refine ext_dense coe_dense fun x => ?_
        rw [add_apply, create_coe, create_coe, create_coe, wedge_add, map_add]
      map_smul' := fun r u => by
        rw [← map_smulₛₗ]
        congr 1
        refine ext_dense coe_dense fun x => ?_
        rw [smul_apply, create_coe, create_coe, wedge_smul, map_smul] }
  anti u v := by
    refine ext_dense coe_dense fun x => ?_
    change ContinuousLinearMap.adjoint (create u) (ContinuousLinearMap.adjoint (create v) (coe E x)) +
      ContinuousLinearMap.adjoint (create v) (ContinuousLinearMap.adjoint (create u) (coe E x)) = 0
    rw [adjoint_create_coe, adjoint_create_coe, adjoint_create_coe, adjoint_create_coe, ← map_add,
      contr_contr, map_zero]
  car u v := by
    refine ext_dense coe_dense fun x => ?_
    change ContinuousLinearMap.adjoint (create u) (ContinuousLinearMap.adjoint
      (ContinuousLinearMap.adjoint (create v)) (coe E x)) + ContinuousLinearMap.adjoint
      (ContinuousLinearMap.adjoint (create v)) (ContinuousLinearMap.adjoint (create u) (coe E x)) =
      ⟪u, v⟫_ℂ • coe E x
    rw [ContinuousLinearMap.adjoint_adjoint, create_coe, adjoint_create_coe, adjoint_create_coe,
      create_coe, contr_wedge, map_sub, map_smul, sub_add_cancel]

theorem car_adjoint (u : E) : ContinuousLinearMap.adjoint ((car E).a u) = create u :=
  ContinuousLinearMap.adjoint_adjoint _

variable (E) in
/-- The standard Fock representation. -/
def rep : FockRep E (Hilb E) where
  toCAR := car E
  vac := coe E (one E)
  norm_vac := by
    have h : ((‖one E‖ : ℂ)) ^ 2 = 1 := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (one E)).symm.trans inner_one
    rw [LinearIsometry.norm_map]
    have h1 : ‖one E‖ ^ 2 = 1 := by exact_mod_cast h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  a_vac u := by
    change ContinuousLinearMap.adjoint (create u) (coe E (one E)) = 0
    rw [adjoint_create_coe, contr_one, map_zero]
  cyclic := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top]
    refine coe_dense.mono ?_
    rintro _ ⟨x, rfl⟩
    refine alg_induction (P := fun x => coe E x ∈ Submodule.span ℂ (Set.range fun l : List E =>
      (l.map fun f => ContinuousLinearMap.adjoint ((car E).a f)).prod (coe E (one E)))) ?_ ?_ ?_ ?_ x
    · exact Submodule.subset_span ⟨[], rfl⟩
    · intro r x hx
      rw [map_smul]
      exact Submodule.smul_mem _ r hx
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro u x hx
      rw [← create_coe]
      refine Submodule.span_le (p := (Submodule.span ℂ _).comap (create u : Hilb E →ₗ[ℂ] Hilb E)).2 ?_ hx
      rintro _ ⟨l, rfl⟩
      refine Submodule.subset_span ⟨u :: l, ?_⟩
      simp only [List.map_cons, List.prod_cons, car_adjoint]
      rfl

end Lift

/-- **Fock representations exist.** -/
theorem exists_fockRep (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F),
      Nonempty (FockRep E F) :=
  ⟨Lift.Hilb E, inferInstance, inferInstance, inferInstance, ⟨Lift.rep E⟩⟩

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-! ### The algebraic Fock space inside a Fock representation -/

namespace Lift

open LaughlinGap

variable (W : FockRep E F)

theorem inner_cr_left (f : E) (ψ φ : F) : ⟪W.cr f ψ, φ⟫_ℂ = ⟪ψ, W.a f φ⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left (W.a f) φ ψ

theorem inner_cr_right (f : E) (ψ φ : F) : ⟪ψ, W.cr f φ⟫_ℂ = ⟪W.a f ψ, φ⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right (W.a f) ψ φ

theorem a_cr (f g : E) (ψ : F) : W.a f (W.cr g ψ) = ⟪f, g⟫_ℂ • ψ - W.cr g (W.a f ψ) :=
  eq_sub_of_add_eq (congrArg (fun A : F →L[ℂ] F => A ψ) (W.car f g))

theorem cr_mul_self (f : E) : W.cr f * W.cr f = 0 := by
  have h := congrArg star (W.anti f f)
  rw [star_add, star_mul, star_zero, ← two_smul ℂ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- The creation operators depend linearly on the vector. -/
def crₗ : E →ₗ[ℂ] F →L[ℂ] F where
  toFun := W.cr
  map_add' f g := by
    change ContinuousLinearMap.adjoint (W.a (f + g)) = _
    rw [map_add, map_add]
    rfl
  map_smul' r f := by
    change ContinuousLinearMap.adjoint (W.a (r • f)) = _
    rw [map_smulₛₗ, map_smulₛₗ, Complex.conj_conj]
    rfl

theorem crₗ_mul_self (f : E) : crₗ W f * crₗ W f = 0 := cr_mul_self W f

/-- The word of a list of vectors: the product of the creation operators, applied to the vacuum. -/
def word (l : List E) : F := (l.map W.cr).prod W.vac

theorem word_nil : word W [] = W.vac := rfl

theorem word_cons (f : E) (l : List E) : word W (f :: l) = W.cr f (word W l) := by
  simp [word]

theorem word_dense : Dense (Submodule.span ℂ (Set.range (word W)) : Set F) :=
  Submodule.dense_iff_topologicalClosure_eq_top.2 W.cyclic

/-- The map `f₁ ∧ … ∧ fₙ ↦ a(f₁)* ⋯ a(fₙ)* Ω`. -/
def toFock : Alg E →ₗ[ℂ] F :=
  (ContinuousLinearMap.apply ℂ F W.vac : (F →L[ℂ] F) →ₗ[ℂ] F).comp
    (ExteriorAlgebra.lift ℂ ⟨crₗ W, crₗ_mul_self W⟩).toLinearMap

theorem toFock_one : toFock W (one E) = W.vac := by
  change (ExteriorAlgebra.lift ℂ ⟨crₗ W, crₗ_mul_self W⟩ (1 : ExteriorAlgebra ℂ E)) W.vac = W.vac
  rw [map_one]
  rfl

theorem toFock_wedge (u : E) (x : Alg E) : toFock W (wedge u x) = W.cr u (toFock W x) := by
  let y : ExteriorAlgebra ℂ E := x
  change (ExteriorAlgebra.lift ℂ ⟨crₗ W, crₗ_mul_self W⟩ (ExteriorAlgebra.ι ℂ u * y)) W.vac =
    W.cr u ((ExteriorAlgebra.lift ℂ ⟨crₗ W, crₗ_mul_self W⟩ y) W.vac)
  rw [map_mul, ExteriorAlgebra.lift_ι_apply]
  rfl

theorem toFock_contr (u : E) (x : Alg E) : toFock W (contr u x) = W.a u (toFock W x) := by
  induction x using alg_induction with
  | h1 => rw [contr_one, map_zero, toFock_one, W.a_vac]
  | hs r x hx => rw [map_smul, map_smul, map_smul, map_smul, hx]
  | ha x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | hw v x hx => rw [contr_wedge, map_sub, map_smul, toFock_wedge, toFock_wedge, hx, a_cr]

theorem inner_vac_toFock (y : Alg E) : ⟪W.vac, toFock W y⟫_ℂ = ⟪one E, y⟫_ℂ := by
  induction y using alg_induction with
  | h1 => rw [toFock_one, inner_one, inner_self_eq_norm_sq_to_K, W.norm_vac]; simp
  | hs r x hx => rw [map_smul, inner_smul_right, inner_smul_right, hx]
  | ha x y hx hy => rw [map_add, inner_add_right, inner_add_right, hx, hy]
  | hw v x hx =>
    rw [toFock_wedge, inner_cr_right, W.a_vac, inner_wedge', contr_one, inner_zero_left,
      inner_zero_left]

/-- It preserves the inner product. -/
theorem inner_toFock (x y : Alg E) : ⟪toFock W x, toFock W y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction x using alg_induction generalizing y with
  | h1 => rw [toFock_one, inner_vac_toFock]
  | hs r x hx => rw [map_smul, inner_smul_left, inner_smul_left, hx]
  | ha x x' hx hy => rw [map_add, inner_add_left, inner_add_left, hx, hy]
  | hw v x hx => rw [toFock_wedge, inner_cr_left, ← toFock_contr, hx, inner_wedge]

theorem norm_toFock (x : Alg E) : ‖toFock W x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_toFock]

theorem word_mem_range (l : List E) : word W l ∈ LinearMap.range (toFock W) := by
  induction l with
  | nil => exact ⟨one E, toFock_one W⟩
  | cons f l ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨wedge f x, by rw [toFock_wedge, hx, word_cons]⟩

theorem toFock_dense : DenseRange (toFock W) := by
  refine (word_dense W).mono ?_
  have h : Submodule.span ℂ (Set.range (word W)) ≤ LinearMap.range (toFock W) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    exact word_mem_range W l
  exact h

/-- **Uniqueness of the Fock representation.** Two Fock representations of `E` are unitarily
equivalent. -/
theorem exists_equiv {F' : Type} [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
    (W' : FockRep E F') : ∃ U : F ≃ₗᵢ[ℂ] F', U W.vac = W'.vac ∧ ∀ f ψ, U (W.a f ψ) = W'.a f (U ψ) := by
  let U : F ≃ₗᵢ[ℂ] F' := (LinearEquiv.refl ℂ (Alg E)).extendOfIsometry (toFock W) (toFock W')
    (toFock_dense W) (toFock_dense W') fun x => (norm_toFock W' x).trans (norm_toFock W x).symm
  have hU : ∀ x, U (toFock W x) = toFock W' x := fun x =>
    LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl ℂ (Alg E)) (toFock W) (toFock W')
      (toFock_dense W) (toFock_dense W')
      (fun x => (norm_toFock W' x).trans (norm_toFock W x).symm) x
  refine ⟨U, by rw [← toFock_one W, hU, toFock_one], fun f ψ => ?_⟩
  refine congrFun ((toFock_dense W).equalizer (g := fun ψ => U (W.a f ψ))
    (h := fun ψ => W'.a f (U ψ)) (by fun_prop) (by fun_prop) (funext fun x => ?_)) ψ
  change U (W.a f (toFock W x)) = W'.a f (U (toFock W x))
  rw [← toFock_contr, hU, hU, toFock_contr]

/-- The representation `f ↦ a(V f)`. -/
def precomp (V : E ≃ₗᵢ[ℂ] E) : FockRep E F where
  a := W.a.comp (V.toLinearEquiv : E →ₗ[ℂ] E)
  anti u v := W.anti (V u) (V v)
  car u v := (W.car (V u) (V v)).trans (by rw [V.inner_map_map])
  vac := W.vac
  norm_vac := W.norm_vac
  a_vac f := W.a_vac (V f)
  cyclic := by
    refine Eq.trans ?_ W.cyclic
    congr 2
    ext ψ
    constructor
    · rintro ⟨l, rfl⟩
      refine ⟨l.map V, ?_⟩
      simp only [List.map_map]
      rfl
    · rintro ⟨l, rfl⟩
      refine ⟨l.map V.symm, ?_⟩
      simp only [List.map_map]
      congr 3
      funext f
      change ContinuousLinearMap.adjoint (W.a (V (V.symm f))) = _
      rw [V.apply_symm_apply]

variable {W} {V : E ≃ₗᵢ[ℂ] E} {Γ : F ≃ₗᵢ[ℂ] F}

/-- The second quantization transforms the creation operators. -/
theorem lift_cr (h : W.IsLift V Γ) (f : E) (ψ : F) : Γ (W.cr f ψ) = W.cr (V f) (Γ ψ) := by
  refine ext_inner_right ℂ fun φ => ?_
  obtain ⟨φ, rfl⟩ := Γ.surjective φ
  rw [Γ.inner_map_map, inner_cr_left, inner_cr_left, ← h.2, Γ.inner_map_map]

theorem lift_word (h : W.IsLift V Γ) (l : List E) : Γ (word W l) = word W (l.map V) := by
  induction l with
  | nil => exact h.1
  | cons f l ih => rw [word_cons, lift_cr h, ih, List.map_cons, word_cons]

/-- The inverse of a second quantization. -/
theorem lift_symm (h : W.IsLift V Γ) : W.IsLift V.symm Γ.symm := by
  refine ⟨by rw [Γ.symm_apply_eq, h.1], fun f ψ => ?_⟩
  rw [Γ.symm_apply_eq, h.2, V.apply_symm_apply, Γ.apply_symm_apply]

theorem lift_mem_sector (h : W.IsLift V Γ) (n : ℕ) {ψ : F} (hψ : ψ ∈ W.sector n) :
    Γ ψ ∈ W.sector n := by
  refine map_mem_closure (s := (Submodule.span ℂ {ψ | ∃ l : List E, l.length = n ∧
    ψ = (l.map W.cr).prod W.vac} : Set F)) (t := (Submodule.span ℂ {ψ | ∃ l : List E, l.length = n ∧
    ψ = (l.map W.cr).prod W.vac} : Set F)) Γ.continuous hψ fun φ hφ => ?_
  refine Submodule.span_le (p := (Submodule.span ℂ {ψ | ∃ l : List E, l.length = n ∧
    ψ = (l.map W.cr).prod W.vac}).comap (Γ.toLinearEquiv : F →ₗ[ℂ] F)).2 ?_ hφ
  rintro _ ⟨l, hl, rfl⟩
  exact Submodule.subset_span ⟨l.map V, by rw [List.length_map, hl], lift_word h l⟩

end Lift

namespace FockRep

variable (W : FockRep E F)

/-- Two operators that agree on the products of creation operators applied to the vacuum are equal. -/
theorem ext_state {S T : F →L[ℂ] F}
    (h : ∀ l : List E, S ((l.map W.cr).prod W.vac) = T ((l.map W.cr).prod W.vac)) : S = T := by
  refine ContinuousLinearMap.ext_on (Lift.word_dense W) ?_
  rintro _ ⟨l, rfl⟩
  exact h l

/-- **Second quantizations exist.** -/
theorem exists_lift (V : E ≃ₗᵢ[ℂ] E) : ∃ Γ : F ≃ₗᵢ[ℂ] F, W.IsLift V Γ :=
  Lift.exists_equiv W (Lift.precomp W V)

theorem IsLift.unique {V : E ≃ₗᵢ[ℂ] E} {Γ Γ' : F ≃ₗᵢ[ℂ] F} (h : W.IsLift V Γ) (h' : W.IsLift V Γ') :
    Γ = Γ' := by
  have h1 : (Γ.toContinuousLinearEquiv : F →L[ℂ] F) = (Γ'.toContinuousLinearEquiv : F →L[ℂ] F) :=
    W.ext_state fun l => (Lift.lift_word h l).trans (Lift.lift_word h' l).symm
  exact LinearIsometryEquiv.ext fun ψ => congrArg (fun A : F →L[ℂ] F => A ψ) h1

/-- The second quantization of a product. -/
theorem IsLift.trans {V V' : E ≃ₗᵢ[ℂ] E} {Γ Γ' : F ≃ₗᵢ[ℂ] F} (h : W.IsLift V Γ) (h' : W.IsLift V' Γ') :
    W.IsLift (V.trans V') (Γ.trans Γ') := by
  refine ⟨?_, fun f ψ => ?_⟩
  · rw [LinearIsometryEquiv.trans_apply, h.1, h'.1]
  · rw [LinearIsometryEquiv.trans_apply, h.2, h'.2]
    rfl

/-- The second quantization preserves the sectors. -/
theorem IsLift.sector {V : E ≃ₗᵢ[ℂ] E} {Γ : F ≃ₗᵢ[ℂ] F} (h : W.IsLift V Γ) (n : ℕ) (ψ : F) :
    Γ ψ ∈ W.sector n ↔ ψ ∈ W.sector n := by
  refine ⟨fun hψ => ?_, Lift.lift_mem_sector h n⟩
  have h1 := Lift.lift_mem_sector (Lift.lift_symm h) n hψ
  rwa [Γ.symm_apply_apply] at h1

/-- A unit complex number `c` lifts to the multiplication by `cⁿ` on the sector with `n` particles. -/
theorem IsLift.scalar {V : E ≃ₗᵢ[ℂ] E} {Γ : F ≃ₗᵢ[ℂ] F} (h : W.IsLift V Γ) {c : ℂ}
    (hc : ∀ f, V f = c • f) (n : ℕ) (ψ : F) (hψ : ψ ∈ W.sector n) : Γ ψ = c ^ n • ψ := by
  have h1 : ∀ l : List E, Γ (Lift.word W l) = c ^ l.length • Lift.word W l := by
    intro l
    induction l with
    | nil => rw [Lift.word_nil, h.1, List.length_nil, pow_zero, one_smul]
    | cons f l ih =>
      have h2 : W.cr (c • f) = c • W.cr f := map_smul (Lift.crₗ W) c f
      rw [Lift.word_cons, Lift.lift_cr h, ih, hc, h2, smul_apply, map_smul, smul_smul,
        List.length_cons, pow_succ']
  refine closure_minimal (s := (Submodule.span ℂ {ψ | ∃ l : List E, l.length = n ∧
    ψ = (l.map W.cr).prod W.vac} : Set F)) (t := {ψ | Γ ψ = c ^ n • ψ}) (fun φ hφ => ?_)
    (isClosed_eq Γ.continuous (continuous_const_smul _)) hψ
  refine Submodule.span_le (p := LinearMap.eqLocus (Γ.toLinearEquiv : F →ₗ[ℂ] F)
    (c ^ n • LinearMap.id)).2 ?_ hφ
  rintro _ ⟨l, rfl, rfl⟩
  exact h1 l

/-- The second quantization of the inverse. -/
theorem IsLift.symm {V : E ≃ₗᵢ[ℂ] E} {Γ : F ≃ₗᵢ[ℂ] F} (h : W.IsLift V Γ) : W.IsLift V.symm Γ.symm :=
  Lift.lift_symm h

/-- `Γ a(f) Γ⁻¹ = a(V f)`. -/
theorem IsLift.conj_a {V : E ≃ₗᵢ[ℂ] E} {Γ : F ≃ₗᵢ[ℂ] F} (h : W.IsLift V Γ) (f : E) :
    Γ.conjStarAlgEquiv (W.a f) = W.a (V f) := by
  ext ψ
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, h.2, Γ.apply_symm_apply]

/-- `Γ a(f)* Γ⁻¹ = a(V f)*`. -/
theorem IsLift.conj_cr {V : E ≃ₗᵢ[ℂ] E} {Γ : F ≃ₗᵢ[ℂ] F} (h : W.IsLift V Γ) (f : E) :
    Γ.conjStarAlgEquiv (W.cr f) = W.cr (V f) := by
  ext ψ
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, Lift.lift_cr h, Γ.apply_symm_apply]

/-- Conjugation with a second quantization preserves the neutral operators. -/
theorem IsLift.conj_neutral {V : E ≃ₗᵢ[ℂ] E} {Γ : F ≃ₗᵢ[ℂ] F} (h : W.IsLift V Γ) {A : F →L[ℂ] F}
    (hA : W.Neutral A) : W.Neutral (Γ.conjStarAlgEquiv A) := by
  intro n ψ hψ
  have h1 := hA n _ (Lift.lift_mem_sector (Lift.lift_symm h) n hψ)
  refine ⟨Lift.lift_mem_sector h n h1.1, ?_⟩
  have h2 : ContinuousLinearMap.adjoint (Γ.conjStarAlgEquiv A) =
      Γ.conjStarAlgEquiv (ContinuousLinearMap.adjoint A) := (map_star Γ.conjStarAlgEquiv A).symm
  rw [h2]
  exact Lift.lift_mem_sector h n h1.2

/-- If `V` maps `K` to `K'`, then conjugation maps the measurements of `K` to those of `K'`. -/
theorem IsLift.conj_fieldAlg {V : E ≃ₗᵢ[ℂ] E} {Γ : F ≃ₗᵢ[ℂ] F} (h : W.IsLift V Γ)
    {K K' : Submodule ℂ E} (hK : ∀ f ∈ K, V f ∈ K') {A : F →L[ℂ] F} (hA : A ∈ W.fieldAlg K) :
    Γ.conjStarAlgEquiv A ∈ W.fieldAlg K' := by
  have hg : ∀ C ∈ W.gens K, Γ.conjStarAlgEquiv C ∈ W.gens K' := by
    rintro _ ⟨f, hf, rfl | rfl⟩
    · exact ⟨V f, hK f hf, Or.inl (IsLift.conj_a W h f)⟩
    · exact ⟨V f, hK f hf, Or.inr (IsLift.conj_cr W h f)⟩
  refine Set.mem_centralizer_iff.2 fun B hB => ?_
  obtain ⟨B, rfl⟩ := EquivLike.surjective Γ.conjStarAlgEquiv B
  have hB' : B ∈ (W.gens K).centralizer := Set.mem_centralizer_iff.2 fun C hC =>
    EquivLike.injective Γ.conjStarAlgEquiv (by
      rw [map_mul, map_mul]
      exact Set.mem_centralizer_iff.1 hB _ (hg C hC))
  rw [← map_mul, ← map_mul, Set.mem_centralizer_iff.1 hA B hB']

/-- If `V` maps `K` to `K'`, then conjugation with the second quantization of `V` maps the neutral
measurements of `K` to those of `K'`. -/
theorem IsLift.conj {V : E ≃ₗᵢ[ℂ] E} {Γ : F ≃ₗᵢ[ℂ] F} (h : W.IsLift V Γ)
    {K K' : Submodule ℂ E} (hK : ∀ f ∈ K, V f ∈ K') {A : F →L[ℂ] F} (hA : A ∈ W.localAlg K) :
    Γ.conjStarAlgEquiv A ∈ W.localAlg K' :=
  ⟨IsLift.conj_neutral W h hA.1, IsLift.conj_fieldAlg W h hK hA.2⟩

end FockRep

end LaughlinBerry
