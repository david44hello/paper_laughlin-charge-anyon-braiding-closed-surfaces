-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinGap.FockSpace

@[expose] public section

/-!
# Two inner products on the same exterior algebra

A linear map `j : U₀ → U` of finite-dimensional Hilbert spaces induces a map of the Fock spaces. If
`j` does not increase norms, is bounded below by `c`, and `∑ (1 - ‖j e_i‖²) ≤ C` for an orthonormal
basis `e`, then the induced map is bounded below by a constant that depends on `c` and `C` only, and
not on the number of particles.
-/

open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace LaughlinGap

variable {U₀ U : Type} [NormedAddCommGroup U₀] [InnerProductSpace ℂ U₀] [FiniteDimensional ℂ U₀]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]

/-- The map of Fock spaces induced by a linear map. -/
def wedgeMap (j : U₀ →ₗ[ℂ] U) : FockSpace U₀ →ₗ[ℂ] FockSpace U :=
  (ExteriorAlgebra.map j).toLinearMap

namespace ExteriorAux

/-- The wedge of `n` vectors, as a vector of the Fock space. -/
def wedges (n : ℕ) (f : Fin n → U) : FockSpace U :=
  (ExteriorAlgebra.ιMulti ℂ n f : ExteriorAlgebra ℂ U)

/-- The basis of the Fock space that is induced by a basis of `U`. -/
def fockBasis {I : Type*} [LinearOrder I] (b : Module.Basis I ℂ U) :
    Module.Basis (Finset I) ℂ (FockSpace U) :=
  b.ExteriorAlgebra

theorem wedgeMap_wedges (j : U₀ →ₗ[ℂ] U) (n : ℕ) (f : Fin n → U₀) :
    wedgeMap j (wedges n f) = wedges n (j ∘ f) :=
  ExteriorAlgebra.map_apply_ιMulti j f

/-- Contraction of a wedge, on the Fock space. -/
theorem contract_wedges (u : U) (n : ℕ) (f : Fin (n + 1) → U) :
    FockSpace.contract u (wedges (n + 1) f) =
      ∑ i : Fin (n + 1), ((-1) ^ (i : ℕ) * ⟪u, f i⟫_ℂ) • wedges n (fun k => f (i.succAbove k)) :=
  FockAux.contractLeft_ιMulti (innerSL ℂ u : U →ₗ[ℂ] ℂ) n f

theorem contract_wedges_zero (u : U) (f : Fin 0 → U) :
    FockSpace.contract u (wedges 0 f) = 0 := by
  have h : wedges 0 f = (1 : ExteriorAlgebra ℂ U) := ExteriorAlgebra.ιMulti_zero_apply f
  rw [h]
  exact CliffordAlgebra.contractLeft_one _ _

/-- Two linear maps on the Fock space that agree on wedges are equal. -/
theorem ext_wedge {N : Type*} [AddCommMonoid N] [Module ℂ N] {L L' : FockSpace U →ₗ[ℂ] N}
    (h : ∀ (n : ℕ) (f : Fin n → U), L (wedges n f) = L' (wedges n f)) : L = L' :=
  FockAux.ext_wedge (U := U) (N := N) h

end ExteriorAux

/-- Contraction after the induced map. -/
theorem wedgeMap_contract (j : U₀ →ₗ[ℂ] U) (u : U) (φ : FockSpace U₀) :
    FockSpace.contract u (wedgeMap j φ) =
      wedgeMap j (FockSpace.contract (LinearMap.adjoint j u) φ) := by
  refine LinearMap.congr_fun
    (f := (FockSpace.contract u : FockSpace U →ₗ[ℂ] FockSpace U).comp (wedgeMap j))
    (g := (wedgeMap j).comp
      (FockSpace.contract (LinearMap.adjoint j u) : FockSpace U₀ →ₗ[ℂ] FockSpace U₀))
    (ExteriorAux.ext_wedge fun n f => ?_) φ
  change FockSpace.contract u (wedgeMap j (ExteriorAux.wedges n f)) =
    wedgeMap j (FockSpace.contract (LinearMap.adjoint j u) (ExteriorAux.wedges n f))
  rw [ExteriorAux.wedgeMap_wedges]
  cases n with
  | zero => rw [ExteriorAux.contract_wedges_zero, ExteriorAux.contract_wedges_zero, map_zero]
  | succ n =>
    rw [ExteriorAux.contract_wedges, ExteriorAux.contract_wedges, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ExteriorAux.wedgeMap_wedges, LinearMap.adjoint_inner_left]
    rfl

namespace ExteriorAux

theorem inner_wedges (n : ℕ) (e f : Fin n → U) :
    ⟪wedges n e, wedges n f⟫_ℂ = (Matrix.of fun i k => ⟪e i, f k⟫_ℂ).det :=
  fockCore_wedge U n e f

theorem inner_wedges_ne {n m : ℕ} (hnm : n ≠ m) (e : Fin n → U) (f : Fin m → U) :
    ⟪wedges n e, wedges m f⟫_ℂ = 0 :=
  fockCore_wedge_ne U hnm e f

theorem ofReal_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- The adjoint of the induced map is induced by the adjoint. -/
theorem inner_wedgeMap_left (j : U₀ →ₗ[ℂ] U) (φ : FockSpace U₀) (ψ : FockSpace U) :
    ⟪wedgeMap j φ, ψ⟫_ℂ = ⟪φ, wedgeMap (LinearMap.adjoint j) ψ⟫_ℂ := by
  have hw : ∀ (n : ℕ) (e : Fin n → U₀) (ψ : FockSpace U),
      ⟪wedgeMap j (wedges n e), ψ⟫_ℂ = ⟪wedges n e, wedgeMap (LinearMap.adjoint j) ψ⟫_ℂ := by
    intro n e ψ
    refine LinearMap.congr_fun
      (f := (innerSL ℂ (wedgeMap j (wedges n e)) : FockSpace U →ₗ[ℂ] ℂ))
      (g := (innerSL ℂ (wedges n e) : FockSpace U₀ →ₗ[ℂ] ℂ).comp
        (wedgeMap (LinearMap.adjoint j))) (ext_wedge fun m f => ?_) ψ
    change ⟪wedgeMap j (wedges n e), wedges m f⟫_ℂ =
      ⟪wedges n e, wedgeMap (LinearMap.adjoint j) (wedges m f)⟫_ℂ
    rw [wedgeMap_wedges, wedgeMap_wedges]
    by_cases hnm : n = m
    · subst hnm
      rw [inner_wedges, inner_wedges]
      congr 1
      ext i k
      simp [LinearMap.adjoint_inner_right]
    · rw [inner_wedges_ne hnm, inner_wedges_ne hnm]
  have h1 : (innerSL ℂ ψ : FockSpace U →ₗ[ℂ] ℂ).comp (wedgeMap j) =
      (innerSL ℂ (wedgeMap (LinearMap.adjoint j) ψ) : FockSpace U₀ →ₗ[ℂ] ℂ) := by
    refine ext_wedge fun n e => ?_
    change ⟪ψ, wedgeMap j (wedges n e)⟫_ℂ = ⟪wedgeMap (LinearMap.adjoint j) ψ, wedges n e⟫_ℂ
    exact ((inner_conj_symm ψ (wedgeMap j (wedges n e))).symm.trans
      (congrArg _ (hw n e ψ))).trans (inner_conj_symm _ _)
  have h2 : ⟪ψ, wedgeMap j φ⟫_ℂ = ⟪wedgeMap (LinearMap.adjoint j) ψ, φ⟫_ℂ :=
    LinearMap.congr_fun h1 φ
  exact ((inner_conj_symm (wedgeMap j φ) ψ).symm.trans (congrArg _ h2)).trans (inner_conj_symm _ _)

theorem wedgeMap_comp {U₁ : Type} [NormedAddCommGroup U₁] [InnerProductSpace ℂ U₁]
    [FiniteDimensional ℂ U₁] (k : U →ₗ[ℂ] U₁) (j : U₀ →ₗ[ℂ] U) (φ : FockSpace U₀) :
    wedgeMap k (wedgeMap j φ) = wedgeMap (k.comp j) φ :=
  AlgHom.congr_fun (ExteriorAlgebra.map_comp_map j k) φ

section Diagonal

variable {I : Type*} [LinearOrder I] [Fintype I]

/-- The inner product in the coordinates of an orthonormal basis. -/
theorem inner_eq_sum (b : OrthonormalBasis I ℂ U) (φ ψ : FockSpace U) :
    ⟪φ, ψ⟫_ℂ = ∑ s, conj ((fockBasis b.toBasis).repr φ s) * (fockBasis b.toBasis).repr ψ s :=
  fockCore_inner_eq_sum b φ ψ

/-- The squared norm in the coordinates of an orthonormal basis. -/
theorem norm_sq_eq_sum (b : OrthonormalBasis I ℂ U) (φ : FockSpace U) :
    ‖φ‖ ^ 2 = ∑ s, ‖(fockBasis b.toBasis).repr φ s‖ ^ 2 := by
  have h : ((‖φ‖ ^ 2 : ℝ) : ℂ) = ((∑ s, ‖(fockBasis b.toBasis).repr φ s‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_norm_sq, inner_eq_sum b, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.conj_mul', Complex.ofReal_pow]
  exact_mod_cast h

omit [Fintype I] in
/-- An operator that is diagonal in a basis induces a diagonal operator. -/
theorem wedgeMap_basis (b : Module.Basis I ℂ U) (T : U →ₗ[ℂ] U) (m : I → ℂ)
    (hT : ∀ i, T (b i) = m i • b i) (s : Finset I) :
    wedgeMap T (fockBasis b s) = (∏ i ∈ s, m i) • fockBasis b s := by
  have h1 : fockBasis b s = wedges s.card (fun a => b (s.orderEmbOfFin rfl a)) :=
    ExteriorAlgebra.basis_apply b s
  rw [h1, wedgeMap_wedges]
  have h2 : (T ∘ fun a => b (s.orderEmbOfFin rfl a)) =
      fun a => m (s.orderEmbOfFin rfl a) • b (s.orderEmbOfFin rfl a) := by
    ext a
    exact hT _
  have h3 : ∏ a, m (s.orderEmbOfFin rfl a) = ∏ i ∈ s, m i := by
    conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s rfl, Finset.prod_map]
    rfl
  rw [h2, ← h3]
  exact MultilinearMap.map_smul_univ
    (ExteriorAlgebra.ιMulti ℂ s.card (M := U)).toMultilinearMap _ _

/-- The squared norm of the image in an orthonormal eigenbasis of `j* j`. -/
theorem norm_sq_wedgeMap (j : U₀ →ₗ[ℂ] U) (b : OrthonormalBasis I ℂ U₀) (m : I → ℝ)
    (hm : ∀ i, LinearMap.adjoint j (j (b i)) = (m i : ℂ) • b i) (φ : FockSpace U₀) :
    ‖wedgeMap j φ‖ ^ 2 =
      ∑ s, (∏ i ∈ s, m i) * ‖(fockBasis b.toBasis).repr φ s‖ ^ 2 := by
  have hd : ∀ s, (fockBasis b.toBasis).repr (wedgeMap ((LinearMap.adjoint j).comp j) φ) s =
      ((∏ i ∈ s, m i : ℝ) : ℂ) * (fockBasis b.toBasis).repr φ s := by
    intro s
    have h1 : ((fockBasis b.toBasis).coord s).comp (wedgeMap ((LinearMap.adjoint j).comp j)) =
        ((∏ i ∈ s, m i : ℝ) : ℂ) • (fockBasis b.toBasis).coord s := by
      refine (fockBasis b.toBasis).ext fun t => ?_
      rw [LinearMap.comp_apply, wedgeMap_basis b.toBasis _ (fun i => (m i : ℂ))
        (fun i => by simpa using hm i) t, map_smul, LinearMap.smul_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul, smul_eq_mul,
        Complex.ofReal_prod]
      by_cases hst : t = s
      · rw [hst]
      · rw [Finsupp.single_eq_of_ne' hst, mul_zero, mul_zero]
    exact LinearMap.congr_fun h1 φ
  have h : ((‖wedgeMap j φ‖ ^ 2 : ℝ) : ℂ) =
      ((∑ s, (∏ i ∈ s, m i) * ‖(fockBasis b.toBasis).repr φ s‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_norm_sq, inner_wedgeMap_left, wedgeMap_comp, inner_eq_sum b, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hd, mul_left_comm, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  exact_mod_cast h

end Diagonal

/-- An orthonormal eigenbasis of `j* j`. The eigenvalues are the numbers `‖j (b i)‖²`. -/
theorem exists_eigenbasis (j : U₀ →ₗ[ℂ] U) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ U₀)) ℂ U₀,
      ∀ i, LinearMap.adjoint j (j (b i)) = ((‖j (b i)‖ ^ 2 : ℝ) : ℂ) • b i := by
  have hS : ((LinearMap.adjoint j).comp j).IsSymmetric := fun x y => by
    simp [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  refine ⟨hS.eigenvectorBasis rfl, fun i => ?_⟩
  have h1 := hS.apply_eigenvectorBasis rfl i
  rw [LinearMap.comp_apply] at h1
  have h2 : ((‖j (hS.eigenvectorBasis rfl i)‖ ^ 2 : ℝ) : ℂ) = (hS.eigenvalues rfl i : ℂ) := by
    rw [ofReal_norm_sq, ← LinearMap.adjoint_inner_right, h1, inner_smul_right, ← ofReal_norm_sq,
      OrthonormalBasis.norm_eq_one]
    simp
  rw [h2]
  exact h1

theorem sum_defect_eq_trace (j : U₀ →ₗ[ℂ] U) {κ : Type*} [Fintype κ]
    (e : OrthonormalBasis κ ℂ U₀) :
    ((∑ i, (1 - ‖j (e i)‖ ^ 2) : ℝ) : ℂ) =
      LinearMap.trace ℂ U₀ (LinearMap.id - (LinearMap.adjoint j).comp j) := by
  classical
  rw [LinearMap.trace_eq_sum_inner _ e, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.sub_apply, inner_sub_right, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.adjoint_inner_right, ← ofReal_norm_sq, ← ofReal_norm_sq,
    OrthonormalBasis.norm_eq_one, Complex.ofReal_sub]
  simp

/-- The sum of `1 - ‖j e_i‖²` does not depend on the orthonormal basis. -/
theorem sum_defect_eq (j : U₀ →ₗ[ℂ] U) {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (e : OrthonormalBasis κ ℂ U₀) (b : OrthonormalBasis κ' ℂ U₀) :
    ∑ i, (1 - ‖j (e i)‖ ^ 2) = ∑ i, (1 - ‖j (b i)‖ ^ 2) := by
  exact_mod_cast (sum_defect_eq_trace j e).trans (sum_defect_eq_trace j b).symm

/-- A product of numbers in `[c, 1]` with small total defect is bounded below. -/
theorem prod_ge {ι : Type*} [Fintype ι] (m : ι → ℝ) {c C : ℝ} (hc : 0 < c) (h0 : ∀ i, c ≤ m i)
    (h1 : ∀ i, m i ≤ 1) (hC : ∑ i, (1 - m i) ≤ C) (s : Finset ι) :
    Real.exp (-(C / c)) ≤ ∏ i ∈ s, m i := by
  have h2 : ∀ i, Real.exp (-((1 - m i) / c)) ≤ m i := by
    intro i
    have hp : 0 < m i := hc.trans_le (h0 i)
    rw [← Real.le_log_iff_exp_le hp]
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
    have h3 : (1 - m i) / m i ≤ (1 - m i) / c :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr (h1 i)) hc (h0 i)
    have h4 : (1 - m i) / m i = (m i)⁻¹ - 1 := by field_simp
    linarith
  refine le_trans ?_ (Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => h2 i)
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_neg_distrib, neg_le_neg_iff, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ hC) hc.le
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    fun i _ _ => sub_nonneg.mpr (h1 i)

end ExteriorAux

/-- The induced map does not increase norms if `j` does not. -/
theorem wedgeMap_norm_le {j : U₀ →ₗ[ℂ] U} (hj : ∀ s, ‖j s‖ ≤ ‖s‖) (φ : FockSpace U₀) :
    ‖wedgeMap j φ‖ ≤ ‖φ‖ := by
  obtain ⟨b, hb⟩ := ExteriorAux.exists_eigenbasis j
  refine le_of_sq_le_sq ?_ (norm_nonneg φ)
  rw [ExteriorAux.norm_sq_wedgeMap j b _ hb, ExteriorAux.norm_sq_eq_sum b]
  refine Finset.sum_le_sum fun s _ => mul_le_of_le_one_left (sq_nonneg _) ?_
  refine Finset.prod_le_one₀ (fun i _ => sq_nonneg _) fun i _ => ?_
  have h := hj (b i)
  rw [OrthonormalBasis.norm_eq_one] at h
  exact pow_le_one₀ (norm_nonneg _) h

/-- **The determinant bound.** Every eigenvalue of every exterior power of `j* j` is at least its
determinant, and `-log t ≤ (1 - t) / c` for `c ≤ t ≤ 1`. -/
theorem wedgeMap_norm_ge {j : U₀ →ₗ[ℂ] U} (hj : ∀ s, ‖j s‖ ≤ ‖s‖) {c C : ℝ} (hc : 0 < c)
    (hcj : ∀ s, c * ‖s‖ ^ 2 ≤ ‖j s‖ ^ 2) {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℂ U₀)
    (htr : ∑ i, (1 - ‖j (e i)‖ ^ 2) ≤ C) (φ : FockSpace U₀) :
    Real.exp (-(C / c)) * ‖φ‖ ^ 2 ≤ ‖wedgeMap j φ‖ ^ 2 := by
  obtain ⟨b, hb⟩ := ExteriorAux.exists_eigenbasis j
  rw [ExteriorAux.sum_defect_eq j e b] at htr
  rw [ExteriorAux.norm_sq_wedgeMap j b _ hb, ExteriorAux.norm_sq_eq_sum b, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine ExteriorAux.prod_ge (fun i => ‖j (b i)‖ ^ 2) hc (fun i => ?_) (fun i => ?_) htr s
  · have h := hcj (b i)
    rwa [OrthonormalBasis.norm_eq_one, one_pow, mul_one] at h
  · have h := hj (b i)
    rw [OrthonormalBasis.norm_eq_one] at h
    exact pow_le_one₀ (norm_nonneg _) h

namespace ExteriorAux

/-- The induced map of `x ↦ x - ⟪w, x⟫ w` is `ψ ↦ ψ - w ∧ a(w) ψ`. -/
theorem wedgeMap_sub_rankOne (w : U) (T : U →ₗ[ℂ] U) (hT : ∀ x, T x = x - ⟪w, x⟫_ℂ • w)
    (ψ : FockSpace U) :
    wedgeMap T ψ = ψ - FockSpace.wedge w (FockSpace.contract w ψ) := by
  let d : Module.Dual ℂ U := (innerSL ℂ w : U →ₗ[ℂ] ℂ)
  let A : ExteriorAlgebra ℂ U →ₗ[ℂ] ExteriorAlgebra ℂ U :=
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ U)) d
  let ω : ExteriorAlgebra ℂ U := ExteriorAlgebra.ι ℂ w
  have hω : ω * ω = 0 := ExteriorAlgebra.ι_sq_zero w
  have h1 : A 1 = 0 := CliffordAlgebra.contractLeft_one _ _
  have h2 : ∀ v x, A (ExteriorAlgebra.ι ℂ v * x) = d v • x - ExteriorAlgebra.ι ℂ v * A x :=
    fun v x => FockAux.contractLeft_ι_mul d v x
  have key : (ExteriorAlgebra.map T).toLinearMap =
      LinearMap.id - (LinearMap.mulLeft ℂ ω).comp A := by
    refine FockAux.ext_wedge fun n => ?_
    induction n with
    | zero =>
      intro f
      simp [ExteriorAlgebra.ιMulti_zero_apply, h1]
    | succ n ih =>
      intro f
      have ih' := ih (Matrix.vecTail f)
      simp only [AlgHom.toLinearMap_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, LinearMap.mulLeft_apply] at ih' ⊢
      rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, ih', ExteriorAlgebra.map_apply_ι, hT, h2]
      set y := ExteriorAlgebra.ιMulti ℂ n (Matrix.vecTail f)
      have h3 : ω * ExteriorAlgebra.ι ℂ (f 0) = -(ExteriorAlgebra.ι ℂ (f 0) * ω) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap w (f 0))
      have h4 : d (f 0) = ⟪w, f 0⟫_ℂ := rfl
      have h5 : ω * (ExteriorAlgebra.ι ℂ (f 0) * A y) =
          -(ExteriorAlgebra.ι ℂ (f 0) * (ω * A y)) := by
        rw [← mul_assoc, h3, neg_mul, mul_assoc]
      have h6 : ω * (ω * A y) = 0 := by rw [← mul_assoc, hω, zero_mul]
      have h7 : ExteriorAlgebra.ι ℂ (f 0 - ⟪w, f 0⟫_ℂ • w) =
          ExteriorAlgebra.ι ℂ (f 0) - ⟪w, f 0⟫_ℂ • ω := by rw [map_sub, map_smul]
      rw [h7, h4, mul_sub ω, h5, sub_mul, mul_sub, smul_mul_assoc, mul_sub ω, h6, mul_smul_comm,
        sub_zero]
      abel
  exact LinearMap.congr_fun key ψ

/-- If `ψ` is annihilated by an orthonormal family, then the removal of the family from the
one-particle space does not change `ψ`. -/
theorem wedgeMap_remove {ι : Type*} [DecidableEq ι] {w : ι → U} (hw : Orthonormal ℂ w)
    {ψ : FockSpace U} (hψ : ∀ i, FockSpace.contract (w i) ψ = 0) (s : Finset ι) :
    ∃ T : U →ₗ[ℂ] U, (∀ x, T x = x - ∑ i ∈ s, ⟪w i, x⟫_ℂ • w i) ∧ wedgeMap T ψ = ψ := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨LinearMap.id, fun x => by simp, ?_⟩
    exact AlgHom.congr_fun (ExteriorAlgebra.map_id (R := ℂ) (M := U)) ψ
  | insert a s ha ih =>
    obtain ⟨T, hT, hTψ⟩ := ih
    let R : U →ₗ[ℂ] U := LinearMap.id - (innerSL ℂ (w a) : U →ₗ[ℂ] ℂ).smulRight (w a)
    have hR : ∀ x, R x = x - ⟪w a, x⟫_ℂ • w a := fun x => rfl
    refine ⟨R.comp T, fun x => ?_, ?_⟩
    · have h1 : ⟪w a, ∑ i ∈ s, ⟪w i, x⟫_ℂ • w i⟫_ℂ = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [inner_smul_right, hw.2 (ne_of_mem_of_not_mem hi ha).symm, mul_zero]
      rw [LinearMap.comp_apply, hR, hT, inner_sub_right, h1, sub_zero, Finset.sum_insert ha]
      abel
    · rw [← wedgeMap_comp, hTψ, wedgeMap_sub_rankOne (w a) R hR, hψ]
      have h0 : FockSpace.wedge (w a) (0 : FockSpace U) = 0 :=
        mul_zero (ExteriorAlgebra.ι ℂ (w a))
      rw [h0, sub_zero]

/-- Contraction by zero. -/
theorem contract_zero (φ : FockSpace U) : FockSpace.contract (0 : U) φ = 0 := by
  have h : (fockCAR U).a 0 = 0 := map_zero _
  exact congrArg (fun L : FockSpace U →L[ℂ] FockSpace U => L φ) h

end ExteriorAux

/-- The range of the induced map consists of the vectors that are annihilated by all vectors
orthogonal to the range of `j`. -/
theorem mem_range_wedgeMap (j : U₀ →ₗ[ℂ] U) (ψ : FockSpace U) :
    ψ ∈ LinearMap.range (wedgeMap j) ↔
      ∀ u ∈ (LinearMap.range j)ᗮ, FockSpace.contract u ψ = 0 := by
  classical
  constructor
  · rintro ⟨φ, rfl⟩ u hu
    have h0 : LinearMap.adjoint j u = 0 := by
      refine ext_inner_right ℂ fun s => ?_
      rw [LinearMap.adjoint_inner_left, inner_zero_left]
      exact (Submodule.mem_orthogonal' _ _).mp hu _ (LinearMap.mem_range_self j s)
    rw [wedgeMap_contract, h0, ExteriorAux.contract_zero, map_zero]
  · intro hψ
    let w := stdOrthonormalBasis ℂ (LinearMap.range j)ᗮ
    have hw : Orthonormal ℂ fun i => (w i : U) :=
      w.orthonormal.comp_linearIsometry (LinearMap.range j)ᗮ.subtypeₗᵢ
    obtain ⟨T, hT, hTψ⟩ := ExteriorAux.wedgeMap_remove hw (fun i => hψ _ (w i).2) Finset.univ
    have hTr : ∀ x, T x ∈ LinearMap.range j := by
      intro x
      rw [← Submodule.orthogonal_orthogonal (LinearMap.range j), Submodule.mem_orthogonal]
      intro u hu
      have h1 : u = ∑ i, ⟪(w i : U), u⟫_ℂ • (w i : U) := by
        have h2 := congrArg (LinearMap.range j)ᗮ.subtype (w.sum_repr' ⟨u, hu⟩)
        rw [map_sum] at h2
        exact h2.symm
      rw [hT, inner_sub_right, inner_sum, sub_eq_zero]
      conv_lhs => rw [h1]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
    obtain ⟨g, hg⟩ := j.rangeRestrict.exists_rightInverse_of_surjective j.range_rangeRestrict
    refine ⟨wedgeMap (g.comp (T.codRestrict _ hTr)) ψ, ?_⟩
    have h3 : j.comp (g.comp (T.codRestrict _ hTr)) = T := by
      ext x
      exact congrArg Subtype.val (LinearMap.congr_fun hg (T.codRestrict _ hTr x))
    rw [ExteriorAux.wedgeMap_comp, h3, hTψ]

end LaughlinGap
