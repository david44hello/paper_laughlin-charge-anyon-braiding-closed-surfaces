-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinGap.Exterior
public import LaughlinGap.Pair
public import LaughlinDefs

@[expose] public section

/-!
# From hard constraints to pins of finite energy

The vectors in `range j ⊆ U` satisfy finitely many constraints, and the pair map on them comes from a
pair map `T₀` on `U₀`, whose Hamiltonian has a gap. Then the Hamiltonian `H + dΓ(Π)` on the full Fock
space has a gap, where `Π` is the projection to the orthogonal complement of `range j`.
-/

open scoped ComplexConjugate InnerProductSpace
open MeasureTheory Complex Finset

noncomputable section

namespace LaughlinGap

namespace PinsAux

open ContinuousLinearMap (adjoint)

/-! ### Conjugate linear maps -/

section ConjLinear

variable {E E₀ F M : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [FiniteDimensional ℂ E₀]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [AddCommGroup M] [Module ℂ M]

/-- If `g ∑ |⟪x i, v⟫|² ≤ ∑ |⟪y j, v⟫|²` for all `v`, then the same comparison holds for the squared
norms of the values of a conjugate linear map with values in any Hilbert space. -/
theorem sum_norm_sq_le (G : E →ₗ⋆[ℂ] F) {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → E)
    (y : κ → E) {g : ℝ}
    (h : ∀ v : E, g * ∑ i, ‖⟪x i, v⟫_ℂ‖ ^ 2 ≤ ∑ j, ‖⟪y j, v⟫_ℂ‖ ^ 2) :
    g * ∑ i, ‖G (x i)‖ ^ 2 ≤ ∑ j, ‖G (y j)‖ ^ 2 := by
  set e := stdOrthonormalBasis ℂ E with he
  set S := Submodule.span ℂ (Set.range fun p => G (e p)) with hSdef
  have hfin : FiniteDimensional ℂ S :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range fun p => G (e p))
  have hG : ∀ s, G s = ∑ p, ⟪s, e p⟫_ℂ • G (e p) := fun s =>
    (PairAux.sum_inner_smul e G s).symm
  have hS : ∀ s, G s ∈ S := fun s => by
    rw [hG s]
    exact S.sum_mem fun p _ => S.smul_mem _ (Submodule.subset_span ⟨p, rfl⟩)
  set f := stdOrthonormalBasis ℂ S with hf
  let v := fun l => ∑ p, ⟪(f l : F), G (e p)⟫_ℂ • e p
  have hv : ∀ l s, ⟪s, v l⟫_ℂ = ⟪(f l : F), G s⟫_ℂ := fun l s => by
    rw [hG s, inner_sum, inner_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [inner_smul_right, inner_smul_right, mul_comm]
  have hn : ∀ s, ‖G s‖ ^ 2 = ∑ l, ‖⟪s, v l⟫_ℂ‖ ^ 2 := fun s => by
    have h1 := f.sum_sq_norm_inner_right ⟨G s, hS s⟩
    rw [← Submodule.norm_coe] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun l _ => by rw [hv]; rfl
  simp only [hn]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset κ))]
  exact Finset.sum_le_sum fun l _ => h (v l)

/-- The contraction of a linear functional with a conjugate linear map, moved through `j`. -/
theorem sum_smul_adjoint {κ κ' : Type} [Fintype κ] [Fintype κ'] (e : OrthonormalBasis κ ℂ E)
    (f : OrthonormalBasis κ' ℂ E₀) (j : E₀ →ₗ[ℂ] E) (G : E →ₗ[ℂ] ℂ) (A : E₀ →ₗ⋆[ℂ] M) :
    ∑ k, G (e k) • A (LinearMap.adjoint j (e k)) = ∑ p, G (j (f p)) • A (f p) := by
  have hG : ∀ s, G s = ⟪(InnerProductSpace.toDual ℂ E).symm (LinearMap.toContinuousLinearMap G),
      s⟫_ℂ := fun s => by
    rw [InnerProductSpace.toDual_symm_apply]; rfl
  simp only [hG, ← LinearMap.adjoint_inner_left]
  rw [PairAux.sum_inner_smul f A]
  exact PairAux.sum_inner_smul e (A.comp (LinearMap.adjoint j)) _

end ConjLinear

/-! ### Sums of squares of operators and spectral gaps -/

section SumSq

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem re_inner_self (φ : F) : (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) φ

omit [CompleteSpace F] in
/-- Pythagoras. -/
theorem norm_sq_add {φ χ : F} (h : ⟪φ, χ⟫_ℂ = 0) : ‖φ + χ‖ ^ 2 = ‖φ‖ ^ 2 + ‖χ‖ ^ 2 := by
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero φ χ h

theorem inner_sumSq {ι : Type} [Fintype ι] (A : ι → F →L[ℂ] F) (φ χ : F) :
    ⟪φ, (∑ m, adjoint (A m) * A m) χ⟫_ℂ = ∑ m, ⟪A m φ, A m χ⟫_ℂ := by
  rw [_root_.sum_apply, inner_sum]
  exact Finset.sum_congr rfl fun m _ => ContinuousLinearMap.adjoint_inner_right (A m) φ (A m χ)

theorem sumSq_inner {ι : Type} [Fintype ι] (A : ι → F →L[ℂ] F) (φ χ : F) :
    ⟪(∑ m, adjoint (A m) * A m) φ, χ⟫_ℂ = ⟪φ, (∑ m, adjoint (A m) * A m) χ⟫_ℂ := by
  rw [← inner_conj_symm, inner_sumSq, inner_sumSq, map_sum]
  exact Finset.sum_congr rfl fun m _ => inner_conj_symm _ _

theorem re_inner_sumSq {ι : Type} [Fintype ι] (A : ι → F →L[ℂ] F) (φ : F) :
    (⟪φ, (∑ m, adjoint (A m) * A m) φ⟫_ℂ).re = ∑ m, ‖A m φ‖ ^ 2 := by
  rw [inner_sumSq, Complex.re_sum]
  exact Finset.sum_congr rfl fun m _ => re_inner_self _

theorem sumSq_apply_eq_zero {ι : Type} [Fintype ι] (A : ι → F →L[ℂ] F) {φ : F}
    (h : ∀ m, A m φ = 0) : (∑ m, adjoint (A m) * A m) φ = 0 := by
  rw [_root_.sum_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [mul_apply_eq_comp, h m, map_zero]

theorem eq_zero_of_sumSq {ι : Type} [Fintype ι] (A : ι → F →L[ℂ] F) {φ : F}
    (h : (⟪φ, (∑ m, adjoint (A m) * A m) φ⟫_ℂ).re = 0) (m : ι) : A m φ = 0 := by
  rw [re_inner_sumSq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (h m (Finset.mem_univ m)))

omit [CompleteSpace F] in
/-- A symmetric operator `A ≥ 0` with `A² ≥ γ A` is at least `γ` on the orthogonal complement of its
kernel. -/
theorem gap_on_compl [FiniteDimensional ℂ F] (A : F →L[ℂ] F)
    (hA : ∀ φ χ, ⟪A φ, χ⟫_ℂ = ⟪φ, A χ⟫_ℂ) (hp : ∀ φ, 0 ≤ (⟪φ, A φ⟫_ℂ).re) {γ : ℝ}
    (h : ∀ φ, γ * (⟪φ, A φ⟫_ℂ).re ≤ ‖A φ‖ ^ 2) (φ : F) (hφ : ∀ κ, A κ = 0 → ⟪κ, φ⟫_ℂ = 0) :
    γ * ‖φ‖ ^ 2 ≤ (⟪φ, A φ⟫_ℂ).re := by
  have hs : (A : F →ₗ[ℂ] F).IsSymmetric := hA
  set b := hs.eigenvectorBasis rfl with hb
  set l := hs.eigenvalues rfl with hl
  have hAb : ∀ i, A (b i) = (l i : ℂ) • b i := fun i => hs.apply_eigenvectorBasis rfl i
  have hq : ∀ i, (⟪b i, A (b i)⟫_ℂ).re = l i := fun i => by
    rw [hAb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one]
    simp
  have hl0 : ∀ i, 0 ≤ l i := fun i => by rw [← hq i]; exact hp _
  have hl1 : ∀ i, γ * l i ≤ l i ^ 2 := fun i => by
    have h1 := h (b i)
    rw [hq, hAb, norm_smul, b.norm_eq_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs] at h1
    exact h1
  have h2 : (⟪φ, A φ⟫_ℂ).re = ∑ i, l i * ‖⟪b i, φ⟫_ℂ‖ ^ 2 := by
    rw [← b.sum_inner_mul_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hA, hAb, inner_smul_left, Complex.conj_ofReal, ← inner_conj_symm φ (b i),
      mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h2, ← b.sum_sq_norm_inner_right φ, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (hl0 i).eq_or_lt with h0 | h0
  · have h3 : ⟪b i, φ⟫_ℂ = 0 := hφ _ (by rw [hAb, ← h0]; simp)
    rw [h3]; simp
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h4 := hl1 i
    rw [pow_two] at h4
    exact le_of_mul_le_mul_right h4 h0

omit [CompleteSpace F] in
/-- The converse: a symmetric operator `A ≥ 0` that is at least `δ` on the orthogonal complement of its
kernel satisfies `A² ≥ δ A`. -/
theorem sq_of_gap [FiniteDimensional ℂ F] (A : F →L[ℂ] F)
    (hA : ∀ φ χ, ⟪A φ, χ⟫_ℂ = ⟪φ, A χ⟫_ℂ) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ φ, (∀ κ, A κ = 0 → ⟪κ, φ⟫_ℂ = 0) → δ * ‖φ‖ ^ 2 ≤ (⟪φ, A φ⟫_ℂ).re) (ψ : F) :
    δ * (⟪ψ, A ψ⟫_ℂ).re ≤ ‖A ψ‖ ^ 2 := by
  obtain ⟨p, hp, q, hq, rfl⟩ :=
    (LinearMap.ker (A : F →ₗ[ℂ] F)).exists_add_mem_mem_orthogonal ψ
  have hp0 : A p = 0 := hp
  have hq0 : ∀ κ, A κ = 0 → ⟪κ, q⟫_ℂ = 0 := fun κ hκ => hq κ hκ
  have h1 : A (p + q) = A q := by rw [map_add, hp0, zero_add]
  have h2 : ⟪p + q, A (p + q)⟫_ℂ = ⟪q, A q⟫_ℂ := by
    rw [h1, inner_add_left, ← hA p q, hp0, inner_zero_left, zero_add]
  rw [h2, h1]
  have h3 := h q hq0
  set r := (⟪q, A q⟫_ℂ).re with hr
  have h4 : r ≤ ‖q‖ * ‖A q‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h5 : 0 ≤ r := le_trans (by positivity) h3
  rcases h5.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; positivity
  · have h6 : r ^ 2 ≤ ‖q‖ ^ 2 * ‖A q‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ h5 h4 2
    have h7 : δ * r ^ 2 ≤ r * ‖A q‖ ^ 2 :=
      calc δ * r ^ 2 ≤ δ * (‖q‖ ^ 2 * ‖A q‖ ^ 2) := mul_le_mul_of_nonneg_left h6 hδ.le
        _ = δ * ‖q‖ ^ 2 * ‖A q‖ ^ 2 := by ring
        _ ≤ r * ‖A q‖ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    refine le_of_mul_le_mul_left ?_ h0
    calc r * (δ * r) = δ * r ^ 2 := by ring
      _ ≤ _ := h7

end SumSq

/-! ### Anticommutation relations -/

section Car

variable {U F : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem a_adjoint_apply (C : CAR U F) (u w : U) (φ : F) :
    C.a u (adjoint (C.a w) φ) = ⟪u, w⟫_ℂ • φ - adjoint (C.a w) (C.a u φ) :=
  eq_sub_of_add_eq (congrArg (fun A : F →L[ℂ] F => A φ) (C.car u w))

theorem a_anti_apply (C : CAR U F) (u w : U) (φ : F) :
    C.a u (C.a w φ) = -C.a w (C.a u φ) :=
  eq_neg_of_add_eq_zero_left (congrArg (fun A : F →L[ℂ] F => A φ) (C.anti u w))

theorem a_sq_apply (C : CAR U F) (u : U) (φ : F) : C.a u (C.a u φ) = 0 := by
  have h := eq_neg_iff_add_eq_zero.mp (a_anti_apply C u u φ)
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

theorem norm_sq_a_add (C : CAR U F) (w : U) (ψ : F) :
    ‖C.a w ψ‖ ^ 2 + ‖adjoint (C.a w) ψ‖ ^ 2 = ‖w‖ ^ 2 * ‖ψ‖ ^ 2 := by
  have h : C.a w (adjoint (C.a w) ψ) + adjoint (C.a w) (C.a w ψ) = ⟪w, w⟫_ℂ • ψ :=
    congrArg (fun A : F →L[ℂ] F => A ψ) (C.car w w)
  have h2 := congrArg (fun φ : F => (⟪ψ, φ⟫_ℂ).re) h
  simp only [inner_add_right, inner_smul_right, Complex.add_re] at h2
  rw [← ContinuousLinearMap.adjoint_inner_left (C.a w) (adjoint (C.a w) ψ) ψ,
    ContinuousLinearMap.adjoint_inner_right (C.a w) ψ (C.a w ψ),
    re_inner_self, re_inner_self, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
  rw [add_comm, h2]
  norm_cast

theorem norm_a_apply_le (C : CAR U F) (w : U) (ψ : F) : ‖C.a w ψ‖ ≤ ‖w‖ * ‖ψ‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← norm_sq_a_add C w ψ]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem norm_adjoint_a_apply_le (C : CAR U F) (w : U) (ψ : F) :
    ‖adjoint (C.a w) ψ‖ ≤ ‖w‖ * ‖ψ‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← norm_sq_a_add C w ψ]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The vectors without particles in `W`. -/
def vac (C : CAR U F) (W : Submodule ℂ U) : Submodule ℂ F where
  carrier := {ψ | ∀ u ∈ W, C.a u ψ = 0}
  add_mem' h h' u hu := by rw [map_add, h u hu, h' u hu, add_zero]
  zero_mem' u _ := map_zero _
  smul_mem' r ψ h u hu := by rw [map_smul, h u hu, smul_zero]

theorem mem_vac {C : CAR U F} {W : Submodule ℂ U} {ψ : F} :
    ψ ∈ vac C W ↔ ∀ u ∈ W, C.a u ψ = 0 := Iff.rfl

/-- It is enough to test with an orthonormal basis of `W`. -/
theorem mem_vac_of_basis {C : CAR U F} {W : Submodule ℂ U} {ι : Type} [Fintype ι]
    (e : OrthonormalBasis ι ℂ W) {ψ : F} (h : ∀ i, C.a (e i) ψ = 0) : ψ ∈ vac C W := by
  intro u hu
  have h1 : u = ∑ i, ⟪e i, ⟨u, hu⟩⟫_ℂ • (e i : U) := by
    have h2 := congrArg (Subtype.val : W → U) (e.sum_repr' ⟨u, hu⟩)
    simpa using h2.symm
  rw [h1, map_sum, _root_.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [LinearMap.map_smulₛₗ, _root_.smul_apply, h i, smul_zero]

/-- Annihilators preserve `vac`. -/
theorem a_mem_vac {C : CAR U F} {W : Submodule ℂ U} {ψ : F} (h : ψ ∈ vac C W) (u : U) :
    C.a u ψ ∈ vac C W := fun w hw => by
  rw [a_anti_apply, h w hw, map_zero, neg_zero]

/-- Creators of vectors orthogonal to `W` preserve `vac`. -/
theorem adjoint_a_mem_vac {C : CAR U F} {W : Submodule ℂ U} {ψ : F} (h : ψ ∈ vac C W) {u : U}
    (hu : u ∈ Wᗮ) : adjoint (C.a u) ψ ∈ vac C W := fun w hw => by
  rw [a_adjoint_apply, h w hw, map_zero, sub_zero, hu w hw, zero_smul]

/-- The distance to the vectors without particles in the modes `e i`, `i ∈ s`, is controlled by the
number of these particles. -/
theorem exists_near_vac (C : CAR U F) {ι : Type} {e : ι → U} (he : Orthonormal ℂ e)
    (s : Finset ι) (ψ : F) : ∃ χ, (∀ i ∈ s, C.a (e i) χ = 0) ∧
      ‖ψ - χ‖ ^ 2 ≤ ∑ i ∈ s, ‖C.a (e i) ψ‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨ψ, by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨χ, h1, h2⟩ := ih
    have hii : ⟪e i, e i⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he.1 i]; simp
    refine ⟨C.a (e i) (adjoint (C.a (e i)) χ), fun k hk => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hk with rfl | hk
      · exact a_sq_apply C _ _
      · have hki : ⟪e k, e i⟫_ℂ = 0 := he.2 fun h => hi (h ▸ hk)
        rw [a_anti_apply, a_adjoint_apply, h1 k hk, hki, zero_smul, map_zero, sub_zero, map_zero,
          neg_zero]
    · have h3 : ψ - C.a (e i) (adjoint (C.a (e i)) χ) =
          adjoint (C.a (e i)) (C.a (e i) ψ) + C.a (e i) (adjoint (C.a (e i)) (ψ - χ)) := by
        rw [map_sub, map_sub, a_adjoint_apply C (e i) (e i) ψ, hii, one_smul]
        abel
      have h4 : ⟪adjoint (C.a (e i)) (C.a (e i) ψ), C.a (e i) (adjoint (C.a (e i)) (ψ - χ))⟫_ℂ
          = 0 := by
        rw [ContinuousLinearMap.adjoint_inner_left, a_sq_apply, inner_zero_right]
      have h5 : ∀ φ, ‖C.a (e i) φ‖ ≤ ‖φ‖ := fun φ => by
        simpa [he.1 i] using norm_a_apply_le C (e i) φ
      have h6 : ∀ φ, ‖adjoint (C.a (e i)) φ‖ ≤ ‖φ‖ := fun φ => by
        simpa [he.1 i] using norm_adjoint_a_apply_le C (e i) φ
      rw [h3, norm_sq_add h4, Finset.sum_insert hi]
      refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h6 _) 2) (le_trans ?_ h2)
      exact pow_le_pow_left₀ (norm_nonneg _) ((h5 _).trans (h6 _)) 2

/-- The number of particles in `W`, as a sum of squares. -/
theorem re_inner_numberOn [FiniteDimensional ℂ U] (C : CAR U F) (W : Submodule ℂ U) (ψ : F) :
    (⟪ψ, numberOn C W ψ⟫_ℂ).re = ∑ i, ‖C.a (stdOrthonormalBasis ℂ W i) ψ‖ ^ 2 :=
  re_inner_sumSq (fun i => C.a (stdOrthonormalBasis ℂ W i)) ψ

/-- An orthonormal basis of `W` is orthonormal in `U`. -/
theorem orthonormal_coe {W : Submodule ℂ U} {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℂ W) :
    Orthonormal ℂ fun i => (e i : U) :=
  e.orthonormal.comp_linearIsometry W.subtypeₗᵢ

/-- The part of a vector orthogonal to `vac` is controlled by the number of particles in `W`. -/
theorem norm_sq_le_numberOn [FiniteDimensional ℂ U] (C : CAR U F) (W : Submodule ℂ U) {p q : F}
    (hp : p ∈ vac C W) (hq : q ∈ (vac C W)ᗮ) :
    ‖q‖ ^ 2 ≤ (⟪p + q, numberOn C W (p + q)⟫_ℂ).re := by
  set e := stdOrthonormalBasis ℂ W with he
  obtain ⟨χ, h1, h2⟩ := exists_near_vac C (orthonormal_coe e) Finset.univ (p + q)
  have hχ : χ ∈ vac C W := mem_vac_of_basis e fun i => h1 i (Finset.mem_univ i)
  rw [re_inner_numberOn]
  refine le_trans ?_ h2
  have h3 : p + q - χ = (p - χ) + q := by abel
  rw [h3, norm_sq_add (hq _ ((vac C W).sub_mem hp hχ))]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- A vector splits into a part in `W`, whose length is computed in an orthonormal basis of `W`, and a
part orthogonal to `W` that is not longer than the vector. -/
theorem split_vector {W : Submodule ℂ U} {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℂ W)
    (u : U) : ∃ t s, u = t + s ∧ t ∈ W ∧ s ∈ Wᗮ ∧ ‖s‖ ≤ ‖u‖ ∧
      ‖t‖ ^ 2 = ∑ i, ‖⟪(e i : U), u⟫_ℂ‖ ^ 2 := by
  have hfin : FiniteDimensional ℂ W := Module.Finite.of_basis e.toBasis
  obtain ⟨t, ht, s, hs, h⟩ := W.exists_add_mem_mem_orthogonal u
  refine ⟨t, s, h, ht, hs, ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h, norm_sq_add (hs t ht)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · have h1 := e.sum_sq_norm_inner_right ⟨t, ht⟩
    rw [← Submodule.norm_coe] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h, inner_add_right, hs _ (e i).2, add_zero]
    rfl

/-- Removing the constraint at one point. For `ψ = p + q` with `p` in `vac` and `q` orthogonal to
`vac`, the pair annihilator on `p` is controlled by the one on `ψ`, up to the parts of `u₀`, `u₁`
in `W`. -/
theorem pair_bound (C : CAR U F) {W : Submodule ℂ U} {ι : Type} [Fintype ι]
    (e : OrthonormalBasis ι ℂ W) {u₀ u₁ : U} {K : ℝ} (h₀ : ‖u₀‖ ≤ K) (h₁ : ‖u₁‖ ≤ K) {p q : F}
    (hp : p ∈ vac C W) (hq : q ∈ (vac C W)ᗮ) :
    ‖C.a u₁ (C.a u₀ p)‖ ^ 2 ≤ 2 * ‖C.a u₁ (C.a u₀ (p + q))‖ ^ 2 +
      4 * K ^ 2 * ‖q‖ ^ 2 *
        (∑ i, ‖⟪(e i : U), u₀⟫_ℂ‖ ^ 2 + ∑ i, ‖⟪(e i : U), u₁⟫_ℂ‖ ^ 2) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans h₀
  obtain ⟨t₀, s₀, hu₀, ht₀, hs₀, hn₀, hsum₀⟩ := split_vector e u₀
  obtain ⟨t₁, s₁, hu₁, ht₁, hs₁, hn₁, hsum₁⟩ := split_vector e u₁
  rw [← hsum₀, ← hsum₁]
  set xx := C.a u₁ (C.a u₀ p) with hxx
  set yy := C.a s₁ (C.a s₀ q) with hyy
  set dd := C.a s₁ (C.a t₀ q) + C.a t₁ (C.a u₀ q) with hdd
  have hdecomp : xx + yy = C.a u₁ (C.a u₀ (p + q)) - dd := by
    have h1 : C.a u₁ (C.a u₀ q) = yy + dd := by
      have h2 : C.a u₁ (C.a u₀ q) = C.a s₁ (C.a u₀ q) + C.a t₁ (C.a u₀ q) := by
        conv_lhs => rw [hu₁, map_add, _root_.add_apply]
        rw [add_comm]
      have h3 : C.a u₀ q = C.a s₀ q + C.a t₀ q := by
        conv_lhs => rw [hu₀, map_add, _root_.add_apply]
        rw [add_comm]
      rw [h2, hyy, hdd, ← add_assoc, ← map_add, ← h3]
    rw [map_add, map_add, h1, hxx]
    abel
  have hxv : xx ∈ vac C W := a_mem_vac (a_mem_vac hp u₀) u₁
  have horth : ⟪xx, yy⟫_ℂ = 0 := by
    rw [hyy, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left]
    exact hq _ (adjoint_a_mem_vac (adjoint_a_mem_vac hxv hs₁) hs₀)
  have hle : ‖xx‖ ^ 2 ≤ ‖C.a u₁ (C.a u₀ (p + q)) - dd‖ ^ 2 := by
    rw [← hdecomp, norm_sq_add horth]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hd1 : ‖C.a s₁ (C.a t₀ q)‖ ≤ K * (‖t₀‖ * ‖q‖) :=
    (norm_a_apply_le C _ _).trans (mul_le_mul (hn₁.trans h₁) (norm_a_apply_le C _ _)
      (norm_nonneg _) hK)
  have hd2 : ‖C.a t₁ (C.a u₀ q)‖ ≤ ‖t₁‖ * (K * ‖q‖) :=
    (norm_a_apply_le C _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_a_apply_le C _ _).trans (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)))
      (norm_nonneg _))
  have hd : ‖dd‖ ≤ K * ‖q‖ * (‖t₀‖ + ‖t₁‖) := by
    refine (norm_add_le _ _).trans ((add_le_add hd1 hd2).trans (le_of_eq ?_))
    ring
  have hdsq : ‖dd‖ ^ 2 ≤ K ^ 2 * ‖q‖ ^ 2 * (2 * (‖t₀‖ ^ 2 + ‖t₁‖ ^ 2)) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans ?_
    rw [mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [sq_nonneg (‖t₀‖ - ‖t₁‖)]
  have hsub : ‖C.a u₁ (C.a u₀ (p + q)) - dd‖ ^ 2 ≤
      2 * ‖C.a u₁ (C.a u₀ (p + q))‖ ^ 2 + 2 * ‖dd‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    nlinarith [sq_nonneg (‖C.a u₁ (C.a u₀ (p + q))‖ - ‖dd‖)]
  linarith

/-- Removing the constraint, integrated. -/
theorem energy_bound [FiniteDimensional ℂ U] (C : CAR U F) (W : Submodule ℂ U) {K B : ℝ}
    (hB : 0 ≤ B) {k : ℕ} (hk : Module.finrank ℂ W ≤ k) {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {u₀ u₁ : X → U} (hm₀ : StronglyMeasurable u₀)
    (hm₁ : StronglyMeasurable u₁) (hK₀ : ∀ x, ‖u₀ x‖ ≤ K) (hK₁ : ∀ x, ‖u₁ x‖ ≤ K)
    (hB₀ : ∀ w, ∫ x, ‖⟪w, u₀ x⟫_ℂ‖ ^ 2 ∂μ ≤ B * ‖w‖ ^ 2)
    (hB₁ : ∀ w, ∫ x, ‖⟪w, u₁ x⟫_ℂ‖ ^ 2 ∂μ ≤ B * ‖w‖ ^ 2) {p q : F}
    (hp : p ∈ vac C W) (hq : q ∈ (vac C W)ᗮ) :
    2 * ∫ x, ‖C.a (u₁ x) (C.a (u₀ x) p)‖ ^ 2 ∂μ ≤
      2 * (2 * ∫ x, ‖C.a (u₁ x) (C.a (u₀ x) (p + q))‖ ^ 2 ∂μ) +
        16 * K ^ 2 * (k * B) * ‖q‖ ^ 2 := by
  set e := stdOrthonormalBasis ℂ W with he
  have hu₀ : BddSM u₀ := ⟨hm₀, K, hK₀⟩
  have hu₁ : BddSM u₁ := ⟨hm₁, K, hK₁⟩
  have hb : ∀ φ : F, BddSM fun x => ‖C.a (u₁ x) (C.a (u₀ x) φ)‖ ^ 2 := fun φ =>
    ((BddSM.conjLinear C.a hu₁).apply ((BddSM.conjLinear C.a hu₀).apply (BddSM.const φ))).norm_sq
  have hs : ∀ {u : X → U}, BddSM u → ∀ i, BddSM fun x => ‖⟪(e i : U), u x⟫_ℂ‖ ^ 2 :=
    fun hu i => ((BddSM.const (e i : U)).inner hu).norm_sq
  have hS : ∀ {u : X → U}, BddSM u → BddSM fun x => ∑ i, ‖⟪(e i : U), u x⟫_ℂ‖ ^ 2 :=
    fun hu => BddSM.sum Finset.univ fun i _ => hs hu i
  have hint : ∀ {u : X → U}, BddSM u → (∀ w, ∫ x, ‖⟪w, u x⟫_ℂ‖ ^ 2 ∂μ ≤ B * ‖w‖ ^ 2) →
      ∫ x, ∑ i, ‖⟪(e i : U), u x⟫_ℂ‖ ^ 2 ∂μ ≤ k * B := fun {u} hu hw => by
    rw [integral_finsetSum _ fun i _ => (hs hu i).integrable μ]
    calc ∑ i, ∫ x, ‖⟪(e i : U), u x⟫_ℂ‖ ^ 2 ∂μ ≤ ∑ _i : Fin (Module.finrank ℂ W), B :=
          Finset.sum_le_sum fun i _ => by
            have h1 := hw (e i : U)
            have h2 : ‖(e i : U)‖ = 1 := (orthonormal_coe e).1 i
            rwa [h2, one_pow, mul_one] at h1
      _ = Module.finrank ℂ W * B := by simp
      _ ≤ k * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hB
  have hSS := (hS hu₀).add (hS hu₁)
  have h1 : ∫ x, ‖C.a (u₁ x) (C.a (u₀ x) p)‖ ^ 2 ∂μ ≤
      ∫ x, (2 * ‖C.a (u₁ x) (C.a (u₀ x) (p + q))‖ ^ 2 + 4 * K ^ 2 * ‖q‖ ^ 2 *
        (∑ i, ‖⟪(e i : U), u₀ x⟫_ℂ‖ ^ 2 + ∑ i, ‖⟪(e i : U), u₁ x⟫_ℂ‖ ^ 2)) ∂μ :=
    integral_mono ((hb p).integrable μ)
      ((((hb (p + q)).const_mul 2).add (hSS.const_mul (4 * K ^ 2 * ‖q‖ ^ 2))).integrable μ)
      fun x => pair_bound C e (hK₀ x) (hK₁ x) hp hq
  rw [integral_add (((hb (p + q)).const_mul 2).integrable μ)
      ((hSS.const_mul (4 * K ^ 2 * ‖q‖ ^ 2)).integrable μ), integral_const_mul, integral_const_mul,
    integral_add ((hS hu₀).integrable μ) ((hS hu₁).integrable μ)] at h1
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (hint hu₀ hB₀) (hint hu₁ hB₁))
    (show 0 ≤ 4 * K ^ 2 * ‖q‖ ^ 2 by positivity)
  linarith

end Car

/-! ### Naturality -/

section Natural

variable {U V U₀ V₀ : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup U₀] [InnerProductSpace ℂ U₀] [FiniteDimensional ℂ U₀]
  [NormedAddCommGroup V₀] [InnerProductSpace ℂ V₀] [FiniteDimensional ℂ V₀]

variable {F F₀ : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀] [CompleteSpace F₀]

/-- A double contraction moved through `j`. -/
theorem contr_adjoint (C : CAR U₀ F) {κ κ' : Type} [Fintype κ] [Fintype κ']
    (e : OrthonormalBasis κ ℂ U) (f : OrthonormalBasis κ' ℂ U₀) (j : U₀ →ₗ[ℂ] U) (G : U →ₗ[ℂ] U →ₗ[ℂ] ℂ) :
    ∑ k, ∑ l, G (e k) (e l) •
        (C.a (LinearMap.adjoint j (e l)) * C.a (LinearMap.adjoint j (e k))) =
      ∑ r, ∑ s, G (j (f r)) (j (f s)) • (C.a (f s) * C.a (f r)) := by
  have h1 : ∀ k, ∑ l, G (e k) (e l) •
        (C.a (LinearMap.adjoint j (e l)) * C.a (LinearMap.adjoint j (e k))) =
      ∑ s, G (e k) (j (f s)) • (C.a (f s) * C.a (LinearMap.adjoint j (e k))) := fun k =>
    sum_smul_adjoint e f j (G (e k)) (PairAux.aMulR C (C.a (LinearMap.adjoint j (e k))))
  have h2 : ∀ s, ∑ k, G (e k) (j (f s)) • (C.a (f s) * C.a (LinearMap.adjoint j (e k))) =
      ∑ r, G (j (f r)) (j (f s)) • (C.a (f s) * C.a (f r)) := fun s =>
    sum_smul_adjoint e f j (G.flip (j (f s))) (PairAux.aMulL C (C.a (f s)))
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm,
    Finset.sum_congr rfl fun s _ => h2 s, Finset.sum_comm]

/-- The pair annihilators are natural: if `Λ` intertwines the annihilators along `j`, it intertwines the
pair annihilators along `J`. -/
theorem pairAnn_natural {C₀ : CAR U₀ F₀} {C : CAR U F} {Λ : F₀ →ₗ[ℂ] F} {j : U₀ →ₗ[ℂ] U}
    (hΛ : ∀ u φ, C.a u (Λ φ) = Λ (C₀.a (LinearMap.adjoint j u) φ))
    {T : U →ₗ[ℂ] U →ₗ[ℂ] V} {T₀ : U₀ →ₗ[ℂ] U₀ →ₗ[ℂ] V₀} {J : V₀ →ₗ[ℂ] V}
    (hT : ∀ s t, T (j s) (j t) = J (T₀ s t)) (w : V) (φ : F₀) :
    pairAnn C T w (Λ φ) = Λ (pairAnn C₀ T₀ (LinearMap.adjoint J w) φ) := by
  have h1 := congrArg (fun A : F₀ →L[ℂ] F₀ => A φ)
    (contr_adjoint C₀ (stdOrthonormalBasis ℂ U) (stdOrthonormalBasis ℂ U₀) j
      (PairAux.halfForm T w))
  have h2 : pairAnn C₀ T₀ (LinearMap.adjoint J w) =
      ∑ r, ∑ s, PairAux.halfForm T w (j (stdOrthonormalBasis ℂ U₀ r))
        (j (stdOrthonormalBasis ℂ U₀ s)) • (C₀.a (stdOrthonormalBasis ℂ U₀ s) *
          C₀.a (stdOrthonormalBasis ℂ U₀ r)) := by
    unfold pairAnn
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [LinearMap.adjoint_inner_left, ← hT]
    rfl
  rw [h2, ← h1]
  unfold pairAnn
  simp only [_root_.sum_apply, _root_.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  change _ • C.a _ (C.a _ (Λ φ)) = _ • Λ (C₀.a _ (C₀.a _ φ))
  rw [hΛ, hΛ]
  rfl

/-- The energy as a sum of squares. -/
theorem re_inner_hamiltonian (C : CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V) (φ : F) :
    (⟪φ, hamiltonian C T φ⟫_ℂ).re = ∑ m, ‖pairAnn C T (stdOrthonormalBasis ℂ V m) φ‖ ^ 2 :=
  re_inner_sumSq (fun m => pairAnn C T (stdOrthonormalBasis ℂ V m)) φ

/-- `w ↦ b(T* w) φ` as a conjugate linear map. -/
def pairAnnAt (C : CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V) (φ : F) : V →ₗ⋆[ℂ] F where
  toFun w := pairAnn C T w φ
  map_add' w w' := by rw [pairAnn_add]; rfl
  map_smul' z w := by rw [pairAnn_smul]; rfl

/-- The comparison of the energies. -/
theorem energy_natural {C₀ : CAR U₀ F₀} {C : CAR U F} {Λ : F₀ →ₗ[ℂ] F} {j : U₀ →ₗ[ℂ] U}
    (hΛ : ∀ u φ, C.a u (Λ φ) = Λ (C₀.a (LinearMap.adjoint j u) φ))
    {T : U →ₗ[ℂ] U →ₗ[ℂ] V} {T₀ : U₀ →ₗ[ℂ] U₀ →ₗ[ℂ] V₀} {J : V₀ →ₗ[ℂ] V}
    (hT : ∀ s t, T (j s) (j t) = J (T₀ s t)) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (h₁ : ∀ φ, c₁ * ‖φ‖ ^ 2 ≤ ‖Λ φ‖ ^ 2) (h₂ : ∀ v, c₂ * ‖v‖ ^ 2 ≤ ‖J v‖ ^ 2) (φ : F₀) :
    c₁ * c₂ * (⟪φ, hamiltonian C₀ T₀ φ⟫_ℂ).re ≤ (⟪Λ φ, hamiltonian C T (Λ φ)⟫_ℂ).re := by
  rw [re_inner_hamiltonian, re_inner_hamiltonian]
  have h3 := sum_norm_sq_le (pairAnnAt C₀ T₀ φ) (stdOrthonormalBasis ℂ V₀)
    (fun m => LinearMap.adjoint J (stdOrthonormalBasis ℂ V m)) (g := c₂) fun v => by
      simp only [LinearMap.adjoint_inner_left]
      rw [(stdOrthonormalBasis ℂ V₀).sum_sq_norm_inner_right,
        (stdOrthonormalBasis ℂ V).sum_sq_norm_inner_right]
      exact h₂ v
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h3 hc₁.le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [pairAnn_natural hΛ hT]
  exact h₁ _

/-- A vector in the kernel of the Hamiltonian is mapped to the kernel. -/
theorem hamiltonian_natural_eq_zero {C₀ : CAR U₀ F₀} {C : CAR U F} {Λ : F₀ →ₗ[ℂ] F}
    {j : U₀ →ₗ[ℂ] U} (hΛ : ∀ u φ, C.a u (Λ φ) = Λ (C₀.a (LinearMap.adjoint j u) φ))
    {T : U →ₗ[ℂ] U →ₗ[ℂ] V} {T₀ : U₀ →ₗ[ℂ] U₀ →ₗ[ℂ] V₀} {J : V₀ →ₗ[ℂ] V}
    (hT : ∀ s t, T (j s) (j t) = J (T₀ s t)) {φ : F₀} (hφ : hamiltonian C₀ T₀ φ = 0) :
    hamiltonian C T (Λ φ) = 0 := by
  have h1 : ∀ m, pairAnnAt C₀ T₀ φ (stdOrthonormalBasis ℂ V₀ m) = 0 :=
    eq_zero_of_sumSq (fun m => pairAnn C₀ T₀ (stdOrthonormalBasis ℂ V₀ m)) (by
      have h2 : (⟪φ, hamiltonian C₀ T₀ φ⟫_ℂ).re = 0 := by
        rw [hφ, inner_zero_right, Complex.zero_re]
      exact h2)
  have h2 : ∀ w, pairAnn C₀ T₀ w φ = 0 := fun w => by
    change pairAnnAt C₀ T₀ φ w = 0
    rw [← PairAux.sum_inner_smul (stdOrthonormalBasis ℂ V₀)]
    exact Finset.sum_eq_zero fun m _ => by rw [h1 m, smul_zero]
  refine sumSq_apply_eq_zero (fun m => pairAnn C T (stdOrthonormalBasis ℂ V m)) fun m => ?_
  rw [pairAnn_natural hΛ hT, h2, map_zero]

/-- The constrained gap. In the range of `Λ`, on the orthogonal complement of the part of the kernel of
the Hamiltonian that lies in this range, the energy is at least `c₁ c₂ γ`. -/
theorem constrained_gap [FiniteDimensional ℂ F₀] {γ c₁ c₂ : ℝ}
    (hγ : 0 ≤ γ) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) {C₀ : CAR U₀ F₀} {C : CAR U F} {Λ : F₀ →ₗ[ℂ] F}
    {j : U₀ →ₗ[ℂ] U} (hΛ : ∀ u φ, C.a u (Λ φ) = Λ (C₀.a (LinearMap.adjoint j u) φ))
    {T : U →ₗ[ℂ] U →ₗ[ℂ] V} {T₀ : U₀ →ₗ[ℂ] U₀ →ₗ[ℂ] V₀} {J : V₀ →ₗ[ℂ] V}
    (hT : ∀ s t, T (j s) (j t) = J (T₀ s t)) (hΛ1 : ∀ φ, ‖Λ φ‖ ≤ ‖φ‖)
    (h₁ : ∀ φ, c₁ * ‖φ‖ ^ 2 ≤ ‖Λ φ‖ ^ 2) (h₂ : ∀ v, c₂ * ‖v‖ ^ 2 ≤ ‖J v‖ ^ 2)
    (hgap : ∀ φ, γ * (⟪φ, hamiltonian C₀ T₀ φ⟫_ℂ).re ≤ ‖hamiltonian C₀ T₀ φ‖ ^ 2)
    {p : F} (hp : p ∈ LinearMap.range Λ)
    (hpk : ∀ κ ∈ LinearMap.range Λ, hamiltonian C T κ = 0 → ⟪κ, p⟫_ℂ = 0) :
    c₁ * c₂ * γ * ‖p‖ ^ 2 ≤ (⟪p, hamiltonian C T p⟫_ℂ).re := by
  obtain ⟨φ, hφ⟩ := hp
  set H₀ := hamiltonian C₀ T₀ with hH₀
  have hH₀s : ∀ φ χ, ⟪H₀ φ, χ⟫_ℂ = ⟪φ, H₀ χ⟫_ℂ := sumSq_inner _
  obtain ⟨a, ha, d, hd, rfl⟩ :=
    (LinearMap.ker (H₀ : F₀ →ₗ[ℂ] F₀)).exists_add_mem_mem_orthogonal φ
  have ha0 : H₀ a = 0 := ha
  have h3 : γ * ‖d‖ ^ 2 ≤ (⟪d, H₀ d⟫_ℂ).re :=
    gap_on_compl H₀ hH₀s (fun φ => by
      rw [re_inner_hamiltonian]; positivity) hgap d fun κ hκ => hd κ hκ
  have h4 : (⟪a + d, H₀ (a + d)⟫_ℂ).re = (⟪d, H₀ d⟫_ℂ).re := by
    rw [map_add, ha0, zero_add, inner_add_left, ← hH₀s a d, ha0, inner_zero_left, zero_add]
  have h5 := energy_natural hΛ hT hc₁ h₁ h₂ (a + d)
  rw [← hH₀, h4, hφ] at h5
  have h14 : ⟪p, Λ a⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (hpk _ ⟨a, rfl⟩ (hamiltonian_natural_eq_zero hΛ hT ha0))
  have h11 : ⟪p, p⟫_ℂ = ⟪p, Λ d⟫_ℂ := by
    have h13 : p = Λ a + Λ d := by rw [← map_add, hφ]
    have h15 : ⟪p, p⟫_ℂ = ⟪p, Λ a + Λ d⟫_ℂ := congrArg _ h13
    rw [h15, inner_add_right, h14, zero_add]
  have h10 : ‖p‖ * ‖p‖ ≤ ‖p‖ * ‖Λ d‖ := by
    rw [← pow_two, ← re_inner_self, h11]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h12 : ‖p‖ ≤ ‖Λ d‖ := by
    rcases (norm_nonneg p).eq_or_lt with h0 | h0
    · rw [← h0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_left h10 h0
  have h9 : ‖p‖ ^ 2 ≤ ‖d‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h12.trans (hΛ1 d)) 2
  calc c₁ * c₂ * γ * ‖p‖ ^ 2 ≤ c₁ * c₂ * γ * ‖d‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h9 (by positivity)
    _ = c₁ * c₂ * (γ * ‖d‖ ^ 2) := by ring
    _ ≤ c₁ * c₂ * (⟪d, H₀ d⟫_ℂ).re := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ _ := h5

/-- The gap with pins, for any two representations of the anticommutation relations and any
intertwining map `Λ` whose range consists of the vectors without particles in `W`. -/
theorem gap_of_intertwiner [FiniteDimensional ℂ F] [FiniteDimensional ℂ F₀] {γ c₁ c₂ K B : ℝ}
    (hγ : 0 < γ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hB : 0 ≤ B) {k : ℕ}
    {C₀ : CAR U₀ F₀} {C : CAR U F} {Λ : F₀ →ₗ[ℂ] F} {j : U₀ →ₗ[ℂ] U}
    (hΛ : ∀ u φ, C.a u (Λ φ) = Λ (C₀.a (LinearMap.adjoint j u) φ))
    {T : U →ₗ[ℂ] U →ₗ[ℂ] V} {T₀ : U₀ →ₗ[ℂ] U₀ →ₗ[ℂ] V₀} {J : V₀ →ₗ[ℂ] V}
    (hT : ∀ s t, T (j s) (j t) = J (T₀ s t)) (hΛ1 : ∀ φ, ‖Λ φ‖ ≤ ‖φ‖)
    (h₁ : ∀ φ, c₁ * ‖φ‖ ^ 2 ≤ ‖Λ φ‖ ^ 2) (h₂ : ∀ v, c₂ * ‖v‖ ^ 2 ≤ ‖J v‖ ^ 2)
    (hgap : ∀ φ, γ * (⟪φ, hamiltonian C₀ T₀ φ⟫_ℂ).re ≤ ‖hamiltonian C₀ T₀ φ‖ ^ 2)
    {W : Submodule ℂ U} (hk : Module.finrank ℂ W ≤ k)
    (hrange : ∀ ψ, ψ ∈ LinearMap.range Λ ↔ ψ ∈ vac C W)
    {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {u₀ u₁ : X → U}
    (hm₀ : StronglyMeasurable u₀) (hm₁ : StronglyMeasurable u₁) (hK₀ : ∀ x, ‖u₀ x‖ ≤ K)
    (hK₁ : ∀ x, ‖u₁ x‖ ≤ K) (hB₀ : ∀ w, ∫ x, ‖⟪w, u₀ x⟫_ℂ‖ ^ 2 ∂μ ≤ B * ‖w‖ ^ 2)
    (hB₁ : ∀ w, ∫ x, ‖⟪w, u₁ x⟫_ℂ‖ ^ 2 ∂μ ≤ B * ‖w‖ ^ 2)
    (hH : ∀ ψ, (⟪ψ, hamiltonian C T ψ⟫_ℂ).re =
      2 * ∫ x, ‖C.a (u₁ x) (C.a (u₀ x) ψ)‖ ^ 2 ∂μ) (ψ : F) :
    c₁ * c₂ * γ / (2 + 16 * K ^ 2 * (k * B) + c₁ * c₂ * γ) *
        (⟪ψ, (hamiltonian C T + numberOn C W) ψ⟫_ℂ).re ≤
      ‖(hamiltonian C T + numberOn C W) ψ‖ ^ 2 := by
  have hA : 0 ≤ 16 * K ^ 2 * (k * B) := by positivity
  set A := 16 * K ^ 2 * (k * B) with hAdef
  have hc : 0 < c₁ * c₂ * γ := by positivity
  set c := c₁ * c₂ * γ with hcdef
  have hδ : 0 < c / (2 + A + c) := by positivity
  set H := hamiltonian C T with hHdef
  set N := numberOn C W with hNdef
  have hHs : ∀ φ χ, ⟪H φ, χ⟫_ℂ = ⟪φ, H χ⟫_ℂ := sumSq_inner _
  have hNs : ∀ φ χ, ⟪N φ, χ⟫_ℂ = ⟪φ, N χ⟫_ℂ := sumSq_inner _
  have hHp : ∀ φ, 0 ≤ (⟪φ, H φ⟫_ℂ).re := fun φ => by
    rw [re_inner_hamiltonian]; positivity
  have hNp : ∀ φ, 0 ≤ (⟪φ, N φ⟫_ℂ).re := fun φ => by
    rw [re_inner_numberOn]; positivity
  have hform : ∀ φ, (⟪φ, (H + N) φ⟫_ℂ).re = (⟪φ, H φ⟫_ℂ).re + (⟪φ, N φ⟫_ℂ).re := fun φ => by
    rw [_root_.add_apply, inner_add_right, Complex.add_re]
  -- the kernel of `H + N` has no particles in `W`
  have hker : ∀ κ, (H + N) κ = 0 → κ ∈ vac C W := fun κ hκ => by
    have h3 := hform κ
    rw [hκ, inner_zero_right, Complex.zero_re] at h3
    have h4 : (⟪κ, N κ⟫_ℂ).re = 0 := by linarith [hHp κ, hNp κ]
    exact mem_vac_of_basis (stdOrthonormalBasis ℂ W)
      (eq_zero_of_sumSq (fun i => C.a (stdOrthonormalBasis ℂ W i)) h4)
  refine sq_of_gap (H + N) (fun φ χ => ?_) hδ (fun ψ hψ => ?_) ψ
  · rw [_root_.add_apply, _root_.add_apply, inner_add_left, inner_add_right, hHs, hNs]
  obtain ⟨p, hp, q, hq, rfl⟩ := (vac C W).exists_add_mem_mem_orthogonal ψ
  have hpk : ∀ κ, (H + N) κ = 0 → ⟪κ, p⟫_ℂ = 0 := fun κ hκ => by
    have h3 := hψ κ hκ
    rwa [inner_add_right, hq κ (hker κ hκ), add_zero] at h3
  have hqN : ‖q‖ ^ 2 ≤ (⟪p + q, N (p + q)⟫_ℂ).re := norm_sq_le_numberOn _ W hp hq
  have hpH : (⟪p, H p⟫_ℂ).re ≤ 2 * (⟪p + q, H (p + q)⟫_ℂ).re + A * ‖q‖ ^ 2 := by
    rw [hH, hH]
    exact energy_bound C W hB hk μ hm₀ hm₁ hK₀ hK₁ hB₀ hB₁ hp hq
  -- the constrained gap
  have hpc : c * ‖p‖ ^ 2 ≤ (⟪p, H p⟫_ℂ).re := by
    refine constrained_gap hγ.le hc₁ hc₂.le hΛ hT hΛ1 h₁ h₂ hgap ((hrange p).mpr hp)
      fun κ hκ hHκ => hpk κ ?_
    have h7 : κ ∈ vac C W := (hrange κ).mp hκ
    have h8 : N κ = 0 :=
      sumSq_apply_eq_zero (fun i => C.a (stdOrthonormalBasis ℂ W i)) fun i =>
        h7 _ (stdOrthonormalBasis ℂ W i).2
    rw [_root_.add_apply, h8, add_zero]
    exact hHκ
  have hnorm : ‖p + q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := norm_sq_add (hq p hp)
  rw [hform, div_mul_eq_mul_div, div_le_iff₀ (by positivity), hnorm]
  have e1 := hHp (p + q)
  have e2 := hNp (p + q)
  generalize (⟪p + q, H (p + q)⟫_ℂ).re = hh at *
  generalize (⟪p + q, N (p + q)⟫_ℂ).re = nn at *
  have e3 : A * ‖q‖ ^ 2 ≤ A * nn := mul_le_mul_of_nonneg_left hqN hA
  have e4 : c * ‖q‖ ^ 2 ≤ c * nn := mul_le_mul_of_nonneg_left hqN hc.le
  have e5 : 0 ≤ A * hh := mul_nonneg hA e1
  have e6 : 0 ≤ c * hh := mul_nonneg hc.le e1
  have e7 : (hh + nn) * (2 + A + c) =
      2 * hh + A * hh + c * hh + (2 * nn + A * nn + c * nn) := by ring
  rw [e7]
  linarith

end Natural

end PinsAux

set_option linter.unusedVariables false in
/-- **The gap with pins.** The constant depends only on the gap `γ` of the constrained problem, the
constants `c₁`, `c₂` of the comparison of the norms, the bounds `K`, `B` of the jets, and the number
`k` of constraints. -/
theorem pinned_gap {γ c₁ c₂ K B : ℝ} (hγ : 0 < γ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (k : ℕ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (U V U₀ V₀ : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      [NormedAddCommGroup U₀] [InnerProductSpace ℂ U₀] [FiniteDimensional ℂ U₀]
      [NormedAddCommGroup V₀] [InnerProductSpace ℂ V₀] [FiniteDimensional ℂ V₀]
      (T : U →ₗ[ℂ] U →ₗ[ℂ] V) (T₀ : U₀ →ₗ[ℂ] U₀ →ₗ[ℂ] V₀) (j : U₀ →ₗ[ℂ] U) (J : V₀ →ₗ[ℂ] V),
      (∀ s t, T (j s) (j t) = J (T₀ s t)) →
      (∀ s, ‖j s‖ ≤ ‖s‖) → (∀ φ : FockSpace U₀, c₁ * ‖φ‖ ^ 2 ≤ ‖wedgeMap j φ‖ ^ 2) →
      (∀ v, c₂ * ‖v‖ ^ 2 ≤ ‖J v‖ ^ 2) →
      (∀ φ : FockSpace U₀, γ * (⟪φ, hamiltonian (fockCAR U₀) T₀ φ⟫_ℂ).re ≤
        ‖hamiltonian (fockCAR U₀) T₀ φ‖ ^ 2) →
      Module.finrank ℂ (LinearMap.range j)ᗮ ≤ k →
      ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (u₀ u₁ : X → U),
      StronglyMeasurable u₀ → StronglyMeasurable u₁ → (∀ x, ‖u₀ x‖ ≤ K) → (∀ x, ‖u₁ x‖ ≤ K) →
      (∀ w, ∫ x, ‖⟪w, u₀ x⟫_ℂ‖ ^ 2 ∂μ ≤ B * ‖w‖ ^ 2) →
      (∀ w, ∫ x, ‖⟪w, u₁ x⟫_ℂ‖ ^ 2 ∂μ ≤ B * ‖w‖ ^ 2) →
      (∀ ψ : FockSpace U, (⟪ψ, hamiltonian (fockCAR U) T ψ⟫_ℂ).re =
        2 * ∫ x, ‖(fockCAR U).a (u₁ x) ((fockCAR U).a (u₀ x) ψ)‖ ^ 2 ∂μ) →
      ∀ ψ : FockSpace U,
        δ * (⟪ψ, (hamiltonian (fockCAR U) T +
            numberOn (fockCAR U) (LinearMap.range j)ᗮ) ψ⟫_ℂ).re ≤
          ‖(hamiltonian (fockCAR U) T + numberOn (fockCAR U) (LinearMap.range j)ᗮ) ψ‖ ^ 2 := by
  have hA : 0 ≤ 16 * K ^ 2 * (k * B) := by positivity
  refine ⟨c₁ * c₂ * γ / (2 + 16 * K ^ 2 * (k * B) + c₁ * c₂ * γ), by positivity, ?_⟩
  intro U V U₀ V₀ _ _ _ _ _ _ _ _ _ _ _ _ T T₀ j J hT hj h₁ h₂ hgap hk X _ μ _ u₀ u₁ hm₀ hm₁
    hK₀ hK₁ hB₀ hB₁ hH
  exact PinsAux.gap_of_intertwiner hγ hc₁ hc₂ hB (wedgeMap_contract j) hT (wedgeMap_norm_le hj)
    h₁ h₂ hgap hk (mem_range_wedgeMap j) μ hm₀ hm₁ hK₀ hK₁ hB₀ hB₁ hH

/-- The same with the occupations of finitely many vectors `w i` that span the orthogonal complement
of `range j` and have a Gram matrix bounded below by `g`. -/
theorem numberOn_le_sum {U F : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (C : CAR U F) (W : Submodule ℂ U) {ι : Type} [Fintype ι] (w : ι → U) (hw : ∀ i, w i ∈ W)
    {g : ℝ} (hg : ∀ u ∈ W, g * ‖u‖ ^ 2 ≤ ∑ i, ‖⟪w i, u⟫_ℂ‖ ^ 2) (ψ : F) :
    g * (⟪ψ, numberOn C W ψ⟫_ℂ).re ≤ ∑ i, ‖C.a (w i) ψ‖ ^ 2 := by
  rw [PinsAux.re_inner_numberOn]
  let G : W →ₗ⋆[ℂ] F :=
    { toFun := fun u => C.a u ψ
      map_add' := fun u v => by rw [Submodule.coe_add, map_add]; rfl
      map_smul' := fun r u => by rw [Submodule.coe_smul, LinearMap.map_smulₛₗ]; rfl }
  exact PinsAux.sum_norm_sq_le G (stdOrthonormalBasis ℂ W) (fun i => ⟨w i, hw i⟩) fun v => by
    rw [(stdOrthonormalBasis ℂ W).sum_sq_norm_inner_right]
    exact hg v v.2

end LaughlinGap
