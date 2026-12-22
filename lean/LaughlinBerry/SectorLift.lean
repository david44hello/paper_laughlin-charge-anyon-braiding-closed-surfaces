-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Contraction

@[expose] public section

/-!
# The second quantization of a bounded operator on a sector

A bounded operator between two one-particle spaces acts on the products of `N` creation operators applied to
the vacuum. On the sector with `N` particles this is a bounded operator, and it depends smoothly on the
given one, as a homogeneous polynomial of degree `N`.
-/

open scoped ContDiff InnerProductSpace

noncomputable section

namespace LaughlinBerry

namespace SectorLift

open Lift Finset

variable {E E' F F' : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup E']
  [InnerProductSpace ℂ E'] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']

/-! ### Words and sectors -/

section Words

variable (W : FockRep E F)

theorem word_smul (c : ℂ) (l : List E) : word W (l.map fun f => c • f) = c ^ l.length • word W l := by
  induction l with
  | nil => simp [word_nil]
  | cons f l ih =>
    have h : W.cr (c • f) = c • W.cr f := map_smul (crₗ W) c f
    rw [List.map_cons, word_cons, ih, word_cons, h, smul_apply, map_smul, smul_smul, List.length_cons,
      pow_succ']

/-- A closed subspace that contains the words of length `N` contains the sector. -/
theorem sector_le {N : ℕ} {q : Submodule ℂ F} (hq : IsClosed (q : Set F))
    (h : ∀ l : List E, l.length = N → word W l ∈ q) : W.sector N ≤ q := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hq
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

theorem word_mem {N : ℕ} (l : List E) (h : l.length = N) : word W l ∈ W.sector N :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, h, rfl⟩)

instance (N : ℕ) : (W.sector N).HasOrthogonalProjection := by
  have : CompleteSpace (W.sector N) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  infer_instance

/-- An operator that vanishes on the orthogonal complement of the sector is determined by its values on the
words. -/
theorem ext_words {N : ℕ} {S T : F →L[ℂ] F'} (hS : ∀ ψ ∈ (W.sector N)ᗮ, S ψ = 0)
    (hT : ∀ ψ ∈ (W.sector N)ᗮ, T ψ = 0) (h : ∀ l : List E, l.length = N → S (word W l) = T (word W l)) :
    S = T := by
  have h1 : W.sector N ≤ LinearMap.ker ((S - T : F →L[ℂ] F') : F →ₗ[ℂ] F') :=
    sector_le W (S - T).isClosed_ker fun l hl => by
      rw [LinearMap.mem_ker]
      change S (word W l) - T (word W l) = 0
      rw [h l hl, sub_self]
  ext ψ
  have h2 : (W.sector N).starProjection ψ ∈ W.sector N := Submodule.starProjection_apply_mem _ ψ
  have h3 : ψ - (W.sector N).starProjection ψ ∈ (W.sector N)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal ψ
  have h4 : S ((W.sector N).starProjection ψ) = T ((W.sector N).starProjection ψ) :=
    sub_eq_zero.1 (LinearMap.mem_ker.1 (h1 h2))
  have h5 : ∀ A : F →L[ℂ] F', (∀ ψ ∈ (W.sector N)ᗮ, A ψ = 0) →
      A ψ = A ((W.sector N).starProjection ψ) := fun A hA =>
    sub_eq_zero.1 ((map_sub A _ _).symm.trans (hA _ h3))
  rw [h5 S hS, h5 T hT, h4]

theorem a_orthogonal {N : ℕ} (f : E) {ψ : F} (hψ : ψ ∈ (W.sector (N + 1))ᗮ) :
    W.a f ψ ∈ (W.sector N)ᗮ := by
  refine (Submodule.mem_orthogonal _ _).2 fun φ hφ => ?_
  rw [← Lift.inner_cr_left]
  exact (Submodule.mem_orthogonal _ _).1 hψ _ (W.cr_mem_sector f N φ hφ)

theorem lift_orthogonal {V : E ≃ₗᵢ[ℂ] E} {Γ : F ≃ₗᵢ[ℂ] F} (h : W.IsLift V Γ) {N : ℕ} {ψ : F}
    (hψ : ψ ∈ (W.sector N)ᗮ) : Γ ψ ∈ (W.sector N)ᗮ := by
  refine (Submodule.mem_orthogonal _ _).2 fun φ hφ => ?_
  obtain ⟨φ, rfl⟩ := Γ.surjective φ
  rw [Γ.inner_map_map]
  exact (Submodule.mem_orthogonal _ _).1 hψ _ ((h.sector W N φ).1 hφ)

/-- The words of length `N` as a multilinear map. -/
def words (N : ℕ) : MultilinearMap ℂ (fun _ : Fin N => E) F :=
  (ContinuousLinearMap.apply ℂ F W.vac : (F →L[ℂ] F) →ₗ[ℂ] F).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℂ N (F →L[ℂ] F)).compLinearMap fun _ => crₗ W)

theorem words_apply (N : ℕ) (g : Fin N → E) : words W N g = word W (List.ofFn g) := by
  rw [word, List.map_ofFn]
  rfl

end Words

/-! ### The operators on the sectors -/

variable [CompleteSpace E] [CompleteSpace E'] (W : FockRep E F) (W' : FockRep E' F')

/-- The number by which an operator is divided. -/
def size (T : E →L[ℂ] E') : ℂ := ((‖T‖ + 1 : ℝ) : ℂ)

theorem size_ne (T : E →L[ℂ] E') : size T ≠ 0 :=
  Complex.ofReal_ne_zero.2 (by positivity)

theorem norm_size (T : E →L[ℂ] E') : ‖size T‖ = ‖T‖ + 1 := by
  rw [size, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem norm_div_le (T : E →L[ℂ] E') : ‖(size T)⁻¹ • T‖ ≤ 1 := by
  rw [norm_smul, norm_inv, norm_size, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- The second quantization of the operator, divided by its size. -/
def quant (T : E →L[ℂ] E') : F →L[ℂ] F' :=
  (W.exists_secondQuant W' ((size T)⁻¹ • T) (norm_div_le T)).choose

theorem quant_spec (T : E →L[ℂ] E') : ‖quant W W' T‖ ≤ 1 ∧ quant W W' T W.vac = W'.vac ∧
    (∀ f ψ, quant W W' T (W.cr f ψ) = W'.cr (((size T)⁻¹ • T) f) (quant W W' T ψ)) ∧
      ∀ f ψ, W'.a f (quant W W' T ψ) =
        quant W W' T (W.a (ContinuousLinearMap.adjoint ((size T)⁻¹ • T) f) ψ) :=
  (W.exists_secondQuant W' ((size T)⁻¹ • T) (norm_div_le T)).choose_spec

theorem quant_word (T : E →L[ℂ] E') (l : List E) :
    quant W W' T (word W l) = word W' (l.map ((size T)⁻¹ • T)) := by
  induction l with
  | nil => exact (quant_spec W W' T).2.1
  | cons f l ih => rw [word_cons, (quant_spec W W' T).2.2.1, ih, List.map_cons, word_cons]

/-- The second quantization on the sector with `N` particles. -/
def lam (N : ℕ) (T : E →L[ℂ] E') : F →L[ℂ] F' :=
  size T ^ N • (quant W W' T ∘L (W.sector N).starProjection)

theorem lam_mem (N : ℕ) (T : E →L[ℂ] E') {ψ : F} (hψ : ψ ∈ W.sector N) :
    lam W W' N T ψ = size T ^ N • quant W W' T ψ := by
  rw [lam, smul_apply, ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.2 hψ]

theorem lam_orthogonal (N : ℕ) (T : E →L[ℂ] E') {ψ : F} (hψ : ψ ∈ (W.sector N)ᗮ) :
    lam W W' N T ψ = 0 := by
  rw [lam, smul_apply, ContinuousLinearMap.comp_apply,
    (Submodule.starProjection_apply_eq_zero_iff _).2 hψ, map_zero, smul_zero]

theorem lam_word (N : ℕ) (T : E →L[ℂ] E') (l : List E) (hl : l.length = N) :
    lam W W' N T (word W l) = word W' (l.map T) := by
  have h : l.map ((size T)⁻¹ • T) = (l.map T).map fun f => (size T)⁻¹ • f := by
    rw [List.map_map]
    rfl
  rw [lam_mem W W' N T (word_mem W l hl), quant_word, h, word_smul, List.length_map, hl, smul_smul,
    ← mul_pow, mul_inv_cancel₀ (size_ne T), one_pow, one_smul]

theorem norm_lam_le (N : ℕ) (T : E →L[ℂ] E') : ‖lam W W' N T‖ ≤ (‖T‖ + 1) ^ N := by
  rw [lam, norm_smul, norm_pow, norm_size]
  refine mul_le_of_le_one_right (by positivity) ?_
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (quant_spec W W' T).1).trans
    (Submodule.starProjection_norm_le _)

theorem lam_range (N : ℕ) (T : E →L[ℂ] E') (ψ : F) : lam W W' N T ψ ∈ W'.sector N := by
  have h1 : W.sector N ≤ (W'.sector N).comap (lam W W' N T : F →ₗ[ℂ] F') :=
    sector_le W ((Submodule.isClosed_topologicalClosure _).preimage (lam W W' N T).continuous)
      fun l hl => by
        change lam W W' N T (word W l) ∈ W'.sector N
        rw [lam_word W W' N T l hl]
        exact word_mem W' _ (by rw [List.length_map, hl])
  have h2 : lam W W' N T ψ = lam W W' N T ((W.sector N).starProjection ψ) := by
    refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (lam_orthogonal W W' N T ?_))
    exact Submodule.sub_starProjection_mem_orthogonal ψ
  rw [h2]
  exact h1 (Submodule.starProjection_apply_mem _ ψ)

theorem a_lam (N : ℕ) (T : E →L[ℂ] E') (f : E') (ψ : F) : W'.a f (lam W W' (N + 1) T ψ) =
    lam W W' N T (W.a (ContinuousLinearMap.adjoint T f) ψ) := by
  have h1 : ∀ φ ∈ W.sector (N + 1), W'.a f (lam W W' (N + 1) T φ) =
      lam W W' N T (W.a (ContinuousLinearMap.adjoint T f) φ) := by
    intro φ hφ
    have h2 : W.a (ContinuousLinearMap.adjoint ((size T)⁻¹ • T) f) φ =
        (size T)⁻¹ • W.a (ContinuousLinearMap.adjoint T f) φ := by
      rw [map_smulₛₗ, smul_apply, map_smulₛₗ, smul_apply, Complex.conj_conj]
    rw [lam_mem W W' _ T hφ, map_smul, (quant_spec W W' T).2.2.2, h2, map_smul, smul_smul,
      lam_mem W W' N T (W.a_mem_sector _ N φ hφ), pow_succ, mul_assoc, mul_inv_cancel₀ (size_ne T),
      mul_one]
  have h3 : ψ - (W.sector (N + 1)).starProjection ψ ∈ (W.sector (N + 1))ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal ψ
  have h4 := h1 _ (Submodule.starProjection_apply_mem (W.sector (N + 1)) ψ)
  have h5 : lam W W' (N + 1) T ψ = lam W W' (N + 1) T ((W.sector (N + 1)).starProjection ψ) :=
    sub_eq_zero.1 ((map_sub _ _ _).symm.trans (lam_orthogonal W W' _ T h3))
  have h6 : lam W W' N T (W.a (ContinuousLinearMap.adjoint T f) ψ) =
      lam W W' N T (W.a (ContinuousLinearMap.adjoint T f) ((W.sector (N + 1)).starProjection ψ)) := by
    refine sub_eq_zero.1 ?_
    rw [← map_sub, ← map_sub]
    exact lam_orthogonal W W' N T (a_orthogonal W _ h3)
  rw [h5, h4, h6]

/-! ### Polarization -/

/-- The polarized operator. -/
def pol (N : ℕ) (T : Fin N → E →L[ℂ] E') : F →L[ℂ] F' :=
  ∑ t : Finset (Fin N), (-1 : ℂ) ^ #t • lam W W' N (∑ j ∈ tᶜ, T j)

/-- Its value on a word, as a multilinear map. -/
def polWord (N : ℕ) (f : Fin N → E) : MultilinearMap ℂ (fun _ : Fin N => E →L[ℂ] E') F' :=
  ∑ σ : Equiv.Perm (Fin N), ((words W' N).compLinearMap fun i =>
    (ContinuousLinearMap.apply ℂ E' (f i) : (E →L[ℂ] E') →ₗ[ℂ] E')).domDomCongr σ

theorem polWord_apply (N : ℕ) (f : Fin N → E) (T : Fin N → E →L[ℂ] E') :
    polWord W' N f T = ∑ σ : Equiv.Perm (Fin N), words W' N fun i => T (σ i) (f i) := by
  rw [polWord, MultilinearMap.sum_apply]
  rfl

/-- The alternating sum over the sets of indices that a function does not meet. -/
theorem sum_avoid {N : ℕ} (r : Fin N → Fin N) :
    ∑ t : Finset (Fin N), (if ∀ i, r i ∈ tᶜ then (-1 : ℂ) ^ #t else 0) =
      if Function.Surjective r then 1 else 0 := by
  have h1 : (univ.filter fun t : Finset (Fin N) => ∀ i, r i ∈ tᶜ) = ((univ.image r)ᶜ).powerset := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_powerset, mem_compl]
    refine ⟨fun h x hx => ?_, fun h i hi => ?_⟩
    · rw [mem_compl, mem_image]
      rintro ⟨i, -, rfl⟩
      exact h i hx
    · exact mem_compl.1 (h hi) (mem_image_of_mem r (mem_univ i))
  have h2 : (univ.image r)ᶜ = ∅ ↔ Function.Surjective r := by
    rw [compl_eq_empty_iff, eq_univ_iff_forall]
    refine forall_congr' fun x => ?_
    rw [mem_image]
    simp
  rw [← sum_filter, h1]
  have h3 := congrArg (Int.cast : ℤ → ℂ) (sum_powerset_neg_one_pow_card (x := (univ.image r)ᶜ))
  simp only [h2] at h3
  push_cast at h3
  exact h3

theorem pol_word (N : ℕ) (T : Fin N → E →L[ℂ] E') (f : Fin N → E) :
    pol W W' N T (word W (List.ofFn f)) = polWord W' N f T := by
  have h1 : ∀ t : Finset (Fin N), lam W W' N (∑ j ∈ tᶜ, T j) (word W (List.ofFn f)) =
      ∑ r : Fin N → Fin N, if ∀ i, r i ∈ tᶜ then words W' N fun i => T (r i) (f i) else 0 := by
    intro t
    rw [lam_word W W' N _ _ (List.length_ofFn), List.map_ofFn, ← words_apply]
    have h2 : (⇑(∑ j ∈ tᶜ, T j) ∘ f) = fun i => ∑ j ∈ tᶜ, T j (f i) := by
      funext i
      exact ContinuousLinearMap.sum_apply _ _ _
    rw [h2, MultilinearMap.map_sum_finset (words W' N) (fun i j => T j (f i)) fun _ => tᶜ, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext r
    simp [Fintype.mem_piFinset]
  rw [pol, ContinuousLinearMap.sum_apply, polWord_apply]
  simp only [smul_apply, h1, smul_sum]
  rw [sum_comm]
  have h3 : ∀ r : Fin N → Fin N, (∑ t : Finset (Fin N), (-1 : ℂ) ^ #t •
      (if ∀ i, r i ∈ tᶜ then words W' N fun i => T (r i) (f i) else 0)) =
      if Function.Surjective r then words W' N fun i => T (r i) (f i) else 0 := by
    intro r
    have h4 := congrArg (fun c : ℂ => c • words W' N fun i => T (r i) (f i)) (sum_avoid r)
    simp only [sum_smul, ite_smul, one_smul, zero_smul] at h4
    rw [← h4]
    refine sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl fun r _ => h3 r, ← sum_filter]
  symm
  refine sum_bij (fun σ _ => (σ : Fin N → Fin N)) (fun σ _ => mem_filter.2 ⟨mem_univ _, σ.surjective⟩)
    (fun σ _ τ _ h => DFunLike.coe_injective h) (fun r hr => ?_) fun σ _ => rfl
  exact ⟨Equiv.ofBijective r (Finite.surjective_iff_bijective.1 (mem_filter.1 hr).2), mem_univ _, rfl⟩

theorem pol_orthogonal (N : ℕ) (T : Fin N → E →L[ℂ] E') {ψ : F} (hψ : ψ ∈ (W.sector N)ᗮ) :
    pol W W' N T ψ = 0 := by
  rw [pol, ContinuousLinearMap.sum_apply]
  refine sum_eq_zero fun t _ => ?_
  rw [smul_apply, lam_orthogonal W W' N _ hψ, smul_zero]

theorem pol_ext (N : ℕ) (T : Fin N → E →L[ℂ] E') {S : F →L[ℂ] F'}
    (hS : ∀ ψ ∈ (W.sector N)ᗮ, S ψ = 0) (h : ∀ f : Fin N → E, polWord W' N f T = S (word W (List.ofFn f))) :
    pol W W' N T = S := by
  refine ext_words W (fun ψ hψ => pol_orthogonal W W' N T hψ) hS fun l hl => ?_
  obtain ⟨f, rfl⟩ : ∃ f : Fin N → E, l = List.ofFn f := by
    subst hl
    exact ⟨l.get, (List.ofFn_get l).symm⟩
  rw [← h, pol_word]

/-- The polarized operator as a multilinear map. -/
def polMap (N : ℕ) : MultilinearMap ℂ (fun _ : Fin N => E →L[ℂ] E') (F →L[ℂ] F') :=
  MultilinearMap.mk' (pol W W' N)
    (fun T i x y => pol_ext W W' N _ (fun ψ hψ => by
        rw [add_apply, pol_orthogonal W W' N _ hψ, pol_orthogonal W W' N _ hψ, add_zero])
      fun f => by rw [MultilinearMap.map_update_add, add_apply, pol_word, pol_word])
    (fun T i c x => pol_ext W W' N _ (fun ψ hψ => by
        rw [smul_apply, pol_orthogonal W W' N _ hψ, smul_zero])
      fun f => by rw [MultilinearMap.map_update_smul, smul_apply, pol_word])

theorem norm_polMap_le (N : ℕ) : ∃ C : ℝ, ∀ T : Fin N → E →L[ℂ] E',
    ‖polMap W W' N T‖ ≤ C * ∏ i, ‖T i‖ := by
  refine ⟨(∑ _t : Finset (Fin N), ((N : ℝ) + 1) ^ N) * 2 ^ N, fun T => ?_⟩
  refine (polMap W W' N).bound_of_shell (ε := fun _ => 1) (c := fun _ => 2) (fun _ => one_pos)
    (fun _ => by norm_num) (fun T h1 h2 => ?_) T
  have h3 : ‖pol W W' N T‖ ≤ ∑ _t : Finset (Fin N), ((N : ℝ) + 1) ^ N := by
    refine norm_sum_le_of_le _ fun t _ => ?_
    rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (norm_lam_le W W' N _).trans ?_
    have h4 : ‖∑ j ∈ tᶜ, T j‖ ≤ N := by
      refine (norm_sum_le_of_le _ fun j _ => (h2 j).le).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (card_le_univ _).trans (by simp)
    gcongr
  have h5 : (1 : ℝ) ≤ 2 ^ N * ∏ i, ‖T i‖ := by
    have h6 : ∏ _i : Fin N, (1 / 2 : ℝ) ≤ ∏ i, ‖T i‖ := by
      gcongr with i
      simpa using h1 i
    rw [prod_const, card_univ, Fintype.card_fin] at h6
    calc (1 : ℝ) = 2 ^ N * (1 / 2) ^ N := by rw [← mul_pow]; norm_num
      _ ≤ _ := by gcongr
  rw [mul_assoc]
  refine h3.trans (le_mul_of_one_le_right ?_ h5)
  exact sum_nonneg fun _ _ => by positivity

theorem lam_eq (N : ℕ) (T : E →L[ℂ] E') :
    lam W W' N T = (N.factorial : ℂ)⁻¹ • polMap W W' N fun _ => T := by
  have h0 : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  have h1 : pol W W' N (fun _ => T) = (N.factorial : ℂ) • lam W W' N T := by
    refine pol_ext W W' N _ (fun ψ hψ => ?_) fun f => ?_
    · rw [smul_apply, lam_orthogonal W W' N T hψ, smul_zero]
    · rw [polWord_apply, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_apply,
        lam_word W W' N T _ List.length_ofFn, List.map_ofFn, words_apply, Nat.cast_smul_eq_nsmul]
      rfl
  change _ = (N.factorial : ℂ)⁻¹ • pol W W' N fun _ => T
  rw [h1, inv_smul_smul₀ h0]

theorem contDiff_lam (N : ℕ) : ContDiff ℝ ∞ (lam W W' N) := by
  obtain ⟨C, hC⟩ := norm_polMap_le W W' N
  have h1 : ContDiff ℂ ∞ fun T : E →L[ℂ] E' => (polMap W W' N).mkContinuous C hC fun _ => T :=
    ((polMap W W' N).mkContinuous C hC).contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)
  have h2 : lam W W' N = fun T : E →L[ℂ] E' =>
      (N.factorial : ℂ)⁻¹ • (polMap W W' N).mkContinuous C hC fun _ => T := by
    funext T
    exact lam_eq W W' N T
  rw [h2]
  exact (h1.restrict_scalars ℝ).const_smul ((N.factorial : ℂ)⁻¹)

end SectorLift

open SectorLift in
/-- **The second quantization on the sectors.** `Λ N T` vanishes on the vectors orthogonal to the sector
with `N` particles. -/
theorem exists_sectorLift {E E' F F' : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup F']
    [InnerProductSpace ℂ F'] [CompleteSpace F'] (W : FockRep E F) (W' : FockRep E' F') :
    ∃ Λ : ℕ → (E →L[ℂ] E') → F →L[ℂ] F', (∀ N, ContDiff ℝ ∞ (Λ N)) ∧
      (∀ N T (l : List E), l.length = N →
        Λ N T ((l.map W.cr).prod W.vac) = (l.map fun f => W'.cr (T f)).prod W'.vac) ∧
      (∀ N T, ∀ ψ ∈ (W.sector N)ᗮ, Λ N T ψ = 0) ∧ (∀ N T ψ, Λ N T ψ ∈ W'.sector N) ∧
      (∀ N T f ψ, W'.a f (Λ (N + 1) T ψ) = Λ N T (W.a (ContinuousLinearMap.adjoint T f) ψ)) ∧
      (∀ N (c : ℂ) T, Λ N (c • T) = c ^ N • Λ N T) ∧
      (∀ N T (V : E ≃ₗᵢ[ℂ] E) (Γ : F ≃ₗᵢ[ℂ] F), W.IsLift V Γ → ∀ ψ,
        Λ N (T ∘L (V : E →L[ℂ] E)) ψ = Λ N T (Γ ψ)) ∧
      ∀ N T (V : E' ≃ₗᵢ[ℂ] E') (Γ : F' ≃ₗᵢ[ℂ] F'), W'.IsLift V Γ → ∀ ψ,
        Λ N ((V : E' →L[ℂ] E') ∘L T) ψ = Γ (Λ N T ψ) := by
  refine ⟨lam W W', contDiff_lam W W', fun N T l hl => ?_, fun N T ψ hψ => lam_orthogonal W W' N T hψ,
    lam_range W W', a_lam W W', fun N c T => ?_, fun N T V Γ h ψ => ?_, fun N T V Γ h ψ => ?_⟩
  · refine (lam_word W W' N T l hl).trans ?_
    rw [Lift.word, List.map_map]
    rfl
  · refine ext_words W (fun ψ hψ => lam_orthogonal W W' N _ hψ)
      (fun ψ hψ => by rw [smul_apply, lam_orthogonal W W' N T hψ, smul_zero]) fun l hl => ?_
    have h1 : l.map (c • T) = (l.map T).map fun f => c • f := by
      rw [List.map_map]
      rfl
    rw [lam_word W W' N _ l hl, h1, word_smul, List.length_map, hl, smul_apply, lam_word W W' N T l hl]
  · have h1 : lam W W' N (T ∘L (V : E →L[ℂ] E)) =
        lam W W' N T ∘L (Γ.toContinuousLinearEquiv : F →L[ℂ] F) := by
      refine ext_words W (fun ψ hψ => lam_orthogonal W W' N _ hψ)
        (fun ψ hψ => lam_orthogonal W W' N T (lift_orthogonal W h hψ)) fun l hl => ?_
      refine (lam_word W W' N _ l hl).trans ?_
      change _ = lam W W' N T (Γ (Lift.word W l))
      rw [Lift.lift_word h, lam_word W W' N T _ (by rw [List.length_map, hl]), List.map_map]
      rfl
    exact congrArg (fun A : F →L[ℂ] F' => A ψ) h1
  · have h1 : lam W W' N ((V : E' →L[ℂ] E') ∘L T) =
        (Γ.toContinuousLinearEquiv : F' →L[ℂ] F') ∘L lam W W' N T := by
      refine ext_words W (fun ψ hψ => lam_orthogonal W W' N _ hψ) (fun ψ hψ => ?_) fun l hl => ?_
      · rw [ContinuousLinearMap.comp_apply, lam_orthogonal W W' N T hψ, map_zero]
      · refine (lam_word W W' N _ l hl).trans ?_
        change _ = Γ (lam W W' N T (Lift.word W l))
        rw [lam_word W W' N T l hl, Lift.lift_word h, List.map_map]
        rfl
    exact congrArg (fun A : F →L[ℂ] F' => A ψ) h1

end LaughlinBerry
