-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Fock
public import LaughlinBerry.Net

@[expose] public section

/-!
# The algebras of local measurements

* `localAlg_star`: the neutral measurements of a subspace form a closed star algebra.
* `localAlg_comm`: measurements of orthogonal subspaces commute, if one of them is neutral.
* `cr_mul_a_mem`: the operators `a(u)* a(v)` with `u`, `v` in `K` are neutral measurements of `K`.
* `FockNet`: a net whose algebras are the neutral measurements of the ranges of commuting projections.
* `FockNet.quad`, `FockNet.quartic`: products of creation and annihilation operators of vectors with rapid
  tails are local.
-/

open scoped InnerProductSpace
open MeasureTheory

noncomputable section

namespace LaughlinBerry

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-! ### Words of creation operators, the sectors and the parity -/

namespace FockAlg

variable (W : FockRep E F)

theorem inner_cr_left (f : E) (ψ φ : F) : ⟪W.cr f ψ, φ⟫_ℂ = ⟪ψ, W.a f φ⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left (W.a f) φ ψ

theorem inner_cr_right (f : E) (ψ φ : F) : ⟪ψ, W.cr f φ⟫_ℂ = ⟪W.a f ψ, φ⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right (W.a f) ψ φ

theorem adjoint_cr (f : E) : ContinuousLinearMap.adjoint (W.cr f) = W.a f :=
  ContinuousLinearMap.adjoint_adjoint (W.a f)

theorem a_cr_apply (f g : E) (ψ : F) :
    W.a f (W.cr g ψ) = ⟪f, g⟫_ℂ • ψ - W.cr g (W.a f ψ) := by
  have h : W.a f (W.cr g ψ) + W.cr g (W.a f ψ) = ⟪f, g⟫_ℂ • ψ :=
    congrArg (fun A : F →L[ℂ] F => A ψ) (W.car f g)
  exact eq_sub_of_add_eq h

/-- `‖a(f)ψ‖² + ‖a(f)*ψ‖² = ‖f‖²‖ψ‖²`. -/
theorem norm_sq_a_add (f : E) (ψ : F) :
    ‖W.a f ψ‖ ^ 2 + ‖W.cr f ψ‖ ^ 2 = ‖f‖ ^ 2 * ‖ψ‖ ^ 2 := by
  have h2 := congrArg (fun φ : F => ⟪ψ, φ⟫_ℂ) (a_cr_apply W f f ψ)
  simp only [inner_sub_right, inner_smul_right] at h2
  rw [← inner_cr_left W f ψ (W.cr f ψ), inner_cr_right W f ψ (W.a f ψ), inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    eq_sub_iff_add_eq] at h2
  rw [add_comm]
  exact_mod_cast h2

theorem norm_a_le (f : E) : ‖W.a f‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← norm_sq_a_add W f ψ]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem norm_cr_eq (f : E) : ‖W.cr f‖ = ‖W.a f‖ :=
  LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (W.a f)

theorem norm_cr_vac (f : E) : ‖W.cr f W.vac‖ = ‖f‖ := by
  have h := norm_sq_a_add W f W.vac
  rw [W.a_vac, W.norm_vac, norm_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

/-- The product of creation operators applied to the vacuum. -/
def word (l : List E) : F := (l.map W.cr).prod W.vac

theorem word_nil : word W [] = W.vac := rfl

theorem word_cons (f : E) (l : List E) : word W (f :: l) = W.cr f (word W l) := by
  simp [word]

/-- The span of the products of `n` creation operators applied to the vacuum. -/
def alg (n : ℕ) : Submodule ℂ F :=
  Submodule.span ℂ {ψ | ∃ l : List E, l.length = n ∧ ψ = (l.map W.cr).prod W.vac}

theorem sector_eq (n : ℕ) : W.sector n = (alg W n).topologicalClosure := rfl

theorem word_mem {n : ℕ} (l : List E) (h : l.length = n) : word W l ∈ alg W n :=
  Submodule.subset_span ⟨l, h, rfl⟩

/-- A linear map that sends the words of length `n` to a subspace sends their span to it. -/
theorem map_alg {T : F →L[ℂ] F} {n : ℕ} {q : Submodule ℂ F}
    (h : ∀ l : List E, l.length = n → T (word W l) ∈ q) {ψ : F} (hψ : ψ ∈ alg W n) : T ψ ∈ q := by
  have h1 : alg W n ≤ q.comap (T : F →ₗ[ℂ] F) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, hl, rfl⟩
    exact h l hl
  exact h1 hψ

omit [CompleteSpace F] in
theorem map_closure {T : F →L[ℂ] F} {p q : Submodule ℂ F} (h : ∀ ψ ∈ p, T ψ ∈ q) {ψ : F}
    (hψ : ψ ∈ p.topologicalClosure) : T ψ ∈ q.topologicalClosure :=
  map_mem_closure (s := (p : Set F)) (t := (q : Set F)) T.continuous hψ h

theorem cr_mem_alg (f : E) (n : ℕ) {ψ : F} (hψ : ψ ∈ alg W n) : W.cr f ψ ∈ alg W (n + 1) := by
  refine map_alg W (fun l hl => ?_) hψ
  rw [← word_cons]
  exact word_mem W _ (by simp [hl])

theorem a_vac_word (f : E) (l : List E) (hl : l.length = 0) : W.a f (word W l) = 0 := by
  rw [List.length_eq_zero_iff.1 hl, word_nil, W.a_vac]

theorem a_word_mem (f : E) (n : ℕ) : ∀ l : List E, l.length = n + 1 → W.a f (word W l) ∈ alg W n := by
  induction n with
  | zero =>
    intro l hl
    obtain ⟨g, l', rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    have hl' : l'.length = 0 := by simpa using hl
    rw [word_cons, a_cr_apply, a_vac_word W f l' hl', map_zero, sub_zero]
    exact Submodule.smul_mem _ _ (word_mem W l' hl')
  | succ n ih =>
    intro l hl
    obtain ⟨g, l', rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    have hl' : l'.length = n + 1 := by simpa using hl
    rw [word_cons, a_cr_apply]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (word_mem W l' hl'))
      (cr_mem_alg W g n (ih l' hl'))

theorem inner_alg {n : ℕ} {x : F} (h : ∀ l : List E, l.length = n → ⟪x, word W l⟫_ℂ = 0) {y : F}
    (hy : y ∈ alg W n) : ⟪x, y⟫_ℂ = 0 := by
  have h1 : alg W n ≤ LinearMap.ker (innerSL ℂ x : F →ₗ[ℂ] ℂ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, hl, rfl⟩
    exact h l hl
  exact h1 hy

theorem word_orthogonal (l : List E) : ∀ l' : List E, l.length ≠ l'.length →
    ⟪word W l, word W l'⟫_ℂ = 0 := by
  induction l with
  | nil =>
    intro l' h
    cases l' with
    | nil => exact absurd rfl h
    | cons g t => rw [word_nil, word_cons, inner_cr_right, W.a_vac, inner_zero_left]
  | cons f t ih =>
    intro l' h
    rw [word_cons, inner_cr_left]
    cases l' with
    | nil => rw [word_nil, W.a_vac, inner_zero_right]
    | cons g s =>
      refine inner_alg W (n := s.length) (fun l'' hl'' => ih l'' ?_) (a_word_mem W f _ _ (by simp))
      intro h1
      exact h (by simp [h1, hl''])

omit [CompleteSpace F] in
theorem inner_closure {p q : Submodule ℂ F} (h : ∀ x ∈ p, ∀ y ∈ q, ⟪x, y⟫_ℂ = 0) {x y : F}
    (hx : x ∈ p.topologicalClosure) (hy : y ∈ q.topologicalClosure) : ⟪x, y⟫_ℂ = 0 := by
  have h1 : ∀ x ∈ p, ⟪x, y⟫_ℂ = 0 := fun x hx =>
    closure_minimal (s := (q : Set F)) (t := {y | ⟪x, y⟫_ℂ = 0}) (fun y hy => h x hx y hy)
      (isClosed_eq (by fun_prop) continuous_const) hy
  exact closure_minimal (s := (p : Set F)) (t := {x | ⟪x, y⟫_ℂ = 0}) (fun x hx => h1 x hx)
    (isClosed_eq (by fun_prop) continuous_const) hx

theorem sector_orthogonal {m n : ℕ} (h : m ≠ n) {ψ φ : F} (hψ : ψ ∈ W.sector m)
    (hφ : φ ∈ W.sector n) : ⟪ψ, φ⟫_ℂ = 0 := by
  refine inner_closure (p := alg W m) (q := alg W n) (fun x hx y hy => ?_) hψ hφ
  rw [← inner_conj_symm, inner_alg W (fun l hl => ?_) hx, map_zero]
  rw [← inner_conj_symm, inner_alg W (fun l' hl' => ?_) hy, map_zero]
  exact word_orthogonal W l l' (by omega)

theorem sector_dense : (⨆ n, W.sector n).topologicalClosure = ⊤ := by
  refine top_unique ?_
  rw [← W.cyclic]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨l, rfl⟩
  exact (le_iSup W.sector l.length) ((alg W l.length).le_topologicalClosure (word_mem W l rfl))

/-- Two operators that agree on the sectors are equal. -/
theorem ext_sector {S T : F →L[ℂ] F} (h : ∀ n, ∀ ψ ∈ W.sector n, S ψ = T ψ) : S = T := by
  have h1 : (⨆ n, W.sector n).topologicalClosure ≤ LinearMap.ker ((S - T : F →L[ℂ] F) : F →ₗ[ℂ] F) := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun n ψ hψ => ?_) (S - T).isClosed_ker
    simp [h n ψ hψ]
  rw [sector_dense] at h1
  ext ψ
  have h2 : (S - T) ψ = 0 := h1 (Submodule.mem_top (x := ψ))
  exact sub_eq_zero.1 h2

theorem a_mem_sector (f : E) (n : ℕ) {ψ : F} (hψ : ψ ∈ W.sector (n + 1)) : W.a f ψ ∈ W.sector n :=
  map_closure (fun _ h => map_alg W (a_word_mem W f n) h) hψ

theorem a_sector_zero (f : E) {ψ : F} (hψ : ψ ∈ W.sector 0) : W.a f ψ = 0 := by
  have h : W.a f ψ ∈ (⊥ : Submodule ℂ F).topologicalClosure :=
    map_closure (fun _ h => map_alg W (fun l hl => (Submodule.mem_bot ℂ).2 (a_vac_word W f l hl)) h) hψ
  have h0 : IsClosed ((⊥ : Submodule ℂ F) : Set F) := by simp
  rwa [h0.submodule_topologicalClosure_eq, Submodule.mem_bot] at h

theorem cr_mem_sector (f : E) (n : ℕ) {ψ : F} (hψ : ψ ∈ W.sector n) : W.cr f ψ ∈ W.sector (n + 1) :=
  map_closure (fun _ h => cr_mem_alg W f n h) hψ

/-- The closed span of the sectors with an even number of particles. -/
def even : Submodule ℂ F := (⨆ n, W.sector (2 * n)).topologicalClosure

instance : (even W).HasOrthogonalProjection := by
  unfold even
  infer_instance

/-- The parity: `1` on the even sectors and `-1` on the odd ones. -/
def parity : F →L[ℂ] F := ((even W).reflection.toContinuousLinearEquiv : F →L[ℂ] F)

theorem parity_apply (ψ : F) : parity W ψ = (even W).reflection ψ := rfl

theorem parity_even (n : ℕ) {ψ : F} (hψ : ψ ∈ W.sector (2 * n)) : parity W ψ = ψ := by
  rw [parity_apply]
  exact Submodule.reflection_mem_subspace_eq_self
    (Submodule.le_topologicalClosure _ (le_iSup (fun n => W.sector (2 * n)) n hψ))

theorem parity_odd (n : ℕ) {ψ : F} (hψ : ψ ∈ W.sector (2 * n + 1)) : parity W ψ = -ψ := by
  rw [parity_apply]
  refine Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg ?_
  have h1 : even W ≤ LinearMap.ker (innerSL ℂ ψ : F →ₗ[ℂ] ℂ) := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun m φ hφ => ?_) (innerSL ℂ ψ).isClosed_ker
    exact sector_orthogonal W (by omega) hψ hφ
  refine (Submodule.mem_orthogonal _ _).2 fun φ hφ => ?_
  have h2 : ⟪ψ, φ⟫_ℂ = 0 := h1 hφ
  rw [← inner_conj_symm, h2, map_zero]

theorem parity_sector (n : ℕ) {ψ : F} (hψ : ψ ∈ W.sector n) : parity W ψ = (-1 : ℂ) ^ n • ψ := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [parity_even W m hψ, pow_mul]; simp
  · rw [parity_odd W m hψ, pow_succ, pow_mul]; simp

theorem parity_mul_self : parity W * parity W = 1 := by
  ext ψ
  exact Submodule.reflection_reflection (even W) ψ

theorem parity_mul_a (f : E) : parity W * W.a f = -(W.a f * parity W) := by
  refine ext_sector W fun n ψ hψ => ?_
  change parity W (W.a f ψ) = -(W.a f (parity W ψ))
  rw [parity_sector W n hψ, map_smul]
  cases n with
  | zero => simp [a_sector_zero W f hψ]
  | succ n =>
    rw [parity_sector W n (a_mem_sector W f n hψ), pow_succ, mul_neg_one, neg_smul, neg_neg]

theorem parity_mul_cr (f : E) : parity W * W.cr f = -(W.cr f * parity W) := by
  refine ext_sector W fun n ψ hψ => ?_
  change parity W (W.cr f ψ) = -(W.cr f (parity W ψ))
  rw [parity_sector W n hψ, map_smul, parity_sector W (n + 1) (cr_mem_sector W f n hψ), pow_succ,
    mul_neg_one, neg_smul]

/-- Neutral operators commute with the parity. -/
theorem parity_mul_neutral {T : F →L[ℂ] F} (hT : W.Neutral T) : parity W * T = T * parity W := by
  refine ext_sector W fun n ψ hψ => ?_
  change parity W (T ψ) = T (parity W ψ)
  rw [parity_sector W n hψ, map_smul, parity_sector W n (hT n ψ hψ).1]

/-! ### The double commutant -/

theorem parity_mul_gens {K : Submodule ℂ E} {B : F →L[ℂ] F} (hB : B ∈ W.gens K) :
    parity W * B = -(B * parity W) := by
  obtain ⟨f, -, rfl | rfl⟩ := hB
  · exact parity_mul_a W f
  · exact parity_mul_cr W f

theorem cr_anti (f g : E) : W.cr f * W.cr g + W.cr g * W.cr f = 0 := by
  have h := congrArg star (W.anti g f)
  rwa [star_add, star_mul, star_mul, star_zero] at h

/-- The generators of orthogonal subspaces anticommute. -/
theorem gens_anti {K K' : Submodule ℂ E} (h : ∀ u ∈ K, ∀ v ∈ K', ⟪u, v⟫_ℂ = 0) {B G : F →L[ℂ] F}
    (hB : B ∈ W.gens K) (hG : G ∈ W.gens K') : B * G = -(G * B) := by
  obtain ⟨f, hf, rfl | rfl⟩ := hB <;> obtain ⟨g, hg, rfl | rfl⟩ := hG
  · exact eq_neg_of_add_eq_zero_left (W.anti f g)
  · have h1 : W.a f * W.cr g + W.cr g * W.a f = ⟪f, g⟫_ℂ • (1 : F →L[ℂ] F) := W.car f g
    rw [h f hf g hg, zero_smul] at h1
    exact eq_neg_of_add_eq_zero_left h1
  · have h1 : W.a g * W.cr f + W.cr f * W.a g = ⟪g, f⟫_ℂ • (1 : F →L[ℂ] F) := W.car g f
    rw [← inner_conj_symm, h f hf g hg, map_zero, zero_smul] at h1
    exact eq_neg_of_add_eq_zero_right h1
  · exact eq_neg_of_add_eq_zero_left (cr_anti W f g)

/-- A measurement that commutes with the parity commutes with the generators of orthogonal subspaces. -/
theorem mem_centralizer_gens {K K' : Submodule ℂ E} (h : ∀ u ∈ K, ∀ v ∈ K', ⟪u, v⟫_ℂ = 0)
    {T : F →L[ℂ] F} (hT : T ∈ W.fieldAlg K') (hP : parity W * T = T * parity W) :
    T ∈ (W.gens K).centralizer := by
  refine Set.mem_centralizer_iff.2 fun B hB => ?_
  have h1 : parity W * B ∈ (W.gens K').centralizer := by
    refine Set.mem_centralizer_iff.2 fun G hG => ?_
    have h2 := parity_mul_gens W hG
    have h3 := gens_anti W h hB hG
    calc G * (parity W * B) = -(-(G * parity W)) * B := by noncomm_ring
      _ = parity W * -(G * B) := by rw [← h2]; noncomm_ring
      _ = parity W * B * G := by rw [← h3]; noncomm_ring
  have h2 : parity W * B * T = T * (parity W * B) := Set.mem_centralizer_iff.1 hT _ h1
  calc B * T = parity W * parity W * B * T := by rw [parity_mul_self, one_mul]
    _ = parity W * (parity W * B * T) := by noncomm_ring
    _ = parity W * T * parity W * B := by rw [h2]; noncomm_ring
    _ = T * (parity W * parity W) * B := by rw [hP]; noncomm_ring
    _ = T * B := by rw [parity_mul_self, mul_one]

/-- Measurements of orthogonal subspaces commute, if one of them is neutral. -/
theorem comm_of_neutral {K K' : Submodule ℂ E} (h : ∀ u ∈ K, ∀ v ∈ K', ⟪u, v⟫_ℂ = 0)
    {S T : F →L[ℂ] F} (hS : S ∈ W.fieldAlg K) (hT : T ∈ W.localAlg K') : S * T = T * S :=
  (Set.mem_centralizer_iff.1 hS T
    (mem_centralizer_gens W h hT.2 (parity_mul_neutral W hT.1))).symm

theorem star_gens {K : Submodule ℂ E} : ∀ B ∈ W.gens K, star B ∈ W.gens K := by
  rintro _ ⟨f, hf, rfl | rfl⟩
  · exact ⟨f, hf, Or.inr rfl⟩
  · exact ⟨f, hf, Or.inl (adjoint_cr W f)⟩

theorem star_mem_fieldAlg {K : Submodule ℂ E} {T : F →L[ℂ] F} (hT : T ∈ W.fieldAlg K) :
    star T ∈ W.fieldAlg K :=
  Set.star_mem_centralizer' (fun _ h => Set.star_mem_centralizer' (star_gens W) h) hT

theorem neutral_mul {S T : F →L[ℂ] F} (hS : W.Neutral S) (hT : W.Neutral T) : W.Neutral (S * T) := by
  intro n ψ hψ
  refine ⟨(hS n _ (hT n ψ hψ).1).1, ?_⟩
  have h : ContinuousLinearMap.adjoint (S * T) =
      ContinuousLinearMap.adjoint T * ContinuousLinearMap.adjoint S := star_mul S T
  rw [h]
  exact (hT n _ (hS n ψ hψ).2).2

theorem neutral_add {S T : F →L[ℂ] F} (hS : W.Neutral S) (hT : W.Neutral T) : W.Neutral (S + T) := by
  intro n ψ hψ
  refine ⟨Submodule.add_mem _ (hS n ψ hψ).1 (hT n ψ hψ).1, ?_⟩
  rw [map_add]
  exact Submodule.add_mem _ (hS n ψ hψ).2 (hT n ψ hψ).2

theorem neutral_star {T : F →L[ℂ] F} (hT : W.Neutral T) : W.Neutral (star T) := by
  intro n ψ hψ
  refine ⟨(hT n ψ hψ).2, ?_⟩
  have h : ContinuousLinearMap.adjoint (star T) = T := star_star T
  rw [h]
  exact (hT n ψ hψ).1

theorem neutral_algebraMap (c : ℂ) : W.Neutral (algebraMap ℂ (F →L[ℂ] F) c) := by
  have h : ∀ (c : ℂ) (n : ℕ), ∀ ψ ∈ W.sector n, algebraMap ℂ (F →L[ℂ] F) c ψ ∈ W.sector n := by
    intro c n ψ hψ
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c hψ
  intro n ψ hψ
  refine ⟨h c n ψ hψ, ?_⟩
  have h1 : ContinuousLinearMap.adjoint (algebraMap ℂ (F →L[ℂ] F) c) =
      algebraMap ℂ (F →L[ℂ] F) (star c) := (algebraMap_star_comm c).symm
  rw [h1]
  exact h _ n ψ hψ

theorem isClosed_neutral : IsClosed {T : F →L[ℂ] F | W.Neutral T} := by
  have hs : ∀ n, IsClosed (W.sector n : Set F) := fun n => Submodule.isClosed_topologicalClosure _
  simp only [FockRep.Neutral, Set.ofPred_forall]
  refine isClosed_iInter fun n => isClosed_iInter fun ψ => isClosed_iInter fun _ => ?_
  refine IsClosed.and ?_ ?_
  · exact (hs n).preimage (ContinuousLinearMap.apply ℂ F ψ).continuous
  · exact (hs n).preimage ((ContinuousLinearMap.apply ℂ F ψ).continuous.comp
      (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := F) (F := F)).continuous)

/-- The closed star algebra of the neutral measurements of `K`. -/
def starAlg (K : Submodule ℂ E) : StarSubalgebra ℂ (F →L[ℂ] F) where
  carrier := W.localAlg K
  mul_mem' hS hT := ⟨neutral_mul W hS.1 hT.1, Set.mul_mem_centralizer hS.2 hT.2⟩
  add_mem' hS hT := ⟨neutral_add W hS.1 hT.1, Set.add_mem_centralizer hS.2 hT.2⟩
  algebraMap_mem' c := ⟨neutral_algebraMap W c,
    Set.mem_centralizer_iff.2 fun B _ => (Algebra.commutes c B).symm⟩
  star_mem' hT := ⟨neutral_star W hT.1, star_mem_fieldAlg W hT.2⟩

theorem isClosed_localAlg (K : Submodule ℂ E) : IsClosed (W.localAlg K) :=
  (isClosed_neutral W).inter (Set.isClosed_centralizer _)

theorem gens_subset (K : Submodule ℂ E) : W.gens K ⊆ W.fieldAlg K :=
  Set.subset_centralizer_centralizer

theorem a_mem_fieldAlg {K : Submodule ℂ E} {u : E} (hu : u ∈ K) : W.a u ∈ W.fieldAlg K :=
  gens_subset W K ⟨u, hu, Or.inl rfl⟩

theorem cr_mem_fieldAlg {K : Submodule ℂ E} {u : E} (hu : u ∈ K) : W.cr u ∈ W.fieldAlg K :=
  gens_subset W K ⟨u, hu, Or.inr rfl⟩

theorem cr_mul_a_sector (u v : E) (n : ℕ) {ψ : F} (hψ : ψ ∈ W.sector n) :
    (W.cr u * W.a v) ψ ∈ W.sector n := by
  change W.cr u (W.a v ψ) ∈ W.sector n
  cases n with
  | zero => rw [a_sector_zero W v hψ, map_zero]; exact Submodule.zero_mem _
  | succ n => exact cr_mem_sector W u n (a_mem_sector W v n hψ)

theorem adjoint_cr_mul_a (u v : E) :
    ContinuousLinearMap.adjoint (W.cr u * W.a v) = W.cr v * W.a u := by
  have h : ContinuousLinearMap.adjoint (W.cr u * W.a v) =
      ContinuousLinearMap.adjoint (W.a v) * ContinuousLinearMap.adjoint (W.cr u) :=
    star_mul (W.cr u) (W.a v)
  rw [h, adjoint_cr]
  rfl

theorem cr_mul_a_mem {K : Submodule ℂ E} {u v : E} (hu : u ∈ K) (hv : v ∈ K) :
    W.cr u * W.a v ∈ W.localAlg K := by
  refine ⟨fun n ψ hψ => ⟨cr_mul_a_sector W u v n hψ, ?_⟩,
    Set.mul_mem_centralizer (cr_mem_fieldAlg W hu) (a_mem_fieldAlg W hv)⟩
  rw [adjoint_cr_mul_a]
  exact cr_mul_a_sector W v u n hψ

end FockAlg

namespace FockRep

variable (W : FockRep E F)

/-- The norm of an annihilation operator. -/
theorem norm_a (f : E) : ‖W.a f‖ = ‖f‖ ∧ ‖W.cr f‖ = ‖f‖ := by
  have h : ‖f‖ ≤ ‖W.cr f‖ := by
    have h1 := (W.cr f).le_opNorm W.vac
    rwa [FockAlg.norm_cr_vac, W.norm_vac, mul_one] at h1
  have h2 := FockAlg.norm_a_le W f
  have h3 := FockAlg.norm_cr_eq W f
  constructor <;> linarith

/-- The sectors are orthogonal and span the Fock space. -/
theorem sector_orthogonal {m n : ℕ} (h : m ≠ n) (ψ φ : F) (hψ : ψ ∈ W.sector m) (hφ : φ ∈ W.sector n) :
    ⟪ψ, φ⟫_ℂ = 0 :=
  FockAlg.sector_orthogonal W h hψ hφ

theorem sector_dense : (⨆ n, W.sector n).topologicalClosure = ⊤ :=
  FockAlg.sector_dense W

/-- An annihilation operator lowers the particle number, and a creation operator raises it. -/
theorem a_mem_sector (f : E) (n : ℕ) (ψ : F) (hψ : ψ ∈ W.sector (n + 1)) : W.a f ψ ∈ W.sector n :=
  FockAlg.a_mem_sector W f n hψ

theorem a_sector_zero (f : E) (ψ : F) (hψ : ψ ∈ W.sector 0) : W.a f ψ = 0 :=
  FockAlg.a_sector_zero W f hψ

theorem cr_mem_sector (f : E) (n : ℕ) (ψ : F) (hψ : ψ ∈ W.sector n) : W.cr f ψ ∈ W.sector (n + 1) :=
  FockAlg.cr_mem_sector W f n hψ

/-- Products `a(u)* a(v)` are neutral measurements. -/
theorem cr_mul_a_mem (K : Submodule ℂ E) {u v : E} (hu : u ∈ K) (hv : v ∈ K) :
    W.cr u * W.a v ∈ W.localAlg K :=
  FockAlg.cr_mul_a_mem W hu hv

/-- The neutral measurements of `K` form a closed star algebra. -/
theorem localAlg_star (K : Submodule ℂ E) : ∃ S : StarSubalgebra ℂ (F →L[ℂ] F),
    (S : Set (F →L[ℂ] F)) = W.localAlg K ∧ IsClosed (S : Set (F →L[ℂ] F)) :=
  ⟨FockAlg.starAlg W K, rfl, FockAlg.isClosed_localAlg W K⟩

theorem localAlg_mono {K K' : Submodule ℂ E} (h : K ≤ K') : W.localAlg K ⊆ W.localAlg K' := by
  intro T hT
  refine ⟨hT.1, Set.centralizer_subset (Set.centralizer_subset ?_) hT.2⟩
  rintro _ ⟨f, hf, hB⟩
  exact ⟨f, h hf, hB⟩

/-- **Measurements of orthogonal subspaces commute.** -/
theorem localAlg_comm {K K' : Submodule ℂ E} (h : ∀ u ∈ K, ∀ v ∈ K', ⟪u, v⟫_ℂ = 0) {S T : F →L[ℂ] F}
    (hS : S ∈ W.localAlg K) (hT : T ∈ W.localAlg K') : S * T = T * S :=
  FockAlg.comm_of_neutral W h hS.2 hT

/-- The even part of a measurement: it has the same compression to every sector, the norm does not grow,
and it commutes with the neutral measurements of orthogonal subspaces. -/
theorem exists_even_part {K : Submodule ℂ E} {T : F →L[ℂ] F} (hT : T ∈ W.fieldAlg K) :
    ∃ T' : F →L[ℂ] F, ‖T'‖ ≤ ‖T‖ ∧
      (∀ n, ∀ ψ ∈ W.sector n, ∀ φ ∈ W.sector n, ⟪φ, T' ψ⟫_ℂ = ⟪φ, T ψ⟫_ℂ) ∧
      ∀ K' : Submodule ℂ E, (∀ u ∈ K, ∀ v ∈ K', ⟪u, v⟫_ℂ = 0) → ∀ S ∈ W.localAlg K', S * T' = T' * S :=
  ⟨T, le_rfl, fun _ _ _ _ _ => rfl, fun _ h _ hS => (FockAlg.comm_of_neutral W h hT hS).symm⟩

end FockRep

/-- A net of local measurements: the cells carry commuting orthogonal projections `Q Z` in the
one-particle space, additive in the set `Z` of cells. -/
structure FockNet (κ : ℝ) (W : FockRep E F) extends Net κ F where
  Q : Set Λ → E →L[ℂ] E
  Q_proj : ∀ Z, (∀ u v, ⟪Q Z u, v⟫_ℂ = ⟪u, Q Z v⟫_ℂ) ∧ ∀ u, Q Z (Q Z u) = Q Z u
  Q_mono : ∀ Z Z', Z ⊆ Z' → ∀ u, Q Z' (Q Z u) = Q Z u ∧ Q Z (Q Z' u) = Q Z u
  Q_univ : ∀ u, Q Set.univ u = u
  Q_disj : ∀ Z Z', Disjoint Z Z' → ∀ u, Q Z (Q Z' u) = 0
  A_eq : ∀ Z, (A Z : Set (F →L[ℂ] F)) = W.localAlg (LinearMap.range (Q Z : E →ₗ[ℂ] E))

namespace FockNet

variable {κ : ℝ} {W : FockRep E F}

/-- The vector is concentrated at the cell `x`, with strength `b`. -/
def Vec (N : FockNet κ W) (C : ℕ → ℝ) (x : N.Λ) (b : ℝ) (u : E) : Prop :=
  ‖u‖ ≤ C 0 * b ∧ ∀ r m : ℕ, ‖u - N.Q (N.ball x r) u‖ ≤ C m * b / (1 + r) ^ m

end FockNet

/-! ### Truncation of the vectors -/

namespace FockAlg

/-- The operators `S n` approximate `T`, faster than any power of `n`. -/
def Approx (c : ℕ → ℝ) (b : ℝ) (T : F →L[ℂ] F) (S : ℕ → F →L[ℂ] F) : Prop :=
  ‖T‖ ≤ c 0 * b ∧ ∀ n m : ℕ, ‖T - S n‖ ≤ c m * b / (1 + n) ^ m

/-- The constants for the approximation of a product. -/
def mulConst (c c' : ℕ → ℝ) (m : ℕ) : ℝ := c m * c' 0 + 2 * c 0 * c' m

theorem mulConst_nonneg {c c' : ℕ → ℝ} (hc : ∀ m, 0 ≤ c m) (hc' : ∀ m, 0 ≤ c' m) (m : ℕ) :
    0 ≤ mulConst c c' m := by
  have h1 := mul_nonneg (hc m) (hc' 0)
  have h2 := mul_nonneg (hc 0) (hc' m)
  unfold mulConst
  linarith

theorem Approx.mul {c c' : ℕ → ℝ} {b b' : ℝ} {T T' : F →L[ℂ] F} {S S' : ℕ → F →L[ℂ] F}
    (hc : ∀ m, 0 ≤ c m) (hc' : ∀ m, 0 ≤ c' m) (hb : 0 ≤ b) (hb' : 0 ≤ b') (h : Approx c b T S)
    (h' : Approx c' b' T' S') :
    Approx (mulConst c c') (b * b') (T * T') fun n => S n * S' n := by
  refine ⟨?_, fun n m => ?_⟩
  · have h1 : 0 ≤ c 0 * b * (c' 0 * b') :=
      mul_nonneg (mul_nonneg (hc 0) hb) (mul_nonneg (hc' 0) hb')
    refine (norm_mul_le_of_le h.1 h'.1).trans ?_
    calc c 0 * b * (c' 0 * b') ≤ 3 * (c 0 * b * (c' 0 * b')) := by linarith
      _ = mulConst c c' 0 * (b * b') := by unfold mulConst; ring
  · exact (Net.mul_sub_mul_le m (by simp) hc hb h.1 h'.1 (h.2 n) (h'.2 n)).trans_eq
      (by unfold mulConst; ring)

/-- The integral of operators in a closed star algebra lies in it. -/
theorem integral_mem_alg {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    (A : StarSubalgebra ℂ (F →L[ℂ] F)) (hA : IsClosed (A : Set (F →L[ℂ] F))) {T : Y → F →L[ℂ] F}
    (hT : Integrable T ν) (h : ∀ y, T y ∈ A) : ∫ y, T y ∂ν ∈ A := by
  let p : Submodule ℝ (F →L[ℂ] F) := A.toSubalgebra.toSubmodule.restrictScalars ℝ
  by_cases hν : ν = 0
  · rw [hν, integral_zero_measure]
    exact zero_mem A
  · have : NeZero ν := ⟨hν⟩
    have h1 : ⨍ y, T y ∂ν ∈ (p : Set (F →L[ℂ] F)) :=
      Convex.average_mem p.convex hA (Filter.Eventually.of_forall h) hT
    rw [← measure_smul_average]
    exact p.smul_mem _ h1

/-- An integral of operators that are uniformly local at one cell. -/
theorem local_integral {κ : ℝ} {N : Net κ F} {c : ℕ → ℝ} {x : N.Λ} {b : ℝ} {Y : Type}
    [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν] {T : Y → F →L[ℂ] F}
    {S : Y → ℕ → F →L[ℂ] F} (hT : StronglyMeasurable T)
    (hS : ∀ n, StronglyMeasurable fun y => S y n) (h : ∀ y, Approx c b (T y) (S y))
    (hA : ∀ y, ∀ n : ℕ, S y n ∈ N.A (N.ball x n)) :
    N.Local (fun m => (1 + 2 ^ m) * c m + c 0) x (ν.real Set.univ * b) (∫ y, T y ∂ν) := by
  have hTi : Integrable T ν := Integrable.of_bound hT.aestronglyMeasurable (c 0 * b)
    (Filter.Eventually.of_forall fun y => (h y).1)
  have hSi : ∀ n, Integrable (fun y => S y n) ν := fun n =>
    Integrable.of_bound (hS n).aestronglyMeasurable (c 0 * b + c 0 * b)
      (Filter.Eventually.of_forall fun y => by
        have h1 := norm_sub_le (T y) (T y - S y n)
        have h2 := (h y).2 n 0
        rw [sub_sub_cancel] at h1
        rw [pow_zero, div_one] at h2
        exact h1.trans (add_le_add (h y).1 h2))
  refine Net.Local.of_approx (fun n => ∫ y, S y n ∂ν)
    (fun n => integral_mem_alg _ (N.closed _) (hSi n) fun y => hA y n) (fun n m => ?_) ?_
  · rw [← integral_sub hTi (hSi n)]
    exact (norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall fun y => (h y).2 n m)).trans_eq (by ring)
  · exact (norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall fun y => (h y).1)).trans_eq (by ring)

variable (W : FockRep E F)

theorem a_sub (u v : E) : W.a (u - v) = W.a u - W.a v := map_sub W.a u v

theorem cr_sub (u v : E) : W.cr (u - v) = W.cr u - W.cr v := by
  unfold FockRep.cr
  rw [a_sub, map_sub]

theorem continuous_a : Continuous fun u => W.a u :=
  (LipschitzWith.mk_one fun u v => by
    rw [dist_eq_norm, dist_eq_norm, ← a_sub]
    exact norm_a_le W _).continuous

theorem continuous_cr : Continuous fun u => W.cr u :=
  (LipschitzWith.mk_one fun u v => by
    rw [dist_eq_norm, dist_eq_norm, ← cr_sub, norm_cr_eq]
    exact norm_a_le W _).continuous

/-- A product of two creators and two annihilators in terms of quadratic terms. -/
theorem quartic_eq (u₁ u₂ v₂ v₁ : E) : W.cr u₁ * W.cr u₂ * W.a v₂ * W.a v₁ =
    ⟪v₂, u₂⟫_ℂ • (W.cr u₁ * W.a v₁) - W.cr u₁ * W.a v₂ * (W.cr u₂ * W.a v₁) := by
  have h : W.a v₂ * W.cr u₂ + W.cr u₂ * W.a v₂ = ⟪v₂, u₂⟫_ℂ • (1 : F →L[ℂ] F) := W.car v₂ u₂
  calc W.cr u₁ * W.cr u₂ * W.a v₂ * W.a v₁
      = W.cr u₁ * (W.a v₂ * W.cr u₂ + W.cr u₂ * W.a v₂) * W.a v₁ -
        W.cr u₁ * W.a v₂ * (W.cr u₂ * W.a v₁) := by noncomm_ring
    _ = _ := by rw [h, mul_smul_comm, smul_mul_assoc, mul_one]

theorem quartic_mem {K : Submodule ℂ E} {u₁ u₂ v₂ v₁ : E} (hu₁ : u₁ ∈ K) (hu₂ : u₂ ∈ K)
    (hv₂ : v₂ ∈ K) (hv₁ : v₁ ∈ K) :
    W.cr u₁ * W.cr u₂ * W.a v₂ * W.a v₁ ∈ W.localAlg K := by
  have h : ∀ {u v : E}, u ∈ K → v ∈ K → W.cr u * W.a v ∈ starAlg W K := cr_mul_a_mem W
  rw [quartic_eq]
  exact sub_mem (S := StarSubalgebra ℂ (F →L[ℂ] F)) (H := starAlg W K)
    (SMulMemClass.smul_mem _ (h hu₁ hv₁)) (mul_mem (h hu₁ hv₂) (h hu₂ hv₁))

variable {W} {κ : ℝ}

/-- The truncation of a vector to the ball of radius `n`. -/
def trunc (N : FockNet κ W) (x : N.Λ) (n : ℕ) (u : E) : E := N.Q (N.ball x n) u

theorem trunc_mem (N : FockNet κ W) (x : N.Λ) (n : ℕ) (u : E) :
    trunc N x n u ∈ LinearMap.range (N.Q (N.ball x n) : E →ₗ[ℂ] E) := ⟨u, rfl⟩

theorem mem_A (N : FockNet κ W) {Z : Set N.Λ} {T : F →L[ℂ] F}
    (h : T ∈ W.localAlg (LinearMap.range (N.Q Z : E →ₗ[ℂ] E))) : T ∈ N.A Z := by
  rw [← N.A_eq] at h
  exact h

theorem approx_vec {N : FockNet κ W} {C : ℕ → ℝ} {x : N.Λ} {b : ℝ} {u : E} (hb : 0 ≤ b)
    (h : N.Vec C x b u) : ‖u‖ ≤ |C 0| * b ∧
      ∀ n m : ℕ, ‖u - trunc N x n u‖ ≤ |C m| * b / (1 + n) ^ m := by
  refine ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hb), fun n m => (h.2 n m).trans ?_⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hb) (by positivity)

theorem approx_a {N : FockNet κ W} {C : ℕ → ℝ} {x : N.Λ} {b : ℝ} {u : E} (hb : 0 ≤ b)
    (h : N.Vec C x b u) :
    Approx (fun m => |C m|) b (W.a u) fun n => W.a (trunc N x n u) := by
  refine ⟨(norm_a_le W u).trans (approx_vec hb h).1, fun n m => ?_⟩
  rw [← a_sub]
  exact (norm_a_le W _).trans ((approx_vec hb h).2 n m)

theorem approx_cr {N : FockNet κ W} {C : ℕ → ℝ} {x : N.Λ} {b : ℝ} {u : E} (hb : 0 ≤ b)
    (h : N.Vec C x b u) :
    Approx (fun m => |C m|) b (W.cr u) fun n => W.cr (trunc N x n u) := by
  refine ⟨((norm_cr_eq W u).trans_le (norm_a_le W u)).trans (approx_vec hb h).1, fun n m => ?_⟩
  rw [← cr_sub, norm_cr_eq]
  exact (norm_a_le W _).trans ((approx_vec hb h).2 n m)

theorem approx_quad {N : FockNet κ W} {C C' : ℕ → ℝ} {x : N.Λ} {b b' : ℝ} {u v : E} (hb : 0 ≤ b)
    (hb' : 0 ≤ b') (hu : N.Vec C x b u) (hv : N.Vec C' x b' v) :
    Approx (mulConst (fun m => |C m|) fun m => |C' m|) (b * b') (W.cr u * W.a v)
      fun n => W.cr (trunc N x n u) * W.a (trunc N x n v) :=
  (approx_cr hb hu).mul (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) hb hb' (approx_a hb' hv)

theorem quad_trunc_mem (N : FockNet κ W) (x : N.Λ) (u v : E) (n : ℕ) :
    W.cr (trunc N x n u) * W.a (trunc N x n v) ∈ N.A (N.ball x n) :=
  mem_A N (cr_mul_a_mem W (trunc_mem N x n u) (trunc_mem N x n v))

theorem measurable_trunc {N : FockNet κ W} (x : N.Λ) (n : ℕ) {Y : Type} [MeasurableSpace Y]
    {u : Y → E} (hu : StronglyMeasurable u) : StronglyMeasurable fun y => trunc N x n (u y) :=
  (N.Q (N.ball x n)).continuous.comp_stronglyMeasurable hu

theorem measurable_a {Y : Type} [MeasurableSpace Y] {u : Y → E} (hu : StronglyMeasurable u) :
    StronglyMeasurable fun y => W.a (u y) :=
  (continuous_a W).comp_stronglyMeasurable hu

theorem measurable_cr {Y : Type} [MeasurableSpace Y] {u : Y → E} (hu : StronglyMeasurable u) :
    StronglyMeasurable fun y => W.cr (u y) :=
  (continuous_cr W).comp_stronglyMeasurable hu

end FockAlg

namespace FockNet

open FockAlg

/-- **Quadratic terms.** -/
theorem quad (κ : ℝ) (C C' : ℕ → ℝ) : ∃ C₁ : ℕ → ℝ, ∀ (E F : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep E F) (N : FockNet κ W) (x : N.Λ) (b b' : ℝ) (u v : E), 0 ≤ b → 0 ≤ b' →
    N.Vec C x b u → N.Vec C' x b' v → N.Local C₁ x (b * b') (W.cr u * W.a v) := by
  let c := mulConst (fun m => |C m|) fun m => |C' m|
  refine ⟨fun m => (1 + 2 ^ m) * c m + c 0, ?_⟩
  intro E F _ _ _ _ _ W N x b b' u v hb hb' hu hv
  have h := approx_quad hb hb' hu hv
  exact Net.Local.of_approx _ (quad_trunc_mem N x u v) h.2 h.1

/-- **Integrals of quadratic terms** whose vectors are concentrated at one cell. -/
theorem integral_quad (κ : ℝ) (C : ℕ → ℝ) : ∃ C₁ : ℕ → ℝ, ∀ (E F : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep E F) (N : FockNet κ W) (x : N.Λ) (b b' : ℝ) (Y : Type) [MeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] (u v : Y → E), 0 ≤ b → 0 ≤ b' →
    StronglyMeasurable u → StronglyMeasurable v → (∀ y, N.Vec C x b (u y)) → (∀ y, N.Vec C x b' (v y)) →
      N.Local C₁ x (ν.real Set.univ * (b * b')) (∫ y, W.cr (u y) * W.a (v y) ∂ν) := by
  let c := mulConst (fun m => |C m|) fun m => |C m|
  refine ⟨fun m => (1 + 2 ^ m) * c m + c 0, ?_⟩
  intro E F _ _ _ _ _ W N x b b' Y _ ν _ u v hb hb' hum hvm hu hv
  exact local_integral ((measurable_cr hum).mul (measurable_a hvm))
    (fun n => (measurable_cr (measurable_trunc x n hum)).mul (measurable_a (measurable_trunc x n hvm)))
    (fun y => approx_quad hb hb' (hu y) (hv y)) fun y => quad_trunc_mem N x (u y) (v y)

/-- **Integrals of quartic terms** whose vectors are concentrated at one cell. -/
theorem integral_quartic (κ : ℝ) (C : ℕ → ℝ) : ∃ C₁ : ℕ → ℝ, ∀ (E F : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep E F) (N : FockNet κ W) (x : N.Λ) (b₁ b₂ b₃ b₄ : ℝ) (Y : Type) [MeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] (u₁ u₂ v₂ v₁ : Y → E), 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → 0 ≤ b₄ →
    StronglyMeasurable u₁ → StronglyMeasurable u₂ → StronglyMeasurable v₂ → StronglyMeasurable v₁ →
    (∀ y, N.Vec C x b₁ (u₁ y)) → (∀ y, N.Vec C x b₂ (u₂ y)) → (∀ y, N.Vec C x b₃ (v₂ y)) →
    (∀ y, N.Vec C x b₄ (v₁ y)) →
      N.Local C₁ x (ν.real Set.univ * (b₁ * b₂ * b₃ * b₄))
        (∫ y, W.cr (u₁ y) * W.cr (u₂ y) * W.a (v₂ y) * W.a (v₁ y) ∂ν) := by
  let c₀ : ℕ → ℝ := fun m => |C m|
  let c := mulConst (mulConst (mulConst c₀ c₀) c₀) c₀
  refine ⟨fun m => (1 + 2 ^ m) * c m + c 0, ?_⟩
  intro E F _ _ _ _ _ W N x b₁ b₂ b₃ b₄ Y _ ν _ u₁ u₂ v₂ v₁ hb₁ hb₂ hb₃ hb₄ mu₁ mu₂ mv₂ mv₁
    hu₁ hu₂ hv₂ hv₁
  have h0 : ∀ m, 0 ≤ c₀ m := fun _ => abs_nonneg _
  have h1 := mulConst_nonneg h0 h0
  have h2 := mulConst_nonneg h1 h0
  have hb₁₂ := mul_nonneg hb₁ hb₂
  have hb₁₃ := mul_nonneg hb₁₂ hb₃
  refine local_integral
    (S := fun y n => W.cr (trunc N x n (u₁ y)) * W.cr (trunc N x n (u₂ y)) *
      W.a (trunc N x n (v₂ y)) * W.a (trunc N x n (v₁ y)))
    ((((measurable_cr mu₁).mul (measurable_cr mu₂)).mul (measurable_a mv₂)).mul (measurable_a mv₁))
    (fun n => (((measurable_cr (measurable_trunc x n mu₁)).mul
      (measurable_cr (measurable_trunc x n mu₂))).mul (measurable_a (measurable_trunc x n mv₂))).mul
      (measurable_a (measurable_trunc x n mv₁))) (fun y => ?_) fun y n => ?_
  · exact (((approx_cr hb₁ (hu₁ y)).mul h0 h0 hb₁ hb₂ (approx_cr hb₂ (hu₂ y))).mul h1 h0 hb₁₂ hb₃
      (approx_a hb₃ (hv₂ y))).mul h2 h0 hb₁₃ hb₄ (approx_a hb₄ (hv₁ y))
  · exact mem_A N (quartic_mem W (trunc_mem N x n _) (trunc_mem N x n _) (trunc_mem N x n _)
      (trunc_mem N x n _))

end FockNet

end LaughlinBerry
