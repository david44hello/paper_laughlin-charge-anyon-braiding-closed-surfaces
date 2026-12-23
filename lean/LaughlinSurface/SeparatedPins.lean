-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.PinsGap
public import LaughlinDefs

@[expose] public section

/-!
# Separated pins

For points at a distance bounded below, the projection `Π_D` can be replaced by the sum of the
projections to the normalized evaluations at the single points.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinGap

noncomputable section

namespace LaughlinSurface

variable {A : ℝ}

namespace SeparatedPins

section Operators

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- If `γ A ≤ A²` for a positive operator, then `A ≥ γ` on the orthogonal complement of its kernel. -/
theorem coercive_of_gap [FiniteDimensional ℂ F] {B : F →L[ℂ] F}
    (hs : ∀ φ ψ, ⟪B φ, ψ⟫_ℂ = ⟪φ, B ψ⟫_ℂ) (hp : ∀ ψ, 0 ≤ (⟪ψ, B ψ⟫_ℂ).re) {γ : ℝ}
    (hB : ∀ ψ, γ * (⟪ψ, B ψ⟫_ℂ).re ≤ ‖B ψ‖ ^ 2) {ψ : F}
    (hψ : ∀ φ, B φ = 0 → ⟪φ, ψ⟫_ℂ = 0) : γ * ‖ψ‖ ^ 2 ≤ (⟪ψ, B ψ⟫_ℂ).re := by
  have hsym : (B : F →ₗ[ℂ] F).IsSymmetric := hs
  set b := hsym.eigenvectorBasis rfl with hb
  set l := hsym.eigenvalues rfl with hl
  have h1 : ∀ i, B (b i) = (l i : ℂ) • b i := hsym.apply_eigenvectorBasis rfl
  have h2 : ∀ i, ⟪b i, B ψ⟫_ℂ = l i * ⟪b i, ψ⟫_ℂ := fun i => by
    rw [← hs, h1, inner_smul_left, conj_ofReal]
  have h3 : (⟪ψ, B ψ⟫_ℂ).re = ∑ i, l i * ‖⟪b i, ψ⟫_ℂ‖ ^ 2 := by
    rw [← b.sum_inner_mul_inner, re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h2, ← inner_conj_symm ψ]
    have h : conj ⟪b i, ψ⟫_ℂ * (l i * ⟪b i, ψ⟫_ℂ) = ((l i * ‖⟪b i, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [← conj_mul']
      ring
    rw [h, ofReal_re]
  rw [h3, ← b.sum_sq_norm_inner_right ψ, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h4 : (⟪b i, B (b i)⟫_ℂ).re = l i := by
    rw [h1, inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one]
    simp
  have h5 : ‖B (b i)‖ ^ 2 = l i ^ 2 := by
    rw [h1, norm_smul, b.norm_eq_one, mul_one, norm_real, Real.norm_eq_abs, sq_abs]
  have h6 := hB (b i)
  have h7 := hp (b i)
  rw [h4, h5] at h6
  rw [h4] at h7
  rcases h7.eq_or_lt with h8 | h8
  · have h9 : ⟪b i, ψ⟫_ℂ = 0 := hψ _ (by rw [h1, ← h8]; simp)
    simp [h9]
  · exact mul_le_mul_of_nonneg_right (by nlinarith : γ ≤ l i) (sq_nonneg _)

/-- A gap passes from a positive operator `B` to a positive operator `B' ≥ g B` whose kernel contains the
kernel of `B`. -/
theorem gap_transfer [FiniteDimensional ℂ F] {B B' : F →L[ℂ] F}
    (hs : ∀ φ ψ, ⟪B φ, ψ⟫_ℂ = ⟪φ, B ψ⟫_ℂ) (hp : ∀ ψ, 0 ≤ (⟪ψ, B ψ⟫_ℂ).re)
    (hs' : ∀ φ ψ, ⟪B' φ, ψ⟫_ℂ = ⟪φ, B' ψ⟫_ℂ) (hker : ∀ ψ, B ψ = 0 → B' ψ = 0) {g γ : ℝ}
    (hg : 0 ≤ g) (hγ : 0 ≤ γ) (hle : ∀ ψ, g * (⟪ψ, B ψ⟫_ℂ).re ≤ (⟪ψ, B' ψ⟫_ℂ).re)
    (hB : ∀ ψ, γ * (⟪ψ, B ψ⟫_ℂ).re ≤ ‖B ψ‖ ^ 2) (ψ : F) :
    g * γ * (⟪ψ, B' ψ⟫_ℂ).re ≤ ‖B' ψ‖ ^ 2 := by
  obtain ⟨ψ₀, h₀, ψ₁, h₁, rfl⟩ :=
    (LinearMap.ker (B' : F →ₗ[ℂ] F)).exists_add_mem_mem_orthogonal ψ
  have h0 : B' ψ₀ = 0 := h₀
  have h1 : ∀ φ, B' φ = 0 → ⟪φ, ψ₁⟫_ℂ = 0 := fun φ hφ =>
    (Submodule.mem_orthogonal _ _).1 h₁ φ hφ
  have h2 : ⟪ψ₀ + ψ₁, B' (ψ₀ + ψ₁)⟫_ℂ = ⟪ψ₁, B' ψ₁⟫_ℂ := by
    rw [map_add, h0, zero_add, inner_add_left, ← hs', h0, inner_zero_left, zero_add]
  have h3 := coercive_of_gap hs hp hB fun φ hφ => h1 φ (hker φ hφ)
  have h4 : g * γ * ‖ψ₁‖ ^ 2 ≤ (⟪ψ₁, B' ψ₁⟫_ℂ).re := by
    refine le_trans ?_ (hle ψ₁)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 hg
  have h5 : (⟪ψ₁, B' ψ₁⟫_ℂ).re ≤ ‖ψ₁‖ * ‖B' ψ₁‖ :=
    (re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [h2, map_add, h0, zero_add]
  have hc : 0 ≤ g * γ := mul_nonneg hg hγ
  rcases (norm_nonneg ψ₁).eq_or_lt with h6 | h6
  · have h7 : (⟪ψ₁, B' ψ₁⟫_ℂ).re ≤ 0 := by rwa [← h6, zero_mul] at h5
    exact (mul_nonpos_of_nonneg_of_nonpos hc h7).trans (sq_nonneg _)
  · have h7 : g * γ * ‖ψ₁‖ ≤ ‖B' ψ₁‖ := by
      refine le_of_mul_le_mul_right ?_ h6
      calc g * γ * ‖ψ₁‖ * ‖ψ₁‖ = g * γ * ‖ψ₁‖ ^ 2 := by ring
        _ ≤ ‖ψ₁‖ * ‖B' ψ₁‖ := h4.trans h5
        _ = _ := mul_comm _ _
    calc g * γ * (⟪ψ₁, B' ψ₁⟫_ℂ).re ≤ g * γ * (‖ψ₁‖ * ‖B' ψ₁‖) := mul_le_mul_of_nonneg_left h5 hc
      _ = g * γ * ‖ψ₁‖ * ‖B' ψ₁‖ := by ring
      _ ≤ ‖B' ψ₁‖ * ‖B' ψ₁‖ := mul_le_mul_of_nonneg_right h7 (norm_nonneg _)
      _ = _ := (sq _).symm

variable [CompleteSpace F]

/-- The form of a sum of squares. -/
theorem inner_sum_sq {κ : Type} [Fintype κ] (B : κ → F →L[ℂ] F) (φ ψ : F) :
    ⟪φ, (∑ i, ContinuousLinearMap.adjoint (B i) * B i) ψ⟫_ℂ = ∑ i, ⟪B i φ, B i ψ⟫_ℂ := by
  rw [sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]

theorem symm_sum_sq {κ : Type} [Fintype κ] (B : κ → F →L[ℂ] F) (φ ψ : F) :
    ⟪(∑ i, ContinuousLinearMap.adjoint (B i) * B i) φ, ψ⟫_ℂ =
      ⟪φ, (∑ i, ContinuousLinearMap.adjoint (B i) * B i) ψ⟫_ℂ := by
  rw [← inner_conj_symm, inner_sum_sq, inner_sum_sq, map_sum]
  exact Finset.sum_congr rfl fun i _ => inner_conj_symm _ _

theorem re_sum_sq {κ : Type} [Fintype κ] (B : κ → F →L[ℂ] F) (ψ : F) :
    (⟪ψ, (∑ i, ContinuousLinearMap.adjoint (B i) * B i) ψ⟫_ℂ).re = ∑ i, ‖B i ψ‖ ^ 2 := by
  rw [inner_sum_sq, re_sum]
  exact Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq (𝕜 := ℂ) (B i ψ)

/-- A sum of squares with vanishing expectation annihilates the vector. -/
theorem zero_of_re_sum_sq {κ : Type} [Fintype κ] {B : κ → F →L[ℂ] F} {ψ : F}
    (h : (⟪ψ, (∑ i, ContinuousLinearMap.adjoint (B i) * B i) ψ⟫_ℂ).re ≤ 0) (i : κ) : B i ψ = 0 := by
  rw [re_sum_sq] at h
  have h1 : ‖B i ψ‖ ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun i => ‖B i ψ‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ i)).trans h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))

variable {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- **Change of the pins.** The number of particles in `W` can be replaced by the occupations of
vectors `w i ∈ W` with a Gram bound. -/
theorem change_pins [FiniteDimensional ℂ F] (C : CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V)
    (W : Submodule ℂ U) {κ : Type} [Fintype κ] (w : κ → U) (hw : ∀ i, w i ∈ W) {g γ : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hγ : 0 ≤ γ)
    (hg : ∀ u ∈ W, g * ‖u‖ ^ 2 ≤ ∑ i, ‖⟪w i, u⟫_ℂ‖ ^ 2)
    (H : ∀ ψ, γ * (⟪ψ, (hamiltonian C T + numberOn C W) ψ⟫_ℂ).re ≤
      ‖(hamiltonian C T + numberOn C W) ψ‖ ^ 2) (ψ : F) :
    g * γ * (⟪ψ, (hamiltonian C T + ∑ i, ContinuousLinearMap.adjoint (C.a (w i)) *
        C.a (w i)) ψ⟫_ℂ).re ≤
      ‖(hamiltonian C T + ∑ i, ContinuousLinearMap.adjoint (C.a (w i)) * C.a (w i)) ψ‖ ^ 2 := by
  have hHs : ∀ φ ψ, ⟪hamiltonian C T φ, ψ⟫_ℂ = ⟪φ, hamiltonian C T ψ⟫_ℂ := symm_sum_sq _
  have hNs : ∀ φ ψ, ⟪numberOn C W φ, ψ⟫_ℂ = ⟪φ, numberOn C W ψ⟫_ℂ := symm_sum_sq _
  have hHp : ∀ ψ, 0 ≤ (⟪ψ, hamiltonian C T ψ⟫_ℂ).re := fun ψ =>
    (Finset.sum_nonneg fun i _ => sq_nonneg _).trans_eq (re_sum_sq _ ψ).symm
  have hNp : ∀ ψ, 0 ≤ (⟪ψ, numberOn C W ψ⟫_ℂ).re := fun ψ =>
    (Finset.sum_nonneg fun i _ => sq_nonneg _).trans_eq (re_sum_sq _ ψ).symm
  have hadd : ∀ (B B' : F →L[ℂ] F) (ψ : F),
      (⟪ψ, (B + B') ψ⟫_ℂ).re = (⟪ψ, B ψ⟫_ℂ).re + (⟪ψ, B' ψ⟫_ℂ).re := fun B B' ψ => by
    rw [add_apply, inner_add_right, add_re]
  refine gap_transfer (B := hamiltonian C T + numberOn C W) ?_ ?_ ?_ ?_ hg0 hγ ?_ H ψ
  · intro φ ψ
    rw [add_apply, add_apply, inner_add_left,
      inner_add_right, hHs, hNs]
  · intro ψ
    rw [hadd]
    exact add_nonneg (hHp ψ) (hNp ψ)
  · intro φ ψ
    rw [add_apply, add_apply, inner_add_left,
      inner_add_right, hHs, symm_sum_sq]
  · intro ψ hψ
    have h1 : (⟪ψ, hamiltonian C T ψ⟫_ℂ).re + (⟪ψ, numberOn C W ψ⟫_ℂ).re = 0 := by
      rw [← hadd, hψ, inner_zero_right, zero_re]
    have h2 : ∀ m, pairAnn C T (stdOrthonormalBasis ℂ V m) ψ = 0 :=
      zero_of_re_sum_sq (by have := hNp ψ; change (⟪ψ, hamiltonian C T ψ⟫_ℂ).re ≤ 0; linarith)
    have h3 : ∀ m, C.a (stdOrthonormalBasis ℂ W m) ψ = 0 :=
      zero_of_re_sum_sq (B := fun m => C.a (stdOrthonormalBasis ℂ W m))
        (by have := hHp ψ; change (⟪ψ, numberOn C W ψ⟫_ℂ).re ≤ 0; linarith)
    have h4 : ∀ u ∈ W, C.a u ψ = 0 := fun u hu => by
      have h5 := congrArg (W.subtype) ((stdOrthonormalBasis ℂ W).sum_repr (⟨u, hu⟩ : W))
      rw [map_sum] at h5
      have h6 : u = ∑ m, (stdOrthonormalBasis ℂ W).repr ⟨u, hu⟩ m •
          ((stdOrthonormalBasis ℂ W m : W) : U) := h5.symm
      rw [h6, map_sum, sum_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [LinearMap.map_smulₛₗ, smul_apply, h3 m, smul_zero]
    have h7 : hamiltonian C T ψ = 0 := by
      rw [hamiltonian, sum_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [mul_apply_eq_comp, h2 m, map_zero]
    rw [add_apply, h7, zero_add, sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_apply_eq_comp, h4 _ (hw i), map_zero]
  · intro ψ
    rw [hadd, hadd, re_sum_sq, mul_add]
    refine add_le_add ?_ (numberOn_le_sum C W w hw hg ψ)
    exact mul_le_of_le_one_left (hHp ψ) hg1

end Operators

section Sections

variable (S : SurfaceModel A)

/-- The component of a section at a point, in the chosen trivialization. -/
def val (p : S.X) : S.U →ₗ[ℂ] ℂ where
  toFun s := (S.toU s).val (S.E.idx p) p
  map_add' s t := by rw [map_add, HolLine.HolSpace.val_add]; rfl
  map_smul' a s := by rw [map_smul, HolLine.HolSpace.val_smul]; rfl

theorem nsq_eq_val (p : S.X) (s : S.U) :
    S.w.nsq (S.toU s).val p = S.w.w (S.E.idx p) p * ‖val S p s‖ ^ 2 := rfl

/-- A holomorphic section vanishes at least to first order exactly where its value is zero. -/
theorem one_le_ordAt_iff (p : S.X) (s : S.U) :
    1 ≤ S.E.ordAt (S.toU s).val p ↔ val S p s = 0 := by
  have hx := S.E.idx_mem p
  have h1 : AnalyticAt ℂ (fun z => (S.toU s).val (S.E.idx p) ((S.E.chart (S.E.idx p)).symm z))
      (S.E.chart (S.E.idx p) p) :=
    ((S.toU s).hol.differentiableOn _).analyticAt
      ((S.E.chart _).open_target.mem_nhds ((S.E.chart _).map_source hx))
  rw [Order.one_le_iff_ne_zero, HolLine.ordAt, h1.analyticOrderAt_ne_zero]
  change (S.toU s).val (S.E.idx p) ((S.E.chart (S.E.idx p)).symm (S.E.chart (S.E.idx p) p)) = 0 ↔ _
  rw [(S.E.chart _).left_inv hx]
  rfl

theorem mem_vanish_iff (D : S.X →₀ ℕ) (s : S.U) :
    s ∈ S.vanish D ↔ ∀ q, (D q : ℕ∞) ≤ S.E.ordAt (S.toU s).val q := Iff.rfl

theorem mem_vanish_single_iff (p : S.X) (s : S.U) :
    s ∈ S.vanish (Finsupp.single p 1) ↔ val S p s = 0 := by
  classical
  rw [mem_vanish_iff, ← one_le_ordAt_iff]
  refine ⟨fun h => by simpa using h p, fun h q => ?_⟩
  by_cases hq : p = q
  · subst hq
    simpa using h
  · simp [hq]

variable {S}

/-- The kernel of the normalized evaluation consists of the sections that vanish at the point. -/
theorem val_eq_zero_of_inner {p : S.X} {e v : S.U} (he : S.IsEval p e) (hv : ⟪e, v⟫_ℂ = 0) :
    val S p v = 0 := by
  by_contra h
  have h1 : e - (val S p e / val S p v) • v ∈ S.vanish (Finsupp.single p 1) := by
    rw [mem_vanish_single_iff, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h, sub_self]
  have h2 := he.2 _ h1
  rw [inner_sub_right, inner_smul_right, hv, mul_zero, sub_zero, inner_self_eq_norm_sq_to_K,
    he.1] at h2
  simp at h2

/-- The value of a section is its product with the normalized evaluation. -/
theorem val_eq_inner_mul {p : S.X} {e : S.U} (he : S.IsEval p e) (f : S.U) :
    val S p f = ⟪e, f⟫_ℂ * val S p e := by
  have h1 : ⟪e, f - ⟪e, f⟫_ℂ • e⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he.1]
    simp
  have h2 := val_eq_zero_of_inner he h1
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
  exact h2

/-- A section that vanishes at different points `p i` vanishes on the divisor `∑ p i`. -/
theorem mem_vanish_sum {k : ℕ} {p : Fin k → S.X} (hp : Function.Injective p) {v : S.U}
    (hv : ∀ i, val S (p i) v = 0) : v ∈ S.vanish (∑ i, Finsupp.single (p i) 1) := by
  classical
  rw [mem_vanish_iff]
  intro q
  have h1 : (∑ i, Finsupp.single (p i) 1 : S.X →₀ ℕ) q = ∑ i, if p i = q then 1 else 0 := by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => Finsupp.single_apply
  by_cases hq : ∃ i, p i = q
  · obtain ⟨i, rfl⟩ := hq
    have h2 : (∑ j, if p j = p i then 1 else 0) = 1 := by
      simp [hp.eq_iff]
    rw [h1, h2]
    exact (one_le_ordAt_iff S (p i) v).2 (hv i)
  · push Not at hq
    rw [h1, Finset.sum_eq_zero fun i _ => ite_eq_right (hq i)]
    simp

/-- Conversely, sections that vanish on a divisor vanish at its points. -/
theorem val_eq_zero_of_mem {D : S.X →₀ ℕ} {v : S.U} (hv : v ∈ S.vanish D) {q : S.X}
    (hq : 1 ≤ D q) : val S q v = 0 := by
  rw [← one_le_ordAt_iff]
  exact le_trans (by exact_mod_cast hq) ((mem_vanish_iff S D v).1 hv q)

/-- **The Gram bound.** If for every `i` there is a section `f i` that vanishes at the other points and
has a substantial product with the normalized evaluation at `p i`, then the evaluations control the
complement of the sections that vanish at all points. -/
theorem gram_bound {k : ℕ} {p : Fin k → S.X} (hp : Function.Injective p) {e : Fin k → S.U}
    (he : ∀ i, S.IsEval (p i) (e i)) {f : Fin k → S.U}
    (hf : ∀ i j, j ≠ i → val S (p j) (f i) = 0) (hf0 : ∀ i, ⟪e i, f i⟫_ℂ ≠ 0) {M : ℝ}
    (hfM : ∀ i, ‖f i‖ ^ 2 ≤ M * ‖⟪e i, f i⟫_ℂ‖ ^ 2) {u : S.U}
    (hu : u ∈ (S.vanish (∑ i, Finsupp.single (p i) 1))ᗮ) :
    ‖u‖ ^ 2 ≤ k * M * ∑ i, ‖⟪e i, u⟫_ℂ‖ ^ 2 := by
  classical
  set b : Fin k → ℂ := fun i => ⟪e i, u⟫_ℂ / ⟪e i, f i⟫_ℂ with hb
  have h1 : u - ∑ i, b i • f i ∈ S.vanish (∑ i, Finsupp.single (p i) 1) := by
    refine mem_vanish_sum hp fun j => ?_
    rw [map_sub, map_sum, Finset.sum_eq_single j]
    · rw [map_smul, smul_eq_mul, val_eq_inner_mul (he j) u, val_eq_inner_mul (he j) (f j), hb,
        ← mul_assoc, div_mul_cancel₀ _ (hf0 j), sub_self]
    · intro i _ hij
      rw [map_smul, hf i j (Ne.symm hij), smul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  have h2 : ⟪u - ∑ i, b i • f i, u⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 hu _ h1
  have h3 : ‖u‖ ^ 2 ≤ ‖∑ i, b i • f i‖ * ‖u‖ := by
    rw [inner_sub_left, sub_eq_zero] at h2
    calc ‖u‖ ^ 2 = ‖⟪u, u⟫_ℂ‖ := by
          rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
      _ = ‖⟪∑ i, b i • f i, u⟫_ℂ‖ := by rw [h2]
      _ ≤ _ := norm_inner_le_norm _ _
  have h4 : ‖u‖ ≤ ‖∑ i, b i • f i‖ := by
    rcases (norm_nonneg u).eq_or_lt with h | h
    · rw [← h]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right (by rwa [← sq]) h
  have h5 : ∀ i, ‖b i • f i‖ ^ 2 ≤ M * ‖⟪e i, u⟫_ℂ‖ ^ 2 := fun i => by
    have h6 : 0 < ‖⟪e i, f i⟫_ℂ‖ ^ 2 := by
      have := norm_pos_iff.2 (hf0 i)
      positivity
    rw [norm_smul, mul_pow, hb]
    simp only [norm_div, div_pow]
    rw [div_mul_eq_mul_div, div_le_iff₀ h6]
    calc ‖⟪e i, u⟫_ℂ‖ ^ 2 * ‖f i‖ ^ 2 ≤ ‖⟪e i, u⟫_ℂ‖ ^ 2 * (M * ‖⟪e i, f i⟫_ℂ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hfM i) (sq_nonneg _)
      _ = _ := by ring
  calc ‖u‖ ^ 2 ≤ ‖∑ i, b i • f i‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    _ ≤ (∑ i, ‖b i • f i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ k * ∑ i, ‖b i • f i‖ ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
          (f := fun i => ‖b i • f i‖)
    _ ≤ k * ∑ i, M * ‖⟪e i, u⟫_ℂ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h5 i) (Nat.cast_nonneg k)
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

/-- The squared norm of a section as an integral. -/
theorem norm_sq_eq (s : S.U) : ‖s‖ ^ 2 =
    ∫ x, S.w.nsq (S.toU s).val x ∂(ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area) := by
  have h1 : ‖s‖ ^ 2 = (⟪s, s⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) s).symm
  rw [h1, S.innerU s s]
  simp only [S.w.ip_self]
  rw [integral_complex_ofReal, ofReal_re]

end Sections

/-- **Sections concentrated at a point**: at every point there is a section whose squared length is at
least half of its squared norm. -/
theorem exists_peak_model (F2 : DbarL2Estimate) (A : ℝ) : ∃ L₀ δ₀ : ℝ, 1 ≤ L₀ ∧ 0 < δ₀ ∧
    ∀ S : SurfaceModel A, L₀ ≤ S.L → S.Near δ₀ → ∀ x : S.X, ∃ s : S.U,
      0 < S.w.nsq (S.toU s).val x ∧ ‖s‖ ^ 2 ≤ 2 * S.w.nsq (S.toU s).val x := by
  obtain ⟨R₀, δ₁, L₁, δ₂, hR₀, hδ₁, hL₁, hδ₂, Hk⟩ :=
    ker_limit F2 A 0 (R₁ := 1) (ε := 1 / 2) one_pos (by norm_num)
  obtain ⟨κ, -, Hf⟩ := exists_physFrame_sup A
  have hR : 1 ≤ R₀ := hR₀
  set δ : ℝ := min δ₁ (1 / 2) with hδdef
  have hδ : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨L₂, δ₃, hL₂, hδ₃, Hf⟩ := Hf (R := R₀) (δ := δ) (by linarith) (lt_min hδ₁ (by norm_num))
  refine ⟨max L₁ L₂, min δ₂ δ₃, hL₁.trans (le_max_left _ _), lt_min hδ₂ hδ₃, fun S hL hS x => ?_⟩
  have HP := Hf S.X S.h S.area S.isArea S.geom S.L S.L_pos ((le_max_right _ _).trans hL) S.E S.w
    (S.near_mono (min_le_right _ _) hS)
  obtain ⟨D⟩ := exists_jetData S hR fun o => ⟨(HP o).choose⟩
  let P := (HP x).choose
  obtain ⟨gauge, rot, hg, -, hker⟩ := Hk S ((le_max_left _ _).trans hL)
    (S.near_mono (min_le_left _ _) hS) R₀ δ hR hδ le_rfl (min_le_left _ _) D x P
  have h1 := (hker 0 0 (by simp) (by simp) 0 le_rfl).1
  have hpt : P.pt 0 = x := by
    change P.c.symm (P.c x + 0 / P.lam) = x
    rw [zero_div, add_zero, P.c.left_inv P.mem]
  have hpl : LaughlinGap.planarU 0 0 0 = 1 := by simp [LaughlinGap.planarU]
  rw [hpt, hpl, pow_zero, mul_one, mul_one, conj_mul', hg 0] at h1
  set u : S.U := D.u hR 0 x with hu
  have h2 : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h3 : (1 : ℝ) / 2 ≤ ‖u‖ ^ 2 := by
    have h4 : ((‖u‖ ^ 2 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) ^ 2 = ((‖u‖ ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [h2, h4, norm_real, Real.norm_eq_abs, abs_le] at h1
    linarith [h1.1]
  have h5 : S.w.nsq (S.toU u).val x = ‖u‖ ^ 2 * ‖u‖ ^ 2 := by
    have h6 := D.inner_u_mul hR u u x
    rw [← hu, h2, S.w.ip_self] at h6
    exact_mod_cast h6.symm
  refine ⟨u, ?_, ?_⟩
  · rw [h5]
    have : 0 < ‖u‖ ^ 2 := by linarith
    positivity
  · rw [h5]
    nlinarith

/-- The same for the holomorphic sections of a line, without a choice of the Hilbert space. -/
theorem exists_peak (F2 : DbarL2Estimate) (A : ℝ) : ∃ L₀ δ₀ : ℝ, 1 ≤ L₀ ∧ 0 < δ₀ ∧
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
      (h : SurfMetric X) (μ : Measure X) (_ : h.IsArea μ) (_ : BoundedGeom A h μ)
      (L : ℝ) (hL : 0 < L ^ 2), L₀ ≤ L → ∀ (E : HolLine X) (w : E.HermWeight),
        w.CurvIn (h.scale (L ^ 2) hL) (1 - δ₀) (1 + δ₀) → ∀ x : X, ∃ s : HolLine.HolSpace E,
          0 < w.nsq s.val x ∧
          ∫ y, w.nsq s.val y ∂(ENNReal.ofReal (L ^ 2 / (2 * Real.pi)) • μ) ≤
            2 * w.nsq s.val x := by
  obtain ⟨L₀, δ₀, hL₀, hδ₀, H⟩ := exists_peak_model F2 A
  refine ⟨L₀, δ₀, hL₀, hδ₀, ?_⟩
  intro X _ _ _ _ _ _ _ _ h μ hμ g L hL hLL E w hw x
  obtain ⟨s, h1, h2⟩ := H (SurfaceModel.ofLine hμ g L hL (hL₀.trans hLL) E w hw) hLL hw x
  rw [norm_sq_eq] at h2
  exact ⟨s, h1, h2⟩

end SeparatedPins

open SeparatedPins in
/-- **The gap with separated pins**: `k` points at pairwise distance at least `s` in physical units,
with the sum of the occupations of the normalized evaluations. -/
theorem separated_pins_gap (F2 : DbarL2Estimate) (A : ℝ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ γ L₀ δ₀ : ℝ, 0 < γ ∧ 1 ≤ L₀ ∧ 0 < δ₀ ∧
    ∀ S : SurfaceModel A, L₀ ≤ S.L → S.Near δ₀ → ∀ (p : Fin k → S.X) (e : Fin k → S.U),
      (∀ i j, i ≠ j → s ≤ S.geom.dist S.L (p i) (p j)) → (∀ i, S.IsEval (p i) (e i)) →
      ∀ ψ : FockSpace S.U,
        γ * (⟪ψ, (S.fockH + ∑ i, ContinuousLinearMap.adjoint ((fockCAR S.U).a (e i)) *
            (fockCAR S.U).a (e i)) ψ⟫_ℂ).re ≤
          ‖(S.fockH + ∑ i, ContinuousLinearMap.adjoint ((fockCAR S.U).a (e i)) *
            (fockCAR S.U).a (e i)) ψ‖ ^ 2 := by
  classical
  obtain ⟨Ce, L₁, hCe, hL₁, He⟩ := nsq_le_norm A
  obtain ⟨L₂, δ₂, hL₂, hδ₂, Hp⟩ := exists_peak F2 A
  obtain ⟨γ, L₃, δ₃, hγ, hL₃, hδ₃, Hg⟩ := pins_gap F2 A k
  obtain ⟨Cr, hCr, Hr⟩ := exists_reduced A (k - 1)
  -- the radius of the smoothing discs
  set R : ℝ := 1 + 2 * Cr / δ₂ with hRdef
  have hCr0 : 0 < Cr := one_pos.trans_le hCr
  have hR1 : 1 ≤ R := by rw [hRdef]; linarith [show 0 < 2 * Cr / δ₂ by positivity]
  have hRC : Cr / R ^ 2 ≤ δ₂ / 2 := by
    have h1 : 2 * Cr / δ₂ ≤ R ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hδ₂] at h1
    linarith
  obtain ⟨L₄, hL₄, Hr⟩ := Hr R hR1
  obtain ⟨c, hc, Hr⟩ := Hr s hs
  -- the Gram constant
  set M : ℝ := 2 * Ce ^ 2 / c with hMdef
  have hM : 0 < M := by positivity
  set g : ℝ := min 1 (1 / ((k + 1) * M)) with hgdef
  have hg0 : 0 < g := lt_min one_pos (by positivity)
  refine ⟨g * γ, max (max L₁ L₂) (max L₃ L₄), min (min (1 / 2) (δ₂ / 2)) δ₃, mul_pos hg0 hγ,
    hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
    lt_min (lt_min (by norm_num) (by positivity)) hδ₃, ?_⟩
  intro S hL hS p e hsep heval ψ
  simp only [max_le_iff] at hL
  obtain ⟨⟨hLa, hLb⟩, hLc, hLd⟩ := hL
  have hSa : S.Near (1 / 2) := S.near_mono ((min_le_left _ _).trans (min_le_left _ _)) hS
  have hSb : S.Near (δ₂ / 2) := S.near_mono ((min_le_left _ _).trans (min_le_right _ _)) hS
  have hSc : S.Near δ₃ := S.near_mono (min_le_right _ _) hS
  have hinj : Function.Injective p := fun i j hij => by
    by_contra h
    have h1 := hsep i j h
    rw [hij, S.geom.dist_self] at h1
    linarith
  have hdeg : (∑ i, Finsupp.single (p i) 1 : S.X →₀ ℕ).degree = k := by
    rw [map_sum]
    simp
  -- the sections that vanish at all points but one
  have hf : ∀ i, ∃ f : S.U, (∀ j, j ≠ i → val S (p j) f = 0) ∧ ⟪e i, f⟫_ℂ ≠ 0 ∧
      ‖f‖ ^ 2 ≤ M * ‖⟪e i, f⟫_ℂ‖ ^ 2 := by
    intro i
    set D : S.X →₀ ℕ := ∑ j ∈ Finset.univ.erase i, Finsupp.single (p j) 1 with hD
    have hDdeg : D.degree = k - 1 := by
      rw [hD, map_sum]
      simp
    have hDsupp : ∀ q ∈ D.support, s ≤ S.geom.dist S.L q (p i) := by
      intro q hq
      rw [Finsupp.mem_support_iff, hD, Finsupp.finsetSum_apply] at hq
      obtain ⟨j, hj, hjq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
      have h1 : p j = q := by
        by_contra h
        exact hjq (Finsupp.single_eq_of_ne (Ne.symm h))
      rw [← h1]
      exact hsep j i (Finset.ne_of_mem_erase hj)
    have hDp : ∀ j, j ≠ i → 1 ≤ D (p j) := by
      intro j hj
      rw [hD, Finsupp.finsetSum_apply]
      refine le_trans ?_ (Finset.single_le_sum (f := fun l => (Finsupp.single (p l) 1 : S.X →₀ ℕ) (p j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩))
      simp
    obtain ⟨Q, hQw, -, hQc⟩ := Hr S.X S.h S.area S.isArea S.geom S.L S.L_pos hLd S.E S.w _ _ hSb D hDdeg
    have hQw' : Q.w'.CurvIn (S.h.scale (S.L ^ 2) S.L_pos) (1 - δ₂) (1 + δ₂) :=
      HolLine.JetLimit.curvIn_mono (by linarith) (by linarith) hQw
    obtain ⟨t, ht0, ht⟩ := Hp S.X S.h S.area S.isArea S.geom S.L S.L_pos hLb Q.E' Q.w' hQw' (p i)
    have hwt : c ≤ Q.wt (p i) := hQc (p i) hDsupp
    set f : S.U := S.toU.symm (Q.j t) with hfdef
    have hfj : S.toU f = Q.j t := S.toU.apply_symm_apply _
    have hfD : f ∈ S.vanish D := by
      change S.toU f ∈ S.E.vanish D
      rw [hfj, ← Q.j_range]
      exact LinearMap.mem_range_self _ _
    have hfn : S.w.nsq (S.toU f).val (p i) = Q.wt (p i) * Q.w'.nsq t.val (p i) := by
      rw [hfj]; exact Q.j_nsq t (p i)
    have hpos : 0 < S.w.nsq (S.toU f).val (p i) := by
      rw [hfn]; exact mul_pos (hc.trans_le hwt) ht0
    have hnorm : ‖f‖ ^ 2 ≤ 2 * Q.w'.nsq t.val (p i) := by
      refine le_trans ?_ ht
      have := JetData.isFiniteMeasure_area S (S.L ^ 2 / (2 * Real.pi))
      rw [norm_sq_eq]
      refine integral_mono (HolLine.integrable_nsq S.w _ (S.toU f).hol.1)
        (HolLine.integrable_nsq Q.w' _ t.hol.1) fun x => ?_
      change S.w.nsq (S.toU f).val x ≤ Q.w'.nsq t.val x
      rw [hfj, Q.j_nsq]
      exact mul_le_of_le_one_left (Q.w'.nsq_nonneg _ _) (Q.wt_le_one x)
    have hval : S.w.nsq (S.toU f).val (p i) =
        ‖⟪e i, f⟫_ℂ‖ ^ 2 * S.w.nsq (S.toU (e i)).val (p i) := by
      rw [nsq_eq_val, nsq_eq_val, val_eq_inner_mul (heval i) f, norm_mul]
      ring
    have hev : S.w.nsq (S.toU (e i)).val (p i) ≤ Ce ^ 2 := by
      have h1 := (He S hLa hSa).1 (e i) (p i)
      rwa [(heval i).1, mul_one] at h1
    refine ⟨f, fun j hj => val_eq_zero_of_mem hfD (hDp j hj), fun h => ?_, ?_⟩
    · rw [hval, h] at hpos
      simp at hpos
    · have h1 : c * Q.w'.nsq t.val (p i) ≤ ‖⟪e i, f⟫_ℂ‖ ^ 2 * Ce ^ 2 := by
        calc c * Q.w'.nsq t.val (p i) ≤ Q.wt (p i) * Q.w'.nsq t.val (p i) :=
              mul_le_mul_of_nonneg_right hwt ht0.le
          _ = ‖⟪e i, f⟫_ℂ‖ ^ 2 * S.w.nsq (S.toU (e i)).val (p i) := by rw [← hfn, hval]
          _ ≤ _ := mul_le_mul_of_nonneg_left hev (sq_nonneg _)
      refine hnorm.trans ?_
      rw [hMdef, div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
  choose f hf1 hf2 hf3 using hf
  refine change_pins (fockCAR S.U) S.T (S.vanish (∑ i, Finsupp.single (p i) 1))ᗮ e ?_ hg0.le
    (min_le_left _ _) hγ.le ?_ (Hg S hLc hSc _ hdeg) ψ
  · intro i
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [← inner_conj_symm, (heval i).2 v, map_zero]
    rw [mem_vanish_single_iff]
    refine val_eq_zero_of_mem hv ?_
    rw [Finsupp.finsetSum_apply]
    refine le_trans ?_ (Finset.single_le_sum (f := fun l => (Finsupp.single (p l) 1 : S.X →₀ ℕ) (p i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    simp
  · intro u hu
    have h1 := gram_bound hinj heval (fun i j hj => hf1 i j hj) hf2 hf3 hu
    set m₀ : ℝ := ∑ i, ‖⟪e i, u⟫_ℂ‖ ^ 2 with hm₁
    have hm₀ : 0 ≤ m₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hk : (0 : ℝ) < (k + 1) * M := by positivity
    calc g * ‖u‖ ^ 2 ≤ 1 / ((k + 1) * M) * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ ≤ 1 / ((k + 1) * M) * (k * M * m₀) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 / ((k + 1) * M) * ((k + 1) * M * m₀) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [mul_nonneg hM.le hm₀]
      _ = m₀ := by field_simp

end LaughlinSurface
