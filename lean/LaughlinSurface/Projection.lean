-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.LocalBound
public import LaughlinDefs

@[expose] public section

/-!
# Holomorphic sections form a finite-dimensional space, and the projection onto them exists

Both facts follow from a bound of the squared length at each point by the squared norm: an
orthonormal family has pointwise square sum at most the constant, so its size is at most the
constant times the area.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

namespace HolLine

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}

namespace HermWeight

variable (w : E.HermWeight)

lemma ip_add_right (s t t' : E.ι → X → ℂ) (x : X) :
    w.ip s (t + t') x = w.ip s t x + w.ip s t' x := by simp only [ip, Pi.add_apply]; ring

lemma ip_add_left (s s' t : E.ι → X → ℂ) (x : X) :
    w.ip (s + s') t x = w.ip s t x + w.ip s' t x := by
  simp only [ip, Pi.add_apply, map_add]; ring

lemma ip_smul_right (a : ℂ) (s t : E.ι → X → ℂ) (x : X) :
    w.ip s (a • t) x = a * w.ip s t x := by
  simp only [ip, Pi.smul_apply, smul_eq_mul]; ring

lemma ip_smul_left (a : ℂ) (s t : E.ι → X → ℂ) (x : X) :
    w.ip (a • s) t x = conj a * w.ip s t x := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, map_mul]; ring

lemma conj_ip (s t : E.ι → X → ℂ) (x : X) : conj (w.ip s t x) = w.ip t s x := by
  simp only [ip, map_mul, conj_ofReal, conj_conj]; ring

end HermWeight

/-- A section whose squared length vanishes everywhere is zero. -/
lemma eq_zero_of_nsq (w : E.HermWeight) {s : E.ι → X → ℂ} (hs : E.IsSection s)
    (h : ∀ x, w.nsq s x ≤ 0) : s = 0 := by
  funext i x
  by_cases hx : x ∈ (E.chart i).source
  · have h1 := h x
    rw [w.nsq_eq hs hx] at h1
    have h2 := w.pos i x hx
    have h3 : ‖s i x‖ ^ 2 ≤ 0 := by
      by_contra hc
      exact absurd h1 (not_le.2 (mul_pos h2 (not_le.1 hc)))
    have h4 : ‖s i x‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
    simpa using h4
  · exact hs.zero i x hx

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

section inner

variable (w : E.HermWeight) (μ : Measure X) [IsFiniteMeasure μ]

lemma integrable_ip {s t : E.ι → X → ℂ} (hs : E.IsSection s) (ht : E.IsSection t) :
    Integrable (w.ip s t) μ :=
  (w.continuous_ip hs ht).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integrable_nsq {s : E.ι → X → ℂ} (hs : E.IsSection s) : Integrable (w.nsq s) μ :=
  (w.continuous_nsq hs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma HolSpace.hol (s : HolSpace E) : E.IsHol s.val := Subtype.property (p := (· ∈ E.holSections)) s

lemma HolSpace.val_add (s t : HolSpace E) : (s + t).val = s.val + t.val := rfl
lemma HolSpace.val_smul (a : ℂ) (s : HolSpace E) : (a • s).val = a • s.val := rfl
lemma HolSpace.ext {s t : HolSpace E} (h : s.val = t.val) : s = t := Subtype.ext h
lemma HolSpace.val_zero : (0 : HolSpace E).val = 0 := rfl

lemma HolSpace.val_sum {κ : Type*} (S : Finset κ) (f : κ → HolSpace E) :
    (∑ k ∈ S, f k).val = ∑ k ∈ S, (f k).val := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [HolSpace.val_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, HolSpace.val_add, ih]

/-- The `L²` product on holomorphic sections. -/
def holCore (C : ℝ)
    (hC : ∀ s : HolSpace E, ∀ x, w.nsq s.val x ≤ C * ∫ y, w.nsq s.val y ∂μ) :
    InnerProductSpace.Core ℂ (HolSpace E) where
  inner s t := ∫ x, w.ip s.val t.val x ∂μ
  conj_inner_symm s t := by
    rw [← integral_conj]; simp only [w.conj_ip]
  re_inner_nonneg s := by
    simp only [w.ip_self]
    rw [integral_complex_ofReal]
    change 0 ≤ ((∫ x, w.nsq s.val x ∂μ : ℝ) : ℂ).re
    rw [ofReal_re]
    exact integral_nonneg fun x => w.nsq_nonneg _ x
  add_left s t u := by
    simp only [HolSpace.val_add, w.ip_add_left]
    exact integral_add (integrable_ip w μ s.hol.1 u.hol.1) (integrable_ip w μ t.hol.1 u.hol.1)
  smul_left s t a := by
    simp only [HolSpace.val_smul, w.ip_smul_left]
    exact integral_const_mul _ _
  definite s hs := by
    simp only [w.ip_self] at hs
    rw [integral_complex_ofReal] at hs
    have h0 : ∫ y, w.nsq s.val y ∂μ = 0 := by exact_mod_cast hs
    refine HolSpace.ext (eq_zero_of_nsq w s.hol.1 fun x => ?_)
    have := hC s x
    rwa [h0, mul_zero] at this

end inner

variable (w : E.HermWeight) (μ : Measure X) [IsFiniteMeasure μ]

/-- The space of holomorphic sections is finite-dimensional, given the pointwise bound. -/
theorem finiteDimensional_holSpace {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s : HolSpace E, ∀ x, w.nsq s.val x ≤ C * ∫ y, w.nsq s.val y ∂μ) :
    Module.Finite ℂ (HolSpace E) := by
  letI core := holCore w μ C hC
  letI : NormedAddCommGroup (HolSpace E) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ (HolSpace E) := InnerProductSpace.ofCore core.toCore
  have hinner (s t : HolSpace E) : inner ℂ s t = ∫ x, w.ip s.val t.val x ∂μ := rfl
  have hnorm (s : HolSpace E) : ((‖s‖ ^ 2 : ℝ) : ℂ) = ((∫ x, w.nsq s.val x ∂μ : ℝ) : ℂ) := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) s
    rw [hinner] at h1
    simp only [w.ip_self] at h1
    rw [integral_complex_ofReal] at h1
    push_cast
    exact h1.symm
  have hnorm' (s : HolSpace E) : ‖s‖ ^ 2 = ∫ x, w.nsq s.val x ∂μ := Complex.ofReal_injective (hnorm s)
  -- an orthonormal family is small
  have hsmall {n : ℕ} (v : Fin n → HolSpace E) (hv : Orthonormal ℂ v) :
      (n : ℝ) ≤ C * μ.real univ := by
    have hpt (x : X) : ∑ k, w.nsq (v k).val x ≤ C := by
      set i := E.idx x
      set S : ℝ := ∑ k, ‖(v k).val i x‖ ^ 2 with hS
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
      let a : Fin n → ℂ := fun k => conj ((v k).val i x)
      set s : HolSpace E := ∑ k, a k • v k with hs
      have h1 : s.val i x = (S : ℂ) := by
        rw [hs, HolSpace.val_sum, Finset.sum_apply, Finset.sum_apply, hS]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [HolSpace.val_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
        exact conj_mul' _
      have h2 : ‖s‖ ^ 2 = S := by
        have h3 : inner ℂ s s = (S : ℂ) := by
          rw [hs, hv.inner_sum a a Finset.univ, hS]
          push_cast
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [a, conj_conj]
          exact mul_conj' _
        have h4 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) s
        rw [h3] at h4
        refine Complex.ofReal_injective ?_
        push_cast
        exact h4.symm
      have h5 := hC s x
      rw [← hnorm' s, h2] at h5
      have h6 : w.nsq s.val x = w.w i x * S ^ 2 := by
        change w.w i x * ‖s.val i x‖ ^ 2 = _
        rw [h1, norm_real, Real.norm_eq_abs, sq_abs]
      rw [h6] at h5
      have h7 : ∑ k, w.nsq (v k).val x = w.w i x * S := by
        rw [hS, Finset.mul_sum]; rfl
      rw [h7]
      rcases hS0.eq_or_lt with h8 | h8
      · rw [← h8, mul_zero]; exact hC0
      · have : w.w i x * S * S ≤ C * S := by nlinarith
        exact le_of_mul_le_mul_right this h8
    have h9 : ∑ k, ∫ x, w.nsq (v k).val x ∂μ = n := by
      have : ∀ k, ∫ x, w.nsq (v k).val x ∂μ = 1 := fun k => by
        rw [← hnorm', hv.1 k, one_pow]
      simp [this]
    rw [← h9, ← integral_finset_sum _ fun k _ => integrable_nsq w μ (v k).hol.1]
    calc ∫ x, ∑ k, w.nsq (v k).val x ∂μ ≤ ∫ _, C ∂μ :=
          integral_mono (integrable_finset_sum _ fun k _ => integrable_nsq w μ (v k).hol.1)
            (integrable_const C) hpt
      _ = C * μ.real univ := by simp [mul_comm]
  obtain ⟨N, hN⟩ := exists_nat_ge (C * μ.real univ)
  have hrank : Module.rank ℂ (HolSpace E) ≤ N := by
    refine rank_le fun T hT => ?_
    set V := Submodule.span ℂ (T : Set (HolSpace E)) with hV
    have hfin : Module.finrank ℂ V = T.card := finrank_span_finset_eq_card hT
    let b := stdOrthonormalBasis ℂ V
    have hb : Orthonormal ℂ fun k => ((b k : V) : HolSpace E) :=
      b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
    have h1 := hsmall _ hb
    rw [hfin] at h1
    exact_mod_cast h1.trans hN
  exact Module.rank_lt_aleph0_iff.1 (hrank.trans_lt (Cardinal.natCast_lt_aleph0))

/-- The orthogonal projection onto holomorphic sections: every smooth section is the sum of a
holomorphic one and one orthogonal to all holomorphic ones. -/
theorem exists_projection {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s : HolSpace E, ∀ x, w.nsq s.val x ≤ C * ∫ y, w.nsq s.val y ∂μ)
    {g : E.ι → X → ℂ} (hg : E.IsSection g) :
    ∃ b, E.IsHol b ∧ ∀ t, E.IsHol t → ∫ x, w.ip t (g - b) x ∂μ = 0 := by
  have hfin := finiteDimensional_holSpace w μ hC0 hC
  letI core := holCore w μ C hC
  letI : NormedAddCommGroup (HolSpace E) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ (HolSpace E) := InnerProductSpace.ofCore core.toCore
  have hinner (s t : HolSpace E) : inner ℂ s t = ∫ x, w.ip s.val t.val x ∂μ := rfl
  haveI : FiniteDimensional ℂ (HolSpace E) := hfin
  haveI : CompleteSpace (HolSpace E) := FiniteDimensional.complete ℂ _
  let ℓ : HolSpace E →ₗ[ℂ] ℂ :=
    { toFun := fun t => ∫ x, w.ip g t.val x ∂μ
      map_add' := fun s t => by
        simp only [HolSpace.val_add, w.ip_add_right]
        exact integral_add (integrable_ip w μ hg s.hol.1) (integrable_ip w μ hg t.hol.1)
      map_smul' := fun a s => by
        simp only [HolSpace.val_smul, w.ip_smul_right]
        exact integral_const_mul _ _ }
  let b : HolSpace E := (InnerProductSpace.toDual ℂ (HolSpace E)).symm (LinearMap.toContinuousLinearMap ℓ)
  have hb (t : HolSpace E) : ∫ x, w.ip b.val t.val x ∂μ = ∫ x, w.ip g t.val x ∂μ := by
    have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := t)
      (y := LinearMap.toContinuousLinearMap ℓ)
    exact h1
  refine ⟨b.val, b.hol, fun t ht => ?_⟩
  let t' : HolSpace E := ⟨t, ht⟩
  have h1 : ∫ x, w.ip b.val t x ∂μ = ∫ x, w.ip g t x ∂μ := hb t'
  have h2 : ∀ x, w.ip t (g - b.val) x = conj (w.ip g t x) - conj (w.ip b.val t x) := fun x => by
    rw [w.conj_ip, w.conj_ip]; simp only [HermWeight.ip, Pi.sub_apply]; ring
  simp only [h2]
  have i1 := integrable_ip w μ hg ht.1
  have i2 := integrable_ip w μ b.hol.1 ht.1
  have j1 : Integrable (fun x => conj (w.ip g t x)) μ :=
    (LinearIsometryEquiv.integrable_comp_iff conjLIE).2 i1
  have j2 : Integrable (fun x => conj (w.ip b.val t x)) μ :=
    (LinearIsometryEquiv.integrable_comp_iff conjLIE).2 i2
  rw [integral_sub j1 j2, integral_conj, integral_conj, h1, sub_self]

end HolLine

end LaughlinSurface
