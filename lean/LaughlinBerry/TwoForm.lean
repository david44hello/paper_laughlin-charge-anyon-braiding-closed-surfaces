-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Geometry
public import LaughlinBerry.Fock
public import LaughlinDefs

@[expose] public section

/-!
# Two-forms with integral zero

On a compact connected surface a two-form with integral zero is exact, and an exact two-form is a finite sum
of products `df ∧ dh`. We need this for the forms `b ∧ b'` with closed `b`, `b'`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

namespace TwoForm

/-! ### Primitives with a parameter -/

/-- The primitive in the second variable, from `0`. -/
def prim (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ s in (0 : ℝ)..p.2, w (p.1, s)

section Prim

variable {w : ℝ × ℝ → ℝ} {δ : ℝ}

theorem slice_continuous (hw : ContDiff ℝ ∞ w) (x : ℝ) : Continuous fun s => w (x, s) :=
  hw.continuous.comp (by fun_prop)

theorem prim_hasDerivAt (hw : ContDiff ℝ ∞ w) (x y : ℝ) :
    HasDerivAt (fun t => prim w (x, t)) (w (x, y)) y :=
  intervalIntegral.integral_hasDerivAt_right ((slice_continuous hw x).intervalIntegrable _ _)
    ((slice_continuous hw x).stronglyMeasurableAtFilter _ _) (slice_continuous hw x).continuousAt

theorem prim_eq_zero (h0 : ∀ x s, s ≤ δ → w (x, s) = 0) (hδ : 0 ≤ δ) {x y : ℝ} (hy : y ≤ δ) :
    prim w (x, y) = 0 := by
  unfold prim
  refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun s hs => h0 _ _ ?_)
  rcases Set.mem_uIoc.1 hs with h | h
  · exact h.2.trans hy
  · exact h.2.trans hδ

theorem prim_eq_integral (h0 : ∀ x s, s ≤ 0 → w (x, s) = 0) {b : ℝ} (hb : 0 ≤ b)
    (h1 : ∀ x s, b < s → w (x, s) = 0) {x y : ℝ} (hy : b ≤ y) :
    prim w (x, y) = ∫ s, w (x, s) := by
  unfold prim
  rw [intervalIntegral.integral_of_le (hb.trans hy)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
  simp only [mem_Ioc, not_and, not_le] at hs
  rcases le_or_gt s 0 with h | h
  · exact h0 _ _ h
  · exact h1 _ _ (hy.trans_lt (hs h))

/-- The primitive is the convolution with the Heaviside function. -/
theorem prim_eq_conv (h0 : ∀ x s, s ≤ 0 → w (x, s) = 0) (x y : ℝ) :
    prim w (x, y) = ∫ t, (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t * w (x, y - t) := by
  have h2 : ∀ t, (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t * w (x, y - t) =
      (fun s => (Iio y).indicator (fun s => w (x, s)) s) (y - t) := by
    intro t
    by_cases ht : 0 < t
    · simp [Set.indicator, ht]
    · simp [Set.indicator, ht]
  simp_rw [h2]
  rw [integral_sub_left_eq_self (fun s => (Iio y).indicator (fun s => w (x, s)) s) volume y,
    integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio]
  unfold prim
  rcases le_or_gt 0 y with hy | hy
  · rw [intervalIntegral.integral_of_le hy]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
      (fun s hs => hs.2) fun s hs => h0 _ _ ?_).symm
    by_contra h
    exact hs.2 ⟨not_le.1 h, hs.1⟩
  · rw [intervalIntegral.integral_of_ge hy.le,
      setIntegral_eq_zero_of_forall_eq_zero fun s hs => h0 _ _ hs.2,
      setIntegral_eq_zero_of_forall_eq_zero fun s hs => h0 _ _ ((mem_Iic.1 hs).trans hy.le), neg_zero]

theorem prim_contDiff (hw : ContDiff ℝ ∞ w) (h0 : ∀ x s, s ≤ 0 → w (x, s) = 0) {b : ℝ}
    (h1 : ∀ x s, b < s → w (x, s) = 0) : ContDiff ℝ ∞ (prim w) := by
  have hf : LocallyIntegrable ((Ioi (0 : ℝ)).indicator fun _ => (1 : ℝ)) volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have h := contDiffOn_convolution_right_with_param (𝕜 := ℝ) (n := ⊤) (μ := volume)
    (ContinuousLinearMap.mul ℝ ℝ) (g := fun x s => w (x, s)) (s := (univ : Set ℝ)) (k := Icc 0 b)
    isOpen_univ isCompact_Icc (fun x s _ hs => by
      rw [mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with hs | hs
      · exact h0 _ _ hs.le
      · exact h1 _ _ hs) hf (by
      have : (↿fun x s => w (x, s)) = w := by funext p; rfl
      rw [this]; exact hw.contDiffOn)
  rw [univ_prod_univ, contDiffOn_univ] at h
  have h2 : prim w = fun q : ℝ × ℝ => MeasureTheory.convolution
      ((Ioi (0 : ℝ)).indicator fun _ => (1 : ℝ)) (fun s => w (q.1, s)) (ContinuousLinearMap.mul ℝ ℝ)
      volume q.2 := by
    funext p
    rw [show prim w p = prim w (p.1, p.2) from rfl, prim_eq_conv h0]
    rfl
  rw [h2]
  exact h

end Prim

/-! ### The plane -/

/-- A compact set in the open unit square keeps a distance from the boundary. -/
theorem exists_margin {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ K ⊆ Icc δ (1 - δ) ×ℂ Icc δ (1 - δ) := by
  have hc : ContinuousOn (fun z : ℂ => min (min z.re (1 - z.re)) (min z.im (1 - z.im))) K :=
    (((continuous_re.min (continuous_const.sub continuous_re)).min
      (continuous_im.min (continuous_const.sub continuous_im)))).continuousOn
  obtain ⟨m, hm0, hm⟩ := hK.exists_forall_le' hc (a := 0) fun z hz => by
    have h := hs hz
    rw [mem_reProdIm, mem_Ioo, mem_Ioo] at h
    simp only [lt_min_iff]
    exact ⟨⟨h.1.1, by linarith [h.1.2]⟩, ⟨h.2.1, by linarith [h.2.2]⟩⟩
  refine ⟨min m (1 / 4), lt_min hm0 (by norm_num), min_le_right _ _, fun z hz => ?_⟩
  have h := hm z hz
  simp only [le_min_iff] at h
  have h1 := min_le_left m (1 / 4)
  rw [mem_reProdIm, mem_Icc, mem_Icc]
  exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩

theorem square_isClosed (δ : ℝ) : IsClosed (Icc δ (1 - δ) ×ℂ Icc δ (1 - δ)) :=
  isClosed_Icc.reProdIm isClosed_Icc

theorem square_subset {δ : ℝ} (hδ : 0 < δ) :
    Icc δ (1 - δ) ×ℂ Icc δ (1 - δ) ⊆ Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1 := fun z hz => by
  rw [mem_reProdIm, mem_Icc, mem_Icc] at hz
  rw [mem_reProdIm, mem_Ioo, mem_Ioo]
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩

theorem tsupport_sub {u : ℂ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ z, z ∉ Icc δ (1 - δ) ×ℂ Icc δ (1 - δ) → u z = 0) :
    tsupport u ⊆ Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1 :=
  (closure_minimal (fun z hz => by
    by_contra h'
    exact hz (h z h')) (square_isClosed δ)).trans (square_subset hδ)

/-- The coordinates of the plane. -/
def crd (z : ℂ) : ℝ × ℝ := (z.re, z.im)

theorem crd_contDiff : ContDiff ℝ ∞ crd := reCLM.contDiff.prodMk imCLM.contDiff

theorem fderiv_one_eq {u : ℂ → ℝ} {z : ℂ} (hu : DifferentiableAt ℝ u z) {d : ℝ}
    (h : HasDerivAt (fun t : ℝ => u (t + z.im * I)) d z.re) : fderiv ℝ u z 1 = d := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + z.im * I) 1 z.re :=
    (Complex.ofRealCLM.hasDerivAt (x := z.re)).add_const _
  have h2 : HasFDerivAt u (fderiv ℝ u z) ((z.re : ℂ) + z.im * I) := by
    rw [re_add_im]; exact hu.hasFDerivAt
  exact (h2.comp_hasDerivAt z.re h1).unique h

theorem fderiv_I_eq {u : ℂ → ℝ} {z : ℂ} (hu : DifferentiableAt ℝ u z) {d : ℝ}
    (h : HasDerivAt (fun t : ℝ => u (z.re + t * I)) d z.im) : fderiv ℝ u z I = d := by
  have h1 : HasDerivAt (fun t : ℝ => (z.re : ℂ) + t * I) I z.im := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := z.im)).mul_const I).const_add (z.re : ℂ)
    simpa using this
  have h2 : HasFDerivAt u (fderiv ℝ u z) ((z.re : ℂ) + z.im * I) := by
    rw [re_add_im]; exact hu.hasFDerivAt
  exact (h2.comp_hasDerivAt z.im h1).unique h

/-- The integral over the plane is the iterated integral. -/
theorem integral_iterated {f : ℂ → ℝ} (hf : Integrable f) :
    ∫ z, f z = ∫ x : ℝ, ∫ y : ℝ, f (x + y * I) := by
  have h1 := Complex.volume_preserving_equiv_real_prod.symm
  have h2 : ∫ p : ℝ × ℝ, f (measurableEquivRealProd.symm p) = ∫ z, f z :=
    h1.integral_comp measurableEquivRealProd.symm.measurableEmbedding f
  have h3 : Integrable (fun p : ℝ × ℝ => f (measurableEquivRealProd.symm p)) :=
    (h1.integrable_comp_emb measurableEquivRealProd.symm.measurableEmbedding).2 hf
  rw [← h2, Measure.volume_eq_prod, integral_prod _ h3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  congr 1
  apply Complex.ext <;> simp [measurableEquivRealProd]

end TwoForm

/-- **The Poincaré lemma with compact support in the plane**: a smooth function with compact support in the
open unit square and with integral zero is `∂_x u + ∂_y v` with smooth `u`, `v` supported in the square. -/
theorem compact_poincare {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1) (h0 : ∫ z, f z = 0) :
    ∃ u v : ℂ → ℝ, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ tsupport u ⊆ Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1 ∧
      tsupport v ⊆ Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1 ∧ ∀ z, f z = fderiv ℝ u z 1 + fderiv ℝ v z I := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := TwoForm.exists_margin
    (K := tsupport f) (by
      refine Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport f) (Bornology.IsBounded.subset ?_ hs)
      exact (Metric.isBounded_Ioo 0 1).reProdIm (Metric.isBounded_Ioo 0 1)) hs
  have hf0 : ∀ x y : ℝ, (x < δ ∨ 1 - δ < x ∨ y < δ ∨ 1 - δ < y) → f (x + y * I) = 0 := by
    intro x y h
    refine image_eq_zero_of_notMem_tsupport fun h' => ?_
    have h1 := hδ h'
    rw [mem_reProdIm, mem_Icc, mem_Icc] at h1
    simp at h1
    rcases h with h | h | h | h <;> linarith [h1.1.1, h1.1.2, h1.2.1, h1.2.2]
  have hfc : HasCompactSupport f := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport f) (Bornology.IsBounded.subset ?_ hs)
    exact (Metric.isBounded_Ioo 0 1).reProdIm (Metric.isBounded_Ioo 0 1)
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  -- the function in real coordinates
  set f₂ : ℝ × ℝ → ℝ := fun p => f (p.1 + p.2 * I) with hf₂
  have hf₂s : ContDiff ℝ ∞ f₂ := hf.comp
    ((ofRealCLM.contDiff.comp contDiff_fst).add ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))
  -- the marginal
  set g : ℝ → ℝ := fun x => ∫ y : ℝ, f (x + y * I) with hg
  have hgp : ∀ x, g x = TwoForm.prim f₂ (x, 1) := fun x =>
    (TwoForm.prim_eq_integral (w := f₂) (b := 1 - δ)
      (fun x s h => hf0 x s (Or.inr (Or.inr (Or.inl (by linarith))))) (by linarith)
      (fun x s h => hf0 x s (Or.inr (Or.inr (Or.inr h)))) (by linarith)).symm
  have hgs : ContDiff ℝ ∞ g := by
    have h1 := TwoForm.prim_contDiff (w := f₂) (b := 1 - δ) hf₂s
      (fun x s h => hf0 x s (Or.inr (Or.inr (Or.inl (by linarith)))))
      (fun x s h => hf0 x s (Or.inr (Or.inr (Or.inr h))))
    have h2 : g = fun x => TwoForm.prim f₂ (x, 1) := funext hgp
    rw [h2]
    exact h1.comp (contDiff_id.prodMk contDiff_const)
  have hg0 : ∀ x, (x < δ ∨ 1 - δ < x) → g x = 0 := by
    intro x h
    have h1 : ∀ y : ℝ, f (x + y * I) = 0 := fun y => hf0 x y (by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h))
    simp only [hg, h1, integral_zero]
  have hgi : ∫ x, g x = 0 := by rw [← TwoForm.integral_iterated hfi, h0]
  -- the bump
  let bmp : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  set χ : ℝ → ℝ := bmp.normed volume with hχ
  have hχs : ContDiff ℝ ∞ χ := bmp.contDiff_normed
  have hχi : ∫ y, χ y = 1 := bmp.integral_normed
  have hχ0 : ∀ y, (y < δ ∨ 1 - δ < y) → χ y = 0 := by
    intro y h
    have h1 : y ∉ Function.support χ := by
      rw [hχ, bmp.support_normed_eq, Metric.mem_ball, Real.dist_eq, not_lt]
      change 1 / 4 ≤ _
      rcases h with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    simpa using h1
  -- the first function
  set U : ℝ × ℝ → ℝ := TwoForm.prim fun p => g p.2 with hU
  have hUs : ContDiff ℝ ∞ U := TwoForm.prim_contDiff (b := 1 - δ) (hgs.comp contDiff_snd)
    (fun x s h => hg0 s (Or.inl (by linarith))) (fun x s h => hg0 s (Or.inr h))
  have hU0 : ∀ x, (x < δ ∨ 1 - δ < x) → U (0, x) = 0 := by
    intro x h
    rcases h with h | h
    · exact TwoForm.prim_eq_zero (δ := max x 0)
        (fun _ s hs => hg0 s (Or.inl (hs.trans_lt (max_lt h hδ0)))) (le_max_right _ _) (le_max_left _ _)
    · rw [hU, TwoForm.prim_eq_integral (b := 1 - δ) (fun x s h => hg0 s (Or.inl (by linarith)))
        (by linarith) (fun x s h => hg0 s (Or.inr h)) h.le]
      exact hgi
  have hout : ∀ z : ℂ, z ∉ Icc δ (1 - δ) ×ℂ Icc δ (1 - δ) →
      (z.re < δ ∨ 1 - δ < z.re) ∨ (z.im < δ ∨ 1 - δ < z.im) := by
    intro z hz
    rw [mem_reProdIm, mem_Icc, mem_Icc] at hz
    by_contra h
    simp only [not_or, not_lt] at h
    exact hz h
  -- the second function
  set w : ℝ × ℝ → ℝ := fun p => f₂ p - χ p.2 * g p.1 with hw
  have hws : ContDiff ℝ ∞ w :=
    hf₂s.sub ((hχs.comp contDiff_snd).mul (hgs.comp contDiff_fst))
  have hwy : ∀ x y, (y < δ ∨ 1 - δ < y) → w (x, y) = 0 := by
    intro x y h
    have h1 : f₂ (x, y) = 0 := hf0 x y (Or.inr (Or.inr h))
    simp only [hw, h1, hχ0 y h, zero_mul, sub_zero]
  have hwx : ∀ x y, (x < δ ∨ 1 - δ < x) → w (x, y) = 0 := by
    intro x y h
    have h1 : f₂ (x, y) = 0 := hf0 x y (by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h))
    simp only [hw, h1, hg0 x h, mul_zero, sub_zero]
  have hVs : ContDiff ℝ ∞ (TwoForm.prim w) := TwoForm.prim_contDiff (b := 1 - δ) hws
    (fun x s h => hwy x s (Or.inl (by linarith))) (fun x s h => hwy x s (Or.inr h))
  have hwi : ∀ x, ∫ s, w (x, s) = 0 := by
    intro x
    have h1 : Integrable fun s => f₂ (x, s) := by
      refine (TwoForm.slice_continuous hf₂s x).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (K := Icc δ (1 - δ)) isCompact_Icc fun s hs => ?_)
      rw [mem_Icc, not_and_or, not_le, not_le] at hs
      exact hf0 x s (Or.inr (Or.inr hs))
    have h2 : Integrable χ := bmp.integrable_normed
    simp only [hw]
    rw [integral_sub h1 (h2.mul_const _), integral_mul_const, hχi, one_mul]
    exact sub_self (g x)
  have hV0 : ∀ x y, ((x < δ ∨ 1 - δ < x) ∨ (y < δ ∨ 1 - δ < y)) → TwoForm.prim w (x, y) = 0 := by
    intro x y h
    rcases h with h | h | h
    · simp only [TwoForm.prim, hwx x _ h, intervalIntegral.integral_zero]
    · exact TwoForm.prim_eq_zero (δ := max y 0)
        (fun x s hs => hwy x s (Or.inl (hs.trans_lt (max_lt h hδ0)))) (le_max_right _ _) (le_max_left _ _)
    · rw [TwoForm.prim_eq_integral (b := 1 - δ) (fun x s h => hwy x s (Or.inl (by linarith)))
        (by linarith) (fun x s h => hwy x s (Or.inr h)) h.le]
      exact hwi x
  have hus : ContDiff ℝ ∞ fun z : ℂ => χ z.im * U (0, z.re) :=
    (hχs.comp imCLM.contDiff).mul (hUs.comp (contDiff_const.prodMk reCLM.contDiff))
  have hvs : ContDiff ℝ ∞ fun z : ℂ => TwoForm.prim w (TwoForm.crd z) := hVs.comp TwoForm.crd_contDiff
  refine ⟨fun z => χ z.im * U (0, z.re), fun z => TwoForm.prim w (TwoForm.crd z), hus, hvs,
    TwoForm.tsupport_sub hδ0 fun z hz => ?_, TwoForm.tsupport_sub hδ0 fun z hz => hV0 _ _ (hout z hz),
    fun z => ?_⟩
  · rcases hout z hz with h | h
    · simp only [hU0 _ h, mul_zero]
    · simp only [hχ0 _ h, zero_mul]
  · have hd1 : HasDerivAt (fun t : ℝ => χ ((t : ℂ) + z.im * I).im * U (0, ((t : ℂ) + z.im * I).re))
        (χ z.im * g z.re) z.re := by
      have h1 := (TwoForm.prim_hasDerivAt (w := fun p : ℝ × ℝ => g p.2) (hgs.comp contDiff_snd) 0 z.re).const_mul
        (χ z.im)
      simpa using h1
    have hd2 : HasDerivAt (fun t : ℝ => TwoForm.prim w (TwoForm.crd ((z.re : ℂ) + t * I)))
        (w (z.re, z.im)) z.im := by
      have h1 := TwoForm.prim_hasDerivAt hws z.re z.im
      simpa [TwoForm.crd] using h1
    rw [TwoForm.fderiv_one_eq (hus.differentiable (by simp) z) hd1,
      TwoForm.fderiv_I_eq (hvs.differentiable (by simp) z) hd2]
    simp only [hw, hf₂, re_add_im]
    ring

namespace TwoForm

/-! ### The surface -/

/-- The open unit square. -/
def sq : Set ℂ := Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1

theorem sq_isOpen : IsOpen sq := isOpen_Ioo.reProdIm isOpen_Ioo

theorem sq_bounded : Bornology.IsBounded sq := (Metric.isBounded_Ioo 0 1).reProdIm (Metric.isBounded_Ioo 0 1)

theorem isCompact_of_sub {u : ℂ → ℝ} (h : tsupport u ⊆ sq) : IsCompact (tsupport u) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport u) (sq_bounded.subset h)

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

section Algebra

variable {f g : X → ℝ}

theorem smooth_add (hf : SmoothFun f) (hg : SmoothFun g) : SmoothFun fun x => f x + g x :=
  fun c hc => (hf c hc).add (hg c hc)

theorem smooth_sub (hf : SmoothFun f) (hg : SmoothFun g) : SmoothFun fun x => f x - g x :=
  fun c hc => (hf c hc).sub (hg c hc)

theorem smooth_mul (hf : SmoothFun f) (hg : SmoothFun g) : SmoothFun fun x => f x * g x :=
  fun c hc => (hf c hc).mul (hg c hc)

theorem smooth_smul (hf : SmoothFun f) (t : ℝ) : SmoothFun fun x => t * f x :=
  fun c hc => contDiffOn_const.mul (hf c hc)

theorem smooth_div (hf : SmoothFun f) (hg : SmoothFun g) (h0 : ∀ x, g x ≠ 0) :
    SmoothFun fun x => f x / g x :=
  fun c hc => (hf c hc).div (hg c hc) fun _ _ => h0 _

theorem smooth_sum {ι : Type*} {s : Finset ι} {F : ι → X → ℝ} (h : ∀ i ∈ s, SmoothFun (F i)) :
    SmoothFun fun x => ∑ i ∈ s, F i x :=
  fun c hc => ContDiffOn.sum fun i hi => h i hi c hc

end Algebra

/-- The form `df`. -/
def dForm {f : X → ℝ} (hf : SmoothFun f) : closedForms X :=
  ⟨fun χ => dbarC (fun ζ => (f (χ.symm ζ) : ℂ)), by
    refine ⟨fun χ hχ => ?_, fun χ χ' hχ hχ' x hx => ?_, fun χ hχ z hz => ?_⟩
    · exact contDiffOn_dbarC χ.open_target (ofRealCLM.contDiff.comp_contDiffOn (hf χ hχ))
    · exact (dbarC_change hf hχ hχ' hx.1 hx.2).trans (mul_comm _ _)
    · have h3 : ContDiffAt ℝ 2 (fun ζ => f (χ.symm ζ)) z := (hf.contDiffAt hχ hz).of_le (by simp)
      have h4 := laplacian_eq_dC_dbarC (contDiffAt_ofReal h3)
      rw [← laplacian_ofReal h3] at h4
      have h5 := congrArg Complex.im h4
      have h6 : (4 * dC (dbarC fun ζ => (f (χ.symm ζ) : ℂ)) z).im =
          4 * (dC (dbarC fun ζ => (f (χ.symm ζ) : ℂ)) z).im := by
        rw [Complex.mul_im]; norm_num
      rw [ofReal_im, h6] at h5
      change (dC (dbarC fun ζ => (f (χ.symm ζ) : ℂ)) z).im = 0
      linarith⟩

theorem dForm_isDiff {f : X → ℝ} (hf : SmoothFun f) : IsDiff (dForm hf) f :=
  ⟨hf, fun _ _ _ _ => rfl⟩

theorem dForm_smul {f : X → ℝ} (hf : SmoothFun f) (t : ℝ) {χ : OpenPartialHomeomorph X ℂ}
    (hχ : HolChart χ) {z : ℂ} (hz : z ∈ χ.target) :
    (dForm (smooth_smul hf t)).1 χ z = t * (dForm hf).1 χ z := by
  have h1 : DifferentiableAt ℝ (fun ζ => (f (χ.symm ζ) : ℂ)) z :=
    (contDiffAt_ofReal (hf.contDiffAt hχ hz)).differentiableAt (by simp)
  change dbarC (fun ζ => ((t * f (χ.symm ζ) : ℝ) : ℂ)) z = t * dbarC (fun ζ => (f (χ.symm ζ) : ℂ)) z
  have h2 : (fun ζ => ((t * f (χ.symm ζ) : ℝ) : ℂ)) = fun ζ => (t : ℂ) * (f (χ.symm ζ) : ℂ) := by
    funext ζ; push_cast; rfl
  rw [h2, dbarC_mul (F := fun _ => (t : ℂ)) (differentiableAt_const _) h1, dbarC_const]
  ring

/-- The form `df` vanishes off the support of `f`. -/
theorem dForm_off {f : X → ℝ} (hf : SmoothFun f) {x : X} (hx : x ∉ tsupport f)
    {χ : OpenPartialHomeomorph X ℂ} (hxχ : x ∈ χ.source) : (dForm hf).1 χ (χ x) = 0 := by
  change dbarC (fun ζ => (f (χ.symm ζ) : ℂ)) (χ x) = 0
  have h1 : (fun ζ => (f (χ.symm ζ) : ℂ)) =ᶠ[𝓝 (χ x)] fun _ => 0 := by
    have h2 : ContinuousAt χ.symm (χ x) := χ.continuousAt_symm (χ.map_source hxχ)
    have h3 : χ.symm ⁻¹' (tsupport f)ᶜ ∈ 𝓝 (χ x) := h2.preimage_mem_nhds (by
      rw [χ.left_inv hxχ]; exact (isClosed_tsupport f).isOpen_compl.mem_nhds hx)
    filter_upwards [h3] with ζ hζ
    rw [image_eq_zero_of_notMem_tsupport hζ, ofReal_zero]
  rw [dbarC_congr h1, dbarC_const]

section Wedge

variable [IsManifold 𝓘(ℂ) ω X] (h : SurfMetric X)

/-- The wedge product in any chart at the point. -/
theorem wedge_chart {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {x : X} (hx : x ∈ χ.source)
    (b b' : closedForms X) :
    wedge h b b' x = 4 * (conj (b.1 χ (χ x)) * b'.1 χ (χ x)).im / h.dens χ (χ x) := by
  set c := chartAt ℂ x with hc
  have hch : HolChart c := holChart_chartAt x
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hd := h.pos χ hχ _ (χ.map_source hx)
  have hch' := h.change c χ hch hχ x ⟨hcx, hx⟩
  set d := deriv (fun z => χ (c.symm z)) (c x) with hdd
  have hd0 : d ≠ 0 := deriv_trans_ne h hch hχ hcx hx
  have hd1 : 0 < ‖d‖ ^ 2 := by have := norm_pos_iff.2 hd0; positivity
  rw [wedge, ← hc, b.2.2.1 c χ hch hχ x ⟨hcx, hx⟩, b'.2.2.1 c χ hch hχ x ⟨hcx, hx⟩, ← hdd, hch']
  have h1 : conj (b.1 χ (χ x) * conj d) * (b'.1 χ (χ x) * conj d) =
      ((‖d‖ ^ 2 : ℝ) : ℂ) * (conj (b.1 χ (χ x)) * b'.1 χ (χ x)) := by
    rw [map_mul, conj_conj]
    have : d * conj d = ((‖d‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj']; push_cast; rfl
    rw [← this]; ring
  rw [h1, im_ofReal_mul]
  field_simp

theorem wedge_smooth (b b' : closedForms X) : SmoothFun (wedge h b b') := by
  intro c hc
  have h1 : ContDiffOn ℝ ∞ (fun z => 4 * (conj (b.1 c z) * b'.1 c z).im / h.dens c z) c.target :=
    (contDiffOn_const.mul (imCLM.contDiff.comp_contDiffOn
      ((conjCLE.contDiff.comp_contDiffOn (b.2.1 c hc)).mul (b'.2.1 c hc)))).div (h.smooth c hc)
      fun z hz => (h.pos c hc z hz).ne'
  refine h1.congr fun z hz => ?_
  rw [wedge_chart h hc (c.map_target hz), c.right_inv hz]

/-- The span of the products `df ∧ dg`. -/
def exSpan : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ {F | ∃ (f g : X → ℝ) (hf : SmoothFun f) (hg : SmoothFun g),
    F = wedge h (dForm hf) (dForm hg)}

omit [IsManifold 𝓘(ℂ) ω X] in
theorem wedge_mem {f g : X → ℝ} (hf : SmoothFun f) (hg : SmoothFun g) :
    wedge h (dForm hf) (dForm hg) ∈ exSpan h := Submodule.subset_span ⟨f, g, hf, hg, rfl⟩

theorem wedge_smul_left {f : X → ℝ} (hf : SmoothFun f) (t : ℝ) (b : closedForms X) (x : X) :
    wedge h (dForm (smooth_smul hf t)) b x = t * wedge h (dForm hf) b x := by
  have hx := mem_chart_source ℂ x
  have hc := holChart_chartAt x
  rw [wedge_chart h hc hx, wedge_chart h hc hx, dForm_smul hf t hc ((chartAt ℂ x).map_source hx),
    map_mul, conj_ofReal, mul_assoc, im_ofReal_mul]
  ring

/-- An element of the span is a finite sum of products. -/
theorem exists_sum {F : X → ℝ} (hF : F ∈ exSpan h) :
    ∃ (p : ℕ) (c c' : Fin p → closedForms X) (f f' : Fin p → X → ℝ),
      (∀ i, IsDiff (c i) (f i)) ∧ (∀ i, IsDiff (c' i) (f' i)) ∧
      ∀ x, F x = ∑ i, wedge h (c i) (c' i) x := by
  obtain ⟨p, t, G, hG⟩ := Submodule.mem_span_set'.1 hF
  choose f g hf hg hfg using fun i => (G i).2
  refine ⟨p, fun i => dForm (smooth_smul (hf i) (t i)), fun i => dForm (hg i),
    fun i x => t i * f i x, g, fun i => dForm_isDiff (smooth_smul (hf i) (t i)), fun i => dForm_isDiff (hg i), fun x => ?_⟩
  rw [← hG, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wedge_smul_left h (hf i) (t i), ← hfg i]
  rfl

end Wedge

/-! ### One square -/

omit [ChartedSpace ℂ X] in
/-- The support of a function that is moved to the surface. -/
theorem tsupport_ext [T2Space X] {c : OpenPartialHomeomorph X ℂ} {G : ℂ → ℝ} {K : Set ℂ}
    (hK : IsCompact K) (hKc : K ⊆ c.target) (hG : ∀ z ∉ K, G z = 0) :
    tsupport (LaughlinSurface.ext c G) ⊆ c.symm '' K := by
  refine closure_minimal (fun x hx => ?_) (hK.image_of_continuousOn (c.continuousOn_symm.mono hKc)).isClosed
  by_contra h
  refine hx ?_
  unfold LaughlinSurface.ext
  split_ifs with hxc
  · exact hG _ fun h' => h ⟨_, h', c.left_inv hxc⟩
  · rfl

theorem fderiv_coe {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun ζ => (f ζ : ℂ)) z v = (fderiv ℝ f z v : ℂ) := by
  have h : HasFDerivAt (fun ζ => (f ζ : ℂ)) (ofRealCLM.comp (fderiv ℝ f z)) z :=
    ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- `df ∧ dg = (f_x g_y - f_y g_x) dx ∧ dy`. -/
theorem im_dbarC {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    4 * (conj (dbarC (fun ζ => (f ζ : ℂ)) z) * dbarC (fun ζ => (g ζ : ℂ)) z).im =
      fderiv ℝ f z 1 * fderiv ℝ g z I - fderiv ℝ f z I * fderiv ℝ g z 1 := by
  simp only [dbarC, fderiv_coe hf, fderiv_coe hg]
  simp
  ring

theorem dForm_ext {c : OpenPartialHomeomorph X ℂ} {G : ℂ → ℝ} (hs : SmoothFun (LaughlinSurface.ext c G)) {z : ℂ}
    (hz : z ∈ c.target) : (dForm hs).1 c z = dbarC (fun ζ => (G ζ : ℂ)) z := by
  refine dbarC_congr ?_
  filter_upwards [c.open_target.mem_nhds hz] with ζ hζ
  rw [ext_of_mem G (c.map_target hζ), c.right_inv hζ]

theorem wedge_ext [IsManifold 𝓘(ℂ) ω X] (h : SurfMetric X) {c : OpenPartialHomeomorph X ℂ}
    (hc : HolChart c) {G H : ℂ → ℝ} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (hGs : SmoothFun (LaughlinSurface.ext c G)) (hHs : SmoothFun (LaughlinSurface.ext c H)) {x : X} (hx : x ∈ c.source) :
    wedge h (dForm hGs) (dForm hHs) x =
      (fderiv ℝ G (c x) 1 * fderiv ℝ H (c x) I - fderiv ℝ G (c x) I * fderiv ℝ H (c x) 1) /
        h.dens c (c x) := by
  have hz := c.map_source hx
  rw [wedge_chart h hc hx, dForm_ext hGs hz, dForm_ext hHs hz,
    im_dbarC (hG.differentiable (by simp) _) (hH.differentiable (by simp) _)]

theorem fderiv_mul_near {ψ l : ℂ → ℝ} {z : ℂ} (h : ∀ᶠ ζ in 𝓝 z, ψ ζ = 1) :
    fderiv ℝ (fun ζ => ψ ζ * l ζ) z = fderiv ℝ l z := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [h] with ζ hζ
  rw [hζ, one_mul]

theorem fderiv_re' (z v : ℂ) : fderiv ℝ (fun ζ : ℂ => ζ.re) z v = v.re := by
  rw [show (fun ζ : ℂ => ζ.re) = reCLM from rfl, reCLM.fderiv]; rfl

theorem fderiv_im' (z v : ℂ) : fderiv ℝ (fun ζ : ℂ => ζ.im) z v = v.im := by
  rw [show (fun ζ : ℂ => ζ.im) = imCLM from rfl, imCLM.fderiv]; rfl

/-- The part of the surface that is seen in the unit square of the chart. -/
def sqSet (c : OpenPartialHomeomorph X ℂ) : Set X := c.source ∩ c ⁻¹' sq

omit [ChartedSpace ℂ X] in
theorem sqSet_isOpen (c : OpenPartialHomeomorph X ℂ) : IsOpen (sqSet c) :=
  c.isOpen_inter_preimage sq_isOpen

/-- **One square**: a function with integral zero and support in the square is a sum of two products. -/
theorem local_exact [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
    (h : SurfMetric X) {μ : Measure X} (hμ : h.IsArea μ) {c : OpenPartialHomeomorph X ℂ}
    (hc : HolChart c) (hsq : sq ⊆ c.target) {F : X → ℝ} (hF : SmoothFun F) (hs : tsupport F ⊆ sqSet c)
    (h0 : ∫ x, F x ∂μ = 0) : F ∈ exSpan h := by
  classical
  set K : Set ℂ := c '' tsupport F with hKdef
  have hK : IsCompact K :=
    (isClosed_tsupport F).isCompact.image_of_continuousOn (c.continuousOn.mono fun x hx => (hs hx).1)
  have hKs : K ⊆ sq := by rintro _ ⟨x, hx, rfl⟩; exact (hs hx).2
  -- the density in the chart
  set G : ℂ → ℝ := fun z => if z ∈ c.target then h.dens c z * F (c.symm z) else 0 with hG
  have hGK : ∀ z ∉ K, G z = 0 := by
    intro z hz
    simp only [hG]
    split_ifs with hzc
    · rw [image_eq_zero_of_notMem_tsupport (f := F) fun h' => hz ⟨_, h', c.right_inv hzc⟩, mul_zero]
    · rfl
  have hGs : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ c.target
    · refine ((h.contDiffAt hc hz).mul (hF.contDiffAt hc hz)).congr_of_eventuallyEq ?_
      filter_upwards [c.open_target.mem_nhds hz] with ζ hζ
      exact ite_eq_left hζ
    · have h1 : z ∉ K := fun h => hz (hsq (hKs h))
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h1] with ζ hζ using hGK ζ hζ
  have hGt : tsupport G ⊆ sq := (closure_minimal (fun z hz => by
    by_contra h'; exact hz (hGK z h')) hK.isClosed).trans hKs
  have hGi : ∫ z, G z = 0 := by
    have h1 : ∫ z in sq, G z = ∫ z, G z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hGK z fun h => hz (hKs h)
    have h2 : ∫ z in sq, G z = ∫ z in sq, h.dens c z * F (c.symm z) :=
      setIntegral_congr_fun sq_isOpen.measurableSet fun z hz => ite_eq_left (hsq hz)
    have h3 : ∫ x in c.source ∩ c ⁻¹' sq, F x ∂μ = ∫ x, F x ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
    rw [← h1, h2, ← hμ.setIntegral_eq hc sq_isOpen hsq hF.continuous, h3, h0]
  obtain ⟨u, v, hu, hv, hus, hvs, huv⟩ := compact_poincare hGs hGt hGi
  have huK := isCompact_of_sub hus
  have hvK := isCompact_of_sub hvs
  -- the cutoff
  obtain ⟨L, hL, hL1, hL2⟩ := exists_compact_between (huK.union hvK) sq_isOpen (union_subset hus hvs)
  obtain ⟨ψ, hψ1, hψ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, ℂ)
    (huK.union hvK).isClosed hL1
  have hψs : ContDiff ℝ ∞ ψ := ψ.contMDiff.contDiff
  rw [eventually_nhdsSet_iff_forall] at hψ1
  have hLc : L ⊆ c.target := hL2.trans hsq
  have hY : ContDiff ℝ ∞ fun z : ℂ => ψ z * z.im := hψs.mul imCLM.contDiff
  have hX : ContDiff ℝ ∞ fun z : ℂ => ψ z * z.re := hψs.mul reCLM.contDiff
  have hu0 : ∀ z ∉ tsupport u, u z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hv0 : ∀ z ∉ tsupport v, v z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hY0 : ∀ z ∉ L, ψ z * z.im = 0 := fun z hz => by rw [hψ0 z hz, zero_mul]
  have hX0 : ∀ z ∉ L, ψ z * z.re = 0 := fun z hz => by rw [hψ0 z hz, zero_mul]
  have su : SmoothFun (LaughlinSurface.ext c u) := ext_smooth hc hu huK (hus.trans hsq) hu0
  have sv : SmoothFun (LaughlinSurface.ext c v) := ext_smooth hc hv hvK (hvs.trans hsq) hv0
  have sY : SmoothFun (LaughlinSurface.ext c fun z => ψ z * z.im) := ext_smooth hc hY hL hLc hY0
  have sX : SmoothFun (LaughlinSurface.ext c fun z => ψ z * z.re) := ext_smooth hc hX hL hLc hX0
  have key : F = wedge h (dForm su) (dForm sY) + wedge h (dForm sX) (dForm sv) := by
    funext x
    rw [Pi.add_apply]
    by_cases hx : x ∈ c.source
    · have hz := c.map_source hx
      have hd := (h.pos c hc _ hz).ne'
      rw [wedge_ext h hc hu hY su sY hx, wedge_ext h hc hX hv sX sv hx]
      have h1 : fderiv ℝ u (c x) 1 * fderiv ℝ (fun z : ℂ => ψ z * z.im) (c x) I -
          fderiv ℝ u (c x) I * fderiv ℝ (fun z : ℂ => ψ z * z.im) (c x) 1 = fderiv ℝ u (c x) 1 := by
        by_cases h2 : c x ∈ tsupport u
        · rw [fderiv_mul_near (hψ1 _ (Or.inl h2)), fderiv_im', fderiv_im']
          simp
        · rw [fderiv_of_notMem_tsupport ℝ h2]
          simp
      have h3 : fderiv ℝ (fun z : ℂ => ψ z * z.re) (c x) 1 * fderiv ℝ v (c x) I -
          fderiv ℝ (fun z : ℂ => ψ z * z.re) (c x) I * fderiv ℝ v (c x) 1 = fderiv ℝ v (c x) I := by
        by_cases h2 : c x ∈ tsupport v
        · rw [fderiv_mul_near (hψ1 _ (Or.inr h2)), fderiv_re', fderiv_re']
          simp
        · rw [fderiv_of_notMem_tsupport ℝ h2]
          simp
      have h4 : G (c x) = h.dens c (c x) * F x := by
        simp only [hG]
        rw [ite_eq_left hz, c.left_inv hx]
      rw [h1, h3, ← add_div, ← huv, h4, mul_div_cancel_left₀ _ hd]
    · have hxs := mem_chart_source ℂ x
      have hxc := holChart_chartAt (X := X) x
      have e1 : (dForm su).1 (chartAt ℂ x) (chartAt ℂ x x) = 0 := by
        refine dForm_off su (fun h' => hx ?_) hxs
        obtain ⟨z, hz, rfl⟩ := tsupport_ext huK (hus.trans hsq) hu0 h'
        exact c.map_target (hsq (hus hz))
      have e2 : (dForm sv).1 (chartAt ℂ x) (chartAt ℂ x x) = 0 := by
        refine dForm_off sv (fun h' => hx ?_) hxs
        obtain ⟨z, hz, rfl⟩ := tsupport_ext hvK (hvs.trans hsq) hv0 h'
        exact c.map_target (hsq (hvs hz))
      rw [wedge_chart h hxc hxs, wedge_chart h hxc hxs, e1, e2,
        image_eq_zero_of_notMem_tsupport (f := F) fun h' => hx (hs h').1]
      simp
  rw [key]
  exact Submodule.add_mem _ (wedge_mem h su sY) (wedge_mem h sX sv)

/-! ### All squares together -/

/-- A chart around a point whose image contains the open unit square, with the point inside. -/
theorem exists_square_chart [IsManifold 𝓘(ℂ) ω X] (p : X) :
    ∃ c : OpenPartialHomeomorph X ℂ, HolChart c ∧ sq ⊆ c.target ∧ p ∈ sqSet c := by
  set c₀ := chartAt ℂ p with hc₀
  have hp : p ∈ c₀.source := mem_chart_source ℂ p
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.1 (c₀.open_target.mem_nhds (c₀.map_source hp))
  have hρ : 0 < r / 2 := by positivity
  have hρ0 : ((r / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  set o : ℂ := ⟨1 / 2, 1 / 2⟩ with ho
  set a : ℂ := c₀ p - (r / 2 : ℝ) * o with ha
  refine ⟨c₀.transHomeomorph (affineHomeo a (r / 2) hρ), ?_, ?_, ?_⟩
  · refine (holChart_chartAt p).transHomeomorph _ ?_ ?_
    · exact contDiff_const.mul (contDiff_id.sub contDiff_const)
    · exact (contDiff_const.mul contDiff_id).add contDiff_const
  · intro z hz
    change ((r / 2 : ℝ) : ℂ) * z + a ∈ c₀.target
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ((r / 2 : ℝ) : ℂ) * z + a - c₀ p = (r / 2 : ℝ) * (z - o) := by rw [ha]; ring
    rw [h1, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    have h2 : ‖z - o‖ ≤ 1 := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [sq, mem_reProdIm, mem_Ioo, mem_Ioo] at hz
      have e1 : |(z - o).re| ≤ 1 / 2 := by
        rw [sub_re, abs_le]; simp only [ho]; constructor <;> linarith [hz.1.1, hz.1.2]
      have e2 : |(z - o).im| ≤ 1 / 2 := by
        rw [sub_im, abs_le]; simp only [ho]; constructor <;> linarith [hz.2.1, hz.2.2]
      linarith
    nlinarith
  · refine ⟨hp, ?_⟩
    change ((r / 2 : ℝ) : ℂ)⁻¹ * (c₀ p - a) ∈ sq
    have h1 : ((r / 2 : ℝ) : ℂ)⁻¹ * (c₀ p - a) = o := by
      rw [ha, sub_sub_cancel, inv_mul_cancel_left₀ hρ0]
    rw [h1, sq, mem_reProdIm]
    simp only [ho, mem_Ioo]
    norm_num

theorem exists_bump [T2Space X] [IsManifold 𝓘(ℂ) ω X] (q : X) {O : Set X} (hO : IsOpen O) (hq : q ∈ O) :
    ∃ ψ : X → ℝ, SmoothFun ψ ∧ tsupport ψ ⊆ O ∧ (∀ x, 0 ≤ ψ x) ∧ ψ q = 1 := by
  set c := chartAt ℂ q with hc
  have hqs : q ∈ c.source := mem_chart_source ℂ q
  have hs : c.target ∩ c.symm ⁻¹' O ∈ 𝓝 (c q) :=
    (c.symm.isOpen_inter_preimage hO).mem_nhds ⟨c.map_source hqs, by
      rw [mem_preimage, c.left_inv hqs]; exact hq⟩
  obtain ⟨f, hf1, hf2, hf3, hf4, hf5⟩ := exists_contDiff_tsupport_subset (n := ⊤) hs
  have hKc : tsupport f ⊆ c.target := fun z hz => (hf1 hz).1
  have h0 : ∀ z ∉ tsupport f, f z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  refine ⟨LaughlinSurface.ext c f, ext_smooth (holChart_chartAt q) hf3 hf2 hKc h0, ?_, fun x => ?_, ?_⟩
  · refine (tsupport_ext hf2 hKc h0).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (hf1 hz).2
  · unfold LaughlinSurface.ext
    split_ifs
    · exact (hf4 (mem_range_self _)).1
    · exact le_rfl
  · rw [ext_of_mem f hqs, hf5]

theorem isOpenPos [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X] {h : SurfMetric X}
    {μ : Measure X} (hμ : h.IsArea μ) : μ.IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ h0 => ?_⟩
  have hc := holChart_chartAt (X := X) x
  set c := chartAt ℂ x with hcdef
  have hxs : x ∈ c.source := mem_chart_source ℂ x
  have hO : IsOpen (c.target ∩ c.symm ⁻¹' U) := c.symm.isOpen_inter_preimage hU
  have h1 : (μ.restrict c.source).map c (c.target ∩ c.symm ⁻¹' U) = 0 := by
    rw [Measure.map_apply_of_aemeasurable (c.continuousOn.aemeasurable c.open_source.measurableSet)
      hO.measurableSet, Measure.restrict_apply' c.open_source.measurableSet]
    refine measure_mono_null (fun y hy => ?_) h0
    have h2 := hy.1.2
    rwa [mem_preimage, c.left_inv hy.2] at h2
  rw [hμ c hc, withDensity_apply _ hO.measurableSet, Measure.restrict_restrict hO.measurableSet,
    inter_eq_left.2 inter_subset_left] at h1
  have hd : AEMeasurable (fun z => ENNReal.ofReal (h.dens c z)) (volume.restrict (c.target ∩ c.symm ⁻¹' U)) :=
    (((h.smooth c hc).continuousOn.mono inter_subset_left).aemeasurable hO.measurableSet).ennreal_ofReal
  rw [lintegral_eq_zero_iff' hd] at h1
  have h2 : ∀ᵐ z ∂volume.restrict (c.target ∩ c.symm ⁻¹' U), False := by
    filter_upwards [h1, ae_restrict_mem hO.measurableSet] with z hz hz'
    exact (ENNReal.ofReal_pos.2 (h.pos c hc z hz'.1)).ne' hz
  have h3 : volume (c.target ∩ c.symm ⁻¹' U) = 0 := by
    rw [ae_iff] at h2
    simpa using h2
  refine hO.measure_ne_zero volume ⟨c x, c.map_source hxs, ?_⟩ h3
  rw [mem_preimage, c.left_inv hxs]
  exact hx

omit [ChartedSpace ℂ X] in
theorem tsupport_diff {φ ψ : X → ℝ} {O : Set X} (h : tsupport φ ⊆ O) (h' : tsupport ψ ⊆ O) :
    tsupport (fun x => φ x - ψ x) ⊆ O := by
  refine (closure_minimal (fun x hx => ?_)
    ((isClosed_tsupport φ).union (isClosed_tsupport ψ))).trans (union_subset h h')
  by_contra h1
  rw [mem_union, not_or] at h1
  refine hx ?_
  change φ x - ψ x = 0
  rw [image_eq_zero_of_notMem_tsupport h1.1, image_eq_zero_of_notMem_tsupport h1.2, sub_zero]

omit [ChartedSpace ℂ X] in
theorem tsupport_mul_right' {φ ψ : X → ℝ} : tsupport (fun x => φ x * ψ x) ⊆ tsupport ψ :=
  closure_mono fun x hx h0 => hx (by simp only [h0, mul_zero])

section Global

variable [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
  (h : SurfMetric X) {μ : Measure X} (hμ : h.IsArea μ)

include hμ

theorem integrable_smooth {F : X → ℝ} (hF : SmoothFun F) : Integrable F μ := by
  have : IsFiniteMeasure μ := h.finite_area hμ
  exact hF.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Smooth functions with a given integral and support in a given open set. -/
theorem exists_integral {O : Set X} (hO : IsOpen O) (hne : O.Nonempty) (t : ℝ) :
    ∃ ψ : X → ℝ, SmoothFun ψ ∧ tsupport ψ ⊆ O ∧ ∫ x, ψ x ∂μ = t := by
  have : IsFiniteMeasure μ := h.finite_area hμ
  have := isOpenPos hμ
  obtain ⟨q, hq⟩ := hne
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_bump q hO hq
  have h5 : 0 < ∫ x, ψ x ∂μ := h1.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) h3 (x := q) (by rw [h4]; exact one_ne_zero)
  refine ⟨fun x => t / (∫ x, ψ x ∂μ) * ψ x, smooth_smul h1 _, tsupport_mul_right'.trans h2, ?_⟩
  rw [integral_const_mul, div_mul_cancel₀ _ h5.ne']

/-- **Connectedness**: two functions with the same integral, each supported in one square, differ by an
element of the span. -/
theorem sub_mem [ConnectedSpace X] {c : X → OpenPartialHomeomorph X ℂ} (hc : ∀ p, HolChart (c p))
    (hsq : ∀ p, sq ⊆ (c p).target) (hm : ∀ p, p ∈ sqSet (c p)) (p q : X) :
    ∀ φ ψ : X → ℝ, SmoothFun φ → SmoothFun ψ → tsupport φ ⊆ sqSet (c p) → tsupport ψ ⊆ sqSet (c q) →
      ∫ x, φ x ∂μ = ∫ x, ψ x ∂μ → (fun x => φ x - ψ x) ∈ exSpan h := by
  let P : X → X → Prop := fun p q => ∀ φ ψ : X → ℝ, SmoothFun φ → SmoothFun ψ →
    tsupport φ ⊆ sqSet (c p) → tsupport ψ ⊆ sqSet (c q) →
      ∫ x, φ x ∂μ = ∫ x, ψ x ∂μ → (fun x => φ x - ψ x) ∈ exSpan h
  -- one square
  have h1 : ∀ p, ∀ φ ψ : X → ℝ, SmoothFun φ → SmoothFun ψ → tsupport φ ⊆ sqSet (c p) →
      tsupport ψ ⊆ sqSet (c p) → ∫ x, φ x ∂μ = ∫ x, ψ x ∂μ → (fun x => φ x - ψ x) ∈ exSpan h := by
    intro p φ ψ hφ hψ hφs hψs hi
    refine local_exact h hμ (hc p) (hsq p) (smooth_sub hφ hψ) (tsupport_diff hφs hψs) ?_
    rw [integral_sub (integrable_smooth h hμ hφ) (integrable_smooth h hμ hψ), hi, sub_self]
  have h2 : ∀ φ χ ψ : X → ℝ, (fun x => φ x - χ x) ∈ exSpan h → (fun x => χ x - ψ x) ∈ exSpan h →
      (fun x => φ x - ψ x) ∈ exSpan h := by
    intro φ χ ψ e1 e2
    have e3 : (fun x => φ x - ψ x) = (fun x => φ x - χ x) + fun x => χ x - ψ x := by
      funext x; simp
    rw [e3]
    exact Submodule.add_mem _ e1 e2
  have hsymm : Std.Symm P := ⟨fun p q hpq φ ψ hφ hψ hφs hψs hi => by
    have e1 := Submodule.neg_mem _ (hpq ψ φ hψ hφ hψs hφs hi.symm)
    have e2 : (fun x => φ x - ψ x) = -fun x => ψ x - φ x := by funext x; simp
    rw [e2]; exact e1⟩
  have htrans : IsTrans X P := ⟨fun p q r hpq hqr φ ψ hφ hψ hφs hψs hi => by
    obtain ⟨χ, k1, k2, k3⟩ := exists_integral h hμ (sqSet_isOpen (c q)) ⟨q, hm q⟩ (∫ x, φ x ∂μ)
    exact h2 φ χ ψ (hpq φ χ hφ k1 hφs k2 k3.symm) (hqr χ ψ k1 hψ k2 hψs (k3.trans hi))⟩
  have hloc : ∀ p, ∀ᶠ q in 𝓝 p, P p q := by
    intro p
    filter_upwards [(sqSet_isOpen (c p)).mem_nhds (hm p)] with q hq
    intro φ ψ hφ hψ hφs hψs hi
    obtain ⟨χ, k1, k2, k3⟩ := exists_integral h hμ ((sqSet_isOpen (c p)).inter (sqSet_isOpen (c q)))
      ⟨q, hq, hm q⟩ (∫ x, φ x ∂μ)
    exact h2 φ χ ψ (h1 p φ χ hφ k1 hφs (k2.trans inter_subset_left) k3.symm)
      (h1 q χ ψ k1 hψ (k2.trans inter_subset_right) hψs (k3.trans hi))
  exact PreconnectedSpace.induction₂ P hloc htrans p q

/-- Every smooth function with integral zero lies in the span. -/
theorem mem_exSpan [ConnectedSpace X] {F : X → ℝ} (hF : SmoothFun F) (h0 : ∫ x, F x ∂μ = 0) :
    F ∈ exSpan h := by
  classical
  choose c hc hsq hm using exists_square_chart (X := X)
  choose ψ hψ hψs hψ0 hψ1 using fun p : X => exists_bump p (sqSet_isOpen (c p)) (hm p)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun p => {x | 0 < ψ p x}) fun p =>
    (isOpen_lt continuous_const (hψ p).continuous).mem_nhds (by simp [hψ1 p])
  set S : X → ℝ := fun x => ∑ p ∈ t, ψ p x with hS
  have hSs : SmoothFun S := smooth_sum fun p _ => hψ p
  have hSpos : ∀ x, 0 < S x := by
    intro x
    have hx : x ∈ ⋃ p ∈ t, {x | 0 < ψ p x} := by rw [ht]; trivial
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hx
    obtain ⟨p, hp, hpx⟩ := hx
    exact Finset.sum_pos' (fun q _ => hψ0 q x) ⟨p, hp, hpx⟩
  set H : X → X → ℝ := fun p x => F x / S x * ψ p x with hH
  have hHs : ∀ p, SmoothFun (H p) := fun p => smooth_mul (smooth_div hF hSs fun x => (hSpos x).ne') (hψ p)
  have hHt : ∀ p, tsupport (H p) ⊆ sqSet (c p) := fun p => tsupport_mul_right'.trans (hψs p)
  have hsum : ∀ x, ∑ p ∈ t, H p x = F x := by
    intro x
    simp only [hH]
    rw [← Finset.mul_sum, div_mul_cancel₀ _ (hSpos x).ne']
  obtain ⟨p₀⟩ : Nonempty X := inferInstance
  obtain ⟨χ, k1, k2, k3⟩ := exists_integral h hμ (sqSet_isOpen (c p₀)) ⟨p₀, hm p₀⟩ 1
  have hmem : ∀ p, (fun x => H p x - (∫ x, H p x ∂μ) * χ x) ∈ exSpan h := fun p =>
    sub_mem h hμ hc hsq hm p p₀ _ _ (hHs p) (smooth_smul k1 _) (hHt p) (tsupport_mul_right'.trans k2)
      (by rw [integral_const_mul, k3, mul_one])
  have hi : ∑ p ∈ t, ∫ x, H p x ∂μ = 0 := by
    rw [← integral_finsetSum _ fun p _ => integrable_smooth h hμ (hHs p)]
    simp only [hsum, h0]
  have hfin : F = ∑ p ∈ t, fun x => H p x - (∫ x, H p x ∂μ) * χ x := by
    funext x
    rw [Finset.sum_apply, Finset.sum_sub_distrib, hsum, ← Finset.sum_mul, hi, zero_mul, sub_zero]
  rw [hfin]
  exact Submodule.sum_mem _ fun p _ => hmem p

end Global

end TwoForm

/-- **Two-forms with integral zero** are finite sums of products of exact forms: if `∑ b j ∧ b' j` has the
integral zero, it is `∑ df i ∧ dh i` for finitely many smooth functions. -/
theorem exists_exact_sum (R : RefSurface) {q : ℕ} (b b' : Fin q → closedForms R.X)
    (h0 : ∑ j, pairing R.h R.area (b j) (b' j) = 0) :
    ∃ (p : ℕ) (c c' : Fin p → closedForms R.X) (f f' : Fin p → R.X → ℝ),
      (∀ i, IsDiff (c i) (f i)) ∧ (∀ i, IsDiff (c' i) (f' i)) ∧
      ∀ x, ∑ j, wedge R.h (b j) (b' j) x = ∑ i, wedge R.h (c i) (c' i) x := by
  have hs : SmoothFun fun x => ∑ j, wedge R.h (b j) (b' j) x :=
    TwoForm.smooth_sum fun j _ => TwoForm.wedge_smooth R.h (b j) (b' j)
  refine TwoForm.exists_sum R.h (TwoForm.mem_exSpan R.h R.isArea hs ?_)
  rw [integral_finsetSum _ fun j _ =>
    TwoForm.integrable_smooth R.h R.isArea (TwoForm.wedge_smooth R.h (b j) (b' j))]
  exact h0

end LaughlinBerry
