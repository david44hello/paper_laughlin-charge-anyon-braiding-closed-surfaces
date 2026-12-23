-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.PinnedModel
public import LaughlinSurface.Reduced
public import LaughlinSurface.OfLine
public import LaughlinSurface.Gap

@[expose] public section

/-!
# The constrained model

The sections of `𝓛` that vanish on `D` are the sections of `𝓛(-D)`. The inclusion multiplies squared
lengths by a weight that is at most one, equal to one far from the points of `D`, and bounded below
outside small discs around these points. A holomorphic section has at most half of its norm in the
small discs, so the inclusion is bounded below; and the sum of the losses over an orthonormal basis is
at most a constant times the area where the weight differs from one.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinGap

noncomputable section

namespace LaughlinSurface

variable {A : ℝ}

namespace Constrained

section Area

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X] {h : SurfMetric X} {μ : Measure X}

/-- The normalized physical area of a disc of radius `r` is at most a constant times `r²`. -/
theorem area_disc_le (hμ : h.IsArea μ) (g : BoundedGeom A h μ) {L : ℝ} (hL : 1 ≤ L) (x : X) {r : ℝ}
    (hr : 0 < r) :
    (ENNReal.ofReal (L ^ 2 / (2 * Real.pi)) • μ).real {y | g.dist L x y ≤ r} ≤ 2 * A ^ 2 * r ^ 2 := by
  have hA1 := g.A_one
  have hA0 : 0 < A := by linarith
  have : IsFiniteMeasure μ := h.finite_area hμ
  have hL0 : 0 < L := by linarith
  have hpi := Real.pi_pos
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity)]
  rcases le_or_gt (r ^ 2 / L ^ 2) (1 / A) with hcase | hcase
  · obtain ⟨k, hxs, hxb⟩ := g.cover x
    set c := g.ch k with hc
    set ρ : ℝ := √A * (2 * r) / L with hρ
    have hsA : 0 < √A := Real.sqrt_pos.2 hA0
    have hρ0 : 0 < ρ := by positivity
    set B : Set ℂ := Metric.ball (c x) ρ ∩ Metric.ball 0 3 with hB
    have hBo : IsOpen B := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hB3 : B ⊆ Metric.closedBall 0 3 := inter_subset_right.trans Metric.ball_subset_closedBall
    have hsub : {y | g.dist L x y ≤ r} ⊆ c.source ∩ c ⁻¹' B := by
      intro y hy
      have hD := g.D_le_of_dist_le hL0 hy
      obtain ⟨h1, h2, h3⟩ := g.near k x hxs (Metric.ball_subset_closedBall hxb) y
        (hD.trans hcase)
      refine ⟨h1, ?_, ?_⟩
      · rw [Metric.mem_ball, _root_.dist_eq_norm, norm_sub_rev]
        refine lt_of_le_of_lt (b := √A * r / L) ?_ (by rw [hρ]; gcongr; linarith)
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [div_pow, mul_pow, Real.sq_sqrt hA0.le, mul_div_assoc]
        exact h3.trans (mul_le_mul_of_nonneg_left hD hA0.le)
      · exact Metric.closedBall_subset_ball (by norm_num) h2
    have h1 := hμ.setIntegral_eq (g.ch_hol k) hBo (hB3.trans (g.disc k))
      (continuous_const (y := (1 : ℝ)))
    simp only [mul_one, integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at h1
    have hBfin : volume B < ⊤ := (measure_mono inter_subset_left).trans_lt measure_ball_lt_top
    have h2 : ∫ z in B, h.dens c z ≤ A * (Real.pi * ρ ^ 2) := by
      have h3 : ∫ z in B, h.dens c z ≤ ∫ _ in B, A := by
        refine setIntegral_mono_on ?_ (integrableOn_const hBfin.ne) hBo.measurableSet
          fun z hz => g.dens_upper k z (hB3 hz)
        exact (((h.smooth c (g.ch_hol k)).continuousOn.mono (g.disc k)).integrableOn_compact
          (isCompact_closedBall _ _)).mono_set hB3
      refine h3.trans ?_
      rw [setIntegral_const, smul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hA0.le
      have h4 : volume.real B ≤ volume.real (Metric.ball (c x) ρ) :=
        measureReal_mono inter_subset_left measure_ball_lt_top.ne
      refine h4.trans (le_of_eq ?_)
      rw [measureReal_def, Complex.volume_ball]
      simp [ENNReal.toReal_ofReal hρ0.le]
      ring
    have h5 : μ.real {y | g.dist L x y ≤ r} ≤ A * (Real.pi * ρ ^ 2) :=
      ((measureReal_mono hsub).trans (le_of_eq h1)).trans h2
    calc L ^ 2 / (2 * Real.pi) * μ.real {y | g.dist L x y ≤ r}
        ≤ L ^ 2 / (2 * Real.pi) * (A * (Real.pi * ρ ^ 2)) := by gcongr
      _ = 2 * A ^ 2 * r ^ 2 := by
          rw [hρ, div_pow, mul_pow, Real.sq_sqrt hA0.le]; field_simp
  · have h1 : L ^ 2 ≤ A * r ^ 2 := by
      rw [div_lt_div_iff₀ hA0 (by positivity)] at hcase
      linarith
    have h2 : μ.real {y | g.dist L x y ≤ r} ≤ A := (measureReal_mono (subset_univ _)).trans g.area
    calc L ^ 2 / (2 * Real.pi) * μ.real {y | g.dist L x y ≤ r} ≤ A * r ^ 2 / 1 * A := by
          gcongr; linarith
      _ = A ^ 2 * r ^ 2 := by ring
      _ ≤ _ := by nlinarith [mul_pos (pow_pos hA0 2) (pow_pos hr 2)]

/-- The points at a distance at most `r` from a finite set. -/
def discs (g : BoundedGeom A h μ) (L : ℝ) (P : Finset X) (r : ℝ) : Set X :=
  ⋃ p ∈ P, {y | g.dist L p y ≤ r}

omit [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] [BorelSpace X] in
lemma lt_of_notMem_discs {g : BoundedGeom A h μ} {L : ℝ} {P : Finset X} {r : ℝ} {x : X}
    (hx : x ∉ discs g L P r) : ∀ p ∈ P, r ≤ g.dist L p x := fun p hp => by
  by_contra hc
  exact hx (mem_biUnion hp (not_le.1 hc).le)

omit [T2Space X] [CompactSpace X] in
lemma measurable_dist_right (g : BoundedGeom A h μ) (L : ℝ) (p : X) :
    Measurable fun y => g.dist L p y := by
  have h1 (j : g.J) : Measurable (g.F j) := (g.smooth j).continuous.measurable
  refine Measurable.const_mul (Measurable.sqrt ?_) L
  exact Finset.measurable_sum _ fun j _ => (measurable_const.sub (h1 j)).pow_const 2

omit [T2Space X] [CompactSpace X] in
lemma measurableSet_disc (g : BoundedGeom A h μ) (L : ℝ) (p : X) (r : ℝ) :
    MeasurableSet {y | g.dist L p y ≤ r} :=
  (measurable_dist_right g L p) measurableSet_Iic

omit [T2Space X] [CompactSpace X] in
lemma measurableSet_discs (g : BoundedGeom A h μ) (L : ℝ) (P : Finset X) (r : ℝ) :
    MeasurableSet (discs g L P r) := by
  unfold discs
  exact Finset.measurableSet_biUnion P fun p _ => measurableSet_disc g L p r

/-- The area of finitely many discs. -/
lemma area_discs_le (hμ : h.IsArea μ) (g : BoundedGeom A h μ) {L : ℝ} (hL : 1 ≤ L) {P : Finset X}
    {k : ℕ} (hP : P.card ≤ k) {r : ℝ} (hr : 0 < r) :
    (ENNReal.ofReal (L ^ 2 / (2 * Real.pi)) • μ).real (discs g L P r) ≤
      k * (2 * A ^ 2 * r ^ 2) := by
  have : IsFiniteMeasure μ := h.finite_area hμ
  have : IsFiniteMeasure (ENNReal.ofReal (L ^ 2 / (2 * Real.pi)) • μ) :=
    μ.smul_finite ENNReal.ofReal_ne_top
  refine (measureReal_biUnion_finset_le P _).trans ?_
  refine (Finset.sum_le_sum fun p _ => area_disc_le hμ g hL p hr).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h1 : (P.card : ℝ) ≤ k := by exact_mod_cast hP
  gcongr

end Area

/-- If a function has at most half of its integral on `B`, and a weight is at least `c` off `B`, then
the weighted integral is at least `c / 2` times the integral. -/
lemma weighted_ge {X : Type} [MeasurableSpace X] {ν : Measure X} {f wt : X → ℝ} (hf : Integrable f ν)
    (hwf : Integrable (fun x => wt x * f x) ν) (hf0 : ∀ x, 0 ≤ f x) (hw0 : ∀ x, 0 ≤ wt x) {B : Set X}
    (hBm : MeasurableSet B) {c : ℝ} (hc : 0 ≤ c) (hB : ∫ x in B, f x ∂ν ≤ (∫ x, f x ∂ν) / 2)
    (hwB : ∀ x, x ∉ B → c ≤ wt x) : c / 2 * ∫ x, f x ∂ν ≤ ∫ x, wt x * f x ∂ν := by
  have h1 := integral_add_compl hBm hf
  have h2 : ∫ x in Bᶜ, c * f x ∂ν ≤ ∫ x in Bᶜ, wt x * f x ∂ν :=
    setIntegral_mono_on (hf.const_mul c).integrableOn hwf.integrableOn hBm.compl
      fun x hx => mul_le_mul_of_nonneg_right (hwB x hx) (hf0 x)
  rw [integral_const_mul] at h2
  have h3 : ∫ x in Bᶜ, wt x * f x ∂ν ≤ ∫ x, wt x * f x ∂ν :=
    setIntegral_le_integral hwf (Filter.Eventually.of_forall fun x => mul_nonneg (hw0 x) (hf0 x))
  have h4 : c * ((∫ x, f x ∂ν) / 2) ≤ c * ∫ x in Bᶜ, f x ∂ν :=
    mul_le_mul_of_nonneg_left (by linarith) hc
  linarith

/-- The integral over a small set of a function with a pointwise bound by its integral. -/
lemma setIntegral_le_half {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → ℝ} (hf : Integrable f ν) {M I : ℝ} (hM : ∀ x, f x ≤ M * I) (hI : 0 ≤ I) {B : Set X}
    (hBm : MeasurableSet B) (hB : M * ν.real B ≤ 1 / 2) : ∫ x in B, f x ∂ν ≤ I / 2 := by
  have h1 : ∫ x in B, f x ∂ν ≤ ∫ _ in B, M * I ∂ν :=
    setIntegral_mono_on hf.integrableOn (integrable_const _).integrableOn hBm fun x _ => hM x
  rw [setIntegral_const, smul_eq_mul] at h1
  nlinarith [mul_le_mul_of_nonneg_right hB hI]

section Line

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The norm of a section. -/
lemma norm_sq_eq [MeasurableSpace X] {w : E.HermWeight} {ν : Measure X}
    (e : H ≃ₗ[ℂ] HolLine.HolSpace E)
    (hin : ∀ s t, ⟪s, t⟫_ℂ = ∫ x, w.ip (e s).val (e t).val x ∂ν) (s : H) :
    ‖s‖ ^ 2 = ∫ x, w.nsq (e s).val x ∂ν := by
  have h4 : ‖s‖ ^ 2 = (⟪s, s⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) s).symm
  rw [h4, hin s s]
  simp only [w.ip_self]
  rw [integral_complex_ofReal, ofReal_re]

/-- The squared lengths of an orthonormal basis at a point add up to at most the squared norm of the
evaluation. -/
lemma sum_nsq_le [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {w : E.HermWeight}
    (e : H ≃ₗ[ℂ] HolLine.HolSpace E) {C : ℝ}
    (hC : ∀ s x, w.nsq (e s).val x ≤ (C * ‖s‖) ^ 2) {κ : Type} [Fintype κ]
    (b : OrthonormalBasis κ ℂ H) (x : X) : ∑ k, w.nsq (e (b k)).val x ≤ C ^ 2 := by
  classical
  set i := E.idx x
  set S : ℝ := ∑ k, ‖(e (b k)).val i x‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let a : κ → ℂ := fun k => conj ((e (b k)).val i x)
  set s : H := ∑ k, a k • b k with hs
  have h1 : (e s).val i x = (S : ℂ) := by
    rw [hs, map_sum, HolLine.HolSpace.val_sum, Finset.sum_apply, Finset.sum_apply, hS]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, HolLine.HolSpace.val_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
    exact conj_mul' _
  have h2 : ‖s‖ ^ 2 = S := by
    have h3 : inner ℂ s s = (S : ℂ) := by
      rw [hs, b.orthonormal.inner_sum a a Finset.univ, hS]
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
  rw [mul_pow, h2] at h5
  have h6 : w.nsq (e s).val x = w.w i x * S ^ 2 := by
    change w.w i x * ‖(e s).val i x‖ ^ 2 = _
    rw [h1, norm_real, Real.norm_eq_abs, sq_abs]
  rw [h6] at h5
  have h7 : ∑ k, w.nsq (e (b k)).val x = w.w i x * S := by
    rw [hS, Finset.mul_sum]; rfl
  rw [h7]
  rcases hS0.eq_or_lt with h8 | h8
  · rw [← h8, mul_zero]; positivity
  · have : w.w i x * S * S ≤ C ^ 2 * S := by nlinarith
    exact le_of_mul_le_mul_right this h8

/-- An inclusion that multiplies squared lengths by a weight `wt ≤ 1` does not increase norms, is
bounded below if the weight is bounded below off a small set, and the sum of its losses is bounded by
the area where the weight is not one. -/
lemma inclusion_bounds [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {E' : HolLine X}
    {w : E.HermWeight} {w' : E'.HermWeight} {ν : Measure X} [IsFiniteMeasure ν] {H' : Type}
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] (e : H ≃ₗ[ℂ] HolLine.HolSpace E)
    (hin : ∀ s t, ⟪s, t⟫_ℂ = ∫ x, w.ip (e s).val (e t).val x ∂ν)
    (e' : H' ≃ₗ[ℂ] HolLine.HolSpace E')
    (hin' : ∀ s t, ⟪s, t⟫_ℂ = ∫ x, w'.ip (e' s).val (e' t).val x ∂ν)
    {C : ℝ} (hC : ∀ s x, w'.nsq (e' s).val x ≤ (C * ‖s‖) ^ 2) {wt : X → ℝ}
    (hw0 : ∀ x, 0 ≤ wt x) (hw1 : ∀ x, wt x ≤ 1) {j : H' →ₗ[ℂ] H}
    (hj : ∀ s x, w.nsq (e (j s)).val x = wt x * w'.nsq (e' s).val x) :
    (∀ s, ‖j s‖ ≤ ‖s‖) ∧
    (∀ {B : Set X} {c : ℝ}, MeasurableSet B → 0 ≤ c → C ^ 2 * ν.real B ≤ 1 / 2 →
      (∀ x, x ∉ B → c ≤ wt x) → ∀ s, c / 2 * ‖s‖ ^ 2 ≤ ‖j s‖ ^ 2) ∧
    ∀ {B : Set X} {M : ℝ}, MeasurableSet B → ν.real B ≤ M → (∀ x, x ∉ B → wt x = 1) →
      ∀ {κ : Type} [Fintype κ] (b : OrthonormalBasis κ ℂ H'),
        ∑ k, (1 - ‖j (b k)‖ ^ 2) ≤ C ^ 2 * M := by
  have hI (s : H') : Integrable (w'.nsq (e' s).val) ν := HolLine.integrable_nsq w' ν (e' s).hol.1
  have hI' (s : H') : Integrable (fun x => wt x * w'.nsq (e' s).val x) ν := by
    have h1 := HolLine.integrable_nsq w ν (e (j s)).hol.1
    exact h1.congr (Filter.Eventually.of_forall fun x => hj s x)
  have hn (s : H') : ‖j s‖ ^ 2 = ∫ x, wt x * w'.nsq (e' s).val x ∂ν := by
    rw [norm_sq_eq e hin]
    simp only [hj]
  have hn' (s : H') := norm_sq_eq e' hin' s
  refine ⟨fun s => ?_, ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hn, hn']
    exact integral_mono (hI' s) (hI s) fun x => mul_le_of_le_one_left (w'.nsq_nonneg _ x) (hw1 x)
  · intro B c hBm hc hB hwB s
    rw [hn, hn']
    refine weighted_ge (hI s) (hI' s) (fun x => w'.nsq_nonneg _ x) hw0 hBm hc ?_ hwB
    refine setIntegral_le_half (hI s) (M := C ^ 2) (fun x => ?_)
      (integral_nonneg fun x => w'.nsq_nonneg _ x) hBm hB
    rw [← hn', ← mul_pow]
    exact hC s x
  · intro B M hBm hB hwB κ _ b
    have h1 : ∀ k, 1 - ‖j (b k)‖ ^ 2 = ∫ x, (1 - wt x) * w'.nsq (e' (b k)).val x ∂ν := fun k => by
      have h2 : ∫ x, w'.nsq (e' (b k)).val x ∂ν = 1 := by
        rw [← hn', b.orthonormal.1 k, one_pow]
      rw [hn]
      nth_rw 1 [← h2]
      rw [← integral_sub (hI _) (hI' _)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only []; ring)
    have hI2 (s : H') : Integrable (fun x => (1 - wt x) * w'.nsq (e' s).val x) ν :=
      ((hI s).sub (hI' s)).congr (Filter.Eventually.of_forall fun x => by
        simp only [Pi.sub_apply]; ring)
    calc ∑ k, (1 - ‖j (b k)‖ ^ 2) = ∫ x, ∑ k, (1 - wt x) * w'.nsq (e' (b k)).val x ∂ν := by
          rw [integral_finsetSum _ fun k _ => hI2 (b k)]
          exact Finset.sum_congr rfl fun k _ => h1 k
      _ ≤ ∫ x, B.indicator (fun _ => C ^ 2) x ∂ν := by
          refine integral_mono (integrable_finsetSum _ fun k _ => hI2 (b k))
            ((integrable_const _).indicator hBm) fun x => ?_
          simp only [← Finset.mul_sum]
          have h3 := sum_nsq_le e' hC b x
          have h4 : 0 ≤ ∑ k, w'.nsq (e' (b k)).val x :=
            Finset.sum_nonneg fun k _ => w'.nsq_nonneg _ x
          by_cases hx : x ∈ B
          · rw [indicator_of_mem hx]
            exact (mul_le_of_le_one_left h4 (by linarith [hw0 x])).trans h3
          · rw [indicator_of_notMem hx, hwB x hx, sub_self, zero_mul]
      _ = C ^ 2 * ν.real B := by
          rw [integral_indicator hBm, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ C ^ 2 * M := by gcongr

end Line

/-- The number of points of a divisor is at most its degree. -/
lemma card_support_le {X : Type} (D : X →₀ ℕ) : D.support.card ≤ D.degree := by
  rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun p hp => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hp)

/-- The conclusion for a given line `𝓛(-D)`, and Hilbert spaces for its holomorphic sections. -/
lemma of_reduced (S : SurfaceModel A) (hL : 1 ≤ S.L) {D : S.X →₀ ℕ}
    (Q : HolLine.Reduced S.w (S.h.scale (S.L ^ 2) S.L_pos) D)
    {U₀ V₀ : Type} [NormedAddCommGroup U₀] [InnerProductSpace ℂ U₀] [FiniteDimensional ℂ U₀]
    [NormedAddCommGroup V₀] [InnerProductSpace ℂ V₀] (eU : U₀ ≃ₗ[ℂ] HolLine.HolSpace Q.E')
    (hU : ∀ s t, ⟪s, t⟫_ℂ = ∫ x, Q.w'.ip (eU s).val (eU t).val x
      ∂(ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area))
    (eV : V₀ ≃ₗ[ℂ] HolLine.HolSpace Q.E'.sqK)
    (hV : ∀ s t, ⟪s, t⟫_ℂ = ∫ x, (Q.w'.sqK (S.h.scale (S.L ^ 2) S.L_pos)).ip (eV s).val (eV t).val x
      ∂(ENNReal.ofReal (2 * S.L ^ 2 / (2 * Real.pi)) • S.area))
    (T₀ : U₀ →ₗ[ℂ] U₀ →ₗ[ℂ] V₀)
    (hT : ∀ s t, (eV (T₀ s t)).val = HolLine.wronskian (eU s).val (eU t).val) {C : ℝ}
    (hCU : ∀ s x, Q.w'.nsq (eU s).val x ≤ (C * ‖s‖) ^ 2)
    (hCV : ∀ s x, (Q.w'.sqK (S.h.scale (S.L ^ 2) S.L_pos)).nsq (eV s).val x ≤ (C * ‖s‖) ^ 2)
    {k : ℕ} (hD : D.degree = k) {ρ c r : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hr : 0 < r)
    (hρC : C ^ 2 * (2 * (k * (2 * A ^ 2 * ρ ^ 2))) ≤ 1 / 2)
    (hwt : ∀ x, (∀ p ∈ D.support, ρ ≤ S.geom.dist S.L p x) → c ≤ Q.wt x)
    (hwt1 : ∀ x, (∀ p ∈ D.support, r ≤ S.geom.dist S.L p x) → Q.wt x = 1) :
    ∃ (j : U₀ →ₗ[ℂ] S.U) (J : V₀ →ₗ[ℂ] S.V),
        LinearMap.range j = S.vanish D ∧ (∀ s t, S.T (j s) (j t) = J (T₀ s t)) ∧
        (∀ s, ‖j s‖ ≤ ‖s‖) ∧
        (∀ φ : FockSpace U₀, Real.exp (-(C ^ 2 * (k * (2 * A ^ 2 * r ^ 2)) / (c / 2))) * ‖φ‖ ^ 2 ≤
          ‖wedgeMap j φ‖ ^ 2) ∧
        ∀ v, c ^ 2 / 2 * ‖v‖ ^ 2 ≤ ‖J v‖ ^ 2 := by
  have : IsFiniteMeasure S.area := S.h.finite_area S.isArea
  have : IsFiniteMeasure (ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area) :=
    S.area.smul_finite ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal (2 * S.L ^ 2 / (2 * Real.pi)) • S.area) :=
    S.area.smul_finite ENNReal.ofReal_ne_top
  have hP : D.support.card ≤ k := hD ▸ card_support_le D
  let j : U₀ →ₗ[ℂ] S.U := S.toU.symm.toLinearMap ∘ₗ Q.j ∘ₗ eU.toLinearMap
  let J : V₀ →ₗ[ℂ] S.V := S.toV.symm.toLinearMap ∘ₗ Q.J ∘ₗ eV.toLinearMap
  have hj (s : U₀) : S.toU (j s) = Q.j (eU s) := by simp [j]
  have hJ (v : V₀) : S.toV (J v) = Q.J (eV v) := by simp [J]
  have ha1 := area_discs_le S.isArea S.geom hL hP hρ
  have ha2 := area_discs_le S.isArea S.geom hL hP hr
  have hm1 := measurableSet_discs S.geom S.L D.support ρ
  have hm2 := measurableSet_discs S.geom S.L D.support r
  have h2 : (ENNReal.ofReal (2 * S.L ^ 2 / (2 * Real.pi)) • S.area).real
      (discs S.geom S.L D.support ρ) = 2 * (ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area).real
        (discs S.geom S.L D.support ρ) := by
    rw [measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    ring
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  obtain ⟨hj1, hj2, hj3⟩ := inclusion_bounds (j := j) S.toU S.innerU eU hU hCU
    Q.wt_nonneg Q.wt_le_one fun s x => by rw [hj]; exact Q.j_nsq (eU s) x
  obtain ⟨-, hJ2, -⟩ := inclusion_bounds (j := J) S.toV S.innerV eV hV hCV
    (fun x => sq_nonneg _) (fun x => pow_le_one₀ (Q.wt_nonneg x) (Q.wt_le_one x))
    fun v x => by rw [hJ]; exact Q.J_nsq (eV v) x
  have hjc := hj2 hm1 hc.le (by
    refine (mul_le_mul_of_nonneg_left ha1 hC2).trans (le_trans ?_ hρC)
    have : 0 ≤ C ^ 2 * (k * (2 * A ^ 2 * ρ ^ 2)) := by positivity
    linarith) fun x hx => hwt x (lt_of_notMem_discs hx)
  refine ⟨j, J, ?_, fun s t => ?_, hj1, ?_, ?_⟩
  · ext s
    constructor
    · rintro ⟨t, rfl⟩
      change S.toU (j t) ∈ S.E.vanish D
      rw [hj, ← Q.j_range]
      exact LinearMap.mem_range_self _ _
    · intro hs
      have hs' : S.toU s ∈ LinearMap.range Q.j := by rw [Q.j_range]; exact hs
      obtain ⟨t, ht⟩ := hs'
      refine ⟨eU.symm t, S.toU.injective ?_⟩
      rw [hj, eU.apply_symm_apply, ht]
  · refine S.toV.injective (HolLine.HolSpace.ext ?_)
    rw [S.T_eq, hJ, hj, hj]
    exact (Q.pair (eU s) (eU t) (eV (T₀ s t)) (hT s t)).symm
  · exact wedgeMap_norm_ge hj1 (half_pos hc) hjc (stdOrthonormalBasis ℂ U₀)
      (hj3 hm2 ha2 (fun x hx => hwt1 x (lt_of_notMem_discs hx)) _)
  · refine hJ2 hm1 (sq_nonneg c) ?_ fun x hx =>
      pow_le_pow_left₀ hc.le (hwt x (lt_of_notMem_discs hx)) 2
    rw [h2]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha1 zero_le_two) hC2).trans hρC

end Constrained

/-- **The constrained model.** The sections that vanish on `D` are the sections of a line for which the
gap theorem holds, and the norms are comparable, on the Fock space with a constant that does not
depend on the number of particles. -/
theorem exists_constrained (F2 : DbarL2Estimate) (A : ℝ) (k : ℕ) : ∃ c₁ c₂ L₀ δ₀ : ℝ, 0 < c₁ ∧
    0 < c₂ ∧ 1 ≤ L₀ ∧ 0 < δ₀ ∧ ∀ S : SurfaceModel A, L₀ ≤ S.L → S.Near δ₀ →
      ∀ D : S.X →₀ ℕ, D.degree = k →
      ∃ (S₀ : SurfaceModel A) (j : S₀.U →ₗ[ℂ] S.U) (J : S₀.V →ₗ[ℂ] S.V),
        LinearMap.range j = S.vanish D ∧ (∀ s t, S.T (j s) (j t) = J (S₀.T s t)) ∧
        (∀ s, ‖j s‖ ≤ ‖s‖) ∧
        (∀ φ : FockSpace S₀.U, c₁ * ‖φ‖ ^ 2 ≤ ‖wedgeMap j φ‖ ^ 2) ∧
        (∀ v, c₂ * ‖v‖ ^ 2 ≤ ‖J v‖ ^ 2) ∧
        ∀ φ : FockSpace S₀.U, (1 / 25) * (⟪φ, S₀.fockH φ⟫_ℂ).re ≤ ‖S₀.fockH φ‖ ^ 2 := by
  obtain ⟨C₀, L₁, hC₀, hL₁, H₁⟩ := nsq_le_norm A
  obtain ⟨L₂, δ₁, hL₂, hδ₁, H₂⟩ := surface_gap F2 A
  obtain ⟨C, hC, H₃⟩ := exists_reduced A k
  set δ : ℝ := min δ₁ (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₁ (by norm_num)
  -- the radius of the smoothing discs
  set R : ℝ := max 1 (2 * C / δ) with hRdef
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hRδ : C / R ^ 2 ≤ δ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 * C / δ ≤ R := le_max_right _ _
    rw [div_le_iff₀ hδ] at h1
    have h2 : R ≤ R ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hδ.le]
  obtain ⟨L₃, hL₃, H₄⟩ := H₃ R hR1
  -- the radius of the small discs
  set M : ℝ := C₀ ^ 2 * (2 * (k * (2 * A ^ 2))) with hMdef
  have hM : 0 ≤ M := by positivity
  set ρ : ℝ := 1 / (2 * (M + 1)) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρC : C₀ ^ 2 * (2 * (k * (2 * A ^ 2 * ρ ^ 2))) ≤ 1 / 2 := by
    have h1 : C₀ ^ 2 * (2 * (k * (2 * A ^ 2 * ρ ^ 2))) = M * ρ * ρ := by rw [hMdef]; ring
    have h2 : M * ρ ≤ 1 / 2 := by
      rw [hρdef, mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have h3 : ρ ≤ 1 := by
      rw [hρdef, div_le_one (by positivity)]; linarith
    rw [h1]
    nlinarith
  obtain ⟨c, hc, H₅⟩ := H₄ ρ hρ
  have hCR : 0 < C * R := mul_pos (one_pos.trans_le hC) hR0
  refine ⟨Real.exp (-(C₀ ^ 2 * (k * (2 * A ^ 2 * (C * R) ^ 2)) / (c / 2))), c ^ 2 / 2,
    max L₁ (max L₂ L₃), δ / 2, Real.exp_pos _, by positivity, hL₁.trans (le_max_left _ _),
    half_pos hδ, ?_⟩
  intro S hL hS D hD
  simp only [max_le_iff] at hL
  obtain ⟨hLa, hLb, hLc⟩ := hL
  have hL1 : 1 ≤ S.L := hL₁.trans hLa
  obtain ⟨Q, hQ, hQ1, hQc⟩ := H₅ S.X S.h S.area S.isArea S.geom S.L S.L_pos hLc S.E S.w _ _ hS D hD
  let S₀ : SurfaceModel A := SurfaceModel.ofLine S.isArea S.geom S.L S.L_pos hL1 Q.E' Q.w' hQ
  have hnear {t : ℝ} (ht : δ ≤ t) : S₀.Near t :=
    HolLine.JetLimit.curvIn_mono (w := Q.w') (by linarith) (by linarith) hQ
  obtain ⟨hU, hV⟩ := H₁ S₀ hLa (hnear (min_le_right _ _))
  obtain ⟨j, J, h1, h2, h3, h4, h5⟩ := Constrained.of_reduced S hL1 Q S₀.toU S₀.innerU S₀.toV
    S₀.innerV S₀.T S₀.T_eq hU hV hD hρ hc hCR hρC hQc hQ1
  exact ⟨S₀, j, J, h1, h2, h3, h4, h5, H₂ S₀ hLb (hnear (min_le_left _ _))⟩

end LaughlinSurface
