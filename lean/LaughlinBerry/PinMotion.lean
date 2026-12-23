-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Protect

@[expose] public section

/-!
# The motion of the pins

* `plot_smooth`: the ground projection is smooth in the flux and all ordered pins together, also through
  collisions.
* `exists_pinGen`: the generator of the motion of one pin is local at that pin.

For the smoothness the pins are taken one after another. Near a given configuration the projection to the
sections that vanish on the first `j + 1` pins is `B - lineProj (B φ)`, where `B` belongs to the first `j`
pins and `φ` is the average over circles of the Cauchy kernel divided by the zeros at the pins inside the
circles (`exists_step`). The vector `φ` is smooth in all pins, also where they meet. The energy is a
multilinear function of the operators that move the test vectors, with finitely many choices of the local
primitives of the fluxes, so it is smooth (`energy_family`). The gap then gives the smoothness of the
ground projection (`exists_local_smooth`).
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

namespace PinMotion

section Average

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The time average as a linear map of the operator. -/
def avgL (w : ℝ → ℂ) (hw : Integrable w) (H : F →L[ℂ] F) (hH : IsSelfAdjoint H) :
    (F →L[ℂ] F) →ₗ[ℂ] (F →L[ℂ] F) where
  toFun T := timeAvg w H T
  map_add' S T := by
    simp only [timeAvg]
    rw [← integral_add (Spectral.integrable_evolve hH S hw) (Spectral.integrable_evolve hH T hw)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [evolve, mul_add, add_mul, smul_add]
  map_smul' c T := by
    simp only [timeAvg, RingHom.id_apply]
    rw [← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [evolve, mul_smul_comm, smul_mul_assoc]
    rw [smul_comm]

/-- A linear condition that holds along a differentiable map holds for its derivative. -/
theorem deriv_cond {V G G' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] (Λ : G →L[ℝ] G') {f : V → G} {v : V}
    (hf : DifferentiableAt ℝ f v) (h : ∀ᶠ u in 𝓝 v, Λ (f u) = 0) (ξ : V) : Λ (fderiv ℝ f v ξ) = 0 := by
  have h1 := Λ.hasFDerivAt.comp v hf.hasFDerivAt
  have h2 : HasFDerivAt (Λ ∘ f) (0 : V →L[ℝ] G') v :=
    (hasFDerivAt_const (0 : G') v).congr_of_eventuallyEq h
  exact congrArg (fun T : V →L[ℝ] G' => T ξ) (h1.unique h2)

theorem deriv_selfAdjoint {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → F →L[ℂ] F} {v : V}
    (hf : DifferentiableAt ℝ f v) (h : ∀ᶠ u in 𝓝 v, IsSelfAdjoint (f u)) (ξ : V) :
    IsSelfAdjoint (fderiv ℝ f v ξ) := by
  have h1 := deriv_cond (((starL' ℝ : (F →L[ℂ] F) ≃L[ℝ] (F →L[ℂ] F)) : (F →L[ℂ] F) →L[ℝ] (F →L[ℂ] F)) -
    ContinuousLinearMap.id ℝ (F →L[ℂ] F)) hf (h.mono fun u hu => by
      change star (f u) - f u = 0
      rw [hu.star_eq, sub_self]) ξ
  exact sub_eq_zero.1 h1

theorem deriv_keeps {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → F →L[ℂ] F} {v : V}
    {S : Submodule ℂ F} (hS : IsClosed (S : Set F))
    (hf : DifferentiableAt ℝ f v) (h : ∀ᶠ u in 𝓝 v, Keeps S (f u)) (ξ : V) :
    Keeps S (fderiv ℝ f v ξ) := by
  obtain ⟨E, hE, hE1, hE2⟩ := Spectral.exists_proj hS
  have h1 := deriv_cond (((ContinuousLinearMap.mul ℂ (F →L[ℂ] F)) E -
    (ContinuousLinearMap.mul ℂ (F →L[ℂ] F)).flip E).restrictScalars ℝ) hf (h.mono fun u hu => by
      have h2 := ((Spectral.keeps_iff hE hE1 hE2).1 hu).eq
      change E * f u - f u * E = 0
      rw [h2, sub_self]) ξ
  exact (Spectral.keeps_iff hE hE1 hE2).2 (sub_eq_zero.1 h1)

theorem Keeps.sub {S : Submodule ℂ F} {A B : F →L[ℂ] F} (hA : Keeps S A) (hB : Keeps S B) :
    Keeps S (A - B) := fun ψ hψ => ⟨S.sub_mem (hA ψ hψ).1 (hB ψ hψ).1, by
      rw [map_sub]; exact S.sub_mem (hA ψ hψ).2 (hB ψ hψ).2⟩

end Average

end PinMotion


namespace PinMotion

/-! ### Phases of the primitives as a smooth family of operators -/

section Phase

variable {X : Type} [MeasurableSpace X] {ν : Measure X}

/-- The exponential of a multiplication operator is the multiplication by the exponential. -/
theorem isMult_exp {m : X → ℂ} {Q : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hQ : IsMult m Q) :
    IsMult (fun x => exp (m x)) (NormedSpace.exp Q) := by
  intro f
  let S : ℕ → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := fun n => ∑ i ∈ Finset.range n, ((i.factorial : ℂ)⁻¹) • Q ^ i
  have h1 : Filter.Tendsto S Filter.atTop (𝓝 (NormedSpace.exp Q)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) Q).tendsto_sum_nat
  have h2 : Filter.Tendsto (fun n => S n f) Filter.atTop (𝓝 (NormedSpace.exp Q f)) :=
    ((ContinuousLinearMap.apply ℂ (Lp ℂ 2 ν) f).continuous.tendsto _).comp h1
  have hpow (i : ℕ) : (Q ^ i) f =ᵐ[ν] fun x => m x ^ i * f x := by
    induction i with
    | zero => exact Filter.Eventually.of_forall fun x => by simp
    | succ i ih =>
      have h3 : (Q ^ (i + 1)) f = Q ((Q ^ i) f) := by rw [pow_succ']; rfl
      rw [h3]
      filter_upwards [hQ ((Q ^ i) f), ih] with x e1 e2
      rw [e1, e2, pow_succ']
      ring
  have hS (n : ℕ) : S n f =ᵐ[ν] fun x => (∑ i ∈ Finset.range n, ((i.factorial : ℂ)⁻¹) • m x ^ i) * f x := by
    induction n with
    | zero =>
      filter_upwards [Lp.coeFn_zero ℂ 2 ν] with x hx
      simp only [S, Finset.range_zero, Finset.sum_empty, zero_mul]
      exact hx
    | succ n ih =>
      have h3 : S (n + 1) f = S n f + ((n.factorial : ℂ)⁻¹) • (Q ^ n) f := by
        simp only [S, Finset.sum_range_succ]; rfl
      rw [h3]
      filter_upwards [Lp.coeFn_add (S n f) (((n.factorial : ℂ)⁻¹) • (Q ^ n) f),
        Lp.coeFn_smul ((n.factorial : ℂ)⁻¹) ((Q ^ n) f), hpow n, ih] with x e1 e2 e3 e4
      rw [e1, Pi.add_apply, e2, Pi.smul_apply, e3, e4, Finset.sum_range_succ]
      simp only [smul_eq_mul]
      ring
  obtain ⟨ns, hns, h3⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
  filter_upwards [h3, ae_all_iff.2 hS] with x e1 e2
  have h4 : Filter.Tendsto (fun n => (∑ i ∈ Finset.range n, ((i.factorial : ℂ)⁻¹) • m x ^ i) * f x)
      Filter.atTop (𝓝 (exp (m x) * f x)) := by
    have h5 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (m x)).tendsto_sum_nat
    rw [← Complex.exp_eq_exp_ℂ] at h5
    exact h5.mul_const _
  refine tendsto_nhds_unique e1 ?_
  simp only [e2]
  exact h4.comp hns.tendsto_atTop

/-- The multiplications by the phases `exp (2πi ∑ tᵢ θᵢ)` form a smooth family of operators. -/
theorem exists_phaseOp {n : ℕ} {θ : Fin n → X → ℝ} (hθ : ∀ i, Measurable (θ i)) {C : ℝ}
    (hC : ∀ i x, |θ i x| ≤ C) : ∃ E : (Fin n → ℝ) → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, ContDiff ℝ ∞ E ∧
      ∀ t u, IsPhase (fun x => ∑ i, t i * θ i x) u (E t u) := by
  have h1 (i : Fin n) : ∃ Q : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, IsMult (fun x => 2 * Real.pi * I * θ i x) Q := by
    refine exists_isMult (B := 2 * Real.pi * C) ((measurable_ofReal.comp (hθ i)).const_mul _) fun x => ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    have h2 : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
      simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left (hC i x) (by positivity)
  choose Q hQ using h1
  have hsum (t : Fin n → ℝ) : IsMult (fun x => 2 * Real.pi * I * ((∑ i, t i * θ i x : ℝ) : ℂ))
      (∑ i, t i • Q i) := by
    intro f
    have e1 : (∑ i, t i • Q i) f = ∑ i, (t i : ℂ) • Q i f := by
      rw [_root_.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [_root_.smul_apply]
      exact (Complex.coe_smul (t i) (Q i f)).symm
    rw [e1]
    filter_upwards [ae_all_iff.2 fun i => hQ i f,
      ae_all_iff.2 fun i => Lp.coeFn_smul (t i : ℂ) (Q i f),
      Solve.lp_sum_coe fun i => (t i : ℂ) • Q i f] with x h2 h3 h4
    rw [h4]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h3 i, Pi.smul_apply, h2 i, smul_eq_mul]
    ring
  refine ⟨fun t => NormedSpace.exp (∑ i, t i • Q i), ?_, fun t u => isMult_exp (hsum t) u⟩
  have h2 : ContDiff ℝ ∞ (NormedSpace.exp : (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) → _) :=
    contDiff_iff_contDiffAt.2 fun Q => (NormedSpace.exp_analytic (𝕂 := ℝ) Q).contDiffAt
  exact h2.comp (ContDiff.sum fun i _ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight (Q i)).contDiff)

end Phase

end PinMotion

namespace PinMotion

/-! ### The energy as a smooth function of the operators that move the test vectors -/

section Energy

/-- The integral of a bounded measurable family of multilinear maps is smooth. -/
theorem contDiff_integral_mul {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {n : ℕ} {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] (G : Y → ContinuousMultilinearMap ℝ (fun _ : Fin n => E₁) E₂)
    (hG : ∀ S, AEStronglyMeasurable (fun y => G y S) ν) {C : ℝ} (hC : ∀ y, ‖G y‖ ≤ C) :
    ContDiff ℝ ∞ fun S : Fin n → E₁ => ∫ y, G y S ∂ν := by
  have hle (S : Fin n → E₁) (y : Y) : ‖G y S‖ ≤ C * ∏ i, ‖S i‖ :=
    ((G y).le_opNorm S).trans (mul_le_mul_of_nonneg_right (hC y) (by positivity))
  have hi (S : Fin n → E₁) : Integrable (fun y => G y S) ν :=
    Integrable.of_bound (hG S) (C * ∏ i, ‖S i‖) (Filter.Eventually.of_forall (hle S))
  let Φ : MultilinearMap ℝ (fun _ : Fin n => E₁) E₂ :=
    { toFun := fun S => ∫ y, G y S ∂ν
      map_update_add' := by
        intro _ S i u v
        rw [← integral_add (hi _) (hi _)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun y => (G y).map_update_add S i u v)
      map_update_smul' := by
        intro _ S i c u
        rw [← integral_smul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun y => (G y).map_update_smul S i c u) }
  have hΦ (S : Fin n → E₁) : ‖Φ S‖ ≤ C * ν.real univ * ∏ i, ‖S i‖ := by
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (hle S))).trans_eq ?_
    ring
  exact (Φ.mkContinuous _ hΦ).contDiff

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep E F)

/-- The annihilator of a vector, as a real linear map. -/
def aL : E →L[ℝ] F →L[ℂ] F := LinearMap.mkContinuous
  { toFun := fun u => W.a u
    map_add' := fun u v => map_add W.a u v
    map_smul' := fun c u => by
      have h1 := W.a.map_smulₛₗ (c : ℂ) u
      rw [conj_ofReal] at h1
      exact h1 } 1 fun u => by rw [one_mul]; exact FockAlg.norm_a_le W u

/-- The creator of a vector, as a real linear map. -/
def crL : E →L[ℝ] F →L[ℂ] F := LinearMap.mkContinuous
  { toFun := fun u => W.cr u
    map_add' := fun u v => by
      simp only [FockRep.cr, map_add]
    map_smul' := fun c u => by
      have h1 := Transfer.crW_smul W (c : ℂ) u
      exact h1 } 1 fun u => by
        rw [one_mul]
        exact (FockAlg.norm_cr_eq W u).trans_le (FockAlg.norm_a_le W u)

theorem aL_apply (u : E) : aL W u = W.a u := rfl

theorem crL_apply (u : E) : crL W u = W.cr u := rfl

theorem norm_aL : ‖aL W‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_crL : ‖crL W‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The evaluation at a vector. -/
def evL (u : E) : (E →L[ℂ] E) →L[ℝ] E := (ContinuousLinearMap.apply ℂ E u).restrictScalars ℝ

theorem evL_apply (u : E) (S : E →L[ℂ] E) : evL u S = S u := rfl

theorem norm_evL (u : E) : ‖evL u‖ ≤ ‖u‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun S => by
    rw [evL_apply, mul_comm]; exact S.le_opNorm u

/-- **The energy** of the vectors `S τ₀`, `S τ₁` is a smooth function of the operator `S`. -/
theorem energy_smooth {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {τ : Fin 2 → Y → E} (hτ : ∀ i, StronglyMeasurable (τ i)) {C : ℝ} (hC : ∀ i y, ‖τ i y‖ ≤ C) :
    ContDiff ℝ ∞ fun S : E →L[ℂ] E => ∫ y, energyAt W (S (τ 0 y)) (S (τ 1 y)) ∂ν := by
  -- a product of creators and annihilators
  have key (n : ℕ) (Λ : Fin n → E →L[ℝ] F →L[ℂ] F) (hΛ : ∀ i, ‖Λ i‖ ≤ 1) (σ : Fin n → Fin 2) :
      ContDiff ℝ ∞ fun S : Fin n → E →L[ℂ] E =>
        ∫ y, (List.ofFn fun i => Λ i (S i (τ (σ i) y))).prod ∂ν := by
    let G : Y → ContinuousMultilinearMap ℝ (fun _ : Fin n => E →L[ℂ] E) (F →L[ℂ] F) := fun y =>
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n (F →L[ℂ] F)).compContinuousLinearMap
        fun i => (Λ i).comp (evL (τ (σ i) y))
    have hG (y : Y) (S : Fin n → E →L[ℂ] E) :
        G y S = (List.ofFn fun i => Λ i (S i (τ (σ i) y))).prod := by
      simp only [G, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply]
      rfl
    have h1 := contDiff_integral_mul (ν := ν) G (fun S => ?_)
      (C := ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ n (F →L[ℂ] F)‖ * ∏ _i : Fin n, C) fun y => ?_
    · simpa only [hG] using h1
    · have h2 (i : Fin n) : StronglyMeasurable fun y => Λ i (S i (τ (σ i) y)) :=
        (Λ i).continuous.comp_stronglyMeasurable ((S i).continuous.comp_stronglyMeasurable (hτ _))
      have h3 := List.aestronglyMeasurable_fun_prod (μ := ν)
        (List.ofFn fun (i : Fin n) (y : Y) => Λ i (S i (τ (σ i) y))) fun f hf => by
          obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hf
          exact (h2 i).aestronglyMeasurable
      simp only [List.map_ofFn] at h3
      simp only [hG]
      exact h3
    · refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_)
        (norm_nonneg _)
      calc ‖(Λ i).comp (evL (τ (σ i) y))‖ ≤ ‖Λ i‖ * ‖evL (τ (σ i) y)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * C := mul_le_mul (hΛ i) ((norm_evL _).trans (hC _ _))
            (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
        _ = C := one_mul C
  have hdiag (n : ℕ) : ContDiff ℝ ∞ fun S : E →L[ℂ] E => (fun _ : Fin n => S) :=
    contDiff_pi.2 fun _ => contDiff_id
  have h4 := (key 4 ![crL W, crL W, aL W, aL W]
    (by intro i; fin_cases i <;> simp [norm_aL, norm_crL]) ![0, 1, 1, 0]).comp (hdiag 4)
  have h2 := (key 2 ![crL W, aL W]
    (by intro i; fin_cases i <;> simp [norm_aL, norm_crL]) ![0, 0]).comp (hdiag 2)
  have hm (S : E →L[ℂ] E) (i : Fin 2) : StronglyMeasurable fun y => S (τ i y) :=
    S.continuous.comp_stronglyMeasurable (hτ i)
  have hb (S : E →L[ℂ] E) (i : Fin 2) (y : Y) : ‖S (τ i y)‖ ≤ ‖S‖ * C :=
    (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC i y) (norm_nonneg _))
  have na (u : E) : ‖W.a u‖ ≤ ‖u‖ := FockAlg.norm_a_le W u
  have nc (u : E) : ‖W.cr u‖ ≤ ‖u‖ := (FockAlg.norm_cr_eq W u).trans_le (na u)
  have h5 := (h4.const_smul (2 : ℝ)).sub h2
  refine Eq.mpr (congrArg (ContDiff ℝ ∞) (funext fun S => ?_)) h5
  simp only [Function.comp_apply]
  rw [← integral_smul, ← integral_sub]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [energyAt, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    change (2 : ℂ) • (W.cr (S (τ 0 y)) * W.cr (S (τ 1 y)) * W.a (S (τ 1 y)) * W.a (S (τ 0 y))) -
      W.cr (S (τ 0 y)) * W.a (S (τ 0 y)) = (2 : ℝ) • (W.cr (S (τ 0 y)) * (W.cr (S (τ 1 y)) *
        (W.a (S (τ 1 y)) * W.a (S (τ 0 y))))) - W.cr (S (τ 0 y)) * W.a (S (τ 0 y))
    rw [mul_assoc, mul_assoc]
    congr 1
  · refine Integrable.smul (2 : ℝ) ?_
    refine Integrable.of_bound (C := ‖S‖ * C * (‖S‖ * C * (‖S‖ * C * (‖S‖ * C)))) ?_
      (Filter.Eventually.of_forall fun y => ?_)
    · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      exact ((FockAlg.measurable_cr (W := W) (hm S 0)).mul ((FockAlg.measurable_cr (W := W) (hm S 1)).mul
        ((FockAlg.measurable_a (W := W) (hm S 1)).mul (FockAlg.measurable_a (W := W) (hm S 0))))).aestronglyMeasurable
    · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      have hn : 0 ≤ ‖S‖ * C := (norm_nonneg _).trans (hb S 0 y)
      refine (norm_mul_le _ _).trans (mul_le_mul ((nc _).trans (hb S 0 y)) ?_ (norm_nonneg _) hn)
      refine (norm_mul_le _ _).trans (mul_le_mul ((nc _).trans (hb S 1 y)) ?_ (norm_nonneg _) hn)
      exact (norm_mul_le _ _).trans
        (mul_le_mul ((na _).trans (hb S 1 y)) ((na _).trans (hb S 0 y)) (norm_nonneg _) hn)
  · refine Integrable.of_bound (C := ‖S‖ * C * (‖S‖ * C)) ?_
      (Filter.Eventually.of_forall fun y => ?_)
    · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      exact ((FockAlg.measurable_cr (W := W) (hm S 0)).mul
        (FockAlg.measurable_a (W := W) (hm S 0))).aestronglyMeasurable
    · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      have hn : 0 ≤ ‖S‖ * C := (norm_nonneg _).trans (hb S 0 y)
      exact (norm_mul_le _ _).trans
        (mul_le_mul ((nc _).trans (hb S 0 y)) ((na _).trans (hb S 0 y)) (norm_nonneg _) hn)

end Energy

end PinMotion

namespace PinMotion

/-! ### Primitives on physical balls, with finitely many choices -/

section Prims

variable {R : RefSurface} {A : ℝ}

theorem dbarC_sum {n : ℕ} {ψ : Fin n → ℂ → ℝ} {z : ℂ} (h : ∀ i, DifferentiableAt ℝ (ψ i) z)
    (t : Fin n → ℝ) : dbarC (fun ζ => ((∑ i, t i * ψ i ζ : ℝ) : ℂ)) z =
      ∑ i, (t i : ℂ) * dbarC (fun ζ => (ψ i ζ : ℂ)) z := by
  have h1 (i : Fin n) : HasFDerivAt (fun ζ => (ψ i ζ : ℂ)) (fderiv ℝ (fun ζ => (ψ i ζ : ℂ)) z) z :=
    (ofRealCLM.differentiableAt.comp z (h i)).hasFDerivAt
  have h2 : HasFDerivAt (fun ζ => ((∑ i, t i * ψ i ζ : ℝ) : ℂ))
      (∑ i, t i • fderiv ℝ (fun ζ => (ψ i ζ : ℂ)) z) z := by
    refine (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (h1 i).const_smul (t i)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ζ => ?_)
    push_cast
    rfl
  rw [dbarC, h2.fderiv]
  simp only [_root_.sum_apply, _root_.smul_apply, real_smul, dbarC, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The physical distance from a point is continuous. -/
theorem dist_continuous (M : MagLine R A) (o : R.X) : Continuous fun y => M.dist.r o y :=
  continuous_const.mul ((SurfNet.continuous_sqrt_D M.geom).comp (Continuous.prodMk_right o))

/-- **Primitives.** At large `L` finitely many closed forms have primitives on the physical balls of radius
`ρ`, with finitely many choices of the primitive, which depend measurably on the centre of the ball. -/
theorem exists_prims (R : RefSurface) (A : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧
    ∀ M : MagLine R A, L₀ ≤ M.L → ∀ {m : ℕ} (c : Fin m → closedForms R.X),
      ∃ (K : Type) (_ : Fintype K) (κ : R.X → K) (θ : K → Fin m → R.X → ℝ) (C : ℝ),
        (∀ k, MeasurableSet (κ ⁻¹' {k})) ∧ (∀ k i, Measurable (θ k i)) ∧ (∀ k i x, |θ k i x| ≤ C) ∧
        ∀ (y : R.X) (t : Fin m → ℝ),
          M.PrimNear (∑ i, t i • c i) y ρ fun x => ∑ i, t i * θ (κ y) i x := by
  classical
  obtain ⟨K₀, _, ch, C₀, L₀, hh, hd, -, hL₀, H⟩ := TestVec.exists_fixedCharts R A (ρ + 1)
  refine ⟨L₀, hL₀, fun M hM m c => ?_⟩
  choose k hks hkb Hx using H M hM
  let B : R.X → Set R.X := fun o => {y | M.dist.r o y < 1}
  have hBo (o : R.X) : IsOpen (B o) := isOpen_lt (dist_continuous M o) continuous_const
  have hBm (o : R.X) : o ∈ B o := by
    change M.dist.r o o < 1
    rw [M.dist.self]; exact one_pos
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover B fun o _ => (hBo o).mem_nhds (hBm o)
  obtain ⟨κ, hκ, hκm⟩ := JetAux.exists_choice (K := t) (fun o => B o)
    (fun o => (hBo o).measurableSet) fun x => by
      obtain ⟨o, ho, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      exact ⟨⟨o, ho⟩, hx⟩
  have h3 (o : R.X) : Metric.ball (0 : ℂ) 3 ⊆ (ch (k o)).target :=
    Metric.ball_subset_closedBall.trans (hd _)
  choose ψ hψ0 hψs hψd using fun (o : R.X) (i : Fin m) =>
    LineData.exists_primitive (c i) (hh (k o)) (z₀ := 0) (r := 3) (by norm_num) (h3 o)
  have h23 : Metric.closedBall (0 : ℂ) 2 ⊆ Metric.ball 0 3 := Metric.closedBall_subset_ball (by norm_num)
  have hbd (o : R.X) (i : Fin m) : ∃ C, ∀ z ∈ Metric.closedBall (0 : ℂ) 2, ‖ψ o i z‖ ≤ C :=
    (isCompact_closedBall 0 2).exists_bound_of_continuousOn ((hψs o i).continuousOn.mono h23)
  choose C hC using hbd
  obtain ⟨C₁, hC₁⟩ := (Set.finite_range fun p : t × Fin m => C p.1 p.2).bddAbove
  have hC₁' (o : t) (i : Fin m) : C o i ≤ C₁ := hC₁ ⟨(o, i), rfl⟩
  let D : R.X → Set R.X := fun o => (ch (k o)).source ∩ ch (k o) ⁻¹' Metric.ball 0 2
  have hDo (o : R.X) : IsOpen (D o) := (ch (k o)).isOpen_inter_preimage Metric.isOpen_ball
  let θ : t → Fin m → R.X → ℝ := fun o i => (D o).piecewise (fun x => ψ o i (ch (k o) x)) fun _ => 0
  have hθD (o : t) (i : Fin m) {x : R.X} (hx : x ∈ D o) : θ o i x = ψ o i (ch (k o) x) :=
    piecewise_eq_of_mem _ _ _ hx
  have hb23 : Metric.ball (0 : ℂ) 2 ⊆ Metric.ball 0 3 := Metric.ball_subset_closedBall.trans h23
  have hθO (o : t) (i : Fin m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 2) :
      θ o i ((ch (k o)).symm z) = ψ o i z := by
    have h4 := h3 o (hb23 hz)
    rw [hθD o i ⟨(ch (k o)).map_target h4, by rw [mem_preimage, (ch (k o)).right_inv h4]; exact hz⟩,
      (ch (k o)).right_inv h4]
  have hmeas (o : t) (i : Fin m) : Measurable (θ o i) := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const (hDo o).measurableSet
    exact ((hψs o i).continuousOn.mono hb23).comp ((ch (k o)).continuousOn.mono inter_subset_left)
      fun x hx => hx.2
  refine ⟨t, inferInstance, κ, θ, max C₁ 0, hκm, hmeas, fun o i x => ?_, fun y s => ?_⟩
  · by_cases hx : x ∈ D o
    · rw [hθD o i hx]
      exact ((hC o i _ (Metric.ball_subset_closedBall hx.2)).trans (hC₁' o i)).trans (le_max_left _ _)
    · have h4 : θ o i x = 0 := piecewise_eq_of_notMem _ _ _ hx
      rw [h4, abs_zero]
      exact le_max_right _ _
  · set o := κ y with ho
    have hoy : M.dist.r o y < 1 := hκ y
    have hin (x : R.X) (hx : M.dist.r o x ≤ ρ + 1) : x ∈ D o := by
      obtain ⟨h4, -, h5⟩ := Hx o x hx
      have h6 := mem_ball_zero_iff.1 (hkb o)
      refine ⟨h4, mem_ball_zero_iff.2 ?_⟩
      have h7 := norm_add_le (ch (k o) x - ch (k o) o) (ch (k o) o)
      rw [sub_add_cancel] at h7
      linarith
    have hy := hin y (by linarith)
    refine ⟨Finset.measurable_sum _ fun i _ => (hmeas o i).const_mul _, ch (k o), Metric.ball 0 2,
      hh _, Metric.isOpen_ball, convex_ball _ _, hb23.trans (h3 o), hy.1, hy.2, fun x hx => ?_, ?_, ?_⟩
    · refine hin x ?_
      have := M.dist.tri o y x
      linarith
    · have h4 : ContDiffOn ℝ ∞ (fun z => ∑ i, s i * ψ o i z) (Metric.ball 0 2) :=
        ContDiffOn.sum fun i _ => contDiffOn_const.mul ((hψs o i).mono hb23)
      exact h4.congr fun z hz => Finset.sum_congr rfl fun i _ => by rw [hθO o i hz]
    · intro z hz
      have h4 : dbarC (fun ζ => ((∑ i, s i * θ o i ((ch (k o)).symm ζ) : ℝ) : ℂ)) z =
          dbarC (fun ζ => ((∑ i, s i * ψ o i ζ : ℝ) : ℂ)) z := by
        refine dbarC_congr ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with q hq
        simp only [hθO o _ hq]
      rw [h4, dbarC_sum fun i => ((hψs o i).contDiffAt
        (Metric.isOpen_ball.mem_nhds (hb23 hz))).differentiableAt (by simp)]
      rw [TestVec.sum_apply_chart]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hψd o i z (hb23 hz)]

end Prims

end PinMotion

namespace PinMotion

/-! ### The kernels of the pins as a smooth family of vectors -/

section Kernel

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A product of multiplication operators. -/
theorem isMult_mul {X : Type} [MeasurableSpace X] {ν : Measure X} {m m' : X → ℂ}
    {S T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hS : IsMult m S) (hT : IsMult m' T) :
    IsMult (fun x => m x * m' x) (S * T) := by
  intro f
  change S (T f) =ᵐ[ν] _
  filter_upwards [hS (T f), hT f] with x h1 h2
  rw [h1, h2, mul_assoc]

/-- A multiplication operator is determined by the function. -/
theorem isMult_unique {X : Type} [MeasurableSpace X] {ν : Measure X} {m m' : X → ℂ}
    {S T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hS : IsMult m S) (hT : IsMult m' T) (h : ∀ x, m x = m' x) :
    S = T := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [hS f, hT f] with x h1 h2
  rw [h1, h2, h]

theorem isMult_one {X : Type} [MeasurableSpace X] {ν : Measure X} :
    IsMult (fun _ => 1) (1 : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) := fun f =>
  Filter.Eventually.of_forall fun x => (one_mul (f x)).symm

/-- Applying a smooth family of operators to a smooth family of vectors. -/
theorem contDiffOn_apply {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {O : Set V}
    {T : V → E →L[ℂ] E} {u : V → E} (hT : ContDiffOn ℝ ∞ T O) (hu : ContDiffOn ℝ ∞ u O) :
    ContDiffOn ℝ ∞ (fun v => T v (u v)) O :=
  ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).contDiff.comp_contDiffOn hT).clm_apply hu

/-- The multiplication by `1 / conj (c - z)` on a set where `|c - z|` is bounded below depends smoothly on
the number `z`. -/
theorem exists_resolvent {X : Type} [MeasurableSpace X] {ν : Measure X} {c : X → ℂ} (hc : Measurable c)
    {S : Set X} (hS : MeasurableSet S) {B : ℝ} (hB : ∀ x ∈ S, ‖c x‖ ≤ B) {O : Set V} (hO : IsOpen O)
    {z : V → ℂ} (hz : ContDiffOn ℝ ∞ z O) {ε : ℝ} (hε : 0 < ε) (h : ∀ v ∈ O, ∀ x ∈ S, ε ≤ ‖c x - z v‖) :
    ∃ T : V → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, ContDiffOn ℝ ∞ T O ∧
      ∀ v ∈ O, IsMult (S.indicator fun x => (conj (c x - z v))⁻¹) (T v) := by
  classical
  have hcc : Measurable fun x => conj (c x) := continuous_conj.measurable.comp hc
  obtain ⟨Q, hQ⟩ := exists_isMult (ν := ν) (m := S.piecewise (fun x => conj (c x)) fun _ => 1)
    (hcc.piecewise hS measurable_const) (B := max B 1) fun x => by
      by_cases hx : x ∈ S
      · rw [piecewise_eq_of_mem _ _ _ hx, RCLike.norm_conj]
        exact (hB x hx).trans (le_max_left _ _)
      · rw [piecewise_eq_of_notMem _ _ _ hx, norm_one]
        exact le_max_right _ _
  obtain ⟨J, hJ⟩ := exists_isMult (ν := ν) (m := S.indicator fun _ => (1 : ℂ))
    (measurable_const.indicator hS) (B := 1) fun x => by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, norm_one]
      · rw [indicator_of_notMem hx, norm_zero]; exact zero_le_one
  let G : V → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := fun v => Q - conj (z v) • J
  have hG (v : V) : IsMult (S.piecewise (fun x => conj (c x - z v)) fun _ => 1) (G v) := by
    intro f
    change (Q f - conj (z v) • J f : Lp ℂ 2 ν) =ᵐ[ν] _
    filter_upwards [hQ f, hJ f, Lp.coeFn_sub (Q f) (conj (z v) • J f), Lp.coeFn_smul (conj (z v)) (J f)]
      with x h1 h2 h3 h4
    rw [h3, Pi.sub_apply, h4, Pi.smul_apply, h1, h2, smul_eq_mul]
    by_cases hx : x ∈ S
    · rw [piecewise_eq_of_mem _ _ _ hx, piecewise_eq_of_mem _ _ _ hx, indicator_of_mem hx, map_sub]
      ring
    · rw [piecewise_eq_of_notMem _ _ _ hx, piecewise_eq_of_notMem _ _ _ hx, indicator_of_notMem hx]
      ring
  have hne (v : V) (hv : v ∈ O) (x : X) (hx : x ∈ S) : conj (c x - z v) ≠ 0 := by
    rw [← norm_pos_iff, RCLike.norm_conj]
    exact hε.trans_le (h v hv x hx)
  have hinv (v : V) (hv : v ∈ O) : ∃ N : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν,
      IsMult (S.piecewise (fun x => (conj (c x - z v))⁻¹) fun _ => 1) N ∧ G v * N = 1 ∧ N * G v = 1 := by
    obtain ⟨N, hN⟩ := exists_isMult (ν := ν)
      (m := S.piecewise (fun x => (conj (c x - z v))⁻¹) fun _ => 1)
      (Measurable.piecewise hS (continuous_conj.measurable.comp (hc.sub_const _)).inv measurable_const)
      (B := max ε⁻¹ 1) fun x => by
        by_cases hx : x ∈ S
        · rw [piecewise_eq_of_mem _ _ _ hx, norm_inv, RCLike.norm_conj]
          exact (inv_anti₀ hε (h v hv x hx)).trans (le_max_left _ _)
        · rw [piecewise_eq_of_notMem _ _ _ hx, norm_one]
          exact le_max_right _ _
    refine ⟨N, hN, isMult_unique (isMult_mul (hG v) hN) isMult_one fun x => ?_,
      isMult_unique (isMult_mul hN (hG v)) isMult_one fun x => ?_⟩
    all_goals
      by_cases hx : x ∈ S
      · rw [piecewise_eq_of_mem _ _ _ hx, piecewise_eq_of_mem _ _ _ hx]
        first
        | exact mul_inv_cancel₀ (hne v hv x hx)
        | exact inv_mul_cancel₀ (hne v hv x hx)
      · rw [piecewise_eq_of_notMem _ _ _ hx, piecewise_eq_of_notMem _ _ _ hx, one_mul]
  refine ⟨fun v => Ring.inverse (G v) * J, fun v hv => ?_, fun v hv => ?_⟩
  · refine ContDiffAt.contDiffWithinAt ?_
    have h1 : ContDiffAt ℝ ∞ z v := hz.contDiffAt (hO.mem_nhds hv)
    let Λ : ℂ →L[ℝ] Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
      (((ContinuousLinearMap.id ℂ ℂ).smulRight J).restrictScalars ℝ).comp (conjCLE : ℂ →L[ℝ] ℂ)
    have h2 : ContDiffAt ℝ ∞ G v := contDiffAt_const.sub (Λ.contDiff.contDiffAt.comp v h1)
    obtain ⟨N, -, h3, h4⟩ := hinv v hv
    exact (GapSmooth.contDiffAt_inverse h2 ⟨⟨G v, N, h3, h4⟩, rfl⟩).mul contDiffAt_const
  · obtain ⟨N, hN, h3, h4⟩ := hinv v hv
    have h5 : Ring.inverse (G v) = N := by
      have h6 := Ring.inverse_unit (⟨G v, N, h3, h4⟩ : (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)ˣ)
      exact h6
    change IsMult _ (Ring.inverse (G v) * J)
    rw [h5]
    intro f
    filter_upwards [isMult_mul hN hJ f] with x hx
    rw [hx]
    congr 1
    by_cases hxS : x ∈ S
    · rw [piecewise_eq_of_mem _ _ _ hxS, indicator_of_mem hxS, indicator_of_mem hxS, mul_one]
    · rw [indicator_of_notMem hxS, indicator_of_notMem hxS, mul_zero]

variable {R : RefSurface} {A : ℝ} {M : MagLine R A} {R₀ : ℝ} {o : R.X}

/-- **The kernel of a pin** near other pins `z i`, `i ∈ T`, depends smoothly on all pins. -/
theorem exists_kernel_family (P : HolLine.PhysFrame M.w M.h M.L 1 R₀ (1 / 4) o) {r₀ : ℝ} (hr₀ : 2 ≤ r₀)
    {O : Set V} (hO : IsOpen O) {T : Finset ℕ} {z : ℕ → V → ℂ} (hz : ∀ i ∈ T, ContDiffOn ℝ ∞ (z i) O)
    (hzb : ∀ i ∈ T, ∀ v ∈ O, ‖z i v‖ < r₀ - 1 / 2) {ζ : V → ℂ} (hζ : ContDiffOn ℝ ∞ ζ O)
    (hζ1 : ∀ v ∈ O, ‖ζ v‖ < 1) : ∃ ℓ : V → M.Space, ContDiffOn ℝ ∞ ℓ O ∧ ∀ v ∈ O,
      ℓ v =ᵐ[M.ν] fun x => conj (PinVec.ker P r₀ (PinVec.zeros T (fun i => z i v) fun _ => 1) x *
        (PinVec.coord P x / (PinVec.coord P x - ζ v))) := by
  classical
  have hcm := PinVec.coord_measurable P
  set S : Set R.X := {x | |‖PinVec.coord P x‖ - r₀| < 1 / 4} with hSdef
  have hS : MeasurableSet S :=
    measurableSet_lt ((hcm.norm.sub_const _).abs) measurable_const
  have hSB (x : R.X) (hx : x ∈ S) : ‖PinVec.coord P x‖ ≤ r₀ + 1 / 4 := by
    have := (abs_lt.1 (show |‖PinVec.coord P x‖ - r₀| < 1 / 4 from hx)).2
    linarith
  have hSl (x : R.X) (hx : x ∈ S) : r₀ - 1 / 4 < ‖PinVec.coord P x‖ := by
    have := (abs_lt.1 (show |‖PinVec.coord P x‖ - r₀| < 1 / 4 from hx)).1
    linarith
  -- the factors of the other pins
  have hprod : ∀ T' : Finset ℕ, T' ⊆ T → ∃ E : V → M.Space →L[ℂ] M.Space, ContDiffOn ℝ ∞ E O ∧
      ∀ v ∈ O, IsMult (fun x => ∏ i ∈ T',
        S.indicator (fun x => (conj (PinVec.coord P x - z i v))⁻¹) x) (E v) := by
    intro T'
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨fun _ => 1, contDiffOn_const, fun v _ => by
        simp only [Finset.prod_empty]; exact isMult_one⟩
    | insert i T' hi ih =>
      intro hT'
      obtain ⟨E, hE, hE'⟩ := ih ((Finset.subset_insert _ _).trans hT')
      have hiT := hT' (Finset.mem_insert_self i T')
      obtain ⟨E₁, hE₁, hE₁'⟩ := exists_resolvent (ν := M.ν) hcm hS hSB hO (hz i hiT)
        (ε := 1 / 4) (by norm_num) fun v hv x hx => by
          have h1 := hzb i hiT v hv
          have h2 := hSl x hx
          have h3 := norm_sub_norm_le (PinVec.coord P x) (z i v)
          linarith
      refine ⟨fun v => E₁ v * E v, hE₁.mul hE, fun v hv => ?_⟩
      simp only [Finset.prod_insert hi]
      exact isMult_mul (hE₁' v hv) (hE' v hv)
  obtain ⟨E, hE, hE'⟩ := hprod T subset_rfl
  obtain ⟨E₁, hE₁, hE₁'⟩ := exists_resolvent (ν := M.ν) hcm hS hSB hO hζ
    (ε := 1 / 4) (by norm_num) fun v hv x hx => by
      have h1 := hζ1 v hv
      have h2 := hSl x hx
      have h3 := norm_sub_norm_le (PinVec.coord P x) (ζ v)
      linarith
  -- the fixed vector
  have hkm : Measurable (PinVec.ker P r₀ fun _ => 1) := PinVec.ker_measurable P r₀ continuous_const
  have hmem : MemLp (fun x => conj (PinVec.ker P r₀ (fun _ => 1) x * PinVec.coord P x)) 2 M.ν := by
    refine MemLp.of_bound (continuous_conj.measurable.comp (hkm.mul hcm)).aestronglyMeasurable
      (PinVec.kerBound R₀ 1 * (r₀ + 1 / 4)) (Filter.Eventually.of_forall fun x => ?_)
    have hK : 0 ≤ PinVec.kerBound R₀ 1 := by unfold PinVec.kerBound; positivity
    rw [RCLike.norm_conj, norm_mul]
    by_cases h : PinVec.tent r₀ ‖PinVec.coord P x‖ = 0
    · rw [PinVec.ker_zero h, norm_zero, zero_mul]
      exact mul_nonneg hK (by linarith)
    · exact mul_le_mul (PinVec.ker_le P le_rfl hr₀ one_pos (fun _ _ => by rw [norm_one]) x)
        (hSB x (PinVec.tent_ne h)) (norm_nonneg _) hK
  refine ⟨fun v => E₁ v (E v (hmem.toLp _)),
    contDiffOn_apply hE₁ (contDiffOn_apply hE contDiffOn_const), fun v hv => ?_⟩
  filter_upwards [hE₁' v hv (E v (hmem.toLp _)), hE' v hv (hmem.toLp _), hmem.coeFn_toLp] with x h1 h2 h3
  rw [h1, h2, h3]
  by_cases h : PinVec.tent r₀ ‖PinVec.coord P x‖ = 0
  · rw [PinVec.ker_zero h, PinVec.ker_zero h]
    simp
  · have hx : x ∈ S := PinVec.tent_ne h
    have h4 : PinVec.ker P r₀ (PinVec.zeros T (fun i => z i v) fun _ => 1) x =
        PinVec.ker P r₀ (fun _ => 1) x * ∏ i ∈ T, (PinVec.coord P x - z i v)⁻¹ := by
      simp only [PinVec.ker, PinVec.zeros, pow_one, Finset.prod_inv_distrib, div_eq_mul_inv, mul_inv,
        one_mul]
      ring
    simp only [indicator_of_mem hx]
    rw [h4]
    simp only [div_eq_mul_inv, map_mul, map_inv₀, map_prod]
    ring

end Kernel

end PinMotion

namespace PinMotion

/-! ### One more pin, with all pins moving -/

section Step

variable {R : RefSurface} {A : ℝ}

/-- The point `x v` depends smoothly on the parameter `v`. -/
def SmoothPt {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X]
    [ChartedSpace ℂ X] (x : V → X) (O : Set V) : Prop :=
  ContinuousOn x O ∧ ∀ v ∈ O, ∀ c : OpenPartialHomeomorph X ℂ, HolChart c → x v ∈ c.source →
    ContDiffAt ℝ ∞ (fun u => c (x u)) v

theorem SmoothPt.mono {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X]
    [ChartedSpace ℂ X] {x : V → X} {O O' : Set V} (h : SmoothPt x O) (hO : O' ⊆ O) : SmoothPt x O' :=
  ⟨h.1.mono hO, fun v hv => h.2 v (hO hv)⟩

/-- The functional of the vector `v` removes the pin `x`. -/
theorem van_step {M : MagLine R A} {a : closedForms R.X} {Z : R.X →₀ ℕ} {x : R.X}
    {B : M.Space →L[ℂ] M.Space} {v : M.Space} (hB : M.IsProjVan a Z B)
    (hval : ∀ f s, M.Rep a f s → (∀ p, M.VanishTo s p (Z p)) →
      (⟪v, f⟫_ℂ = 0 ↔ M.VanishTo s x (Z x + 1))) :
    M.IsProjVan a (Z + Finsupp.single x 1) (B - lineProj (B v)) := by
  classical
  obtain ⟨h1, h2⟩ := PinVec.sub_lineProj hB.1 (PinVec.proj_proj hB.1 v)
  refine ⟨h1, fun f => ?_⟩
  rw [h2, M.toLineData.mem_Uvan_iff]
  constructor
  · rintro ⟨s, hs, hsv⟩
    have h3 : ∀ p, M.VanishTo s p (Z p) := fun p =>
      PinVec.vanishTo_mono (d := Finsupp.single x 1 p) (hsv p)
    have h4 : B f = f := (hB.2 f).1 ((M.toLineData.mem_Uvan_iff a Z f).2 ⟨s, hs, h3⟩)
    refine ⟨h4, ?_⟩
    rw [PinVec.proj_symm hB.1, h4, hval f s hs h3]
    have h5 := hsv x
    rwa [Finsupp.add_apply, Finsupp.single_eq_same] at h5
  · rintro ⟨h3, h4⟩
    obtain ⟨s, hs, hsv⟩ := (M.toLineData.mem_Uvan_iff a Z f).1 ((hB.2 f).2 h3)
    rw [PinVec.proj_symm hB.1, h3, hval f s hs hsv] at h4
    refine ⟨s, hs, fun p => ?_⟩
    by_cases hp : p = x
    · subst hp
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
      exact h4
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hp, add_zero]
      exact hsv p

/-- The conclusion of `exists_prims` for one line. -/
def HasPrims (M : MagLine R A) (ρ : ℝ) : Prop := ∀ {m : ℕ} (c : Fin m → closedForms R.X),
  ∃ (K : Type) (_ : Fintype K) (κ : R.X → K) (θ : K → Fin m → R.X → ℝ) (C : ℝ),
    (∀ k, MeasurableSet (κ ⁻¹' {k})) ∧ (∀ k i, Measurable (θ k i)) ∧ (∀ k i x, |θ k i x| ≤ C) ∧
    ∀ (y : R.X) (t : Fin m → ℝ), M.PrimNear (∑ i, t i • c i) y ρ fun x => ∑ i, t i * θ (κ y) i x

/-- The base flux as one more form of the list. -/
theorem sum_cons {n : ℕ} (a : closedForms R.X) (b : Fin n → closedForms R.X) (t : Fin n → ℝ) :
    ∑ i, (Fin.cons 1 t : Fin (n + 1) → ℝ) i • (Fin.cons a b : Fin (n + 1) → closedForms R.X) i =
      a + ∑ i, t i • b i := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, one_smul]

theorem contDiffOn_cons {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {O : Set V} {n : ℕ}
    {τ : V → Fin n → ℝ} (hτ : ContDiffOn ℝ ∞ τ O) :
    ContDiffOn ℝ ∞ (fun v => (Fin.cons 1 (τ v) : Fin (n + 1) → ℝ)) O := by
  refine contDiffOn_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact contDiffOn_const
  · simp only [Fin.cons_succ]; exact contDiffOn_pi.1 hτ j

/-- **One more pin.** If the projections `B v` to the sections that vanish on the first `j` pins are given,
then one more moving pin is described by a smooth vector `φ v`, near every position, also when pins
collide. -/
theorem exists_step {M : MagLine R A} {k : ℕ} {ρ : ℝ}
    (hfr : ∀ o, ∃ P : HolLine.PhysFrame M.w M.h M.L 1 (2 * k + 6) (1 / 4) o,
      ∀ ζ : ℂ, ‖ζ‖ < 2 * k + 6 → M.dist.r o (P.pt ζ) ≤ ρ) (hpr : HasPrims M ρ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {O₀ : Set V} (hO₀ : IsOpen O₀) {v₀ : V}
    (hv₀ : v₀ ∈ O₀) {n : ℕ} (a : closedForms R.X) (b : Fin n → closedForms R.X) {τ : V → Fin n → ℝ}
    (hτ : ContDiffOn ℝ ∞ τ O₀) {x : ℕ → V → R.X} {j : ℕ} (hj : j ≤ k)
    (hx : ∀ i ≤ j, SmoothPt (x i) O₀) {B : V → M.Space →L[ℂ] M.Space}
    (hB : ∀ v ∈ O₀, M.IsProjVan (a + ∑ i, τ v i • b i)
      (∑ i ∈ Finset.range j, Finsupp.single (x i v) 1) (B v)) :
    ∃ O : Set V, IsOpen O ∧ v₀ ∈ O ∧ O ⊆ O₀ ∧ ∃ φ : V → M.Space, ContDiffOn ℝ ∞ φ O ∧
      ∀ v ∈ O, M.IsProjVan (a + ∑ i, τ v i • b i)
        (∑ i ∈ Finset.range (j + 1), Finsupp.single (x i v) 1) (B v - lineProj (B v (φ v))) := by
  classical
  obtain ⟨P, hPρ⟩ := hfr (x j v₀)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- the radius
  set S : Finset ℝ := ((Finset.range j).filter fun i => x i v₀ ∈ P.disc).image
    fun i => ‖P.phys (x i v₀)‖ / 2 with hS
  have hcard : S.card ≤ k := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    rwa [Finset.card_range]
  obtain ⟨l, hl, hlS⟩ := PinVec.exists_radius hcard
  have hl' : (l : ℝ) ≤ k := by exact_mod_cast hl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set r₀ : ℝ := 2 * (l + 2) with hr₀
  have hr2 : 2 ≤ r₀ := by linarith
  have hrR : r₀ + 1 / 2 < 2 * k + 6 := by linarith
  have haway (i : ℕ) (hi : i < j) (hd : x i v₀ ∈ P.disc) : 1 ≤ |‖P.phys (x i v₀)‖ - r₀| := by
    have h1 := hlS _ (Finset.mem_image_of_mem (fun i => ‖P.phys (x i v₀)‖ / 2)
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hd⟩))
    have h2 : ‖P.phys (x i v₀)‖ - r₀ = 2 * (‖P.phys (x i v₀)‖ / 2 - (l + 2)) := by rw [hr₀]; ring
    rw [h2, abs_mul, abs_two]
    linarith
  set T : Finset ℕ := (Finset.range j).filter
    fun i => x i v₀ ∈ P.disc ∧ ‖P.phys (x i v₀)‖ < r₀ with hT
  have hTj {i : ℕ} (hi : i ∈ T) : i < j := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
  -- the points of the closed disc
  set Q : Set R.X := P.pt '' Metric.closedBall 0 (r₀ + 1 / 2) with hQ
  have hQc : IsClosed Q := by
    refine ((isCompact_closedBall (0 : ℂ) _).image_of_continuousOn fun ζ hζ => ?_).isClosed
    exact (P.continuousAt_pt ((mem_closedBall_zero_iff.1 hζ).trans_lt hrR)).continuousWithinAt
  have hcont (i : ℕ) (hi : i ≤ j) : ContinuousAt (x i) v₀ := (hx i hi).1.continuousAt (hO₀.mem_nhds hv₀)
  have hphys {y : R.X} (hy : y ∈ P.disc) : ContinuousAt (fun y => ‖P.phys y‖) y :=
    (continuousAt_const.mul ((P.c.continuousAt hy.1).sub continuousAt_const)).norm
  -- the neighbourhood
  have ev1 : ∀ᶠ v in 𝓝 v₀, ∀ i ∈ T, x i v ∈ P.disc ∧ ‖P.phys (x i v)‖ < r₀ - 1 / 2 := by
    refine (Filter.eventually_all_finset T).2 fun i hi => ?_
    obtain ⟨hd, hlt⟩ := (Finset.mem_filter.1 hi).2
    have h1 := haway i (hTj hi) hd
    rw [abs_of_neg (by linarith)] at h1
    refine Filter.Eventually.and ((hcont i (hTj hi).le).preimage_mem_nhds (P.isOpen_disc.mem_nhds hd)) ?_
    have h2 : ContinuousAt (fun v => ‖P.phys (x i v)‖) v₀ :=
      ContinuousAt.comp (g := fun y => ‖P.phys y‖) (hphys hd) (hcont i (hTj hi).le)
    exact h2.eventually_lt continuousAt_const (show ‖P.phys (x i v₀)‖ < r₀ - 1 / 2 by linarith)
  have ev2 : ∀ᶠ v in 𝓝 v₀, ∀ i ∈ (Finset.range j).filter (· ∉ T), x i v ∉ Q := by
    refine (Filter.eventually_all_finset _).2 fun i hi => ?_
    obtain ⟨hij, hiT⟩ := Finset.mem_filter.1 hi
    have hij' := Finset.mem_range.1 hij
    refine (hcont i hij'.le).preimage_mem_nhds (hQc.isOpen_compl.mem_nhds ?_)
    rintro ⟨w, hw, hwx⟩
    have hw' := mem_closedBall_zero_iff.1 hw
    have hwR : ‖w‖ < 2 * k + 6 := hw'.trans_lt hrR
    have hd : x i v₀ ∈ P.disc := by rw [← hwx]; exact P.pt_disc hwR
    have h1 := haway i hij' hd
    have h2 : P.phys (x i v₀) = w := by rw [← hwx, P.phys_pt hwR]
    rw [h2] at h1
    have h3 : ¬ ‖w‖ < r₀ := fun h3 => hiT (Finset.mem_filter.2 ⟨hij, hd, by rw [h2]; exact h3⟩)
    rw [abs_of_nonneg (by linarith)] at h1
    linarith
  have hod : x j v₀ ∈ P.disc := by
    have h1 := P.pt_disc (ζ := 0) (by rw [norm_zero]; linarith)
    rwa [PinVec.pt_zero P] at h1
  have ho0 : P.phys (x j v₀) = 0 := by rw [HolLine.PhysFrame.phys, sub_self, mul_zero]
  have ev3 : ∀ᶠ v in 𝓝 v₀, x j v ∈ P.disc ∧ ‖P.phys (x j v)‖ < 1 := by
    refine Filter.Eventually.and ((hcont j le_rfl).preimage_mem_nhds (P.isOpen_disc.mem_nhds hod)) ?_
    have h2 : ContinuousAt (fun v => ‖P.phys (x j v)‖) v₀ :=
      ContinuousAt.comp (g := fun y => ‖P.phys y‖) (hphys hod) (hcont j le_rfl)
    exact h2.eventually_lt continuousAt_const
      (show ‖P.phys (x j v₀)‖ < 1 by rw [ho0, norm_zero]; exact one_pos)
  have ev0 : ∀ᶠ v in 𝓝 v₀, v ∈ O₀ := hO₀.mem_nhds hv₀
  obtain ⟨O, hOsub, hO, hv₀O⟩ := eventually_nhds_iff.1 (ev0.and (ev1.and (ev2.and ev3)))
  have hsm (i : ℕ) (hi : i ≤ j) (hd : ∀ v ∈ O, x i v ∈ P.disc) :
      ContDiffOn ℝ ∞ (fun v => P.phys (x i v)) O := fun v hv =>
    (contDiffAt_const.mul (((hx i hi).2 v (hOsub v hv).1 P.c P.c_hol (hd v hv).1).sub
      contDiffAt_const)).contDiffWithinAt
  -- the kernel
  obtain ⟨ℓ, hℓ, hℓ'⟩ := exists_kernel_family P hr2 hO (T := T) (z := fun i v => P.phys (x i v))
    (fun i hi => hsm i (hTj hi).le fun v hv => ((hOsub v hv).2.1 i hi).1)
    (fun i hi v hv => ((hOsub v hv).2.1 i hi).2) (ζ := fun v => P.phys (x j v))
    (hsm j le_rfl fun v hv => (hOsub v hv).2.2.2.1) (fun v hv => (hOsub v hv).2.2.2.2)
  -- the phase
  obtain ⟨K, _, κ, θ, C, -, hθm, hθC, hθ⟩ := hpr (Fin.cons a b : Fin (n + 1) → closedForms R.X)
  obtain ⟨E, hE, hE'⟩ := exists_phaseOp (ν := M.ν) (hθm (κ (x j v₀))) (hθC (κ (x j v₀)))
  refine ⟨O, hO, hv₀O, fun v hv => (hOsub v hv).1, fun v => E (Fin.cons 1 (τ v)) (ℓ v),
    contDiffOn_apply (hE.comp_contDiffOn (contDiffOn_cons (hτ.mono fun v hv => (hOsub v hv).1))) hℓ,
    fun v hv => ?_⟩
  obtain ⟨hvO, hvT, hvQ, hvd, hv1⟩ := hOsub v hv
  rw [Finset.sum_range_succ]
  refine van_step (hB v hvO) fun f s hf hsZ => ?_
  have hψ := hθ (x j v₀) (Fin.cons 1 (τ v))
  rw [sum_cons] at hψ
  obtain ⟨-, U, hU, hUρ, hψU⟩ := PinVec.prim_of_primNear hψ
  have hord (w : ℂ) (hw : ‖w‖ < r₀ + 1 / 2) :
      analyticOrderAt (PinVec.zeros T (fun i => P.phys (x i v)) fun _ => 1) w =
        ((∑ i ∈ Finset.range j, Finsupp.single (x i v) 1 : R.X →₀ ℕ) (P.pt w) : ℕ) := by
    have hwR : ‖w‖ < 2 * k + 6 := hw.trans hrR
    rw [PinVec.zeros_order, Finsupp.finsetSum_apply, Nat.cast_sum, hT, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finsupp.single_apply]
    by_cases hiT : x i v₀ ∈ P.disc ∧ ‖P.phys (x i v₀)‖ < r₀
    · rw [ite_eq_left hiT]
      have hiT' : i ∈ T := Finset.mem_filter.2 ⟨hi, hiT⟩
      by_cases h1 : P.phys (x i v) = w
      · have h2 : x i v = P.pt w := by rw [← h1, P.pt_phys (hvT i hiT').1]
        rw [ite_eq_left h1, ite_eq_left h2]
      · have h2 : x i v ≠ P.pt w := fun h2 => h1 (by rw [h2, P.phys_pt hwR])
        rw [ite_eq_right h1, ite_eq_right h2]
        simp
    · rw [ite_eq_right hiT]
      have hiT' : i ∉ T := fun h => hiT (Finset.mem_filter.1 h).2
      have h2 : x i v ≠ P.pt w := fun h2 =>
        hvQ i (Finset.mem_filter.2 ⟨hi, hiT'⟩) ⟨w, mem_closedBall_zero_iff.2 hw.le, h2.symm⟩
      rw [ite_eq_right h2]
      simp
  obtain ⟨N, hN, -, hNo, hNv⟩ := PinVec.pin_step P le_rfl hr2 hrR.le
    (PinVec.zeros_differentiable T (fun i => P.phys (x i v)) fun _ => 1)
    (fun w hw => by
      refine Finset.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ fun h0 => ?_
      have h1 := (hvT i hi).2
      have h2 : w = P.phys (x i v) := sub_eq_zero.1 h0
      rw [← h2] at h1
      linarith [(abs_lt.1 hw).1])
    hord hU hψU (fun w hw => hUρ _ (hPρ w (hw.trans hrR))) hv1 (hℓ' v hv)
    (hE' (Fin.cons 1 (τ v)) (ℓ v)) hf hsZ
  have hζr : ‖P.phys (x j v)‖ < r₀ + 1 / 2 := by linarith
  have h1 := hNo _ hζr 1
  rw [P.pt_phys hvd] at h1
  rw [hNv, h1, Nat.cast_one, Order.one_le_iff_ne_zero]
  exact (hN.analyticAt (Metric.isOpen_ball.mem_nhds
    (mem_ball_zero_iff.2 hζr))).analyticOrderAt_ne_zero.symm

end Step

end PinMotion

namespace PinMotion

/-! ### Smoothness of the projection to a line -/

section Line

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {O : Set V} {w : V → E}

/-- The operator of rank one is a bounded real bilinear function of the two vectors. -/
theorem isBoundedBilinearMap_rankOne :
    IsBoundedBilinearMap ℝ fun p : E × E => InnerProductSpace.rankOne ℂ p.1 p.2 where
  add_left u u' v := by ext f; simp
  smul_left c u v := by
    ext f
    simp only [InnerProductSpace.rankOne_apply, _root_.smul_apply]
    rw [smul_comm]
  add_right u v v' := by ext f; simp
  smul_right c u v := by
    ext f
    simp only [InnerProductSpace.rankOne_apply, _root_.smul_apply]
    rw [← Complex.coe_smul c v, inner_smul_left, conj_ofReal, mul_smul, Complex.coe_smul]
  bound := ⟨1, one_pos, fun u v => by
    rw [one_mul]
    exact (InnerProductSpace.norm_rankOne (𝕜 := ℂ) u v).le⟩

theorem lineProj_eq (u : E) : lineProj u = (‖u‖ ^ 2)⁻¹ • InnerProductSpace.rankOne ℂ u u := by
  change ((‖u‖ ^ 2)⁻¹ : ℂ) • InnerProductSpace.rankOne ℂ u u = _
  rw [← Complex.coe_smul]
  push_cast
  rfl

theorem contDiffOn_lineProj (hw : ContDiffOn ℝ ∞ w O) (h0 : ∀ v ∈ O, w v ≠ 0) :
    ContDiffOn ℝ ∞ (fun v => lineProj (w v)) O := by
  simp only [lineProj_eq]
  have h1 : ContDiffOn ℝ ∞ (fun v => (‖w v‖ ^ 2)⁻¹) O :=
    ContDiffOn.inv ((contDiff_norm_sq ℂ).comp_contDiffOn hw) fun v hv =>
      pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 v hv))
  exact h1.smul ((isBoundedBilinearMap_rankOne (E := E)).contDiff.comp_contDiffOn (hw.prodMk hw))

theorem contDiffOn_unit (hw : ContDiffOn ℝ ∞ w O) (h0 : ∀ v ∈ O, w v ≠ 0) :
    ContDiffOn ℝ ∞ (fun v => ((‖w v‖⁻¹ : ℝ) : ℂ) • w v) O := by
  simp only [Complex.coe_smul]
  exact ((hw.norm ℂ h0).inv fun v hv => norm_ne_zero_iff.2 (h0 v hv)).smul hw

end Line

/-! ### The facts that need a large magnetic length -/

section Level

/-- The projection to the lowest level is smooth in the flux. -/
theorem exists_level_smooth (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧
    ∀ M : MagLine R A, L₀ ≤ M.L → ∃ B : closedForms R.X → M.Space →L[ℂ] M.Space,
      (∀ a, M.IsProjVan a 0 (B a)) ∧ ∀ (a : closedForms R.X) {n : ℕ} (b : Fin n → closedForms R.X),
        ContDiff ℝ ∞ fun t : Fin n → ℝ => B (a + ∑ i, t i • b i) := by
  obtain ⟨ε, C, L₀, hε, hC, hL₀, H⟩ := MagLine.exists_solve F2 R A
  refine ⟨L₀, hL₀, fun M hM => ?_⟩
  obtain ⟨B, S, hB, hT, h0, h⟩ := H M hM
  refine ⟨B, hB, fun a n b => ?_⟩
  obtain ⟨β, -, hβ⟩ := MagLine.kernelFamily_of_solve (fun a => (hB a).1)
    (fun a => (hT a ε hε le_rfl).2.2.1) h0 h a b
  exact hβ.contDiff.1

/-- Physical frames of a given radius, in a physical ball. -/
theorem exists_wide_frames (R : RefSurface) (A : ℝ) (k : ℕ) : ∃ L₀ ρ : ℝ, 1 ≤ L₀ ∧ 0 ≤ ρ ∧
    ∀ M : MagLine R A, L₀ ≤ M.L → ∀ o, ∃ P : HolLine.PhysFrame M.w M.h M.L 1 (2 * k + 6) (1 / 4) o,
      ∀ ζ : ℂ, ‖ζ‖ < 2 * k + 6 → M.dist.r o (P.pt ζ) ≤ ρ := by
  have hR₀ : (0 : ℝ) < 2 * k + 6 := by positivity
  obtain ⟨C₁, hC₁, Hdist⟩ := dist_pt_le A
  obtain ⟨Lf, δf, hLf, hδf, Hf⟩ := PinVec.exists_frames A hR₀ (δ := 1 / 4) (by norm_num)
  refine ⟨Lf, C₁ * (2 * k + 6), hLf, by positivity, fun M hM o => ?_⟩
  have hcurv : M.w.CurvIn (M.h.scale (M.L ^ 2) (pow_pos M.L_pos 2)) (1 - δf) (1 + δf) :=
    Reduced.curvIn_wider (by linarith) (by linarith) M.curv
  obtain ⟨P, -⟩ := Hf R M hM M.E M.w hcurv o
  refine ⟨P, fun ζ hζ => ?_⟩
  have h1 := Hdist R.X M.h M.area M.geom M.L M.L_pos M.E M.w 1 (2 * k + 6) (1 / 4) o P (by norm_num) 0 ζ
    (by rw [norm_zero]; exact hR₀) hζ
  rw [PinVec.pt_zero P, zero_sub, norm_neg] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hζ.le hC₁.le)

end Level

end PinMotion

namespace PinMotion

/-! ### Every pin is one more condition -/

section Strict

variable {R : RefSurface} {A : ℝ}

theorem primNear_mono {M : MagLine R A} {a : closedForms R.X} {y : R.X} {ρ ρ' : ℝ} {ψ : R.X → ℝ}
    (h : M.PrimNear a y ρ ψ) (hρ : ρ' ≤ ρ) : M.PrimNear a y ρ' ψ := by
  obtain ⟨h1, χ, O, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, χ, O, h2, h3, h4, h5, h6, h7, fun x hx => h8 x (hx.trans hρ), h9⟩

/-- At large `L` a divisor and the same divisor with one more pin have different spaces of sections. -/
theorem exists_strict (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧
    ∀ M : MagLine R A, L₀ ≤ M.L → ∀ (a : closedForms R.X) (Z : R.X →₀ ℕ), Z.degree < k → ∀ (y : R.X)
      (B : M.Space →L[ℂ] M.Space), M.IsProjVan a Z B → ¬ M.IsProjVan a (Z + Finsupp.single y 1) B := by
  induction k with
  | zero => exact ⟨1, le_rfl, fun M _ a Z hZ => absurd hZ (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨L₁, hL₁, H₁⟩ := ih
    obtain ⟨C, c, ρ, L₂, -, hc, hρ, -, H₂⟩ := exists_movingPin F2 A k
    obtain ⟨L₃, -, H₃⟩ := exists_prims R A (ρ := ρ) (by linarith)
    refine ⟨max L₁ (max L₂ L₃), hL₁.trans (le_max_left _ _), fun M hM a Z hZ y B hB hB' => ?_⟩
    rcases (Nat.lt_succ_iff.1 hZ).lt_or_eq with h | h
    · exact H₁ M ((le_max_left _ _).trans hM) a Z h y B hB hB'
    obtain ⟨χ, lam, ℓ, -, hy, -, -, -, -, -, H⟩ :=
      H₂ R M ((le_max_left _ _).trans ((le_max_right _ _).trans hM)) Z h y
    obtain ⟨K, _, κ, θ, D, -, hθm, hθD, hθ⟩ :=
      H₃ M ((le_max_right _ _).trans ((le_max_right _ _).trans hM)) (fun _ : Fin 1 => a)
    obtain ⟨E, -, hE⟩ := exists_phaseOp (ν := M.ν) (hθm (κ y)) (hθD (κ y))
    have h1 := hθ y fun _ => 1
    have h2 : (∑ _i : Fin 1, (1 : ℝ) • a : closedForms R.X) = a := by simp
    rw [h2] at h1
    have h3 : χ.symm (χ y + 0 / lam) = y := by rw [zero_div, add_zero, χ.left_inv hy]
    obtain ⟨h4, h5⟩ := H a _ (fun ζ => E (fun _ => 1) (ℓ ζ)) B B h1 (fun ζ => hE _ _) hB 0
      (Metric.mem_ball_self one_pos) (by rw [h3]; exact hB')
    set w := B (E (fun _ => 1) (ℓ 0)) with hw
    have h6 : lineProj w = 0 := by
      have h7 : B - (B - lineProj w) = lineProj w := sub_sub_cancel _ _
      rw [← h7, ← h5, sub_self]
    have h8 : w = 0 := by
      rw [← PinVec.lineProj_self w, h6]; rfl
    rw [h8, norm_zero] at h4
    linarith

end Strict

/-! ### Energy operators -/

section EnergyFamily

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep E F)

theorem integrable_energy {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {u : Fin 2 → Y → E} (hu : ∀ i, StronglyMeasurable (u i)) {C : ℝ} (hC : ∀ i y, ‖u i y‖ ≤ C) :
    Integrable (fun y => energyAt W (u 0 y) (u 1 y)) ν := by
  have na (u : E) : ‖W.a u‖ ≤ ‖u‖ := FockAlg.norm_a_le W u
  have nc (u : E) : ‖W.cr u‖ ≤ ‖u‖ := (FockAlg.norm_cr_eq W u).trans_le (na u)
  have mc (i : Fin 2) := FockAlg.measurable_cr (W := W) (hu i)
  have ma (i : Fin 2) := FockAlg.measurable_a (W := W) (hu i)
  refine Integrable.sub (Integrable.smul (2 : ℂ) ?_) ?_
  · refine Integrable.of_bound ((((mc 0).mul (mc 1)).mul (ma 1)).mul (ma 0)).aestronglyMeasurable
      (C * C * C * C) (Filter.Eventually.of_forall fun y => ?_)
    have hn : 0 ≤ C := (norm_nonneg _).trans (hC 0 y)
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ ((na _).trans (hC 0 y)) (norm_nonneg _) (by positivity))
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ ((na _).trans (hC 1 y)) (norm_nonneg _) (by positivity))
    exact (norm_mul_le _ _).trans
      (mul_le_mul ((nc _).trans (hC 0 y)) ((nc _).trans (hC 1 y)) (norm_nonneg _) hn)
  · refine Integrable.of_bound ((mc 0).mul (ma 0)).aestronglyMeasurable
      (C * C) (Filter.Eventually.of_forall fun y => ?_)
    have hn : 0 ≤ C := (norm_nonneg _).trans (hC 0 y)
    exact (norm_mul_le _ _).trans
      (mul_le_mul ((nc _).trans (hC 0 y)) ((na _).trans (hC 0 y)) (norm_nonneg _) hn)

/-- **The energy is smooth** if the test vectors are moved by finitely many smooth families of operators,
one on each piece of a finite partition. -/
theorem energy_family {V Y K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] [Fintype K] {κ : Y → K} (hκ : ∀ k, MeasurableSet (κ ⁻¹' {k}))
    {τ : Fin 2 → Y → E} (hτ : ∀ i, StronglyMeasurable (τ i)) {C : ℝ} (hC : ∀ i y, ‖τ i y‖ ≤ C)
    {O : Set V} {S : K → V → E →L[ℂ] E} (hS : ∀ k, ContDiffOn ℝ ∞ (S k) O) :
    ContDiffOn ℝ ∞ (fun v => ∫ y, energyAt W (S (κ y) v (τ 0 y)) (S (κ y) v (τ 1 y)) ∂ν) O := by
  classical
  have h1 (v : V) : ∫ y, energyAt W (S (κ y) v (τ 0 y)) (S (κ y) v (τ 1 y)) ∂ν =
      ∑ k, ∫ y in κ ⁻¹' {k}, energyAt W (S k v (τ 0 y)) (S k v (τ 1 y)) ∂ν := by
    have hU : (⋃ k, κ ⁻¹' {k}) = univ := by ext y; simp
    have hi (k : K) : Integrable (fun y => energyAt W (S k v (τ 0 y)) (S k v (τ 1 y))) ν :=
      integrable_energy W (u := fun i y => S k v (τ i y))
        (fun i => (S k v).continuous.comp_stronglyMeasurable (hτ i)) (C := ‖S k v‖ * C) fun i y =>
          ((S k v).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC i y) (norm_nonneg _))
    have he (k : K) : EqOn (fun y => energyAt W (S k v (τ 0 y)) (S k v (τ 1 y)))
        (fun y => energyAt W (S (κ y) v (τ 0 y)) (S (κ y) v (τ 1 y))) (κ ⁻¹' {k}) := fun y hy => by
      have hy' : κ y = k := hy
      simp only [hy']
    rw [← setIntegral_univ, ← hU, integral_iUnion_fintype hκ (fun k k' hkk' => ?_) fun k => ?_]
    · exact Finset.sum_congr rfl fun k _ => (setIntegral_congr_fun (hκ k) (he k)).symm
    · refine disjoint_left.2 fun y hy hy' => hkk' ?_
      exact (show κ y = k from hy).symm.trans hy'
    · exact (hi k).integrableOn.congr_fun (he k) (hκ k)
  simp only [h1]
  exact ContDiffOn.sum fun k _ =>
    (energy_smooth W (ν := ν.restrict (κ ⁻¹' {k})) hτ hC).comp_contDiffOn (hS k)

/-- The number of particles in a smooth family of vectors. -/
theorem number_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {O : Set V} {k : ℕ}
    {e : Fin k → V → E} (he : ∀ j, ContDiffOn ℝ ∞ (e j) O) :
    ContDiffOn ℝ ∞ (fun v => ∑ j, W.cr (e j v) * W.a (e j v)) O :=
  ContDiffOn.sum fun j _ => ((crL W).contDiff.comp_contDiffOn (he j)).mul
    ((aL W).contDiff.comp_contDiffOn (he j))

end EnergyFamily

end PinMotion

namespace PinMotion

/-! ### All pins, and the ground projection -/

section Assembly

variable {R : RefSurface} {A : ℝ}

theorem degree_sum {X : Type} (x : ℕ → X) (j : ℕ) :
    (∑ i ∈ Finset.range j, Finsupp.single (x i) 1 : X →₀ ℕ).degree = j := by
  rw [map_sum]
  simp [Finsupp.degree_single]

/-- A divisor as a list of points. -/
theorem exists_points {X : Type} [Nonempty X] (Y : X →₀ ℕ) :
    ∃ y : ℕ → X, Y = ∑ i ∈ Finset.range Y.degree, Finsupp.single (y i) 1 := by
  classical
  have key : ∀ (m : ℕ) (Y : X →₀ ℕ), Y.degree = m →
      ∃ y : ℕ → X, Y = ∑ i ∈ Finset.range m, Finsupp.single (y i) 1 := by
    intro m
    induction m with
    | zero =>
      intro Y hY
      obtain ⟨p⟩ := ‹Nonempty X›
      exact ⟨fun _ => p, by rw [Finset.range_zero, Finset.sum_empty]; exact (Finsupp.degree_eq_zero_iff Y).1 hY⟩
    | succ m ih =>
      intro Y hY
      have h1 : Y ≠ 0 := fun h => by rw [h, map_zero] at hY; omega
      obtain ⟨p, hp⟩ := Finsupp.ne_iff.1 h1
      have h2 : Finsupp.single p 1 ≤ Y := by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.2 hp
      have h3 : Y - Finsupp.single p 1 + Finsupp.single p 1 = Y := tsub_add_cancel_of_le h2
      have h4 : (Y - Finsupp.single p 1).degree = m := by
        have h5 := congrArg Finsupp.degree h3
        rw [map_add, Finsupp.degree_single, hY] at h5
        omega
      obtain ⟨y, hy⟩ := ih _ h4
      refine ⟨Function.update y m p, ?_⟩
      rw [Finset.sum_range_succ, Function.update_self]
      conv_lhs => rw [← h3, hy]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.mem_range.1 hi).ne]
  exact key _ Y rfl

/-- **All pins, one after another**: a decreasing smooth family of projections, and the vector of every
step. -/
theorem exists_chain {M : MagLine R A} {k : ℕ} {ρ : ℝ}
    (hfr : ∀ o, ∃ P : HolLine.PhysFrame M.w M.h M.L 1 (2 * k + 6) (1 / 4) o,
      ∀ ζ : ℂ, ‖ζ‖ < 2 * k + 6 → M.dist.r o (P.pt ζ) ≤ ρ) (hpr : HasPrims M ρ)
    (hst : ∀ (a : closedForms R.X) (Z : R.X →₀ ℕ), Z.degree < k → ∀ (y : R.X)
      (B : M.Space →L[ℂ] M.Space), M.IsProjVan a Z B → ¬ M.IsProjVan a (Z + Finsupp.single y 1) B)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {O₀ : Set V} (hO₀ : IsOpen O₀) {v₀ : V}
    (hv₀ : v₀ ∈ O₀) {n : ℕ} (a : closedForms R.X) (b : Fin n → closedForms R.X) {τ : V → Fin n → ℝ}
    (hτ : ContDiffOn ℝ ∞ τ O₀) {x : ℕ → V → R.X} (hx : ∀ i < k, SmoothPt (x i) O₀)
    {B₀ : V → M.Space →L[ℂ] M.Space} (hB₀ : ContDiffOn ℝ ∞ B₀ O₀)
    (hB₀' : ∀ v ∈ O₀, M.IsProjVan (a + ∑ i, τ v i • b i) 0 (B₀ v)) : ∀ j ≤ k,
    ∃ O : Set V, IsOpen O ∧ v₀ ∈ O ∧ O ⊆ O₀ ∧ ∃ (B : ℕ → V → M.Space →L[ℂ] M.Space) (w : ℕ → V → M.Space),
      (∀ v, B 0 v = B₀ v) ∧
      (∀ i ≤ j, ContDiffOn ℝ ∞ (B i) O ∧ ∀ v ∈ O, M.IsProjVan (a + ∑ i, τ v i • b i)
        (∑ i ∈ Finset.range i, Finsupp.single (x i v) 1) (B i v)) ∧
      ∀ i < j, ContDiffOn ℝ ∞ (w i) O ∧ ∀ v ∈ O, w i v ≠ 0 ∧ B (i + 1) v = B i v - lineProj (w i v) := by
  intro j
  induction j with
  | zero =>
    refine fun _ => ⟨O₀, hO₀, hv₀, subset_rfl, fun _ => B₀, fun _ _ => 0, fun _ => rfl, fun i hi => ?_,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    obtain rfl := Nat.le_zero.1 hi
    simpa only [Finset.range_zero, Finset.sum_empty] using And.intro hB₀ hB₀'
  | succ j ih =>
    intro hj
    obtain ⟨O, hO, hvO, hOO, B, w, h0, hB, hw⟩ := ih (by omega)
    obtain ⟨O', hO', hvO', hOO', φ, hφ, hφ'⟩ := exists_step hfr hpr hO hvO a b (hτ.mono hOO)
      (j := j) (by omega) (fun i hi => (hx i (by omega)).mono hOO) (hB j le_rfl).2
    have hBj := (hB j le_rfl).1.mono hOO'
    have hws : ContDiffOn ℝ ∞ (fun v => B j v (φ v)) O' := contDiffOn_apply hBj hφ
    have hw0 (v : V) (hv : v ∈ O') : B j v (φ v) ≠ 0 := by
      intro h
      have h1 := hφ' v hv
      have h2 : lineProj (0 : M.Space) = 0 := by
        refine ContinuousLinearMap.ext fun f => ?_
        rw [PinVec.lineProj_apply, smul_zero, smul_zero]; rfl
      rw [h, h2, sub_zero, Finset.sum_range_succ] at h1
      exact hst _ _ (by rw [degree_sum]; omega) _ _ ((hB j le_rfl).2 v (hOO' hv)) h1
    refine ⟨O', hO', hvO', hOO'.trans hOO,
      Function.update B (j + 1) fun v => B j v - lineProj (B j v (φ v)),
      Function.update w j fun v => B j v (φ v), fun v => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [Function.update_of_ne (Nat.succ_ne_zero j).symm, h0]
    · rcases Nat.le_succ_iff.1 hi with h | rfl
      · rw [Function.update_of_ne (by omega)]
        exact ⟨(hB i h).1.mono hOO', fun v hv => (hB i h).2 v (hOO' hv)⟩
      · rw [Function.update_self]
        exact ⟨hBj.sub (contDiffOn_lineProj hws hw0), hφ'⟩
    · rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h | rfl
      · rw [Function.update_of_ne h.ne, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact ⟨(hw i h).1.mono hOO', fun v hv => (hw i h).2 v (hOO' hv)⟩
      · rw [Function.update_self, Function.update_self, Function.update_of_ne (Nat.lt_succ_self i).ne]
        exact ⟨hws, fun v hv => ⟨hw0 v hv, rfl⟩⟩

/-- **The ground projection near one configuration**, for pins that depend smoothly on a parameter. -/
theorem exists_local_smooth (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ) : ∃ L₀ : ℝ,
    ∀ M : MagLine R A, L₀ ≤ M.L → ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (W : FockRep M.Space F) (N : ℕ) (a : closedForms R.X) {n : ℕ}
      (b : Fin n → closedForms R.X) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {O₀ : Set V}
      (_ : IsOpen O₀) {v₀ : V} (_ : v₀ ∈ O₀) {τ : V → Fin n → ℝ} (_ : ContDiffOn ℝ ∞ τ O₀)
      {x : ℕ → V → R.X} (_ : ∀ i < k, SmoothPt (x i) O₀),
      ContDiffAt ℝ ∞ (fun v => M.P W (a + ∑ i, τ v i • b i)
        (∑ i ∈ Finset.range k, Finsupp.single (x i v) 1) N) v₀ := by
  classical
  obtain ⟨δ, L₁, hδ, -, HG⟩ := exists_gapped F2 A k
  obtain ⟨L₂, -, HB⟩ := exists_level_smooth F2 R A
  obtain ⟨L₃, ρ, -, hρ, HP⟩ := exists_wide_frames R A k
  obtain ⟨Cτ, L₄, hCτ, -, HT⟩ := MagLine.exists_testVec A
  obtain ⟨L₅, -, HR⟩ := exists_prims R A (ρ := max ρ 1) (hρ.trans (le_max_left _ _))
  obtain ⟨L₆, -, HS⟩ := exists_strict F2 R A k
  refine ⟨max L₁ (max L₂ (max L₃ (max L₄ (max L₅ L₆)))), ?_⟩
  intro M hM F _ _ _ W N a n b V _ _ O₀ hO₀ v₀ hv₀ τ hτ x hx
  simp only [max_le_iff] at hM
  obtain ⟨hM₁, hM₂, hM₃, hM₄, hM₅, hM₆⟩ := hM
  have hpr : HasPrims M (max ρ 1) := fun c => HR M hM₅ c
  have hfr (o : R.X) : ∃ P : HolLine.PhysFrame M.w M.h M.L 1 (2 * k + 6) (1 / 4) o,
      ∀ ζ : ℂ, ‖ζ‖ < 2 * k + 6 → M.dist.r o (P.pt ζ) ≤ max ρ 1 := by
    obtain ⟨P, hP⟩ := HP M hM₃ o
    exact ⟨P, fun ζ hζ => (hP ζ hζ).trans (le_max_left _ _)⟩
  obtain ⟨Bl, hBl, hBls⟩ := HB M hM₂
  have hB₀s : ContDiffOn ℝ ∞ (fun v => Bl (a + ∑ i, τ v i • b i)) O₀ := (hBls a b).comp_contDiffOn hτ
  obtain ⟨O, hO, hvO, hOO, B, w, h0, hB, hw⟩ := exists_chain hfr hpr (HS M hM₆) hO₀ hv₀ a b hτ hx hB₀s
    (fun v _ => hBl _) k le_rfl
  -- the vectors of the pins
  let e : Fin k → V → M.Space := fun j v => ((‖w j v‖⁻¹ : ℝ) : ℂ) • w j v
  have hes (j : Fin k) : ContDiffOn ℝ ∞ (e j) O :=
    contDiffOn_unit (hw j j.2).1 fun v hv => ((hw j j.2).2 v hv).1
  have hstar (v : V) (hv : v ∈ O) (i : ℕ) (hi : i ≤ k) : IsStarProjection (B i v) := ((hB i hi).2 v hv).1
  have hstep (v : V) (hv : v ∈ O) (j : Fin k) : B (j + 1) v = B j v - lineProj (w j v) :=
    ((hw j j.2).2 v hv).2
  have hlin (v : V) (hv : v ∈ O) := lineProj_step (B := fun i => B i v) (w := fun j : Fin k => w j v)
    (hstar v hv) (fun j => ((hw j j.2).2 v hv).1) (hstep v hv)
  have heU (v : V) (hv : v ∈ O) (j : Fin k) : e j v ∈ M.U (a + ∑ i, τ v i • b i) := by
    have h1 := PinVec.proj_absorb (B := fun i => B i v) (w := fun j : Fin k => w j v)
      (hstar v hv) (hstep v hv) 0 j (by omega) (w j v)
    have h2 := (PinVec.mem_of_sub (hstar v hv j j.2.le) (hstar v hv (j + 1) j.2) (hstep v hv j)).1
    simp only [Nat.zero_add] at h1
    rw [h2, h0] at h1
    exact Submodule.smul_mem _ _ (((hBl _).2 _).2 h1)
  -- the test vectors
  obtain ⟨T, hTm, hTb, -, HT⟩ := HT R M hM₄
  obtain ⟨K, _, κ, θ, C, hκ, hθm, hθC, hθ⟩ := hpr (Fin.cons a b : Fin (n + 1) → closedForms R.X)
  choose E hE hE' using fun q => exists_phaseOp (ν := M.ν) (hθm q) (hθC q)
  let S : K → V → M.Space →L[ℂ] M.Space := fun q v =>
    Bl (a + ∑ i, τ v i • b i) * E q (Fin.cons 1 (τ v))
  have hS (q : K) : ContDiffOn ℝ ∞ (S q) O :=
    (hB₀s.mono hOO).mul ((hE q).comp_contDiffOn (contDiffOn_cons (hτ.mono hOO)))
  have hsmooth : ContDiffOn ℝ ∞ (fun v => (∫ y, energyAt W (S (κ y) v (T 0 y)) (S (κ y) v (T 1 y)) ∂M.ν) +
      ∑ j, W.cr (e j v) * W.a (e j v)) O :=
    (energy_family W hκ hTm hTb hS).add (number_smooth W hes)
  have hgap (v : V) (hv : v ∈ O) : Gapped (W.sector N)
      ((∫ y, energyAt W (S (κ y) v (T 0 y)) (S (κ y) v (T 1 y)) ∂M.ν) + ∑ j, W.cr (e j v) * W.a (e j v))
      (M.P W (a + ∑ i, τ v i • b i) (∑ i ∈ Finset.range k, Finsupp.single (x i v) 1) N) (-N) δ := by
    refine HG R M hM₁ F W (a + ∑ i, τ v i • b i) _ (degree_sum _ k) (fun i y => S (κ y) v (T i y))
      (fun i => ?_) ⟨(∑ q, ‖S q v‖) * Cτ, fun i y => ?_⟩ (fun y => ?_) (fun j => e j v) (hlin v hv).1
      (heU v hv) (fun f hf => ?_) N
    · exact TestVec.stronglyMeasurable_pieces hκ (fun q y => S q v (T i y))
        (fun q => (S q v).continuous.comp_stronglyMeasurable (hTm i)) fun y => rfl
    · refine ((S (κ y) v).le_opNorm _).trans (mul_le_mul ?_ (hTb i y) (norm_nonneg _)
        (Finset.sum_nonneg fun q _ => norm_nonneg _))
      exact Finset.single_le_sum (f := fun q => ‖S q v‖) (fun q _ => norm_nonneg _) (Finset.mem_univ _)
    · have h1 := hθ y (Fin.cons 1 (τ v))
      rw [sum_cons] at h1
      exact HT _ y _ (fun i => E (κ y) (Fin.cons 1 (τ v)) (T i y)) _
        (primNear_mono h1 (le_max_right _ _)) (fun i => hE' (κ y) _ _) (hBl _).1 (hBl _).2
    · rw [((hB k le_rfl).2 v hv).2 f]
      refine (hlin v hv).2.2 f ?_
      change B 0 v f = f
      rw [h0]
      exact ((hBl _).2 f).1 hf
  exact (gapped_contDiffOn hδ hO hgap hsmooth).contDiffAt (hO.mem_nhds hvO)

end Assembly

end PinMotion

open PinMotion in
/-- **Joint smoothness**: the ground projection depends smoothly on the flux and on the ordered pins. -/
theorem plot_smooth (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ) : ∃ L₀ : ℝ,
    ∀ M : MagLine R A, L₀ ≤ M.L → ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (W : FockRep M.Space F) (N : ℕ) (a : closedForms R.X) (n k' : ℕ)
      (b : Fin n → closedForms R.X) (χ : Fin k' → OpenPartialHomeomorph R.X ℂ), (∀ j, HolChart (χ j)) →
      ∀ Y : R.X →₀ ℕ, k' + Y.degree = k →
        ContDiffOn ℝ ∞ (M.plot W N a b χ Y) (univ ×ˢ univ.pi fun j => (χ j).target) := by
  classical
  obtain ⟨L₀, H⟩ := exists_local_smooth F2 R A k
  refine ⟨L₀, fun M hM F _ _ _ W N a n k' b χ hχ Y hY => ?_⟩
  obtain ⟨y, hy⟩ := exists_points Y
  set O : Set ((Fin n → ℝ) × (Fin k' → ℂ)) := univ ×ˢ univ.pi fun j => (χ j).target with hO
  have hOo : IsOpen O := isOpen_univ.prod (isOpen_set_pi finite_univ fun j _ => (χ j).open_target)
  let x : ℕ → (Fin n → ℝ) × (Fin k' → ℂ) → R.X := fun i v =>
    if h : i < k' then (χ ⟨i, h⟩).symm (v.2 ⟨i, h⟩) else y (i - k')
  have hx (i : ℕ) : SmoothPt (x i) O := by
    by_cases h : i < k'
    · have h1 : x i = fun v => (χ ⟨i, h⟩).symm (v.2 ⟨i, h⟩) := by
        funext v; exact dite_eq_left h
      have h2 : ContDiff ℝ ∞ fun v : (Fin n → ℝ) × (Fin k' → ℂ) => v.2 ⟨i, h⟩ :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k' => ℂ) ⟨i, h⟩).comp
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin k' → ℂ))).contDiff
      have h3 (v : (Fin n → ℝ) × (Fin k' → ℂ)) (hv : v ∈ O) : v.2 ⟨i, h⟩ ∈ (χ ⟨i, h⟩).target :=
        hv.2 ⟨i, h⟩ (mem_univ _)
      rw [h1]
      refine ⟨(χ ⟨i, h⟩).continuousOn_symm.comp h2.continuous.continuousOn h3, fun v hv c hc hvc => ?_⟩
      have h4 := trans_analyticAt (hχ ⟨i, h⟩) hc ((χ ⟨i, h⟩).map_target (h3 v hv)) hvc
      rw [(χ ⟨i, h⟩).right_inv (h3 v hv)] at h4
      have h5 : ContDiffAt ℝ ∞ (fun z => c ((χ ⟨i, h⟩).symm z)) (v.2 ⟨i, h⟩) :=
        (h4.contDiffAt (n := ∞)).restrict_scalars ℝ
      exact ContDiffAt.comp (g := fun z => c ((χ ⟨i, h⟩).symm z)) v h5 h2.contDiffAt
    · have h1 : x i = fun _ => y (i - k') := by
        funext v; exact dite_eq_right h
      rw [h1]
      exact ⟨continuousOn_const, fun v _ c _ _ => contDiffAt_const⟩
  have hD (v : (Fin n → ℝ) × (Fin k' → ℂ)) : ∑ i ∈ Finset.range k, Finsupp.single (x i v) 1 =
      divisor (fun j => (χ j).symm (v.2 j)) + Y := by
    rw [← hY, Finset.sum_range_add, Finset.sum_range]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : x j v = (χ j).symm (v.2 j) := dite_eq_left j.2
      rw [h1]
    · conv_rhs => rw [hy]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : x (k' + i) v = y i := by
        have h2 : x (k' + i) v = y (k' + i - k') := dite_eq_right (by omega)
        rw [h2, Nat.add_sub_cancel_left]
      rw [h1]
  intro v₀ hv₀
  have h1 := H M hM F W N a b hOo hv₀ (τ := fun v => v.1) contDiffOn_fst (x := x) fun i _ => hx i
  simp only [hD] at h1
  exact h1.contDiffWithinAt

open PinMotion in
/-- **The generator of the motion of a pin**, for a pin in a compact part `K` of a chart: it is local at the
pin with the strength `C L` in the coordinate of the chart, also when the pin meets other pins. -/
theorem exists_pinGen (F2 : DbarL2Estimate) (R : RefSurface) (A κ : ℝ) (k : ℕ)
    (χ : OpenPartialHomeomorph R.X ℂ) (hχ : HolChart χ) (K : Set ℂ) (hK : IsCompact K)
    (hKχ : K ⊆ χ.target) : ∃ (L₀ : ℝ) (C : ℕ → ℝ), 1 ≤ L₀ ∧ ∀ M : MagLine R A, L₀ ≤ M.L →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (N : SurfNet M W κ) (a : closedForms R.X) (Z : R.X →₀ ℕ),
        Z.degree = k → ∀ ζ ∈ K, ∃ T : ℂ →L[ℝ] F →L[ℂ] F, ∀ ξ : ℂ, ‖ξ‖ ≤ 1 →
          IsSelfAdjoint (T ξ) ∧ N.Local C (N.cell (χ.symm ζ)) M.L (T ξ) ∧ ∀ Nel,
            let P := fun ζ => M.P W a (Finsupp.single (χ.symm ζ) 1 + Z) Nel
            P ζ * T ξ * P ζ = 0 ∧ fderiv ℝ P ζ ξ = I • (T ξ * P ζ - P ζ * T ξ) := by
  obtain ⟨K', hK', hKK', hK'χ⟩ := exists_compact_between hK χ.open_target hKχ
  obtain ⟨δ, L₀, C, hδ, hL₀, H⟩ := pin_derivative F2 R A κ k χ hχ K' hK' hK'χ
  obtain ⟨m, w, V, f, -, hV, -, -, hVr, -, -, hV0, hV1, -, -⟩ := exists_weights hδ
  obtain ⟨C₁, HC⟩ := Net.Local.filter κ (fun m => |C m| + |C m|) C m
  refine ⟨L₀, C₁, hL₀, ?_⟩
  intro M hM F _ _ _ W N a Z hZ ζ hζ
  obtain ⟨h, pin, hsa, hloc, hsm, Hp⟩ := H M hM F W N a Z hZ
  have hVi : Integrable V := Spectral.moments_integrable hV
  have hζi : ζ ∈ interior K' := hKK' hζ
  have hζ' : ζ ∈ K' := interior_subset hζi
  obtain ⟨hpsa, hploc, hpder, -⟩ := Hp ζ hζ'
  set x := N.cell (χ.symm ζ) with hx
  let hh : N.Λ → F →L[ℂ] F := fun y => h y + if y = x then pin ζ else 0
  have hsum : ∑ y, hh y = ∑ y, h y + pin ζ := by
    simp only [hh, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hhsa (y : N.Λ) : IsSelfAdjoint (hh y) := by
    refine (hsa y).add ?_
    split_ifs
    · exact hpsa
    · exact IsSelfAdjoint.zero _
  have hhloc (y : N.Λ) : N.Local (fun m => |C m| + |C m|) y 1 (hh y) := by
    by_cases hy : y = x
    · subst hy
      simp only [hh, ite_true]
      exact ((hloc _).add hploc).weaken fun m => by
        have := le_abs_self (C m)
        linarith
    · simp only [hh, ite_eq_right hy, add_zero]
      exact (hloc y).weaken fun m => by
        have := le_abs_self (C m)
        have := abs_nonneg (C m)
        linarith
  have hHsa : IsSelfAdjoint (∑ y, h y + pin ζ) := by
    rw [← hsum]
    exact isSelfAdjoint_sum _ fun y _ => hhsa y
  have hnhds : K' ∈ 𝓝 ζ := mem_interior_iff_mem_nhds.1 hζi
  have hpd : DifferentiableAt ℝ pin ζ :=
    (hsm.contDiffAt (χ.open_target.mem_nhds (hKχ hζ))).differentiableAt (by simp)
  let T : ℂ →L[ℝ] F →L[ℂ] F := LinearMap.toContinuousLinearMap
    (((avgL V hVi _ hHsa).restrictScalars ℝ).comp (fderiv ℝ pin ζ : ℂ →ₗ[ℝ] F →L[ℂ] F))
  have hT (ξ : ℂ) : T ξ = timeAvg V (∑ y, h y + pin ζ) (fderiv ℝ pin ζ ξ) := rfl
  have hdsa (ξ : ℂ) : IsSelfAdjoint (fderiv ℝ pin ζ ξ) :=
    deriv_selfAdjoint hpd (Filter.eventually_of_mem hnhds fun u hu => (Hp u hu).1) ξ
  refine ⟨T, fun ξ hξ => ⟨?_, ?_, fun Nel => ?_⟩⟩
  · rw [hT]
    exact timeAvg_selfAdjoint hHsa (hdsa ξ) hVr
  · rw [hT, ← hsum]
    exact HC F N.toNet hh V x M.L _ hV.2 hV.1 hhsa hhloc M.L_pos.le (hpder ξ hξ)
  · intro P
    have hG (u : ℂ) (hu : u ∈ K') : Gapped (W.sector Nel) (∑ y, h y + pin u) (P u) (-Nel) δ := by
      have := (Hp u hu).2.2.2 Nel
      rwa [add_comm Z] at this
    have hKe (u : ℂ) (hu : u ∈ K') : Keeps (W.sector Nel) (pin u - pin ζ) := by
      have h1 := PinMotion.Keeps.sub (hG u hu).keeps (hG ζ hζ').keeps
      rwa [add_sub_add_left_eq_sub] at h1
    have hTS : Keeps (W.sector Nel) (fderiv ℝ pin ζ ξ) := by
      have h1 := deriv_keeps (hG ζ hζ').closed (hpd.sub_const (pin ζ))
        (Filter.eventually_of_mem hnhds hKe) ξ
      rwa [fderiv_sub_const] at h1
    have hPsm : ContDiffOn ℝ ∞ P (interior K') :=
      gapped_contDiffOn (S := W.sector Nel) (H := fun u => ∑ y, h y + pin u) hδ isOpen_interior
        (fun u hu => hG u (interior_subset hu))
        (contDiffOn_const.add (hsm.mono (interior_subset.trans hK'χ)))
    have hPd : DifferentiableAt ℝ P ζ :=
      (hPsm.contDiffAt (isOpen_interior.mem_nhds hζi)).differentiableAt (by simp)
    refine ⟨?_, ?_⟩
    · rw [hT]
      exact (timeAvg_odd (hG ζ hζ') hδ hTS hV hV0 hV1).1
    · classical
      let γ : ℝ → ℂ := fun u => if ζ + (u : ℂ) * ξ ∈ K' then ζ + (u : ℂ) * ξ else ζ
      have hγK (u : ℝ) : γ u ∈ K' := by
        change (if _ then _ else _) ∈ K'
        split_ifs with h1
        · exact h1
        · exact hζ'
      have hγ0 : γ 0 = ζ := by simp [γ]
      have hline : HasDerivAt (fun u : ℝ => ζ + (u : ℂ) * ξ) ξ 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const ξ).const_add ζ
        simpa using h1
      have hγd : HasDerivAt γ ξ 0 := by
        refine hline.congr_of_eventuallyEq ?_
        have h1 : ContinuousAt (fun u : ℝ => ζ + (u : ℂ) * ξ) 0 := hline.continuousAt
        have h2 := h1.preimage_mem_nhds (t := K') (by simpa using hnhds)
        filter_upwards [h2] with u hu
        exact ite_eq_left hu
      have hd1 : HasDerivAt (fun u => ∑ y, h y + pin (γ u)) (fderiv ℝ pin ζ ξ) 0 := by
        have h1 : HasFDerivAt pin (fderiv ℝ pin ζ) (γ 0) := by rw [hγ0]; exact hpd.hasFDerivAt
        exact (h1.comp_hasDerivAt 0 hγd).const_add _
      have hd2 : HasDerivAt (fun u => P (γ u)) (fderiv ℝ P ζ ξ) 0 := by
        have h1 : HasFDerivAt P (fderiv ℝ P ζ) (γ 0) := by rw [hγ0]; exact hPd.hasFDerivAt
        exact h1.comp_hasDerivAt 0 hγd
      have hfl := flow_deriv (S := W.sector Nel) (e := -Nel) (u₀ := 0) hδ (hG _ (hγK 0))
        (fun u => (hG _ (hγK u)).proj) (fun u => (hG _ (hγK u)).sub) (fun u => (hG _ (hγK u)).eig)
        hd1 hd2 (hdsa ξ) hTS hV hVr hV0 hV1
      simp only [hγ0] at hfl
      rw [hfl, hT]

end LaughlinBerry
