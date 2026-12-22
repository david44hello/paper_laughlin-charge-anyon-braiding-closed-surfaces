-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# The Poisson equation on a flat torus

A smooth function on the plane that is periodic for a lattice and has mean zero is the Laplacian of a smooth
periodic function. The solution is the Fourier series of the function, with each coefficient divided by the
eigenvalue of the Laplacian. This operation commutes with derivatives, so the solution is smooth.
-/

open scoped ContDiff ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinBerry

namespace TorusPoisson

/-- Two vectors of the plane with their dual coordinates. -/
structure Lat where
  ω₁ : ℂ
  ω₂ : ℂ
  X : ℂ →L[ℝ] ℝ
  Y : ℂ →L[ℝ] ℝ
  x₁ : X ω₁ = 1
  x₂ : X ω₂ = 0
  y₁ : Y ω₁ = 0
  y₂ : Y ω₂ = 1
  rep : ∀ z, (X z : ℂ) * ω₁ + Y z * ω₂ = z

theorem exists_lat {ω₁ ω₂ : ℂ} (hω : LinearIndependent ℝ ![ω₁, ω₂]) :
    ∃ T : Lat, T.ω₁ = ω₁ ∧ T.ω₂ = ω₂ := by
  let b := basisOfLinearIndependentOfCardEqFinrank hω (by simp [Complex.finrank_real_complex])
  have h0 : b 0 = ω₁ := by simp [b]
  have h1 : b 1 = ω₂ := by simp [b]
  refine ⟨⟨ω₁, ω₂, (b.coord 0).toContinuousLinearMap, (b.coord 1).toContinuousLinearMap, ?_, ?_, ?_, ?_,
    fun z => ?_⟩, rfl, rfl⟩
  · change b.repr ω₁ 0 = 1
    rw [← h0, b.repr_self]; simp
  · change b.repr ω₂ 0 = 0
    rw [← h1, b.repr_self]; simp
  · change b.repr ω₁ 1 = 0
    rw [← h0, b.repr_self]; simp
  · change b.repr ω₂ 1 = 1
    rw [← h1, b.repr_self]; simp
  · have h2 := b.sum_repr z
    rw [Fin.sum_univ_two, h0, h1, Complex.real_smul, Complex.real_smul] at h2
    exact h2

/-- The derivative in the direction `v`. -/
def D (v : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ F z v

namespace Lat

variable (T : Lat)

/-! ### Characters -/

/-- The phase of the character with the index `n`. -/
def L (n : Fin 2 → ℤ) : ℂ →L[ℝ] ℝ := (n 0 : ℝ) • T.X + (n 1 : ℝ) • T.Y

theorem L_apply (n : Fin 2 → ℤ) (z : ℂ) : T.L n z = n 0 * T.X z + n 1 * T.Y z := rfl

theorem L_neg (n : Fin 2 → ℤ) (z : ℂ) : T.L (-n) z = -T.L n z := by
  simp only [L_apply, Pi.neg_apply, Int.cast_neg]; ring

theorem L_eq (n : Fin 2 → ℤ) (z : ℂ) : T.L n z = z.re * T.L n 1 + z.im * T.L n I := by
  conv_lhs => rw [← Complex.re_add_im z]
  have h1 : (z.re : ℂ) + z.im * I = z.re • (1 : ℂ) + z.im • I := by simp
  rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The character with the index `n`. -/
def e (n : Fin 2 → ℤ) (z : ℂ) : ℂ := cexp (2 * Real.pi * I * T.L n z)

theorem norm_e (n : Fin 2 → ℤ) (z : ℂ) : ‖T.e n z‖ = 1 := by
  have h : 2 * Real.pi * I * T.L n z = ((2 * Real.pi * T.L n z : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, h, Complex.norm_exp_ofReal_mul_I]

theorem e_zero (z : ℂ) : T.e 0 z = 1 := by simp [e, L]

theorem hasFDerivAt_e (n : Fin 2 → ℤ) (z : ℂ) :
    HasFDerivAt (T.e n) ((2 * Real.pi * I * T.e n z) • ofRealCLM.comp (T.L n)) z := by
  have h := (((ofRealCLM.comp (T.L n)).hasFDerivAt (x := z)).const_mul (2 * Real.pi * I)).cexp
  refine h.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply, smul_eq_mul, e]
  ring

theorem contDiff_e (n : Fin 2 → ℤ) : ContDiff ℝ ∞ (T.e n) :=
  (contDiff_const.mul (ofRealCLM.contDiff.comp (T.L n).contDiff)).cexp

theorem e_add (n : Fin 2 → ℤ) (z w : ℂ) (m : ℤ) (h : T.L n w = m) : T.e n (z + w) = T.e n z := by
  have h1 : 2 * Real.pi * I * (T.L n (z + w) : ℝ) = 2 * Real.pi * I * T.L n z + m * (2 * Real.pi * I) := by
    rw [map_add, h]; push_cast; ring
  rw [e, h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, e]

theorem L_ω₁ (n : Fin 2 → ℤ) : T.L n T.ω₁ = n 0 := by rw [L_apply, T.x₁, T.y₁]; simp

theorem L_ω₂ (n : Fin 2 → ℤ) : T.L n T.ω₂ = n 1 := by rw [L_apply, T.x₂, T.y₂]; simp

/-! ### Periodic functions and their integrals -/

/-- Smooth periodic functions. -/
structure Per (F : ℂ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ F
  p₁ : ∀ z, F (z + T.ω₁) = F z
  p₂ : ∀ z, F (z + T.ω₂) = F z

variable {T} {F G : ℂ → ℂ}

theorem Per.D (hF : T.Per F) (v : ℂ) : T.Per (D v F) := by
  have h : ∀ w, (∀ z, F (z + w) = F z) → ∀ z, TorusPoisson.D v F (z + w) = TorusPoisson.D v F z := by
    intro w hw z
    have h1 : fderiv ℝ (fun z => F (z + w)) z = fderiv ℝ F (z + w) := fderiv_comp_add_right w
    rw [TorusPoisson.D, ← h1, funext hw, TorusPoisson.D]
  exact ⟨(hF.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, h _ hF.p₁, h _ hF.p₂⟩

theorem Per.e (n : Fin 2 → ℤ) : T.Per (T.e n) :=
  ⟨T.contDiff_e n, fun z => T.e_add n z _ _ (T.L_ω₁ n), fun z => T.e_add n z _ _ (T.L_ω₂ n)⟩

theorem Per.mul (hF : T.Per F) (hG : T.Per G) : T.Per fun z => F z * G z :=
  ⟨hF.smooth.mul hG.smooth, fun z => by rw [hF.p₁, hG.p₁], fun z => by rw [hF.p₂, hG.p₂]⟩

theorem Per.sub (hF : T.Per F) (hG : T.Per G) : T.Per fun z => F z - G z :=
  ⟨hF.smooth.sub hG.smooth, fun z => by rw [hF.p₁, hG.p₁], fun z => by rw [hF.p₂, hG.p₂]⟩

variable (T) in
/-- The point with the coordinates `q`. -/
def pt (q : ℝ × ℝ) : ℂ := q.1 * T.ω₁ + q.2 * T.ω₂

theorem continuous_pt : Continuous T.pt := by unfold pt; fun_prop

variable (T) in
/-- The mean of a periodic function. -/
def mean (F : ℂ → ℂ) : ℂ := ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F (T.pt q)

theorem integrable_pt (hF : Continuous F) :
    IntegrableOn (fun q => F (T.pt q)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  (hF.comp continuous_pt).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem mean_add (hF : Continuous F) (hG : Continuous G) :
    T.mean (fun z => F z + G z) = T.mean F + T.mean G :=
  integral_add (integrable_pt hF) (integrable_pt hG)

theorem cont_mul (c : ℂ) (hF : Continuous F) : Continuous fun z => c * F z := continuous_const.mul hF

theorem mean_mul (c : ℂ) : T.mean (fun z => c * F z) = c * T.mean F := integral_const_mul c _

theorem integral_line (hF : ContDiff ℝ ∞ F) (z w : ℂ) (hw : F (z + w) = F z) :
    ∫ t in Icc (0 : ℝ) 1, D w F (z + t * w) = 0 := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F (z + t * w)) (D w F (z + t * w)) t := by
    intro t
    have h2 : HasDerivAt (fun t : ℝ => z + t * w) w t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const w).const_add z
    exact ((hF.differentiable (by simp)) (z + t * w)).hasFDerivAt.comp_hasDerivAt t h2
  have h3 : Continuous fun t : ℝ => D w F (z + t * w) := by
    have h4 : Continuous (D w F) := (hF.continuous_fderiv (by simp)).clm_apply continuous_const
    fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t) (h3.intervalIntegrable _ _)]
  simp [hw]

/-- The mean of a derivative is zero. -/
theorem mean_D (hF : T.Per F) (v : ℂ) : T.mean (D v F) = 0 := by
  have hc : ∀ w, Continuous (TorusPoisson.D w F) := fun w => (hF.D w).smooth.continuous
  have h2 : T.mean (TorusPoisson.D T.ω₂ F) = 0 := by
    have h := integrable_pt (T := T) (hc T.ω₂)
    rw [mean, Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    exact integral_line hF.smooth (x * T.ω₁) T.ω₂ (hF.p₂ _)
  have h1 : T.mean (TorusPoisson.D T.ω₁ F) = 0 := by
    have h := integrable_pt (T := T) (hc T.ω₁)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
    rw [mean, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ h]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    refine Eq.trans ?_ (integral_line hF.smooth (y * T.ω₂) T.ω₁ (hF.p₁ _))
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact congrArg (TorusPoisson.D T.ω₁ F) (add_comm _ _)
  have h3 : TorusPoisson.D v F = fun z => (T.X v : ℂ) * TorusPoisson.D T.ω₁ F z +
      (T.Y v : ℂ) * TorusPoisson.D T.ω₂ F z := by
    funext z
    have h4 : v = T.X v • T.ω₁ + T.Y v • T.ω₂ := by
      rw [Complex.real_smul, Complex.real_smul]; exact (T.rep v).symm
    conv_lhs => rw [TorusPoisson.D, h4]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    rfl
  rw [h3, mean_add (cont_mul _ (hc _)) (cont_mul _ (hc _)), mean_mul, mean_mul, h1, h2]
  simp

/-! ### Fourier coefficients -/

variable (T) in
/-- The Fourier coefficient. -/
def coef (F : ℂ → ℂ) (n : Fin 2 → ℤ) : ℂ := T.mean fun z => F z * T.e (-n) z

theorem coef_D (hF : T.Per F) (v : ℂ) (n : Fin 2 → ℤ) :
    T.coef (D v F) n = 2 * Real.pi * I * T.L n v * T.coef F n := by
  have h1 := mean_D (hF.mul (Per.e (-n))) v
  have h2 : TorusPoisson.D v (fun z => F z * T.e (-n) z) = fun z => TorusPoisson.D v F z * T.e (-n) z +
      -(2 * Real.pi * I * T.L n v) * (F z * T.e (-n) z) := by
    funext z
    have h3 := ((hF.smooth.differentiable (by simp)) z).hasFDerivAt.mul (T.hasFDerivAt_e (-n) z)
    change fderiv ℝ (F * T.e (-n)) z v = _
    rw [h3.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply, smul_eq_mul,
      L_neg, TorusPoisson.D]
    push_cast
    ring
  have hc : ∀ {F : ℂ → ℂ}, T.Per F → Continuous fun z => F z * T.e (-n) z := fun h =>
    (h.mul (Per.e (-n))).smooth.continuous
  rw [h2, mean_add (hc (hF.D v)) (cont_mul _ (hc hF)), mean_mul] at h1
  rw [coef, coef]
  linear_combination h1

theorem coef_sub (hF : T.Per F) (hG : T.Per G) (n : Fin 2 → ℤ) :
    T.coef (fun z => F z - G z) n = T.coef F n - T.coef G n := by
  have hc : ∀ {F : ℂ → ℂ}, T.Per F → Continuous fun z => F z * T.e (-n) z := fun h =>
    (h.mul (Per.e (-n))).smooth.continuous
  have h := mean_add (T := T) (hc hF) (cont_mul (-1) (hc hG))
  rw [mean_mul] at h
  rw [coef, coef, coef, sub_eq_add_neg, ← neg_one_mul (T.mean _), ← h]
  congr 1
  funext z
  ring

theorem exists_bound (hF : T.Per F) : ∃ B : ℝ, ∀ n, ‖T.coef F n‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    ).exists_bound_of_continuousOn (hF.smooth.continuous.comp (continuous_pt (T := T))).continuousOn
  refine ⟨B * (volume : Measure (ℝ × ℝ)).real (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), fun n => ?_⟩
  refine norm_setIntegral_le_of_norm_le_const ?_ fun q hq => ?_
  · exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  · rw [norm_mul, norm_e, mul_one]
    exact hB q hq

theorem exists_decay (hF : T.Per F) :
    ∃ C : ℝ, ∀ n, ‖T.coef F n‖ ≤ C * ((1 + (n 0 : ℝ) ^ 2)⁻¹ * (1 + (n 1 : ℝ) ^ 2)⁻¹) := by
  have key : ∀ (w : ℂ) (i : Fin 2), (∀ n, T.L n w = n i) → ∀ {F : ℂ → ℂ}, T.Per F → ∀ n,
      T.coef (fun z => F z - D w (D w F) z) n = (1 + (2 * Real.pi) ^ 2 * (n i : ℝ) ^ 2 : ℝ) * T.coef F n := by
    intro w i hw F hF n
    rw [coef_sub hF ((hF.D w).D w), coef_D (hF.D w), coef_D hF, hw]
    push_cast
    linear_combination -(2 * Real.pi) ^ 2 * (n i : ℂ) ^ 2 * T.coef F n * I_sq
  have h1 := hF.sub ((hF.D T.ω₁).D T.ω₁)
  obtain ⟨B, hB⟩ := exists_bound (h1.sub ((h1.D T.ω₂).D T.ω₂))
  refine ⟨B, fun n => ?_⟩
  have h2 := hB n
  rw [key T.ω₂ 1 T.L_ω₂ h1, key T.ω₁ 0 T.L_ω₁ hF, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h2
  have h3 : ∀ x : ℝ, 1 + x ^ 2 ≤ 1 + (2 * Real.pi) ^ 2 * x ^ 2 := fun x => by
    have h4 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith [sq_nonneg x]
  have h5 : (1 + (n 1 : ℝ) ^ 2) * ((1 + (n 0 : ℝ) ^ 2) * ‖T.coef F n‖) ≤ B :=
    le_trans (mul_le_mul (h3 _) (mul_le_mul_of_nonneg_right (h3 _) (norm_nonneg _)) (by positivity)
      (by positivity)) h2
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

theorem summable_square : Summable fun n : Fin 2 → ℤ => (1 + (n 0 : ℝ) ^ 2)⁻¹ * (1 + (n 1 : ℝ) ^ 2)⁻¹ := by
  have h1 : Summable fun m : ℤ => (1 + (m : ℝ) ^ 2)⁻¹ := by
    have h2 : Summable fun m : ℤ => 1 / (m : ℝ) ^ 2 + if m = 0 then 1 else 0 :=
      ((Real.summable_one_div_int_pow (p := 2)).2 one_lt_two).add (hasSum_ite_eq 0 1).summable
    refine h2.of_nonneg_of_le (fun m => by positivity) fun m => ?_
    by_cases hm : m = 0
    · simp [hm]
    · have : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
      rw [if_neg hm, add_zero, one_div]
      gcongr
      linarith
  have h3 := h1.mul_of_nonneg h1 (fun m => by positivity) fun m => by positivity
  exact (finTwoArrowEquiv ℤ).summable_iff.2 h3

theorem summable_coef (hF : T.Per F) : Summable fun n => ‖T.coef F n‖ := by
  obtain ⟨C, hC⟩ := exists_decay hF
  exact (summable_square.mul_left C).of_nonneg_of_le (fun n => norm_nonneg _) hC

theorem summable_coef_L (hF : T.Per F) (v : ℂ) : Summable fun n => ‖T.coef F n‖ * |T.L n v| := by
  refine ((summable_coef (hF.D v)).mul_left (2 * Real.pi)⁻¹).congr fun n => ?_
  rw [coef_D hF, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_I,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, norm_ofNat]
  field_simp

/-! ### The solution operator -/

variable (T) in
/-- The symbol of the Laplacian, without the factor. -/
def q (n : Fin 2 → ℤ) : ℝ := T.L n 1 ^ 2 + T.L n I ^ 2

theorem one_le_q {n : Fin 2 → ℤ} (hn : n ≠ 0) : 1 ≤ (‖T.ω₁‖ ^ 2 + ‖T.ω₂‖ ^ 2) * T.q n := by
  have h1 : ∀ w : ℂ, T.L n w ^ 2 ≤ ‖w‖ ^ 2 * T.q n := fun w => by
    rw [T.L_eq n w, Complex.sq_norm, Complex.normSq_apply, q]
    nlinarith [sq_nonneg (w.re * T.L n I - w.im * T.L n 1)]
  have h2 : (1 : ℤ) ≤ n 0 ^ 2 + n 1 ^ 2 := by
    by_contra h
    have h3 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    have h4 : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    exact hn (funext (Fin.forall_fin_two.2 ⟨h3, h4⟩))
  have h5 : (1 : ℝ) ≤ (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 := by exact_mod_cast h2
  have h6 := h1 T.ω₁
  have h7 := h1 T.ω₂
  rw [T.L_ω₁] at h6
  rw [T.L_ω₂] at h7
  linarith

variable (T) in
/-- The inverse of the symbol. -/
def κ (n : Fin 2 → ℤ) : ℂ := if n = 0 then 0 else -(((2 * Real.pi) ^ 2 * T.q n : ℝ) : ℂ)⁻¹

variable (T) in
/-- A bound for the inverse of the symbol. -/
def S : ℝ := ‖T.ω₁‖ ^ 2 + ‖T.ω₂‖ ^ 2

theorem S_nonneg : 0 ≤ T.S := by unfold S; positivity

theorem norm_κ_le (n : Fin 2 → ℤ) : ‖T.κ n‖ ≤ T.S := by
  by_cases hn : n = 0
  · rw [κ, if_pos hn, norm_zero]; exact S_nonneg
  · have h1 : 1 ≤ T.S * T.q n := one_le_q hn
    have h2 : 0 ≤ T.q n := by unfold q; positivity
    have h3 : 0 < T.q n := h2.lt_of_ne fun h => by rw [← h, mul_zero] at h1; linarith
    rw [κ, if_neg hn, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_le_comm₀ (by positivity) (by nlinarith [S_nonneg (T := T)])]
    rw [inv_le_iff_one_le_mul₀ (by nlinarith [S_nonneg (T := T)])]
    have h4 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith [mul_le_mul_of_nonneg_right h4 h2, S_nonneg (T := T)]

variable (T) in
/-- The Fourier series divided by the symbol. -/
def K (F : ℂ → ℂ) (z : ℂ) : ℂ := ∑' n, T.κ n * T.coef F n * T.e n z

theorem summable_K (hF : T.Per F) (z : ℂ) : Summable fun n => T.κ n * T.coef F n * T.e n z := by
  refine ((summable_coef hF).mul_left T.S).of_norm_bounded fun n => ?_
  rw [norm_mul, norm_mul, norm_e, mul_one]
  gcongr
  exact norm_κ_le n

theorem hasFDerivAt_K (hF : T.Per F) (z : ℂ) :
    HasFDerivAt (T.K F) (∑' n, (T.κ n * T.coef F n) •
      ((2 * Real.pi * I * T.e n z) • ofRealCLM.comp (T.L n))) z ∧
    Summable fun n => (T.κ n * T.coef F n) • ((2 * Real.pi * I * T.e n z) • ofRealCLM.comp (T.L n)) := by
  let u : (Fin 2 → ℤ) → ℝ := fun n =>
    T.S * (2 * Real.pi) * (‖T.coef F n‖ * |T.L n 1| + ‖T.coef F n‖ * |T.L n I|)
  have hu : Summable u := ((summable_coef_L hF 1).add (summable_coef_L hF I)).mul_left _
  have hb : ∀ n z, ‖(T.κ n * T.coef F n) • ((2 * Real.pi * I * T.e n z) • ofRealCLM.comp (T.L n))‖ ≤ u n := by
    intro n z
    have h1 : ‖ofRealCLM.comp (T.L n)‖ ≤ |T.L n 1| + |T.L n I| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      rw [ContinuousLinearMap.comp_apply, ofRealCLM_apply, Complex.norm_real, T.L_eq n w, Real.norm_eq_abs]
      calc |w.re * T.L n 1 + w.im * T.L n I| ≤ |w.re| * |T.L n 1| + |w.im| * |T.L n I| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ ‖w‖ * |T.L n 1| + ‖w‖ * |T.L n I| := by
            gcongr
            exacts [Complex.abs_re_le_norm w, Complex.abs_im_le_norm w]
        _ = _ := by ring
    have h2 : ‖2 * Real.pi * I * T.e n z‖ = 2 * Real.pi := by
      rw [norm_mul, norm_e, norm_mul, norm_mul, norm_I, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      simp
    rw [norm_smul, norm_smul, h2, norm_mul]
    calc ‖T.κ n‖ * ‖T.coef F n‖ * (2 * Real.pi * ‖ofRealCLM.comp (T.L n)‖) ≤
        T.S * ‖T.coef F n‖ * (2 * Real.pi * (|T.L n 1| + |T.L n I|)) := by
          gcongr
          · exact mul_nonneg S_nonneg (norm_nonneg _)
          · exact norm_κ_le n
      _ = u n := by simp only [u]; ring
  refine ⟨hasFDerivAt_tsum hu (fun n x => ?_) hb (summable_K hF 0) z, hu.of_norm_bounded fun n => hb n z⟩
  exact (T.hasFDerivAt_e n x).const_smul (T.κ n * T.coef F n)

/-- The solution operator commutes with derivatives. -/
theorem D_K (hF : T.Per F) (v : ℂ) : D v (T.K F) = T.K (D v F) := by
  funext z
  obtain ⟨h1, h2⟩ := hasFDerivAt_K hF z
  rw [TorusPoisson.D, h1.fderiv, K]
  refine ((ContinuousLinearMap.apply ℝ ℂ v).map_tsum h2).trans (tsum_congr fun n => ?_)
  rw [coef_D hF]
  simp only [ContinuousLinearMap.apply_apply, smul_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply,
    smul_eq_mul]
  ring

theorem contDiff_K (k : ℕ) : ∀ {F : ℂ → ℂ}, T.Per F → ContDiff ℝ k (T.K F) := by
  induction k with
  | zero =>
    intro F hF
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun z => (hasFDerivAt_K hF z).1.continuousAt)
  | succ k ih =>
    intro F hF
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (hasFDerivAt_K hF z).1.differentiableAt, fun h => absurd h (by simp), ?_⟩
    refine contDiff_clm_apply_iff.2 fun v => ?_
    have h1 := ih (hF.D v)
    rw [← D_K hF v] at h1
    exact h1

theorem Per.K (hF : T.Per F) : T.Per (T.K F) :=
  ⟨contDiff_infty.2 fun k => contDiff_K k hF,
    fun z => tsum_congr fun n => by rw [(Per.e (T := T) n).p₁],
    fun z => tsum_congr fun n => by rw [(Per.e (T := T) n).p₂]⟩

/-! ### The Fourier series -/

theorem Per.int (hF : T.Per F) (z : ℂ) (m n : ℤ) : F (z + (m * T.ω₁ + n * T.ω₂)) = F z := by
  have h1 : Function.Periodic F T.ω₁ := hF.p₁
  have h2 : Function.Periodic F T.ω₂ := hF.p₂
  rw [← add_assoc, h2.int_mul n, h1.int_mul m]

/-- The projection of the plane onto the torus. -/
def proj (t : Fin 2 → ℝ) : UnitAddTorus (Fin 2) := fun i => (t i : UnitAddCircle)

theorem proj_quot : IsOpenQuotientMap proj :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

theorem exists_descend (hF : T.Per F) : ∃ G : C(UnitAddTorus (Fin 2), ℂ),
    ∀ t : Fin 2 → ℝ, G (proj t) = F (T.pt (t 0, t 1)) := by
  let G : UnitAddTorus (Fin 2) → ℂ := fun x =>
    F (T.pt (Function.surjInv proj_quot.surjective x 0, Function.surjInv proj_quot.surjective x 1))
  have hG : ∀ t : Fin 2 → ℝ, G (proj t) = F (T.pt (t 0, t 1)) := by
    intro t
    have h1 := Function.surjInv_eq proj_quot.surjective (proj t)
    set s := Function.surjInv proj_quot.surjective (proj t) with hs
    have h2 : ∀ i, ∃ m : ℤ, s i = t i + m := by
      intro i
      have h3 : ((s i : ℝ) : UnitAddCircle) = (t i : ℝ) := congrFun h1 i
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h3.symm)
      refine ⟨m, ?_⟩
      rw [zsmul_eq_mul, mul_one] at hm
      linarith
    obtain ⟨m, hm⟩ := h2 0
    obtain ⟨n, hn⟩ := h2 1
    change F (T.pt (s 0, s 1)) = _
    rw [← hF.int (T.pt (t 0, t 1)) m n, hm, hn]
    congr 1
    simp only [pt]
    push_cast
    ring
  refine ⟨⟨G, proj_quot.isQuotientMap.continuous_iff.2 ?_⟩, hG⟩
  have h4 : G ∘ proj = fun t => F (T.pt (t 0, t 1)) := funext hG
  rw [h4]
  exact hF.smooth.continuous.comp (continuous_pt.comp (by fun_prop))

theorem mFourier_proj (n : Fin 2 → ℤ) (t : Fin 2 → ℝ) :
    UnitAddTorus.mFourier n (proj t) = T.e n (T.pt (t 0, t 1)) := by
  change ∏ i, fourier (n i) ((t i : ℝ) : UnitAddCircle) = _
  have h1 : T.L n (T.pt (t 0, t 1)) = n 0 * t 0 + n 1 * t 1 := by
    have h2 : T.pt (t 0, t 1) = t 0 • T.ω₁ + t 1 • T.ω₂ := by
      rw [Complex.real_smul, Complex.real_smul]; rfl
    rw [h2, map_add, map_smul, map_smul, L_ω₁, L_ω₂, smul_eq_mul, smul_eq_mul]
    ring
  rw [Fin.prod_univ_two, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add, e, h1]
  congr 1
  push_cast
  ring

theorem hasSum_fourier (hF : T.Per F) (z : ℂ) : HasSum (fun n => T.coef F n * T.e n z) (F z) := by
  obtain ⟨G, hG⟩ := exists_descend hF
  have h1 : ∀ n, UnitAddTorus.mFourierCoeff G n = T.coef F n := by
    intro n
    rw [UnitAddTorus.mFourierCoeff_eq_integral G n 0]
    have h2 : {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin 2 → ℝ) i) ((0 : Fin 2 → ℝ) i + 1)} =
        MeasurableEquiv.finTwoArrow ⁻¹' (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
      ext x
      simp [Fin.forall_fin_two]
    have h3 : ∀ x : Fin 2 → ℝ, UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) •
        G (fun i => (x i : UnitAddCircle)) =
        (fun q : ℝ × ℝ => F (T.pt q) * T.e (-n) (T.pt q)) (MeasurableEquiv.finTwoArrow x) := by
      intro x
      rw [smul_eq_mul, mul_comm]
      exact congrArg₂ (· * ·) (hG x) (mFourier_proj (-n) x)
    simp only [h3]
    rw [h2, (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.measurableEmbedding _) (fun q : ℝ × ℝ => F (T.pt q) * T.e (-n) (T.pt q))]
    refine setIntegral_congr_set ?_
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioc_ae_eq_Icc
  have h4 : Summable (UnitAddTorus.mFourierCoeff G) := by
    rw [funext h1]
    exact (summable_coef hF).of_norm
  have h5 := UnitAddTorus.hasSum_mFourier_series_apply_of_summable h4 (proj fun i => ![T.X z, T.Y z] i)
  have h6 : T.pt (T.X z, T.Y z) = z := T.rep z
  rw [hG] at h5
  simp only [mFourier_proj (T := T), h1, Matrix.cons_val_zero, Matrix.cons_val_one, h6, smul_eq_mul] at h5
  exact h5

/-! ### The Laplacian -/

theorem laplacian_eq {G : ℂ → ℂ} (hG : ContDiff ℝ ∞ G) (z : ℂ) :
    Δ G z = D 1 (D 1 G) z + D I (D I G) z := by
  have h1 : ∀ v, iteratedFDeriv ℝ 2 G z ![v, v] = D v (D v G) z := by
    intro v
    have h2 : DifferentiableAt ℝ (fderiv ℝ G) z :=
      ((hG.fderiv_right (m := 1) (by simp)).differentiable (by simp)) z
    rw [iteratedFDeriv_two_apply, D]
    have h3 : fderiv ℝ (D v G) z = (fderiv ℝ (fderiv ℝ G) z).flip v := by
      have h4 := h2.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
      refine h4.fderiv.trans ?_
      ext w
      simp
    rw [h3]
    simp
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  exact congrArg₂ (· + ·) (h1 1) (h1 I)

/-- The solution operator inverts the Laplacian on functions with mean zero. -/
theorem laplacian_K (hF : T.Per F) (h0 : T.mean F = 0) (z : ℂ) : Δ (T.K F) z = F z := by
  have h1 : ∀ v, D v (D v (T.K F)) = T.K (D v (D v F)) := fun v => by
    rw [D_K hF, D_K (hF.D v)]
  rw [laplacian_eq hF.K.smooth, h1, h1, K, K, ← (summable_K ((hF.D 1).D 1) z).tsum_add
    (summable_K ((hF.D I).D I) z), ← (hasSum_fourier hF z).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [coef_D (hF.D 1), coef_D hF, coef_D (hF.D I), coef_D hF, κ]
  split_ifs with hn
  · have h2 : T.coef F 0 = 0 := by
      rw [coef, ← h0]
      congr 1
      funext w
      rw [neg_zero, e_zero, mul_one]
    rw [hn, h2]
    simp
  · have h3 : (T.q n : ℂ) ≠ 0 := by
      intro h
      have h4 := one_le_q (T := T) hn
      rw [Complex.ofReal_eq_zero.1 h, mul_zero] at h4
      linarith
    have h5 : (T.q n : ℂ) = (T.L n 1 : ℂ) ^ 2 + (T.L n I : ℂ) ^ 2 := by rw [q]; push_cast; ring
    have h6 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
    rw [h5, I_sq]
    ring

end Lat

end TorusPoisson

open TorusPoisson in
/-- **The Poisson equation** for the lattice spanned by `ω₁` and `ω₂`. -/
theorem exists_poisson {ω₁ ω₂ : ℂ} (hω : LinearIndependent ℝ ![ω₁, ω₂]) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h₁ : ∀ z, f (z + ω₁) = f z) (h₂ : ∀ z, f (z + ω₂) = f z)
    (h₀ : ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f (q.1 * ω₁ + q.2 * ω₂) = 0) :
    ∃ u : ℂ → ℝ, ContDiff ℝ ∞ u ∧ (∀ z, u (z + ω₁) = u z) ∧ (∀ z, u (z + ω₂) = u z) ∧ ∀ z, Δ u z = f z := by
  obtain ⟨T, rfl, rfl⟩ := exists_lat hω
  have hF : T.Per fun z => (f z : ℂ) :=
    ⟨ofRealCLM.contDiff.comp hf, fun z => by rw [h₁], fun z => by rw [h₂]⟩
  have h0 : T.mean (fun z => (f z : ℂ)) = 0 := by
    have h1 : T.mean (fun z => (f z : ℂ)) =
        ((∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f (q.1 * T.ω₁ + q.2 * T.ω₂) : ℝ) : ℂ) :=
      integral_ofReal
    rw [h1, h₀, Complex.ofReal_zero]
  refine ⟨fun z => (T.K (fun z => (f z : ℂ)) z).re, reCLM.contDiff.comp hF.K.smooth,
    fun z => congrArg Complex.re (hF.K.p₁ z), fun z => congrArg Complex.re (hF.K.p₂ z), fun z => ?_⟩
  have h2 := (hF.K.smooth.contDiffAt (x := z)).of_le (m := 2) (by simp) |>.laplacian_CLM_comp_left
    (l := reCLM)
  refine h2.trans ?_
  rw [Function.comp_apply, Lat.laplacian_K hF h0]
  exact Complex.ofReal_re _

end LaughlinBerry
