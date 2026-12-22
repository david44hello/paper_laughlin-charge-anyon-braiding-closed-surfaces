-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Operators with exponential off-diagonal decay

On `L²(X, ν)` with a pseudometric `r x y` an operator is tame if it is bounded, with one constant, in the
norms with the weights `exp (± 2 ε √(1 + r x y ²))` for all points `x`. Products, adjoints and
multiplications by bounded functions are tame. A tame operator maps a vector that lives near `x` to a
vector with exponentially small tails.
-/

open MeasureTheory Set Complex
open scoped InnerProductSpace

noncomputable section

namespace LaughlinBerry

variable {X : Type} [MeasurableSpace X] {ν : Measure X}

/-- A symmetric function with the triangle inequality, bounded and measurable. -/
structure DistFun (X : Type) [MeasurableSpace X] where
  r : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ r x y
  self : ∀ x, r x x = 0
  symm : ∀ x y, r x y = r y x
  tri : ∀ x y z, r x z ≤ r x y + r y z
  bdd : ∃ B, ∀ x y, r x y ≤ B
  meas : ∀ x, Measurable (r x)

/-- The square of the weighted norm `∫ |f|² exp (2 σ √(1 + r(x, ·)²)) dν`. -/
def wnorm (d : DistFun X) (ν : Measure X) (σ : ℝ) (x : X) (f : Lp ℂ 2 ν) : ℝ :=
  ∫ y, ‖f y‖ ^ 2 * Real.exp (2 * σ * √(1 + d.r x y ^ 2)) ∂ν

/-- The operator is bounded by `C`, also in all weighted norms with the rates `ε` and `-ε`. -/
def Tame (d : DistFun X) (ε C : ℝ) (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) : Prop :=
  0 ≤ C ∧ ‖T‖ ≤ C ∧ ∀ x f, wnorm d ν ε x (T f) ≤ C ^ 2 * wnorm d ν ε x f ∧
    wnorm d ν (-ε) x (T f) ≤ C ^ 2 * wnorm d ν (-ε) x f

/-- The operator is the multiplication by the function `m`. -/
def IsMult (m : X → ℂ) (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) : Prop := ∀ f, T f =ᵐ[ν] fun x => m x * f x

variable {d : DistFun X} {ε C C' : ℝ} {S T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}

namespace Tame

variable (d : DistFun X) (σ : ℝ) (x : X)

/-- The weight in `wnorm`. -/
def wt (y : X) : ℝ := Real.exp (2 * σ * √(1 + d.r x y ^ 2))

/-- The square root of the weight. -/
def hw (y : X) : ℝ := Real.exp (σ * √(1 + d.r x y ^ 2))

theorem wt_pos (y : X) : 0 < wt d σ x y := Real.exp_pos _

theorem hw_pos (y : X) : 0 < hw d σ x y := Real.exp_pos _

theorem hw_sq (y : X) : hw d σ x y ^ 2 = wt d σ x y := by
  rw [hw, wt, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem hw_neg_mul (y : X) : hw d (-σ) x y * hw d σ x y = 1 := by
  rw [hw, hw, ← Real.exp_add]
  simp

theorem measurable_wt : Measurable (wt d σ x) :=
  Real.measurable_exp.comp ((((d.meas x).pow_const 2).const_add 1).sqrt.const_mul _)

theorem measurable_hw : Measurable (hw d σ x) :=
  Real.measurable_exp.comp ((((d.meas x).pow_const 2).const_add 1).sqrt.const_mul _)

theorem le_root (y : X) : d.r x y ≤ √(1 + d.r x y ^ 2) :=
  Real.le_sqrt_of_sq_le (by linarith)

theorem root_le (y : X) : √(1 + d.r x y ^ 2) ≤ 1 + d.r x y := by
  have h := d.nonneg x y
  exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

theorem exists_hw_le : ∃ B, 0 ≤ B ∧ ∀ y, hw d σ x y ≤ B := by
  obtain ⟨B, hB⟩ := d.bdd
  refine ⟨Real.exp (|σ| * (1 + B)), (Real.exp_pos _).le, fun y => Real.exp_le_exp.2 ?_⟩
  have h1 := root_le d x y
  have h2 := hB x y
  calc σ * √(1 + d.r x y ^ 2) ≤ |σ| * √(1 + d.r x y ^ 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self σ) (Real.sqrt_nonneg _)
    _ ≤ |σ| * (1 + B) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg σ)

theorem exists_wt_le : ∃ B, 0 ≤ B ∧ ∀ y, wt d σ x y ≤ B := by
  obtain ⟨B, hB0, hB⟩ := exists_hw_le d σ x
  refine ⟨B ^ 2, by positivity, fun y => ?_⟩
  rw [← hw_sq]
  exact pow_le_pow_left₀ (hw_pos d σ x y).le (hB y) 2

variable {d σ x}

theorem integrable_sq (f : Lp ℂ 2 ν) : Integrable (fun y => ‖f y‖ ^ 2) ν :=
  (Lp.memLp f).integrable_norm_pow (by norm_num)

theorem norm_sq_eq (f : Lp ℂ 2 ν) : ‖f‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 ∂ν := by
  have h : ((‖f‖ ^ 2 : ℝ) : ℂ) = ((∫ y, ‖f y‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    rw [Complex.ofReal_pow]
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm.trans ?_
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp [inner_self_eq_norm_sq_to_K]
  exact_mod_cast h

theorem integrable_wt (f : Lp ℂ 2 ν) : Integrable (fun y => ‖f y‖ ^ 2 * wt d σ x y) ν := by
  obtain ⟨B, _, hB⟩ := exists_wt_le d σ x
  refine (integrable_sq f).mul_bdd (c := B) (measurable_wt d σ x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (wt_pos d σ x y).le]
  exact hB y

/-- Multiplication by a bounded measurable function. -/
theorem exists_mul {m : X → ℂ} (hm : Measurable m) {B : ℝ} (hB : ∀ x, ‖m x‖ ≤ B) :
    ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, IsMult m T := by
  have hmem : ∀ f : Lp ℂ 2 ν, MemLp (fun y => m y * f y) 2 ν := fun f =>
    (Lp.memLp f).of_le_mul (c := B)
      (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _))
  let L : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          Lp.coeFn_add f g, Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _)] with y h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
          Lp.coeFn_smul c f, Lp.coeFn_smul c ((hmem f).toLp _)] with y h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
  refine ⟨L.mkContinuous B fun f => ?_, fun f => (hmem f).coeFn_toLp⟩
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(hmem f).coeFn_toLp] with y h1
  change ‖(hmem f).toLp _ y‖ ≤ _
  rw [h1, norm_mul]
  exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)

variable (d ν σ x)

theorem exists_W : ∃ W : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, IsMult (fun y => (hw d σ x y : ℂ)) W := by
  obtain ⟨B, _, hB⟩ := exists_hw_le d σ x
  refine exists_mul (Complex.measurable_ofReal.comp (measurable_hw d σ x)) (B := B) fun y => ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (hw_pos d σ x y).le]
  exact hB y

/-- Multiplication by the square root of the weight. -/
def W : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := (exists_W (ν := ν) d σ x).choose

theorem W_spec : IsMult (fun y => (hw d σ x y : ℂ)) (W ν d σ x) :=
  (exists_W (ν := ν) d σ x).choose_spec

variable {d ν σ x}

theorem wnorm_eq (f : Lp ℂ 2 ν) : wnorm d ν σ x f = ‖W ν d σ x f‖ ^ 2 := by
  rw [norm_sq_eq]
  refine integral_congr_ae ?_
  filter_upwards [W_spec ν d σ x f] with y hy
  rw [hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos d σ x y).le, mul_pow, hw_sq, wt,
    mul_comm]

theorem W_neg_W (f : Lp ℂ 2 ν) : W ν d (-σ) x (W ν d σ x f) = f := by
  refine Lp.ext ?_
  filter_upwards [W_spec ν d (-σ) x (W ν d σ x f), W_spec ν d σ x f] with y h1 h2
  rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, hw_neg_mul, Complex.ofReal_one, one_mul]

theorem inner_W (f g : Lp ℂ 2 ν) : ⟪W ν d σ x f, g⟫_ℂ = ⟪f, W ν d σ x g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [W_spec ν d σ x f, W_spec ν d σ x g] with y h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem wnorm_le_iff {C : ℝ} (hC : 0 ≤ C) (f g : Lp ℂ 2 ν) :
    wnorm d ν σ x g ≤ C ^ 2 * wnorm d ν σ x f ↔ ‖W ν d σ x g‖ ≤ C * ‖W ν d σ x f‖ := by
  rw [wnorm_eq, wnorm_eq, ← mul_pow]
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero

/-- Tameness in terms of the norms of the weighted vectors. -/
theorem tame_iff {d : DistFun X} {ε C : ℝ} {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} :
    Tame d ε C T ↔ 0 ≤ C ∧ ‖T‖ ≤ C ∧ ∀ x f, ‖W ν d ε x (T f)‖ ≤ C * ‖W ν d ε x f‖ ∧
      ‖W ν d (-ε) x (T f)‖ ≤ C * ‖W ν d (-ε) x f‖ := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h1, fun x f => ⟨(wnorm_le_iff h0 _ _).1 (h2 x f).1, (wnorm_le_iff h0 _ _).1 (h2 x f).2⟩⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h1, fun x f => ⟨(wnorm_le_iff h0 _ _).2 (h2 x f).1, (wnorm_le_iff h0 _ _).2 (h2 x f).2⟩⟩

/-- Duality for bounds in weighted norms: `A` is a symmetric weight with the symmetric left inverse `A'`. -/
theorem adjoint_bound_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A A' T : E →L[ℂ] E} (hA : ∀ f g, ⟪A f, g⟫_ℂ = ⟪f, A g⟫_ℂ) (hA' : ∀ f g, ⟪A' f, g⟫_ℂ = ⟪f, A' g⟫_ℂ)
    (hAA : ∀ f, A' (A f) = f) {C : ℝ} (h : ∀ f, ‖A' (T f)‖ ≤ C * ‖A' f‖) (f : E) :
    ‖A (ContinuousLinearMap.adjoint T f)‖ ≤ C * ‖A f‖ := by
  obtain ⟨g, hg⟩ : ∃ g, g = A (ContinuousLinearMap.adjoint T f) := ⟨_, rfl⟩
  rw [← hg]
  have h1 : ⟪g, g⟫_ℂ = ⟪A f, A' (T (A g))⟫_ℂ := by
    calc ⟪g, g⟫_ℂ = ⟪A (ContinuousLinearMap.adjoint T f), g⟫_ℂ := by rw [← hg]
      _ = ⟪f, T (A g)⟫_ℂ := by rw [hA, ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪A f, A' (T (A g))⟫_ℂ := by rw [← hA', hAA]
  have h2 : ‖g‖ * ‖g‖ ≤ ‖A f‖ * (C * ‖g‖) := by
    have h3 := h (A g)
    rw [hAA] at h3
    calc ‖g‖ * ‖g‖ = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_mul_norm g).symm
      _ ≤ ‖⟪g, g⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖A f‖ * ‖A' (T (A g))‖ := by rw [h1]; exact norm_inner_le_norm _ _
      _ ≤ ‖A f‖ * (C * ‖g‖) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  rcases (norm_nonneg g).eq_or_lt with h0 | h0
  · have h3 := h (A (A f))
    rw [hAA] at h3
    rw [← h0]
    exact (norm_nonneg _).trans h3
  · refine le_of_mul_le_mul_right ?_ h0
    linarith

/-- The weighted bound of the adjoint with the rate `σ` from the bound with the rate `-σ`. -/
theorem adjoint_bound {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {C : ℝ}
    (h : ∀ f, ‖W ν d (-σ) x (T f)‖ ≤ C * ‖W ν d (-σ) x f‖) (f : Lp ℂ 2 ν) :
    ‖W ν d σ x (ContinuousLinearMap.adjoint T f)‖ ≤ C * ‖W ν d σ x f‖ :=
  adjoint_bound_aux inner_W inner_W W_neg_W h f

/-- The mass at distance at least `R` is controlled by the weighted norm. -/
theorem setIntegral_le (hσ : 0 ≤ σ) {R : ℝ} (g : Lp ℂ 2 ν) :
    ∫ y in {y | R ≤ d.r x y}, ‖g y‖ ^ 2 ∂ν ≤ Real.exp (-(2 * σ * R)) * wnorm d ν σ x g := by
  have hs : MeasurableSet {y | R ≤ d.r x y} := measurableSet_le measurable_const (d.meas x)
  have hi : Integrable (fun y => Real.exp (-(2 * σ * R)) * (‖g y‖ ^ 2 * wt d σ x y)) ν :=
    (integrable_wt g).const_mul _
  have h0 : ∀ y, 0 ≤ Real.exp (-(2 * σ * R)) * (‖g y‖ ^ 2 * wt d σ x y) := fun y =>
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (wt_pos d σ x y).le)
  calc ∫ y in {y | R ≤ d.r x y}, ‖g y‖ ^ 2 ∂ν
      ≤ ∫ y in {y | R ≤ d.r x y}, Real.exp (-(2 * σ * R)) * (‖g y‖ ^ 2 * wt d σ x y) ∂ν := by
        refine setIntegral_mono_on (integrable_sq g).integrableOn hi.integrableOn hs fun y hy => ?_
        have h1 : 1 ≤ Real.exp (-(2 * σ * R)) * wt d σ x y := by
          rw [wt, ← Real.exp_add]
          refine Real.one_le_exp ?_
          have h2 := mul_le_mul_of_nonneg_left (le_trans hy (le_root d x y)) hσ
          linarith
        have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖g y‖)
        linarith
    _ ≤ ∫ y, Real.exp (-(2 * σ * R)) * (‖g y‖ ^ 2 * wt d σ x y) ∂ν :=
        setIntegral_le_integral hi (Filter.Eventually.of_forall h0)
    _ = Real.exp (-(2 * σ * R)) * wnorm d ν σ x g := by
        rw [integral_const_mul]
        rfl

/-- The weighted norm of a vector that vanishes at distance larger than `ρ`. -/
theorem wnorm_le_of_near (hσ : 0 ≤ σ) {f : Lp ℂ 2 ν} {ρ : ℝ}
    (hf : ∀ᵐ y ∂ν, ρ < d.r x y → f y = 0) :
    wnorm d ν σ x f ≤ (Real.exp (σ * (1 + ρ)) * ‖f‖) ^ 2 := by
  have hE : Real.exp (σ * (1 + ρ)) ^ 2 = Real.exp (2 * σ * (1 + ρ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [mul_pow, norm_sq_eq, ← integral_const_mul]
  refine integral_mono_ae (integrable_wt f) ((integrable_sq f).const_mul _) ?_
  filter_upwards [hf] with y hy
  by_cases h : ρ < d.r x y
  · simp [hy h]
  · change ‖f y‖ ^ 2 * Real.exp (2 * σ * √(1 + d.r x y ^ 2)) ≤ _
    rw [mul_comm, hE]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left ((root_le d x y).trans (by linarith [not_lt.1 h])) (by linarith)

/-- Pointwise comparison of two weighted norms. -/
theorem wnorm_mult_le {m : X → ℂ} {Q : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hQ : IsMult m Q) {τ K : ℝ}
    (h : ∀ y, ‖m y‖ ^ 2 * wt d σ x y ≤ K * wt d τ x y) (g : Lp ℂ 2 ν) :
    wnorm d ν σ x (Q g) ≤ K * wnorm d ν τ x g := by
  have h1 : wnorm d ν τ x g = ∫ y, ‖g y‖ ^ 2 * wt d τ x y ∂ν := rfl
  rw [h1, ← integral_const_mul]
  refine integral_mono_ae (integrable_wt (Q g)) ((integrable_wt g).const_mul _) ?_
  filter_upwards [hQ g] with y hy
  change ‖Q g y‖ ^ 2 * wt d σ x y ≤ _
  rw [hy, norm_mul, mul_pow]
  have h2 := mul_le_mul_of_nonneg_left (h y) (sq_nonneg ‖g y‖)
  linarith

end Tame

theorem Tame.add (hS : Tame d ε C S) (hT : Tame d ε C' T) : Tame d ε (C + C') (S + T) := by
  obtain ⟨s0, s1, s2⟩ := Tame.tame_iff.1 hS
  obtain ⟨t0, t1, t2⟩ := Tame.tame_iff.1 hT
  refine Tame.tame_iff.2 ⟨add_nonneg s0 t0, (norm_add_le _ _).trans (add_le_add s1 t1), fun x f => ?_⟩
  rw [_root_.add_apply, map_add, map_add, add_mul, add_mul]
  exact ⟨(norm_add_le _ _).trans (add_le_add (s2 x f).1 (t2 x f).1),
    (norm_add_le _ _).trans (add_le_add (s2 x f).2 (t2 x f).2)⟩

theorem Tame.comp (hS : Tame d ε C S) (hT : Tame d ε C' T) : Tame d ε (C * C') (S ∘L T) := by
  obtain ⟨s0, s1, s2⟩ := Tame.tame_iff.1 hS
  obtain ⟨t0, t1, t2⟩ := Tame.tame_iff.1 hT
  refine Tame.tame_iff.2 ⟨mul_nonneg s0 t0,
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul s1 t1 (norm_nonneg _) s0), fun x f => ?_⟩
  rw [ContinuousLinearMap.comp_apply, mul_assoc, mul_assoc]
  exact ⟨(s2 x (T f)).1.trans (mul_le_mul_of_nonneg_left (t2 x f).1 s0),
    (s2 x (T f)).2.trans (mul_le_mul_of_nonneg_left (t2 x f).2 s0)⟩

theorem Tame.adjoint (hT : Tame d ε C T) : Tame d ε C (ContinuousLinearMap.adjoint T) := by
  obtain ⟨t0, t1, t2⟩ := Tame.tame_iff.1 hT
  refine Tame.tame_iff.2 ⟨t0, (LinearIsometryEquiv.norm_map _ T).trans_le t1, fun x f => ⟨?_, ?_⟩⟩
  · exact Tame.adjoint_bound (fun g => (t2 x g).2) f
  · exact Tame.adjoint_bound (fun g => by simpa only [neg_neg] using (t2 x g).1) f

theorem Tame.mono (hT : Tame d ε C T) (h : C ≤ C') : Tame d ε C' T := by
  obtain ⟨t0, t1, t2⟩ := Tame.tame_iff.1 hT
  exact Tame.tame_iff.2 ⟨t0.trans h, t1.trans h, fun x f =>
    ⟨(t2 x f).1.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)),
      (t2 x f).2.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩⟩

/-- A multiplication by a function that is bounded by `B` is tame. -/
theorem IsMult.tame {m : X → ℂ} (hT : IsMult m T) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, ‖m x‖ ≤ B) :
    Tame d ε B T := by
  have hsq : ∀ y, ‖m y‖ ^ 2 ≤ B ^ 2 := fun y => pow_le_pow_left₀ (norm_nonneg _) (hB y) 2
  refine ⟨hB0, ContinuousLinearMap.opNorm_le_bound _ hB0 fun f => ?_, fun x f => ⟨?_, ?_⟩⟩
  · refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hT f] with y hy
    rw [hy, norm_mul]
    exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)
  · exact Tame.wnorm_mult_le hT
      (fun y => mul_le_mul_of_nonneg_right (hsq y) (Tame.wt_pos d _ x y).le) f
  · exact Tame.wnorm_mult_le hT
      (fun y => mul_le_mul_of_nonneg_right (hsq y) (Tame.wt_pos d _ x y).le) f

/-- A bounded measurable function defines a multiplication operator. -/
theorem exists_isMult {m : X → ℂ} (hm : Measurable m) {B : ℝ} (hB : ∀ x, ‖m x‖ ≤ B) :
    ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, IsMult m T :=
  Tame.exists_mul hm hB

/-- **Tails.** A tame operator maps a vector that vanishes at distance larger than `ρ` from `x` to a vector
whose part at distance at least `R` is exponentially small. -/
theorem Tame.tail (hε : 0 < ε) (hT : Tame d ε C T) {x : X} {f : Lp ℂ 2 ν} {ρ R : ℝ} (hρ : 0 ≤ ρ)
    (hR : 0 ≤ R) (hf : ∀ᵐ y ∂ν, ρ < d.r x y → f y = 0) :
    ∫ y in {y | R ≤ d.r x y}, ‖T f y‖ ^ 2 ∂ν ≤
      (C * Real.exp (ε * (1 + ρ)) * Real.exp (-(ε * R)) * ‖f‖) ^ 2 := by
  have h1 := Tame.setIntegral_le (d := d) (x := x) hε.le (R := R) (T f)
  have h2 := (hT.2.2 x f).1
  have h3 := mul_le_mul_of_nonneg_left (Tame.wnorm_le_of_near hε.le hf) (sq_nonneg C)
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos (-(2 * ε * R))).le
  refine (h1.trans h4).trans_eq ?_
  have hE : Real.exp (-(2 * ε * R)) = Real.exp (-(ε * R)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hE]
  ring

/-- **A remote source.** If `m` vanishes at distance less than `R` from `x`, and `f` at distance larger
than `ρ`, then `S m T f` is exponentially small. -/
theorem Tame.remote (hε : 0 < ε) (hS : Tame d ε C S) (hT : Tame d ε C' T) {m : X → ℂ}
    {Q : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hQ : IsMult m Q) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, ‖m x‖ ≤ B)
    {x : X} {f : Lp ℂ 2 ν} {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : 0 ≤ R) (hm : ∀ y, d.r x y < R → m y = 0)
    (hf : ∀ᵐ y ∂ν, ρ < d.r x y → f y = 0) :
    ‖S (Q (T f))‖ ≤ C * Real.exp (2 * ε) * B * C' * Real.exp (ε * (1 + ρ)) * Real.exp (-(ε * R)) * ‖f‖ := by
  have hs : MeasurableSet {y | R ≤ d.r x y} := measurableSet_le measurable_const (d.meas x)
  have hC := hS.1
  have hC' := hT.1
  have h1 : ‖Q (T f)‖ ^ 2 ≤ B ^ 2 * ∫ y in {y | R ≤ d.r x y}, ‖T f y‖ ^ 2 ∂ν := by
    rw [Tame.norm_sq_eq, ← integral_const_mul, ← integral_indicator hs]
    refine integral_mono_ae (Tame.integrable_sq _)
      (((Tame.integrable_sq (T f)).const_mul _).indicator hs) ?_
    filter_upwards [hQ (T f)] with y hy
    by_cases h : R ≤ d.r x y
    · rw [Set.indicator_of_mem (show y ∈ {y | R ≤ d.r x y} from h), hy, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB y) 2) (sq_nonneg _)
    · rw [Set.indicator_of_notMem (show y ∉ {y | R ≤ d.r x y} from h), hy, hm y (not_le.1 h)]
      simp
  have h2 : ‖Q (T f)‖ ≤ B * (C' * Real.exp (ε * (1 + ρ)) * Real.exp (-(ε * R)) * ‖f‖) := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h1.trans ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hT.tail hε hρ hR hf) (sq_nonneg B)
  have h3 : ‖S (Q (T f))‖ ≤ C * (B * (C' * Real.exp (ε * (1 + ρ)) * Real.exp (-(ε * R)) * ‖f‖)) :=
    (S.le_opNorm _).trans (mul_le_mul hS.2.1 h2 (norm_nonneg _) hC)
  have h4 : 1 ≤ Real.exp (2 * ε) := Real.one_le_exp (by linarith)
  have h5 : 0 ≤ C * (B * (C' * Real.exp (ε * (1 + ρ)) * Real.exp (-(ε * R)) * ‖f‖)) := by positivity
  calc _ ≤ _ := h3
    _ ≤ Real.exp (2 * ε) * (C * (B * (C' * Real.exp (ε * (1 + ρ)) * Real.exp (-(ε * R)) * ‖f‖))) :=
        le_mul_of_one_le_left h5 h4
    _ = _ := by ring

/-- **A source that vanishes at the centre.** If `|m y| ≤ B r(x, y)`, then `S m T f` has the size `B`
and exponential tails, for a vector `f` near `x`. -/
theorem Tame.linear_source (hε : 0 < ε) (hS : Tame d ε C S) (hT : Tame d ε C' T) {m : X → ℂ}
    {Q : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hQ : IsMult m Q) {B : ℝ} (hB0 : 0 ≤ B) {x : X}
    (hB : ∀ y, ‖m y‖ ≤ B * d.r x y) (hSε : Tame d (ε / 2) C S) {f : Lp ℂ 2 ν} {ρ R : ℝ} (hρ : 0 ≤ ρ)
    (hR : 0 ≤ R) (hf : ∀ᵐ y ∂ν, ρ < d.r x y → f y = 0) :
    ∫ y in {y | R ≤ d.r x y}, ‖S (Q (T f)) y‖ ^ 2 ∂ν ≤
      (4 / ε * C * B * C' * Real.exp (ε * (1 + ρ)) * Real.exp (-(ε / 2 * R)) * ‖f‖) ^ 2 := by
  have hw : ∀ y, ‖m y‖ ^ 2 * Tame.wt d (ε / 2) x y ≤ (4 / ε * B) ^ 2 * Tame.wt d ε x y := by
    intro y
    have hr := d.nonneg x y
    have h1 : d.r x y ≤ 4 / ε * Real.exp (ε / 2 * d.r x y) := by
      have h2 := Real.add_one_le_exp (ε / 2 * d.r x y)
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 / ε by positivity)
      have h4 : 4 / ε * (ε / 2 * d.r x y + 1) = 2 * d.r x y + 4 / ε := by
        field_simp
        ring
      have h5 : 0 < 4 / ε := by positivity
      linarith
    have h2 : Real.exp (ε / 2 * d.r x y) ≤ Tame.hw d (ε / 2) x y :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Tame.le_root d x y) (by linarith))
    have h3 : ‖m y‖ ≤ 4 / ε * B * Tame.hw d (ε / 2) x y := by
      have h4 := mul_le_mul_of_nonneg_left
        (h1.trans (mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 / ε by positivity))) hB0
      linarith [hB y]
    have h4 : Tame.wt d (ε / 2) x y * Tame.wt d (ε / 2) x y = Tame.wt d ε x y := by
      rw [Tame.wt, Tame.wt, ← Real.exp_add]
      congr 1
      ring
    calc ‖m y‖ ^ 2 * Tame.wt d (ε / 2) x y
        ≤ (4 / ε * B * Tame.hw d (ε / 2) x y) ^ 2 * Tame.wt d (ε / 2) x y :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h3 2) (Tame.wt_pos d _ x y).le
      _ = (4 / ε * B) ^ 2 * Tame.wt d ε x y := by
          rw [mul_pow _ (Tame.hw d (ε / 2) x y), Tame.hw_sq, mul_assoc, h4]
  have h1 := Tame.setIntegral_le (d := d) (x := x) (half_pos hε).le (R := R) (S (Q (T f)))
  have h2 := (hSε.2.2 x (Q (T f))).1
  have h3 := Tame.wnorm_mult_le hQ hw (T f)
  have h4 := (hT.2.2 x f).1
  have h5 := Tame.wnorm_le_of_near hε.le hf
  have h6 := h4.trans (mul_le_mul_of_nonneg_left h5 (sq_nonneg C'))
  have h7 := h3.trans (mul_le_mul_of_nonneg_left h6 (sq_nonneg (4 / ε * B)))
  have h8 := h2.trans (mul_le_mul_of_nonneg_left h7 (sq_nonneg C))
  refine (h1.trans (mul_le_mul_of_nonneg_left h8 (Real.exp_pos _).le)).trans_eq ?_
  have hE : Real.exp (-(2 * (ε / 2) * R)) = Real.exp (-(ε / 2 * R)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hE]
  ring

end LaughlinBerry
