-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Jets

@[expose] public section

/-!
# The local limit of the inner products of jets

The vector that represents the jet of order zero at one point is `exp (-φ / 2)` times the vector that
represents the coefficient there. Its jets at a second point follow from the local limit of the
Bergman kernel by the Cauchy integral formula.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

namespace HolLine

/-- The Cauchy estimate for the derivatives of the difference of two holomorphic functions. -/
theorem iteratedDeriv_sub_le {f g : ℂ → ℂ} {z : ℂ} {ε : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball z 2)) (hg : DifferentiableOn ℂ g (Metric.ball z 2))
    (h : ∀ ζ, ‖ζ - z‖ ≤ 1 → ‖f ζ - g ζ‖ ≤ ε) (j : ℕ) :
    ‖iteratedDeriv j f z - iteratedDeriv j g z‖ ≤ j.factorial * ε := by
  have hz : Metric.ball z 2 ∈ 𝓝 z := Metric.ball_mem_nhds z two_pos
  have hf' : ContDiffAt ℂ j f z := (hf.analyticAt hz).contDiffAt
  have hg' : ContDiffAt ℂ j g z := (hg.analyticAt hz).contDiffAt
  rw [← iteratedDeriv_sub hf' hg']
  have hcl : DiffContOnCl ℂ (f - g) (Metric.ball z 1) := by
    refine DifferentiableOn.diffContOnCl ?_
    refine (hf.sub hg).mono ?_
    rw [closure_ball z one_ne_zero]
    exact Metric.closedBall_subset_ball (by norm_num)
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j one_pos hcl
    (C := ε) fun ζ hζ => by
      rw [mem_sphere_iff_norm] at hζ
      exact h ζ hζ.le
  simpa using h1

namespace JetLimit

/-- The derivatives of an exponential. -/
lemma iteratedDeriv_exp (j : ℕ) (C a z : ℂ) :
    iteratedDeriv j (fun ζ => C * exp (a * ζ)) z = C * (a ^ j * exp (a * z)) := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]

/-- The factors of the frame at the two points tend to one. -/
lemma exists_factor (N : ℕ) {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧
    ∀ q y : ℝ, |q - 1| ≤ δ → |y| ≤ δ → ∀ j ≤ N, |(√q ^ j)⁻¹ * Real.exp (-y) - 1| ≤ η := by
  have h1 : ∀ j ∈ Finset.range (N + 1), ∀ᶠ p : ℝ × ℝ in 𝓝 (1, 0),
      |(√p.1 ^ j)⁻¹ * Real.exp (-p.2) - 1| < η := by
    intro j _
    have hc : ContinuousAt (fun p : ℝ × ℝ => |(√p.1 ^ j)⁻¹ * Real.exp (-p.2) - 1|) (1, 0) := by
      have h2 : ContinuousAt (fun p : ℝ × ℝ => (√p.1 ^ j)⁻¹) (1, 0) :=
        ContinuousAt.inv₀ (by fun_prop) (by simp)
      have h3 : ContinuousAt (fun p : ℝ × ℝ => Real.exp (-p.2)) (1, 0) := by fun_prop
      exact ((h2.mul h3).sub continuousAt_const).abs
    refine hc.eventually_lt continuousAt_const ?_
    simpa using hη
  rw [← Filter.eventually_all_finset, Metric.eventually_nhds_iff_ball] at h1
  obtain ⟨δ, hδ, h⟩ := h1
  refine ⟨δ / 2, half_pos hδ, fun q y hq hy j hj => ?_⟩
  refine (h (q, y) ?_ j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).le
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor
  · rw [Real.dist_eq]; linarith
  · rw [Real.dist_eq, sub_zero]; linarith

/-- The planar inner products are bounded on bounded sets. -/
lemma norm_planarM_le {m R : ℝ} (hm : 1 ≤ m) {N j : ℕ} (hj : j ≤ N) {a b : ℂ}
    (ha : ‖a‖ < R) (hb : ‖b‖ < R) : ‖planarM m j a b‖ ≤ (1 + √m * (2 * R)) ^ N := by
  have hR : 0 < R := (norm_nonneg a).trans_lt ha
  have hm0 : (0 : ℝ) ≤ √m := Real.sqrt_nonneg m
  have h1 : ‖exp (m * (a * conj b) - m * (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    refine Real.exp_le_one_iff.2 ?_
    have e1 : ((m : ℂ) * (a * conj b) - m * (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2).re =
        m * ((a * conj b).re - (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2) := by
      have : ((m : ℂ) * (a * conj b) - m * (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2) =
          (m : ℂ) * (a * conj b - (((‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [this, re_ofReal_mul, sub_re, ofReal_re]
    rw [e1]
    have h2 : (a * conj b).re ≤ ‖a‖ * ‖b‖ := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
    have h3 : (a * conj b).re - (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 ≤ 0 := by
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h3
  have h4 : ‖((√m : ℝ) : ℂ) * (a - b)‖ ≤ 1 + √m * (2 * R) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm0]
    have h5 : ‖a - b‖ ≤ 2 * R := (norm_sub_le a b).trans (by linarith)
    have := mul_le_mul_of_nonneg_left h5 hm0
    linarith
  have h6 : (1 : ℝ) ≤ 1 + √m * (2 * R) := by
    have : 0 ≤ √m * (2 * R) := by positivity
    linarith
  have h7 : (1 : ℝ) ≤ ‖((√(j.factorial : ℝ) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.one_le_sqrt]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 j.factorial_ne_zero
  unfold planarM
  rw [norm_div, norm_mul, norm_pow]
  refine (div_le_self (by positivity) h7).trans ?_
  calc _ ≤ 1 * (1 + √m * (2 * R)) ^ j := by gcongr
    _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ h6 hj

/-- The jet of the limit function is the planar inner product, up to a factor close to one. -/
lemma jet_exp {m : ℝ} (hm : 1 ≤ m) (j : ℕ) (z z' : ℂ) (r p p' : ℝ) :
    ((√(m ^ j * j.factorial) * r ^ j : ℝ) : ℂ)⁻¹ *
      (((Real.exp (m * ‖z'‖ ^ 2 - p / 2 - p' / 2) : ℝ) : ℂ) *
        ((m * conj (z - z')) ^ j * exp (m * conj (z - z') * z'))) =
      conj (planarM m j z z') *
        (((r ^ j)⁻¹ * Real.exp (-(((p - m * ‖z‖ ^ 2) + (p' - m * ‖z'‖ ^ 2)) / 2)) : ℝ) : ℂ) := by
  have hm0 : (0 : ℝ) < m := by linarith
  have hs : ((√m : ℝ) : ℂ) * (√m : ℝ) = m := by
    rw [← ofReal_mul, Real.mul_self_sqrt hm0.le]
  have hs0 : ((√m : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hm0).ne'
  have hsj : √(m ^ j * j.factorial) = √m ^ j * √(j.factorial) := by
    have h1 : m ^ j = (√m ^ j) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hm0.le]
    rw [Real.sqrt_mul (by positivity), h1, Real.sqrt_sq (by positivity)]
  have hexp : ((Real.exp (m * ‖z'‖ ^ 2 - p / 2 - p' / 2) : ℝ) : ℂ) *
      exp (m * conj (z - z') * z') =
      exp (m * (conj z * z') - m * (‖z‖ ^ 2 + ‖z'‖ ^ 2) / 2) *
      ((Real.exp (-(((p - m * ‖z‖ ^ 2) + (p' - m * ‖z'‖ ^ 2)) / 2)) : ℝ) : ℂ) := by
    rw [ofReal_exp, ofReal_exp, ← exp_add, ← exp_add]
    congr 1
    have h1 : conj z' * z' = ((‖z'‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, mul_conj, normSq_eq_norm_sq]
    rw [map_sub]
    push_cast at h1 ⊢
    linear_combination (-(m : ℂ)) * h1
  have hpl : conj (planarM m j z z') =
      exp (m * (conj z * z') - m * (‖z‖ ^ 2 + ‖z'‖ ^ 2) / 2) *
        (((√m : ℝ) : ℂ) * conj (z - z')) ^ j / ((√(j.factorial : ℝ) : ℝ) : ℂ) := by
    unfold planarM
    simp only [map_div₀, map_mul, map_pow, map_sub, ← exp_conj, conj_ofReal, conj_conj, map_add,
      map_ofNat]
  rw [hpl, hsj]
  rw [show ∀ A B C D : ℂ, A * (B * (C * D)) = A * C * (B * D) by intros; ring, hexp]
  rw [mul_pow, mul_pow, ← hs, mul_pow]
  push_cast
  field_simp

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}
  {w : E.HermWeight} {h : SurfMetric X} {L m R δ : ℝ} {o : X}

/-- The jet of order zero is the coefficient times the length of the frame. -/
lemma jet_zero (P : PhysFrame w h L m R δ o) (z : ℂ) (t : E.ι → X → ℂ) :
    P.jet 0 z t = P.coef t z * ((Real.exp (-(P.pot z / 2)) : ℝ) : ℂ) := by
  have h1 : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj, normSq_eq_norm_sq]
  unfold PhysFrame.jet PhysFrame.ncoef
  rw [iteratedDeriv_zero]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Real.sqrt_one, ofReal_one,
    inv_one, one_mul]
  rw [ofReal_exp]
  congr 2
  rw [h1]
  push_cast
  ring

lemma isHol_smul (a : ℂ) {k : E.ι → X → ℂ} (hk : E.IsHol k) : E.IsHol (a • k) :=
  E.holSections.smul_mem a hk

/-- The vector for the coefficient, from the vector for the jet of order zero. -/
lemma repr_coef [MeasurableSpace X] {ν : Measure X} (P : PhysFrame w h L m R δ o) {z : ℂ}
    {k : E.ι → X → ℂ} (hk : IsRepr w ν (P.jet 0 z) k) :
    IsRepr w ν (fun t => P.coef t z) (((Real.exp (P.pot z / 2) : ℝ) : ℂ) • k) := by
  refine ⟨isHol_smul _ hk.1, fun t ht => ?_⟩
  simp only [w.ip_smul_left, conj_ofReal]
  rw [integral_const_mul, hk.2 t ht, jet_zero, mul_left_comm, ← ofReal_mul, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, ofReal_one, mul_one]

lemma coef_smul (P : PhysFrame w h L m R δ o) (a : ℂ) (k : E.ι → X → ℂ) (ζ : ℂ) :
    P.coef (a • k) ζ = a * P.coef k ζ := by
  simp only [PhysFrame.coef, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

lemma mono_coef {R' δ' : ℝ} (P : PhysFrame w h L m R δ o) (hR : R' ≤ R) (hδ : δ ≤ δ') :
    (P.mono hR hδ).coef = P.coef := rfl

/-- The coefficient in the normalized frame is holomorphic. -/
lemma ncoef_hol (P : PhysFrame w h L m R δ o) (z : ℂ) {k : E.ι → X → ℂ} (hk : E.IsHol k) :
    DifferentiableOn ℂ (P.ncoef z k) (Metric.ball 0 R) := by
  refine (P.coef_hol hk).mul (Differentiable.differentiableOn ?_)
  fun_prop

/-- The coefficient in the normalized frame at the second point is close to an exponential. -/
lemma ncoef_sub_le (hm : 1 ≤ m) (P : PhysFrame w h L m R δ o) {R₁ e : ℝ} {z z' ζ : ℂ}
    {k : E.ι → X → ℂ} (hp : -1 ≤ P.pot z) (hp' : -1 ≤ P.pot z') (hζ : ‖ζ - z'‖ ≤ 1)
    (hz' : ‖z'‖ < R₁)
    (he : ‖((Real.exp (P.pot z / 2) : ℝ) : ℂ) * P.coef k ζ - exp (m * (ζ * conj z))‖ ≤ e) :
    ‖P.ncoef z' k ζ - ((Real.exp (m * ‖z'‖ ^ 2 - P.pot z / 2 - P.pot z' / 2) : ℝ) : ℂ) *
      exp (m * conj (z - z') * ζ)‖ ≤ e * Real.exp (m * R₁ + 1) := by
  have h1 : P.ncoef z' k ζ - ((Real.exp (m * ‖z'‖ ^ 2 - P.pot z / 2 - P.pot z' / 2) : ℝ) : ℂ) *
      exp (m * conj (z - z') * ζ) =
      (((Real.exp (P.pot z / 2) : ℝ) : ℂ) * P.coef k ζ - exp (m * (ζ * conj z))) *
        exp (-(m * (ζ * conj z')) + (m * ‖z'‖ ^ 2 - P.pot z / 2 - P.pot z' / 2 : ℝ)) := by
    rw [sub_mul]
    congr 1
    · unfold PhysFrame.ncoef
      rw [ofReal_exp, mul_right_comm, ← exp_add, mul_comm]
      congr 2
      push_cast
      ring
    · rw [ofReal_exp, ← exp_add, ← exp_add, map_sub]
      congr 1
      ring
  have h2 : ‖exp (-(m * (ζ * conj z')) + (m * ‖z'‖ ^ 2 - P.pot z / 2 - P.pot z' / 2 : ℝ))‖ ≤
      Real.exp (m * R₁ + 1) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have e1 : (ζ * conj z').re = ((ζ - z') * conj z').re + ‖z'‖ ^ 2 := by
      rw [sub_mul, sub_re, mul_conj, normSq_eq_norm_sq, ofReal_re]; ring
    have e2 : -((ζ - z') * conj z').re ≤ R₁ := by
      have := (neg_le_abs _).trans (Complex.abs_re_le_norm ((ζ - z') * conj z'))
      rw [norm_mul, Complex.norm_conj] at this
      nlinarith [norm_nonneg z', norm_nonneg (ζ - z')]
    rw [add_re, ofReal_re, neg_re, re_ofReal_mul, e1]
    nlinarith [mul_le_mul_of_nonneg_left e2 (by linarith : (0 : ℝ) ≤ m)]
  rw [h1, norm_mul]
  exact mul_le_mul he h2 (norm_nonneg _) ((norm_nonneg _).trans he)

/-- The normalizing factor of a jet is bounded. -/
lemma norm_factor_le (hm : 1 ≤ m) (P : PhysFrame w h L m R δ o) (hδ : δ ≤ 1 / 2) {z : ℂ}
    (hz : ‖z‖ < R) {N j : ℕ} (hj : j ≤ N) :
    ‖((√(m ^ j * j.factorial) * P.r z ^ j : ℝ) : ℂ)⁻¹‖ ≤ 2 ^ N := by
  have h1 : 1 / 2 ≤ P.r z := by
    refine Real.le_sqrt_of_sq_le ?_
    have := (abs_le.1 (P.dens_near z hz)).1
    linarith
  have h2 : 1 ≤ √(m ^ j * j.factorial) := by
    rw [Real.one_le_sqrt]
    have h3 : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 j.factorial_ne_zero
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) h3
  have h3 : (1 / 2 : ℝ) ^ N ≤ √(m ^ j * j.factorial) * P.r z ^ j :=
    calc (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ j :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
      _ ≤ P.r z ^ j := pow_le_pow_left₀ (by norm_num) h1 j
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h2
  have h4 : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (h4.le.trans h3)]
  refine (inv_anti₀ h4 h3).trans (le_of_eq ?_)
  rw [one_div, inv_pow, inv_inv]

lemma curvIn_mono {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') (hw : w.CurvIn h a b) :
    w.CurvIn h a' b' := fun i z hz => by
  have h0 := (h.pos _ (E.chart_hol i) z hz).le
  exact ⟨(mul_le_mul_of_nonneg_right ha h0).trans (hw i z hz).1,
    (hw i z hz).2.trans (mul_le_mul_of_nonneg_right hb h0)⟩

/-- The estimate for one frame. -/
lemma jet_sub_le (hm : 1 ≤ m) (P : PhysFrame w h L m R δ o) {R₁ e η : ℝ} {N j : ℕ} (hj : j ≤ N)
    (hR : R₁ + 2 ≤ R) (hδ : δ ≤ 1 / 2) {z z' : ℂ} (hz : ‖z‖ < R₁) (hz' : ‖z'‖ < R₁)
    {k : E.ι → X → ℂ} (hk : E.IsHol k)
    (he : ∀ ζ : ℂ, ‖ζ‖ < R₁ + 2 →
      ‖((Real.exp (P.pot z / 2) : ℝ) : ℂ) * P.coef k ζ - exp (m * (ζ * conj z))‖ ≤ e)
    (hη : |(P.r z' ^ j)⁻¹ * Real.exp (-(((P.pot z - m * ‖z‖ ^ 2) +
      (P.pot z' - m * ‖z'‖ ^ 2)) / 2)) - 1| ≤ η) :
    ‖P.jet j z' k - conj (planarM m j z z')‖ ≤
      2 ^ N * (N.factorial * (e * Real.exp (m * R₁ + 1))) + (1 + √m * (2 * R₁)) ^ N * η := by
  have hpot (y : ℂ) (hy : ‖y‖ < R₁) : -1 ≤ P.pot y := by
    have h1 : |P.pot y - m * ‖y‖ ^ 2| ≤ δ := P.near y (by linarith)
    have h2 : 0 ≤ m * ‖y‖ ^ 2 := by positivity
    linarith [(abs_le.1 h1).1]
  have he0 : 0 ≤ e := (norm_nonneg _).trans (he z (by linarith))
  have hf : DifferentiableOn ℂ (P.ncoef z' k) (Metric.ball z' 2) := by
    refine (ncoef_hol P z' hk).mono (Metric.ball_subset_ball' ?_)
    rw [dist_zero_right]; linarith
  have hg : DifferentiableOn ℂ (fun ζ : ℂ =>
      ((Real.exp (m * ‖z'‖ ^ 2 - P.pot z / 2 - P.pot z' / 2) : ℝ) : ℂ) *
        exp (m * conj (z - z') * ζ)) (Metric.ball z' 2) :=
    Differentiable.differentiableOn (by fun_prop)
  have h1 := iteratedDeriv_sub_le hf hg (fun ζ hζ =>
    ncoef_sub_le hm P (hpot z hz) (hpot z' hz') hζ hz' (he ζ (by
      have := norm_add_le (ζ - z') z'
      rw [sub_add_cancel] at this
      linarith))) j
  rw [iteratedDeriv_exp] at h1
  have h2 := norm_factor_le hm P hδ (z := z') (by linarith) hj
  have h3 := jet_exp hm j z z' (P.r z') (P.pot z) (P.pot z')
  have h4 := norm_planarM_le hm hj hz hz'
  have h5 : (j.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hj
  have h6 : 0 ≤ e * Real.exp (m * R₁ + 1) := by positivity
  have h7 : P.jet j z' k = ((√(m ^ j * j.factorial) * P.r z' ^ j : ℝ) : ℂ)⁻¹ *
    iteratedDeriv j (P.ncoef z' k) z' := rfl
  set ρ : ℂ := ((√(m ^ j * j.factorial) * P.r z' ^ j : ℝ) : ℂ)⁻¹
  set D : ℂ := iteratedDeriv j (P.ncoef z' k) z'
  set G : ℂ := ((Real.exp (m * ‖z'‖ ^ 2 - P.pot z / 2 - P.pot z' / 2) : ℝ) : ℂ) *
    ((m * conj (z - z')) ^ j * exp (m * conj (z - z') * z'))
  set q : ℝ := (P.r z' ^ j)⁻¹ * Real.exp (-(((P.pot z - m * ‖z‖ ^ 2) +
    (P.pot z' - m * ‖z'‖ ^ 2)) / 2))
  have h8 : P.jet j z' k - conj (planarM m j z z') =
      ρ * (D - G) + conj (planarM m j z z') * ((q - 1 : ℝ) : ℂ) := by
    rw [mul_sub, h3, h7]
    push_cast
    ring
  rw [h8]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul h2 (h1.trans (mul_le_mul_of_nonneg_right h5 h6)) (norm_nonneg _) (by positivity)
  · rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul h4 hη (abs_nonneg _) ((norm_nonneg _).trans h4)

end JetLimit

/-- **The local limit of the inner products of jets**, for a line whose curvature is close to `m`
times the physical area, with `m` times the normalized physical area as the measure. -/
theorem jet_local (F2 : DbarL2Estimate) (A : ℝ) {m : ℝ} (hm : 1 ≤ m) (N : ℕ) {R ε : ℝ} (hR : 0 < R)
    (hε : 0 < ε) :
    ∃ L₀ δ₀ R₀ : ℝ, 1 ≤ L₀ ∧ 0 < δ₀ ∧ R ≤ R₀ ∧
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
      (h : SurfMetric X) (μ : Measure X) (_ : h.IsArea μ) (_ : BoundedGeom A h μ)
      (L : ℝ) (hL : 0 < L ^ 2), L₀ ≤ L → ∀ (E : HolLine X) (w : E.HermWeight),
        w.CurvIn (h.scale (L ^ 2) hL) (m - δ₀) (m + δ₀) →
        ∀ (o : X) (R' δ : ℝ), R₀ ≤ R' → δ ≤ δ₀ → ∀ (P : PhysFrame w h L m R' δ o) (z z' : ℂ),
        ‖z‖ < R → ‖z'‖ < R →
        ∀ k, IsRepr w (ENNReal.ofReal (m * L ^ 2 / (2 * Real.pi)) • μ) (P.jet 0 z) k →
          ∀ j ≤ N, ‖P.jet j z' k - conj (planarM m j z z')‖ ≤ ε := by
  have hm0 : 0 < m := by linarith
  have hM : 0 < (1 + √m * (2 * R)) ^ N := by positivity
  have hK : 0 < 2 ^ N * (N.factorial * Real.exp (m * R + 1)) := by positivity
  obtain ⟨δ₁, hδ₁, hfac⟩ := JetLimit.exists_factor N (div_pos hε (mul_pos two_pos hM))
  obtain ⟨L₀, δ₂, R₀, hL₀, hδ₂, hR₀, H⟩ := kernel_local F2 A hm (by linarith : 0 < R + 2)
    (div_pos hε (mul_pos two_pos hK))
  refine ⟨L₀, min δ₂ (min δ₁ (1 / 2)), R₀, hL₀, by positivity, by linarith, ?_⟩
  intro X _ _ _ _ _ _ _ _ h μ hμ hA L hL hLL E w hw o R' δ hR' hδ P z z' hz hz' k hk j hj
  have hd₂ : δ ≤ δ₂ := hδ.trans (min_le_left _ _)
  have hd₁ : δ ≤ δ₁ := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd₃ : δ ≤ 1 / 2 := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hw' : w.CurvIn (h.scale (L ^ 2) hL) (m - δ₂) (m + δ₂) :=
    JetLimit.curvIn_mono (by linarith [min_le_left δ₂ (min δ₁ (1 / 2))])
      (by linarith [min_le_left δ₂ (min δ₁ (1 / 2))]) hw
  have hker := H X h μ hμ hA L hL hLL E w hw' o (P.mono hR' hd₂) z (by linarith) _
    (JetLimit.repr_coef P hk)
  rw [JetLimit.mono_coef] at hker
  simp only [JetLimit.coef_smul] at hker
  have hy : |((P.pot z - m * ‖z‖ ^ 2) + (P.pot z' - m * ‖z'‖ ^ 2)) / 2| ≤ δ₁ := by
    have h1 : |P.pot z - m * ‖z‖ ^ 2| ≤ δ := P.near z (by linarith)
    have h2 : |P.pot z' - m * ‖z'‖ ^ 2| ≤ δ := P.near z' (by linarith)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hη := hfac _ _ ((P.dens_near z' (by linarith)).trans hd₁) hy j hj
  refine (JetLimit.jet_sub_le hm P hj (by linarith) hd₃ hz hz' hk.1 hker hη).trans (le_of_eq ?_)
  field_simp
  ring

end HolLine

end LaughlinSurface
