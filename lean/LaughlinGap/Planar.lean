-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinGap.Coeff

@[expose] public section

/-!
# Exact integrals in the plane

All integrals are over the plane with the measure `d²w / π`. The point `w` is the centre of the
jets, the other points are the arguments of the kernels.

* Orthogonality of one charge (`Planar.integral_G`): integration by parts in `w` and `conj w` lowers
  the powers, and the remaining integral is Gaussian (`Planar.integral_gauss`).
* Charge two follows by scaling with `√2`.
* Several particles (`Planar.coup_product`): the coupling coefficients separate the centre from the
  relative coordinates. The centre factor is integrated, the relative factors do not depend on `w`.
* Three-body kernel: both sides are `P · exp (-t / 2)` times functions of `t = ζ conj ζ'`, where
  `ζ`, `ζ'` are the relative coordinates (`Planar.hasSum_q3`).
* The bound: the integrals of `|ζ|^z exp (-|ζ|² / 2) / √z!` grow polynomially (`Planar.mass_le`).
-/

open scoped ComplexConjugate
open MeasureTheory Complex Finset

noncomputable section

namespace LaughlinGap

/-- Three-body vector with total level `T` and relative level `z`, centred at `w`, evaluated at a
pair point `a` and an electron point `b`. -/
def Phi3 (T z : ℕ) (a b w : ℂ) : ℂ :=
  ∑ p ∈ range (T + 1), (s3 z T p : ℂ) * (planarV p a w * planarU (T - p) b w)

/-- Four-body vector with total level `T`, relative level `D` and electron pair level `r`, centred
at `w`, evaluated at a pair point `a` and electron points `b`, `b'`. -/
def Phi4 (T D r : ℕ) (a b b' w : ℂ) : ℂ :=
  ∑ p ∈ range (T + 1), ∑ j ∈ range (T + 1 - p),
    (s4 D r p j (T - p - j) : ℂ) * (planarV p a w * planarU j b w * planarU (T - p - j) b' w)

/-- `⟪u i x, u j y⟫` in the plane. -/
def planarK (i j : ℕ) (x y : ℂ) : ℂ :=
  ∫ s : ℂ, conj (planarU i s x) * planarU j s y * (1 / Real.pi : ℝ)

/-- The planar kernel of the three-body part of `H²`. -/
def planarT3 (x s y s' : ℂ) : ℂ :=
  planarK 0 0 x y * planarU 1 s y * conj (planarU 1 s' x)
    + planarK 1 1 x y * planarU 0 s y * conj (planarU 0 s' x)
    - planarK 0 1 x y * planarU 0 s y * conj (planarU 1 s' x)
    - planarK 1 0 x y * planarU 1 s y * conj (planarU 0 s' x)

/-- The planar kernel of the averaged three-body projection of relative level `z`. -/
def planarR3 (z : ℕ) (x s y s' : ℂ) : ℂ :=
  3 * ∫ w : ℂ, Phi3 z z x s w * conj (Phi3 z z y s' w) * (1 / Real.pi : ℝ)

namespace Planar

/-- A power times a Gaussian is bounded by a wider Gaussian. -/
lemma pow_mul_exp_le (i : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r ^ i * Real.exp (-r ^ 2 / 2) ≤ i.factorial * Real.exp 1 * Real.exp (-r ^ 2 / 4) := by
  have h1 : r ^ i ≤ i.factorial * Real.exp r := by
    have := Real.pow_div_factorial_le_exp r hr i
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  calc r ^ i * Real.exp (-r ^ 2 / 2)
      ≤ i.factorial * Real.exp r * Real.exp (-r ^ 2 / 2) := by gcongr
    _ = i.factorial * Real.exp (r + -r ^ 2 / 2) := by rw [Real.exp_add]; ring
    _ ≤ i.factorial * Real.exp (1 + -r ^ 2 / 4) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        nlinarith [sq_nonneg (r / 2 - 1)]
    _ = _ := by rw [Real.exp_add]; ring

lemma pow_mul_exp_le' (i : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r ^ i * Real.exp (-r ^ 2 / 2) ≤ i.factorial * Real.exp 1 := by
  refine (pow_mul_exp_le i hr).trans (mul_le_of_le_one_right (by positivity) ?_)
  rw [Real.exp_le_one_iff]
  nlinarith [sq_nonneg r]

lemma norm_sub_sq' (a w : ℂ) :
    ‖a - w‖ ^ 2 = ‖a‖ ^ 2 + ‖w‖ ^ 2 - 2 * (a * conj w).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]

/-- The absolute value of the one-charge kernel. -/
lemma norm_planarU (i : ℕ) (a w : ℂ) :
    ‖planarU i a w‖ = ‖a - w‖ ^ i * Real.exp (-‖a - w‖ ^ 2 / 2) / √(i.factorial) := by
  have h : (a * conj w - ((‖a‖ : ℂ) ^ 2 + (‖w‖ : ℂ) ^ 2) / 2).re = -‖a - w‖ ^ 2 / 2 := by
    rw [norm_sub_sq']
    have : ((‖a‖ : ℂ) ^ 2 + (‖w‖ : ℂ) ^ 2) / 2 = (((‖a‖ ^ 2 + ‖w‖ ^ 2) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [Complex.sub_re, this, Complex.ofReal_re]
    ring
  unfold planarU
  rw [norm_div, norm_mul, norm_pow, Complex.norm_exp, h, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  ring

lemma norm_planarU_le (i : ℕ) (a w : ℂ) :
    ‖planarU i a w‖ ≤ i.factorial * Real.exp 1 / √(i.factorial) := by
  rw [norm_planarU]
  exact div_le_div_of_nonneg_right (pow_mul_exp_le' i (norm_nonneg (a - w)))
    (Real.sqrt_nonneg _)

lemma continuous_planarU_right (i : ℕ) (a : ℂ) : Continuous fun w => planarU i a w := by
  unfold planarU; fun_prop

lemma continuous_planarU_left (i : ℕ) (w : ℂ) : Continuous fun a => planarU i a w := by
  unfold planarU; fun_prop

lemma integrable_exp_quarter : Integrable fun w : ℂ => Real.exp (-‖w‖ ^ 2 / 4) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (1 / 4 : ℂ))
    (by norm_num) 0 0).norm
  refine h.congr (Filter.Eventually.of_forall fun w => ?_)
  simp only [Complex.norm_exp]
  congr 1
  have : (-(1 / 4 : ℂ) * (‖w‖ : ℂ) ^ 2 + 0 * ((inner ℝ (0 : ℂ) w : ℝ) : ℂ)) =
      ((-‖w‖ ^ 2 / 4 : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]

lemma integrable_pow_mul_exp (i : ℕ) :
    Integrable fun w : ℂ => ‖w‖ ^ i * Real.exp (-‖w‖ ^ 2 / 2) := by
  refine (integrable_exp_quarter.const_mul (i.factorial * Real.exp 1)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_mul_exp_le i (norm_nonneg _)

lemma integrable_planarU_right (i : ℕ) (a : ℂ) : Integrable fun w => planarU i a w := by
  refine ((integrable_pow_mul_exp i).comp_sub_left a).div_const (√(i.factorial)) |>.mono'
    (continuous_planarU_right i a).aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  rw [norm_planarU]

lemma integrable_planarU_left (i : ℕ) (w : ℂ) : Integrable fun a => planarU i a w := by
  refine ((integrable_pow_mul_exp i).comp_sub_right w).div_const (√(i.factorial)) |>.mono'
    (continuous_planarU_left i w).aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
  rw [norm_planarU]

/-- Products of one-charge kernels are integrable in the centre. -/
lemma integrable_mul_right (i j : ℕ) (a b : ℂ) :
    Integrable fun w => planarU i a w * conj (planarU j b w) := by
  refine (integrable_planarU_right i a).mul_bdd (c := j.factorial * Real.exp 1 / √(j.factorial))
    (Complex.continuous_conj.comp (continuous_planarU_right j b)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  rw [RCLike.norm_conj]
  exact norm_planarU_le j b w

/-- The Gaussian integral with complex linear terms. -/
lemma integral_gauss (α β : ℂ) :
    ∫ w : ℂ, exp (α * conj w + β * w - (‖w‖ : ℂ) ^ 2) = Real.pi * exp (α * β) := by
  have e : ∀ p : ℝ × ℝ, exp (α * conj (Complex.measurableEquivRealProd.symm p) +
      β * (Complex.measurableEquivRealProd.symm p) -
        (‖Complex.measurableEquivRealProd.symm p‖ : ℂ) ^ 2) =
      exp ((-1 : ℂ) * (p.1 : ℂ) ^ 2 + (α + β) * p.1 + 0) *
        exp ((-1 : ℂ) * (p.2 : ℂ) ^ 2 + (I * (β - α)) * p.2 + 0) := by
    rintro ⟨s, t⟩
    rw [← Complex.exp_add]
    congr 1
    have h1 : (Complex.measurableEquivRealProd.symm (s, t)) = (s : ℂ) + t * I := by
      apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
    rw [h1, ← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_add_mul_I]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [← (Complex.volume_preserving_equiv_real_prod.symm).integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  simp_rw [e]
  rw [Measure.volume_eq_prod,
    integral_prod_mul (fun s : ℝ => exp ((-1 : ℂ) * (s : ℂ) ^ 2 + (α + β) * s + 0))
      (fun t : ℝ => exp ((-1 : ℂ) * (t : ℂ) ^ 2 + (I * (β - α)) * t + 0)),
    integral_cexp_quadratic (by norm_num), integral_cexp_quadratic (by norm_num)]
  have hpi : ((Real.pi : ℂ) / -(-1)) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / -(-1)) ^ (1 / 2 : ℂ) =
      Real.pi := by
    rw [neg_neg, div_one, ← Complex.cpow_add _ _ (by exact_mod_cast Real.pi_ne_zero)]
    norm_num
  calc _ = (((Real.pi : ℂ) / -(-1)) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / -(-1)) ^ (1 / 2 : ℂ)) *
        (exp (0 - (α + β) ^ 2 / (4 * -1)) * exp (0 - (I * (β - α)) ^ 2 / (4 * -1))) := by ring
    _ = _ := by
      rw [hpi, ← Complex.exp_add]
      congr 2
      rw [mul_pow, Complex.I_sq]
      ring

/-- The integrand of the orthogonality relation, without normalization. -/
def G (i j : ℕ) (a b w : ℂ) : ℂ :=
  (a - w) ^ i * conj (b - w) ^ j * exp (a * conj w + conj b * w - (‖w‖ : ℂ) ^ 2)

lemma mul_eq_G (i j : ℕ) (a b w : ℂ) :
    planarU i a w * conj (planarU j b w) =
      exp (-((‖a‖ : ℂ) ^ 2 + (‖b‖ : ℂ) ^ 2) / 2) / (√(i.factorial) * √(j.factorial)) *
        G i j a b w := by
  have h : exp (a * conj w - ((‖a‖ : ℂ) ^ 2 + (‖w‖ : ℂ) ^ 2) / 2) *
      exp (conj b * w - ((‖b‖ : ℂ) ^ 2 + (‖w‖ : ℂ) ^ 2) / 2) =
      exp (-((‖a‖ : ℂ) ^ 2 + (‖b‖ : ℂ) ^ 2) / 2) *
        exp (a * conj w + conj b * w - (‖w‖ : ℂ) ^ 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  unfold planarU G
  simp only [map_div₀, map_mul, map_pow, ← Complex.exp_conj, map_sub, map_add, Complex.conj_conj,
    Complex.conj_ofReal, map_ofNat]
  rw [div_mul_div_comm, div_mul_eq_mul_div]
  congr 1
  linear_combination (a - w) ^ i * (conj b - conj w) ^ j * h

lemma G_eq_mul (i j : ℕ) (a b w : ℂ) :
    G i j a b w = (√(i.factorial) * √(j.factorial)) *
      exp (((‖a‖ : ℂ) ^ 2 + (‖b‖ : ℂ) ^ 2) / 2) * (planarU i a w * conj (planarU j b w)) := by
  have hi : ((√(i.factorial) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  have hj : ((√(j.factorial) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  rw [mul_eq_G, neg_div, Complex.exp_neg]
  have := Complex.exp_ne_zero (((‖a‖ : ℂ) ^ 2 + (‖b‖ : ℂ) ^ 2) / 2)
  field_simp

lemma integrable_G (i j : ℕ) (a b : ℂ) : Integrable (G i j a b) := by
  simp_rw [funext (G_eq_mul i j a b)]
  exact (integrable_mul_right i j a b).const_mul _

lemma ofReal_norm_sq (w : ℂ) : (‖w‖ : ℂ) ^ 2 = w * conj w := by
  rw [Complex.mul_conj, ← Complex.ofReal_pow, Complex.sq_norm]

/-- Line derivatives of the integrand. The predecessor of level zero carries a factor zero. -/
lemma hasLineDerivAt_G (i j : ℕ) (a b w v : ℂ) :
    HasLineDerivAt ℝ (G i j a b)
      ((G i (j + 1) a b w - i * G (i - 1) j a b w) * v +
        (G (i + 1) j a b w - j * G i (j - 1) a b w) * conj v) w v := by
  have h0 : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
  have h1 : HasDerivAt (fun t : ℝ => conj (w + t • v)) (conj v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (conj v)).const_add (conj w)
  have hA := (h0.const_sub a).pow i
  have hB := (h1.const_sub (conj b)).pow j
  have hE := ((h1.const_mul a).add (h0.const_mul (conj b))).sub (h0.mul h1)
  have hall := (hA.mul hB).mul hE.cexp
  unfold HasLineDerivAt
  simp only [G, ofReal_norm_sq, map_sub] at hall ⊢
  convert! hall using 1
  simp only [zero_smul, add_zero, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  ring

lemma integral_lineDeriv_eq_zero {f f' : ℂ → ℂ} {v : ℂ} (hf : Integrable f) (hf' : Integrable f')
    (h : ∀ w, HasLineDerivAt ℝ f (f' w) w v) : ∫ w, f' w = 0 := by
  have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure ℂ)) (f := fun _ : ℂ => (1 : ℂ)) (f' := fun _ => 0) (g := f) (g' := f')
    (v := v) (B := ContinuousLinearMap.mul ℝ ℂ) (by simp) (by simpa using hf') (by simpa using hf)
    (fun _ _ => hasDerivAt_const _ _) (fun x _ => h x)
  simpa using this

/-- Integration by parts. -/
lemma integral_G_rec (i j : ℕ) (a b : ℂ) :
    ∫ w, G i (j + 1) a b w = i * ∫ w, G (i - 1) j a b w ∧
    ∫ w, G (i + 1) j a b w = j * ∫ w, G i (j - 1) a b w := by
  have hP : Integrable fun w => G i (j + 1) a b w - i * G (i - 1) j a b w :=
    (integrable_G _ _ _ _).sub ((integrable_G _ _ _ _).const_mul _)
  have hQ : Integrable fun w => G (i + 1) j a b w - j * G i (j - 1) a b w :=
    (integrable_G _ _ _ _).sub ((integrable_G _ _ _ _).const_mul _)
  have key : ∀ v : ℂ, (∫ w, G i (j + 1) a b w - i * G (i - 1) j a b w) * v +
      (∫ w, G (i + 1) j a b w - j * G i (j - 1) a b w) * conj v = 0 := by
    intro v
    rw [← integral_mul_const, ← integral_mul_const,
      ← integral_add (hP.mul_const v) (hQ.mul_const (conj v))]
    exact integral_lineDeriv_eq_zero (integrable_G i j a b)
      ((hP.mul_const v).add (hQ.mul_const (conj v))) fun w => hasLineDerivAt_G i j a b w v
  have k1 := key 1
  have k2 := key I
  rw [map_one] at k1
  rw [Complex.conj_I] at k2
  have k3 : (∫ w, G i (j + 1) a b w - i * G (i - 1) j a b w) -
      (∫ w, G (i + 1) j a b w - j * G i (j - 1) a b w) = 0 := by
    have : I * ((∫ w, G i (j + 1) a b w - i * G (i - 1) j a b w) -
      (∫ w, G (i + 1) j a b w - j * G i (j - 1) a b w)) = 0 := by linear_combination k2
    exact (mul_eq_zero.1 this).resolve_left Complex.I_ne_zero
  have e1 : ∫ w, G i (j + 1) a b w - i * G (i - 1) j a b w = 0 := by
    linear_combination (k1 + k3) / 2
  have e2 : ∫ w, G (i + 1) j a b w - j * G i (j - 1) a b w = 0 := by
    linear_combination (k1 - k3) / 2
  rw [integral_sub (integrable_G _ _ _ _) ((integrable_G _ _ _ _).const_mul _),
    integral_const_mul] at e1 e2
  exact ⟨sub_eq_zero.1 e1, sub_eq_zero.1 e2⟩

lemma integral_G (i j : ℕ) (a b : ℂ) :
    ∫ w, G i j a b w = if i = j then Real.pi * i.factorial * exp (a * conj b) else 0 := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa [G] using integral_gauss a (conj b)
    | succ j => simpa using (integral_G_rec 0 j a b).1
  | succ i ih =>
    rw [(integral_G_rec i j a b).2]
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.add_sub_cancel, ih]
      by_cases h : i = j
      · subst h
        simp only [ite_true, Nat.factorial_succ]
        push_cast
        ring
      · simp [h]

end Planar

/-- One charge: orthogonality and reproduction. -/
theorem planarU_average (i j : ℕ) (a b : ℂ) :
    ∫ w : ℂ, planarU i a w * conj (planarU j b w) * (1 / Real.pi : ℝ) =
      if i = j then planarU 0 a b else 0 := by
  simp_rw [Planar.mul_eq_G]
  rw [integral_mul_const, integral_const_mul, Planar.integral_G]
  split_ifs with h
  · subst h
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hi : ((i.factorial : ℝ) : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
    have hs : ((√(i.factorial) : ℝ) : ℂ) * (√(i.factorial) : ℝ) = (i.factorial : ℝ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    rw [hs]
    have he : planarU 0 a b = exp (-((‖a‖ : ℂ) ^ 2 + (‖b‖ : ℂ) ^ 2) / 2) * exp (a * conj b) := by
      unfold planarU
      rw [← Complex.exp_add]
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one,
        Complex.ofReal_one, div_one]
      congr 1
      ring
    rw [he]
    push_cast at hi ⊢
    field_simp
  · simp

namespace Planar

lemma sqrt_fact_ne (n : ℕ) : ((√(n.factorial) : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'

lemma planarU_zero (a w : ℂ) :
    planarU 0 a w = exp (a * conj w - (a * conj a + w * conj w) / 2) := by
  unfold planarU
  simp [ofReal_norm_sq]

lemma planarU_eq (i : ℕ) (a w : ℂ) :
    planarU i a w = planarU 0 a w * (a - w) ^ i / √(i.factorial) := by
  unfold planarU
  simp

lemma conj_planarU_zero (a w : ℂ) : conj (planarU 0 a w) = planarU 0 w a := by
  rw [planarU_zero, planarU_zero, ← Complex.exp_conj]
  congr 1
  simp only [map_sub, map_mul, map_div₀, map_add, Complex.conj_conj, map_ofNat]
  ring

lemma sqrt_two_sq : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma planarV_eq (p : ℕ) (a w : ℂ) :
    planarV p a w = planarU p ((√2 : ℝ) * a) ((√2 : ℝ) * w) := by
  rw [planarU_eq, planarU_zero]
  unfold planarV
  simp only [ofReal_norm_sq, map_mul, Complex.conj_ofReal]
  rw [mul_sub]
  congr 3
  linear_combination (-(a * conj w) + (a * conj a + w * conj w) / 2) * sqrt_two_sq

/-- Orthogonality with a rescaled centre. -/
lemma average_scaled (i j : ℕ) (a b : ℂ) {c : ℝ} (hc : c ≠ 0) :
    ∫ w : ℂ, planarU i a (c * w) * conj (planarU j b (c * w)) * (1 / Real.pi : ℝ) =
      ((c ^ 2)⁻¹ : ℝ) * if i = j then planarU 0 a b else 0 := by
  have h := Measure.integral_comp_smul (volume : Measure ℂ)
    (fun w => planarU i a w * conj (planarU j b w) * (1 / Real.pi : ℝ)) c
  simp only [Complex.real_smul, Complex.finrank_real_complex] at h
  rw [h, planarU_average, abs_of_nonneg (by positivity)]

end Planar

/-- Two charges: orthogonality and reproduction. -/
theorem planarV_average (p q : ℕ) (a b : ℂ) :
    2 * ∫ w : ℂ, planarV p a w * conj (planarV q b w) * (1 / Real.pi : ℝ) =
      if p = q then planarV 0 a b else 0 := by
  simp_rw [Planar.planarV_eq]
  rw [Planar.average_scaled p q _ _ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne',
    Real.sq_sqrt (by norm_num)]
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]

namespace Planar

/-- The orthogonality relation without the factor `1 / π` inside. -/
lemma integral_mul (i j : ℕ) (a b : ℂ) :
    ∫ w : ℂ, planarU i a w * conj (planarU j b w) =
      Real.pi * if i = j then planarU 0 a b else 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← planarU_average, integral_mul_const]
  push_cast
  field_simp

lemma planarK_eq (i j : ℕ) (x y : ℂ) :
    planarK i j x y = (Real.pi : ℂ)⁻¹ * ∫ s : ℂ, conj (planarU i s x) * planarU j s y := by
  unfold planarK
  rw [integral_mul_const, mul_comm]
  push_cast
  rw [one_div]

lemma planarU_one (a w : ℂ) : planarU 1 a w = planarU 0 a w * (a - w) := by
  rw [planarU_eq]; simp

lemma K00 (x y : ℂ) : planarK 0 0 x y = planarU 0 x y := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h : ∀ s : ℂ, conj (planarU 0 s x) * planarU 0 s y =
      planarU 0 x s * conj (planarU 0 y s) := fun s => by
    rw [conj_planarU_zero, conj_planarU_zero]
  rw [planarK_eq]
  simp_rw [h]
  rw [integral_mul, ite_eq_left rfl, inv_mul_cancel_left₀ hpi]

lemma K01 (x y : ℂ) : planarK 0 1 x y = planarU 0 x y * (x - y) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h : ∀ s : ℂ, conj (planarU 0 s x) * planarU 1 s y =
      (x - y) * (planarU 0 x s * conj (planarU 0 y s)) -
        planarU 1 x s * conj (planarU 0 y s) := fun s => by
    rw [planarU_one, planarU_one, conj_planarU_zero, conj_planarU_zero]
    ring
  rw [planarK_eq]
  simp_rw [h]
  rw [integral_sub ((integrable_mul_right _ _ _ _).const_mul _) (integrable_mul_right _ _ _ _),
    integral_const_mul, integral_mul, integral_mul]
  simp only [ite_true, one_ne_zero, ite_false]
  field_simp
  ring

lemma K10 (x y : ℂ) : planarK 1 0 x y = planarU 0 x y * conj (y - x) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h : ∀ s : ℂ, conj (planarU 1 s x) * planarU 0 s y =
      conj (y - x) * (planarU 0 x s * conj (planarU 0 y s)) -
        planarU 0 x s * conj (planarU 1 y s) := fun s => by
    rw [planarU_one, planarU_one, map_mul, map_mul, conj_planarU_zero, conj_planarU_zero]
    simp only [map_sub]
    ring
  rw [planarK_eq]
  simp_rw [h]
  rw [integral_sub ((integrable_mul_right _ _ _ _).const_mul _) (integrable_mul_right _ _ _ _),
    integral_const_mul, integral_mul, integral_mul]
  simp only [ite_true, zero_ne_one, ite_false]
  field_simp
  ring

lemma K11 (x y : ℂ) :
    planarK 1 1 x y = planarU 0 x y * (1 + conj (y - x) * (x - y)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h : ∀ s : ℂ, conj (planarU 1 s x) * planarU 1 s y =
      (planarU 1 x s * conj (planarU 1 y s) - (x - y) * (planarU 0 x s * conj (planarU 1 y s))) -
      (conj (y - x) * (planarU 1 x s * conj (planarU 0 y s)) -
        conj (y - x) * (x - y) * (planarU 0 x s * conj (planarU 0 y s))) := fun s => by
    simp only [planarU_one, map_mul, conj_planarU_zero, map_sub]
    ring
  rw [planarK_eq]
  simp_rw [h]
  rw [integral_sub, integral_sub, integral_sub]
  · simp only [integral_const_mul, integral_mul]
    simp only [ite_true, zero_ne_one, one_ne_zero, ite_false]
    field_simp
    ring
  · exact (integrable_mul_right _ _ _ _).const_mul _
  · exact (integrable_mul_right _ _ _ _).const_mul _
  · exact integrable_mul_right _ _ _ _
  · exact (integrable_mul_right _ _ _ _).const_mul _
  · exact (integrable_mul_right _ _ _ _).sub ((integrable_mul_right _ _ _ _).const_mul _)
  · exact ((integrable_mul_right _ _ _ _).const_mul _).sub
      ((integrable_mul_right _ _ _ _).const_mul _)

end Planar

/-- The jets at a point are orthonormal. -/
theorem planarK_diag (i j : ℕ) (x : ℂ) : planarK i j x x = if i = j then 1 else 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h : ∀ s : ℂ, conj (planarU i s x) * planarU j s x =
      (-1) ^ (i + j) * (planarU j x s * conj (planarU i x s)) := fun s => by
    have e : s - x = -1 * (x - s) := by ring
    rw [Planar.planarU_eq i s x, Planar.planarU_eq j s x, Planar.planarU_eq i x s,
      Planar.planarU_eq j x s, e, mul_pow, mul_pow]
    simp only [map_div₀, map_mul, map_pow, map_neg, map_one, Planar.conj_planarU_zero,
      Complex.conj_ofReal]
    ring
  rw [Planar.planarK_eq]
  simp_rw [h]
  rw [integral_const_mul, Planar.integral_mul]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    have h1 : planarU 0 x x = 1 := by
      rw [Planar.planarU_zero, ← Complex.exp_zero]
      congr 1
      ring
    rw [h1, ← two_mul, pow_mul]
    simp [hpi]
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
    simp

/-- The two-body kernel of `H²`. -/
theorem planar_two_body (x y : ℂ) :
    planarK 0 0 x y * planarK 1 1 x y - planarK 0 1 x y * planarK 1 0 x y = planarV 0 x y := by
  rw [Planar.K00, Planar.K01, Planar.K10, Planar.K11, Planar.planarV_eq]
  have h : planarU 0 ((√2 : ℝ) * x) ((√2 : ℝ) * y) = planarU 0 x y * planarU 0 x y := by
    simp only [Planar.planarU_zero, ← Complex.exp_add, map_mul, Complex.conj_ofReal]
    congr 1
    linear_combination (x * conj y - (x * conj x + y * conj y) / 2) * Planar.sqrt_two_sq
  rw [h]
  ring

namespace Planar

/-- The coupling coefficients are the coefficients of an orthogonal change of variables. -/
lemma coup_sum (u v : ℝ) {z T : ℕ} (hz : z ≤ T) (X Y : ℂ) :
    ∑ p ∈ range (T + 1), (coup u v z T p : ℂ) *
        ((X ^ p / √(p.factorial)) * (Y ^ (T - p) / √((T - p).factorial))) =
      (u * X - v * Y) ^ z / √(z.factorial) *
        ((v * X + u * Y) ^ (T - z) / √((T - z).factorial)) := by
  set P : Polynomial ℝ := (Polynomial.C u * Polynomial.X - Polynomial.C v) ^ z *
    (Polynomial.C v * Polynomial.X + Polynomial.C u) ^ (T - z) with hP
  have hdeg : P.natDegree < T + 1 := by
    have h1 : (Polynomial.C u * Polynomial.X - Polynomial.C v).natDegree ≤ 1 := by
      compute_degree
    have h2 : (Polynomial.C v * Polynomial.X + Polynomial.C u).natDegree ≤ 1 := by
      compute_degree
    have h3 := Polynomial.natDegree_pow_le_of_le z h1
    have h4 := Polynomial.natDegree_pow_le_of_le (T - z) h2
    have h5 := Polynomial.natDegree_mul_le_of_le h3 h4
    rw [hP]
    omega
  have hom : ∀ Y : ℂ, ∑ p ∈ range (T + 1), (P.coeff p : ℂ) * (X ^ p * Y ^ (T - p)) =
      (u * X - v * Y) ^ z * (v * X + u * Y) ^ (T - z) := by
    have hd : Dense ({0}ᶜ : Set ℂ) := dense_compl_singleton 0
    refine fun Y => congrFun (Continuous.ext_on (f := fun Y : ℂ =>
      ∑ p ∈ range (T + 1), (P.coeff p : ℂ) * (X ^ p * Y ^ (T - p)))
      (g := fun Y => (u * X - v * Y) ^ z * (v * X + u * Y) ^ (T - z)) hd
      (by fun_prop) (by fun_prop) ?_) Y
    intro Y hY
    have hY : Y ≠ 0 := hY
    have h1 := Polynomial.eval₂_eq_sum_range' Complex.ofRealHom hdeg (X / Y)
    have h2 : Polynomial.eval₂ Complex.ofRealHom (X / Y) P =
        (u * (X / Y) - v) ^ z * (v * (X / Y) + u) ^ (T - z) := by
      simp [hP, Polynomial.eval₂_mul, Polynomial.eval₂_pow]
    have h3 : (u * X - v * Y : ℂ) = Y * (u * (X / Y) - v) := by field_simp
    have h4 : (v * X + u * Y : ℂ) = Y * (v * (X / Y) + u) := by field_simp
    simp only
    rw [h3, h4, mul_pow, mul_pow]
    calc _ = Y ^ T * ∑ p ∈ range (T + 1), Complex.ofRealHom (P.coeff p) * (X / Y) ^ p := by
          rw [mul_sum]
          refine sum_congr rfl fun p hp => ?_
          have hp : p ≤ T := Nat.lt_succ_iff.1 (mem_range.1 hp)
          rw [div_pow, ← Nat.sub_add_cancel hp, pow_add, Nat.add_sub_cancel]
          simp only [Complex.ofRealHom_eq_coe]
          field_simp
      _ = _ := by
          rw [← h1, h2]
          have : Y ^ T = Y ^ z * Y ^ (T - z) := by rw [← pow_add, Nat.add_sub_cancel' hz]
          rw [this]
          ring
  rw [div_mul_div_comm, ← hom Y, sum_div]
  refine sum_congr rfl fun p hp => ?_
  have hp : p ≤ T := Nat.lt_succ_iff.1 (mem_range.1 hp)
  have hc : (coup u v z T p : ℂ) = √(p.factorial) * √((T - p).factorial) /
      (√(z.factorial) * √((T - z).factorial)) * P.coeff p := by
    unfold coup
    rw [ite_eq_left ⟨hz, hp⟩, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity)]
    push_cast
    rfl
  rw [hc]
  have h1 := sqrt_fact_ne p
  have h2 := sqrt_fact_ne (T - p)
  have h3 := sqrt_fact_ne z
  have h4 := sqrt_fact_ne (T - z)
  field_simp

/-- Separation of the centre and the relative coordinate for two particles of charges
`k₁²` and `k₂²`. -/
lemma coup_product {u v k₁ k₂ : ℝ} (huv : u ^ 2 + v ^ 2 = 1) (hk : u * k₁ = v * k₂) {z T : ℕ}
    (hz : z ≤ T) (A B W : ℂ) :
    ∑ p ∈ range (T + 1), (coup u v z T p : ℂ) *
        (planarU p A (k₁ * W) * planarU (T - p) B (k₂ * W)) =
      planarU (T - z) (v * A + u * B) ((v * k₁ + u * k₂ : ℝ) * W) *
        planarU z (u * A - v * B) 0 := by
  have huv' : (u : ℂ) ^ 2 + (v : ℂ) ^ 2 = 1 := by exact_mod_cast huv
  have hk' : (u : ℂ) * k₁ = v * k₂ := by exact_mod_cast hk
  have hE : planarU 0 A (k₁ * W) * planarU 0 B (k₂ * W) =
      planarU 0 (v * A + u * B) ((v * k₁ + u * k₂ : ℝ) * W) * planarU 0 (u * A - v * B) 0 := by
    simp only [planarU_zero, ← Complex.exp_add]
    congr 1
    push_cast
    simp only [map_mul, map_add, map_sub, Complex.conj_ofReal, map_zero]
    linear_combination
      (-(A * k₁ + B * k₂) * conj W + (A * conj A + B * conj B) / 2 +
        (k₁ ^ 2 + k₂ ^ 2) * W * conj W / 2) * huv' +
      ((u * A - v * B) * conj W - (u * k₁ - v * k₂) * W * conj W / 2) * hk'
  have hS := coup_sum u v hz (A - k₁ * W) (B - k₂ * W)
  have e1 : (u * (A - k₁ * W) - v * (B - k₂ * W) : ℂ) = u * A - v * B - 0 := by
    linear_combination -W * hk'
  have e2 : (v * (A - k₁ * W) + u * (B - k₂ * W) : ℂ) =
      v * A + u * B - (v * k₁ + u * k₂ : ℝ) * W := by
    push_cast; ring
  rw [e1, e2] at hS
  rw [planarU_eq (T - z), planarU_eq z]
  calc _ = planarU 0 A (k₁ * W) * planarU 0 B (k₂ * W) *
        ∑ p ∈ range (T + 1), (coup u v z T p : ℂ) *
          (((A - k₁ * W) ^ p / √(p.factorial)) *
            ((B - k₂ * W) ^ (T - p) / √((T - p).factorial))) := by
        rw [mul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [planarU_eq p, planarU_eq (T - p)]
        ring
    _ = _ := by
        rw [hS, hE]
        ring

end Planar
namespace Planar

lemma sqrt_three_sq : ((√3 : ℝ) : ℂ) * (√3 : ℝ) = 3 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- The rescaled centre coordinate of a pair at `a` and an electron at `b`. -/
def cen (a b : ℂ) : ℂ := (√(2 / 3) : ℝ) * ((√2 : ℝ) * a) + (1 / √3 : ℝ) * b

/-- The rescaled relative coordinate of a pair at `a` and an electron at `b`. -/
def rel (a b : ℂ) : ℂ := (1 / √3 : ℝ) * ((√2 : ℝ) * a) - (√(2 / 3) : ℝ) * b

lemma sqrt_two_thirds : √(2 / 3) = √2 / √3 := Real.sqrt_div (by norm_num) 3

lemma cen_eq (a b : ℂ) : cen a b = (2 * a + b) / (√3 : ℝ) := by
  unfold cen
  rw [sqrt_two_thirds]
  push_cast
  linear_combination a / (√3 : ℝ) * sqrt_two_sq

lemma rel_eq (a b : ℂ) : rel a b = (√2 : ℝ) / (√3 : ℝ) * (a - b) := by
  unfold rel
  rw [sqrt_two_thirds]
  push_cast
  ring

/-- The three-body vectors in centre and relative coordinates. -/
lemma Phi3_eq {T z : ℕ} (hz : z ≤ T) (a b w : ℂ) :
    Phi3 T z a b w = planarU (T - z) (cen a b) ((√3 : ℝ) * w) * planarU z (rel a b) 0 := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h := coup_product (u := 1 / √3) (v := √(2 / 3)) (k₁ := √2) (k₂ := 1)
    (by rw [sqrt_two_thirds]; field_simp; nlinarith) (by rw [sqrt_two_thirds]; field_simp) hz
    ((√2 : ℝ) * a) b w
  have e : √(2 / 3) * √2 + 1 / √3 * 1 = √3 := by
    rw [sqrt_two_thirds]; field_simp; nlinarith
  rw [e] at h
  unfold Phi3 s3 cen rel
  rw [← h]
  refine sum_congr rfl fun p _ => ?_
  rw [planarV_eq, Complex.ofReal_one, one_mul]

/-- The averaged three-body kernel in closed form. -/
lemma average3_aux {T z z' : ℕ} (hz : z ≤ T) (hz' : z' ≤ T) (a b a' b' : ℂ) :
    3 * ∫ w : ℂ, Phi3 T z a b w * conj (Phi3 T z' a' b' w) * (1 / Real.pi : ℝ) =
      if z = z' then planarU z (rel a b) 0 * conj (planarU z (rel a' b') 0) *
        planarU 0 (cen a b) (cen a' b') else 0 := by
  have h : ∀ w : ℂ, Phi3 T z a b w * conj (Phi3 T z' a' b' w) * (1 / Real.pi : ℝ) =
      (planarU z (rel a b) 0 * conj (planarU z' (rel a' b') 0)) *
        (planarU (T - z) (cen a b) ((√3 : ℝ) * w) *
          conj (planarU (T - z') (cen a' b') ((√3 : ℝ) * w)) * (1 / Real.pi : ℝ)) := fun w => by
    rw [Phi3_eq hz, Phi3_eq hz', map_mul]
    ring
  simp_rw [h]
  rw [integral_const_mul, average_scaled _ _ _ _ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne',
    Real.sq_sqrt (by norm_num)]
  by_cases hzz : z = z'
  · subst hzz
    simp only [ite_true]
    push_cast
    ring
  · have : T - z ≠ T - z' := by omega
    simp [hzz, this]

lemma planarR3_eq (z : ℕ) (a b a' b' : ℂ) :
    planarR3 z a b a' b' = planarU z (rel a b) 0 * conj (planarU z (rel a' b') 0) *
        planarU 0 (cen a b) (cen a' b') := by
  unfold planarR3
  rw [average3_aux le_rfl le_rfl]
  simp

end Planar

/-- Averaging the three-body vectors over the centre. -/
theorem planar_average3 {T z z' : ℕ} (hz : z ≤ T) (hz' : z' ≤ T) (a b a' b' : ℂ) :
    3 * ∫ w : ℂ, Phi3 T z a b w * conj (Phi3 T z' a' b' w) * (1 / Real.pi : ℝ) =
      if z = z' then planarR3 z a b a' b' else 0 := by
  rw [Planar.average3_aux hz hz', Planar.planarR3_eq]

namespace Planar

/-- Two equal charges: centre and relative coordinate. -/
lemma s2_product {z T : ℕ} (hz : z ≤ T) (A B W : ℂ) :
    ∑ p ∈ range (T + 1), (s2 z T p : ℂ) * (planarU p A W * planarU (T - p) B W) =
      planarU (T - z) ((A + B) / (√2 : ℝ)) ((√2 : ℝ) * W) *
        planarU z ((A - B) / (√2 : ℝ)) 0 := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h := coup_product (u := 1 / √2) (v := 1 / √2) (k₁ := 1) (k₂ := 1)
    (by field_simp; nlinarith) rfl hz A B W
  have e : 1 / √2 * 1 + 1 / √2 * 1 = √2 := by field_simp; nlinarith
  rw [e] at h
  simp only [Complex.ofReal_one, one_mul] at h
  unfold s2
  rw [h]
  congr 2 <;> push_cast <;> ring

/-- The relative part of the four-body vector. -/
def Rel4 (D r : ℕ) (a b b' : ℂ) : ℂ :=
  (√2 : ℝ) * planarU (D - r) (a - (b + b') / 2) 0 * planarU r ((b - b') / (√2 : ℝ)) 0

/-- The four-body vectors in centre and relative coordinates. -/
lemma Phi4_eq {T D r : ℕ} (hD : D ≤ T) (hr : r ≤ D) (a b b' w : ℂ) :
    Phi4 T D r a b b' w =
      planarU (T - D) (a + (b + b') / 2) ((2 : ℝ) * w) * Rel4 D r a b b' := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  set m : ℂ := (b + b') / 2 with hm
  -- the electron pair at fixed `p`
  have inner : ∀ p ∈ range (T + 1), ∑ j ∈ range (T + 1 - p), (s4 D r p j (T - p - j) : ℂ) *
      (planarV p a w * planarU j b w * planarU (T - p - j) b' w) =
      if p ≤ T - r then (√2 : ℝ) * planarU r ((b - b') / (√2 : ℝ)) 0 * ((s2 (D - r) (T - r) p : ℂ) *
        (planarU p ((√2 : ℝ) * a) ((√2 : ℝ) * w) *
          planarU (T - r - p) ((√2 : ℝ) * m) ((√2 : ℝ) * w))) else 0 := by
    intro p hp
    have hp : p ≤ T := Nat.lt_succ_iff.1 (mem_range.1 hp)
    have hs : ∀ j ∈ range (T + 1 - p), s4 D r p j (T - p - j) =
        if p ≤ T - r then √2 * s2 r (T - p) j * s2 (D - r) (T - r) p else 0 := by
      intro j hj
      have hj : j < T + 1 - p := mem_range.1 hj
      unfold s4
      have e1 : j + (T - p - j) = T - p := by omega
      have e2 : p + j + (T - p - j) = T := by omega
      rw [e1, e2]
      by_cases h : p ≤ T - r
      · rw [ite_eq_left (by omega), ite_eq_left h]
      · rw [ite_eq_right (by omega), ite_eq_right h]
    by_cases h : p ≤ T - r
    · rw [ite_eq_left h]
      have hrT : r ≤ T - p := by omega
      have h1 := s2_product hrT b b' w
      have e3 : (b + b') / (√2 : ℝ) = (√2 : ℝ) * m := by
        rw [hm, div_eq_iff h2]
        linear_combination -(b + b') / 2 * sqrt_two_sq
      rw [e3, show T - p - r = T - r - p by omega] at h1
      calc _ = (√2 : ℝ) * (s2 (D - r) (T - r) p : ℂ) * planarV p a w *
            ∑ j ∈ range (T - p + 1), (s2 r (T - p) j : ℂ) *
              (planarU j b w * planarU (T - p - j) b' w) := by
            rw [mul_sum, show T + 1 - p = T - p + 1 by omega]
            refine sum_congr rfl fun j hj => ?_
            rw [hs j (by rw [show T + 1 - p = T - p + 1 by omega]; exact hj), ite_eq_left h]
            push_cast
            ring
        _ = _ := by
            rw [h1, planarV_eq]
            ring
    · rw [ite_eq_right h]
      refine sum_eq_zero fun j hj => ?_
      rw [hs j hj, ite_eq_right h]
      simp
  unfold Phi4
  rw [sum_congr rfl inner, ← sum_filter]
  have hf : (range (T + 1)).filter (fun p => p ≤ T - r) = range (T - r + 1) := by
    ext p
    simp only [mem_filter, mem_range]
    omega
  rw [hf, ← mul_sum, s2_product (by omega : D - r ≤ T - r)]
  have e4 : ((√2 : ℝ) * a + (√2 : ℝ) * m) / (√2 : ℝ) = a + m := by field_simp
  have e5 : ((√2 : ℝ) * a - (√2 : ℝ) * m) / (√2 : ℝ) = a - m := by field_simp
  have e6 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) * w) = (2 : ℝ) * w := by
    rw [← mul_assoc, sqrt_two_sq]; norm_num
  rw [e4, e5, e6, show T - r - (D - r) = T - D by omega]
  unfold Rel4
  ring

/-- The averaged four-body kernel in closed form. -/
lemma average4_aux {T D D' r r' : ℕ} (hD : D ≤ T) (hD' : D' ≤ T) (hr : r ≤ D) (hr' : r' ≤ D')
    (a b c a' b' c' : ℂ) :
    ∫ w : ℂ, Phi4 T D r a b c w * conj (Phi4 T D' r' a' b' c' w) * (1 / Real.pi : ℝ) =
      if D = D' then Rel4 D r a b c * conj (Rel4 D' r' a' b' c') *
        ((1 / 4 : ℝ) * planarU 0 (a + (b + c) / 2) (a' + (b' + c') / 2)) else 0 := by
  have h : ∀ w : ℂ, Phi4 T D r a b c w * conj (Phi4 T D' r' a' b' c' w) * (1 / Real.pi : ℝ) =
      (Rel4 D r a b c * conj (Rel4 D' r' a' b' c')) *
        (planarU (T - D) (a + (b + c) / 2) ((2 : ℝ) * w) *
          conj (planarU (T - D') (a' + (b' + c') / 2) ((2 : ℝ) * w)) * (1 / Real.pi : ℝ)) :=
    fun w => by
      rw [Phi4_eq hD hr, Phi4_eq hD' hr', map_mul]
      ring
  simp_rw [h]
  rw [integral_const_mul, average_scaled _ _ _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  by_cases hDD : D = D'
  · subst hDD
    simp only [ite_true]
    norm_num
  · have : T - D ≠ T - D' := by omega
    simp [hDD, this]

lemma le_of_mem_odds {D r : ℕ} (hr : r ∈ odds D) : r ≤ D :=
  (mem_Icc.1 (mem_filter.1 hr).1).2

end Planar

/-- Averaging the four-body vectors over the centre. -/
theorem planar_average4 {T D D' r r' : ℕ} (hD : D ≤ T) (hD' : D' ≤ T) (hr : r ∈ odds D)
    (hr' : r' ∈ odds D') (a b c a' b' c' : ℂ) :
    ∫ w : ℂ, Phi4 T D r a b c w * conj (Phi4 T D' r' a' b' c' w) * (1 / Real.pi : ℝ) =
      if D = D' then ∫ w : ℂ, Phi4 D D r a b c w * conj (Phi4 D D r' a' b' c' w) *
        (1 / Real.pi : ℝ) else 0 := by
  rw [Planar.average4_aux hD hD' (Planar.le_of_mem_odds hr) (Planar.le_of_mem_odds hr')]
  by_cases hDD : D = D'
  · subst hDD
    rw [Planar.average4_aux le_rfl le_rfl (Planar.le_of_mem_odds hr) (Planar.le_of_mem_odds hr')]
    simp
  · simp [hDD]

namespace Planar

/-- The generating series of the three-body coefficients. -/
lemma hasSum_q3 (t : ℂ) :
    HasSum (fun z : ℕ => (q3 z : ℂ) * (t ^ z / z.factorial))
      (-((1 + 3 / 2 * t) * exp (-t / 2))) := by
  have h0 : HasSum (fun z : ℕ => (-t / 2) ^ z / (z.factorial : ℂ)) (exp (-t / 2)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (-t / 2)
  have h1 : HasSum (fun z : ℕ => (z : ℂ) * ((-t / 2) ^ z / (z.factorial : ℂ)))
      (-t / 2 * exp (-t / 2)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    refine (h0.mul_left (-t / 2)).congr_fun ?_
    intro z
    have hz : (z.factorial : ℂ) ≠ 0 := by exact_mod_cast z.factorial_ne_zero
    have hz1 : ((z : ℂ) + 1) ≠ 0 := by exact_mod_cast z.succ_ne_zero
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  have h2 := (h1.mul_left 3).sub h0
  convert! h2 using 1
  · funext z
    unfold q3
    push_cast
    rw [show -t / 2 = -1 / 2 * t by ring, mul_pow]
    ring
  · ring

lemma mul_rel (z : ℕ) (α β : ℂ) :
    planarU z α 0 * conj (planarU z β 0) =
      planarU 0 α 0 * planarU 0 0 β * ((α * conj β) ^ z / z.factorial) := by
  have hs : ((√(z.factorial) : ℝ) : ℂ) * (√(z.factorial) : ℝ) = (z.factorial : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
  rw [planarU_eq z α, planarU_eq z β, ← hs]
  simp only [map_div₀, map_mul, map_pow, sub_zero, conj_planarU_zero, Complex.conj_ofReal]
  rw [mul_pow, div_mul_div_comm]
  ring

end Planar

/-- The three-body kernel of `H²` as a sum over relative levels. -/
theorem planar_three_body (x s y s' : ℂ) :
    HasSum (fun z : ℕ => (q3 z : ℂ) * planarR3 z x s y s') (-planarT3 x s y s') := by
  have h33 := Planar.sqrt_three_sq
  have h3 : ((√3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  set t : ℂ := Planar.rel x s * conj (Planar.rel y s') with ht
  set P : ℂ := planarU 0 (Planar.rel x s) 0 * planarU 0 0 (Planar.rel y s') *
    planarU 0 (Planar.cen x s) (Planar.cen y s') with hP
  have ht' : t = 2 / 3 * ((x - s) * conj (y - s')) := by
    rw [ht, Planar.rel_eq, Planar.rel_eq]
    simp only [map_mul, map_div₀, Complex.conj_ofReal]
    rw [← h33, ← Planar.sqrt_two_sq]
    field_simp
  have key : P * exp (-t / 2) = planarU 0 x y * planarU 0 s y * conj (planarU 0 s' x) := by
    rw [hP, ht', Planar.conj_planarU_zero, Planar.rel_eq, Planar.rel_eq, Planar.cen_eq,
      Planar.cen_eq]
    simp only [Planar.planarU_zero, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_div₀, map_sub, map_add, Complex.conj_ofReal, map_zero, map_ofNat]
    have e2 := Planar.sqrt_two_sq
    generalize ((√2 : ℝ) : ℂ) = r2 at e2
    generalize ((√3 : ℝ) : ℂ) = r3 at h33 h3
    have e2' : r2 ^ 2 = 2 := by rw [sq, e2]
    have e3' : r3 ^ 2 = 3 := by rw [sq, h33]
    field_simp
    rw [e2', e3']
    ring
  have hsum := (Planar.hasSum_q3 t).mul_left P
  convert! hsum using 1
  · funext z
    rw [Planar.planarR3_eq, Planar.mul_rel]
    ring
  · have : P * -((1 + 3 / 2 * t) * exp (-t / 2)) = -((1 + 3 / 2 * t) * (P * exp (-t / 2))) := by
      ring
    rw [this, key, ht']
    unfold planarT3
    rw [Planar.K00, Planar.K01, Planar.K10, Planar.K11, Planar.planarU_one s y,
      Planar.planarU_one s' x]
    simp only [map_mul, map_sub]
    ring

namespace Planar

lemma enorm_planarU_sub (i : ℕ) (a b : ℂ) : ‖planarU i a b‖ₑ = ‖planarU i (a - b) 0‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_planarU, norm_planarU, sub_zero]

lemma measurable_planarU {α : Type*} [MeasurableSpace α] (i : ℕ) {f g : α → ℂ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun t => ‖planarU i (f t) (g t)‖ₑ := by
  have h : Continuous fun p : ℂ × ℂ => planarU i p.1 p.2 := by
    unfold planarU; fun_prop
  exact (h.measurable.comp (hf.prodMk hg)).enorm

lemma measurable_rel {α : Type*} [MeasurableSpace α] {f g : α → ℂ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun t => rel (f t) (g t) := by
  unfold rel; fun_prop

lemma measurable_cen {α : Type*} [MeasurableSpace α] {f g : α → ℂ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun t => cen (f t) (g t) := by
  unfold cen; fun_prop

/-- The integral of the absolute value of a relative wave function. -/
def mass (i : ℕ) : ℝ := ∫ ζ : ℂ, ‖planarU i ζ 0‖

lemma mass_nonneg (i : ℕ) : 0 ≤ mass i := integral_nonneg fun _ => norm_nonneg _

lemma lintegral_scaled (i : ℕ) {c : ℝ} (hc : c ≠ 0) (x : ℂ) :
    ∫⁻ s : ℂ, ‖planarU i (c * (x - s)) 0‖ₑ = ENNReal.ofReal ((c ^ 2)⁻¹ * mass i) := by
  have h1 : Integrable fun s : ℂ => planarU i (c * (x - s)) 0 := by
    have := ((integrable_planarU_left i 0).comp_smul hc).comp_sub_left x
    simpa only [Complex.real_smul] using this
  rw [← ofReal_integral_norm_eq_lintegral_enorm h1]
  congr 1
  rw [integral_sub_left_eq_self (fun s : ℂ => ‖planarU i (c * s) 0‖) volume x]
  have h2 := Measure.integral_comp_smul (volume : Measure ℂ) (fun s => ‖planarU i s 0‖) c
  simp only [Complex.real_smul, Complex.finrank_real_complex] at h2
  rw [h2, abs_of_nonneg (by positivity), smul_eq_mul]
  rfl

lemma norm_sq_planarU (k : ℕ) (ζ : ℂ) :
    ‖planarU k ζ 0‖ ^ 2 = ‖ζ‖ ^ (2 * k) * Real.exp (-‖ζ‖ ^ 2 / 2) ^ 2 / k.factorial := by
  rw [norm_planarU, sub_zero, div_pow, Real.sq_sqrt (by positivity), mul_pow, ← pow_mul, mul_comm k]

lemma integrable_norm_sq (k : ℕ) : Integrable fun ζ : ℂ => ‖planarU k ζ 0‖ ^ 2 := by
  refine (integrable_mul_right k k 0 0).norm.congr (Filter.Eventually.of_forall fun ζ => ?_)
  simp only [norm_mul, RCLike.norm_conj]
  rw [norm_planarU, norm_planarU, sub_zero, zero_sub, norm_neg]
  ring

lemma integral_norm_sq (k : ℕ) : ∫ ζ : ℂ, ‖planarU k ζ 0‖ ^ 2 = Real.pi := by
  have h : ∀ ζ : ℂ, planarU k 0 ζ * conj (planarU k 0 ζ) = ((‖planarU k ζ 0‖ ^ 2 : ℝ) : ℂ) := by
    intro ζ
    rw [Complex.mul_conj, ← Complex.sq_norm, norm_planarU, norm_planarU, sub_zero, zero_sub,
      norm_neg]
  have h1 := integral_mul k k 0 0
  simp_rw [h] at h1
  rw [integral_complex_ofReal, planarU_zero] at h1
  simp only [ite_true, map_zero, mul_zero, add_zero, zero_div, sub_zero, Complex.exp_zero,
    mul_one] at h1
  exact_mod_cast h1

/-- A pointwise bound that replaces the Cauchy-Schwarz inequality. -/
lemma norm_planarU_le_weight (z : ℕ) (ζ : ℂ) :
    ‖planarU z ζ 0‖ ≤ (‖planarU z ζ 0‖ ^ 2 + 2 * (z + 1) * ‖planarU (z + 1) ζ 0‖ ^ 2 +
      (z + 1) * (z + 2) * ‖planarU (z + 2) ζ 0‖ ^ 2) + (1 + ‖ζ‖ ^ 2) ^ (-(4 : ℝ) / 2) := by
  have hz : (z.factorial : ℝ) ≠ 0 := by positivity
  have e1 : (z + 1) * ‖planarU (z + 1) ζ 0‖ ^ 2 = ‖planarU z ζ 0‖ ^ 2 * ‖ζ‖ ^ 2 := by
    rw [norm_sq_planarU, norm_sq_planarU, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have e2 : (z + 1) * (z + 2) * ‖planarU (z + 2) ζ 0‖ ^ 2 =
      ‖planarU z ζ 0‖ ^ 2 * (‖ζ‖ ^ 2) ^ 2 := by
    rw [norm_sq_planarU, norm_sq_planarU, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have e3 : (1 + ‖ζ‖ ^ 2) ^ (-(4 : ℝ) / 2) = ((1 + ‖ζ‖ ^ 2) ^ 2)⁻¹ := by
    rw [show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  rw [e3, e2, mul_assoc 2, e1]
  set f := ‖planarU z ζ 0‖ with hf
  have hf0 : 0 ≤ f := norm_nonneg _
  set q := 1 + ‖ζ‖ ^ 2 with hq
  have hq0 : 0 < q := by positivity
  have h1 : f ^ 2 + 2 * (f ^ 2 * ‖ζ‖ ^ 2) + f ^ 2 * (‖ζ‖ ^ 2) ^ 2 = (f * q) ^ 2 := by
    rw [hq]; ring
  have h2 : f = (f * q) * q⁻¹ := by field_simp
  rw [h1, ← inv_pow]
  nlinarith [sq_nonneg (f * q - q⁻¹), sq_nonneg (f * q), sq_nonneg q⁻¹]

lemma mass_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℕ, mass z ≤ C * (z + 1) ^ 2 := by
  have hW : Integrable fun ζ : ℂ => (1 + ‖ζ‖ ^ 2) ^ (-(4 : ℝ) / 2) :=
    integrable_rpow_neg_one_add_norm_sq (by rw [Complex.finrank_real_complex]; norm_num)
  set W := ∫ ζ : ℂ, (1 + ‖ζ‖ ^ 2) ^ (-(4 : ℝ) / 2) with hWdef
  have hW0 : 0 ≤ W := integral_nonneg fun ζ => by positivity
  refine ⟨5 * Real.pi + W, by positivity, fun z => ?_⟩
  have i0 := integrable_norm_sq z
  have i1 := (integrable_norm_sq (z + 1)).const_mul (2 * ((z : ℝ) + 1))
  have i2 := (integrable_norm_sq (z + 2)).const_mul (((z : ℝ) + 1) * (z + 2))
  have h := integral_mono (integrable_planarU_left z 0).norm (((i0.add i1).add i2).add hW)
    fun ζ => norm_planarU_le_weight z ζ
  have h' : mass z ≤ Real.pi + 2 * (z + 1) * Real.pi + (z + 1) * (z + 2) * Real.pi + W := by
    refine h.trans (le_of_eq ?_)
    rw [integral_add' ((i0.add i1).add i2) hW, integral_add' (i0.add i1) i2, integral_add' i0 i1,
      integral_const_mul, integral_const_mul, integral_norm_sq, integral_norm_sq, integral_norm_sq]
  refine h'.trans ?_
  have hz : (0 : ℝ) ≤ z := z.cast_nonneg
  have hpi := Real.pi_pos
  have h5 : 1 + 2 * ((z : ℝ) + 1) + (z + 1) * (z + 2) ≤ 5 * (z + 1) ^ 2 := by nlinarith
  have h6 : (1 : ℝ) ≤ (z + 1) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h5 hpi.le, mul_le_mul_of_nonneg_left h6 hW0]

lemma enorm_planarR3 (z : ℕ) (a b a' b' : ℂ) :
    ‖planarR3 z a b a' b'‖ₑ = ‖planarU z (rel a b) 0‖ₑ * ‖planarU z (rel a' b') 0‖ₑ *
      ‖planarU 0 (cen a b) (cen a' b')‖ₑ := by
  rw [planarR3_eq, enorm_mul, enorm_mul]
  congr 2
  rw [← ofReal_norm, RCLike.norm_conj, ofReal_norm]

lemma ratio_ne : √2 / √3 ≠ 0 := by positivity

lemma ratio_sq : ((√2 / √3) ^ 2)⁻¹ = 3 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num

lemma lintegral_rel (z : ℕ) (x : ℂ) :
    ∫⁻ s : ℂ, ‖planarU z (rel x s) 0‖ₑ = ENNReal.ofReal (3 / 2 * mass z) := by
  rw [← ratio_sq, ← lintegral_scaled z ratio_ne x]
  simp_rw [rel_eq]
  push_cast
  rfl

lemma rel_sub (z : ℕ) (y r : ℂ) :
    ‖planarU z (rel y (y - r)) 0‖ₑ = ‖planarU z (rel 0 r) 0‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_planarU, norm_planarU, rel_eq, rel_eq, sub_zero, sub_zero,
    sub_sub_cancel, zero_sub, mul_neg, norm_neg]

/-- The integral over the centre at fixed relative coordinate. -/
lemma lintegral_cen (γ r : ℂ) :
    ∫⁻ y : ℂ, ‖planarU 0 γ (cen y (y - r))‖ₑ = ENNReal.ofReal (1 / 3 * mass 0) := by
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  have h3' : ((√3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h3
  have h := lintegral_scaled 0 h3 ((γ + r / (√3 : ℝ)) / (√3 : ℝ))
  rw [Real.sq_sqrt (by norm_num)] at h
  rw [one_div, ← h]
  refine lintegral_congr fun y => ?_
  rw [enorm_planarU_sub, cen_eq]
  congr 3
  field_simp
  linear_combination y * sqrt_three_sq

lemma lintegral_cen' (γ r : ℂ) :
    ∫⁻ y : ℂ, ‖planarU 0 (cen y (y - r)) γ‖ₑ = ENNReal.ofReal (1 / 3 * mass 0) := by
  rw [← lintegral_cen γ r]
  refine lintegral_congr fun y => ?_
  rw [← ofReal_norm, ← ofReal_norm, norm_planarU, norm_planarU, norm_sub_rev]

lemma measurable_R3 {α : Type*} [MeasurableSpace α] (z : ℕ) {f g h k : α → ℂ} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) (hk : Measurable k) :
    Measurable fun t => ‖planarR3 z (f t) (g t) (h t) (k t)‖ₑ := by
  simp_rw [enorm_planarR3]
  exact ((measurable_planarU z (measurable_rel hf hg) measurable_const).mul
    (measurable_planarU z (measurable_rel hh hk) measurable_const)).mul
    (measurable_planarU 0 (measurable_cen hf hg) (measurable_cen hh hk))

lemma lintegral_triple {f : ℂ × ℂ × ℂ → ENNReal} (hf : Measurable f) :
    ∫⁻ q, f q = ∫⁻ a, ∫⁻ b, ∫⁻ c, f (a, b, c) := by
  rw [Measure.volume_eq_prod, lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [Measure.volume_eq_prod, lintegral_prod (fun p => f (a, p))
    (hf.comp measurable_prodMk_left).aemeasurable]

/-- The value of both integrals of the averaged kernel. -/
def total (z : ℕ) : ENNReal := ENNReal.ofReal (3 / 2 * mass z) *
  (ENNReal.ofReal (3 / 2 * mass z) * ENNReal.ofReal (1 / 3 * mass 0))

lemma lintegral_R3_left (z : ℕ) (x : ℂ) :
    ∫⁻ q : ℂ × ℂ × ℂ, ‖planarR3 z x q.1 q.2.1 q.2.2‖ₑ = total z := by
  rw [lintegral_triple (f := fun q => ‖planarR3 z x q.1 q.2.1 q.2.2‖ₑ)
    (measurable_R3 z measurable_const measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd))]
  have h : ∀ s : ℂ, ∫⁻ y, ∫⁻ s', ‖planarR3 z x s y s'‖ₑ =
      ‖planarU z (rel x s) 0‖ₑ *
        (ENNReal.ofReal (3 / 2 * mass z) * ENNReal.ofReal (1 / 3 * mass 0)) := by
    intro s
    calc _ = ∫⁻ y, ∫⁻ r, ‖planarR3 z x s y (y - r)‖ₑ :=
          lintegral_congr fun y => (lintegral_sub_left_eq_self _ y).symm
      _ = ∫⁻ r, ∫⁻ y, ‖planarR3 z x s y (y - r)‖ₑ :=
          lintegral_lintegral_swap (measurable_R3 z measurable_const measurable_const
            measurable_fst (measurable_fst.sub measurable_snd)).aemeasurable
      _ = ∫⁻ r, (‖planarU z (rel x s) 0‖ₑ * ENNReal.ofReal (1 / 3 * mass 0)) *
            ‖planarU z (rel 0 r) 0‖ₑ := by
          refine lintegral_congr fun r => ?_
          simp_rw [enorm_planarR3, rel_sub]
          rw [lintegral_const_mul _ (measurable_planarU 0 measurable_const
            (measurable_cen measurable_id' (measurable_id'.sub_const r))), lintegral_cen]
          ring
      _ = _ := by
          rw [lintegral_const_mul _ (measurable_planarU z
            (measurable_rel measurable_const measurable_id') measurable_const), lintegral_rel]
          ring
  simp_rw [h]
  rw [lintegral_mul_const _ (measurable_planarU z (measurable_rel measurable_const measurable_id')
    measurable_const), lintegral_rel]
  rfl

lemma lintegral_R3_right (z : ℕ) (y : ℂ) :
    ∫⁻ q : ℂ × ℂ × ℂ, ‖planarR3 z q.1 q.2.1 y q.2.2‖ₑ = total z := by
  rw [lintegral_triple (f := fun q => ‖planarR3 z q.1 q.2.1 y q.2.2‖ₑ)
    (measurable_R3 z measurable_fst (measurable_fst.comp measurable_snd) measurable_const
      (measurable_snd.comp measurable_snd))]
  have hm : Measurable fun p : (ℂ × ℂ) × ℂ => ‖planarR3 z p.1.1 (p.1.1 - p.1.2) y p.2‖ₑ :=
    measurable_R3 z (measurable_fst.comp measurable_fst)
      ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))
      measurable_const measurable_snd
  have h : ∀ r : ℂ, ∫⁻ x, ∫⁻ s', ‖planarR3 z x (x - r) y s'‖ₑ =
      ‖planarU z (rel 0 r) 0‖ₑ *
        (ENNReal.ofReal (3 / 2 * mass z) * ENNReal.ofReal (1 / 3 * mass 0)) := by
    intro r
    calc _ = ∫⁻ s', ∫⁻ x, ‖planarR3 z x (x - r) y s'‖ₑ :=
          lintegral_lintegral_swap (measurable_R3 z measurable_fst
            (measurable_fst.sub_const r) measurable_const measurable_snd).aemeasurable
      _ = ∫⁻ s', (‖planarU z (rel 0 r) 0‖ₑ * ENNReal.ofReal (1 / 3 * mass 0)) *
            ‖planarU z (rel y s') 0‖ₑ := by
          refine lintegral_congr fun s' => ?_
          simp_rw [enorm_planarR3, rel_sub]
          rw [lintegral_const_mul _ (measurable_planarU 0
            (measurable_cen measurable_id' (measurable_id'.sub_const r)) measurable_const),
            lintegral_cen']
          ring
      _ = _ := by
          rw [lintegral_const_mul _ (measurable_planarU z
            (measurable_rel measurable_const measurable_id') measurable_const), lintegral_rel]
          ring
  calc _ = ∫⁻ x, ∫⁻ r, ∫⁻ s', ‖planarR3 z x (x - r) y s'‖ₑ :=
        lintegral_congr fun x =>
          (lintegral_sub_left_eq_self (fun s => ∫⁻ s', ‖planarR3 z x s y s'‖ₑ) x).symm
    _ = ∫⁻ r, ∫⁻ x, ∫⁻ s', ‖planarR3 z x (x - r) y s'‖ₑ :=
        lintegral_lintegral_swap hm.lintegral_prod_right'.aemeasurable
    _ = _ := by
        simp_rw [h]
        rw [lintegral_mul_const _ (measurable_planarU z
          (measurable_rel measurable_const measurable_id') measurable_const), lintegral_rel]
        rfl

end Planar

/-- The kernels of the averaged projections grow at most polynomially with the level. -/
theorem planarR3_bound : ∃ (C : ℝ) (N : ℕ), ∀ z : ℕ,
    (∀ x, ∫⁻ q : ℂ × ℂ × ℂ, ‖planarR3 z x q.1 q.2.1 q.2.2‖ₑ ≤ ENNReal.ofReal (C * (z + 1) ^ N)) ∧
    (∀ y, ∫⁻ q : ℂ × ℂ × ℂ, ‖planarR3 z q.1 q.2.1 y q.2.2‖ₑ ≤ ENNReal.ofReal (C * (z + 1) ^ N)) := by
  obtain ⟨C, hC, h⟩ := Planar.mass_le
  refine ⟨3 / 4 * C ^ 2 * Planar.mass 0, 4, fun z => ?_⟩
  have h0 := Planar.mass_nonneg 0
  have hz0 := Planar.mass_nonneg z
  have key : Planar.total z ≤
      ENNReal.ofReal (3 / 4 * C ^ 2 * Planar.mass 0 * ((z : ℝ) + 1) ^ 4) := by
    unfold Planar.total
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : Planar.mass z ^ 2 ≤ (C * (z + 1) ^ 2) ^ 2 := by
      gcongr
      exact h z
    have h3 := mul_le_mul_of_nonneg_right h2 h0
    linarith
  exact ⟨fun x => (Planar.lintegral_R3_left z x).trans_le key,
    fun y => (Planar.lintegral_R3_right z y).trans_le key⟩

end LaughlinGap
