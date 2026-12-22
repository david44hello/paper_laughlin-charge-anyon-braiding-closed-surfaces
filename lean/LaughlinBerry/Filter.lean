-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Propagation

@[expose] public section

/-!
# Time averages of local operators

* `Local.filter`: a time average with rapidly decreasing weight keeps an operator local.
* `filter_compare`: two evolutions whose terms agree near `x` give nearly the same time averages at `x`.

For the first statement, the distance of the average to the closed algebra of a ball is at most the average
of the distances (`TimeFilter.infDist_integral_le`). For the second one, the difference of two evolutions is
bounded by the commutators with the difference of the Hamiltonians (`TimeFilter.norm_evolve_sub_le`), and
the terms outside the ball contribute little because the evolution is local.
-/

open MeasureTheory Set Complex

noncomputable section

namespace LaughlinBerry

namespace TimeFilter

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-! ### The evolution as a one-parameter group -/

omit [CompleteSpace F] in
theorem smul_eq (H : F →L[ℂ] F) (t : ℝ) : (I * t) • H = t • (I • H) := by
  rw [mul_comm, mul_smul]; rfl

theorem evolve_eq (H T : F →L[ℂ] F) (t : ℝ) : evolve H T t =
    NormedSpace.exp (t • (I • H)) * T * NormedSpace.exp (t • (-(I • H))) := by
  rw [evolve, neg_smul, smul_eq, smul_neg]

theorem exp_mul_exp_neg (X : F →L[ℂ] F) : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  let _ : NormedAlgebra ℚ (F →L[ℂ] F) := NormedAlgebra.restrictScalars ℚ ℂ (F →L[ℂ] F)
  rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl X)), add_neg_cancel,
    NormedSpace.exp_zero]

theorem exp_mem_unitary {H : F →L[ℂ] F} (hH : IsSelfAdjoint H) (t : ℝ) :
    NormedSpace.exp (t • (I • H)) ∈ unitary (F →L[ℂ] F) := by
  let _ : NormedAlgebra ℚ (F →L[ℂ] F) := NormedAlgebra.restrictScalars ℚ ℂ (F →L[ℂ] F)
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [← smul_eq, mul_comm, mul_smul, skewAdjoint.mem_iff]
  simp [star_smul, hH.star_eq]

theorem evolve_neg_left (H T : F →L[ℂ] F) (t : ℝ) : evolve (-H) T t = evolve H T (-t) := by
  rw [evolve_eq, evolve_eq]; simp

theorem evolve_zero (H T : F →L[ℂ] F) : evolve H T 0 = T := by
  rw [evolve_eq]; simp

theorem evolve_sub (H S T : F →L[ℂ] F) (t : ℝ) :
    evolve H (S - T) t = evolve H S t - evolve H T t := by
  rw [evolve_eq, evolve_eq, evolve_eq, mul_sub, sub_mul]

theorem norm_evolve {H : F →L[ℂ] F} (hH : IsSelfAdjoint H) (T : F →L[ℂ] F) (t : ℝ) :
    ‖evolve H T t‖ = ‖T‖ := by
  have h := exp_mem_unitary hH.neg t
  rw [smul_neg] at h
  rw [evolve_eq, CStarRing.norm_mul_mem_unitary _ h,
    CStarRing.norm_mem_unitary_mul _ (exp_mem_unitary hH t)]

theorem evolve_neg_evolve (H T : F →L[ℂ] F) (t : ℝ) : evolve H (evolve (-H) T t) t = T := by
  rw [evolve_eq H _ t, evolve_eq]
  have h := exp_mul_exp_neg (t • (I • H))
  simp only [smul_neg, neg_neg]
  calc _ = (NormedSpace.exp (t • (I • H)) * NormedSpace.exp (-(t • (I • H)))) * T *
        (NormedSpace.exp (t • (I • H)) * NormedSpace.exp (-(t • (I • H)))) := by
          simp only [mul_assoc]
    _ = T := by rw [h, one_mul, mul_one]

theorem continuous_evolve (H T : F →L[ℂ] F) : Continuous fun t : ℝ => evolve H T t := by
  have h : ∀ X : F →L[ℂ] F, Continuous fun t : ℝ => NormedSpace.exp (t • X) := fun X =>
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const (𝕂 := ℝ) X t).continuousAt
  simp only [evolve_eq]
  exact ((h _).mul continuous_const).mul (h _)

/-- The derivative of the evolution of an operator that depends on time. -/
theorem hasDerivAt_evolve (H : F →L[ℂ] F) (T : ℝ → F →L[ℂ] F) (T' : F →L[ℂ] F) (t : ℝ)
    (hT : HasDerivAt T T' t) :
    HasDerivAt (fun u => evolve H (T u) u) (evolve H (I • (H * T t - T t * H) + T') t) t := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (I • H) t
  have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-(I • H)) t
  have h3 := (h1.mul hT).mul h2
  simp only [evolve_eq]
  convert h3 using 1
  simp only [Pi.mul_apply, mul_add, add_mul, mul_sub, sub_mul, smul_sub, mul_assoc, smul_mul_assoc,
    mul_smul_comm, neg_mul, mul_neg]
  abel

/-- The derivative of the evolution of a fixed operator. -/
theorem hasDerivAt_evolve' (H T : F →L[ℂ] F) (t : ℝ) :
    HasDerivAt (fun u => evolve H T u) (I • (H * evolve H T t - evolve H T t * H)) t := by
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (I • H) t
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-(I • H)) t
  have h3 := (h1.mul_const T).mul h2
  simp only [evolve_eq]
  convert h3 using 1
  simp only [smul_sub, mul_assoc, smul_mul_assoc, mul_smul_comm, mul_neg]
  abel

/-! ### Comparison of two evolutions -/

/-- The comparison for positive times. -/
theorem norm_evolve_sub_le_of_nonneg {H H' : F →L[ℂ] F} (hH : IsSelfAdjoint H) (T : F →L[ℂ] F)
    {t c : ℝ} (ht : 0 ≤ t)
    (h : ∀ u ∈ Icc 0 t, ‖(H - H') * evolve H' T u - evolve H' T u * (H - H')‖ ≤ c) :
    ‖evolve H T t - evolve H' T t‖ ≤ c * t := by
  let g : ℝ → F →L[ℂ] F := fun u => evolve (-H) (evolve H' T u) u
  have hd : ∀ u, HasDerivAt g (evolve (-H) (I • ((-H) * evolve H' T u - evolve H' T u * (-H))
      + I • (H' * evolve H' T u - evolve H' T u * H')) u) u := fun u =>
    hasDerivAt_evolve (-H) (fun u => evolve H' T u) _ u (hasDerivAt_evolve' H' T u)
  have hb : ∀ u ∈ Ico 0 t, ‖evolve (-H) (I • ((-H) * evolve H' T u - evolve H' T u * (-H))
      + I • (H' * evolve H' T u - evolve H' T u * H')) u‖ ≤ c := by
    intro u hu
    refine le_trans (le_of_eq ?_) (h u ⟨hu.1, hu.2.le⟩)
    rw [norm_evolve hH.neg, ← smul_add, norm_smul, norm_I, one_mul, ← norm_neg]
    congr 1
    simp only [sub_mul, mul_sub, neg_mul, mul_neg]
    abel
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (a := 0) (b := t)
    (fun u _ => (hd u).hasDerivWithinAt) hb t (right_mem_Icc.2 ht)
  rw [sub_zero] at key
  refine le_trans (le_of_eq ?_) key
  have h0 : g 0 = T := by simp only [g, evolve_zero]
  rw [h0, ← norm_evolve hH (g t - T) t, evolve_sub, evolve_neg_evolve, norm_sub_rev]

/-- **Comparison of two evolutions.** The difference is bounded by the commutators with the difference of
the Hamiltonians. -/
theorem norm_evolve_sub_le {H H' : F →L[ℂ] F} (hH : IsSelfAdjoint H) (T : F →L[ℂ] F) {t c : ℝ}
    (h : ∀ u : ℝ, |u| ≤ |t| → ‖(H - H') * evolve H' T u - evolve H' T u * (H - H')‖ ≤ c) :
    ‖evolve H T t - evolve H' T t‖ ≤ c * |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at h ⊢
    exact norm_evolve_sub_le_of_nonneg hH T ht fun u hu => h u (by rw [abs_of_nonneg hu.1]; exact hu.2)
  · have h1 : ∀ K : F →L[ℂ] F, evolve K T t = evolve (-K) T (-t) := fun K => by
      rw [evolve_neg_left, neg_neg]
    rw [h1 H, h1 H', abs_of_nonpos ht]
    refine norm_evolve_sub_le_of_nonneg hH.neg T (by linarith) fun u hu => ?_
    have h2 := h (-u) (by rw [abs_neg, abs_of_nonneg hu.1, abs_of_nonpos ht]; exact hu.2)
    refine le_trans (le_of_eq ?_) h2
    rw [evolve_neg_left, ← norm_neg]
    congr 1
    simp only [sub_mul, mul_sub, neg_mul, mul_neg]
    abel

/-! ### The distance of an integral to a closed subspace -/

/-- The distance of an integral to a closed subspace is at most the integral of the distances. -/
theorem infDist_integral_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (S : Submodule ℂ E) (hS : IsClosed (S : Set E)) {f : ℝ → E} (hf : Integrable f) {g : ℝ → ℝ}
    (hg : Integrable g) (h : ∀ t, ∃ s ∈ S, ‖f t - s‖ ≤ g t) :
    Metric.infDist (∫ t, f t) (S : Set E) ≤ ∫ t, g t := by
  have : IsClosed (S : Set E) := hS
  have h1 : ∀ z : E, ‖S.mkQL z‖ = Metric.infDist z (S : Set E) := fun z =>
    QuotientAddGroup.norm_mk (S := S.toAddSubgroup) z
  rw [← h1, ← ContinuousLinearMap.integral_comp_comm _ hf]
  refine norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun t => ?_)
  obtain ⟨s, hs, hs'⟩ := h t
  rw [h1]
  exact (Metric.infDist_le_dist_of_mem hs).trans (by rwa [dist_eq_norm])

/-- A point of a closed set that is nearest up to a factor two. -/
theorem exists_near {E : Type} [NormedAddCommGroup E] {S : Set E} (hS : IsClosed S)
    (hne : S.Nonempty) (z : E) : ∃ s ∈ S, ‖z - s‖ ≤ 2 * Metric.infDist z S := by
  rcases (Metric.infDist_nonneg (x := z) (s := S)).eq_or_lt with h0 | h0
  · refine ⟨z, (hS.mem_iff_infDist_zero hne).2 h0.symm, ?_⟩
    rw [sub_self, norm_zero, ← h0, mul_zero]
  · obtain ⟨s, hs, hs'⟩ := (Metric.infDist_lt_iff hne).1
      (by linarith : Metric.infDist z S < 2 * Metric.infDist z S)
    exact ⟨s, hs, by rw [← dist_eq_norm]; exact hs'.le⟩

/-! ### Moments of the weight -/

/-- The weight `w` has the moments `M`. -/
def HasMoments (M : ℕ → ℝ) (w : ℝ → ℂ) : Prop :=
  ∀ m : ℕ, Integrable (fun t => |t| ^ m * ‖w t‖) ∧ ∫ t, |t| ^ m * ‖w t‖ ≤ M m

/-- The bound for the integral of `(1 + |t|) ^ k * ‖w t‖`. -/
def moment (M : ℕ → ℝ) (k : ℕ) : ℝ := 2 ^ k * (M 0 + M k)

theorem one_add_pow_le {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : (1 + a) ^ k ≤ 2 ^ k * (1 + a ^ k) := by
  rcases le_total 1 a with h | h
  · calc (1 + a) ^ k ≤ (2 * a) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = 2 ^ k * a ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (1 + a ^ k) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · calc (1 + a) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ ≤ 2 ^ k * (1 + a ^ k) := le_mul_of_one_le_right (by positivity) (by
          have : 0 ≤ a ^ k := by positivity
          linarith)

variable {M : ℕ → ℝ} {w : ℝ → ℂ}

theorem HasMoments.integrable (h : HasMoments M w) (hw : AEStronglyMeasurable w volume) :
    Integrable w := by
  have h0 := (h 0).1
  simp only [pow_zero, one_mul] at h0
  exact (integrable_norm_iff hw).1 h0

theorem HasMoments.integrable_pow (h : HasMoments M w) (hw : AEStronglyMeasurable w volume) (k : ℕ) :
    Integrable fun t => (1 + |t|) ^ k * ‖w t‖ := by
  have h1 : Integrable fun t => 2 ^ k * (|t| ^ 0 * ‖w t‖ + |t| ^ k * ‖w t‖) :=
    ((h 0).1.add (h k).1).const_mul _
  have h2 : Continuous fun t : ℝ => (1 + |t|) ^ k := by fun_prop
  refine h1.mono' (h2.aestronglyMeasurable.mul hw.norm) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc (1 + |t|) ^ k * ‖w t‖ ≤ 2 ^ k * (1 + |t| ^ k) * ‖w t‖ :=
        mul_le_mul_of_nonneg_right (one_add_pow_le (abs_nonneg t) k) (norm_nonneg _)
    _ = _ := by ring

theorem HasMoments.integral_pow_le (h : HasMoments M w) (hw : AEStronglyMeasurable w volume) (k : ℕ) :
    ∫ t, (1 + |t|) ^ k * ‖w t‖ ≤ moment M k := by
  have h1 : Integrable fun t => 2 ^ k * (|t| ^ 0 * ‖w t‖ + |t| ^ k * ‖w t‖) :=
    ((h 0).1.add (h k).1).const_mul _
  calc ∫ t, (1 + |t|) ^ k * ‖w t‖ ≤ ∫ t, 2 ^ k * (|t| ^ 0 * ‖w t‖ + |t| ^ k * ‖w t‖) := by
        refine integral_mono (h.integrable_pow hw k) h1 fun t => ?_
        calc (1 + |t|) ^ k * ‖w t‖ ≤ 2 ^ k * (1 + |t| ^ k) * ‖w t‖ :=
              mul_le_mul_of_nonneg_right (one_add_pow_le (abs_nonneg t) k) (norm_nonneg _)
          _ = _ := by ring
    _ = 2 ^ k * (∫ t, |t| ^ 0 * ‖w t‖) + 2 ^ k * ∫ t, |t| ^ k * ‖w t‖ := by
        rw [integral_const_mul, integral_add (h 0).1 (h k).1, mul_add]
    _ ≤ 2 ^ k * M 0 + 2 ^ k * M k :=
        add_le_add (mul_le_mul_of_nonneg_left (h 0).2 (by positivity))
          (mul_le_mul_of_nonneg_left (h k).2 (by positivity))
    _ = moment M k := by unfold moment; ring

theorem integrable_evolve {H : F →L[ℂ] F} (hH : IsSelfAdjoint H) (T : F →L[ℂ] F)
    (hw : Integrable w) : Integrable fun t : ℝ => w t • evolve H T t :=
  hw.smul_bdd ‖T‖ (continuous_evolve H T).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => (norm_evolve hH T t).le)

/-- The average of a function that grows at most polynomially. -/
theorem norm_integral_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (h : HasMoments M w)
    (hw : AEStronglyMeasurable w volume) {f : ℝ → E} {c : ℝ} (hc : 0 ≤ c) (k : ℕ)
    (hf : ∀ t, ‖f t‖ ≤ c * (1 + |t|) ^ k) : ‖∫ t, w t • f t‖ ≤ c * moment M k := by
  have h1 : ‖∫ t, w t • f t‖ ≤ ∫ t, c * ((1 + |t|) ^ k * ‖w t‖) := by
    refine norm_integral_le_of_norm_le ((h.integrable_pow hw k).const_mul c)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_smul]
    calc ‖w t‖ * ‖f t‖ ≤ ‖w t‖ * (c * (1 + |t|) ^ k) :=
          mul_le_mul_of_nonneg_left (hf t) (norm_nonneg _)
      _ = _ := by ring
  rw [integral_const_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (h.integral_pow_le hw k) hc)

/-! ### Constants that grow polynomially in time -/

/-- The growth in time carries over to the constants of the approximation. -/
theorem approxConst_growth (C : ℕ → ℝ) (q : ℕ → ℕ) {a : ℝ} (ha : 1 ≤ a) (m : ℕ) :
    Net.approxConst (fun m => C m * a ^ q m) m = Net.approxConst C m * a ^ q (m + 2) := by
  have : 0 ≤ a ^ q (m + 2) := by positivity
  simp only [Net.approxConst, abs_mul, abs_of_nonneg this]
  ring

/-- The growth in time carries over to the constants of the commutator. -/
theorem commConst_growth (C C' : ℕ → ℝ) (q : ℕ → ℕ) {a : ℝ} (ha : 1 ≤ a) (j : ℕ) :
    Net.commConst C (fun m => C' m * a ^ q m) j ≤ Net.commConst C C' j * a ^ (q 2 + q (j + 2)) := by
  have h1 := Net.approxConst_nonneg C
  have h2 := Net.approxConst_nonneg C'
  have h3 : a ^ q 2 ≤ a ^ (q 2 + q (j + 2)) := pow_le_pow_right₀ ha (by omega)
  have h4 : a ^ q (j + 2) ≤ a ^ (q 2 + q (j + 2)) := pow_le_pow_right₀ ha (by omega)
  have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (h1 j) (h2 0))
  have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (h1 0) (h2 j))
  have h7 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (h1 0) (h2 0))
  have h8 : (0 : ℝ) ≤ 3 ^ j * 3 := by positivity
  have h9 := mul_le_mul_of_nonneg_left (add_le_add h5 h6) h8
  simp only [Net.commConst, approxConst_growth C' q ha, Nat.zero_add]
  linarith

end TimeFilter

namespace Net

open TimeFilter

/-- **Time averages** with a weight that has all moments keep an operator local, with the same
strength. -/
theorem Local.filter (κ : ℝ) (C C' M : ℕ → ℝ) : ∃ C₁ : ℕ → ℝ, ∀ (F : Type)
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (N : Net κ F)
    (h : N.Λ → F →L[ℂ] F) (w : ℝ → ℂ) (x : N.Λ) (b : ℝ) (T : F →L[ℂ] F),
    (∀ m : ℕ, Integrable (fun t => |t| ^ m * ‖w t‖) ∧ ∫ t, |t| ^ m * ‖w t‖ ≤ M m) →
    AEStronglyMeasurable w volume →
    (∀ y, IsSelfAdjoint (h y)) → (∀ y, N.Local C y 1 (h y)) → 0 ≤ b → N.Local C' x b T →
      N.Local C₁ x b (timeAvg w (∑ y, h y) T) := by
  obtain ⟨C₂, q, hev⟩ := Local.evolve κ C C'
  refine ⟨fun m => (1 + 2 ^ m) * (2 * (approxConst C₂ m * moment M (q (m + 2))))
    + approxConst C' 0 * moment M 0, ?_⟩
  intro F _ _ _ N h w x b T hM hw hsa hloc hb hT
  have hM' : HasMoments M w := hM
  have hH : IsSelfAdjoint (∑ y, h y) := isSelfAdjoint_sum _ fun y _ => hsa y
  set H := ∑ y, h y with hHdef
  have hint := integrable_evolve hH T (hM'.integrable hw)
  -- the distance of the average to the algebra of a ball
  have hdist : ∀ n m : ℕ, Metric.infDist (timeAvg w H T) (N.A (N.ball x n) : Set (F →L[ℂ] F))
      ≤ approxConst C₂ m * moment M (q (m + 2)) * b / (1 + n) ^ m := by
    intro n m
    set c := approxConst C₂ m * b / (1 + (n : ℝ)) ^ m with hc
    have hc0 : 0 ≤ c := by have := approxConst_nonneg C₂ m; positivity
    have h1 : Metric.infDist (∫ t, w t • LaughlinBerry.evolve H T t)
        (N.A (N.ball x n) : Set (F →L[ℂ] F)) ≤ ∫ t, c * ((1 + |t|) ^ q (m + 2) * ‖w t‖) := by
      refine infDist_integral_le (Subalgebra.toSubmodule (N.A (N.ball x n)).toSubalgebra)
        (N.closed _) hint ((hM'.integrable_pow hw _).const_mul c) fun t => ?_
      obtain ⟨S, hS1, hS2⟩ := (hev F N h x b T t hsa hloc hb hT).exists_approx hb
      refine ⟨w t • S n, (N.A (N.ball x n)).smul_mem (hS1 n) _, ?_⟩
      have h2 := hS2 n m
      rw [approxConst_growth C₂ q (by have := abs_nonneg t; linarith)] at h2
      rw [← smul_sub, norm_smul]
      calc _ ≤ ‖w t‖ * _ := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = _ := by rw [hc]; ring
    rw [integral_const_mul] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left (hM'.integral_pow_le hw _) hc0).trans_eq ?_)
    rw [hc]; ring
  have hnear := fun n : ℕ => exists_near (N.closed (N.ball x n)) ⟨0, zero_mem _⟩ (timeAvg w H T)
  choose S hS1 hS2 using hnear
  refine Local.of_approx S hS1 (fun n m => ?_) ?_
  · refine (hS2 n).trans ((mul_le_mul_of_nonneg_left (hdist n m) zero_le_two).trans_eq ?_)
    ring
  · have h0 : 0 ≤ approxConst C' 0 * b := mul_nonneg (approxConst_nonneg C' 0) hb
    refine (norm_integral_le hM' hw h0 0 fun t => ?_).trans_eq (by ring)
    rw [norm_evolve hH, pow_zero, mul_one]
    exact hT.norm_le' hb

/-- **Remote changes.** If the terms of two Hamiltonians differ by at most `ε` in the ball of radius `ρ`
around `x`, and so do the operators `T` and `T'`, then the time averages at `x` differ by a small
amount. -/
theorem filter_compare (κ : ℝ) (C C' M : ℕ → ℝ) (m : ℕ) : ∃ C₁ : ℝ, ∀ (F : Type)
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (N : Net κ F)
    (h h' : N.Λ → F →L[ℂ] F) (w : ℝ → ℂ) (x : N.Λ) (T T' : F →L[ℂ] F) (ρ ε : ℝ),
    (∀ m : ℕ, Integrable (fun t => |t| ^ m * ‖w t‖) ∧ ∫ t, |t| ^ m * ‖w t‖ ≤ M m) →
    AEStronglyMeasurable w volume →
    (∀ y, IsSelfAdjoint (h y)) → (∀ y, N.Local C y 1 (h y)) →
    (∀ y, IsSelfAdjoint (h' y)) → (∀ y, N.Local C y 1 (h' y)) →
    N.Local C' x 1 T → N.Local C' x 1 T' → 0 ≤ ρ → 0 ≤ ε →
    (∀ y, N.d x y ≤ ρ → ‖h y - h' y‖ ≤ ε) → ‖T - T'‖ ≤ ε →
      ‖timeAvg w (∑ y, h y) T - timeAvg w (∑ y, h' y) T'‖ ≤ C₁ * ((1 + ρ) ^ 2 * ε + 1 / (1 + ρ) ^ m) := by
  obtain ⟨C₂, q, hev⟩ := Local.evolve κ C C'
  obtain ⟨S₀, hS₀⟩ := sum_le κ
  set B := approxConst C' 0 with hB
  set G := commConst C C₂ (m + 4) with hG
  set Q := q 2 + q (m + 4 + 2) with hQ
  refine ⟨(1 + 2 * κ * B + 2 * G * S₀) * moment M (Q + 1), ?_⟩
  intro F _ _ _ N h h' w x T T' ρ ε hM hw hsa hloc hsa' hloc' _ hT' hρ hε hnear hTT'
  have hM' : HasMoments M w := hM
  have hH : IsSelfAdjoint (∑ y, h y) := isSelfAdjoint_sum _ fun y _ => hsa y
  have hH' : IsSelfAdjoint (∑ y, h' y) := isSelfAdjoint_sum _ fun y _ => hsa' y
  have hκ : 0 ≤ κ := by
    have := (Nat.cast_nonneg _).trans (N.growth x 0 le_rfl)
    simpa using this
  have hB0 : 0 ≤ B := approxConst_nonneg C' 0
  have hG0 : 0 ≤ G := commConst_nonneg C C₂ _
  have hd := N.d_nonneg x
  have hS0 : 0 ≤ S₀ := (Finset.sum_nonneg fun y _ => by
    have := hd y; positivity).trans (hS₀ F N x)
  set δ := (1 + ρ) ^ 2 * ε + 1 / (1 + ρ) ^ m with hδ
  have hδ1 : (1 + ρ) ^ 2 * ε ≤ δ := by
    have : 0 ≤ 1 / (1 + ρ) ^ m := by positivity
    linarith
  have hδ2 : 1 / (1 + ρ) ^ m ≤ δ := by
    have : 0 ≤ (1 + ρ) ^ 2 * ε := by positivity
    linarith
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ1
  have hεδ : ε ≤ δ := le_trans (le_mul_of_one_le_left hε (one_le_pow₀ (by linarith))) hδ1
  -- the commutator of one term with the evolved operator
  have hterm : ∀ (u : ℝ) (y : N.Λ),
      ‖(h y - h' y) * LaughlinBerry.evolve (∑ y, h' y) T' u
        - LaughlinBerry.evolve (∑ y, h' y) T' u * (h y - h' y)‖
      ≤ (if N.d x y ≤ ρ then 2 * B * ε else 0)
        + 2 * G * (1 + |u|) ^ Q * (1 / (1 + ρ) ^ m) * (1 / (1 + N.d x y) ^ 4) := by
    intro u y
    set E := LaughlinBerry.evolve (∑ y, h' y) T' u with hE
    have hu : 1 ≤ 1 + |u| := by have := abs_nonneg u; linarith
    have hdy := hd y
    have hr : 0 ≤ 2 * G * (1 + |u|) ^ Q * (1 / (1 + ρ) ^ m) * (1 / (1 + N.d x y) ^ 4) := by positivity
    split_ifs with hy
    · have h1 : ‖E‖ ≤ B := by
        rw [hE, norm_evolve hH']
        simpa using hT'.norm_le' zero_le_one
      have h2 := norm_mul_le_of_le (hnear y hy) h1
      have h3 := norm_mul_le_of_le h1 (hnear y hy)
      have h4 := norm_sub_le_of_le h2 h3
      linarith
    · have hy' : ρ < N.d x y := not_le.1 hy
      have hEloc := hev F N h' x 1 T' u hsa' hloc' zero_le_one hT'
      have hcomm : ∀ k : F →L[ℂ] F, N.Local C y 1 k → ‖k * E - E * k‖
          ≤ G * (1 + |u|) ^ Q * (1 / (1 + ρ) ^ m) * (1 / (1 + N.d x y) ^ 4) := by
        intro k hk
        have h1 := Local.norm_comm_le zero_le_one zero_le_one hk hEloc (m + 4)
        rw [N.d_comm y x, one_mul] at h1
        have h2 := commConst_growth C C₂ q hu (m + 4)
        have h3 : 1 / (1 + N.d x y) ^ (m + 4) ≤ 1 / (1 + ρ) ^ m * (1 / (1 + N.d x y) ^ 4) := by
          rw [pow_add, one_div_mul_one_div]
          refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) m)
            (by positivity)
        calc _ ≤ _ := h1
          _ ≤ G * (1 + |u|) ^ Q * (1 / (1 + ρ) ^ m * (1 / (1 + N.d x y) ^ 4)) :=
              mul_le_mul h2 h3 (by positivity) (by positivity)
          _ = _ := by ring
      have h1 : (h y - h' y) * E - E * (h y - h' y)
          = (h y * E - E * h y) - (h' y * E - E * h' y) := by noncomm_ring
      rw [h1]
      exact (norm_sub_le_of_le (hcomm _ (hloc y)) (hcomm _ (hloc' y))).trans_eq (by ring)
  -- the sum of the commutators
  have hsum : ∀ u : ℝ, ‖((∑ y, h y) - ∑ y, h' y) * LaughlinBerry.evolve (∑ y, h' y) T' u
        - LaughlinBerry.evolve (∑ y, h' y) T' u * ((∑ y, h y) - ∑ y, h' y)‖
      ≤ (2 * κ * B + 2 * G * S₀) * δ * (1 + |u|) ^ Q := by
    intro u
    have hu : 1 ≤ (1 + |u|) ^ Q := one_le_pow₀ (by have := abs_nonneg u; linarith)
    rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ fun y _ => hterm u y).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h1 : ((Finset.univ.filter fun y => N.d x y ≤ ρ).card : ℝ) * (2 * B * ε)
        ≤ 2 * κ * B * δ * (1 + |u|) ^ Q := by
      calc _ ≤ κ * (1 + ρ) ^ 2 * (2 * B * ε) :=
            mul_le_mul_of_nonneg_right (N.growth x ρ hρ) (by positivity)
        _ = 2 * κ * B * ((1 + ρ) ^ 2 * ε) := by ring
        _ ≤ 2 * κ * B * δ := mul_le_mul_of_nonneg_left hδ1 (by positivity)
        _ ≤ 2 * κ * B * δ * (1 + |u|) ^ Q := le_mul_of_one_le_right (by positivity) hu
    have h2 : 2 * G * (1 + |u|) ^ Q * (1 / (1 + ρ) ^ m) * ∑ y, 1 / (1 + N.d x y) ^ 4
        ≤ 2 * G * (1 + |u|) ^ Q * δ * S₀ := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hδ2 (by positivity)) (hS₀ F N x)
        (Finset.sum_nonneg fun y _ => ?_) (by positivity)
      have := hd y; positivity
    linarith
  -- the difference of the evolutions
  have hdiff : ∀ t : ℝ, ‖LaughlinBerry.evolve (∑ y, h y) T t - LaughlinBerry.evolve (∑ y, h' y) T' t‖
      ≤ (1 + 2 * κ * B + 2 * G * S₀) * δ * (1 + |t|) ^ (Q + 1) := by
    intro t
    have ht0 := abs_nonneg t
    have h1 : ‖LaughlinBerry.evolve (∑ y, h y) T t - LaughlinBerry.evolve (∑ y, h y) T' t‖ ≤ δ := by
      rw [← evolve_sub, norm_evolve hH]
      exact hTT'.trans hεδ
    have h2 : ‖LaughlinBerry.evolve (∑ y, h y) T' t - LaughlinBerry.evolve (∑ y, h' y) T' t‖
        ≤ (2 * κ * B + 2 * G * S₀) * δ * (1 + |t|) ^ Q * |t| := by
      refine norm_evolve_sub_le hH T' fun u hu => (hsum u).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) Q)
        (by positivity)
    have h3 : (2 * κ * B + 2 * G * S₀) * δ * (1 + |t|) ^ Q * |t|
        ≤ (2 * κ * B + 2 * G * S₀) * δ * (1 + |t|) ^ (Q + 1) := by
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : δ ≤ δ * (1 + |t|) ^ (Q + 1) :=
      le_mul_of_one_le_right hδ0 (one_le_pow₀ (by linarith))
    have h5 := norm_add_le_of_le h1 h2
    rw [sub_add_sub_cancel] at h5
    linarith
  have hw' := hM'.integrable hw
  rw [timeAvg, timeAvg, ← integral_sub (integrable_evolve hH T hw') (integrable_evolve hH' T' hw')]
  simp only [← smul_sub]
  exact (norm_integral_le hM' hw (by positivity) (Q + 1) hdiff).trans_eq (by ring)

end Net

end LaughlinBerry
