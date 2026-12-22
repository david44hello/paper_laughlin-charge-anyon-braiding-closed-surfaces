-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Net

@[expose] public section

/-!
# Propagation of local operators

The evolution for a sum of local terms keeps an operator local, with constants that grow polynomially in
time.
-/

open MeasureTheory Set Complex

noncomputable section

namespace LaughlinBerry

namespace Propagation

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-! ### The evolution as a one-parameter group -/

omit [CompleteSpace F] in
theorem smul_eq (H : F →L[ℂ] F) (t : ℝ) : (I * t) • H = t • (I • H) := by
  rw [mul_comm, mul_smul]; rfl

omit [CompleteSpace F] in
theorem neg_smul_eq (H : F →L[ℂ] F) (t : ℝ) : (-(I * t)) • H = t • (-(I • H)) := by
  rw [neg_smul, smul_eq, smul_neg]

theorem evolve_eq (H T : F →L[ℂ] F) (t : ℝ) : evolve H T t =
    NormedSpace.exp (t • (I • H)) * T * NormedSpace.exp (t • (-(I • H))) := by
  rw [evolve, smul_eq, neg_smul_eq]

theorem exp_mul_exp_neg (X : F →L[ℂ] F) : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  let _ : NormedAlgebra ℚ (F →L[ℂ] F) := NormedAlgebra.restrictScalars ℚ ℂ (F →L[ℂ] F)
  rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl X)), add_neg_cancel,
    NormedSpace.exp_zero]

theorem exp_neg_mul_exp (X : F →L[ℂ] F) : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  simpa using exp_mul_exp_neg (-X)

theorem exp_mem_unitary {H : F →L[ℂ] F} (hH : IsSelfAdjoint H) (t : ℝ) :
    NormedSpace.exp (t • (I • H)) ∈ unitary (F →L[ℂ] F) := by
  let _ : NormedAlgebra ℚ (F →L[ℂ] F) := NormedAlgebra.restrictScalars ℚ ℂ (F →L[ℂ] F)
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [← smul_eq, mul_comm, mul_smul, skewAdjoint.mem_iff]
  simp [star_smul, hH.star_eq]

theorem exp_neg_mem_unitary {H : F →L[ℂ] F} (hH : IsSelfAdjoint H) (t : ℝ) :
    NormedSpace.exp (t • (-(I • H))) ∈ unitary (F →L[ℂ] F) := by
  have := exp_mem_unitary hH.neg t
  rwa [smul_neg] at this

theorem evolve_neg_left (H T : F →L[ℂ] F) (t : ℝ) : evolve (-H) T t = evolve H T (-t) := by
  rw [evolve_eq, evolve_eq]; simp

theorem evolve_zero (H T : F →L[ℂ] F) : evolve H T 0 = T := by
  rw [evolve_eq]; simp

theorem evolve_mul (H S T : F →L[ℂ] F) (t : ℝ) :
    evolve H (S * T) t = evolve H S t * evolve H T t := by
  rw [evolve_eq, evolve_eq, evolve_eq]
  have h := exp_neg_mul_exp (t • (I • H))
  rw [← smul_neg] at h
  calc _ = NormedSpace.exp (t • (I • H)) * S * 1 * T * NormedSpace.exp (t • (-(I • H))) := by
        rw [mul_one]; simp only [mul_assoc]
    _ = _ := by rw [← h]; simp only [mul_assoc]

theorem evolve_sub (H S T : F →L[ℂ] F) (t : ℝ) :
    evolve H (S - T) t = evolve H S t - evolve H T t := by
  rw [evolve_eq, evolve_eq, evolve_eq, mul_sub, sub_mul]

theorem evolve_add (H S T : F →L[ℂ] F) (t : ℝ) :
    evolve H (S + T) t = evolve H S t + evolve H T t := by
  rw [evolve_eq, evolve_eq, evolve_eq, mul_add, add_mul]

theorem evolve_sum {ι : Type} (H : F →L[ℂ] F) (s : Finset ι) (T : ι → F →L[ℂ] F) (t : ℝ) :
    evolve H (∑ i ∈ s, T i) t = ∑ i ∈ s, evolve H (T i) t := by
  simp only [evolve_eq, Finset.mul_sum, Finset.sum_mul]

theorem evolve_comm (H S T : F →L[ℂ] F) (t : ℝ) :
    evolve H (S * T - T * S) t = evolve H S t * evolve H T t - evolve H T t * evolve H S t := by
  rw [evolve_sub, evolve_mul, evolve_mul]

theorem evolve_evolve_neg (H T : F →L[ℂ] F) (t : ℝ) : evolve H (evolve H T (-t)) t = T := by
  rw [evolve_eq H _ t, evolve_eq]
  have h := exp_mul_exp_neg (t • (I • H))
  simp only [neg_smul, smul_neg, neg_neg]
  calc _ = (NormedSpace.exp (t • (I • H)) * NormedSpace.exp (-(t • (I • H)))) * T *
        (NormedSpace.exp (t • (I • H)) * NormedSpace.exp (-(t • (I • H)))) := by
          simp only [mul_assoc]
    _ = T := by rw [h, one_mul, mul_one]

theorem norm_evolve {H : F →L[ℂ] F} (hH : IsSelfAdjoint H) (T : F →L[ℂ] F) (t : ℝ) :
    ‖evolve H T t‖ = ‖T‖ := by
  rw [evolve_eq, CStarRing.norm_mul_mem_unitary _ (exp_neg_mem_unitary hH t),
    CStarRing.norm_mem_unitary_mul _ (exp_mem_unitary hH t)]

theorem evolve_of_commute {H T : F →L[ℂ] F} (h : H * T = T * H) (t : ℝ) : evolve H T t = T := by
  let _ : NormedAlgebra ℚ (F →L[ℂ] F) := NormedAlgebra.restrictScalars ℚ ℂ (F →L[ℂ] F)
  have h1 : Commute T (t • (I • H)) := by
    have h0 : Commute T H := h.symm
    exact (h0.smul_right I).smul_right t
  rw [evolve_eq, ← h1.exp_right.eq, mul_assoc, smul_neg, exp_mul_exp_neg, mul_one]

/-- The evolution stays in a closed algebra that contains the Hamiltonian and the operator. -/
theorem evolve_mem {S : StarSubalgebra ℂ (F →L[ℂ] F)} (hS : IsClosed (S : Set (F →L[ℂ] F)))
    {H T : F →L[ℂ] F} (hH : H ∈ S) (hT : T ∈ S) (t : ℝ) : evolve H T t ∈ S := by
  have key : ∀ X ∈ S, NormedSpace.exp X ∈ S := by
    intro X hX
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X
    exact hS.mem_of_tendsto h (Filter.Eventually.of_forall fun s =>
      sum_mem fun n _ => S.smul_mem (pow_mem hX n) _)
  exact mul_mem (mul_mem (key _ (S.smul_mem hH _)) hT) (key _ (S.smul_mem hH _))

/-- The derivative of the evolution. -/
theorem hasDerivAt_evolve (H : F →L[ℂ] F) (T : ℝ → F →L[ℂ] F) (T' : F →L[ℂ] F) (t : ℝ)
    (hT : HasDerivAt T T' t) :
    HasDerivAt (fun u => evolve H (T u) u)
      (evolve H (I • (H * T t - T t * H) + T') t) t := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (I • H) t
  have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-(I • H)) t
  have h3 := (h1.mul hT).mul h2
  simp only [evolve_eq]
  convert h3 using 1
  simp only [Pi.mul_apply, mul_add, add_mul, mul_sub, sub_mul, smul_sub, mul_assoc, smul_mul_assoc, mul_smul_comm,
    neg_mul, mul_neg]
  abel

theorem evolve_smul (H T : F →L[ℂ] F) (c : ℂ) (t : ℝ) : evolve H (c • T) t = c • evolve H T t := by
  rw [evolve_eq, evolve_eq, mul_smul_comm, smul_mul_assoc]

/-! ### Comparison of two evolutions -/

/-- **Comparison of two evolutions.** The difference is bounded by the integral of the commutators with
the difference of the Hamiltonians. -/
theorem duhamel {H H' : F →L[ℂ] F} (hH : IsSelfAdjoint H) (T : F →L[ℂ] F)
    {t c : ℝ} (k : ℕ) (ht : 0 ≤ t)
    (h : ∀ u ∈ Icc 0 t, ‖(H - H') * evolve H' T u - evolve H' T u * (H - H')‖ ≤ c * u ^ k) :
    ‖evolve H T t - evolve H' T t‖ ≤ c * t ^ (k + 1) / (k + 1) := by
  set f : ℝ → F →L[ℂ] F := fun u => evolve (-H) (evolve H' T u) u with hf
  set f' : ℝ → F →L[ℂ] F := fun u => evolve (-H)
    (I • ((-H) * evolve H' T u - evolve H' T u * (-H)) + evolve H' (I • (H' * T - T * H') + 0) u) u
    with hf'
  have hd : ∀ u, HasDerivAt f (f' u) u := fun u =>
    hasDerivAt_evolve (-H) (fun u => evolve H' T u) _ u
      (hasDerivAt_evolve H' (fun _ => T) 0 u (hasDerivAt_const u T))
  have hb : ∀ u ∈ Ico 0 t, ‖f' u‖ ≤ c * u ^ k := by
    intro u hu
    refine le_trans (le_of_eq ?_) (h u ⟨hu.1, hu.2.le⟩)
    rw [hf']
    simp only
    rw [norm_evolve hH.neg, add_zero, evolve_smul, evolve_comm, evolve_of_commute (T := H') rfl,
      ← smul_add, norm_smul, norm_I, one_mul, ← norm_neg]
    congr 1
    simp only [mul_sub, sub_mul, neg_mul, mul_neg]
    abel
  have hB : ∀ u : ℝ, HasDerivAt (fun u : ℝ => c * u ^ (k + 1) / (k + 1)) (c * u ^ k) u := by
    intro u
    have h1 := ((hasDerivAt_pow (k + 1) u).const_mul c).div_const ((k : ℝ) + 1)
    convert h1 using 1
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun u => f u - T) (f' := f')
    (a := 0) (b := t) (B := fun u : ℝ => c * u ^ (k + 1) / (k + 1)) (B' := fun u => c * u ^ k)
    (fun u _ => ((hd u).sub_const T).continuousAt.continuousWithinAt)
    (fun u _ => ((hd u).sub_const T).hasDerivWithinAt)
    (by simp [hf, evolve_zero]) hB hb (right_mem_Icc.2 ht)
  refine le_trans (le_of_eq ?_) key
  rw [← norm_evolve hH (f t - T) t, evolve_sub, hf]
  simp only
  rw [evolve_neg_left, evolve_evolve_neg, norm_sub_rev]

/-- The commutator of an evolved operator with an operator `B` is controlled by the part of the
Hamiltonian that does not commute with the operator. -/
theorem comm_step {H H₂ A B : F →L[ℂ] F} (hH : IsSelfAdjoint H) (hH₂ : IsSelfAdjoint H₂)
    (hA : H₂ * A = A * H₂) (hAB : A * B = B * A) {t c : ℝ} (k : ℕ) (ht : 0 ≤ t)
    (h : ∀ u ∈ Icc 0 t, ‖evolve H (H - H₂) u * B - B * evolve H (H - H₂) u‖ ≤ c * u ^ k) :
    ‖evolve H A t * B - B * evolve H A t‖ ≤ 2 * ‖A‖ * (c * t ^ (k + 1) / (k + 1)) := by
  have conj : ∀ (X : F →L[ℂ] F) (u : ℝ), ‖evolve H X u * B - B * evolve H X u‖ =
      ‖X * evolve (-H) B u - evolve (-H) B u * X‖ := by
    intro X u
    rw [← norm_evolve hH (X * evolve (-H) B u - evolve (-H) B u * X) u, evolve_comm,
      evolve_neg_left, evolve_evolve_neg]
  have h1 := duhamel (H := -H₂) (H' := -H) hH₂.neg B k ht (c := c) (by
    intro u hu
    have h2 := h u hu
    rw [conj] at h2
    rwa [show -H₂ - -H = H - H₂ by abel])
  have h3 : A * evolve (-H₂) B t - evolve (-H₂) B t * A = 0 := by
    have h4 : evolve (-H₂) A t = A := evolve_of_commute (by rw [neg_mul, mul_neg, hA]) t
    have h5 := evolve_comm (-H₂) A B t
    rw [h4, hAB, sub_self] at h5
    rw [← h5, evolve_eq]; simp
  rw [conj]
  set D := evolve (-H₂) B t - evolve (-H) B t with hD
  have h6 : A * evolve (-H) B t - evolve (-H) B t * A = D * A - A * D := by
    rw [hD, sub_mul, mul_sub]
    rw [sub_eq_zero] at h3
    rw [h3]
    abel
  rw [h6]
  calc ‖D * A - A * D‖ ≤ ‖D * A‖ + ‖A * D‖ := norm_sub_le _ _
    _ ≤ ‖D‖ * ‖A‖ + ‖A‖ * ‖D‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖A‖ * ‖D‖ := by ring
    _ ≤ _ := by gcongr

/-! ### Locality by approximation -/

variable {κ : ℝ}

/-- The sum of `1 / (1 + n) ^ 2`. -/
def zetaTwo : ℝ := ∑' n : ℕ, 1 / (1 + (n : ℝ)) ^ 2

theorem summable_two : Summable fun n : ℕ => 1 / (1 + (n : ℝ)) ^ 2 := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (one_lt_two))
  refine h.congr fun n => ?_
  push_cast
  rw [add_comm]

theorem zetaTwo_nonneg : 0 ≤ zetaTwo := tsum_nonneg fun n => by positivity

theorem d_nonneg (N : Net κ F) (x y : N.Λ) : 0 ≤ N.d x y := by
  have h := N.d_tri x y x
  rw [N.d_self, N.d_comm y x] at h
  linarith

theorem one_le_kappa (N : Net κ F) (x : N.Λ) : 1 ≤ κ := by
  have h := N.growth x 0 le_rfl
  have h1 : 1 ≤ (Finset.univ.filter fun y => N.d x y ≤ 0).card :=
    Finset.card_pos.2 ⟨x, by simp [N.d_self]⟩
  have h2 : (1 : ℝ) ≤ ((Finset.univ.filter fun y => N.d x y ≤ 0).card : ℝ) := by exact_mod_cast h1
  linarith

/-- The constants of a local operator are nonnegative. -/
theorem const_nonneg {N : Net κ F} {C : ℕ → ℝ} {x : N.Λ} {b : ℝ} {T : F →L[ℂ] F}
    (h : N.Local C x b T) (m : ℕ) : 0 ≤ C m * b := by
  obtain ⟨t, -, h2, -⟩ := h
  simpa using (norm_nonneg _).trans (h2 0 m)

/-- A local operator is approximated by operators in balls, faster than any power of the radius. -/
theorem approx {N : Net κ F} {C : ℕ → ℝ} {x : N.Λ} {b : ℝ} {T : F →L[ℂ] F}
    (h : N.Local C x b T) (r : ℕ) : ∃ S ∈ N.A (N.ball x r),
      ∀ m : ℕ, ‖T - S‖ ≤ zetaTwo * (C (m + 2) * b) / (1 + r) ^ m := by
  obtain ⟨t, h1, h2, h3⟩ := id h
  refine ⟨∑ n ∈ Finset.range (r + 1), t n, sum_mem fun n hn => ?_, fun m => ?_⟩
  · refine N.mono _ _ (fun y hy => ?_) (h1 n)
    have : (n : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    exact le_trans hy this
  · have h4 : HasSum (fun n => t (n + (r + 1))) (T - ∑ n ∈ Finset.range (r + 1), t n) :=
      (hasSum_nat_add_iff' (r + 1)).2 h3
    have h5 : HasSum (fun n : ℕ => C (m + 2) * b / (1 + r) ^ m * (1 / (1 + (n : ℝ)) ^ 2))
        (C (m + 2) * b / (1 + r) ^ m * zetaTwo) := summable_two.hasSum.mul_left _
    have h6 := h4.norm_le_of_bounded h5 (fun n => by
      refine (h2 _ (m + 2)).trans ?_
      rw [pow_add, div_mul_div_comm, mul_one]
      have hc := const_nonneg h (m + 2)
      push_cast
      gcongr
      · linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      · linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    refine h6.trans (le_of_eq ?_)
    ring

theorem norm_le {N : Net κ F} {C : ℕ → ℝ} {x : N.Λ} {b : ℝ} {T : F →L[ℂ] F}
    (h : N.Local C x b T) : ‖T‖ ≤ zetaTwo * (C 2 * b) := by
  obtain ⟨t, h1, h2, h3⟩ := id h
  have h5 : HasSum (fun n : ℕ => C 2 * b * (1 / (1 + (n : ℝ)) ^ 2)) (C 2 * b * zetaTwo) :=
    summable_two.hasSum.mul_left _
  have h6 := h3.norm_le_of_bounded h5 (fun n => by
    refine (h2 _ 2).trans (le_of_eq ?_)
    ring)
  linarith

/-- An operator that is approximated in balls, for each power of the radius separately, is local. -/
theorem local_of_approx {N : Net κ F} {K : ℕ → ℝ} {E : ℝ} {x : N.Λ} {b : ℝ} {T : F →L[ℂ] F}
    (hb : 0 ≤ b) (hK : ∀ m, 0 ≤ K m) (hE : 0 ≤ E) (hT : ‖T‖ ≤ E * b)
    (h : ∀ m r : ℕ, ∃ S ∈ N.A (N.ball x r), ‖T - S‖ ≤ K m * b / (1 + r) ^ m) :
    N.Local (fun m => E + 2 * (1 + 2 ^ m) * K m) x b T := by
  have h1 : ∀ r : ℕ, ∃ S ∈ N.A (N.ball x r), ∀ m : ℕ, ‖T - S‖ ≤ 2 * K m * b / (1 + r) ^ m := by
    intro r
    have hne : (N.A (N.ball x r) : Set (F →L[ℂ] F)).Nonempty := ⟨0, zero_mem _⟩
    have hinf : ∀ m : ℕ, Metric.infDist T (N.A (N.ball x r) : Set (F →L[ℂ] F)) ≤
        K m * b / (1 + r) ^ m := by
      intro m
      obtain ⟨S, hS, hS'⟩ := h m r
      refine (Metric.infDist_le_dist_of_mem hS).trans ?_
      rwa [dist_eq_norm]
    rcases (Metric.infDist_nonneg (x := T)
      (s := (N.A (N.ball x r) : Set (F →L[ℂ] F)))).eq_or_lt with h0 | h0
    · refine ⟨T, ((N.closed _).mem_iff_infDist_zero hne).2 h0.symm, fun m => ?_⟩
      rw [sub_self, norm_zero]
      have := hK m
      positivity
    · obtain ⟨S, hS, hS'⟩ := (Metric.infDist_lt_iff hne).1 (lt_two_mul_self h0)
      refine ⟨S, hS, fun m => ?_⟩
      rw [← dist_eq_norm]
      refine hS'.le.trans ?_
      have := hinf m
      calc _ ≤ 2 * (K m * b / (1 + r) ^ m) := by linarith
        _ = _ := by ring
  choose S hS hS' using h1
  let t : ℕ → F →L[ℂ] F := fun r => Nat.casesOn r (S 0) (fun r => S (r + 1) - S r)
  have hsum : ∀ n, ∑ i ∈ Finset.range (n + 1), t i = S n := by
    intro n
    induction n with
    | zero => simp [t]
    | succ n ih => rw [Finset.sum_range_succ, ih]; simp [t]
  have hnorm : ∀ r m : ℕ, ‖t r‖ ≤ (E + 2 * (1 + 2 ^ m) * K m) * b / (1 + r) ^ m := by
    intro r m
    have hKm := hK m
    cases r with
    | zero =>
      have h2 := hS' 0 m
      simp only [Nat.cast_zero, add_zero, one_pow, div_one] at h2 ⊢
      have h3 : ‖t 0‖ ≤ ‖T‖ + ‖T - S 0‖ := by
        have : t 0 = T - (T - S 0) := by simp [t]
        rw [this]; exact norm_sub_le _ _
      have h4 : (0 : ℝ) ≤ 2 ^ m * (K m * b) := by positivity
      nlinarith
    | succ r =>
      have h2 := hS' (r + 1) m
      have h2' := hS' r m
      have h3 : ‖t (r + 1)‖ ≤ ‖T - S r‖ + ‖T - S (r + 1)‖ := by
        have : t (r + 1) = (T - S r) - (T - S (r + 1)) := by simp [t]
        rw [this]; exact norm_sub_le _ _
      have h5 : 2 * K m * b / (1 + r) ^ m ≤ 2 ^ m * (2 * K m * b) / (1 + ((r + 1 : ℕ) : ℝ)) ^ m := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (1 + ((r + 1 : ℕ) : ℝ)) ^ m ≤ 2 ^ m * (1 + (r : ℝ)) ^ m := by
          rw [← mul_pow]
          push_cast
          gcongr
          linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
        calc _ ≤ 2 * K m * b * (2 ^ m * (1 + (r : ℝ)) ^ m) := by gcongr
          _ = _ := by ring
      have h6 : 0 ≤ E * b / (1 + ((r + 1 : ℕ) : ℝ)) ^ m := by positivity
      calc ‖t (r + 1)‖ ≤ 2 ^ m * (2 * K m * b) / (1 + ((r + 1 : ℕ) : ℝ)) ^ m +
            2 * K m * b / (1 + ((r + 1 : ℕ) : ℝ)) ^ m + E * b / (1 + ((r + 1 : ℕ) : ℝ)) ^ m := by
              linarith
        _ = _ := by ring
  refine ⟨t, fun r => ?_, hnorm, ?_⟩
  · cases r with
    | zero => exact hS 0
    | succ r =>
      refine sub_mem (hS (r + 1)) (N.mono _ _ (fun y hy => ?_) (hS r))
      refine le_trans (show N.d x y ≤ r from hy) ?_
      push_cast; linarith
  · have hs : Summable fun n => ‖t n‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hnorm n 2) ?_
      refine (summable_two.mul_left ((E + 2 * (1 + 2 ^ 2) * K 2) * b)).congr fun n => ?_
      ring
    rw [hasSum_iff_tendsto_nat_of_summable_norm hs, ← Filter.tendsto_add_atTop_iff_nat 1]
    simp only [hsum]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h7 : Filter.Tendsto (fun n : ℕ => 2 * K 1 * b * (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * K 1 * b)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h7
    rw [norm_sub_rev]
    refine (hS' n 1).trans (le_of_eq ?_)
    rw [pow_one]; ring

/-! ### Chains of overlapping balls -/

theorem norm_comm_le (A B : F →L[ℂ] F) : ‖A * B - B * A‖ ≤ 2 * ‖A‖ * ‖B‖ :=
  calc _ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

open Classical in
/-- One step: only the terms that touch the support of `A` contribute to the commutator. -/
theorem touch_step (N : Net κ F) (g : N.Λ → F →L[ℂ] F) (s : ℝ) (Y : Finset N.Λ)
    (hsa : ∀ y, IsSelfAdjoint (g y)) (hg : ∀ y, g y ∈ N.A (N.ball y s)) {X Z : Set N.Λ}
    (hXZ : Disjoint X Z) {A B : F →L[ℂ] F} (hA : A ∈ N.A X) (hB : B ∈ N.A Z) (k : ℕ) {t c n₀ : ℝ}
    (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hn : ((Finset.univ.filter fun y => ¬ Disjoint (N.ball y s) X).card : ℝ) ≤ n₀)
    (h : ∀ u ∈ Icc 0 t, ∀ y, ¬ Disjoint (N.ball y s) X →
      ‖evolve (∑ y ∈ Y, g y) (g y) u * B - B * evolve (∑ y ∈ Y, g y) (g y) u‖ ≤ c * u ^ k) :
    ‖evolve (∑ y ∈ Y, g y) A t * B - B * evolve (∑ y ∈ Y, g y) A t‖ ≤
      2 * ‖A‖ * (n₀ * c * t ^ (k + 1) / (k + 1)) := by
  set H := ∑ y ∈ Y, g y with hH
  set H₂ := ∑ y ∈ Y.filter (fun y => Disjoint (N.ball y s) X), g y with hH₂
  have hsplit : H - H₂ = ∑ y ∈ Y.filter (fun y => ¬ Disjoint (N.ball y s) X), g y := by
    rw [hH, hH₂, ← Finset.sum_filter_add_sum_filter_not Y (fun y => Disjoint (N.ball y s) X)]
    abel
  refine comm_step (H₂ := H₂) (isSelfAdjoint_sum _ fun y _ => hsa y)
    (isSelfAdjoint_sum _ fun y _ => hsa y) ?_ (N.comm _ _ hXZ _ hA _ hB) k ht ?_
  · rw [hH₂, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y hy => N.comm _ _ (Finset.mem_filter.1 hy).2 _ (hg y) _ hA
  · intro u hu
    rw [hsplit, evolve_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hu0 : 0 ≤ c * u ^ k := mul_nonneg hc (pow_nonneg hu.1 k)
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (c * u ^ k) fun y hy =>
      h u hu y (Finset.mem_filter.1 hy).2).trans ?_
    rw [nsmul_eq_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hn) hu0
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ Y))

open Classical in
theorem card_touch (N : Net κ F) (x : N.Λ) {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s) :
    ((Finset.univ.filter fun y => ¬ Disjoint (N.ball y s) (N.ball x ρ)).card : ℝ) ≤
      κ * (1 + (ρ + s)) ^ 2 := by
  refine le_trans ?_ (N.growth x (ρ + s) (by linarith))
  norm_cast
  refine Finset.card_le_card fun y hy => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  obtain ⟨w, hw1, hw2⟩ := Set.not_disjoint_iff.1 hy
  have h1 : N.d y w ≤ s := hw1
  have h2 : N.d x w ≤ ρ := hw2
  have h3 := N.d_tri x w y
  rw [N.d_comm w y] at h3
  linarith

theorem dist_of_touch (N : Net κ F) (x y : N.Λ) {ρ s : ℝ}
    (hy : ¬ Disjoint (N.ball y s) (N.ball x ρ)) : N.d x y ≤ ρ + s := by
  obtain ⟨w, hw1, hw2⟩ := Set.not_disjoint_iff.1 hy
  have h1 : N.d y w ≤ s := hw1
  have h2 : N.d x w ≤ ρ := hw2
  have h3 := N.d_tri x w y
  rw [N.d_comm w y] at h3
  linarith

/-- **The commutator bound along chains.** If more than `k` overlapping balls of radius `s` are needed to
come from the cell `z` to the support of `B`, the commutator has the size of the `k`-th term of the
exponential series. -/
theorem chain (N : Net κ F) (g : N.Λ → F →L[ℂ] F) {s J : ℝ} (hs : 0 ≤ s) (hJ : 0 ≤ J) (Y : Finset N.Λ)
    (hsa : ∀ y, IsSelfAdjoint (g y)) (hg : ∀ y, g y ∈ N.A (N.ball y s)) (hgJ : ∀ y, ‖g y‖ ≤ J)
    {Z : Set N.Λ} {B : F →L[ℂ] F} (hB : B ∈ N.A Z) (k : ℕ) :
    ∀ (z : N.Λ) (A : F →L[ℂ] F), A ∈ N.A (N.ball z s) → (∀ w ∈ Z, (2 * k + 1) * s < N.d z w) →
      ∀ t : ℝ, 0 ≤ t → ‖evolve (∑ y ∈ Y, g y) A t * B - B * evolve (∑ y ∈ Y, g y) A t‖ ≤
        2 * ‖A‖ * ‖B‖ * ((2 * (κ * (1 + 2 * s) ^ 2) * J) ^ k / k.factorial) * t ^ k := by
  have hH : IsSelfAdjoint (∑ y ∈ Y, g y) := isSelfAdjoint_sum _ fun y _ => hsa y
  induction k with
  | zero =>
    intro z A _ _ t _
    refine (norm_comm_le _ _).trans (le_of_eq ?_)
    rw [norm_evolve hH]
    simp
  | succ k ih =>
    intro z A hA hZ t ht
    have hκ : 1 ≤ κ := one_le_kappa N z
    set M := 2 * (κ * (1 + 2 * s) ^ 2) * J with hM
    have hM0 : 0 ≤ M := by positivity
    have hdis : Disjoint (N.ball z s) Z := by
      rw [Set.disjoint_left]
      intro w hw hwZ
      have h1 : N.d z w ≤ s := hw
      have h2 := hZ w hwZ
      push_cast at h2
      nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hs]
    have hcard := card_touch N z (ρ := s) (s := s) hs hs
    have h := touch_step N g s Y hsa hg hdis hA hB k (t := t)
      (c := 2 * J * ‖B‖ * (M ^ k / k.factorial)) ht (by positivity) hcard (by
        intro u hu y hy
        have hd := dist_of_touch N z y hy
        refine (ih y (g y) (hg y) (fun w hw => ?_) u hu.1).trans ?_
        · have h2 := hZ w hw
          have h3 := N.d_tri z y w
          push_cast at h2
          linarith
        · have := hgJ y
          have hu1 := hu.1
          gcongr)
    refine h.trans (le_of_eq ?_)
    rw [Nat.factorial_succ, hM]
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- The commutator bound for an operator in a large ball. -/
theorem chain_ball (N : Net κ F) (g : N.Λ → F →L[ℂ] F) {s J ρ : ℝ} (hs : 0 ≤ s) (hJ : 0 ≤ J)
    (hρ : 0 ≤ ρ) (Y : Finset N.Λ)
    (hsa : ∀ y, IsSelfAdjoint (g y)) (hg : ∀ y, g y ∈ N.A (N.ball y s)) (hgJ : ∀ y, ‖g y‖ ≤ J)
    {Z : Set N.Λ} {A B : F →L[ℂ] F} (hB : B ∈ N.A Z) (k : ℕ) (x : N.Λ) (hA : A ∈ N.A (N.ball x ρ))
    (hZ : ∀ w ∈ Z, ρ + (2 * k + 2) * s < N.d x w) {t : ℝ} (ht : 0 ≤ t) :
    ‖evolve (∑ y ∈ Y, g y) A t * B - B * evolve (∑ y ∈ Y, g y) A t‖ ≤
      ‖A‖ * ‖B‖ * (4 * J * (κ * (1 + (ρ + s)) ^ 2)) * t *
        ((2 * (κ * (1 + 2 * s) ^ 2) * J * t) ^ k / k.factorial) := by
  have hκ : 1 ≤ κ := one_le_kappa N x
  set M := 2 * (κ * (1 + 2 * s) ^ 2) * J with hM
  have hM0 : 0 ≤ M := by positivity
  have hks : 0 ≤ (k : ℝ) * s := mul_nonneg (Nat.cast_nonneg k) hs
  have hdis : Disjoint (N.ball x ρ) Z := by
    rw [Set.disjoint_left]
    intro w hw hwZ
    have h1 : N.d x w ≤ ρ := hw
    have h2 := hZ w hwZ
    nlinarith
  have hcard := card_touch N x (ρ := ρ) (s := s) hρ hs
  have h := touch_step N g s Y hsa hg hdis hA hB 0 (t := t)
    (c := 2 * J * ‖B‖ * (M ^ k / k.factorial) * t ^ k) ht (by positivity) hcard (by
      intro u hu y hy
      have hd := dist_of_touch N x y hy
      refine (chain N g hs hJ Y hsa hg hgJ hB k y (g y) (hg y) (fun w hw => ?_) u hu.1).trans ?_
      · have h2 := hZ w hw
        have h3 := N.d_tri x y w
        nlinarith
      · have h4 := hgJ y
        have hu1 := hu.1
        have hu2 := hu.2
        rw [pow_zero, mul_one]
        gcongr)
  refine h.trans (le_of_eq ?_)
  rw [hM, mul_pow _ t]
  push_cast
  ring

/-! ### The estimate at one scale -/

/-- A self-adjoint local operator is approximated by self-adjoint operators in balls. -/
theorem trunc {N : Net κ F} {C : ℕ → ℝ} {y : N.Λ} {H : F →L[ℂ] F} (hH : IsSelfAdjoint H)
    (h : N.Local C y 1 H) (s : ℕ) : ∃ g ∈ N.A (N.ball y s), IsSelfAdjoint g ∧
      (∀ m : ℕ, ‖H - g‖ ≤ zetaTwo * C (m + 2) / (1 + s) ^ m) ∧ ‖g‖ ≤ 2 * (zetaTwo * C 2) := by
  obtain ⟨a, ha, ha'⟩ := approx h s
  have hle : ‖H - (1 / 2 : ℂ) • (a + star a)‖ ≤ ‖H - a‖ := by
    have h1 : H - (1 / 2 : ℂ) • (a + star a) = (1 / 2 : ℂ) • ((H - a) + star (H - a)) := by
      rw [star_sub, hH.star_eq]
      module
    rw [h1, norm_smul]
    have h2 := norm_add_le (H - a) (star (H - a))
    rw [norm_star] at h2
    have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [h3]; linarith
  have hest : ∀ m : ℕ, ‖H - (1 / 2 : ℂ) • (a + star a)‖ ≤ zetaTwo * C (m + 2) / (1 + s) ^ m :=
    fun m => hle.trans (by simpa using ha' m)
  refine ⟨(1 / 2 : ℂ) • (a + star a), StarSubalgebra.smul_mem _ (add_mem ha (star_mem ha)) _, ?_, hest,
    ?_⟩
  · rw [isSelfAdjoint_iff, star_smul, star_add, star_star, add_comm]
    simp
  · have h1 := hest 0
    have h2 := norm_le h
    simp only [zero_add, pow_zero, div_one, mul_one] at h1 h2
    have h3 : (1 / 2 : ℂ) • (a + star a) = H - (H - (1 / 2 : ℂ) • (a + star a)) := by abel
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    linarith

/-- **The estimate at one scale.** The evolved operator is compared with the evolution for the terms in
the ball of radius `7 R / 8`, truncated to range `s`. -/
theorem one_scale (N : Net κ F) (h : N.Λ → F →L[ℂ] F) {C : ℕ → ℝ} (hsa : ∀ y, IsSelfAdjoint (h y))
    (hloc : ∀ y, N.Local C y 1 (h y)) (x : N.Λ) {z₄ : ℝ} (hz : ∑ y, 1 / (1 + N.d x y) ^ 4 ≤ z₄)
    (R s k m p : ℕ) (hR : 8 * ((k + 1) * s) ≤ R) {T : F →L[ℂ] F}
    (hT : T ∈ N.A (N.ball x ((R / 2 : ℕ) : ℝ))) {t J : ℝ} (ht : 0 ≤ t) (hJ : J = 2 * (zetaTwo * C 2)) :
    ∃ S ∈ N.A (N.ball x R), ‖evolve (∑ y, h y) T t - S‖ ≤ ‖T‖ * t * z₄ *
      (2 * (zetaTwo * C (p + 2)) * (1 + R) ^ 4 / (1 + s) ^ p +
        2 * (zetaTwo * C (m + 6)) * 9 ^ (m + 4) * 2 ^ m / (1 + R) ^ m +
        64 * κ * J ^ 2 * (1 + R) ^ 6 * t *
          ((2 * (κ * (1 + 2 * s) ^ 2) * J * t) ^ k / k.factorial)) := by
  classical
  have hκ : 1 ≤ κ := one_le_kappa N x
  have hC : ∀ n, 0 ≤ C n := fun n => by simpa using const_nonneg (hloc x) n
  have hz2 := zetaTwo_nonneg
  have hJ0 : 0 ≤ J := by rw [hJ]; have := hC 2; positivity
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hR' : 8 * (((k : ℝ) + 1) * s) ≤ R := by exact_mod_cast hR
  have hks : 0 ≤ (k : ℝ) * s := by positivity
  have hsR : 8 * (s : ℝ) ≤ R := by nlinarith
  have hhalf : (((R / 2 : ℕ) : ℝ)) ≤ R / 2 := Nat.cast_div_le
  have hhalf0 : (0 : ℝ) ≤ ((R / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  choose g hg hgsa hgest hgJ using fun y => trunc (hsa y) (hloc y) s
  rw [← hJ] at hgJ
  set Y : Finset N.Λ := Finset.univ.filter fun y => N.d x y ≤ 7 * R / 8 with hY
  set H' := ∑ y ∈ Y, g y with hH'
  have hH'sa : IsSelfAdjoint H' := isSelfAdjoint_sum _ fun y _ => hgsa y
  have hH'mem : H' ∈ N.A (N.ball x R) := by
    refine sum_mem fun y hy => N.mono _ _ (fun w hw => ?_) (hg y)
    have h1 : N.d x y ≤ 7 * R / 8 := (Finset.mem_filter.1 hy).2
    have h2 : N.d y w ≤ s := hw
    have h3 := N.d_tri x y w
    show N.d x w ≤ R
    linarith
  have hTR : T ∈ N.A (N.ball x R) := by
    refine N.mono _ _ (fun w hw => ?_) hT
    have h2 : N.d x w ≤ ((R / 2 : ℕ) : ℝ) := hw
    show N.d x w ≤ R
    linarith
  have hmem : ∀ u, evolve H' T u ∈ N.A (N.ball x R) := fun u =>
    evolve_mem (N.closed _) hH'mem hTR u
  refine ⟨evolve H' T t, hmem t, ?_⟩
  set η := (2 * (κ * (1 + 2 * s) ^ 2) * J * t) ^ k / k.factorial with hη
  have hη0 : 0 ≤ η := by positivity
  set E := 2 * (zetaTwo * C (p + 2)) * (1 + R) ^ 4 / (1 + s) ^ p +
        2 * (zetaTwo * C (m + 6)) * 9 ^ (m + 4) * 2 ^ m / (1 + R) ^ m +
        64 * κ * J ^ 2 * (1 + R) ^ 6 * t * η with hE
  have hE1 : 0 ≤ 2 * (zetaTwo * C (p + 2)) * (1 + R) ^ 4 / (1 + (s : ℝ)) ^ p := by
    have := hC (p + 2); positivity
  have hE2 : 0 ≤ 2 * (zetaTwo * C (m + 6)) * 9 ^ (m + 4) * 2 ^ m / (1 + (R : ℝ)) ^ m := by
    have := hC (m + 6); positivity
  have hE3 : 0 ≤ 64 * κ * J ^ 2 * (1 + (R : ℝ)) ^ 6 * t * η := by positivity
  -- the terms, one by one
  have hterm : ∀ u ∈ Icc 0 t, ∀ y, ‖(h y - if y ∈ Y then g y else 0) * evolve H' T u -
      evolve H' T u * (h y - if y ∈ Y then g y else 0)‖ ≤ ‖T‖ * E * (1 / (1 + N.d x y) ^ 4) := by
    intro u hu y
    have hd0 := d_nonneg N x y
    have hTn := norm_nonneg T
    by_cases hy : y ∈ Y
    · have h1 : N.d x y ≤ 7 * R / 8 := (Finset.mem_filter.1 hy).2
      rw [ite_eq_left hy]
      refine (norm_comm_le _ _).trans ?_
      rw [norm_evolve hH'sa]
      have h2 := hgest y p
      have h3 : (1 : ℝ) ≤ (1 + R) ^ 4 * (1 / (1 + N.d x y) ^ 4) := by
        rw [mul_one_div, one_le_div (by positivity)]
        gcongr
        linarith
      have h4 : 0 ≤ zetaTwo * C (p + 2) / (1 + (s : ℝ)) ^ p := (norm_nonneg _).trans h2
      calc 2 * ‖h y - g y‖ * ‖T‖ ≤ 2 * (zetaTwo * C (p + 2) / (1 + s) ^ p) * ‖T‖ * 1 := by
            rw [mul_one]; gcongr
        _ ≤ 2 * (zetaTwo * C (p + 2) / (1 + s) ^ p) * ‖T‖ *
            ((1 + R) ^ 4 * (1 / (1 + N.d x y) ^ 4)) := by gcongr
        _ = ‖T‖ * (2 * (zetaTwo * C (p + 2)) * (1 + R) ^ 4 / (1 + (s : ℝ)) ^ p) *
            (1 / (1 + N.d x y) ^ 4) := by ring
        _ ≤ _ := by gcongr; rw [hE]; linarith
    · have h1 : 7 * R / 8 < N.d x y := by
        by_contra hcon
        exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 hcon⟩)
      rw [ite_eq_right hy, sub_zero]
      set r := ⌊N.d x y / 8⌋₊ with hr
      have hr1 : (r : ℝ) ≤ N.d x y / 8 := Nat.floor_le (by positivity)
      have hr2 : N.d x y / 8 < r + 1 := Nat.lt_floor_add_one _
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      obtain ⟨a, ha, ha'⟩ := approx (hloc y) r
      have haJ : ‖a‖ ≤ J := by
        have h2 := ha' 0
        have h3 := norm_le (hloc y)
        simp only [zero_add, pow_zero, div_one, mul_one] at h2 h3
        have h4 : a = h y - (h y - a) := by abel
        rw [h4]
        refine (norm_sub_le _ _).trans ?_
        rw [hJ]; linarith
      have hsplit : h y * evolve H' T u - evolve H' T u * h y =
          ((h y - a) * evolve H' T u - evolve H' T u * (h y - a)) +
            (a * evolve H' T u - evolve H' T u * a) := by
        rw [sub_mul, mul_sub]; abel
      have hfirst : ‖(h y - a) * evolve H' T u - evolve H' T u * (h y - a)‖ ≤
          ‖T‖ * (2 * (zetaTwo * C (m + 6)) * 9 ^ (m + 4) * 2 ^ m / (1 + (R : ℝ)) ^ m) *
            (1 / (1 + N.d x y) ^ 4) := by
        refine (norm_comm_le _ _).trans ?_
        rw [norm_evolve hH'sa]
        have h2 := ha' (m + 4)
        rw [mul_one] at h2
        have hC6 := hC (m + 6)
        have h3 : (1 + (R : ℝ)) ^ m * (1 + N.d x y) ^ 4 ≤ 9 ^ (m + 4) * 2 ^ m * (1 + (r : ℝ)) ^ (m + 4) := by
          have h4 : (1 + (R : ℝ)) ^ m ≤ (2 * (1 + N.d x y)) ^ m := by gcongr; linarith
          have h5 : (1 + N.d x y) ^ (m + 4) ≤ (9 * (1 + (r : ℝ))) ^ (m + 4) := by gcongr; linarith
          calc _ ≤ (2 * (1 + N.d x y)) ^ m * (1 + N.d x y) ^ 4 := by gcongr
            _ = 2 ^ m * (1 + N.d x y) ^ (m + 4) := by rw [mul_pow, pow_add]; ring
            _ ≤ 2 ^ m * (9 * (1 + (r : ℝ))) ^ (m + 4) := by gcongr
            _ = _ := by rw [mul_pow]; ring
        have h6 : 1 / (1 + (r : ℝ)) ^ (m + 4) ≤
            9 ^ (m + 4) * 2 ^ m / ((1 + (R : ℝ)) ^ m * (1 + N.d x y) ^ 4) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          exact h3
        calc 2 * ‖h y - a‖ * ‖T‖ ≤
              2 * (zetaTwo * C (m + 6) * (1 / (1 + (r : ℝ)) ^ (m + 4))) * ‖T‖ := by
              rw [mul_one_div]; gcongr
          _ ≤ 2 * (zetaTwo * C (m + 6) *
              (9 ^ (m + 4) * 2 ^ m / ((1 + (R : ℝ)) ^ m * (1 + N.d x y) ^ 4))) * ‖T‖ := by gcongr
          _ = _ := by field_simp
      have hsecond : ‖a * evolve H' T u - evolve H' T u * a‖ ≤
          ‖T‖ * (64 * κ * J ^ 2 * (1 + (R : ℝ)) ^ 6 * t * η) * (1 / (1 + N.d x y) ^ 4) := by
        have hray : ∀ w ∈ N.ball y r, 7 * N.d x y / 8 ≤ N.d x w := by
          intro w hw
          have h2 : N.d y w ≤ r := hw
          have h3 := N.d_tri x w y
          rw [N.d_comm w y] at h3
          linarith
        by_cases hfar : 2 * (R : ℝ) < N.d x y
        · have hdis : Disjoint (N.ball y r) (N.ball x R) := by
            rw [Set.disjoint_left]
            intro w hw hw'
            have h2 : N.d x w ≤ R := hw'
            have h3 := hray w hw
            linarith
          rw [N.comm _ _ hdis a ha _ (hmem u), sub_self, norm_zero]
          positivity
        · rw [norm_sub_rev]
          refine (chain_ball N g hs0 hJ0 hhalf0 Y hgsa hg hgJ ha k x hT (fun w hw => ?_) hu.1).trans ?_
          · have h3 := hray w hw
            linarith
          · have hu1 := hu.1
            have hu2 := hu.2
            have h4 : (1 : ℝ) ≤ 16 * (1 + R) ^ 4 * (1 / (1 + N.d x y) ^ 4) := by
              rw [mul_one_div, one_le_div (by positivity)]
              calc _ ≤ (2 * (1 + (R : ℝ))) ^ 4 := by gcongr; linarith
                _ = _ := by ring
            calc _ ≤ ‖T‖ * J * (4 * J * (κ * (1 + (R : ℝ)) ^ 2)) * t * η * 1 := by
                  rw [mul_one, hη]
                  gcongr
                  linarith
              _ ≤ ‖T‖ * J * (4 * J * (κ * (1 + (R : ℝ)) ^ 2)) * t * η *
                  (16 * (1 + R) ^ 4 * (1 / (1 + N.d x y) ^ 4)) := by gcongr
              _ = _ := by ring
      rw [hsplit]
      refine (norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans ?_)
      rw [← add_mul, ← mul_add]
      gcongr
      rw [hE]; linarith
  -- the sum of the terms
  have hW : ∑ y, h y - H' = ∑ y, (h y - if y ∈ Y then g y else 0) := by
    rw [Finset.sum_sub_distrib, hH', Finset.sum_ite_mem, Finset.univ_inter]
  have hE0 : 0 ≤ E := by rw [hE]; linarith
  have hbound : ∀ u ∈ Icc 0 t, ‖(∑ y, h y - H') * evolve H' T u - evolve H' T u * (∑ y, h y - H')‖ ≤
      ‖T‖ * E * z₄ * u ^ 0 := by
    intro u hu
    rw [hW, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, pow_zero, mul_one]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => hterm u hu y).trans ?_)
    rw [← Finset.mul_sum]
    gcongr
  refine (duhamel (isSelfAdjoint_sum _ fun y _ => hsa y) T 0 ht hbound).trans (le_of_eq ?_)
  push_cast
  ring

/-! ### The choice of the scales -/

theorem exists_root (R : ℕ) : ∃ s : ℕ, s ^ 8 ≤ R ∧ R < (s + 1) ^ 8 := by
  classical
  have hex : ∃ n : ℕ, R < (n + 1) ^ 8 := ⟨R, by
    calc R < R + 1 := Nat.lt_succ_self R
      _ ≤ (R + 1) ^ 8 := Nat.le_self_pow (by norm_num) _⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]; simp
  · have h1 := Nat.find_min hex (Nat.sub_lt h one_pos)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex from Nat.sub_add_cancel h] at h1
    exact not_lt.1 h1

/-- A term of the exponential series far beyond the argument is exponentially small. -/
theorem pow_div_factorial_le {y : ℝ} (hy : 0 ≤ y) (k : ℕ) (h : 6 * y ≤ k) :
    y ^ k / k.factorial ≤ Real.exp (-(k / 2)) := by
  have h1 := Real.pow_div_factorial_le_exp (Real.exp 1 * y) (by positivity) k
  rw [mul_pow, ← Real.exp_nat_mul, mul_one, mul_div_assoc] at h1
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h2 : Real.exp 1 * y ≤ k / 2 := by nlinarith
  have h3 : y ^ k / k.factorial ≤ Real.exp (-k) * Real.exp (Real.exp 1 * y) := by
    calc y ^ k / k.factorial = Real.exp (-k) * (Real.exp k * (y ^ k / k.factorial)) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ _ := by gcongr
  refine h3.trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  linarith

/-- Exponential decay beats powers. -/
theorem pow_mul_exp_le {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    (1 + y) ^ n * Real.exp (-(y / 2)) ≤ 3 * 2 ^ n * n.factorial := by
  have h1 := Real.pow_div_factorial_le_exp ((1 + y) / 2) (by positivity) n
  have hn : (0 : ℝ) < n.factorial := by positivity
  rw [div_le_iff₀ hn, div_pow, div_le_iff₀ (by positivity)] at h1
  have he : Real.exp (1 / 2) ≤ 3 := by
    have : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
    linarith [Real.exp_one_lt_d9]
  have h2 : Real.exp ((1 + y) / 2) * Real.exp (-(y / 2)) = Real.exp (1 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ Real.exp ((1 + y) / 2) * n.factorial * 2 ^ n * Real.exp (-(y / 2)) := by gcongr
    _ = Real.exp ((1 + y) / 2) * Real.exp (-(y / 2)) * (2 ^ n * n.factorial) := by ring
    _ ≤ 3 * (2 ^ n * n.factorial) := by rw [h2]; gcongr
    _ = _ := by ring

/-- The approximation of the evolved operator in balls, for positive times. -/
theorem approx_evolve (κ : ℝ) (C C' : ℕ → ℝ) (z₄ : ℝ) (m : ℕ) : ∃ (K : ℝ) (q : ℕ), ∀ (F : Type)
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (N : Net κ F)
    (h : N.Λ → F →L[ℂ] F) (x : N.Λ) (b : ℝ) (T : F →L[ℂ] F) (t : ℝ),
    (∀ y, IsSelfAdjoint (h y)) → (∀ y, N.Local C y 1 (h y)) → ∑ y, 1 / (1 + N.d x y) ^ 4 ≤ z₄ →
      0 ≤ b → (∀ n, 0 ≤ C' n) → N.Local C' x b T → 0 ≤ t → ∀ R : ℕ, ∃ S ∈ N.A (N.ball x R),
        ‖evolve (∑ y, h y) T t - S‖ ≤ K * (1 + t) ^ q * b / (1 + R) ^ m := by
  set J := 2 * (zetaTwo * C 2) with hJ
  set s₀ : ℕ := max 3 ⌈108 * κ * J⌉₊ with hs₀
  set P := 8 * (6 + m) + 1 with hP
  set Q : ℝ := 3 * 2 ^ P * P.factorial with hQ
  set G := 2 * (zetaTwo * C (8 * (4 + m) + 2)) + 2 * (zetaTwo * C (m + 6)) * 9 ^ (m + 4) * 2 ^ m +
    64 * κ * J ^ 2 * Q with hG
  refine ⟨2 ^ m * (zetaTwo * C' (m + 2)) + 2 * (zetaTwo * C' 2) * z₄ * G +
    zetaTwo * C' 2 * (1 + s₀) ^ (8 * m), 8 * m + 1, ?_⟩
  intro F _ _ _ N h x b T t hsa hloc hz hb hC' hT ht R
  have hκ : 1 ≤ κ := one_le_kappa N x
  have hC : ∀ n, 0 ≤ C n := fun n => by simpa using const_nonneg (hloc x) n
  have hz2 := zetaTwo_nonneg
  have hJ0 : 0 ≤ J := by rw [hJ]; have := hC 2; positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hG0 : 0 ≤ G := by
    have h1 := hC (8 * (4 + m) + 2)
    have h2 := hC (m + 6)
    positivity
  have hz₄ : 0 ≤ z₄ := le_trans (Finset.sum_nonneg fun y _ => by
    have := d_nonneg N x y
    positivity) hz
  have hC'1 := hC' (m + 2)
  have hC'2 := hC' 2
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hHsa : IsSelfAdjoint (∑ y, h y) := isSelfAdjoint_sum _ fun y _ => hsa y
  have hTn := norm_le hT
  obtain ⟨s, hs1, hs2⟩ := exists_root R
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hRs : 1 + (R : ℝ) ≤ (1 + s) ^ 8 := by
    have : R + 1 ≤ (s + 1) ^ 8 := hs2
    have h2 : ((R + 1 : ℕ) : ℝ) ≤ (((s + 1) ^ 8 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    rw [add_comm (1 : ℝ) R, add_comm (1 : ℝ) s]
    exact h2
  have hone : (1 : ℝ) ≤ 1 + t := by linarith
  have hpow : 1 + t ≤ (1 + t) ^ (8 * m + 1) := le_self_pow₀ hone (by omega)
  by_cases hgood : s₀ ≤ s ∧ t ≤ s
  · obtain ⟨hg1, hg2⟩ := hgood
    have h3s : 3 ≤ s := (le_max_left _ _).trans hg1
    have h3s' : (3 : ℝ) ≤ s := by exact_mod_cast h3s
    have hJs : 108 * κ * J ≤ s := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (le_max_right _ _).trans hg1
    obtain ⟨T₀, hT₀, hT₀'⟩ := approx hT (R / 2)
    have hR8 : 8 * ((s ^ 4 + 1) * s) ≤ R := by
      refine le_trans ?_ hs1
      have h1 : 1 ≤ s ^ 4 := Nat.one_le_pow _ _ (by omega)
      have h2 : 16 ≤ s ^ 3 := by
        calc 16 ≤ 3 ^ 3 := by norm_num
          _ ≤ s ^ 3 := Nat.pow_le_pow_left h3s 3
      calc 8 * ((s ^ 4 + 1) * s) ≤ 8 * ((s ^ 4 + s ^ 4) * s) := by gcongr
        _ = 16 * s ^ 5 := by ring
        _ ≤ s ^ 3 * s ^ 5 := by gcongr
        _ = s ^ 8 := by ring
    obtain ⟨S, hS, hS'⟩ := one_scale N h hsa hloc x hz R s (s ^ 4) m (8 * (4 + m)) hR8 hT₀ ht hJ
    refine ⟨S, hS, ?_⟩
    set η := (2 * (κ * (1 + 2 * (s : ℝ)) ^ 2) * J * t) ^ (s ^ 4) / (s ^ 4).factorial with hη
    have hηle : η ≤ Real.exp (-((s : ℝ) / 2)) := by
      have h1 : 6 * (2 * (κ * (1 + 2 * (s : ℝ)) ^ 2) * J * t) ≤ ((s ^ 4 : ℕ) : ℝ) := by
        have h2 : (1 + 2 * (s : ℝ)) ^ 2 ≤ 9 * s ^ 2 := by
          calc _ ≤ (3 * (s : ℝ)) ^ 2 := by gcongr; linarith
            _ = _ := by ring
        calc _ ≤ 6 * (2 * (κ * (9 * (s : ℝ) ^ 2)) * J * s) := by gcongr
          _ = 108 * κ * J * (s : ℝ) ^ 3 := by ring
          _ ≤ s * (s : ℝ) ^ 3 := by gcongr
          _ = _ := by push_cast; ring
      refine (pow_div_factorial_le (by positivity) _ h1).trans ?_
      apply Real.exp_le_exp.2
      have h4 : (s : ℝ) ≤ ((s ^ 4 : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow (by norm_num) s
      linarith
    have hη0 : 0 ≤ η := by positivity
    have hterm3 : 64 * κ * J ^ 2 * (1 + (R : ℝ)) ^ 6 * t * η ≤ 64 * κ * J ^ 2 * Q / (1 + R) ^ m := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (1 + (R : ℝ)) ^ (6 + m) * t * η ≤ Q := by
        calc _ ≤ ((1 + (s : ℝ)) ^ 8) ^ (6 + m) * (1 + s) * Real.exp (-((s : ℝ) / 2)) := by
              gcongr
              linarith
          _ = (1 + (s : ℝ)) ^ P * Real.exp (-((s : ℝ) / 2)) := by
              rw [hP, pow_succ _ (8 * (6 + m)), pow_mul]
          _ ≤ Q := pow_mul_exp_le hs0 P
      calc _ = 64 * κ * J ^ 2 * ((1 + (R : ℝ)) ^ (6 + m) * t * η) := by rw [pow_add]; ring
        _ ≤ _ := by gcongr
    have hterm1 : 2 * (zetaTwo * C (8 * (4 + m) + 2)) * (1 + (R : ℝ)) ^ 4 / (1 + s) ^ (8 * (4 + m)) ≤
        2 * (zetaTwo * C (8 * (4 + m) + 2)) / (1 + R) ^ m := by
      have hc := hC (8 * (4 + m) + 2)
      rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← pow_add, pow_mul]
      gcongr
    have hTT : ‖T - T₀‖ ≤ 2 ^ m * (zetaTwo * C' (m + 2)) * b / (1 + R) ^ m := by
      refine (hT₀' m).trans ?_
      have h1 : (1 + (R : ℝ)) ≤ 2 * (1 + ((R / 2 : ℕ) : ℝ)) := by
        have : 1 + R ≤ 2 * (1 + R / 2) := by omega
        exact_mod_cast this
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ zetaTwo * (C' (m + 2) * b) * (2 * (1 + ((R / 2 : ℕ) : ℝ))) ^ m := by gcongr
        _ = _ := by rw [mul_pow]; ring
    have hT₀n : ‖T₀‖ ≤ 2 * (zetaTwo * C' 2) * b := by
      have h1 := hT₀' 0
      simp only [zero_add, pow_zero, div_one] at h1
      have h2 : T₀ = T - (T - T₀) := by abel
      rw [h2]
      refine (norm_sub_le _ _).trans ?_
      linarith
    have hsum : 2 * (zetaTwo * C (8 * (4 + m) + 2)) * (1 + (R : ℝ)) ^ 4 / (1 + s) ^ (8 * (4 + m)) +
        2 * (zetaTwo * C (m + 6)) * 9 ^ (m + 4) * 2 ^ m / (1 + (R : ℝ)) ^ m +
        64 * κ * J ^ 2 * (1 + (R : ℝ)) ^ 6 * t * η ≤ G / (1 + R) ^ m := by
      calc _ ≤ 2 * (zetaTwo * C (8 * (4 + m) + 2)) / (1 + (R : ℝ)) ^ m +
            2 * (zetaTwo * C (m + 6)) * 9 ^ (m + 4) * 2 ^ m / (1 + (R : ℝ)) ^ m +
            64 * κ * J ^ 2 * Q / (1 + (R : ℝ)) ^ m := by linarith
        _ = _ := by rw [hG]; ring
    have hmain : ‖evolve (∑ y, h y) T₀ t - S‖ ≤
        2 * (zetaTwo * C' 2) * b * t * z₄ * (G / (1 + R) ^ m) := by
      refine hS'.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_)
      gcongr
    have hsplit : evolve (∑ y, h y) T t - S =
        evolve (∑ y, h y) (T - T₀) t + (evolve (∑ y, h y) T₀ t - S) := by
      rw [evolve_sub]; abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_evolve hHsa]
    have ha : 0 ≤ 2 ^ m * (zetaTwo * C' (m + 2)) * b / (1 + (R : ℝ)) ^ m := by positivity
    have hb' : 0 ≤ 2 * (zetaTwo * C' 2) * b * z₄ * (G / (1 + (R : ℝ)) ^ m) := by positivity
    have hc' : 0 ≤ zetaTwo * C' 2 * (1 + (s₀ : ℝ)) ^ (8 * m) * b / (1 + (R : ℝ)) ^ m := by positivity
    calc _ ≤ 2 ^ m * (zetaTwo * C' (m + 2)) * b / (1 + (R : ℝ)) ^ m * 1 +
          2 * (zetaTwo * C' 2) * b * z₄ * (G / (1 + (R : ℝ)) ^ m) * t := by linarith
      _ ≤ 2 ^ m * (zetaTwo * C' (m + 2)) * b / (1 + (R : ℝ)) ^ m * (1 + t) ^ (8 * m + 1) +
          2 * (zetaTwo * C' 2) * b * z₄ * (G / (1 + (R : ℝ)) ^ m) * (1 + t) ^ (8 * m + 1) +
          zetaTwo * C' 2 * (1 + (s₀ : ℝ)) ^ (8 * m) * b / (1 + (R : ℝ)) ^ m *
            (1 + t) ^ (8 * m + 1) := by
          have h1 : (1 : ℝ) ≤ (1 + t) ^ (8 * m + 1) := hone.trans hpow
          have h2 : t ≤ (1 + t) ^ (8 * m + 1) := by linarith
          have h3 : 0 ≤ zetaTwo * C' 2 * (1 + (s₀ : ℝ)) ^ (8 * m) * b / (1 + (R : ℝ)) ^ m *
            (1 + t) ^ (8 * m + 1) := by positivity
          have h4 := mul_le_mul_of_nonneg_left h1 ha
          have h5 := mul_le_mul_of_nonneg_left h2 hb'
          linarith
      _ = _ := by ring
  · refine ⟨0, zero_mem _, ?_⟩
    rw [sub_zero, norm_evolve hHsa]
    have hst : 1 + (s : ℝ) ≤ (1 + s₀) * (1 + t) := by
      have h0 : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
      rcases not_and_or.1 hgood with h1 | h1
      · have h2 : (s : ℝ) ≤ s₀ := by exact_mod_cast (not_le.1 h1).le
        nlinarith
      · have h2 := not_le.1 h1
        nlinarith
    have h1 : (1 + (R : ℝ)) ^ m ≤ (1 + (s₀ : ℝ)) ^ (8 * m) * (1 + t) ^ (8 * m + 1) := by
      calc _ ≤ ((1 + (s : ℝ)) ^ 8) ^ m := by gcongr
        _ ≤ (((1 + (s₀ : ℝ)) * (1 + t)) ^ 8) ^ m := by gcongr
        _ = (1 + (s₀ : ℝ)) ^ (8 * m) * (1 + t) ^ (8 * m) := by rw [← pow_mul, mul_pow]
        _ ≤ _ := by
          gcongr
          linarith
    rw [le_div_iff₀ (by positivity)]
    have h2 : 0 ≤ (2 ^ m * (zetaTwo * C' (m + 2)) + 2 * (zetaTwo * C' 2) * z₄ * G) *
      (1 + t) ^ (8 * m + 1) * b := by positivity
    calc ‖T‖ * (1 + (R : ℝ)) ^ m ≤ zetaTwo * (C' 2 * b) *
          ((1 + (s₀ : ℝ)) ^ (8 * m) * (1 + t) ^ (8 * m + 1)) := by gcongr
      _ ≤ zetaTwo * (C' 2 * b) * ((1 + (s₀ : ℝ)) ^ (8 * m) * (1 + t) ^ (8 * m + 1)) +
          (2 ^ m * (zetaTwo * C' (m + 2)) + 2 * (zetaTwo * C' 2) * z₄ * G) *
            (1 + t) ^ (8 * m + 1) * b := le_add_of_nonneg_right h2
      _ = _ := by ring

theorem local_neg {N : Net κ F} {C : ℕ → ℝ} {x : N.Λ} {b : ℝ} {T : F →L[ℂ] F}
    (h : N.Local C x b T) : N.Local C x b (-T) := by
  obtain ⟨t, h1, h2, h3⟩ := h
  exact ⟨fun r => -t r, fun r => neg_mem (h1 r), fun r m => by rw [norm_neg]; exact h2 r m, h3.neg⟩

theorem local_mono {N : Net κ F} {C C₁ : ℕ → ℝ} {x : N.Λ} {b : ℝ} {T : F →L[ℂ] F} (hb : 0 ≤ b)
    (hC : ∀ m, C m ≤ C₁ m) (h : N.Local C x b T) : N.Local C₁ x b T := by
  obtain ⟨t, h1, h2, h3⟩ := h
  refine ⟨t, h1, fun r m => (h2 r m).trans ?_, h3⟩
  have := hC m
  gcongr

/-- The approximation of the evolved operator in balls, for all times. -/
theorem approx_evolve_abs (κ : ℝ) (C C' : ℕ → ℝ) (z₄ : ℝ) (m : ℕ) : ∃ (K : ℝ) (q : ℕ), 0 ≤ K ∧
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (N : Net κ F)
    (h : N.Λ → F →L[ℂ] F) (x : N.Λ) (b : ℝ) (T : F →L[ℂ] F) (t : ℝ),
    (∀ y, IsSelfAdjoint (h y)) → (∀ y, N.Local C y 1 (h y)) → ∑ y, 1 / (1 + N.d x y) ^ 4 ≤ z₄ →
      0 ≤ b → N.Local C' x b T → ∀ R : ℕ, ∃ S ∈ N.A (N.ball x R),
        ‖evolve (∑ y, h y) T t - S‖ ≤ K * (1 + |t|) ^ q * b / (1 + R) ^ m := by
  obtain ⟨K, q, hK⟩ := approx_evolve κ C (fun n => |C' n|) z₄ m
  refine ⟨|K|, q, abs_nonneg K, ?_⟩
  intro F _ _ _ N h x b T t hsa hloc hz hb hT R
  have hT' : N.Local (fun n => |C' n|) x b T := local_mono hb (fun n => le_abs_self _) hT
  have hfin : ∀ a : ℝ, a ≤ K * (1 + |t|) ^ q * b / (1 + R) ^ m →
      a ≤ |K| * (1 + |t|) ^ q * b / (1 + R) ^ m := by
    intro a ha
    refine ha.trans ?_
    have := le_abs_self K
    gcongr
  rcases le_total 0 t with ht | ht
  · obtain ⟨S, hS, hS'⟩ := hK F N h x b T t hsa hloc hz hb (fun n => abs_nonneg _) hT' ht R
    refine ⟨S, hS, hfin _ ?_⟩
    rwa [abs_of_nonneg ht]
  · obtain ⟨S, hS, hS'⟩ := hK F N (fun y => -h y) x b T (-t) (fun y => (hsa y).neg)
      (fun y => local_neg (hloc y)) hz hb (fun n => abs_nonneg _) hT' (by linarith) R
    refine ⟨S, hS, hfin _ ?_⟩
    rwa [Finset.sum_neg_distrib, evolve_neg_left, neg_neg, ← abs_of_nonpos ht] at hS'

end Propagation

namespace Net

/-- **Propagation.** Let `H` be a sum of self-adjoint terms that are local with strength one at the cells.
The evolution of a local operator is local with the same strength, and the constants grow at most
polynomially in time. -/
theorem Local.evolve (κ : ℝ) (C C' : ℕ → ℝ) : ∃ (C₁ : ℕ → ℝ) (q : ℕ → ℕ), ∀ (F : Type)
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (N : Net κ F)
    (h : N.Λ → F →L[ℂ] F) (x : N.Λ) (b : ℝ) (T : F →L[ℂ] F) (t : ℝ),
    (∀ y, IsSelfAdjoint (h y)) → (∀ y, N.Local C y 1 (h y)) → 0 ≤ b → N.Local C' x b T →
      N.Local (fun m => C₁ m * (1 + |t|) ^ q m) x b (LaughlinBerry.evolve (∑ y, h y) T t) := by
  obtain ⟨z₄, hz⟩ := sum_le κ
  choose K q hK h using fun m => Propagation.approx_evolve_abs κ C C' z₄ m
  refine ⟨fun m => Propagation.zetaTwo * |C' 2| + 2 * (1 + 2 ^ m) * K m, q, ?_⟩
  intro F _ _ _ N g x b T t hsa hloc hb hT
  have hz2 := Propagation.zetaTwo_nonneg
  have hE : 0 ≤ Propagation.zetaTwo * |C' 2| := by positivity
  have hH : IsSelfAdjoint (∑ y, g y) := isSelfAdjoint_sum _ fun y _ => hsa y
  have key := Propagation.local_of_approx (N := N) (x := x) (b := b)
    (T := LaughlinBerry.evolve (∑ y, g y) T t) (K := fun m => K m * (1 + |t|) ^ q m)
    (E := Propagation.zetaTwo * |C' 2|) hb (fun m => mul_nonneg (hK m) (by positivity)) hE (by
      rw [Propagation.norm_evolve hH, mul_assoc]
      refine (Propagation.norm_le hT).trans ?_
      have := le_abs_self (C' 2)
      gcongr)
    (fun m R => h m F N g x b T t hsa hloc (hz F N x) hb hT R)
  refine Propagation.local_mono hb (fun m => ?_) key
  have h1 : (1 : ℝ) ≤ (1 + |t|) ^ q m := one_le_pow₀ (by linarith [abs_nonneg t])
  have h2 := mul_le_mul_of_nonneg_left h1 hE
  linarith

end Net

end LaughlinBerry
