-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinGap.Fock
public import LaughlinGap.Arith
public import LaughlinGap.Asympt

@[expose] public section

/-!
# The gap for asymptotically planar systems

The square of the Hamiltonian and the comparison form are both sums of a two-, a three- and a
four-body part. Each part is computed up to small forms and the parts are compared one by one.

* `Close`, `LeSm`: equality and inequality of families of forms up to small forms.
* `K2_close`, `K3_close`, `K4_close`: the parts of the comparison form.
* `K3_le`, `T3_ge`: comparison of the three-body parts.
* `K4_le`, `T4_ge`: comparison of the four-body parts.
* `square_ge`: the square dominates the comparison form plus a positive multiple of the energy.
* `gap`: the conclusion, since the comparison form is a sum of squares.
-/

open scoped ComplexConjugate InnerProductSpace
open MeasureTheory Complex Finset Filter Topology

noncomputable section

namespace LaughlinGap

namespace GapProof

/-! ### Forms up to small errors -/

theorem h_nonneg (S : JetSystem) (ψ : S.F) : 0 ≤ S.h ψ :=
  mul_nonneg two_pos.le (integral_nonneg fun _ => sq_nonneg _)

/-- Two families of forms whose difference is small. -/
def Close (S : ℕ → JetSystem) (P Q : ∀ n, (S n).F → ℝ) : Prop :=
  SmallForm S fun n ψ => P n ψ - Q n ψ

/-- An inequality of families of forms up to a small form. -/
def LeSm (S : ℕ → JetSystem) (P Q : ∀ n, (S n).F → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ψ, P n ψ ≤ Q n ψ + ε * (S n).h ψ

section Calculus

variable {S : ℕ → JetSystem} {P Q R P' Q' : ∀ n, (S n).F → ℝ}

theorem Close.of_eq (h : ∀ n ψ, P n ψ = Q n ψ) : Close S P Q := fun ε hε =>
  Eventually.of_forall fun n ψ => by
    change |P n ψ - Q n ψ| ≤ _
    rw [h n ψ, sub_self, abs_zero]
    exact mul_nonneg hε.le (h_nonneg _ _)

theorem Close.symm (h : Close S P Q) : Close S Q P := fun ε hε =>
  (h ε hε).mono fun n hn ψ => by rw [abs_sub_comm]; exact hn ψ

theorem Close.add (h : Close S P Q) (h' : Close S P' Q') :
    Close S (fun n ψ => P n ψ + P' n ψ) (fun n ψ => Q n ψ + Q' n ψ) := fun ε hε => by
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε)] with n h1 h2 ψ
  have e : P n ψ + P' n ψ - (Q n ψ + Q' n ψ) = (P n ψ - Q n ψ) + (P' n ψ - Q' n ψ) := by ring
  rw [e]
  linarith [abs_add_le (P n ψ - Q n ψ) (P' n ψ - Q' n ψ), h1 ψ, h2 ψ]

theorem Close.trans (h : Close S P Q) (h' : Close S Q R) : Close S P R := fun ε hε => by
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε)] with n h1 h2 ψ
  linarith [abs_sub_le (P n ψ) (Q n ψ) (R n ψ), h1 ψ, h2 ψ]

theorem Close.const_mul (r : ℝ) (h : Close S P Q) :
    Close S (fun n ψ => r * P n ψ) (fun n ψ => r * Q n ψ) := fun ε hε => by
  have hr : 0 < |r| + 1 := by positivity
  filter_upwards [h (ε / (|r| + 1)) (div_pos hε hr)] with n h1 ψ
  rw [← mul_sub, abs_mul]
  calc |r| * |P n ψ - Q n ψ| ≤ (|r| + 1) * (ε / (|r| + 1) * (S n).h ψ) :=
        mul_le_mul (by linarith) (h1 ψ) (abs_nonneg _) hr.le
    _ = ε * (S n).h ψ := by field_simp

/-- A coefficient that may vanish. -/
theorem Close.const_mul' (r : ℝ) (h : r ≠ 0 → Close S P Q) :
    Close S (fun n ψ => r * P n ψ) (fun n ψ => r * Q n ψ) := by
  by_cases hr : r = 0
  · exact Close.of_eq fun n ψ => by simp [hr]
  · exact (h hr).const_mul r

theorem Close.sum {ι : Type*} (s : Finset ι) {P Q : ι → ∀ n, (S n).F → ℝ}
    (h : ∀ i ∈ s, Close S (P i) (Q i)) :
    Close S (fun n ψ => ∑ i ∈ s, P i n ψ) (fun n ψ => ∑ i ∈ s, Q i n ψ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Close.of_eq fun n ψ => by simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Close.list_sum {ι : Type*} (l : List ι) {P Q : ι → ∀ n, (S n).F → ℝ}
    (h : ∀ i ∈ l, Close S (P i) (Q i)) :
    Close S (fun n ψ => (l.map fun i => P i n ψ).sum) (fun n ψ => (l.map fun i => Q i n ψ).sum)
    := by
  induction l with
  | nil => exact Close.of_eq fun n ψ => by simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem i hj))

theorem Close.le (h : Close S P Q) : LeSm S P Q := fun ε hε =>
  (h ε hε).mono fun n hn ψ => by linarith [(abs_le.mp (hn ψ)).2]

theorem Close.ge (h : Close S P Q) : LeSm S Q P := h.symm.le

theorem LeSm.of_le (h : ∀ n ψ, P n ψ ≤ Q n ψ) : LeSm S P Q := fun ε hε =>
  Eventually.of_forall fun n ψ => by linarith [h n ψ, mul_nonneg hε.le (h_nonneg (S n) ψ)]

theorem LeSm.trans (h : LeSm S P Q) (h' : LeSm S Q R) : LeSm S P R := fun ε hε => by
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε)] with n h1 h2 ψ
  linarith [h1 ψ, h2 ψ]

theorem LeSm.add (h : LeSm S P Q) (h' : LeSm S P' Q') :
    LeSm S (fun n ψ => P n ψ + P' n ψ) (fun n ψ => Q n ψ + Q' n ψ) := fun ε hε => by
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε)] with n h1 h2 ψ
  linarith [h1 ψ, h2 ψ]

theorem LeSm.const_mul {r : ℝ} (hr : 0 ≤ r) (h : LeSm S P Q) :
    LeSm S (fun n ψ => r * P n ψ) (fun n ψ => r * Q n ψ) := fun ε hε => by
  have hr1 : 0 < r + 1 := by positivity
  filter_upwards [h (ε / (r + 1)) (div_pos hε hr1)] with n h1 ψ
  have h2 : 0 ≤ ε / (r + 1) * (S n).h ψ := mul_nonneg (div_pos hε hr1).le (h_nonneg _ _)
  have h3 : (r + 1) * (ε / (r + 1) * (S n).h ψ) = ε * (S n).h ψ := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left (h1 ψ) hr]

theorem LeSm.sum {ι : Type*} (s : Finset ι) {P Q : ι → ∀ n, (S n).F → ℝ}
    (h : ∀ i ∈ s, LeSm S (P i) (Q i)) :
    LeSm S (fun n ψ => ∑ i ∈ s, P i n ψ) (fun n ψ => ∑ i ∈ s, Q i n ψ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact LeSm.of_le fun n ψ => by simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Calculus

/-! ### Linear algebra -/

section Algebra

variable {ι κ F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A vector is recovered from its coefficients in a complete system. -/
theorem expand [DecidableEq ι] (s : Finset ι) (t : Finset κ) (m : κ → ι → ℝ) (y : ι → F)
    {i : ι} (hi : i ∈ s)
    (hm : ∀ i' ∈ s, ∑ k ∈ t, m k i * m k i' = if i = i' then 1 else 0) :
    ∑ k ∈ t, (m k i : ℂ) • ∑ i' ∈ s, (m k i' : ℂ) • y i' = y i := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have h : ∀ i' ∈ s, ∑ k ∈ t, ((m k i : ℂ) * (m k i' : ℂ)) • y i' = if i = i' then y i' else 0 := by
    intro i' hi'
    rw [← Finset.sum_smul]
    have h1 := congrArg (fun r : ℝ => (r : ℂ)) (hm i' hi')
    push_cast at h1
    rw [h1]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq s i y, ite_eq_left hi]

/-- Parseval's identity for a complete system of coefficients. -/
theorem parseval [DecidableEq ι] (s : Finset ι) (t : Finset κ) (m : κ → ι → ℝ) (y : ι → F)
    (hm : ∀ i ∈ s, ∀ i' ∈ s, ∑ k ∈ t, m k i * m k i' = if i = i' then 1 else 0) :
    ∑ k ∈ t, ‖∑ i ∈ s, (m k i : ℂ) • y i‖ ^ 2 = ∑ i ∈ s, ‖y i‖ ^ 2 := by
  have h1 : ∀ v : F, ‖v‖ ^ 2 = (⟪v, v⟫_ℂ).re := fun v => (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm
  have h2 : ∑ k ∈ t, ⟪∑ i ∈ s, (m k i : ℂ) • y i, ∑ i ∈ s, (m k i : ℂ) • y i⟫_ℂ =
      ∑ i ∈ s, ⟪y i, y i⟫_ℂ := by
    calc _ = ∑ k ∈ t, ∑ i ∈ s, ⟪y i, (m k i : ℂ) • ∑ i' ∈ s, (m k i' : ℂ) • y i'⟫_ℂ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← inner_sum, expand s t m y hi (hm i hi)]
  simp only [h1]
  rw [← Complex.re_sum, ← Complex.re_sum, h2]

/-- A quadratic form that is nonnegative on real vectors is nonnegative on vectors with values in a
Hilbert space. -/
theorem form_nonneg (s : Finset ι) (t : Finset κ) (C : κ → κ → ℝ) (W : κ → ι → ℝ)
    (hC : ∀ y : ι → ℝ, 0 ≤ ∑ r ∈ t, ∑ r' ∈ t, C r r' *
      ((∑ A ∈ s, W r A * y A) * ∑ A ∈ s, W r' A * y A)) (f : ι → F) :
    0 ≤ ∑ r ∈ t, ∑ r' ∈ t, C r r' *
      (⟪∑ A ∈ s, (W r A : ℂ) • f A, ∑ A ∈ s, (W r' A : ℂ) • f A⟫_ℂ).re := by
  classical
  let E : Submodule ℂ F := Submodule.span ℂ (s.image f : Set F)
  have hE : FiniteDimensional ℂ E := FiniteDimensional.span_finset ℂ _
  let e := stdOrthonormalBasis ℂ E
  have hmem : ∀ r, ∑ A ∈ s, (W r A : ℂ) • f A ∈ E := fun r =>
    Submodule.sum_mem _ fun A hA => Submodule.smul_mem _ _
      (Submodule.subset_span (by exact_mod_cast Finset.mem_image_of_mem f hA))
  have hin : ∀ r k, ⟪(e k : F), ∑ A ∈ s, (W r A : ℂ) • f A⟫_ℂ =
      ((∑ A ∈ s, W r A * (⟪(e k : F), f A⟫_ℂ).re : ℝ) : ℂ) +
        ((∑ A ∈ s, W r A * (⟪(e k : F), f A⟫_ℂ).im : ℝ) : ℂ) * I := fun r k => by
    rw [inner_sum]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [inner_smul_right]
    conv_lhs => rw [← Complex.re_add_im ⟪(e k : F), f A⟫_ℂ]
    ring
  have hre : ∀ r r', (⟪∑ A ∈ s, (W r A : ℂ) • f A, ∑ A ∈ s, (W r' A : ℂ) • f A⟫_ℂ).re =
      ∑ k, ((∑ A ∈ s, W r A * (⟪(e k : F), f A⟫_ℂ).re) *
          (∑ A ∈ s, W r' A * (⟪(e k : F), f A⟫_ℂ).re) +
        (∑ A ∈ s, W r A * (⟪(e k : F), f A⟫_ℂ).im) *
          (∑ A ∈ s, W r' A * (⟪(e k : F), f A⟫_ℂ).im)) := fun r r' => by
    have h := e.sum_inner_mul_inner ⟨_, hmem r⟩ ⟨_, hmem r'⟩
    simp only [Submodule.coe_inner] at h
    rw [← h, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← inner_conj_symm, hin r k, hin r' k]
    simp
  simp only [hre]
  have hsw : ∑ r ∈ t, ∑ r' ∈ t, C r r' *
      ∑ k, ((∑ A ∈ s, W r A * (⟪(e k : F), f A⟫_ℂ).re) *
          (∑ A ∈ s, W r' A * (⟪(e k : F), f A⟫_ℂ).re) +
        (∑ A ∈ s, W r A * (⟪(e k : F), f A⟫_ℂ).im) *
          (∑ A ∈ s, W r' A * (⟪(e k : F), f A⟫_ℂ).im)) =
      ∑ k, ((∑ r ∈ t, ∑ r' ∈ t, C r r' * ((∑ A ∈ s, W r A * (⟪(e k : F), f A⟫_ℂ).re) *
          (∑ A ∈ s, W r' A * (⟪(e k : F), f A⟫_ℂ).re))) +
        ∑ r ∈ t, ∑ r' ∈ t, C r r' * ((∑ A ∈ s, W r A * (⟪(e k : F), f A⟫_ℂ).im) *
          (∑ A ∈ s, W r' A * (⟪(e k : F), f A⟫_ℂ).im))) := by
    have h1 : ∀ r ∈ t, ∀ r' ∈ t, ∀ g g' : Fin (Module.finrank ℂ E) → ℝ,
        C r r' * ∑ k, (g k + g' k) = ∑ k, (C r r' * g k + C r r' * g' k) := fun r _ r' _ g g' => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_add _ _ _
    rw [Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun r' hr' => h1 r hr r' hr' _ _,
      Finset.sum_congr rfl fun r _ => Finset.sum_comm, Finset.sum_comm]
    simp only [Finset.sum_add_distrib]
  rw [hsw]
  exact Finset.sum_nonneg fun k _ => add_nonneg (hC _) (hC _)

/-- The integrated inner product of two finite linear combinations. -/
theorem integral_inner_sum {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (s : Finset ι) (t : Finset κ) (α : ι → ℝ) (β : κ → ℝ) (f : ι → Y → F) (g : κ → Y → F)
    (hf : ∀ i ∈ s, BddSM (f i)) (hg : ∀ k ∈ t, BddSM (g k)) :
    ∫ x, (⟪∑ i ∈ s, (α i : ℂ) • f i x, ∑ k ∈ t, (β k : ℂ) • g k x⟫_ℂ).re ∂μ =
      ∑ i ∈ s, ∑ k ∈ t, α i * β k * ∫ x, (⟪f i x, g k x⟫_ℂ).re ∂μ := by
  have hr : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z => by simp
  have h : ∀ x, (⟪∑ i ∈ s, (α i : ℂ) • f i x, ∑ k ∈ t, (β k : ℂ) • g k x⟫_ℂ).re =
      ∑ i ∈ s, ∑ k ∈ t, α i * β k * (⟪f i x, g k x⟫_ℂ).re := fun x => by
    rw [sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hr, hr, mul_assoc]
  simp only [h]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    · exact fun k hk => (((hf i hi).inner (hg k hk)).re.const_mul _).integrable μ
  · exact fun i hi => (BddSM.sum t fun k hk =>
      ((hf i hi).inner (hg k hk)).re.const_mul (α i * β k)).integrable μ

end Algebra

/-! ### Coefficients -/

section Coefficients

open Polynomial in
theorem reflect_pow_factor (u ε : ℝ) (hε : ε * ε = 1) (n : ℕ) :
    ((C u * X + C (ε * u)) ^ n).reflect n = C (ε ^ n) * (C u * X + C (ε * u)) ^ n ∧
      ((C u * X + C (ε * u)) ^ n).natDegree ≤ n := by
  have hd : (C u * X + C (ε * u)).natDegree ≤ 1 := natDegree_linear_le
  have h1 : (C u * X + C (ε * u)).reflect 1 = C ε * (C u * X + C (ε * u)) := by
    ext k
    rw [coeff_reflect]
    rcases k with _ | _ | k
    · simp [revAt_le]
      linear_combination (-u) * hε
    · simp only [zero_add]
      rw [revAt_le le_rfl]
      simp [coeff_C]
    · have : revAt 1 (k + 1 + 1) = k + 1 + 1 := revAt_eq_self_of_lt (by omega)
      rw [this]
      simp
  have hn : ∀ n : ℕ, ((C u * X + C (ε * u)) ^ n).natDegree ≤ n := fun n =>
    (natDegree_pow_le_of_le n hd).trans (by omega)
  refine ⟨?_, hn n⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, reflect_mul _ _ (hn n) hd, ih, h1,
      show C (ε ^ (n + 1)) = C (ε ^ n) * C ε by rw [pow_succ, C_mul]]
    ring

/-- Exchanging two equal charges changes the sign of the odd relative levels. -/
theorem coup_flip (u : ℝ) (z : ℕ) {T p : ℕ} (hp : p ≤ T) :
    coup u u z T (T - p) = (-1) ^ z * coup u u z T p := by
  unfold coup
  by_cases hz : z ≤ T
  · rw [ite_eq_left ⟨hz, Nat.sub_le _ _⟩, ite_eq_left ⟨hz, hp⟩, Nat.sub_sub_self hp]
    have hm : (Polynomial.C u * Polynomial.X - Polynomial.C u : Polynomial ℝ) =
        Polynomial.C u * Polynomial.X + Polynomial.C (-1 * u) := by
      simp [sub_eq_add_neg]
    have hq : (Polynomial.C u * Polynomial.X + Polynomial.C u : Polynomial ℝ) =
        Polynomial.C u * Polynomial.X + Polynomial.C (1 * u) := by simp
    obtain ⟨a1, a2⟩ := reflect_pow_factor u (-1) (by norm_num) z
    obtain ⟨b1, b2⟩ := reflect_pow_factor u 1 (by norm_num) (T - z)
    have h := Polynomial.reflect_mul _ _ a2 b2
    rw [a1, b1, Nat.add_sub_cancel' hz] at h
    have h2 := congrArg (fun P : Polynomial ℝ => P.coeff p) h
    simp only [Polynomial.coeff_reflect, Polynomial.revAt_le hp, one_pow, map_one, one_mul,
      mul_assoc, Polynomial.coeff_C_mul] at h2
    rw [hm, hq]
    simp only [one_mul] at h2 ⊢
    rw [h2, mul_comm ((T - p).factorial : ℝ)]
    ring
  · rw [ite_eq_right (fun h => hz h.1), ite_eq_right (fun h => hz h.1), mul_zero]

theorem coup_of_lt (u v : ℝ) {z T : ℕ} (h : T < z) (p : ℕ) : coup u v z T p = 0 :=
  ite_eq_right fun h' => absurd h'.1 (by omega)

theorem s2_flip (r : ℕ) (j k : ℕ) : s2 r (j + k) k = (-1) ^ r * s2 r (j + k) j := by
  have h := coup_flip (1 / √2) r (Nat.le_add_right j k)
  rwa [Nat.add_sub_cancel_left] at h

/-- The four-body coefficients with odd pair level are antisymmetric in the electrons. -/
theorem s4_flip (D : ℕ) {r : ℕ} (hr : Odd r) (p j k : ℕ) : s4 D r p k j = -s4 D r p j k := by
  unfold s4
  have h1 : k + j = j + k := add_comm _ _
  have h2 : p + k + j = p + j + k := by omega
  rw [h1, h2, s2_flip r j k, hr.neg_one_pow]
  split_ifs <;> ring

theorem s4_self (D : ℕ) {r : ℕ} (hr : Odd r) (p j : ℕ) : s4 D r p j j = 0 := by
  have h := s4_flip D hr p j j
  linarith

theorem half_sq : (1 / √2 : ℝ) ^ 2 + (1 / √2) ^ 2 = 1 := by
  rw [div_pow, Real.sq_sqrt two_pos.le]; norm_num

theorem third_sq : (1 / √3 : ℝ) ^ 2 + √(2 / 3) ^ 2 = 1 := by
  rw [div_pow, Real.sq_sqrt three_pos.le, Real.sq_sqrt (by norm_num)]; norm_num

/-- Completeness of the pair levels: the odd levels are complete on antisymmetric vectors. -/
theorem s2_odd_complete {N j j' : ℕ} (hj : j < N - j) (hj' : j' < N - j') :
    ∑ r ∈ range (N + 1), (if Odd r then 2 * (s2 r N j * s2 r N j') else 0) =
      if j = j' then 1 else 0 := by
  have h1 : ∀ r ∈ range (N + 1), (if Odd r then 2 * (s2 r N j * s2 r N j') else 0) =
      s2 r N j * s2 r N j' - s2 r N (N - j) * s2 r N j' := fun r _ => by
    have h := coup_flip (1 / √2) r (show j ≤ N by omega)
    change s2 r N (N - j) = (-1) ^ r * s2 r N j at h
    rw [h]
    rcases Nat.even_or_odd r with hr | hr
    · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hr), hr.neg_one_pow]; ring
    · rw [ite_eq_left hr, hr.neg_one_pow]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  have h2 := coup_complete half_sq N (show j ≤ N by omega) (show j' ≤ N by omega)
  have h3 := coup_complete half_sq N (show N - j ≤ N by omega) (show j' ≤ N by omega)
  rw [ite_eq_right (show ¬ N - j = j' by omega)] at h3
  change ∑ z ∈ range (N + 1), s2 z N j * s2 z N j' = _ at h2
  change ∑ z ∈ range (N + 1), s2 z N (N - j) * s2 z N j' = _ at h3
  rw [h2, h3, sub_zero]

theorem mem_triples {T : ℕ} {a : ℕ × ℕ × ℕ} :
    a ∈ JetSystem.triples T ↔ a.1 + a.2.1 + a.2.2 = T ∧ a.2.1 < a.2.2 := by
  simp only [JetSystem.triples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- The indices `(D, r)` of the four-body vectors with total level `T`. -/
def levels (T : ℕ) : Finset (Σ _ : ℕ, ℕ) := (range (T + 1)).sigma fun D => odds D

/-- Completeness of the four-body coefficients. -/
theorem s4_complete {T : ℕ} {a a' : ℕ × ℕ × ℕ} (ha : a ∈ JetSystem.triples T)
    (ha' : a' ∈ JetSystem.triples T) :
    ∑ k ∈ levels T, s4 k.1 k.2 a.1 a.2.1 a.2.2 * s4 k.1 k.2 a'.1 a'.2.1 a'.2.2 =
      if a = a' then 1 else 0 := by
  obtain ⟨p, j, k⟩ := a
  obtain ⟨p', j', k'⟩ := a'
  rw [mem_triples] at ha ha'
  simp only at ha ha' ⊢
  -- sum over the centre-of-pairs level first
  have h1 : ∑ x ∈ levels T, s4 x.1 x.2 p j k * s4 x.1 x.2 p' j' k' =
      ∑ x ∈ (range (T + 1)).sigma (fun r => range (T - r + 1)),
        (if Odd x.1 then 2 * (s2 x.1 (j + k) j * s2 x.1 (j' + k') j') *
          (s2 x.2 (T - x.1) p * s2 x.2 (T - x.1) p') else 0) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1 - x.2⟩) (fun x _ => ⟨x.1 + x.2, x.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨D, r⟩ hx
      simp only [levels, odds, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Finset.mem_Icc] at hx ⊢
      exact ⟨⟨by omega, by omega⟩, hx.2.2⟩
    · rintro ⟨r, m⟩ hx
      simp only [levels, odds, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Finset.mem_Icc] at hx ⊢
      have := hx.2.pos
      exact ⟨by omega, ⟨by omega, by omega⟩, hx.2⟩
    · rintro ⟨D, r⟩ hx
      simp only [levels, odds, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Finset.mem_Icc] at hx ⊢
      have : r + (D - r) = D := by omega
      rw [this]
    · rintro ⟨r, m⟩ hx
      simp only [add_tsub_cancel_left]
    · rintro ⟨D, r⟩ hx
      simp only [levels, odds, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Finset.mem_Icc] at hx ⊢
      have h2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt two_pos.le
      have c1 : r ≤ D := by omega
      have c2 : D ≤ p + j + k := by omega
      have c3 : D ≤ p' + j' + k' := by omega
      have e1 : p + j + k = T := ha.1
      have e2 : p' + j' + k' = T := ha'.1
      simp only [s4, e1, e2, c1, true_and, show D ≤ T by omega, and_true]
      by_cases q1 : r ≤ j + k
      · by_cases q2 : r ≤ j' + k'
        · rw [ite_eq_left q1, ite_eq_left q2]
          linear_combination (s2 r (j + k) j * s2 r (j' + k') j' *
            (s2 (D - r) (T - r) p * s2 (D - r) (T - r) p')) * h2
        · have h0 : s2 r (j' + k') j' = 0 := coup_of_lt _ _ (by omega) _
          rw [ite_eq_right q2, h0]; ring
      · have h0 : s2 r (j + k) j = 0 := coup_of_lt _ _ (by omega) _
        rw [ite_eq_right q1, h0]; ring
  -- the sum over the level of the second coupling
  have h2 : ∀ r ∈ range (T + 1), ∑ m ∈ range (T - r + 1),
      (if Odd r then 2 * (s2 r (j + k) j * s2 r (j' + k') j') *
          (s2 m (T - r) p * s2 m (T - r) p') else 0) =
      if p = p' then (if Odd r then 2 * (s2 r (j + k) j * s2 r (j' + k') j') else 0) else 0 := by
    intro r _
    by_cases hr : Odd r
    · simp only [ite_eq_left hr]
      rw [← Finset.mul_sum]
      by_cases q1 : r ≤ j + k
      · by_cases q2 : r ≤ j' + k'
        · have h := coup_complete half_sq (T - r) (show p ≤ T - r by omega)
            (show p' ≤ T - r by omega)
          change ∑ z ∈ range (T - r + 1), s2 z (T - r) p * s2 z (T - r) p' = _ at h
          rw [h]
          split_ifs <;> ring
        · have h0 : s2 r (j' + k') j' = 0 := coup_of_lt _ _ (by omega) _
          rw [h0]; simp
      · have h0 : s2 r (j + k) j = 0 := coup_of_lt _ _ (by omega) _
        rw [h0]; simp
    · simp [hr]
  rw [h1, Finset.sum_sigma, Finset.sum_congr rfl h2]
  by_cases hp : p = p'
  · subst hp
    have hN : j' + k' = j + k := by omega
    simp only [ite_true, hN]
    have h3 : ∑ r ∈ range (j + k + 1), (if Odd r then
        2 * (s2 r (j + k) j * s2 r (j + k) j') else 0) =
        ∑ r ∈ range (T + 1), (if Odd r then
          2 * (s2 r (j + k) j * s2 r (j + k) j') else 0) := by
      refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun r _ hr => ?_
      rw [Finset.mem_range] at hr
      have h0 : s2 r (j + k) j = 0 := coup_of_lt _ _ (by omega) _
      rw [h0]; simp
    rw [← h3, s2_odd_complete (by omega) (by omega)]
    refine if_congr ?_ rfl rfl
    simp only [Prod.mk.injEq, true_and]
    omega
  · simp only [ite_eq_right hp, Finset.sum_const_zero]
    rw [ite_eq_right]
    simp [hp]

/-- The range of the entries of a row. -/
theorem al_ne {R : Row} (hR : R ∈ rows) {p j : ℕ} (h : R.al p j ≠ 0) :
    p ≤ 7 ∧ j ≤ 8 ∧ R.t ≤ p + j ∧ p + j ≤ R.t + 8 :=
  row_range R hR p j fun h0 => h (by simp [Row.al, h0])

theorem row_t : ∀ R ∈ rows, R.t ≤ 7 := by decide

/-- Interchange of a sum over a list and a finite sum. -/
theorem list_sum_comm {α ι : Type*} (l : List α) (s : Finset ι) (f : α → ι → ℝ) :
    (l.map fun a => ∑ i ∈ s, f a i).sum = ∑ i ∈ s, (l.map fun a => f a i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

end Coefficients

/-! ### Operator fields -/

section Fields

variable (S : JetSystem)

theorem b_bdd (p : ℕ) (ψ : S.F) : BddSM fun x => S.b p x ψ :=
  (S.b_bddSM p).apply (BddSM.const ψ)

theorem cb_bdd (j p : ℕ) (ψ : S.F) : BddSM fun x => S.c j x (S.b p x ψ) :=
  (S.c_bddSM j).apply (b_bdd S p ψ)

theorem ccb_bdd (k j p : ℕ) (ψ : S.F) : BddSM fun x => S.c k x (S.c j x (S.b p x ψ)) :=
  (S.c_bddSM k).apply (cb_bdd S j p ψ)

theorem Xi_apply (T z : ℕ) (x : S.X) (ψ : S.F) :
    S.Xi T z x ψ = ∑ p ∈ range (T + 1), (s3 z T p : ℂ) • S.c (T - p) x (S.b p x ψ) := by
  simp only [JetSystem.Xi, _root_.sum_apply, _root_.smul_apply]
  rfl

theorem Om_apply (T D r : ℕ) (x : S.X) (ψ : S.F) :
    S.Om T D r x ψ = ∑ a ∈ JetSystem.triples T,
      (s4 D r a.1 a.2.1 a.2.2 : ℂ) • S.c a.2.2 x (S.c a.2.1 x (S.b a.1 x ψ)) := by
  simp only [JetSystem.Om, _root_.sum_apply, _root_.smul_apply]
  rfl

theorem Xi_bdd (T z : ℕ) (ψ : S.F) : BddSM fun x => S.Xi T z x ψ := by
  simp only [Xi_apply]
  exact BddSM.sum _ fun p _ => (cb_bdd S (T - p) p ψ).const_smul _

theorem Om_bdd (T D r : ℕ) (ψ : S.F) : BddSM fun x => S.Om T D r x ψ := by
  simp only [Om_apply]
  exact BddSM.sum _ fun a _ => (ccb_bdd S a.2.2 a.2.1 a.1 ψ).const_smul _

/-- An electron and a pair in terms of the relative levels. -/
theorem cb_expand {T p : ℕ} (hp : p ≤ T) (x : S.X) (ψ : S.F) :
    S.c (T - p) x (S.b p x ψ) = ∑ z ∈ range (T + 1), (s3 z T p : ℂ) • S.Xi T z x ψ := by
  simp only [Xi_apply]
  exact (expand (range (T + 1)) (range (T + 1)) (fun z p => s3 z T p)
    (fun p => S.c (T - p) x (S.b p x ψ)) (Finset.mem_range.mpr (by omega)) fun p' hp' =>
      coup_complete third_sq T hp (by rw [Finset.mem_range] at hp'; omega)).symm

/-- Two electrons and a pair in terms of the relative levels. -/
theorem ccb_expand {T p j k : ℕ} (hT : p + j + k = T) (x : S.X) (ψ : S.F) :
    S.c k x (S.c j x (S.b p x ψ)) =
      ∑ l ∈ levels T, (s4 l.1 l.2 p j k : ℂ) • S.Om T l.1 l.2 x ψ := by
  have key : ∀ j k : ℕ, p + j + k = T → j < k → S.c k x (S.c j x (S.b p x ψ)) =
      ∑ l ∈ levels T, (s4 l.1 l.2 p j k : ℂ) • S.Om T l.1 l.2 x ψ := fun j k hT hjk => by
    have ha : (p, j, k) ∈ JetSystem.triples T := mem_triples.mpr ⟨hT, hjk⟩
    simp only [Om_apply]
    exact (expand (JetSystem.triples T) (levels T)
      (fun l a => s4 l.1 l.2 a.1 a.2.1 a.2.2)
      (fun a => S.c a.2.2 x (S.c a.2.1 x (S.b a.1 x ψ))) ha fun a' ha' => s4_complete ha ha').symm
  have hodd : ∀ l ∈ levels T, Odd l.2 := fun l hl => by
    simp only [levels, odds, Finset.mem_sigma, Finset.mem_filter] at hl
    exact hl.2.2
  rcases lt_trichotomy j k with h | h | h
  · exact key j k hT h
  · subst h
    rw [S.c_sq_apply]
    refine (Finset.sum_eq_zero fun l hl => ?_).symm
    rw [s4_self _ (hodd l hl), Complex.ofReal_zero, zero_smul]
  · rw [S.c_anti_apply k j, key k j (by omega) h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [s4_flip _ (hodd l hl), Complex.ofReal_neg, neg_smul, neg_neg]

/-- One relative level is bounded by the sum over the uncoupled basis, three-body case. -/
theorem Xi_norm_le {T z : ℕ} (hz : z ≤ T) (x : S.X) (ψ : S.F) :
    ‖S.Xi T z x ψ‖ ^ 2 ≤ ∑ p ∈ range (T + 1), ‖S.c (T - p) x (S.b p x ψ)‖ ^ 2 := by
  rw [← parseval (range (T + 1)) (range (T + 1)) (fun z p => s3 z T p)
    (fun p => S.c (T - p) x (S.b p x ψ)) fun p hp p' hp' => by
      rw [Finset.mem_range] at hp hp'
      exact coup_complete third_sq T (by omega) (by omega)]
  simp only [← Xi_apply]
  exact Finset.single_le_sum (f := fun z => ‖S.Xi T z x ψ‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_range.mpr (by omega))

/-- All pair levels at one relative level are bounded by the sum over the uncoupled basis,
four-body case. -/
theorem Om_norm_le {T D : ℕ} (hD : D ≤ T) (x : S.X) (ψ : S.F) :
    ∑ r ∈ odds D, ‖S.Om T D r x ψ‖ ^ 2 ≤
      ∑ a ∈ JetSystem.triples T, ‖S.c a.2.2 x (S.c a.2.1 x (S.b a.1 x ψ))‖ ^ 2 := by
  rw [← parseval (JetSystem.triples T) (levels T) (fun l a => s4 l.1 l.2 a.1 a.2.1 a.2.2)
    (fun a => S.c a.2.2 x (S.c a.2.1 x (S.b a.1 x ψ))) fun a ha a' ha' => s4_complete ha ha']
  simp only [← Om_apply]
  rw [levels, Finset.sum_sigma]
  exact Finset.single_le_sum (f := fun D => ∑ r ∈ odds D, ‖S.Om T D r x ψ‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))

theorem integral_sq_nonneg {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (f : Y → S.F) :
    0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _

theorem r3_nonneg (z : ℕ) (ψ : S.F) : 0 ≤ S.r3 z ψ :=
  mul_nonneg (by norm_num) (integral_sq_nonneg S _ _)

theorem r3_zero {z : ℕ} (hz : z = 0 ∨ z = 1 ∨ z = 3) (ψ : S.F) : S.r3 z ψ = 0 := by
  simp [JetSystem.r3, S.Xi_zero hz]

/-- The integrated inner product of two four-body annihilators. -/
def G4 (D r s : ℕ) (ψ : S.F) : ℝ := ∫ x, (⟪S.Om D D r x ψ, S.Om D D s x ψ⟫_ℂ).re ∂S.μ

theorem G4_diag (D r : ℕ) (ψ : S.F) : G4 S D r r ψ = ∫ x, ‖S.Om D D r x ψ‖ ^ 2 ∂S.μ := by
  simp only [G4, S.re_inner_self]

theorem G4_diag_nonneg (D r : ℕ) (ψ : S.F) : 0 ≤ G4 S D r r ψ := by
  rw [G4_diag]; exact integral_sq_nonneg S _ _

end Fields

/-! ### Integrals of finite sums -/

section Integrals

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- A bounded, strongly measurable function with a given integral. -/
def HasInt (μ : Measure Y) (g : Y → ℝ) (v : ℝ) : Prop := BddSM g ∧ ∫ x, g x ∂μ = v

theorem HasInt.of {g : Y → ℝ} (hg : BddSM g) : HasInt μ g (∫ x, g x ∂μ) := ⟨hg, rfl⟩

theorem HasInt.const_mul {g : Y → ℝ} {v : ℝ} (r : ℝ) (h : HasInt μ g v) :
    HasInt μ (fun x => r * g x) (r * v) :=
  ⟨h.1.const_mul r, by rw [integral_const_mul, h.2]⟩

theorem HasInt.add [IsFiniteMeasure μ] {g g' : Y → ℝ} {v v' : ℝ} (h : HasInt μ g v)
    (h' : HasInt μ g' v') : HasInt μ (fun x => g x + g' x) (v + v') :=
  ⟨h.1.add h'.1, by rw [integral_add (h.1.integrable μ) (h'.1.integrable μ), h.2, h'.2]⟩

theorem HasInt.sum [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι) {g : ι → Y → ℝ} {v : ι → ℝ}
    (h : ∀ i ∈ s, HasInt μ (g i) (v i)) :
    HasInt μ (fun x => ∑ i ∈ s, g i x) (∑ i ∈ s, v i) :=
  ⟨BddSM.sum s fun i hi => (h i hi).1, by
    rw [integral_finsetSum _ fun i hi => (h i hi).1.integrable μ]
    exact Finset.sum_congr rfl fun i hi => (h i hi).2⟩

end Integrals

/-! ### Bounds by the energy -/

section Bounds

variable {S : ℕ → JetSystem} (hS : AsymptoticallyPlanar S)

include hS

theorem b_le (p : ℕ) :
    LeSm S (fun n ψ => ∫ x, ‖(S n).b p x ψ‖ ^ 2 ∂(S n).μ) (fun n ψ => 1 / 2 * (S n).h ψ) := by
  have h : Close S (fun n ψ => 2 * ∫ x, ‖(S n).b p x ψ‖ ^ 2 ∂(S n).μ) (fun n ψ => (S n).h ψ) :=
    pair_level hS p
  refine LeSm.trans (LeSm.of_le fun n ψ => ?_) (h.le.const_mul (r := 1 / 2) (by norm_num))
  exact le_of_eq (by ring)

/-- An additional annihilator does not increase the bound. -/
theorem c_le (j : ℕ) {f : ∀ n, (S n).F → (S n).X → (S n).F} (hf : ∀ n ψ, BddSM (f n ψ))
    (h : LeSm S (fun n ψ => ∫ x, ‖f n ψ x‖ ^ 2 ∂(S n).μ) (fun n ψ => 1 / 2 * (S n).h ψ)) :
    LeSm S (fun n ψ => ∫ x, ‖(S n).c j x (f n ψ x)‖ ^ 2 ∂(S n).μ)
      (fun n ψ => 1 / 2 * (S n).h ψ) := by
  intro ε hε
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 3 * δ ≤ ε :=
    ⟨min 1 (ε / 3), lt_min one_pos (by positivity), min_le_left _ _,
      by linarith [min_le_right 1 (ε / 3)]⟩
  filter_upwards [h δ hδ, jets_orthonormal hS j j δ hδ] with n h1 h2 ψ
  have hc : ∀ x φ, ‖(S n).c j x φ‖ ^ 2 ≤ (1 + δ) * ‖φ‖ ^ 2 := fun x φ => by
    have h3 : ‖(S n).c j x φ‖ ≤ ‖(S n).u j x‖ * ‖φ‖ :=
      ((S n).c j x).le_of_opNorm_le ((S n).norm_a_le _) φ
    have h4 : ‖(S n).u j x‖ ^ 2 ≤ 1 + δ := by
      have h5 := h2 x
      rw [ite_eq_left rfl] at h5
      have h6 : ((S n).KU j j x x).re = ‖(S n).u j x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
      have h7 := (Complex.abs_re_le_norm _).trans h5
      rw [Complex.sub_re, h6, Complex.one_re] at h7
      linarith [(abs_le.mp h7).2]
    calc ‖(S n).c j x φ‖ ^ 2 ≤ (‖(S n).u j x‖ * ‖φ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = ‖(S n).u j x‖ ^ 2 * ‖φ‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
  have h3 : ∫ x, ‖(S n).c j x (f n ψ x)‖ ^ 2 ∂(S n).μ ≤
      (1 + δ) * ∫ x, ‖f n ψ x‖ ^ 2 ∂(S n).μ := by
    rw [← integral_const_mul]
    exact integral_mono ((((S n).c_bddSM j).apply (hf n ψ)).norm_sq.integrable _)
      (((hf n ψ).norm_sq.const_mul _).integrable _) fun x => hc x _
  have h4 := h1 ψ
  have h5 := h_nonneg (S n) ψ
  have h6 : (1 + δ) * ∫ x, ‖f n ψ x‖ ^ 2 ∂(S n).μ ≤
      (1 + δ) * (1 / 2 * (S n).h ψ + δ * (S n).h ψ) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have h7 : (1 + δ) * (1 / 2 + δ) ≤ 1 / 2 + ε := by nlinarith
  calc _ ≤ _ := h3.trans h6
    _ = (1 + δ) * (1 / 2 + δ) * (S n).h ψ := by ring
    _ ≤ (1 / 2 + ε) * (S n).h ψ := mul_le_mul_of_nonneg_right h7 h5
    _ = _ := by ring

theorem cb_le (j p : ℕ) :
    LeSm S (fun n ψ => ∫ x, ‖(S n).c j x ((S n).b p x ψ)‖ ^ 2 ∂(S n).μ)
      (fun n ψ => 1 / 2 * (S n).h ψ) :=
  c_le hS j (fun n ψ => b_bdd (S n) p ψ) (b_le hS p)

theorem ccb_le (k j p : ℕ) :
    LeSm S (fun n ψ => ∫ x, ‖(S n).c k x ((S n).c j x ((S n).b p x ψ))‖ ^ 2 ∂(S n).μ)
      (fun n ψ => 1 / 2 * (S n).h ψ) :=
  c_le hS k (fun n ψ => cb_bdd (S n) j p ψ) (cb_le hS j p)

/-- The three-body form of one relative level. -/
theorem r3_le (z : ℕ) :
    LeSm S (fun n ψ => (S n).r3 z ψ) (fun n ψ => 3 / 2 * ((z : ℝ) + 1) * (S n).h ψ) := by
  have h1 : ∀ n ψ, (S n).r3 z ψ ≤
      3 * ∑ p ∈ range (z + 1), ∫ x, ‖(S n).c (z - p) x ((S n).b p x ψ)‖ ^ 2 ∂(S n).μ := by
    intro n ψ
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← integral_finsetSum _ fun p _ => (cb_bdd (S n) (z - p) p ψ).norm_sq.integrable _]
    exact integral_mono ((Xi_bdd (S n) z z ψ).norm_sq.integrable _)
      ((BddSM.sum _ fun p _ => (cb_bdd (S n) (z - p) p ψ).norm_sq).integrable _)
      fun x => Xi_norm_le (S n) le_rfl x ψ
  refine (LeSm.of_le h1).trans (((LeSm.sum _ fun p _ =>
    cb_le hS (z - p) p).const_mul (by norm_num)).trans (LeSm.of_le fun n ψ => ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

/-- The four-body forms of one relative level. -/
theorem G4_le (D : ℕ) :
    LeSm S (fun n ψ => ∑ r ∈ odds D, G4 (S n) D r r ψ)
      (fun n ψ => (JetSystem.triples D).card / 2 * (S n).h ψ) := by
  have h1 : ∀ n ψ, ∑ r ∈ odds D, G4 (S n) D r r ψ ≤ ∑ a ∈ JetSystem.triples D,
      ∫ x, ‖(S n).c a.2.2 x ((S n).c a.2.1 x ((S n).b a.1 x ψ))‖ ^ 2 ∂(S n).μ := by
    intro n ψ
    simp only [G4_diag]
    rw [← integral_finsetSum _ fun r _ => (Om_bdd (S n) D D r ψ).norm_sq.integrable _,
      ← integral_finsetSum _ fun a _ => (ccb_bdd (S n) a.2.2 a.2.1 a.1 ψ).norm_sq.integrable _]
    exact integral_mono
      ((BddSM.sum _ fun r _ => (Om_bdd (S n) D D r ψ).norm_sq).integrable _)
      ((BddSM.sum _ fun a _ => (ccb_bdd (S n) a.2.2 a.2.1 a.1 ψ).norm_sq).integrable _)
      fun x => Om_norm_le (S n) le_rfl x ψ
  refine (LeSm.of_le h1).trans ((LeSm.sum _ fun a _ =>
    ccb_le hS a.2.2 a.2.1 a.1).trans (LeSm.of_le fun n ψ => ?_))
  rw [Finset.sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- The inner products of the jets at one point may be replaced by the identity matrix. -/
theorem KU_close (i l j p k q : ℕ) :
    Close S (fun n ψ => ∫ x, ((S n).KU i l x x *
        ⟪(S n).c j x ((S n).b p x ψ), (S n).c k x ((S n).b q x ψ)⟫_ℂ).re ∂(S n).μ)
      (fun n ψ => if i = l then
        ∫ x, (⟪(S n).c j x ((S n).b p x ψ), (S n).c k x ((S n).b q x ψ)⟫_ℂ).re ∂(S n).μ
        else 0) := by
  intro ε hε
  filter_upwards [jets_orthonormal hS i l ε hε, cb_le hS j p (1 / 2) (by norm_num),
    cb_le hS k q (1 / 2) (by norm_num)] with n h1 h2 h3 ψ
  have hf := cb_bdd (S n) j p ψ
  have hg := cb_bdd (S n) k q ψ
  have hK : BddSM fun x => (S n).KU i l x x := ((S n).u_bddSM i).inner ((S n).u_bddSM l)
  have e1 : (if i = l then
      ∫ x, (⟪(S n).c j x ((S n).b p x ψ), (S n).c k x ((S n).b q x ψ)⟫_ℂ).re ∂(S n).μ else 0) =
      ∫ x, ((if i = l then (1 : ℂ) else 0) *
        ⟪(S n).c j x ((S n).b p x ψ), (S n).c k x ((S n).b q x ψ)⟫_ℂ).re ∂(S n).μ := by
    split_ifs <;> simp
  rw [e1, ← integral_sub ((hK.mul (hf.inner hg)).re.integrable _)
    (((BddSM.const _).mul (hf.inner hg)).re.integrable _)]
  have h4 : ∀ x, ‖((S n).KU i l x x *
        ⟪(S n).c j x ((S n).b p x ψ), (S n).c k x ((S n).b q x ψ)⟫_ℂ).re -
      ((if i = l then (1 : ℂ) else 0) *
        ⟪(S n).c j x ((S n).b p x ψ), (S n).c k x ((S n).b q x ψ)⟫_ℂ).re‖ ≤
      ε / 2 * (‖(S n).c j x ((S n).b p x ψ)‖ ^ 2 + ‖(S n).c k x ((S n).b q x ψ)‖ ^ 2) := by
    intro x
    rw [← Complex.sub_re, ← sub_mul]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    have h5 := norm_inner_le_norm (𝕜 := ℂ) ((S n).c j x ((S n).b p x ψ))
      ((S n).c k x ((S n).b q x ψ))
    have h6 := two_mul_le_add_sq ‖(S n).c j x ((S n).b p x ψ)‖ ‖(S n).c k x ((S n).b q x ψ)‖
    calc _ ≤ ε * (‖(S n).c j x ((S n).b p x ψ)‖ * ‖(S n).c k x ((S n).b q x ψ)‖) :=
          mul_le_mul (h1 x) h5 (norm_nonneg _) hε.le
      _ ≤ _ := by nlinarith
  have h5 := norm_integral_le_of_norm_le
    (((hf.norm_sq.add hg.norm_sq).const_mul (ε / 2)).integrable (S n).μ)
    (Eventually.of_forall h4)
  rw [integral_const_mul, integral_add (hf.norm_sq.integrable _) (hg.norm_sq.integrable _)] at h5
  rw [← Real.norm_eq_abs]
  refine h5.trans ?_
  have h6 := h2 ψ
  have h7 := h3 ψ
  nlinarith

end Bounds

/-! ### The three-body part -/

section ThreeBody

/-- The partial sums of a row in terms of its entries. -/
theorem X_eq {R : Row} (hR : R ∈ rows) (z T : ℕ) :
    R.X z T = ∑ p ∈ range 8, ∑ j ∈ range 9, if p + j = T then R.al p j * s3 z T p else 0 := by
  have h1 : ∀ p, ∑ j ∈ range 9, (if p + j = T then R.al p j * s3 z T p else 0) =
      if p ≤ T then R.al p (T - p) * s3 z T p else 0 := fun p => by
    by_cases hp : p ≤ T
    · rw [ite_eq_left hp]
      by_cases hj : T - p < 9
      · rw [Finset.sum_eq_single_of_mem (T - p) (Finset.mem_range.mpr hj) fun j _ hj' =>
          ite_eq_right (by omega), ite_eq_left (by omega)]
      · have h0 : R.al p (T - p) = 0 := by
          by_contra h
          have := al_ne hR h
          omega
        rw [h0, zero_mul]
        refine Finset.sum_eq_zero fun j hj' => ite_eq_right ?_
        rw [Finset.mem_range] at hj'
        omega
    · rw [ite_eq_right hp]
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
  simp only [h1]
  have h2 : ∑ p ∈ range 8, (if p ≤ T then R.al p (T - p) * s3 z T p else 0) =
      ∑ p ∈ range (T + 9), if p ≤ T then R.al p (T - p) * s3 z T p else 0 := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun p _ hp => ?_
    have h0 : R.al p (T - p) = 0 := by
      by_contra h
      have := al_ne hR h
      rw [Finset.mem_range] at hp
      omega
    rw [h0, zero_mul, ite_self]
  have h3 : ∑ p ∈ range (T + 1), (if p ≤ T then R.al p (T - p) * s3 z T p else 0) =
      ∑ p ∈ range (T + 9), if p ≤ T then R.al p (T - p) * s3 z T p else 0 := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun p _ hp => ?_
    rw [Finset.mem_range] at hp
    exact ite_eq_right (by omega)
  rw [h2, ← h3, Row.X]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_range] at hp
  rw [ite_eq_left (by omega)]

/-- The three-body trace of one row in terms of its entries. -/
theorem row_e3 {R : Row} (hR : R ∈ rows) (z : ℕ) :
    ∑ T ∈ range 16, (2 * R.lam * s3 z T R.t * R.X z T + R.X z T ^ 2) =
      ∑ p ∈ range 8, ∑ j ∈ range 9, 2 * R.lam * R.al p j *
        (s3 z (p + j) R.t * s3 z (p + j) p) +
      ∑ p ∈ range 8, ∑ j ∈ range 9, ∑ q ∈ range 8, ∑ h ∈ range 9, R.al p j * R.al q h *
        (if p + j - R.t = q + h - R.t then s3 z (p + j) p * s3 z (q + h) q else 0) := by
  rw [Finset.sum_add_distrib]
  congr 1
  · simp only [X_eq hR, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hp hj
    rw [Finset.sum_eq_single_of_mem (p + j) (Finset.mem_range.mpr (by omega)) fun T _ hT => by
      rw [ite_eq_right (Ne.symm hT), mul_zero], ite_eq_left rfl]
    ring
  · simp only [X_eq hR, pow_two, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [Finset.mem_range] at hp hj hq hh
    rw [Finset.sum_eq_single_of_mem (p + j) (Finset.mem_range.mpr (by omega)) fun T _ hT => by
      rw [ite_eq_right (Ne.symm hT), zero_mul], ite_eq_left rfl]
    by_cases h1 : R.al p j = 0
    · rw [h1]; ring
    by_cases h2 : R.al q h = 0
    · rw [h2]; simp
    have h3 := al_ne hR h1
    have h4 := al_ne hR h2
    by_cases h5 : p + j = q + h
    · rw [ite_eq_left h5.symm, ite_eq_left (by omega), h5]; ring
    · rw [ite_eq_right (Ne.symm h5), ite_eq_right (by omega)]; ring

theorem K3_eq (S : JetSystem) (ψ : S.F) : S.K3 ψ = (rows.map fun R => 2 *
    (∑ p ∈ range 8, ∑ j ∈ range 9, 2 * R.lam * R.al p j *
      ∫ x, (⟪S.c (p + j - R.t) x (S.b R.t x ψ), S.c j x (S.b p x ψ)⟫_ℂ).re ∂S.μ
    + ∑ p ∈ range 8, ∑ j ∈ range 9, ∑ q ∈ range 8, ∑ h ∈ range 9, R.al p j * R.al q h *
      ∫ x, (S.KU (p + j - R.t) (q + h - R.t) x x *
        ⟪S.c j x (S.b p x ψ), S.c h x (S.b q x ψ)⟫_ℂ).re ∂S.μ)).sum := by
  unfold JetSystem.K3
  refine congrArg List.sum (List.map_congr_left fun R _ => congrArg (fun r : ℝ => 2 * r) ?_)
  exact ((HasInt.sum _ fun p _ => HasInt.sum _ fun j _ =>
    (HasInt.of ((cb_bdd S _ _ ψ).inner (cb_bdd S _ _ ψ)).re).const_mul _).add
    (HasInt.sum _ fun p _ => HasInt.sum _ fun j _ => HasInt.sum _ fun q _ => HasInt.sum _ fun h _ =>
      (HasInt.of (((S.u_bddSM _).inner (S.u_bddSM _)).mul
        ((cb_bdd S _ _ ψ).inner (cb_bdd S _ _ ψ))).re).const_mul _)).2

variable {S : ℕ → JetSystem} (hS : AsymptoticallyPlanar S)

include hS

/-- The integrated inner products of the uncoupled three-body annihilators. -/
theorem three_pair {T p q : ℕ} (hp : p ≤ T) (hq : q ≤ T) (hT : T ≤ 15) :
    Close S (fun n ψ => ∫ x, (⟪(S n).c (T - p) x ((S n).b p x ψ),
        (S n).c (T - q) x ((S n).b q x ψ)⟫_ℂ).re ∂(S n).μ)
      (fun n ψ => ∑ z ∈ range 16, s3 z T p * s3 z T q * (1 / 3 * (S n).r3 z ψ)) := by
  have h1 : Close S (fun n ψ => ∫ x, (⟪(S n).c (T - p) x ((S n).b p x ψ),
        (S n).c (T - q) x ((S n).b q x ψ)⟫_ℂ).re ∂(S n).μ)
      (fun n ψ => ∑ z ∈ range (T + 1), ∑ z' ∈ range (T + 1), s3 z T p * s3 z' T q *
        ∫ x, (⟪(S n).Xi T z x ψ, (S n).Xi T z' x ψ⟫_ℂ).re ∂(S n).μ) := by
    refine Close.of_eq fun n ψ => ?_
    rw [← integral_inner_sum (S n).μ (range (T + 1)) (range (T + 1)) (fun z => s3 z T p)
      (fun z => s3 z T q) (fun z x => (S n).Xi T z x ψ) (fun z x => (S n).Xi T z x ψ)
      (fun z _ => Xi_bdd _ _ _ _) (fun z _ => Xi_bdd _ _ _ _)]
    simp only [← cb_expand (S n) hp, ← cb_expand (S n) hq]
  refine h1.trans ((Close.sum _ fun z hz => Close.sum _ fun z' hz' => Close.const_mul _
    (Q := fun n ψ => if z = z' then ∫ x, ‖(S n).Xi z z x ψ‖ ^ 2 ∂(S n).μ else 0)
    (average3 hS (Nat.lt_succ_iff.mp (Finset.mem_range.mp hz))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hz')))).trans (Close.of_eq fun n ψ => ?_))
  have h2 : ∑ z ∈ range (T + 1), s3 z T p * s3 z T q * (1 / 3 * (S n).r3 z ψ) =
      ∑ z ∈ range 16, s3 z T p * s3 z T q * (1 / 3 * (S n).r3 z ψ) := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun z _ hz => ?_
    rw [Finset.mem_range] at hz
    have h0 : s3 z T p = 0 := coup_of_lt _ _ (by omega) _
    rw [h0, zero_mul, zero_mul]
  rw [← h2]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.sum_eq_single_of_mem z hz fun z' _ hz' => by
    rw [ite_eq_right (Ne.symm hz'), mul_zero], ite_eq_left rfl, JetSystem.r3]
  ring

/-- The three-body part of the comparison form. -/
theorem K3_close : Close S (fun n ψ => (S n).K3 ψ)
    (fun n ψ => ∑ z ∈ range 16, 2 / 3 * e3 z * (S n).r3 z ψ) := by
  refine (Close.of_eq fun n ψ => K3_eq (S n) ψ).trans ?_
  refine (Close.list_sum rows (Q := fun R n ψ => 2 *
    (∑ p ∈ range 8, ∑ j ∈ range 9, 2 * R.lam * R.al p j *
      ∑ z ∈ range 16, s3 z (p + j) R.t * s3 z (p + j) p * (1 / 3 * (S n).r3 z ψ)
    + ∑ p ∈ range 8, ∑ j ∈ range 9, ∑ q ∈ range 8, ∑ h ∈ range 9, R.al p j * R.al q h *
      if p + j - R.t = q + h - R.t then
        ∑ z ∈ range 16, s3 z (p + j) p * s3 z (q + h) q * (1 / 3 * (S n).r3 z ψ) else 0))
    fun R hR => Close.const_mul 2 (Close.add ?_ ?_)).trans (Close.of_eq fun n ψ => ?_)
  · refine Close.sum _ fun p hp => Close.sum _ fun j hj => Close.const_mul' _ fun h0 => ?_
    have h1 := al_ne hR (right_ne_zero_of_mul h0)
    have h2 := row_t R hR
    have h3 := three_pair hS (T := p + j) (p := R.t) (q := p) (by omega) (by omega) (by omega)
    simpa only [Nat.add_sub_cancel_left] using h3
  · refine Close.sum _ fun p hp => Close.sum _ fun j hj => Close.sum _ fun q hq =>
      Close.sum _ fun h hh => Close.const_mul' _ fun h0 => ?_
    have h1 := al_ne hR (left_ne_zero_of_mul h0)
    have h2 := al_ne hR (right_ne_zero_of_mul h0)
    have h3 := row_t R hR
    refine (KU_close hS _ _ j p h q).trans ?_
    by_cases h4 : p + j - R.t = q + h - R.t
    · simp only [ite_eq_left h4]
      have h5 : q + h = p + j := by omega
      have h6 := three_pair hS (T := p + j) (p := p) (q := q) (by omega) (by omega) (by omega)
      rw [h5]
      have h7 : p + j - q = h := by omega
      simpa only [Nat.add_sub_cancel_left, h7] using h6
    · simp only [ite_eq_right h4]
      exact Close.of_eq fun _ _ => rfl
  · have h1 : ∀ R ∈ rows, 2 *
        (∑ p ∈ range 8, ∑ j ∈ range 9, 2 * R.lam * R.al p j *
          ∑ z ∈ range 16, s3 z (p + j) R.t * s3 z (p + j) p * (1 / 3 * (S n).r3 z ψ)
        + ∑ p ∈ range 8, ∑ j ∈ range 9, ∑ q ∈ range 8, ∑ h ∈ range 9, R.al p j * R.al q h *
          if p + j - R.t = q + h - R.t then
            ∑ z ∈ range 16, s3 z (p + j) p * s3 z (q + h) q * (1 / 3 * (S n).r3 z ψ) else 0) =
        ∑ z ∈ range 16, (∑ T ∈ range 16, (2 * R.lam * s3 z T R.t * R.X z T + R.X z T ^ 2)) *
          (2 / 3 * (S n).r3 z ψ) := fun R hR => by
      simp only [row_e3 hR, add_mul]
      rw [Finset.sum_add_distrib, mul_add]
      congr 1
      · simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm (s := range 16)]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm (s := range 16)]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => ?_
        ring
      · simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm (s := range 16)]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm (s := range 16)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm (s := range 16)]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm (s := range 16)]
        refine Finset.sum_congr rfl fun h _ => ?_
        split_ifs
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          ring
        · simp
    rw [List.map_congr_left h1, list_sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [List.sum_map_mul_right, e3]
    ring

/-- The three-body part of the comparison form is bounded by the lowest levels of `T3`. -/
theorem K3_le : LeSm S (fun n ψ => (S n).K3 ψ)
    (fun n ψ => ∑ z ∈ range 16, q3 z * (S n).r3 z ψ) := by
  refine (K3_close hS).le.trans (LeSm.of_le fun n ψ => Finset.sum_le_sum fun z hz => ?_)
  by_cases h : z = 0 ∨ z = 1 ∨ z = 3
  · rw [r3_zero (S n) h, mul_zero, mul_zero]
  · refine mul_le_mul_of_nonneg_right ?_ (r3_nonneg (S n) z ψ)
    linarith [cert3 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)) h]

/-- The odd levels above fifteen cost at most the tail. -/
theorem tail_term {z : ℕ} (hz : 1 ≤ z) :
    LeSm S (fun n ψ => -(q3 z * (S n).r3 z ψ)) (fun n ψ =>
      (if Odd z then 3 / 2 * ((z : ℝ) + 1) * ((3 * z - 1) * (1 / 2) ^ z) else 0) *
        (S n).h ψ) := by
  have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have h0 : (0 : ℝ) ≤ (3 * z - 1) * (1 / 2) ^ z := mul_nonneg (by linarith) (by positivity)
  have hs : (-1 / 2 : ℝ) ^ z = (-1) ^ z * (1 / 2) ^ z := by rw [← mul_pow]; norm_num
  rcases Nat.even_or_odd z with h | h
  · refine LeSm.of_le fun n ψ => ?_
    rw [ite_eq_right (Nat.not_odd_iff_even.mpr h), zero_mul, q3, hs, h.neg_one_pow, one_mul]
    linarith [mul_nonneg h0 (r3_nonneg (S n) z ψ)]
  · refine LeSm.trans (LeSm.of_le fun n ψ => ?_) (((r3_le hS z).const_mul h0).trans
      (LeSm.of_le fun n ψ => ?_))
    · rw [q3, hs, h.neg_one_pow]
      exact le_of_eq (by ring)
    · rw [ite_eq_left h]
      exact le_of_eq (by ring)

/-- Lower bound for the three-body part of the square. -/
theorem T3_ge : LeSm S (fun n ψ => ∑ z ∈ range 16, q3 z * (S n).r3 z ψ)
    (fun n ψ => (S n).T3 ψ + 61 / 4096 * (S n).h ψ) := by
  intro ε hε
  obtain ⟨J₀, hJ₀⟩ := three_body hS (ε / 2) (half_pos hε)
  obtain ⟨J, hJ, hJ15⟩ : ∃ J, J₀ ≤ J ∧ 15 ≤ J := ⟨max J₀ 15, le_max_left _ _, le_max_right _ _⟩
  have h1 := LeSm.sum (Ico 16 (J + 1)) (fun z hz => tail_term hS (z := z)
    (by rw [Finset.mem_Ico] at hz; omega)) (ε / 2) (half_pos hε)
  filter_upwards [h1, hJ₀ J hJ] with n h2 h3 ψ
  have h4 := h2 ψ
  have h5 := (abs_le.mp (h3 ψ)).1
  have h6 := Finset.sum_range_add_sum_Ico (fun z => q3 z * (S n).r3 z ψ)
    (show 16 ≤ J + 1 by omega)
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_filter] at h4
  have h7 : (Ico 16 (J + 1)).filter Odd = (Icc 16 J).filter Odd := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff]
  rw [h7] at h4
  have h8 := mul_le_mul_of_nonneg_right (tail_sum J) (h_nonneg (S n) ψ)
  linarith

end ThreeBody

/-! ### The four-body part -/

section FourBody

theorem K4_eq (S : JetSystem) (ψ : S.F) : S.K4 ψ = (rows.map fun R => -2 *
    ∑ p ∈ range 8, ∑ j ∈ range 9, ∑ q ∈ range 8, ∑ h ∈ range 9, R.al p j * R.al q h *
      ∫ x, (⟪S.c (q + h - R.t) x (S.c j x (S.b p x ψ)),
        S.c (p + j - R.t) x (S.c h x (S.b q x ψ))⟫_ℂ).re ∂S.μ).sum := by
  unfold JetSystem.K4
  refine congrArg List.sum (List.map_congr_left fun R _ => congrArg (fun r : ℝ => -2 * r) ?_)
  exact (HasInt.sum _ fun p _ => HasInt.sum _ fun j _ => HasInt.sum _ fun q _ =>
    HasInt.sum _ fun h _ =>
      (HasInt.of ((ccb_bdd S _ _ _ ψ).inner (ccb_bdd S _ _ _ ψ)).re).const_mul _).2

theorem s4_of_lt {D r p j k : ℕ} (h : p + j + k < D) : s4 D r p j k = 0 :=
  ite_eq_right fun h' => by omega

/-- The four-body certificate holds at every point of the surface, for the actual operators. -/
theorem cert4_point (S : JetSystem) {D : ℕ} (hD : D ∈ Icc 1 23) (x : S.X) (ψ : S.F) :
    0 ≤ ∑ r ∈ odds D, ∑ s ∈ odds D, C4 D r s * (⟪S.Om D D r x ψ, S.Om D D s x ψ⟫_ℂ).re := by
  have h1 : ∀ r, S.Om D D r x ψ = ∑ A ∈ quads D, (W4 D r A : ℂ) • S.quad A x ψ := fun r => by
    rw [S.Om_eq_quad']
    simp only [_root_.sum_apply, _root_.smul_apply]
  simp only [h1]
  exact form_nonneg (quads D) (odds D) (C4 D) (W4 D) (cert4 hD) fun A => S.quad A x ψ

/-- The integrated four-body certificate. -/
theorem cert4_int (S : JetSystem) {D : ℕ} (hD : D ∈ Icc 1 23) (ψ : S.F) :
    0 ≤ ∑ r ∈ odds D, ∑ s ∈ odds D, C4 D r s * G4 S D r s ψ := by
  have h : HasInt S.μ (fun x => ∑ r ∈ odds D, ∑ s ∈ odds D,
      C4 D r s * (⟪S.Om D D r x ψ, S.Om D D s x ψ⟫_ℂ).re)
      (∑ r ∈ odds D, ∑ s ∈ odds D, C4 D r s * G4 S D r s ψ) :=
    HasInt.sum _ fun r _ => HasInt.sum _ fun s _ =>
      (HasInt.of ((Om_bdd S D D r ψ).inner (Om_bdd S D D s ψ)).re).const_mul _
  rw [← h.2]
  exact integral_nonneg fun x => cert4_point S hD x ψ

/-- The comparison matrix is bounded by the lowest pair level and the allowance. -/
theorem E4_le (S : JetSystem) {D : ℕ} (hD : D ∈ Icc 1 23) (ψ : S.F) :
    2 * ∑ r ∈ odds D, ∑ s ∈ odds D, E4 D r s * G4 S D r s ψ ≤
      4 * G4 S D 1 1 ψ + 2 * eps0 * ∑ r ∈ odds D, G4 S D r r ψ := by
  have h1 : (1 : ℕ) ∈ odds D := by
    rw [Finset.mem_Icc] at hD
    simp only [odds, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hD.1⟩, odd_one⟩
  have h2 := cert4_int S hD ψ
  simp only [C4, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h2
  have h3 : ∑ r ∈ odds D, ∑ s ∈ odds D, (if r = 1 ∧ s = 1 then (2 : ℝ) else 0) * G4 S D r s ψ =
      2 * G4 S D 1 1 ψ := by
    rw [Finset.sum_eq_single_of_mem 1 h1 fun r _ hr => Finset.sum_eq_zero fun s _ => by
        rw [ite_eq_right fun h => hr h.1, zero_mul],
      Finset.sum_eq_single_of_mem 1 h1 fun s _ hs => by
        rw [ite_eq_right fun h => hs h.2, zero_mul], ite_eq_left ⟨rfl, rfl⟩]
  have h4 : ∑ r ∈ odds D, ∑ s ∈ odds D, (if r = s then eps0 else 0) * G4 S D r s ψ =
      eps0 * ∑ r ∈ odds D, G4 S D r r ψ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.sum_eq_single_of_mem r hr fun s _ hs => by
      rw [ite_eq_right (Ne.symm hs), zero_mul], ite_eq_left rfl]
  rw [h3, h4] at h2
  linarith

/-- Triples are counted by the total electron level `m = j + k` and by `j < m - j`. -/
theorem triples_card_eq (D : ℕ) :
    (JetSystem.triples D).card = ∑ m ∈ range (D + 1), (m + 1) / 2 := by
  have h : ((range (D + 1)).sigma fun m => range ((m + 1) / 2)).card =
      ∑ m ∈ range (D + 1), (m + 1) / 2 := by
    simp only [Finset.card_sigma, Finset.card_range]
  rw [← h]
  refine Finset.card_bij' (fun a _ => ⟨a.2.1 + a.2.2, a.2.1⟩)
    (fun b _ => (D - b.1, b.2, b.1 - b.2)) ?_ ?_ ?_ ?_
  · rintro ⟨p, j, k⟩ ha
    simp only [mem_triples, Finset.mem_sigma, Finset.mem_range] at ha ⊢
    omega
  · rintro ⟨m, j⟩ hb
    simp only [mem_triples, Finset.mem_sigma, Finset.mem_range] at hb ⊢
    omega
  · rintro ⟨p, j, k⟩ ha
    simp only [mem_triples] at ha
    simp only [Prod.mk.injEq, true_and]
    omega
  · rintro ⟨m, j⟩ hb
    simp only [Finset.mem_sigma, Finset.mem_range] at hb
    have h1 : j + (m - j) = m := by omega
    simp only [h1]

theorem triples_card : ∀ D ∈ Icc 1 23, (JetSystem.triples D).card = (D + 1) ^ 2 / 4 := by
  simp only [triples_card_eq]
  decide

theorem triples_card_sum : ∑ D ∈ Icc 1 23, ((JetSystem.triples D).card : ℝ) = 1222 := by
  have h := triple_count
  rw [← Finset.sum_congr rfl triples_card] at h
  exact_mod_cast h

theorem ccb_inner (S : JetSystem) {T p j k q h i : ℕ} (hT : p + j + k = T) (hT' : q + h + i = T)
    (ψ : S.F) :
    ∫ x, (⟪S.c k x (S.c j x (S.b p x ψ)), S.c i x (S.c h x (S.b q x ψ))⟫_ℂ).re ∂S.μ =
      ∑ l ∈ levels T, ∑ l' ∈ levels T, s4 l.1 l.2 p j k * s4 l'.1 l'.2 q h i *
        ∫ x, (⟪S.Om T l.1 l.2 x ψ, S.Om T l'.1 l'.2 x ψ⟫_ℂ).re ∂S.μ := by
  have h1 := integral_inner_sum S.μ (levels T) (levels T) (fun l => s4 l.1 l.2 p j k)
    (fun l => s4 l.1 l.2 q h i) (fun l x => S.Om T l.1 l.2 x ψ) (fun l x => S.Om T l.1 l.2 x ψ)
    (fun l _ => Om_bdd S T l.1 l.2 ψ) (fun l _ => Om_bdd S T l.1 l.2 ψ)
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [ccb_expand S hT x ψ, ccb_expand S hT' x ψ]

/-- A double sum over levels with equal relative level. -/
theorem levels_diag {T : ℕ} (hT : T ≤ 23) (α β : ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℝ)
    (hα : ∀ D r, T < D → α D r = 0) :
    ∑ l ∈ levels T, ∑ l' ∈ levels T, α l.1 l.2 * β l'.1 l'.2 *
        (if l.1 = l'.1 then g l.1 l.2 l'.2 else 0) =
      ∑ D ∈ Icc 1 23, ∑ r ∈ odds D, ∑ s ∈ odds D, α D r * β D s * g D r s := by
  simp only [levels, Finset.sum_sigma]
  have h2 : ∀ D ∈ range (T + 1), ∑ r ∈ odds D, ∑ D' ∈ range (T + 1), ∑ s ∈ odds D',
      α D r * β D' s * (if D = D' then g D r s else 0) =
      ∑ r ∈ odds D, ∑ s ∈ odds D, α D r * β D s * g D r s := by
    intro D hD
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single_of_mem D hD fun D' _ hD' => Finset.sum_eq_zero fun s _ => by
      rw [ite_eq_right (Ne.symm hD'), mul_zero]]
    simp only [ite_true]
  rw [Finset.sum_congr rfl h2]
  have h3 : ∑ D ∈ range (T + 1), ∑ r ∈ odds D, ∑ s ∈ odds D, α D r * β D s * g D r s =
      ∑ D ∈ range 24, ∑ r ∈ odds D, ∑ s ∈ odds D, α D r * β D s * g D r s := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun D _ hD => ?_
    rw [Finset.mem_range] at hD
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
    rw [hα D r (by omega), zero_mul, zero_mul]
  have h4 : ∑ D ∈ Icc 1 23, ∑ r ∈ odds D, ∑ s ∈ odds D, α D r * β D s * g D r s =
      ∑ D ∈ range 24, ∑ r ∈ odds D, ∑ s ∈ odds D, α D r * β D s * g D r s := by
    refine Finset.sum_subset (fun D hD => ?_) fun D hD hD' => ?_
    · rw [Finset.mem_Icc] at hD
      exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_Icc] at hD'
      rw [Finset.mem_range] at hD
      have h0 : D = 0 := by omega
      subst h0
      simp [odds]
  rw [h3, h4]

variable {S : ℕ → JetSystem} (hS : AsymptoticallyPlanar S)

include hS

/-- Averaging over the centre, in terms of `G4`. -/
theorem average4_close {T D D' r r' : ℕ} (hD : D ≤ T) (hD' : D' ≤ T) (hr : r ∈ odds D)
    (hr' : r' ∈ odds D') :
    Close S (fun n ψ => ∫ x, (⟪(S n).Om T D r x ψ, (S n).Om T D' r' x ψ⟫_ℂ).re ∂(S n).μ)
      (fun n ψ => if D = D' then G4 (S n) D r r' ψ else 0) := by
  have h := average4 hS hD hD' hr hr'
  by_cases hDD : D = D'
  · subst hDD
    simpa only [Close, G4] using h
  · simpa only [Close, ite_eq_right hDD] using h

/-- The integrated inner products of the uncoupled four-body annihilators. -/
theorem four_pair {T p j k q h i : ℕ} (hT : p + j + k = T) (hT' : q + h + i = T) (hT23 : T ≤ 23) :
    Close S (fun n ψ => ∫ x, (⟪(S n).c k x ((S n).c j x ((S n).b p x ψ)),
        (S n).c i x ((S n).c h x ((S n).b q x ψ))⟫_ℂ).re ∂(S n).μ)
      (fun n ψ => ∑ D ∈ Icc 1 23, ∑ r ∈ odds D, ∑ s ∈ odds D,
        s4 D r p j k * s4 D s q h i * G4 (S n) D r s ψ) := by
  have h1 : Close S (fun n ψ => ∫ x, (⟪(S n).c k x ((S n).c j x ((S n).b p x ψ)),
        (S n).c i x ((S n).c h x ((S n).b q x ψ))⟫_ℂ).re ∂(S n).μ)
      (fun n ψ => ∑ l ∈ levels T, ∑ l' ∈ levels T, s4 l.1 l.2 p j k * s4 l'.1 l'.2 q h i *
        ∫ x, (⟪(S n).Om T l.1 l.2 x ψ, (S n).Om T l'.1 l'.2 x ψ⟫_ℂ).re ∂(S n).μ) :=
    Close.of_eq fun n ψ => ccb_inner (S n) hT hT' ψ
  have hmem : ∀ l ∈ levels T, l.1 ≤ T ∧ l.2 ∈ odds l.1 := fun l hl => by
    rw [levels, Finset.mem_sigma, Finset.mem_range] at hl
    exact ⟨by omega, hl.2⟩
  have h2 : Close S
      (fun n ψ => ∑ l ∈ levels T, ∑ l' ∈ levels T, s4 l.1 l.2 p j k * s4 l'.1 l'.2 q h i *
        ∫ x, (⟪(S n).Om T l.1 l.2 x ψ, (S n).Om T l'.1 l'.2 x ψ⟫_ℂ).re ∂(S n).μ)
      (fun n ψ => ∑ l ∈ levels T, ∑ l' ∈ levels T, s4 l.1 l.2 p j k * s4 l'.1 l'.2 q h i *
        if l.1 = l'.1 then G4 (S n) l.1 l.2 l'.2 ψ else 0) := by
    refine Close.sum _ fun l hl => ?_
    refine Close.sum _ fun l' hl' => ?_
    exact (average4_close hS (hmem l hl).1 (hmem l' hl').1 (hmem l hl).2 (hmem l' hl').2).const_mul
      _
  refine (h1.trans h2).trans (Close.of_eq fun n ψ => ?_)
  exact levels_diag hT23 (fun D r => s4 D r p j k) (fun D s => s4 D s q h i)
    (fun D r s => G4 (S n) D r s ψ) fun D r hD => s4_of_lt (by omega)

/-- The four-body part of the comparison form. -/
theorem K4_close : Close S (fun n ψ => (S n).K4 ψ)
    (fun n ψ => ∑ D ∈ Icc 1 23, 2 * ∑ r ∈ odds D, ∑ s ∈ odds D,
      E4 D r s * G4 (S n) D r s ψ) := by
  refine (Close.of_eq fun n ψ => K4_eq (S n) ψ).trans ?_
  refine (Close.list_sum rows (Q := fun R n ψ => -2 *
    ∑ p ∈ range 8, ∑ j ∈ range 9, ∑ q ∈ range 8, ∑ h ∈ range 9, R.al p j * R.al q h *
      ∑ D ∈ Icc 1 23, ∑ r ∈ odds D, ∑ s ∈ odds D,
        s4 D r p j (q + h - R.t) * s4 D s q h (p + j - R.t) * G4 (S n) D r s ψ)
    fun R hR => Close.const_mul (-2) (Close.sum _ fun p hp => Close.sum _ fun j hj =>
      Close.sum _ fun q hq => Close.sum _ fun h hh => Close.const_mul' _ fun h0 => ?_)).trans
    (Close.of_eq fun n ψ => ?_)
  · have h1 := al_ne hR (left_ne_zero_of_mul h0)
    have h2 := al_ne hR (right_ne_zero_of_mul h0)
    have h3 := row_t R hR
    exact four_pair hS (T := p + j + (q + h - R.t)) rfl (by omega) (by omega)
  · have h1 : ∀ R ∈ rows, -2 *
        ∑ p ∈ range 8, ∑ j ∈ range 9, ∑ q ∈ range 8, ∑ h ∈ range 9, R.al p j * R.al q h *
          ∑ D ∈ Icc 1 23, ∑ r ∈ odds D, ∑ s ∈ odds D,
            s4 D r p j (q + h - R.t) * s4 D s q h (p + j - R.t) * G4 (S n) D r s ψ =
        ∑ D ∈ Icc 1 23, ∑ r ∈ odds D, ∑ s ∈ odds D,
          (∑ p ∈ range 8, ∑ j ∈ range 9, ∑ q ∈ range 8, ∑ h ∈ range 9, R.al p j * R.al q h *
            (s4 D r p j (q + h - R.t) * s4 D s q h (p + j - R.t))) *
              (-2 * G4 (S n) D r s ψ) := fun R _ => by
      have h2 : ∀ (P : Finset (ℕ × ℕ × ℕ × ℕ)) (Q : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ))
          (α : ℕ × ℕ × ℕ × ℕ → ℝ) (β : ℕ × ℕ × ℕ × ℕ → (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℝ)
          (γ : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℝ),
          -2 * ∑ a ∈ P, α a * ∑ b ∈ Q, β a b * γ b =
            ∑ b ∈ Q, (∑ a ∈ P, α a * β a b) * (-2 * γ b) := fun P Q α β γ => by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        ring
      have h3 := h2 (range 8 ×ˢ range 9 ×ˢ range 8 ×ˢ range 9)
        ((Icc 1 23).sigma fun D => (odds D).sigma fun _ => odds D)
        (fun a => R.al a.1 a.2.1 * R.al a.2.2.1 a.2.2.2)
        (fun a b => s4 b.1 b.2.1 a.1 a.2.1 (a.2.2.1 + a.2.2.2 - R.t) *
          s4 b.1 b.2.2 a.2.2.1 a.2.2.2 (a.1 + a.2.1 - R.t))
        (fun b => G4 (S n) b.1 b.2.1 b.2.2 ψ)
      simpa only [Finset.sum_product, Finset.sum_sigma] using h3
    rw [List.map_congr_left h1, list_sum_comm]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [list_sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [list_sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [List.sum_map_mul_right, E4]
    ring

/-- The sum of all four-body forms that enter the comparison. -/
theorem G4_sum_le : LeSm S (fun n ψ => ∑ D ∈ Icc 1 23, ∑ r ∈ odds D, G4 (S n) D r r ψ)
    (fun n ψ => 611 * (S n).h ψ) := by
  refine (LeSm.sum _ fun D _ => G4_le hS D).trans (LeSm.of_le fun n ψ => le_of_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_div, triples_card_sum]
  norm_num

/-- Upper bound for the four-body part of the comparison form. -/
theorem K4_le : LeSm S (fun n ψ => (S n).K4 ψ)
    (fun n ψ => ∑ D ∈ Icc 1 23, 4 * G4 (S n) D 1 1 ψ + 1222 * eps0 * (S n).h ψ) := by
  have he : (0 : ℝ) ≤ 2 * eps0 := by unfold eps0; positivity
  refine (K4_close hS).le.trans ((LeSm.of_le fun n ψ =>
    Finset.sum_le_sum fun D hD => E4_le (S n) hD ψ).trans ?_)
  refine LeSm.trans (Q := fun n ψ => ∑ D ∈ Icc 1 23, 4 * G4 (S n) D 1 1 ψ +
    2 * eps0 * ∑ D ∈ Icc 1 23, ∑ r ∈ odds D, G4 (S n) D r r ψ) (LeSm.of_le fun n ψ => ?_)
    ((LeSm.of_le fun n ψ => le_rfl).add (((G4_sum_le hS).const_mul he).trans
      (LeSm.of_le fun n ψ => ?_)))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum (Icc 1 23) _ (2 * eps0)]
  · exact le_of_eq (by ring)

/-- Lower bound for the four-body part of the square. -/
theorem T4_ge : LeSm S (fun n ψ => ∑ D ∈ Icc 1 23, 4 * G4 (S n) D 1 1 ψ)
    (fun n ψ => (S n).T4 ψ) := by
  intro ε hε
  have hδ : 0 < ε / 2449 := by positivity
  filter_upwards [four_body hS (ε / 2449) hδ, G4_sum_le hS 1 one_pos] with n h1 h2 ψ
  have h3 := h1 ψ
  simp only [← G4_diag] at h3
  have h4 : ∑ D ∈ Icc 1 23, 4 * G4 (S n) D 1 1 ψ ≤
      4 * ∑ D ∈ Icc 1 23, ∑ r ∈ odds D, G4 (S n) D r r ψ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun D hD => mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine Finset.single_le_sum (f := fun r => G4 (S n) D r r ψ)
      (fun r _ => G4_diag_nonneg (S n) D r ψ) ?_
    rw [Finset.mem_Icc] at hD
    simp only [odds, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hD.1⟩, odd_one⟩
  have h5 := h2 ψ
  have h6 : ∑ D ∈ Icc 1 23, 4 * G4 (S n) D 1 1 ψ ≤ 2448 * (S n).h ψ := by linarith
  have h7 := mul_le_mul_of_nonneg_left h6 hδ.le
  have h8 : ε / 2449 * (2448 * (S n).h ψ) + ε / 2449 * (S n).h ψ = ε * (S n).h ψ := by
    field_simp
    ring
  linarith

end FourBody

/-! ### The sum -/

section Sum

variable {S : ℕ → JetSystem} (hS : AsymptoticallyPlanar S)

include hS

/-- The two-body part of the comparison form. -/
theorem K2_close : Close S (fun n ψ => (S n).K2 ψ) (fun n ψ => eta * (S n).h ψ) := by
  refine (Close.list_sum rows (Q := fun R n ψ => R.lam ^ 2 * (S n).h ψ) fun R _ =>
    Close.const_mul _ (pair_level hS R.t)).trans (Close.of_eq fun n ψ => ?_)
  rw [List.sum_map_mul_right, eta]

/-- The square of the Hamiltonian dominates the comparison form plus a multiple of the energy. -/
theorem square_ge : LeSm S
    (fun n ψ => (S n).Kform ψ + (1 - eta - 61 / 4096 - 1222 * eps0) * (S n).h ψ)
    (fun n ψ => ‖(S n).H ψ‖ ^ 2) := by
  have h2 : Close S (fun n ψ => (S n).T2 ψ) (fun n ψ => (S n).h ψ) := two_body hS
  refine LeSm.trans (LeSm.of_le fun n ψ => ?_) ((((h2.ge.add (K2_close hS).le).add
    ((K3_le hS).trans (T3_ge hS))).add ((K4_le hS).trans ((T4_ge hS).add
      (LeSm.of_le fun n ψ => le_rfl)))).add (LeSm.of_le (P := fun n ψ =>
        -(eta + 61 / 4096 + 1222 * eps0) * (S n).h ψ) fun n ψ => le_rfl) |>.trans
          (LeSm.of_le fun n ψ => ?_))
  · rw [(S n).Kform_eq]
    exact le_of_eq (by ring)
  · rw [(S n).normSq_H]
    exact le_of_eq (by ring)

end Sum

end GapProof

open GapProof in
/-- **The gap.** -/
theorem gap : GapStatement := by
  intro S hS
  have hc := final_const
  filter_upwards [square_ge hS (1 - eta - 61 / 4096 - 1222 * eps0 - 1 / 25) (by linarith)]
    with n h1 ψ
  have h2 : 0 ≤ (S n).Kform ψ := by
    refine List.sum_nonneg fun a ha => ?_
    obtain ⟨R, _, rfl⟩ := List.mem_map.mp ha
    exact mul_nonneg two_pos.le (integral_sq_nonneg (S n) _ _)
  linarith [h1 ψ]

end LaughlinGap
