-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Local operators on a finite set of cells

A net has finitely many cells with a distance and quadratic growth, and an algebra `A Z` of bounded
operators for every set `Z` of cells. The algebras of disjoint sets commute.

`N.Local C x b T` says that `T` is local at the cell `x` with strength `b`: it is a sum of operators in the
balls of radius `r` around `x`, with norms at most `C m · b / (1 + r) ^ m` for every `m`. The sequence of
constants `C` does not depend on the net.

* `Local.comm`: a commutator of two local operators is local, and small if their centres are far apart.
* `evolve`, `timeAvg`: the evolution for a Hamiltonian, and its time averages.
-/

open MeasureTheory Set Complex

noncomputable section

namespace LaughlinBerry

/-- Finitely many cells with quadratic growth, and local algebras of bounded operators. -/
structure Net (κ : ℝ) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] where
  Λ : Type
  [fin : Fintype Λ]
  [dec : DecidableEq Λ]
  d : Λ → Λ → ℝ
  d_self : ∀ x, d x x = 0
  d_comm : ∀ x y, d x y = d y x
  d_tri : ∀ x y z, d x z ≤ d x y + d y z
  growth : ∀ x r, 0 ≤ r → ((Finset.univ.filter fun y => d x y ≤ r).card : ℝ) ≤ κ * (1 + r) ^ 2
  A : Set Λ → StarSubalgebra ℂ (F →L[ℂ] F)
  closed : ∀ Z, IsClosed (A Z : Set (F →L[ℂ] F))
  mono : ∀ Z Z', Z ⊆ Z' → A Z ≤ A Z'
  comm : ∀ Z Z', Disjoint Z Z' → ∀ S ∈ A Z, ∀ T ∈ A Z', S * T = T * S

attribute [instance] Net.fin Net.dec

/-- The evolution `exp (i t H) T exp (-i t H)`. -/
def evolve {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (H T : F →L[ℂ] F) (t : ℝ) : F →L[ℂ] F :=
  NormedSpace.exp ((I * t) • H) * T * NormedSpace.exp ((-(I * t)) • H)

/-- The time average `∫ w(t) exp (i t H) T exp (-i t H) dt`. -/
def timeAvg {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (w : ℝ → ℂ) (H T : F →L[ℂ] F) : F →L[ℂ] F := ∫ t, w t • evolve H T t

namespace Net

variable {κ : ℝ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The ball of cells. -/
def ball (N : Net κ F) (x : N.Λ) (r : ℝ) : Set N.Λ := {y | N.d x y ≤ r}

/-- The operator `T` is local at `x` with strength `b`. -/
def Local (N : Net κ F) (C : ℕ → ℝ) (x : N.Λ) (b : ℝ) (T : F →L[ℂ] F) : Prop :=
  ∃ t : ℕ → F →L[ℂ] F, (∀ r : ℕ, t r ∈ N.A (N.ball x r)) ∧
    (∀ r m : ℕ, ‖t r‖ ≤ C m * b / (1 + r) ^ m) ∧ HasSum t T

/-! ### Elementary estimates -/

theorem sum_inv_sq_le (s : Finset ℕ) : ∑ n ∈ s, 1 / (1 + (n : ℝ)) ^ 2 ≤ 2 := by
  have key : ∀ M : ℕ, ∑ n ∈ Finset.range (M + 1), 1 / (1 + (n : ℝ)) ^ 2 ≤ 2 - 1 / (1 + (M : ℝ)) := by
    intro M
    induction M with
    | zero => norm_num
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have h0 : (0 : ℝ) < 1 + (M : ℝ) := by positivity
      have h1 : (0 : ℝ) < 1 + ((M + 1 : ℕ) : ℝ) := by positivity
      have h2 : 1 / (1 + ((M + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / (1 + (M : ℝ)) - 1 / (1 + ((M + 1 : ℕ) : ℝ)) := by
        rw [div_sub_div _ _ h0.ne' h1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith [h0]
      linarith
  have hsub : s ⊆ Finset.range (s.sup id + 1) := fun n hn =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
    ((key _).trans ?_)
  have : (0 : ℝ) ≤ 1 / (1 + ((s.sup id : ℕ) : ℝ)) := by positivity
  linarith

theorem one_div_pow_le {u v c : ℝ} (hu : 0 < u) (hv : 0 < v) (h : v ≤ c * u) (j : ℕ) :
    1 / u ^ j ≤ c ^ j / v ^ j := by
  rw [div_le_div_iff₀ (pow_pos hu j) (pow_pos hv j), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ hv.le h j

theorem d_nonneg (N : Net κ F) (x y : N.Λ) : 0 ≤ N.d x y := by
  have h := N.d_tri x y x
  rw [N.d_self, N.d_comm y x] at h
  linarith

theorem ball_subset (N : Net κ F) {x y : N.Λ} {r s : ℝ} (h : N.d x y + s ≤ r) :
    N.ball y s ⊆ N.ball x r := fun z hz => by
  have h1 : N.d y z ≤ s := hz
  exact ((N.d_tri x y z).trans (by linarith) : N.d x z ≤ r)

theorem ball_disjoint (N : Net κ F) {x y : N.Λ} {r s : ℝ} (h : r + s < N.d x y) :
    Disjoint (N.ball x r) (N.ball y s) := by
  refine Set.disjoint_left.2 fun z hz hz' => ?_
  have h1 : N.d x z ≤ r := hz
  have h2 : N.d y z ≤ s := hz'
  have h3 := N.d_tri x z y
  rw [N.d_comm z y] at h3
  linarith

/-! ### Locality in terms of approximations -/

/-- Only the products of the constants and the strength matter. -/
theorem Local.weaken {N : Net κ F} {C C' : ℕ → ℝ} {x : N.Λ} {b b' : ℝ} {T : F →L[ℂ] F}
    (h : N.Local C x b T) (hC : ∀ m, C m * b ≤ C' m * b') : N.Local C' x b' T := by
  obtain ⟨t, h1, h2, h3⟩ := h
  exact ⟨t, h1, fun r m => (h2 r m).trans (div_le_div_of_nonneg_right (hC m) (by positivity)), h3⟩

set_option linter.unusedVariables false in
/-- The sum of local terms is bounded by the strength. -/
theorem Local.norm_le {N : Net κ F} {C : ℕ → ℝ} {x : N.Λ} {b : ℝ} {T : F →L[ℂ] F}
    (h : N.Local C x b T) (hb : 0 ≤ b) : ‖T‖ ≤ 2 * C 2 * b := by
  obtain ⟨t, -, h2, h3⟩ := h
  have h0 : 0 ≤ C 2 * b := by simpa using (norm_nonneg _).trans (h2 0 2)
  refine le_of_tendsto h3.norm (Filter.Eventually.of_forall fun s => ?_)
  calc ‖∑ r ∈ s, t r‖ ≤ ∑ r ∈ s, C 2 * b * (1 / (1 + (r : ℝ)) ^ 2) :=
        norm_sum_le_of_le _ fun r _ => (h2 r 2).trans_eq (by ring)
    _ = C 2 * b * ∑ r ∈ s, 1 / (1 + (r : ℝ)) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ C 2 * b * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le s) h0
    _ = 2 * C 2 * b := by ring

/-- The constants for the approximation of a local operator by operators in balls. -/
def approxConst (C : ℕ → ℝ) (m : ℕ) : ℝ := 2 * |C (m + 2)|

theorem approxConst_nonneg (C : ℕ → ℝ) (m : ℕ) : 0 ≤ approxConst C m := by
  unfold approxConst; positivity

theorem Local.norm_le' {N : Net κ F} {C : ℕ → ℝ} {x : N.Λ} {b : ℝ} {T : F →L[ℂ] F}
    (h : N.Local C x b T) (hb : 0 ≤ b) : ‖T‖ ≤ approxConst C 0 * b := by
  refine (h.norm_le hb).trans (mul_le_mul_of_nonneg_right ?_ hb)
  have := le_abs_self (C 2)
  simp only [approxConst, Nat.zero_add]
  linarith

/-- A local operator is approximated by operators in the balls, faster than any power of the radius. -/
theorem Local.exists_approx {N : Net κ F} {C : ℕ → ℝ} {x : N.Λ} {b : ℝ} {T : F →L[ℂ] F}
    (h : N.Local C x b T) (hb : 0 ≤ b) : ∃ S : ℕ → F →L[ℂ] F, (∀ n : ℕ, S n ∈ N.A (N.ball x n)) ∧
      ∀ n m : ℕ, ‖T - S n‖ ≤ approxConst C m * b / (1 + n) ^ m := by
  obtain ⟨t, h1, h2, h3⟩ := h
  refine ⟨fun n => ∑ r ∈ Finset.range (n + 1), t r, fun n => ?_, fun n m => ?_⟩
  · refine sum_mem fun r hr => N.mono _ _ (N.ball_subset ?_) (h1 r)
    have : (r : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    rw [N.d_self]; linarith
  · have h0 : 0 ≤ C (m + 2) * b := by simpa using (norm_nonneg _).trans (h2 0 (m + 2))
    have hlim : Filter.Tendsto (fun s : Finset ℕ => ‖∑ r ∈ s, t r - ∑ r ∈ Finset.range (n + 1), t r‖)
        Filter.atTop (nhds ‖T - ∑ r ∈ Finset.range (n + 1), t r‖) := (h3.sub_const _).norm
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop (Finset.range (n + 1))] with s hs
    rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
    calc ‖∑ r ∈ s \ Finset.range (n + 1), t r‖
        ≤ ∑ r ∈ s \ Finset.range (n + 1), C (m + 2) * b / (1 + n) ^ m * (1 / (1 + (r : ℝ)) ^ 2) := by
          refine norm_sum_le_of_le _ fun r hr => (h2 r (m + 2)).trans ?_
          have hnr : (n : ℝ) ≤ r := by
            have := Finset.mem_sdiff.1 hr
            have h4 : ¬ r < n + 1 := fun hh => this.2 (Finset.mem_range.2 hh)
            exact_mod_cast (by omega : n ≤ r)
          rw [div_mul_div_comm, mul_one, pow_add]
          refine div_le_div_of_nonneg_left h0 (by positivity) ?_
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) m)
            (by positivity)
      _ = C (m + 2) * b / (1 + n) ^ m * ∑ r ∈ s \ Finset.range (n + 1), 1 / (1 + (r : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ C (m + 2) * b / (1 + n) ^ m * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_le _) (by positivity)
      _ = 2 * C (m + 2) * b / (1 + n) ^ m := by ring
      _ ≤ approxConst C m * b / (1 + n) ^ m := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hb) (by positivity)
          have := le_abs_self (C (m + 2))
          simp only [approxConst]
          linarith

/-- An operator with rapidly converging approximations in the balls is local. -/
theorem Local.of_approx {N : Net κ F} {K : ℕ → ℝ} {K' : ℝ} {x : N.Λ} {b : ℝ} {T : F →L[ℂ] F}
    (S : ℕ → F →L[ℂ] F) (hS : ∀ n : ℕ, S n ∈ N.A (N.ball x n))
    (hTS : ∀ n m : ℕ, ‖T - S n‖ ≤ K m * b / (1 + n) ^ m) (hT : ‖T‖ ≤ K' * b) :
    N.Local (fun m => (1 + 2 ^ m) * K m + K') x b T := by
  have hK : ∀ m, 0 ≤ K m * b := fun m => by simpa using (norm_nonneg _).trans (hTS 0 m)
  have hK' : 0 ≤ K' * b := (norm_nonneg _).trans hT
  let t : ℕ → F →L[ℂ] F := fun n => Nat.casesOn n (S 0) fun k => S (k + 1) - S k
  have ht0 : t 0 = S 0 := rfl
  have ht1 : ∀ k, t (k + 1) = S (k + 1) - S k := fun k => rfl
  have hsum : ∀ n, ∑ r ∈ Finset.range (n + 1), t r = S n := by
    intro n
    induction n with
    | zero => simp [ht0]
    | succ n ih => rw [Finset.sum_range_succ, ih, ht1]; abel
  have hbound : ∀ r m : ℕ, ‖t r‖ ≤ ((1 + 2 ^ m) * K m + K') * b / (1 + r) ^ m := by
    intro r m
    cases r with
    | zero =>
      have h1 : ‖S 0‖ ≤ ‖T‖ + ‖T - S 0‖ := by
        have := norm_sub_le T (T - S 0)
        rwa [sub_sub_cancel] at this
      have h2 := hTS 0 m
      have h3 : 0 ≤ 2 ^ m * (K m * b) := mul_nonneg (by positivity) (hK m)
      simp only [Nat.cast_zero, add_zero, one_pow, div_one] at h2 ⊢
      rw [ht0]
      nlinarith
    | succ k =>
      have h1 : ‖S (k + 1) - S k‖ ≤ ‖T - S k‖ + ‖T - S (k + 1)‖ := by
        have := norm_sub_le (T - S k) (T - S (k + 1))
        rwa [sub_sub_sub_cancel_left] at this
      have h2 : ‖T - S k‖ ≤ 2 ^ m * (K m * b) / (1 + ((k + 1 : ℕ) : ℝ)) ^ m := by
        refine (hTS k m).trans ?_
        have h4 : 1 / (1 + (k : ℝ)) ^ m ≤ 2 ^ m / (1 + ((k + 1 : ℕ) : ℝ)) ^ m := by
          refine one_div_pow_le (by positivity) (by positivity) ?_ m
          push_cast
          have : (0 : ℝ) ≤ k := by positivity
          linarith
        calc K m * b / (1 + (k : ℝ)) ^ m = K m * b * (1 / (1 + (k : ℝ)) ^ m) := by ring
          _ ≤ K m * b * (2 ^ m / (1 + ((k + 1 : ℕ) : ℝ)) ^ m) := mul_le_mul_of_nonneg_left h4 (hK m)
          _ = _ := by ring
      have h3 := hTS (k + 1) m
      have h5 : 0 ≤ K' * b / (1 + ((k + 1 : ℕ) : ℝ)) ^ m := by positivity
      rw [ht1]
      calc ‖S (k + 1) - S k‖ ≤ 2 ^ m * (K m * b) / (1 + ((k + 1 : ℕ) : ℝ)) ^ m
            + K m * b / (1 + ((k + 1 : ℕ) : ℝ)) ^ m + K' * b / (1 + ((k + 1 : ℕ) : ℝ)) ^ m := by
            linarith
        _ = _ := by ring
  refine ⟨t, fun r => ?_, hbound, ?_⟩
  · cases r with
    | zero => exact hS 0
    | succ k =>
      refine sub_mem (hS (k + 1)) (N.mono _ _ (N.ball_subset ?_) (hS k))
      rw [N.d_self]; push_cast; linarith
  · have hsumm : Summable t := by
      refine Summable.of_norm_bounded (g := fun r : ℕ =>
        ((1 + 2 ^ 2) * K 2 + K') * b * (1 / (1 + (r : ℝ)) ^ 2)) (Summable.mul_left _ ?_)
        fun r => (hbound r 2).trans_eq (by ring)
      exact summable_of_sum_le (fun _ => by positivity) sum_inv_sq_le
    have hST : Filter.Tendsto S Filter.atTop (nhds T) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (K 1 * b) |>.trans_eq (by simp))
      rw [norm_sub_rev]
      exact (hTS n 1).trans_eq (by rw [pow_one]; ring)
    have h6 : Filter.Tendsto (fun n => ∑ r ∈ Finset.range (n + 1), t r) Filter.atTop
        (nhds (∑' r, t r)) :=
      (Filter.tendsto_add_atTop_iff_nat (f := fun n => ∑ r ∈ Finset.range n, t r) 1).2
        hsumm.hasSum.tendsto_sum_nat
    simp only [hsum] at h6
    rw [tendsto_nhds_unique hST h6]
    exact hsumm.hasSum

/-- A sum of two local operators. -/
theorem Local.add {N : Net κ F} {C C' : ℕ → ℝ} {x : N.Λ} {b : ℝ} {S T : F →L[ℂ] F}
    (hS : N.Local C x b S) (hT : N.Local C' x b T) : N.Local (fun m => C m + C' m) x b (S + T) := by
  obtain ⟨s, h1, h2, h3⟩ := hS
  obtain ⟨t, h1', h2', h3'⟩ := hT
  refine ⟨fun r => s r + t r, fun r => add_mem (h1 r) (h1' r), fun r m => ?_, h3.add h3'⟩
  exact (norm_add_le_of_le (h2 r m) (h2' r m)).trans_eq (by ring)

/-- The error of a product of approximations. -/
theorem mul_sub_mul_le {S T S' T' : F →L[ℂ] F} {c c' : ℕ → ℝ} {b b' u : ℝ} (j : ℕ) (hu : 1 ≤ u)
    (hc : ∀ m, 0 ≤ c m) (hb : 0 ≤ b) (hS : ‖S‖ ≤ c 0 * b)
    (hT : ‖T‖ ≤ c' 0 * b') (hS' : ∀ m : ℕ, ‖S - S'‖ ≤ c m * b / u ^ m)
    (hT' : ∀ m : ℕ, ‖T - T'‖ ≤ c' m * b' / u ^ m) :
    ‖S * T - S' * T'‖ ≤ (c j * c' 0 + 2 * c 0 * c' j) * (b * b' / u ^ j) := by
  have hu0 : 0 < u := by linarith
  have h1 : S * T - S' * T' = (S - S') * T + S' * (T - T') := by noncomm_ring
  have h2 : ‖S'‖ ≤ 2 * c 0 * b := by
    have h3 := norm_sub_le S (S - S')
    have h4 := hS' 0
    rw [sub_sub_cancel] at h3
    rw [pow_zero, div_one] at h4
    linarith
  have h5 : 0 ≤ 2 * c 0 * b := by have := hc 0; positivity
  have h6 : 0 ≤ c j * b / u ^ j := by have := hc j; positivity
  rw [h1]
  calc ‖(S - S') * T + S' * (T - T')‖ ≤ ‖S - S'‖ * ‖T‖ + ‖S'‖ * ‖T - T'‖ :=
        norm_add_le_of_le (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ c j * b / u ^ j * (c' 0 * b') + 2 * c 0 * b * (c' j * b' / u ^ j) :=
        add_le_add (mul_le_mul (hS' j) hT (norm_nonneg _) h6)
          (mul_le_mul h2 (hT' j) (norm_nonneg _) h5)
    _ = _ := by ring

/-- A product of two operators that are local at the same cell. -/
theorem Local.mul (κ : ℝ) (C C' : ℕ → ℝ) : ∃ C₁ : ℕ → ℝ, ∀ (F : Type) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (N : Net κ F) (x : N.Λ) (b b' : ℝ) (S T : F →L[ℂ] F),
    0 ≤ b → 0 ≤ b' → N.Local C x b S → N.Local C' x b' T → N.Local C₁ x (b * b') (S * T) := by
  let c := approxConst C
  let c' := approxConst C'
  refine ⟨fun m => (1 + 2 ^ m) * (c m * c' 0 + 2 * c 0 * c' m) + c 0 * c' 0, ?_⟩
  intro F _ _ _ N x b b' S T hb hb' hS hT
  obtain ⟨S', hS1, hS2⟩ := hS.exists_approx hb
  obtain ⟨T', hT1, hT2⟩ := hT.exists_approx hb'
  refine Local.of_approx (fun n => S' n * T' n) (fun n => mul_mem (hS1 n) (hT1 n)) (fun n m => ?_) ?_
  · refine (mul_sub_mul_le m (by simp) (approxConst_nonneg C) hb (hS.norm_le' hb)
      (hT.norm_le' hb') (hS2 n) (hT2 n)).trans_eq (by ring)
  · refine (norm_mul_le_of_le (hS.norm_le' hb) (hT.norm_le' hb')).trans_eq (by ring)

/-- An operator that is local at `y` is local at `x`, with a loss that is polynomial in the distance. -/
theorem Local.move (κ : ℝ) (C : ℕ → ℝ) : ∃ (C₁ : ℕ → ℝ) (q : ℕ → ℕ), ∀ (F : Type) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (N : Net κ F) (x y : N.Λ) (b : ℝ) (T : F →L[ℂ] F),
    0 ≤ b → N.Local C y b T → N.Local (fun m => C₁ m * (1 + N.d x y) ^ q m) x b T := by
  let c := approxConst C
  have hc : ∀ m, 0 ≤ c m := approxConst_nonneg C
  refine ⟨fun m => (1 + 2 ^ m) * (2 ^ m * c m + c 0) + c 0, id, ?_⟩
  intro F _ _ _ N x y b T hb hT
  obtain ⟨T', hT1, hT2⟩ := hT.exists_approx hb
  have hd := N.d_nonneg x y
  set δ := N.d x y with hδ
  have hD : ∀ m : ℕ, 1 ≤ (1 + δ) ^ m := fun m => one_le_pow₀ (by linarith)
  have key : N.Local (fun m => (1 + 2 ^ m) * ((2 ^ m * c m + c 0) * (1 + δ) ^ m) + c 0) x b T := by
    refine Local.of_approx (fun n => if δ ≤ n then T' ⌊(n : ℝ) - δ⌋₊ else 0) (fun n => ?_)
      (fun n m => ?_) (hT.norm_le' hb)
    · split_ifs with hn
      · refine N.mono _ _ (N.ball_subset ?_) (hT1 _)
        have := Nat.floor_le (sub_nonneg.2 hn)
        rw [← hδ]; linarith
      · exact zero_mem _
    · have hcm := hc m
      have hc0 := hc 0
      split_ifs with hn
      · set k := ⌊(n : ℝ) - δ⌋₊ with hk
        have hk1 : (n : ℝ) - δ < k + 1 := Nat.lt_floor_add_one _
        have hk0 : (0 : ℝ) ≤ k := by positivity
        have h1 : 1 / (1 + (k : ℝ)) ^ m ≤ (2 * (1 + δ)) ^ m / (1 + (n : ℝ)) ^ m := by
          refine one_div_pow_le (by positivity) (by positivity) ?_ m
          nlinarith [mul_nonneg hd hk0]
        calc ‖T - T' k‖ ≤ c m * b / (1 + (k : ℝ)) ^ m := hT2 k m
          _ = c m * b * (1 / (1 + (k : ℝ)) ^ m) := by ring
          _ ≤ c m * b * ((2 * (1 + δ)) ^ m / (1 + (n : ℝ)) ^ m) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 ^ m * c m * ((1 + δ) ^ m * b / (1 + (n : ℝ)) ^ m) := by rw [mul_pow]; ring
          _ ≤ (2 ^ m * c m + c 0) * ((1 + δ) ^ m * b / (1 + (n : ℝ)) ^ m) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by ring
      · have hn' : (n : ℝ) < δ := not_le.1 hn
        have h1 : 1 ≤ (1 + δ) ^ m / (1 + (n : ℝ)) ^ m := by
          rw [le_div_iff₀ (by positivity), one_mul]
          exact pow_le_pow_left₀ (by positivity) (by linarith) m
        rw [sub_zero]
        calc ‖T‖ ≤ c 0 * b := hT.norm_le' hb
          _ ≤ c 0 * b * ((1 + δ) ^ m / (1 + (n : ℝ)) ^ m) := le_mul_of_one_le_right (by positivity) h1
          _ = c 0 * ((1 + δ) ^ m * b / (1 + (n : ℝ)) ^ m) := by ring
          _ ≤ (2 ^ m * c m + c 0) * ((1 + δ) ^ m * b / (1 + (n : ℝ)) ^ m) :=
              mul_le_mul_of_nonneg_right (by have : 0 ≤ 2 ^ m * c m := by positivity
                                             linarith) (by positivity)
          _ = _ := by ring
  refine key.weaken fun m => mul_le_mul_of_nonneg_right ?_ hb
  have h1 : c 0 ≤ c 0 * (1 + δ) ^ m := le_mul_of_one_le_right (hc 0) (hD m)
  simp only [id]
  linarith

/-- The error of a commutator of approximations. -/
theorem comm_sub_comm_le {S T S' T' : F →L[ℂ] F} {c c' : ℕ → ℝ} {b b' u : ℝ} (j : ℕ) (hu : 1 ≤ u)
    (hc : ∀ m, 0 ≤ c m) (hc' : ∀ m, 0 ≤ c' m) (hb : 0 ≤ b) (hb' : 0 ≤ b') (hS : ‖S‖ ≤ c 0 * b)
    (hT : ‖T‖ ≤ c' 0 * b') (hS' : ∀ m : ℕ, ‖S - S'‖ ≤ c m * b / u ^ m)
    (hT' : ∀ m : ℕ, ‖T - T'‖ ≤ c' m * b' / u ^ m) :
    ‖(S * T - T * S) - (S' * T' - T' * S')‖ ≤
      3 * (c j * c' 0 + c 0 * c' j) * (b * b' / u ^ j) := by
  have h1 := mul_sub_mul_le j hu hc hb hS hT hS' hT'
  have h2 := mul_sub_mul_le j hu hc' hb' hT hS hT' hS'
  have h3 : (S * T - T * S) - (S' * T' - T' * S') = (S * T - S' * T') - (T * S - T' * S') := by abel
  rw [h3]
  exact (norm_sub_le_of_le h1 h2).trans_eq (by ring)

/-- The constants for the norm of a commutator. -/
def commConst (C C' : ℕ → ℝ) (j : ℕ) : ℝ :=
  3 ^ j * (3 * (approxConst C j * approxConst C' 0 + approxConst C 0 * approxConst C' j))
    + 2 * (approxConst C 0 * approxConst C' 0)

theorem commConst_nonneg (C C' : ℕ → ℝ) (j : ℕ) : 0 ≤ commConst C C' j := by
  have h1 := approxConst_nonneg C
  have h2 := approxConst_nonneg C'
  have := mul_nonneg (h1 j) (h2 0)
  have := mul_nonneg (h1 0) (h2 j)
  have := mul_nonneg (h1 0) (h2 0)
  unfold commConst
  positivity

theorem le_commConst (C C' : ℕ → ℝ) (j : ℕ) :
    3 * (approxConst C j * approxConst C' 0 + approxConst C 0 * approxConst C' j)
      ≤ commConst C C' j := by
  have h1 := approxConst_nonneg C
  have h2 := approxConst_nonneg C'
  have h3 := mul_nonneg (h1 j) (h2 0)
  have h4 := mul_nonneg (h1 0) (h2 j)
  have h5 := mul_nonneg (h1 0) (h2 0)
  have h6 : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
  have h7 := le_mul_of_one_le_left (by positivity :
    0 ≤ 3 * (approxConst C j * approxConst C' 0 + approxConst C 0 * approxConst C' j)) h6
  unfold commConst
  linarith

/-- The norm of a commutator decreases faster than any power of the distance. -/
theorem Local.norm_comm_le {N : Net κ F} {C C' : ℕ → ℝ} {x y : N.Λ} {b b' : ℝ} {S T : F →L[ℂ] F}
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (hS : N.Local C x b S) (hT : N.Local C' y b' T) (j : ℕ) :
    ‖S * T - T * S‖ ≤ commConst C C' j * (b * b' / (1 + N.d x y) ^ j) := by
  obtain ⟨S', hS1, hS2⟩ := hS.exists_approx hb
  obtain ⟨T', hT1, hT2⟩ := hT.exists_approx hb'
  have hd := N.d_nonneg x y
  have h1 := approxConst_nonneg C
  have h2 := approxConst_nonneg C'
  have h3 := mul_nonneg (h1 j) (h2 0)
  have h4 := mul_nonneg (h1 0) (h2 j)
  have h5 := mul_nonneg (h1 0) (h2 0)
  have hbb := mul_nonneg hb hb'
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, add_zero, one_pow, div_one]
    have h6 := norm_mul_le_of_le (hS.norm_le' hb) (hT.norm_le' hb')
    have h7 := norm_mul_le_of_le (hT.norm_le' hb') (hS.norm_le' hb)
    refine (norm_sub_le_of_le h6 h7).trans ?_
    have h8 : 0 ≤ 3 ^ j * (3 * (approxConst C j * approxConst C' 0
      + approxConst C 0 * approxConst C' j)) * (b * b') := by positivity
    unfold commConst
    linarith
  · have hpos : 0 < ⌈N.d x y / 2⌉₊ := Nat.ceil_pos.2 (by linarith)
    obtain ⟨k, hk⟩ : ∃ k, ⌈N.d x y / 2⌉₊ = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hk1 : N.d x y / 2 ≤ (k : ℝ) + 1 := by
      have := Nat.le_ceil (N.d x y / 2)
      rw [hk] at this
      exact_mod_cast this
    have hk2 : (k : ℝ) < N.d x y / 2 := Nat.lt_ceil.1 (by omega)
    have hzero : S' k * T' k - T' k * S' k = 0 :=
      sub_eq_zero.2 (N.comm _ _ (N.ball_disjoint (by linarith)) _ (hS1 k) _ (hT1 k))
    have h6 := comm_sub_comm_le j (u := 1 + (k : ℝ)) (by simp) h1 h2 hb hb' (hS.norm_le' hb)
      (hT.norm_le' hb') (hS2 k) (hT2 k)
    rw [hzero, sub_zero] at h6
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have h7 : 1 / (1 + (k : ℝ)) ^ j ≤ 3 ^ j / (1 + N.d x y) ^ j :=
      one_div_pow_le (by positivity) (by positivity) (by linarith) j
    have h8 : 0 ≤ 2 * (approxConst C 0 * approxConst C' 0) * (b * b' / (1 + N.d x y) ^ j) := by
      positivity
    calc ‖S * T - T * S‖ ≤ 3 * (approxConst C j * approxConst C' 0
            + approxConst C 0 * approxConst C' j) * (b * b') * (1 / (1 + (k : ℝ)) ^ j) :=
          h6.trans_eq (by ring)
      _ ≤ 3 * (approxConst C j * approxConst C' 0
            + approxConst C 0 * approxConst C' j) * (b * b') * (3 ^ j / (1 + N.d x y) ^ j) :=
          mul_le_mul_of_nonneg_left h7 (by positivity)
      _ ≤ 3 * (approxConst C j * approxConst C' 0
            + approxConst C 0 * approxConst C' j) * (b * b') * (3 ^ j / (1 + N.d x y) ^ j)
            + 2 * (approxConst C 0 * approxConst C' 0) * (b * b' / (1 + N.d x y) ^ j) := by linarith
      _ = _ := by unfold commConst; ring

/-- **The commutator** of an operator that is local at `x` and one that is local at `y` is local at `x`,
and its strength decreases faster than any power of the distance. -/
theorem Local.comm (κ : ℝ) (C C' : ℕ → ℝ) (p : ℕ) : ∃ C₁ : ℕ → ℝ, ∀ (F : Type) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (N : Net κ F) (x y : N.Λ) (b b' : ℝ) (S T : F →L[ℂ] F),
    0 ≤ b → 0 ≤ b' → N.Local C x b S → N.Local C' y b' T →
      N.Local C₁ x (b * b' / (1 + N.d x y) ^ p) (S * T - T * S) := by
  refine ⟨fun m => (1 + 2 ^ m) * (2 ^ (m + p) * commConst C C' (m + p)) + commConst C C' p, ?_⟩
  intro F _ _ _ N x y b b' S T hb hb' hS hT
  obtain ⟨S', hS1, hS2⟩ := hS.exists_approx hb
  obtain ⟨T', hT1, hT2⟩ := hT.exists_approx hb'
  have hd := N.d_nonneg x y
  have hbb := mul_nonneg hb hb'
  have hnorm := Local.norm_comm_le hb hb' hS hT
  have hG := commConst_nonneg C C'
  set δ := N.d x y with hδ
  refine Local.of_approx
    (fun n => if 2 * δ ≤ n then S' (n / 2) * T' (n / 2) - T' (n / 2) * S' (n / 2) else 0)
    (fun n => ?_) (fun n m => ?_) (hnorm p)
  · split_ifs with hn
    · have hk : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
      have h1 : S' (n / 2) ∈ N.A (N.ball x n) :=
        N.mono _ _ (N.ball_subset (by rw [N.d_self]; linarith)) (hS1 _)
      have h2 : T' (n / 2) ∈ N.A (N.ball x n) :=
        N.mono _ _ (N.ball_subset (by rw [← hδ]; linarith)) (hT1 _)
      exact sub_mem (mul_mem h1 h2) (mul_mem h2 h1)
    · exact zero_mem _
  · have hn0 : (0 : ℝ) ≤ n := by positivity
    have hGm := hG (m + p)
    split_ifs with hn
    · have h1 := comm_sub_comm_le (m + p) (u := 1 + ((n / 2 : ℕ) : ℝ)) (by simp)
        (approxConst_nonneg C) (approxConst_nonneg C') hb hb' (hS.norm_le' hb)
        (hT.norm_le' hb') (hS2 (n / 2)) (hT2 (n / 2))
      have h2 : 1 / (1 + ((n / 2 : ℕ) : ℝ)) ^ (m + p) ≤ 2 ^ (m + p) / (1 + (n : ℝ)) ^ (m + p) := by
        refine one_div_pow_le (by positivity) (by positivity) ?_ _
        have : n ≤ 2 * (n / 2) + 1 := by omega
        have h3 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      have h4 : (1 + (n : ℝ)) ^ m * (1 + δ) ^ p ≤ (1 + (n : ℝ)) ^ (m + p) := by
        rw [pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) p)
          (by positivity)
      refine h1.trans ?_
      calc 3 * (approxConst C (m + p) * approxConst C' 0 + approxConst C 0 * approxConst C' (m + p))
            * (b * b' / (1 + ((n / 2 : ℕ) : ℝ)) ^ (m + p))
          ≤ commConst C C' (m + p) * (b * b' / (1 + ((n / 2 : ℕ) : ℝ)) ^ (m + p)) :=
            mul_le_mul_of_nonneg_right (le_commConst C C' _) (by positivity)
        _ = commConst C C' (m + p) * (b * b') * (1 / (1 + ((n / 2 : ℕ) : ℝ)) ^ (m + p)) := by ring
        _ ≤ commConst C C' (m + p) * (b * b') * (2 ^ (m + p) / (1 + (n : ℝ)) ^ (m + p)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ commConst C C' (m + p) * (b * b') * (2 ^ (m + p) / ((1 + (n : ℝ)) ^ m * (1 + δ) ^ p)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) h4) (by positivity)
        _ = _ := by field_simp
    · have hn' : (n : ℝ) < 2 * δ := not_le.1 hn
      have h2 : 1 / (1 + δ) ^ m ≤ 2 ^ m / (1 + (n : ℝ)) ^ m :=
        one_div_pow_le (by positivity) (by positivity) (by linarith) m
      have h3 : (2 : ℝ) ^ m ≤ 2 ^ (m + p) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [sub_zero]
      calc ‖S * T - T * S‖ ≤ commConst C C' (m + p) * (b * b' / (1 + δ) ^ (m + p)) := hnorm (m + p)
        _ = commConst C C' (m + p) * (b * b' / (1 + δ) ^ p) * (1 / (1 + δ) ^ m) := by
            rw [pow_add]; field_simp
        _ ≤ commConst C C' (m + p) * (b * b' / (1 + δ) ^ p) * (2 ^ m / (1 + (n : ℝ)) ^ m) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ commConst C C' (m + p) * (b * b' / (1 + δ) ^ p) * (2 ^ (m + p) / (1 + (n : ℝ)) ^ m) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 (by positivity)) (by positivity)
        _ = _ := by ring

/-- The sum over all cells of a rapidly decreasing function of the distance is bounded. -/
theorem sum_le (κ : ℝ) : ∃ C₁ : ℝ, ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (N : Net κ F) (x : N.Λ), ∑ y, 1 / (1 + N.d x y) ^ 4 ≤ C₁ := by
  refine ⟨4 * κ * 2, ?_⟩
  intro F _ _ _ N x
  have hκ : 0 ≤ κ := by
    have := (Nat.cast_nonneg _).trans (N.growth x 0 le_rfl)
    simpa using this
  have hmaps : ∀ y ∈ (Finset.univ : Finset N.Λ),
      ⌊N.d x y⌋₊ ∈ Finset.univ.image fun y => ⌊N.d x y⌋₊ :=
    fun y hy => Finset.mem_image_of_mem _ hy
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ n ∈ Finset.univ.image (fun y => ⌊N.d x y⌋₊),
        ∑ y ∈ Finset.univ.filter (fun y => ⌊N.d x y⌋₊ = n), 1 / (1 + N.d x y) ^ 4
      ≤ ∑ n ∈ Finset.univ.image (fun y => ⌊N.d x y⌋₊), 4 * κ * (1 / (1 + (n : ℝ)) ^ 2) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hcard : ((Finset.univ.filter fun y => ⌊N.d x y⌋₊ = n).card : ℝ)
            ≤ κ * (1 + ((n : ℝ) + 1)) ^ 2 := by
          refine le_trans ?_ (N.growth x ((n : ℝ) + 1) (by positivity))
          refine Nat.cast_le.2 (Finset.card_le_card fun y hy => ?_)
          have h1 : ⌊N.d x y⌋₊ = n := (Finset.mem_filter.1 hy).2
          have h2 := Nat.lt_floor_add_one (N.d x y)
          rw [h1] at h2
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.le⟩
        have hterm : ∀ y ∈ Finset.univ.filter (fun y => ⌊N.d x y⌋₊ = n),
            1 / (1 + N.d x y) ^ 4 ≤ 1 / (1 + (n : ℝ)) ^ 4 := by
          intro y hy
          have h1 : ⌊N.d x y⌋₊ = n := (Finset.mem_filter.1 hy).2
          have h2 := Nat.floor_le (N.d_nonneg x y)
          rw [h1] at h2
          exact div_le_div_of_nonneg_left zero_le_one (by positivity)
            (pow_le_pow_left₀ (by positivity) (by linarith) 4)
        refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
        rw [nsmul_eq_mul]
        have hn : (0 : ℝ) ≤ n := by positivity
        calc _ ≤ κ * (1 + ((n : ℝ) + 1)) ^ 2 * (1 / (1 + (n : ℝ)) ^ 4) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ ≤ κ * (4 * (1 + (n : ℝ)) ^ 2) * (1 / (1 + (n : ℝ)) ^ 4) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hκ) (by positivity)
              nlinarith
          _ = 4 * κ * (1 / (1 + (n : ℝ)) ^ 2) := by field_simp
    _ = 4 * κ * ∑ n ∈ Finset.univ.image (fun y => ⌊N.d x y⌋₊), 1 / (1 + (n : ℝ)) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ 4 * κ * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le _) (by positivity)

end Net

end LaughlinBerry
