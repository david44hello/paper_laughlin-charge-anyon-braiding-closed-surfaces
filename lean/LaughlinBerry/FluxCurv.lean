-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Generators
public import LaughlinBerry.Heisenberg

@[expose] public section

/-!
# The curvature in the directions of the flux

The curvature is a sum over the cells of local terms of strength `1 / L²`. It depends, up to `1 / L`, only
on the two-form `b ∧ b'`; it tends to zero for two exact forms; and the traces of the curvature and of
products of two curvatures are constant in the flux, up to rapidly small errors.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace Laplacian
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

/-- The operator `(i/2π) F(b, b')` at the flux `a`, for the ground space with the divisor `D`. -/
def LineData.chernAt {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    (M : LineData X) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F) (N : ℕ) (a : closedForms X) (D : X →₀ ℕ) (b b' : closedForms X) : F →L[ℂ] F :=
  chern (fun t : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b') D N) 0 (1, 0) (0, 1)

/-- All ground spaces with `k` pins at the filling have dimension `3ᵍ`. -/
def RankStatement (R : RefSurface) (A : ℝ) (k : ℕ) : Prop := ∃ L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L →
  ∀ N : ℕ, M.Filled N k → ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F) (a : closedForms R.X) (D : R.X →₀ ℕ), D.degree = k →
      Module.finrank ℂ (M.ground W a D N) = 3 ^ R.g

/-- A property that holds for all large `L`, for every line, every number of electrons at the filling, every
Fock representation, every flux and every divisor of degree `k`. -/
def Eventually (R : RefSurface) (A : ℝ) (k : ℕ)
    (p : ∀ (M : MagLine R A) (N : ℕ) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (_ : FockRep M.Space F) (_ : closedForms R.X) (_ : R.X →₀ ℕ), Prop) : Prop :=
  ∃ L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      (W : FockRep M.Space F) (a : closedForms R.X) (D : R.X →₀ ℕ), D.degree = k → p M N F W a D

namespace FluxCurv

open LaughlinGap

/-! ### Sums of local operators -/

section Nets

variable {κ : ℝ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A finite sum of operators that are local at one cell. -/
theorem local_sum {N : Net κ F} {C : ℕ → ℝ} {x : N.Λ} {J : Type} (s : Finset J) {b : J → ℝ}
    {T : J → F →L[ℂ] F} (h : ∀ j ∈ s, N.Local C x (b j) (T j)) :
    N.Local C x (∑ j ∈ s, b j) (∑ j ∈ s, T j) := by
  classical
  have h' : ∀ j, ∃ t : ℕ → F →L[ℂ] F, j ∈ s → (∀ r : ℕ, t r ∈ N.A (N.ball x r)) ∧
      (∀ r m : ℕ, ‖t r‖ ≤ C m * b j / (1 + r) ^ m) ∧ HasSum t (T j) := fun j => by
    by_cases hj : j ∈ s
    · obtain ⟨t, ht⟩ := h j hj
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun hj' => absurd hj' hj⟩
  choose t ht using h'
  refine ⟨fun r => ∑ j ∈ s, t j r, fun r => sum_mem fun j hj => (ht j hj).1 r, fun r m => ?_,
    hasSum_sum fun j hj => (ht j hj).2.2⟩
  refine (norm_sum_le_of_le _ fun j hj => (ht j hj).2.1 r m).trans_eq ?_
  rw [← Finset.sum_div, ← Finset.mul_sum]

/-- Larger constants and a larger strength. -/
theorem local_weaken {N : Net κ F} {C C' : ℕ → ℝ} {x : N.Λ} {b b' : ℝ} {T : F →L[ℂ] F}
    (h : N.Local C x b T) (hb : 0 ≤ b) {q : ℝ} (hbb : b ≤ q * b') (hC : ∀ m, |C m| * q ≤ C' m)
    (hb' : 0 ≤ b') : N.Local C' x b' T := by
  refine h.weaken fun m => ?_
  calc C m * b ≤ |C m| * b := mul_le_mul_of_nonneg_right (le_abs_self _) hb
    _ ≤ |C m| * (q * b') := mul_le_mul_of_nonneg_left hbb (abs_nonneg _)
    _ = |C m| * q * b' := by ring
    _ ≤ C' m * b' := mul_le_mul_of_nonneg_right (hC m) hb'

/-- Scalar multiples. -/
theorem local_smul {N : Net κ F} {C : ℕ → ℝ} {x : N.Λ} {b : ℝ} {T : F →L[ℂ] F}
    (h : N.Local C x b T) (c : ℝ) (hc : 0 ≤ c) : N.Local C x (c * b) (c • T) := by
  obtain ⟨t, h1, h2, h3⟩ := h
  refine ⟨fun r => c • t r, fun r => ?_, fun r m => ?_, h3.const_smul c⟩
  · have : c • t r = (c : ℂ) • t r := (Complex.coe_smul c (t r)).symm
    change c • t r ∈ _
    rw [this]
    exact SMulMemClass.smul_mem _ (h1 r)
  · rw [norm_smul, Real.norm_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left (h2 r m) hc).trans_eq (by ring)

/-- **The sum of the commutators with a local term.** The operators `T y` may have strengths that grow
with the distance. -/
theorem exists_dens (κ : ℝ) (C C' : ℕ → ℝ) (q : ℕ) : ∃ C₂ : ℕ → ℝ, (∀ m, 0 ≤ C₂ m) ∧ ∀ (F : Type)
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (N : Net κ F) (x : N.Λ)
    (b b' : ℝ) (S : F →L[ℂ] F) (T : N.Λ → F →L[ℂ] F), 0 ≤ b → 0 ≤ b' → N.Local C x b S →
    (∀ y, N.Local C' y (b' * (1 + N.d x y) ^ q) (T y)) →
      N.Local C₂ x (b * b') (∑ y, (S * T y - T y * S)) := by
  obtain ⟨C₁, h₁⟩ := Net.Local.comm κ C C' (q + 4)
  obtain ⟨S₀, hS₀⟩ := Net.sum_le κ
  refine ⟨fun m => |C₁ m| * |S₀|, fun m => by positivity, ?_⟩
  intro F _ _ _ N x b b' S T hb hb' hS hT
  have h2 : ∀ y ∈ (Finset.univ : Finset N.Λ),
      N.Local C₁ x (b * b' * (1 / (1 + N.d x y) ^ 4)) (S * T y - T y * S) := fun y _ => by
    have hd := N.d_nonneg x y
    have h3 := h₁ F N x y b (b' * (1 + N.d x y) ^ q) S (T y) hb (by positivity) hS (hT y)
    have h4 : b * (b' * (1 + N.d x y) ^ q) / (1 + N.d x y) ^ (q + 4)
        = b * b' * (1 / (1 + N.d x y) ^ 4) := by
      rw [pow_add]
      field_simp
    rwa [h4] at h3
  have h5 := local_sum _ h2
  rw [← Finset.mul_sum] at h5
  have h6 : 0 ≤ ∑ y, 1 / (1 + N.d x y) ^ 4 := Finset.sum_nonneg fun y _ => by
    have := N.d_nonneg x y
    positivity
  refine local_weaken (q := |S₀|) h5 (by positivity) ?_ (fun m => le_rfl) (by positivity)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((hS₀ F N x).trans (le_abs_self _)) (by positivity)

end Nets

/-! ### Divisors, and ground projections under unitaries -/

/-- Every divisor of degree `k` is given by `k` points. -/
theorem exists_divisor {X : Type} (k : ℕ) : ∀ D : X →₀ ℕ, D.degree = k → ∃ z : Fin k → X, divisor z = D := by
  classical
  induction k with
  | zero =>
    intro D hD
    refine ⟨Fin.elim0, ?_⟩
    rw [(Finsupp.degree_eq_zero_iff D).1 hD]
    simp [divisor]
  | succ k ih =>
    intro D hD
    have h0 : D ≠ 0 := fun h => by simp [h] at hD
    obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 h0
    have hle : Finsupp.single x 1 ≤ D := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hx)
    have h1 : Finsupp.single x 1 + (D - Finsupp.single x 1) = D := add_tsub_cancel_of_le hle
    obtain ⟨z, hz⟩ := ih (D - Finsupp.single x 1) (by
      have h2 := congrArg Finsupp.degree h1
      rw [map_add, hD, Finsupp.degree_single] at h2
      omega)
    refine ⟨Fin.cons x z, ?_⟩
    rw [← h1, ← hz]
    simp [divisor, Fin.sum_univ_succ]

section Gap

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {S : Submodule ℂ F} {H P H' P' : F →L[ℂ] F} {e δ : ℝ}

/-- An eigenvector with the lowest eigenvalue lies in the ground space. -/
theorem eq_of_eig (h : Gapped S H P e δ) (hδ : 0 < δ) {ψ : F} (hψ : ψ ∈ S) (hH : H ψ = (e : ℂ) • ψ) :
    P ψ = ψ := by
  have h1 : P (ψ - P ψ) = 0 := by rw [map_sub, Transport.proj_proj h.proj, sub_self]
  have h2 : H (ψ - P ψ) = (e : ℂ) • (ψ - P ψ) := by
    have h3 : H (P ψ) = (e : ℂ) • P ψ := congrArg (fun T : F →L[ℂ] F => T ψ) h.eig
    rw [map_sub, hH, h3, smul_sub]
  have h4 := h.gap (ψ - P ψ) (S.sub_mem hψ (h.sub ψ)) h1
  rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K] at h4
  have h5 : ((e : ℂ) * ((‖ψ - P ψ‖ : ℝ) : ℂ) ^ 2).re = e * ‖ψ - P ψ‖ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h6 : (e + δ) * ‖ψ - P ψ‖ ^ 2 ≤ e * ‖ψ - P ψ‖ ^ 2 := by
    refine h4.trans_eq ?_
    exact h5
  have h7 : ‖ψ - P ψ‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖ψ - P ψ‖]
  have h8 : ‖ψ - P ψ‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h7 (sq_nonneg _))
  exact (sub_eq_zero.1 (norm_eq_zero.1 h8)).symm

/-- A unitary that intertwines two Hamiltonians intertwines the ground projections. -/
theorem intertwine (hδ : 0 < δ) (h : Gapped S H P e δ) (h' : Gapped S H' P' e δ) (Γ : F ≃ₗᵢ[ℂ] F)
    (hS : ∀ ψ, Γ ψ ∈ S ↔ ψ ∈ S) (hΓ : ∀ ψ, H' (Γ ψ) = Γ (H ψ)) (ψ : F) : P' (Γ ψ) = Γ (P ψ) := by
  have e1 : ∀ φ, P' (Γ (P φ)) = Γ (P φ) := fun φ => by
    refine eq_of_eig h' hδ ((hS _).2 (h.sub φ)) ?_
    have h3 : H (P φ) = (e : ℂ) • P φ := congrArg (fun T : F →L[ℂ] F => T φ) h.eig
    rw [hΓ, h3, map_smul]
  have e2 : ∀ φ, P (Γ.symm (P' φ)) = Γ.symm (P' φ) := fun φ => by
    refine eq_of_eig h hδ ((hS _).1 (by rw [Γ.apply_symm_apply]; exact h'.sub φ)) ?_
    have h3 : H' (P' φ) = (e : ℂ) • P' φ := congrArg (fun T : F →L[ℂ] F => T φ) h'.eig
    have h4 := hΓ (Γ.symm (P' φ))
    rw [Γ.apply_symm_apply, h3] at h4
    rw [← Γ.symm_apply_apply (H (Γ.symm (P' φ))), ← h4, map_smul]
  have e3 : P' (Γ (ψ - P ψ)) = 0 := by
    refine ext_inner_left ℂ fun φ => ?_
    have h5 : ⟪φ, P' (Γ (ψ - P ψ))⟫_ℂ = ⟪P' φ, Γ (ψ - P ψ)⟫_ℂ := (h'.proj.isSelfAdjoint.isSymmetric φ _).symm
    have h6 : ⟪Γ.symm (P' φ), ψ - P ψ⟫_ℂ = ⟪P' φ, Γ (ψ - P ψ)⟫_ℂ := by
      rw [← Γ.inner_map_map, Γ.apply_symm_apply]
    have h7 : ⟪P (Γ.symm (P' φ)), ψ - P ψ⟫_ℂ = ⟪Γ.symm (P' φ), P (ψ - P ψ)⟫_ℂ :=
      h.proj.isSelfAdjoint.isSymmetric _ _
    rw [h5, ← h6, ← e2, h7, map_sub, Transport.proj_proj h.proj, sub_self, inner_zero_right,
      inner_zero_right]
  rw [map_sub, map_sub, e1] at e3
  exact sub_eq_zero.1 e3

end Gap

/-! ### Generators for any finite list of forms -/

/-- The combination `∑ i, t i • B i`. -/
def form {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type} [Fintype ι]
    (B : ι → closedForms X) (t : ι → ℝ) : closedForms X := ∑ i, t i • B i

/-- The local generators for the ground spaces with one divisor `D` and one number of particles, for the
forms `B i`, together with the curvature. -/
structure Gen {R : RefSurface} {A : ℝ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {M : MagLine R A} {W : FockRep M.Space F} {κ : ℝ} (N : SurfNet M W κ) {ι : Type}
    [Fintype ι] (B : ι → closedForms R.X) (D : R.X →₀ ℕ) (Nel : ℕ) (C : ℕ → ℝ)
    (E : (ℕ → ℝ) → ℕ → ℝ) where
  K : closedForms R.X → N.Λ → (ι → ℝ) →ₗ[ℝ] F →L[ℂ] F
  sa : ∀ a x t, IsSelfAdjoint (K a x t)
  loc : ∀ a x t, (∀ i, |t i| ≤ 1) → N.Local C x (1 / M.L) (K a x t)
  loc' : ∀ a x t, (∀ i, |t i| ≤ 1) → M.formFun (form B t) (N.pt x) = 0 →
    N.Local C x (1 / M.L ^ 2) (K a x t)
  remote : ∀ a x (s : ι → ℝ) (r : ℝ), (∀ i, |s i| ≤ 1) → 0 ≤ r →
    (∀ y, M.dist.r (N.pt x) y < r → M.formFun (form B s) y = 0) → ∀ m : ℕ,
      (∀ t : ι → ℝ, (∀ i, |t i| ≤ 1) → ‖K (a + form B s) x t - K a x t‖ ≤ C m / (1 + r) ^ m) ∧
      N.Local C x (C m / (1 + r) ^ m) (K a x s)
  gaugeK : ∀ a c (f : R.X → ℝ) (V : M.Space ≃ₗᵢ[ℂ] M.Space) (Γ : F ≃ₗᵢ[ℂ] F), IsDiff c f →
    M.IsMul (fun x => exp (2 * Real.pi * I * f x)) V → W.IsLift V Γ → ∀ x t ψ,
      K (a + c) x t (Γ ψ) = Γ (K a x t ψ)
  gaugeP : ∀ a c (f : R.X → ℝ) (V : M.Space ≃ₗᵢ[ℂ] M.Space) (Γ : F ≃ₗᵢ[ℂ] F), IsDiff c f →
    M.IsMul (fun x => exp (2 * Real.pi * I * f x)) V → W.IsLift V Γ → ∀ ψ,
      M.P W (a + c) D Nel (Γ ψ) = Γ (M.P W a D Nel ψ)
  smooth : ∀ a t, ContDiff ℝ ∞ fun s : ℝ => M.P W (a + s • form B t) D Nel
  flow : ∀ a t, HasDerivAt (fun s : ℝ => M.P W (a + s • form B t) D Nel)
    (I • ((∑ x, K a x t) * M.P W a D Nel - M.P W a D Nel * ∑ x, K a x t)) 0
  compr : ∀ a t, M.P W a D Nel * (∑ x, K a x t) * M.P W a D Nel = 0
  chern : ∀ a t t', M.chernAt W Nel a D (form B t) (form B t') = (I / (2 * Real.pi)) •
    (M.P W a D Nel * ((∑ x, K a x t) * (∑ x, K a x t') - (∑ x, K a x t') * ∑ x, K a x t) *
      M.P W a D Nel)
  even : closedForms R.X → (F →L[ℂ] F) →ₗ[ℂ] (F →L[ℂ] F)
  even_loc : ∀ a x C' s T, 0 ≤ s → N.Local C' x s T → N.Local (E C') x s (even a T)
  even_comm : ∀ a T, N.IsNeutral T →
    even a T * M.P W a D Nel = M.P W a D Nel * even a T ∧
    M.P W a D Nel * even a T * M.P W a D Nel = M.P W a D Nel * T * M.P W a D Nel
  mem : ∀ a ψ, M.P W a D Nel ψ ∈ W.sector Nel

/-- The ground projection is a projection. -/
theorem P_proj {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    (M : LineData X) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F) (a : closedForms X) (D : X →₀ ℕ) (N : ℕ) : IsStarProjection (M.P W a D N) :=
  isStarProjection_starProjection

theorem form_comp {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type} [Fintype ι] {n : ℕ}
    (B : ι → closedForms X) (e : ι ≃ Fin n) (t : ι → ℝ) :
    ∑ i, (LinearMap.funLeft ℝ ℝ e.symm t) i • B (e.symm i) = form B t := by
  rw [form, ← Equiv.sum_comp e.symm]
  rfl

theorem smul_form {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type} [Fintype ι]
    (B : ι → closedForms X) (t : ι → ℝ) (s : ℝ) : form B (s • t) = s • form B t := by
  simp only [form, Finset.smul_sum, Pi.smul_apply, smul_smul, smul_eq_mul]

theorem add_form {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type} [Fintype ι]
    (B : ι → closedForms X) (t t' : ι → ℝ) : form B (t + t') = form B t + form B t' := by
  simp only [form, ← Finset.sum_add_distrib, Pi.add_apply, add_smul]

/-- **The generators exist** for all large lines, all fluxes and all divisors of degree `k`. -/
theorem exists_gen (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ) {ι : Type} [Fintype ι]
    (B : ι → closedForms R.X) : ∃ (κ L₀ : ℝ) (C : ℕ → ℝ) (E : (ℕ → ℝ) → ℕ → ℝ), 0 < κ ∧ 1 ≤ L₀ ∧
      ∀ M : MagLine R A, L₀ ≤ M.L → ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
        [CompleteSpace F] (W : FockRep M.Space F), ∃ N : SurfNet M W κ,
          ∀ (D : R.X →₀ ℕ) (Nel : ℕ), D.degree = k → Nonempty (Gen N B D Nel C E) := by
  classical
  let e := Fintype.equivFin ι
  let b : Fin (Fintype.card ι) → closedForms R.X := fun i => B (e.symm i)
  obtain ⟨κ, hκ, Hnet⟩ := exists_surfNet A
  obtain ⟨L₁, C, E, hL₁, Hgen⟩ := exists_localGen F2 R A κ k _ b
  obtain ⟨δ, L₂, C', hδ, hL₂, Hham⟩ := exists_localHam F2 R A κ k _ b
  refine ⟨κ, max L₁ L₂, C, E, hκ, hL₁.trans (le_max_left _ _), ?_⟩
  intro M hM F _ _ _ W
  obtain ⟨N⟩ := Hnet R M (hL₁.trans ((le_max_left _ _).trans hM)) F W
  refine ⟨N, fun D Nel hD => ?_⟩
  obtain ⟨z, rfl⟩ := exists_divisor k D hD
  obtain ⟨G⟩ := Hgen M ((le_max_left _ _).trans hM) F W N
  obtain ⟨H⟩ := Hham M ((le_max_right _ _).trans hM) F W N
  let u : (ι → ℝ) →ₗ[ℝ] Fin (Fintype.card ι) → ℝ := LinearMap.funLeft ℝ ℝ e.symm
  have hu : ∀ t, ∑ i, u t i • b i = form B t := form_comp B e
  have hu1 : ∀ {t : ι → ℝ}, (∀ i, |t i| ≤ 1) → ∀ i, |u t i| ≤ 1 := fun ht i => ht _
  -- one direction
  have hline : ∀ (a : closedForms R.X) (t : ι → ℝ), (fun s : ℝ => M.P W (a + s • form B t) (divisor z) Nel) =
      (fun t' : Fin (Fintype.card ι) → ℝ => M.P W (a + ∑ i, t' i • b i) (divisor z) Nel) ∘
        fun s : ℝ => s • u t := fun a t => by
    funext s
    simp only [Function.comp_apply]
    rw [← smul_form, ← hu, map_smul]
  have hK : ∀ (a : closedForms R.X) (t : ι → ℝ), (∑ x, (((ContinuousLinearMap.mul ℂ (F →L[ℂ] F)).flip
      (M.P W a (divisor z) Nel) - ContinuousLinearMap.mul ℂ (F →L[ℂ] F)
        (M.P W a (divisor z) Nel)).restrictScalars ℝ).comp
        ((I • G.K a z x : (Fin (Fintype.card ι) → ℝ) →L[ℝ] F →L[ℂ] F))) (u t) =
      I • ((∑ x, G.K a z x (u t)) * M.P W a (divisor z) Nel -
        M.P W a (divisor z) Nel * ∑ x, G.K a z x (u t)) := fun a t => by
    rw [_root_.sum_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [smul_sub]
  refine ⟨{
    K := fun a x => (G.K a z x : (Fin (Fintype.card ι) → ℝ) →ₗ[ℝ] F →L[ℂ] F) ∘ₗ u
    sa := fun a x t => G.sa a z x (u t)
    loc := fun a x t ht => G.loc a z x (u t) (hu1 ht)
    loc' := fun a x t ht h0 => G.loc' a z x (u t) (hu1 ht) (by rw [hu]; exact h0)
    remote := fun a x s r hs hr h0 m => ?_
    gaugeK := fun a c f V Γ hc hV hΓ x t ψ => G.gauge a c f V Γ hc hV hΓ z x (u t) ψ
    gaugeP := fun a c f V Γ hc hV hΓ ψ => ?_
    smooth := fun a t => ?_
    flow := fun a t => ?_
    compr := fun a t => G.compr a z Nel (u t)
    chern := fun a t t' => ?_
    even := fun a => G.even a z
    even_loc := fun a x C' s T hs hT => G.even_loc a z x C' s T hs hT
    even_comm := fun a T hT => G.even_comm a z Nel T hT
    mem := fun a ψ => (H.gapped a z Nel).sub ψ }⟩
  · have h1 := G.remote a z x (u s) r (hu1 hs) hr (by rw [hu]; exact h0) m
    rw [hu] at h1
    exact ⟨fun t ht => h1.1 (u t) (hu1 ht), h1.2⟩
  · refine intertwine hδ (H.gapped a z Nel) (H.gapped (a + c) z Nel) Γ (fun φ => ?_) (fun φ => ?_) ψ
    · exact FockRep.IsLift.sector W hΓ Nel φ
    · simp only [_root_.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun x _ => H.gauge a c f V Γ hc hV hΓ z x φ
  · rw [hline]
    exact (P_contDiff F2 R A κ k _ b hδ H a z Nel).comp (contDiff_id.smul contDiff_const)
  · rw [hline]
    have h1 : HasDerivAt (fun s : ℝ => s • u t) (u t) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (u t)
    have h2 := G.flow a z Nel
    have h3 : (0 : ℝ) • u t = 0 := zero_smul _ _
    rw [← h3] at h2
    have h4 := h2.comp_hasDerivAt (0 : ℝ) h1
    rw [hK] at h4
    exact h4
  · let ℓ : ℝ × ℝ →L[ℝ] Fin (Fintype.card ι) → ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (u t) + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (u t')
    have hfun : (fun p : ℝ × ℝ => M.P W (a + p.1 • form B t + p.2 • form B t') (divisor z) Nel) =
        (fun t' : Fin (Fintype.card ι) → ℝ => M.P W (a + ∑ i, t' i • b i) (divisor z) Nel) ∘ ℓ := by
      funext p
      have h1 : ℓ p = u (p.1 • t + p.2 • t') := by simp [ℓ]
      simp only [Function.comp_apply]
      rw [h1, hu, add_form, smul_form, smul_form, add_assoc]
    have h2 := G.flow a z Nel
    have h3 : ℓ 0 = 0 := map_zero _
    rw [← h3] at h2
    have h4 := h2.comp (0 : ℝ × ℝ) ℓ.hasFDerivAt
    have h5 : ℓ (1, 0) = u t := by simp [ℓ]
    have h6 : ℓ (0, 1) = u t' := by simp [ℓ]
    rw [LineData.chernAt, LaughlinBerry.chern, curvature, hfun, h4.fderiv]
    simp only [ContinuousLinearMap.comp_apply, h5, h6]
    congr 1
    have h7 : ((fun t' : Fin (Fintype.card ι) → ℝ => M.P W (a + ∑ i, t' i • b i) (divisor z) Nel) ∘ ℓ) 0 =
        M.P W a (divisor z) Nel := by
      simp [h3]
    have h8 : M.P W (a + (0 : ℝ × ℝ).1 • form B t + (0 : ℝ × ℝ).2 • form B t') (divisor z) Nel =
        M.P W a (divisor z) Nel := by simp
    first
      | rw [h7]
      | rw [h8]
    exact curvature_eq (P_proj M.toLineData W a (divisor z) Nel) (G.compr a z Nel (u t))
      (G.compr a z Nel (u t')) (hK a t) (hK a t')

/-! ### The curvature as a sum over the cells -/

section Dens

variable {R : RefSurface} {A : ℝ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {M : MagLine R A} {W : FockRep M.Space F} {κ : ℝ} {N : SurfNet M W κ} {ι : Type}
  [Fintype ι] {B : ι → closedForms R.X} {D : R.X →₀ ℕ} {Nel : ℕ} {C : ℕ → ℝ} {E : (ℕ → ℝ) → ℕ → ℝ}

/-- The part of the curvature at the cell `x`, as a bilinear form. -/
def dens (G : Gen N B D Nel C E) (a : closedForms R.X) (x : N.Λ) (t t' : ι → ℝ) : F →L[ℂ] F :=
  ∑ y, (G.K a x t * G.K a y t' - G.K a y t' * G.K a x t)

theorem dens_add_left (G : Gen N B D Nel C E) (a : closedForms R.X) (x : N.Λ) (t u t' : ι → ℝ) :
    dens G a x (t + u) t' = dens G a x t t' + dens G a x u t' := by
  simp only [dens, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by noncomm_ring

theorem dens_add_right (G : Gen N B D Nel C E) (a : closedForms R.X) (x : N.Λ) (t t' u : ι → ℝ) :
    dens G a x t (t' + u) = dens G a x t t' + dens G a x t u := by
  simp only [dens, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by noncomm_ring

theorem dens_smul_left (G : Gen N B D Nel C E) (a : closedForms R.X) (x : N.Λ) (r : ℝ) (t t' : ι → ℝ) :
    dens G a x (r • t) t' = r • dens G a x t t' := by
  simp only [dens, map_smul, Finset.smul_sum, smul_sub, smul_mul_assoc, mul_smul_comm]

theorem dens_smul_right (G : Gen N B D Nel C E) (a : closedForms R.X) (x : N.Λ) (r : ℝ) (t t' : ι → ℝ) :
    dens G a x t (r • t') = r • dens G a x t t' := by
  simp only [dens, map_smul, Finset.smul_sum, smul_sub, smul_mul_assoc, mul_smul_comm]

theorem sum_dens (G : Gen N B D Nel C E) (a : closedForms R.X) (t t' : ι → ℝ) :
    ∑ x, dens G a x t t' = (∑ x, G.K a x t) * (∑ x, G.K a x t') - (∑ x, G.K a x t') * ∑ x, G.K a x t := by
  simp only [dens, Finset.sum_sub_distrib]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  congr 1
  exact Finset.sum_comm

theorem chern_eq (G : Gen N B D Nel C E) (a : closedForms R.X) (t t' : ι → ℝ) :
    M.chernAt W Nel a D (form B t) (form B t') = (I / (2 * Real.pi)) •
      (M.P W a D Nel * (∑ x, dens G a x t t') * M.P W a D Nel) := by
  rw [G.chern, sum_dens]

theorem norm_factor : ‖(I / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
  rw [norm_div, norm_I, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  rw [div_le_one (by positivity)]
  linarith [Real.pi_gt_three]

theorem norm_P_le (a : closedForms R.X) : ‖M.P W a D Nel‖ ≤ 1 :=
  (P_proj M.toLineData W a D Nel).norm_le

theorem norm_compress_le (a : closedForms R.X) (T : F →L[ℂ] F) :
    ‖M.P W a D Nel * T * M.P W a D Nel‖ ≤ ‖T‖ := by
  have h1 := norm_P_le (W := W) (D := D) (Nel := Nel) a
  calc _ ≤ ‖M.P W a D Nel * T‖ * ‖M.P W a D Nel‖ := norm_mul_le _ _
    _ ≤ ‖M.P W a D Nel * T‖ := mul_le_of_le_one_right (norm_nonneg _) h1
    _ ≤ ‖M.P W a D Nel‖ * ‖T‖ := norm_mul_le _ _
    _ ≤ ‖T‖ := mul_le_of_le_one_left (norm_nonneg _) h1

/-- A sum over the cells. -/
theorem norm_cells_le (N : SurfNet M W κ) {T : N.Λ → F →L[ℂ] F} {c : ℝ} (h : ∀ x, ‖T x‖ ≤ c)
    (hc : 0 ≤ c) : ‖∑ x, T x‖ ≤ κ * M.L ^ 2 * c := by
  refine (norm_sum_le_of_le _ fun x _ => h x).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right N.card hc

/-- A scaled vector of coefficients. -/
theorem scale_le {t : ι → ℝ} {τ : ℝ} (hτ : 0 < τ) (ht : ∀ i, |t i| ≤ τ) : ∀ i, |(τ⁻¹ • t) i| ≤ 1 := by
  intro i
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hτ), inv_mul_le_iff₀ hτ, mul_one]
  exact ht i

theorem loc_scale (G : Gen N B D Nel C E) (a : closedForms R.X) (x : N.Λ) {t : ι → ℝ} {τ : ℝ}
    (hτ : 0 < τ) (ht : ∀ i, |t i| ≤ τ) : N.Local C x (τ * (1 / M.L)) (G.K a x t) := by
  have h := local_smul (G.loc a x (τ⁻¹ • t) (scale_le hτ ht)) τ hτ.le
  rwa [← map_smul, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul] at h

theorem formFun_smul (M : MagLine R A) (r : ℝ) (b : closedForms R.X) (y : R.X) :
    M.formFun (r • b) y = r * M.formFun b y := by
  have h : (r • b).1 (M.E.chart (M.j y)) (M.E.chart (M.j y) y) =
      (r : ℂ) * b.1 (M.E.chart (M.j y)) (M.E.chart (M.j y) y) := by
    change r • (b.1 _ _) = _
    rw [real_smul]
  simp only [MagLine.formFun]
  rw [h]
  ring

theorem formFun_add (M : MagLine R A) (b b' : closedForms R.X) (y : R.X) :
    M.formFun (b + b') y = M.formFun b y + M.formFun b' y := by
  have h : (b + b').1 (M.E.chart (M.j y)) (M.E.chart (M.j y) y) =
      b.1 (M.E.chart (M.j y)) (M.E.chart (M.j y) y) + b'.1 (M.E.chart (M.j y)) (M.E.chart (M.j y) y) := rfl
  simp only [MagLine.formFun]
  rw [h]
  ring

theorem loc_scale' (G : Gen N B D Nel C E) (a : closedForms R.X) (x : N.Λ) {t : ι → ℝ} {τ : ℝ}
    (hτ : 0 < τ) (ht : ∀ i, |t i| ≤ τ) (h0 : M.formFun (form B t) (N.pt x) = 0) :
    N.Local C x (τ * (1 / M.L ^ 2)) (G.K a x t) := by
  have h := local_smul (G.loc' a x (τ⁻¹ • t) (scale_le hτ ht) (by
    rw [smul_form, formFun_smul, h0, mul_zero])) τ hτ.le
  rwa [← map_smul, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul] at h

/-- The strength of the density. -/
theorem dens_local (κ : ℝ) (C : ℕ → ℝ) : ∃ C₂ : ℕ → ℝ, (∀ m, 0 ≤ C₂ m) ∧ ∀ (R : RefSurface) (A : ℝ)
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (M : MagLine R A)
    (W : FockRep M.Space F) (N : SurfNet M W κ) (ι : Type) [Fintype ι] (B : ι → closedForms R.X)
    (D : R.X →₀ ℕ) (Nel : ℕ) (E : (ℕ → ℝ) → ℕ → ℝ) (G : Gen N B D Nel C E) (a : closedForms R.X)
    (x : N.Λ) (t t' : ι → ℝ), (∀ i, |t i| ≤ 1) → (∀ i, |t' i| ≤ 1) →
      N.Local C₂ x (1 / M.L ^ 2) (dens G a x t t') := by
  obtain ⟨C₂, h0, H⟩ := exists_dens κ C C 0
  refine ⟨C₂, h0, ?_⟩
  intro R A F _ _ _ M W N ι _ B D Nel E G a x t t' ht ht'
  have hL := M.L_pos
  have h := H F N.toNet x (1 / M.L) (1 / M.L) (G.K a x t) (fun y => G.K a y t') (by positivity)
    (by positivity) (G.loc a x t ht) (fun y => by rw [pow_zero, mul_one]; exact G.loc a y t' ht')
  have h1 : 1 / M.L * (1 / M.L) = 1 / M.L ^ 2 := by field_simp
  rwa [h1] at h

end Dens

/-- The coordinate vectors. -/
theorem form_single {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type} [Fintype ι]
    [DecidableEq ι] (B : ι → closedForms X) (i : ι) : form B (Pi.single i 1) = B i := by
  rw [form, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem single_le {ι : Type} [DecidableEq ι] (i : ι) : ∀ j, |(Pi.single i 1 : ι → ℝ) j| ≤ 1 := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem bounded (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ) (b b' : closedForms R.X) :
    ∃ C : ℝ, Eventually R A k fun M N F _ _ _ W a D => ‖M.chernAt W N a D b b'‖ ≤ C := by
  obtain ⟨κ, L₀, C, E, hκ, hL₀, H⟩ := exists_gen F2 R A k (ι := Bool) (fun i => if i then b else b')
  obtain ⟨C₂, hC₂, H₂⟩ := dens_local κ C
  refine ⟨κ * (2 * C₂ 2), L₀, ?_⟩
  intro M hM Nel _ F _ _ _ W a D hD
  obtain ⟨N, HN⟩ := H M hM F W
  obtain ⟨G⟩ := HN D Nel hD
  have hL := M.L_pos
  have hb : form (fun i : Bool => if i then b else b') (Pi.single true 1) = b := by rw [form_single]; rfl
  have hb' : form (fun i : Bool => if i then b else b') (Pi.single false 1) = b' := by
    rw [form_single]; rfl
  have h1 := chern_eq G a (Pi.single true 1) (Pi.single false 1)
  rw [hb, hb'] at h1
  rw [h1, norm_smul]
  have h2 : ∀ x, ‖dens G a x (Pi.single true 1) (Pi.single false 1)‖ ≤ 2 * C₂ 2 * (1 / M.L ^ 2) :=
    fun x => (H₂ R A F M W N Bool _ D Nel E G a x _ _ (single_le _) (single_le _)).norm_le (by positivity)
  have h3 := norm_cells_le N h2 (by have := hC₂ 2; positivity)
  calc _ ≤ 1 * ‖∑ x, dens G a x (Pi.single true 1) (Pi.single false 1)‖ :=
        mul_le_mul norm_factor (norm_compress_le a _) (norm_nonneg _) zero_le_one
    _ ≤ κ * M.L ^ 2 * (2 * C₂ 2 * (1 / M.L ^ 2)) := by rw [one_mul]; exact h3
    _ = κ * (2 * C₂ 2) := by field_simp

end FluxCurv

namespace FluxCurv

/-! ### Exact forms -/

section Exact

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The form `df`. -/
def dForm {f : X → ℝ} (hf : SmoothFun f) : closedForms X :=
  ⟨fun χ => dbarC (fun ζ => (f (χ.symm ζ) : ℂ)), by
    refine ⟨fun χ hχ => ?_, fun χ χ' hχ hχ' x hx => ?_, fun χ hχ z hz => ?_⟩
    · exact contDiffOn_dbarC χ.open_target (ofRealCLM.contDiff.comp_contDiffOn (hf χ hχ))
    · exact (dbarC_change hf hχ hχ' hx.1 hx.2).trans (mul_comm _ _)
    · have h3 : ContDiffAt ℝ 2 (fun ζ => f (χ.symm ζ)) z := (hf.contDiffAt hχ hz).of_le (by simp)
      have h4 := laplacian_eq_dC_dbarC (contDiffAt_ofReal h3)
      rw [← laplacian_ofReal h3] at h4
      have h5 := congrArg Complex.im h4
      have h6 : (4 * dC (dbarC fun ζ => (f (χ.symm ζ) : ℂ)) z).im =
          4 * (dC (dbarC fun ζ => (f (χ.symm ζ) : ℂ)) z).im := by
        rw [Complex.mul_im]; norm_num
      rw [ofReal_im, h6] at h5
      change (dC (dbarC fun ζ => (f (χ.symm ζ) : ℂ)) z).im = 0
      linarith⟩

theorem dForm_isDiff {f : X → ℝ} (hf : SmoothFun f) : IsDiff (dForm hf) f :=
  ⟨hf, fun _ _ _ _ => rfl⟩

theorem dForm_add {f g : X → ℝ} (hf : SmoothFun f) (hg : SmoothFun g)
    (hs : SmoothFun fun x => f x + g x) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {z : ℂ}
    (hz : z ∈ χ.target) : (dForm hs).1 χ z = (dForm hf).1 χ z + (dForm hg).1 χ z := by
  have h1 : DifferentiableAt ℝ (fun ζ => (f (χ.symm ζ) : ℂ)) z :=
    (contDiffAt_ofReal ((hf.contDiffAt hχ hz).of_le (m := 1) (n := ∞) (by simp))).differentiableAt one_ne_zero
  have h2 : DifferentiableAt ℝ (fun ζ => (g (χ.symm ζ) : ℂ)) z :=
    (contDiffAt_ofReal ((hg.contDiffAt hχ hz).of_le (m := 1) (n := ∞) (by simp))).differentiableAt one_ne_zero
  change dbarC (fun ζ => ((f (χ.symm ζ) + g (χ.symm ζ) : ℝ) : ℂ)) z =
    dbarC (fun ζ => (f (χ.symm ζ) : ℂ)) z + dbarC (fun ζ => (g (χ.symm ζ) : ℂ)) z
  rw [← dbarC_add h1 h2]
  congr 1
  funext ζ
  exact ofReal_add _ _

/-- The form vanishes at the point. -/
def Van (a : closedForms X) (x : X) : Prop :=
  ∀ χ, HolChart χ → x ∈ χ.source → a.1 χ (χ x) = 0

theorem van_of {a : closedForms X} {x : X} {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ)
    (hx : x ∈ χ.source) (h : a.1 χ (χ x) = 0) : Van a x := fun χ' hχ' hx' => by
  rw [a.2.2.1 χ' χ hχ' hχ x ⟨hx', hx⟩, h, zero_mul]

theorem Van.formFun {R : RefSurface} {A : ℝ} (M : MagLine R A) {a : closedForms R.X} {x : R.X}
    (h : Van a x) : M.formFun a x = 0 := by
  rw [MagLine.formFun, h _ (M.E.chart_hol _) (M.j_mem x)]
  ring

theorem Van.add {a b : closedForms X} {x : X} (h : Van a x) (h' : Van b x) : Van (a + b) x :=
  fun χ hχ hx => by
    change a.1 χ (χ x) + b.1 χ (χ x) = 0
    rw [h χ hχ hx, h' χ hχ hx, add_zero]

theorem Van.sub {a b : closedForms X} {x : X} (h : Van a x) (h' : Van b x) : Van (a - b) x :=
  fun χ hχ hx => by
    change a.1 χ (χ x) - b.1 χ (χ x) = 0
    rw [h χ hχ hx, h' χ hχ hx, sub_zero]

/-- The differential of a function that vanishes on an open set vanishes there. -/
theorem van_dForm {f : X → ℝ} (hf : SmoothFun f) {V : Set X} (hV : IsOpen V) (h : ∀ x ∈ V, f x = 0)
    {x : X} (hx : x ∈ V) : Van (dForm hf) x := by
  intro χ hχ hxχ
  change dbarC (fun ζ => (f (χ.symm ζ) : ℂ)) (χ x) = 0
  have h1 : (fun ζ => (f (χ.symm ζ) : ℂ)) =ᶠ[𝓝 (χ x)] fun _ => 0 := by
    have h2 : ContinuousAt χ.symm (χ x) := χ.continuousAt_symm (χ.map_source hxχ)
    have h3 : χ.symm ⁻¹' V ∈ 𝓝 (χ x) := h2.preimage_mem_nhds (by
      rw [χ.left_inv hxχ]; exact hV.mem_nhds hx)
    filter_upwards [h3] with ζ hζ
    rw [h _ hζ, ofReal_zero]
  rw [dbarC_congr h1, dbarC_const]

/-- **Representatives that vanish near a point.** Every form of a finite list can be changed by an exact
form supported in a given neighbourhood of the point, so that it vanishes near the point. -/
theorem exists_off_point [T2Space X] [IsManifold 𝓘(ℂ) ω X] {ι : Type} (e : ι → closedForms X) {q : X}
    {U : Set X} (hU : IsOpen U) (hq : q ∈ U) : ∃ (f : ι → X → ℝ) (hf : ∀ l, SmoothFun (f l)) (O : Set X),
      IsOpen O ∧ q ∈ O ∧ (∀ l, ∀ x ∉ U, f l x = 0) ∧ ∀ l, ∀ x ∈ O, Van (e l - dForm (hf l)) x := by
  classical
  set χ := chartAt ℂ q with hχdef
  have hχ : HolChart χ := holChart_chartAt q
  have hqs : q ∈ χ.source := mem_chart_source ℂ q
  have hW : χ.target ∩ χ.symm ⁻¹' U ∈ 𝓝 (χ q) := by
    refine Filter.inter_mem (χ.open_target.mem_nhds (χ.map_source hqs)) ?_
    refine (χ.continuousAt_symm (χ.map_source hqs)).preimage_mem_nhds ?_
    rw [χ.left_inv hqs]
    exact hU.mem_nhds hq
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.1 hW
  have hbt : Metric.ball (χ q) r ⊆ χ.target := fun z hz => (hball hz).1
  choose ψ h0 hψs hψ using fun l => LineData.exists_primitive (e l) hχ hr hbt
  let b : ContDiffBump (χ q) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let G : ι → ℂ → ℝ := fun l z => b z * ψ l z
  have hb0 : ∀ z, z ∉ Metric.closedBall (χ q) (r / 2) → b z = 0 := fun z hz => by
    apply b.zero_of_le_dist
    simp only [Metric.mem_closedBall, not_le] at hz
    exact hz.le
  have hGs : ∀ l, ContDiff ℝ ∞ (G l) := fun l => by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Metric.ball (χ q) r
    · exact b.contDiff.contDiffAt.mul ((hψs l).contDiffAt (Metric.isOpen_ball.mem_nhds hz))
    · have hz' : z ∈ (Metric.closedBall (χ q) (r / 2))ᶜ := fun h => hz
        (Metric.closedBall_subset_ball (by linarith) h)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz'] with w hw
      simp only [G, hb0 w hw, zero_mul]
  have hK : Metric.closedBall (χ q) (r / 2) ⊆ Metric.ball (χ q) r :=
    Metric.closedBall_subset_ball (by linarith)
  have hG0 : ∀ l, ∀ z ∉ Metric.closedBall (χ q) (r / 2), G l z = 0 := fun l z hz => by
    simp only [G, hb0 z hz, zero_mul]
  have hf : ∀ l, SmoothFun (LaughlinSurface.ext χ (G l)) := fun l =>
    ext_smooth hχ (hGs l) (isCompact_closedBall _ _) (hK.trans hbt) (hG0 l)
  refine ⟨fun l => LaughlinSurface.ext χ (G l), hf, χ.source ∩ χ ⁻¹' Metric.ball (χ q) (r / 4),
    χ.isOpen_inter_preimage Metric.isOpen_ball, ⟨hqs, Metric.mem_ball_self (by positivity)⟩,
    fun l x hx => ?_, fun l x hx => ?_⟩
  · change LaughlinSurface.ext χ (G l) x = 0
    by_cases hxs : x ∈ χ.source
    · rw [ext_of_mem _ hxs]
      refine hG0 l _ fun hmem => hx ?_
      have := (hball (hK hmem)).2
      rwa [mem_preimage, χ.left_inv hxs] at this
    · exact if_neg hxs
  · refine van_of hχ hx.1 ?_
    have hxr : χ x ∈ Metric.ball (χ q) r := Metric.ball_subset_ball (by linarith) hx.2
    change (e l).1 χ (χ x) - dbarC (fun ζ => (LaughlinSurface.ext χ (G l) (χ.symm ζ) : ℂ)) (χ x) = 0
    rw [hψ l _ hxr, sub_eq_zero]
    refine dbarC_congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hx.2] with ζ hζ
    have hζt : ζ ∈ χ.target := hbt (Metric.ball_subset_ball (by linarith) hζ)
    rw [ext_of_mem _ (χ.map_target hζt), χ.right_inv hζt]
    have h1 : b ζ = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hζ)
    simp only [G, h1, one_mul]

/-- The same for two points. -/
theorem exists_off_pair [T2Space X] [IsManifold 𝓘(ℂ) ω X] {ι : Type} (e : ι → closedForms X) (p q : X) :
    ∃ (f : ι → X → ℝ) (hf : ∀ l, SmoothFun (f l)) (O O' : Set X), IsOpen O ∧ IsOpen O' ∧ p ∈ O ∧ q ∈ O' ∧
      ∀ l, ∀ x ∈ O ∪ O', Van (e l - dForm (hf l)) x := by
  by_cases hpq : p = q
  · subst hpq
    obtain ⟨f, hf, O, hO, hp, -, h⟩ := exists_off_point e isOpen_univ (mem_univ p)
    exact ⟨f, hf, O, O, hO, hO, hp, hp, fun l x hx => h l x (by simpa using hx)⟩
  · obtain ⟨V, U, hV, hU, hpV, hqU, hd⟩ := t2_separation hpq
    obtain ⟨f, hf, O, hO, hp, h0, h⟩ := exists_off_point e hV hpV
    obtain ⟨f', hf', O', hO', hq, h0', h'⟩ := exists_off_point e hU hqU
    have hs : ∀ l, SmoothFun fun x => f l x + f' l x := fun l c hc => (hf l c hc).add (hf' l c hc)
    refine ⟨fun l x => f l x + f' l x, hs, O ∩ V, O' ∩ U, hO.inter hV, hO'.inter hU, ⟨hp, hpV⟩,
      ⟨hq, hqU⟩, fun l x hx => ?_⟩
    have hdis : ∀ {y}, y ∈ V → y ∉ U := fun hy hy' => Set.disjoint_left.1 hd hy hy'
    intro χ hχ hxχ
    have hz := χ.map_source hxχ
    change (e l).1 χ (χ x) - (dForm (hs l)).1 χ (χ x) = 0
    rw [dForm_add (hf l) (hf' l) (hs l) hχ hz]
    rcases hx with hx | hx
    · have h1 : (dForm (hf' l)).1 χ (χ x) = 0 :=
        van_dForm (hf' l) hV (fun y hy => h0' l y (hdis hy)) hx.2 χ hχ hxχ
      have h2 : (e l).1 χ (χ x) - (dForm (hf l)).1 χ (χ x) = 0 := h l x hx.1 χ hχ hxχ
      rw [h1, add_zero, h2]
    · have h1 : (dForm (hf l)).1 χ (χ x) = 0 :=
        van_dForm (hf l) hU (fun y hy => h0 l y fun hy' => hdis hy' hy) hx.2 χ hχ hxχ
      have h2 : (e l).1 χ (χ x) - (dForm (hf' l)).1 χ (χ x) = 0 := h' l x hx.1 χ hχ hxχ
      rw [h1, zero_add, h2]

/-- Combinations of exact forms. -/
theorem isDiff_sum {ι : Type} [Fintype ι] {a : ι → closedForms X} {f : ι → X → ℝ}
    (h : ∀ l, IsDiff (a l) (f l)) (s : ι → ℝ) : IsDiff (∑ l, s l • a l) fun x => ∑ l, s l * f l x := by
  refine ⟨fun c hc => ContDiffOn.sum fun l _ => contDiffOn_const.mul ((h l).1 c hc),
    fun χ hχ z hz => ?_⟩
  have h1 : (∑ l, s l • a l : closedForms X).1 χ z = ∑ l, (s l : ℂ) * (a l).1 χ z := by
    simp [Finset.sum_apply]
  have hd : ∀ l, HasFDerivAt (fun ζ => (f l (χ.symm ζ) : ℂ))
      (fderiv ℝ (fun ζ => (f l (χ.symm ζ) : ℂ)) z) z := fun l =>
    ((contDiffAt_ofReal (((h l).1.contDiffAt hχ hz).of_le (m := 1) (n := ∞) (by simp))).differentiableAt
      one_ne_zero).hasFDerivAt
  have h2 : HasFDerivAt (fun ζ => ((∑ l, s l * f l (χ.symm ζ) : ℝ) : ℂ))
      (∑ l, (s l : ℂ) • fderiv ℝ (fun ζ => (f l (χ.symm ζ) : ℂ)) z) z := by
    have h3 : HasFDerivAt (fun ζ => ∑ l, (s l : ℂ) • (f l (χ.symm ζ) : ℂ))
        (∑ l, (s l : ℂ) • fderiv ℝ (fun ζ => (f l (χ.symm ζ) : ℂ)) z) z :=
      HasFDerivAt.fun_sum fun l _ => (hd l).const_smul (s l : ℂ)
    simp only [ofReal_sum, ofReal_mul]
    exact h3
  rw [h1, dbarC, h2.fderiv, _root_.sum_apply, _root_.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(h l).2 χ hχ z hz, dbarC, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

end Exact

/-! ### Representatives away from two cells -/

/-- For a finite list of forms there are finitely many lists of representatives, modulo exact forms, such
that for every two points one of them vanishes in the balls of radius `ρ L` around both points. -/
theorem exists_off (R : RefSurface) (A : ℝ) {ι : Type} (e : ι → closedForms R.X) :
    ∃ (ν : Type) (_ : Fintype ν) (f : ν → ι → R.X → ℝ) (hf : ∀ n l, SmoothFun (f n l)) (ρ : ℝ), 0 < ρ ∧
      ∀ (M : MagLine R A) (x x' : R.X), ∃ n, ∀ l y, (M.dist.r x y ≤ ρ * M.L ∨ M.dist.r x' y ≤ ρ * M.L) →
        Van (e l - dForm (hf n l)) y := by
  classical
  choose f hf O O' hO hO' hp hq h using fun z : R.X × R.X => exists_off_pair e z.1 z.2
  have hK : ∀ z : R.X × R.X, ∃ K : Set R.X, IsCompact K ∧ K ∈ 𝓝 z.1 ∧ K ⊆ O z := fun z => by
    obtain ⟨K, h1, h2, h3⟩ := local_compact_nhds ((hO z).mem_nhds (hp z))
    exact ⟨K, h3, h1, h2⟩
  have hK' : ∀ z : R.X × R.X, ∃ K : Set R.X, IsCompact K ∧ K ∈ 𝓝 z.2 ∧ K ⊆ O' z := fun z => by
    obtain ⟨K, h1, h2, h3⟩ := local_compact_nhds ((hO' z).mem_nhds (hq z))
    exact ⟨K, h3, h1, h2⟩
  choose K hKc hKn hKO using hK
  choose K' hKc' hKn' hKO' using hK'
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun z => K z ×ˢ K' z)
    fun z => prod_mem_nhds (hKn z) (hKn' z)
  choose c hc Hc using fun z => MagLine.ball_subset R A (K z) (O z) (hKc z) (hO z) (hKO z)
  choose c' hc' Hc' using fun z => MagLine.ball_subset R A (K' z) (O' z) (hKc' z) (hO' z) (hKO' z)
  have hS : 0 ≤ ∑ z ∈ t, (1 / c z + 1 / c' z) := Finset.sum_nonneg fun z _ => by
    have := hc z; have := hc' z; positivity
  set S := ∑ z ∈ t, (1 / c z + 1 / c' z) with hSdef
  have hle : ∀ z ∈ t, 1 / (1 + S) ≤ c z ∧ 1 / (1 + S) ≤ c' z := fun z hz => by
    have h1 := Finset.single_le_sum (f := fun z => 1 / c z + 1 / c' z) (fun z _ => by
      have := hc z; have := hc' z; positivity) hz
    have h2 : 0 < 1 / c z := by have := hc z; positivity
    have h3 : 0 < 1 / c' z := by have := hc' z; positivity
    constructor
    · rw [one_div_le (by linarith) (hc z)]
      linarith
    · rw [one_div_le (by linarith) (hc' z)]
      linarith
  refine ⟨t, inferInstance, fun n => f n, fun n => hf n, 1 / (1 + S), by positivity, fun M x x' => ?_⟩
  have hx : (x, x') ∈ ⋃ z ∈ t, K z ×ˢ K' z := by rw [ht]; trivial
  simp only [mem_iUnion] at hx
  obtain ⟨z, hz, hxz⟩ := hx
  refine ⟨⟨z, hz⟩, fun l y hy => h z l y ?_⟩
  have hL := M.L_pos
  rcases hy with hy | hy
  · exact Or.inl (Hc z M x hxz.1 y (hy.trans (mul_le_mul_of_nonneg_right (hle z hz).1 hL.le)))
  · exact Or.inr (Hc' z M x' hxz.2 y (hy.trans (mul_le_mul_of_nonneg_right (hle z hz).2 hL.le)))

/-! ### Coordinate forms -/

/-- Finitely many exact forms, among which there are the two coordinate differentials near every point. -/
theorem exists_frame (R : RefSurface) (A : ℝ) : ∃ (κ₀ : Type) (_ : Fintype κ₀)
    (c : κ₀ × Fin 2 → closedForms R.X) (S : ℝ), 0 < S ∧ ∀ y : R.X, ∃ (p : κ₀)
      (χ : OpenPartialHomeomorph R.X ℂ), HolChart χ ∧ y ∈ χ.source ∧ (c (p, 0)).1 χ (χ y) = 1 / 2 ∧
      (c (p, 1)).1 χ (χ y) = I / 2 ∧ ∀ (M : MagLine R A) (β : closedForms R.X),
        ‖β.1 χ (χ y)‖ ≤ S * M.L * ‖M.formFun β y‖ := by
  classical
  have hne : Nonempty R.X := ConnectedSpace.toNonempty
  obtain ⟨e⟩ := exists_embedding (X := R.X)
  -- the densities on the discs
  have hdens : ∀ p : R.X, ∃ d : ℝ, 0 < d ∧ ∀ z ∈ Metric.closedBall (chartAt ℂ p p) (3 * e.r p),
      R.h.dens (chartAt ℂ p) z ≤ d := fun p => by
    obtain ⟨d, hd⟩ := (isCompact_closedBall (chartAt ℂ p p) (3 * e.r p)).exists_bound_of_continuousOn
      ((R.h.smooth _ (holChart_chartAt p)).continuousOn.mono (e.disc p))
    refine ⟨max d 1, by positivity, fun z hz => ?_⟩
    exact ((le_abs_self _).trans (hd z hz)).trans (le_max_left _ _)
  choose d hd0 hd using hdens
  set S₀ : ℝ := ∑ p ∈ e.t, |A| * d p with hS₀
  have hS0 : 0 ≤ S₀ := Finset.sum_nonneg fun p _ => by have := hd0 p; positivity
  refine ⟨e.t, inferInstance, fun q => if q.2 = 0 then dForm (e.smooth (e.re q.1)) else
    dForm (e.smooth (e.im q.1)), √S₀ + 1, by positivity, fun y => ?_⟩
  obtain ⟨p, hp, hys, hyb⟩ := e.cover y
  set χ := chartAt ℂ p with hχdef
  have hχ : HolChart χ := holChart_chartAt p
  have hr := e.r_pos p
  have hyt : χ y ∈ χ.target := χ.map_source hys
  -- the bump is one near the point
  have hnear : ∀ᶠ ζ in 𝓝 (χ y), ζ ∈ χ.target ∧ e.F (e.bump p) (χ.symm ζ) = 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hyb] with ζ hζ
    have h1 : ζ ∈ χ.target := e.disc p (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith) hζ))
    refine ⟨h1, e.eq_one p hp _ (χ.map_target h1) ?_⟩
    rw [← hχdef, χ.right_inv h1]
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hζ)
  refine ⟨⟨p, hp⟩, χ, hχ, hys, ?_, ?_, fun M β => ?_⟩
  · simp only [↓reduceIte]
    change dbarC (fun ζ => (e.F (e.re p) (χ.symm ζ) : ℂ)) (χ y) = _
    have h1 : (fun ζ => (e.F (e.re p) (χ.symm ζ) : ℂ)) =ᶠ[𝓝 (χ y)] fun ζ => ((reCLM ζ : ℝ) : ℂ) := by
      filter_upwards [hnear] with ζ hζ
      rw [e.re_eq p hp _ (χ.map_target hζ.1), hζ.2, one_mul, ← hχdef, χ.right_inv hζ.1]
      rfl
    rw [dbarC_congr h1, dbarC]
    have h2 : HasFDerivAt (fun ζ => ((reCLM ζ : ℝ) : ℂ)) (ofRealCLM.comp reCLM) (χ y) :=
      ofRealCLM.hasFDerivAt.comp _ reCLM.hasFDerivAt
    rw [h2.fderiv]
    simp
  · simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
    change dbarC (fun ζ => (e.F (e.im p) (χ.symm ζ) : ℂ)) (χ y) = _
    have h1 : (fun ζ => (e.F (e.im p) (χ.symm ζ) : ℂ)) =ᶠ[𝓝 (χ y)] fun ζ => ((imCLM ζ : ℝ) : ℂ) := by
      filter_upwards [hnear] with ζ hζ
      rw [e.im_eq p hp _ (χ.map_target hζ.1), hζ.2, one_mul, ← hχdef, χ.right_inv hζ.1]
      rfl
    rw [dbarC_congr h1, dbarC]
    have h2 : HasFDerivAt (fun ζ => ((imCLM ζ : ℝ) : ℂ)) (ofRealCLM.comp imCLM) (χ y) :=
      ofRealCLM.hasFDerivAt.comp _ imCLM.hasFDerivAt
    rw [h2.fderiv]
    simp
    ring
  · have hL := M.L_pos
    have hdM := M.h.pos χ hχ _ hyt
    have h1 := Solve.formFun_norm_sq M β hχ hys
    have h2 : M.h.dens χ (χ y) ≤ S₀ := by
      have h3 := (M.cmp χ hχ _ hyt).2
      have h4 : R.h.dens χ (χ y) ≤ d p := hd p _ (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith) hyb))
      have h5 : 0 < R.h.dens χ (χ y) := R.h.pos χ hχ _ hyt
      have h6 := Finset.single_le_sum (f := fun p => |A| * d p)
        (fun p _ => by have := hd0 p; positivity) hp
      calc M.h.dens χ (χ y) ≤ A * R.h.dens χ (χ y) := h3
        _ ≤ |A| * d p := mul_le_mul (le_abs_self _) h4 h5.le (abs_nonneg _)
        _ ≤ S₀ := h6
    have h3 : ‖β.1 χ (χ y)‖ ^ 2 ≤ (√S₀ * M.L * ‖M.formFun β y‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hS0, h1]
      have h4 : S₀ * M.L ^ 2 * (8 * Real.pi ^ 2 * ‖β.1 χ (χ y)‖ ^ 2 / (M.L ^ 2 * M.h.dens χ (χ y))) =
          ‖β.1 χ (χ y)‖ ^ 2 * (8 * Real.pi ^ 2 * (S₀ / M.h.dens χ (χ y))) := by
        field_simp
      rw [h4]
      refine le_mul_of_one_le_right (sq_nonneg _) ?_
      have h5 : 1 ≤ S₀ / M.h.dens χ (χ y) := (one_le_div hdM).2 h2
      nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 1)]
    refine (le_of_sq_le_sq h3 (by positivity)).trans ?_
    gcongr
    linarith

end FluxCurv

namespace FluxCurv

/-! ### The curvature depends only on the two-form -/

/-- The wedge product in any chart at the point, up to one positive factor. -/
theorem wedge_chart {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (h : SurfMetric X) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {x : X} (hx : x ∈ χ.source) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ b b' : closedForms X,
      wedge h b b' x = s * (conj (b.1 χ (χ x)) * b'.1 χ (χ x)).im := by
  set c := chartAt ℂ x with hc
  have hch : HolChart c := holChart_chartAt x
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hd := h.pos c hch _ (c.map_source hcx)
  set d := deriv (fun z => χ (c.symm z)) (c x) with hdd
  have hd0 : d ≠ 0 := deriv_trans_ne h hch hχ hcx hx
  have hd1 : 0 < ‖d‖ ^ 2 := by have := norm_pos_iff.2 hd0; positivity
  refine ⟨4 * ‖d‖ ^ 2 / h.dens c (c x), by positivity, fun b b' => ?_⟩
  rw [wedge, ← hc, b.2.2.1 c χ hch hχ x ⟨hcx, hx⟩, b'.2.2.1 c χ hch hχ x ⟨hcx, hx⟩, ← hdd]
  have h1 : conj (b.1 χ (χ x) * conj d) * (b'.1 χ (χ x) * conj d) =
      ((‖d‖ ^ 2 : ℝ) : ℂ) * (conj (b.1 χ (χ x)) * b'.1 χ (χ x)) := by
    rw [map_mul, conj_conj]
    have : d * conj d = ((‖d‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj']; push_cast; rfl
    rw [← this]; ring
  rw [h1, im_ofReal_mul]
  ring

/-- Every closed form agrees at a given point with a combination of two fixed forms. -/
theorem exists_lin (R : RefSurface) (A : ℝ) {ι₀ : Type} [Fintype ι₀] (B₀ : ι₀ → closedForms R.X) :
    ∃ (κ₀ : Type) (_ : Fintype κ₀) (c : κ₀ × Fin 2 → closedForms R.X) (S : ℝ), 0 < S ∧ ∀ y : R.X,
      ∃ (χ : OpenPartialHomeomorph R.X ℂ) (E₀ E₁ : ι₀ ⊕ κ₀ × Fin 2 → ℝ), HolChart χ ∧ y ∈ χ.source ∧
        (∀ i, |E₀ i| ≤ 1) ∧ (∀ i, |E₁ i| ≤ 1) ∧
        (∀ (M : MagLine R A) (β : closedForms R.X), ‖β.1 χ (χ y)‖ ≤ S * M.L * ‖M.formFun β y‖) ∧
        ∀ β : closedForms R.X, Van (β - form (Sum.elim B₀ c) ((2 * (β.1 χ (χ y)).re) • E₀ +
          (2 * (β.1 χ (χ y)).im) • E₁)) y := by
  classical
  obtain ⟨κ₀, _, c, S, hS, H⟩ := exists_frame R A
  refine ⟨κ₀, inferInstance, c, S, hS, fun y => ?_⟩
  obtain ⟨p, χ, hχ, hy, h0, h1, h2⟩ := H y
  refine ⟨χ, Pi.single (Sum.inr (p, 0)) 1, Pi.single (Sum.inr (p, 1)) 1, hχ, hy, single_le _,
    single_le _, h2, fun β => van_of hχ hy ?_⟩
  rw [add_form, smul_form, smul_form, form_single, form_single]
  change β.1 χ (χ y) - ((2 * (β.1 χ (χ y)).re) • (c (p, 0)).1 χ (χ y) +
    (2 * (β.1 χ (χ y)).im) • (c (p, 1)).1 χ (χ y)) = 0
  rw [h0, h1, real_smul, real_smul]
  have h3 := re_add_im (β.1 χ (χ y))
  push_cast
  linear_combination -h3

/-- Bounds for a combination of two vectors of coefficients. -/
theorem comb_le {ι : Type} {E₀ E₁ : ι → ℝ} (h0 : ∀ i, |E₀ i| ≤ 1) (h1 : ∀ i, |E₁ i| ≤ 1) {w : ℂ} {q : ℝ}
    (hw : ‖w‖ ≤ q) (i : ι) : |((2 * w.re) • E₀ + (2 * w.im) • E₁) i| ≤ 4 * q := by
  have h2 := (abs_re_le_norm w).trans hw
  have h3 := (abs_im_le_norm w).trans hw
  have h4 : 0 ≤ q := (norm_nonneg _).trans hw
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
  have h5 : 2 * |w.re| * |E₀ i| ≤ 2 * q * 1 := by
    have := h0 i
    gcongr
  have h6 : 2 * |w.im| * |E₁ i| ≤ 2 * q * 1 := by
    have := h1 i
    gcongr
  linarith

/-- Forms that vanish at a point, for any finite list. -/
theorem formFun_le_dist' (R : RefSurface) (A : ℝ) {ι : Type} [Fintype ι] (B : ι → closedForms R.X) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : MagLine R A), 1 ≤ M.L → ∀ (t : ι → ℝ) (x : R.X), (∀ i, |t i| ≤ 1) →
      M.formFun (form B t) x = 0 → ∀ y, ‖M.formFun (form B t) y‖ ≤ C * M.dist.r x y / M.L ^ 2 := by
  classical
  obtain ⟨C, hC, H⟩ := MagLine.formFun_le_dist R A fun i => B ((Fintype.equivFin ι).symm i)
  refine ⟨C, hC, fun M hM t x ht h0 y => ?_⟩
  have h1 := form_comp B (Fintype.equivFin ι) t
  have h2 := H M hM (LinearMap.funLeft ℝ ℝ (Fintype.equivFin ι).symm t) x (fun i => ht _)
    (by rw [h1]; exact h0) y
  rwa [h1] at h2

/-- A generator for a form that vanishes at the cell `x` has at the cell `y` the strength
`(1 + d(x, y)) / L²`. -/
theorem loc_dist (R : RefSurface) (A : ℝ) (C : ℕ → ℝ) {ι : Type} [Fintype ι] (B : ι → closedForms R.X)
    {S : ℝ} (hS : 0 < S) (HB : ∀ y : R.X, ∃ (χ : OpenPartialHomeomorph R.X ℂ) (E₀ E₁ : ι → ℝ),
      HolChart χ ∧ y ∈ χ.source ∧ (∀ i, |E₀ i| ≤ 1) ∧ (∀ i, |E₁ i| ≤ 1) ∧
        (∀ (M : MagLine R A) (β : closedForms R.X), ‖β.1 χ (χ y)‖ ≤ S * M.L * ‖M.formFun β y‖) ∧
        ∀ β : closedForms R.X, Van (β - form B ((2 * (β.1 χ (χ y)).re) • E₀ +
          (2 * (β.1 χ (χ y)).im) • E₁)) y) :
    ∃ C' : ℕ → ℝ, ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      (M : MagLine R A) (W : FockRep M.Space F) (κ : ℝ) (N : SurfNet M W κ) (D : R.X →₀ ℕ) (Nel : ℕ)
      (E : (ℕ → ℝ) → ℕ → ℝ) (G : Gen N B D Nel C E), 1 ≤ M.L → ∀ (a : closedForms R.X) (x : N.Λ)
      (t : ι → ℝ) (τ : ℝ), 0 < τ → (∀ i, |t i| ≤ τ) → M.formFun (form B t) (N.pt x) = 0 →
        ∀ y, N.Local C' y (τ * (1 / M.L ^ 2) * (1 + N.d x y) ^ 1) (G.K a y t) := by
  obtain ⟨Cd, hCd, Hd⟩ := formFun_le_dist' R A B
  set S₂ : ℝ := 1 + 4 * (S * Cd) with hS₂
  have hS₂0 : 0 < S₂ := by positivity
  refine ⟨fun m => (|C m| + |C m|) * S₂, ?_⟩
  intro F _ _ _ M W κ N D Nel E G hL a x t τ hτ ht h0 y
  have hL0 := M.L_pos
  have hd := N.d_nonneg x y
  -- the case of coefficients at most one
  have key : ∀ t : ι → ℝ, (∀ i, |t i| ≤ 1) → M.formFun (form B t) (N.pt x) = 0 →
      N.Local (fun m => (|C m| + |C m|) * S₂) y (1 / M.L ^ 2 * (1 + N.d x y)) (G.K a y t) := by
    intro t ht h0
    obtain ⟨χ, E₀, E₁, -, -, hE₀, hE₁, H1, H2⟩ := HB (N.pt y)
    set w := (form B t).1 χ (χ (N.pt y)) with hw
    set V : ι → ℝ := (2 * w.re) • E₀ + (2 * w.im) • E₁ with hV
    have h1 : ‖w‖ ≤ S * Cd * N.d x y / M.L := by
      refine (H1 M (form B t)).trans ?_
      have h2 := Hd M hL t (N.pt x) ht h0 (N.pt y)
      rw [← N.d_eq] at h2
      calc S * M.L * ‖M.formFun (form B t) (N.pt y)‖ ≤ S * M.L * (Cd * N.d x y / M.L ^ 2) := by gcongr
        _ = _ := by field_simp
    have hV1 : ∀ i, |V i| ≤ S₂ * (1 + N.d x y) / M.L := fun i => by
      refine (comb_le hE₀ hE₁ h1 i).trans ?_
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hL0.le
      have : 0 < S * Cd := by positivity
      rw [hS₂]
      nlinarith
    have hV2 : ∀ i, |(t - V) i| ≤ S₂ * (1 + N.d x y) := fun i => by
      rw [Pi.sub_apply]
      refine (abs_sub _ _).trans ?_
      have h3 := comb_le hE₀ hE₁ h1 i
      have h4 : S * Cd * N.d x y / M.L ≤ S * Cd * N.d x y := div_le_self (by positivity) hL
      have h5 := ht i
      have : 0 < S * Cd := by positivity
      rw [hS₂]
      change |t i| + |V i| ≤ _
      nlinarith
    have h3 : M.formFun (form B (t - V)) (N.pt y) = 0 := by
      have h4 : form B (t - V) = form B t - form B V := by
        have h5 := add_form B (t - V) V
        rw [sub_add_cancel] at h5
        exact eq_sub_of_add_eq h5.symm
      rw [h4]
      exact (H2 (form B t)).formFun M
    have hp : 0 < S₂ * (1 + N.d x y) := by positivity
    have h5 := loc_scale' G a y hp hV2 h3
    have h6 := loc_scale G a y (by positivity : 0 < S₂ * (1 + N.d x y) / M.L) hV1
    have h7 : S₂ * (1 + N.d x y) / M.L * (1 / M.L) = S₂ * (1 + N.d x y) * (1 / M.L ^ 2) := by field_simp
    rw [h7] at h6
    have h8 := h5.add h6
    rw [← map_add, sub_add_cancel] at h8
    refine local_weaken (q := S₂) h8 (by positivity) (by rw [mul_assoc, mul_comm (1 + N.d x y)]) (fun m => ?_)
      (by positivity)
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) hS₂0.le
  have h1 := local_smul (key (τ⁻¹ • t) (scale_le hτ ht) (by rw [smul_form, formFun_smul, h0, mul_zero]))
    τ hτ.le
  rw [← map_smul, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul, ← mul_assoc] at h1
  rwa [pow_one]

theorem wedge_bound (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k q : ℕ)
    (b b' : Fin q → closedForms R.X) (h : ∀ x, ∑ j, wedge R.h (b j) (b' j) x = 0) :
    ∃ C : ℝ, Eventually R A k fun M N F _ _ _ W a D => ‖∑ j, M.chernAt W N a D (b j) (b' j)‖ ≤ C / M.L := by
  classical
  obtain ⟨κ₀, _, c, S, hS, HB⟩ := exists_lin R A (Sum.elim b b')
  set B : (Fin q ⊕ Fin q) ⊕ κ₀ × Fin 2 → closedForms R.X := Sum.elim (Sum.elim b b') c with hB
  obtain ⟨κ, L₀, C, E, hκ, hL₀, H⟩ := exists_gen F2 R A k B
  obtain ⟨C', HC'⟩ := loc_dist R A C B hS HB
  obtain ⟨C₂, hC₂, H₂⟩ := exists_dens κ C C 0
  obtain ⟨C₃, hC₃, H₃⟩ := exists_dens κ C C' 1
  -- the sizes of the forms
  choose Cb hCb Hb using fun j => MagLine.formFun_le R A (b j)
  choose Cb' hCb' Hb' using fun j => MagLine.formFun_le R A (b' j)
  set Q : ℝ := ∑ j, (Cb j + Cb' j) with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun j _ => by have := hCb j; have := hCb' j; positivity
  have hQ1 : ∀ j, Cb j ≤ Q ∧ Cb' j ≤ Q := fun j => by
    have h1 := Finset.single_le_sum (f := fun j => Cb j + Cb' j)
      (fun j _ => by have := hCb j; have := hCb' j; positivity) (Finset.mem_univ j)
    have := hCb j; have := hCb' j
    constructor <;> linarith
  set S₁ : ℝ := 1 + 4 * (S * Q) with hS₁
  have hS₁0 : 0 < S₁ := by positivity
  set Z : ℝ := 2 * (2 * C₂ 2 * S₁ + 2 * C₃ 2 * S₁ ^ 2) with hZ
  have hZ0 : 0 ≤ Z := by have := hC₂ 2; have := hC₃ 2; positivity
  refine ⟨κ * (q * Z), L₀, ?_⟩
  intro M hM Nel _ F _ _ _ W a D hD
  obtain ⟨N, HN⟩ := H M hM F W
  obtain ⟨G⟩ := HN D Nel hD
  have hL1 : 1 ≤ M.L := hL₀.trans hM
  have hL := M.L_pos
  let T : Fin q → (Fin q ⊕ Fin q) ⊕ κ₀ × Fin 2 → ℝ := fun j => Pi.single (Sum.inl (Sum.inl j)) 1
  let T' : Fin q → (Fin q ⊕ Fin q) ⊕ κ₀ × Fin 2 → ℝ := fun j => Pi.single (Sum.inl (Sum.inr j)) 1
  have hT : ∀ j, form B (T j) = b j := fun j => by rw [form_single]; rfl
  have hT' : ∀ j, form B (T' j) = b' j := fun j => by rw [form_single]; rfl
  -- the density at one cell
  have key : ∀ x, ‖∑ j, (dens G a x (T j) (T' j) - dens G a x (T' j) (T j))‖ ≤ q * Z * (1 / M.L ^ 3) := by
    intro x
    obtain ⟨χ, E₀, E₁, hχ, hx, hE₀, hE₁, H1, H2'⟩ := HB (N.pt x)
    let w : Fin q → ℂ := fun j => (b j).1 χ (χ (N.pt x))
    let w' : Fin q → ℂ := fun j => (b' j).1 χ (χ (N.pt x))
    let U : Fin q → (Fin q ⊕ Fin q) ⊕ κ₀ × Fin 2 → ℝ := fun j =>
      (2 * (w j).re) • E₀ + (2 * (w j).im) • E₁
    let U' : Fin q → (Fin q ⊕ Fin q) ⊕ κ₀ × Fin 2 → ℝ := fun j =>
      (2 * (w' j).re) • E₀ + (2 * (w' j).im) • E₁
    have hw : ∀ j, ‖w j‖ ≤ S * Q := fun j => by
      refine (H1 M (b j)).trans ?_
      calc S * M.L * ‖M.formFun (b j) (N.pt x)‖ ≤ S * M.L * (Q / M.L) := by
            gcongr
            exact (Hb j M _).trans (div_le_div_of_nonneg_right (hQ1 j).1 hL.le)
        _ = S * Q := by field_simp
    have hw' : ∀ j, ‖w' j‖ ≤ S * Q := fun j => by
      refine (H1 M (b' j)).trans ?_
      calc S * M.L * ‖M.formFun (b' j) (N.pt x)‖ ≤ S * M.L * (Q / M.L) := by
            gcongr
            exact (Hb' j M _).trans (div_le_div_of_nonneg_right (hQ1 j).2 hL.le)
        _ = S * Q := by field_simp
    have hU : ∀ j i, |U j i| ≤ S₁ := fun j i => (comb_le hE₀ hE₁ (hw j) i).trans (by rw [hS₁]; linarith)
    have hU' : ∀ j i, |U' j i| ≤ S₁ := fun j i => (comb_le hE₀ hE₁ (hw' j) i).trans (by rw [hS₁]; linarith)
    have hsub : ∀ t u : (Fin q ⊕ Fin q) ⊕ κ₀ × Fin 2 → ℝ, form B (t - u) = form B t - form B u := by
      intro t u
      have h5 := add_form B (t - u) u
      rw [sub_add_cancel] at h5
      exact eq_sub_of_add_eq h5.symm
    have hDb : ∀ j i, |(T j - U j) i| ≤ S₁ := fun j i => by
      rw [Pi.sub_apply]
      refine (abs_sub _ _).trans ?_
      have h1 := single_le (Sum.inl (Sum.inl j) : (Fin q ⊕ Fin q) ⊕ κ₀ × Fin 2) i
      have h2 := comb_le hE₀ hE₁ (hw j) i
      change |T j i| + |U j i| ≤ _
      rw [hS₁]
      exact add_le_add h1 h2
    have hDb' : ∀ j i, |(T' j - U' j) i| ≤ S₁ := fun j i => by
      rw [Pi.sub_apply]
      refine (abs_sub _ _).trans ?_
      have h1 := single_le (Sum.inl (Sum.inr j) : (Fin q ⊕ Fin q) ⊕ κ₀ × Fin 2) i
      have h2 := comb_le hE₀ hE₁ (hw' j) i
      change |T' j i| + |U' j i| ≤ _
      rw [hS₁]
      exact add_le_add h1 h2
    have hD0 : ∀ j, M.formFun (form B (T j - U j)) (N.pt x) = 0 := fun j => by
      rw [hsub, hT]
      exact (H2' (b j)).formFun M
    have hD0' : ∀ j, M.formFun (form B (T' j - U' j)) (N.pt x) = 0 := fun j => by
      rw [hsub, hT']
      exact (H2' (b' j)).formFun M
    -- two estimates
    have e1 : ∀ t t' : (Fin q ⊕ Fin q) ⊕ κ₀ × Fin 2 → ℝ, (∀ i, |t i| ≤ S₁) →
        M.formFun (form B t) (N.pt x) = 0 → (∀ i, |t' i| ≤ 1) →
        ‖dens G a x t t'‖ ≤ 2 * C₂ 2 * S₁ * (1 / M.L ^ 3) := fun t t' ht h0 ht' => by
      have h1 := H₂ F N.toNet x (S₁ * (1 / M.L ^ 2)) (1 / M.L) (G.K a x t) (fun y => G.K a y t')
        (by positivity) (by positivity) (loc_scale' G a x hS₁0 ht h0)
        (fun y => by rw [pow_zero, mul_one]; exact G.loc a y t' ht')
      refine (h1.norm_le (by positivity)).trans_eq ?_
      field_simp
    have e2 : ∀ t t' : (Fin q ⊕ Fin q) ⊕ κ₀ × Fin 2 → ℝ, (∀ i, |t i| ≤ S₁) → (∀ i, |t' i| ≤ S₁) →
        M.formFun (form B t') (N.pt x) = 0 →
        ‖dens G a x t t'‖ ≤ 2 * C₃ 2 * S₁ ^ 2 * (1 / M.L ^ 3) := fun t t' ht ht' h0 => by
      have h1 := H₃ F N.toNet x (S₁ * (1 / M.L)) (S₁ * (1 / M.L ^ 2)) (G.K a x t) (fun y => G.K a y t')
        (by positivity) (by positivity) (loc_scale G a x hS₁0 ht)
        (HC' F M W κ N D Nel E G hL1 a x t' S₁ hS₁0 ht' h0)
      refine (h1.norm_le (by positivity)).trans_eq ?_
      field_simp
    -- the main terms cancel
    have hmain : ∑ j, (dens G a x (U j) (U' j) - dens G a x (U' j) (U j)) = 0 := by
      have h1 : ∀ j, dens G a x (U j) (U' j) - dens G a x (U' j) (U j) =
          (4 * (conj (w j) * w' j).im) • (dens G a x E₀ E₁ - dens G a x E₁ E₀) := fun j => by
        have h2 : (conj (w j) * w' j).im = (w j).re * (w' j).im - (w j).im * (w' j).re := by
          rw [mul_im, conj_re, conj_im]; ring
        rw [h2]
        simp only [U, U', dens_add_left, dens_add_right, dens_smul_left, dens_smul_right]
        module
      simp only [h1]
      rw [← Finset.sum_smul, ← Finset.mul_sum]
      obtain ⟨s, hs, Hs⟩ := wedge_chart R.h hχ hx
      have h3 := h (N.pt x)
      simp only [Hs] at h3
      rw [← Finset.mul_sum] at h3
      have h4 : ∑ j, (conj (w j) * w' j).im = 0 := (mul_eq_zero.1 h3).resolve_left hs
      rw [h4, mul_zero, zero_smul]
    have hsplit : ∀ j, dens G a x (T j) (T' j) - dens G a x (T' j) (T j) =
        (dens G a x (U j) (U' j) - dens G a x (U' j) (U j)) +
        (dens G a x (T j - U j) (T' j) + dens G a x (U j) (T' j - U' j) -
          (dens G a x (T' j - U' j) (T j) + dens G a x (U' j) (T j - U j))) := fun j => by
      have h1 : dens G a x (T j) (T' j) = dens G a x (T j - U j) (T' j) + (dens G a x (U j) (T' j - U' j) +
          dens G a x (U j) (U' j)) := by
        rw [← dens_add_right, sub_add_cancel, ← dens_add_left, sub_add_cancel]
      have h2 : dens G a x (T' j) (T j) = dens G a x (T' j - U' j) (T j) + (dens G a x (U' j) (T j - U j) +
          dens G a x (U' j) (U j)) := by
        rw [← dens_add_right, sub_add_cancel, ← dens_add_left, sub_add_cancel]
      rw [h1, h2]
      abel
    rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib, hmain, zero_add]
    have hj : ∀ j ∈ (Finset.univ : Finset (Fin q)), ‖dens G a x (T j - U j) (T' j) +
        dens G a x (U j) (T' j - U' j) - (dens G a x (T' j - U' j) (T j) + dens G a x (U' j) (T j - U j))‖ ≤
          Z * (1 / M.L ^ 3) := fun j _ => by
      have h1 := e1 _ (T' j) (hDb j) (hD0 j) (single_le _)
      have h2 := e2 (U j) _ (hU j) (hDb' j) (hD0' j)
      have h3 := e1 _ (T j) (hDb' j) (hD0' j) (single_le _)
      have h4 := e2 (U' j) _ (hU' j) (hDb j) (hD0 j)
      refine (norm_sub_le_of_le (norm_add_le_of_le h1 h2) (norm_add_le_of_le h3 h4)).trans_eq ?_
      rw [hZ]; ring
    refine (norm_sum_le_of_le _ hj).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- the sum over the cells
  have hanti : ∀ j, ∑ x, dens G a x (T' j) (T j) = -∑ x, dens G a x (T j) (T' j) := fun j => by
    rw [sum_dens, sum_dens, neg_sub]
  have hhalf : ∑ j, ∑ x, dens G a x (T j) (T' j) =
      (1 / 2 : ℂ) • ∑ x, ∑ j, (dens G a x (T j) (T' j) - dens G a x (T' j) (T j)) := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset N.Λ)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_sub_distrib, hanti, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
    norm_num
  have h1 : ∑ j, M.chernAt W Nel a D (b j) (b' j) = (I / (2 * Real.pi)) •
      (M.P W a D Nel * (∑ j, ∑ x, dens G a x (T j) (T' j)) * M.P W a D Nel) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hT j, ← hT' j, chern_eq G]
  rw [h1, norm_smul]
  have h2 := norm_cells_le N key (by positivity)
  calc _ ≤ 1 * ‖∑ j, ∑ x, dens G a x (T j) (T' j)‖ :=
        mul_le_mul norm_factor (norm_compress_le a _) (norm_nonneg _) zero_le_one
    _ ≤ κ * M.L ^ 2 * (q * Z * (1 / M.L ^ 3)) := by
        rw [one_mul, hhalf, norm_smul]
        have h3 : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
        exact (mul_le_of_le_one_left (norm_nonneg _) h3).trans h2
    _ = κ * (q * Z) / M.L := by field_simp

end FluxCurv

namespace FluxCurv

/-! ### Frames of the ground space, and their transport -/

/-- The mean value inequality on the unit interval. -/
theorem norm_sub_le_of_deriv {f : ℝ → ℂ} {ε : ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ f', HasDerivAt f f' t ∧ ‖f'‖ ≤ ε) : ‖f 1 - f 0‖ ≤ ε := by
  have hε : 0 ≤ ε := by
    obtain ⟨f', -, h⟩ := hd (1 / 2) ⟨by norm_num, by norm_num⟩
    exact (norm_nonneg _).trans h
  by_cases hw : f 1 - f 0 = 0
  · rw [hw, norm_zero]; exact hε
  have hw' : ‖f 1 - f 0‖ ≠ 0 := norm_ne_zero_iff.2 hw
  set u : ℂ := conj (f 1 - f 0) / ‖f 1 - f 0‖ with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, norm_conj, norm_real, norm_norm, div_self hw']
  choose! f' hf' using hd
  obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope (fun t => (u * f t).re) (fun t => (u * f' t).re)
    zero_lt_one (continuous_re.comp_continuousOn (continuousOn_const.mul hc)) fun t ht =>
      reCLM.hasFDerivAt.comp_hasDerivAt t ((hf' t ht).1.const_mul u)
  have h1 : (u * f 1).re - (u * f 0).re = ‖f 1 - f 0‖ := by
    rw [← sub_re, ← mul_sub, hu, div_mul_eq_mul_div, conj_mul', ← ofReal_pow, ← ofReal_div, ofReal_re]
    field_simp
  rw [h1, sub_zero, div_one] at hc2
  rw [← hc2]
  calc (u * f' c).re ≤ ‖u * f' c‖ := re_le_norm _
    _ = ‖f' c‖ := by rw [norm_mul, hu1, one_mul]
    _ ≤ ε := (hf' c hc1).2

section Frames

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Transport of a frame.** Matrix elements of an operator that almost commutes with the generators
change little. -/
theorem exists_transport {p : ℝ → F →L[ℂ] F} (hp : ∀ s, IsStarProjection (p s)) (hs : ContDiff ℝ ∞ p)
    {K : ℝ → F →L[ℂ] F} (hK : ∀ s, IsSelfAdjoint (K s))
    (hd : ∀ s, HasDerivAt p (I • (K s * p s - p s * K s)) s) (h0 : ∀ s, p s * K s * p s = 0) {r : ℕ}
    {ψ : Fin r → F} (ho : Orthonormal ℂ ψ) (hm : ∀ i, p 0 (ψ i) = ψ i) :
    ∃ φ : Fin r → F, Orthonormal ℂ φ ∧ (∀ i, p 1 (φ i) = φ i) ∧ ∀ (S : F →L[ℂ] F) (ε : ℝ),
      (∀ s, ‖S * K s - K s * S‖ ≤ ε) → ∀ i j, ‖⟪φ i, S (φ j)⟫_ℂ - ⟪ψ i, S (ψ j)⟫_ℂ‖ ≤ ε := by
  have hdc : Continuous (deriv p) := hs.continuous_deriv (by simp)
  have hA : Continuous fun t => deriv p t * p t - p t * deriv p t :=
    (hdc.mul hs.continuous).sub (hs.continuous.mul hdc)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.continuousOn (s := Icc (0 : ℝ) 1))
  choose χ hχc hχ0 hχ using fun i => Transport.exists_ode (A := fun t => deriv p t * p t - p t * deriv p t)
    ∅ hA.continuousOn (M := B) (fun t ht _ => hB t ht) (continuous_const (y := ψ i))
  have hode : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (χ i) ((deriv p t * p t - p t * deriv p t) (χ i t)) t := fun i t ht => by
    simpa using hχ i t ht (by simp) 0 (hasDerivAt_const t (ψ i))
  have hpar : ∀ i, IsParallel p (χ i) := fun i =>
    Transport.isParallel_of_ode (p' := deriv p) (fun t _ => hp t) hs.continuous.continuousOn ∅
      (fun t _ _ => (hs.differentiable (by simp) t).hasDerivAt) (hχc i).continuousOn
      (by rw [hχ0, hm]) fun t ht _ => hode i t ht
  have hvel : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (χ i) (I • K t (χ i t)) t := fun i t ht => by
    have h1 := hode i t ht
    have hr : p t (χ i t) = χ i t := (hpar i).2.1 t (Ioo_subset_Icc_self ht)
    have h2 : p t (K t (χ i t)) = 0 := by
      have := congrArg (fun T : F →L[ℂ] F => T (χ i t)) (h0 t)
      simpa [hr] using this
    rw [(hd t).deriv] at h1
    convert h1 using 1
    simp [hr, h2, Transport.proj_proj (hp t)]
  have hn : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ‖χ i t‖ = 1 := fun i t ht => by
    rw [(hpar i).norm_eq (fun t _ => hp t) t ht, hχ0 i, ho.norm_eq_one]
  have key : ∀ (S : F →L[ℂ] F) (ε : ℝ), (∀ s, ‖S * K s - K s * S‖ ≤ ε) → ∀ i j,
      ‖⟪χ i 1, S (χ j 1)⟫_ℂ - ⟪χ i 0, S (χ j 0)⟫_ℂ‖ ≤ ε := by
    intro S ε hε i j
    refine norm_sub_le_of_deriv (f := fun t => ⟪χ i t, S (χ j t)⟫_ℂ)
      ((hχc i).inner (S.continuous.comp (hχc j))).continuousOn fun t ht => ?_
    have h1 := (hvel i t ht).inner ℂ (S.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt t (hvel j t ht))
    refine ⟨_, h1, ?_⟩
    have hKs : ⟪K t (χ i t), S (χ j t)⟫_ℂ = ⟪χ i t, K t (S (χ j t))⟫_ℂ := (hK t).isSymmetric _ _
    have h2 : ⟪χ i t, S (I • K t (χ j t))⟫_ℂ + ⟪I • K t (χ i t), S (χ j t)⟫_ℂ =
        I * ⟪χ i t, (S * K t - K t * S) (χ j t)⟫_ℂ := by
      rw [map_smul, inner_smul_right, inner_smul_left, hKs, conj_I]
      simp only [sub_apply, mul_apply_eq_comp, inner_sub_right]
      ring
    refine (congrArg norm h2).trans_le ?_
    rw [norm_mul, norm_I, one_mul]
    have ht' := Ioo_subset_Icc_self ht
    calc _ ≤ ‖χ i t‖ * ‖(S * K t - K t * S) (χ j t)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (ε * 1) := by
          rw [hn i t ht']
          refine mul_le_mul_of_nonneg_left (((S * K t - K t * S).le_opNorm _).trans ?_) zero_le_one
          rw [hn j t ht']
          exact mul_le_mul_of_nonneg_right (hε t) zero_le_one
      _ = ε := by ring
  refine ⟨fun i => χ i 1, ?_, fun i => (hpar i).2.1 1 ⟨zero_le_one, le_rfl⟩, fun S ε hε i j => ?_⟩
  · rw [orthonormal_iff_ite] at ho ⊢
    intro i j
    have h1 := key 1 0 (fun s => by simp) i j
    have h2 := sub_eq_zero.1 (norm_le_zero_iff.1 h1)
    simp only [hχ0] at h2
    exact h2.trans (ho i j)
  · have h1 := key S ε hε i j
    simpa only [hχ0] using h1

/-- The vectors form an orthonormal basis of the range of the projection. -/
structure IsFrame (P : F →L[ℂ] F) {r : ℕ} (ψ : Fin r → F) : Prop where
  orth : Orthonormal ℂ ψ
  mem : ∀ i, P (ψ i) = ψ i
  spec : ∀ v, P v = ∑ i, ⟪ψ i, v⟫_ℂ • ψ i

end Frames

section Ground

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] {M : LineData X}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F}
  {a : closedForms X} {D : X →₀ ℕ} {N : ℕ}

/-- An orthonormal family in the ground space with the right number of elements is a basis, and gives the
trace. -/
theorem frame_of_mem {r : ℕ} (hr : 0 < r) (hG : Module.finrank ℂ (M.ground W a D N) = r) {ψ : Fin r → F}
    (ho : Orthonormal ℂ ψ) (hm : ∀ i, M.P W a D N (ψ i) = ψ i) :
    IsFrame (M.P W a D N) ψ ∧ ∀ T : F →L[ℂ] F, M.tr W a D N T = ∑ i, ⟪ψ i, T (ψ i)⟫_ℂ := by
  have hfin : FiniteDimensional ℂ (M.ground W a D N) := Module.finite_of_finrank_pos (by omega)
  have hcl : (M.ground W a D N).topologicalClosure = M.ground W a D N :=
    (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq
  have hfin' : FiniteDimensional ℂ (M.ground W a D N).topologicalClosure := by rw [hcl]; exact hfin
  have hG' : Module.finrank ℂ (M.ground W a D N).topologicalClosure = r := by rw [hcl]; exact hG
  have hne : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hmem : ∀ i, ψ i ∈ (M.ground W a D N).topologicalClosure := fun i =>
    Submodule.starProjection_eq_self_iff.1 (hm i)
  let v : Fin r → (M.ground W a D N).topologicalClosure := fun i => ⟨ψ i, hmem i⟩
  have hv : Orthonormal ℂ v :=
    ((M.ground W a D N).topologicalClosure.subtypeₗᵢ.orthonormal_comp_iff).1 ho
  let b₀ := basisOfOrthonormalOfCardEqFinrank hv (by rw [hG', Fintype.card_fin])
  have hb₀ : ⇑b₀ = v := coe_basisOfOrthonormalOfCardEqFinrank hv _
  let b : OrthonormalBasis (Fin r) ℂ (M.ground W a D N).topologicalClosure :=
    b₀.toOrthonormalBasis (by rw [hb₀]; exact hv)
  have hb : ∀ i, (b i : F) = ψ i := fun i => by
    have h1 : b i = v i := by
      simp only [b, Module.Basis.coe_toOrthonormalBasis, hb₀]
    rw [h1]
  refine ⟨⟨ho, hm, fun w => ?_⟩, fun T => ?_⟩
  · have h1 := b.sum_repr ((M.ground W a D N).topologicalClosure.orthogonalProjection w)
    have h2 := congrArg (Subtype.val) h1
    have h3 : M.P W a D N w =
        ((M.ground W a D N).topologicalClosure.orthogonalProjection w : F) := rfl
    rw [h3, ← h2, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, hb, b.repr_apply_apply, Submodule.coe_inner, hb]
    congr 1
    have h4 : ⟪M.P W a D N (ψ i), w⟫_ℂ = ⟪ψ i, M.P W a D N w⟫_ℂ :=
      (P_proj M W a D N).isSelfAdjoint.isSymmetric _ _
    rw [← h3, ← h4, hm]
  · rw [LineData.tr, trOn, LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 : ⟪M.P W a D N (ψ i), T (ψ i)⟫_ℂ = ⟪ψ i, M.P W a D N (T (ψ i))⟫_ℂ :=
      (P_proj M W a D N).isSelfAdjoint.isSymmetric _ _
    rw [hm] at h4
    rw [Submodule.coe_inner, hb, h4, ← hb i]
    rfl

theorem exists_isFrame {r : ℕ} (hr : 0 < r) (hG : Module.finrank ℂ (M.ground W a D N) = r) :
    ∃ ψ : Fin r → F, Orthonormal ℂ ψ ∧ ∀ i, M.P W a D N (ψ i) = ψ i := by
  have hfin : FiniteDimensional ℂ (M.ground W a D N) := Module.finite_of_finrank_pos (by omega)
  let b := (stdOrthonormalBasis ℂ (M.ground W a D N)).reindex (finCongr hG)
  refine ⟨fun i => (b i : F), ?_, fun i => ?_⟩
  · exact ((M.ground W a D N).subtypeₗᵢ.orthonormal_comp_iff).2 b.orthonormal
  · exact Submodule.starProjection_eq_self_iff.2
      ((M.ground W a D N).le_topologicalClosure (b i).2)

/-- The trace of a compression, and of a product of two compressions, in a frame. -/
theorem tr_compress {r : ℕ} {ψ : Fin r → F} (h : IsFrame (M.P W a D N) ψ)
    (ht : ∀ T : F →L[ℂ] F, M.tr W a D N T = ∑ i, ⟪ψ i, T (ψ i)⟫_ℂ) (S T : F →L[ℂ] F) :
    M.tr W a D N (M.P W a D N * S * M.P W a D N) = ∑ i, ⟪ψ i, S (ψ i)⟫_ℂ ∧
    M.tr W a D N (M.P W a D N * S * M.P W a D N * (M.P W a D N * T * M.P W a D N)) =
      ∑ i, ∑ j, ⟪ψ i, S (ψ j)⟫_ℂ * ⟪ψ j, T (ψ i)⟫_ℂ := by
  have hs : ∀ i v, ⟪ψ i, M.P W a D N v⟫_ℂ = ⟪ψ i, v⟫_ℂ := fun i v => by
    have h4 : ⟪M.P W a D N (ψ i), v⟫_ℂ = ⟪ψ i, M.P W a D N v⟫_ℂ :=
      (P_proj M W a D N).isSelfAdjoint.isSymmetric _ _
    rw [← h4, h.mem]
  constructor
  · rw [ht]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_apply_eq_comp, hs, h.mem]
  · rw [ht]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_apply_eq_comp, hs, h.mem, Transport.proj_proj (P_proj M W a D N)]
    rw [h.spec (T (ψ i)), map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, inner_smul_right, mul_comm]

end Ground

/-! ### Multiplication by a phase -/

/-- The multiplication by a measurable phase is a unitary. -/
theorem exists_mul {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    (M : LineData X) {f : X → ℝ} (hf : Measurable f) : ∃ V : M.Space ≃ₗᵢ[ℂ] M.Space,
      M.IsMul (fun x => exp (2 * Real.pi * I * f x)) V := by
  have hm : ∀ s : ℝ, Measurable fun x => exp (2 * Real.pi * I * (s * f x : ℝ)) := fun s => by fun_prop
  have hn : ∀ (s : ℝ) x, ‖exp (2 * Real.pi * I * (s * f x : ℝ))‖ = 1 := fun s x => by
    have : 2 * Real.pi * I * (s * f x : ℝ) = ((2 * Real.pi * (s * f x) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, norm_exp_ofReal_mul_I]
  choose T hT using fun s : ℝ => exists_isMult (ν := M.ν) (hm s) (B := 1) fun x => (hn s x).le
  have hinv : ∀ s, T s ∘L T (-s) = ContinuousLinearMap.id ℂ _ := fun s => by
    refine ContinuousLinearMap.ext fun g => Lp.ext ?_
    filter_upwards [hT s (T (-s) g), hT (-s) g] with x h1 h2
    rw [ContinuousLinearMap.comp_apply, h1, h2, ← mul_assoc, ← Complex.exp_add]
    have : 2 * Real.pi * I * (s * f x : ℝ) + 2 * Real.pi * I * (-s * f x : ℝ) = 0 := by
      push_cast; ring
    rw [this, Complex.exp_zero, one_mul]
    rfl
  have hinv' : T (-1) ∘L T 1 = ContinuousLinearMap.id ℂ _ := by
    have := hinv (-1)
    rwa [neg_neg] at this
  refine ⟨⟨LinearEquiv.ofLinear (T 1 : M.Space →ₗ[ℂ] M.Space) (T (-1) : M.Space →ₗ[ℂ] M.Space)
    (LinearMap.ext fun g => congrArg (fun S : M.Space →L[ℂ] M.Space => S g) (hinv 1))
    (LinearMap.ext fun g => congrArg (fun S : M.Space →L[ℂ] M.Space => S g) hinv'), fun g => ?_⟩,
    fun g => ?_⟩
  · change ‖T 1 g‖ = ‖g‖
    rw [Lp.norm_def, Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [hT 1 g] with x hx
    rw [hx, norm_mul, hn, one_mul]
  · change T 1 g =ᵐ[M.ν] _
    filter_upwards [hT 1 g] with x hx
    rw [hx]
    simp

end FluxCurv

namespace FluxCurv

/-! ### The traces are constant in the flux -/

/-- The commutator of two bounded operators. -/
theorem norm_comm_le {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {S T : F →L[ℂ] F} {s t : ℝ} (hS : ‖S‖ ≤ s) (hT : ‖T‖ ≤ t) : ‖S * T - T * S‖ ≤ 2 * (s * t) := by
  have h1 := norm_mul_le_of_le hS hT
  have h2 := norm_mul_le_of_le hT hS
  refine (norm_sub_le_of_le h1 h2).trans_eq (by ring)

/-- **Rapid decrease.** If a combination of the forms vanishes in the ball of radius `ρ L` around the cell
`x`, then the change of the flux by this form changes the density of the curvature at `x` by a rapidly small
amount, and the density almost commutes with the generator for this form. -/
theorem rapid (κ ρ : ℝ) (hρ : 0 < ρ) (C : ℕ → ℝ) (j : ℕ) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (R : RefSurface) (A : ℝ)
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (M : MagLine R A)
    (W : FockRep M.Space F) (N : SurfNet M W κ) (ι : Type) [Fintype ι] (B : ι → closedForms R.X)
    (D : R.X →₀ ℕ) (Nel : ℕ) (E : (ℕ → ℝ) → ℕ → ℝ) (G : Gen N B D Nel C E), 1 ≤ M.L →
    ∀ (a : closedForms R.X) (x : N.Λ) (t t' σ : ι → ℝ), (∀ i, |t i| ≤ 1) → (∀ i, |t' i| ≤ 1) →
      (∀ i, |σ i| ≤ 1) → (∀ y, M.dist.r (N.pt x) y ≤ ρ * M.L → M.formFun (form B σ) y = 0) →
      ‖dens G (a + form B σ) x t t' - dens G a x t t'‖ ≤ Q / M.L ^ j ∧
      ∀ a', ‖dens G a x t t' * (∑ w, G.K a' w σ) - (∑ w, G.K a' w σ) * dens G a x t t'‖ ≤ Q / M.L ^ j := by
  obtain ⟨C₂, hC₂, H₂⟩ := dens_local κ C
  set m := j + 2 with hm
  set c₀ : ℝ := 2 * |C 2| with hc₀
  set P₁ : ℝ := 2 * (|C m| * c₀) + 2 * (c₀ * |C m|) + 2 * Net.commConst C C m with hP₁
  set P₂ : ℝ := 2 * (2 * C₂ 2 * (2 * |C 2| * |C m|)) + Net.commConst C₂ C m with hP₂
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hcc := Net.commConst_nonneg C C m
  have hcc' := Net.commConst_nonneg C₂ C m
  have hC22 := hC₂ 2
  have hP₁0 : 0 ≤ P₁ := by positivity
  have hP₂0 : 0 ≤ P₂ := by positivity
  refine ⟨|κ| * ((P₁ + P₂) * (2 / ρ) ^ m), by positivity, ?_⟩
  intro R A F _ _ _ M W N ι _ B D Nel E G hL1 a x t t' σ ht ht' hσ h0
  have hL := M.L_pos
  set u : ℝ := 1 + ρ * M.L / 2 with hu
  have hu1 : 1 ≤ u := by rw [hu]; have : 0 < ρ * M.L := by positivity
                         linarith
  have hu0 : 0 < u := by linarith
  have hum : 1 / u ^ m ≤ (2 / ρ) ^ m / M.L ^ m := by
    refine Net.one_div_pow_le hu0 hL ?_ m
    rw [hu, div_mul_eq_mul_div, le_div_iff₀ hρ]
    nlinarith
  have hiL : 1 / M.L ≤ 1 := by rw [div_le_one hL]; exact hL1
  have hiL2 : 1 / M.L ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ hL1
  have hκ : κ ≤ |κ| := le_abs_self κ
  -- from the cells to the final bound
  have hfin : ∀ P : ℝ, 0 ≤ P → P ≤ P₁ + P₂ → ∀ T : N.Λ → F →L[ℂ] F, (∀ y, ‖T y‖ ≤ P * (1 / u ^ m)) →
      ‖∑ y, T y‖ ≤ |κ| * ((P₁ + P₂) * (2 / ρ) ^ m) / M.L ^ j := by
    intro P hP hPP T hT
    refine (norm_cells_le N hT (by positivity)).trans ?_
    calc κ * M.L ^ 2 * (P * (1 / u ^ m)) ≤ |κ| * M.L ^ 2 * ((P₁ + P₂) * ((2 / ρ) ^ m / M.L ^ m)) := by
          gcongr
      _ = _ := by rw [hm, pow_add M.L j 2]; field_simp
  -- the size of the generators
  have hK : ∀ a y s, (∀ i, |s i| ≤ 1) → ‖G.K a y s‖ ≤ c₀ := fun a y s hs => by
    refine ((G.loc a y s hs).norm_le (by positivity)).trans ?_
    calc 2 * C 2 * (1 / M.L) ≤ 2 * |C 2| * 1 := by
          refine mul_le_mul ?_ hiL (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
      _ = c₀ := by rw [hc₀]; ring
  -- near cells
  have hnear : ∀ y, N.d x y ≤ ρ * M.L / 2 → ∀ z, M.dist.r (N.pt y) z < ρ * M.L / 2 →
      M.formFun (form B σ) z = 0 := fun y hy z hz => by
    refine h0 z ?_
    rw [N.d_eq] at hy
    have := M.dist.tri (N.pt x) (N.pt y) z
    linarith
  have hrem : ∀ y, N.d x y ≤ ρ * M.L / 2 → ∀ a, (∀ s : ι → ℝ, (∀ i, |s i| ≤ 1) →
      ‖G.K (a + form B σ) y s - G.K a y s‖ ≤ |C m| * (1 / u ^ m)) ∧
      N.Local C y (C m / u ^ m) (G.K a y σ) := fun y hy a => by
    obtain ⟨h1, h2⟩ := G.remote a y σ (ρ * M.L / 2) hσ (by positivity) (hnear y hy) m
    refine ⟨fun s hs => (h1 s hs).trans ?_, h2⟩
    rw [← hu, mul_one_div]
    exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
  have hCm : 0 ≤ C m / u ^ m := by
    have hx := (hrem x (by rw [N.d_self]; positivity) a)
    obtain ⟨h1, -⟩ := G.remote a x σ (ρ * M.L / 2) hσ (by positivity)
      (hnear x (by rw [N.d_self]; positivity)) m
    exact (norm_nonneg _).trans (h1 0 fun i => by simp)
  have hfar : ∀ y, ¬ N.d x y ≤ ρ * M.L / 2 → 1 / (1 + N.d x y) ^ m ≤ 1 / u ^ m := fun y hy => by
    rw [not_le] at hy
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ hu0.le (by rw [hu]; linarith) m)
  constructor
  · -- the change of the density
    rw [dens, dens, ← Finset.sum_sub_distrib]
    refine hfin P₁ hP₁0 (by linarith) _ fun y => ?_
    by_cases hy : N.d x y ≤ ρ * M.L / 2
    · have h1 := (hrem x (by rw [N.d_self]; positivity) a).1 t ht
      have h2 := (hrem y hy a).1 t' ht'
      have h3 := norm_comm_le h1 (hK (a + form B σ) y t' ht')
      have h4 := norm_comm_le (hK a x t ht) h2
      have h5 : G.K (a + form B σ) x t * G.K (a + form B σ) y t' -
          G.K (a + form B σ) y t' * G.K (a + form B σ) x t - (G.K a x t * G.K a y t' - G.K a y t' * G.K a x t) =
          ((G.K (a + form B σ) x t - G.K a x t) * G.K (a + form B σ) y t' -
            G.K (a + form B σ) y t' * (G.K (a + form B σ) x t - G.K a x t)) +
          (G.K a x t * (G.K (a + form B σ) y t' - G.K a y t') -
            (G.K (a + form B σ) y t' - G.K a y t') * G.K a x t) := by noncomm_ring
      rw [h5]
      refine (norm_add_le_of_le h3 h4).trans ?_
      calc _ = (2 * (|C m| * c₀) + 2 * (c₀ * |C m|)) * (1 / u ^ m) := by ring
        _ ≤ P₁ * (1 / u ^ m) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [hP₁]; linarith
    · have h1 : ∀ a, ‖G.K a x t * G.K a y t' - G.K a y t' * G.K a x t‖ ≤
          Net.commConst C C m * (1 / u ^ m) := fun a => by
        refine (Net.Local.norm_comm_le (by positivity) (by positivity) (G.loc a x t ht)
          (G.loc a y t' ht') m).trans (mul_le_mul_of_nonneg_left ?_ hcc)
        calc 1 / M.L * (1 / M.L) / (1 + N.d x y) ^ m ≤ 1 * 1 / (1 + N.d x y) ^ m := by
              have := N.d_nonneg x y
              gcongr
          _ = 1 / (1 + N.d x y) ^ m := by rw [one_mul]
          _ ≤ 1 / u ^ m := hfar y hy
      refine (norm_sub_le_of_le (h1 _) (h1 _)).trans ?_
      calc _ = 2 * Net.commConst C C m * (1 / u ^ m) := by ring
        _ ≤ P₁ * (1 / u ^ m) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : 0 ≤ 2 * (|C m| * c₀) + 2 * (c₀ * |C m|) := by positivity
            rw [hP₁]; linarith
  · -- the commutator
    intro a'
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hS := H₂ R A F M W N ι B D Nel E G a x t t' ht ht'
    refine hfin P₂ hP₂0 (by linarith) _ fun y => ?_
    by_cases hy : N.d x y ≤ ρ * M.L / 2
    · have h1 : ‖dens G a x t t'‖ ≤ 2 * C₂ 2 := by
        refine (hS.norm_le (by positivity)).trans ?_
        exact mul_le_of_le_one_right (by positivity) hiL2
      have h2 : ‖G.K a' y σ‖ ≤ 2 * |C 2| * |C m| * (1 / u ^ m) := by
        refine ((hrem y hy a').2.norm_le hCm).trans ?_
        calc 2 * C 2 * (C m / u ^ m) ≤ 2 * |C 2| * (|C m| / u ^ m) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two) ?_ hCm (by positivity)
              exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
          _ = _ := by ring
      refine (norm_comm_le h1 h2).trans ?_
      calc _ = 2 * (2 * C₂ 2 * (2 * |C 2| * |C m|)) * (1 / u ^ m) := by ring
        _ ≤ P₂ * (1 / u ^ m) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [hP₂]; linarith
    · refine (Net.Local.norm_comm_le (by positivity) (by positivity) hS
        (G.loc a' y σ hσ) m).trans ?_
      calc _ ≤ Net.commConst C₂ C m * (1 / u ^ m) := by
            refine mul_le_mul_of_nonneg_left ?_ hcc'
            calc 1 / M.L ^ 2 * (1 / M.L) / (1 + N.d x y) ^ m ≤ 1 * 1 / (1 + N.d x y) ^ m := by
                  have := N.d_nonneg x y
                  gcongr
              _ = 1 / (1 + N.d x y) ^ m := by rw [one_mul]
              _ ≤ 1 / u ^ m := hfar y hy
        _ ≤ P₂ * (1 / u ^ m) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [hP₂]
            have : 0 ≤ 2 * (2 * C₂ 2 * (2 * |C 2| * |C m|)) := by positivity
            linarith

section Trace

variable {R : RefSurface} {A : ℝ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {M : MagLine R A} {W : FockRep M.Space F} {κ : ℝ} {N : SurfNet M W κ} {ι : Type}
  [Fintype ι] {B : ι → closedForms R.X} {D : R.X →₀ ℕ} {Nel : ℕ} {C : ℕ → ℝ} {E : (ℕ → ℝ) → ℕ → ℝ}

/-- The two traces at a pair of cells. -/
def tr₁ (G : Gen N B D Nel C E) (a : closedForms R.X) (x : N.Λ) (t t' : ι → ℝ) : ℂ :=
  M.tr W a D Nel (M.P W a D Nel * dens G a x t t' * M.P W a D Nel)

def tr₂ (G : Gen N B D Nel C E) (a : closedForms R.X) (x x' : N.Λ) (t t' u u' : ι → ℝ) : ℂ :=
  M.tr W a D Nel (M.P W a D Nel * dens G a x t t' * M.P W a D Nel *
    (M.P W a D Nel * dens G a x' u u' * M.P W a D Nel))

/-- The traces do not change under gauge transformations. -/
theorem tr_gauge (G : Gen N B D Nel C E) {r : ℕ} (hr : 0 < r)
    (hG : ∀ a, Module.finrank ℂ (M.ground W a D Nel) = r) (a c : closedForms R.X) {f : R.X → ℝ}
    (hf : IsDiff c f) (x x' : N.Λ) (t t' u u' : ι → ℝ) :
    tr₁ G (a + c) x t t' = tr₁ G a x t t' ∧ tr₂ G (a + c) x x' t t' u u' = tr₂ G a x x' t t' u u' := by
  obtain ⟨V, hV⟩ := exists_mul M.toLineData hf.1.continuous.measurable
  obtain ⟨Γ, hΓ⟩ := W.exists_lift V
  obtain ⟨ψ, ho, hm⟩ := exists_isFrame (W := W) (a := a) (D := D) (N := Nel) hr (hG a)
  have hm' : ∀ i, M.P W (a + c) D Nel (Γ (ψ i)) = Γ (ψ i) := fun i => by
    rw [G.gaugeP a c f V Γ hf hV hΓ, hm]
  have ho' : Orthonormal ℂ fun i => Γ (ψ i) := ho.comp_linearIsometryEquiv Γ
  obtain ⟨h1, h2⟩ := frame_of_mem hr (hG a) ho hm
  obtain ⟨h1', h2'⟩ := frame_of_mem hr (hG (a + c)) ho' hm'
  have hd : ∀ x t t' φ, dens G (a + c) x t t' (Γ φ) = Γ (dens G a x t t' φ) := fun x t t' φ => by
    simp only [dens, _root_.sum_apply, map_sum, sub_apply, mul_apply_eq_comp, map_sub,
      G.gaugeK a c f V Γ hf hV hΓ]
  constructor
  · rw [tr₁, tr₁, (tr_compress h1' h2' _ 0).1, (tr_compress h1 h2 _ 0).1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hd, Γ.inner_map_map]
  · rw [tr₂, tr₂, (tr_compress h1' h2' _ _).2, (tr_compress h1 h2 _ _).2]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hd, hd, Γ.inner_map_map, Γ.inner_map_map]

theorem hasDerivAt_shift {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g h : ℝ → Y} {g' : Y} {s : ℝ}
    (hg : HasDerivAt g g' 0) (hh : ∀ s', h s' = g (s' - s)) : HasDerivAt h g' s := by
  have h1 : HasDerivAt (fun s' => g (s' - s)) g' s :=
    HasDerivAt.comp_sub_const s s (by rwa [sub_self])
  rwa [← funext hh] at h1

/-- The change of the traces under a change of the flux that vanishes near both cells. -/
theorem tr_step (G : Gen N B D Nel C E) {r : ℕ} (hr : 0 < r)
    (hG : ∀ a, Module.finrank ℂ (M.ground W a D Nel) = r) (a : closedForms R.X) (σ : ι → ℝ)
    (x x' : N.Λ) (t t' u u' : ι → ℝ) {η q : ℝ} (hη : 0 ≤ η)
    (h1 : ‖dens G (a + form B σ) x t t' - dens G a x t t'‖ ≤ η)
    (h2 : ‖dens G (a + form B σ) x' u u' - dens G a x' u u'‖ ≤ η)
    (h3 : ∀ a', ‖dens G a x t t' * (∑ w, G.K a' w σ) - (∑ w, G.K a' w σ) * dens G a x t t'‖ ≤ η)
    (h4 : ∀ a', ‖dens G a x' u u' * (∑ w, G.K a' w σ) - (∑ w, G.K a' w σ) * dens G a x' u u'‖ ≤ η)
    (h5 : ‖dens G a x t t'‖ ≤ q) (h6 : ‖dens G (a + form B σ) x' u u'‖ ≤ q) :
    ‖tr₁ G (a + form B σ) x t t' - tr₁ G a x t t'‖ ≤ r * (2 * η) ∧
      ‖tr₂ G (a + form B σ) x x' t t' u u' - tr₂ G a x x' t t' u u'‖ ≤ r * (r * (2 * η * q + q * (2 * η))) := by
  obtain ⟨ψ, ho, hm⟩ := exists_isFrame (W := W) (a := a) (D := D) (N := Nel) hr (hG a)
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => M.P W (a + s • form B σ) D Nel)
      (I • ((∑ w, G.K (a + s • form B σ) w σ) * M.P W (a + s • form B σ) D Nel -
        M.P W (a + s • form B σ) D Nel * ∑ w, G.K (a + s • form B σ) w σ)) s := fun s => by
    have h7 := G.flow (a + s • form B σ) σ
    refine hasDerivAt_shift h7 fun s' => ?_
    congr 1
    rw [add_assoc, ← add_smul]
    congr 2
    ring
  obtain ⟨φ, ho', hm', H⟩ := exists_transport (p := fun s : ℝ => M.P W (a + s • form B σ) D Nel)
    (fun s => P_proj _ _ _ _ _) (G.smooth a σ) (K := fun s => ∑ w, G.K (a + s • form B σ) w σ)
    (fun s => isSelfAdjoint_sum _ fun w _ => G.sa _ w σ) hd (fun s => G.compr _ σ) ho
    (fun i => by simpa using hm i)
  simp only [one_smul] at hm'
  obtain ⟨f1, f2⟩ := frame_of_mem hr (hG a) ho hm
  obtain ⟨f1', f2'⟩ := frame_of_mem hr (hG (a + form B σ)) ho' hm'
  -- the matrix elements
  have hent : ∀ (S S' : F →L[ℂ] F), ‖S' - S‖ ≤ η →
      (∀ a', ‖S * (∑ w, G.K a' w σ) - (∑ w, G.K a' w σ) * S‖ ≤ η) → ∀ i j,
        ‖⟪φ i, S' (φ j)⟫_ℂ - ⟪ψ i, S (ψ j)⟫_ℂ‖ ≤ 2 * η := by
    intro S S' hS hSK i j
    have e1 := H S η (fun s => hSK _) i j
    have e2 : ‖⟪φ i, (S' - S) (φ j)⟫_ℂ‖ ≤ η := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [ho'.norm_eq_one, one_mul]
      refine ((S' - S).le_opNorm _).trans ?_
      rw [ho'.norm_eq_one, mul_one]
      exact hS
    have e3 : ⟪φ i, S' (φ j)⟫_ℂ - ⟪ψ i, S (ψ j)⟫_ℂ =
        ⟪φ i, (S' - S) (φ j)⟫_ℂ + (⟪φ i, S (φ j)⟫_ℂ - ⟪ψ i, S (ψ j)⟫_ℂ) := by
      rw [sub_apply, inner_sub_right]; ring
    rw [e3]
    exact (norm_add_le_of_le e2 e1).trans_eq (by ring)
  have hbd : ∀ (S : F →L[ℂ] F) (χ : Fin r → F), Orthonormal ℂ χ → ‖S‖ ≤ q → ∀ i j,
      ‖⟪χ i, S (χ j)⟫_ℂ‖ ≤ q := fun S χ hχ hS i j => by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hχ.norm_eq_one, one_mul]
    refine (S.le_opNorm _).trans ?_
    rw [hχ.norm_eq_one, mul_one]
    exact hS
  constructor
  · rw [tr₁, tr₁, (tr_compress f1' f2' _ 0).1, (tr_compress f1 f2 _ 0).1, ← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ fun i _ => hent _ _ h1 h3 i i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [tr₂, tr₂, (tr_compress f1' f2' _ _).2, (tr_compress f1 f2 _ _).2, ← Finset.sum_sub_distrib]
    have hq : 0 ≤ q := (norm_nonneg _).trans h5
    have e4 : ∀ i j, ‖⟪φ i, dens G (a + form B σ) x t t' (φ j)⟫_ℂ * ⟪φ j, dens G (a + form B σ) x' u u' (φ i)⟫_ℂ -
        ⟪ψ i, dens G a x t t' (ψ j)⟫_ℂ * ⟪ψ j, dens G a x' u u' (ψ i)⟫_ℂ‖ ≤ 2 * η * q + q * (2 * η) := by
      intro i j
      have e5 : ∀ z z' w w' : ℂ, z' * w' - z * w = (z' - z) * w' + z * (w' - w) := fun _ _ _ _ => by ring
      rw [e5]
      refine norm_add_le_of_le ?_ ?_
      · rw [norm_mul]
        exact mul_le_mul (hent _ _ h1 h3 i j) (hbd _ φ ho' h6 j i) (norm_nonneg _) (by positivity)
      · rw [norm_mul]
        exact mul_le_mul (hbd _ ψ ho h5 i j) (hent _ _ h2 h4 j i) (norm_nonneg _) hq
    refine (norm_sum_le_of_le _ fun i _ => ?_).trans_eq (b := ∑ _i : Fin r,
      ((r : ℝ) * (2 * η * q + q * (2 * η)))) ?_
    · rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le_of_le _ fun j _ => e4 i j).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The traces of the curvature as sums over the cells. -/
theorem tr_chern (G : Gen N B D Nel C E) {r : ℕ} (hr : 0 < r) (a : closedForms R.X)
    (hG : Module.finrank ℂ (M.ground W a D Nel) = r) (t t' u u' : ι → ℝ) :
    M.tr W a D Nel (M.chernAt W Nel a D (form B t) (form B t')) =
        (I / (2 * Real.pi)) * ∑ x, tr₁ G a x t t' ∧
      M.tr W a D Nel (M.chernAt W Nel a D (form B t) (form B t') * M.chernAt W Nel a D (form B u) (form B u')) =
        (I / (2 * Real.pi)) ^ 2 * ∑ x, ∑ x', tr₂ G a x x' t t' u u' := by
  obtain ⟨ψ, ho, hm⟩ := exists_isFrame (W := W) (a := a) (D := D) (N := Nel) hr hG
  obtain ⟨f1, f2⟩ := frame_of_mem hr hG ho hm
  have hadd : ∀ (s : Finset N.Λ) (T : N.Λ → F →L[ℂ] F), M.tr W a D Nel (∑ x ∈ s, T x) =
      ∑ x ∈ s, M.tr W a D Nel (T x) := fun s T => by
    simp only [f2, _root_.sum_apply, inner_sum]
    exact Finset.sum_comm
  have hsmul : ∀ (c : ℂ) (T : F →L[ℂ] F), M.tr W a D Nel (c • T) = c * M.tr W a D Nel T := fun c T => by
    simp only [f2, smul_apply, inner_smul_right, Finset.mul_sum]
  constructor
  · rw [chern_eq G, hsmul, Finset.mul_sum, Finset.sum_mul, hadd]
    rfl
  · rw [chern_eq G, chern_eq G, smul_mul_smul_comm, hsmul, ← pow_two, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_mul, hadd]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, hadd]
    rfl

end Trace

theorem trace_bound (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ) (hr : RankStatement R A k)
    (b₁ b₂ b₃ b₄ : closedForms R.X) (m : ℕ) : ∃ C : ℝ, Eventually R A k fun M N F _ _ _ W a D =>
      ∀ s : Fin R.g ⊕ Fin R.g → ℝ, (∀ l, |s l| ≤ 1) →
        ‖M.tr W (a + ∑ l, s l • R.basis.e l) D N
            (M.chernAt W N (a + ∑ l, s l • R.basis.e l) D b₁ b₂) -
          M.tr W a D N (M.chernAt W N a D b₁ b₂)‖ ≤ C / M.L ^ m ∧
        ‖M.tr W (a + ∑ l, s l • R.basis.e l) D N
            (M.chernAt W N (a + ∑ l, s l • R.basis.e l) D b₁ b₂ *
              M.chernAt W N (a + ∑ l, s l • R.basis.e l) D b₃ b₄) -
          M.tr W a D N (M.chernAt W N a D b₁ b₂ * M.chernAt W N a D b₃ b₄)‖ ≤ C / M.L ^ m := by
  classical
  obtain ⟨ν, _, f, hf, ρ, hρ, Hoff⟩ := exists_off R A R.basis.e
  let e' : ν × (Fin R.g ⊕ Fin R.g) → closedForms R.X := fun p => R.basis.e p.2 - dForm (hf p.1 p.2)
  let B : Fin 4 ⊕ ν × (Fin R.g ⊕ Fin R.g) → closedForms R.X := Sum.elim ![b₁, b₂, b₃, b₄] e'
  obtain ⟨κ, L₀, C, E, hκ, hL₀, H⟩ := exists_gen F2 R A k B
  obtain ⟨L₁, hL₁⟩ := hr
  obtain ⟨C₂, hC₂, H₂⟩ := dens_local κ C
  obtain ⟨Q, hQ, HQ⟩ := rapid κ ρ hρ C (m + 4)
  set r : ℕ := 3 ^ R.g with hrdef
  have hr0 : 0 < r := by positivity
  set q : ℝ := 2 * C₂ 2 with hq
  have hq0 : 0 ≤ q := by have := hC₂ 2; positivity
  set Y : ℝ := r * (2 * Q) + r * (r * (2 * Q * q + q * (2 * Q))) with hY
  have hY0 : 0 ≤ Y := by positivity
  refine ⟨(κ + κ ^ 2) * Y, max L₀ L₁, ?_⟩
  intro M hM Nel hfill F _ _ _ W a D hD s hs
  have hL1 : 1 ≤ M.L := hL₀.trans ((le_max_left _ _).trans hM)
  have hL := M.L_pos
  obtain ⟨N, HN⟩ := H M ((le_max_left _ _).trans hM) F W
  obtain ⟨G⟩ := HN D Nel hD
  have hG : ∀ a, Module.finrank ℂ (M.ground W a D Nel) = r := fun a =>
    hL₁ M ((le_max_right _ _).trans hM) Nel hfill F W a D hD
  set c := ∑ l, s l • R.basis.e l with hc
  let T : Fin 4 → Fin 4 ⊕ ν × (Fin R.g ⊕ Fin R.g) → ℝ := fun i => Pi.single (Sum.inl i) 1
  have hT : ∀ i, form B (T i) = ![b₁, b₂, b₃, b₄] i := fun i => by rw [form_single]; rfl
  have hT1 : ∀ i j, |T i j| ≤ 1 := fun i => single_le _
  -- the change of the traces at two cells
  have key : ∀ x x', ‖tr₁ G (a + c) x (T 0) (T 1) - tr₁ G a x (T 0) (T 1)‖ ≤ Y / M.L ^ (m + 4) ∧
      ‖tr₂ G (a + c) x x' (T 0) (T 1) (T 2) (T 3) - tr₂ G a x x' (T 0) (T 1) (T 2) (T 3)‖ ≤
        Y / M.L ^ (m + 4) := by
    intro x x'
    obtain ⟨n, hn⟩ := Hoff M (N.pt x) (N.pt x')
    let σ : Fin 4 ⊕ ν × (Fin R.g ⊕ Fin R.g) → ℝ := Sum.elim 0 fun p => if p.1 = n then s p.2 else 0
    have hσ1 : ∀ i, |σ i| ≤ 1 := fun i => by
      rcases i with i | i
      · simp [σ]
      · simp only [σ, Sum.elim_inr]
        split_ifs
        · exact hs _
        · simp
    have hσ : form B σ = ∑ l, s l • (R.basis.e l - dForm (hf n l)) := by
      rw [form, Fintype.sum_sum_type]
      simp only [σ, B, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
        zero_add]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single n]
      · simp [e']
      · intro n' _ hn'
        simp [hn']
      · simp
    have hvan : ∀ y, (M.dist.r (N.pt x) y ≤ ρ * M.L ∨ M.dist.r (N.pt x') y ≤ ρ * M.L) →
        M.formFun (form B σ) y = 0 := fun y hy => by
      refine Van.formFun M fun χ hχ hyχ => ?_
      have h1 : (∑ l, s l • (R.basis.e l - dForm (hf n l)) : closedForms R.X).1 χ (χ y) =
          ∑ l, (s l : ℂ) * (R.basis.e l - dForm (hf n l)).1 χ (χ y) := by simp [Finset.sum_apply]
      rw [hσ, h1]
      exact Finset.sum_eq_zero fun l _ => by rw [hn l y hy χ hχ hyχ, mul_zero]
    -- the gauge transformation
    have hdiff : IsDiff (∑ l, (-s l) • dForm (hf n l)) fun y => ∑ l, (-s l) * f n l y :=
      isDiff_sum (fun l => dForm_isDiff (hf n l)) fun l => -s l
    have hcσ : a + form B σ = a + c + ∑ l, (-s l) • dForm (hf n l) := by
      rw [hσ, hc, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_sub, sub_eq_add_neg]
      exact congrArg _ (neg_smul (s l) (dForm (hf n l))).symm
    obtain ⟨g1, g2⟩ := tr_gauge G hr0 hG (a + c) _ hdiff x x' (T 0) (T 1) (T 2) (T 3)
    rw [← hcσ] at g1 g2
    rw [← g1, ← g2]
    -- the small quantities
    obtain ⟨r1, r2⟩ := HQ R A F M W N _ B D Nel E G hL1 a x (T 0) (T 1) σ (hT1 0) (hT1 1) hσ1
      fun y hy => hvan y (Or.inl hy)
    obtain ⟨r3, r4⟩ := HQ R A F M W N _ B D Nel E G hL1 a x' (T 2) (T 3) σ (hT1 2) (hT1 3) hσ1
      fun y hy => hvan y (Or.inr hy)
    have hiL2 : 1 / M.L ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ hL1
    have hb : ∀ a x i j, ‖dens G a x (T i) (T j)‖ ≤ q := fun a x i j => by
      refine ((H₂ R A F M W N _ B D Nel E G a x _ _ (hT1 i) (hT1 j)).norm_le (by positivity)).trans ?_
      exact mul_le_of_le_one_right hq0 hiL2
    obtain ⟨s1, s2⟩ := tr_step G hr0 hG a σ x x' (T 0) (T 1) (T 2) (T 3) (by positivity) r1 r3 r2 r4
      (hb _ _ _ _) (hb _ _ _ _)
    have e1 : 0 ≤ (r : ℝ) * (2 * Q) := by positivity
    have e2 : 0 ≤ (r : ℝ) * (r * (2 * Q * q + q * (2 * Q))) := by positivity
    constructor
    · refine s1.trans ?_
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by rw [hY]; linarith) (by positivity)
    · refine s2.trans ?_
      calc _ = (r : ℝ) * (r * (2 * Q * q + q * (2 * Q))) / M.L ^ (m + 4) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (by rw [hY]; linarith) (by positivity)
  -- the sums over the cells
  have hcard : (Fintype.card N.Λ : ℝ) ≤ κ * M.L ^ 2 := N.card
  have hcard0 : (0 : ℝ) ≤ Fintype.card N.Λ := by positivity
  have hI := norm_factor
  have hM4 : M.L ^ (m + 4) = M.L ^ m * M.L ^ 4 := pow_add _ _ _
  have hb12 : ∀ a, M.chernAt W Nel a D b₁ b₂ = M.chernAt W Nel a D (form B (T 0)) (form B (T 1)) :=
    fun a => by rw [hT, hT]; rfl
  have hb34 : ∀ a, M.chernAt W Nel a D b₃ b₄ = M.chernAt W Nel a D (form B (T 2)) (form B (T 3)) :=
    fun a => by rw [hT, hT]; rfl
  simp only [hb12, hb34]
  obtain ⟨t1, t2⟩ := tr_chern G hr0 a (hG a) (T 0) (T 1) (T 2) (T 3)
  obtain ⟨t1', t2'⟩ := tr_chern G hr0 (a + c) (hG _) (T 0) (T 1) (T 2) (T 3)
  rw [t1, t2, t1', t2']
  constructor
  · rw [← mul_sub, norm_mul, ← Finset.sum_sub_distrib]
    refine (mul_le_of_le_one_left (norm_nonneg _) hI).trans ?_
    refine (norm_sum_le_of_le _ fun x _ => (key x x).1).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card N.Λ : ℝ) * (Y / M.L ^ (m + 4)) ≤ κ * M.L ^ 2 * (Y / M.L ^ (m + 4)) := by gcongr
      _ = κ * Y / M.L ^ m * (1 / M.L ^ 2) := by rw [hM4]; field_simp
      _ ≤ κ * Y / M.L ^ m * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]; exact one_le_pow₀ hL1
      _ ≤ (κ + κ ^ 2) * Y / M.L ^ m := by
          rw [mul_one]
          gcongr
          nlinarith
  · rw [← mul_sub, norm_mul, ← Finset.sum_sub_distrib]
    have hI2 : ‖(I / (2 * Real.pi) : ℂ) ^ 2‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hI
    refine (mul_le_of_le_one_left (norm_nonneg _) hI2).trans ?_
    refine (norm_sum_le_of_le _ (f := fun x => ∑ x', tr₂ G (a + c) x x' (T 0) (T 1) (T 2) (T 3) -
      ∑ x', tr₂ G a x x' (T 0) (T 1) (T 2) (T 3)) (n := fun _ =>
        (Fintype.card N.Λ : ℝ) * (Y / M.L ^ (m + 4))) fun x _ => ?_).trans ?_
    · rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le_of_le _ fun x' _ => (key x x').2).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc (Fintype.card N.Λ : ℝ) * ((Fintype.card N.Λ : ℝ) * (Y / M.L ^ (m + 4)))
          ≤ κ * M.L ^ 2 * (κ * M.L ^ 2 * (Y / M.L ^ (m + 4))) := by gcongr
        _ = κ ^ 2 * Y / M.L ^ m := by rw [hM4]; field_simp
        _ ≤ (κ + κ ^ 2) * Y / M.L ^ m := by
            gcongr
            nlinarith

end FluxCurv

namespace FluxCurv

/-! ### Second quantization on states of finitely many levels -/

section Second

variable {E F κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Fintype κ]
  (W : FockRep E F) (e : κ → E)

/-- All particles of the state are in the span of the family `e`. -/
def Kill (ψ : F) : Prop := ∀ g, (∀ i, ⟪e i, g⟫_ℂ = 0) → W.a g ψ = 0

/-- The second quantization of `m` on such states. -/
def Phi (m : E → E) : F →L[ℂ] F := ∑ i, W.cr (m (e i)) * W.a (e i)

variable {W e}

theorem Phi_apply (m : E → E) (ψ : F) : Phi W e m ψ = ∑ i, W.cr (m (e i)) (W.a (e i) ψ) := by
  rw [Phi, _root_.sum_apply]
  rfl

theorem Kill.a {ψ : F} (h : Kill W e ψ) (f : E) : Kill W e (W.a f ψ) := fun g hg => by
  rw [Transfer.a_anti_apply W.toCAR g f, h g hg, map_zero, neg_zero]

/-- The annihilators on such states. -/
theorem Kill.expand (he : Orthonormal ℂ e) {ψ : F} (h : Kill W e ψ) (v : E) :
    W.a v ψ = ∑ i, ⟪v, e i⟫_ℂ • W.a (e i) ψ := by
  classical
  have h1 : W.a (v - ∑ i, ⟪e i, v⟫_ℂ • e i) ψ = 0 := h _ fun j => by
    rw [inner_sub_right, inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he.norm_eq_one]; simp
    · intro i _ hi
      rw [inner_smul_right, he.inner_eq_zero (Ne.symm hi), mul_zero]
    · simp
  rw [map_sub, sub_apply, sub_eq_zero] at h1
  rw [h1, map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Transfer.aW_smul, smul_apply, inner_conj_symm]

/-- The creators as a continuous linear map. -/
theorem hasDerivAt_cr {u : ℝ → E} {u' : E} {s : ℝ} (h : HasDerivAt u u' s) :
    HasDerivAt (fun s => W.cr (u s)) (W.cr u') s := by
  let T : E →L[ℂ] (F →L[ℂ] F) := (Transfer.crL W.toCAR).mkContinuous 1 fun u => by
    rw [one_mul]
    exact ((FockAlg.norm_cr_eq W u).trans_le (FockAlg.norm_a_le W u))
  exact (T.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h

/-- **The derivative of the second quantization** of a differentiable family of unitaries. -/
theorem lift_deriv (he : Orthonormal ℂ e) {V : ℝ → E ≃ₗᵢ[ℂ] E} {Γ : ℝ → F ≃ₗᵢ[ℂ] F} {m : E → E}
    (hΓ : ∀ s, W.IsLift (V s) (Γ s)) (hV0 : ∀ u, V 0 u = u)
    (hV : ∀ u, HasDerivAt (fun s => V s u) (m u) 0) (N : ℕ) : ∀ ψ ∈ W.sector N, Kill W e ψ →
      Γ 0 ψ = ψ ∧ HasDerivAt (fun s => Γ s ψ) (Phi W e m ψ) 0 := by
  induction N with
  | zero =>
    intro ψ hψ _
    have h1 : ∀ s, Γ s ψ = ψ := fun s => by
      have h2 : W.sector 0 ≤ LinearMap.ker
          (((Γ s).toContinuousLinearEquiv : F →L[ℂ] F) - 1 : F →L[ℂ] F).toLinearMap := by
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
          (((Γ s).toContinuousLinearEquiv : F →L[ℂ] F) - 1 : F →L[ℂ] F).isClosed_ker
        rintro _ ⟨l, hl, rfl⟩
        rw [List.length_eq_zero_iff.1 hl]
        exact sub_eq_zero.2 (hΓ s).1
      exact sub_eq_zero.1 (h2 hψ)
    refine ⟨h1 0, ?_⟩
    have h3 : Phi W e m ψ = 0 := by
      rw [Phi_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [FockAlg.a_sector_zero W _ hψ, map_zero]
    simp only [h1, h3]
    exact hasDerivAt_const _ _
  | succ N ih =>
    intro ψ hψ hk
    have hN : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)
    have hnum : ∑ i, W.cr (e i) (W.a (e i) ψ) = ((N + 1 : ℕ) : ℂ) • ψ := by
      rw [← Transfer.num_apply]
      exact Transfer.num_of_kill he hψ hk
    have hψ' : ψ = ((N + 1 : ℕ) : ℂ)⁻¹ • ∑ i, W.cr (e i) (W.a (e i) ψ) := by
      rw [hnum, smul_smul, inv_mul_cancel₀ hN, one_smul]
    have hsec : ∀ i, W.a (e i) ψ ∈ W.sector N := fun i => FockAlg.a_mem_sector W (e i) N hψ
    have hka : ∀ i, Kill W e (W.a (e i) ψ) := fun i => hk.a (e i)
    have hfun : ∀ s, Γ s ψ = ((N + 1 : ℕ) : ℂ)⁻¹ • ∑ i, W.cr (V s (e i)) (Γ s (W.a (e i) ψ)) := fun s => by
      conv_lhs => rw [hψ']
      rw [map_smul, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Lift.lift_cr (hΓ s) _ _
    have h0 : Γ 0 ψ = ψ := by
      rw [hfun 0]
      conv_rhs => rw [hψ']
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [hV0, (ih _ (hsec i) (hka i)).1]
    refine ⟨h0, ?_⟩
    have h1 : HasDerivAt (fun s => ∑ i, W.cr (V s (e i)) (Γ s (W.a (e i) ψ)))
        (∑ i, (W.cr (m (e i)) (W.a (e i) ψ) + W.cr (e i) (Phi W e m (W.a (e i) ψ)))) 0 := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have h2 := Transport.hasDerivAt_apply (hasDerivAt_cr (W := W) (hV (e i))) (ih _ (hsec i) (hka i)).2
      rwa [hV0, (ih _ (hsec i) (hka i)).1] at h2
    have h3 : ∑ i, W.cr (e i) (Phi W e m (W.a (e i) ψ)) = (N : ℂ) • Phi W e m ψ := by
      have h4 : ∀ i, W.cr (e i) (Phi W e m (W.a (e i) ψ)) =
          ∑ j, W.cr (m (e j)) (W.cr (e i) (W.a (e i) (W.a (e j) ψ))) := fun i => by
        rw [Phi_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Transfer.crW_anti_apply, Transfer.a_anti_apply W.toCAR (e j) (e i), map_neg, map_neg, neg_neg]
      simp only [h4]
      rw [Finset.sum_comm, Phi_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_sum, ← Transfer.num_apply, Transfer.num_of_kill he (hsec j) (hka j), map_smul]
    rw [Finset.sum_add_distrib, h3, ← Phi_apply] at h1
    have h5 := h1.const_smul ((N + 1 : ℕ) : ℂ)⁻¹
    have h6 : ((N + 1 : ℕ) : ℂ)⁻¹ • (Phi W e m ψ + (N : ℂ) • Phi W e m ψ) = Phi W e m ψ := by
      have h7 : Phi W e m ψ + (N : ℂ) • Phi W e m ψ = ((N + 1 : ℕ) : ℂ) • Phi W e m ψ := by
        push_cast; rw [add_smul, one_smul, add_comm]
      rw [h7, smul_smul, inv_mul_cancel₀ hN, one_smul]
    rw [h6] at h5
    exact h5.congr_of_eventuallyEq (Filter.Eventually.of_forall hfun)

/-- **Commuting families.** The derivatives of two commuting groups of unitaries commute, in the weak sense. -/
theorem inner_comm {Γ Γ' : ℝ → F ≃ₗᵢ[ℂ] F} (hc : ∀ s t ψ, Γ s (Γ' t ψ) = Γ' t (Γ s ψ))
    (hn : ∀ s ψ, Γ s (Γ (-s) ψ) = ψ) (hn' : ∀ s ψ, Γ' s (Γ' (-s) ψ) = ψ) {φ ψ φ₁ φ₁' ψ₁ ψ₁' : F}
    (h0 : ∀ χ ∈ ({φ, ψ} : Set F), Γ 0 χ = χ ∧ Γ' 0 χ = χ)
    (h1 : HasDerivAt (fun s => Γ s φ) φ₁ 0) (h2 : HasDerivAt (fun s => Γ' s φ) φ₁' 0)
    (h3 : HasDerivAt (fun s => Γ s ψ) ψ₁ 0) (h4 : HasDerivAt (fun s => Γ' s ψ) ψ₁' 0) :
    ⟪φ₁, ψ₁'⟫_ℂ = ⟪φ₁', ψ₁⟫_ℂ := by
  have hφ := h0 φ (by simp)
  have hψ := h0 ψ (by simp)
  have key : ∀ s, ⟪Γ s φ - φ, Γ' s ψ - ψ⟫_ℂ = ⟪Γ' (-s) φ - φ, Γ (-s) ψ - ψ⟫_ℂ := fun s => by
    have e1 : ⟪Γ s φ, Γ' s ψ⟫_ℂ = ⟪Γ' (-s) φ, Γ (-s) ψ⟫_ℂ := by
      rw [← (Γ' s).inner_map_map (Γ' (-s) φ), hn', ← (Γ s).inner_map_map φ, hc, hn]
    have e2 : ⟪Γ s φ, ψ⟫_ℂ = ⟪φ, Γ (-s) ψ⟫_ℂ := by rw [← (Γ s).inner_map_map φ, hn]
    have e3 : ⟪φ, Γ' s ψ⟫_ℂ = ⟪Γ' (-s) φ, ψ⟫_ℂ := by rw [← (Γ' s).inner_map_map (Γ' (-s) φ), hn']
    simp only [inner_sub_left, inner_sub_right, e1, e2, e3]
    ring
  have hneg : Filter.Tendsto (fun s : ℝ => -s) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Filter.Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 (-0)) := continuous_neg.tendsto 0
      rw [neg_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact neg_ne_zero.2 hs
  have l1 := Filter.Tendsto.inner (𝕜 := ℂ) (hasDerivAt_iff_tendsto_slope.1 h1) (hasDerivAt_iff_tendsto_slope.1 h4)
  have l2 := Filter.Tendsto.inner (𝕜 := ℂ) ((hasDerivAt_iff_tendsto_slope.1 h2).comp hneg)
    ((hasDerivAt_iff_tendsto_slope.1 h3).comp hneg)
  refine tendsto_nhds_unique l1 (l2.congr fun s => ?_)
  simp only [Function.comp_apply, slope, vsub_eq_sub, sub_zero, hφ.1, hφ.2, hψ.1, hψ.2]
  simp only [← Complex.coe_smul, inner_smul_left, inner_smul_right, conj_ofReal, key s]
  push_cast
  rw [inv_neg]
  ring

end Second

/-! ### The phases as a differentiable family -/

section Phases

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] {M : LineData X}

/-- Multiplication by the phases `exp (2πi s f)`, as a family of unitaries. -/
theorem exists_phases (M : LineData X) {f : X → ℝ} (hf : Measurable f) {b : ℝ} (hb : ∀ x, |f x| ≤ b)
    {m : M.Space →L[ℂ] M.Space} (hm : IsMult (fun x => (f x : ℂ)) m) :
    ∃ V : ℝ → M.Space ≃ₗᵢ[ℂ] M.Space, (∀ s, M.IsMul (fun x => exp (2 * Real.pi * I * (s * f x : ℝ))) (V s)) ∧
      (∀ u, V 0 u = u) ∧ (∀ s u, V s (V (-s) u) = u) ∧
      ∀ u, HasDerivAt (fun s => V s u) ((2 * Real.pi * I : ℂ) • m u) 0 := by
  choose V hV using fun s : ℝ => exists_mul M (hf.const_mul s)
  have h0 : ∀ u, V 0 u = u := fun u => by
    refine Lp.ext ?_
    filter_upwards [hV 0 u] with x hx
    rw [hx]; simp
  refine ⟨V, hV, h0, fun s u => ?_, fun u => ?_⟩
  · refine Lp.ext ?_
    filter_upwards [hV s (V (-s) u), hV (-s) u] with x h1 h2
    rw [h1, h2, ← mul_assoc, ← Complex.exp_add]
    have : 2 * Real.pi * I * (s * f x : ℝ) + 2 * Real.pi * I * (-s * f x : ℝ) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, one_mul]
  · rw [hasDerivAt_iff_isLittleO]
    simp only [h0, sub_zero]
    set c : ℝ := 2 * Real.pi * (|b| + 1) with hc
    have hpi := Real.pi_pos
    have hc0 : 0 < c := by positivity
    have hO : (fun s : ℝ => V s u - u - s • (2 * Real.pi * I : ℂ) • m u) =O[𝓝 0] fun s : ℝ => s ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (c ^ 2 * ‖u‖) ?_
      have h1 : ∀ᶠ s : ℝ in 𝓝 0, |s| < 1 / c := by
        have := Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 1 / c)
        filter_upwards [this] with s hs
        simpa using hs
      filter_upwards [h1] with s hs
      have h2 : ‖V s u - u - s • (2 * Real.pi * I : ℂ) • m u‖ ≤ (c ^ 2 * s ^ 2) * ‖u‖ := by
        refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
        have h3 : s • (2 * Real.pi * I : ℂ) • m u = ((s : ℂ) * (2 * Real.pi * I)) • m u :=
          (Complex.coe_smul s _).symm.trans (smul_smul _ _ _)
        rw [h3]
        filter_upwards [hV s u, hm u, Lp.coeFn_sub (V s u - u) (((s : ℂ) * (2 * Real.pi * I)) • m u),
          Lp.coeFn_sub (V s u) u, Lp.coeFn_smul ((s : ℂ) * (2 * Real.pi * I)) (m u)] with x e1 e2 e3 e4 e5
        rw [e3, Pi.sub_apply, e4, Pi.sub_apply, e5, Pi.smul_apply, e1, e2, smul_eq_mul]
        set z : ℂ := 2 * Real.pi * I * (s * f x : ℝ) with hz
        have hzn : ‖z‖ ≤ c * |s| := by
          have : ‖z‖ = 2 * Real.pi * (|s| * |f x|) := by
            rw [hz, norm_mul, norm_mul, norm_mul, norm_I, norm_real, norm_real, Complex.norm_ofNat,
              Real.norm_of_nonneg hpi.le, Real.norm_eq_abs, abs_mul, mul_one]
          rw [this, hc]
          have h6 : |f x| ≤ |b| + 1 := by linarith [hb x, le_abs_self b]
          have := abs_nonneg s
          calc 2 * Real.pi * (|s| * |f x|) ≤ 2 * Real.pi * (|s| * (|b| + 1)) := by gcongr
            _ = _ := by ring
        have hz1 : ‖z‖ ≤ 1 := by
          refine hzn.trans ?_
          rw [lt_div_iff₀ hc0] at hs
          linarith
        have h7 : exp z * u x - u x - (s : ℂ) * (2 * Real.pi * I) * ((f x : ℂ) * u x) =
            (exp z - 1 - z) * u x := by
          rw [hz]; push_cast; ring
        rw [h7, norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (Complex.norm_exp_sub_one_sub_id_le hz1).trans ?_
        calc ‖z‖ ^ 2 ≤ (c * |s|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzn 2
          _ = _ := by rw [mul_pow, sq_abs]
      rw [Real.norm_of_nonneg (sq_nonneg s)]
      exact h2.trans_eq (by ring)
    refine hO.trans_isLittleO ?_
    simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two

end Phases

end FluxCurv

namespace FluxCurv

/-! ### Evaluation vectors of the lowest level -/

/-- At large `L` every closed form has a primitive in the physical unit ball around every point. -/
theorem exists_prim (R : RefSurface) (A : ℝ) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ M : MagLine R A, L₀ ≤ M.L →
    ∀ (a : closedForms R.X) (y : R.X), ∃ ψ, M.PrimNear a y 1 ψ := by
  classical
  obtain ⟨K, _, ch, C, L₀, hh, hd, hC, hL₀, H⟩ := TestVec.exists_fixedCharts R A 1
  refine ⟨L₀, hL₀, fun M hM a y => ?_⟩
  obtain ⟨k, hky, hkb, Hx⟩ := H M hM y
  set χ := ch k with hχ
  set z₀ := χ y with hz₀
  set O := Metric.ball z₀ 1 with hO
  have hO3 : O ⊆ Metric.closedBall (0 : ℂ) 3 := fun z hz => by
    rw [mem_closedBall_zero_iff]
    have h1 := mem_ball_zero_iff.1 hkb
    have h2 := mem_ball_iff_norm.1 hz
    calc ‖z‖ = ‖(z - z₀) + z₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ 3 := by linarith
  have hOt : O ⊆ χ.target := hO3.trans (hd k)
  have hz₀O : z₀ ∈ O := Metric.mem_ball_self one_pos
  obtain ⟨ψ₀, h0, hs, hp⟩ := LineData.exists_primitive a (hh k) one_pos hOt
  set D : Set R.X := χ.source ∩ χ ⁻¹' O with hD
  have hDo : IsOpen D := χ.isOpen_inter_preimage Metric.isOpen_ball
  set ψ : R.X → ℝ := D.piecewise (fun x => ψ₀ (χ x)) fun _ => 0 with hψ
  have hψO : ∀ z ∈ O, ψ (χ.symm z) = ψ₀ z := fun z hz => by
    have hzD : χ.symm z ∈ D := ⟨χ.map_target (hOt hz), by
      rw [mem_preimage, χ.right_inv (hOt hz)]; exact hz⟩
    rw [hψ, piecewise_eq_of_mem _ _ _ hzD, χ.right_inv (hOt hz)]
  refine ⟨ψ, ?_, χ, O, hh k, Metric.isOpen_ball, convex_ball _ _, hOt, hky, hz₀O, fun x hx => ?_, ?_, ?_⟩
  · refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hDo.measurableSet
    exact hs.continuousOn.comp (χ.continuousOn.mono inter_subset_left) fun x hx => hx.2
  · obtain ⟨h1, -, h3⟩ := Hx x hx
    exact ⟨h1, mem_ball_iff_norm.2 h3⟩
  · exact hs.congr hψO
  · intro z hz
    rw [hp z hz]
    refine dbarC_congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with q hq
    rw [hψO q hq]

/-- **Evaluation vectors.** For every flux there are an orthonormal basis `e` of the lowest level and
vectors `u y` that represent the values at the points `y` and are concentrated near these points. -/
theorem exists_eval (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) : ∃ (C : ℕ → ℝ) (L₀ : ℝ), 1 ≤ L₀ ∧
    ∀ M : MagLine R A, L₀ ≤ M.L → ∀ a : closedForms R.X, ∃ (κ₀ : Type) (_ : Fintype κ₀) (e : κ₀ → M.Space)
      (u : R.X → M.Space), Orthonormal ℂ e ∧ (∀ g, (∀ i, ⟪e i, g⟫_ℂ = 0) → g ∈ (M.U a)ᗮ) ∧
        StronglyMeasurable u ∧ (∀ᵐ y ∂M.ν, ∀ i, ⟪u y, e i⟫_ℂ = e i y) ∧
        ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
          (W : FockRep M.Space F) (κ : ℝ) (N : SurfNet M W κ) (y : R.X),
            N.toFockNet.Vec C (N.cell y) 1 (u y) := by
  classical
  obtain ⟨ε, C₁, L₁, hε, hC₁, hL₁, HB⟩ := MagLine.exists_solve F2 R A
  obtain ⟨C₂, L₂, hC₂, hL₂, Hτ⟩ := MagLine.exists_testVec A
  obtain ⟨L₃, hL₃, Hψ⟩ := exists_prim R A
  obtain ⟨γ, L₄, -, -, Hlev⟩ := Transfer.exists_level F2 A 0
  obtain ⟨C, HC⟩ := SurfNet.vec_of_tail hε
  set b₀ : ℝ := C₁ * Real.exp (ε * (1 + 1)) * C₂ with hb₀
  have hb₀0 : 0 ≤ b₀ := by positivity
  refine ⟨fun m => C m * b₀, max L₁ (max L₂ (max L₃ L₄)), hL₁.trans (le_max_left _ _), ?_⟩
  intro M hM a
  have hM1 : L₁ ≤ M.L := (le_max_left _ _).trans hM
  have hM' := (le_max_right _ _).trans hM
  have hM2 : L₂ ≤ M.L := (le_max_left _ _).trans hM'
  have hM'' := (le_max_right _ _).trans hM'
  have hM3 : L₃ ≤ M.L := (le_max_left _ _).trans hM''
  have hM4 : L₄ ≤ M.L := (le_max_right _ _).trans hM''
  obtain ⟨Tw⟩ := M.toLineData.exists_twist a
  obtain ⟨Lv, -⟩ := Hlev R M hM4 a Tw
  have : IsFiniteMeasure M.ν := SurfNet.finite_ν M
  let b := stdOrthonormalBasis ℂ Lv.U
  let e := Transfer.fam (Transfer.iso Tw Lv) b
  have he : Orthonormal ℂ e := Transfer.fam_orthonormal _ b
  have heU : ∀ i, e i ∈ M.U a := fun i => Transfer.iso_mem_U Tw Lv (b i)
  have hspan : ∀ f ∈ M.U a, f = ∑ i, ⟪e i, f⟫_ℂ • e i := fun f hf => by
    obtain ⟨s, rfl⟩ := Transfer.iso_surj Tw Lv 0 hf
    exact (Transfer.sum_fam (Transfer.iso Tw Lv) b s).symm
  choose s hs using fun i => Transfer.exists_rep Tw Lv (b i)
  have hrep : ∀ i, M.Rep a (e i) (s i) := fun i => (hs i).2.2
  let u : R.X → M.Space := fun y => ∑ i, conj (M.flat (s i) y) • e i
  have hue : ∀ y i, ⟪u y, e i⟫_ℂ = M.flat (s i) y := fun y i => by
    simp only [u]
    rw [sum_inner, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_self_eq_norm_sq_to_K, he.norm_eq_one, conj_conj]; simp
    · intro j _ hj
      rw [inner_smul_left, he.inner_eq_zero hj, mul_zero]
    · simp
  refine ⟨_, inferInstance, e, u, he, fun g hg => ?_, ?_, ?_, ?_⟩
  · rw [Submodule.mem_orthogonal]
    intro f hf
    rw [hspan f hf, sum_inner]
    exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_left, hg i, mul_zero]
  · refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
    exact ((continuous_conj.measurable.comp
      (Transfer.flat_meas M.toLineData (hrep i).1.1)).stronglyMeasurable).smul_const _
  · have h1 : ∀ᵐ y ∂M.ν, ∀ i, e i y = M.flat (s i) y := ae_all_iff.2 fun i => (hrep i).2
    filter_upwards [h1] with y hy i
    rw [hue, hy i]
  · intro F _ _ _ W κ N y
    obtain ⟨B, S, hB, hBt, -, -⟩ := HB M hM1
    obtain ⟨τ, -, hτn, hτ0, Hj⟩ := Hτ R M hM2
    obtain ⟨ψ, hψ⟩ := Hψ M hM3 a y
    obtain ⟨V, hV⟩ := exists_mul M.toLineData hψ.1
    have hj := Hj a y ψ (fun i => V (τ i y)) (B a) hψ (fun i => hV (τ i y)) (hB a).1 (hB a).2
    -- the projected test vector
    have hsup : ∀ᵐ x ∂M.ν, 1 < M.dist.r y x → V (τ 0 y) x = 0 := by
      filter_upwards [hV (τ 0 y), hτ0 0 y] with x h1 h2 hx
      rw [h1, h2 hx, mul_zero]
    have htail : ∀ r, 0 ≤ r → ∫ z in {z | r ≤ M.dist.r y z}, ‖B a (V (τ 0 y)) z‖ ^ 2 ∂M.ν ≤
        (b₀ * Real.exp (-(ε * r))) ^ 2 := fun r hr => by
      refine (Tame.tail hε (hBt a ε hε le_rfl).1 zero_le_one hr hsup).trans ?_
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h1 : ‖V (τ 0 y)‖ ≤ C₂ := by rw [V.norm_map]; exact hτn 0 y
      calc _ ≤ C₁ * Real.exp (ε * (1 + 1)) * Real.exp (-(ε * r)) * C₂ := by gcongr
        _ = _ := by rw [hb₀]; ring
    have hvec := HC R A κ M F W N y _ b₀ hb₀0 htail
    -- it is the evaluation vector up to a phase
    obtain ⟨h0, -, i₀, θ₀, θ₁, c, hy, hθ₀, -, H⟩ := hj
    obtain ⟨q, hq0, hq, hflat⟩ := Transfer.flat_eq M.toLineData hy
    set θ : ℂ := θ₀ * (√(M.w.w i₀ y) : ℂ) / q with hθ
    have hθn : ‖θ‖ = 1 := by
      have h1 : ‖q‖ = √(M.w.w i₀ y) := by rw [← hq, Real.sqrt_sq (norm_nonneg _)]
      have h2 : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq0
      rw [hθ, norm_div, norm_mul, hθ₀, one_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← h1,
        div_self h2]
    have hin : ∀ i, ⟪B a (V (τ 0 y)), e i⟫_ℂ = θ * M.flat (s i) y := fun i => by
      rw [(H (e i) (s i) (hrep i)).1, hflat _ (hrep i).1.1, hθ]
      field_simp
    have hBu : B a (V (τ 0 y)) = conj θ • u y := by
      rw [hspan _ h0]
      simp only [u]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← inner_conj_symm, hin, map_mul, smul_smul]
    have hu : u y = θ • B a (V (τ 0 y)) := by
      rw [hBu, smul_smul, mul_conj', hθn]; simp
    rw [hu]
    refine ⟨?_, fun r m => ?_⟩
    · rw [norm_smul, hθn, one_mul, mul_one]
      exact hvec.1
    · rw [map_smul, ← smul_sub, norm_smul, hθn, one_mul, mul_one]
      exact hvec.2 r m

/-! ### Smooth functions are Lipschitz in the physical distance -/

theorem fun_lip (R : RefSurface) (A : ℝ) {f : R.X → ℝ} (hf : SmoothFun f) : ∃ C : ℝ, 0 < C ∧
    ∀ (M : MagLine R A) (x y : R.X), |f x - f y| ≤ C * M.dist.r x y / M.L := by
  have : Nonempty R.X := ConnectedSpace.toNonempty
  obtain ⟨a, ⟨gR⟩⟩ := exists_boundedGeom R.h R.isArea
  have ha1 := gR.A_one
  have ha : 0 < a := one_pos.trans_le ha1
  obtain ⟨K, hK, HK⟩ := Solve.exists_D_le R A gR
  obtain ⟨Cf, hCf, Hf⟩ := hf.grad_bdd R.h
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn (hf.continuous.continuousOn (s := univ))
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb this.some (mem_univ _))
  set Q : ℝ := 4 * (Cf * a) * a + 4 * b ^ 2 * a with hQ
  have hQ0 : 0 < Q := by positivity
  have key : ∀ x y, (f x - f y) ^ 2 ≤ Q * gR.D x y := fun x y => by
    have hD := gR.D_nonneg x y
    rcases le_or_gt (gR.D x y) (1 / a) with h | h
    · obtain ⟨k, hxs, hxb⟩ := gR.cover x
      obtain ⟨hys, hyb, hn⟩ := gR.near k x hxs (Metric.ball_subset_closedBall hxb) y h
      have h23 : Metric.closedBall (0 : ℂ) 2 ⊆ Metric.closedBall (0 : ℂ) 3 :=
        Metric.closedBall_subset_closedBall (by norm_num)
      have h1 := TestVec.smooth_sub_sq_le hf (gR.ch_hol k) (convex_closedBall (0 : ℂ) 2)
        (h23.trans (gR.disc k)) (K := Cf * a) (by positivity) (fun z hz =>
          (Hf _ (gR.ch_hol k) z (gR.disc k (h23 hz))).trans
            (mul_le_mul_of_nonneg_left (gR.dens_upper k z (h23 hz)) hCf.le))
        ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))) hxb) hyb
      rw [(gR.ch k).left_inv hxs, (gR.ch k).left_inv hys] at h1
      have h2 : ‖gR.ch k x - gR.ch k y‖ ^ 2 ≤ a * gR.D x y := hn
      calc (f x - f y) ^ 2 ≤ 4 * (Cf * a) * ‖gR.ch k x - gR.ch k y‖ ^ 2 := h1
        _ ≤ 4 * (Cf * a) * (a * gR.D x y) := by gcongr
        _ ≤ Q * gR.D x y := by
            have : 0 ≤ 4 * b ^ 2 * a * gR.D x y := by positivity
            rw [hQ]; linarith
    · have h1 : |f x - f y| ≤ 2 * b := by
        have e1 := hb x (mem_univ _)
        have e2 := hb y (mem_univ _)
        rw [Real.norm_eq_abs] at e1 e2
        linarith [abs_sub (f x) (f y)]
      have h2 : (f x - f y) ^ 2 ≤ (2 * b) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h3 : 1 ≤ a * gR.D x y := by
        rw [div_lt_iff₀ ha] at h
        linarith
      calc (f x - f y) ^ 2 ≤ 4 * b ^ 2 * 1 := by linarith
        _ ≤ 4 * b ^ 2 * (a * gR.D x y) := by gcongr
        _ ≤ Q * gR.D x y := by
            have : 0 ≤ 4 * (Cf * a) * a * gR.D x y := by positivity
            rw [hQ]; linarith
  refine ⟨√(Q * K), by positivity, fun M x y => ?_⟩
  have hL := M.L_pos
  have h1 : M.dist.r x y = M.L * √(M.geom.D x y) := rfl
  have h2 : √(Q * K) * M.dist.r x y / M.L = √(Q * K * M.geom.D x y) := by
    rw [h1, Real.sqrt_mul (by positivity : 0 ≤ Q * K) (M.geom.D x y)]
    field_simp
  rw [h2]
  refine Real.abs_le_sqrt ((key x y).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (HK M x y) hQ0.le

/-! ### Second quantizations as sums of local terms -/

section Pieces

variable {R : RefSurface} {A : ℝ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {M : MagLine R A} {W : FockRep M.Space F} {κ : ℝ}

/-- The part at the cell `w` of the second quantization of the function `h`. -/
def piece (N : SurfNet M W κ) (u : R.X → M.Space) (h : R.X → ℝ) (w : N.Λ) : F →L[ℂ] F :=
  ∫ y in N.cell ⁻¹' {w}, W.cr ((N.cell ⁻¹' {w}).indicator (fun y => (h y : ℂ) • u y) y) *
    W.a ((N.cell ⁻¹' {w}).indicator u y) ∂M.ν

theorem vec_smul {N : FockNet κ W} {C : ℕ → ℝ} {x : N.Λ} {u : M.Space} (hu : N.Vec C x 1 u) {c : ℂ} {b : ℝ}
    (hc : ‖c‖ ≤ b) : N.Vec (fun m => |C m|) x b (c • u) := by
  refine ⟨?_, fun r m => ?_⟩
  · have h1 := hu.1.trans ((mul_one _).le.trans (le_abs_self _))
    rw [norm_smul, mul_comm]
    exact mul_le_mul h1 hc (norm_nonneg _) (abs_nonneg _)
  · have h1 : ‖u - N.Q (N.ball x r) u‖ ≤ |C m| / (1 + r) ^ m := (hu.2 r m).trans
      (div_le_div_of_nonneg_right ((mul_one _).le.trans (le_abs_self _)) (by positivity))
    rw [map_smul, ← smul_sub, norm_smul]
    calc ‖c‖ * ‖u - N.Q (N.ball x r) u‖ ≤ b * (|C m| / (1 + r) ^ m) :=
          mul_le_mul hc h1 (norm_nonneg _) ((norm_nonneg _).trans hc)
      _ = _ := by ring

theorem vec_zero {N : FockNet κ W} {C : ℕ → ℝ} {x : N.Λ} {b : ℝ} (hb : 0 ≤ b) :
    N.Vec (fun m => |C m|) x b 0 := by
  refine ⟨by rw [norm_zero]; positivity, fun r m => ?_⟩
  rw [map_zero, sub_zero, norm_zero]
  positivity

/-- The parts are local, with the strength of the function on the cell. -/
theorem piece_local (κ : ℝ) (C : ℕ → ℝ) : ∃ C₁ : ℕ → ℝ, ∀ (R : RefSurface) (A : ℝ) (F : Type)
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (M : MagLine R A)
    (W : FockRep M.Space F) (N : SurfNet M W κ) (u : R.X → M.Space) (h : R.X → ℝ) (w : N.Λ) (b : ℝ),
    StronglyMeasurable u → Measurable h → (∀ y, N.toFockNet.Vec C (N.cell y) 1 (u y)) → 0 ≤ b →
    (∀ y, N.cell y = w → |h y| ≤ b) → N.Local C₁ w b (piece N u h w) := by
  obtain ⟨C₁, H⟩ := FockNet.integral_quad κ fun m => |C m|
  refine ⟨fun m => |C₁ m| * |κ|, ?_⟩
  intro R A F _ _ _ M W N u h w b hu hh hv hb hhb
  have hfin : IsFiniteMeasure M.ν := SurfNet.finite_ν M
  have hms := N.cell_meas w
  have h1 := H M.Space F W N.toFockNet w b 1 R.X (M.ν.restrict (N.cell ⁻¹' {w}))
    ((N.cell ⁻¹' {w}).indicator fun y => (h y : ℂ) • u y) ((N.cell ⁻¹' {w}).indicator u) hb zero_le_one
    (((measurable_ofReal.comp hh).stronglyMeasurable.smul hu).indicator hms) (hu.indicator hms)
    (fun y => ?_) (fun y => ?_)
  · rw [measureReal_restrict_apply_univ, mul_one] at h1
    refine local_weaken (q := |κ|) h1 (by positivity) ?_ (fun m => le_rfl) hb
    exact mul_le_mul_of_nonneg_right ((N.mass w).trans (le_abs_self _)) hb
  · by_cases hy : y ∈ N.cell ⁻¹' {w}
    · rw [indicator_of_mem hy]
      have hy' : N.cell y = w := hy
      have h2 := hv y
      rw [hy'] at h2
      exact vec_smul h2 (by rw [norm_real]; exact hhb y hy')
    · rw [indicator_of_notMem hy]
      exact vec_zero hb
  · by_cases hy : y ∈ N.cell ⁻¹' {w}
    · rw [indicator_of_mem hy]
      have hy' : N.cell y = w := hy
      have h2 := hv y
      rw [hy'] at h2
      have h3 := vec_smul h2 (c := 1) (b := 1) (by simp)
      rwa [one_smul] at h3
    · rw [indicator_of_notMem hy]
      exact vec_zero zero_le_one

/-- Matrix elements of the second quantization. -/
theorem Phi_inner {κ₀ : Type} [Fintype κ₀] {e : κ₀ → M.Space} (he : Orthonormal ℂ e) (m : M.Space → M.Space)
    {φ ψ : F} (hφ : Kill W e φ) :
    ⟪φ, Phi W e m ψ⟫_ℂ = ∑ i, ∑ j, ⟪e i, m (e j)⟫_ℂ * ⟪W.a (e i) φ, W.a (e j) ψ⟫_ℂ := by
  rw [Phi_apply, inner_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FockAlg.inner_cr_right, hφ.expand he, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_conj_symm]

/-- The sum of the local parts is the second quantization, on states of the lowest level. -/
theorem sum_piece (N : SurfNet M W κ) {κ₀ : Type} [Fintype κ₀] {e : κ₀ → M.Space} (he : Orthonormal ℂ e)
    {u : R.X → M.Space} (hu : StronglyMeasurable u) {c : ℝ} (hub : ∀ y, ‖u y‖ ≤ c)
    (hue : ∀ᵐ y ∂M.ν, ∀ i, ⟪u y, e i⟫_ℂ = e i y) {h : R.X → ℝ} (hh : Measurable h) {b : ℝ}
    (hb : ∀ y, |h y| ≤ b) {m : M.Space →L[ℂ] M.Space} (hm : IsMult (fun y => (h y : ℂ)) m) {φ ψ : F}
    (hφ : Kill W e φ) (hψ : Kill W e ψ) : ⟪φ, (∑ w, piece N u h w) ψ⟫_ℂ = ⟪φ, Phi W e m ψ⟫_ℂ := by
  have hfin : IsFiniteMeasure M.ν := SurfNet.finite_ν M
  let j : R.X → ℂ := fun y => (h y : ℂ) * ⟪W.a (u y) φ, W.a (u y) ψ⟫_ℂ
  let Λ : (F →L[ℂ] F) →L[ℂ] ℂ := (innerSL ℂ φ).comp (ContinuousLinearMap.apply ℂ F ψ)
  have hΛ : ∀ T : F →L[ℂ] F, Λ T = ⟪φ, T ψ⟫_ℂ := fun T => rfl
  have hj : ∀ y, ⟪φ, (W.cr ((h y : ℂ) • u y) * W.a (u y)) ψ⟫_ℂ = j y := fun y => by
    rw [mul_apply_eq_comp, FockAlg.inner_cr_right, Transfer.aW_smul, smul_apply, inner_smul_left,
      conj_conj]
  -- integrability
  have hc : 0 ≤ c ∨ IsEmpty R.X := by
    rcases isEmpty_or_nonempty R.X with h | ⟨⟨y⟩⟩
    · exact Or.inr h
    · exact Or.inl ((norm_nonneg _).trans (hub y))
  have hopm : StronglyMeasurable fun y => W.cr ((h y : ℂ) • u y) * W.a (u y) :=
    (FockAlg.measurable_cr ((measurable_ofReal.comp hh).stronglyMeasurable.smul hu)).mul
      (FockAlg.measurable_a hu)
  have hopi : Integrable (fun y => W.cr ((h y : ℂ) • u y) * W.a (u y)) M.ν := by
    refine Integrable.of_bound hopm.aestronglyMeasurable (|b| * |c| * |c|) (Filter.Eventually.of_forall
      fun y => ?_)
    have h1 : ‖u y‖ ≤ |c| := (hub y).trans (le_abs_self _)
    have h2 : ‖W.cr ((h y : ℂ) • u y)‖ ≤ |b| * |c| := by
      rw [(W.norm_a _).2, norm_smul, norm_real]
      exact mul_le_mul ((hb y).trans (le_abs_self _)) h1 (norm_nonneg _) (abs_nonneg _)
    have h3 : ‖W.a (u y)‖ ≤ |c| := by rw [(W.norm_a _).1]; exact h1
    exact norm_mul_le_of_le h2 h3
  have hji : Integrable j M.ν := by
    have h1 := Λ.integrable_comp hopi
    refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
    exact (hΛ _).trans (hj y)
  -- the parts
  have hpart : ∀ w, ⟪φ, piece N u h w ψ⟫_ℂ = ∫ y in N.cell ⁻¹' {w}, j y ∂M.ν := fun w => by
    have h1 : piece N u h w = ∫ y in N.cell ⁻¹' {w}, W.cr ((h y : ℂ) • u y) * W.a (u y) ∂M.ν := by
      refine setIntegral_congr_fun (N.cell_meas w) fun y hy => ?_
      simp only [indicator_of_mem hy]
    rw [h1, ← hΛ, ← Λ.integral_comp_comm hopi.integrableOn]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hΛ _).trans (hj y))
  have hsum : ⟪φ, (∑ w, piece N u h w) ψ⟫_ℂ = ∫ y, j y ∂M.ν := by
    rw [_root_.sum_apply, inner_sum, Finset.sum_congr rfl fun w _ => hpart w]
    rw [← integral_iUnion_fintype (fun w => N.cell_meas w) (fun w w' hww => ?_) fun w => hji.integrableOn]
    · have h2 : ⋃ w, N.cell ⁻¹' {w} = univ := by
        ext y; simp
      rw [h2, setIntegral_univ]
    · exact Disjoint.preimage _ (Set.disjoint_singleton.2 hww)
  rw [hsum, Phi_inner he m hφ]
  -- the matrix elements
  have hme : ∀ᵐ y ∂M.ν, ∀ i, (m (e i)) y = (h y : ℂ) * e i y := ae_all_iff.2 fun i => hm (e i)
  have h3 : ∫ y, j y ∂M.ν = ∫ y, ∑ i, ∑ k, ⟪e i y, (m (e k)) y⟫_ℂ * ⟪W.a (e i) φ, W.a (e k) ψ⟫_ℂ ∂M.ν := by
    refine integral_congr_ae ?_
    filter_upwards [hue, hme] with y h1 h2
    simp only [j]
    rw [hφ.expand he (u y), hψ.expand he (u y), sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_left, inner_smul_right, h1, h1, h2, RCLike.inner_apply]
    ring
  have h4 : ∀ i k, Integrable (fun y => ⟪e i y, (m (e k)) y⟫_ℂ * ⟪W.a (e i) φ, W.a (e k) ψ⟫_ℂ) M.ν :=
    fun i k => (L2.integrable_inner (𝕜 := ℂ) (e i) (m (e k))).mul_const _
  rw [h3, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => h4 i k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => h4 i k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_const, L2.inner_def]

end Pieces

end FluxCurv

namespace FluxCurv

/-! ### The curvature for two exact forms -/

section Algebra

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- In a commutator of two compressions one of the operators may be replaced by an operator with the same
compression that commutes with the projection. -/
theorem comm_compress {P A' A S : F →L[ℂ] F} (hPP : P * P = P) (h1 : A' * P = P * A')
    (h2 : P * A' * P = P * A * P) (c : ℂ) :
    (P * A * P + c • P) * (P * S * P) - P * S * P * (P * A * P + c • P) = P * (A' * S - S * A') * P := by
  have e1 : P * A' * P = P * A' := by rw [mul_assoc, h1, ← mul_assoc, hPP]
  have e1' : P * A' * P = A' * P := by rw [mul_assoc, h1, ← mul_assoc, hPP]
  have e2 : P * (P * S * P) = P * S * P := by rw [← mul_assoc, ← mul_assoc, hPP]
  have e3 : P * S * P * P = P * S * P := by rw [mul_assoc, hPP]
  rw [← h2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, e2, e3, add_sub_add_right_eq_sub]
  have e4 : P * A' * P * (P * S * P) = P * A' * S * P := by
    rw [e1, mul_assoc P A' (P * S * P), ← mul_assoc A' (P * S) P, ← mul_assoc A' P S, h1,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, hPP]
  have e5 : P * S * P * (P * A' * P) = P * S * A' * P := by
    rw [e1', mul_assoc (P * S) P (A' * P), ← mul_assoc P A' P, e1', ← mul_assoc]
  rw [e4, e5]
  noncomm_ring

theorem smul_sum_comm {J : Type} [Fintype J] (Y : J → F →L[ℂ] F) (S : F →L[ℂ] F) (z : ℂ) :
    (z • ∑ x, Y x) * S - S * (z • ∑ x, Y x) = (-z) • ∑ x, (S * Y x - Y x * S) := by
  have h1 : ∑ x, (S * Y x - Y x * S) = S * ∑ x, Y x - (∑ x, Y x) * S := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [h1, smul_mul_assoc, mul_smul_comm, neg_smul, ← smul_sub, ← smul_neg, neg_sub]

/-- The commutator of the generators in terms of the compressions of two commuting charges. -/
theorem comm_identity {P K K' Φ Φ' : F →L[ℂ] F} (hP : IsStarProjection P) (hK : IsSelfAdjoint K)
    (hK' : IsSelfAdjoint K') {c : ℝ} (h : ∀ ψ, P ψ = ψ → K ψ = (c : ℂ) • (Φ ψ - P (Φ ψ)))
    (h' : ∀ ψ, P ψ = ψ → K' ψ = (c : ℂ) • (Φ' ψ - P (Φ' ψ)))
    (hc : ∀ φ ψ, P φ = φ → P ψ = ψ → ⟪Φ φ, Φ' ψ⟫_ℂ = ⟪Φ' φ, Φ ψ⟫_ℂ)
    (hΦ : ∀ φ ψ, P φ = φ → P ψ = ψ → ⟪φ, Φ ψ⟫_ℂ = ⟪Φ φ, ψ⟫_ℂ)
    (hΦ' : ∀ φ ψ, P φ = φ → P ψ = ψ → ⟪φ, Φ' ψ⟫_ℂ = ⟪Φ' φ, ψ⟫_ℂ) :
    P * (K * K' - K' * K) * P =
      (-(c ^ 2 : ℝ) : ℂ) • (P * Φ * P * (P * Φ' * P) - P * Φ' * P * (P * Φ * P)) := by
  refine ContinuousLinearMap.ext fun ψ => ext_inner_left ℂ fun φ => ?_
  have hx : P (P φ) = P φ := Transport.proj_proj hP φ
  have hy : P (P ψ) = P ψ := Transport.proj_proj hP ψ
  set x := P φ with hxd
  set y := P ψ with hyd
  have hs : ∀ u v, ⟪u, P v⟫_ℂ = ⟪P u, v⟫_ℂ := fun u v => (hP.isSelfAdjoint.isSymmetric u v).symm
  have hKs : ∀ u v, ⟪u, K v⟫_ℂ = ⟪K u, v⟫_ℂ := fun u v => (hK.isSymmetric u v).symm
  have hKs' : ∀ u v, ⟪u, K' v⟫_ℂ = ⟪K' u, v⟫_ℂ := fun u v => (hK'.isSymmetric u v).symm
  have hproj : ∀ u v, ⟪u - P u, v - P v⟫_ℂ = ⟪u, v⟫_ℂ - ⟪P u, P v⟫_ℂ := fun u v => by
    have e1 : ⟪P u, v⟫_ℂ = ⟪P u, P v⟫_ℂ := by rw [hs, Transport.proj_proj hP]
    have e2 : ⟪u, P v⟫_ℂ = ⟪P u, P v⟫_ℂ := by rw [hs (P u), Transport.proj_proj hP, hs]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, e1, e2]
    ring
  have hL : ⟪φ, (P * (K * K' - K' * K) * P) ψ⟫_ℂ =
      (c ^ 2 : ℝ) * (⟪P (Φ' x), P (Φ y)⟫_ℂ - ⟪P (Φ x), P (Φ' y)⟫_ℂ) := by
    simp only [mul_apply_eq_comp, sub_apply]
    rw [hs, ← hxd, ← hyd, inner_sub_right, hKs x (K' y), hKs' x (K y), h x hx, h' y hy, h' x hx, h y hy]
    simp only [inner_smul_left, inner_smul_right, conj_ofReal, hproj, hc x y hx hy]
    push_cast
    ring
  have hR : ⟪φ, (P * Φ * P * (P * Φ' * P)) ψ⟫_ℂ = ⟪P (Φ x), P (Φ' y)⟫_ℂ := by
    simp only [mul_apply_eq_comp]
    rw [hs, ← hxd, ← hyd, Transport.proj_proj hP, hΦ x _ hx (Transport.proj_proj hP _), hs, hs (P _),
      Transport.proj_proj hP]
  have hR' : ⟪φ, (P * Φ' * P * (P * Φ * P)) ψ⟫_ℂ = ⟪P (Φ' x), P (Φ y)⟫_ℂ := by
    simp only [mul_apply_eq_comp]
    rw [hs, ← hxd, ← hyd, Transport.proj_proj hP, hΦ' x _ hx (Transport.proj_proj hP _), hs, hs (P _),
      Transport.proj_proj hP]
  rw [hL, smul_apply, inner_smul_right, sub_apply, inner_sub_right, hR, hR']
  push_cast
  ring

/-- **Small commutators**, for operators that live on a finite-dimensional subspace. -/
theorem small_comm {G : Submodule ℂ F} [G.HasOrthogonalProjection] [FiniteDimensional ℂ G] {d : ℕ}
    (hd : Module.finrank ℂ G = d) {R R' : F →L[ℂ] F} (hR : IsSelfAdjoint R) (hR' : IsSelfAdjoint R')
    (h1 : R * G.starProjection = R) (h1' : R' * G.starProjection = R')
    (h2 : G.starProjection * R = R) (h2' : G.starProjection * R' = R') {η γ : ℝ} (hγ : 0 < γ)
    (hη : 2 * (d : ℝ) ^ 3 * η ^ 2 < γ ^ 3)
    (h : ‖I • (R * R' - R' * R) * R - R * (I • (R * R' - R' * R))‖ ≤ η)
    (h' : ‖I • (R * R' - R' * R) * R' - R' * (I • (R * R' - R' * R))‖ ≤ η) :
    ‖I • (R * R' - R' * R)‖ ≤ d * γ := by
  let cm : (F →L[ℂ] F) →ₗ[ℂ] (G →L[ℂ] G) :=
    { toFun := fun T => G.orthogonalProjection ∘L T ∘L G.subtypeL
      map_add' := fun S T => by ext v; simp
      map_smul' := fun c T => by ext v; simp }
  have hcm : ∀ T v, cm T v = G.orthogonalProjection (T v) := fun T v => rfl
  have hmul : ∀ S T : F →L[ℂ] F, S * G.starProjection = S → cm (S * T) = cm S * cm T := fun S T hS => by
    refine ContinuousLinearMap.ext fun v => ?_
    have e1 : (S * T) v = S (G.orthogonalProjection (T v) : F) := by
      have := congrArg (fun Z : F →L[ℂ] F => Z (T v)) hS
      exact this.symm
    rw [mul_apply_eq_comp, hcm, hcm, hcm, e1]
  have hnorm : ∀ T : F →L[ℂ] F, ‖cm T‖ ≤ ‖T‖ := fun T => by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    rw [hcm]
    exact (G.norm_orthogonalProjection_apply_le _).trans (T.le_opNorm v)
  have hnorm' : ∀ T : F →L[ℂ] F, T * G.starProjection = T → G.starProjection * T = T → ‖T‖ ≤ ‖cm T‖ :=
    fun T e1 e2 => by
      refine ContinuousLinearMap.opNorm_le_bound _ (cm T).opNorm_nonneg fun v => ?_
      have e3 : T v = (cm T (G.orthogonalProjection v) : F) := by
        have e4 := congrArg (fun Z : F →L[ℂ] F => Z v) e1
        have e5 := congrArg (fun Z : F →L[ℂ] F => Z (G.starProjection v)) e2
        exact e4.symm.trans e5.symm
      rw [e3]
      exact ((cm T).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (G.norm_orthogonalProjection_apply_le v) (norm_nonneg _))
  have hsa : ∀ T : F →L[ℂ] F, IsSelfAdjoint T → IsSelfAdjoint (cm T) := fun T hT => by
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun u v => ?_
    change ⟪G.orthogonalProjection (T u), v⟫_ℂ = ⟪u, G.orthogonalProjection (T v)⟫_ℂ
    rw [Submodule.inner_orthogonalProjection_eq_of_mem_right,
      Submodule.inner_orthogonalProjection_eq_of_mem_left]
    exact hT.isSymmetric _ _
  set Z := I • (R * R' - R' * R) with hZ
  have hZ1 : Z * G.starProjection = Z := by
    rw [hZ, smul_mul_assoc, sub_mul, mul_assoc, mul_assoc, h1, h1']
  have hZ2 : G.starProjection * Z = Z := by
    rw [hZ, mul_smul_comm, mul_sub, ← mul_assoc, ← mul_assoc, h2, h2']
  have hcZ : cm Z = I • (cm R * cm R' - cm R' * cm R) := by
    rw [hZ, map_smul, map_sub, hmul R R' h1, hmul R' R h1']
  refine (hnorm' Z hZ1 hZ2).trans ?_
  rw [hcZ]
  refine Heisenberg.norm_commutator_le hd (hsa R hR) (hsa R' hR') hγ hη ?_ ?_
  · rw [← hcZ, ← hmul Z R hZ1, ← hmul R Z h1, ← map_sub]
    exact (hnorm _).trans h
  · rw [← hcZ, ← hmul Z R' hZ1, ← hmul R' Z h1', ← map_sub]
    exact (hnorm _).trans h'

end Algebra

section Charge

variable {R : RefSurface} {A : ℝ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {M : MagLine R A} {W : FockRep M.Space F} {κ : ℝ} {N : SurfNet M W κ} {ι : Type}
  [Fintype ι] {B : ι → closedForms R.X} {D : R.X →₀ ℕ} {Nel : ℕ} {C : ℕ → ℝ} {E : (ℕ → ℝ) → ℕ → ℝ}

/-- In the ground space all particles are in the lowest level. -/
theorem ground_kill {κ₀ : Type} [Fintype κ₀] {e : κ₀ → M.Space} {a : closedForms R.X}
    (he : ∀ g, (∀ i, ⟪e i, g⟫_ℂ = 0) → g ∈ (M.U a)ᗮ) {ψ : F} (hψ : M.P W a D Nel ψ = ψ) : Kill W e ψ := by
  intro g hg
  have hle : M.Uvan a D ≤ M.U a := by
    refine Submodule.span_mono ?_
    rintro f ⟨s, hs, -⟩
    exact ⟨s, hs, fun p => Solve.vanishTo_zero M.toLineData hs.1.1 p⟩
  have hg' : g ∈ (M.Uvan a D)ᗮ := Submodule.orthogonal_le hle (he g hg)
  have h1 : (M.ground W a D Nel).topologicalClosure ≤ LinearMap.ker (W.a g : F →ₗ[ℂ] F) :=
    Submodule.topologicalClosure_minimal _ (fun φ hφ => hφ.2.1 g hg') (W.a g).isClosed_ker
  exact h1 (Submodule.starProjection_eq_self_iff.1 hψ)

/-- The generator on the ground space, from a family of unitaries that moves the ground spaces. -/
theorem gen_apply (G : Gen N B D Nel C E) (a : closedForms R.X) (t : ι → ℝ) {Γ : ℝ → F ≃ₗᵢ[ℂ] F}
    (hP : ∀ s ψ, M.P W (a + s • form B t) D Nel (Γ s ψ) = Γ s (M.P W a D Nel ψ)) {ψ v : F}
    (hψ : M.P W a D Nel ψ = ψ) (h0 : Γ 0 ψ = ψ) (hd : HasDerivAt (fun s => Γ s ψ) v 0) :
    I • (∑ x, G.K a x t) ψ = v - M.P W a D Nel v := by
  have h1 := Transport.hasDerivAt_apply (G.flow a t) hd
  have h2 : (fun s : ℝ => M.P W (a + s • form B t) D Nel (Γ s ψ)) = fun s => Γ s ψ := by
    funext s; rw [hP, hψ]
  rw [h2, h0] at h1
  have h3 := h1.unique hd
  have h4 : M.P W a D Nel ((∑ x, G.K a x t) ψ) = 0 := by
    have := congrArg (fun T : F →L[ℂ] F => T ψ) (G.compr a t)
    simpa only [mul_apply_eq_comp, hψ, zero_apply] using this
  have h5 : M.P W (a + (0 : ℝ) • form B t) D Nel = M.P W a D Nel := by rw [zero_smul, add_zero]
  rw [h5, smul_apply, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hψ, h4, sub_zero] at h3
  exact eq_sub_of_add_eq h3

/-- The second quantization of a symmetric operator is symmetric on states of the lowest level. -/
theorem Phi_symm {κ₀ : Type} [Fintype κ₀] {e : κ₀ → M.Space} (he : Orthonormal ℂ e) {f : R.X → ℝ}
    {m : M.Space →L[ℂ] M.Space} (hm : IsMult (fun y => (f y : ℂ)) m) {φ ψ : F} (hφ : Kill W e φ)
    (hψ : Kill W e ψ) : ⟪φ, Phi W e m ψ⟫_ℂ = ⟪Phi W e m φ, ψ⟫_ℂ := by
  have hs : ∀ u v : M.Space, ⟪m u, v⟫_ℂ = ⟪u, m v⟫_ℂ := fun u v => by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm u, hm v] with y h1 h2
    rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul]
    have : (starRingEnd ℂ) (f y : ℂ) = f y := conj_ofReal _
    rw [this]; ring
  rw [Phi_inner he m hφ, ← inner_conj_symm (Phi W e m φ), Phi_inner he m hψ, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, inner_conj_symm, inner_conj_symm, hs]

end Charge

/-- **The charge almost commutes with the density of the curvature**, on the ground space. -/
theorem exists_charge_comm (R : RefSurface) (A κ : ℝ) (C Cu : ℕ → ℝ) (E : (ℕ → ℝ) → ℕ → ℝ) {f : R.X → ℝ}
    (hf : SmoothFun f) : ∃ q : ℝ, 0 ≤ q ∧ ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (M : MagLine R A) (W : FockRep M.Space F) (N : SurfNet M W κ) (ι : Type) [Fintype ι]
    (B : ι → closedForms R.X) (D : R.X →₀ ℕ) (Nel : ℕ) (G : Gen N B D Nel C E) (a : closedForms R.X)
    (κ₀ : Type) [Fintype κ₀] (e : κ₀ → M.Space) (u : R.X → M.Space) (m : M.Space →L[ℂ] M.Space),
    Orthonormal ℂ e → (∀ g, (∀ i, ⟪e i, g⟫_ℂ = 0) → g ∈ (M.U a)ᗮ) → StronglyMeasurable u →
    (∀ᵐ y ∂M.ν, ∀ i, ⟪u y, e i⟫_ℂ = e i y) → (∀ y, N.toFockNet.Vec Cu (N.cell y) 1 (u y)) →
    IsMult (fun y => (f y : ℂ)) m → ∀ (x : N.Λ) (t t' : ι → ℝ), (∀ i, |t i| ≤ 1) → (∀ i, |t' i| ≤ 1) →
      ‖M.P W a D Nel * Phi W e m * M.P W a D Nel * (M.P W a D Nel * dens G a x t t' * M.P W a D Nel) -
        M.P W a D Nel * dens G a x t t' * M.P W a D Nel * (M.P W a D Nel * Phi W e m * M.P W a D Nel)‖ ≤
          q * (1 / M.L ^ 3) := by
  obtain ⟨C₂, hC₂, H₂⟩ := dens_local κ C
  obtain ⟨C₁, H₁⟩ := piece_local κ Cu
  obtain ⟨C₄, hC₄, H₄⟩ := exists_dens κ C₂ (E C₁) 1
  obtain ⟨Cl, hCl, Hl⟩ := fun_lip R A hf
  have : Nonempty R.X := ConnectedSpace.toNonempty
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn (hf.continuous.continuousOn (s := univ))
  refine ⟨2 * C₄ 2 * Cl, by have := hC₄ 2; positivity, ?_⟩
  intro F _ _ _ M W N ι _ B D Nel G a κ₀ _ e u m he hspan hu hue hvec hm x t t' ht ht'
  have hL := M.L_pos
  set P := M.P W a D Nel with hP
  have hPs : IsStarProjection P := P_proj M.toLineData W a D Nel
  have hPP : P * P = P := hPs.isIdempotentElem.eq
  set c₀ : ℝ := f (N.pt x) with hc₀
  set h : R.X → ℝ := fun y => f y - c₀ with hh
  have hhm : Measurable h := hf.continuous.measurable.sub_const _
  have hhb : ∀ y, |h y| ≤ b + b := fun y => by
    have e1 := hb y (mem_univ _)
    have e2 := hb (N.pt x) (mem_univ _)
    rw [Real.norm_eq_abs] at e1 e2
    exact (abs_sub _ _).trans (add_le_add e1 e2)
  let mh : M.Space →L[ℂ] M.Space := m - (c₀ : ℂ) • ContinuousLinearMap.id ℂ _
  have hmh : IsMult (fun y => (h y : ℂ)) mh := fun g => by
    have e0 : mh g = m g - (c₀ : ℂ) • g := rfl
    rw [e0]
    filter_upwards [hm g, Lp.coeFn_sub (m g) ((c₀ : ℂ) • g), Lp.coeFn_smul (c₀ : ℂ) g] with y e1 e2 e3
    rw [e2, Pi.sub_apply, e1, e3, Pi.smul_apply, smul_eq_mul, hh]
    push_cast; ring
  -- the local parts
  let Q : N.Λ → F →L[ℂ] F := fun w => piece N u h w
  have hQ : ∀ w, N.Local C₁ w (Cl / M.L * (1 + N.d x w) ^ 1) (Q w) := fun w => by
    have hd := N.d_nonneg x w
    refine H₁ R A F M W N u h w _ hu hhm hvec (by positivity) fun y hy => ?_
    refine (Hl M y (N.pt x)).trans ?_
    have e1 : M.dist.r y (N.pt x) ≤ 1 + N.d x w := by
      have e2 := M.dist.tri (N.pt x) (N.pt w) y
      have e3 := N.near y
      rw [hy] at e3
      rw [M.dist.symm, N.d_eq]
      linarith
    calc Cl * M.dist.r y (N.pt x) / M.L ≤ Cl * (1 + N.d x w) / M.L := by gcongr
      _ = _ := by ring
  have hneu : ∀ w, N.IsNeutral (Q w) := fun w => N.neutral_of_local (hQ w)
  have hev : ∀ w, N.Local (E C₁) w (Cl / M.L * (1 + N.d x w) ^ 1) (G.even a (Q w)) := fun w =>
    G.even_loc a w C₁ _ _ (by have := N.d_nonneg x w; positivity) (hQ w)
  have h1 : (∑ w, G.even a (Q w)) * P = P * ∑ w, G.even a (Q w) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => (G.even_comm a _ (hneu w)).1
  have h2 : P * (∑ w, G.even a (Q w)) * P = P * (∑ w, Q w) * P := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => (G.even_comm a _ (hneu w)).2
  -- the charge on the ground space
  have hcharge : P * Phi W e m * P = P * (∑ w, Q w) * P + ((c₀ * Nel : ℝ) : ℂ) • P := by
    refine ContinuousLinearMap.ext fun ψ => ext_inner_left ℂ fun φ => ?_
    have hx : P (P φ) = P φ := Transport.proj_proj hPs φ
    have hy : P (P ψ) = P ψ := Transport.proj_proj hPs ψ
    have hs : ∀ u v, ⟪u, P v⟫_ℂ = ⟪P u, v⟫_ℂ := fun u v => (hPs.isSelfAdjoint.isSymmetric u v).symm
    have hkx : Kill W e (P φ) := ground_kill hspan hx
    have hky : Kill W e (P ψ) := ground_kill hspan hy
    have e1 := sum_piece N he hu (fun y => (hvec y).1) hue hhm hhb hmh hkx hky
    have e2 : Phi W e mh (P ψ) = Phi W e m (P ψ) - (c₀ : ℂ) • ((Nel : ℂ) • P ψ) := by
      rw [← Transfer.num_of_kill he (G.mem a ψ) hky, Transfer.num_apply, Phi_apply, Phi_apply,
        Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e3 : mh (e i) = m (e i) - (c₀ : ℂ) • e i := rfl
      rw [e3, FockAlg.cr_sub, Transfer.crW_smul, sub_apply, smul_apply]
    rw [e2, inner_sub_right, inner_smul_right, inner_smul_right] at e1
    simp only [mul_apply_eq_comp, add_apply, smul_apply, inner_add_right, inner_smul_right]
    rw [hs, hs, e1]
    have e4 : ⟪φ, P ψ⟫_ℂ = ⟪P φ, P ψ⟫_ℂ := by rw [← hs, hy]
    rw [e4]
    push_cast; ring
  rw [hcharge, comm_compress hPP h1 h2]
  have hS := H₂ R A F M W N ι B D Nel E G a x t t' ht ht'
  have h3 := H₄ F N.toNet x (1 / M.L ^ 2) (Cl / M.L) (dens G a x t t') (fun w => G.even a (Q w))
    (by positivity) (by positivity) hS hev
  have h4 : (∑ w, G.even a (Q w)) * dens G a x t t' - dens G a x t t' * ∑ w, G.even a (Q w) =
      -∑ w, (dens G a x t t' * G.even a (Q w) - G.even a (Q w) * dens G a x t t') := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, neg_sub]
  rw [h4]
  refine (norm_compress_le a _).trans ?_
  rw [norm_neg]
  refine (h3.norm_le (by positivity)).trans_eq ?_
  field_simp

/-- Multiples of exact forms. -/
theorem isDiff_smul {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {c : closedForms X} {f : X → ℝ}
    (h : IsDiff c f) (s : ℝ) : IsDiff (s • c) fun x => s * f x := by
  have h1 := isDiff_sum (ι := Unit) (fun _ => h) fun _ => s
  simpa using h1

theorem exact_bound (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ) (hr : RankStatement R A k)
    (c c' : closedForms R.X) (f f' : R.X → ℝ) (hf : IsDiff c f) (hf' : IsDiff c' f') {ε : ℝ} (hε : 0 < ε) :
    Eventually R A k fun M N F _ _ _ W a D => ‖M.chernAt W N a D c c'‖ ≤ ε := by
  obtain ⟨κ, L₀, C, E, hκ, hL₀, H⟩ := exists_gen F2 R A k (ι := Bool) (fun i => if i then c else c')
  obtain ⟨L₁, hL₁⟩ := hr
  obtain ⟨Cu, L₂, hL₂, Hu⟩ := exists_eval F2 R A
  obtain ⟨q, hq, Hq⟩ := exists_charge_comm R A κ C Cu E hf.1
  obtain ⟨q', hq', Hq'⟩ := exists_charge_comm R A κ C Cu E hf'.1
  have : Nonempty R.X := ConnectedSpace.toNonempty
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn (hf.1.continuous.continuousOn (s := univ))
  obtain ⟨b', hb'⟩ := isCompact_univ.exists_bound_of_continuousOn (hf'.1.continuous.continuousOn (s := univ))
  have hpi := Real.pi_pos
  set d : ℕ := 3 ^ R.g with hd
  have hd0 : 0 < d := by positivity
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  set γ : ℝ := ε / (2 * Real.pi * d) with hγ
  have hγ0 : 0 < γ := by positivity
  set η : ℝ := min 1 (γ ^ 3 / (4 * (d : ℝ) ^ 3)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hηγ : 2 * (d : ℝ) ^ 3 * η ^ 2 < γ ^ 3 := by
    have e1 : η ^ 2 ≤ η := by rw [pow_two]; exact mul_le_of_le_one_left hη0.le (min_le_left _ _)
    have e2 : 4 * (d : ℝ) ^ 3 * η ≤ γ ^ 3 := by
      have := min_le_right 1 (γ ^ 3 / (4 * (d : ℝ) ^ 3))
      rw [← hη, le_div_iff₀ (by positivity)] at this
      linarith
    have e3 : 2 * (d : ℝ) ^ 3 * η ^ 2 ≤ 2 * (d : ℝ) ^ 3 * η := by gcongr
    have : 0 < γ ^ 3 := by positivity
    linarith
  refine ⟨max (max L₀ L₁) (max L₂ (κ * (q + q') / η)), ?_⟩
  intro M hM Nel hfill F _ _ _ W a D hD
  have hM0 : L₀ ≤ M.L := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM1 : L₁ ≤ M.L := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hM2 : L₂ ≤ M.L := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hM3 : κ * (q + q') / η ≤ M.L := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  have hL := M.L_pos
  obtain ⟨N, HN⟩ := H M hM0 F W
  obtain ⟨G⟩ := HN D Nel hD
  obtain ⟨κ₀, _, e, u, he, hspan, hu, hue, hvec⟩ := Hu M hM2 a
  set T : Bool → ℝ := Pi.single true 1 with hT
  set T' : Bool → ℝ := Pi.single false 1 with hT'
  have hT1 : ∀ i, |T i| ≤ 1 := single_le _
  have hT1' : ∀ i, |T' i| ≤ 1 := single_le _
  have hc : form (fun i : Bool => if i then c else c') T = c := by rw [hT, form_single]; rfl
  have hc' : form (fun i : Bool => if i then c else c') T' = c' := by rw [hT', form_single]; rfl
  set P := M.P W a D Nel with hP
  have hPs : IsStarProjection P := P_proj M.toLineData W a D Nel
  have hPP : P * P = P := hPs.isIdempotentElem.eq
  -- the charges
  obtain ⟨m, hm⟩ := exists_isMult (ν := M.ν) (m := fun y => (f y : ℂ))
    (measurable_ofReal.comp hf.1.continuous.measurable) (B := b) (fun y => by
      rw [norm_real]; exact hb y (mem_univ _))
  obtain ⟨m', hm'⟩ := exists_isMult (ν := M.ν) (m := fun y => (f' y : ℂ))
    (measurable_ofReal.comp hf'.1.continuous.measurable) (B := b') (fun y => by
      rw [norm_real]; exact hb' y (mem_univ _))
  obtain ⟨V, hV, hV0, hVn, hVd⟩ := exists_phases M.toLineData hf.1.continuous.measurable
    (fun y => hb y (mem_univ _)) hm
  obtain ⟨V', hV', hV0', hVn', hVd'⟩ := exists_phases M.toLineData hf'.1.continuous.measurable
    (fun y => hb' y (mem_univ _)) hm'
  choose Γ hΓ using fun s => W.exists_lift (V s)
  choose Γ' hΓ' using fun s => W.exists_lift (V' s)
  have hrefl : W.IsLift (LinearIsometryEquiv.refl ℂ M.Space) (LinearIsometryEquiv.refl ℂ F) :=
    ⟨rfl, fun _ _ => rfl⟩
  have hinv : ∀ {V : ℝ → M.Space ≃ₗᵢ[ℂ] M.Space} {Γ : ℝ → F ≃ₗᵢ[ℂ] F}, (∀ s, W.IsLift (V s) (Γ s)) →
      (∀ s u, V s (V (-s) u) = u) → ∀ s ψ, Γ s (Γ (-s) ψ) = ψ := fun {V Γ} h1 h2 s ψ => by
    have e1 := FockRep.IsLift.trans W (h1 (-s)) (h1 s)
    have e2 : (V (-s)).trans (V s) = LinearIsometryEquiv.refl ℂ M.Space :=
      LinearIsometryEquiv.ext fun u => h2 s u
    rw [e2] at e1
    exact congrArg (fun Z : F ≃ₗᵢ[ℂ] F => Z ψ) (FockRep.IsLift.unique W e1 hrefl)
  have hcomm : ∀ s t ψ, Γ s (Γ' t ψ) = Γ' t (Γ s ψ) := fun s t ψ => by
    have e1 := FockRep.IsLift.trans W (hΓ' t) (hΓ s)
    have e2 := FockRep.IsLift.trans W (hΓ s) (hΓ' t)
    have e3 : (V' t).trans (V s) = (V s).trans (V' t) := LinearIsometryEquiv.ext fun u => by
      change V s (V' t u) = V' t (V s u)
      refine Lp.ext ?_
      filter_upwards [hV s (V' t u), hV' t u, hV' t (V s u), hV s u] with y h1 h2 h3 h4
      rw [h1, h2, h3, h4]; ring
    rw [e3] at e1
    exact congrArg (fun Z : F ≃ₗᵢ[ℂ] F => Z ψ) (FockRep.IsLift.unique W e1 e2)
  have hkill : ∀ {ψ}, P ψ = ψ → Kill W e ψ := fun hψ => ground_kill hspan hψ
  have hsec : ∀ {ψ}, P ψ = ψ → ψ ∈ W.sector Nel := fun {ψ} hψ => hψ ▸ G.mem a ψ
  have hPhi : ∀ (m : M.Space → M.Space) ψ, Phi W e (fun u => (2 * Real.pi * I : ℂ) • m u) ψ =
      (2 * Real.pi * I : ℂ) • Phi W e m ψ := fun m ψ => by
    rw [Phi_apply, Phi_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Transfer.crW_smul, smul_apply]
  have hder : ∀ {ψ}, P ψ = ψ → Γ 0 ψ = ψ ∧
      HasDerivAt (fun s => Γ s ψ) ((2 * Real.pi * I : ℂ) • Phi W e m ψ) 0 := fun {ψ} hψ => by
    have e1 := lift_deriv (W := W) he hΓ hV0 hVd Nel ψ (hsec hψ) (hkill hψ)
    rwa [hPhi] at e1
  have hder' : ∀ {ψ}, P ψ = ψ → Γ' 0 ψ = ψ ∧
      HasDerivAt (fun s => Γ' s ψ) ((2 * Real.pi * I : ℂ) • Phi W e m' ψ) 0 := fun {ψ} hψ => by
    have e1 := lift_deriv (W := W) he hΓ' hV0' hVd' Nel ψ (hsec hψ) (hkill hψ)
    rwa [hPhi] at e1
  -- the generators on the ground space
  have hgen : ∀ (Z v : F) (K : F), I • K = (2 * Real.pi * I : ℂ) • v - P ((2 * Real.pi * I : ℂ) • v) →
      K = ((2 * Real.pi : ℝ) : ℂ) • (v - P v) := fun _ v K h => by
    have e1 : I • K = I • (((2 * Real.pi : ℝ) : ℂ) • (v - P v)) := by
      rw [h, map_smul, ← smul_sub, smul_smul]
      congr 1
      push_cast; ring
    exact smul_right_injective F I_ne_zero e1
  have hK : ∀ ψ, P ψ = ψ → (∑ x, G.K a x T) ψ =
      ((2 * Real.pi : ℝ) : ℂ) • (Phi W e m ψ - P (Phi W e m ψ)) := fun ψ hψ => by
    refine hgen ψ _ _ (gen_apply G a T (fun s φ => ?_) hψ (hder hψ).1 (hder hψ).2)
    rw [hc]
    exact G.gaugeP a (s • c) _ (V s) (Γ s) (isDiff_smul hf s) (hV s) (hΓ s) φ
  have hK' : ∀ ψ, P ψ = ψ → (∑ x, G.K a x T') ψ =
      ((2 * Real.pi : ℝ) : ℂ) • (Phi W e m' ψ - P (Phi W e m' ψ)) := fun ψ hψ => by
    refine hgen ψ _ _ (gen_apply G a T' (fun s φ => ?_) hψ (hder' hψ).1 (hder' hψ).2)
    rw [hc']
    exact G.gaugeP a (s • c') _ (V' s) (Γ' s) (isDiff_smul hf' s) (hV' s) (hΓ' s) φ
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hswap : ∀ φ ψ, P φ = φ → P ψ = ψ → ⟪Phi W e m φ, Phi W e m' ψ⟫_ℂ =
      ⟪Phi W e m' φ, Phi W e m ψ⟫_ℂ := fun φ ψ hφ hψ => by
    have e1 := inner_comm hcomm (hinv hΓ hVn) (hinv hΓ' hVn') (φ := φ) (ψ := ψ) (fun χ hχ => by
      rcases hχ with rfl | hχ
      · exact ⟨(hder hφ).1, (hder' hφ).1⟩
      · rw [mem_singleton_iff.1 hχ]; exact ⟨(hder hψ).1, (hder' hψ).1⟩)
      (hder hφ).2 (hder' hφ).2 (hder hψ).2 (hder' hψ).2
    simp only [inner_smul_left, inner_smul_right] at e1
    exact mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 h2pi) (mul_left_cancel₀ h2pi e1)
  have hsa : IsSelfAdjoint (∑ x, G.K a x T) := isSelfAdjoint_sum _ fun x _ => G.sa a x T
  have hsa' : IsSelfAdjoint (∑ x, G.K a x T') := isSelfAdjoint_sum _ fun x _ => G.sa a x T'
  have hsymm := fun φ ψ (hφ : P φ = φ) (hψ : P ψ = ψ) => Phi_symm he hm (hkill hφ) (hkill hψ)
  have hsymm' := fun φ ψ (hφ : P φ = φ) (hψ : P ψ = ψ) => Phi_symm he hm' (hkill hφ) (hkill hψ)
  have hid := comm_identity hPs hsa hsa' hK hK' hswap hsymm hsymm'
  set S := P * Phi W e m * P with hS
  set S' := P * Phi W e m' * P with hS'
  -- the compressions are self-adjoint
  have hcsa : ∀ Φ : F →L[ℂ] F, (∀ φ ψ, P φ = φ → P ψ = ψ → ⟪φ, Φ ψ⟫_ℂ = ⟪Φ φ, ψ⟫_ℂ) →
      IsSelfAdjoint (P * Φ * P) := fun Φ hΦ => by
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun φ ψ => ?_
    have hs : ∀ u v, ⟪u, P v⟫_ℂ = ⟪P u, v⟫_ℂ := fun u v => (hPs.isSelfAdjoint.isSymmetric u v).symm
    change ⟪P (Φ (P φ)), ψ⟫_ℂ = ⟪φ, P (Φ (P ψ))⟫_ℂ
    rw [hs, ← hs, hΦ _ _ (Transport.proj_proj hPs φ) (Transport.proj_proj hPs ψ)]
  have hSP : S * P = S := by rw [hS, mul_assoc, hPP]
  have hSP' : S' * P = S' := by rw [hS', mul_assoc, hPP]
  have hPS : P * S = S := by rw [hS, ← mul_assoc, ← mul_assoc, hPP]
  have hPS' : P * S' = S' := by rw [hS', ← mul_assoc, ← mul_assoc, hPP]
  -- the commutator in terms of the densities
  set Y : N.Λ → F →L[ℂ] F := fun x => P * dens G a x T T' * P with hY
  have hsum : ∑ x, Y x = (-((2 * Real.pi) ^ 2 : ℝ) : ℂ) • (S * S' - S' * S) := by
    rw [← hid, ← sum_dens, Finset.mul_sum, Finset.sum_mul]
  have hc2 : (-((2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [neg_ne_zero, ofReal_ne_zero]; positivity
  set z : ℂ := I * (-((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ with hz
  have hzc : z * (-((2 * Real.pi) ^ 2 : ℝ) : ℂ) = I := by
    rw [hz, mul_assoc, inv_mul_cancel₀ hc2, mul_one]
  have hZ : I • (S * S' - S' * S) = z • ∑ x, Y x := by
    rw [hsum, smul_smul, hzc]
  have hz1 : ‖z‖ ≤ 1 := by
    rw [hz, norm_mul, norm_I, one_mul, norm_inv, norm_neg, norm_real, Real.norm_of_nonneg (by positivity)]
    refine inv_le_one_of_one_le₀ ?_
    nlinarith [Real.pi_gt_three]
  have hsmall : ∀ (S₀ : F →L[ℂ] F) (q₀ : ℝ), 0 ≤ q₀ → q₀ ≤ q + q' →
      (∀ x, ‖S₀ * Y x - Y x * S₀‖ ≤ q₀ * (1 / M.L ^ 3)) →
        ‖I • (S * S' - S' * S) * S₀ - S₀ * (I • (S * S' - S' * S))‖ ≤ η := fun S₀ q₀ hq0 hqq h => by
    rw [hZ, smul_sum_comm, norm_smul, norm_neg]
    refine (mul_le_of_le_one_left (norm_nonneg _) hz1).trans ((norm_cells_le N h (by positivity)).trans ?_)
    calc κ * M.L ^ 2 * (q₀ * (1 / M.L ^ 3)) = κ * q₀ / M.L := by field_simp
      _ ≤ κ * (q + q') / M.L := by gcongr
      _ ≤ η := by
          rw [div_le_iff₀ hη0] at hM3
          rw [div_le_iff₀ hL, mul_comm η]
          exact hM3
  -- the finite-dimensional estimate
  have hG : Module.finrank ℂ (M.ground W a D Nel) = d := hL₁ M hM1 Nel hfill F W a D hD
  have hfin : FiniteDimensional ℂ (M.ground W a D Nel) := Module.finite_of_finrank_pos (by omega)
  have hcl : (M.ground W a D Nel).topologicalClosure = M.ground W a D Nel :=
    (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq
  have hfin' : FiniteDimensional ℂ (M.ground W a D Nel).topologicalClosure := by rw [hcl]; exact hfin
  have hG' : Module.finrank ℂ (M.ground W a D Nel).topologicalClosure = d := by rw [hcl]; exact hG
  have hfinal := small_comm hG' (hcsa _ hsymm) (hcsa _ hsymm') hSP hSP' hPS hPS' hγ0 hηγ
    (hsmall S q hq (by linarith) fun x => Hq F M W N Bool _ D Nel G a κ₀ e u m he hspan hu hue
      (fun y => hvec F W κ N y) hm x T T' hT1 hT1')
    (hsmall S' q' hq' (by linarith) fun x => Hq' F M W N Bool _ D Nel G a κ₀ e u m' he hspan hu hue
      (fun y => hvec F W κ N y) hm' x T T' hT1 hT1')
  have hchern : M.chernAt W Nel a D c c' = (-(2 * Real.pi : ℝ) : ℂ) • I • (S * S' - S' * S) := by
    have e1 := G.chern a T T'
    rw [hc, hc', ← hP, hid] at e1
    rw [e1, smul_smul, smul_smul]
    congr 1
    have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
    push_cast
    field_simp
  rw [hchern, norm_smul, norm_neg, norm_real, Real.norm_of_nonneg (by positivity)]
  calc 2 * Real.pi * ‖I • (S * S' - S' * S)‖ ≤ 2 * Real.pi * (d * γ) := by gcongr
    _ = ε := by rw [hγ]; field_simp

end FluxCurv

/-- The curvature is bounded. -/
theorem chernAt_bounded (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ) (b b' : closedForms R.X) :
    ∃ C : ℝ, Eventually R A k fun M N F _ _ _ W a D => ‖M.chernAt W N a D b b'‖ ≤ C := by
  exact FluxCurv.bounded F2 R A k b b'

/-- **The curvature depends only on the two-form**, up to `1 / L`. -/
theorem wedge_small (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k q : ℕ)
    (b b' : Fin q → closedForms R.X) (h : ∀ x, ∑ j, wedge R.h (b j) (b' j) x = 0) :
    ∃ C : ℝ, Eventually R A k fun M N F _ _ _ W a D => ‖∑ j, M.chernAt W N a D (b j) (b' j)‖ ≤ C / M.L := by
  exact FluxCurv.wedge_bound F2 R A k q b b' h

/-- **Two exact forms**: the curvature tends to zero. -/
theorem exact_small (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ) (hr : RankStatement R A k)
    (c c' : closedForms R.X) (f f' : R.X → ℝ) (hf : IsDiff c f) (hf' : IsDiff c' f') {ε : ℝ} (hε : 0 < ε) :
    Eventually R A k fun M N F _ _ _ W a D => ‖M.chernAt W N a D c c'‖ ≤ ε := by
  exact FluxCurv.exact_bound F2 R A k hr c c' f f' hf hf' hε

/-- **Traces are constant in the flux**, up to rapidly small errors: the trace of the curvature, and of the
product of two curvatures, for changes `∑ s l e l` of the flux in the period coordinates. -/
theorem trace_const (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ) (hr : RankStatement R A k)
    (b₁ b₂ b₃ b₄ : closedForms R.X) (m : ℕ) : ∃ C : ℝ, Eventually R A k fun M N F _ _ _ W a D =>
      ∀ s : Fin R.g ⊕ Fin R.g → ℝ, (∀ l, |s l| ≤ 1) →
        ‖M.tr W (a + ∑ l, s l • R.basis.e l) D N
            (M.chernAt W N (a + ∑ l, s l • R.basis.e l) D b₁ b₂) -
          M.tr W a D N (M.chernAt W N a D b₁ b₂)‖ ≤ C / M.L ^ m ∧
        ‖M.tr W (a + ∑ l, s l • R.basis.e l) D N
            (M.chernAt W N (a + ∑ l, s l • R.basis.e l) D b₁ b₂ *
              M.chernAt W N (a + ∑ l, s l • R.basis.e l) D b₃ b₄) -
          M.tr W a D N (M.chernAt W N a D b₁ b₂ * M.chernAt W N a D b₃ b₄)‖ ≤ C / M.L ^ m := by
  exact FluxCurv.trace_bound F2 R A k hr b₁ b₂ b₃ b₄ m

end LaughlinBerry
