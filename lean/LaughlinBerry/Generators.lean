-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.LocalHam
public import LaughlinBerry.Filter
public import LaughlinBerry.Transport
public import LaughlinBerry.GapSmooth

@[expose] public section

/-!
# Local generators of the transport of ground states

The time average with the weight `W` of the derivative of the Hamiltonian generates the transport of the
ground spaces. It is a sum of local terms `K x` with the same strengths as the derivatives of the terms of
the Hamiltonian (Lemma 7.1 for the fluxes).
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

variable {R : RefSurface} {A : ℝ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

namespace Generators

/-! ### Operators that keep a closed subspace -/

section Keeps

variable {S : Submodule ℂ F}

theorem keeps_zero : Keeps S (0 : F →L[ℂ] F) := fun ψ _ => by
  rw [map_zero]
  exact ⟨S.zero_mem, S.zero_mem⟩

theorem keeps_add {T T' : F →L[ℂ] F} (h : Keeps S T) (h' : Keeps S T') : Keeps S (T + T') :=
  fun ψ hψ => by
    rw [map_add]
    exact ⟨S.add_mem (h ψ hψ).1 (h' ψ hψ).1, S.add_mem (h ψ hψ).2 (h' ψ hψ).2⟩

theorem keeps_smul {T : F →L[ℂ] F} (c : ℂ) (h : Keeps S T) : Keeps S (c • T) := fun ψ hψ => by
  rw [map_smulₛₗ]
  exact ⟨S.smul_mem _ (h ψ hψ).1, S.smul_mem _ (h ψ hψ).2⟩

theorem keeps_sum {ι : Type} (s : Finset ι) {T : ι → F →L[ℂ] F} (h : ∀ i, Keeps S (T i)) :
    Keeps S (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact keeps_zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact keeps_add (h i) ih

theorem isClosed_keeps (hS : IsClosed (S : Set F)) : IsClosed {T : F →L[ℂ] F | Keeps S T} := by
  simp only [Keeps, Set.ofPred_forall]
  refine isClosed_iInter fun ψ => isClosed_iInter fun _ => ?_
  have h1 : Continuous fun T : F →L[ℂ] F => T ψ := (ContinuousLinearMap.apply ℂ F ψ).continuous
  have h2 : Continuous fun T : F →L[ℂ] F => ContinuousLinearMap.adjoint T ψ :=
    h1.comp ContinuousLinearMap.adjoint.continuous
  exact (hS.preimage h1).inter (hS.preimage h2)

end Keeps

/-! ### The time average as a linear map -/

theorem timeAvg_add {H : F →L[ℂ] F} (hH : IsSelfAdjoint H) {w : ℝ → ℂ} (hw : Integrable w)
    (T T' : F →L[ℂ] F) : timeAvg w H (T + T') = timeAvg w H T + timeAvg w H T' := by
  rw [timeAvg, timeAvg, timeAvg, ← integral_add (TimeFilter.integrable_evolve hH T hw)
    (TimeFilter.integrable_evolve hH T' hw)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [evolve, mul_add, add_mul, smul_add]

theorem timeAvg_smul (H : F →L[ℂ] F) (w : ℝ → ℂ) (c : ℂ) (T : F →L[ℂ] F) :
    timeAvg w H (c • T) = c • timeAvg w H T := by
  rw [timeAvg, timeAvg, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [evolve, mul_smul_comm, smul_mul_assoc]
  exact smul_comm _ _ _

theorem norm_timeAvg_le {H : F →L[ℂ] F} (hH : IsSelfAdjoint H) {w : ℝ → ℂ} (hw : Integrable w)
    (T : F →L[ℂ] F) : ‖timeAvg w H T‖ ≤ (∫ t, ‖w t‖) * ‖T‖ := by
  rw [timeAvg, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hw.norm.mul_const _) (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_smul, TimeFilter.norm_evolve hH]

/-- The time average as a bounded linear map. -/
def avg (w : ℝ → ℂ) (H : F →L[ℂ] F) (hH : IsSelfAdjoint H) (hw : Integrable w) :
    (F →L[ℂ] F) →L[ℂ] (F →L[ℂ] F) :=
  LinearMap.mkContinuous
    { toFun := timeAvg w H
      map_add' := timeAvg_add hH hw
      map_smul' := timeAvg_smul H w } (∫ t, ‖w t‖) (norm_timeAvg_le hH hw)

theorem avg_apply (w : ℝ → ℂ) (H : F →L[ℂ] F) (hH : IsSelfAdjoint H) (hw : Integrable w)
    (T : F →L[ℂ] F) : avg w H hH hw T = timeAvg w H T := rfl

/-- The time average is covariant: if `G` intertwines the Hamiltonians and the operators, it intertwines
the averages. -/
theorem timeAvg_intertwine {H H' T T' G : F →L[ℂ] F} (hH : IsSelfAdjoint H) (hH' : IsSelfAdjoint H')
    {w : ℝ → ℂ} (hw : Integrable w) (h1 : H' * G = G * H) (h2 : T' * G = G * T) :
    timeAvg w H' T' * G = G * timeAvg w H T := by
  rw [timeAvg, timeAvg, ← integral_mul_const_of_integrable (TimeFilter.integrable_evolve hH' T' hw),
    ← integral_const_mul_of_integrable (TimeFilter.integrable_evolve hH T hw)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change (w t • evolve H' T' t) * G = G * (w t • evolve H T t)
  rw [smul_mul_assoc, mul_smul_comm, evolve, evolve, mul_assoc, Spectral.exp_smul_intertwine h1,
    ← mul_assoc, mul_assoc _ T' G, h2, ← mul_assoc, Spectral.exp_smul_intertwine h1]
  simp only [mul_assoc]

/-! ### Constants -/

theorem local_mono {κ : ℝ} {N : Net κ F} {C C' : ℕ → ℝ} {x : N.Λ} {b b' : ℝ} {T : F →L[ℂ] F}
    (h : N.Local C x b T) (hb : 0 ≤ b) (hC : ∀ m, C m ≤ C' m) (hC' : ∀ m, 0 ≤ C' m) (hbb : b ≤ b') :
    N.Local C' x b' T :=
  h.weaken fun m => (mul_le_mul_of_nonneg_right (hC m) hb).trans
    (mul_le_mul_of_nonneg_left hbb (hC' m))

/-- **Remote changes of a time average.** If the terms at `y` change by rapidly small amounts in the
distance `r / 2`, for all `y` at distance at most `r / 2` from `x`, then the average at `x` changes by a
rapidly small amount in the distance `r`. -/
theorem exists_remote (κ : ℝ) (C M : ℕ → ℝ) (m : ℕ) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (F : Type)
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (N : Net κ F)
    (h h' : N.Λ → F →L[ℂ] F) (w : ℝ → ℂ) (x : N.Λ) (T T' : F →L[ℂ] F) (r : ℝ), Moments M w →
    (∀ y, IsSelfAdjoint (h y)) → (∀ y, N.Local C y 1 (h y)) →
    (∀ y, IsSelfAdjoint (h' y)) → (∀ y, N.Local C y 1 (h' y)) →
    N.Local C x 1 T → N.Local C x 1 T' → 0 ≤ r →
    (∀ y, N.d x y ≤ r / 2 → ∀ j : ℕ, ‖h y - h' y‖ ≤ C j / (1 + r / 2) ^ j) →
    (∀ j : ℕ, ‖T - T'‖ ≤ C j / (1 + r) ^ j) →
      ‖timeAvg w (∑ y, h y) T - timeAvg w (∑ y, h' y) T'‖ ≤ C₁ / (1 + r) ^ m := by
  obtain ⟨C₂, hC₂⟩ := Net.filter_compare κ C C M m
  refine ⟨|C₂| * (|C (m + 2)| + 1) * 2 ^ m, by positivity, ?_⟩
  intro F _ _ _ N h h' w x T T' r hw hsa hloc hsa' hloc' hT hT' hr hh hTT
  have hr2 : 0 < 1 + r / 2 := by linarith
  have h1 := hC₂ F N h h' w x T T' (r / 2) (|C (m + 2)| / (1 + r / 2) ^ (m + 2)) hw.2 hw.1 hsa hloc
    hsa' hloc' hT hT' (by linarith) (by positivity)
    (fun y hy => (hh y hy (m + 2)).trans
      (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)))
    ((hTT (m + 2)).trans (div_le_div₀ (abs_nonneg _) (le_abs_self _) (by positivity)
      (pow_le_pow_left₀ hr2.le (by linarith) _)))
  have h2 : (1 + r / 2) ^ 2 * (|C (m + 2)| / (1 + r / 2) ^ (m + 2)) + 1 / (1 + r / 2) ^ m =
      (|C (m + 2)| + 1) * (1 / (1 + r / 2) ^ m) := by
    rw [pow_add]
    field_simp
  have h3 : 1 / (1 + r / 2) ^ m ≤ 2 ^ m / (1 + r) ^ m :=
    Net.one_div_pow_le hr2 (by linarith) (by linarith) m
  rw [h2] at h1
  calc _ ≤ _ := h1
    _ ≤ |C₂| * ((|C (m + 2)| + 1) * (2 ^ m / (1 + r) ^ m)) :=
        mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
          (abs_nonneg _)
    _ = _ := by ring

end Generators

/-- The operator is neutral for all particle numbers. -/
def SurfNet.IsNeutral {M : MagLine R A} {W : FockRep M.Space F} {κ : ℝ} (_ : SurfNet M W κ)
    (T : F →L[ℂ] F) : Prop := ∀ Nel, Keeps (W.sector Nel) T

/-- Local operators are neutral. -/
theorem SurfNet.neutral_of_local {M : MagLine R A} {W : FockRep M.Space F} {κ : ℝ} (N : SurfNet M W κ)
    {C : ℕ → ℝ} {x : N.Λ} {s : ℝ} {T : F →L[ℂ] F} (h : N.Local C x s T) : N.IsNeutral T := by
  intro Nel
  obtain ⟨t, h1, -, h3⟩ := h
  have h4 : ∀ r, Keeps (W.sector Nel) (t r) := fun r => by
    have h5 : t r ∈ (N.A (N.ball x r) : Set (F →L[ℂ] F)) := h1 r
    rw [N.A_eq] at h5
    exact h5.1 Nel
  exact (Generators.isClosed_keeps (Submodule.isClosed_topologicalClosure _)).mem_of_tendsto h3
    (Filter.Eventually.of_forall fun s => Generators.keeps_sum s h4)

/-- Local generators for the transport of the ground spaces in the directions `b` of the flux. The map `E`
gives the constants of an average in terms of those of the operator. -/
structure LocalGen {M : MagLine R A} {W : FockRep M.Space F} {κ : ℝ} (N : SurfNet M W κ) (k : ℕ) {n : ℕ}
    (b : Fin n → closedForms R.X) (C : ℕ → ℝ) (E : (ℕ → ℝ) → ℕ → ℝ) where
  K : closedForms R.X → (Fin k → R.X) → N.Λ → (Fin n → ℝ) →L[ℝ] F →L[ℂ] F
  sa : ∀ a z x t, IsSelfAdjoint (K a z x t)
  loc : ∀ a z x t, (∀ i, |t i| ≤ 1) → N.Local C x (1 / M.L) (K a z x t)
  loc' : ∀ a z x t, (∀ i, |t i| ≤ 1) → M.formFun (∑ i, t i • b i) (N.pt x) = 0 →
    N.Local C x (1 / M.L ^ 2) (K a z x t)
  remote : ∀ a z x (s : Fin n → ℝ) (r : ℝ), (∀ i, |s i| ≤ 1) → 0 ≤ r →
    (∀ y, M.dist.r (N.pt x) y < r → M.formFun (∑ i, s i • b i) y = 0) → ∀ m : ℕ,
      (∀ t : Fin n → ℝ, (∀ i, |t i| ≤ 1) →
        ‖K (a + ∑ i, s i • b i) z x t - K a z x t‖ ≤ C m / (1 + r) ^ m) ∧
      N.Local C x (C m / (1 + r) ^ m) (K a z x s)
  gauge : ∀ a c (f : R.X → ℝ) (V : M.Space ≃ₗᵢ[ℂ] M.Space) (Γ : F ≃ₗᵢ[ℂ] F), IsDiff c f →
    M.IsMul (fun x => exp (2 * Real.pi * I * f x)) V → W.IsLift V Γ → ∀ z x t ψ,
      K (a + c) z x t (Γ ψ) = Γ (K a z x t ψ)
  /-- the generators move the ground projections -/
  flow : ∀ a z Nel, HasFDerivAt (fun t : Fin n → ℝ => M.P W (a + ∑ i, t i • b i) (divisor z) Nel)
    (∑ x, (((ContinuousLinearMap.mul ℂ (F →L[ℂ] F)).flip (M.P W a (divisor z) Nel) -
      ContinuousLinearMap.mul ℂ (F →L[ℂ] F) (M.P W a (divisor z) Nel)).restrictScalars ℝ).comp
        ((I • K a z x : (Fin n → ℝ) →L[ℝ] F →L[ℂ] F))) 0
  compr : ∀ a z Nel t, M.P W a (divisor z) Nel * (∑ x, K a z x t) * M.P W a (divisor z) Nel = 0
  /-- averages that commute with the ground projection -/
  even : closedForms R.X → (Fin k → R.X) → (F →L[ℂ] F) →ₗ[ℂ] (F →L[ℂ] F)
  even_loc : ∀ a z x C' s T, 0 ≤ s → N.Local C' x s T → N.Local (E C') x s (even a z T)
  even_comm : ∀ a z Nel T, N.IsNeutral T →
    even a z T * M.P W a (divisor z) Nel = M.P W a (divisor z) Nel * even a z T ∧
    M.P W a (divisor z) Nel * even a z T * M.P W a (divisor z) Nel =
      M.P W a (divisor z) Nel * T * M.P W a (divisor z) Nel

set_option linter.unusedVariables false in
/-- The ground projections of a local Hamiltonian are smooth in the flux. -/
theorem P_contDiff (F2 : DbarL2Estimate) (R : RefSurface) (A κ : ℝ) (k n : ℕ)
    (b : Fin n → closedForms R.X) {M : MagLine R A} {W : FockRep M.Space F} {N : SurfNet M W κ} {δ : ℝ}
    {C : ℕ → ℝ} (hδ : 0 < δ) (H : LocalHam N k b δ C) (a : closedForms R.X) (z : Fin k → R.X) (Nel : ℕ) :
    ContDiff ℝ ∞ (fun t : Fin n → ℝ => M.P W (a + ∑ i, t i • b i) (divisor z) Nel) := by
  rw [← contDiffOn_univ]
  exact gapped_contDiffOn hδ isOpen_univ (fun t _ => H.gapped (a + ∑ i, t i • b i) z Nel)
    (ContDiff.sum fun x _ => H.smooth a z x).contDiffOn

namespace Generators

section Ham

variable {M : MagLine R A} {W : FockRep M.Space F} {κ : ℝ} {N : SurfNet M W κ} {k n : ℕ}
  {b : Fin n → closedForms R.X} {δ : ℝ} {C : ℕ → ℝ}

theorem sum_sa (H : LocalHam N k b δ C) (a : closedForms R.X) (z : Fin k → R.X) :
    IsSelfAdjoint (∑ x, H.h a z x) := isSelfAdjoint_sum _ fun x _ => H.sa a z x

/-- The derivatives of the terms are neutral, in all directions. -/
theorem dh_neutral (H : LocalHam N k b δ C) (a : closedForms R.X) (z : Fin k → R.X) (x : N.Λ)
    (t : Fin n → ℝ) : N.IsNeutral (H.dh a z x t) := by
  intro Nel
  have hc : 0 < 1 + ‖t‖ := by positivity
  have h1 : ∀ i, |((1 + ‖t‖)⁻¹ • t) i| ≤ 1 := fun i => by
    have h2 : |t i| ≤ ‖t‖ := norm_le_pi_norm t i
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc]
    linarith
  have h3 := keeps_smul ((1 + ‖t‖ : ℝ) : ℂ)
    (N.neutral_of_local (H.dh_loc a z x ((1 + ‖t‖)⁻¹ • t) h1) Nel)
  rwa [Complex.coe_smul, ← map_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at h3

/-- The derivatives of the terms are gauge covariant. -/
theorem gauge_dh (H : LocalHam N k b δ C) {a c : closedForms R.X} {f : R.X → ℝ}
    {V : M.Space ≃ₗᵢ[ℂ] M.Space} {Γ : F ≃ₗᵢ[ℂ] F} (hc : IsDiff c f)
    (hV : M.IsMul (fun x => exp (2 * Real.pi * I * f x)) V) (hΓ : W.IsLift V Γ)
    (z : Fin k → R.X) (x : N.Λ) (t : Fin n → ℝ) :
    H.dh (a + c) z x t * (Γ.toContinuousLinearEquiv : F →L[ℂ] F) =
      (Γ.toContinuousLinearEquiv : F →L[ℂ] F) * H.dh a z x t := by
  set G : F →L[ℂ] F := (Γ.toContinuousLinearEquiv : F →L[ℂ] F) with hG
  let Rc : (F →L[ℂ] F) →L[ℝ] (F →L[ℂ] F) :=
    ((ContinuousLinearMap.mul ℂ (F →L[ℂ] F)).flip G).restrictScalars ℝ
  let Lc : (F →L[ℂ] F) →L[ℝ] (F →L[ℂ] F) :=
    (ContinuousLinearMap.mul ℂ (F →L[ℂ] F) G).restrictScalars ℝ
  have h1 := Rc.hasFDerivAt.comp 0 (H.deriv (a + c) z x)
  have h2 := Lc.hasFDerivAt.comp 0 (H.deriv a z x)
  have h3 : (Rc ∘ fun t : Fin n → ℝ => H.h (a + c + ∑ i, t i • b i) z x) =
      Lc ∘ fun t : Fin n → ℝ => H.h (a + ∑ i, t i • b i) z x := by
    funext t
    refine ContinuousLinearMap.ext fun ψ => ?_
    have h4 := H.gauge (a + ∑ i, t i • b i) c f V Γ hc hV hΓ z x ψ
    rw [add_right_comm] at h4
    exact h4
  rw [h3] at h1
  exact congrArg (fun B : (Fin n → ℝ) →L[ℝ] F →L[ℂ] F => B t) (h1.unique h2)

/-- The ground projection moves by the commutator with the average of the derivative. -/
theorem fderiv_P (F2 : DbarL2Estimate) (hδ : 0 < δ) (H : LocalHam N k b δ C) {Mw : ℕ → ℝ} {v : ℝ → ℂ}
    (hv : Moments Mw v) (hvr : ∀ t, (v t).im = 0) (hv0 : ∫ t, v t = 0)
    (hv1 : ∀ σ : ℝ, δ ≤ |σ| → ∫ t, v t * exp (I * t * σ) = I / σ) (a : closedForms R.X)
    (z : Fin k → R.X) (Nel : ℕ) (t : Fin n → ℝ) :
    fderiv ℝ (fun t : Fin n → ℝ => M.P W (a + ∑ i, t i • b i) (divisor z) Nel) 0 t =
      I • (timeAvg v (∑ x, H.h a z x) (∑ x, H.dh a z x t) * M.P W a (divisor z) Nel -
        M.P W a (divisor z) Nel * timeAvg v (∑ x, H.h a z x) (∑ x, H.dh a z x t)) := by
  have hline : HasDerivAt (fun u : ℝ => u • t) t 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const t
  have hdP : HasDerivAt (fun u : ℝ => M.P W (a + ∑ i, (u • t) i • b i) (divisor z) Nel)
      (fderiv ℝ (fun t : Fin n → ℝ => M.P W (a + ∑ i, t i • b i) (divisor z) Nel) 0 t) 0 :=
    ((P_contDiff F2 R A κ k n b hδ H a z Nel).differentiable (by simp) 0).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (0 : ℝ) hline (zero_smul ℝ t).symm
  have hsum : HasFDerivAt (fun t : Fin n → ℝ => ∑ x, H.h (a + ∑ i, t i • b i) z x)
      (∑ x, H.dh a z x) 0 := HasFDerivAt.fun_sum fun x _ => H.deriv a z x
  have hdH : HasDerivAt (fun u : ℝ => ∑ x, H.h (a + ∑ i, (u • t) i • b i) z x)
      (∑ x, H.dh a z x t) 0 := by
    have h1 := hsum.comp_hasDerivAt_of_eq (0 : ℝ) hline (zero_smul ℝ t).symm
    rwa [sum_apply] at h1
  have hg := fun u : ℝ => H.gapped (a + ∑ i, (u • t) i • b i) z Nel
  have key := flow_deriv hδ (hg 0) (fun u => (hg u).proj) (fun u => (hg u).sub) (fun u => (hg u).eig)
    hdH hdP (isSelfAdjoint_sum _ fun x _ => H.dh_sa a z x t)
    (keeps_sum _ fun x => dh_neutral H a z x t Nel) hv hvr hv0 hv1
  simpa only [zero_smul, Pi.zero_apply, Finset.sum_const_zero, add_zero] using key

end Ham

end Generators

/-- **Local generators exist** (Lemma 7.1 for the fluxes). -/
theorem exists_localGen (F2 : DbarL2Estimate) (R : RefSurface) (A κ : ℝ) (k n : ℕ)
    (b : Fin n → closedForms R.X) : ∃ (L₀ : ℝ) (C : ℕ → ℝ) (E : (ℕ → ℝ) → ℕ → ℝ), 1 ≤ L₀ ∧
      ∀ M : MagLine R A, L₀ ≤ M.L → ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
        [CompleteSpace F] (W : FockRep M.Space F) (N : SurfNet M W κ), Nonempty (LocalGen N k b C E) := by
  obtain ⟨δ, L₀, C₀, hδ, hL₀, hH⟩ := exists_localHam F2 R A κ k n b
  obtain ⟨Mw, w, v, -, hw, hv, -, -, hvr, hw0, hw1, hv0, hv1, -, -⟩ := exists_weights hδ
  choose E hE using fun C' => Net.Local.filter κ C₀ C' Mw
  choose Cr hCr0 hCr using fun m => Generators.exists_remote κ (fun j => |C₀ j|) Mw m
  set C : ℕ → ℝ := fun m => |C₀ m| + |E C₀ m| + Cr m with hC
  have hC0 : ∀ m, 0 ≤ C m := fun m => by have := hCr0 m; positivity
  have hC1 : ∀ m, E C₀ m ≤ C m := fun m => by
    have h1 := hCr0 m; have h2 := le_abs_self (E C₀ m); have h3 := abs_nonneg (C₀ m)
    simp only [hC]; linarith
  have hC2 : ∀ m, C₀ m ≤ C m := fun m => by
    have h1 := hCr0 m; have h2 := le_abs_self (C₀ m); have h3 := abs_nonneg (E C₀ m)
    simp only [hC]; linarith
  have hC3 : ∀ m, Cr m ≤ C m := fun m => by
    have h2 := abs_nonneg (C₀ m); have h3 := abs_nonneg (E C₀ m)
    simp only [hC]; linarith
  refine ⟨L₀, C, E, hL₀, ?_⟩
  intro M hL F _ _ _ W N
  obtain ⟨H⟩ := hH M hL F W N
  have hvi := Spectral.moments_integrable hv
  have hwi := Spectral.moments_integrable hw
  have hLpos := M.L_pos
  have hL1 : 1 / M.L ≤ 1 := (div_le_one hLpos).2 (hL₀.trans hL)
  have hsa := Generators.sum_sa H
  -- the average of a local operator
  have hloc : ∀ a z x s s' T, 0 ≤ s → s ≤ s' → N.Local C₀ x s T →
      N.Local C x s' (timeAvg v (∑ y, H.h a z y) T) := fun a z x s s' T hs hs' hT =>
    Generators.local_mono (hE C₀ F N.toNet (H.h a z) v x s T hv.2 hv.1 (H.sa a z) (H.loc a z) hs hT)
      hs hC1 hC0 hs'
  have hone : ∀ a z x, N.Local (fun j => |C₀ j|) x 1 (H.h a z x) := fun a z x =>
    Generators.local_mono (H.loc a z x) zero_le_one (fun m => le_abs_self _) (fun m => abs_nonneg _)
      le_rfl
  have hone' : ∀ a z x t, (∀ i, |t i| ≤ 1) → N.Local (fun j => |C₀ j|) x 1 (H.dh a z x t) :=
    fun a z x t ht => Generators.local_mono (H.dh_loc a z x t ht) (by positivity)
      (fun m => le_abs_self _) (fun m => abs_nonneg _) hL1
  have habs : ∀ (c r : ℝ) (j : ℕ), 0 ≤ r → c / (1 + r) ^ j ≤ |c| / (1 + r) ^ j := fun c r j hr =>
    div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
  have hsum : ∀ a z t, ∑ x, timeAvg v (∑ y, H.h a z y) (H.dh a z x t) =
      timeAvg v (∑ y, H.h a z y) (∑ x, H.dh a z x t) := fun a z t =>
    (map_sum (Generators.avg v _ (hsa a z) hvi) _ _).symm
  exact ⟨{
    K := fun a z x => ((Generators.avg v _ (hsa a z) hvi).restrictScalars ℝ).comp (H.dh a z x)
    sa := fun a z x t => timeAvg_selfAdjoint (hsa a z) (H.dh_sa a z x t) hvr
    loc := fun a z x t ht => hloc a z x _ _ _ (by positivity) le_rfl (H.dh_loc a z x t ht)
    loc' := fun a z x t ht h0 => hloc a z x _ _ _ (by positivity) le_rfl (H.dh_loc' a z x t ht h0)
    remote := by
      intro a z x s r hs hr hz m
      have h1 := H.remote a z x s r hs hr hz
      refine ⟨fun t ht => ?_, ?_⟩
      · refine (hCr m F N.toNet (H.h (a + ∑ i, s i • b i) z) (H.h a z) v x
          (H.dh (a + ∑ i, s i • b i) z x t) (H.dh a z x t) r hv (H.sa _ z) (hone _ z) (H.sa a z)
          (hone a z) (hone' _ z x t ht) (hone' a z x t ht) hr (fun y hy j => ?_)
          fun j => ((h1 j).2.1 t ht).trans (habs _ _ _ hr)).trans
            (div_le_div_of_nonneg_right (hC3 m) (by positivity))
        refine ((H.remote a z y s (r / 2) hs (by linarith) (fun y' hy' => hz y' ?_) j).1).trans
          (habs _ _ _ (by linarith))
        rw [N.d_eq] at hy
        linarith [M.dist.tri (N.pt x) (N.pt y) y']
      · have h2 : 0 ≤ C₀ m / (1 + r) ^ m := (norm_nonneg _).trans (h1 m).1
        exact hloc a z x _ _ _ h2 (div_le_div_of_nonneg_right (hC2 m) (by positivity)) (h1 m).2.2
    gauge := by
      intro a c f V Γ hc hV hΓ z x t ψ
      have h1 : (∑ y, H.h (a + c) z y) * (Γ.toContinuousLinearEquiv : F →L[ℂ] F) =
          (Γ.toContinuousLinearEquiv : F →L[ℂ] F) * ∑ y, H.h a z y := by
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ =>
          ContinuousLinearMap.ext fun φ => H.gauge a c f V Γ hc hV hΓ z y φ
      exact congrArg (fun B : F →L[ℂ] F => B ψ) (Generators.timeAvg_intertwine (hsa a z)
        (hsa (a + c) z) hvi h1 (Generators.gauge_dh H hc hV hΓ z x t))
    flow := by
      intro a z Nel
      have h1 := ((P_contDiff F2 R A κ k n b hδ H a z Nel).differentiable (by simp) 0).hasFDerivAt
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun t => ?_)
      refine (Generators.fderiv_P F2 hδ H hv hvr hv0 hv1 a z Nel t).trans ?_
      rw [← hsum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum,
        sum_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      change _ = (I • timeAvg v (∑ y, H.h a z y) (H.dh a z x t)) * M.P W a (divisor z) Nel -
        M.P W a (divisor z) Nel * (I • timeAvg v (∑ y, H.h a z y) (H.dh a z x t))
      rw [smul_mul_assoc, mul_smul_comm, smul_sub]
    compr := by
      intro a z Nel t
      have h1 := (timeAvg_odd (H.gapped a z Nel) hδ
        (Generators.keeps_sum Finset.univ fun x => Generators.dh_neutral H a z x t Nel) hv hv0 hv1).1
      rw [← hsum] at h1
      exact h1
    even := fun a z => (Generators.avg w _ (hsa a z) hwi).toLinearMap
    even_loc := fun a z x C' s T hs hT =>
      hE C' F N.toNet (H.h a z) w x s T hw.2 hw.1 (H.sa a z) (H.loc a z) hs hT
    even_comm := fun a z Nel T hT => timeAvg_even (H.gapped a z Nel) hδ (hT Nel) hw hw0 hw1 }⟩

end LaughlinBerry
