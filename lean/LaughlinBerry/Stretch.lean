-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Contraction
public import LaughlinBerry.FlatPath
public import LaughlinBerry.FlatShift
public import LaughlinBerry.FluxCurv
public import LaughlinBerry.Solve

@[expose] public section

/-!
# The ground spaces along a path of metrics

If the metric of the line and the area change, the holomorphic sections stay the same. In the fixed Hilbert
space the sections are multiplied by a positive function, and the ground space is mapped by the second
quantization of this multiplication. So the ground projections and the curvature in the directions of the
flux depend continuously on the metric.

Outline. Let `s₀` be a point of the path.
* `Stretch.nu_eq`, `Stretch.exists_unitary`: the one-particle spaces at `s` and `s₀` are identified by the
  square root `rho` of the ratio of the measures. In the space at `s₀` the vectors of the sections for the
  metric at `s` are the vectors at `s₀`, multiplied by the positive continuous function `fac` of `s` and `x`.
* `Stretch.Lam`: the second quantization of the multiplication by a function between `-1` and `1`. On a sector
  it is bounded below for a positive function (`Lam_lower`), and norm continuous in the function
  (`Lam_continuous`).
* `Stretch.InG.transfer`: it maps the ground states for one metric to ground states for another one. A vector
  that represents the value or the derivative of a section is changed by a vector orthogonal to the lowest
  level, which does not matter on ground states.
* `Stretch.proj`: the projection to the image under `Y` of the range of a projection `Q` is
  `Y Q (Q Y* Y Q + 1 - Q)⁻¹ Q Y*`. This is a smooth function of `(Y, t)` if `Q` is smooth in `t`, so the
  projection and its derivative in `t` are jointly continuous (`family_continuous`).
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

namespace Stretch

/-! ### The projection to the image of a moving subspace -/

section family

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The operator `Q Y* Y Q + 1 - Q`. -/
def core (Y Q : F →L[ℂ] F) : F →L[ℂ] F := star (Y * Q) * (Y * Q) + (1 - Q)

/-- The projection to the image under `Y` of the range of the projection `Q`. -/
def proj (Y Q : F →L[ℂ] F) : F →L[ℂ] F := Y * Q * Ring.inverse (core Y Q) * star (Y * Q)

lemma inner_star (T : F →L[ℂ] F) (x y : F) : ⟪(star T) x, y⟫_ℂ = ⟪x, T y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left T y x

lemma proj_sym {Q : F →L[ℂ] F} (hQ : IsStarProjection Q) (x y : F) : ⟪Q x, y⟫_ℂ = ⟪x, Q y⟫_ℂ := by
  have h := inner_star Q x y
  rwa [hQ.isSelfAdjoint.star_eq] at h

lemma proj_idem {Q : F →L[ℂ] F} (hQ : IsStarProjection Q) (x : F) : Q (Q x) = Q x :=
  congrArg (fun T : F →L[ℂ] F => T x) hQ.isIdempotentElem.eq

lemma core_star {Y Q : F →L[ℂ] F} (hQ : IsStarProjection Q) : star (core Y Q) = core Y Q := by
  rw [core, star_add, star_sub, star_one, hQ.isSelfAdjoint.star_eq, star_mul (star (Y * Q)), star_star]

lemma norm_sq_split {Q : F →L[ℂ] F} (hQ : IsStarProjection Q) (x : F) :
    ‖x‖ ^ 2 = ‖Q x‖ ^ 2 + ‖x - Q x‖ ^ 2 := by
  have h : ⟪Q x, x - Q x⟫_ℂ = 0 := by
    rw [proj_sym hQ, map_sub, proj_idem hQ, sub_self, inner_zero_right]
  have h1 := norm_add_pow_two (𝕜 := ℂ) (Q x) (x - Q x)
  rw [h] at h1
  simpa using h1

lemma core_inner {Y Q : F →L[ℂ] F} (hQ : IsStarProjection Q) (x : F) :
    ⟪core Y Q x, x⟫_ℂ = ((‖Y (Q x)‖ ^ 2 + ‖x - Q x‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : core Y Q x = star (Y * Q) (Y (Q x)) + (x - Q x) := rfl
  have h2 : ⟪x - Q x, x⟫_ℂ = ⟪x - Q x, x - Q x⟫_ℂ := by
    rw [inner_sub_right (x - Q x) x (Q x), ← proj_sym hQ, map_sub, proj_idem hQ, sub_self,
      inner_zero_left, sub_zero]
  have h3 : (Y * Q) x = Y (Q x) := rfl
  rw [h1, inner_add_left, inner_star, h2, h3, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

lemma core_isUnit {Y Q : F →L[ℂ] F} (hQ : IsStarProjection Q) {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ ψ, Q ψ = ψ → κ * ‖ψ‖ ≤ ‖Y ψ‖) : IsUnit (core Y Q) := by
  have hc : 0 < min (κ ^ 2) 1 := lt_min (by positivity) one_pos
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := ⟨_, hc.le⟩) hc fun x => ?_
  rw [core_inner hQ, norm_real, Real.norm_of_nonneg (by positivity)]
  change ‖x‖ ^ 2 * min (κ ^ 2) 1 ≤ _
  have h1 := h (Q x) (proj_idem hQ x)
  have h2 : (κ * ‖Q x‖) ^ 2 ≤ ‖Y (Q x)‖ ^ 2 := by gcongr
  have h3 := min_le_left (κ ^ 2) 1
  have h4 := min_le_right (κ ^ 2) 1
  rw [norm_sq_split hQ x]
  nlinarith [sq_nonneg ‖Q x‖, sq_nonneg ‖x - Q x‖]

/-- The projection to the image. -/
lemma starProjection_eq {Y Q : F →L[ℂ] F} (hQ : IsStarProjection Q) (hu : IsUnit (core Y Q))
    (K : Submodule ℂ F) [K.HasOrthogonalProjection]
    (hK : ∀ φ, φ ∈ K ↔ ∃ ψ, Q ψ = ψ ∧ Y ψ = φ) : K.starProjection = proj Y Q := by
  have hs : star (proj Y Q) = proj Y Q := by
    rw [proj, star_mul, star_star, star_mul (Y * Q), ← Ring.inverse_star, core_star hQ, ← mul_assoc]
  have hfix {φ : F} (hφ : φ ∈ K) : proj Y Q φ = φ := by
    obtain ⟨ψ, h1, rfl⟩ := (hK φ).1 hφ
    have h2 : star (Y * Q) (Y ψ) = core Y Q ψ := by
      change _ = star (Y * Q) (Y (Q ψ)) + (ψ - Q ψ)
      rw [h1, sub_self, add_zero]
    change Y (Q (Ring.inverse (core Y Q) (star (Y * Q) (Y ψ)))) = Y ψ
    have h3 : Ring.inverse (core Y Q) (core Y Q ψ) = ψ :=
      congrArg (fun T : F →L[ℂ] F => T ψ) (Ring.inverse_mul_cancel _ hu)
    rw [h2, h3, h1]
  ext φ
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((hK _).2
    ⟨Q (Ring.inverse (core Y Q) (star (Y * Q) φ)), proj_idem hQ _, rfl⟩) fun w hw => ?_)
  change ⟪φ - proj Y Q φ, w⟫_ℂ = 0
  have h4 := inner_star (proj Y Q) φ w
  rw [hs, hfix hw] at h4
  rw [inner_sub_left, h4, sub_self]

lemma contDiff_star : ContDiff ℝ ∞ (star : (F →L[ℂ] F) → (F →L[ℂ] F)) :=
  (starL' ℝ : (F →L[ℂ] F) ≃L[ℝ] (F →L[ℂ] F)).contDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {P₀ : V → F →L[ℂ] F}

lemma proj_contDiffAt (hP : ContDiff ℝ ∞ P₀) {Y : F →L[ℂ] F} {t : V} (hu : IsUnit (core Y (P₀ t))) :
    ContDiffAt ℝ ∞ (fun p : (F →L[ℂ] F) × V => proj p.1 (P₀ p.2)) (Y, t) := by
  have h1 : ContDiff ℝ ∞ fun p : (F →L[ℂ] F) × V => p.1 * P₀ p.2 :=
    contDiff_fst.mul (hP.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun p : (F →L[ℂ] F) × V => star (p.1 * P₀ p.2) := contDiff_star.comp h1
  have h3 : ContDiff ℝ ∞ fun p : (F →L[ℂ] F) × V => core p.1 (P₀ p.2) :=
    (h2.mul h1).add (contDiff_const.sub (hP.comp contDiff_snd))
  obtain ⟨u, hu⟩ := hu
  have h4 : ContDiffAt ℝ ∞ (Ring.inverse : (F →L[ℂ] F) → _) (core Y (P₀ t)) :=
    hu ▸ contDiffAt_ringInverse ℝ u
  have h5 : ContDiffAt ℝ ∞ (fun p : (F →L[ℂ] F) × V => Ring.inverse (core p.1 (P₀ p.2))) (Y, t) :=
    ContDiffAt.comp (g := Ring.inverse) (f := fun p : (F →L[ℂ] F) × V => core p.1 (P₀ p.2)) (Y, t) h4
      h3.contDiffAt
  exact (h1.contDiffAt.mul h5).mul h2.contDiffAt

/-- **Joint continuity** of the projections to the images, and of their derivatives. -/
theorem family_continuous {S : Type} [TopologicalSpace S] (hP : ContDiff ℝ ∞ P₀) {Y : S → F →L[ℂ] F}
    (hY : Continuous Y) (hu : ∀ s t, IsUnit (core (Y s) (P₀ t))) :
    Continuous (fun q : S × V => proj (Y q.1) (P₀ q.2)) ∧
      (∀ s, Differentiable ℝ fun t => proj (Y s) (P₀ t)) ∧
      Continuous fun q : S × V => fderiv ℝ (fun t => proj (Y q.1) (P₀ t)) q.2 := by
  let Φ : (F →L[ℂ] F) × V → F →L[ℂ] F := fun p => proj p.1 (P₀ p.2)
  have hΦ (s : S) (t : V) : ContDiffAt ℝ ∞ Φ (Y s, t) := proj_contDiffAt hP (hu s t)
  have hc : Continuous fun q : S × V => (Y q.1, q.2) := by fun_prop
  have hd (s : S) (t : V) : HasFDerivAt (fun t => proj (Y s) (P₀ t))
      ((fderiv ℝ Φ (Y s, t)).comp (ContinuousLinearMap.inr ℝ (F →L[ℂ] F) V)) t :=
    HasFDerivAt.comp (g := Φ) (f := fun t => (Y s, t)) t
      (((hΦ s t).differentiableAt (by simp)).hasFDerivAt) (hasFDerivAt_prodMk_right (Y s) t)
  refine ⟨?_, fun s t => (hd s t).differentiableAt, ?_⟩
  · exact continuous_iff_continuousAt.2 fun q =>
      ContinuousAt.comp (g := Φ) (f := fun q : S × V => (Y q.1, q.2)) (hΦ q.1 q.2).continuousAt
        hc.continuousAt
  · have h1 : (fun q : S × V => fderiv ℝ (fun t => proj (Y q.1) (P₀ t)) q.2) = fun q =>
        (fderiv ℝ Φ (Y q.1, q.2)).comp (ContinuousLinearMap.inr ℝ (F →L[ℂ] F) V) :=
      funext fun q => (hd q.1 q.2).fderiv
    rw [h1]
    refine continuous_iff_continuousAt.2 fun q => ?_
    have h2 : ContinuousAt (fderiv ℝ Φ) (Y q.1, q.2) :=
      ((hΦ q.1 q.2).fderiv_right (m := 0) (by simp)).continuousAt
    have h3 : ContinuousAt (fun q : S × V => fderiv ℝ Φ (Y q.1, q.2)) q :=
      ContinuousAt.comp (g := fderiv ℝ Φ) (f := fun q : S × V => (Y q.1, q.2)) h2 hc.continuousAt
    exact h3.clm_comp continuousAt_const

end family

/-! ### Second quantizations -/

section quant

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep E F)

/-- `Λ` is the second quantization of `T`. -/
def IsSec (T : E →L[ℂ] E) (Λ : F →L[ℂ] F) : Prop :=
  Λ W.vac = W.vac ∧ ∀ f ψ, Λ (W.cr f ψ) = W.cr (T f) (Λ ψ)

variable {W} {T T' : E →L[ℂ] E} {Λ Λ' : F →L[ℂ] F}

omit [CompleteSpace E] in
lemma IsSec.unique (h : IsSec W T Λ) (h' : IsSec W T Λ') : Λ = Λ' := by
  refine W.ext_state fun l => ?_
  change Λ (Lift.word W l) = Λ' (Lift.word W l)
  induction l with
  | nil => rw [Lift.word_nil, h.1, h'.1]
  | cons f l ih => rw [Lift.word_cons, h.2, h'.2, ih]

omit [CompleteSpace E] in
lemma IsSec.comp (h : IsSec W T Λ) (h' : IsSec W T' Λ') : IsSec W (T * T') (Λ * Λ') :=
  ⟨by change Λ (Λ' W.vac) = _; rw [h'.1, h.1], fun f ψ => by
    change Λ (Λ' (W.cr f ψ)) = W.cr (T (T' f)) (Λ (Λ' ψ)); rw [h'.2, h.2]⟩

omit [CompleteSpace E] in
lemma IsSec.word (h : IsSec W T Λ) (l : List E) : Λ (FockAlg.word W l) = FockAlg.word W (l.map T) := by
  induction l with
  | nil => exact h.1
  | cons f l ih => rw [FockAlg.word_cons, h.2, ih, List.map_cons, FockAlg.word_cons]

omit [CompleteSpace E] in
lemma IsSec.sector (h : IsSec W T Λ) (n : ℕ) {ψ : F} (hψ : ψ ∈ W.sector n) : Λ ψ ∈ W.sector n :=
  FockAlg.map_closure (fun _ h1 => FockAlg.map_alg W (fun l hl => by
    rw [h.word]; exact FockAlg.word_mem W _ (by simpa using hl)) h1) hψ

omit [CompleteSpace E] in
lemma IsSec.scalar {c : ℂ} (h : IsSec W (c • (1 : E →L[ℂ] E)) Λ) (n : ℕ) {ψ : F} (hψ : ψ ∈ W.sector n) :
    Λ ψ = c ^ n • ψ := by
  have h1 : ∀ l : List E, Λ (Lift.word W l) = c ^ l.length • Lift.word W l := by
    intro l
    induction l with
    | nil => rw [Lift.word_nil, h.1, List.length_nil, pow_zero, one_smul]
    | cons f l ih =>
      have h2 : W.cr ((c • (1 : E →L[ℂ] E)) f) = c • W.cr f := map_smul (Lift.crₗ W) c f
      rw [Lift.word_cons, h.2, ih, h2, smul_apply, map_smul, smul_smul,
        List.length_cons, pow_succ']
  have h3 : (Λ - c ^ n • (1 : F →L[ℂ] F)) ψ ∈ (⊥ : Submodule ℂ F).topologicalClosure :=
    FockAlg.map_closure (fun _ h4 => FockAlg.map_alg W (fun l hl => (Submodule.mem_bot ℂ).2 (by
      change Λ (Lift.word W l) - c ^ n • Lift.word W l = 0
      rw [h1, hl, sub_self])) h4) hψ
  have h0 : IsClosed ((⊥ : Submodule ℂ F) : Set F) := by simp
  rw [h0.submodule_topologicalClosure_eq, Submodule.mem_bot] at h3
  exact sub_eq_zero.1 h3

variable (W) in
/-- The second quantization of a self-adjoint contraction. -/
lemma exists_sym (T : E →L[ℂ] E) (hT : ‖T‖ ≤ 1) (hs : ∀ f g, ⟪T f, g⟫_ℂ = ⟪f, T g⟫_ℂ) :
    ∃ Λ : F →L[ℂ] F, ‖Λ‖ ≤ 1 ∧ IsSec W T Λ ∧ (∀ f ψ, W.a f (Λ ψ) = Λ (W.a (T f) ψ)) ∧
      ∀ ψ φ, ⟪Λ ψ, φ⟫_ℂ = ⟪ψ, Λ φ⟫_ℂ := by
  have hT' : ContinuousLinearMap.adjoint T = T := ((ContinuousLinearMap.eq_adjoint_iff T T).2 hs).symm
  obtain ⟨Λ, h1, h2, h3, h4⟩ := W.exists_contraction T hT
  rw [hT'] at h4
  have h5 : IsSec W T (ContinuousLinearMap.adjoint Λ) := by
    refine ⟨?_, fun f ψ => ext_inner_right ℂ fun φ => ?_⟩
    · have h6 : (innerSL ℂ W.vac).comp Λ = innerSL ℂ W.vac := by
        refine ContinuousLinearMap.ext_on (Lift.word_dense W) ?_
        rintro _ ⟨l, rfl⟩
        change ⟪W.vac, Λ (Lift.word W l)⟫_ℂ = ⟪W.vac, Lift.word W l⟫_ℂ
        cases l with
        | nil => rw [Lift.word_nil, h2]
        | cons f l =>
          rw [Lift.word_cons, h3, Lift.inner_cr_right, Lift.inner_cr_right, W.a_vac, W.a_vac,
            inner_zero_left, inner_zero_left]
      refine ext_inner_right ℂ fun φ => ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact congrArg (fun S : F →L[ℂ] ℂ => S φ) h6
    · rw [ContinuousLinearMap.adjoint_inner_left, Lift.inner_cr_left, h4, Lift.inner_cr_left,
        ContinuousLinearMap.adjoint_inner_left]
  have h6 : ContinuousLinearMap.adjoint Λ = Λ := h5.unique ⟨h2, h3⟩
  exact ⟨Λ, h1, ⟨h2, h3⟩, h4, fun ψ φ => by
    conv_lhs => rw [← h6]
    exact ContinuousLinearMap.adjoint_inner_left Λ φ ψ⟩

end quant

/-! ### Multiplications by functions -/

section mult

variable (X E : Type) [TopologicalSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- The continuous real functions act on `E` by multiplications. -/
structure Mult where
  M : C(X, ℝ) → E →L[ℂ] E
  mul : ∀ g h, M (g * h) = M g * M h
  const : ∀ r : ℝ, M (ContinuousMap.const X r) = (r : ℂ) • (1 : E →L[ℂ] E)
  symm : ∀ g f f', ⟪M g f, f'⟫_ℂ = ⟪f, M g f'⟫_ℂ
  norm_le : ∀ g, (∀ x, |g x| ≤ 1) → ‖M g‖ ≤ 1

variable {X E} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (W : FockRep E F) (m : Mult X E)

open Classical in
/-- The second quantization of the multiplication by a function between `-1` and `1`. -/
def Lam (g : C(X, ℝ)) : F →L[ℂ] F :=
  if h : ∀ x, |g x| ≤ 1 then Classical.choose (exists_sym W (m.M g) (m.norm_le g h) (m.symm g)) else 0

variable {g g' : C(X, ℝ)} {r : ℝ} {n : ℕ} {ψ : F}

lemma Lam_spec (h : ∀ x, |g x| ≤ 1) : ‖Lam W m g‖ ≤ 1 ∧ IsSec W (m.M g) (Lam W m g) ∧
    (∀ f ψ, W.a f (Lam W m g ψ) = Lam W m g (W.a (m.M g f) ψ)) ∧
      ∀ ψ φ, ⟪Lam W m g ψ, φ⟫_ℂ = ⟪ψ, Lam W m g φ⟫_ℂ := by
  rw [Lam, dite_eq_left h]
  exact Classical.choose_spec (exists_sym W (m.M g) (m.norm_le g h) (m.symm g))

lemma Lam_le (h : ∀ x, |g x| ≤ 1) (ψ : F) : ‖Lam W m g ψ‖ ≤ ‖ψ‖ := by
  simpa using (Lam W m g).le_of_opNorm_le (Lam_spec W m h).1 ψ

lemma Lam_mul (h : ∀ x, |g x| ≤ 1) (h' : ∀ x, |g' x| ≤ 1) (ψ : F) :
    Lam W m (g * g') ψ = Lam W m g (Lam W m g' ψ) := by
  have h1 : ∀ x, |(g * g') x| ≤ 1 := fun x => by
    rw [ContinuousMap.mul_apply, abs_mul]
    calc |g x| * |g' x| ≤ 1 * 1 := mul_le_mul (h x) (h' x) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h2 := (Lam_spec W m h).2.1.comp (Lam_spec W m h').2.1
  rw [← m.mul] at h2
  exact congrArg (fun S : F →L[ℂ] F => S ψ) ((Lam_spec W m h1).2.1.unique h2)

lemma Lam_const (h : ∀ _ : X, |r| ≤ 1) (hψ : ψ ∈ W.sector n) :
    Lam W m (ContinuousMap.const X r) ψ = (r : ℂ) ^ n • ψ := by
  have h1 := (Lam_spec W m (g := ContinuousMap.const X r) h).2.1
  rw [m.const] at h1
  exact h1.scalar n hψ

lemma abs_le_of (hr : 0 < r) (h1 : ∀ x, r ≤ g x) (h2 : ∀ x, g x ≤ 1) (x : X) : |g x| ≤ 1 := by
  rw [abs_of_pos (hr.trans_le (h1 x))]; exact h2 x

/-- The function `r / g`. -/
def inv (r : ℝ) (g : C(X, ℝ)) (h : ∀ x, g x ≠ 0) : C(X, ℝ) := ⟨fun x => r / g x, by fun_prop (disch := exact h _)⟩

/-- A lower bound on the sectors. -/
lemma Lam_lower (hr : 0 < r) (h1 : ∀ x, r ≤ g x) (h2 : ∀ x, g x ≤ 1) (hψ : ψ ∈ W.sector n) :
    r ^ n * ‖ψ‖ ≤ ‖Lam W m g ψ‖ := by
  have hg (x : X) : 0 < g x := hr.trans_le (h1 x)
  let k : C(X, ℝ) := inv r g fun x => (hg x).ne'
  have h3 (x : X) : |k x| ≤ 1 := by
    change |r / g x| ≤ 1
    rw [abs_of_pos (div_pos hr (hg x)), div_le_one (hg x)]
    exact h1 x
  have h4 : k * g = ContinuousMap.const X r := by
    ext x
    exact div_mul_cancel₀ r (hg x).ne'
  have h5 := Lam_mul W m h3 (fun x => (abs_of_pos (hg x)).le.trans (h2 x)) ψ
  rw [h4, Lam_const W m (fun x => (abs_of_pos hr).le.trans ((h1 x).trans (h2 x))) hψ] at h5
  have h6 := Lam_le W m h3 (Lam W m g ψ)
  rw [← h5, norm_smul, norm_pow, norm_real, Real.norm_of_nonneg hr.le] at h6
  exact h6

/-- The second quantization of a function near one is near the identity on the sectors. -/
lemma Lam_near (hr : 0 < r) (h1 : ∀ x, r ≤ g x) (h2 : ∀ x, g x ≤ 1) (hψ : ψ ∈ W.sector n) :
    ‖Lam W m g ψ - ψ‖ ≤ √(2 * (1 - r ^ n)) * ‖ψ‖ := by
  have hg (x : X) : 0 < g x := hr.trans_le (h1 x)
  let k : C(X, ℝ) := ⟨fun x => √(g x), by fun_prop⟩
  have h3 (x : X) : √r ≤ k x := Real.sqrt_le_sqrt (h1 x)
  have h4 (x : X) : k x ≤ 1 := Real.sqrt_le_one.2 (h2 x)
  have h4' (x : X) : |k x| ≤ 1 := by
    rw [abs_of_nonneg ((Real.sqrt_nonneg r).trans (h3 x))]; exact h4 x
  have h5 : k * k = g := by
    ext x
    exact Real.mul_self_sqrt (hg x).le
  have h6 := Lam_lower W m (Real.sqrt_pos.2 hr) h3 h4 hψ
  have h7 : r ^ n * ‖ψ‖ ^ 2 ≤ ‖Lam W m k ψ‖ ^ 2 := by
    calc r ^ n * ‖ψ‖ ^ 2 = (√r ^ n * ‖ψ‖) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hr.le]
      _ ≤ _ := by gcongr
  have h8 : ⟪Lam W m g ψ, ψ⟫_ℂ = ((‖Lam W m k ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h5, Lam_mul W m h4' h4', (Lam_spec W m h4').2.2.2, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have h9 := norm_sub_sq (𝕜 := ℂ) (Lam W m g ψ) ψ
  rw [h8] at h9
  have h10 : RCLike.re (((‖Lam W m k ψ‖ ^ 2 : ℝ) : ℂ)) = ‖Lam W m k ψ‖ ^ 2 := ofReal_re _
  rw [h10] at h9
  have h11 := Lam_le W m (g := g) (fun x => (abs_of_pos (hg x)).le.trans (h2 x)) ψ
  have h12 : ‖Lam W m g ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by gcongr
  refine le_of_sq_le_sq ?_ (by positivity)
  by_cases h0 : ‖ψ‖ = 0
  · rw [h0] at h12 h9 h7 ⊢
    nlinarith [sq_nonneg ‖Lam W m k ψ‖]
  have h13 : r ^ n ≤ 1 := by
    have h14 := Lam_le W m h4' ψ
    have h15 : ‖Lam W m k ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by gcongr
    have h16 : 0 < ‖ψ‖ ^ 2 := by positivity
    nlinarith
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  nlinarith

/-- The modulus of continuity. -/
def modulus (n : ℕ) (δ : ℝ) : ℝ := (1 - (1 + δ)⁻¹ ^ n) + √(2 * (1 - ((1 - δ) / (1 + δ)) ^ n))

lemma Lam_diff {κ δ : ℝ} (hκ : 0 < κ) (h1 : ∀ x, κ ≤ g x) (h2 : ∀ x, g x ≤ 1) (h1' : ∀ x, κ ≤ g' x)
    (h2' : ∀ x, g' x ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hd : ∀ x, |g x - g' x| ≤ δ * κ)
    (hψ : ψ ∈ W.sector n) : ‖Lam W m g ψ - Lam W m g' ψ‖ ≤ modulus n δ * ‖ψ‖ := by
  have hg (x : X) : 0 < g x := hκ.trans_le (h1 x)
  have hg' (x : X) : 0 < g' x := hκ.trans_le (h1' x)
  have hδ' : 0 < 1 + δ := by linarith
  have hr : 0 < (1 - δ) / (1 + δ) := div_pos (by linarith) hδ'
  let k : C(X, ℝ) := ⟨fun x => g x / ((1 + δ) * g' x),
    g.continuous.div₀ (continuous_const.mul g'.continuous) fun x => (mul_pos hδ' (hg' x)).ne'⟩
  have hk1 (x : X) : (1 - δ) / (1 + δ) ≤ k x := by
    change _ ≤ g x / ((1 + δ) * g' x)
    rw [div_le_div_iff₀ hδ' (mul_pos hδ' (hg' x))]
    have h3 := (abs_le.1 (hd x)).1
    have h4 : (1 - δ) * g' x ≤ g x := by nlinarith [h1' x]
    nlinarith
  have hk2 (x : X) : k x ≤ 1 := by
    change g x / ((1 + δ) * g' x) ≤ 1
    rw [div_le_one (mul_pos hδ' (hg' x))]
    have h3 := (abs_le.1 (hd x)).2
    nlinarith [h1' x]
  have hc : |(1 + δ)⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.2 hδ')]
    exact inv_le_one_of_one_le₀ (by linarith)
  have h5 : k * g' = ContinuousMap.const X (1 + δ)⁻¹ * g := by
    ext x
    change g x / ((1 + δ) * g' x) * g' x = (1 + δ)⁻¹ * g x
    have := (hg' x).ne'
    field_simp
  have hgs := (Lam_spec W m (abs_le_of hκ h1 h2)).2.1.sector n hψ
  have hgs' := (Lam_spec W m (abs_le_of hκ h1' h2')).2.1.sector n hψ
  have h6 := Lam_mul W m (abs_le_of hr hk1 hk2) (abs_le_of hκ h1' h2') ψ
  rw [h5, Lam_mul W m (fun _ => hc) (abs_le_of hκ h1 h2), Lam_const W m (fun _ => hc) hgs] at h6
  have h7 := Lam_near W m hr hk1 hk2 hgs'
  rw [← h6] at h7
  have h8 := Lam_le W m (abs_le_of hκ h1' h2') ψ
  have h9 := Lam_le W m (abs_le_of hκ h1 h2) ψ
  have h10 : (1 + δ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (inv_pos.2 hδ').le (inv_le_one_of_one_le₀ (by linarith))
  have h11 : ‖Lam W m g ψ - (((1 + δ)⁻¹ : ℝ) : ℂ) ^ n • Lam W m g ψ‖ ≤ (1 - (1 + δ)⁻¹ ^ n) * ‖ψ‖ := by
    have h12 : Lam W m g ψ - (((1 + δ)⁻¹ : ℝ) : ℂ) ^ n • Lam W m g ψ =
        ((1 - (1 + δ)⁻¹ ^ n : ℝ) : ℂ) • Lam W m g ψ := by
      push_cast
      rw [sub_smul, one_smul]
    rw [h12, norm_smul, norm_real, Real.norm_of_nonneg (by linarith)]
    gcongr
  calc ‖Lam W m g ψ - Lam W m g' ψ‖ ≤ ‖Lam W m g ψ - (((1 + δ)⁻¹ : ℝ) : ℂ) ^ n • Lam W m g ψ‖ +
        ‖(((1 + δ)⁻¹ : ℝ) : ℂ) ^ n • Lam W m g ψ - Lam W m g' ψ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (1 - (1 + δ)⁻¹ ^ n) * ‖ψ‖ + √(2 * (1 - ((1 - δ) / (1 + δ)) ^ n)) * ‖ψ‖ := by
        refine add_le_add h11 (h7.trans ?_)
        gcongr
    _ = _ := by rw [modulus]; ring

lemma sector_closed {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep E F) (n : ℕ) :
    IsClosed (W.sector n : Set F) := Submodule.isClosed_topologicalClosure _

instance {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep E F) (n : ℕ) :
    (W.sector n).HasOrthogonalProjection :=
  have : CompleteSpace (W.sector n) := (sector_closed W n).completeSpace_coe
  inferInstance

/-- **Norm continuity on the sectors.** -/
theorem Lam_continuous [CompactSpace X] {S : Type} [TopologicalSpace S] {μ : S → C(X, ℝ)} (hμ : Continuous μ) {κ : ℝ}
    (hκ : 0 < κ) (h1 : ∀ s x, κ ≤ μ s x) (h2 : ∀ s x, μ s x ≤ 1) (n : ℕ) :
    Continuous fun s => Lam W m (μ s) * (W.sector n).starProjection := by
  refine continuous_iff_continuousAt.2 fun s₀ => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h3 : Filter.Tendsto (fun s => ‖μ s - μ s₀‖ / κ) (𝓝 s₀) (𝓝 0) := by
    have h4 : ContinuousAt (fun s => ‖μ s - μ s₀‖ / κ) s₀ := by fun_prop
    simpa [ContinuousAt] using h4
  have h5 : Filter.Tendsto (fun s => modulus n (‖μ s - μ s₀‖ / κ)) (𝓝 s₀) (𝓝 0) := by
    have h6 : ContinuousAt (modulus n) 0 := by
      unfold modulus
      fun_prop (disch := norm_num)
    have h7 : modulus n 0 = 0 := by simp [modulus]
    have h8 := h6.tendsto
    rw [h7] at h8
    exact h8.comp h3
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ h5
  filter_upwards [h3.eventually (gt_mem_nhds one_pos)] with s hs
  have h0 : 0 ≤ ‖μ s - μ s₀‖ / κ := by positivity
  have hd (x : X) : |μ s x - μ s₀ x| ≤ ‖μ s - μ s₀‖ / κ * κ := by
    rw [div_mul_cancel₀ _ hκ.ne']
    exact (μ s - μ s₀).norm_coe_le_norm x
  refine ContinuousLinearMap.opNorm_le_bound' _ ?_ fun φ _ => ?_
  · have h9 : 0 ≤ (1 + ‖μ s - μ s₀‖ / κ)⁻¹ := by positivity
    have h10 := pow_le_one₀ (n := n) h9 (inv_le_one_of_one_le₀ (by linarith))
    have := Real.sqrt_nonneg (2 * (1 - ((1 - ‖μ s - μ s₀‖ / κ) / (1 + ‖μ s - μ s₀‖ / κ)) ^ n))
    rw [modulus]
    linarith
  · have h11 := Lam_diff W m hκ (h1 s) (h2 s) (h1 s₀) (h2 s₀) h0 hs hd
      ((W.sector n).starProjection_apply_mem φ)
    refine h11.trans ?_
    have h12 : ‖(W.sector n).starProjection φ‖ ≤ ‖φ‖ := (W.sector n).norm_starProjection_apply_le φ
    refine mul_le_mul_of_nonneg_left h12 ?_
    have h9 : 0 ≤ (1 + ‖μ s - μ s₀‖ / κ)⁻¹ := by positivity
    have h10 := pow_le_one₀ (n := n) h9 (inv_le_one_of_one_le₀ (by linarith))
    have := Real.sqrt_nonneg (2 * (1 - ((1 - ‖μ s - μ s₀‖ / κ) / (1 + ‖μ s - μ s₀‖ / κ)) ^ n))
    rw [modulus]
    linarith

end mult

/-! ### Multiplications on `L²`, and the change of the measure -/

section lp

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

lemma exists_mul (ν : Measure X) (g : C(X, ℝ)) :
    ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, IsMult (fun x => (g x : ℂ)) T :=
  Tame.exists_mul (B := ‖g‖) (continuous_ofReal.comp g.continuous).measurable fun x => by
    rw [norm_real]; exact g.norm_coe_le_norm x

/-- The multiplications by continuous real functions on `L²`. -/
def lpMult (ν : Measure X) : Mult X (Lp ℂ 2 ν) where
  M g := Classical.choose (exists_mul ν g)
  mul g h := by
    have h1 := Classical.choose_spec (exists_mul ν (g * h))
    have h2 := Classical.choose_spec (exists_mul ν g)
    have h3 := Classical.choose_spec (exists_mul ν h)
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    filter_upwards [h1 f, h2 (Classical.choose (exists_mul ν h) f), h3 f] with x e1 e2 e3
    rw [e1, mul_apply_eq_comp, e2, e3, ContinuousMap.mul_apply, ofReal_mul, mul_assoc]
  const r := by
    have h1 := Classical.choose_spec (exists_mul ν (ContinuousMap.const X r))
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    filter_upwards [h1 f, Lp.coeFn_smul (r : ℂ) f] with x e1 e2
    rw [e1, smul_apply, one_apply_eq_self, e2, ContinuousMap.const_apply, Pi.smul_apply,
      smul_eq_mul]
  symm g f f' := by
    have h1 := Classical.choose_spec (exists_mul ν g)
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1 f, h1 f'] with y e1 e2
    simp only [e1, e2, RCLike.inner_apply, map_mul, conj_ofReal]
    ring
  norm_le g hg := by
    have h1 := Classical.choose_spec (exists_mul ν g)
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [h1 f] with y e1
    rw [e1, norm_mul, norm_real]
    exact mul_le_mul_of_nonneg_right (hg y) (norm_nonneg _)

lemma lpMult_coe (ν : Measure X) (g : C(X, ℝ)) (f : Lp ℂ 2 ν) :
    (lpMult ν).M g f =ᵐ[ν] fun x => (g x : ℂ) * f x :=
  Classical.choose_spec (exists_mul ν g) f

variable {ν ν' : Measure X} {ρ : C(X, ℝ)}

omit [CompactSpace X] in
lemma ac_iff (hρ : ∀ x, 0 < ρ x) (h : ν' = ν.withDensity fun x => ENNReal.ofReal (ρ x ^ 2)) :
    ν' ≪ ν ∧ ν ≪ ν' := by
  have h1 : Measurable fun x => ENNReal.ofReal (ρ x ^ 2) :=
    ENNReal.measurable_ofReal.comp (ρ.continuous.pow 2).measurable
  have h2 : ν' ≪ ν := h ▸ withDensity_absolutelyContinuous _ _
  have h3 : ν ≪ ν' := h ▸ withDensity_absolutelyContinuous' h1.aemeasurable
    (Filter.Eventually.of_forall fun x => (ENNReal.ofReal_pos.2 (pow_pos (hρ x) 2)).ne')
  exact ⟨h2, h3⟩

omit [CompactSpace X] in
lemma eLpNorm_change (hρ : ∀ x, 0 < ρ x) (h : ν' = ν.withDensity fun x => ENNReal.ofReal (ρ x ^ 2))
    {f : X → ℂ} (hf : AEStronglyMeasurable f ν) : eLpNorm (fun x => (ρ x : ℂ) * f x) 2 ν = eLpNorm f 2 ν' := by
  have hm : Measurable fun x => (ρ x : ℂ) := (continuous_ofReal.comp ρ.continuous).measurable
  have hf' : AEStronglyMeasurable f ν' := hf.mono_ac (h ▸ withDensity_absolutelyContinuous _ _)
  have h1 : Measurable fun x => ENNReal.ofReal (ρ x ^ 2) :=
    ENNReal.measurable_ofReal.comp (ρ.continuous.pow 2).measurable
  have hf₂ : AEStronglyMeasurable (fun x => (ρ x : ℂ) * f x) ν := hm.aestronglyMeasurable.mul hf
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf₂,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf', h,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ h1
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  congr 1
  refine lintegral_congr fun x => ?_
  have h2 : ‖(ρ x : ℂ)‖ₑ = ENNReal.ofReal (ρ x) := by
    rw [← ofReal_norm, norm_real, Real.norm_of_nonneg (hρ x).le]
  rw [Pi.mul_apply, enorm_mul, h2, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, ENNReal.rpow_ofNat, mul_pow,
    ENNReal.ofReal_pow (hρ x).le]

omit [CompactSpace X] in
/-- The unitary between the two spaces. -/
lemma exists_unitary (hρ : ∀ x, 0 < ρ x) (h : ν' = ν.withDensity fun x => ENNReal.ofReal (ρ x ^ 2)) :
    ∃ V : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν', ∀ f, V.symm f =ᵐ[ν] fun x => (ρ x : ℂ) * f x := by
  obtain ⟨hac', hac⟩ := ac_iff hρ h
  have hae (p : X → Prop) : (∀ᵐ x ∂ν', p x) ↔ ∀ᵐ x ∂ν, p x :=
    ⟨fun h4 => hac.ae_le h4, fun h4 => hac'.ae_le h4⟩
  have hm : Measurable fun x => (ρ x : ℂ) := (continuous_ofReal.comp ρ.continuous).measurable
  have hmem (f : Lp ℂ 2 ν') : MemLp (fun x => (ρ x : ℂ) * f x) 2 ν :=
    show eLpNorm _ _ _ < ⊤ by
      rw [eLpNorm_change hρ h ((Lp.aestronglyMeasurable f).mono_ac hac)]; exact Lp.eLpNorm_lt_top f
  let T : Lp ℂ 2 ν' →ₗᵢ[ℂ] Lp ℂ 2 ν :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          (hae _).1 (Lp.coeFn_add f g), Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _)]
          with y h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
          (hae _).1 (Lp.coeFn_smul c f), Lp.coeFn_smul c ((hmem f).toLp _)] with y h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring
      norm_map' := fun f => by
        change ‖(hmem f).toLp _‖ = _
        rw [Lp.norm_toLp, eLpNorm_change hρ h ((Lp.aestronglyMeasurable f).mono_ac hac), Lp.norm_def] }
  have hT (f : Lp ℂ 2 ν') : T f =ᵐ[ν] fun x => (ρ x : ℂ) * f x := (hmem f).coeFn_toLp
  have hsurj : Function.Surjective T := fun g => by
    have h1 : (fun x => (ρ x : ℂ) * ((ρ x : ℂ)⁻¹ * g x)) = g := by
      funext x
      rw [mul_inv_cancel_left₀ (ofReal_ne_zero.2 (hρ x).ne')]
    have h2 : MemLp (fun x => (ρ x : ℂ)⁻¹ * g x) 2 ν' :=
      show eLpNorm _ _ _ < ⊤ by
        have h3 : AEStronglyMeasurable (fun x => (ρ x : ℂ)⁻¹ * g x) ν :=
          hm.inv.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
        rw [← eLpNorm_change hρ h h3, h1]
        exact Lp.eLpNorm_lt_top g
    refine ⟨h2.toLp _, Lp.ext ?_⟩
    filter_upwards [hT (h2.toLp _), (hae _).1 h2.coeFn_toLp] with x e1 e2
    rw [e1, e2, mul_inv_cancel_left₀ (ofReal_ne_zero.2 (hρ x).ne')]
  exact ⟨(LinearIsometryEquiv.ofSurjective T hsurj).symm, fun f => hT f⟩

end lp

section area

variable {R : RefSurface} {h h' : SurfMetric R.X} {μ μ' : Measure R.X} {r : R.X → ℝ}

/-- The area measures of two metrics. -/
lemma area_change (hμ : h.IsArea μ) (hμ' : h'.IsArea μ') (hr : Measurable r) (h0 : ∀ x, 0 ≤ r x)
    (hd : ∀ χ, HolChart χ → ∀ x ∈ χ.source, h'.dens χ (χ x) = r x * h.dens χ (χ x)) :
    μ' = μ.withDensity fun x => ENNReal.ofReal (r x) := by
  refine FlatShift.area_unique hμ' fun χ hχ => ?_
  have hS : MeasurableSet χ.source := χ.open_source.measurableSet
  have hc : AEMeasurable χ (μ.restrict χ.source) := χ.continuousOn.aemeasurable hS
  have hf : Measurable fun x => ENNReal.ofReal (r x) := ENNReal.measurable_ofReal.comp hr
  have hc' : AEMeasurable χ ((μ.restrict χ.source).withDensity fun x => ENNReal.ofReal (r x)) :=
    hc.mono_ac (withDensity_absolutelyContinuous _ _)
  have hsm : AEMeasurable (fun z => ENNReal.ofReal (r (χ.symm z))) (volume.restrict χ.target) :=
    hf.comp_aemeasurable (χ.continuousOn_symm.aemeasurable χ.open_target.measurableSet)
  have hdm : AEMeasurable (fun z => ENNReal.ofReal (h.dens χ z)) (volume.restrict χ.target) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((h.smooth χ hχ).continuousOn.aemeasurable χ.open_target.measurableSet)
  rw [restrict_withDensity hS]
  ext B hB
  rw [Measure.map_apply_of_aemeasurable hc' hB, withDensity_apply _ hB]
  have hSe : ∀ᵐ x ∂(μ.restrict χ.source), x ∈ χ.source := ae_restrict_mem hS
  let G : ℂ → ENNReal := B.indicator fun z => ENNReal.ofReal (r (χ.symm z))
  have hG1 {z : ℂ} (hz : z ∈ B) : G z = ENNReal.ofReal (r (χ.symm z)) := indicator_of_mem hz _
  have hG0 {z : ℂ} (hz : z ∉ B) : G z = 0 := indicator_of_notMem hz _
  have hG : AEMeasurable G (volume.restrict χ.target) := hsm.indicator hB
  have hG' : AEMeasurable G ((μ.restrict χ.source).map χ) := by
    rw [hμ χ hχ]
    exact hG.mono_ac (withDensity_absolutelyContinuous _ _)
  have hnB : NullMeasurableSet (χ ⁻¹' B) (μ.restrict χ.source) := hc.nullMeasurable hB
  rw [withDensity_apply₀ _ hnB, ← lintegral_indicator₀ hnB]
  have e1 : ∫⁻ x, (χ ⁻¹' B).indicator (fun x => ENNReal.ofReal (r x)) x ∂(μ.restrict χ.source) =
      ∫⁻ x, G (χ x) ∂(μ.restrict χ.source) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hSe] with x hx
    by_cases hxB : χ x ∈ B
    · rw [indicator_of_mem (show x ∈ χ ⁻¹' B from hxB), hG1 hxB, χ.left_inv hx]
    · rw [indicator_of_notMem (show x ∉ χ ⁻¹' B from hxB), hG0 hxB]
  rw [e1, ← lintegral_map' hG' hc, hμ χ hχ, lintegral_withDensity_eq_lintegral_mul₀ hdm hG,
    ← lintegral_indicator hB]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem χ.open_target.measurableSet] with z hz
  by_cases hzB : z ∈ B
  · have h1 := hd χ hχ _ (χ.map_target hz)
    rw [χ.right_inv hz] at h1
    rw [Pi.mul_apply, hG1 hzB, indicator_of_mem hzB, h1, ENNReal.ofReal_mul (h0 _), mul_comm]
  · rw [Pi.mul_apply, hG0 hzB, indicator_of_notMem hzB, mul_zero]

end area
/-! ### The transfer of ground states -/

section transfer

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [MeasurableSpace X] [BorelSpace X] (M : LineData X) {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F)

/-- `f` is the vector of the section `s` of the lowest level, multiplied by the function `g`. -/
def RepG (g : C(X, ℝ)) (a : closedForms X) (f : M.Space) (s : M.E.ι → X → ℂ) : Prop :=
  M.IsTwisted a s ∧ f =ᵐ[M.ν] fun x => (g x : ℂ) * M.flat s x

/-- The vectors that represent the value and the derivative of a section at `x`, for the metric changed by
the function `g`. -/
def JetG (g : C(X, ℝ)) (a : closedForms X) (i : M.E.ι) (x : X) (u₀ u₁ : M.Space) : Prop :=
  (∃ s, RepG M g a u₀ s) ∧ (∃ s, RepG M g a u₁ s) ∧ ∀ f s, RepG M g a f s →
    ⟪u₀, f⟫_ℂ = s i x ∧ ⟪u₁, f⟫_ℂ = dC (fun z => s i ((M.E.chart i).symm z)) (M.E.chart i x)

/-- The ground states for the metric changed by the function `g`. -/
structure InG (g : C(X, ℝ)) (a : closedForms X) (D : X →₀ ℕ) (N : ℕ) (ψ : F) : Prop where
  sec : ψ ∈ W.sector N
  van : ∀ f, (∀ f' s, RepG M g a f' s → (∀ p, M.VanishTo s p (D p)) → ⟪f', f⟫_ℂ = 0) → W.a f ψ = 0
  jet : ∀ i, ∀ x ∈ (M.E.chart i).source, ∀ u₀ u₁, JetG M g a i x u₀ u₁ → W.a u₁ (W.a u₀ ψ) = 0

variable {M} {g g' k : C(X, ℝ)} {a : closedForms X}

/-- The vectors of the sections multiplied by `g` form a finite-dimensional space. -/
lemma exists_level (hfin : FiniteDimensional ℂ (M.U a)) (hg : ∀ x, 0 < g x) :
    ∃ K : Submodule ℂ M.Space, FiniteDimensional ℂ K ∧ ∀ f, f ∈ K ↔ ∃ s, RepG M g a f s := by
  refine ⟨(M.U a).map ((lpMult M.ν).M g : M.Space →ₗ[ℂ] M.Space), inferInstance, fun f => ?_⟩
  constructor
  · rintro ⟨f₀, hf₀, rfl⟩
    obtain ⟨s, h1, h2⟩ := (Solve.mem_U_iff M a f₀).1 hf₀
    refine ⟨s, h1, ?_⟩
    filter_upwards [lpMult_coe M.ν g f₀, h2] with x e1 e2
    exact e1.trans (by rw [e2])
  · rintro ⟨s, h1, h2⟩
    let k : C(X, ℝ) := inv 1 g fun x => (hg x).ne'
    have hk (x : X) : g x * k x = 1 := mul_one_div_cancel (hg x).ne'
    refine ⟨(lpMult M.ν).M k f, (Solve.mem_U_iff M a _).2 ⟨s, h1, ?_⟩, Lp.ext ?_⟩
    · filter_upwards [lpMult_coe M.ν k f, h2] with x e1 e2
      rw [e1, e2, ← mul_assoc, ← ofReal_mul, mul_comm (k x), hk, ofReal_one, one_mul]
    · filter_upwards [lpMult_coe M.ν g ((lpMult M.ν).M k f), lpMult_coe M.ν k f] with x e1 e2
      exact e1.trans (by rw [e2, ← mul_assoc, ← ofReal_mul, hk, ofReal_one, one_mul])

omit [IsManifold 𝓘(ℂ) ω X] in
lemma RepG.mul {c : ℝ} (hc : c ≠ 0) (hk : ∀ x, k x * g x = c * g' x) {f : M.Space} {s : M.E.ι → X → ℂ}
    (h : RepG M g a f s) : ∃ f', RepG M g' a f' s ∧ (lpMult M.ν).M k f = (c : ℂ) • f' := by
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  refine ⟨(c : ℂ)⁻¹ • (lpMult M.ν).M k f, ⟨h.1, ?_⟩, by rw [smul_inv_smul₀ hc']⟩
  filter_upwards [h.2, lpMult_coe M.ν k f, Lp.coeFn_smul (c : ℂ)⁻¹ ((lpMult M.ν).M k f)] with x e1 e2 e3
  rw [e3, Pi.smul_apply, e2, e1, smul_eq_mul, ← mul_assoc (k x : ℂ), ← ofReal_mul, hk, ofReal_mul,
    ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc', one_mul]

variable {W}

/-- **The transfer.** If `k g = c g'`, the second quantization of the multiplication by `k` maps the ground
states for `g` to ground states for `g'`. -/
theorem InG.transfer (hfin : FiniteDimensional ℂ (M.U a)) (hg : ∀ x, 0 < g x) {c : ℝ} (hc : c ≠ 0)
    (hk1 : ∀ x, |k x| ≤ 1) (hk : ∀ x, k x * g x = c * g' x) {D : X →₀ ℕ} {N : ℕ} {ψ : F}
    (h : InG M W g a D N ψ) : InG M W g' a D N (Lam W (lpMult M.ν) k ψ) := by
  obtain ⟨-, h1, h2, -⟩ := Lam_spec W (lpMult M.ν) hk1
  have hs := (lpMult M.ν).symm k
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  refine ⟨h1.sector N h.sec, fun f hf => ?_, fun i x hx w₀ w₁ hw => ?_⟩
  · rw [h2, h.van, map_zero]
    intro f' s hf' hD
    obtain ⟨f₁, h3, h4⟩ := hf'.mul hc hk
    rw [← hs, h4, inner_smul_left, hf f₁ s h3 hD, mul_zero]
  · obtain ⟨K, hK, hKm⟩ := exists_level (g := g) hfin hg
    have key (w : M.Space) : ∃ v e, (∃ s, RepG M g a v s) ∧ W.a e ψ = 0 ∧ (lpMult M.ν).M k w = (c : ℂ) • v + e ∧
        ∀ f s, RepG M g a f s → ∃ f', RepG M g' a f' s ∧ ⟪v, f⟫_ℂ = ⟪w, f'⟫_ℂ := by
      set T := (lpMult M.ν).M k w
      have he : T - K.starProjection T ∈ Kᗮ := K.sub_starProjection_mem_orthogonal T
      refine ⟨(c : ℂ)⁻¹ • K.starProjection T, T - K.starProjection T, (hKm _).1 (K.smul_mem _
        (K.starProjection_apply_mem T)), h.van _ fun f' s hf' _ =>
          (Submodule.mem_orthogonal _ _).1 he f' ((hKm _).2 ⟨s, hf'⟩), ?_, fun f s hf => ?_⟩
      · rw [smul_inv_smul₀ hc']; abel
      · obtain ⟨f', h3, h4⟩ := hf.mul hc hk
        refine ⟨f', h3, ?_⟩
        have h5 : ⟪K.starProjection T, f⟫_ℂ = ⟪T, f⟫_ℂ := by
          have h6 := (Submodule.mem_orthogonal' _ _).1 he f ((hKm _).2 ⟨s, hf⟩)
          rw [inner_sub_left, sub_eq_zero] at h6
          exact h6.symm
        rw [inner_smul_left, h5, hs, h4, inner_smul_right, map_inv₀, conj_ofReal, inv_mul_cancel_left₀ hc']
    obtain ⟨v₀, e₀, h3, h4, h5, h6⟩ := key w₀
    obtain ⟨v₁, e₁, h3', h4', h5', h6'⟩ := key w₁
    have hj : JetG M g a i x v₀ v₁ := by
      refine ⟨h3, h3', fun f s hf => ?_⟩
      obtain ⟨f', h7, h8⟩ := h6 f s hf
      obtain ⟨f'', h7', h8'⟩ := h6' f s hf
      rw [h8, h8']
      exact ⟨(hw.2.2 f' s h7).1, (hw.2.2 f'' s h7').2⟩
    have h9 := h.jet i x hx v₀ v₁ hj
    have h10 : W.a e₁ (W.a v₀ ψ) = 0 := by
      have h11 := congrArg (fun S : F →L[ℂ] F => S ψ) (W.anti e₁ v₀)
      change W.a e₁ (W.a v₀ ψ) + W.a v₀ (W.a e₁ ψ) = 0 at h11
      rwa [h4', map_zero, add_zero] at h11
    have h12 : W.a ((lpMult M.ν).M k w₀) ψ = conj (c : ℂ) • W.a v₀ ψ := by
      rw [h5, map_add, map_smulₛₗ, add_apply, smul_apply, h4, add_zero]
    have h13 : W.a ((lpMult M.ν).M k w₁) (W.a v₀ ψ) = 0 := by
      rw [h5', map_add, map_smulₛₗ, add_apply, smul_apply, h9, h10, smul_zero, add_zero]
    rw [h2, h2, h12, map_smul, h13, smul_zero, map_zero]

end transfer

/-! ### A Fock representation carried by a unitary -/

section push

variable {E E' F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup E']
  [InnerProductSpace ℂ E'] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

lemma push_word (W : FockRep E F) (V : E ≃ₗᵢ[ℂ] E') (l : List E') :
    (l.map fun f => ContinuousLinearMap.adjoint (W.a (V.symm f))).prod W.vac =
      ((l.map V.symm).map W.cr).prod W.vac := by
  rw [List.map_map]; rfl

/-- The representation `f ↦ a(V⁻¹ f)`. -/
def push (W : FockRep E F) (V : E ≃ₗᵢ[ℂ] E') : FockRep E' F where
  a := W.a.comp (V.symm.toLinearEquiv : E' →ₗ[ℂ] E)
  anti u v := W.anti (V.symm u) (V.symm v)
  car u v := by
    have h := W.car (V.symm u) (V.symm v)
    rw [V.symm.inner_map_map] at h
    exact h
  vac := W.vac
  norm_vac := W.norm_vac
  a_vac f := W.a_vac (V.symm f)
  cyclic := by
    rw [← W.cyclic]
    congr 2
    ext ψ
    constructor
    · rintro ⟨l, rfl⟩
      exact ⟨l.map V.symm, (push_word W V l).symm⟩
    · rintro ⟨l, rfl⟩
      refine ⟨l.map V, (push_word W V _).trans ?_⟩
      simp [Function.comp_def]
      rfl

lemma push_a (W : FockRep E F) (V : E ≃ₗᵢ[ℂ] E') (f : E') : (push W V).a f = W.a (V.symm f) := rfl

lemma push_sector (W : FockRep E F) (V : E ≃ₗᵢ[ℂ] E') (n : ℕ) : (push W V).sector n = W.sector n := by
  have h : {ψ | ∃ l : List E', l.length = n ∧ ψ = (l.map (push W V).cr).prod (push W V).vac} =
      {ψ | ∃ l : List E, l.length = n ∧ ψ = (l.map W.cr).prod W.vac} := by
    ext ψ
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l.map V.symm, by simpa using hl, push_word W V l⟩
    · rintro ⟨l, hl, rfl⟩
      refine ⟨l.map V, by simpa using hl, ((push_word W V _).trans ?_).symm⟩
      simp [Function.comp_def]
  rw [FockRep.sector, FockRep.sector, h]

lemma rep_ext {W W' : FockRep E F} (h : W.a = W'.a) (h' : W.vac = W'.vac) : W = W' := by
  obtain ⟨⟨a, _, _⟩, v, _, _, _⟩ := W
  obtain ⟨⟨a', _, _⟩, v', _, _, _⟩ := W'
  change a = a' at h
  change v = v' at h'
  subst h
  subst h'
  rfl

lemma push_refl (W : FockRep E F) (V : E ≃ₗᵢ[ℂ] E) (hV : ∀ f, V.symm f = f) : push W V = W :=
  rep_ext (LinearMap.ext fun f => by rw [push_a, hV]) rfl

end push
/-! ### The path of metrics -/

section path

variable {R : RefSurface} {A : ℝ}

/-- The lowest level is finite dimensional, for every `L`. -/
lemma finite_level (M : MagLine R A) (a : closedForms R.X) : FiniteDimensional ℂ (M.U a) := by
  obtain ⟨T⟩ := M.toLineData.exists_twist a
  have hw : T.M'.w.CurvIn (M.h.scale (1 ^ 2) (by norm_num)) (M.L ^ 2) (M.L ^ 2) := fun i z hz => by
    have h := T.curv _ 1 1 M.curv i z hz
    change 1 * (M.L ^ 2 * M.h.dens _ z) ≤ _ ∧ _ ≤ 1 * (M.L ^ 2 * M.h.dens _ z) at h
    change M.L ^ 2 * (1 ^ 2 * M.h.dens _ z) ≤ _ ∧ _ ≤ M.L ^ 2 * (1 ^ 2 * M.h.dens _ z)
    simpa only [one_mul, one_pow] using h
  obtain ⟨C, hC⟩ := exists_sup_le M.isArea M.geom (L := 1) (by norm_num) le_rfl T.M'.w hw
    (r := M.L ^ 2 / (2 * Real.pi)) (div_pos (pow_pos M.L_pos 2) (by positivity))
  refine Solve.finite_U M.toLineData a T (OfLine.finite_of_bound T.M'.w M.ν (C := C) fun s x => ?_)
  rw [M.ν_eq]
  exact hC s x

variable (p : MetricPath R A) (s₀ : unitInterval)

/-- The ratio of the densities of two metrics on the path. -/
def densRatio (q : unitInterval × R.X) : ℝ :=
  (p.h q.1).dens (chartAt ℂ q.2) (chartAt ℂ q.2 q.2) / (p.h s₀).dens (chartAt ℂ q.2) (chartAt ℂ q.2 q.2)

/-- The ratio of the weights of the line. -/
def weightRatio (q : unitInterval × R.X) : ℝ :=
  (p.w q.1).w (p.j q.2) q.2 / (p.w s₀).w (p.j q.2) q.2

lemma dens_pos (s : unitInterval) {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {x : R.X}
    (hx : x ∈ χ.source) : 0 < (p.h s).dens χ (χ x) := (p.h s).pos χ hχ _ (χ.map_source hx)

lemma densRatio_pos (q : unitInterval × R.X) : 0 < densRatio p s₀ q :=
  div_pos (dens_pos p _ (holChart_chartAt q.2) (mem_chart_source ℂ q.2))
    (dens_pos p _ (holChart_chartAt q.2) (mem_chart_source ℂ q.2))

lemma weightRatio_pos (q : unitInterval × R.X) : 0 < weightRatio p s₀ q :=
  div_pos ((p.w _).pos _ _ (p.j_mem q.2)) ((p.w _).pos _ _ (p.j_mem q.2))

lemma densRatio_eq (s : unitInterval) {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {x : R.X}
    (hx : x ∈ χ.source) : (p.h s).dens χ (χ x) = densRatio p s₀ (s, x) * (p.h s₀).dens χ (χ x) := by
  have h (s : unitInterval) := (p.h s).change χ (chartAt ℂ x) hχ (holChart_chartAt x) x
    ⟨hx, mem_chart_source ℂ x⟩
  have h1 := (dens_pos p s₀ (holChart_chartAt x) (mem_chart_source ℂ x)).ne'
  rw [h s, h s₀, densRatio, ← mul_assoc, div_mul_cancel₀ _ h1]

lemma weightRatio_eq (s : unitInterval) (i : p.E.ι) {x : R.X} (hx : x ∈ (p.E.chart i).source) :
    (p.w s).w i x = weightRatio p s₀ (s, x) * (p.w s₀).w i x := by
  have h (s : unitInterval) := (p.w s).change (p.j x) i x ⟨p.j_mem x, hx⟩
  have h1 := ((p.w s₀).pos _ _ (p.j_mem x)).ne'
  rw [h s, h s₀, weightRatio, ← mul_assoc, div_mul_cancel₀ _ h1]

lemma continuousAt_pair {f : unitInterval × ℂ → ℝ} {χ : OpenPartialHomeomorph R.X ℂ}
    (hf : ContinuousOn f (univ ×ˢ χ.target)) {u : unitInterval × R.X → unitInterval} (hu : Continuous u)
    {q : unitInterval × R.X} (hq : q.2 ∈ χ.source) : ContinuousAt (fun q => f (u q, χ q.2)) q := by
  have h1 : ContinuousAt f (u q, χ q.2) :=
    hf.continuousAt ((isOpen_univ.prod χ.open_target).mem_nhds ⟨mem_univ _, χ.map_source hq⟩)
  have h2 : ContinuousAt (fun q : unitInterval × R.X => (u q, χ q.2)) q :=
    hu.continuousAt.prodMk ((χ.continuousAt hq).comp continuous_snd.continuousAt)
  exact ContinuousAt.comp (g := f) (f := fun q : unitInterval × R.X => (u q, χ q.2)) h1 h2

lemma densRatio_continuous : Continuous (densRatio p s₀) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  have hχ := holChart_chartAt q.2
  have hq := mem_chart_source ℂ q.2
  set χ := chartAt ℂ q.2
  have h1 := continuousAt_pair (p.h_cont χ hχ) (u := Prod.fst) continuous_fst hq
  have h2 := continuousAt_pair (p.h_cont χ hχ) (u := fun _ => s₀) continuous_const hq
  refine (h1.div h2 (dens_pos p s₀ hχ hq).ne').congr ?_
  filter_upwards [continuous_snd.continuousAt.eventually (χ.open_source.mem_nhds hq)] with q' hq'
  change (p.h q'.1).dens χ (χ q'.2) / (p.h s₀).dens χ (χ q'.2) = _
  rw [densRatio_eq p s₀ q'.1 hχ hq', mul_div_cancel_right₀ _ (dens_pos p s₀ hχ hq').ne']

lemma weightRatio_continuous : Continuous (weightRatio p s₀) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  obtain ⟨i, hq⟩ := p.E.cover q.2
  have h1 := continuousAt_pair (p.w_cont i) (u := Prod.fst) continuous_fst hq
  have h2 := continuousAt_pair (p.w_cont i) (u := fun _ => s₀) continuous_const hq
  have h0 : (p.w s₀).w i ((p.E.chart i).symm (p.E.chart i q.2)) ≠ 0 := by
    rw [(p.E.chart i).left_inv hq]; exact ((p.w s₀).pos i _ hq).ne'
  refine (h1.div h2 h0).congr ?_
  filter_upwards [continuous_snd.continuousAt.eventually ((p.E.chart i).open_source.mem_nhds hq)] with q' hq'
  change (p.w q'.1).w i ((p.E.chart i).symm (p.E.chart i q'.2)) /
    (p.w s₀).w i ((p.E.chart i).symm (p.E.chart i q'.2)) = _
  rw [(p.E.chart i).left_inv hq', weightRatio_eq p s₀ q'.1 i hq',
    mul_div_cancel_right₀ _ ((p.w s₀).pos i _ hq').ne']

/-- The square root of the ratio of the measures. -/
def rho (s : unitInterval) : C(R.X, ℝ) :=
  ⟨fun x => √(densRatio p s₀ (s, x)), ((densRatio_continuous p s₀).comp (by fun_prop)).sqrt⟩

/-- The factor between the vectors of a section for the two metrics. -/
def fac : C(unitInterval × R.X, ℝ) :=
  ⟨fun q => √(densRatio p s₀ q * weightRatio p s₀ q),
    ((densRatio_continuous p s₀).mul (weightRatio_continuous p s₀)).sqrt⟩

lemma fac_pos (q : unitInterval × R.X) : 0 < fac p s₀ q :=
  Real.sqrt_pos.2 (mul_pos (densRatio_pos p s₀ q) (weightRatio_pos p s₀ q))

lemma rho_pos (s : unitInterval) (x : R.X) : 0 < rho p s₀ s x := Real.sqrt_pos.2 (densRatio_pos p s₀ _)

lemma densRatio_self (x : R.X) : densRatio p s₀ (s₀, x) = 1 :=
  div_self (dens_pos p s₀ (holChart_chartAt x) (mem_chart_source ℂ x)).ne'

lemma weightRatio_self (x : R.X) : weightRatio p s₀ (s₀, x) = 1 :=
  div_self ((p.w s₀).pos _ _ (p.j_mem x)).ne'

lemma rho_self (x : R.X) : rho p s₀ s₀ x = 1 := by
  change √(densRatio p s₀ (s₀, x)) = 1
  rw [densRatio_self, Real.sqrt_one]

lemma fac_self (x : R.X) : fac p s₀ (s₀, x) = 1 := by
  change √(densRatio p s₀ (s₀, x) * weightRatio p s₀ (s₀, x)) = 1
  rw [densRatio_self, weightRatio_self, one_mul, Real.sqrt_one]

lemma fac_eq (s : unitInterval) (x : R.X) :
    rho p s₀ s x * √((p.w s).w (p.j x) x) = fac p s₀ (s, x) * √((p.w s₀).w (p.j x) x) := by
  change √(densRatio p s₀ (s, x)) * _ = √(densRatio p s₀ (s, x) * weightRatio p s₀ (s, x)) * _
  rw [weightRatio_eq p s₀ s (p.j x) (p.j_mem x), Real.sqrt_mul (weightRatio_pos p s₀ _).le,
    Real.sqrt_mul (densRatio_pos p s₀ _).le, mul_assoc]

/-- The one-particle measures on the path. -/
lemma nu_eq (s : unitInterval) : (p.line s).ν =
    (p.line s₀).ν.withDensity fun x => ENNReal.ofReal (rho p s₀ s x ^ 2) := by
  have h1 : p.area s = (p.area s₀).withDensity fun x => ENNReal.ofReal (densRatio p s₀ (s, x)) :=
    area_change (p.isArea s₀) (p.isArea s) ((densRatio_continuous p s₀).comp (by fun_prop)).measurable
      (fun x => (densRatio_pos p s₀ _).le) fun χ hχ x hx => densRatio_eq p s₀ s hχ hx
  have h2 (x : R.X) : rho p s₀ s x ^ 2 = densRatio p s₀ (s, x) := Real.sq_sqrt (densRatio_pos p s₀ _).le
  simp only [h2]
  change ENNReal.ofReal (p.L ^ 2 / (2 * Real.pi)) • p.area s =
    (ENNReal.ofReal (p.L ^ 2 / (2 * Real.pi)) • p.area s₀).withDensity _
  rw [withDensity_smul_measure, ← h1]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

lemma mem_orth {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S : Set E) (f : E) :
    f ∈ (Submodule.span ℂ S)ᗮ ↔ ∀ u ∈ S, ⟪u, f⟫_ℂ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h u hu => h u (Submodule.subset_span hu), fun h u hu => ?_⟩
  induction hu using Submodule.span_induction with
  | mem u hu => exact h u hu
  | zero => exact inner_zero_left _
  | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
  | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]

/-- **The ground space** at the point `s` of the path, in the one-particle space at `s₀`. -/
theorem mem_ground_iff (W : FockRep (p.line s₀).Space F) (s : unitInterval)
    (V : (p.line s₀).Space ≃ₗᵢ[ℂ] (p.line s).Space)
    (hV : ∀ f, V.symm f =ᵐ[(p.line s₀).ν] fun x => (rho p s₀ s x : ℂ) * f x)
    (a : closedForms R.X) (D : R.X →₀ ℕ) (N : ℕ) (ψ : F) :
    ψ ∈ (p.line s).ground (push W V) a D N ↔
      InG (p.line s₀).toLineData W ((fac p s₀).curry s) a D N ψ := by
  obtain ⟨hac', hac⟩ := ac_iff (rho_pos p s₀ s) (nu_eq p s₀ s)
  have hflat (σ : p.E.ι → R.X → ℂ) (x : R.X) : (rho p s₀ s x : ℂ) * (p.line s).flat σ x =
      ((fac p s₀).curry s x : ℂ) * (p.line s₀).flat σ x := by
    change (rho p s₀ s x : ℂ) * ((√((p.w s).w (p.j x) x) : ℂ) * σ (p.j x) x) =
      (fac p s₀ (s, x) : ℂ) * ((√((p.w s₀).w (p.j x) x) : ℂ) * σ (p.j x) x)
    rw [← mul_assoc, ← mul_assoc, ← ofReal_mul, ← ofReal_mul, fac_eq]
  have hrep (f : (p.line s).Space) (σ : p.E.ι → R.X → ℂ) : (p.line s).Rep a f σ ↔
      RepG (p.line s₀).toLineData ((fac p s₀).curry s) a (V.symm f) σ := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      filter_upwards [hV f, hac.ae_le h2] with x e1 e2
      rw [e1, e2, hflat]
    · rintro ⟨h1, h2⟩
      refine ⟨h1, hac'.ae_le ?_⟩
      filter_upwards [hV f, h2] with x e1 e2
      rw [e1, ← hflat] at e2
      exact mul_left_cancel₀ (ofReal_ne_zero.2 (rho_pos p s₀ s x).ne') e2
  have hU (f : (p.line s).Space) : f ∈ (p.line s).U a ↔
      ∃ σ, RepG (p.line s₀).toLineData ((fac p s₀).curry s) a (V.symm f) σ := by
    rw [Solve.mem_U_iff]
    exact exists_congr fun σ => hrep f σ
  have hjet (i : p.E.ι) (x : R.X) (u₀ u₁ : (p.line s).Space) : (p.line s).IsJet a i x u₀ u₁ ↔
      JetG (p.line s₀).toLineData ((fac p s₀).curry s) a i x (V.symm u₀) (V.symm u₁) := by
    refine and_congr (hU u₀) (and_congr (hU u₁) ⟨fun h f σ hf => ?_, fun h f σ hf => ?_⟩)
    · have h1 := h (V f) σ ((hrep _ σ).2 (by rwa [V.symm_apply_apply]))
      rwa [← V.symm.inner_map_map, ← V.symm.inner_map_map u₁, V.symm_apply_apply] at h1
    · have h1 := h (V.symm f) σ ((hrep f σ).1 hf)
      rwa [V.symm.inner_map_map, V.symm.inner_map_map] at h1
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by rwa [push_sector] at h1, fun f hf => ?_, fun i x hx u₀ u₁ hu => ?_⟩
    · have h4 := h2 (V f) ((mem_orth _ _).2 ?_)
      · rwa [push_a, V.symm_apply_apply] at h4
      · rintro f' ⟨σ, hσ, hD⟩
        rw [← V.symm.inner_map_map, V.symm_apply_apply]
        exact hf _ σ ((hrep f' σ).1 hσ) hD
    · have h4 := h3 i x hx (V u₀) (V u₁) ((hjet i x _ _).2 (by
        rwa [V.symm_apply_apply, V.symm_apply_apply]))
      rwa [push_a, push_a, V.symm_apply_apply, V.symm_apply_apply] at h4
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by rwa [push_sector], fun f hf => h2 _ fun f' σ hσ hD => ?_, fun i x hx u₀ u₁ hu =>
      h3 i x hx _ _ ((hjet i x u₀ u₁).1 hu)⟩
    change ⟪f', V.symm f⟫_ℂ = 0
    rw [← V.inner_map_map, V.apply_symm_apply]
    exact (mem_orth _ _).1 hf _ ⟨σ, (hrep _ σ).2 (by rwa [V.symm_apply_apply]), hD⟩

/-- The ground space is closed. -/
lemma ground_closed {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] (M : LineData X)
    (W : FockRep M.Space F) (a : closedForms X) (D : X →₀ ℕ) (N : ℕ) :
    IsClosed (M.ground W a D N : Set F) := by
  refine isClosed_of_closure_subset fun ψ hψ => ⟨?_, fun f hf => ?_, fun i x hx u₀ u₁ hu => ?_⟩
  · exact closure_minimal (t := (W.sector N : Set F)) (fun φ h => h.1) (sector_closed W N) hψ
  · exact closure_minimal (t := {φ | W.a f φ = 0}) (fun φ h => h.2.1 f hf)
      (isClosed_eq (W.a f).continuous continuous_const) hψ
  · exact closure_minimal (t := {φ | W.a u₁ (W.a u₀ φ) = 0}) (fun φ h => h.2.2 i x hx u₀ u₁ hu)
      (isClosed_eq ((W.a u₁).continuous.comp (W.a u₀).continuous) continuous_const) hψ

lemma chern_comp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : V → F →L[ℂ] F}
    (hΦ : Differentiable ℝ Φ) (v u u' : V) :
    chern (fun t : ℝ × ℝ => Φ (v + t.1 • u + t.2 • u')) 0 (1, 0) (0, 1) = (I / (2 * Real.pi)) •
      (Φ v * (fderiv ℝ Φ v u * fderiv ℝ Φ v u' - fderiv ℝ Φ v u' * fderiv ℝ Φ v u) * Φ v) := by
  let ℓ : ℝ × ℝ →L[ℝ] V := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight u'
  have hv : v + (0 : ℝ × ℝ).1 • u + (0 : ℝ × ℝ).2 • u' = v := by simp
  have h1 : HasFDerivAt (fun t : ℝ × ℝ => v + t.1 • u + t.2 • u') ℓ 0 := by
    have h2 := ℓ.hasFDerivAt (x := 0) |>.const_add v
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    change v + t.1 • u + t.2 • u' = v + (t.1 • u + t.2 • u')
    abel
  have h3 : HasFDerivAt (fun t : ℝ × ℝ => Φ (v + t.1 • u + t.2 • u')) ((fderiv ℝ Φ v).comp ℓ) 0 := by
    refine HasFDerivAt.comp (g := Φ) (f := fun t : ℝ × ℝ => v + t.1 • u + t.2 • u') 0 ?_ h1
    rw [hv]
    exact (hΦ v).hasFDerivAt
  have h4 : ℓ (1, 0) = u := by simp [ℓ]
  have h5 : ℓ (0, 1) = u' := by simp [ℓ]
  simp only [chern, curvature, h3.fderiv, ContinuousLinearMap.comp_apply, h4, h5, hv]

end path
end Stretch

open Stretch in
/-- **Continuity along the path.** The one-particle spaces of the lines are identified so that all lines act
on the same Fock space. If the ground projection is smooth in the flux at one point `s₀` of the path, the
projections and the curvatures are continuous in the flux and in the metric. -/
theorem MetricPath.exists_reps {R : RefSurface} {A : ℝ} (p : MetricPath R A) (s₀ : unitInterval) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep (p.line s₀).Space F) :
    ∃ W' : ∀ s, FockRep (p.line s).Space F, W' s₀ = W ∧
      ∀ (N : ℕ) (a : closedForms R.X) (D : R.X →₀ ℕ) {n : ℕ} (b : Fin n → closedForms R.X),
        ContDiff ℝ ∞ (fun t : Fin n → ℝ => (p.line s₀).P W (a + ∑ i, t i • b i) D N) →
        Continuous (fun q : unitInterval × (Fin n → ℝ) =>
          (p.line q.1).P (W' q.1) (a + ∑ i, q.2 i • b i) D N) ∧
        ∀ i i', Continuous fun q : unitInterval × (Fin n → ℝ) =>
          (p.line q.1).chernAt (W' q.1) N (a + ∑ l, q.2 l • b l) D (b i) (b i') := by
  choose V hV using fun s => exists_unitary (rho_pos p s₀ s) (nu_eq p s₀ s)
  have hrefl (f : (p.line s₀).Space) : (V s₀).symm f = f := by
    refine Lp.ext ?_
    filter_upwards [hV s₀ f] with x e1
    rw [e1, rho_self, ofReal_one, one_mul]
  have hW : push W (V s₀) = W := push_refl W (V s₀) hrefl
  refine ⟨fun s => push W (V s), hW, fun N a D n b hP => ?_⟩
  -- the factor is bounded above and below
  have hne : Nonempty R.X := ConnectedSpace.toNonempty
  obtain ⟨qlo, -, hlo⟩ := isCompact_univ.exists_isMinOn univ_nonempty (fac p s₀).continuous.continuousOn
  obtain ⟨qhi, -, hhi⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (fac p s₀).continuous.continuousOn
  set lo := fac p s₀ qlo with hlo'
  set hi := fac p s₀ qhi with hhi'
  have h1 (s : unitInterval) (x : R.X) : lo ≤ fac p s₀ (s, x) := hlo (mem_univ _)
  have h2 (s : unitInterval) (x : R.X) : fac p s₀ (s, x) ≤ hi := hhi (mem_univ _)
  have h0 : 0 < lo := fac_pos p s₀ _
  have h0' : 0 < hi := fac_pos p s₀ _
  let μ (s : unitInterval) : C(R.X, ℝ) := ContinuousMap.const R.X hi⁻¹ * (fac p s₀).curry s
  have hμ_apply (s : unitInterval) (x : R.X) : μ s x = hi⁻¹ * fac p s₀ (s, x) := rfl
  have hμ : Continuous μ := continuous_const.mul (fac p s₀).curry.continuous
  have hκ : 0 < lo / hi := div_pos h0 h0'
  have hμ1 (s : unitInterval) (x : R.X) : lo / hi ≤ μ s x := by
    rw [hμ_apply, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (h1 s x) (inv_pos.2 h0').le
  have hμ2 (s : unitInterval) (x : R.X) : μ s x ≤ 1 := by
    rw [hμ_apply, ← div_eq_inv_mul]
    exact (div_le_one h0').2 (h2 s x)
  have hμ0 (s : unitInterval) (x : R.X) : 0 < μ s x := hκ.trans_le (hμ1 s x)
  set m := lpMult (p.line s₀).ν with hm
  let Y (s : unitInterval) : F →L[ℂ] F := Lam W m (μ s) * (W.sector N).starProjection
  have hY : Continuous Y := Lam_continuous W m hμ hκ hμ1 hμ2 N
  have hYψ (s : unitInterval) {ψ : F} (hψ : ψ ∈ W.sector N) : Y s ψ = Lam W m (μ s) ψ :=
    congrArg (Lam W m (μ s)) (Submodule.starProjection_eq_self_iff.2 hψ)
  -- the ground spaces are the images of one of them
  have hcl (s : unitInterval) (c : closedForms R.X) :
      ((p.line s).ground (push W (V s)) c D N).topologicalClosure = (p.line s).ground (push W (V s)) c D N :=
    (ground_closed _ _ _ _ _).submodule_topologicalClosure_eq
  have himage (s : unitInterval) (c : closedForms R.X) (φ : F) :
      φ ∈ (p.line s).ground (push W (V s)) c D N ↔ ∃ ψ ∈ (p.line s₀).ground W c D N, Y s ψ = φ := by
    have hfin := finite_level (p.line s₀) c
    have hG (ψ : F) : ψ ∈ (p.line s₀).ground W c D N ↔
        InG (p.line s₀).toLineData W ((fac p s₀).curry s₀) c D N ψ := by
      rw [← mem_ground_iff p s₀ W s₀ (V s₀) (hV s₀), hW]
    have hG' := mem_ground_iff p s₀ W s (V s) (hV s) c D N
    constructor
    · intro hφ
      have h3 := (hG' φ).1 hφ
      let k : C(R.X, ℝ) := inv (lo / hi) (μ s) fun x => (hμ0 s x).ne'
      have hk1 (x : R.X) : |k x| ≤ 1 := by
        change |lo / hi / μ s x| ≤ 1
        rw [abs_of_pos (div_pos hκ (hμ0 s x)), div_le_one (hμ0 s x)]
        exact hμ1 s x
      have hk (x : R.X) : k x * (fac p s₀).curry s x = lo * (fac p s₀).curry s₀ x := by
        change lo / hi / (hi⁻¹ * fac p s₀ (s, x)) * fac p s₀ (s, x) = lo * fac p s₀ (s₀, x)
        rw [fac_self]
        have := (fac_pos p s₀ (s, x)).ne'
        field_simp
      have h4 := h3.transfer (g' := (fac p s₀).curry s₀) (k := k) hfin (fun x => fac_pos p s₀ _) h0.ne' hk1 hk
      have hc : ((lo / hi : ℝ) : ℂ) ^ N ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hκ.ne')
      refine ⟨(((lo / hi : ℝ) : ℂ) ^ N)⁻¹ • Lam W m k φ, Submodule.smul_mem _ _ ((hG _).2 h4), ?_⟩
      have h5 : μ s * k = ContinuousMap.const R.X (lo / hi) := by
        ext x
        exact mul_div_cancel₀ _ (hμ0 s x).ne'
      have h6 := Lam_mul W m (abs_le_of hκ (hμ1 s) (hμ2 s)) hk1 φ
      rw [h5, Lam_const W m (fun x => (abs_of_pos hκ).le.trans ((hμ1 s x).trans (hμ2 s x))) h3.sec] at h6
      rw [map_smul, hYψ s h4.sec, ← h6, inv_smul_smul₀ hc]
    · rintro ⟨ψ, hψ, rfl⟩
      have h3 := (hG ψ).1 hψ
      rw [hYψ s h3.sec]
      refine (hG' _).2 (h3.transfer (k := μ s) (c := hi⁻¹) hfin (fun x => fac_pos p s₀ _) (inv_ne_zero h0'.ne')
        (abs_le_of hκ (hμ1 s) (hμ2 s)) fun x => ?_)
      change hi⁻¹ * fac p s₀ (s, x) * fac p s₀ (s₀, x) = hi⁻¹ * fac p s₀ (s, x)
      rw [fac_self, mul_one]
  -- the projections
  let P₀ (t : Fin n → ℝ) : F →L[ℂ] F := (p.line s₀).P W (a + ∑ i, t i • b i) D N
  have hP₀ (t : Fin n → ℝ) : IsStarProjection (P₀ t) := isStarProjection_starProjection
  have hP₀m (t : Fin n → ℝ) (ψ : F) : P₀ t ψ = ψ ↔ ψ ∈ (p.line s₀).ground W (a + ∑ i, t i • b i) D N := by
    have h3 := hcl s₀ (a + ∑ i, t i • b i)
    rw [hW] at h3
    refine Submodule.starProjection_eq_self_iff.trans ?_
    rw [h3]
  have hu (s : unitInterval) (t : Fin n → ℝ) : IsUnit (core (Y s) (P₀ t)) := by
    refine core_isUnit (hP₀ t) (pow_pos hκ N) fun ψ hψ => ?_
    have h3 : ψ ∈ W.sector N := ((hP₀m t ψ).1 hψ).1
    rw [hYψ s h3]
    exact Lam_lower W m hκ (hμ1 s) (hμ2 s) h3
  have hPs (s : unitInterval) (t : Fin n → ℝ) :
      (p.line s).P (push W (V s)) (a + ∑ i, t i • b i) D N = proj (Y s) (P₀ t) := by
    refine starProjection_eq (hP₀ t) (hu s t) _ fun φ => ?_
    rw [hcl, himage]
    exact exists_congr fun ψ => and_congr_left fun _ => (hP₀m t ψ).symm
  obtain ⟨c1, c2, c3⟩ := family_continuous hP hY hu
  refine ⟨?_, fun i i' => ?_⟩
  · exact c1.congr fun q => (hPs q.1 q.2).symm
  · have hchern (q : unitInterval × (Fin n → ℝ)) :
        (p.line q.1).chernAt (push W (V q.1)) N (a + ∑ l, q.2 l • b l) D (b i) (b i') =
          chern (fun t : ℝ × ℝ => proj (Y q.1) (P₀ (q.2 + t.1 • Pi.single i 1 + t.2 • Pi.single i' 1)))
            0 (1, 0) (0, 1) := by
      rw [LineData.chernAt]
      congr 1
      funext t
      rw [← hPs]
      congr 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib, Pi.single_apply,
        mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_assoc]
    have h5 (q : unitInterval × (Fin n → ℝ)) := chern_comp (c2 q.1) q.2 (Pi.single i 1) (Pi.single i' 1)
    have h6 (v : Fin n → ℝ) : Continuous fun q : unitInterval × (Fin n → ℝ) =>
        fderiv ℝ (fun t => proj (Y q.1) (P₀ t)) q.2 v := c3.clm_apply continuous_const
    exact (((c1.mul (((h6 _).mul (h6 _)).sub ((h6 _).mul (h6 _)))).mul c1).const_smul
      (I / (2 * Real.pi))).congr fun q => ((hchern q).trans (h5 q)).symm

end LaughlinBerry
