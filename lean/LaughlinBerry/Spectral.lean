-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Net
public import LaughlinBerry.Weights

@[expose] public section

/-!
# Time averages that generate the transport of ground states

`H` is a bounded self-adjoint operator, `S` a closed subspace that `H` preserves, and `P` the projection
to a subspace of `S` on which `H = e`, with a gap `δ` above `e` in the rest of `S`. The weights `w`, `W`,
`f` are those of `exists_weights`.
-/

open MeasureTheory Set Complex
open scoped InnerProductSpace

noncomputable section

namespace LaughlinBerry

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The operator and its adjoint map `S` to `S`. -/
def Keeps (S : Submodule ℂ F) (A : F →L[ℂ] F) : Prop :=
  ∀ ψ ∈ S, A ψ ∈ S ∧ ContinuousLinearMap.adjoint A ψ ∈ S

/-- `P` is the orthogonal projection to a subspace of `S` on which `H = e`, with the gap `δ` above. -/
structure Gapped (S : Submodule ℂ F) (H P : F →L[ℂ] F) (e δ : ℝ) : Prop where
  closed : IsClosed (S : Set F)
  sa : IsSelfAdjoint H
  keeps : Keeps S H
  proj : IsStarProjection P
  sub : ∀ ψ, P ψ ∈ S
  eig : H * P = (e : ℂ) • P
  gap : ∀ ψ ∈ S, P ψ = 0 → (e + δ) * ‖ψ‖ ^ 2 ≤ (⟪ψ, H ψ⟫_ℂ).re

variable {S : Submodule ℂ F} {H P T : F →L[ℂ] F} {e δ : ℝ} {M : ℕ → ℝ} {w W f : ℝ → ℂ}

namespace Spectral

/-! ### Exponentials and weighted integrals of exponentials -/

/-- If `A X = X B` then `exp A X = X exp B`. -/
theorem exp_intertwine {A B X : F →L[ℂ] F} (h : A * X = X * B) :
    NormedSpace.exp A * X = X * NormedSpace.exp B := by
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mul_right X
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).mul_left X
  refine h1.unique ?_
  convert h2 using 2 with n
  have h3 : SemiconjBy X (B ^ n) (A ^ n) := SemiconjBy.pow_right (show X * B = A * X from h.symm) n
  rw [smul_mul_assoc, mul_smul_comm, h3.eq]

/-- The exponential of a scalar multiple, on a vector of operators that `A` maps to a multiple. -/
theorem exp_smul_intertwine {A B X : F →L[ℂ] F} (h : A * X = X * B) (z : ℂ) :
    NormedSpace.exp (z • A) * X = X * NormedSpace.exp (z • B) :=
  exp_intertwine (by rw [smul_mul_assoc, h, mul_smul_comm])

theorem exp_smul_one (c : ℂ) :
    NormedSpace.exp (c • (1 : F →L[ℂ] F)) = exp c • (1 : F →L[ℂ] F) := by
  have h := NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := F →L[ℂ] F) c
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
  rw [← h, Complex.exp_eq_exp_ℂ]

theorem exp_eig {A X : F →L[ℂ] F} {c : ℂ} (h : A * X = c • X) (z : ℂ) :
    NormedSpace.exp (z • A) * X = exp (z * c) • X := by
  have h1 : A * X = X * (c • 1) := by rw [h, mul_smul_comm, mul_one]
  rw [exp_smul_intertwine h1, smul_smul, exp_smul_one, mul_smul_comm, mul_one]

theorem exp_eig' {A X : F →L[ℂ] F} {c : ℂ} (h : X * A = c • X) (z : ℂ) :
    X * NormedSpace.exp (z • A) = exp (z * c) • X := by
  have h1 : (c • 1) * X = X * A := by rw [h, smul_mul_assoc, one_mul]
  rw [← exp_smul_intertwine h1, smul_smul, exp_smul_one, smul_mul_assoc, one_mul]

/-- Shift of the operator by a scalar. -/
theorem exp_shift (A : F →L[ℂ] F) (c z : ℂ) :
    NormedSpace.exp (z • (A - c • 1)) = exp (-(z * c)) • NormedSpace.exp (z • A) := by
  let _ : NormedAlgebra ℚ (F →L[ℂ] F) := NormedAlgebra.restrictScalars ℚ ℂ (F →L[ℂ] F)
  have h1 : z • (A - c • (1 : F →L[ℂ] F)) = z • A + (-(z * c)) • (1 : F →L[ℂ] F) := by
    rw [smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
  have h2 : Commute (z • A) ((-(z * c)) • (1 : F →L[ℂ] F)) :=
    (Commute.one_right _).smul_right _
  rw [h1, NormedSpace.exp_add_of_commute h2, exp_smul_one, mul_smul_comm, mul_one]

theorem spectrum_real {A : F →L[ℂ] F} (hA : IsSelfAdjoint A) (z : spectrum ℂ A) :
    (z : ℂ) = ((z : ℂ).re : ℂ) := hA.mem_spectrum_eq_re z.2

/-- The function `exp (i t σ z)` on the spectrum. -/
def wave (A : F →L[ℂ] F) (σ : ℝ) (t : ℝ) : C(spectrum ℂ A, ℂ) :=
  ⟨fun z => exp (I * t * σ * z), by fun_prop⟩

omit [CompleteSpace F] in
theorem wave_continuous (A : F →L[ℂ] F) (σ : ℝ) : Continuous (wave A σ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun q : ℝ × spectrum ℂ A => exp (I * q.1 * σ * q.2)
  fun_prop

theorem wave_norm {A : F →L[ℂ] F} (hA : IsSelfAdjoint A) (σ t : ℝ) : ‖wave A σ t‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro z
  change ‖exp (I * t * σ * z)‖ ≤ 1
  rw [spectrum_real hA z, Complex.norm_exp]
  simp

theorem cfcHom_wave {A : F →L[ℂ] F} (hA : IsSelfAdjoint A) (σ t : ℝ) :
    cfcHom (R := ℂ) hA.isStarNormal (wave A σ t) = NormedSpace.exp ((I * t * σ) • A) := by
  let _ : NormedAlgebra ℚ (F →L[ℂ] F) := NormedAlgebra.restrictScalars ℚ ℂ (F →L[ℂ] F)
  have h1 : wave A σ t =
      NormedSpace.exp ((I * t * σ) • (ContinuousMap.id ℂ).restrict (spectrum ℂ A)) := by
    ext z
    have h2 := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ z)
      (ContinuousMap.evalCLM ℂ z).continuous
      ((I * t * σ) • (ContinuousMap.id ℂ).restrict (spectrum ℂ A))
    change exp (I * t * σ * z) = ContinuousMap.evalAlgHom ℂ ℂ z _
    rw [h2, Complex.exp_eq_exp_ℂ]
    rfl
  have h3 := NormedSpace.map_exp (cfcHom (R := ℂ) hA.isStarNormal)
    (cfcHom_continuous hA.isStarNormal)
    ((I * t * σ) • (ContinuousMap.id ℂ).restrict (spectrum ℂ A))
  rw [h1, h3, map_smul, cfcHom_id]

theorem norm_exp_le {A : F →L[ℂ] F} (hA : IsSelfAdjoint A) (σ t : ℝ) :
    ‖NormedSpace.exp ((I * t * σ) • A)‖ ≤ 1 := by
  rw [← cfcHom_wave hA, (isometry_cfcHom (R := ℂ) A hA.isStarNormal).norm_map_of_map_zero
    (map_zero _)]
  exact wave_norm hA σ t

theorem exp_continuous (A : F →L[ℂ] F) (σ : ℝ) :
    Continuous fun t : ℝ => NormedSpace.exp ((I * t * σ) • A) := by
  let _ : NormedAlgebra ℚ (F →L[ℂ] F) := NormedAlgebra.restrictScalars ℚ ℂ (F →L[ℂ] F)
  exact NormedSpace.exp_continuous.comp (by fun_prop)

theorem integrable_exp {A : F →L[ℂ] F} (hA : IsSelfAdjoint A) {w : ℝ → ℂ} (hw : Integrable w)
    (σ : ℝ) : Integrable fun t : ℝ => w t • NormedSpace.exp ((I * t * σ) • A) :=
  hw.smul_bdd 1 (exp_continuous A σ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => norm_exp_le hA σ t)

/-- The integral `∫ w(t) exp (i t σ A) dt`. -/
def transform (w : ℝ → ℂ) (σ : ℝ) (A : F →L[ℂ] F) : F →L[ℂ] F :=
  ∫ t : ℝ, w t • NormedSpace.exp ((I * t * σ) • A)

/-- The integral is given by its symbol in the functional calculus. -/
theorem transform_eq {A : F →L[ℂ] F} (hA : IsSelfAdjoint A) {w : ℝ → ℂ} (hw : Integrable w)
    (σ : ℝ) : ∃ G : C(spectrum ℂ A, ℂ),
      (∀ z : spectrum ℂ A, G z = ∫ t, w t * exp (I * t * σ * z)) ∧
        cfcHom (R := ℂ) hA.isStarNormal G = transform w σ A := by
  have h1 : Integrable fun t : ℝ => w t • wave A σ t :=
    hw.smul_bdd 1 (wave_continuous A σ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => wave_norm hA σ t)
  refine ⟨∫ t, w t • wave A σ t, fun z => ?_, ?_⟩
  · rw [ContinuousMap.integral_apply h1]
    rfl
  · rw [← cfcHom_integral A _ h1 hA.isStarNormal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    change cfcHom (R := ℂ) hA.isStarNormal (w t • wave A σ t) = _
    rw [map_smul, cfcHom_wave hA]

/-- If the symbol vanishes on the spectrum, the integral vanishes. -/
theorem transform_zero {A : F →L[ℂ] F} (hA : IsSelfAdjoint A) {w : ℝ → ℂ} (hw : Integrable w)
    {σ δ : ℝ} (hs : ∀ x ∈ spectrum ℝ A, δ ≤ x)
    (h : ∀ x : ℝ, δ ≤ x → ∫ t : ℝ, w t * exp (I * t * (σ * x : ℝ)) = 0) :
    transform w σ A = 0 := by
  obtain ⟨G, hG, hGA⟩ := transform_eq hA hw σ
  have h1 : G = 0 := by
    ext z
    have hz : (z : ℂ).re ∈ spectrum ℝ A := by
      rw [← spectrum.algebraMap_mem_iff ℂ]
      have := z.2
      rw [spectrum_real hA z] at this
      exact this
    rw [hG z, ContinuousMap.zero_apply, ← h _ (hs _ hz)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    change w t * _ = w t * _
    rw [spectrum_real hA z]
    push_cast
    simp only [Complex.ofReal_re, mul_assoc]
  rw [← hGA, h1, map_zero]

/-- If the symbol is `c / x` on the spectrum, the integral is `c` times the inverse. -/
theorem transform_inv {A : F →L[ℂ] F} (hA : IsSelfAdjoint A) {w : ℝ → ℂ} (hw : Integrable w)
    {σ δ : ℝ} {c : ℂ} (hδ : 0 < δ) (hs : ∀ x ∈ spectrum ℝ A, δ ≤ x)
    (h : ∀ x : ℝ, δ ≤ x → ∫ t : ℝ, w t * exp (I * t * (σ * x : ℝ)) = c / x) :
    A * transform w σ A = c • 1 := by
  obtain ⟨G, hG, hGA⟩ := transform_eq hA hw σ
  have h1 : (ContinuousMap.id ℂ).restrict (spectrum ℂ A) * G = c • 1 := by
    ext z
    have hz : (z : ℂ).re ∈ spectrum ℝ A := by
      rw [← spectrum.algebraMap_mem_iff ℂ]
      have := z.2
      rw [spectrum_real hA z] at this
      exact this
    have h2 : G z = c / ((z : ℂ).re : ℂ) := by
      rw [hG z, ← h _ (hs _ hz)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      change w t * _ = w t * _
      rw [spectrum_real hA z]
      push_cast
      simp only [Complex.ofReal_re, mul_assoc]
    have h3 : ((z : ℂ).re : ℂ) ≠ 0 := by
      exact_mod_cast (hδ.trans_le (hs _ hz)).ne'
    change (z : ℂ) * G z = c * 1
    rw [h2]
    nth_rw 1 [spectrum_real hA z]
    field_simp
  have h2 := congrArg (cfcHom (R := ℂ) hA.isStarNormal) h1
  rw [map_mul, cfcHom_id, hGA, map_smul, map_one] at h2
  exact h2

theorem transform_intertwine {A B X : F →L[ℂ] F} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {w : ℝ → ℂ} (hw : Integrable w) (σ : ℝ) (h : A * X = X * B) :
    transform w σ A * X = X * transform w σ B := by
  rw [transform, transform, ← integral_mul_const_of_integrable (integrable_exp hA hw σ),
    ← integral_const_mul_of_integrable (integrable_exp hB hw σ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change _ * X = X * _
  rw [smul_mul_assoc, exp_smul_intertwine h, mul_smul_comm]

theorem transform_ker {A X : F →L[ℂ] F} (hA : IsSelfAdjoint A) {w : ℝ → ℂ} (hw : Integrable w)
    (σ : ℝ) (h : A * X = 0) : transform w σ A * X = (∫ t, w t) • X := by
  rw [transform, ← integral_mul_const_of_integrable (integrable_exp hA hw σ), ← integral_smul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change _ * X = _ • X
  rw [smul_mul_assoc, exp_eig (c := 0) (by rw [h, zero_smul]), mul_zero, Complex.exp_zero, one_smul]

theorem transform_ker' {A X : F →L[ℂ] F} (hA : IsSelfAdjoint A) {w : ℝ → ℂ} (hw : Integrable w)
    (σ : ℝ) (h : X * A = 0) : X * transform w σ A = (∫ t, w t) • X := by
  rw [transform, ← integral_const_mul_of_integrable (integrable_exp hA hw σ), ← integral_smul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change X * _ = _ • X
  rw [mul_smul_comm, exp_eig' (c := 0) (by rw [h, zero_smul]), mul_zero, Complex.exp_zero, one_smul]

/-! ### The evolution -/

theorem evolve_eq (H T : F →L[ℂ] F) (t : ℝ) : evolve H T t =
    NormedSpace.exp ((I * t * (1 : ℝ)) • H) * T * NormedSpace.exp ((I * t * (-1 : ℝ)) • H) := by
  simp [evolve]

theorem integrable_evolve (hH : IsSelfAdjoint H) (T : F →L[ℂ] F) {w : ℝ → ℂ} (hw : Integrable w) :
    Integrable fun t : ℝ => w t • evolve H T t := by
  have h1 : Continuous fun t : ℝ => evolve H T t := by
    simp only [evolve_eq]
    exact ((exp_continuous H 1).mul continuous_const).mul (exp_continuous H (-1))
  refine hw.smul_bdd ‖T‖ h1.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [evolve_eq]
  have h2 := norm_exp_le hH 1 t
  have h3 := norm_exp_le hH (-1) t
  calc _ ≤ ‖NormedSpace.exp ((I * t * (1 : ℝ)) • H)‖ * ‖T‖ *
        ‖NormedSpace.exp ((I * t * (-1 : ℝ)) • H)‖ := norm_mul₃_le
    _ ≤ 1 * ‖T‖ * 1 := by gcongr
    _ = ‖T‖ := by ring

/-- On eigenvectors on the right the average is a transform of `H - e`. -/
theorem timeAvg_mul (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint (H - (e : ℂ) • 1)) (T : F →L[ℂ] F)
    (hP : H * P = (e : ℂ) • P) {w : ℝ → ℂ} (hw : Integrable w) :
    timeAvg w H T * P = transform w 1 (H - (e : ℂ) • 1) * (T * P) := by
  rw [timeAvg, transform, ← integral_mul_const_of_integrable (integrable_evolve hH T hw),
    ← integral_mul_const_of_integrable (integrable_exp hK hw 1)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change _ * P = _ * (T * P)
  have h1 : exp (I * t * (-1 : ℝ) * e) = exp (-(I * t * (1 : ℝ) * e)) := by
    congr 1
    push_cast
    ring
  rw [evolve_eq, smul_mul_assoc, smul_mul_assoc, mul_assoc _ _ P, exp_eig hP, exp_shift,
    mul_smul_comm, smul_mul_assoc, h1, mul_assoc _ T P]

/-- On eigenvectors on the left the average is a transform of `H - e`. -/
theorem mul_timeAvg (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint (H - (e : ℂ) • 1)) (T : F →L[ℂ] F)
    (hP : P * H = (e : ℂ) • P) {w : ℝ → ℂ} (hw : Integrable w) :
    P * timeAvg w H T = P * T * transform w (-1) (H - (e : ℂ) • 1) := by
  rw [timeAvg, transform, ← integral_const_mul_of_integrable (integrable_evolve hH T hw),
    ← integral_const_mul_of_integrable (integrable_exp hK hw (-1))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change P * _ = P * T * _
  rw [evolve_eq, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc, exp_eig' hP, exp_shift,
    mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
  congr 3
  push_cast
  ring

/-! ### The projection to the closed subspace -/

theorem exists_proj (hS : IsClosed (S : Set F)) : ∃ E : F →L[ℂ] F, IsStarProjection E ∧
    (∀ ψ, E ψ ∈ S) ∧ ∀ ψ ∈ S, E ψ = ψ := by
  have : CompleteSpace S := hS.completeSpace_coe
  exact ⟨S.starProjection, isStarProjection_starProjection, S.starProjection_apply_mem,
    fun ψ hψ => Submodule.starProjection_eq_self_iff.mpr hψ⟩

theorem keeps_iff {E A : F →L[ℂ] F} (hE : IsStarProjection E) (hE1 : ∀ ψ, E ψ ∈ S)
    (hE2 : ∀ ψ ∈ S, E ψ = ψ) : Keeps S A ↔ Commute E A := by
  constructor
  · intro h
    have h1 : E * (A * E) = A * E := by
      ext ψ
      exact hE2 _ (h _ (hE1 ψ)).1
    have h2 : E * (star A * E) = star A * E := by
      ext ψ
      exact hE2 _ (h _ (hE1 ψ)).2
    have h3 : E * A * E = E * A := by
      have := congrArg star h2
      simpa [mul_assoc, hE.isSelfAdjoint.star_eq] using this
    change E * A = A * E
    rw [← h3, mul_assoc, h1]
  · intro h ψ hψ
    have h' : Commute E (star A) := by
      have h4 := congrArg star h.eq
      rw [star_mul, star_mul, hE.isSelfAdjoint.star_eq] at h4
      exact h4.symm
    constructor
    · have h5 : E (A ψ) = A (E ψ) := congrArg (fun B : F →L[ℂ] F => B ψ) h.eq
      rw [hE2 ψ hψ] at h5
      rw [← h5]
      exact hE1 _
    · have h5 : E (star A ψ) = star A (E ψ) := congrArg (fun B : F →L[ℂ] F => B ψ) h'.eq
      rw [hE2 ψ hψ] at h5
      change star A ψ ∈ S
      rw [← h5]
      exact hE1 _

/-- The projection `Q` to the part of `S` above the gap, and an operator `A ≥ δ` on the whole space that
agrees with `H - e` there. -/
structure Split (S : Submodule ℂ F) (H P : F →L[ℂ] F) (e δ : ℝ) (Q A : F →L[ℂ] F) : Prop where
  shift_sa : IsSelfAdjoint (H - (e : ℂ) • 1)
  sa : IsSelfAdjoint A
  spec : ∀ x ∈ spectrum ℝ A, δ ≤ x
  right : (H - (e : ℂ) • 1) * Q = Q * A
  left : Q * (H - (e : ℂ) • 1) = A * Q
  comm : A * Q = Q * A
  eig : H * P = (e : ℂ) • P
  eig' : P * H = (e : ℂ) • P
  idemP : P * P = P
  idemQ : Q * Q = Q
  PQ : P * Q = 0
  QP : Q * P = 0
  keep : ∀ T, Keeps S T → T * P = (P + Q) * (T * P)
  keep' : ∀ T, Keeps S T → P * T = P * T * (P + Q)

theorem exists_split (h : Gapped S H P e δ) : ∃ Q A : F →L[ℂ] F, Split S H P e δ Q A := by
  obtain ⟨E, hE, hE1, hE2⟩ := exists_proj h.closed
  have hEs := hE.isSelfAdjoint.star_eq
  have hPs := h.proj.isSelfAdjoint.star_eq
  have hEE : E * E = E := hE.isIdempotentElem
  have hPP : P * P = P := h.proj.isIdempotentElem
  have hEP : E * P = P := by
    ext ψ
    exact hE2 _ (h.sub ψ)
  have hPE : P * E = P := by
    have := congrArg star hEP
    rwa [star_mul, hEs, hPs] at this
  have hcomm : ∀ T, Keeps S T → E * T = T * E := fun T hT => ((keeps_iff hE hE1 hE2).mp hT).eq
  have hes : star ((e : ℂ) • (1 : F →L[ℂ] F)) = (e : ℂ) • 1 := by simp [star_smul]
  have hK : IsSelfAdjoint (H - (e : ℂ) • 1) := h.sa.sub hes
  have hPH : P * H = (e : ℂ) • P := by
    have := congrArg star h.eig
    rw [star_mul, star_smul, hPs, h.sa.star_eq] at this
    simpa using this
  set K : F →L[ℂ] F := H - (e : ℂ) • 1 with hKdef
  have hKP : K * P = 0 := by rw [hKdef, sub_mul, h.eig, smul_mul_assoc, one_mul, sub_self]
  have hPK : P * K = 0 := by rw [hKdef, mul_sub, hPH, mul_smul_comm, mul_one, sub_self]
  have hKE : E * K = K * E := by
    rw [hKdef, mul_sub, sub_mul, hcomm H h.keeps, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  clear_value K
  have hQQ : (E - P) * (E - P) = E - P := by
    rw [mul_sub, sub_mul, sub_mul, hEE, hPE, hEP, hPP, sub_self, sub_zero]
  have hKQ : K * (E - P) = K * E := by rw [mul_sub, hKP, sub_zero]
  have hQK : (E - P) * K = K * E := by rw [sub_mul, hPK, sub_zero, hKE]
  have hKEQ : K * E * (E - P) = K * E := by
    rw [mul_sub, mul_assoc, hEE, mul_assoc, hEP, hKP, sub_zero]
  have hQKE : (E - P) * (K * E) = K * E := by
    rw [← mul_assoc, hQK, mul_assoc, hEE]
  have hsa : IsSelfAdjoint (K * E + (δ : ℂ) • (1 - (E - P))) := by
    change star _ = _
    rw [star_add, star_mul, hEs, hK.star_eq, hKE, star_smul, star_sub, star_sub, hEs, hPs, star_one]
    simp
  have hAQ : (K * E + (δ : ℂ) • (1 - (E - P))) * (E - P) = K * E := by
    rw [add_mul, hKEQ, smul_mul_assoc, sub_mul, one_mul, hQQ, sub_self, smul_zero, add_zero]
  have hQA : (E - P) * (K * E + (δ : ℂ) • (1 - (E - P))) = K * E := by
    rw [mul_add, hQKE, mul_smul_comm, mul_sub, mul_one, hQQ, sub_self, smul_zero, add_zero]
  refine ⟨E - P, K * E + (δ : ℂ) • (1 - (E - P)), ?_⟩
  refine ⟨hKdef ▸ hK, hsa, ?_, ?_, ?_, ?_, h.eig, hPH, hPP, hQQ, ?_, ?_, ?_, ?_⟩
  · rw [← algebraMap_le_iff_le_spectrum (a := K * E + (δ : ℂ) • (1 - (E - P))) hsa,
      ContinuousLinearMap.le_def]
    have h1 : K * E + (δ : ℂ) • (1 - (E - P)) - algebraMap ℝ (F →L[ℂ] F) δ =
        (E - P) * (K - (δ : ℂ) • 1) * (E - P) := by
      have h2 : algebraMap ℝ (F →L[ℂ] F) δ = (δ : ℂ) • 1 := by
        rw [IsScalarTower.algebraMap_apply ℝ ℂ (F →L[ℂ] F), Algebra.algebraMap_eq_smul_one]
        rfl
      have h20 : (E - P) * (K - (δ : ℂ) • 1) = K * E - (δ : ℂ) • (E - P) := by
        rw [mul_sub, hQK, mul_smul_comm, mul_one]
      rw [h2, h20, sub_mul, hKEQ, smul_mul_assoc, hQQ, smul_sub]
      abel
    have h3 : IsSelfAdjoint ((E - P) * (K - (δ : ℂ) • 1) * (E - P)) := by
      rw [← h1]
      exact hsa.sub (IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all δ))
    rw [h1, ContinuousLinearMap.isPositive_def']
    refine ⟨h3, fun ψ => ?_⟩
    have h4 : (E - P) ψ ∈ S := S.sub_mem (hE1 ψ) (h.sub ψ)
    have h5 : P ((E - P) ψ) = 0 := by
      change (P * (E - P)) ψ = 0
      rw [mul_sub, hPE, hPP, sub_self]
      rfl
    have h6 := h.gap _ h4 h5
    have h7 : IsSelfAdjoint (E - P) := hE.isSelfAdjoint.sub h.proj.isSelfAdjoint
    have h8 : ⟪((E - P) * (K - (δ : ℂ) • 1) * (E - P)) ψ, ψ⟫_ℂ =
        ⟪(K - (δ : ℂ) • 1) ((E - P) ψ), (E - P) ψ⟫_ℂ := by
      have h9 := ContinuousLinearMap.adjoint_inner_left (E - P) ψ ((K - (δ : ℂ) • 1) ((E - P) ψ))
      rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp h7] at h9
      exact h9
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, h8]
    set y := (E - P) ψ
    have h10 : (K - (δ : ℂ) • 1) y = H y - ((e + δ : ℝ) : ℂ) • y := by
      rw [hKdef]
      change (H y - (e : ℂ) • y) - (δ : ℂ) • y = _
      rw [Complex.ofReal_add, add_smul, sub_sub]
    rw [h10, inner_sub_left, map_sub, inner_smul_left, inner_self_eq_norm_sq_to_K,
      Complex.conj_ofReal]
    have h11 : RCLike.re ⟪H y, y⟫_ℂ = (⟪y, H y⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
    have h12 : RCLike.re (((e + δ : ℝ) : ℂ) * ((‖y‖ : ℝ) : ℂ) ^ 2) = (e + δ) * ‖y‖ ^ 2 := by
      norm_cast
    rw [h11]
    refine sub_nonneg.mpr (le_trans (le_of_eq ?_) h6)
    exact h12
  · rw [← hKdef, hQA, hKQ]
  · rw [← hKdef, hAQ, hQK]
  · rw [hQA, hAQ]
  · rw [mul_sub, hPE, hPP, sub_self]
  · rw [sub_mul, hEP, hPP, sub_self]
  · intro T hT
    rw [add_sub_cancel, ← mul_assoc, hcomm T hT, mul_assoc, hEP]
  · intro T hT
    rw [add_sub_cancel, mul_assoc, ← hcomm T hT, ← mul_assoc, hPE]

variable {Q A : F →L[ℂ] F}

/-- The average on the ground space, from the right. -/
theorem Split.timeAvg_mul (s : Split S H P e δ Q A) (hH : IsSelfAdjoint H) (hT : Keeps S T)
    {w : ℝ → ℂ} (hw : Integrable w) : timeAvg w H T * P =
      (∫ t, w t) • (P * T * P) + Q * transform w 1 A * (T * P) := by
  have h1 : (H - (e : ℂ) • 1) * P = 0 := by
    rw [sub_mul, s.eig, smul_mul_assoc, one_mul, sub_self]
  rw [Spectral.timeAvg_mul hH s.shift_sa T s.eig hw, s.keep T hT, ← mul_assoc, mul_add,
    transform_ker s.shift_sa hw 1 h1, transform_intertwine s.shift_sa s.sa hw 1 s.right,
    ← s.keep T hT, add_mul, smul_mul_assoc, mul_assoc P T P]

/-- The average on the ground space, from the left. -/
theorem Split.mul_timeAvg (s : Split S H P e δ Q A) (hH : IsSelfAdjoint H) (hT : Keeps S T)
    {w : ℝ → ℂ} (hw : Integrable w) : P * timeAvg w H T =
      (∫ t, w t) • (P * T * P) + P * T * transform w (-1) A * Q := by
  have h1 : P * (H - (e : ℂ) • 1) = 0 := by
    rw [mul_sub, s.eig', mul_smul_comm, mul_one, sub_self]
  have h2 := transform_intertwine s.sa s.shift_sa hw (-1) s.left.symm
  rw [Spectral.mul_timeAvg hH s.shift_sa T s.eig' hw, s.keep' T hT, mul_assoc, add_mul,
    transform_ker' s.shift_sa hw (-1) h1, ← h2, mul_add, ← mul_assoc, ← s.keep' T hT, mul_smul_comm]

theorem Split.compl (s : Split S H P e δ Q A) (hT : Keeps S T) : Q * (T * P) = (1 - P) * T * P := by
  rw [sub_mul, sub_mul, one_mul, eq_sub_iff_add_eq, mul_assoc P, ← add_mul, add_comm Q P,
    ← s.keep T hT]

theorem star_evolve (hH : IsSelfAdjoint H) (T : F →L[ℂ] F) (t : ℝ) :
    star (evolve H T t) = evolve H (star T) t := by
  have h1 : star (I * (t : ℂ)) = -(I * t) := by simp
  have h2 : star (-(I * (t : ℂ))) = I * t := by simp
  rw [evolve, star_mul, star_mul, NormedSpace.star_exp, NormedSpace.star_exp, star_smul, star_smul,
    hH.star_eq, h1, h2, evolve, mul_assoc]

theorem moments_integrable {M : ℕ → ℝ} {w : ℝ → ℂ} (h : Moments M w) : Integrable w := by
  have h1 := (h.2 0).1
  simp only [pow_zero, one_mul] at h1
  exact (integrable_norm_iff h.1).mp h1

end Spectral

/-- The average with a real weight of a self-adjoint operator is self-adjoint. -/
theorem timeAvg_selfAdjoint (hH : IsSelfAdjoint H) (hT : IsSelfAdjoint T) (hw : ∀ t, (w t).im = 0) :
    IsSelfAdjoint (timeAvg w H T) := by
  change star _ = _
  have h1 := (starL' ℝ : (F →L[ℂ] F) ≃L[ℝ] (F →L[ℂ] F)).integral_comp_comm (μ := volume)
    (fun t => w t • evolve H T t)
  simp only [starL'_apply] at h1
  rw [timeAvg, ← h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change star (w t • evolve H T t) = w t • evolve H T t
  have h2 : star (w t) = w t := Complex.conj_eq_iff_im.mpr (hw t)
  rw [star_smul, h2, Spectral.star_evolve hH, hT.star_eq]

/-- The average keeps the subspace `S`. -/
theorem timeAvg_keeps (hS : IsClosed (S : Set F)) (hH : IsSelfAdjoint H) (hHS : Keeps S H)
    (hT : Keeps S T) (hw : Integrable w) : Keeps S (timeAvg w H T) := by
  obtain ⟨E, hE, hE1, hE2⟩ := Spectral.exists_proj hS
  rw [Spectral.keeps_iff hE hE1 hE2] at hHS hT ⊢
  change E * _ = _ * E
  rw [timeAvg, ← integral_const_mul_of_integrable (Spectral.integrable_evolve hH T hw),
    ← integral_mul_const_of_integrable (Spectral.integrable_evolve hH T hw)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change E * (w t • evolve H T t) = (w t • evolve H T t) * E
  have hc : ∀ z : ℂ, Commute E (NormedSpace.exp (z • H)) := fun z =>
    (Spectral.exp_smul_intertwine hHS.eq.symm z).symm
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  exact (((hc _).mul_right hT).mul_right (hc _)).eq

/-- The average with `w` commutes with the projection and has the same compression. -/
theorem timeAvg_even (h : Gapped S H P e δ) (hδ : 0 < δ) (hT : Keeps S T) (hw : Moments M w)
    (hw0 : ∫ t, w t = 1) (hw1 : ∀ ω : ℝ, δ ≤ |ω| → ∫ t, w t * exp (I * t * ω) = 0) :
    timeAvg w H T * P = P * timeAvg w H T ∧ P * timeAvg w H T * P = P * T * P := by
  obtain ⟨Q, A, s⟩ := Spectral.exists_split h
  have hi := Spectral.moments_integrable hw
  have h1 : timeAvg w H T * P = P * T * P := by
    rw [s.timeAvg_mul h.sa hT hi, hw0, one_smul, Spectral.transform_zero s.sa hi s.spec
      (fun x hx => hw1 _ (by rw [one_mul]; exact hx.trans (le_abs_self x))), mul_zero, zero_mul,
      add_zero]
  have h2 : P * timeAvg w H T = P * T * P := by
    rw [s.mul_timeAvg h.sa hT hi, hw0, one_smul, Spectral.transform_zero s.sa hi s.spec
      (fun x hx => hw1 _ (by rw [neg_one_mul, abs_neg]; exact hx.trans (le_abs_self x))), mul_zero,
      zero_mul, add_zero]
  exact ⟨h1.trans h2.symm, by rw [h2, mul_assoc, s.idemP]⟩

/-- The average with `W` has no compression to the ground space. Its off-diagonal part inverts
`H - e`. -/
theorem timeAvg_odd (h : Gapped S H P e δ) (hδ : 0 < δ) (hT : Keeps S T) (hW : Moments M W)
    (hW0 : ∫ t, W t = 0) (hW1 : ∀ ω : ℝ, δ ≤ |ω| → ∫ t, W t * exp (I * t * ω) = I / ω) :
    P * timeAvg W H T * P = 0 ∧
      (H - (e : ℂ) • 1) * ((1 - P) * timeAvg W H T * P) = I • ((1 - P) * T * P) := by
  obtain ⟨Q, A, s⟩ := Spectral.exists_split h
  have hi := Spectral.moments_integrable hW
  have h1 : timeAvg W H T * P = Q * Spectral.transform W 1 A * (T * P) := by
    rw [s.timeAvg_mul h.sa hT hi, hW0, zero_smul, zero_add]
  have h2 : A * Spectral.transform W 1 A = I • 1 := by
    refine Spectral.transform_inv s.sa hi hδ s.spec fun x hx => ?_
    simp only [one_mul]
    exact hW1 x (hx.trans (le_abs_self x))
  have h3 : P * timeAvg W H T * P = 0 := by
    rw [mul_assoc, h1, mul_assoc Q, ← mul_assoc P, s.PQ, zero_mul]
  refine ⟨h3, ?_⟩
  have h4 : (1 - P) * timeAvg W H T * P = Q * Spectral.transform W 1 A * (T * P) := by
    rw [sub_mul, sub_mul, h3, one_mul, sub_zero, h1]
  rw [h4, mul_assoc Q, ← mul_assoc _ Q, s.right, mul_assoc Q, ← mul_assoc A, h2, smul_mul_assoc,
    one_mul, mul_smul_comm, s.compl hT]

/-- **The generator of the transport.** If the pairs `H u`, `P u` have the same ground energy `e`, the
derivative of the projection is `i [K, P]`, where `K` is the average with `W` of the derivative of `H`. -/
theorem flow_deriv {Hu Pu : ℝ → F →L[ℂ] F} {P' : F →L[ℂ] F} {u₀ : ℝ} (hδ : 0 < δ)
    (h : Gapped S (Hu u₀) (Pu u₀) e δ) (hP : ∀ u, IsStarProjection (Pu u)) (hPS : ∀ u ψ, Pu u ψ ∈ S)
    (heig : ∀ u, Hu u * Pu u = (e : ℂ) • Pu u) (hdH : HasDerivAt Hu T u₀) (hdP : HasDerivAt Pu P' u₀)
    (hT : IsSelfAdjoint T) (hTS : Keeps S T) (hW : Moments M W) (hWr : ∀ t, (W t).im = 0)
    (hW0 : ∫ t, W t = 0) (hW1 : ∀ ω : ℝ, δ ≤ |ω| → ∫ t, W t * exp (I * t * ω) = I / ω) :
    P' = I • (timeAvg W (Hu u₀) T * Pu u₀ - Pu u₀ * timeAvg W (Hu u₀) T) := by
  obtain ⟨E, hE, hE1, hE2⟩ := Spectral.exists_proj h.closed
  obtain ⟨hK0, hK1⟩ := timeAvg_odd h hδ hTS hW hW0 hW1
  have hKs : IsSelfAdjoint (timeAvg W (Hu u₀) T) := timeAvg_selfAdjoint h.sa hT hWr
  have hKE : E * timeAvg W (Hu u₀) T = timeAvg W (Hu u₀) T * E :=
    ((Spectral.keeps_iff hE hE1 hE2).mp
      (timeAvg_keeps h.closed h.sa h.keeps hTS (Spectral.moments_integrable hW))).eq
  set K := timeAvg W (Hu u₀) T
  set G := Hu u₀
  have hPs : star (Pu u₀) = Pu u₀ := (hP u₀).isSelfAdjoint.star_eq
  have hPP : Pu u₀ * Pu u₀ = Pu u₀ := (hP u₀).isIdempotentElem
  have hEPu : ∀ u, E * Pu u = Pu u := fun u => by
    ext ψ
    exact hE2 _ (hPS u ψ)
  -- the derivatives of the four relations
  have d1 : T * Pu u₀ + G * P' = (e : ℂ) • P' := by
    have h1 := hdH.mul hdP
    have h2 := hdP.const_smul (e : ℂ)
    have h3 : (Hu * Pu) = (e : ℂ) • Pu := funext heig
    rw [h3] at h1
    exact h1.unique h2
  have d2 : P' * Pu u₀ + Pu u₀ * P' = P' := by
    have h1 := hdP.mul hdP
    have h3 : (Pu * Pu) = Pu := funext fun u => (hP u).isIdempotentElem
    rw [h3] at h1
    exact h1.unique hdP
  have d3 : star P' = P' := by
    have h1 := hdP.star
    have h3 : (fun u => star (Pu u)) = Pu := funext fun u => (hP u).isSelfAdjoint.star_eq
    rw [h3] at h1
    exact h1.unique hdP
  have d4 : E * P' = P' := by
    have h1 := hdP.const_mul E
    have h3 : (fun u => E * Pu u) = Pu := funext hEPu
    rw [h3] at h1
    exact h1.unique hdP
  set P := Pu u₀
  have hPG : P * G = (e : ℂ) • P := by
    have := congrArg star h.eig
    rw [star_mul, star_smul, hPs, h.sa.star_eq] at this
    simpa using this
  -- `(H - e) P' = - T P`
  have e1 : (G - (e : ℂ) • 1) * P' = -(T * P) := by
    rw [sub_mul, smul_mul_assoc, one_mul, ← d1]
    abel
  have e2 : P * T * P = 0 := by
    have h1 : P * ((G - (e : ℂ) • 1) * P') = 0 := by
      rw [← mul_assoc, mul_sub, hPG, mul_smul_comm, mul_one, sub_self, zero_mul]
    rw [e1, mul_neg, neg_eq_zero, ← mul_assoc] at h1
    exact h1
  have e3 : P * P' * P = 0 := by
    have h1 := congrArg (fun B => P * B) d2
    simp only [mul_add] at h1
    rw [← mul_assoc, ← mul_assoc, hPP] at h1
    simpa using h1
  have e4 : (G - (e : ℂ) • 1) * (K * P) = I • (T * P) := by
    have h1 : (1 - P) * K * P = K * P := by rw [sub_mul, sub_mul, hK0, one_mul, sub_zero]
    have h2 : (1 - P) * T * P = T * P := by rw [sub_mul, sub_mul, e2, one_mul, sub_zero]
    rw [h1, h2] at hK1
    exact hK1
  -- the difference is annihilated by `H - e` and by `P`, and has values in `S`
  have f1 : (G - (e : ℂ) • 1) * (P' * P - I • (K * P)) = 0 := by
    rw [mul_sub, ← mul_assoc, e1, mul_smul_comm, e4, smul_smul, I_mul_I, neg_one_smul, neg_mul,
      mul_assoc, hPP, sub_self]
  have f2 : P * (P' * P - I • (K * P)) = 0 := by
    rw [mul_sub, ← mul_assoc, e3, mul_smul_comm, ← mul_assoc, hK0, smul_zero, sub_zero]
  have f3 : E * (P' * P - I • (K * P)) = P' * P - I • (K * P) := by
    rw [mul_sub, ← mul_assoc, d4, mul_smul_comm, ← mul_assoc, hKE, mul_assoc, hEPu u₀]
  have f4 : P' * P - I • (K * P) = 0 := by
    ext ψ
    set y := (P' * P - I • (K * P)) ψ with hy
    have g1 : y ∈ S := by
      have h1 : E y = y := congrArg (fun B : F →L[ℂ] F => B ψ) f3
      rw [← h1]
      exact hE1 y
    have g2 : P y = 0 := congrArg (fun B : F →L[ℂ] F => B ψ) f2
    have g3 : G y = (e : ℂ) • y := by
      have h1 : G y - (e : ℂ) • y = 0 := congrArg (fun B : F →L[ℂ] F => B ψ) f1
      exact sub_eq_zero.mp h1
    have g4 := h.gap y g1 g2
    change (e + δ) * ‖y‖ ^ 2 ≤ (⟪y, G y⟫_ℂ).re at g4
    have g5 : (⟪y, G y⟫_ℂ).re = e * ‖y‖ ^ 2 := by
      rw [g3, inner_smul_right, inner_self_eq_norm_sq_to_K]
      norm_cast
      exact Complex.re_ofReal_mul e _
    rw [g5] at g4
    have g6 : ‖y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y‖]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp g6)
  have f5 : P' * P = I • (K * P) := sub_eq_zero.mp f4
  have f6 : P * P' = -(I • (P * K)) := by
    have h1 := congrArg star f5
    rw [star_mul, star_smul, star_mul, d3, hPs, hKs.star_eq] at h1
    simpa using h1
  rw [← d2, f5, f6, smul_sub, sub_eq_add_neg]

/-- **One-sided averages.** The average with `f` of `[H, T]` maps the ground space to `(1 - P) T P`, and
its adjoint vanishes there. -/
theorem timeAvg_onesided (h : Gapped S H P e δ) (hδ : 0 < δ) (hT : Keeps S T) (hf : Moments M f)
    (hf0 : ∀ ω : ℝ, ω ≤ 0 → ∫ t, f t * exp (I * t * ω) = 0)
    (hf1 : ∀ ω : ℝ, δ ≤ ω → ∫ t, f t * exp (I * t * ω) = 1 / ω) :
    timeAvg f H (H * T - T * H) * P = (1 - P) * T * P ∧ P * timeAvg f H (H * T - T * H) = 0 := by
  obtain ⟨E, hE, hE1, hE2⟩ := Spectral.exists_proj h.closed
  obtain ⟨Q, A, s⟩ := Spectral.exists_split h
  have hi := Spectral.moments_integrable hf
  have hc : Keeps S (H * T - T * H) := by
    have h1 := (Spectral.keeps_iff hE hE1 hE2).mp h.keeps
    have h2 := (Spectral.keeps_iff hE hE1 hE2).mp hT
    exact (Spectral.keeps_iff hE hE1 hE2).mpr ((h1.mul_right h2).sub_right (h2.mul_right h1))
  have h1 : (H * T - T * H) * P = (H - (e : ℂ) • 1) * (T * P) := by
    rw [sub_mul, sub_mul, mul_assoc T H P, s.eig, mul_smul_comm, smul_mul_assoc, one_mul, mul_assoc]
  have h2 : P * (H * T - T * H) * P = 0 := by
    rw [mul_assoc, h1, ← mul_assoc, mul_sub, s.eig', mul_smul_comm, mul_one, sub_self, zero_mul]
  constructor
  · have h3 : A * Spectral.transform f 1 A = (1 : ℂ) • 1 := by
      refine Spectral.transform_inv s.sa hi hδ s.spec fun x hx => ?_
      simp only [one_mul]
      exact hf1 x hx
    have h4 : Spectral.transform f 1 A * A = 1 := by
      rw [Spectral.transform_intertwine s.sa s.sa hi 1 rfl, h3, one_smul]
    have h5 : (H - (e : ℂ) • 1) * (T * P) = A * (Q * (T * P)) := by
      have h6 : (H - (e : ℂ) • 1) * P = 0 := by
        rw [sub_mul, s.eig, smul_mul_assoc, one_mul, sub_self]
      rw [s.keep T hT, ← mul_assoc, mul_add, h6, zero_add, s.right, ← s.comm, mul_assoc A Q,
        ← s.keep T hT]
    rw [s.timeAvg_mul h.sa hc hi, h2, smul_zero, zero_add, h1, h5, mul_assoc Q, ← mul_assoc _ A, h4,
      one_mul, ← mul_assoc, s.idemQ, s.compl hT]
  · rw [s.mul_timeAvg h.sa hc hi, h2, smul_zero, zero_add, Spectral.transform_zero s.sa hi s.spec
      (fun x hx => hf0 _ (by linarith)), mul_zero, zero_mul]

/-- The curvature of the ground spaces in terms of the generators: if `∂_u P = i [K, P]` and
`∂_v P = i [K', P]` with `P K P = P K' P = 0`, then `P [∂_u P, ∂_v P] P = P [K, K'] P`. -/
theorem curvature_eq {K K' Pu Pv : F →L[ℂ] F} (hP : IsStarProjection P) (hK : P * K * P = 0)
    (hK' : P * K' * P = 0) (hu : Pu = I • (K * P - P * K)) (hv : Pv = I • (K' * P - P * K')) :
    P * (Pu * Pv - Pv * Pu) * P = P * (K * K' - K' * K) * P := by
  have hPP : P * P = P := hP.isIdempotentElem
  have h1 : P * Pu = -(I • (P * K)) := by
    rw [hu, mul_smul_comm, mul_sub, ← mul_assoc, ← mul_assoc, hK, hPP, zero_sub, smul_neg]
  have h2 : P * Pv = -(I • (P * K')) := by
    rw [hv, mul_smul_comm, mul_sub, ← mul_assoc, ← mul_assoc, hK', hPP, zero_sub, smul_neg]
  have h3 : Pu * P = I • (K * P) := by
    rw [hu, smul_mul_assoc, sub_mul, mul_assoc K, hPP, hK, sub_zero]
  have h4 : Pv * P = I • (K' * P) := by
    rw [hv, smul_mul_assoc, sub_mul, mul_assoc K', hPP, hK', sub_zero]
  have h5 : P * (Pu * Pv) * P = P * (K * K') * P := by
    rw [← mul_assoc, h1, mul_assoc, h4, neg_mul, smul_mul_assoc, mul_smul_comm, smul_smul, I_mul_I,
      neg_one_smul, neg_neg, mul_assoc, mul_assoc, mul_assoc]
  have h6 : P * (Pv * Pu) * P = P * (K' * K) * P := by
    rw [← mul_assoc, h2, mul_assoc, h3, neg_mul, smul_mul_assoc, mul_smul_comm, smul_smul, I_mul_I,
      neg_one_smul, neg_neg, mul_assoc, mul_assoc, mul_assoc]
  rw [mul_sub, sub_mul, h5, h6, ← sub_mul, ← mul_sub]

end LaughlinBerry
