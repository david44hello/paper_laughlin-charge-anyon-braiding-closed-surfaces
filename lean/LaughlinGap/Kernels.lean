-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinGap.Forms

@[expose] public section

/-!
# Localized kernels with a planar limit

* `BM`: bounded, strongly measurable fields on a finite measure space. `gram_expand` and
  `comp_expand` compute forms and compositions of expansions in coherent vectors, `Qform_bound`
  bounds a form by the marginals of its absolute kernel.
* `JetSystem.c_expand`, `JetSystem.b_expand`: expansion of jet annihilators in coherent ones.
* `IsGeo`, `Loc`: families of spaces with uniformly quadratic volume growth, and families of kernels
  with rapid decay in all distances of their arguments. They are stable under products along a shared
  variable (`Loc.mul`) and under integration over a variable (`Loc.int`).
* `IsKer f G Θ`: a localized family `f` whose limit in planar charts is the planar kernel `G`, up to
  the phase `Θ` of the outer points. `IsKer.mul`, `IsKer.int`, `IsKer.sum`, ... are the closure
  properties, `IsKer.U` and `IsKer.V` the basic kernels.
* `small_form2`, `form4_bound`, `small_form6`: a form whose kernel has a small planar limit is small
  relative to the energy.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace LaughlinGap

section

open scoped ComplexConjugate InnerProductSpace ENNReal
open MeasureTheory Complex Finset Filter Topology

/-! ### Bounded strongly measurable functions -/

section BM

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
variable {E : Type} [NormedAddCommGroup E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Bounded and strongly measurable. -/
def BM (f : α → E) : Prop := StronglyMeasurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

theorem BM.integrable {f : α → E} (hf : BM f) (μ : Measure α) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.2
  exact Integrable.of_bound hf.1.aestronglyMeasurable C (Eventually.of_forall hC)

theorem BM.comp {f : α → E} (hf : BM f) {g : β → α} (hg : Measurable g) :
    BM (fun x => f (g x)) :=
  ⟨hf.1.comp_measurable hg, hf.2.imp fun _ hC x => hC (g x)⟩

theorem BM.const (e : E) : BM (fun _ : α => e) :=
  ⟨stronglyMeasurable_const, ‖e‖, fun _ => le_rfl⟩

theorem BM.smul {k : α → ℂ} {f : α → F} (hk : BM k) (hf : BM f) :
    BM (fun x => k x • f x) := by
  obtain ⟨C, hC⟩ := hk.2
  obtain ⟨D, hD⟩ := hf.2
  refine ⟨hk.1.smul hf.1, C * D, fun x => ?_⟩
  rw [norm_smul]
  exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

theorem BM.mul {k l : α → ℂ} (hk : BM k) (hl : BM l) : BM (fun x => k x * l x) := by
  obtain ⟨C, hC⟩ := hk.2
  obtain ⟨D, hD⟩ := hl.2
  refine ⟨hk.1.mul hl.1, C * D, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

theorem BM.conj {k : α → ℂ} (hk : BM k) : BM (fun x => conj (k x)) := by
  obtain ⟨C, hC⟩ := hk.2
  exact ⟨Complex.continuous_conj.comp_stronglyMeasurable hk.1, C, fun x => by
    rw [RCLike.norm_conj]; exact hC x⟩

theorem BM.add {f g : α → E} (hf : BM f) (hg : BM g) : BM (fun x => f x + g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.add hg.1, C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem BM.neg {f : α → E} (hf : BM f) : BM (fun x => -f x) := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨hf.1.neg, C, fun x => by rw [norm_neg]; exact hC x⟩

theorem BM.sub {f g : α → E} (hf : BM f) (hg : BM g) : BM (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem BM.sum {ι : Type} (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, BM (f i)) :
    BM (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BM.const (0 : E)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem BM.inner {f g : α → F} (hf : BM f) (hg : BM g) : BM (fun x => ⟪f x, g x⟫_ℂ) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨hf.1.inner hg.1, C * D, fun x => (norm_inner_le_norm _ _).trans ?_⟩
  exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

theorem BM.apply {A : α → F →L[ℂ] F} {f : α → F} (hA : BM A) (hf : BM f) :
    BM (fun x => A x (f x)) := by
  obtain ⟨C, hC⟩ := hA.2
  obtain ⟨D, hD⟩ := hf.2
  refine ⟨isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable (hA.1.prodMk hf.1),
    C * D, fun x => ((A x).le_opNorm _).trans ?_⟩
  exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

theorem BM.integral [NormedSpace ℝ E] {f : α × β → E} (hf : BM f) (ν : Measure β)
    [IsFiniteMeasure ν] : BM (fun x => ∫ y, f (x, y) ∂ν) := by
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨hf.1.integral_prod_right', C * ν.real Set.univ, fun x => ?_⟩
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => hC (x, y))

theorem BM.normSq {f : α → E} (hf : BM f) : BM (fun x => ‖f x‖ ^ 2) := by
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨hf.1.norm.pow 2, C ^ 2, fun x => ?_⟩
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2

end BM

/-! ### Expansions of forms -/

section Expand

variable {W Y : Type} [MeasurableSpace W] [MeasurableSpace Y]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem inner_integral_left {ν : Measure Y} {f : Y → F} (hf : Integrable f ν) (e : F) :
    ⟪∫ y, f y ∂ν, e⟫_ℂ = ∫ y, ⟪f y, e⟫_ℂ ∂ν := by
  rw [← inner_conj_symm, ← integral_inner hf, ← integral_conj]
  simp only [inner_conj_symm]

/-- The form with kernel `k` and field `Ψ`. -/
def Qform (ν : Measure Y) (k : Y → Y → ℂ) (Ψ : Y → F) : ℂ :=
  ∫ P, k P.1 P.2 * ⟪Ψ P.1, Ψ P.2⟫_ℂ ∂(ν.prod ν)

theorem inner_expand {ν : Measure Y} [IsFiniteMeasure ν] {A B : Y → ℂ} (hA : BM A) (hB : BM B)
    {Ψ : Y → F} (hΨ : BM Ψ) :
    ⟪∫ y, conj (A y) • Ψ y ∂ν, ∫ y, conj (B y) • Ψ y ∂ν⟫_ℂ =
      Qform ν (fun y y' => A y * conj (B y')) Ψ := by
  have hb : BM fun P : Y × Y => A P.1 * conj (B P.2) * ⟪Ψ P.1, Ψ P.2⟫_ℂ :=
    ((hA.comp measurable_fst).mul (hB.conj.comp measurable_snd)).mul
      ((hΨ.comp measurable_fst).inner (hΨ.comp measurable_snd))
  rw [Qform, integral_prod _ (hb.integrable _), inner_integral_left ((hA.conj.smul hΨ).integrable _)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [← integral_inner ((hB.conj.smul hΨ).integrable _)]
  refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
  simp only [inner_smul_left, inner_smul_right, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- The integral of a Gram form of expanded vectors is a form with the integrated kernel. -/
theorem gram_expand {μ : Measure W} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]
    {A B : W × Y → ℂ} (hA : BM A) (hB : BM B) {Ψ : Y → F} (hΨ : BM Ψ) :
    ∫ w, ⟪∫ y, conj (A (w, y)) • Ψ y ∂ν, ∫ y, conj (B (w, y)) • Ψ y ∂ν⟫_ℂ ∂μ =
      Qform ν (fun y y' => ∫ w, A (w, y) * conj (B (w, y')) ∂μ) Ψ := by
  have h1 : ∀ w, ⟪∫ y, conj (A (w, y)) • Ψ y ∂ν, ∫ y, conj (B (w, y)) • Ψ y ∂ν⟫_ℂ =
      ∫ P, A (w, P.1) * conj (B (w, P.2)) * ⟪Ψ P.1, Ψ P.2⟫_ℂ ∂(ν.prod ν) := fun w =>
    inner_expand (hA.comp measurable_prodMk_left) (hB.comp measurable_prodMk_left) hΨ
  simp_rw [h1]
  have hb : BM fun q : W × (Y × Y) =>
      A (q.1, q.2.1) * conj (B (q.1, q.2.2)) * ⟪Ψ q.2.1, Ψ q.2.2⟫_ℂ :=
    ((hA.comp (by fun_prop)).mul (hB.conj.comp (by fun_prop))).mul
      ((hΨ.comp (by fun_prop)).inner (hΨ.comp (by fun_prop)))
  rw [integral_integral_swap (hb.integrable _), Qform]
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  simp only
  rw [integral_mul_const]

/-- Composition of two expansions. -/
theorem comp_expand {μ : Measure W} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]
    {C : W → F →L[ℂ] F} (hC : BM C) {Ψ : Y → F} (hΨ : BM Ψ) {k : W → ℂ} {l : Y → ℂ}
    (hk : BM k) (hl : BM l) {A : F →L[ℂ] F} (hA : ∀ φ, A φ = ∫ w, conj (k w) • C w φ ∂μ) :
    A (∫ y, conj (l y) • Ψ y ∂ν) =
      ∫ q, conj (l q.1 * k q.2) • C q.2 (Ψ q.1) ∂(ν.prod μ) := by
  have hb : BM fun q : Y × W => conj (l q.1 * k q.2) • C q.2 (Ψ q.1) :=
    ((hl.comp measurable_fst).mul (hk.comp measurable_snd)).conj.smul
      ((hC.comp measurable_snd).apply (hΨ.comp measurable_fst))
  rw [integral_prod _ (hb.integrable _), ← ContinuousLinearMap.integral_comp_comm A
    ((hl.conj.smul hΨ).integrable _)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [map_smul, hA, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [map_mul, smul_smul]

theorem mul_le_sq_add_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · calc a * b ≤ b * b := by gcongr
      _ = b ^ 2 := (sq b).symm
      _ ≤ _ := le_add_self
  · calc a * b ≤ a * a := by gcongr
      _ = a ^ 2 := (sq a).symm
      _ ≤ _ := le_self_add

/-- **Lift bound.** A form is bounded by the two marginals of the absolute kernel. -/
theorem Qform_bound {ν : Measure Y} [IsFiniteMeasure ν] {k : Y → Y → ℂ}
    (hk : Measurable fun P : Y × Y => k P.1 P.2) {Ψ : Y → F} {g : Y → ℝ≥0∞} (hg : Measurable g)
    (hΨ : ∀ y, ‖Ψ y‖ₑ ≤ g y) :
    ‖Qform ν k Ψ‖ₑ ≤ ∫⁻ y, g y ^ 2 * ∫⁻ y', ‖k y y'‖ₑ ∂ν ∂ν +
      ∫⁻ y', g y' ^ 2 * ∫⁻ y, ‖k y y'‖ₑ ∂ν ∂ν := by
  have hk1 : Measurable fun P : Y × Y => ‖k P.1 P.2‖ₑ := hk.enorm
  calc ‖Qform ν k Ψ‖ₑ ≤ ∫⁻ P, ‖k P.1 P.2 * ⟪Ψ P.1, Ψ P.2⟫_ℂ‖ₑ ∂(ν.prod ν) :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ P, (g P.1 ^ 2 * ‖k P.1 P.2‖ₑ + g P.2 ^ 2 * ‖k P.1 P.2‖ₑ) ∂(ν.prod ν) := by
        refine lintegral_mono fun P => ?_
        rw [enorm_mul, ← add_mul, mul_comm]
        gcongr
        calc ‖⟪Ψ P.1, Ψ P.2⟫_ℂ‖ₑ ≤ ‖Ψ P.1‖ₑ * ‖Ψ P.2‖ₑ := by
              simp only [enorm_eq_nnnorm]
              exact_mod_cast nnnorm_inner_le_nnnorm (𝕜 := ℂ) (Ψ P.1) (Ψ P.2)
          _ ≤ g P.1 * g P.2 := mul_le_mul' (hΨ _) (hΨ _)
          _ ≤ _ := mul_le_sq_add_sq _ _
    _ = _ := by
        have m1 : Measurable fun P : Y × Y => g P.1 ^ 2 * ‖k P.1 P.2‖ₑ :=
          ((hg.comp measurable_fst).pow_const 2).mul hk1
        have m2 : Measurable fun P : Y × Y => g P.2 ^ 2 * ‖k P.1 P.2‖ₑ :=
          ((hg.comp measurable_snd).pow_const 2).mul hk1
        rw [lintegral_add_left m1, lintegral_prod _ m1.aemeasurable,
          lintegral_prod_symm _ m2.aemeasurable]
        congr 1
        · refine lintegral_congr fun y => ?_
          have h : Measurable fun y' => ‖k y y'‖ₑ := hk1.comp measurable_prodMk_left
          exact lintegral_const_mul (g y ^ 2) h
        · refine lintegral_congr fun y => ?_
          have h : Measurable fun y' => ‖k y' y‖ₑ := hk1.comp measurable_prodMk_right
          exact lintegral_const_mul (g y ^ 2) h

variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]

/-- Lift bound with spectators: `Y = X × Z`, and the field is controlled by its first variable. -/
theorem Qform_bound_prod {μ : Measure X} [IsFiniteMeasure μ] {ζ : Measure Z} [IsFiniteMeasure ζ]
    {k : X × Z → X × Z → ℂ} (hk : Measurable fun P : (X × Z) × (X × Z) => k P.1 P.2)
    {Ψ : X × Z → F} {g : X → ℝ≥0∞} (hg : Measurable g) (hΨ : ∀ y, ‖Ψ y‖ₑ ≤ g y.1) {N : ℝ≥0∞}
    (h1 : ∀ x, ∫⁻ z, ∫⁻ y', ‖k (x, z) y'‖ₑ ∂(μ.prod ζ) ∂ζ ≤ N)
    (h2 : ∀ x', ∫⁻ z', ∫⁻ y, ‖k y (x', z')‖ₑ ∂(μ.prod ζ) ∂ζ ≤ N) :
    ‖Qform (μ.prod ζ) k Ψ‖ₑ ≤ 2 * N * ∫⁻ x, g x ^ 2 ∂μ := by
  have hk1 : Measurable fun P : (X × Z) × (X × Z) => ‖k P.1 P.2‖ₑ := hk.enorm
  have m1 : Measurable fun y : X × Z => ∫⁻ y', ‖k y y'‖ₑ ∂(μ.prod ζ) := hk1.lintegral_prod_right'
  have m2 : Measurable fun y' : X × Z => ∫⁻ y, ‖k y y'‖ₑ ∂(μ.prod ζ) := hk1.lintegral_prod_left'
  have key : ∀ n : X × Z → ℝ≥0∞, Measurable n → (∀ x, ∫⁻ z, n (x, z) ∂ζ ≤ N) →
      ∫⁻ y, g y.1 ^ 2 * n y ∂(μ.prod ζ) ≤ N * ∫⁻ x, g x ^ 2 ∂μ := by
    intro n hn hN
    have m : Measurable fun y : X × Z => g y.1 ^ 2 * n y :=
      ((hg.comp measurable_fst).pow_const 2).mul hn
    rw [lintegral_prod _ m.aemeasurable, ← lintegral_const_mul _ (hg.pow_const 2)]
    refine lintegral_mono fun x => ?_
    simp only
    have m' : Measurable fun z => n (x, z) := hn.comp measurable_prodMk_left
    rw [lintegral_const_mul _ m', mul_comm]
    gcongr
    exact hN x
  refine (Qform_bound hk (hg.comp measurable_fst) hΨ).trans ?_
  calc _ ≤ N * ∫⁻ x, g x ^ 2 ∂μ + N * ∫⁻ x, g x ^ 2 ∂μ :=
        add_le_add (key _ m1 h1) (key _ m2 h2)
    _ = _ := by ring

end Expand

/-! ### Expansion of annihilators in coherent vectors -/

section Annihilators

variable {U F : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A conjugate linear map on a finite-dimensional space, as a continuous real linear map. -/
def realLin (A : U →ₗ⋆[ℂ] (F →L[ℂ] F)) : U →L[ℝ] (F →L[ℂ] F) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => A w
      map_add' := fun w w' => map_add A w w'
      map_smul' := fun r w => by
        rw [← Complex.coe_smul, LinearMap.map_smulₛₗ, ← Complex.coe_smul]
        simp }

@[simp] theorem realLin_apply (A : U →ₗ⋆[ℂ] (F →L[ℂ] F)) (w : U) : realLin A w = A w := rfl

theorem BM.semilin {α : Type} [MeasurableSpace α] (A : U →ₗ⋆[ℂ] (F →L[ℂ] F)) {f : α → U}
    (hf : BM f) : BM (fun x => A (f x)) := by
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨(realLin A).continuous.comp_stronglyMeasurable hf.1, ‖realLin A‖ * C, fun x => ?_⟩
  exact ((realLin A).le_opNorm (f x)).trans (by gcongr; exact hC x)

theorem semilin_expand {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (A : U →ₗ⋆[ℂ] (F →L[ℂ] F)) {e : X → U} (he : BM e)
    (hres : ∀ w w', ∫ x, ⟪w, e x⟫_ℂ * ⟪e x, w'⟫_ℂ ∂μ = ⟪w, w'⟫_ℂ) (w : U) (φ : F) :
    A w φ = ∫ x, conj ⟪e x, w⟫_ℂ • A (e x) φ ∂μ := by
  have hb : BM fun x => ⟪e x, w⟫_ℂ • e x := (he.inner (BM.const w)).smul he
  have h1 : w = ∫ x, ⟪e x, w⟫_ℂ • e x ∂μ := by
    refine ext_inner_left ℂ fun v => ?_
    rw [← integral_inner (hb.integrable _), ← hres v w]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [inner_smul_right]
    ring
  have h2 : A w = ∫ x, A (⟪e x, w⟫_ℂ • e x) ∂μ := by
    conv_lhs => rw [h1]
    exact ((realLin A).integral_comp_comm (hb.integrable _)).symm
  rw [h2, ContinuousLinearMap.integral_apply ((hb.semilin A).integrable _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [LinearMap.map_smulₛₗ, smul_apply]

theorem CAR.norm_a_apply_le (R : CAR U F) (w : U) (φ : F) : ‖R.a w φ‖ ≤ ‖w‖ * ‖φ‖ := by
  have h := congrArg (fun T : F →L[ℂ] F => (⟪φ, T φ⟫_ℂ).re) (R.car w w)
  simp only [add_apply, mul_apply_eq_comp, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, smul_apply,
    one_apply_eq_self, inner_smul_right] at h
  rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖ContinuousLinearMap.adjoint (R.a w) φ‖ ^ 2 + ‖R.a w φ‖ ^ 2 = ‖w‖ ^ 2 * ‖φ‖ ^ 2 := by
    have := h
    norm_cast at this
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg ‖ContinuousLinearMap.adjoint (R.a w) φ‖]

theorem CAR.norm_a_le (R : CAR U F) (w : U) : ‖R.a w‖ ≤ ‖w‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (R.norm_a_apply_le w)

end Annihilators

namespace JetSystem

variable (S : JetSystem)

theorem bm_u (j : ℕ) : BM (S.u j) := ⟨S.u_meas j, S.u_bdd j⟩

theorem bm_v (p : ℕ) : BM (S.v p) := ⟨S.v_meas p, S.v_bdd p⟩

theorem bm_c (j : ℕ) : BM (S.c j) := (S.bm_u j).semilin S.car.a

theorem bm_b (p : ℕ) : BM (S.b p) := (S.bm_v p).semilin S.B

theorem norm_c_le (j : ℕ) (x : S.X) : ‖S.c j x‖ ≤ ‖S.u j x‖ := S.car.norm_a_le _

/-- Expansion of a one-particle jet annihilator in coherent vectors. -/
theorem c_expand (j : ℕ) (x : S.X) (φ : S.F) :
    S.c j x φ = ∫ y, conj ⟪S.u 0 y, S.u j x⟫_ℂ • S.c 0 y φ ∂S.μ :=
  semilin_expand S.μ S.car.a (S.bm_u 0) S.resU (S.u j x) φ

/-- Expansion of a pair jet annihilator in coherent vectors. -/
theorem b_expand (p : ℕ) (x : S.X) (φ : S.F) :
    S.b p x φ = ∫ y, conj (2 * ⟪S.v 0 y, S.v p x⟫_ℂ) • S.b 0 y φ ∂S.μ := by
  haveI : IsFiniteMeasure ((2 : ℝ≥0∞) • S.μ) := Measure.smul_finite _ (by simp)
  have h := semilin_expand ((2 : ℝ≥0∞) • S.μ) S.B (S.bm_v 0) (fun w w' => by
    rw [integral_smul_measure, ← S.resV w w']
    simp) (S.v p x) φ
  rw [integral_smul_measure] at h
  rw [show S.b p x φ = S.B (S.v p x) φ from rfl, h, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [map_mul, mul_smul, ENNReal.toReal_ofNat, map_ofNat]
  rw [← Complex.coe_smul]
  simp [b]

end JetSystem

end

section

open scoped ComplexConjugate InnerProductSpace ENNReal
open MeasureTheory Complex Finset Filter Topology Matrix

section Loc

variable {I : Type} {X : I → Type} [∀ i, MeasurableSpace (X i)]

/-- A family of measure spaces with distances and uniformly quadratic volume growth. -/
structure IsGeo (μ : ∀ i, Measure (X i)) (d : ∀ i, X i → X i → ℝ) : Prop where
  meas : ∀ i x, Measurable (d i x)
  self : ∀ i x, d i x x = 0
  nonneg : ∀ i x y, 0 ≤ d i x y
  comm : ∀ i x y, d i x y = d i y x
  tri : ∀ i x y z, d i x z ≤ d i x y + d i y z
  growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ i x r, 0 ≤ r →
    μ i {y | d i x y ≤ r} ≤ ENNReal.ofReal (C * (1 + r) ^ 2)

/-- A measurable family of kernels with rapid decay in all distances of its arguments. -/
def Loc (d : ∀ i, X i → X i → ℝ) {r : ℕ} (f : ∀ i, (Fin r → X i) → ℂ) : Prop :=
  (∀ i, Measurable (f i)) ∧
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i q a b, ‖f i q‖ ≤ C / (1 + d i (q a) (q b)) ^ m

variable {μ : ∀ i, Measure (X i)} {d : ∀ i, X i → X i → ℝ}

theorem IsGeo.decay_integral (hG : IsGeo μ d) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i x,
    ∫⁻ y, ENNReal.ofReal (1 / (1 + d i x y) ^ 4) ∂μ i ≤ ENNReal.ofReal K := by
  obtain ⟨C, hC0, hC⟩ := hG.growth
  have hsum : Summable fun k : ℕ => 4 * C * (1 / ((k : ℝ) + 1) ^ 2) := by
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa using this
  have hnn : ∀ k : ℕ, 0 ≤ 4 * C * (1 / ((k : ℝ) + 1) ^ 2) := fun k => by positivity
  refine ⟨∑' k : ℕ, 4 * C * (1 / ((k : ℝ) + 1) ^ 2), tsum_nonneg hnn, fun i x => ?_⟩
  have hm : ∀ k : ℕ, MeasurableSet {y | d i x y ≤ k + 1} := fun k =>
    measurableSet_le (hG.meas i x) measurable_const
  calc ∫⁻ y, ENNReal.ofReal (1 / (1 + d i x y) ^ 4) ∂μ i
      ≤ ∫⁻ y, ∑' k : ℕ, Set.indicator {y | d i x y ≤ k + 1}
          (fun _ => ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 4)) y ∂μ i := by
        refine lintegral_mono fun y => ?_
        refine le_trans ?_ (ENNReal.le_tsum ⌊d i x y⌋₊)
        have h0 := hG.nonneg i x y
        have hmem : y ∈ {y' | d i x y' ≤ ((⌊d i x y⌋₊ : ℕ) : ℝ) + 1} :=
          Set.mem_setOf.2 (Nat.lt_floor_add_one (d i x y)).le
        rw [Set.indicator_of_mem hmem]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ((⌊d i x y⌋₊ : ℕ) : ℝ) + 1 ≤ 1 + d i x y := by linarith [Nat.floor_le h0]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h1 4)
    _ = ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 4) * μ i {y | d i x y ≤ k + 1} := by
        rw [lintegral_tsum fun k => (measurable_const.indicator (hm k)).aemeasurable]
        refine tsum_congr fun k => ?_
        rw [lintegral_indicator_const (hm k)]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (4 * C * (1 / ((k : ℝ) + 1) ^ 2)) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        refine (mul_le_mul_right (hC i x (k + 1) (by positivity)) _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        rw [div_mul_eq_mul_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (1 + ((k : ℝ) + 1)) ^ 2 ≤ 4 * (k + 1) ^ 2 := by nlinarith
        calc 1 * (C * (1 + ((k : ℝ) + 1)) ^ 2) * (k + 1) ^ 2
            ≤ 1 * (C * (4 * (k + 1) ^ 2)) * (k + 1) ^ 2 := by gcongr
          _ = _ := by ring
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg hnn hsum).symm

theorem Loc.bound {r : ℕ} {f : ∀ i, (Fin (r + 1) → X i) → ℂ} (hG : IsGeo μ d) (hf : Loc d f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i q, ‖f i q‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hf.2 0
  exact ⟨C, hC0, fun i q => by simpa using hC i q 0 0⟩

theorem one_add_pos (hG : IsGeo μ d) (i : I) (x y : X i) : 0 < 1 + d i x y := by
  linarith [hG.nonneg i x y]

theorem one_le_one_add (hG : IsGeo μ d) (i : I) (x y : X i) : 1 ≤ 1 + d i x y := by
  linarith [hG.nonneg i x y]

/-- Decay in two distances at the same time. -/
theorem le_two {C A B t : ℝ} {m k : ℕ} (hC : 0 ≤ C) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h1 : t ≤ C / A ^ (m + k)) (h2 : t ≤ C / B ^ (m + k)) : t ≤ C / (A ^ m * B ^ k) := by
  rcases le_total A B with h | h
  · refine h2.trans ?_
    rw [pow_add]
    gcongr
  · refine h1.trans ?_
    rw [pow_add]
    gcongr

theorem Loc.congr {r : ℕ} {f g : ∀ i, (Fin r → X i) → ℂ} (hf : Loc d f)
    (h : ∀ i q, f i q = g i q) : Loc d g := by
  obtain rfl : f = g := by ext i q; exact h i q
  exact hf

theorem Loc.const_mul {r : ℕ} {f : ∀ i, (Fin r → X i) → ℂ} (hf : Loc d f) (c : ℂ) :
    Loc d (fun i q => c * f i q) := by
  refine ⟨fun i => (hf.1 i).const_mul c, fun m => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hf.2 m
  refine ⟨‖c‖ * C, by positivity, fun i q a b => ?_⟩
  rw [norm_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hC i q a b) (norm_nonneg _)

theorem Loc.add (hG : IsGeo μ d) {r : ℕ} {f g : ∀ i, (Fin r → X i) → ℂ} (hf : Loc d f)
    (hg : Loc d g) : Loc d (fun i q => f i q + g i q) := by
  refine ⟨fun i => (hf.1 i).add (hg.1 i), fun m => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hf.2 m
  obtain ⟨D, hD0, hD⟩ := hg.2 m
  refine ⟨C + D, by positivity, fun i q a b => ?_⟩
  rw [add_div]
  exact (norm_add_le _ _).trans (add_le_add (hC i q a b) (hD i q a b))

theorem Loc.conj {r : ℕ} {f : ∀ i, (Fin r → X i) → ℂ} (hf : Loc d f) :
    Loc d (fun i q => conj (f i q)) := by
  refine ⟨fun i => Complex.continuous_conj.measurable.comp (hf.1 i), fun m => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hf.2 m
  exact ⟨C, hC0, fun i q a b => by rw [RCLike.norm_conj]; exact hC i q a b⟩

theorem Loc.norm {r : ℕ} {f : ∀ i, (Fin r → X i) → ℂ} (hf : Loc d f) :
    Loc d (fun i q => ((‖f i q‖ : ℝ) : ℂ)) := by
  refine ⟨fun i => Complex.measurable_ofReal.comp (hf.1 i).norm, fun m => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hf.2 m
  exact ⟨C, hC0, fun i q a b => by simpa using hC i q a b⟩

theorem measurable_reindex {Y : Type} [MeasurableSpace Y] {r s : ℕ} (σ : Fin r → Fin s) :
    Measurable fun (q : Fin s → Y) (a : Fin r) => q (σ a) :=
  measurable_pi_iff.2 fun a => measurable_pi_apply (σ a)

/-- Renaming of variables. -/
theorem Loc.reindex {r s : ℕ} {f : ∀ i, (Fin r → X i) → ℂ} (hf : Loc d f) (σ : Fin r → Fin s)
    (hσ : ∀ k, ∃ a, σ a = k) : Loc d (fun i q => f i (fun a => q (σ a))) := by
  refine ⟨fun i => (hf.1 i).comp (measurable_reindex σ), fun m => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hf.2 m
  refine ⟨C, hC0, fun i q a b => ?_⟩
  obtain ⟨a, rfl⟩ := hσ a
  obtain ⟨b, rfl⟩ := hσ b
  exact hC i _ a b

/-- Products along a shared variable stay localized. -/
theorem Loc.mul (hG : IsGeo μ d) {r s t : ℕ} {f : ∀ i, (Fin r → X i) → ℂ}
    {g : ∀ i, (Fin s → X i) → ℂ} (hf : Loc d f) (hg : Loc d g) (σ : Fin r → Fin t)
    (τ : Fin s → Fin t) (hcover : ∀ k, (∃ a, σ a = k) ∨ ∃ b, τ b = k)
    (hlink : ∃ a b, σ a = τ b) :
    Loc d (fun i q => f i (fun a => q (σ a)) * g i (fun a => q (τ a))) := by
  refine ⟨fun i => ((hf.1 i).comp (measurable_reindex σ)).mul
    ((hg.1 i).comp (measurable_reindex τ)), fun m => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hf.2 m
  obtain ⟨D, hD0, hD⟩ := hg.2 m
  obtain ⟨a₀, b₀, h₀⟩ := hlink
  refine ⟨C * D, by positivity, fun i q => ?_⟩
  have hf0 : ∀ a b, ‖f i fun a => q (σ a)‖ ≤ C / (1 + d i (q (σ a)) (q (σ b))) ^ m :=
    fun a b => hC i _ a b
  have hg0 : ∀ a b, ‖g i fun a => q (τ a)‖ ≤ D / (1 + d i (q (τ a)) (q (τ b))) ^ m :=
    fun a b => hD i _ a b
  have hf1 : ‖f i fun a => q (σ a)‖ ≤ C := by simpa [hG.self] using hf0 a₀ a₀
  have hg1 : ‖g i fun a => q (τ a)‖ ≤ D := by simpa [hG.self] using hg0 b₀ b₀
  have mixed : ∀ a b, ‖f i (fun a => q (σ a)) * g i (fun a => q (τ a))‖ ≤
      C * D / (1 + d i (q (σ a)) (q (τ b))) ^ m := by
    intro a b
    have p1 := one_add_pos hG i (q (σ a)) (q (σ a₀))
    have p2 := one_add_pos hG i (q (τ b₀)) (q (τ b))
    have p3 := one_add_pos hG i (q (σ a)) (q (τ b))
    rw [norm_mul]
    calc _ ≤ C / (1 + d i (q (σ a)) (q (σ a₀))) ^ m * (D / (1 + d i (q (τ b₀)) (q (τ b))) ^ m) :=
          mul_le_mul (hf0 a a₀) (hg0 b₀ b) (norm_nonneg _) (by positivity)
      _ = C * D / ((1 + d i (q (σ a)) (q (σ a₀))) * (1 + d i (q (τ b₀)) (q (τ b)))) ^ m := by
          rw [mul_pow, div_mul_div_comm]
      _ ≤ _ := by
          gcongr
          have := hG.tri i (q (σ a)) (q (σ a₀)) (q (τ b))
          rw [h₀] at this ⊢
          nlinarith [hG.nonneg i (q (σ a)) (q (τ b₀)), hG.nonneg i (q (τ b₀)) (q (τ b))]
  intro a b
  rcases hcover a with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hcover b with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have p3 := one_add_pos hG i (q (σ a)) (q (σ b))
    rw [norm_mul, mul_div_right_comm]
    exact mul_le_mul (hf0 a b) hg1 (norm_nonneg _) (by positivity)
  · exact mixed a b
  · rw [hG.comm]; exact mixed b a
  · have p3 := one_add_pos hG i (q (τ a)) (q (τ b))
    rw [norm_mul, mul_div_assoc]
    exact mul_le_mul hf1 (hg0 a b) (norm_nonneg _) hC0

theorem measurable_vecCons {Y : Type} [MeasurableSpace Y] {r : ℕ} :
    Measurable fun p : Y × (Fin r → Y) => (vecCons p.1 p.2 : Fin (r + 1) → Y) := by
  refine measurable_pi_iff.2 fun a => ?_
  refine Fin.cases ?_ (fun a => ?_) a
  · simpa using measurable_fst
  · simpa [Function.comp_def] using (measurable_pi_apply a).comp measurable_snd

/-- Uniform tails of the integral over the first variable. -/
theorem Loc.tail (hG : IsGeo μ d) {r : ℕ} {f : ∀ i, (Fin (r + 1) → X i) → ℂ} (hf : Loc d f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i q (a : Fin r) (A : Set (X i)) (ρ : ℝ), 0 ≤ ρ → MeasurableSet A →
      (∀ w ∈ A, ρ ≤ d i (q a) w) →
      ∫⁻ w in A, ‖f i (vecCons w q)‖ₑ ∂μ i ≤ ENNReal.ofReal (K / (1 + ρ)) := by
  obtain ⟨K, hK0, hK⟩ := hG.decay_integral
  obtain ⟨C, hC0, hC⟩ := hf.2 5
  refine ⟨C * K, by positivity, fun i q a A ρ hρ hA h => ?_⟩
  calc ∫⁻ w in A, ‖f i (vecCons w q)‖ₑ ∂μ i
      ≤ ∫⁻ w in A, ENNReal.ofReal (C / (1 + ρ)) * ENNReal.ofReal (1 / (1 + d i (q a) w) ^ 4) ∂μ i := by
        refine setLIntegral_mono' hA fun w hw => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm_eq_enorm]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := hC i (vecCons w q) a.succ 0
        simp only [cons_val_succ, cons_val_zero] at h1
        refine h1.trans ?_
        have p := one_add_pos hG i (q a) w
        rw [div_mul_div_comm, mul_one, pow_succ']
        gcongr
        exact h w hw
    _ ≤ ∫⁻ w, ENNReal.ofReal (C / (1 + ρ)) * ENNReal.ofReal (1 / (1 + d i (q a) w) ^ 4) ∂μ i :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (C / (1 + ρ)) * ∫⁻ w, ENNReal.ofReal (1 / (1 + d i (q a) w) ^ 4) ∂μ i := by
        rw [lintegral_const_mul]
        have := hG.meas i (q a)
        fun_prop
    _ ≤ ENNReal.ofReal (C / (1 + ρ)) * ENNReal.ofReal K := by gcongr; exact hK i (q a)
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

theorem Loc.meas_cons {r : ℕ} {f : ∀ i, (Fin (r + 1) → X i) → ℂ} (hf : Loc d f) (i : I)
    (q : Fin r → X i) : Measurable fun w => f i (vecCons w q) :=
  ((hf.1 i).comp measurable_vecCons).comp measurable_prodMk_right

theorem Loc.integrable (hG : IsGeo μ d) {r : ℕ} {f : ∀ i, (Fin (r + 2) → X i) → ℂ} (hf : Loc d f)
    (i : I) (q : Fin (r + 1) → X i) : Integrable (fun w => f i (vecCons w q)) (μ i) := by
  obtain ⟨K, hK0, hK⟩ := hf.tail hG
  refine ⟨(hf.meas_cons i q).aestronglyMeasurable, ?_⟩
  have := hK i q 0 Set.univ 0 le_rfl MeasurableSet.univ fun w _ => hG.nonneg i _ _
  rw [Measure.restrict_univ] at this
  exact this.trans_lt ENNReal.ofReal_lt_top

variable [∀ i, SFinite (μ i)]

/-- Integration over one variable keeps a kernel localized. -/
theorem Loc.int (hG : IsGeo μ d) {r : ℕ} {f : ∀ i, (Fin (r + 2) → X i) → ℂ} (hf : Loc d f) :
    Loc d (fun i (q : Fin (r + 1) → X i) => ∫ w, f i (vecCons w q) ∂μ i) := by
  constructor
  · intro i
    have h1 : StronglyMeasurable fun p : (Fin (r + 1) → X i) × X i => f i (vecCons p.2 p.1) :=
      ((hf.1 i).comp (measurable_vecCons.comp measurable_swap)).stronglyMeasurable
    exact h1.integral_prod_right'.measurable
  · intro m
    obtain ⟨K, hK0, hK⟩ := hG.decay_integral
    obtain ⟨C, hC0, hC⟩ := hf.2 (m + 4)
    refine ⟨C * K, by positivity, fun i q a b => ?_⟩
    have p := one_add_pos hG i (q a) (q b)
    have h1 : ‖∫ w, f i (vecCons w q) ∂μ i‖ₑ ≤
        ENNReal.ofReal (C * K / (1 + d i (q a) (q b)) ^ m) := by
      calc _ ≤ ∫⁻ w, ‖f i (vecCons w q)‖ₑ ∂μ i := enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ w, ENNReal.ofReal (C / (1 + d i (q a) (q b)) ^ m) *
              ENNReal.ofReal (1 / (1 + d i (q a) w) ^ 4) ∂μ i := by
            refine lintegral_mono fun w => ?_
            rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm_eq_enorm]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_mul_div_comm, mul_one]
            exact le_two hC0 (one_le_one_add hG i _ _) (one_le_one_add hG i _ _)
              (hC i (vecCons w q) a.succ b.succ) (hC i (vecCons w q) a.succ 0)
        _ = ENNReal.ofReal (C / (1 + d i (q a) (q b)) ^ m) *
              ∫⁻ w, ENNReal.ofReal (1 / (1 + d i (q a) w) ^ 4) ∂μ i := by
            rw [lintegral_const_mul]
            have := hG.meas i (q a)
            fun_prop
        _ ≤ ENNReal.ofReal (C / (1 + d i (q a) (q b)) ^ m) * ENNReal.ofReal K := by
            gcongr; exact hK i (q a)
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    rw [← ofReal_norm_eq_enorm] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

/-- The integral of the absolute value over the first variable. -/
def nint (μ : ∀ i, Measure (X i)) {r : ℕ} (f : ∀ i, (Fin (r + 1) → X i) → ℂ) :
    ∀ i, (Fin r → X i) → ℂ :=
  fun i q => ∫ w, ((‖f i (vecCons w q)‖ : ℝ) : ℂ) ∂μ i

theorem lintegral_nint (hG : IsGeo μ d) {r : ℕ} {f : ∀ i, (Fin (r + 2) → X i) → ℂ} (hf : Loc d f)
    (i : I) (q : Fin (r + 1) → X i) :
    ∫⁻ w, ‖f i (vecCons w q)‖ₑ ∂μ i = ‖nint μ f i q‖ₑ := by
  have h := (hf.integrable hG i q).norm
  rw [nint, integral_complex_ofReal, ← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_of_nonneg
    (integral_nonneg fun w => norm_nonneg _), ofReal_integral_eq_lintegral_ofReal h
    (Eventually.of_forall fun w => norm_nonneg _)]
  simp only [ofReal_norm_eq_enorm]

end Loc

end

section

open scoped ComplexConjugate InnerProductSpace ENNReal
open MeasureTheory Complex Finset Filter Topology Matrix

/-! ### The plane -/

/-- The measure `d²z / π`. -/
def planeMeasure : Measure ℂ := ENNReal.ofReal (1 / Real.pi) • volume

instance : SFinite planeMeasure := by unfold planeMeasure; infer_instance

/-- The Euclidean distance. -/
def planeDist (a b : ℂ) : ℝ := ‖a - b‖

theorem integral_planeMeasure (f : ℂ → ℂ) :
    ∫ w, f w ∂planeMeasure = ∫ w, f w * ((1 / Real.pi : ℝ) : ℂ) := by
  rw [planeMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_mul_const, ← Complex.coe_smul, smul_eq_mul, mul_comm]

theorem lintegral_planeMeasure_le (f : ℂ → ℝ≥0∞) :
    ∫⁻ w, f w ∂planeMeasure ≤ ∫⁻ w, f w := by
  rw [planeMeasure, lintegral_smul_measure, smul_eq_mul]
  have : ENNReal.ofReal (1 / Real.pi) ≤ 1 := by
    rw [ENNReal.ofReal_le_one, div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  calc _ ≤ 1 * ∫⁻ w, f w := by gcongr
    _ = _ := one_mul _

theorem plane_geo : IsGeo (I := Unit) (X := fun _ => ℂ) (fun _ => planeMeasure)
    (fun _ => planeDist) where
  meas _ x := by unfold planeDist; fun_prop
  self _ x := by simp [planeDist]
  nonneg _ x y := norm_nonneg _
  comm _ x y := norm_sub_rev _ _
  tri _ x y z := norm_sub_le_norm_sub_add_norm_sub _ _ _
  growth := by
    refine ⟨1, zero_le_one, fun _ x r hr => ?_⟩
    have h1 : {y | planeDist x y ≤ r} = Metric.closedBall x r := by
      ext y
      simp [planeDist, dist_eq_norm, norm_sub_rev]
    rw [h1, planeMeasure, Measure.smul_apply, Complex.volume_closedBall, smul_eq_mul]
    have h2 : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [h2, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 1 / Real.pi * (r ^ 2 * Real.pi) = r ^ 2 := by
      field_simp
    rw [this]
    nlinarith

theorem gauss_decay (N m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
    Real.exp (-t ^ 2 / 2) * (1 + t) ^ N ≤ C / (1 + t) ^ m := by
  refine ⟨(N + m).factorial * Real.exp (3 / 2), by positivity, fun t ht => ?_⟩
  rw [le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
  have h1 := Real.pow_div_factorial_le_exp (1 + t) (by positivity) (N + m)
  rw [div_le_iff₀ (by positivity)] at h1
  calc Real.exp (-t ^ 2 / 2) * (1 + t) ^ (N + m)
      ≤ Real.exp (-t ^ 2 / 2) * (Real.exp (1 + t) * (N + m).factorial) := by gcongr
    _ = (N + m).factorial * Real.exp (-t ^ 2 / 2 + (1 + t)) := by
        rw [← mul_assoc, ← Real.exp_add, mul_comm]
    _ ≤ _ := by
        gcongr
        nlinarith [sq_nonneg (t - 1)]

theorem norm_cexp_gauss (a b : ℂ) :
    ‖exp (a * conj b - ((‖a‖ : ℂ) ^ 2 + (‖b‖ : ℂ) ^ 2) / 2)‖ = Real.exp (-‖a - b‖ ^ 2 / 2) := by
  rw [Complex.norm_exp]
  congr 1
  have h1 : (((‖a‖ : ℂ) ^ 2 + (‖b‖ : ℂ) ^ 2) / 2).re = (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
    have : ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) / 2 = (((‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [Complex.sub_re, h1, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im]
  ring

theorem norm_planarU (j : ℕ) (a b : ℂ) :
    ‖planarU j a b‖ = Real.exp (-‖a - b‖ ^ 2 / 2) * ‖a - b‖ ^ j / √(j.factorial) := by
  rw [planarU, norm_div, norm_mul, norm_cexp_gauss, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem norm_planarV (p : ℕ) (a b : ℂ) :
    ‖planarV p a b‖ = Real.exp (-‖a - b‖ ^ 2) * (√2 * ‖a - b‖) ^ p / √(p.factorial) := by
  have h : exp (2 * (a * conj b) - ((‖a‖ : ℂ) ^ 2 + (‖b‖ : ℂ) ^ 2)) =
      exp (a * conj b - ((‖a‖ : ℂ) ^ 2 + (‖b‖ : ℂ) ^ 2) / 2) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [planarV, h, norm_div, norm_mul, norm_pow, norm_cexp_gauss, norm_pow, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.exp_nat_mul]
  congr 3
  push_cast
  ring

theorem planarU_decay (j m : ℕ) : ∃ C : ℝ, ∀ a b, ‖planarU j a b‖ ≤ C / (1 + ‖a - b‖) ^ m := by
  obtain ⟨C, hC0, hC⟩ := gauss_decay j m
  refine ⟨C, fun a b => ?_⟩
  rw [norm_planarU]
  refine le_trans ?_ (hC _ (norm_nonneg (a - b)))
  have h1 : (1 : ℝ) ≤ √(j.factorial) := Real.one_le_sqrt.2 (by exact_mod_cast j.factorial_pos)
  refine (div_le_self (by positivity) h1).trans ?_
  gcongr
  linarith

theorem planarV_decay (p m : ℕ) : ∃ C : ℝ, ∀ a b, ‖planarV p a b‖ ≤ C / (1 + ‖a - b‖) ^ m := by
  obtain ⟨C, hC0, hC⟩ := gauss_decay p m
  refine ⟨√2 ^ p * C, fun a b => ?_⟩
  rw [norm_planarV]
  have h1 : (1 : ℝ) ≤ √(p.factorial) := Real.one_le_sqrt.2 (by exact_mod_cast p.factorial_pos)
  refine (div_le_self (by positivity) h1).trans ?_
  rw [mul_div_assoc]
  calc Real.exp (-‖a - b‖ ^ 2) * (√2 * ‖a - b‖) ^ p
      ≤ Real.exp (-‖a - b‖ ^ 2 / 2) * (√2 * (1 + ‖a - b‖)) ^ p := by
        gcongr
        · nlinarith [sq_nonneg ‖a - b‖]
        · linarith
    _ = √2 ^ p * (Real.exp (-‖a - b‖ ^ 2 / 2) * (1 + ‖a - b‖) ^ p) := by
        rw [mul_pow]; ring
    _ ≤ _ := by gcongr; exact hC _ (norm_nonneg _)

/-- A two-point kernel with rapid decay is localized. -/
theorem loc_two {I : Type} {X : I → Type} [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    {d : ∀ i, X i → X i → ℝ} (hG : IsGeo μ d) (k : ∀ i, X i → X i → ℂ)
    (hm : ∀ i, Measurable fun q : Fin 2 → X i => k i (q 0) (q 1))
    (hk : ∀ m : ℕ, ∃ C : ℝ, ∀ i x y, ‖k i x y‖ ≤ C / (1 + d i x y) ^ m) :
    Loc d fun i (q : Fin 2 → X i) => k i (q 0) (q 1) := by
  refine ⟨hm, fun m => ?_⟩
  obtain ⟨C, hC⟩ := hk m
  refine ⟨|C|, abs_nonneg _, fun i q a b => ?_⟩
  have h1 : ‖k i (q 0) (q 1)‖ ≤ |C| / (1 + d i (q 0) (q 1)) ^ m := by
    refine (hC i _ _).trans ?_
    have := one_add_pos hG i (q 0) (q 1)
    gcongr
    exact le_abs_self C
  have h2 : ‖k i (q 0) (q 1)‖ ≤ |C| :=
    h1.trans (div_le_self (abs_nonneg _) (one_le_pow₀ (one_le_one_add hG i _ _)))
  fin_cases a <;> fin_cases b
  · simpa [hG.self] using h2
  · exact h1
  · rw [hG.comm]; exact h1
  · simpa [hG.self] using h2

theorem planarU_loc (j : ℕ) : Loc (I := Unit) (X := fun _ => ℂ) (fun _ => planeDist)
    fun _ (q : Fin 2 → ℂ) => planarU j (q 0) (q 1) := by
  refine loc_two plane_geo (fun _ => planarU j) (fun _ => ?_) fun m => ?_
  · unfold planarU; fun_prop
  · obtain ⟨C, hC⟩ := planarU_decay j m
    exact ⟨C, fun _ => hC⟩

theorem planarV_loc (p : ℕ) : Loc (I := Unit) (X := fun _ => ℂ) (fun _ => planeDist)
    fun _ (q : Fin 2 → ℂ) => planarV p (q 0) (q 1) := by
  refine loc_two plane_geo (fun _ => planarV p) (fun _ => ?_) fun m => ?_
  · unfold planarV; fun_prop
  · obtain ⟨C, hC⟩ := planarV_decay p m
    exact ⟨C, fun _ => hC⟩

/-! ### Charts -/

variable {S : ℕ → JetSystem} (hS : AsymptoticallyPlanar S)

theorem AsymptoticallyPlanar.geo :
    IsGeo (X := fun n => (S n).X) (fun n => (S n).μ) hS.d where
  meas n x := (hS.d_meas n).comp measurable_prodMk_left
  self := hS.d_self
  nonneg := hS.d_nonneg
  comm := hS.d_comm
  tri := hS.d_tri
  growth := by
    obtain ⟨C, hC⟩ := hS.growth
    refine ⟨|C|, abs_nonneg _, fun n x r hr => ?_⟩
    rw [← ENNReal.ofReal_toReal (measure_ne_top (S n).μ _)]
    refine ENNReal.ofReal_le_ofReal ((hC n x r hr).trans ?_)
    gcongr
    exact le_abs_self C

theorem PlanarChart.map_restrict {T : JetSystem} {d : T.X → T.X → ℝ} {κ : ℝ} {N : ℕ} {R ε : ℝ}
    {o : T.X} (c : PlanarChart T d κ N R ε o) :
    T.μ.restrict (c.χ '' Metric.ball 0 R) =
      Measure.map c.χ ((volume.restrict (Metric.ball 0 R)).withDensity
        fun z => ENNReal.ofReal (c.dens z / Real.pi)) := by
  ext s hs
  have h := c.integral (s.indicator 1) (measurable_one.indicator hs)
  rw [lintegral_indicator_one hs] at h
  rw [h, Measure.map_apply c.χ_meas hs, withDensity_apply _ (c.χ_meas hs),
    ← lintegral_indicator (c.χ_meas hs)]
  refine lintegral_congr fun z => ?_
  by_cases hz : c.χ z ∈ s
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ c.χ ⁻¹' s from hz)]
    simp
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show z ∉ c.χ ⁻¹' s from hz)]
    simp

/-- Points near the centre have bounded coordinates in every sufficiently precise chart. -/
theorem AsymptoticallyPlanar.chart_lower (ρ : ℝ) : ∃ R₁ : ℝ, ∀ R : ℝ, 0 < R →
    ∀ᶠ p : ℕ in atTop, ∀ᶠ n in atTop, ∀ (o : (S n).X)
      (c : PlanarChart (S n) (hS.d n) hS.κ p R (1 / ((p : ℝ) + 1)) o) (z : ℂ),
      ‖z‖ < R → hS.d n o (c.χ z) ≤ ρ → ‖z‖ ≤ R₁ := by
  have hκ : 0 < hS.κ := zero_lt_one.trans_le hS.κ_pos
  set R' : ℝ := hS.κ * (|ρ| + 1) with hR'
  have hR'0 : 0 < R' := by positivity
  set e : ℝ := Real.exp (-R' ^ 2 / 2) with he
  have he0 : 0 < e := Real.exp_pos _
  refine ⟨R' + 2, fun R hR => ?_⟩
  have hp : ∀ᶠ p : ℕ in atTop, 1 / ((p : ℝ) + 1) < e / 4 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (by positivity)
  filter_upwards [hp] with p hp
  filter_upwards [hS.chart 0 R' (e / 4) hR'0 (by positivity)] with n hn o c z hz hd
  obtain ⟨c'⟩ := hn o
  have hmem : c.χ z ∈ c'.χ '' Metric.ball 0 R' := by
    refine c'.sup _ (hd.trans ?_)
    rw [hR', mul_div_cancel_left₀ _ hκ.ne']
    linarith [le_abs_self ρ]
  obtain ⟨z', hz', hzz⟩ := hmem
  rw [mem_ball_zero_iff] at hz'
  have k1 := c'.kerU 0 le_rfl 0 z' (by simpa using hR'0) hz'
  have k2 := c.kerU 0 (Nat.zero_le _) 0 z (by simpa using hR) hz
  rw [c'.center, hzz] at k1
  rw [c.center] at k2
  have n1 : ‖conj (c'.gauge 0) * c'.gauge z' * c'.rot z' ^ 0 * planarU 0 0 z'‖ =
      Real.exp (-‖z'‖ ^ 2 / 2) := by
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, c'.gauge_norm, c'.gauge_norm, norm_planarU]
    simp
  have n2 : ‖conj (c.gauge 0) * c.gauge z * c.rot z ^ 0 * planarU 0 0 z‖ =
      Real.exp (-‖z‖ ^ 2 / 2) := by
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, c.gauge_norm, c.gauge_norm, norm_planarU]
    simp
  have h1 : e ≤ Real.exp (-‖z'‖ ^ 2 / 2) := by
    refine Real.exp_le_exp.2 ?_
    nlinarith [norm_nonneg z']
  have h2 : Real.exp (-‖z'‖ ^ 2 / 2) ≤ Real.exp (-‖z‖ ^ 2 / 2) + e / 2 := by
    rw [← n1, ← n2]
    have t1 := norm_sub_norm_le (conj (c'.gauge 0) * c'.gauge z' * c'.rot z' ^ 0 * planarU 0 0 z')
      ⟪(S n).u 0 o, (S n).u 0 (c.χ z)⟫_ℂ
    have t2 := norm_sub_norm_le ⟪(S n).u 0 o, (S n).u 0 (c.χ z)⟫_ℂ
      (conj (c.gauge 0) * c.gauge z * c.rot z ^ 0 * planarU 0 0 z)
    rw [norm_sub_rev] at t1
    linarith
  by_contra hlt
  push Not at hlt
  have h3 : Real.exp (-‖z‖ ^ 2 / 2) ≤ e * Real.exp (-2) := by
    rw [he, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have h4 : Real.exp (-2) ≤ 1 / 3 := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    linarith [Real.add_one_le_exp (2 : ℝ)]
  nlinarith

/-! ### Kernels -/

/-- Phases at the arguments of a kernel: all of modulus one. -/
def UnitPhase {r : ℕ} (t : Fin r → ℂ × ℂ) : Prop := ∀ a, ‖(t a).1‖ = 1 ∧ ‖(t a).2‖ = 1

/-- The phases of a chart at a tuple of points. -/
def PlanarChart.phase {T : JetSystem} {d : T.X → T.X → ℝ} {κ : ℝ} {N : ℕ} {R ε : ℝ}
    {o : T.X} (c : PlanarChart T d κ N R ε o) {r : ℕ} (z : Fin r → ℂ) (a : Fin r) : ℂ × ℂ :=
  (c.gauge (z a), c.rot (z a))

theorem PlanarChart.phase_unit {T : JetSystem} {d : T.X → T.X → ℝ} {κ : ℝ} {N : ℕ} {R ε : ℝ}
    {o : T.X} (c : PlanarChart T d κ N R ε o) {r : ℕ} (z : Fin r → ℂ) : UnitPhase (c.phase z) :=
  fun a => ⟨c.gauge_norm (z a), c.rot_norm (z a)⟩

/-- In good charts the kernels `f n` converge, on bounded sets and uniformly in the centre, to the
planar kernel `G` multiplied by the phase `Θ`. -/
def Lim {r : ℕ} (f : ∀ n, (Fin r → (S n).X) → ℂ) (G : (Fin r → ℂ) → ℂ)
    (Θ : (Fin r → ℂ × ℂ) → ℂ) : Prop :=
  ∀ R₀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ᶠ p : ℕ in atTop, ∀ᶠ n in atTop, ∀ (o : (S n).X)
    (c : PlanarChart (S n) (hS.d n) hS.κ p R (1 / ((p : ℝ) + 1)) o) (z : Fin r → ℂ),
    (∀ a, ‖z a‖ < R₀) → ‖f n (fun a => c.χ (z a)) - Θ (c.phase z) * G z‖ ≤ ε

/-- A localized family of kernels with a localized planar limit. -/
structure IsKer {r : ℕ} (f : ∀ n, (Fin r → (S n).X) → ℂ) (G : (Fin r → ℂ) → ℂ)
    (Θ : (Fin r → ℂ × ℂ) → ℂ) : Prop where
  loc : Loc (X := fun n => (S n).X) hS.d f
  locP : Loc (I := Unit) (X := fun _ => ℂ) (fun _ => planeDist) (fun _ => G)
  lim : Lim hS f G Θ
  unit : ∀ t, UnitPhase t → ‖Θ t‖ = 1

namespace IsKer

variable {hS}

theorem congr {r : ℕ} {f f' : ∀ n, (Fin r → (S n).X) → ℂ} {G G' : (Fin r → ℂ) → ℂ}
    {Θ Θ' : (Fin r → ℂ × ℂ) → ℂ} (h : IsKer hS f G Θ) (hf : ∀ n q, f' n q = f n q)
    (hG : ∀ z, G' z = G z) (hΘ : ∀ t, UnitPhase t → Θ' t = Θ t) : IsKer hS f' G' Θ' := by
  obtain rfl : f' = f := by ext n q; exact hf n q
  obtain rfl : G' = G := by ext z; exact hG z
  refine ⟨h.loc, h.locP, fun R₀ ε hε => ?_, fun t ht => by rw [hΘ t ht]; exact h.unit t ht⟩
  filter_upwards [h.lim R₀ ε hε] with R h1
  filter_upwards [h1] with p h2
  filter_upwards [h2] with n h3 o c z hz
  rw [hΘ _ (c.phase_unit z)]
  exact h3 o c z hz

theorem zero {r : ℕ} {Θ : (Fin r → ℂ × ℂ) → ℂ} (hΘ : ∀ t, UnitPhase t → ‖Θ t‖ = 1) :
    IsKer hS (fun _ _ => 0) (fun _ => 0) Θ := by
  refine ⟨⟨fun _ => measurable_const, fun m => ⟨0, le_rfl, by simp⟩⟩,
    ⟨fun _ => measurable_const, fun m => ⟨0, le_rfl, by simp⟩⟩, fun R₀ ε hε => ?_, hΘ⟩
  refine Eventually.of_forall fun R => Eventually.of_forall fun p => Eventually.of_forall
    fun n o c z hz => ?_
  simpa using hε.le

theorem const_mul {r : ℕ} {f : ∀ n, (Fin r → (S n).X) → ℂ} {G : (Fin r → ℂ) → ℂ}
    {Θ : (Fin r → ℂ × ℂ) → ℂ} (h : IsKer hS f G Θ) (k : ℂ) :
    IsKer hS (fun n q => k * f n q) (fun z => k * G z) Θ := by
  refine ⟨h.loc.const_mul k, h.locP.const_mul k, fun R₀ ε hε => ?_, h.unit⟩
  filter_upwards [h.lim R₀ (ε / (‖k‖ + 1)) (by positivity)] with R h1
  filter_upwards [h1] with p h2
  filter_upwards [h2] with n h3 o c z hz
  have h4 := h3 o c z hz
  rw [show k * f n (fun a => c.χ (z a)) - Θ (c.phase z) * (k * G z) =
    k * (f n (fun a => c.χ (z a)) - Θ (c.phase z) * G z) by ring, norm_mul]
  calc ‖k‖ * _ ≤ (‖k‖ + 1) * (ε / (‖k‖ + 1)) := by gcongr; linarith
    _ = ε := by field_simp

theorem add {r : ℕ} {f g : ∀ n, (Fin r → (S n).X) → ℂ} {G G' : (Fin r → ℂ) → ℂ}
    {Θ : (Fin r → ℂ × ℂ) → ℂ} (h : IsKer hS f G Θ) (h' : IsKer hS g G' Θ) :
    IsKer hS (fun n q => f n q + g n q) (fun z => G z + G' z) Θ := by
  refine ⟨h.loc.add hS.geo h'.loc, h.locP.add plane_geo h'.locP, fun R₀ ε hε => ?_, h.unit⟩
  filter_upwards [h.lim R₀ (ε / 2) (by positivity), h'.lim R₀ (ε / 2) (by positivity)] with R h1 h1'
  filter_upwards [h1, h1'] with p h2 h2'
  filter_upwards [h2, h2'] with n h3 h3' o c z hz
  rw [show f n (fun a => c.χ (z a)) + g n (fun a => c.χ (z a)) - Θ (c.phase z) * (G z + G' z) =
    (f n (fun a => c.χ (z a)) - Θ (c.phase z) * G z) +
      (g n (fun a => c.χ (z a)) - Θ (c.phase z) * G' z) by ring]
  refine (norm_add_le _ _).trans ?_
  linarith [h3 o c z hz, h3' o c z hz]

theorem sub {r : ℕ} {f g : ∀ n, (Fin r → (S n).X) → ℂ} {G G' : (Fin r → ℂ) → ℂ}
    {Θ : (Fin r → ℂ × ℂ) → ℂ} (h : IsKer hS f G Θ) (h' : IsKer hS g G' Θ) :
    IsKer hS (fun n q => f n q - g n q) (fun z => G z - G' z) Θ :=
  (h.add (h'.const_mul (-1))).congr (fun n q => by ring) (fun z => by ring) fun _ _ => rfl

theorem sum {r : ℕ} {ι : Type} (s : Finset ι) {f : ι → ∀ n, (Fin r → (S n).X) → ℂ}
    {G : ι → (Fin r → ℂ) → ℂ} {Θ : (Fin r → ℂ × ℂ) → ℂ} (hΘ : ∀ t, UnitPhase t → ‖Θ t‖ = 1)
    (h : ∀ i ∈ s, IsKer hS (f i) (G i) Θ) :
    IsKer hS (fun n q => ∑ i ∈ s, f i n q) (fun z => ∑ i ∈ s, G i z) Θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero hΘ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem cconj {r : ℕ} {f : ∀ n, (Fin r → (S n).X) → ℂ} {G : (Fin r → ℂ) → ℂ}
    {Θ : (Fin r → ℂ × ℂ) → ℂ} (h : IsKer hS f G Θ) :
    IsKer hS (fun n q => conj (f n q)) (fun z => conj (G z)) (fun t => conj (Θ t)) := by
  refine ⟨h.loc.conj, h.locP.conj, fun R₀ ε hε => ?_, fun t ht => by
    rw [RCLike.norm_conj]; exact h.unit t ht⟩
  filter_upwards [h.lim R₀ ε hε] with R h1
  filter_upwards [h1] with p h2
  filter_upwards [h2] with n h3 o c z hz
  rw [← map_mul, ← map_sub, RCLike.norm_conj]
  exact h3 o c z hz

theorem norm {r : ℕ} {f : ∀ n, (Fin r → (S n).X) → ℂ} {G : (Fin r → ℂ) → ℂ}
    {Θ : (Fin r → ℂ × ℂ) → ℂ} (h : IsKer hS f G Θ) :
    IsKer hS (fun n q => ((‖f n q‖ : ℝ) : ℂ)) (fun z => ((‖G z‖ : ℝ) : ℂ)) (fun _ => 1) := by
  refine ⟨h.loc.norm, h.locP.norm, fun R₀ ε hε => ?_, fun t ht => norm_one⟩
  filter_upwards [h.lim R₀ ε hε] with R h1
  filter_upwards [h1] with p h2
  filter_upwards [h2] with n h3 o c z hz
  have h4 := abs_norm_sub_norm_le (f n fun a => c.χ (z a)) (Θ (c.phase z) * G z)
  rw [norm_mul, h.unit _ (c.phase_unit z), one_mul] at h4
  rw [one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h4.trans (h3 o c z hz)

theorem reindex {r s : ℕ} {f : ∀ n, (Fin r → (S n).X) → ℂ} {G : (Fin r → ℂ) → ℂ}
    {Θ : (Fin r → ℂ × ℂ) → ℂ} (h : IsKer hS f G Θ) (σ : Fin r → Fin s)
    (hσ : ∀ k, ∃ a, σ a = k) :
    IsKer hS (fun n q => f n (fun a => q (σ a))) (fun z => G (fun a => z (σ a)))
      (fun t => Θ (fun a => t (σ a))) := by
  refine ⟨h.loc.reindex σ hσ, h.locP.reindex σ hσ, fun R₀ ε hε => ?_, fun t ht =>
    h.unit _ fun a => ht (σ a)⟩
  filter_upwards [h.lim R₀ ε hε] with R h1
  filter_upwards [h1] with p h2
  filter_upwards [h2] with n h3 o c z hz
  exact h3 o c (fun a => z (σ a)) fun a => hz (σ a)

theorem mul {r s t : ℕ} {f : ∀ n, (Fin (r + 1) → (S n).X) → ℂ} {G : (Fin (r + 1) → ℂ) → ℂ}
    {Θ : (Fin (r + 1) → ℂ × ℂ) → ℂ} {g : ∀ n, (Fin (s + 1) → (S n).X) → ℂ}
    {G' : (Fin (s + 1) → ℂ) → ℂ} {Θ' : (Fin (s + 1) → ℂ × ℂ) → ℂ}
    (h : IsKer hS f G Θ) (h' : IsKer hS g G' Θ') (σ : Fin (r + 1) → Fin t)
    (τ : Fin (s + 1) → Fin t) (hcover : ∀ k, (∃ a, σ a = k) ∨ ∃ b, τ b = k)
    (hlink : ∃ a b, σ a = τ b) :
    IsKer hS (fun n q => f n (fun a => q (σ a)) * g n (fun a => q (τ a)))
      (fun z => G (fun a => z (σ a)) * G' (fun a => z (τ a)))
      (fun u => Θ (fun a => u (σ a)) * Θ' (fun a => u (τ a))) := by
  refine ⟨h.loc.mul hS.geo h'.loc σ τ hcover hlink, h.locP.mul plane_geo h'.locP σ τ hcover hlink,
    fun R₀ ε hε => ?_, fun u hu => by
      rw [norm_mul, h.unit _ fun a => hu (σ a), h'.unit _ fun a => hu (τ a), one_mul]⟩
  obtain ⟨C, hC0, hC⟩ := h.loc.bound hS.geo
  obtain ⟨D, hD0, hD⟩ := h'.locP.bound plane_geo
  have hpos : 0 < ε / (C + D + 1) := by positivity
  filter_upwards [h.lim R₀ _ hpos, h'.lim R₀ _ hpos] with R h1 h1'
  filter_upwards [h1, h1'] with p h2 h2'
  filter_upwards [h2, h2'] with n h3 h3' o c z hz
  have e1 := h3 o c (fun a => z (σ a)) fun a => hz (σ a)
  have e2 := h3' o c (fun a => z (τ a)) fun a => hz (τ a)
  have b1 := hC n fun a => c.χ (z (σ a))
  have b2 := hD () fun a => z (τ a)
  have u2 := h'.unit _ (c.phase_unit fun a => z (τ a))
  have hs1 : (fun a => c.phase z (σ a)) = c.phase fun a => z (σ a) := rfl
  have hs2 : (fun a => c.phase z (τ a)) = c.phase fun a => z (τ a) := rfl
  rw [hs1, hs2]
  set x := f n fun a => c.χ (z (σ a))
  set y := g n fun a => c.χ (z (τ a))
  set x' := Θ (c.phase fun a => z (σ a)) * G fun a => z (σ a)
  set y' := Θ' (c.phase fun a => z (τ a)) * G' fun a => z (τ a) with hy'
  have b3 : ‖y'‖ ≤ D := by rw [hy', norm_mul, u2, one_mul]; exact b2
  have e3 : x * y - (Θ (c.phase fun a => z (σ a)) * Θ' (c.phase fun a => z (τ a)) *
      (G (fun a => z (σ a)) * G' fun a => z (τ a))) = x * (y - y') + (x - x') * y' := by
    simp only [x', y']; ring
  rw [e3]
  calc _ ≤ ‖x‖ * ‖y - y'‖ + ‖x - x'‖ * ‖y'‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    _ ≤ C * (ε / (C + D + 1)) + ε / (C + D + 1) * D := by gcongr
    _ = (C + D) / (C + D + 1) * ε := by ring
    _ ≤ 1 * ε := by
        gcongr
        rw [div_le_one (by positivity)]
        linarith
    _ = ε := one_mul ε

end IsKer

theorem comp_vecCons {Y Z : Type} (g : Y → Z) {r : ℕ} (w : Y) (z : Fin r → Y) :
    (fun a => g ((vecCons w z : Fin (r + 1) → Y) a)) = vecCons (g w) (fun a => g (z a)) := by
  funext a
  refine Fin.cases ?_ (fun a => ?_) a <;> simp

end

section

open scoped ComplexConjugate InnerProductSpace ENNReal NNReal
open MeasureTheory Complex Finset Filter Topology Matrix

variable {S : ℕ → JetSystem} {hS : AsymptoticallyPlanar S}

/-- Integrals over a set covered by a chart. -/
theorem PlanarChart.setIntegral {T : JetSystem} {d : T.X → T.X → ℝ} {κ : ℝ} {N : ℕ} {R ε : ℝ}
    {o : T.X} (c : PlanarChart T d κ N R ε o) {D : Set T.X} (hD : MeasurableSet D)
    (hsub : D ⊆ c.χ '' Metric.ball 0 R) {f : T.X → ℂ} (hf : Measurable f) :
    ∫ w in D, f w ∂T.μ =
      ∫ ω in c.χ ⁻¹' D ∩ Metric.ball 0 R, ((c.dens ω / Real.pi).toNNReal : ℝ≥0) • f (c.χ ω) := by
  have h1 : T.μ.restrict D = (T.μ.restrict (c.χ '' Metric.ball 0 R)).restrict D := by
    rw [Measure.restrict_restrict hD, Set.inter_eq_left.2 hsub]
  have hdm : Measurable fun ω => (c.dens ω / Real.pi).toNNReal :=
    (c.dens_meas.div_const _).real_toNNReal
  rw [h1, c.map_restrict, setIntegral_map hD hf.aestronglyMeasurable c.χ_meas.aemeasurable]
  change ∫ x in c.χ ⁻¹' D, f (c.χ x) ∂((volume.restrict (Metric.ball 0 R)).withDensity
    fun z => (((c.dens z / Real.pi).toNNReal : ℝ≥0) : ℝ≥0∞)) = _
  rw [setIntegral_withDensity_eq_setIntegral_smul₀ hdm.aemeasurable _ (c.χ_meas hD),
    Measure.restrict_restrict (c.χ_meas hD)]

/-- The middle part of the integral over one variable. -/
theorem chart_middle {T : JetSystem} {d : T.X → T.X → ℝ} {κ : ℝ} {N : ℕ} {R ε : ℝ}
    {o : T.X} (c : PlanarChart T d κ N R ε o) (hε : ε ≤ 1 / 2) {D : Set T.X}
    (hD : MeasurableSet D) (hsub : D ⊆ c.χ '' Metric.ball 0 R) {f : T.X → ℂ} (hf : Measurable f)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖f x‖ ≤ C) {G : ℂ → ℂ} (hG : Measurable G) {C' : ℝ}
    (hC' : ∀ x, ‖G x‖ ≤ C') {δ R₁ : ℝ} (hR₁ : ∀ ω, ‖ω‖ < R → c.χ ω ∈ D → ‖ω‖ ≤ R₁)
    (h : ∀ ω, ‖ω‖ < R → c.χ ω ∈ D → ‖f (c.χ ω) - G ω‖ ≤ δ) (hδ : 0 ≤ δ) (hε0 : 0 ≤ ε) :
    ‖∫ w in D, f w ∂T.μ - ∫ ω in c.χ ⁻¹' D ∩ Metric.ball 0 R, G ω ∂planeMeasure‖ ≤
      (C * ε + δ) * volume.real (Metric.closedBall (0 : ℂ) R₁) := by
  set B := c.χ ⁻¹' D ∩ Metric.ball 0 R with hB
  have hBm : MeasurableSet B := (c.χ_meas hD).inter measurableSet_ball
  have hBsub : B ⊆ Metric.closedBall 0 R₁ := fun ω hω => by
    rw [mem_closedBall_zero_iff]
    exact hR₁ ω (mem_ball_zero_iff.1 hω.2) hω.1
  have hBfin : volume B < ∞ := (measure_mono hBsub).trans_lt measure_closedBall_lt_top
  have hdm : Measurable fun ω => (c.dens ω / Real.pi).toNNReal :=
    (c.dens_meas.div_const _).real_toNNReal
  have hdens : ∀ ω ∈ B, (((c.dens ω / Real.pi).toNNReal : ℝ≥0) : ℝ) = c.dens ω / Real.pi := by
    intro ω hω
    have := abs_le.1 (c.dens_near ω (mem_ball_zero_iff.1 hω.2))
    exact Real.coe_toNNReal _ (div_nonneg (by linarith) Real.pi_pos.le)
  have hpi : 1 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have hC'0 : 0 ≤ C' := (norm_nonneg _).trans (hC' 0)
  have i1 : IntegrableOn (fun ω => (c.dens ω / Real.pi).toNNReal • f (c.χ ω)) B := by
    refine Measure.integrableOn_of_bounded (M := 2 * C) hBfin.ne
      (hdm.smul (hf.comp c.χ_meas)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' hBm).2 (Eventually.of_forall fun ω hω => ?_)
    rw [NNReal.smul_def, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg _), hdens ω hω]
    have := abs_le.1 (c.dens_near ω (mem_ball_zero_iff.1 hω.2))
    have h3 : c.dens ω / Real.pi ≤ 2 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    exact mul_le_mul h3 (hC _) (norm_nonneg _) zero_le_two
  have i2 : IntegrableOn (fun ω => G ω * ((1 / Real.pi : ℝ) : ℂ)) B := by
    refine Measure.integrableOn_of_bounded (M := C' * (1 / Real.pi)) hBfin.ne
      (hG.mul_const _).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact hC' ω
  have e2 : ∫ ω in B, G ω ∂planeMeasure = ∫ ω in B, G ω * ((1 / Real.pi : ℝ) : ℂ) := by
    rw [planeMeasure, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), integral_mul_const, ← Complex.coe_smul, smul_eq_mul,
      mul_comm]
  rw [c.setIntegral hD hsub hf, e2, ← integral_sub i1 i2]
  have hpt : ∀ ω ∈ B, ‖(c.dens ω / Real.pi).toNNReal • f (c.χ ω) - G ω * ((1 / Real.pi : ℝ) : ℂ)‖ ≤
      C * ε + δ := by
    intro ω hω
    have hω' := mem_ball_zero_iff.1 hω.2
    have k1 := c.dens_near ω hω'
    have k2 := h ω hω' hω.1
    have e3 : (c.dens ω / Real.pi).toNNReal • f (c.χ ω) - G ω * ((1 / Real.pi : ℝ) : ℂ) =
        ((1 / Real.pi : ℝ) : ℂ) * (((c.dens ω - 1 : ℝ) : ℂ) * f (c.χ ω) + (f (c.χ ω) - G ω)) := by
      rw [NNReal.smul_def, hdens ω hω, ← Complex.coe_smul, smul_eq_mul]
      push_cast
      ring
    rw [e3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc 1 / Real.pi * _ ≤ 1 * (‖((c.dens ω - 1 : ℝ) : ℂ) * f (c.χ ω)‖ + ‖f (c.χ ω) - G ω‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ 1 * (ε * C + δ) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          gcongr
          exact hC _
      _ = _ := by ring
  refine (norm_setIntegral_le_of_norm_le_const hBfin hpt).trans ?_
  gcongr
  exact (measure_closedBall_lt_top (μ := volume)).ne

namespace IsKer

/-- **Integration over one variable.** If the phase of the integrated variable cancels, the integral
is again a localized kernel, and its planar limit is the planar integral. -/
theorem int {r : ℕ} {f : ∀ n, (Fin (r + 2) → (S n).X) → ℂ} {G : (Fin (r + 2) → ℂ) → ℂ}
    {Θ : (Fin (r + 2) → ℂ × ℂ) → ℂ} {Θ' : (Fin (r + 1) → ℂ × ℂ) → ℂ} (h : IsKer hS f G Θ)
    (hΘ : ∀ w t, ‖w.1‖ = 1 → ‖w.2‖ = 1 → UnitPhase t → Θ (vecCons w t) = Θ' t) :
    IsKer hS (fun n q => ∫ w, f n (vecCons w q) ∂(S n).μ)
      (fun z => ∫ w, G (vecCons w z) ∂planeMeasure) Θ' := by
  have hκ : 0 < hS.κ := zero_lt_one.trans_le hS.κ_pos
  refine ⟨h.loc.int hS.geo, h.locP.int plane_geo, fun R₀ ε hε => ?_, fun t ht => ?_⟩
  swap
  · rw [← hΘ (1, 1) t (by simp) (by simp) ht]
    refine h.unit _ fun a => ?_
    refine Fin.cases ?_ (fun a => ?_) a
    · simp
    · simpa using ht a
  obtain ⟨K, hK0, hK⟩ := h.loc.tail hS.geo
  obtain ⟨K', hK'0, hK'⟩ := h.locP.tail plane_geo
  obtain ⟨C, hC0, hC⟩ := h.loc.bound hS.geo
  obtain ⟨C', hC'0, hC'⟩ := h.locP.bound plane_geo
  -- the scale of the tails
  obtain ⟨T, hT0, hT1, hT2⟩ : ∃ T : ℝ, 0 ≤ T ∧ K / (1 + T) ≤ ε / 3 ∧ K' / (1 + T) ≤ ε / 3 := by
    refine ⟨3 * (K + K') / ε, by positivity, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      have : ε / 3 * (1 + 3 * (K + K') / ε) = ε / 3 + (K + K') := by field_simp
      linarith
    · rw [div_le_iff₀ (by positivity)]
      have : ε / 3 * (1 + 3 * (K + K') / ε) = ε / 3 + (K + K') := by field_simp
      linarith
  set ρ : ℝ := hS.κ * (1 + |R₀| + T) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  obtain ⟨R₁, hR₁⟩ := hS.chart_lower ρ
  set V : ℝ := volume.real (Metric.closedBall (0 : ℂ) R₁) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set δ : ℝ := ε / (6 * (V + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [h.lim (max |R₀| R₁ + 1) δ hδ0, eventually_ge_atTop (hS.κ * ρ + 1)] with R hR1 hR2
  have hRκ : ρ ≤ R / hS.κ := by rw [le_div_iff₀ hκ, mul_comm]; linarith
  have hρ1 : 1 + |R₀| + T ≤ ρ := by
    rw [hρ]; exact le_mul_of_one_le_left (by positivity) hS.κ_pos
  have hρR : ρ + 1 ≤ R := by
    have := le_mul_of_one_le_left hρ0 hS.κ_pos
    linarith
  have hRpos : 0 < R := by linarith
  have hsmall : ∀ᶠ p : ℕ in atTop, 1 / ((p : ℝ) + 1) < min (1 / 2) (ε / (6 * (C + 1) * (V + 1))) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (by positivity)
  filter_upwards [hR1, hR₁ R hRpos, hsmall] with p hp1 hp2 hp3
  filter_upwards [hp1, hp2] with n hn1 hn2 o c z hz
  have hε1 : 1 / ((p : ℝ) + 1) ≤ 1 / 2 := hp3.le.trans (min_le_left _ _)
  have hε2 : 1 / ((p : ℝ) + 1) ≤ ε / (6 * (C + 1) * (V + 1)) := hp3.le.trans (min_le_right _ _)
  have hε0 : 0 ≤ 1 / ((p : ℝ) + 1) := by positivity
  set q : Fin (r + 1) → (S n).X := fun a => c.χ (z a) with hq
  set D : Set (S n).X := {w | hS.d n o w ≤ ρ} with hDdef
  have hDm : MeasurableSet D := measurableSet_le (hS.geo.meas n o) measurable_const
  have hsub : D ⊆ c.χ '' Metric.ball 0 R := fun w hw => c.sup w (le_trans hw hRκ)
  have hfm : Measurable fun w => f n (vecCons w q) := h.loc.meas_cons n q
  have hGm : Measurable fun w => G (vecCons w z) := h.locP.meas_cons () z
  have hGm' : Measurable fun w => Θ' (c.phase z) * G (vecCons w z) := hGm.const_mul _
  have hu : ‖Θ' (c.phase z)‖ = 1 := by
    rw [← hΘ (1, 1) _ (by simp) (by simp) (c.phase_unit z)]
    refine h.unit _ fun a => ?_
    refine Fin.cases ?_ (fun a => ?_) a
    · simp
    · simpa using c.phase_unit z a
  have hfi := h.loc.integrable hS.geo n q
  have hGi := h.locP.integrable plane_geo () z
  set B : Set ℂ := c.χ ⁻¹' D ∩ Metric.ball 0 R with hB
  have hBm : MeasurableSet B := (c.χ_meas hDm).inter measurableSet_ball
  have hz0 : ‖z 0‖ < |R₀| := (hz 0).trans_le (le_abs_self _)
  -- the middle part
  have mid := chart_middle c hε1 hDm hsub hfm hC0 (fun w => hC n _) hGm' (C' := C')
    (fun w => by rw [norm_mul, hu, one_mul]; exact hC' () _) (δ := δ) (R₁ := R₁)
    (fun ω hω hω' => hn2 o c ω hω hω') (fun ω hω hω' => by
      have h1 := hn1 o c (vecCons ω z) (fun a => by
        refine Fin.cases ?_ (fun a => ?_) a
        · have := hn2 o c ω hω hω'
          simp only [cons_val_zero]
          linarith [le_max_right |R₀| R₁]
        · simp only [cons_val_succ]
          linarith [le_max_left |R₀| R₁, le_abs_self R₀, hz a])
      rw [comp_vecCons c.χ ω z] at h1
      have h2 : c.phase (vecCons ω z) = vecCons (c.gauge ω, c.rot ω) (c.phase z) :=
        comp_vecCons (fun w => (c.gauge w, c.rot w)) ω z
      rw [h2, hΘ _ _ (c.gauge_norm ω) (c.rot_norm ω) (c.phase_unit z)] at h1
      exact h1) hδ0.le hε0
  rw [← hB, integral_const_mul] at mid
  -- the tails
  have t1 : ‖∫ w in Dᶜ, f n (vecCons w q) ∂(S n).μ‖ ≤ ε / 3 := by
    have k := hK n q 0 Dᶜ T hT0 hDm.compl (fun w hw => by
      have hw' : ρ < hS.d n o w := not_le.1 hw
      have a1 : hS.d n o (q 0) ≤ hS.κ * (1 + ‖z 0‖) := by
        refine c.sub (z 0) ?_
        linarith
      have a2 := hS.d_tri n o (q 0) w
      have a3 : hS.κ * (1 + ‖z 0‖) ≤ hS.κ * (1 + |R₀|) := by gcongr
      have a4 : T ≤ hS.κ * T := le_mul_of_one_le_left hT0 hS.κ_pos
      have a5 : ρ = hS.κ * (1 + |R₀|) + hS.κ * T := by rw [hρ]; ring
      linarith)
    have k2 := (enorm_integral_le_lintegral_enorm _).trans k
    rw [← ofReal_norm_eq_enorm] at k2
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 k2).trans hT1
  have t2 : ‖∫ w in Bᶜ, G (vecCons w z) ∂planeMeasure‖ ≤ ε / 3 := by
    have k := hK' () z 0 Bᶜ T hT0 hBm.compl (fun w hw => by
      have a0 : |R₀| + T ≤ ‖w‖ := by
        by_contra hlt
        push Not at hlt
        refine hw ⟨?_, ?_⟩
        · change hS.d n o (c.χ w) ≤ ρ
          refine (c.sub w ?_).trans ?_
          · linarith
          · rw [hρ, add_assoc]
            gcongr
        · rw [mem_ball_zero_iff]
          linarith
      have a1 := norm_sub_norm_le w (z 0)
      change T ≤ ‖z 0 - w‖
      rw [norm_sub_rev]
      linarith)
    have k2 := (enorm_integral_le_lintegral_enorm _).trans k
    rw [← ofReal_norm_eq_enorm] at k2
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 k2).trans hT2
  have m1 : (C * (1 / ((p : ℝ) + 1)) + δ) * V ≤ ε / 3 := by
    have b1 : C * (1 / ((p : ℝ) + 1)) ≤ δ := by
      calc C * (1 / ((p : ℝ) + 1)) ≤ (C + 1) * (ε / (6 * (C + 1) * (V + 1))) := by
            gcongr; linarith
        _ = δ := by rw [hδ]; field_simp
    calc _ ≤ (δ + δ) * (V + 1) := by gcongr; linarith
      _ = ε / 3 := by rw [hδ]; field_simp; ring
  rw [← integral_add_compl hDm hfi, ← integral_add_compl hBm hGi]
  set a1 := ∫ w in D, f n (vecCons w q) ∂(S n).μ
  set a2 := ∫ w in Dᶜ, f n (vecCons w q) ∂(S n).μ
  set b1 := ∫ w in B, G (vecCons w z) ∂planeMeasure
  set b2 := ∫ w in Bᶜ, G (vecCons w z) ∂planeMeasure
  have e : a1 + a2 - Θ' (c.phase z) * (b1 + b2) =
      (a1 - Θ' (c.phase z) * b1) + a2 - Θ' (c.phase z) * b2 := by ring
  rw [e]
  calc _ ≤ ‖a1 - Θ' (c.phase z) * b1‖ + ‖a2‖ + ‖Θ' (c.phase z) * b2‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        rw [norm_mul, hu, one_mul]
        gcongr
        exact mid.trans m1
    _ = ε := by ring

/-- The planar version of `nint`. -/
def _root_.LaughlinGap.nintP {r : ℕ} (G : (Fin (r + 1) → ℂ) → ℂ) : (Fin r → ℂ) → ℂ :=
  nint (I := Unit) (X := fun _ => ℂ) (fun _ => planeMeasure) (fun _ => G) ()

theorem nint {r : ℕ} {f : ∀ n, (Fin (r + 2) → (S n).X) → ℂ} {G : (Fin (r + 2) → ℂ) → ℂ}
    {Θ : (Fin (r + 2) → ℂ × ℂ) → ℂ} (h : IsKer hS f G Θ) :
    IsKer hS (LaughlinGap.nint (X := fun n => (S n).X) (fun n => (S n).μ) f) (nintP G)
      (fun _ => 1) :=
  h.norm.int fun _ _ _ _ _ => rfl

/-- On the diagonal the limit is uniform in the point. -/
theorem diag {f : ∀ n, (Fin 1 → (S n).X) → ℂ} {G : (Fin 1 → ℂ) → ℂ}
    {Θ : (Fin 1 → ℂ × ℂ) → ℂ} (h : IsKer hS f G Θ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ o, ∃ t, UnitPhase t ∧ ‖f n ![o] - Θ t * G ![0]‖ ≤ ε := by
  obtain ⟨R, hR1, hR2⟩ := ((h.lim 1 ε hε).and (eventually_gt_atTop 0)).exists
  obtain ⟨p, hp⟩ := hR1.exists
  filter_upwards [hp, hS.chart p R (1 / ((p : ℝ) + 1)) hR2 (by positivity)] with n h1 h2 o
  obtain ⟨c⟩ := h2 o
  refine ⟨c.phase ![0], c.phase_unit _, ?_⟩
  have h3 := h1 o c ![0] (fun a => by fin_cases a; simp)
  have h4 : (fun a => c.χ ((![0] : Fin 1 → ℂ) a)) = ![o] := by
    funext a
    fin_cases a
    simpa using c.center
  rwa [h4] at h3

/-- Uniform bound of the absolute integral of a kernel with two arguments. -/
theorem sup2 {f : ∀ n, (Fin 2 → (S n).X) → ℂ} {G : (Fin 2 → ℂ) → ℂ}
    {Θ : (Fin 2 → ℂ × ℂ) → ℂ} (h : IsKer hS f G Θ) {δ : ℝ≥0∞}
    (hG : ∫⁻ a, ‖G ![a, 0]‖ₑ ∂planeMeasure ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, ∫⁻ a, ‖f n ![a, x]‖ₑ ∂(S n).μ ≤ δ + ENNReal.ofReal ε := by
  filter_upwards [h.nint.diag hε] with n hn x
  obtain ⟨t, -, ht⟩ := hn x
  rw [lintegral_nint hS.geo h.loc n ![x]]
  have e1 := lintegral_nint plane_geo h.locP () ![0]
  rw [e1] at hG
  rw [one_mul] at ht
  calc _ ≤ ‖nintP G ![0]‖ₑ + ‖LaughlinGap.nint (X := fun n => (S n).X) (fun n => (S n).μ) f n ![x] -
        nintP G ![0]‖ₑ := by
        refine le_trans (le_of_eq ?_) (enorm_add_le _ _)
        congr 1; ring
    _ ≤ _ := by
        refine add_le_add hG ?_
        rw [← ofReal_norm_eq_enorm]
        exact ENNReal.ofReal_le_ofReal ht

/-- Uniform bound of the absolute integral of a kernel with four arguments. -/
theorem sup4 {f : ∀ n, (Fin 4 → (S n).X) → ℂ} {G : (Fin 4 → ℂ) → ℂ}
    {Θ : (Fin 4 → ℂ × ℂ) → ℂ} (h : IsKer hS f G Θ) {δ : ℝ≥0∞}
    (hG : ∫⁻ a, ∫⁻ b, ∫⁻ c, ‖G ![c, b, a, 0]‖ₑ ∂planeMeasure ∂planeMeasure ∂planeMeasure ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, ∫⁻ a, ∫⁻ b, ∫⁻ c, ‖f n ![c, b, a, x]‖ₑ ∂(S n).μ ∂(S n).μ ∂(S n).μ ≤
      δ + ENNReal.ofReal ε := by
  have h1 := h.nint
  have h2 := h1.nint
  have e : ∀ a, ∫⁻ b, ∫⁻ c, ‖G ![c, b, a, 0]‖ₑ ∂planeMeasure ∂planeMeasure =
      ‖nintP (nintP G) ![a, 0]‖ₑ := by
    intro a
    calc _ = ∫⁻ b, ‖nintP G ![b, a, 0]‖ₑ ∂planeMeasure :=
          lintegral_congr fun b => lintegral_nint plane_geo h.locP () ![b, a, 0]
      _ = _ := lintegral_nint plane_geo h1.locP () ![a, 0]
  simp_rw [e] at hG
  filter_upwards [h2.sup2 hG hε] with n hn x
  refine le_trans (le_of_eq (lintegral_congr fun a => ?_)) (hn x)
  calc _ = ∫⁻ b, ‖LaughlinGap.nint (X := fun n => (S n).X) (fun n => (S n).μ) f n ![b, a, x]‖ₑ
          ∂(S n).μ := lintegral_congr fun b => lintegral_nint hS.geo h.loc n ![b, a, x]
    _ = _ := lintegral_nint hS.geo h1.loc n ![a, x]

/-- Uniform bound of the absolute integral of a kernel with six arguments. -/
theorem sup6 {f : ∀ n, (Fin 6 → (S n).X) → ℂ} {Θ : (Fin 6 → ℂ × ℂ) → ℂ}
    (h : IsKer hS f (fun _ => 0) Θ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, ∫⁻ a, ∫⁻ b, ∫⁻ c, ∫⁻ d, ∫⁻ e, ‖f n ![e, d, c, b, a, x]‖ₑ
      ∂(S n).μ ∂(S n).μ ∂(S n).μ ∂(S n).μ ∂(S n).μ ≤ ENNReal.ofReal ε := by
  have h1 := h.nint
  have h2 := h1.nint
  have z1 : ∀ z, nintP (fun _ : Fin 6 → ℂ => (0 : ℂ)) z = 0 := fun z => by
    simp [nintP, LaughlinGap.nint]
  have z2 : ∀ z, nintP (nintP (fun _ : Fin 6 → ℂ => (0 : ℂ))) z = 0 := fun z => by
    simp [nintP, LaughlinGap.nint]
  filter_upwards [h2.sup4 (δ := 0) (by simp [z2]) hε] with n hn x
  rw [zero_add] at hn
  refine le_trans (le_of_eq ?_) (hn x)
  refine lintegral_congr fun a => lintegral_congr fun b => lintegral_congr fun c => ?_
  calc _ = ∫⁻ d, ‖LaughlinGap.nint (X := fun n => (S n).X) (fun n => (S n).μ) f n
          ![d, c, b, a, x]‖ₑ ∂(S n).μ :=
        lintegral_congr fun d => lintegral_nint hS.geo h.loc n ![d, c, b, a, x]
    _ = _ := lintegral_nint hS.geo h1.loc n ![c, b, a, x]

/-! ### The basic kernels -/

theorem U (j : ℕ) : IsKer hS (fun n q => ⟪(S n).u 0 (q 0), (S n).u j (q 1)⟫_ℂ)
    (fun z : Fin 2 → ℂ => planarU j (z 0) (z 1))
    (fun t => conj (t 0).1 * (t 1).1 * (t 1).2 ^ j) := by
  refine ⟨loc_two hS.geo (fun n x y => ⟪(S n).u 0 x, (S n).u j y⟫_ℂ) (fun n => ?_)
    (hS.decayU j), planarU_loc j, fun R₀ ε hε => ?_, fun t ht => by
      simp [(ht 0).1, (ht 1).1, (ht 1).2]⟩
  · exact (((S n).u_meas 0).comp_measurable (measurable_pi_apply 0)).inner
      (((S n).u_meas j).comp_measurable (measurable_pi_apply 1)) |>.measurable
  · filter_upwards [eventually_ge_atTop R₀] with R hR
    have hp : ∀ᶠ p : ℕ in atTop, 1 / ((p : ℝ) + 1) < ε :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε
    filter_upwards [hp, eventually_ge_atTop j] with p hp1 hp2
    refine Eventually.of_forall fun n o c z hz => ?_
    exact (c.kerU j hp2 (z 0) (z 1) ((hz 0).trans_le hR) ((hz 1).trans_le hR)).trans hp1.le

theorem V (p : ℕ) : IsKer hS (fun n q => ⟪(S n).v 0 (q 0), (S n).v p (q 1)⟫_ℂ)
    (fun z : Fin 2 → ℂ => planarV p (z 0) (z 1))
    (fun t => conj ((t 0).1 ^ 2 * (t 0).2) * (t 1).1 ^ 2 * (t 1).2 ^ (p + 1)) := by
  refine ⟨loc_two hS.geo (fun n x y => ⟪(S n).v 0 x, (S n).v p y⟫_ℂ) (fun n => ?_)
    (hS.decayV p), planarV_loc p, fun R₀ ε hε => ?_, fun t ht => by
      simp [(ht 0).1, (ht 0).2, (ht 1).1, (ht 1).2]⟩
  · exact (((S n).v_meas 0).comp_measurable (measurable_pi_apply 0)).inner
      (((S n).v_meas p).comp_measurable (measurable_pi_apply 1)) |>.measurable
  · filter_upwards [eventually_ge_atTop R₀] with R hR
    have hp : ∀ᶠ p : ℕ in atTop, 1 / ((p : ℝ) + 1) < ε :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε
    filter_upwards [hp, eventually_ge_atTop p] with p' hp1 hp2
    refine Eventually.of_forall fun n o c z hz => ?_
    exact (c.kerV p hp2 (z 0) (z 1) ((hz 0).trans_le hR) ((hz 1).trans_le hR)).trans hp1.le

end IsKer

end

section

open scoped ComplexConjugate InnerProductSpace ENNReal NNReal
open MeasureTheory Complex Finset Filter Topology Matrix

section Qform

variable {Y : Type} [MeasurableSpace Y] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {ν : Measure Y} [IsFiniteMeasure ν]

theorem bm_form {k : Y → Y → ℂ} (hk : BM fun P : Y × Y => k P.1 P.2) {Ψ : Y → F} (hΨ : BM Ψ) :
    BM fun P : Y × Y => k P.1 P.2 * ⟪Ψ P.1, Ψ P.2⟫_ℂ :=
  hk.mul ((hΨ.comp measurable_fst).inner (hΨ.comp measurable_snd))

theorem Qform_const_mul (c : ℂ) (k : Y → Y → ℂ) (Ψ : Y → F) :
    Qform ν (fun y y' => c * k y y') Ψ = c * Qform ν k Ψ := by
  simp only [Qform, mul_assoc, integral_const_mul]

theorem Qform_add {k l : Y → Y → ℂ} (hk : BM fun P : Y × Y => k P.1 P.2)
    (hl : BM fun P : Y × Y => l P.1 P.2) {Ψ : Y → F} (hΨ : BM Ψ) :
    Qform ν (fun y y' => k y y' + l y y') Ψ = Qform ν k Ψ + Qform ν l Ψ := by
  simp only [Qform, add_mul]
  exact integral_add ((bm_form hk hΨ).integrable _) ((bm_form hl hΨ).integrable _)

theorem Qform_sub {k l : Y → Y → ℂ} (hk : BM fun P : Y × Y => k P.1 P.2)
    (hl : BM fun P : Y × Y => l P.1 P.2) {Ψ : Y → F} (hΨ : BM Ψ) :
    Qform ν (fun y y' => k y y' - l y y') Ψ = Qform ν k Ψ - Qform ν l Ψ := by
  simp only [Qform, sub_mul]
  exact integral_sub ((bm_form hk hΨ).integrable _) ((bm_form hl hΨ).integrable _)

theorem Qform_sum {ι : Type} (s : Finset ι) {k : ι → Y → Y → ℂ}
    (hk : ∀ i ∈ s, BM fun P : Y × Y => k i P.1 P.2) {Ψ : Y → F} (hΨ : BM Ψ) :
    Qform ν (fun y y' => ∑ i ∈ s, k i y y') Ψ = ∑ i ∈ s, Qform ν (k i) Ψ := by
  simp only [Qform, Finset.sum_mul]
  exact integral_finset_sum _ fun i hi => (bm_form (hk i hi) hΨ).integrable _

/-- Inner products of two expansions with different fields. -/
theorem inner_expand₂ {A B : Y → ℂ} (hA : BM A) (hB : BM B) {Ψ Ψ' : Y → F} (hΨ : BM Ψ)
    (hΨ' : BM Ψ') :
    ⟪∫ y, conj (A y) • Ψ y ∂ν, ∫ y, conj (B y) • Ψ' y ∂ν⟫_ℂ =
      ∫ P, A P.1 * conj (B P.2) * ⟪Ψ P.1, Ψ' P.2⟫_ℂ ∂(ν.prod ν) := by
  have hb : BM fun P : Y × Y => A P.1 * conj (B P.2) * ⟪Ψ P.1, Ψ' P.2⟫_ℂ :=
    ((hA.comp measurable_fst).mul (hB.conj.comp measurable_snd)).mul
      ((hΨ.comp measurable_fst).inner (hΨ'.comp measurable_snd))
  rw [integral_prod _ (hb.integrable _), inner_integral_left ((hA.conj.smul hΨ).integrable _)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [← integral_inner ((hB.conj.smul hΨ').integrable _)]
  refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
  simp only [inner_smul_left, inner_smul_right, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

theorem integral_re' {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) : ∫ x, (f x).re ∂μ = (∫ x, f x ∂μ).re :=
  Complex.reCLM.integral_comp_comm hf

theorem integral_normSq {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (f : α → F) : ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) = ∫ x, ⟪f x, f x⟫_ℂ ∂μ := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Reordering of a double integral over pairs. -/
theorem integral_shuffle {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {H : (X × X) × (X × X) → ℂ} (hH : BM H) :
    ∫ x, ∫ y, ∫ q : X × X, H ((x, q.1), (y, q.2)) ∂(μ.prod μ) ∂μ ∂μ =
      ∫ P, H P ∂((μ.prod μ).prod (μ.prod μ)) := by
  rw [integral_prod _ (hH.integrable _),
    integral_prod (fun p : X × X => ∫ q, H (p, q) ∂(μ.prod μ)) ((hH.integral _).integrable _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  have h1 : ∀ y, ∫ q : X × X, H ((x, q.1), (y, q.2)) ∂(μ.prod μ) =
      ∫ s, ∫ s', H ((x, s), (y, s')) ∂μ ∂μ := fun y =>
    integral_prod _ ((hH.comp (g := fun q : X × X => ((x, q.1), (y, q.2)))
      (by fun_prop)).integrable _)
  have h2 : ∀ s, ∫ q : X × X, H ((x, s), q) ∂(μ.prod μ) =
      ∫ y, ∫ s', H ((x, s), (y, s')) ∂μ ∂μ := fun s =>
    integral_prod _ ((hH.comp (g := fun q : X × X => ((x, s), q)) (by fun_prop)).integrable _)
  simp_rw [h1, h2]
  have h3 : BM fun p : X × X => ∫ s', H ((x, p.2), (p.1, s')) ∂μ :=
    (hH.comp (g := fun p : (X × X) × X => ((x, p.1.2), (p.1.1, p.2))) (by fun_prop)).integral μ
  exact integral_integral_swap (h3.integrable _)

end Qform

/-! ### Energy -/

theorem JetSystem.lintegral_energy (T : JetSystem) (ψ : T.F) :
    ∫⁻ x, ‖T.b 0 x ψ‖ₑ ^ 2 ∂T.μ = ENNReal.ofReal (T.h ψ / 2) := by
  have hb : BM fun x => T.b 0 x ψ := (T.bm_b 0).apply (BM.const ψ)
  rw [JetSystem.h, mul_div_cancel_left₀ _ (two_ne_zero),
    ofReal_integral_eq_lintegral_ofReal (hb.normSq.integrable _)
      (Eventually.of_forall fun x => by positivity)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]

theorem JetSystem.h_nonneg (T : JetSystem) (ψ : T.F) : 0 ≤ T.h ψ :=
  mul_nonneg zero_le_two (integral_nonneg fun x => by positivity)

/-- From the extended bound to the real one. -/
theorem norm_le_of_enorm_le {T : JetSystem} {ψ : T.F} {q : ℂ} {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (h : ‖q‖ₑ ≤ 2 * ENNReal.ofReal N * ∫⁻ x, (ENNReal.ofReal M * ‖T.b 0 x ψ‖ₑ) ^ 2 ∂T.μ) :
    ‖q‖ ≤ N * M ^ 2 * T.h ψ := by
  have hb : BM fun x => T.b 0 x ψ := (T.bm_b 0).apply (BM.const ψ)
  have hh := T.h_nonneg ψ
  simp_rw [mul_pow] at h
  rw [lintegral_const_mul _ (hb.1.enorm.pow_const 2), T.lintegral_energy,
    ← ENNReal.ofReal_pow hM, ← ENNReal.ofReal_mul (by positivity),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm_eq_enorm,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  linarith

variable {S : ℕ → JetSystem} {hS : AsymptoticallyPlanar S}

/-- Two-point forms with vanishing planar limit are small. -/
theorem small_form2 {k : ∀ n, (S n).X → (S n).X → ℂ} {G : (Fin 2 → ℂ) → ℂ}
    {Θ : (Fin 2 → ℂ × ℂ) → ℂ}
    (h : IsKer hS (fun n q => k n (q 0) (q 1)) G Θ) (hG : ∀ z, G z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ψ : (S n).F,
      ‖Qform (S n).μ (k n) (fun x => (S n).b 0 x ψ)‖ ≤ ε * (S n).h ψ := by
  have h1 := h.sup2 (δ := 0) (by simp [hG]) hε
  have h2 := (h.reindex ![1, 0] (by decide)).sup2 (δ := 0) (by simp [hG]) hε
  filter_upwards [h1, h2] with n h1 h2 ψ
  simp only [zero_add] at h1 h2
  have hb : BM fun x => (S n).b 0 x ψ := ((S n).bm_b 0).apply (BM.const ψ)
  have hkm : Measurable fun P : (S n).X × (S n).X => k n P.1 P.2 := by
    have := h.loc.1 n
    have h3 : Measurable fun P : (S n).X × (S n).X => (![P.1, P.2] : Fin 2 → (S n).X) := by
      refine measurable_pi_iff.2 fun a => ?_
      fin_cases a
      · exact measurable_fst
      · exact measurable_snd
    exact this.comp h3
  have key := Qform_bound (ν := (S n).μ) hkm (Ψ := fun x => (S n).b 0 x ψ)
    (g := fun x => ‖(S n).b 0 x ψ‖ₑ) hb.1.enorm (fun _ => le_rfl)
  have := norm_le_of_enorm_le (T := S n) (ψ := ψ) (M := 1) (N := ε) zero_le_one hε.le
    (key.trans ?_)
  · simpa using this
  · simp only [ENNReal.ofReal_one, one_mul]
    rw [two_mul, add_mul, ← lintegral_const_mul _ (hb.1.enorm.pow_const 2)]
    refine add_le_add ?_ ?_ <;> refine lintegral_mono fun x => ?_ <;> rw [mul_comm]
    · exact mul_le_mul_left (h2 x) _
    · exact mul_le_mul_left (h1 x) _

/-- Lift bound for four-point forms with a spectator field. -/
theorem form4_bound {k : ∀ n, (S n).X × (S n).X → (S n).X × (S n).X → ℂ} {G : (Fin 4 → ℂ) → ℂ}
    {Θ : (Fin 4 → ℂ × ℂ) → ℂ}
    (h : IsKer hS (fun n q => k n (q 0, q 1) (q 2, q 3)) G Θ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hG1 : ∫⁻ a, ∫⁻ b, ∫⁻ c, ‖G ![0, a, b, c]‖ₑ ∂planeMeasure ∂planeMeasure ∂planeMeasure ≤
      ENNReal.ofReal δ)
    (hG2 : ∫⁻ a, ∫⁻ b, ∫⁻ c, ‖G ![a, b, 0, c]‖ₑ ∂planeMeasure ∂planeMeasure ∂planeMeasure ≤
      ENNReal.ofReal δ)
    {C : ∀ n, (S n).X → (S n).F →L[ℂ] (S n).F} (hCm : ∀ n, BM (C n)) {M : ℝ} (hM : 0 ≤ M)
    (hC : ∀ n x, ‖C n x‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ψ : (S n).F,
      ‖Qform ((S n).μ.prod (S n).μ) (k n) (fun y => C n y.2 ((S n).b 0 y.1 ψ))‖ ≤
        (δ + ε) * M ^ 2 * (S n).h ψ := by
  have e1 : ∀ a b c x : ℂ, (fun i : Fin 4 => ![c, b, a, x] (![3, 2, 1, 0] i)) = ![x, a, b, c] := by
    intro a b c x
    funext i
    fin_cases i <;> rfl
  have e2 : ∀ a b c x : ℂ, (fun i : Fin 4 => ![c, b, a, x] (![2, 1, 3, 0] i)) = ![a, b, x, c] := by
    intro a b c x
    funext i
    fin_cases i <;> rfl
  have h1 := (h.reindex ![3, 2, 1, 0] (by decide)).sup4 (δ := ENNReal.ofReal δ)
    (by simp only [e1]; exact hG1) hε
  have h2 := (h.reindex ![2, 1, 3, 0] (by decide)).sup4 (δ := ENNReal.ofReal δ)
    (by simp only [e2]; exact hG2) hε
  filter_upwards [h1, h2] with n h1 h2 ψ
  rw [← ENNReal.ofReal_add hδ hε.le] at h1 h2
  have hb : BM fun x => (S n).b 0 x ψ := ((S n).bm_b 0).apply (BM.const ψ)
  have hkm : Measurable fun P : ((S n).X × (S n).X) × ((S n).X × (S n).X) => k n P.1 P.2 := by
    have := h.loc.1 n
    have h3 : Measurable fun P : ((S n).X × (S n).X) × ((S n).X × (S n).X) =>
        (![P.1.1, P.1.2, P.2.1, P.2.2] : Fin 4 → (S n).X) := by
      refine measurable_pi_iff.2 fun a => ?_
      fin_cases a
      · exact measurable_fst.comp measurable_fst
      · exact measurable_snd.comp measurable_fst
      · exact measurable_fst.comp measurable_snd
      · exact measurable_snd.comp measurable_snd
    exact this.comp h3
  have hke : Measurable fun P : ((S n).X × (S n).X) × ((S n).X × (S n).X) => ‖k n P.1 P.2‖ₑ :=
    hkm.enorm
  refine norm_le_of_enorm_le hM (by positivity) ?_
  refine Qform_bound_prod hkm (g := fun x => ENNReal.ofReal M * ‖(S n).b 0 x ψ‖ₑ)
    (hb.1.enorm.const_mul _) (fun y => ?_) (fun x => ?_) (fun x' => ?_)
  · rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal (((C n y.2).le_opNorm _).trans (by gcongr; exact hC n _))
  · refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) (h1 x)
    exact lintegral_prod _ (hke.comp measurable_prodMk_left).aemeasurable
  · have hs : Measurable fun P : (S n).X × ((S n).X × (S n).X) => ‖k n P.2 (x', P.1)‖ₑ :=
      hke.comp (f := fun P: (S n).X × ((S n).X × (S n).X) => (P.2, (x', P.1))) (by fun_prop)
    have hs2 : Measurable fun y : (S n).X × (S n).X => ∫⁻ z', ‖k n y (x', z')‖ₑ ∂(S n).μ :=
      hs.lintegral_prod_left'
    rw [lintegral_lintegral_swap hs.aemeasurable, lintegral_prod _ hs2.aemeasurable]
    exact h2 x'

/-- Six-point forms with vanishing planar limit are small. -/
theorem small_form6 {k : ∀ n, (S n).X × ((S n).X × (S n).X) → (S n).X × ((S n).X × (S n).X) → ℂ}
    {G : (Fin 6 → ℂ) → ℂ} {Θ : (Fin 6 → ℂ × ℂ) → ℂ}
    (h : IsKer hS (fun n q => k n (q 0, (q 1, q 2)) (q 3, (q 4, q 5))) G Θ) (hG : ∀ z, G z = 0)
    {C : ∀ n, (S n).X × (S n).X → (S n).F →L[ℂ] (S n).F} (hCm : ∀ n, BM (C n)) {M : ℝ}
    (hM : 0 ≤ M) (hC : ∀ n x, ‖C n x‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ψ : (S n).F,
      ‖Qform ((S n).μ.prod ((S n).μ.prod (S n).μ)) (k n) (fun y => C n y.2 ((S n).b 0 y.1 ψ))‖ ≤
        ε * M ^ 2 * (S n).h ψ := by
  obtain rfl : G = fun _ => 0 := funext hG
  have h1 := (h.reindex ![5, 4, 3, 2, 1, 0] (by decide)).sup6 hε
  have h2 := (h.reindex ![2, 1, 0, 5, 4, 3] (by decide)).sup6 hε
  filter_upwards [h1, h2] with n h1 h2 ψ
  have hb : BM fun x => (S n).b 0 x ψ := ((S n).bm_b 0).apply (BM.const ψ)
  have hkm : Measurable fun P : ((S n).X × ((S n).X × (S n).X)) × ((S n).X × ((S n).X × (S n).X)) =>
      k n P.1 P.2 := by
    have := h.loc.1 n
    have h3 : Measurable fun P : ((S n).X × ((S n).X × (S n).X)) ×
        ((S n).X × ((S n).X × (S n).X)) =>
        (![P.1.1, P.1.2.1, P.1.2.2, P.2.1, P.2.2.1, P.2.2.2] : Fin 6 → (S n).X) := by
      refine measurable_pi_iff.2 fun a => ?_
      fin_cases a
      · exact measurable_fst.comp measurable_fst
      · exact (measurable_fst.comp measurable_snd).comp measurable_fst
      · exact (measurable_snd.comp measurable_snd).comp measurable_fst
      · exact measurable_fst.comp measurable_snd
      · exact (measurable_fst.comp measurable_snd).comp measurable_snd
      · exact (measurable_snd.comp measurable_snd).comp measurable_snd
    exact this.comp h3
  have hke := hkm.enorm
  -- integrals over triples as iterated integrals
  have tri : ∀ g : (S n).X × ((S n).X × (S n).X) → ℝ≥0∞, Measurable g →
      ∫⁻ y, g y ∂((S n).μ.prod ((S n).μ.prod (S n).μ)) =
        ∫⁻ a, ∫⁻ b, ∫⁻ c, g (a, (b, c)) ∂(S n).μ ∂(S n).μ ∂(S n).μ := by
    intro g hg
    rw [lintegral_prod _ hg.aemeasurable]
    refine lintegral_congr fun a => ?_
    have : Measurable fun q => g (a, q) := hg.comp measurable_prodMk_left
    exact lintegral_prod _ this.aemeasurable
  refine norm_le_of_enorm_le hM hε.le ?_
  refine Qform_bound_prod hkm (g := fun x => ENNReal.ofReal M * ‖(S n).b 0 x ψ‖ₑ)
    (hb.1.enorm.const_mul _) (fun y => ?_) (fun x => ?_) (fun x' => ?_)
  · rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal (((C n y.2).le_opNorm _).trans (by gcongr; exact hC n _))
  · have m1 : Measurable fun P : ((S n).X × (S n).X) × ((S n).X × ((S n).X × (S n).X)) =>
        ‖k n (x, P.1) P.2‖ₑ := hke.comp
      (f := fun P: ((S n).X × (S n).X) × ((S n).X × ((S n).X × (S n).X)) => ((x, P.1), P.2))
      (by fun_prop)
    rw [lintegral_prod _ m1.lintegral_prod_right'.aemeasurable]
    refine le_trans (le_of_eq (lintegral_congr fun a => lintegral_congr fun b => ?_)) (h1 x)
    have m2 : Measurable fun y => ‖k n (x, (a, b)) y‖ₑ := hke.comp measurable_prodMk_left
    exact tri _ m2
  · have m1 : Measurable fun P : ((S n).X × (S n).X) × ((S n).X × ((S n).X × (S n).X)) =>
        ‖k n P.2 (x', P.1)‖ₑ := hke.comp
      (f := fun P: ((S n).X × (S n).X) × ((S n).X × ((S n).X × (S n).X)) => (P.2, (x', P.1)))
      (by fun_prop)
    rw [lintegral_prod _ m1.lintegral_prod_right'.aemeasurable]
    refine le_trans (le_of_eq (lintegral_congr fun a => lintegral_congr fun b => ?_)) (h2 x')
    have m2 : Measurable fun y => ‖k n y (x', (a, b))‖ₑ := hke.comp measurable_prodMk_right
    exact tri _ m2

/-! ### Uniform bounds of the annihilators -/

theorem AsymptoticallyPlanar.u_bound (hS : AsymptoticallyPlanar S) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, ‖(S n).u j x‖ ≤ M := by
  obtain ⟨K, hK0, hK⟩ := hS.geo.decay_integral
  obtain ⟨C, hC⟩ := hS.decayU j 2
  refine ⟨√(C ^ 2 * K), by positivity, fun n x => Real.le_sqrt_of_sq_le ?_⟩
  have h1 : (((‖(S n).u j x‖ ^ 2 : ℝ)) : ℂ) =
      ∫ y, ((‖⟪(S n).u 0 y, (S n).u j x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) ∂(S n).μ := by
    have h2 := (S n).resU ((S n).u j x) ((S n).u j x)
    rw [inner_self_eq_norm_sq_to_K] at h2
    push_cast
    refine h2.symm.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
    simp only
    rw [← inner_conj_symm, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [integral_complex_ofReal, Complex.ofReal_inj] at h1
  have hbm : BM fun y => ⟪(S n).u 0 y, (S n).u j x⟫_ℂ := ((S n).bm_u 0).inner (BM.const _)
  rw [h1, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal (hbm.normSq.integrable _)
      (Eventually.of_forall fun y => by positivity)]
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (C ^ 2) * ENNReal.ofReal (1 / (1 + hS.d n x y) ^ 4) ∂(S n).μ := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 := hC n y x
        have h4 := one_add_pos hS.geo n y x
        calc _ ≤ (C / (1 + hS.d n y x) ^ 2) ^ 2 := by gcongr
          _ = _ := by
            rw [hS.d_comm n y x, div_pow, ← pow_mul, mul_one_div]
    _ = ENNReal.ofReal (C ^ 2) * ∫⁻ y, ENNReal.ofReal (1 / (1 + hS.d n x y) ^ 4) ∂(S n).μ := by
        rw [lintegral_const_mul]
        have := hS.geo.meas n x
        fun_prop
    _ ≤ ENNReal.ofReal (C ^ 2) * ENNReal.ofReal K := by gcongr; exact hK n x
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

theorem AsymptoticallyPlanar.c_bound (hS : AsymptoticallyPlanar S) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, ‖(S n).c j x‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := hS.u_bound j
  exact ⟨M, hM0, fun n x => ((S n).norm_c_le j x).trans (hM n x)⟩

theorem JetSystem.b_zero_coeff (T : JetSystem) (x : T.X) :
    T.b 0 x = ((pairCoeff 0 0 1 : ℝ) : ℂ) • (T.c 1 x * T.c 0 x) := by
  rw [JetSystem.b, T.B_jet]
  simp [Finset.sum_range_succ, JetSystem.c]

theorem AsymptoticallyPlanar.b_bound (hS : AsymptoticallyPlanar S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, ‖(S n).b 0 x‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := hS.c_bound 0
  obtain ⟨M', hM0', hM'⟩ := hS.c_bound 1
  refine ⟨‖((pairCoeff 0 0 1 : ℝ) : ℂ)‖ * (M' * M), by positivity, fun n x => ?_⟩
  rw [JetSystem.b_zero_coeff, norm_smul]
  gcongr
  exact (norm_mul_le _ _).trans (mul_le_mul (hM' n x) (hM n x) (norm_nonneg _) hM0')

end

end LaughlinGap
