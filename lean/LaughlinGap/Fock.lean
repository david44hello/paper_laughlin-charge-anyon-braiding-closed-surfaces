-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinGap.Forms

@[expose] public section

/-!
# Exact identities from the anticommutation relations

The first section collects bounded, strongly measurable functions (`BddSM`), which are integrable on a
finite measure space and stable under all operations used below. The second section turns the
anticommutation relations into rewriting rules for vectors. The main results follow.
-/

open scoped ComplexConjugate InnerProductSpace
open MeasureTheory Complex Finset Filter Topology

noncomputable section

namespace LaughlinGap

/-! ### Bounded, strongly measurable functions -/

/-- A bounded, strongly measurable function. -/
def BddSM {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] (f : Y → E) : Prop :=
  StronglyMeasurable f ∧ ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C

namespace BddSM

variable {Y Z E G : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
  [NormedAddCommGroup E] [NormedAddCommGroup G]

theorem integrable {f : Y → E} (hf : BddSM f) (μ : Measure Y) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨hm, C, hC⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC)

theorem comp {f : Y → E} (hf : BddSM f) {g : Z → Y} (hg : Measurable g) :
    BddSM fun z => f (g z) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact ⟨hm.comp_measurable hg, C, fun z => hC _⟩

theorem const (e : E) : BddSM fun _ : Y => e :=
  ⟨stronglyMeasurable_const, ‖e‖, fun _ => le_rfl⟩

theorem add {f g : Y → E} (hf : BddSM f) (hg : BddSM g) : BddSM fun y => f y + g y := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hm', C', hC'⟩ := hg
  exact ⟨hm.add hm', C + C', fun y => (norm_add_le _ _).trans (add_le_add (hC y) (hC' y))⟩

theorem neg {f : Y → E} (hf : BddSM f) : BddSM fun y => -f y := by
  obtain ⟨hm, C, hC⟩ := hf
  exact ⟨hm.neg, C, fun y => by rw [norm_neg]; exact hC y⟩

theorem sub {f g : Y → E} (hf : BddSM f) (hg : BddSM g) : BddSM fun y => f y - g y := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Y → E} (hf : ∀ i ∈ s, BddSM (f i)) :
    BddSM fun y => ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (Y := Y) (0 : E)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Composition with a continuous map that is bounded on bounded sets. -/
theorem map {f : Y → E} (hf : BddSM f) {φ : E → G} (hφ : Continuous φ)
    (hb : ∀ C : ℝ, ∃ C' : ℝ, ∀ e, ‖e‖ ≤ C → ‖φ e‖ ≤ C') : BddSM fun y => φ (f y) := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hb C
  exact ⟨hφ.comp_stronglyMeasurable hm, C', fun y => hC' _ (hC y)⟩

/-- Continuous bilinear operations. -/
theorem map₂ {E' : Type*} [NormedAddCommGroup E'] {f : Y → E} {g : Y → E'} (hf : BddSM f)
    (hg : BddSM g) {φ : E → E' → G} (hφ : Continuous fun p : E × E' => φ p.1 p.2)
    (hb : ∀ e e', ‖φ e e'‖ ≤ ‖e‖ * ‖e'‖) : BddSM fun y => φ (f y) (g y) := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hm', C', hC'⟩ := hg
  refine ⟨hφ.comp_stronglyMeasurable (hm.prodMk hm'), C * C', fun y => (hb _ _).trans ?_⟩
  exact mul_le_mul (hC y) (hC' y) (norm_nonneg _) ((norm_nonneg _).trans (hC y))

theorem mul {f g : Y → ℂ} (hf : BddSM f) (hg : BddSM g) : BddSM fun y => f y * g y :=
  hf.map₂ hg continuous_mul norm_mul_le

theorem const_mul {f : Y → ℝ} (hf : BddSM f) (r : ℝ) : BddSM fun y => r * f y :=
  (const (Y := Y) r).map₂ hf continuous_mul norm_mul_le

theorem const_smul [NormedSpace ℂ E] {f : Y → E} (hf : BddSM f) (r : ℂ) :
    BddSM fun y => r • f y :=
  (const (Y := Y) r).map₂ hf continuous_smul norm_smul_le

theorem re {f : Y → ℂ} (hf : BddSM f) : BddSM fun y => (f y).re :=
  hf.map Complex.continuous_re fun C => ⟨C, fun e he => (Complex.abs_re_le_norm e).trans he⟩

theorem norm_sq {f : Y → E} (hf : BddSM f) : BddSM fun y => ‖f y‖ ^ 2 := by
  have hn : BddSM fun y => ‖f y‖ :=
    hf.map continuous_norm fun C => ⟨C, fun e he => by simpa using he⟩
  simpa only [pow_two] using hn.map₂ hn (φ := fun s t : ℝ => s * t) continuous_mul norm_mul_le

section Hilbert

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem inner {f g : Y → F} (hf : BddSM f) (hg : BddSM g) : BddSM fun y => ⟪f y, g y⟫_ℂ :=
  hf.map₂ hg (φ := fun s t => ⟪s, t⟫_ℂ) continuous_inner norm_inner_le_norm

theorem apply {A : Y → F →L[ℂ] F} {f : Y → F} (hA : BddSM A) (hf : BddSM f) :
    BddSM fun y => A y (f y) :=
  hA.map₂ hf (φ := fun (A : F →L[ℂ] F) (e : F) => A e) isBoundedBilinearMap_apply.continuous
    fun A e => A.le_opNorm e

theorem adjoint [CompleteSpace F] {A : Y → F →L[ℂ] F} (hA : BddSM A) :
    BddSM fun y => ContinuousLinearMap.adjoint (A y) :=
  hA.map (φ := fun A : F →L[ℂ] F => ContinuousLinearMap.adjoint A)
    (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := F) (F := F)).continuous
    fun C => ⟨C, fun e he => by rw [LinearIsometryEquiv.norm_map]; exact he⟩

theorem opMul {A A' : Y → F →L[ℂ] F} (hA : BddSM A) (hA' : BddSM A') :
    BddSM fun y => A y * A' y :=
  hA.map₂ hA' (φ := fun A A' : F →L[ℂ] F => A * A') continuous_mul norm_mul_le

/-- A conjugate linear map on a finite-dimensional space is continuous and bounded. -/
theorem conjLinear {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [NormedSpace ℂ G] (φ : W →ₗ⋆[ℂ] G) {f : Y → W} (hf : BddSM f) :
    BddSM fun y => φ (f y) := by
  let φr : W →ₗ[ℝ] G :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := fun r w => by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r w, φ.map_smulₛₗ]
        change conj (r : ℂ) • φ w = r • φ w
        rw [Complex.conj_ofReal, Complex.coe_smul] }
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  let φc : W →L[ℝ] G := LinearMap.toContinuousLinearMap φr
  refine hf.map (φ := φ) φc.continuous fun C => ⟨‖φc‖ * C, fun e he => ?_⟩
  exact (φc.le_opNorm e).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))

end Hilbert

end BddSM

/-- The real part of an integral. -/
theorem re_integral {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f : Y → ℂ}
    (hf : Integrable f μ) : (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ :=
  (Complex.reCLM.integral_comp_comm hf).symm

/-- The squared norm of an integral as a double integral. -/
theorem norm_sq_integral {Y F : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {f : Y → F}
    (hf : BddSM f) : ‖∫ x, f x ∂μ‖ ^ 2 = ∫ x, ∫ y, (⟪f x, f y⟫_ℂ).re ∂μ ∂μ := by
  have hi := hf.integrable μ
  have h1 : ∀ e : F, (⟪e, ∫ y, f y ∂μ⟫_ℂ).re = ∫ y, (⟪e, f y⟫_ℂ).re ∂μ := fun e => by
    rw [← integral_inner hi e, re_integral (((BddSM.const e).inner hf).integrable μ)]
  have h2 : ‖∫ x, f x ∂μ‖ ^ 2 = (⟪∫ x, f x ∂μ, ∫ x, f x ∂μ⟫_ℂ).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [h2, h1]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (⟪∫ x, f x ∂μ, f x⟫_ℂ).re = ∫ y, (⟪f x, f y⟫_ℂ).re ∂μ
  rw [← h1 (f x), ← inner_conj_symm, Complex.conj_re]

namespace JetSystem

variable (S : JetSystem)

theorem re_inner_self (φ : S.F) : (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) φ

/-! ### The operator fields are bounded and strongly measurable -/

theorem u_bddSM (j : ℕ) : BddSM (S.u j) := ⟨S.u_meas j, S.u_bdd j⟩

theorem c_bddSM (j : ℕ) : BddSM (S.c j) := BddSM.conjLinear S.car.a (S.u_bddSM j)

theorem b_bddSM (p : ℕ) : BddSM (S.b p) := BddSM.conjLinear S.B ⟨S.v_meas p, S.v_bdd p⟩

/-! ### Rewriting rules -/

/-- Moving an annihilator to the right of a creator. -/
theorem c_adjoint_apply (i j : ℕ) (x y : S.X) (φ : S.F) :
    S.c i x (ContinuousLinearMap.adjoint (S.c j y) φ) =
      S.KU i j x y • φ - ContinuousLinearMap.adjoint (S.c j y) (S.c i x φ) := by
  have h := congrArg (fun A : S.F →L[ℂ] S.F => A φ) (S.car.car (S.u i x) (S.u j y))
  exact eq_sub_of_add_eq h

/-- Annihilators anticommute. -/
theorem c_anti_apply (i j : ℕ) (x y : S.X) (φ : S.F) :
    S.c i x (S.c j y φ) = -S.c j y (S.c i x φ) := by
  have h := congrArg (fun A : S.F →L[ℂ] S.F => A φ) (S.car.anti (S.u i x) (S.u j y))
  exact eq_neg_of_add_eq_zero_left h

theorem c_anti (i j : ℕ) (x y : S.X) : S.c i x * S.c j y = -(S.c j y * S.c i x) :=
  eq_neg_of_add_eq_zero_left (S.car.anti (S.u i x) (S.u j y))

theorem c_sq (j : ℕ) (x : S.X) : S.c j x * S.c j x = 0 := by
  have h := S.car.anti (S.u j x) (S.u j x)
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

theorem b_eq (p : ℕ) (x : S.X) : S.b p x = ∑ i ∈ Finset.range (p + 2),
    if i < p + 1 - i then ((pairCoeff p i (p + 1 - i) : ℝ) : ℂ) •
      (S.c (p + 1 - i) x * S.c i x) else 0 := S.B_jet p x

theorem b_zero (x : S.X) : S.b 0 x = S.c 1 x * S.c 0 x := by
  rw [b_eq]
  simp [Finset.sum_range_succ, pairCoeff]

theorem b_zero_apply (x : S.X) (φ : S.F) : S.b 0 x φ = S.c 1 x (S.c 0 x φ) := by
  rw [b_zero]; rfl

theorem adjoint_b_zero_apply (x : S.X) (φ : S.F) :
    ContinuousLinearMap.adjoint (S.b 0 x) φ =
      ContinuousLinearMap.adjoint (S.c 0 x) (ContinuousLinearMap.adjoint (S.c 1 x) φ) := by
  rw [b_zero, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp]; rfl

/-- The pair annihilators of level zero commute. -/
theorem b_zero_comm_apply (x y : S.X) (φ : S.F) :
    S.b 0 x (S.b 0 y φ) = S.b 0 y (S.b 0 x φ) := by
  simp only [b_zero_apply]
  rw [S.c_anti_apply 0 1 x y, S.c_anti_apply 0 0 x y]
  simp only [map_neg, neg_neg]
  rw [S.c_anti_apply 1 1 x y, S.c_anti_apply 1 0 x y]
  simp only [map_neg, neg_neg]

/-! ### Main results -/

/-- `‖a(w)ψ‖² + ‖a(w)*ψ‖² = ‖w‖²‖ψ‖²`. -/
theorem norm_sq_a_add (w : S.U) (ψ : S.F) :
    ‖S.car.a w ψ‖ ^ 2 + ‖ContinuousLinearMap.adjoint (S.car.a w) ψ‖ ^ 2 =
      ‖w‖ ^ 2 * ‖ψ‖ ^ 2 := by
  have h : S.car.a w (ContinuousLinearMap.adjoint (S.car.a w) ψ) +
      ContinuousLinearMap.adjoint (S.car.a w) (S.car.a w ψ) = ⟪w, w⟫_ℂ • ψ :=
    congrArg (fun A : S.F →L[ℂ] S.F => A ψ) (S.car.car w w)
  have h2 := congrArg (fun φ : S.F => (⟪ψ, φ⟫_ℂ).re) h
  simp only [inner_add_right, inner_smul_right, Complex.add_re] at h2
  rw [← ContinuousLinearMap.adjoint_inner_left (S.car.a w)
      (ContinuousLinearMap.adjoint (S.car.a w) ψ) ψ,
    ContinuousLinearMap.adjoint_inner_right (S.car.a w) ψ (S.car.a w ψ),
    re_inner_self, re_inner_self, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
  rw [add_comm, h2]
  norm_cast

/-- Annihilators are bounded by the norm of the vector. -/
theorem norm_a_le (w : S.U) : ‖S.car.a w‖ ≤ ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← S.norm_sq_a_add w ψ]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem H_apply (ψ : S.F) :
    S.H ψ = (2 : ℂ) • ∫ x, ContinuousLinearMap.adjoint (S.b 0 x) (S.b 0 x ψ) ∂S.μ := by
  have hi : Integrable (fun x => ContinuousLinearMap.adjoint (S.b 0 x) * S.b 0 x) S.μ :=
    ((S.b_bddSM 0).adjoint.opMul (S.b_bddSM 0)).integrable S.μ
  change (2 : ℂ) • ((∫ x, ContinuousLinearMap.adjoint (S.b 0 x) * S.b 0 x ∂S.μ) ψ) = _
  rw [ContinuousLinearMap.integral_apply hi]
  rfl

/-- The energy is the expectation of `H`. -/
theorem h_eq (ψ : S.F) : S.h ψ = (⟪ψ, S.H ψ⟫_ℂ).re := by
  have hb : BddSM fun x => S.b 0 x ψ := (S.b_bddSM 0).apply (BddSM.const ψ)
  have hB : BddSM fun x => ContinuousLinearMap.adjoint (S.b 0 x) (S.b 0 x ψ) :=
    (S.b_bddSM 0).adjoint.apply hb
  have h2 : ∀ z : ℂ, ((2 : ℂ) * z).re = 2 * z.re := fun z => by simp
  rw [H_apply, inner_smul_right, h2, ← integral_inner (hB.integrable S.μ) ψ,
    re_integral (((BddSM.const ψ).inner hB).integrable S.μ), h]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change ‖S.b 0 x ψ‖ ^ 2 = (⟪ψ, ContinuousLinearMap.adjoint (S.b 0 x) (S.b 0 x ψ)⟫_ℂ).re
  rw [ContinuousLinearMap.adjoint_inner_right, re_inner_self]

/-- Normal ordering of a pair annihilator and a pair creator. -/
theorem b_zero_adjoint_apply (x y : S.X) (φ : S.F) :
    S.b 0 x (ContinuousLinearMap.adjoint (S.b 0 y) φ) =
      (S.KU 0 0 x y * S.KU 1 1 x y - S.KU 0 1 x y * S.KU 1 0 x y) • φ
      - (S.KU 0 0 x y • ContinuousLinearMap.adjoint (S.c 1 y) (S.c 1 x φ)
        + S.KU 1 1 x y • ContinuousLinearMap.adjoint (S.c 0 y) (S.c 0 x φ)
        - S.KU 0 1 x y • ContinuousLinearMap.adjoint (S.c 0 y) (S.c 1 x φ)
        - S.KU 1 0 x y • ContinuousLinearMap.adjoint (S.c 1 y) (S.c 0 x φ))
      + ContinuousLinearMap.adjoint (S.b 0 y) (S.b 0 x φ) := by
  simp only [adjoint_b_zero_apply, b_zero_apply, c_adjoint_apply, map_sub, map_smul]
  module

/-- The integrand of `‖H ψ‖²`. -/
theorem normSq_H_integrand (ψ : S.F) (x y : S.X) :
    (⟪ContinuousLinearMap.adjoint (S.b 0 x) (S.b 0 x ψ),
      ContinuousLinearMap.adjoint (S.b 0 y) (S.b 0 y ψ)⟫_ℂ).re =
    ((S.KU 0 0 x y * S.KU 1 1 x y - S.KU 0 1 x y * S.KU 1 0 x y) *
        ⟪S.b 0 x ψ, S.b 0 y ψ⟫_ℂ).re
    - (S.KU 0 0 x y * ⟪S.c 1 y (S.b 0 x ψ), S.c 1 x (S.b 0 y ψ)⟫_ℂ
      + S.KU 1 1 x y * ⟪S.c 0 y (S.b 0 x ψ), S.c 0 x (S.b 0 y ψ)⟫_ℂ
      - S.KU 0 1 x y * ⟪S.c 0 y (S.b 0 x ψ), S.c 1 x (S.b 0 y ψ)⟫_ℂ
      - S.KU 1 0 x y * ⟪S.c 1 y (S.b 0 x ψ), S.c 0 x (S.b 0 y ψ)⟫_ℂ).re
    + ‖S.b 0 y (S.b 0 x ψ)‖ ^ 2 := by
  rw [ContinuousLinearMap.adjoint_inner_left, b_zero_adjoint_apply, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right (S.b 0 y), S.b_zero_comm_apply x y ψ,
    inner_sub_right, Complex.add_re, Complex.sub_re, re_inner_self]
  simp only [inner_sub_right, inner_add_right, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]

/-- Normal ordering of `H²`. -/
theorem normSq_H (ψ : S.F) : ‖S.H ψ‖ ^ 2 = S.T2 ψ + S.T3 ψ + S.T4 ψ := by
  have hfst : Measurable (Prod.fst : S.X × S.X → S.X) := measurable_fst
  have hsnd : Measurable (Prod.snd : S.X × S.X → S.X) := measurable_snd
  have hb : BddSM fun x => S.b 0 x ψ := (S.b_bddSM 0).apply (BddSM.const ψ)
  have hB : BddSM fun x => ContinuousLinearMap.adjoint (S.b 0 x) (S.b 0 x ψ) :=
    (S.b_bddSM 0).adjoint.apply hb
  have hK : ∀ i j, BddSM fun p : S.X × S.X => S.KU i j p.1 p.2 := fun i j =>
    ((S.u_bddSM i).comp hfst).inner ((S.u_bddSM j).comp hsnd)
  have hc1 : ∀ j, BddSM fun p : S.X × S.X => S.c j p.2 (S.b 0 p.1 ψ) := fun j =>
    ((S.c_bddSM j).comp hsnd).apply (hb.comp hfst)
  have hc2 : ∀ j, BddSM fun p : S.X × S.X => S.c j p.1 (S.b 0 p.2 ψ) := fun j =>
    ((S.c_bddSM j).comp hfst).apply (hb.comp hsnd)
  have hA := ((((hK 0 0).mul (hK 1 1)).sub ((hK 0 1).mul (hK 1 0))).mul
    ((hb.comp hfst).inner (hb.comp hsnd))).re.integrable (S.μ.prod S.μ)
  have hC := ((((hK 0 0).mul ((hc1 1).inner (hc2 1))).add
    ((hK 1 1).mul ((hc1 0).inner (hc2 0)))).sub
    ((hK 0 1).mul ((hc1 0).inner (hc2 1)))).sub
    ((hK 1 0).mul ((hc1 1).inner (hc2 0)))|>.re.integrable (S.μ.prod S.μ)
  have hD := (((S.b_bddSM 0).comp hsnd).apply (hb.comp hfst)).norm_sq.integrable (S.μ.prod S.μ)
  have hsplit := integral_integral_add (hA.sub hC) hD
  have hsplit2 := integral_integral_sub hA hC
  have hn : ‖(2 : ℂ)‖ ^ 2 = 4 := by norm_num
  rw [H_apply, norm_smul, mul_pow, hn, norm_sq_integral hB]
  simp only [normSq_H_integrand]
  simp only [Pi.sub_apply] at hsplit
  rw [hsplit, hsplit2, T2, T3, T4]
  ring

/-- The integrand of one row of the comparison form. -/
theorem norm_sq_Frow (R : Row) (x : S.X) (ψ : S.F) :
    ‖S.Frow R x ψ‖ ^ 2 = R.lam ^ 2 * ‖S.b R.t x ψ‖ ^ 2
    + (∑ p ∈ range 8, ∑ j ∈ range 9, 2 * R.lam * R.al p j *
        (⟪S.c (p + j - R.t) x (S.b R.t x ψ), S.c j x (S.b p x ψ)⟫_ℂ).re
      + ∑ p ∈ range 8, ∑ j ∈ range 9, ∑ q ∈ range 8, ∑ h ∈ range 9, R.al p j * R.al q h *
        (S.KU (p + j - R.t) (q + h - R.t) x x *
          ⟪S.c j x (S.b p x ψ), S.c h x (S.b q x ψ)⟫_ℂ).re)
    - ∑ p ∈ range 8, ∑ j ∈ range 9, ∑ q ∈ range 8, ∑ h ∈ range 9, R.al p j * R.al q h *
      (⟪S.c (q + h - R.t) x (S.c j x (S.b p x ψ)),
        S.c (p + j - R.t) x (S.c h x (S.b q x ψ))⟫_ℂ).re := by
  set w : ℕ → ℕ → S.F := fun p j =>
    ContinuousLinearMap.adjoint (S.c (p + j - R.t) x) (S.c j x (S.b p x ψ)) with hw
  set W : S.F := ∑ p ∈ range 8, ∑ j ∈ range 9, (R.al p j : ℂ) • w p j with hW
  have hF : S.Frow R x ψ = (R.lam : ℂ) • S.b R.t x ψ + W := by
    simp only [Frow, _root_.add_apply, _root_.sum_apply, _root_.smul_apply, hW, hw]
    rfl
  have hr : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z => by simp
  have h1 : (⟪S.b R.t x ψ, W⟫_ℂ).re = ∑ p ∈ range 8, ∑ j ∈ range 9, R.al p j *
      (⟪S.c (p + j - R.t) x (S.b R.t x ψ), S.c j x (S.b p x ψ)⟫_ℂ).re := by
    simp only [hW, hw, inner_sum, inner_smul_right, Complex.re_sum, hr,
      ContinuousLinearMap.adjoint_inner_right]
  have h2 : ∀ p j q h, (⟪w p j, w q h⟫_ℂ).re =
      (S.KU (p + j - R.t) (q + h - R.t) x x *
          ⟪S.c j x (S.b p x ψ), S.c h x (S.b q x ψ)⟫_ℂ).re -
      (⟪S.c (q + h - R.t) x (S.c j x (S.b p x ψ)),
        S.c (p + j - R.t) x (S.c h x (S.b q x ψ))⟫_ℂ).re := fun p j q h => by
    simp only [hw]
    rw [ContinuousLinearMap.adjoint_inner_left, c_adjoint_apply, inner_sub_right,
      inner_smul_right, ContinuousLinearMap.adjoint_inner_right, Complex.sub_re]
  have h3 : ‖W‖ ^ 2 = ∑ p ∈ range 8, ∑ j ∈ range 9, ∑ q ∈ range 8, ∑ h ∈ range 9,
      R.al p j * R.al q h * (⟪w p j, w q h⟫_ℂ).re := by
    rw [← re_inner_self, hW]
    simp only [sum_inner]
    simp only [inner_sum]
    simp only [inner_smul_left, inner_smul_right, Complex.re_sum, hr, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun h _ => ?_
    ring
  have h4 : ‖(R.lam : ℂ) • S.b R.t x ψ + W‖ ^ 2 =
      R.lam ^ 2 * ‖S.b R.t x ψ‖ ^ 2 + 2 * R.lam * (⟪S.b R.t x ψ, W⟫_ℂ).re + ‖W‖ ^ 2 := by
    have h5 := norm_add_sq (𝕜 := ℂ) ((R.lam : ℂ) • S.b R.t x ψ) W
    rw [h5, norm_smul, mul_pow, inner_smul_left, Complex.conj_ofReal]
    have h6 : ‖(R.lam : ℂ)‖ ^ 2 = R.lam ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h6]
    change _ + 2 * ((R.lam : ℂ) * ⟪S.b R.t x ψ, W⟫_ℂ).re + _ = _
    rw [hr]
    ring
  rw [hF, h4, h1, h3]
  simp only [h2, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  ring

/-- Normal ordering of the comparison form. -/
theorem Kform_eq (ψ : S.F) : S.Kform ψ = S.K2 ψ + S.K3 ψ + S.K4 ψ := by
  have hb : ∀ p, BddSM fun x => S.b p x ψ := fun p => (S.b_bddSM p).apply (BddSM.const ψ)
  have hcb : ∀ j p, BddSM fun x => S.c j x (S.b p x ψ) := fun j p => (S.c_bddSM j).apply (hb p)
  have hccb : ∀ i j p, BddSM fun x => S.c i x (S.c j x (S.b p x ψ)) := fun i j p =>
    (S.c_bddSM i).apply (hcb j p)
  have hK : ∀ i j, BddSM fun x : S.X => S.KU i j x x := fun i j =>
    (S.u_bddSM i).inner (S.u_bddSM j)
  unfold Kform K2 K3 K4
  rw [← List.sum_map_add, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun R _ => ?_)
  have hA := ((hb R.t).norm_sq.const_mul (R.lam ^ 2)).integrable S.μ
  have hB := ((BddSM.sum (range 8) fun p _ => BddSM.sum (range 9) fun j _ =>
      ((hcb (p + j - R.t) R.t).inner (hcb j p)).re.const_mul (2 * R.lam * R.al p j)).add
    (BddSM.sum (range 8) fun p _ => BddSM.sum (range 9) fun j _ =>
      BddSM.sum (range 8) fun q _ => BddSM.sum (range 9) fun h _ =>
      ((hK (p + j - R.t) (q + h - R.t)).mul ((hcb j p).inner (hcb h q))).re.const_mul
        (R.al p j * R.al q h))).integrable S.μ
  have hC := (BddSM.sum (range 8) fun p _ => BddSM.sum (range 9) fun j _ =>
      BddSM.sum (range 8) fun q _ => BddSM.sum (range 9) fun h _ =>
      ((hccb (q + h - R.t) j p).inner (hccb (p + j - R.t) h q)).re.const_mul
        (R.al p j * R.al q h)).integrable S.μ
  have h1 := integral_sub (hA.add hB) hC
  have h2 := integral_add hA hB
  simp only [Pi.add_apply] at h1
  simp only [norm_sq_Frow]
  rw [h1, h2, integral_const_mul]
  ring

/-! ### Vanishing of the lowest relative levels -/

/-- The coupling coefficients with centre level zero. -/
theorem coup_top (u v : ℝ) {z p : ℕ} (hp : p ≤ z) :
    coup u v z z p = √((p.factorial * (z - p).factorial : ℝ) / z.factorial) *
      (u ^ p * (-v) ^ (z - p) * z.choose p) := by
  have h1 : (Polynomial.C u * Polynomial.X - Polynomial.C v) ^ z =
      ((Polynomial.X + Polynomial.C (-v)) ^ z).comp (Polynomial.C u * Polynomial.X) := by
    simp [sub_eq_add_neg]
  rw [coup, ite_eq_left ⟨le_rfl, hp⟩, Nat.sub_self, pow_zero, mul_one, h1,
    Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_X_add_C_pow]
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one]
  ring

theorem c_sq_apply (j : ℕ) (x : S.X) (φ : S.F) : S.c j x (S.c j x φ) = 0 :=
  congrArg (fun A : S.F →L[ℂ] S.F => A φ) (S.c_sq j x)

theorem b_one_apply (x : S.X) (φ : S.F) :
    S.b 1 x φ = ((pairCoeff 1 0 2 : ℝ) : ℂ) • S.c 2 x (S.c 0 x φ) := by
  have h : S.b 1 x = ((pairCoeff 1 0 2 : ℝ) : ℂ) • (S.c 2 x * S.c 0 x) := by
    rw [b_eq]
    simp [Finset.sum_range_succ]
  rw [h]; rfl

theorem b_two_apply (x : S.X) (φ : S.F) :
    S.b 2 x φ = ((pairCoeff 2 0 3 : ℝ) : ℂ) • S.c 3 x (S.c 0 x φ) +
      ((pairCoeff 2 1 2 : ℝ) : ℂ) • S.c 2 x (S.c 1 x φ) := by
  have h : S.b 2 x = ((pairCoeff 2 0 3 : ℝ) : ℂ) • (S.c 3 x * S.c 0 x) +
      ((pairCoeff 2 1 2 : ℝ) : ℂ) • (S.c 2 x * S.c 1 x) := by
    rw [b_eq]
    simp [Finset.sum_range_succ]
  rw [h]; rfl

theorem b_three_apply (x : S.X) (φ : S.F) :
    S.b 3 x φ = ((pairCoeff 3 0 4 : ℝ) : ℂ) • S.c 4 x (S.c 0 x φ) +
      ((pairCoeff 3 1 3 : ℝ) : ℂ) • S.c 3 x (S.c 1 x φ) := by
  have h : S.b 3 x = ((pairCoeff 3 0 4 : ℝ) : ℂ) • (S.c 4 x * S.c 0 x) +
      ((pairCoeff 3 1 3 : ℝ) : ℂ) • (S.c 3 x * S.c 1 x) := by
    rw [b_eq]
    simp [Finset.sum_range_succ]
  rw [h]; rfl

/-- The coefficient of `c 3 * c 1 * c 0` in the three-body annihilator of relative level three. -/
theorem s3_three_eq_zero :
    s3 3 3 0 - s3 3 3 2 * pairCoeff 2 0 3 + s3 3 3 3 * pairCoeff 3 1 3 = 0 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have p2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have p3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have r1 : √(2 / 3 : ℝ) = √2 / √3 := Real.sqrt_div (by norm_num) _
  have r2 : √(1 / 3 : ℝ) = 1 / √3 := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have r3 : √(1 / 12 : ℝ) = 1 / (2 * √3) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    field_simp
    nlinarith
  have r4 : √(1 / 8 : ℝ) = 1 / (2 * √2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    field_simp
    nlinarith
  have e0 : s3 3 3 0 = -(√2 / √3) ^ 3 := by
    rw [s3, coup_top _ _ (by norm_num), r1]
    norm_num [Nat.factorial]
    try ring
  have e2 : s3 3 3 2 = 1 / √3 * ((1 / √3) ^ 2 * -(√2 / √3) * 3) := by
    have hq : ((2 : ℕ).factorial * (3 - 2 : ℕ).factorial : ℝ) / (3 : ℕ).factorial = 1 / 3 := by
      norm_num [Nat.factorial]
    have hch : ((Nat.choose 3 2 : ℕ) : ℝ) = 3 := by norm_num [Nat.choose]
    rw [s3, coup_top _ _ (by norm_num), hq, hch, r1, r2, pow_one]
  have e3 : s3 3 3 3 = (1 / √3) ^ 3 := by
    rw [s3, coup_top _ _ (by norm_num)]
    norm_num [Nat.factorial]
  have f2 : pairCoeff 2 0 3 = 3 * (1 / (2 * √3)) := by
    rw [← r3, pairCoeff]
    norm_num [Nat.factorial]
  have f3 : pairCoeff 3 1 3 = 2 * (1 / (2 * √2)) := by
    rw [← r4, pairCoeff]
    norm_num [Nat.factorial]
  rw [e0, e2, e3, f2, f3]
  have h24 : (√2 : ℝ) ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]; norm_num
  field_simp
  ring_nf
  simp only [h2, h3, h24]
  norm_num

/-- The relative levels `0`, `1` and `3` vanish after antisymmetrization. -/
theorem Xi_zero {z : ℕ} (hz : z = 0 ∨ z = 1 ∨ z = 3) (x : S.X) : S.Xi z z x = 0 := by
  have hap : ∀ (z : ℕ) (φ : S.F), S.Xi z z x φ =
      ∑ p ∈ range (z + 1), (s3 z z p : ℂ) • S.c (z - p) x (S.b p x φ) := fun z φ => by
    simp only [Xi, _root_.sum_apply, _root_.smul_apply]
    rfl
  ext φ
  rw [hap, _root_.zero_apply]
  rcases hz with rfl | rfl | rfl
  · have h : S.c 0 x (S.c 1 x (S.c 0 x φ)) = 0 := by
      rw [S.c_anti_apply 0 1, c_sq_apply, map_zero, neg_zero]
    simp [b_zero_apply, h]
  · have h : S.c 0 x (S.c 2 x (S.c 0 x φ)) = 0 := by
      rw [S.c_anti_apply 0 2, c_sq_apply, map_zero, neg_zero]
    simp [Finset.sum_range_succ, b_zero_apply, b_one_apply, h, c_sq_apply]
  · have k1 : S.c 1 x (S.c 3 x (S.c 0 x φ)) = -S.c 3 x (S.c 1 x (S.c 0 x φ)) :=
      S.c_anti_apply 1 3 x x _
    have k2 : S.c 1 x (S.c 2 x (S.c 1 x φ)) = 0 := by
      rw [S.c_anti_apply 1 2, c_sq_apply, map_zero, neg_zero]
    have k3 : S.c 0 x (S.c 4 x (S.c 0 x φ)) = 0 := by
      rw [S.c_anti_apply 0 4, c_sq_apply, map_zero, neg_zero]
    have k4 : S.c 0 x (S.c 3 x (S.c 1 x φ)) = S.c 3 x (S.c 1 x (S.c 0 x φ)) := by
      rw [S.c_anti_apply 0 3, S.c_anti_apply 0 1, map_neg, neg_neg]
    have hz : ((s3 3 3 0 : ℝ) : ℂ) - ((s3 3 3 2 : ℝ) : ℂ) * ((pairCoeff 2 0 3 : ℝ) : ℂ) +
        ((s3 3 3 3 : ℝ) : ℂ) * ((pairCoeff 3 1 3 : ℝ) : ℂ) = 0 := by
      exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) s3_three_eq_zero
    have hs : ∑ p ∈ range (3 + 1), (s3 3 3 p : ℂ) • S.c (3 - p) x (S.b p x φ) =
        (((s3 3 3 0 : ℝ) : ℂ) - ((s3 3 3 2 : ℝ) : ℂ) * ((pairCoeff 2 0 3 : ℝ) : ℂ) +
          ((s3 3 3 3 : ℝ) : ℂ) * ((pairCoeff 3 1 3 : ℝ) : ℂ)) •
            S.c 3 x (S.c 1 x (S.c 0 x φ)) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.reduceSub,
        Nat.sub_self, b_zero_apply, b_one_apply, b_two_apply, b_three_apply, map_add, map_smul,
        k1, k2, k3, k4, c_sq_apply]
      module
    rw [hs, hz, zero_smul]

/-! ### Four-body annihilators -/

/-- The annihilator of an increasing quadruple of jets. -/
def quad (A : ℕ × ℕ × ℕ × ℕ) (x : S.X) : S.F →L[ℂ] S.F :=
  S.c A.2.2.2 x * S.c A.2.2.1 x * S.c A.2.1 x * S.c A.1 x

/-- The product of four annihilators, for the pair `i < l` and the pair `j < k`. -/
def four (i l j k : ℕ) (x : S.X) : S.F →L[ℂ] S.F :=
  S.c k x * S.c j x * (S.c l x * S.c i x)

theorem four_apply (i l j k : ℕ) (x : S.X) (φ : S.F) :
    S.four i l j k x φ = S.c k x (S.c j x (S.c l x (S.c i x φ))) := rfl

theorem four_eq_zero {i l j k : ℕ} (h : i = j ∨ i = k ∨ l = j ∨ l = k) (x : S.X) :
    S.four i l j k x = 0 := by
  ext φ
  rw [four_apply, _root_.zero_apply]
  rcases h with rfl | rfl | rfl | rfl
  · rw [S.c_anti_apply i l, c_sq_apply, map_zero, neg_zero, map_zero]
  · rw [S.c_anti_apply i j, S.c_anti_apply i l, c_sq_apply, map_zero, neg_zero, map_zero,
      neg_zero]
  · rw [c_sq_apply, map_zero]
  · rw [S.c_anti_apply j l, map_neg, c_sq_apply, neg_zero]

variable (i₁ i₂ i₃ i₄ : ℕ)

theorem four_1234 (x : S.X) : S.four i₁ i₂ i₃ i₄ x = S.quad (i₁, i₂, i₃, i₄) x := rfl

theorem four_1324 (x : S.X) : S.four i₁ i₃ i₂ i₄ x = -S.quad (i₁, i₂, i₃, i₄) x := by
  ext φ
  change S.c i₄ x (S.c i₂ x (S.c i₃ x (S.c i₁ x φ))) =
    -S.c i₄ x (S.c i₃ x (S.c i₂ x (S.c i₁ x φ)))
  rw [S.c_anti_apply i₂ i₃, map_neg]

theorem four_1423 (x : S.X) : S.four i₁ i₄ i₂ i₃ x = S.quad (i₁, i₂, i₃, i₄) x := by
  ext φ
  change S.c i₃ x (S.c i₂ x (S.c i₄ x (S.c i₁ x φ))) =
    S.c i₄ x (S.c i₃ x (S.c i₂ x (S.c i₁ x φ)))
  rw [S.c_anti_apply i₂ i₄, map_neg, S.c_anti_apply i₃ i₄, neg_neg]

theorem four_2314 (x : S.X) : S.four i₂ i₃ i₁ i₄ x = S.quad (i₁, i₂, i₃, i₄) x := by
  ext φ
  change S.c i₄ x (S.c i₁ x (S.c i₃ x (S.c i₂ x φ))) =
    S.c i₄ x (S.c i₃ x (S.c i₂ x (S.c i₁ x φ)))
  rw [S.c_anti_apply i₁ i₃, S.c_anti_apply i₁ i₂]
  simp only [map_neg, neg_neg]

theorem four_2413 (x : S.X) : S.four i₂ i₄ i₁ i₃ x = -S.quad (i₁, i₂, i₃, i₄) x := by
  ext φ
  change S.c i₃ x (S.c i₁ x (S.c i₄ x (S.c i₂ x φ))) =
    -S.c i₄ x (S.c i₃ x (S.c i₂ x (S.c i₁ x φ)))
  rw [S.c_anti_apply i₁ i₄, S.c_anti_apply i₁ i₂]
  simp only [map_neg, neg_neg]
  rw [S.c_anti_apply i₃ i₄]

theorem four_3412 (x : S.X) : S.four i₃ i₄ i₁ i₂ x = S.quad (i₁, i₂, i₃, i₄) x := by
  ext φ
  change S.c i₂ x (S.c i₁ x (S.c i₄ x (S.c i₃ x φ))) =
    S.c i₄ x (S.c i₃ x (S.c i₂ x (S.c i₁ x φ)))
  rw [S.c_anti_apply i₁ i₄, S.c_anti_apply i₁ i₃]
  simp only [map_neg, neg_neg]
  rw [S.c_anti_apply i₂ i₄, S.c_anti_apply i₂ i₃]
  simp only [map_neg, neg_neg]

/-- Quadruples made of two increasing pairs, with sum `D + 1`. -/
def pairPairs (D : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (range (D + 2) ×ˢ range (D + 2) ×ˢ range (D + 2) ×ˢ range (D + 2)).filter fun A =>
    A.1 < A.2.1 ∧ A.2.2.1 < A.2.2.2 ∧ A.1 + A.2.1 + A.2.2.1 + A.2.2.2 = D + 1

/-- The four-body annihilator as a sum over two increasing pairs. -/
theorem Om_eq_pairPairs (D r : ℕ) (x : S.X) :
    S.Om D D r x = ∑ A ∈ pairPairs D,
      (wterm D r A.1 A.2.1 A.2.2.1 A.2.2.2 : ℂ) • S.four A.1 A.2.1 A.2.2.1 A.2.2.2 x := by
  have h1 : ∀ a ∈ triples D, (s4 D r a.1 a.2.1 a.2.2 : ℂ) •
      (S.c a.2.2 x * S.c a.2.1 x * S.b a.1 x) =
      ∑ i ∈ (range (a.1 + 2)).filter (fun i => i < a.1 + 1 - i),
        ((pairCoeff a.1 i (a.1 + 1 - i) * s4 D r a.1 a.2.1 a.2.2 : ℝ) : ℂ) •
          S.four i (a.1 + 1 - i) a.2.1 a.2.2 x := fun a _ => by
    rw [b_eq, ← Finset.sum_filter, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, smul_smul, four]
    push_cast
    rw [mul_comm]
  rw [Om, Finset.sum_congr rfl h1, Finset.sum_sigma']
  refine Finset.sum_bij' (fun s _ => (s.2, s.1.1 + 1 - s.2, s.1.2.1, s.1.2.2))
    (fun A _ => ⟨(A.1 + A.2.1 - 1, A.2.2.1, A.2.2.2), A.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨p, j, k⟩, i⟩ hs
    simp only [Finset.mem_sigma, triples, pairPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hs ⊢
    omega
  · rintro ⟨i, l, j, k⟩ hs
    simp only [Finset.mem_sigma, triples, pairPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hs ⊢
    omega
  · rintro ⟨⟨p, j, k⟩, i⟩ hs
    simp only [Finset.mem_sigma, triples, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hs
    have h : i + (p + 1 - i) - 1 = p := by omega
    simp only [h]
  · rintro ⟨i, l, j, k⟩ hs
    simp only [pairPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hs
    have h : i + l - 1 + 1 - i = l := by omega
    simp only [h]
  · rintro ⟨⟨p, j, k⟩, i⟩ hs
    simp only [Finset.mem_sigma, triples, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hs
    have h : i + (p + 1 - i) - 1 = p := by omega
    simp only [wterm, h]

/-- Two increasing pairs without common elements are interlaced in one of six ways. -/
theorem ite_pairs_split {E : Type*} [AddCommGroup E] (g : E) {i l j k : ℕ} (P : Prop)
    [Decidable P] (hg : (i = j ∨ i = k ∨ l = j ∨ l = k) → g = 0) :
    (if i < l ∧ j < k ∧ P then g else 0) =
      (if i < l ∧ l < j ∧ j < k ∧ P then g else 0) +
      (if i < j ∧ j < l ∧ l < k ∧ P then g else 0) +
      (if i < j ∧ j < k ∧ k < l ∧ P then g else 0) +
      (if j < i ∧ i < l ∧ l < k ∧ P then g else 0) +
      (if j < i ∧ i < k ∧ k < l ∧ P then g else 0) +
      (if j < k ∧ k < i ∧ i < l ∧ P then g else 0) := by
  by_cases hP : P
  · simp only [hP, and_true]
    split_ifs <;> first
      | (exfalso; omega)
      | (simp; done)
      | (rw [hg (by omega)]; simp)
  · simp [hP]

/-- The sum over two increasing pairs in terms of increasing quadruples. -/
theorem sum_pairPairs {E : Type*} [AddCommGroup E] (D : ℕ) (g : ℕ → ℕ → ℕ → ℕ → E)
    (hg : ∀ i l j k, (i = j ∨ i = k ∨ l = j ∨ l = k) → g i l j k = 0) :
    ∑ A ∈ pairPairs D, g A.1 A.2.1 A.2.2.1 A.2.2.2 =
      ∑ A ∈ quads D, (g A.1 A.2.1 A.2.2.1 A.2.2.2 + g A.1 A.2.2.1 A.2.1 A.2.2.2 +
        g A.1 A.2.2.2 A.2.1 A.2.2.1 + g A.2.1 A.2.2.1 A.1 A.2.2.2 +
        g A.2.1 A.2.2.2 A.1 A.2.2.1 + g A.2.2.1 A.2.2.2 A.1 A.2.1) := by
  rw [pairPairs, Finset.sum_filter, Finset.sum_congr rfl fun A _ =>
    ite_pairs_split (g A.1 A.2.1 A.2.2.1 A.2.2.2) _ (hg A.1 A.2.1 A.2.2.1 A.2.2.2)]
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          refine Finset.sum_bij' (fun A _ => (A.1, A.2.2.1, A.2.1, A.2.2.2))
            (fun A _ => (A.1, A.2.2.1, A.2.1, A.2.2.2)) ?_ ?_ ?_ ?_ ?_ <;>
          rintro ⟨i, l, j, k⟩ hA <;>
          simp only [quads, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hA ⊢
          all_goals omega
        · refine Finset.sum_bij' (fun A _ => (A.1, A.2.2.1, A.2.2.2, A.2.1))
            (fun A _ => (A.1, A.2.2.2, A.2.1, A.2.2.1)) ?_ ?_ ?_ ?_ ?_ <;>
          rintro ⟨i, l, j, k⟩ hA <;>
          simp only [quads, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hA ⊢
          all_goals omega
      · refine Finset.sum_bij' (fun A _ => (A.2.2.1, A.1, A.2.1, A.2.2.2))
          (fun A _ => (A.2.1, A.2.2.1, A.1, A.2.2.2)) ?_ ?_ ?_ ?_ ?_ <;>
        rintro ⟨i, l, j, k⟩ hA <;>
        simp only [quads, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hA ⊢
        all_goals omega
    · refine Finset.sum_bij' (fun A _ => (A.2.2.1, A.1, A.2.2.2, A.2.1))
        (fun A _ => (A.2.1, A.2.2.2, A.1, A.2.2.1)) ?_ ?_ ?_ ?_ ?_ <;>
      rintro ⟨i, l, j, k⟩ hA <;>
      simp only [quads, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hA ⊢
      all_goals omega
  · refine Finset.sum_bij' (fun A _ => (A.2.2.1, A.2.2.2, A.1, A.2.1))
      (fun A _ => (A.2.2.1, A.2.2.2, A.1, A.2.1)) ?_ ?_ ?_ ?_ ?_ <;>
    rintro ⟨i, l, j, k⟩ hA <;>
    simp only [quads, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hA ⊢
    all_goals omega

/-- The four-body annihilators in terms of increasing quadruples, for every pair level. -/
theorem Om_eq_quad' (D r : ℕ) (x : S.X) :
    S.Om D D r x = ∑ A ∈ quads D, (W4 D r A : ℂ) • S.quad A x := by
  rw [Om_eq_pairPairs, sum_pairPairs D fun i l j k =>
    (wterm D r i l j k : ℂ) • S.four i l j k x]
  · refine Finset.sum_congr rfl fun A _ => ?_
    obtain ⟨i₁, i₂, i₃, i₄⟩ := A
    simp only [S.four_1234 i₁ i₂ i₃ i₄, S.four_1324 i₁ i₂ i₃ i₄, S.four_1423 i₁ i₂ i₃ i₄,
      S.four_2314 i₁ i₂ i₃ i₄, S.four_2413 i₁ i₂ i₃ i₄, S.four_3412 i₁ i₂ i₃ i₄, W4]
    push_cast
    module
  · intro i l j k h
    rw [S.four_eq_zero h, smul_zero]

/-- The four-body annihilators in terms of increasing quadruples. -/
theorem Om_eq_quad {D r : ℕ} (hr : r ∈ odds D) (x : S.X) :
    S.Om D D r x = ∑ A ∈ quads D, (W4 D r A : ℂ) • S.quad A x := by
  have _ := hr
  exact S.Om_eq_quad' D r x

end JetSystem

end LaughlinGap
