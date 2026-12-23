-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.PinBundle
public import LaughlinBerry.PinMotion

@[expose] public section

/-!
# Holomorphic frames for the ground spaces over the pins

At a fixed flux the operator `∂̄` in the pins maps sections of the ground spaces to sections of the ground
spaces. If the pins are distinct, the condition of a pin at `x` is that an evaluation at `x` vanishes, and this
evaluation depends holomorphically on `x`, up to a factor. The general case follows by continuity.
So the ground spaces have holomorphic frames, which depend only on the divisor of the pins.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

namespace HoloFrame

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Twice the derivative `∂̄ s` in the direction `v`. -/
def bar (s : V → F) (ζ v : V) : F := fderiv ℝ s ζ v + I • fderiv ℝ s ζ (I • v)

/-- A function with `∂̄ s = 0` is holomorphic. -/
theorem holo_of_bar {s : V → F} {ζ : V} (hs : DifferentiableAt ℝ s ζ) (h : ∀ v, bar s ζ v = 0) :
    DifferentiableAt ℂ s ζ := by
  have h1 : ∀ v, fderiv ℝ s ζ (I • v) = I • fderiv ℝ s ζ v := fun v => by
    have h2 : fderiv ℝ s ζ v = -(I • fderiv ℝ s ζ (I • v)) := eq_neg_of_add_eq_zero_left (h v)
    rw [h2, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  let L : V →ₗ[ℂ] F :=
    { toFun := fderiv ℝ s ζ
      map_add' := map_add _
      map_smul' := fun c v => by
        have h3 : c • v = c.re • v + c.im • (I • v) := by
          conv_lhs => rw [← Complex.re_add_im c]
          rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
        rw [h3, map_add, map_smul, map_smul, h1, RingHom.id_apply]
        conv_rhs => rw [← Complex.re_add_im c]
        rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul] }
  exact (differentiableAt_iff_restrictScalars ℝ hs).2 ⟨⟨L, (fderiv ℝ s ζ).continuous⟩, rfl⟩

/-- `L w + i L (i w) = 2 conj w ∂̄` for a function of one complex variable. -/
theorem bar_one {σ : ℂ → ℂ} {z : ℂ} (w : ℂ) :
    fderiv ℝ σ z w + I * fderiv ℝ σ z (I * w) = 2 * conj w * dbarC σ z := by
  have h1 : w = w.re • (1 : ℂ) + w.im • I := by simp
  have h2 : I * w = (-w.im) • (1 : ℂ) + w.re • I := by
    apply Complex.ext <;> simp
  have h3 : conj w = (w.re : ℂ) - w.im * I := by
    apply Complex.ext <;> simp
  have e1 : fderiv ℝ σ z w = w.re * fderiv ℝ σ z 1 + w.im * fderiv ℝ σ z I := by
    conv_lhs => rw [h1]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have e2 : fderiv ℝ σ z (I * w) = ((-w.im : ℝ) : ℂ) * fderiv ℝ σ z 1 + w.re * fderiv ℝ σ z I := by
    rw [h2, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  rw [e1, e2, h3, dbarC]
  push_cast
  linear_combination (w.im : ℂ) * fderiv ℝ σ z I * I_mul_I

/-! ### Frames as graphs -/

/-- **Frames.** If `∂̄` preserves the ranges of a smooth family of projections, there are holomorphic frames
near every point: the vectors in the range of `Φ ζ` with a given projection to the range of `Φ ζ₀`. -/
theorem exists_frame {P : Set V} (hP : IsOpen P) {Φ : V → F →L[ℂ] F} (hΦ : ContDiffOn ℝ ∞ Φ P)
    (hproj : ∀ ζ, IsStarProjection (Φ ζ)) {r : ℕ} (hr : 0 < r)
    (hrank : ∀ ζ, Module.finrank ℂ (LinearMap.range (Φ ζ : F →ₗ[ℂ] F)) = r)
    (hbar : ∀ O : Set V, IsOpen O → O ⊆ P → ∀ s : V → F, ContDiffOn ℝ 1 s O → (∀ ζ ∈ O, Φ ζ (s ζ) = s ζ) →
      ∀ ζ ∈ O, ∀ v, Φ ζ (bar s ζ v) = bar s ζ v) {ζ₀ : V} (hζ₀ : ζ₀ ∈ P) :
    ∃ (O : Set V) (s : Fin r → V → F), IsOpen O ∧ ζ₀ ∈ O ∧ O ⊆ P ∧ (∀ i, DifferentiableOn ℂ (s i) O) ∧
      (∀ ζ ∈ O, LinearIndependent ℂ (fun i => s i ζ) ∧ ∀ i, Φ ζ (s i ζ) = s i ζ) ∧
      ∀ ζ ζ', Φ ζ = Φ ζ' → ∀ i, s i ζ = s i ζ' := by
  set Q := Φ ζ₀ with hQ
  have hQQ : Q * Q = Q := (hproj ζ₀).isIdempotentElem
  have hPP : ∀ ζ, Φ ζ * Φ ζ = Φ ζ := fun ζ => (hproj ζ).isIdempotentElem
  let T : V → F →L[ℂ] F := fun ζ => Q * Φ ζ * Q + (1 - Q)
  have hT : ContDiffOn ℝ ∞ T P := ((contDiffOn_const.mul hΦ).mul contDiffOn_const).add contDiffOn_const
  have hT0 : T ζ₀ = 1 := by
    change Q * Q * Q + (1 - Q) = 1
    rw [hQQ, hQQ]
    abel
  have hu : ∀ᶠ ζ in 𝓝 ζ₀, IsUnit (T ζ) := by
    have h1 : ContinuousAt T ζ₀ := hT.continuousOn.continuousAt (hP.mem_nhds hζ₀)
    refine h1.eventually (Units.isOpen.mem_nhds ?_)
    rw [hT0]
    exact isUnit_one
  have hclose : ∀ᶠ ζ in 𝓝 ζ₀, ‖Φ ζ - Q‖ < 1 := by
    have h1 : ContinuousAt (fun ζ => ‖Φ ζ - Q‖) ζ₀ :=
      ((hΦ.continuousOn.continuousAt (hP.mem_nhds hζ₀)).sub continuousAt_const).norm
    refine h1.eventually_lt continuousAt_const ?_
    rw [hQ, sub_self, norm_zero]
    exact one_pos
  obtain ⟨O, hO, hOo, hO₀⟩ := eventually_nhds_iff.1 ((hu.and hclose).and (hP.mem_nhds hζ₀))
  have hfin : Module.Finite ℂ (LinearMap.range (Q : F →ₗ[ℂ] F)) :=
    Module.finite_of_finrank_pos (by rw [hrank ζ₀]; exact hr)
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.range (Q : F →ₗ[ℂ] F)) (hrank ζ₀)
  · have hb : ∀ i, Q (b i : F) = b i := fun i => by
      obtain ⟨φ, hφ⟩ := (b i).2
      rw [← hφ]
      exact congrArg (fun B : F →L[ℂ] F => B φ) hQQ
    let s : Fin r → V → F := fun i ζ => Φ ζ (Ring.inverse (T ζ) (b i))
    have hsΦ : ∀ i ζ, Φ ζ (s i ζ) = s i ζ := fun i ζ => congrArg (fun B : F →L[ℂ] F => B _) (hPP ζ)
    have hsQ : ∀ i, ∀ ζ ∈ O, Q (s i ζ) = b i := by
      intro i ζ hζ
      set u := Ring.inverse (T ζ) (b i : F) with hudef
      have h1 : T ζ u = b i :=
        congrArg (fun B : F →L[ℂ] F => B (b i : F)) (Ring.mul_inverse_cancel _ (hO ζ hζ).1.1)
      have h2 : Q (Φ ζ (Q u)) + (u - Q u) = b i := h1
      have h3 : Q (u - Q u) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact (congrArg (fun B : F →L[ℂ] F => B u) hQQ).symm
      have h4 : u - Q u = 0 := by
        have h5 := congrArg Q h2
        rw [map_add, h3, add_zero, hb] at h5
        have h6 : Q (Q (Φ ζ (Q u))) = Q (Φ ζ (Q u)) := congrArg (fun B : F →L[ℂ] F => B _) hQQ
        rw [h6] at h5
        rw [h5] at h2
        exact left_eq_add.1 h2.symm
      have h7 : Q u = u := (sub_eq_zero.1 h4).symm
      rw [h4, add_zero, h7] at h2
      exact h2
    have hsm : ∀ i, ContDiffOn ℝ ∞ (s i) O := by
      intro i ζ hζ
      have h1 : ContDiffAt ℝ ∞ Φ ζ := hΦ.contDiffAt (hP.mem_nhds (hO ζ hζ).2)
      have h2 : ContDiffAt ℝ ∞ T ζ := hT.contDiffAt (hP.mem_nhds (hO ζ hζ).2)
      obtain ⟨w, hw⟩ := (hO ζ hζ).1.1
      have h3 : ContDiffAt ℝ ∞ (Ring.inverse : (F →L[ℂ] F) → F →L[ℂ] F) (T ζ) :=
        hw ▸ contDiffAt_ringInverse ℝ w
      have h4 : ContDiffAt ℝ ∞ (fun ζ => Φ ζ * Ring.inverse (T ζ)) ζ :=
        h1.mul (ContDiffAt.comp (g := Ring.inverse) ζ h3 h2)
      let ev : (F →L[ℂ] F) →L[ℝ] F := (ContinuousLinearMap.apply ℂ F (b i : F)).restrictScalars ℝ
      exact (ev.contDiff.contDiffAt.comp ζ h4).contDiffWithinAt
    refine ⟨O, s, hOo, hO₀, fun ζ hζ => (hO ζ hζ).2, fun i ζ hζ => ?_, fun ζ hζ => ⟨?_, fun i => hsΦ i ζ⟩,
      fun ζ ζ' h i => by simp only [s, T, h]⟩
    · have hd : DifferentiableAt ℝ (s i) ζ :=
        ((hsm i).contDiffAt (hOo.mem_nhds hζ)).differentiableAt (by simp)
      refine (holo_of_bar hd fun v => ?_).differentiableWithinAt
      have h1 := hbar O hOo (fun ζ hζ => (hO ζ hζ).2) (s i) ((hsm i).of_le (by simp)) (fun ζ _ => hsΦ i ζ) ζ hζ v
      have h2 : ∀ w, Q (fderiv ℝ (s i) ζ w) = 0 := by
        intro w
        have h3 := (Q.restrictScalars ℝ).hasFDerivAt.comp ζ hd.hasFDerivAt
        have h4 : HasFDerivAt (fun ζ => Q (s i ζ)) (0 : V →L[ℝ] F) ζ := by
          refine (hasFDerivAt_const (b i : F) ζ).congr_of_eventuallyEq ?_
          filter_upwards [hOo.mem_nhds hζ] with ζ' hζ' using hsQ i ζ' hζ'
        exact congrArg (fun B : V →L[ℝ] F => B w) (h3.unique h4)
      have h5 : Q (bar (s i) ζ v) = 0 := by rw [bar, map_add, map_smul, h2, h2, smul_zero, add_zero]
      have h6 : ‖bar (s i) ζ v‖ ≤ ‖Φ ζ - Q‖ * ‖bar (s i) ζ v‖ := by
        have h7 := (Φ ζ - Q).le_opNorm (bar (s i) ζ v)
        rwa [sub_apply, h1, h5, sub_zero] at h7
      have h8 := (hO ζ hζ).1.2
      have h9 : ‖bar (s i) ζ v‖ = 0 := by nlinarith [norm_nonneg (bar (s i) ζ v)]
      exact norm_eq_zero.1 h9
    · have h1 : LinearIndependent ℂ fun i => ((b i : LinearMap.range (Q : F →ₗ[ℂ] F)) : F) :=
        b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
      refine LinearIndependent.of_comp (Q : F →ₗ[ℂ] F) ?_
      have h2 : ((Q : F →ₗ[ℂ] F) ∘ fun i => s i ζ) = fun i => (b i : F) := funext fun i => hsQ i ζ hζ
      rw [h2]
      exact h1

/-! ### Evaluations -/

section Evaluation

variable {R : RefSurface} {A : ℝ} {M : MagLine R A} {a : closedForms R.X} (B : Ranks.Basis M.toLineData a 0)
  (W : FockRep M.Space F)

/-- The representative of the value at `x`, in the trivialization `i`. -/
def rep (i : M.E.ι) (x : R.X) : M.Space := ∑ l, conj (B.S l i x) • B.e l

theorem a_rep (i : M.E.ι) (x : R.X) (ψ : F) :
    W.a (rep B i x) ψ = ∑ l, B.S l i x • W.a (B.e l) ψ := by
  rw [rep, map_sum, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smulₛₗ, conj_conj]
  rfl

theorem inner_rep {f : M.Space} {s : M.E.ι → R.X → ℂ} (hf : M.Rep a f s) (i : M.E.ι) (x : R.X) :
    ⟪rep B i x, f⟫_ℂ = s i x := by
  have hfU : f ∈ M.Uvan a 0 := (Solve.mem_U_iff M.toLineData a f).2 ⟨s, hf⟩
  rw [B.section_eq hfU hf, rep, sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_left, conj_conj, mul_comm]

/-- A ground state with a pin at `x` vanishes at `x`. -/
theorem eval_zero {D : R.X →₀ ℕ} {N : ℕ} {ψ : F} (hψ : ψ ∈ M.ground W a D N) {x : R.X} (hx : D x ≠ 0)
    {i : M.E.ι} (hi : x ∈ (M.E.chart i).source) : ∑ l, B.S l i x • W.a (B.e l) ψ = 0 := by
  rw [← a_rep]
  refine hψ.2.1 _ ((Submodule.mem_orthogonal' _ _).2 fun f hf => ?_)
  obtain ⟨s, hs, hv⟩ := (LineData.mem_Uvan_iff M.toLineData a D f).1 hf
  rw [inner_rep B hs]
  have h1 := hv x
  rw [LineData.VanishTo] at h1
  have h2 : s (M.E.idx x) x = 0 := by
    have h3 := h1.eq_zero_imp.self_of_nhds
    exact h3 (by rw [sub_self, zero_pow hx])
  rw [hs.1.1.change i (M.E.idx x) x ⟨hi, M.E.idx_mem x⟩, h2, mul_zero]

/-- At distinct points the vanishing of the evaluations is sufficient. -/
theorem orth_of_eval {k : ℕ} {x : Fin k → R.X} (hx : Function.Injective x) {ψ : F}
    (h0 : ∀ f ∈ (M.U a)ᗮ, W.a f ψ = 0)
    (h : ∀ j, ∃ i, x j ∈ (M.E.chart i).source ∧ ∑ l, B.S l i (x j) • W.a (B.e l) ψ = 0) :
    ∀ f ∈ (M.Uvan a (divisor x))ᗮ, W.a f ψ = 0 := by
  let L : Submodule ℂ M.Space :=
    { carrier := {f | W.a f ψ = 0}
      zero_mem' := by simp
      add_mem' := fun {f g} hf hg => by
        change W.a (f + g) ψ = 0
        rw [map_add, add_apply, show W.a f ψ = 0 from hf, show W.a g ψ = 0 from hg, add_zero]
      smul_mem' := fun c f hf => by
        change W.a (c • f) ψ = 0
        rw [map_smulₛₗ, smul_apply, show W.a f ψ = 0 from hf, smul_zero] }
  have hLc : IsClosed (L : Set M.Space) :=
    isClosed_eq ((FockAlg.continuous_a W).clm_apply continuous_const) continuous_const
  have hfin := Ranks.finite_U (M := M) a
  have h1 : Lᗮ ≤ M.Uvan a (divisor x) := by
    intro f hf
    have h2 : f ∈ M.U a := by
      have h3 : (M.U a)ᗮᗮ = M.U a := Submodule.orthogonal_orthogonal _
      rw [← h3]
      exact Submodule.orthogonal_le (show (M.U a)ᗮ ≤ L from fun g hg => h0 g hg) hf
    obtain ⟨s, hs⟩ := (Solve.mem_U_iff M.toLineData a f).1 h2
    refine (LineData.mem_Uvan_iff M.toLineData a _ f).2 ⟨s, hs, fun p => ?_⟩
    by_cases hp : ∃ j, x j = p
    · obtain ⟨j, rfl⟩ := hp
      have h4 : divisor x (x j) = 1 := by
        rw [divisor, Finsupp.finset_sum_apply, Finset.sum_eq_single j]
        · simp
        · intro l _ hl
          exact Finsupp.single_eq_of_ne fun h5 => hl (hx h5.symm)
        · simp
      rw [h4]
      obtain ⟨i, hi, hv⟩ := h j
      have h5 : s i (x j) = 0 := by
        rw [← inner_rep B hs]
        exact (Submodule.mem_orthogonal _ _).1 hf _ (show W.a (rep B i (x j)) ψ = 0 by rw [a_rep]; exact hv)
      set i₀ := M.E.idx (x j) with hi₀
      have hm := M.E.idx_mem (x j)
      have h6 : s i₀ (x j) = 0 := by
        rw [hs.1.1.change i₀ i (x j) ⟨hm, hi⟩, h5, mul_zero]
      have h7 : DifferentiableAt ℝ (fun z => s i₀ ((M.E.chart i₀).symm z)) (M.E.chart i₀ (x j)) :=
        hs.1.1.differentiableAt i₀ hm
      have h8 := h7.isBigO_sub
      simp only [(M.E.chart i₀).left_inv hm, h6, sub_zero] at h8
      rw [LineData.VanishTo]
      simp only [pow_one]
      have h9 := h8.comp_tendsto ((M.E.chart i₀).continuousAt hm).tendsto
      refine (h9.congr' ?_ Filter.EventuallyEq.rfl)
      filter_upwards [(M.E.chart i₀).open_source.mem_nhds hm] with y hy
      rw [Function.comp_apply, (M.E.chart i₀).left_inv hy]
    · have h4 : divisor x p = 0 := by
        rw [divisor, Finsupp.finset_sum_apply]
        exact Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne fun h5 => hp ⟨j, h5.symm⟩
      rw [h4]
      exact Solve.vanishTo_zero M.toLineData hs.1.1 p
  intro f hf
  have h3 : Lᗮᗮ = L := by rw [Submodule.orthogonal_orthogonal_eq_closure, hLc.submodule_topologicalClosure_eq]
  have h4 := Submodule.orthogonal_le h1 hf
  rw [h3] at h4
  exact h4

/-- The sections in any holomorphic chart satisfy the same first order equation. -/
theorem exists_factor {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {i : M.E.ι} {x : R.X}
    (hx : x ∈ χ.source) (hi : x ∈ (M.E.chart i).source) : ∃ c : ℂ, ∀ l,
      DifferentiableAt ℝ (fun z => B.S l i (χ.symm z)) (χ x) ∧
        dbarC (fun z => B.S l i (χ.symm z)) (χ x) = c * B.S l i x := by
  have hi' : HolChart (M.E.chart i) := M.E.chart_hol i
  have han := trans_analyticAt hχ hi' hx hi
  refine ⟨conj (deriv (fun z => M.E.chart i (χ.symm z)) (χ x)) *
    (2 * Real.pi * I * a.1 (M.E.chart i) (M.E.chart i x)), fun l => ?_⟩
  have h1 : DifferentiableAt ℝ (fun w => B.S l i ((M.E.chart i).symm w)) (M.E.chart i (χ.symm (χ x))) := by
    rw [χ.left_inv hx]
    exact (B.rep l).1.1.differentiableAt i hi
  have h2 : (fun z => B.S l i (χ.symm z)) =ᶠ[𝓝 (χ x)]
      fun z => (fun w => B.S l i ((M.E.chart i).symm w)) (M.E.chart i (χ.symm z)) := by
    filter_upwards [ev_trans hx hi] with z hz
    simp only [hz.2]
  have h3 : DifferentiableAt ℝ (fun z => M.E.chart i (χ.symm z)) (χ x) :=
    han.differentiableAt.restrictScalars ℝ
  refine ⟨(DifferentiableAt.comp (g := fun w => B.S l i ((M.E.chart i).symm w)) (χ x) h1
    h3).congr_of_eventuallyEq h2, ?_⟩
  rw [dbarC_congr h2, dbarC_comp_hol (F := fun w => B.S l i ((M.E.chart i).symm w)) h1 han.differentiableAt,
    χ.left_inv hx, ← HolLine.dbar_of_mem _ hi, (B.rep l).1.2 i x hi]
  ring

end Evaluation

/-! ### `∂̄` preserves the ground spaces -/

variable {R : RefSurface} {A : ℝ}

theorem divisor_ne_zero {X : Type} {k : ℕ} (x : Fin k → X) (j : Fin k) : divisor x (x j) ≠ 0 := by
  rw [divisor, Finsupp.finset_sum_apply]
  have h1 := Finset.single_le_sum (f := fun l => (Finsupp.single (x l) 1 : X →₀ ℕ) (x j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  simp only [Finsupp.single_eq_same] at h1
  omega

/-- The case of distinct pins. -/
theorem bar_mem_distinct (M : MagLine R A) (W : FockRep M.Space F) {N k : ℕ} {a : closedForms R.X}
    {χ : Fin k → OpenPartialHomeomorph R.X ℂ} (hχ : ∀ j, HolChart (χ j)) {O : Set (Fin k → ℂ)} (hO : IsOpen O)
    (hOP : O ⊆ univ.pi fun j => (χ j).target) {s : (Fin k → ℂ) → F} (hs : ContDiffOn ℝ 1 s O)
    (hsg : ∀ ζ ∈ O, s ζ ∈ M.ground W a (divisor fun j => (χ j).symm (ζ j)) N) {ζ : Fin k → ℂ} (hζ : ζ ∈ O)
    (hinj : Function.Injective fun j => (χ j).symm (ζ j)) (v : Fin k → ℂ) :
    bar s ζ v ∈ M.ground W a (divisor fun j => (χ j).symm (ζ j)) N := by
  have hd : DifferentiableAt ℝ s ζ := (hs.contDiffAt (hO.mem_nhds hζ)).differentiableAt (by simp)
  have hnear : ∀ᶠ u in 𝓝 ζ, u ∈ O := hO.mem_nhds hζ
  have hfin : FiniteDimensional ℂ (M.Uvan a 0) := Ranks.finite_U (M := M) a
  obtain ⟨B⟩ := Ranks.exists_basis (M := M.toLineData) a 0
  -- linear conditions that do not depend on the pins
  have hlin : ∀ Λ : F →L[ℂ] F, (∀ u ∈ O, Λ (s u) = 0) → Λ (bar s ζ v) = 0 := by
    intro Λ hΛ
    have h1 := PinMotion.deriv_cond (Λ.restrictScalars ℝ) hd (hnear.mono fun u hu => hΛ u hu)
    rw [bar, map_add, map_smul, show Λ _ = 0 from h1 v, show Λ _ = 0 from h1 (I • v), smul_zero, add_zero]
  have hU : ∀ f ∈ (M.U a)ᗮ, W.a f (bar s ζ v) = 0 := fun f hf => hlin _ fun u hu =>
    (hsg u hu).2.1 f (Submodule.orthogonal_le (fun g hg => by
      obtain ⟨s, hs, -⟩ := (LineData.mem_Uvan_iff M.toLineData a _ g).1 hg
      exact (Solve.mem_U_iff M.toLineData a g).2 ⟨s, hs⟩) hf)
  refine ⟨?_, orth_of_eval B W hinj hU fun j => ?_, fun i x hx u₀ u₁ hu => ?_⟩
  · have hcs : CompleteSpace (W.sector N) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have h1 := hlin (1 - (W.sector N).starProjection) fun u hu => by
      rw [sub_apply, Submodule.starProjection_eq_self_iff.2 (hsg u hu).1]
      exact sub_self _
    rw [sub_apply, sub_eq_zero] at h1
    exact Submodule.starProjection_eq_self_iff.1 h1.symm
  · -- the pin `j`
    have hz : ζ j ∈ (χ j).target := hOP hζ j (mem_univ j)
    set x := (χ j).symm (ζ j) with hx
    have hxs : x ∈ (χ j).source := (χ j).map_target hz
    have hχx : χ j x = ζ j := (χ j).right_inv hz
    set i := M.E.idx x with hi
    have hxi : x ∈ (M.E.chart i).source := M.E.idx_mem x
    refine ⟨i, hxi, ?_⟩
    obtain ⟨c, hc⟩ := exists_factor B (hχ j) hxs hxi
    rw [hχx] at hc
    let σ : Fin B.n → ℂ → ℂ := fun l z => B.S l i ((χ j).symm z)
    have h1 : HasFDerivAt (fun u : Fin k → ℂ => ∑ l, σ l (u j) • W.a (B.e l) (s u))
        (∑ l, (σ l (ζ j) • ((W.a (B.e l)).restrictScalars ℝ).comp (fderiv ℝ s ζ) +
          ((fderiv ℝ (σ l) (ζ j)).comp (ContinuousLinearMap.proj j)).smulRight (W.a (B.e l) (s ζ)))) ζ := by
      refine HasFDerivAt.fun_sum fun l _ => ?_
      have h2 : HasFDerivAt (fun u : Fin k → ℂ => σ l (u j))
          ((fderiv ℝ (σ l) (ζ j)).comp (ContinuousLinearMap.proj j)) ζ :=
        HasFDerivAt.comp (g := σ l) ζ (hc l).1.hasFDerivAt
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℂ) j).hasFDerivAt
      have h3 : HasFDerivAt (fun u => W.a (B.e l) (s u))
          (((W.a (B.e l)).restrictScalars ℝ).comp (fderiv ℝ s ζ)) ζ :=
        ((W.a (B.e l)).restrictScalars ℝ).hasFDerivAt.comp ζ hd.hasFDerivAt
      exact h2.smul h3
    have h4 : HasFDerivAt (fun u : Fin k → ℂ => ∑ l, σ l (u j) • W.a (B.e l) (s u))
        (0 : (Fin k → ℂ) →L[ℝ] F) ζ := by
      refine (hasFDerivAt_const (0 : F) ζ).congr_of_eventuallyEq ?_
      have h5 : ∀ᶠ u in 𝓝 ζ, (χ j).symm (u j) ∈ (M.E.chart i).source := by
        have h6 : ContinuousAt (fun u : Fin k → ℂ => (χ j).symm (u j)) ζ :=
          ContinuousAt.comp (g := (χ j).symm) ((χ j).symm.continuousAt hz) (continuous_apply j).continuousAt
        exact h6.eventually ((M.E.chart i).open_source.mem_nhds hxi)
      filter_upwards [hnear, h5] with u hu hu'
      exact eval_zero B W (hsg u hu) (divisor_ne_zero (fun j => (χ j).symm (u j)) j) hu'
    have h7 : ∀ w : Fin k → ℂ, ∑ l, (σ l (ζ j) • W.a (B.e l) (fderiv ℝ s ζ w) +
        fderiv ℝ (σ l) (ζ j) (w j) • W.a (B.e l) (s ζ)) = 0 := fun w => by
      have h8 := congrArg (fun T : (Fin k → ℂ) →L[ℝ] F => T w) (h1.unique h4)
      simp only [ContinuousLinearMap.sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, zero_apply] at h8
      exact h8
    have h0 : ∑ l, σ l (ζ j) • W.a (B.e l) (s ζ) = 0 :=
      eval_zero B W (hsg ζ hζ) (divisor_ne_zero (fun j => (χ j).symm (ζ j)) j) hxi
    have h9 : ∑ l, σ l (ζ j) • W.a (B.e l) (bar s ζ v) +
        (2 * conj (v j) * c) • ∑ l, σ l (ζ j) • W.a (B.e l) (s ζ) = 0 := by
      have e1 := h7 v
      have e2 := congrArg (fun y : F => I • y) (h7 (I • v))
      simp only [smul_zero] at e2
      rw [← add_zero (0 : F)]
      nth_rewrite 2 [← e1]
      rw [← e2, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have e3 := bar_one (σ := σ l) (z := ζ j) (v j)
      rw [(hc l).2] at e3
      have e4 : (2 * conj (v j) * c) • σ l (ζ j) • W.a (B.e l) (s ζ) =
          (fderiv ℝ (σ l) (ζ j) (v j) + I * fderiv ℝ (σ l) (ζ j) (I * v j)) • W.a (B.e l) (s ζ) := by
        rw [e3, smul_smul]
        congr 1
        ring
      rw [e4, bar, map_add, map_smul, Pi.smul_apply, smul_eq_mul, add_smul, smul_add, smul_add, mul_smul,
        smul_comm I (σ l (ζ j))]
      abel
    rw [h0, smul_zero, add_zero] at h9
    exact h9
  · exact hlin (W.a u₁ ∘L W.a u₀) fun u hu' => (hsg u hu').2.2 i x hx u₀ u₁ hu

/-- Configurations of distinct points are dense. -/
theorem dense_distinct {X : Type} [TopologicalSpace X] [T2Space X] {k : ℕ} (χ : Fin k → OpenPartialHomeomorph X ℂ)
    {O : Set (Fin k → ℂ)} (hO : IsOpen O) (hOP : O ⊆ univ.pi fun j => (χ j).target) :
    Dense {ζ : O | Function.Injective fun j => (χ j).symm (ζ.1 j)} := by
  let E : Fin k × Fin k → Set O := fun p => {ζ | p.1 ≠ p.2 → (χ p.1).symm (ζ.1 p.1) ≠ (χ p.2).symm (ζ.1 p.2)}
  have hcont : ∀ j, Continuous fun ζ : O => (χ j).symm (ζ.1 j) := fun j =>
    continuous_iff_continuousAt.2 fun ζ => ContinuousAt.comp (g := (χ j).symm)
      ((χ j).symm.continuousAt (hOP ζ.2 j (mem_univ j)))
      ((continuous_apply j).comp continuous_subtype_val).continuousAt
  have h1 : ∀ p, IsOpen (E p) := by
    intro p
    by_cases hp : p.1 = p.2
    · have : E p = univ := eq_univ_of_forall fun ζ h => absurd hp h
      rw [this]; exact isOpen_univ
    · have : E p = {ζ | (χ p.1).symm (ζ.1 p.1) ≠ (χ p.2).symm (ζ.1 p.2)} := by
        ext ζ; exact ⟨fun h => h hp, fun h _ => h⟩
      rw [this]
      exact isOpen_ne_fun (hcont _) (hcont _)
  have h2 : ∀ p, Dense (E p) := by
    rintro ⟨i, j⟩ ζ
    by_cases hz : ζ ∈ E (i, j)
    · exact subset_closure hz
    have hij : i ≠ j := fun h => hz fun h' => absurd h h'
    have he : (χ i).symm (ζ.1 i) = (χ j).symm (ζ.1 j) := by
      by_contra h
      exact hz fun _ => h
    -- move the point `i` alone
    let γ : ℂ → Fin k → ℂ := fun t => Function.update ζ.1 i t
    have hγ : Continuous γ := continuous_const.update i continuous_id
    have hγ0 : γ (ζ.1 i) = ζ.1 := Function.update_eq_self i ζ.1
    have hγO : ∀ᶠ t in 𝓝 (ζ.1 i), γ t ∈ O := hγ.continuousAt.eventually (by rw [hγ0]; exact hO.mem_nhds ζ.2)
    rw [mem_closure_iff_nhds]
    intro N hN
    obtain ⟨N', hN', hsub⟩ := mem_nhds_subtype O ζ N |>.1 hN
    have hγN : ∀ᶠ t in 𝓝 (ζ.1 i), γ t ∈ N' := hγ.continuousAt.eventually (by rw [hγ0]; exact hN')
    have h3 : ∀ᶠ t in 𝓝[≠] (ζ.1 i), γ t ∈ O ∧ γ t ∈ N' := nhdsWithin_le_nhds (hγO.and hγN)
    obtain ⟨t, ⟨htO, htN⟩, hne⟩ := (h3.and self_mem_nhdsWithin).exists
    refine ⟨⟨γ t, htO⟩, hsub htN, fun _ h => hne ?_⟩
    have e1 : γ t i = t := Function.update_self i t ζ.1
    have e2 : γ t j = ζ.1 j := Function.update_of_ne hij.symm t ζ.1
    change (χ i).symm (γ t i) = (χ j).symm (γ t j) at h
    rw [e1, e2, ← he] at h
    have ht : t ∈ (χ i).target := by
      have := hOP htO i (mem_univ i)
      rwa [e1] at this
    exact (χ i).symm.injOn ht (hOP ζ.2 i (mem_univ i)) h
  have h3 : {ζ : O | Function.Injective fun j => (χ j).symm (ζ.1 j)} = ⋂ p, E p := by
    ext ζ
    simp only [mem_iInter, mem_setOf_eq, E, Prod.forall]
    exact ⟨fun h i j hij h' => hij (h h'), fun h i j h' => by_contra fun hij => h i j hij h'⟩
  rw [h3]
  have : ∀ t : Finset (Fin k × Fin k), IsOpen (⋂ p ∈ t, E p) ∧ Dense (⋂ p ∈ t, E p) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert p t _ ih =>
      rw [Finset.set_biInter_insert]
      exact ⟨(h1 p).inter ih.1, (h2 p).inter_of_isOpen_left ih.2 (h1 p)⟩
  have h4 := (this Finset.univ).2
  simpa using h4

/-- **`∂̄` in the pins preserves the ground spaces.** -/
theorem bar_mem (M : MagLine R A) (W : FockRep M.Space F) {N k : ℕ} {a : closedForms R.X}
    {χ : Fin k → OpenPartialHomeomorph R.X ℂ} (hχ : ∀ j, HolChart (χ j)) {Φ : (Fin k → ℂ) → F →L[ℂ] F}
    (_hP : IsOpen (univ.pi fun j => (χ j).target)) (hΦ : ContinuousOn Φ (univ.pi fun j => (χ j).target))
    (hmem : ∀ ζ ψ, ψ ∈ M.ground W a (divisor fun j => (χ j).symm (ζ j)) N ↔ Φ ζ ψ = ψ)
    {O : Set (Fin k → ℂ)} (hO : IsOpen O) (hOP : O ⊆ univ.pi fun j => (χ j).target) {s : (Fin k → ℂ) → F}
    (hs : ContDiffOn ℝ 1 s O) (hsΦ : ∀ ζ ∈ O, Φ ζ (s ζ) = s ζ) : ∀ ζ ∈ O, ∀ v, Φ ζ (bar s ζ v) = bar s ζ v := by
  intro ζ hζ v
  have hc1 : ContinuousOn (fun ζ => bar s ζ v) O := by
    have h1 := hs.continuousOn_fderiv_of_isOpen hO le_rfl
    exact (h1.clm_apply continuousOn_const).add (continuousOn_const.smul (h1.clm_apply continuousOn_const))
  have hc2 : ContinuousOn (fun ζ => Φ ζ (bar s ζ v)) O := (hΦ.mono hOP).clm_apply hc1
  have h2 := Continuous.ext_on (dense_distinct χ hO hOP) (continuousOn_iff_continuous_restrict.1 hc2)
    (continuousOn_iff_continuous_restrict.1 hc1) fun ζ' hζ' => by
      refine (hmem ζ'.1 _).1 (bar_mem_distinct M W hχ hO hOP hs (fun u hu => ?_) ζ'.2 hζ' v)
      exact (hmem u _).2 (hsΦ u hu)
  exact congrFun h2 ⟨ζ, hζ⟩

theorem degree_divisor {X : Type} {k : ℕ} (x : Fin k → X) : (divisor x).degree = k := by
  rw [divisor, map_sum]
  simp

end HoloFrame

variable {R : RefSurface} {A : ℝ}

open HoloFrame in
/-- **The holomorphic subbundle and its connection** (Proposition 6.1, part 3). -/
theorem holo_frame (KZ : KlevtsovZvonkine) (M : MagLine R A) (N k : ℕ) (hN : 2 * (R.g : ℤ) - 1 < N)
    (hQ : M.Filled N k) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F) (a : closedForms R.X) (χ : Fin k → OpenPartialHomeomorph R.X ℂ)
    (hχ : ∀ j, HolChart (χ j)) :
    let Φ : (Fin k → ℂ) → F →L[ℂ] F := fun ζ => M.basisPlot W N a χ (0, ζ)
    (∀ ζ₀ ∈ univ.pi fun j => (χ j).target, ∃ (O : Set (Fin k → ℂ)) (s : Fin (3 ^ R.g) → (Fin k → ℂ) → F),
      IsOpen O ∧ ζ₀ ∈ O ∧ (∀ i, DifferentiableOn ℂ (s i) O) ∧
      (∀ ζ ∈ O, LinearIndependent ℂ (fun i => s i ζ) ∧ ∀ i, Φ ζ (s i ζ) = s i ζ) ∧
      ∀ ζ ∈ O, ∀ ζ' ∈ O, divisor (fun j => (χ j).symm (ζ j)) = divisor (fun j => (χ j).symm (ζ' j)) →
        ∀ i, s i ζ = s i ζ') ∧
    ∀ O : Set (Fin k → ℂ), IsOpen O → O ⊆ univ.pi (fun j => (χ j).target) →
      ∀ s s' : (Fin k → ℂ) → F, ContDiffOn ℝ 1 s O → ContDiffOn ℝ 1 s' O →
        (∀ ζ ∈ O, Φ ζ (s ζ) = s ζ) → (∀ ζ ∈ O, Φ ζ (s' ζ) = s' ζ) → ∀ ζ ∈ O, ∀ v,
          fderiv ℝ (fun ζ => ⟪s ζ, s' ζ⟫_ℂ) ζ v =
            ⟪Φ ζ (fderiv ℝ s ζ v), s' ζ⟫_ℂ + ⟪s ζ, Φ ζ (fderiv ℝ s' ζ v)⟫_ℂ ∧
          Φ ζ (fderiv ℝ s ζ v + I • fderiv ℝ s ζ (I • v)) =
            fderiv ℝ s ζ v + I • fderiv ℝ s ζ (I • v) := by
  intro Φ
  obtain ⟨o⟩ := (inferInstance : Nonempty R.X)
  obtain ⟨r, hr⟩ := exists_poleWeight o
  obtain ⟨B⟩ := exists_pinBundle KZ M N k hN hQ W a o r hr
  have hsm : ContDiffOn ℝ ∞ Φ (univ.pi fun j => (χ j).target) :=
    (B.smooth hr χ hχ).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun ζ hζ => ⟨mem_univ _, hζ⟩
  have hopen : IsOpen (univ.pi fun j => (χ j).target) := isOpen_set_pi finite_univ fun j _ => (χ j).open_target
  have hΦ : ∀ ζ, Φ ζ = M.P W a (divisor fun j => (χ j).symm (ζ j)) N := fun ζ => by
    change M.P W (a + ∑ l, (0 : Fin R.g ⊕ Fin R.g → ℝ) l • R.basis.e l) _ N = _
    simp
  have hrank : ∀ ζ : Fin k → ℂ, Module.finrank ℂ (M.ground W a (divisor fun j => (χ j).symm (ζ j)) N) = 3 ^ R.g :=
    fun ζ => ground_rank KZ R A M N k hN hQ W a _ (degree_divisor _)
  have hproj : ∀ ζ, IsStarProjection (Φ ζ) := fun ζ => by rw [hΦ]; exact isStarProjection_starProjection
  have hmem : ∀ (ζ : Fin k → ℂ) (ψ : F), ψ ∈ M.ground W a (divisor fun j => (χ j).symm (ζ j)) N ↔ Φ ζ ψ = ψ := by
    intro ζ ψ
    have hf : FiniteDimensional ℂ (M.ground W a (divisor fun j => (χ j).symm (ζ j)) N) :=
      Module.finite_of_finrank_pos (by rw [hrank]; positivity)
    have hcl : (M.ground W a (divisor fun j => (χ j).symm (ζ j)) N).topologicalClosure = _ :=
      (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq
    rw [hΦ, LineData.P, Submodule.starProjection_eq_self_iff, hcl]
  have hstar : ∀ O : Set (Fin k → ℂ), IsOpen O → O ⊆ univ.pi (fun j => (χ j).target) →
      ∀ s : (Fin k → ℂ) → F, ContDiffOn ℝ 1 s O → (∀ ζ ∈ O, Φ ζ (s ζ) = s ζ) → ∀ ζ ∈ O, ∀ v,
        Φ ζ (bar s ζ v) = bar s ζ v := fun O hO hOP s hs hsΦ =>
    bar_mem M W hχ hopen hsm.continuousOn hmem hO hOP hs hsΦ
  refine ⟨fun ζ₀ hζ₀ => ?_, fun O hO hOP s s' hs hs' hsΦ hsΦ' ζ hζ v => ⟨?_, hstar O hO hOP s hs hsΦ ζ hζ v⟩⟩
  · obtain ⟨O, s, h1, h2, h3, h4, h5, h6⟩ := exists_frame (r := 3 ^ R.g) hopen hsm hproj (by positivity)
      (fun ζ => by
        have h7 : LinearMap.range (Φ ζ : F →ₗ[ℂ] F) =
            M.ground W a (divisor fun j => (χ j).symm (ζ j)) N := by
          ext ψ
          rw [hmem]
          exact ⟨by rintro ⟨φ, rfl⟩; exact congrArg (fun T : F →L[ℂ] F => T φ) (hproj ζ).isIdempotentElem,
            fun h => ⟨ψ, h⟩⟩
        rw [h7, hrank]) hstar hζ₀
    exact ⟨O, s, h1, h2, h4, h5, fun ζ _ ζ' _ h i => h6 ζ ζ' (by rw [hΦ, hΦ, h]) i⟩
  · have hd : DifferentiableAt ℝ s ζ := (hs.contDiffAt (hO.mem_nhds hζ)).differentiableAt (by simp)
    have hd' : DifferentiableAt ℝ s' ζ := (hs'.contDiffAt (hO.mem_nhds hζ)).differentiableAt (by simp)
    have hsym : ∀ x y, ⟪Φ ζ x, y⟫_ℂ = ⟪x, Φ ζ y⟫_ℂ := RangeProj.V_inner (hproj ζ)
    rw [(hd.hasFDerivAt.inner ℂ hd'.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
    rw [hsym, hsΦ' ζ hζ, ← hsym (s ζ), hsΦ ζ hζ, add_comm]

end LaughlinBerry
