-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Geometry
public import LaughlinBerry.Fock
public import LaughlinDefs
public import LaughlinSurface.PointLine
public import LaughlinSurface.Local

@[expose] public section

/-!
# The twisted line

For a closed one-form `a` the sections with `∂̄ s = 2πi a⁰¹ s` are the holomorphic sections of another
holomorphic line with the same curvature: on small discs `a = dψ`, and `exp (-2πi ψ) s` is holomorphic. The
transition functions change by locally constant phases. So all results on holomorphic lines hold at every
flux.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

/-! ### Primitives of closed forms, and phases -/

namespace Twist

set_option synthInstance.maxHeartbeats 200000 in
/-- The real one-form `w dz̄ + conj w dz`, as a linear map of `w`. -/
def formCLM : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  reCLM.smulRight ((2 : ℝ) • reCLM) + imCLM.smulRight ((2 : ℝ) • imCLM)

lemma formCLM_apply (w v : ℂ) : formCLM w v = 2 * (w.re * v.re + w.im * v.im) := by
  simp only [formCLM, _root_.add_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
    smul_eq_mul, reCLM_apply, imCLM_apply]
  ring

lemma dbarC_of_hasFDerivAt {ψ : ℂ → ℝ} {w z : ℂ} (h : HasFDerivAt ψ (formCLM w) z) :
    dbarC (fun ζ => (ψ ζ : ℂ)) z = w := by
  have h1 : HasFDerivAt (fun ζ => (ψ ζ : ℂ)) (ofRealCLM.comp (formCLM w)) z :=
    ofRealCLM.hasFDerivAt.comp z h
  simp only [dbarC, h1.fderiv, ContinuousLinearMap.comp_apply, formCLM_apply, ofRealCLM_apply]
  apply Complex.ext <;> simp

/-- **The Poincaré lemma on a disc**, for the form `c dz̄ + conj c dz`. -/
lemma exists_primitive_ball {c : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (_hr : 0 < r)
    (hc : ContDiffOn ℝ ∞ c (Metric.ball z₀ r)) (h0 : ∀ z ∈ Metric.ball z₀ r, (dC c z).im = 0) :
    ∃ ψ : ℂ → ℝ, ψ z₀ = 0 ∧ ContDiffOn ℝ ∞ ψ (Metric.ball z₀ r) ∧
      ∀ z ∈ Metric.ball z₀ r, HasFDerivAt ψ (formCLM (c z)) z := by
  have hd (z : ℂ) (hz : z ∈ Metric.ball z₀ r) : DifferentiableAt ℝ c z :=
    (hc.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hω (z : ℂ) (hz : z ∈ Metric.ball z₀ r) :
      HasFDerivAt (fun ζ => formCLM (c ζ)) (formCLM.comp (fderiv ℝ c z)) z :=
    formCLM.hasFDerivAt.comp z (hd z hz).hasFDerivAt
  have hdiff : DifferentiableOn ℝ (fun ζ => formCLM (c ζ)) (Metric.ball z₀ r) :=
    fun z hz => (hω z hz).differentiableAt.differentiableWithinAt
  obtain ⟨f, hf⟩ := (convex_ball z₀ r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball hdiff (by
      intro z hz u v
      have h1 := h0 z hz
      have h2 : (fderiv ℝ c z 1).im = (fderiv ℝ c z I).re := by
        simp only [dC, mul_im, sub_im, sub_re, I_re, I_im] at h1
        norm_num at h1
        linarith
      rw [(hω z hz).fderiv]
      simp only [ContinuousLinearMap.comp_apply, formCLM_apply]
      rw [real_lin (fderiv ℝ c z) u, real_lin (fderiv ℝ c z) v]
      simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
      linear_combination 2 * (u.re * v.im - u.im * v.re) * h2)
  have hψ (z : ℂ) (hz : z ∈ Metric.ball z₀ r) :
      HasFDerivAt (fun ζ => f ζ - f z₀) (formCLM (c z)) z := (hf z hz).sub_const _
  refine ⟨fun ζ => f ζ - f z₀, sub_self _, ?_, hψ⟩
  rw [contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball]
  refine ⟨fun z hz => (hψ z hz).differentiableAt.differentiableWithinAt, ?_⟩
  exact (formCLM.contDiff.comp_contDiffOn hc).congr fun z hz => (hψ z hz).fderiv

/-- The phase `exp (2πi t)`. -/
def e (t : ℝ) : ℂ := cexp ((2 * Real.pi * t : ℝ) * I)

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := norm_exp_ofReal_mul_I _

lemma e_ne (t : ℝ) : e t ≠ 0 := Complex.exp_ne_zero _

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_add (t u : ℝ) : e (t + u) = e t * e u := by
  rw [e, e, e, ← Complex.exp_add]
  push_cast
  ring_nf

lemma e_mul_neg (t : ℝ) : e t * e (-t) = 1 := by rw [← e_add, add_neg_cancel, e_zero]

lemma e_neg_mul (t : ℝ) : e (-t) * e t = 1 := by rw [← e_add, neg_add_cancel, e_zero]

lemma contDiff_e : ContDiff ℝ ∞ e := by
  unfold e
  exact ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp

lemma dbarC_e {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbarC (fun ζ => e (f ζ)) z = 2 * Real.pi * I * dbarC (fun ζ => (f ζ : ℂ)) z * e (f z) := by
  have h1 : HasFDerivAt (fun ζ => (f ζ : ℂ)) (ofRealCLM.comp (fderiv ℝ f z)) z :=
    ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt
  have h2 : HasFDerivAt (fun ζ => e (f ζ))
      (cexp ((2 * Real.pi * I) * (f z : ℂ)) • (2 * Real.pi * I : ℂ) • ofRealCLM.comp (fderiv ℝ f z))
      z := by
    refine (h1.const_mul (2 * Real.pi * I)).cexp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ζ => ?_)
    simp only [e]
    push_cast
    ring_nf
  have h3 : e (f z) = cexp ((2 * Real.pi * I) * (f z : ℂ)) := by
    simp only [e]
    push_cast
    ring_nf
  simp only [dbarC, h1.fderiv, h2.fderiv, h3, smul_apply, smul_eq_mul]
  ring

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

omit [ChartedSpace ℂ X] in
/-- A function is continuous at a point if it is so in a chart. -/
lemma continuousAt_of_chart {Y : Type*} [TopologicalSpace Y] {F : X → Y}
    {χ : OpenPartialHomeomorph X ℂ} {x : X} (hx : x ∈ χ.source)
    (h : ContinuousAt (fun z => F (χ.symm z)) (χ x)) : ContinuousAt F x := by
  have h1 : ContinuousAt (fun y => F (χ.symm (χ y))) x :=
    ContinuousAt.comp (g := fun z => F (χ.symm z)) (f := χ) h (χ.continuousAt hx)
  refine h1.congr ?_
  filter_upwards [χ.eventually_left_inverse hx] with y hy
  rw [hy]

/-- The function `ψ` is a primitive of the closed form `a` on the set `V`. -/
def IsPrim (a : closedForms X) (V : Set X) (ψ : X → ℝ) : Prop :=
  ∀ χ, HolChart χ → ∀ x ∈ V, x ∈ χ.source → ContDiffAt ℝ ∞ (fun z => ψ (χ.symm z)) (χ x) ∧
    dbarC (fun z => (ψ (χ.symm z) : ℂ)) (χ x) = a.1 χ (χ x)

lemma IsPrim.continuousAt [IsManifold 𝓘(ℂ) ω X] {a : closedForms X} {V : Set X} {ψ : X → ℝ}
    (h : IsPrim a V ψ) {x : X} (hx : x ∈ V) : ContinuousAt ψ x :=
  continuousAt_of_chart (mem_chart_source ℂ x)
    (h _ (holChart_chartAt x) x hx (mem_chart_source ℂ x)).1.continuousAt

/-- Every point has a neighbourhood with a primitive. -/
lemma exists_isPrim [IsManifold 𝓘(ℂ) ω X] (a : closedForms X) (x : X) :
    ∃ (V : Set X) (ψ : X → ℝ), IsOpen V ∧ x ∈ V ∧ IsPrim a V ψ := by
  set χ₀ := chartAt ℂ x with hχ₀
  have h₀ : HolChart χ₀ := holChart_chartAt x
  have hx : x ∈ χ₀.source := mem_chart_source ℂ x
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 χ₀.open_target _ (χ₀.map_source hx)
  obtain ⟨ψ, -, hs, hd⟩ := exists_primitive_ball hr ((a.2.1 χ₀ h₀).mono hb)
    fun z hz => a.2.2.2 χ₀ h₀ z (hb hz)
  refine ⟨χ₀.source ∩ χ₀ ⁻¹' Metric.ball (χ₀ x) r, fun y => ψ (χ₀ y),
    χ₀.isOpen_inter_preimage Metric.isOpen_ball, ⟨hx, Metric.mem_ball_self hr⟩, ?_⟩
  rintro χ hχ y ⟨hy, hyb⟩ hy'
  have han := trans_analyticAt hχ h₀ hy' hy
  have hyb' : χ₀ (χ.symm (χ y)) ∈ Metric.ball (χ₀ x) r := by rw [χ.left_inv hy']; exact hyb
  have hc : ContDiffAt ℝ ∞ ψ (χ₀ (χ.symm (χ y))) :=
    hs.contDiffAt (Metric.isOpen_ball.mem_nhds hyb')
  refine ⟨ContDiffAt.comp (g := ψ) (f := fun z => χ₀ (χ.symm z)) (χ y) hc
    ((han.contDiffAt (n := ∞)).restrict_scalars ℝ), ?_⟩
  have h1 : DifferentiableAt ℝ (fun ζ => (ψ ζ : ℂ)) (χ₀ (χ.symm (χ y))) :=
    ofRealCLM.differentiableAt.comp _ (hc.differentiableAt (by simp))
  rw [dbarC_comp_hol (F := fun ζ => (ψ ζ : ℂ)) (φ := fun z => χ₀ (χ.symm z)) h1
    han.differentiableAt, dbarC_of_hasFDerivAt (hd _ hyb'), χ.left_inv hy',
    a.2.2.1 χ χ₀ hχ h₀ y ⟨hy', hy⟩, mul_comm]

/-- Finitely many open sets that cover the surface, each with a primitive of `a`. -/
structure Cover (a : closedForms X) where
  n : ℕ
  V : ℕ → Set X
  ψ : ℕ → X → ℝ
  isOpen : ∀ k, IsOpen (V k)
  prim : ∀ k, IsPrim a (V k) (ψ k)
  cover : ∀ x, ∃ k, x ∈ V k ∧ k < n

lemma exists_cover [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] (a : closedForms X) :
    Nonempty (Cover a) := by
  classical
  choose V ψ hV hx hψ using exists_isPrim a
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover V fun x _ => (hV x).mem_nhds (hx x)
  refine ⟨⟨t.card, fun k => if h : k < t.card then V (t.equivFin.symm ⟨k, h⟩) else ∅,
    fun k => if h : k < t.card then ψ (t.equivFin.symm ⟨k, h⟩) else 0, fun k => ?_, fun k => ?_,
    fun x => ?_⟩⟩
  · split_ifs
    · exact hV _
    · exact isOpen_empty
  · split_ifs
    · exact hψ _
    · exact fun χ _ x hx => absurd hx (notMem_empty x)
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    refine ⟨t.equivFin ⟨y, hy⟩, ?_, (t.equivFin ⟨y, hy⟩).2⟩
    simp only [Fin.is_lt, dite_true, Fin.eta, Equiv.symm_apply_apply]
    exact hxy

namespace Cover

variable {a : closedForms X} (C : Cover a)

open Classical in
/-- The first set of the cover that contains the point. -/
def κ (x : X) : ℕ := Nat.find (C.cover x)

open Classical in
lemma κ_mem (x : X) : x ∈ C.V (C.κ x) := (Nat.find_spec (C.cover x)).1

open Classical in
lemma κ_lt (x : X) : C.κ x < C.n := (Nat.find_spec (C.cover x)).2

lemma meas_mem [MeasurableSpace X] [BorelSpace X] (k : ℕ) :
    MeasurableSet {x | x ∈ C.V k ∧ k < C.n} :=
  (C.isOpen k).measurableSet.inter (MeasurableSet.const _)

lemma κ_meas [MeasurableSpace X] [BorelSpace X] : Measurable C.κ := by
  classical
  exact measurable_find C.cover C.meas_mem

lemma ψ_meas [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ) ω X] :
    Measurable fun x => C.ψ (C.κ x) x := by
  classical
  have h1 (k : ℕ) : Measurable ((C.V k).piecewise (C.ψ k) 0) :=
    ContinuousOn.measurable_piecewise
      (fun x hx => ((C.prim k).continuousAt hx).continuousWithinAt) continuousOn_const
      (C.isOpen k).measurableSet
  have h2 := (measurable_from_prod_countable_right (f := fun p : ℕ × X =>
    (C.V p.1).piecewise (C.ψ p.1) 0 p.2) h1).comp (C.κ_meas.prodMk measurable_id)
  have h3 : (fun x => C.ψ (C.κ x) x) = (fun p : ℕ × X =>
      (C.V p.1).piecewise (C.ψ p.1) 0 p.2) ∘ fun x => (C.κ x, id x) :=
    funext fun x => (piecewise_eq_of_mem _ _ _ (C.κ_mem x)).symm
  rw [h3]
  exact h2

/-- The phase of a primitive, in a holomorphic chart. -/
lemma phase {k : ℕ} {x : X} (hx : x ∈ C.V k) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ)
    (hx' : x ∈ χ.source) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun z => e (t * C.ψ k (χ.symm z))) (χ x) ∧
      dbarC (fun z => e (t * C.ψ k (χ.symm z))) (χ x) =
        t * (2 * Real.pi * I * a.1 χ (χ x)) * e (t * C.ψ k x) := by
  obtain ⟨h1, h2⟩ := C.prim k χ hχ x hx hx'
  have h3 : ContDiffAt ℝ ∞ (fun z => t * C.ψ k (χ.symm z)) (χ x) := contDiffAt_const.mul h1
  refine ⟨contDiff_e.contDiffAt.comp _ h3, ?_⟩
  have h4 : dbarC (fun z => ((t * C.ψ k (χ.symm z) : ℝ) : ℂ)) (χ x) = t * a.1 χ (χ x) := by
    have h5 := dbarC_mul (F := fun _ => (t : ℂ)) (G := fun z => (C.ψ k (χ.symm z) : ℂ)) (z := χ x)
      (differentiableAt_const _)
      (ofRealCLM.differentiableAt.comp _ (h1.differentiableAt (by simp)))
    rw [dbarC_const, zero_mul, zero_add, h2] at h5
    rw [← h5]
    simp only [ofReal_mul]
  rw [dbarC_e (h3.differentiableAt (by simp)), h4, χ.left_inv hx']
  ring

/-- The quotient of the phases of two primitives is holomorphic. -/
lemma phase_hol {k l : ℕ} {x : X} (hk : x ∈ C.V k) (hl : x ∈ C.V l)
    {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) (hx' : x ∈ χ.source) :
    DifferentiableAt ℂ (fun z => e (C.ψ l (χ.symm z) - C.ψ k (χ.symm z))) (χ x) := by
  obtain ⟨h1, h2⟩ := C.phase hl hχ hx' 1
  obtain ⟨h3, h4⟩ := C.phase hk hχ hx' (-1)
  have h5 : (fun z => e (C.ψ l (χ.symm z) - C.ψ k (χ.symm z))) =
      fun z => e (1 * C.ψ l (χ.symm z)) * e (-1 * C.ψ k (χ.symm z)) := by
    funext z
    rw [← e_add]
    ring_nf
  rw [h5]
  refine hol_of_dbarC ((h1.mul h3).differentiableAt (by simp)) ?_
  rw [dbarC_mul (F := fun z => e (1 * C.ψ l (χ.symm z)))
    (G := fun z => e (-1 * C.ψ k (χ.symm z))) (h1.differentiableAt (by simp))
    (h3.differentiableAt (by simp)), h2, h4, χ.left_inv hx']
  push_cast
  ring

end Cover

end Twist

namespace LineData

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] (M : LineData X)

/-- `∂̄ s - 2πi a⁰¹ s`, in components. -/
def dbarAt (a : closedForms X) (s : M.E.ι → X → ℂ) (i : M.E.ι) (x : X) : ℂ :=
  M.E.dbar s i x - 2 * Real.pi * I * a.1 (M.E.chart i) (M.E.chart i x) * s i x

/-- The component of a line-valued `(0,1)`-form in the measurable unit frame and the unit form `dz̄ / |dz̄|`
of the metric `h`. -/
def flatForm (h : SurfMetric X) (f : M.E.ι → X → ℂ) (x : X) : ℂ :=
  (√(M.w.w (M.j x) x * (2 / h.dens (M.E.chart (M.j x)) (M.E.chart (M.j x) x))) : ℂ) * f (M.j x) x

/-- The line `M'` is the line `M` with the connection `∇ - 2πi a`. The map `T` changes the frames, and `φ`
is the phase between the measurable unit frames. -/
structure Twist (a : closedForms X) where
  M' : LineData X
  ν_eq : M'.ν = M.ν
  φ : X → ℂ
  φ_meas : Measurable φ
  φ_norm : ∀ x, ‖φ x‖ = 1
  T : (M.E.ι → X → ℂ) → (M'.E.ι → X → ℂ)
  sec : ∀ s, M.E.IsSection s → M'.E.IsSection (T s)
  surj : ∀ s', M'.E.IsSection s' → ∃ s, M.E.IsSection s ∧ T s = s'
  flat_T : ∀ s, M.E.IsSection s → ∀ x, M'.flat (T s) x = φ x * M.flat s x
  dbar_T : ∀ s, M.E.IsSection s → ∀ h x,
    M'.flatForm h (M'.E.dbar (T s)) x = φ x * M.flatForm h (M.dbarAt a s) x
  hol : ∀ s, M.E.IsSection s → (M'.E.IsHol (T s) ↔ M.IsTwisted a s)
  van : ∀ s, M.E.IsSection s → ∀ p m, M'.VanishTo (T s) p m ↔ M.VanishTo s p m
  curv : ∀ h A B, M.w.CurvIn h A B → M'.w.CurvIn h A B
  deg : ∀ h μ, M'.degree h μ = M.degree h μ

end LineData

namespace Twist

/-! ### Independence of the trivialization -/

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The transition functions are continuous. -/
lemma g_continuousAt (E : HolLine X) {i j : E.ι} {x : X} (hi : x ∈ (E.chart i).source)
    (hj : x ∈ (E.chart j).source) : ContinuousAt (E.g i j) x :=
  continuousAt_of_chart hi (PointLine.g_analyticAt E (E.chart_hol i) hi hi hj).continuousAt

/-- Two holomorphic coordinates that vanish at a point are comparable. -/
lemma coord_isBigO {χ χ' : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) (hχ' : HolChart χ') {p : X}
    (hp : p ∈ χ.source) (hp' : p ∈ χ'.source) :
    (fun x => χ' x - χ' p) =O[𝓝 p] fun x => χ x - χ p := by
  have h1 := (trans_analyticAt hχ hχ' hp hp').differentiableAt.isBigO_sub.comp_tendsto
    (χ.continuousAt hp).tendsto
  refine h1.congr' ?_ (Filter.EventuallyEq.refl _ _)
  filter_upwards [χ.eventually_left_inverse hp] with x hx
  simp only [Function.comp_apply, hx, χ.left_inv hp]

lemma vanish_mono {E : HolLine X} {s : E.ι → X → ℂ} (hs : E.IsSection s) {i j : E.ι} {p : X}
    {m : ℕ} (hi : p ∈ (E.chart i).source) (hj : p ∈ (E.chart j).source)
    (h : s i =O[𝓝 p] fun x => (E.chart i x - E.chart i p) ^ m) :
    s j =O[𝓝 p] fun x => (E.chart j x - E.chart j p) ^ m := by
  have h1 : E.g j i =O[𝓝 p] fun _ => (1 : ℂ) := (g_continuousAt E hj hi).tendsto.isBigO_one ℂ
  have h2 := h1.mul (h.trans ((coord_isBigO (E.chart_hol j) (E.chart_hol i) hj hi).pow m))
  refine h2.congr' ?_ (Filter.Eventually.of_forall fun x => one_mul _)
  filter_upwards [(E.chart i).open_source.mem_nhds hi, (E.chart j).open_source.mem_nhds hj]
    with x hx hx'
  exact (hs.change j i x ⟨hx', hx⟩).symm

/-- The quotient of the curvature density by the density of a metric does not depend on the
trivialization. -/
lemma curv_div_dens {E : HolLine X} (w : E.HermWeight) (h : SurfMetric X) {i j : E.ι} {x : X}
    (hi : x ∈ (E.chart i).source) (hj : x ∈ (E.chart j).source) :
    w.curv i (E.chart i x) / h.dens (E.chart i) (E.chart i x) =
      w.curv j (E.chart j x) / h.dens (E.chart j) (E.chart j x) := by
  have hz := (E.chart i).map_source hi
  have hj' : (E.chart i).symm (E.chart i x) ∈ (E.chart j).source := by
    rw [(E.chart i).left_inv hi]; exact hj
  have hi' : (E.chart i).symm (E.chart i x) ∈ (E.chart i).source := by
    rw [(E.chart i).left_inv hi]; exact hi
  have h1 := HolLine.curv_chart w (E.chart_hol i) hz hj'
  rw [HolLine.laplacian_log_w w (E.chart_hol i) hz hi' hj', (E.chart i).left_inv hi] at h1
  have h2 := h.change _ _ (E.chart_hol i) (E.chart_hol j) x ⟨hi, hj⟩
  have h3 := norm_ne_zero_iff.2 (deriv_trans_ne h (E.chart_hol i) (E.chart_hol j) hi hj)
  have h4 : w.curv i (E.chart i x) = w.curv j (E.chart j x) *
      ‖deriv (fun ζ => E.chart j ((E.chart i).symm ζ)) (E.chart i x)‖ ^ 2 := h1.symm
  rw [h4, h2, mul_div_mul_right _ _ (pow_ne_zero 2 h3)]

/-! ### The line with the new frames -/

variable (E : HolLine X) {a : closedForms X} (C : Cover a)

/-- The restricted chart. -/
def chart (p : E.ι × ℕ) : OpenPartialHomeomorph X ℂ := (E.chart p.1).restr (C.V p.2)

variable {E C} in
lemma mem_chart {p : E.ι × ℕ} {x : X} :
    x ∈ (chart E C p).source ↔ x ∈ (E.chart p.1).source ∧ x ∈ C.V p.2 := by
  rw [chart, OpenPartialHomeomorph.restr_source' _ _ (C.isOpen _)]
  rfl

lemma chart_hol (p : E.ι × ℕ) : HolChart (chart E C p) :=
  PointLine.holChart_restr (E.chart_hol p.1) (C.isOpen p.2)

/-- Smoothness in the restricted chart, point by point. -/
lemma contDiffOn_chart {p : E.ι × ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F}
    (h : ∀ x ∈ (E.chart p.1).source, x ∈ C.V p.2 → ContDiffAt ℝ ∞ f (E.chart p.1 x)) :
    ContDiffOn ℝ ∞ f (chart E C p).target := by
  intro z hz
  obtain ⟨h1, h2⟩ := mem_chart.1 ((chart E C p).map_target hz)
  have h3 := h _ h1 h2
  have h4 : E.chart p.1 ((chart E C p).symm z) = z := (chart E C p).right_inv hz
  rw [h4] at h3
  exact h3.contDiffWithinAt

/-- The line `𝓛` with the frames `exp (2πi ψ) e i` over the sets of the cover. -/
def line : HolLine X where
  ι := E.ι × ℕ
  chart := chart E C
  chart_hol := chart_hol E C
  cover x := ⟨(E.idx x, C.κ x), mem_chart.2 ⟨E.idx_mem x, C.κ_mem x⟩⟩
  g p q x := E.g p.1 q.1 x * e (C.ψ q.2 x - C.ψ p.2 x)
  g_ne p q x hx := mul_ne_zero
    (E.g_ne _ _ x ⟨(mem_chart.1 hx.1).1, (mem_chart.1 hx.2).1⟩) (e_ne _)
  g_hol p q z hz := by
    have hz' : z ∈ (chart E C p).target ∧ (chart E C p).symm z ∈ (chart E C q).source := by
      simpa using hz
    obtain ⟨h1, h2⟩ := mem_chart.1 ((chart E C p).map_target hz'.1)
    obtain ⟨h3, h4⟩ := mem_chart.1 hz'.2
    have h5 := ((PointLine.g_analyticAt E (E.chart_hol p.1) h1 h1 h3).differentiableAt).mul
      (C.phase_hol h2 h4 (E.chart_hol p.1) h1)
    have h6 : E.chart p.1 ((chart E C p).symm z) = z := (chart E C p).right_inv hz'.1
    rw [h6] at h5
    exact h5.differentiableWithinAt
  cocycle p q r x hx := by
    rw [← E.cocycle p.1 q.1 r.1 x ⟨⟨(mem_chart.1 hx.1.1).1, (mem_chart.1 hx.1.2).1⟩,
      (mem_chart.1 hx.2).1⟩, mul_mul_mul_comm, ← e_add]
    congr 2
    ring

open Classical in
/-- The components of a section in the new frames. -/
def tw (s : E.ι → X → ℂ) (p : E.ι × ℕ) (x : X) : ℂ :=
  if x ∈ C.V p.2 then e (-1 * C.ψ p.2 x) * s p.1 x else 0

open Classical in
/-- The components of a section of the new line in the old frames. -/
def untw (s : E.ι × ℕ → X → ℂ) (i : E.ι) (x : X) : ℂ :=
  if x ∈ (E.chart i).source then e (1 * C.ψ (C.κ x) x) * s (i, C.κ x) x else 0

variable {E}

lemma tw_of_mem (s : E.ι → X → ℂ) {p : E.ι × ℕ} {x : X} (hx : x ∈ C.V p.2) :
    tw E C s p x = e (-1 * C.ψ p.2 x) * s p.1 x := ite_eq_left hx

lemma tw_of_notMem (s : E.ι → X → ℂ) {p : E.ι × ℕ} {x : X} (hx : x ∉ C.V p.2) :
    tw E C s p x = 0 := ite_eq_right hx

lemma tw_ev (s : E.ι → X → ℂ) {i : E.ι} {k : ℕ} {x : X} (hx : x ∈ (E.chart i).source)
    (hk : x ∈ C.V k) : (fun z => tw E C s (i, k) ((E.chart i).symm z)) =ᶠ[𝓝 (E.chart i x)]
      fun z => e (-1 * C.ψ k ((E.chart i).symm z)) * s i ((E.chart i).symm z) := by
  have h1 : ContinuousAt (E.chart i).symm (E.chart i x) :=
    (E.chart i).symm.continuousAt ((E.chart i).map_source hx)
  have h2 : C.V k ∈ 𝓝 ((E.chart i).symm (E.chart i x)) := by
    rw [(E.chart i).left_inv hx]; exact (C.isOpen k).mem_nhds hk
  filter_upwards [h1.preimage_mem_nhds h2] with z hz
  exact tw_of_mem C s hz

lemma tw_isSection {s : E.ι → X → ℂ} (hs : E.IsSection s) : (line E C).IsSection (tw E C s) where
  smooth p := contDiffOn_chart E C (p := p) fun x hx hk =>
    ((C.phase hk (E.chart_hol p.1) hx (-1)).1.mul (hs.contDiffAt p.1 hx)).congr_of_eventuallyEq
      (tw_ev C s hx hk)
  change p q x hx := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := And.intro (mem_chart.1 hx.1) (mem_chart.1 hx.2)
    rw [tw_of_mem C s h2, tw_of_mem C s h4, hs.change p.1 q.1 x ⟨h1, h3⟩]
    change _ = E.g p.1 q.1 x * e (C.ψ q.2 x - C.ψ p.2 x) * _
    have h5 : e (-1 * C.ψ p.2 x) = e (C.ψ q.2 x - C.ψ p.2 x) * e (-1 * C.ψ q.2 x) := by
      rw [← e_add]; congr 1; ring
    rw [h5]; ring
  zero p x hx := by
    by_cases hk : x ∈ C.V p.2
    · have h1 : x ∉ (E.chart p.1).source := fun h => hx (mem_chart.2 ⟨h, hk⟩)
      rw [tw_of_mem C s hk, hs.zero _ x h1, mul_zero]
    · exact tw_of_notMem C s hk

lemma untw_eq {s : E.ι × ℕ → X → ℂ} (hs : (line E C).IsSection s) {i : E.ι} {k : ℕ} {x : X}
    (hx : x ∈ (E.chart i).source) (hk : x ∈ C.V k) :
    untw E C s i x = e (1 * C.ψ k x) * s (i, k) x := by
  have h1 := hs.change (i, C.κ x) (i, k) x ⟨mem_chart.2 ⟨hx, C.κ_mem x⟩, mem_chart.2 ⟨hx, hk⟩⟩
  have h2 : (line E C).g (i, C.κ x) (i, k) x = e (C.ψ k x - C.ψ (C.κ x) x) := by
    change E.g i i x * _ = _
    rw [PointLine.g_self E hx, one_mul]
  rw [untw, ite_eq_left hx, h1, h2, ← mul_assoc, ← e_add]
  congr 2
  ring

lemma untw_isSection {s : E.ι × ℕ → X → ℂ} (hs : (line E C).IsSection s) :
    E.IsSection (untw E C s) where
  smooth i z hz := by
    refine ContDiffAt.contDiffWithinAt ?_
    set x := (E.chart i).symm z with hxdef
    have hx : x ∈ (E.chart i).source := (E.chart i).map_target hz
    have hzx : z = E.chart i x := ((E.chart i).right_inv hz).symm
    have hk := C.κ_mem x
    have h1 : ContDiffAt ℝ ∞ (fun z => s (i, C.κ x) ((E.chart i).symm z)) (E.chart i x) :=
      hs.contDiffAt (i, C.κ x) (mem_chart.2 ⟨hx, hk⟩)
    rw [hzx]
    refine ((C.phase hk (E.chart_hol i) hx 1).1.mul h1).congr_of_eventuallyEq ?_
    have h2 : (chart E C (i, C.κ x)).source ∈ 𝓝 ((E.chart i).symm (E.chart i x)) := by
      rw [(E.chart i).left_inv hx]
      exact (chart E C _).open_source.mem_nhds (mem_chart.2 ⟨hx, hk⟩)
    filter_upwards [((E.chart i).symm.continuousAt ((E.chart i).map_source hx)).preimage_mem_nhds h2]
      with ζ hζ
    exact untw_eq C hs (mem_chart.1 hζ).1 (mem_chart.1 hζ).2
  change i j x hx := by
    have hk := C.κ_mem x
    have h1 := hs.change (i, C.κ x) (j, C.κ x) x
      ⟨mem_chart.2 ⟨hx.1, hk⟩, mem_chart.2 ⟨hx.2, hk⟩⟩
    have h2 : (line E C).g (i, C.κ x) (j, C.κ x) x = E.g i j x := by
      change E.g i j x * e (C.ψ (C.κ x) x - C.ψ (C.κ x) x) = _
      rw [sub_self, e_zero, mul_one]
    rw [untw_eq C hs hx.1 hk, untw_eq C hs hx.2 hk, h1, h2]
    ring
  zero i x hx := ite_eq_right hx

lemma tw_untw {s : E.ι × ℕ → X → ℂ} (hs : (line E C).IsSection s) :
    tw E C (untw E C s) = s := by
  funext p x
  by_cases hx : x ∈ (chart E C p).source
  · obtain ⟨h1, h2⟩ := mem_chart.1 hx
    rw [tw_of_mem C _ h2, untw_eq C hs h1 h2, ← mul_assoc, ← e_add]
    have h3 : -1 * C.ψ p.2 x + 1 * C.ψ p.2 x = 0 := by ring
    rw [h3, e_zero, one_mul]
  · rw [(tw_isSection C (untw_isSection C hs)).zero p x hx, hs.zero p x hx]

variable (w : E.HermWeight)

/-- The metric does not change. -/
def weight : (line E C).HermWeight where
  w p x := w.w p.1 x
  pos p x hx := w.pos p.1 x (mem_chart.1 hx).1
  smooth p := contDiffOn_chart E C (p := p) fun x hx _ =>
    (w.smooth p.1).contDiffAt ((E.chart p.1).open_target.mem_nhds ((E.chart p.1).map_source hx))
  change p q x hx := by
    change w.w q.1 x = w.w p.1 x * ‖E.g p.1 q.1 x * e (C.ψ q.2 x - C.ψ p.2 x)‖ ^ 2
    rw [norm_mul, norm_e, mul_one]
    exact w.change _ _ x ⟨(mem_chart.1 hx.1).1, (mem_chart.1 hx.2).1⟩

lemma dens_chart (h : SurfMetric X) {p : E.ι × ℕ} {x : X} (hx : x ∈ (chart E C p).source) :
    h.dens (chart E C p) (E.chart p.1 x) = h.dens (E.chart p.1) (E.chart p.1 x) :=
  PointLine.Disc.dens_restr h (E.chart_hol p.1) (C.isOpen p.2) ((chart E C p).map_source hx)

variable [MeasurableSpace X] (M : LineData X)

/-- The order of vanishing does not depend on the trivialization. -/
lemma vanishTo_iff {s : M.E.ι → X → ℂ} (hs : M.E.IsSection s) {i : M.E.ι} {p : X} {m : ℕ}
    (hi : p ∈ (M.E.chart i).source) :
    M.VanishTo s p m ↔ s i =O[𝓝 p] fun x => (M.E.chart i x - M.E.chart i p) ^ m :=
  ⟨vanish_mono hs (M.E.idx_mem p) hi, vanish_mono hs hi (M.E.idx_mem p)⟩

/-- `∂̄` of the new components. -/
lemma dbar_tw (C : Cover a) {s : M.E.ι → X → ℂ} (hs : M.E.IsSection s) {p : M.E.ι × ℕ} {x : X}
    (hx : x ∈ (chart M.E C p).source) :
    (line M.E C).dbar (tw M.E C s) p x = e (-1 * C.ψ p.2 x) * M.dbarAt a s p.1 x := by
  obtain ⟨h1, h2⟩ := mem_chart.1 hx
  obtain ⟨h3, h4⟩ := C.phase h2 (M.E.chart_hol p.1) h1 (-1)
  have h5 : (line M.E C).dbar (tw M.E C s) p x =
      dbarC (fun z => tw M.E C s p ((M.E.chart p.1).symm z)) (M.E.chart p.1 x) :=
    HolLine.dbar_of_mem (E := line M.E C) _ hx
  rw [h5, dbarC_congr (tw_ev C s h1 h2), dbarC_mul
    (F := fun z => e (-1 * C.ψ p.2 ((M.E.chart p.1).symm z)))
    (G := fun z => s p.1 ((M.E.chart p.1).symm z)) (h3.differentiableAt (by simp))
    (hs.differentiableAt p.1 h1), h4, LineData.dbarAt, HolLine.dbar_of_mem s h1, (M.E.chart p.1).left_inv h1]
  push_cast
  ring

variable [BorelSpace X]

lemma j_meas (C : Cover a) (p : M.E.ι × ℕ) :
    MeasurableSet ((fun x => (M.j x, C.κ x)) ⁻¹' {p}) := by
  have h1 : (fun x => (M.j x, C.κ x)) ⁻¹' {p} = M.j ⁻¹' {p.1} ∩ C.κ ⁻¹' {p.2} := by
    ext x
    simp [Prod.ext_iff]
  rw [h1]
  exact (M.j_meas p.1).inter (C.κ_meas (measurableSet_singleton _))

/-- The twisted line with its measurable frame. -/
def data (C : Cover a) : LineData X where
  E := line M.E C
  w := weight C M.w
  ν := M.ν
  j x := (M.j x, C.κ x)
  j_mem x := mem_chart.2 ⟨M.j_mem x, C.κ_mem x⟩
  j_meas := j_meas M C
  j_fin := by
    refine (M.j_fin.prod (finite_Iio C.n)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨mem_range_self x, C.κ_lt x⟩

/-- The twisted line for a given cover. -/
def twist [IsManifold 𝓘(ℂ) ω X] (C : Cover a) : M.Twist a where
  M' := data M C
  ν_eq := rfl
  φ x := e (-1 * C.ψ (C.κ x) x)
  φ_meas := contDiff_e.continuous.measurable.comp (C.ψ_meas.const_mul (-1))
  φ_norm x := norm_e _
  T := tw M.E C
  sec s hs := tw_isSection C hs
  surj s' hs' := ⟨untw M.E C s', untw_isSection C hs', tw_untw C hs'⟩
  flat_T s hs x := by
    change (√(M.w.w (M.j x) x) : ℂ) * tw M.E C s (M.j x, C.κ x) x = _
    rw [tw_of_mem C s (C.κ_mem x), LineData.flat]
    ring
  dbar_T s hs h x := by
    have hx : x ∈ (chart M.E C (M.j x, C.κ x)).source := mem_chart.2 ⟨M.j_mem x, C.κ_mem x⟩
    change (√(M.w.w (M.j x) x * (2 / h.dens (chart M.E C (M.j x, C.κ x))
      (M.E.chart (M.j x) x))) : ℂ) * (line M.E C).dbar (tw M.E C s) (M.j x, C.κ x) x = _
    rw [dbar_tw M C hs hx, dens_chart C h hx, LineData.flatForm]
    ring
  hol s hs := by
    constructor
    · rintro ⟨-, h1⟩
      refine ⟨hs, fun i x hx => ?_⟩
      have h2 := dbar_tw M C hs (p := (i, C.κ x)) (mem_chart.2 ⟨hx, C.κ_mem x⟩)
      have h3 : (line M.E C).dbar (tw M.E C s) (i, C.κ x) x = 0 := congrFun (congrFun h1 _) x
      rw [h3] at h2
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2.symm).resolve_left (e_ne _))
    · rintro ⟨-, h1⟩
      refine ⟨tw_isSection C hs, ?_⟩
      funext p x
      by_cases hx : x ∈ (chart M.E C p).source
      · refine (dbar_tw M C hs hx).trans ?_
        rw [LineData.dbarAt, h1 p.1 x (mem_chart.1 hx).1, sub_self, mul_zero]
        rfl
      · exact HolLine.dbar_of_notMem (E := line M.E C) _ hx
  van s hs p m := by
    have hi := M.E.idx_mem p
    have hk := C.κ_mem p
    rw [vanishTo_iff (data M C) (tw_isSection C hs) (i := (M.E.idx p, C.κ p))
      (mem_chart.2 ⟨hi, hk⟩), vanishTo_iff M hs hi]
    have h1 : (fun x => ‖tw M.E C s (M.E.idx p, C.κ p) x‖) =ᶠ[𝓝 p] fun x => ‖s (M.E.idx p) x‖ := by
      filter_upwards [(C.isOpen _).mem_nhds hk] with x hx
      rw [tw_of_mem C s hx, norm_mul, norm_e, one_mul]
    exact ⟨fun h => (h.norm_left.congr' h1 Filter.EventuallyEq.rfl).of_norm_left,
      fun h => (h.norm_left.congr' h1.symm Filter.EventuallyEq.rfl).of_norm_left⟩
  curv h A B hw p z hz := by
    have h1 := hw p.1 z (by
      have h2 := (chart M.E C p).right_inv hz
      have h3 := (M.E.chart p.1).map_source (mem_chart.1 ((chart M.E C p).map_target hz)).1
      change M.E.chart p.1 ((chart M.E C p).symm z) = z at h2
      rwa [h2] at h3)
    have h2 : h.dens (chart M.E C p) z = h.dens (M.E.chart p.1) z :=
      PointLine.Disc.dens_restr h (M.E.chart_hol p.1) (C.isOpen p.2) hz
    change A * h.dens (chart M.E C p) z ≤ M.w.curv p.1 z ∧
      M.w.curv p.1 z ≤ B * h.dens (chart M.E C p) z
    rw [h2]
    exact h1
  deg h μ := by
    rw [LineData.degree, LineData.degree]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hx := (line M.E C).idx_mem x
    set p := (line M.E C).idx x with hp
    change M.w.curv p.1 (M.E.chart p.1 x) / h.dens (chart M.E C p) (M.E.chart p.1 x) = _
    rw [dens_chart C h hx]
    exact curv_div_dens M.w h (mem_chart.1 hx).1 (M.E.idx_mem x)

end Twist

namespace LineData

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] (M : LineData X)

omit [MeasurableSpace X] in
/-- A closed form has a primitive on every disc of a chart. -/
theorem exists_primitive [IsManifold 𝓘(ℂ) ω X] (a : closedForms X) {χ : OpenPartialHomeomorph X ℂ}
    (hχ : HolChart χ) {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (hd : Metric.ball z₀ r ⊆ χ.target) :
    ∃ ψ : ℂ → ℝ, ψ z₀ = 0 ∧ ContDiffOn ℝ ∞ ψ (Metric.ball z₀ r) ∧
      ∀ z ∈ Metric.ball z₀ r, a.1 χ z = dbarC (fun ζ => (ψ ζ : ℂ)) z := by
  obtain ⟨ψ, h0, hs, hψ⟩ := Twist.exists_primitive_ball hr ((a.2.1 χ hχ).mono hd)
    fun z hz => a.2.2.2 χ hχ z (hd hz)
  exact ⟨ψ, h0, hs, fun z hz => (Twist.dbarC_of_hasFDerivAt (hψ z hz)).symm⟩

/-- **The twisted line exists.** -/
theorem exists_twist [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] [BorelSpace X]
    (a : closedForms X) : Nonempty (M.Twist a) := by
  obtain ⟨C⟩ := Twist.exists_cover a
  exact ⟨Twist.twist M C⟩

/-- The lowest level is a subspace of smooth sections: every vector in it is given by one, which is
unique, if the measure is positive on open sets. -/
theorem mem_Uvan_iff [IsManifold 𝓘(ℂ) ω X] (a : closedForms X) (D : X →₀ ℕ) (f : M.Space) :
    f ∈ M.Uvan a D ↔ ∃ s, M.Rep a f s ∧ ∀ p, M.VanishTo s p (D p) := by
  refine ⟨fun hf => ?_, fun hf => Submodule.subset_span hf⟩
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf
  | zero =>
    refine ⟨0, ⟨⟨HolLine.IsSection.zero_section, fun i x hx => ?_⟩, ?_⟩, fun p => ?_⟩
    · rw [HolLine.dbar_zero]; simp
    · filter_upwards [Lp.coeFn_zero ℂ 2 M.ν] with x hx
      rw [hx]; simp [flat]
    · exact Asymptotics.isBigO_zero _ _
  | add f g _ _ hf hg =>
    obtain ⟨s, ⟨⟨hs, hs'⟩, hfs⟩, hsD⟩ := hf
    obtain ⟨t, ⟨⟨ht, ht'⟩, hgt⟩, htD⟩ := hg
    refine ⟨s + t, ⟨⟨hs.add ht, fun i x hx => ?_⟩, ?_⟩, fun p => ?_⟩
    · rw [HolLine.dbar_add hs ht]
      simp only [Pi.add_apply]
      rw [hs' i x hx, ht' i x hx]
      ring
    · filter_upwards [hfs, hgt, Lp.coeFn_add f g] with x h1 h2 h3
      rw [h3, Pi.add_apply, h1, h2]
      simp only [flat, Pi.add_apply]
      ring
    · exact (hsD p).add (htD p)
  | smul c f _ hf =>
    obtain ⟨s, ⟨⟨hs, hs'⟩, hfs⟩, hsD⟩ := hf
    refine ⟨c • s, ⟨⟨hs.smul c, fun i x hx => ?_⟩, ?_⟩, fun p => ?_⟩
    · rw [HolLine.dbar_smul c hs]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hs' i x hx]
      ring
    · filter_upwards [hfs, Lp.coeFn_smul c f] with x h1 h2
      rw [h2, Pi.smul_apply, h1]
      simp only [flat, Pi.smul_apply, smul_eq_mul]
      ring
    · exact (hsD p).const_mul_left c

/-- Two smooth sections that give the same vector of the one-particle space are equal. -/
theorem Rep.unique [BorelSpace X] [M.ν.IsOpenPosMeasure] {a : closedForms X} {f : M.Space}
    {s t : M.E.ι → X → ℂ} (hs : M.Rep a f s) (ht : M.Rep a f t) : s = t := by
  have hd : M.E.IsSection (s - t) := hs.1.1.sub ht.1.1
  have h1 : M.w.nsq (s - t) =ᵐ[M.ν] fun _ => 0 := by
    filter_upwards [hs.2, ht.2] with x h2 h3
    have h4 : (√(M.w.w (M.j x) x) : ℂ) * (s - t) (M.j x) x = 0 := by
      have h5 : M.flat s x = M.flat t x := h2.symm.trans h3
      simp only [flat] at h5
      simp only [Pi.sub_apply, mul_sub, h5, sub_self]
    have h6 : (√(M.w.w (M.j x) x) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.sqrt_pos.2 (M.w.pos _ x (M.j_mem x))).ne'
    rw [M.w.nsq_eq hd (M.j_mem x), (mul_eq_zero.1 h4).resolve_left h6]
    simp
  have h2 : M.w.nsq (s - t) = fun _ => 0 :=
    ((M.w.continuous_nsq hd).ae_eq_iff_eq M.ν continuous_const).1 h1
  funext i x
  by_cases hx : x ∈ (M.E.chart i).source
  · have h3 := congrFun h2 x
    rw [M.w.nsq_eq hd hx] at h3
    have h4 := (mul_eq_zero.1 h3).resolve_left (M.w.pos i x hx).ne'
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))
  · rw [hs.1.1.zero i x hx, ht.1.1.zero i x hx]

end LineData

end LaughlinBerry
