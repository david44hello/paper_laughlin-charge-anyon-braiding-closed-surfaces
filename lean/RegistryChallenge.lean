-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Laughlin's One-Third Electron Charge and Anyon Braiding Proven Across Closed Surfaces

The definitions of the compared theorems, and the outside results `KlevtsovZvonkine` and `TorusUniformization`, which
the theorems on Sections 6 to 10 take as hypotheses where they need them. Inner products are linear in the second
argument.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace Laplacian
open MeasureTheory Set Complex
noncomputable section

/-! ## Annihilation operators and the pair interaction -/
namespace LaughlinGap
/-- Annihilation operators with the canonical anticommutation relations. -/
structure CAR (U F : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] where
  a : U →ₗ⋆[ℂ] (F →L[ℂ] F)
  anti : ∀ u u', a u * a u' + a u' * a u = 0
  car : ∀ u u', a u * ContinuousLinearMap.adjoint (a u') +
    ContinuousLinearMap.adjoint (a u') * a u = ⟪u, u'⟫_ℂ • (1 : F →L[ℂ] F)
section
variable {U V F : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
/-- `b (T* w) = ½ ∑ ⟪w, T e_k e_l⟫ a(e_l) a(e_k)`, for an orthonormal basis `e` of `U`. -/
def pairAnn (C : CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V) (w : V) : F →L[ℂ] F :=
  ∑ k, ∑ l, ((1 / 2 : ℂ) * ⟪w, T (stdOrthonormalBasis ℂ U k) (stdOrthonormalBasis ℂ U l)⟫_ℂ) •
    (C.a (stdOrthonormalBasis ℂ U l) * C.a (stdOrthonormalBasis ℂ U k))
/-- `H = L₂(T* T) = ∑ b(T* v_m)* b(T* v_m)`, for an orthonormal basis `v` of `V`. -/
def hamiltonian (C : CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V) : F →L[ℂ] F :=
  ∑ m, ContinuousLinearMap.adjoint (pairAnn C T (stdOrthonormalBasis ℂ V m)) * pairAnn C T (stdOrthonormalBasis ℂ V m)
end
/-- `dΓ` of the orthogonal projection to `W`: the number of particles in `W`. -/
def numberOn {U F : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (C : CAR U F)
    (W : Submodule ℂ U) : F →L[ℂ] F :=
  ∑ i, ContinuousLinearMap.adjoint (C.a (stdOrthonormalBasis ℂ W i)) * C.a (stdOrthonormalBasis ℂ W i)
end LaughlinGap

/-! ## Surfaces, metrics and Hermitian holomorphic lines -/
namespace LaughlinSurface
open LaughlinGap
/-- `∂F/∂z̄ = (F_x + i F_y) / 2`, for real differentiable `F`. -/
def dbarC (F : ℂ → ℂ) (z : ℂ) : ℂ := (1 / 2) * (fderiv ℝ F z 1 + I * fderiv ℝ F z I)
/-- `∂F/∂z = (F_x - i F_y) / 2`, for real differentiable `F`. -/
def dC (F : ℂ → ℂ) (z : ℂ) : ℂ := (1 / 2) * (fderiv ℝ F z 1 - I * fderiv ℝ F z I)
section
variable {F G : ℂ → ℂ} {z : ℂ}
lemma dbarC_add (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    dbarC (fun ζ => F ζ + G ζ) z = dbarC F z + dbarC G z := by
  simp only [dbarC, fderiv_fun_add hF hG, _root_.add_apply]; ring
lemma dbarC_mul (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    dbarC (fun ζ => F ζ * G ζ) z = dbarC F z * G z + F z * dbarC G z := by
  simp only [dbarC, fderiv_fun_mul hF hG, _root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring
lemma dbarC_const (a : ℂ) : dbarC (fun _ => a) z = 0 := by simp [dbarC]
lemma hol_of_dbarC (hF : DifferentiableAt ℝ F z) (h : dbarC F z = 0) : DifferentiableAt ℂ F z := by
  rw [differentiableAt_complex_iff_differentiableAt_real, smul_eq_mul]
  have h2 : fderiv ℝ F z 1 + I * fderiv ℝ F z I = 0 := by simpa [dbarC] using h
  exact ⟨hF, by linear_combination (-I) * h2 + (fderiv ℝ F z I) * I_mul_I⟩
end
section
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
/-- A holomorphic chart: a member of the maximal holomorphic atlas. -/
def HolChart (c : OpenPartialHomeomorph X ℂ) : Prop := c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X
/-- A real function on the surface that is smooth in every holomorphic chart. -/
def SmoothFun (ψ : X → ℝ) : Prop :=
  ∀ c : OpenPartialHomeomorph X ℂ, HolChart c → ContDiffOn ℝ ∞ (fun z => ψ (c.symm z)) c.target
variable (X) in
/-- A smooth metric in the given conformal class; it is `dens c z |dz|²` in the chart `c`. -/
structure SurfMetric where
  dens : OpenPartialHomeomorph X ℂ → ℂ → ℝ
  pos : ∀ c, HolChart c → ∀ z ∈ c.target, 0 < dens c z
  smooth : ∀ c, HolChart c → ContDiffOn ℝ ∞ (dens c) c.target
  change : ∀ c c', HolChart c → HolChart c' → ∀ x ∈ c.source ∩ c'.source,
    dens c (c x) = dens c' (c' x) * ‖deriv (fun z => c' (c.symm z)) (c x)‖ ^ 2
/-- `μ` is the area measure: in every holomorphic chart it is `dens c · dx dy`. -/
def SurfMetric.IsArea [MeasurableSpace X] (h : SurfMetric X) (μ : Measure X) : Prop :=
  ∀ c, HolChart c → (μ.restrict c.source).map c =
    (volume.restrict c.target).withDensity (fun z => ENNReal.ofReal (h.dens c z))
/-- The metric multiplied by the positive constant `t`; lengths are multiplied by `√t`. -/
def SurfMetric.scale (h : SurfMetric X) (t : ℝ) (ht : 0 < t) : SurfMetric X where
  dens c z := t * h.dens c z
  pos c hc z hz := mul_pos ht (h.pos c hc z hz)
  smooth c hc := contDiffOn_const.mul (h.smooth c hc)
  change c c' hc hc' x hx := by rw [h.change c c' hc hc' x hx]; ring
variable (X) in
/-- A holomorphic line over `X`: trivializations over holomorphic charts, and transition functions with
`e j = g i j · e i` for the frames `e`. -/
structure HolLine where
  ι : Type
  chart : ι → OpenPartialHomeomorph X ℂ
  chart_hol : ∀ i, HolChart (chart i)
  cover : ∀ x, ∃ i, x ∈ (chart i).source
  g : ι → ι → X → ℂ
  g_ne : ∀ i j, ∀ x ∈ (chart i).source ∩ (chart j).source, g i j x ≠ 0
  g_hol : ∀ i j, DifferentiableOn ℂ (fun z => g i j ((chart i).symm z)) ((chart i).symm.trans (chart j)).source
  cocycle : ∀ i j k, ∀ x ∈ (chart i).source ∩ (chart j).source ∩ (chart k).source, g i j x * g j k x = g i k x
namespace HolLine
variable (E : HolLine X)
/-- One trivialization around each point. For sections and forms the quantities below do not depend on it. -/
def idx (x : X) : E.ι := Classical.choose (E.cover x)
lemma idx_mem (x : X) : x ∈ (E.chart (E.idx x)).source := Classical.choose_spec (E.cover x)
/-- A smooth section, given by its component functions with `s = s i · e i`. A component is zero off its domain. -/
structure IsSection (s : E.ι → X → ℂ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun z => s i ((E.chart i).symm z)) (E.chart i).target
  change : ∀ i j, ∀ x ∈ (E.chart i).source ∩ (E.chart j).source, s i x = E.g i j x * s j x
  zero : ∀ i, ∀ x ∉ (E.chart i).source, s i x = 0
open Classical in
/-- `∂̄ s`, in components. -/
def dbar (s : E.ι → X → ℂ) (i : E.ι) (x : X) : ℂ :=
  if x ∈ (E.chart i).source then dbarC (fun z => s i ((E.chart i).symm z)) (E.chart i x) else 0
/-- A holomorphic section: a smooth section with `∂̄ s = 0`. -/
def IsHol (s : E.ι → X → ℂ) : Prop := E.IsSection s ∧ E.dbar s = 0
/-- A smooth Hermitian metric on the line. `w i x` is the squared length of the frame `e i`. -/
structure HermWeight where
  w : E.ι → X → ℝ
  pos : ∀ i, ∀ x ∈ (E.chart i).source, 0 < w i x
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun z => w i ((E.chart i).symm z)) (E.chart i).target
  change : ∀ i j, ∀ x ∈ (E.chart i).source ∩ (E.chart j).source, w j x = w i x * ‖E.g i j x‖ ^ 2
variable {E}
namespace HermWeight
variable (w : E.HermWeight)
/-- The Hermitian product of two sections at a point, linear in the second one. -/
def ip (s t : E.ι → X → ℂ) (x : X) : ℂ := (w.w (E.idx x) x : ℂ) * (conj (s (E.idx x) x) * t (E.idx x) x)
/-- The curvature of the line, as a density against `dx dy` in the `i`-th chart: `i Θ = curv dx dy`, because
`i ∂∂̄ φ = ½ Δφ dx dy` for `|e|² = exp(-φ)`. -/
def curv (i : E.ι) (z : ℂ) : ℝ := (1 / 2) * Δ (fun ζ => -Real.log (w.w i ((E.chart i).symm ζ))) z
end HermWeight
/-- The curvature lies between `a` and `b` times the area form of `h`. A magnetic line is the case `a = b = 1`. -/
def HermWeight.CurvIn (w : E.HermWeight) (h : SurfMetric X) (a b : ℝ) : Prop := ∀ i, ∀ z ∈ (E.chart i).target,
    a * h.dens (E.chart i) z ≤ w.curv i z ∧ w.curv i z ≤ b * h.dens (E.chart i) z
end HolLine
end

/-! ## The spaces of holomorphic sections -/
section
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {c c' c'' : OpenPartialHomeomorph X ℂ}
lemma trans_hol (hc : HolChart c) (hc' : HolChart c') :
    DifferentiableOn ℂ (fun z => c' (c.symm z)) (c.symm.trans c').source := by
  have h := IsManifold.compatible_of_mem_maximalAtlas hc hc'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have h1 : ContDiffOn ℂ ω (c.symm.trans c') (c.symm.trans c').source := by simpa [contDiffPregroupoid] using h.1
  exact h1.differentiableOn (by simp)
lemma mem_trans_source {x : X} (hx : x ∈ c.source) (hx' : x ∈ c'.source) : c x ∈ (c.symm.trans c').source := by
  simp [hx, hx', c.map_source hx]
lemma trans_analyticAt (hc : HolChart c) (hc' : HolChart c') {x : X} (hx : x ∈ c.source) (hx' : x ∈ c'.source) :
    AnalyticAt ℂ (fun z => c' (c.symm z)) (c x) :=
  (trans_hol hc hc').analyticAt ((c.symm.trans c').open_source.mem_nhds (mem_trans_source hx hx'))
lemma ev_trans {x : X} (hx : x ∈ c.source) (hx' : x ∈ c'.source) :
    ∀ᶠ z in 𝓝 (c x), c.symm z ∈ c.source ∩ c'.source ∧ c'.symm (c' (c.symm z)) = c.symm z := by
  filter_upwards [(c.symm.trans c').open_source.mem_nhds (mem_trans_source hx hx')] with z hz
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hz
  exact ⟨⟨c.map_target hz.1, hz.2⟩, c'.left_inv hz.2⟩
lemma deriv_trans_trans (hc : HolChart c) (hc' : HolChart c') (hc'' : HolChart c'') {x : X}
    (hx : x ∈ c.source) (hx' : x ∈ c'.source) (hx'' : x ∈ c''.source) :
    deriv (fun z => c'' (c.symm z)) (c x) =
      deriv (fun z => c'' (c'.symm z)) (c' x) * deriv (fun z => c' (c.symm z)) (c x) := by
  have h2 : DifferentiableAt ℂ (fun z => c'' (c'.symm z)) (c' (c.symm (c x))) := by
    rw [c.left_inv hx]; exact (trans_analyticAt hc' hc'' hx' hx'').differentiableAt
  have hev : (fun z => c'' (c.symm z)) =ᶠ[𝓝 (c x)] (fun z => c'' (c'.symm z)) ∘ fun z => c' (c.symm z) := by
    filter_upwards [ev_trans (c' := c') hx hx'] with z hz using by simp only [Function.comp_apply, hz.2]
  rw [hev.deriv_eq, deriv_comp (c x) h2 (trans_analyticAt hc hc' hx hx').differentiableAt, c.left_inv hx]
omit [ChartedSpace ℂ X] in
lemma deriv_trans_self {x : X} (hx : x ∈ c.source) : deriv (fun z => c (c.symm z)) (c x) = 1 := by
  have hev : (fun z => c (c.symm z)) =ᶠ[𝓝 (c x)] id := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with z hz using c.right_inv hz
  rw [hev.deriv_eq, deriv_id]
lemma deriv_trans_ne_zero (hc : HolChart c) (hc' : HolChart c') {x : X} (hx : x ∈ c.source)
    (hx' : x ∈ c'.source) : deriv (fun z => c' (c.symm z)) (c x) ≠ 0 :=
  right_ne_zero_of_mul (deriv_trans_trans hc hc' hc hx hx' hx ▸ (deriv_trans_self hx).symm ▸ one_ne_zero)
end
namespace HolLine
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}
lemma IsSection.differentiableAt {s : E.ι → X → ℂ} (hs : E.IsSection s) (i : E.ι) {x : X}
    (hx : x ∈ (E.chart i).source) : DifferentiableAt ℝ (fun z => s i ((E.chart i).symm z)) (E.chart i x) :=
  ((hs.smooth i).contDiffAt ((E.chart i).open_target.mem_nhds ((E.chart i).map_source hx))).differentiableAt (by simp)
lemma dbar_of_mem (s : E.ι → X → ℂ) {i : E.ι} {x : X} (hx : x ∈ (E.chart i).source) :
    E.dbar s i x = dbarC (fun z => s i ((E.chart i).symm z)) (E.chart i x) := if_pos hx
lemma dbar_of_notMem (s : E.ι → X → ℂ) {i : E.ι} {x : X} (hx : x ∉ (E.chart i).source) : E.dbar s i x = 0 := if_neg hx
lemma IsSection.add {s t : E.ι → X → ℂ} (hs : E.IsSection s) (ht : E.IsSection t) : E.IsSection (s + t) where
  smooth i := (hs.smooth i).add (ht.smooth i)
  change i j x hx := by simp only [Pi.add_apply, hs.change i j x hx, ht.change i j x hx]; ring
  zero i x hx := by simp [hs.zero i x hx, ht.zero i x hx]
lemma IsSection.smul (a : ℂ) {s : E.ι → X → ℂ} (hs : E.IsSection s) : E.IsSection (a • s) where
  smooth i := contDiffOn_const.mul (hs.smooth i)
  change i j x hx := by simp only [Pi.smul_apply, smul_eq_mul, hs.change i j x hx]; ring
  zero i x hx := by simp [hs.zero i x hx]
lemma IsSection.zero_section : E.IsSection (0 : E.ι → X → ℂ) where
  smooth i := contDiffOn_const
  change i j x hx := by simp
  zero i x hx := rfl
lemma dbar_add {s t : E.ι → X → ℂ} (hs : E.IsSection s) (ht : E.IsSection t) :
    E.dbar (s + t) = E.dbar s + E.dbar t := by
  funext i x; by_cases hx : x ∈ (E.chart i).source
  · simpa only [Pi.add_apply, dbar_of_mem _ hx] using dbarC_add (hs.differentiableAt i hx) (ht.differentiableAt i hx)
  · simp [dbar_of_notMem _ hx]
lemma dbar_smul (a : ℂ) {s : E.ι → X → ℂ} (hs : E.IsSection s) : E.dbar (a • s) = a • E.dbar s := by
  funext i x; by_cases hx : x ∈ (E.chart i).source
  · simp only [Pi.smul_apply, smul_eq_mul, dbar_of_mem _ hx]
    rw [dbarC_mul (F := fun _ => a) (differentiableAt_const _) (hs.differentiableAt i hx), dbarC_const,
      zero_mul, zero_add]
  · simp [dbar_of_notMem _ hx]
lemma dbar_zero : E.dbar (0 : E.ι → X → ℂ) = 0 := by
  simpa only [zero_smul] using dbar_smul (0 : ℂ) (IsSection.zero_section (E := E))
variable (E) in
/-- The space of holomorphic sections. -/
def holSections : Submodule ℂ (E.ι → X → ℂ) where
  carrier := {s | E.IsHol s}
  add_mem' ha hb := ⟨ha.1.add hb.1, by rw [dbar_add ha.1 hb.1, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨IsSection.zero_section, dbar_zero⟩
  smul_mem' a s hs := ⟨hs.1.smul a, by rw [dbar_smul a hs.1, hs.2, smul_zero]⟩
/-- The line `𝓛² ⊗ K`, with the frames `e i ² ⊗ dz i`. -/
def sqK (E : HolLine X) : HolLine X where
  ι := E.ι
  chart := E.chart
  chart_hol := E.chart_hol
  cover := E.cover
  g i j x := E.g i j x ^ 2 * deriv (fun z => E.chart j ((E.chart i).symm z)) (E.chart i x)
  g_ne i j x hx := mul_ne_zero (pow_ne_zero 2 (E.g_ne i j x hx))
    (deriv_trans_ne_zero (E.chart_hol i) (E.chart_hol j) hx.1 hx.2)
  g_hol i j := (((E.g_hol i j).pow 2).mul ((trans_hol (E.chart_hol i) (E.chart_hol j)).deriv
      ((E.chart i).symm.trans (E.chart j)).open_source)).congr fun z hz => by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hz
    simp only [Pi.mul_apply, Pi.pow_apply, (E.chart i).right_inv hz.1]
  cocycle i j k x hx := by
    rw [← E.cocycle i j k x hx, deriv_trans_trans (E.chart_hol i) (E.chart_hol j) (E.chart_hol k) hx.1.1 hx.1.2 hx.2]
    ring
/-- The metric on `𝓛² ⊗ K` induced by the metrics on `𝓛` and on the surface, with `|dz|² = 2 / dens`. -/
def HermWeight.sqK (w : E.HermWeight) (h : SurfMetric X) : E.sqK.HermWeight where
  w i x := w.w i x ^ 2 * (2 / h.dens (E.chart i) (E.chart i x))
  pos i x hx := mul_pos (pow_pos (w.pos i x hx) 2)
    (div_pos two_pos (h.pos _ (E.chart_hol i) _ ((E.chart i).map_source hx)))
  smooth i := (((w.smooth i).pow 2).mul ((contDiffOn_const (c := (2 : ℝ))).div (h.smooth _ (E.chart_hol i))
      fun z hz => (h.pos _ (E.chart_hol i) z hz).ne')).congr fun z (hz : z ∈ (E.chart i).target) => by
    change w.w i ((E.chart i).symm z) ^ 2 * (2 / h.dens (E.chart i) (E.chart i ((E.chart i).symm z))) = _
    rw [(E.chart i).right_inv hz]; rfl
  change i j x (hx : x ∈ (E.chart i).source ∩ (E.chart j).source) := by
    have hne := norm_ne_zero_iff.2 (deriv_trans_ne_zero (E.chart_hol i) (E.chart_hol j) hx.1 hx.2)
    have hd := (h.pos _ (E.chart_hol j) _ ((E.chart j).map_source hx.2)).ne'
    change w.w j x ^ 2 * (2 / h.dens (E.chart j) (E.chart j x)) =
      w.w i x ^ 2 * (2 / h.dens (E.chart i) (E.chart i x)) *
        ‖E.g i j x ^ 2 * deriv (fun z => E.chart j ((E.chart i).symm z)) (E.chart i x)‖ ^ 2
    rw [w.change i j x hx, h.change _ _ (E.chart_hol i) (E.chart_hol j) x hx, norm_mul, norm_pow]
    field_simp
open Classical in
/-- The pair map of two holomorphic sections: `f dh - h df` in every frame. -/
def wronskian (s s' : E.ι → X → ℂ) (i : E.ι) (x : X) : ℂ := if x ∈ (E.chart i).source then
    s i x * deriv (fun z => s' i ((E.chart i).symm z)) (E.chart i x) -
      s' i x * deriv (fun z => s i ((E.chart i).symm z)) (E.chart i x)
  else 0
lemma IsHol.differentiableOn {s : E.ι → X → ℂ} (hs : E.IsHol s) (i : E.ι) :
    DifferentiableOn ℂ (fun z => s i ((E.chart i).symm z)) (E.chart i).target := fun z hz => by
  have hx := (E.chart i).map_target hz
  have h1 := hs.1.differentiableAt i hx
  have h2 := congrFun (congrFun hs.2 i) ((E.chart i).symm z)
  rw [dbar_of_mem s hx] at h2
  rw [(E.chart i).right_inv hz] at h1 h2
  exact (hol_of_dbarC h1 h2).differentiableWithinAt
/-- The holomorphic sections, without a topology. -/
def HolSpace (E : HolLine X) : Type := E.holSections
instance : AddCommGroup (HolSpace E) := inferInstanceAs (AddCommGroup E.holSections)
instance : Module ℂ (HolSpace E) := inferInstanceAs (Module ℂ E.holSections)
/-- The section underlying an element of the space. -/
def HolSpace.val (s : HolSpace E) : E.ι → X → ℂ := Subtype.val (p := (· ∈ E.holSections)) s
lemma Vanish.analyticAt_comp {E : HolLine X} {s : E.ι → X → ℂ} (hs : E.IsHol s) {i : E.ι} {p : X}
    (hp : p ∈ (E.chart i).source) : AnalyticAt ℂ (fun z => s i ((E.chart i).symm z)) (E.chart i p) :=
  (hs.differentiableOn i).analyticAt ((E.chart i).open_target.mem_nhds ((E.chart i).map_source hp))
/-- The order of vanishing of a holomorphic section at a point. -/
def ordAt (E : HolLine X) (s : E.ι → X → ℂ) (p : X) : ℕ∞ :=
  analyticOrderAt (fun z => s (E.idx p) ((E.chart (E.idx p)).symm z)) (E.chart (E.idx p) p)
lemma Vanish.le_ordAt_add (E : HolLine X) (s t : E.ι → X → ℂ) (p : X) :
    min (E.ordAt s p) (E.ordAt t p) ≤ E.ordAt (s + t) p :=
  le_analyticOrderAt_add
lemma Vanish.ordAt_zero (E : HolLine X) (p : X) : E.ordAt (0 : E.ι → X → ℂ) p = ⊤ :=
  analyticOrderAt_eq_top.2 (Filter.Eventually.of_forall fun _ => rfl)
lemma Vanish.isHol_val {E : HolLine X} (s : HolSpace E) : E.IsHol s.val :=
  Subtype.property (p := (· ∈ E.holSections)) s
lemma Vanish.le_ordAt_smul {E : HolLine X} {s : E.ι → X → ℂ} (hs : E.IsHol s) (a : ℂ) (p : X) :
    E.ordAt s p ≤ E.ordAt (a • s) p :=
  le_add_self.trans (analyticOrderAt_mul (analyticAt_const (v := a)) (Vanish.analyticAt_comp hs (E.idx_mem p))).ge
/-- The holomorphic sections that vanish on the effective divisor `D`. -/
def vanish (E : HolLine X) (D : X →₀ ℕ) : Submodule ℂ (HolSpace E) where
  carrier := {s | ∀ p, (D p : ℕ∞) ≤ E.ordAt s.val p}
  add_mem' := fun {s t} hs ht p => (le_min (hs p) (ht p)).trans (Vanish.le_ordAt_add E s.val t.val p)
  zero_mem' := fun p => le_top.trans (Vanish.ordAt_zero E p).ge
  smul_mem' := fun a s hs p => (hs p).trans (Vanish.le_ordAt_smul (Vanish.isHol_val s) a p)
end HolLine

/-! ## The surface with its interaction, and the pins -/
/-- Finitely many coordinate discs and finitely many smooth functions `F j`, with bounds by `A`. The function
`D x y = ∑ j, (F j x - F j y)²` replaces the square of the distance. -/
structure BoundedGeom {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    (A : ℝ) (h : SurfMetric X) (μ : Measure X) where
  K : Type
  [fK : Fintype K]
  ch : K → OpenPartialHomeomorph X ℂ
  ch_hol : ∀ k, HolChart (ch k)
  disc : ∀ k, Metric.closedBall 0 3 ⊆ (ch k).target
  cover : ∀ x, ∃ k, x ∈ (ch k).source ∧ ch k x ∈ Metric.ball 0 1
  A_one : 1 ≤ A
  dens_lower : ∀ k, ∀ z ∈ Metric.closedBall (0 : ℂ) 3, 1 / A ≤ h.dens (ch k) z
  dens_upper : ∀ k, ∀ z ∈ Metric.closedBall (0 : ℂ) 3, h.dens (ch k) z ≤ A
  dens_lip : ∀ k, ∀ z ∈ Metric.closedBall (0 : ℂ) 3, ∀ z' ∈ Metric.closedBall (0 : ℂ) 3,
    |h.dens (ch k) z - h.dens (ch k) z'| ≤ A * ‖z - z'‖
  gauss : ∀ c, HolChart c → ∀ z ∈ c.target, |Δ (fun ζ => Real.log (h.dens c ζ)) z| ≤ A * h.dens c z
  area : μ.real univ ≤ A
  J : Type
  [fJ : Fintype J]
  F : J → X → ℝ
  smooth : ∀ j, SmoothFun (F j)
  card : (Fintype.card J : ℝ) ≤ A
  grad : ∀ c, HolChart c → ∀ z ∈ c.target, ∑ j, ‖dbarC (fun ζ => (F j (c.symm ζ) : ℂ)) z‖ ^ 2 ≤ A * h.dens c z
  lap : ∀ c, HolChart c → ∀ z ∈ c.target, ∀ j, |Δ (fun ζ => F j (c.symm ζ)) z| ≤ A * h.dens c z
  lip : ∀ k, ∀ z ∈ Metric.closedBall (0 : ℂ) 3, ∀ z' ∈ Metric.closedBall (0 : ℂ) 3,
    ∑ j, (F j ((ch k).symm z) - F j ((ch k).symm z')) ^ 2 ≤ A * ‖z - z'‖ ^ 2
  near : ∀ k, ∀ x ∈ (ch k).source, ch k x ∈ Metric.closedBall 0 1 → ∀ y,
    ∑ j, (F j x - F j y) ^ 2 ≤ 1 / A → y ∈ (ch k).source ∧ ch k y ∈ Metric.closedBall 0 2 ∧
      ‖ch k x - ch k y‖ ^ 2 ≤ A * ∑ j, (F j x - F j y) ^ 2
/-- A compact surface with a metric of geometry bounded by `A`, a scale `L`, a Hermitian holomorphic line, and a
Hilbert space with annihilators for its holomorphic sections. `U` and `V` are the holomorphic sections of `𝓛` and of
`𝓛² ⊗ K` with the measures `dμ` and `2 dμ`, where `dμ = dA / 2π` and `dA` is the physical area `L² · area`. By
isothermal coordinates and local holomorphic frames, which are not formalized here, this is the same as an oriented
Riemannian surface with a unitary connection. -/
structure SurfaceModel (A : ℝ) where
  (X : Type) [top : TopologicalSpace X] [t2 : T2Space X] [cpt : CompactSpace X] [conn : ConnectedSpace X]
  [cs : ChartedSpace ℂ X] [mf : IsManifold 𝓘(ℂ) ω X] [ms : MeasurableSpace X] [bs : BorelSpace X]
  (h : SurfMetric X) (area : Measure X) (isArea : h.IsArea area) (geom : BoundedGeom A h area)
  (L : ℝ) (L_pos : 0 < L ^ 2) (E : HolLine X) (w : E.HermWeight)
  (U : Type) [nU : NormedAddCommGroup U] [iU : InnerProductSpace ℂ U] [dU : FiniteDimensional ℂ U]
  (V : Type) [nV : NormedAddCommGroup V] [iV : InnerProductSpace ℂ V] [dV : FiniteDimensional ℂ V]
  /-- `U` is the space of holomorphic sections of `𝓛` -/
  toU : U ≃ₗ[ℂ] HolLine.HolSpace E
  innerU : ∀ s t, inner ℂ s t = ∫ x, w.ip (toU s).val (toU t).val x ∂(ENNReal.ofReal (L ^ 2 / (2 * Real.pi)) • area)
  /-- `V` is the space of holomorphic sections of `𝓛² ⊗ K` -/
  toV : V ≃ₗ[ℂ] HolLine.HolSpace E.sqK
  innerV : ∀ s t, inner ℂ s t = ∫ x, (w.sqK (h.scale (L ^ 2) L_pos)).ip (toV s).val (toV t).val x
    ∂(ENNReal.ofReal (2 * L ^ 2 / (2 * Real.pi)) • area)
  /-- the pair map, `(f e, h e) ↦ (f dh - h df) e²` -/
  T : U →ₗ[ℂ] U →ₗ[ℂ] V
  T_eq : ∀ s t, (toV (T s t)).val = HolLine.wronskian (toU s).val (toU t).val
  (F : Type) [nF : NormedAddCommGroup F] [iF : InnerProductSpace ℂ F] [cF : CompleteSpace F]
  car : LaughlinGap.CAR U F
namespace SurfaceModel
attribute [instance] top t2 cpt conn cs mf ms bs nU iU dU nV iV dV nF iF cF
/-- The Hamiltonian `H = L₂(T* T)`. -/
def H {A : ℝ} (S : SurfaceModel A) : S.F →L[ℂ] S.F := LaughlinGap.hamiltonian S.car S.T
/-- The curvature is within `δ` of the physical area form, relatively. A magnetic line is the case `δ = 0`. -/
def Near {A : ℝ} (S : SurfaceModel A) (δ : ℝ) : Prop := S.w.CurvIn (S.h.scale (S.L ^ 2) S.L_pos) (1 - δ) (1 + δ)
variable {A : ℝ}
/-- The sections of `𝓛` that vanish on the divisor `D`. -/
def vanish (S : SurfaceModel A) (D : S.X →₀ ℕ) : Submodule ℂ S.U := (S.E.vanish D).comap S.toU.toLinearMap
/-- The pinned Hamiltonian `H + dΓ(Π_D)`; `Π_D` projects to the orthogonal complement of the sections vanishing on
`D`. -/
def HPin (S : SurfaceModel A) (D : S.X →₀ ℕ) : S.F →L[ℂ] S.F := S.H + numberOn S.car (S.vanish D)ᗮ
/-- The Hamiltonian with the sum of the occupations of the vectors `e i` in place of `dΓ(Π_D)`. -/
def HOcc (S : SurfaceModel A) {k : ℕ} (e : Fin k → S.U) : S.F →L[ℂ] S.F :=
  S.H + ∑ i, ContinuousLinearMap.adjoint (S.car.a (e i)) * S.car.a (e i)
end SurfaceModel
section
variable {A : ℝ} {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
/-- The normalized evaluation at `p`: a unit vector orthogonal to all sections that vanish at `p`. -/
def SurfaceModel.IsEval (S : SurfaceModel A) (p : S.X) (e : S.U) : Prop :=
  ‖e‖ = 1 ∧ ∀ s ∈ S.vanish (Finsupp.single p 1), ⟪e, s⟫_ℂ = 0
/-- The speed of the path `γ` at the time `t`, for the metric `dens |dz|²`, in the preferred chart at `γ t`. -/
def SurfMetric.speed (h : SurfMetric X) (γ : ℝ → X) (t : ℝ) : ℝ :=
  √(h.dens (chartAt ℂ (γ t)) (chartAt ℂ (γ t) (γ t))) * ‖deriv (fun s => chartAt ℂ (γ t) (γ s)) t‖
/-- The length of a `C¹` path over the unit interval. -/
def SurfMetric.length (h : SurfMetric X) (γ : ℝ → X) : ENNReal := ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (h.speed γ t)
/-- The Riemannian distance: the infimum of the lengths of the `C¹` paths between the two points. -/
def SurfMetric.riemDist (h : SurfMetric X) (x y : X) : ENNReal := ⨅ (γ : ℝ → X) (_ : γ 0 = x) (_ : γ 1 = y)
    (_ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ (Icc (0 : ℝ) 1)), h.length γ
end
end LaughlinSurface
namespace LaughlinBerry
open LaughlinSurface

/-! ## Fluxes: closed one-forms -/
section
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
variable (X) in
/-- The fluxes: smooth closed real one-forms `a = c dz̄ + conj c dz`. They change the connection to `∇ - 2πi a`. -/
def closedForms : Submodule ℝ (OpenPartialHomeomorph X ℂ → ℂ → ℂ) where
  carrier := {c | (∀ χ, HolChart χ → ContDiffOn ℝ ∞ (c χ) χ.target) ∧
    (∀ χ χ', HolChart χ → HolChart χ' → ∀ x ∈ χ.source ∩ χ'.source,
      c χ (χ x) = c χ' (χ' x) * conj (deriv (fun z => χ' (χ.symm z)) (χ x))) ∧
    ∀ χ, HolChart χ → ∀ z ∈ χ.target, (dC (c χ) z).im = 0}
  zero_mem' := ⟨fun χ _ => contDiffOn_const, fun χ χ' _ _ x _ => (zero_mul _).symm, fun χ _ z _ => by
    change (dC (fun _ => (0 : ℂ)) z).im = 0; simp [dC]⟩
  add_mem' := fun {a b} ha hb => ⟨fun χ h => (ha.1 χ h).add (hb.1 χ h), fun χ χ' h h' x hx => by
      change a χ (χ x) + b χ (χ x) = (a χ' (χ' x) + b χ' (χ' x)) * _
      rw [ha.2.1 χ χ' h h' x hx, hb.2.1 χ χ' h h' x hx, add_mul], fun χ h z hz => by
      have h1 := ((ha.1 χ h).contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp)
      have h2 := ((hb.1 χ h).contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp)
      have h3 : dC (a χ + b χ) z = dC (a χ) z + dC (b χ) z := by
        simp only [dC, fderiv_add h1 h2, _root_.add_apply]; ring
      change (dC (a χ + b χ) z).im = 0
      rw [h3, add_im, ha.2.2 χ h z hz, hb.2.2 χ h z hz, add_zero]⟩
  smul_mem' := fun t a ha => ⟨fun χ h => (ha.1 χ h).const_smul t, fun χ χ' h h' x hx => by
      change t • a χ (χ x) = (t • a χ' (χ' x)) * _
      rw [ha.2.1 χ χ' h h' x hx, smul_mul_assoc], fun χ h z hz => by
      have h1 := ((ha.1 χ h).contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp)
      have h3 : dC (t • a χ) z = t • dC (a χ) z := by
        simp only [dC, fderiv_const_smul h1, _root_.smul_apply, real_smul]; ring
      change (dC (t • a χ) z).im = 0
      rw [h3, real_smul, im_ofReal_mul, ha.2.2 χ h z hz, mul_zero]⟩
/-- `a = df`. -/
def IsDiff (a : closedForms X) (f : X → ℝ) : Prop := SmoothFun f ∧ ∀ χ, HolChart χ → ∀ z ∈ χ.target,
    a.1 χ z = dbarC (fun ζ => (f (χ.symm ζ) : ℂ)) z
/-- `G` is a smooth function of modulus one with `dG = 2πi a G`. -/
def IsGauge (a : closedForms X) (G : X → ℂ) : Prop := (∀ x, ‖G x‖ = 1) ∧
  (∀ χ, HolChart χ → ContDiffOn ℝ ∞ (fun z => G (χ.symm z)) χ.target) ∧
  ∀ χ, HolChart χ → ∀ z ∈ χ.target, dbarC (fun ζ => G (χ.symm ζ)) z = 2 * Real.pi * I * a.1 χ z * G (χ.symm z)
/-- The value of the form at the point `x` on the tangent vector `ξ`, in the chart `χ`. -/
def formAt (a : closedForms X) (χ : OpenPartialHomeomorph X ℂ) (x : X) (ξ : ℂ) : ℝ := 2 * (conj (a.1 χ (χ x)) * ξ).re
/-- The density of `a ∧ b` with respect to the area form of `h`. If `a = c dz̄ + conj c dz` and
`b = c' dz̄ + conj c' dz` then `a ∧ b = 4 Im (conj c · c') dx ∧ dy`. -/
def wedge (h : SurfMetric X) (a b : closedForms X) (x : X) : ℝ :=
  4 * (conj (a.1 (chartAt ℂ x) (chartAt ℂ x x)) * b.1 (chartAt ℂ x) (chartAt ℂ x x)).im /
    h.dens (chartAt ℂ x) (chartAt ℂ x x)
/-- The pairing `∫ a ∧ b`, where `μ` is the area measure of `h`. -/
def pairing [MeasurableSpace X] (h : SurfMetric X) (μ : Measure X) (a b : closedForms X) : ℝ := ∫ x, wedge h a b x ∂μ
/-- A symplectic basis of integral closed one-forms, where `μ` is the area measure of `h`. A compact surface has one
exactly if its genus is `g` (standard, not proved here). The index runs first over the `aᵢ`, then over the `bᵢ`. -/
structure SympBasis [MeasurableSpace X] (h : SurfMetric X) (μ : Measure X) (g : ℕ) where
  e : Fin g ⊕ Fin g → closedForms X
  ab : ∀ i j, pairing h μ (e (.inl i)) (e (.inr j)) = if i = j then 1 else 0
  aa : ∀ i j, pairing h μ (e (.inl i)) (e (.inl j)) = 0
  bb : ∀ i j, pairing h μ (e (.inr i)) (e (.inr j)) = 0
  G : Fin g ⊕ Fin g → X → ℂ
  gauge : ∀ l, IsGauge (e l) (G l)
  span : ∀ c : closedForms X, ∃ (t : Fin g ⊕ Fin g → ℝ) (f : X → ℝ), IsDiff (c - ∑ l, t l • e l) f
end

/-! ## Fock representations -/
/-- A Fock representation over the one-particle space `E`. -/
structure FockRep (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] extends LaughlinGap.CAR E F where
  vac : F
  norm_vac : ‖vac‖ = 1
  a_vac : ∀ f, a f vac = 0
  /-- the products of creation operators applied to the vacuum span a dense subspace -/
  cyclic : (Submodule.span ℂ (Set.range fun l : List E =>
    (l.map fun f => ContinuousLinearMap.adjoint (a f)).prod vac)).topologicalClosure = ⊤
namespace FockRep
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep E F)
/-- The creation operator. -/
def cr (f : E) : F →L[ℂ] F := ContinuousLinearMap.adjoint (W.a f)
/-- The sector with `n` particles. -/
def sector (n : ℕ) : Submodule ℂ F :=
  (Submodule.span ℂ {ψ | ∃ l : List E, l.length = n ∧ ψ = (l.map W.cr).prod W.vac}).topologicalClosure
/-- The annihilation and creation operators of the vectors in `K`. -/
def gens (K : Submodule ℂ E) : Set (F →L[ℂ] F) := {B | ∃ f ∈ K, B = W.a f ∨ B = W.cr f}
/-- The bounded measurements of `K`: the von Neumann algebra (double commutant) generated by its field operators. -/
def fieldAlg (K : Submodule ℂ E) : Set (F →L[ℂ] F) := (W.gens K).centralizer.centralizer
/-- The second quantization of the matrix `m` in an orthonormal basis `e`: `∑ i j, m i j · (a (e i))* a (e j)`. -/
def quad {ι : Type} [Fintype ι] (e : ι → E) (m : ι → ι → ℂ) : F →L[ℂ] F := ∑ i, ∑ j, m i j • (W.cr (e i) * W.a (e j))
/-- `Γ` is the second quantization of the unitary `V`. -/
def IsLift (V : E ≃ₗᵢ[ℂ] E) (Γ : F ≃ₗᵢ[ℂ] F) : Prop := Γ W.vac = W.vac ∧ ∀ f ψ, Γ (W.a f ψ) = W.a (V f) (Γ ψ)
end FockRep
/-- The trace of the compression of `A` to a subspace `G` of finite dimension. -/
def trOn {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ F) [G.HasOrthogonalProjection] (A : F →L[ℂ] F) : ℂ :=
  LinearMap.trace ℂ G ((G.orthogonalProjection ∘L A ∘L G.subtypeL : G →L[ℂ] G) : G →ₗ[ℂ] G)

/-! ## Projected connections -/
section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- The curvature `F(u, v) = Φ [∂_u Φ, ∂_v Φ] Φ` of the projected connection, for differentiable `Φ`. -/
def curvature (Φ : V → F →L[ℂ] F) (p u v : V) : F →L[ℂ] F :=
  Φ p * (fderiv ℝ Φ p u * fderiv ℝ Φ p v - fderiv ℝ Φ p v * fderiv ℝ Φ p u) * Φ p
/-- `𝓕 = (i / 2π) F`. -/
def chern (Φ : V → F →L[ℂ] F) (p u v : V) : F →L[ℂ] F := (I / (2 * Real.pi)) • curvature Φ p u v
/-- Parallel transport for the projected connection along the path `p` over `[0, 1]`, which may have finitely many
corners: `ψ t` lies in the range of `p t`, and `p t (ψ' t) = 0`. -/
def IsParallel (p : ℝ → F →L[ℂ] F) (ψ : ℝ → F) : Prop :=
  ContinuousOn ψ (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, p t (ψ t) = ψ t) ∧
    ∃ S : Finset ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ S → ∃ ψ', HasDerivAt ψ ψ' t ∧ p t ψ' = 0
/-- The value of `tr 𝓕ᵐ / m!` on `2m` tangent vectors, indexed by `Fin m × Fin 2`, where the trace is taken on the
subspace `G`: it is `(2ᵐ m!)⁻¹ ∑ σ, sign σ · tr ∏ᵢ 𝓕(v σ(i,0), v σ(i,1))`. -/
def chernChar (G : Submodule ℂ F) [G.HasOrthogonalProjection] (m : ℕ)
    (𝓕 : Fin m × Fin 2 → Fin m × Fin 2 → F →L[ℂ] F) : ℂ :=
  (1 / (2 ^ m * m.factorial : ℂ)) * ∑ σ : Equiv.Perm (Fin m × Fin 2), (Equiv.Perm.sign σ : ℂ) *
    trOn G (List.ofFn fun i : Fin m => 𝓕 (σ (i, 0)) (σ (i, 1))).prod
/-- The value of `Θᵐ / m!` on `2m` tangent vectors, for a scalar two-form `Θ`. -/
def expForm (m : ℕ) (Θ : Fin m × Fin 2 → Fin m × Fin 2 → ℝ) : ℝ :=
  (1 / (2 ^ m * m.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin m × Fin 2), (Equiv.Perm.sign σ : ℝ) *
    ∏ i : Fin m, Θ (σ (i, 0)) (σ (i, 1))
/-- The symplectic form `∑ⱼ duⱼ ∧ dvⱼ` in the period coordinates of the fluxes. -/
def symp {g : ℕ} (c c' : Fin g ⊕ Fin g → ℝ) : ℝ := ∑ i, (c (.inl i) * c' (.inr i) - c (.inr i) * c' (.inl i))
end

/-! ## The ground space over the fluxes and the pins -/
/-- A Hermitian holomorphic line with a measure and a measurable choice of a trivialization at every point, with
finitely many values. -/
structure LineData (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] where
  E : HolLine X
  w : E.HermWeight
  ν : Measure X
  j : X → E.ι
  j_mem : ∀ x, x ∈ (E.chart (j x)).source
  j_meas : ∀ i, MeasurableSet (j ⁻¹' {i})
  j_fin : (Set.range j).Finite
/-- The divisor of the points `x i`. -/
def divisor {X : Type} {k : ℕ} (x : Fin k → X) : X →₀ ℕ := ∑ i, Finsupp.single (x i) 1
namespace LineData
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] (M : LineData X)
/-- The one-particle space: all square-integrable sections, in the measurable unit frame. -/
abbrev Space : Type := Lp ℂ 2 M.ν
/-- The components of a section in the measurable unit frame. -/
def flat (s : M.E.ι → X → ℂ) (x : X) : ℂ := (√(M.w.w (M.j x) x) : ℂ) * s (M.j x) x
/-- A smooth section that is holomorphic for the connection `∇ - 2πi a`. -/
def IsTwisted (a : closedForms X) (s : M.E.ι → X → ℂ) : Prop := M.E.IsSection s ∧ ∀ i, ∀ x ∈ (M.E.chart i).source,
    M.E.dbar s i x = 2 * Real.pi * I * a.1 (M.E.chart i) (M.E.chart i x) * s i x
/-- The section vanishes at the point `p` at least to the order `m`. -/
def VanishTo (s : M.E.ι → X → ℂ) (p : X) (m : ℕ) : Prop := (fun x => s (M.E.idx p) x) =O[𝓝 p]
    fun x => (M.E.chart (M.E.idx p) x - M.E.chart (M.E.idx p) p) ^ m
/-- The vector `f` of the one-particle space is given by a smooth section `s` of the lowest level at the flux `a`. -/
def Rep (a : closedForms X) (f : M.Space) (s : M.E.ι → X → ℂ) : Prop := M.IsTwisted a s ∧ f =ᵐ[M.ν] M.flat s
/-- The sections of the lowest level at the flux `a` that vanish on the divisor `D`, as a set. -/
def vanSet (a : closedForms X) (D : X →₀ ℕ) : Set M.Space := {f | ∃ s, M.Rep a f s ∧ ∀ p, M.VanishTo s p (D p)}
/-- The sections of the lowest level at the flux `a` that vanish on the divisor `D`: the holomorphic sections of
`𝓛(-D)` inside those of `𝓛`. -/
def Uvan (a : closedForms X) (D : X →₀ ℕ) : Submodule ℂ M.Space := Submodule.span ℂ (M.vanSet a D)
/-- The lowest level at the flux `a`. -/
def U (a : closedForms X) : Submodule ℂ M.Space := M.Uvan a 0
/-- The vectors `u₀`, `u₁` of the lowest level represent the value and the first derivative at `x`, in the
trivialization `i`. -/
def IsJet (a : closedForms X) (i : M.E.ι) (x : X) (u₀ u₁ : M.Space) : Prop :=
  u₀ ∈ M.U a ∧ u₁ ∈ M.U a ∧ ∀ f s, M.Rep a f s → ⟪u₀, f⟫_ℂ = s i x ∧
    ⟪u₁, f⟫_ℂ = dC (fun z => s i ((M.E.chart i).symm z)) (M.E.chart i x)
/-- The vector `k` of the lowest level represents the value at `x` in the unit frame: `⟪k, s⟫ = s(x)`. -/
def IsEval (a : closedForms X) (x : X) (k : M.Space) : Prop := k ∈ M.U a ∧ ∀ f s, M.Rep a f s → ⟪k, f⟫_ℂ = M.flat s x
/-- The vectors of the one-particle space that vanish almost everywhere outside `Z`. -/
def region (Z : Set X) : Submodule ℂ M.Space where
  carrier := {f | ∀ᵐ x ∂M.ν, x ∉ Z → f x = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 M.ν] with x hx _ using hx
  add_mem' := fun {f g} hf hg => by
    filter_upwards [hf, hg, Lp.coeFn_add f g] with x h1 h2 h3 hx
    rw [h3, Pi.add_apply, h1 hx, h2 hx, add_zero]
  smul_mem' := fun c f hf => by
    filter_upwards [hf, Lp.coeFn_smul c f] with x h1 h2 hx
    rw [h2, Pi.smul_apply, h1 hx, smul_zero]
/-- The degree of the line: the integral of its curvature divided by `2π`, where `μ` is the area measure of `h`. -/
def degree (h : SurfMetric X) (μ : Measure X) : ℝ := (∫ x, M.w.curv (M.E.idx x) (M.E.chart (M.E.idx x) x) /
    h.dens (M.E.chart (M.E.idx x)) (M.E.chart (M.E.idx x) x) ∂μ) / (2 * Real.pi)
/-- `V` is the multiplication of the sections by the function `G`. -/
def IsMul (G : X → ℂ) (V : M.Space ≃ₗᵢ[ℂ] M.Space) : Prop := ∀ f, V f =ᵐ[M.ν] fun x => G x * f x
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (W : FockRep M.Space F)
/-- The ground space: the states with `N` particles, all in the lowest level at the flux `a` and in the space of
sections that vanish on `D`, on which the interaction vanishes. The interaction is `2 ∫ B₀(x)* B₀(x) dμ(x)` with
`B₀(x) = a(u₁(x)) a(u₀(x))`, where `u₀(x)`, `u₁(x)` represent the value and the first derivative at `x` in a unit
frame. Another frame multiplies `B₀(x)` by a number, so the condition can be tested in every frame. -/
def ground (a : closedForms X) (D : X →₀ ℕ) (N : ℕ) : Submodule ℂ F where
  carrier := {ψ | ψ ∈ W.sector N ∧ (∀ f ∈ (M.Uvan a D)ᗮ, W.a f ψ = 0) ∧
    ∀ i, ∀ x ∈ (M.E.chart i).source, ∀ u₀ u₁, M.IsJet a i x u₀ u₁ → W.a u₁ (W.a u₀ ψ) = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun f _ => map_zero _, fun i x _ u₀ u₁ _ => by rw [map_zero, map_zero]⟩
  add_mem' := fun {ψ φ} h h' => ⟨Submodule.add_mem _ h.1 h'.1,
    fun f hf => by rw [map_add, h.2.1 f hf, h'.2.1 f hf, add_zero], fun i x hx u₀ u₁ hu => by
      rw [map_add, map_add, h.2.2 i x hx u₀ u₁ hu, h'.2.2 i x hx u₀ u₁ hu, add_zero]⟩
  smul_mem' := fun c ψ h => ⟨Submodule.smul_mem _ c h.1,
    fun f hf => by rw [map_smul, h.2.1 f hf, smul_zero], fun i x hx u₀ u₁ hu => by
      rw [map_smul, map_smul, h.2.2 i x hx u₀ u₁ hu, smul_zero]⟩
/-- The orthogonal projection to the ground space. -/
def P (a : closedForms X) (D : X →₀ ℕ) (N : ℕ) : F →L[ℂ] F := (M.ground W a D N).topologicalClosure.starProjection
/-- The trace of the compression of `A` to the ground space. -/
def tr (a : closedForms X) (D : X →₀ ℕ) (N : ℕ) (A : F →L[ℂ] F) : ℂ := trOn (M.ground W a D N).topologicalClosure A
/-- The ground projections in coordinates: `n` coordinates for the flux, in the directions `b`, and one complex
coordinate for each moving pin, in the holomorphic chart `χ j`. The pins of `Y` do not move. -/
def plot (N : ℕ) (a : closedForms X) {n k : ℕ} (b : Fin n → closedForms X)
    (χ : Fin k → OpenPartialHomeomorph X ℂ) (Y : X →₀ ℕ) :
    (Fin n → ℝ) × (Fin k → ℂ) → F →L[ℂ] F :=
  fun p => M.P W (a + ∑ i, p.1 i • b i) (divisor (fun j => (χ j).symm (p.2 j)) + Y) N
/-- Ground transport around the loop of fluxes `a + t b`, `0 ≤ t ≤ 1`, for a form `b` with integral periods and gauge
`G`. The endpoint is identified with the initial point by the inverse of the gauge: `ψ` is transported to `Γ φ`, where
`Γ` is the second quantization of the multiplication by `G`. -/
def Loop (N : ℕ) (a : closedForms X) (D : X →₀ ℕ) (b : closedForms X) (G : X → ℂ) (ψ φ : F) : Prop :=
  ∃ (c : ℝ → F) (V : M.Space ≃ₗᵢ[ℂ] M.Space) (Γ : F ≃ₗᵢ[ℂ] F),
    IsParallel (fun t => M.P W (a + t • b) D N) c ∧ c 0 = ψ ∧
    M.IsMul G V ∧ W.IsLift V Γ ∧ c 1 = Γ φ
/-- The Laughlin states for the exponent three: the antisymmetric holomorphic sections of `𝓛 ⊠ ... ⊠ 𝓛` over `Xᴺ`, for
the connection `∇ - 2πi a`, that vanish to third order along every diagonal. If one electron is at `x`, with
evaluation vector `k`, and the others but one are in any state `η`, the remaining electron has the wave function `φ`;
it vanishes at `x` to third order. -/
def laughlin (a : closedForms X) (N : ℕ) : Submodule ℂ F :=
  Submodule.span ℂ {ψ | ψ ∈ W.sector N ∧ (∀ f ∈ (M.U a)ᗮ, W.a f ψ = 0) ∧
    ∀ x k, M.IsEval a x k → ∀ (η : F) (φ : M.Space) s, M.Rep a φ s →
      (∀ f ∈ M.U a, ⟪f, φ⟫_ℂ = ⟪η, W.a f (W.a k ψ)⟫_ℂ) → M.VanishTo s x 3}
/-- The projections to the Laughlin states, in period coordinates for the flux. -/
def laughlinPlot (N : ℕ) (a : closedForms X) {ι : Type} [Fintype ι] (e : ι → closedForms X) : (ι → ℝ) → F →L[ℂ] F :=
  fun t => (M.laughlin W (a + ∑ l, t l • e l) N).topologicalClosure.starProjection
end LineData
/-- The number of electrons in `Z`, projected to the lowest level: `dΓ(B 1_Z B)` for an orthonormal basis `e` of the
lowest level. -/
def LineData.count {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    (M : LineData X) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F) (Z : Set X) {n : ℕ} (e : Fin n → M.Space) : F →L[ℂ] F :=
  W.quad e fun i j => ∫ x in Z, conj (e i x) * e j x ∂M.ν
/-- The reference surface: a compact connected surface with a complex structure, a symplectic basis of integral closed
one-forms, and a compatible metric of area `2π`. Its genus is `g`. The metric `h` serves to write integrals of
two-forms, and as a reference for the physical metric, which is a part of the magnetic line below. -/
structure RefSurface where
  (X : Type) [top : TopologicalSpace X] [t2 : T2Space X] [cpt : CompactSpace X] [conn : ConnectedSpace X]
  [cs : ChartedSpace ℂ X] [mf : IsManifold 𝓘(ℂ) ω X] [ms : MeasurableSpace X] [bs : BorelSpace X]
  (h : SurfMetric X) (area : Measure X) (isArea : h.IsArea area) (area_eq : area.real univ = 2 * Real.pi)
  (g : ℕ) (basis : SympBasis h area g)
attribute [instance] RefSurface.top RefSurface.t2 RefSurface.cpt RefSurface.conn RefSurface.cs
  RefSurface.mf RefSurface.ms RefSurface.bs
/-- A metric of area `2π` in the conformal class of the surface, with geometry bounded by `A` and comparable with the
reference metric up to the factor `A`, and a magnetic line on the surface dilated by the factor `L`: its curvature is
the physical area form `L² dA`, and the one-particle measure is `dμ = L² dA / 2π`. Every compact smooth family of
metrics in the conformal class has a common bound `A`. -/
structure MagLine (R : RefSurface) (A : ℝ) extends LineData R.X where
  (h : SurfMetric R.X) (area : Measure R.X) (isArea : h.IsArea area) (area_eq : area.real univ = 2 * Real.pi)
  geom : BoundedGeom A h area
  cmp : ∀ χ, HolChart χ → ∀ z ∈ χ.target, R.h.dens χ z ≤ A * h.dens χ z ∧ h.dens χ z ≤ A * R.h.dens χ z
  (L : ℝ) (L_pos : 0 < L)
  curv : w.CurvIn (h.scale (L ^ 2) (pow_pos L_pos 2)) 1 1
  ν_eq : ν = ENNReal.ofReal (L ^ 2 / (2 * Real.pi)) • area
/-- The filling of the ground space: `Q = L² = 3 (N + g - 1) + k`. -/
def MagLine.Filled {R : RefSurface} {A : ℝ} (M : MagLine R A) (N k : ℕ) : Prop :=
  M.L ^ 2 = 3 * ((N : ℝ) + R.g - 1) + k

/-! ## Product cycles and braids -/
section
variable {R : RefSurface} {A : ℝ}
/-- Closed forms that represent the pullbacks of the period differentials by the map `A` from the fluxes and the pins
to the flux of the line `𝓛(-D)`: `duᵢ - dsᵢ` and `dvᵢ - dtᵢ`. For the Abel-Jacobi coordinates of the pins,
`dsᵢ = ∑ⱼ bᵢ` and `dtᵢ = - ∑ⱼ aᵢ`, where the closed forms `aᵢ`, `bᵢ` of the basis are taken at the `j`-th pin. A
tangent vector has the period coordinates of the flux and one complex number for each pin, in the chart `χ j`. -/
def abelMap (R : RefSurface) {k : ℕ} (χ : Fin k → OpenPartialHomeomorph R.X ℂ) (x : Fin k → R.X)
    (v : (Fin R.g ⊕ Fin R.g → ℝ) × (Fin k → ℂ)) : Fin R.g ⊕ Fin R.g → ℝ
  | .inl i => v.1 (.inl i) - ∑ j, formAt (R.basis.e (.inr i)) (χ j) (x j) (v.2 j)
  | .inr i => v.1 (.inr i) + ∑ j, formAt (R.basis.e (.inl i)) (χ j) (x j) (v.2 j)
/-- The form `-N ∑ⱼ ηⱼ - A*θ / 3` on two tangent vectors, where `ηⱼ` is the area form of the `j`-th pin divided by the
total area `2π`. -/
def stateForm (R : RefSurface) (N : ℕ) {k : ℕ} (χ : Fin k → OpenPartialHomeomorph R.X ℂ)
    (x : Fin k → R.X) (v v' : (Fin R.g ⊕ Fin R.g → ℝ) × (Fin k → ℂ)) : ℝ :=
  -(N * ∑ j, R.h.dens (χ j) (χ j (x j)) * (conj (v.2 j) * v'.2 j).im / (2 * Real.pi)) -
    1 / 3 * symp (abelMap R χ x v) (abelMap R χ x v')
/-- The ground projections in the period coordinates of the flux and in coordinates for the pins. -/
def MagLine.basisPlot (M : MagLine R A) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (W : FockRep M.Space F) (N : ℕ) (a : closedForms R.X) {k : ℕ}
    (χ : Fin k → OpenPartialHomeomorph R.X ℂ) :
    (Fin R.g ⊕ Fin R.g → ℝ) × (Fin k → ℂ) → F →L[ℂ] F :=
  fun p => M.P W (a + ∑ l, p.1 l • R.basis.e l) (divisor fun j => (χ j).symm (p.2 j)) N
/-- The parameters of a product cycle in the space of the fluxes and `k` pins. The coordinates `t` run over a unit
cube. The pins with `free j` move over the whole surface, and the others along the periodic smooth paths `x j`, while
the flux moves along a path `c` that closes up modulo integral periods. -/
structure ProductCycle (R : RefSurface) (k : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  free : Fin k → Prop
  [dec : DecidablePred free]
  c : (ι → ℝ) → Fin R.g ⊕ Fin R.g → ℝ
  c_smooth : ContDiff ℝ ∞ c
  c_per : ∀ i l, ∃ n : ℤ, ∀ t, c (t + Pi.single i 1) l = c t l + n
  x : Fin k → (ι → ℝ) → R.X
  x_smooth : ∀ j, ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ℂ) ∞ (x j)
  x_per : ∀ j t i, x j (t + Pi.single i 1) = x j t
attribute [instance] ProductCycle.dec
namespace ProductCycle
variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (Z : ProductCycle R k ι)
/-- The pins of the cycle at the parameters `t` and `y`. -/
def pins (t : ι → ℝ) (y : {j // Z.free j} → R.X) (j : Fin k) : R.X :=
  if hj : Z.free j then y ⟨j, hj⟩ else Z.x j t
/-- The tangent vectors of the cycle, in the charts `chartAt` at the pins. -/
def tangent (t : ι → ℝ) (y : {j // Z.free j} → R.X) :
    ι ⊕ ({j // Z.free j} × Fin 2) → (Fin R.g ⊕ Fin R.g → ℝ) × (Fin k → ℂ)
  | .inl i => (fderiv ℝ Z.c t (Pi.single i 1), fun j => if Z.free j then 0 else
      fderiv ℝ (fun t' => chartAt ℂ (Z.x j t) (Z.x j t')) t (Pi.single i 1))
  | .inr (j, d) => (0, Pi.single j.1 (if d = 0 then 1 else I))
/-- The integral over the cycle of a form, given by its values on the tangent vectors. -/
def integral (f : (ι → ℝ) → ({j // Z.free j} → R.X) → ℂ) : ℂ :=
  ∫ t in Icc (0 : ι → ℝ) 1, ∫ y, f t y / ∏ j, R.h.dens (chartAt ℂ (y j)) (chartAt ℂ (y j) (y j))
    ∂(Measure.pi fun _ : {j // Z.free j} => R.area)
end ProductCycle
/-- A braid of `n` strands in the unit disc: continuous paths of bounded speed with finitely many corners that never
meet and that end at the initial points, in any order. -/
structure Braid (n : ℕ) where
  x : Fin n → ℝ → ℂ
  cont : ∀ i, ContinuousOn (x i) (Icc 0 1)
  corners : Finset ℝ
  smooth : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ corners → ContDiffAt ℝ ∞ (x i) t
  bdd : ∃ B, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ corners → ‖deriv (x i) t‖ ≤ B
  mem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, x i t ∈ Metric.ball (0 : ℂ) 1
  sep : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective fun i => x i t
  perm : ∃ σ : Equiv.Perm (Fin n), ∀ i, x i 1 = x (σ i) 0
/-- The signed exponent of a braid: the winding number of `∏ i < j, (x i - x j)²` around zero. A counterclockwise half
turn of a pair has the exponent one. -/
def Braid.HasExponent {n : ℕ} (β : Braid n) (b : ℤ) : Prop := ∃ φ : ℝ → ℂ, ContinuousOn φ (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∏ i, ∏ j ∈ Finset.Ioi i, (β.x i t - β.x j t) ^ 2 = exp (φ t)) ∧
    φ 1 - φ 0 = 2 * Real.pi * I * b
/-- The winding number of the closed path `γ` around the point `y`. -/
def HasWinding (γ : ℝ → ℂ) (y : ℂ) (n : ℤ) : Prop :=
  ∃ φ : ℝ → ℂ, ContinuousOn φ (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, γ t - y = exp (φ t)) ∧ φ 1 - φ 0 = 2 * Real.pi * I * n
/-- `α` is a primitive, in the unit disc, of the normalized trace curvature `(i / 2πr) tr F` of one moving pin in the
disc `χ`, with the other pins fixed at `Z`. -/
def MagLine.IsCalibration (M : MagLine R A) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (W : FockRep M.Space F) (N : ℕ) (a : closedForms R.X)
    (χ : OpenPartialHomeomorph R.X ℂ) (Z : R.X →₀ ℕ) (α : ℂ → ℂ →L[ℝ] ℝ) : Prop :=
  ContDiffOn ℝ 1 α (Metric.ball 0 1) ∧ ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ((fderiv ℝ α ζ 1 I - fderiv ℝ α ζ I 1 : ℝ) : ℂ) =
      M.tr W a (Finsupp.single (χ.symm ζ) 1 + Z) N
        (chern (fun ζ => M.P W a (Finsupp.single (χ.symm ζ) 1 + Z) N) ζ 1 I) / 3 ^ R.g
end

/-! ## The two outside results -/
/-- **The Laughlin bundle over the Picard torus**: S. Klevtsov and D. Zvonkine, *The Chern character of the Laughlin
vector bundle in the Fractional Quantum Hall Effect*, arXiv:2506.20363, Theorems 1 and 2 with `b = 3`. Let `𝓛` have
degree `d` on a surface of genus `g`, let `N > 2g - 1` and `p = d - 3 (N + g - 1)`.

* For `p = 0` the Laughlin states form a smooth vector bundle `V` of rank `3ᵍ` over the torus of flat twists, with
  `ch V = 3ᵍ exp(-θ / 3)`.
* For `p = -1` and `N > g` there are no Laughlin states. (The theorems ask for `p > -(N - g + 1)`.)

The Chern character is written with the curvature of the projected connection, as integrals over the coordinate tori
of period coordinates for the flux: `2m` coordinates `I` run over a unit cube, and the others are fixed. The twists
are the connections `∇ - 2πi a`. Two that differ by a form with integral periods are related by a gauge
transformation, so the integrand is periodic, and `θ = ∑ⱼ duⱼ ∧ dvⱼ`. The fibre at a line is the space of its Laughlin
states, because the higher direct images vanish. The inner product comes from the metric of the line and any measure
with a smooth density `ρ ≥ 0` with at most finitely many zeros; the Chern character does not depend on it. -/
def KlevtsovZvonkine : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
    (h : SurfMetric X) (μ : Measure X) (_ : h.IsArea μ) (g : ℕ) (B : SympBasis h μ g)
    (M : LineData X) (ρ : X → ℝ) (_ : SmoothFun ρ) (_ : ∀ x, 0 ≤ ρ x) (_ : {x | ρ x = 0}.Finite)
    (_ : M.ν = μ.withDensity fun x => ENNReal.ofReal (ρ x))
    (N : ℕ) (_ : 2 * (g : ℤ) - 1 < N)
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F),
    (M.degree h μ = 3 * ((N : ℝ) + g - 1) → ∀ a : closedForms X, Module.finrank ℂ (M.laughlin W a N) = 3 ^ g ∧
        ContDiff ℝ ∞ (M.laughlinPlot W N a B.e) ∧
        ∀ (m : ℕ) (I : Fin m × Fin 2 → Fin g ⊕ Fin g), Function.Injective I → ∫ t : Fin m × Fin 2 → ℝ in Icc 0 1,
            chernChar (M.laughlin W (a + ∑ q, t q • B.e (I q)) N).topologicalClosure m (fun q q' =>
              chern (M.laughlinPlot W N a B.e) (∑ r, t r • Pi.single (I r) 1)
                (Pi.single (I q) 1) (Pi.single (I q') 1)) =
          (3 : ℂ) ^ g * expForm m (fun q q' => -(1 / 3) * symp (Pi.single (I q) 1) (Pi.single (I q') 1))) ∧
    (M.degree h μ = 3 * ((N : ℝ) + g - 1) - 1 → g < N → ∀ a : closedForms X, M.laughlin W a N = ⊥)
/-- **Uniformization in genus one**: a compact Riemann surface of genus one is the quotient of `ℂ` by a lattice (O.
Forster, *Lectures on Riemann Surfaces*, Theorem 21.10). The quotient map `π` is holomorphic with a nonvanishing
derivative in every chart, and its fibres are the classes of the lattice spanned by `ω₁` and `ω₂`. -/
def TorusUniformization : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
    (h : SurfMetric X) (μ : Measure X) (_ : h.IsArea μ) (_ : SympBasis h μ 1),
    ∃ (π : ℂ → X) (ω₁ ω₂ : ℂ), LinearIndependent ℝ ![ω₁, ω₂] ∧ Continuous π ∧
      Function.Surjective π ∧ (∀ z z', π z = π z' ↔ ∃ m n : ℤ, z' = z + m * ω₁ + n * ω₂) ∧
      ∀ χ, HolChart χ → ∀ z, π z ∈ χ.source → DifferentiableAt ℂ (fun ζ => χ (π ζ)) z ∧ deriv (fun ζ => χ (π ζ)) z ≠ 0
end LaughlinBerry

/-! ## The compared theorems

An error is rapidly small if for every `m` it is at most `C / L ^ m` for all `L ≥ L₀`, where `C` and `L₀` do not
depend on the metric (for a fixed `A`), the line, the flux and the pins. -/

namespace LaughlinSurface

open Filter

/-- **The gap for magnetic lines** (Theorem 3.1): `H² ≥ H / 25` on the whole Fock space, for all `L ≥ L₀`, with one
threshold for all surfaces of geometry bounded by `A` and all lines of curvature equal to the physical area form. -/
theorem magnetic_gap (A : ℝ) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ S : SurfaceModel A, L₀ ≤ S.L → S.Near 0 →
      ∀ ψ : S.F, (1 / 25) * (⟪ψ, S.H ψ⟫_ℂ).re ≤ ‖S.H ψ‖ ^ 2 := by sorry

/-- **The gap along sequences of auxiliary metrics** (Theorem 3.1): if the geometry of the surfaces is bounded by one
`A`, `L → ∞`, and the curvature divided by the physical area form tends to one uniformly, then `H² ≥ H / 25` holds
eventually. -/
theorem eventual_gap {A : ℝ} (S : ℕ → SurfaceModel A) (δ : ℕ → ℝ)
    (hL : Tendsto (fun n => (S n).L) atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (hS : ∀ n, (S n).Near (δ n)) :
    ∀ᶠ n in atTop, ∀ ψ : (S n).F, (1 / 25) * (⟪ψ, (S n).H ψ⟫_ℂ).re ≤ ‖(S n).H ψ‖ ^ 2 := by sorry

end LaughlinSurface

namespace LaughlinBerry

open LaughlinSurface

/-- **The gap with pins** (Theorem 5.1). For magnetic lines, with one constant `γ` and one threshold for all surfaces
of geometry bounded by `A`, all lines and all divisors `D` of degree `k`: `H_D² ≥ γ H_D`. For points with pairwise
physical distance at least `s`, normalized evaluation vectors `e i` exist, and the same holds with the sum of their
occupations in place of `dΓ(Π_D)`. -/
theorem pins_gap (A : ℝ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ γ L₀ : ℝ, 0 < γ ∧ 1 ≤ L₀ ∧ ∀ S : SurfaceModel A, L₀ ≤ S.L → S.Near 0 →
      (∀ D : S.X →₀ ℕ, D.degree = k → ∀ ψ : S.F, γ * (⟪ψ, S.HPin D ψ⟫_ℂ).re ≤ ‖S.HPin D ψ‖ ^ 2) ∧
      ∀ p : Fin k → S.X, (∀ i j, i ≠ j → ENNReal.ofReal s ≤ (S.h.scale (S.L ^ 2) S.L_pos).riemDist (p i) (p j)) →
        (∃ e : Fin k → S.U, ∀ i, S.IsEval (p i) (e i)) ∧
        ∀ e : Fin k → S.U, (∀ i, S.IsEval (p i) (e i)) → ∀ ψ : S.F, γ * (⟪ψ, S.HOcc e ψ⟫_ℂ).re ≤ ‖S.HOcc e ψ‖ ^ 2 := by sorry

/-- **The ground states as a bundle over fluxes and pins** (Proposition 6.1). At the filling `L² = 3 (N + g - 1) + k`
and for `N > 2g - 1`:

1. the ground space has dimension `3ᵍ` for all fluxes and all pins, also when pins coincide;
2. the ground projection depends smoothly on the period coordinates of the flux and on the ordered pins, also through
   collisions;
3. for fixed flux it is a holomorphic subbundle of the constant Hilbert space: near every configuration there is a
   holomorphic frame. The frame depends only on the divisor of the pins, so the bundle comes from the symmetric
   product. The connection `P d` is its Chern connection: it is compatible with the inner product and its `(0,1)` part
   is `∂̄`;
4. `ch / 3ᵍ = exp (-N ∑ⱼ ηⱼ - A*θ / 3)`, tested on all product cycles (that they generate the homology is not proved
   here);
5. the integral of `(i/2π) tr F / 3ᵍ` over the positions of one pin is `-N - g/3`;
6. over the torus of fluxes alone, the normalized Chern character is `exp (-θ / 3)`. -/
theorem state_bundle (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ) (M : MagLine R A) (N : ℕ)
    (hN : 2 * (R.g : ℤ) - 1 < N) (hQ : M.Filled N k)
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F) (a : closedForms R.X) :
    (∀ D : R.X →₀ ℕ, D.degree = k → Module.finrank ℂ (M.ground W a D N) = 3 ^ R.g) ∧
    (∀ χ : Fin k → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) →
      ContDiffOn ℝ ∞ (M.basisPlot W N a χ) (univ ×ˢ univ.pi fun j => (χ j).target)) ∧
    (∀ χ : Fin k → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) →
      let Φ : (Fin k → ℂ) → F →L[ℂ] F := fun ζ => M.basisPlot W N a χ (0, ζ)
      (∀ ζ₀ ∈ univ.pi fun j => (χ j).target, ∃ (O : Set (Fin k → ℂ)) (s : Fin (3 ^ R.g) → (Fin k → ℂ) → F),
        IsOpen O ∧ ζ₀ ∈ O ∧ (∀ i, DifferentiableOn ℂ (s i) O) ∧
        (∀ ζ ∈ O, LinearIndependent ℂ (fun i => s i ζ) ∧ ∀ i, Φ ζ (s i ζ) = s i ζ) ∧
        ∀ ζ ∈ O, ∀ ζ' ∈ O, divisor (fun j => (χ j).symm (ζ j)) = divisor (fun j => (χ j).symm (ζ' j)) →
          ∀ i, s i ζ = s i ζ') ∧
      ∀ O : Set (Fin k → ℂ), IsOpen O → O ⊆ univ.pi (fun j => (χ j).target) →
        ∀ s s' : (Fin k → ℂ) → F, ContDiffOn ℝ 1 s O → ContDiffOn ℝ 1 s' O →
          (∀ ζ ∈ O, Φ ζ (s ζ) = s ζ) → (∀ ζ ∈ O, Φ ζ (s' ζ) = s' ζ) → ∀ ζ ∈ O, ∀ v,
            fderiv ℝ (fun ζ => ⟪s ζ, s' ζ⟫_ℂ) ζ v = ⟪Φ ζ (fderiv ℝ s ζ v), s' ζ⟫_ℂ + ⟪s ζ, Φ ζ (fderiv ℝ s' ζ v)⟫_ℂ ∧
            Φ ζ (fderiv ℝ s ζ v + I • fderiv ℝ s ζ (I • v)) = fderiv ℝ s ζ v + I • fderiv ℝ s ζ (I • v)) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Z : ProductCycle R k ι) (m : ℕ)
      (q : Fin m × Fin 2 ≃ ι ⊕ ({j // Z.free j} × Fin 2)),
      Z.integral (fun t y =>
        let x := Z.pins t y
        let χ : Fin k → OpenPartialHomeomorph R.X ℂ := fun j => chartAt ℂ (x j)
        chernChar (M.ground W (a + ∑ l, Z.c t l • R.basis.e l) (divisor x) N).topologicalClosure m
          fun i i' => chern (M.basisPlot W N a χ) (Z.c t, fun j => χ j (x j))
            (Z.tangent t y (q i)) (Z.tangent t y (q i'))) =
      (3 : ℂ) ^ R.g * Z.integral (fun t y =>
        let x := Z.pins t y
        let χ : Fin k → OpenPartialHomeomorph R.X ℂ := fun j => chartAt ℂ (x j)
        (expForm m fun i i' => stateForm R N χ x (Z.tangent t y (q i)) (Z.tangent t y (q i')) : ℝ))) ∧
    (∀ (j : Fin k) (x : Fin k → R.X), ∫ y, M.tr W a (divisor (Function.update x j y)) N
        (chern (M.basisPlot W N a fun l => chartAt ℂ (Function.update x j y l))
          (0, fun l => chartAt ℂ (Function.update x j y l) (Function.update x j y l))
          (0, Pi.single j 1) (0, Pi.single j I)) / (3 ^ R.g * R.h.dens (chartAt ℂ y) (chartAt ℂ y y))
        ∂R.area = -(N : ℂ) - R.g / 3) ∧
    ∀ (D : R.X →₀ ℕ), D.degree = k → ∀ (m : ℕ) (I' : Fin m × Fin 2 → Fin R.g ⊕ Fin R.g), Function.Injective I' →
      ∫ t : Fin m × Fin 2 → ℝ in Icc 0 1,
        chernChar (M.ground W (a + ∑ q, t q • R.basis.e (I' q)) D N).topologicalClosure m (fun q q' =>
          chern (fun c : Fin R.g ⊕ Fin R.g → ℝ => M.P W (a + ∑ l, c l • R.basis.e l) D N)
            (∑ r, t r • Pi.single (I' r) 1) (Pi.single (I' q) 1) (Pi.single (I' q') 1)) =
      (3 : ℂ) ^ R.g * expForm m (fun q q' => -(1 / 3) * symp (Pi.single (I' q) 1) (Pi.single (I' q') 1)) := by sorry

/-- **Protection on discs** (Proposition 8.1). Let `K` be a compact subset of a coordinate disc of the reference
surface. At the filling `L² = 3 (N + g - 1) + k`, for every bounded measurement `A₀` in `K`, the compression to the
ground space is its normalized trace, up to a rapidly small error, uniformly in the lines, the fluxes and the pins. -/
theorem protection (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
    (R : RefSurface) (A : ℝ) (k : ℕ) (χ : OpenPartialHomeomorph R.X ℂ) (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) (K : Set R.X) (hK : IsCompact K) (hKχ : K ⊆ χ.source) (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (D : R.X →₀ ℕ), D.degree = k →
      ∀ A₀ ∈ W.fieldAlg (M.region K), ‖M.P W a D N * A₀ * M.P W a D N - (M.tr W a D N A₀ / 3 ^ R.g) • M.P W a D N‖ ≤
          C / M.L ^ m * ‖A₀‖ := by sorry

/-- **The curvature** (Proposition 8.2), at the filling `L² = 3 (N + g - 1) + k`. The fluxes move in the directions of
the closed forms `b i`, and each pin moves in a compact part `K j` of a chart `χ j`. The ground projection `Φ` is
smooth, and up to rapidly small errors:

1. the curvature is a scalar for all pairs of directions, also where pins coincide;
2. for two fluxes, `(i/2π) F(b, b') = -(1/3) ∫ b ∧ b'`;
3. for two pins in disjoint compact sets the curvature vanishes;
4. if a pin moves in a compact set that is disjoint from `K'`, the covariant derivative of `P n_c P` vanishes for
   `c ∈ K'`, where `n_c` is the occupation of the normalized evaluation at `c`. -/
theorem response (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
    (R : RefSurface) (A : ℝ) (k n : ℕ) (b : Fin n → closedForms R.X) (χ : Fin k → OpenPartialHomeomorph R.X ℂ)
    (hχ : ∀ j, HolChart (χ j)) (K : Fin k → Set ℂ) (hK : ∀ j, IsCompact (K j))
    (hKχ : ∀ j, K j ⊆ (χ j).target) (K' : Set R.X) (hK' : IsCompact K') (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (ζ : Fin k → ℂ), (∀ j, ζ j ∈ K j) →
      let D := divisor fun j => (χ j).symm (ζ j)
      let Φ := M.plot W N a b χ 0
      ContDiffAt ℝ ∞ Φ (0, ζ) ∧ (∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖curvature Φ (0, ζ) u v -
        (M.tr W a D N (curvature Φ (0, ζ) u v) / 3 ^ R.g) • M.P W a D N‖ ≤ C / M.L ^ m) ∧
      (∀ i i', ‖chern Φ (0, ζ) (Pi.single i 1, 0) (Pi.single i' 1, 0) +
        ((1 / 3 * pairing R.h R.area (b i) (b i') : ℝ) : ℂ) • M.P W a D N‖ ≤ C / M.L ^ m) ∧
      (∀ j l, Disjoint ((χ j).symm '' K j) ((χ l).symm '' K l) → ∀ ξ ξ' : ℂ, ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 →
        ‖curvature Φ (0, ζ) (0, Pi.single j ξ) (0, Pi.single l ξ')‖ ≤ C / M.L ^ m) ∧
      ∀ j, Disjoint ((χ j).symm '' K j) K' → ∀ c ∈ K', ∀ e : M.Space, M.IsEval a c e → ∀ ξ : ℂ, ‖ξ‖ ≤ 1 →
        ‖Φ (0, ζ) * fderiv ℝ (fun p => Φ p * (W.cr ((‖e‖⁻¹ : ℂ) • e) * W.a ((‖e‖⁻¹ : ℂ) • e)) * Φ p)
          (0, ζ) (0, Pi.single j ξ) * Φ (0, ζ)‖ ≤ C / M.L ^ m := by sorry

/-- **The commutator of two flux loops** (Proposition 8.2, the relation for flux loops), at the filling
`L² = 3 (N + g - 1) + k`. For closed forms `b`, `b'` with integral periods, the transports `U_b`, `U_b'` of the ground
space around the two loops satisfy `U_b U_b' = exp (2πi/3 · ∫ b ∧ b') U_b' U_b` up to a rapidly small error. -/
theorem flux_loops (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
    (R : RefSurface) (A : ℝ) (k : ℕ) (b b' : closedForms R.X) (G G' : R.X → ℂ) (hG : IsGauge b G)
    (hG' : IsGauge b' G') (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (D : R.X →₀ ℕ), D.degree = k →
      ∀ ψ ∈ M.ground W a D N, ∃ φ₁ φ₂ φ₁₂ φ₂₁ : F, M.Loop W N a D b G ψ φ₁ ∧ M.Loop W N a D b' G' φ₁ φ₂₁ ∧
        M.Loop W N a D b' G' ψ φ₂ ∧ M.Loop W N a D b G φ₂ φ₁₂ ∧
        ‖φ₁₂ - exp (2 * Real.pi * I * pairing R.h R.area b b' / 3) • φ₂₁‖ ≤ C / M.L ^ m * ‖ψ‖ := by sorry

/-- **The flux loops act irreducibly** (Section 8): at the filling `L² = 3 (N + g - 1) + k` and for large `L`, a
subspace of the ground space that the transports around all loops of the symplectic basis preserve is zero or the
whole ground space. -/
theorem flux_irreducible (KZ : KlevtsovZvonkine) (TU : TorusUniformization) (R : RefSurface) (A : ℝ) (k : ℕ) :
    ∃ L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (D : R.X →₀ ℕ), D.degree = k →
      ∀ S ≤ M.ground W a D N, (∀ l, ∀ ψ ∈ S, ∀ φ, M.Loop W N a D (R.basis.e l) (R.basis.G l) ψ φ → φ ∈ S) →
          S = ⊥ ∨ S = M.ground W a D N := by sorry

/-- **Braiding** (Theorem 9.3), at the filling `L² = 3 (N + g - 1) + k`. Let `n` of the `k` pins move along a fixed
braid in a coordinate disc of the reference surface, with exponent `b`, while the others are fixed at `Y` outside of
the disc. The transport of the ground space is `exp (iπ b / 3)` times the factor `exp (2πi ∑ᵢ ∫ α)` of the moving
pins, up to a rapidly small error. The factor is calibrated with a single pin that moves in the disc while the `k - 1`
other pins are at any fixed places `Z` outside. -/
theorem braiding (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
    (R : RefSurface) (A : ℝ) (k n : ℕ) (χ : OpenPartialHomeomorph R.X ℂ) (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) (β : Braid n) (b : ℤ) (hb : β.HasExponent b) (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (Y Z : R.X →₀ ℕ), n + Y.degree = k →
      1 + Z.degree = k → (∀ q ∈ Y.support, q ∉ χ.source) → (∀ q ∈ Z.support, q ∉ χ.source) →
      ∃ α, M.IsCalibration W N a χ Z α ∧
      ∀ α, M.IsCalibration W N a χ Z α →
      ∀ ψ₀ ∈ M.ground W a (divisor (fun i => χ.symm (β.x i 0)) + Y) N, ∃ ψ : ℝ → F, ψ 0 = ψ₀ ∧
        IsParallel (fun t => M.P W a (divisor (fun i => χ.symm (β.x i t)) + Y) N) ψ ∧
        ‖ψ 1 - (exp (I * Real.pi * b / 3) *
          exp (2 * Real.pi * I * ∑ i, ∫ t in (0 : ℝ)..1, α (β.x i t) (deriv (β.x i) t))) • ψ₀‖ ≤ C / M.L ^ m * ‖ψ₀‖ := by sorry

/-- **A circuit around a second pin** (Theorem 9.3, last statement), at the filling `L² = 3 (N + g - 1) + k`. One pin
runs along a closed path `γ` in a coordinate disc, a second pin rests in the disc at `y₀` or at `y₁`, in two compact
sets that `γ` does not meet, and all other pins rest outside of the disc. If the winding number of `γ` is larger by
one around the points of `K₁` than around those of `K₀`, the scalar of the transport is multiplied by `exp (2πi / 3)`,
up to a rapidly small error. -/
theorem circuit (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
    (R : RefSurface) (A : ℝ) (k : ℕ) (χ : OpenPartialHomeomorph R.X ℂ) (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) (γ : Braid 1) (K₀ K₁ : Set ℂ) (hK₀ : IsCompact K₀)
    (hK₁ : IsCompact K₁) (hKb₀ : K₀ ⊆ Metric.ball 0 1) (hKb₁ : K₁ ⊆ Metric.ball 0 1) (n : ℤ)
    (h₀ : ∀ y ∈ K₀, HasWinding (γ.x 0) y n) (h₁ : ∀ y ∈ K₁, HasWinding (γ.x 0) y (n + 1)) (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (Y : R.X →₀ ℕ), 2 + Y.degree = k →
      (∀ q ∈ Y.support, q ∉ χ.source) → ∀ y₀ ∈ K₀, ∀ y₁ ∈ K₁,
      let path (y : ℂ) (t : ℝ) : F →L[ℂ] F :=
        M.P W a (Finsupp.single (χ.symm (γ.x 0 t)) 1 + Finsupp.single (χ.symm y) 1 + Y) N
      ∃ z : ℂ, ‖z‖ = 1 ∧ (∀ ψ, IsParallel (path y₀) ψ → ‖ψ 1 - z • ψ 0‖ ≤ C / M.L ^ m * ‖ψ 0‖) ∧
        ∀ ψ, IsParallel (path y₁) ψ → ‖ψ 1 - (exp (2 * Real.pi * I / 3) * z) • ψ 0‖ ≤ C / M.L ^ m * ‖ψ 0‖ := by sorry

/-- **The charge of one pin** (Corollary 10.1), at the filling `L² = 3 (N + g - 1) + k`. Let `Z` be a disc of the
reference surface, or any measurable set. One pin moves from `x` in the interior of `Z` to `x'` in the exterior, and
the other pins `Y` are in the exterior. All these places are in fixed compact sets, and `x` and `x'` stay away from
`Y`. Then the number of electrons in `Z`, in any normalized ground states, grows by `1/3` up to a rapidly small error.
The operator `M.count` does not depend on the orthonormal basis `e`. -/
theorem charge (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
    (R : RefSurface) (A : ℝ) (k : ℕ) (Z : Set R.X) (hZ : MeasurableSet Z) (K K₁ K₂ : Set R.X)
    (hK : IsCompact K) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hKZ : K ⊆ interior Z)
    (hK₁Z : K₁ ⊆ (closure Z)ᶜ) (hK₂Z : K₂ ⊆ (closure Z)ᶜ) (hd : Disjoint K₁ K₂) (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (x x' : R.X) (Y : R.X →₀ ℕ),
      x ∈ K → x' ∈ K₁ → (∀ q ∈ Y.support, q ∈ K₂) → 1 + Y.degree = k →
      ∃ (n : ℕ) (e : OrthonormalBasis (Fin n) ℂ (M.U a)),
        ∀ ψ ∈ M.ground W a (Finsupp.single x 1 + Y) N, ∀ ψ' ∈ M.ground W a (Finsupp.single x' 1 + Y) N,
          ‖ψ‖ = 1 → ‖ψ'‖ = 1 →
          ‖⟪ψ', M.count W Z (fun i => (e i : M.Space)) ψ'⟫_ℂ -
            ⟪ψ, M.count W Z (fun i => (e i : M.Space)) ψ⟫_ℂ - 1 / 3‖ ≤ C / M.L ^ m := by sorry

end LaughlinBerry
