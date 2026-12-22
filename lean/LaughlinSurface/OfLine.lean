-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Square
public import LaughlinSurface.Local
public import LaughlinGap.Pair
public import LaughlinDefs
public import LaughlinSurface.GeomDist
public import LaughlinGap.FockSpace

@[expose] public section

/-!
# The model of a line

Every Hermitian holomorphic line over a surface of bounded geometry, with bounded curvature, gives a
model: the Hilbert spaces are the spaces of its holomorphic sections, the pair map is the Wronskian,
and the Fock space is the exterior algebra.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

namespace OfLine

/-- Multiplying a metric by a constant does not change `Δ log` of its density. -/
lemma laplacian_log_scale {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (h : SurfMetric X) {t : ℝ} (ht : 0 < t)
    {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c) {z : ℂ} (hz : z ∈ c.target) :
    Laplacian.laplacian (fun ζ => Real.log ((h.scale t ht).dens c ζ)) z =
      Laplacian.laplacian (fun ζ => Real.log (h.dens c ζ)) z := by
  have hlog : ContDiffAt ℝ 2 (fun ζ => Real.log (h.dens c ζ)) z :=
    ((h.contDiffAt hc hz).log (h.pos _ hc z hz).ne').of_le (by simp)
  have hev : (fun ζ => Real.log ((h.scale t ht).dens c ζ)) =ᶠ[𝓝 z]
      (fun ζ => Real.log (h.dens c ζ)) + fun _ => Real.log t := by
    filter_upwards [c.open_target.mem_nhds hz] with ζ hζ
    simp only [SurfMetric.scale, Pi.add_apply]
    rw [Real.log_mul ht.ne' (h.pos _ hc ζ hζ).ne', add_comm]
  have h0 : Laplacian.laplacian (fun _ : ℂ => Real.log t) z = 0 := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp [iteratedFDeriv_two_apply]
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
    hlog.laplacian_add contDiffAt_const, h0, add_zero]

section wronskian

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}

/-- The pair map is antisymmetric. -/
lemma wronskian_swap (s t : E.ι → X → ℂ) :
    HolLine.wronskian s t = -HolLine.wronskian t s := by
  funext i x
  rw [Pi.neg_apply, Pi.neg_apply]
  by_cases hx : x ∈ (E.chart i).source
  · rw [HolLine.wronskian_of_mem s t hx, HolLine.wronskian_of_mem t s hx, neg_sub]
  · rw [HolLine.wronskian_of_notMem s t hx, HolLine.wronskian_of_notMem t s hx, neg_zero]

/-- The pair map is additive in the second section. -/
lemma wronskian_add_right (s : E.ι → X → ℂ) {t t' : E.ι → X → ℂ} (ht : E.IsHol t)
    (ht' : E.IsHol t') :
    HolLine.wronskian s (t + t') = HolLine.wronskian s t + HolLine.wronskian s t' := by
  funext i x
  rw [Pi.add_apply, Pi.add_apply]
  by_cases hx : x ∈ (E.chart i).source
  · have h1 : deriv (fun z => (t + t') i ((E.chart i).symm z)) (E.chart i x) =
        deriv (fun z => t i ((E.chart i).symm z)) (E.chart i x) +
          deriv (fun z => t' i ((E.chart i).symm z)) (E.chart i x) :=
      deriv_add (ht.differentiableAt hx) (ht'.differentiableAt hx)
    rw [HolLine.wronskian_of_mem _ _ hx, HolLine.wronskian_of_mem _ _ hx,
      HolLine.wronskian_of_mem _ _ hx, h1, Pi.add_apply, Pi.add_apply]
    ring
  · rw [HolLine.wronskian_of_notMem _ _ hx, HolLine.wronskian_of_notMem _ _ hx,
      HolLine.wronskian_of_notMem _ _ hx, add_zero]

/-- The pair map is homogeneous in the second section. -/
lemma wronskian_smul_right (s : E.ι → X → ℂ) (a : ℂ) {t : E.ι → X → ℂ} (ht : E.IsHol t) :
    HolLine.wronskian s (a • t) = a • HolLine.wronskian s t := by
  funext i x
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ (E.chart i).source
  · have h1 : deriv (fun z => (a • t) i ((E.chart i).symm z)) (E.chart i x) =
        a * deriv (fun z => t i ((E.chart i).symm z)) (E.chart i x) :=
      deriv_const_mul a (ht.differentiableAt hx)
    rw [HolLine.wronskian_of_mem _ _ hx, HolLine.wronskian_of_mem _ _ hx, h1, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  · rw [HolLine.wronskian_of_notMem _ _ hx, HolLine.wronskian_of_notMem _ _ hx, mul_zero]

/-- The pair map is additive in the first section. -/
lemma wronskian_add_left {s s' : E.ι → X → ℂ} (t : E.ι → X → ℂ) (hs : E.IsHol s)
    (hs' : E.IsHol s') :
    HolLine.wronskian (s + s') t = HolLine.wronskian s t + HolLine.wronskian s' t := by
  rw [wronskian_swap, wronskian_add_right t hs hs', wronskian_swap s, wronskian_swap s', neg_add]

/-- The pair map is homogeneous in the first section. -/
lemma wronskian_smul_left (a : ℂ) {s : E.ι → X → ℂ} (t : E.ι → X → ℂ) (hs : E.IsHol s) :
    HolLine.wronskian (a • s) t = a • HolLine.wronskian s t := by
  rw [wronskian_swap, wronskian_smul_right t a hs, wronskian_swap s, smul_neg]

end wronskian

/-- The space of holomorphic sections is finite-dimensional if there is a pointwise bound with some
constant. -/
theorem finite_of_bound {X : Type} [TopologicalSpace X] [CompactSpace X] [ChartedSpace ℂ X]
    [MeasurableSpace X] [BorelSpace X] {E : HolLine X} (w : E.HermWeight) (ν : Measure X)
    [IsFiniteMeasure ν] {C : ℝ}
    (hC : ∀ s : HolLine.HolSpace E, ∀ x, w.nsq s.val x ≤ C * ∫ y, w.nsq s.val y ∂ν) :
    Module.Finite ℂ (HolLine.HolSpace E) :=
  HolLine.finiteDimensional_holSpace w ν (le_max_right C 0) fun s x => (hC s x).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun y => w.nsq_nonneg _ y))

end OfLine

section

variable {A : ℝ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
  {h : SurfMetric X} {μ : Measure X}

/-- Holomorphic sections are bounded pointwise by their norms. -/
theorem exists_sup_le (hμ : h.IsArea μ) (g : BoundedGeom A h μ) {L : ℝ} (hL : 0 < L ^ 2)
    (hL1 : 1 ≤ L) {E : HolLine X} (w : E.HermWeight) {a b : ℝ}
    (hw : w.CurvIn (h.scale (L ^ 2) hL) a b) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, ∀ s : HolLine.HolSpace E, ∀ x,
      w.nsq s.val x ≤ C * ∫ y, w.nsq s.val y ∂(ENNReal.ofReal r • μ) := by
  obtain ⟨C, hC, H⟩ := local_bound_geom A (Λ := max b 1) (one_pos.trans_le (le_max_right _ _))
  refine ⟨C * L ^ 2 / r, fun s x => ?_⟩
  have hcurv : ∀ i, ∀ z ∈ (E.chart i).target,
      w.curv i z ≤ max b 1 * L ^ 2 * h.dens (E.chart i) z := fun i z hz => by
    have hd : 0 ≤ L ^ 2 * h.dens (E.chart i) z := (mul_pos hL (h.pos _ (E.chart_hol i) z hz)).le
    calc w.curv i z ≤ b * (L ^ 2 * h.dens (E.chart i) z) := (hw i z hz).2
      _ ≤ max b 1 * (L ^ 2 * h.dens (E.chart i) z) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hd
      _ = _ := by ring
  have h1 := H X h μ hμ g L hL1 E w hcurv s.val s.hol.1 x fun y _ i => by rw [s.hol.2]; rfl
  have : IsFiniteMeasure μ := h.finite_area hμ
  have h2 : ∫ y in {y | g.dist L x y < 1}, w.nsq s.val y ∂μ ≤ ∫ y, w.nsq s.val y ∂μ :=
    setIntegral_le_integral (HolLine.integrable_nsq w μ s.hol.1)
      (Filter.Eventually.of_forall fun q => w.nsq_nonneg s.val q)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hr.le, smul_eq_mul]
  calc w.nsq s.val x ≤ C * (L ^ 2 * ∫ y in {y | g.dist L x y < 1}, w.nsq s.val y ∂μ) := h1
    _ ≤ C * (L ^ 2 * ∫ y, w.nsq s.val y ∂μ) := by gcongr
    _ = C * L ^ 2 / r * (r * ∫ y, w.nsq s.val y ∂μ) := by field_simp

/-- The curvature of `𝓛² ⊗ K` is bounded if the curvature of `𝓛` is bounded. -/
theorem sqK_curvIn_of (g : BoundedGeom A h μ) {L : ℝ} (hL : 0 < L ^ 2) (hL1 : 1 ≤ L) {E : HolLine X}
    (w : E.HermWeight) {a b : ℝ} (hw : w.CurvIn (h.scale (L ^ 2) hL) a b) :
    (w.sqK (h.scale (L ^ 2) hL)).CurvIn (h.scale (L ^ 2) hL) (2 * a - A) (2 * b + A) := by
  intro i z hz
  have hc := E.chart_hol i
  have hz' : z ∈ (E.chart i).target := hz
  obtain ⟨h1, h2⟩ := hw i z hz'
  have hd := h.pos _ hc z hz'
  have h5 := HolLine.sqK_curv w (h.scale (L ^ 2) hL) i hz'
  rw [OfLine.laplacian_log_scale h hL hc hz'] at h5
  obtain ⟨h7, h8⟩ := abs_le.1 (g.gauss _ hc z hz')
  have hA : 0 ≤ A * h.dens (E.chart i) z := mul_nonneg (zero_le_one.trans g.A_one) hd.le
  have h6 : A * h.dens (E.chart i) z ≤ A * (L ^ 2 * h.dens (E.chart i) z) := by
    have h9 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    calc A * h.dens (E.chart i) z = 1 * (A * h.dens (E.chart i) z) := (one_mul _).symm
      _ ≤ L ^ 2 * (A * h.dens (E.chart i) z) := mul_le_mul_of_nonneg_right h9 hA
      _ = _ := by ring
  change (2 * a - A) * (L ^ 2 * h.dens (E.chart i) z) ≤ (w.sqK (h.scale (L ^ 2) hL)).curv i z ∧
    (w.sqK (h.scale (L ^ 2) hL)).curv i z ≤ (2 * b + A) * (L ^ 2 * h.dens (E.chart i) z)
  change a * (L ^ 2 * h.dens (E.chart i) z) ≤ w.curv i z at h1
  change w.curv i z ≤ b * (L ^ 2 * h.dens (E.chart i) z) at h2
  rw [h5]
  constructor <;> linarith

/-- The pair map on holomorphic sections. -/
def pairMap (E : HolLine X) :
    HolLine.HolSpace E →ₗ[ℂ] HolLine.HolSpace E →ₗ[ℂ] HolLine.HolSpace E.sqK :=
  LinearMap.mk₂ ℂ (fun s t => ⟨HolLine.wronskian s.val t.val, HolLine.wronskian_hol s.hol t.hol⟩)
    (fun s s' t => HolLine.HolSpace.ext (OfLine.wronskian_add_left t.val s.hol s'.hol))
    (fun a s t => HolLine.HolSpace.ext (OfLine.wronskian_smul_left a t.val s.hol))
    (fun s t t' => HolLine.HolSpace.ext (OfLine.wronskian_add_right s.val t.hol t'.hol))
    (fun a s t => HolLine.HolSpace.ext (OfLine.wronskian_smul_right s.val a t.hol))

/-- The model of a line, with the exterior algebra as the Fock space. -/
def SurfaceModel.ofLine (hμ : h.IsArea μ) (g : BoundedGeom A h μ) (L : ℝ) (hL : 0 < L ^ 2)
    (hL1 : 1 ≤ L) (E : HolLine X) (w : E.HermWeight) {a b : ℝ}
    (hw : w.CurvIn (h.scale (L ^ 2) hL) a b) : SurfaceModel A :=
  have hr : 0 < L ^ 2 / (2 * Real.pi) := by positivity
  have hr' : 0 < 2 * L ^ 2 / (2 * Real.pi) := by positivity
  have hU := exists_sup_le hμ g hL hL1 w hw hr
  have hV := exists_sup_le hμ g hL hL1 (w.sqK (h.scale (L ^ 2) hL)) (sqK_curvIn_of g hL hL1 w hw) hr'
  haveI := h.finite_area hμ
  haveI : IsFiniteMeasure (ENNReal.ofReal (L ^ 2 / (2 * Real.pi)) • μ) :=
    Measure.smul_finite μ ENNReal.ofReal_ne_top
  haveI : IsFiniteMeasure (ENNReal.ofReal (2 * L ^ 2 / (2 * Real.pi)) • μ) :=
    Measure.smul_finite μ ENNReal.ofReal_ne_top
  let cU := HolLine.holCore w (ENNReal.ofReal (L ^ 2 / (2 * Real.pi)) • μ) hU.choose hU.choose_spec
  let cV := HolLine.holCore (w.sqK (h.scale (L ^ 2) hL))
    (ENNReal.ofReal (2 * L ^ 2 / (2 * Real.pi)) • μ) hV.choose hV.choose_spec
  letI nU : NormedAddCommGroup (HolLine.HolSpace E) := cU.toNormedAddCommGroup
  letI iU : InnerProductSpace ℂ (HolLine.HolSpace E) := InnerProductSpace.ofCore cU.toCore
  letI nV : NormedAddCommGroup (HolLine.HolSpace E.sqK) := cV.toNormedAddCommGroup
  letI iV : InnerProductSpace ℂ (HolLine.HolSpace E.sqK) := InnerProductSpace.ofCore cV.toCore
  haveI dU : FiniteDimensional ℂ (HolLine.HolSpace E) :=
    OfLine.finite_of_bound w _ hU.choose_spec
  haveI dV : FiniteDimensional ℂ (HolLine.HolSpace E.sqK) :=
    OfLine.finite_of_bound (w.sqK (h.scale (L ^ 2) hL)) _ hV.choose_spec
  { X := X
    h := h
    area := μ
    isArea := hμ
    geom := g
    L := L
    L_pos := hL
    E := E
    w := w
    U := HolLine.HolSpace E
    V := HolLine.HolSpace E.sqK
    toU := LinearEquiv.refl ℂ _
    innerU := fun _ _ => rfl
    toV := LinearEquiv.refl ℂ _
    innerV := fun _ _ => rfl
    T := pairMap E
    T_eq := fun _ _ => rfl
    F := LaughlinGap.FockSpace (HolLine.HolSpace E)
    car := LaughlinGap.fockCAR (HolLine.HolSpace E) }

end

end LaughlinSurface
