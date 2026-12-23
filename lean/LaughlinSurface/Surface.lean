-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Calculus
public import LaughlinDefs

@[expose] public section

/-!
# Basic facts: independence of the chart, continuity, finite area
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

section charts

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

lemma holChart_chartAt [IsManifold 𝓘(ℂ) ω X] (x : X) : HolChart (chartAt ℂ x) :=
  IsManifold.chart_mem_maximalAtlas x

variable {c c' : OpenPartialHomeomorph X ℂ}

lemma deriv_trans_ne (h : SurfMetric X) (hc : HolChart c) (hc' : HolChart c') {x : X}
    (hx : x ∈ c.source) (hx' : x ∈ c'.source) : deriv (fun z => c' (c.symm z)) (c x) ≠ 0 := by
  intro h0
  have h1 := h.change c c' hc hc' x ⟨hx, hx'⟩
  have h2 := h.pos c hc (c x) (c.map_source hx)
  rw [h0] at h1
  simp at h1
  exact h2.ne' h1

/-- A function on `X` that is continuous on the domain of every chart around a point is
continuous. -/
lemma continuous_of_forall_chart {Y : Type*} [TopologicalSpace Y] {F : X → Y}
    (H : ∀ x, ∃ c : OpenPartialHomeomorph X ℂ, x ∈ c.source ∧ ContinuousOn F c.source) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨c, hx, hF⟩ := H x
  exact hF.continuousAt (c.open_source.mem_nhds hx)

lemma continuousOn_of_chart {Y : Type*} [TopologicalSpace Y] {F : X → Y}
    (H : ContinuousOn (fun z => F (c.symm z)) c.target) : ContinuousOn F c.source := by
  have := H.comp c.continuousOn (fun x hx => c.map_source hx)
  refine this.congr fun x hx => ?_
  simp [c.left_inv hx]

lemma SmoothFun.continuous [IsManifold 𝓘(ℂ) ω X] {ψ : X → ℝ} (hψ : SmoothFun ψ) :
    Continuous ψ :=
  continuous_of_forall_chart fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x,
    continuousOn_of_chart (hψ _ (holChart_chartAt x)).continuousOn⟩

lemma SmoothFun.contDiffAt {ψ : X → ℝ} (hψ : SmoothFun ψ) (hc : HolChart c) {z : ℂ}
    (hz : z ∈ c.target) : ContDiffAt ℝ ∞ (fun z => ψ (c.symm z)) z :=
  (hψ c hc).contDiffAt (c.open_target.mem_nhds hz)

lemma SurfMetric.contDiffAt (h : SurfMetric X) (hc : HolChart c) {z : ℂ}
    (hz : z ∈ c.target) : ContDiffAt ℝ ∞ (h.dens c) z :=
  (h.smooth c hc).contDiffAt (c.open_target.mem_nhds hz)

lemma SurfMetric.finite_area [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ) ω X]
    [MeasurableSpace X] [BorelSpace X] (h : SurfMetric X) {μ : Measure X} (hμ : h.IsArea μ) :
    IsFiniteMeasure μ := by
  have : IsLocallyFiniteMeasure μ := by
    constructor
    intro x
    set c := chartAt ℂ x with hcdef
    have hc : HolChart c := holChart_chartAt x
    have hx : x ∈ c.source := mem_chart_source ℂ x
    obtain ⟨r, hr, hK⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (c.open_target.mem_nhds (c.map_source hx))
    set K := Metric.closedBall (c x) r
    refine ⟨c.source ∩ c ⁻¹' K, ?_, ?_⟩
    · exact Filter.inter_mem (c.open_source.mem_nhds hx)
        ((c.continuousAt hx).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hr))
    · have hKm : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
      have hcm : AEMeasurable c (μ.restrict c.source) :=
        c.continuousOn.aemeasurable c.open_source.measurableSet
      have e1 : (μ.restrict c.source).map c K = μ (c.source ∩ c ⁻¹' K) := by
        rw [Measure.map_apply_of_aemeasurable hcm hKm, Measure.restrict_apply'
          c.open_source.measurableSet, inter_comm]
      rw [← e1, hμ c hc, withDensity_apply _ hKm, Measure.restrict_restrict hKm,
        inter_eq_left.2 hK]
      obtain ⟨M, hM⟩ := (isCompact_closedBall (c x) r).exists_bound_of_continuousOn
        ((h.smooth c hc).continuousOn.mono hK)
      calc ∫⁻ z in K, ENNReal.ofReal (h.dens c z)
          ≤ ∫⁻ _ in K, ENNReal.ofReal M := by
            refine setLIntegral_mono' hKm fun z hz => ENNReal.ofReal_le_ofReal ?_
            exact (le_abs_self _).trans (hM z hz)
        _ = ENNReal.ofReal M * volume K := by simp
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (isCompact_closedBall (c x) r).measure_lt_top
  infer_instance

end charts

namespace HolLine

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}

lemma IsSection.contDiffAt {s : E.ι → X → ℂ} (hs : E.IsSection s) (i : E.ι) {x : X}
    (hx : x ∈ (E.chart i).source) :
    ContDiffAt ℝ ∞ (fun z => s i ((E.chart i).symm z)) (E.chart i x) :=
  (hs.smooth i).contDiffAt ((E.chart i).open_target.mem_nhds ((E.chart i).map_source hx))

lemma IsSection.continuousOn {s : E.ι → X → ℂ} (hs : E.IsSection s) (i : E.ι) :
    ContinuousOn (s i) (E.chart i).source :=
  continuousOn_of_chart (hs.smooth i).continuousOn

lemma IsForm.continuousOn {s : E.ι → X → ℂ} (hs : E.IsForm s) (i : E.ι) :
    ContinuousOn (s i) (E.chart i).source :=
  continuousOn_of_chart (hs.smooth i).continuousOn

/-- `∂̄ s` is a form with values in the line. -/
lemma IsSection.dbar_isForm {s : E.ι → X → ℂ} (hs : E.IsSection s) : E.IsForm (E.dbar s) where
  smooth i := by
    refine (contDiffOn_dbarC (E.chart i).open_target (hs.smooth i)).congr fun z hz => ?_
    rw [dbar_of_mem s ((E.chart i).map_target hz), (E.chart i).right_inv hz]
  change i j x hx := by
    obtain ⟨hi, hj⟩ := hx
    set c := E.chart i
    set c' := E.chart j
    have han := trans_analyticAt (E.chart_hol i) (E.chart_hol j) hi hj
    have hG : DifferentiableAt ℂ (fun z => E.g i j (c.symm z)) (c x) :=
      (E.g_hol i j).differentiableAt
        ((c.symm.trans c').open_source.mem_nhds (mem_trans_source hi hj))
    have hS : DifferentiableAt ℝ (fun z => s j (c'.symm z)) (c' (c.symm (c x))) := by
      rw [c.left_inv hi]; exact hs.differentiableAt j hj
    have hSc : DifferentiableAt ℝ (fun z => (fun ζ => s j (c'.symm ζ)) (c' (c.symm z))) (c x) :=
      DifferentiableAt.comp (g := fun ζ => s j (c'.symm ζ)) (f := fun z => c' (c.symm z)) (c x) hS
        (han.differentiableAt.restrictScalars ℝ)
    rw [dbar_of_mem s hi, dbar_of_mem s hj]
    have hev : (fun z => s i (c.symm z)) =ᶠ[𝓝 (c x)]
        fun z => E.g i j (c.symm z) * (fun ζ => s j (c'.symm ζ)) (c' (c.symm z)) := by
      filter_upwards [ev_trans (c' := c') hi hj] with z hz
      simp only [hz.2]
      exact hs.change i j _ hz.1
    rw [dbarC_congr hev, dbarC_mul (F := fun z => E.g i j (c.symm z))
      (G := fun z => (fun ζ => s j (c'.symm ζ)) (c' (c.symm z))) (hG.restrictScalars ℝ) hSc,
      dbarC_of_hol hG,
      dbarC_comp_hol hS han.differentiableAt, c.left_inv hi]
    ring
  zero i x hx := dbar_of_notMem s hx

namespace HermWeight

variable (w : E.HermWeight)

lemma nsq_eq {s : E.ι → X → ℂ} (hs : E.IsSection s) {i : E.ι} {x : X}
    (hx : x ∈ (E.chart i).source) : w.nsq s x = w.w i x * ‖s i x‖ ^ 2 := by
  have hj := E.idx_mem x
  rw [nsq, w.change i (E.idx x) x ⟨hx, hj⟩, hs.change i (E.idx x) x ⟨hx, hj⟩, norm_mul]
  ring

lemma ip_eq {s t : E.ι → X → ℂ} (hs : E.IsSection s) (ht : E.IsSection t) {i : E.ι} {x : X}
    (hx : x ∈ (E.chart i).source) : w.ip s t x = (w.w i x : ℂ) * (conj (s i x) * t i x) := by
  have hj := E.idx_mem x
  rw [ip, w.change i (E.idx x) x ⟨hx, hj⟩, hs.change i (E.idx x) x ⟨hx, hj⟩,
    ht.change i (E.idx x) x ⟨hx, hj⟩]
  push_cast
  rw [← conj_mul', map_mul]
  ring

lemma nsqForm_eq (h : SurfMetric X) {f : E.ι → X → ℂ} (hf : E.IsForm f) {i : E.ι} {x : X}
    (hx : x ∈ (E.chart i).source) :
    w.nsqForm h f x = w.w i x * ‖f i x‖ ^ 2 * (2 / h.dens (E.chart i) (E.chart i x)) := by
  have hj := E.idx_mem x
  have hne := deriv_trans_ne h (E.chart_hol i) (E.chart_hol (E.idx x)) hx hj
  have hd := h.pos _ (E.chart_hol (E.idx x)) _ ((E.chart (E.idx x)).map_source hj)
  rw [nsqForm, w.change i (E.idx x) x ⟨hx, hj⟩, hf.change i (E.idx x) x ⟨hx, hj⟩, norm_mul,
    norm_mul, h.change _ _ (E.chart_hol i) (E.chart_hol (E.idx x)) x ⟨hx, hj⟩, norm_conj]
  have := norm_ne_zero_iff.2 hne
  field_simp

lemma w_continuousOn (i : E.ι) : ContinuousOn (w.w i) (E.chart i).source :=
  continuousOn_of_chart (w.smooth i).continuousOn

lemma nsq_nonneg (s : E.ι → X → ℂ) (x : X) : 0 ≤ w.nsq s x :=
  mul_nonneg (w.pos _ x (E.idx_mem x)).le (sq_nonneg _)

lemma nsqForm_nonneg (h : SurfMetric X) (f : E.ι → X → ℂ) (x : X) : 0 ≤ w.nsqForm h f x :=
  mul_nonneg (mul_nonneg (w.pos _ x (E.idx_mem x)).le (sq_nonneg _))
    (div_nonneg zero_le_two
      (h.pos _ (E.chart_hol _) _ ((E.chart (E.idx x)).map_source (E.idx_mem x))).le)

lemma continuous_nsq {s : E.ι → X → ℂ} (hs : E.IsSection s) : Continuous (w.nsq s) :=
  continuous_of_forall_chart fun x => by
    obtain ⟨i, hi⟩ := E.cover x
    refine ⟨E.chart i, hi, ?_⟩
    exact ((w.w_continuousOn i).mul ((hs.continuousOn i).norm.pow 2)).congr
      fun y hy => w.nsq_eq hs hy

lemma continuous_ip {s t : E.ι → X → ℂ} (hs : E.IsSection s) (ht : E.IsSection t) :
    Continuous (w.ip s t) :=
  continuous_of_forall_chart fun x => by
    obtain ⟨i, hi⟩ := E.cover x
    refine ⟨E.chart i, hi, ?_⟩
    exact ((continuous_ofReal.comp_continuousOn (w.w_continuousOn i)).mul
      ((continuous_conj.comp_continuousOn (hs.continuousOn i)).mul (ht.continuousOn i))).congr
      fun y hy => w.ip_eq hs ht hy

lemma continuous_nsqForm (h : SurfMetric X) {f : E.ι → X → ℂ} (hf : E.IsForm f) :
    Continuous (w.nsqForm h f) :=
  continuous_of_forall_chart fun x => by
    obtain ⟨i, hi⟩ := E.cover x
    refine ⟨E.chart i, hi, ?_⟩
    have hd : ContinuousOn (fun y => h.dens (E.chart i) (E.chart i y)) (E.chart i).source :=
      (h.smooth _ (E.chart_hol i)).continuousOn.comp (E.chart i).continuousOn
        fun y hy => (E.chart i).map_source hy
    exact (((w.w_continuousOn i).mul ((hf.continuousOn i).norm.pow 2)).mul
      (continuousOn_const.div hd fun y hy =>
        (h.pos _ (E.chart_hol i) _ ((E.chart i).map_source hy)).ne')).congr
      fun y hy => w.nsqForm_eq h hf hy

end HermWeight

end HolLine

end LaughlinSurface
