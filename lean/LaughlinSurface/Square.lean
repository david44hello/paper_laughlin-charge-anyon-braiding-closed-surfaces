-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Weighted
public import LaughlinDefs

@[expose] public section

/-!
# The line `𝓛² ⊗ K` and the pair map

The pair map sends two holomorphic sections `f e` and `h e` of `𝓛` to the section `(f dh - h df) e²`
of `𝓛² ⊗ K`, where `K` is the canonical line.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

section transition

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {c c' c'' : OpenPartialHomeomorph X ℂ}

end transition

namespace HolLine

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

variable {E : HolLine X}

/-- The curvature of `𝓛² ⊗ K`. -/
theorem sqK_curv (w : E.HermWeight) (h : SurfMetric X) (i : E.ι) {z : ℂ}
    (hz : z ∈ (E.chart i).target) :
    (w.sqK h).curv i z = 2 * w.curv i z + (1 / 2) * Δ (fun ζ => Real.log (h.dens (E.chart i) ζ)) z := by
  have hnhds := (E.chart i).open_target.mem_nhds hz
  have hw : ContDiffAt ℝ 2 (fun ζ => -Real.log (w.w i ((E.chart i).symm ζ))) z :=
    ((((w.smooth i).contDiffAt hnhds).log
      (w.pos i _ ((E.chart i).map_target hz)).ne').neg).of_le (by simp)
  have hd : ContDiffAt ℝ 2 (fun ζ => Real.log (h.dens (E.chart i) ζ)) z :=
    ((h.contDiffAt (E.chart_hol i) hz).log (h.pos _ (E.chart_hol i) z hz).ne').of_le (by simp)
  have hev : (fun ζ => -Real.log ((w.sqK h).w i ((E.sqK.chart i).symm ζ))) =ᶠ[𝓝 z]
      ((2 : ℝ) • fun ζ => -Real.log (w.w i ((E.chart i).symm ζ))) +
        ((fun ζ => Real.log (h.dens (E.chart i) ζ)) + fun _ => -Real.log 2) := by
    filter_upwards [hnhds] with ζ hζ
    have h1 := (w.pos i _ ((E.chart i).map_target hζ)).ne'
    have h2 := (h.pos _ (E.chart_hol i) ζ hζ).ne'
    change -Real.log (w.w i ((E.chart i).symm ζ) ^ 2 *
      (2 / h.dens (E.chart i) (E.chart i ((E.chart i).symm ζ)))) = _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [(E.chart i).right_inv hζ, Real.log_mul (pow_ne_zero 2 h1) (div_ne_zero two_ne_zero h2),
      Real.log_div two_ne_zero h2, Real.log_pow]
    push_cast
    ring
  have h0 : Δ (fun _ : ℂ => -Real.log 2) z = 0 := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp [iteratedFDeriv_two_apply]
  have hc : ContDiffAt ℝ 2 (fun _ : ℂ => -Real.log 2) z := contDiffAt_const
  have hw2 : ContDiffAt ℝ 2 ((2 : ℝ) • fun ζ => -Real.log (w.w i ((E.chart i).symm ζ))) z :=
    contDiffAt_const.smul hw
  have hdc : ContDiffAt ℝ 2
      ((fun ζ => Real.log (h.dens (E.chart i) ζ)) + fun _ : ℂ => -Real.log 2) z := hd.add hc
  change (1 / 2) * Δ (fun ζ => -Real.log ((w.sqK h).w i ((E.sqK.chart i).symm ζ))) z =
    2 * ((1 / 2) * Δ (fun ζ => -Real.log (w.w i ((E.chart i).symm ζ))) z) + _
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
    hw2.laplacian_add hdc, hd.laplacian_add hc, InnerProductSpace.laplacian_smul _ hw, h0]
  simp only [smul_eq_mul]
  ring

lemma wronskian_of_mem (s s' : E.ι → X → ℂ) {i : E.ι} {x : X} (hx : x ∈ (E.chart i).source) :
    wronskian s s' i x = s i x * deriv (fun z => s' i ((E.chart i).symm z)) (E.chart i x) -
      s' i x * deriv (fun z => s i ((E.chart i).symm z)) (E.chart i x) := ite_eq_left hx

lemma wronskian_of_notMem (s s' : E.ι → X → ℂ) {i : E.ι} {x : X} (hx : x ∉ (E.chart i).source) :
    wronskian s s' i x = 0 := ite_eq_right hx

lemma IsHol.differentiableAt {s : E.ι → X → ℂ} (hs : E.IsHol s) {i : E.ι} {x : X}
    (hx : x ∈ (E.chart i).source) :
    DifferentiableAt ℂ (fun z => s i ((E.chart i).symm z)) (E.chart i x) :=
  (hs.differentiableOn i).differentiableAt
    ((E.chart i).open_target.mem_nhds ((E.chart i).map_source hx))

/-- The derivative of a component of a holomorphic section under a change of frame and chart. -/
lemma IsHol.deriv_change {s : E.ι → X → ℂ} (hs : E.IsHol s) {i j : E.ι} {x : X}
    (hi : x ∈ (E.chart i).source) (hj : x ∈ (E.chart j).source) :
    deriv (fun z => s i ((E.chart i).symm z)) (E.chart i x) =
      deriv (fun z => E.g i j ((E.chart i).symm z)) (E.chart i x) * s j x +
        E.g i j x * (deriv (fun z => s j ((E.chart j).symm z)) (E.chart j x) *
          deriv (fun z => E.chart j ((E.chart i).symm z)) (E.chart i x)) := by
  set c := E.chart i
  set c' := E.chart j
  have hφ : DifferentiableAt ℂ (fun z => c' (c.symm z)) (c x) :=
    (trans_analyticAt (E.chart_hol i) (E.chart_hol j) hi hj).differentiableAt
  have hG : DifferentiableAt ℂ (fun z => E.g i j (c.symm z)) (c x) :=
    (E.g_hol i j).differentiableAt
      ((c.symm.trans c').open_source.mem_nhds (mem_trans_source hi hj))
  have hS : DifferentiableAt ℂ (fun z => s j (c'.symm z)) (c' (c.symm (c x))) := by
    rw [c.left_inv hi]; exact hs.differentiableAt hj
  have hev : (fun z => s i (c.symm z)) =ᶠ[𝓝 (c x)]
      (fun z => E.g i j (c.symm z)) * ((fun z => s j (c'.symm z)) ∘ fun z => c' (c.symm z)) := by
    filter_upwards [ev_trans (c' := c') hi hj] with z hz
    simp only [Pi.mul_apply, Function.comp_apply, hz.2]
    exact hs.1.change i j _ hz.1
  rw [hev.deriv_eq, deriv_mul hG (hS.comp (c x) hφ), deriv_comp (c x) hS hφ]
  simp only [Function.comp_apply, c.left_inv hi, c'.left_inv hj]

/-- In a chart the pair map is `f h' - h f'`, and it is holomorphic. -/
lemma wronskian_differentiableOn {s s' : E.ι → X → ℂ} (hs : E.IsHol s) (hs' : E.IsHol s')
    (i : E.ι) :
    DifferentiableOn ℂ (fun z => wronskian s s' i ((E.chart i).symm z)) (E.chart i).target := by
  have ho := (E.chart i).open_target
  refine (((hs.differentiableOn i).mul ((hs'.differentiableOn i).deriv ho)).sub
    ((hs'.differentiableOn i).mul ((hs.differentiableOn i).deriv ho))).congr fun z hz => ?_
  simp only [wronskian_of_mem s s' ((E.chart i).map_target hz), (E.chart i).right_inv hz,
    Pi.sub_apply, Pi.mul_apply]

/-- The pair map takes values in the holomorphic sections of `𝓛² ⊗ K`. -/
theorem wronskian_hol {s s' : E.ι → X → ℂ} (hs : E.IsHol s) (hs' : E.IsHol s') :
    E.sqK.IsHol (wronskian s s') := by
  refine ⟨⟨fun i => ?_, fun i j x hx => ?_, fun i x hx => wronskian_of_notMem s s' hx⟩, ?_⟩
  · exact ((wronskian_differentiableOn hs hs' i).contDiffOn
      (E.chart i).open_target).restrict_scalars ℝ
  · obtain ⟨hi, hj⟩ : x ∈ (E.chart i).source ∩ (E.chart j).source := hx
    change wronskian s s' i x = E.g i j x ^ 2 *
      deriv (fun z => E.chart j ((E.chart i).symm z)) (E.chart i x) * wronskian s s' j x
    rw [wronskian_of_mem s s' hi, wronskian_of_mem s s' hj, hs.deriv_change hi hj,
      hs'.deriv_change hi hj, hs.1.change i j x ⟨hi, hj⟩, hs'.1.change i j x ⟨hi, hj⟩]
    ring
  · funext i x
    by_cases hx : x ∈ (E.chart i).source
    · rw [dbar_of_mem (E := E.sqK) _ hx]
      exact dbarC_of_hol ((wronskian_differentiableOn hs hs' i).differentiableAt
        ((E.chart i).open_target.mem_nhds ((E.chart i).map_source hx)))
    · exact dbar_of_notMem (E := E.sqK) _ hx

end HolLine

end LaughlinSurface
