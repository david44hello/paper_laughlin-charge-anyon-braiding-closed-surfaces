-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Square
public import LaughlinSurface.Projection
public import LaughlinDefs

@[expose] public section

/-!
# Sections that vanish on a divisor, and the line `𝓛(-D)`

For an effective divisor `D` the sections of `𝓛` that vanish on `D` are the sections of the line
`𝓛(-D)`. The structure `Reduced` describes this line with a smooth metric, and its inclusion into `𝓛`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

namespace HolLine

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

namespace Vanish

/-- The transition functions are analytic functions of the coordinate. -/
lemma analyticAt_g (E : HolLine X) {i j : E.ι} {p : X} (hi : p ∈ (E.chart i).source)
    (hj : p ∈ (E.chart j).source) :
    AnalyticAt ℂ (fun z => E.g i j ((E.chart i).symm z)) (E.chart i p) :=
  (E.g_hol i j).analyticAt
    (((E.chart i).symm.trans (E.chart j)).open_source.mem_nhds (mem_trans_source hi hj))

/-- The orders of the components of a section in two trivializations agree. -/
lemma order_change {E : HolLine X} {s : E.ι → X → ℂ} (hs : E.IsHol s) {i j : E.ι} {p : X}
    (hi : p ∈ (E.chart i).source) (hj : p ∈ (E.chart j).source) :
    analyticOrderAt (fun z => s i ((E.chart i).symm z)) (E.chart i p) =
      analyticOrderAt (fun z => s j ((E.chart j).symm z)) (E.chart j p) := by
  set c := E.chart i
  set c' := E.chart j
  have hφ : AnalyticAt ℂ (fun z => c' (c.symm z)) (c p) :=
    trans_analyticAt (E.chart_hol i) (E.chart_hol j) hi hj
  have hφ' : deriv (fun z => c' (c.symm z)) (c p) ≠ 0 :=
    deriv_trans_ne_zero (E.chart_hol i) (E.chart_hol j) hi hj
  have hG : AnalyticAt ℂ (fun z => E.g i j (c.symm z)) (c p) := analyticAt_g E hi hj
  have hS : AnalyticAt ℂ (fun z => s j (c'.symm z)) (c' (c.symm (c p))) := by
    rw [c.left_inv hi]; exact analyticAt_comp hs hj
  have hG0 : analyticOrderAt (fun z => E.g i j (c.symm z)) (c p) = 0 := by
    refine hG.analyticOrderAt_eq_zero.2 ?_
    simp only [c.left_inv hi]
    exact E.g_ne i j p ⟨hi, hj⟩
  have hev : (fun z => s i (c.symm z)) =ᶠ[𝓝 (c p)]
      (fun z => E.g i j (c.symm z)) * ((fun z => s j (c'.symm z)) ∘ fun z => c' (c.symm z)) := by
    filter_upwards [ev_trans (c' := c') hi hj] with z hz
    simp only [Pi.mul_apply, Function.comp_apply, hz.2]
    exact hs.1.change i j _ hz.1
  have hSφ : AnalyticAt ℂ ((fun z => s j (c'.symm z)) ∘ fun z => c' (c.symm z)) (c p) :=
    AnalyticAt.comp (g := fun z => s j (c'.symm z)) (f := fun z => c' (c.symm z)) hS hφ
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hG hSφ, hG0, zero_add,
    analyticOrderAt_comp_of_deriv_ne_zero hφ hφ', c.left_inv hi]

end Vanish

/-- The order does not depend on the trivialization. -/
theorem ordAt_eq {E : HolLine X} {s : E.ι → X → ℂ} (hs : E.IsHol s) {i : E.ι} {p : X}
    (hp : p ∈ (E.chart i).source) :
    E.ordAt s p = analyticOrderAt (fun z => s i ((E.chart i).symm z)) (E.chart i p) :=
  Vanish.order_change hs (E.idx_mem p) hp

/-- The line `𝓛(-D)` with a smooth metric `w'`. The inclusion `j` of its sections into those of `𝓛`
multiplies squared lengths by the weight `wt`, and the corresponding inclusion `J` for the lines
`𝓛² ⊗ K` multiplies them by `wt²`. -/
structure Reduced {E : HolLine X} (w : E.HermWeight) (H : SurfMetric X) (D : X →₀ ℕ) where
  E' : HolLine X
  w' : E'.HermWeight
  wt : X → ℝ
  wt_cont : Continuous wt
  wt_nonneg : ∀ x, 0 ≤ wt x
  wt_le_one : ∀ x, wt x ≤ 1
  j : HolSpace E' →ₗ[ℂ] HolSpace E
  J : HolSpace E'.sqK →ₗ[ℂ] HolSpace E.sqK
  j_nsq : ∀ s x, w.nsq (j s).val x = wt x * w'.nsq s.val x
  J_nsq : ∀ v x, (w.sqK H).nsq (J v).val x = wt x ^ 2 * (w'.sqK H).nsq v.val x
  j_range : LinearMap.range j = E.vanish D
  j_ord : ∀ s q, E.ordAt (j s).val q = E'.ordAt s.val q + D q
  pair : ∀ s t v, v.val = wronskian s.val t.val → (J v).val = wronskian (j s).val (j t).val

end HolLine

end LaughlinSurface
