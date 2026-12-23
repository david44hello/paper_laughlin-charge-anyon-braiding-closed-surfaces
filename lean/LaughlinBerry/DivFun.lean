-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Poisson
public import LaughlinBerry.Twist
public import LaughlinSurface.Embed
public import LaughlinSurface.Square

@[expose] public section

/-!
# Functions with one zero and one pole: definition and uniqueness

A function `m` with a simple zero at `x`, a simple pole at `o` and `∂̄ m = 2πi b⁰¹ m` for a closed real form `b`
is unique up to a constant and a gauge.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

open Classical in
/-- `m` has a simple zero at `x`, a simple pole at `o`, no other zeros and poles, and
`∂̄ m = 2πi b⁰¹ m` off `o`. If `x = o` there is no zero and no pole. The value at `o` does not matter. -/
def IsDivFun {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] (o x : X) (b : closedForms X)
    (m : X → ℂ) : Prop :=
  (∀ χ, HolChart χ → ∀ y ∈ χ.source, y ≠ o → ContDiffAt ℝ ∞ (fun z => m (χ.symm z)) (χ y) ∧
    dbarC (fun z => m (χ.symm z)) (χ y) = 2 * Real.pi * I * b.1 χ (χ y) * m y) ∧
  ∀ χ, HolChart χ → ∀ p ∈ χ.source, ∃ v : ℂ → ℂ, ContDiffAt ℝ ∞ v (χ p) ∧ v (χ p) ≠ 0 ∧
    ∀ᶠ z in 𝓝[≠] (χ p), m (χ.symm z) =
      (z - χ p) ^ ((if p = x then 1 else 0 : ℤ) - (if p = o then 1 else 0)) * v z

/-- `r` is a distance to the point `o`: it is positive and smooth off `o`, and comparable with `|z|` in a
coordinate `z` around `o`. -/
def IsPoleWeight {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] (o : X) (r : X → ℝ) : Prop :=
  r o = 0 ∧ (∀ y, y ≠ o → 0 < r y) ∧ SmoothFun (fun y => r y ^ 2) ∧
    ∀ χ, HolChart χ → o ∈ χ.source → ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (χ o),
      C⁻¹ * ‖z - χ o‖ ≤ r (χ.symm z) ∧ r (χ.symm z) ≤ C * ‖z - χ o‖

theorem exists_poleWeight {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (o : X) : ∃ r : X → ℝ, IsPoleWeight o r := by
  set c := chartAt ℂ o with hcdef
  have hc : HolChart c := holChart_chartAt o
  have ho : o ∈ c.source := mem_chart_source ℂ o
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (c.open_target.mem_nhds (c.map_source ho))
  let β : ContDiffBump (c o) := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  let g : ℂ → ℝ := fun z => β z * (1 - ‖z - c o‖ ^ 2)
  have hg : ContDiff ℝ ∞ g := β.contDiff.mul (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ))
  have hg0 : ∀ z ∉ Metric.closedBall (c o) ρ, g z = 0 := fun z hz => by
    have : β z = 0 := β.zero_of_le_dist (not_le.1 fun h => hz (Metric.mem_closedBall.2 h)).le
    simp only [g, this, zero_mul]
  let s : X → ℝ := fun y => 1 - ext c g y
  have hs : SmoothFun s := fun χ hχ => contDiffOn_const.sub
    (ext_smooth hc hg (isCompact_closedBall _ _) hball hg0 χ hχ)
  have hsin : ∀ y ∈ c.source, s y = (1 - β (c y)) + β (c y) * ‖c y - c o‖ ^ 2 := fun y hy => by
    simp only [s, ext_of_mem g hy, g]
    ring
  have hpos : ∀ y, y ≠ o → 0 < s y := by
    intro y hy
    by_cases h : y ∈ c.source
    · rw [hsin y h]
      have h1 : 0 < ‖c y - c o‖ ^ 2 := by
        have : c y - c o ≠ 0 := sub_ne_zero.2 fun h2 => hy (c.injOn h ho h2)
        positivity
      have h2 : 0 ≤ β (c y) := β.nonneg
      have h3 : β (c y) ≤ 1 := β.le_one
      by_cases h4 : β (c y) = 1
      · rw [h4]; linarith
      · have h5 : β (c y) < 1 := lt_of_le_of_ne h3 h4
        nlinarith [mul_nonneg h2 h1.le]
    · simp only [s, LaughlinSurface.ext, if_neg h]
      norm_num
  have hso : s o = 0 := by
    rw [hsin o ho, β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
    simp
  have hnn : ∀ y, 0 ≤ s y := fun y => by
    by_cases h : y = o
    · rw [h, hso]
    · exact (hpos y h).le
  refine ⟨fun y => √(s y), by simp only [hso, Real.sqrt_zero], fun y hy => Real.sqrt_pos.2 (hpos y hy), ?_,
    fun χ hχ hoχ => ?_⟩
  · have : (fun y => √(s y) ^ 2) = s := funext fun y => Real.sq_sqrt (hnn y)
    rw [this]
    exact hs
  · have h1 := trans_analyticAt hχ hc hoχ ho
    set d := deriv (fun z => c (χ.symm z)) (χ o) with hd
    have hd0 : d ≠ 0 := deriv_trans_ne_zero hχ hc hoχ ho
    have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd0
    have h2 : HasDerivAt (fun z => c (χ.symm z)) d (χ o) := h1.differentiableAt.hasDerivAt
    have h3 := (hasDerivAt_iff_isLittleO.1 h2).def (half_pos hdn)
    have h4 : ∀ᶠ z in 𝓝 (χ o), χ.symm z ∈ c.source ∧ c (χ.symm z) ∈ Metric.closedBall (c o) (ρ / 2) := by
      have h5 := (ev_trans hoχ ho).mono fun z hz => hz.1.2
      have h6 : ∀ᶠ z in 𝓝 (χ o), c (χ.symm z) ∈ Metric.closedBall (c o) (ρ / 2) := by
        refine h1.continuousAt.eventually_mem ?_
        rw [χ.left_inv hoχ]
        exact Metric.closedBall_mem_nhds _ (by positivity)
      exact h5.and h6
    refine ⟨2 / ‖d‖ + 2 * ‖d‖, by positivity, ?_⟩
    filter_upwards [h3, h4] with z hz hz'
    have h7 : √(s (χ.symm z)) = ‖c (χ.symm z) - c o‖ := by
      rw [hsin _ hz'.1, β.one_of_mem_closedBall hz'.2, sub_self, zero_add, one_mul, Real.sqrt_sq (norm_nonneg _)]
    rw [χ.left_inv hoχ, smul_eq_mul] at hz
    have h8 : ‖(z - χ o) * d‖ = ‖z - χ o‖ * ‖d‖ := norm_mul _ _
    have h9 := norm_sub_norm_le ((z - χ o) * d) (c (χ.symm z) - c o)
    rw [norm_sub_rev ((z - χ o) * d)] at h9
    have h10 := norm_sub_norm_le (c (χ.symm z) - c o) ((z - χ o) * d)
    rw [h7]
    have h11 : (2 / ‖d‖ + 2 * ‖d‖)⁻¹ ≤ ‖d‖ / 2 := by
      rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
      linarith
    have h12 : 0 ≤ ‖z - χ o‖ := norm_nonneg _
    constructor
    · calc (2 / ‖d‖ + 2 * ‖d‖)⁻¹ * ‖z - χ o‖ ≤ ‖d‖ / 2 * ‖z - χ o‖ := by gcongr
        _ ≤ _ := by linarith
    · have h13 : 0 ≤ 2 / ‖d‖ * ‖z - χ o‖ := by positivity
      nlinarith

namespace DivFun

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {o x : X} {b b' : closedForms X} {m m' : X → ℂ}

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
/-- The value of the function at a point different from the pole. -/
theorem value (h : IsDivFun o x b m) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {p : X}
    (hp : p ∈ χ.source) (hpo : p ≠ o) : (p = x → m p = 0) ∧ (p ≠ x → m p ≠ 0) := by
  classical
  obtain ⟨v, h1, h2, h3⟩ := h.2 χ hχ p hp
  have h4 : Filter.Tendsto (fun z => m (χ.symm z)) (𝓝[≠] (χ p)) (𝓝 (m p)) := by
    have h5 := (h.1 χ hχ p hp hpo).1.continuousAt.tendsto
    rw [χ.left_inv hp] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  have h6 : Filter.Tendsto v (𝓝[≠] (χ p)) (𝓝 (v (χ p))) := h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  constructor
  · intro hpx
    have h7 : Filter.Tendsto (fun z => (z - χ p) ^ ((if p = x then 1 else 0 : ℤ) - (if p = o then 1 else 0)) * v z)
        (𝓝[≠] (χ p)) (𝓝 (0 * v (χ p))) := by
      rw [if_pos hpx, if_neg hpo, sub_zero]
      simp only [zpow_one]
      refine Filter.Tendsto.mul ?_ h6
      have : ContinuousAt (fun z : ℂ => z - χ p) (χ p) := by fun_prop
      have h8 := this.tendsto
      rw [sub_self] at h8
      exact h8.mono_left nhdsWithin_le_nhds
    rw [zero_mul] at h7
    exact tendsto_nhds_unique_of_eventuallyEq h4 h7 h3
  · intro hpx
    have h7 : (fun z => m (χ.symm z)) =ᶠ[𝓝[≠] (χ p)] v := by
      filter_upwards [h3] with z hz
      rw [hz, if_neg hpx, if_neg hpo]
      simp
    rw [tendsto_nhds_unique_of_eventuallyEq h4 h6 h7]
    exact h2

omit [IsManifold 𝓘(ℂ) ω X] [T2Space X] [ChartedSpace ℂ X] in
/-- Near a point, all other points differ from `o` and `x`. -/
theorem eventually_ne [T1Space X] (χ : OpenPartialHomeomorph X ℂ) {p : X} (hp : p ∈ χ.source) (q : X) :
    ∀ᶠ z in 𝓝[≠] (χ p), z ∈ χ.target ∧ χ.symm z ≠ q := by
  have h1 : ∀ᶠ z in 𝓝[≠] (χ p), z ∈ χ.target :=
    nhdsWithin_le_nhds (χ.open_target.mem_nhds (χ.map_source hp))
  by_cases hq : q = p
  · subst hq
    filter_upwards [h1, self_mem_nhdsWithin] with z hz hz'
    exact ⟨hz, fun h => hz' (by rw [mem_singleton_iff, ← h, χ.right_inv hz])⟩
  · have h2 : ContinuousAt χ.symm (χ p) := χ.symm.continuousAt (χ.map_source hp)
    have h3 : ∀ᶠ z in 𝓝 (χ p), χ.symm z ≠ q := by
      refine h2.eventually_ne ?_
      rw [χ.left_inv hp]
      exact Ne.symm hq
    filter_upwards [h1, nhdsWithin_le_nhds h3] with z hz hz' using ⟨hz, hz'⟩

/-- **The quotient** of two functions with the same zero and pole extends to a smooth function without zeros,
and satisfies the equation of a gauge. -/
theorem exists_quotient (h : IsDivFun o x b m) (h' : IsDivFun o x b' m') : ∃ G : X → ℂ,
    (∀ χ, HolChart χ → ContDiffOn ℝ ∞ (fun z => G (χ.symm z)) χ.target) ∧ (∀ p, G p ≠ 0) ∧
    (∀ χ, HolChart χ → ∀ z ∈ χ.target,
      dbarC (fun ζ => G (χ.symm ζ)) z = 2 * Real.pi * I * (b' - b).1 χ z * G (χ.symm z)) ∧
    ∀ p, p ≠ o → m' p = G p * m p := by
  classical
  have hv := fun p => h.2 (chartAt ℂ p) (holChart_chartAt p) p (mem_chart_source ℂ p)
  have hv' := fun p => h'.2 (chartAt ℂ p) (holChart_chartAt p) p (mem_chart_source ℂ p)
  choose v v1 v2 v3 using hv
  choose v' v1' v2' v3' using hv'
  let G : X → ℂ := fun p => v' p (chartAt ℂ p p) / v p (chartAt ℂ p p)
  -- the punctured version, for the value `m' / m`
  have punct : ∀ χ, HolChart χ → ∀ p ∈ χ.source, ∃ g : ℂ → ℂ, ContDiffAt ℝ ∞ g (χ p) ∧ g (χ p) ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (χ p), χ.symm z ≠ o ∧ χ.symm z ≠ x ∧ z ∈ χ.target ∧ m' (χ.symm z) / m (χ.symm z) = g z := by
    intro χ hχ p hp
    obtain ⟨u, u1, u2, u3⟩ := h.2 χ hχ p hp
    obtain ⟨u', u1', u2', u3'⟩ := h'.2 χ hχ p hp
    refine ⟨fun z => u' z * (u z)⁻¹, u1'.mul (u1.inv u2), mul_ne_zero u2' (inv_ne_zero u2), ?_⟩
    filter_upwards [u3, u3', eventually_ne χ hp o, eventually_ne χ hp x, self_mem_nhdsWithin]
      with z hz hz' ho hx hne
    refine ⟨ho.2, hx.2, ho.1, ?_⟩
    rw [hz, hz', mul_div_mul_left _ _ (zpow_ne_zero _ (sub_ne_zero.2 hne)), div_eq_mul_inv]
  have hGval : ∀ q, q ≠ o → q ≠ x → G q = m' q / m q := by
    intro q hqo hqx
    have hq := mem_chart_source ℂ q
    have hχ := holChart_chartAt (X := X) q
    have key : ∀ {b₀ : closedForms X} {m₀ : X → ℂ} {v₀ : ℂ → ℂ}, IsDivFun o x b₀ m₀ →
        ContDiffAt ℝ ∞ v₀ (chartAt ℂ q q) → (∀ᶠ z in 𝓝[≠] (chartAt ℂ q q), m₀ ((chartAt ℂ q).symm z) =
          (z - chartAt ℂ q q) ^ ((if q = x then 1 else 0 : ℤ) - (if q = o then 1 else 0)) * v₀ z) →
        m₀ q = v₀ (chartAt ℂ q q) := by
      intro b₀ m₀ v₀ h₀ w1 w3
      have h4 := (h₀.1 _ hχ q hq hqo).1.continuousAt.tendsto
      rw [(chartAt ℂ q).left_inv hq] at h4
      refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (chartAt ℂ q q)) (h4.mono_left nhdsWithin_le_nhds)
        (w1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [w3] with z hz
      rw [hz, if_neg hqx, if_neg hqo]
      simp
    change v' q _ / v q _ = _
    rw [← key h (v1 q) (v3 q), ← key h' (v1' q) (v3' q)]
  have hloc : ∀ χ, HolChart χ → ∀ p ∈ χ.source, ∃ g : ℂ → ℂ, ContDiffAt ℝ ∞ g (χ p) ∧ g (χ p) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (χ p), G (χ.symm z) = g z := by
    intro χ hχ p hp
    obtain ⟨g, g1, g2, g3⟩ := punct χ hχ p hp
    refine ⟨g, g1, g2, ?_⟩
    have hp' := mem_chart_source ℂ p
    have hχ' := holChart_chartAt (X := X) p
    -- the value at the point itself
    have h5 : G p = g (χ p) := by
      let g₀ : ℂ → ℂ := fun z => v' p z / v p z
      have c0 : ContinuousAt g₀ (chartAt ℂ p p) := (v1' p).continuousAt.div (v1 p).continuousAt (v2 p)
      have han := trans_analyticAt hχ hχ' hp hp'
      have c1 : ContinuousAt (fun z => g₀ (chartAt ℂ p (χ.symm z))) (χ p) := by
        refine ContinuousAt.comp (g := g₀) ?_ han.continuousAt
        rw [χ.left_inv hp]
        exact c0
      have h6 : ∀ᶠ w in 𝓝 (chartAt ℂ p p), w ≠ chartAt ℂ p p → m ((chartAt ℂ p).symm w) =
          (w - chartAt ℂ p p) ^ ((if p = x then 1 else 0 : ℤ) - (if p = o then 1 else 0)) * v p w ∧
          m' ((chartAt ℂ p).symm w) =
          (w - chartAt ℂ p p) ^ ((if p = x then 1 else 0 : ℤ) - (if p = o then 1 else 0)) * v' p w := by
        have := (v3 p).and (v3' p)
        rwa [eventually_nhdsWithin_iff] at this
      have h7 : ∀ᶠ z in 𝓝 (χ p), chartAt ℂ p (χ.symm z) ≠ chartAt ℂ p p →
          m (χ.symm z) = (chartAt ℂ p (χ.symm z) - chartAt ℂ p p) ^
            ((if p = x then 1 else 0 : ℤ) - (if p = o then 1 else 0)) * v p (chartAt ℂ p (χ.symm z)) ∧
          m' (χ.symm z) = (chartAt ℂ p (χ.symm z) - chartAt ℂ p p) ^
            ((if p = x then 1 else 0 : ℤ) - (if p = o then 1 else 0)) * v' p (chartAt ℂ p (χ.symm z)) := by
        have hc : Filter.Tendsto (fun z => chartAt ℂ p (χ.symm z)) (𝓝 (χ p)) (𝓝 (chartAt ℂ p p)) := by
          have := han.continuousAt.tendsto
          rwa [χ.left_inv hp] at this
        filter_upwards [hc.eventually h6, ev_trans hp hp'] with z hz hz' hne
        have h8 := hz hne
        rwa [hz'.2] at h8
      have h9 : g =ᶠ[𝓝[≠] (χ p)] fun z => g₀ (chartAt ℂ p (χ.symm z)) := by
        filter_upwards [g3, nhdsWithin_le_nhds h7, nhdsWithin_le_nhds (ev_trans hp hp'),
          self_mem_nhdsWithin] with z hz hz' hz'' hne
        have hne' : chartAt ℂ p (χ.symm z) ≠ chartAt ℂ p p := fun h8 => by
          have h10 := (chartAt ℂ p).injOn hz''.1.2 hp' h8
          exact hne (by rw [mem_singleton_iff, ← h10, χ.right_inv hz.2.2.1])
        rw [← hz.2.2.2, (hz' hne').1, (hz' hne').2, mul_div_mul_left _ _ (zpow_ne_zero _ (sub_ne_zero.2 hne'))]
      have h10 := tendsto_nhds_unique_of_eventuallyEq (g1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (c1.tendsto.mono_left nhdsWithin_le_nhds) h9
      rw [h10, χ.left_inv hp]
    have h11 : ∀ᶠ z in 𝓝[≠] (χ p), G (χ.symm z) = g z := by
      filter_upwards [g3] with z hz
      rw [hGval _ hz.1 hz.2.1, hz.2.2.2]
    rw [eventually_nhdsWithin_iff] at h11
    filter_upwards [h11] with z hz
    by_cases hzp : z = χ p
    · rw [hzp, χ.left_inv hp, h5]
    · exact hz hzp
  have hsm : ∀ χ, HolChart χ → ContDiffOn ℝ ∞ (fun z => G (χ.symm z)) χ.target := by
    intro χ hχ z hz
    obtain ⟨g, g1, -, g3⟩ := hloc χ hχ (χ.symm z) (χ.map_target hz)
    rw [χ.right_inv hz] at g1 g3
    exact (g1.congr_of_eventuallyEq g3).contDiffWithinAt
  have hne : ∀ p, G p ≠ 0 := fun p => div_ne_zero (v2' p) (v2 p)
  have hmul : ∀ p, p ≠ o → m' p = G p * m p := by
    intro p hpo
    have hχ := holChart_chartAt (X := X) p
    have hp := mem_chart_source ℂ p
    by_cases hpx : p = x
    · rw [(value h hχ hp hpo).1 hpx, (value h' hχ hp hpo).1 hpx, mul_zero]
    · rw [hGval p hpo hpx, div_mul_cancel₀ _ ((value h hχ hp hpo).2 hpx)]
  refine ⟨G, hsm, hne, fun χ hχ => ?_, hmul⟩
  -- the equation off the two points
  have hoff : ∀ z ∈ χ.target, χ.symm z ≠ o → χ.symm z ≠ x →
      dbarC (fun ζ => G (χ.symm ζ)) z = 2 * Real.pi * I * (b' - b).1 χ z * G (χ.symm z) := by
    intro z hz hzo hzx
    have hs := χ.map_target hz
    have e1 := h.1 χ hχ _ hs hzo
    have e2 := h'.1 χ hχ _ hs hzo
    rw [χ.right_inv hz] at e1 e2
    have e3 : DifferentiableAt ℝ (fun ζ => G (χ.symm ζ)) z :=
      ((hsm χ hχ).contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp)
    have e4 := dbarC_mul e3 (e1.1.differentiableAt (by simp))
    have e5 : (fun ζ => m' (χ.symm ζ)) =ᶠ[𝓝 z] fun ζ => G (χ.symm ζ) * m (χ.symm ζ) := by
      have : ∀ᶠ ζ in 𝓝 z, χ.symm ζ ≠ o := (χ.symm.continuousAt hz).eventually_ne hzo
      filter_upwards [this] with ζ hζ using hmul _ hζ
    rw [← dbarC_congr e5, e2.2, e1.2, hmul _ hzo] at e4
    have e6 : m (χ.symm z) ≠ 0 := (value h hχ hs hzo).2 hzx
    have e7 : (b' - b).1 χ z = b'.1 χ z - b.1 χ z := rfl
    refine mul_right_cancel₀ e6 ?_
    rw [e7]
    linear_combination -e4
  intro z hz
  by_cases hz' : χ.symm z ≠ o ∧ χ.symm z ≠ x
  · exact hoff z hz hz'.1 hz'.2
  · have hs := χ.map_target hz
    have hev : (fun w => dbarC (fun ζ => G (χ.symm ζ)) w) =ᶠ[𝓝[≠] z]
        fun w => 2 * Real.pi * I * (b' - b).1 χ w * G (χ.symm w) := by
      have h1 := eventually_ne χ hs o
      have h2 := eventually_ne χ hs x
      rw [χ.right_inv hz] at h1 h2
      filter_upwards [h1, h2] with w hw hw' using hoff w hw.1 hw.2 hw'.2
    have c1 : ContinuousAt (dbarC fun ζ => G (χ.symm ζ)) z :=
      (contDiffOn_dbarC χ.open_target (hsm χ hχ)).continuousOn.continuousAt (χ.open_target.mem_nhds hz)
    have c2 : ContinuousAt (fun w => 2 * Real.pi * I * (b' - b).1 χ w * G (χ.symm w)) z :=
      (continuousAt_const.mul (((b' - b).2.1 χ hχ).continuousOn.continuousAt (χ.open_target.mem_nhds hz))).mul
        ((hsm χ hχ).continuousOn.continuousAt (χ.open_target.mem_nhds hz))
    exact tendsto_nhds_unique_of_eventuallyEq (c1.tendsto.mono_left nhdsWithin_le_nhds)
      (c2.tendsto.mono_left nhdsWithin_le_nhds) hev

/-- **The maximum principle**: a function without zeros that satisfies the equation of a gauge has a constant
modulus. -/
theorem norm_const [CompactSpace X] [ConnectedSpace X] {a : closedForms X} {G : X → ℂ}
    (hs : ∀ χ, HolChart χ → ContDiffOn ℝ ∞ (fun z => G (χ.symm z)) χ.target)
    (hd : ∀ χ, HolChart χ → ∀ z ∈ χ.target,
      dbarC (fun ζ => G (χ.symm ζ)) z = 2 * Real.pi * I * a.1 χ z * G (χ.symm z)) :
    ∃ p, ∀ q, ‖G q‖ = ‖G p‖ := by
  have hc : Continuous G := continuous_of_forall_chart fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x,
    continuousOn_of_chart (hs _ (holChart_chartAt x)).continuousOn⟩
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.norm.continuousOn
  have hmax : ∀ q, ‖G q‖ ≤ ‖G p‖ := fun q => hp (mem_univ q)
  refine ⟨p, fun q => ?_⟩
  let S : Set X := {q | ‖G q‖ = ‖G p‖}
  have hcl : IsClosed S := isClosed_eq hc.norm continuous_const
  have hop : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    set χ := chartAt ℂ q with hχdef
    have hχ : HolChart χ := holChart_chartAt q
    have hqs : q ∈ χ.source := mem_chart_source ℂ q
    obtain ⟨V, ψ, hV, hqV, hψ⟩ := Twist.exists_isPrim a q
    let H : ℂ → ℂ := fun z => G (χ.symm z) * Twist.e (-ψ (χ.symm z))
    have hnear : ∀ᶠ z in 𝓝 (χ q), z ∈ χ.target ∧ χ.symm z ∈ V := by
      have h1 := χ.symm.isOpen_inter_preimage hV
      exact h1.mem_nhds ⟨χ.map_source hqs, by rw [mem_preimage, χ.left_inv hqs]; exact hqV⟩
    have hH : ∀ᶠ z in 𝓝 (χ q), DifferentiableAt ℂ H z := by
      filter_upwards [hnear] with z hz
      have h2 := hψ χ hχ (χ.symm z) hz.2 (χ.map_target hz.1)
      rw [χ.right_inv hz.1] at h2
      have h3 : DifferentiableAt ℝ (fun ζ => G (χ.symm ζ)) z :=
        ((hs χ hχ).contDiffAt (χ.open_target.mem_nhds hz.1)).differentiableAt (by simp)
      have h4 : DifferentiableAt ℝ (fun ζ => -ψ (χ.symm ζ)) z := (h2.1.differentiableAt (by simp)).neg
      have h5 : DifferentiableAt ℝ (fun ζ => Twist.e (-ψ (χ.symm ζ))) z :=
        DifferentiableAt.comp (g := Twist.e) z (Twist.contDiff_e.differentiable (by simp) _) h4
      refine hol_of_dbarC (h3.mul h5) ?_
      have h6 : dbarC (fun ζ => ((-ψ (χ.symm ζ) : ℝ) : ℂ)) z = -a.1 χ z := by
        have h7 : (fun ζ => ((-ψ (χ.symm ζ) : ℝ) : ℂ)) = fun ζ => (-1 : ℂ) * (ψ (χ.symm ζ) : ℂ) := by
          funext ζ; push_cast; ring
        have h8 : DifferentiableAt ℝ (fun ζ => (ψ (χ.symm ζ) : ℂ)) z :=
          ofRealCLM.differentiableAt.comp z (h2.1.differentiableAt (by simp))
        rw [h7, dbarC_mul (differentiableAt_const _) h8, dbarC_const, h2.2]
        ring
      change dbarC (fun ζ => G (χ.symm ζ) * Twist.e (-ψ (χ.symm ζ))) z = 0
      rw [dbarC_mul h3 h5, hd χ hχ z hz.1, Twist.dbarC_e h4, h6]
      ring
    have hHn : ∀ z, ‖H z‖ = ‖G (χ.symm z)‖ := fun z => by rw [norm_mul, Twist.norm_e, mul_one]
    have hlm : IsLocalMax (norm ∘ H) (χ q) := Filter.Eventually.of_forall fun z => by
      change ‖H z‖ ≤ ‖H (χ q)‖
      rw [hHn, hHn, χ.left_inv hqs, show ‖G q‖ = ‖G p‖ from hq]
      exact hmax _
    have h8 := Complex.eventually_eq_of_isLocalMax_norm hH hlm
    have h9 : ∀ᶠ y in 𝓝 q, H (χ y) = H (χ q) := (χ.continuousAt hqs).eventually h8
    filter_upwards [h9, χ.open_source.mem_nhds hqs] with y hy hy'
    have h10 := congrArg norm hy
    rw [hHn, hHn, χ.left_inv hy', χ.left_inv hqs] at h10
    exact h10.trans hq
  have huniv : S = univ := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨p, rfl⟩
  exact (huniv ▸ mem_univ q : q ∈ S)

end DivFun

/-- **Uniqueness**: two such functions for the same point differ by a constant and a gauge. -/
theorem IsDivFun.unique {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {o x : X} {b b' : closedForms X} {m m' : X → ℂ}
    (h : IsDivFun o x b m) (h' : IsDivFun o x b' m') :
    ∃ (c : ℂ) (G : X → ℂ), c ≠ 0 ∧ IsGauge (b' - b) G ∧ ∀ y, y ≠ o → m' y = c * G y * m y := by
  obtain ⟨G, h1, h2, h3, h4⟩ := DivFun.exists_quotient h h'
  obtain ⟨p, hp⟩ := DivFun.norm_const h1 h3
  have hM : ((‖G p‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h2 p))
  refine ⟨(‖G p‖ : ℝ), fun y => ((‖G p‖ : ℝ) : ℂ)⁻¹ * G y, hM, ⟨fun y => ?_, fun χ hχ => ?_, fun χ hχ z hz => ?_⟩,
    fun y hy => ?_⟩
  · rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, hp y, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h2 p))]
  · exact contDiffOn_const.mul (h1 χ hχ)
  · have h5 : DifferentiableAt ℝ (fun ζ => G (χ.symm ζ)) z :=
      ((h1 χ hχ).contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp)
    rw [dbarC_mul (differentiableAt_const _) h5, dbarC_const, h3 χ hχ z hz]
    ring
  · rw [h4 y hy, mul_inv_cancel_left₀ hM]

end LaughlinBerry
