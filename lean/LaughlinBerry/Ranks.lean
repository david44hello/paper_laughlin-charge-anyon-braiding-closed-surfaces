-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.FluxCurv

@[expose] public section

/-!
# The ground space with pins as a Laughlin space

The ground space with the divisor `D` is the space of Laughlin states of the line `𝓛(-D)`: the condition on
the first jet of a pair implies, by antisymmetry, that the wave function vanishes to third order along the
diagonals. The line `𝓛(-D)` has the degree `Q - k`. So the theorem of Klevtsov and Zvonkine gives the
dimension `3ᵍ`, the Chern character over the fluxes, and the absence of states for one more pin.

* `Ranks.third_iff`: the jet condition and the third order along the diagonal are the same. Near a point all
  twisted sections are the multiples of one smooth function by holomorphic functions (`Ranks.exists_gauge`).
* `Ranks.laughlin_iff`, `Ranks.ground_iff`: both conditions in an orthonormal basis of sections.
* `Ranks.Red`, `Ranks.exists_red`: the line `𝓛(-D)`, built by the removal of one point after the other. Its
  sections include into those of `𝓛` at every flux at once.
* `Ranks.degree_red`: one point lowers the degree by one, because the logarithm of the smoothing weight has
  the mass `-4π` (`Ranks.integral_laplacian_logProf`).
* `Ranks.laughlin_red`: the Laughlin states of `𝓛(-D)` are the ground states with the divisor `D`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

namespace Ranks

/-! ### The twisted equation in a chart -/

section local_calculus

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The function `f` of the coordinate of `χ` is smooth at `z` and solves `∂̄ f = 2πi a⁰¹ f` there. -/
def TwAt (a : closedForms X) (χ : OpenPartialHomeomorph X ℂ) (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ContDiffAt ℝ ∞ f z ∧ dbarC f z = 2 * Real.pi * I * a.1 χ z * f z

variable {a : closedForms X} {χ χ' : OpenPartialHomeomorph X ℂ} {f g : ℂ → ℂ} {z : ℂ}

lemma TwAt.congr (h : TwAt a χ f z) (e : g =ᶠ[𝓝 z] f) : TwAt a χ g z :=
  ⟨h.1.congr_of_eventuallyEq e, by rw [dbarC_congr e, h.2, e.eq_of_nhds]⟩

lemma TwAt.hol_mul (hg : AnalyticAt ℂ g z) (h : TwAt a χ f z) :
    TwAt a χ (fun ζ => g ζ * f ζ) z := by
  refine ⟨((hg.contDiffAt (n := ∞)).restrict_scalars ℝ).mul h.1, ?_⟩
  rw [dbarC_mul (hg.differentiableAt.restrictScalars ℝ) (h.1.differentiableAt (by simp)),
    dbarC_of_hol hg.differentiableAt, h.2]
  ring

lemma TwAt.comp (hχ : HolChart χ) (hχ' : HolChart χ') {x : X} (hx : x ∈ χ.source)
    (hx' : x ∈ χ'.source) (h : TwAt a χ' f (χ' x)) :
    TwAt a χ (fun z => f (χ' (χ.symm z))) (χ x) := by
  have han := trans_analyticAt hχ hχ' hx hx'
  have e : χ' (χ.symm (χ x)) = χ' x := by rw [χ.left_inv hx]
  have h1 : ContDiffAt ℝ ∞ f (χ' (χ.symm (χ x))) := by rw [e]; exact h.1
  refine ⟨ContDiffAt.comp (g := f) (f := fun z => χ' (χ.symm z)) (χ x) h1
    ((han.contDiffAt (n := ∞)).restrict_scalars ℝ), ?_⟩
  rw [dbarC_comp_hol (F := f) (φ := fun z => χ' (χ.symm z)) (h1.differentiableAt (by simp))
    han.differentiableAt, e, h.2, a.2.2.1 χ χ' hχ hχ' x ⟨hx, hx'⟩]
  simp only [e]
  ring

/-- **The local gauge**: near every point the solutions of the twisted equation are the multiples of one
smooth function without zeros by holomorphic functions. -/
lemma exists_gauge [IsManifold 𝓘(ℂ) ω X] (a : closedForms X) (hχ : HolChart χ) {z₀ : ℂ}
    (hz₀ : z₀ ∈ χ.target) : ∃ G : ℂ → ℂ, (∀ z, G z ≠ 0) ∧ ContDiffAt ℝ ∞ G z₀ ∧
      (∀ g, AnalyticAt ℂ g z₀ → ∀ᶠ z in 𝓝 z₀, TwAt a χ (fun ζ => G ζ * g ζ) z) ∧
      ∀ f, (∀ᶠ z in 𝓝 z₀, TwAt a χ f z) → AnalyticAt ℂ (fun z => (G z)⁻¹ * f z) z₀ := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 χ.open_target _ hz₀
  obtain ⟨ψ, -, hs, hd⟩ := LineData.exists_primitive a hχ hr hb
  have hψ (z : ℂ) (hz : z ∈ Metric.ball z₀ r) : ContDiffAt ℝ ∞ ψ z :=
    hs.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
  have hG (z : ℂ) (hz : z ∈ Metric.ball z₀ r) : TwAt a χ (fun ζ => Twist.e (ψ ζ)) z :=
    ⟨Twist.contDiff_e.contDiffAt.comp z (hψ z hz), by
      rw [Twist.dbarC_e ((hψ z hz).differentiableAt (by simp)), hd z hz]⟩
  have hball : ∀ᶠ z in 𝓝 z₀, z ∈ Metric.ball z₀ r := Metric.ball_mem_nhds z₀ hr
  refine ⟨fun ζ => Twist.e (ψ ζ), fun z => Twist.e_ne _, (hG z₀ (Metric.mem_ball_self hr)).1,
    fun g hg => ?_, fun f hf => ?_⟩
  · filter_upwards [hball, hg.eventually_analyticAt] with z hz hgz
    exact ((hG z hz).hol_mul hgz).congr (Filter.Eventually.of_forall fun ζ => mul_comm _ _)
  · rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hball, hf] with z hz hfz
    have h1 : ContDiffAt ℝ ∞ (fun ζ => (Twist.e (ψ ζ))⁻¹ * f ζ) z :=
      ((hG z hz).1.inv (Twist.e_ne _)).mul hfz.1
    refine hol_of_dbarC (h1.differentiableAt (by simp)) ?_
    have h2 : f = fun ζ => Twist.e (ψ ζ) * ((Twist.e (ψ ζ))⁻¹ * f ζ) := by
      funext ζ
      rw [mul_inv_cancel_left₀ (Twist.e_ne _)]
    have h3 := hfz.2
    have h4 := dbarC_mul (F := fun ζ => Twist.e (ψ ζ)) (G := fun ζ => (Twist.e (ψ ζ))⁻¹ * f ζ)
      ((hG z hz).1.differentiableAt (by simp)) (h1.differentiableAt (by simp))
    rw [← h2, h3, (hG z hz).2] at h4
    have h5 : Twist.e (ψ z) * ((Twist.e (ψ z))⁻¹ * f z) = f z :=
      mul_inv_cancel_left₀ (Twist.e_ne _) _
    have h6 : Twist.e (ψ z) * dbarC (fun ζ => (Twist.e (ψ ζ))⁻¹ * f ζ) z = 0 := by
      simp only at h4
      linear_combination -h4 - 2 * Real.pi * I * a.1 χ z * h5
    exact (mul_eq_zero.1 h6).resolve_left (Twist.e_ne _)

variable [MeasurableSpace X] {M : LineData X}

lemma twisted_twAt {s : M.E.ι → X → ℂ} (hs : M.IsTwisted a s) {i : M.E.ι} {x : X}
    (hx : x ∈ (M.E.chart i).source) :
    TwAt a (M.E.chart i) (fun z => s i ((M.E.chart i).symm z)) (M.E.chart i x) :=
  ⟨hs.1.contDiffAt i hx, by
    have h1 := hs.2 i x hx
    rw [HolLine.dbar_of_mem s hx] at h1
    simp only [h1, (M.E.chart i).left_inv hx]⟩

lemma twisted_ev {s : M.E.ι → X → ℂ} (hs : M.IsTwisted a s) {i : M.E.ι} {x : X}
    (hx : x ∈ (M.E.chart i).source) :
    ∀ᶠ z in 𝓝 (M.E.chart i x), TwAt a (M.E.chart i) (fun z => s i ((M.E.chart i).symm z)) z := by
  filter_upwards [(M.E.chart i).open_target.mem_nhds ((M.E.chart i).map_source hx)] with z hz
  have h1 := twisted_twAt hs ((M.E.chart i).map_target hz)
  rwa [(M.E.chart i).right_inv hz] at h1

lemma isTwisted_of {s : M.E.ι → X → ℂ}
    (h1 : ∀ i, ∀ x ∈ (M.E.chart i).source,
      TwAt a (M.E.chart i) (fun z => s i ((M.E.chart i).symm z)) (M.E.chart i x))
    (h2 : ∀ i j, ∀ x ∈ (M.E.chart i).source ∩ (M.E.chart j).source, s i x = M.E.g i j x * s j x)
    (h3 : ∀ i, ∀ x ∉ (M.E.chart i).source, s i x = 0) : M.IsTwisted a s := by
  refine ⟨⟨fun i z hz => ?_, h2, h3⟩, fun i x hx => ?_⟩
  · have h4 := (h1 i _ ((M.E.chart i).map_target hz)).1
    rw [(M.E.chart i).right_inv hz] at h4
    exact h4.contDiffWithinAt
  · have h4 := (h1 i x hx).2
    simp only [(M.E.chart i).left_inv hx] at h4
    rw [HolLine.dbar_of_mem s hx, h4]

end local_calculus

/-! ### An antisymmetric form in two variables -/

section antisymm

variable {κ : Type} [Fintype κ] {b : κ → κ → ℂ}

lemma antisymm_sum (hb : ∀ l m, b l m = -b m l) (u : κ → ℂ) :
    ∑ l, ∑ m, b l m * u l * u m = 0 := by
  have h1 : ∑ l, ∑ m, b l m * u l * u m = -∑ l, ∑ m, b l m * u l * u m := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hb m l]
    ring
  exact self_eq_neg.1 h1

/-- If the derivative in the first variable vanishes on the diagonal, the form vanishes there to the
third order. -/
lemma order_three (hb : ∀ l m, b l m = -b m l) {h : κ → ℂ → ℂ} {z₀ : ℂ}
    (hh : ∀ l, AnalyticAt ℂ (h l) z₀)
    (H : ∀ᶠ z in 𝓝 z₀, ∑ l, ∑ m, b l m * deriv (h l) z * h m z = 0) :
    (fun z => ∑ l, (∑ m, b l m * h m z₀) * h l z) =O[𝓝 z₀] fun z => (z - z₀) ^ 3 := by
  set c : κ → ℂ := fun l => ∑ m, b l m * h m z₀ with hc
  set p : ℂ → ℂ := fun z => ∑ l, c l * h l z with hp
  have hexp (u : κ → ℂ) : ∑ l, c l * u l = ∑ l, ∑ m, b l m * u l * h m z₀ := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hpa : AnalyticAt ℂ p z₀ :=
    Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (hh l)
  have hd1 : deriv p =ᶠ[𝓝 z₀] fun z => ∑ l, c l * deriv (h l) z := by
    have h1 : ∀ᶠ z in 𝓝 z₀, ∀ l, AnalyticAt ℂ (h l) z :=
      Filter.eventually_all.2 fun l => (hh l).eventually_analyticAt
    filter_upwards [h1] with z hz
    exact (HasDerivAt.fun_sum fun l _ =>
      ((hz l).differentiableAt.hasDerivAt.const_mul (c l))).deriv
  have hd2 : deriv (deriv p) z₀ = ∑ l, c l * deriv (deriv (h l)) z₀ := by
    rw [hd1.deriv_eq]
    exact (HasDerivAt.fun_sum fun l _ =>
      ((hh l).deriv.differentiableAt.hasDerivAt.const_mul (c l))).deriv
  have hq : ∑ l, ∑ m, b l m * deriv (deriv (h l)) z₀ * h m z₀ = 0 := by
    have h1 : HasDerivAt (fun z => ∑ l, ∑ m, b l m * deriv (h l) z * h m z)
        (∑ l, ∑ m, (b l m * deriv (deriv (h l)) z₀ * h m z₀ +
          b l m * deriv (h l) z₀ * deriv (h m) z₀)) z₀ :=
      HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun m _ =>
        ((hh l).deriv.differentiableAt.hasDerivAt.const_mul (b l m)).mul
          (hh m).differentiableAt.hasDerivAt
    have h2 : (fun z => ∑ l, ∑ m, b l m * deriv (h l) z * h m z) =ᶠ[𝓝 z₀] fun _ => 0 := H
    have h3 := h1.deriv
    rw [h2.deriv_eq, deriv_const] at h3
    simp only [Finset.sum_add_distrib] at h3
    rw [antisymm_sum hb fun l => deriv (h l) z₀, add_zero] at h3
    exact h3.symm
  have hord : ((3 : ℕ) : ℕ∞) ≤ analyticOrderAt p z₀ := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hpa]
    intro i hi
    interval_cases i
    · rw [iteratedDeriv_zero, hp]
      simp only
      rw [hexp]
      exact antisymm_sum hb fun l => h l z₀
    · rw [iteratedDeriv_one, hd1.eq_of_nhds, hexp]
      exact H.self_of_nhds
    · rw [iteratedDeriv_succ, iteratedDeriv_one, hd2, hexp]
      exact hq
  obtain ⟨g, hg, hpg⟩ := (natCast_le_analyticOrderAt hpa).1 hord
  have h1 : (fun z => (z - z₀) ^ 3 * g z) =O[𝓝 z₀] fun z => (z - z₀) ^ 3 * (1 : ℂ) :=
    (Asymptotics.isBigO_refl _ _).mul (hg.continuousAt.tendsto.isBigO_one ℂ)
  simp only [mul_one] at h1
  exact h1.congr' (hpg.mono fun z hz => hz.symm) Filter.EventuallyEq.rfl

end antisymm

/-! ### Third order along the diagonal -/

section third

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] (M : LineData X)
  {κ : Type} [Fintype κ]

/-- The value of the trivialization `i` in the measurable unit frame. -/
def frm (i : M.E.ι) (x : X) : ℂ := (√(M.w.w (M.j x) x) : ℂ) * M.E.g (M.j x) i x

lemma sqrt_w_ne (x : X) : (√(M.w.w (M.j x) x) : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (Real.sqrt_pos.2 (M.w.pos _ x (M.j_mem x))).ne'

variable {M}

lemma frm_ne {i : M.E.ι} {x : X} (hx : x ∈ (M.E.chart i).source) : frm M i x ≠ 0 :=
  mul_ne_zero (sqrt_w_ne M x) (M.E.g_ne _ _ x ⟨M.j_mem x, hx⟩)

lemma flat_frm {s : M.E.ι → X → ℂ} (hs : M.E.IsSection s) {i : M.E.ι} {x : X}
    (hx : x ∈ (M.E.chart i).source) : M.flat s x = frm M i x * s i x := by
  rw [LineData.flat, hs.change (M.j x) i x ⟨M.j_mem x, hx⟩, frm, mul_assoc]

variable (M)

/-- The form `b` in the sections `S`, with a derivative in the first variable, vanishes at `(x, x)`. -/
def JetZero (S : κ → M.E.ι → X → ℂ) (b : κ → κ → ℂ) (x : X) : Prop :=
  ∀ i, x ∈ (M.E.chart i).source → ∑ l, ∑ m, b l m *
    dC (fun z => S l i ((M.E.chart i).symm z)) (M.E.chart i x) * S m i x = 0

/-- The form `b` in the sections `S`, with the second variable at the point `x`. -/
def col (S : κ → M.E.ι → X → ℂ) (b : κ → κ → ℂ) (x : X) : M.E.ι → X → ℂ :=
  fun i y => ∑ l, (∑ m, b l m * M.flat (S m) x) * S l i y

variable {M}

lemma isSection_sum {S : κ → M.E.ι → X → ℂ} (hS : ∀ l, M.E.IsSection (S l)) (c : κ → ℂ) :
    M.E.IsSection fun i y => ∑ l, c l * S l i y where
  smooth i := ContDiffOn.sum fun l _ => contDiffOn_const.mul ((hS l).smooth i)
  change i j x hx := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(hS l).change i j x hx]
    ring
  zero i x hx := Finset.sum_eq_zero fun l _ => by rw [(hS l).zero i x hx, mul_zero]

lemma col_isSection {S : κ → M.E.ι → X → ℂ} (hS : ∀ l, M.E.IsSection (S l)) (b : κ → κ → ℂ) (x : X) :
    M.E.IsSection (col M S b x) := isSection_sum hS _

lemma dC_sum {σ : κ → ℂ → ℂ} {z : ℂ} (h : ∀ l, DifferentiableAt ℝ (σ l) z) (c : κ → ℂ) :
    dC (fun ζ => ∑ l, c l * σ l ζ) z = ∑ l, c l * dC (σ l) z := by
  have h1 : HasFDerivAt (fun ζ => ∑ l, c l * σ l ζ) (∑ l, c l • fderiv ℝ (σ l) z) z :=
    HasFDerivAt.fun_sum fun l _ => (h l).hasFDerivAt.const_mul (c l)
  simp only [dC, h1.fderiv, sum_apply, smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **From the jet condition near a point to the third order.** -/
lemma jet_to_third [IsManifold 𝓘(ℂ) ω X] {a : closedForms X} {S : κ → M.E.ι → X → ℂ}
    {b : κ → κ → ℂ} (hS : ∀ l, M.IsTwisted a (S l)) (hb : ∀ l m, b l m = -b m l) {x₀ : X}
    (H : ∀ᶠ x in 𝓝 x₀, JetZero M S b x) : M.VanishTo (col M S b x₀) x₀ 3 := by
  set i := M.E.idx x₀ with hi
  have hx₀ : x₀ ∈ (M.E.chart i).source := M.E.idx_mem x₀
  set χ := M.E.chart i with hχ
  set z₀ := χ x₀ with hz₀
  have hzt : z₀ ∈ χ.target := χ.map_source hx₀
  have hsymm : χ.symm z₀ = x₀ := χ.left_inv hx₀
  obtain ⟨G, hG0, hGc, hG1, hG2⟩ := exists_gauge a (M.E.chart_hol i) hzt
  set h : κ → ℂ → ℂ := fun l z => (G z)⁻¹ * S l i (χ.symm z) with hh
  have hσ (l : κ) (z : ℂ) : S l i (χ.symm z) = G z * h l z := by
    rw [hh]; simp only; rw [mul_inv_cancel_left₀ (hG0 z)]
  have hha (l : κ) : AnalyticAt ℂ (h l) z₀ := hG2 _ (twisted_ev (hS l) hx₀)
  have hGd : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ G z := by
    filter_upwards [hG1 (fun _ => 1) analyticAt_const] with z hz
    have h1 := hz.1.differentiableAt (by simp)
    simpa only [mul_one] using h1
  have hhd : ∀ᶠ z in 𝓝 z₀, ∀ l, AnalyticAt ℂ (h l) z :=
    Filter.eventually_all.2 fun l => (hha l).eventually_analyticAt
  have hcont : Filter.Tendsto χ.symm (𝓝 z₀) (𝓝 x₀) := by
    have h1 := χ.symm.continuousAt (x := z₀) hzt
    rwa [ContinuousAt, hsymm] at h1
  have H' : ∀ᶠ z in 𝓝 z₀, ∑ l, ∑ m, b l m * deriv (h l) z * h m z = 0 := by
    filter_upwards [hcont.eventually H, χ.open_target.mem_nhds hzt, hGd, hhd] with z h1 h2 h3 h4
    have h5 := h1 i (χ.map_target h2)
    rw [← hχ, χ.right_inv h2] at h5
    have h6 (l : κ) : dC (fun ζ => S l i (χ.symm ζ)) z = dC G z * h l z + G z * deriv (h l) z := by
      have h7 : (fun ζ => S l i (χ.symm ζ)) = fun ζ => G ζ * h l ζ := funext fun ζ => hσ l ζ
      rw [h7, dC_mul h3 ((h4 l).differentiableAt.restrictScalars ℝ), dC_of_hol (h4 l).differentiableAt]
    have h8 : dC G z * G z * ∑ l, ∑ m, b l m * h l z * h m z +
        G z ^ 2 * ∑ l, ∑ m, b l m * deriv (h l) z * h m z = 0 := by
      rw [← h5]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
      rw [h6 l, hσ m z]
      ring
    rw [antisymm_sum hb, mul_zero, zero_add] at h8
    exact (mul_eq_zero.1 h8).resolve_left (pow_ne_zero 2 (hG0 z))
  have h3 := order_three hb hha H'
  have hGO : G =O[𝓝 z₀] fun _ => (1 : ℂ) := hGc.continuousAt.tendsto.isBigO_one ℂ
  have h4 := (hGO.mul h3).const_mul_left (frm M i x₀ * G z₀)
  have h5 := h4.comp_tendsto (χ.continuousAt hx₀).tendsto
  refine h5.congr' ?_ (Filter.Eventually.of_forall fun x => one_mul _)
  filter_upwards [χ.open_source.mem_nhds hx₀] with x hx
  simp only [Function.comp_apply]
  change _ = ∑ l, (∑ m, b l m * M.flat (S m) x₀) * S l i x
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h6 : S l i x = G (χ x) * h l (χ x) := by rw [← hσ, χ.left_inv hx]
  have h7 : ∑ m, b l m * M.flat (S m) x₀ = frm M i x₀ * G z₀ * ∑ m, b l m * h m z₀ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h8 : S m i x₀ = G z₀ * h m z₀ := by rw [← hσ, hsymm]
    rw [flat_frm (hS m).1 hx₀, h8]
    ring
  rw [h6, h7]
  ring

/-- **From the third order to the jet condition.** -/
lemma third_to_jet {S : κ → M.E.ι → X → ℂ} {b : κ → κ → ℂ} (hS : ∀ l, M.E.IsSection (S l)) {x₀ : X}
    (H : M.VanishTo (col M S b x₀) x₀ 3) : JetZero M S b x₀ := by
  intro i hx₀
  have h1 := (Twist.vanishTo_iff M (col_isSection hS b x₀) hx₀).1 H
  set χ := M.E.chart i with hχ
  set z₀ := χ x₀ with hz₀
  have hzt : z₀ ∈ χ.target := χ.map_source hx₀
  have hsymm : χ.symm z₀ = x₀ := χ.left_inv hx₀
  have hcont : Filter.Tendsto χ.symm (𝓝 z₀) (𝓝 x₀) := by
    have h1 := χ.symm.continuousAt (x := z₀) hzt
    rwa [ContinuousAt, hsymm] at h1
  set c : κ → ℂ := fun l => ∑ m, b l m * M.flat (S m) x₀ with hc
  set f : ℂ → ℂ := fun z => ∑ l, c l * S l i (χ.symm z) with hf
  have h2 : f =O[𝓝 z₀] fun z => (z - z₀) ^ 3 := by
    refine (h1.comp_tendsto hcont).congr' (Filter.Eventually.of_forall fun z => rfl) ?_
    filter_upwards [χ.open_target.mem_nhds hzt] with z hz
    simp only [Function.comp_apply, χ.right_inv hz]
  have h3 : (fun z : ℂ => (z - z₀) ^ 3) =o[𝓝 z₀] fun z => z - z₀ := by
    have h4 : Filter.Tendsto (fun z : ℂ => z - z₀) (𝓝 z₀) (𝓝 0) := by
      have h5 : ContinuousAt (fun z : ℂ => z - z₀) z₀ := by fun_prop
      rwa [ContinuousAt, sub_self] at h5
    have h6 := (Asymptotics.isLittleO_pow_id (𝕜 := ℂ) (n := 3) (by norm_num)).comp_tendsto h4
    exact h6
  have h0 : f z₀ = 0 := h2.eq_zero_imp.self_of_nhds (by simp)
  have h4 : HasFDerivAt f (0 : ℂ →L[ℝ] ℂ) z₀ := by
    rw [hasFDerivAt_iff_isLittleO]
    simpa [h0] using h2.trans_isLittleO h3
  have h5 : dC f z₀ = 0 := by simp [dC, h4.fderiv]
  rw [hf, dC_sum (σ := fun l z => S l i (χ.symm z)) (fun l => (hS l).differentiableAt i hx₀)] at h5
  refine (mul_eq_zero.1 ?_).resolve_left (frm_ne hx₀)
  rw [← h5, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hc]
  simp only
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [flat_frm (hS m) hx₀]
  ring

/-- The jet condition is closed: it holds everywhere if it holds off a finite set. -/
lemma jet_closed [T1Space X] {S : κ → M.E.ι → X → ℂ} {b : κ → κ → ℂ} (hS : ∀ l, M.E.IsSection (S l))
    {F : Set X} (hF : F.Finite) (H : ∀ x ∉ F, JetZero M S b x) (x₀ : X) : JetZero M S b x₀ := by
  intro i hx₀
  set χ := M.E.chart i with hχ
  set z₀ := χ x₀ with hz₀
  have hzt : z₀ ∈ χ.target := χ.map_source hx₀
  have hsymm : χ.symm z₀ = x₀ := χ.left_inv hx₀
  have hcont : Filter.Tendsto χ.symm (𝓝 z₀) (𝓝 x₀) := by
    have h1 := χ.symm.continuousAt (x := z₀) hzt
    rwa [ContinuousAt, hsymm] at h1
  set q : ℂ → ℂ := fun z => ∑ l, ∑ m, b l m * dC (fun ζ => S l i (χ.symm ζ)) z * S m i (χ.symm z)
    with hq
  have h1 : ContinuousAt q z₀ := by
    refine tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun m _ => ?_
    have h2 := (contDiffOn_dC χ.open_target ((hS l).smooth i)).continuousOn.continuousAt
      (χ.open_target.mem_nhds hzt)
    have h3 := ((hS m).smooth i).continuousOn.continuousAt (χ.open_target.mem_nhds hzt)
    exact (h2.tendsto.const_mul (b l m)).mul h3.tendsto
  have h2 : ∀ᶠ z in 𝓝[≠] z₀, q z = 0 := by
    have h3 : (F \ {x₀})ᶜ ∈ 𝓝 x₀ := (hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds (hcont.eventually h3),
      nhdsWithin_le_nhds (χ.open_target.mem_nhds hzt), self_mem_nhdsWithin] with z h4 h5 h6
    have h7 : χ.symm z ∉ F := fun h8 => h4 ⟨h8, fun h9 => h6 (by
      have h10 := χ.right_inv h5
      rw [mem_singleton_iff.1 h9] at h10
      exact h10.symm)⟩
    have h8 := H _ h7 i (χ.map_target h5)
    rw [← hχ, χ.right_inv h5] at h8
    exact h8
  have h3 : Filter.Tendsto q (𝓝[≠] z₀) (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℂ))).congr' (h2.mono fun z hz => hz.symm)
  have h4 : q z₀ = 0 := tendsto_nhds_unique (h1.tendsto.mono_left nhdsWithin_le_nhds) h3
  rw [hq] at h4
  simp only [hsymm] at h4
  exact h4

/-- **The jet condition and the third order along the diagonal are the same.** -/
theorem third_iff [T1Space X] [IsManifold 𝓘(ℂ) ω X] {a : closedForms X} {S : κ → M.E.ι → X → ℂ}
    {b : κ → κ → ℂ} (hS : ∀ l, M.IsTwisted a (S l)) (hb : ∀ l m, b l m = -b m l) {F : Set X}
    (hF : F.Finite) :
    (∀ x, JetZero M S b x) ↔ ∀ x ∉ F, M.VanishTo (col M S b x) x 3 :=
  ⟨fun H _ _ => jet_to_third hS hb (Filter.Eventually.of_forall H),
    fun H => jet_closed (fun l => (hS l).1) hF fun x hx => third_to_jet (fun l => (hS l).1) (H x hx)⟩

end third

/-! ### The states in a basis of sections -/

section states

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] (M : LineData X)

variable {M} in
lemma twisted_sum {κ : Type} [Fintype κ] {a : closedForms X} {S : κ → M.E.ι → X → ℂ}
    (hS : ∀ l, M.IsTwisted a (S l)) (c : κ → ℂ) : M.IsTwisted a fun i y => ∑ l, c l * S l i y := by
  have h1 := isSection_sum (fun l => (hS l).1) c
  refine ⟨h1, fun i x hx => ?_⟩
  have h2 (l : κ) := (hS l).1.differentiableAt i hx
  have h3 : HasFDerivAt (fun z => ∑ l, c l * S l i ((M.E.chart i).symm z))
      (∑ l, c l • fderiv ℝ (fun z => S l i ((M.E.chart i).symm z)) (M.E.chart i x)) (M.E.chart i x) :=
    HasFDerivAt.fun_sum fun l _ => (h2 l).hasFDerivAt.const_mul (c l)
  have h4 : M.E.dbar (fun i y => ∑ l, c l * S l i y) i x = ∑ l, c l * M.E.dbar (S l) i x := by
    simp only [HolLine.dbar_of_mem _ hx]
    simp only [dbarC, h3.fderiv, sum_apply, smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [h4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(hS l).2 i x hx]
  ring

variable {M} in
lemma rep_sum {n : ℕ} {a : closedForms X} {e : Fin n → M.Space} {S : Fin n → M.E.ι → X → ℂ}
    (h : ∀ l, M.Rep a (e l) (S l)) (c : Fin n → ℂ) :
    M.Rep a (∑ l, c l • e l) fun i y => ∑ l, c l * S l i y := by
  refine ⟨twisted_sum (fun l => (h l).1) c, ?_⟩
  have h1 : ∀ᵐ x ∂M.ν, ∀ l, (c l • e l : M.Space) x = c l * M.flat (S l) x := by
    refine ae_all_iff.2 fun l => ?_
    filter_upwards [(h l).2, Lp.coeFn_smul (c l) (e l)] with x h1 h2
    rw [h2, Pi.smul_apply, h1, smul_eq_mul]
  filter_upwards [Solve.lp_sum_coe fun l => c l • e l, h1] with x h2 h3
  rw [h2]
  simp only [LineData.flat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h3 l, LineData.flat]
  ring

/-- An orthonormal basis of the sections of the lowest level that vanish on `D`. -/
structure Basis (a : closedForms X) (D : X →₀ ℕ) where
  n : ℕ
  e : Fin n → M.Space
  S : Fin n → M.E.ι → X → ℂ
  mem : ∀ l, e l ∈ M.Uvan a D
  rep : ∀ l, M.Rep a (e l) (S l)
  van : ∀ l p, M.VanishTo (S l) p (D p)
  span : ∀ f ∈ M.Uvan a D, f = ∑ l, ⟪e l, f⟫_ℂ • e l
  orth : ∀ (c : Fin n → ℂ) l, ⟪e l, ∑ m, c m • e m⟫_ℂ = c l

lemma exists_basis [IsManifold 𝓘(ℂ) ω X] (a : closedForms X) (D : X →₀ ℕ)
    [FiniteDimensional ℂ (M.Uvan a D)] : Nonempty (Basis M a D) := by
  set b := stdOrthonormalBasis ℂ (M.Uvan a D)
  have h1 (l) := (LineData.mem_Uvan_iff M a D (b l : M.Space)).1 (b l).2
  choose S hS hv using h1
  refine ⟨⟨_, fun l => (b l : M.Space), S, fun l => (b l).2, hS, hv, fun f hf => ?_, fun c l => ?_⟩⟩
  · have h2 := congrArg (Submodule.subtype _) (b.sum_repr ⟨f, hf⟩)
    rw [map_sum] at h2
    simp only [map_smul, Submodule.subtype_apply] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [b.repr_apply_apply]
    rfl
  · have h2 : Orthonormal ℂ fun l => (b l : M.Space) :=
      b.orthonormal.comp_linearIsometry (M.Uvan a D).subtypeₗᵢ
    exact h2.inner_right_fintype c l

variable {M} {a : closedForms X} {D : X →₀ ℕ}

lemma Uvan_le_U [IsManifold 𝓘(ℂ) ω X] : M.Uvan a D ≤ M.U a := by
  intro f hf
  obtain ⟨s, hs, -⟩ := (LineData.mem_Uvan_iff M a D f).1 hf
  exact (Solve.mem_U_iff M a f).2 ⟨s, hs⟩

/-- The section of a vector is given by its coefficients. -/
lemma Basis.section_eq [BorelSpace X] [M.ν.IsOpenPosMeasure] (B : Basis M a D) {f : M.Space}
    (hf : f ∈ M.Uvan a D) {s : M.E.ι → X → ℂ} (hs : M.Rep a f s) :
    s = fun i y => ∑ l, ⟪B.e l, f⟫_ℂ * B.S l i y := by
  have h1 := rep_sum B.rep fun l => ⟪B.e l, f⟫_ℂ
  rw [← B.span f hf] at h1
  exact LineData.Rep.unique M hs h1

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (W : FockRep M.Space F)

/-- The matrix element `⟪η, a(e l) a(e m) ψ⟫`. -/
def bform (B : Basis M a D) (η ψ : F) (l m : Fin B.n) : ℂ := ⟪η, W.a (B.e l) (W.a (B.e m) ψ)⟫_ℂ

lemma anti_apply (f g : M.Space) (ψ : F) : W.a f (W.a g ψ) = -W.a g (W.a f ψ) := by
  have h1 := congrArg (fun T : F →L[ℂ] F => T ψ) (W.anti f g)
  exact eq_neg_of_add_eq_zero_left h1

lemma bform_anti (B : Basis M a D) (η ψ : F) (l m : Fin B.n) :
    bform W B η ψ l m = -bform W B η ψ m l := by
  rw [bform, anti_apply, inner_neg_right, bform]

lemma a_sum {n : ℕ} (e : Fin n → M.Space) (c : Fin n → ℂ) (ψ : F) :
    W.a (∑ l, c l • e l) ψ = ∑ l, conj (c l) • W.a (e l) ψ := by
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LinearMap.map_smulₛₗ]
  rfl

lemma inner_a_sum {n : ℕ} (e : Fin n → M.Space) (c d : Fin n → ℂ) (η ψ : F) :
    ⟪η, W.a (∑ l, c l • e l) (W.a (∑ m, d m • e m) ψ)⟫_ℂ =
      ∑ l, ∑ m, ⟪η, W.a (e l) (W.a (e m) ψ)⟫_ℂ * conj (c l) * conj (d m) := by
  rw [a_sum, inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [a_sum, map_sum, inner_smul_right, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, inner_smul_right]
  ring

/-- **The third order condition of the Laughlin states, in a basis.** -/
theorem laughlin_iff [IsManifold 𝓘(ℂ) ω X] [BorelSpace X] [M.ν.IsOpenPosMeasure] (B : Basis M a 0)
    (ψ : F) :
    (∀ x k, M.IsEval a x k → ∀ (η : F) (φ : M.Space) s, M.Rep a φ s →
      (∀ f ∈ M.U a, ⟪f, φ⟫_ℂ = ⟪η, W.a f (W.a k ψ)⟫_ℂ) → M.VanishTo s x 3) ↔
    ∀ η x, M.VanishTo (col M B.S (bform W B η ψ) x) x 3 := by
  constructor
  · intro H η x
    set k : M.Space := ∑ m, conj (M.flat (B.S m) x) • B.e m with hk
    set c : Fin B.n → ℂ := fun l => ∑ m, bform W B η ψ l m * M.flat (B.S m) x with hc
    refine H x k ⟨Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (B.mem m), fun f s hf => ?_⟩
      η (∑ l, c l • B.e l) _ (rep_sum B.rep c) fun f hf => ?_
    · have hfU : f ∈ M.Uvan a 0 := (Solve.mem_U_iff M a f).2 ⟨s, hf⟩
      rw [B.section_eq hfU hf, hk, sum_inner]
      simp only [LineData.flat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [inner_smul_left, conj_conj]
      ring
    · have h1 := B.span f hf
      conv_rhs => rw [h1, hk, inner_a_sum]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [inner_smul_right, hc]
      simp only [conj_conj, inner_conj_symm]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [bform]
      ring
  · intro H x k hk η φ s hs hφ
    have hφU : φ ∈ M.Uvan a 0 := (Solve.mem_U_iff M a φ).2 ⟨s, hs⟩
    have h1 : s = col M B.S (bform W B η ψ) x := by
      rw [B.section_eq hφU hs]
      funext i y
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      rw [hφ _ (B.mem l)]
      conv_lhs => rw [B.span k hk.1, a_sum, map_sum, inner_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, inner_smul_right, inner_conj_symm, hk.2 _ _ (B.rep m), bform]
      ring
    rw [h1]
    exact H η x

lemma Basis.sub_mem_orthogonal (B : Basis M a D) (u : M.Space) :
    u - ∑ l, ⟪B.e l, u⟫_ℂ • B.e l ∈ (M.Uvan a D)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro f hf
  rw [B.span f hf, sum_inner]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [inner_smul_left, inner_sub_right, B.orth (fun l => ⟪B.e l, u⟫_ℂ) l, sub_self, mul_zero]

lemma Basis.a_proj (B : Basis M a D) {ψ : F} (hψ : ∀ f ∈ (M.Uvan a D)ᗮ, W.a f ψ = 0) (u : M.Space) :
    W.a u ψ = W.a (∑ l, ⟪B.e l, u⟫_ℂ • B.e l) ψ := by
  have h1 := hψ _ (B.sub_mem_orthogonal u)
  rw [map_sub, sub_apply] at h1
  exact sub_eq_zero.1 h1

/-- The value of a state at a jet, in the basis. -/
lemma Basis.jet_eq [IsManifold 𝓘(ℂ) ω X] (B : Basis M a D) {ψ : F}
    (hψ : ∀ f ∈ (M.Uvan a D)ᗮ, W.a f ψ = 0) {i : M.E.ι} {x : X} {u₀ u₁ : M.Space}
    (hu : M.IsJet a i x u₀ u₁) (η : F) :
    ⟪η, W.a u₁ (W.a u₀ ψ)⟫_ℂ = ∑ l, ∑ m, bform W B η ψ l m *
      dC (fun z => B.S l i ((M.E.chart i).symm z)) (M.E.chart i x) * B.S m i x := by
  rw [B.a_proj W hψ u₀, anti_apply, B.a_proj W hψ u₁, ← anti_apply, inner_a_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  rw [inner_conj_symm, inner_conj_symm, (hu.2.2 _ _ (B.rep l)).2, (hu.2.2 _ _ (B.rep m)).1]
  rfl

/-- The jets exist. -/
lemma exists_jet [IsManifold 𝓘(ℂ) ω X] [BorelSpace X] [M.ν.IsOpenPosMeasure] (B : Basis M a 0)
    {i : M.E.ι} {x : X} (hx : x ∈ (M.E.chart i).source) : ∃ u₀ u₁, M.IsJet a i x u₀ u₁ := by
  refine ⟨∑ m, conj (B.S m i x) • B.e m,
    ∑ m, conj (dC (fun z => B.S m i ((M.E.chart i).symm z)) (M.E.chart i x)) • B.e m,
    Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (B.mem m),
    Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (B.mem m), fun f s hf => ?_⟩
  have hfU : f ∈ M.Uvan a 0 := (Solve.mem_U_iff M a f).2 ⟨s, hf⟩
  rw [B.section_eq hfU hf]
  constructor
  · rw [sum_inner]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_smul_left, conj_conj, mul_comm]
  · rw [dC_sum (σ := fun l z => B.S l i ((M.E.chart i).symm z))
      (fun l => (B.rep l).1.1.differentiableAt i hx), sum_inner]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_smul_left, conj_conj, mul_comm]

/-- **The jet condition of the ground states, in a basis.** -/
theorem ground_iff [IsManifold 𝓘(ℂ) ω X] [BorelSpace X] [M.ν.IsOpenPosMeasure] (B₀ : Basis M a 0)
    (B : Basis M a D) {ψ : F} (hψ : ∀ f ∈ (M.Uvan a D)ᗮ, W.a f ψ = 0) :
    (∀ i, ∀ x ∈ (M.E.chart i).source, ∀ u₀ u₁, M.IsJet a i x u₀ u₁ → W.a u₁ (W.a u₀ ψ) = 0) ↔
      ∀ η x, JetZero M B.S (bform W B η ψ) x := by
  constructor
  · intro H η x i hx
    obtain ⟨u₀, u₁, hu⟩ := exists_jet B₀ hx
    rw [← B.jet_eq W hψ hu η, H i x hx u₀ u₁ hu, inner_zero_right]
  · intro H i x hx u₀ u₁ hu
    refine ext_inner_left ℂ fun η => ?_
    rw [B.jet_eq W hψ hu η, inner_zero_right]
    exact H η x i hx

/-- **Ground states and Laughlin states** for a line with a finite-dimensional lowest level. -/
theorem ground_eq [T1Space X] [IsManifold 𝓘(ℂ) ω X] [BorelSpace X] [M.ν.IsOpenPosMeasure]
    [FiniteDimensional ℂ (M.U a)] (N : ℕ) : M.ground W a 0 N = M.laughlin W a N := by
  have : FiniteDimensional ℂ (M.Uvan a 0) := inferInstanceAs (FiniteDimensional ℂ (M.U a))
  obtain ⟨B⟩ := exists_basis M a 0
  have h1 : {ψ | ψ ∈ W.sector N ∧ (∀ f ∈ (M.U a)ᗮ, W.a f ψ = 0) ∧
      ∀ x k, M.IsEval a x k → ∀ (η : F) (φ : M.Space) s, M.Rep a φ s →
        (∀ f ∈ M.U a, ⟪f, φ⟫_ℂ = ⟪η, W.a f (W.a k ψ)⟫_ℂ) → M.VanishTo s x 3} =
      (M.ground W a 0 N : Set F) := by
    ext ψ
    refine and_congr_right fun _ => and_congr_right fun h2 => ?_
    rw [laughlin_iff W B ψ, ground_iff W B B h2]
    refine forall_congr' fun η => ?_
    rw [third_iff (fun l => (B.rep l).1) (bform_anti W B η ψ) finite_empty]
    simp
  rw [LineData.laughlin, h1, Submodule.span_eq]

end states

/-! ### The area measure -/

section area

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] [BorelSpace X]
  {h h' : SurfMetric X} {μ μ' : Measure X}

omit [ChartedSpace ℂ X] in
lemma chart_aemeasurable (χ : OpenPartialHomeomorph X ℂ) (μ : Measure X) :
    AEMeasurable χ (μ.restrict χ.source) :=
  χ.continuousOn.aemeasurable χ.open_source.measurableSet

omit [ChartedSpace ℂ X] in
lemma symm_aemeasurable (χ : OpenPartialHomeomorph X ℂ) (g : ℂ → ℝ) :
    AEMeasurable χ.symm ((volume.restrict χ.target).withDensity fun z => ENNReal.ofReal (g z)) :=
  (χ.continuousOn_symm.aemeasurable χ.open_target.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

/-- On the domain of a chart the area measure is determined by its density. -/
lemma area_restrict (hμ : h.IsArea μ) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) :
    μ.restrict χ.source =
      ((volume.restrict χ.target).withDensity fun z => ENNReal.ofReal (h.dens χ z)).map χ.symm := by
  rw [← hμ χ hχ, AEMeasurable.map_map_of_aemeasurable (by
    rw [hμ χ hχ]; exact symm_aemeasurable χ _) (chart_aemeasurable χ μ)]
  have h1 : (χ.symm ∘ χ : X → X) =ᵐ[μ.restrict χ.source] id := by
    filter_upwards [ae_restrict_mem χ.open_source.measurableSet] with x hx
    exact χ.left_inv hx
  rw [Measure.map_congr h1, Measure.map_id]

omit [BorelSpace X] in
/-- A measure is determined by its restrictions to the domains of the holomorphic charts. -/
lemma measure_ext_chart [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] {μ μ' : Measure X}
    (H : ∀ χ : OpenPartialHomeomorph X ℂ, HolChart χ → μ.restrict χ.source = μ'.restrict χ.source) :
    μ = μ' := by
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := X)).elim_nhds_subcover
    (fun x : X => (chartAt ℂ x).source)
    fun x _ => (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)
  refine Measure.ext_of_iUnion_eq_univ (s := fun x : t => (chartAt ℂ (x : X)).source) ?_
    fun x => H _ (holChart_chartAt _)
  refine eq_univ_of_univ_subset (ht.trans fun x hx => ?_)
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
  exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩

/-- The quotient of the densities of two metrics. -/
def ratio (h h' : SurfMetric X) (x : X) : ℝ :=
  h'.dens (chartAt ℂ x) (chartAt ℂ x x) / h.dens (chartAt ℂ x) (chartAt ℂ x x)

omit [MeasurableSpace X] [BorelSpace X] in
lemma ratio_eq [IsManifold 𝓘(ℂ) ω X] {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {x : X}
    (hx : x ∈ χ.source) : ratio h h' x = h'.dens χ (χ x) / h.dens χ (χ x) := by
  have hc := holChart_chartAt (X := X) x
  have hx' := mem_chart_source ℂ x
  have h1 := norm_ne_zero_iff.2 (deriv_trans_ne h hχ hc hx hx')
  rw [h'.change _ _ hχ hc x ⟨hx, hx'⟩, h.change _ _ hχ hc x ⟨hx, hx'⟩,
    mul_div_mul_right _ _ (pow_ne_zero 2 h1), ratio]

omit [MeasurableSpace X] [BorelSpace X] in
lemma ratio_pos [IsManifold 𝓘(ℂ) ω X] (x : X) : 0 < ratio h h' x :=
  div_pos (h'.pos _ (holChart_chartAt x) _ (mem_chart_target ℂ x))
    (h.pos _ (holChart_chartAt x) _ (mem_chart_target ℂ x))

omit [MeasurableSpace X] [BorelSpace X] in
lemma ratio_smooth [IsManifold 𝓘(ℂ) ω X] : SmoothFun (ratio h h') := by
  intro χ hχ
  refine ((h'.smooth χ hχ).div (h.smooth χ hχ) fun z hz => (h.pos χ hχ z hz).ne').congr fun z hz => ?_
  rw [ratio_eq hχ (χ.map_target hz), χ.right_inv hz]
  rfl

/-- The area measures of two metrics differ by the quotient of the densities. -/
lemma area_withDensity [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] (hμ : h.IsArea μ) (hμ' : h'.IsArea μ') :
    μ' = μ.withDensity fun x => ENNReal.ofReal (ratio h h' x) := by
  have hr : Measurable fun x => ENNReal.ofReal (ratio h h' x) :=
    (ratio_smooth (h := h) (h' := h')).continuous.measurable.ennreal_ofReal
  refine measure_ext_chart fun χ hχ => ?_
  have hs := χ.open_source.measurableSet
  have ht := χ.open_target.measurableSet
  have hd : AEMeasurable (fun z => ENNReal.ofReal (h.dens χ z)) (volume.restrict χ.target) :=
    ((h.smooth χ hχ).continuousOn.aemeasurable ht).ennreal_ofReal
  have hsy : AEMeasurable χ.symm (volume.restrict χ.target) := χ.continuousOn_symm.aemeasurable ht
  rw [restrict_withDensity hs, area_restrict hμ' hχ, area_restrict hμ hχ]
  ext A hA
  have h1 := lintegral_withDensity_eq_lintegral_mul₀ hd
    (g := fun z => A.indicator (fun x => ENNReal.ofReal (ratio h h' x)) (χ.symm z))
    ((hr.indicator hA).comp_aemeasurable hsy)
  rw [Measure.map_apply_of_aemeasurable (symm_aemeasurable χ _) hA, withDensity_apply _ hA,
    ← lintegral_indicator hA, lintegral_map' (hr.indicator hA).aemeasurable (symm_aemeasurable χ _),
    h1, withDensity_apply₀ _ (hsy.nullMeasurable hA), ← lintegral_indicator₀ (hsy.nullMeasurable hA)]
  refine setLIntegral_congr_fun ht fun z hz => ?_
  by_cases h2 : χ.symm z ∈ A
  · have h3 : z ∈ χ.symm ⁻¹' A := h2
    simp only [Pi.mul_apply]
    rw [indicator_of_mem h3, indicator_of_mem h2, ratio_eq hχ (χ.map_target hz), χ.right_inv hz,
      ← ENNReal.ofReal_mul (h.pos χ hχ z hz).le, mul_div_cancel₀ _ (h.pos χ hχ z hz).ne']
  · have h3 : z ∉ χ.symm ⁻¹' A := h2
    simp only [Pi.mul_apply]
    rw [indicator_of_notMem h3, indicator_of_notMem h2, mul_zero]

/-- Points have no area. -/
lemma area_singleton [T1Space X] [IsManifold 𝓘(ℂ) ω X] (hμ : h.IsArea μ) (x : X) : μ {x} = 0 := by
  have hχ := holChart_chartAt (X := X) x
  have hx := mem_chart_source ℂ x
  have h1 : μ {x} = (μ.restrict (chartAt ℂ x).source) {x} := by
    rw [Measure.restrict_apply (measurableSet_singleton x),
      inter_eq_left.2 (singleton_subset_iff.2 hx)]
  rw [h1, area_restrict hμ hχ,
    Measure.map_apply_of_aemeasurable (symm_aemeasurable _ _) (measurableSet_singleton x)]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply' (chartAt ℂ x).open_target.measurableSet]
  refine measure_mono_null (t := {chartAt ℂ x x}) (fun z hz => ?_) (measure_singleton _)
  have h2 : (chartAt ℂ x).symm z = x := hz.1
  have h3 := (chartAt ℂ x).right_inv hz.2
  rw [h2] at h3
  exact h3.symm

/-- Nonempty open sets have a positive area. -/
lemma area_isOpenPos [IsManifold 𝓘(ℂ) ω X] (hμ : h.IsArea μ) : μ.IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ h0 => ?_⟩
  have hχ := holChart_chartAt (X := X) x
  set χ := chartAt ℂ x with hχdef
  have hxs : x ∈ χ.source := mem_chart_source ℂ x
  have h1 : (μ.restrict χ.source) U = 0 := Measure.absolutelyContinuous_of_le Measure.restrict_le_self h0
  rw [area_restrict hμ hχ, Measure.map_apply_of_aemeasurable (symm_aemeasurable _ _) hU.measurableSet]
    at h1
  have hd : AEMeasurable (fun z => ENNReal.ofReal (h.dens χ z)) (volume.restrict χ.target) :=
    ((h.smooth χ hχ).continuousOn.aemeasurable χ.open_target.measurableSet).ennreal_ofReal
  have hO : IsOpen (χ.target ∩ χ.symm ⁻¹' U) := χ.symm.isOpen_inter_preimage hU
  have h2 : volume (χ.target ∩ χ.symm ⁻¹' U) = 0 := by
    rw [withDensity_apply_eq_zero' hd] at h1
    rw [Measure.restrict_apply' χ.open_target.measurableSet] at h1
    refine measure_mono_null ?_ h1
    intro z hz
    refine ⟨⟨?_, hz.2⟩, hz.1⟩
    exact (ENNReal.ofReal_pos.2 (h.pos χ hχ z hz.1)).ne'
  refine hO.measure_ne_zero volume ⟨χ x, χ.map_source hxs, ?_⟩ h2
  rw [mem_preimage, χ.left_inv hxs]
  exact hx

omit [ChartedSpace ℂ X] in
/-- A density with finitely many zeros keeps open sets positive, if points have the measure zero. -/
lemma isOpenPos_withDensity {ν : Measure X} [hν : ν.IsOpenPosMeasure] {wt : X → ℝ} (hc : Continuous wt)
    (h0 : ∀ x, 0 ≤ wt x) (hf : {x | wt x = 0}.Finite) (hp : ∀ x, ν {x} = 0) :
    (ν.withDensity fun x => ENNReal.ofReal (wt x)).IsOpenPosMeasure := by
  refine ⟨fun U hU hne h1 => ?_⟩
  have h2 : ν ({x | ENNReal.ofReal (wt x) ≠ 0} ∩ U) = 0 :=
    (withDensity_apply_eq_zero' hc.measurable.ennreal_ofReal.aemeasurable).1 h1
  refine hU.measure_ne_zero ν hne ?_
  have h3 : ν {x | wt x = 0} = 0 := by
    rw [← biUnion_of_singleton {x | wt x = 0}]
    exact (measure_biUnion_null_iff hf.countable).2 fun x _ => hp x
  refine measure_mono_null (fun x hx => ?_) (measure_union_null h2 h3)
  by_cases h4 : wt x = 0
  · exact Or.inr h4
  · exact Or.inl ⟨(ENNReal.ofReal_pos.2 (lt_of_le_of_ne (h0 x) (Ne.symm h4))).ne', hx⟩

end area

/-! ### The change of the density in the one-particle space -/

section change

variable {X : Type} [MeasurableSpace X] {ν : Measure X}

/-- Multiplication by the square root of the density is an isometry onto. -/
theorem exists_sqrt_iso {wt : X → ℝ} (hm : Measurable wt) (h0 : ∀ x, 0 ≤ wt x)
    (hz : ν {x | wt x = 0} = 0) :
    ∃ J : Lp ℂ 2 (ν.withDensity fun x => ENNReal.ofReal (wt x)) ≃ₗᵢ[ℂ] Lp ℂ 2 ν,
      ∀ f, J f =ᵐ[ν] fun x => (√(wt x) : ℂ) * f x := by
  set ν' := ν.withDensity fun x => ENNReal.ofReal (wt x) with hν'
  have hme : Measurable fun x => ENNReal.ofReal (wt x) := hm.ennreal_ofReal
  have hs : Measurable fun x => (√(wt x) : ℂ) := continuous_ofReal.measurable.comp hm.sqrt
  have hne : ∀ᵐ x ∂ν, wt x ≠ 0 := measure_eq_zero_iff_ae_notMem.1 hz
  -- both measures have the same null sets
  have hac : ν ≪ ν' := by
    refine withDensity_absolutelyContinuous' hme.aemeasurable ?_
    filter_upwards [hne] with x hx
    exact (ENNReal.ofReal_pos.2 (lt_of_le_of_ne (h0 x) (Ne.symm hx))).ne'
  have hen (z : ℂ) (x : X) : ‖(√(wt x) : ℂ) * z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (wt x) * ‖z‖ₑ ^ (2 : ℝ) := by
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    congr 1
    rw [← ofReal_norm, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num)]
    congr 1
    rw [Real.rpow_two, Real.sq_sqrt (h0 x)]
  have hnorm {f : X → ℂ} (hf : AEStronglyMeasurable f ν') :
      eLpNorm (fun x => (√(wt x) : ℂ) * f x) 2 ν = eLpNorm f 2 ν' := by
    have h1 : AEStronglyMeasurable (fun x => (√(wt x) : ℂ) * f x) ν :=
      hs.aestronglyMeasurable.mul (hf.mono_ac hac)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) h1,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
    congr 1
    simp only [ENNReal.toReal_ofNat, hen]
    rw [hν', lintegral_withDensity_eq_lintegral_mul₀ hme.aemeasurable
      ((hf.mono_ac hac).enorm.pow_const _)]
    rfl
  have hmem (f : Lp ℂ 2 ν') : MemLp (fun x => (√(wt x) : ℂ) * f x) 2 ν := by
    rw [memLp_iff, hnorm (Lp.aestronglyMeasurable f)]
    exact Lp.eLpNorm_lt_top f
  let J₀ : Lp ℂ 2 ν' →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [hac.ae_le (Lp.coeFn_add f g)] with x hx
        rw [hx, Pi.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [hac.ae_le (Lp.coeFn_smul c f)] with x hx
        rw [hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
  let J₁ : Lp ℂ 2 ν' →ₗᵢ[ℂ] Lp ℂ 2 ν :=
    ⟨J₀, fun f => by
      change ‖(hmem f).toLp _‖ = _
      rw [Lp.norm_toLp, hnorm (Lp.aestronglyMeasurable f), Lp.norm_def]⟩
  have hsurj : Function.Surjective J₁ := by
    intro g
    have hcancel : (fun x => (√(wt x) : ℂ) * ((√(wt x) : ℂ)⁻¹ * g x)) =ᵐ[ν] g := by
      filter_upwards [hne] with x hx
      have h1 : (√(wt x) : ℂ) ≠ 0 :=
        ofReal_ne_zero.2 (Real.sqrt_pos.2 (lt_of_le_of_ne (h0 x) (Ne.symm hx))).ne'
      rw [mul_inv_cancel_left₀ h1]
    have hgm : AEStronglyMeasurable (fun x => (√(wt x) : ℂ)⁻¹ * g x) ν' :=
      (hs.inv.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)).mono_ac
        (withDensity_absolutelyContinuous _ _)
    have hg : MemLp (fun x => (√(wt x) : ℂ)⁻¹ * g x) 2 ν' := by
      rw [memLp_iff, ← hnorm hgm, eLpNorm_congr_ae hcancel]
      exact Lp.eLpNorm_lt_top g
    refine ⟨hg.toLp _, Lp.ext ?_⟩
    refine (MemLp.coeFn_toLp (hmem _)).trans (Filter.EventuallyEq.trans ?_ hcancel)
    filter_upwards [hac.ae_le (MemLp.coeFn_toLp hg)] with x hx
    rw [hx]
  exact ⟨LinearIsometryEquiv.ofSurjective J₁ hsurj, fun f => MemLp.coeFn_toLp (hmem f)⟩

end change

/-! ### Division by a coordinate -/

section division

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

omit [ChartedSpace ℂ X] in
/-- A point in the domain of a chart is not isolated. -/
lemma neBot_punctured {χ : OpenPartialHomeomorph X ℂ} {p : X} (hp : p ∈ χ.source) :
    (𝓝[≠] p).NeBot := by
  have hz := χ.map_source hp
  have h1 : Filter.Tendsto χ.symm (𝓝[≠] (χ p)) (𝓝[≠] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 := χ.symm.continuousAt (x := χ p) hz
      rw [ContinuousAt, χ.left_inv hp] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (χ.open_target.mem_nhds hz)] with z h3 h4
      intro h5
      refine h3 ?_
      have h6 := χ.right_inv h4
      rw [mem_singleton_iff.1 h5] at h6
      exact h6.symm
  exact h1.neBot

omit [ChartedSpace ℂ X] in
/-- A continuous function that vanishes to the order `k + 1` after the multiplication by a coordinate,
vanishes to the order `k`. -/
lemma isBigO_div {p : X} [(𝓝[≠] p).NeBot] {m σ : X → ℂ} (hm : ContinuousAt m p) (hσ : ContinuousAt σ p)
    (h0 : ∀ᶠ x in 𝓝 p, x ≠ p → m x ≠ 0) {k : ℕ}
    (h : (fun x => m x * σ x) =O[𝓝 p] fun x => m x ^ (k + 1)) : σ =O[𝓝 p] fun x => m x ^ k := by
  obtain ⟨C, hC⟩ := h.bound
  have h1 : ∀ᶠ x in 𝓝 p, x ≠ p → ‖σ x‖ ≤ C * ‖m x ^ k‖ := by
    filter_upwards [hC, h0] with x h2 h3 h4
    have h5 := norm_pos_iff.2 (h3 h4)
    rw [norm_mul, norm_pow, pow_succ] at h2
    rw [norm_pow]
    refine le_of_mul_le_mul_left (h2.trans_eq ?_) h5
    ring
  have h2 : ‖σ p‖ ≤ C * ‖m p ^ k‖ := by
    refine le_of_tendsto_of_tendsto (hσ.norm.tendsto.mono_left nhdsWithin_le_nhds)
      (((hm.pow k).norm.const_mul C).tendsto.mono_left nhdsWithin_le_nhds) (b := 𝓝[≠] p) ?_
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with x h3 h4
    exact h3 h4
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [h1] with x h3
  by_cases h4 : x = p
  · rw [h4]; exact h2
  · exact h3 h4

end division

/-! ### Twisted sections of `𝓛(-p)` -/

section point

open PointLine

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

/-- The inclusion of a line as a linear map. -/
def appL {E' E : HolLine X} (T : Incl E' E) : (E'.ι → X → ℂ) →ₗ[ℂ] (E.ι → X → ℂ) where
  toFun s := T.app s
  map_add' s t := by
    funext i x
    change T.app (s + t) i x = T.app s i x + T.app t i x
    by_cases hx : x ∈ (E.chart i).source
    · simp only [T.app_idx _ hx, Pi.add_apply]; ring
    · simp only [T.app_of_notMem _ hx, add_zero]
  map_smul' b s := by
    funext i x
    change T.app (b • s) i x = b * T.app s i x
    by_cases hx : x ∈ (E.chart i).source
    · simp only [T.app_idx _ hx, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [T.app_of_notMem _ hx, mul_zero]

/-- The inclusion maps twisted sections to twisted sections. -/
lemma app_twisted {M' M : LineData X} (T : Incl M'.E M.E) {a : closedForms X} {s : M'.E.ι → X → ℂ}
    (hs : M'.IsTwisted a s) : M.IsTwisted a (T.app s) := by
  refine isTwisted_of (fun i x hx => ?_) (fun i j x hx => ?_) fun i x hx => T.app_of_notMem s hx
  · have ha := M'.E.idx_mem x
    exact ((((twisted_twAt hs ha).comp (M.E.chart_hol i) (M'.E.chart_hol _) hx ha)).hol_mul
      (T.hol i _ x hx ha)).congr (T.app_ev hs.1 hx ha)
  · have ha := M'.E.idx_mem x
    rw [T.app_eq hs.1 hx.1 ha, T.app_eq hs.1 hx.2 ha, T.left i j _ x hx.1 hx.2 ha, mul_assoc]

variable {M : LineData X} {p : X} (D : Disc M.E p)

/-- The value at `p` of the quotient of a twisted section by the coordinate exists. -/
lemma exists_quot_value [IsManifold 𝓘(ℂ) ω X] {a : closedForms X} {t : M.E.ι → X → ℂ}
    (ht : M.IsTwisted a t) (h0 : t D.i₀ p = 0) : ∃ v : ℂ,
      TwAt a (D.chart none) (fun z => if z = D.c p then v else
        (z - D.c p)⁻¹ * t D.i₀ ((D.chart none).symm z)) (D.c p) := by
  set χ := D.chart none with hχ
  have hχh : HolChart χ := holChart_restr D.hc D.isOpen
  have hp : p ∈ χ.source := D.mem_none.2 D.mem
  have hz₀ : D.c p ∈ χ.target := χ.map_source hp
  have hsymm : χ.symm (D.c p) = p := χ.left_inv hp
  obtain ⟨G, hG0, hGc, hG1, hG2⟩ := exists_gauge a hχh hz₀
  have hf : ∀ᶠ z in 𝓝 (D.c p), TwAt a χ (fun z => t D.i₀ (χ.symm z)) z := by
    filter_upwards [χ.open_target.mem_nhds hz₀] with z hz
    have hx := χ.map_target hz
    have hx' := D.sub' (D.mem_none.1 hx)
    have h1 := (twisted_twAt ht hx').comp hχh (M.E.chart_hol D.i₀) hx hx'
    rw [χ.right_inv hz] at h1
    refine h1.congr ?_
    have h2 := ev_trans (c' := M.E.chart D.i₀) hx hx'
    rw [χ.right_inv hz] at h2
    filter_upwards [h2] with ζ hζ
    simp only [hζ.2]
  have hH := hG2 _ hf
  have hH0 : ((1 : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z => (G z)⁻¹ * t D.i₀ (χ.symm z)) (D.c p) := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hH]
    intro i hi
    interval_cases i
    rw [iteratedDeriv_zero, hsymm, h0, mul_zero]
  obtain ⟨K, hK, hKe⟩ := (natCast_le_analyticOrderAt hH).1 hH0
  refine ⟨G (D.c p) * K (D.c p), (hG1 K hK).self_of_nhds.congr ?_⟩
  filter_upwards [hKe] with z hz
  split_ifs with h1
  · rw [h1]
  · have h2 : z - D.c p ≠ 0 := sub_ne_zero.2 h1
    have h3 : t D.i₀ (χ.symm z) = G z * ((z - D.c p) * K z) := by
      rw [pow_one, smul_eq_mul] at hz
      rw [← hz, mul_inv_cancel_left₀ (hG0 z)]
    rw [h3]
    field_simp

variable [T2Space X]

/-! ### The line `𝓛(-p)` with its measure and its measurable frame -/

variable {wt : X → ℝ} {t₀ : ℝ}

omit [T2Space X] in
lemma good_zero (hg : D.Good wt t₀) : wt p = 0 := by
  rw [hg.eq p D.mem, Disc.m, sub_self, norm_zero]
  simp

omit [T2Space X] in
lemma good_nonneg (hg : D.Good wt t₀) (x : X) : 0 ≤ wt x := by
  by_cases hx : x = p
  · rw [hx, good_zero D hg]
  · exact (hg.pos x hx).le

variable [BorelSpace X]

open Classical in
variable (M p) in
/-- The measurable choice of a trivialization: the new one at `p`, and the old ones elsewhere. -/
def redJ (x : X) : Option M.E.ι := if x = p then none else some (M.j x)

omit [T2Space X] [BorelSpace X] in
lemma redJ_self : redJ M p p = none := ite_eq_left rfl

omit [T2Space X] [BorelSpace X] in
lemma redJ_ne {x : X} (hx : x ≠ p) : redJ M p x = some (M.j x) := ite_eq_right hx

omit [T2Space X] [BorelSpace X] in
lemma redJ_mem [T2Space X] (x : X) : x ∈ (D.chart (redJ M p x)).source := by
  by_cases hx : x = p
  · subst hx
    rw [redJ_self]
    exact D.mem_none.2 D.mem
  · rw [redJ_ne hx]
    exact D.mem_some.2 ⟨M.j_mem x, hx⟩

lemma redJ_meas (b : Option M.E.ι) : MeasurableSet (redJ M p ⁻¹' {b}) := by
  match b with
  | none =>
    have h1 : redJ M p ⁻¹' {none} = {p} := by
      ext x
      by_cases hx : x = p
      · subst hx; simp [redJ_self]
      · simp [redJ_ne hx, hx]
    rw [h1]
    exact measurableSet_singleton p
  | some i =>
    have h1 : redJ M p ⁻¹' {some i} = M.j ⁻¹' {i} ∩ {p}ᶜ := by
      ext x
      by_cases hx : x = p
      · subst hx; simp [redJ_self]
      · simp [redJ_ne hx, hx]
    rw [h1]
    exact (M.j_meas i).inter (measurableSet_singleton p).compl

/-- The line `𝓛(-p)`, with the measure multiplied by the weight. -/
def redData (hg : D.Good wt t₀) : LineData X where
  E := D.line
  w := Disc.weight M.w hg
  ν := M.ν.withDensity fun x => ENNReal.ofReal (wt x)
  j := redJ M p
  j_mem := redJ_mem D
  j_meas := redJ_meas
  j_fin := by
    refine ((M.j_fin.image some).insert none).subset ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : x = p
    · subst hx
      rw [redJ_self]
      exact mem_insert _ _
    · rw [redJ_ne hx]
      exact mem_insert_of_mem _ ⟨M.j x, mem_range_self x, rfl⟩

variable {D} (hg : D.Good wt t₀)

lemma redData_j {x : X} (hx : x ≠ p) : (redData D hg).j x = some (M.j x) := redJ_ne hx

/-- The inclusion multiplies the components in the unit frames by the square root of the weight. -/
lemma flat_app {s : Option M.E.ι → X → ℂ} (hs : D.line.IsSection s) (x : X) :
    M.flat (D.incl.app s) x = (√(wt x) : ℂ) * (redData D hg).flat s x := by
  have hi := M.j_mem x
  by_cases hx : x = p
  · have h1 : D.incl.app s (M.j x) x = 0 := by
      rw [hx] at hi ⊢
      rw [Incl.app_eq D.incl hs hi (a := none) (D.mem_none.2 D.mem)]
      change M.E.g _ D.i₀ p * D.m p * _ = 0
      rw [Disc.m, sub_self, mul_zero, zero_mul]
    rw [LineData.flat, h1, hx, good_zero D hg]
    simp
  · have ha : x ∈ (D.line.chart (some (M.j x))).source := D.mem_some.2 ⟨hi, hx⟩
    change (√(M.w.w (M.j x) x) : ℂ) * D.incl.app s (M.j x) x = (√(wt x) : ℂ) *
      ((√(D.wfun M.w wt t₀ (redJ M p x) x) : ℂ) * s (redJ M p x) x)
    rw [redJ_ne hx, Incl.app_eq D.incl hs hi ha]
    change _ * (M.E.g (M.j x) (M.j x) x * _) = _ * ((√(M.w.w (M.j x) x / wt x) : ℂ) * _)
    rw [g_self M.E hi, one_mul, ← mul_assoc, ← ofReal_mul, ← Real.sqrt_mul (good_nonneg D hg x),
      mul_div_cancel₀ _ (hg.pos x hx).ne']

/-- The order of vanishing at `q` grows by one if `q = p`. -/
lemma vanishTo_app {a : closedForms X} {s : Option M.E.ι → X → ℂ}
    (hs : (redData D hg).IsTwisted a s) (q : X) (m : ℕ) :
    M.VanishTo (D.incl.app s) q (m + (Finsupp.single p 1 : X →₀ ℕ) q) ↔
      (redData D hg).VanishTo s q m := by
  have hts : M.E.IsSection (D.incl.app s) := (app_twisted (M' := redData D hg) (M := M) D.incl hs).1
  by_cases hq : q = p
  · subst hq
    have hi := D.sub' D.mem
    have ha : q ∈ ((redData D hg).E.chart none).source := D.mem_none.2 D.mem
    rw [Finsupp.single_eq_same, Twist.vanishTo_iff M hts hi,
      Twist.vanishTo_iff (redData D hg) hs.1 ha]
    change _ ↔ s none =O[𝓝 q] fun x => D.m x ^ m
    have hcoord : (fun x => M.E.chart D.i₀ x - M.E.chart D.i₀ q) =O[𝓝 q] D.m :=
      Twist.coord_isBigO D.hc (M.E.chart_hol _) (D.sub D.mem) hi
    have hcoord' : D.m =O[𝓝 q] fun x => M.E.chart D.i₀ x - M.E.chart D.i₀ q :=
      Twist.coord_isBigO (M.E.chart_hol _) D.hc hi (D.sub D.mem)
    have hev : D.incl.app s D.i₀ =ᶠ[𝓝 q] fun x => D.m x * s none x := by
      filter_upwards [D.isOpen.mem_nhds D.mem] with x hx
      have h1 : D.incl.app s D.i₀ x = D.incl.G D.i₀ none x * s none x :=
        Incl.app_eq D.incl hs.1 (D.sub' hx) (D.mem_none.2 hx)
      rw [h1]
      change M.E.g D.i₀ D.i₀ x * D.m x * _ = _
      rw [g_self M.E (D.sub' hx), one_mul]
    constructor
    · intro h
      have : (𝓝[≠] q).NeBot := neBot_punctured (D.sub D.mem)
      refine isBigO_div (m := D.m) ?_ ?_ ?_
        ((h.trans (hcoord.pow (m + 1))).congr' hev Filter.EventuallyEq.rfl)
      · exact (D.c.continuousAt (D.sub D.mem)).sub continuousAt_const
      · exact (hs.1.continuousOn none).continuousAt (((redData D hg).E.chart none).open_source.mem_nhds ha)
      · filter_upwards [D.isOpen.mem_nhds D.mem] with x hx hxq
        exact D.m_ne (D.sub hx) hxq
    · intro h
      refine (((Asymptotics.isBigO_refl D.m (𝓝 q)).mul h).congr' hev.symm ?_).trans
        (hcoord'.pow (m + 1))
      exact Filter.Eventually.of_forall fun x => (pow_succ' _ _).symm
  · have hi := M.E.idx_mem q
    have ha : q ∈ ((redData D hg).E.chart (some (M.E.idx q))).source := D.mem_some.2 ⟨hi, hq⟩
    rw [Finsupp.single_eq_of_ne hq, add_zero, Twist.vanishTo_iff M hts hi,
      Twist.vanishTo_iff (redData D hg) hs.1 ha]
    have hev : D.incl.app s (M.E.idx q) =ᶠ[𝓝 q] s (some (M.E.idx q)) := by
      filter_upwards [((redData D hg).E.chart (some (M.E.idx q))).open_source.mem_nhds ha] with x hx
      have hx' := D.mem_some.1 hx
      have h1 : D.incl.app s (M.E.idx q) x = D.incl.G (M.E.idx q) (some (M.E.idx q)) x * _ :=
        Incl.app_eq D.incl hs.1 hx'.1 hx
      rw [h1]
      change M.E.g _ _ x * _ = _
      rw [g_self M.E hx'.1, one_mul]
    exact ⟨fun h => h.congr' hev Filter.EventuallyEq.rfl,
      fun h => h.congr' hev.symm Filter.EventuallyEq.rfl⟩

open Classical in
variable (D) in
/-- The quotient of a twisted section by the section that vanishes at `p`, with the value `v` at `p`. -/
def quot (t : M.E.ι → X → ℂ) (v : ℂ) : Option M.E.ι → X → ℂ
  | some i, x => if x ∈ (D.chart (some i)).source then t i x else 0
  | none, x => if x ∈ D.V then (if x = p then v else (D.m x)⁻¹ * t D.i₀ x) else 0

variable {t : M.E.ι → X → ℂ} {v : ℂ}

omit [T2Space X] [BorelSpace X] in
lemma quot_some {i : M.E.ι} {x : X} (hx : x ∈ (D.chart (some i)).source) :
    quot D t v (some i) x = t i x := ite_eq_left hx

open Classical in
omit [T2Space X] [BorelSpace X] in
lemma quot_none {x : X} (hx : x ∈ D.V) :
    quot D t v none x = if x = p then v else (D.m x)⁻¹ * t D.i₀ x := ite_eq_left hx

omit [T2Space X] [BorelSpace X] in
lemma m_mul_quot (h0 : t D.i₀ p = 0) {x : X} (hx : x ∈ D.V) :
    D.m x * quot D t v none x = t D.i₀ x := by
  classical
  rw [quot_none hx]
  split_ifs with h2
  · rw [h2, h0, Disc.m, sub_self, zero_mul]
  · rw [mul_inv_cancel_left₀ (D.m_ne (D.sub hx) h2)]

/-- The quotient is a twisted section of `𝓛(-p)`. -/
lemma quot_twisted {a : closedForms X} (ht : M.IsTwisted a t) (h0 : t D.i₀ p = 0)
    (hv : TwAt a (D.chart none) (fun z => if z = D.c p then v else
        (z - D.c p)⁻¹ * t D.i₀ ((D.chart none).symm z)) (D.c p)) :
    (redData D hg).IsTwisted a (quot D t v) := by
  classical
  refine isTwisted_of (fun b x hx => ?_) (fun b b' x hx => ?_) fun b x hx => ?_
  · have hx' : x ∈ (D.chart b).source := hx
    have hev : ∀ᶠ z in 𝓝 (D.chart b x), z ∈ (D.chart b).target :=
      (D.chart b).open_target.mem_nhds ((D.chart b).map_source hx')
    change TwAt a (D.chart b) (fun z => quot D t v b ((D.chart b).symm z)) (D.chart b x)
    -- a component of the section in the new chart
    have hcomp : ∀ i : M.E.ι, x ∈ (M.E.chart i).source →
        TwAt a (D.chart b) (fun z => t i ((D.chart b).symm z)) (D.chart b x) := by
      intro i hi
      refine ((twisted_twAt ht hi).comp (D.chart_hol b) (M.E.chart_hol i) hx' hi).congr ?_
      filter_upwards [ev_trans (c' := M.E.chart i) hx' hi] with ζ hζ
      simp only [hζ.2]
    match b, hx', hev, hcomp with
    | some i, hx, hev, hcomp =>
      refine (hcomp _ (D.mem_some.1 hx).1).congr ?_
      filter_upwards [hev] with z hz
      exact quot_some ((D.chart (some i)).map_target hz)
    | none, hx, hev, hcomp =>
      have hV := D.mem_none.1 hx
      by_cases hxp : x = p
      · subst hxp
        refine TwAt.congr (f := fun z => if z = D.c x then v else
          (z - D.c x)⁻¹ * t D.i₀ ((D.chart none).symm z)) hv ?_
        filter_upwards [hev] with z hz
        have hy := D.mem_none.1 ((D.chart none).map_target hz)
        have hcz : D.c ((D.chart none).symm z) = z := (D.chart none).right_inv hz
        have hiff : (D.chart none).symm z = x ↔ z = D.c x :=
          ⟨fun h => hcz.symm.trans (congrArg D.c h), fun h => D.c.injOn (D.sub hy) (D.sub D.mem) (by rw [hcz, h])⟩
        rw [quot_none hy, Disc.m, hcz]
        simp only [hiff]
      · refine ((hcomp _ (D.sub' hV)).hol_mul (g := fun z => (D.m ((D.chart none).symm z))⁻¹) ?_).congr ?_
        · refine (D.m_analyticAt (D.chart_hol none) hx (D.sub hV)).inv ?_
          rw [(D.chart none).left_inv hx]
          exact D.m_ne (D.sub hV) hxp
        · have hne : ∀ᶠ z in 𝓝 (D.chart none x), (D.chart none).symm z ≠ p := by
            have h1 := (D.chart none).symm.continuousAt (x := D.chart none x)
              ((D.chart none).map_source hx)
            refine h1.eventually_ne ?_
            rwa [(D.chart none).left_inv hx]
          filter_upwards [hev, hne] with z hz hzp
          rw [quot_none (D.mem_none.1 ((D.chart none).map_target hz)), ite_eq_right hzp]
  · obtain ⟨ha, hb⟩ : x ∈ (D.chart b).source ∩ (D.chart b').source := hx
    change quot D t v b x = D.g b b' x * quot D t v b' x
    match b, b', ha, hb with
    | some i, some j, ha, hb =>
      rw [quot_some ha, quot_some hb]
      exact ht.1.change i j x ⟨(D.mem_some.1 ha).1, (D.mem_some.1 hb).1⟩
    | some i, none, ha, hb =>
      have hV := D.mem_none.1 hb
      change _ = M.E.g i D.i₀ x * D.m x * _
      rw [quot_some ha, mul_assoc, m_mul_quot h0 hV]
      exact ht.1.change i D.i₀ x ⟨(D.mem_some.1 ha).1, D.sub' hV⟩
    | none, some j, ha, hb =>
      have hV := D.mem_none.1 ha
      have hm := D.m_ne (D.sub hV) (D.mem_some.1 hb).2
      refine mul_left_cancel₀ hm ?_
      change _ = D.m x * (M.E.g D.i₀ j x * (D.m x)⁻¹ * _)
      rw [quot_some hb, m_mul_quot h0 hV,
        ht.1.change D.i₀ j x ⟨D.sub' hV, (D.mem_some.1 hb).1⟩]
      field_simp
    | none, none, ha, hb => exact (one_mul _).symm
  · have hx' : x ∉ (D.chart b).source := hx
    match b, hx' with
    | some i, hx => exact ite_eq_right hx
    | none, hx => exact ite_eq_right fun h => hx (D.mem_none.2 h)

omit [BorelSpace X] in
lemma app_quot (ht : M.E.IsSection t) (h0 : t D.i₀ p = 0) : D.incl.app (quot D t v) = t := by
  funext i x
  by_cases hi : x ∈ (M.E.chart i).source
  swap
  · exact (D.incl.app_of_notMem (quot D t v) hi).trans (ht.zero i x hi).symm
  have ha : x ∈ (D.chart (D.line.idx x)).source := D.line.idx_mem x
  refine (D.incl.app_idx (quot D t v) hi).trans ?_
  change D.G i (D.line.idx x) x * quot D t v (D.line.idx x) x = t i x
  generalize D.line.idx x = b at ha
  match b, ha with
  | some k, ha =>
    rw [quot_some ha]
    exact (ht.change i k x ⟨hi, (D.mem_some.1 ha).1⟩).symm
  | none, ha =>
    have hV := D.mem_none.1 ha
    change M.E.g i D.i₀ x * D.m x * _ = _
    rw [mul_assoc, m_mul_quot h0 hV]
    exact (ht.change i D.i₀ x ⟨hi, D.sub' hV⟩).symm

/-- Every twisted section that vanishes at `p` comes from `𝓛(-p)`. -/
lemma exists_app_eq [IsManifold 𝓘(ℂ) ω X] {a : closedForms X} (ht : M.IsTwisted a t)
    (h0 : M.VanishTo t p 1) : ∃ s, (redData D hg).IsTwisted a s ∧ D.incl.app s = t := by
  have h1 : t D.i₀ p = 0 := by
    have h2 := (Twist.vanishTo_iff M ht.1 (D.sub' D.mem)).1 h0
    exact h2.eq_zero_imp.self_of_nhds (by simp)
  obtain ⟨v, hv⟩ := exists_quot_value D ht h1
  exact ⟨quot D t v, quot_twisted hg ht h1 hv, app_quot ht.1 h1⟩

end point

/-! ### The mass of the logarithm of the radial weight in the plane -/

section planar

open scoped Laplacian
open PointWeight

/-- The logarithm of the profile. -/
def lp (s : ℝ) : ℝ := Real.log (prof s)

lemma lp_contDiffOn : ContDiffOn ℝ ∞ lp (Ioi 0) :=
  prof_contDiff.contDiffOn.log fun _ hs => (prof_pos hs).ne'

lemma lp1_contDiffOn : ContDiffOn ℝ ∞ (deriv lp) (Ioi 0) :=
  lp_contDiffOn.deriv_of_isOpen isOpen_Ioi (by simp)

lemma lp2_contDiffOn : ContDiffOn ℝ ∞ (deriv (deriv lp)) (Ioi 0) :=
  lp1_contDiffOn.deriv_of_isOpen isOpen_Ioi (by simp)

/-- The Laplacian as a function of the radius. -/
def radLap (r : ℝ) : ℝ := 4 * (r ^ 2 * deriv (deriv lp) (r ^ 2) + deriv lp (r ^ 2))

lemma dbarC_normSq (z : ℂ) : dbarC (fun ζ : ℂ => ((‖ζ‖ ^ 2 : ℝ) : ℂ)) z = z := by
  have h1 : (fun ζ : ℂ => ((‖ζ‖ ^ 2 : ℝ) : ℂ)) = fun ζ => ζ * conj ζ := by
    funext ζ; push_cast; rw [mul_conj']
  have h2 : DifferentiableAt ℂ (fun ζ : ℂ => ζ) z := differentiableAt_id
  rw [h1, dbarC_mul (F := fun ζ => ζ) (G := fun ζ => conj ζ) (h2.restrictScalars ℝ)
    conjCLE.differentiableAt, dbarC_of_hol h2, dbarC_conj_hol h2]
  simp

lemma laplacian_logProf_eq {ζ : ℂ} (hζ : ζ ≠ 0) : Δ logProf ζ = radLap ‖ζ‖ := by
  have hpos : 0 < ‖ζ‖ ^ 2 := by positivity
  have h1 : ContDiffAt ℝ 2 lp (‖ζ‖ ^ 2) :=
    (lp_contDiffOn.contDiffAt (Ioi_mem_nhds hpos)).of_le (by simp)
  have h2 : ContDiffAt ℝ 2 (fun ξ : ℂ => ‖ξ‖ ^ 2) ζ := (contDiff_id.norm_sq ℂ).contDiffAt
  have h3 := laplacian_comp_real (θ := lp) (G := fun ξ : ℂ => ‖ξ‖ ^ 2) h1 h2
  have h4 : Δ (fun ξ : ℂ => ‖ξ‖ ^ 2) ζ = 4 := by
    have := laplacian_normSq_sub 0 ζ
    simpa only [sub_zero] using this
  have h5 : logProf = fun ξ : ℂ => lp (‖ξ‖ ^ 2) := rfl
  rw [h5, h3, h4, dbarC_normSq, radLap]
  ring

lemma radLap_small {r : ℝ} (h0 : 0 < r) (h : r < 1 / 2) : radLap r = 0 := by
  have h1 : ‖(r : ℂ)‖ = r := by rw [norm_real, Real.norm_eq_abs, abs_of_pos h0]
  have h2 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
  rw [← h1, ← laplacian_logProf_eq h2]
  exact laplacian_logProf_small h2 (by rwa [h1])

lemma radLap_large {r : ℝ} (h : 1 < r) : radLap r = 0 := by
  have h0 : 0 < r := one_pos.trans h
  have h1 : ‖(r : ℂ)‖ = r := by rw [norm_real, Real.norm_eq_abs, abs_of_pos h0]
  have h2 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
  rw [← h1, ← laplacian_logProf_eq h2]
  exact laplacian_logProf_large (by rwa [h1])

lemma integral_radLap : ∫ r in Ioi (0 : ℝ), r * radLap r = -2 := by
  have hsub : Ioc (1 / 4 : ℝ) 2 ⊆ Ioi 0 := fun r hr => lt_trans (by norm_num) hr.1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub fun r hr => ?_]
  swap
  · have h0 : 0 < r := hr.1
    rcases le_or_gt r (1 / 4) with h1 | h1
    · rw [radLap_small h0 (h1.trans_lt (by norm_num)), mul_zero]
    · have h2 : 2 < r := not_le.1 fun h => hr.2 ⟨h1, h⟩
      rw [radLap_large (one_lt_two.trans h2), mul_zero]
  rw [← intervalIntegral.integral_of_le (by norm_num)]
  have huI : uIcc (1 / 4 : ℝ) 2 ⊆ Ioi 0 := by
    rw [uIcc_of_le (by norm_num)]
    exact fun r hr => lt_of_lt_of_le (by norm_num) hr.1
  have hd (r : ℝ) (hr : r ∈ uIcc (1 / 4 : ℝ) 2) :
      HasDerivAt (fun r : ℝ => 2 * r ^ 2 * deriv lp (r ^ 2)) (r * radLap r) r := by
    have h0 : 0 < r := huI hr
    have hs : (0 : ℝ) < r ^ 2 := by positivity
    have h1 : HasDerivAt (deriv lp) (deriv (deriv lp) (r ^ 2)) (r ^ 2) :=
      ((lp1_contDiffOn.contDiffAt (Ioi_mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    have h4 : HasDerivAt (fun r : ℝ => deriv lp (r ^ 2)) (deriv (deriv lp) (r ^ 2) * (2 * r)) r :=
      HasDerivAt.comp (h₂ := deriv lp) (h := fun r : ℝ => r ^ 2) r h1 h2
    have h3 := (h2.const_mul 2).mul h4
    refine h3.congr_deriv ?_
    simp only [radLap]
    ring
  have hc : ContinuousOn (fun r => r * radLap r) (uIcc (1 / 4 : ℝ) 2) := by
    have hm : MapsTo (fun r : ℝ => r ^ 2) (uIcc (1 / 4 : ℝ) 2) (Ioi 0) := fun r hr => by
      have : 0 < r := huI hr
      exact mem_Ioi.2 (by positivity)
    have hsq : ContinuousOn (fun r : ℝ => r ^ 2) (uIcc (1 / 4 : ℝ) 2) := by fun_prop
    exact continuousOn_id.mul (continuousOn_const.mul
      ((hsq.mul (lp2_contDiffOn.continuousOn.comp hsq hm)).add
        (lp1_contDiffOn.continuousOn.comp hsq hm)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have h1 : deriv lp ((2 : ℝ) ^ 2) = 0 := by
    have h2 : lp =ᶠ[𝓝 ((2 : ℝ) ^ 2)] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 ^ 2 by norm_num)] with s hs
      rw [lp, prof_large (le_of_lt hs), Real.log_one]
    rw [h2.deriv_eq, deriv_const]
  have h2 : deriv lp ((1 / 4 : ℝ) ^ 2) = 16 := by
    have h3 : lp =ᶠ[𝓝 ((1 / 4 : ℝ) ^ 2)] Real.log := by
      filter_upwards [Iio_mem_nhds (show (1 / 4 : ℝ) ^ 2 < 1 / 2 by norm_num)] with s hs
      rw [lp, prof_small (le_of_lt hs)]
    rw [h3.deriv_eq, Real.deriv_log]
    norm_num
  rw [h1, h2]
  norm_num

/-- **The mass of the point**: the logarithm of the weight is `log |ζ|²` near the centre and zero far
away, so the integral of its Laplacian off the centre is `-4π`. -/
lemma integral_laplacian_logProf : ∫ ζ : ℂ, Δ logProf ζ = -(4 * Real.pi) := by
  have h1 : ∫ ζ : ℂ, Δ logProf ζ = ∫ ζ : ℂ, radLap ‖ζ‖ := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))] with ζ hζ
    exact laplacian_logProf_eq hζ
  have h2 : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
    rw [measureReal_def, Complex.volume_ball]
    simp
  have h3 : ∫ y in Ioi (0 : ℝ), y ^ (2 - 1) • radLap y = -2 := by
    rw [← integral_radLap]
    simp
  rw [h1, integral_fun_norm_addHaar volume radLap, Complex.finrank_real_complex, h2, h3]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

end planar

/-! ### The degree of `𝓛(-p)` -/

section degree

open scoped Laplacian
open PointLine PointWeight

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

/-- The curvature divided by the area form. -/
def kap (M : LineData X) (h : SurfMetric X) (x : X) : ℝ :=
  M.w.curv (M.E.idx x) (M.E.chart (M.E.idx x) x) /
    h.dens (M.E.chart (M.E.idx x)) (M.E.chart (M.E.idx x) x)

variable {M : LineData X} {h : SurfMetric X}

lemma kap_eq {i : M.E.ι} {x : X} (hx : x ∈ (M.E.chart i).source) :
    kap M h x = M.w.curv i (M.E.chart i x) / h.dens (M.E.chart i) (M.E.chart i x) :=
  Twist.curv_div_dens M.w h (M.E.idx_mem x) hx

lemma kap_continuous : Continuous (kap M h) := by
  refine continuous_of_forall_chart fun x => ⟨M.E.chart (M.E.idx x), M.E.idx_mem x, ?_⟩
  set i := M.E.idx x
  have h1 : ContinuousOn (M.w.curv i) (M.E.chart i).target :=
    continuousOn_const.mul (continuousOn_laplacian (M.E.chart i).open_target
      (((M.w.smooth i).log fun z hz =>
        (M.w.pos i _ ((M.E.chart i).map_target hz)).ne').neg))
  have h2 := h1.div (h.smooth _ (M.E.chart_hol i)).continuousOn
    fun z hz => (h.pos _ (M.E.chart_hol i) z hz).ne'
  exact (h2.comp (M.E.chart i).continuousOn fun y hy => (M.E.chart i).map_source hy).congr
    fun y hy => kap_eq hy

omit [MeasurableSpace X] in
/-- The Laplacian divided by the area form does not depend on the chart. -/
lemma lap_div_dens {f : X → ℝ} {χ χ' : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) (hχ' : HolChart χ')
    {x : X} (hx : x ∈ χ.source) (hx' : x ∈ χ'.source)
    (hf : ContDiffAt ℝ 2 (fun z => f (χ'.symm z)) (χ' x)) :
    Δ (fun z => f (χ.symm z)) (χ x) / h.dens χ (χ x) =
      Δ (fun z => f (χ'.symm z)) (χ' x) / h.dens χ' (χ' x) := by
  have h1 := trans_analyticAt hχ hχ' hx hx'
  have hF : ContDiffAt ℝ 2 (fun z => f (χ'.symm z)) (χ' (χ.symm (χ x))) := by
    rw [χ.left_inv hx]; exact hf
  have h3 := norm_ne_zero_iff.2 (deriv_trans_ne h hχ hχ' hx hx')
  rw [(InnerProductSpace.laplacian_congr_nhds (ev_comp f hx hx')).eq_of_nhds,
    laplacian_comp_hol hF h1, χ.left_inv hx, h.change _ _ hχ hχ' x ⟨hx, hx'⟩,
    mul_div_mul_right _ _ (pow_ne_zero 2 h3)]

variable [T2Space X] [BorelSpace X] {p : X} {D : Disc M.E p} {wt : X → ℝ} {t₀ : ℝ}
  (hg : D.Good wt t₀)

/-- Away from `p` the curvature changes by half the Laplacian of the logarithm of the weight. -/
lemma kap_red {x : X} (hxp : x ≠ p) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ)
    (hx : x ∈ χ.source) : kap (redData D hg) h x - kap M h x =
      (1 / 2) * Δ (fun z => Real.log (wt (χ.symm z))) (χ x) / h.dens χ (χ x) := by
  set i := M.E.idx x with hi
  have hxi : x ∈ (M.E.chart i).source := M.E.idx_mem x
  have hxs : x ∈ (D.chart (some i)).source := D.mem_some.2 ⟨hxi, hxp⟩
  have hz := (D.chart (some i)).map_source hxs
  have hsm {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) (hx : x ∈ χ.source) :
      ContDiffAt ℝ 2 (fun ζ => Real.log (wt (χ.symm ζ))) (χ x) :=
    ((hg.smooth.contDiffAt hχ (χ.map_source hx)).log
      (by rw [χ.left_inv hx]; exact (hg.pos _ hxp).ne')).of_le (by simp)
  have h2 : ContDiffAt ℝ 2 (fun ζ => -Real.log (M.w.w i ((M.E.chart i).symm ζ))) (M.E.chart i x) :=
    ((((M.w.smooth i).contDiffAt ((M.E.chart i).open_target.mem_nhds
      ((M.E.chart i).map_source hxi))).log
        (by rw [(M.E.chart i).left_inv hxi]; exact (M.w.pos i x hxi).ne')).neg).of_le (by simp)
  have h4 : (fun ζ => -Real.log (D.wfun M.w wt t₀ (some i) ((D.chart (some i)).symm ζ)))
      =ᶠ[𝓝 (M.E.chart i x)] (fun ζ => -Real.log (M.w.w i ((M.E.chart i).symm ζ))) +
          fun ζ => Real.log (wt ((M.E.chart i).symm ζ)) := by
    filter_upwards [(D.chart (some i)).open_target.mem_nhds hz] with ζ hζ
    obtain ⟨hi', hxp'⟩ := D.mem_some.1 ((D.chart (some i)).map_target hζ)
    change -Real.log (M.w.w i _ / wt _) = -Real.log _ + Real.log _
    rw [Real.log_div (M.w.pos i _ hi').ne' (hg.pos _ hxp').ne']
    have h9 (u v : ℝ) : -(u - v) = -u + v := by ring
    exact h9 _ _
  have h5 : kap (redData D hg) h x = (1 / 2) * Δ (fun ζ => -Real.log (D.wfun M.w wt t₀ (some i)
      ((D.chart (some i)).symm ζ))) (M.E.chart i x) / h.dens (D.chart (some i)) (M.E.chart i x) :=
    kap_eq (M := redData D hg) (i := some i) hxs
  have h6 : h.dens (D.chart (some i)) (M.E.chart i x) = h.dens (M.E.chart i) (M.E.chart i x) :=
    Disc.dens_restr h (M.E.chart_hol i) isOpen_compl_singleton hz
  have h7 : kap M h x = (1 / 2) * Δ (fun ζ => -Real.log (M.w.w i ((M.E.chart i).symm ζ)))
      (M.E.chart i x) / h.dens (M.E.chart i) (M.E.chart i x) := kap_eq hxi
  have h8 := lap_div_dens (h := h) (f := fun y => Real.log (wt y)) hχ (M.E.chart_hol i) hx hxi
    (hsm (M.E.chart_hol i) hxi)
  rw [h5, h6, h7, (InnerProductSpace.laplacian_congr_nhds h4).eq_of_nhds,
    h2.laplacian_add (hsm (M.E.chart_hol i) hxi), mul_div_assoc _ _ (h.dens χ (χ x)), h8]
  ring

variable [CompactSpace X] [IsManifold 𝓘(ℂ) ω X]

/-- **The degree of `𝓛(-p)` is the degree of `𝓛` minus one.** -/
theorem degree_red {q : ℝ} (hq : 0 < q) (hwt : wt = PointWeight.wt D.c p q)
    (hb : Metric.closedBall (D.c p) q⁻¹ ⊆ D.c.target) {μ : Measure X} (hμ : h.IsArea μ) :
    (redData D hg).degree h μ = M.degree h μ - 1 := by
  have : IsFiniteMeasure μ := h.finite_area hμ
  have hp : p ∈ D.c.source := D.sub D.mem
  have hint {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  set K : X → ℝ := fun x => kap (redData D hg) h x - kap M h x with hK
  have hKc : Continuous K := kap_continuous.sub kap_continuous
  -- the difference vanishes off the disc
  have hK0 : ∀ x ∉ D.c.source, K x = 0 := by
    intro x hx
    have hxp : x ≠ p := fun h => hx (h ▸ hp)
    have hχ := M.E.chart_hol (M.E.idx x)
    have hxi := M.E.idx_mem x
    simp only [hK]
    rw [kap_red hg hxp hχ hxi]
    have hev : (fun ζ => Real.log (wt ((M.E.chart (M.E.idx x)).symm ζ)))
        =ᶠ[𝓝 (M.E.chart (M.E.idx x) x)] fun _ => (0 : ℝ) := by
      have h1 := (M.E.chart (M.E.idx x)).continuousAt_symm ((M.E.chart (M.E.idx x)).map_source hxi)
      rw [ContinuousAt, (M.E.chart (M.E.idx x)).left_inv hxi] at h1
      filter_upwards [h1.eventually (wt_ev_one hq hb (notMem_image hb hx))] with ζ hζ
      rw [hwt, hζ, Real.log_one]
    rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds, laplacian_const_real]
    simp
  -- the difference in the disc
  have hK1 : ∀ z ∈ D.c.target, z ≠ D.c p → h.dens D.c z * K (D.c.symm z) =
      (1 / 2) * q ^ 2 * Δ logProf (q • (z - D.c p)) := by
    intro z hz hzp
    have hx := D.c.map_target hz
    have hxp : D.c.symm z ≠ p := fun h => hzp ((D.c.right_inv hz).symm.trans (congrArg D.c h))
    have hd := (h.pos _ D.hc z hz).ne'
    simp only [hK]
    rw [kap_red hg hxp D.hc hx, D.c.right_inv hz]
    have hev : (fun ζ => Real.log (wt (D.c.symm ζ))) =ᶠ[𝓝 z]
        fun ζ => logProf ((q : ℂ) * (ζ - D.c p)) := by
      filter_upwards [D.c.open_target.mem_nhds hz] with ζ hζ
      rw [hwt, wt_of_mem (D.c.map_target hζ), D.c.right_inv hζ, logProf]
    have hne : (q : ℂ) * (z - D.c p) ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.2 hq.ne') (sub_ne_zero.2 hzp)
    have hφ : AnalyticAt ℂ (fun ζ : ℂ => (q : ℂ) * (ζ - D.c p)) z :=
      analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
    have hder : deriv (fun ζ : ℂ => (q : ℂ) * (ζ - D.c p)) z = q := by
      simp
    rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
      laplacian_comp_hol (f := logProf) (φ := fun ζ : ℂ => (q : ℂ) * (ζ - D.c p))
        ((logProf_contDiffAt hne).of_le (by simp)) hφ, hder, norm_real,
      Real.norm_eq_abs, sq_abs, real_smul]
    field_simp
  have hKint : ∫ x, K x ∂μ = -(2 * Real.pi) := by
    have hset : D.c.source ∩ D.c ⁻¹' D.c.target = D.c.source :=
      inter_eq_left.2 fun x hx => D.c.map_source hx
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hK0]
    conv_lhs => rw [← hset]
    rw [hμ.setIntegral_eq D.hc D.c.open_target subset_rfl hKc]
    have h1 : ∫ z in D.c.target, h.dens D.c z * K (D.c.symm z) =
        ∫ z in D.c.target, (1 / 2) * q ^ 2 * Δ logProf (q • (z - D.c p)) := by
      refine setIntegral_congr_ae D.c.open_target.measurableSet ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (D.c p))] with z hz hzt
      exact hK1 z hzt hz
    rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_, integral_const_mul,
      integral_sub_right_eq_self (fun z => Δ logProf (q • z)) (D.c p),
      Measure.integral_comp_smul, integral_laplacian_logProf, Complex.finrank_real_complex,
      abs_of_pos (by positivity), smul_eq_mul]
    · field_simp
      norm_num
    · have h2 : q⁻¹ < ‖z - D.c p‖ := by
        by_contra h3
        exact hz (hb (mem_closedBall_iff_norm.2 (not_lt.1 h3)))
      rw [laplacian_logProf_large, mul_zero]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq]
      calc (1 : ℝ) = q * q⁻¹ := (mul_inv_cancel₀ hq.ne').symm
        _ < q * ‖z - D.c p‖ := by gcongr
  have h1 : ∫ x, K x ∂μ = (∫ x, kap (redData D hg) h x ∂μ) - ∫ x, kap M h x ∂μ :=
    integral_sub (hint kap_continuous) (hint kap_continuous)
  have h2 : (∫ x, kap (redData D hg) h x ∂μ) = (∫ x, kap M h x ∂μ) - 2 * Real.pi := by linarith
  change (∫ x, kap (redData D hg) h x ∂μ) / (2 * Real.pi) = (∫ x, kap M h x ∂μ) / (2 * Real.pi) - 1
  rw [h2, sub_div, div_self (by positivity)]

end degree

/-! ### The line `𝓛(-D)` for all fluxes -/

section red

open PointLine

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

/-- The line `𝓛(-D)` with its measure, and the inclusion `τ` of its sections into those of `𝓛`. It
multiplies the components in the unit frames by `√wt`, commutes with the fluxes, and the order of vanishing
at `q` grows by `D q`. -/
structure Red (M : LineData X) (D : X →₀ ℕ) where
  M' : LineData X
  wt : X → ℝ
  smooth : SmoothFun wt
  nonneg : ∀ x, 0 ≤ wt x
  zero : ∀ x, wt x = 0 → D x ≠ 0
  ν_eq : M'.ν = M.ν.withDensity fun x => ENNReal.ofReal (wt x)
  τ : (M'.E.ι → X → ℂ) →ₗ[ℂ] (M.E.ι → X → ℂ)
  flat_τ : ∀ a s, M'.IsTwisted a s → ∀ x, M.flat (τ s) x = (√(wt x) : ℂ) * M'.flat s x
  tw : ∀ a s, M'.IsTwisted a s → M.IsTwisted a (τ s)
  ord : ∀ a s, M'.IsTwisted a s → ∀ q m, M.VanishTo (τ s) q (m + D q) ↔ M'.VanishTo s q m
  surj : ∀ a t, M.IsTwisted a t → (∀ q, M.VanishTo t q (D q)) → ∃ s, M'.IsTwisted a s ∧ τ s = t
  deg : ∀ (h : SurfMetric X) μ, h.IsArea μ → M'.degree h μ = M.degree h μ - D.degree

/-- For the divisor zero it is the line itself. -/
def Red.refl (M : LineData X) : Red M 0 where
  M' := M
  wt := fun _ => 1
  smooth := fun _ _ => contDiffOn_const
  nonneg := fun _ => zero_le_one
  zero := fun _ h => absurd h one_ne_zero
  ν_eq := by simp
  τ := LinearMap.id
  flat_τ := fun _ _ _ x => by simp
  tw := fun _ _ h => h
  ord := fun _ _ _ q m => by simp
  surj := fun _ t h _ => ⟨t, h, rfl⟩
  deg := fun _ _ _ => by simp

variable [BorelSpace X]

/-- The reduction by `D₁` and then by `D₂`. -/
def Red.comp [IsManifold 𝓘(ℂ) ω X] {M : LineData X} {D₁ D₂ : X →₀ ℕ} (R₁ : Red M D₁)
    (R₂ : Red R₁.M' D₂) : Red M (D₁ + D₂) where
  M' := R₂.M'
  wt := fun x => R₁.wt x * R₂.wt x
  smooth := fun c hc => (R₁.smooth c hc).mul (R₂.smooth c hc)
  nonneg := fun x => mul_nonneg (R₁.nonneg x) (R₂.nonneg x)
  zero := fun x h => by
    rw [Finsupp.add_apply]
    rcases mul_eq_zero.1 h with h | h
    · have := R₁.zero x h; omega
    · have := R₂.zero x h; omega
  ν_eq := by
    rw [R₂.ν_eq, R₁.ν_eq, ← withDensity_mul _ R₁.smooth.continuous.measurable.ennreal_ofReal
      R₂.smooth.continuous.measurable.ennreal_ofReal]
    congr 1
    funext x
    rw [Pi.mul_apply, ENNReal.ofReal_mul (R₁.nonneg x)]
  τ := R₁.τ ∘ₗ R₂.τ
  flat_τ := fun a s hs x => by
    rw [LinearMap.comp_apply, R₁.flat_τ a _ (R₂.tw a s hs), R₂.flat_τ a s hs,
      Real.sqrt_mul (R₁.nonneg x), ofReal_mul, mul_assoc]
  tw := fun a s hs => R₁.tw a _ (R₂.tw a s hs)
  ord := fun a s hs q m => by
    rw [LinearMap.comp_apply, Finsupp.add_apply, add_comm (D₁ q), ← add_assoc,
      R₁.ord a _ (R₂.tw a s hs), R₂.ord a s hs]
  surj := fun a t ht hD => by
    have h1 (q : X) : M.VanishTo t q (D₁ q) := by
      refine (hD q).trans ?_
      have h2 : ContinuousAt (fun x => (M.E.chart (M.E.idx q) x - M.E.chart (M.E.idx q) q) ^ D₂ q) q :=
        (((M.E.chart (M.E.idx q)).continuousAt (M.E.idx_mem q)).sub continuousAt_const).pow _
      have h3 := (Asymptotics.isBigO_refl
        (fun x => (M.E.chart (M.E.idx q) x - M.E.chart (M.E.idx q) q) ^ D₁ q) (𝓝 q)).mul
          (h2.tendsto.isBigO_one ℂ)
      simp only [mul_one, ← pow_add] at h3
      exact h3
    obtain ⟨s₁, hs₁, rfl⟩ := R₁.surj a t ht h1
    obtain ⟨s₂, hs₂, rfl⟩ := R₂.surj a s₁ hs₁ fun q => by
      have h2 := hD q
      rw [Finsupp.add_apply, add_comm (D₁ q), R₁.ord a s₁ hs₁] at h2
      exact h2
    exact ⟨s₂, hs₂, rfl⟩
  deg := fun h μ hμ => by
    rw [R₂.deg h μ hμ, R₁.deg h μ hμ, map_add]
    push_cast
    ring

variable [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ) ω X]

/-- The reduction by one point. -/
theorem exists_red_single (M : LineData X) (p : X) : Nonempty (Red M (Finsupp.single p 1)) := by
  set c := chartAt ℂ p with hcdef
  have hc : HolChart c := holChart_chartAt p
  have hp : p ∈ c.source := mem_chart_source ℂ p
  obtain ⟨r₀, hr₀, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (c.open_target.mem_nhds (c.map_source hp))
  have hq : 0 < r₀⁻¹ := inv_pos.2 hr₀
  have hb' : Metric.closedBall (c p) r₀⁻¹⁻¹ ⊆ c.target := by rwa [inv_inv]
  have hwt := PointWeight.wt_isPointWeight hc hq hp hb'
  obtain ⟨r, t, hr, ht, hball, heq⟩ := hwt.near
  have hi₀ := M.E.idx_mem p
  set V : Set X := (c.source ∩ c ⁻¹' Metric.ball (c p) r) ∩ (M.E.chart (M.E.idx p)).source with hV
  let D : Disc M.E p :=
    { c := c
      hc := hc
      i₀ := M.E.idx p
      V := V
      isOpen := (c.isOpen_inter_preimage Metric.isOpen_ball).inter (M.E.chart _).open_source
      mem := ⟨⟨hp, Metric.mem_ball_self hr⟩, hi₀⟩
      sub := fun x hx => hx.1.1
      sub' := fun x hx => hx.2 }
  have hg : D.Good (PointWeight.wt c p r₀⁻¹) t :=
    { smooth := hwt.smooth
      pos := hwt.pos
      t_pos := ht
      eq := fun x hx => by
        have h2 := heq (c x) hx.1.2
        rwa [c.left_inv hx.1.1] at h2 }
  exact ⟨{ M' := redData D hg
           wt := PointWeight.wt c p r₀⁻¹
           smooth := hwt.smooth
           nonneg := good_nonneg D hg
           zero := fun x h => by
             by_cases hx : x = p
             · rw [hx, Finsupp.single_eq_same]; exact one_ne_zero
             · exact absurd h (hwt.pos x hx).ne'
           ν_eq := rfl
           τ := appL D.incl
           flat_τ := fun a s hs x => flat_app hg hs.1 x
           tw := fun a s hs => app_twisted (M' := redData D hg) (M := M) D.incl hs
           ord := fun a s hs q m => vanishTo_app hg hs q m
           surj := fun a t ht hD => exists_app_eq hg ht (by
             have h1 := hD p
             rwa [Finsupp.single_eq_same] at h1)
           deg := fun h μ hμ => by
             rw [degree_red hg hq rfl hb' hμ, Finsupp.degree_single, Nat.cast_one] }⟩

/-- **The line `𝓛(-D)` exists.** -/
theorem exists_red (M : LineData X) (D : X →₀ ℕ) : Nonempty (Red M D) := by
  induction D using Finsupp.induction_linear generalizing M with
  | zero => exact ⟨Red.refl M⟩
  | add D₁ D₂ h₁ h₂ =>
    obtain ⟨R₁⟩ := h₁ M
    obtain ⟨R₂⟩ := h₂ R₁.M'
    exact ⟨R₁.comp R₂⟩
  | single p n =>
    induction n generalizing M with
    | zero => rw [Finsupp.single_zero]; exact ⟨Red.refl M⟩
    | succ n ih =>
      obtain ⟨R₁⟩ := ih M
      obtain ⟨R₂⟩ := exists_red_single R₁.M' p
      rw [Finsupp.single_add]
      exact ⟨R₁.comp R₂⟩

end red

/-! ### The Fock space of the reduced line -/

section fock

variable {E E' F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup E']
  [InnerProductSpace ℂ E'] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

lemma prod_cr {W : FockRep E F} {W' : FockRep E' F} (J : E' ≃ₗᵢ[ℂ] E) (ha : ∀ f, W'.a f = W.a (J f))
    (l : List E') : l.map W'.cr = (l.map J).map W.cr := by
  rw [List.map_map]
  refine List.map_congr_left fun f _ => ?_
  rw [FockRep.cr, ha]
  rfl

lemma sector_eq {W : FockRep E F} {W' : FockRep E' F} (J : E' ≃ₗᵢ[ℂ] E) (hv : W'.vac = W.vac)
    (ha : ∀ f, W'.a f = W.a (J f)) (n : ℕ) : W'.sector n = W.sector n := by
  have h1 : {ψ : F | ∃ l : List E', l.length = n ∧ ψ = (l.map W'.cr).prod W'.vac} =
      {ψ | ∃ l : List E, l.length = n ∧ ψ = (l.map W.cr).prod W.vac} := by
    ext ψ
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l.map J, by rw [List.length_map, hl], by rw [prod_cr J ha, hv]⟩
    · rintro ⟨l, hl, rfl⟩
      refine ⟨l.map J.symm, by rw [List.length_map, hl], ?_⟩
      have h2 : (l.map J.symm).map J = l := by
        rw [List.map_map]
        exact (List.map_congr_left fun f _ => J.apply_symm_apply f).trans (List.map_id l)
      rw [prod_cr J ha, hv, h2]
  rw [FockRep.sector, FockRep.sector, h1]

/-- A Fock representation, seen through an isometry of the one-particle spaces. -/
def pull (W : FockRep E F) (J : E' ≃ₗᵢ[ℂ] E) : FockRep E' F where
  a := W.a.comp J.toLinearEquiv.toLinearMap
  anti u u' := W.anti (J u) (J u')
  car u u' := by
    have h1 := W.car (J u) (J u')
    rw [J.inner_map_map] at h1
    exact h1
  vac := W.vac
  norm_vac := W.norm_vac
  a_vac f := W.a_vac (J f)
  cyclic := by
    rw [← W.cyclic]
    congr 2
    ext ψ
    constructor
    · rintro ⟨l, rfl⟩
      refine ⟨l.map J, ?_⟩
      simp only [List.map_map]
      rfl
    · rintro ⟨l, rfl⟩
      refine ⟨l.map J.symm, ?_⟩
      simp only [List.map_map]
      congr 3
      funext f
      change ContinuousLinearMap.adjoint (W.a (J (J.symm f))) = _
      rw [J.apply_symm_apply]

end fock

/-! ### Laughlin states of `𝓛(-D)` and ground states with the divisor `D` -/

section states

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] {M : LineData X} {D : X →₀ ℕ} (R : Red M D)

omit [BorelSpace X] [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] in
lemma Red.zero_finite : {x | R.wt x = 0}.Finite :=
  D.support.finite_toSet.subset fun x hx => Finsupp.mem_support_iff.2 (R.zero x hx)

omit [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] [BorelSpace X] in
lemma Red.null (hp : ∀ x, M.ν {x} = 0) : M.ν {x | R.wt x = 0} = 0 := by
  rw [← biUnion_of_singleton {x | R.wt x = 0}]
  exact (measure_biUnion_null_iff R.zero_finite.countable).2 fun x _ => hp x

/-- The map between the one-particle spaces is the inclusion of sections. -/
def IsIncl (J : R.M'.Space ≃ₗᵢ[ℂ] M.Space) : Prop :=
  ∀ f, J f =ᵐ[M.ν] fun x => (√(R.wt x) : ℂ) * f x

omit [T2Space X] [CompactSpace X] in
lemma exists_isIncl (hp : ∀ x, M.ν {x} = 0) : ∃ J : R.M'.Space ≃ₗᵢ[ℂ] M.Space, IsIncl R J := by
  have h1 := exists_sqrt_iso (ν := M.ν) R.smooth.continuous.measurable R.nonneg (R.null hp)
  rw [← R.ν_eq] at h1
  exact h1

variable {R} {J : R.M'.Space ≃ₗᵢ[ℂ] M.Space} (hJ : IsIncl R J) (hp : ∀ x, M.ν {x} = 0)
  {a : closedForms X}

include hJ hp

omit [T2Space X] [CompactSpace X] in
lemma rep_iff {s : R.M'.E.ι → X → ℂ} (hs : R.M'.IsTwisted a s) (f : R.M'.Space) :
    R.M'.Rep a f s ↔ M.Rep a (J f) (R.τ s) := by
  have hne : ∀ᵐ x ∂M.ν, R.wt x ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (R.null hp)
  have hme : Measurable fun x => ENNReal.ofReal (R.wt x) :=
    R.smooth.continuous.measurable.ennreal_ofReal
  have hac : M.ν ≪ R.M'.ν := by
    rw [R.ν_eq]
    refine withDensity_absolutelyContinuous' hme.aemeasurable ?_
    filter_upwards [hne] with x hx
    exact (ENNReal.ofReal_pos.2 (lt_of_le_of_ne (R.nonneg x) (Ne.symm hx))).ne'
  have hac' : R.M'.ν ≪ M.ν := by
    rw [R.ν_eq]
    exact withDensity_absolutelyContinuous _ _
  constructor
  · rintro ⟨-, h1⟩
    refine ⟨R.tw a s hs, ?_⟩
    filter_upwards [hJ f, hac.ae_le h1] with x h2 h3
    rw [h2, h3, R.flat_τ a s hs]
  · rintro ⟨-, h1⟩
    refine ⟨hs, hac'.ae_le ?_⟩
    filter_upwards [hJ f, h1, hne] with x h2 h3 h4
    have h5 : (√(R.wt x) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.sqrt_pos.2 (lt_of_le_of_ne (R.nonneg x) (Ne.symm h4))).ne'
    rw [h2, R.flat_τ a s hs] at h3
    exact mul_left_cancel₀ h5 h3

omit [T2Space X] [CompactSpace X] in
/-- The lowest level of the reduced line is the space of the sections that vanish on `D`. -/
lemma mem_U_red (f : R.M'.Space) : f ∈ R.M'.U a ↔ J f ∈ M.Uvan a D := by
  rw [Solve.mem_U_iff, LineData.mem_Uvan_iff]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨R.τ s, (rep_iff hJ hp hs.1 f).1 hs, fun q => ?_⟩
    have h1 := (R.ord a s hs.1 q 0).2 (Solve.vanishTo_zero _ hs.1.1 q)
    rwa [zero_add] at h1
  · rintro ⟨t, ht, hD⟩
    obtain ⟨s, hs, rfl⟩ := R.surj a t ht.1 hD
    exact ⟨s, (rep_iff hJ hp hs f).2 ht⟩

omit [T2Space X] [CompactSpace X] in
lemma mem_orth_red (f : R.M'.Space) : f ∈ (R.M'.U a)ᗮ ↔ J f ∈ (M.Uvan a D)ᗮ := by
  rw [Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  constructor
  · intro H g hg
    have h1 := H (J.symm g) ((mem_U_red hJ hp _).2 (by rwa [J.apply_symm_apply]))
    rwa [← J.inner_map_map, J.apply_symm_apply] at h1
  · intro H g hg
    rw [← J.inner_map_map]
    exact H _ ((mem_U_red hJ hp g).1 hg)

omit [T2Space X] [CompactSpace X] in
lemma finite_red [FiniteDimensional ℂ (M.Uvan a D)] : FiniteDimensional ℂ (R.M'.U a) := by
  have h1 : R.M'.U a ≤ (M.Uvan a D).map J.symm.toLinearEquiv.toLinearMap := fun f hf =>
    ⟨J f, (mem_U_red hJ hp f).1 hf, J.symm_apply_apply f⟩
  exact Submodule.finiteDimensional_of_le h1

/-- A basis for the reduced line gives a basis of the sections that vanish on `D`. -/
def Basis.push (B : Basis R.M' a 0) : Basis M a D where
  n := B.n
  e l := J (B.e l)
  S l := R.τ (B.S l)
  mem l := (mem_U_red hJ hp _).1 (B.mem l)
  rep l := (rep_iff hJ hp (B.rep l).1 _).1 (B.rep l)
  van l p := by
    have h1 := (R.ord a _ (B.rep l).1 p 0).2 (Solve.vanishTo_zero _ (B.rep l).1.1 p)
    rwa [zero_add] at h1
  span f hf := by
    have h1 := B.span (J.symm f) ((mem_U_red hJ hp _).2 (by rwa [J.apply_symm_apply]))
    have h2 := congrArg J h1
    rw [J.apply_symm_apply, map_sum] at h2
    refine h2.trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [map_smul, ← J.inner_map_map, J.apply_symm_apply]
  orth c l := by
    have h1 := B.orth c l
    rw [← J.inner_map_map, map_sum] at h1
    simpa only [map_smul] using h1

omit [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] [BorelSpace X] hJ hp in
/-- Away from the zeros the order along the diagonal is the same for both lines. -/
lemma col_red {κ : Type} [Fintype κ] {S : κ → R.M'.E.ι → X → ℂ} (hS : ∀ l, R.M'.IsTwisted a (S l))
    (b : κ → κ → ℂ) {x : X} (hx : D x = 0) :
    M.VanishTo (col M (fun l => R.τ (S l)) b x) x 3 ↔ R.M'.VanishTo (col R.M' S b x) x 3 := by
  have hwt : (√(R.wt x) : ℂ) ≠ 0 := ofReal_ne_zero.2
    (Real.sqrt_pos.2 (lt_of_le_of_ne (R.nonneg x) fun h => R.zero x h.symm hx)).ne'
  have h1 : R.M'.IsTwisted a (col R.M' S b x) := twisted_sum hS _
  have h2 : col M (fun l => R.τ (S l)) b x = (√(R.wt x) : ℂ) • R.τ (col R.M' S b x) := by
    have h3 : col R.M' S b x = ∑ l, (∑ m, b l m * R.M'.flat (S m) x) • S l := by
      funext i y
      simp only [col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h3, map_sum, Finset.smul_sum]
    funext i y
    simp only [col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [R.flat_τ a _ (hS m)]
    ring
  rw [← R.ord a _ h1 x 3, hx, add_zero, h2]
  exact Asymptotics.isBigO_const_mul_left_iff hwt

omit [CompactSpace X] in
/-- **The Laughlin states of `𝓛(-D)` are the ground states with the divisor `D`.** -/
theorem laughlin_red [M.ν.IsOpenPosMeasure] [FiniteDimensional ℂ (M.U a)] {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F)
    (W' : FockRep R.M'.Space F) (hv : W'.vac = W.vac) (ha : ∀ f, W'.a f = W.a (J f)) (N : ℕ) :
    R.M'.laughlin W' a N = M.ground W a D N := by
  have hfin : FiniteDimensional ℂ (M.Uvan a D) := Submodule.finiteDimensional_of_le Uvan_le_U
  have hfin₀ : FiniteDimensional ℂ (M.Uvan a 0) := inferInstanceAs (FiniteDimensional ℂ (M.U a))
  have hfin' : FiniteDimensional ℂ (R.M'.U a) := finite_red hJ hp
  have hfin₀' : FiniteDimensional ℂ (R.M'.Uvan a 0) := hfin'
  have hpos : R.M'.ν.IsOpenPosMeasure := by
    rw [R.ν_eq]
    exact isOpenPos_withDensity R.smooth.continuous R.nonneg R.zero_finite hp
  obtain ⟨B₀⟩ := exists_basis M a 0
  obtain ⟨B'⟩ := exists_basis R.M' a 0
  set B : Basis M a D := B'.push hJ hp with hB
  have h1 : {ψ | ψ ∈ W'.sector N ∧ (∀ f ∈ (R.M'.U a)ᗮ, W'.a f ψ = 0) ∧
      ∀ x k, R.M'.IsEval a x k → ∀ (η : F) (φ : R.M'.Space) s, R.M'.Rep a φ s →
        (∀ f ∈ R.M'.U a, ⟪f, φ⟫_ℂ = ⟪η, W'.a f (W'.a k ψ)⟫_ℂ) → R.M'.VanishTo s x 3} =
      (M.ground W a D N : Set F) := by
    ext ψ
    refine and_congr (by rw [sector_eq J hv ha]) ?_
    have h2 : (∀ f ∈ (R.M'.U a)ᗮ, W'.a f ψ = 0) ↔ ∀ f ∈ (M.Uvan a D)ᗮ, W.a f ψ = 0 := by
      constructor
      · intro H f hf
        have h3 := H (J.symm f) ((mem_orth_red hJ hp _).2 (by rwa [J.apply_symm_apply]))
        rwa [ha, J.apply_symm_apply] at h3
      · intro H f hf
        rw [ha]
        exact H _ ((mem_orth_red hJ hp f).1 hf)
    refine (and_congr_left' h2).trans (and_congr_right fun h3 => ?_)
    rw [laughlin_iff W' B' ψ, ground_iff W B₀ B h3]
    refine forall_congr' fun η => ?_
    have h4 : bform W B η ψ = bform W' B' η ψ := by
      funext l m
      simp only [bform, ha]
      rfl
    have h5 := third_iff (M := R.M') (fun l => (B'.rep l).1) (bform_anti W' B' η ψ) finite_empty
    have h6 := third_iff (M := R.M') (fun l => (B'.rep l).1) (bform_anti W' B' η ψ)
      D.support.finite_toSet
    have h7 := third_iff (M := M) (fun l => (B.rep l).1) (bform_anti W B η ψ)
      D.support.finite_toSet
    rw [h7]
    simp only [mem_empty_iff_false, not_false_eq_true, forall_true_left] at h5
    rw [← h5, h6]
    refine forall_congr' fun x => forall_congr' fun hx => ?_
    have hx' : D x = 0 := by
      by_contra h8
      exact hx (Finsupp.mem_support_iff.2 h8)
    rw [h4]
    exact (col_red (fun l => (B'.rep l).1) (bform W' B' η ψ) hx').symm
  rw [LineData.laughlin, h1, Submodule.span_eq]

end states

/-! ### The magnetic line -/

section mag

variable {R : RefSurface} {A : ℝ} (M : MagLine R A)

lemma scale_pos : 0 < M.L ^ 2 / (2 * Real.pi) := div_pos (pow_pos M.L_pos 2) (by positivity)

/-- The metric whose area measure is the one-particle measure. -/
def metr : SurfMetric R.X := M.h.scale (M.L ^ 2 / (2 * Real.pi)) (scale_pos M)

lemma ν_isArea : (metr M).IsArea M.ν := by
  rw [M.ν_eq]
  exact M.isArea.scale (scale_pos M)

lemma ν_singleton (x : R.X) : M.ν {x} = 0 := area_singleton (ν_isArea M) x

lemma ν_isOpenPos : M.ν.IsOpenPosMeasure := area_isOpenPos (ν_isArea M)

/-- The lowest level is finite dimensional, for every `L`. -/
lemma finite_U (a : closedForms R.X) : FiniteDimensional ℂ (M.U a) := by
  have : IsFiniteMeasure M.ν := (metr M).finite_area (ν_isArea M)
  obtain ⟨T⟩ := M.toLineData.exists_twist a
  obtain ⟨e⟩ := exists_embedding (X := R.X)
  obtain ⟨C, hC0, hC⟩ := local_bound (metr M) (ν_isArea M) e (Λ := 2 * Real.pi) (by positivity)
  refine Solve.finite_U M.toLineData a T (OfLine.finite_of_bound T.M'.w M.ν (C := C) fun s x => ?_)
  have h1 := hC 1 le_rfl T.M'.E T.M'.w (fun i z hz => ?_) s.val s.hol.1 x
    fun q _ i => by rw [s.hol.2]; rfl
  · refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
    rw [one_pow, one_mul]
    exact setIntegral_le_integral (HolLine.integrable_nsq T.M'.w M.ν s.hol.1)
      (Filter.Eventually.of_forall fun q => T.M'.w.nsq_nonneg s.val q)
  · refine ((T.curv _ 1 1 M.curv i z hz).2).trans (le_of_eq ?_)
    simp only [metr, SurfMetric.scale]
    field_simp

/-- **The degree of the magnetic line** is `L²`. -/
lemma degree_eq : M.degree R.h R.area = M.L ^ 2 := by
  have h1 (x : R.X) : M.w.curv (M.E.idx x) (M.E.chart (M.E.idx x) x) /
      R.h.dens (M.E.chart (M.E.idx x)) (M.E.chart (M.E.idx x) x) = M.L ^ 2 * ratio R.h M.h x := by
    have hx := M.E.idx_mem x
    have h2 := M.curv (M.E.idx x) _ ((M.E.chart (M.E.idx x)).map_source hx)
    have h3 : M.w.curv (M.E.idx x) (M.E.chart (M.E.idx x) x) =
        M.L ^ 2 * M.h.dens (M.E.chart (M.E.idx x)) (M.E.chart (M.E.idx x) x) := by
      have h4 := le_antisymm h2.2 h2.1
      rwa [one_mul] at h4
    rw [h3, ratio_eq (M.E.chart_hol _) hx, mul_div_assoc]
  have h2 : ∫ x, ratio R.h M.h x ∂R.area = 2 * Real.pi := by
    have hc := (ratio_smooth (h := R.h) (h' := M.h)).continuous
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => (ratio_pos x).le)
      hc.aestronglyMeasurable, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← area_withDensity R.isArea M.isArea]
    exact M.area_eq
  rw [LineData.degree]
  simp only [h1]
  rw [integral_const_mul, h2, mul_div_assoc, div_self (by positivity), mul_one]

end mag

end Ranks

open Ranks

attribute [local instance] ν_isOpenPos Ranks.finite_U

/-- **Third order along the diagonals.** A state in the lowest level is annihilated by the interaction
exactly if it is a Laughlin state. -/
theorem ground_eq_laughlin (R : RefSurface) (A : ℝ) (M : MagLine R A) {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F) (a : closedForms R.X) (N : ℕ) :
    M.ground W a 0 N = M.laughlin W a N :=
  Ranks.ground_eq W N

/-- **The line `𝓛(-D)`.** There are a line `M'` of degree `Q - deg D`, with a measure that has a smooth
density with finitely many zeros, and an isometry of the one-particle spaces that maps the lowest level of
`M'` at every flux `a` onto the sections of `𝓛` that vanish on `D`. The Laughlin states of `M'` correspond to
the ground states with the divisor `D`. -/
theorem exists_reducedLine (R : RefSurface) (A : ℝ) (M : MagLine R A) (D : R.X →₀ ℕ) :
    ∃ (M' : LineData R.X) (ρ : R.X → ℝ) (J : M'.Space ≃ₗᵢ[ℂ] M.Space), SmoothFun ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      {x | ρ x = 0}.Finite ∧ M'.ν = R.area.withDensity (fun x => ENNReal.ofReal (ρ x)) ∧
      M'.degree R.h R.area = M.L ^ 2 - D.degree ∧
      (∀ a f, f ∈ M'.U a ↔ J f ∈ M.Uvan a D) ∧
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (W' : FockRep M'.Space F),
        W'.vac = W.vac → (∀ f, W'.a f = W.a (J f)) → ∀ a N, M'.laughlin W' a N = M.ground W a D N := by
  obtain ⟨Q⟩ := exists_red M.toLineData D
  have hp := ν_singleton M
  obtain ⟨J, hJ⟩ := exists_isIncl Q hp
  have hr := ratio_smooth (h := R.h) (h' := metr M)
  refine ⟨Q.M', fun x => ratio R.h (metr M) x * Q.wt x, J, fun c hc => (hr c hc).mul (Q.smooth c hc),
    fun x => mul_nonneg (ratio_pos x).le (Q.nonneg x), Q.zero_finite.subset fun x hx => ?_, ?_, ?_,
    fun a f => mem_U_red hJ hp f, fun F _ _ _ W W' hv ha a N => laughlin_red hJ hp W W' hv ha N⟩
  · exact (mul_eq_zero.1 hx).resolve_left (ratio_pos x).ne'
  · rw [Q.ν_eq, area_withDensity R.isArea (ν_isArea M),
      ← withDensity_mul _ hr.continuous.measurable.ennreal_ofReal
        Q.smooth.continuous.measurable.ennreal_ofReal]
    congr 1
    funext x
    rw [Pi.mul_apply, ENNReal.ofReal_mul (ratio_pos x).le]
  · rw [Q.deg R.h R.area R.isArea, degree_eq]

/-- The dimension of the ground spaces is `3ᵍ`, for every `N > 2g - 1`. -/
theorem ground_rank (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (M : MagLine R A) (N k : ℕ)
    (hN : 2 * (R.g : ℤ) - 1 < N) (hQ : M.Filled N k) {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F) (a : closedForms R.X)
    (D : R.X →₀ ℕ) (hD : D.degree = k) : Module.finrank ℂ (M.ground W a D N) = 3 ^ R.g := by
  obtain ⟨M', ρ, J, h1, h2, h3, h4, h5, -, h6⟩ := exists_reducedLine R A M D
  rw [← h6 F W (pull W J) rfl (fun _ => rfl) a N]
  refine ((KZ R.X R.h R.area R.isArea R.g R.basis M' ρ h1 h2 h3 h4 N hN F (pull W J)).1 ?_ a).1
  rw [h5, hD, hQ]
  ring

/-- With one more pin there are no ground states. -/
theorem ground_none (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (M : MagLine R A) (N k : ℕ)
    (hN : 2 * (R.g : ℤ) - 1 < N) (hN' : R.g < N) (hQ : M.Filled N k) {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F) (a : closedForms R.X)
    (D : R.X →₀ ℕ) (hD : D.degree = k + 1) : M.ground W a D N = ⊥ := by
  obtain ⟨M', ρ, J, h1, h2, h3, h4, h5, -, h6⟩ := exists_reducedLine R A M D
  rw [← h6 F W (pull W J) rfl (fun _ => rfl) a N]
  refine (KZ R.X R.h R.area R.isArea R.g R.basis M' ρ h1 h2 h3 h4 N hN F (pull W J)).2 ?_ hN' a
  rw [h5, hD, hQ]
  push_cast
  ring

/-- **The Chern character over the fluxes** (Proposition 6.1, part 6), and the smooth dependence of the
ground projection on the flux. -/
theorem ground_chern (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (M : MagLine R A) (N k : ℕ)
    (hN : 2 * (R.g : ℤ) - 1 < N) (hQ : M.Filled N k) {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F) (a : closedForms R.X)
    (D : R.X →₀ ℕ) (hD : D.degree = k) :
    ContDiff ℝ ∞ (fun c : Fin R.g ⊕ Fin R.g → ℝ => M.P W (a + ∑ l, c l • R.basis.e l) D N) ∧
    ∀ (m : ℕ) (I' : Fin m × Fin 2 → Fin R.g ⊕ Fin R.g), Function.Injective I' →
      ∫ t : Fin m × Fin 2 → ℝ in Icc 0 1,
        chernChar (M.ground W (a + ∑ q, t q • R.basis.e (I' q)) D N).topologicalClosure m (fun q q' =>
          chern (fun c : Fin R.g ⊕ Fin R.g → ℝ => M.P W (a + ∑ l, c l • R.basis.e l) D N)
            (∑ r, t r • Pi.single (I' r) 1) (Pi.single (I' q) 1) (Pi.single (I' q') 1)) =
      (3 : ℂ) ^ R.g * expForm m (fun q q' =>
        -(1 / 3) * symp (Pi.single (I' q) 1) (Pi.single (I' q') 1)) := by
  obtain ⟨M', ρ, J, h1, h2, h3, h4, h5, -, h6⟩ := exists_reducedLine R A M D
  have hg (b : closedForms R.X) : M'.laughlin (pull W J) b N = M.ground W b D N :=
    h6 F W (pull W J) rfl (fun _ => rfl) b N
  have hdeg : M'.degree R.h R.area = 3 * ((N : ℝ) + R.g - 1) := by
    rw [h5, hD, hQ]
    ring
  have hP : (fun c : Fin R.g ⊕ Fin R.g → ℝ => M.P W (a + ∑ l, c l • R.basis.e l) D N) =
      M'.laughlinPlot (pull W J) N a R.basis.e := by
    funext c
    simp only [LineData.P, LineData.laughlinPlot, hg]
  obtain ⟨-, H1, H2⟩ :=
    (KZ R.X R.h R.area R.isArea R.g R.basis M' ρ h1 h2 h3 h4 N hN F (pull W J)).1 hdeg a
  rw [hP]
  refine ⟨H1, fun m I' hI => ?_⟩
  rw [← H2 m I' hI]
  simp only [hg]

/-- The rank statement for large `L`. -/
theorem rankStatement (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ) : RankStatement R A k := by
  refine ⟨9 * R.g + k + 1, fun M hL N hQ F _ _ _ W a D hD => ground_rank KZ R A M N k ?_ hQ W a D hD⟩
  have h1 : (1 : ℝ) ≤ 9 * R.g + k + 1 := by
    have : (0 : ℝ) ≤ 9 * R.g + k := by positivity
    linarith
  have h2 : (9 * R.g + k + 1 : ℝ) ≤ M.L ^ 2 := by nlinarith
  rw [hQ] at h2
  have h3 : (2 * R.g : ℝ) < N + 1 := by
    have : (0 : ℝ) ≤ R.g := by positivity
    linarith
  have h4 : 2 * R.g < N + 1 := by exact_mod_cast h3
  omega

end LaughlinBerry
