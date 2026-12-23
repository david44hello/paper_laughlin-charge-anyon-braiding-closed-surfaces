-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Twist
public import LaughlinBerry.Tame
public import LaughlinBerry.Calculus
public import LaughlinSurface.GeomDist
public import LaughlinSurface.OfLine

@[expose] public section

/-!
# The projections to the lowest level and the solution operators, for all fluxes

For every flux `a` let `B a` be the projection to the lowest level `U a`, and `S a g` the solution of
`(∂̄ - 2πi a⁰¹) u = g` that is orthogonal to `U a`. By the `L²` estimate for `∂̄` with weights both are
tame, with constants that depend only on the bound `A` of the geometry. A change of the flux by `b` acts by
the multiplication with the function `formFun b = 2πi b⁰¹`, which has the size `1 / L`.

Outline of the proof of `exists_solve`.
* `Solve.abstract_solve`: in a Hilbert space the bound `‖s - B a s‖ ≤ C ‖∂̄ₐ s‖` for smooth sections gives
  the operators `S a` and the identities between them. They vanish on the orthogonal complement of the
  smooth forms.
* `Solve.weighted_proj`: the weighted bound for `B a` follows from the one for `s - B a s` by duality.
* `Solve.exists_solution`: every smooth form is `∂̄ₐ s`, by the estimate for the twisted line. A form is
  carried to the twisted line as a combination `∑ G p · ∂̄ₐ (s p)` with smooth functions `G p`.
* `Solve.weighted`: the weighted estimate for the twisted line, written for the line itself.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace Laplacian
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

/-- On a compact surface the distance is bounded. -/
theorem geomDist_bdd {X : Type} [TopologicalSpace X] [CompactSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] {A : ℝ} {h : SurfMetric X} {μ : Measure X}
    (g : BoundedGeom A h μ) (L : ℝ) : ∃ B, ∀ x y, g.dist L x y ≤ B := by
  have h2 (j : g.J) : Continuous (g.F j) := (g.smooth j).continuous
  have h1 : Continuous fun p : X × X => g.dist L p.1 p.2 :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ =>
      (((h2 j).comp continuous_fst).sub ((h2 j).comp continuous_snd)).pow 2))
  obtain ⟨B, hB⟩ := (isCompact_range h1).bddAbove
  exact ⟨B, fun x y => hB ⟨(x, y), rfl⟩⟩

theorem geomDist_meas {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [MeasurableSpace X] [BorelSpace X] {A : ℝ} {h : SurfMetric X} {μ : Measure X}
    (g : BoundedGeom A h μ) (L : ℝ) (x : X) : Measurable (g.dist L x) := by
  have h1 (j : g.J) : Measurable (g.F j) := (g.smooth j).continuous.measurable
  refine Measurable.const_mul (Measurable.sqrt ?_) L
  exact Finset.measurable_sum _ fun j _ => (measurable_const.sub (h1 j)).pow_const 2

/-- The substitute for the distance at the scale `L`, as a distance function. -/
def geomDist {X : Type} [TopologicalSpace X] [CompactSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X] {A : ℝ} {h : SurfMetric X} {μ : Measure X}
    (g : BoundedGeom A h μ) (L : ℝ) (hL : 0 ≤ L) : DistFun X where
  r := g.dist L
  nonneg := g.dist_nonneg hL
  self := g.dist_self L
  symm := g.dist_comm L
  tri := g.dist_tri hL
  bdd := geomDist_bdd g L
  meas := geomDist_meas g L

variable {R : RefSurface} {A : ℝ}

namespace MagLine

/-- The substitute for the physical distance, as a distance function. -/
def dist (M : MagLine R A) : DistFun R.X := geomDist M.geom M.L M.L_pos.le

/-- The function `2πi b⁰¹` in the unit frame `dz̄ / |dz̄|` of the physical metric. -/
def formFun (M : MagLine R A) (b : closedForms R.X) (x : R.X) : ℂ :=
  2 * Real.pi * I * b.1 (M.E.chart (M.j x)) (M.E.chart (M.j x) x) *
    (√(2 / (M.L ^ 2 * M.h.dens (M.E.chart (M.j x)) (M.E.chart (M.j x) x))) : ℂ)

end MagLine

namespace Solve

/-- A function that is defined piecewise on finitely many measurable sets is measurable. -/
lemma measurable_fibers {X ι : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {j : X → ι} (hj : ∀ i, MeasurableSet (j ⁻¹' {i})) (hf : (range j).Finite) {G : ι → X → ℂ}
    {S : ι → Set X} (hG : ∀ i, ContinuousOn (G i) (S i)) (hS : ∀ x, x ∈ S (j x)) :
    Measurable fun x => G (j x) x := by
  classical
  have h1 : (fun x => G (j x) x) =
      fun x => ∑ i ∈ hf.toFinset, (j ⁻¹' {i}).indicator (G i) x := by
    funext x
    rw [Finset.sum_eq_single (j x)]
    · rw [indicator_of_mem]; rfl
    · intro i _ hi
      exact indicator_of_notMem (fun h => hi h.symm) _
    · intro h
      exact absurd (hf.mem_toFinset.2 (mem_range_self x)) h
  rw [h1]
  refine Finset.measurable_sum _ fun i _ => ?_
  rw [← piecewise_eq_indicator]
  refine ContinuousOn.measurable_piecewise ((hG i).mono ?_) continuousOn_const (hj i)
  rintro x rfl
  exact hS x

lemma lp_sum_coe {X : Type} [MeasurableSpace X] {ν : Measure X} {n : ℕ} (f : Fin n → Lp ℂ 2 ν) :
    (∑ i, f i : Lp ℂ 2 ν) =ᵐ[ν] fun x => ∑ i, f i x := by
  have h1 (S : Finset (Fin n)) : (∑ i ∈ S, f i : Lp ℂ 2 ν) =ᵐ[ν] fun x => ∑ i ∈ S, f i x := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 ν
    | insert i S hi ih =>
      rw [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (f i) (∑ i ∈ S, f i), ih] with x h1 h2
      rw [h1, Pi.add_apply, h2, Finset.sum_insert hi]
  exact h1 _

variable {R : RefSurface} {A : ℝ}

/-- The size of a form does not depend on the chart. -/
lemma formFun_norm_sq (M : MagLine R A) (b : closedForms R.X) {χ : OpenPartialHomeomorph R.X ℂ}
    (hχ : HolChart χ) {y : R.X} (hy : y ∈ χ.source) :
    ‖M.formFun b y‖ ^ 2 =
      8 * Real.pi ^ 2 * ‖b.1 χ (χ y)‖ ^ 2 / (M.L ^ 2 * M.h.dens χ (χ y)) := by
  set c := M.E.chart (M.j y) with hc
  have hcy : y ∈ c.source := M.j_mem y
  have hch : HolChart c := M.E.chart_hol _
  have hd := M.h.pos c hch _ (c.map_source hcy)
  have hd' := M.h.pos χ hχ _ (χ.map_source hy)
  have hL := M.L_pos
  have hne := norm_ne_zero_iff.2 (deriv_trans_ne M.h hχ hch hy hcy)
  have h1 : ‖M.formFun b y‖ ^ 2 =
      8 * Real.pi ^ 2 * ‖b.1 c (c y)‖ ^ 2 / (M.L ^ 2 * M.h.dens c (c y)) := by
    rw [MagLine.formFun, ← hc, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, norm_real,
      norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow _ (√_), Real.sq_sqrt (by positivity)]
    simp only [Complex.norm_ofNat]
    ring
  rw [h1, b.2.2.1 χ c hχ hch y ⟨hy, hcy⟩, M.h.change χ c hχ hch y ⟨hy, hcy⟩, norm_mul, norm_conj]
  field_simp

lemma formFun_sum (M : MagLine R A) {n : ℕ} (t : Fin n → ℝ) (b : Fin n → closedForms R.X) (y : R.X) :
    M.formFun (∑ i, t i • b i) y = ∑ i, (t i : ℂ) * M.formFun (b i) y := by
  have h1 : (∑ i, t i • b i).1 (M.E.chart (M.j y)) (M.E.chart (M.j y) y) =
      ∑ i, (t i : ℂ) * (b i).1 (M.E.chart (M.j y)) (M.E.chart (M.j y) y) := by
    simp [Finset.sum_apply]
  simp only [MagLine.formFun]
  rw [h1, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma sum_form_apply {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ} (t : Fin n → ℝ)
    (b : Fin n → closedForms X) (χ : OpenPartialHomeomorph X ℂ) (z : ℂ) :
    (∑ i, t i • b i).1 χ z = ∑ i, (t i : ℂ) * (b i).1 χ z := by
  simp [Finset.sum_apply]

/-- The two substitutes for the distance, of the reference metric and of the metric of the line, are
comparable. -/
lemma exists_D_le (R : RefSurface) (A : ℝ) {a : ℝ} (gR : BoundedGeom a R.h R.area) : ∃ K : ℝ, 0 < K ∧
    ∀ (M : MagLine R A) (x y : R.X), gR.D x y ≤ K * M.geom.D x y := by
  obtain ⟨B, hB⟩ := geomDist_bdd gR 1
  have ha : 0 < a := one_pos.trans_le gR.A_one
  refine ⟨4 * a ^ 2 * |A| ^ 3 + B ^ 2 * |A| + 1, by positivity, fun M x y => ?_⟩
  have hA1 := M.geom.A_one
  have hA : 0 < A := one_pos.trans_le hA1
  have hD := M.geom.D_nonneg x y
  rw [abs_of_pos hA]
  rcases le_or_gt (M.geom.D x y) (1 / A) with hcase | hcase
  · obtain ⟨k, hxs, hxb⟩ := M.geom.cover x
    set c := M.geom.ch k with hc
    have hch : HolChart c := M.geom.ch_hol k
    obtain ⟨h1, h2, h3⟩ := M.geom.near k x hxs (Metric.ball_subset_closedBall hxb) y hcase
    have hsub : Metric.closedBall (0 : ℂ) 3 ⊆ c.target := M.geom.disc k
    have hx3 : c x ∈ Metric.closedBall (0 : ℂ) 3 :=
      Metric.closedBall_subset_closedBall (by norm_num) (Metric.ball_subset_closedBall hxb)
    have hy3 : c y ∈ Metric.closedBall (0 : ℂ) 3 :=
      Metric.closedBall_subset_closedBall (by norm_num) h2
    have hj (j : gR.J) : (gR.F j x - gR.F j y) ^ 2 ≤ 4 * (a * A ^ 2) * ‖c x - c y‖ ^ 2 := by
      have hd (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 3) :
          DifferentiableAt ℝ (fun ζ => gR.F j (c.symm ζ)) z :=
        ((gR.smooth j).contDiffAt hch (hsub hz)).differentiableAt (by simp)
      have hb (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 3) :
          ‖fderiv ℝ (fun ζ => gR.F j (c.symm ζ)) z‖ ≤ √(4 * (a * A ^ 2)) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
        rw [Real.norm_eq_abs]
        refine abs_le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        refine (fderiv_sq_le (hd z hz) v).trans ?_
        have h4 := gR.grad c hch z (hsub hz)
        have h5 : ‖dbarC (fun ζ => (gR.F j (c.symm ζ) : ℂ)) z‖ ^ 2 ≤
            ∑ j, ‖dbarC (fun ζ => (gR.F j (c.symm ζ) : ℂ)) z‖ ^ 2 :=
          Finset.single_le_sum (f := fun j => ‖dbarC (fun ζ => (gR.F j (c.symm ζ) : ℂ)) z‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have h6 := (M.cmp c hch z (hsub hz)).1
        have h7 := M.geom.dens_upper k z hz
        have h8 : ‖dbarC (fun ζ => (gR.F j (c.symm ζ) : ℂ)) z‖ ^ 2 ≤ a * A ^ 2 := by
          refine h5.trans (h4.trans (mul_le_mul_of_nonneg_left (h6.trans ?_) ha.le))
          rw [sq]
          exact mul_le_mul_of_nonneg_left h7 hA.le
        gcongr
      have h4 := (convex_closedBall (0 : ℂ) 3).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        hd hb hy3 hx3
      rw [c.left_inv hxs, c.left_inv h1] at h4
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) h4 2).trans (le_of_eq ?_)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc gR.D x y ≤ ∑ _j : gR.J, 4 * (a * A ^ 2) * ‖c x - c y‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => hj j
      _ = (Fintype.card gR.J : ℝ) * (4 * (a * A ^ 2) * ‖c x - c y‖ ^ 2) := by simp
      _ ≤ a * (4 * (a * A ^ 2) * (A * M.geom.D x y)) := by
          have h4 := gR.card
          have h5 : ‖c x - c y‖ ^ 2 ≤ A * M.geom.D x y := h3
          gcongr
      _ = 4 * a ^ 2 * A ^ 3 * M.geom.D x y := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hD
          have : 0 ≤ B ^ 2 * A := by positivity
          linarith
  · have h1 : gR.D x y ≤ B ^ 2 := by
      have h2 := hB x y
      have h3 := gR.dist_sq 1 x y
      rw [one_pow, one_mul] at h3
      rw [← h3]
      exact pow_le_pow_left₀ (gR.dist_nonneg zero_le_one x y) h2 2
    have h2 : 1 ≤ A * M.geom.D x y := by
      rw [div_lt_iff₀ hA] at hcase; linarith
    calc gR.D x y ≤ B ^ 2 * 1 := by rw [mul_one]; exact h1
      _ ≤ B ^ 2 * (A * M.geom.D x y) := by gcongr
      _ = B ^ 2 * A * M.geom.D x y := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hD
          have : 0 ≤ 4 * a ^ 2 * A ^ 3 := by positivity
          linarith

/-- The coefficients of finitely many forms are Lipschitz in finitely many discs. -/
lemma exists_form_lip {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    {a : ℝ} {h : SurfMetric X} {μ : Measure X} (g : BoundedGeom a h μ) {n : ℕ}
    (b : Fin n → closedForms X) : ∃ Λ : ℝ, 0 < Λ ∧ ∀ i k,
      ∀ z ∈ Metric.closedBall (0 : ℂ) 3, ∀ z' ∈ Metric.closedBall (0 : ℂ) 3,
        ‖(b i).1 (g.ch k) z - (b i).1 (g.ch k) z'‖ ≤ Λ * ‖z - z'‖ := by
  have h1 (i : Fin n) (k : g.K) : ∃ Λ : NNReal,
      LipschitzOnWith Λ ((b i).1 (g.ch k)) (Metric.closedBall (0 : ℂ) 3) :=
    (((b i).2.1 _ (g.ch_hol k)).mono (g.disc k)).exists_lipschitzOnWith (by simp)
      (convex_closedBall _ _) (isCompact_closedBall _ _)
  choose Λ hΛ using h1
  refine ⟨∑ i, ∑ k, (Λ i k : ℝ) + 1, by positivity, fun i k z hz z' hz' => ?_⟩
  refine ((hΛ i k).norm_sub_le hz hz').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h2 : (Λ i k : ℝ) ≤ ∑ k, (Λ i k : ℝ) :=
    Finset.single_le_sum (f := fun k => (Λ i k : ℝ)) (fun _ _ => NNReal.coe_nonneg _)
      (Finset.mem_univ k)
  have h3 : ∑ k, (Λ i k : ℝ) ≤ ∑ i, ∑ k, (Λ i k : ℝ) :=
    Finset.single_le_sum (f := fun i => ∑ k, (Λ i k : ℝ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _) (Finset.mem_univ i)
  linarith

section basics

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] (M : LineData X)

lemma norm_flat_sq {s : M.E.ι → X → ℂ} (hs : M.E.IsSection s) (x : X) :
    ‖M.flat s x‖ ^ 2 = M.w.nsq s x := by
  rw [M.w.nsq_eq hs (M.j_mem x), LineData.flat, norm_mul, mul_pow, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (M.w.pos _ x (M.j_mem x)).le]

lemma dens_pos_at (h : SurfMetric X) (x : X) :
    0 < h.dens (M.E.chart (M.j x)) (M.E.chart (M.j x) x) :=
  h.pos _ (M.E.chart_hol _) _ ((M.E.chart (M.j x)).map_source (M.j_mem x))

lemma norm_flatForm_sq (h : SurfMetric X) {f : M.E.ι → X → ℂ} (hf : M.E.IsForm f) (x : X) :
    ‖M.flatForm h f x‖ ^ 2 = M.w.nsqForm h f x := by
  have h1 := dens_pos_at M h x
  have h2 := M.w.pos _ x (M.j_mem x)
  rw [M.w.nsqForm_eq h hf (M.j_mem x), LineData.flatForm, norm_mul, mul_pow, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  ring

lemma conj_flat_mul {s t : M.E.ι → X → ℂ} (hs : M.E.IsSection s) (ht : M.E.IsSection t) (x : X) :
    conj (M.flat s x) * M.flat t x = M.w.ip s t x := by
  have h2 := M.w.pos _ x (M.j_mem x)
  have h3 : (√(M.w.w (M.j x) x) : ℂ) * √(M.w.w (M.j x) x) = (M.w.w (M.j x) x : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt h2.le]
  rw [M.w.ip_eq hs ht (M.j_mem x), LineData.flat, LineData.flat, map_mul, conj_ofReal, ← h3]
  ring

lemma flat_add (s t : M.E.ι → X → ℂ) (x : X) : M.flat (s + t) x = M.flat s x + M.flat t x := by
  simp only [LineData.flat, Pi.add_apply]; ring

lemma flat_smul (c : ℂ) (s : M.E.ι → X → ℂ) (x : X) : M.flat (c • s) x = c * M.flat s x := by
  simp only [LineData.flat, Pi.smul_apply, smul_eq_mul]; ring

lemma flatForm_add (h : SurfMetric X) (s t : M.E.ι → X → ℂ) (x : X) :
    M.flatForm h (s + t) x = M.flatForm h s x + M.flatForm h t x := by
  simp only [LineData.flatForm, Pi.add_apply]; ring

lemma flatForm_smul (h : SurfMetric X) (c : ℂ) (s : M.E.ι → X → ℂ) (x : X) :
    M.flatForm h (c • s) x = c * M.flatForm h s x := by
  simp only [LineData.flatForm, Pi.smul_apply, smul_eq_mul]; ring

lemma measurable_flat [BorelSpace X] {s : M.E.ι → X → ℂ} (hs : M.E.IsSection s) :
    Measurable (M.flat s) := by
  refine measurable_fibers (G := fun i x => (√(M.w.w i x) : ℂ) * s i x)
    (S := fun i => (M.E.chart i).source) M.j_meas M.j_fin (fun i => ?_) M.j_mem
  exact (continuous_ofReal.comp_continuousOn (M.w.w_continuousOn i).sqrt).mul (hs.continuousOn i)

lemma measurable_flatForm [BorelSpace X] (h : SurfMetric X) {f : M.E.ι → X → ℂ}
    (hf : M.E.IsForm f) : Measurable (M.flatForm h f) := by
  refine measurable_fibers (G := fun i x =>
    (√(M.w.w i x * (2 / h.dens (M.E.chart i) (M.E.chart i x))) : ℂ) * f i x)
    (S := fun i => (M.E.chart i).source) M.j_meas M.j_fin (fun i => ?_) M.j_mem
  have hc := M.E.chart_hol i
  have hm : MapsTo (M.E.chart i) (M.E.chart i).source (M.E.chart i).target :=
    fun x hx => (M.E.chart i).map_source hx
  refine (continuous_ofReal.comp_continuousOn (ContinuousOn.sqrt ?_)).mul (hf.continuousOn i)
  exact (M.w.w_continuousOn i).mul (continuousOn_const.div
    ((h.smooth _ hc).continuousOn.comp (M.E.chart i).continuousOn hm)
      fun x hx => (h.pos _ hc _ (hm hx)).ne')

lemma dbarAt_add (a : closedForms X) {s t : M.E.ι → X → ℂ} (hs : M.E.IsSection s)
    (ht : M.E.IsSection t) : M.dbarAt a (s + t) = M.dbarAt a s + M.dbarAt a t := by
  funext i x
  simp only [LineData.dbarAt, HolLine.dbar_add hs ht, Pi.add_apply]; ring

lemma dbarAt_smul (a : closedForms X) (c : ℂ) {s : M.E.ι → X → ℂ} (hs : M.E.IsSection s) :
    M.dbarAt a (c • s) = c • M.dbarAt a s := by
  funext i x
  simp only [LineData.dbarAt, HolLine.dbar_smul c hs, Pi.smul_apply, smul_eq_mul]; ring

/-- `∂̄ s - 2πi a⁰¹ s` is a form with values in the line. -/
lemma dbarAt_isForm [IsManifold 𝓘(ℂ) ω X] (a : closedForms X) {s : M.E.ι → X → ℂ} (hs : M.E.IsSection s) :
    M.E.IsForm (M.dbarAt a s) where
  smooth i := by
    have h1 : ContDiffOn ℝ ∞ (fun z => M.E.dbar s i ((M.E.chart i).symm z) -
        2 * Real.pi * I * a.1 (M.E.chart i) z * s i ((M.E.chart i).symm z)) (M.E.chart i).target :=
      (hs.dbar_isForm.smooth i).sub
        ((contDiffOn_const.mul (a.2.1 _ (M.E.chart_hol i))).mul (hs.smooth i))
    refine h1.congr fun z hz => ?_
    simp only [LineData.dbarAt, (M.E.chart i).right_inv hz]
  change i j x hx := by
    simp only [LineData.dbarAt]
    rw [hs.dbar_isForm.change i j x hx, a.2.2.1 _ _ (M.E.chart_hol i) (M.E.chart_hol j) x hx]
    conv_lhs => rw [hs.change i j x hx]
    ring
  zero i x hx := by
    simp only [LineData.dbarAt, hs.dbar_isForm.zero i x hx, hs.zero i x hx, mul_zero, sub_zero]

lemma isTwisted_iff (a : closedForms X) {s : M.E.ι → X → ℂ} :
    M.IsTwisted a s ↔ M.E.IsSection s ∧ M.dbarAt a s = 0 := by
  refine and_congr_right fun hs => ⟨fun h => ?_, fun h i x _ => ?_⟩
  · funext i x
    by_cases hx : x ∈ (M.E.chart i).source
    · simp only [LineData.dbarAt, h i x hx, sub_self]; rfl
    · simp only [LineData.dbarAt, HolLine.dbar_of_notMem s hx, hs.zero i x hx, mul_zero, sub_zero]
      rfl
  · exact sub_eq_zero.1 (congrFun (congrFun h i) x)

lemma vanishTo_zero {s : M.E.ι → X → ℂ} (hs : M.E.IsSection s) (p : X) : M.VanishTo s p 0 := by
  have h1 : ContinuousAt (fun x => s (M.E.idx p) x) p :=
    (hs.continuousOn (M.E.idx p)).continuousAt
      ((M.E.chart (M.E.idx p)).open_source.mem_nhds (M.E.idx_mem p))
  simp only [LineData.VanishTo, pow_zero]
  exact h1.isBigO_one ℂ

/-- The lowest level consists of the vectors that are given by smooth sections. -/
lemma mem_U_iff [IsManifold 𝓘(ℂ) ω X] (a : closedForms X) (f : M.Space) :
    f ∈ M.U a ↔ ∃ s, M.Rep a f s := by
  rw [LineData.U, M.mem_Uvan_iff]
  exact ⟨fun ⟨s, h, _⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨s, h, fun p => vanishTo_zero M h.1.1 p⟩⟩

end basics

section hilbert

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A linear map that is bounded relative to another one extends to the closure of its range, and by zero
to the orthogonal complement. -/
lemma exists_ext (e f : V →ₗ[ℂ] H) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ s, ‖f s‖ ≤ C * ‖e s‖) :
    ∃ S : H →L[ℂ] H, (∀ s, S (e s) = f s) ∧ (∀ g, ‖S g‖ ≤ C * ‖g‖) ∧
      ∀ g, S ((LinearMap.range e).topologicalClosure.starProjection g) = S g := by
  set K := (LinearMap.range e).topologicalClosure with hK
  have hmem (s : V) : e s ∈ K := Submodule.le_topologicalClosure _ (LinearMap.mem_range_self e s)
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let e' : V →ₗ[ℂ] K := e.codRestrict K hmem
  have hd : DenseRange e' := by
    intro x
    rw [closure_subtype]
    have h1 : (Subtype.val '' range e' : Set H) = LinearMap.range e := by
      ext y
      constructor
      · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
        exact ⟨s, rfl⟩
      · rintro ⟨s, rfl⟩
        exact ⟨e' s, ⟨s, rfl⟩, rfl⟩
    rw [h1, ← Submodule.topologicalClosure_coe]
    exact x.2
  have hb' : ∀ s, ‖f s‖ ≤ C * ‖e' s‖ := hb
  let S₀ : K →L[ℂ] H := f.extendOfNorm e'
  have h0 (s : V) : S₀ (e' s) = f s := LinearMap.extendOfNorm_eq hd ⟨C, hb'⟩ s
  have h1 (x : K) : ‖S₀ x‖ ≤ C * ‖x‖ := LinearMap.norm_extendOfNorm_apply_le hd _ hb' x
  refine ⟨S₀ ∘L K.orthogonalProjectionOnto, fun s => ?_, fun g => ?_, fun g => ?_⟩
  · have h2 := K.orthogonalProjectionOnto_mem_subspace_eq_self (e' s)
    rw [ContinuousLinearMap.comp_apply]
    exact (congrArg S₀ h2).trans (h0 s)
  · rw [ContinuousLinearMap.comp_apply]
    exact (h1 _).trans (mul_le_mul_of_nonneg_left (K.norm_orthogonalProjectionOnto_apply_le g) hC)
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact congrArg S₀ (K.orthogonalProjectionOnto_mem_subspace_eq_self (K.orthogonalProjectionOnto g))

variable {ι : Type} (j : V →ₗ[ℂ] H) (κ : ι → V →ₗ[ℂ] H) (B : ι → H →L[ℂ] H) {C : ℝ}

/-- **The solution operators from an a priori bound.** The vectors `j s` are the sections, `κ a s` is
`∂̄ s` for the flux `a`, and `B a` is the projection to the kernel. -/
theorem abstract_solve (hC : 0 ≤ C) (hK : ∀ a f, ∃ t, κ a t = 0 ∧ j t = B a f)
    (hW : ∀ a s, ‖j s - B a (j s)‖ ≤ C * ‖κ a s‖)
    (hr : ∀ a a' s, ∃ s', κ a' s' = κ a s) :
    ∃ S : ι → H →L[ℂ] H, (∀ a g, ‖S a g‖ ≤ C * ‖g‖) ∧ (∀ a, B a ∘L S a = 0) ∧
      (∀ a (E : H →L[ℂ] H), (∀ x y, ⟪E x, y⟫_ℂ = ⟪x, E y⟫_ℂ) → (∀ s, ∃ s', κ a s' = E (κ a s)) →
        (∀ s, ‖E (j s - B a (j s))‖ ≤ C * ‖E (κ a s)‖) → ∀ g, ‖E (S a g)‖ ≤ C * ‖E g‖) ∧
      ∀ a a' (β : H →L[ℂ] H), (∀ s, κ a s = κ a' s - β (j s)) →
        B a ∘L B a' = B a' + S a ∘L β ∘L B a' ∧ S a' = B a ∘L S a' + S a ∘L (1 - β ∘L S a') := by
  have hB (a : ι) (t : V) (h : κ a t = 0) : B a (j t) = j t := by
    have h1 := hW a t
    rw [h, norm_zero, mul_zero] at h1
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h1)).symm
  let q (a : ι) : V →ₗ[ℂ] H := j - (B a).toLinearMap ∘ₗ j
  have hq (a : ι) (s : V) : q a s = j s - B a (j s) := rfl
  choose S hS1 hS2 hS3 using fun a => exists_ext (κ a) (q a) hC (hW a)
  let K (a : ι) : Submodule ℂ H := (LinearMap.range (κ a)).topologicalClosure
  have (a : ι) : CompleteSpace (K a) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hKK (a a' : ι) : K a = K a' := by
    have h1 : LinearMap.range (κ a) = LinearMap.range (κ a') := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨s, rfl⟩
        obtain ⟨s', h⟩ := hr a a' s
        exact ⟨s', h⟩
      · rintro _ ⟨s, rfl⟩
        obtain ⟨s', h⟩ := hr a' a s
        exact ⟨s', h⟩
    simp only [K, h1]
  -- a closed relation that holds for the sections holds everywhere
  have hcl (a : ι) (Q : H → Prop) (hQ : IsClosed {g | Q g}) (h : ∀ s, Q (κ a s)) (g : H) :
      Q ((K a).starProjection g) := by
    have h1 : (K a).starProjection g ∈ closure (LinearMap.range (κ a) : Set H) := by
      rw [← Submodule.topologicalClosure_coe]
      exact (K a).starProjection_apply_mem g
    refine closure_minimal (t := {g | Q g}) ?_ hQ h1
    rintro _ ⟨s, rfl⟩
    exact h s
  have hBS (a : ι) (g : H) : B a (S a g) = 0 := by
    rw [← hS3 a g]
    refine hcl a (fun g => B a (S a g) = 0)
      (isClosed_eq ((B a).continuous.comp (S a).continuous) continuous_const) (fun s => ?_) g
    obtain ⟨t, h1, h2⟩ := hK a (j s)
    rw [hS1, hq, map_sub, ← h2, hB a t h1, sub_self]
  refine ⟨S, hS2, fun a => ContinuousLinearMap.ext fun g => hBS a g, ?_, ?_⟩
  · intro a E hE hr' hE' g
    have hEK (x : H) (hx : x ∈ K a) : E x ∈ K a := by
      have h1 := hcl a (fun g => E g ∈ K a)
        ((Submodule.isClosed_topologicalClosure _).preimage E.continuous) (fun s => by
          obtain ⟨s', h⟩ := hr' s
          rw [← h]
          exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ s')) x
      rwa [Submodule.starProjection_eq_self_iff.2 hx] at h1
    have h1 : ‖E (S a ((K a).starProjection g))‖ ≤ C * ‖E ((K a).starProjection g)‖ := by
      refine hcl a (fun g => ‖E (S a g)‖ ≤ C * ‖E g‖) (isClosed_le
        ((E.continuous.comp (S a).continuous).norm) (continuous_const.mul E.continuous.norm))
        (fun s => ?_) g
      rw [hS1, hq]
      exact hE' s
    rw [hS3] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
    set p := (K a).starProjection g with hp
    have hpK : p ∈ K a := (K a).starProjection_apply_mem g
    have h2 : ⟪E p, E (g - p)⟫_ℂ = 0 := by
      rw [← hE]
      exact (Submodule.mem_orthogonal _ _).1 ((K a).sub_starProjection_mem_orthogonal g) _
        (hEK _ (hEK _ hpK))
    have h3 : ‖E p‖ ^ 2 = (⟪E p, E g⟫_ℂ).re := by
      have h4 : E g = E p + E (g - p) := by rw [← map_add, add_sub_cancel]
      rw [h4, inner_add_right, h2, add_zero, inner_self_eq_norm_sq_to_K]
      norm_cast
    have h5 : (⟪E p, E g⟫_ℂ).re ≤ ‖E p‖ * ‖E g‖ := (re_le_norm _).trans (norm_inner_le_norm _ _)
    rcases (norm_nonneg (E p)).eq_or_lt with h6 | h6
    · rw [← h6]; exact norm_nonneg _
    · nlinarith
  · intro a a' β hβ
    constructor
    · refine ContinuousLinearMap.ext fun f => ?_
      obtain ⟨t, h1, h2⟩ := hK a' f
      have h3 := hS1 a t
      rw [hβ t, h1, zero_sub, map_neg, hq, neg_eq_iff_eq_neg, neg_sub] at h3
      change B a (B a' f) = B a' f + S a (β (B a' f))
      rw [← h2, h3]
      abel
    · refine ContinuousLinearMap.ext fun g => ?_
      change S a' g = B a (S a' g) + S a (g - β (S a' g))
      have h1 : S a g = S a ((K a').starProjection g) := by
        rw [← hS3 a g]
        change S a ((K a).starProjection g) = _
        simp only [hKK a a']
      have h2 : S a' ((K a').starProjection g) = B a (S a' ((K a').starProjection g)) +
          S a ((K a').starProjection g - β (S a' ((K a').starProjection g))) := by
        refine hcl a' (fun g => S a' g = B a (S a' g) + S a (g - β (S a' g)))
          (isClosed_eq (by fun_prop) (by fun_prop)) (fun s => ?_) g
        obtain ⟨t, h3, h4⟩ := hK a' (j s)
        have h5 : S a' (κ a' s) = j (s - t) := by rw [hS1, hq, map_sub, h4]
        have h6 : κ a' s - β (j (s - t)) = κ a (s - t) := by
          rw [hβ, map_sub (κ a'), h3, sub_zero]
        rw [h5, h6, hS1, hq]
        abel
      rw [map_sub, h1, ← map_sub]
      have h7 : S a' ((K a').starProjection g) = S a' g := hS3 a' g
      rwa [h7] at h2

omit [CompleteSpace H] in
/-- **The projection is bounded in a weighted norm**, by duality. -/
theorem weighted_proj {κ : V →ₗ[ℂ] H} {P : V → Prop} {B E E' : H →L[ℂ] H} (hC : 0 ≤ C) {c : ℝ} (hc : 0 ≤ c)
    (hBs : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ)
    (hE : ∀ x y, ⟪E x, y⟫_ℂ = ⟪x, E y⟫_ℂ) (hE' : ∀ x y, ⟪E' x, y⟫_ℂ = ⟪x, E' y⟫_ℂ)
    (hEE : ∀ x, E' (E x) = x) (hK : ∀ f, ∃ t, P t ∧ j t = B f)
    (hW : ∀ s, ‖E' (j s - B (j s))‖ ≤ C * ‖E' (κ s)‖)
    (h : ∀ t, P t → ∃ s, j s = E (E (j t)) ∧ ‖E' (κ s)‖ ≤ c * ‖E (j t)‖) (f : H) :
    ‖E (B f)‖ ≤ (1 + C * c) * ‖E f‖ := by
  obtain ⟨t, h1, h2⟩ := hK f
  obtain ⟨s, h3, h4⟩ := h t h1
  set g := B f with hg
  rw [h2] at h3 h4
  have h5 : ((‖E g‖ ^ 2 : ℝ) : ℂ) = ⟪E g, E f⟫_ℂ - ⟪E' (j s - B (j s)), E f⟫_ℂ := by
    have e1 : ((‖E g‖ ^ 2 : ℝ) : ℂ) = ⟪E g, E g⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [e1, hE', hEE, inner_sub_left, hBs, ← hg, h3, ← hE, ← hE (E g) f]
    ring
  have h6 : ‖E g‖ ^ 2 ≤ ‖E g‖ * ‖E f‖ + C * (c * ‖E g‖) * ‖E f‖ := by
    have e1 : ‖E g‖ ^ 2 = ‖((‖E g‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [e1, h5]
    refine (norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _) ?_)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (hW s).trans (mul_le_mul_of_nonneg_left h4 hC)
  rcases (norm_nonneg (E g)).eq_or_lt with h7 | h7
  · rw [← h7]; positivity
  · refine le_of_mul_le_mul_left ?_ h7
    calc ‖E g‖ * ‖E g‖ = ‖E g‖ ^ 2 := by ring
      _ ≤ _ := h6
      _ = _ := by ring

end hilbert

section weight

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {e : SmoothFamily X} {h : SurfMetric X}
  {C : ℝ}

/-- The Laplacian of the weight is bounded from both sides, for both signs of the rate. -/
lemma weight_lap_abs (hb : e.Bound h C) {ε L : ℝ} (hL : 1 ≤ L) (x : X)
    {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c) {z : ℂ} (hz : z ∈ c.target) :
    |Δ (fun ζ => e.weight ε L x (c.symm ζ)) z| ≤
      |ε| * (8 + Fintype.card e.J) * C * (L ^ 2 * h.dens c z) := by
  set s := e.D x (c.symm z) with hs
  have hs0 : 0 ≤ s := e.D_nonneg _ _
  have hL0 : 0 < L := by linarith
  have hp : 0 < 1 + L ^ 2 * s := by positivity
  have hd := h.pos c hc z hz
  have hC := hb.pos
  set R := √(1 + L ^ 2 * s) with hR
  have hR2 : R ^ 2 = 1 + L ^ 2 * s := Real.sq_sqrt hp.le
  have hR1 : 1 ≤ R := by rw [hR]; exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg L])
  have hR0 : 0 < R := by linarith
  have hθ : ContDiffAt ℝ 2 (fun s => ε * √(1 + L ^ 2 * s)) s :=
    contDiffAt_const.mul (ContDiffAt.sqrt (by fun_prop) hp.ne')
  have h1 := laplacian_comp_real (θ := fun s => ε * √(1 + L ^ 2 * s))
    (G := fun ζ => e.D x (c.symm ζ)) (z := z) hθ
    (((e.D_smooth x).contDiffAt hc hz).of_le (by simp))
  have h2 : Δ (fun ζ => e.weight ε L x (c.symm ζ)) z =
      4 * -(ε * L ^ 4 / (4 * R ^ 3)) * ‖dbarC (fun ζ => (e.D x (c.symm ζ) : ℂ)) z‖ ^ 2 +
        ε * L ^ 2 / (2 * R) * Δ (fun ζ => e.D x (c.symm ζ)) z := by
    rw [hR, ← (Embedding.deriv_weight ε L hp).deriv, ← Embedding.deriv2_weight ε L hp]; exact h1
  rw [h2]
  have g1 := hb.grad_D x hc hz
  have g2 := hb.lap_D x hc hz
  rw [← hs] at g1 g2
  have hsR : L * √s ≤ R := by
    rw [hR]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hs0]; linarith
  have hε := abs_nonneg ε
  have k1 : |4 * -(ε * L ^ 4 / (4 * R ^ 3)) * ‖dbarC (fun ζ => (e.D x (c.symm ζ) : ℂ)) z‖ ^ 2| ≤
      4 * |ε| * C * (L ^ 2 * h.dens c z) := by
    calc _ = |ε| * L ^ 4 / R ^ 3 * ‖dbarC (fun ζ => (e.D x (c.symm ζ) : ℂ)) z‖ ^ 2 := by
          have h3 : 4 * -(ε * L ^ 4 / (4 * R ^ 3)) = -(ε * (L ^ 4 / R ^ 3)) := by field_simp
          rw [h3, abs_mul, abs_neg, abs_mul, abs_of_pos (show 0 < L ^ 4 / R ^ 3 by positivity),
            abs_of_nonneg (sq_nonneg ‖_‖), mul_div_assoc]
      _ ≤ |ε| * L ^ 4 / R ^ 3 * (4 * C * s * h.dens c z) := by gcongr
      _ = 4 * |ε| * C * (L ^ 2 * h.dens c z) * (L ^ 2 * s / R ^ 3) := by field_simp
      _ ≤ 4 * |ε| * C * (L ^ 2 * h.dens c z) * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          nlinarith [pow_le_pow_right₀ hR1 (show 2 ≤ 3 by norm_num)]
      _ = _ := mul_one _
  have k2 : |ε * L ^ 2 / (2 * R) * Δ (fun ζ => e.D x (c.symm ζ)) z| ≤
      |ε| * (4 + Fintype.card e.J) * C * (L ^ 2 * h.dens c z) := by
    have k3 : (8 + 2 * (Fintype.card e.J : ℝ) * √s) / (2 * R) ≤ 4 + Fintype.card e.J := by
      rw [div_le_iff₀ (by positivity)]
      have k4 : √s ≤ R := by
        refine le_trans ?_ hsR
        nlinarith [Real.sqrt_nonneg s]
      have k5 : (Fintype.card e.J : ℝ) * √s ≤ (Fintype.card e.J : ℝ) * R := by gcongr
      nlinarith
    calc _ = |ε| * L ^ 2 / (2 * R) * |Δ (fun ζ => e.D x (c.symm ζ)) z| := by
          rw [abs_mul, abs_div, abs_mul, abs_of_pos (show 0 < L ^ 2 by positivity),
            abs_of_pos (show 0 < 2 * R by positivity)]
      _ ≤ |ε| * L ^ 2 / (2 * R) * ((8 + 2 * (Fintype.card e.J) * √s) * C * h.dens c z) := by gcongr
      _ = ((8 + 2 * (Fintype.card e.J : ℝ) * √s) / (2 * R)) *
          (|ε| * C * (L ^ 2 * h.dens c z)) := by ring
      _ ≤ (4 + Fintype.card e.J) * (|ε| * C * (L ^ 2 * h.dens c z)) := by gcongr
      _ = _ := by ring
  refine (abs_add_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq ?_))
  ring

end weight

section transfer

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A complex function that is smooth in every holomorphic chart. -/
def SmoothC (G : X → ℂ) : Prop :=
  ∀ c : OpenPartialHomeomorph X ℂ, HolChart c → ContDiffOn ℝ ∞ (fun z => G (c.symm z)) c.target

lemma smoothC_of_local {f : X → ℂ} (H : ∀ x, ∃ c, HolChart c ∧ x ∈ c.source ∧
    ContDiffAt ℝ ∞ (fun z => f (c.symm z)) (c x)) : SmoothC f := by
  intro c' hc' z hz
  obtain ⟨c, hc, hx, hf⟩ := H (c'.symm z)
  have hx' : c'.symm z ∈ c'.source := c'.map_target hz
  have h1 := trans_analyticAt hc' hc hx' hx
  rw [c'.right_inv hz] at h1
  have h2 : ContDiffAt ℝ ∞ (fun ζ => (fun ξ => f (c.symm ξ)) (c (c'.symm ζ))) z :=
    ContDiffAt.comp (g := fun ξ => f (c.symm ξ)) (f := fun ζ => c (c'.symm ζ)) z hf
      ((h1.contDiffAt (n := ∞)).restrict_scalars ℝ)
  have hev := ev_trans (c' := c) hx' hx
  rw [c'.right_inv hz] at hev
  refine (h2.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hev] with ζ hζ
  simp only [hζ.2]

variable {E : HolLine X}

lemma isForm_cmul {G : X → ℂ} (hG : SmoothC G) {f : E.ι → X → ℂ} (hf : E.IsForm f) :
    E.IsForm fun i x => G x * f i x where
  smooth i := (hG _ (E.chart_hol i)).mul (hf.smooth i)
  change i j x hx := by simp only [hf.change i j x hx]; ring
  zero i x hx := by simp only [hf.zero i x hx, mul_zero]

lemma isForm_sum {κ : Type} (t : Finset κ) {f : κ → E.ι → X → ℂ} (hf : ∀ k ∈ t, E.IsForm (f k)) :
    E.IsForm fun i x => ∑ k ∈ t, f k i x where
  smooth i := ContDiffOn.sum fun k hk => (hf k hk).smooth i
  change i j x hx := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => (hf k hk).change i j x hx
  zero i x hx := Finset.sum_eq_zero fun k hk => (hf k hk).zero i x hx

/-- Near every point there is a section that vanishes at the point, with a derivative `∂̄` that does not
vanish there. -/
lemma exists_section_dbar [T2Space X] (E : HolLine X) (x₀ : X) : ∃ s, E.IsSection s ∧
    s (E.idx x₀) x₀ = 0 ∧ E.dbar s (E.idx x₀) x₀ ≠ 0 := by
  classical
  set i₀ := E.idx x₀ with hi₀
  set c := E.chart i₀ with hc
  have hch : HolChart c := E.chart_hol i₀
  have hx₀ : x₀ ∈ c.source := E.idx_mem x₀
  set z₀ := c x₀ with hz₀
  obtain ⟨r, hr, hK⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (c.open_target.mem_nhds (c.map_source hx₀))
  let b : ContDiffBump z₀ := ⟨r / 2, r, by positivity, by linarith⟩
  let G : ℂ → ℂ := fun z => (b z : ℂ) * conj (z - z₀)
  have hG : ContDiff ℝ ∞ G := (ofRealCLM.contDiff.comp b.contDiff).mul
    (conjCLE.contDiff.comp (contDiff_id.sub contDiff_const))
  have hG0 (z : ℂ) (hz : z ∉ Metric.closedBall z₀ r) : G z = 0 := by
    have h1 : b z = 0 := b.zero_of_le_dist (by
      rw [Metric.mem_closedBall, not_le] at hz; exact hz.le)
    simp only [G, h1, ofReal_zero, zero_mul]
  let s : E.ι → X → ℂ := fun i x =>
    if x ∈ (E.chart i).source ∧ x ∈ c.source then E.g i i₀ x * G (c x) else 0
  set K := c.symm '' Metric.closedBall z₀ r with hKdef
  have hKc : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hK)).isClosed
  have hKs : K ⊆ c.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact c.map_target (hK hz)
  have hs : E.IsSection s := by
    refine ⟨fun i z hz => ContDiffAt.contDiffWithinAt ?_, fun i j x hx => ?_, fun i x hx => ?_⟩
    · have hi := (E.chart i).map_target hz
      have hzz := (E.chart i).right_inv hz
      by_cases hx : (E.chart i).symm z ∈ c.source
      · have h1 := (trans_analyticAt (E.chart_hol i) hch hi hx)
        have h2 : AnalyticAt ℂ (fun z => E.g i i₀ ((E.chart i).symm z))
            (E.chart i ((E.chart i).symm z)) :=
          (E.g_hol i i₀).analyticAt
            (((E.chart i).symm.trans c).open_source.mem_nhds (mem_trans_source hi hx))
        have h3 := ev_trans hi hx
        rw [hzz] at h1 h2 h3
        have h4 : ContDiffAt ℝ ∞ (fun z => E.g i i₀ ((E.chart i).symm z) *
            G (c ((E.chart i).symm z))) z :=
          ((h2.contDiffAt (n := ∞)).restrict_scalars ℝ).mul
            (ContDiffAt.comp (g := G) z hG.contDiffAt ((h1.contDiffAt (n := ∞)).restrict_scalars ℝ))
        refine h4.congr_of_eventuallyEq ?_
        filter_upwards [h3] with ζ hζ
        exact ite_eq_left hζ.1
      · have h1 : (E.chart i).symm z ∉ K := fun h => hx (hKs h)
        refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [((E.chart i).continuousAt_symm hz).eventually
          (hKc.isOpen_compl.mem_nhds h1)] with ζ hζ
        by_cases h2 : (E.chart i).symm ζ ∈ (E.chart i).source ∧ (E.chart i).symm ζ ∈ c.source
        · have h3 : G (c ((E.chart i).symm ζ)) = 0 :=
            hG0 _ fun h => hζ ⟨_, h, c.left_inv h2.2⟩
          simp only [s, ite_eq_left h2, h3, mul_zero]
        · simp only [s, ite_eq_right h2]
    · by_cases h1 : x ∈ c.source
      · simp only [s, ite_eq_left (And.intro hx.1 h1), ite_eq_left (And.intro hx.2 h1)]
        rw [← E.cocycle i j i₀ x ⟨hx, h1⟩]; ring
      · simp only [s, ite_eq_right fun h : x ∈ (E.chart i).source ∧ x ∈ c.source => h1 h.2,
          ite_eq_right fun h : x ∈ (E.chart j).source ∧ x ∈ c.source => h1 h.2, mul_zero]
    · simp only [s, ite_eq_right fun h : x ∈ (E.chart i).source ∧ x ∈ c.source => hx h.1]
  have hGz : G z₀ = 0 := by simp [G]
  refine ⟨s, hs, ?_, ?_⟩
  · simp only [s, ← hz₀, hGz, mul_zero, ite_self]
  · have h1 : E.dbar s i₀ x₀ = dbarC (fun z => s i₀ (c.symm z)) z₀ := HolLine.dbar_of_mem s hx₀
    have h2 : (fun z => s i₀ (c.symm z)) =ᶠ[𝓝 z₀] fun z => E.g i₀ i₀ (c.symm z) * G z := by
      filter_upwards [c.open_target.mem_nhds (c.map_source hx₀)] with z hz
      have h3 := c.map_target hz
      simp only [s]
      rw [ite_eq_left ⟨h3, h3⟩, c.right_inv hz]
    have h4 : DifferentiableAt ℂ (fun z => E.g i₀ i₀ (c.symm z)) z₀ :=
      (E.g_hol i₀ i₀).differentiableAt
        ((c.symm.trans c).open_source.mem_nhds (mem_trans_source hx₀ hx₀))
    have h5 : dbarC G z₀ = 1 := by
      have h6 : G =ᶠ[𝓝 z₀] fun z => conj (z - z₀) := by
        filter_upwards [Metric.closedBall_mem_nhds z₀ (show 0 < r / 2 by positivity)] with z hz
        have h7 : b z = 1 := b.one_of_mem_closedBall hz
        simp only [G, h7, ofReal_one, one_mul]
      rw [dbarC_congr h6, dbarC_conj_hol (φ := fun z => z - z₀) (by fun_prop)]
      simp
    rw [h1, dbarC_congr h2, dbarC_mul (h4.restrictScalars ℝ)
      ((hG.differentiable (by simp)) z₀), hGz, h5, mul_zero, zero_add, mul_one, hz₀, c.left_inv hx₀]
    exact E.g_ne i₀ i₀ x₀ ⟨hx₀, hx₀⟩

/-- Finitely many forms without a common zero generate all forms over the smooth functions. -/
lemma form_decomp (h : SurfMetric X) (t : Finset X) {θ : X → E.ι → X → ℂ} (hθ : ∀ p, E.IsForm (θ p))
    (hne : ∀ x, ∃ p ∈ t, θ p (E.idx x) x ≠ 0) {f : E.ι → X → ℂ} (hf : E.IsForm f) :
    ∃ G : X → X → ℂ, (∀ p, SmoothC (G p)) ∧ ∀ i x, f i x = ∑ p ∈ t, G p x * θ p i x := by
  let S (i : E.ι) (x : X) : ℝ := ∑ q ∈ t, ‖θ q i x‖ ^ 2
  let G (p x : X) : ℂ := conj (θ p (E.idx x) x) * f (E.idx x) x / (S (E.idx x) x : ℂ)
  -- the ratio between two trivializations
  have hq (i : E.ι) (x : X) (hx : x ∈ (E.chart i).source) : ∃ q : ℂ, q ≠ 0 ∧
      ∀ g : E.ι → X → ℂ, E.IsForm g → g i x = q * g (E.idx x) x := by
    refine ⟨E.g i (E.idx x) x * conj (deriv (fun z => E.chart (E.idx x) ((E.chart i).symm z))
      (E.chart i x)), mul_ne_zero (E.g_ne _ _ _ ⟨hx, E.idx_mem x⟩) ?_, fun g hg =>
      hg.change i (E.idx x) x ⟨hx, E.idx_mem x⟩⟩
    exact (map_ne_zero _).2 (deriv_trans_ne h (E.chart_hol i) (E.chart_hol _) hx (E.idx_mem x))
  have hS (i : E.ι) (x : X) (hx : x ∈ (E.chart i).source) : S i x ≠ 0 := by
    obtain ⟨q, hq0, hq1⟩ := hq i x hx
    obtain ⟨p, hp, hp0⟩ := hne x
    have h1 : ‖θ p i x‖ ^ 2 ≤ S i x :=
      Finset.single_le_sum (f := fun q => ‖θ q i x‖ ^ 2) (fun _ _ => sq_nonneg _) hp
    have h2 : θ p i x ≠ 0 := by rw [hq1 _ (hθ p)]; exact mul_ne_zero hq0 hp0
    have h3 : 0 < ‖θ p i x‖ ^ 2 := by positivity
    linarith
  have hG (p : X) (i : E.ι) (x : X) (hx : x ∈ (E.chart i).source) :
      G p x = conj (θ p i x) * f i x / (S i x : ℂ) := by
    obtain ⟨q, hq0, hq1⟩ := hq i x hx
    have h1 : S i x = ‖q‖ ^ 2 * S (E.idx x) x := by
      simp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hq1 _ (hθ p), norm_mul, mul_pow]
    have h2 : (S (E.idx x) x : ℂ) ≠ 0 := by exact_mod_cast hS _ x (E.idx_mem x)
    have h3 : conj q ≠ 0 := (map_ne_zero _).2 hq0
    simp only [G]
    rw [h1, hq1 _ (hθ p), hq1 _ hf]
    push_cast
    rw [← conj_mul', map_mul]
    field_simp
  refine ⟨G, fun p => smoothC_of_local fun x => ?_, fun i x => ?_⟩
  · obtain ⟨i, hi⟩ := E.cover x
    have hn := (E.chart i).open_target.mem_nhds ((E.chart i).map_source hi)
    refine ⟨E.chart i, E.chart_hol i, hi, ?_⟩
    have h1 : ContDiffAt ℝ ∞ (fun z => S i ((E.chart i).symm z)) (E.chart i x) :=
      ContDiffAt.sum fun q _ => (((hθ q).smooth i).contDiffAt hn).norm_sq ℂ
    have h2 : ContDiffAt ℝ ∞ (fun z => conj (θ p i ((E.chart i).symm z)) * f i ((E.chart i).symm z) *
        ((S i ((E.chart i).symm z))⁻¹ : ℝ)) (E.chart i x) :=
      ((conjCLE.contDiff.contDiffAt.comp _ (((hθ p).smooth i).contDiffAt hn)).mul
        ((hf.smooth i).contDiffAt hn)).mul (contDiffAt_ofReal (h1.inv (by
          rw [(E.chart i).left_inv hi]; exact hS i x hi)))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hn] with z hz
    rw [hG p i _ ((E.chart i).map_target hz), div_eq_mul_inv, ofReal_inv]
  · by_cases hx : x ∈ (E.chart i).source
    · have h1 : (S i x : ℂ) ≠ 0 := by exact_mod_cast hS i x hx
      have h2 : ∑ p ∈ t, G p x * θ p i x = f i x / S i x * ∑ p ∈ t, ((‖θ p i x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hG p i x hx]
        push_cast
        rw [← conj_mul']
        ring
      rw [h2, ← ofReal_sum]
      exact (div_mul_cancel₀ _ h1).symm
    · rw [hf.zero i x hx]
      exact (Finset.sum_eq_zero fun p _ => by rw [(hθ p).zero i x hx, mul_zero]).symm

variable [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [IsManifold 𝓘(ℂ) ω X]

/-- **The equation with a flux**: every smooth form `f` is `∂̄ s - 2πi a⁰¹ s` for a smooth section `s`. -/
theorem exists_solution (F2 : DbarL2Estimate) {h : SurfMetric X} {μ : Measure X} (hμ : h.IsArea μ)
    (M : LineData X) (a : closedForms X) (T : M.Twist a) {c : ℝ} (hc : 0 < c)
    (hcurv : T.M'.w.TwistedCurvGE h c) {f : M.E.ι → X → ℂ} (hf : M.E.IsForm f) :
    ∃ s, M.E.IsSection s ∧ ∀ x, M.flatForm h (M.dbarAt a s) x = M.flatForm h f x := by
  choose s hs hs0 hs1 using fun x₀ => exists_section_dbar M.E x₀
  have hθ (p : X) : M.E.IsForm (M.dbarAt a (s p)) := dbarAt_isForm M a (hs p)
  -- the points where one of the forms does not vanish
  have hU (p : X) : {x | M.dbarAt a (s p) (M.E.idx x) x ≠ 0} ∈ 𝓝 p := by
    have hp := M.E.idx_mem p
    have h1 : M.dbarAt a (s p) (M.E.idx p) p ≠ 0 := by
      simp only [LineData.dbarAt, hs0, mul_zero, sub_zero]; exact hs1 p
    have h2 : ContinuousAt (M.dbarAt a (s p) (M.E.idx p)) p :=
      ((hθ p).continuousOn _).continuousAt ((M.E.chart _).open_source.mem_nhds hp)
    filter_upwards [h2.eventually_ne h1, (M.E.chart _).open_source.mem_nhds hp] with x h3 h4 h5
    refine h3 ?_
    rw [(hθ p).change _ (M.E.idx x) x ⟨h4, M.E.idx_mem x⟩, h5, mul_zero]
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun p _ => hU p
  have hne (x : X) : ∃ p ∈ t, M.dbarAt a (s p) (M.E.idx x) x ≠ 0 := by
    have := ht (mem_univ x)
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at this
    exact this
  obtain ⟨G, hG, hfG⟩ := form_decomp h t hθ hne hf
  let f' : T.M'.E.ι → X → ℂ := fun i x => ∑ p ∈ t, G p x * T.M'.E.dbar (T.T (s p)) i x
  have hf' : T.M'.E.IsForm f' :=
    isForm_sum t fun p _ => isForm_cmul (hG p) (T.sec _ (hs p)).dbar_isForm
  obtain ⟨s', hs', hds, -⟩ := F2 X h μ hμ T.M'.E T.M'.w c hc hcurv f' hf'
  obtain ⟨u, hu, rfl⟩ := T.surj s' hs'
  refine ⟨u, hu, fun x => ?_⟩
  have hφ : T.φ x ≠ 0 := by
    have := T.φ_norm x
    intro h0
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  refine mul_left_cancel₀ hφ ?_
  rw [← T.dbar_T u hu h x, hds]
  have h1 : T.M'.flatForm h f' x = ∑ p ∈ t, G p x * T.M'.flatForm h (T.M'.E.dbar (T.T (s p))) x := by
    simp only [LineData.flatForm, f', Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  have h2 : M.flatForm h f x = ∑ p ∈ t, G p x * M.flatForm h (M.dbarAt a (s p)) x := by
    simp only [LineData.flatForm]
    rw [hfG, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [T.dbar_T _ (hs p)]
  ring

end transfer

section mult

variable {X : Type} [MeasurableSpace X] {ν : Measure X}

lemma lp_norm_sq (f : Lp ℂ 2 ν) : ‖f‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 ∂ν := by
  have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ((∫ y, ‖f y‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    have h2 : ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← h2, L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [inner_self_eq_norm_sq_to_K]
    norm_cast
  exact_mod_cast h1

/-- The weight function `exp (σ √(1 + r²))`. -/
def wt (d : DistFun X) (σ : ℝ) (x y : X) : ℝ := Real.exp (σ * √(1 + d.r x y ^ 2))

lemma wt_sq (d : DistFun X) (σ : ℝ) (x y : X) :
    wt d σ x y ^ 2 = Real.exp (2 * σ * √(1 + d.r x y ^ 2)) := by
  rw [wt, ← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- The multiplication by the weight. -/
lemma exists_wt (d : DistFun X) (ν : Measure X) (σ : ℝ) (x : X) :
    ∃ E : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, IsMult (fun y => (wt d σ x y : ℂ)) E := by
  obtain ⟨B, hB⟩ := d.bdd
  have h1 : Measurable fun y => (wt d σ x y : ℂ) := by
    refine measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.const_mul ?_ σ))
    exact (measurable_const.add ((d.meas x).pow_const 2)).sqrt
  refine exists_isMult h1 (B := Real.exp (|σ| * √(1 + B ^ 2))) fun y => ?_
  rw [norm_real, wt, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.2 ?_
  have h2 : d.r x y ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (d.nonneg x y) (hB x y) 2
  calc σ * √(1 + d.r x y ^ 2) ≤ |σ| * √(1 + d.r x y ^ 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self σ) (Real.sqrt_nonneg _)
    _ ≤ _ := by gcongr

variable {d : DistFun X} {σ : ℝ} {x : X} {E E' : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}

lemma wt_norm_sq (hE : IsMult (fun y => (wt d σ x y : ℂ)) E) (f : Lp ℂ 2 ν) :
    ‖E f‖ ^ 2 = wnorm d ν σ x f := by
  rw [lp_norm_sq, wnorm]
  refine integral_congr_ae ?_
  filter_upwards [hE f] with y hy
  simp only [hy, norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs, wt_sq]
  ring

lemma wt_symm (hE : IsMult (fun y => (wt d σ x y : ℂ)) E) (f g : Lp ℂ 2 ν) :
    ⟪E f, g⟫_ℂ = ⟪f, E g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hE f, hE g] with y h1 h2
  simp only [h1, h2, RCLike.inner_apply, map_mul, conj_ofReal]
  ring

lemma wt_inv (hE : IsMult (fun y => (wt d σ x y : ℂ)) E)
    (hE' : IsMult (fun y => (wt d (-σ) x y : ℂ)) E') (f : Lp ℂ 2 ν) : E' (E f) = f := by
  refine Lp.ext ?_
  filter_upwards [hE' (E f), hE f] with y h1 h2
  rw [h1, h2, ← mul_assoc, ← ofReal_mul, wt, wt, ← Real.exp_add]
  simp

end mult

section spaces

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] (M : LineData X)

/-- The smooth sections. -/
def Sec : Submodule ℂ (M.E.ι → X → ℂ) where
  carrier := {s | M.E.IsSection s}
  add_mem' h1 h2 := h1.add h2
  zero_mem' := HolLine.IsSection.zero_section
  smul_mem' c _ h := h.smul c

variable [BorelSpace X] [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] [IsFiniteMeasure M.ν]

omit [ChartedSpace ℂ X] [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ) ω X] in
lemma bdd_of_sq {F : X → ℂ} {N : X → ℝ} (h : ∀ x, ‖F x‖ ^ 2 = N x) (hN : Continuous N) :
    ∃ C, ∀ x, ‖F x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hN.continuousOn
  refine ⟨√C, fun x => Real.le_sqrt_of_sq_le ?_⟩
  rw [h]
  exact (le_abs_self _).trans (hC x (mem_univ x))

omit [IsManifold 𝓘(ℂ) ω X] in
lemma memLp_flat {s : M.E.ι → X → ℂ} (hs : M.E.IsSection s) : MemLp (M.flat s) 2 M.ν := by
  obtain ⟨C, hC⟩ := bdd_of_sq (norm_flat_sq M hs) (M.w.continuous_nsq hs)
  exact MemLp.of_bound (measurable_flat M hs).aestronglyMeasurable C (Filter.Eventually.of_forall hC)

omit [IsManifold 𝓘(ℂ) ω X] in
lemma memLp_flatForm (h : SurfMetric X) {f : M.E.ι → X → ℂ} (hf : M.E.IsForm f) :
    MemLp (M.flatForm h f) 2 M.ν := by
  obtain ⟨C, hC⟩ := bdd_of_sq (norm_flatForm_sq M h hf) (M.w.continuous_nsqForm h hf)
  exact MemLp.of_bound (measurable_flatForm M h hf).aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)

/-- The vector of a section. -/
def vec : Sec M →ₗ[ℂ] M.Space where
  toFun s := (memLp_flat M s.2).toLp _
  map_add' s t := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => flat_add M _ _ x)
  map_smul' c s := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => flat_smul M c _ x)

omit [IsManifold 𝓘(ℂ) ω X] in
lemma vec_coe (s : Sec M) : vec M s =ᵐ[M.ν] M.flat s.1 :=
  MemLp.coeFn_toLp (memLp_flat M s.2)

/-- The vector of the form `∂̄ s - 2πi a⁰¹ s`. -/
def dvec (h : SurfMetric X) (a : closedForms X) : Sec M →ₗ[ℂ] M.Space where
  toFun s := (memLp_flatForm M h (dbarAt_isForm M a s.2)).toLp _
  map_add' s t := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => ?_)
    rw [Submodule.coe_add, dbarAt_add M a s.2 t.2, flatForm_add]; rfl
  map_smul' c s := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => ?_)
    rw [Submodule.coe_smul, dbarAt_smul M a c s.2, flatForm_smul]; rfl

lemma dvec_coe (h : SurfMetric X) (a : closedForms X) (s : Sec M) :
    dvec M h a s =ᵐ[M.ν] M.flatForm h (M.dbarAt a s.1) :=
  MemLp.coeFn_toLp (memLp_flatForm M h (dbarAt_isForm M a s.2))

lemma dvec_eq_zero (h : SurfMetric X) {a : closedForms X} {s : Sec M} (hs : M.IsTwisted a s.1) :
    dvec M h a s = 0 := by
  refine Lp.ext ?_
  filter_upwards [dvec_coe M h a s, Lp.coeFn_zero ℂ 2 M.ν] with x h1 h2
  rw [h1, h2, ((isTwisted_iff M a).1 hs).2]
  simp [LineData.flatForm]

/-- The vectors of the lowest level are the vectors of the twisted sections. -/
lemma mem_U_iff_vec (a : closedForms X) (f : M.Space) :
    f ∈ M.U a ↔ ∃ t : Sec M, M.IsTwisted a t.1 ∧ vec M t = f := by
  rw [mem_U_iff]
  constructor
  · rintro ⟨s, h1, h2⟩
    exact ⟨⟨s, h1.1⟩, h1, Lp.ext ((vec_coe M _).trans h2.symm)⟩
  · rintro ⟨t, h1, rfl⟩
    exact ⟨t.1, h1, vec_coe M t⟩

omit [IsManifold 𝓘(ℂ) ω X] in
lemma inner_vec (s t : Sec M) : ⟪vec M s, vec M t⟫_ℂ = ∫ y, M.w.ip s.1 t.1 y ∂M.ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [vec_coe M s, vec_coe M t] with y h1 h2
  rw [h1, h2, ← conj_flat_mul M s.2 t.2, RCLike.inner_apply, mul_comm]

/-- The lowest level is finite dimensional, if this holds for the holomorphic sections of the twisted
line. -/
lemma finite_U (a : closedForms X) (T : M.Twist a) (hfin : Module.Finite ℂ (HolLine.HolSpace T.M'.E)) :
    Module.Finite ℂ (M.U a) := by
  have hmem (t : HolLine.HolSpace T.M'.E) :
      MemLp (fun x => conj (T.φ x) * T.M'.flat t.val x) 2 M.ν := by
    obtain ⟨C, hC⟩ := bdd_of_sq (norm_flat_sq T.M' t.hol.1) (T.M'.w.continuous_nsq t.hol.1)
    refine MemLp.of_bound ((continuous_conj.measurable.comp T.φ_meas).mul
      (measurable_flat T.M' t.hol.1)).aestronglyMeasurable C (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_conj, T.φ_norm, one_mul]
    exact hC x
  let Φ : HolLine.HolSpace T.M'.E →ₗ[ℂ] M.Space :=
    { toFun := fun t => (hmem t).toLp _
      map_add' := fun s t => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => ?_)
        simp only [HolLine.HolSpace.val_add, flat_add, Pi.add_apply]; ring
      map_smul' := fun c t => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => ?_)
        simp only [HolLine.HolSpace.val_smul, flat_smul, Pi.smul_apply, smul_eq_mul]; ring }
  have hle : M.U a ≤ LinearMap.range Φ := by
    intro f hf
    obtain ⟨t, h1, rfl⟩ := (mem_U_iff_vec M a f).1 hf
    refine ⟨⟨T.T t.1, (T.hol _ t.2).2 h1⟩, MemLp.toLp_congr (hmem _) (memLp_flat M t.2)
      (Filter.Eventually.of_forall fun x => ?_)⟩
    change conj (T.φ x) * T.M'.flat (T.T t.1) x = M.flat t.1 x
    rw [T.flat_T _ t.2, ← mul_assoc, conj_mul', T.φ_norm]
    simp
  have : Module.Finite ℂ (LinearMap.range Φ) := Module.Finite.range Φ
  exact Submodule.finiteDimensional_of_le hle

end spaces

section mag

/-- `∂̄` of a twisted section, multiplied by the exponential of a function with a small gradient. -/
lemma norm_form_exp {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    (M : LineData X) {h : SurfMetric X} {ψ : X → ℝ} (hψ : SmoothFun ψ)
    (hg : ∀ c, HolChart c → ∀ z ∈ c.target,
      2 * ‖dbarC (fun ζ => (ψ (c.symm ζ) : ℂ)) z‖ ^ 2 ≤ (1 / 2 / 8) * h.dens c z)
    {a : closedForms X} {t : M.E.ι → X → ℂ} (ht : M.IsTwisted a t) (y : X) :
    ‖M.flatForm h (M.dbarAt a (HolLine.fmul (fun y => Real.exp (ψ y)) t)) y‖ ^ 2 ≤
      1 / 16 * (Real.exp (ψ y) ^ 2 * ‖M.flat t y‖ ^ 2) := by
  have hy := M.j_mem y
  set i := M.j y with hi
  have hz := (M.E.chart i).map_source hy
  have hd := h.pos _ (M.E.chart_hol i) _ hz
  have hw := M.w.pos i y hy
  have hψe : SmoothFun fun x => Real.exp (ψ x) :=
    fun c hc => Real.contDiff_exp.comp_contDiffOn (hψ c hc)
  have hψd : DifferentiableAt ℝ (fun ζ => ψ ((M.E.chart i).symm ζ)) (M.E.chart i y) :=
    (hψ.contDiffAt (M.E.chart_hol i) hz).differentiableAt (by simp)
  have h1 := hg _ (M.E.chart_hol i) _ hz
  have h2 : M.dbarAt a (HolLine.fmul (fun y => Real.exp (ψ y)) t) i y =
      (Real.exp (ψ y) : ℂ) * dbarC (fun ζ => (ψ ((M.E.chart i).symm ζ) : ℂ)) (M.E.chart i y) *
        t i y := by
    simp only [LineData.dbarAt]
    rw [HolLine.dbar_fmul hψe ht.1 hy, HolLine.dbarC_exp hψd, (M.E.chart i).left_inv hy, ht.2 i y hy]
    simp only [HolLine.fmul]
    ring
  rw [LineData.flatForm, ← hi, h2, LineData.flat, ← hi]
  simp only [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hw.le]
  set D := ‖dbarC (fun ζ => (ψ ((M.E.chart i).symm ζ) : ℂ)) (M.E.chart i y)‖ ^ 2
  set d := h.dens (M.E.chart i) (M.E.chart i y)
  have h3 : D * (2 / d) ≤ 1 / 16 := by
    rw [mul_div_assoc', div_le_iff₀ hd]; linarith
  calc M.w.w i y * (2 / d) * (Real.exp (ψ y) ^ 2 * D * ‖t i y‖ ^ 2)
      = D * (2 / d) * (Real.exp (ψ y) ^ 2 * (M.w.w i y * ‖t i y‖ ^ 2)) := by ring
    _ ≤ _ := by gcongr

variable {R : RefSurface} {A : ℝ} (M : MagLine R A)

/-- The physical metric `L² h`. -/
def phys : SurfMetric R.X := M.h.scale (M.L ^ 2) (pow_pos M.L_pos 2)

instance finite_nu : IsFiniteMeasure M.ν := by
  have := M.h.finite_area M.isArea
  rw [M.ν_eq]
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

lemma phys_area : (phys M).IsArea (ENNReal.ofReal (M.L ^ 2) • M.area) :=
  M.isArea.scale (pow_pos M.L_pos 2)

/-- Integrals over the one-particle measure and over the physical area. -/
lemma integral_nu {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (F : R.X → V) :
    ∫ y, F y ∂M.ν = (2 * Real.pi)⁻¹ • ∫ y, F y ∂(ENNReal.ofReal (M.L ^ 2) • M.area) := by
  have hL := pow_pos M.L_pos 2
  rw [M.ν_eq, integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hL.le,
    ENNReal.toReal_ofReal (by positivity), smul_smul]
  congr 1
  field_simp

lemma twisted_curv (hL : 2 * A ≤ M.L ^ 2) {a : closedForms R.X} (T : M.Twist a) :
    T.M'.w.TwistedCurvGE (phys M) (1 / 2) := by
  refine HolLine.twisted_of_curvIn (C₃ := A)
    (fun c hc z hz => (le_abs_self _).trans (M.geom.gauss c hc z hz)) (pow_pos M.L_pos 2) hL _
    fun i z hz => ?_
  have h1 := (T.curv _ 1 1 M.curv i z hz).1
  have h2 := (phys M).pos _ (T.M'.E.chart_hol i) z hz
  change 3 / 4 * (phys M).dens (T.M'.E.chart i) z ≤ _
  change 1 * (phys M).dens (T.M'.E.chart i) z ≤ _ at h1
  linarith

lemma weight_eq (σ : ℝ) (x y : R.X) :
    M.geom.family.weight σ M.L x y = σ * √(1 + M.dist.r x y ^ 2) := by
  have h1 : M.dist.r x y ^ 2 = M.L ^ 2 * M.geom.D x y := M.geom.dist_sq M.L x y
  rw [h1]; rfl

variable {M}

lemma rate_bounds (hA : 1 ≤ A) {σ : ℝ} (hσ : |σ| * (64 * (1 + (8 + A) * A)) ≤ 1) :
    σ ^ 2 * A ≤ 1 / 128 ∧ |σ| * (8 + A) * A ≤ 1 / 64 := by
  have h0 := abs_nonneg σ
  have hA0 : 0 < A := by linarith
  have h1 : |σ| * ((8 + A) * A) ≤ 1 / 64 := by nlinarith
  have h2 : |σ| ≤ 1 / 64 := by
    have : 0 ≤ |σ| * ((8 + A) * A) := by positivity
    nlinarith
  have h3 : |σ| * A ≤ 1 / 64 := by
    have h4 : A ≤ (8 + A) * A := by nlinarith
    exact (mul_le_mul_of_nonneg_left h4 h0).trans h1
  refine ⟨?_, by linarith⟩
  rw [← sq_abs]
  have h5 : |σ| * (|σ| * A) ≤ 1 / 64 * (1 / 64) := by
    have : 0 ≤ |σ| * A := by positivity
    gcongr
  nlinarith

/-- The gradient of the weight is small in the physical metric. -/
lemma grad_small {σ : ℝ} (hσ : |σ| * (64 * (1 + (8 + A) * A)) ≤ 1) (x : R.X) :
    ∀ c, HolChart c → ∀ z ∈ c.target,
      2 * ‖dbarC (fun ζ => (M.geom.family.weight (2 * σ) M.L x (c.symm ζ) : ℂ)) z‖ ^ 2 ≤
        (1 / 2 / 8) * (phys M).dens c z := by
  intro c hc z hz
  have h1 := M.geom.family_bound.weight_grad (ε := 2 * σ) M.L_pos x hc hz
  have h2 := (phys M).pos c hc z hz
  have h3 := (rate_bounds M.geom.A_one hσ).1
  change _ ≤ (2 * σ) ^ 2 * A * (phys M).dens c z at h1
  have h4 : (2 * σ) ^ 2 * A * (phys M).dens c z ≤ 1 / 32 * (phys M).dens c z :=
    mul_le_mul_of_nonneg_right (by linarith) h2.le
  linarith

/-- **The weighted estimate for a section orthogonal to the lowest level.** -/
lemma weighted (F2 : DbarL2Estimate) (hL1 : 1 ≤ M.L) (hL2 : 2 * A ≤ M.L ^ 2) {σ : ℝ}
    (hσ : |σ| * (64 * (1 + (8 + A) * A)) ≤ 1) {a : closedForms R.X} (T : M.Twist a) (x : R.X)
    {s : M.E.ι → R.X → ℂ} (hs : M.E.IsSection s)
    (horth : ∀ t, M.IsTwisted a t → ∫ y, M.w.ip t s y ∂M.ν = 0) :
    ∫ y, ‖M.flat s y‖ ^ 2 * Real.exp (2 * σ * √(1 + M.dist.r x y ^ 2)) ∂M.ν ≤
      16 * ∫ y, ‖M.flatForm (phys M) (M.dbarAt a s) y‖ ^ 2 *
        Real.exp (2 * σ * √(1 + M.dist.r x y ^ 2)) ∂M.ν := by
  have hs' := T.sec s hs
  have hpi : 0 < (2 * Real.pi)⁻¹ := by positivity
  have key := HolLine.weighted_estimate F2 (phys_area M) T.M'.w (c₀ := 1 / 2) (by norm_num)
    (twisted_curv M hL2 T) (M.geom.family.weight_smooth (2 * σ) M.L x) (grad_small hσ x)
    (fun c hc z hz => by
      have h1 := (abs_le.1 (weight_lap_abs M.geom.family_bound (ε := 2 * σ) hL1 x hc hz)).1
      have h2 := (phys M).pos c hc z hz
      have h3 := (rate_bounds M.geom.A_one hσ).2
      have h4 : |2 * σ| * (8 + Fintype.card M.geom.family.J) * A ≤ 1 / 32 := by
        have h5 : (Fintype.card M.geom.family.J : ℝ) ≤ A := M.geom.card
        have h6 : 0 ≤ A := zero_le_one.trans M.geom.A_one
        rw [abs_mul, abs_two]
        calc 2 * |σ| * (8 + Fintype.card M.geom.family.J) * A ≤ 2 * |σ| * (8 + A) * A := by gcongr
          _ ≤ _ := by linarith
      change -(|2 * σ| * (8 + Fintype.card M.geom.family.J) * A * (phys M).dens c z) ≤ _ at h1
      have h7 := mul_le_mul_of_nonneg_right h4 h2.le
      linarith) hs' (fun t' ht' => by
      obtain ⟨t, ht, rfl⟩ := T.surj t' ht'.1
      have h1 := horth t ((T.hol t ht).1 ht')
      rw [integral_nu, smul_eq_zero] at h1
      rw [← h1.resolve_left hpi.ne']
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      rw [← conj_flat_mul T.M' ht'.1 hs', ← conj_flat_mul M.toLineData ht hs, T.flat_T t ht,
        T.flat_T s hs, map_mul]
      have h2 : conj (T.φ y) * T.φ y = 1 := by rw [conj_mul', T.φ_norm]; simp
      linear_combination (conj (M.flat t y) * M.flat s y) * h2)
  have e1 (y : R.X) : ‖M.flat s y‖ ^ 2 * Real.exp (2 * σ * √(1 + M.dist.r x y ^ 2)) =
      T.M'.w.nsq (T.T s) y * Real.exp (M.geom.family.weight (2 * σ) M.L x y) := by
    rw [← norm_flat_sq T.M' hs', T.flat_T s hs, norm_mul, T.φ_norm, one_mul, weight_eq]
  have e2 (y : R.X) : ‖M.flatForm (phys M) (M.dbarAt a s) y‖ ^ 2 *
      Real.exp (2 * σ * √(1 + M.dist.r x y ^ 2)) =
      T.M'.w.nsqForm (phys M) (T.M'.E.dbar (T.T s)) y *
        Real.exp (M.geom.family.weight (2 * σ) M.L x y) := by
    rw [← norm_flatForm_sq T.M' (phys M) hs'.dbar_isForm, T.dbar_T s hs, norm_mul, T.φ_norm, one_mul,
      weight_eq]
  simp only [e1, e2]
  rw [integral_nu, integral_nu, smul_eq_mul, smul_eq_mul]
  have h8 : (8 : ℝ) / (1 / 2) = 16 := by norm_num
  rw [h8] at key
  have h9 := mul_le_mul_of_nonneg_left key hpi.le
  linarith

/-- The change of the operator `∂̄ - 2πi a⁰¹` under a change of the flux. -/
lemma dvec_sub (a a' : closedForms R.X) {β : M.Space →L[ℂ] M.Space}
    (hβ : IsMult (M.formFun (a - a')) β) (s : Sec M.toLineData) :
    dvec M.toLineData (phys M) a s = dvec M.toLineData (phys M) a' s - β (vec M.toLineData s) := by
  refine Lp.ext ?_
  filter_upwards [dvec_coe M.toLineData (phys M) a s, dvec_coe M.toLineData (phys M) a' s,
    vec_coe M.toLineData s, hβ (vec M.toLineData s),
    Lp.coeFn_sub (dvec M.toLineData (phys M) a' s) (β (vec M.toLineData s))] with y h1 h2 h3 h4 h5
  rw [h5, Pi.sub_apply, h1, h2, h4, h3]
  have hw := M.w.pos _ y (M.j_mem y)
  have h6 : √(M.w.w (M.j y) y * (2 / (phys M).dens (M.E.chart (M.j y)) (M.E.chart (M.j y) y))) =
      √(M.w.w (M.j y) y) *
        √(2 / (M.L ^ 2 * M.h.dens (M.E.chart (M.j y)) (M.E.chart (M.j y) y))) :=
    Real.sqrt_mul hw.le _
  have h7 : (a - a').1 (M.E.chart (M.j y)) (M.E.chart (M.j y) y) =
      a.1 (M.E.chart (M.j y)) (M.E.chart (M.j y) y) -
        a'.1 (M.E.chart (M.j y)) (M.E.chart (M.j y) y) := rfl
  simp only [LineData.flatForm, LineData.dbarAt, LineData.flat, MagLine.formFun]
  rw [h6, h7]
  push_cast
  ring

end mag

end Solve

namespace MagLine

open Solve

/-- The function is measurable. -/
theorem formFun_meas (M : MagLine R A) (b : closedForms R.X) : Measurable (M.formFun b) := by
  refine measurable_fibers (G := fun i x => 2 * Real.pi * I * b.1 (M.E.chart i) (M.E.chart i x) *
    (√(2 / (M.L ^ 2 * M.h.dens (M.E.chart i) (M.E.chart i x))) : ℂ))
    (S := fun i => (M.E.chart i).source) M.j_meas M.j_fin (fun i => ?_) M.j_mem
  have hc := M.E.chart_hol i
  have hm : MapsTo (M.E.chart i) (M.E.chart i).source (M.E.chart i).target :=
    fun x hx => (M.E.chart i).map_source hx
  refine (continuousOn_const.mul ((b.2.1 _ hc).continuousOn.comp (M.E.chart i).continuousOn hm)).mul ?_
  refine continuous_ofReal.comp_continuousOn (ContinuousOn.sqrt ?_)
  refine continuousOn_const.div (continuousOn_const.mul
    ((M.h.smooth _ hc).continuousOn.comp (M.E.chart i).continuousOn hm)) fun x hx => ?_
  have := M.h.pos _ hc _ (hm hx)
  have := M.L_pos
  positivity

/-- **The size of a form**, uniformly in the metric and the line: it is at most `C / L`. -/
theorem formFun_le (R : RefSurface) (A : ℝ) (b : closedForms R.X) : ∃ C : ℝ, 0 < C ∧
    ∀ (M : MagLine R A) (y : R.X), ‖M.formFun b y‖ ≤ C / M.L := by
  obtain ⟨C, hC, H⟩ := bdd_of_invariant (X := R.X)
    (fun c z => ‖b.1 c z‖ ^ 2 / R.h.dens c z) (by
      rintro c c' hc hc' x ⟨hx, hx'⟩
      have hne := norm_ne_zero_iff.2 (deriv_trans_ne R.h hc hc' hx hx')
      have hd := (R.h.pos c' hc' _ (c'.map_source hx')).ne'
      rw [b.2.2.1 c c' hc hc' x ⟨hx, hx'⟩, R.h.change c c' hc hc' x ⟨hx, hx'⟩, norm_mul, norm_conj]
      field_simp) (by
      intro c hc
      exact ((b.2.1 c hc).continuousOn.norm.pow 2).div (R.h.smooth c hc).continuousOn
        fun z hz => (R.h.pos c hc z hz).ne')
  refine ⟨√(8 * Real.pi ^ 2 * C * |A|) + 1, by positivity, fun M y => ?_⟩
  have hL := M.L_pos
  have hc := M.E.chart_hol (M.j y)
  have hy := M.j_mem y
  have hz := (M.E.chart (M.j y)).map_source hy
  have hd := M.h.pos _ hc _ hz
  have hd' := R.h.pos _ hc _ hz
  have h1 := H _ hc _ hz
  rw [div_le_iff₀ hd'] at h1
  have h2 := (M.cmp _ hc _ hz).1
  have h3 : ‖M.formFun b y‖ ^ 2 ≤ (√(8 * Real.pi ^ 2 * C * |A|) / M.L) ^ 2 := by
    rw [formFun_norm_sq M b hc hy, div_pow, Real.sq_sqrt (by positivity), div_le_div_iff₀
      (by positivity) (by positivity)]
    have h4 : ‖b.1 (M.E.chart (M.j y)) (M.E.chart (M.j y) y)‖ ^ 2 ≤
        C * (|A| * M.h.dens (M.E.chart (M.j y)) (M.E.chart (M.j y) y)) := by
      refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) hC.le)
      exact mul_le_mul_of_nonneg_right (le_abs_self A) hd.le
    calc _ ≤ 8 * Real.pi ^ 2 * (C * (|A| * M.h.dens (M.E.chart (M.j y)) (M.E.chart (M.j y) y))) *
          M.L ^ 2 := by gcongr
      _ = _ := by ring
  have h5 := abs_le_of_sq_le_sq h3 (by positivity)
  rw [abs_of_nonneg (norm_nonneg _)] at h5
  refine h5.trans ?_
  gcongr
  linarith

/-- **Forms that vanish at a point**: for every point `x` a combination of the fixed forms `b i` that
vanishes at `x` has the size `C r(x, y) / L²`. -/
theorem formFun_le_dist (R : RefSurface) (A : ℝ) {n : ℕ} (b : Fin n → closedForms R.X) : ∃ C : ℝ, 0 < C ∧
    ∀ (M : MagLine R A), 1 ≤ M.L → ∀ (t : Fin n → ℝ) (x : R.X), (∀ i, |t i| ≤ 1) →
      M.formFun (∑ i, t i • b i) x = 0 →
      ∀ y, ‖M.formFun (∑ i, t i • b i) y‖ ≤ C * M.dist.r x y / M.L ^ 2 := by
  have : Nonempty R.X := ConnectedSpace.toNonempty
  obtain ⟨a, ⟨gR⟩⟩ := exists_boundedGeom R.h R.isArea
  have ha1 := gR.A_one
  have ha : 0 < a := one_pos.trans_le ha1
  obtain ⟨K, hK, hKD⟩ := exists_D_le R A gR
  obtain ⟨Λ, hΛ, hLip⟩ := exists_form_lip gR b
  choose Cb hCb hCbM using fun i => MagLine.formFun_le R A (b i)
  set C' : ℝ := ∑ i, Cb i with hC'
  have hC'0 : 0 ≤ C' := Finset.sum_nonneg fun i _ => (hCb i).le
  set Q : ℝ := 8 * Real.pi ^ 2 * ((n * Λ) ^ 2 * (a * K)) * (a * |A|) + C' ^ 2 * (a * K) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨Q + 1, by positivity, fun M _ t x ht hx y => ?_⟩
  have hA : 0 < A := one_pos.trans_le M.geom.A_one
  have hL := M.L_pos
  have hD := M.geom.D_nonneg x y
  have hr0 : 0 ≤ M.dist.r x y := M.dist.nonneg x y
  have hr2 : M.dist.r x y ^ 2 = M.L ^ 2 * M.geom.D x y := M.geom.dist_sq M.L x y
  set β := ∑ i, t i • b i with hβ
  -- it is enough to bound the square
  suffices h : ‖M.formFun β y‖ ^ 2 ≤ Q * M.geom.D x y / M.L ^ 2 by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine h.trans ?_
    have h1 : ((Q + 1) * M.dist.r x y / M.L ^ 2) ^ 2 = (Q + 1) ^ 2 * M.geom.D x y / M.L ^ 2 := by
      rw [div_pow, mul_pow, hr2]; field_simp
    rw [h1]
    gcongr
    nlinarith
  have hDK := hKD M x y
  rcases le_or_gt (gR.D x y) (1 / a) with hcase | hcase
  · obtain ⟨k, hxs, hxb⟩ := gR.cover x
    set c := gR.ch k with hc
    have hch : HolChart c := gR.ch_hol k
    obtain ⟨h1, h2, h3⟩ := gR.near k x hxs (Metric.ball_subset_closedBall hxb) y hcase
    have hsub : Metric.closedBall (0 : ℂ) 3 ⊆ c.target := gR.disc k
    have hx3 : c x ∈ Metric.closedBall (0 : ℂ) 3 :=
      Metric.closedBall_subset_closedBall (by norm_num) (Metric.ball_subset_closedBall hxb)
    have hy3 : c y ∈ Metric.closedBall (0 : ℂ) 3 :=
      Metric.closedBall_subset_closedBall (by norm_num) h2
    have hdx := M.h.pos c hch _ (hsub hx3)
    have hdy := M.h.pos c hch _ (hsub hy3)
    have hzero : β.1 c (c x) = 0 := by
      have h4 := formFun_norm_sq M β hch hxs
      rw [hx, norm_zero, zero_pow two_ne_zero, eq_comm, div_eq_zero_iff] at h4
      have h5 : M.L ^ 2 * M.h.dens c (c x) ≠ 0 := by positivity
      have h6 := h4.resolve_right h5
      have h7 : (8 : ℝ) * Real.pi ^ 2 ≠ 0 := by positivity
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h6).resolve_left h7))
    have hβy : ‖β.1 c (c y)‖ ≤ n * Λ * ‖c x - c y‖ := by
      have h4 : β.1 c (c y) = ∑ i, (t i : ℂ) * ((b i).1 c (c y) - (b i).1 c (c x)) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← sum_form_apply, ← sum_form_apply, ← hβ, hzero, sub_zero]
      rw [h4]
      calc _ ≤ ∑ _i : Fin n, Λ * ‖c x - c y‖ := by
            refine norm_sum_le_of_le _ fun i _ => ?_
            rw [norm_mul, norm_real, Real.norm_eq_abs]
            have h5 := hLip i k _ hy3 _ hx3
            rw [norm_sub_rev (c y)] at h5
            calc _ ≤ 1 * (Λ * ‖c x - c y‖) := by
                  exact mul_le_mul (ht i) h5 (norm_nonneg _) zero_le_one
              _ = _ := one_mul _
        _ = _ := by simp; ring
    have hdl : 1 ≤ a * A * M.h.dens c (c y) := by
      have h4 := gR.dens_lower k _ hy3
      have h5 := (M.cmp c hch _ (hsub hy3)).1
      rw [div_le_iff₀ ha] at h4
      calc (1 : ℝ) ≤ R.h.dens c (c y) * a := h4
        _ ≤ (A * M.h.dens c (c y)) * a := by gcongr
        _ = _ := by ring
    have hβ2 : ‖β.1 c (c y)‖ ^ 2 ≤ (n * Λ) ^ 2 * (a * K) * M.geom.D x y := by
      calc _ ≤ (n * Λ * ‖c x - c y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hβy 2
        _ = (n * Λ) ^ 2 * ‖c x - c y‖ ^ 2 := by ring
        _ ≤ (n * Λ) ^ 2 * (a * (K * M.geom.D x y)) := by
            have h4 : ‖c x - c y‖ ^ 2 ≤ a * gR.D x y := h3
            gcongr
            exact h4.trans (by gcongr)
        _ = _ := by ring
    rw [formFun_norm_sq M β hch h1, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 8 * Real.pi ^ 2 * ‖β.1 c (c y)‖ ^ 2 * M.L ^ 2
        ≤ 8 * Real.pi ^ 2 * ((n * Λ) ^ 2 * (a * K) * M.geom.D x y) * M.L ^ 2 * 1 := by
          rw [mul_one]; gcongr
      _ ≤ 8 * Real.pi ^ 2 * ((n * Λ) ^ 2 * (a * K) * M.geom.D x y) * M.L ^ 2 *
          (a * A * M.h.dens c (c y)) := by gcongr
      _ = 8 * Real.pi ^ 2 * ((n * Λ) ^ 2 * (a * K)) * (a * A) * M.geom.D x y *
          (M.L ^ 2 * M.h.dens c (c y)) := by ring
      _ ≤ Q * M.geom.D x y * (M.L ^ 2 * M.h.dens c (c y)) := by
          have : 0 ≤ C' ^ 2 * (a * K) := by positivity
          gcongr
          rw [hQ, abs_of_pos hA]; linarith
  · have h1 : 1 ≤ a * K * M.geom.D x y := by
      rw [div_lt_iff₀ ha] at hcase
      calc (1 : ℝ) ≤ gR.D x y * a := hcase.le
        _ ≤ K * M.geom.D x y * a := by gcongr
        _ = _ := by ring
    have h2 : ‖M.formFun β y‖ ≤ C' / M.L := by
      rw [hβ, formFun_sum, hC', Finset.sum_div]
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      calc _ ≤ 1 * (Cb i / M.L) :=
            mul_le_mul (ht i) (hCbM i M y) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    calc ‖M.formFun β y‖ ^ 2 ≤ (C' / M.L) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = C' ^ 2 * 1 / M.L ^ 2 := by rw [div_pow, mul_one]
      _ ≤ C' ^ 2 * (a * K * M.geom.D x y) / M.L ^ 2 := by gcongr
      _ = C' ^ 2 * (a * K) * M.geom.D x y / M.L ^ 2 := by ring
      _ ≤ _ := by
          have : 0 ≤ 8 * Real.pi ^ 2 * ((n * Λ) ^ 2 * (a * K)) * (a * |A|) := by positivity
          gcongr
          rw [hQ]; linarith

/-- **The projections and the solution operators.** -/
theorem exists_solve (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) : ∃ ε C L₀ : ℝ,
    0 < ε ∧ 0 < C ∧ 1 ≤ L₀ ∧ ∀ M : MagLine R A, L₀ ≤ M.L →
      ∃ B S : closedForms R.X → M.Space →L[ℂ] M.Space,
        (∀ a, IsStarProjection (B a) ∧ ∀ f, f ∈ M.U a ↔ B a f = f) ∧
        (∀ a, ∀ ε', 0 < ε' → ε' ≤ ε → Tame M.dist ε' C (B a) ∧ Tame M.dist ε' C (S a)) ∧
        (∀ a, B a ∘L S a = 0) ∧
        ∀ a a' (β : M.Space →L[ℂ] M.Space), IsMult (M.formFun (a - a')) β →
          B a ∘L B a' = B a' + S a ∘L β ∘L B a' ∧ S a' = B a ∘L S a' + S a ∘L (1 - β ∘L S a') := by
  by_cases hA : 1 ≤ A
  swap
  · exact ⟨1, 1, 1, one_pos, one_pos, le_rfl, fun M _ => absurd M.geom.A_one hA⟩
  have hA0 : 0 < A := by linarith
  refine ⟨1 / (64 * (1 + (8 + A) * A)), 4, 2 * A + 1, by positivity, by norm_num, by linarith,
    fun M hM => ?_⟩
  have hL1 : 1 ≤ M.L := by linarith
  have hL2 : 2 * A ≤ M.L ^ 2 := by nlinarith
  have hrate {σ ε' : ℝ} (h1 : |σ| ≤ ε') (h2 : ε' ≤ 1 / (64 * (1 + (8 + A) * A))) :
      |σ| * (64 * (1 + (8 + A) * A)) ≤ 1 := by
    have h3 := h1.trans h2
    rwa [le_div_iff₀ (by positivity)] at h3
  let T (a : closedForms R.X) : M.Twist a := Classical.choice (M.toLineData.exists_twist a)
  set N := M.toLineData with hN
  -- the lowest level is closed
  have hfin (a : closedForms R.X) : Module.Finite ℂ (N.U a) := by
    obtain ⟨C, hC⟩ := exists_sup_le M.isArea M.geom (pow_pos M.L_pos 2) hL1 (T a).M'.w
      ((T a).curv _ 1 1 M.curv) (r := M.L ^ 2 / (2 * Real.pi))
      (div_pos (pow_pos M.L_pos 2) (by positivity))
    refine finite_U N a (T a) (OfLine.finite_of_bound (T a).M'.w M.ν (C := C) fun s x => ?_)
    rw [M.ν_eq]
    exact hC s x
  have hcomp (a : closedForms R.X) : CompleteSpace (N.U a) := FiniteDimensional.complete ℂ _
  let B (a : closedForms R.X) : N.Space →L[ℂ] N.Space := (N.U a).starProjection
  have hBsymm (a : closedForms R.X) (f g : N.Space) : ⟪B a f, g⟫_ℂ = ⟪f, B a g⟫_ℂ :=
    (N.U a).inner_starProjection_left_eq_right f g
  have hBK (a : closedForms R.X) (f : N.Space) : ∃ t : Sec N, N.IsTwisted a t.1 ∧ vec N t = B a f :=
    (mem_U_iff_vec N a _).1 ((N.U a).starProjection_apply_mem f)
  -- the a priori bound in all weighted norms
  have hW {σ : ℝ} (hσ : |σ| * (64 * (1 + (8 + A) * A)) ≤ 1) (a : closedForms R.X) (x : R.X)
      {E : N.Space →L[ℂ] N.Space} (hE : IsMult (fun y => (wt M.dist σ x y : ℂ)) E) (s : Sec N) :
      ‖E (vec N s - B a (vec N s))‖ ≤ 4 * ‖E (dvec N (phys M) a s)‖ := by
    obtain ⟨t, h1, h2⟩ := hBK a (vec N s)
    rw [← h2, ← map_sub (vec N)]
    have h3 : dvec N (phys M) a s = dvec N (phys M) a (s - t) := by
      rw [map_sub, dvec_eq_zero N (phys M) h1, sub_zero]
    rw [h3]
    have h4 := weighted F2 hL1 hL2 hσ (T a) x (s - t).2 fun t' ht' => by
      have h5 := inner_vec N ⟨t', ht'.1⟩ (s - t)
      rw [map_sub, h2] at h5
      refine h5.symm.trans ?_
      exact (Submodule.mem_orthogonal _ _).1 ((N.U a).sub_starProjection_mem_orthogonal (vec N s)) _
        ((mem_U_iff_vec N a _).2 ⟨⟨t', ht'.1⟩, ht', rfl⟩)
    have h5 : ‖E (vec N (s - t))‖ ^ 2 ≤ (4 * ‖E (dvec N (phys M) a (s - t))‖) ^ 2 := by
      rw [mul_pow, wt_norm_sq hE, wt_norm_sq hE, wnorm, wnorm]
      have e1 : ∫ y, ‖(vec N (s - t) : N.Space) y‖ ^ 2 *
          Real.exp (2 * σ * √(1 + M.dist.r x y ^ 2)) ∂N.ν =
          ∫ y, ‖N.flat (s - t).1 y‖ ^ 2 * Real.exp (2 * σ * √(1 + M.dist.r x y ^ 2)) ∂N.ν := by
        refine integral_congr_ae ?_
        filter_upwards [vec_coe N (s - t)] with y hy
        rw [hy]
      have e2 : ∫ y, ‖(dvec N (phys M) a (s - t) : N.Space) y‖ ^ 2 *
          Real.exp (2 * σ * √(1 + M.dist.r x y ^ 2)) ∂N.ν =
          ∫ y, ‖N.flatForm (phys M) (N.dbarAt a (s - t).1) y‖ ^ 2 *
            Real.exp (2 * σ * √(1 + M.dist.r x y ^ 2)) ∂N.ν := by
        refine integral_congr_ae ?_
        filter_upwards [dvec_coe N (phys M) a (s - t)] with y hy
        rw [hy]
      rw [e1, e2]
      rw [show (4 : ℝ) ^ 2 = 16 by norm_num]
      exact h4
    exact le_of_sq_le_sq h5 (by positivity)
  -- every form is in the range
  have hrange (a : closedForms R.X) {f : N.E.ι → R.X → ℂ} (hf : N.E.IsForm f) :
      ∃ s' : Sec N, ∀ x, N.flatForm (phys M) (N.dbarAt a s'.1) x = N.flatForm (phys M) f x := by
    obtain ⟨u, hu, h1⟩ := exists_solution F2 (phys_area M) N a (T a) (c := 1 / 2) (by norm_num)
      (twisted_curv M hL2 (T a)) hf
    exact ⟨⟨u, hu⟩, h1⟩
  have hne : Nonempty R.X := ConnectedSpace.toNonempty
  obtain ⟨S, hS1, hS2, hS3, hS4⟩ := abstract_solve (vec N) (fun a => dvec N (phys M) a) B
    (C := 4) (by norm_num) (fun a f => by
      obtain ⟨t, h1, h2⟩ := hBK a f
      exact ⟨t, dvec_eq_zero N (phys M) h1, h2⟩) (fun a s => by
      have h1 : IsMult (fun y => (wt M.dist 0 hne.some y : ℂ)) (1 : N.Space →L[ℂ] N.Space) := by
        intro f
        refine Filter.Eventually.of_forall fun y => ?_
        simp [wt]
      exact hW (by simp) a hne.some h1 s) (fun a a' s => by
      obtain ⟨s', h1⟩ := hrange a' (dbarAt_isForm N a s.2)
      refine ⟨s', Lp.ext ?_⟩
      filter_upwards [dvec_coe N (phys M) a s, dvec_coe N (phys M) a' s'] with y h2 h3
      rw [h2, h3, h1])
  -- the solution operators in the weighted norms
  have hSW {σ : ℝ} (hσ : |σ| * (64 * (1 + (8 + A) * A)) ≤ 1) (a : closedForms R.X) (x : R.X)
      {E : N.Space →L[ℂ] N.Space} (hE : IsMult (fun y => (wt M.dist σ x y : ℂ)) E) (f : N.Space) :
      ‖E (S a f)‖ ≤ 4 * ‖E f‖ := by
    refine hS3 a E (wt_symm hE) (fun s => ?_) (hW hσ a x hE) f
    have h1 : SmoothC fun y => (wt M.dist σ x y : ℂ) := by
      have h2 := M.geom.family.weight_smooth σ M.L x
      intro c hc
      have h3 : ContDiffOn ℝ ∞ (fun z => wt M.dist σ x (c.symm z)) c.target :=
        (Real.contDiff_exp.comp_contDiffOn (h2 c hc)).congr fun z _ => by
          simp only [wt, Function.comp_apply, weight_eq]
      exact ofRealCLM.contDiff.comp_contDiffOn h3
    obtain ⟨s', h2⟩ := hrange a (isForm_cmul h1 (dbarAt_isForm N a s.2))
    refine ⟨s', Lp.ext ?_⟩
    filter_upwards [dvec_coe N (phys M) a s, dvec_coe N (phys M) a s',
      hE (dvec N (phys M) a s)] with y h3 h4 h5
    rw [h4, h5, h3, h2]
    simp only [LineData.flatForm]
    ring
  -- the projections in the weighted norms
  have hBW {σ : ℝ} (hσ : |σ| * (64 * (1 + (8 + A) * A)) ≤ 1) (a : closedForms R.X) (x : R.X)
      {E : N.Space →L[ℂ] N.Space} (hE : IsMult (fun y => (wt M.dist σ x y : ℂ)) E) (f : N.Space) :
      ‖E (B a f)‖ ≤ 4 * ‖E f‖ := by
    obtain ⟨E', hE'⟩ := exists_wt M.dist N.ν (-σ) x
    have hσ' : |-σ| * (64 * (1 + (8 + A) * A)) ≤ 1 := by rwa [abs_neg]
    have h1 := weighted_proj (vec N) (κ := dvec N (phys M) a) (P := fun t => N.IsTwisted a t.1)
      (B := B a) (E := E) (E' := E') (C := 4) (c := 1 / 4) (by norm_num) (by norm_num) (hBsymm a)
      (wt_symm hE) (wt_symm hE') (wt_inv hE hE') (hBK a) (hW hσ' a x hE') (fun t ht => ?_) f
    · refine h1.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
    set ψ := M.geom.family.weight (2 * σ) M.L x with hψ
    have hψs : SmoothFun ψ := M.geom.family.weight_smooth (2 * σ) M.L x
    have hψe : SmoothFun fun y => Real.exp (ψ y) :=
      fun c hc => Real.contDiff_exp.comp_contDiffOn (hψs c hc)
    have hψw (y : R.X) : Real.exp (ψ y) = wt M.dist σ x y ^ 2 := by rw [wt_sq, hψ, weight_eq]
    let s : Sec N := ⟨HolLine.fmul (fun y => Real.exp (ψ y)) t.1, t.2.fmul hψe⟩
    refine ⟨s, Lp.ext ?_, ?_⟩
    · filter_upwards [vec_coe N s, hE (E (vec N t)), hE (vec N t), vec_coe N t] with y h2 h3 h4 h5
      rw [h2, h3, h4, h5]
      simp only [LineData.flat, s, HolLine.fmul, hψw]
      push_cast
      ring
    · have h2 : ‖E' (dvec N (phys M) a s)‖ ^ 2 ≤ (1 / 4 * ‖E (vec N t)‖) ^ 2 := by
        rw [mul_pow, wt_norm_sq hE', wt_norm_sq hE, wnorm, wnorm, ← integral_const_mul]
        have hi (f : N.Space) (E₁ : N.Space →L[ℂ] N.Space) (σ₁ : ℝ)
            (h : IsMult (fun y => (wt M.dist σ₁ x y : ℂ)) E₁) :
            Integrable (fun y => ‖f y‖ ^ 2 * Real.exp (2 * σ₁ * √(1 + M.dist.r x y ^ 2))) N.ν := by
          have h3 : Integrable (fun y => ‖(E₁ f) y‖ ^ 2) N.ν :=
            (Lp.memLp (E₁ f)).integrable_norm_pow (by simp)
          refine h3.congr ?_
          filter_upwards [h f] with y hy
          rw [hy, norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs, wt_sq]
          ring
        refine integral_mono_ae (hi _ E' _ hE') ((hi _ E _ hE).const_mul _) ?_
        filter_upwards [dvec_coe N (phys M) a s, vec_coe N t] with y h3 h4
        rw [h3, h4]
        have h5 := norm_form_exp N hψs (grad_small hσ x) ht y
        have h6 : Real.exp (ψ y) = Real.exp (2 * σ * √(1 + M.dist.r x y ^ 2)) := by
          rw [hψ, weight_eq]
        have h7 : Real.exp (ψ y) * Real.exp (2 * -σ * √(1 + M.dist.r x y ^ 2)) = 1 := by
          rw [h6, ← Real.exp_add, ← Real.exp_zero]; congr 1; ring
        calc _ ≤ 1 / 16 * (Real.exp (ψ y) ^ 2 * ‖N.flat t.1 y‖ ^ 2) *
              Real.exp (2 * -σ * √(1 + M.dist.r x y ^ 2)) :=
              mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
          _ = 1 / 16 * (‖N.flat t.1 y‖ ^ 2 * Real.exp (ψ y)) *
              (Real.exp (ψ y) * Real.exp (2 * -σ * √(1 + M.dist.r x y ^ 2))) := by ring
          _ = _ := by rw [h7, h6]; norm_num
      exact le_of_sq_le_sq h2 (by positivity)
  -- both statements on the weights
  have htame {Q : N.Space →L[ℂ] N.Space} {ε' : ℝ} (hε0 : 0 < ε')
      (hε : ε' ≤ 1 / (64 * (1 + (8 + A) * A))) (hQ : ‖Q‖ ≤ 4)
      (h : ∀ {σ : ℝ}, |σ| * (64 * (1 + (8 + A) * A)) ≤ 1 → ∀ (x : R.X) {E : N.Space →L[ℂ] N.Space},
        IsMult (fun y => (wt M.dist σ x y : ℂ)) E → ∀ f, ‖E (Q f)‖ ≤ 4 * ‖E f‖) :
      Tame M.dist ε' 4 Q := by
    have h1 {σ : ℝ} (hσ : |σ| ≤ ε') (x : R.X) (f : N.Space) :
        wnorm M.dist N.ν σ x (Q f) ≤ 4 ^ 2 * wnorm M.dist N.ν σ x f := by
      obtain ⟨E, hE⟩ := exists_wt M.dist N.ν σ x
      rw [← wt_norm_sq hE, ← wt_norm_sq hE, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h (hrate hσ hε) x hE f) 2
    exact ⟨by norm_num, hQ, fun x f => ⟨h1 (abs_of_pos hε0).le x f,
      h1 (by rw [abs_neg, abs_of_pos hε0]) x f⟩⟩
  refine ⟨B, S, fun a => ⟨isStarProjection_starProjection, fun f => ?_⟩, fun a ε' h1 h2 => ⟨?_, ?_⟩,
    hS2, fun a a' β hβ => hS4 a a' β fun s => dvec_sub a a' hβ s⟩
  · exact ((N.U a).starProjection_eq_self_iff).symm
  · refine htame h1 h2 ?_ fun hσ x E hE f => hBW hσ a x hE f
    exact ((N.U a).starProjection_norm_le).trans (by norm_num)
  · refine htame h1 h2 ?_ fun hσ x E hE f => hSW hσ a x hE f
    exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (hS1 a)

/-- For finitely many directions of the flux the operators form a smooth family with the calculus of
`KernelFamily`. -/
theorem kernelFamily_of_solve {M : MagLine R A} {B S : closedForms R.X → M.Space →L[ℂ] M.Space} {C : ℝ}
    (hB : ∀ a, IsStarProjection (B a)) (hS : ∀ a, ‖S a‖ ≤ C) (h0 : ∀ a, B a ∘L S a = 0)
    (h : ∀ a a' (β : M.Space →L[ℂ] M.Space), IsMult (M.formFun (a - a')) β →
      B a ∘L B a' = B a' + S a ∘L β ∘L B a' ∧ S a' = B a ∘L S a' + S a ∘L (1 - β ∘L S a'))
    (a : closedForms R.X) {n : ℕ} (b : Fin n → closedForms R.X) :
    ∃ β : (Fin n → ℝ) →L[ℝ] M.Space →L[ℂ] M.Space, (∀ t, IsMult (M.formFun (∑ i, t i • b i)) (β t)) ∧
      KernelFamily (fun t => B (a + ∑ i, t i • b i)) (fun t => S (a + ∑ i, t i • b i)) β C := by
  have h1 (i : Fin n) : ∃ Q : M.Space →L[ℂ] M.Space, IsMult (M.formFun (b i)) Q := by
    obtain ⟨K, -, hK⟩ := formFun_le R A (b i)
    exact exists_isMult (M.formFun_meas (b i)) (hK M)
  choose Q hQ using h1
  let β : (Fin n → ℝ) →L[ℝ] M.Space →L[ℂ] M.Space :=
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight (Q i)
  have hβ (t : Fin n → ℝ) : β t = ∑ i, t i • Q i := by
    simp [β]
  have hm (t : Fin n → ℝ) : IsMult (M.formFun (∑ i, t i • b i)) (β t) := by
    intro f
    rw [hβ]
    have e1 : (∑ i, t i • Q i) f = ∑ i, (t i : ℂ) • Q i f := by
      rw [_root_.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [_root_.smul_apply]
      exact (Complex.coe_smul (t i) (Q i f)).symm
    rw [e1]
    have e2 : ∀ᵐ x ∂M.ν, ∀ i, (Q i f) x = M.formFun (b i) x * f x := ae_all_iff.2 fun i => hQ i f
    have e3 : ∀ᵐ x ∂M.ν, ∀ i, ((t i : ℂ) • Q i f : M.Space) x = (t i : ℂ) • (Q i f) x :=
      ae_all_iff.2 fun i => Lp.coeFn_smul _ _
    filter_upwards [e2, e3, lp_sum_coe fun i => (t i : ℂ) • Q i f] with x h2 h3 h4
    rw [h4, formFun_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h3 i, h2 i, smul_eq_mul, mul_assoc]
  have hd (t t' : Fin n → ℝ) : a + ∑ i, t i • b i - (a + ∑ i, t' i • b i) =
      ∑ i, (t - t') i • b i := by
    have e1 (i : Fin n) : (t - t') i • b i = t i • b i - t' i • b i := by
      rw [Pi.sub_apply]; exact sub_smul (t i) (t' i) (b i)
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_sub_distrib, add_sub_add_left_eq_sub]
  refine ⟨β, hm, ⟨fun t => hB _, fun t => hS _, fun t => h0 _, fun t t' => ?_, fun t t' => ?_⟩⟩
  · exact (h _ _ _ (by rw [hd]; exact hm (t - t'))).1
  · exact (h _ _ _ (by rw [hd]; exact hm (t - t'))).2

end MagLine

end LaughlinBerry
