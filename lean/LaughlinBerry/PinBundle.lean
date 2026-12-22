-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.PointCurv
public import LaughlinBerry.RangeProj
public import LaughlinBerry.SectorLift
public import LaughlinBerry.Ranks
public import LaughlinSurface.Geometry
public import LaughlinBerry.Fock
public import LaughlinDefs
public import LaughlinBerry.Gauge

@[expose] public section

/-!
# The ground spaces with moving pins as images of ground spaces with fixed pins

Multiplication by the functions of `PointFamily` moves the pins from a fixed point `o` to their places and
changes the flux. So the bundle of ground spaces over the fluxes and the pins is, locally, the image of the
bundle `V` of Laughlin states of one fixed line over its fluxes.

The fixed line is `𝓛(-k·o)` with the measure of `𝓛`. The multiplication by the product of the functions of the
pins is bounded there, since the density of `𝓛(-k·o)` cancels the poles, and `S` is its second quantization.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

namespace PinBundleAux

/-! ### Smooth maps into closed subspaces -/

section isometry

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If the composition with an isometry is differentiable, so is the map. -/
theorem hasFDerivAt_of_isometry {K E : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (j : K →ₗᵢ[ℝ] E) {g : V → K} {x : V} {D : V →L[ℝ] E}
    (h : HasFDerivAt (fun y => j (g y)) D x) :
    ∃ D' : V →L[ℝ] K, HasFDerivAt g D' x ∧ j.toContinuousLinearMap.comp D' = D := by
  have hcl : IsClosed (Set.range j) := j.isometry.isClosedEmbedding.isClosed_range
  have hD : ∀ v, D v ∈ LinearMap.range j.toLinearMap := by
    intro v
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h2 : HasDerivAt (fun t : ℝ => j (g (x + t • v))) (D v) 0 := by
      have h' : HasFDerivAt (fun y => j (g y)) D (x + (0 : ℝ) • v) := by simpa using h
      exact h'.comp_hasDerivAt (0 : ℝ) h1
    have h3 := hasDerivAt_iff_tendsto_slope.1 h2
    refine hcl.mem_of_tendsto h3 (Filter.Eventually.of_forall fun t => ?_)
    exact ⟨(t - 0)⁻¹ • (g (x + t • v) - g (x + (0 : ℝ) • v)), by
      rw [map_smul, map_sub]; rfl⟩
  let D' : V →L[ℝ] K := (j.equivRange.symm.toContinuousLinearEquiv : _ →L[ℝ] K).comp
    (D.codRestrict (LinearMap.range j.toLinearMap) hD)
  have hD' : ∀ v, j (D' v) = D v := fun v => by
    have h1 : j.equivRange (j.equivRange.symm ⟨D v, hD v⟩) = ⟨D v, hD v⟩ := j.equivRange.apply_symm_apply _
    exact congrArg Subtype.val h1
  refine ⟨D', ?_, ContinuousLinearMap.ext hD'⟩
  rw [hasFDerivAt_iff_isLittleO] at h ⊢
  refine Asymptotics.IsLittleO.of_norm_left (h.norm_left.congr_left fun y => ?_)
  rw [← hD', ← map_sub, ← map_sub, j.norm_map]

theorem contDiffOn_nat_of_isometry (n : ℕ) : ∀ {K E : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [CompleteSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] (j : K →ₗᵢ[ℝ] E) {s : Set V} (_ : IsOpen s)
    {g : V → K}, ContDiffOn ℝ n (fun x => j (g x)) s → ContDiffOn ℝ n g s := by
  induction n with
  | zero =>
    intro K E _ _ _ _ _ j s _ g h
    rw [Nat.cast_zero, contDiffOn_zero] at h ⊢
    exact j.isometry.isUniformInducing.isInducing.continuousOn_iff.2 h
  | succ n ih =>
    intro K E _ _ _ _ _ j s hs g h
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs] at h ⊢
    have h1 : ∀ x ∈ s, HasFDerivAt g (fderiv ℝ g x) x ∧
        j.toContinuousLinearMap.comp (fderiv ℝ g x) = fderiv ℝ (fun y => j (g y)) x := fun x hx => by
      obtain ⟨D', h2, h3⟩ := hasFDerivAt_of_isometry j
        ((h.1 x hx).differentiableAt (hs.mem_nhds hx)).hasFDerivAt
      rw [h2.fderiv]
      exact ⟨h2, h3⟩
    refine ⟨fun x hx => (h1 x hx).1.differentiableAt.differentiableWithinAt, fun hn => by simp at hn, ?_⟩
    refine ih (LinearIsometry.postcomp (E := V) j) hs (h.2.2.congr fun x hx => ?_)
    exact (h1 x hx).2

/-- **A smooth map with values in a complete subspace is smooth as a map into the subspace.** -/
theorem contDiffOn_of_isometry {K E : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [CompleteSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] (j : K →ₗᵢ[ℝ] E) {s : Set V} (hs : IsOpen s)
    {g : V → K} (h : ContDiffOn ℝ ∞ (fun x => j (g x)) s) : ContDiffOn ℝ ∞ g s :=
  contDiffOn_infty.2 fun n => contDiffOn_nat_of_isometry n j hs (contDiffOn_infty.1 h n)

end isometry

/-! ### Multiplication operators -/

section mult

variable {X : Type} [MeasurableSpace X]

variable (X) in
/-- The bounded measurable functions. -/
def Meas : Submodule ℂ (Bdd X) where
  carrier := {g | Measurable (g : X → ℂ)}
  zero_mem' := by
    change Measurable (((0 : Bdd X)) : X → ℂ)
    rw [lp.coeFn_zero]
    exact measurable_const
  add_mem' := by
    intro g h hg hh
    change Measurable ((g + h : Bdd X) : X → ℂ)
    rw [lp.coeFn_add]
    exact Measurable.add hg hh
  smul_mem' := by
    intro c g hg
    change Measurable ((c • g : Bdd X) : X → ℂ)
    rw [lp.coeFn_smul]
    exact Measurable.const_smul hg c

omit [MeasurableSpace X] in
theorem norm_apply_le (g : Bdd X) (y : X) : ‖g y‖ ≤ ‖g‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero g y

omit [MeasurableSpace X] in
/-- The value at a point. -/
def ev (y : X) : Bdd X →L[ℂ] ℂ :=
  LinearMap.mkContinuous { toFun := fun g => g y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
    fun g => by rw [one_mul]; exact norm_apply_le g y

omit [MeasurableSpace X] in
theorem ev_apply (y : X) (g : Bdd X) : ev y g = g y := rfl

theorem isClosed_meas : IsClosed (Meas X : Set (Bdd X)) := by
  refine isClosed_of_closure_subset fun g hg => ?_
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.1 hg
  refine measurable_of_tendsto_metrizable (f := fun n => (u n : X → ℂ)) (fun n => hu n) ?_
  exact tendsto_pi_nhds.2 fun y => ((ev y).continuous.tendsto g).comp hl

instance : CompleteSpace (Meas X) := isClosed_meas.completeSpace_coe

variable (ν : Measure X)

theorem exists_mulL : ∃ T : Meas X →L[ℂ] (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν), ∀ g : Meas X,
    ∀ f, T g f =ᵐ[ν] fun x => (g : Bdd X) x * f x := by
  have h1 : ∀ g : Meas X, ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, IsMult (fun x => (g : Bdd X) x) T := fun g =>
    exists_isMult g.2 (norm_apply_le (g : Bdd X))
  choose T hT using h1
  have huniq : ∀ {m : X → ℂ} {A B : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}, IsMult m A → IsMult m B → A = B :=
    fun hA hB => ContinuousLinearMap.ext fun f => Lp.ext ((hA f).trans (hB f).symm)
  let T' : Meas X →ₗ[ℂ] (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :=
    { toFun := T
      map_add' := fun g h => huniq (hT (g + h)) fun f => by
        filter_upwards [hT g f, hT h f, Lp.coeFn_add (T g f) (T h f)] with x h1 h2 h3
        rw [add_apply, h3, Pi.add_apply, h1, h2, ← add_mul]
        rfl
      map_smul' := fun c g => huniq (hT (c • g)) fun f => by
        filter_upwards [hT g f, Lp.coeFn_smul c (T g f)] with x h1 h2
        rw [RingHom.id_apply, smul_apply, h2, Pi.smul_apply, h1, smul_eq_mul, ← mul_assoc]
        rfl }
  refine ⟨T'.mkContinuous 1 fun g => ?_, fun g f => hT g f⟩
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hT g f] with x hx
  change ‖T g f x‖ ≤ _
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_apply_le (g : Bdd X) x) (norm_nonneg _)

open Classical in
/-- The multiplication by a bounded function in `L²`, if the function is measurable. -/
def mulOp (g : Bdd X) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  if h : g ∈ Meas X then (exists_mulL ν).choose ⟨g, h⟩ else 0

theorem mulOp_isMult {g : Bdd X} (h : g ∈ Meas X) : IsMult (fun x => g x) (mulOp ν g) := by
  intro f
  rw [mulOp, dite_eq_left h]
  exact (exists_mulL ν).choose_spec ⟨g, h⟩ f

/-- The multiplication operators depend smoothly on the function. -/
theorem contDiffOn_mulOp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set V} (hs : IsOpen s)
    {g : V → Bdd X} (hg : ContDiffOn ℝ ∞ g s) (hm : ∀ x ∈ s, g x ∈ Meas X) :
    ContDiffOn ℝ ∞ (fun x => mulOp ν (g x)) s := by
  classical
  let g' : V → Meas X := fun x => if h : g x ∈ Meas X then ⟨g x, h⟩ else 0
  have h1 : ContDiffOn ℝ ∞ g' s := by
    refine contDiffOn_of_isometry
      (⟨(Meas X).subtype.restrictScalars ℝ, fun _ => rfl⟩ : Meas X →ₗᵢ[ℝ] Bdd X) hs (hg.congr fun x hx => ?_)
    change ((g' x : Meas X) : Bdd X) = g x
    simp only [g', dite_eq_left (hm x hx)]
  have h2 : ContDiff ℝ ∞ (exists_mulL (X := X) ν).choose :=
    (exists_mulL (X := X) ν).choose.contDiff.restrict_scalars ℝ
  refine (h2.comp_contDiffOn h1).congr fun x hx => ?_
  simp only [mulOp, g', dite_eq_left (hm x hx), Function.comp_apply]

end mult

/-! ### Moving a zero of a section -/

section move

open Ranks

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {a b β : closedForms X}
  {χ : OpenPartialHomeomorph X ℂ} {f g : ℂ → ℂ} {z : ℂ}

/-- Products of solutions of the twisted equations. -/
theorem twAt_mul (hf : TwAt a χ f z) (hg : TwAt b χ g z) : TwAt (a + b) χ (fun ζ => f ζ * g ζ) z := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  have h : (a + b).1 χ z = a.1 χ z + b.1 χ z := rfl
  rw [dbarC_mul (hf.1.differentiableAt (by simp)) (hg.1.differentiableAt (by simp)), hf.2, hg.2, h]
  ring

/-- An analytic function that vanishes to the order `n` is divisible by the power of the coordinate. -/
theorem exists_div {K : ℂ → ℂ} {z₀ : ℂ} (n : ℕ) (hK : AnalyticAt ℂ K z₀)
    (hO : K =O[𝓝 z₀] fun z => (z - z₀) ^ n) :
    ∃ K₁ : ℂ → ℂ, AnalyticAt ℂ K₁ z₀ ∧ ∀ᶠ z in 𝓝 z₀, K z = (z - z₀) ^ n * K₁ z := by
  induction n generalizing K with
  | zero => exact ⟨K, hK, Filter.Eventually.of_forall fun z => by rw [pow_zero, one_mul]⟩
  | succ n ih =>
    have h0 : K z₀ = 0 := hO.eq_zero_imp.self_of_nhds (by simp)
    have h1 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt K z₀ := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hK]
      intro i hi
      interval_cases i
      rw [iteratedDeriv_zero, h0]
    obtain ⟨K₂, hK₂, he⟩ := (natCast_le_analyticOrderAt hK).1 h1
    have h2 : K₂ =O[𝓝 z₀] fun z => (z - z₀) ^ n := by
      have : (𝓝[≠] z₀).NeBot := inferInstance
      refine isBigO_div (X := ℂ) (m := fun z => z - z₀) (by fun_prop) hK₂.continuousAt
        (Filter.Eventually.of_forall fun z hz => sub_ne_zero.2 hz) (hO.congr' ?_ Filter.EventuallyEq.rfl)
      filter_upwards [he] with z hz
      rw [hz, pow_one, smul_eq_mul]
    obtain ⟨K₁, hK₁, he₁⟩ := ih hK₂ h2
    refine ⟨K₁, hK₁, ?_⟩
    filter_upwards [he, he₁] with z hz hz₁
    rw [hz, hz₁, pow_one, smul_eq_mul, pow_succ']
    ring

variable {o x : X} {m : X → ℂ}

/-- The smooth factor of a function with one zero and one pole solves the same equation, also at the zero
and at the pole. -/
theorem factor_twAt [T1Space X] (hm : IsDivFun o x β m) (hχ : HolChart χ) {p : X} (hp : p ∈ χ.source) {e : ℤ}
    {v : ℂ → ℂ} (hv : ContDiffAt ℝ ∞ v (χ p))
    (he : ∀ᶠ z in 𝓝[≠] (χ p), m (χ.symm z) = (z - χ p) ^ e * v z) : TwAt β χ v (χ p) := by
  refine ⟨hv, ?_⟩
  have h0 : ∀ᶠ z in 𝓝[≠] (χ p), dbarC v z = 2 * Real.pi * I * β.1 χ z * v z := by
    have h1 : ∀ᶠ z in 𝓝[≠] (χ p), ∀ᶠ ζ in 𝓝 z, m (χ.symm ζ) = (ζ - χ p) ^ e * v ζ := by
      filter_upwards [eventually_eventually_nhdsWithin.2 he, self_mem_nhdsWithin] with z hz hne
      rwa [isOpen_compl_singleton.nhdsWithin_eq hne] at hz
    filter_upwards [h1, DivFun.eventually_ne χ hp o, self_mem_nhdsWithin] with z hz ho hne
    have hzne : z - χ p ≠ 0 := sub_ne_zero.2 hne
    have h2 := hm.1 χ hχ _ (χ.map_target ho.1) ho.2
    rw [χ.right_inv ho.1] at h2
    have h3 : TwAt β χ (fun ζ => m (χ.symm ζ)) z := h2
    have h4 : AnalyticAt ℂ (fun ζ : ℂ => (ζ - χ p) ^ (-e)) z :=
      AnalyticAt.zpow (by fun_prop) hzne
    have h5 := h3.hol_mul h4
    have h6 : v =ᶠ[𝓝 z] fun ζ => (ζ - χ p) ^ (-e) * m (χ.symm ζ) := by
      have h7 : ∀ᶠ ζ in 𝓝 z, ζ ≠ χ p := isOpen_ne.mem_nhds hne
      filter_upwards [hz, h7] with ζ hζ hζ'
      rw [hζ, ← mul_assoc, ← zpow_add₀ (sub_ne_zero.2 hζ'), neg_add_cancel, zpow_zero, one_mul]
    exact (h5.congr h6).2
  have h1 : ContinuousAt (dbarC v) (χ p) := by
    have h2 : ContinuousAt (fderiv ℝ v) (χ p) := (hv.fderiv_right (m := 0) (by simp)).continuousAt
    exact ContinuousAt.mul continuousAt_const ((h2.clm_apply continuousAt_const).add
      (continuousAt_const.mul (h2.clm_apply continuousAt_const)))
  have h2 : ContinuousAt (fun z => 2 * Real.pi * I * β.1 χ z * v z) (χ p) :=
    (continuousAt_const.mul ((β.2.1 χ hχ).continuousOn.continuousAt
      (χ.open_target.mem_nhds (χ.map_source hp)))).mul hv.continuousAt
  exact tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (χ p)) (h1.tendsto.mono_left nhdsWithin_le_nhds)
    (h2.tendsto.mono_left nhdsWithin_le_nhds) h0

open Classical in
/-- **The move of a zero, in a chart.** -/
theorem local_move [T1Space X] [IsManifold 𝓘(ℂ) ω X] (hm : IsDivFun o x β m) (hχ : HolChart χ) {p : X}
    (hp : p ∈ χ.source) (hf : ∀ᶠ z in 𝓝 (χ p), TwAt b χ f z) {n : ℕ}
    (hO : f =O[𝓝 (χ p)] fun z => (z - χ p) ^ (n + if p = o then 1 else 0)) :
    ∃ h : ℂ → ℂ, TwAt (b + β) χ h (χ p) ∧
      (h =O[𝓝 (χ p)] fun z => (z - χ p) ^ (n + if p = x then 1 else 0)) ∧
      ∀ᶠ z in 𝓝[≠] (χ p), h z = m (χ.symm z) * f z := by
  obtain ⟨G, hG0, hGc, hG1, hG2⟩ := exists_gauge b hχ (χ.map_source hp)
  obtain ⟨v, v1, -, v3⟩ := hm.2 χ hχ p hp
  have hGO : (fun z => (G z)⁻¹) =O[𝓝 (χ p)] fun _ => (1 : ℂ) :=
    (hGc.continuousAt.inv₀ (hG0 _)).tendsto.isBigO_one ℂ
  have hK := hG2 f hf
  obtain ⟨K, hKa, hKe⟩ := exists_div _ hK ((hGO.mul hO).congr_right fun z => one_mul _)
  set n' := n + if p = x then 1 else 0 with hn'
  have h1 : AnalyticAt ℂ (fun z => (z - χ p) ^ n' * K z) (χ p) := by
    exact AnalyticAt.mul (by fun_prop) hKa
  have h2 := (hG1 _ h1).self_of_nhds
  refine ⟨fun z => G z * ((z - χ p) ^ n' * K z) * v z, twAt_mul h2 (factor_twAt hm hχ hp v1 v3), ?_, ?_⟩
  · have h3 : (fun z => G z * K z * v z) =O[𝓝 (χ p)] fun _ => (1 : ℂ) :=
      ((hGc.continuousAt.mul hKa.continuousAt).mul v1.continuousAt).tendsto.isBigO_one ℂ
    refine (h3.mul (Asymptotics.isBigO_refl (fun z => (z - χ p) ^ n') _)).congr (fun z => ?_)
      fun z => one_mul _
    ring
  · filter_upwards [v3, nhdsWithin_le_nhds hKe, self_mem_nhdsWithin] with z h3 h4 hne
    have hz : z - χ p ≠ 0 := sub_ne_zero.2 hne
    have h5 : f z = G z * ((z - χ p) ^ (n + if p = o then 1 else 0) * K z) := by
      rw [← h4, mul_inv_cancel_left₀ (hG0 z)]
    have h6 : (z - χ p) ^ n' = (z - χ p) ^ ((if p = x then 1 else 0 : ℤ) - (if p = o then 1 else 0)) *
        (z - χ p) ^ (n + if p = o then 1 else 0) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hz, hn']
      congr 1
      push_cast
      ring
    rw [h3, h5, h6]
    ring

variable [MeasurableSpace X] (M : LineData X)

/-- The order of vanishing in the coordinate of a trivialization. -/
theorem vanishTo_coord [IsManifold 𝓘(ℂ) ω X] {s : M.E.ι → X → ℂ} (hs : M.E.IsSection s) {i : M.E.ι} {p : X}
    (hp : p ∈ (M.E.chart i).source) (n : ℕ) : M.VanishTo s p n ↔
      (fun z => s i ((M.E.chart i).symm z)) =O[𝓝 (M.E.chart i p)] fun z => (z - M.E.chart i p) ^ n := by
  set χ := M.E.chart i with hχ
  have hzt : χ p ∈ χ.target := χ.map_source hp
  rw [Twist.vanishTo_iff M hs hp]
  constructor
  · intro h
    have hcont : Filter.Tendsto χ.symm (𝓝 (χ p)) (𝓝 p) := by
      have h1 := χ.symm.continuousAt (x := χ p) hzt
      rwa [ContinuousAt, χ.left_inv hp] at h1
    refine (h.comp_tendsto hcont).congr' (Filter.Eventually.of_forall fun z => rfl) ?_
    filter_upwards [χ.open_target.mem_nhds hzt] with z hz
    simp only [Function.comp_apply, ← hχ, χ.right_inv hz]
  · intro h
    refine (h.comp_tendsto (χ.continuousAt hp).tendsto).congr' ?_ (Filter.Eventually.of_forall fun z => rfl)
    filter_upwards [χ.open_source.mem_nhds hp] with y hy
    simp only [Function.comp_apply, χ.left_inv hy]

/-- **The move of a zero of a section** from `o` to `x`, by the multiplication by `m`. -/
theorem exists_move [T2Space X] [IsManifold 𝓘(ℂ) ω X] (hm : IsDivFun o x β m) {t : M.E.ι → X → ℂ}
    (ht : M.IsTwisted b t) {E : X →₀ ℕ} (hv : ∀ q, M.VanishTo t q ((E + Finsupp.single o 1 : X →₀ ℕ) q)) :
    ∃ t', M.IsTwisted (b + β) t' ∧ (∀ q, M.VanishTo t' q ((E + Finsupp.single x 1 : X →₀ ℕ) q)) ∧
      ∀ i y, y ≠ o → t' i y = m y * t i y := by
  classical
  have hsingle : ∀ (y p : X), (E + Finsupp.single y 1 : X →₀ ℕ) p = E p + if p = y then 1 else 0 := fun y p => by
    rw [Finsupp.add_apply, Finsupp.single_apply]
    simp only [eq_comm]
  have hloc : ∀ i p, p ∈ (M.E.chart i).source → ∃ h : ℂ → ℂ,
      TwAt (b + β) (M.E.chart i) h (M.E.chart i p) ∧
      (h =O[𝓝 (M.E.chart i p)] fun z => (z - M.E.chart i p) ^ ((E + Finsupp.single x 1 : X →₀ ℕ) p)) ∧
      ∀ᶠ z in 𝓝[≠] (M.E.chart i p), h z = m ((M.E.chart i).symm z) * t i ((M.E.chart i).symm z) := by
    intro i p hp
    have h1 := (vanishTo_coord M ht.1 hp _).1 (hv p)
    rw [hsingle] at h1 ⊢
    exact local_move hm (M.E.chart_hol i) hp (twisted_ev ht hp) h1
  choose! h h1 h2 h3 using hloc
  -- the value off the pole
  have hval : ∀ i p, p ∈ (M.E.chart i).source → p ≠ o → h i p (M.E.chart i p) = m p * t i p := by
    intro i p hp hpo
    have e1 : ContinuousAt (fun z => m ((M.E.chart i).symm z)) (M.E.chart i p) :=
      (hm.1 _ (M.E.chart_hol i) p hp hpo).1.continuousAt
    have e2 : ContinuousAt (fun z => t i ((M.E.chart i).symm z)) (M.E.chart i p) :=
      (ht.1.contDiffAt i hp).continuousAt
    have e3 : Filter.Tendsto (fun z => m ((M.E.chart i).symm z) * t i ((M.E.chart i).symm z)) _ (𝓝 (m
      ((M.E.chart i).symm (M.E.chart i p)) * t i ((M.E.chart i).symm (M.E.chart i p)))) := (e1.mul e2).tendsto
    rw [(M.E.chart i).left_inv hp] at e3
    exact tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (M.E.chart i p))
      ((h1 i p hp).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (e3.mono_left nhdsWithin_le_nhds) (h3 i p hp)
  let t' : M.E.ι → X → ℂ := fun i y => if y ∈ (M.E.chart i).source then h i y (M.E.chart i y) else 0
  have ht'in : ∀ i y, y ∈ (M.E.chart i).source → t' i y = h i y (M.E.chart i y) := fun i y hy => by
    simp only [t', ite_eq_left hy]
  have ht'o : ∀ i y, y ≠ o → t' i y = m y * t i y := by
    intro i y hy
    by_cases hyi : y ∈ (M.E.chart i).source
    · rw [ht'in i y hyi, hval i y hyi hy]
    · simp only [t', ite_eq_right hyi]
      rw [ht.1.zero i y hyi, mul_zero]
  have hev : ∀ i p, p ∈ (M.E.chart i).source →
      (fun z => t' i ((M.E.chart i).symm z)) =ᶠ[𝓝 (M.E.chart i p)] h i p := by
    intro i p hp
    have e1 : ∀ᶠ z in 𝓝[≠] (M.E.chart i p), t' i ((M.E.chart i).symm z) = h i p z := by
      filter_upwards [h3 i p hp, DivFun.eventually_ne (M.E.chart i) hp o] with z hz hzo
      rw [hz, ht'o i _ hzo.2]
    rw [eventually_nhdsWithin_iff] at e1
    filter_upwards [e1] with z hz
    by_cases hzp : z = M.E.chart i p
    · rw [hzp, (M.E.chart i).left_inv hp, ht'in i p hp]
    · exact hz hzp
  have hcont : ∀ i p, p ∈ (M.E.chart i).source → ContinuousAt (t' i) p := by
    intro i p hp
    refine Twist.continuousAt_of_chart hp ?_
    exact ((h1 i p hp).1.congr_of_eventuallyEq (hev i p hp)).continuousAt
  have htw : M.IsTwisted (b + β) t' := by
    refine isTwisted_of (fun i p hp => (h1 i p hp).congr (hev i p hp)) (fun i j p hp => ?_)
      fun i y hy => by simp only [t', ite_eq_right hy]
    by_cases hpo : p = o
    · subst hpo
      have : (𝓝[≠] p).NeBot := neBot_punctured hp.1
      have e1 : ContinuousAt (M.E.g i j) p := Twist.g_continuousAt M.E hp.1 hp.2
      refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] p)
        ((hcont i p hp.1).tendsto.mono_left nhdsWithin_le_nhds)
        ((e1.mul (hcont j p hp.2)).tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (((M.E.chart i).open_source.inter (M.E.chart j).open_source).mem_nhds hp)] with y hy hy'
      rw [Pi.mul_apply, ht'o i y hy, ht'o j y hy, ht.1.change i j y hy']
      ring
    · rw [ht'o i p hpo, ht'o j p hpo, ht.1.change i j p hp]
      ring
  refine ⟨t', htw, fun q => ?_, ht'o⟩
  have hq := M.E.idx_mem q
  rw [vanishTo_coord M htw.1 hq]
  exact (h2 _ q hq).congr' (hev _ q hq).symm Filter.EventuallyEq.rfl

/-- **The move of several zeros.** -/
theorem exists_moves [T2Space X] [IsManifold 𝓘(ℂ) ω X] (k : ℕ) : ∀ {x : Fin k → X} {β : Fin k → closedForms X}
    {m : Fin k → X → ℂ} (_ : ∀ j, IsDivFun o (x j) (β j) (m j)) {b : closedForms X} {t : M.E.ι → X → ℂ}
    (_ : M.IsTwisted b t) {E : X →₀ ℕ} (_ : ∀ q, M.VanishTo t q ((E + Finsupp.single o k : X →₀ ℕ) q)),
    ∃ t', M.IsTwisted (b + ∑ j, β j) t' ∧ (∀ q, M.VanishTo t' q ((E + divisor x) q)) ∧
      ∀ i y, y ≠ o → t' i y = (∏ j, m j y) * t i y := by
  induction k with
  | zero =>
    intro x β m _ b t ht E hv
    refine ⟨t, by simpa using ht, fun q => ?_, fun i y _ => by simp⟩
    have h1 := hv q
    rw [Finsupp.single_zero] at h1
    simpa [divisor] using h1
  | succ k ih =>
    intro x β m hm b t ht E hv
    have h1 : E + Finsupp.single o (k + 1) = (E + Finsupp.single o 1) + Finsupp.single o k := by
      rw [add_assoc, ← Finsupp.single_add, add_comm 1 k]
    rw [h1] at hv
    obtain ⟨t₁, h2, h3, h4⟩ := ih (x := fun j => x (Fin.castSucc j)) (β := fun j => β (Fin.castSucc j))
      (m := fun j => m (Fin.castSucc j)) (fun j => hm (Fin.castSucc j)) ht hv
    have h5 : E + Finsupp.single o 1 + divisor (fun j => x (Fin.castSucc j)) =
        (E + divisor fun j => x (Fin.castSucc j)) + Finsupp.single o 1 := by abel
    rw [h5] at h3
    obtain ⟨t₂, h6, h7, h8⟩ := exists_move M (hm (Fin.last k)) h2 h3
    refine ⟨t₂, ?_, fun q => ?_, fun i y hy => ?_⟩
    · rwa [Fin.sum_univ_castSucc, ← add_assoc]
    · have h9 : divisor x = divisor (fun j => x (Fin.castSucc j)) + Finsupp.single (x (Fin.last k)) 1 := by
        rw [divisor, Fin.sum_univ_castSucc, divisor]
      rw [h9, ← add_assoc]
      exact h7 q
    · rw [h8 i y hy, h4 i y hy, Fin.prod_univ_castSucc]
      ring

end move

/-! ### The line `𝓛(-k·o)` with a bound of its density -/

section reduced

open Ranks LaughlinSurface.PointLine

/-- A function on a compact space that is locally bounded by the multiples of `h`, is so globally. -/
theorem exists_bound_of_local {X : Type} [TopologicalSpace X] [CompactSpace X] {f h : X → ℝ}
    (h0 : ∀ y, 0 ≤ h y) (H : ∀ p, ∃ C : ℝ, ∀ᶠ y in 𝓝 p, f y ≤ C * h y) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, f y ≤ C * h y := by
  have h1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ (univ : Set X), f y ≤ C * h y := by
    refine isCompact_univ.induction_on (p := fun s : Set X => ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ s, f y ≤ C * h y)
      ⟨0, le_rfl, fun y hy => absurd hy (notMem_empty y)⟩ ?_ ?_ ?_
    · rintro s t hst ⟨C, hC, H⟩
      exact ⟨C, hC, fun y hy => H y (hst hy)⟩
    · rintro s t ⟨C, hC, H⟩ ⟨C', hC', H'⟩
      refine ⟨max C C', le_max_of_le_left hC, fun y hy => ?_⟩
      rcases hy with hy | hy
      · exact (H y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 y))
      · exact (H' y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (h0 y))
    · intro p _
      obtain ⟨C, hC⟩ := H p
      refine ⟨_, mem_nhdsWithin_of_mem_nhds hC, max C 0, le_max_right _ _, fun y hy => ?_⟩
      exact (show f y ≤ C * h y from hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 y))
  obtain ⟨C, hC, H⟩ := h1
  exact ⟨C, hC, fun y => H y (mem_univ y)⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [CompactSpace X]
  [IsManifold 𝓘(ℂ) ω X] {o : X} {r : X → ℝ}

omit [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] in
theorem weight_nonneg (hr : IsPoleWeight o r) (y : X) : 0 ≤ r y := by
  by_cases h : y = o
  · rw [h, hr.1]
  · exact (hr.2.1 y h).le

omit [T2Space X] [CompactSpace X] in
theorem weight_continuous (hr : IsPoleWeight o r) : Continuous r := by
  have h1 : r = fun y => √(r y ^ 2) := funext fun y => (Real.sqrt_sq (weight_nonneg hr y)).symm
  rw [h1]
  exact hr.2.2.1.continuous.sqrt

omit [T2Space X] in
/-- The weight of a point is bounded by the square of the distance. -/
theorem pointWeight_le {c : OpenPartialHomeomorph X ℂ} {wt : X → ℝ} (hwt : IsPointWeight o c wt)
    (hr : IsPoleWeight o r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, wt y ≤ C * r y ^ 2 := by
  refine exists_bound_of_local (fun y => sq_nonneg _) fun p => ?_
  by_cases hp : p = o
  · subst hp
    obtain ⟨ρ, t, hρ, ht, hball, heq⟩ := hwt.near
    obtain ⟨C, hC, hrC⟩ := hr.2.2.2 c hwt.chart hwt.mem
    refine ⟨t * C ^ 2, ?_⟩
    have h1 := (c.continuousAt hwt.mem).eventually (hrC.and (Metric.ball_mem_nhds (c p) hρ))
    filter_upwards [h1, c.open_source.mem_nhds hwt.mem] with y hy hys
    have h2 := heq _ hy.2
    have h3 := hy.1.1
    rw [c.left_inv hys] at h2 h3
    rw [h2, mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) ht.le
    rwa [inv_mul_le_iff₀ hC] at h3
  · have h1 : 0 < r p ^ 2 := pow_pos (hr.2.1 p hp) 2
    refine ⟨(wt p + 1) / (r p ^ 2 / 2), ?_⟩
    have h2 : ∀ᶠ y in 𝓝 p, wt y < wt p + 1 :=
      hwt.smooth.continuous.continuousAt.eventually_lt continuousAt_const (by linarith)
    have h3 : ∀ᶠ y in 𝓝 p, r p ^ 2 / 2 < r y ^ 2 :=
      continuousAt_const.eventually_lt (hr.2.2.1.continuous.continuousAt) (by linarith)
    filter_upwards [h2, h3] with y h4 h5
    have h6 : 0 < wt p + 1 := by have := hwt.pos p hp; linarith
    calc wt y ≤ wt p + 1 := h4.le
      _ = (wt p + 1) / (r p ^ 2 / 2) * (r p ^ 2 / 2) :=
          (div_mul_cancel₀ _ (half_pos h1).ne').symm
      _ ≤ _ := by gcongr

variable [MeasurableSpace X] [BorelSpace X]

/-- The reduction by one point, with a bound of the weight. -/
theorem exists_red_point (M : LineData X) (hr : IsPoleWeight o r) :
    ∃ (Q : Red M (Finsupp.single o 1)) (C : ℝ), 0 ≤ C ∧ ∀ y, Q.wt y ≤ C * r y ^ 2 := by
  set c := chartAt ℂ o with hcdef
  have hc : HolChart c := holChart_chartAt o
  have hp : o ∈ c.source := mem_chart_source ℂ o
  obtain ⟨r₀, hr₀, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (c.open_target.mem_nhds (c.map_source hp))
  have hq : 0 < r₀⁻¹ := inv_pos.2 hr₀
  have hb' : Metric.closedBall (c o) r₀⁻¹⁻¹ ⊆ c.target := by rwa [inv_inv]
  have hwt := PointWeight.wt_isPointWeight hc hq hp hb'
  obtain ⟨C, hC, hCr⟩ := pointWeight_le hwt hr
  obtain ⟨ρ, t, hρ, ht, hball, heq⟩ := hwt.near
  have hi₀ := M.E.idx_mem o
  set V : Set X := (c.source ∩ c ⁻¹' Metric.ball (c o) ρ) ∩ (M.E.chart (M.E.idx o)).source with hV
  let D : Disc M.E o :=
    { c := c
      hc := hc
      i₀ := M.E.idx o
      V := V
      isOpen := (c.isOpen_inter_preimage Metric.isOpen_ball).inter (M.E.chart _).open_source
      mem := ⟨⟨hp, Metric.mem_ball_self hρ⟩, hi₀⟩
      sub := fun x hx => hx.1.1
      sub' := fun x hx => hx.2 }
  have hg : D.Good (PointWeight.wt c o r₀⁻¹) t :=
    { smooth := hwt.smooth
      pos := hwt.pos
      t_pos := ht
      eq := fun x hx => by
        have h2 := heq (c x) hx.1.2
        rwa [c.left_inv hx.1.1] at h2 }
  exact ⟨{ M' := redData D hg
           wt := PointWeight.wt c o r₀⁻¹
           smooth := hwt.smooth
           nonneg := good_nonneg D hg
           zero := fun x h => by
             by_cases hx : x = o
             · rw [hx, Finsupp.single_eq_same]; exact one_ne_zero
             · exact absurd h (hwt.pos x hx).ne'
           ν_eq := rfl
           τ := appL D.incl
           flat_τ := fun a s hs x => flat_app hg hs.1 x
           tw := fun a s hs => app_twisted (M' := redData D hg) (M := M) D.incl hs
           ord := fun a s hs q m => vanishTo_app hg hs q m
           surj := fun a t ht hD => exists_app_eq hg ht (by
             have h1 := hD o
             rwa [Finsupp.single_eq_same] at h1)
           deg := fun h μ hμ => by
             rw [degree_red hg hq rfl hb' hμ, Finsupp.degree_single, Nat.cast_one] }, C, hC, hCr⟩

/-- **The reduction by `k` times one point**, with a bound of the weight. -/
theorem exists_red_pow (k : ℕ) (M : LineData X) (hr : IsPoleWeight o r) :
    ∃ (Q : Red M (Finsupp.single o k)) (C : ℝ), 0 ≤ C ∧ ∀ y, Q.wt y ≤ C * r y ^ (2 * k) := by
  induction k generalizing M with
  | zero =>
    rw [Finsupp.single_zero]
    exact ⟨Red.refl M, 1, zero_le_one, fun y => by simp [Red.refl]⟩
  | succ k ih =>
    obtain ⟨Q₁, C₁, h1, h2⟩ := ih M
    obtain ⟨Q₂, C₂, h3, h4⟩ := exists_red_point Q₁.M' hr
    rw [Finsupp.single_add]
    refine ⟨Q₁.comp Q₂, C₁ * C₂, mul_nonneg h1 h3, fun y => ?_⟩
    calc Q₁.wt y * Q₂.wt y ≤ (C₁ * r y ^ (2 * k)) * (C₂ * r y ^ 2) :=
          mul_le_mul (h2 y) (h4 y) (Q₂.nonneg y) ((Q₁.nonneg y).trans (h2 y))
      _ = _ := by ring

end reduced

/-! ### The second quantization of an injective operator -/

section fock

variable {E E' F F' : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup E']
  [InnerProductSpace ℂ E'] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']

/-- The vectors that annihilate a state form a closed subspace. -/
def annih (W : FockRep E F) (ψ : F) : Submodule ℂ E where
  carrier := {f | W.a f ψ = 0}
  zero_mem' := by
    change W.a 0 ψ = 0
    rw [map_zero]
    rfl
  add_mem' := by
    intro f g hf hg
    change W.a (f + g) ψ = 0
    rw [map_add, add_apply, show W.a f ψ = 0 from hf, show W.a g ψ = 0 from hg, add_zero]
  smul_mem' := by
    intro c f hf
    change W.a (c • f) ψ = 0
    rw [map_smulₛₗ, smul_apply, show W.a f ψ = 0 from hf, smul_zero]

theorem mem_annih {W : FockRep E F} {ψ : F} {f : E} : f ∈ annih W ψ ↔ W.a f ψ = 0 := Iff.rfl

theorem isClosed_annih (W : FockRep E F) (ψ : F) : IsClosed (annih W ψ : Set E) := by
  have h1 : Continuous fun f : E => W.a f ψ := by
    refine Metric.continuous_iff.2 fun f ε hε => ⟨ε / (‖ψ‖ + 1), by positivity, fun g hg => ?_⟩
    rw [dist_eq_norm] at hg ⊢
    have h2 : W.a g ψ - W.a f ψ = W.a (g - f) ψ := by rw [map_sub, sub_apply]
    rw [h2]
    calc ‖W.a (g - f) ψ‖ ≤ ‖W.a (g - f)‖ * ‖ψ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖g - f‖ * (‖ψ‖ + 1) := by
        gcongr
        · exact FockAlg.norm_a_le W _
        · linarith
      _ < ε := by rwa [lt_div_iff₀ (by positivity)] at hg
  exact isClosed_singleton.preimage h1

/-- A state of a sector with particles that is annihilated by everything, vanishes. -/
theorem eq_zero_of_annih {W : FockRep E F} {N : ℕ} {ψ : F} (hψ : ψ ∈ W.sector (N + 1))
    (h : ∀ f, W.a f ψ = 0) : ψ = 0 := by
  have h1 : W.sector (N + 1) ≤ (ℂ ∙ ψ)ᗮ := by
    refine SectorLift.sector_le W (Submodule.isClosed_orthogonal _) fun l hl => ?_
    match l, hl with
    | f :: l, _ =>
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, Lift.word_cons, Lift.inner_cr_right, h,
        inner_zero_left]
  have h2 := (Submodule.mem_orthogonal_singleton_iff_inner_right.1 (h1 hψ))
  exact inner_self_eq_zero.1 h2

variable [CompleteSpace E] [CompleteSpace E'] (W : FockRep E F) (W' : FockRep E' F')

/-- **The second quantization of an injective operator is injective on the sectors.** -/
theorem lam_injective {T : E →L[ℂ] E'} (hT : ∀ f, T f = 0 → f = 0) (N : ℕ) : ∀ {ψ : F}, ψ ∈ W.sector N →
    SectorLift.lam W W' N T ψ = 0 → ψ = 0 := by
  induction N with
  | zero =>
    intro ψ hψ h
    have h1 : W.sector 0 ≤ ℂ ∙ W.vac := by
      refine SectorLift.sector_le W (Submodule.closed_of_finiteDimensional _) fun l hl => ?_
      rw [List.length_eq_zero_iff.1 hl, Lift.word_nil]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (h1 hψ)
    have h2 := SectorLift.lam_word W W' 0 T [] rfl
    rw [Lift.word_nil, List.map_nil, Lift.word_nil] at h2
    rw [map_smul, h2] at h
    have h3 : W'.vac ≠ 0 := fun h4 => by
      have h5 := W'.norm_vac
      rw [h4, norm_zero] at h5
      exact zero_ne_one h5
    rw [(smul_eq_zero.1 h).resolve_right h3, zero_smul]
  | succ N ih =>
    intro ψ hψ h
    refine eq_zero_of_annih hψ fun f => ?_
    have h1 : ∀ g, ContinuousLinearMap.adjoint T g ∈ annih W ψ := fun g => by
      refine ih (FockAlg.a_mem_sector W _ N hψ) ?_
      rw [← SectorLift.a_lam, h, map_zero]
    have h2 : IsClosed (annih W ψ : Set E) := isClosed_annih W ψ
    have : CompleteSpace (annih W ψ) := h2.completeSpace_coe
    have h3 : (annih W ψ)ᗮ = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun g hg => hT g ?_
      refine inner_self_eq_zero (𝕜 := ℂ).1 ?_
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact (Submodule.mem_orthogonal _ _).1 hg _ (h1 _)
    have h4 : annih W ψ = ⊤ := (Submodule.orthogonal_eq_bot_iff).1 h3
    exact mem_annih.1 (h4 ▸ Submodule.mem_top)

/-- One annihilation operator after the second quantization. -/
theorem exists_one (T : E →L[ℂ] E') (N : ℕ) (ψ : F) : ∃ L : F →L[ℂ] F', ∀ u,
    W'.a u (SectorLift.lam W W' N T ψ) = L (W.a (ContinuousLinearMap.adjoint T u) ψ) := by
  cases N with
  | zero => exact ⟨0, fun u => FockAlg.a_sector_zero W' u (SectorLift.lam_range W W' 0 T ψ)⟩
  | succ N => exact ⟨SectorLift.lam W W' N T, fun u => SectorLift.a_lam W W' N T u ψ⟩

/-- Two annihilation operators after the second quantization. -/
theorem exists_two (T : E →L[ℂ] E') (N : ℕ) (ψ : F) : ∃ L : F →L[ℂ] F', ∀ u v,
    W'.a u (W'.a v (SectorLift.lam W W' N T ψ)) =
      L (W.a (ContinuousLinearMap.adjoint T u) (W.a (ContinuousLinearMap.adjoint T v) ψ)) := by
  match N with
  | 0 => exact ⟨0, fun u v => by
      rw [FockAlg.a_sector_zero W' v (SectorLift.lam_range W W' 0 T ψ), map_zero]; rfl⟩
  | 1 => exact ⟨0, fun u v => FockAlg.a_sector_zero W' u
      (FockAlg.a_mem_sector W' v 0 (SectorLift.lam_range W W' 1 T ψ))⟩
  | N + 2 => exact ⟨SectorLift.lam W W' N T, fun u v => by rw [SectorLift.a_lam, SectorLift.a_lam]⟩

end fock

/-! ### The image of the Laughlin states -/

section ground

open Ranks

variable {X : Type} [TopologicalSpace X] [T1Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [MeasurableSpace X] [BorelSpace X] {M₁ M : LineData X} [M₁.ν.IsOpenPosMeasure] [M.ν.IsOpenPosMeasure]
  {F₁ F : Type} [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (W₁ : FockRep M₁.Space F₁) (W : FockRep M.Space F) {b b' : closedForms X} {D : X →₀ ℕ}

/-- **The second quantization of a map of sections that preserves the order of vanishing** off a finite set
maps ground states to ground states. -/
theorem lam_ground [FiniteDimensional ℂ (M₁.U b)] [FiniteDimensional ℂ (M.U b')]
    (T : M₁.Space →L[ℂ] M.Space) {Z : Set X} (hZ : Z.Finite) (κ : X → ℂ)
    (hrep : ∀ f s, M₁.Rep b f s → ∃ t, M.Rep b' (T f) t ∧ (∀ q, M.VanishTo t q (D q)) ∧
      ∀ x ∉ Z, M.flat t x = κ x * M₁.flat s x ∧ (M₁.VanishTo s x 3 → M.VanishTo t x 3))
    {N : ℕ} {ψ : F₁} (hψ : ψ ∈ M₁.ground W₁ b 0 N) :
    SectorLift.lam W₁ W N T ψ ∈ M.ground W b' D N := by
  obtain ⟨-, hψ2, hψ3⟩ := hψ
  have hfin₁ : FiniteDimensional ℂ (M₁.Uvan b 0) := inferInstanceAs (FiniteDimensional ℂ (M₁.U b))
  have hfin₀ : FiniteDimensional ℂ (M.Uvan b' 0) := inferInstanceAs (FiniteDimensional ℂ (M.U b'))
  have hfin : FiniteDimensional ℂ (M.Uvan b' D) := Submodule.finiteDimensional_of_le Uvan_le_U
  obtain ⟨B₁⟩ := exists_basis M₁ b 0
  obtain ⟨B₀⟩ := exists_basis M b' 0
  obtain ⟨B⟩ := exists_basis M b' D
  have hmem : ∀ f ∈ M₁.Uvan b 0, T f ∈ M.Uvan b' D := fun f hf => by
    obtain ⟨s, hs⟩ := (Solve.mem_U_iff M₁ b f).1 hf
    obtain ⟨t, h1, h2, -⟩ := hrep f s hs
    exact (LineData.mem_Uvan_iff M b' D _).2 ⟨t, h1, h2⟩
  -- the states live in the sections that vanish on the divisor
  have h2 : ∀ f ∈ (M.Uvan b' D)ᗮ, W.a f (SectorLift.lam W₁ W N T ψ) = 0 := by
    intro f hf
    obtain ⟨L, hL⟩ := exists_one W₁ W T N ψ
    rw [hL, hψ2 _ ?_, map_zero]
    refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (Submodule.mem_orthogonal _ _).1 hf _ (hmem u hu)
  refine ⟨SectorLift.lam_range W₁ W N T ψ, h2, ?_⟩
  rw [ground_iff W B₀ B h2]
  intro η
  refine (third_iff (fun l => (B.rep l).1) (bform_anti W B η _) hZ).2 fun x hx => ?_
  -- the sections of the images of the basis
  choose t ht1 ht2 ht3 using fun l => hrep _ _ (B₁.rep l)
  obtain ⟨L, hL⟩ := exists_two W₁ W T N ψ
  set β := bform W₁ B₁ (ContinuousLinearMap.adjoint L η) ψ with hβ
  have hform : ∀ l m, bform W B η (SectorLift.lam W₁ W N T ψ) l m =
      ∑ i, ∑ j, β i j * ⟪B.e l, T (B₁.e i)⟫_ℂ * ⟪B.e m, T (B₁.e j)⟫_ℂ := by
    intro l m
    rw [bform, hL, ← ContinuousLinearMap.adjoint_inner_left, B₁.a_proj W₁ hψ2, anti_apply,
      B₁.a_proj W₁ hψ2, ← anti_apply, inner_a_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [inner_conj_symm, inner_conj_symm, ContinuousLinearMap.adjoint_inner_left T,
      ContinuousLinearMap.adjoint_inner_left T]
    rfl
  have ht4 : ∀ i, t i = fun i' y => ∑ l, ⟪B.e l, T (B₁.e i)⟫_ℂ * B.S l i' y := fun i =>
    B.section_eq (hmem _ (B₁.mem i)) (ht1 i)
  have ht5 : ∀ i, M.flat (t i) x = ∑ l, ⟪B.e l, T (B₁.e i)⟫_ℂ * M.flat (B.S l) x := fun i => by
    rw [ht4 i]
    simp only [LineData.flat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hcol : col M B.S (bform W B η (SectorLift.lam W₁ W N T ψ)) x = col M t β x := by
    funext i' y
    have e1 : ∀ i, (∑ j, β i j * M.flat (t j) x) * t i i' y =
        ∑ l, ∑ m, ∑ j, β i j * ⟪B.e l, T (B₁.e i)⟫_ℂ * ⟪B.e m, T (B₁.e j)⟫_ℂ *
          M.flat (B.S m) x * B.S l i' y := fun i => by
      rw [show t i i' y = ∑ l, ⟪B.e l, T (B₁.e i)⟫_ℂ * B.S l i' y from congrFun (congrFun (ht4 i) i') y,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ht5 j, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    simp only [col, e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hform, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  -- the third order for the first line
  have h3 : M₁.VanishTo (col M₁ B₁.S β x) x 3 :=
    (third_iff (fun l => (B₁.rep l).1) (bform_anti W₁ B₁ _ ψ) finite_empty).1
      ((ground_iff W₁ B₁ B₁ hψ2).1 hψ3 _) x (notMem_empty x)
  set c : Fin B₁.n → ℂ := fun i => ∑ j, β i j * M₁.flat (B₁.S j) x with hc
  obtain ⟨t', e1, -, e2⟩ := hrep _ _ (rep_sum B₁.rep c)
  have e3 : t' = fun i' y => ∑ i, c i * t i i' y := by
    have e4 := rep_sum ht1 c
    have e5 : T (∑ i, c i • B₁.e i) = ∑ i, c i • T (B₁.e i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul T _ _
    rw [e5] at e1
    exact LineData.Rep.unique M e1 e4
  have e4 := (e2 x hx).2 h3
  have e5 : col M t β x = fun i' y => κ x * t' i' y := by
    funext i' y
    rw [e3]
    simp only [col, hc, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [(ht3 j x hx).1]
    ring
  rw [hcol, e5]
  exact Asymptotics.IsBigO.const_mul_left e4 (κ x)

end ground

/-! ### The multiplication by the functions of the pins -/

section operator

open Ranks

variable {R : RefSurface} {A : ℝ} {M : MagLine R A} {o : R.X} {r : R.X → ℝ} {k : ℕ}
  (Q : Red M.toLineData (Finsupp.single o k))

/-- The line `𝓛(-D)` with the measure of `𝓛`. -/
@[reducible] def line {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] {M : LineData X}
    {D : X →₀ ℕ} (Q : Red M D) : LineData X :=
  { E := Q.M'.E, w := Q.M'.w, ν := M.ν, j := Q.M'.j, j_mem := Q.M'.j_mem, j_meas := Q.M'.j_meas,
    j_fin := Q.M'.j_fin }

/-- The square root of the density, divided by the power of the distance to `o`. -/
def dens₀ (r : R.X → ℝ) (y : R.X) : ℂ := ((√(Q.wt y) / r y ^ k : ℝ) : ℂ)

theorem dens₀_measurable (hr : IsPoleWeight o r) : Measurable (dens₀ Q r) :=
  Complex.measurable_ofReal.comp
    (Q.smooth.continuous.sqrt.measurable.div ((weight_continuous hr).pow k).measurable)

theorem dens₀_bdd (hr : IsPoleWeight o r) {C : ℝ} (hwt : ∀ y, Q.wt y ≤ C * r y ^ (2 * k)) :
    Memℓp (dens₀ Q r) ⊤ := by
  refine memℓp_infty ⟨√C, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h0 : 0 ≤ r y ^ k := pow_nonneg (weight_nonneg hr y) k
  simp only [dens₀]
  rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) h0)]
  refine div_le_of_le_mul₀ h0 (Real.sqrt_nonneg _) ?_
  refine (Real.sqrt_le_sqrt (hwt y)).trans (le_of_eq ?_)
  rw [mul_comm 2 k, pow_mul, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq h0]

variable (p : Fin k → PointFamily R o r) (ζ : Fin k → ℂ)

/-- The bounded function that belongs to the pins. -/
def fac (u : Bdd R.X) (p : Fin k → PointFamily R o r) (ζ : Fin k → ℂ) : Bdd R.X := u * ∏ j, (p j).n (ζ j)

theorem fac_apply (u : Bdd R.X) (y : R.X) : fac u p ζ y = u y * ∏ j, (p j).n (ζ j) y := by
  have h1 : ∀ s : Finset (Fin k), (∏ j ∈ s, (p j).n (ζ j) : Bdd R.X) y = ∏ j ∈ s, (p j).n (ζ j) y := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, ← ih]
      rfl
  rw [← h1]
  rfl

variable {p ζ}

theorem m_ne {q : PointFamily R o r} {z : ℂ} (hz : z ∈ q.χ.target) {y : R.X} (hy : y ≠ o)
    (hy' : y ≠ q.χ.symm z) : q.m z y ≠ 0 :=
  (DivFun.value (q.div z hz) (holChart_chartAt y) (mem_chart_source ℂ y) hy).2 hy'

theorem n_measurable (hr : IsPoleWeight o r) {q : PointFamily R o r} {z : ℂ} (hz : z ∈ q.χ.target) :
    q.n z ∈ Meas R.X := by
  refine measurable_of_continuousOn_compl_singleton o ?_
  have h1 : ContinuousOn (fun y => (r y : ℂ) * q.m z y) {o}ᶜ := by
    intro y hy
    refine ContinuousAt.continuousWithinAt ((continuous_ofReal.continuousAt.comp
      (weight_continuous hr).continuousAt).mul ?_)
    exact Twist.continuousAt_of_chart (mem_chart_source ℂ y)
      (((q.div z hz).1 _ (holChart_chartAt y) y (mem_chart_source ℂ y) hy).1.continuousAt)
  exact h1.congr fun y hy => q.n_eq z hz y hy

theorem fac_measurable (hr : IsPoleWeight o r) {u : Bdd R.X} (hu : u ∈ Meas R.X)
    (hζ : ∀ j, ζ j ∈ (p j).χ.target) : fac u p ζ ∈ Meas R.X := by
  have h1 : (fun y => fac u p ζ y) = fun y => u y * ∏ j, (p j).n (ζ j) y := funext fun y => fac_apply p ζ u y
  change Measurable fun y => fac u p ζ y
  rw [h1]
  exact Measurable.mul hu (Finset.measurable_prod _ fun j _ => n_measurable hr (hζ j))

theorem fac_smooth (u : Bdd R.X) (p : Fin k → PointFamily R o r) :
    ContDiffOn ℝ ∞ (fac u p) (univ.pi fun j => (p j).χ.target) := by
  refine contDiffOn_const.mul (contDiffOn_prod fun j _ => ?_)
  refine (p j).n_smooth.comp (f := fun ζ : Fin k → ℂ => ζ j) (by fun_prop) fun ζ hζ => hζ j (mem_univ j)

/-- Off the pole the function is the product of the functions of the pins and the square root of the
density. -/
theorem fac_eq (hr : IsPoleWeight o r) {u : Bdd R.X} (hu : ∀ y, u y = dens₀ Q r y)
    (hζ : ∀ j, ζ j ∈ (p j).χ.target) {y : R.X} (hy : y ≠ o) :
    fac u p ζ y = (∏ j, (p j).m (ζ j) y) * (√(Q.wt y) : ℂ) := by
  have h0 : (r y : ℂ) ≠ 0 := ofReal_ne_zero.2 (hr.2.1 y hy).ne'
  rw [fac_apply, hu, dens₀, Finset.prod_congr rfl fun j _ => (p j).n_eq (ζ j) (hζ j) y hy,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  field_simp

/-- The points where the function may vanish. -/
def zeros (o : R.X) (p : Fin k → PointFamily R o r) (ζ : Fin k → ℂ) : Set R.X :=
  {o} ∪ range fun j => (p j).χ.symm (ζ j)

theorem zeros_finite : (zeros o p ζ).Finite := (finite_singleton o).union (finite_range _)

theorem wt_ne {y : R.X} (hy : y ≠ o) : (√(Q.wt y) : ℂ) ≠ 0 := by
  refine ofReal_ne_zero.2 (Real.sqrt_pos.2 (lt_of_le_of_ne (Q.nonneg y) fun h => ?_)).ne'
  exact Q.zero y h.symm (Finsupp.single_eq_of_ne hy)

theorem fac_ne (hr : IsPoleWeight o r) {u : Bdd R.X} (hu : ∀ y, u y = dens₀ Q r y)
    (hζ : ∀ j, ζ j ∈ (p j).χ.target) {y : R.X} (hy : y ∉ zeros o p ζ) : fac u p ζ y ≠ 0 := by
  have hyo : y ≠ o := fun h => hy (Or.inl h)
  rw [fac_eq Q hr hu hζ hyo]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => m_ne (hζ j) hyo fun h => hy (Or.inr ⟨j, h.symm⟩))
    (wt_ne Q hyo)

theorem ae_notMem (M : MagLine R A) {Z : Set R.X} (hZ : Z.Finite) : ∀ᵐ y ∂M.ν, y ∉ Z := by
  refine measure_eq_zero_iff_ae_notMem.1 ?_
  rw [← biUnion_of_singleton Z]
  exact (measure_biUnion_null_iff hZ.countable).2 fun x _ => ν_singleton M x

/-- The multiplication is injective. -/
theorem mul_injective (hr : IsPoleWeight o r) {u : Bdd R.X} (hum : u ∈ Meas R.X)
    (hu : ∀ y, u y = dens₀ Q r y) (hζ : ∀ j, ζ j ∈ (p j).χ.target) (f : M.Space)
    (hf : mulOp M.ν (fac u p ζ) f = 0) : f = 0 := by
  refine Lp.ext ?_
  have h1 := mulOp_isMult M.ν (fac_measurable (p := p) hr hum hζ) f
  rw [hf] at h1
  filter_upwards [h1, Lp.coeFn_zero ℂ 2 M.ν, ae_notMem M (zeros_finite (o := o) (p := p) (ζ := ζ))] with y h2 h3 h4
  rw [h3] at h2 ⊢
  exact (mul_eq_zero.1 h2.symm).resolve_left (fac_ne Q hr hu hζ h4)

/-- **The multiplication maps the sections of `𝓛(-k·o)` to the sections of `𝓛` that vanish at the pins.** -/
theorem mul_rep (hr : IsPoleWeight o r) {u : Bdd R.X} (hum : u ∈ Meas R.X)
    (hu : ∀ y, u y = dens₀ Q r y) (hζ : ∀ j, ζ j ∈ (p j).χ.target) {b : closedForms R.X} (f : M.Space)
    (s : Q.M'.E.ι → R.X → ℂ) (hs : (line Q).Rep b f s) :
    ∃ t, M.Rep (b + ∑ j, ∑ l, (p j).β (ζ j) l • R.basis.e l) (mulOp M.ν (fac u p ζ) f) t ∧
      (∀ q, M.VanishTo t q ((divisor fun j => (p j).χ.symm (ζ j)) q)) ∧
      ∀ y ∉ zeros o p ζ, M.flat t y = (∏ j, (p j).m (ζ j) y) * (√(Q.wt y) : ℂ) * (line Q).flat s y ∧
        ((line Q).VanishTo s y 3 → M.VanishTo t y 3) := by
  obtain ⟨hs1, hs2⟩ := hs
  have hs1' : Q.M'.IsTwisted b s := hs1
  have h1 := Q.tw b s hs1'
  have h2 : ∀ q, M.VanishTo (Q.τ s) q ((0 + Finsupp.single o k : R.X →₀ ℕ) q) := fun q => by
    have h3 := (Q.ord b s hs1' q 0).2 (Solve.vanishTo_zero _ hs1'.1 q)
    rw [zero_add] at h3 ⊢
    exact h3
  obtain ⟨t, h3, h4, h5⟩ := exists_moves M.toLineData k (fun j => (p j).div (ζ j) (hζ j)) h1 h2
  have hflat : ∀ y, y ≠ o → M.flat t y = (∏ j, (p j).m (ζ j) y) * (√(Q.wt y) : ℂ) * (line Q).flat s y := by
    intro y hy
    have h6 : M.flat (Q.τ s) y = (√(Q.wt y) : ℂ) * (line Q).flat s y := Q.flat_τ b s hs1' y
    have h7 : M.flat t y = (∏ j, (p j).m (ζ j) y) * M.flat (Q.τ s) y := by
      simp only [LineData.flat]
      rw [h5 _ y hy]
      ring
    rw [h7, h6, mul_assoc]
  refine ⟨t, ⟨h3, ?_⟩, fun q => by simpa using h4 q, fun y hy => ?_⟩
  · filter_upwards [mulOp_isMult M.ν (fac_measurable (p := p) hr hum hζ) f, hs2,
      ae_notMem M (finite_singleton o)] with y e1 e2 e3
    rw [e1, e2, hflat y e3, fac_eq Q hr hu hζ e3]
  · have hyo : y ≠ o := fun h => hy (Or.inl h)
    refine ⟨hflat y hyo, fun h6 => ?_⟩
    have h7 := (Q.ord b s hs1' y 3).2 h6
    rw [Finsupp.single_eq_of_ne hyo, add_zero] at h7
    have h8 : ContinuousAt (fun y => ∏ j, (p j).m (ζ j) y) y := by
      refine tendsto_finsetProd _ fun j _ => ?_
      exact Twist.continuousAt_of_chart (mem_chart_source ℂ y)
        ((((p j).div (ζ j) (hζ j)).1 _ (holChart_chartAt y) y (mem_chart_source ℂ y) hyo).1.continuousAt)
    refine ((h8.tendsto.isBigO_one ℂ).mul h7).congr' ?_ (Filter.Eventually.of_forall fun x => one_mul _)
    filter_upwards [isOpen_ne.mem_nhds hyo] with x hx
    exact (h5 _ x hx).symm

/-- The lowest level of the reduced line is finite dimensional. -/
theorem finite_line (b : closedForms R.X) : FiniteDimensional ℂ ((line Q).U b) := by
  have hfin : FiniteDimensional ℂ (M.U b) := finite_U M b
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (Q.smooth.continuous.sqrt.continuousOn (s := univ))
  obtain ⟨T, hT⟩ := exists_isMult (ν := M.ν) (m := fun y => (√(Q.wt y) : ℂ))
    (Complex.measurable_ofReal.comp Q.smooth.continuous.sqrt.measurable) (B := C)
    fun y => by rw [Complex.norm_real]; exact hC y (mem_univ y)
  have h1 : ∀ f ∈ (line Q).U b, T f ∈ M.U b := fun f hf => by
    obtain ⟨s, hs1, hs2⟩ := (Solve.mem_U_iff (line Q) b f).1 hf
    refine (Solve.mem_U_iff M.toLineData b _).2 ⟨Q.τ s, Q.tw b s hs1, ?_⟩
    filter_upwards [hT f, hs2] with y e1 e2
    rw [e1, e2]
    exact (Q.flat_τ b s hs1 y).symm
  let T' : (line Q).U b →ₗ[ℂ] M.U b := LinearMap.restrict (T : M.Space →ₗ[ℂ] M.Space) h1
  refine FiniteDimensional.of_injective T' ((injective_iff_map_eq_zero T').2 fun f hf => Subtype.ext ?_)
  have h2 : T (f : M.Space) = 0 := congrArg Subtype.val hf
  refine Lp.ext ?_
  have h3 := hT (f : M.Space)
  rw [h2] at h3
  filter_upwards [h3, Lp.coeFn_zero ℂ 2 M.ν, ae_notMem M (finite_singleton o)] with y e1 e2 e3
  rw [e2] at e1
  have e4 := (mul_eq_zero.1 e1.symm).resolve_left (wt_ne Q e3)
  rw [e4]
  exact e2.symm

end operator

/-! ### Gauges with small periods -/

section smallGauge

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {a : closedForms X} {G : X → ℂ}

theorem fderiv_eq (F : ℂ → ℂ) (z v : ℂ) : fderiv ℝ F z v = dC F z * v + dbarC F z * conj v := by
  rw [real_lin (fderiv ℝ F z) v, dC, dbarC]
  have h1 : (v.re : ℂ) = (v + conj v) / 2 := Complex.re_eq_add_conj v
  have h2 : (v.im : ℂ) = (v - conj v) / (2 * I) := Complex.im_eq_sub_conj v
  rw [h1, h2]
  have h3 : I ≠ 0 := I_ne_zero
  field_simp
  linear_combination ((fderiv ℝ F z I) * v - (fderiv ℝ F z I) * conj v) * I_sq

theorem gauge_dC (h : IsGauge a G) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {z : ℂ}
    (hz : z ∈ χ.target) :
    dC (fun ζ => G (χ.symm ζ)) z = 2 * Real.pi * I * conj (a.1 χ z) * G (χ.symm z) := by
  have h1 := h.neg.2.2 χ hχ z hz
  have h2 : fderiv ℝ (fun ζ => conj (G (χ.symm ζ))) z =
      (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (fun ζ => G (χ.symm ζ)) z) :=
    ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z (h.differentiableAt hχ hz).hasFDerivAt).fderiv
  have h3 : (-a).1 χ z = -a.1 χ z := rfl
  rw [dbarC, h2, h3] at h1
  have h4 := congrArg conj h1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_mul, map_add,
    map_neg, conj_conj, conj_I, map_div₀, map_one, map_ofNat, conj_ofReal] at h4
  rw [dC]
  linear_combination h4

theorem gauge_fderiv_le (h : IsGauge a G) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {z : ℂ}
    (hz : z ∈ χ.target) : ‖fderiv ℝ (fun ζ => G (χ.symm ζ)) z‖ ≤ 4 * Real.pi * ‖a.1 χ z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv_eq, gauge_dC h hχ hz, h.2.2 χ hχ z hz]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  simp only [norm_mul, norm_I, RCLike.norm_conj, h.1, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    RCLike.norm_ofNat]
  ring

variable {ι : Type} [Fintype ι]

theorem sum_form_apply (e : ι → closedForms X) (κ : ι → ℝ) (χ : OpenPartialHomeomorph X ℂ) (z : ℂ) :
    (∑ l, κ l • e l).1 χ z = ∑ l, (κ l : ℂ) * (e l).1 χ z := by
  classical
  have h1 : ∀ s : Finset ι, (∑ l ∈ s, κ l • e l).1 χ z = ∑ l ∈ s, (κ l : ℂ) * (e l).1 χ z := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert l s hl ih =>
      rw [Finset.sum_insert hl, Finset.sum_insert hl, ← ih, ← real_smul]
      rfl
  exact h1 _

variable [IsManifold 𝓘(ℂ) ω X] (e : ι → closedForms X)

/-- The oscillation of a gauge near a point is bounded by the periods. -/
theorem gauge_local (p : X) : ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 p, ∀ (κ : ι → ℝ) (G : X → ℂ),
    IsGauge (∑ l, κ l • e l) G → ∀ y ∈ U, ∀ y' ∈ U, ‖G y - G y'‖ ≤ C * ‖κ‖ := by
  set χ := chartAt ℂ p with hχdef
  have hχ : HolChart χ := holChart_chartAt p
  have hp : p ∈ χ.source := mem_chart_source ℂ p
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (χ.open_target.mem_nhds (χ.map_source hp))
  have h1 : ∀ l, ∃ C : ℝ, ∀ z ∈ Metric.closedBall (χ p) r, ‖(e l).1 χ z‖ ≤ C := fun l =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn (((e l).2.1 χ hχ).continuousOn.mono hb)
  choose C hC using h1
  have hC0 : ∀ l, 0 ≤ C l := fun l => (norm_nonneg _).trans (hC l _ (Metric.mem_closedBall_self hr.le))
  have hS : 0 ≤ ∑ l, C l := Finset.sum_nonneg fun l _ => hC0 l
  refine ⟨4 * Real.pi * (∑ l, C l) * (2 * r), by positivity,
    χ.source ∩ χ ⁻¹' Metric.closedBall (χ p) r, Filter.inter_mem (χ.open_source.mem_nhds hp)
      ((χ.continuousAt hp).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hr)), ?_⟩
  rintro κ G hG y ⟨hy, hyb⟩ y' ⟨hy', hyb'⟩
  have h2 : ∀ z ∈ Metric.closedBall (χ p) r, ‖(∑ l, κ l • e l).1 χ z‖ ≤ (∑ l, C l) * ‖κ‖ := fun z hz => by
    rw [sum_form_apply, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun l _ => ?_
    rw [norm_mul, norm_real, mul_comm]
    exact mul_le_mul (hC l z hz) (norm_le_pi_norm κ l) (norm_nonneg _) (hC0 l)
  have h3 := (convex_closedBall (χ p) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun ζ => G (χ.symm ζ)) (C := 4 * Real.pi * ((∑ l, C l) * ‖κ‖))
    (fun z hz => hG.differentiableAt hχ (hb hz))
    (fun z hz => (gauge_fderiv_le hG hχ (hb hz)).trans (by gcongr; exact h2 z hz)) hyb' hyb
  simp only [χ.left_inv hy, χ.left_inv hy'] at h3
  refine h3.trans ?_
  have h4 : ‖χ y - χ y'‖ ≤ 2 * r := by
    rw [← dist_eq_norm]
    refine (dist_triangle_right _ _ (χ p)).trans ?_
    have h5 := Metric.mem_closedBall.1 hyb
    have h6 := Metric.mem_closedBall.1 hyb'
    linarith
  calc 4 * Real.pi * ((∑ l, C l) * ‖κ‖) * ‖χ y - χ y'‖ ≤ 4 * Real.pi * ((∑ l, C l) * ‖κ‖) * (2 * r) := by
        gcongr
    _ = _ := by ring

/-- **The oscillation of a gauge is bounded by the periods.** -/
theorem gauge_osc [CompactSpace X] [ConnectedSpace X] (q₀ : X) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (κ : ι → ℝ) (G : X → ℂ), IsGauge (∑ l, κ l • e l) G → ∀ y, ‖G y - G q₀‖ ≤ C * ‖κ‖ := by
  let S : Set X := {y | ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 y, ∀ (κ : ι → ℝ) (G : X → ℂ),
    IsGauge (∑ l, κ l • e l) G → ∀ y' ∈ U, ‖G y' - G q₀‖ ≤ C * ‖κ‖}
  have hop : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨C, hC, U, hU, H⟩
    filter_upwards [eventually_mem_nhds_iff.2 hU] with y' hy'
    exact ⟨C, hC, U, hy', H⟩
  have hcl : IsClosed S := by
    refine isClosed_of_closure_subset fun y hy => ?_
    obtain ⟨C, hC, U, hU, H⟩ := gauge_local e y
    obtain ⟨y', hy', C', hC', U', hU', H'⟩ := mem_closure_iff_nhds.1 hy U hU
    refine ⟨C + C', by positivity, U, hU, fun κ G hG y'' hy'' => ?_⟩
    calc ‖G y'' - G q₀‖ = ‖(G y'' - G y') + (G y' - G q₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ C * ‖κ‖ + C' * ‖κ‖ := (norm_add_le _ _).trans
        (add_le_add (H κ G hG _ hy'' _ hy') (H' κ G hG _ (mem_of_mem_nhds hU')))
      _ = _ := by ring
  have hq : q₀ ∈ S := by
    obtain ⟨C, hC, U, hU, H⟩ := gauge_local e q₀
    exact ⟨C, hC, U, hU, fun κ G hG y' hy' => H κ G hG _ hy' _ (mem_of_mem_nhds hU)⟩
  have huniv : S = univ := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨q₀, hq⟩
  have h1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ : ι → ℝ) (G : X → ℂ), IsGauge (∑ l, κ l • e l) G →
      ∀ y ∈ (univ : Set X), ‖G y - G q₀‖ ≤ C * ‖κ‖ := by
    refine isCompact_univ.induction_on (p := fun s : Set X => ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ : ι → ℝ) (G : X → ℂ),
      IsGauge (∑ l, κ l • e l) G → ∀ y ∈ s, ‖G y - G q₀‖ ≤ C * ‖κ‖)
      ⟨0, le_rfl, fun κ G _ y hy => absurd hy (notMem_empty y)⟩ ?_ ?_ ?_
    · rintro s t hst ⟨C, hC, H⟩
      exact ⟨C, hC, fun κ G hG y hy => H κ G hG y (hst hy)⟩
    · rintro s t ⟨C, hC, H⟩ ⟨C', hC', H'⟩
      refine ⟨C + C', by positivity, fun κ G hG y hy => ?_⟩
      rcases hy with hy | hy
      · refine (H κ G hG y hy).trans ?_
        nlinarith [mul_nonneg hC' (norm_nonneg κ)]
      · refine (H' κ G hG y hy).trans ?_
        nlinarith [mul_nonneg hC (norm_nonneg κ)]
    · intro y _
      obtain ⟨C, hC, U, hU, H⟩ := (huniv ▸ mem_univ y : y ∈ S)
      exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, C, hC, H⟩
  obtain ⟨C, hC, H⟩ := h1
  exact ⟨C, hC, fun κ G hG y => H κ G hG y (mem_univ y)⟩

/-- Two gauges of one form differ by a constant. -/
theorem gauge_unique [CompactSpace X] [ConnectedSpace X] {G' : X → ℂ} (h : IsGauge a G) (h' : IsGauge a G')
    (q₀ y : X) : G' y = G' q₀ * conj (G q₀) * G y := by
  obtain ⟨C, -, H⟩ := gauge_osc (fun _ : Unit => (0 : closedForms X)) q₀
  have h1 := h'.add h.neg
  rw [add_neg_cancel] at h1
  have h2 := H 0 _ (by simpa using h1) y
  rw [norm_zero, mul_zero] at h2
  have h3 := sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  rw [← h3, mul_assoc, mul_comm (conj _), mul_conj, normSq_eq_norm_sq, h.1]
  simp

omit [IsManifold 𝓘(ℂ) ω X] in
/-- **A gauge that is close to a constant belongs to an exact form.** -/
theorem isDiff_of_small {q₀ : X} (h : IsGauge a G) (hs : ∀ y, ‖G y - G q₀‖ < 1) : ∃ f, IsDiff a f := by
  let w : X → ℂ := fun y => conj (G q₀) * G y
  have hc1 : conj (G q₀) * G q₀ = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, h.1]
    simp
  have hw : ∀ y, w y ∈ slitPlane := fun y => by
    have h1 : w y = 1 + conj (G q₀) * (G y - G q₀) := by
      simp only [w]
      rw [mul_sub, hc1]
      ring
    rw [h1]
    refine mem_slitPlane_of_norm_lt_one ?_
    rw [norm_mul, RCLike.norm_conj, h.1, one_mul]
    exact hs y
  have hwn : ∀ y, ‖w y‖ = 1 := fun y => by rw [norm_mul, RCLike.norm_conj, h.1, h.1, one_mul]
  let f : X → ℝ := fun y => (Complex.log (w y)).im / (2 * Real.pi)
  have hf : SmoothFun f := by
    intro χ hχ z hz
    have h1 : ContDiffAt ℝ ∞ (fun ζ => w (χ.symm ζ)) z :=
      contDiffAt_const.mul ((h.2.1 χ hχ).contDiffAt (χ.open_target.mem_nhds hz))
    have h2 : ContDiffAt ℝ ∞ Complex.log (w (χ.symm z)) :=
      (Complex.contDiffAt_log (n := ∞) (hw _)).restrict_scalars ℝ
    have h3 : ContDiffAt ℝ ∞ (fun ζ => Complex.log (w (χ.symm ζ))) z :=
      ContDiffAt.comp (g := Complex.log) z h2 h1
    exact ((imCLM.contDiff.contDiffAt.comp z h3).div_const _).contDiffWithinAt
  have hfe : ∀ y, Twist.e (f y) = w y := fun y => by
    have h1 := Complex.norm_mul_exp_arg_mul_I (w y)
    rw [hwn, ofReal_one, one_mul] at h1
    conv_rhs => rw [← h1]
    simp only [Twist.e, f, Complex.log_im]
    congr 3
    field_simp
  refine ⟨f, hf, fun χ hχ z hz => ?_⟩
  have h1 : DifferentiableAt ℝ (fun ζ => f (χ.symm ζ)) z :=
    ((hf χ hχ).contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp)
  have h2 := Twist.dbarC_e h1
  have h3 : (fun ζ => Twist.e (f (χ.symm ζ))) = fun ζ => conj (G q₀) * G (χ.symm ζ) := funext fun ζ => hfe _
  rw [h3, dbarC_mul (differentiableAt_const _) (h.differentiableAt hχ hz), dbarC_const, h.2.2 χ hχ z hz,
    hfe] at h2
  have h4 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have h5 : w (χ.symm z) ≠ 0 := by
    rw [← norm_ne_zero_iff, hwn]
    exact one_ne_zero
  refine mul_left_cancel₀ h4 (mul_right_cancel₀ h5 ?_)
  rw [← h2]
  simp only [w]
  ring

/-- The periods of an exact form vanish. -/
theorem periods_zero (R : RefSurface) {κ : Fin R.g ⊕ Fin R.g → ℝ} {f : R.X → ℝ}
    (h : IsDiff (∑ l, κ l • R.basis.e l) f) : κ = 0 := by
  have h1 : ∀ b, ∑ l, κ l * pairing R.h R.area (R.basis.e l) b = 0 := fun b => by
    have h2 := HigherGenus.pairing_exact R h b
    rw [HigherGenus.pairing_sum_left] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun l _ => (HigherGenus.pairing_smul_left R _ _ _).symm
  funext l
  rcases l with i | i
  · have h2 := h1 (R.basis.e (.inr i))
    rw [Fintype.sum_sum_type] at h2
    simpa [R.basis.ab, R.basis.bb] using h2
  · have h2 := h1 (R.basis.e (.inl i))
    rw [Fintype.sum_sum_type] at h2
    have h3 : ∀ j, pairing R.h R.area (R.basis.e (.inr j)) (R.basis.e (.inl i)) = -(if i = j then 1 else 0) :=
      fun j => by rw [HigherGenus.pairing_swap, R.basis.ab]
    simpa [R.basis.aa, h3] using h2

/-- **The integral periods are isolated.** -/
theorem exists_isolated (R : RefSurface) : ∃ δ : ℝ, 0 < δ ∧ ∀ (κ : Fin R.g ⊕ Fin R.g → ℝ) (G : R.X → ℂ),
    IsGauge (∑ l, κ l • R.basis.e l) G → ‖κ‖ < δ → κ = 0 := by
  obtain ⟨q₀⟩ := (inferInstance : Nonempty R.X)
  obtain ⟨C, hC, H⟩ := gauge_osc R.basis.e q₀
  refine ⟨(C + 1)⁻¹, by positivity, fun κ G hG hκ => ?_⟩
  obtain ⟨f, hf⟩ := isDiff_of_small (q₀ := q₀) hG fun y => by
    refine (H κ G hG y).trans_lt ?_
    rw [← one_div, lt_div_iff₀ (by positivity)] at hκ
    nlinarith [norm_nonneg κ]
  exact periods_zero R hf

end smallGauge

/-! ### Two families near the same pin -/

section compare

open Ranks

variable {R : RefSurface} {o : R.X} {r : R.X → ℝ}

/-- The change of the coordinate of the pin. -/
def tr (p p' : PointFamily R o r) (z : ℂ) : ℂ := p'.χ (p.χ.symm z)

/-- There is a point different from two given ones. -/
theorem exists_other (x y : R.X) : ∃ q : R.X, q ≠ x ∧ q ≠ y := by
  have h1 : (𝓝[≠] x).NeBot := neBot_punctured (mem_chart_source ℂ x)
  have h2 : ∀ᶠ q in 𝓝[≠] x, q ≠ y := by
    by_cases hxy : x = y
    · subst hxy
      exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hxy)
  obtain ⟨q, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
  exact ⟨q, h4, h3⟩

/-- For two families at the same point the functions differ by a factor, and by a gauge of the difference of
the periods. -/
theorem exists_factor (p p' : PointFamily R o r) {z : ℂ} (hz : z ∈ p.χ.target)
    (hz' : p.χ.symm z ∈ p'.χ.source) : ∃ (c : ℂ) (G : R.X → ℂ), c ≠ 0 ∧
      IsGauge (∑ l, (p'.β (tr p p' z) - p.β z) l • R.basis.e l) G ∧
      ∀ y, y ≠ o → p'.n (tr p p' z) y = c * G y * p.n z y := by
  have h1 : tr p p' z ∈ p'.χ.target := p'.χ.map_source hz'
  have h2 := p.div z hz
  have h3 := p'.div _ h1
  rw [show p'.χ.symm (tr p p' z) = p.χ.symm z from p'.χ.left_inv hz'] at h3
  obtain ⟨c, G, hc, hG, h4⟩ := h2.unique h3
  refine ⟨c, G, hc, ?_, fun y hy => ?_⟩
  · have h5 : ∑ l, p'.β (tr p p' z) l • R.basis.e l - ∑ l, p.β z l • R.basis.e l =
        ∑ l, (p'.β (tr p p' z) - p.β z) l • R.basis.e l := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => (sub_smul _ _ _).symm
    rw [h5] at hG
    exact hG
  · rw [p'.n_eq _ h1 y hy, p.n_eq _ hz y hy, h4 y hy]
    ring

theorem n_ne (hr : IsPoleWeight o r) (p : PointFamily R o r) {z : ℂ} (hz : z ∈ p.χ.target) {y : R.X}
    (hy : y ≠ o) (hy' : y ≠ p.χ.symm z) : p.n z y ≠ 0 := by
  rw [p.n_eq z hz y hy]
  exact mul_ne_zero (ofReal_ne_zero.2 (hr.2.1 y hy).ne') (m_ne hz hy hy')

/-- **The comparison of two families near the same pin**: the periods differ by a constant, the functions by
one fixed gauge and by a smooth factor. -/
theorem exists_compare (hr : IsPoleWeight o r) (p p' : PointFamily R o r) {z₀ : ℂ} (hz₀ : z₀ ∈ p.χ.target)
    (hz₀' : p.χ.symm z₀ ∈ p'.χ.source) : ∃ (κ : Fin R.g ⊕ Fin R.g → ℝ) (G : R.X → ℂ) (lam : ℂ → ℂ),
      IsGauge (∑ l, κ l • R.basis.e l) G ∧ lam z₀ ≠ 0 ∧ ContDiffAt ℝ ∞ lam z₀ ∧
      ∀ᶠ z in 𝓝 z₀, p'.β (tr p p' z) - p.β z = κ ∧
        ∀ y, y ≠ o → p'.n (tr p p' z) y = lam z * G y * p.n z y := by
  obtain ⟨δ, hδ, hiso⟩ := exists_isolated R
  -- the good points
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ p.χ.target ∧ p.χ.symm z ∈ p'.χ.source :=
    (p.χ.symm.isOpen_inter_preimage p'.χ.open_source).mem_nhds ⟨hz₀, hz₀'⟩
  have han : AnalyticAt ℂ (tr p p') z₀ := by
    have h1 := trans_analyticAt p.hol p'.hol (p.χ.map_target hz₀) hz₀'
    rwa [p.χ.right_inv hz₀] at h1
  have htr : ContDiffAt ℝ ∞ (tr p p') z₀ := (han.contDiffAt (n := ∞)).restrict_scalars ℝ
  have ht₀ : tr p p' z₀ ∈ p'.χ.target := p'.χ.map_source hz₀'
  -- the periods are locally constant
  obtain ⟨c₀, G, hc₀, hG, hn₀⟩ := exists_factor p p' hz₀ hz₀'
  set κ : Fin R.g ⊕ Fin R.g → ℝ := p'.β (tr p p' z₀) - p.β z₀ with hκ
  have hβ : ContinuousAt (fun z => p'.β (tr p p' z) - p.β z) z₀ := by
    refine ContinuousAt.sub ?_ (p.β_smooth.continuousOn.continuousAt (p.χ.open_target.mem_nhds hz₀))
    exact ContinuousAt.comp (g := p'.β) (p'.β_smooth.continuousOn.continuousAt
      (p'.χ.open_target.mem_nhds ht₀)) htr.continuousAt
  have hκc : ∀ᶠ z in 𝓝 z₀, p'.β (tr p p' z) - p.β z = κ := by
    filter_upwards [hev, Metric.tendsto_nhds.1 hβ.tendsto δ hδ] with z hz hzδ
    obtain ⟨c, G', -, hG', -⟩ := exists_factor p p' hz.1 hz.2
    have h1 := hG'.add hG.neg
    have h2 : ∑ l, (p'.β (tr p p' z) - p.β z) l • R.basis.e l + -∑ l, κ l • R.basis.e l =
        ∑ l, (p'.β (tr p p' z) - p.β z - κ) l • R.basis.e l := by
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => (sub_smul _ _ _).symm
    rw [h2] at h1
    exact sub_eq_zero.1 (hiso _ _ h1 (by rwa [dist_eq_norm] at hzδ))
  -- a point where the functions do not vanish
  obtain ⟨q, hqo, hqx⟩ := exists_other o (p.χ.symm z₀)
  have hq : ∀ᶠ z in 𝓝 z₀, q ≠ p.χ.symm z :=
    ((p.χ.symm.continuousAt hz₀).eventually_ne hqx.symm).mono fun z hz => Ne.symm hz
  let lam : ℂ → ℂ := fun z => p'.n (tr p p' z) q * (G q * p.n z q)⁻¹
  have hGq : G q ≠ 0 := hG.ne_zero q
  have hmain : ∀ᶠ z in 𝓝 z₀, lam z ≠ 0 ∧ ∀ y, y ≠ o → p'.n (tr p p' z) y = lam z * G y * p.n z y := by
    filter_upwards [hev, hκc, hq] with z hz hzκ hzq
    obtain ⟨c, G', hc, hG', hn⟩ := exists_factor p p' hz.1 hz.2
    rw [hzκ] at hG'
    have h1 := gauge_unique hG hG' q
    have h2 : p.n z q ≠ 0 := n_ne hr p hz.1 hqo hzq
    have h3 : lam z = c * (G' q * conj (G q)) := by
      have h4 : conj (G q) = (G q)⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_
        rw [mul_comm, mul_conj, normSq_eq_norm_sq, hG.1]
        simp
      simp only [lam]
      rw [hn q hqo, h4]
      field_simp
    refine ⟨?_, fun y hy => ?_⟩
    · rw [h3]
      exact mul_ne_zero hc (mul_ne_zero (hG'.ne_zero q) ((map_ne_zero _).2 hGq))
    · rw [h3, hn y hy, h1 y]
      ring
  refine ⟨κ, G, lam, hG, hmain.self_of_nhds.1, ?_, hκc.and (hmain.mono fun z hz => hz.2)⟩
  have h1 : ContDiffAt ℝ ∞ (fun z => p'.n (tr p p' z)) z₀ :=
    ContDiffAt.comp (g := p'.n) z₀ (p'.n_smooth.contDiffAt (p'.χ.open_target.mem_nhds ht₀)) htr
  have h2 : ContDiffAt ℝ ∞ p.n z₀ := p.n_smooth.contDiffAt (p.χ.open_target.mem_nhds hz₀)
  have h3 : ContDiff ℝ ∞ (ev q : Bdd R.X → ℂ) := (ev q).contDiff.restrict_scalars ℝ
  exact (h3.contDiffAt.comp z₀ h1).mul ((contDiffAt_const.mul (h3.contDiffAt.comp z₀ h2)).inv
    (mul_ne_zero hGq (n_ne hr p hz₀ hqo hqx)))

/-! ### The connection form -/

theorem area_finite (R : RefSurface) : IsFiniteMeasure R.area := R.h.finite_area R.isArea

/-- The derivative of a family of measurable functions is measurable. -/
theorem fderiv_measurable (hr : IsPoleWeight o r) (p : PointFamily R o r) {z : ℂ} (hz : z ∈ p.χ.target)
    (ξ : ℂ) : (fderiv ℝ p.n z ξ : Bdd R.X) ∈ Meas R.X := by
  classical
  let g : ℂ → Meas R.X := fun w => if h : p.n w ∈ Meas R.X then ⟨p.n w, h⟩ else 0
  let j : Meas R.X →ₗᵢ[ℝ] Bdd R.X := ⟨(Meas R.X).subtype.restrictScalars ℝ, fun _ => rfl⟩
  have h1 : (fun w => j (g w)) =ᶠ[𝓝 z] p.n := by
    filter_upwards [p.χ.open_target.mem_nhds hz] with w hw
    have h2 := n_measurable hr hw
    change ((g w : Meas R.X) : Bdd R.X) = p.n w
    simp only [g, dite_eq_left h2]
  have h2 : HasFDerivAt p.n (fderiv ℝ p.n z) z :=
    ((p.n_smooth.contDiffAt (p.χ.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨D', -, h3⟩ := hasFDerivAt_of_isometry j (h2.congr_of_eventuallyEq h1)
  rw [← h3]
  exact (D' ξ).2

theorem integrable_bdd {g g' : Bdd R.X} (h : g ∈ Meas R.X) (h' : g' ∈ Meas R.X) :
    Integrable (fun y => conj (g y) * g' y) R.area := by
  have := area_finite R
  refine Integrable.of_bound (C := ‖g‖ * ‖g'‖) ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact ((continuous_conj.measurable.comp h).mul h').aestronglyMeasurable
  · rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (norm_apply_le g y) (norm_apply_le g' y) (norm_nonneg _) (norm_nonneg _)

theorem normSq_integral (g : Bdd R.X) :
    ∫ y, conj (g y) * g y ∂R.area = ((∫ y, ‖g y‖ ^ 2 ∂R.area : ℝ) : ℂ) := by
  refine Eq.trans ?_ (integral_ofReal (μ := R.area) (𝕜 := ℂ) (f := fun y => ‖g y‖ ^ 2))
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change conj (g y : ℂ) * (g y : ℂ) = ((‖(g y : ℂ)‖ ^ 2 : ℝ) : ℂ)
  rw [mul_comm, mul_conj, normSq_eq_norm_sq]

/-- The functions of a family do not vanish in `L²`. -/
theorem norm_integral_ne (hr : IsPoleWeight o r) (p : PointFamily R o r) {z : ℂ} (hz : z ∈ p.χ.target) :
    ∫ y, ‖p.n z y‖ ^ 2 ∂R.area ≠ 0 := by
  have := area_finite R
  intro h0
  have hm := n_measurable hr hz
  have hint : Integrable (fun y => ‖p.n z y‖ ^ 2) R.area := by
    refine Integrable.of_bound (C := ‖p.n z‖ ^ 2)
      ((Measurable.norm hm).pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le _ y) 2
  have h1 := (integral_eq_zero_iff_of_nonneg (fun y => by positivity) hint).1 h0
  have h2 : ∀ᵐ y ∂R.area, y ∉ ({o, p.χ.symm z} : Set R.X) := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [← biUnion_of_singleton ({o, p.χ.symm z} : Set R.X)]
    exact (measure_biUnion_null_iff (toFinite _).countable).2 fun x _ => area_singleton R.isArea x
  have h3 : ∀ᵐ y ∂R.area, False := by
    filter_upwards [h1, h2] with y h3 h4
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h4
    have h5 : ‖p.n z y‖ ^ 2 = 0 := h3
    exact n_ne hr p hz h4.1 h4.2 (norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h5))
  have h4 : R.area = 0 := by
    rw [← ae_eq_bot]
    exact Filter.eventually_false_iff_eq_bot.1 h3
  have h5 := R.area_eq
  rw [h4] at h5
  simp only [Measure.real, Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero] at h5
  have := Real.pi_pos
  linarith

/-- **The change of the connection form.** -/
theorem conn_change (hr : IsPoleWeight o r) (p p' : PointFamily R o r) {z : ℂ} (hz : z ∈ p.χ.target)
    (hz' : p.χ.symm z ∈ p'.χ.source) {G : R.X → ℂ} (hG : ∀ y, ‖G y‖ = 1) {lam : ℂ → ℂ} (hl0 : lam z ≠ 0)
    (hl : DifferentiableAt ℝ lam z)
    (h : ∀ᶠ w in 𝓝 z, ∀ y, y ≠ o → p'.n (tr p p' w) y = lam w * G y * p.n w y) (ξ : ℂ) :
    p'.conn (tr p p' z) (deriv (tr p p') z * ξ) = p.conn z ξ + fderiv ℝ lam z ξ / lam z := by
  have han : AnalyticAt ℂ (tr p p') z := by
    have h1 := trans_analyticAt p.hol p'.hol (p.χ.map_target hz) hz'
    rwa [p.χ.right_inv hz] at h1
  have ht : tr p p' z ∈ p'.χ.target := p'.χ.map_source hz'
  set N : Bdd R.X := fderiv ℝ p.n z ξ with hN
  set N' : Bdd R.X := fderiv ℝ p'.n (tr p p' z) (deriv (tr p p') z * ξ) with hN'
  set μ : ℂ := fderiv ℝ lam z ξ with hμ
  have hd : HasFDerivAt p.n (fderiv ℝ p.n z) z :=
    ((p.n_smooth.contDiffAt (p.χ.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hd' : HasFDerivAt p'.n (fderiv ℝ p'.n (tr p p' z)) (tr p p' z) :=
    ((p'.n_smooth.contDiffAt (p'.χ.open_target.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
  -- the derivative at a point of the surface
  have hpt : ∀ y, y ≠ o → N' y = G y * (μ * p.n z y + lam z * N y) := by
    intro y hy
    have e1 : HasFDerivAt (fun w => p'.n (tr p p' w) y)
        (((ev y : Bdd R.X →L[ℂ] ℂ).restrictScalars ℝ).comp ((fderiv ℝ p'.n (tr p p' z)).comp
          (((ContinuousLinearMap.toSpanSingleton ℂ (deriv (tr p p') z)).restrictScalars ℝ)))) z := by
      have e2 : HasFDerivAt (tr p p')
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (tr p p') z)).restrictScalars ℝ) z :=
        han.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      exact ((ev y : Bdd R.X →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp z (hd'.comp z e2)
    have e3 : HasFDerivAt (fun w => p.n w y)
        (((ev y : Bdd R.X →L[ℂ] ℂ).restrictScalars ℝ).comp (fderiv ℝ p.n z)) z :=
      ((ev y : Bdd R.X →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp z hd
    have e4 := (hl.hasFDerivAt.mul e3).const_mul (G y)
    have e5 : (fun w => p'.n (tr p p' w) y) =ᶠ[𝓝 z] fun w => G y * (lam w * p.n w y) := by
      filter_upwards [h] with w hw
      rw [hw y hy]
      ring
    have e6 := congrArg (fun T : ℂ →L[ℝ] ℂ => T ξ) (e1.unique (e4.congr_of_eventuallyEq e5))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', add_apply,
      smul_apply, smul_eq_mul, ev_apply, ContinuousLinearMap.toSpanSingleton_apply] at e6
    rw [hN', hN, hμ, mul_comm (deriv (tr p p') z) ξ, e6]
    ring
  have h0 := h.self_of_nhds
  have hae : ∀ᵐ y ∂R.area, y ≠ o := measure_eq_zero_iff_ae_notMem.1 (area_singleton R.isArea o)
  have hGG : ∀ y, conj (G y) * G y = 1 := fun y => by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, hG]
    simp
  have hnm := n_measurable hr hz
  have hNm := fderiv_measurable hr p hz ξ
  set J : ℂ := ((∫ y, ‖p.n z y‖ ^ 2 ∂R.area : ℝ) : ℂ) with hJ
  have hJ0 : J ≠ 0 := ofReal_ne_zero.2 (norm_integral_ne hr p hz)
  have hll : conj (lam z) ≠ 0 := (map_ne_zero _).2 hl0
  -- the two integrals
  have i1 : ∫ y, conj (p'.n (tr p p' z) y) * N' y ∂R.area =
      conj (lam z) * (lam z * ∫ y, conj (p.n z y) * N y ∂R.area + μ * J) := by
    rw [hJ, ← normSq_integral, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_bdd hnm hNm).const_mul _) ((integrable_bdd hnm hnm).const_mul _),
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    rw [h0 y hy, hpt y hy, map_mul, map_mul]
    linear_combination (conj (lam z) * conj (p.n z y) * (μ * p.n z y + lam z * N y)) * hGG y
  have i2 : ((∫ y, ‖p'.n (tr p p' z) y‖ ^ 2 ∂R.area : ℝ) : ℂ) = conj (lam z) * lam z * J := by
    rw [hJ, ← normSq_integral, ← normSq_integral, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    rw [h0 y hy, map_mul, map_mul]
    linear_combination (conj (lam z) * conj (p.n z y) * lam z * p.n z y) * hGG y
  rw [PointFamily.conn, PointFamily.conn, ← hN', ← hN, i1, i2, ← hJ]
  field_simp

end compare

end PinBundleAux

/-- The description of the ground spaces with `N` electrons and `k` pins by the Laughlin states `V` of one
line, over the fluxes in period coordinates. -/
structure PinBundle {R : RefSurface} {A : ℝ} (M : MagLine R A) {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F) (N k : ℕ) (a : closedForms R.X)
    (o : R.X) (r : R.X → ℝ) where
  F₁ : Type
  [i1 : NormedAddCommGroup F₁]
  [i2 : InnerProductSpace ℂ F₁]
  [i3 : CompleteSpace F₁]
  V : (Fin R.g ⊕ Fin R.g → ℝ) → F₁ →L[ℂ] F₁
  V_smooth : ContDiff ℝ ∞ V
  V_proj : ∀ c, IsStarProjection (V c)
  V_rank : ∀ c, Module.finrank ℂ (LinearMap.range (V c : F₁ →ₗ[ℂ] F₁)) = 3 ^ R.g
  V_chern : ∀ (c₀ : Fin R.g ⊕ Fin R.g → ℝ) (m : ℕ) (J : Fin m × Fin 2 → Fin R.g ⊕ Fin R.g),
    Function.Injective J → ∫ t : Fin m × Fin 2 → ℝ in Icc 0 1,
      chernChar (LinearMap.range (V (c₀ + ∑ q, t q • Pi.single (J q) 1) :
        F₁ →ₗ[ℂ] F₁)).topologicalClosure m (fun q q' =>
          chern V (c₀ + ∑ q, t q • Pi.single (J q) 1) (Pi.single (J q) 1) (Pi.single (J q') 1)) =
      (3 : ℂ) ^ R.g * expForm m (fun q q' => -(1 / 3) * symp (Pi.single (J q) 1) (Pi.single (J q') 1))
  /-- multiplication by the product of the functions for the pins -/
  S : (Fin k → PointFamily R o r) → (Fin k → ℂ) → F₁ →L[ℂ] F
  S_smooth : ∀ p, ContDiffOn ℝ ∞ (S p) (univ.pi fun j => (p j).χ.target)
  S_maps : ∀ p ζ, (∀ j, ζ j ∈ (p j).χ.target) → ∀ (c : Fin R.g ⊕ Fin R.g → ℝ) (ψ : F₁),
    V (c - ∑ j, (p j).β (ζ j)) ψ = ψ → (S p ζ ψ = 0 → ψ = 0) ∧
      S p ζ ψ ∈ M.ground W (a + ∑ l, c l • R.basis.e l) (divisor fun j => (p j).χ.symm (ζ j)) N
  S_onto : ∀ p ζ, (∀ j, ζ j ∈ (p j).χ.target) → ∀ (c : Fin R.g ⊕ Fin R.g → ℝ),
    ∀ φ ∈ M.ground W (a + ∑ l, c l • R.basis.e l) (divisor fun j => (p j).χ.symm (ζ j)) N,
      ∃ ψ, V (c - ∑ j, (p j).β (ζ j)) ψ = ψ ∧ S p ζ ψ = φ
  /-- gauges with integral periods commute with the multiplications -/
  gauge : ∀ (n : Fin R.g ⊕ Fin R.g → ℝ) (G : R.X → ℂ), IsGauge (∑ l, n l • R.basis.e l) G →
    ∃ (Γ₁ : F₁ ≃ₗᵢ[ℂ] F₁) (Γ : F ≃ₗᵢ[ℂ] F), (∀ c ψ, V (c + n) (Γ₁ ψ) = Γ₁ (V c ψ)) ∧
      (∀ p ζ ψ, S p ζ (Γ₁ ψ) = Γ (S p ζ ψ)) ∧ ∀ (c : Fin R.g ⊕ Fin R.g → ℝ) (D : R.X →₀ ℕ) ψ,
        M.P W (a + ∑ l, (c + n) l • R.basis.e l) D N (Γ ψ) =
          Γ (M.P W (a + ∑ l, c l • R.basis.e l) D N ψ)
  /-- two choices of the functions near the same pins -/
  change : ∀ (p p' : Fin k → PointFamily R o r) (ζ₀ : Fin k → ℂ), (∀ j, ζ₀ j ∈ (p j).χ.target) →
    (∀ j, (p j).χ.symm (ζ₀ j) ∈ (p' j).χ.source) →
    ∃ (Γ : F₁ ≃ₗᵢ[ℂ] F₁) (lam : Fin k → ℂ → ℂ),
      (∀ j, lam j (ζ₀ j) ≠ 0 ∧ ContDiffAt ℝ ∞ (lam j) (ζ₀ j)) ∧ ∀ᶠ ζ in 𝓝 ζ₀,
        let ζ' := fun j => (p' j).χ ((p j).χ.symm (ζ j))
        (∀ ψ, S p' ζ' (Γ ψ) = (∏ j, lam j (ζ j)) ^ N • S p ζ ψ) ∧
        (∀ (c : Fin R.g ⊕ Fin R.g → ℝ) ψ,
          V (c - ∑ j, (p' j).β (ζ' j)) (Γ ψ) = Γ (V (c - ∑ j, (p j).β (ζ j)) ψ)) ∧
        ∀ j ξ, (p' j).conn (ζ' j) (deriv (fun z => (p' j).χ ((p j).χ.symm z)) (ζ j) * ξ) =
          (p j).conn (ζ j) ξ + fderiv ℝ (lam j) (ζ j) ξ / lam j (ζ j)

attribute [instance] PinBundle.i1 PinBundle.i2 PinBundle.i3

variable {R : RefSurface} {A : ℝ}

namespace PinBundleAux

/-! ### The second quantization of products -/

section products

variable {E E' F F' : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup E']
  [InnerProductSpace ℂ E'] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F'] [CompleteSpace E] [CompleteSpace E']
  (W : FockRep E F) (W' : FockRep E' F') (N : ℕ) (T : E →L[ℂ] E')

theorem lam_smul (c : ℂ) : SectorLift.lam W W' N (c • T) = c ^ N • SectorLift.lam W W' N T := by
  refine SectorLift.ext_words W (fun ψ hψ => SectorLift.lam_orthogonal W W' N _ hψ)
    (fun ψ hψ => by rw [smul_apply, SectorLift.lam_orthogonal W W' N T hψ, smul_zero]) fun l hl => ?_
  have h1 : l.map (c • T) = (l.map T).map fun f => c • f := by
    rw [List.map_map]
    rfl
  rw [SectorLift.lam_word W W' N _ l hl, h1, SectorLift.word_smul, List.length_map, hl, smul_apply,
    SectorLift.lam_word W W' N T l hl]

theorem lam_comp {V : E ≃ₗᵢ[ℂ] E} {Γ : F ≃ₗᵢ[ℂ] F} (h : W.IsLift V Γ) (ψ : F) :
    SectorLift.lam W W' N T (Γ ψ) = SectorLift.lam W W' N (T ∘L (V : E →L[ℂ] E)) ψ := by
  have h1 : SectorLift.lam W W' N (T ∘L (V : E →L[ℂ] E)) =
      SectorLift.lam W W' N T ∘L (Γ.toContinuousLinearEquiv : F →L[ℂ] F) := by
    refine SectorLift.ext_words W (fun ψ hψ => SectorLift.lam_orthogonal W W' N _ hψ)
      (fun ψ hψ => SectorLift.lam_orthogonal W W' N T (SectorLift.lift_orthogonal W h hψ)) fun l hl => ?_
    refine (SectorLift.lam_word W W' N _ l hl).trans ?_
    change _ = SectorLift.lam W W' N T (Γ (Lift.word W l))
    rw [Lift.lift_word h, SectorLift.lam_word W W' N T _ (by rw [List.length_map, hl]), List.map_map]
    rfl
  exact (congrArg (fun A : F →L[ℂ] F' => A ψ) h1).symm

theorem comp_lam {V : E' ≃ₗᵢ[ℂ] E'} {Γ : F' ≃ₗᵢ[ℂ] F'} (h : W'.IsLift V Γ) (ψ : F) :
    Γ (SectorLift.lam W W' N T ψ) = SectorLift.lam W W' N ((V : E' →L[ℂ] E') ∘L T) ψ := by
  have h1 : SectorLift.lam W W' N ((V : E' →L[ℂ] E') ∘L T) =
      (Γ.toContinuousLinearEquiv : F' →L[ℂ] F') ∘L SectorLift.lam W W' N T := by
    refine SectorLift.ext_words W (fun ψ hψ => SectorLift.lam_orthogonal W W' N _ hψ) (fun ψ hψ => ?_)
      fun l hl => ?_
    · rw [ContinuousLinearMap.comp_apply, SectorLift.lam_orthogonal W W' N T hψ, map_zero]
    · refine (SectorLift.lam_word W W' N _ l hl).trans ?_
      change _ = Γ (SectorLift.lam W W' N T (Lift.word W l))
      rw [SectorLift.lam_word W W' N T l hl, Lift.lift_word h, List.map_map]
      rfl
  exact (congrArg (fun A : F →L[ℂ] F' => A ψ) h1).symm

end products

/-! ### The Laughlin states of the fixed line -/

section fixed

open Ranks

variable {R : RefSurface} {A : ℝ} {M : MagLine R A} {o : R.X} {r : R.X → ℝ} {k : ℕ}
  (Q : Red M.toLineData (Finsupp.single o k)) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] (W : FockRep M.Space F) (N : ℕ) (a : closedForms R.X)

/-- The projections to the Laughlin states of the fixed line. -/
def fixedPlot (c : Fin R.g ⊕ Fin R.g → ℝ) : F →L[ℂ] F :=
  (line Q).P W (a + ∑ l, c l • R.basis.e l) 0 N

theorem fixed_eq (b : closedForms R.X) : (line Q).ground W b 0 N = (line Q).laughlin W b N := by
  have h1 : FiniteDimensional ℂ ((line Q).U b) := finite_line Q b
  have h2 : (line Q).ν.IsOpenPosMeasure := ν_isOpenPos M
  exact Ranks.ground_eq (M := line Q) W N

theorem fixedPlot_eq : fixedPlot Q W N a = (line Q).laughlinPlot W N a R.basis.e := by
  funext c
  simp only [fixedPlot, LineData.P, LineData.laughlinPlot, fixed_eq]

theorem fixed_degree : (line Q).degree R.h R.area = M.L ^ 2 - k := by
  have h1 := Q.deg R.h R.area R.isArea
  rw [Finsupp.degree_single] at h1
  rw [← degree_eq M]
  exact h1

/-- The theorem of Klevtsov and Zvonkine for the fixed line. -/
theorem fixed_KZ (KZ : KlevtsovZvonkine) (hN : 2 * (R.g : ℤ) - 1 < N) (hQ : M.Filled N k) :
    Module.finrank ℂ ((line Q).laughlin W a N) = 3 ^ R.g ∧
      ContDiff ℝ ∞ ((line Q).laughlinPlot W N a R.basis.e) ∧
      ∀ (m : ℕ) (I' : Fin m × Fin 2 → Fin R.g ⊕ Fin R.g), Function.Injective I' →
        ∫ t : Fin m × Fin 2 → ℝ in Icc 0 1,
          chernChar ((line Q).laughlin W (a + ∑ q, t q • R.basis.e (I' q)) N).topologicalClosure m (fun q q' =>
            chern ((line Q).laughlinPlot W N a R.basis.e) (∑ r, t r • Pi.single (I' r) 1)
              (Pi.single (I' q) 1) (Pi.single (I' q') 1)) =
        (3 : ℂ) ^ R.g * expForm m (fun q q' =>
          -(1 / 3) * symp (Pi.single (I' q) 1) (Pi.single (I' q') 1)) := by
  refine (KZ R.X R.h R.area R.isArea R.g R.basis (line Q) (ratio R.h (metr M))
    (ratio_smooth (h := R.h) (h' := metr M)) (fun x => (ratio_pos x).le) ?_
    (area_withDensity R.isArea (ν_isArea M)) N hN F W).1 ?_ a
  · have h1 : {x | ratio R.h (metr M) x = 0} = ∅ := by
      ext x
      simp [(ratio_pos (h := R.h) (h' := metr M) x).ne']
    rw [h1]
    exact finite_empty
  · rw [fixed_degree, hQ]
    ring

variable {W N a}

theorem fixed_finite (hrk : ∀ b, Module.finrank ℂ ((line Q).ground W b 0 N) = 3 ^ R.g) (b : closedForms R.X) :
    FiniteDimensional ℂ ((line Q).ground W b 0 N) :=
  Module.finite_of_finrank_pos (by rw [hrk]; positivity)

theorem fixed_mem (hrk : ∀ b, Module.finrank ℂ ((line Q).ground W b 0 N) = 3 ^ R.g)
    (c : Fin R.g ⊕ Fin R.g → ℝ) (ψ : F) :
    fixedPlot Q W N a c ψ = ψ ↔ ψ ∈ (line Q).ground W (a + ∑ l, c l • R.basis.e l) 0 N := by
  have := fixed_finite Q hrk (a + ∑ l, c l • R.basis.e l)
  exact Protect.mem_ground

theorem fixed_range (hrk : ∀ b, Module.finrank ℂ ((line Q).ground W b 0 N) = 3 ^ R.g)
    (c : Fin R.g ⊕ Fin R.g → ℝ) : LinearMap.range (fixedPlot Q W N a c : F →ₗ[ℂ] F) =
      (line Q).ground W (a + ∑ l, c l • R.basis.e l) 0 N := by
  ext ψ
  rw [← fixed_mem Q hrk]
  constructor
  · rintro ⟨φ, rfl⟩
    exact RangeProj.V_V (FluxCurv.P_proj (line Q) W _ 0 N) φ
  · intro h
    exact ⟨ψ, h⟩

omit [CompleteSpace F] in
theorem chernChar_congr {G G' : Submodule ℂ F} [G.HasOrthogonalProjection] [G'.HasOrthogonalProjection]
    (h : G = G') (m : ℕ) (Φ : Fin m × Fin 2 → Fin m × Fin 2 → F →L[ℂ] F) [CompleteSpace F] :
    chernChar G m Φ = chernChar G' m Φ := by
  subst h
  rfl

theorem flux_single {m : ℕ} (a : closedForms R.X) (c₀ : Fin R.g ⊕ Fin R.g → ℝ)
    (J : Fin m × Fin 2 → Fin R.g ⊕ Fin R.g) (t : Fin m × Fin 2 → ℝ) :
    a + ∑ l, (c₀ + ∑ q, t q • Pi.single (J q) (1 : ℝ) : Fin R.g ⊕ Fin R.g → ℝ) l • R.basis.e l =
      a + ∑ l, c₀ l • R.basis.e l + ∑ q, t q • R.basis.e (J q) := by
  have h1 : ∀ l, (c₀ + ∑ q, t q • Pi.single (J q) (1 : ℝ) : Fin R.g ⊕ Fin R.g → ℝ) l • R.basis.e l =
      c₀ l • R.basis.e l + ∑ q, (if l = J q then t q else 0) • R.basis.e l := by
    intro l
    rw [Pi.add_apply, add_smul, Finset.sum_apply, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_add_distrib, Finset.sum_comm, add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem fixed_chern (KZ : KlevtsovZvonkine) (hN : 2 * (R.g : ℤ) - 1 < N) (hQ : M.Filled N k)
    (hrk : ∀ b, Module.finrank ℂ ((line Q).ground W b 0 N) = 3 ^ R.g)
    (c₀ : Fin R.g ⊕ Fin R.g → ℝ) (m : ℕ) (J : Fin m × Fin 2 → Fin R.g ⊕ Fin R.g) (hJ : Function.Injective J) :
    ∫ t : Fin m × Fin 2 → ℝ in Icc 0 1,
      chernChar (LinearMap.range (fixedPlot Q W N a (c₀ + ∑ q, t q • Pi.single (J q) 1) :
        F →ₗ[ℂ] F)).topologicalClosure m (fun q q' =>
          chern (fixedPlot Q W N a) (c₀ + ∑ q, t q • Pi.single (J q) 1) (Pi.single (J q) 1)
            (Pi.single (J q') 1)) =
      (3 : ℂ) ^ R.g * expForm m (fun q q' => -(1 / 3) * symp (Pi.single (J q) 1) (Pi.single (J q') 1)) := by
  rw [← (fixed_KZ Q W N (a + ∑ l, c₀ l • R.basis.e l) KZ hN hQ).2.2 m J hJ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have h1 : LinearMap.range (fixedPlot Q W N a (c₀ + ∑ q, t q • Pi.single (J q) 1) : F →ₗ[ℂ] F) =
      (line Q).laughlin W (a + ∑ l, c₀ l • R.basis.e l + ∑ q, t q • R.basis.e (J q)) N := by
    rw [fixed_range Q hrk, fixed_eq, flux_single]
  have h2 : (line Q).laughlinPlot W N (a + ∑ l, c₀ l • R.basis.e l) R.basis.e =
      fun c => fixedPlot Q W N a (c₀ + c) := by
    rw [← fixedPlot_eq]
    funext c
    simp only [fixedPlot]
    congr 1
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun l _ => (add_smul _ _ _).symm
  have h3 : ∀ x u v, chern (fun c => fixedPlot Q W N a (c₀ + c)) x u v =
      chern (fixedPlot Q W N a) (c₀ + x) u v := fun x u v => by
    have h4 : fderiv ℝ (fun c => fixedPlot Q W N a (c₀ + c)) x = fderiv ℝ (fixedPlot Q W N a) (c₀ + x) :=
      fderiv_comp_add_left c₀
    simp only [chern, curvature, h4]
  simp only [h2, h3]
  exact chernChar_congr (congrArg _ h1) m _

end fixed

/-! ### The description -/

section main

open Ranks

variable {R : RefSurface} {A : ℝ} {M : MagLine R A} {o : R.X} {r : R.X → ℝ} {k : ℕ}

theorem mulOp_comm (M : MagLine R A) {b : closedForms R.X} {G : R.X → ℂ} (_ : IsGauge b G)
    {V : M.Space ≃ₗᵢ[ℂ] M.Space} (hV : M.IsMul G V) (g : Bdd R.X) :
    mulOp M.ν g ∘L (V : M.Space →L[ℂ] M.Space) = (V : M.Space →L[ℂ] M.Space) ∘L mulOp M.ν g := by
  by_cases hg : g ∈ Meas R.X
  · refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    have h1 := mulOp_isMult M.ν hg (V f)
    have h2 := hV (mulOp M.ν g f)
    filter_upwards [h1, h2, hV f, mulOp_isMult M.ν hg f] with y e1 e2 e3 e4
    refine e1.trans (Eq.trans ?_ e2.symm)
    rw [e3, e4]
    ring
  · have h1 : mulOp M.ν g = 0 := by rw [mulOp, dite_eq_right hg]
    rw [h1, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

theorem sum_flux (a : closedForms R.X) (c : Fin R.g ⊕ Fin R.g → ℝ) (β : Fin k → Fin R.g ⊕ Fin R.g → ℝ) :
    a + ∑ l, (c - ∑ j, β j) l • R.basis.e l + ∑ j, ∑ l, β j l • R.basis.e l = a + ∑ l, c l • R.basis.e l := by
  have h1 : ∀ l, (c - ∑ j, β j) l • R.basis.e l = c l • R.basis.e l - ∑ j, β j l • R.basis.e l := fun l => by
    rw [← Finset.sum_smul, ← Finset.sum_apply]
    exact sub_smul (c l) ((∑ j, β j) l) (R.basis.e l)
  rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_sub_distrib, Finset.sum_comm (f := fun l j => β j l • R.basis.e l)]
  abel

/-- **The description exists.** -/
theorem exists_description (KZ : KlevtsovZvonkine) (M : MagLine R A) (N k : ℕ)
    (hN : 2 * (R.g : ℤ) - 1 < N) (hQ : M.Filled N k) {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F) (a : closedForms R.X) (o : R.X)
    (r : R.X → ℝ) (hr : IsPoleWeight o r) : Nonempty (PinBundle M W N k a o r) := by
  classical
  obtain ⟨Q, C, -, hwt⟩ := exists_red_pow k M.toLineData hr
  let u : Bdd R.X := ⟨dens₀ Q r, dens₀_bdd Q hr hwt⟩
  have hu : ∀ y, u y = dens₀ Q r y := fun y => rfl
  have hum : u ∈ Meas R.X := dens₀_measurable Q hr
  have hopM : M.ν.IsOpenPosMeasure := ν_isOpenPos M
  have hopQ : (line Q).ν.IsOpenPosMeasure := ν_isOpenPos M
  have hrk : ∀ b, Module.finrank ℂ ((line Q).ground W b 0 N) = 3 ^ R.g := fun b => by
    rw [fixed_eq]
    exact (fixed_KZ Q W N b KZ hN hQ).1
  have hrk' : ∀ b (x : Fin k → R.X), Module.finrank ℂ (M.ground W b (divisor x) N) = 3 ^ R.g := fun b x => by
    refine ground_rank KZ R A M N k hN hQ W b _ ?_
    rw [divisor, map_sum]
    simp
  let S : (Fin k → PointFamily R o r) → (Fin k → ℂ) → F →L[ℂ] F := fun p ζ =>
    SectorLift.lam W W N (mulOp M.ν (fac u p ζ))
  have hSinj : ∀ (p : Fin k → PointFamily R o r) ζ, (∀ j, ζ j ∈ (p j).χ.target) → ∀ b, ∀ ψ ∈ (line Q).ground W b 0 N,
      S p ζ ψ = 0 → ψ = 0 := fun p ζ hζ b ψ hψ h =>
    lam_injective W W (mul_injective Q hr hum hu hζ) N hψ.1 h
  have hSmem : ∀ (p : Fin k → PointFamily R o r) ζ, (∀ j, ζ j ∈ (p j).χ.target) → ∀ c : Fin R.g ⊕ Fin R.g → ℝ,
      ∀ ψ ∈ (line Q).ground W (a + ∑ l, (c - ∑ j, (p j).β (ζ j)) l • R.basis.e l) 0 N,
        S p ζ ψ ∈ M.ground W (a + ∑ l, c l • R.basis.e l) (divisor fun j => (p j).χ.symm (ζ j)) N := by
    intro p ζ hζ c ψ hψ
    set b := a + ∑ l, (c - ∑ j, (p j).β (ζ j)) l • R.basis.e l with hb
    have h1 : FiniteDimensional ℂ ((line Q).U b) := finite_line Q b
    have h2 : FiniteDimensional ℂ (M.U (b + ∑ j, ∑ l, (p j).β (ζ j) l • R.basis.e l)) := finite_U M _
    have h3 := lam_ground (M₁ := line Q) (M := M.toLineData) W W (mulOp M.ν (fac u p ζ))
      (zeros_finite (o := o) (p := p) (ζ := ζ)) _ (fun f s hs => mul_rep Q hr hum hu hζ f s hs) hψ
    rwa [hb, sum_flux] at h3
  refine ⟨{
    F₁ := F
    V := fixedPlot Q W N a
    V_smooth := by
      rw [fixedPlot_eq]
      exact (fixed_KZ Q W N a KZ hN hQ).2.1
    V_proj := fun c => FluxCurv.P_proj (line Q) W _ 0 N
    V_rank := fun c => by rw [fixed_range Q hrk, hrk]
    V_chern := fun c₀ m J hJ => fixed_chern Q KZ hN hQ hrk c₀ m J hJ
    S := S
    S_smooth := fun p => (SectorLift.contDiff_lam W W N).comp_contDiffOn
      (contDiffOn_mulOp M.ν (isOpen_set_pi finite_univ fun j _ => (p j).χ.open_target) (fac_smooth u p)
        fun ζ hζ => fac_measurable hr hum fun j => hζ j (mem_univ j))
    S_maps := fun p ζ hζ c ψ hψ => by
      rw [fixed_mem Q hrk] at hψ
      exact ⟨hSinj p ζ hζ _ ψ hψ, hSmem p ζ hζ c ψ hψ⟩
    S_onto := fun p ζ hζ c φ hφ => by
      set b := a + ∑ l, (c - ∑ j, (p j).β (ζ j)) l • R.basis.e l with hb
      have hf₁ := fixed_finite Q hrk b
      have hf₂ : FiniteDimensional ℂ (M.ground W (a + ∑ l, c l • R.basis.e l)
          (divisor fun j => (p j).χ.symm (ζ j)) N) := Module.finite_of_finrank_pos (by rw [hrk']; positivity)
      let T : (line Q).ground W b 0 N →ₗ[ℂ] M.ground W (a + ∑ l, c l • R.basis.e l)
          (divisor fun j => (p j).χ.symm (ζ j)) N :=
        LinearMap.restrict (S p ζ : F →ₗ[ℂ] F) (hSmem p ζ hζ c)
      have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun ψ h =>
        Subtype.ext (hSinj p ζ hζ b ψ ψ.2 (congrArg Subtype.val h))
      obtain ⟨ψ, hψ⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        ((hrk b).trans (hrk' _ _).symm)).1 hT ⟨φ, hφ⟩
      exact ⟨ψ, (fixed_mem Q hrk _ _).2 ψ.2, congrArg Subtype.val hψ⟩
    gauge := fun n G hG => by
      obtain ⟨V, hV⟩ := Protect.exists_isMul M.toLineData hG
      obtain ⟨Γ, hΓ⟩ := W.exists_lift V
      have hflux : ∀ c : Fin R.g ⊕ Fin R.g → ℝ, a + ∑ l, (c + n) l • R.basis.e l =
          a + ∑ l, c l • R.basis.e l + ∑ l, n l • R.basis.e l := fun c => by
        rw [add_assoc, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun l _ => add_smul _ _ _
      refine ⟨Γ, Γ, fun c ψ => ?_, fun p ζ ψ => ?_, fun c D ψ => ?_⟩
      · simp only [fixedPlot]
        rw [hflux]
        exact Protect.P_map (M := line Q) hG hV hΓ 0 N ψ
      · change SectorLift.lam W W N _ (Γ ψ) = Γ (SectorLift.lam W W N _ ψ)
        rw [lam_comp W W N _ hΓ, comp_lam W W N _ hΓ, mulOp_comm M hG hV]
      · rw [hflux]
        exact Protect.P_map hG hV hΓ D N ψ
    change := fun p p' ζ₀ hζ₀ hζ₀' => by
      choose κ G lam hG hl0 hls hev using fun j => exists_compare hr (p j) (p' j) (hζ₀ j) (hζ₀' j)
      have hGG : IsGauge (-∑ j, ∑ l, κ j l • R.basis.e l) fun y => conj (∏ j, G j y) :=
        (IsGauge.sum Finset.univ fun j _ => hG j).neg
      obtain ⟨V, hV⟩ := Protect.exists_isMul M.toLineData hGG
      obtain ⟨Γ, hΓ⟩ := W.exists_lift V
      refine ⟨Γ, lam, fun j => ⟨hl0 j, hls j⟩, ?_⟩
      have hgood : ∀ᶠ ζ in 𝓝 ζ₀, ∀ j, (ζ j ∈ (p j).χ.target ∧ (p j).χ.symm (ζ j) ∈ (p' j).χ.source) ∧
          (lam j (ζ j) ≠ 0 ∧ DifferentiableAt ℝ (lam j) (ζ j)) ∧
          ∀ᶠ z in 𝓝 (ζ j), (p' j).β (tr (p j) (p' j) z) - (p j).β z = κ j ∧
            ∀ y, y ≠ o → (p' j).n (tr (p j) (p' j) z) y = lam j z * G j y * (p j).n z y := by
        refine Filter.eventually_all.2 fun j => ?_
        have e1 : ∀ᶠ z in 𝓝 (ζ₀ j), z ∈ (p j).χ.target ∧ (p j).χ.symm z ∈ (p' j).χ.source :=
          ((p j).χ.symm.isOpen_inter_preimage (p' j).χ.open_source).mem_nhds ⟨hζ₀ j, hζ₀' j⟩
        have e2 : ∀ᶠ z in 𝓝 (ζ₀ j), lam j z ≠ 0 := (hls j).continuousAt.eventually_ne (hl0 j)
        have e3 : ∀ᶠ z in 𝓝 (ζ₀ j), DifferentiableAt ℝ (lam j) z :=
          (((hls j).of_le (m := 1) (by simp)).eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
        have e4 := (e1.and ((e2.and e3).and (hev j).eventually_nhds))
        exact (continuous_apply j).continuousAt.eventually e4
      filter_upwards [hgood] with ζ hζ
      have ht : ∀ j, tr (p j) (p' j) (ζ j) ∈ (p' j).χ.target := fun j => (p' j).χ.map_source (hζ j).1.2
      have hκ : ∀ j, (p' j).β (tr (p j) (p' j) (ζ j)) - (p j).β (ζ j) = κ j := fun j =>
        (hζ j).2.2.self_of_nhds.1
      refine ⟨fun ψ => ?_, fun c ψ => ?_, fun j ξ => ?_⟩
      · have hmul : mulOp M.ν (fac u p' fun j => tr (p j) (p' j) (ζ j)) ∘L (V : M.Space →L[ℂ] M.Space) =
            (∏ j, lam j (ζ j)) • mulOp M.ν (fac u p ζ) := by
          refine ContinuousLinearMap.ext fun f => Lp.ext ?_
          have h1 := mulOp_isMult M.ν (fac_measurable (p := p') hr hum ht) (V f)
          have h2 := mulOp_isMult M.ν (fac_measurable (p := p) hr hum fun j => (hζ j).1.1) f
          filter_upwards [h1, h2, hV f, Lp.coeFn_smul (∏ j, lam j (ζ j)) (mulOp M.ν (fac u p ζ) f),
            ae_notMem M (finite_singleton o)] with y e1 e2 e3 e4 e5
          refine e1.trans (Eq.trans ?_ e4.symm)
          rw [Pi.smul_apply, e2, e3, fac_apply, fac_apply, smul_eq_mul,
            Finset.prod_congr rfl fun j _ => (hζ j).2.2.self_of_nhds.2 y e5, Finset.prod_mul_distrib,
            Finset.prod_mul_distrib]
          have e6 : (∏ j, G j y) * conj (∏ j, G j y) = 1 := by
            rw [mul_conj, normSq_eq_norm_sq, norm_prod, Finset.prod_congr rfl fun j _ => (hG j).1 y]
            simp
          linear_combination (u y * (∏ j, lam j (ζ j)) * (∏ j, (p j).n (ζ j) y) * f y) * e6
        change SectorLift.lam W W N (mulOp M.ν (fac u p' fun j => tr (p j) (p' j) (ζ j))) (Γ ψ) =
          (∏ j, lam j (ζ j)) ^ N • SectorLift.lam W W N (mulOp M.ν (fac u p ζ)) ψ
        rw [lam_comp W W N _ hΓ, hmul, lam_smul, smul_apply]
      · have hflux : a + ∑ l, (c - ∑ j, (p' j).β (tr (p j) (p' j) (ζ j))) l • R.basis.e l =
            a + ∑ l, (c - ∑ j, (p j).β (ζ j)) l • R.basis.e l + -∑ j, ∑ l, κ j l • R.basis.e l := by
          have h1 : c - ∑ j, (p' j).β (tr (p j) (p' j) (ζ j)) = (c - ∑ j, (p j).β (ζ j)) - ∑ j, κ j := by
            rw [← Finset.sum_congr rfl fun j _ => hκ j, Finset.sum_sub_distrib]
            abel
          rw [h1]
          have h2 := sum_flux a (c - ∑ j, (p j).β (ζ j)) κ
          rw [← h2]
          abel
        change fixedPlot Q W N a (c - ∑ j, (p' j).β (tr (p j) (p' j) (ζ j))) (Γ ψ) = _
        simp only [fixedPlot]
        rw [hflux]
        exact Protect.P_map (M := line Q) hGG hV hΓ 0 N ψ
      · exact conn_change hr (p j) (p' j) (hζ j).1.1 (hζ j).1.2 (hG j).1 (hζ j).2.1.1 (hζ j).2.1.2
          ((hζ j).2.2.mono fun z hz => hz.2) ξ }⟩

end main

end PinBundleAux

/-- **The description exists**, for every `N > 2g - 1`. -/
theorem exists_pinBundle (KZ : KlevtsovZvonkine) (M : MagLine R A) (N k : ℕ)
    (hN : 2 * (R.g : ℤ) - 1 < N) (hQ : M.Filled N k) {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F) (a : closedForms R.X) (o : R.X)
    (r : R.X → ℝ) (hr : IsPoleWeight o r) : Nonempty (PinBundle M W N k a o r) :=
  PinBundleAux.exists_description KZ M N k hN hQ W a o r hr

/-- **Joint smoothness** (Proposition 6.1, part 2): the ground projection depends smoothly on the fluxes and
on the ordered pins, also through collisions. -/
theorem PinBundle.smooth {M : MagLine R A} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {W : FockRep M.Space F} {N k : ℕ} {a : closedForms R.X} {o : R.X} {r : R.X → ℝ}
    (hr : IsPoleWeight o r) (B : PinBundle M W N k a o r) (χ : Fin k → OpenPartialHomeomorph R.X ℂ)
    (hχ : ∀ j, HolChart (χ j)) :
    ContDiffOn ℝ ∞ (M.basisPlot W N a χ) (univ ×ˢ univ.pi fun j => (χ j).target) := by
  rintro ⟨c₀, ζ₀⟩ ⟨-, hζ₀⟩
  have hz : ∀ j, ζ₀ j ∈ (χ j).target := fun j => hζ₀ j (mem_univ j)
  choose p hp using fun j => exists_pointFamily R o r hr ((χ j).symm (ζ₀ j))
  refine ContDiffAt.contDiffWithinAt ?_
  -- the coordinates of the pins in the charts of the families
  let q : (Fin k → ℂ) → Fin k → ℂ := fun ζ j => (p j).χ ((χ j).symm (ζ j))
  have hsrc : ∀ j, (χ j).symm (ζ₀ j) ∈ (χ j).source := fun j => (χ j).map_target (hz j)
  have hq : ContDiffAt ℝ ∞ q ζ₀ := by
    refine contDiffAt_pi.2 fun j => ?_
    have h1 : AnalyticAt ℂ ((p j).χ ∘ (χ j).symm) (χ j ((χ j).symm (ζ₀ j))) :=
      trans_analyticAt (hχ j) (p j).hol (hsrc j) (hp j)
    rw [(χ j).right_inv (hz j)] at h1
    have h2 : ContDiffAt ℝ ∞ ((p j).χ ∘ (χ j).symm) (ζ₀ j) := (h1.contDiffAt (n := ∞)).restrict_scalars ℝ
    exact ContDiffAt.comp (g := (p j).χ ∘ (χ j).symm) (f := fun ζ : Fin k → ℂ => ζ j) ζ₀ h2 (by fun_prop)
  have hqt : q ζ₀ ∈ univ.pi fun j => (p j).χ.target := fun j _ => (p j).χ.map_source (hp j)
  have hopen : IsOpen (univ.pi fun j => (p j).χ.target) := isOpen_set_pi finite_univ fun j _ => (p j).χ.open_target
  let S' : (Fin R.g ⊕ Fin R.g → ℝ) × (Fin k → ℂ) → B.F₁ →L[ℂ] F := fun x => B.S p (q x.2)
  let V' : (Fin R.g ⊕ Fin R.g → ℝ) × (Fin k → ℂ) → B.F₁ →L[ℂ] B.F₁ := fun x =>
    B.V (x.1 - ∑ j, (p j).β (q x.2 j))
  have hq2 : ContDiffAt ℝ ∞ (fun x : (Fin R.g ⊕ Fin R.g → ℝ) × (Fin k → ℂ) => q x.2) (c₀, ζ₀) :=
    ContDiffAt.comp (c₀, ζ₀) (f := Prod.snd) (g := q) hq contDiffAt_snd
  have hS : ContDiffAt ℝ ∞ S' (c₀, ζ₀) :=
    ((B.S_smooth p).contDiffAt (hopen.mem_nhds hqt)).comp (c₀, ζ₀) hq2
  have hV : ContDiffAt ℝ ∞ V' (c₀, ζ₀) := by
    refine B.V_smooth.contDiffAt.comp (c₀, ζ₀) (contDiffAt_fst.sub (ContDiffAt.sum fun j _ => ?_))
    have h3 : ContDiffAt ℝ ∞ (p j).β (q ζ₀ j) :=
      (p j).β_smooth.contDiffAt ((p j).χ.open_target.mem_nhds (hqt j (mem_univ j)))
    have h4 : ContDiffAt ℝ ∞ (fun x : (Fin R.g ⊕ Fin R.g → ℝ) × (Fin k → ℂ) => q x.2 j) (c₀, ζ₀) :=
      contDiffAt_pi.1 hq2 j
    exact ContDiffAt.comp (g := (p j).β) (c₀, ζ₀) h3 h4
  -- near the point the ground projection is the projection to the image
  have hgood : ∀ᶠ x in 𝓝 (c₀, ζ₀), ∀ j, x.2 j ∈ (χ j).target ∧ (χ j).symm (x.2 j) ∈ (p j).χ.source := by
    refine Filter.eventually_all.2 fun j => ?_
    have h4 : ContinuousAt (fun x : (Fin R.g ⊕ Fin R.g → ℝ) × (Fin k → ℂ) => x.2 j) (c₀, ζ₀) := by fun_prop
    have h5 : (χ j).symm.source ∩ (χ j).symm ⁻¹' (p j).χ.source ∈ 𝓝 (ζ₀ j) :=
      ((χ j).symm.isOpen_inter_preimage (p j).χ.open_source).mem_nhds ⟨hz j, hp j⟩
    exact h4 h5
  have key : ∀ x : (Fin R.g ⊕ Fin R.g → ℝ) × (Fin k → ℂ),
      (∀ j, x.2 j ∈ (χ j).target ∧ (χ j).symm (x.2 j) ∈ (p j).χ.source) →
      M.basisPlot W N a χ x = RangeProj.proj (S' x) (V' x) ∧ IsUnit (RangeProj.gram (S' x) (V' x)) := by
    rintro ⟨c, ζ⟩ hx
    have h6 : ∀ j, q ζ j ∈ (p j).χ.target := fun j => (p j).χ.map_source (hx j).2
    have h7 : (fun j => (p j).χ.symm (q ζ j)) = fun j => (χ j).symm (ζ j) :=
      funext fun j => (p j).χ.left_inv (hx j).2
    have hm := B.S_maps p (q ζ) h6 c
    have ho := B.S_onto p (q ζ) h6 c
    rw [h7] at hm ho
    have hproj := B.V_proj (c - ∑ j, (p j).β (q ζ j))
    have hfin : FiniteDimensional ℂ (LinearMap.range (B.V (c - ∑ j, (p j).β (q ζ j)) : B.F₁ →ₗ[ℂ] B.F₁)) :=
      Module.finite_of_finrank_pos (by rw [B.V_rank]; positivity)
    have hinj : ∀ ψ, B.V (c - ∑ j, (p j).β (q ζ j)) ψ = ψ → B.S p (q ζ) ψ = 0 → ψ = 0 := fun ψ h =>
      (hm ψ h).1
    refine ⟨?_, RangeProj.isUnit_gram hproj hinj⟩
    set G := M.ground W (a + ∑ l, c l • R.basis.e l) (divisor fun j => (χ j).symm (ζ j)) N with hG
    have hmem : ∀ φ, φ ∈ G ↔ ∃ ψ, B.V (c - ∑ j, (p j).β (q ζ j)) ψ = ψ ∧ B.S p (q ζ) ψ = φ := fun φ =>
      ⟨ho φ, by rintro ⟨ψ, h, rfl⟩; exact (hm ψ h).2⟩
    have hGf : FiniteDimensional ℂ G := by
      have h8 : G ≤ (LinearMap.range (B.V (c - ∑ j, (p j).β (q ζ j)) : B.F₁ →ₗ[ℂ] B.F₁)).map
          (B.S p (q ζ) : B.F₁ →ₗ[ℂ] F) := by
        intro φ hφ
        obtain ⟨ψ, h, rfl⟩ := (hmem φ).1 hφ
        exact ⟨ψ, ⟨ψ, h⟩, rfl⟩
      exact Submodule.finiteDimensional_of_le h8
    have hcl : G.topologicalClosure = G := (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq
    exact RangeProj.proj_eq hproj hinj G.topologicalClosure fun φ => by rw [hcl]; exact hmem φ
  refine (RangeProj.contDiffAt_proj hS hV (key (c₀, ζ₀) fun j => ⟨hz j, hp j⟩).2).congr_of_eventuallyEq ?_
  filter_upwards [hgood] with x hx
  exact (key x hx).1

end LaughlinBerry
