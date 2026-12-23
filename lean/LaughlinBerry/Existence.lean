-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Ranks
public import LaughlinBerry.Poisson
public import LaughlinBerry.Lift

@[expose] public section

/-!
# Magnetic lines exist

On every reference surface there are magnetic lines for every integer `L² = Q ≥ 1`, with the reference
metric itself. So the theorems on the ground spaces speak about a nonempty family for arbitrarily large `L`.

The trivial line is reduced by the divisor `Q · o`, which gives a line of degree `-Q`. The inverse line has
the degree `Q`, and the Poisson equation makes its curvature constant. The Fock representation is the completed
exterior algebra (`Lift.rep`).
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace Laplacian
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

namespace Existence

/-- A measurable choice of one set of a finite cover at every point. -/
theorem exists_choice {X K : Type} [MeasurableSpace X] [Finite K] (S : K → Set X)
    (hS : ∀ k, MeasurableSet (S k)) (hc : ∀ x, ∃ k, x ∈ S k) :
    ∃ j : X → K, (∀ x, x ∈ S (j x)) ∧ ∀ k, MeasurableSet (j ⁻¹' {k}) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin K
  have h (x : X) : ∃ i : Fin n, x ∈ S (e.symm i) ∧ ∀ i' < i, x ∉ S (e.symm i') := by
    obtain ⟨k, hk⟩ := hc x
    obtain ⟨i, hi, hm⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n)) {i | x ∈ S (e.symm i)}
      ⟨e k, by simpa using hk⟩
    exact ⟨i, hi, fun i' h' h'' => hm i' h'' h'⟩
  choose f hf hm using h
  refine ⟨fun x => e.symm (f x), hf, fun k => ?_⟩
  have : (fun x => e.symm (f x)) ⁻¹' {k} = S k ∩ ⋂ i' : Fin n, ⋂ _ : i' < e k, (S (e.symm i'))ᶜ := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff]
    constructor
    · rintro rfl
      exact ⟨hf x, fun i' h => hm x i' (by simpa using h)⟩
    · rintro ⟨h1, h2⟩
      have h3 : f x = e k := by
        rcases lt_trichotomy (f x) (e k) with h | h | h
        · exact absurd (hf x) (h2 _ h)
        · exact h
        · exact absurd (by simpa using h1) (hm x _ h)
      rw [h3, e.symm_apply_apply]
  rw [this]
  exact (hS k).inter (MeasurableSet.iInter fun i' => MeasurableSet.iInter fun _ => (hS _).compl)

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The trivial line, over the discs of a bounded geometry. -/
def triv [MeasurableSpace X] {A : ℝ} {h : SurfMetric X} {μ : Measure X} (B : BoundedGeom A h μ) :
    HolLine X where
  ι := B.K
  chart := B.ch
  chart_hol := B.ch_hol
  cover := fun x => (B.cover x).imp fun _ h => h.1
  g := fun _ _ _ => 1
  g_ne := fun _ _ _ _ => one_ne_zero
  g_hol := fun _ _ => differentiableOn_const _
  cocycle := fun _ _ _ _ _ => one_mul _

/-- The flat metric on the trivial line. -/
def trivWeight [MeasurableSpace X] {A : ℝ} {h : SurfMetric X} {μ : Measure X} (B : BoundedGeom A h μ) :
    (triv B).HermWeight where
  w := fun _ _ => 1
  pos := fun _ _ _ => one_pos
  smooth := fun _ => contDiffOn_const
  change := fun _ _ _ _ => by simp [triv]

lemma mem_of_trans {c c' : OpenPartialHomeomorph X ℂ} {z : ℂ} (hz : z ∈ (c.symm.trans c').source) :
    c.symm z ∈ c.source ∩ c'.source := by
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hz
  exact ⟨c.map_target hz.1, hz.2⟩

/-- The inverse line. -/
def inv (E : HolLine X) : HolLine X where
  ι := E.ι
  chart := E.chart
  chart_hol := E.chart_hol
  cover := E.cover
  g := fun i j x => (E.g i j x)⁻¹
  g_ne := fun i j x hx => inv_ne_zero (E.g_ne i j x hx)
  g_hol := fun i j => (E.g_hol i j).inv fun _ hz => E.g_ne i j _ (mem_of_trans hz)
  cocycle := fun i j k x hx => by rw [← mul_inv, E.cocycle i j k x hx]

/-- The inverse metric times `exp (-u)`. -/
def invWeight {E : HolLine X} (w : E.HermWeight) {u : X → ℝ} (hu : SmoothFun u) :
    (inv E).HermWeight where
  w := fun i x => (w.w i x)⁻¹ * Real.exp (-u x)
  pos := fun i x hx => mul_pos (inv_pos.2 (w.pos i x hx)) (Real.exp_pos _)
  smooth := fun i => ((w.smooth i).inv fun z hz => (w.pos i _ ((E.chart i).map_target hz)).ne').mul
    (hu _ (E.chart_hol i)).neg.exp
  change := fun i j x hx => by
    change (w.w j x)⁻¹ * Real.exp (-u x) = (w.w i x)⁻¹ * Real.exp (-u x) * ‖(E.g i j x)⁻¹‖ ^ 2
    rw [w.change i j x hx, norm_inv, mul_inv, inv_pow]
    ring

/-- The curvature of the inverse line. -/
lemma curv_inv {E : HolLine X} (w : E.HermWeight) {u : X → ℝ} (hu : SmoothFun u) (i : E.ι) {z : ℂ}
    (hz : z ∈ (E.chart i).target) :
    (invWeight w hu).curv i z = -w.curv i z + (1 / 2) * Δ (fun ζ => u ((E.chart i).symm ζ)) z := by
  have h1 : ContDiffAt ℝ 2 (fun ζ => -Real.log (w.w i ((E.chart i).symm ζ))) z :=
    ((((w.smooth i).contDiffAt ((E.chart i).open_target.mem_nhds hz)).log
      (w.pos i _ ((E.chart i).map_target hz)).ne').neg).of_le (by simp)
  have h2 : ContDiffAt ℝ 2 (fun ζ => u ((E.chart i).symm ζ)) z :=
    ((hu _ (E.chart_hol i)).contDiffAt ((E.chart i).open_target.mem_nhds hz)).of_le (by simp)
  have h3 : (fun ζ => -Real.log ((w.w i ((E.chart i).symm ζ))⁻¹ * Real.exp (-u ((E.chart i).symm ζ))))
      =ᶠ[𝓝 z] (fun ζ => (-1 : ℝ) • -Real.log (w.w i ((E.chart i).symm ζ))) +
        fun ζ => u ((E.chart i).symm ζ) := by
    filter_upwards [(E.chart i).open_target.mem_nhds hz] with ζ hζ
    have h4 := (w.pos i _ ((E.chart i).map_target hζ)).ne'
    rw [Real.log_mul (inv_ne_zero h4) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp, Pi.add_apply,
      smul_eq_mul]
    ring
  change (1 / 2) * Δ (fun ζ : ℂ => -Real.log ((w.w i ((E.chart i).symm ζ))⁻¹ *
    Real.exp (-u ((E.chart i).symm ζ)))) z =
      -((1 / 2) * Δ (fun ζ : ℂ => -Real.log (w.w i ((E.chart i).symm ζ))) z) + _
  have h5 : ContDiffAt ℝ 2 (fun ζ => (-1 : ℝ) • -Real.log (w.w i ((E.chart i).symm ζ))) z :=
    h1.const_smul (-1 : ℝ)
  have h6 : Δ (fun ζ : ℂ => (-1 : ℝ) • -Real.log (w.w i ((E.chart i).symm ζ))) z =
      (-1 : ℝ) • Δ (fun ζ : ℂ => -Real.log (w.w i ((E.chart i).symm ζ))) z :=
    InnerProductSpace.laplacian_smul (-1 : ℝ) h1
  rw [(InnerProductSpace.laplacian_congr_nhds h3).eq_of_nhds, h5.laplacian_add h2, h6, smul_eq_mul]
  ring

lemma laplacian_smooth {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (Δ f) U := by
  have h2 := contDiffOn_dC hU (contDiffOn_dbarC hU (ofRealCLM.contDiff.comp_contDiffOn hf))
  refine (reCLM.contDiff.comp_contDiffOn (contDiffOn_const (c := (4 : ℂ)).mul h2)).congr fun z hz => ?_
  have h3 : ContDiffAt ℝ 2 f z := (hf.contDiffAt (hU.mem_nhds hz)).of_le (by simp)
  have h4 : ((Δ f z : ℝ) : ℂ) = 4 * dC (dbarC fun ζ => (f ζ : ℂ)) z := by
    rw [← laplacian_eq_dC_dbarC (contDiffAt_ofReal h3), ← laplacian_ofReal h3]
  exact (ofReal_re _).symm.trans (congrArg re h4)

/-- The curvature divided by the area form is smooth. -/
lemma kap_smooth [MeasurableSpace X] (M : LineData X) (h : SurfMetric X) : SmoothFun (Ranks.kap M h) := by
  refine smoothFun_of_local fun x => ⟨M.E.chart (M.E.idx x), M.E.chart_hol _, M.E.idx_mem x, ?_⟩
  set i := M.E.idx x
  have h1 : ContDiffOn ℝ ∞ (M.w.curv i) (M.E.chart i).target :=
    contDiffOn_const.mul (laplacian_smooth (M.E.chart i).open_target
      (((M.w.smooth i).log fun z hz => (M.w.pos i _ ((M.E.chart i).map_target hz)).ne').neg))
  have h2 := h1.div (h.smooth _ (M.E.chart_hol i)) fun z hz => (h.pos _ (M.E.chart_hol i) z hz).ne'
  have h3 : ContDiffOn ℝ ∞ (fun z => Ranks.kap M h ((M.E.chart i).symm z)) (M.E.chart i).target :=
    h2.congr fun z hz => by
      rw [Ranks.kap_eq ((M.E.chart i).map_target hz), (M.E.chart i).right_inv hz]
      rfl
  exact h3.contDiffAt ((M.E.chart i).open_target.mem_nhds ((M.E.chart i).map_source (M.E.idx_mem x)))

end Existence

open Existence in
/-- **Magnetic lines exist** for every integer `Q = L² ≥ 1`, with one bound `A` of the geometry. -/
theorem exists_magLine (R : RefSurface) :
    ∃ A : ℝ, ∀ Q : ℕ, 0 < Q → ∃ M : MagLine R A, M.L ^ 2 = Q ∧ M.h = R.h := by
  obtain ⟨o⟩ : Nonempty R.X := inferInstance
  obtain ⟨A, ⟨B⟩⟩ := exists_boundedGeom R.h R.isArea
  refine ⟨A, fun Q hQ => ?_⟩
  have : Finite B.K := Finite.of_fintype _
  obtain ⟨j, hj, hjm⟩ := exists_choice (fun k => (B.ch k).source) (fun k => (B.ch k).open_source.measurableSet)
    fun x => (B.cover x).imp fun _ h => h.1
  have hfin : (Set.range j).Finite := Set.toFinite _
  -- the trivial line and its reduction by `Q · o`
  let M₀ : LineData R.X := ⟨triv B, trivWeight B, R.area, j, hj, hjm, hfin⟩
  have hdeg0 : M₀.degree R.h R.area = 0 := by
    have h1 : ∀ i z, M₀.w.curv i z = 0 := fun i z => by
      change (1 / 2) * Δ (fun _ : ℂ => -Real.log 1) z = 0
      rw [PointWeight.laplacian_const_real, mul_zero]
    simp only [LineData.degree, h1, zero_div, integral_zero]
  obtain ⟨Rd⟩ := Ranks.exists_red M₀ (Finsupp.single o Q)
  have hdeg : Rd.M'.degree R.h R.area = -(Q : ℝ) := by
    rw [Rd.deg R.h R.area R.isArea, hdeg0, Finsupp.degree_single, zero_sub]
  have hint : ∫ x, Ranks.kap Rd.M' R.h x ∂R.area = -(Q : ℝ) * (2 * Real.pi) := by
    have h1 : (∫ x, Ranks.kap Rd.M' R.h x ∂R.area) / (2 * Real.pi) = -(Q : ℝ) := hdeg
    rwa [div_eq_iff (by positivity)] at h1
  have hks := kap_smooth Rd.M' R.h
  have : IsFiniteMeasure R.area := R.h.finite_area R.isArea
  -- a potential that makes the curvature of the inverse line constant
  obtain ⟨C, hC⟩ := exists_poisson_surface R.h R.area R.isArea
  have hf : SmoothFun fun x => 2 * ((Q : ℝ) + Ranks.kap Rd.M' R.h x) := fun χ hχ =>
    contDiffOn_const.mul (contDiffOn_const.add (hks χ hχ))
  have hki : Integrable (Ranks.kap Rd.M' R.h) R.area :=
    hks.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨u, hu, -, hΔ, -⟩ := hC _ hf (by
    rw [integral_const_mul, integral_add (integrable_const _) hki, hint, integral_const, R.area_eq, smul_eq_mul]
    ring)
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  have hsq : √(Q : ℝ) ^ 2 = Q := Real.sq_sqrt hQ'.le
  refine ⟨{ E := inv Rd.M'.E
            w := invWeight Rd.M'.w hu
            ν := ENNReal.ofReal (√(Q : ℝ) ^ 2 / (2 * Real.pi)) • R.area
            j := Rd.M'.j
            j_mem := Rd.M'.j_mem
            j_meas := Rd.M'.j_meas
            j_fin := Rd.M'.j_fin
            h := R.h
            area := R.area
            isArea := R.isArea
            area_eq := R.area_eq
            geom := B
            cmp := fun χ hχ z hz => ?_
            L := √(Q : ℝ)
            L_pos := Real.sqrt_pos.2 hQ'
            curv := fun i z hz => ?_
            ν_eq := rfl }, hsq, rfl⟩
  · have h1 := (R.h.pos χ hχ z hz).le
    exact ⟨le_mul_of_one_le_left h1 B.A_one, le_mul_of_one_le_left h1 B.A_one⟩
  · have hz' : z ∈ (Rd.M'.E.chart i).target := hz
    have h1 := R.h.pos _ (Rd.M'.E.chart_hol i) z hz'
    have h2 := Ranks.kap_eq (M := Rd.M') (h := R.h) ((Rd.M'.E.chart i).map_target hz')
    rw [(Rd.M'.E.chart i).right_inv hz', eq_div_iff h1.ne'] at h2
    have h3 : (invWeight Rd.M'.w hu).curv i z = √(Q : ℝ) ^ 2 * R.h.dens (Rd.M'.E.chart i) z := by
      rw [curv_inv Rd.M'.w hu i hz', hΔ _ (Rd.M'.E.chart_hol i) z hz', hsq, ← h2]
      ring
    have h4 : (1 : ℝ) * (√(Q : ℝ) ^ 2 * R.h.dens (Rd.M'.E.chart i) z) = (invWeight Rd.M'.w hu).curv i z := by
      rw [h3, one_mul]
    exact ⟨h4.le, h4.ge⟩

/-- **The setting of the theorems is not empty**: for all numbers `N` of electrons and `k` of pins with
`3 (N + g - 1) + k > 0` there is a magnetic line with this filling, and its one-particle space has a Fock
representation. -/
theorem exists_filled (R : RefSurface) : ∃ A : ℝ, ∀ N k : ℕ, 0 < 3 * ((N : ℤ) + R.g - 1) + k →
    ∃ M : MagLine R A, M.Filled N k ∧ Nonempty (FockRep M.Space (Lift.Hilb M.Space)) := by
  obtain ⟨A, hA⟩ := exists_magLine R
  refine ⟨A, fun N k h => ?_⟩
  obtain ⟨Q, hQ⟩ := Int.eq_ofNat_of_zero_le h.le
  obtain ⟨M, hM, -⟩ := hA Q (by omega)
  refine ⟨M, ?_, ⟨Lift.rep _⟩⟩
  have h1 : (3 * ((N : ℝ) + R.g - 1) + k) = Q := by exact_mod_cast hQ
  rw [MagLine.Filled, hM, h1]

end LaughlinBerry
