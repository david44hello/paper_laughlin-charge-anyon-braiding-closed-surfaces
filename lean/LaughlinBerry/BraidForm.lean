-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Geometry
public import LaughlinBerry.Fock
public import LaughlinDefs
public import LaughlinBerry.Transport

@[expose] public section

/-!
# Braids and approximately closed forms

Real one-forms on `Dⁿ`, for the unit disc `D`, are functions `λ` from `Dⁿ` to the real linear functionals on
`ℂⁿ`. The value of the integral of a symmetric form along a braid is determined by two facts: the form is
closed, up to a small error, away from collisions, and it has the period `p` when one strand goes once
around another one. Then the integral along a braid of exponent `b` is `p b / 2`.

The proof of `braid_integral_small`:

* `curve_le`, `Almost.tri`: Stokes from a base point, for curves and for triangles, by the radial primitive.
* The configurations whose real parts have a given order form a convex cell. `pot` is the integral along the
  segment from a base point of the cell, and `J x y` is its defect along the segment from `x` to `y`. The
  defect is small inside of a cell (`Almost.J_same`), and it does not change under permutations (`J_perm`).
* `Good.half`: a crossing above and a crossing below differ by a full circle, and they are opposite to each
  other by the symmetry of the form. So both are small.
* `Good.move`, `Good.step`: the moves of one strand and of all strands, with any number of crossings.
* `Good.braid`: the braid is divided into short pieces, and the end points are rounded such that the real
  parts have gaps. The constants depend only on the bounds of the braid.
-/

open scoped Topology ComplexConjugate
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinBerry

/-- The exterior derivative of a one-form on two vectors. -/
def extD {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : V → V →L[ℝ] ℝ) (x u v : V) : ℝ :=
  fderiv ℝ l x u v - fderiv ℝ l x v u

/-- The open polydisc. -/
def polydisc (n : ℕ) : Set (Fin n → ℂ) := univ.pi fun _ => Metric.ball 0 1

/-- The configurations in the polydisc of radius `ρ` with mutual distances at least `s`. -/
def separated (n : ℕ) (ρ s : ℝ) : Set (Fin n → ℂ) :=
  {x | (∀ i, ‖x i‖ ≤ ρ) ∧ ∀ i j, i ≠ j → s ≤ ‖x i - x j‖}

/-- The form is invariant under permutations of the points. -/
def SymmForm {n : ℕ} (l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x v : Fin n → ℂ), l (x ∘ σ) (v ∘ σ) = l x v

/-- The integral of the form along the braid. -/
def Braid.integral {n : ℕ} (β : Braid n) (l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, l (fun i => β.x i t) (fun i => deriv (β.x i) t)

/-- The strands of the braid have mutual distances at least `s₀`, moduli at most `ρ₀` and speeds at most
`B`. -/
def Braid.Within {n : ℕ} (β : Braid n) (s₀ ρ₀ B : ℝ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, (fun i => β.x i t) ∈ separated n ρ₀ s₀) ∧
    ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ β.corners → ‖deriv (β.x i) t‖ ≤ B

namespace BraidForm

section Analytic

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The integral of a one-form along the segment from `a` to `b`. -/
def seg (l : V → V →L[ℝ] ℝ) (a b : V) : ℝ := ∫ t in (0 : ℝ)..1, l (a + t • (b - a)) (b - a)

theorem seg_self (l : V → V →L[ℝ] ℝ) (a : V) : seg l a a = 0 := by simp [seg]

theorem seg_symm (l : V → V →L[ℝ] ℝ) (a b : V) : seg l b a = -seg l a b := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun t => l (a + t • (b - a)) (b - a)) 1
  rw [seg, seg]
  simp only [sub_self, sub_zero] at h
  rw [← h, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h1 : a + (1 - t) • (b - a) = b + t • (a - b) := by module
  have h2 : a - b = -(b - a) := by abel
  simp only [h1]
  conv_lhs => rw [h2]
  rw [map_neg, h2]

theorem extD_add_left {l : V → V →L[ℝ] ℝ} (x u u' v : V) :
    extD l x (u + u') v = extD l x u v + extD l x u' v := by
  simp only [extD, map_add, add_apply]; ring

theorem extD_smul (l : V → V →L[ℝ] ℝ) (x u v : V) (r r' : ℝ) :
    extD l x (r • u) (r' • v) = r * r' * extD l x u v := by
  simp only [extD, map_smul, smul_apply, smul_eq_mul]; ring

theorem extD_le {l : V → V →L[ℝ] ℝ} {x : V} {ε : ℝ}
    (h : ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → |extD l x u v| ≤ ε) (u v : V) :
    |extD l x u v| ≤ ε * ‖u‖ * ‖v‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [extD]
  rcases eq_or_ne v 0 with rfl | hv
  · simp [extD]
  have hu' := norm_pos_iff.2 hu
  have hv' := norm_pos_iff.2 hv
  have h1 := h (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu'.ne'])
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne'])
  rw [extD_smul, abs_mul, abs_of_pos (by positivity)] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ‖u‖ * ‖v‖ by positivity)
  calc |extD l x u v| = ‖u‖ * ‖v‖ * (‖u‖⁻¹ * ‖v‖⁻¹ * |extD l x u v|) := by field_simp
    _ ≤ _ := h2
    _ = _ := by ring

/-- The derivative of the integrand of `seg`. -/
def radG (l : V → V →L[ℝ] ℝ) (c z : V) (t : ℝ) : V →L[ℝ] ℝ :=
  t • (fderiv ℝ l (c + t • (z - c))).flip (z - c) + l (c + t • (z - c))

theorem radG_apply (l : V → V →L[ℝ] ℝ) (c z : V) (t : ℝ) (v : V) :
    radG l c z t v = t * fderiv ℝ l (c + t • (z - c)) v (z - c) + l (c + t • (z - c)) v := rfl

theorem hasFDerivAt_radG {l : V → V →L[ℝ] ℝ} {O : Set V} (hO : IsOpen O) (hl : ContDiffOn ℝ 1 l O)
    {c z : V} {t : ℝ} (h : c + t • (z - c) ∈ O) :
    HasFDerivAt (fun z => l (c + t • (z - c)) (z - c)) (radG l c z t) z := by
  have h1 : HasFDerivAt l (fderiv ℝ l (c + t • (z - c))) (c + t • (z - c)) :=
    ((hl.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds h)).hasFDerivAt
  have h2 : HasFDerivAt (fun z : V => c + t • (z - c)) (t • ContinuousLinearMap.id ℝ V) z :=
    (((hasFDerivAt_id z).sub_const c).const_smul t).const_add c
  have h3 := (h1.comp z h2).clm_apply ((hasFDerivAt_id z).sub_const c)
  refine h3.congr_fderiv ?_
  ext v
  rw [radG_apply]
  simp
  ring

theorem radG_nhds {l : V → V →L[ℝ] ℝ} {O : Set V} (hO : IsOpen O) (hl : ContDiffOn ℝ 1 l O)
    {c y : V} (hc : ∀ t ∈ Icc (0 : ℝ) 1, c + t • (y - c) ∈ O) :
    ∃ U ∈ 𝓝 y, ∃ M : ℝ, (∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, c + t • (z - c) ∈ O ∧ ‖radG l c z t‖ ≤ M) ∧
      ∀ z ∈ U, ContinuousOn (radG l c z) (Icc 0 1) := by
  set p : V × ℝ → V := fun z => c + z.2 • (z.1 - c) with hp
  have hpc : Continuous p := by fun_prop
  have hW : IsOpen (p ⁻¹' O) := hO.preimage hpc
  have hlc : ContinuousOn (fun z => l (p z)) (p ⁻¹' O) :=
    hl.continuousOn.comp hpc.continuousOn fun z hz => hz
  have hdc : ContinuousOn (fun z => fderiv ℝ l (p z)) (p ⁻¹' O) :=
    (hl.continuousOn_fderiv_of_isOpen hO le_rfl).comp hpc.continuousOn fun z hz => hz
  have hGc : ContinuousOn (fun z : V × ℝ => radG l c z.1 z.2) (p ⁻¹' O) := by
    have h1 : ContinuousOn (fun z => (fderiv ℝ l (p z)).flip) (p ⁻¹' O) :=
      (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).continuous.comp_continuousOn hdc
    exact (continuous_snd.continuousOn.smul
      (h1.clm_apply (by fun_prop : Continuous fun z : V × ℝ => z.1 - c).continuousOn)).add hlc
  have hsub : ({y} : Set V) ×ˢ Icc (0 : ℝ) 1 ⊆ p ⁻¹' O := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    rw [mem_singleton_iff] at hz
    subst hz
    exact hc t ht
  have hcomp : IsCompact (({y} : Set V) ×ˢ Icc (0 : ℝ) 1) := isCompact_singleton.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hGc.mono hsub)
  have hopen : IsOpen (p ⁻¹' O ∩ (fun z : V × ℝ => ‖radG l c z.1 z.2‖) ⁻¹' Iio (M + 1)) :=
    hGc.norm.isOpen_inter_preimage hW isOpen_Iio
  obtain ⟨U, T, hU, -, hyU, hT, hUT⟩ := generalized_tube_lemma (isCompact_singleton (x := y))
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hopen fun z hz =>
      ⟨hsub hz, (hM z hz).trans_lt (lt_add_one M)⟩
  refine ⟨U, hU.mem_nhds (hyU rfl), M + 1, fun z hz t ht => ?_, fun z hz => ?_⟩
  · have := hUT (mk_mem_prod hz (hT ht))
    exact ⟨this.1, (show ‖radG l c z t‖ < M + 1 from this.2).le⟩
  · exact hGc.comp (by fun_prop : Continuous fun t : ℝ => ((z, t) : V × ℝ)).continuousOn
      fun t ht => (hUT (mk_mem_prod hz (hT ht))).1

theorem hasFDerivAt_seg_aux {l : V → V →L[ℝ] ℝ} {O : Set V} (hO : IsOpen O) (hl : ContDiffOn ℝ 1 l O)
    {c y : V} (hc : ∀ t ∈ Icc (0 : ℝ) 1, c + t • (y - c) ∈ O) :
    HasFDerivAt (seg l c) (∫ t in (0 : ℝ)..1, radG l c y t) y := by
  obtain ⟨U, hU, M, hM, hG⟩ := radG_nhds hO hl hc
  have hyU := mem_of_mem_nhds hU
  have hI : ∀ t ∈ uIoc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
  have huI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hF : ∀ z ∈ U, ContinuousOn (fun t : ℝ => l (c + t • (z - c)) (z - c)) (Icc 0 1) := by
    intro z hz
    exact (hl.continuousOn.comp (by fun_prop : Continuous fun t : ℝ => c + t • (z - c)).continuousOn
      fun t ht => (hM z hz t ht).1).clm_apply continuousOn_const
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun z t => l (c + t • (z - c)) (z - c)) (F' := radG l c) (x₀ := y)
    (a := (0 : ℝ)) (b := 1) (bound := fun _ => M) hU
    (Filter.eventually_of_mem hU fun z hz => by
      rw [uIoc_of_le zero_le_one]
      exact ((hF z hz).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (by
      have := hF y hyU
      rw [← huI] at this
      exact this.intervalIntegrable)
    (by
      rw [uIoc_of_le zero_le_one]
      exact ((hG y hyU).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (Filter.Eventually.of_forall fun t ht z hz => (hM z hz t (hI t ht)).2)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht z hz => hasFDerivAt_radG hO hl (hM z hz t (hI t ht)).1)

theorem radial_ftc {l : V → V →L[ℝ] ℝ} {O : Set V} (hO : IsOpen O) (hl : ContDiffOn ℝ 1 l O)
    {c y : V} (hc : ∀ t ∈ Icc (0 : ℝ) 1, c + t • (y - c) ∈ O) (v : V) :
    ContinuousOn (fun t : ℝ => l (c + t • (y - c)) v + t * fderiv ℝ l (c + t • (y - c)) (y - c) v)
      (Icc 0 1) ∧
    ∫ t in (0 : ℝ)..1, (l (c + t • (y - c)) v + t * fderiv ℝ l (c + t • (y - c)) (y - c) v) = l y v := by
  have huI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hyv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t * l (c + t • (y - c)) v)
      (l (c + t • (y - c)) v + t * fderiv ℝ l (c + t • (y - c)) (y - c) v) t := by
    intro t ht
    have h1 : HasFDerivAt l (fderiv ℝ l (c + t • (y - c))) (c + t • (y - c)) :=
      ((hl.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds (hc t ht))).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => c + t • (y - c)) (y - c) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - c)).const_add c
    have h3 : HasDerivAt (fun t : ℝ => l (c + t • (y - c)) v)
        (fderiv ℝ l (c + t • (y - c)) (y - c) v) t := by
      have h4 : HasDerivAt (fun t : ℝ => l (c + t • (y - c)))
        (fderiv ℝ l (c + t • (y - c)) (y - c)) t := HasFDerivAt.comp_hasDerivAt t h1 h2
      exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t h4)
    have h5 := (hasDerivAt_id' t).fun_mul h3
    rw [one_mul] at h5
    exact h5
  have hcy : ContinuousOn (fun t : ℝ => c + t • (y - c)) (Icc 0 1) :=
    (by fun_prop : Continuous fun t : ℝ => c + t • (y - c)).continuousOn
  have hyc : ContinuousOn (fun t : ℝ => l (c + t • (y - c)) v +
      t * fderiv ℝ l (c + t • (y - c)) (y - c) v) (Icc 0 1) :=
    ((hl.continuousOn.comp hcy hc).clm_apply continuousOn_const).add (continuousOn_id.mul
      ((((hl.continuousOn_fderiv_of_isOpen hO le_rfl).comp hcy hc).clm_apply
        continuousOn_const).clm_apply continuousOn_const))
  refine ⟨hyc, ?_⟩
  have hyint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t ht => hyv t (huI ▸ ht)) (by rw [← huI] at hyc; exact hyc.intervalIntegrable)
  have hy1 : c + (1 : ℝ) • (y - c) = y := by module
  rw [hyint, one_mul, zero_mul, sub_zero, hy1]

/-- **The radial primitive.** If a one-form is closed up to `ε` along the segment from `c` to `y`, its
integral along the segments from `c` has the form as its derivative at `y`, up to `ε ‖y - c‖`. -/
theorem hasFDerivAt_seg {l : V → V →L[ℝ] ℝ} {O : Set V} (hO : IsOpen O) (hl : ContDiffOn ℝ 1 l O)
    {c y : V} (hc : ∀ t ∈ Icc (0 : ℝ) 1, c + t • (y - c) ∈ O) {ε : ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → |extD l (c + t • (y - c)) u v| ≤ ε) :
    ∃ g : V →L[ℝ] ℝ, HasFDerivAt (seg l c) g y ∧ ∀ v, |g v - l y v| ≤ ε * ‖y - c‖ * ‖v‖ := by
  refine ⟨_, hasFDerivAt_seg_aux hO hl hc, fun v => ?_⟩
  obtain ⟨U, hU, M, hM, hG⟩ := radG_nhds hO hl hc
  have hGc := hG y (mem_of_mem_nhds hU)
  have hI : ∀ t ∈ uIoc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
  have huI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  obtain ⟨hyc, hly⟩ := radial_ftc hO hl hc v
  rw [← huI] at hGc hyc
  have hGv : (∫ t in (0 : ℝ)..1, radG l c y t) v = ∫ t in (0 : ℝ)..1, radG l c y t v :=
    ((ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm hGc.intervalIntegrable).symm
  rw [hGv, ← hly, ← intervalIntegral.integral_sub
    (hGc.clm_apply continuousOn_const).intervalIntegrable hyc.intervalIntegrable]
  have hb : ∀ t ∈ uIoc (0 : ℝ) 1, ‖radG l c y t v - (l (c + t • (y - c)) v +
      t * fderiv ℝ l (c + t • (y - c)) (y - c) v)‖ ≤ ε * ‖y - c‖ * ‖v‖ := by
    intro t ht
    have ht' := hI t ht
    have h1 : radG l c y t v - (l (c + t • (y - c)) v + t * fderiv ℝ l (c + t • (y - c)) (y - c) v) =
        -(t * extD l (c + t • (y - c)) (y - c) v) := by
      rw [radG_apply, extD]
      ring
    rw [h1, norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht'.1]
    have h2 := extD_le (hd t ht') (y - c) v
    calc t * |extD l (c + t • (y - c)) (y - c) v| ≤ 1 * |extD l (c + t • (y - c)) (y - c) v| :=
          mul_le_mul_of_nonneg_right ht'.2 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h2
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa using this

end Analytic

section Curve

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem ae_good (S : Finset ℝ) (a b : ℝ) :
    ∀ᵐ t : ℝ ∂volume, t ∈ uIoc a b → a ≤ b → t ∈ Ioo a b ∧ t ∉ S := by
  have h1 : ∀ᵐ t : ℝ ∂volume, t ∉ ((insert b S : Finset ℝ) : Set ℝ) :=
    (Finset.countable_toSet _).ae_notMem _
  filter_upwards [h1] with t ht htI hab
  rw [uIoc_of_le hab] at htI
  simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe, not_or] at ht
  exact ⟨⟨htI.1, lt_of_le_of_ne htI.2 ht.1⟩, ht.2⟩

theorem intervalIntegrable_form {f : ℝ → V →L[ℝ] ℝ} {γ' : ℝ → V} {a b B : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hm : AEStronglyMeasurable γ' volume) (S : Finset ℝ)
    (hB : ∀ t ∈ Ioo a b, t ∉ S → ‖γ' t‖ ≤ B) :
    IntervalIntegrable (fun t => f t (γ' t)) volume a b := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have h1 : AEStronglyMeasurable f (volume.restrict (uIoc a b)) := by
    rw [uIoc_of_le hab]
    exact (hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h2 : AEStronglyMeasurable (fun t => f t (γ' t)) (volume.restrict (uIoc a b)) :=
    (ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ h1 hm.restrict
  refine (intervalIntegrable_const (c := M * B) (a := a) (b := b)).mono_fun h2 ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_good S a b] with t ht htI
  obtain ⟨h3, h4⟩ := ht htI hab
  have h5 := hM t (Ioo_subset_Icc_self h3)
  exact ((f t).le_of_opNorm_le_of_le h5 (hB t h3 h4)).trans (le_abs_self _)

/-- **Stokes from a base point.** For a curve whose points are joined to `c` by segments along which the
form is closed up to `ε`, the integral along the curve is the difference of the integrals along the segments,
up to `ε` times the length and the diameter. -/
theorem curve_le {l : V → V →L[ℝ] ℝ} {O : Set V} (hO : IsOpen O) (hl : ContDiffOn ℝ 1 l O)
    {c : V} {γ γ' : ℝ → V} {a b B D ε : ℝ} (hab : a ≤ b) (hε : 0 ≤ ε)
    (hγ : ContinuousOn γ (Icc a b)) (S : Finset ℝ)
    (hd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt γ (γ' t) t) (hm : AEStronglyMeasurable γ' volume)
    (hB : ∀ t ∈ Ioo a b, t ∉ S → ‖γ' t‖ ≤ B)
    (hv : ∀ t ∈ Icc a b, ∀ r ∈ Icc (0 : ℝ) 1, c + r • (γ t - c) ∈ O)
    (hcl : ∀ t ∈ Icc a b, ∀ r ∈ Icc (0 : ℝ) 1, ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      |extD l (c + r • (γ t - c)) u v| ≤ ε) (hD : ∀ t ∈ Icc a b, ‖γ t - c‖ ≤ D) :
    |(∫ t in a..b, l (γ t) (γ' t)) - (seg l c (γ b) - seg l c (γ a))| ≤ ε * D * B * (b - a) := by
  have h1 : ∀ t : ℝ, ∃ g : V →L[ℝ] ℝ, t ∈ Icc a b →
      (HasFDerivAt (seg l c) g (γ t) ∧ ∀ v, |g v - l (γ t) v| ≤ ε * ‖γ t - c‖ * ‖v‖) := by
    intro t
    by_cases ht : t ∈ Icc a b
    · obtain ⟨g, hg⟩ := hasFDerivAt_seg hO hl (hv t ht) (hcl t ht)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose g hg using h1
  set G : ℝ → ℝ := fun t => seg l c (γ t) with hG
  have hGc : ContinuousOn G (Icc a b) := fun t ht =>
    (hg t ht).1.continuousAt.comp_continuousWithinAt (hγ t ht)
  have hlγ : ContinuousOn (fun t => l (γ t)) (Icc a b) := by
    refine hl.continuousOn.comp hγ fun t ht => ?_
    have := hv t ht 1 (by simp)
    rwa [one_smul, add_sub_cancel] at this
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hlγ
  have hder : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt G (g t (γ' t)) t := fun t ht htS =>
    (hg t (Ioo_subset_Icc_self ht)).1.comp_hasDerivAt t (hd t ht htS)
  have hdiff : ∀ t ∈ Ioo a b, t ∉ S → |g t (γ' t) - l (γ t) (γ' t)| ≤ ε * D * B := by
    intro t ht htS
    have ht' := Ioo_subset_Icc_self ht
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD t ht')
    refine ((hg t ht').2 _).trans ?_
    gcongr
    · exact hD t ht'
    · exact hB t ht htS
  set f' : ℝ → ℝ := (Ioo a b \ S).indicator (deriv G) with hf'
  have hf'e : ∀ t ∈ Ioo a b, t ∉ S → f' t = g t (γ' t) := fun t ht htS => by
    rw [hf', indicator_of_mem (show t ∈ Ioo a b \ S from ⟨ht, htS⟩), (hder t ht htS).deriv]
  have hf'm : Measurable f' :=
    (measurable_deriv G).indicator (measurableSet_Ioo.diff S.finite_toSet.measurableSet)
  have hint1 : IntervalIntegrable (fun t => l (γ t) (γ' t)) volume a b :=
    intervalIntegrable_form hab hlγ hm S hB
  have hint2 : IntervalIntegrable f' volume a b := by
    refine (intervalIntegrable_const (c := M * B + ε * D * B) (a := a) (b := b)).mono_fun
      hf'm.aestronglyMeasurable ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_good S a b] with t ht htI
    obtain ⟨h3, h4⟩ := ht htI hab
    have h5 := hM t (Ioo_subset_Icc_self h3)
    have h6 := (l (γ t)).le_of_opNorm_le_of_le h5 (hB t h3 h4)
    have h7 := hdiff t h3 h4
    rw [hf'e t h3 h4]
    refine le_trans ?_ (le_abs_self _)
    rw [Real.norm_eq_abs] at h6 ⊢
    calc |g t (γ' t)| = |l (γ t) (γ' t) + (g t (γ' t) - l (γ t) (γ' t))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add h6 h7
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le G f' hab (s := (S : Set ℝ))
    S.countable_toSet hGc (fun t ht => by
      rw [hf'e t ht.1 ht.2]; exact hder t ht.1 ht.2) hint2
  have h8 : seg l c (γ b) - seg l c (γ a) = ∫ t in a..b, f' t := hftc.symm
  rw [h8, ← intervalIntegral.integral_sub hint1 hint2, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := ε * D * B) ?_).trans ?_
  · filter_upwards [ae_good S a b] with t ht htI
    obtain ⟨h3, h4⟩ := ht htI hab
    rw [hf'e t h3 h4, Real.norm_eq_abs, abs_sub_comm]
    exact hdiff t h3 h4
  · rw [abs_of_nonneg (sub_nonneg.2 hab)]

end Curve

section Config

variable {n : ℕ}

theorem isOpen_injective : IsOpen {x : Fin n → ℂ | Function.Injective x} := by
  have h : {x : Fin n → ℂ | Function.Injective x} = ⋂ i, ⋂ j, {x | i ≠ j → x i ≠ x j} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i j hij h' => hij (h h'), fun h i j h' => by_contra fun hij => h i j hij h'⟩
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)

theorem isOpen_polydisc_inj (n : ℕ) : IsOpen (polydisc n ∩ {x : Fin n → ℂ | Function.Injective x}) :=
  (isOpen_set_pi finite_univ fun _ _ => Metric.isOpen_ball).inter isOpen_injective

theorem separated_subset {ρ s : ℝ} (hρ : ρ < 1) (hs : 0 < s) :
    separated n ρ s ⊆ polydisc n ∩ {x | Function.Injective x} := by
  rintro x ⟨h1, h2⟩
  refine ⟨fun i _ => by simpa using (h1 i).trans_lt hρ, fun i j hij => by_contra fun h => ?_⟩
  have := h2 i j h
  simp only [hij, sub_self, norm_zero] at this
  exact absurd this (not_le.2 hs)

/-- The form is closed up to `ε` on the separated configurations. -/
structure Almost (l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ) (ρ s ε : ℝ) : Prop where
  hρ : ρ < 1
  hs : 0 < s
  hε : 0 ≤ ε
  smooth : ContDiffOn ℝ 1 l (polydisc n ∩ {x | Function.Injective x})
  closed : ∀ x ∈ separated n ρ s, ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → |extD l x u v| ≤ ε

/-- For each pair of points there is a direction in which it has the distance at least `s` in both
configurations. So the segment between them is separated. -/
def Vis (ρ s : ℝ) (a b : Fin n → ℂ) : Prop :=
  (∀ k, ‖a k‖ ≤ ρ) ∧ (∀ k, ‖b k‖ ≤ ρ) ∧ ∀ k m, k ≠ m → ∃ e : ℂ, ‖e‖ ≤ 1 ∧
    s ≤ (e * (a k - a m)).re ∧ s ≤ (e * (b k - b m)).re

theorem Vis.mem {ρ s : ℝ} {a b : Fin n → ℂ} (h : Vis ρ s a b) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    a + r • (b - a) ∈ separated n ρ s := by
  obtain ⟨h1, h2, h3⟩ := h
  constructor
  · intro k
    have h4 : (a + r • (b - a)) k = ((1 - r : ℝ) : ℂ) * a k + (r : ℂ) * b k := by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, real_smul]
      push_cast
      ring
    rw [h4]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hr.1,
      Real.norm_of_nonneg (sub_nonneg.2 hr.2)]
    nlinarith [h1 k, h2 k, hr.1, hr.2, mul_le_mul_of_nonneg_left (h1 k) (sub_nonneg.2 hr.2),
      mul_le_mul_of_nonneg_left (h2 k) hr.1]
  · intro k m hkm
    obtain ⟨e, he, h4, h5⟩ := h3 k m hkm
    have h6 : (e * ((a + r • (b - a)) k - (a + r • (b - a)) m)).re =
        (1 - r) * (e * (a k - a m)).re + r * (e * (b k - b m)).re := by
      have : e * ((a + r • (b - a)) k - (a + r • (b - a)) m) =
          ((1 - r : ℝ) : ℂ) * (e * (a k - a m)) + ((r : ℝ) : ℂ) * (e * (b k - b m)) := by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, real_smul]
        push_cast
        ring
      rw [this, add_re, re_ofReal_mul, re_ofReal_mul]
    have h7 : s ≤ (e * ((a + r • (b - a)) k - (a + r • (b - a)) m)).re := by
      rw [h6]
      nlinarith [mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hr.2), mul_le_mul_of_nonneg_left h5 hr.1]
    refine h7.trans ((re_le_norm _).trans ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) he

theorem Almost.curve {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {ρ s ε : ℝ} (h : Almost l ρ s ε)
    {c : Fin n → ℂ} {γ γ' : ℝ → Fin n → ℂ} {a b B : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (S : Finset ℝ)
    (hd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt γ (γ' t) t) (hm : AEStronglyMeasurable γ' volume)
    (hB : ∀ t ∈ Ioo a b, t ∉ S → ‖γ' t‖ ≤ B) (hv : ∀ t ∈ Icc a b, Vis ρ s c (γ t)) :
    |(∫ t in a..b, l (γ t) (γ' t)) - (seg l c (γ b) - seg l c (γ a))| ≤ 2 * ε * B * (b - a) := by
  have h1 := curve_le (isOpen_polydisc_inj n) h.smooth hab h.hε hγ S hd hm hB
    (fun t ht r hr => separated_subset h.hρ h.hs ((hv t ht).mem hr))
    (fun t ht r hr => h.closed _ ((hv t ht).mem hr)) (D := 2) (fun t ht => by
      refine (pi_norm_le_iff_of_nonneg zero_le_two).2 fun k => ?_
      have := (hv t ht).1 k
      have := (hv t ht).2.1 k
      have := h.hρ
      refine (norm_sub_le _ _).trans ?_
      linarith)
  refine h1.trans (le_of_eq ?_)
  ring

/-- For each pair of points there is a direction in which it has the distance at least `s` in all three
configurations. -/
def Tri (ρ s : ℝ) (a b c : Fin n → ℂ) : Prop :=
  (∀ k, ‖a k‖ ≤ ρ ∧ ‖b k‖ ≤ ρ ∧ ‖c k‖ ≤ ρ) ∧ ∀ k m, k ≠ m → ∃ e : ℂ, ‖e‖ ≤ 1 ∧
    s ≤ (e * (a k - a m)).re ∧ s ≤ (e * (b k - b m)).re ∧ s ≤ (e * (c k - c m)).re

/-- **Stokes on a triangle.** -/
theorem Almost.tri {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {ρ s ε : ℝ} (h : Almost l ρ s ε)
    {a b c : Fin n → ℂ} (ht : Tri ρ s a b c) : |seg l a b + seg l b c - seg l a c| ≤ 4 * ε := by
  have h1 := h.curve (c := a) (γ := fun t : ℝ => b + t • (c - b)) (γ' := fun _ => c - b) (a := 0)
    (b := 1) (B := 2) zero_le_one (by fun_prop) ∅
    (fun t _ _ => by simpa using ((hasDerivAt_id t).smul_const (c - b)).const_add b)
    aestronglyMeasurable_const (fun t _ _ => by
      refine (pi_norm_le_iff_of_nonneg zero_le_two).2 fun k => ?_
      have := ht.1 k
      have := h.hρ
      refine (norm_sub_le _ _).trans ?_
      linarith)
    (fun t htI => by
      have hbc : Vis ρ s b c := ⟨fun k => (ht.1 k).2.1, fun k => (ht.1 k).2.2, fun k m hkm => by
        obtain ⟨e, he, -, h2, h3⟩ := ht.2 k m hkm
        exact ⟨e, he, h2, h3⟩⟩
      refine ⟨fun k => (ht.1 k).1, (hbc.mem htI).1, fun k m hkm => ?_⟩
      obtain ⟨e, he, h1, h2, h3⟩ := ht.2 k m hkm
      refine ⟨e, he, h1, ?_⟩
      have : e * ((b + t • (c - b)) k - (b + t • (c - b)) m) =
          ((1 - t : ℝ) : ℂ) * (e * (b k - b m)) + ((t : ℝ) : ℂ) * (e * (c k - c m)) := by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, real_smul]
        push_cast
        ring
      rw [this, add_re, re_ofReal_mul, re_ofReal_mul]
      nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 htI.2),
        mul_le_mul_of_nonneg_left h3 htI.1])
  have h2 : (∫ t in (0 : ℝ)..1, l (b + t • (c - b)) (c - b)) = seg l b c := rfl
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at h1
  rw [h2] at h1
  have h3 : seg l a b + seg l b c - seg l a c = seg l b c - (seg l a c - seg l a b) := by ring
  rw [h3]
  refine h1.trans (le_of_eq ?_)
  ring

theorem seg_perm {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} (h : SymmForm l) (σ : Equiv.Perm (Fin n))
    (a b : Fin n → ℂ) : seg l (a ∘ σ) (b ∘ σ) = seg l a b := by
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact h σ (a + t • (b - a)) (b - a)

end Config

section Cells

variable {n : ℕ}

/-- The number of points to the left of the point `k`. -/
def rk (x : Fin n → ℂ) (k : Fin n) : ℕ := (Finset.univ.filter fun m => (x m).re < (x k).re).card

/-- The base point of the cell of `x`: points on the real axis in the same order from left to right. -/
def basePt (x : Fin n → ℂ) (k : Fin n) : ℂ := ((rk x k / (2 * (n + 1)) : ℝ) : ℂ)

/-- The integral along the segment from the base point of the cell. -/
def pot (l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ) (x : Fin n → ℂ) : ℝ := seg l (basePt x) x

/-- The defect of the potential along the segment from `x` to `y`. -/
def J (l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ) (x y : Fin n → ℂ) : ℝ := pot l x + seg l x y - pot l y

theorem J_symm (l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ) (x y : Fin n → ℂ) : J l y x = -J l x y := by
  rw [J, J, seg_symm]; ring

theorem rk_perm (x : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (k : Fin n) : rk (x ∘ σ) k = rk x (σ k) := by
  rw [rk, rk]
  refine Finset.card_bij (fun m _ => σ m) (fun m hm => by simpa using hm)
    (fun a _ b _ h => σ.injective h) fun m hm => ⟨σ.symm m, by simpa using hm, by simp⟩

theorem pot_perm {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} (h : SymmForm l) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℂ) : pot l (x ∘ σ) = pot l x := by
  have h1 : basePt (x ∘ σ) = basePt x ∘ σ := by
    funext k
    simp only [basePt, rk_perm, Function.comp_apply]
  rw [pot, h1, seg_perm h, pot]

theorem J_perm {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} (h : SymmForm l) (σ : Equiv.Perm (Fin n))
    (x y : Fin n → ℂ) : J l (x ∘ σ) (y ∘ σ) = J l x y := by
  rw [J, J, pot_perm h, pot_perm h, seg_perm h]

/-- The points of the two configurations have the same order from left to right, with gaps at least `s`. -/
def SameCell (s : ℝ) (x y : Fin n → ℂ) : Prop :=
  ∀ k m, k ≠ m → (s ≤ (x k).re - (x m).re ∧ s ≤ (y k).re - (y m).re) ∨
    (s ≤ (x m).re - (x k).re ∧ s ≤ (y m).re - (y k).re)

theorem SameCell.basePt_eq {s : ℝ} (hs : 0 < s) {x y : Fin n → ℂ} (h : SameCell s x y) :
    basePt x = basePt y := by
  funext k
  have : rk x k = rk y k := by
    rw [rk, rk]
    congr 1
    refine Finset.filter_congr fun m _ => ?_
    by_cases hkm : k = m
    · simp [hkm]
    rcases h k m hkm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  rw [basePt, basePt, this]

theorem rk_lt {x : Fin n → ℂ} {k m : Fin n} (h : (x k).re < (x m).re) : rk x k < rk x m := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨k, by simpa using h, by simp⟩
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr.trans h

theorem basePt_gap {s : ℝ} (hsn : s ≤ 1 / (2 * (n + 1))) {x : Fin n → ℂ} {k m : Fin n}
    (h : (x k).re < (x m).re) : s ≤ (basePt x m).re - (basePt x k).re := by
  have h1 : (rk x k : ℝ) + 1 ≤ rk x m := by exact_mod_cast rk_lt h
  rw [basePt, basePt, ofReal_re, ofReal_re, ← sub_div]
  refine hsn.trans ?_
  gcongr
  linarith

theorem basePt_norm (x : Fin n → ℂ) (k : Fin n) : ‖basePt x k‖ ≤ 1 / 2 := by
  have h1 : (rk x k : ℝ) ≤ n := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) fun m => (x m).re < (x k).re
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  rw [basePt, norm_real, Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) two_pos]
  linarith

theorem Almost.J_tri {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {ρ s ε : ℝ} (h : Almost l ρ s ε)
    {a b c : Fin n → ℂ} (ht : Tri ρ s a b c) : |J l a b + J l b c - J l a c| ≤ 4 * ε := by
  have : J l a b + J l b c - J l a c = seg l a b + seg l b c - seg l a c := by
    rw [J, J, J]; ring
  rw [this]
  exact h.tri ht

theorem Almost.J_same {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {ρ s ε : ℝ} (h : Almost l ρ s ε)
    (hρ2 : 1 / 2 ≤ ρ) (hsn : s ≤ 1 / (2 * (n + 1))) {x y : Fin n → ℂ} (hxy : SameCell s x y)
    (hx : ∀ k, ‖x k‖ ≤ ρ) (hy : ∀ k, ‖y k‖ ≤ ρ) : |J l x y| ≤ 4 * ε := by
  have h1 : Tri ρ s (basePt x) x y := by
    refine ⟨fun k => ⟨(basePt_norm x k).trans hρ2, hx k, hy k⟩, fun k m hkm => ?_⟩
    have hs := h.hs
    rcases hxy k m hkm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨1, by simp, ?_, by simpa using h1, by simpa using h2⟩
      simpa using basePt_gap hsn (show (x m).re < (x k).re by linarith)
    · refine ⟨-1, by simp, ?_, by simpa using h1, by simpa using h2⟩
      simpa using basePt_gap hsn (show (x k).re < (x m).re by linarith)
  have h2 := h.tri h1
  rwa [J, pot, pot, ← hxy.basePt_eq h.hs]

/-! ### Two moving points -/

/-- The configuration `q` with the points `i` and `j` moved to `a` and `b`. -/
def cfg (q : Fin n → ℂ) (i j : Fin n) (a b : ℂ) : Fin n → ℂ := fun k =>
  if k = i then a else if k = j then b else q k

/-- The points other than `i` and `j` are outside of the strip `L ≤ re z ≤ R` and have different real
parts. -/
structure Frame (ρ s L R : ℝ) (q : Fin n → ℂ) (i j : Fin n) : Prop where
  hij : i ≠ j
  hq : ∀ k, k ≠ i → k ≠ j → ‖q k‖ ≤ ρ
  hsep : ∀ k m, k ≠ i → k ≠ j → m ≠ i → m ≠ j → k ≠ m → s ≤ |(q k).re - (q m).re|
  hout : ∀ k, k ≠ i → k ≠ j → (q k).re + s ≤ L ∨ R + s ≤ (q k).re

/-- The point `z` is in the strip and in the disc of radius `ρ`. -/
def InStrip (ρ L R : ℝ) (z : ℂ) : Prop := ‖z‖ ≤ ρ ∧ L ≤ z.re ∧ z.re ≤ R

theorem cfg_left (q : Fin n → ℂ) (i j : Fin n) (a b : ℂ) : cfg q i j a b i = a := by simp [cfg]

theorem cfg_right (q : Fin n → ℂ) {i j : Fin n} (h : i ≠ j) (a b : ℂ) : cfg q i j a b j = b := by
  simp [cfg, h.symm]

theorem cfg_other (q : Fin n → ℂ) {i j k : Fin n} (h : k ≠ i) (h' : k ≠ j) (a b : ℂ) :
    cfg q i j a b k = q k := by simp [cfg, h, h']

theorem cfg_swap (q : Fin n → ℂ) {i j : Fin n} (h : i ≠ j) (a b : ℂ) :
    cfg q i j a b ∘ Equiv.swap i j = cfg q i j b a := by
  funext k
  rw [Function.comp_apply]
  rcases eq_or_ne k i with rfl | hi
  · rw [Equiv.swap_apply_left, cfg_left, cfg_right q h]
  rcases eq_or_ne k j with rfl | hj
  · rw [Equiv.swap_apply_right, cfg_left, cfg_right q h]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj, cfg_other q hi hj, cfg_other q hi hj]

theorem Frame.norm_le {ρ s L R : ℝ} {q : Fin n → ℂ} {i j : Fin n} (h : Frame ρ s L R q i j) {a b : ℂ}
    (ha : InStrip ρ L R a) (hb : InStrip ρ L R b) (k : Fin n) : ‖cfg q i j a b k‖ ≤ ρ := by
  rcases eq_or_ne k i with rfl | hi
  · rw [cfg_left]; exact ha.1
  rcases eq_or_ne k j with rfl | hj
  · rw [cfg_right q h.hij]; exact hb.1
  rw [cfg_other q hi hj]; exact h.hq k hi hj

/-- A property of pairs of points that holds in all the configurations. -/
theorem Frame.pairs {ρ s L R : ℝ} {q : Fin n → ℂ} {i j : Fin n} (h : Frame ρ s L R q i j)
    {T : Fin 3 → ℂ × ℂ} (hT : ∀ t, InStrip ρ L R (T t).1 ∧ InStrip ρ L R (T t).2)
    (k m : Fin n) (hkm : k ≠ m) :
    (∀ t, s ≤ (cfg q i j (T t).1 (T t).2 k).re - (cfg q i j (T t).1 (T t).2 m).re) ∨
    (∀ t, s ≤ (cfg q i j (T t).1 (T t).2 m).re - (cfg q i j (T t).1 (T t).2 k).re) ∨
      (k = i ∧ m = j) ∨ (k = j ∧ m = i) := by
  have h1 : ∀ r, r ≠ i → r ≠ j → ∀ z, (z = i ∨ z = j) →
      (∀ t, s ≤ (cfg q i j (T t).1 (T t).2 z).re - (cfg q i j (T t).1 (T t).2 r).re) ∨
      (∀ t, s ≤ (cfg q i j (T t).1 (T t).2 r).re - (cfg q i j (T t).1 (T t).2 z).re) := by
    intro r hri hrj z hz
    have h2 : ∀ t, InStrip ρ L R (cfg q i j (T t).1 (T t).2 z) := by
      intro t
      rcases hz with rfl | rfl
      · rw [cfg_left]; exact (hT t).1
      · rw [cfg_right q h.hij]; exact (hT t).2
    rcases h.hout r hri hrj with h3 | h3
    · left
      intro t
      rw [cfg_other q hri hrj]
      linarith [(h2 t).2.1]
    · right
      intro t
      rw [cfg_other q hri hrj]
      linarith [(h2 t).2.2]
  by_cases hk : k = i ∨ k = j
  · by_cases hm : m = i ∨ m = j
    · right; right
      rcases hk with rfl | rfl <;> rcases hm with rfl | rfl
      · exact absurd rfl hkm
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hkm
    · rw [not_or] at hm
      rcases h1 m hm.1 hm.2 k hk with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
  · rw [not_or] at hk
    by_cases hm : m = i ∨ m = j
    · rcases h1 k hk.1 hk.2 m hm with h2 | h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inl h2
    · rw [not_or] at hm
      have h2 := h.hsep k m hk.1 hk.2 hm.1 hm.2 hkm
      rcases le_abs.1 h2 with h3 | h3
      · left
        intro t
        rwa [cfg_other q hk.1 hk.2, cfg_other q hm.1 hm.2]
      · right; left
        intro t
        rw [cfg_other q hk.1 hk.2, cfg_other q hm.1 hm.2]
        linarith

theorem Frame.tri {ρ s L R : ℝ} {q : Fin n → ℂ} {i j : Fin n} (h : Frame ρ s L R q i j)
    {T : Fin 3 → ℂ × ℂ} (hT : ∀ t, InStrip ρ L R (T t).1 ∧ InStrip ρ L R (T t).2) (α β : ℝ)
    (hαβ : α ^ 2 + β ^ 2 ≤ 1)
    (hw : ∀ t, s ≤ α * ((T t).1.re - (T t).2.re) + β * ((T t).1.im - (T t).2.im)) :
    Tri ρ s (cfg q i j (T 0).1 (T 0).2) (cfg q i j (T 1).1 (T 1).2) (cfg q i j (T 2).1 (T 2).2) := by
  refine ⟨fun k => ⟨h.norm_le (hT 0).1 (hT 0).2 k, h.norm_le (hT 1).1 (hT 1).2 k,
    h.norm_le (hT 2).1 (hT 2).2 k⟩, fun k m hkm => ?_⟩
  suffices h1 : ∃ e : ℂ, ‖e‖ ≤ 1 ∧ ∀ t,
      s ≤ (e * (cfg q i j (T t).1 (T t).2 k - cfg q i j (T t).1 (T t).2 m)).re by
    obtain ⟨e, he, h2⟩ := h1
    exact ⟨e, he, h2 0, h2 1, h2 2⟩
  have hdir : ∀ α β : ℝ, α ^ 2 + β ^ 2 ≤ 1 → ‖(⟨α, -β⟩ : ℂ)‖ ≤ 1 := fun α β h' => by
    rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, normSq_mk]
    nlinarith
  rcases h.pairs hT k m hkm with h2 | h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨1, by simp, fun t => by simpa using h2 t⟩
  · exact ⟨-1, by simp, fun t => by simpa using h2 t⟩
  · refine ⟨⟨α, -β⟩, hdir α β hαβ, fun t => ?_⟩
    rw [cfg_left, cfg_right q h.hij]
    have := hw t
    simp only [mul_re, sub_re, sub_im]
    linarith
  · refine ⟨⟨-α, -(-β)⟩, hdir _ _ (by simpa using hαβ), fun t => ?_⟩
    rw [cfg_left, cfg_right q h.hij]
    have := hw t
    simp only [mul_re, sub_re, sub_im]
    linarith

theorem Frame.same {ρ s L R : ℝ} {q : Fin n → ℂ} {i j : Fin n} (h : Frame ρ s L R q i j)
    {a b a' b' : ℂ} (ha : InStrip ρ L R a) (hb : InStrip ρ L R b) (ha' : InStrip ρ L R a')
    (hb' : InStrip ρ L R b') (hw : (s ≤ a.re - b.re ∧ s ≤ a'.re - b'.re) ∨
      (s ≤ b.re - a.re ∧ s ≤ b'.re - a'.re)) : SameCell s (cfg q i j a b) (cfg q i j a' b') := by
  intro k m hkm
  have h1 := h.pairs (T := ![(a, b), (a', b'), (a, b)]) (by
    intro t
    fin_cases t
    · exact ⟨ha, hb⟩
    · exact ⟨ha', hb'⟩
    · exact ⟨ha, hb⟩) k m hkm
  rcases h1 with h2 | h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨h2 0, h2 1⟩
  · exact Or.inr ⟨h2 0, h2 1⟩
  · simpa only [cfg_left, cfg_right q h.hij] using hw
  · simpa only [cfg_left, cfg_right q h.hij] using hw.symm

end Cells

section Circle

variable {n : ℕ}

theorem exp_turn_re (t : ℝ) : (exp (2 * Real.pi * I * t)).re = Real.cos (2 * Real.pi * t) := by
  rw [show (2 * Real.pi * I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring,
    exp_ofReal_mul_I_re]

theorem exp_turn_im (t : ℝ) : (exp (2 * Real.pi * I * t)).im = Real.sin (2 * Real.pi * t) := by
  rw [show (2 * Real.pi * I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring,
    exp_ofReal_mul_I_im]

theorem exp_turn_norm (t : ℝ) : ‖exp (2 * Real.pi * I * t)‖ = 1 := by
  rw [show (2 * Real.pi * I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

theorem exp_turn_add_one (t : ℝ) : exp (2 * Real.pi * I * (t + 1 : ℝ)) = exp (2 * Real.pi * I * t) := by
  rw [show (2 * Real.pi * I * (t + 1 : ℝ) : ℂ) = 2 * Real.pi * I * t + 2 * Real.pi * I by
    push_cast; ring, exp_periodic]

theorem cos_near {t p : ℝ} (h : |t - p| ≤ 1 / 8) : 1 / 2 ≤ Real.cos (2 * Real.pi * t) *
    Real.cos (2 * Real.pi * p) + Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * p) := by
  rw [← Real.cos_sub, ← Real.cos_abs]
  have hpi := Real.pi_pos
  have h1 : |2 * Real.pi * t - 2 * Real.pi * p| ≤ Real.pi / 3 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    nlinarith
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h1

/-- The strip and the disc contain the ball of radius `2 s` around `c`. -/
structure Room (ρ s L R : ℝ) (c : ℂ) : Prop where
  left : L ≤ c.re - 2 * s
  right : c.re + 2 * s ≤ R
  norm : ‖c‖ + 2 * s ≤ ρ

theorem Room.inStrip {ρ s L R : ℝ} {c : ℂ} (h : Room ρ s L R c) {z : ℂ} (hz : ‖z‖ ≤ 2 * s) :
    InStrip ρ L R (c + z) := by
  have h1 := abs_le.1 ((abs_re_le_norm z).trans hz)
  have h2 := h.left
  have h3 := h.right
  refine ⟨(norm_add_le _ _).trans (by linarith [h.norm]), ?_, ?_⟩ <;> rw [add_re] <;> linarith [h1.1, h1.2]

theorem Room.self {ρ s L R : ℝ} {c : ℂ} (h : Room ρ s L R c) (hs : 0 ≤ s) : InStrip ρ L R c := by
  simpa using h.inStrip (z := 0) (by simpa using hs)

/-- The configuration with the point `i` at the distance `r` from `c` in the direction `t`, and the point
`j` at `c`. -/
def turn (q : Fin n → ℂ) (i j : Fin n) (c : ℂ) (r t : ℝ) : Fin n → ℂ :=
  cfg q i j (c + r * exp (2 * Real.pi * I * t)) c

theorem turn_add_one (q : Fin n → ℂ) (i j : Fin n) (c : ℂ) (r t : ℝ) :
    turn q i j c r (t + 1) = turn q i j c r t := by rw [turn, turn, exp_turn_add_one]

theorem Frame.tri_turn {ρ s L R : ℝ} {q : Fin n → ℂ} {i j : Fin n} (h : Frame ρ s L R q i j) {c : ℂ}
    (hc : Room ρ s L R c) (hs : 0 < s) {t p p' : ℝ} (hp : |t - p| ≤ 1 / 8) (hp' : |t - p'| ≤ 1 / 8) :
    Tri ρ s (turn q i j c (2 * s) p) (turn q i j c s t) (turn q i j c (2 * s) p') := by
  have hn : ∀ t : ℝ, ‖((2 * s : ℝ) : ℂ) * exp (2 * Real.pi * I * t)‖ ≤ 2 * s := fun t => by
    rw [norm_mul, exp_turn_norm, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
  have hn' : ‖(s : ℂ) * exp (2 * Real.pi * I * t)‖ ≤ 2 * s := by
    rw [norm_mul, exp_turn_norm, mul_one, norm_real, Real.norm_of_nonneg hs.le]
    linarith
  have key := h.tri (T := ![(c + ((2 * s : ℝ) : ℂ) * exp (2 * Real.pi * I * p), c),
    (c + s * exp (2 * Real.pi * I * t), c), (c + ((2 * s : ℝ) : ℂ) * exp (2 * Real.pi * I * p'), c)])
    (fun k => by
      fin_cases k
      · exact ⟨hc.inStrip (hn p), hc.self hs.le⟩
      · exact ⟨hc.inStrip hn', hc.self hs.le⟩
      · exact ⟨hc.inStrip (hn p'), hc.self hs.le⟩)
    (Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t)) (Real.cos_sq_add_sin_sq _).le (fun k => by
      fin_cases k
      · have := mul_le_mul_of_nonneg_left (cos_near hp) hs.le
        simp only [Fin.zero_eta, Matrix.cons_val_zero, add_re, add_im, re_ofReal_mul, im_ofReal_mul,
          exp_turn_re, exp_turn_im]
        linarith
      · have := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, add_re, add_im, re_ofReal_mul,
          im_ofReal_mul, exp_turn_re, exp_turn_im]
        nlinarith
      · have := mul_le_mul_of_nonneg_left (cos_near hp') hs.le
        simp only [Fin.reduceFinMk, Matrix.cons_val, add_re, add_im, re_ofReal_mul, im_ofReal_mul,
          exp_turn_re, exp_turn_im]
        linarith)
  exact key

theorem hasDerivAt_turn (q : Fin n → ℂ) (i j : Fin n) (c : ℂ) (r t : ℝ) : HasDerivAt (turn q i j c r)
    (Pi.single i (2 * Real.pi * I * r * exp (2 * Real.pi * I * t))) t := by
  rw [hasDerivAt_pi]
  intro k
  rcases eq_or_ne k i with rfl | hi
  · have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * I * t : ℂ)) (2 * Real.pi * I) t := by
      simpa using (ofRealCLM.hasDerivAt (x := t)).const_mul (2 * Real.pi * I : ℂ)
    have h2 := ((h1.cexp).const_mul (r : ℂ)).const_add c
    rw [Pi.single_eq_same]
    have h3 : (fun t : ℝ => turn q k j c r t k) = fun t : ℝ => c + r * exp (2 * Real.pi * I * t) := by
      funext t
      rw [turn, cfg_left]
    rw [h3]
    convert h2 using 1
    ring
  · rw [Pi.single_eq_of_ne hi]
    have h3 : (fun t : ℝ => turn q i j c r t k) = fun _ => if k = j then c else q k := by
      funext t
      simp [turn, cfg, hi]
    rw [h3]
    exact hasDerivAt_const _ _

theorem norm_single_le (i : Fin n) (z : ℂ) : ‖(Pi.single i z : Fin n → ℂ)‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
  rcases eq_or_ne k i with rfl | hi
  · simp
  · simp [hi]

/-- The integral along a quarter of the circle. -/
theorem Almost.arc {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {ρ s ε L R : ℝ} (h : Almost l ρ s ε)
    {q : Fin n → ℂ} {i j : Fin n} (hq : Frame ρ s L R q i j) {c : ℂ} (hc : Room ρ s L R c) (hs1 : s ≤ 1)
    (p a b : ℝ) (ha : a = p - 1 / 8) (hb : b = p + 1 / 8) :
    |(∫ t in a..b, l (turn q i j c s t) (Pi.single i (2 * Real.pi * I * s * exp (2 * Real.pi * I * t)))) -
      (J l (turn q i j c (2 * s) p) (turn q i j c s b) - J l (turn q i j c (2 * s) p) (turn q i j c s a) +
        pot l (turn q i j c s b) - pot l (turn q i j c s a))| ≤ 4 * ε := by
  have hs := h.hs
  have h1 := h.curve (c := turn q i j c (2 * s) p) (γ := turn q i j c s)
    (γ' := fun t => Pi.single i (2 * Real.pi * I * s * exp (2 * Real.pi * I * t))) (a := a) (b := b)
    (B := 8) (by linarith) (fun t _ => (hasDerivAt_turn q i j c s t).continuousAt.continuousWithinAt) ∅
    (fun t _ _ => hasDerivAt_turn q i j c s t)
    (by
      refine Continuous.aestronglyMeasurable ?_
      exact (continuous_single i).comp (by fun_prop))
    (fun t _ _ => by
      refine (norm_single_le i _).trans ?_
      rw [norm_mul, exp_turn_norm]
      simp only [norm_mul, norm_ofNat, norm_real, norm_I, mul_one]
      rw [Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hs.le]
      nlinarith [Real.pi_pos, Real.pi_lt_four])
    (fun t ht => by
      have hpt : |t - p| ≤ 1 / 8 := by
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      have h2 := hq.tri_turn hc hs hpt hpt
      refine ⟨fun k => (h2.1 k).1, fun k => (h2.1 k).2.1, fun k m hkm => ?_⟩
      obtain ⟨e, he, h3, h4, -⟩ := h2.2 k m hkm
      exact ⟨e, he, h3, h4⟩)
  have h2 : J l (turn q i j c (2 * s) p) (turn q i j c s b) - J l (turn q i j c (2 * s) p)
      (turn q i j c s a) + pot l (turn q i j c s b) - pot l (turn q i j c s a) =
      seg l (turn q i j c (2 * s) p) (turn q i j c s b) -
        seg l (turn q i j c (2 * s) p) (turn q i j c s a) := by
    rw [J, J]; ring
  rw [h2]
  refine h1.trans (le_of_eq ?_)
  rw [ha, hb]
  ring

theorem exp_turn_values : exp (2 * Real.pi * I * (0 : ℝ)) = 1 ∧ exp (2 * Real.pi * I * (1 / 4 : ℝ)) = I ∧
    exp (2 * Real.pi * I * (1 / 2 : ℝ)) = -1 ∧ exp (2 * Real.pi * I * (3 / 4 : ℝ)) = -I := by
  have h1 : exp (2 * Real.pi * I * (1 / 4 : ℝ)) = I := by
    rw [show (2 * Real.pi * I * (1 / 4 : ℝ) : ℂ) = Real.pi / 2 * I by push_cast; ring]
    exact exp_pi_div_two_mul_I
  have h2 : exp (2 * Real.pi * I * (1 / 2 : ℝ)) = -1 := by
    rw [show (2 * Real.pi * I * (1 / 2 : ℝ) : ℂ) = Real.pi * I by push_cast; ring, exp_pi_mul_I]
  refine ⟨by simp, h1, h2, ?_⟩
  rw [show (2 * Real.pi * I * (3 / 4 : ℝ) : ℂ) = 2 * Real.pi * I * (1 / 2 : ℝ) +
    2 * Real.pi * I * (1 / 4 : ℝ) by push_cast; ring, exp_add, h1, h2, neg_one_mul]

/-- **The square around the circle.** -/
theorem Almost.square {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {ρ s ε L R : ℝ} (h : Almost l ρ s ε)
    {q : Fin n → ℂ} {i j : Fin n} (hq : Frame ρ s L R q i j) {c : ℂ} (hc : Room ρ s L R c) (hs1 : s ≤ 1)
    (hcirc : |∫ t in (0 : ℝ)..1, l (turn q i j c s t)
      (Pi.single i (2 * Real.pi * I * s * exp (2 * Real.pi * I * t)))| ≤ ε) :
    |J l (cfg q i j (c + 2 * s) c) (cfg q i j (c + 2 * s * I) c) +
      J l (cfg q i j (c + 2 * s * I) c) (cfg q i j (c - 2 * s) c) +
      J l (cfg q i j (c - 2 * s) c) (cfg q i j (c - 2 * s * I) c) +
      J l (cfg q i j (c - 2 * s * I) c) (cfg q i j (c + 2 * s) c)| ≤ 33 * ε := by
  have hs := h.hs
  obtain ⟨e0, e1, e2, e3⟩ := exp_turn_values
  have c0 : cfg q i j (c + 2 * s) c = turn q i j c (2 * s) 0 := by
    rw [turn, e0]; push_cast; rw [mul_one]
  have c1 : cfg q i j (c + 2 * s * I) c = turn q i j c (2 * s) (1 / 4) := by
    rw [turn, e1]; push_cast; rfl
  have c2 : cfg q i j (c - 2 * s) c = turn q i j c (2 * s) (1 / 2) := by
    rw [turn, e2]; push_cast; rw [mul_neg_one, sub_eq_add_neg]
  have c3 : cfg q i j (c - 2 * s * I) c = turn q i j c (2 * s) (3 / 4) := by
    rw [turn, e3]; push_cast; rw [mul_neg, sub_eq_add_neg]
  have c4 : turn q i j c (2 * s) 1 = turn q i j c (2 * s) 0 := by
    simpa using turn_add_one q i j c (2 * s) 0
  have c5 : turn q i j c s (7 / 8) = turn q i j c s (-1 / 8) := by
    rw [← turn_add_one q i j c s (-1 / 8)]; norm_num
  rw [c0, c1, c2, c3]
  set f : ℝ → ℝ := fun t => l (turn q i j c s t)
    (Pi.single i (2 * Real.pi * I * s * exp (2 * Real.pi * I * t))) with hf
  have hper : Function.Periodic f 1 := fun t => by
    simp only [hf, turn_add_one, exp_turn_add_one]
  have hcont : Continuous f := by
    have h1 : Continuous fun t => l (turn q i j c s t) := by
      rw [continuous_iff_continuousAt]
      intro t
      have h2 := hq.tri_turn hc hs (t := t) (p := t) (p' := t) (by simp) (by simp)
      have h3 : Vis ρ s (turn q i j c s t) (turn q i j c s t) :=
        ⟨fun k => (h2.1 k).2.1, fun k => (h2.1 k).2.1, fun k m hkm => by
          obtain ⟨e, he, -, h4, -⟩ := h2.2 k m hkm
          exact ⟨e, he, h4, h4⟩⟩
      have h4 := separated_subset h.hρ h.hs (h3.mem (r := 0) (by simp))
      rw [zero_smul, add_zero] at h4
      have h5 := h.smooth.continuousOn.continuousAt ((isOpen_polydisc_inj n).mem_nhds h4)
      exact ContinuousAt.comp (f := turn q i j c s) h5 (hasDerivAt_turn q i j c s t).continuousAt
    exact h1.clm_apply ((continuous_single i).comp (by fun_prop))
  have hii : ∀ a b, IntervalIntegrable f volume a b := fun a b => hcont.intervalIntegrable a b
  have hsum : ∫ t in (0 : ℝ)..1, f t = (∫ t in (-1 / 8 : ℝ)..(1 / 8), f t) +
      (∫ t in (1 / 8 : ℝ)..(3 / 8), f t) + (∫ t in (3 / 8 : ℝ)..(5 / 8), f t) +
      ∫ t in (5 / 8 : ℝ)..(7 / 8), f t := by
    have h1 := hper.intervalIntegral_add_eq 0 (-1 / 8)
    rw [zero_add] at h1
    rw [h1, intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _),
      intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _),
      intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)]
    norm_num
  rw [hsum] at hcirc
  have a0 := h.arc hq hc hs1 0 (-1 / 8) (1 / 8) (by norm_num) (by norm_num)
  have a1 := h.arc hq hc hs1 (1 / 4) (1 / 8) (3 / 8) (by norm_num) (by norm_num)
  have a2 := h.arc hq hc hs1 (1 / 2) (3 / 8) (5 / 8) (by norm_num) (by norm_num)
  have a3 := h.arc hq hc hs1 (3 / 4) (5 / 8) (7 / 8) (by norm_num) (by norm_num)
  have hab : ∀ t p : ℝ, (t - p = 1 / 8 ∨ t - p = -(1 / 8)) → |t - p| ≤ 1 / 8 := by
    rintro t p (h1 | h1) <;> rw [h1] <;> norm_num [abs_le]
  have t0 := h.J_tri (hq.tri_turn hc hs (t := 1 / 8) (p := 0) (p' := 1 / 4) (hab _ _ (by norm_num))
    (hab _ _ (by norm_num)))
  have t1 := h.J_tri (hq.tri_turn hc hs (t := 3 / 8) (p := 1 / 4) (p' := 1 / 2) (hab _ _ (by norm_num))
    (hab _ _ (by norm_num)))
  have t2 := h.J_tri (hq.tri_turn hc hs (t := 5 / 8) (p := 1 / 2) (p' := 3 / 4) (hab _ _ (by norm_num))
    (hab _ _ (by norm_num)))
  have t3 := h.J_tri (hq.tri_turn hc hs (t := 7 / 8) (p := 3 / 4) (p' := 1) (hab _ _ (by norm_num))
    (hab _ _ (by norm_num)))
  rw [c4, c5] at t3
  rw [c5] at a3
  rw [J_symm l (turn q i j c (2 * s) (1 / 4)) (turn q i j c s (1 / 8))] at t0
  rw [J_symm l (turn q i j c (2 * s) (1 / 2)) (turn q i j c s (3 / 8))] at t1
  rw [J_symm l (turn q i j c (2 * s) (3 / 4)) (turn q i j c s (5 / 8))] at t2
  rw [J_symm l (turn q i j c (2 * s) 0) (turn q i j c s (-1 / 8))] at t3
  simp only [hf] at hcirc
  rw [abs_le] at *
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, t0.1, t0.2, t1.1, t1.2,
    t2.1, t2.2, t3.1, t3.2, hcirc.1, hcirc.2]

end Circle

section Cross

variable {n : ℕ}

/-- The hypotheses of `braid_integral_small` for one form. -/
structure Good (l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ) (ρ s ε : ℝ) : Prop extends Almost l ρ s ε where
  symm : SymmForm l
  hρ2 : 1 / 2 ≤ ρ
  hsn : s ≤ 1 / (2 * (n + 1))
  circ : ∀ (i j : Fin n) (x : Fin n → ℂ), i ≠ j →
    (∀ t : ℝ, Function.update x i (x j + s * exp (2 * Real.pi * I * t)) ∈ separated n ρ s) →
    |∫ t in (0 : ℝ)..1, l (Function.update x i (x j + s * exp (2 * Real.pi * I * t)))
      (Pi.single i (2 * Real.pi * I * s * exp (2 * Real.pi * I * t)))| ≤ ε

theorem Good.hs1 {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {ρ s ε : ℝ} (h : Good l ρ s ε) : s ≤ 1 := by
  refine h.hsn.trans ?_
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem Frame.turn_mem {ρ s L R : ℝ} {q : Fin n → ℂ} {i j : Fin n} (h : Frame ρ s L R q i j) {c : ℂ}
    (hc : Room ρ s L R c) (hs : 0 < s) (t : ℝ) : turn q i j c s t ∈ separated n ρ s := by
  have h2 := h.tri_turn hc hs (t := t) (p := t) (p' := t) (by simp) (by simp)
  have h3 : Vis ρ s (turn q i j c s t) (turn q i j c s t) :=
    ⟨fun k => (h2.1 k).2.1, fun k => (h2.1 k).2.1, fun k m hkm => by
      obtain ⟨e, he, -, h4, -⟩ := h2.2 k m hkm
      exact ⟨e, he, h4, h4⟩⟩
  have h4 := h3.mem (r := 0) (by simp)
  rwa [zero_smul, add_zero] at h4

theorem Good.circle {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {ρ s ε L R : ℝ} (h : Good l ρ s ε)
    {q : Fin n → ℂ} {i j : Fin n} (hq : Frame ρ s L R q i j) {c : ℂ} (hc : Room ρ s L R c) :
    |∫ t in (0 : ℝ)..1, l (turn q i j c s t)
      (Pi.single i (2 * Real.pi * I * s * exp (2 * Real.pi * I * t)))| ≤ ε := by
  have h1 : ∀ t : ℝ, turn q i j c s t = Function.update (cfg q i j 0 c) i
      ((cfg q i j 0 c) j + s * exp (2 * Real.pi * I * t)) := by
    intro t
    rw [cfg_right q hq.hij]
    funext k
    rcases eq_or_ne k i with rfl | hi
    · simp [turn, cfg]
    · simp [turn, cfg, hi]
  have h2 := h.circ i j (cfg q i j 0 c) hq.hij fun t => by
    rw [← h1]; exact hq.turn_mem hc h.hs t
  simpa only [← h1] using h2

/-- The two ways of crossing are opposite to each other, by the symmetry of the form. -/
theorem Good.two_halves {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {ρ s ε L R : ℝ} (h : Good l ρ s ε)
    {q : Fin n → ℂ} {i j : Fin n} (hq : Frame ρ s L R q i j) {c : ℂ} (hc : Room ρ s L R c) :
    |(J l (cfg q i j (c - 2 * s) c) (cfg q i j (c + 2 * s * I) c) +
      J l (cfg q i j (c + 2 * s * I) c) (cfg q i j (c + 2 * s) c)) +
      (J l (cfg q i j (c - 2 * s) c) (cfg q i j (c - 2 * s * I) c) +
      J l (cfg q i j (c - 2 * s * I) c) (cfg q i j (c + 2 * s) c))| ≤ 24 * ε := by
  have hs := h.hs
  have n1 : ‖(2 * s : ℂ)‖ ≤ 2 * s := by
    rw [norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg hs.le]
  have n2 : ‖(2 * s * I : ℂ)‖ ≤ 2 * s := by rw [norm_mul, norm_I, mul_one]; exact n1
  have iE : InStrip ρ L R (c + 2 * s) := hc.inStrip n1
  have iN : InStrip ρ L R (c + 2 * s * I) := hc.inStrip n2
  have iW : InStrip ρ L R (c - 2 * s) := by
    rw [sub_eq_add_neg]; exact hc.inStrip (by rwa [norm_neg])
  have iS : InStrip ρ L R (c - 2 * s * I) := by
    rw [sub_eq_add_neg]; exact hc.inStrip (by rwa [norm_neg])
  have ic : InStrip ρ L R c := hc.self hs.le
  have t1 := h.J_tri (hq.tri (T := ![(c, c - 2 * s), (c + 2 * s, c), (c, c + 2 * s * I)]) (by
    intro k; fin_cases k
    · exact ⟨ic, iW⟩
    · exact ⟨iE, ic⟩
    · exact ⟨ic, iN⟩) (1 / 2) (-1 / 2) (by norm_num) (by
    intro k; fin_cases k <;> simp
    linarith))
  have t2 := h.J_tri (hq.tri (T := ![(c + 2 * s, c), (c - 2 * s * I, c), (c, c + 2 * s * I)]) (by
    intro k; fin_cases k
    · exact ⟨iE, ic⟩
    · exact ⟨iS, ic⟩
    · exact ⟨ic, iN⟩) (1 / 2) (-1 / 2) (by norm_num) (by
    intro k; fin_cases k <;> simp <;> linarith))
  have t3 := h.J_tri (hq.tri (T := ![(c, c + 2 * s * I), (c - 2 * s * I, c), (c, c + 2 * s)]) (by
    intro k; fin_cases k
    · exact ⟨ic, iN⟩
    · exact ⟨iS, ic⟩
    · exact ⟨ic, iE⟩) (-1 / 2) (-1 / 2) (by norm_num) (by
    intro k; fin_cases k <;> simp <;> linarith))
  have t4 := h.J_tri (hq.tri (T := ![(c - 2 * s * I, c), (c - 2 * s, c), (c, c + 2 * s)]) (by
    intro k; fin_cases k
    · exact ⟨iS, ic⟩
    · exact ⟨iW, ic⟩
    · exact ⟨ic, iE⟩) (-1 / 2) (-1 / 2) (by norm_num) (by
    intro k; fin_cases k <;> simp <;> linarith))
  have c1 := h.J_same h.hρ2 h.hsn (hq.same ic iW iE ic (Or.inl (by constructor <;> simp <;> linarith)))
    (hq.norm_le ic iW) (hq.norm_le iE ic)
  have c2 := h.J_same h.hρ2 h.hsn (hq.same iW ic ic iE (Or.inr (by constructor <;> simp <;> linarith)))
    (hq.norm_le iW ic) (hq.norm_le ic iE)
  have p1 : J l (cfg q i j (c - 2 * s) c) (cfg q i j (c + 2 * s * I) c) =
      J l (cfg q i j c (c - 2 * s)) (cfg q i j c (c + 2 * s * I)) := by
    rw [← J_perm h.symm (Equiv.swap i j), cfg_swap q hq.hij, cfg_swap q hq.hij]
  have p2 : J l (cfg q i j (c + 2 * s * I) c) (cfg q i j (c + 2 * s) c) =
      J l (cfg q i j c (c + 2 * s * I)) (cfg q i j c (c + 2 * s)) := by
    rw [← J_perm h.symm (Equiv.swap i j), cfg_swap q hq.hij, cfg_swap q hq.hij]
  have s1 := J_symm l (cfg q i j (c - 2 * s * I) c) (cfg q i j c (c + 2 * s * I))
  have s2 := J_symm l (cfg q i j (c - 2 * s * I) c) (cfg q i j (c + 2 * s) c)
  have s3 := J_symm l (cfg q i j (c - 2 * s * I) c) (cfg q i j (c - 2 * s) c)
  rw [p1, p2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at t1 t2 t3 t4
  rw [abs_le] at *
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, c1.1, c1.2, c2.1, c2.2]

/-- **Half turns are small.** -/
theorem Good.half {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {ρ s ε L R : ℝ} (h : Good l ρ s ε)
    {q : Fin n → ℂ} {i j : Fin n} (hq : Frame ρ s L R q i j) {c : ℂ} (hc : Room ρ s L R c) {τ : ℝ}
    (hτ : τ = 1 ∨ τ = -1) :
    |J l (cfg q i j (c - 2 * s) c) (cfg q i j (c + 2 * s * τ * I) c) +
      J l (cfg q i j (c + 2 * s * τ * I) c) (cfg q i j (c + 2 * s) c)| ≤ 29 * ε := by
  have h1 := h.two_halves hq hc
  have h2 := h.square hq hc h.hs1 (h.circle hq hc)
  have s1 := J_symm l (cfg q i j (c + 2 * s) c) (cfg q i j (c + 2 * s * I) c)
  have s2 := J_symm l (cfg q i j (c + 2 * s * I) c) (cfg q i j (c - 2 * s) c)
  have hε := h.hε
  have e1 : c + 2 * s * ((1 : ℝ) : ℂ) * I = c + 2 * s * I := by push_cast; ring
  have e2 : c + 2 * s * ((-1 : ℝ) : ℂ) * I = c - 2 * s * I := by push_cast; ring
  rcases hτ with rfl | rfl
  · rw [e1]
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [e2]
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **One crossing.** The point `i` moves from the left of the point `j` to the right of it, above it or
below it. -/
theorem Good.cross {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {ρ s ε L R : ℝ} (h : Good l ρ s ε)
    {q : Fin n → ℂ} {i j : Fin n} (hq : Frame ρ s L R q i j) {c : ℂ} (hc : Room ρ s L R c) {τ : ℝ}
    (hτ : τ = 1 ∨ τ = -1) {p p' : ℂ} (hp : InStrip ρ L R p) (hp' : InStrip ρ L R p')
    (h1 : p.re + s ≤ c.re) (h2 : c.re + s ≤ p'.re) (h3 : 2 * s ≤ τ * (p.im - c.im))
    (h4 : 2 * s ≤ τ * (p'.im - c.im)) : |J l (cfg q i j p c) (cfg q i j p' c)| ≤ 49 * ε := by
  have hs := h.hs
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have n1 : ‖(2 * s : ℂ)‖ ≤ 2 * s := by
    rw [norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg hs.le]
  have n2 : ‖(2 * s * τ * I : ℂ)‖ ≤ 2 * s := by
    rw [norm_mul, norm_I, mul_one, norm_mul, norm_real]
    rcases hτ with rfl | rfl <;> simpa using n1
  have iE : InStrip ρ L R (c + 2 * s) := hc.inStrip n1
  have iN : InStrip ρ L R (c + 2 * s * τ * I) := hc.inStrip n2
  have iW : InStrip ρ L R (c - 2 * s) := by
    rw [sub_eq_add_neg]; exact hc.inStrip (by rwa [norm_neg])
  have ic : InStrip ρ L R c := hc.self hs.le
  have hN : τ * (2 * s * τ) = 2 * s := by rw [show τ * (2 * s * τ) = 2 * s * (τ * τ) by ring, hττ, mul_one]
  have hN1 : (c + 2 * s * τ * I).re = c.re := by simp
  have hN2 : (c + 2 * s * τ * I).im = c.im + 2 * s * τ := by simp
  have hE1 : (c + 2 * s : ℂ).re = c.re + 2 * s := by simp
  have hE2 : (c + 2 * s : ℂ).im = c.im := by simp
  have hW1 : (c - 2 * s : ℂ).re = c.re - 2 * s := by simp
  have hW2 : (c - 2 * s : ℂ).im = c.im := by simp
  have t1 := h.J_tri (hq.tri (T := ![(p, c), (c + 2 * s * τ * I, c), (p', c)]) (by
    intro k; fin_cases k
    · exact ⟨hp, ic⟩
    · exact ⟨iN, ic⟩
    · exact ⟨hp', ic⟩) 0 τ (by nlinarith) (by
    intro k; fin_cases k
    · change s ≤ 0 * (p.re - c.re) + τ * (p.im - c.im)
      linarith
    · change s ≤ 0 * ((c + 2 * s * τ * I).re - c.re) + τ * ((c + 2 * s * τ * I).im - c.im)
      rw [hN2, add_sub_cancel_left, hN]
      linarith
    · change s ≤ 0 * (p'.re - c.re) + τ * (p'.im - c.im)
      linarith))
  have t2 := h.J_tri (hq.tri (T := ![(p, c), (c - 2 * s, c), (c + 2 * s * τ * I, c)]) (by
    intro k; fin_cases k
    · exact ⟨hp, ic⟩
    · exact ⟨iW, ic⟩
    · exact ⟨iN, ic⟩) (-1 / 2) (τ / 2) (by nlinarith) (by
    intro k; fin_cases k
    · change s ≤ -1 / 2 * (p.re - c.re) + τ / 2 * (p.im - c.im)
      linarith
    · change s ≤ -1 / 2 * ((c - 2 * s : ℂ).re - c.re) + τ / 2 * ((c - 2 * s : ℂ).im - c.im)
      rw [hW1, hW2]
      linarith
    · change s ≤ -1 / 2 * ((c + 2 * s * τ * I).re - c.re) + τ / 2 * ((c + 2 * s * τ * I).im - c.im)
      rw [hN1, hN2, add_sub_cancel_left]
      linarith))
  have t3 := h.J_tri (hq.tri (T := ![(c + 2 * s * τ * I, c), (c + 2 * s, c), (p', c)]) (by
    intro k; fin_cases k
    · exact ⟨iN, ic⟩
    · exact ⟨iE, ic⟩
    · exact ⟨hp', ic⟩) (1 / 2) (τ / 2) (by nlinarith) (by
    intro k; fin_cases k
    · change s ≤ 1 / 2 * ((c + 2 * s * τ * I).re - c.re) + τ / 2 * ((c + 2 * s * τ * I).im - c.im)
      rw [hN1, hN2, add_sub_cancel_left]
      linarith
    · change s ≤ 1 / 2 * ((c + 2 * s : ℂ).re - c.re) + τ / 2 * ((c + 2 * s : ℂ).im - c.im)
      rw [hE1, hE2]
      linarith
    · change s ≤ 1 / 2 * (p'.re - c.re) + τ / 2 * (p'.im - c.im)
      linarith))
  have c1 := h.J_same h.hρ2 h.hsn (hq.same hp ic iW ic (Or.inr (by
    rw [hW1]; constructor <;> linarith))) (hq.norm_le hp ic) (hq.norm_le iW ic)
  have c2 := h.J_same h.hρ2 h.hsn (hq.same iE ic hp' ic (Or.inl (by
    rw [hE1]; constructor <;> linarith))) (hq.norm_le iE ic) (hq.norm_le hp' ic)
  have hh := h.half hq hc hτ
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at t1 t2 t3
  rw [abs_le] at *
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, c1.1, c1.2, c2.1, c2.2, hh.1, hh.2]

end Cross

section Move

variable {n : ℕ}

/-- The point `i` moves from `p` to `p'` on a segment, the others stay at their places in `q`. The real
parts of all the points have gaps, and the segment passes above or below each point that it crosses. -/
structure Move (ρ s : ℝ) (q : Fin n → ℂ) (i : Fin n) (p p' : ℂ) : Prop where
  hq : ∀ k, k ≠ i → ‖q k‖ + 2 * s ≤ ρ
  hp : ‖p‖ ≤ ρ
  hp' : ‖p'‖ ≤ ρ
  gap : ∀ k m, k ≠ i → m ≠ i → k ≠ m → 8 * s ≤ |(q k).re - (q m).re|
  gp : ∀ k, k ≠ i → 3 * s ≤ |p.re - (q k).re|
  gp' : ∀ k, k ≠ i → 3 * s ≤ |p'.re - (q k).re|
  vert : ∀ k, k ≠ i → p.re < (q k).re → (q k).re < p'.re → ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
    2 * s ≤ τ * (p.im - (q k).im) ∧ 2 * s ≤ τ * (p'.im - (q k).im)

theorem cfg_eq_update (q : Fin n → ℂ) (i j : Fin n) (a : ℂ) :
    cfg q i j a (q j) = Function.update q i a := by
  funext k
  rcases eq_or_ne k i with rfl | hi
  · simp [cfg]
  rcases eq_or_ne k j with rfl | hj
  · simp [cfg, hi]
  · simp [cfg, hi, hj]

theorem update_norm_le {ρ : ℝ} {q : Fin n → ℂ} {i : Fin n} {p : ℂ} (hq : ∀ k, k ≠ i → ‖q k‖ ≤ ρ)
    (hp : ‖p‖ ≤ ρ) (k : Fin n) : ‖Function.update q i p k‖ ≤ ρ := by
  rcases eq_or_ne k i with rfl | hi
  · simpa using hp
  · simpa [hi] using hq k hi

/-- No point is crossed. -/
theorem Good.move_none {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {ρ s ε : ℝ} (h : Good l ρ s ε)
    {q : Fin n → ℂ} {i : Fin n} {p p' : ℂ} (hm : Move ρ s q i p p') (hpp : p.re ≤ p'.re)
    (h0 : ∀ k, k ≠ i → ¬(p.re < (q k).re ∧ (q k).re < p'.re)) :
    |J l (Function.update q i p) (Function.update q i p')| ≤ 4 * ε := by
  have hs := h.hs
  have hq' : ∀ k, k ≠ i → ‖q k‖ ≤ ρ := fun k hk => by linarith [hm.hq k hk]
  have key : ∀ m, m ≠ i → (s ≤ p.re - (q m).re ∧ s ≤ p'.re - (q m).re) ∨
      (s ≤ (q m).re - p.re ∧ s ≤ (q m).re - p'.re) := by
    intro m hmi
    have h1 := h0 m hmi
    rcases le_abs.1 (hm.gp m hmi) with h2 | h2 <;> rcases le_abs.1 (hm.gp' m hmi) with h3 | h3
    · left; constructor <;> linarith
    · exfalso; linarith
    · exact absurd ⟨by linarith, by linarith⟩ h1
    · right; constructor <;> linarith
  refine h.J_same h.hρ2 h.hsn (fun k m hkm => ?_) (update_norm_le hq' hm.hp) (update_norm_le hq' hm.hp')
  rcases eq_or_ne k i with rfl | hk
  · simpa [hkm.symm] using key m hkm.symm
  rcases eq_or_ne m i with rfl | hmi
  · simpa [hk] using (key k hk).symm
  · have h2 := hm.gap k m hk hmi hkm
    simp only [Function.update_of_ne hk, Function.update_of_ne hmi, and_self]
    rcases le_abs.1 h2 with h3 | h3
    · left; linarith
    · right; linarith

/-- One point is crossed. -/
theorem Good.move_one {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {ρ s ε : ℝ} (h : Good l ρ s ε)
    {q : Fin n → ℂ} {i j : Fin n} {p p' : ℂ} (hm : Move ρ s q i p p') (hj : j ≠ i)
    (h1 : p.re < (q j).re) (h2 : (q j).re < p'.re)
    (h0 : ∀ k, k ≠ i → k ≠ j → ¬(p.re < (q k).re ∧ (q k).re < p'.re)) :
    |J l (Function.update q i p) (Function.update q i p')| ≤ 49 * ε := by
  have hs := h.hs
  obtain ⟨τ, hτ, h3, h4⟩ := hm.vert j hj h1 h2
  have h5 : 3 * s ≤ (q j).re - p.re := by
    have := hm.gp j hj
    rwa [abs_of_neg (by linarith), neg_sub] at this
  have h6 : 3 * s ≤ p'.re - (q j).re := by
    have := hm.gp' j hj
    rwa [abs_of_pos (by linarith)] at this
  have hF : Frame ρ s p.re p'.re q i j := by
    refine ⟨hj.symm, fun k hk _ => by linarith [hm.hq k hk], fun k m hk _ hmi _ hkm => ?_, fun k hk hkj => ?_⟩
    · linarith [hm.gap k m hk hmi hkm]
    · have h7 := h0 k hk hkj
      rcases le_abs.1 (hm.gp k hk) with h8 | h8
      · left; linarith
      · right
        rcases le_abs.1 (hm.gp' k hk) with h9 | h9
        · exact absurd ⟨by linarith, by linarith⟩ h7
        · linarith
  rw [← cfg_eq_update q i j p, ← cfg_eq_update q i j p']
  exact h.cross hF ⟨by linarith, by linarith, hm.hq j hj⟩ hτ ⟨hm.hp, le_rfl, by linarith⟩
    ⟨hm.hp', by linarith, le_rfl⟩ (by linarith) (by linarith) h3 h4

/-- The segment can be divided. -/
theorem Good.move_split {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {ρ s ε : ℝ} (h : Good l ρ s ε)
    {q : Fin n → ℂ} {i : Fin n} {p p' : ℂ} (hm : Move ρ s q i p p') (hpp : p.re ≤ p'.re) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z = p + r * (p' - p)) (hzq : ∀ k, k ≠ i →
      3 * s ≤ |z.re - (q k).re|) : p.re ≤ z.re ∧ z.re ≤ p'.re ∧ Move ρ s q i p z ∧ Move ρ s q i z p' ∧
    |J l (Function.update q i p) (Function.update q i z) + J l (Function.update q i z)
      (Function.update q i p') - J l (Function.update q i p) (Function.update q i p')| ≤ 4 * ε := by
  have hs := h.hs
  have hr' := sub_nonneg.2 hr.2
  have hre : z.re = (1 - r) * p.re + r * p'.re := by
    rw [hz]; simp only [add_re, re_ofReal_mul, sub_re]; ring
  have him : z.im = (1 - r) * p.im + r * p'.im := by
    rw [hz]; simp only [add_im, im_ofReal_mul, sub_im]; ring
  have h1 : p.re ≤ z.re := by rw [hre]; nlinarith [hr.1]
  have h2 : z.re ≤ p'.re := by rw [hre]; nlinarith [hr.1]
  have hzn : ‖z‖ ≤ ρ := by
    have h3 : z = ((1 - r : ℝ) : ℂ) * p + (r : ℂ) * p' := by rw [hz]; push_cast; ring
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hr.1, Real.norm_of_nonneg hr']
    nlinarith [mul_le_mul_of_nonneg_left hm.hp hr', mul_le_mul_of_nonneg_left hm.hp' hr.1]
  have hzv : ∀ (y t τ : ℝ), t ≤ τ * (p.im - y) → t ≤ τ * (p'.im - y) → t ≤ τ * (z.im - y) := by
    intro y t τ h3 h4
    have : τ * (z.im - y) = (1 - r) * (τ * (p.im - y)) + r * (τ * (p'.im - y)) := by rw [him]; ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left h3 hr', mul_le_mul_of_nonneg_left h4 hr.1]
  have hq' : ∀ k, k ≠ i → ‖q k‖ ≤ ρ := fun k hk => by linarith [hm.hq k hk]
  refine ⟨h1, h2, ⟨hm.hq, hm.hp, hzn, hm.gap, hm.gp, hzq, fun k hk h3 h4 => ?_⟩,
    ⟨hm.hq, hzn, hm.hp', hm.gap, hzq, hm.gp', fun k hk h3 h4 => ?_⟩, h.J_tri ⟨fun k =>
      ⟨update_norm_le hq' hm.hp k, update_norm_le hq' hzn k, update_norm_le hq' hm.hp' k⟩, ?_⟩⟩
  · obtain ⟨τ, hτ, h5, h6⟩ := hm.vert k hk h3 (h4.trans_le h2)
    exact ⟨τ, hτ, h5, hzv _ _ _ h5 h6⟩
  · obtain ⟨τ, hτ, h5, h6⟩ := hm.vert k hk (h1.trans_lt h3) h4
    exact ⟨τ, hτ, hzv _ _ _ h5 h6, h6⟩
  -- a direction for the pair `i`, `m`
  have key : ∀ m, m ≠ i → ∃ e : ℂ, ‖e‖ ≤ 1 ∧ s ≤ (e * (p - q m)).re ∧ s ≤ (e * (z - q m)).re ∧
      s ≤ (e * (p' - q m)).re := by
    intro m hmi
    rcases le_abs.1 (hm.gp m hmi) with h3 | h3
    · refine ⟨1, by simp, ?_, ?_, ?_⟩ <;> rw [one_mul, sub_re] <;> linarith
    rcases le_abs.1 (hm.gp' m hmi) with h4 | h4
    · obtain ⟨τ, hτ, h5, h6⟩ := hm.vert m hmi (by linarith) (by linarith)
      have h7 := hzv _ _ _ h5 h6
      have h8 : ∀ w : ℂ, ((-τ : ℝ) * I * w).re = τ * w.im := fun w => by
        rw [mul_assoc, re_ofReal_mul, I_mul_re]; ring
      refine ⟨(-τ : ℝ) * I, ?_, ?_, ?_, ?_⟩
      · rcases hτ with rfl | rfl <;> simp
      all_goals rw [h8, sub_im]; linarith
    · refine ⟨-1, by simp, ?_, ?_, ?_⟩ <;> rw [neg_one_mul, neg_re, sub_re] <;> linarith
  intro k m hkm
  rcases eq_or_ne k i with rfl | hk
  · simpa [hkm.symm] using key m hkm.symm
  rcases eq_or_ne m i with rfl | hmi
  · obtain ⟨e, he, h3, h4, h5⟩ := key k hk
    refine ⟨-e, by rwa [norm_neg], ?_, ?_, ?_⟩ <;> rw [Function.update_of_ne hk, Function.update_self]
    · rwa [neg_mul_comm, neg_sub]
    · rwa [neg_mul_comm, neg_sub]
    · rwa [neg_mul_comm, neg_sub]
  · simp only [Function.update_of_ne hk, Function.update_of_ne hmi]
    have h2 := hm.gap k m hk hmi hkm
    rcases le_abs.1 h2 with h3 | h3
    · refine ⟨1, by simp, ?_, ?_, ?_⟩ <;> rw [one_mul, sub_re] <;> linarith
    · refine ⟨-1, by simp, ?_, ?_, ?_⟩ <;> rw [neg_one_mul, neg_re, sub_re] <;> linarith

/-- The points that are crossed. -/
def crossed (q : Fin n → ℂ) (i : Fin n) (p p' : ℂ) : Finset (Fin n) :=
  Finset.univ.filter fun k => k ≠ i ∧ p.re < (q k).re ∧ (q k).re < p'.re

theorem Good.move_right {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {ρ s ε : ℝ} (h : Good l ρ s ε)
    {q : Fin n → ℂ} {i : Fin n} {p' : ℂ} (N : ℕ) : ∀ p : ℂ, Move ρ s q i p p' → p.re ≤ p'.re →
      (crossed q i p p').card ≤ N →
      |J l (Function.update q i p) (Function.update q i p')| ≤ (53 * N + 4) * ε := by
  have hs := h.hs
  have hε := h.hε
  induction N with
  | zero =>
    intro p hm hpp hN
    have h1 : crossed q i p p' = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hN)
    have h2 := h.move_none hm hpp fun k hk h3 => by
      have : k ∈ crossed q i p p' := by simp [crossed, hk, h3.1, h3.2]
      rw [h1] at this
      simp at this
    simpa using h2
  | succ N ih =>
    intro p hm hpp hN
    rcases (crossed q i p p').eq_empty_or_nonempty with h1 | h1
    · have h2 := h.move_none hm hpp fun k hk h3 => by
        have : k ∈ crossed q i p p' := by simp [crossed, hk, h3.1, h3.2]
        rw [h1] at this
        simp at this
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ hε)
      have : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (crossed q i p p') (fun k => (q k).re) h1
    simp only [crossed, Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
    obtain ⟨hji, hj1, hj2⟩ := hj
    have h5 : 3 * s ≤ (q j).re - p.re := by
      have := hm.gp j hji
      rwa [abs_of_neg (by linarith), neg_sub] at this
    have h6 : 3 * s ≤ p'.re - (q j).re := by
      have := hm.gp' j hji
      rwa [abs_of_pos (by linarith)] at this
    have hpos : 0 < p'.re - p.re := by linarith
    set r : ℝ := ((q j).re + 3 * s - p.re) / (p'.re - p.re) with hr
    have hrI : r ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩
    set z : ℂ := p + r * (p' - p) with hz
    have hzre : z.re = (q j).re + 3 * s := by
      rw [hz]
      simp only [add_re, re_ofReal_mul, sub_re]
      rw [hr, div_mul_cancel₀ _ hpos.ne']
      ring
    -- a point that is crossed later is far to the right of `j`
    have hfar : ∀ k, k ≠ i → k ≠ j → p.re < (q k).re → (q k).re < p'.re →
        (q j).re + 8 * s ≤ (q k).re := by
      intro k hk hkj h7 h8
      have h9 := hmin k ⟨hk, h7, h8⟩
      have h10 := hm.gap k j hk hji hkj
      rw [abs_of_nonneg (by linarith)] at h10
      linarith
    have hzq : ∀ k, k ≠ i → 3 * s ≤ |z.re - (q k).re| := by
      intro k hk
      rw [hzre]
      rcases eq_or_ne k j with rfl | hkj
      · rw [add_sub_cancel_left]; exact le_abs_self _
      have h10 := hm.gap k j hk hji hkj
      rcases le_abs.1 h10 with h11 | h11
      · rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith) (le_abs_self _)
    obtain ⟨h7, h8, hm1, hm2, h9⟩ := h.move_split hm hpp hrI hz hzq
    have h10 := h.move_one hm1 hji hj1 (by linarith) fun k hk hkj h11 => by
      have := hfar k hk hkj h11.1 (h11.2.trans_le h8)
      linarith [h11.2]
    have h12 := ih z hm2 h8 (by
      have h13 : crossed q i z p' ⊂ crossed q i p p' := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨j, by simp [crossed, hji, hj1, hj2], ?_⟩
          simp only [crossed, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro _ h14
          linarith
        · intro k hk
          simp only [crossed, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact ⟨hk.1, h7.trans_lt hk.2.1, hk.2.2⟩
      have := Finset.card_lt_card h13
      omega)
    push_cast
    rw [abs_le] at *
    constructor <;> nlinarith [h9.1, h9.2, h10.1, h10.2, h12.1, h12.2]

/-- **The move of one strand.** -/
theorem Good.move {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {ρ s ε : ℝ} (h : Good l ρ s ε)
    {q : Fin n → ℂ} {i : Fin n} {p p' : ℂ} (hm : Move ρ s q i p p') (hm' : Move ρ s q i p' p) :
    |J l (Function.update q i p) (Function.update q i p')| ≤ (53 * n + 4) * ε := by
  have hc : ∀ a b : ℂ, (crossed q i a b).card ≤ n := fun a b => by
    simpa using Finset.card_le_univ (crossed q i a b)
  rcases le_total p.re p'.re with h1 | h1
  · exact h.move_right n p hm h1 (hc _ _)
  · rw [J_symm, abs_neg]
    exact h.move_right n p' hm' h1 (hc _ _)

end Move

section Step

variable {n : ℕ}

/-- The points of the configuration `y` have the distances at least `100 r`, and there is room for balls
of radius `3 r` around them. -/
structure Center (ρ s r : ℝ) (y : Fin n → ℂ) : Prop where
  hr : 0 < r
  hsr : s ≤ r
  norm : ∀ k, ‖y k‖ + 5 * r ≤ ρ
  sep : ∀ k m, k ≠ m → 100 * r ≤ ‖y k - y m‖

/-- The configuration `x` is in the ball around `y`. -/
def Near (r : ℝ) (y x : Fin n → ℂ) : Prop := ∀ k, ‖x k - y k‖ ≤ 3 * r

theorem Center.near_norm {ρ s r : ℝ} {y x : Fin n → ℂ} (h : Center ρ s r y) (hx : Near r y x)
    (k : Fin n) : ‖x k‖ + 2 * s ≤ ρ := by
  have h1 : ‖x k‖ ≤ ‖x k - y k‖ + ‖y k‖ := by simpa using norm_add_le (x k - y k) (y k)
  linarith [hx k, h.norm k, h.hsr]

theorem Center.dir {ρ s r : ℝ} {y : Fin n → ℂ} (h : Center ρ s r y) {k m : Fin n} (hkm : k ≠ m) :
    ∃ e : ℂ, ‖e‖ ≤ 1 ∧ ∀ x, Near r y x → s ≤ (e * (x k - x m)).re := by
  have hr := h.hr
  have h1 := h.sep k m hkm
  have h2 : 0 < ‖y k - y m‖ := by linarith
  refine ⟨conj (y k - y m) / ‖y k - y m‖, ?_, fun x hx => ?_⟩
  · rw [norm_div, RCLike.norm_conj, norm_real, norm_norm, div_self h2.ne']
  set e : ℂ := conj (y k - y m) / ‖y k - y m‖ with he
  have he1 : ‖e‖ ≤ 1 := by
    rw [he, norm_div, RCLike.norm_conj, norm_real, norm_norm, div_self h2.ne']
  have h3 : e * (y k - y m) = (‖y k - y m‖ : ℂ) := by
    rw [he, div_mul_eq_mul_div, mul_comm, mul_conj, normSq_eq_norm_sq]
    have : (‖y k - y m‖ : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
    push_cast
    field_simp
  have h4 : e * (x k - x m) = (‖y k - y m‖ : ℂ) + e * ((x k - y k) - (x m - y m)) := by
    rw [← h3]; ring
  have h5 : ‖e * ((x k - y k) - (x m - y m))‖ ≤ 6 * r := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) he1).trans ((norm_sub_le _ _).trans ?_)
    linarith [hx k, hx m]
  rw [h4, add_re, ofReal_re]
  linarith [(abs_le.1 ((abs_re_le_norm _).trans h5)).1, h.hsr]

theorem Center.tri {ρ s r : ℝ} {y a b c : Fin n → ℂ} (h : Center ρ s r y) (hs : 0 < s)
    (ha : Near r y a) (hb : Near r y b) (hc : Near r y c) : Tri ρ s a b c := by
  refine ⟨fun k => ⟨?_, ?_, ?_⟩, fun k m hkm => ?_⟩
  · linarith [h.near_norm ha k]
  · linarith [h.near_norm hb k]
  · linarith [h.near_norm hc k]
  · obtain ⟨e, he, h1⟩ := h.dir hkm
    exact ⟨e, he, h1 a ha, h1 b hb, h1 c hc⟩

/-- The first `m` points at their new places. -/
def hyb (x x' : Fin n → ℂ) (m : ℕ) : Fin n → ℂ := fun k => if k.val < m then x' k else x k

theorem hyb_eq (x x' : Fin n → ℂ) {m : ℕ} (hm : m < n) :
    hyb x x' m = Function.update (hyb x x' m) ⟨m, hm⟩ (x ⟨m, hm⟩) ∧
    hyb x x' (m + 1) = Function.update (hyb x x' m) ⟨m, hm⟩ (x' ⟨m, hm⟩) := by
  constructor
  · funext k
    rcases eq_or_ne k ⟨m, hm⟩ with rfl | hk
    · simp [hyb]
    · simp [hk]
  · funext k
    rcases eq_or_ne k ⟨m, hm⟩ with rfl | hk
    · simp [hyb]
    · have hk' : k.val ≠ m := fun h => hk (Fin.ext h)
      have : k.val < m + 1 ↔ k.val < m := by omega
      simp [hk, hyb, this]

theorem Center.move {ρ s r : ℝ} {y x x' q : Fin n → ℂ} (h : Center ρ s r y) (hx : Near r y x)
    (hx' : Near r y x') (gxx : ∀ k m, k ≠ m → 8 * s ≤ |(x k).re - (x m).re|)
    (gxx' : ∀ k m, k ≠ m → 8 * s ≤ |(x k).re - (x' m).re|)
    (gx'x' : ∀ k m, k ≠ m → 8 * s ≤ |(x' k).re - (x' m).re|) (hs : 0 < s)
    (hq : ∀ k, q k = x k ∨ q k = x' k) (i : Fin n) : Move ρ s q i (x i) (x' i) := by
  have hr := h.hr
  have hsr := h.hsr
  have hqn : Near r y q := fun k => by
    rcases hq k with h1 | h1 <;> rw [h1]
    · exact hx k
    · exact hx' k
  refine ⟨fun k _ => h.near_norm hqn k, by linarith [h.near_norm hx i], by linarith [h.near_norm hx' i],
    fun k m _ _ hkm => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk h1 h2 => ?_⟩
  · rcases hq k with h1 | h1 <;> rcases hq m with h2 | h2 <;> rw [h1, h2]
    · exact gxx k m hkm
    · exact gxx' k m hkm
    · rw [abs_sub_comm]; exact gxx' m k hkm.symm
    · exact gx'x' k m hkm
  · rcases hq k with h1 | h1 <;> rw [h1]
    · linarith [gxx i k hk.symm]
    · linarith [gxx' i k hk.symm]
  · rcases hq k with h1 | h1 <;> rw [h1]
    · rw [abs_sub_comm]; linarith [gxx' k i hk]
    · linarith [gx'x' i k hk.symm]
  · have h3 : ‖x' i - x i‖ ≤ 6 * r := by
      have : x' i - x i = (x' i - y i) - (x i - y i) := by ring
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      linarith [hx i, hx' i]
    have h4 : 94 * r ≤ ‖x i - q k‖ := by
      have h5 : y i - y k = (x i - q k) - ((x i - y i) - (q k - y k)) := by ring
      have h6 := h.sep i k hk.symm
      rw [h5] at h6
      have h7 := h6.trans (norm_sub_le _ _)
      have h8 := norm_sub_le (x i - y i) (q k - y k)
      linarith [hx i, hqn k]
    have h5 := (abs_le.1 ((abs_re_le_norm _).trans h3))
    have h6 := (abs_le.1 ((abs_im_le_norm _).trans h3))
    rw [sub_re] at h5
    rw [sub_im] at h6
    have h7 := h4.trans (norm_le_abs_re_add_abs_im _)
    rw [sub_re, sub_im, abs_of_neg (show (x i).re - (q k).re < 0 by linarith)] at h7
    have h8 : 88 * r ≤ |(x i).im - (q k).im| := by linarith [h5.2]
    rcases le_abs.1 h8 with h9 | h9
    · exact ⟨1, Or.inl rfl, by linarith, by linarith [h6.1]⟩
    · exact ⟨-1, Or.inr rfl, by linarith, by linarith [h6.2]⟩

theorem J_self (l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ) (x : Fin n → ℂ) : J l x x = 0 := by
  rw [J, seg_self]; ring

/-- **The move of all strands** inside of small balls. -/
theorem Good.step {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {ρ s ε r : ℝ} (hl : Good l ρ s ε)
    {y x x' : Fin n → ℂ} (h : Center ρ s r y) (hx : Near r y x) (hx' : Near r y x')
    (gxx : ∀ k m, k ≠ m → 8 * s ≤ |(x k).re - (x m).re|)
    (gxx' : ∀ k m, k ≠ m → 8 * s ≤ |(x k).re - (x' m).re|)
    (gx'x' : ∀ k m, k ≠ m → 8 * s ≤ |(x' k).re - (x' m).re|) :
    |J l x x'| ≤ n * (53 * n + 8) * ε := by
  have hs := hl.hs
  have hyn : ∀ m, Near r y (hyb x x' m) := fun m k => by
    by_cases hk : k.val < m
    · simpa [hyb, hk] using hx' k
    · simpa [hyb, hk] using hx k
  have key : ∀ m ≤ n, |J l x (hyb x x' m)| ≤ m * (53 * n + 8) * ε := by
    intro m
    induction m with
    | zero =>
      intro _
      have : hyb x x' 0 = x := by funext k; simp [hyb]
      rw [this, J_self]
      simp
    | succ m ih =>
      intro hm
      have hmn : m < n := hm
      have h1 := ih hmn.le
      have h2 := hl.J_tri (h.tri hs hx (hyn m) (hyn (m + 1)))
      have hq : ∀ k, hyb x x' m k = x k ∨ hyb x x' m k = x' k := fun k => by
        by_cases hk : k.val < m
        · right; simp [hyb, hk]
        · left; simp [hyb, hk]
      have h3 := hl.move (h.move hx hx' gxx gxx' gx'x' hs hq ⟨m, hmn⟩)
        (h.move hx' hx gx'x' (fun k m hkm => by rw [abs_sub_comm]; exact gxx' m k hkm.symm) gxx hs
          (fun k => (hq k).symm) ⟨m, hmn⟩)
      rw [← (hyb_eq x x' hmn).1, ← (hyb_eq x x' hmn).2] at h3
      push_cast
      rw [abs_le] at *
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have h1 : hyb x x' n = x' := by funext k; simp [hyb]
  have h2 := key n le_rfl
  rwa [h1] at h2

/-! ### Rounding to a grid -/

/-- The real parts are rounded to multiples of `8 s`, with prescribed residues modulo `2 n`. -/
def grid (s : ℝ) (y : Fin n → ℂ) (lab : Fin n → ℕ) : Fin n → ℂ := fun k =>
  ⟨8 * s * (((2 * n : ℤ) * ⌊(y k).re / (8 * s * (2 * n))⌋ + (lab k : ℤ) : ℤ) : ℝ), (y k).im⟩

theorem grid_near {s : ℝ} (hs : 0 < s) (y : Fin n → ℂ) (lab : Fin n → ℕ) (hlab : ∀ k, lab k < 2 * n)
    (k : Fin n) : ‖grid s y lab k - y k‖ ≤ 8 * s * (2 * n) := by
  have hn : 0 < n := k.pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < 8 * s * (2 * n) := by positivity
  have h1 := Int.floor_le ((y k).re / (8 * s * (2 * n)))
  have h2 := Int.lt_floor_add_one ((y k).re / (8 * s * (2 * n)))
  rw [le_div_iff₀ hpos] at h1
  rw [div_lt_iff₀ hpos] at h2
  have h3 : (lab k : ℝ) ≤ 2 * n := by exact_mod_cast (hlab k).le
  have h4 : 8 * s * (lab k : ℝ) ≤ 8 * s * (2 * n) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : 0 ≤ 8 * s * (lab k : ℝ) := by positivity
  have h6 : grid s y lab k - y k = ((8 * s * (((2 * n : ℤ) * ⌊(y k).re / (8 * s * (2 * n))⌋ +
      (lab k : ℤ) : ℤ) : ℝ) - (y k).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [grid]
  rw [h6, norm_real, Real.norm_eq_abs, abs_le]
  push_cast
  constructor <;> nlinarith

theorem grid_gap {s : ℝ} (hs : 0 < s) (y y' : Fin n → ℂ) {lab lab' : Fin n → ℕ} (hlab : ∀ k, lab k < 2 * n)
    (hlab' : ∀ k, lab' k < 2 * n) {k m : Fin n} (h : lab k ≠ lab' m) :
    8 * s ≤ |(grid s y lab k).re - (grid s y' lab' m).re| := by
  simp only [grid]
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity), ← Int.cast_sub, ← Int.cast_abs]
  refine le_mul_of_one_le_right (by positivity) ?_
  have h1 : (2 * n : ℤ) * ⌊(y k).re / (8 * s * (2 * n))⌋ + (lab k : ℤ) -
      ((2 * n : ℤ) * ⌊(y' m).re / (8 * s * (2 * n))⌋ + (lab' m : ℤ)) ≠ 0 := by
    intro h2
    apply h
    have h3 : ((lab k : ℤ)) % (2 * n : ℤ) = (lab' m : ℤ) % (2 * n : ℤ) := by
      have h4 : (lab k : ℤ) = lab' m + (2 * n : ℤ) * (⌊(y' m).re / (8 * s * (2 * n))⌋ -
        ⌊(y k).re / (8 * s * (2 * n))⌋) := by linarith
      rw [h4, Int.add_mul_emod_self_left]
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlab k),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlab' m)] at h3
    exact_mod_cast h3
  exact_mod_cast Int.one_le_abs h1

end Step

section Along

variable {n : ℕ}

theorem lipschitz_off_finite {f : ℝ → ℂ} {B : ℝ} (S : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ S → DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ B) :
    ‖f b - f a‖ ≤ B * (b - a) := by
  have hb : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc a b → ‖deriv f t‖ ≤ B := by
    filter_upwards [ae_good S a b] with t ht htI
    obtain ⟨h1, h2⟩ := ht htI hab
    exact (hd t h1 h2).2
  have hint : IntervalIntegrable (deriv f) volume a b := by
    refine (intervalIntegrable_const (c := B) (a := a) (b := b)).mono_fun
      (measurable_deriv f).aestronglyMeasurable ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hb] with t ht htI
    exact (ht htI).trans (le_abs_self _)
  rw [← integral_eq_of_hasDerivAt_off_countable_of_le f (deriv f) hab (s := (S : Set ℝ))
    S.countable_toSet hc (fun t ht => (hd t ht.1 ht.2).1.hasDerivAt) hint]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae hb).trans ?_
  rw [abs_of_nonneg (sub_nonneg.2 hab)]

/-- The configuration of the braid at the time `t`. -/
def pos (β : Braid n) (t : ℝ) : Fin n → ℂ := fun i => β.x i t

/-- The velocities of the strands. -/
def vel (β : Braid n) (t : ℝ) : Fin n → ℂ := fun i => deriv (β.x i) t

theorem pos_continuousOn (β : Braid n) : ContinuousOn (pos β) (Icc 0 1) :=
  continuousOn_pi.2 fun i => β.cont i

theorem hasDerivAt_pos (β : Braid n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (htc : t ∉ β.corners) :
    HasDerivAt (pos β) (vel β t) t :=
  hasDerivAt_pi.2 fun i => ((β.smooth i t ht htc).differentiableAt (by simp)).hasDerivAt

theorem measurable_vel (β : Braid n) : Measurable (vel β) :=
  measurable_pi_iff.2 fun i => measurable_deriv (β.x i)

theorem pos_lipschitz {β : Braid n} {s₀ ρ₀ B : ℝ} (hβ : β.Within s₀ ρ₀ B) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (i : Fin n) : ‖pos β b i - pos β a i‖ ≤ B * (b - a) := by
  have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  refine lipschitz_off_finite β.corners hab ((β.cont i).mono hsub) fun t ht htc => ?_
  have ht' := hsub (Ioo_subset_Icc_self ht)
  exact ⟨(β.smooth i t ht' htc).differentiableAt (by simp), hβ.2 i t ht' htc⟩

/-- The labels for the rounding at the `k`-th of `2 M` times. -/
def label (σ : Equiv.Perm (Fin n)) (M k : ℕ) (i : Fin n) : ℕ :=
  if k = 2 * M then σ i else i + n * (k % 2)

theorem label_lt (σ : Equiv.Perm (Fin n)) (M k : ℕ) (i : Fin n) : label σ M k i < 2 * n := by
  have h1 := i.isLt
  have h2 := (σ i).isLt
  rw [label]
  split_ifs
  · omega
  · rcases Nat.mod_two_eq_zero_or_one k with h3 | h3 <;> rw [h3] <;> omega

theorem label_ne (σ : Equiv.Perm (Fin n)) (M k : ℕ) {i j : Fin n} (hij : i ≠ j) :
    label σ M k i ≠ label σ M k j := by
  have h1 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have h2 : (σ i : ℕ) ≠ σ j := fun h => hij (σ.injective (Fin.ext h))
  rw [label, label]
  split_ifs
  · exact h2
  · omega

theorem label_ne_succ (σ : Equiv.Perm (Fin n)) {M k : ℕ} (hk : k < 2 * M) (i j : Fin n) :
    label σ M k i ≠ label σ M (k + 1) j := by
  have h1 := i.isLt
  have h2 := j.isLt
  have h3 := (σ j).isLt
  rw [label, label, ite_eq_right hk.ne]
  split_ifs with h
  · have : k % 2 = 1 := by omega
    rw [this]
    omega
  · rcases Nat.mod_two_eq_zero_or_one k with h4 | h4
    · have h5 : (k + 1) % 2 = 1 := by omega
      rw [h4, h5]
      omega
    · have h5 : (k + 1) % 2 = 0 := by omega
      rw [h4, h5]
      omega

/-- **The integral along a braid is small.** -/
theorem Good.braid {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {ρ s ε r s₀ ρ₀ B : ℝ} (hl : Good l ρ s ε)
    {β : Braid n} (hβ : β.Within s₀ ρ₀ B) (hr : 0 < r) (hsr : s ≤ r) (h1 : 100 * r ≤ s₀)
    (h2 : ρ₀ + 5 * r ≤ ρ) (h3 : 8 * s * (2 * n) ≤ r) (hB : 0 ≤ B) {M : ℕ} (hM : 0 < M)
    (hBM : B ≤ 2 * M * r) :
    |β.integral l| ≤ (2 * B + 2 * M * (8 + n * (53 * n + 8))) * ε := by
  have hs := hl.hs
  have hε := hl.hε
  obtain ⟨σ, hσ⟩ := β.perm
  have hK : (0 : ℝ) < 2 * M := by have : (0 : ℝ) < M := by exact_mod_cast hM
                                  positivity
  set a : ℕ → ℝ := fun k => k / (2 * M) with ha
  have ha0 : a 0 = 0 := by simp [ha]
  have ha1 : a (2 * M) = 1 := by
    simp only [ha]; push_cast; exact div_self hK.ne'
  have hstep : ∀ k, a (k + 1) - a k = 1 / (2 * M) := fun k => by
    simp only [ha]; push_cast; ring
  have hle : ∀ k, a k ≤ a (k + 1) := fun k => by
    have : 0 ≤ 1 / (2 * (M : ℝ)) := by positivity
    linarith [hstep k]
  have hpos : ∀ k, 0 ≤ a k := fun k => by simp only [ha]; positivity
  have hone : ∀ k ≤ 2 * M, a k ≤ 1 := fun k hk => by
    simp only [ha]
    rw [div_le_one hK]
    exact_mod_cast hk
  have hcen : ∀ t ∈ Icc (0 : ℝ) 1, Center ρ s r (pos β t) := fun t ht =>
    ⟨hr, hsr, fun k => by linarith [(hβ.1 t ht).1 k, show ‖pos β t k‖ = ‖β.x k t‖ from rfl],
      fun k m hkm => h1.trans ((hβ.1 t ht).2 k m hkm)⟩
  have hBr : B * (1 / (2 * M)) ≤ r := by
    rw [mul_one_div, div_le_iff₀ hK]
    linarith
  -- the points stay close to their places during one step
  have hmove : ∀ k < 2 * M, ∀ t ∈ Icc (a k) (a (k + 1)), ∀ i, ‖pos β t i - pos β (a k) i‖ ≤ r := by
    intro k hk t ht i
    refine (pos_lipschitz hβ (hpos k) ht.1 (ht.2.trans (hone (k + 1) hk)) i).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hB) hBr
    linarith [hstep k, ht.2]
  set P : ℕ → Fin n → ℂ := fun k => grid s (pos β (a k)) (label σ M k) with hP
  have hPn : ∀ k i, ‖P k i - pos β (a k) i‖ ≤ r := fun k i =>
    (grid_near hs _ _ (label_lt σ M k) i).trans h3
  set F : ℕ → ℝ := fun k => J l (pos β (a k)) (P k) - pot l (pos β (a k)) with hF
  set f : ℝ → ℝ := fun t => l (pos β t) (vel β t) with hf
  have hlc : ContinuousOn (fun t => l (pos β t)) (Icc 0 1) :=
    hl.smooth.continuousOn.comp (pos_continuousOn β) fun t ht =>
      ⟨fun i _ => β.mem i t ht, β.sep t ht⟩
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ β.corners → ‖vel β t‖ ≤ B := fun t ht htc =>
    (pi_norm_le_iff_of_nonneg hB).2 fun i => hβ.2 i t ht htc
  have hsubI : ∀ k < 2 * M, Icc (a k) (a (k + 1)) ⊆ Icc 0 1 := fun k hk =>
    Icc_subset_Icc (hpos k) (hone (k + 1) hk)
  have hint : ∀ k < 2 * M, IntervalIntegrable f volume (a k) (a (k + 1)) := fun k hk =>
    intervalIntegrable_form (hle k) (hlc.mono (hsubI k hk)) (measurable_vel β).aestronglyMeasurable
      β.corners fun t ht htc => hvel t (hsubI k hk (Ioo_subset_Icc_self ht)) htc
  have hpiece : ∀ k ∈ Finset.range (2 * M), |(∫ t in (a k)..(a (k + 1)), f t) - (F k - F (k + 1))| ≤
      (2 * B * (1 / (2 * M)) + (8 + n * (53 * n + 8))) * ε := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk1 : a k ∈ Icc (0 : ℝ) 1 := ⟨hpos k, hone k hk.le⟩
    have hC := hcen (a k) hk1
    have n0 : Near r (pos β (a k)) (pos β (a k)) := fun i => by
      rw [sub_self, norm_zero]; positivity
    have nt : ∀ t ∈ Icc (a k) (a (k + 1)), Near r (pos β (a k)) (pos β t) := fun t ht i => by
      linarith [hmove k hk t ht i]
    have n1 := nt (a (k + 1)) (right_mem_Icc.2 (hle k))
    have n2 : Near r (pos β (a k)) (P k) := fun i => by linarith [hPn k i]
    have n3 : Near r (pos β (a k)) (P (k + 1)) := fun i => by
      have h4 := hPn (k + 1) i
      have h5 := hmove k hk (a (k + 1)) (right_mem_Icc.2 (hle k)) i
      have h6 : P (k + 1) i - pos β (a k) i = (P (k + 1) i - pos β (a (k + 1)) i) +
        (pos β (a (k + 1)) i - pos β (a k) i) := by ring
      rw [h6]
      refine (norm_add_le _ _).trans ?_
      linarith
    have c1 := hl.curve (c := pos β (a k)) (γ := pos β) (γ' := vel β) (hle k)
      ((pos_continuousOn β).mono (hsubI k hk)) β.corners
      (fun t ht htc => hasDerivAt_pos β (hsubI k hk (Ioo_subset_Icc_self ht)) htc)
      (measurable_vel β).aestronglyMeasurable
      (fun t ht htc => hvel t (hsubI k hk (Ioo_subset_Icc_self ht)) htc)
      (fun t ht => by
        have h4 := hC.tri hs n0 (nt t ht) (nt t ht)
        refine ⟨fun k => (h4.1 k).1, fun k => (h4.1 k).2.1, fun k m hkm => ?_⟩
        obtain ⟨e, he, h5, h6, -⟩ := h4.2 k m hkm
        exact ⟨e, he, h5, h6⟩)
    rw [seg_self, sub_zero, hstep k] at c1
    have t1 := hl.J_tri (hC.tri hs n0 n2 n3)
    have t2 := hl.J_tri (hC.tri hs n0 n3 n1)
    have t3 := hl.step hC n2 n3 (fun i j hij => grid_gap hs _ _ (label_lt σ M k) (label_lt σ M k)
        (label_ne σ M k hij))
      (fun i j _ => grid_gap hs _ _ (label_lt σ M k) (label_lt σ M (k + 1)) (label_ne_succ σ hk i j))
      (fun i j hij => grid_gap hs _ _ (label_lt σ M (k + 1)) (label_lt σ M (k + 1))
        (label_ne σ M (k + 1) hij))
    have s1 := J_symm l (pos β (a (k + 1))) (P (k + 1))
    have s2 : J l (pos β (a k)) (pos β (a (k + 1))) = pot l (pos β (a k)) +
      seg l (pos β (a k)) (pos β (a (k + 1))) - pot l (pos β (a (k + 1))) := rfl
    have hFk : F k - F (k + 1) = J l (pos β (a k)) (P k) - pot l (pos β (a k)) -
      (J l (pos β (a (k + 1))) (P (k + 1)) - pot l (pos β (a (k + 1)))) := rfl
    rw [hFk]
    have hfi : (∫ t in (a k)..(a (k + 1)), f t) = ∫ t in (a k)..(a (k + 1)), l (pos β t) (vel β t) := rfl
    rw [hfi]
    rw [abs_le] at *
    constructor <;> nlinarith [c1.1, c1.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]
  have hend : F (2 * M) = F 0 := by
    have e1 : pos β (a (2 * M)) = pos β (a 0) ∘ σ := by
      funext i
      rw [ha1, ha0]
      exact hσ i
    have e2 : P (2 * M) = P 0 ∘ σ := by
      simp only [hP]
      rw [e1]
      funext i
      have h4 : label σ M 0 (σ i) = σ i := by rw [label, ite_eq_right (by omega)]; simp
      have h5 : label σ M (2 * M) i = σ i := by rw [label, ite_eq_left rfl]
      simp only [grid, Function.comp_apply, h4, h5]
    simp only [hF]
    rw [e1, e2, J_perm hl.symm, pot_perm hl.symm]
  have htot : β.integral l = ∑ k ∈ Finset.range (2 * M), ∫ t in (a k)..(a (k + 1)), f t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint, ha0, ha1]
    rfl
  have htel : ∑ k ∈ Finset.range (2 * M), (F k - F (k + 1)) = 0 := by
    rw [Finset.sum_range_sub', hend, sub_self]
  have h4 : β.integral l = ∑ k ∈ Finset.range (2 * M),
      ((∫ t in (a k)..(a (k + 1)), f t) - (F k - F (k + 1))) := by
    rw [Finset.sum_sub_distrib, htel, sub_zero, htot]
  rw [h4]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hpiece).trans ?_)
  rw [Finset.card_range, nsmul_eq_mul]
  push_cast
  refine le_of_eq ?_
  field_simp

end Along

end BraidForm

/-- Every braid has such bounds. -/
theorem Braid.exists_within {n : ℕ} (β : Braid n) : ∃ s₀ ρ₀ B : ℝ, 0 < s₀ ∧ ρ₀ < 1 ∧
    β.Within s₀ ρ₀ B := by
  obtain ⟨B, hB⟩ := β.bdd
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by simp⟩
  have h1 : ∀ i j, ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Icc (0 : ℝ) 1, i ≠ j → m ≤ ‖β.x i t - β.x j t‖ := by
    intro i j
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun _ _ h => absurd hij h⟩
    obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn hne ((β.cont i).sub (β.cont j)).norm
    exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 fun h => hij (β.sep t ht h)), fun r hr _ => hmin hr⟩
  have h2 : ∀ i, ∃ m : ℝ, m < 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖β.x i t‖ ≤ m := by
    intro i
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn hne (β.cont i).norm
    exact ⟨_, by simpa using β.mem i t ht, fun r hr => hmax hr⟩
  choose m hm hm' using h1
  choose M hM hM' using h2
  obtain ⟨s₀, hs₀, hs₀'⟩ : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ i j, s₀ ≤ m i j := by
    have h3 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, r ≤ m i j :=
      Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_le_nhds (hm i j))
    obtain ⟨r, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
    exact ⟨r, h5, h4⟩
  obtain ⟨ρ₀, hρ₀, hρ₀'⟩ : ∃ ρ₀ : ℝ, ρ₀ < 1 ∧ ∀ i, M i ≤ ρ₀ := by
    have h3 : ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ i, M i ≤ r :=
      Filter.eventually_all.2 fun i =>
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_ge_nhds (hM i))
    obtain ⟨r, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
    exact ⟨r, h5, h4⟩
  exact ⟨s₀, ρ₀, B, hs₀, hρ₀, fun t ht => ⟨fun i => (hM' i t ht).trans (hρ₀' i), fun i j hij =>
    (hs₀' i j).trans (hm' i j t ht hij)⟩, hB⟩

/-- **A closed symmetric form with the period zero** has a small integral along every braid: for the braids
with given bounds there are a compact set of separated configurations, a set of circles, and a constant `C`,
such that the integral is at most `C ε` if on this set `dλ` is at most `ε`, and if the integrals along the
circles are at most `ε`. A circle has one strand on it, one strand in its centre, and the others outside. -/
theorem braid_integral_small (n : ℕ) {s₀ ρ₀ B : ℝ} (hs : 0 < s₀) (hρ : ρ₀ < 1) :
    ∃ (ρ s C : ℝ), 0 < ρ ∧ ρ < 1 ∧ 0 < s ∧ 0 < C ∧ ∀ β : Braid n, β.Within s₀ ρ₀ B →
    ∀ (l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ) (ε : ℝ), 0 ≤ ε → ContDiffOn ℝ 1 l (polydisc n ∩
        {x | Function.Injective x}) → SymmForm l →
      (∀ x ∈ separated n ρ s, ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → |extD l x u v| ≤ ε) →
      (∀ (i j : Fin n) (x : Fin n → ℂ), i ≠ j →
        (∀ t : ℝ, Function.update x i (x j + s * exp (2 * Real.pi * I * t)) ∈ separated n ρ s) →
        |∫ t in (0 : ℝ)..1, l (Function.update x i (x j + s * exp (2 * Real.pi * I * t)))
          (Pi.single i (2 * Real.pi * I * s * exp (2 * Real.pi * I * t)))| ≤ ε) →
      |β.integral l| ≤ C * ε := by
  set ρ₁ := max ρ₀ 0 with hρ₁
  have h1 : ρ₁ < 1 := max_lt hρ one_pos
  have h0 : 0 ≤ ρ₁ := le_max_right _ _
  set B₁ := max B 0 with hB₁
  have hB0 : 0 ≤ B₁ := le_max_right _ _
  set r := min (s₀ / 100) ((1 - ρ₁) / 10) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by linarith)
  have hr1 : r ≤ s₀ / 100 := min_le_left _ _
  have hr2 : r ≤ (1 - ρ₁) / 10 := min_le_right _ _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set s := r / (16 * (n + 1)) with hs'
  have hs0 : 0 < s := by positivity
  have hsr : 16 * (n + 1) * s = r := by rw [hs']; field_simp
  obtain ⟨M, hM⟩ := exists_nat_ge (B₁ / (2 * r) + 1)
  have hM0 : 0 < M := by
    have h2 : 0 ≤ B₁ / (2 * r) := by positivity
    have h3 : (0 : ℝ) < M := by linarith
    exact_mod_cast h3
  have hBM : B₁ ≤ 2 * M * r := by
    have h2 : B₁ / (2 * r) ≤ M := by linarith
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  refine ⟨(1 + ρ₁) / 2, s, 2 * B₁ + 2 * M * (8 + n * (53 * n + 8)) + 1, by linarith, by linarith, hs0,
    by positivity, fun β hβ l ε hε hl hsymm hcl hcirc => ?_⟩
  have hgood : BraidForm.Good l ((1 + ρ₁) / 2) s ε :=
    { hρ := by linarith
      hs := hs0
      hε := hε
      smooth := hl
      closed := hcl
      symm := hsymm
      hρ2 := by linarith
      hsn := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      circ := hcirc }
  have hβ' : β.Within s₀ ρ₁ B₁ :=
    ⟨fun t ht => ⟨fun i => ((hβ.1 t ht).1 i).trans (le_max_left _ _), (hβ.1 t ht).2⟩,
      fun i t ht htc => (hβ.2 i t ht htc).trans (le_max_left _ _)⟩
  refine (hgood.braid hβ' hr0 (by nlinarith) (by linarith) (by linarith) (by nlinarith) hB0 hM0
    hBM).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) hε

/-- The form `∑ i < j, d arg (x i - x j)`. -/
def angleForm {n : ℕ} (x : Fin n → ℂ) : (Fin n → ℂ) →L[ℝ] ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (x i - x j)⁻¹).comp
    ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℝ] ℂ) - ContinuousLinearMap.proj j))

namespace BraidForm

section Angle

variable {n : ℕ}

theorem angleForm_apply (x v : Fin n → ℂ) :
    angleForm x v = ∑ i, ∑ j ∈ Finset.Ioi i, ((x i - x j)⁻¹ * (v i - v j)).im := by
  simp [angleForm, -mul_im, -im_sum, mul_sub, Finset.sum_sub_distrib]

/-- A symmetric sum over pairs. -/
theorem sum_pairs {f : Fin n → Fin n → ℝ} (h : ∀ i j, f i j = f j i) (h0 : ∀ i, f i i = 0) :
    2 * ∑ i, ∑ j ∈ Finset.Ioi i, f i j = ∑ i, ∑ j, f i j := by
  have h1 : ∀ i : Fin n, ∑ j, f i j = ∑ j ∈ Finset.Ioi i, f i j + ∑ j ∈ Finset.Iio i, f i j := by
    intro i
    have h2 : (Finset.univ : Finset (Fin n)) = insert i (Finset.Ioi i ∪ Finset.Iio i) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio,
        true_iff]
      rcases lt_trichotomy i j with h3 | h3 | h3
      · exact Or.inr (Or.inl h3)
      · exact Or.inl h3.symm
      · exact Or.inr (Or.inr h3)
    rw [h2, Finset.sum_insert (by simp), h0, zero_add, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro j h3 h4
    rw [Finset.mem_Ioi] at h3
    rw [Finset.mem_Iio] at h4
    exact lt_asymm h3 h4
  have h2 : ∑ i : Fin n, ∑ j ∈ Finset.Iio i, f i j = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f i j := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.Ioi j) (by simp)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h j i
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, h2]
  ring

theorem two_angleForm (x v : Fin n → ℂ) :
    2 * angleForm x v = ∑ i, ∑ j, ((x i - x j)⁻¹ * (v i - v j)).im := by
  rw [angleForm_apply]
  refine sum_pairs (f := fun i j => ((x i - x j)⁻¹ * (v i - v j)).im) (fun i j => ?_) fun i => by simp
  rw [← neg_sub (x j), ← neg_sub (v j), inv_neg, neg_mul_neg]

theorem angleForm_symm : SymmForm (angleForm (n := n)) := by
  intro σ x v
  have h1 := two_angleForm (x ∘ σ) (v ∘ σ)
  have h2 := two_angleForm x v
  have h3 : ∑ i, ∑ j, (((x ∘ σ) i - (x ∘ σ) j)⁻¹ * ((v ∘ σ) i - (v ∘ σ) j)).im =
      ∑ i, ∑ j, ((x i - x j)⁻¹ * (v i - v j)).im := by
    simp only [Function.comp_apply]
    rw [← Equiv.sum_comp σ (fun i => ∑ j, ((x i - x j)⁻¹ * (v i - v j)).im)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Equiv.sum_comp σ (fun j => ((x (σ i) - x j)⁻¹ * (v (σ i) - v j)).im)
  linarith

theorem angleForm_contDiffOn : ContDiffOn ℝ 1 (angleForm (n := n)) {x | Function.Injective x} := by
  unfold angleForm
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j hj => ?_
  have hij : i ≠ j := (Finset.mem_Ioi.1 hj).ne
  have h1 : ContDiffOn ℝ 1 (fun x : Fin n → ℂ => (x i - x j)⁻¹) {x | Function.Injective x} := by
    refine ContDiffOn.inv ?_ fun x hx => sub_ne_zero.2 fun h => hij (hx h)
    exact (by fun_prop : ContDiff ℝ 1 fun x : Fin n → ℂ => x i - x j).contDiffOn
  exact contDiffOn_const.clm_comp
    (((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn h1).clm_comp contDiffOn_const)

theorem angleForm_differentiableAt {x : Fin n → ℂ} (hx : Function.Injective x) :
    DifferentiableAt ℝ (angleForm (n := n)) x :=
  (angleForm_contDiffOn.differentiableOn one_ne_zero).differentiableAt (isOpen_injective.mem_nhds hx)

theorem fderiv_angleForm {x : Fin n → ℂ} (hx : Function.Injective x) (u v : Fin n → ℂ) :
    fderiv ℝ (angleForm (n := n)) x u v = ∑ i, ∑ j ∈ Finset.Ioi i,
      (-(u i - u j) / (x i - x j) ^ 2 * (v i - v j)).im := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hx0 : x + (0 : ℝ) • u = x := by rw [zero_smul, add_zero]
  have h2 : HasDerivAt (fun t : ℝ => angleForm (x + t • u) v) (fderiv ℝ (angleForm (n := n)) x u v) 0 := by
    have h3 : HasFDerivAt (angleForm (n := n)) (fderiv ℝ (angleForm (n := n)) x) (x + (0 : ℝ) • u) := by
      rw [hx0]; exact (angleForm_differentiableAt hx).hasFDerivAt
    have h4 : HasDerivAt (fun t : ℝ => angleForm (x + t • u)) (fderiv ℝ (angleForm (n := n)) x u) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => x + t • u) (0 : ℝ) h3 h1
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
  refine h2.unique ?_
  simp only [angleForm_apply]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j hj => ?_
  have hij : x i - x j ≠ 0 := sub_ne_zero.2 fun h => (Finset.mem_Ioi.1 hj).ne (hx h)
  have h4 : ∀ k, HasDerivAt (fun t : ℝ => (x + t • u) k) (u k) 0 := fun k => hasDerivAt_pi.1 h1 k
  have h5 := ((h4 i).sub (h4 j)).inv (by simpa using hij)
  have h6 := h5.mul_const (v i - v j)
  have h7 := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h6
  refine h7.congr_deriv ?_
  simp only [imCLM_apply, Pi.sub_apply, hx0]

theorem extD_angleForm {x : Fin n → ℂ} (hx : Function.Injective x) (u v : Fin n → ℂ) :
    extD (angleForm (n := n)) x u v = 0 := by
  rw [extD, fderiv_angleForm hx, fderiv_angleForm hx, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

/-! ### The integral along a braid -/

/-- The derivative of a continuous logarithm. -/
theorem hasDerivAt_of_exp {φ p : ℝ → ℂ} {p' : ℂ} {t : ℝ} (hφ : ContinuousAt φ t)
    (h : ∀ᶠ r in 𝓝 t, p r = exp (φ r)) (hp : HasDerivAt p p' t) : HasDerivAt φ (p' / p t) t := by
  have h0 : p t = exp (φ t) := h.self_of_nhds
  have hne : p t ≠ 0 := by rw [h0]; exact exp_ne_zero _
  have h1 : HasDerivAt (fun r => p r / p t) (p' / p t) t := hp.div_const _
  have h2 : HasDerivAt (fun r => φ t + log (p r / p t)) (p' / p t) t := by
    have h3 := (h1.clog_real (by rw [div_self hne]; exact one_mem_slitPlane)).const_add (φ t)
    rwa [div_self hne, div_one] at h3
  refine h2.congr_of_eventuallyEq ?_
  have h4 : ∀ᶠ r in 𝓝 t, |(φ r - φ t).im| < Real.pi := by
    have h5 : ContinuousAt (fun r => |(φ r - φ t).im|) t :=
      (continuous_im.continuousAt.comp (hφ.sub continuousAt_const)).abs
    refine h5.eventually_lt continuousAt_const ?_
    simpa using Real.pi_pos
  filter_upwards [h, h4] with r hr hr'
  rw [hr, h0, ← exp_sub, log_exp (abs_lt.1 hr').1 (abs_lt.1 hr').2.le]
  ring

theorem hasDerivAt_prod_log {ι : Type} (S : Finset ι) {f : ι → ℝ → ℂ} {f' : ι → ℂ} {t : ℝ}
    (h : ∀ k ∈ S, HasDerivAt (f k) (f' k) t) (h0 : ∀ k ∈ S, f k t ≠ 0) :
    HasDerivAt (fun r => ∏ k ∈ S, f k r) ((∑ k ∈ S, f' k / f k t) * ∏ k ∈ S, f k t) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℂ)
  | insert k S hk ih =>
    have h1 := ih (fun m hm => h m (Finset.mem_insert_of_mem hm)) fun m hm =>
      h0 m (Finset.mem_insert_of_mem hm)
    have h2 := (h k (Finset.mem_insert_self _ _)).mul h1
    have h3 := h0 k (Finset.mem_insert_self _ _)
    have h4 : (fun r => ∏ m ∈ insert k S, f m r) = f k * fun r => ∏ m ∈ S, f m r := by
      funext r
      rw [Finset.prod_insert hk, Pi.mul_apply]
    rw [h4, Finset.sum_insert hk, Finset.prod_insert hk]
    refine h2.congr_deriv ?_
    field_simp

theorem integral_angleForm (β : Braid n) (b : ℤ) (hb : β.HasExponent b) :
    β.integral angleForm = Real.pi * b := by
  obtain ⟨φ, hφ, hφe, hφ1⟩ := hb
  obtain ⟨B, hB⟩ := β.bdd
  have hγ : ContinuousOn (fun t => fun i => β.x i t) (Icc (0 : ℝ) 1) := continuousOn_pi.2 fun i => β.cont i
  have hB' : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ β.corners → ‖fun i => deriv (β.x i) t‖ ≤ max B 0 :=
    fun t ht htc => (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i =>
      (hB i t (Ioo_subset_Icc_self ht) htc).trans (le_max_left _ _)
  have hint : IntervalIntegrable (fun t => angleForm (fun i => β.x i t) (fun i => deriv (β.x i) t))
      volume 0 1 :=
    intervalIntegrable_form zero_le_one
      (angleForm_contDiffOn.continuousOn.comp hγ fun t ht => β.sep t ht)
      (measurable_pi_iff.2 fun i => measurable_deriv (β.x i)).aestronglyMeasurable β.corners hB'
  have hder : ∀ t ∈ Ioo (0 : ℝ) 1 \ (β.corners : Set ℝ), HasDerivAt (fun t => (φ t).im / 2)
      (angleForm (fun i => β.x i t) (fun i => deriv (β.x i) t)) t := by
    rintro t ⟨ht, htc⟩
    have ht' := Ioo_subset_Icc_self ht
    have hnh : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hne : ∀ i, ∀ j ∈ Finset.Ioi i, β.x i t - β.x j t ≠ 0 := fun i j hj =>
      sub_ne_zero.2 fun h => (Finset.mem_Ioi.1 hj).ne (β.sep t ht' h)
    have h1 : ∀ i, HasDerivAt (β.x i) (deriv (β.x i) t) t := fun i =>
      ((β.smooth i t ht' htc).differentiableAt (by simp)).hasDerivAt
    have h2 : ∀ i, HasDerivAt (fun t => ∏ j ∈ Finset.Ioi i, (β.x i t - β.x j t) ^ 2)
        ((∑ j ∈ Finset.Ioi i, 2 * (β.x i t - β.x j t) * (deriv (β.x i) t - deriv (β.x j) t) /
          (β.x i t - β.x j t) ^ 2) * ∏ j ∈ Finset.Ioi i, (β.x i t - β.x j t) ^ 2) t := fun i =>
      hasDerivAt_prod_log _ (f := fun j t => (β.x i t - β.x j t) ^ 2)
        (f' := fun j => 2 * (β.x i t - β.x j t) * (deriv (β.x i) t - deriv (β.x j) t))
        (fun j _ => by simpa using ((h1 i).fun_sub (h1 j)).fun_pow 2) fun j hj => pow_ne_zero _ (hne i j hj)
    have hne2 : ∀ i, ∏ j ∈ Finset.Ioi i, (β.x i t - β.x j t) ^ 2 ≠ 0 := fun i =>
      Finset.prod_ne_zero_iff.2 fun j hj => pow_ne_zero _ (hne i j hj)
    have h3 := hasDerivAt_prod_log Finset.univ (fun i _ => h2 i) fun i _ => hne2 i
    have h4 := hasDerivAt_of_exp (hφ.continuousAt hnh)
      (Filter.eventually_of_mem hnh fun r hr => hφe r hr) h3
    rw [mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.2 fun i _ => hne2 i)] at h4
    have h5 := (imCLM.hasFDerivAt.comp_hasDerivAt t h4).div_const 2
    refine h5.congr_deriv ?_
    rw [angleForm_apply, imCLM_apply, im_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_div_cancel_right₀ _ (hne2 i), im_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h6 := hne i j hj
    have h7 : 2 * (β.x i t - β.x j t) * (deriv (β.x i) t - deriv (β.x j) t) / (β.x i t - β.x j t) ^ 2 =
        ((2 : ℝ) : ℂ) * ((β.x i t - β.x j t)⁻¹ * (deriv (β.x i) t - deriv (β.x j) t)) := by
      push_cast
      field_simp
    rw [h7, im_ofReal_mul]
    ring
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le (fun t => (φ t).im / 2) _ zero_le_one
    β.corners.countable_toSet ((continuous_im.comp_continuousOn hφ).div_const 2) hder hint
  rw [Braid.integral, hftc, ← sub_div, ← sub_im, hφ1]
  have : (2 * Real.pi * I * b : ℂ) = ((2 * Real.pi * b : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, im_ofReal_mul, I_im]
  ring

end Angle

section Period

variable {n : ℕ}

/-- The angle form on a vector that moves the point `i` only. -/
theorem angleForm_single (x : Fin n → ℂ) (i : Fin n) (w : ℂ) :
    angleForm x (Pi.single i w) = ∑ k ∈ Finset.univ.erase i, ((x i - x k)⁻¹ * w).im := by
  have h1 := two_angleForm x (Pi.single i w)
  have h2 : ∀ k ∈ Finset.univ.erase i, ∑ m, ((x k - x m)⁻¹ *
      ((Pi.single i w : Fin n → ℂ) k - (Pi.single i w : Fin n → ℂ) m)).im = ((x i - x k)⁻¹ * w).im := by
    intro k hk
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne hki, zero_sub, ← neg_sub (x i), inv_neg, neg_mul_neg]
    · intro m _ hm
      rw [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hm, sub_self, mul_zero, zero_im]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h3 : ∑ m, ((x i - x m)⁻¹ * ((Pi.single i w : Fin n → ℂ) i - (Pi.single i w : Fin n → ℂ) m)).im =
      ∑ k ∈ Finset.univ.erase i, ((x i - x k)⁻¹ * w).im := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, sub_self, mul_zero, zero_im, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk), sub_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h3, Finset.sum_congr rfl h2] at h1
  linarith

theorem hasDerivAt_exp_turn (t : ℝ) : HasDerivAt (fun t : ℝ => exp (2 * Real.pi * I * t))
    (2 * Real.pi * I * exp (2 * Real.pi * I * t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * I * t : ℂ)) (2 * Real.pi * I) t := by
    simpa using (ofRealCLM.hasDerivAt (x := t)).const_mul (2 * Real.pi * I : ℂ)
  exact h1.cexp.congr_deriv (by ring)

/-- The angle around a point outside of the circle has the period zero. -/
theorem period_outside {d : ℂ} {s : ℝ} (hs : 0 < s) (hd : s < ‖d‖) :
    ∫ t in (0 : ℝ)..1, ((d + s * exp (2 * Real.pi * I * t))⁻¹ *
      (2 * Real.pi * I * s * exp (2 * Real.pi * I * t))).im = 0 := by
  have hd0 : d ≠ 0 := norm_pos_iff.1 (hs.trans hd)
  have hz : ∀ t : ℝ, ‖(s / d : ℂ) * exp (2 * Real.pi * I * t)‖ < 1 := fun t => by
    rw [norm_mul, exp_turn_norm, mul_one, norm_div, norm_real, Real.norm_of_nonneg hs.le,
      div_lt_one (hs.trans hd)]
    exact hd
  have hne : ∀ t : ℝ, d + s * exp (2 * Real.pi * I * t) ≠ 0 := fun t h => by
    have h1 : 1 + (s / d : ℂ) * exp (2 * Real.pi * I * t) = 0 := by
      field_simp
      linear_combination h
    exact slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one (hz t)) h1
  have hder : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => (log (1 + (s / d : ℂ) * exp (2 * Real.pi * I * t))).im)
      ((d + s * exp (2 * Real.pi * I * t))⁻¹ * (2 * Real.pi * I * s * exp (2 * Real.pi * I * t))).im
      t := by
    intro t
    have h1 := (((hasDerivAt_exp_turn t).const_mul (s / d : ℂ)).const_add 1).clog_real
      (mem_slitPlane_of_norm_lt_one (hz t))
    have h2 := imCLM.hasFDerivAt.comp_hasDerivAt t h1
    refine h2.congr_deriv ?_
    rw [imCLM_apply]
    congr 1
    have h3 := hne t
    have h4 : 1 + (s / d : ℂ) * exp (2 * Real.pi * I * t) = (d + s * exp (2 * Real.pi * I * t)) / d := by
      field_simp
    rw [h4]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)]
  · have h1 := exp_turn_add_one 0
    rw [zero_add] at h1
    rw [h1, sub_self]
  · refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_im.comp (((by fun_prop : Continuous fun t : ℝ =>
      d + s * exp (2 * Real.pi * I * t)).inv₀ hne).mul (by fun_prop))

/-- The points that do not lie on the circle and not in its centre are outside of it. -/
theorem outside {d : ℂ} {s : ℝ} (hs : 0 < s) (h0 : s ≤ ‖d‖)
    (h : ∀ t : ℝ, s ≤ ‖d + s * exp (2 * Real.pi * I * t)‖) : s < ‖d‖ := by
  have hd : 0 < ‖d‖ := hs.trans_le h0
  have hd' : (‖d‖ : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 := h (arg (-d) / (2 * Real.pi))
  have h2 : (2 * Real.pi * I * (arg (-d) / (2 * Real.pi) : ℝ) : ℂ) = arg (-d) * I := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  have h3 := norm_mul_exp_arg_mul_I (-d)
  rw [norm_neg] at h3
  have h4 : d + s * exp (arg (-d) * I) = ((‖d‖ - s : ℝ) : ℂ) * -exp (arg (-d) * I) := by
    push_cast
    linear_combination h3
  rw [h2, h4, norm_mul, norm_neg, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg (sub_nonneg.2 h0)] at h1
  linarith

theorem angleForm_period {ρ s : ℝ} (hs : 0 < s) {i j : Fin n} (hij : i ≠ j) {x : Fin n → ℂ}
    (hx : ∀ t : ℝ, Function.update x i (x j + s * exp (2 * Real.pi * I * t)) ∈ separated n ρ s) :
    ∫ t in (0 : ℝ)..1, angleForm (Function.update x i (x j + s * exp (2 * Real.pi * I * t)))
      (Pi.single i (2 * Real.pi * I * s * exp (2 * Real.pi * I * t))) = 2 * Real.pi := by
  have h1 : ∀ k, k ≠ i → ∀ t : ℝ, s ≤ ‖(x j - x k) + s * exp (2 * Real.pi * I * t)‖ := by
    intro k hk t
    have := (hx t).2 i k hk.symm
    rw [Function.update_self, Function.update_of_ne hk] at this
    convert this using 2
    ring
  have hne : ∀ k, k ≠ i → ∀ t : ℝ, (x j - x k) + s * exp (2 * Real.pi * I * t) ≠ 0 := fun k hk t h => by
    have := h1 k hk t
    rw [h, norm_zero] at this
    linarith
  have h2 : ∀ t : ℝ, angleForm (Function.update x i (x j + s * exp (2 * Real.pi * I * t)))
      (Pi.single i (2 * Real.pi * I * s * exp (2 * Real.pi * I * t))) =
      ∑ k ∈ Finset.univ.erase i, (((x j - x k) + s * exp (2 * Real.pi * I * t))⁻¹ *
        (2 * Real.pi * I * s * exp (2 * Real.pi * I * t))).im := by
    intro t
    rw [angleForm_single]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    congr 3
    ring
  simp only [h2]
  rw [intervalIntegral.integral_finsetSum fun k hk => ?_]
  · rw [Finset.sum_eq_single j]
    · have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      have h3 : ∀ t : ℝ, (((x j - x j) + s * exp (2 * Real.pi * I * t))⁻¹ *
          (2 * Real.pi * I * s * exp (2 * Real.pi * I * t))).im = 2 * Real.pi := by
        intro t
        have h4 : ((x j - x j) + s * exp (2 * Real.pi * I * t))⁻¹ *
            (2 * Real.pi * I * s * exp (2 * Real.pi * I * t)) = ((2 * Real.pi : ℝ) : ℂ) * I := by
          have h5 := exp_ne_zero (2 * Real.pi * I * t)
          rw [sub_self, zero_add]
          push_cast
          field_simp
        rw [h4, im_ofReal_mul, I_im, mul_one]
      simp only [h3]
      simp
    · intro k hk hkj
      have hki := Finset.ne_of_mem_erase hk
      refine period_outside hs (outside hs ?_ (h1 k hki))
      have := (hx 0).2 j k hkj.symm
      rwa [Function.update_of_ne hij.symm, Function.update_of_ne hki] at this
    · intro h
      exact absurd (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩) h
  · refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_im.comp (((by fun_prop : Continuous fun t : ℝ =>
      (x j - x k) + s * exp (2 * Real.pi * I * t)).inv₀ (hne k (Finset.ne_of_mem_erase hk))).mul
        (by fun_prop))

/-- The integrand on a circle is continuous. -/
theorem circle_continuous {l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} {ρ s : ℝ} (hρ : ρ < 1) (hs : 0 < s)
    (hl : ContDiffOn ℝ 1 l (polydisc n ∩ {x | Function.Injective x})) {i j : Fin n} {x : Fin n → ℂ}
    (hx : ∀ t : ℝ, Function.update x i (x j + s * exp (2 * Real.pi * I * t)) ∈ separated n ρ s) :
    Continuous fun t : ℝ => l (Function.update x i (x j + s * exp (2 * Real.pi * I * t)))
      (Pi.single i (2 * Real.pi * I * s * exp (2 * Real.pi * I * t))) := by
  have h1 : Continuous fun t : ℝ => Function.update x i (x j + s * exp (2 * Real.pi * I * t)) :=
    continuous_const.update i (by fun_prop)
  exact (hl.continuousOn.comp_continuous h1 fun t => separated_subset hρ hs (hx t)).clm_apply
    ((continuous_single i).comp (by fun_prop))

end Period

end BraidForm

/-- It is closed and symmetric off the collisions, has the period `2π`, and its integral along a braid is
`π` times the exponent. -/
theorem angleForm_props {n : ℕ} : ContDiffOn ℝ 1 (angleForm (n := n)) {x | Function.Injective x} ∧
    SymmForm (angleForm (n := n)) ∧
    (∀ x, Function.Injective x → ∀ u v, extD (angleForm (n := n)) x u v = 0) ∧
    ∀ (β : Braid n) (b : ℤ), β.HasExponent b → β.integral angleForm = Real.pi * b := by
  exact ⟨BraidForm.angleForm_contDiffOn, BraidForm.angleForm_symm,
    fun x hx u v => BraidForm.extD_angleForm hx u v, fun β b hb => BraidForm.integral_angleForm β b hb⟩

/-- **The integral along a braid.** A form with the period `p` around the collision of two points, up to an
error `ε`, has the integral `p b / 2` along a braid of exponent `b`, up to `C ε`. -/
theorem braid_integral (n : ℕ) {s₀ ρ₀ B : ℝ} (hs : 0 < s₀) (hρ : ρ₀ < 1) : ∃ (ρ s C : ℝ), 0 < ρ ∧
    ρ < 1 ∧ 0 < s ∧ 0 < C ∧ ∀ (β : Braid n) (b : ℤ), β.Within s₀ ρ₀ B → β.HasExponent b →
    ∀ (l : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ) (p ε : ℝ), 0 ≤ ε →
      ContDiffOn ℝ 1 l (polydisc n) → SymmForm l →
      (∀ x ∈ separated n ρ s, ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → |extD l x u v| ≤ ε) →
      (∀ (i j : Fin n) (x : Fin n → ℂ), i ≠ j →
        (∀ t : ℝ, Function.update x i (x j + s * exp (2 * Real.pi * I * t)) ∈ separated n ρ s) →
        |∫ t in (0 : ℝ)..1, l (Function.update x i (x j + s * exp (2 * Real.pi * I * t)))
          (Pi.single i (2 * Real.pi * I * s * exp (2 * Real.pi * I * t))) - p| ≤ ε) →
      |β.integral l - p * b / 2| ≤ C * ε := by
  obtain ⟨ρ, s, C, hρ0, hρ1, hs0, hC, h⟩ := braid_integral_small n (B := B) hs hρ
  refine ⟨ρ, s, C, hρ0, hρ1, hs0, hC, fun β b hβ hb l p ε hε hl hsymm hcl hcirc => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := angleForm_props (n := n)
  set c : ℝ := p / (2 * Real.pi) with hc
  have hcp : c * (2 * Real.pi) = p := div_mul_cancel₀ _ (by positivity)
  have hl0 : ContDiffOn ℝ 1 l (polydisc n ∩ {x | Function.Injective x}) := hl.mono inter_subset_left
  have ha0 : ContDiffOn ℝ 1 (angleForm (n := n)) (polydisc n ∩ {x | Function.Injective x}) :=
    a1.mono inter_subset_right
  have hO := BraidForm.isOpen_polydisc_inj n
  have key := h β hβ (fun x => l x - c • angleForm x) ε hε (hl0.sub (ha0.const_smul c))
    (fun σ x v => by
      simp only [sub_apply, smul_apply]
      rw [hsymm σ x v, a2 σ x v])
    (fun x hx u v hu hv => by
      have hxO := BraidForm.separated_subset hρ1 hs0 hx
      have d1 := (hl0.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hxO)
      have d2 := (ha0.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hxO)
      have h1 : fderiv ℝ (fun x => l x - c • angleForm x) x =
          fderiv ℝ l x - c • fderiv ℝ (angleForm (n := n)) x :=
        (d1.hasFDerivAt.sub (d2.hasFDerivAt.const_smul c)).fderiv
      have h2 : extD (fun x => l x - c • angleForm x) x u v =
          extD l x u v - c * extD (angleForm (n := n)) x u v := by
        simp only [extD, h1, sub_apply, smul_apply, smul_eq_mul]
        ring
      rw [h2, a3 x hxO.2, mul_zero, sub_zero]
      exact hcl x hx u v hu hv)
    (fun i j x hij hx => by
      have h1 := (BraidForm.circle_continuous hρ1 hs0 hl0 hx).intervalIntegrable (μ := volume) 0 1
      have h2 := (BraidForm.circle_continuous hρ1 hs0 ha0 hx).intervalIntegrable (μ := volume) 0 1
      simp only [sub_apply, smul_apply, smul_eq_mul]
      rw [intervalIntegral.integral_sub h1 (h2.const_mul c), intervalIntegral.integral_const_mul,
        BraidForm.angleForm_period hs0 hij hx, hcp]
      have h5 := hcirc i j x hij hx
      rwa [intervalIntegral.integral_sub h1 intervalIntegrable_const, intervalIntegral.integral_const,
        sub_zero, one_smul] at h5)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, BraidForm.pos β t ∈ polydisc n ∩ {x | Function.Injective x} :=
    fun t ht => ⟨fun i _ => β.mem i t ht, β.sep t ht⟩
  have hint : ∀ f : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ,
      ContDiffOn ℝ 1 f (polydisc n ∩ {x | Function.Injective x}) →
      IntervalIntegrable (fun t => f (BraidForm.pos β t) (BraidForm.vel β t)) volume 0 1 := fun f hf =>
    BraidForm.intervalIntegrable_form (B := max B 0) zero_le_one
      (hf.continuousOn.comp (BraidForm.pos_continuousOn β) hmem)
      (BraidForm.measurable_vel β).aestronglyMeasurable β.corners fun t ht htc =>
        (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i =>
          (hβ.2 i t (Ioo_subset_Icc_self ht) htc).trans (le_max_left _ _)
  have h3 : β.integral (fun x => l x - c • angleForm x) = β.integral l - c * β.integral angleForm := by
    have h4 := intervalIntegral.integral_sub (hint l hl0) ((hint _ ha0).const_mul c)
    rw [intervalIntegral.integral_const_mul] at h4
    exact h4
  rw [h3, a4 β b hb, show c * (Real.pi * b) = p * b / 2 by rw [← hcp]; ring] at key
  exact key

end LaughlinBerry
