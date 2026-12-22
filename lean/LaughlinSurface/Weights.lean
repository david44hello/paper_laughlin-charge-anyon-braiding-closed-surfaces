-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Embed

@[expose] public section

/-!
# The weight and the cutoff

For the physical scale `L` the weight is `ε (1 + L² D(x, ·))^(1/2)` and the cutoff is a function of
`L² D(x, ·)`. Their gradients and the Laplacian of the weight are bounded in the metric multiplied
by `L²`, uniformly in `x` and `L`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

namespace Embedding

variable (e : Embedding X)

/-- `C` bounds the gradients and Laplacians of all functions of the family. -/
structure Bound (h : SurfMetric X) (C : ℝ) : Prop where
  pos : 0 < C
  grad : ∀ c, HolChart c → ∀ z ∈ c.target,
    ∑ j, ‖dbarC (fun ζ => (e.F j (c.symm ζ) : ℂ)) z‖ ^ 2 ≤ C * h.dens c z
  lap : ∀ c, HolChart c → ∀ z ∈ c.target, ∀ j,
    |Δ (fun ζ => e.F j (c.symm ζ)) z| ≤ C * h.dens c z

lemma exists_bound [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] (h : SurfMetric X) :
    ∃ C, e.Bound h C := by
  choose C hC0 hC using fun j => (e.smooth j).grad_bdd h
  choose C' hC'0 hC' using fun j => (e.smooth j).laplacian_bdd h
  have h1 : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => (hC0 j).le
  have h2 : 0 ≤ ∑ j, C' j := Finset.sum_nonneg fun j _ => (hC'0 j).le
  refine ⟨∑ j, C j + ∑ j, C' j + 1, by positivity, fun c hc z hz => ?_, fun c hc z hz j => ?_⟩
  · have hd := (h.pos c hc z hz).le
    calc ∑ j, ‖dbarC (fun ζ => (e.F j (c.symm ζ) : ℂ)) z‖ ^ 2 ≤ ∑ j, C j * h.dens c z :=
          Finset.sum_le_sum fun j _ => hC j c hc z hz
      _ = (∑ j, C j) * h.dens c z := by rw [Finset.sum_mul]
      _ ≤ _ := by gcongr; linarith
  · have hd := (h.pos c hc z hz).le
    refine (hC' j c hc z hz).trans ?_
    gcongr
    linarith [Finset.single_le_sum (f := C') (fun j _ => (hC'0 j).le) (Finset.mem_univ j)]

variable {e} {h : SurfMetric X} {C : ℝ}

section D

variable {c : OpenPartialHomeomorph X ℂ} {z : ℂ} (x : X)

private lemma hterm (hc : HolChart c) (hz : z ∈ c.target) (j : e.J) :
    ContDiffAt ℝ ∞ (fun ζ => e.F j (c.symm ζ)) z := (e.smooth j).contDiffAt hc hz

/-- Gradient of `D x`. -/
lemma Bound.grad_D (hb : e.Bound h C) (hc : HolChart c) (hz : z ∈ c.target) :
    ‖dbarC (fun ζ => (e.D x (c.symm ζ) : ℂ)) z‖ ^ 2 ≤
      4 * C * e.D x (c.symm z) * h.dens c z := by
  have hF (j : e.J) := hterm (e := e) hc hz j
  have hsum : dbarC (fun ζ => (e.D x (c.symm ζ) : ℂ)) z =
      ∑ j, ((2 * (e.F j (c.symm z) - e.F j x) : ℝ) : ℂ) *
        dbarC (fun ζ => (e.F j (c.symm ζ) : ℂ)) z := by
    have h1 : (fun ζ => (e.D x (c.symm ζ) : ℂ)) =
        fun ζ => ∑ j, (((e.F j x - e.F j (c.symm ζ)) ^ 2 : ℝ) : ℂ) := by
      funext ζ; simp only [D]; push_cast; rfl
    have h2 (j : e.J) : DifferentiableAt ℝ
        (fun ζ => (((e.F j x - e.F j (c.symm ζ)) ^ 2 : ℝ) : ℂ)) z :=
      (contDiffAt_ofReal ((contDiffAt_const.sub (hF j)).pow 2)).differentiableAt (by simp)
    have h3 (j : e.J) : dbarC (fun ζ => (((e.F j x - e.F j (c.symm ζ)) ^ 2 : ℝ) : ℂ)) z =
        ((2 * (e.F j (c.symm z) - e.F j x) : ℝ) : ℂ) *
          dbarC (fun ζ => (e.F j (c.symm ζ) : ℂ)) z := by
      have h4 := dbarC_comp_real (θ := fun s => (e.F j x - s) ^ 2)
        (G := fun ζ => e.F j (c.symm ζ)) (z := z) (by fun_prop)
        ((hF j).differentiableAt (by simp))
      rw [h4]
      congr 2
      have h5 : HasDerivAt (fun s => (e.F j x - s) ^ 2)
          (2 * (e.F j (c.symm z) - e.F j x)) (e.F j (c.symm z)) := by
        have := ((hasDerivAt_id (e.F j (c.symm z))).const_sub (e.F j x)).pow 2
        refine this.congr_deriv ?_
        simp; ring
      exact h5.deriv
    rw [h1]
    simp only [dbarC]
    rw [fderiv_fun_sum fun j _ => h2 j]
    simp only [ContinuousLinearMap.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h6 := h3 j
    simp only [dbarC] at h6
    exact h6
  rw [hsum]
  calc ‖∑ j, ((2 * (e.F j (c.symm z) - e.F j x) : ℝ) : ℂ) *
        dbarC (fun ζ => (e.F j (c.symm ζ) : ℂ)) z‖ ^ 2
      ≤ (∑ j, |2 * (e.F j (c.symm z) - e.F j x)| *
        ‖dbarC (fun ζ => (e.F j (c.symm ζ) : ℂ)) z‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ?_)) 2
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, norm_real, Real.norm_eq_abs]
    _ ≤ (∑ j, |2 * (e.F j (c.symm z) - e.F j x)| ^ 2) *
        ∑ j, ‖dbarC (fun ζ => (e.F j (c.symm ζ) : ℂ)) z‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = 4 * e.D x (c.symm z) * ∑ j, ‖dbarC (fun ζ => (e.F j (c.symm ζ) : ℂ)) z‖ ^ 2 := by
        congr 1
        rw [D, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sq_abs]; ring
    _ ≤ 4 * e.D x (c.symm z) * (C * h.dens c z) :=
        mul_le_mul_of_nonneg_left (hb.grad c hc z hz)
          (mul_nonneg (by norm_num) (e.D_nonneg _ _))
    _ = _ := by ring

/-- Laplacian of `D x`. -/
lemma Bound.lap_D (hb : e.Bound h C) (hc : HolChart c) (hz : z ∈ c.target) :
    |Δ (fun ζ => e.D x (c.symm ζ)) z| ≤
      (8 + 2 * (Fintype.card e.J) * √(e.D x (c.symm z))) * C * h.dens c z := by
  have hF (j : e.J) := hterm (e := e) hc hz j
  have h1 (j : e.J) : Δ (fun ζ => (e.F j x - e.F j (c.symm ζ)) ^ 2) z =
      8 * ‖dbarC (fun ζ => (e.F j (c.symm ζ) : ℂ)) z‖ ^ 2 +
        2 * (e.F j (c.symm z) - e.F j x) * Δ (fun ζ => e.F j (c.symm ζ)) z := by
    have h4 := laplacian_comp_real (θ := fun s => (e.F j x - s) ^ 2)
      (G := fun ζ => e.F j (c.symm ζ)) (z := z) (by fun_prop) ((hF j).of_le (by simp))
    rw [h4]
    have h5 : deriv (fun s => (e.F j x - s) ^ 2) = fun s => 2 * (s - e.F j x) := by
      funext s
      have := ((hasDerivAt_id s).const_sub (e.F j x)).pow 2
      refine (this.congr_deriv ?_).deriv
      simp; ring
    have h6 : deriv (fun s => 2 * (s - e.F j x)) (e.F j (c.symm z)) = 2 := by
      have := ((hasDerivAt_id (e.F j (c.symm z))).sub_const (e.F j x)).const_mul 2
      simpa using this.deriv
    rw [h5, h6]; ring
  have h2 : Δ (fun ζ => e.D x (c.symm ζ)) z =
      ∑ j, Δ (fun ζ => (e.F j x - e.F j (c.symm ζ)) ^ 2) z := by
    have hs (j : e.J) : ContDiffAt ℝ 2 (fun ζ => (e.F j x - e.F j (c.symm ζ)) ^ 2) z :=
      ((contDiffAt_const.sub (hF j)).pow 2).of_le (by simp)
    have h3 : (fun ζ => e.D x (c.symm ζ)) =
        fun ζ => ∑ j, (e.F j x - e.F j (c.symm ζ)) ^ 2 := rfl
    rw [h3]
    have gen (T : Finset e.J) : Δ (fun ζ => ∑ j ∈ T, (e.F j x - e.F j (c.symm ζ)) ^ 2) z =
        ∑ j ∈ T, Δ (fun ζ => (e.F j x - e.F j (c.symm ζ)) ^ 2) z := by
      classical
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, ← ih]
        have h5 : (fun ζ => ∑ j ∈ insert a T, (e.F j x - e.F j (c.symm ζ)) ^ 2) =
            (fun ζ => (e.F a x - e.F a (c.symm ζ)) ^ 2) +
              fun ζ => ∑ j ∈ T, (e.F j x - e.F j (c.symm ζ)) ^ 2 := by
          funext ζ; simp [Finset.sum_insert ha]
        rw [h5, ContDiffAt.laplacian_add (hs a) (ContDiffAt.sum fun j _ => hs j)]
    exact gen Finset.univ
  have hd := (h.pos c hc z hz).le
  have hterm (j : e.J) : |2 * (e.F j (c.symm z) - e.F j x) * Δ (fun ζ => e.F j (c.symm ζ)) z| ≤
      2 * √(e.D x (c.symm z)) * (C * h.dens c z) := by
    rw [abs_mul, abs_mul, abs_two]
    have h3 : |e.F j (c.symm z) - e.F j x| ≤ √(e.D x (c.symm z)) := by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      have := e.term_le x (c.symm z) j
      calc (e.F j (c.symm z) - e.F j x) ^ 2 = (e.F j x - e.F j (c.symm z)) ^ 2 := by ring
        _ ≤ _ := this
    gcongr
    exact hb.lap c hc z hz j
  rw [h2]
  simp only [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine (abs_add_le _ _).trans ?_
  have h4 : |8 * ∑ j, ‖dbarC (fun ζ => (e.F j (c.symm ζ) : ℂ)) z‖ ^ 2| ≤ 8 * (C * h.dens c z) := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hb.grad c hc z hz) (by norm_num)
  have h5 : |∑ j, 2 * (e.F j (c.symm z) - e.F j x) * Δ (fun ζ => e.F j (c.symm ζ)) z| ≤
      (Fintype.card e.J) * (2 * √(e.D x (c.symm z)) * (C * h.dens c z)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hterm j).trans (le_of_eq ?_)
    simp
  calc _ ≤ 8 * (C * h.dens c z) +
        (Fintype.card e.J) * (2 * √(e.D x (c.symm z)) * (C * h.dens c z)) := add_le_add h4 h5
    _ = _ := by ring

end D

variable (e)

/-- The weight. -/
def weight (ε L : ℝ) (x y : X) : ℝ := ε * √(1 + L ^ 2 * e.D x y)

lemma weight_smooth (ε L : ℝ) (x : X) : SmoothFun (e.weight ε L x) := fun c hc => by
  refine contDiffOn_const.mul (ContDiffOn.sqrt ?_ fun z _ => ?_)
  · exact contDiffOn_const.add (contDiffOn_const.mul (e.D_smooth x c hc))
  · have := mul_nonneg (sq_nonneg L) (e.D_nonneg x (c.symm z)); positivity

/-- The derivatives of `s ↦ ε (1 + L² s)^(1/2)`. -/
lemma deriv_weight (ε L : ℝ) {s : ℝ} (hs : 0 < 1 + L ^ 2 * s) :
    HasDerivAt (fun s => ε * √(1 + L ^ 2 * s)) (ε * L ^ 2 / (2 * √(1 + L ^ 2 * s))) s := by
  have h1 : HasDerivAt (fun s => 1 + L ^ 2 * s) (L ^ 2) s := by
    simpa using ((hasDerivAt_id s).const_mul (L ^ 2)).const_add 1
  exact ((h1.sqrt hs.ne').const_mul ε).congr_deriv (by ring)

lemma deriv2_weight (ε L : ℝ) {s : ℝ} (hs : 0 < 1 + L ^ 2 * s) :
    deriv (deriv fun s => ε * √(1 + L ^ 2 * s)) s =
      -(ε * L ^ 4 / (4 * √(1 + L ^ 2 * s) ^ 3)) := by
  have hev : (deriv fun s => ε * √(1 + L ^ 2 * s)) =ᶠ[𝓝 s]
      fun s => ε * L ^ 2 / (2 * √(1 + L ^ 2 * s)) := by
    have : ∀ᶠ t in 𝓝 s, 0 < 1 + L ^ 2 * t :=
      (by fun_prop : Continuous fun t => 1 + L ^ 2 * t).continuousAt.eventually (lt_mem_nhds hs)
    filter_upwards [this] with t ht using (deriv_weight ε L ht).deriv
  rw [hev.deriv_eq]
  have hR : 0 < √(1 + L ^ 2 * s) := Real.sqrt_pos.2 hs
  have h1 : HasDerivAt (fun s => 1 + L ^ 2 * s) (L ^ 2) s := by
    simpa using ((hasDerivAt_id s).const_mul (L ^ 2)).const_add 1
  have h2 := ((h1.sqrt hs.ne').const_mul 2).fun_inv (by positivity)
  have h3 := h2.const_mul (ε * L ^ 2)
  have h4 : (fun s => ε * L ^ 2 / (2 * √(1 + L ^ 2 * s))) =
      fun s => ε * L ^ 2 * (2 * √(1 + L ^ 2 * s))⁻¹ := by funext t; rw [div_eq_mul_inv]
  rw [h4, h3.deriv]
  field_simp
  ring

variable {e}

/-- Gradient bound for the weight. -/
lemma Bound.weight_grad (hb : e.Bound h C) {ε L : ℝ} (hL : 0 < L) (x : X)
    {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c) {z : ℂ} (hz : z ∈ c.target) :
    ‖dbarC (fun ζ => (e.weight ε L x (c.symm ζ) : ℂ)) z‖ ^ 2 ≤ ε ^ 2 * C * (L ^ 2 * h.dens c z) := by
  set s := e.D x (c.symm z) with hs
  have hs0 : 0 ≤ s := e.D_nonneg _ _
  have hp : 0 < 1 + L ^ 2 * s := by positivity
  have h1 := dbarC_comp_real (θ := fun s => ε * √(1 + L ^ 2 * s))
    (G := fun ζ => e.D x (c.symm ζ)) (z := z) (deriv_weight ε L hp).differentiableAt
    (((e.D_smooth x).contDiffAt hc hz).differentiableAt (by simp))
  have h2 : dbarC (fun ζ => (e.weight ε L x (c.symm ζ) : ℂ)) z =
      ((ε * L ^ 2 / (2 * √(1 + L ^ 2 * s)) : ℝ) : ℂ) *
        dbarC (fun ζ => (e.D x (c.symm ζ) : ℂ)) z := by
    rw [← (deriv_weight ε L hp).deriv]; exact h1
  have hd := h.pos c hc z hz
  have hC := hb.pos
  rw [h2, norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow 2,
    Real.sq_sqrt hp.le]
  calc (ε * L ^ 2) ^ 2 / (2 ^ 2 * (1 + L ^ 2 * s)) *
        ‖dbarC (fun ζ => (e.D x (c.symm ζ) : ℂ)) z‖ ^ 2
      ≤ (ε * L ^ 2) ^ 2 / (2 ^ 2 * (1 + L ^ 2 * s)) * (4 * C * s * h.dens c z) := by
        gcongr; exact hb.grad_D x hc hz
    _ = ε ^ 2 * C * (L ^ 2 * h.dens c z) * (L ^ 2 * s / (1 + L ^ 2 * s)) := by
        field_simp; ring
    _ ≤ ε ^ 2 * C * (L ^ 2 * h.dens c z) * 1 := by
        gcongr
        rw [div_le_one hp]; linarith
    _ = _ := mul_one _

/-- Lower bound for the Laplacian of the weight. -/
lemma Bound.weight_lap (hb : e.Bound h C) {ε L : ℝ} (hε : 0 ≤ ε) (hL : 1 ≤ L) (x : X)
    {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c) {z : ℂ} (hz : z ∈ c.target) :
    -(ε * (8 + Fintype.card e.J) * C * (L ^ 2 * h.dens c z)) ≤
      Δ (fun ζ => e.weight ε L x (c.symm ζ)) z := by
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
    rw [hR, ← (deriv_weight ε L hp).deriv, ← deriv2_weight ε L hp]; exact h1
  rw [h2]
  have g1 := hb.grad_D x hc hz
  have g2 := (abs_le.1 (hb.lap_D x hc hz)).1
  rw [← hs] at g1 g2
  have hsR : L * √s ≤ R := by
    rw [hR]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hs0]; linarith
  have k1 : ε * L ^ 4 / R ^ 3 * ‖dbarC (fun ζ => (e.D x (c.symm ζ) : ℂ)) z‖ ^ 2 ≤
      4 * ε * C * (L ^ 2 * h.dens c z) := by
    calc ε * L ^ 4 / R ^ 3 * ‖dbarC (fun ζ => (e.D x (c.symm ζ) : ℂ)) z‖ ^ 2
        ≤ ε * L ^ 4 / R ^ 3 * (4 * C * s * h.dens c z) := by gcongr
      _ = 4 * ε * C * (L ^ 2 * h.dens c z) * (L ^ 2 * s / R ^ 3) := by field_simp
      _ ≤ 4 * ε * C * (L ^ 2 * h.dens c z) * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          nlinarith [pow_le_pow_right₀ hR1 (show 2 ≤ 3 by norm_num)]
      _ = _ := mul_one _
  have k2 : ε * L ^ 2 / (2 * R) * ((8 + 2 * (Fintype.card e.J) * √s) * C * h.dens c z) ≤
      ε * (4 + Fintype.card e.J) * C * (L ^ 2 * h.dens c z) := by
    have k3 : (8 + 2 * (Fintype.card e.J : ℝ) * √s) / (2 * R) ≤ 4 + Fintype.card e.J := by
      rw [div_le_iff₀ (by positivity)]
      have k4 : √s ≤ R := by
        refine le_trans ?_ hsR
        nlinarith [Real.sqrt_nonneg s]
      have k5 : (Fintype.card e.J : ℝ) * √s ≤ (Fintype.card e.J : ℝ) * R := by gcongr
      nlinarith
    calc ε * L ^ 2 / (2 * R) * ((8 + 2 * (Fintype.card e.J) * √s) * C * h.dens c z)
        = ((8 + 2 * (Fintype.card e.J : ℝ) * √s) / (2 * R)) *
          (ε * C * (L ^ 2 * h.dens c z)) := by ring
      _ ≤ (4 + Fintype.card e.J) * (ε * C * (L ^ 2 * h.dens c z)) := by gcongr
      _ = _ := by ring
  have k6 : -(ε * L ^ 2 / (2 * R) * ((8 + 2 * (Fintype.card e.J) * √s) * C * h.dens c z)) ≤
      ε * L ^ 2 / (2 * R) * Δ (fun ζ => e.D x (c.symm ζ)) z := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left g2 (by positivity)
  have k7 : 4 * -(ε * L ^ 4 / (4 * R ^ 3)) * ‖dbarC (fun ζ => (e.D x (c.symm ζ) : ℂ)) z‖ ^ 2 =
      -(ε * L ^ 4 / R ^ 3 * ‖dbarC (fun ζ => (e.D x (c.symm ζ) : ℂ)) z‖ ^ 2) := by
    field_simp
  rw [k7]
  linarith

/-- The cutoff: one where `L² D ≤ 1`, zero where `L² D ≥ 4`. -/
def cut (e : Embedding X) (L : ℝ) (x y : X) : ℝ :=
  Real.smoothTransition ((4 - L ^ 2 * e.D x y) / 3)

lemma cut_smooth (L : ℝ) (x : X) : SmoothFun (e.cut L x) := fun c hc =>
  Real.smoothTransition.contDiff.comp_contDiffOn
    ((contDiffOn_const.sub (contDiffOn_const.mul (e.D_smooth x c hc))).div_const 3)

lemma cut_nonneg (L : ℝ) (x y : X) : 0 ≤ e.cut L x y := Real.smoothTransition.nonneg _
lemma cut_le_one (L : ℝ) (x y : X) : e.cut L x y ≤ 1 := Real.smoothTransition.le_one _

lemma cut_eq_one {L : ℝ} {x y : X} (hy : L ^ 2 * e.D x y ≤ 1) : e.cut L x y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma cut_eq_zero {L : ℝ} {x y : X} (hy : 4 ≤ L ^ 2 * e.D x y) : e.cut L x y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma exists_transition_deriv : ∃ T : ℝ, 0 < T ∧ ∀ s, |deriv Real.smoothTransition s| ≤ T := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  obtain ⟨T, hT⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max T 1, by positivity, fun s => ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact (hT s hs).trans (le_max_left _ _)
  · have : deriv Real.smoothTransition s = 0 := by
      rcases not_and_or.1 hs with h1 | h1
      · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [gt_mem_nhds (not_le.1 h1)] with t ht
          exact Real.smoothTransition.zero_of_nonpos ht.le
        rw [hev.deriv_eq]; simp
      · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 := by
          filter_upwards [lt_mem_nhds (not_le.1 h1)] with t ht
          exact Real.smoothTransition.one_of_one_le ht.le
        rw [hev.deriv_eq]; simp
    rw [this, abs_zero]; positivity

/-- Gradient bound for the cutoff. The gradient vanishes where `L² D > 4`. -/
lemma Bound.cut_grad (hb : e.Bound h C) {T : ℝ} (hT0 : 0 < T)
    (hT : ∀ s, |deriv Real.smoothTransition s| ≤ T) {L : ℝ} (hL : 0 < L) (x : X)
    {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c) {z : ℂ} (hz : z ∈ c.target) :
    ‖dbarC (fun ζ => (e.cut L x (c.symm ζ) : ℂ)) z‖ ^ 2 ≤ 2 * T ^ 2 * C * (L ^ 2 * h.dens c z) ∧
    (4 < L ^ 2 * e.D x (c.symm z) → dbarC (fun ζ => (e.cut L x (c.symm ζ) : ℂ)) z = 0) := by
  set s := e.D x (c.symm z) with hs
  have hs0 : 0 ≤ s := e.D_nonneg _ _
  have hd := h.pos c hc z hz
  have hC := hb.pos
  have hDs := ((e.D_smooth x).contDiffAt hc hz)
  have hzero : 4 < L ^ 2 * s → dbarC (fun ζ => (e.cut L x (c.symm ζ) : ℂ)) z = 0 := by
    intro h4
    have hcont : ContinuousAt (fun ζ => L ^ 2 * e.D x (c.symm ζ)) z :=
      continuousAt_const.mul hDs.continuousAt
    have hev : (fun ζ => (e.cut L x (c.symm ζ) : ℂ)) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hcont.eventually (lt_mem_nhds h4)] with ζ hζ
      rw [cut_eq_zero hζ.le, ofReal_zero]
    rw [dbarC_congr hev, dbarC_const]
  refine ⟨?_, hzero⟩
  by_cases h4 : 4 < L ^ 2 * s
  · rw [hzero h4]; simp; positivity
  have hθ (t : ℝ) : HasDerivAt (fun s => Real.smoothTransition ((4 - L ^ 2 * s) / 3))
      (deriv Real.smoothTransition ((4 - L ^ 2 * t) / 3) * (-(L ^ 2) / 3)) t := by
    have h1 : HasDerivAt (fun s => (4 - L ^ 2 * s) / 3) (-(L ^ 2) / 3) t := by
      simpa using (((hasDerivAt_id t).const_mul (L ^ 2)).const_sub 4).div_const 3
    exact ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
      |>.differentiableAt.hasDerivAt).comp t h1
  have h1 := dbarC_comp_real (θ := fun s => Real.smoothTransition ((4 - L ^ 2 * s) / 3))
    (G := fun ζ => e.D x (c.symm ζ)) (z := z) (hθ _).differentiableAt
    (hDs.differentiableAt (by simp))
  rw [(hθ _).deriv] at h1
  have h2 : dbarC (fun ζ => (e.cut L x (c.symm ζ) : ℂ)) z =
      ((deriv Real.smoothTransition ((4 - L ^ 2 * s) / 3) * (-(L ^ 2) / 3) : ℝ) : ℂ) *
        dbarC (fun ζ => (e.D x (c.symm ζ) : ℂ)) z := h1
  rw [h2, norm_mul, mul_pow, norm_real, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs (-(L ^ 2) / 3)]
  have h5 : |deriv Real.smoothTransition ((4 - L ^ 2 * s) / 3)| ^ 2 ≤ T ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (hT _) 2
  calc _ ≤ T ^ 2 * (-(L ^ 2) / 3) ^ 2 * (4 * C * s * h.dens c z) := by
        gcongr; exact hb.grad_D x hc hz
    _ = 4 / 9 * T ^ 2 * C * (L ^ 2 * h.dens c z) * (L ^ 2 * s) := by ring
    _ ≤ 4 / 9 * T ^ 2 * C * (L ^ 2 * h.dens c z) * 4 := by
        gcongr; exact not_lt.1 h4
    _ ≤ _ := by
        have : 0 ≤ T ^ 2 * C * (L ^ 2 * h.dens c z) := by positivity
        linarith

end Embedding

end LaughlinSurface
