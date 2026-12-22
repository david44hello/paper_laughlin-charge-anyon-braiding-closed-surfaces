-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Jets

@[expose] public section

/-!
# The distance on a surface of bounded geometry, and the decay of jets

`g.dist L` is a pseudodistance that is comparable with the distance in every physical frame. All
constants depend on the bound `A` of the geometry only.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

namespace BoundedGeom

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
  {A : ℝ} {h : SurfMetric X} {μ : Measure X}

/-- The distance is a distance of points in a Euclidean space. -/
lemma dist_eq_norm_Φ (g : BoundedGeom A h μ) (L : ℝ) (x y : X) :
    g.dist L x y = L * ‖g.family.Φ x - g.family.Φ y‖ := by
  have h1 : g.D x y = ‖g.family.Φ x - g.family.Φ y‖ ^ 2 := g.family.D_eq x y
  rw [dist, h1, Real.sqrt_sq (norm_nonneg _)]

theorem dist_self (g : BoundedGeom A h μ) (L : ℝ) (x : X) : g.dist L x x = 0 := by
  rw [dist_eq_norm_Φ, sub_self, norm_zero, mul_zero]

theorem dist_nonneg (g : BoundedGeom A h μ) {L : ℝ} (hL : 0 ≤ L) (x y : X) : 0 ≤ g.dist L x y :=
  mul_nonneg hL (Real.sqrt_nonneg _)

theorem dist_comm (g : BoundedGeom A h μ) (L : ℝ) (x y : X) : g.dist L x y = g.dist L y x := by
  rw [dist_eq_norm_Φ, dist_eq_norm_Φ, norm_sub_rev]

theorem dist_tri (g : BoundedGeom A h μ) {L : ℝ} (hL : 0 ≤ L) (x y z : X) :
    g.dist L x z ≤ g.dist L x y + g.dist L y z := by
  simp only [dist_eq_norm_Φ]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) hL

theorem dist_meas [IsManifold 𝓘(ℂ) ω X] [BorelSpace X] (g : BoundedGeom A h μ) (L : ℝ) :
    Measurable fun p : X × X => g.dist L p.1 p.2 := by
  have h1 (j : g.J) : Measurable (g.F j) := (g.smooth j).continuous.measurable
  refine Measurable.const_mul (Measurable.sqrt ?_) L
  exact Finset.measurable_sum _ fun j _ =>
    (((h1 j).comp measurable_fst).sub ((h1 j).comp measurable_snd)).pow_const 2

/-- The square of the distance is `L² D`. -/
lemma dist_sq (g : BoundedGeom A h μ) (L : ℝ) (x y : X) : g.dist L x y ^ 2 = L ^ 2 * g.D x y := by
  rw [dist, mul_pow, Real.sq_sqrt (g.D_nonneg x y)]

/-- A bound for the distance is a bound for `D`. -/
lemma D_le_of_dist_le (g : BoundedGeom A h μ) {L r : ℝ} (hL : 0 < L) {x y : X}
    (hr : g.dist L x y ≤ r) : g.D x y ≤ r ^ 2 / L ^ 2 := by
  rw [le_div_iff₀ (by positivity), mul_comm, ← dist_sq]
  exact pow_le_pow_left₀ (g.dist_nonneg hL.le x y) hr 2

end BoundedGeom

/-- The normalized physical area grows at most quadratically. -/
theorem growth_geom (A : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
      [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X] (h : SurfMetric X) (μ : Measure X)
      (_ : h.IsArea μ) (g : BoundedGeom A h μ) (L : ℝ), 1 ≤ L → ∀ (x : X) (r : ℝ), 0 ≤ r →
      (ENNReal.ofReal (L ^ 2 / (2 * Real.pi)) • μ).real {y | g.dist L x y ≤ r} ≤
        C * (1 + r) ^ 2 := by
  by_cases hA1 : 1 ≤ A
  swap
  · exact ⟨1, one_pos, fun X _ _ _ _ _ _ _ h μ hμ g => absurd g.A_one hA1⟩
  have hA0 : 0 < A := by linarith
  refine ⟨A ^ 2, by positivity, ?_⟩
  intro X _ _ _ _ _ _ _ h μ hμ g L hL x r hr
  have : IsFiniteMeasure μ := h.finite_area hμ
  have hL0 : 0 < L := by linarith
  have hpi := Real.pi_pos
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity)]
  rcases le_or_gt (r ^ 2 / L ^ 2) (1 / A) with hcase | hcase
  · obtain ⟨k, hxs, hxb⟩ := g.cover x
    set c := g.ch k with hc
    set ρ : ℝ := √A * (1 + r) / L with hρ
    have hsA : 0 < √A := Real.sqrt_pos.2 hA0
    have hρ0 : 0 < ρ := by positivity
    set B : Set ℂ := Metric.ball (c x) ρ ∩ Metric.ball 0 3 with hB
    have hBo : IsOpen B := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hB3 : B ⊆ Metric.closedBall 0 3 := inter_subset_right.trans Metric.ball_subset_closedBall
    have hsub : {y | g.dist L x y ≤ r} ⊆ c.source ∩ c ⁻¹' B := by
      intro y hy
      have hD := g.D_le_of_dist_le hL0 hy
      obtain ⟨h1, h2, h3⟩ := g.near k x hxs (Metric.ball_subset_closedBall hxb) y
        (hD.trans hcase)
      refine ⟨h1, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
        refine lt_of_le_of_lt (b := √A * r / L) ?_ (by rw [hρ]; gcongr; linarith)
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [div_pow, mul_pow, Real.sq_sqrt hA0.le, mul_div_assoc]
        exact h3.trans (mul_le_mul_of_nonneg_left hD hA0.le)
      · exact Metric.closedBall_subset_ball (by norm_num) h2
    have h1 := hμ.setIntegral_eq (g.ch_hol k) hBo (hB3.trans (g.disc k))
      (continuous_const (y := (1 : ℝ)))
    simp only [mul_one, integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at h1
    have hBfin : volume B < ⊤ := (measure_mono inter_subset_left).trans_lt measure_ball_lt_top
    have h2 : ∫ z in B, h.dens c z ≤ A * (Real.pi * ρ ^ 2) := by
      have h3 : ∫ z in B, h.dens c z ≤ ∫ _ in B, A := by
        refine setIntegral_mono_on ?_ (integrableOn_const hBfin.ne) hBo.measurableSet
          fun z hz => g.dens_upper k z (hB3 hz)
        exact (((h.smooth c (g.ch_hol k)).continuousOn.mono (g.disc k)).integrableOn_compact
          (isCompact_closedBall _ _)).mono_set hB3
      refine h3.trans ?_
      rw [setIntegral_const, smul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hA0.le
      have h4 : volume.real B ≤ volume.real (Metric.ball (c x) ρ) :=
        measureReal_mono inter_subset_left measure_ball_lt_top.ne
      refine h4.trans (le_of_eq ?_)
      rw [measureReal_def, Complex.volume_ball]
      simp [ENNReal.toReal_ofReal hρ0.le]
      ring
    have h5 : μ.real {y | g.dist L x y ≤ r} ≤ A * (Real.pi * ρ ^ 2) :=
      ((measureReal_mono hsub).trans (le_of_eq h1)).trans h2
    calc L ^ 2 / (2 * Real.pi) * μ.real {y | g.dist L x y ≤ r}
        ≤ L ^ 2 / (2 * Real.pi) * (A * (Real.pi * ρ ^ 2)) := by gcongr
      _ = A ^ 2 * (1 + r) ^ 2 / 2 := by
          rw [hρ, div_pow, mul_pow, Real.sq_sqrt hA0.le]; field_simp
      _ ≤ _ := by
          have : 0 ≤ A ^ 2 * (1 + r) ^ 2 := by positivity
          linarith
  · have h1 : L ^ 2 ≤ A * r ^ 2 := by
      rw [div_lt_div_iff₀ hA0 (by positivity)] at hcase
      linarith
    have h2 : μ.real {y | g.dist L x y ≤ r} ≤ A := (measureReal_mono (subset_univ _)).trans g.area
    calc L ^ 2 / (2 * Real.pi) * μ.real {y | g.dist L x y ≤ r} ≤ A * r ^ 2 / 1 * A := by
          gcongr; linarith
      _ = A ^ 2 * r ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith

/-- The derivative of a real function, bounded by its `∂̄`-derivative. -/
lemma fderiv_sq_le {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    (fderiv ℝ f z v) ^ 2 ≤ 4 * ‖dbarC (fun ζ => (f ζ : ℂ)) z‖ ^ 2 * ‖v‖ ^ 2 := by
  have h1 : HasFDerivAt (fun ζ => (f ζ : ℂ)) (ofRealCLM.comp (fderiv ℝ f z)) z :=
    ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt
  set a := fderiv ℝ f z 1 with ha
  set b := fderiv ℝ f z I with hb
  have h2 : dbarC (fun ζ => (f ζ : ℂ)) z = (1 / 2) * ((a : ℂ) + I * b) := by
    rw [dbarC, h1.fderiv]; rfl
  have h3 : fderiv ℝ f z v = v.re * a + v.im * b := by
    have h4 : v = v.re • (1 : ℂ) + v.im • I := by
      simp [Complex.re_add_im]
    conv_lhs => rw [h4]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h5 : ‖(1 / 2) * ((a : ℂ) + I * b)‖ ^ 2 = (a ^ 2 + b ^ 2) / 4 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp
    ring
  rw [h2, h3, h5, ← normSq_eq_norm_sq v, normSq_apply]
  nlinarith [sq_nonneg (v.re * b - v.im * a)]

/-- The distance is bounded by the distance in the physical coordinate. -/
theorem dist_pt_le (A : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X]
      (h : SurfMetric X) (μ : Measure X) (g : BoundedGeom A h μ) (L : ℝ), 0 < L →
      ∀ (E : HolLine X) (w : E.HermWeight) (m R δ : ℝ) (o : X)
      (P : HolLine.PhysFrame w h L m R δ o), δ ≤ 1 / 2 → ∀ z z' : ℂ, ‖z‖ < R → ‖z'‖ < R →
      g.dist L (P.pt z) (P.pt z') ≤ C * ‖z - z'‖ := by
  by_cases hA1 : 1 ≤ A
  swap
  · exact ⟨1, one_pos, fun X _ _ _ _ h μ g => absurd g.A_one hA1⟩
  have hA0 : 0 < A := by linarith
  refine ⟨4 * A, by positivity, ?_⟩
  intro X _ _ _ _ h μ g L hL E w m R δ o P hδ z z' hz hz'
  set d₀ := h.dens P.c (P.c o) with hd₀
  have hd₀0 : 0 < d₀ := h.pos _ P.c_hol _ (P.c.map_source P.mem)
  have hlam := P.lam_pos
  have hlamc : (P.lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  set B := Metric.ball (P.c o) (R / P.lam) with hB
  have hBt : B ⊆ P.c.target := Metric.ball_subset_closedBall.trans P.sub
  have hmem (ζ : ℂ) (hζ : ‖ζ‖ < R) : P.c o + ζ / P.lam ∈ B := by
    rw [hB, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_div, norm_real,
      Real.norm_of_nonneg hlam.le]
    exact div_lt_div_of_pos_right hζ hlam
  -- the density in the disc
  have hdens (p : ℂ) (hp : p ∈ B) : h.dens P.c p ≤ 3 / 2 * d₀ := by
    have h1 : ‖(P.lam : ℂ) * (p - P.c o)‖ < R := by
      rw [hB, Metric.mem_ball, dist_eq_norm, lt_div_iff₀ hlam] at hp
      rw [norm_mul, norm_real, Real.norm_of_nonneg hlam.le]; linarith
    have h2 := P.dens_near _ h1
    rw [mul_div_cancel_left₀ _ hlamc, add_sub_cancel, ← hd₀] at h2
    have h3 : h.dens P.c p / d₀ ≤ 3 / 2 := by linarith [(abs_le.1 h2).2]
    rwa [div_le_iff₀ hd₀0] at h3
  set p := P.c o + z / P.lam with hp
  set p' := P.c o + z' / P.lam with hp'
  set u : g.J → ℝ := fun j => g.F j (P.c.symm p) - g.F j (P.c.symm p') with hu
  set S : ℝ := ∑ j, u j ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hF (q : ℂ) (hq : q ∈ B) (j : g.J) :
      DifferentiableAt ℝ (fun ζ => g.F j (P.c.symm ζ)) q :=
    ((g.smooth j).contDiffAt P.c_hol (hBt hq)).differentiableAt (by simp)
  -- the derivative in the direction of the difference
  set ψ : ℂ → ℝ := fun ζ => ∑ j, u j * g.F j (P.c.symm ζ) with hψ
  set K : ℝ := √S * √(6 * A * d₀) with hK
  have hψd (q : ℂ) (hq : q ∈ B) : DifferentiableAt ℝ ψ q :=
    DifferentiableAt.fun_sum fun j _ => (hF q hq j).const_mul (u j)
  have hψb (q : ℂ) (hq : q ∈ B) : ‖fderiv ℝ ψ q‖ ≤ K := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h1 : fderiv ℝ ψ q v = ∑ j, u j * fderiv ℝ (fun ζ => g.F j (P.c.symm ζ)) q v := by
      rw [hψ, fderiv_fun_sum fun j _ => (hF q hq j).const_mul (u j)]
      simp only [_root_.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fderiv_const_mul (hF q hq j)]; rfl
    rw [h1, Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc (∑ j, u j * fderiv ℝ (fun ζ => g.F j (P.c.symm ζ)) q v) ^ 2
        ≤ S * ∑ j, (fderiv ℝ (fun ζ => g.F j (P.c.symm ζ)) q v) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ S * ∑ j, 4 * ‖dbarC (fun ζ => (g.F j (P.c.symm ζ) : ℂ)) q‖ ^ 2 * ‖v‖ ^ 2 := by
          gcongr with j; exact fderiv_sq_le (hF q hq j) v
      _ = S * (4 * (∑ j, ‖dbarC (fun ζ => (g.F j (P.c.symm ζ) : ℂ)) q‖ ^ 2) * ‖v‖ ^ 2) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ S * (4 * (A * (3 / 2 * d₀)) * ‖v‖ ^ 2) := by
          have h2 := g.grad P.c P.c_hol q (hBt hq)
          have h3 := hdens q hq
          gcongr
          exact h2.trans (by gcongr)
      _ = (K * ‖v‖) ^ 2 := by
          rw [hK, mul_pow, mul_pow, Real.sq_sqrt hS0, Real.sq_sqrt (by positivity)]; ring
  have h1 := (convex_ball (P.c o) (R / P.lam)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    hψd hψb (hmem z' hz') (hmem z hz)
  have h2 : ψ p - ψ p' = S := by
    rw [hψ, hS, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hu]; ring
  have h3 : p - p' = (z - z') / P.lam := by rw [hp, hp']; ring
  change ‖ψ p - ψ p'‖ ≤ K * ‖p - p'‖ at h1
  rw [h2, h3, Real.norm_of_nonneg hS0, norm_div, norm_real, Real.norm_of_nonneg hlam.le, hK] at h1
  -- divide by the length of the difference
  have h4 : √S ≤ √(6 * A * d₀) * (‖z - z'‖ / P.lam) := by
    rcases (Real.sqrt_nonneg S).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_left ?_ h0
      rw [Real.mul_self_sqrt hS0]; linarith
  have h5 : L * √(6 * A * d₀) ≤ 4 * A * P.lam := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), P.lam_sq, ← hd₀]
    have h6 : A * (L ^ 2 * d₀) ≤ A ^ 2 * (L ^ 2 * d₀) := by gcongr; nlinarith
    have h7 : 0 ≤ A ^ 2 * (L ^ 2 * d₀) := by positivity
    linarith
  change L * √S ≤ _
  calc L * √S ≤ L * (√(6 * A * d₀) * (‖z - z'‖ / P.lam)) := by gcongr
    _ = L * √(6 * A * d₀) * (‖z - z'‖ / P.lam) := by ring
    _ ≤ 4 * A * P.lam * (‖z - z'‖ / P.lam) := by gcongr
    _ = _ := by field_simp

/-- A path in the chart `c'` that starts at `o` stays in the disc of radius `ρ` of the chart `c`, if
its speed in the chart `c` is less than `ρ` as long as it is in this disc. -/
lemma path_mem_disc {X : Type} [TopologicalSpace X] [T2Space X] {c : OpenPartialHomeomorph X ℂ}
    {o : X} (ho : o ∈ c.source) {ρ : ℝ} (hρ : 0 ≤ ρ) (hsub : Metric.closedBall (c o) ρ ⊆ c.target)
    {γ : ℝ → X} (hγ : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = o)
    (hd : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ c.source → c (γ t) ∈ Metric.closedBall (c o) ρ →
      ∃ v : ℂ, HasDerivAt (fun s => c (γ s)) v t ∧ ‖v‖ < ρ) :
    γ 1 ∈ c.source ∧ c (γ 1) ∈ Metric.closedBall (c o) ρ := by
  -- the points that are reached in time
  set T : Set (ℝ × ℂ) := {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ ‖p.2 - c o‖ ≤ ρ * p.1} with hT
  have hTs : T ⊆ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (c o) ρ := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    refine ⟨ht, ?_⟩
    rw [mem_closedBall_iff_norm]
    exact hz.trans (mul_le_of_le_one_right hρ ht.2)
  have hTc : IsCompact T := by
    refine (isCompact_Icc.prod (isCompact_closedBall _ _)).of_isClosed_subset ?_ hTs
    exact (isClosed_Icc.preimage continuous_fst).inter
      (isClosed_le (continuous_snd.sub continuous_const).norm (continuous_const.mul continuous_fst))
  set T' : Set (ℝ × X) := (fun p : ℝ × ℂ => (p.1, c.symm p.2)) '' T with hT'
  have hT'c : IsClosed T' := by
    refine (hTc.image_of_continuousOn ?_).isClosed
    exact continuousOn_fst.prodMk (c.continuousOn_symm.comp continuousOn_snd
      fun p hp => hsub (hTs hp).2)
  have hT'iff (t : ℝ) (x : X) : (t, x) ∈ T' ↔ t ∈ Icc (0 : ℝ) 1 ∧ x ∈ c.source ∧
      ‖c x - c o‖ ≤ ρ * t := by
    constructor
    · rintro ⟨⟨s, z⟩, hp, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have hz := hsub (hTs hp).2
      exact ⟨hp.1, c.map_target hz, by rw [c.right_inv hz]; exact hp.2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(t, c x), ⟨h1, h3⟩, by simp only [c.left_inv h2]⟩
  set S : Set ℝ := {t | (t, γ t) ∈ T'} with hS
  have hSc : IsClosed (S ∩ Icc 0 1) := by
    have h1 : ContinuousOn (fun t => (t, γ t)) (Icc (0 : ℝ) 1) := continuousOn_id.prodMk hγ
    rw [inter_comm]
    exact h1.preimage_isClosed_of_isClosed isClosed_Icc hT'c
  have hmain : Icc (0 : ℝ) 1 ⊆ S := by
    refine hSc.Icc_subset_of_forall_exists_gt ?_ ?_
    · change (0, γ 0) ∈ T'
      rw [hT'iff, h0]
      exact ⟨⟨le_rfl, zero_le_one⟩, ho, by simp⟩
    · rintro t ⟨htS, ht⟩ t' ht'
      obtain ⟨-, h2, h3⟩ := (hT'iff _ _).1 htS
      have h4 : c (γ t) ∈ Metric.closedBall (c o) ρ := by
        rw [mem_closedBall_iff_norm]
        exact h3.trans (mul_le_of_le_one_right hρ ht.2.le)
      obtain ⟨v, hv, hvρ⟩ := hd t ht h2 h4
      have h5 : ∀ᶠ s in 𝓝[Ioi t] t, ‖s - t‖⁻¹ * ‖c (γ s) - c (γ t)‖ < ρ :=
        hv.hasDerivWithinAt.limsup_norm_slope_le hvρ
      have h6 : ∀ᶠ s in 𝓝[Ioi t] t, γ s ∈ c.source := by
        have h7 : ContinuousWithinAt γ (Icc 0 1) t := hγ t ⟨ht.1, ht.2.le⟩
        have h8 : ContinuousWithinAt γ (Ioc t 1) t :=
          h7.mono fun s hs => ⟨ht.1.trans hs.1.le, hs.2⟩
        have h9 := h8.preimage_mem_nhdsWithin (c.open_source.mem_nhds h2)
        rwa [nhdsWithin_Ioc_eq_nhdsGT ht.2] at h9
      have h7 : ∀ᶠ s in 𝓝[Ioi t] t, s ∈ Ioc t (min t' 1) :=
        Ioc_mem_nhdsGT (lt_min ht' ht.2)
      obtain ⟨s, hs1, hs2, hs3⟩ := (h5.and (h6.and h7)).exists
      have hs4 : 0 < s - t := sub_pos.2 hs3.1
      refine ⟨s, ?_, hs3.1, hs3.2.trans (min_le_left _ _)⟩
      change (s, γ s) ∈ T'
      rw [hT'iff]
      refine ⟨⟨ht.1.trans hs3.1.le, hs3.2.trans (min_le_right _ _)⟩, hs2, ?_⟩
      rw [Real.norm_of_nonneg hs4.le, inv_mul_lt_iff₀ hs4] at hs1
      have h10 := norm_sub_le_norm_sub_add_norm_sub (c (γ s)) (c (γ t)) (c o)
      linarith
  obtain ⟨-, h2, h3⟩ := (hT'iff _ _).1 (hmain ⟨zero_le_one, le_rfl⟩)
  exact ⟨h2, by rw [mem_closedBall_iff_norm]; linarith⟩

/-- Every physical frame contains all points at a distance of at most `R₁ / (2 A)` from its centre, in
the disc of radius `R₁`. -/
theorem exists_pt_eq {A : ℝ} {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [MeasurableSpace X] {h : SurfMetric X} {μ : Measure X} (g : BoundedGeom A h μ) {L : ℝ}
    (hL : 1 ≤ L) {E : HolLine X} {w : E.HermWeight} {m R δ : ℝ} {o : X}
    (P : HolLine.PhysFrame w h L m R δ o) (hδ : δ ≤ 1 / 2) (hRL : R ≤ L) {R₁ : ℝ} (hR₁ : 0 < R₁)
    (hR₁R : R₁ ≤ R) {y : X} (hy : g.dist L o y ≤ R₁ / (2 * A)) :
    ∃ ζ : ℂ, ‖ζ‖ < R₁ ∧ P.pt ζ = y := by
  have hA1 := g.A_one
  have hA0 : 0 < A := by linarith
  have hL0 : 0 < L := by linarith
  have hlam := P.lam_pos
  have hlamc : (P.lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  set c := P.c with hc
  set d₀ := h.dens c (c o) with hd₀
  have hd₀0 : 0 < d₀ := h.pos _ P.c_hol _ (c.map_source P.mem)
  have hD0 := g.D_nonneg o y
  have hdist0 := g.dist_nonneg hL0.le o y
  -- the points are close in a disc of the geometry
  have hD : g.D o y ≤ 1 / A := by
    refine (g.D_le_of_dist_le hL0 hy).trans ?_
    have h1 : R₁ / (2 * A) ≤ L / A := by
      gcongr
      · linarith
      · linarith
    calc (R₁ / (2 * A)) ^ 2 / L ^ 2 ≤ (L / A) ^ 2 / L ^ 2 := by gcongr
      _ = 1 / A ^ 2 := by field_simp
      _ ≤ 1 / A := by gcongr; nlinarith
  obtain ⟨k, hos, hob⟩ := g.cover o
  obtain ⟨hys, hyb, hyn⟩ := g.near k o hos (Metric.ball_subset_closedBall hob) y hD
  set c' := g.ch k with hc'
  set a := c' o with ha
  set b := c' y with hb
  have ha3 : a ∈ Metric.closedBall (0 : ℂ) 3 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hob)
  have hb3 : b ∈ Metric.closedBall (0 : ℂ) 3 := Metric.closedBall_subset_closedBall (by norm_num) hyb
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : a + t * (b - a) ∈ Metric.closedBall (0 : ℂ) 3 := by
    have := (convex_closedBall (0 : ℂ) 3).add_smul_sub_mem ha3 hb3 ht
    rwa [real_smul] at this
  have hsegt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : a + t * (b - a) ∈ c'.target :=
    g.disc k (hseg t ht)
  set ρ : ℝ := 3 / 4 * R₁ / P.lam with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρR : ρ < R / P.lam := div_lt_div_of_pos_right (by linarith) hlam
  have hba : ‖b - a‖ ≤ √(A * g.D o y) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_sub_rev]; exact hyn
  -- run along the segment
  have key := path_mem_disc (c := c) (o := o) P.mem hρ0.le
    ((Metric.closedBall_subset_closedBall hρR.le).trans P.sub)
    (γ := fun t : ℝ => c'.symm (a + t * (b - a))) ?_ ?_ ?_
  · -- the end point
    have h1 : c'.symm (a + ((1 : ℝ) : ℂ) * (b - a)) = y := by
      rw [ofReal_one, one_mul, add_sub_cancel, hb, c'.left_inv hys]
    simp only [h1] at key
    obtain ⟨h2, h3⟩ := key
    refine ⟨P.lam * (c y - c o), ?_, ?_⟩
    · rw [mem_closedBall_iff_norm, hρ, le_div_iff₀ hlam] at h3
      rw [norm_mul, norm_real, Real.norm_of_nonneg hlam.le]
      linarith
    · rw [HolLine.PhysFrame.pt, mul_div_cancel_left₀ _ hlamc, ← hc, add_sub_cancel, c.left_inv h2]
  · exact c'.continuousOn_symm.comp (by fun_prop) hsegt
  · simp only [ofReal_zero, zero_mul, add_zero]
    rw [ha, c'.left_inv hos]
  · intro t ht hts htb
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    set p := a + t * (b - a) with hp
    set x := c'.symm p with hx
    have hpt := hsegt t ht'
    have hxs' : x ∈ c'.source := c'.map_target hpt
    have hxp : c' x = p := c'.right_inv hpt
    set V := deriv (fun z => c (c'.symm z)) p with hV
    have h1 : HasDerivAt (fun z => c (c'.symm z)) V p := by
      have := (trans_analyticAt (g.ch_hol k) P.c_hol hxs' hts).differentiableAt
      rw [← hc', hxp] at this
      exact this.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => a + (s : ℂ) * (b - a)) (b - a) t := by
      have := ((hasDerivAt_id (t : ℂ)).mul_const (b - a)).const_add a
      simpa using this.comp_ofReal
    refine ⟨V * (b - a), HasDerivAt.comp (h₂ := fun z => c (c'.symm z))
      (h := fun s : ℝ => a + (s : ℂ) * (b - a)) t h1 h2, ?_⟩
    -- the speed
    have h3 := h.change c' c (g.ch_hol k) P.c_hol x ⟨hxs', hts⟩
    rw [hxp, ← hV] at h3
    have h4 : h.dens c' p ≤ A := g.dens_upper k p (hseg t ht')
    have h5 : d₀ / 2 ≤ h.dens c (c x) := by
      have h6 : ‖(P.lam : ℂ) * (c x - c o)‖ < R := by
        have h7 := lt_of_le_of_lt (mem_closedBall_iff_norm.1 htb) hρR
        rw [lt_div_iff₀ hlam] at h7
        rw [norm_mul, norm_real, Real.norm_of_nonneg hlam.le]; linarith
      have h8 := P.dens_near _ h6
      rw [mul_div_cancel_left₀ _ hlamc, ← hc, add_sub_cancel, ← hd₀] at h8
      have h9 : 1 / 2 ≤ h.dens c (c x) / d₀ := by linarith [(abs_le.1 h8).1]
      rw [le_div_iff₀ hd₀0] at h9
      linarith
    have h6 : (P.lam * ‖V‖) ^ 2 ≤ L ^ 2 * A := by
      have h7 : d₀ / 2 * ‖V‖ ^ 2 ≤ A := by
        refine le_trans ?_ (h3.symm.le.trans h4)
        gcongr
      rw [mul_pow, P.lam_sq, ← hc, ← hd₀]
      calc L ^ 2 * d₀ / 2 * ‖V‖ ^ 2 = L ^ 2 * (d₀ / 2 * ‖V‖ ^ 2) := by ring
        _ ≤ _ := by gcongr
    have h7 : P.lam * ‖V‖ * ‖b - a‖ ≤ A * g.dist L o y := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h8 : ‖b - a‖ ^ 2 ≤ A * g.D o y := by rw [norm_sub_rev]; exact hyn
      rw [mul_pow _ ‖b - a‖, mul_pow A, g.dist_sq]
      calc (P.lam * ‖V‖) ^ 2 * ‖b - a‖ ^ 2 ≤ L ^ 2 * A * (A * g.D o y) := by gcongr
        _ = _ := by ring
    have h8 : A * g.dist L o y ≤ R₁ / 2 := by
      calc A * g.dist L o y ≤ A * (R₁ / (2 * A)) := by gcongr
        _ = _ := by field_simp
    rw [norm_mul, hρ, lt_div_iff₀ hlam]
    linarith

/-- Physical frames exist around every point, and they contain all points at a distance of at most
`R₁ / κ`, for every `R₁ ≤ R`. -/
theorem exists_physFrame_sup (A : ℝ) : ∃ κ : ℝ, 1 ≤ κ ∧
    ∀ {R δ : ℝ}, 0 < R → 0 < δ → ∃ L₀ δ₀ : ℝ, 1 ≤ L₀ ∧ 0 < δ₀ ∧
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
      (h : SurfMetric X) (μ : Measure X) (_ : h.IsArea μ) (g : BoundedGeom A h μ)
      (L : ℝ) (hL : 0 < L ^ 2), L₀ ≤ L → ∀ (E : HolLine X) (w : E.HermWeight),
        w.CurvIn (h.scale (L ^ 2) hL) (1 - δ₀) (1 + δ₀) →
        ∀ o, ∃ P : HolLine.PhysFrame w h L 1 R δ o, ∀ R₁ : ℝ, 0 < R₁ → R₁ ≤ R →
          ∀ y, g.dist L o y ≤ R₁ / κ → ∃ ζ : ℂ, ‖ζ‖ < R₁ ∧ P.pt ζ = y := by
  refine ⟨max 1 (2 * A), le_max_left _ _, fun {R δ} hR hδ => ?_⟩
  obtain ⟨L₀, δ₀, hL₀, hδ₀, H⟩ := exists_physFrame A (m := 1) (R := R) (δ := min δ (1 / 2)) le_rfl hR
    (by positivity)
  refine ⟨max L₀ R, δ₀, hL₀.trans (le_max_left _ _), hδ₀, ?_⟩
  intro X _ _ _ _ _ _ _ _ h μ hμ g L hL hLL E w hw o
  obtain ⟨P⟩ := H X h μ hμ g L hL ((le_max_left _ _).trans hLL) E w hw o
  have hA1 := g.A_one
  refine ⟨P.mono le_rfl (min_le_left _ _), fun R₁ hR₁ hR₁R y hy => ?_⟩
  have hκ : max 1 (2 * A) = 2 * A := max_eq_right (by linarith)
  rw [hκ] at hy
  exact exists_pt_eq g (hL₀.trans ((le_max_left _ _).trans hLL)) P (min_le_right _ _)
    ((le_max_right _ _).trans hLL) hR₁ hR₁R hy

/-- The curvature of `𝓛² ⊗ K` is close to twice the physical area. -/
theorem sqK_curvIn (A : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ L₀ δ₀ : ℝ, 1 ≤ L₀ ∧ 0 < δ₀ ∧
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X]
      (h : SurfMetric X) (μ : Measure X) (_ : BoundedGeom A h μ) (L : ℝ) (hL : 0 < L ^ 2), L₀ ≤ L →
      ∀ (E : HolLine X) (w : E.HermWeight),
        w.CurvIn (h.scale (L ^ 2) hL) (1 - δ₀) (1 + δ₀) →
        (w.sqK (h.scale (L ^ 2) hL)).CurvIn (h.scale (L ^ 2) hL) (2 - δ) (2 + δ) := by
  refine ⟨max 1 (A / δ), δ / 4, le_max_left _ _, by positivity, ?_⟩
  intro X _ _ _ _ h μ g L hL hLL E w hw i z hz
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hLL
  have hLA : A ≤ δ * L ^ 2 := by
    have h1 : A / δ ≤ L := (le_max_right _ _).trans hLL
    rw [div_le_iff₀ hδ] at h1
    have h2 : L ≤ L ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h2 hδ.le]
  have hc := E.chart_hol i
  have hz' : z ∈ (E.chart i).target := hz
  obtain ⟨h1, h2⟩ := hw i z hz'
  have hd := h.pos _ hc z hz'
  have h3 := g.gauss _ hc z hz'
  have hlog : ContDiffAt ℝ 2 (fun ζ => Real.log (h.dens (E.chart i) ζ)) z :=
    ((h.contDiffAt hc hz').log hd.ne').of_le (by simp)
  have h4 : Δ (fun ζ => Real.log ((h.scale (L ^ 2) hL).dens (E.chart i) ζ)) z =
      Δ (fun ζ => Real.log (h.dens (E.chart i) ζ)) z := by
    have hev : (fun ζ => Real.log ((h.scale (L ^ 2) hL).dens (E.chart i) ζ)) =ᶠ[𝓝 z]
        (fun ζ => Real.log (h.dens (E.chart i) ζ)) + fun _ => Real.log (L ^ 2) := by
      filter_upwards [(E.chart i).open_target.mem_nhds hz'] with ζ hζ
      simp only [SurfMetric.scale, Pi.add_apply]
      rw [Real.log_mul hL.ne' (h.pos _ hc ζ hζ).ne', add_comm]
    have h0 : Δ (fun _ : ℂ => Real.log (L ^ 2)) z = 0 := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
      simp [iteratedFDeriv_two_apply]
    rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
      hlog.laplacian_add contDiffAt_const, h0, add_zero]
  have h5 := HolLine.sqK_curv w (h.scale (L ^ 2) hL) i hz'
  rw [h4] at h5
  have h6 : A * h.dens (E.chart i) z ≤ δ * (L ^ 2 * h.dens (E.chart i) z) := by
    have := mul_le_mul_of_nonneg_right hLA hd.le
    linarith
  obtain ⟨h7, h8⟩ := abs_le.1 h3
  change (2 - δ) * (L ^ 2 * h.dens (E.chart i) z) ≤ (w.sqK (h.scale (L ^ 2) hL)).curv i z ∧
    (w.sqK (h.scale (L ^ 2) hL)).curv i z ≤ (2 + δ) * (L ^ 2 * h.dens (E.chart i) z)
  change (1 - δ / 4) * (L ^ 2 * h.dens (E.chart i) z) ≤ _ at h1
  change _ ≤ (1 + δ / 4) * (L ^ 2 * h.dens (E.chart i) z) at h2
  rw [h5]
  constructor <;> linarith

namespace HolLine

namespace PhysFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}
  {w : E.HermWeight} {h : SurfMetric X} {L m R δ : ℝ} {o : X}

/-- The jet of order zero is the value in a unit frame, up to a phase that does not depend on the
section. -/
lemma jet_zero_eq (P : PhysFrame w h L m R δ o) {z : ℂ} (hz : ‖z‖ < R) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ s : E.ι → X → ℂ, P.jet 0 z s =
      θ * ((√(w.w (E.idx (P.pt z)) (P.pt z)) : ℂ) * s (E.idx (P.pt z)) (P.pt z)) := by
  set y := P.pt z with hy
  set i := E.idx y with hi
  have hyi : y ∈ (E.chart i).source := E.idx_mem y
  have hball : P.c o + z / P.lam ∈ Metric.ball (P.c o) (R / P.lam) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_div, norm_real,
      Real.norm_of_nonneg P.lam_pos.le]
    exact div_lt_div_of_pos_right hz P.lam_pos
  have h1 : w.w i y * ‖P.frame.t i y‖ ^ 2 = Real.exp (-P.pot z) := P.frame.norm i _ hball hyi
  set T := P.frame.t i y with hT
  have hw := w.pos i y hyi
  have hT0 : T ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h1
    have := Real.exp_pos (-P.pot z)
    simp at h1
    linarith
  have hTn : 0 < ‖T‖ := norm_pos_iff.2 hT0
  have h2 : Real.exp (-(P.pot z / 2)) = √(w.w i y) * ‖T‖ := by
    refine (pow_left_inj₀ (Real.exp_pos _).le (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hw.le, h1, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  refine ⟨(‖T‖ : ℂ) / T, ?_, fun s => ?_⟩
  · rw [norm_div, norm_real, norm_norm, div_self hTn.ne']
  · have h3 : P.jet 0 z s = P.coef s z * ((√(w.w i y) * ‖T‖ : ℝ) : ℂ) := by
      rw [← h2]
      simp only [jet, iteratedDeriv_zero, ncoef, pow_zero, Nat.factorial_zero, Nat.cast_one,
        mul_one, Real.sqrt_one, ofReal_one, inv_one, one_mul]
      rw [ofReal_exp]
      congr 2
      rw [mul_conj']
      push_cast; ring
    have h4 : P.coef s z = s i y / T := rfl
    rw [h3, h4]
    push_cast
    field_simp

end PhysFrame

end HolLine

/-- **Decay of the inner products of jets**, with constants that depend only on `A`, `Λ`, `m` and the
order of the jet. -/
theorem jet_decay (F2 : DbarL2Estimate) (A : ℝ) {Λ m : ℝ} (hΛ : 0 < Λ) (hm : 1 ≤ m) :
    ∃ ε L₀ : ℝ, 0 < ε ∧ 1 ≤ L₀ ∧ ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
      (h : SurfMetric X) (μ : Measure X) (_ : h.IsArea μ) (g : BoundedGeom A h μ)
      (L : ℝ) (hL : 0 < L ^ 2), L₀ ≤ L → ∀ (E : HolLine X) (w : E.HermWeight),
        w.CurvIn (h.scale (L ^ 2) hL) (3 / 4) Λ → ∀ (o o' : X) (R δ : ℝ), δ ≤ 1 / 2 →
        ∀ (P : HolLine.PhysFrame w h L m R δ o) (Q : HolLine.PhysFrame w h L m R δ o') (z z' : ℂ),
        ‖z‖ < R → ‖z'‖ + 1 < R →
        ∀ k, HolLine.IsRepr w (ENNReal.ofReal (m * L ^ 2 / (2 * Real.pi)) • μ) (P.jet 0 z) k →
          ‖Q.jet j z' k‖ ≤ C * Real.exp (-(ε * g.dist L (P.pt z) (Q.pt z'))) := by
  obtain ⟨ε, Cb, L₀, hε, hCb, hL₀, HB⟩ := bergman_decay_geom F2 A hΛ
  obtain ⟨Cd, hCd, HD⟩ := dist_pt_le A
  have hm0 : 0 < m := by linarith
  refine ⟨ε, L₀, hε, hL₀, fun j => ?_⟩
  obtain ⟨Cj, hCj, HJ⟩ := HolLine.jet_le hm j
  refine ⟨Cj * (Cb * Real.exp (ε * Cd)), by positivity, ?_⟩
  intro X _ _ _ _ _ _ _ _ h μ hμ g L hL hLL E w hw o o' R δ hδ P Q z z' hz hz' k hk
  have hL0 : 0 < L := by linarith
  have hpi := Real.pi_pos
  obtain ⟨θ, hθ, hjet⟩ := P.jet_zero_eq hz
  set y := P.pt z with hy
  set i := E.idx y with hi
  -- the representing vector is a multiple of a Bergman vector
  have hB : HolLine.IsBergmanVector w (ENNReal.ofReal (L ^ 2) • μ) i y (((m : ℂ) * θ) • k) := by
    refine ⟨E.idx_mem y, (HolLine.holSections (E := E)).smul_mem _ hk.1, fun t ht => ?_⟩
    have h1 := hk.2 t ht
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), hjet, real_smul] at h1
    rw [integral_smul_measure, ENNReal.toReal_ofReal hL.le, real_smul]
    simp only [w.ip_smul_left]
    rw [integral_const_mul]
    have h2 : conj θ * θ = 1 := by rw [conj_mul', hθ]; simp
    have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    have h3 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (((L ^ 2 : ℝ) : ℂ) *
        (conj ((m : ℂ) * θ) * ∫ x, w.ip k t x ∂μ)) =
        conj θ * (((m * L ^ 2 / (2 * Real.pi) : ℝ) : ℂ) * ∫ x, w.ip k t x ∂μ) := by
      rw [map_mul, conj_ofReal]; push_cast; field_simp
    rw [h3, h1, ← mul_assoc, h2, one_mul]
  have hB' := HB X h μ hμ g L hL hLL E w hw i y _ hB
  have hkn (x : X) : w.nsq k x ≤ (Cb * Real.exp (-(ε * g.dist L x y))) ^ 2 := by
    have h1 := hB' x
    have h2 : w.nsq (((m : ℂ) * θ) • k) x = m ^ 2 * w.nsq k x := by
      simp only [HolLine.HermWeight.nsq, Pi.smul_apply, smul_eq_mul, norm_mul, norm_real, hθ,
        Real.norm_of_nonneg hm0.le]
      ring
    have h3 := w.nsq_nonneg k x
    calc w.nsq k x ≤ m ^ 2 * w.nsq k x := le_mul_of_one_le_left h3 (one_le_pow₀ hm)
      _ = √(w.nsq (((m : ℂ) * θ) • k) x) ^ 2 := by rw [Real.sq_sqrt (by rw [h2]; positivity), h2]
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  set M : ℝ := Cb * Real.exp (ε * Cd) * Real.exp (-(ε * g.dist L y (Q.pt z'))) with hM
  have h1 := HJ X E w h L R δ o' Q hδ z' hz' k hk.1 M (by positivity) fun ζ hζ => by
    refine (hkn (Q.pt ζ)).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    rw [hM, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCb.le
    have hζR : ‖ζ‖ < R := by
      have := norm_add_le (ζ - z') z'
      rw [sub_add_cancel] at this
      linarith
    have h2 := HD X h μ g L hL0 E w m R δ o' Q hδ ζ z' hζR (by linarith)
    have h3 := g.dist_tri hL0.le y (Q.pt ζ) (Q.pt z')
    rw [g.dist_comm L y (Q.pt ζ)] at h3
    have h4 : g.dist L y (Q.pt z') ≤ g.dist L (Q.pt ζ) y + Cd := by
      have : Cd * ‖ζ - z'‖ ≤ Cd * 1 := by gcongr
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hε.le
    linarith
  refine h1.trans (le_of_eq ?_)
  rw [hM]; ring

end LaughlinSurface
