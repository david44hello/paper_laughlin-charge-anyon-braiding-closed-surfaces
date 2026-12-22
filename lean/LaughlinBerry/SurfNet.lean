-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.FockAlg
public import LaughlinBerry.Solve

@[expose] public section

/-!
# The net of a magnetic line

The surface is cut into finitely many measurable cells of physical diameter about one. The algebra of a set
of cells is the algebra of neutral measurements in it.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

variable {R : RefSurface} {A : ℝ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- A net of cells on the surface. -/
structure SurfNet (M : MagLine R A) (W : FockRep M.Space F) (κ : ℝ) extends FockNet κ W where
  pt : Λ → R.X
  cell : R.X → Λ
  cell_meas : ∀ x, MeasurableSet (cell ⁻¹' {x})
  near : ∀ y, M.dist.r (pt (cell y)) y ≤ 1
  d_eq : ∀ x y, d x y = M.dist.r (pt x) (pt y)
  Q_eq : ∀ (Z : Set Λ) (f : M.Space), Q Z f =ᵐ[M.ν] (cell ⁻¹' Z).indicator f
  mass : ∀ x, M.ν.real (cell ⁻¹' {x}) ≤ κ
  card : (Fintype.card Λ : ℝ) ≤ κ * M.L ^ 2

namespace SurfNet

/-! ### Masses of physical balls -/

theorem finite_ν (M : MagLine R A) : IsFiniteMeasure M.ν := by
  have : IsFiniteMeasure M.area := M.h.finite_area M.isArea
  rw [M.ν_eq]
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- The total mass is `L²`. -/
theorem mass_univ (M : MagLine R A) : M.ν.real univ = M.L ^ 2 := by
  have hpi := Real.pi_pos
  rw [M.ν_eq, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity), M.area_eq]
  field_simp

/-- The mass of a ball grows at most quadratically. -/
theorem exists_growth (A : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (R : RefSurface) (M : MagLine R A), 1 ≤ M.L →
    ∀ (x : R.X) (r : ℝ), 0 ≤ r → M.ν.real {y | M.dist.r x y ≤ r} ≤ C * (1 + r) ^ 2 := by
  obtain ⟨C, hC, H⟩ := growth_geom A
  refine ⟨C, hC, fun R M hL x r hr => ?_⟩
  rw [M.ν_eq]
  exact H R.X M.h M.area M.isArea M.geom M.L hL x r hr

/-- The mass of a ball of radius `1 / 2` is bounded below. -/
theorem exists_mass_lower (A : ℝ) : ∃ m : ℝ, 0 < m ∧ ∀ (R : RefSurface) (M : MagLine R A), 1 ≤ M.L →
    ∀ x : R.X, m ≤ M.ν.real {y | M.dist.r x y ≤ 1 / 2} := by
  by_cases hA1 : 1 ≤ A
  swap
  · exact ⟨1, one_pos, fun R M => absurd M.geom.A_one hA1⟩
  have hA0 : 0 < A := by linarith
  refine ⟨1 / (8 * A ^ 3), by positivity, ?_⟩
  intro R M hL x
  have hL0 := M.L_pos
  have hpi := Real.pi_pos
  have : IsFiniteMeasure M.area := M.h.finite_area M.isArea
  obtain ⟨k, hxs, hxb⟩ := M.geom.cover x
  set c := M.geom.ch k with hc
  set ρ : ℝ := 1 / (2 * A * M.L) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one (by positivity)]; nlinarith
  have hB3 : Metric.ball (c x) ρ ⊆ Metric.closedBall 0 3 := by
    intro z hz
    rw [Metric.mem_closedBall]
    have h1 := Metric.mem_ball.1 hz
    have h2 := Metric.mem_ball.1 hxb
    linarith [dist_triangle z (c x) 0]
  have hx3 := hB3 (Metric.mem_ball_self hρ0)
  have hsub : c.source ∩ c ⁻¹' Metric.ball (c x) ρ ⊆ {y | M.dist.r x y ≤ 1 / 2} := by
    rintro y ⟨hy, hyb⟩
    have h1 : M.geom.D (c.symm (c x)) (c.symm (c y)) ≤ A * ‖c x - c y‖ ^ 2 :=
      M.geom.lip k _ hx3 _ (hB3 hyb)
    rw [c.left_inv hxs, c.left_inv hy] at h1
    have h2 : ‖c x - c y‖ ≤ ρ := by
      rw [← dist_eq_norm, _root_.dist_comm]; exact (Metric.mem_ball.1 hyb).le
    have h3 : √(M.geom.D x y) ≤ A * ρ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans ?_⟩
      calc A * ‖c x - c y‖ ^ 2 ≤ A * ρ ^ 2 := by gcongr
        _ ≤ A ^ 2 * ρ ^ 2 := by gcongr; nlinarith
        _ = _ := by ring
    change M.L * √(M.geom.D x y) ≤ 1 / 2
    calc M.L * √(M.geom.D x y) ≤ M.L * (A * ρ) := by gcongr
      _ = 1 / 2 := by rw [hρ]; field_simp
  have h1 := M.isArea.setIntegral_eq (M.geom.ch_hol k) (Metric.isOpen_ball (x := c x) (ε := ρ))
    (hB3.trans (M.geom.disc k)) (continuous_const (y := (1 : ℝ)))
  simp only [mul_one, integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at h1
  have h2 : 1 / A * (Real.pi * ρ ^ 2) ≤ ∫ z in Metric.ball (c x) ρ, M.h.dens c z := by
    have h3 : ∫ _ in Metric.ball (c x) ρ, 1 / A ≤ ∫ z in Metric.ball (c x) ρ, M.h.dens c z := by
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) ?_
        Metric.isOpen_ball.measurableSet fun z hz => M.geom.dens_lower k z (hB3 hz)
      exact (((M.h.smooth c (M.geom.ch_hol k)).continuousOn.mono (M.geom.disc k)).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set hB3
    refine le_trans (le_of_eq ?_) h3
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Complex.volume_ball]
    simp [ENNReal.toReal_ofReal hρ0.le]
    ring
  have h4 : 1 / A * (Real.pi * ρ ^ 2) ≤ M.area.real {y | M.dist.r x y ≤ 1 / 2} :=
    (h2.trans (le_of_eq h1.symm)).trans (measureReal_mono hsub)
  rw [M.ν_eq, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity)]
  calc 1 / (8 * A ^ 3) = M.L ^ 2 / (2 * Real.pi) * (1 / A * (Real.pi * ρ ^ 2)) := by
        rw [hρ]; field_simp; norm_num
    _ ≤ _ := by gcongr

/-! ### Separated points and cells -/

section Cells

variable {X : Type} [MeasurableSpace X]

/-- Points with mutual distance more than one: the balls of radius `1 / 2` are disjoint. -/
theorem card_mul_le (d : DistFun X) {ν : Measure X} [IsFiniteMeasure ν] {m : ℝ}
    (hm : ∀ x, m ≤ ν.real {y | d.r x y ≤ 1 / 2}) {ι : Type} (S : Finset ι) (p : ι → X)
    (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 < d.r (p i) (p j)) (T : Set X)
    (hT : ∀ i ∈ S, {y | d.r (p i) y ≤ 1 / 2} ⊆ T) : (S.card : ℝ) * m ≤ ν.real T := by
  calc (S.card : ℝ) * m = ∑ _i ∈ S, m := by simp
    _ ≤ ∑ i ∈ S, ν.real {y | d.r (p i) y ≤ 1 / 2} := Finset.sum_le_sum fun i _ => hm (p i)
    _ = ν.real (⋃ i ∈ S, {y | d.r (p i) y ≤ 1 / 2}) := by
        refine (measureReal_biUnion_finset ?_ fun i _ =>
          measurableSet_le (d.meas _) measurable_const).symm
        intro i hi j hj hij
        refine Set.disjoint_left.2 fun y hy hy' => ?_
        have h1 : d.r (p i) y ≤ 1 / 2 := hy
        have h2 : d.r (p j) y ≤ 1 / 2 := hy'
        have h3 := d.tri (p i) y (p j)
        rw [d.symm y] at h3
        linarith [hS i hi j hj hij]
    _ ≤ _ := measureReal_mono (iUnion₂_subset hT)

/-- A maximal set of points with mutual distance more than one. -/
theorem exists_maximal (d : DistFun X) {n : ℕ} (hn : ∀ S : Finset X,
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 < d.r x y) → S.card ≤ n) :
    ∃ S : Finset X, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 < d.r x y) ∧ ∀ y, ∃ x ∈ S, d.r x y ≤ 1 := by
  classical
  let P : ℕ → Prop := fun k => ∃ S : Finset X,
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 < d.r x y) ∧ S.card = k
  have h0 : P 0 := ⟨∅, by simp, rfl⟩
  obtain ⟨S, hS, hk⟩ : P (Nat.findGreatest P n) := Nat.findGreatest_spec (Nat.zero_le n) h0
  refine ⟨S, hS, fun y => ?_⟩
  by_contra hy
  push Not at hy
  have hyS : y ∉ S := fun h => by
    have := hy y h
    rw [d.self] at this
    linarith
  have h1 : ∀ x ∈ insert y S, ∀ z ∈ insert y S, x ≠ z → 1 < d.r x z := by
    intro x hx z hz hxz
    rcases Finset.mem_insert.1 hx with hx1 | hx1 <;> rcases Finset.mem_insert.1 hz with hz1 | hz1
    · exact absurd (hx1.trans hz1.symm) hxz
    · rw [hx1, d.symm]; exact hy z hz1
    · rw [hz1]; exact hy x hx1
    · exact hS x hx1 z hz1 hxz
  have h2 : (insert y S).card = Nat.findGreatest P n + 1 := by
    rw [Finset.card_insert_of_notMem hyS, hk]
  have h3 := Nat.le_findGreatest (P := P) (hn _ h1) ⟨_, h1, rfl⟩
  omega

/-- A finite measurable cover has a measurable choice. -/
theorem exists_cell {Λ : Type} [Fintype Λ] (B : Λ → Set X) (hB : ∀ x, MeasurableSet (B x))
    (hc : ∀ y, ∃ x, y ∈ B x) :
    ∃ cell : X → Λ, (∀ x, MeasurableSet (cell ⁻¹' {x})) ∧ ∀ y, y ∈ B (cell y) := by
  classical
  let e := Fintype.equivFin Λ
  let p : X → ℕ → Prop := fun y k => ∃ h : k < Fintype.card Λ, y ∈ B (e.symm ⟨k, h⟩)
  have hp : ∀ y, ∃ k, p y k := fun y => by
    obtain ⟨x, hx⟩ := hc y
    exact ⟨e x, (e x).2, by simpa using hx⟩
  have hm : ∀ k, MeasurableSet {y | p y k} := fun k => by
    by_cases h : k < Fintype.card Λ
    · have h1 : {y | p y k} = B (e.symm ⟨k, h⟩) := by
        ext y; exact ⟨fun hy => hy.2, fun hy => ⟨h, hy⟩⟩
      rw [h1]; exact hB _
    · have h1 : {y | p y k} = ∅ := by
        ext y; exact ⟨fun hy => absurd hy.1 h, fun hy => hy.elim⟩
      rw [h1]; exact MeasurableSet.empty
  refine ⟨fun y => e.symm ⟨Nat.find (hp y), (Nat.find_spec (hp y)).1⟩, fun x => ?_,
    fun y => (Nat.find_spec (hp y)).2⟩
  have h1 : (fun y => e.symm ⟨Nat.find (hp y), (Nat.find_spec (hp y)).1⟩) ⁻¹' {x} =
      (fun y => Nat.find (hp y)) ⁻¹' {((e x : Fin _) : ℕ)} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, Equiv.symm_apply_eq, Fin.ext_iff]
  rw [h1]
  exact measurable_find hp hm (measurableSet_singleton _)

variable {ν : Measure X}

/-- The restriction to a measurable set, as an operator. -/
theorem exists_restrict (ν : Measure X) {s : Set X} (hs : MeasurableSet s) :
    ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, ∀ f : Lp ℂ 2 ν, T f =ᵐ[ν] s.indicator f := by
  obtain ⟨T, hT⟩ := Tame.exists_mul (ν := ν) (m := s.indicator 1) (measurable_one.indicator hs)
    (B := 1) (fun x => by by_cases hx : x ∈ s <;> simp [hx])
  refine ⟨T, fun f => (hT f).trans (Filter.Eventually.of_forall fun x => ?_)⟩
  by_cases hx : x ∈ s <;> simp [hx]

theorem restrict_comp {s t w : Set X} {S T T' : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}
    (hS : ∀ f : Lp ℂ 2 ν, S f =ᵐ[ν] s.indicator f) (hT : ∀ f : Lp ℂ 2 ν, T f =ᵐ[ν] t.indicator f)
    (hT' : ∀ f : Lp ℂ 2 ν, T' f =ᵐ[ν] w.indicator f) (h : s ∩ t = w) (u : Lp ℂ 2 ν) :
    S (T u) = T' u := by
  refine Lp.ext ?_
  filter_upwards [hS (T u), hT u, hT' u] with y h1 h2 h3
  rw [h1, h3, ← h, ← Set.indicator_indicator]
  by_cases hy : y ∈ s
  · rw [indicator_of_mem hy, indicator_of_mem hy, h2]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy]

theorem restrict_symm {s : Set X} {S : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}
    (hS : ∀ f : Lp ℂ 2 ν, S f =ᵐ[ν] s.indicator f) (u v : Lp ℂ 2 ν) : ⟪S u, v⟫_ℂ = ⟪u, S v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hS u, hS v] with y h1 h2
  rw [h1, h2]
  by_cases hy : y ∈ s <;> simp [hy]

end Cells

end SurfNet

/-- **The net exists**, with a constant that depends only on `A`. -/
theorem exists_surfNet (A : ℝ) : ∃ κ : ℝ, 0 < κ ∧ ∀ (R : RefSurface) (M : MagLine R A), 1 ≤ M.L →
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      (W : FockRep M.Space F), Nonempty (SurfNet M W κ) := by
  obtain ⟨m, hm, Hm⟩ := SurfNet.exists_mass_lower A
  obtain ⟨C, hC, HC⟩ := SurfNet.exists_growth A
  refine ⟨4 * C / m + 4 * C + 1 / m, by positivity, ?_⟩
  intro R M hL F _ _ _ W
  classical
  have hfin : IsFiniteMeasure M.ν := SurfNet.finite_ν M
  have hcard : ∀ S : Finset R.X, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 < M.dist.r x y) →
      (S.card : ℝ) ≤ 1 / m * M.L ^ 2 := by
    intro S hS
    have h1 := SurfNet.card_mul_le M.dist (Hm R M hL) S id hS univ fun _ _ => subset_univ _
    rw [SurfNet.mass_univ] at h1
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hm]
    exact h1
  obtain ⟨S, hS, hcov⟩ := SurfNet.exists_maximal M.dist (n := ⌊1 / m * M.L ^ 2⌋₊)
    fun S hS => Nat.le_floor (hcard S hS)
  obtain ⟨cell, hcm, hcell⟩ := SurfNet.exists_cell (Λ := {x // x ∈ S})
    (fun x => {y | M.dist.r x y ≤ 1}) (fun x => measurableSet_le (M.dist.meas _) measurable_const)
    (fun y => by obtain ⟨x, hx, hxy⟩ := hcov y; exact ⟨⟨x, hx⟩, hxy⟩)
  have hmeas : ∀ Z : Set {x // x ∈ S}, MeasurableSet (cell ⁻¹' Z) := fun Z => by
    rw [← Set.biUnion_preimage_singleton]
    exact Z.toFinite.measurableSet_biUnion fun x _ => hcm x
  choose Q hQ using fun Z : Set {x // x ∈ S} => SurfNet.exists_restrict M.ν (hmeas Z)
  choose B hB hBc using fun Z : Set {x // x ∈ S} =>
    W.localAlg_star (LinearMap.range (Q Z : M.Space →ₗ[ℂ] M.Space))
  have hdisj : ∀ Z Z' : Set {x // x ∈ S}, Disjoint Z Z' → ∀ u, Q Z (Q Z' u) = 0 := by
    intro Z Z' h u
    rw [SurfNet.restrict_comp (hQ Z) (hQ Z') (hQ ∅)
      (by rw [← preimage_inter, h.inter_eq]) u]
    refine Lp.ext ?_
    filter_upwards [hQ ∅ u, Lp.coeFn_zero ℂ 2 M.ν] with y h1 h2
    rw [h1, h2]; simp
  have hmono : ∀ Z Z' : Set {x // x ∈ S}, Z ⊆ Z' → ∀ u, Q Z' (Q Z u) = Q Z u ∧
      Q Z (Q Z' u) = Q Z u := by
    intro Z Z' h u
    exact ⟨SurfNet.restrict_comp (hQ Z') (hQ Z) (hQ Z)
        (by rw [← preimage_inter, inter_eq_right.2 h]) u,
      SurfNet.restrict_comp (hQ Z) (hQ Z') (hQ Z) (by rw [← preimage_inter, inter_eq_left.2 h]) u⟩
  exact ⟨{
    Λ := {x // x ∈ S}
    d := fun x y => M.dist.r x y
    d_self := fun x => M.dist.self _
    d_comm := fun x y => M.dist.symm _ _
    d_tri := fun x y z => M.dist.tri _ _ _
    growth := fun x r hr => by
      have h1 := SurfNet.card_mul_le M.dist (Hm R M hL)
        (Finset.univ.filter fun y : {x // x ∈ S} => M.dist.r x y ≤ r) (fun y => (y : R.X))
        (fun i _ j _ hij => hS i i.2 j j.2 fun h => hij (Subtype.ext h))
        {y | M.dist.r x y ≤ r + 1 / 2} (fun i hi y hy => by
          have h2 : M.dist.r x i ≤ r := (Finset.mem_filter.1 hi).2
          have h3 : M.dist.r i y ≤ 1 / 2 := hy
          exact (M.dist.tri x i y).trans (by linarith))
      have h2 := HC R M hL x (r + 1 / 2) (by linarith)
      have h3 : C * (1 + (r + 1 / 2)) ^ 2 ≤ 4 * C * (1 + r) ^ 2 := by
        have : (1 + (r + 1 / 2)) ^ 2 ≤ (2 * (1 + r)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        nlinarith
      refine ((le_div_iff₀ hm).2 (h1.trans (h2.trans h3))).trans ?_
      have h4 : 0 ≤ (4 * C + 1 / m) * (1 + r) ^ 2 := by positivity
      calc 4 * C * (1 + r) ^ 2 / m = 4 * C / m * (1 + r) ^ 2 := by ring
        _ ≤ 4 * C / m * (1 + r) ^ 2 + (4 * C + 1 / m) * (1 + r) ^ 2 := by linarith
        _ = _ := by ring
    A := B
    closed := hBc
    mono := fun Z Z' h => by
      intro T hT
      have h1 : T ∈ (B Z : Set (F →L[ℂ] F)) := hT
      rw [hB Z] at h1
      have h2 : T ∈ (B Z' : Set (F →L[ℂ] F)) := by
        rw [hB Z']
        refine W.localAlg_mono ?_ h1
        rintro _ ⟨u, rfl⟩
        exact ⟨Q Z u, (hmono Z Z' h u).1⟩
      exact h2
    comm := fun Z Z' h T hT T' hT' => by
      have h1 : T ∈ (B Z : Set (F →L[ℂ] F)) := hT
      have h2 : T' ∈ (B Z' : Set (F →L[ℂ] F)) := hT'
      rw [hB] at h1 h2
      refine W.localAlg_comm ?_ h1 h2
      rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      change ⟪Q Z u, Q Z' v⟫_ℂ = 0
      rw [SurfNet.restrict_symm (hQ Z), hdisj Z Z' h, inner_zero_right]
    Q := Q
    Q_proj := fun Z => ⟨SurfNet.restrict_symm (hQ Z), fun u => (hmono Z Z le_rfl u).1⟩
    Q_mono := hmono
    Q_univ := fun u => by
      refine Lp.ext ?_
      filter_upwards [hQ univ u] with y h1
      rw [h1]; simp
    Q_disj := hdisj
    A_eq := hB
    pt := fun x => x
    cell := cell
    cell_meas := hcm
    near := hcell
    d_eq := fun x y => rfl
    Q_eq := hQ
    mass := fun x => by
      have h1 : cell ⁻¹' {x} ⊆ {y | M.dist.r x y ≤ 1} := fun y hy => by
        have h2 := hcell y
        rw [show cell y = x from hy] at h2
        exact h2
      refine (measureReal_mono h1).trans ((HC R M hL x 1 zero_le_one).trans ?_)
      have h4 : 0 ≤ 4 * C / m + 1 / m := by positivity
      linarith
    card := by
      rw [Fintype.card_coe]
      refine (hcard S hS).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have h4 : 0 ≤ 4 * C / m + 4 * C := by positivity
      linarith }⟩

namespace SurfNet

/-- An exponential is smaller than every power. -/
theorem exp_le_pow {ε : ℝ} (hε : 0 < ε) (r m : ℕ) :
    Real.exp (-(ε * r)) ≤ Real.exp ε * (m.factorial / ε ^ m) / (1 + r) ^ m := by
  have h1 : 0 ≤ ε * (1 + (r : ℝ)) := by positivity
  have h2 := Real.pow_div_factorial_le_exp _ h1 m
  have h3 : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ h3, mul_pow] at h2
  have h4 : (1 + (r : ℝ)) ^ m ≤ Real.exp (ε * (1 + r)) * (m.factorial / ε ^ m) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    exact h2
  calc Real.exp (-(ε * r)) * (1 + (r : ℝ)) ^ m
      ≤ Real.exp (-(ε * r)) * (Real.exp (ε * (1 + r)) * (m.factorial / ε ^ m)) := by gcongr
    _ = Real.exp ε * (m.factorial / ε ^ m) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The part of a vector outside a set `s`, if the complement of `s` lies in `t`. -/
theorem norm_sub_restrict_le {X : Type} [MeasurableSpace X] {ν : Measure X} {s t : Set X}
    (ht : MeasurableSet t) (hst : sᶜ ⊆ t) {S : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}
    (hS : ∀ f : Lp ℂ 2 ν, S f =ᵐ[ν] s.indicator f) (u : Lp ℂ 2 ν) :
    ‖u - S u‖ ^ 2 ≤ ∫ z in t, ‖u z‖ ^ 2 ∂ν := by
  rw [Tame.norm_sq_eq, ← integral_indicator ht]
  refine integral_mono_ae (Tame.integrable_sq _) ((Tame.integrable_sq u).indicator ht) ?_
  filter_upwards [Lp.coeFn_sub u (S u), hS u] with y h1 h2
  change ‖(u - S u : Lp ℂ 2 ν) y‖ ^ 2 ≤ _
  rw [h1, Pi.sub_apply, h2]
  by_cases hy : y ∈ s
  · rw [indicator_of_mem hy, sub_self, norm_zero, zero_pow two_ne_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _
  · rw [indicator_of_notMem hy, sub_zero, indicator_of_mem (hst hy)]

end SurfNet

/-- **From tails to cells.** A vector whose part at distance at least `r` from `y` has the norm at most
`B exp (-ε r)` for all `r ≥ 0` is concentrated at the cell of `y`, with the strength `B`. -/
theorem SurfNet.vec_of_tail {ε : ℝ} (hε : 0 < ε) : ∃ C : ℕ → ℝ, ∀ (R : RefSurface) (A κ : ℝ)
    (M : MagLine R A) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F) (N : SurfNet M W κ) (y : R.X) (u : M.Space) (B : ℝ), 0 ≤ B →
    (∀ r, 0 ≤ r → ∫ z in {z | r ≤ M.dist.r y z}, ‖u z‖ ^ 2 ∂M.ν ≤ (B * Real.exp (-(ε * r))) ^ 2) →
      N.toFockNet.Vec C (N.cell y) B u := by
  refine ⟨fun m => Real.exp (3 * ε) * (m.factorial / ε ^ m), ?_⟩
  intro R A κ M F _ _ _ W N y u B hB hu
  constructor
  · have h1 := hu 0 le_rfl
    have h2 : {z | 0 ≤ M.dist.r y z} = univ := eq_univ_of_forall fun z => M.dist.nonneg y z
    rw [h2, setIntegral_univ, ← Tame.norm_sq_eq, mul_zero, neg_zero, Real.exp_zero, mul_one] at h1
    have h3 := le_of_sq_le_sq h1 hB
    have h4 : 1 ≤ Real.exp (3 * ε) := Real.one_le_exp (by positivity)
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, mul_one]
    nlinarith
  · intro r m
    set ρ : ℝ := max ((r : ℝ) - 2) 0 with hρ
    have hsub : (N.cell ⁻¹' N.ball (N.cell y) r)ᶜ ⊆ {z | ρ ≤ M.dist.r y z} := by
      intro z hz
      have h1 : ¬ N.d (N.cell y) (N.cell z) ≤ r := hz
      rw [N.d_eq, not_le] at h1
      have h2 := N.near y
      have h3 := N.near z
      have h4 := M.dist.tri (N.pt (N.cell y)) y (N.pt (N.cell z))
      have h5 := M.dist.tri y z (N.pt (N.cell z))
      rw [M.dist.symm z] at h5
      exact max_le (by linarith) (M.dist.nonneg y z)
    have h1 := (SurfNet.norm_sub_restrict_le (measurableSet_le measurable_const (M.dist.meas y)) hsub
      (N.Q_eq (N.ball (N.cell y) r)) u).trans (hu ρ (le_max_right _ _))
    have h2 := le_of_sq_le_sq h1 (by positivity)
    have h3 : Real.exp (-(ε * ρ)) ≤ Real.exp (2 * ε) * Real.exp (-(ε * r)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : (r : ℝ) - 2 ≤ ρ := le_max_left _ _
      nlinarith
    have h4 := SurfNet.exp_le_pow hε r m
    calc ‖u - N.Q (N.ball (N.cell y) r) u‖ ≤ B * Real.exp (-(ε * ρ)) := h2
      _ ≤ B * (Real.exp (2 * ε) * (Real.exp ε * (m.factorial / ε ^ m) / (1 + r) ^ m)) := by
          gcongr
          exact h3.trans (by gcongr)
      _ = _ := by
          rw [show 3 * ε = 2 * ε + ε by ring, Real.exp_add]; ring

/-- A measurement in a compact set `K` commutes with the algebra of every set of cells that does not
meet `K`. -/
theorem SurfNet.region_comm {κ : ℝ} {M : MagLine R A} {W : FockRep M.Space F} (N : SurfNet M W κ)
    (K : Set R.X) (Z : Set N.Λ) (hZ : ∀ y ∈ K, N.cell y ∉ Z) :
    ∀ u ∈ M.region K, ∀ v ∈ LinearMap.range (N.Q Z : M.Space →ₗ[ℂ] M.Space), ⟪u, v⟫_ℂ = 0 := by
  rintro u hu _ ⟨v, rfl⟩
  change ⟪u, N.Q Z v⟫_ℂ = 0
  have hu' : ∀ᵐ x ∂M.ν, x ∉ K → u x = 0 := hu
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hu', N.Q_eq Z v] with y h1 h2
  by_cases hy : y ∈ K
  · rw [h2, indicator_of_notMem (s := N.cell ⁻¹' Z) (hZ y hy), inner_zero_right]; rfl
  · rw [h1 hy, inner_zero_left]; rfl

namespace SurfNet

/-! ### Comparison of two metrics in one conformal class -/

section Compare

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X]
  {A₀ : ℝ} {h₀ : SurfMetric X} {μ₀ : Measure X}

omit [IsManifold 𝓘(ℂ) ω X] in
/-- The substitute for the distance is bounded by the distance in any holomorphic chart, on a convex set
where the density is bounded. -/
theorem sqrt_D_le (g : BoundedGeom A₀ h₀ μ₀) {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c)
    {B : Set ℂ} (hB : Convex ℝ B) (hBt : B ⊆ c.target) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : ∀ z ∈ B, h₀.dens c z ≤ T) {p p' : ℂ} (hp : p ∈ B) (hp' : p' ∈ B) :
    √(g.D (c.symm p) (c.symm p')) ≤ √(4 * A₀ * T) * ‖p - p'‖ := by
  have hA0 : 0 < A₀ := one_pos.trans_le g.A_one
  set u : g.J → ℝ := fun j => g.F j (c.symm p) - g.F j (c.symm p') with hu
  set S : ℝ := ∑ j, u j ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hF (q : ℂ) (hq : q ∈ B) (j : g.J) : DifferentiableAt ℝ (fun ζ => g.F j (c.symm ζ)) q :=
    ((g.smooth j).contDiffAt hc (hBt hq)).differentiableAt (by simp)
  -- the derivative in the direction of the difference
  set ψ : ℂ → ℝ := fun ζ => ∑ j, u j * g.F j (c.symm ζ) with hψ
  set K : ℝ := √S * √(4 * A₀ * T) with hK
  have hψd (q : ℂ) (hq : q ∈ B) : DifferentiableAt ℝ ψ q :=
    DifferentiableAt.fun_sum fun j _ => (hF q hq j).const_mul (u j)
  have hψb (q : ℂ) (hq : q ∈ B) : ‖fderiv ℝ ψ q‖ ≤ K := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h1 : fderiv ℝ ψ q v = ∑ j, u j * fderiv ℝ (fun ζ => g.F j (c.symm ζ)) q v := by
      rw [hψ, fderiv_fun_sum fun j _ => (hF q hq j).const_mul (u j)]
      simp only [_root_.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fderiv_const_mul (hF q hq j)]; rfl
    rw [h1, Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc (∑ j, u j * fderiv ℝ (fun ζ => g.F j (c.symm ζ)) q v) ^ 2
        ≤ S * ∑ j, (fderiv ℝ (fun ζ => g.F j (c.symm ζ)) q v) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ S * ∑ j, 4 * ‖dbarC (fun ζ => (g.F j (c.symm ζ) : ℂ)) q‖ ^ 2 * ‖v‖ ^ 2 := by
          gcongr with j; exact fderiv_sq_le (hF q hq j) v
      _ = S * (4 * (∑ j, ‖dbarC (fun ζ => (g.F j (c.symm ζ) : ℂ)) q‖ ^ 2) * ‖v‖ ^ 2) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ S * (4 * (A₀ * T) * ‖v‖ ^ 2) := by
          have h2 := g.grad c hc q (hBt hq)
          have h3 := hT q hq
          gcongr
          exact h2.trans (by gcongr)
      _ = (K * ‖v‖) ^ 2 := by
          rw [hK, mul_pow, mul_pow, Real.sq_sqrt hS0, Real.sq_sqrt (by positivity)]; ring
  have h1 := hB.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hψd hψb hp' hp
  have h2 : ψ p - ψ p' = S := by
    rw [hψ, hS, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hu]; ring
  rw [h2, Real.norm_of_nonneg hS0, hK] at h1
  change √S ≤ _
  rcases (Real.sqrt_nonneg S).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_left ?_ h0
    rw [Real.mul_self_sqrt hS0]; linarith

omit [IsManifold 𝓘(ℂ) ω X] in
/-- The substitute for the distance separates points. -/
theorem D_pos (g : BoundedGeom A₀ h₀ μ₀) {x y : X} (hxy : x ≠ y) : 0 < g.D x y := by
  refine (g.D_nonneg x y).lt_of_ne fun h0 => hxy ?_
  have hA0 : 0 < A₀ := one_pos.trans_le g.A_one
  obtain ⟨k, hx, hxb⟩ := g.cover x
  obtain ⟨hy, -, h1⟩ := g.near k x hx (Metric.ball_subset_closedBall hxb) y
    (by change g.D x y ≤ _; rw [← h0]; positivity)
  change _ ≤ A₀ * g.D x y at h1
  rw [← h0, mul_zero] at h1
  have h2 : ‖g.ch k x - g.ch k y‖ = 0 := by
    have := norm_nonneg (g.ch k x - g.ch k y)
    nlinarith
  exact (g.ch k).injOn hx hy (sub_eq_zero.1 (norm_eq_zero.1 h2))

theorem continuous_sqrt_D (g : BoundedGeom A₀ h₀ μ₀) : Continuous fun p : X × X => √(g.D p.1 p.2) := by
  have h2 (j : g.J) : Continuous (g.F j) := (g.smooth j).continuous
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ =>
    (((h2 j).comp continuous_fst).sub ((h2 j).comp continuous_snd)).pow 2)

/-- Disjoint compact sets have a positive distance. -/
theorem exists_sqrt_D_lower (g : BoundedGeom A₀ h₀ μ₀) {K K' : Set X} (hK : IsCompact K)
    (hK' : IsCompact K') (hd : Disjoint K K') :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ K', δ ≤ √(g.D x y) := by
  rcases (K ×ˢ K').eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun x hx y hy => absurd (show (x, y) ∈ K ×ˢ K' from ⟨hx, hy⟩) (by simp [h])⟩
  · obtain ⟨p, hp, hmin⟩ := (hK.prod hK').exists_isMinOn h (continuous_sqrt_D g).continuousOn
    exact ⟨_, Real.sqrt_pos.2 (D_pos g (hd.ne_of_mem hp.1 hp.2)), fun x hx y hy =>
      hmin (show (x, y) ∈ K ×ˢ K' from ⟨hx, hy⟩)⟩

end Compare

end SurfNet

/-- **Reference and physical distances.** Disjoint compact sets have physical distance at least `c L`. -/
theorem MagLine.dist_lower (R : RefSurface) (A : ℝ) (K K' : Set R.X) (hK : IsCompact K)
    (hK' : IsCompact K') (hd : Disjoint K K') : ∃ c : ℝ, 0 < c ∧ ∀ (M : MagLine R A),
      ∀ x ∈ K, ∀ y ∈ K', c * M.L ≤ M.dist.r x y := by
  by_cases hA1 : 1 ≤ A
  swap
  · exact ⟨1, one_pos, fun M => absurd M.geom.A_one hA1⟩
  have hA0 : 0 < A := by linarith
  obtain ⟨A₀, ⟨g⟩⟩ := exists_boundedGeom R.h R.isArea
  have hA₀ : 0 < A₀ := one_pos.trans_le g.A_one
  obtain ⟨δ, hδ, hmin⟩ := SurfNet.exists_sqrt_D_lower g hK hK' hd
  set C : ℝ := √(4 * A₀ * (A * A)) * √A with hC
  have hC0 : 0 < C := by positivity
  refine ⟨min (1 / A) (δ / C), by positivity, fun M x hx y hy => ?_⟩
  change _ ≤ M.L * √(M.geom.D x y)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ M.L_pos.le
  rcases le_or_gt (M.geom.D x y) (1 / A) with h | h
  · refine (min_le_right _ _).trans ?_
    obtain ⟨k, hxs, hxb⟩ := M.geom.cover x
    obtain ⟨hys, hyb, hyn⟩ := M.geom.near k x hxs (Metric.ball_subset_closedBall hxb) y h
    have h1 := SurfNet.sqrt_D_le g (M.geom.ch_hol k) (convex_closedBall (0 : ℂ) 3) (M.geom.disc k)
      (T := A * A) (by positivity)
      (fun z hz => ((M.cmp _ (M.geom.ch_hol k) z (M.geom.disc k hz)).1).trans
        (mul_le_mul_of_nonneg_left (M.geom.dens_upper k z hz) hA0.le))
      (Metric.closedBall_subset_closedBall (by norm_num) (Metric.ball_subset_closedBall hxb))
      (Metric.closedBall_subset_closedBall (by norm_num) hyb)
    rw [(M.geom.ch k).left_inv hxs, (M.geom.ch k).left_inv hys] at h1
    have h2 : ‖M.geom.ch k x - M.geom.ch k y‖ ≤ √A * √(M.geom.D x y) := by
      rw [← Real.sqrt_mul hA0.le]
      exact Real.le_sqrt_of_sq_le hyn
    rw [div_le_iff₀ hC0]
    calc δ ≤ √(g.D x y) := hmin x hx y hy
      _ ≤ √(4 * A₀ * (A * A)) * (√A * √(M.geom.D x y)) := h1.trans (by gcongr)
      _ = √(M.geom.D x y) * C := by rw [hC]; ring
  · refine (min_le_left _ _).trans (Real.le_sqrt_of_sq_le (le_trans ?_ h.le))
    have h1 : 1 / A ≤ 1 := by rw [div_le_one hA0]; exact hA1
    have h2 : 0 < 1 / A := by positivity
    nlinarith

/-- The reference neighbourhoods contain physical balls of radius `c L`. -/
theorem MagLine.ball_subset (R : RefSurface) (A : ℝ) (K O : Set R.X) (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) : ∃ c : ℝ, 0 < c ∧ ∀ (M : MagLine R A), ∀ x ∈ K, ∀ y, M.dist.r x y ≤ c * M.L → y ∈ O := by
  obtain ⟨c, hc, H⟩ := MagLine.dist_lower R A K Oᶜ hK hO.isClosed_compl.isCompact
    (Set.disjoint_compl_right_iff_subset.2 hKO)
  refine ⟨c / 2, by positivity, fun M x hx y hy => ?_⟩
  by_contra hyO
  have h1 := H M x hx y hyO
  have h2 := mul_pos hc M.L_pos
  linarith

end LaughlinBerry
