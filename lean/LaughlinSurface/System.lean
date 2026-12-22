-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Square
public import LaughlinSurface.Local
public import LaughlinGap.Pair
public import LaughlinDefs
public import LaughlinSurface.Jets

@[expose] public section

/-!
# The jet system of a surface

Finitely many physical frames cover the surface. A measurable choice of one of them at every point
gives jets that depend measurably on the point. They form a jet system whose Hamiltonian is the
Hamiltonian of the surface.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

variable {A : ℝ}

instance (S : SurfaceModel A) : CompleteSpace S.U := FiniteDimensional.complete ℂ S.U

instance (S : SurfaceModel A) : CompleteSpace S.V := FiniteDimensional.complete ℂ S.V

namespace JetAux

/-- A finite cover by measurable sets has a measurable choice of one member at every point. -/
theorem exists_choice {Y K : Type} [MeasurableSpace Y] [Finite K] (B : K → Set Y)
    (hB : ∀ k, MeasurableSet (B k)) (hc : ∀ x, ∃ k, x ∈ B k) :
    ∃ κ : Y → K, (∀ x, x ∈ B (κ x)) ∧ ∀ k, MeasurableSet (κ ⁻¹' {k}) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin K
  have hp : ∀ x, ∃ N : ℕ, ∃ k, ((e k : Fin n) : ℕ) = N ∧ x ∈ B k := fun x => by
    obtain ⟨k, hk⟩ := hc x
    exact ⟨_, k, rfl, hk⟩
  have hm : ∀ N : ℕ, MeasurableSet {x | ∃ k, ((e k : Fin n) : ℕ) = N ∧ x ∈ B k} := fun N => by
    have h1 : {x | ∃ k, ((e k : Fin n) : ℕ) = N ∧ x ∈ B k} =
        ⋃ k, {x | ((e k : Fin n) : ℕ) = N ∧ x ∈ B k} := by
      ext x; simp
    rw [h1]
    refine MeasurableSet.iUnion fun k => ?_
    by_cases hk : ((e k : Fin n) : ℕ) = N
    · simpa [hk] using hB k
    · simp [hk]
  have hN := measurable_find hp hm
  choose κ hκ hκB using fun x => Nat.find_spec (hp x)
  refine ⟨κ, hκB, fun k => ?_⟩
  have h2 : κ ⁻¹' {k} = (fun x => Nat.find (hp x)) ⁻¹' {((e k : Fin n) : ℕ)} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    rw [← hκ x]
    exact ⟨fun h => by rw [h], fun h => e.injective (Fin.val_injective h)⟩
  rw [h2]
  exact hN (measurableSet_singleton _)

/-- A function that agrees on each of finitely many measurable pieces with a measurable function is
measurable. -/
theorem measurable_pieces {Y K β : Type} [MeasurableSpace Y] [MeasurableSpace β] [Finite K]
    {κ : Y → K} (hκ : ∀ k, MeasurableSet (κ ⁻¹' {k})) (f : K → Y → β) (hf : ∀ k, Measurable (f k))
    {g : Y → β} (hg : ∀ x, g x = f (κ x) x) : Measurable g := by
  intro s hs
  have h1 : g ⁻¹' s = ⋃ k, κ ⁻¹' {k} ∩ f k ⁻¹' s := by
    ext x
    simp [hg x]
  rw [h1]
  exact MeasurableSet.iUnion fun k => (hκ k).inter (hf k hs)

section vectors

variable {Y W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

theorem eq_sum_inner (u : Y → W) (x : Y) : u x = ∑ k, conj ⟪u x, stdOrthonormalBasis ℂ W k⟫_ℂ •
    stdOrthonormalBasis ℂ W k := by
  conv_lhs => rw [← (stdOrthonormalBasis ℂ W).sum_repr' (u x)]
  exact Finset.sum_congr rfl fun k _ => by rw [inner_conj_symm]

/-- A field of vectors is measurable if its products with all fixed vectors are. -/
theorem stronglyMeasurable_of_inner [MeasurableSpace Y] {u : Y → W}
    (H : ∀ s, Measurable fun x => ⟪u x, s⟫_ℂ) : StronglyMeasurable u := by
  have h1 : u = fun x => ∑ k, conj ⟪u x, stdOrthonormalBasis ℂ W k⟫_ℂ •
      stdOrthonormalBasis ℂ W k := funext (eq_sum_inner u)
  rw [h1]
  exact Finset.stronglyMeasurable_fun_sum _ fun k _ =>
    (continuous_conj.measurable.comp (H _)).stronglyMeasurable.smul_const _

/-- A field of vectors is bounded if its products with all fixed vectors are. -/
theorem bdd_of_inner {u : Y → W} (H : ∀ s, ∃ C : ℝ, ∀ x, ‖⟪u x, s⟫_ℂ‖ ≤ C) :
    ∃ C : ℝ, ∀ x, ‖u x‖ ≤ C := by
  choose C hC using H
  refine ⟨∑ k, C (stdOrthonormalBasis ℂ W k), fun x => ?_⟩
  rw [eq_sum_inner u x]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, (stdOrthonormalBasis ℂ W).norm_eq_one, mul_one, RCLike.norm_conj]
  exact hC _ x

end vectors

section jets

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X} {w : E.HermWeight}
  {h : SurfMetric X} {L m R δ : ℝ} {K : Type} [Finite K] {o : K → X}

/-- The jets of a fixed section, in finitely many frames, are measurable. -/
theorem measurable_jet [MeasurableSpace X] {κ : X → K} (hκ : ∀ k, MeasurableSet (κ ⁻¹' {k}))
    {ζ : X → ℂ} (hζ : Measurable ζ) (hR : ∀ x, ‖ζ x‖ < R)
    (P : ∀ k, HolLine.PhysFrame w h L m R δ (o k)) (j : ℕ) {s : E.ι → X → ℂ} (hs : E.IsHol s) :
    Measurable fun x => (P (κ x)).jet j (ζ x) s := by
  classical
  refine measurable_pieces hκ
    (fun k x => (Metric.ball (0 : ℂ) R).piecewise (fun z => (P k).jet j z s) (fun _ => 0) (ζ x))
    (fun k => (((P k).jet_continuousOn j hs).measurable_piecewise continuousOn_const
      Metric.isOpen_ball.measurableSet).comp hζ) fun x => ?_
  rw [piecewise_eq_of_mem _ _ _ (mem_ball_zero_iff.2 (hR x))]

/-- The jets of a fixed section, in finitely many frames of radius larger than one, are bounded over
the unit discs. -/
theorem bdd_jet (hR : 1 < R) (P : ∀ k, HolLine.PhysFrame w h L m R δ (o k)) (j : ℕ)
    {s : E.ι → X → ℂ} (hs : E.IsHol s) :
    ∃ C : ℝ, ∀ k, ∀ z : ℂ, ‖z‖ < 1 → ‖(P k).jet j z s‖ ≤ C := by
  have h1 : ∀ k, ∃ C : ℝ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖(P k).jet j z s‖ ≤ C := fun k =>
    (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (((P k).jet_continuousOn j hs).mono (Metric.closedBall_subset_ball hR))
  choose C hC using h1
  obtain ⟨M, hM⟩ := (Set.finite_range C).bddAbove
  exact ⟨M, fun k z hz => (hC k z (mem_closedBall_zero_iff.2 hz.le)).trans (hM (mem_range_self k))⟩

end jets

end JetAux

/-- Finitely many physical frames, with a measurable choice `κ x` of one of them at every point, and
the physical coordinate `ζ x` of the point in this frame. -/
structure JetData (S : SurfaceModel A) (R δ : ℝ) where
  K : Type
  [fK : Fintype K]
  o : K → S.X
  Q : ∀ k, HolLine.PhysFrame S.w S.h S.L 1 R δ (o k)
  κ : S.X → K
  ζ : S.X → ℂ
  κ_meas : ∀ k, MeasurableSet (κ ⁻¹' {k})
  ζ_meas : Measurable ζ
  ζ_lt : ∀ x, ‖ζ x‖ < 1
  pt_eq : ∀ x, (Q (κ x)).pt (ζ x) = x

attribute [instance] JetData.fK

/-- If physical frames exist around every point, then finitely many of them can be chosen. -/
theorem exists_jetData (S : SurfaceModel A) {R δ : ℝ} (hR : 1 ≤ R)
    (H : ∀ o, Nonempty (HolLine.PhysFrame S.w S.h S.L 1 R δ o)) : Nonempty (JetData S R δ) := by
  classical
  have P := fun o => (H o).some
  -- the discs of physical radius one
  let B : S.X → Set S.X := fun o =>
    (P o).c.source ∩ (P o).c ⁻¹' Metric.ball ((P o).c o) (1 / (P o).lam)
  have hBo : ∀ o, IsOpen (B o) := fun o =>
    (P o).c.isOpen_inter_preimage Metric.isOpen_ball
  have hBm : ∀ o, o ∈ B o := fun o =>
    ⟨(P o).mem, Metric.mem_ball_self (one_div_pos.2 (P o).lam_pos)⟩
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover B fun o _ => (hBo o).mem_nhds (hBm o)
  obtain ⟨κ, hκ, hκm⟩ := JetAux.exists_choice (K := t) (fun k => B k)
    (fun k => (hBo k).measurableSet) fun x => by
      obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      exact ⟨⟨k, hk⟩, hx⟩
  have hlam : ∀ o, ((P o).lam : ℂ) ≠ 0 := fun o => ofReal_ne_zero.2 (P o).lam_pos.ne'
  refine ⟨{
    K := t
    o := fun k => k
    Q := fun k => P k
    κ := κ
    ζ := fun x => (P (κ x)).lam * ((P (κ x)).c x - (P (κ x)).c (κ x))
    κ_meas := hκm
    ζ_meas := ?_
    ζ_lt := fun x => ?_
    pt_eq := fun x => ?_ }⟩
  · refine JetAux.measurable_pieces hκm (fun k => (B k).piecewise
      (fun x => (P k).lam * ((P k).c x - (P k).c k)) fun _ => 0) (fun k => ?_) fun x => ?_
    · refine ContinuousOn.measurable_piecewise ?_ continuousOn_const (hBo k).measurableSet
      exact continuousOn_const.mul
        (((P k).c.continuousOn.mono inter_subset_left).sub continuousOn_const)
    · rw [piecewise_eq_of_mem _ _ _ (hκ x)]
  · have h1 := (hκ x).2
    rw [mem_preimage, mem_ball_iff_norm, lt_div_iff₀ (P (κ x)).lam_pos] at h1
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (P (κ x)).lam_pos, mul_comm]
    exact h1
  · change (P (κ x)).c.symm ((P (κ x)).c (κ x) +
      (P (κ x)).lam * ((P (κ x)).c x - (P (κ x)).c (κ x)) / (P (κ x)).lam) = x
    rw [mul_div_cancel_left₀ _ (hlam _), add_sub_cancel]
    exact (P (κ x)).c.left_inv (hκ x).1

namespace JetData

variable {S : SurfaceModel A} {R δ : ℝ}

/-- The coordinate of a point lies in the disc of its frame. -/
theorem ζ_lt_R (D : JetData S R δ) (hR : 1 ≤ R) (x : S.X) : ‖D.ζ x‖ < R := (D.ζ_lt x).trans_le hR

/-- The jet of order `j` at the point `x`, as a linear functional on the sections of `𝓛`. -/
def lu (D : JetData S R δ) (hR : 1 ≤ R) (j : ℕ) (x : S.X) : S.U →ₗ[ℂ] ℂ where
  toFun s := (D.Q (D.κ x)).jet j (D.ζ x) (S.toU s).val
  map_add' s t := by
    rw [map_add, HolLine.HolSpace.val_add]
    exact (D.Q (D.κ x)).jet_add j (D.ζ_lt_R hR x) (S.toU s).hol (S.toU t).hol
  map_smul' a s := by
    rw [map_smul, HolLine.HolSpace.val_smul]
    exact (D.Q (D.κ x)).jet_smul j (D.ζ_lt_R hR x) a (S.toU s).hol

/-- The jet of order `p` at the point `x`, as a linear functional on the sections of `𝓛² ⊗ K`. -/
def lv (D : JetData S R δ) (hR : 1 ≤ R) (hδ : δ ≤ 1 / 2) (p : ℕ) (x : S.X) : S.V →ₗ[ℂ] ℂ where
  toFun s := ((D.Q (D.κ x)).sq S.L_pos hδ).jet p (D.ζ x) (S.toV s).val
  map_add' s t := by
    rw [map_add, HolLine.HolSpace.val_add]
    exact ((D.Q (D.κ x)).sq S.L_pos hδ).jet_add p (D.ζ_lt_R hR x) (S.toV s).hol (S.toV t).hol
  map_smul' a s := by
    rw [map_smul, HolLine.HolSpace.val_smul]
    exact ((D.Q (D.κ x)).sq S.L_pos hδ).jet_smul p (D.ζ_lt_R hR x) a (S.toV s).hol

/-- The vector that represents the jet of order `j` at `x`. -/
def u (D : JetData S R δ) (hR : 1 ≤ R) (j : ℕ) (x : S.X) : S.U :=
  (InnerProductSpace.toDual ℂ S.U).symm (LinearMap.toContinuousLinearMap (D.lu hR j x))

/-- The vector that represents the jet of order `p` at `x`. -/
def v (D : JetData S R δ) (hR : 1 ≤ R) (hδ : δ ≤ 1 / 2) (p : ℕ) (x : S.X) : S.V :=
  (InnerProductSpace.toDual ℂ S.V).symm (LinearMap.toContinuousLinearMap (D.lv hR hδ p x))

theorem inner_u (D : JetData S R δ) (hR : 1 ≤ R) (j : ℕ) (x : S.X) (s : S.U) :
    ⟪D.u hR j x, s⟫_ℂ = (D.Q (D.κ x)).jet j (D.ζ x) (S.toU s).val :=
  InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := s)
    (y := LinearMap.toContinuousLinearMap (D.lu hR j x))

theorem inner_v (D : JetData S R δ) (hR : 1 ≤ R) (hδ : δ ≤ 1 / 2) (p : ℕ) (x : S.X) (s : S.V) :
    ⟪D.v hR hδ p x, s⟫_ℂ = ((D.Q (D.κ x)).sq S.L_pos hδ).jet p (D.ζ x) (S.toV s).val :=
  InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := s)
    (y := LinearMap.toContinuousLinearMap (D.lv hR hδ p x))

/-! ### The properties of the jet system -/

theorem isFiniteMeasure_area (S : SurfaceModel A) (r : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal r • S.area) := by
  have : IsFiniteMeasure S.area := S.h.finite_area S.isArea
  exact S.area.smul_finite ENNReal.ofReal_ne_top

theorem u_meas (D : JetData S R δ) (hR : 1 ≤ R) (j : ℕ) : StronglyMeasurable (D.u hR j) :=
  JetAux.stronglyMeasurable_of_inner fun s => by
    simp only [D.inner_u hR]
    exact JetAux.measurable_jet D.κ_meas D.ζ_meas (D.ζ_lt_R hR) D.Q j (S.toU s).hol

theorem v_meas (D : JetData S R δ) (hR : 1 ≤ R) (hδ : δ ≤ 1 / 2) (p : ℕ) :
    StronglyMeasurable (D.v hR hδ p) :=
  JetAux.stronglyMeasurable_of_inner fun s => by
    simp only [D.inner_v hR hδ]
    exact JetAux.measurable_jet D.κ_meas D.ζ_meas (D.ζ_lt_R hR)
      (fun k => (D.Q k).sq S.L_pos hδ) p (S.toV s).hol

/-- The jets are bounded if the frames are larger than the unit discs in which they are used. -/
theorem u_bdd (D : JetData S R δ) (hR : 1 < R) (j : ℕ) : ∃ C, ∀ x, ‖D.u hR.le j x‖ ≤ C :=
  JetAux.bdd_of_inner fun s => by
    obtain ⟨C, hC⟩ := JetAux.bdd_jet hR D.Q j (S.toU s).hol
    exact ⟨C, fun x => by rw [D.inner_u hR.le]; exact hC _ _ (D.ζ_lt x)⟩

theorem v_bdd (D : JetData S R δ) (hR : 1 < R) (hδ : δ ≤ 1 / 2) (p : ℕ) :
    ∃ C, ∀ x, ‖D.v hR.le hδ p x‖ ≤ C :=
  JetAux.bdd_of_inner fun s => by
    obtain ⟨C, hC⟩ := JetAux.bdd_jet hR (fun k => (D.Q k).sq S.L_pos hδ) p (S.toV s).hol
    exact ⟨C, fun x => by rw [D.inner_v hR.le hδ]; exact hC _ _ (D.ζ_lt x)⟩

/-- The product of the jets of order zero is the Hermitian product at the point. -/
theorem inner_u_mul (D : JetData S R δ) (hR : 1 ≤ R) (s t : S.U) (x : S.X) :
    ⟪s, D.u hR 0 x⟫_ℂ * ⟪D.u hR 0 x, t⟫_ℂ = S.w.ip (S.toU s).val (S.toU t).val x := by
  rw [← inner_conj_symm s, D.inner_u hR, D.inner_u hR,
    (D.Q (D.κ x)).jet_zero_ip (D.ζ_lt_R hR x) (S.toU s).hol.1 (S.toU t).hol.1, D.pt_eq x]

theorem inner_v_mul (D : JetData S R δ) (hR : 1 ≤ R) (hδ : δ ≤ 1 / 2) (s t : S.V) (x : S.X) :
    ⟪s, D.v hR hδ 0 x⟫_ℂ * ⟪D.v hR hδ 0 x, t⟫_ℂ =
      (S.w.sqK (S.h.scale (S.L ^ 2) S.L_pos)).ip (S.toV s).val (S.toV t).val x := by
  have h1 : ((D.Q (D.κ x)).sq S.L_pos hδ).pt (D.ζ x) = x := D.pt_eq x
  rw [← inner_conj_symm s, D.inner_v hR hδ, D.inner_v hR hδ,
    ((D.Q (D.κ x)).sq S.L_pos hδ).jet_zero_ip (D.ζ_lt_R hR x) (S.toV s).hol.1 (S.toV t).hol.1, h1]

theorem resU (D : JetData S R δ) (hR : 1 ≤ R) (s t : S.U) :
    ∫ x, ⟪s, D.u hR 0 x⟫_ℂ * ⟪D.u hR 0 x, t⟫_ℂ
      ∂(ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area) = ⟪s, t⟫_ℂ := by
  simp only [D.inner_u_mul hR]
  exact (S.innerU s t).symm

theorem resV (D : JetData S R δ) (hR : 1 ≤ R) (hδ : δ ≤ 1 / 2) (s t : S.V) :
    2 * ∫ x, ⟪s, D.v hR hδ 0 x⟫_ℂ * ⟪D.v hR hδ 0 x, t⟫_ℂ
      ∂(ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area) = ⟪s, t⟫_ℂ := by
  have h0 : 0 ≤ S.L ^ 2 / (2 * Real.pi) := div_nonneg S.L_pos.le (by positivity)
  have h1 : 2 * S.L ^ 2 / (2 * Real.pi) = 2 * (S.L ^ 2 / (2 * Real.pi)) := by ring
  simp only [D.inner_v_mul hR hδ]
  rw [S.innerV s t, integral_smul_measure, integral_smul_measure, h1, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (mul_nonneg zero_le_two h0), mul_smul, two_smul, two_mul]

/-- The pair annihilators on the jets are given by the planar formula. -/
theorem pairAnn_v (D : JetData S R δ) (hR : 1 ≤ R) (hδ : δ ≤ 1 / 2) (p : ℕ) (x : S.X) :
    LaughlinGap.pairAnn S.car S.T (D.v hR hδ p x) = ∑ i ∈ Finset.range (p + 2),
      if i < p + 1 - i then ((LaughlinGap.pairCoeff p i (p + 1 - i) : ℝ) : ℂ) •
        (S.car.a (D.u hR (p + 1 - i) x) * S.car.a (D.u hR i x)) else 0 := by
  refine LaughlinGap.pairAnn_jet S.car S.T (fun j => D.u hR j x) p _ fun s t => ?_
  rw [D.inner_v hR hδ, S.T_eq]
  refine ((D.Q (D.κ x)).jet_wronskian S.L_pos hδ (D.ζ_lt_R hR x)
    (S.toU s).hol (S.toU t).hol p).trans ?_
  simp only [D.inner_u hR]

/-- The jets of order zero are bounded, because their absolute values are the lengths of sections. -/
theorem u_bdd_zero (D : JetData S R δ) (hR : 1 ≤ R) : ∃ C, ∀ x, ‖D.u hR 0 x‖ ≤ C :=
  JetAux.bdd_of_inner fun s => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (S.w.continuous_ip (S.toU s).hol.1 (S.toU s).hol.1).continuousOn
    refine ⟨√C, fun x => Real.le_sqrt_of_sq_le ?_⟩
    have h1 := hC x (mem_univ x)
    rwa [← D.inner_u_mul hR, norm_mul, norm_inner_symm s, ← sq] at h1

theorem v_bdd_zero (D : JetData S R δ) (hR : 1 ≤ R) (hδ : δ ≤ 1 / 2) :
    ∃ C, ∀ x, ‖D.v hR hδ 0 x‖ ≤ C :=
  JetAux.bdd_of_inner fun s => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((S.w.sqK (S.h.scale (S.L ^ 2) S.L_pos)).continuous_ip
        (S.toV s).hol.1 (S.toV s).hol.1).continuousOn
    refine ⟨√C, fun x => Real.le_sqrt_of_sq_le ?_⟩
    have h1 := hC x (mem_univ x)
    rwa [← D.inner_v_mul hR hδ, norm_mul, norm_inner_symm s, ← sq] at h1

/-- The Hamiltonian of the surface as an integral over the jets of order zero. -/
theorem hamiltonian_eq (D : JetData S R δ) (hR : 1 ≤ R) (hδ : δ ≤ 1 / 2) :
    S.H = (2 : ℂ) • ∫ x, ContinuousLinearMap.adjoint
        (LaughlinGap.pairAnn S.car S.T (D.v hR hδ 0 x)) *
      LaughlinGap.pairAnn S.car S.T (D.v hR hδ 0 x)
        ∂(ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area) :=
  have := isFiniteMeasure_area S (S.L ^ 2 / (2 * Real.pi))
  LaughlinGap.hamiltonian_eq_integral S.car S.T _ (D.v hR hδ 0) (D.v_meas hR hδ 0)
    (D.v_bdd_zero hR hδ) (D.resV hR hδ)

/-- The jet system of the surface, from frames of radius `R > 1`. The measure is the normalized
physical area, and the pair annihilator of `w` is `b (T* w)` for the pair map `T`. -/
def system (D : JetData S R δ) (hR : 1 < R) (hδ : δ ≤ 1 / 2) : LaughlinGap.JetSystem where
  X := S.X
  μ := ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area
  fin := isFiniteMeasure_area S _
  U := S.U
  V := S.V
  F := S.F
  car := S.car
  u := D.u hR.le
  v := D.v hR.le hδ
  u_meas := D.u_meas hR.le
  v_meas := D.v_meas hR.le hδ
  u_bdd := D.u_bdd hR
  v_bdd := D.v_bdd hR hδ
  resU := D.resU hR.le
  resV := D.resV hR.le hδ
  B := LaughlinGap.pairAnnL S.car S.T
  B_jet := D.pairAnn_v hR.le hδ

/-- The Hamiltonian of the jet system is the Hamiltonian of the surface. -/
theorem system_H (D : JetData S R δ) (hR : 1 < R) (hδ : δ ≤ 1 / 2) :
    (D.system hR hδ).H = S.H := (D.hamiltonian_eq hR.le hδ).symm

/-- The energy of the jet system is the energy on the surface. -/
theorem system_h (D : JetData S R δ) (hR : 1 < R) (hδ : δ ≤ 1 / 2) (ψ : S.F) :
    (D.system hR hδ).h ψ = (⟪ψ, S.H ψ⟫_ℂ).re := by
  have h1 := congrArg (fun G : S.F →L[ℂ] S.F => (⟪ψ, G ψ⟫_ℂ).re) (D.system_H hR hδ)
  exact ((D.system hR hδ).h_eq ψ).trans h1

end JetData

end LaughlinSurface
