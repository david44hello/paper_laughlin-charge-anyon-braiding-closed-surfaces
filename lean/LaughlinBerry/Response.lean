-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.PinMotion
public import LaughlinSurface.Geometry
public import LaughlinBerry.Fock
public import LaughlinDefs

@[expose] public section

/-!
# The response of the ground space, from protection

If every measurement in a disc is a scalar on the ground space, the curvature is a scalar for all pairs of
directions, up to rapidly small errors. In the directions of the flux the scalar is `-(1/3) ∫ b ∧ b'`,
because the trace is constant and its mean is known.

* `Response.exists_dev`: the deviation of a compression from a scalar is linear and bounded.
* `Response.exists_cover`: physical balls of radius `c L` lie in finitely many coordinate discs.
* `Response.far_comm`: operators that are local at remote points almost commute.
* `Response.eval_norm`, `Response.eval_vec`: evaluation vectors have norm close to one and are local.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

/-- **Protection**: every measurement in a compact part of a coordinate disc is a scalar on the ground space,
up to rapidly small errors. -/
def Protected (R : RefSurface) (A : ℝ) (k : ℕ) : Prop := ∀ (χ : OpenPartialHomeomorph R.X ℂ), HolChart χ →
  χ.target = Metric.ball 0 1 → ∀ K : Set R.X, IsCompact K → K ⊆ χ.source → ∀ m : ℕ, ∃ C : ℝ,
    Eventually R A k fun M N F _ _ _ W a D => ∀ A₀ ∈ W.fieldAlg (M.region K),
      ‖M.P W a D N * A₀ * M.P W a D N - (M.tr W a D N A₀ / 3 ^ R.g) • M.P W a D N‖ ≤ C / M.L ^ m * ‖A₀‖

/-- A property of a line with its number of electrons, Fock representation, flux and divisor. -/
def SysProp (R : RefSurface) (A : ℝ) : Type 1 := ∀ (M : MagLine R A) (_ : ℕ) (F : Type) [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] (_ : FockRep M.Space F) (_ : closedForms R.X) (_ : R.X →₀ ℕ), Prop

/-- Protection for the systems with the property `p`. -/
def ProtectedOn (R : RefSurface) (A : ℝ) (k : ℕ) (p : SysProp R A) : Prop :=
  ∀ (χ : OpenPartialHomeomorph R.X ℂ), HolChart χ → χ.target = Metric.ball 0 1 → ∀ K : Set R.X,
    IsCompact K → K ⊆ χ.source → ∀ m : ℕ, ∃ C : ℝ, Eventually R A k fun M N F _ _ _ W a D =>
      p M N F W a D → ∀ A₀ ∈ W.fieldAlg (M.region K),
        ‖M.P W a D N * A₀ * M.P W a D N - (M.tr W a D N A₀ / 3 ^ R.g) • M.P W a D N‖ ≤ C / M.L ^ m * ‖A₀‖

namespace Response

/-- Protection for all systems. -/
theorem protectedOn_true {R : RefSurface} {A : ℝ} {k : ℕ} (h : Protected R A k) :
    ProtectedOn R A k (fun _ _ _ _ _ _ _ _ _ => True) := by
  intro χ hχ hχt K hK hKχ m
  obtain ⟨C, L₀, H⟩ := h χ hχ hχt K hK hKχ m
  exact ⟨C, L₀, fun M hM N hN F _ _ _ W a D hD _ => H M hM N hN F W a D hD⟩

/-! ### The deviation of a compression from a scalar -/

section Dev

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] {M : LineData X}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F}
  {a : closedForms X} {D : X →₀ ℕ} {N : ℕ}

/-- **The deviation from a scalar** `P T P - (tr T / r) P` is a linear and bounded function of `T`, and
depends only on the compression of `T`. -/
theorem exists_dev {g : ℕ} (hG : Module.finrank ℂ (M.ground W a D N) = 3 ^ g) :
    ∃ δ : (F →L[ℂ] F) →ₗ[ℂ] (F →L[ℂ] F),
      (∀ T, δ T = M.P W a D N * T * M.P W a D N - (M.tr W a D N T / 3 ^ g) • M.P W a D N) ∧
      (∀ T, ‖δ T‖ ≤ 2 * ‖T‖) ∧ ∀ T, δ (M.P W a D N * T * M.P W a D N) = δ T := by
  have hr : 0 < 3 ^ g := by positivity
  obtain ⟨ψ, ho, hm⟩ := FluxCurv.exists_isFrame hr hG
  obtain ⟨hfr, ht⟩ := FluxCurv.frame_of_mem hr hG ho hm
  have hPP : M.P W a D N * M.P W a D N = M.P W a D N := (FluxCurv.P_proj M W a D N).isIdempotentElem
  have hP1 : ‖M.P W a D N‖ ≤ 1 := (FluxCurv.P_proj M W a D N).norm_le
  refine ⟨
    { toFun := fun T => M.P W a D N * T * M.P W a D N - (M.tr W a D N T / 3 ^ g) • M.P W a D N
      map_add' := fun S T => ?_
      map_smul' := fun z T => ?_ }, fun T => rfl, fun T => ?_, fun T => ?_⟩
  · have h1 : M.tr W a D N (S + T) = M.tr W a D N S + M.tr W a D N T := by
      simp only [ht, _root_.add_apply, inner_add_right, Finset.sum_add_distrib]
    rw [h1, mul_add, add_mul, add_div, add_smul]
    abel
  · have h1 : M.tr W a D N (z • T) = z * M.tr W a D N T := by
      simp only [ht, _root_.smul_apply, inner_smul_right, Finset.mul_sum]
    rw [h1, mul_smul_comm, smul_mul_assoc, mul_div_assoc, mul_smul, smul_sub, RingHom.id_apply]
  · change ‖M.P W a D N * T * M.P W a D N - (M.tr W a D N T / 3 ^ g) • M.P W a D N‖ ≤ 2 * ‖T‖
    have h1 : ‖M.P W a D N * T * M.P W a D N‖ ≤ ‖T‖ := by
      calc _ ≤ ‖M.P W a D N * T‖ * ‖M.P W a D N‖ := norm_mul_le _ _
        _ ≤ ‖M.P W a D N * T‖ := mul_le_of_le_one_right (norm_nonneg _) hP1
        _ ≤ ‖M.P W a D N‖ * ‖T‖ := norm_mul_le _ _
        _ ≤ ‖T‖ := mul_le_of_le_one_left (norm_nonneg _) hP1
    have h2 : ‖M.tr W a D N T‖ ≤ 3 ^ g * ‖T‖ := by
      rw [ht]
      refine (norm_sum_le_of_le (n := fun _ => ‖T‖) _ fun i _ => ?_).trans_eq ?_
      · refine (norm_inner_le_norm _ _).trans ?_
        rw [ho.norm_eq_one, one_mul]
        refine (T.le_opNorm _).trans ?_
        rw [ho.norm_eq_one, mul_one]
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rfl
    have h3 : ‖(M.tr W a D N T / 3 ^ g) • M.P W a D N‖ ≤ ‖T‖ := by
      rw [norm_smul, norm_div, norm_pow, Complex.norm_ofNat]
      refine (mul_le_of_le_one_right (by positivity) hP1).trans ?_
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact h2
    exact (norm_sub_le_of_le h1 h3).trans_eq (by ring)
  · change M.P W a D N * (M.P W a D N * T * M.P W a D N) * M.P W a D N -
      (M.tr W a D N (M.P W a D N * T * M.P W a D N) / 3 ^ g) • M.P W a D N =
      M.P W a D N * T * M.P W a D N - (M.tr W a D N T / 3 ^ g) • M.P W a D N
    rw [(FluxCurv.tr_compress hfr ht T 0).1, ← ht]
    congr 1
    rw [mul_assoc, mul_assoc, mul_assoc, hPP, ← mul_assoc, ← mul_assoc, hPP, mul_assoc]

end Dev

/-! ### A finite cover by coordinate discs -/

/-- Every point is the centre of a holomorphic chart onto the unit disc. -/
theorem exists_disc {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (p : X) :
    ∃ χ : OpenPartialHomeomorph X ℂ, HolChart χ ∧ χ.target = Metric.ball 0 1 ∧ p ∈ χ.source ∧
      χ p = 0 := by
  set c := chartAt ℂ p with hc
  have hp : p ∈ c.source := mem_chart_source ℂ p
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 c.open_target (c p) (c.map_source hp)
  set e := c.transHomeomorph (affineHomeo (c p) r hr) with he
  have hol : HolChart e := by
    refine (holChart_chartAt p).transHomeomorph _ ?_ ?_
    · exact contDiff_const.mul (contDiff_id.sub contDiff_const)
    · exact (contDiff_const.mul contDiff_id).add contDiff_const
  have happ (x : X) : e x = (r : ℂ)⁻¹ * (c x - c p) := rfl
  have htar (z : ℂ) : z ∈ e.target ↔ (r : ℂ) * z + c p ∈ c.target := Iff.rfl
  have hsub : Metric.ball (0 : ℂ) 1 ⊆ e.target := fun z hz => by
    rw [htar]
    refine hrt ?_
    rw [mem_ball_iff_norm, add_sub_cancel_right, norm_mul, norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hz)
  have hU : IsOpen (e.source ∩ e ⁻¹' Metric.ball (0 : ℂ) 1) := e.isOpen_inter_preimage Metric.isOpen_ball
  have hp0 : e p = 0 := by rw [happ, sub_self, mul_zero]
  have hpe : p ∈ e.source := hp
  refine ⟨e.restr (e.source ∩ e ⁻¹' Metric.ball (0 : ℂ) 1), PointLine.holChart_restr hol hU, ?_, ?_, hp0⟩
  · rw [OpenPartialHomeomorph.restr_target, hU.interior_eq]
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := h2.2
      rwa [mem_preimage, e.right_inv h1] at h3
    · intro hz
      refine ⟨hsub hz, e.map_target (hsub hz), ?_⟩
      rw [mem_preimage, e.right_inv (hsub hz)]
      exact hz
  · rw [OpenPartialHomeomorph.restr_source, hU.interior_eq]
    exact ⟨hpe, hpe, by rw [mem_preimage, hp0]; exact Metric.mem_ball_self one_pos⟩

theorem exists_pos_le {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i, 0 < f i) :
    ∃ c, 0 < c ∧ ∀ i ∈ s, c ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s _ ih =>
    obtain ⟨c, hc, H⟩ := ih
    refine ⟨min c (f i), lt_min hc (h i), fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (H j hj)

/-- **Finitely many discs**: every physical ball of radius `c L` lies in a fixed compact part of one of
finitely many coordinate discs. -/
theorem exists_cover (R : RefSurface) (A : ℝ) : ∃ (J : Finset R.X)
    (χ : R.X → OpenPartialHomeomorph R.X ℂ) (K : R.X → Set R.X) (c : ℝ), 0 < c ∧
      (∀ p, HolChart (χ p) ∧ (χ p).target = Metric.ball 0 1 ∧ IsCompact (K p) ∧ K p ⊆ (χ p).source) ∧
      ∀ (M : MagLine R A) (x : R.X), ∃ p ∈ J, ∀ y, M.dist.r x y ≤ c * M.L → y ∈ K p := by
  choose χ hχ hχt hχs hχ0 using exists_disc (X := R.X)
  have hin : ∀ p, ∀ r < (1 : ℝ), Metric.closedBall (0 : ℂ) r ⊆ (χ p).target := fun p r hr => by
    rw [hχt]; exact Metric.closedBall_subset_ball hr
  have hcpt : ∀ p, ∀ r < (1 : ℝ), IsCompact ((χ p).symm '' Metric.closedBall 0 r) := fun p r hr =>
    (isCompact_closedBall _ _).image_of_continuousOn ((χ p).continuousOn_symm.mono (hin p r hr))
  have hc : ∀ p, ∃ c : ℝ, 0 < c ∧ ∀ (M : MagLine R A), ∀ x ∈ (χ p).symm '' Metric.closedBall 0 (1 / 4),
      ∀ y, M.dist.r x y ≤ c * M.L → y ∈ (χ p).source ∩ χ p ⁻¹' Metric.ball 0 (1 / 2) := fun p =>
    MagLine.ball_subset R A _ _ (hcpt p _ (by norm_num))
      ((χ p).isOpen_inter_preimage Metric.isOpen_ball) (by
        rintro _ ⟨z, hz, rfl⟩
        have hz' := hin p _ (by norm_num) hz
        refine ⟨(χ p).map_target hz', ?_⟩
        rw [mem_preimage, (χ p).right_inv hz']
        exact Metric.closedBall_subset_ball (by norm_num) hz)
  choose c hc0 hcH using hc
  obtain ⟨J, hJ⟩ := CompactSpace.elim_nhds_subcover
    (fun p => (χ p).source ∩ χ p ⁻¹' Metric.ball 0 (1 / 4)) fun p =>
      ((χ p).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
        ⟨hχs p, by rw [mem_preimage, hχ0]; exact Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨c₀, hc₀, hle⟩ := exists_pos_le J c hc0
  refine ⟨J, χ, fun p => (χ p).symm '' Metric.closedBall 0 (1 / 2), c₀, hc₀, fun p =>
    ⟨hχ p, hχt p, hcpt p _ (by norm_num), ?_⟩, fun M x => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (χ p).map_target (hin p _ (by norm_num) hz)
  · have hx : x ∈ ⋃ p ∈ J, (χ p).source ∩ χ p ⁻¹' Metric.ball 0 (1 / 4) := by
      rw [hJ]; exact mem_univ x
    rw [mem_iUnion₂] at hx
    obtain ⟨p, hp, hxs, hxb⟩ := hx
    refine ⟨p, hp, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := hcH p M x ⟨χ p x, Metric.ball_subset_closedBall hxb, (χ p).left_inv hxs⟩ y
      (hy.trans (mul_le_mul_of_nonneg_right (hle p hp) M.L_pos.le))
    exact ⟨χ p y, Metric.ball_subset_closedBall h2, (χ p).left_inv h1⟩

/-! ### Local operators are measurements in a disc, up to rapidly small errors -/

/-- The measurements of a larger space. -/
theorem fieldAlg_mono {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep E F) {K K' : Submodule ℂ E} (h : K ≤ K') :
    W.fieldAlg K ⊆ W.fieldAlg K' := by
  refine Set.centralizer_subset (Set.centralizer_subset ?_)
  rintro _ ⟨f, hf, hB⟩
  exact ⟨f, h hf, hB⟩

/-- The algebra of a ball of cells consists of measurements in every set that contains the cells. -/
theorem mem_fieldAlg {R : RefSurface} {A κ : ℝ} {M : MagLine R A} {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F} (Λ : SurfNet M W κ) (x : Λ.Λ)
    {n : ℕ} {K : Set R.X} (hK : ∀ y, M.dist.r (Λ.pt x) y ≤ n + 1 → y ∈ K) {T : F →L[ℂ] F}
    (hT : T ∈ Λ.A (Λ.ball x n)) : T ∈ W.fieldAlg (M.region K) := by
  have h1 : T ∈ (Λ.A (Λ.ball x n) : Set (F →L[ℂ] F)) := hT
  rw [Λ.A_eq] at h1
  refine fieldAlg_mono W ?_ h1.2
  rintro _ ⟨f, rfl⟩
  change ∀ᵐ y ∂M.ν, y ∉ K → (Λ.Q (Λ.ball x n) f : M.Space) y = 0
  filter_upwards [Λ.Q_eq (Λ.ball x n) f] with y hy hyK
  rw [hy, indicator_of_notMem]
  intro hmem
  have h2 : Λ.d x (Λ.cell y) ≤ n := hmem
  rw [Λ.d_eq] at h2
  refine hyK (hK y ?_)
  linarith [M.dist.tri (Λ.pt x) (Λ.pt (Λ.cell y)) y, Λ.near y]

/-- **Local operators are scalars**, for the systems with the property `p`. -/
theorem local_dev (R : RefSurface) (A κ : ℝ) (k : ℕ) (p : SysProp R A) (h : ProtectedOn R A k p)
    (hr : RankStatement R A k) (C : ℕ → ℝ) (m : ℕ) :
    ∃ C₁ L₀ : ℝ, 0 ≤ C₁ ∧ 1 ≤ L₀ ∧ ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (Λ : SurfNet M W κ) (a : closedForms R.X) (D : R.X →₀ ℕ), D.degree = k →
        p M N F W a D → ∀ (x : Λ.Λ) (T : F →L[ℂ] F) (s : ℝ), 0 ≤ s → Λ.Local C x s T →
          ‖M.P W a D N * T * M.P W a D N - (M.tr W a D N T / 3 ^ R.g) • M.P W a D N‖ ≤ C₁ * s / M.L ^ m := by
  obtain ⟨J, χ, K, c, hc, hχ, Hc⟩ := exists_cover R A
  choose Cp Lp Hp using fun q => h (χ q) (hχ q).1 (hχ q).2.1 (K q) (hχ q).2.2.1 (hχ q).2.2.2 m
  obtain ⟨Lr, Hr⟩ := hr
  set Cs : ℝ := ∑ q ∈ J, |Cp q| with hCs
  set Ls : ℝ := ∑ q ∈ J, |Lp q| with hLs
  have hCle : ∀ q ∈ J, |Cp q| ≤ Cs := fun q hq =>
    Finset.single_le_sum (f := fun q => |Cp q|) (fun _ _ => abs_nonneg _) hq
  have hLle : ∀ q ∈ J, Lp q ≤ Ls := fun q hq => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun q => |Lp q|) (fun _ _ => abs_nonneg _) hq)
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA0 := Net.approxConst_nonneg C
  refine ⟨Cs * (2 * Net.approxConst C 0) + 2 * (Net.approxConst C m * (2 / c) ^ m),
    max 1 (max Ls (max Lr (2 / c))), by have := hA0 0; have := hA0 m; positivity, le_max_left _ _, ?_⟩
  intro M hM N hN F _ _ _ W Λ a D hD hp x T s hs hT
  have hM1 := (le_max_right _ _).trans hM
  have hM2 := (le_max_right _ _).trans hM1
  have hLs : Ls ≤ M.L := (le_max_left _ _).trans hM1
  have hLr : Lr ≤ M.L := (le_max_left _ _).trans hM2
  have hLc : 2 / c ≤ M.L := (le_max_right _ _).trans hM2
  have hL := M.L_pos
  have hcL : 2 ≤ c * M.L := by rwa [div_le_iff₀ hc, mul_comm] at hLc
  obtain ⟨δ, hδ, hδn, -⟩ := exists_dev (Hr M hLr N hN F W a D hD)
  rw [← hδ]
  obtain ⟨S, hS, hTS⟩ := hT.exists_approx hs
  set n := ⌊c * M.L - 1⌋₊ with hn
  have hn1 : (n : ℝ) ≤ c * M.L - 1 := Nat.floor_le (by linarith)
  have hn2 : c * M.L - 1 < n + 1 := Nat.lt_floor_add_one _
  obtain ⟨q, hq, Hq⟩ := Hc M (Λ.pt x)
  have h1 : S n ∈ W.fieldAlg (M.region (K q)) :=
    mem_fieldAlg Λ x (fun y hy => Hq y (hy.trans (by linarith))) (hS n)
  have h2 := Hp q M ((hLle q hq).trans hLs) N hN F W a D hD hp (S n) h1
  rw [← hδ] at h2
  have h3 : ‖S n‖ ≤ 2 * Net.approxConst C 0 * s := by
    have h4 := hTS n 0
    rw [pow_zero, div_one] at h4
    have h5 := hT.norm_le' hs
    have h6 := norm_sub_le T (T - S n)
    rw [sub_sub_cancel] at h6
    linarith
  have h4 : ‖δ (S n)‖ ≤ Cs * (2 * Net.approxConst C 0 * s) / M.L ^ m := by
    refine h2.trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul ((le_abs_self _).trans (hCle q hq)) h3 (norm_nonneg _) hCs0
  have h5 : ‖δ (T - S n)‖ ≤ 2 * (Net.approxConst C m * s * ((2 / c) ^ m / M.L ^ m)) := by
    refine (hδn _).trans (mul_le_mul_of_nonneg_left ((hTS n m).trans ?_) zero_le_two)
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hA0 m) hs)
    refine Net.one_div_pow_le (by positivity) hL ?_ m
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith
  have h6 : δ T = δ (S n) + δ (T - S n) := by rw [← map_add]; congr 1; abel
  rw [h6]
  refine (norm_add_le_of_le h4 h5).trans_eq ?_
  field_simp

/-- **The curvature of two fluxes**, for the systems with the property `p`. -/
theorem flux_dev (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (p : SysProp R A) (h : ProtectedOn R A k p) (b b' : closedForms R.X) (m : ℕ) : ∃ C : ℝ,
    Eventually R A k fun M N F _ _ _ W a D => p M N F W a D →
      ‖M.chernAt W N a D b b' + ((1 / 3 * pairing R.h R.area b b' : ℝ) : ℂ) • M.P W a D N‖ ≤
        C / M.L ^ m := by
  obtain ⟨κ, L₁, C, E, hκ, hL₁, Hgen⟩ := FluxCurv.exists_gen F2 R A k (ι := Bool) (fun i => if i then b else b')
  obtain ⟨C₂, -, Hd⟩ := FluxCurv.dens_local κ C
  have hr := rankStatement KZ R A k
  obtain ⟨C₁, L₂, hC₁, -, Hs⟩ := local_dev R A κ k p h hr C₂ m
  obtain ⟨Lr, Hr⟩ := hr
  obtain ⟨Ct, L₃, Ht⟩ := trace_value F2 KZ R A k b b' m
  refine ⟨κ * C₁ + Ct, max (max L₁ L₂) (max Lr L₃), ?_⟩
  intro M hM Nel hN F _ _ _ W a D hD hp
  have hM1 : L₁ ≤ M.L := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have hM2 : L₂ ≤ M.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have hM3 : Lr ≤ M.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM4 : L₃ ≤ M.L := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hL := M.L_pos
  obtain ⟨N, HN⟩ := Hgen M hM1 F W
  obtain ⟨G⟩ := HN D Nel hD
  have hb : FluxCurv.form (fun i : Bool => if i then b else b') (Pi.single true 1) = b := by
    rw [FluxCurv.form_single]; rfl
  have hb' : FluxCurv.form (fun i : Bool => if i then b else b') (Pi.single false 1) = b' := by
    rw [FluxCurv.form_single]; rfl
  have h1 := FluxCurv.chern_eq G a (Pi.single true 1) (Pi.single false 1)
  rw [hb, hb'] at h1
  obtain ⟨δ, hδ, -, hδP⟩ := exists_dev (Hr M hM3 Nel hN F W a D hD)
  have hPP : M.P W a D Nel * M.P W a D Nel = M.P W a D Nel :=
    (FluxCurv.P_proj M.toLineData W a D Nel).isIdempotentElem
  -- the deviation of the curvature
  have h2 : ‖δ (M.chernAt W Nel a D b b')‖ ≤ κ * C₁ / M.L ^ m := by
    rw [h1, map_smul, hδP, map_sum, norm_smul]
    have h3 : ∀ x, ‖δ (FluxCurv.dens G a x (Pi.single true 1) (Pi.single false 1))‖ ≤
        C₁ * (1 / M.L ^ 2) / M.L ^ m := fun x => by
      rw [hδ]
      exact Hs M hM2 Nel hN F W N a D hD hp x _ _ (by positivity)
        (Hd R A F M W N Bool _ D Nel E G a x _ _ (FluxCurv.single_le _) (FluxCurv.single_le _))
    have h4 := FluxCurv.norm_cells_le N h3 (by positivity)
    calc _ ≤ 1 * (κ * M.L ^ 2 * (C₁ * (1 / M.L ^ 2) / M.L ^ m)) :=
          mul_le_mul FluxCurv.norm_factor h4 (norm_nonneg _) zero_le_one
      _ = _ := by field_simp
  have h3 : M.P W a D Nel * M.chernAt W Nel a D b b' * M.P W a D Nel = M.chernAt W Nel a D b b' := by
    rw [h1, mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [mul_assoc, mul_assoc, mul_assoc, hPP, ← mul_assoc, ← mul_assoc, hPP, mul_assoc]
  have h4 := Ht M hM4 Nel hN F W a D hD
  set z := M.tr W a D Nel (M.chernAt W Nel a D b b') with hz
  set θ : ℂ := ((1 / 3 * pairing R.h R.area b b' : ℝ) : ℂ) with hθ
  have h5 : M.chernAt W Nel a D b b' + θ • M.P W a D Nel =
      δ (M.chernAt W Nel a D b b') + ((z + 3 ^ R.g * θ) / 3 ^ R.g) • M.P W a D Nel := by
    have h6 : (z + 3 ^ R.g * θ) / 3 ^ R.g = z / 3 ^ R.g + θ := by field_simp
    rw [hδ, h3, h6, add_smul]
    abel
  have h6 : ‖((z + 3 ^ R.g * θ) / 3 ^ R.g) • M.P W a D Nel‖ ≤ Ct / M.L ^ m := by
    rw [norm_smul, norm_div, norm_pow, Complex.norm_ofNat]
    refine (mul_le_of_le_one_right (by positivity) (FluxCurv.norm_P_le a)).trans ?_
    refine (div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans h4
  rw [h5]
  exact (norm_add_le_of_le h2 h6).trans_eq (by ring)

/-! ### Commutators of remote operators -/

/-- Operators that are local at two points of distance at least `c L` almost commute. -/
theorem far_comm {R : RefSurface} {A κ : ℝ} {M : MagLine R A} {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F} (Λ : SurfNet M W κ) {C C' : ℕ → ℝ}
    {x y : R.X} {b b' c : ℝ} {S T : F →L[ℂ] F} (hb : 0 ≤ b) (hb' : 0 ≤ b') (hc : 0 < c)
    (hcL : 2 ≤ c * M.L) (hxy : c * M.L ≤ M.dist.r x y) (hS : Λ.Local C (Λ.cell x) b S)
    (hT : Λ.Local C' (Λ.cell y) b' T) (q : ℕ) :
    ‖S * T - T * S‖ ≤ Net.commConst C C' q * (2 / c) ^ q * (b * b') / M.L ^ q := by
  have hL := M.L_pos
  have h1 : c * M.L - 2 ≤ Λ.d (Λ.cell x) (Λ.cell y) := by
    rw [Λ.d_eq]
    have e1 := M.dist.tri x (Λ.pt (Λ.cell x)) y
    have e2 := M.dist.tri (Λ.pt (Λ.cell x)) (Λ.pt (Λ.cell y)) y
    have e3 := Λ.near x
    have e4 := Λ.near y
    rw [M.dist.symm] at e3
    linarith
  have hd := Λ.d_nonneg (Λ.cell x) (Λ.cell y)
  refine (Net.Local.norm_comm_le hb hb' hS hT q).trans ?_
  have h2 : 1 / (1 + Λ.d (Λ.cell x) (Λ.cell y)) ^ q ≤ (2 / c) ^ q / M.L ^ q := by
    refine Net.one_div_pow_le (by linarith) hL ?_ q
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith
  calc _ = Net.commConst C C' q * (b * b') * (1 / (1 + Λ.d (Λ.cell x) (Λ.cell y)) ^ q) := by ring
    _ ≤ Net.commConst C C' q * (b * b') * ((2 / c) ^ q / M.L ^ q) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (Net.commConst_nonneg _ _ _) (mul_nonneg hb hb'))
    _ = _ := by ring

/-! ### The derivatives of the ground projections in the flux and in the pins -/

section Plot

variable {R : RefSurface} {A : ℝ} {M : MagLine R A} {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F} {Nel n k : ℕ} {a : closedForms R.X}
  {b : Fin n → closedForms R.X} {χ : Fin k → OpenPartialHomeomorph R.X ℂ} {ζ : Fin k → ℂ}

theorem plot_zero : M.plot W Nel a b χ 0 (0, ζ) = M.P W a (divisor fun j => (χ j).symm (ζ j)) Nel := by
  simp [LineData.plot]

/-- The derivative in the flux. -/
theorem fderiv_flux {κ : ℝ} {Λ : SurfNet M W κ} {C : ℕ → ℝ} {E : (ℕ → ℝ) → ℕ → ℝ}
    (G : FluxCurv.Gen Λ b (divisor fun j => (χ j).symm (ζ j)) Nel C E)
    (hΦ : DifferentiableAt ℝ (M.plot W Nel a b χ 0) (0, ζ)) (t : Fin n → ℝ) :
    fderiv ℝ (M.plot W Nel a b χ 0) (0, ζ) (t, 0) =
      I • ((∑ x, G.K a x t) * M.P W a (divisor fun j => (χ j).symm (ζ j)) Nel -
        M.P W a (divisor fun j => (χ j).symm (ζ j)) Nel * ∑ x, G.K a x t) := by
  have h0 : HasDerivAt (fun s : ℝ => s • t) t 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const t
  have h1 : HasDerivAt (fun s : ℝ => ((s • t, ζ) : (Fin n → ℝ) × (Fin k → ℂ))) (t, 0) 0 :=
    h0.prodMk (hasDerivAt_const _ _)
  have h2 := hΦ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have h3 : (M.plot W Nel a b χ 0 ∘ fun s : ℝ => ((s • t, ζ) : (Fin n → ℝ) × (Fin k → ℂ))) =
      fun s : ℝ => M.P W (a + s • FluxCurv.form b t) (divisor fun j => (χ j).symm (ζ j)) Nel := by
    funext s
    simp [LineData.plot, FluxCurv.form, Finset.smul_sum, smul_smul]
  rw [h3] at h2
  exact h2.unique (G.flow a t)

/-- The other pins. -/
def others (χ : Fin k → OpenPartialHomeomorph R.X ℂ) (ζ : Fin k → ℂ) (j : Fin k) : R.X →₀ ℕ :=
  ∑ i ∈ Finset.univ.erase j, Finsupp.single ((χ i).symm (ζ i)) 1

theorem others_degree (j : Fin k) : (others χ ζ j).degree = k - 1 := by
  rw [others, map_sum]
  simp [Finsupp.degree_single, Finset.card_erase_of_mem]

theorem divisor_update (j : Fin k) (z : ℂ) :
    (divisor fun i => (χ i).symm (Function.update ζ j z i)) =
      Finsupp.single ((χ j).symm z) 1 + others χ ζ j := by
  rw [divisor, others, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem divisor_eq (j : Fin k) : (divisor fun i => (χ i).symm (ζ i)) =
    Finsupp.single ((χ j).symm (ζ j)) 1 + others χ ζ j := by
  have h := divisor_update (χ := χ) (ζ := ζ) j (ζ j)
  rwa [Function.update_eq_self] at h

/-- The derivative in one pin. -/
theorem fderiv_pin (hΦ : DifferentiableAt ℝ (M.plot W Nel a b χ 0) (0, ζ)) (j : Fin k) (ξ : ℂ) :
    fderiv ℝ (M.plot W Nel a b χ 0) (0, ζ) (0, Pi.single j ξ) =
      fderiv ℝ (fun z => M.P W a (Finsupp.single ((χ j).symm z) 1 + others χ ζ j) Nel) (ζ j) ξ := by
  have h1 : HasFDerivAt (fun z : ℂ => ((0, Function.update ζ j z) : (Fin n → ℝ) × (Fin k → ℂ)))
      ((ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin k → ℂ)).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin k => ℂ) j)) (ζ j) := by
    have h2 : (fun z : ℂ => ((0, Function.update ζ j z) : (Fin n → ℝ) × (Fin k → ℂ))) = fun z =>
        (0, ζ) + ((ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin k → ℂ)).comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin k => ℂ) j)) (z - ζ j) := by
      funext z
      refine Prod.ext (by simp) (funext fun i => ?_)
      by_cases hi : i = j
      · subst hi; simp
      · simp [hi]
    rw [h2]
    exact (((ContinuousLinearMap.hasFDerivAt _).comp (ζ j) ((hasFDerivAt_id (ζ j)).sub_const (ζ j)))).const_add _
  have h3 : HasFDerivAt (M.plot W Nel a b χ 0) (fderiv ℝ (M.plot W Nel a b χ 0) (0, ζ))
      ((fun z : ℂ => ((0, Function.update ζ j z) : (Fin n → ℝ) × (Fin k → ℂ))) (ζ j)) := by
    simp only [Function.update_eq_self]
    exact hΦ.hasFDerivAt
  have h4 := h3.comp (ζ j) h1
  have h5 : (M.plot W Nel a b χ 0 ∘ fun z : ℂ => ((0, Function.update ζ j z) : (Fin n → ℝ) × (Fin k → ℂ))) =
      fun z => M.P W a (Finsupp.single ((χ j).symm z) 1 + others χ ζ j) Nel := by
    funext z
    rw [Function.comp_apply, ← divisor_update]
    simp [LineData.plot]
  rw [h5] at h4
  rw [h4.fderiv]
  rfl

end Plot

theorem compress_compress {S : Type} [Ring S] {P : S} (h : P * P = P) (T : S) :
    P * (P * T * P) * P = P * T * P := by
  calc P * (P * T * P) * P = P * P * T * (P * P) := by noncomm_ring
    _ = _ := by rw [h]

/-- **The generators of all pins**, with common constants. -/
theorem exists_pinGens (F2 : DbarL2Estimate) (R : RefSurface) (A κ : ℝ) (k : ℕ)
    (χ : Fin k → OpenPartialHomeomorph R.X ℂ) (hχ : ∀ j, HolChart (χ j)) (K : Fin k → Set ℂ)
    (hK : ∀ j, IsCompact (K j)) (hKχ : ∀ j, K j ⊆ (χ j).target) :
    ∃ (L₀ : ℝ) (C : ℕ → ℝ), 1 ≤ L₀ ∧ ∀ M : MagLine R A, L₀ ≤ M.L →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (Λ : SurfNet M W κ) (a : closedForms R.X) (ζ : Fin k → ℂ),
        (∀ j, ζ j ∈ K j) → ∃ T : Fin k → ℂ →L[ℝ] F →L[ℂ] F, ∀ j, ∀ ξ : ℂ, ‖ξ‖ ≤ 1 →
          Λ.Local C (Λ.cell ((χ j).symm (ζ j))) M.L (T j ξ) ∧ ∀ (Nel n : ℕ) (b : Fin n → closedForms R.X),
            let P := M.P W a (divisor fun j => (χ j).symm (ζ j)) Nel
            P * T j ξ * P = 0 ∧ (DifferentiableAt ℝ (M.plot W Nel a b χ 0) (0, ζ) →
              fderiv ℝ (M.plot W Nel a b χ 0) (0, ζ) (0, Pi.single j ξ) = I • (T j ξ * P - P * T j ξ)) := by
  choose L₀ C hL₀ H using fun j => exists_pinGen F2 R A κ (k - 1) (χ j) (hχ j) (K j) (hK j) (hKχ j)
  refine ⟨1 + ∑ j, L₀ j, fun m => ∑ j, |C j m|, ?_, ?_⟩
  · have : 0 ≤ ∑ j, L₀ j := Finset.sum_nonneg fun j _ => zero_le_one.trans (hL₀ j)
    linarith
  · intro M hM F _ _ _ W Λ a ζ hζ
    have hMj : ∀ j, L₀ j ≤ M.L := fun j => by
      have := Finset.single_le_sum (f := L₀) (fun j _ => zero_le_one.trans (hL₀ j)) (Finset.mem_univ j)
      linarith
    choose T hT using fun j => H j M (hMj j) F W Λ a (others χ ζ j) (others_degree j) (ζ j) (hζ j)
    refine ⟨T, fun j ξ hξ => ?_⟩
    obtain ⟨-, h2, h3⟩ := hT j ξ hξ
    refine ⟨Generators.local_mono h2 M.L_pos.le (fun m => ?_) (fun m => ?_) le_rfl, fun Nel n b => ?_⟩
    · exact (le_abs_self _).trans
        (Finset.single_le_sum (f := fun j => |C j m|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
    · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · obtain ⟨h4, h5⟩ := h3 Nel
      intro P
      have hP : P = M.P W a (Finsupp.single ((χ j).symm (ζ j)) 1 + others χ ζ j) Nel := by
        rw [← divisor_eq]
      refine ⟨by rw [hP]; exact h4, fun hΦ => ?_⟩
      rw [fderiv_pin hΦ, hP]
      exact h5

/-- A constant that works for all pairs of disjoint sets. -/
theorem exists_sep (R : RefSurface) (A : ℝ) {k : ℕ} (K : Fin k → Set R.X) (hK : ∀ j, IsCompact (K j)) :
    ∃ c : ℝ, 0 < c ∧ ∀ j l, Disjoint (K j) (K l) → ∀ (M : MagLine R A), ∀ x ∈ K j, ∀ y ∈ K l,
      c * M.L ≤ M.dist.r x y := by
  have h : ∀ q : Fin k × Fin k, ∃ c : ℝ, 0 < c ∧ (Disjoint (K q.1) (K q.2) → ∀ (M : MagLine R A),
      ∀ x ∈ K q.1, ∀ y ∈ K q.2, c * M.L ≤ M.dist.r x y) := fun q => by
    by_cases hd : Disjoint (K q.1) (K q.2)
    · obtain ⟨c, hc, H⟩ := MagLine.dist_lower R A _ _ (hK q.1) (hK q.2) hd
      exact ⟨c, hc, fun _ => H⟩
    · exact ⟨1, one_pos, fun h => absurd h hd⟩
  choose c hc H using h
  obtain ⟨c₀, hc₀, hle⟩ := exists_pos_le Finset.univ c hc
  exact ⟨c₀, hc₀, fun j l hd M x hx y hy =>
    (mul_le_mul_of_nonneg_right (hle (j, l) (Finset.mem_univ _)) M.L_pos.le).trans (H (j, l) hd M x hx y hy)⟩

/-- **The curvature for fluxes and pins.** -/
theorem pins_dev (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k n : ℕ)
    (h : Protected R A k) (b : Fin n → closedForms R.X) (χ : Fin k → OpenPartialHomeomorph R.X ℂ)
    (hχ : ∀ j, HolChart (χ j)) (K : Fin k → Set ℂ) (hK : ∀ j, IsCompact (K j))
    (hKχ : ∀ j, K j ⊆ (χ j).target) (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (ζ : Fin k → ℂ), (∀ j, ζ j ∈ K j) →
      let D := divisor fun j => (χ j).symm (ζ j)
      let Φ := M.plot W N a b χ 0
      (∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖curvature Φ (0, ζ) u v -
        (M.tr W a D N (curvature Φ (0, ζ) u v) / 3 ^ R.g) • M.P W a D N‖ ≤ C / M.L ^ m) ∧
      (∀ j l, Disjoint ((χ j).symm '' K j) ((χ l).symm '' K l) → ∀ ξ ξ' : ℂ, ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 →
        ‖curvature Φ (0, ζ) (0, Pi.single j ξ) (0, Pi.single l ξ')‖ ≤ C / M.L ^ m) := by
  obtain ⟨κ, L₁, C, E, hκ, hL₁, Hgen⟩ := FluxCurv.exists_gen F2 R A k b
  obtain ⟨L₂, Cp, hL₂, Hpin⟩ := exists_pinGens F2 R A κ k χ hχ K hK hKχ
  obtain ⟨L₃, Hsm⟩ := plot_smooth F2 R A k
  obtain ⟨Lr, Hr⟩ := rankStatement KZ R A k
  -- the constants of the commutators
  obtain ⟨Cf, -, Hf⟩ := FluxCurv.dens_local κ C
  obtain ⟨Cm, -, Hm⟩ := FluxCurv.exists_dens κ Cp C 0
  obtain ⟨Cq, Hq⟩ := Net.Local.comm κ Cp Cp 0
  have hr := rankStatement KZ R A k
  obtain ⟨Bf, L₄, hBf, hL₄, Sf⟩ := local_dev R A κ k _ (protectedOn_true h) hr Cf (m + 2)
  obtain ⟨Bm, L₅, hBm, hL₅, Sm⟩ := local_dev R A κ k _ (protectedOn_true h) hr Cm (m + 2)
  obtain ⟨Bq, L₆, hBq, hL₆, Sq⟩ := local_dev R A κ k _ (protectedOn_true h) hr Cq (m + 2)
  obtain ⟨c, hc, Hc⟩ := exists_sep R A (fun j => (χ j).symm '' K j) fun j =>
    (hK j).image_of_continuousOn ((χ j).continuousOn_symm.mono (hKχ j))
  set Cs : ℝ := Net.commConst Cp Cp (m + 2) * (2 / c) ^ (m + 2) with hCs
  have hCs0 : 0 ≤ Cs := mul_nonneg (Net.commConst_nonneg _ _ _) (by positivity)
  refine ⟨κ * Bf + 2 * (k * Bm) + k * (k * Bq) + Cs,
    max (max (max L₁ L₂) (max L₃ Lr)) (max (max L₄ L₅) (max L₆ (2 / c))), ?_⟩
  intro M hM Nel hN F _ _ _ W a ζ hζ
  have hMa := (le_max_left _ _).trans hM
  have hMb := (le_max_right _ _).trans hM
  have hM1 : L₁ ≤ M.L := ((le_max_left _ _).trans (le_max_left _ _)).trans hMa
  have hM2 : L₂ ≤ M.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hMa
  have hM3 : L₃ ≤ M.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hMa
  have hMr : Lr ≤ M.L := ((le_max_right _ _).trans (le_max_right _ _)).trans hMa
  have hM4 : L₄ ≤ M.L := ((le_max_left _ _).trans (le_max_left _ _)).trans hMb
  have hM5 : L₅ ≤ M.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hMb
  have hM6 : L₆ ≤ M.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hMb
  have hMc : 2 / c ≤ M.L := ((le_max_right _ _).trans (le_max_right _ _)).trans hMb
  have hL := M.L_pos
  have hL1 : 1 ≤ M.L := hL₁.trans hM1
  have hcL : 2 ≤ c * M.L := by rwa [div_le_iff₀ hc, mul_comm] at hMc
  intro D Φ
  have hD : D.degree = k := by
    change (divisor fun j => (χ j).symm (ζ j)).degree = k
    rw [divisor, map_sum]
    simp [Finsupp.degree_single]
  obtain ⟨Λ, HΛ⟩ := Hgen M hM1 F W
  obtain ⟨G⟩ := HΛ D Nel hD
  obtain ⟨T, hT⟩ := Hpin M hM2 F W Λ a ζ hζ
  have hΦ : DifferentiableAt ℝ Φ (0, ζ) := by
    refine ((Hsm M hM3 F W Nel a n k b χ hχ 0 (by simp)).contDiffAt ?_).differentiableAt (by simp)
    exact (isOpen_univ.prod (isOpen_set_pi finite_univ fun j _ => (χ j).open_target)).mem_nhds
      ⟨mem_univ _, fun j _ => hKχ j (hζ j)⟩
  set P := M.P W a D Nel with hP
  have hproj : IsStarProjection P := FluxCurv.P_proj M.toLineData W a D Nel
  have hPP : P * P = P := hproj.isIdempotentElem
  have hΦ0 : Φ (0, ζ) = P := plot_zero
  -- the generators
  let 𝒦 : (Fin n → ℝ) × (Fin k → ℂ) → F →L[ℂ] F := fun u => ∑ x, G.K a x u.1 + ∑ j, T j (u.2 j)
  have hsplit : ∀ u : (Fin n → ℝ) × (Fin k → ℂ), u = (u.1, 0) + ∑ j, (0, Pi.single j (u.2 j)) := fun u => by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.univ_sum_single]
  have hu1 : ∀ {u : (Fin n → ℝ) × (Fin k → ℂ)}, ‖u‖ ≤ 1 → ∀ i, |u.1 i| ≤ 1 := fun hu i =>
    (norm_le_pi_norm _ i).trans ((norm_fst_le _).trans hu)
  have hu2 : ∀ {u : (Fin n → ℝ) × (Fin k → ℂ)}, ‖u‖ ≤ 1 → ∀ j, ‖u.2 j‖ ≤ 1 := fun hu j =>
    (norm_le_pi_norm _ j).trans ((norm_snd_le _).trans hu)
  have hd : ∀ u, ‖u‖ ≤ 1 → fderiv ℝ Φ (0, ζ) u = I • (𝒦 u * P - P * 𝒦 u) := fun u hu => by
    have h1 : fderiv ℝ Φ (0, ζ) u = fderiv ℝ Φ (0, ζ) (u.1, 0) +
        ∑ j, fderiv ℝ Φ (0, ζ) (0, Pi.single j (u.2 j)) := by
      conv_lhs => rw [hsplit u, map_add, map_sum]
    rw [h1, fderiv_flux G hΦ, Finset.sum_congr rfl fun j _ => ((hT j _ (hu2 hu j)).2 Nel n b).2 hΦ,
      ← Finset.smul_sum, ← smul_add]
    congr 1
    simp only [𝒦, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    abel
  have hc0 : ∀ u, ‖u‖ ≤ 1 → P * 𝒦 u * P = 0 := fun u hu => by
    have h1 : P * 𝒦 u * P = P * (∑ x, G.K a x u.1) * P + ∑ j, P * T j (u.2 j) * P := by
      simp only [𝒦, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    rw [h1, G.compr a, Finset.sum_eq_zero fun j _ => ((hT j _ (hu2 hu j)).2 Nel n b).1, add_zero]
  have hcurv : ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      curvature Φ (0, ζ) u v = P * (𝒦 u * 𝒦 v - 𝒦 v * 𝒦 u) * P := fun u v hu hv => by
    rw [curvature, hΦ0]
    exact curvature_eq hproj (hc0 u hu) (hc0 v hv) (hd u hu) (hd v hv)
  constructor
  · intro u v hu hv
    obtain ⟨δ, hδ, -, hδP⟩ := exists_dev (Hr M hMr Nel hN F W a D hD)
    have h1 : curvature Φ (0, ζ) u v - (M.tr W a D Nel (curvature Φ (0, ζ) u v) / 3 ^ R.g) • P =
        δ (𝒦 u * 𝒦 v - 𝒦 v * 𝒦 u) := by
      rw [hcurv u v hu hv, ← hδP, hδ]
      congr 1
      exact (compress_compress hPP _).symm
    -- the three kinds of commutators
    have e1 : ‖δ ((∑ x, G.K a x u.1) * (∑ x, G.K a x v.1) - (∑ x, G.K a x v.1) * ∑ x, G.K a x u.1)‖ ≤
        κ * Bf / M.L ^ m := by
      rw [← FluxCurv.sum_dens, map_sum]
      have h2 : ∀ x, ‖δ (FluxCurv.dens G a x u.1 v.1)‖ ≤ Bf * (1 / M.L ^ 2) / M.L ^ (m + 2) := fun x => by
        rw [hδ]
        exact Sf M hM4 Nel hN F W Λ a D hD trivial x _ _ (by positivity)
          (Hf R A F M W Λ _ b D Nel E G a x _ _ (hu1 hu) (hu1 hv))
      refine (FluxCurv.norm_cells_le Λ h2 (by positivity)).trans ?_
      have h3 : κ * M.L ^ 2 * (Bf * (1 / M.L ^ 2) / M.L ^ (m + 2)) = κ * Bf / M.L ^ (m + 2) := by
        field_simp
      rw [h3]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hL1 (by omega))
    have e2 : ∀ w w' : (Fin n → ℝ) × (Fin k → ℂ), ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 → ∀ j,
        ‖δ (T j (w.2 j) * (∑ x, G.K a x w'.1) - (∑ x, G.K a x w'.1) * T j (w.2 j))‖ ≤ Bm / M.L ^ m := by
      intro w w' hw hw' j
      have h2 : T j (w.2 j) * (∑ x, G.K a x w'.1) - (∑ x, G.K a x w'.1) * T j (w.2 j) =
          ∑ x, (T j (w.2 j) * G.K a x w'.1 - G.K a x w'.1 * T j (w.2 j)) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
      have h3 := Hm F Λ.toNet (Λ.cell ((χ j).symm (ζ j))) M.L (1 / M.L) (T j (w.2 j))
        (fun x => G.K a x w'.1) hL.le (by positivity) (hT j _ (hu2 hw j)).1
        (fun y => by rw [pow_zero, mul_one]; exact G.loc a y _ (hu1 hw'))
      rw [h2, hδ]
      refine (Sm M hM5 Nel hN F W Λ a D hD trivial _ _ _ (by positivity) h3).trans ?_
      rw [mul_one_div_cancel hL.ne', mul_one]
      exact div_le_div_of_nonneg_left hBm (by positivity) (pow_le_pow_right₀ hL1 (by omega))
    have e3 : ∀ j l, ‖δ (T j (u.2 j) * T l (v.2 l) - T l (v.2 l) * T j (u.2 j))‖ ≤ Bq / M.L ^ m := by
      intro j l
      have h3 := Hq F Λ.toNet (Λ.cell ((χ j).symm (ζ j))) (Λ.cell ((χ l).symm (ζ l))) M.L M.L
        (T j (u.2 j)) (T l (v.2 l)) hL.le hL.le (hT j _ (hu2 hu j)).1 (hT l _ (hu2 hv l)).1
      rw [pow_zero, div_one] at h3
      rw [hδ]
      refine (Sq M hM6 Nel hN F W Λ a D hD trivial _ _ _ (by positivity) h3).trans_eq ?_
      rw [pow_add]
      field_simp
    have h2 : 𝒦 u * 𝒦 v - 𝒦 v * 𝒦 u =
        ((∑ x, G.K a x u.1) * (∑ x, G.K a x v.1) - (∑ x, G.K a x v.1) * ∑ x, G.K a x u.1) +
        (∑ j, (T j (u.2 j) * (∑ x, G.K a x v.1) - (∑ x, G.K a x v.1) * T j (u.2 j)) -
          ∑ j, (T j (v.2 j) * (∑ x, G.K a x u.1) - (∑ x, G.K a x u.1) * T j (v.2 j))) +
        ∑ j, ∑ l, (T j (u.2 j) * T l (v.2 l) - T l (v.2 l) * T j (u.2 j)) := by
      have h3 : ∑ j, ∑ l, (T j (u.2 j) * T l (v.2 l) - T l (v.2 l) * T j (u.2 j)) =
          (∑ j, T j (u.2 j)) * (∑ l, T l (v.2 l)) - (∑ l, T l (v.2 l)) * ∑ j, T j (u.2 j) := by
        simp only [Finset.sum_sub_distrib]
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
        congr 1
        exact Finset.sum_comm
      have h4 : ∀ (w : (Fin n → ℝ) × (Fin k → ℂ)) (S : F →L[ℂ] F),
          ∑ j, (T j (w.2 j) * S - S * T j (w.2 j)) = (∑ j, T j (w.2 j)) * S - S * ∑ j, T j (w.2 j) :=
        fun w S => by rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      rw [h3, h4, h4]
      simp only [𝒦]
      noncomm_ring
    have e4 : ∀ w w' : (Fin n → ℝ) × (Fin k → ℂ), ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 →
        ‖δ (∑ j, (T j (w.2 j) * (∑ x, G.K a x w'.1) - (∑ x, G.K a x w'.1) * T j (w.2 j)))‖ ≤
          k * (Bm / M.L ^ m) := fun w w' hw hw' => by
      rw [map_sum]
      refine (norm_sum_le_of_le _ fun j _ => e2 w w' hw hw' j).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e5 : ‖δ (∑ j, ∑ l, (T j (u.2 j) * T l (v.2 l) - T l (v.2 l) * T j (u.2 j)))‖ ≤
        k * (k * (Bq / M.L ^ m)) := by
      rw [map_sum]
      refine (norm_sum_le_of_le (n := fun _ => k * (Bq / M.L ^ m)) _ fun j _ => ?_).trans_eq ?_
      · rw [map_sum]
        refine (norm_sum_le_of_le _ fun l _ => e3 j l).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e6 := norm_sub_le_of_le (e4 u v hu hv) (e4 v u hv hu)
    rw [← map_sub] at e6
    rw [h1, h2, map_add, map_add]
    refine (norm_add_le_of_le (norm_add_le_of_le e1 e6) e5).trans ?_
    have h3 : κ * Bf / M.L ^ m + (k * (Bm / M.L ^ m) + k * (Bm / M.L ^ m)) + k * (k * (Bq / M.L ^ m)) =
        (κ * Bf + 2 * (k * Bm) + k * (k * Bq)) / M.L ^ m := by ring
    rw [h3]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · intro j l hjl ξ ξ' hξ hξ'
    have h1 : ∀ (j : Fin k) (ξ : ℂ), ‖ξ‖ ≤ 1 →
        ‖((0, Pi.single j ξ) : (Fin n → ℝ) × (Fin k → ℂ))‖ ≤ 1 := fun j ξ hξ => by
      rw [Prod.norm_mk, norm_zero, Pi.norm_single]
      exact max_le zero_le_one hξ
    have h2 : ∀ (j : Fin k) (ξ : ℂ), 𝒦 (0, Pi.single j ξ) = T j ξ := fun j ξ => by
      simp only [𝒦, map_zero, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same]
      · intro i _ hi
        rw [Pi.single_eq_of_ne hi, map_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hcurv _ _ (h1 j ξ hξ) (h1 l ξ' hξ'), h2, h2]
    refine (FluxCurv.norm_compress_le a _).trans ?_
    have h3 := far_comm Λ hL.le hL.le hc hcL
      (Hc j l hjl M _ (mem_image_of_mem _ (hζ j)) _ (mem_image_of_mem _ (hζ l)))
      (hT j ξ hξ).1 (hT l ξ' hξ').1 (m + 2)
    refine h3.trans ?_
    have h4 : Cs * (M.L * M.L) / M.L ^ (m + 2) = Cs / M.L ^ m := by
      rw [pow_add]
      field_simp
    rw [h4]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ κ * Bf + 2 * (k * Bm) + k * (k * Bq) := by positivity
    linarith

/-! ### Evaluation vectors -/

/-- In a model the vectors that represent the values at a point have norms close to one. -/
theorem eval_norm_model (F2 : DbarL2Estimate) (A : ℝ) : ∃ L₀ δ₀ : ℝ, 1 ≤ L₀ ∧ 0 < δ₀ ∧
    ∀ S : SurfaceModel A, L₀ ≤ S.L → S.Near δ₀ → ∀ (x : S.X) (p : S.U),
      (∀ s : S.U, ‖⟪p, s⟫_ℂ‖ ^ 2 = S.w.nsq (S.toU s).val x) → 1 / 2 ≤ ‖p‖ ^ 2 ∧ ‖p‖ ^ 2 ≤ 3 / 2 := by
  obtain ⟨R₀, δ₁, L₁, δ₂, hR₀, hδ₁, hL₁, hδ₂, Hk⟩ :=
    ker_limit F2 A 0 (R₁ := 1) (ε := 1 / 2) one_pos (by norm_num)
  obtain ⟨κ, -, Hf⟩ := exists_physFrame_sup A
  have hR : 1 ≤ R₀ := hR₀
  set δ : ℝ := min δ₁ (1 / 2) with hδdef
  have hδ : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨L₂, δ₃, hL₂, hδ₃, Hf⟩ := Hf (R := R₀) (δ := δ) (by linarith) (lt_min hδ₁ (by norm_num))
  refine ⟨max L₁ L₂, min δ₂ δ₃, hL₁.trans (le_max_left _ _), lt_min hδ₂ hδ₃, fun S hL hS x p hp => ?_⟩
  have HP := Hf S.X S.h S.area S.isArea S.geom S.L S.L_pos ((le_max_right _ _).trans hL) S.E S.w
    (S.near_mono (min_le_right _ _) hS)
  obtain ⟨D⟩ := exists_jetData S hR fun o => ⟨(HP o).choose⟩
  let P := (HP x).choose
  obtain ⟨gauge, rot, hg, -, hker⟩ := Hk S ((le_max_left _ _).trans hL)
    (S.near_mono (min_le_left _ _) hS) R₀ δ hR hδ le_rfl (min_le_left _ _) D x P
  have h1 := (hker 0 0 (by simp) (by simp) 0 le_rfl).1
  have hpt : P.pt 0 = x := by
    change P.c.symm (P.c x + 0 / P.lam) = x
    rw [zero_div, add_zero, P.c.left_inv P.mem]
  have hpl : LaughlinGap.planarU 0 0 0 = 1 := by simp [LaughlinGap.planarU]
  rw [hpt, hpl, pow_zero, mul_one, mul_one, conj_mul', hg 0] at h1
  set u : S.U := D.u hR 0 x with hu
  have h2 : ∀ q : S.U, ‖⟪q, q⟫_ℂ‖ = ‖q‖ ^ 2 := fun q => by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have h3 : |‖u‖ ^ 2 - 1| ≤ 1 / 2 := by
    have h5 : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h4 : ((‖u‖ ^ 2 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) ^ 2 = ((‖u‖ ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
    rwa [h5, h4, norm_real, Real.norm_eq_abs] at h1
  -- both vectors give the same lengths
  have h5 : ∀ s : S.U, ‖⟪p, s⟫_ℂ‖ = ‖⟪u, s⟫_ℂ‖ := fun s => by
    have h6 := D.inner_u_mul hR s s x
    rw [← hu, S.w.ip_self] at h6
    have h7 : ‖⟪u, s⟫_ℂ‖ ^ 2 = S.w.nsq (S.toU s).val x := by
      have h8 := congrArg norm h6
      rw [norm_mul, norm_inner_symm s u, ← sq, norm_real,
        Real.norm_of_nonneg (S.w.nsq_nonneg _ _)] at h8
      exact h8
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ((hp s).trans h7.symm)
  have h6 : ‖p‖ = ‖u‖ := by
    have e1 : ‖p‖ ^ 2 ≤ ‖u‖ * ‖p‖ := by rw [← h2, h5]; exact norm_inner_le_norm _ _
    have e2 : ‖u‖ ^ 2 ≤ ‖p‖ * ‖u‖ := by rw [← h2, ← h5]; exact norm_inner_le_norm _ _
    have e3 := norm_nonneg p
    have e4 := norm_nonneg u
    nlinarith [sq_nonneg (‖p‖ - ‖u‖)]
  rw [h6]
  obtain ⟨h7, h8⟩ := abs_le.1 h3
  constructor <;> linarith

/-- **The norm of the evaluation vectors** is close to one, at every flux. -/
theorem eval_norm (F2 : DbarL2Estimate) (A : ℝ) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (R : RefSurface) (M : MagLine R A),
    L₀ ≤ M.L → ∀ (a : closedForms R.X) (x : R.X) (e : M.Space), M.IsEval a x e →
      1 / 2 ≤ ‖e‖ ^ 2 ∧ ‖e‖ ^ 2 ≤ 3 / 2 := by
  obtain ⟨L₀, δ₀, hL₀, hδ₀, H⟩ := eval_norm_model F2 A
  obtain ⟨γ, L₁, -, hL₁, Hlev⟩ := Transfer.exists_level F2 A 0
  refine ⟨max L₀ L₁, hL₀.trans (le_max_left _ _), fun R M hM a x e he => ?_⟩
  have hM0 : L₀ ≤ M.L := (le_max_left _ _).trans hM
  have hM1 : L₁ ≤ M.L := (le_max_right _ _).trans hM
  have : IsFiniteMeasure M.ν := SurfNet.finite_ν M
  obtain ⟨Tw⟩ := M.toLineData.exists_twist a
  obtain ⟨Lv, -⟩ := Hlev R M hM1 a Tw
  have hcurv := Tw.curv _ _ _ M.curv
  let S : SurfaceModel A := SurfaceModel.ofLine M.isArea M.geom M.L (pow_pos M.L_pos 2)
    (hL₀.trans hM0) Tw.M'.E Tw.M'.w hcurv
  have hν : Tw.M'.ν = ENNReal.ofReal (M.L ^ 2 / (2 * Real.pi)) • M.area := Tw.ν_eq.trans M.ν_eq
  have hS : S.Near δ₀ := by
    refine S.near_mono hδ₀.le ?_
    intro i z hz
    have h1 := hcurv i z hz
    rw [sub_zero, add_zero]
    exact h1
  obtain ⟨p, rfl⟩ := Transfer.iso_surj Tw Lv 0 he.1
  -- the values of the sections
  have h1 : ∀ s : Lv.U, ‖⟪p, s⟫_ℂ‖ ^ 2 = Tw.M'.w.nsq (Lv.toU s).val x := fun s => by
    obtain ⟨s₀, h2, h3, h4⟩ := Transfer.exists_rep Tw Lv s
    have h5 := he.2 _ _ h4
    rw [(Transfer.iso Tw Lv).inner_map_map] at h5
    have h6 := Tw.flat_T s₀ h2.1 x
    have h7 := Transfer.flat_mul Tw.M' (Tw.sec s₀ h2.1) (Tw.sec s₀ h2.1) x
    rw [conj_mul', Tw.M'.w.ip_self] at h7
    have h8 : ‖Tw.M'.flat (Tw.T s₀) x‖ ^ 2 = Tw.M'.w.nsq (Tw.T s₀) x := by exact_mod_cast h7
    rw [h5, ← h3, ← h8, h6, norm_mul, Tw.φ_norm, one_mul]
  let q : S.U := S.toU.symm (Lv.toU p)
  have h2 : ∀ s : Lv.U, ⟪q, S.toU.symm (Lv.toU s)⟫_ℂ = ⟪p, s⟫_ℂ := fun s => by
    refine (S.innerU _ _).trans ?_
    rw [Lv.innerU, hν]
    rfl
  have h3 : ‖q‖ ^ 2 = ‖p‖ ^ 2 := by
    have h4 := h2 p
    have h5 : ⟪q, q⟫_ℂ = ⟪p, p⟫_ℂ := h4
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h5
    exact_mod_cast h5
  have h4 := H S hM0 hS x q fun s => by
    let s' : Lv.U := Lv.toU.symm (S.toU s)
    have hs' : Lv.toU s' = S.toU s := Lv.toU.apply_symm_apply _
    have h6 : S.toU.symm (Lv.toU s') = s := (congrArg S.toU.symm hs').trans (S.toU.symm_apply_apply s)
    have h5 : ⟪q, s⟫_ℂ = ⟪p, s'⟫_ℂ := (congrArg (fun z : S.U => ⟪q, z⟫_ℂ) h6).symm.trans (h2 s')
    rw [h5, h1]
    exact congrArg (fun z : HolLine.HolSpace Tw.M'.E => Tw.M'.w.nsq z.val x) hs'
  rw [(Transfer.iso Tw Lv).norm_map, ← h3]
  exact h4

/-- **Evaluation vectors are local.** -/
theorem eval_vec (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) : ∃ (C : ℕ → ℝ) (L₀ : ℝ), 1 ≤ L₀ ∧
    ∀ M : MagLine R A, L₀ ≤ M.L → ∀ (a : closedForms R.X) (y : R.X) (e : M.Space), M.IsEval a y e →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (κ : ℝ) (N : SurfNet M W κ), N.toFockNet.Vec C (N.cell y) 1 e := by
  obtain ⟨ε, C₁, L₁, hε, hC₁, hL₁, HB⟩ := MagLine.exists_solve F2 R A
  obtain ⟨C₂, L₂, hC₂, hL₂, Hτ⟩ := MagLine.exists_testVec A
  obtain ⟨L₃, hL₃, Hψ⟩ := FluxCurv.exists_prim R A
  obtain ⟨C, HC⟩ := SurfNet.vec_of_tail hε
  set b₀ : ℝ := C₁ * Real.exp (ε * (1 + 1)) * C₂ with hb₀
  have hb₀0 : 0 ≤ b₀ := by positivity
  refine ⟨fun m => C m * b₀, max L₁ (max L₂ L₃), hL₁.trans (le_max_left _ _), ?_⟩
  intro M hM a y e he F _ _ _ W κ N
  have hM1 : L₁ ≤ M.L := (le_max_left _ _).trans hM
  have hM' := (le_max_right _ _).trans hM
  have hM2 : L₂ ≤ M.L := (le_max_left _ _).trans hM'
  have hM3 : L₃ ≤ M.L := (le_max_right _ _).trans hM'
  obtain ⟨B, S, hB, hBt, -, -⟩ := HB M hM1
  obtain ⟨τ, -, hτn, hτ0, Hj⟩ := Hτ R M hM2
  obtain ⟨ψ, hψ⟩ := Hψ M hM3 a y
  obtain ⟨V, hV⟩ := FluxCurv.exists_mul M.toLineData hψ.1
  have hj := Hj a y ψ (fun i => V (τ i y)) (B a) hψ (fun i => hV (τ i y)) (hB a).1 (hB a).2
  have hsup : ∀ᵐ x ∂M.ν, 1 < M.dist.r y x → V (τ 0 y) x = 0 := by
    filter_upwards [hV (τ 0 y), hτ0 0 y] with x h1 h2 hx
    rw [h1, h2 hx, mul_zero]
  have htail : ∀ r, 0 ≤ r → ∫ z in {z | r ≤ M.dist.r y z}, ‖B a (V (τ 0 y)) z‖ ^ 2 ∂M.ν ≤
      (b₀ * Real.exp (-(ε * r))) ^ 2 := fun r hr => by
    refine (Tame.tail hε (hBt a ε hε le_rfl).1 zero_le_one hr hsup).trans ?_
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h1 : ‖V (τ 0 y)‖ ≤ C₂ := by rw [V.norm_map]; exact hτn 0 y
    calc _ ≤ C₁ * Real.exp (ε * (1 + 1)) * Real.exp (-(ε * r)) * C₂ := by gcongr
      _ = _ := by rw [hb₀]; ring
  have hvec := HC R A κ M F W N y _ b₀ hb₀0 htail
  obtain ⟨h0, -, i₀, θ₀, θ₁, c, hy, hθ₀, -, H⟩ := hj
  obtain ⟨q, hq0, hq, hflat⟩ := Transfer.flat_eq M.toLineData hy
  set θ : ℂ := θ₀ * (√(M.w.w i₀ y) : ℂ) / q with hθ
  have hθn : ‖θ‖ = 1 := by
    have h1 : ‖q‖ = √(M.w.w i₀ y) := by rw [← hq, Real.sqrt_sq (norm_nonneg _)]
    have h2 : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq0
    rw [hθ, norm_div, norm_mul, hθ₀, one_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← h1,
      div_self h2]
  -- the two vectors of the lowest level agree up to a phase
  have hu : e = θ • B a (V (τ 0 y)) := by
    have h1 : e - θ • B a (V (τ 0 y)) ∈ M.U a :=
      Submodule.sub_mem _ he.1 (Submodule.smul_mem _ _ h0)
    obtain ⟨s, hs, -⟩ := (M.toLineData.mem_Uvan_iff a 0 _).1 h1
    have h2 := he.2 _ s hs
    have h3 := (H _ s hs).1
    have h4 : ⟪B a (V (τ 0 y)), e - θ • B a (V (τ 0 y))⟫_ℂ = θ * M.flat s y := by
      rw [h3, hflat s hs.1.1, hθ]
      field_simp
    have h5 : ⟪e - θ • B a (V (τ 0 y)), e - θ • B a (V (τ 0 y))⟫_ℂ = 0 := by
      have h6 : conj θ * θ = 1 := by rw [conj_mul', hθn]; norm_num
      conv_lhs => rw [inner_sub_left, inner_smul_left, h2, h4, ← mul_assoc, h6, one_mul, sub_self]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h5)
  rw [hu]
  refine ⟨?_, fun r m => ?_⟩
  · rw [norm_smul, hθn, one_mul, mul_one]
    exact hvec.1
  · rw [map_smul, ← smul_sub, norm_smul, hθn, one_mul, mul_one]
    exact hvec.2 r m

/-! ### Remote occupations -/

/-- The covariant derivative of a compression is the compression of a commutator with the generator. -/
theorem fderiv_compress {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {P : ℂ → F →L[ℂ] F} {ζ ξ : ℂ} {T : F →L[ℂ] F} (hP : DifferentiableAt ℝ P ζ) (hPP : P ζ * P ζ = P ζ)
    (hT : P ζ * T * P ζ = 0) (hd : fderiv ℝ P ζ ξ = I • (T * P ζ - P ζ * T)) (n : F →L[ℂ] F) :
    P ζ * fderiv ℝ (fun p => P p * n * P p) ζ ξ * P ζ = I • (P ζ * (n * T - T * n) * P ζ) := by
  have hf : DifferentiableAt ℝ (fun p => P p * n * P p) ζ := (hP.mul_const n).mul hP
  have h0 : HasDerivAt (fun s : ℝ => ζ + s • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add ζ
  have h1 := hP.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h0 (by simp)
  have h2 := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h0 (by simp)
  have h3 := (h1.mul_const n).mul h1
  have h4 := h2.unique h3
  simp only [Function.comp_apply, zero_smul, add_zero] at h4
  have e1 : P ζ * fderiv ℝ P ζ ξ = -(I • (P ζ * T)) := by
    rw [hd, mul_smul_comm, mul_sub, ← mul_assoc, ← mul_assoc, hT, hPP, zero_sub, smul_neg]
  have e2 : fderiv ℝ P ζ ξ * P ζ = I • (T * P ζ) := by
    rw [hd, smul_mul_assoc, sub_mul, mul_assoc T, hPP, hT, sub_zero]
  rw [h4]
  calc P ζ * (fderiv ℝ P ζ ξ * n * P ζ + P ζ * n * fderiv ℝ P ζ ξ) * P ζ
      = P ζ * fderiv ℝ P ζ ξ * n * (P ζ * P ζ) + P ζ * P ζ * n * (fderiv ℝ P ζ ξ * P ζ) := by noncomm_ring
    _ = I • (P ζ * (n * T - T * n) * P ζ) := by
        rw [e1, e2, hPP, mul_smul_comm, neg_mul, neg_mul, smul_mul_assoc, smul_mul_assoc, mul_sub, sub_mul,
          smul_sub, neg_add_eq_sub]
        simp only [mul_assoc]

/-- **Remote occupations.** -/
theorem remote_dev (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ)
    (χ : OpenPartialHomeomorph R.X ℂ) (hχ : HolChart χ) (K : Set ℂ) (hK : IsCompact K)
    (hKχ : K ⊆ χ.target) (K' : Set R.X) (hK' : IsCompact K') (hd : Disjoint (χ.symm '' K) K') (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ,
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (Z : R.X →₀ ℕ), Z.degree = k → ∀ ζ ∈ K, ∀ c ∈ K',
        ∀ e : M.Space, M.IsEval a c e → ∀ (t ξ : ℂ), ‖t‖ ≤ 1 → ‖ξ‖ ≤ 1 →
          let P := fun ζ => M.P W a (Finsupp.single (χ.symm ζ) 1 + Z) N
          (‖e‖⁻¹ ≤ 2) ∧ ‖e‖ ≤ 2 ∧
            ‖P ζ * fderiv ℝ (fun p => P p * (W.cr (t • e) * W.a (t • e)) * P p) ζ ξ * P ζ‖ ≤ C / M.L ^ m := by
  obtain ⟨κ, -, Hnet⟩ := exists_surfNet A
  obtain ⟨L₁, Cp, hL₁, Hpin⟩ := exists_pinGen F2 R A κ k χ hχ K hK hKχ
  obtain ⟨L₂, Hsm⟩ := plot_smooth F2 R A (k + 1)
  obtain ⟨L₃, hL₃, Hn⟩ := eval_norm F2 A
  obtain ⟨Ce, L₄, hL₄, He⟩ := eval_vec F2 R A
  obtain ⟨Cn, Hq⟩ := FockNet.quad κ (fun m => |Ce m|) (fun m => |Ce m|)
  obtain ⟨c₀, hc₀, Hc⟩ := MagLine.dist_lower R A K' (χ.symm '' K) hK'
    (hK.image_of_continuousOn (χ.continuousOn_symm.mono hKχ)) hd.symm
  refine ⟨Net.commConst Cn Cp (m + 1) * (2 / c₀) ^ (m + 1), max (max L₁ L₂) (max (max L₃ L₄) (2 / c₀)), ?_⟩
  intro M hM Nel F _ _ _ W a Z hZ ζ hζ c hc e he t ξ ht hξ P
  have hMa := (le_max_left _ _).trans hM
  have hMb := (le_max_right _ _).trans hM
  have hM1 : L₁ ≤ M.L := (le_max_left _ _).trans hMa
  have hM2 : L₂ ≤ M.L := (le_max_right _ _).trans hMa
  have hM3 : L₃ ≤ M.L := ((le_max_left _ _).trans (le_max_left _ _)).trans hMb
  have hM4 : L₄ ≤ M.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hMb
  have hMc : 2 / c₀ ≤ M.L := (le_max_right _ _).trans hMb
  have hL := M.L_pos
  have hcL : 2 ≤ c₀ * M.L := by rwa [div_le_iff₀ hc₀, mul_comm] at hMc
  obtain ⟨hn1, hn2⟩ := Hn R M hM3 a c e he
  have hn0 := norm_nonneg e
  have hn3 : 1 / 2 ≤ ‖e‖ := by nlinarith
  refine ⟨?_, by nlinarith, ?_⟩
  · rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  · obtain ⟨Λ⟩ := Hnet R M (hL₁.trans hM1) F W
    obtain ⟨T, hT⟩ := Hpin M hM1 F W Λ a Z hZ ζ hζ
    obtain ⟨-, hTl, hTP⟩ := hT ξ hξ
    obtain ⟨h1, h2⟩ := hTP Nel
    -- the family is differentiable
    have hP : DifferentiableAt ℝ P ζ := by
      have h3 : DifferentiableAt ℝ (M.plot W Nel a (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => χ) Z)
          (0, fun _ => ζ) := by
        refine ((Hsm M hM2 F W Nel a 0 1 _ _ (fun _ => hχ) Z (by omega)).contDiffAt ?_).differentiableAt
          (by simp)
        exact (isOpen_univ.prod (isOpen_set_pi finite_univ fun _ _ => χ.open_target)).mem_nhds
          ⟨mem_univ _, fun _ _ => hKχ hζ⟩
      have h4 : DifferentiableAt ℝ (fun z : ℂ => ((0, fun _ => z) : (Fin 0 → ℝ) × (Fin 1 → ℂ))) ζ :=
        (differentiableAt_const _).prodMk (differentiableAt_pi.2 fun _ => differentiableAt_id)
      have h5 := DifferentiableAt.comp ζ (g := M.plot W Nel a (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => χ) Z) h3 h4
      refine h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      simp [P, LineData.plot, divisor]
    have hPP : P ζ * P ζ = P ζ := (FluxCurv.P_proj M.toLineData W a _ Nel).isIdempotentElem
    -- the occupation is local
    have hv := FluxCurv.vec_smul (He M hM4 a c e he F W κ Λ) (c := t) (b := 1) ht
    have hloc := Hq M.Space F W Λ.toFockNet (Λ.cell c) 1 1 (t • e) (t • e) zero_le_one zero_le_one hv hv
    rw [fderiv_compress hP hPP h1 h2, norm_smul, norm_I, one_mul]
    refine (FluxCurv.norm_compress_le a _).trans ?_
    refine (far_comm Λ (by norm_num) hL.le hc₀ hcL (Hc M c hc _ (mem_image_of_mem _ hζ)) hloc hTl
      (m + 1)).trans_eq ?_
    rw [pow_succ M.L]
    field_simp

end Response

/-- Local operators are scalars, for the systems with the property `p`. -/
theorem local_scalar_on (R : RefSurface) (A κ : ℝ) (k : ℕ) (p : SysProp R A) (h : ProtectedOn R A k p)
    (hr : RankStatement R A k) (C : ℕ → ℝ) (m : ℕ) :
    ∃ C₁ L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (Λ : SurfNet M W κ) (a : closedForms R.X) (D : R.X →₀ ℕ), D.degree = k →
        p M N F W a D → ∀ (x : Λ.Λ) (T : F →L[ℂ] F) (s : ℝ), 0 ≤ s → Λ.Local C x s T →
          ‖M.P W a D N * T * M.P W a D N - (M.tr W a D N T / 3 ^ R.g) • M.P W a D N‖ ≤ C₁ * s / M.L ^ m := by
  obtain ⟨C₁, L₀, -, -, H⟩ := Response.local_dev R A κ k p h hr C m
  exact ⟨C₁, L₀, H⟩

/-- The curvature of two fluxes, for the systems with the property `p`. -/
theorem response_flux_on (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (p : SysProp R A) (h : ProtectedOn R A k p) (b b' : closedForms R.X) (m : ℕ) : ∃ C : ℝ,
    Eventually R A k fun M N F _ _ _ W a D => p M N F W a D →
      ‖M.chernAt W N a D b b' + ((1 / 3 * pairing R.h R.area b b' : ℝ) : ℂ) • M.P W a D N‖ ≤
        C / M.L ^ m := by
  exact Response.flux_dev F2 KZ R A k p h b b' m

/-- **Local operators are scalars**: an operator that is local at a cell with strength at most `L ^ p`. -/
theorem local_scalar (R : RefSurface) (A κ : ℝ) (k : ℕ) (h : Protected R A k) (hr : RankStatement R A k)
    (C : ℕ → ℝ) (m : ℕ) : ∃ C₁ L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (Λ : SurfNet M W κ) (a : closedForms R.X) (D : R.X →₀ ℕ), D.degree = k →
        ∀ (x : Λ.Λ) (T : F →L[ℂ] F) (s : ℝ), 0 ≤ s → Λ.Local C x s T →
          ‖M.P W a D N * T * M.P W a D N - (M.tr W a D N T / 3 ^ R.g) • M.P W a D N‖ ≤ C₁ * s / M.L ^ m := by
  obtain ⟨C₁, L₀, H⟩ := local_scalar_on R A κ k (fun _ _ _ _ _ _ _ _ _ => True)
    (Response.protectedOn_true h) hr C m
  exact ⟨C₁, L₀, fun M hM N hN F _ _ _ W Λ a D hD => H M hM N hN F W Λ a D hD trivial⟩

/-- **The curvature of two fluxes** (Proposition 8.2, part 2). -/
theorem response_flux (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (h : Protected R A k) (b b' : closedForms R.X) (m : ℕ) : ∃ C : ℝ,
    Eventually R A k fun M N F _ _ _ W a D =>
      ‖M.chernAt W N a D b b' + ((1 / 3 * pairing R.h R.area b b' : ℝ) : ℂ) • M.P W a D N‖ ≤
        C / M.L ^ m := by
  obtain ⟨C, L₀, H⟩ := response_flux_on F2 KZ R A k (fun _ _ _ _ _ _ _ _ _ => True)
    (Response.protectedOn_true h) b b' m
  exact ⟨C, L₀, fun M hM N hN F _ _ _ W a D hD => H M hM N hN F W a D hD trivial⟩

/-- **The curvature for fluxes and pins** (Proposition 8.2, parts 1 and 3). -/
theorem response_pins (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k n : ℕ)
    (h : Protected R A k) (b : Fin n → closedForms R.X) (χ : Fin k → OpenPartialHomeomorph R.X ℂ)
    (hχ : ∀ j, HolChart (χ j)) (K : Fin k → Set ℂ) (hK : ∀ j, IsCompact (K j))
    (hKχ : ∀ j, K j ⊆ (χ j).target) (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (ζ : Fin k → ℂ), (∀ j, ζ j ∈ K j) →
      let D := divisor fun j => (χ j).symm (ζ j)
      let Φ := M.plot W N a b χ 0
      (∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖curvature Φ (0, ζ) u v -
        (M.tr W a D N (curvature Φ (0, ζ) u v) / 3 ^ R.g) • M.P W a D N‖ ≤ C / M.L ^ m) ∧
      (∀ j l, Disjoint ((χ j).symm '' K j) ((χ l).symm '' K l) → ∀ ξ ξ' : ℂ, ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 →
        ‖curvature Φ (0, ζ) (0, Pi.single j ξ) (0, Pi.single l ξ')‖ ≤ C / M.L ^ m) := by
  exact Response.pins_dev F2 KZ R A k n h b χ hχ K hK hKχ m

set_option linter.unusedVariables false in
/-- **Remote occupations** (Proposition 8.2, part 4): the compression of the occupation at `c`, or of the
unnormalized one with a bounded evaluation vector, has a rapidly small covariant derivative when a pin
moves away from `c`. -/
theorem response_remote (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (χ : OpenPartialHomeomorph R.X ℂ) (hχ : HolChart χ) (K : Set ℂ) (hK : IsCompact K)
    (hKχ : K ⊆ χ.target) (K' : Set R.X) (hK' : IsCompact K') (hd : Disjoint (χ.symm '' K) K') (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N (k + 1) →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (Z : R.X →₀ ℕ), Z.degree = k → ∀ ζ ∈ K, ∀ c ∈ K',
        ∀ e : M.Space, M.IsEval a c e → ∀ (t ξ : ℂ), ‖t‖ ≤ 1 → ‖ξ‖ ≤ 1 →
          let P := fun ζ => M.P W a (Finsupp.single (χ.symm ζ) 1 + Z) N
          (‖e‖⁻¹ ≤ 2) ∧ ‖e‖ ≤ 2 ∧
            ‖P ζ * fderiv ℝ (fun p => P p * (W.cr (t • e) * W.a (t • e)) * P p) ζ ξ * P ζ‖ ≤ C / M.L ^ m := by
  obtain ⟨C, L₀, H⟩ := Response.remote_dev F2 R A k χ hχ K hK hKχ K' hK' hd m
  exact ⟨C, L₀, fun M hM N _ F _ _ _ W a Z hZ ζ hζ c hc e he t ξ ht hξ =>
    H M hM N F W a Z hZ ζ hζ c hc e he t ξ ht hξ⟩

end LaughlinBerry
