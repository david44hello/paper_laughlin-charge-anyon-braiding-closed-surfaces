-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Mass

@[expose] public section

/-!
# The charge of one pin, from protection

`rho a D y` is the density of the electrons at `y` in the ground space with the divisor `D`.

* `Charge.cluster`: two occupations at remote places cluster. The off-diagonal part of one of them is a
  one-sided time average, which is local.
* `Charge.remote_compact`: the density at `y` does not depend on the positions of the pins away from `y`.
  The complement of a disc is connected, and a pin that moves there is transported by a local generator.
* `Charge.contraction_compact`: three pins at places away from `y` replace one electron.
* `Charge.deficit_main`: the deficit of one pin is `1/3`. The number of electrons in a set `Z` does not
  change when pins move inside `Z`, or outside. For two separated pins the second difference vanishes at
  every point, so the number is an affine function of the number of pins inside. Three pins inside lower it
  by exactly one, since the total numbers of the two sectors differ by one.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

open Classical in
/-- The density of the electrons: the normalized trace of `a(e)* a(e)` on the ground space, for the
evaluation vector `e` at `y`. -/
def LineData.rho {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    (M : LineData X) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F) (N : ℕ) (a : closedForms X) (r : ℕ) (D : X →₀ ℕ) (y : X) : ℝ :=
  if h : ∃ e, M.IsEval a y e then (M.tr W a D N (W.cr h.choose * W.a h.choose)).re / r else 0

namespace Charge

/-! ### Coordinate discs, remote operators, evaluation vectors -/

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

/-! ### Statements for all large `L` -/

/-- A property that holds for all large `L`, for every line, every number of electrons at the filling,
every Fock representation and every flux. -/
def Ev (R : RefSurface) (A : ℝ) (k : ℕ)
    (p : ∀ (M : MagLine R A) (N : ℕ) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (_ : FockRep M.Space F) (_ : closedForms R.X), Prop) : Prop :=
  ∃ L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      (W : FockRep M.Space F) (a : closedForms R.X), p M N F W a

/-- Two properties that hold for all large `L` hold together. -/
theorem Ev.and {R : RefSurface} {A : ℝ} {k : ℕ}
    {p q : ∀ (M : MagLine R A) (N : ℕ) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (_ : FockRep M.Space F) (_ : closedForms R.X), Prop}
    (h : Ev R A k p) (h' : Ev R A k q) :
    Ev R A k fun M N F _ _ _ W a => p M N F W a ∧ q M N F W a := by
  obtain ⟨L₀, h⟩ := h
  obtain ⟨L₁, h'⟩ := h'
  exact ⟨max L₀ L₁, fun M hM N hN F _ _ _ W a =>
    ⟨h M ((le_max_left _ _).trans hM) N hN F W a, h' M ((le_max_right _ _).trans hM) N hN F W a⟩⟩

theorem Ev.mono {R : RefSurface} {A : ℝ} {k : ℕ}
    {p q : ∀ (M : MagLine R A) (N : ℕ) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (_ : FockRep M.Space F) (_ : closedForms R.X), Prop}
    (h : Ev R A k p) (H : ∀ (M : MagLine R A) (N : ℕ) (F : Type) [NormedAddCommGroup F]
      [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F) (a : closedForms R.X),
      p M N F W a → q M N F W a) : Ev R A k q := by
  obtain ⟨L₀, h⟩ := h
  exact ⟨L₀, fun M hM N hN F _ _ _ W a => H M N F W a (h M hM N hN F W a)⟩

/-- A larger constant is allowed in a rapidly small error. -/
theorem div_mono {R : RefSurface} {A : ℝ} (M : MagLine R A) {C C' : ℝ} (h : C ≤ C') (m : ℕ) :
    C / M.L ^ m ≤ C' / M.L ^ m :=
  div_le_div_of_nonneg_right h (pow_pos M.L_pos m).le

/-! ### The density in terms of an evaluation vector and of a frame -/

section Density

variable {R : RefSurface} {A : ℝ} {M : MagLine R A} {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F} {a : closedForms R.X} {y : R.X}
  {N : ℕ} {D : R.X →₀ ℕ} {e : M.Space}

/-- The evaluation vector is unique. -/
theorem eval_unique {e' : M.Space} (he : M.IsEval a y e) (he' : M.IsEval a y e') : e = e' := by
  have h1 : e - e' ∈ M.U a := Submodule.sub_mem _ he.1 he'.1
  obtain ⟨s, hs⟩ := (Solve.mem_U_iff M.toLineData a _).1 h1
  have h2 : ⟪e - e', e - e'⟫_ℂ = 0 := by
    conv_lhs => rw [inner_sub_left, he.2 _ s hs, he'.2 _ s hs, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h2)

/-- The evaluation vector in a basis of sections. -/
def evalVec (B : Ranks.Basis M.toLineData a 0) (y : R.X) : M.Space :=
  ∑ m, conj (M.flat (B.S m) y) • B.e m

theorem evalVec_isEval (B : Ranks.Basis M.toLineData a 0) (y : R.X) : M.IsEval a y (evalVec B y) := by
  have := Ranks.ν_isOpenPos M
  refine ⟨Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (B.mem m), fun f s hf => ?_⟩
  have hfU : f ∈ M.Uvan a 0 := (Solve.mem_U_iff M.toLineData a f).2 ⟨s, hf⟩
  rw [B.section_eq hfU hf, evalVec, sum_inner]
  simp only [LineData.flat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [inner_smul_left, conj_conj]
  ring

/-- A basis of the lowest level. -/
theorem exists_basis (M : MagLine R A) (a : closedForms R.X) :
    Nonempty (Ranks.Basis M.toLineData a 0) := by
  have h1 := Ranks.finite_U M a
  have : FiniteDimensional ℂ (M.Uvan a 0) := inferInstanceAs (FiniteDimensional ℂ (M.U a))
  exact Ranks.exists_basis M.toLineData a 0

theorem exists_eval (M : MagLine R A) (a : closedForms R.X) (y : R.X) : ∃ e, M.IsEval a y e := by
  obtain ⟨B⟩ := exists_basis M a
  exact ⟨_, evalVec_isEval B y⟩

theorem rho_eq (r : ℕ) (he : M.IsEval a y e) :
    M.rho W N a r D y = (M.tr W a D N (W.cr e * W.a e)).re / r := by
  have h : ∃ e, M.IsEval a y e := ⟨e, he⟩
  rw [LineData.rho, dite_eq_left h, eval_unique h.choose_spec he]

/-- The expectation of an occupation. -/
theorem inner_occ (W : FockRep M.Space F) (e : M.Space) (ψ : F) :
    ⟪ψ, (W.cr e * W.a e) ψ⟫_ℂ = ((‖W.a e ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_apply_eq_comp, FockAlg.inner_cr_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The states of the ground space are fixed by the projection. -/
theorem P_ground {ψ : F} (hψ : ψ ∈ M.ground W a D N) : M.P W a D N ψ = ψ :=
  Submodule.starProjection_eq_self_iff.2 ((M.ground W a D N).le_topologicalClosure hψ)

/-- An orthonormal frame of the ground space. -/
theorem exists_frame (hG : Module.finrank ℂ (M.ground W a D N) = 3 ^ R.g) :
    ∃ ψ : Fin (3 ^ R.g) → F, FluxCurv.IsFrame (M.P W a D N) ψ ∧
      ∀ T : F →L[ℂ] F, M.tr W a D N T = ∑ i, ⟪ψ i, T (ψ i)⟫_ℂ := by
  have hr : 0 < 3 ^ R.g := by positivity
  obtain ⟨ψ, ho, hm⟩ := FluxCurv.exists_isFrame hr hG
  exact ⟨ψ, FluxCurv.frame_of_mem hr hG ho hm⟩

theorem rho_frame {ψ : Fin (3 ^ R.g) → F}
    (ht : ∀ T : F →L[ℂ] F, M.tr W a D N T = ∑ i, ⟪ψ i, T (ψ i)⟫_ℂ) (he : M.IsEval a y e) :
    M.rho W N a (3 ^ R.g) D y = (∑ i, ‖W.a e (ψ i)‖ ^ 2) / 3 ^ R.g := by
  rw [rho_eq _ he, ht]
  simp only [inner_occ]
  rw [← ofReal_sum, ofReal_re]
  push_cast
  rfl

theorem tr_occ (hG : Module.finrank ℂ (M.ground W a D N) = 3 ^ R.g) (he : M.IsEval a y e) :
    M.tr W a D N (W.cr e * W.a e) / 3 ^ R.g = ((M.rho W N a (3 ^ R.g) D y : ℝ) : ℂ) := by
  obtain ⟨ψ, -, ht⟩ := exists_frame hG
  rw [rho_frame ht he, ht]
  simp only [inner_occ]
  push_cast
  rfl

theorem rho_bounds (hG : Module.finrank ℂ (M.ground W a D N) = 3 ^ R.g) (he : M.IsEval a y e) :
    0 ≤ M.rho W N a (3 ^ R.g) D y ∧ M.rho W N a (3 ^ R.g) D y ≤ ‖e‖ ^ 2 := by
  obtain ⟨ψ, hψ, ht⟩ := exists_frame hG
  rw [rho_frame ht he]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  calc ∑ i, ‖W.a e (ψ i)‖ ^ 2 ≤ ∑ _i : Fin (3 ^ R.g), ‖e‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        refine (((W.a e).le_opNorm _).trans (mul_le_mul_of_nonneg_right (FockAlg.norm_a_le W e)
          (norm_nonneg _))).trans_eq ?_
        rw [hψ.orth.norm_eq_one, mul_one]
    _ = ‖e‖ ^ 2 * 3 ^ R.g := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        push_cast
        rfl

end Density

/-! ### The occupation of an evaluation vector is a local operator -/

theorem occ_local (F2 : DbarL2Estimate) (R : RefSurface) (A κ : ℝ) : ∃ (C : ℕ → ℝ) (L₀ : ℝ), 1 ≤ L₀ ∧
    ∀ M : MagLine R A, L₀ ≤ M.L → ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (W : FockRep M.Space F) (Λ : SurfNet M W κ) (a : closedForms R.X) (y : R.X)
      (e : M.Space), M.IsEval a y e → Λ.Local C (Λ.cell y) 1 (W.cr e * W.a e) := by
  obtain ⟨Ce, L₀, hL₀, He⟩ := eval_vec F2 R A
  obtain ⟨C, H⟩ := FockNet.quad κ Ce Ce
  refine ⟨C, L₀, hL₀, fun M hM F _ _ _ W Λ a y e he => ?_⟩
  have h1 := He M hM a y e he F W κ Λ
  have h2 := H M.Space F W Λ.toFockNet (Λ.cell y) 1 1 e e zero_le_one zero_le_one h1 h1
  rwa [mul_one] at h2

/-- **The occupation is a scalar** on the ground space, given by the density. -/
theorem occ_scalar (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (h : Protected R A k) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ Ev R A k fun M N F _ _ _ W a =>
      ∀ D : R.X →₀ ℕ, D.degree = k → ∀ (y : R.X) (e : M.Space), M.IsEval a y e →
        ‖M.P W a D N * (W.cr e * W.a e) * M.P W a D N -
          ((M.rho W N a (3 ^ R.g) D y : ℝ) : ℂ) • M.P W a D N‖ ≤ C / M.L ^ m := by
  obtain ⟨κ, -, Hnet⟩ := exists_surfNet A
  obtain ⟨Co, L₁, hL₁, Hocc⟩ := occ_local F2 R A κ
  have hr := rankStatement KZ R A k
  obtain ⟨C, L₂, Hs⟩ := local_scalar R A κ k h hr Co m
  obtain ⟨L₃, Hr⟩ := hr
  refine ⟨|C|, abs_nonneg _, max L₁ (max L₂ L₃), fun M hM N hN F _ _ _ W a D hD y e he => ?_⟩
  have hM1 : L₁ ≤ M.L := (le_max_left _ _).trans hM
  have hM' := (le_max_right _ _).trans hM
  obtain ⟨Λ⟩ := Hnet R M (hL₁.trans hM1) F W
  have h1 := Hs M ((le_max_left _ _).trans hM') N hN F W Λ a D hD (Λ.cell y) _ 1 zero_le_one
    (Hocc M hM1 F W Λ a y e he)
  rw [tr_occ (Hr M ((le_max_right _ _).trans hM') N hN F W a D hD) he, mul_one] at h1
  exact h1.trans (div_mono M (le_abs_self C) m)

/-- The expectation of the occupation in a ground state. -/
theorem occ_expect {R : RefSurface} {A : ℝ} {M : MagLine R A} {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F} {a : closedForms R.X} {N : ℕ}
    {D : R.X →₀ ℕ} {e : M.Space} {ρ ε : ℝ} (h : ‖M.P W a D N * (W.cr e * W.a e) * M.P W a D N -
      (ρ : ℂ) • M.P W a D N‖ ≤ ε) {ψ : F} (hψ : ψ ∈ M.ground W a D N) :
    |‖W.a e ψ‖ ^ 2 - ρ * ‖ψ‖ ^ 2| ≤ ε * ‖ψ‖ ^ 2 := by
  have h0 := P_ground hψ
  have h1 : ⟪ψ, (M.P W a D N * (W.cr e * W.a e) * M.P W a D N - (ρ : ℂ) • M.P W a D N) ψ⟫_ℂ =
      ((‖W.a e ψ‖ ^ 2 - ρ * ‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    have h2 : ⟪ψ, M.P W a D N ((W.cr e * W.a e) ψ)⟫_ℂ = ⟪M.P W a D N ψ, (W.cr e * W.a e) ψ⟫_ℂ :=
      ((FluxCurv.P_proj M.toLineData W a D N).isSelfAdjoint.isSymmetric _ _).symm
    rw [sub_apply, smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, h0, inner_sub_right, h2, h0,
      inner_occ, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h2 := norm_inner_le_norm (𝕜 := ℂ) ψ
    ((M.P W a D N * (W.cr e * W.a e) * M.P W a D N - (ρ : ℂ) • M.P W a D N) ψ)
  rw [h1, norm_real, Real.norm_eq_abs] at h2
  refine h2.trans ?_
  have h3 := ((M.P W a D N * (W.cr e * W.a e) * M.P W a D N - (ρ : ℂ) • M.P W a D N).le_opNorm ψ).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg ψ))
  calc _ ≤ ‖ψ‖ * (ε * ‖ψ‖) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = ε * ‖ψ‖ ^ 2 := by ring

/-- **Clustering**, the main estimate. -/
theorem cluster (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ) (K K' : Set R.X)
    (hK : IsCompact K) (hK' : IsCompact K') (hd : Disjoint K K') (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    Eventually R A k fun M N F _ _ _ W a D => ∀ c ∈ K, ∀ y ∈ K', ∀ e f : M.Space, M.IsEval a c e →
      M.IsEval a y f → ‖M.P W a D N * (W.cr e * W.a e) * (1 - M.P W a D N) * (W.cr f * W.a f) *
        M.P W a D N‖ ≤ C / M.L ^ m := by
  obtain ⟨κ, -, Hnet⟩ := exists_surfNet A
  obtain ⟨δ, L₁, Ch, hδ, hL₁, Hham⟩ := exists_localHam F2 R A κ k 0 (fun i => i.elim0)
  obtain ⟨Mw, _, _, w, -, -, hw, -, -, -, -, -, -, hw0, hw1⟩ := exists_weights hδ
  obtain ⟨Co, L₂, hL₂, Hocc⟩ := occ_local F2 R A κ
  obtain ⟨C₂, hC₂, Hd⟩ := FluxCurv.exists_dens κ Co Ch 0
  obtain ⟨C₃, Hfil⟩ := Net.Local.filter κ Ch C₂ Mw
  obtain ⟨c₀, hc₀, Hc⟩ := MagLine.dist_lower R A K K' hK hK' hd
  refine ⟨Net.commConst Co C₃ m * (2 / c₀) ^ m,
    mul_nonneg (Net.commConst_nonneg _ _ _) (by positivity), max (max L₁ L₂) (2 / c₀), ?_⟩
  intro M hM N _ F _ _ _ W a D hD c hc y hy e f he hf
  have hM1 : L₁ ≤ M.L := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have hM2 : L₂ ≤ M.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have hcL : 2 ≤ c₀ * M.L := by
    have := (le_max_right _ _).trans hM
    rwa [div_le_iff₀ hc₀, mul_comm] at this
  obtain ⟨Λ⟩ := Hnet R M (hL₁.trans hM1) F W
  obtain ⟨H⟩ := Hham M hM1 F W Λ
  obtain ⟨z, rfl⟩ := FluxCurv.exists_divisor k D hD
  have hS := Hocc M hM2 F W Λ a c e he
  have hT := Hocc M hM2 F W Λ a y f hf
  set S := W.cr e * W.a e
  set T := W.cr f * W.a f
  set P := M.P W a (divisor z) N
  have hgap := H.gapped a z N
  set E := ∑ x, H.h a z x with hE
  have hsum : ∑ x, (T * H.h a z x - H.h a z x * T) = T * E - E * T := by
    rw [hE, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hcom := Hd F Λ.toNet (Λ.cell y) 1 1 T (H.h a z) zero_le_one zero_le_one hT fun x => by
    simpa using H.loc a z x
  rw [hsum, one_mul] at hcom
  have hG := Hfil F Λ.toNet (H.h a z) w (Λ.cell y) 1 _ hw.2 hw.1 (H.sa a z) (H.loc a z) zero_le_one hcom
  rw [← hE] at hG
  set G := timeAvg w E (T * E - E * T) with hGdef
  obtain ⟨h1, h2⟩ := timeAvg_onesided hgap hδ (Λ.neutral_of_local hT N) hw hw0 hw1
  have hneg : timeAvg w E (E * T - T * E) = -G := by
    have h3 := Generators.timeAvg_smul E w (-1) (T * E - E * T)
    rw [neg_one_smul, neg_one_smul, neg_sub] at h3
    exact h3
  rw [hneg] at h1 h2
  have h3 : P * S * (1 - P) * T * P = -(P * (S * G - G * S) * P) := by
    have h4 : P * G = 0 := by rwa [mul_neg, neg_eq_zero] at h2
    calc P * S * (1 - P) * T * P = P * S * ((1 - P) * T * P) := by simp only [mul_assoc]
      _ = P * S * (-G * P) := by rw [h1]
      _ = -(P * (S * G - G * S) * P) - P * G * S * P := by noncomm_ring
      _ = _ := by rw [h4, zero_mul, zero_mul, sub_zero]
  rw [h3, norm_neg]
  refine (FluxCurv.norm_compress_le a _).trans ?_
  refine (far_comm Λ zero_le_one zero_le_one hc₀ hcL (Hc M c hc y hy) hS hG m).trans_eq ?_
  rw [mul_one, mul_one]

/-! ### The integral of the density -/

/-- An integral of a small function over a set. -/
theorem set_le {R : RefSurface} {A : ℝ} (M : MagLine R A) {f : R.X → ℝ} {C : ℝ} (hC : 0 ≤ C) (m : ℕ)
    {Z : Set R.X} (h : ∀ y ∈ Z, |f y| ≤ C / M.L ^ (m + 2)) : |∫ y in Z, f y ∂M.ν| ≤ C / M.L ^ m := by
  have := SurfNet.finite_ν M
  have hL := M.L_pos
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := M.ν) (s := Z) (measure_lt_top _ _) (f := f)
    fun y hy => (Real.norm_eq_abs _).trans_le (h y hy)
  refine h1.trans ?_
  have h2 : M.ν.real Z ≤ M.L ^ 2 := by
    rw [← SurfNet.mass_univ M]
    exact measureReal_mono (subset_univ Z)
  calc C / M.L ^ (m + 2) * M.ν.real Z ≤ C / M.L ^ (m + 2) * M.L ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C / M.L ^ m := by rw [pow_add]; field_simp

section Integral

variable {R : RefSurface} {A : ℝ} {M : MagLine R A} {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F} {a : closedForms R.X}
  {N : ℕ} {D : R.X →₀ ℕ}

/-- An orthonormal basis of the lowest level as a basis of sections. -/
def basisOf {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ (M.U a)) : Ranks.Basis M.toLineData a 0 where
  n := n
  e := fun l => (e l : M.Space)
  S := fun l => ((Solve.mem_U_iff M.toLineData a _).1 (e l).2).choose
  mem := fun l => (e l).2
  rep := fun l => ((Solve.mem_U_iff M.toLineData a _).1 (e l).2).choose_spec
  van := fun l p => Solve.vanishTo_zero M.toLineData
    ((Solve.mem_U_iff M.toLineData a _).1 (e l).2).choose_spec.1.1 p
  span := fun f hf => by
    have h2 := congrArg (Submodule.subtype _) (e.sum_repr ⟨f, hf⟩)
    rw [map_sum] at h2
    simp only [map_smul, Submodule.subtype_apply] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [e.repr_apply_apply]
    rfl
  orth := fun c l => by
    have h2 : Orthonormal ℂ fun l => (e l : M.Space) :=
      e.orthonormal.comp_linearIsometry (M.U a).subtypeₗᵢ
    exact h2.inner_right_fintype c l

/-- The products of two sections are integrable. -/
theorem pair_ae (B : Ranks.Basis M.toLineData a 0) (l m : Fin B.n) :
    (fun y => conj ((B.e l : M.Space) y) * (B.e m : M.Space) y) =ᵐ[M.ν]
      fun y => conj (M.flat (B.S l) y) * M.flat (B.S m) y := by
  filter_upwards [(B.rep l).2, (B.rep m).2] with y h1 h2
  rw [h1, h2]

theorem pair_integrable (B : Ranks.Basis M.toLineData a 0) (l m : Fin B.n) :
    Integrable (fun y => conj (M.flat (B.S l) y) * M.flat (B.S m) y) M.ν := by
  have h1 := L2.integrable_inner (𝕜 := ℂ) (B.e l) (B.e m)
  refine (h1.congr (Filter.Eventually.of_forall fun y => ?_)).congr (pair_ae B l m)
  exact (RCLike.inner_apply _ _).trans (mul_comm _ _)

/-- The occupation of the evaluation vector in a basis. -/
theorem occ_expand (W : FockRep M.Space F) (B : Ranks.Basis M.toLineData a 0) (ψ : F) (y : R.X) :
    ((‖W.a (evalVec B y) ψ‖ ^ 2 : ℝ) : ℂ) = ∑ l, ∑ m, conj (M.flat (B.S l) y) * M.flat (B.S m) y *
      ⟪ψ, (W.cr (B.e l) * W.a (B.e m)) ψ⟫_ℂ := by
  have h1 : W.a (evalVec B y) ψ = ∑ m, M.flat (B.S m) y • W.a (B.e m) ψ := by
    rw [evalVec, Ranks.a_sum]
    simp only [conj_conj]
  have h2 : ((‖W.a (evalVec B y) ψ‖ ^ 2 : ℝ) : ℂ) = ⟪W.a (evalVec B y) ψ, W.a (evalVec B y) ψ⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h2, h1, sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [inner_smul_left, inner_smul_right, mul_apply_eq_comp, FockAlg.inner_cr_right]
  ring

theorem occ_integrable (W : FockRep M.Space F) (B : Ranks.Basis M.toLineData a 0) (ψ : F) :
    Integrable (fun y => ((‖W.a (evalVec B y) ψ‖ ^ 2 : ℝ) : ℂ)) M.ν := by
  simp only [occ_expand]
  exact integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ =>
    (pair_integrable B l m).mul_const _

theorem occ_measurable (W : FockRep M.Space F) (B : Ranks.Basis M.toLineData a 0) (ψ : F) :
    Measurable fun y => ‖W.a (evalVec B y) ψ‖ ^ 2 := by
  have h1 : (fun y => ‖W.a (evalVec B y) ψ‖ ^ 2) = fun y => (∑ l, ∑ m, conj (M.flat (B.S l) y) *
      M.flat (B.S m) y * ⟪ψ, (W.cr (B.e l) * W.a (B.e m)) ψ⟫_ℂ).re := by
    funext y
    rw [← occ_expand, ofReal_re]
  have h2 : ∀ l, Measurable (M.flat (B.S l)) := fun l =>
    Transfer.flat_meas M.toLineData (B.rep l).1.1
  rw [h1]
  refine Complex.measurable_re.comp (Finset.measurable_sum _ fun l _ => Finset.measurable_sum _ fun m _ => ?_)
  exact ((Complex.continuous_conj.measurable.comp (h2 l)).mul (h2 m)).mul_const _

/-- **The number of electrons in a set** as an integral of occupations. -/
theorem count_integral (W : FockRep M.Space F) (B : Ranks.Basis M.toLineData a 0) (ψ : F) (Z : Set R.X) :
    ⟪ψ, M.count W Z B.e ψ⟫_ℂ = ((∫ y in Z, ‖W.a (evalVec B y) ψ‖ ^ 2 ∂M.ν : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  simp only [occ_expand]
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ =>
    ((pair_integrable B l m).mul_const _).restrict]
  rw [LineData.count, FockRep.quad, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun m _ => ((pair_integrable B l m).mul_const _).restrict, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_apply, inner_smul_right, integral_mul_const]
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae (pair_ae B l m))

/-- On ground states the total number is `N`. -/
theorem count_univ (B : Ranks.Basis M.toLineData a 0) {ψ : F} (hψ : ψ ∈ M.ground W a D N) :
    ⟪ψ, M.count W univ B.e ψ⟫_ℂ = ((N * ‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  classical
  have ho : ∀ i j, ⟪B.e i, B.e j⟫_ℂ = if i = j then 1 else 0 := fun i j => by
    have h1 := B.orth (Pi.single j 1) i
    simpa [Pi.single_apply, ite_smul, Finset.sum_ite_eq'] using h1
  have hon : Orthonormal ℂ B.e := orthonormal_iff_ite.2 ho
  have h1 : M.count W univ B.e = Transfer.num W B.e := by
    rw [LineData.count, FockRep.quad, Transfer.num]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · have h2 : ∫ x in univ, conj ((B.e i : M.Space) x) * (B.e i : M.Space) x ∂M.ν = ⟪B.e i, B.e i⟫_ℂ := by
        rw [setIntegral_univ, L2.inner_def]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
          (mul_comm _ _).trans (RCLike.inner_apply _ _).symm)
      rw [h2, ho, ite_eq_left rfl, one_smul]
    · intro j _ hj
      have h2 : ∫ x in univ, conj ((B.e i : M.Space) x) * (B.e j : M.Space) x ∂M.ν = ⟪B.e i, B.e j⟫_ℂ := by
        rw [setIntegral_univ, L2.inner_def]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
          (mul_comm _ _).trans (RCLike.inner_apply _ _).symm)
      rw [h2, ho, ite_eq_right (Ne.symm hj), zero_smul]
    · exact fun h => absurd (Finset.mem_univ i) h
  have h2 : Transfer.num W B.e ψ = (N : ℂ) • ψ := by
    refine Transfer.num_of_kill hon hψ.1 fun g hg => hψ.2.1 g ?_
    refine Submodule.orthogonal_le (Ranks.Uvan_le_U (M := M.toLineData) (a := a) (D := D)) ?_
    rw [Submodule.mem_orthogonal]
    intro f hf
    rw [B.span f hf, sum_inner]
    exact Finset.sum_eq_zero fun l _ => by rw [inner_smul_left, hg, mul_zero]
  rw [h1, h2, inner_smul_right, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

end Integral

/-- **The properties of the density.** -/
theorem props (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (h : Protected R A k) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ Ev R A k fun M N F _ _ _ W a =>
      ∀ D : R.X →₀ ℕ, D.degree = k → Measurable (M.rho W N a (3 ^ R.g) D) ∧
        (∀ y, 0 ≤ M.rho W N a (3 ^ R.g) D y ∧ M.rho W N a (3 ^ R.g) D y ≤ C) ∧
        Integrable (M.rho W N a (3 ^ R.g) D) M.ν ∧ ∫ y, M.rho W N a (3 ^ R.g) D y ∂M.ν = N ∧
        ∀ (n : ℕ) (e : OrthonormalBasis (Fin n) ℂ (M.U a)) (Z : Set R.X),
          ∀ ψ ∈ M.ground W a D N, ‖ψ‖ = 1 → ‖⟪ψ, M.count W Z (fun i => (e i : M.Space)) ψ⟫_ℂ -
            (∫ y in Z, M.rho W N a (3 ^ R.g) D y ∂M.ν : ℝ)‖ ≤ C / M.L ^ m := by
  obtain ⟨C₁, hC₁, L₁, Hs⟩ := occ_scalar F2 KZ R A k h (m + 2)
  obtain ⟨L₂, Hr⟩ := rankStatement KZ R A k
  obtain ⟨L₃, -, Hn⟩ := eval_norm F2 A
  refine ⟨3 / 2 + C₁, by positivity, max L₁ (max L₂ L₃), fun M hM N hN F _ _ _ W a D hD => ?_⟩
  have hM' := (le_max_right _ _).trans hM
  have hG := Hr M ((le_max_left _ _).trans hM') N hN F W a D hD
  have hM3 := (le_max_right _ _).trans hM'
  have := SurfNet.finite_ν M
  obtain ⟨B⟩ := exists_basis M a
  obtain ⟨ψ, hψ, ht⟩ := exists_frame hG
  have hρ : M.rho W N a (3 ^ R.g) D = fun y => (∑ i, ‖W.a (evalVec B y) (ψ i)‖ ^ 2) / 3 ^ R.g :=
    funext fun y => rho_frame ht (evalVec_isEval B y)
  have hint : ∀ φ : F, Integrable (fun y => ‖W.a (evalVec B y) φ‖ ^ 2) M.ν := fun φ => by
    have h1 := (occ_integrable W B φ).re
    exact h1.congr (Filter.Eventually.of_forall fun y => ofReal_re _)
  have hmem : ∀ i, ψ i ∈ M.ground W a D N := fun i => by
    have h1 : FiniteDimensional ℂ (M.ground W a D N) :=
      Module.finite_of_finrank_pos (by rw [hG]; positivity)
    have h2 := Submodule.starProjection_eq_self_iff.1 (hψ.mem i)
    rwa [(Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq] at h2
  have hI : Integrable (M.rho W N a (3 ^ R.g) D) M.ν := by
    rw [hρ]
    exact (integrable_finsetSum _ fun i _ => hint (ψ i)).div_const _
  refine ⟨?_, fun y => ?_, hI, ?_, ?_⟩
  · rw [hρ]
    exact (Finset.measurable_sum _ fun i _ => occ_measurable W B (ψ i)).div_const _
  · obtain ⟨h1, h2⟩ := rho_bounds hG (evalVec_isEval B y)
    have h3 := (Hn R M hM3 a y _ (evalVec_isEval B y)).2
    exact ⟨h1, by linarith⟩
  · have h1 : ∀ i, ∫ y, ‖W.a (evalVec B y) (ψ i)‖ ^ 2 ∂M.ν = N := fun i => by
      have h2 := (count_integral W B (ψ i) univ).symm.trans (count_univ B (hmem i))
      rw [setIntegral_univ, hψ.orth.norm_eq_one, one_pow, mul_one] at h2
      exact_mod_cast h2
    rw [hρ, integral_div, integral_finsetSum _ fun i _ => hint (ψ i)]
    simp only [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  · intro n e Z φ hφ hφ1
    have h1 := count_integral W (basisOf e) φ Z
    have h2 : M.count W Z (basisOf e).e = M.count W Z fun i => (e i : M.Space) := rfl
    rw [← h2, h1, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    have h3 : ∀ y, W.a (evalVec (basisOf e) y) φ = W.a (evalVec B y) φ := fun y => by
      rw [eval_unique (evalVec_isEval (basisOf e) y) (evalVec_isEval B y)]
    simp only [h3]
    rw [← integral_sub (hint φ).restrict hI.restrict]
    refine (set_le M hC₁ m fun y _ => ?_).trans (div_mono M (by linarith) m)
    have h4 := occ_expect (Hs M ((le_max_left _ _).trans hM) N hN F W a D hD y _ (evalVec_isEval B y)) hφ
    rwa [hφ1, one_pow, mul_one, mul_one] at h4

/-! ### The complement of a disc -/

/-- An annulus in the plane is connected. -/
theorem annulus_preconnected {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    IsPreconnected {z : ℂ | r < ‖z‖ ∧ ‖z‖ < s} := by
  have h1 : IsPreconnected (Ioo r s ×ˢ (univ : Set ℝ)) := isPreconnected_Ioo.prod isPreconnected_univ
  have h2 := h1.image (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I))
    (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)).continuousOn
  convert h2 using 1
  ext z
  constructor
  · rintro ⟨h3, h4⟩
    exact ⟨(‖z‖, arg z), ⟨⟨h3, h4⟩, mem_univ _⟩, norm_mul_exp_arg_mul_I z⟩
  · rintro ⟨⟨ρ, θ⟩, ⟨⟨h3, h4⟩, -⟩, rfl⟩
    have h5 : ‖(ρ : ℂ) * exp (θ * I)‖ = ρ := by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (hr.trans h3.le)]
    exact ⟨h3.trans_eq h5.symm, h5.trans_lt h4⟩

section Disc

variable {X : Type} [TopologicalSpace X] {χ : OpenPartialHomeomorph X ℂ}

theorem disc_compact (hdisc : χ.target = Metric.ball 0 1) {r : ℝ} (hr1 : r < 1) :
    IsCompact (χ.symm '' Metric.closedBall 0 r) := by
  refine (isCompact_closedBall _ _).image_of_continuousOn (χ.continuousOn_symm.mono ?_)
  rw [hdisc]
  exact Metric.closedBall_subset_ball hr1

theorem disc_open (hdisc : χ.target = Metric.ball 0 1) {r : ℝ} (hr1 : r ≤ 1) :
    IsOpen (χ.symm '' Metric.ball 0 r) := by
  refine χ.symm.isOpen_image_of_subset_source Metric.isOpen_ball ?_
  change _ ⊆ χ.target
  rw [hdisc]
  exact Metric.ball_subset_ball hr1

/-- Points of a disc and the coordinate. -/
theorem mem_disc (hdisc : χ.target = Metric.ball 0 1) {S : Set ℂ} (hS : S ⊆ Metric.ball 0 1) {x : X} :
    x ∈ χ.symm '' S ↔ x ∈ χ.source ∧ χ x ∈ S := by
  rw [← hdisc] at hS
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨χ.map_target (hS hz), by rwa [χ.right_inv (hS hz)]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨χ x, h2, χ.left_inv h1⟩

/-- **The complement of a closed coordinate disc** in a connected surface is connected. -/
theorem compl_disc_preconnected [T2Space X] [PreconnectedSpace X] (hdisc : χ.target = Metric.ball 0 1) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) : IsPreconnected (χ.symm '' Metric.closedBall 0 r)ᶜ := by
  set B := χ.symm '' Metric.closedBall 0 r with hB
  have hBm : ∀ x, x ∈ B ↔ x ∈ χ.source ∧ χ x ∈ Metric.closedBall 0 r := fun x =>
    mem_disc hdisc (Metric.closedBall_subset_ball hr1)
  have hBc : IsClosed B := (disc_compact hdisc hr1).isClosed
  set An := χ.symm '' {z | r < ‖z‖ ∧ ‖z‖ < 1} with hAn
  have hAt : {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} ⊆ Metric.ball 0 1 := fun z hz => mem_ball_zero_iff.2 hz.2
  have hAm : ∀ x, x ∈ An ↔ x ∈ χ.source ∧ (r < ‖χ x‖ ∧ ‖χ x‖ < 1) := fun x => mem_disc hdisc hAt
  have hApre : IsPreconnected An :=
    (annulus_preconnected hr 1).image _ (χ.continuousOn_symm.mono (hdisc ▸ hAt))
  have hAB : An ⊆ Bᶜ := fun x hx hxB =>
    absurd (mem_closedBall_zero_iff.1 ((hBm x).1 hxB).2) (not_le.2 ((hAm x).1 hx).2.1)
  have hsA : ∀ x ∈ χ.source, x ∉ B → x ∈ An := fun x hx hxB => by
    have h1 := χ.map_source hx
    rw [hdisc, mem_ball_zero_iff] at h1
    exact (hAm x).2 ⟨hx, not_le.1 fun h => hxB ((hBm x).2 ⟨hx, mem_closedBall_zero_iff.2 h⟩), h1⟩
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → Bᶜ ⊆ u ∪ v → Bᶜ ∩ (u ∩ v) = ∅ → An ⊆ u →
      Bᶜ ⊆ u := by
    intro u v hu hv hc hd hA
    have hd' : ∀ x, x ∉ B → x ∈ u → x ∉ v := fun x h1 h2 h3 => by
      have h4 : x ∈ Bᶜ ∩ (u ∩ v) := ⟨h1, h2, h3⟩
      rw [hd] at h4
      exact h4
    have h2 : (Bᶜ ∩ v)ᶜ = (Bᶜ ∩ u) ∪ χ.source := by
      ext x
      constructor
      · intro hx
        by_cases hxB : x ∈ B
        · exact Or.inr ((hBm x).1 hxB).1
        · exact Or.inl ⟨hxB, (hc hxB).resolve_right fun h => hx ⟨hxB, h⟩⟩
      · rintro (⟨h3, h4⟩ | h3) ⟨h5, h6⟩
        · exact hd' x h5 h4 h6
        · exact hd' x h5 (hA (hsA x h3 h5)) h6
    have h3 : IsClopen (Bᶜ ∩ v) :=
      ⟨⟨by rw [h2]; exact (hBc.isOpen_compl.inter hu).union χ.open_source⟩, hBc.isOpen_compl.inter hv⟩
    rcases isClopen_iff.1 h3 with h4 | h4
    · intro x hx
      refine (hc hx).resolve_right fun h => ?_
      have h5 : x ∈ Bᶜ ∩ v := ⟨hx, h⟩
      rw [h4] at h5
      exact h5
    · exfalso
      have h5 : χ.symm 0 ∈ Bᶜ ∩ v := by rw [h4]; exact mem_univ _
      exact h5.1 ⟨0, Metric.mem_closedBall_self hr, rfl⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hc hd
  rcases isPreconnected_iff_subset_of_disjoint.1 hApre u v hu hv (hAB.trans hc)
    (subset_eq_empty (inter_subset_inter_left _ hAB) hd) with h | h
  · exact Or.inl (key u v hu hv hc hd h)
  · exact Or.inr (key v u hv hu (union_comm u v ▸ hc) (inter_comm u v ▸ hd) h)

end Disc

/-- **A small disc** around a point: it avoids a closed set and has a small area. -/
theorem exists_small_disc (R : RefSurface) {ε : ℝ} (hε : 0 < ε) {S : Set R.X} (hS : IsClosed S) {p : R.X}
    (hp : p ∉ S) :
    ∃ (χ : OpenPartialHomeomorph R.X ℂ) (r : ℝ), HolChart χ ∧ χ.target = Metric.ball 0 1 ∧
      p ∈ χ.source ∧ χ p = 0 ∧ 0 < r ∧ r < 1 ∧ (∀ x ∈ χ.symm '' Metric.closedBall 0 r, x ∉ S) ∧
      R.area.real (χ.symm '' Metric.closedBall 0 r) ≤ ε := by
  obtain ⟨χ, hχ, hdisc, hps, hp0⟩ := exists_disc p
  have hfin : IsFiniteMeasure R.area := R.h.finite_area R.isArea
  have h0t : (0 : ℂ) ∈ χ.target := by rw [hdisc]; exact Metric.mem_ball_self one_pos
  have hs0 : χ.symm 0 = p := by rw [← hp0, χ.left_inv hps]
  -- a radius for the first condition
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 (χ.isOpen_inter_preimage_symm hS.isOpen_compl) 0
    ⟨h0t, by rw [mem_preimage, hs0]; exact hp⟩
  let T : ℕ → Set R.X := fun n => χ.symm '' Metric.closedBall 0 (1 / ((n : ℝ) + 2))
  have hrad : ∀ n : ℕ, 1 / ((n : ℝ) + 2) < 1 := fun n => by
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hanti : Antitone T := fun n n' h => by
    refine image_mono (Metric.closedBall_subset_closedBall ?_)
    have : (n : ℝ) ≤ n' := by exact_mod_cast h
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hinter : ⋂ n, T n = {p} := by
    ext x
    rw [mem_iInter, mem_singleton_iff]
    constructor
    · intro hx
      have h1 : ∀ n : ℕ, x ∈ χ.source ∧ χ x ∈ Metric.closedBall (0 : ℂ) (1 / ((n : ℝ) + 2)) := fun (n : ℕ) =>
        (mem_disc hdisc (Metric.closedBall_subset_ball (hrad n))).1 (hx n)
      have h2 : ‖χ x‖ ≤ 0 := by
        have h3 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
          (tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
        exact ge_of_tendsto' h3 fun n => mem_closedBall_zero_iff.1 (h1 n).2
      rw [← hs0, ← norm_le_zero_iff.1 h2, χ.left_inv (h1 0).1]
    · rintro rfl n
      exact ⟨0, Metric.mem_closedBall_self (by positivity), hs0⟩
  have hlim : Filter.Tendsto (R.area ∘ T) Filter.atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := R.area) (s := T)
      (fun n => (disc_compact hdisc (hrad n)).isClosed.measurableSet.nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rwa [hinter, Ranks.area_singleton R.isArea p] at h1
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, R.area (T n) < ENNReal.ofReal ε :=
    hlim.eventually_lt_const (ENNReal.ofReal_pos.2 hε)
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, 1 / ((n : ℝ) + 2) < ρ :=
    (tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)).eventually_lt_const hρ
  obtain ⟨n, h3, h4⟩ := (h1.and h2).exists
  refine ⟨χ, 1 / ((n : ℝ) + 2), hχ, hdisc, hps, hp0, by positivity, hrad n, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hsub (Metric.closedBall_subset_ball h4 hz)).2
  · exact ENNReal.toReal_le_of_le_ofReal hε.le h3.le

/-! ### Moving a remote pin -/

/-- The smooth step has a bounded derivative. -/
theorem step_bound : ∃ b : ℝ, 0 < b ∧ ∀ s, |deriv Real.smoothTransition s| ≤ b := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|b| + 1, by positivity, fun s => ?_⟩
  by_cases h : s ∈ Icc (0 : ℝ) 1
  · have := hb s h
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self b]
  · have h1 : deriv Real.smoothTransition s = 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at h
      rcases h with h | h
      · have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [gt_mem_nhds h] with u hu
          exact Real.smoothTransition.zero_of_nonpos hu.le
        rw [this.deriv_eq, deriv_const]
      · have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 := by
          filter_upwards [lt_mem_nhds h] with u hu
          exact Real.smoothTransition.one_of_one_le hu.le
        rw [this.deriv_eq, deriv_const]
    rw [h1, abs_zero]
    positivity

/-- The densities for two frames whose expectations are close. -/
theorem rho_sub_le {R : RefSurface} {A : ℝ} {M : MagLine R A} {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F} {a : closedForms R.X} {y : R.X}
    {N : ℕ} {D D' : R.X →₀ ℕ} {e : M.Space} {ψ φ : Fin (3 ^ R.g) → F}
    (ht : ∀ T : F →L[ℂ] F, M.tr W a D N T = ∑ i, ⟪ψ i, T (ψ i)⟫_ℂ)
    (ht' : ∀ T : F →L[ℂ] F, M.tr W a D' N T = ∑ i, ⟪φ i, T (φ i)⟫_ℂ) (he : M.IsEval a y e) {ε : ℝ}
    (h : ∀ i, ‖⟪φ i, (W.cr e * W.a e) (φ i)⟫_ℂ - ⟪ψ i, (W.cr e * W.a e) (ψ i)⟫_ℂ‖ ≤ ε) :
    |M.rho W N a (3 ^ R.g) D' y - M.rho W N a (3 ^ R.g) D y| ≤ ε := by
  rw [rho_frame ht he, rho_frame ht' he, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 3 ^ R.g), div_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (3 ^ R.g), ε := Finset.sum_le_sum fun i _ => by
        have h1 := h i
        rwa [inner_occ, inner_occ, ← ofReal_sub, norm_real, Real.norm_eq_abs] at h1
    _ = ε * 3 ^ R.g := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        push_cast
        rfl

/-- **Small moves of one pin**: near a point `p` off the compact set `K'` all positions of the pin give the
same density on `K'`. -/
theorem swap_local (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    {K' : Set R.X} (hK' : IsCompact K') {p : R.X} (hp : p ∉ K') (m : ℕ) :
    ∃ U ∈ 𝓝 p, ∃ C : ℝ, 0 ≤ C ∧ Ev R A (k + 1) fun M N F _ _ _ W a => ∀ Z : R.X →₀ ℕ, Z.degree = k →
      ∀ q ∈ U, ∀ q' ∈ U, ∀ y ∈ K', |M.rho W N a (3 ^ R.g) (Finsupp.single q' 1 + Z) y -
        M.rho W N a (3 ^ R.g) (Finsupp.single q 1 + Z) y| ≤ C / M.L ^ m := by
  obtain ⟨χ, hχ, hdisc, hps, hp0⟩ := exists_disc p
  obtain ⟨b, hb0, hb⟩ := step_bound
  have h0t : (0 : ℂ) ∈ χ.target := by rw [hdisc]; exact Metric.mem_ball_self one_pos
  have hs0 : χ.symm 0 = p := by rw [← hp0, χ.left_inv hps]
  obtain ⟨ρ₀, hρ₀, hsub⟩ := Metric.isOpen_iff.1 (χ.isOpen_inter_preimage_symm hK'.isClosed.isOpen_compl) 0
    ⟨h0t, by rw [mem_preimage, hs0]; exact hp⟩
  set ρ : ℝ := min (ρ₀ / 2) (1 / (2 * b)) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ < ρ₀ := (min_le_left _ _).trans_lt (by linarith)
  have hρb : b * (2 * ρ) ≤ 1 := by
    have h1 : ρ ≤ 1 / (2 * b) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hKsub : Metric.closedBall (0 : ℂ) ρ ⊆ χ.target ∩ χ.symm ⁻¹' K'ᶜ :=
    (Metric.closedBall_subset_ball hρ1).trans hsub
  have hKt : Metric.closedBall (0 : ℂ) ρ ⊆ χ.target := fun z hz => (hKsub hz).1
  have hK := isCompact_closedBall (0 : ℂ) ρ
  obtain ⟨κ, -, Hnet⟩ := exists_surfNet A
  obtain ⟨L₁, Cp, hL₁, Hpin⟩ := exists_pinGen F2 R A κ k χ hχ _ hK hKt
  obtain ⟨L₂, Hsm⟩ := plot_smooth F2 R A (k + 1)
  obtain ⟨Co, L₃, hL₃, Hocc⟩ := occ_local F2 R A κ
  obtain ⟨L₄, Hr⟩ := rankStatement KZ R A (k + 1)
  obtain ⟨c₀, hc₀, Hc⟩ := MagLine.dist_lower R A K' (χ.symm '' Metric.closedBall 0 ρ) hK'
    (hK.image_of_continuousOn (χ.continuousOn_symm.mono hKt)) (by
      rw [Set.disjoint_left]
      rintro _ hx ⟨z, hz, rfl⟩
      exact (hKsub hz).2 hx)
  refine ⟨χ.source ∩ χ ⁻¹' Metric.ball 0 ρ, (χ.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
    ⟨hps, by rw [mem_preimage, hp0]; exact Metric.mem_ball_self hρ⟩,
    Net.commConst Co Cp (m + 1) * (2 / c₀) ^ (m + 1),
    mul_nonneg (Net.commConst_nonneg _ _ _) (by positivity),
    max (max L₁ L₂) (max (max L₃ L₄) (2 / c₀)), ?_⟩
  intro M hM N hN F _ _ _ W a Z hZ q hq q' hq' y hy
  have hMa := (le_max_left _ _).trans hM
  have hMb := (le_max_right _ _).trans hM
  have hM1 : L₁ ≤ M.L := (le_max_left _ _).trans hMa
  have hM2 : L₂ ≤ M.L := (le_max_right _ _).trans hMa
  have hM3 : L₃ ≤ M.L := ((le_max_left _ _).trans (le_max_left _ _)).trans hMb
  have hM4 : L₄ ≤ M.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hMb
  have hL := M.L_pos
  have hcL : 2 ≤ c₀ * M.L := by
    have := (le_max_right _ _).trans hMb
    rwa [div_le_iff₀ hc₀, mul_comm] at this
  obtain ⟨Λ⟩ := Hnet R M (hL₁.trans hM1) F W
  obtain ⟨e, he⟩ := exists_eval M a y
  -- the path of the pin
  have hζ₀ : χ q ∈ Metric.closedBall (0 : ℂ) ρ := Metric.ball_subset_closedBall hq.2
  have hζ₁ : χ q' ∈ Metric.closedBall (0 : ℂ) ρ := Metric.ball_subset_closedBall hq'.2
  let γ : ℝ → ℂ := fun s => χ q + Real.smoothTransition s • (χ q' - χ q)
  have hγK : ∀ s, γ s ∈ Metric.closedBall (0 : ℂ) ρ := fun s =>
    (convex_closedBall (0 : ℂ) ρ).add_smul_sub_mem hζ₀ hζ₁
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hγs : ContDiff ℝ ∞ γ := contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
  let γ' : ℝ → ℂ := fun s => deriv Real.smoothTransition s • (χ q' - χ q)
  have hγ' : ∀ s, HasDerivAt γ (γ' s) s := fun s =>
    (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) s).hasDerivAt.smul_const
      (χ q' - χ q)).const_add (χ q)
  have hγn : ∀ s, ‖γ' s‖ ≤ 1 := fun s => by
    have h1 : ‖χ q' - χ q‖ ≤ 2 * ρ := by
      have h2 := mem_closedBall_zero_iff.1 hζ₀
      have h3 := mem_closedBall_zero_iff.1 hζ₁
      exact (norm_sub_le _ _).trans (by linarith)
    refine (norm_smul _ _).trans_le (le_trans ?_ hρb)
    exact mul_le_mul (hb s) h1 (norm_nonneg _) hb0.le
  -- the projections along the path
  let Q : ℂ → F →L[ℂ] F := fun ζ => M.P W a (Finsupp.single (χ.symm ζ) 1 + Z) N
  have hQ : ContDiffOn ℝ ∞ Q χ.target := by
    have h3 := Hsm M hM2 F W N a 0 1 (fun i => i.elim0) (fun _ => χ) (fun _ => hχ) Z (by omega)
    have h4 : ContDiff ℝ ∞ fun z : ℂ => ((0, fun _ => z) : (Fin 0 → ℝ) × (Fin 1 → ℂ)) :=
      contDiff_const.prodMk (contDiff_pi.2 fun _ => contDiff_id)
    refine (h3.comp h4.contDiffOn fun z hz => ⟨mem_univ _, fun _ _ => hz⟩).congr fun z _ => ?_
    simp [Q, LineData.plot, divisor]
  have hQat : ∀ s, ContDiffAt ℝ ∞ Q (γ s) := fun s =>
    hQ.contDiffAt (χ.open_target.mem_nhds (hKt (hγK s)))
  choose T hT using fun (ζ : ℂ) (hζ : ζ ∈ Metric.closedBall (0 : ℂ) ρ) => Hpin M hM1 F W Λ a Z hZ ζ hζ
  let K : ℝ → F →L[ℂ] F := fun s => T (γ s) (hγK s) (γ' s)
  have hKs : ∀ s, IsSelfAdjoint (K s) := fun s => (hT (γ s) (hγK s) (γ' s) (hγn s)).1
  have hKl : ∀ s, Λ.Local Cp (Λ.cell (χ.symm (γ s))) M.L (K s) := fun s =>
    (hT (γ s) (hγK s) (γ' s) (hγn s)).2.1
  have hK0 : ∀ s, Q (γ s) * K s * Q (γ s) = 0 := fun s => ((hT (γ s) (hγK s) (γ' s) (hγn s)).2.2 N).1
  have hKd : ∀ s, HasDerivAt (fun s => Q (γ s)) (I • (K s * Q (γ s) - Q (γ s) * K s)) s := fun s => by
    have h1 := ((hQat s).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hγ' s)
    rw [((hT (γ s) (hγK s) (γ' s) (hγn s)).2.2 N).2] at h1
    exact h1
  have hproj : ∀ s, IsStarProjection (Q (γ s)) := fun s => FluxCurv.P_proj M.toLineData W a _ N
  have hdeg : ∀ x : R.X, (Finsupp.single x 1 + Z).degree = k + 1 := fun x => by
    rw [map_add, Finsupp.degree_single, hZ, add_comm]
  have hG : ∀ x : R.X, Module.finrank ℂ (M.ground W a (Finsupp.single x 1 + Z) N) = 3 ^ R.g := fun x =>
    Hr M hM4 N hN F W a _ (hdeg x)
  have hγ0 : χ.symm (γ 0) = q := by
    simp only [γ, Real.smoothTransition.zero, zero_smul, add_zero]
    exact χ.left_inv hq.1
  have hγ1 : χ.symm (γ 1) = q' := by
    simp only [γ, Real.smoothTransition.one, one_smul, add_sub_cancel]
    exact χ.left_inv hq'.1
  have hQ0 : Q (γ 0) = M.P W a (Finsupp.single q 1 + Z) N := by simp only [Q, hγ0]
  have hQ1 : Q (γ 1) = M.P W a (Finsupp.single q' 1 + Z) N := by simp only [Q, hγ1]
  obtain ⟨ψ, hψ, ht⟩ := exists_frame (hG q)
  obtain ⟨φ, ho, hm, H⟩ := FluxCurv.exists_transport (p := fun s => Q (γ s)) hproj
    (contDiff_iff_contDiffAt.2 fun s => (hQat s).comp s hγs.contDiffAt) hKs hKd hK0 hψ.orth
    (fun i => by rw [hQ0]; exact hψ.mem i)
  obtain ⟨-, ht'⟩ := FluxCurv.frame_of_mem (by positivity) (hG q') ho
    (fun i => by have := hm i; rwa [hQ1] at this)
  refine rho_sub_le ht ht' he fun i => H _ _ (fun s => ?_) i i
  refine (far_comm Λ zero_le_one hL.le hc₀ hcL (Hc M y hy _ (mem_image_of_mem _ (hγK s)))
    (Hocc M hM3 F W Λ a y e he) (hKl s) (m + 1)).trans_eq ?_
  rw [one_mul, pow_succ M.L]
  field_simp

/-- The bound for two positions of one pin on `K'`. -/
def Swap (R : RefSurface) (A : ℝ) (k : ℕ) (K' : Set R.X) (m : ℕ) (S S' : Set R.X) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ Ev R A (k + 1) fun M N F _ _ _ W a => ∀ Z : R.X →₀ ℕ, Z.degree = k →
    ∀ q ∈ S, ∀ q' ∈ S', ∀ y ∈ K', |M.rho W N a (3 ^ R.g) (Finsupp.single q' 1 + Z) y -
      M.rho W N a (3 ^ R.g) (Finsupp.single q 1 + Z) y| ≤ C / M.L ^ m

theorem Swap.symm {R : RefSurface} {A : ℝ} {k : ℕ} {K' : Set R.X} {m : ℕ} {S S' : Set R.X}
    (h : Swap R A k K' m S S') : Swap R A k K' m S' S := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, h.mono fun M N F _ _ _ W a H Z hZ q hq q' hq' y hy => ?_⟩
  rw [abs_sub_comm]
  exact H Z hZ q' hq' q hq y hy

theorem Swap.trans {R : RefSurface} {A : ℝ} {k : ℕ} {K' : Set R.X} {m : ℕ} {S S' : Set R.X} {p : R.X}
    (h : Swap R A k K' m S {p}) (h' : Swap R A k K' m {p} S') : Swap R A k K' m S S' := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', h'⟩ := h'
  refine ⟨C + C', by positivity, (h.and h').mono fun M N F _ _ _ W a H Z hZ q hq q' hq' y hy => ?_⟩
  have h1 := H.1 Z hZ q hq p rfl y hy
  have h2 := H.2 Z hZ p rfl q' hq' y hy
  rw [add_div]
  have h3 := abs_add_le (M.rho W N a (3 ^ R.g) (Finsupp.single q' 1 + Z) y -
    M.rho W N a (3 ^ R.g) (Finsupp.single p 1 + Z) y) (M.rho W N a (3 ^ R.g) (Finsupp.single p 1 + Z) y -
      M.rho W N a (3 ^ R.g) (Finsupp.single q 1 + Z) y)
  rw [sub_add_sub_cancel] at h3
  linarith

theorem Swap.mono {R : RefSurface} {A : ℝ} {k : ℕ} {K' : Set R.X} {m : ℕ} {S S' T T' : Set R.X}
    (h : Swap R A k K' m S S') (hS : T ⊆ S) (hS' : T' ⊆ S') : Swap R A k K' m T T' := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, h.mono fun M N F _ _ _ W a H Z hZ q hq q' hq' y hy =>
    H Z hZ q (hS hq) q' (hS' hq') y hy⟩

/-- Two positions in a connected open set off `K'`. -/
theorem swap_pair (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    {K' : Set R.X} (hK' : IsCompact K') {O : Set R.X} (hO : IsPreconnected O)
    (hd : ∀ x ∈ O, x ∉ K') (m : ℕ) {q q' : R.X} (hq : q ∈ O) (hq' : q' ∈ O) :
    Swap R A k K' m {q} {q'} := by
  refine hO.induction₂ (fun q q' => Swap R A k K' m {q} {q'}) (fun x hx => ?_)
    (fun x y z _ _ _ h h' => h.trans h') (fun x y _ _ h => h.symm) hq hq'
  obtain ⟨U, hU, C, hC, h⟩ := swap_local F2 KZ R A k hK' (hd x hx) m
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU] with y hy
  exact Swap.mono (S := U) (S' := U) ⟨C, hC, h⟩ (singleton_subset_iff.2 (mem_of_mem_nhds hU))
    (singleton_subset_iff.2 hy)

/-- All positions in a compact part of a connected open set off `K'`. -/
theorem swap_compact (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    {K' : Set R.X} (hK' : IsCompact K') {O S : Set R.X} (hO : IsPreconnected O)
    (hd : ∀ x ∈ O, x ∉ K') (hS : IsCompact S) (hSO : S ⊆ O) (m : ℕ) : Swap R A k K' m S S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨0, le_rfl, 0, fun M _ N _ F _ _ _ W a Z _ q hq => absurd hq (notMem_empty q)⟩
  have h1 : Swap R A k K' m S {p} := by
    refine hS.induction_on (p := fun s => Swap R A k K' m s {p}) ?_ (fun s t hst h => h.mono hst le_rfl)
      ?_ ?_
    · exact ⟨0, le_rfl, 0, fun M _ N _ F _ _ _ W a Z _ q hq => absurd hq (notMem_empty q)⟩
    · rintro s t ⟨C, hC, h⟩ ⟨C', hC', h'⟩
      refine ⟨C + C', by positivity, (h.and h').mono fun M N F _ _ _ W a H Z hZ q hq q' hq' y hy => ?_⟩
      rcases hq with hq | hq
      · exact (H.1 Z hZ q hq q' hq' y hy).trans (div_mono M (by linarith) m)
      · exact (H.2 Z hZ q hq q' hq' y hy).trans (div_mono M (by linarith) m)
    · intro x hx
      obtain ⟨U, hU, C, hC, h⟩ := swap_local F2 KZ R A k hK' (hd x (hSO hx)) m
      refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, ?_⟩
      have h2 : Swap R A k K' m U {x} := Swap.mono (S := U) (S' := U) ⟨C, hC, h⟩ le_rfl
        (singleton_subset_iff.2 (mem_of_mem_nhds hU))
      exact h2.trans (swap_pair F2 KZ R A k hK' hO hd m (hSO hx) (hSO hp))
  exact h1.trans h1.symm

/-- One pin of a divisor. -/
theorem exists_split {X : Type} {j : ℕ} {E : X →₀ ℕ} (hE : E.degree = j + 1) :
    ∃ (q : X) (E₁ : X →₀ ℕ), q ∈ E.support ∧ E = Finsupp.single q 1 + E₁ ∧ E₁.degree = j ∧
      E₁.support ⊆ E.support := by
  classical
  have h0 : E ≠ 0 := fun h => by rw [h, map_zero] at hE; omega
  obtain ⟨q, hq⟩ := Finsupp.support_nonempty_iff.2 h0
  have h1 : Finsupp.single q 1 ≤ E := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hq)
  have h2 : Finsupp.single q 1 + (E - Finsupp.single q 1) = E := add_tsub_cancel_of_le h1
  refine ⟨q, E - Finsupp.single q 1, hq, h2.symm, ?_, ?_⟩
  · have h3 := congrArg Finsupp.degree h2
    rw [map_add, Finsupp.degree_single, hE] at h3
    omega
  · intro x hx
    rw [Finsupp.mem_support_iff] at hx ⊢
    intro h3
    apply hx
    rw [Finsupp.tsub_apply, h3, Nat.zero_sub]

/-- **Moving any number of pins** in `S` does not change the density on `K'`. -/
theorem swap_many (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    {K' : Set R.X} (hK' : IsCompact K') {O S : Set R.X} (hO : IsPreconnected O)
    (hd : ∀ x ∈ O, x ∉ K') (hS : IsCompact S) (hSO : S ⊆ O) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      Ev R A k fun M N F _ _ _ W a => ∀ Y E E' : R.X →₀ ℕ, (Y + E).degree = k → (Y + E').degree = k →
        (∀ q ∈ E.support, q ∈ S) → (∀ q ∈ E'.support, q ∈ S) → ∀ y ∈ K',
          |M.rho W N a (3 ^ R.g) (Y + E) y - M.rho W N a (3 ^ R.g) (Y + E') y| ≤ C / M.L ^ m := by
  cases k with
  | zero =>
    refine ⟨0, le_rfl, 0, fun M _ N _ F _ _ _ W a Y E E' h h' _ _ y _ => ?_⟩
    rw [(Finsupp.degree_eq_zero_iff _).1 h, (Finsupp.degree_eq_zero_iff _).1 h', sub_self, abs_zero,
      zero_div]
  | succ k =>
    obtain ⟨C, hC, L₀, H⟩ := swap_compact F2 KZ R A k hK' hO hd hS hSO m
    refine ⟨(k + 1 : ℕ) * C, by positivity, L₀, fun M hM N hN F _ _ _ W a => ?_⟩
    have hL := M.L_pos
    have key : ∀ (j : ℕ) (Y E E' : R.X →₀ ℕ), Y.degree + j = k + 1 → E.degree = j → E'.degree = j →
        (∀ q ∈ E.support, q ∈ S) → (∀ q ∈ E'.support, q ∈ S) → ∀ y ∈ K',
          |M.rho W N a (3 ^ R.g) (Y + E) y - M.rho W N a (3 ^ R.g) (Y + E') y| ≤ j * (C / M.L ^ m) := by
      intro j
      induction j with
      | zero =>
        intro Y E E' _ h h' _ _ y _
        rw [(Finsupp.degree_eq_zero_iff _).1 h, (Finsupp.degree_eq_zero_iff _).1 h', sub_self, abs_zero]
        simp
      | succ j ih =>
        intro Y E E' hY h h' hES hES' y hy
        obtain ⟨q, E₁, hq, rfl, h1, h2⟩ := exists_split h
        obtain ⟨q', E₁', hq', rfl, h1', h2'⟩ := exists_split h'
        have h3 := H M hM N hN F W a (Y + E₁) (by rw [map_add, h1]; omega) q' (hES' _ hq') q (hES _ hq) y hy
        have h4 := ih (Finsupp.single q' 1 + Y) E₁ E₁' (by rw [map_add, Finsupp.degree_single]; omega) h1 h1'
          (fun x hx => hES x (h2 hx)) (fun x hx => hES' x (h2' hx)) y hy
        have e1 : Y + (Finsupp.single q 1 + E₁) = Finsupp.single q 1 + (Y + E₁) := by abel
        have e2 : Y + (Finsupp.single q' 1 + E₁') = Finsupp.single q' 1 + Y + E₁' := by abel
        have e3 : Finsupp.single q' 1 + (Y + E₁) = Finsupp.single q' 1 + Y + E₁ := by abel
        rw [e3] at h3
        rw [e1, e2]
        have h5 := abs_sub_le (M.rho W N a (3 ^ R.g) (Finsupp.single q 1 + (Y + E₁)) y)
          (M.rho W N a (3 ^ R.g) (Finsupp.single q' 1 + Y + E₁) y)
          (M.rho W N a (3 ^ R.g) (Finsupp.single q' 1 + Y + E₁') y)
        push_cast
        linarith
    intro Y E E' h h' hES hES' y hy
    rw [map_add] at h h'
    refine (key E.degree Y E E' h rfl (by omega) hES hES' y hy).trans ?_
    rw [← mul_div_assoc]
    refine div_mono M (mul_le_mul_of_nonneg_right ?_ hC) m
    exact_mod_cast (by omega : E.degree ≤ k + 1)

/-- **Neutral clustering**, the main estimate. -/
theorem remote (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    {χ : OpenPartialHomeomorph R.X ℂ} (hdisc : χ.target = Metric.ball 0 1) {r r' : ℝ} (hr : 0 < r)
    (hrr : r < r') (hr' : r' < 1) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      Ev R A k fun M N F _ _ _ W a => ∀ Y E E' : R.X →₀ ℕ, (Y + E).degree = k → (Y + E').degree = k →
        (∀ q ∈ E.support, q ∉ χ.symm '' Metric.ball 0 r') →
        (∀ q ∈ E'.support, q ∉ χ.symm '' Metric.ball 0 r') → ∀ y ∈ χ.symm '' Metric.closedBall 0 r,
          |M.rho W N a (3 ^ R.g) (Y + E) y - M.rho W N a (3 ^ R.g) (Y + E') y| ≤ C / M.L ^ m := by
  exact swap_many F2 KZ R A k (disc_compact hdisc (hrr.trans hr'))
    (O := (χ.symm '' Metric.closedBall 0 ((r + r') / 2))ᶜ) (S := (χ.symm '' Metric.ball 0 r')ᶜ)
    (compl_disc_preconnected hdisc (by linarith) (by linarith))
    (fun x hx h => hx (image_mono (Metric.closedBall_subset_closedBall (by linarith)) h))
    (disc_open hdisc hr'.le).isClosed_compl.isCompact
    (compl_subset_compl.2 (image_mono (Metric.closedBall_subset_ball (by linarith)))) m

/-- **Remote pins**, for any two disjoint compact sets. -/
theorem remote_compact (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    {Q S : Set R.X} (hQ : IsCompact Q) (hS : IsCompact S) (hd : Disjoint Q S) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      Ev R A k fun M N F _ _ _ W a => ∀ Y E E' : R.X →₀ ℕ, (Y + E).degree = k → (Y + E').degree = k →
        (∀ q ∈ E.support, q ∈ S) → (∀ q ∈ E'.support, q ∈ S) → ∀ y ∈ Q,
          |M.rho W N a (3 ^ R.g) (Y + E) y - M.rho W N a (3 ^ R.g) (Y + E') y| ≤ C / M.L ^ m := by
  refine hQ.induction_on (p := fun T => ∃ C : ℝ, 0 ≤ C ∧
      Ev R A k fun M N F _ _ _ W a => ∀ Y E E' : R.X →₀ ℕ, (Y + E).degree = k → (Y + E').degree = k →
        (∀ q ∈ E.support, q ∈ S) → (∀ q ∈ E'.support, q ∈ S) → ∀ y ∈ T,
          |M.rho W N a (3 ^ R.g) (Y + E) y - M.rho W N a (3 ^ R.g) (Y + E') y| ≤ C / M.L ^ m) ?_ ?_ ?_ ?_
  · exact ⟨0, le_rfl, 0, fun M _ N _ F _ _ _ W a Y E E' _ _ _ _ y hy => absurd hy (notMem_empty y)⟩
  · rintro s t hst ⟨C, hC, h⟩
    exact ⟨C, hC, h.mono fun M N F _ _ _ W a H Y E E' h1 h2 h3 h4 y hy => H Y E E' h1 h2 h3 h4 y (hst hy)⟩
  · rintro s t ⟨C, hC, h⟩ ⟨C', hC', h'⟩
    refine ⟨C + C', by positivity, (h.and h').mono fun M N F _ _ _ W a H Y E E' h1 h2 h3 h4 y hy => ?_⟩
    rcases hy with hy | hy
    · exact (H.1 Y E E' h1 h2 h3 h4 y hy).trans (div_mono M (by linarith) m)
    · exact (H.2 Y E E' h1 h2 h3 h4 y hy).trans (div_mono M (by linarith) m)
  · intro p hp
    obtain ⟨χ, r, -, hdisc, hps, hp0, hr0, hr1, hoff, -⟩ :=
      exists_small_disc R one_pos hS.isClosed (Set.disjoint_left.1 hd hp)
    obtain ⟨C, hC, h⟩ := remote F2 KZ R A k hdisc (r := r / 2) (r' := r) (by linarith) (by linarith) hr1 m
    have hoff' : ∀ q ∈ S, q ∉ χ.symm '' Metric.ball 0 r := fun q hq h =>
      hoff q (image_mono Metric.ball_subset_closedBall h) hq
    refine ⟨χ.symm '' Metric.closedBall 0 (r / 2), mem_nhdsWithin_of_mem_nhds ?_, C, hC,
      h.mono fun M N F _ _ _ W a H Y E E' h1 h2 h3 h4 y hy => H Y E E' h1 h2
        (fun q hq => hoff' q (h3 q hq)) (fun q hq => hoff' q (h4 q hq)) y hy⟩
    refine Filter.mem_of_superset ((disc_open hdisc (r := r / 2) (by linarith)).mem_nhds ?_)
      (image_mono Metric.ball_subset_closedBall)
    exact ⟨0, Metric.mem_ball_self (by linarith), by rw [← hp0, χ.left_inv hps]⟩

/-! ### Removing one electron -/

/-- The product of two vectors that are concentrated at different cells. -/
theorem inner_vec {κ : ℝ} {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep E F}
    (Λ : FockNet κ W) {C : ℕ → ℝ} {x y : Λ.Λ} {u v : E} (hu : Λ.Vec C x 1 u) (hv : Λ.Vec C y 1 v)
    (n : ℕ) (hn : 2 * (n : ℝ) < Λ.d x y) (m : ℕ) :
    ‖⟪u, v⟫_ℂ‖ ≤ 3 * |C 0| * |C m| * (1 / (1 + (n : ℝ)) ^ m) := by
  have hdis : Disjoint (Λ.ball x n) (Λ.ball y n) := by
    rw [Set.disjoint_left]
    intro z (h1 : Λ.d x z ≤ n) (h2 : Λ.d y z ≤ n)
    have h3 := Λ.d_tri x z y
    rw [Λ.d_comm z y] at h3
    linarith
  set u' := Λ.Q (Λ.ball x n) u with hu'
  set v' := Λ.Q (Λ.ball y n) v with hv'
  have h0 : ⟪u', v'⟫_ℂ = 0 := by
    rw [hu', hv', (Λ.Q_proj _).1, Λ.Q_disj _ _ hdis, inner_zero_right]
  have h1 : ⟪u, v⟫_ℂ = ⟪u - u', v⟫_ℂ + ⟪u', v - v'⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, h0]
    ring
  have hle : ∀ j, C j ≤ |C j| := fun j => le_abs_self _
  have hq : 0 < 1 / (1 + (n : ℝ)) ^ m := by positivity
  have a1 : ‖u‖ ≤ |C 0| := hu.1.trans (by rw [mul_one]; exact hle 0)
  have a2 : ‖v‖ ≤ |C 0| := hv.1.trans (by rw [mul_one]; exact hle 0)
  have a3 : ‖u - u'‖ ≤ |C m| * (1 / (1 + (n : ℝ)) ^ m) := (hu.2 n m).trans (by
    rw [mul_one, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right (hle m) hq.le)
  have a4 : ‖v - v'‖ ≤ |C m| * (1 / (1 + (n : ℝ)) ^ m) := (hv.2 n m).trans (by
    rw [mul_one, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right (hle m) hq.le)
  have a5 : ‖u'‖ ≤ 2 * |C 0| := by
    have b1 := hu.2 n 0
    rw [pow_zero, div_one, mul_one] at b1
    have b2 := norm_sub_le u (u - u')
    rw [sub_sub_cancel] at b2
    have b3 := hle 0
    linarith
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  have c1 := (norm_inner_le_norm (𝕜 := ℂ) (u - u') v).trans
    (mul_le_mul a3 a2 (norm_nonneg _) (by positivity))
  have c2 := (norm_inner_le_norm (𝕜 := ℂ) u' (v - v')).trans
    (mul_le_mul a5 a4 (norm_nonneg _) (by positivity))
  nlinarith

/-- **Evaluation vectors at remote points** are almost orthogonal. -/
theorem overlap (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) {K K' : Set R.X} (hK : IsCompact K)
    (hK' : IsCompact K') (hd : Disjoint K K') (m : ℕ) : ∃ C L₀ : ℝ, 0 ≤ C ∧ ∀ M : MagLine R A, L₀ ≤ M.L →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (_ : FockRep M.Space F) (a : closedForms R.X), ∀ c ∈ K, ∀ y ∈ K', ∀ e f : M.Space,
          M.IsEval a c e → M.IsEval a y f → ‖⟪e, f⟫_ℂ‖ ≤ C / M.L ^ m := by
  obtain ⟨κ, -, Hnet⟩ := exists_surfNet A
  obtain ⟨Ce, L₁, hL₁, He⟩ := eval_vec F2 R A
  obtain ⟨c₀, hc₀, Hc⟩ := MagLine.dist_lower R A K K' hK hK' hd
  refine ⟨3 * |Ce 0| * |Ce m| * (6 / c₀) ^ m, max L₁ (4 / c₀), by positivity, ?_⟩
  intro M hM F _ _ _ W a c hc y hy e f he hf
  have hM1 : L₁ ≤ M.L := (le_max_left _ _).trans hM
  have hL := M.L_pos
  have hcL : 4 ≤ c₀ * M.L := by
    have := (le_max_right _ _).trans hM
    rwa [div_le_iff₀ hc₀, mul_comm] at this
  obtain ⟨Λ⟩ := Hnet R M (hL₁.trans hM1) F W
  have h1 : c₀ * M.L - 2 ≤ Λ.d (Λ.cell c) (Λ.cell y) := by
    rw [Λ.d_eq]
    have e1 := M.dist.tri c (Λ.pt (Λ.cell c)) y
    have e2 := M.dist.tri (Λ.pt (Λ.cell c)) (Λ.pt (Λ.cell y)) y
    have e3 := Λ.near c
    have e4 := Λ.near y
    have e5 := Hc M c hc y hy
    rw [M.dist.symm] at e3
    linarith
  set d := Λ.d (Λ.cell c) (Λ.cell y) with hdd
  have hd0 : 0 < d := by linarith
  have h2 : ((⌊d / 3⌋₊ : ℕ) : ℝ) ≤ d / 3 := Nat.floor_le (by positivity)
  have h3 : d / 3 < (⌊d / 3⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
  refine (inner_vec Λ.toFockNet (He M hM1 a c e he F W κ Λ) (He M hM1 a y f hf F W κ Λ) ⌊d / 3⌋₊
    (by rw [← hdd]; linarith) m).trans ?_
  have h4 : 1 / (1 + ((⌊d / 3⌋₊ : ℕ) : ℝ)) ^ m ≤ (6 / c₀) ^ m / M.L ^ m := by
    refine Net.one_div_pow_le (by positivity) hL ?_ m
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
    nlinarith
  calc _ ≤ 3 * |Ce 0| * |Ce m| * ((6 / c₀) ^ m / M.L ^ m) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

/-- The fixed vectors of the ground projection are ground states. -/
theorem mem_ground {R : RefSurface} {A : ℝ} {M : MagLine R A} {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F} {a : closedForms R.X} {N : ℕ}
    {D : R.X →₀ ℕ} (hG : Module.finrank ℂ (M.ground W a D N) = 3 ^ R.g) {ψ : F}
    (hψ : M.P W a D N ψ = ψ) : ψ ∈ M.ground W a D N := by
  have h1 : FiniteDimensional ℂ (M.ground W a D N) :=
    Module.finite_of_finrank_pos (by rw [hG]; positivity)
  have h2 := Submodule.starProjection_eq_self_iff.1 hψ
  rwa [(Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq] at h2

/-- The occupation at `f` after the removal of `e`. -/
theorem occ_after {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep E F) (e f : E) (ψ : F) :
    ((‖W.a f (W.a e ψ)‖ ^ 2 : ℝ) : ℂ) = ⟪W.a e ψ, W.a e ((W.cr f * W.a f) ψ)⟫_ℂ -
      ⟪e, f⟫_ℂ * ⟪W.a e ψ, W.a f ψ⟫_ℂ := by
  have h1 : W.a f (W.a e ψ) = -W.a e (W.a f ψ) := by
    have h2 := congrArg (fun T : F →L[ℂ] F => T ψ) (W.anti f e)
    exact eq_neg_of_add_eq_zero_left h2
  have h3 : W.cr f (W.a f (W.a e ψ)) = W.a e ((W.cr f * W.a f) ψ) - ⟪e, f⟫_ℂ • W.a f ψ := by
    rw [h1, map_neg, mul_apply_eq_comp, FockAlg.a_cr_apply]
    abel
  rw [← inner_smul_right, ← inner_sub_right, ← h3, FockAlg.inner_cr_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- **Removing one electron**, the main estimate. -/
theorem contraction (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (h : Protected R A k) (h' : Protected R A (k + 3)) {K K' : Set R.X} (hK : IsCompact K)
    (hK' : IsCompact K') (hd : Disjoint K K') (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    EventuallyPair R A k fun M N F _ _ _ W a => ∀ (D : R.X →₀ ℕ) (c : R.X) (e : M.Space), D.degree = k →
      c ∈ K → M.IsEval a c e → (∀ ψ ∈ M.ground W a D (N + 1),
        (1 / 16) * ‖e‖ ^ 2 * ‖ψ‖ ^ 2 ≤ ‖W.a e ψ‖ ^ 2) → ∀ y ∈ K',
        |M.rho W N a (3 ^ R.g) (D + Finsupp.single c 3) y - M.rho W (N + 1) a (3 ^ R.g) D y| ≤
          C / M.L ^ m := by
  obtain ⟨C₁, hC₁, L₁, H₁⟩ := occ_scalar F2 KZ R A k h m
  obtain ⟨C₂, hC₂, L₂, H₂⟩ := occ_scalar F2 KZ R A (k + 3) h' m
  obtain ⟨C₃, hC₃, L₃, H₃⟩ := cluster F2 R A k K K' hK hK' hd m
  obtain ⟨C₄, L₄, hC₄, H₄⟩ := overlap F2 R A hK hK' hd m
  obtain ⟨L₅, -, H₅⟩ := eval_norm F2 A
  obtain ⟨L₆, H₆⟩ := rankStatement KZ R A k
  refine ⟨48 * C₁ + 48 * C₂ + 32 * C₃ + 48 * C₄, by positivity,
    max (max L₁ L₂) (max (max L₃ L₄) (max L₅ L₆)), ?_⟩
  intro M hM N hN F _ _ _ W a D c e hD hc he hocc y hy
  have hMa := (le_max_left _ _).trans hM
  have hMb := (le_max_right _ _).trans hM
  have hMc := (le_max_left _ _).trans hMb
  have hMd := (le_max_right _ _).trans hMb
  have hN' : M.Filled N (k + 3) := by
    have h1 : M.L ^ 2 = 3 * (((N + 1 : ℕ) : ℝ) + R.g - 1) + k := hN
    change M.L ^ 2 = 3 * ((N : ℝ) + R.g - 1) + ((k + 3 : ℕ) : ℝ)
    rw [h1]
    push_cast
    ring
  have hG := H₆ M ((le_max_right _ _).trans hMd) (N + 1) hN F W a D hD
  obtain ⟨f, hf⟩ := exists_eval M a y
  obtain ⟨Ψ, hΨ, -⟩ := exists_frame hG
  set ψ := Ψ ⟨0, by positivity⟩ with hψdef
  have hψ1 : ‖ψ‖ = 1 := hΨ.orth.norm_eq_one _
  have hPψ : M.P W a D (N + 1) ψ = ψ := hΨ.mem _
  have hψ : ψ ∈ M.ground W a D (N + 1) := mem_ground hG hPψ
  set v := W.a e ψ with hv
  have hvG : v ∈ M.ground W a (D + Finsupp.single c 3) N :=
    contraction_mem R A M W a D N c e he ψ hψ
  obtain ⟨he1, he2⟩ := H₅ R M ((le_max_left _ _).trans hMd) a c e he
  obtain ⟨hf1, hf2⟩ := H₅ R M ((le_max_left _ _).trans hMd) a y f hf
  have hle : ∀ (u : M.Space) (φ : F), ‖W.a u φ‖ ≤ ‖u‖ * ‖φ‖ := fun u φ =>
    ((W.a u).le_opNorm φ).trans (mul_le_mul_of_nonneg_right (FockAlg.norm_a_le W u) (norm_nonneg _))
  have hvn : ‖v‖ ≤ ‖e‖ := by have := hle e ψ; rwa [hψ1, mul_one] at this
  have hv1 : 1 / 32 ≤ ‖v‖ ^ 2 := by
    have := hocc ψ hψ
    rw [hψ1] at this
    linarith
  have hv2 : ‖v‖ ^ 2 ≤ 3 / 2 := (pow_le_pow_left₀ (norm_nonneg _) hvn 2).trans he2
  have hL := pow_pos M.L_pos m
  -- the primed sector
  have h1 := occ_expect (H₂ M ((le_max_right _ _).trans hMa) N hN' F W a (D + Finsupp.single c 3)
    (by rw [map_add, Finsupp.degree_single, hD]) y f hf) hvG
  -- the sector with one more electron
  have h2 := H₁ M ((le_max_left _ _).trans hMa) (N + 1) hN F W a D hD y f hf
  have h3 := H₃ M ((le_max_left _ _).trans hMc) (N + 1) hN F W a D hD c hc y hy e f he hf
  have h4 := H₄ M ((le_max_right _ _).trans hMc) F W a c hc y hy e f he hf
  set ρ := M.rho W (N + 1) a (3 ^ R.g) D y
  set ρ' := M.rho W N a (3 ^ R.g) (D + Finsupp.single c 3) y
  set P := M.P W a D (N + 1)
  set Δ := P * (W.cr f * W.a f) * P - (ρ : ℂ) • P with hΔ
  set Θ := P * (W.cr e * W.a e) * (1 - P) * (W.cr f * W.a f) * P with hΘ
  have hPs : ∀ φ χ : F, ⟪P φ, χ⟫_ℂ = ⟪φ, P χ⟫_ℂ := fun φ χ =>
    (FluxCurv.P_proj M.toLineData W a D (N + 1)).isSelfAdjoint.isSymmetric _ _
  have h5 : ((‖W.a f v‖ ^ 2 - ρ * ‖v‖ ^ 2 : ℝ) : ℂ) =
      ⟪ψ, Θ ψ⟫_ℂ + ⟪v, W.a e (Δ ψ)⟫_ℂ - ⟪e, f⟫_ℂ * ⟪v, W.a f ψ⟫_ℂ := by
    have e1 : P ((W.cr f * W.a f) ψ) = (ρ : ℂ) • ψ + Δ ψ := by
      rw [hΔ, sub_apply, smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, hPψ]
      abel
    have e2 : ⟪ψ, Θ ψ⟫_ℂ = ⟪v, W.a e ((W.cr f * W.a f) ψ)⟫_ℂ - ⟪v, W.a e (P ((W.cr f * W.a f) ψ))⟫_ℂ := by
      have e3 : Θ ψ = P ((W.cr e * W.a e) ((W.cr f * W.a f) ψ - P ((W.cr f * W.a f) ψ))) := by
        rw [hΘ]
        simp only [mul_apply_eq_comp, hPψ, sub_apply, one_apply_eq_self]
      rw [e3, ← hPs, hPψ, mul_apply_eq_comp, FockAlg.inner_cr_right, map_sub, inner_sub_right]
    have e4 : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have e5 : ((‖W.a f v‖ ^ 2 : ℝ) : ℂ) = ⟪v, W.a e ((W.cr f * W.a f) ψ)⟫_ℂ -
        ⟪e, f⟫_ℂ * ⟪v, W.a f ψ⟫_ℂ := occ_after W e f ψ
    rw [ofReal_sub, e5, e2, e1, map_add, inner_add_right, map_smul, inner_smul_right, ← hv, e4, ofReal_mul]
    ring
  have h6 : |‖W.a f v‖ ^ 2 - ρ * ‖v‖ ^ 2| ≤ C₃ / M.L ^ m + 3 / 2 * (C₁ / M.L ^ m) +
      C₄ / M.L ^ m * (3 / 2) := by
    rw [← Real.norm_eq_abs, ← norm_real, h5]
    have b1 : ‖⟪ψ, Θ ψ⟫_ℂ‖ ≤ C₃ / M.L ^ m := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hψ1, one_mul]
      refine (Θ.le_opNorm ψ).trans ?_
      rw [hψ1, mul_one]
      exact h3
    have b2 : ‖⟪v, W.a e (Δ ψ)⟫_ℂ‖ ≤ 3 / 2 * (C₁ / M.L ^ m) := by
      have c1 : ‖Δ ψ‖ ≤ C₁ / M.L ^ m := by
        refine (Δ.le_opNorm ψ).trans ?_
        rw [hψ1, mul_one]
        exact h2
      calc _ ≤ ‖v‖ * ‖W.a e (Δ ψ)‖ := norm_inner_le_norm _ _
        _ ≤ ‖e‖ * (‖e‖ * (C₁ / M.L ^ m)) := mul_le_mul hvn
            ((hle e _).trans (mul_le_mul_of_nonneg_left c1 (norm_nonneg _))) (norm_nonneg _) (norm_nonneg _)
        _ = ‖e‖ ^ 2 * (C₁ / M.L ^ m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right he2 (by positivity)
    have b3 : ‖⟪e, f⟫_ℂ * ⟪v, W.a f ψ⟫_ℂ‖ ≤ C₄ / M.L ^ m * (3 / 2) := by
      rw [norm_mul]
      refine mul_le_mul h4 ?_ (norm_nonneg _) (by positivity)
      have c1 := hle f ψ
      rw [hψ1, mul_one] at c1
      refine (norm_inner_le_norm _ _).trans ((mul_le_mul hvn c1 (norm_nonneg _) (norm_nonneg _)).trans ?_)
      nlinarith [sq_nonneg (‖e‖ - ‖f‖)]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3)
  have h7 : |‖W.a f v‖ ^ 2 - ρ' * ‖v‖ ^ 2| ≤ C₂ / M.L ^ m * (3 / 2) :=
    h1.trans (mul_le_mul_of_nonneg_left hv2 (by positivity))
  have h8 : |ρ' - ρ| * ‖v‖ ^ 2 ≤ C₃ / M.L ^ m + 3 / 2 * (C₁ / M.L ^ m) + C₄ / M.L ^ m * (3 / 2) +
      C₂ / M.L ^ m * (3 / 2) := by
    have c1 : |ρ' - ρ| * ‖v‖ ^ 2 = |(‖W.a f v‖ ^ 2 - ρ * ‖v‖ ^ 2) - (‖W.a f v‖ ^ 2 - ρ' * ‖v‖ ^ 2)| := by
      rw [← abs_of_nonneg (sq_nonneg ‖v‖), ← abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
      congr 1
      ring
    rw [c1]
    exact (abs_sub _ _).trans (add_le_add h6 h7)
  have h9 : |ρ' - ρ| * (1 / 32) ≤ |ρ' - ρ| * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hv1 (abs_nonneg _)
  have h10 : (48 * C₁ + 48 * C₂ + 32 * C₃ + 48 * C₄) / M.L ^ m = 32 * (C₃ / M.L ^ m +
      3 / 2 * (C₁ / M.L ^ m) + C₄ / M.L ^ m * (3 / 2) + C₂ / M.L ^ m * (3 / 2)) := by ring
  rw [h10]
  linarith

/-! ### Pairs of sectors -/

theorem pair_of_ev {R : RefSurface} {A : ℝ} {k : ℕ}
    {p : ∀ (M : MagLine R A) (N : ℕ) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (_ : FockRep M.Space F) (_ : closedForms R.X), Prop}
    (h : Ev R A (k + 3) p) : EventuallyPair R A k p := by
  obtain ⟨L₀, h⟩ := h
  refine ⟨L₀, fun M hM N hN F _ _ _ W a => h M hM N ?_ F W a⟩
  have h1 : M.L ^ 2 = 3 * (((N + 1 : ℕ) : ℝ) + R.g - 1) + k := hN
  change M.L ^ 2 = 3 * ((N : ℝ) + R.g - 1) + ((k + 3 : ℕ) : ℝ)
  rw [h1]
  push_cast
  ring

theorem pair_of_ev' {R : RefSurface} {A : ℝ} {k : ℕ}
    {p : ∀ (M : MagLine R A) (N : ℕ) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (_ : FockRep M.Space F) (_ : closedForms R.X), Prop}
    (h : Ev R A k p) : EventuallyPair R A k fun M N F _ _ _ W a => p M (N + 1) F W a := by
  obtain ⟨L₀, h⟩ := h
  exact ⟨L₀, fun M hM N hN F _ _ _ W a => h M hM (N + 1) hN F W a⟩

theorem pair_and {R : RefSurface} {A : ℝ} {k : ℕ}
    {p q : ∀ (M : MagLine R A) (N : ℕ) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (_ : FockRep M.Space F) (_ : closedForms R.X), Prop}
    (h : EventuallyPair R A k p) (h' : EventuallyPair R A k q) :
    EventuallyPair R A k fun M N F _ _ _ W a => p M N F W a ∧ q M N F W a := by
  obtain ⟨L₀, h⟩ := h
  obtain ⟨L₁, h'⟩ := h'
  exact ⟨max L₀ L₁, fun M hM N hN F _ _ _ W a =>
    ⟨h M ((le_max_left _ _).trans hM) N hN F W a, h' M ((le_max_right _ _).trans hM) N hN F W a⟩⟩

theorem pair_mono {R : RefSurface} {A : ℝ} {k : ℕ}
    {p q : ∀ (M : MagLine R A) (N : ℕ) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (_ : FockRep M.Space F) (_ : closedForms R.X), Prop}
    (h : EventuallyPair R A k p) (H : ∀ (M : MagLine R A) (N : ℕ) (F : Type) [NormedAddCommGroup F]
      [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F) (a : closedForms R.X),
      p M N F W a → q M N F W a) : EventuallyPair R A k q := by
  obtain ⟨L₀, h⟩ := h
  exact ⟨L₀, fun M hM N hN F _ _ _ W a => H M N F W a (h M hM N hN F W a)⟩

/-- **Three remote pins replace one electron**: away from the three pins the densities in the two sectors
agree, wherever the other pins are. -/
theorem contraction_compact (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (h : Protected R A k) (h' : Protected R A (k + 3)) {Q S : Set R.X} (hQ : IsCompact Q)
    (hS : IsCompact S) (hd : Disjoint Q S) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      EventuallyPair R A k fun M N F _ _ _ W a => ∀ D E : R.X →₀ ℕ, D.degree = k → E.degree = 3 →
        (∀ q ∈ E.support, q ∈ S) → ∀ y ∈ Q,
          |M.rho W N a (3 ^ R.g) (D + E) y - M.rho W (N + 1) a (3 ^ R.g) D y| ≤ C / M.L ^ m := by
  refine hQ.induction_on (p := fun T => ∃ C : ℝ, 0 ≤ C ∧
      EventuallyPair R A k fun M N F _ _ _ W a => ∀ D E : R.X →₀ ℕ, D.degree = k → E.degree = 3 →
        (∀ q ∈ E.support, q ∈ S) → ∀ y ∈ T,
          |M.rho W N a (3 ^ R.g) (D + E) y - M.rho W (N + 1) a (3 ^ R.g) D y| ≤ C / M.L ^ m) ?_ ?_ ?_ ?_
  · exact ⟨0, le_rfl, 0, fun M _ N _ F _ _ _ W a D E _ _ _ y hy => absurd hy (notMem_empty y)⟩
  · rintro s t hst ⟨C, hC, h⟩
    exact ⟨C, hC, pair_mono h fun M N F _ _ _ W a H D E h1 h2 h3 y hy => H D E h1 h2 h3 y (hst hy)⟩
  · rintro s t ⟨C, hC, h⟩ ⟨C', hC', h'⟩
    refine ⟨C + C', by positivity, pair_mono (pair_and h h') fun M N F _ _ _ W a H D E h1 h2 h3 y hy => ?_⟩
    rcases hy with hy | hy
    · exact (H.1 D E h1 h2 h3 y hy).trans (div_mono M (by linarith) m)
    · exact (H.2 D E h1 h2 h3 y hy).trans (div_mono M (by linarith) m)
  · intro p hp
    have hA : 0 < max A 1 := lt_max_of_lt_right one_pos
    obtain ⟨χ, r, -, hdisc, hps, hp0, hr0, hr1, hoff, harea⟩ :=
      exists_small_disc R (ε := 1 / (8 * max A 1)) (by positivity) hS.isClosed (Set.disjoint_left.1 hd hp)
    have harea' : A * R.area.real (χ.symm '' Metric.closedBall 0 r) ≤ 1 / 8 :=
      calc A * R.area.real (χ.symm '' Metric.closedBall 0 r)
          ≤ max A 1 * (1 / (8 * max A 1)) :=
            mul_le_mul (le_max_left _ _) harea measureReal_nonneg hA.le
        _ = 1 / 8 := by field_simp
    obtain ⟨L₁, H₁⟩ := exists_occupied F2 KZ R A k h (χ.symm '' Metric.closedBall 0 r)ᶜ
      (disc_compact hdisc hr1).isClosed.isOpen_compl (by rw [compl_compl]; exact harea')
    have hsm := disc_compact hdisc (r := r / 2) (by linarith : r / 2 < 1)
    have hin : χ.symm '' Metric.closedBall 0 (r / 2) ⊆ χ.symm '' Metric.ball 0 r :=
      image_mono (Metric.closedBall_subset_ball (by linarith))
    obtain ⟨C₂, hC₂, L₂, H₂⟩ := contraction F2 KZ R A k h h'
      (disc_open hdisc hr1.le).isClosed_compl.isCompact hsm
      (Set.disjoint_left.2 fun x hx hx' => hx (hin hx')) m
    obtain ⟨C₃, hC₃, H₃⟩ := remote F2 KZ R A (k + 3) hdisc (r := r / 2) (r' := r) (by linarith)
      (by linarith) hr1 m
    obtain ⟨L₃, H₃⟩ := pair_of_ev H₃
    refine ⟨χ.symm '' Metric.closedBall 0 (r / 2), mem_nhdsWithin_of_mem_nhds ?_, C₂ + C₃, by positivity,
      max L₁ (max L₂ L₃), ?_⟩
    · refine Filter.mem_of_superset ((disc_open hdisc (r := r / 2) (by linarith)).mem_nhds ?_)
        (image_mono Metric.ball_subset_closedBall)
      exact ⟨0, Metric.mem_ball_self (by linarith), by rw [← hp0, χ.left_inv hps]⟩
    intro M hM N hN F _ _ _ W a D E hD hE hES y hy
    have hM' := (le_max_right _ _).trans hM
    obtain ⟨c, hc, e, he, -, hocc⟩ := H₁ M ((le_max_left _ _).trans hM) (N + 1) hN F W a D hD
    have hc' : c ∉ χ.symm '' Metric.ball 0 r := fun h => hc (image_mono Metric.ball_subset_closedBall h)
    have h1 := H₂ M ((le_max_left _ _).trans hM') N hN F W a D c e hD hc' he hocc y hy
    have h2 := H₃ M ((le_max_right _ _).trans hM') N hN F W a D E (Finsupp.single c 3)
      (by rw [map_add, hD, hE]) (by rw [map_add, hD, Finsupp.degree_single])
      (fun q hq h => hoff q (image_mono Metric.ball_subset_closedBall h) (hES q hq))
      (fun q hq => by
        have h3 := Finsupp.support_single_subset hq
        rw [Finset.mem_singleton] at h3
        rwa [h3]) y hy
    rw [add_comm C₂, add_div]
    exact (abs_sub_le _ _ _).trans (add_le_add h2 h1)

/-! ### The deficit of one pin -/

/-- The algebra of the deficit. `T` and `U` are the numbers of electrons in a set, in the two sectors, as
functions of the pins. Pins inside can be exchanged, and pins outside; two pins contribute independently;
three pins inside lower the number by one compared with three pins outside. So one pin lowers it by one
third. -/
theorem deficit_algebra {X : Type} {T U : (X →₀ ℕ) → ℝ} {ε : ℝ} {k : ℕ} {Si So : Set X}
    {α₁ α₂ β₁ β₂ : X} (hα₁ : α₁ ∈ Si) (hα₂ : α₂ ∈ Si) (hβ₁ : β₁ ∈ So) (hβ₂ : β₂ ∈ So)
    (hAi : ∀ V : X →₀ ℕ, V.degree = k + 3 → ∀ q ∈ Si, ∀ q' ∈ Si,
      |T (Finsupp.single q 1 + V) - T (Finsupp.single q' 1 + V)| ≤ ε)
    (hAo : ∀ V : X →₀ ℕ, V.degree = k + 3 → ∀ q ∈ So, ∀ q' ∈ So,
      |T (Finsupp.single q 1 + V) - T (Finsupp.single q' 1 + V)| ≤ ε)
    (hB : ∀ V : X →₀ ℕ, V.degree = k + 2 →
      |T (Finsupp.single α₁ 1 + (Finsupp.single α₂ 1 + V)) - T (Finsupp.single β₁ 1 + (Finsupp.single α₂ 1 + V))
        - T (Finsupp.single α₁ 1 + (Finsupp.single β₂ 1 + V)) +
          T (Finsupp.single β₁ 1 + (Finsupp.single β₂ 1 + V))| ≤ ε)
    (hC : ∀ V : X →₀ ℕ, V.degree = k + 1 → |T (V + Finsupp.single α₁ 3) - U V + 1| ≤ ε)
    (hD : ∀ V : X →₀ ℕ, V.degree = k + 1 → |T (V + Finsupp.single β₁ 3) - U V| ≤ ε)
    {x x' : X} (hx : x ∈ Si) (hx' : x' ∈ So) {Y : X →₀ ℕ} (hY : Y.degree = k) :
    |U (Finsupp.single x' 1 + Y) - U (Finsupp.single x 1 + Y) - 1 / 3| ≤ 10 * ε := by
  set s : X → X →₀ ℕ := fun p => Finsupp.single p 1 with hs
  have hs3 : ∀ p : X, Finsupp.single p 3 = s p + (s p + s p) := fun p => by
    simp only [hs, ← Finsupp.single_add]
    norm_num
  have hdeg : ∀ p, (s p).degree = 1 := fun p => Finsupp.degree_single _ _
  set Y' := s x' + Y with hY'
  have hdY : Y'.degree = k + 1 := by rw [hY', map_add, hdeg, hY, add_comm]
  let τ : X → X → X → ℝ := fun p q r => T (s p + (s q + (s r + Y')))
  have hd3 : ∀ p q, (s p + (s q + Y')).degree = k + 3 := fun p q => by
    rw [map_add, map_add, hdeg, hdeg, hdY]; ring
  have hd2 : ∀ p, (s p + Y').degree = k + 2 := fun p => by
    rw [map_add, hdeg, hdY]; ring
  have A2 : ∀ {S : Set X}, (∀ V : X →₀ ℕ, V.degree = k + 3 → ∀ q ∈ S, ∀ q' ∈ S,
      |T (s q + V) - T (s q' + V)| ≤ ε) → ∀ p r, ∀ q ∈ S, ∀ q' ∈ S, |τ p q r - τ p q' r| ≤ ε := by
    intro S hS p r q hq q' hq'
    have h1 := hS (s p + (s r + Y')) (hd3 p r) q hq q' hq'
    rwa [add_left_comm (s q), add_left_comm (s q')] at h1
  have sw12 : ∀ p q r, τ p q r = τ q p r := fun p q r => by simp only [τ]; rw [add_left_comm]
  have sw23 : ∀ p q r, τ p q r = τ p r q := fun p q r => by simp only [τ]; rw [add_left_comm (s q)]
  have B1 : |τ α₁ α₂ α₁ - τ β₁ α₂ α₁ - τ α₁ β₂ α₁ + τ β₁ β₂ α₁| ≤ ε := hB _ (hd2 α₁)
  have B0 : |τ α₁ α₂ β₁ - τ β₁ α₂ β₁ - τ α₁ β₂ β₁ + τ β₁ β₂ β₁| ≤ ε := hB _ (hd2 β₁)
  have a1 := A2 hAi α₁ α₁ α₂ hα₂ α₁ hα₁
  have a2 := A2 hAi β₁ α₁ α₂ hα₂ α₁ hα₁
  have a3 := A2 hAo α₁ α₁ β₂ hβ₂ β₁ hβ₁
  have a4 := A2 hAo β₁ α₁ β₂ hβ₂ β₁ hβ₁
  have a5 := A2 hAi α₁ β₁ α₂ hα₂ α₁ hα₁
  have a6 := A2 hAi β₁ β₁ α₂ hα₂ α₁ hα₁
  have a7 := A2 hAo α₁ β₁ β₂ hβ₂ β₁ hβ₁
  have a8 := A2 hAo β₁ β₁ β₂ hβ₂ β₁ hβ₁
  -- three pins inside, and three outside
  have c3 := hC Y' hdY
  have c0 := hD Y' hdY
  have e3 : T (Y' + Finsupp.single α₁ 3) = τ α₁ α₁ α₁ := by
    simp only [τ]; rw [hs3]; congr 1; abel
  have e0 : T (Y' + Finsupp.single β₁ 3) = τ β₁ β₁ β₁ := by
    simp only [τ]; rw [hs3]; congr 1; abel
  rw [e3] at c3
  rw [e0] at c0
  -- one pin inside
  have hdx : (s x + Y).degree = k + 1 := by rw [map_add, hdeg, hY, add_comm]
  have g1 := hAi (s β₁ + (s β₁ + Y')) (hd3 β₁ β₁) α₁ hα₁ x hx
  have g2 := hAo (s x + (s β₁ + (s β₁ + Y))) (by simp only [map_add, hdeg, hY]; ring) x' hx' β₁ hβ₁
  have g3 := hD (s x + Y) hdx
  have f1 : T (Finsupp.single α₁ 1 + (s β₁ + (s β₁ + Y'))) = τ β₁ β₁ α₁ := by
    simp only [τ]; congr 1; change s α₁ + _ = _; abel
  have f2 : T (Finsupp.single x 1 + (s β₁ + (s β₁ + Y'))) =
      T (Finsupp.single x' 1 + (s x + (s β₁ + (s β₁ + Y)))) := by
    congr 1; change s x + _ = s x' + _; rw [hY']; abel
  have f3 : T (Finsupp.single β₁ 1 + (s x + (s β₁ + (s β₁ + Y)))) = T (s x + Y + Finsupp.single β₁ 3) := by
    congr 1; change s β₁ + _ = _; rw [hs3]; abel
  rw [f1, f2] at g1
  rw [f3] at g2
  have t2 : τ α₁ β₁ α₁ = τ β₁ α₁ α₁ := sw12 _ _ _
  have t2' : τ α₁ α₁ β₁ = τ β₁ α₁ α₁ := by rw [sw23, sw12]
  have t1 : τ β₁ α₁ β₁ = τ β₁ β₁ α₁ := sw23 _ _ _
  have t1' : τ α₁ β₁ β₁ = τ β₁ β₁ α₁ := by rw [sw12, sw23]
  rw [t2] at a3
  rw [t2'] at a5
  rw [t1] at a6
  rw [t1'] at a7
  change |U Y' - U (s x + Y) - 1 / 3| ≤ 10 * ε
  rw [abs_le] at *
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2, a7.1, a7.2, a8.1, a8.2,
    B1.1, B1.2, B0.1, B0.2, c3.1, c3.2, c0.1, c0.2, g1.1, g1.2, g2.1, g2.2, g3.1, g3.2]

/-! ### The deficit, assembly -/

theorem int_diff {R : RefSurface} {A : ℝ} (M : MagLine R A) {f g : R.X → ℝ} (hf : Integrable f M.ν)
    (hg : Integrable g M.ν) {C : ℝ} (hC : 0 ≤ C) (m : ℕ) {Z : Set R.X}
    (h : ∀ y ∈ Z, |f y - g y| ≤ C / M.L ^ (m + 2)) :
    |∫ y in Z, f y ∂M.ν - ∫ y in Z, g y ∂M.ν| ≤ C / M.L ^ m := by
  rw [← integral_sub hf.restrict hg.restrict]
  exact set_le M hC m h

/-- If two functions agree outside of `Z`, the integrals over `Z` differ by the difference of the total
integrals. -/
theorem int_diff_compl {R : RefSurface} {A : ℝ} (M : MagLine R A) {f g : R.X → ℝ}
    (hf : Integrable f M.ν) (hg : Integrable g M.ν) {C : ℝ} (hC : 0 ≤ C) (m : ℕ) {Z : Set R.X}
    (hZ : MeasurableSet Z) (h : ∀ y ∈ Zᶜ, |f y - g y| ≤ C / M.L ^ (m + 2)) {I J : ℝ}
    (hI : ∫ y, f y ∂M.ν = I) (hJ : ∫ y, g y ∂M.ν = J) :
    |∫ y in Z, f y ∂M.ν - ∫ y in Z, g y ∂M.ν - (I - J)| ≤ C / M.L ^ m := by
  have h1 := int_diff M hf hg hC m h
  have h2 := integral_add_compl hZ hf
  have h3 := integral_add_compl hZ hg
  rw [hI] at h2
  rw [hJ] at h3
  have h4 : ∫ y in Z, f y ∂M.ν - ∫ y in Z, g y ∂M.ν - (I - J) =
      -(∫ y in Zᶜ, f y ∂M.ν - ∫ y in Zᶜ, g y ∂M.ν) := by linarith
  rw [h4, abs_neg]
  exact h1

/-- The integral of a second difference. -/
theorem int_four {X : Type} [MeasurableSpace X] {μ : Measure X} {f₁ f₂ f₃ f₄ : X → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ y, f₁ y ∂μ - ∫ y, f₂ y ∂μ - ∫ y, f₃ y ∂μ + ∫ y, f₄ y ∂μ =
      ∫ y, (f₁ y - f₂ y - f₃ y + f₄ y) ∂μ := by
  have e1 : ∫ y, (f₁ y - f₂ y) ∂μ = ∫ y, f₁ y ∂μ - ∫ y, f₂ y ∂μ := integral_sub h₁ h₂
  have e2 : ∫ y, (f₁ y - f₂ y - f₃ y) ∂μ = ∫ y, (f₁ y - f₂ y) ∂μ - ∫ y, f₃ y ∂μ :=
    integral_sub (h₁.sub h₂) h₃
  have e3 : ∫ y, (f₁ y - f₂ y - f₃ y + f₄ y) ∂μ = ∫ y, (f₁ y - f₂ y - f₃ y) ∂μ + ∫ y, f₄ y ∂μ :=
    integral_add ((h₁.sub h₂).sub h₃) h₄
  rw [e3, e2, e1]

/-- A nonempty open set contains two points. -/
theorem exists_two (R : RefSurface) {V : Set R.X} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ p ∈ V, ∃ q ∈ V, p ≠ q := by
  obtain ⟨p, hp⟩ := hne
  have := Ranks.neBot_punctured (mem_chart_source ℂ p)
  obtain ⟨q, hq1, hq2⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hp)) (self_mem_nhdsWithin (a := p) (s := {p}ᶜ)))
  exact ⟨p, hp, q, hq1, fun h => hq2 h.symm⟩

theorem mem_of_support {X : Type} {S : Set X} {p : X} (hp : p ∈ S) {n : ℕ} :
    ∀ q ∈ (Finsupp.single p n).support, q ∈ S := fun q hq => by
  have h3 := Finsupp.support_single_subset hq
  rw [Finset.mem_singleton] at h3
  rwa [h3]

/-- **The deficit of one pin**, for any positions of the other pins. -/
theorem deficit_main (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (h : ∀ k', Protected R A k') {Z K K₁ : Set R.X} (hZ : MeasurableSet Z) (hK : IsCompact K)
    (hK₁ : IsCompact K₁) (hKZ : K ⊆ interior Z) (hK₁Z : K₁ ⊆ (closure Z)ᶜ) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      EventuallyPair R A (k + 1) fun M N F _ _ _ W a => ∀ x ∈ K, ∀ x' ∈ K₁, ∀ Y : R.X →₀ ℕ,
        Y.degree = k → |∫ y in Z, (M.rho W (N + 1) a (3 ^ R.g) (Finsupp.single x' 1 + Y) y -
          M.rho W (N + 1) a (3 ^ R.g) (Finsupp.single x 1 + Y) y) ∂M.ν - 1 / 3| ≤ C / M.L ^ m := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, le_rfl, 0, fun M _ N _ F _ _ _ W a x hx => absurd hx (notMem_empty x)⟩
  rcases K₁.eq_empty_or_nonempty with rfl | ⟨x₁, hx₁⟩
  · exact ⟨0, le_rfl, 0, fun M _ N _ F _ _ _ W a x _ x' hx' => absurd hx' (notMem_empty x')⟩
  obtain ⟨α₁, hα₁, α₂, hα₂, hα⟩ := exists_two R isOpen_interior ⟨x₀, hKZ hx₀⟩
  obtain ⟨β₁, hβ₁, β₂, hβ₂, hβ⟩ := exists_two R isClosed_closure.isOpen_compl ⟨x₁, hK₁Z hx₁⟩
  have hαβ : ∀ p ∈ interior Z, ∀ q ∈ (closure Z)ᶜ, p ≠ q := fun p hp q hq hpq =>
    hq (subset_closure (interior_subset (hpq ▸ hp)))
  set Si : Set R.X := K ∪ {α₁, α₂} with hSidef
  set So : Set R.X := K₁ ∪ {β₁, β₂} with hSodef
  have hSi : IsCompact Si := hK.union (Set.toFinite _).isCompact
  have hSo : IsCompact So := hK₁.union (Set.toFinite _).isCompact
  have hSiZ : Si ⊆ interior Z := union_subset hKZ (by
    rintro p (rfl | rfl)
    · exact hα₁
    · exact hα₂)
  have hSoZ : So ⊆ (closure Z)ᶜ := union_subset hK₁Z (by
    rintro p (rfl | rfl)
    · exact hβ₁
    · exact hβ₂)
  have dIn : Disjoint (interior Z)ᶜ Si := Set.disjoint_left.2 fun p hp hp' => hp (hSiZ hp')
  have dOut : Disjoint (closure Z) So := Set.disjoint_left.2 fun p hp hp' => hSoZ hp' hp
  have hQi : IsCompact (interior Z)ᶜ := isOpen_interior.isClosed_compl.isCompact
  have hQo : IsCompact (closure Z) := isClosed_closure.isCompact
  have dS : Disjoint ({α₁, β₁} : Set R.X) {α₂, β₂} := by
    rw [Set.disjoint_left]
    rintro p (rfl | rfl) (h1 | h1)
    · exact hα h1
    · exact hαβ _ hα₁ _ hβ₂ h1
    · exact hαβ _ hα₂ _ hβ₁ h1.symm
    · exact hβ h1
  obtain ⟨U₁, U₂, hU₁, hU₂, hS₁, hS₂, hU⟩ :=
    SeparatedNhds.of_finite (Set.toFinite ({α₁, β₁} : Set R.X)) (Set.toFinite {α₂, β₂}) dS
  obtain ⟨C₁, hC₁, H₁⟩ := remote_compact F2 KZ R A (k + 1 + 3) hQi hSi dIn (m + 2)
  obtain ⟨C₂, hC₂, H₂⟩ := remote_compact F2 KZ R A (k + 1 + 3) hQo hSo dOut (m + 2)
  obtain ⟨C₃, hC₃, H₃⟩ := remote_compact F2 KZ R A (k + 1 + 3) hU₁.isClosed_compl.isCompact
    (Set.toFinite ({α₁, β₁} : Set R.X)).isCompact (Set.disjoint_left.2 fun p hp hp' => hp (hS₁ hp')) (m + 2)
  obtain ⟨C₄, hC₄, H₄⟩ := remote_compact F2 KZ R A (k + 1 + 3) hU₂.isClosed_compl.isCompact
    (Set.toFinite ({α₂, β₂} : Set R.X)).isCompact (Set.disjoint_left.2 fun p hp hp' => hp (hS₂ hp')) (m + 2)
  obtain ⟨C₅, hC₅, H₅⟩ := contraction_compact F2 KZ R A (k + 1) (h _) (h _) hQi hSi dIn (m + 2)
  obtain ⟨C₆, hC₆, H₆⟩ := contraction_compact F2 KZ R A (k + 1) (h _) (h _) hQo hSo dOut (m + 2)
  obtain ⟨_, -, H₇⟩ := props F2 KZ R A (k + 1 + 3) (h _) m
  obtain ⟨_, -, H₈⟩ := props F2 KZ R A (k + 1) (h _) m
  refine ⟨10 * (C₁ + C₂ + 2 * C₃ + 2 * C₄ + C₅ + C₆), by positivity,
    pair_mono (pair_and (pair_and (pair_and (pair_of_ev H₁) (pair_of_ev H₂))
      (pair_and (pair_of_ev H₃) (pair_of_ev H₄))) (pair_and (pair_and H₅ H₆)
        (pair_and (pair_of_ev H₇) (pair_of_ev' H₈)))) ?_⟩
  rintro M N F _ _ _ W a ⟨⟨⟨H₁, H₂⟩, H₃, H₄⟩, ⟨H₅, H₆⟩, H₇, H₈⟩ x hx x' hx' Y hY
  set C := C₁ + C₂ + 2 * C₃ + 2 * C₄ + C₅ + C₆ with hCdef
  have i7 : ∀ D : R.X →₀ ℕ, D.degree = k + 1 + 3 → Integrable (M.rho W N a (3 ^ R.g) D) M.ν ∧
      ∫ y, M.rho W N a (3 ^ R.g) D y ∂M.ν = N := fun D hD => ⟨(H₇ D hD).2.2.1, (H₇ D hD).2.2.2.1⟩
  have i8 : ∀ D : R.X →₀ ℕ, D.degree = k + 1 → Integrable (M.rho W (N + 1) a (3 ^ R.g) D) M.ν ∧
      ∫ y, M.rho W (N + 1) a (3 ^ R.g) D y ∂M.ν = ((N + 1 : ℕ) : ℝ) := fun D hD =>
    ⟨(H₈ D hD).2.2.1, (H₈ D hD).2.2.2.1⟩
  have hd1 : ∀ (V : R.X →₀ ℕ) (q : R.X), V.degree = k + 3 → (Finsupp.single q 1 + V).degree = k + 1 + 3 :=
    fun V q hV => by rw [map_add, Finsupp.degree_single, hV]; ring
  have mα : α₁ ∈ Si := Or.inr (Or.inl rfl)
  have mβ : β₁ ∈ So := Or.inr (Or.inl rfl)
  have key := deficit_algebra (T := fun D => ∫ y in Z, M.rho W N a (3 ^ R.g) D y ∂M.ν)
    (U := fun D => ∫ y in Z, M.rho W (N + 1) a (3 ^ R.g) D y ∂M.ν) (ε := C / M.L ^ m) (k := k)
    (Si := Si) (So := So) (α₁ := α₁) (α₂ := α₂) (β₁ := β₁) (β₂ := β₂)
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    ?_ ?_ ?_ ?_ ?_ (Or.inl hx) (Or.inl hx') hY
  · have hdx : ∀ p : R.X, (Finsupp.single p 1 + Y).degree = k + 1 := fun p => by
      rw [map_add, Finsupp.degree_single, hY, add_comm]
    rw [integral_sub (i8 _ (hdx x')).1.restrict (i8 _ (hdx x)).1.restrict]
    exact key.trans_eq (by ring)
  · intro V hV q hq q' hq'
    have h1 := int_diff_compl M (i7 _ (hd1 V q hV)).1 (i7 _ (hd1 V q' hV)).1 hC₁ m hZ (fun y hy => by
      have h2 := H₁ V (Finsupp.single q 1) (Finsupp.single q' 1) (by rw [add_comm]; exact hd1 V q hV)
        (by rw [add_comm]; exact hd1 V q' hV) (mem_of_support hq) (mem_of_support hq') y
        (compl_subset_compl.2 interior_subset hy)
      rwa [add_comm V, add_comm V] at h2) (i7 _ (hd1 V q hV)).2 (i7 _ (hd1 V q' hV)).2
    rw [sub_self, sub_zero] at h1
    exact h1.trans (div_mono M (by linarith) m)
  · intro V hV q hq q' hq'
    refine (int_diff M (i7 _ (hd1 V q hV)).1 (i7 _ (hd1 V q' hV)).1 hC₂ m fun y hy => ?_).trans
      (div_mono M (by linarith) m)
    have h2 := H₂ V (Finsupp.single q 1) (Finsupp.single q' 1) (by rw [add_comm]; exact hd1 V q hV)
      (by rw [add_comm]; exact hd1 V q' hV) (mem_of_support hq) (mem_of_support hq') y (subset_closure hy)
    rwa [add_comm V, add_comm V] at h2
  · intro V hV
    have hd2 : ∀ p q : R.X, (Finsupp.single p 1 + (Finsupp.single q 1 + V)).degree = k + 1 + 3 :=
      fun p q => hd1 _ p (by rw [map_add, Finsupp.degree_single, hV]; ring)
    have j := fun p q => (i7 _ (hd2 p q)).1.restrict (s := Z)
    have e1 : ∀ p q : R.X, Finsupp.single q 1 + V + Finsupp.single p 1 =
        Finsupp.single p 1 + (Finsupp.single q 1 + V) := fun p q => add_comm _ _
    have e2 : ∀ p q : R.X, Finsupp.single p 1 + V + Finsupp.single q 1 =
        Finsupp.single p 1 + (Finsupp.single q 1 + V) := fun p q => by abel
    have m1 : α₁ ∈ ({α₁, β₁} : Set R.X) := Or.inl rfl
    have m2 : β₁ ∈ ({α₁, β₁} : Set R.X) := Or.inr rfl
    have m3 : α₂ ∈ ({α₂, β₂} : Set R.X) := Or.inl rfl
    have m4 : β₂ ∈ ({α₂, β₂} : Set R.X) := Or.inr rfl
    rw [int_four (j α₁ α₂) (j β₁ α₂) (j α₁ β₂) (j β₁ β₂)]
    refine (set_le M (C := 2 * C₃ + 2 * C₄) (by positivity) m fun y _ => ?_).trans
      (div_mono M (by linarith) m)
    have hL := pow_pos M.L_pos (m + 2)
    have p3 : 0 ≤ C₃ / M.L ^ (m + 2) := by positivity
    have p4 : 0 ≤ C₄ / M.L ^ (m + 2) := by positivity
    have hsplit : (2 * C₃ + 2 * C₄) / M.L ^ (m + 2) =
        2 * (C₃ / M.L ^ (m + 2)) + 2 * (C₄ / M.L ^ (m + 2)) := by ring
    rw [hsplit]
    by_cases hy : y ∈ U₁
    · have hy2 : y ∈ U₂ᶜ := fun hy' => Set.disjoint_left.1 hU hy hy'
      have b := fun p => H₄ (Finsupp.single p 1 + V) (Finsupp.single α₂ 1) (Finsupp.single β₂ 1)
        (by rw [e2]; exact hd2 _ _) (by rw [e2]; exact hd2 _ _) (mem_of_support m3) (mem_of_support m4) y hy2
      simp only [e2] at b
      have b1 := abs_le.1 (b α₁)
      have b2 := abs_le.1 (b β₁)
      rw [abs_le]
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
    · have b := fun q => H₃ (Finsupp.single q 1 + V) (Finsupp.single α₁ 1) (Finsupp.single β₁ 1)
        (by rw [e1]; exact hd2 _ _) (by rw [e1]; exact hd2 _ _) (mem_of_support m1) (mem_of_support m2) y hy
      simp only [e1] at b
      have b1 := abs_le.1 (b α₂)
      have b2 := abs_le.1 (b β₂)
      rw [abs_le]
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  · intro V hV
    have hd3 : (V + Finsupp.single α₁ 3).degree = k + 1 + 3 := by rw [map_add, Finsupp.degree_single, hV]
    have h1 := int_diff_compl M (i7 _ hd3).1 (i8 V hV).1 hC₅ m hZ (fun y hy =>
      H₅ V (Finsupp.single α₁ 3) hV (Finsupp.degree_single _ _) (mem_of_support mα) y
        (compl_subset_compl.2 interior_subset hy)) (i7 _ hd3).2 (i8 V hV).2
    have e3 : (N : ℝ) - ((N + 1 : ℕ) : ℝ) = -1 := by push_cast; ring
    rw [e3, sub_neg_eq_add] at h1
    exact h1.trans (div_mono M (by linarith) m)
  · intro V hV
    have hd3 : (V + Finsupp.single β₁ 3).degree = k + 1 + 3 := by rw [map_add, Finsupp.degree_single, hV]
    exact (int_diff M (i7 _ hd3).1 (i8 V hV).1 hC₆ m fun y hy =>
      H₆ V (Finsupp.single β₁ 3) hV (Finsupp.degree_single _ _) (mem_of_support mβ) y
        (subset_closure hy)).trans (div_mono M (by linarith) m)

end Charge


/-- The density is bounded and measurable, its integral is the number of electrons, and its integral over a
set is the expectation of the number of electrons there, in every normalized ground state, up to a rapidly
small error. -/
theorem rho_props (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (h : Protected R A k) (m : ℕ) : ∃ C : ℝ, Eventually R A k fun M N F _ _ _ W a D =>
      Measurable (M.rho W N a (3 ^ R.g) D) ∧ (∀ y, 0 ≤ M.rho W N a (3 ^ R.g) D y ∧
        M.rho W N a (3 ^ R.g) D y ≤ C) ∧ ∫ y, M.rho W N a (3 ^ R.g) D y ∂M.ν = N ∧
      ∀ (n : ℕ) (e : OrthonormalBasis (Fin n) ℂ (M.U a)) (Z : Set R.X), MeasurableSet Z →
        ∀ ψ ∈ M.ground W a D N, ‖ψ‖ = 1 → ‖⟪ψ, M.count W Z (fun i => (e i : M.Space)) ψ⟫_ℂ -
          (∫ y in Z, M.rho W N a (3 ^ R.g) D y ∂M.ν : ℝ)‖ ≤ C / M.L ^ m := by
  obtain ⟨C, -, L₀, H⟩ := Charge.props F2 KZ R A k h m
  refine ⟨C, L₀, fun M hM N hN F _ _ _ W a D hD => ?_⟩
  obtain ⟨h1, h2, -, h4, h5⟩ := H M hM N hN F W a D hD
  exact ⟨h1, h2, h4, fun n e Z _ ψ hψ hn => h5 n e Z ψ hψ hn⟩

/-- **Neutral clustering**: the density at `y` does not change when a pin moves, or an electron is removed,
far from `y`. Here `D` and `D'` have their pins in the compact set `K'`, away from the compact set `K` with
`y` in it, except for a common part `Y`. -/
theorem rho_remote (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (h : Protected R A k) (χ : OpenPartialHomeomorph R.X ℂ) (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) {r r' : ℝ} (hr : 0 < r) (hrr : r < r') (hr' : r' < 1) (m : ℕ) :
    ∃ C : ℝ, Eventually R A k fun M N F _ _ _ W a _ => ∀ Y D D' : R.X →₀ ℕ, (Y + D).degree = k →
      (Y + D').degree = k → (∀ q ∈ D.support, q ∉ χ.symm '' Metric.ball 0 r') →
      (∀ q ∈ D'.support, q ∉ χ.symm '' Metric.ball 0 r') → ∀ y ∈ χ.symm '' Metric.closedBall 0 r,
        |M.rho W N a (3 ^ R.g) (Y + D) y - M.rho W N a (3 ^ R.g) (Y + D') y| ≤ C / M.L ^ m := by
  obtain ⟨C, -, L₀, H⟩ := Charge.remote F2 KZ R A k hdisc hr hrr hr' m
  exact ⟨C, L₀, fun M hM N hN F _ _ _ W a _ _ => H M hM N hN F W a⟩

/-- **Clustering for two occupations** at places with a positive distance: `P n_c (1 - P) n_y P` is rapidly
small. -/
theorem clustering (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ) (K K' : Set R.X)
    (hK : IsCompact K) (hK' : IsCompact K') (hd : Disjoint K K') (m : ℕ) : ∃ C : ℝ,
    Eventually R A k fun M N F _ _ _ W a D => ∀ c ∈ K, ∀ y ∈ K', ∀ e f : M.Space, M.IsEval a c e →
      M.IsEval a y f → ‖M.P W a D N * (W.cr e * W.a e) * (1 - M.P W a D N) * (W.cr f * W.a f) *
        M.P W a D N‖ ≤ C / M.L ^ m := by
  obtain ⟨C, -, H⟩ := Charge.cluster F2 R A k K K' hK hK' hd m
  exact ⟨C, H⟩

/-- **Removing one electron** at `c` does not change the density away from `c`. -/
theorem rho_contraction (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (h : Protected R A k) (h' : Protected R A (k + 3)) (K K' : Set R.X) (hK : IsCompact K)
    (hK' : IsCompact K') (hd : Disjoint K K') (m : ℕ) : ∃ C : ℝ,
    EventuallyPair R A k fun M N F _ _ _ W a => ∀ (D : R.X →₀ ℕ) (c : R.X) (e : M.Space), D.degree = k →
      c ∈ K → M.IsEval a c e → (∀ ψ ∈ M.ground W a D (N + 1),
        (1 / 16) * ‖e‖ ^ 2 * ‖ψ‖ ^ 2 ≤ ‖W.a e ψ‖ ^ 2) → ∀ y ∈ K',
        |M.rho W N a (3 ^ R.g) (D + Finsupp.single c 3) y - M.rho W (N + 1) a (3 ^ R.g) D y| ≤
          C / M.L ^ m := by
  obtain ⟨C, -, H⟩ := Charge.contraction F2 KZ R A k h h' hK hK' hd m
  exact ⟨C, H⟩

/-- **The deficit of one pin is one third**: with one pin at `x` in a set `Z` and the others outside,
compared with the density without a pin near `Z`. -/
theorem deficit (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (h : ∀ k', Protected R A k') (Z K K₁ K₂ : Set R.X) (hZ : MeasurableSet Z) (hK : IsCompact K)
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hKZ : K ⊆ interior Z) (hK₁Z : K₁ ⊆ (closure Z)ᶜ)
    (hK₂Z : K₂ ⊆ (closure Z)ᶜ) (hd : Disjoint K₁ K₂) (m : ℕ) : ∃ C : ℝ,
    Eventually R A (k + 1) fun M N F _ _ _ W a _ => ∀ (x x' : R.X) (Y : R.X →₀ ℕ), x ∈ K → x' ∈ K₁ →
      (∀ q ∈ Y.support, q ∈ K₂) → Y.degree = k →
      |∫ y in Z, (M.rho W N a (3 ^ R.g) (Finsupp.single x' 1 + Y) y -
        M.rho W N a (3 ^ R.g) (Finsupp.single x 1 + Y) y) ∂M.ν - 1 / 3| ≤ C / M.L ^ m := by
  obtain ⟨C, -, L₀, H⟩ := Charge.deficit_main F2 KZ R A k h hZ hK hK₁ hKZ hK₁Z m
  refine ⟨C, max L₀ (3 * R.g + k + 2), fun M hM N hN F _ _ _ W a _ _ x x' Y hx hx' _ hY => ?_⟩
  have hN0 : N ≠ 0 := by
    rintro rfl
    have h1 : M.L ^ 2 = 3 * (((0 : ℕ) : ℝ) + R.g - 1) + ((k + 1 : ℕ) : ℝ) := hN
    have h2 : 3 * (R.g : ℝ) + k + 2 ≤ M.L := (le_max_right _ _).trans hM
    have h3 : (0 : ℝ) ≤ R.g := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    push_cast at h1
    nlinarith
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  exact H M ((le_max_left _ _).trans hM) n hN F W a x hx x' hx' Y hY

end LaughlinBerry
