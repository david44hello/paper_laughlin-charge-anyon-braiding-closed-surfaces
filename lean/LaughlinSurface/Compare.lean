-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Jets

@[expose] public section

/-!
# Two physical frames around the same point

If two physical frames contain the same point, then the change of coordinates between them is close to
a rotation, and the change of frames is close to a constant of modulus one. So their jets at this
point agree up to phases and a small error. The phases for the line `𝓛² ⊗ K` are determined by those
for `𝓛`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

namespace HolLine

/-- A holomorphic function that is bounded by almost one, and has modulus almost one at the centre, is
almost constant on the smaller disc. -/
theorem near_const {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball 0 (2 * ρ)) →
      (∀ z ∈ Metric.ball (0 : ℂ) (2 * ρ), ‖G z‖ ≤ 1 + δ) → 1 - δ ≤ ‖G 0‖ →
      ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, ‖G z - G 0 / ‖G 0‖‖ ≤ ε := by
  refine ⟨min (1 / 2) (ε / 5), by positivity, fun G hG hb h0 z hz => ?_⟩
  set δ := min (1 / 2) (ε / 5) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε / 5 := min_le_right _ _
  have hz' : ‖z‖ ≤ ρ := mem_closedBall_zero_iff.1 hz
  have hn0 : 0 < ‖G 0‖ := by linarith
  have hG0 : G 0 ≠ 0 := norm_pos_iff.1 hn0
  have hnc : ((‖G 0‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  set a : ℂ := G 0 / ‖G 0‖ with ha
  have han : ‖a‖ = 1 := by
    rw [ha, norm_div, Complex.norm_real, norm_norm, div_self hn0.ne']
  have haG : conj a * G 0 = (‖G 0‖ : ℝ) := by
    rw [ha, map_div₀, conj_ofReal, div_mul_eq_mul_div, conj_mul', div_eq_iff hnc]
    ring
  have hB := Complex.borelCaratheodory_zero (f := fun z => conj a * (G z - G 0)) (M := 2 * δ)
    (R := 2 * ρ) (z := z) (by positivity) ((hG.sub (differentiableOn_const _)).const_mul _)
    (fun y hy => by
      have h1 : (conj a * G y).re ≤ 1 + δ := by
        refine (re_le_norm _).trans ?_
        rw [norm_mul, norm_conj, han, one_mul]
        exact hb y hy
      simp only [mem_ofPred_eq, mul_sub, haG, sub_re, ofReal_re]
      linarith)
    (by positivity) (mem_ball_zero_iff.2 (by linarith)) (by simp)
  have h2 : ‖G z - G 0‖ ≤ 4 * δ := by
    rw [norm_mul, norm_conj, han, one_mul] at hB
    refine hB.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h3 : ‖G 0 - a‖ ≤ δ := by
    have h4 : G 0 - a = ((‖G 0‖ - 1 : ℝ) : ℂ) * a := by
      rw [ha]; push_cast; field_simp
    rw [h4, norm_mul, han, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have := hb 0 (Metric.mem_ball_self (by positivity))
    constructor <;> linarith
  calc ‖G z - a‖ = ‖(G z - G 0) + (G 0 - a)‖ := by ring_nf
    _ ≤ 4 * δ + δ := (norm_add_le _ _).trans (add_le_add h2 h3)
    _ ≤ ε := by linarith

/-! ### The change of coordinates -/

namespace PhysFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}
  {w : E.HermWeight} {h : SurfMetric X} {L m R δ : ℝ} {o o' : X}

lemma mem_ball (P : PhysFrame w h L m R δ o) {ζ : ℂ} (hζ : ‖ζ‖ < R) :
    P.c o + ζ / P.lam ∈ Metric.ball (P.c o) (R / P.lam) := by
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos P.lam_pos]
  exact div_lt_div_of_pos_right hζ P.lam_pos

lemma mem_target (P : PhysFrame w h L m R δ o) {ζ : ℂ} (hζ : ‖ζ‖ < R) :
    P.c o + ζ / P.lam ∈ P.c.target :=
  P.sub (Metric.ball_subset_closedBall (P.mem_ball hζ))

lemma pt_mem (P : PhysFrame w h L m R δ o) {ζ : ℂ} (hζ : ‖ζ‖ < R) : P.pt ζ ∈ P.c.source :=
  P.c.map_target (P.mem_target hζ)

lemma c_pt (P : PhysFrame w h L m R δ o) {ζ : ℂ} (hζ : ‖ζ‖ < R) :
    P.c (P.pt ζ) = P.c o + ζ / P.lam := P.c.right_inv (P.mem_target hζ)

lemma lam_ne (P : PhysFrame w h L m R δ o) : (P.lam : ℂ) ≠ 0 := by
  exact_mod_cast P.lam_pos.ne'

lemma pt_continuousOn (P : PhysFrame w h L m R δ o) :
    ContinuousOn P.pt (Metric.ball 0 R) := by
  refine P.c.continuousOn_symm.comp (f := fun ζ : ℂ => P.c o + ζ / P.lam) (by fun_prop)
    fun ζ hζ => ?_
  exact P.mem_target (mem_ball_zero_iff.1 hζ)

/-- The physical coordinate of a point. -/
def coord (P : PhysFrame w h L m R δ o) (x : X) : ℂ := P.lam * (P.c x - P.c o)

lemma coord_pt (P : PhysFrame w h L m R δ o) {ζ : ℂ} (hζ : ‖ζ‖ < R) : P.coord (P.pt ζ) = ζ := by
  have := P.lam_ne
  rw [coord, P.c_pt hζ]
  field_simp
  ring

lemma c_coord (P : PhysFrame w h L m R δ o) (x : X) : P.c o + P.coord x / P.lam = P.c x := by
  have := P.lam_ne
  rw [coord]
  field_simp
  ring

lemma pt_coord (P : PhysFrame w h L m R δ o) {x : X} (hx : x ∈ P.c.source) :
    P.pt (P.coord x) = x := by
  rw [pt, c_coord, P.c.left_inv hx]

/-- The change from the physical coordinate of `P` to the one of `Q`. -/
def trans (P : PhysFrame w h L m R δ o) (Q : PhysFrame w h L m R δ o') (ζ : ℂ) : ℂ :=
  Q.coord (P.pt ζ)

lemma r_nonneg (P : PhysFrame w h L m R δ o) (z : ℂ) : 0 ≤ P.r z := Real.sqrt_nonneg _

lemma dens_pos (P : PhysFrame w h L m R δ o) : 0 < h.dens P.c (P.c o) :=
  h.pos _ P.c_hol _ (P.c.map_source P.mem)

lemma r_sq (P : PhysFrame w h L m R δ o) {z : ℂ} (hz : ‖z‖ < R) :
    P.r z ^ 2 = h.dens P.c (P.c o + z / P.lam) / h.dens P.c (P.c o) :=
  Real.sq_sqrt (div_nonneg (h.pos _ P.c_hol _ (P.mem_target hz)).le P.dens_pos.le)

lemma r_near (P : PhysFrame w h L m R δ o) {z : ℂ} (hz : ‖z‖ < R) : |P.r z - 1| ≤ δ := by
  have h1 := P.dens_near z hz
  rw [← P.r_sq hz] at h1
  have h2 := P.r_nonneg z
  have h3 : P.r z ^ 2 - 1 = (P.r z - 1) * (P.r z + 1) := by ring
  rw [h3, abs_mul, abs_of_nonneg (by linarith : 0 ≤ P.r z + 1)] at h1
  nlinarith [abs_nonneg (P.r z - 1)]

/-- The change of coordinates is holomorphic, and its derivative has the modulus given by the ratio of
the densities. -/
lemma trans_deriv (P : PhysFrame w h L m R δ o) (Q : PhysFrame w h L m R δ o') (hL : 0 < L ^ 2)
    {ζ : ℂ} (hζ : ‖ζ‖ < R) (hQ : P.pt ζ ∈ Q.c.source) (hζ' : ‖P.trans Q ζ‖ < R) :
    DifferentiableAt ℂ (P.trans Q) ζ ∧ deriv (P.trans Q) ζ =
      Q.lam * deriv (fun z => Q.c (P.c.symm z)) (P.c (P.pt ζ)) / P.lam ∧
      ‖deriv (P.trans Q) ζ‖ = P.r ζ / Q.r (P.trans Q ζ) := by
  have hP := P.pt_mem hζ
  set D := deriv (fun z => Q.c (P.c.symm z)) (P.c (P.pt ζ)) with hD
  have h1 : HasDerivAt (fun z => Q.c (P.c.symm z)) D (P.c o + ζ / P.lam) := by
    rw [hD, ← P.c_pt hζ]
    exact (trans_analyticAt P.c_hol Q.c_hol hP hQ).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun ζ : ℂ => P.c o + ζ / P.lam) (1 / P.lam) ζ :=
    ((hasDerivAt_id ζ).div_const _).const_add _
  have h3 : HasDerivAt (P.trans Q) (Q.lam * (D * (1 / P.lam))) ζ :=
    ((h1.comp ζ h2).sub_const (Q.c o')).const_mul (Q.lam : ℂ)
  refine ⟨h3.differentiableAt, by rw [h3.deriv]; ring, ?_⟩
  have hch := h.change _ _ P.c_hol Q.c_hol _ ⟨hP, hQ⟩
  have hdQ := h.pos _ Q.c_hol _ (Q.c.map_source hQ)
  have hP0 := P.dens_pos
  have hQ0 := Q.dens_pos
  have hPl := P.lam_pos
  have hQl := Q.lam_pos
  have e1 := P.r_sq hζ
  have e2 := Q.r_sq hζ'
  rw [← P.c_pt hζ, hch, ← hD] at e1
  rw [trans, Q.c_coord] at e2
  have hrQ : 0 < Q.r (P.trans Q ζ) := by
    refine lt_of_le_of_ne (Q.r_nonneg _) fun h0 => ?_
    rw [trans] at h0
    rw [← h0] at e2
    have := div_pos hdQ hQ0
    rw [← e2] at this
    simp at this
  rw [h3.deriv, ← sq_eq_sq₀ (norm_nonneg _) (div_nonneg (P.r_nonneg _) hrQ.le), div_pow, e1]
  rw [trans, e2]
  simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPl,
    abs_of_pos hQl, norm_one, mul_pow, div_pow, one_pow]
  rw [P.lam_sq, Q.lam_sq]
  have hL' : L ≠ 0 := by
    rintro rfl
    simp at hL
  field_simp

lemma ratio_lt (P : PhysFrame w h L m R δ o) (Q : PhysFrame w h L m R δ o') (hδ : δ ≤ 1 / 4)
    {z z' : ℂ} (hz : ‖z‖ < R) (hz' : ‖z'‖ < R) : P.r z / Q.r z' < 2 := by
  have h1 := abs_le.1 (P.r_near hz)
  have h2 := abs_le.1 (Q.r_near hz')
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- The disc of radius `ρ` around `z` stays inside the disc of `Q`, by continuity along each radius. -/
lemma trans_mem [T2Space X] (P : PhysFrame w h L m R δ o) (Q : PhysFrame w h L m R δ o')
    (hL : 0 < L ^ 2) (hδ : δ ≤ 1 / 4) {ρ : ℝ} {z z' : ℂ} (hz : ‖z‖ + ρ ≤ R)
    (hz' : ‖z'‖ + 2 * ρ < R) (hpt : P.pt z = Q.pt z') {ζ : ℂ} (hζ : ζ ∈ Metric.ball z ρ) :
    ∃ y : ℂ, ‖y - z'‖ ≤ 2 * ‖ζ - z‖ ∧ P.pt ζ = Q.pt y := by
  have hv : ‖ζ - z‖ < ρ := mem_ball_iff_norm.1 hζ
  have hv0 := norm_nonneg (ζ - z)
  set v := ζ - z with hvdef
  set γ : ℝ → ℂ := fun t => z + t * v with hγ
  have hγc : Continuous γ := by fun_prop
  have hγR {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖γ t‖ < R := by
    have h1 : ‖(t : ℂ) * v‖ ≤ ‖v‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left hv0 ht.2
    have := norm_add_le z ((t : ℂ) * v)
    simp only [hγ]
    linarith
  have hyR {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {y : ℂ} (hy : ‖y - z'‖ ≤ 2 * t * ‖v‖) : ‖y‖ < R := by
    have h1 : 2 * t * ‖v‖ ≤ 2 * ‖v‖ := by nlinarith [ht.1, ht.2]
    have := norm_add_le (y - z') z'
    rw [sub_add_cancel] at this
    linarith
  set S : Set ℝ := {t | ∃ y : ℂ, ‖y - z'‖ ≤ 2 * t * ‖v‖ ∧ P.pt (γ t) = Q.pt y} with hS
  have hclosed : IsClosed (S ∩ Icc 0 1) := by
    set B : Set (ℝ × ℂ) := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z' (2 * ρ) with hB
    have hBc : IsCompact B := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hF : ContinuousOn (fun p : ℝ × ℂ => (P.pt (γ p.1), Q.pt p.2)) B := by
      refine ContinuousOn.prodMk ?_ ?_
      · exact P.pt_continuousOn.comp (f := fun p : ℝ × ℂ => γ p.1) (by fun_prop)
          fun p hp => mem_ball_zero_iff.2 (hγR hp.1)
      · refine Q.pt_continuousOn.comp (f := fun p : ℝ × ℂ => p.2) (by fun_prop)
          fun p hp => mem_ball_zero_iff.2 ?_
        have h1 := mem_closedBall_iff_norm.1 hp.2
        have := norm_add_le (p.2 - z') z'
        rw [sub_add_cancel] at this
        linarith
    have hK1 : IsClosed (B ∩ (fun p : ℝ × ℂ => (P.pt (γ p.1), Q.pt p.2)) ⁻¹' diagonal X) :=
      hF.preimage_isClosed_of_isClosed hBc.isClosed isClosed_diagonal
    have hK2 : IsClosed {p : ℝ × ℂ | ‖p.2 - z'‖ ≤ 2 * p.1 * ‖v‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hK : IsCompact ((B ∩ (fun p : ℝ × ℂ => (P.pt (γ p.1), Q.pt p.2)) ⁻¹' diagonal X) ∩
        {p : ℝ × ℂ | ‖p.2 - z'‖ ≤ 2 * p.1 * ‖v‖}) :=
      (hBc.of_isClosed_subset hK1 inter_subset_left).inter_right hK2
    have himg := (hK.image continuous_fst).isClosed
    convert himg using 1
    ext t
    constructor
    · rintro ⟨⟨y, hy, hyt⟩, ht⟩
      refine ⟨(t, y), ⟨⟨⟨ht, mem_closedBall_iff_norm.2 (hy.trans ?_)⟩, hyt⟩, hy⟩, rfl⟩
      nlinarith [ht.1, ht.2]
    · rintro ⟨⟨t', y⟩, ⟨⟨⟨ht, -⟩, hyt⟩, hy⟩, rfl⟩
      exact ⟨⟨y, hy, hyt⟩, ht⟩
  have h0 : (0 : ℝ) ∈ S := ⟨z', by simp, by simpa [hγ] using hpt⟩
  have hstep : ∀ t ∈ S ∩ Ico 0 1, ∀ u ∈ Ioi t, (S ∩ Ioc t u).Nonempty := by
    rintro t ⟨⟨y, hy, hyt⟩, ht⟩ u hu
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hR := hγR ht'
    have hyR' := hyR ht' hy
    have hQs : P.pt (γ t) ∈ Q.c.source := hyt ▸ Q.pt_mem hyR'
    have hty : P.trans Q (γ t) = y := by rw [trans, hyt, Q.coord_pt hyR']
    obtain ⟨hd, -, hn⟩ := P.trans_deriv Q hL hR hQs (hty ▸ hyR')
    have hlt : ‖deriv (P.trans Q) (γ t)‖ < 2 := by
      rw [hn]
      exact P.ratio_lt Q hδ hR (hty ▸ hyR')
    have hev1 := (hasDerivAt_iff_isLittleO.1 hd.hasDerivAt).def (sub_pos.2 hlt)
    have hev2 : ∀ᶠ ξ in 𝓝 (γ t), P.pt ξ ∈ Q.c.source :=
      (P.pt_continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 hR))).eventually (Q.c.open_source.mem_nhds hQs)
    have hev3 := (hγc.continuousAt (x := t)).eventually (hev1.and hev2)
    obtain ⟨t', ⟨h1, h2⟩, h3⟩ := ((hev3.filter_mono (nhdsWithin_le_nhds (s := Ioi t))).and
      (Ioc_mem_nhdsGT hu)).exists
    refine ⟨t', ⟨P.trans Q (γ t'), ?_, (Q.pt_coord h2).symm⟩, h3⟩
    have h4 : ‖γ t' - γ t‖ = (t' - t) * ‖v‖ := by
      have : γ t' - γ t = ((t' - t : ℝ) : ℂ) * v := by
        simp only [hγ]; push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.2 h3.1)]
    have h5 : ‖P.trans Q (γ t') - y‖ ≤ 2 * ‖γ t' - γ t‖ := by
      rw [hty] at h1
      have h6 := norm_add_le (P.trans Q (γ t') - y - (γ t' - γ t) • deriv (P.trans Q) (γ t))
        ((γ t' - γ t) • deriv (P.trans Q) (γ t))
      rw [sub_add_cancel, norm_smul] at h6
      linarith
    have h7 := norm_add_le (P.trans Q (γ t') - y) (y - z')
    rw [sub_add_sub_cancel] at h7
    rw [h4] at h5
    linarith
  obtain ⟨y, hy, hyt⟩ := hclosed.Icc_subset_of_forall_exists_gt h0 hstep
    (right_mem_Icc.2 zero_le_one)
  refine ⟨y, by linarith, ?_⟩
  rw [← hyt]
  simp [hγ, hvdef]

/-- All properties of the change of coordinates on the disc of radius `ρ` around `z`. -/
lemma trans_spec [T2Space X] (P : PhysFrame w h L m R δ o) (Q : PhysFrame w h L m R δ o')
    (hL : 0 < L ^ 2) (hδ : δ ≤ 1 / 4) {ρ : ℝ} {z z' : ℂ} (hz : ‖z‖ + ρ ≤ R)
    (hz' : ‖z'‖ + 2 * ρ < R) (hpt : P.pt z = Q.pt z') {ζ : ℂ} (hζ : ζ ∈ Metric.ball z ρ) :
    ‖ζ‖ < R ∧ ‖P.trans Q ζ‖ < R ∧ P.pt ζ ∈ Q.c.source ∧ ‖P.trans Q ζ - z'‖ ≤ 2 * ‖ζ - z‖ ∧
      P.pt ζ = Q.pt (P.trans Q ζ) := by
  have hv : ‖ζ - z‖ < ρ := mem_ball_iff_norm.1 hζ
  obtain ⟨y, hy, hyt⟩ := P.trans_mem Q hL hδ hz hz' hpt hζ
  have h1 := norm_add_le (ζ - z) z
  rw [sub_add_cancel] at h1
  have h2 := norm_add_le (y - z') z'
  rw [sub_add_cancel] at h2
  have hyR : ‖y‖ < R := by linarith
  have hty : P.trans Q ζ = y := by rw [trans, hyt, Q.coord_pt hyR]
  rw [hty]
  exact ⟨by linarith, hyR, hyt ▸ Q.pt_mem hyR, hy, hyt⟩

end PhysFrame

/-- The change of coordinates between two physical frames around the same point, on a disc of radius
`ρ` around it. -/
theorem exists_transition {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] (E : HolLine X)
      (w : E.HermWeight) (h : SurfMetric X) (L m R' δ : ℝ) (o o' : X), 0 < L ^ 2 → δ ≤ 1 / 4 →
      R + 2 * ρ < R' → ∀ (P : PhysFrame w h L m R' δ o) (Q : PhysFrame w h L m R' δ o') (z z' : ℂ),
      ‖z‖ < R → ‖z'‖ < R → P.pt z = Q.pt z' →
      ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (Metric.ball z ρ) ∧ ψ z = z' ∧
        ∀ ζ ∈ Metric.ball z ρ, ‖ψ ζ - z'‖ ≤ 2 * ‖ζ - z‖ ∧ P.pt ζ = Q.pt (ψ ζ) ∧
          ‖deriv ψ ζ‖ = P.r ζ / Q.r (ψ ζ) := by
  intro X _ _ _ E w h L m R' δ o o' hL hδ hR' P Q z z' hz hz' hpt
  have H {ζ : ℂ} (hζ : ζ ∈ Metric.ball z ρ) :=
    P.trans_spec Q hL hδ (by linarith) (by linarith) hpt hζ
  refine ⟨P.trans Q, fun ζ hζ => ?_, ?_, fun ζ hζ => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := H hζ
    exact (P.trans_deriv Q hL h1 h3 h2).1.differentiableWithinAt
  · rw [PhysFrame.trans, hpt, Q.coord_pt (by linarith)]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := H hζ
    exact ⟨h4, h5, (P.trans_deriv Q hL h1 h3 h2).2.2⟩

/-! ### Estimates in one complex variable -/

/-- Derivatives after an affine change of the variable. -/
lemma iteratedDeriv_affine (j : ℕ) (f : ℂ → ℂ) (a b : ℂ) :
    iteratedDeriv j (fun ζ => f (a * ζ + b)) = fun ζ => a ^ j * iteratedDeriv j f (a * ζ + b) := by
  induction j with
  | zero => simp
  | succ j ih =>
    funext ζ
    rw [iteratedDeriv_succ, ih, deriv_const_mul_field]
    have h1 := deriv_comp_mul_left a (fun x => iteratedDeriv j f (x + b)) ζ
    rw [deriv_comp_add_const] at h1
    rw [h1, iteratedDeriv_succ, smul_eq_mul, pow_succ]
    ring

/-- A holomorphic map whose derivative has modulus almost one is close to a rotation. -/
lemma exists_linear {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ (ψ : ℂ → ℂ) (z : ℂ),
    DifferentiableOn ℂ ψ (Metric.ball z 4) → (∀ ζ ∈ Metric.ball z 4, ‖deriv ψ ζ‖ ≤ 1 + δ) →
    1 - δ ≤ ‖deriv ψ z‖ → ∀ ζ ∈ Metric.closedBall z 2,
      ‖ψ ζ - ψ z - deriv ψ z * (ζ - z)‖ ≤ ε ∧ ‖ζ - z‖ ^ 2 - ‖ψ ζ - ψ z‖ ^ 2 ≤ ε := by
  obtain ⟨δ, hδ, H⟩ := near_const (ρ := 2) (ε := ε / 8) two_pos (by positivity)
  refine ⟨min δ (1 / 2), by positivity, fun ψ z hψ hb h0 ζ hζ => ?_⟩
  have hδ1 := min_le_left δ (1 / 2)
  have hδ2 := min_le_right δ (1 / 2)
  have hpz : ‖deriv ψ z‖ ≠ 0 := by linarith
  have hmap : MapsTo (fun u : ℂ => z + u) (Metric.ball 0 (2 * 2)) (Metric.ball z 4) := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    linarith
  have hG := H (fun u => deriv ψ (z + u))
    ((hψ.deriv Metric.isOpen_ball).comp (by fun_prop) hmap) (fun u hu => (hb _ (hmap hu)).trans (by linarith))
    (by simpa using (by linarith : 1 - δ ≤ ‖deriv ψ z‖))
  simp only [add_zero] at hG
  set a : ℂ := deriv ψ z / ‖deriv ψ z‖
  have ha : ∀ ξ ∈ Metric.closedBall z 2, ‖deriv ψ ξ - a‖ ≤ ε / 8 := by
    intro ξ hξ
    have := hG (ξ - z) (mem_closedBall_zero_iff.2 (mem_closedBall_iff_norm.1 hξ))
    rwa [add_sub_cancel] at this
  have hz2 : z ∈ Metric.closedBall z 2 := Metric.mem_closedBall_self zero_le_two
  have hd : ∀ ξ ∈ Metric.closedBall z 2, HasDerivAt (fun ξ => ψ ξ - a * ξ) (deriv ψ ξ - a) ξ := by
    intro ξ hξ
    have h1 := (hψ.differentiableAt (Metric.isOpen_ball.mem_nhds
      (Metric.closedBall_subset_ball (by norm_num) hξ))).hasDerivAt
    have h2 := h1.sub ((hasDerivAt_id ξ).const_mul a)
    rw [mul_one] at h2
    exact h2
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun ξ hξ => (hd ξ hξ).hasDerivWithinAt) ha (convex_closedBall z 2) hz2 hζ
  have hn : ‖ζ - z‖ ≤ 2 := mem_closedBall_iff_norm.1 hζ
  have h2 : ‖ψ ζ - ψ z - a * (ζ - z)‖ ≤ ε / 4 := by
    have e : ψ ζ - ψ z - a * (ζ - z) = ψ ζ - a * ζ - (ψ z - a * z) := by ring
    rw [e]
    refine h1.trans ?_
    nlinarith
  have h3 := ha z hz2
  constructor
  · have e : ψ ζ - ψ z - deriv ψ z * (ζ - z) =
      (ψ ζ - ψ z - a * (ζ - z)) - (deriv ψ z - a) * (ζ - z) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul h3 hn (norm_nonneg _) (by positivity)
    linarith
  · have ha1 : ‖a‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self hpz]
    have h4 := norm_sub_norm_le (a * (ζ - z)) (ψ ζ - ψ z)
    rw [norm_mul, ha1, one_mul, norm_sub_rev (a * (ζ - z))] at h4
    have h5 := norm_nonneg (ζ - z)
    have h6 := norm_nonneg (ψ ζ - ψ z)
    rcases le_total ‖ζ - z‖ ‖ψ ζ - ψ z‖ with h7 | h7
    · nlinarith
    · nlinarith

/-- The general step: a change of variables close to an affine map, and a factor close to a constant,
give a small change of the derivatives. -/
lemma iteratedDeriv_compare {F G ψ : ℂ → ℂ} {z z' θ a : ℂ} {B η : ℝ} (j : ℕ)
    (hF : DifferentiableOn ℂ F (Metric.ball z' 4)) (hFB : ∀ ξ ∈ Metric.closedBall z' 3, ‖F ξ‖ ≤ B)
    (hψ : DifferentiableOn ℂ ψ (Metric.ball z 2)) (hG : DifferentiableOn ℂ G (Metric.ball z 2))
    (hGθ : ∀ ζ ∈ Metric.closedBall z 1, ‖G ζ - θ‖ ≤ η)
    (hψa : ∀ ζ ∈ Metric.closedBall z 1, ‖ψ ζ - z' - a * (ζ - z)‖ ≤ η)
    (hψ2 : ∀ ζ ∈ Metric.ball z 2, ‖ψ ζ - z'‖ ≤ 2 * ‖ζ - z‖) (ha : ‖a‖ ≤ 2) (hθ : ‖θ‖ = 1) :
    ‖iteratedDeriv j (fun ζ => F (ψ ζ) * G ζ) z - θ * a ^ j * iteratedDeriv j F z'‖ ≤
      j.factorial * (2 * η * B) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hFB z' (Metric.mem_closedBall_self (by norm_num)))
  set A : ℂ → ℂ := fun ζ => a * ζ + (z' - a * z) with hA
  have hAz (ζ : ℂ) : A ζ - z' = a * (ζ - z) := by simp only [hA]; ring
  have hA2 (ζ : ℂ) : ‖A ζ - z'‖ ≤ 2 * ‖ζ - z‖ := by
    rw [hAz, norm_mul]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  have hAzz : A z = z' := by simp only [hA]; ring
  set f₁ : ℂ → ℂ := fun ζ => F (ψ ζ) * G ζ with hf₁
  set f₂ : ℂ → ℂ := fun ζ => θ * F (A ζ) with hf₂
  have hd₁ : DifferentiableOn ℂ f₁ (Metric.ball z 2) := by
    refine (hF.comp hψ fun ζ hζ => ?_).mul hG
    have h1 := hψ2 ζ hζ
    have h2 := mem_ball_iff_norm.1 hζ
    exact mem_ball_iff_norm.2 (by linarith)
  have hd₂ : DifferentiableOn ℂ f₂ (Metric.ball z 2) := by
    refine (hF.comp (by fun_prop) fun ζ hζ => ?_).const_mul θ
    have h1 := hA2 ζ
    have h2 := mem_ball_iff_norm.1 hζ
    exact mem_ball_iff_norm.2 (by linarith)
  have hz : Metric.ball z 2 ∈ 𝓝 z := Metric.ball_mem_nhds z two_pos
  have e2 : iteratedDeriv j f₂ z = θ * a ^ j * iteratedDeriv j F z' := by
    rw [hf₂, iteratedDeriv_const_mul_field, iteratedDeriv_affine]
    have := hAzz
    simp only [hA] at this
    simp only [this]
    ring
  rw [← e2, ← iteratedDeriv_sub (hd₁.analyticAt hz).contDiffAt (hd₂.analyticAt hz).contDiffAt]
  have hcb : Metric.closedBall z 1 ⊆ Metric.ball z 2 := Metric.closedBall_subset_ball (by norm_num)
  have hF' : ∀ ξ ∈ Metric.closedBall z' 2, ‖deriv F ξ‖ ≤ B := by
    intro ξ hξ
    have hξ' := mem_closedBall_iff_norm.1 hξ
    have hsub : Metric.closedBall ξ 1 ⊆ Metric.closedBall z' 3 :=
      Metric.closedBall_subset_closedBall' (by rw [dist_eq_norm]; linarith)
    have hd : DiffContOnCl ℂ F (Metric.ball ξ 1) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball ξ one_ne_zero]
      exact hF.mono (hsub.trans (Metric.closedBall_subset_ball (by norm_num)))
    simpa using norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hd
      fun y hy => hFB y (hsub (Metric.sphere_subset_closedBall hy))
  have hD : ∀ ζ ∈ Metric.closedBall z 1, ‖(f₁ - f₂) ζ‖ ≤ 2 * η * B := by
    intro ζ hζ
    have hn := mem_closedBall_iff_norm.1 hζ
    have h1 := hψ2 ζ (hcb hζ)
    have h2 := hA2 ζ
    have hm1 : ψ ζ ∈ Metric.closedBall z' 2 := mem_closedBall_iff_norm.2 (by linarith)
    have hm2 : A ζ ∈ Metric.closedBall z' 2 := mem_closedBall_iff_norm.2 (by linarith)
    have h3 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := F) (C := B)
      (fun ξ hξ => hF.differentiableAt (Metric.isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball (by norm_num) hξ))) hF' (convex_closedBall z' 2) hm2 hm1
    have h4 : ‖ψ ζ - A ζ‖ ≤ η := by
      have e : ψ ζ - A ζ = ψ ζ - z' - a * (ζ - z) := by rw [← hAz]; ring
      rw [e]
      exact hψa ζ hζ
    have e : (f₁ - f₂) ζ = F (ψ ζ) * (G ζ - θ) + θ * (F (ψ ζ) - F (A ζ)) := by
      simp only [hf₁, hf₂, Pi.sub_apply]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hθ, one_mul]
    have h5 := mul_le_mul (hFB _ (Metric.closedBall_subset_closedBall (by norm_num) hm1))
      (hGθ ζ hζ) (norm_nonneg _) hB
    have h6 := mul_le_mul_of_nonneg_left h4 hB
    linarith
  have hdc : DiffContOnCl ℂ (f₁ - f₂) (Metric.ball z 1) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z one_ne_zero]
    exact (hd₁.sub hd₂).mono hcb
  simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j one_pos hdc
    fun y hy => hD y (Metric.sphere_subset_closedBall hy)

/-! ### The change of frames -/

namespace PhysFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}
  {w : E.HermWeight} {h : SurfMetric X} {L m R δ : ℝ} {o o' : X}

lemma t_norm (P : PhysFrame w h L m R δ o) {ζ : ℂ} (hζ : ‖ζ‖ < R) {i : E.ι}
    (hi : P.pt ζ ∈ (E.chart i).source) :
    w.w i (P.pt ζ) * ‖P.frame.t i (P.pt ζ)‖ ^ 2 = Real.exp (-P.pot ζ) :=
  P.frame.norm i _ (P.mem_ball hζ) hi

lemma frame_t_ne (P : PhysFrame w h L m R δ o) {ζ : ℂ} (hζ : ‖ζ‖ < R) {i : E.ι}
    (hi : P.pt ζ ∈ (E.chart i).source) : P.frame.t i (P.pt ζ) ≠ 0 := by
  intro h0
  have h1 := P.t_norm hζ hi
  rw [h0] at h1
  simp at h1
  exact (Real.exp_ne_zero _) h1.symm

/-- The quotient of the two frames at a point. -/
def quot (P : PhysFrame w h L m R δ o) (Q : PhysFrame w h L m R δ o') (x : X) : ℂ :=
  Q.frame.t (E.idx x) x / P.frame.t (E.idx x) x

lemma quot_eq (P : PhysFrame w h L m R δ o) (Q : PhysFrame w h L m R δ o') {ζ ζ' : ℂ}
    (hζ : ‖ζ‖ < R) (hζ' : ‖ζ'‖ < R) (hpt : P.pt ζ = Q.pt ζ') {i : E.ι}
    (hi : P.pt ζ ∈ (E.chart i).source) :
    P.quot Q (P.pt ζ) = Q.frame.t i (P.pt ζ) / P.frame.t i (P.pt ζ) := by
  have hj := E.idx_mem (P.pt ζ)
  have h1 : P.frame.t i (P.pt ζ) = E.g i (E.idx (P.pt ζ)) (P.pt ζ) *
      P.frame.t (E.idx (P.pt ζ)) (P.pt ζ) := P.frame.change i _ _ (P.mem_ball hζ) hi hj
  have h2 : Q.frame.t i (P.pt ζ) = E.g i (E.idx (P.pt ζ)) (P.pt ζ) *
      Q.frame.t (E.idx (P.pt ζ)) (P.pt ζ) := by
    have := Q.frame.change i (E.idx (P.pt ζ)) _ (Q.mem_ball hζ')
    change Q.pt ζ' ∈ _ → Q.pt ζ' ∈ _ → Q.frame.t i (Q.pt ζ') = E.g i _ (Q.pt ζ') *
      Q.frame.t _ (Q.pt ζ') at this
    rw [← hpt] at this
    exact this hi hj
  rw [quot, h1, h2, mul_div_mul_left _ _ (E.g_ne i _ _ ⟨hi, hj⟩)]

lemma quot_norm (P : PhysFrame w h L m R δ o) (Q : PhysFrame w h L m R δ o') {ζ ζ' : ℂ}
    (hζ : ‖ζ‖ < R) (hζ' : ‖ζ'‖ < R) (hpt : P.pt ζ = Q.pt ζ') :
    ‖P.quot Q (P.pt ζ)‖ = Real.exp ((P.pot ζ - Q.pot ζ') / 2) := by
  have hj := E.idx_mem (P.pt ζ)
  have h1 := P.t_norm hζ hj
  have h2 := Q.t_norm (i := E.idx (P.pt ζ)) hζ' (hpt ▸ hj)
  rw [← hpt] at h2
  have hw := w.pos _ _ hj
  have h3 := norm_pos_iff.2 (P.frame_t_ne hζ hj)
  rw [quot, norm_div, ← sq_eq_sq₀ (by positivity) (Real.exp_pos _).le, ← Real.exp_nat_mul]
  have e : ((2 : ℕ) : ℝ) * ((P.pot ζ - Q.pot ζ') / 2) = -Q.pot ζ' - -P.pot ζ := by
    push_cast; ring
  rw [e, Real.exp_sub, ← h1, ← h2]
  field_simp

/-- The change of the normalized frames, as a function of the physical coordinate of `P`. -/
def chg (P : PhysFrame w h L m R δ o) (Q : PhysFrame w h L m R δ o') (z z' ζ : ℂ) : ℂ :=
  P.quot Q (P.pt ζ) * exp ((-(m * (ζ * conj z)) + (m * ‖z‖ ^ 2 - P.pot z / 2 : ℝ)) -
    (-(m * (P.trans Q ζ * conj z')) + (m * ‖z'‖ ^ 2 - Q.pot z' / 2 : ℝ)))

lemma ncoef_chg (P : PhysFrame w h L m R δ o) (Q : PhysFrame w h L m R δ o') {z z' ζ : ℂ}
    (hζ' : ‖P.trans Q ζ‖ < R) (hpt : P.pt ζ = Q.pt (P.trans Q ζ)) (s : E.ι → X → ℂ) :
    P.ncoef z s ζ = Q.ncoef z' s (P.trans Q ζ) * P.chg Q z z' ζ := by
  have hj := E.idx_mem (P.pt ζ)
  have hne := Q.frame_t_ne (i := E.idx (P.pt ζ)) hζ' (hpt ▸ hj)
  have h1 : P.coef s ζ = Q.coef s (P.trans Q ζ) * P.quot Q (P.pt ζ) := by
    rw [← hpt] at hne
    rw [coef, coef, ← hpt, quot]
    field_simp
  rw [ncoef, ncoef, chg, h1, Complex.exp_sub]
  have := Complex.exp_ne_zero
    (-(m * (P.trans Q ζ * conj z')) + (m * ‖z'‖ ^ 2 - Q.pot z' / 2 : ℝ))
  field_simp

lemma chg_norm (P : PhysFrame w h L m R δ o) (Q : PhysFrame w h L m R δ o') {z z' ζ : ℂ}
    (hζ : ‖ζ‖ < R) (hζ' : ‖P.trans Q ζ‖ < R) (hpt : P.pt ζ = Q.pt (P.trans Q ζ)) :
    ‖P.chg Q z z' ζ‖ = Real.exp (m / 2 * (‖ζ - z‖ ^ 2 - ‖P.trans Q ζ - z'‖ ^ 2) +
      ((P.pot ζ - m * ‖ζ‖ ^ 2) - (P.pot z - m * ‖z‖ ^ 2) -
        (Q.pot (P.trans Q ζ) - m * ‖P.trans Q ζ‖ ^ 2) + (Q.pot z' - m * ‖z'‖ ^ 2)) / 2) := by
  have hre (a b : ℂ) : (a * conj b).re = (‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2) / 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_sub]
    ring
  rw [chg, norm_mul, P.quot_norm Q hζ hζ' hpt, Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp only [sub_re, add_re, neg_re, ofReal_re, re_ofReal_mul, hre]
  ring

lemma pt_eventually (P : PhysFrame w h L m R δ o) (Q : PhysFrame w h L m R δ o') (hL : 0 < L ^ 2)
    {ζ : ℂ} (hζ : ‖ζ‖ < R) (hQ : P.pt ζ ∈ Q.c.source) (hζ' : ‖P.trans Q ζ‖ < R) {U : Set X}
    (hU : IsOpen U) (hζU : P.pt ζ ∈ U) :
    ∀ᶠ ξ in 𝓝 ζ, ‖ξ‖ < R ∧ P.pt ξ ∈ U ∧ ‖P.trans Q ξ‖ < R ∧ P.pt ξ = Q.pt (P.trans Q ξ) := by
  have h1 : Metric.ball (0 : ℂ) R ∈ 𝓝 ζ := Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hζ)
  have h2 := P.pt_continuousOn.continuousAt h1
  have h3 := (P.trans_deriv Q hL hζ hQ hζ').1.continuousAt.norm.eventually_lt_const hζ'
  filter_upwards [h1, h2.eventually (Q.c.open_source.mem_nhds hQ),
    h2.eventually (hU.mem_nhds hζU), h3] with ξ g1 g2 g3 g4
  exact ⟨mem_ball_zero_iff.1 g1, g3, g4, (Q.pt_coord g2).symm⟩

lemma chg_differentiableAt (P : PhysFrame w h L m R δ o) (Q : PhysFrame w h L m R δ o')
    (hL : 0 < L ^ 2) {z z' ζ : ℂ} (hζ : ‖ζ‖ < R) (hQ : P.pt ζ ∈ Q.c.source)
    (hζ' : ‖P.trans Q ζ‖ < R) : DifferentiableAt ℂ (P.chg Q z z') ζ := by
  have hd := (P.trans_deriv Q hL hζ hQ hζ').1
  have hpt : P.pt ζ = Q.pt (P.trans Q ζ) := (Q.pt_coord hQ).symm
  set i := E.idx (P.pt ζ) with hidef
  have hi : P.pt ζ ∈ (E.chart i).source := E.idx_mem _
  have h1 : DifferentiableAt ℂ (fun ξ => P.frame.t i (P.pt ξ)) ζ := by
    have := (P.frame.hol i _ (P.mem_ball hζ) hi).differentiableAt
    exact DifferentiableAt.comp (g := fun y => P.frame.t i (P.c.symm y))
      (f := fun ξ : ℂ => P.c o + ξ / P.lam) ζ this (by fun_prop)
  have h2 : DifferentiableAt ℂ (fun ξ => Q.frame.t i (Q.pt (P.trans Q ξ))) ζ := by
    have := (Q.frame.hol i _ (Q.mem_ball hζ') (show Q.pt _ ∈ _ from hpt ▸ hi)).differentiableAt
    exact DifferentiableAt.comp (g := fun y => Q.frame.t i (Q.c.symm y))
      (f := fun ξ : ℂ => Q.c o' + P.trans Q ξ / Q.lam) ζ this ((hd.div_const _).const_add _)
  have hq : DifferentiableAt ℂ (fun ξ => P.quot Q (P.pt ξ)) ζ := by
    refine (h2.div h1 (P.frame_t_ne hζ hi)).congr_of_eventuallyEq ?_
    filter_upwards [P.pt_eventually Q hL hζ hQ hζ' (E.chart i).open_source hi] with ξ hξ
    obtain ⟨g1, g2, g3, g4⟩ := hξ
    simp only [Pi.div_apply]
    rw [P.quot_eq Q g1 g3 g4 g2, ← g4]
  unfold chg
  fun_prop

/-- The phase of the change of frames. -/
def gauge (P : PhysFrame w h L m R δ o) (Q : PhysFrame w h L m R δ o') (z z' : ℂ) : ℂ :=
  P.quot Q (P.pt z) * (Real.exp ((Q.pot z' - P.pot z) / 2) : ℝ)

/-- The phase of the change of coordinates. -/
def rot (P : PhysFrame w h L m R δ o) (Q : PhysFrame w h L m R δ o') (z z' : ℂ) : ℂ :=
  deriv (P.trans Q) z * (Q.r z' / P.r z : ℝ)

lemma chg_self (P : PhysFrame w h L m R δ o) (Q : PhysFrame w h L m R δ o') {z z' : ℂ}
    (hz : P.trans Q z = z') : P.chg Q z z' z = P.gauge Q z z' := by
  rw [chg, gauge, hz, mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq, ofReal_exp]
  congr 2
  push_cast
  ring

lemma ncoef_differentiableOn (P : PhysFrame w h L m R δ o) (z : ℂ) {s : E.ι → X → ℂ}
    (hs : E.IsHol s) : DifferentiableOn ℂ (P.ncoef z s) (Metric.ball 0 R) := by
  have := P.coef_hol hs
  unfold ncoef
  fun_prop

/-- The coefficient in a normalized frame is bounded near the centre. -/
lemma ncoef_le (P : PhysFrame w h L m R δ o) (hm : 0 ≤ m) (hδ : δ ≤ 1) {z ζ : ℂ} (hz : ‖z‖ < R)
    (hζ : ‖ζ‖ < R) (hzζ : ‖ζ - z‖ ≤ 3) {s : E.ι → X → ℂ} (hs : E.IsHol s) {M : ℝ} (hM : 0 ≤ M)
    (hsM : ∀ x, w.nsq s x ≤ M ^ 2) : ‖P.ncoef z s ζ‖ ≤ M * Real.exp ((9 * m + 2) / 2) := by
  have h1 := P.nsq_eq hs.1 hζ
  have h2 := hsM (P.pt ζ)
  rw [h1] at h2
  change ‖P.coef s ζ‖ ^ 2 * Real.exp (-P.pot ζ) ≤ _ at h2
  have h3 := abs_le.1 (P.near ζ hζ)
  have h4 := abs_le.1 (P.near z hz)
  change -δ ≤ P.pot ζ - _ ∧ P.pot ζ - _ ≤ δ at h3
  change -δ ≤ P.pot z - _ ∧ P.pot z - _ ≤ δ at h4
  have hre : (ζ * conj z).re = (‖ζ‖ ^ 2 + ‖z‖ ^ 2 - ‖ζ - z‖ ^ 2) / 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_sub]
    ring
  have h9 : ‖ζ - z‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg (ζ - z)]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), ncoef, norm_mul, Complex.norm_exp, mul_pow,
    mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have e : ‖P.coef s ζ‖ ^ 2 = ‖P.coef s ζ‖ ^ 2 * Real.exp (-P.pot ζ) * Real.exp (P.pot ζ) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  rw [e, mul_assoc, ← Real.exp_add]
  refine mul_le_mul h2 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  simp only [add_re, neg_re, ofReal_re, re_ofReal_mul, hre]
  push_cast
  have := mul_le_mul_of_nonneg_left h9 hm
  linarith [h3.2, h4.1]

end PhysFrame

/-- The phases of the squared frames. -/
lemma PhysFrame.gauge_sq {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}
    {w : E.HermWeight} {h : SurfMetric X} {L R δ : ℝ} {o o' : X}
    (P : PhysFrame w h L 1 R δ o) (Q : PhysFrame w h L 1 R δ o') (hL : 0 < L ^ 2) (hδ : δ ≤ 1 / 2)
    {z z' : ℂ} (hz : ‖z‖ < R) (hz' : ‖z'‖ < R) (hQ : P.pt z ∈ Q.c.source) (ht : P.trans Q z = z') :
    (P.sq hL hδ).gauge (Q.sq hL hδ) z z' = P.gauge Q z z' ^ 2 * P.rot Q z z' := by
  have hP := P.pt_mem hz
  have hrP : 0 < P.r z := by linarith [(abs_le.1 (P.r_near hz)).1]
  have hrQ : 0 < Q.r z' := by linarith [(abs_le.1 (Q.r_near hz')).1]
  set i := E.idx (P.pt z) with hidef
  have hi : P.pt z ∈ (E.chart i).source := E.idx_mem _
  have hc := deriv_trans_trans (E.chart_hol i) P.c_hol Q.c_hol hi hP hQ
  have hne := deriv_trans_ne_zero (E.chart_hol i) P.c_hol hi hP
  obtain ⟨-, hd, -⟩ := P.trans_deriv Q hL hz hQ (ht ▸ hz')
  have e1 : (P.sq hL hδ).pot z = 2 * P.pot z + 2 * Real.log (P.r z) := by
    have a1 : 2 * Real.log (P.r z) = Real.log (P.r z ^ 2) := by rw [Real.log_pow]; norm_num
    rw [a1, P.r_sq hz]
    rfl
  have e2 : (Q.sq hL hδ).pot z' = 2 * Q.pot z' + 2 * Real.log (Q.r z') := by
    have a1 : 2 * Real.log (Q.r z') = Real.log (Q.r z' ^ 2) := by rw [Real.log_pow]; norm_num
    rw [a1, Q.r_sq hz']
    rfl
  have e3 : (P.sq hL hδ).quot (Q.sq hL hδ) (P.pt z) =
      (Q.frame.t i (P.pt z) ^ 2 *
        (Q.lam * deriv (fun z => Q.c ((E.chart i).symm z)) (E.chart i (P.pt z)))) /
      (P.frame.t i (P.pt z) ^ 2 *
        (P.lam * deriv (fun z => P.c ((E.chart i).symm z)) (E.chart i (P.pt z)))) := rfl
  have e4 : ((Q.sq hL hδ).pot z' - (P.sq hL hδ).pot z) / 2 =
      (Q.pot z' - P.pot z) / 2 + (Q.pot z' - P.pot z) / 2 + Real.log (Q.r z') -
        Real.log (P.r z) := by
    rw [e1, e2]; ring
  have hlP := P.lam_ne
  have htP := P.frame_t_ne hz hi
  have hrPc : (P.r z : ℂ) ≠ 0 := by exact_mod_cast hrP.ne'
  change (P.sq hL hδ).quot (Q.sq hL hδ) (P.pt z) * _ = _
  rw [e3, e4, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hrP, Real.exp_log hrQ, gauge,
    rot, hd, hc, quot, ← hidef]
  push_cast
  field_simp

/-- **Jets in two physical frames**, with explicit phases, for one line. -/
theorem jet_compare_aux (N : ℕ) {m : ℝ} (R : ℝ) {ε : ℝ} (hm : 1 ≤ m) (hε : 0 < ε) :
    ∃ R₀ δ₀ : ℝ, R ≤ R₀ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] (E : HolLine X)
      (w : E.HermWeight) (h : SurfMetric X) (L R' δ : ℝ) (o o' : X), 0 < L ^ 2 → δ ≤ δ₀ →
      R₀ ≤ R' → ∀ (P : PhysFrame w h L m R' δ o) (Q : PhysFrame w h L m R' δ o') (z z' : ℂ),
      ‖z‖ < R → ‖z'‖ < R → P.pt z = Q.pt z' →
      ‖P.gauge Q z z'‖ = 1 ∧ ‖P.rot Q z z'‖ = 1 ∧ ∀ j ≤ N, ∀ s, E.IsHol s → ∀ M : ℝ, 0 ≤ M →
        (∀ x, w.nsq s x ≤ M ^ 2) →
          ‖P.jet j z s - P.gauge Q z z' * P.rot Q z z' ^ j * Q.jet j z' s‖ ≤ ε * M := by
  set K : ℝ := 2 ^ N * (N.factorial * (2 * Real.exp ((9 * m + 2) / 2))) with hK
  have hK0 : 0 < K := by positivity
  set η : ℝ := ε / K with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ₂, hδ₂, H₂⟩ := near_const (ρ := 1) (ε := η) one_pos hη0
  have hlog : 0 < Real.log (1 + δ₂) := Real.log_pos (by linarith)
  set ε₁ : ℝ := min η (Real.log (1 + δ₂) / m) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hη0 (by positivity)
  obtain ⟨δ₃, hδ₃, H₃⟩ := exists_linear hε₁0
  refine ⟨R + 9, min (1 / 4) (min (Real.log (1 + δ₂) / 4) (δ₃ / 4)), by linarith, by positivity,
    min_le_left _ _, ?_⟩
  intro X _ _ _ E w h L R' δ o o' hL hδ hR' P Q z z' hz hz' hpt
  have hδ1 : δ ≤ 1 / 4 := hδ.trans (min_le_left _ _)
  have hδ2 : δ ≤ Real.log (1 + δ₂) / 4 :=
    hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : δ ≤ δ₃ / 4 := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hzR : ‖z‖ < R' := by linarith
  have hzR' : ‖z'‖ < R' := by linarith
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (P.near z hzR)
  have S {ζ : ℂ} (hζ : ζ ∈ Metric.ball z 4) :=
    P.trans_spec Q hL hδ1 (by linarith) (by linarith) hpt hζ
  have hψz : P.trans Q z = z' := by rw [PhysFrame.trans, hpt, Q.coord_pt hzR']
  have hz4 : z ∈ Metric.ball z 4 := Metric.mem_ball_self (by norm_num)
  have hrat {ζ ζ' : ℂ} (hζ : ‖ζ‖ < R') (hζ' : ‖ζ'‖ < R') :
      1 - δ₃ ≤ P.r ζ / Q.r ζ' ∧ P.r ζ / Q.r ζ' ≤ 1 + δ₃ := by
    have h1 := abs_le.1 (P.r_near hζ)
    have h2 := abs_le.1 (Q.r_near hζ')
    have h3 : 0 < Q.r ζ' := by linarith
    rw [le_div_iff₀ h3, div_le_iff₀ h3]
    constructor
    · by_cases h4 : δ₃ ≤ 1
      · nlinarith
      · nlinarith
    · nlinarith
  have hψd : DifferentiableOn ℂ (P.trans Q) (Metric.ball z 4) := fun ζ hζ =>
    (P.trans_deriv Q hL (S hζ).1 (S hζ).2.2.1 (S hζ).2.1).1.differentiableWithinAt
  have hψn {ζ : ℂ} (hζ : ζ ∈ Metric.ball z 4) :
      ‖deriv (P.trans Q) ζ‖ = P.r ζ / Q.r (P.trans Q ζ) :=
    (P.trans_deriv Q hL (S hζ).1 (S hζ).2.2.1 (S hζ).2.1).2.2
  have hlin := H₃ (P.trans Q) z hψd (fun ζ hζ => (hψn hζ).trans_le (hrat (S hζ).1 (S hζ).2.1).2)
    ((hrat (S hz4).1 (S hz4).2.1).1.trans_eq (hψn hz4).symm)
  rw [hψz] at hlin
  have hGd : DifferentiableOn ℂ (P.chg Q z z') (Metric.ball z 4) := fun ζ hζ =>
    (P.chg_differentiableAt Q hL (S hζ).1 (S hζ).2.2.1 (S hζ).2.1).differentiableWithinAt
  have hb42 : Metric.ball z 2 ⊆ Metric.ball z 4 := Metric.ball_subset_ball (by norm_num)
  have hGle : ∀ ζ ∈ Metric.ball z 2, ‖P.chg Q z z' ζ‖ ≤ 1 + δ₂ := by
    intro ζ hζ
    obtain ⟨g1, g2, -, -, g5⟩ := S (hb42 hζ)
    rw [P.chg_norm Q g1 g2 g5, ← Real.le_log_iff_exp_le (by linarith)]
    have a1 := (hlin ζ (Metric.ball_subset_closedBall hζ)).2
    have a2 : ε₁ ≤ Real.log (1 + δ₂) / m := min_le_right _ _
    have a3 : m / 2 * (‖ζ - z‖ ^ 2 - ‖P.trans Q ζ - z'‖ ^ 2) ≤ Real.log (1 + δ₂) / 2 := by
      calc _ ≤ m / 2 * (Real.log (1 + δ₂) / m) :=
            mul_le_mul_of_nonneg_left (a1.trans a2) (by positivity)
        _ = _ := by field_simp
    have b1 := (abs_le.1 (P.near ζ g1)).2
    have b2 := (abs_le.1 (P.near z hzR)).1
    have b3 := (abs_le.1 (Q.near _ g2)).1
    have b4 := (abs_le.1 (Q.near z' hzR')).2
    change P.pot ζ - _ ≤ δ at b1
    change -δ ≤ P.pot z - _ at b2
    change -δ ≤ Q.pot (P.trans Q ζ) - _ at b3
    change Q.pot z' - _ ≤ δ at b4
    linarith
  have hGz : P.chg Q z z' z = P.gauge Q z z' := P.chg_self Q hψz
  have hG1 : ‖P.gauge Q z z'‖ = 1 := by
    rw [← hGz, P.chg_norm Q (S hz4).1 (S hz4).2.1 (S hz4).2.2.2.2, hψz]
    simp
  have hrP : 0 < P.r z := by linarith [(abs_le.1 (P.r_near hzR)).1]
  have hrQ : 0 < Q.r z' := by linarith [(abs_le.1 (Q.r_near hzR')).1]
  have hψz' := hψn hz4
  rw [hψz] at hψz'
  refine ⟨hG1, ?_, ?_⟩
  · rw [PhysFrame.rot, norm_mul, hψz', Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hrQ hrP)]
    field_simp
  intro j hj s hs M hM hsM
  have hGθ : ∀ ζ ∈ Metric.closedBall z 1, ‖P.chg Q z z' ζ - P.gauge Q z z'‖ ≤ η := by
    intro ζ hζ
    have hmap : MapsTo (fun u : ℂ => z + u) (Metric.ball 0 (2 * 1)) (Metric.ball z 2) := by
      intro u hu
      rw [mem_ball_zero_iff] at hu
      rw [mem_ball_iff_norm, add_sub_cancel_left]
      linarith
    have := H₂ (fun u => P.chg Q z z' (z + u))
      ((hGd.mono hb42).comp (by fun_prop) hmap) (fun u hu => hGle _ (hmap hu))
      (by simp only [add_zero, hGz, hG1]; linarith) (ζ - z)
      (mem_closedBall_zero_iff.2 (mem_closedBall_iff_norm.1 hζ))
    simpa [hGz, hG1] using this
  set F := Q.ncoef z' s with hF
  set B : ℝ := M * Real.exp ((9 * m + 2) / 2) with hB
  have hFd : DifferentiableOn ℂ F (Metric.ball z' 4) := by
    refine (Q.ncoef_differentiableOn z' hs).mono fun ξ hξ => mem_ball_zero_iff.2 ?_
    have h1 := mem_ball_iff_norm.1 hξ
    have h2 := norm_add_le (ξ - z') z'
    rw [sub_add_cancel] at h2
    linarith
  have hFB : ∀ ξ ∈ Metric.closedBall z' 3, ‖F ξ‖ ≤ B := by
    intro ξ hξ
    have h1 := mem_closedBall_iff_norm.1 hξ
    have h2 := norm_add_le (ξ - z') z'
    rw [sub_add_cancel] at h2
    exact Q.ncoef_le (by linarith) (by linarith) hzR' (by linarith) h1 hs hM hsM
  have hmain := iteratedDeriv_compare (a := deriv (P.trans Q) z) j hFd hFB (hψd.mono hb42)
    (hGd.mono hb42) hGθ
    (fun ζ hζ => (hlin ζ (Metric.closedBall_subset_closedBall (by norm_num) hζ)).1.trans
      (min_le_left _ _))
    (fun ζ hζ => (S (hb42 hζ)).2.2.2.1)
    (by rw [hψz']; exact (P.ratio_lt Q hδ1 hzR hzR').le) hG1
  have hev : P.ncoef z s =ᶠ[𝓝 z] fun ζ => F (P.trans Q ζ) * P.chg Q z z' ζ := by
    filter_upwards [Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 4)] with ζ hζ
    exact P.ncoef_chg Q (S hζ).2.1 (S hζ).2.2.2.2 s
  rw [← hev.iteratedDeriv_eq j] at hmain
  set cj : ℝ := √(m ^ j * j.factorial) with hcj
  have hfac : (1 : ℝ) ≤ j.factorial := by exact_mod_cast j.factorial_pos
  have hcj1 : 1 ≤ cj := by
    rw [hcj, Real.one_le_sqrt]
    nlinarith [one_le_pow₀ hm (n := j)]
  have hcjc : (cj : ℂ) ≠ 0 := by exact_mod_cast (by linarith : cj ≠ 0)
  have hrPc : (P.r z : ℂ) ≠ 0 := by exact_mod_cast hrP.ne'
  have hrQc : (Q.r z' : ℂ) ≠ 0 := by exact_mod_cast hrQ.ne'
  have e : P.jet j z s - P.gauge Q z z' * P.rot Q z z' ^ j * Q.jet j z' s =
      ((cj * P.r z ^ j : ℝ) : ℂ)⁻¹ * (iteratedDeriv j (P.ncoef z s) z -
        P.gauge Q z z' * deriv (P.trans Q) z ^ j * iteratedDeriv j F z') := by
    rw [PhysFrame.jet, PhysFrame.jet, PhysFrame.rot, ← hcj, ← hF]
    push_cast
    rw [mul_pow, div_pow]
    field_simp
  have hinv : ‖((cj * P.r z ^ j : ℝ) : ℂ)⁻¹‖ ≤ 2 ^ N := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : (1 / 2 : ℝ) ^ j ≤ P.r z ^ j :=
      pow_le_pow_left₀ (by norm_num) (by linarith [(abs_le.1 (P.r_near hzR)).1]) j
    have h2 : (1 / 2 : ℝ) ^ j ≤ cj * P.r z ^ j :=
      h1.trans (le_mul_of_one_le_left (by positivity) hcj1)
    calc (cj * P.r z ^ j)⁻¹ ≤ ((1 / 2 : ℝ) ^ j)⁻¹ := inv_anti₀ (by positivity) h2
      _ = 2 ^ j := by rw [one_div, inv_pow, inv_inv]
      _ ≤ 2 ^ N := pow_le_pow_right₀ one_le_two hj
  rw [e, norm_mul]
  have hjN : (j.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hj
  calc _ ≤ 2 ^ N * (N.factorial * (2 * η * B)) :=
        mul_le_mul hinv (hmain.trans (mul_le_mul_of_nonneg_right hjN (by positivity)))
          (norm_nonneg _) (by positivity)
    _ = η * K * M := by rw [hB, hK]; ring
    _ = ε * M := by rw [hη, div_mul_cancel₀ _ hK0.ne']

/-- **Jets in two physical frames.** `θ` and `ρ` are the phases of the change of frames and of the
change of coordinates. -/
theorem jet_compare (N : ℕ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ R₀ δ₀ : ℝ, R ≤ R₀ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] (E : HolLine X)
      (w : E.HermWeight) (h : SurfMetric X) (L R' δ : ℝ) (o o' : X) (hL : 0 < L ^ 2)
      (hδ : δ ≤ 1 / 2), δ ≤ δ₀ → R₀ ≤ R' →
      ∀ (P : PhysFrame w h L 1 R' δ o) (Q : PhysFrame w h L 1 R' δ o') (z z' : ℂ),
      ‖z‖ < R → ‖z'‖ < R → P.pt z = Q.pt z' →
      ∃ θ ρ : ℂ, ‖θ‖ = 1 ∧ ‖ρ‖ = 1 ∧ ∀ j ≤ N,
        (∀ s, E.IsHol s → ∀ M : ℝ, 0 ≤ M → (∀ x, w.nsq s x ≤ M ^ 2) →
          ‖P.jet j z s - θ * ρ ^ j * Q.jet j z' s‖ ≤ ε * M) ∧
        (∀ s, E.sqK.IsHol s → ∀ M : ℝ, 0 ≤ M →
          (∀ x, (w.sqK (h.scale (L ^ 2) hL)).nsq s x ≤ M ^ 2) →
          ‖(P.sq hL hδ).jet j z s - θ ^ 2 * ρ ^ (j + 1) * (Q.sq hL hδ).jet j z' s‖ ≤ ε * M) := by
  obtain ⟨R₁, δ₁, hR₁, hδ₁, hδ₁', H₁⟩ := jet_compare_aux N R le_rfl hε
  obtain ⟨R₂, δ₂, hR₂, hδ₂, hδ₂', H₂⟩ := jet_compare_aux N R one_le_two hε
  refine ⟨max R₁ R₂, min δ₁ (δ₂ / 4), hR₁.trans (le_max_left _ _), by positivity,
    (min_le_left _ _).trans hδ₁', ?_⟩
  intro X _ _ _ E w h L R' δ o o' hL hδ hδ₀ hR' P Q z z' hz hz' hpt
  have hzR : ‖z‖ < R' := by linarith [le_max_left R₁ R₂]
  have hzR' : ‖z'‖ < R' := by linarith [le_max_left R₁ R₂]
  have h1 := H₁ X E w h L R' δ o o' hL (hδ₀.trans (min_le_left _ _))
    ((le_max_left _ _).trans hR') P Q z z' hz hz' hpt
  have h2 := H₂ X E.sqK (w.sqK (h.scale (L ^ 2) hL)) h L R' (4 * δ) o o' hL
    (by linarith [min_le_right δ₁ (δ₂ / 4)]) ((le_max_right _ _).trans hR')
    (P.sq hL hδ) (Q.sq hL hδ) z z' hz hz' hpt
  have hg := P.gauge_sq Q hL hδ hzR hzR' (hpt ▸ Q.pt_mem hzR')
    (by rw [PhysFrame.trans, hpt, Q.coord_pt hzR'])
  have hr : (P.sq hL hδ).rot (Q.sq hL hδ) z z' = P.rot Q z z' := rfl
  refine ⟨P.gauge Q z z', P.rot Q z z', h1.1, h1.2.1, fun j hj => ⟨h1.2.2 j hj, ?_⟩⟩
  intro s hs M hM hsM
  have h3 := h2.2.2 j hj s hs M hM hsM
  rw [hg, hr] at h3
  have e : P.gauge Q z z' ^ 2 * P.rot Q z z' ^ (j + 1) =
      P.gauge Q z z' ^ 2 * P.rot Q z z' * P.rot Q z z' ^ j := by ring
  rw [e]
  exact h3

end HolLine

end LaughlinSurface
