-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Local
public import LaughlinSurface.Square
public import LaughlinGap.Setup

@[expose] public section

/-!
# Jets of holomorphic sections in physical frames

Let `P` be a physical frame `t` with `|t|² = exp (-φ)` and `φ = m |ζ|² + g`. At the point with the
physical coordinate `z` we use the frame
`e = t · exp (m ζ conj z - m |z|² / 2 + g z / 2)`, which has length exactly one at that point, and the
coordinate `η = r (ζ - z)`, where `r` is chosen so that `|dη| = 1` holds exactly at that point. The jet
of order `j` is the `j`-th derivative of the coefficient in this frame and coordinate, divided by
`√(m ^ j j!)`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

namespace HolLine

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}

namespace PhysFrame

variable {w : E.HermWeight} {h : SurfMetric X} {L m R δ : ℝ} {o : X}

/-- The potential as a function of the physical coordinate. -/
def pot (P : PhysFrame w h L m R δ o) (ζ : ℂ) : ℝ := P.φ (P.c o + ζ / P.lam)

/-- The factor between the physical coordinate and the coordinate that is normalized at `z`. -/
def r (P : PhysFrame w h L m R δ o) (z : ℂ) : ℝ :=
  √(h.dens P.c (P.c o + z / P.lam) / h.dens P.c (P.c o))

/-- The coefficient of a section in the frame that is normalized at `z`, as a function of the physical
coordinate. -/
def ncoef (P : PhysFrame w h L m R δ o) (z : ℂ) (s : E.ι → X → ℂ) (ζ : ℂ) : ℂ :=
  P.coef s ζ * exp (-(m * (ζ * conj z)) + (m * ‖z‖ ^ 2 - P.pot z / 2 : ℝ))

/-- The jet of order `j` of a section at the point with the physical coordinate `z`. -/
def jet (P : PhysFrame w h L m R δ o) (j : ℕ) (z : ℂ) (s : E.ι → X → ℂ) : ℂ :=
  ((√(m ^ j * j.factorial) * P.r z ^ j : ℝ) : ℂ)⁻¹ * iteratedDeriv j (P.ncoef z s) z

/-! ### Points, coordinates and the normalizing factor -/

section basic

variable (P : PhysFrame w h L m R δ o) {ζ z : ℂ}

lemma jets_norm_div_lam (ζ : ℂ) : ‖ζ / P.lam‖ = ‖ζ‖ / P.lam := by
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos P.lam_pos]

lemma jets_add_div_mem_ball (hζ : ‖ζ‖ < R) :
    P.c o + ζ / P.lam ∈ Metric.ball (P.c o) (R / P.lam) := by
  rw [mem_ball_iff_norm, add_sub_cancel_left, jets_norm_div_lam]
  exact div_lt_div_of_pos_right hζ P.lam_pos

lemma jets_add_div_mem_target (hζ : ‖ζ‖ < R) : P.c o + ζ / P.lam ∈ P.c.target :=
  P.sub (Metric.ball_subset_closedBall (P.jets_add_div_mem_ball hζ))

/-- The point is inside the surface disc of the frame. -/
lemma jets_pt_mem_source (hζ : ‖ζ‖ < R) : P.pt ζ ∈ P.c.source :=
  P.c.map_target (P.jets_add_div_mem_target hζ)

lemma jets_chart_pt (hζ : ‖ζ‖ < R) : P.c (P.pt ζ) = P.c o + ζ / P.lam :=
  P.c.right_inv (P.jets_add_div_mem_target hζ)

lemma jets_lam_ne_zero : (P.lam : ℂ) ≠ 0 := by exact_mod_cast P.lam_pos.ne'

lemma jets_frame_ne_zero (hζ : ‖ζ‖ < R) {i : E.ι} (hi : P.pt ζ ∈ (E.chart i).source) :
    P.frame.t i (P.pt ζ) ≠ 0 := by
  intro h0
  have h1 := P.frame.norm i _ (P.jets_add_div_mem_ball hζ) hi
  change w.w i (P.pt ζ) * ‖P.frame.t i (P.pt ζ)‖ ^ 2 = _ at h1
  rw [h0] at h1
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h1
  exact (Real.exp_ne_zero _) h1.symm

lemma jets_dens_pos (hz : ‖z‖ < R) : 0 < h.dens P.c (P.c o + z / P.lam) :=
  h.pos _ P.c_hol _ (P.jets_add_div_mem_target hz)

lemma jets_dens_center_pos : 0 < h.dens P.c (P.c o) := h.pos _ P.c_hol _ (P.c.map_source P.mem)

lemma jets_r_pos (hz : ‖z‖ < R) : 0 < P.r z :=
  Real.sqrt_pos.2 (div_pos (P.jets_dens_pos hz) P.jets_dens_center_pos)

lemma jets_r_sq (hz : ‖z‖ < R) :
    P.r z ^ 2 = h.dens P.c (P.c o + z / P.lam) / h.dens P.c (P.c o) :=
  Real.sq_sqrt (div_pos (P.jets_dens_pos hz) P.jets_dens_center_pos).le

lemma jets_r_sq_near (hz : ‖z‖ < R) : |P.r z ^ 2 - 1| ≤ δ := by
  rw [P.jets_r_sq hz]; exact P.dens_near z hz

lemma jets_continuous_add_div : Continuous fun ζ : ℂ => P.c o + ζ / P.lam :=
  continuous_const.add (continuous_id.div_const _)

lemma jets_continuousOn_r : ContinuousOn P.r (Metric.ball 0 R) := by
  refine ContinuousOn.sqrt (ContinuousOn.div_const ?_ _)
  exact (h.smooth _ P.c_hol).continuousOn.comp P.jets_continuous_add_div.continuousOn
    fun z hz => P.jets_add_div_mem_target (mem_ball_zero_iff.1 hz)

lemma jets_continuousOn_pot : ContinuousOn P.pot (Metric.ball 0 R) := by
  intro z hz0
  have hz := mem_ball_zero_iff.1 hz0
  refine ContinuousAt.continuousWithinAt ?_
  set i := E.idx (P.pt z)
  have hi : P.pt z ∈ (E.chart i).source := E.idx_mem _
  have hy := P.jets_add_div_mem_target hz
  have h1 : ContinuousAt (fun y => w.w i (P.c.symm y)) (P.c o + z / P.lam) :=
    ContinuousAt.comp (g := w.w i)
      ((w.w_continuousOn i).continuousAt ((E.chart i).open_source.mem_nhds hi))
      (P.c.continuousAt_symm hy)
  have h2 : ContinuousAt (fun y => P.frame.t i (P.c.symm y)) (P.c o + z / P.lam) :=
    (P.frame.hol i _ (P.jets_add_div_mem_ball hz) hi).continuousAt
  have h3 : ContinuousAt
      (fun y => -Real.log (w.w i (P.c.symm y) * ‖P.frame.t i (P.c.symm y)‖ ^ 2))
      (P.c o + z / P.lam) := by
    have h4 : w.w i (P.c.symm (P.c o + z / P.lam)) *
        ‖P.frame.t i (P.c.symm (P.c o + z / P.lam))‖ ^ 2 ≠ 0 := by
      rw [P.frame.norm i _ (P.jets_add_div_mem_ball hz) hi]
      exact Real.exp_ne_zero _
    exact ((h1.mul (h2.norm.pow 2)).log h4).neg
  refine (ContinuousAt.comp (f := fun ζ : ℂ => P.c o + ζ / P.lam) h3
    P.jets_continuous_add_div.continuousAt).congr ?_
  filter_upwards [P.jets_continuous_add_div.continuousAt.preimage_mem_nhds
    ((isOpen_dom P.c i).mem_nhds ⟨hy, hi⟩), Metric.isOpen_ball.mem_nhds hz0] with ζ h4 h5
  simp only [Function.comp_apply]
  rw [P.frame.norm i _ (P.jets_add_div_mem_ball (mem_ball_zero_iff.1 h5)) h4.2,
    Real.log_exp, neg_neg]
  rfl

end basic

/-- A physical frame can be restricted to a smaller disc, with weaker bounds. -/
def mono {R' δ' : ℝ} (P : PhysFrame w h L m R δ o) (hR : R' ≤ R) (hδ : δ ≤ δ') :
    PhysFrame w h L m R' δ' o where
  c := P.c
  c_hol := P.c_hol
  mem := P.mem
  lam := P.lam
  lam_pos := P.lam_pos
  lam_sq := P.lam_sq
  sub := (Metric.closedBall_subset_closedBall
    (div_le_div_of_nonneg_right hR P.lam_pos.le)).trans P.sub
  φ := P.φ
  frame :=
    { t := P.frame.t
      change := fun i j z hz => P.frame.change i j z
        (Metric.ball_subset_ball (div_le_div_of_nonneg_right hR P.lam_pos.le) hz)
      hol := fun i z hz => P.frame.hol i z
        (Metric.ball_subset_ball (div_le_div_of_nonneg_right hR P.lam_pos.le) hz)
      norm := fun i z hz => P.frame.norm i z
        (Metric.ball_subset_ball (div_le_div_of_nonneg_right hR P.lam_pos.le) hz) }
  near := fun ζ hζ => (P.near ζ (hζ.trans_le hR)).trans hδ
  dens_near := fun ζ hζ => (P.dens_near ζ (hζ.trans_le hR)).trans hδ

theorem mono_jet {R' δ' : ℝ} (P : PhysFrame w h L m R δ o) (hR : R' ≤ R) (hδ : δ ≤ δ') :
    (P.mono hR hδ).jet = P.jet := rfl

/-- The logarithm of a number close to one. -/
lemma jets_abs_log_le {q : ℝ} (hδ : δ ≤ 1 / 2) (hq : |q - 1| ≤ δ) : |Real.log q| ≤ 2 * δ := by
  obtain ⟨h1, h2⟩ := abs_le.1 hq
  have hq0 : 0 < q := by linarith
  have h3 := Real.log_le_sub_one_of_pos hq0
  have h4 := Real.one_sub_inv_le_log_of_pos hq0
  have h5 : q⁻¹ ≤ 1 + 2 * δ := by
    rw [inv_le_iff_one_le_mul₀ hq0]
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/-- The physical frame `t² dζ` of the line `𝓛² ⊗ K`. -/
def sq (P : PhysFrame w h L 1 R δ o) (hL : 0 < L ^ 2) (hδ : δ ≤ 1 / 2) :
    PhysFrame (w.sqK (h.scale (L ^ 2) hL)) h L 2 R (4 * δ) o where
  c := P.c
  c_hol := P.c_hol
  mem := P.mem
  lam := P.lam
  lam_pos := P.lam_pos
  lam_sq := P.lam_sq
  sub := P.sub
  φ := fun z => 2 * P.φ z + Real.log (h.dens P.c z / h.dens P.c (P.c o))
  frame :=
    { t := fun i x => P.frame.t i x ^ 2 *
        (P.lam * deriv (fun z => P.c ((E.chart i).symm z)) (E.chart i x))
      change := by
        intro i j z hz hi hj
        have hx := P.c.map_target (P.sub (Metric.ball_subset_closedBall hz))
        change P.frame.t i (P.c.symm z) ^ 2 *
            (P.lam * deriv (fun z => P.c ((E.chart i).symm z)) (E.chart i (P.c.symm z))) =
          E.g i j (P.c.symm z) ^ 2 *
            deriv (fun z => E.chart j ((E.chart i).symm z)) (E.chart i (P.c.symm z)) *
            (P.frame.t j (P.c.symm z) ^ 2 *
              (P.lam * deriv (fun z => P.c ((E.chart j).symm z)) (E.chart j (P.c.symm z))))
        rw [P.frame.change i j z hz hi hj,
          deriv_trans_trans (E.chart_hol i) (E.chart_hol j) P.c_hol hi hj hx]
        ring
      hol := by
        intro i z hz hi
        have hzt := P.sub (Metric.ball_subset_closedBall hz)
        have hx := P.c.map_target hzt
        have hi' : P.c.symm z ∈ (E.chart i).source := hi
        have h1 := trans_analyticAt P.c_hol (E.chart_hol i) hx hi'
        rw [P.c.right_inv hzt] at h1
        have h2 := (trans_analyticAt (E.chart_hol i) P.c_hol hi' hx).deriv
        exact ((P.frame.hol i z hz hi).pow 2).mul (analyticAt_const.mul
          (AnalyticAt.comp (f := fun ζ => E.chart i (P.c.symm ζ)) h2 h1))
      norm := by
        intro i z hz hi
        have hzt := P.sub (Metric.ball_subset_closedBall hz)
        have hx := P.c.map_target hzt
        have hi' : P.c.symm z ∈ (E.chart i).source := hi
        have h1 := P.frame.norm i z hz hi
        have h2 := h.change _ _ (E.chart_hol i) P.c_hol _ ⟨hi', hx⟩
        rw [P.c.right_inv hzt] at h2
        have hL' : L ≠ 0 := (pow_ne_zero_iff two_ne_zero).1 hL.ne'
        have hd := h.pos _ P.c_hol _ hzt
        have hd0 := h.pos _ P.c_hol _ (P.c.map_source P.mem)
        have hD := norm_ne_zero_iff.2 (deriv_trans_ne_zero (E.chart_hol i) P.c_hol hi' hx)
        change w.w i (P.c.symm z) ^ 2 *
            (2 / (L ^ 2 * h.dens (E.chart i) (E.chart i (P.c.symm z)))) *
          ‖P.frame.t i (P.c.symm z) ^ 2 * (P.lam *
            deriv (fun z => P.c ((E.chart i).symm z)) (E.chart i (P.c.symm z)))‖ ^ 2 = _
        have h3 : Real.exp (-(2 * P.φ z + Real.log (h.dens P.c z / h.dens P.c (P.c o)))) =
            Real.exp (-P.φ z) ^ 2 * (h.dens P.c z / h.dens P.c (P.c o))⁻¹ := by
          rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (div_pos hd hd0),
            ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
        rw [h3, ← h1, h2, norm_mul, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, mul_pow,
          mul_pow, sq_abs, P.lam_sq]
        field_simp }
  near := by
    intro ζ hζ
    have h1 := P.near ζ hζ
    have h2 := jets_abs_log_le hδ (P.dens_near ζ hζ)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  dens_near := by
    intro ζ hζ
    have h1 := P.dens_near ζ hζ
    linarith [abs_nonneg (h.dens P.c (P.c o + ζ / P.lam) / h.dens P.c (P.c o) - 1)]

/-! ### Jets as derivatives -/

section jets

variable (P : PhysFrame w h L m R δ o) {z ζ : ℂ} {s s' : E.ι → X → ℂ}

/-- The factor between the frame and the frame that is normalized at `z`. -/
def normFac (z ζ : ℂ) : ℂ := exp (-(m * (ζ * conj z)) + (m * ‖z‖ ^ 2 - P.pot z / 2 : ℝ))

lemma jets_ncoef_eq (z : ℂ) (s : E.ι → X → ℂ) (ζ : ℂ) :
    P.ncoef z s ζ = P.coef s ζ * P.normFac z ζ := rfl

lemma normFac_hasDerivAt (z ζ : ℂ) :
    HasDerivAt (P.normFac z) (P.normFac z ζ * -(m * conj z)) ζ := by
  have h1 : HasDerivAt (fun ζ : ℂ => -(m * (ζ * conj z)) + (m * ‖z‖ ^ 2 - P.pot z / 2 : ℝ))
      (-(m * conj z)) ζ := by
    have := (((hasDerivAt_id ζ).mul_const (conj z)).const_mul (m : ℂ)).neg.add_const
      (((m * ‖z‖ ^ 2 - P.pot z / 2 : ℝ)) : ℂ)
    simpa using this
  exact h1.cexp

lemma jets_coef_differentiableAt (hs : E.IsHol s) (hζ : ‖ζ‖ < R) :
    DifferentiableAt ℂ (P.coef s) ζ :=
  (P.coef_hol hs).differentiableAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hζ))

lemma jets_ncoef_differentiableOn (z : ℂ) (hs : E.IsHol s) :
    DifferentiableOn ℂ (P.ncoef z s) (Metric.ball 0 R) :=
  (P.coef_hol hs).mul fun ζ _ => (P.normFac_hasDerivAt z ζ).differentiableAt.differentiableWithinAt

lemma jets_contDiffAt_of_hol {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hz : ‖z‖ < R) {n : WithTop ℕ∞} : ContDiffAt ℂ n f z :=
  (hf.analyticAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))).contDiffAt

lemma jets_iteratedDeriv_hol {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (j : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv j f) (Metric.ball 0 R) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv Metric.isOpen_ball

lemma jets_coef_add (s s' : E.ι → X → ℂ) (ζ : ℂ) :
    P.coef (s + s') ζ = P.coef s ζ + P.coef s' ζ := by
  simp only [coef, Pi.add_apply, add_div]

lemma jets_coef_smul (a : ℂ) (s : E.ι → X → ℂ) (ζ : ℂ) : P.coef (a • s) ζ = a * P.coef s ζ := by
  simp only [coef, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

end jets

/-- The jets are additive. -/
theorem jet_add (P : PhysFrame w h L m R δ o) (j : ℕ) {z : ℂ} (hz : ‖z‖ < R)
    {s s' : E.ι → X → ℂ} (hs : E.IsHol s) (hs' : E.IsHol s') :
    P.jet j z (s + s') = P.jet j z s + P.jet j z s' := by
  have h1 : P.ncoef z (s + s') = P.ncoef z s + P.ncoef z s' := by
    funext ζ
    simp only [Pi.add_apply, jets_ncoef_eq, jets_coef_add, add_mul]
  rw [jet, jet, jet, h1, iteratedDeriv_add
    (jets_contDiffAt_of_hol (P.jets_ncoef_differentiableOn z hs) hz)
    (jets_contDiffAt_of_hol (P.jets_ncoef_differentiableOn z hs') hz), mul_add]

theorem jet_smul (P : PhysFrame w h L m R δ o) (j : ℕ) {z : ℂ} (hz : ‖z‖ < R) (a : ℂ)
    {s : E.ι → X → ℂ} (hs : E.IsHol s) : P.jet j z (a • s) = a * P.jet j z s := by
  have h1 : P.ncoef z (a • s) = fun ζ => a * P.ncoef z s ζ := by
    funext ζ
    simp only [jets_ncoef_eq, jets_coef_smul, mul_assoc]
  rw [jet, jet, h1, iteratedDeriv_const_mul a
    (jets_contDiffAt_of_hol (P.jets_ncoef_differentiableOn z hs) hz)]
  ring

/-- The frame has length exactly one at the point. -/
theorem jet_zero_ip (P : PhysFrame w h L m R δ o) {z : ℂ} (hz : ‖z‖ < R) {s s' : E.ι → X → ℂ}
    (hs : E.IsSection s) (hs' : E.IsSection s') :
    conj (P.jet 0 z s) * P.jet 0 z s' = w.ip s s' (P.pt z) := by
  have hi : P.pt z ∈ (E.chart (E.idx (P.pt z))).source := E.idx_mem _
  have ht := P.jets_frame_ne_zero hz hi
  have h1 : w.w (E.idx (P.pt z)) (P.pt z) * ‖P.frame.t (E.idx (P.pt z)) (P.pt z)‖ ^ 2 =
      Real.exp (-P.pot z) := P.frame.norm _ _ (P.jets_add_div_mem_ball hz) hi
  have h2 (s : E.ι → X → ℂ) : P.jet 0 z s = P.coef s z * (Real.exp (-P.pot z / 2) : ℝ) := by
    rw [jet, iteratedDeriv_zero, ncoef, ofReal_exp]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Real.sqrt_one, ofReal_one,
      inv_one, one_mul]
    congr 2
    rw [mul_conj']
    push_cast
    ring
  have h3 : ((Real.exp (-P.pot z / 2) : ℝ) : ℂ) * (Real.exp (-P.pot z / 2) : ℝ) =
      w.w (E.idx (P.pt z)) (P.pt z) * (conj (P.frame.t (E.idx (P.pt z)) (P.pt z)) *
        P.frame.t (E.idx (P.pt z)) (P.pt z)) := by
    rw [conj_mul', ← ofReal_mul, ← Real.exp_add, add_halves, ← h1]
    push_cast
    ring
  rw [h2, h2, map_mul, conj_ofReal]
  calc _ = conj (P.coef s z) * P.coef s' z *
        (((Real.exp (-P.pot z / 2) : ℝ) : ℂ) * (Real.exp (-P.pot z / 2) : ℝ)) := by ring
    _ = _ := by
      have ht' := (map_ne_zero (starRingEnd ℂ)).2 ht
      rw [h3, HermWeight.ip, coef, coef, map_div₀]
      field_simp

/-- The jets of a fixed section depend continuously on the point. -/
theorem jet_continuousOn (P : PhysFrame w h L m R δ o) (j : ℕ) {s : E.ι → X → ℂ} (hs : E.IsHol s) :
    ContinuousOn (fun z => P.jet j z s) (Metric.ball 0 R) := by
  have key : ContinuousOn (fun z => ((√(m ^ j * j.factorial) * P.r z ^ j : ℝ) : ℂ)⁻¹ *
      (exp ((m * ‖z‖ ^ 2 - P.pot z / 2 : ℝ)) * ∑ i ∈ Finset.range (j + 1),
        j.choose i * iteratedDeriv i (P.coef s) z *
          ((-(m * conj z)) ^ (j - i) * exp (-(m * conj z) * z)))) (Metric.ball 0 R) := by
    have hc : Continuous fun z : ℂ => -((m : ℂ) * conj z) :=
      (continuous_const.mul continuous_conj).neg
    have hr : ContinuousOn (fun z => ((√(m ^ j * j.factorial) * P.r z ^ j : ℝ) : ℂ)⁻¹)
        (Metric.ball 0 R) := by
      simp only [ofReal_mul, mul_inv]
      refine continuousOn_const.mul (ContinuousOn.inv₀ (continuous_ofReal.comp_continuousOn
        (P.jets_continuousOn_r.pow j)) fun z hz => ?_)
      exact_mod_cast (pow_pos (P.jets_r_pos (mem_ball_zero_iff.1 hz)) j).ne'
    refine hr.mul (ContinuousOn.mul (continuous_exp.comp_continuousOn
      (continuous_ofReal.comp_continuousOn
        ((continuous_const.mul (continuous_norm.pow 2)).continuousOn.sub
          (P.jets_continuousOn_pot.div_const 2)))) ?_)
    exact continuousOn_finsetSum _ fun i _ =>
      (continuousOn_const.mul (jets_iteratedDeriv_hol (P.coef_hol hs) i).continuousOn).mul
        ((hc.pow _).mul (continuous_exp.comp (hc.mul continuous_id))).continuousOn
  refine key.congr fun z hz0 => ?_
  have hz := mem_ball_zero_iff.1 hz0
  have h1 : P.ncoef z s = fun ζ => exp ((m * ‖z‖ ^ 2 - P.pot z / 2 : ℝ)) *
      (P.coef s * fun ζ => exp (-(m * conj z) * ζ)) ζ := by
    funext ζ
    rw [ncoef, exp_add, Pi.mul_apply, show -((m : ℂ) * (ζ * conj z)) = -(m * conj z) * ζ by ring]
    ring
  simp only [jet]
  rw [h1, iteratedDeriv_const_mul_field, iteratedDeriv_mul
    (jets_contDiffAt_of_hol (P.coef_hol hs) hz) (by fun_prop)]
  simp only [iteratedDeriv_cexp_const_mul]

/-! ### The pair map -/

/-- The derivative of a component of a section, in terms of the coefficient in the frame. -/
lemma deriv_component (P : PhysFrame w h L m R δ o) {s : E.ι → X → ℂ} (hs : E.IsHol s) {ζ : ℂ}
    (hζ : ‖ζ‖ < R) {i : E.ι} (hi : P.pt ζ ∈ (E.chart i).source) :
    deriv (fun z => s i ((E.chart i).symm z)) (E.chart i (P.pt ζ)) =
      (deriv (P.coef s) ζ * P.lam * P.frame.t i (P.pt ζ) +
        P.coef s ζ * deriv (fun v => P.frame.t i (P.c.symm v)) (P.c o + ζ / P.lam)) *
      deriv (fun z => P.c ((E.chart i).symm z)) (E.chart i (P.pt ζ)) := by
  have hx := P.jets_pt_mem_source hζ
  have hlam := P.jets_lam_ne_zero
  have hψ : HasDerivAt (fun z => P.c ((E.chart i).symm z))
      (deriv (fun z => P.c ((E.chart i).symm z)) (E.chart i (P.pt ζ))) (E.chart i (P.pt ζ)) :=
    (trans_analyticAt (E.chart_hol i) P.c_hol hi hx).differentiableAt.hasDerivAt
  have hψ0 : P.c ((E.chart i).symm (E.chart i (P.pt ζ))) = P.c o + ζ / P.lam := by
    rw [(E.chart i).left_inv hi, P.jets_chart_pt hζ]
  have hT : HasDerivAt (fun v => P.frame.t i (P.c.symm v))
      (deriv (fun v => P.frame.t i (P.c.symm v)) (P.c o + ζ / P.lam)) (P.c o + ζ / P.lam) :=
    (P.frame.hol i _ (P.jets_add_div_mem_ball hζ) hi).differentiableAt.hasDerivAt
  have hl0 : (P.lam : ℂ) * (P.c o + ζ / P.lam - P.c o) = ζ := by
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hlam]
  have hl : HasDerivAt (fun v : ℂ => (P.lam : ℂ) * (v - P.c o)) P.lam (P.c o + ζ / P.lam) := by
    simpa using ((hasDerivAt_id (P.c o + ζ / P.lam)).sub_const (P.c o)).const_mul (P.lam : ℂ)
  have hf : HasDerivAt (P.coef s) (deriv (P.coef s) ζ)
      ((P.lam : ℂ) * (P.c o + ζ / P.lam - P.c o)) := by
    rw [hl0]; exact (P.jets_coef_differentiableAt hs hζ).hasDerivAt
  have hfl : HasDerivAt (fun v => P.coef s ((P.lam : ℂ) * (v - P.c o)) *
      P.frame.t i (P.c.symm v)) (deriv (P.coef s) ζ * P.lam * P.frame.t i (P.pt ζ) +
        P.coef s ζ * deriv (fun v => P.frame.t i (P.c.symm v)) (P.c o + ζ / P.lam))
      (P.c o + ζ / P.lam) := by
    have h1 := (HasDerivAt.comp (P.c o + ζ / P.lam) hf hl).mul hT
    simp only [Function.comp_apply, hl0] at h1
    exact h1
  rw [← hψ0] at hfl
  have hcomp := HasDerivAt.comp (E.chart i (P.pt ζ)) hfl hψ
  rw [hψ0] at hcomp
  rw [← hcomp.deriv]
  refine Filter.EventuallyEq.deriv_eq ?_
  have hball : ∀ᶠ y in 𝓝 (E.chart i (P.pt ζ)),
      P.c ((E.chart i).symm y) ∈ Metric.ball (P.c o) (R / P.lam) := by
    refine hψ.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ?_)
    rw [hψ0]; exact P.jets_add_div_mem_ball hζ
  filter_upwards [ev_trans (c' := P.c) hi hx, hball] with y hy hyb
  have h1 : P.c o + (P.lam : ℂ) * (P.c ((E.chart i).symm y) - P.c o) / P.lam =
      P.c ((E.chart i).symm y) := by
    rw [mul_div_cancel_left₀ _ hlam]; ring
  have h2 : ‖(P.lam : ℂ) * (P.c ((E.chart i).symm y) - P.c o)‖ < R := by
    rw [mem_ball_iff_norm, lt_div_iff₀ P.lam_pos] at hyb
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos P.lam_pos, mul_comm]
    exact hyb
  have h3 : P.pt ((P.lam : ℂ) * (P.c ((E.chart i).symm y) - P.c o)) = (E.chart i).symm y := by
    rw [pt, h1, hy.2]
  have h4 : P.pt ((P.lam : ℂ) * (P.c ((E.chart i).symm y) - P.c o)) ∈ (E.chart i).source := by
    rw [h3]; exact hy.1.1
  have h5 := P.jets_frame_ne_zero h2 h4
  simp only [Function.comp_apply]
  rw [P.coef_eq hs.1 h2 h4, hy.2]
  rw [h3] at h5 ⊢
  rw [div_mul_cancel₀ _ h5]

/-- In the frames the pair map is `f h' - h f'`. -/
lemma coef_wronskian (P : PhysFrame w h L 1 R δ o) (hL : 0 < L ^ 2) (hδ : δ ≤ 1 / 2) {ζ : ℂ}
    (hζ : ‖ζ‖ < R) {s s' : E.ι → X → ℂ} (hs : E.IsHol s) (hs' : E.IsHol s') :
    (P.sq hL hδ).coef (wronskian s s') ζ =
      P.coef s ζ * deriv (P.coef s') ζ - P.coef s' ζ * deriv (P.coef s) ζ := by
  obtain ⟨i, hi⟩ := E.cover (P.pt ζ)
  have hx := P.jets_pt_mem_source hζ
  have ht := P.jets_frame_ne_zero hζ hi
  have hD := deriv_trans_ne_zero (E.chart_hol i) P.c_hol hi hx
  have hlam := P.jets_lam_ne_zero
  have h1 : (P.sq hL hδ).coef (wronskian s s') ζ = wronskian s s' i (P.pt ζ) /
      (P.frame.t i (P.pt ζ) ^ 2 *
        (P.lam * deriv (fun z => P.c ((E.chart i).symm z)) (E.chart i (P.pt ζ)))) :=
    (P.sq hL hδ).coef_eq (wronskian_hol hs hs').1 hζ hi
  have h2 {s : E.ι → X → ℂ} (hs : E.IsHol s) :
      s i (P.pt ζ) = P.coef s ζ * P.frame.t i (P.pt ζ) := by
    rw [P.coef_eq hs.1 hζ hi, div_mul_cancel₀ _ ht]
  rw [h1, wronskian_of_mem s s' hi, P.deriv_component hs hζ hi, P.deriv_component hs' hζ hi, h2 hs,
    h2 hs', div_eq_iff (mul_ne_zero (pow_ne_zero 2 ht) (mul_ne_zero hlam hD))]
  ring

/-- The normalized frame of `𝓛² ⊗ K` is the square of the normalized frame of `𝓛`, times the
differential of the normalized coordinate. -/
lemma normFac_sq (P : PhysFrame w h L 1 R δ o) (hL : 0 < L ^ 2) (hδ : δ ≤ 1 / 2) {z : ℂ}
    (hz : ‖z‖ < R) (ζ : ℂ) : (P.sq hL hδ).normFac z ζ = P.normFac z ζ ^ 2 / P.r z := by
  have hq := div_pos (P.jets_dens_pos hz) P.jets_dens_center_pos
  have h1 : (P.sq hL hδ).pot z = 2 * P.pot z +
      Real.log (h.dens P.c (P.c o + z / P.lam) / h.dens P.c (P.c o)) := rfl
  have h2 : P.r z = Real.exp
      (Real.log (h.dens P.c (P.c o + z / P.lam) / h.dens P.c (P.c o)) / 2) := by
    rw [← Real.log_sqrt hq.le, Real.exp_log (Real.sqrt_pos.2 hq), r]
  rw [normFac, normFac, h1, h2, ofReal_exp, ← exp_nat_mul, ← exp_sub]
  congr 1
  push_cast
  ring

lemma deriv_ncoef (P : PhysFrame w h L m R δ o) {s : E.ι → X → ℂ} (hs : E.IsHol s) {z ζ : ℂ}
    (hζ : ‖ζ‖ < R) : deriv (P.ncoef z s) ζ =
      deriv (P.coef s) ζ * P.normFac z ζ + P.coef s ζ * (P.normFac z ζ * -(m * conj z)) :=
  ((P.jets_coef_differentiableAt hs hζ).hasDerivAt.mul (P.normFac_hasDerivAt z ζ)).deriv

/-- In the normalized frames and coordinates the pair map is `F G' - G F'`. -/
lemma ncoef_wronskian (P : PhysFrame w h L 1 R δ o) (hL : 0 < L ^ 2) (hδ : δ ≤ 1 / 2) {z ζ : ℂ}
    (hz : ‖z‖ < R) (hζ : ‖ζ‖ < R) {s s' : E.ι → X → ℂ} (hs : E.IsHol s) (hs' : E.IsHol s') :
    (P.sq hL hδ).ncoef z (wronskian s s') ζ = (P.r z : ℂ)⁻¹ *
      (P.ncoef z s ζ * deriv (P.ncoef z s') ζ - P.ncoef z s' ζ * deriv (P.ncoef z s) ζ) := by
  rw [jets_ncoef_eq, P.coef_wronskian hL hδ hζ hs hs', P.normFac_sq hL hδ hz, P.deriv_ncoef hs hζ,
    P.deriv_ncoef hs' hζ, jets_ncoef_eq, jets_ncoef_eq]
  ring

/-- Collecting the terms of the Leibniz formula in pairs. -/
lemma sum_leibniz_pairs (p : ℕ) (a b : ℕ → ℂ) :
    ∑ k ∈ Finset.range (p + 1), (p.choose k : ℂ) * (a k * b (p + 1 - k) - b k * a (p + 1 - k)) =
      ∑ i ∈ Finset.range (p + 2), if i < p + 1 - i then
        ((p.choose i : ℂ) - p.choose (p + 1 - i)) *
          (a i * b (p + 1 - i) - a (p + 1 - i) * b i) else 0 := by
  set W : ℕ → ℂ := fun k => (p.choose k : ℂ) * (a k * b (p + 1 - k) - b k * a (p + 1 - k)) with hW
  have h1 : ∑ k ∈ Finset.range (p + 1), W k = ∑ k ∈ Finset.range (p + 2), W k := by
    rw [Finset.sum_range_succ W (p + 1)]
    simp [hW]
  have h2 : ∑ k ∈ Finset.range (p + 2), W k =
      ∑ k ∈ Finset.range (p + 2), (if k < p + 1 - k then W k else 0) +
        ∑ k ∈ Finset.range (p + 2), (if p + 1 - k < k then W k else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy k (p + 1 - k) with hk | hk | hk
    · rw [ite_eq_left hk, ite_eq_right hk.not_gt, add_zero]
    · rw [ite_eq_right hk.not_lt, ite_eq_right hk.not_gt, add_zero, hW]
      simp only
      rw [← hk]
      ring
    · rw [ite_eq_right hk.not_gt, ite_eq_left hk, zero_add]
  have h3 : ∑ k ∈ Finset.range (p + 2), (if p + 1 - k < k then W k else 0) =
      ∑ k ∈ Finset.range (p + 2), (if k < p + 1 - k then W (p + 1 - k) else 0) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    have e1 : p + 2 - 1 - k = p + 1 - k := by omega
    have e2 : p + 1 - (p + 1 - k) = k := by omega
    rw [e1, e2]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  split_ifs with hlt
  · have e2 : p + 1 - (p + 1 - k) = k := by omega
    simp only [hW, e2]
    ring
  · rw [add_zero]

/-- The coefficients of the pair map. -/
lemma pairCoeff_eq {p i q : ℕ} (hq : i + q = p + 1) :
    (√(2 ^ p * p.factorial))⁻¹ * (((p.choose i : ℝ) - p.choose q) *
      (√i.factorial * √q.factorial)) = LaughlinGap.pairCoeff p i q := by
  have hi0 : (0 : ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
  have hq0 : (0 : ℝ) < q.factorial := by exact_mod_cast q.factorial_pos
  have hp0 : (0 : ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
  -- `C(p,k) k! l! = p! l` for `k + l = p + 1`
  have key {k l : ℕ} (hkl : k + l = p + 1) :
      (p.choose k : ℝ) * (k.factorial * l.factorial) = p.factorial * l := by
    rcases l with _ | l
    · have : k = p + 1 := by omega
      subst this
      simp
    · have hk : k ≤ p := by omega
      have hl : p - k = l := by omega
      have h1 := Nat.choose_mul_factorial_mul_factorial hk
      rw [hl] at h1
      rw [← h1, Nat.factorial_succ]
      push_cast
      ring
  have h1 := key hq
  have h2 := key (show q + i = p + 1 by omega)
  have h3 : ((p.choose i : ℝ) - p.choose q) * (i.factorial * q.factorial) =
      p.factorial * ((q : ℝ) - i) := by linear_combination h1 - h2
  have hx := Real.sq_sqrt hi0.le
  have hy := Real.sq_sqrt hq0.le
  have hu := Real.sq_sqrt hp0.le
  have hx0 := Real.sqrt_pos.2 hi0
  have hy0 := Real.sqrt_pos.2 hq0
  have hu0 := Real.sqrt_pos.2 hp0
  have hv0 : 0 < √((2 : ℝ) ^ p) := Real.sqrt_pos.2 (by positivity)
  rw [LaughlinGap.pairCoeff, Real.sqrt_div hp0.le, Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  rw [← hx, ← hy, ← hu] at h3
  set x := √(i.factorial : ℝ)
  set y := √(q.factorial : ℝ)
  set u := √(p.factorial : ℝ)
  set v := √((2 : ℝ) ^ p)
  field_simp
  linear_combination h3

/-- The derivatives in the physical coordinate, in terms of the jets. -/
lemma iteratedDeriv_ncoef (P : PhysFrame w h L m R δ o) (hm : 0 < m) (j : ℕ) {z : ℂ}
    (hz : ‖z‖ < R) (s : E.ι → X → ℂ) : iteratedDeriv j (P.ncoef z s) z =
      ((√(m ^ j * j.factorial) * P.r z ^ j : ℝ) : ℂ) * P.jet j z s := by
  have h1 := P.jets_r_pos hz
  have h2 : 0 < m ^ j := pow_pos hm j
  have h3 : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  have h4 : ((√(m ^ j * j.factorial) * P.r z ^ j : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (Real.sqrt_pos.2 (mul_pos h2 h3)) (pow_pos h1 j)).ne'
  rw [jet, mul_inv_cancel_left₀ h4]

/-- **The jets of the pair map**, exactly, in terms of the jets of the two sections. -/
theorem jet_wronskian (P : PhysFrame w h L 1 R δ o) (hL : 0 < L ^ 2) (hδ : δ ≤ 1 / 2) {z : ℂ}
    (hz : ‖z‖ < R) {s s' : E.ι → X → ℂ} (hs : E.IsHol s) (hs' : E.IsHol s') (p : ℕ) :
    (P.sq hL hδ).jet p z (wronskian s s') = ∑ i ∈ Finset.range (p + 2), if i < p + 1 - i then
      ((LaughlinGap.pairCoeff p i (p + 1 - i) : ℝ) : ℂ) *
        (P.jet i z s * P.jet (p + 1 - i) z s' - P.jet (p + 1 - i) z s * P.jet i z s') else 0 := by
  have hF := P.jets_ncoef_differentiableOn z hs
  have hG := P.jets_ncoef_differentiableOn z hs'
  have hr : (P.r z : ℂ) ≠ 0 := by exact_mod_cast (P.jets_r_pos hz).ne'
  have h1 : (P.sq hL hδ).ncoef z (wronskian s s') =ᶠ[𝓝 z] fun ζ => (P.r z : ℂ)⁻¹ *
      (P.ncoef z s * deriv (P.ncoef z s') - P.ncoef z s' * deriv (P.ncoef z s)) ζ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with ζ hζ
    exact P.ncoef_wronskian hL hδ hz (mem_ball_zero_iff.1 hζ) hs hs'
  have hF' := hF.deriv Metric.isOpen_ball
  have hG' := hG.deriv Metric.isOpen_ball
  have h2 : iteratedDeriv p ((P.sq hL hδ).ncoef z (wronskian s s')) z = (P.r z : ℂ)⁻¹ *
      ∑ k ∈ Finset.range (p + 1), (p.choose k : ℂ) *
        (iteratedDeriv k (P.ncoef z s) z * iteratedDeriv (p + 1 - k) (P.ncoef z s') z -
          iteratedDeriv k (P.ncoef z s') z * iteratedDeriv (p + 1 - k) (P.ncoef z s) z) := by
    have hA : ContDiffAt ℂ p (P.ncoef z s * deriv (P.ncoef z s')) z :=
      (jets_contDiffAt_of_hol hF hz).mul (jets_contDiffAt_of_hol hG' hz)
    have hB : ContDiffAt ℂ p (P.ncoef z s' * deriv (P.ncoef z s)) z :=
      (jets_contDiffAt_of_hol hG hz).mul (jets_contDiffAt_of_hol hF' hz)
    rw [h1.iteratedDeriv_eq, iteratedDeriv_const_mul_field, iteratedDeriv_sub hA hB,
      iteratedDeriv_mul (jets_contDiffAt_of_hol hF hz) (jets_contDiffAt_of_hol hG' hz),
      iteratedDeriv_mul (jets_contDiffAt_of_hol hG hz) (jets_contDiffAt_of_hol hF' hz),
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [← iteratedDeriv_succ', ← iteratedDeriv_succ', show p - k + 1 = p + 1 - k by omega]
    ring
  rw [jet, h2, sum_leibniz_pairs p (fun k => iteratedDeriv k (P.ncoef z s) z)
    fun k => iteratedDeriv k (P.ncoef z s') z, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  split_ifs with hlt
  swap
  · rw [mul_zero, mul_zero]
  have hq : i + (p + 1 - i) = p + 1 := by omega
  set q := p + 1 - i
  have hrs : (P.sq hL hδ).r z = P.r z := rfl
  simp only [P.iteratedDeriv_ncoef one_pos _ hz, one_pow, one_mul]
  rw [← pairCoeff_eq hq, hrs]
  have h3 : (P.r z : ℂ) ^ i * (P.r z : ℂ) ^ q = (P.r z : ℂ) ^ p * P.r z := by
    rw [← pow_add, hq, pow_succ]
  have h4 : (P.r z : ℂ) ^ p ≠ 0 := pow_ne_zero p hr
  push_cast
  rw [mul_inv]
  calc _ = ((√(2 ^ p * p.factorial) : ℝ) : ℂ)⁻¹ * ((P.r z : ℂ) ^ p)⁻¹ * (P.r z : ℂ)⁻¹ *
        ((P.r z : ℂ) ^ i * (P.r z : ℂ) ^ q) * ((p.choose i : ℂ) - p.choose q) *
        ((√i.factorial : ℝ) * (√q.factorial : ℝ)) *
        (P.jet i z s * P.jet q z s' - P.jet q z s * P.jet i z s') := by ring
    _ = _ := by
      rw [h3]
      field_simp

/-- The squared modulus of the normalized coefficient. -/
lemma norm_ncoef_sq (P : PhysFrame w h L m R δ o) {s : E.ι → X → ℂ} (hs : E.IsSection s) (z : ℂ)
    {ζ : ℂ} (hζ : ‖ζ‖ < R) : ‖P.ncoef z s ζ‖ ^ 2 = w.nsq s (P.pt ζ) *
      Real.exp (P.pot ζ - P.pot z + 2 * m * (‖z‖ ^ 2 - (ζ * conj z).re)) := by
  have h1 : (-((m : ℂ) * (ζ * conj z)) + (m * ‖z‖ ^ 2 - P.pot z / 2 : ℝ)).re =
      -(m * (ζ * conj z).re) + (m * ‖z‖ ^ 2 - P.pot z / 2) := by
    rw [add_re, neg_re, re_ofReal_mul, ofReal_re]
  rw [P.nsq_eq hs hζ, ncoef, norm_mul, mul_pow, norm_exp, h1, ← Real.exp_nat_mul, mul_assoc,
    ← Real.exp_add]
  congr 2
  change _ = -P.pot ζ + _
  push_cast
  ring

/-- Near `z` the normalized frame has length almost one. -/
lemma norm_ncoef_le (P : PhysFrame w h L m R δ o) (hm : 0 ≤ m) (hδ : δ ≤ 1 / 2)
    {s : E.ι → X → ℂ} (hs : E.IsSection s) {z ζ : ℂ} (hz : ‖z‖ < R) (hζ : ‖ζ‖ < R)
    (hzζ : ‖ζ - z‖ ≤ 1) {M : ℝ} (hM : 0 ≤ M) (H : w.nsq s (P.pt ζ) ≤ M ^ 2) :
    ‖P.ncoef z s ζ‖ ≤ M * Real.exp ((m + 1) / 2) := by
  have h1 := P.near ζ hζ
  have h2 := P.near z hz
  change |P.pot ζ - m * ‖ζ‖ ^ 2| ≤ δ at h1
  change |P.pot z - m * ‖z‖ ^ 2| ≤ δ at h2
  have h3 : ‖ζ - z‖ ^ 2 = ‖ζ‖ ^ 2 + ‖z‖ ^ 2 - 2 * (ζ * conj z).re := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_sub]
  have h4 : m * ‖ζ - z‖ ^ 2 ≤ m := by
    have : ‖ζ - z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hzζ
    nlinarith
  have h5 : P.pot ζ - P.pot z + 2 * m * (‖z‖ ^ 2 - (ζ * conj z).re) ≤ m + 1 := by
    rw [h3] at h4
    linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]
  refine le_of_sq_le_sq ?_ (mul_nonneg hM (Real.exp_pos _).le)
  rw [P.norm_ncoef_sq hs z hζ, mul_pow, ← Real.exp_nat_mul]
  refine mul_le_mul H ?_ (Real.exp_pos _).le (sq_nonneg M)
  rw [Real.exp_le_exp]
  push_cast
  linarith

end PhysFrame

/-- **Cauchy estimate for jets**, with a constant that depends on `m` and `j` only. -/
theorem jet_le {m : ℝ} (hm : 1 ≤ m) (j : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] (E : HolLine X) (w : E.HermWeight)
      (h : SurfMetric X) (L R δ : ℝ) (o : X) (P : PhysFrame w h L m R δ o), δ ≤ 1 / 2 →
      ∀ z : ℂ, ‖z‖ + 1 < R → ∀ s, E.IsHol s → ∀ M : ℝ, 0 ≤ M →
        (∀ ζ : ℂ, ‖ζ - z‖ ≤ 1 → w.nsq s (P.pt ζ) ≤ M ^ 2) → ‖P.jet j z s‖ ≤ C * M := by
  have hj : (1 : ℝ) ≤ j.factorial := by exact_mod_cast j.factorial_pos
  refine ⟨2 ^ j * (j.factorial * Real.exp ((m + 1) / 2)), by positivity, ?_⟩
  intro X _ _ E w h L R δ o P hδ z hzR s hs M hM H
  have hz : ‖z‖ < R := by linarith
  have hin (ζ : ℂ) (hζ : ‖ζ - z‖ ≤ 1) : ‖ζ‖ < R := by
    have := norm_add_le (ζ - z) z
    rw [sub_add_cancel] at this
    linarith
  have h1 : ‖iteratedDeriv j (P.ncoef z s) z‖ ≤
      j.factorial * (M * Real.exp ((m + 1) / 2)) / 1 ^ j := by
    refine norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j one_pos
      ((P.jets_ncoef_differentiableOn z hs).diffContOnCl_ball fun ζ hζ => ?_) fun ζ hζ => ?_
    · exact mem_ball_zero_iff.2 (hin ζ (mem_closedBall_iff_norm.1 hζ))
    · have h2 := (mem_sphere_iff_norm.1 hζ).le
      exact P.norm_ncoef_le (by linarith) hδ hs.1 hz (hin ζ h2) h2 hM (H ζ h2)
  rw [one_pow, div_one] at h1
  have hr0 := P.jets_r_pos hz
  have hr : 1 / 2 ≤ P.r z := by
    have h2 := (abs_le.1 (P.jets_r_sq_near hz)).1
    nlinarith
  have h3 : (1 / 2 : ℝ) ^ j ≤ √(m ^ j * j.factorial) * P.r z ^ j := by
    have h4 : 1 ≤ √(m ^ j * j.factorial) :=
      Real.one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) hj)
    calc (1 / 2 : ℝ) ^ j = 1 * (1 / 2) ^ j := (one_mul _).symm
      _ ≤ _ := by gcongr
  have h5 : (√(m ^ j * j.factorial) * P.r z ^ j)⁻¹ ≤ 2 ^ j := by
    refine (inv_anti₀ (by positivity) h3).trans_eq ?_
    rw [← inv_pow]; norm_num
  have h6 : 0 ≤ √(m ^ j * j.factorial) * P.r z ^ j := by positivity
  rw [PhysFrame.jet, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg h6]
  calc _ ≤ (2 : ℝ) ^ j * (j.factorial * (M * Real.exp ((m + 1) / 2))) := by gcongr
    _ = _ := by ring

/-- The planar inner products of a coherent vector and a jet, for the weight `exp (-m |ζ|²)`. -/
def planarM (m : ℝ) (j : ℕ) (a b : ℂ) : ℂ :=
  exp (m * (a * conj b) - m * (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2) * (√m * (a - b)) ^ j / √(j.factorial)

theorem planarM_one (j : ℕ) (a b : ℂ) : planarM 1 j a b = LaughlinGap.planarU j a b := by
  simp only [planarM, LaughlinGap.planarU, ofReal_one, one_mul, Real.sqrt_one]

theorem planarM_two (p : ℕ) (a b : ℂ) : planarM 2 p a b = LaughlinGap.planarV p a b := by
  simp only [planarM, LaughlinGap.planarV, ofReal_ofNat]
  congr 4
  ring

end HolLine

end LaughlinSurface
