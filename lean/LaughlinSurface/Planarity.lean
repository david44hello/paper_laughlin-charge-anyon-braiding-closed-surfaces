-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.ChartGeom
public import LaughlinSurface.KerLimit
public import LaughlinGap.Sequence

@[expose] public section

/-!
# The jet systems of surfaces are planar up to every order

At a large scale, and uniformly over all surfaces of the same bounded geometry and all lines whose
curvature is close to the physical area, the jet system of the surface is planar up to order `q`.

* `Planarity.exp_le_pow`: exponential decay is faster than every power.
* `Planarity.isRepr_u`, `Planarity.isRepr_v`: the vectors of the jet system of order zero represent
  the jets of order zero.
* `Planarity.decay_model`: rapid decay of the inner products of jets, uniformly in all models.
* `Planarity.planarChart`: a physical frame gives a chart of the jet system.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

namespace Planarity

/-- Exponential decay is faster than every power. -/
lemma exp_le_pow {ε : ℝ} (hε : 0 < ε) (m : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    Real.exp (-(ε * d)) ≤ m.factorial * Real.exp ε / ε ^ m / (1 + d) ^ m := by
  have h1 : (ε * (1 + d)) ^ m / m.factorial ≤ Real.exp (ε * (1 + d)) :=
    Real.pow_div_factorial_le_exp _ (by positivity) m
  have h2 : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [div_le_iff₀ h2, mul_pow] at h1
  rw [div_div, le_div_iff₀ (by positivity)]
  calc Real.exp (-(ε * d)) * (ε ^ m * (1 + d) ^ m)
      ≤ Real.exp (-(ε * d)) * (Real.exp (ε * (1 + d)) * m.factorial) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = m.factorial * (Real.exp (-(ε * d)) * Real.exp (ε * (1 + d))) := by ring
    _ = m.factorial * Real.exp ε := by rw [← Real.exp_add]; ring_nf

/-- A bound for the curvature remains true with weaker constants. -/
lemma curvIn_weaken {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}
    {w : E.HermWeight} {h : SurfMetric X} {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b')
    (hw : w.CurvIn h a b) : w.CurvIn h a' b' := fun i z hz => by
  have h0 := (h.pos _ (E.chart_hol i) z hz).le
  exact ⟨(mul_le_mul_of_nonneg_right ha h0).trans (hw i z hz).1,
    (hw i z hz).2.trans (mul_le_mul_of_nonneg_right hb h0)⟩

variable {A : ℝ}

lemma near_weaken {S : SurfaceModel A} {δ δ' : ℝ} (hδ : δ ≤ δ') (hS : S.Near δ) : S.Near δ' :=
  curvIn_weaken (by linarith) (by linarith) hS

section Repr

variable {S : SurfaceModel A} {R δ : ℝ}

/-- The vector `u 0 x` represents the jet of order zero at `x`. -/
lemma isRepr_u (D : JetData S R δ) (hR : 1 ≤ R) (x : S.X) :
    HolLine.IsRepr S.w (ENNReal.ofReal (1 * S.L ^ 2 / (2 * Real.pi)) • S.area)
      ((D.Q (D.κ x)).jet 0 (D.ζ x)) (S.toU (D.u hR 0 x)).val := by
  refine ⟨(S.toU (D.u hR 0 x)).hol, fun t ht => ?_⟩
  let t' : HolLine.HolSpace S.E := ⟨t, ht⟩
  have h1 := D.inner_u hR 0 x (S.toU.symm t')
  rw [S.innerU, S.toU.apply_symm_apply] at h1
  rw [one_mul]
  exact h1

/-- The vector `v 0 x` represents the jet of order zero at `x`. -/
lemma isRepr_v (D : JetData S R δ) (hR : 1 ≤ R) (hδ : δ ≤ 1 / 2) (x : S.X) :
    HolLine.IsRepr (S.w.sqK (S.h.scale (S.L ^ 2) S.L_pos))
      (ENNReal.ofReal (2 * S.L ^ 2 / (2 * Real.pi)) • S.area)
      (((D.Q (D.κ x)).sq S.L_pos hδ).jet 0 (D.ζ x)) (S.toV (D.v hR hδ 0 x)).val := by
  refine ⟨(S.toV (D.v hR hδ 0 x)).hol, fun t ht => ?_⟩
  let t' : HolLine.HolSpace S.E.sqK := ⟨t, ht⟩
  have h1 := D.inner_v hR hδ 0 x (S.toV.symm t')
  rw [S.innerV, S.toV.apply_symm_apply] at h1
  exact h1

end Repr

/-- **Rapid decay of the inner products of jets**, with constants that depend on `A` only. -/
theorem decay_model (F2 : DbarL2Estimate) (A : ℝ) :
    ∃ (L₀ δ₀ : ℝ) (CU CV : ℕ → ℕ → ℝ), 1 ≤ L₀ ∧ 0 < δ₀ ∧ ∀ S : SurfaceModel A, L₀ ≤ S.L →
      S.Near δ₀ → ∀ (R δ : ℝ) (hR : 1 ≤ R) (hδ : δ ≤ 1 / 2), 2 ≤ R → δ ≤ 1 / 8 →
      ∀ (D : JetData S R δ) (j m : ℕ) (x y : S.X),
        ‖⟪D.u hR 0 x, D.u hR j y⟫_ℂ‖ ≤ CU j m / (1 + S.geom.dist S.L x y) ^ m ∧
        ‖⟪D.v hR hδ 0 x, D.v hR hδ j y⟫_ℂ‖ ≤ CV j m / (1 + S.geom.dist S.L x y) ^ m := by
  obtain ⟨a₁, L₁, ha₁, hL₁, H₁⟩ := jet_decay F2 A (Λ := 3) (m := 1) (by norm_num) le_rfl
  obtain ⟨a₂, L₂, ha₂, hL₂, H₂⟩ := jet_decay F2 A (Λ := 3) (m := 2) (by norm_num) (by norm_num)
  obtain ⟨L₃, δ₃, hL₃, hδ₃, H₃⟩ := sqK_curvIn A (δ := 1) one_pos
  choose C₁ hC₁ H₁ using H₁
  choose C₂ hC₂ H₂ using H₂
  refine ⟨max L₁ (max L₂ L₃), min δ₃ (1 / 4),
    fun j m => C₁ j * (m.factorial * Real.exp a₁ / a₁ ^ m),
    fun j m => C₂ j * (m.factorial * Real.exp a₂ / a₂ ^ m),
    hL₁.trans (le_max_left _ _), lt_min hδ₃ (by norm_num), ?_⟩
  intro S hL hS R δ hR hδ hR2 hδ8 D j m x y
  have hL1 : L₁ ≤ S.L := (le_max_left _ _).trans hL
  have hL2 : L₂ ≤ S.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL3 : L₃ ≤ S.L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL0 : 0 ≤ S.L := zero_le_one.trans (hL₁.trans hL1)
  have hd : 0 ≤ S.geom.dist S.L x y := S.geom.dist_nonneg hL0 x y
  have hx : ‖D.ζ x‖ < R := (D.ζ_lt x).trans_le hR
  have hy : ‖D.ζ y‖ + 1 < R := by linarith [D.ζ_lt y]
  have hcU : S.w.CurvIn (S.h.scale (S.L ^ 2) S.L_pos) (3 / 4) 3 :=
    curvIn_weaken (by linarith [min_le_right δ₃ (1 / 4)]) (by linarith [min_le_right δ₃ (1 / 4)]) hS
  have hcV : (S.w.sqK (S.h.scale (S.L ^ 2) S.L_pos)).CurvIn (S.h.scale (S.L ^ 2) S.L_pos)
      (3 / 4) 3 :=
    curvIn_weaken (by norm_num) (by norm_num)
      (H₃ S.X S.h S.area S.geom S.L S.L_pos hL3 S.E S.w (near_weaken (min_le_left _ _) hS))
  constructor
  · have h1 := H₁ j S.X S.h S.area S.isArea S.geom S.L S.L_pos hL1 S.E S.w hcU _ _ R δ hδ
      (D.Q (D.κ x)) (D.Q (D.κ y)) (D.ζ x) (D.ζ y) hx hy _ (isRepr_u D hR x)
    rw [D.pt_eq, D.pt_eq, ← D.inner_u hR j y, norm_inner_symm] at h1
    rw [mul_div_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left (exp_le_pow ha₁ m hd) (hC₁ j).le)
  · have h1 := H₂ j S.X S.h S.area S.isArea S.geom S.L S.L_pos hL2 S.E.sqK
      (S.w.sqK (S.h.scale (S.L ^ 2) S.L_pos)) hcV _ _ R (4 * δ) (by linarith)
      ((D.Q (D.κ x)).sq S.L_pos hδ) ((D.Q (D.κ y)).sq S.L_pos hδ) (D.ζ x) (D.ζ y) hx hy _
      (isRepr_v D hR hδ x)
    have hpx : ((D.Q (D.κ x)).sq S.L_pos hδ).pt (D.ζ x) = x := D.pt_eq x
    have hpy : ((D.Q (D.κ y)).sq S.L_pos hδ).pt (D.ζ y) = y := D.pt_eq y
    rw [hpx, hpy, ← D.inner_v hR hδ j y, norm_inner_symm] at h1
    rw [mul_div_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left (exp_le_pow ha₂ m hd) (hC₂ j).le)

/-- **A physical frame gives a chart of the jet system**, if the inner products of jets are close to
the planar ones in its disc, and if its disc contains all points near the centre. -/
def planarChart {S : SurfaceModel A} {R δ : ℝ} (hR : 1 < R) (hδ : δ ≤ 1 / 2) (D : JetData S R δ)
    {o : S.X} (P : HolLine.PhysFrame S.w S.h S.L 1 R δ o) {κ₀ C κ : ℝ} (hκ₀ : 1 ≤ κ₀)
    (hκ : κ₀ ≤ κ) (hC : C ≤ κ) {N : ℕ} {r ε : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hδε : δ ≤ ε)
    (hsup : ∀ y, S.geom.dist S.L o y ≤ r / κ₀ → ∃ ζ : ℂ, ‖ζ‖ < r ∧ P.pt ζ = y)
    (hsub : ∀ z z' : ℂ, ‖z‖ < R → ‖z'‖ < R →
      S.geom.dist S.L (P.pt z) (P.pt z') ≤ C * ‖z - z'‖)
    (gauge rot : ℂ → ℂ) (hg : ∀ z, ‖gauge z‖ = 1) (hrot : ∀ z, ‖rot z‖ = 1)
    (hker : ∀ z z' : ℂ, ‖z‖ < r → ‖z'‖ < r → ∀ j ≤ N,
      ‖⟪D.u hR.le 0 (P.pt z), D.u hR.le j (P.pt z')⟫_ℂ -
        conj (gauge z) * gauge z' * rot z' ^ j * LaughlinGap.planarU j z z'‖ ≤ ε ∧
      ‖⟪D.v hR.le hδ 0 (P.pt z), D.v hR.le hδ j (P.pt z')⟫_ℂ -
        conj (gauge z ^ 2 * rot z) * gauge z' ^ 2 * rot z' ^ (j + 1) *
          LaughlinGap.planarV j z z'‖ ≤ ε) :
    LaughlinGap.PlanarChart (D.system hR hδ) (S.geom.dist S.L) κ N r ε o where
  χ := P.chi
  dens := P.cdens
  gauge := gauge
  rot := rot
  center := P.chi_zero
  χ_meas := P.chi_measurable
  dens_meas := P.cdens_measurable
  gauge_norm := hg
  rot_norm := hrot
  dens_near z hz := (P.cdens_near (hz.trans_le hrR)).trans hδε
  integral f hf := P.lintegral_chi S.L_pos S.isArea hrR f hf
  image_meas := P.chi_image_measurable hrR
  sup y hy := by
    obtain ⟨ζ, hζ, h1⟩ := hsup y
      (hy.trans (div_le_div_of_nonneg_left hr.le (one_pos.trans_le hκ₀) hκ))
    exact ⟨ζ, mem_ball_zero_iff.2 hζ, (P.chi_of_lt (hζ.trans_le hrR)).trans h1⟩
  sub z hz := by
    have h0 : ‖(0 : ℂ)‖ < R := by rw [norm_zero]; exact hr.trans_le hrR
    have h1 := hsub 0 z h0 (hz.trans_le hrR)
    rw [← P.chi_of_lt h0, ← P.chi_of_lt (hz.trans_le hrR), P.chi_zero, zero_sub, norm_neg] at h1
    have h2 : C * ‖z‖ ≤ κ * ‖z‖ := mul_le_mul_of_nonneg_right hC (norm_nonneg z)
    have h3 : (0 : ℝ) ≤ κ := by linarith
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (by linarith) h3))
  kerU j hj z z' hz hz' := by
    rw [P.chi_of_lt (hz.trans_le hrR), P.chi_of_lt (hz'.trans_le hrR)]
    exact (hker z z' hz hz' j hj).1
  kerV j hj z z' hz hz' := by
    rw [P.chi_of_lt (hz.trans_le hrR), P.chi_of_lt (hz'.trans_le hrR)]
    exact (hker z z' hz hz' j hj).2

end Planarity

open Planarity in
/-- The jet systems of surfaces are planar up to order `q` at a large scale, with constants that depend
only on the bound `A` of the geometry. -/
theorem system_planar (F2 : DbarL2Estimate) (A : ℝ) :
    ∃ (κ Cg : ℝ) (CU CV : ℕ → ℕ → ℝ), 1 ≤ κ ∧ ∀ q : ℕ, ∃ (R δ L₀ δ₀ : ℝ) (hR : 1 < R)
      (hδ : δ ≤ 1 / 2), 0 < δ ∧ 1 ≤ L₀ ∧ 0 < δ₀ ∧ ∀ S : SurfaceModel A, L₀ ≤ S.L → S.Near δ₀ →
        (∀ o, Nonempty (HolLine.PhysFrame S.w S.h S.L 1 R δ o)) ∧
        ∀ D : JetData S R δ,
          Nonempty (LaughlinGap.PlanarUpTo CU CV Cg κ q (D.system hR hδ)) := by
  obtain ⟨Cg, -, Hg⟩ := growth_geom A
  obtain ⟨Cd, -, Hd⟩ := dist_pt_le A
  obtain ⟨κ₀, hκ₀, Hf⟩ := exists_physFrame_sup A
  obtain ⟨L₁, δ₁, CU, CV, hL₁, hδ₁, Hdec⟩ := decay_model F2 A
  refine ⟨max κ₀ Cd, Cg, CU, CV, hκ₀.trans (le_max_left _ _), fun q => ?_⟩
  have hq0 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hq1 : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
  obtain ⟨R₀, δ₂, L₂, δ₃, hR₀, hδ₂, hL₂, hδ₃, Hk⟩ := ker_limit F2 A q hq0 hq1
  let R : ℝ := max R₀ 2
  let δ : ℝ := min δ₂ (min (1 / 8) (1 / ((q : ℝ) + 1)))
  have hR2 : 2 ≤ R := le_max_right _ _
  have hR : 1 < R := by linarith
  have hδ0 : 0 < δ := lt_min hδ₂ (lt_min (by norm_num) hq1)
  have hδ8 : δ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδq : δ ≤ 1 / ((q : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hδ : δ ≤ 1 / 2 := by linarith
  obtain ⟨L₃, δ₄, hL₃, hδ₄, Hf⟩ := Hf (R := R) (δ := δ) (by linarith) hδ0
  refine ⟨R, δ, max L₁ (max L₂ L₃), min δ₁ (min δ₃ δ₄), hR, hδ, hδ0,
    hL₁.trans (le_max_left _ _), lt_min hδ₁ (lt_min hδ₃ hδ₄), fun S hL hS => ?_⟩
  have hL1 : L₁ ≤ S.L := (le_max_left _ _).trans hL
  have hL2 : L₂ ≤ S.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL3 : L₃ ≤ S.L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hLone : 1 ≤ S.L := hL₁.trans hL1
  have hLpos : 0 < S.L := one_pos.trans_le hLone
  have hS1 : S.Near δ₁ := near_weaken (min_le_left _ _) hS
  have hS2 : S.Near δ₃ := near_weaken ((min_le_right _ _).trans (min_le_left _ _)) hS
  have hS3 : S.Near δ₄ := near_weaken ((min_le_right _ _).trans (min_le_right _ _)) hS
  have HP := Hf S.X S.h S.area S.isArea S.geom S.L S.L_pos hL3 S.E S.w hS3
  refine ⟨fun o => ⟨(HP o).choose⟩, fun D => ⟨?_⟩⟩
  exact
    { d := S.geom.dist S.L
      d_meas := S.geom.dist_meas S.L
      d_self := S.geom.dist_self S.L
      d_nonneg := S.geom.dist_nonneg hLpos.le
      d_comm := S.geom.dist_comm S.L
      d_tri := S.geom.dist_tri hLpos.le
      growth := Hg S.X S.h S.area S.isArea S.geom S.L hLone
      decayU := fun j m x y => (Hdec S hL1 hS1 R δ hR.le hδ hR2 hδ8 D j m x y).1
      decayV := fun j m x y => (Hdec S hL1 hS1 R δ hR.le hδ hR2 hδ8 D j m x y).2
      chart := by
        intro N hN r ε hr hrq hε o
        obtain ⟨P, hP⟩ := HP o
        obtain ⟨gauge, rot, hg, hrot, hker⟩ :=
          Hk S hL2 hS2 R δ hR.le hδ (le_max_left _ _) (min_le_left _ _) D o P
        have hr1 : r < (q : ℝ) + 1 := by linarith
        have hrR : r ≤ R := hr1.le.trans (hR₀.trans (le_max_left _ _))
        exact ⟨planarChart hR hδ D P hκ₀ (le_max_left _ _) (le_max_right _ _) hr hrR (hδq.trans hε)
          (hP r hr hrR) (Hd S.X S.h S.area S.geom S.L hLpos S.E S.w 1 R δ o P hδ) gauge rot hg hrot
          fun z z' hz hz' j hj =>
            ⟨(hker z z' (hz.trans hr1) (hz'.trans hr1) j (hj.trans hN)).1.trans hε,
              (hker z z' (hz.trans hr1) (hz'.trans hr1) j (hj.trans hN)).2.trans hε⟩⟩ }

end LaughlinSurface
