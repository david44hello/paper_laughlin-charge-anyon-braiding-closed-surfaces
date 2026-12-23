-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.PointWeight
public import LaughlinSurface.PointLine

@[expose] public section

/-!
# Lines with prescribed zeros

The line `𝓛(-D)` carries a smooth metric whose curvature is close to the curvature of `𝓛`. It is
obtained from the singular metric, which is induced by the inclusion, by smoothing it in discs of a
large fixed physical radius around the points of `D`, one point after the other.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

namespace Reduced

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Wider bounds for the curvature. -/
lemma curvIn_wider {E : HolLine X} {w : E.HermWeight} {H : SurfMetric X} {a b a' b' : ℝ}
    (ha : a' ≤ a) (hb : b ≤ b') (hw : w.CurvIn H a b) : w.CurvIn H a' b' := fun i z hz => by
  have h0 := (H.pos _ (E.chart_hol i) z hz).le
  exact ⟨(mul_le_mul_of_nonneg_right ha h0).trans (hw i z hz).1,
    (hw i z hz).2.trans (mul_le_mul_of_nonneg_right hb h0)⟩

/-- Membership in the space of sections that vanish on `D`. -/
lemma mem_vanish_iff {E : HolLine X} {D : X →₀ ℕ} {s : HolLine.HolSpace E} :
    s ∈ E.vanish D ↔ ∀ p, (D p : ℕ∞) ≤ E.ordAt s.val p := Iff.rfl

/-- The line itself, for the divisor zero. -/
def refl {E : HolLine X} (w : E.HermWeight) (H : SurfMetric X) : HolLine.Reduced w H 0 where
  E' := E
  w' := w
  wt := fun _ => 1
  wt_cont := continuous_const
  wt_nonneg := fun _ => zero_le_one
  wt_le_one := fun _ => le_rfl
  j := LinearMap.id
  J := LinearMap.id
  j_nsq := fun s x => by simp
  J_nsq := fun v x => by simp
  j_range := by
    rw [LinearMap.range_id, eq_comm, Submodule.eq_top_iff']
    intro s
    rw [mem_vanish_iff]
    intro p
    simp
  j_ord := fun s q => by simp
  pair := fun s t v h => h

/-- The sections of `𝓛(-D₁)` that vanish on `D₂` are the sections of `𝓛` that vanish on `D₁ + D₂`. -/
lemma range_comp {E : HolLine X} {w : E.HermWeight} {H : SurfMetric X} {D₁ D₂ : X →₀ ℕ}
    (Q₁ : HolLine.Reduced w H D₁) (Q₂ : HolLine.Reduced Q₁.w' H D₂) :
    LinearMap.range (Q₁.j ∘ₗ Q₂.j) = E.vanish (D₁ + D₂) := by
  ext s
  rw [mem_vanish_iff]
  constructor
  · rintro ⟨t, rfl⟩ p
    rw [LinearMap.comp_apply, Q₁.j_ord, Q₂.j_ord, Finsupp.add_apply, Nat.cast_add, add_assoc,
      add_comm (D₂ p : ℕ∞)]
    exact le_add_self
  · intro hs
    have h1 : s ∈ LinearMap.range Q₁.j := by
      rw [Q₁.j_range, mem_vanish_iff]
      intro p
      refine le_trans ?_ (hs p)
      rw [Finsupp.add_apply, Nat.cast_add]
      exact le_self_add
    obtain ⟨t, rfl⟩ := h1
    have h2 : t ∈ LinearMap.range Q₂.j := by
      rw [Q₂.j_range, mem_vanish_iff]
      intro p
      have h3 := hs p
      rw [Q₁.j_ord, Finsupp.add_apply, Nat.cast_add, add_comm (D₁ p : ℕ∞)] at h3
      exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).1 h3
    obtain ⟨u, rfl⟩ := h2
    exact ⟨u, rfl⟩

/-- Removing the zeros of `D₁` and then those of `D₂` removes the zeros of `D₁ + D₂`. -/
def comp {E : HolLine X} {w : E.HermWeight} {H : SurfMetric X} {D₁ D₂ : X →₀ ℕ}
    (Q₁ : HolLine.Reduced w H D₁) (Q₂ : HolLine.Reduced Q₁.w' H D₂) :
    HolLine.Reduced w H (D₁ + D₂) where
  E' := Q₂.E'
  w' := Q₂.w'
  wt := fun x => Q₁.wt x * Q₂.wt x
  wt_cont := Q₁.wt_cont.mul Q₂.wt_cont
  wt_nonneg := fun x => mul_nonneg (Q₁.wt_nonneg x) (Q₂.wt_nonneg x)
  wt_le_one := fun x =>
    (mul_le_of_le_one_right (Q₁.wt_nonneg x) (Q₂.wt_le_one x)).trans (Q₁.wt_le_one x)
  j := Q₁.j ∘ₗ Q₂.j
  J := Q₁.J ∘ₗ Q₂.J
  j_nsq := fun s x => by rw [LinearMap.comp_apply, Q₁.j_nsq, Q₂.j_nsq, mul_assoc]
  J_nsq := fun v x => by rw [LinearMap.comp_apply, Q₁.J_nsq, Q₂.J_nsq, mul_pow, mul_assoc]
  j_range := range_comp Q₁ Q₂
  j_ord := fun s q => by
    rw [LinearMap.comp_apply, Q₁.j_ord, Q₂.j_ord, Finsupp.add_apply, Nat.cast_add, add_assoc,
      add_comm (D₂ q : ℕ∞)]
  pair := fun s t v h => Q₁.pair _ _ _ (Q₂.pair s t v h)

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
/-- A divisor of degree `k + 1` is a point plus a divisor of degree `k`. -/
lemma exists_eq_add_single {D : X →₀ ℕ} {k : ℕ} (hD : D.degree = k + 1) :
    ∃ (D₁ : X →₀ ℕ) (p : X), D = D₁ + Finsupp.single p 1 ∧ D₁.degree = k := by
  classical
  have h0 : D ≠ 0 := by
    rintro rfl
    simp at hD
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 h0
  have h1 : Finsupp.single p 1 ≤ D := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hp)
  have h2 : D = D - Finsupp.single p 1 + Finsupp.single p 1 := (tsub_add_cancel_of_le h1).symm
  refine ⟨D - Finsupp.single p 1, p, h2, ?_⟩
  have h3 := congrArg Finsupp.degree h2
  rw [map_add, Finsupp.degree_single, hD] at h3
  omega

end Reduced

/-- **Removing one zero.** The smoothing disc has a physical radius of the order `R`, and the curvature
changes by at most `C / R²` times the physical area. -/
theorem exists_reduced_point (A : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∃ L₀ : ℝ, 1 ≤ L₀ ∧
    ∀ ρ : ℝ, 0 < ρ → ∃ c : ℝ, 0 < c ∧
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
      (h : SurfMetric X) (μ : Measure X) (_ : h.IsArea μ) (g : BoundedGeom A h μ)
      (L : ℝ) (hL : 0 < L ^ 2), L₀ ≤ L → ∀ (E : HolLine X) (w : E.HermWeight) (a b : ℝ),
        w.CurvIn (h.scale (L ^ 2) hL) a b → ∀ p : X,
        ∃ Q : HolLine.Reduced w (h.scale (L ^ 2) hL) (Finsupp.single p 1),
          Q.w'.CurvIn (h.scale (L ^ 2) hL) (a - C / R ^ 2) (b + C / R ^ 2) ∧
          (∀ x, C * R ≤ g.dist L p x → Q.wt x = 1) ∧ ∀ x, ρ ≤ g.dist L p x → c ≤ Q.wt x := by
  obtain ⟨C, hC, H⟩ := exists_pointWeight A
  refine ⟨C, hC, fun R hR => ?_⟩
  obtain ⟨L₀, hL₀, H⟩ := H R hR
  refine ⟨L₀, hL₀, fun ρ hρ => ?_⟩
  obtain ⟨c₀, hc₀, H⟩ := H ρ hρ
  refine ⟨c₀, hc₀, ?_⟩
  intro X _ _ _ _ _ _ _ _ h μ hμ g L hL hLL E w a b hw p
  obtain ⟨c, wt, hwt, h1, hfar, hlow, hlap⟩ := H X h μ hμ g L hL hLL p
  obtain ⟨Q, rfl, hQ⟩ := exists_reduced_of_weight w (h.scale (L ^ 2) hL) hwt h1 hw hlap
  exact ⟨Q, hQ, hfar, hlow⟩

/-- **Removing all zeros of a divisor of degree `k`**, one after the other. -/
theorem exists_reduced (A : ℝ) (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∃ L₀ : ℝ, 1 ≤ L₀ ∧
    ∀ ρ : ℝ, 0 < ρ → ∃ c : ℝ, 0 < c ∧
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
      (h : SurfMetric X) (μ : Measure X) (_ : h.IsArea μ) (g : BoundedGeom A h μ)
      (L : ℝ) (hL : 0 < L ^ 2), L₀ ≤ L → ∀ (E : HolLine X) (w : E.HermWeight) (a b : ℝ),
        w.CurvIn (h.scale (L ^ 2) hL) a b → ∀ D : X →₀ ℕ, D.degree = k →
        ∃ Q : HolLine.Reduced w (h.scale (L ^ 2) hL) D,
          Q.w'.CurvIn (h.scale (L ^ 2) hL) (a - C / R ^ 2) (b + C / R ^ 2) ∧
          (∀ x, (∀ p ∈ D.support, C * R ≤ g.dist L p x) → Q.wt x = 1) ∧
          ∀ x, (∀ p ∈ D.support, ρ ≤ g.dist L p x) → c ≤ Q.wt x := by
  induction k with
  | zero =>
    refine ⟨1, le_rfl, fun R hR => ⟨1, le_rfl, fun ρ hρ => ⟨1, one_pos, ?_⟩⟩⟩
    intro X _ _ _ _ _ _ _ _ h μ hμ g L hL hLL E w a b hw D hD
    obtain rfl : D = 0 := (Finsupp.degree_eq_zero_iff D).1 hD
    have h1 : 0 ≤ 1 / R ^ 2 := by positivity
    exact ⟨Reduced.refl w _, Reduced.curvIn_wider (by linarith) (by linarith) hw,
      fun _ _ => rfl, fun _ _ => le_rfl⟩
  | succ k ih =>
    obtain ⟨C₁, hC₁, H₁⟩ := ih
    obtain ⟨C₂, hC₂, H₂⟩ := exists_reduced_point A
    refine ⟨C₁ + C₂, by linarith, fun R hR => ?_⟩
    obtain ⟨L₁, hL₁, H₁⟩ := H₁ R hR
    obtain ⟨L₂, hL₂, H₂⟩ := H₂ R hR
    refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), fun ρ hρ => ?_⟩
    obtain ⟨c₁, hc₁, H₁⟩ := H₁ ρ hρ
    obtain ⟨c₂, hc₂, H₂⟩ := H₂ ρ hρ
    refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, ?_⟩
    intro X _ _ _ _ _ _ _ _ h μ hμ g L hL hLL E w a b hw D hD
    obtain ⟨D₁, p, rfl, hD₁⟩ := Reduced.exists_eq_add_single hD
    obtain ⟨Q₁, hw₁, hfar₁, hlow₁⟩ :=
      H₁ X h μ hμ g L hL ((le_max_left _ _).trans hLL) E w a b hw D₁ hD₁
    obtain ⟨Q₂, hw₂, hfar₂, hlow₂⟩ :=
      H₂ X h μ hμ g L hL ((le_max_right _ _).trans hLL) Q₁.E' Q₁.w' _ _ hw₁ p
    have hsub (q : X) (hq : q ∈ D₁.support) : q ∈ (D₁ + Finsupp.single p 1).support := by
      rw [Finsupp.mem_support_iff] at hq ⊢
      rw [Finsupp.add_apply]
      omega
    have hp : p ∈ (D₁ + Finsupp.single p 1).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    have hR0 : 0 ≤ R := by linarith
    refine ⟨Reduced.comp Q₁ Q₂, Reduced.curvIn_wider (le_of_eq ?_) (le_of_eq ?_) hw₂, ?_, ?_⟩
    · rw [add_div]; ring
    · rw [add_div]; ring
    · intro x hx
      have h1 : Q₁.wt x = 1 := hfar₁ x fun q hq =>
        (mul_le_mul_of_nonneg_right (by linarith) hR0).trans (hx q (hsub q hq))
      have h2 : Q₂.wt x = 1 := hfar₂ x
        ((mul_le_mul_of_nonneg_right (by linarith) hR0).trans (hx p hp))
      change Q₁.wt x * Q₂.wt x = 1
      rw [h1, h2, one_mul]
    · intro x hx
      exact mul_le_mul (hlow₁ x fun q hq => hx q (hsub q hq)) (hlow₂ x (hx p hp)) hc₂.le
        (Q₁.wt_nonneg x)

end LaughlinSurface
