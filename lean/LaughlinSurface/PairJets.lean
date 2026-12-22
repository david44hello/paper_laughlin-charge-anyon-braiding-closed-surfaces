-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.PinnedModel
public import LaughlinSurface.Planarity
public import LaughlinGap.Kernels

@[expose] public section

/-!
# Uniform bounds for the jets of order zero and one

* `PairJets.schur`: the Schur test for a nonnegative kernel.
* `PairJets.decay_integral`: the volume growth bounds `∫ (1 + d x y)⁻⁴ dμ(y)`, uniformly in all
  systems with the same growth constant.
* `PairJets.jet_bounds`: in a system that is planar up to some order, the vectors `u j x` are bounded,
  and `∫ |⟪s, u j x⟫|² dμ(x) ≤ B ‖s‖²`, with constants that depend only on the constants of the decay
  and of the growth.
* `PairJets.toFock`: the surface model with the concrete Fock space of `U`.
* `PairJets.h_eq_jets`: the energy in terms of the jets of order zero and one.
* `exists_pair_jets`: the jets of order zero and one on a surface, and the Hamiltonian as an integral.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinGap

noncomputable section

namespace LaughlinSurface

variable {A : ℝ}

namespace PairJets

open scoped ENNReal

/-- **Schur test.** An integral operator with a nonnegative kernel, both marginals of which are at most
`M`, has norm at most `M` on square integrable functions. -/
theorem schur {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ] {k : Y → Y → ℝ≥0∞}
    (hk : Measurable fun P : Y × Y => k P.1 P.2) {f g : Y → ℝ≥0∞} (hg : Measurable g) {M : ℝ≥0∞}
    (h1 : ∀ x, ∫⁻ y, k x y ∂μ ≤ M) (h2 : ∀ y, ∫⁻ x, k x y ∂μ ≤ M)
    (hf : ∀ x, f x ≤ ∫⁻ y, k x y * g y ∂μ) :
    ∫⁻ x, f x ^ 2 ∂μ ≤ M ^ 2 * ∫⁻ y, g y ^ 2 ∂μ := by
  have half : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have half' : ∀ a : ℝ≥0∞, a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := fun a => by rw [← sq, half]
  have hkg : Measurable fun P : Y × Y => k P.1 P.2 * g P.2 ^ 2 :=
    hk.mul ((hg.comp measurable_snd).pow_const 2)
  have cs : ∀ x, f x ^ 2 ≤ M * ∫⁻ y, k x y * g y ^ 2 ∂μ := fun x => by
    have hkx : Measurable (k x) := hk.comp measurable_prodMk_left
    have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ) hkx.aemeasurable
      (hkx.mul (hg.pow_const 2)).aemeasurable (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)
    have h3 : ∀ y, k x y ^ (1 / 2 : ℝ) * (k x y * g y ^ 2) ^ (1 / 2 : ℝ) = k x y * g y := fun y => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc, half', sq,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), half']
    simp only [Pi.mul_apply, h3] at h
    calc f x ^ 2 ≤ ((∫⁻ y, k x y ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ y, k x y * g y ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left' ((hf x).trans h) 2
      _ = (∫⁻ y, k x y ∂μ) * ∫⁻ y, k x y * g y ^ 2 ∂μ := by rw [mul_pow, half, half]
      _ ≤ _ := mul_le_mul_left (h1 x) _
  calc ∫⁻ x, f x ^ 2 ∂μ ≤ ∫⁻ x, M * ∫⁻ y, k x y * g y ^ 2 ∂μ ∂μ := lintegral_mono cs
    _ = M * ∫⁻ x, ∫⁻ y, k x y * g y ^ 2 ∂μ ∂μ := lintegral_const_mul _ hkg.lintegral_prod_right'
    _ = M * ∫⁻ y, ∫⁻ x, k x y * g y ^ 2 ∂μ ∂μ := by rw [lintegral_lintegral_swap hkg.aemeasurable]
    _ ≤ M * ∫⁻ y, M * g y ^ 2 ∂μ := by
        refine mul_le_mul_right (lintegral_mono fun y => ?_) _
        have hky : Measurable fun x => k x y := hk.comp measurable_prodMk_right
        rw [lintegral_mul_const _ hky]
        exact mul_le_mul_left (h2 y) _
    _ = _ := by rw [lintegral_const_mul _ (hg.pow_const 2), ← mul_assoc, sq]

/-- The volume growth bounds the integral of `(1 + d x y)⁻⁴`, uniformly in all systems with the same
growth constant. -/
theorem decay_integral (CU CV : ℕ → ℕ → ℝ) (Cg κ : ℝ) : ∃ G : ℝ, 0 ≤ G ∧
    ∀ (q : ℕ) (T : JetSystem) (P : PlanarUpTo CU CV Cg κ q T) (x : T.X),
      ∫⁻ y, ENNReal.ofReal (1 / (1 + P.d x y) ^ 4) ∂T.μ ≤ ENNReal.ofReal G := by
  by_contra H
  push Not at H
  choose q T P x h using fun n : ℕ => H n n.cast_nonneg
  have geo : IsGeo (X := fun n => (T n).X) (fun n => (T n).μ) (fun n => (P n).d) :=
    { meas := fun n x => (P n).d_meas.comp measurable_prodMk_left
      self := fun n => (P n).d_self
      nonneg := fun n => (P n).d_nonneg
      comm := fun n => (P n).d_comm
      tri := fun n => (P n).d_tri
      growth := by
        refine ⟨|Cg|, abs_nonneg _, fun n x r hr => ?_⟩
        rw [← ENNReal.ofReal_toReal (measure_ne_top (T n).μ _)]
        refine ENNReal.ofReal_le_ofReal (((P n).growth x r hr).trans ?_)
        gcongr
        exact le_abs_self Cg }
  obtain ⟨G, -, hG⟩ := geo.decay_integral
  obtain ⟨n, hn⟩ := exists_nat_ge G
  exact absurd ((hG n (x n)).trans (ENNReal.ofReal_le_ofReal hn)) (not_le.2 (h n))

section system

variable {T : JetSystem}

/-- The vectors `u 0 y` resolve the identity. -/
theorem lintegral_sq_zero (s : T.U) :
    ∫⁻ y, ‖⟪T.u 0 y, s⟫_ℂ‖ₑ ^ 2 ∂T.μ = ENNReal.ofReal (‖s‖ ^ 2) := by
  have hb : BM fun y => ‖⟪T.u 0 y, s⟫_ℂ‖ ^ 2 := ((T.bm_u 0).inner (BM.const s)).normSq
  have h1 : ∫ y, ‖⟪T.u 0 y, s⟫_ℂ‖ ^ 2 ∂T.μ = ‖s‖ ^ 2 := by
    have h2 := T.resU s s
    have h3 : ∀ y, ⟪s, T.u 0 y⟫_ℂ * ⟪T.u 0 y, s⟫_ℂ = ((‖⟪T.u 0 y, s⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun y => by
      rw [← inner_conj_symm s, conj_mul']
      push_cast
      rfl
    simp only [h3] at h2
    rw [integral_complex_ofReal, inner_self_eq_norm_sq_to_K] at h2
    exact ofReal_injective (h2.trans (ofReal_pow _ _).symm)
  rw [← h1, ofReal_integral_eq_lintegral_ofReal (hb.integrable _)
    (Filter.Eventually.of_forall fun y => by positivity)]
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Bounds for the jets** of a system that is planar up to some order, with constants that depend
only on the constants of the decay and of the growth. -/
theorem jet_bounds (CU CV : ℕ → ℕ → ℝ) (Cg κ : ℝ) (j : ℕ) : ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧
    ∀ (q : ℕ) (T : JetSystem) (_ : PlanarUpTo CU CV Cg κ q T), (∀ x, ‖T.u j x‖ ≤ K) ∧
      ∀ s, ∫ x, ‖⟪s, T.u j x⟫_ℂ‖ ^ 2 ∂T.μ ≤ B * ‖s‖ ^ 2 := by
  obtain ⟨G, hG0, hG⟩ := decay_integral CU CV Cg κ
  let C : ℝ := |CU j 4|
  have hC0 : 0 ≤ C := abs_nonneg _
  refine ⟨√(C * (C * G)), (C * G) ^ 2, Real.sqrt_nonneg _, sq_nonneg _, fun q T P => ?_⟩
  -- the kernel
  let k : T.X → T.X → ℝ≥0∞ := fun x y => ‖⟪T.u 0 y, T.u j x⟫_ℂ‖ₑ
  have hkm : Measurable fun P : T.X × T.X => k P.1 P.2 :=
    (((T.bm_u 0).comp measurable_snd).inner ((T.bm_u j).comp measurable_fst)).1.measurable.enorm
  have hkd : ∀ x y, k x y ≤ ENNReal.ofReal C * ENNReal.ofReal (1 / (1 + P.d y x) ^ 4) := fun x y => by
    have hd := P.d_nonneg y x
    rw [← ENNReal.ofReal_mul hC0, mul_one_div]
    change ‖⟪T.u 0 y, T.u j x⟫_ℂ‖ₑ ≤ _
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((P.decayU j 4 y x).trans ?_)
    gcongr
    exact le_abs_self _
  have hk0 : ∀ x y, k x y ≤ ENNReal.ofReal C := fun x y => by
    have hd := P.d_nonneg y x
    refine (hkd x y).trans (mul_le_of_le_one_right' ?_)
    rw [ENNReal.ofReal_le_one]
    exact div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)
  have hdm : ∀ x, Measurable fun y => ENNReal.ofReal (1 / (1 + P.d x y) ^ 4) := fun x =>
    (((measurable_const.add (P.d_meas.comp measurable_prodMk_left)).pow_const 4).const_div
      1).ennreal_ofReal
  have h2 : ∀ y, ∫⁻ x, k x y ∂T.μ ≤ ENNReal.ofReal (C * G) := fun y => by
    refine (lintegral_mono fun x => hkd x y).trans ?_
    rw [lintegral_const_mul _ (hdm y), ENNReal.ofReal_mul hC0]
    exact mul_le_mul_right (hG q T P y) _
  have h1 : ∀ x, ∫⁻ y, k x y ∂T.μ ≤ ENNReal.ofReal (C * G) := fun x => by
    refine (lintegral_mono fun y => hkd x y).trans ?_
    simp only [P.d_comm _ x]
    rw [lintegral_const_mul _ (hdm x), ENNReal.ofReal_mul hC0]
    exact mul_le_mul_right (hG q T P x) _
  constructor
  · intro x
    refine Real.le_sqrt_of_sq_le ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_)
    rw [← lintegral_sq_zero, ENNReal.ofReal_mul hC0]
    have hkx : Measurable (k x) := hkm.comp measurable_prodMk_left
    calc ∫⁻ y, ‖⟪T.u 0 y, T.u j x⟫_ℂ‖ₑ ^ 2 ∂T.μ ≤ ∫⁻ y, ENNReal.ofReal C * k x y ∂T.μ :=
          lintegral_mono fun y => by
            rw [sq]
            exact mul_le_mul_left (hk0 x y) _
      _ = ENNReal.ofReal C * ∫⁻ y, k x y ∂T.μ := lintegral_const_mul _ hkx
      _ ≤ _ := mul_le_mul_right (h1 x) _
  · intro s
    have hb : BM fun x => ⟪s, T.u j x⟫_ℂ := (BM.const s).inner (T.bm_u j)
    have hg : Measurable fun y => ‖⟪T.u 0 y, s⟫_ℂ‖ₑ :=
      ((T.bm_u 0).inner (BM.const s)).1.measurable.enorm
    have hf : ∀ x, ‖⟪s, T.u j x⟫_ℂ‖ₑ ≤ ∫⁻ y, k x y * ‖⟪T.u 0 y, s⟫_ℂ‖ₑ ∂T.μ := fun x => by
      rw [← T.resU s (T.u j x)]
      refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun y => ?_)
      rw [enorm_mul, mul_comm, ← ofReal_norm ⟪s, T.u 0 y⟫_ℂ, norm_inner_symm, ofReal_norm]
    have h3 := schur hkm hg h1 h2 hf
    rw [lintegral_sq_zero, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)] at h3
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (le_trans (le_of_eq ?_) h3)
    rw [ofReal_integral_eq_lintegral_ofReal (hb.normSq.integrable _)
      (Filter.Eventually.of_forall fun y => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The energy in terms of the one-particle annihilators of the jets of order zero and one. -/
theorem h_eq_jets (ψ : T.F) :
    T.h ψ = 2 * ∫ x, ‖T.car.a (T.u 1 x) (T.car.a (T.u 0 x) ψ)‖ ^ 2 ∂T.μ := by
  simp only [JetSystem.h, JetSystem.b_zero_apply, JetSystem.c]

end system

/-- The surface model with the concrete Fock space of `U`. -/
def toFock (S : SurfaceModel A) : SurfaceModel A :=
  { S with
    F := FockSpace S.U
    nF := inferInstance
    iF := inferInstance
    cF := inferInstance
    car := fockCAR S.U }

end PairJets

/-- The jets of order zero and one: bounds and the Hamiltonian as an integral, with constants that
depend only on `A`. -/
theorem exists_pair_jets (F2 : DbarL2Estimate) (A : ℝ) : ∃ K B L₀ δ₀ : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ 1 ≤ L₀ ∧
    0 < δ₀ ∧ ∀ S : SurfaceModel A, L₀ ≤ S.L → S.Near δ₀ → ∃ u₀ u₁ : S.X → S.U,
      StronglyMeasurable u₀ ∧ StronglyMeasurable u₁ ∧ (∀ x, ‖u₀ x‖ ≤ K) ∧ (∀ x, ‖u₁ x‖ ≤ K) ∧
      (∀ s, ∫ x, ‖⟪s, u₀ x⟫_ℂ‖ ^ 2 ∂(ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area) ≤
        B * ‖s‖ ^ 2) ∧
      (∀ s, ∫ x, ‖⟪s, u₁ x⟫_ℂ‖ ^ 2 ∂(ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area) ≤
        B * ‖s‖ ^ 2) ∧
      ∀ ψ : FockSpace S.U, (⟪ψ, S.fockH ψ⟫_ℂ).re =
        2 * ∫ x, ‖(fockCAR S.U).a (u₁ x) ((fockCAR S.U).a (u₀ x) ψ)‖ ^ 2
          ∂(ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area) := by
  obtain ⟨κ, Cg, CU, CV, -, H⟩ := system_planar F2 A
  obtain ⟨R, δ, L₀, δ₀, hR, hδ, -, hL₀, hδ₀, H⟩ := H 1
  obtain ⟨K₀, B₀, hK₀, hB₀, H₀⟩ := PairJets.jet_bounds CU CV Cg κ 0
  obtain ⟨K₁, B₁, hK₁, hB₁, H₁⟩ := PairJets.jet_bounds CU CV Cg κ 1
  refine ⟨max K₀ K₁, max B₀ B₁, L₀, δ₀, hK₀.trans (le_max_left _ _), hB₀.trans (le_max_left _ _),
    hL₀, hδ₀, fun S hL hS => ?_⟩
  obtain ⟨hP, hD⟩ := H (PairJets.toFock S) hL hS
  obtain ⟨D⟩ := exists_jetData (PairJets.toFock S) hR.le hP
  obtain ⟨P⟩ := hD D
  obtain ⟨a₀, b₀⟩ := H₀ 1 _ P
  obtain ⟨a₁, b₁⟩ := H₁ 1 _ P
  refine ⟨D.u hR.le 0, D.u hR.le 1, D.u_meas hR.le 0, D.u_meas hR.le 1,
    fun x => (a₀ x).trans (le_max_left _ _), fun x => (a₁ x).trans (le_max_right _ _),
    fun s => (b₀ s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
    fun s => (b₁ s).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)),
    fun ψ => ?_⟩
  exact (D.system_h hR hδ ψ).symm.trans (PairJets.h_eq_jets (T := D.system hR hδ) ψ)

end LaughlinSurface
