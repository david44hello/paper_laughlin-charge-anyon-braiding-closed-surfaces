-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinGap.Forms
public import LaughlinGap.Planar
public import LaughlinGap.Kernels

@[expose] public section

/-!
# The asymptotic statements

Every form below has a localized kernel, given by finitely many jets at common centres. Its planar
limit is computed with the exact integrals in the plane, and the lift bound turns the limit into a
bound relative to the energy.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace LaughlinGap

section

open scoped ComplexConjugate InnerProductSpace ENNReal
open MeasureTheory Complex Finset Filter Topology Matrix

theorem conj_mul_self_one {w : ℂ} (hw : ‖w‖ = 1) : conj w * w = 1 := by
  rw [Complex.conj_mul', hw]; simp

theorem mul_conj_self_one {w : ℂ} (hw : ‖w‖ = 1) : w * conj w = 1 := by
  rw [mul_comm, conj_mul_self_one hw]

theorem pow_mul_conj_one {w : ℂ} (hw : ‖w‖ = 1) (m : ℕ) : w ^ m * conj w ^ m = 1 := by
  rw [← mul_pow, mul_conj_self_one hw, one_pow]

theorem BM.re {α : Type} [MeasurableSpace α] {f : α → ℂ} (hf : BM f) : BM fun x => (f x).re := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨Complex.continuous_re.comp_stronglyMeasurable hf.1, C, fun x =>
    (Complex.abs_re_le_norm _).trans (hC x)⟩

theorem BM.op_mul {α : Type} [MeasurableSpace α] {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {A B : α → F →L[ℂ] F} (hA : BM A) (hB : BM B) :
    BM fun x => A x * B x := by
  obtain ⟨C, hC⟩ := hA.2
  obtain ⟨D, hD⟩ := hB.2
  refine ⟨hA.1.mul hB.1, C * D, fun x => (norm_mul_le _ _).trans ?_⟩
  exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

theorem BM.op_smul {α : Type} [MeasurableSpace α] {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {A : α → F →L[ℂ] F} (hA : BM A) (c : ℂ) :
    BM fun x => c • A x := by
  obtain ⟨C, hC⟩ := hA.2
  refine ⟨hA.1.const_smul c, ‖c‖ * C, fun x => ?_⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

/-- The pair kernel of level `p`, averaged over the centre. -/
def pairKer (T : JetSystem) (p : ℕ) (x y : T.X) : ℂ :=
  ∫ w, ⟪T.v 0 x, T.v p w⟫_ℂ * conj ⟪T.v 0 y, T.v p w⟫_ℂ ∂T.μ

variable {S : ℕ → JetSystem} {hS : AsymptoticallyPlanar S}

namespace IsKer

/-- The Gram kernels of the one-particle jets. -/
theorem KU (i j : ℕ) : IsKer hS (fun n q => (S n).KU i j (q 0) (q 1))
    (fun z : Fin 2 → ℂ => planarK i j (z 0) (z 1))
    (fun t => conj ((t 0).1 * (t 0).2 ^ i) * ((t 1).1 * (t 1).2 ^ j)) := by
  have h := ((U (hS := hS) i).cconj.mul (U j) (![0, 1] : Fin 2 → Fin 3) ![0, 2] (by decide)
    (by decide)).int (Θ' := fun t => conj ((t 0).1 * (t 0).2 ^ i) * ((t 1).1 * (t 1).2 ^ j)) (by
      intro w t hw1 hw2 ht
      change conj (conj w.1 * (t 0).1 * (t 0).2 ^ i) * (conj w.1 * (t 1).1 * (t 1).2 ^ j) = _
      simp only [map_mul, map_pow, Complex.conj_conj]
      linear_combination (conj (t 0).1 * conj (t 0).2 ^ i * (t 1).1 * (t 1).2 ^ j) *
        mul_conj_self_one hw1)
  refine h.congr (fun n q => ?_) (fun z => ?_) fun _ _ => rfl
  · rw [JetSystem.KU, ← (S n).resU]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    change _ = conj ⟪(S n).u 0 w, (S n).u i (q 0)⟫_ℂ * ⟪(S n).u 0 w, (S n).u j (q 1)⟫_ℂ
    rw [inner_conj_symm]
  · exact (integral_planeMeasure _).symm

theorem pairKer (p : ℕ) : IsKer hS (fun n q => pairKer (S n) p (q 0) (q 1))
    (fun z : Fin 2 → ℂ => 1 / 2 * planarV 0 (z 0) (z 1))
    (fun t => conj ((t 0).1 ^ 2 * (t 0).2) * ((t 1).1 ^ 2 * (t 1).2)) := by
  have h := ((V (hS := hS) p).mul (V p).cconj (![1, 0] : Fin 2 → Fin 3) ![2, 0] (by decide)
    (by decide)).int (Θ' := fun t => conj ((t 0).1 ^ 2 * (t 0).2) * ((t 1).1 ^ 2 * (t 1).2)) (by
      intro w t hw1 hw2 ht
      change conj ((t 0).1 ^ 2 * (t 0).2) * w.1 ^ 2 * w.2 ^ (p + 1) *
        conj (conj ((t 1).1 ^ 2 * (t 1).2) * w.1 ^ 2 * w.2 ^ (p + 1)) = _
      simp only [map_mul, map_pow, Complex.conj_conj]
      linear_combination (conj (t 0).1 ^ 2 * conj (t 0).2 * (t 1).1 ^ 2 * (t 1).2 *
        w.2 ^ (p + 1) * conj w.2 ^ (p + 1)) * pow_mul_conj_one hw1 2 +
        (conj (t 0).1 ^ 2 * conj (t 0).2 * (t 1).1 ^ 2 * (t 1).2) * pow_mul_conj_one hw2 (p + 1))
  refine h.congr (fun n q => rfl) (fun z => ?_) fun _ _ => rfl
  refine Eq.trans ?_ (integral_planeMeasure _).symm
  have := planarV_average p p (z 0) (z 1)
  rw [if_pos rfl] at this
  rw [← this, ← mul_assoc]
  norm_num

end IsKer

namespace JetSystem

variable (T : JetSystem)

theorem bm_KU (i j : ℕ) : BM fun P : T.X × T.X => T.KU i j P.1 P.2 :=
  ((T.bm_u i).comp measurable_fst).inner ((T.bm_u j).comp measurable_snd)

theorem bm_kU (i j : ℕ) : BM fun P : T.X × T.X => ⟪T.u i P.1, T.u j P.2⟫_ℂ := T.bm_KU i j

theorem bm_kV (i j : ℕ) : BM fun P : T.X × T.X => ⟪T.v i P.1, T.v j P.2⟫_ℂ :=
  ((T.bm_v i).comp measurable_fst).inner ((T.bm_v j).comp measurable_snd)

theorem bm_pairKer (p : ℕ) : BM fun P : T.X × T.X => pairKer T p P.1 P.2 :=
  BM.integral (f := fun q : (T.X × T.X) × T.X =>
    ⟪T.v 0 q.1.1, T.v p q.2⟫_ℂ * conj ⟪T.v 0 q.1.2, T.v p q.2⟫_ℂ)
    (((T.bm_kV 0 p).comp (g := fun q : (T.X × T.X) × T.X => (q.1.1, q.2)) (by fun_prop)).mul
      ((T.bm_kV 0 p).comp (g := fun q : (T.X × T.X) × T.X => (q.1.2, q.2)) (by fun_prop)).conj) T.μ

theorem bm_bψ (p : ℕ) (ψ : T.F) : BM fun x => T.b p x ψ := (T.bm_b p).apply (BM.const ψ)

/-- The energy of level `p` as a form in the coherent pair annihilators. -/
theorem level_form (p : ℕ) (ψ : T.F) : ((2 * ∫ x, ‖T.b p x ψ‖ ^ 2 ∂T.μ : ℝ) : ℂ) =
    Qform T.μ (fun x y => 8 * pairKer T p x y) (fun x => T.b 0 x ψ) := by
  have hA : BM fun q : T.X × T.X => 2 * ⟪T.v 0 q.2, T.v p q.1⟫_ℂ :=
    (BM.const 2).mul ((T.bm_kV 0 p).comp measurable_swap)
  have h1 : ∫ x, ⟪T.b p x ψ, T.b p x ψ⟫_ℂ ∂T.μ =
      Qform T.μ (fun y y' => ∫ w, (2 * ⟪T.v 0 y, T.v p w⟫_ℂ) * conj (2 * ⟪T.v 0 y', T.v p w⟫_ℂ) ∂T.μ)
        (fun x => T.b 0 x ψ) := by
    rw [← gram_expand hA hA (T.bm_bψ 0 ψ)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [T.b_expand p w ψ]
  rw [Complex.ofReal_mul, integral_normSq, h1, Complex.ofReal_ofNat, ← Qform_const_mul]
  congr 1
  funext x y
  rw [pairKer, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [map_mul, map_ofNat]
  ring

/-- The two-body part of `H²` as a form in the coherent pair annihilators. -/
theorem T2_form (ψ : T.F) : T.T2 ψ = (Qform T.μ (fun x y =>
    4 * (T.KU 0 0 x y * T.KU 1 1 x y - T.KU 0 1 x y * T.KU 1 0 x y)) (fun x => T.b 0 x ψ)).re := by
  have hk : BM fun P : T.X × T.X =>
      T.KU 0 0 P.1 P.2 * T.KU 1 1 P.1 P.2 - T.KU 0 1 P.1 P.2 * T.KU 1 0 P.1 P.2 :=
    ((T.bm_KU 0 0).mul (T.bm_KU 1 1)).sub ((T.bm_KU 0 1).mul (T.bm_KU 1 0))
  have hb := bm_form (k := fun x y => T.KU 0 0 x y * T.KU 1 1 x y - T.KU 0 1 x y * T.KU 1 0 x y) hk
    (T.bm_bψ 0 ψ)
  rw [Qform_const_mul, T2, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
    Complex.re_ofReal_mul, Qform, ← integral_re' (hb.integrable _)]
  congr 1
  exact (integral_prod _ (hb.re.integrable _)).symm

end JetSystem

/-- Smallness from a complex form. -/
theorem smallForm_of {Q : ∀ n, (S n).F → ℝ} {q : ∀ n, (S n).F → ℂ}
    (h : ∀ n ψ, Q n ψ = (q n ψ).re)
    (hq : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ψ, ‖q n ψ‖ ≤ ε * (S n).h ψ) : SmallForm S Q := by
  intro ε hε
  filter_upwards [hq ε hε] with n hn ψ
  rw [h]
  exact (Complex.abs_re_le_norm _).trans (hn ψ)

section Statements

variable (hS)

include hS

/-- The diagonal inner products of the jets converge to the identity matrix. -/
theorem jets_orthonormal (i j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, ‖(S n).KU i j x x - if i = j then 1 else 0‖ ≤ ε := by
  filter_upwards [((IsKer.KU (hS := hS) i j).reindex (fun _ => (0 : Fin 1)) (by decide)).diag hε]
    with n hn x
  obtain ⟨t, ht, h⟩ := hn x
  change ‖(S n).KU i j x x - conj ((t 0).1 * (t 0).2 ^ i) * ((t 0).1 * (t 0).2 ^ j) *
    planarK i j 0 0‖ ≤ ε at h
  rw [planarK_diag] at h
  by_cases hij : i = j
  · subst hij
    have h1 : conj ((t 0).1 * (t 0).2 ^ i) * ((t 0).1 * (t 0).2 ^ i) = 1 :=
      conj_mul_self_one (by simp [(ht 0).1, (ht 0).2])
    rw [h1, one_mul] at h
    exact h
  · simpa [hij] using h

/-- The pair annihilators of level `p` have asymptotically the energy of level zero. -/
theorem pair_level (p : ℕ) :
    SmallForm S fun n ψ => 2 * ∫ x, ‖(S n).b p x ψ‖ ^ 2 ∂(S n).μ - (S n).h ψ := by
  have hk : IsKer hS (fun n q => 8 * pairKer (S n) p (q 0) (q 1) - 8 * pairKer (S n) 0 (q 0) (q 1))
      _ _ := ((IsKer.pairKer p).const_mul 8).sub ((IsKer.pairKer 0).const_mul 8)
  refine smallForm_of (q := fun n ψ => Qform (S n).μ
    (fun x y => 8 * pairKer (S n) p x y - 8 * pairKer (S n) 0 x y) (fun x => (S n).b 0 x ψ))
    (fun n ψ => ?_) fun ε hε => small_form2 hk (fun z => sub_self _) hε
  rw [Qform_sub ((BM.const 8).mul ((S n).bm_pairKer p)) ((BM.const 8).mul ((S n).bm_pairKer 0))
    ((S n).bm_bψ 0 ψ), ← JetSystem.level_form, ← JetSystem.level_form, ← Complex.ofReal_sub,
    Complex.ofReal_re]
  rfl

/-- The two-body part of `H²` is asymptotically `H`. -/
theorem two_body : SmallForm S fun n ψ => (S n).T2 ψ - (S n).h ψ := by
  have h1 := ((IsKer.KU (hS := hS) 0 0).mul (IsKer.KU 1 1) (![0, 1] : Fin 2 → Fin 2) ![0, 1]
    (by decide) (by decide)).congr (Θ' := fun t => conj ((t 0).1 ^ 2 * (t 0).2) *
      ((t 1).1 ^ 2 * (t 1).2)) (fun _ _ => rfl) (fun _ => rfl) (by
      intro t ht
      change _ = conj ((t 0).1 * (t 0).2 ^ 0) * ((t 1).1 * (t 1).2 ^ 0) *
        (conj ((t 0).1 * (t 0).2 ^ 1) * ((t 1).1 * (t 1).2 ^ 1))
      simp only [map_mul, map_pow]
      ring)
  have h2 := ((IsKer.KU (hS := hS) 0 1).mul (IsKer.KU 1 0) (![0, 1] : Fin 2 → Fin 2) ![0, 1]
    (by decide) (by decide)).congr (Θ' := fun t => conj ((t 0).1 ^ 2 * (t 0).2) *
      ((t 1).1 ^ 2 * (t 1).2)) (fun _ _ => rfl) (fun _ => rfl) (by
      intro t ht
      change _ = conj ((t 0).1 * (t 0).2 ^ 0) * ((t 1).1 * (t 1).2 ^ 1) *
        (conj ((t 0).1 * (t 0).2 ^ 1) * ((t 1).1 * (t 1).2 ^ 0))
      simp only [map_mul, map_pow]
      ring)
  have hk : IsKer hS (fun n q => 4 * ((S n).KU 0 0 (q 0) (q 1) * (S n).KU 1 1 (q 0) (q 1) -
      (S n).KU 0 1 (q 0) (q 1) * (S n).KU 1 0 (q 0) (q 1)) - 8 * pairKer (S n) 0 (q 0) (q 1))
      _ _ := ((h1.sub h2).const_mul 4).sub ((IsKer.pairKer 0).const_mul 8)
  refine smallForm_of (q := fun n ψ => Qform (S n).μ
    (fun x y => 4 * ((S n).KU 0 0 x y * (S n).KU 1 1 x y - (S n).KU 0 1 x y * (S n).KU 1 0 x y) -
      8 * pairKer (S n) 0 x y) (fun x => (S n).b 0 x ψ))
    (fun n ψ => ?_) fun ε hε => small_form2 hk (fun z => ?_) hε
  · rw [Qform_sub ((BM.const 4).mul ((((S n).bm_KU 0 0).mul ((S n).bm_KU 1 1)).sub
      (((S n).bm_KU 0 1).mul ((S n).bm_KU 1 0)))) ((BM.const 8).mul ((S n).bm_pairKer 0))
      ((S n).bm_bψ 0 ψ), ← JetSystem.level_form, Complex.sub_re, Complex.ofReal_re,
      ← JetSystem.T2_form]
    rfl
  · change 4 * (planarK 0 0 (z 0) (z 1) * planarK 1 1 (z 0) (z 1) -
      planarK 0 1 (z 0) (z 1) * planarK 1 0 (z 0) (z 1)) - 8 * (1 / 2 * planarV 0 (z 0) (z 1)) = 0
    rw [planar_two_body]
    ring

end Statements

end

section

open scoped ComplexConjugate InnerProductSpace ENNReal
open MeasureTheory Complex Finset Filter Topology Matrix

/-- The three-body vector with total level `N` and relative level `z`, evaluated at a pair point and
an electron point. -/
def ker3 (T : JetSystem) (N z : ℕ) (y : T.X × T.X) (w : T.X) : ℂ :=
  ∑ p ∈ range (N + 1), (s3 z N p : ℂ) * (⟪T.v 0 y.1, T.v p w⟫_ℂ * ⟪T.u 0 y.2, T.u (N - p) w⟫_ℂ)

/-- Average of a product of two three-body vectors over the centre. -/
def gram3 (T : JetSystem) (N z z' : ℕ) (y y' : T.X × T.X) : ℂ :=
  ∫ w, ker3 T N z y w * conj (ker3 T N z' y' w) ∂T.μ

/-- One of the four terms of the three-body kernel. -/
def term3 (T : JetSystem) (a b i j : ℕ) (y y' : T.X × T.X) : ℂ :=
  T.KU a b y.1 y'.1 * ⟪T.u 0 y.2, T.u j y'.1⟫_ℂ * conj ⟪T.u 0 y'.2, T.u i y.1⟫_ℂ

/-- The three-body kernel of `H²`. -/
def kerT3 (T : JetSystem) (y y' : T.X × T.X) : ℂ :=
  term3 T 0 0 1 1 y y' + term3 T 1 1 0 0 y y' - term3 T 0 1 1 0 y y' - term3 T 1 0 0 1 y y'

theorem integral_four {α : Type} [MeasurableSpace α] {μ : Measure α} {f1 f2 f3 f4 : α → ℂ}
    (h1 : Integrable f1 μ) (h2 : Integrable f2 μ) (h3 : Integrable f3 μ) (h4 : Integrable f4 μ) :
    ∫ x, f1 x ∂μ + ∫ x, f2 x ∂μ - ∫ x, f3 x ∂μ - ∫ x, f4 x ∂μ =
      ∫ x, (f1 x + f2 x - f3 x - f4 x) ∂μ := by
  have h12 : Integrable (fun x => f1 x + f2 x) μ := h1.add h2
  have h123 : Integrable (fun x => f1 x + f2 x - f3 x) μ := h12.sub h3
  rw [integral_sub h123 h4, integral_sub h12 h3, integral_add h1 h2]

namespace JetSystem

variable (T : JetSystem)

theorem bm_Xi (N z : ℕ) (ψ : T.F) : BM fun x => T.Xi N z x ψ := by
  have h1 : BM fun x => T.Xi N z x :=
    BM.sum _ fun p _ => ((T.bm_c (N - p)).op_mul (T.bm_b p)).op_smul (s3 z N p : ℂ)
  exact h1.apply (BM.const ψ)

/-- The coherent field of a pair and an electron. -/
def field3 (ψ : T.F) (y : T.X × T.X) : T.F := T.c 0 y.2 (T.b 0 y.1 ψ)

theorem bm_field3 (ψ : T.F) : BM (T.field3 ψ) :=
  ((T.bm_c 0).comp measurable_snd).apply ((T.bm_bψ 0 ψ).comp measurable_fst)

theorem cb_expand (p j : ℕ) (w : T.X) (ψ : T.F) : T.c j w (T.b p w ψ) =
    ∫ y, conj (2 * (⟪T.v 0 y.1, T.v p w⟫_ℂ * ⟪T.u 0 y.2, T.u j w⟫_ℂ)) • T.field3 ψ y
      ∂(T.μ.prod T.μ) := by
  have hk : BM fun s => ⟪T.u 0 s, T.u j w⟫_ℂ := (T.bm_u 0).inner (BM.const _)
  have hl : BM fun x => 2 * ⟪T.v 0 x, T.v p w⟫_ℂ := (BM.const 2).mul ((T.bm_v 0).inner (BM.const _))
  rw [T.b_expand p w ψ, comp_expand (T.bm_c 0) (T.bm_bψ 0 ψ) hk hl (T.c_expand j w)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [field3, mul_assoc]

theorem bm_pair3 (p j : ℕ) : BM fun q : T.X × (T.X × T.X) =>
    ⟪T.v 0 q.2.1, T.v p q.1⟫_ℂ * ⟪T.u 0 q.2.2, T.u j q.1⟫_ℂ :=
  ((T.bm_kV 0 p).comp (g := fun q : T.X × (T.X × T.X) => (q.2.1, q.1)) (by fun_prop)).mul
    ((T.bm_kU 0 j).comp (g := fun q : T.X × (T.X × T.X) => (q.2.2, q.1)) (by fun_prop))

theorem bm_ker3 (N z : ℕ) : BM fun q : T.X × (T.X × T.X) => ker3 T N z q.2 q.1 :=
  BM.sum _ fun p _ => (BM.const _).mul (T.bm_pair3 p (N - p))

theorem Xi_expand (N z : ℕ) (w : T.X) (ψ : T.F) : T.Xi N z w ψ =
    ∫ y, conj (2 * ker3 T N z y w) • T.field3 ψ y ∂(T.μ.prod T.μ) := by
  have hb : ∀ p, BM fun y : T.X × T.X =>
      conj (2 * (⟪T.v 0 y.1, T.v p w⟫_ℂ * ⟪T.u 0 y.2, T.u (N - p) w⟫_ℂ)) • T.field3 ψ y := fun p =>
    ((BM.const 2).mul ((T.bm_pair3 p (N - p)).comp (g := fun y : T.X × T.X => (w, y))
      measurable_prodMk_left)).conj.smul (T.bm_field3 ψ)
  have h1 : T.Xi N z w ψ = ∑ p ∈ range (N + 1), (s3 z N p : ℂ) • T.c (N - p) w (T.b p w ψ) := by
    simp only [Xi, _root_.sum_apply, _root_.smul_apply, mul_apply_eq_comp]
  have hi : ∀ p ∈ range (N + 1), Integrable (fun y : T.X × T.X => (s3 z N p : ℂ) •
      conj (2 * (⟪T.v 0 y.1, T.v p w⟫_ℂ * ⟪T.u 0 y.2, T.u (N - p) w⟫_ℂ)) • T.field3 ψ y)
      (T.μ.prod T.μ) := fun p _ => ((hb p).integrable _).smul _
  rw [h1]
  simp_rw [cb_expand, ← integral_smul]
  rw [← integral_finset_sum _ hi]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ker3, Finset.mul_sum, map_sum, Finset.sum_smul, smul_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  simp only [map_mul, Complex.conj_ofReal]
  ring

theorem bm_gram3 (N z z' : ℕ) : BM fun P : (T.X × T.X) × (T.X × T.X) =>
    gram3 T N z z' P.1 P.2 :=
  BM.integral (f := fun q : ((T.X × T.X) × (T.X × T.X)) × T.X =>
    ker3 T N z q.1.1 q.2 * conj (ker3 T N z' q.1.2 q.2))
    (((T.bm_ker3 N z).comp (g := fun q : ((T.X × T.X) × (T.X × T.X)) × T.X => (q.2, q.1.1))
      (by fun_prop)).mul ((T.bm_ker3 N z').comp
      (g := fun q : ((T.X × T.X) × (T.X × T.X)) × T.X => (q.2, q.1.2)) (by fun_prop)).conj) T.μ

theorem Xi_form (N z z' : ℕ) (ψ : T.F) : ∫ w, ⟪T.Xi N z w ψ, T.Xi N z' w ψ⟫_ℂ ∂T.μ =
    Qform (T.μ.prod T.μ) (fun y y' => 4 * gram3 T N z z' y y') (T.field3 ψ) := by
  have hA : ∀ z, BM fun q : T.X × (T.X × T.X) => 2 * ker3 T N z q.2 q.1 := fun z =>
    (BM.const 2).mul (T.bm_ker3 N z)
  have h := gram_expand (μ := T.μ) (ν := T.μ.prod T.μ) (hA z) (hA z') (T.bm_field3 ψ)
  simp only [Xi_expand]
  rw [h]
  congr 1
  funext y y'
  rw [gram3, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [map_mul, map_ofNat]
  ring

theorem bm_term3 (a b i j : ℕ) : BM fun P : (T.X × T.X) × (T.X × T.X) =>
    term3 T a b i j P.1 P.2 :=
  (((T.bm_KU a b).comp (g := fun P : (T.X × T.X) × (T.X × T.X) => (P.1.1, P.2.1))
    (by fun_prop)).mul ((T.bm_kU 0 j).comp
    (g := fun P : (T.X × T.X) × (T.X × T.X) => (P.1.2, P.2.1)) (by fun_prop))).mul
    ((T.bm_kU 0 i).comp (g := fun P : (T.X × T.X) × (T.X × T.X) => (P.2.2, P.1.1))
    (by fun_prop)).conj

theorem bm_kerT3 : BM fun P : (T.X × T.X) × (T.X × T.X) => kerT3 T P.1 P.2 :=
  (((T.bm_term3 0 0 1 1).add (T.bm_term3 1 1 0 0)).sub (T.bm_term3 0 1 1 0)).sub
    (T.bm_term3 1 0 0 1)

theorem term3_expand (a b i j : ℕ) (x y : T.X) (ψ : T.F) :
    T.KU a b x y * ⟪T.c j y (T.b 0 x ψ), T.c i x (T.b 0 y ψ)⟫_ℂ =
      ∫ q : T.X × T.X, term3 T a b i j (x, q.1) (y, q.2) *
        ⟪T.field3 ψ (x, q.1), T.field3 ψ (y, q.2)⟫_ℂ ∂(T.μ.prod T.μ) := by
  have hk : ∀ j w, BM fun s => ⟪T.u 0 s, T.u j w⟫_ℂ := fun j w => (T.bm_u 0).inner (BM.const _)
  rw [T.c_expand j y (T.b 0 x ψ), T.c_expand i x (T.b 0 y ψ),
    inner_expand₂ (hk j y) (hk i x) ((T.bm_c 0).apply (BM.const _)) ((T.bm_c 0).apply (BM.const _)),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [term3, field3]
  ring

theorem T3_form (ψ : T.F) : T.T3 ψ =
    (Qform (T.μ.prod T.μ) (fun y y' => -4 * kerT3 T y y') (T.field3 ψ)).re := by
  set H : (T.X × T.X) × (T.X × T.X) → ℂ := fun P =>
    kerT3 T P.1 P.2 * ⟪T.field3 ψ P.1, T.field3 ψ P.2⟫_ℂ with hH
  have hHb : BM H := bm_form (k := kerT3 T) T.bm_kerT3 (T.bm_field3 ψ)
  have hsh : BM fun q : (T.X × T.X) × (T.X × T.X) => H ((q.1.1, q.2.1), (q.1.2, q.2.2)) :=
    hHb.comp (g := fun q : (T.X × T.X) × (T.X × T.X) => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      (by fun_prop)
  have hg : BM fun p : T.X × T.X => ∫ q : T.X × T.X, H ((p.1, q.1), (p.2, q.2)) ∂(T.μ.prod T.μ) :=
    hsh.integral _
  have hE : ∀ x y, T.KU 0 0 x y * ⟪T.c 1 y (T.b 0 x ψ), T.c 1 x (T.b 0 y ψ)⟫_ℂ
      + T.KU 1 1 x y * ⟪T.c 0 y (T.b 0 x ψ), T.c 0 x (T.b 0 y ψ)⟫_ℂ
      - T.KU 0 1 x y * ⟪T.c 0 y (T.b 0 x ψ), T.c 1 x (T.b 0 y ψ)⟫_ℂ
      - T.KU 1 0 x y * ⟪T.c 1 y (T.b 0 x ψ), T.c 0 x (T.b 0 y ψ)⟫_ℂ =
      ∫ q : T.X × T.X, H ((x, q.1), (y, q.2)) ∂(T.μ.prod T.μ) := by
    intro x y
    have hi : ∀ a b i j, Integrable (fun q : T.X × T.X => term3 T a b i j (x, q.1) (y, q.2) *
        ⟪T.field3 ψ (x, q.1), T.field3 ψ (y, q.2)⟫_ℂ) (T.μ.prod T.μ) := fun a b i j =>
      ((bm_form (k := term3 T a b i j) (T.bm_term3 a b i j) (T.bm_field3 ψ)).comp
        (g := fun q : T.X × T.X => ((x, q.1), (y, q.2))) (by fun_prop)).integrable _
    rw [term3_expand, term3_expand, term3_expand, term3_expand,
      integral_four (hi _ _ _ _) (hi _ _ _ _) (hi _ _ _ _) (hi _ _ _ _)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [hH, kerT3]
    ring
  rw [Qform_const_mul, show (-4 : ℂ) = ((-4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, T3]
  congr 1
  simp_rw [hE]
  have h1 : ∀ x, ∫ y, (∫ q : T.X × T.X, H ((x, q.1), (y, q.2)) ∂(T.μ.prod T.μ)).re ∂T.μ =
      (∫ y, ∫ q : T.X × T.X, H ((x, q.1), (y, q.2)) ∂(T.μ.prod T.μ) ∂T.μ).re := fun x =>
    integral_re' ((hg.comp (g := fun y => (x, y)) measurable_prodMk_left).integrable _)
  simp_rw [h1]
  rw [integral_re' ((hg.integral T.μ).integrable _), integral_shuffle hHb]
  rfl

theorem r3_form (z : ℕ) (ψ : T.F) : ((T.r3 z ψ : ℝ) : ℂ) =
    Qform (T.μ.prod T.μ) (fun y y' => 12 * gram3 T z z z y y') (T.field3 ψ) := by
  rw [r3, Complex.ofReal_mul, integral_normSq, Xi_form, Complex.ofReal_ofNat, ← Qform_const_mul]
  congr 1
  funext y y'
  ring

end JetSystem

variable {S : ℕ → JetSystem} {hS : AsymptoticallyPlanar S}

/-- The common phase of the three-body kernels. -/
def phase3 (t : Fin 4 → ℂ × ℂ) : ℂ :=
  conj ((t 0).1 ^ 2 * (t 0).2 * (t 1).1) * ((t 2).1 ^ 2 * (t 2).2 * (t 3).1)

theorem phase3_unit (t : Fin 4 → ℂ × ℂ) (ht : UnitPhase t) : ‖phase3 t‖ = 1 := by
  simp [phase3, (ht 0).1, (ht 0).2, (ht 1).1, (ht 2).1, (ht 2).2, (ht 3).1]

namespace IsKer

theorem ker3 (N z : ℕ) : IsKer hS (fun n q => ker3 (S n) N z (q 0, q 1) (q 2))
    (fun a : Fin 3 → ℂ => Phi3 N z (a 0) (a 1) (a 2))
    (fun t => conj ((t 0).1 ^ 2 * (t 0).2 * (t 1).1) * ((t 2).1 ^ 3 * (t 2).2 ^ (N + 1))) := by
  refine IsKer.sum (range (N + 1))
    (f := fun p n q => (s3 z N p : ℂ) * (⟪(S n).v 0 (q 0), (S n).v p (q 2)⟫_ℂ *
      ⟪(S n).u 0 (q 1), (S n).u (N - p) (q 2)⟫_ℂ))
    (G := fun p a => (s3 z N p : ℂ) * (planarV p (a 0) (a 2) * planarU (N - p) (a 1) (a 2)))
    (fun t ht => by simp [(ht 0).1, (ht 0).2, (ht 1).1, (ht 2).1, (ht 2).2]) fun p hp => ?_
  have h := (((V (hS := hS) p).mul (U (N - p)) (![0, 2] : Fin 2 → Fin 3) ![1, 2] (by decide)
    (by decide)).const_mul (s3 z N p : ℂ))
  refine h.congr (fun _ _ => rfl) (fun _ => rfl) fun t ht => ?_
  change _ = conj ((t 0).1 ^ 2 * (t 0).2) * (t 2).1 ^ 2 * (t 2).2 ^ (p + 1) *
    (conj (t 1).1 * (t 2).1 * (t 2).2 ^ (N - p))
  have e : (t 2).2 ^ (p + 1) * (t 2).2 ^ (N - p) = (t 2).2 ^ (N + 1) := by
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.1 hp
    omega
  simp only [map_mul, map_pow]
  linear_combination (-(conj (t 0).1 ^ 2 * conj (t 0).2 * conj (t 1).1 * (t 2).1 ^ 3)) * e

theorem gram3 (N z z' : ℕ) : IsKer hS
    (fun n q => gram3 (S n) N z z' (q 0, q 1) (q 2, q 3))
    (fun a : Fin 4 → ℂ => ∫ w, Phi3 N z (a 0) (a 1) w * conj (Phi3 N z' (a 2) (a 3) w)
      ∂planeMeasure) phase3 := by
  have h := ((ker3 (hS := hS) N z).mul (ker3 N z').cconj (![1, 2, 0] : Fin 3 → Fin 5) ![3, 4, 0]
    (by decide) (by decide)).int (Θ' := phase3) (by
      intro w t hw1 hw2 ht
      change conj ((t 0).1 ^ 2 * (t 0).2 * (t 1).1) * (w.1 ^ 3 * w.2 ^ (N + 1)) *
        conj (conj ((t 2).1 ^ 2 * (t 2).2 * (t 3).1) * (w.1 ^ 3 * w.2 ^ (N + 1))) = _
      simp only [phase3, map_mul, map_pow, Complex.conj_conj]
      linear_combination (conj (t 0).1 ^ 2 * conj (t 0).2 * conj (t 1).1 *
        ((t 2).1 ^ 2 * (t 2).2 * (t 3).1) * w.2 ^ (N + 1) * conj w.2 ^ (N + 1)) *
          pow_mul_conj_one hw1 3 +
        (conj (t 0).1 ^ 2 * conj (t 0).2 * conj (t 1).1 *
        ((t 2).1 ^ 2 * (t 2).2 * (t 3).1)) * pow_mul_conj_one hw2 (N + 1))
  exact h.congr (fun _ _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem gram3_diag (z : ℕ) : IsKer hS
    (fun n q => LaughlinGap.gram3 (S n) z z z (q 0, q 1) (q 2, q 3))
    (fun a : Fin 4 → ℂ => 1 / 3 * planarR3 z (a 0) (a 1) (a 2) (a 3)) phase3 := by
  refine (gram3 z z z).congr (fun _ _ => rfl) (fun a => ?_) fun _ _ => rfl
  rw [integral_planeMeasure, planarR3, ← mul_assoc]
  norm_num

theorem term3 {a b i j : ℕ} (h1 : a + i = 1) (h2 : b + j = 1) : IsKer hS
    (fun n q => term3 (S n) a b i j (q 0, q 1) (q 2, q 3))
    (fun z : Fin 4 → ℂ => planarK a b (z 0) (z 2) * planarU j (z 1) (z 2) *
      conj (planarU i (z 3) (z 0))) phase3 := by
  have h := ((KU (hS := hS) a b).mul (U j) (![0, 2] : Fin 2 → Fin 3) ![1, 2] (by decide)
    (by decide)).mul (U i).cconj (![0, 1, 2] : Fin 3 → Fin 4) ![3, 0] (by decide) (by decide)
  refine h.congr (fun _ _ => rfl) (fun _ => rfl) fun t ht => ?_
  change _ = conj ((t 0).1 * (t 0).2 ^ a) * ((t 2).1 * (t 2).2 ^ b) *
    (conj (t 1).1 * (t 2).1 * (t 2).2 ^ j) * conj (conj (t 3).1 * (t 0).1 * (t 0).2 ^ i)
  have e1 : conj (t 0).2 ^ a * conj (t 0).2 ^ i = conj (t 0).2 := by rw [← pow_add, h1, pow_one]
  have e2 : (t 2).2 ^ b * (t 2).2 ^ j = (t 2).2 := by rw [← pow_add, h2, pow_one]
  simp only [phase3, map_mul, map_pow, Complex.conj_conj]
  linear_combination (-(conj (t 0).1 ^ 2 * conj (t 1).1 * (t 2).1 ^ 2 * (t 3).1 *
    ((t 2).2 ^ b * (t 2).2 ^ j))) * e1 - (conj (t 0).1 ^ 2 * conj (t 1).1 * (t 2).1 ^ 2 *
    (t 3).1 * conj (t 0).2) * e2

theorem kerT3 : IsKer hS (fun n q => kerT3 (S n) (q 0, q 1) (q 2, q 3))
    (fun z : Fin 4 → ℂ => planarT3 (z 0) (z 1) (z 2) (z 3)) phase3 :=
  (((term3 (a := 0) (b := 0) (i := 1) (j := 1) rfl rfl).add
    (term3 (a := 1) (b := 1) (i := 0) (j := 0) rfl rfl)).sub
    (term3 (a := 0) (b := 1) (i := 1) (j := 0) rfl rfl)).sub
    (term3 (a := 1) (b := 0) (i := 0) (j := 1) rfl rfl)

end IsKer

/-- Four-point forms with vanishing planar limit are small. -/
theorem small_form4 {k : ∀ n, (S n).X × (S n).X → (S n).X × (S n).X → ℂ} {G : (Fin 4 → ℂ) → ℂ}
    {Θ : (Fin 4 → ℂ × ℂ) → ℂ}
    (h : IsKer hS (fun n q => k n (q 0, q 1) (q 2, q 3)) G Θ) (hG : ∀ z, G z = 0)
    {C : ∀ n, (S n).X → (S n).F →L[ℂ] (S n).F} (hCm : ∀ n, BM (C n))
    (hC : ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, ‖C n x‖ ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ψ : (S n).F,
      ‖Qform ((S n).μ.prod (S n).μ) (k n) (fun y => C n y.2 ((S n).b 0 y.1 ψ))‖ ≤
        ε * (S n).h ψ := by
  obtain ⟨M, hM0, hM⟩ := hC
  filter_upwards [form4_bound h le_rfl (by simp [hG]) (by simp [hG]) hCm hM0 hM
    (show 0 < ε / (M ^ 2 + 1) by positivity)] with n hn ψ
  refine (hn ψ).trans ?_
  have hh := (S n).h_nonneg ψ
  gcongr
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  gcongr
  linarith

theorem small_field3 {k : ∀ n, (S n).X × (S n).X → (S n).X × (S n).X → ℂ} {G : (Fin 4 → ℂ) → ℂ}
    {Θ : (Fin 4 → ℂ × ℂ) → ℂ}
    (h : IsKer hS (fun n q => k n (q 0, q 1) (q 2, q 3)) G Θ) (hG : ∀ z, G z = 0)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ ψ : (S n).F,
      ‖Qform ((S n).μ.prod (S n).μ) (k n) ((S n).field3 ψ)‖ ≤ ε * (S n).h ψ :=
  small_form4 (C := fun n => (S n).c 0) h hG (fun n => (S n).bm_c 0) (hS.c_bound 0) ε hε

section Statements

variable (hS)

include hS

/-- Averaging over the centre, three-body case. -/
theorem average3 {T z z' : ℕ} (hz : z ≤ T) (hz' : z' ≤ T) :
    SmallForm S fun n ψ => ∫ x, (⟪(S n).Xi T z x ψ, (S n).Xi T z' x ψ⟫_ℂ).re ∂(S n).μ -
      if z = z' then ∫ x, ‖(S n).Xi z z x ψ‖ ^ 2 ∂(S n).μ else 0 := by
  have hre : ∀ n ψ, ∫ x, (⟪(S n).Xi T z x ψ, (S n).Xi T z' x ψ⟫_ℂ).re ∂(S n).μ =
      (Qform ((S n).μ.prod (S n).μ) (fun y y' => 4 * gram3 (S n) T z z' y y')
        ((S n).field3 ψ)).re := fun n ψ => by
    rw [integral_re' ((((S n).bm_Xi T z ψ).inner ((S n).bm_Xi T z' ψ)).integrable _),
      JetSystem.Xi_form]
  have hav := fun (a b a' b' : ℂ) => planar_average3 hz hz' a b a' b'
  by_cases hzz : z = z'
  · subst hzz
    have hk : IsKer hS (fun n q => 4 * gram3 (S n) T z z (q 0, q 1) (q 2, q 3) -
        4 * gram3 (S n) z z z (q 0, q 1) (q 2, q 3)) _ _ :=
      ((IsKer.gram3 T z z).const_mul 4).sub ((IsKer.gram3_diag z).const_mul 4)
    refine smallForm_of (q := fun n ψ => Qform ((S n).μ.prod (S n).μ) (fun y y' =>
      4 * gram3 (S n) T z z y y' - 4 * gram3 (S n) z z z y y') ((S n).field3 ψ))
      (fun n ψ => ?_) fun ε hε => small_field3 (k := fun n y y' =>
        4 * gram3 (S n) T z z y y' - 4 * gram3 (S n) z z z y y') hk (fun a => ?_) ε hε
    · rw [if_pos rfl, hre, Qform_sub ((BM.const 4).mul ((S n).bm_gram3 T z z))
        ((BM.const 4).mul ((S n).bm_gram3 z z z)) ((S n).bm_field3 ψ), Complex.sub_re]
      congr 1
      rw [← JetSystem.Xi_form, ← integral_normSq, Complex.ofReal_re]
    · have := hav (a 0) (a 1) (a 2) (a 3)
      rw [if_pos rfl] at this
      rw [integral_planeMeasure, ← this]
      ring
  · have hk : IsKer hS (fun n q => 4 * gram3 (S n) T z z' (q 0, q 1) (q 2, q 3)) _ _ :=
      (IsKer.gram3 T z z').const_mul 4
    refine smallForm_of (q := fun n ψ => Qform ((S n).μ.prod (S n).μ) (fun y y' =>
      4 * gram3 (S n) T z z' y y') ((S n).field3 ψ))
      (fun n ψ => ?_) fun ε hε => small_field3 (k := fun n y y' =>
        4 * gram3 (S n) T z z' y y') hk (fun a => ?_) ε hε
    · rw [if_neg hzz, sub_zero, hre]
    · have := hav (a 0) (a 1) (a 2) (a 3)
      rw [if_neg hzz] at this
      rw [integral_planeMeasure]
      linear_combination (4 / 3) * this

end Statements

/-! ### The tail of the three-body series -/

theorem lintegral_plane3_le {f : ℂ × ℂ × ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, f (a, b, c) ∂planeMeasure ∂planeMeasure ∂planeMeasure ≤ ∫⁻ q, f q := by
  calc _ ≤ ∫⁻ a, ∫⁻ b, ∫⁻ c, f (a, b, c) := by
        refine (lintegral_planeMeasure_le _).trans (lintegral_mono fun a => ?_)
        refine (lintegral_planeMeasure_le _).trans (lintegral_mono fun b => ?_)
        exact lintegral_planeMeasure_le _
    _ = _ := by
        rw [Measure.volume_eq_prod, lintegral_prod _ hf.aemeasurable]
        refine lintegral_congr fun a => ?_
        have h : Measurable fun q : ℂ × ℂ => f (a, q) := hf.comp measurable_prodMk_left
        rw [Measure.volume_eq_prod]
        exact (lintegral_prod _ h.aemeasurable).symm

/-- The remainder of the three-body series after level `J`. -/
def rest3 (J : ℕ) (a : Fin 4 → ℂ) : ℂ :=
  -4 * planarT3 (a 0) (a 1) (a 2) (a 3) -
    ∑ z ∈ range (J + 1), (q3 z : ℂ) * (12 * (1 / 3 * planarR3 z (a 0) (a 1) (a 2) (a 3)))

theorem rest3_le (J : ℕ) (a : Fin 4 → ℂ) : ‖rest3 J a‖ₑ ≤
    ∑' z : ℕ, 4 * ‖q3 (z + (J + 1))‖ₑ * ‖planarR3 (z + (J + 1)) (a 0) (a 1) (a 2) (a 3)‖ₑ := by
  have h1 := planar_three_body (a 0) (a 1) (a 2) (a 3)
  have h2 := ((hasSum_nat_add_iff' (J + 1)).2 h1).mul_left 4
  have h3 : rest3 J a = ∑' z : ℕ, 4 * ((q3 (z + (J + 1)) : ℂ) *
      planarR3 (z + (J + 1)) (a 0) (a 1) (a 2) (a 3)) := by
    rw [h2.tsum_eq, rest3, mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun z _ => ?_
      ring
  rw [h3]
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun z => ?_)
  rw [enorm_mul, enorm_mul, ← mul_assoc]
  gcongr
  · rw [← ofReal_norm_eq_enorm]; simp
  · rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, Complex.norm_real]

theorem three_body_series (C : ℝ) (N : ℕ) :
    ∑' z : ℕ, 4 * ‖q3 z‖ₑ * ENNReal.ofReal (C * (z + 1) ^ N) ≠ ∞ := by
  have hs : Summable fun z : ℕ => 24 * |C| * (((z + 1 : ℕ) : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (z + 1)) :=
    ((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (N + 1)
      (r := 1 / 2) (by norm_num))).mul_left _
  have hnn : ∀ z : ℕ, 0 ≤ 24 * |C| * (((z + 1 : ℕ) : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (z + 1)) :=
    fun z => by positivity
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' z : ℕ, 24 * |C| *
    (((z + 1 : ℕ) : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (z + 1)))) ENNReal.ofReal_ne_top ?_
  rw [ENNReal.ofReal_tsum_of_nonneg hnn hs]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [← ofReal_norm_eq_enorm, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ‖q3 z‖ ≤ 3 * (z + 1) * (1 / 2) ^ z := by
    rw [q3, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      show |(-1 / 2 : ℝ)| = 1 / 2 by rw [abs_div]; norm_num]
    gcongr
    have hz : (0 : ℝ) ≤ z := Nat.cast_nonneg z
    rw [abs_le]
    constructor <;> linarith
  calc 4 * ‖q3 z‖ * (C * (z + 1) ^ N) ≤ 4 * ‖q3 z‖ * (|C| * (z + 1) ^ N) := by
        gcongr
        exact le_abs_self C
    _ ≤ 4 * (3 * (z + 1) * (1 / 2) ^ z) * (|C| * (z + 1) ^ N) := by gcongr
    _ = _ := by push_cast; ring

section Statements2

variable (hS)

include hS

theorem rest3_ker (J : ℕ) : IsKer hS (fun n q => -4 * kerT3 (S n) (q 0, q 1) (q 2, q 3) -
    ∑ z ∈ range (J + 1), (q3 z : ℂ) * (12 * gram3 (S n) z z z (q 0, q 1) (q 2, q 3)))
    (rest3 J) phase3 :=
  (IsKer.kerT3.const_mul (-4)).sub (IsKer.sum _ phase3_unit fun z _ =>
    ((IsKer.gram3_diag z).const_mul 12).const_mul (q3 z : ℂ))

/-- The three-body part of `H²` as a rapidly converging sum over relative levels. -/
theorem three_body (ε : ℝ) (hε : 0 < ε) : ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ᶠ n in atTop, ∀ ψ,
    |(S n).T3 ψ - ∑ z ∈ range (J + 1), q3 z * (S n).r3 z ψ| ≤ ε * (S n).h ψ := by
  obtain ⟨M, hM0, hM⟩ := hS.c_bound 0
  obtain ⟨C, N, hCN⟩ := planarR3_bound
  set δ : ℝ := ε / (2 * (M ^ 2 + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have ht := ENNReal.tendsto_sum_nat_add _ (three_body_series C N)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1
    (ht.eventually_le_const (show (0 : ℝ≥0∞) < ENNReal.ofReal δ by simpa using hδ0))
  refine ⟨J₀, fun J hJ => ?_⟩
  have hR : ∀ z, Measurable fun a : Fin 4 → ℂ => ‖planarR3 z (a 0) (a 1) (a 2) (a 3)‖ₑ := by
    intro z
    have h1 := (((IsKer.gram3_diag (hS := hS) z).const_mul 3).locP.1 ()).enorm
    have e : (fun a : Fin 4 → ℂ => ‖planarR3 z (a 0) (a 1) (a 2) (a 3)‖ₑ) =
        fun a : Fin 4 → ℂ => ‖3 * (1 / 3 * planarR3 z (a 0) (a 1) (a 2) (a 3))‖ₑ := by
      funext a
      congr 1
      ring
    rw [e]
    exact h1
  -- the integral of the remainder along a section
  have sect : ∀ g : ℂ × ℂ × ℂ → Fin 4 → ℂ, Measurable g →
      (∀ z, ∫⁻ q, ‖planarR3 z (g q 0) (g q 1) (g q 2) (g q 3)‖ₑ ≤ ENNReal.ofReal (C * (z + 1) ^ N)) →
      ∫⁻ q, ‖rest3 J (g q)‖ₑ ≤ ENNReal.ofReal δ := by
    intro g hg hb
    refine le_trans ?_ (hJ₀ (J + 1) (by omega))
    refine (lintegral_mono fun q => rest3_le J (g q)).trans ?_
    have hRg : ∀ z, Measurable fun q => ‖planarR3 z (g q 0) (g q 1) (g q 2) (g q 3)‖ₑ :=
      fun z => (hR z).comp hg
    have hRg' : ∀ z : ℕ, AEMeasurable (fun q => 4 * ‖q3 (z + (J + 1))‖ₑ *
        ‖planarR3 (z + (J + 1)) (g q 0) (g q 1) (g q 2) (g q 3)‖ₑ) volume := fun z =>
      ((hRg _).const_mul _).aemeasurable
    rw [lintegral_tsum hRg']
    refine ENNReal.tsum_le_tsum fun z => ?_
    rw [lintegral_const_mul _ (hRg _)]
    gcongr
    exact hb _
  have hm := (rest3_ker hS J).locP.1 ()
  have g1 : Measurable fun q : ℂ × ℂ × ℂ => (![0, q.1, q.2.1, q.2.2] : Fin 4 → ℂ) := by
    refine measurable_pi_iff.2 fun a => ?_
    fin_cases a
    · exact measurable_const
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd
  have g2 : Measurable fun q : ℂ × ℂ × ℂ => (![q.1, q.2.1, 0, q.2.2] : Fin 4 → ℂ) := by
    refine measurable_pi_iff.2 fun a => ?_
    fin_cases a
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_const
    · exact measurable_snd.comp measurable_snd
  have b1 := (lintegral_plane3_le (hm.comp g1).enorm).trans (sect _ g1 fun z => (hCN z).1 0)
  have b2 := (lintegral_plane3_le (hm.comp g2).enorm).trans (sect _ g2 fun z => (hCN z).2 0)
  filter_upwards [form4_bound (k := fun n y y' => -4 * kerT3 (S n) y y' -
    ∑ z ∈ range (J + 1), (q3 z : ℂ) * (12 * gram3 (S n) z z z y y')) (rest3_ker hS J) hδ0.le
    b1 b2 (fun n => (S n).bm_c 0) hM0 hM hδ0] with n hn ψ
  have hk : ∀ z ∈ range (J + 1), BM fun P : ((S n).X × (S n).X) × ((S n).X × (S n).X) =>
      (q3 z : ℂ) * (12 * gram3 (S n) z z z P.1 P.2) := fun z _ =>
    (BM.const _).mul ((BM.const 12).mul ((S n).bm_gram3 z z z))
  have e : (S n).T3 ψ - ∑ z ∈ range (J + 1), q3 z * (S n).r3 z ψ =
      (Qform ((S n).μ.prod (S n).μ) (fun y y' => -4 * kerT3 (S n) y y' -
        ∑ z ∈ range (J + 1), (q3 z : ℂ) * (12 * gram3 (S n) z z z y y')) ((S n).field3 ψ)).re := by
    rw [Qform_sub ((BM.const (-4)).mul (S n).bm_kerT3) (BM.sum _ hk) ((S n).bm_field3 ψ),
      Qform_sum _ hk ((S n).bm_field3 ψ), Complex.sub_re, ← JetSystem.T3_form]
    congr 1
    simp_rw [Qform_const_mul (q3 _ : ℂ), ← JetSystem.r3_form, ← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum, Complex.ofReal_re]
  rw [e]
  refine (Complex.abs_re_le_norm _).trans ((hn ψ).trans ?_)
  have hh := (S n).h_nonneg ψ
  gcongr
  have : (δ + δ) * (M ^ 2 + 1) = ε := by rw [hδ]; field_simp; ring
  nlinarith

end Statements2

end

section

open scoped ComplexConjugate InnerProductSpace ENNReal
open MeasureTheory Complex Finset Filter Topology Matrix

/-! ### Symmetry of the coupling coefficients -/

section Symmetry

open Polynomial

theorem reflect_pow_one {P : ℝ[X]} (hP : P.natDegree ≤ 1) (n : ℕ) :
    reflect n (P ^ n) = (reflect 1 P) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, reflect_mul _ _ (natDegree_pow_le_of_le n hP |>.trans (by simp)) hP, ih, pow_succ]

theorem coup_symm (u : ℝ) {r T p : ℕ} (hr : r ≤ T) (hp : p ≤ T) :
    coup u u r T (T - p) = (-1) ^ r * coup u u r T p := by
  have d1 : (Polynomial.C u * X - Polynomial.C u : ℝ[X]).natDegree ≤ 1 := by
    compute_degree
  have d2 : (Polynomial.C u * X + Polynomial.C u : ℝ[X]).natDegree ≤ 1 := by
    compute_degree
  have e1 : reflect 1 (Polynomial.C u * X - Polynomial.C u : ℝ[X]) =
      Polynomial.C (-1) * (Polynomial.C u * X - Polynomial.C u) := by
    ext i
    rw [coeff_reflect]
    rcases i with _ | _ | i
    · simp [revAt_le]
    · simp [revAt_le]
    · rw [revAt_eq_self_of_lt (by omega)]
      simp [coeff_X, coeff_C]
  have e2 : reflect 1 (Polynomial.C u * X + Polynomial.C u : ℝ[X]) =
      Polynomial.C u * X + Polynomial.C u := by
    ext i
    rw [coeff_reflect]
    rcases i with _ | _ | i
    · simp [revAt_le]
    · simp [revAt_le]
    · rw [revAt_eq_self_of_lt (by omega)]
  have key : ((Polynomial.C u * X - Polynomial.C u) ^ r *
      (Polynomial.C u * X + Polynomial.C u) ^ (T - r) : ℝ[X]).coeff (T - p) =
      (-1) ^ r * ((Polynomial.C u * X - Polynomial.C u) ^ r *
      (Polynomial.C u * X + Polynomial.C u) ^ (T - r) : ℝ[X]).coeff p := by
    have n1 : ((Polynomial.C u * X - Polynomial.C u) ^ r : ℝ[X]).natDegree ≤ r := by
      simpa using natDegree_pow_le_of_le r d1
    have n2 : ((Polynomial.C u * X + Polynomial.C u) ^ (T - r) : ℝ[X]).natDegree ≤ T - r := by
      simpa using natDegree_pow_le_of_le (T - r) d2
    have h := reflect_mul ((Polynomial.C u * X - Polynomial.C u) ^ r : ℝ[X])
      ((Polynomial.C u * X + Polynomial.C u) ^ (T - r)) n1 n2
    rw [reflect_pow_one d1, reflect_pow_one d2, e1, e2, Nat.add_sub_cancel' hr, mul_pow,
      ← Polynomial.C_pow, mul_assoc] at h
    have h2 := congrArg (fun P : ℝ[X] => P.coeff p) h
    simp only [coeff_reflect, revAt_le hp, coeff_C_mul] at h2
    exact h2
  rw [coup, coup, if_pos ⟨hr, Nat.sub_le _ _⟩, if_pos ⟨hr, hp⟩, key, Nat.sub_sub_self hp,
    mul_comm (((T - p).factorial : ℕ) : ℝ)]
  ring

theorem s4_antisymm {D r : ℕ} (hr : Odd r) (p j k : ℕ) : s4 D r p k j = -s4 D r p j k := by
  unfold s4
  rw [add_comm k j, show p + k + j = p + j + k by ring]
  split_ifs with h
  · have h1 : s2 r (j + k) k = -s2 r (j + k) j := by
      have := coup_symm (1 / √2) (p := j) h.2.1 (Nat.le_add_right j k)
      rw [Nat.add_sub_cancel_left, hr.neg_one_pow] at this
      rw [s2, s2, this]
      ring
    rw [h1]
    ring
  · simp

end Symmetry

/-! ### Sums over triples -/

theorem sum_triples {M : Type} [AddCommMonoid M] (N : ℕ) (g : ℕ × ℕ × ℕ → M) :
    ∑ a ∈ JetSystem.triples N, g a = ∑ p ∈ range (N + 1), ∑ j ∈ range (N + 1 - p),
      if j < N - p - j then g (p, j, N - p - j) else 0 := by
  rw [Finset.sum_sigma', ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun a => ⟨a.1, a.2.1⟩) (fun q => (q.1, q.2, N - q.1 - q.2)) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [JetSystem.triples, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
    omega
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hq
    simp only [JetSystem.triples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · rintro ⟨p, j, k⟩ ha
    simp only [JetSystem.triples, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha
    simp only [Prod.mk.injEq, true_and]
    omega
  · rintro ⟨p, j⟩ _
    rfl
  · rintro ⟨p, j, k⟩ ha
    simp only [JetSystem.triples, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha
    have : N - p - j = k := by omega
    simp only [this]

theorem sum_half {M : Type} [AddCommMonoid M] (N : ℕ) (G : ℕ → M)
    (hG : ∀ j ≤ N, G (N - j) = G j) (h0 : ∀ j, 2 * j = N → G j = 0) :
    ∑ j ∈ range (N + 1), G j =
      ∑ j ∈ range (N + 1), (if j < N - j then G j else 0) +
        ∑ j ∈ range (N + 1), if j < N - j then G j else 0 := by
  have h1 : ∑ j ∈ range (N + 1), (if j < N - j then G j else 0) =
      ∑ j ∈ range (N + 1), if N - j < j then G j else 0 := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ N := by have := Finset.mem_range.1 hj; omega
    rw [show N + 1 - 1 - j = N - j by omega, Nat.sub_sub_self hj', hG j hj']
  conv_rhs => rw [h1]
  rw [← h1]
  conv_rhs => enter [2]; rw [h1]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ N := by have := Finset.mem_range.1 hj; omega
  rcases lt_trichotomy j (N - j) with h | h | h
  · rw [if_pos h, if_neg (by omega), add_zero]
  · rw [if_neg (by omega), if_neg (by omega), add_zero, h0 j (by omega)]
  · rw [if_neg (by omega), if_pos h, zero_add]

/-! ### Four-body kernels -/

/-- The four-body vector with total level `N`, relative level `D` and electron pair level `r`,
evaluated at a pair point and two electron points. -/
def ker4 (T : JetSystem) (N D r : ℕ) (y : T.X × (T.X × T.X)) (w : T.X) : ℂ :=
  ∑ p ∈ range (N + 1), ∑ j ∈ range (N + 1 - p), (s4 D r p j (N - p - j) : ℂ) *
    (⟪T.v 0 y.1, T.v p w⟫_ℂ * ⟪T.u 0 y.2.1, T.u j w⟫_ℂ * ⟪T.u 0 y.2.2, T.u (N - p - j) w⟫_ℂ)

/-- Average of a product of two four-body vectors over the centre. -/
def gram4 (T : JetSystem) (N D D' r r' : ℕ) (y y' : T.X × (T.X × T.X)) : ℂ :=
  ∫ w, ker4 T N D r y w * conj (ker4 T N D' r' y' w) ∂T.μ

namespace JetSystem

variable (T : JetSystem)

/-- The coherent annihilator of two electrons. -/
def pairField (z : T.X × T.X) : T.F →L[ℂ] T.F := T.c 0 z.2 * T.c 0 z.1

theorem bm_cc : BM T.pairField :=
  ((T.bm_c 0).comp measurable_snd).op_mul ((T.bm_c 0).comp measurable_fst)

/-- The coherent field of a pair and two electrons. -/
def field4 (ψ : T.F) (y : T.X × (T.X × T.X)) : T.F := T.pairField y.2 (T.b 0 y.1 ψ)

theorem bm_field4 (ψ : T.F) : BM (T.field4 ψ) :=
  (T.bm_cc.comp measurable_snd).apply ((T.bm_bψ 0 ψ).comp measurable_fst)

theorem cc_expand (j k : ℕ) (w : T.X) (φ : T.F) : (T.c k w * T.c j w) φ =
    ∫ z, conj (⟪T.u 0 z.1, T.u j w⟫_ℂ * ⟪T.u 0 z.2, T.u k w⟫_ℂ) • T.pairField z φ ∂(T.μ.prod T.μ) := by
  have hk : ∀ j, BM fun s => ⟪T.u 0 s, T.u j w⟫_ℂ := fun j => (T.bm_u 0).inner (BM.const _)
  rw [mul_apply_eq_comp, T.c_expand j w φ, comp_expand (T.bm_c 0) ((T.bm_c 0).apply (BM.const φ))
    (hk k) (hk j) (T.c_expand k w)]
  rfl

theorem ccb_expand (p j k : ℕ) (w : T.X) (ψ : T.F) : (T.c k w * T.c j w * T.b p w) ψ =
    ∫ y, conj (2 * (⟪T.v 0 y.1, T.v p w⟫_ℂ * ⟪T.u 0 y.2.1, T.u j w⟫_ℂ *
      ⟪T.u 0 y.2.2, T.u k w⟫_ℂ)) • T.field4 ψ y ∂(T.μ.prod (T.μ.prod T.μ)) := by
  have hk : BM fun z : T.X × T.X => ⟪T.u 0 z.1, T.u j w⟫_ℂ * ⟪T.u 0 z.2, T.u k w⟫_ℂ :=
    (((T.bm_u 0).inner (BM.const _)).comp measurable_fst).mul
      (((T.bm_u 0).inner (BM.const _)).comp measurable_snd)
  have hl : BM fun x => 2 * ⟪T.v 0 x, T.v p w⟫_ℂ := (BM.const 2).mul ((T.bm_v 0).inner (BM.const _))
  rw [mul_apply_eq_comp, T.b_expand p w ψ, comp_expand T.bm_cc (T.bm_bψ 0 ψ) hk hl
    (T.cc_expand j k w)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [field4, mul_assoc]

theorem bm_term4 (p j k : ℕ) : BM fun q : T.X × (T.X × (T.X × T.X)) =>
    ⟪T.v 0 q.2.1, T.v p q.1⟫_ℂ * ⟪T.u 0 q.2.2.1, T.u j q.1⟫_ℂ * ⟪T.u 0 q.2.2.2, T.u k q.1⟫_ℂ :=
  (((T.bm_kV 0 p).comp (g := fun q : T.X × (T.X × (T.X × T.X)) => (q.2.1, q.1)) (by fun_prop)).mul
    ((T.bm_kU 0 j).comp (g := fun q : T.X × (T.X × (T.X × T.X)) => (q.2.2.1, q.1))
      (by fun_prop))).mul
    ((T.bm_kU 0 k).comp (g := fun q : T.X × (T.X × (T.X × T.X)) => (q.2.2.2, q.1)) (by fun_prop))

theorem bm_ker4 (N D r : ℕ) : BM fun q : T.X × (T.X × (T.X × T.X)) => ker4 T N D r q.2 q.1 :=
  BM.sum _ fun p _ => BM.sum _ fun j _ => (BM.const _).mul (T.bm_term4 p j (N - p - j))

theorem c_mul_c_swap (j k : ℕ) (w : T.X) : T.c j w * T.c k w = -(T.c k w * T.c j w) :=
  eq_neg_of_add_eq_zero_left (T.car.anti _ _)

theorem c_mul_c_self (j : ℕ) (w : T.X) : T.c j w * T.c j w = 0 := by
  have h := T.car.anti (T.u j w) (T.u j w)
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

theorem Om_double {N D r : ℕ} (hr : Odd r) (w : T.X) :
    ∑ p ∈ range (N + 1), ∑ j ∈ range (N + 1 - p), (s4 D r p j (N - p - j) : ℂ) •
      (T.c (N - p - j) w * T.c j w * T.b p w) = (2 : ℂ) • T.Om N D r w := by
  rw [Om, sum_triples N fun a => (s4 D r a.1 a.2.1 a.2.2 : ℂ) •
    (T.c a.2.2 w * T.c a.2.1 w * T.b a.1 w), two_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p ≤ N := by have := Finset.mem_range.1 hp; omega
  have e : N + 1 - p = N - p + 1 := by omega
  simp only [e]
  refine sum_half (N - p) (fun j => (s4 D r p j (N - p - j) : ℂ) •
    (T.c (N - p - j) w * T.c j w * T.b p w)) (fun j hj => ?_) fun j hj => ?_
  · rw [Nat.sub_sub_self hj, s4_antisymm hr, T.c_mul_c_swap j (N - p - j)]
    simp
  · rw [show N - p - j = j by omega, T.c_mul_c_self, zero_mul, smul_zero]

theorem Om_expand {N D r : ℕ} (hr : Odd r) (w : T.X) (ψ : T.F) : T.Om N D r w ψ =
    ∫ y, conj (ker4 T N D r y w) • T.field4 ψ y ∂(T.μ.prod (T.μ.prod T.μ)) := by
  have hb : ∀ p j k, BM fun y : T.X × (T.X × T.X) =>
      conj (2 * (⟪T.v 0 y.1, T.v p w⟫_ℂ * ⟪T.u 0 y.2.1, T.u j w⟫_ℂ *
        ⟪T.u 0 y.2.2, T.u k w⟫_ℂ)) • T.field4 ψ y := fun p j k =>
    ((BM.const 2).mul ((T.bm_term4 p j k).comp (g := fun y : T.X × (T.X × T.X) => (w, y))
      measurable_prodMk_left)).conj.smul (T.bm_field4 ψ)
  have h2 : T.Om N D r w = (1 / 2 : ℂ) • ∑ p ∈ range (N + 1), ∑ j ∈ range (N + 1 - p),
      (s4 D r p j (N - p - j) : ℂ) • (T.c (N - p - j) w * T.c j w * T.b p w) := by
    rw [Om_double T hr, smul_smul]
    norm_num
  have hi : ∀ p j, Integrable (fun y : T.X × (T.X × T.X) => (s4 D r p j (N - p - j) : ℂ) •
      conj (2 * (⟪T.v 0 y.1, T.v p w⟫_ℂ * ⟪T.u 0 y.2.1, T.u j w⟫_ℂ *
        ⟪T.u 0 y.2.2, T.u (N - p - j) w⟫_ℂ)) • T.field4 ψ y) (T.μ.prod (T.μ.prod T.μ)) :=
    fun p j => ((hb p j _).integrable _).smul _
  rw [h2]
  simp only [_root_.smul_apply, _root_.sum_apply]
  simp_rw [ccb_expand, ← integral_smul]
  have hs : ∀ p ∈ range (N + 1), ∑ j ∈ range (N + 1 - p), ∫ y : T.X × (T.X × T.X),
      (s4 D r p j (N - p - j) : ℂ) • conj (2 * (⟪T.v 0 y.1, T.v p w⟫_ℂ *
        ⟪T.u 0 y.2.1, T.u j w⟫_ℂ * ⟪T.u 0 y.2.2, T.u (N - p - j) w⟫_ℂ)) • T.field4 ψ y
        ∂(T.μ.prod (T.μ.prod T.μ)) = ∫ y : T.X × (T.X × T.X), ∑ j ∈ range (N + 1 - p),
      (s4 D r p j (N - p - j) : ℂ) • conj (2 * (⟪T.v 0 y.1, T.v p w⟫_ℂ *
        ⟪T.u 0 y.2.1, T.u j w⟫_ℂ * ⟪T.u 0 y.2.2, T.u (N - p - j) w⟫_ℂ)) • T.field4 ψ y
        ∂(T.μ.prod (T.μ.prod T.μ)) := fun p _ =>
    (integral_finset_sum _ fun j _ => hi p j).symm
  rw [Finset.sum_congr rfl hs, ← integral_finset_sum _ fun p _ =>
    integrable_finset_sum _ fun j _ => hi p j, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ker4, map_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [map_mul, Complex.conj_ofReal, map_ofNat]
  ring

theorem bm_gram4 (N D D' r r' : ℕ) :
    BM fun P : (T.X × (T.X × T.X)) × (T.X × (T.X × T.X)) => gram4 T N D D' r r' P.1 P.2 :=
  BM.integral (f := fun q : ((T.X × (T.X × T.X)) × (T.X × (T.X × T.X))) × T.X =>
    ker4 T N D r q.1.1 q.2 * conj (ker4 T N D' r' q.1.2 q.2))
    (((T.bm_ker4 N D r).comp
      (g := fun q : ((T.X × (T.X × T.X)) × (T.X × (T.X × T.X))) × T.X => (q.2, q.1.1))
      (by fun_prop)).mul ((T.bm_ker4 N D' r').comp
      (g := fun q : ((T.X × (T.X × T.X)) × (T.X × (T.X × T.X))) × T.X => (q.2, q.1.2))
      (by fun_prop)).conj) T.μ

theorem Om_form {N D D' r r' : ℕ} (hr : Odd r) (hr' : Odd r') (ψ : T.F) :
    ∫ w, ⟪T.Om N D r w ψ, T.Om N D' r' w ψ⟫_ℂ ∂T.μ =
      Qform (T.μ.prod (T.μ.prod T.μ)) (gram4 T N D D' r r') (T.field4 ψ) := by
  simp only [T.Om_expand hr, T.Om_expand hr']
  exact gram_expand (μ := T.μ) (T.bm_ker4 N D r) (T.bm_ker4 N D' r') (T.bm_field4 ψ)

theorem bm_Om (N D r : ℕ) (ψ : T.F) : BM fun x => T.Om N D r x ψ := by
  have h1 : BM fun x => T.Om N D r x := BM.sum _ fun a _ =>
    (((T.bm_c a.2.2).op_mul (T.bm_c a.2.1)).op_mul (T.bm_b a.1)).op_smul _
  exact h1.apply (BM.const ψ)

end JetSystem

variable {S : ℕ → JetSystem} {hS : AsymptoticallyPlanar S}

/-- The common phase of the four-body kernels. -/
def phase4 (t : Fin 6 → ℂ × ℂ) : ℂ :=
  conj ((t 0).1 ^ 2 * (t 0).2 * (t 1).1 * (t 2).1) *
    ((t 3).1 ^ 2 * (t 3).2 * (t 4).1 * (t 5).1)

namespace IsKer

theorem ker4 (N D r : ℕ) : IsKer hS (fun n q => ker4 (S n) N D r (q 0, (q 1, q 2)) (q 3))
    (fun a : Fin 4 → ℂ => Phi4 N D r (a 0) (a 1) (a 2) (a 3))
    (fun t => conj ((t 0).1 ^ 2 * (t 0).2 * (t 1).1 * (t 2).1) *
      ((t 3).1 ^ 4 * (t 3).2 ^ (N + 1))) := by
  have hu : ∀ t : Fin 4 → ℂ × ℂ, UnitPhase t → ‖conj ((t 0).1 ^ 2 * (t 0).2 * (t 1).1 * (t 2).1) *
      ((t 3).1 ^ 4 * (t 3).2 ^ (N + 1))‖ = 1 := fun t ht => by
    simp [(ht 0).1, (ht 0).2, (ht 1).1, (ht 2).1, (ht 3).1, (ht 3).2]
  refine IsKer.sum (range (N + 1))
    (f := fun p n q => ∑ j ∈ range (N + 1 - p), (s4 D r p j (N - p - j) : ℂ) *
      (⟪(S n).v 0 (q 0), (S n).v p (q 3)⟫_ℂ * ⟪(S n).u 0 (q 1), (S n).u j (q 3)⟫_ℂ *
        ⟪(S n).u 0 (q 2), (S n).u (N - p - j) (q 3)⟫_ℂ))
    (G := fun p a => ∑ j ∈ range (N + 1 - p), (s4 D r p j (N - p - j) : ℂ) *
      (planarV p (a 0) (a 3) * planarU j (a 1) (a 3) * planarU (N - p - j) (a 2) (a 3)))
    hu fun p hp => ?_
  refine IsKer.sum (range (N + 1 - p))
    (f := fun j n q => (s4 D r p j (N - p - j) : ℂ) *
      (⟪(S n).v 0 (q 0), (S n).v p (q 3)⟫_ℂ * ⟪(S n).u 0 (q 1), (S n).u j (q 3)⟫_ℂ *
        ⟪(S n).u 0 (q 2), (S n).u (N - p - j) (q 3)⟫_ℂ))
    (G := fun j a => (s4 D r p j (N - p - j) : ℂ) *
      (planarV p (a 0) (a 3) * planarU j (a 1) (a 3) * planarU (N - p - j) (a 2) (a 3)))
    hu fun j hj => ?_
  have h := (((V (hS := hS) p).mul (U j) (![0, 2] : Fin 2 → Fin 3) ![1, 2] (by decide)
    (by decide)).mul (U (N - p - j)) (![0, 1, 3] : Fin 3 → Fin 4) ![2, 3] (by decide)
    (by decide)).const_mul (s4 D r p j (N - p - j) : ℂ)
  refine h.congr (fun _ _ => rfl) (fun _ => rfl) fun t ht => ?_
  change _ = conj ((t 0).1 ^ 2 * (t 0).2) * (t 3).1 ^ 2 * (t 3).2 ^ (p + 1) *
    (conj (t 1).1 * (t 3).1 * (t 3).2 ^ j) * (conj (t 2).1 * (t 3).1 * (t 3).2 ^ (N - p - j))
  have e : (t 3).2 ^ (p + 1) * (t 3).2 ^ j * (t 3).2 ^ (N - p - j) = (t 3).2 ^ (N + 1) := by
    rw [← pow_add, ← pow_add]
    congr 1
    have h1 := Finset.mem_range.1 hp
    have h2 := Finset.mem_range.1 hj
    omega
  simp only [map_mul, map_pow]
  linear_combination (-(conj (t 0).1 ^ 2 * conj (t 0).2 * conj (t 1).1 * conj (t 2).1 *
    (t 3).1 ^ 4)) * e

theorem gram4 (N D D' r r' : ℕ) : IsKer hS
    (fun n q => gram4 (S n) N D D' r r' (q 0, (q 1, q 2)) (q 3, (q 4, q 5)))
    (fun a : Fin 6 → ℂ => ∫ w, Phi4 N D r (a 0) (a 1) (a 2) w *
      conj (Phi4 N D' r' (a 3) (a 4) (a 5) w) ∂planeMeasure) phase4 := by
  have h := ((ker4 (hS := hS) N D r).mul (ker4 N D' r').cconj (![1, 2, 3, 0] : Fin 4 → Fin 7)
    ![4, 5, 6, 0] (by decide) (by decide)).int (Θ' := phase4) (by
      intro w t hw1 hw2 ht
      change conj ((t 0).1 ^ 2 * (t 0).2 * (t 1).1 * (t 2).1) * (w.1 ^ 4 * w.2 ^ (N + 1)) *
        conj (conj ((t 3).1 ^ 2 * (t 3).2 * (t 4).1 * (t 5).1) * (w.1 ^ 4 * w.2 ^ (N + 1))) = _
      simp only [phase4, map_mul, map_pow, Complex.conj_conj]
      linear_combination (conj (t 0).1 ^ 2 * conj (t 0).2 * conj (t 1).1 * conj (t 2).1 *
        ((t 3).1 ^ 2 * (t 3).2 * (t 4).1 * (t 5).1) * w.2 ^ (N + 1) * conj w.2 ^ (N + 1)) *
          pow_mul_conj_one hw1 4 +
        (conj (t 0).1 ^ 2 * conj (t 0).2 * conj (t 1).1 * conj (t 2).1 *
        ((t 3).1 ^ 2 * (t 3).2 * (t 4).1 * (t 5).1)) * pow_mul_conj_one hw2 (N + 1))
  exact h.congr (fun _ _ => rfl) (fun _ => rfl) fun _ _ => rfl

end IsKer

theorem small_field4 {k : ∀ n, (S n).X × ((S n).X × (S n).X) → (S n).X × ((S n).X × (S n).X) → ℂ}
    {G : (Fin 6 → ℂ) → ℂ} {Θ : (Fin 6 → ℂ × ℂ) → ℂ}
    (h : IsKer hS (fun n q => k n (q 0, (q 1, q 2)) (q 3, (q 4, q 5))) G Θ) (hG : ∀ z, G z = 0)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ ψ : (S n).F,
      ‖Qform ((S n).μ.prod ((S n).μ.prod (S n).μ)) (k n) ((S n).field4 ψ)‖ ≤ ε * (S n).h ψ := by
  obtain ⟨M, hM0, hM⟩ := hS.c_bound 0
  have hC : ∀ n z, ‖(S n).pairField z‖ ≤ M * M := fun n z =>
    (norm_mul_le _ _).trans (mul_le_mul (hM n _) (hM n _) (norm_nonneg _) hM0)
  filter_upwards [small_form6 (C := fun n => (S n).pairField) h hG (fun n => (S n).bm_cc)
    (mul_nonneg hM0 hM0) hC (show 0 < ε / ((M * M) ^ 2 + 1) by positivity)] with n hn ψ
  refine (hn ψ).trans ?_
  have hh := (S n).h_nonneg ψ
  gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  gcongr
  linarith

section Statements

variable (hS)

include hS

/-- Averaging over the centre, four-body case. -/
theorem average4 {T D D' r r' : ℕ} (hD : D ≤ T) (hD' : D' ≤ T) (hr : r ∈ odds D)
    (hr' : r' ∈ odds D') :
    SmallForm S fun n ψ => ∫ x, (⟪(S n).Om T D r x ψ, (S n).Om T D' r' x ψ⟫_ℂ).re ∂(S n).μ -
      if D = D' then ∫ x, (⟪(S n).Om D D r x ψ, (S n).Om D D r' x ψ⟫_ℂ).re ∂(S n).μ else 0 := by
  have ho : Odd r := (Finset.mem_filter.1 hr).2
  have ho' : Odd r' := (Finset.mem_filter.1 hr').2
  have hre : ∀ n N D D' ψ, ∫ x, (⟪(S n).Om N D r x ψ, (S n).Om N D' r' x ψ⟫_ℂ).re ∂(S n).μ =
      (Qform ((S n).μ.prod ((S n).μ.prod (S n).μ)) (gram4 (S n) N D D' r r')
        ((S n).field4 ψ)).re := fun n N D D' ψ => by
    rw [integral_re' ((((S n).bm_Om N D r ψ).inner ((S n).bm_Om N D' r' ψ)).integrable _),
      JetSystem.Om_form _ ho ho']
  have hav := fun (a b c a' b' c' : ℂ) => planar_average4 hD hD' hr hr' a b c a' b' c'
  by_cases hDD : D = D'
  · subst hDD
    have hk : IsKer hS (fun n q => gram4 (S n) T D D r r' (q 0, (q 1, q 2)) (q 3, (q 4, q 5)) -
        gram4 (S n) D D D r r' (q 0, (q 1, q 2)) (q 3, (q 4, q 5))) _ _ :=
      (IsKer.gram4 T D D r r').sub (IsKer.gram4 D D D r r')
    refine smallForm_of (q := fun n ψ => Qform ((S n).μ.prod ((S n).μ.prod (S n).μ))
      (fun y y' => gram4 (S n) T D D r r' y y' - gram4 (S n) D D D r r' y y') ((S n).field4 ψ))
      (fun n ψ => ?_) fun ε hε => small_field4 (k := fun n y y' =>
        gram4 (S n) T D D r r' y y' - gram4 (S n) D D D r r' y y') hk (fun a => ?_) ε hε
    · rw [if_pos rfl, hre, hre, Qform_sub ((S n).bm_gram4 T D D r r') ((S n).bm_gram4 D D D r r')
        ((S n).bm_field4 ψ), Complex.sub_re]
    · have := hav (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
      rw [if_pos rfl] at this
      rw [integral_planeMeasure, integral_planeMeasure, this, sub_self]
  · refine smallForm_of (q := fun n ψ => Qform ((S n).μ.prod ((S n).μ.prod (S n).μ))
      (gram4 (S n) T D D' r r') ((S n).field4 ψ))
      (fun n ψ => ?_) fun ε hε => small_field4 (k := fun n => gram4 (S n) T D D' r r')
        (IsKer.gram4 (hS := hS) T D D' r r') (fun a => ?_) ε hε
    · rw [if_neg hDD, sub_zero, hre]
    · have := hav (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
      rw [if_neg hDD] at this
      rw [integral_planeMeasure, this]

end Statements

end

section

open scoped ComplexConjugate InnerProductSpace ENNReal
open MeasureTheory Complex Finset Filter Topology Matrix

/-! ### Electron pair level one -/

section Level

open Polynomial

theorem coeff_level_one {q j k : ℕ} (h : j + k = q + 1) :
    ((X - 1) * (X + 1) ^ q : ℝ[X]).coeff j * ((j.factorial : ℝ) * k.factorial) =
      q.factorial * ((j : ℝ) - k) := by
  rw [sub_mul, one_mul, coeff_sub]
  rcases j with _ | i
  · obtain rfl : k = q + 1 := by omega
    simp only [coeff_X_mul_zero, coeff_X_add_one_pow, Nat.choose_zero_right, Nat.factorial_zero,
      Nat.factorial_succ]
    push_cast
    ring
  · have hi : i ≤ q := by omega
    obtain rfl : k = q - i := by omega
    rw [coeff_X_mul, coeff_X_add_one_pow, coeff_X_add_one_pow]
    have h1 : (q.choose i : ℝ) * i.factorial * (q - i).factorial = q.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
    have h2 : (q.choose (i + 1) : ℝ) * (i + 1).factorial * (q - i).factorial =
        q.factorial * ((q - i : ℕ) : ℝ) := by
      rcases hi.lt_or_eq with h' | rfl
      · have h3 : (q.choose (i + 1) : ℝ) * (i + 1).factorial * (q - (i + 1)).factorial =
            q.factorial := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show i + 1 ≤ q by omega)
        have h4 : ((q - i).factorial : ℝ) = ((q - i : ℕ) : ℝ) * (q - (i + 1)).factorial := by
          have : q - i = (q - (i + 1)) + 1 := by omega
          rw [this, Nat.factorial_succ]
          push_cast
          ring
        rw [h4]
        linear_combination (((q - i : ℕ) : ℝ)) * h3
      · simp
    have h5 : ((i + 1).factorial : ℝ) = (i + 1) * i.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    push_cast
    rw [h5] at h2 ⊢
    linear_combination (i + 1 : ℝ) * h1 - h2

theorem sqrt_two_pow (q : ℕ) : √((2 : ℝ) ^ q) = √2 ^ q := by
  have : (2 : ℝ) ^ q = (√2 ^ q) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt zero_le_two]
  rw [this, Real.sqrt_sq (by positivity)]

theorem s2_one {q j k : ℕ} (h : j + k = q + 1) : √2 * s2 1 (q + 1) j = -pairCoeff q j k := by
  have hk : q + 1 - j = k := by omega
  have e : ((Polynomial.C (1 / √2) * X - Polynomial.C (1 / √2)) ^ 1 *
      (Polynomial.C (1 / √2) * X + Polynomial.C (1 / √2)) ^ q : ℝ[X]) =
      Polynomial.C ((1 / √2) ^ (q + 1)) * ((X - 1) * (X + 1) ^ q) := by
    rw [show (Polynomial.C (1 / √2) * X - Polynomial.C (1 / √2) : ℝ[X]) =
        Polynomial.C (1 / √2) * (X - 1) by ring,
      show (Polynomial.C (1 / √2) * X + Polynomial.C (1 / √2) : ℝ[X]) =
        Polynomial.C (1 / √2) * (X + 1) by ring, mul_pow, mul_pow, Polynomial.C_pow]
    ring
  have hA : (0 : ℝ) < (j.factorial : ℝ) * k.factorial := by positivity
  have hQ : (0 : ℝ) < (q.factorial : ℝ) := by positivity
  have hc := coeff_level_one h
  rw [s2, coup, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel, hk, e, coeff_C_mul, pairCoeff]
  set c := ((X - 1) * (X + 1) ^ q : ℝ[X]).coeff j
  have hc' : c = q.factorial * ((j : ℝ) - k) / ((j.factorial : ℝ) * k.factorial) := by
    rw [eq_div_iff hA.ne']; exact hc
  rw [hc', Nat.factorial_one, Nat.cast_one, one_mul, mul_assoc ((2 : ℝ) ^ q),
    Real.sqrt_div hA.le, Real.sqrt_div hQ.le, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ q),
    sqrt_two_pow]
  set a := √((j.factorial : ℝ) * k.factorial) with ha
  set b := √(q.factorial : ℝ) with hb
  have ha0 : a ≠ 0 := (Real.sqrt_pos.2 hA).ne'
  have hb0 : b ≠ 0 := (Real.sqrt_pos.2 hQ).ne'
  have hs0 : √(2 : ℝ) ≠ 0 := by positivity
  have ha2 : (j.factorial : ℝ) * k.factorial = a ^ 2 := (Real.sq_sqrt hA.le).symm
  have hb2 : (q.factorial : ℝ) = b ^ 2 := (Real.sq_sqrt hQ.le).symm
  rw [ha2, hb2, div_pow, one_pow]
  field_simp
  ring

theorem s2_top {N p : ℕ} (hp : p ≤ N) : s2 N N p =
    √((p.factorial : ℝ) * (N - p).factorial / N.factorial) *
      ((1 / √2) ^ N * ((-1) ^ (N - p) * N.choose p)) := by
  have e : ((Polynomial.C (1 / √2) * X - Polynomial.C (1 / √2)) ^ N : ℝ[X]) =
      Polynomial.C ((1 / √2) ^ N) * (X + Polynomial.C (-1)) ^ N := by
    rw [show (Polynomial.C (1 / √2) * X - Polynomial.C (1 / √2) : ℝ[X]) =
        Polynomial.C (1 / √2) * (X + Polynomial.C (-1)) by
          rw [Polynomial.C_neg, Polynomial.C_1]; ring,
      mul_pow, Polynomial.C_pow]
  rw [s2, coup, if_pos ⟨le_rfl, hp⟩, Nat.sub_self, pow_zero, mul_one, e, coeff_C_mul,
    coeff_X_add_C_pow, Nat.factorial_zero, Nat.cast_one, mul_one]

end Level

/-! ### Planar pairs of pairs -/

/-- Two pairs with total level `N` and relative level `N`, centred at `w`. -/
def PhiZ (N : ℕ) (a b w : ℂ) : ℂ :=
  ∑ p ∈ range (N + 1), (s2 N N p : ℂ) * (planarV p a w * planarV (N - p) b w)

theorem PhiZ_eq (N : ℕ) (a b w : ℂ) :
    PhiZ N a b w = planarU N (a - b) 0 * planarU 0 (a + b) (2 * w) := by
  have hexp : exp (2 * (a * conj w) - ((‖a‖ : ℂ) ^ 2 + (‖w‖ : ℂ) ^ 2)) *
      exp (2 * (b * conj w) - ((‖b‖ : ℂ) ^ 2 + (‖w‖ : ℂ) ^ 2)) =
      exp ((a - b) * conj 0 - ((‖a - b‖ : ℂ) ^ 2 + (‖(0 : ℂ)‖ : ℂ) ^ 2) / 2) *
        exp ((a + b) * conj (2 * w) - ((‖a + b‖ : ℂ) ^ 2 + (‖2 * w‖ : ℂ) ^ 2) / 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [← Complex.mul_conj', map_add, map_sub, map_mul, map_zero, map_ofNat]
    ring
  have hterm : ∀ p ∈ range (N + 1), (s2 N N p : ℂ) * (planarV p a w * planarV (N - p) b w) =
      exp (2 * (a * conj w) - ((‖a‖ : ℂ) ^ 2 + (‖w‖ : ℂ) ^ 2)) *
        exp (2 * (b * conj w) - ((‖b‖ : ℂ) ^ 2 + (‖w‖ : ℂ) ^ 2)) / √(N.factorial : ℝ) *
        ((a - w) ^ p * (-(b - w)) ^ (N - p) * N.choose p) := by
    intro p hp
    have hp' : p ≤ N := by have := Finset.mem_range.1 hp; omega
    have h1 : (0 : ℝ) < (p.factorial : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((N - p).factorial : ℝ) := by positivity
    have h3 : (0 : ℝ) < (N.factorial : ℝ) := by positivity
    have c1 : ((√(p.factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 h1).ne'
    have c2 : ((√((N - p).factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 h2).ne'
    have c3 : ((√(N.factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 h3).ne'
    have c4 : ((√(2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (zero_lt_two' ℝ)).ne'
    have e2 : ((√(2 : ℝ) : ℝ) : ℂ) ^ N = (√(2 : ℝ) : ℂ) ^ p * (√(2 : ℝ) : ℂ) ^ (N - p) := by
      rw [← pow_add, Nat.add_sub_cancel' hp']
    rw [s2_top hp', Real.sqrt_div (by positivity), Real.sqrt_mul h1.le, planarV, planarV,
      neg_pow (b - w), mul_pow, mul_pow]
    push_cast
    rw [div_pow, one_pow, e2]
    field_simp
  rw [PhiZ, Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow, hexp, planarU, planarU]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one,
    div_one, mul_one, sub_zero]
  rw [show a - w + -(b - w) = a - b by ring]
  ring

/-! ### Changes of variables in the plane -/

section Change

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_plane_smul (f : ℂ → E) :
    ∫ w, f w ∂planeMeasure = (1 / Real.pi) • ∫ w, f w := by
  rw [planeMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

theorem integrable_plane_iff (f : ℂ → E) : Integrable f planeMeasure ↔ Integrable f := by
  rw [planeMeasure]
  exact integrable_smul_measure (by simpa using Real.pi_pos) ENNReal.ofReal_ne_top

theorem plane_sub_left (f : ℂ → E) (x : ℂ) :
    ∫ y, f (x - y) ∂planeMeasure = ∫ y, f y ∂planeMeasure := by
  rw [integral_plane_smul, integral_plane_smul, integral_sub_left_eq_self]

theorem plane_scale (f : ℂ → E) (s : ℂ) :
    ∫ y, f (2 * y - s) ∂planeMeasure = (1 / 4 : ℝ) • ∫ y, f y ∂planeMeasure := by
  rw [integral_plane_smul, integral_plane_smul]
  have h := Measure.integral_comp_smul (volume : Measure ℂ) (fun y => f (y - s)) 2
  rw [Complex.finrank_real_complex, integral_sub_right_eq_self] at h
  have e : ∀ y : ℂ, (2 : ℝ) • y = 2 * y := fun y => by
    rw [← Complex.coe_smul, smul_eq_mul]; simp
  simp only [e] at h
  rw [h, smul_comm]
  congr 2
  norm_num

theorem integrable_plane_scale {f : ℂ → E} (hf : Integrable f planeMeasure) (s : ℂ) :
    Integrable (fun y => f (2 * y - s)) planeMeasure := by
  rw [integrable_plane_iff] at hf ⊢
  have h := (hf.comp_sub_right s).comp_smul (two_ne_zero (α := ℝ))
  have e : ∀ y : ℂ, (2 : ℝ) • y = 2 * y := fun y => by
    rw [← Complex.coe_smul, smul_eq_mul]; simp
  simpa only [e] using h

end Change

/-- Separation of the relative coordinate and the centre. -/
theorem integral_rel_centre {g h : ℂ → ℂ} (hg : Measurable g) (hh : Measurable h)
    (hgi : Integrable g planeMeasure) (hhi : Integrable h planeMeasure) :
    ∫ y, ∫ x, g (y - x) * h (y + x) ∂planeMeasure ∂planeMeasure =
      1 / 4 * ((∫ s, g s ∂planeMeasure) * ∫ c, h c ∂planeMeasure) := by
  have h1 : ∀ y, ∫ x, g (y - x) * h (y + x) ∂planeMeasure =
      ∫ s, g s * h (2 * y - s) ∂planeMeasure := fun y => by
    rw [← plane_sub_left (fun s => g s * h (2 * y - s)) y]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    congr 2
    ring
  simp_rw [h1]
  have hm : Measurable fun p : ℂ × ℂ => g p.2 * h (2 * p.1 - p.2) :=
    (hg.comp measurable_snd).mul (hh.comp (by fun_prop))
  have hint : Integrable (Function.uncurry fun y s => g s * h (2 * y - s))
      (planeMeasure.prod planeMeasure) := by
    change Integrable (fun p : ℂ × ℂ => g p.2 * h (2 * p.1 - p.2)) _
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun s => (integrable_plane_scale hhi s).const_mul (g s), ?_⟩
    have e : (fun s => ∫ y, ‖g s * h (2 * y - s)‖ ∂planeMeasure) =
        fun s => ‖g s‖ * ((1 / 4 : ℝ) • ∫ c, ‖h c‖ ∂planeMeasure) := by
      funext s
      simp only [norm_mul]
      rw [integral_const_mul, plane_scale (fun c => ‖h c‖) s]
    simp only
    rw [e]
    exact hgi.norm.mul_const _
  rw [integral_integral_swap hint]
  have e : ∀ s, ∫ y, g s * h (2 * y - s) ∂planeMeasure =
      g s * (1 / 4 * ∫ c, h c ∂planeMeasure) := fun s => by
    rw [integral_const_mul, plane_scale h s, ← Complex.coe_smul, smul_eq_mul]
    push_cast
    ring
  simp_rw [e]
  rw [integral_mul_const]
  ring

theorem planarU_zero_conj (a b : ℂ) : conj (planarU 0 a b) = planarU 0 b a := by
  simp only [planarU, pow_zero, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one,
    Complex.ofReal_one, div_one, mul_one]
  rw [← Complex.exp_conj]
  congr 1
  simp only [← Complex.mul_conj', map_sub, map_div₀, map_add, map_mul, Complex.conj_conj,
    map_ofNat]
  ring

theorem integrable_planar (j j' : ℕ) (a b : ℂ) :
    Integrable (fun s => conj (planarU j s a) * planarU j' s b) planeMeasure :=
  ((planarU_loc j).conj.mul plane_geo (planarU_loc j') (![0, 1] : Fin 2 → Fin 3) ![0, 2]
    (by decide) (by decide)).integrable plane_geo () ![a, b]

/-- The planar kernel of the first levels of two pairs. -/
def planarA (a b a' b' : ℂ) : ℂ :=
  (∑ N ∈ range 23, planarU N (a - b) 0 * conj (planarU N (a' - b') 0)) *
    planarU 0 (a + b) (a' + b')

theorem PhiZ_average (N : ℕ) (a b a' b' : ℂ) :
    ∫ w, PhiZ N a b w * conj (PhiZ N a' b' w) ∂planeMeasure =
      1 / 4 * (planarU N (a - b) 0 * conj (planarU N (a' - b') 0) *
        planarU 0 (a + b) (a' + b')) := by
  have h1 := plane_scale (fun w => planarU 0 (a + b) w * conj (planarU 0 (a' + b') w)) 0
  have h2 := planarU_average 0 0 (a + b) (a' + b')
  rw [if_pos rfl, ← integral_planeMeasure] at h2
  rw [h2, ← Complex.coe_smul, smul_eq_mul] at h1
  simp only [sub_zero] at h1
  have h3 : ∀ w, PhiZ N a b w * conj (PhiZ N a' b' w) =
      planarU N (a - b) 0 * conj (planarU N (a' - b') 0) *
        (planarU 0 (a + b) (2 * w) * conj (planarU 0 (a' + b') (2 * w))) := fun w => by
    rw [PhiZ_eq, PhiZ_eq, map_mul]
    ring
  simp_rw [h3]
  rw [integral_const_mul, h1]
  push_cast
  ring

/-- The planar kernel is idempotent. -/
theorem planarA_idem (a b a' b' : ℂ) :
    ∫ y, ∫ x, conj (planarA y x a b) * planarA y x a' b' ∂planeMeasure ∂planeMeasure =
      1 / 4 * planarA a b a' b' := by
  set g : ℂ → ℂ := fun s => ∑ N ∈ range 23, ∑ M ∈ range 23,
    planarU N (a - b) 0 * conj (planarU M (a' - b') 0) *
      (conj (planarU N s 0) * planarU M s 0) with hg
  set h : ℂ → ℂ := fun c => conj (planarU 0 c (a + b)) * planarU 0 c (a' + b') with hh
  have e : ∀ y x, conj (planarA y x a b) * planarA y x a' b' = g (y - x) * h (y + x) := by
    intro y x
    simp only [planarA, hg, hh, map_mul, map_sum, Complex.conj_conj]
    rw [show ∀ p q r s : ℂ, p * q * (r * s) = p * r * (q * s) from fun p q r s => by ring,
      Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun N _ => Finset.sum_congr rfl fun M _ => ?_
    ring
  have hUm : ∀ j c, Measurable fun s => planarU j s c := fun j c => by
    unfold planarU; fun_prop
  have hgm : Measurable g := Finset.measurable_sum _ fun N _ => Finset.measurable_sum _ fun M _ =>
    ((Complex.continuous_conj.measurable.comp (hUm N 0)).mul (hUm M 0)).const_mul _
  have hhm : Measurable h := (Complex.continuous_conj.measurable.comp (hUm 0 _)).mul (hUm 0 _)
  have hterm : ∀ N M, Integrable (fun s => planarU N (a - b) 0 * conj (planarU M (a' - b') 0) *
      (conj (planarU N s 0) * planarU M s 0)) planeMeasure := fun N M =>
    (integrable_planar N M 0 0).const_mul _
  have hgi : Integrable g planeMeasure :=
    integrable_finset_sum _ fun N _ => integrable_finset_sum _ fun M _ => hterm N M
  have hhi : Integrable h planeMeasure := integrable_planar 0 0 _ _
  have o : ∀ N M, ∫ s, conj (planarU N s 0) * planarU M s 0 ∂planeMeasure =
      if N = M then 1 else 0 := fun N M => by
    rw [integral_planeMeasure, ← planarK_diag N M 0]
    rfl
  have ig : ∫ s, g s ∂planeMeasure =
      ∑ N ∈ range 23, planarU N (a - b) 0 * conj (planarU N (a' - b') 0) := by
    rw [hg, integral_finset_sum _ fun N _ => integrable_finset_sum _ fun M _ => hterm N M]
    refine Finset.sum_congr rfl fun N hN => ?_
    rw [integral_finset_sum _ fun M _ => hterm N M]
    simp_rw [integral_const_mul, o]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos hN]
  have ih : ∫ c, h c ∂planeMeasure = planarU 0 (a + b) (a' + b') := by
    have h2 := planarU_average 0 0 (a + b) (a' + b')
    rw [if_pos rfl, ← integral_planeMeasure] at h2
    rw [← h2]
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    simp only [hh, planarU_zero_conj]
  simp_rw [e]
  rw [integral_rel_centre hgm hhm hgi hhi, ig, ih, planarA]

/-! ### Kernels of two pairs -/

/-- Two pairs with total level `N` and relative level `N`, evaluated at two pair points. -/
def kerZ (T : JetSystem) (N : ℕ) (y : T.X × T.X) (w : T.X) : ℂ :=
  ∑ p ∈ range (N + 1), (s2 N N p : ℂ) * (⟪T.v 0 y.1, T.v p w⟫_ℂ * ⟪T.v 0 y.2, T.v (N - p) w⟫_ℂ)

def gramZ (T : JetSystem) (N : ℕ) (y y' : T.X × T.X) : ℂ :=
  ∫ w, kerZ T N y w * conj (kerZ T N y' w) ∂T.μ

/-- The kernel of the approximate projection onto the first levels. -/
def sumZ (T : JetSystem) (y y' : T.X × T.X) : ℂ :=
  ∑ N ∈ range 23, 4 * gramZ T N y y'

/-- The kernel of its square. -/
def sqZ (T : JetSystem) (y y' : T.X × T.X) : ℂ :=
  ∫ y₀, conj (sumZ T y₀ y) * sumZ T y₀ y' ∂(T.μ.prod T.μ)

namespace JetSystem

variable (T : JetSystem)

/-- The coherent field of two pairs. -/
def fieldV (ψ : T.F) (y : T.X × T.X) : T.F := T.b 0 y.2 (T.b 0 y.1 ψ)

theorem bm_fieldV (ψ : T.F) : BM (T.fieldV ψ) :=
  ((T.bm_b 0).comp measurable_snd).apply ((T.bm_bψ 0 ψ).comp measurable_fst)

theorem bb_expand (p q : ℕ) (w : T.X) (ψ : T.F) : (T.b q w * T.b p w) ψ =
    ∫ y, conj (4 * (⟪T.v 0 y.1, T.v p w⟫_ℂ * ⟪T.v 0 y.2, T.v q w⟫_ℂ)) • T.fieldV ψ y
      ∂(T.μ.prod T.μ) := by
  have hl : ∀ p, BM fun x => 2 * ⟪T.v 0 x, T.v p w⟫_ℂ := fun p =>
    (BM.const 2).mul ((T.bm_v 0).inner (BM.const _))
  rw [mul_apply_eq_comp, T.b_expand p w ψ, comp_expand (T.bm_b 0) (T.bm_bψ 0 ψ) (hl q) (hl p)
    (T.b_expand q w)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [fieldV]
  congr 2
  ring

theorem bm_pairZ (p q : ℕ) : BM fun x : T.X × (T.X × T.X) =>
    ⟪T.v 0 x.2.1, T.v p x.1⟫_ℂ * ⟪T.v 0 x.2.2, T.v q x.1⟫_ℂ :=
  ((T.bm_kV 0 p).comp (g := fun q : T.X × (T.X × T.X) => (q.2.1, q.1)) (by fun_prop)).mul
    ((T.bm_kV 0 q).comp (g := fun q : T.X × (T.X × T.X) => (q.2.2, q.1)) (by fun_prop))

theorem bm_kerZ (N : ℕ) : BM fun q : T.X × (T.X × T.X) => kerZ T N q.2 q.1 :=
  BM.sum _ fun p _ => (BM.const _).mul (T.bm_pairZ p (N - p))

theorem bm_gramZ (N : ℕ) : BM fun P : (T.X × T.X) × (T.X × T.X) => gramZ T N P.1 P.2 :=
  BM.integral (f := fun q : ((T.X × T.X) × (T.X × T.X)) × T.X =>
    kerZ T N q.1.1 q.2 * conj (kerZ T N q.1.2 q.2))
    (((T.bm_kerZ N).comp (g := fun q : ((T.X × T.X) × (T.X × T.X)) × T.X => (q.2, q.1.1))
      (by fun_prop)).mul ((T.bm_kerZ N).comp
      (g := fun q : ((T.X × T.X) × (T.X × T.X)) × T.X => (q.2, q.1.2)) (by fun_prop)).conj) T.μ

theorem bm_sumZ : BM fun P : (T.X × T.X) × (T.X × T.X) => sumZ T P.1 P.2 :=
  BM.sum _ fun N _ => (BM.const 4).mul (T.bm_gramZ N)

theorem bm_sqZ : BM fun P : (T.X × T.X) × (T.X × T.X) => sqZ T P.1 P.2 :=
  BM.integral (f := fun q : ((T.X × T.X) × (T.X × T.X)) × (T.X × T.X) =>
    conj (sumZ T q.2 q.1.1) * sumZ T q.2 q.1.2)
    ((T.bm_sumZ.comp (g := fun q : ((T.X × T.X) × (T.X × T.X)) × (T.X × T.X) => (q.2, q.1.1))
      (by fun_prop)).conj.mul (T.bm_sumZ.comp
      (g := fun q : ((T.X × T.X) × (T.X × T.X)) × (T.X × T.X) => (q.2, q.1.2)) (by fun_prop)))
    (T.μ.prod T.μ)

/-- For electron pair level one the four-body vectors are products of two pairs. -/
theorem Om_one (N : ℕ) (w : T.X) : T.Om (N + 1) (N + 1) 1 w =
    -∑ p ∈ range (N + 1), (s2 N N p : ℂ) • (T.b (N - p) w * T.b p w) := by
  rw [Om, sum_triples (N + 1) fun a => (s4 (N + 1) 1 a.1 a.2.1 a.2.2 : ℂ) •
    (T.c a.2.2 w * T.c a.2.1 w * T.b a.1 w), Finset.sum_range_succ, ← Finset.sum_neg_distrib]
  have hlast : ∑ j ∈ range (N + 1 + 1 - (N + 1)), (if j < N + 1 - (N + 1) - j then
      (s4 (N + 1) 1 (N + 1) j (N + 1 - (N + 1) - j) : ℂ) •
        (T.c (N + 1 - (N + 1) - j) w * T.c j w * T.b (N + 1) w) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => if_neg (by omega)
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p ≤ N := by have := Finset.mem_range.1 hp; omega
  have hB : T.b (N - p) w = ∑ i ∈ range (N - p + 2), if i < N - p + 1 - i then
      ((pairCoeff (N - p) i (N - p + 1 - i) : ℝ) : ℂ) • (T.c (N - p + 1 - i) w * T.c i w)
        else 0 := T.B_jet (N - p) w
  rw [hB, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_neg_distrib,
    show N + 1 + 1 - p = N - p + 2 by omega]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [show N + 1 - p - j = N - p + 1 - j by omega]
  split_ifs with hlt
  · have hs : s4 (N + 1) 1 p j (N - p + 1 - j) =
        -pairCoeff (N - p) j (N - p + 1 - j) * s2 N N p := by
      rw [s4, if_pos ⟨by omega, by omega, by omega⟩, show j + (N - p + 1 - j) = N - p + 1 by omega,
        s2_one (show j + (N - p + 1 - j) = N - p + 1 by omega), Nat.add_sub_cancel,
        show p + j + (N - p + 1 - j) - 1 = N by omega]
    rw [hs, smul_mul_assoc, smul_smul, ← neg_smul]
    congr 1
    push_cast
    ring
  · simp

theorem Om_one_expand (N : ℕ) (w : T.X) (ψ : T.F) : T.Om (N + 1) (N + 1) 1 w ψ =
    -∫ y, conj (4 * kerZ T N y w) • T.fieldV ψ y ∂(T.μ.prod T.μ) := by
  have hb : ∀ p, BM fun y : T.X × T.X =>
      conj (4 * (⟪T.v 0 y.1, T.v p w⟫_ℂ * ⟪T.v 0 y.2, T.v (N - p) w⟫_ℂ)) • T.fieldV ψ y := fun p =>
    ((BM.const 4).mul ((T.bm_pairZ p (N - p)).comp (g := fun y : T.X × T.X => (w, y))
      measurable_prodMk_left)).conj.smul (T.bm_fieldV ψ)
  have hi : ∀ p ∈ range (N + 1), Integrable (fun y : T.X × T.X => (s2 N N p : ℂ) •
      conj (4 * (⟪T.v 0 y.1, T.v p w⟫_ℂ * ⟪T.v 0 y.2, T.v (N - p) w⟫_ℂ)) • T.fieldV ψ y)
      (T.μ.prod T.μ) := fun p _ => ((hb p).integrable _).smul _
  rw [Om_one]
  simp only [_root_.neg_apply, _root_.sum_apply, _root_.smul_apply]
  simp_rw [bb_expand, ← integral_smul]
  rw [← integral_finset_sum _ hi]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [kerZ, Finset.mul_sum, map_sum, Finset.sum_smul, smul_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  simp only [map_mul, Complex.conj_ofReal]
  ring

theorem levels_form (ψ : T.F) :
    ((∑ D ∈ Icc 1 23, 4 * ∫ x, ‖T.Om D D 1 x ψ‖ ^ 2 ∂T.μ : ℝ) : ℂ) =
      Qform (T.μ.prod T.μ) (fun y y' => 16 * sumZ T y y') (T.fieldV ψ) := by
  have hA : ∀ N, BM fun q : T.X × (T.X × T.X) => 4 * kerZ T N q.2 q.1 := fun N =>
    (BM.const 4).mul (T.bm_kerZ N)
  have h1 : ∀ N, ((4 * ∫ x, ‖T.Om (N + 1) (N + 1) 1 x ψ‖ ^ 2 ∂T.μ : ℝ) : ℂ) =
      Qform (T.μ.prod T.μ) (fun y y' => 16 * (4 * gramZ T N y y')) (T.fieldV ψ) := by
    intro N
    have h := gram_expand (μ := T.μ) (ν := T.μ.prod T.μ) (hA N) (hA N) (T.bm_fieldV ψ)
    rw [Complex.ofReal_mul, integral_normSq]
    simp only [Om_one_expand, inner_neg_neg]
    rw [h, Complex.ofReal_ofNat, ← Qform_const_mul]
    congr 1
    funext y y'
    rw [gramZ, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [map_mul, map_ofNat]
    ring
  have hI : Icc 1 23 = (range 23).image (· + 1) := by decide
  rw [hI, Finset.sum_image fun a _ b _ hab => Nat.succ_injective hab, Complex.ofReal_sum]
  simp only [sumZ, Finset.mul_sum]
  rw [Qform_sum _ (fun N _ => (BM.const 16).mul ((BM.const 4).mul (T.bm_gramZ N))) (T.bm_fieldV ψ)]
  exact Finset.sum_congr rfl fun N _ => h1 N

theorem T4_eq (ψ : T.F) : T.T4 ψ = 4 * ∫ y, ‖T.fieldV ψ y‖ ^ 2 ∂(T.μ.prod T.μ) := by
  rw [T4]
  congr 1
  exact (integral_prod _ ((T.bm_fieldV ψ).normSq.integrable _)).symm

/-- Completing the square. -/
theorem levels_le (ψ : T.F) : ∑ D ∈ Icc 1 23, 4 * ∫ x, ‖T.Om D D 1 x ψ‖ ^ 2 ∂T.μ ≤ T.T4 ψ +
    ‖Qform (T.μ.prod T.μ) (fun y y' => 64 * sqZ T y y' - 16 * sumZ T y y') (T.fieldV ψ)‖ := by
  set Ψ := T.fieldV ψ with hΨ
  have hb : BM Ψ := T.bm_fieldV ψ
  set A : (T.X × T.X) × (T.X × T.X) → ℂ := fun q => 4 * conj (sumZ T q.1 q.2) with hA
  have hAb : BM A := (BM.const 4).mul T.bm_sumZ.conj
  set φ : T.X × T.X → T.F := fun y => ∫ y', conj (A (y, y')) • Ψ y' ∂(T.μ.prod T.μ) with hφ
  have hint : BM fun q : (T.X × T.X) × (T.X × T.X) => conj (A q) • Ψ q.2 :=
    hAb.conj.smul (hb.comp measurable_snd)
  have hφb : BM φ := hint.integral _
  have q1 : ∫ y, ⟪φ y, φ y⟫_ℂ ∂(T.μ.prod T.μ) =
      Qform (T.μ.prod T.μ) (fun y y' => 16 * sqZ T y y') Ψ := by
    rw [gram_expand hAb hAb hb]
    congr 1
    funext y y'
    rw [sqZ, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y₀ => ?_)
    simp only [hA, map_mul, map_ofNat, Complex.conj_conj]
    ring
  have q2 : ∫ y, ⟪Ψ y, φ y⟫_ℂ ∂(T.μ.prod T.μ) =
      Qform (T.μ.prod T.μ) (fun y y' => 4 * sumZ T y y') Ψ := by
    have hk : BM fun P : (T.X × T.X) × (T.X × T.X) => 4 * sumZ T P.1 P.2 :=
      (BM.const 4).mul T.bm_sumZ
    have hf := bm_form (k := fun y y' => 4 * sumZ T y y') hk hb
    rw [Qform, integral_prod _ (hf.integrable _)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hφ]
    rw [← integral_inner ((hint.comp (g := fun y' => (y, y')) measurable_prodMk_left).integrable _)]
    refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
    simp only [inner_smul_right, hA, map_mul, map_ofNat, Complex.conj_conj]
  have pos : 0 ≤ ∫ y, ‖Ψ y - φ y‖ ^ 2 ∂(T.μ.prod T.μ) := integral_nonneg fun y => by positivity
  have exp1 : ∫ y, ‖Ψ y - φ y‖ ^ 2 ∂(T.μ.prod T.μ) = ∫ y, ‖Ψ y‖ ^ 2 ∂(T.μ.prod T.μ) -
      2 * (∫ y, ⟪Ψ y, φ y⟫_ℂ ∂(T.μ.prod T.μ)).re + ∫ y, ‖φ y‖ ^ 2 ∂(T.μ.prod T.μ) := by
    have i1 := hb.normSq.integrable (T.μ.prod T.μ)
    have i2 := ((hb.inner hφb).re.integrable (T.μ.prod T.μ)).const_mul 2
    have i3 := hφb.normSq.integrable (T.μ.prod T.μ)
    have i12 : Integrable (fun y => ‖Ψ y‖ ^ 2 - 2 * (⟪Ψ y, φ y⟫_ℂ).re) (T.μ.prod T.μ) := i1.sub i2
    rw [← integral_re' ((hb.inner hφb).integrable _), ← integral_const_mul, ← integral_sub i1 i2,
      ← integral_add i12 i3]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact norm_sub_sq (𝕜 := ℂ) (Ψ y) (φ y)
  have n1 : ∫ y, ‖φ y‖ ^ 2 ∂(T.μ.prod T.μ) =
      (Qform (T.μ.prod T.μ) (fun y y' => 16 * sqZ T y y') Ψ).re := by
    rw [← q1, ← integral_normSq, Complex.ofReal_re]
  have n0 : ∑ D ∈ Icc 1 23, 4 * ∫ x, ‖T.Om D D 1 x ψ‖ ^ 2 ∂T.μ =
      (Qform (T.μ.prod T.μ) (fun y y' => 16 * sumZ T y y') Ψ).re := by
    rw [← T.levels_form ψ, Complex.ofReal_re]
  have n2 : (Qform (T.μ.prod T.μ) (fun y y' => 64 * sqZ T y y' - 16 * sumZ T y y') Ψ).re =
      4 * (Qform (T.μ.prod T.μ) (fun y y' => 16 * sqZ T y y') Ψ).re -
        (Qform (T.μ.prod T.μ) (fun y y' => 16 * sumZ T y y') Ψ).re := by
    rw [Qform_sub ((BM.const 64).mul T.bm_sqZ) ((BM.const 16).mul T.bm_sumZ) hb, Complex.sub_re,
      Qform_const_mul 64, Qform_const_mul 16 (sqZ T)]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have n3 : (Qform (T.μ.prod T.μ) (fun y y' => 16 * sumZ T y y') Ψ).re =
      4 * (Qform (T.μ.prod T.μ) (fun y y' => 4 * sumZ T y y') Ψ).re := by
    rw [Qform_const_mul 16, Qform_const_mul 4]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have le := Complex.re_le_norm (Qform (T.μ.prod T.μ)
    (fun y y' => 64 * sqZ T y y' - 16 * sumZ T y y') Ψ)
  rw [q2, n1] at exp1
  rw [T4_eq, n0]
  linarith

end JetSystem

variable {S : ℕ → JetSystem} {hS : AsymptoticallyPlanar S}

/-- The common phase of the kernels of two pairs. -/
def phaseV (t : Fin 4 → ℂ × ℂ) : ℂ :=
  conj ((t 0).1 ^ 2 * (t 0).2 * ((t 1).1 ^ 2 * (t 1).2)) *
    ((t 2).1 ^ 2 * (t 2).2 * ((t 3).1 ^ 2 * (t 3).2))

theorem phaseV_unit (t : Fin 4 → ℂ × ℂ) (ht : UnitPhase t) : ‖phaseV t‖ = 1 := by
  simp [phaseV, (ht 0).1, (ht 0).2, (ht 1).1, (ht 1).2, (ht 2).1, (ht 2).2, (ht 3).1, (ht 3).2]

namespace IsKer

theorem kerZ (N : ℕ) : IsKer hS (fun n q => kerZ (S n) N (q 0, q 1) (q 2))
    (fun a : Fin 3 → ℂ => PhiZ N (a 0) (a 1) (a 2))
    (fun t => conj ((t 0).1 ^ 2 * (t 0).2 * ((t 1).1 ^ 2 * (t 1).2)) *
      ((t 2).1 ^ 4 * (t 2).2 ^ (N + 2))) := by
  refine IsKer.sum (range (N + 1))
    (f := fun p n q => (s2 N N p : ℂ) * (⟪(S n).v 0 (q 0), (S n).v p (q 2)⟫_ℂ *
      ⟪(S n).v 0 (q 1), (S n).v (N - p) (q 2)⟫_ℂ))
    (G := fun p a => (s2 N N p : ℂ) * (planarV p (a 0) (a 2) * planarV (N - p) (a 1) (a 2)))
    (fun t ht => by simp [(ht 0).1, (ht 0).2, (ht 1).1, (ht 1).2, (ht 2).1, (ht 2).2])
    fun p hp => ?_
  have h := (((V (hS := hS) p).mul (V (N - p)) (![0, 2] : Fin 2 → Fin 3) ![1, 2] (by decide)
    (by decide)).const_mul (s2 N N p : ℂ))
  refine h.congr (fun _ _ => rfl) (fun _ => rfl) fun t ht => ?_
  change _ = conj ((t 0).1 ^ 2 * (t 0).2) * (t 2).1 ^ 2 * (t 2).2 ^ (p + 1) *
    (conj ((t 1).1 ^ 2 * (t 1).2) * (t 2).1 ^ 2 * (t 2).2 ^ (N - p + 1))
  have e : (t 2).2 ^ (p + 1) * (t 2).2 ^ (N - p + 1) = (t 2).2 ^ (N + 2) := by
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.1 hp
    omega
  simp only [map_mul, map_pow]
  linear_combination (-(conj (t 0).1 ^ 2 * conj (t 0).2 * conj (t 1).1 ^ 2 * conj (t 1).2 *
    (t 2).1 ^ 4)) * e

theorem gramZ (N : ℕ) : IsKer hS (fun n q => gramZ (S n) N (q 0, q 1) (q 2, q 3))
    (fun a : Fin 4 → ℂ => 1 / 4 * (planarU N (a 0 - a 1) 0 * conj (planarU N (a 2 - a 3) 0) *
        planarU 0 (a 0 + a 1) (a 2 + a 3))) phaseV := by
  have h := ((kerZ (hS := hS) N).mul (kerZ N).cconj (![1, 2, 0] : Fin 3 → Fin 5) ![3, 4, 0]
    (by decide) (by decide)).int (Θ' := phaseV) (by
      intro w t hw1 hw2 ht
      change conj ((t 0).1 ^ 2 * (t 0).2 * ((t 1).1 ^ 2 * (t 1).2)) *
        (w.1 ^ 4 * w.2 ^ (N + 2)) * conj (conj ((t 2).1 ^ 2 * (t 2).2 *
          ((t 3).1 ^ 2 * (t 3).2)) * (w.1 ^ 4 * w.2 ^ (N + 2))) = _
      simp only [phaseV, map_mul, map_pow, Complex.conj_conj]
      linear_combination (conj (t 0).1 ^ 2 * conj (t 0).2 * (conj (t 1).1 ^ 2 * conj (t 1).2) *
        ((t 2).1 ^ 2 * (t 2).2 * ((t 3).1 ^ 2 * (t 3).2)) * w.2 ^ (N + 2) * conj w.2 ^ (N + 2)) *
          pow_mul_conj_one hw1 4 +
        (conj (t 0).1 ^ 2 * conj (t 0).2 * (conj (t 1).1 ^ 2 * conj (t 1).2) *
        ((t 2).1 ^ 2 * (t 2).2 * ((t 3).1 ^ 2 * (t 3).2))) * pow_mul_conj_one hw2 (N + 2))
  exact h.congr (fun _ _ => rfl) (fun a => (PhiZ_average N _ _ _ _).symm) fun _ _ => rfl

theorem sumZ : IsKer hS (fun n q => sumZ (S n) (q 0, q 1) (q 2, q 3))
    (fun a : Fin 4 → ℂ => planarA (a 0) (a 1) (a 2) (a 3)) phaseV := by
  have h := IsKer.sum (hS := hS) (range 23) phaseV_unit fun N _ => (gramZ N).const_mul 4
  refine h.congr (fun _ _ => rfl) (fun a => ?_) fun _ _ => rfl
  rw [planarA, Finset.sum_mul]
  refine Finset.sum_congr rfl fun N _ => ?_
  ring

theorem sqZ : IsKer hS (fun n q => sqZ (S n) (q 0, q 1) (q 2, q 3))
    (fun a : Fin 4 → ℂ => 1 / 4 * planarA (a 0) (a 1) (a 2) (a 3)) phaseV := by
  have h1 := ((sumZ (hS := hS)).cconj.mul sumZ (![1, 0, 2, 3] : Fin 4 → Fin 6) ![1, 0, 4, 5]
    (by decide) (by decide)).int (Θ' := fun t : Fin 5 → ℂ × ℂ =>
      (t 0).1 ^ 2 * (t 0).2 * conj ((t 0).1 ^ 2 * (t 0).2) *
        phaseV ![t 1, t 2, t 3, t 4]) (by
      intro w t hw1 hw2 ht
      change conj (conj ((t 0).1 ^ 2 * (t 0).2 * (w.1 ^ 2 * w.2)) *
        ((t 1).1 ^ 2 * (t 1).2 * ((t 2).1 ^ 2 * (t 2).2))) *
        (conj ((t 0).1 ^ 2 * (t 0).2 * (w.1 ^ 2 * w.2)) *
        ((t 3).1 ^ 2 * (t 3).2 * ((t 4).1 ^ 2 * (t 4).2))) =
        (t 0).1 ^ 2 * (t 0).2 * conj ((t 0).1 ^ 2 * (t 0).2) *
        (conj ((t 1).1 ^ 2 * (t 1).2 * ((t 2).1 ^ 2 * (t 2).2)) *
        ((t 3).1 ^ 2 * (t 3).2 * ((t 4).1 ^ 2 * (t 4).2)))
      simp only [map_mul, map_pow, Complex.conj_conj]
      set Z := (t 0).1 ^ 2 * (t 0).2 * (conj (t 0).1 ^ 2 * conj (t 0).2) *
        (conj (t 1).1 ^ 2 * conj (t 1).2 * (conj (t 2).1 ^ 2 * conj (t 2).2)) *
        ((t 3).1 ^ 2 * (t 3).2 * ((t 4).1 ^ 2 * (t 4).2)) with hZ
      linear_combination (Z * w.2 * conj w.2) * pow_mul_conj_one hw1 2 +
        Z * mul_conj_self_one hw2)
  have h2 := h1.int (Θ' := phaseV) (by
      intro w t hw1 hw2 ht
      change w.1 ^ 2 * w.2 * conj (w.1 ^ 2 * w.2) * phaseV ![t 0, t 1, t 2, t 3] = _
      have e : (![t 0, t 1, t 2, t 3] : Fin 4 → ℂ × ℂ) = t := by
        funext a
        fin_cases a <;> rfl
      rw [e, mul_conj_self_one (by simp [hw1, hw2]), one_mul])
  refine h2.congr (fun n q => ?_) (fun a => ?_) fun _ _ => rfl
  · have hb : BM fun y₀ : (S n).X × (S n).X => conj (LaughlinGap.sumZ (S n) y₀ (q 0, q 1)) *
        LaughlinGap.sumZ (S n) y₀ (q 2, q 3) :=
      ((S n).bm_sumZ.comp (g := fun y₀ => (y₀, (q 0, q 1))) measurable_prodMk_right).conj.mul
        ((S n).bm_sumZ.comp (g := fun y₀ => (y₀, (q 2, q 3))) measurable_prodMk_right)
    exact integral_prod _ (hb.integrable _)
  · exact (planarA_idem _ _ _ _).symm

end IsKer

section Statements

variable (hS)

include hS

/-- Lower bound for the four-body part of `H²` by finitely many levels. -/
theorem four_body (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ ψ,
    (1 - ε) * ∑ D ∈ Icc 1 23, 4 * ∫ x, ‖(S n).Om D D 1 x ψ‖ ^ 2 ∂(S n).μ ≤
      (S n).T4 ψ + ε * (S n).h ψ := by
  have hk : IsKer hS (fun n q => 64 * sqZ (S n) (q 0, q 1) (q 2, q 3) -
      16 * sumZ (S n) (q 0, q 1) (q 2, q 3)) _ _ :=
    (IsKer.sqZ.const_mul 64).sub (IsKer.sumZ.const_mul 16)
  filter_upwards [small_form4 (C := fun n => (S n).b 0)
    (k := fun n y y' => 64 * sqZ (S n) y y' - 16 * sumZ (S n) y y') hk (fun a => by ring)
    (fun n => (S n).bm_b 0) hS.b_bound ε hε] with n hn ψ
  have h1 := (S n).levels_le ψ
  have h2 := hn ψ
  have h3 : 0 ≤ ∑ D ∈ Icc 1 23, 4 * ∫ x, ‖(S n).Om D D 1 x ψ‖ ^ 2 ∂(S n).μ :=
    Finset.sum_nonneg fun D _ => mul_nonneg (by norm_num) (integral_nonneg fun x => by positivity)
  have h4 : ‖Qform ((S n).μ.prod (S n).μ) (fun y y' => 64 * sqZ (S n) y y' - 16 * sumZ (S n) y y')
      ((S n).fieldV ψ)‖ ≤ ε * (S n).h ψ := h2
  nlinarith [mul_nonneg hε.le h3]

end Statements

end

end LaughlinGap
