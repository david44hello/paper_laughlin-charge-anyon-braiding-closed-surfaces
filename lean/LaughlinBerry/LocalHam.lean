-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Transfer
public import LaughlinBerry.PinVec
public import LaughlinBerry.SurfNet
public import LaughlinBerry.Lift

@[expose] public section

/-!
# The Hamiltonian as a sum of local terms

For every flux `a` and pins `z` the operator with ground energy `-N` and a gap is a sum over the cells of
terms `h x`. The terms are local with strength one, their derivatives in the flux have the strength `1 / L`,
or `1 / L²` if the form vanishes at the cell. A change of the flux far from the cell changes the term and
its derivative by a rapidly small amount. A small displacement of the pins changes the sum of the terms by
small operators at the pins.

The proof writes every operator as a family over the fluxes with two scales of sizes: a size `K` in all
weighted norms, and a size `K w` relative to the strength `w` of a direction of the flux, seen from a point
(`LocalHam.Size`, `LocalHam.Fam`). The strength is the supremum of `|c(y)| exp (-e₁ √(1 + r(x, y)²))`, so it
is `S / L` in general, `S / L²` if the form vanishes at `x`, and rapidly small if it vanishes near `x`
(`LocalHam.exists_strength`). Products of families are families (`LocalHam.Fam.bil`), which gives the local
bounds of the terms, of their derivatives and of the differences of both at once.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

/-! ## Families over the fluxes: the closure rules -/

namespace LaughlinBerry

namespace LocalHam

section families

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Two scales of sizes for the elements of a space: `p K v` for the size of `v`, and `q s K v` for the
size relative to the direction `s` of the flux. -/
structure Size (P V : Type) [AddCommGroup V] where
  p : ℝ → V → Prop
  q : P → ℝ → V → Prop
  p_add : ∀ {K K' u v}, p K u → p K' v → p (K + K') (u + v)
  q_add : ∀ {s K K' u v}, q s K u → q s K' v → q s (K + K') (u + v)
  p_neg : ∀ {K u}, p K u → p K (-u)
  q_neg : ∀ {s K u}, q s K u → q s K (-u)
  p_mono : ∀ {K K' u}, K ≤ K' → p K u → p K' u
  q_mono : ∀ {s K K' u}, K ≤ K' → q s K u → q s K' u
  p_zero : p 0 0
  q_zero : ∀ s, q s 0 0

variable {𝔞 : Type} [AddCommGroup 𝔞]
  {V V' V'' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup V''] [NormedSpace ℝ V'']

/-- A family `Φ` over the fluxes that is smooth in the directions `j t`, with the derivative `dΦ`, with
bounds for the values, the derivatives, and the differences of both. -/
structure Fam (j : P →+ 𝔞) (U : Set P) (S : Size P V) (K : ℝ) (Φ : 𝔞 → V) (dΦ : 𝔞 → P →L[ℝ] V) :
    Prop where
  bd : ∀ a, S.p K (Φ a)
  smooth : ∀ a, ContDiff ℝ ∞ fun t => Φ (a + j t)
  deriv : ∀ a, HasFDerivAt (fun t => Φ (a + j t)) (dΦ a) 0
  dp : ∀ a, ∀ t ∈ U, S.p K (dΦ a t)
  dq : ∀ a, ∀ t ∈ U, S.q t K (dΦ a t)
  diff : ∀ a, ∀ s ∈ U, S.q s K (Φ (a + j s) - Φ a)
  ddiff : ∀ a, ∀ s ∈ U, ∀ t ∈ U, S.q s K (dΦ (a + j s) t - dΦ a t)

variable {j : P →+ 𝔞} {U : Set P} {S : Size P V} {S' : Size P V'} {S'' : Size P V''} {K K' : ℝ}
  {Φ Φ₂ : 𝔞 → V} {dΦ dΦ₂ : 𝔞 → P →L[ℝ] V} {Ψ : 𝔞 → V'} {dΨ : 𝔞 → P →L[ℝ] V'}

namespace Fam

theorem mono (h : Fam j U S K Φ dΦ) (hK : K ≤ K') : Fam j U S K' Φ dΦ where
  bd a := S.p_mono hK (h.bd a)
  smooth := h.smooth
  deriv := h.deriv
  dp a t ht := S.p_mono hK (h.dp a t ht)
  dq a t ht := S.q_mono hK (h.dq a t ht)
  diff a s hs := S.q_mono hK (h.diff a s hs)
  ddiff a s hs t ht := S.q_mono hK (h.ddiff a s hs t ht)

theorem add (h : Fam j U S K Φ dΦ) (h' : Fam j U S K' Φ₂ dΦ₂) :
    Fam j U S (K + K') (fun a => Φ a + Φ₂ a) fun a => dΦ a + dΦ₂ a where
  bd a := S.p_add (h.bd a) (h'.bd a)
  smooth a := (h.smooth a).add (h'.smooth a)
  deriv a := (h.deriv a).add (h'.deriv a)
  dp a t ht := S.p_add (h.dp a t ht) (h'.dp a t ht)
  dq a t ht := S.q_add (h.dq a t ht) (h'.dq a t ht)
  diff a s hs := by
    rw [add_sub_add_comm]
    exact S.q_add (h.diff a s hs) (h'.diff a s hs)
  ddiff a s hs t ht := by
    rw [add_apply, add_apply, add_sub_add_comm]
    exact S.q_add (h.ddiff a s hs t ht) (h'.ddiff a s hs t ht)

theorem neg (h : Fam j U S K Φ dΦ) : Fam j U S K (fun a => -Φ a) fun a => -dΦ a where
  bd a := S.p_neg (h.bd a)
  smooth a := (h.smooth a).neg
  deriv a := (h.deriv a).neg
  dp a t ht := S.p_neg (h.dp a t ht)
  dq a t ht := S.q_neg (h.dq a t ht)
  diff a s hs := by
    rw [← neg_sub']
    exact S.q_neg (h.diff a s hs)
  ddiff a s hs t ht := by
    rw [neg_apply, neg_apply, ← neg_sub']
    exact S.q_neg (h.ddiff a s hs t ht)

theorem sub (h : Fam j U S K Φ dΦ) (h' : Fam j U S K' Φ₂ dΦ₂) :
    Fam j U S (K + K') (fun a => Φ a - Φ₂ a) fun a => dΦ a - dΦ₂ a := by
  simp only [sub_eq_add_neg]
  exact h.add h'.neg

theorem zero : Fam j U S 0 (fun _ => (0 : V)) (fun _ => 0) where
  bd _ := S.p_zero
  smooth _ := contDiff_const
  deriv _ := hasFDerivAt_const _ _
  dp _ _ _ := S.p_zero
  dq _ t _ := S.q_zero t
  diff _ s _ := by rw [sub_self]; exact S.q_zero s
  ddiff _ s _ _ _ := by rw [sub_self]; exact S.q_zero s

theorem sum {ι : Type} (I : Finset ι) {Φ : ι → 𝔞 → V} {dΦ : ι → 𝔞 → P →L[ℝ] V}
    (h : ∀ i ∈ I, Fam j U S K (Φ i) (dΦ i)) :
    Fam j U S (I.card * K) (fun a => ∑ i ∈ I, Φ i a) fun a => ∑ i ∈ I, dΦ i a := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (zero : Fam j U S 0 (fun _ => (0 : V)) (fun _ => 0))
  | insert i I hi ih =>
    have h1 := (h i (Finset.mem_insert_self i I)).add
      (ih fun i' hi' => h i' (Finset.mem_insert_of_mem hi'))
    have h2 : K + (I.card : ℝ) * K = ((insert i I).card : ℝ) * K := by
      rw [Finset.card_insert_of_notMem hi]; push_cast; ring
    simpa only [Finset.sum_insert hi, h2] using h1

/-- The image under a continuous linear map that respects the sizes. -/
theorem map (h : Fam j U S K Φ dΦ) (m : V →L[ℝ] V') {c : ℝ}
    (hp : ∀ v, S.p K v → S'.p (c * K) (m v)) (hq : ∀ s v, S.q s K v → S'.q s (c * K) (m v)) :
    Fam j U S' (c * K) (fun a => m (Φ a)) fun a => m ∘L dΦ a where
  bd a := hp _ (h.bd a)
  smooth a := m.contDiff.comp (h.smooth a)
  deriv a := m.hasFDerivAt.comp 0 (h.deriv a)
  dp a t ht := hp _ (h.dp a t ht)
  dq a t ht := hq _ _ (h.dq a t ht)
  diff a s hs := by
    rw [← map_sub]
    exact hq _ _ (h.diff a s hs)
  ddiff a s hs t ht := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_sub]
    exact hq _ _ (h.ddiff a s hs t ht)

/-- The derivative of a product. -/
def dbil (m : V →L[ℝ] V' →L[ℝ] V'') (Φ : 𝔞 → V) (dΦ : 𝔞 → P →L[ℝ] V) (Ψ : 𝔞 → V')
    (dΨ : 𝔞 → P →L[ℝ] V') (a : 𝔞) : P →L[ℝ] V'' :=
  m (Φ a) ∘L dΨ a + m.flip (Ψ a) ∘L dΦ a

omit [AddCommGroup 𝔞] in
theorem dbil_apply (m : V →L[ℝ] V' →L[ℝ] V'') (a : 𝔞) (t : P) :
    dbil m Φ dΦ Ψ dΨ a t = m (Φ a) (dΨ a t) + m (dΦ a t) (Ψ a) := rfl

/-- **Products.** A bilinear map that respects the sizes maps families to families. -/
theorem bil (h : Fam j U S K Φ dΦ) (h' : Fam j U S' K' Ψ dΨ) (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (m : V →L[ℝ] V' →L[ℝ] V'') {c : ℝ} (hc : 0 ≤ c)
    (h00 : ∀ u v, S.p K u → S'.p K' v → S''.p (c * (K * K')) (m u v))
    (h10 : ∀ s u v, S.q s K u → S'.p K' v → S''.q s (c * (K * K')) (m u v))
    (h01 : ∀ s u v, S.p K u → S'.q s K' v → S''.q s (c * (K * K')) (m u v)) :
    Fam j U S'' (4 * (c * (K * K'))) (fun a => m (Φ a) (Ψ a)) (dbil m Φ dΦ Ψ dΨ) := by
  have h0 : 0 ≤ c * (K * K') := by positivity
  have e2 : c * (K * K') + c * (K * K') ≤ 4 * (c * (K * K')) := by linarith
  refine ⟨fun a => S''.p_mono (by linarith) (h00 _ _ (h.bd a) (h'.bd a)), fun a => ?_, fun a => ?_,
    fun a t ht => ?_, fun a t ht => ?_, fun a s hs => ?_, fun a s hs t ht => ?_⟩
  · exact (m.contDiff.comp (h.smooth a)).clm_apply (h'.smooth a)
  · have h1 := (m.hasFDerivAt.comp (0 : P) (h.deriv a)).clm_apply (h'.deriv a)
    refine h1.congr_fderiv ?_
    ext t
    simp [dbil]
  · rw [dbil_apply]
    exact S''.p_mono e2 (S''.p_add (h00 _ _ (h.bd a) (h'.dp a t ht)) (h00 _ _ (h.dp a t ht) (h'.bd a)))
  · rw [dbil_apply]
    exact S''.q_mono e2 (S''.q_add (h01 _ _ _ (h.bd a) (h'.dq a t ht))
      (h10 _ _ _ (h.dq a t ht) (h'.bd a)))
  · have h1 : m (Φ (a + j s)) (Ψ (a + j s)) - m (Φ a) (Ψ a) =
        m (Φ (a + j s) - Φ a) (Ψ (a + j s)) + m (Φ a) (Ψ (a + j s) - Ψ a) := by
      rw [map_sub, map_sub, sub_apply]; abel
    rw [h1]
    exact S''.q_mono e2 (S''.q_add (h10 _ _ _ (h.diff a s hs) (h'.bd _))
      (h01 _ _ _ (h.bd a) (h'.diff a s hs)))
  · have h1 : dbil m Φ dΦ Ψ dΨ (a + j s) t - dbil m Φ dΦ Ψ dΨ a t =
        (m (Φ (a + j s) - Φ a) (dΨ (a + j s) t) + m (Φ a) (dΨ (a + j s) t - dΨ a t)) +
          (m (dΦ (a + j s) t - dΦ a t) (Ψ (a + j s)) + m (dΦ a t) (Ψ (a + j s) - Ψ a)) := by
      simp only [dbil_apply, map_sub, sub_apply]; abel
    rw [h1]
    refine S''.q_mono (le_of_eq (by ring)) (S''.q_add
      (S''.q_add (h10 _ _ _ (h.diff a s hs) (h'.dp _ t ht)) (h01 _ _ _ (h.bd a) (h'.ddiff a s hs t ht)))
      (S''.q_add (h10 _ _ _ (h.ddiff a s hs t ht) (h'.bd _)) (h01 _ _ _ (h.dp a t ht) (h'.diff a s hs))))

/-- The derivative of a family of self-adjoint operators is self-adjoint. -/
theorem deriv_sa {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {S : Size P (F →L[ℂ] F)} {Φ : 𝔞 → F →L[ℂ] F} {dΦ : 𝔞 → P →L[ℝ] F →L[ℂ] F}
    (h : Fam j U S K Φ dΦ) (hs : ∀ a, IsSelfAdjoint (Φ a)) (a : 𝔞) (t : P) :
    IsSelfAdjoint (dΦ a t) := by
  let σ : (F →L[ℂ] F) →L[ℝ] (F →L[ℂ] F) := (starL' ℝ : (F →L[ℂ] F) ≃L[ℝ] (F →L[ℂ] F))
  have h1 : HasFDerivAt (fun t => Φ (a + j t)) (σ ∘L dΦ a) 0 := by
    have h2 := σ.hasFDerivAt.comp (0 : P) (h.deriv a)
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    exact (hs (a + j t)).star_eq.symm
  exact (DFunLike.congr_fun (h1.unique (h.deriv a)) t : star (dΦ a t) = dΦ a t)

/-- The derivatives of two representations of the same family agree. -/
theorem deriv_unique {S₁ S₂ : Size P V} {K₁ K₂ : ℝ} (h : Fam j U S₁ K₁ Φ dΦ)
    (h' : Fam j U S₂ K₂ Φ₂ dΦ₂) (he : ∀ a, Φ a = Φ₂ a) (a : 𝔞) : dΦ a = dΦ₂ a := by
  refine (h.deriv a).unique ?_
  simpa only [he] using h'.deriv a

theorem congr (h : Fam j U S K Φ dΦ) (he : ∀ a, Φ₂ a = Φ a) : Fam j U S K Φ₂ dΦ := by
  have : Φ₂ = Φ := funext he
  rw [this]; exact h

end Fam

/-- The numbers with a weight `w s` for the direction `s`. -/
def scSize (w : P → ℝ) (hw : ∀ s, 0 ≤ w s) : Size P ℝ where
  p K c := |c| ≤ K
  q s K c := |c| ≤ K * w s
  p_add h h' := (abs_add_le _ _).trans (add_le_add h h')
  q_add h h' := (abs_add_le _ _).trans ((add_le_add h h').trans_eq (add_mul _ _ _).symm)
  p_neg h := by rwa [abs_neg]
  q_neg h := by rwa [abs_neg]
  p_mono h h' := h'.trans h
  q_mono {s K K' u} h h' := h'.trans (mul_le_mul_of_nonneg_right h (hw s))
  p_zero := by simp
  q_zero s := by simp

/-- The inverse of a family of numbers that is bounded below. -/
theorem Fam.inv {w : P → ℝ} {hw : ∀ s, 0 ≤ w s} {f : 𝔞 → ℝ} {df : 𝔞 → P →L[ℝ] ℝ}
    (h : Fam j U (scSize w hw) K f df) (hK : 0 ≤ K) {i : ℝ} (hi : 0 < i) (hf : ∀ a, i⁻¹ ≤ f a) :
    Fam j U (scSize w hw) (i + i ^ 2 * K + 2 * i ^ 3 * K ^ 2) (fun a => (f a)⁻¹)
      fun a => (-((f a)⁻¹ ^ 2)) • df a := by
  have h0 (a : 𝔞) : 0 < f a := (inv_pos.2 hi).trans_le (hf a)
  have h1 (a : 𝔞) : 0 < (f a)⁻¹ := inv_pos.2 (h0 a)
  have h2 (a : 𝔞) : (f a)⁻¹ ≤ i := by
    rw [inv_le_comm₀ (h0 a) hi]; exact hf a
  have h3 (a : 𝔞) : (f a)⁻¹ ^ 2 ≤ i ^ 2 := pow_le_pow_left₀ (h1 a).le (h2 a) 2
  have hiK : 0 ≤ i ^ 2 * K := by positivity
  have hiK' : 0 ≤ 2 * i ^ 3 * K ^ 2 := by positivity
  have hd (a : 𝔞) (s : P) (hs : s ∈ U) : |(f (a + j s))⁻¹ - (f a)⁻¹| ≤ i ^ 2 * K * w s := by
    have e1 : (f (a + j s))⁻¹ - (f a)⁻¹ = -((f (a + j s) - f a) * ((f (a + j s))⁻¹ * (f a)⁻¹)) := by
      field_simp [(h0 a).ne', (h0 (a + j s)).ne']; ring
    have e2 : |f (a + j s) - f a| ≤ K * w s := h.diff a s hs
    rw [e1, abs_neg, abs_mul, abs_of_pos (mul_pos (h1 _) (h1 _))]
    calc |f (a + j s) - f a| * ((f (a + j s))⁻¹ * (f a)⁻¹) ≤ (K * w s) * (i * i) := by
          have := h2 a
          have := h2 (a + j s)
          have := (h1 a).le
          have := (h1 (a + j s)).le
          have := mul_nonneg hK (hw s)
          gcongr
      _ = _ := by ring
  have hdf (a : 𝔞) (t : P) {B : ℝ} (hB : |df a t| ≤ B) :
      |((-((f a)⁻¹ ^ 2)) • df a) t| ≤ i ^ 2 * B := by
    rw [smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (h3 a) hB (abs_nonneg _) (by positivity)
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_, fun a t ht => ?_, fun a t ht => ?_, fun a s hs => ?_,
    fun a s hs t ht => ?_⟩
  · change |(f a)⁻¹| ≤ _
    rw [abs_of_pos (h1 a)]
    linarith [h2 a]
  · exact (h.smooth a).inv fun t => (h0 _).ne'
  · have e1 := (hasDerivAt_inv (h0 (a + j 0)).ne').comp_hasFDerivAt (0 : P) (h.deriv a)
    refine e1.congr_fderiv ?_
    rw [map_zero, add_zero, inv_pow]
  · refine (hdf a t (h.dp a t ht)).trans ?_
    linarith
  · refine (hdf a t (h.dq a t ht)).trans ?_
    have := mul_nonneg hi.le (hw t)
    have := mul_nonneg hiK' (hw t)
    nlinarith
  · refine (hd a s hs).trans ?_
    have := mul_nonneg hi.le (hw s)
    have := mul_nonneg hiK' (hw s)
    nlinarith
  · have e1 : ((-((f (a + j s))⁻¹ ^ 2)) • df (a + j s)) t - ((-((f a)⁻¹ ^ 2)) • df a) t =
        -((f (a + j s))⁻¹ ^ 2 * (df (a + j s) t - df a t)) -
          ((f (a + j s))⁻¹ - (f a)⁻¹) * ((f (a + j s))⁻¹ + (f a)⁻¹) * df a t := by
      simp only [smul_apply, smul_eq_mul]; ring
    have e2 : |df (a + j s) t - df a t| ≤ K * w s := h.ddiff a s hs t ht
    have e3 : |df a t| ≤ K := h.dp a t ht
    have e4 : |(f (a + j s))⁻¹ + (f a)⁻¹| ≤ 2 * i := by
      rw [abs_of_pos (add_pos (h1 _) (h1 _))]; linarith [h2 a, h2 (a + j s)]
    change |_| ≤ _
    rw [e1]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hKw := mul_nonneg hK (hw s)
    have e5 : (f (a + j s))⁻¹ ^ 2 * |df (a + j s) t - df a t| ≤ i ^ 2 * (K * w s) :=
      mul_le_mul (h3 _) e2 (abs_nonneg _) (by positivity)
    have e6 : |(f (a + j s))⁻¹ - (f a)⁻¹| * |(f (a + j s))⁻¹ + (f a)⁻¹| * |df a t| ≤
        i ^ 2 * K * w s * (2 * i) * K := by
      have := hd a s hs
      have : 0 ≤ i ^ 2 * K * w s := by have := hw s; positivity
      gcongr
    have := mul_nonneg hi.le (hw s)
    nlinarith

end families

end LocalHam

end LaughlinBerry

/-! ## Weighted sizes of vectors and operators -/

namespace LaughlinBerry

namespace LocalHam

section weights

variable {X : Type} [MeasurableSpace X] {ν : Measure X} (d : DistFun X)

/-- The regularized distance `√(1 + r²)`. -/
def rt (x y : X) : ℝ := √(1 + d.r x y ^ 2)

theorem rt_symm (x y : X) : rt d x y = rt d y x := by rw [rt, rt, d.symm]

theorem one_le_rt (x y : X) : 1 ≤ rt d x y := by
  rw [rt]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (d.r x y)])

theorem rt_tri (x y z : X) : rt d x z ≤ rt d x y + rt d y z := by
  have h1 := one_le_rt d x y
  have h2 := one_le_rt d y z
  have h3 := d.tri x y z
  have h4 := d.nonneg x z
  have h5 : d.r x y ≤ rt d x y := Tame.le_root d x y
  have h6 : d.r y z ≤ rt d y z := Tame.le_root d y z
  have h7 := d.nonneg x y
  have h8 := d.nonneg y z
  have e1 : rt d x y ^ 2 = 1 + d.r x y ^ 2 := Real.sq_sqrt (by positivity)
  have e2 : rt d y z ^ 2 = 1 + d.r y z ^ 2 := Real.sq_sqrt (by positivity)
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  have h9 : d.r x y * d.r y z ≤ rt d x y * rt d y z := mul_le_mul h5 h6 h8 (by linarith)
  have h10 : d.r x z ^ 2 ≤ (d.r x y + d.r y z) ^ 2 := pow_le_pow_left₀ h4 h3 2
  nlinarith

theorem rt_le (x y : X) : rt d x y ≤ 1 + d.r x y := Tame.root_le d x y

theorem hw_eq (θ : ℝ) (x y : X) : Tame.hw d θ x y = Real.exp (θ * rt d x y) := rfl

variable {d}

/-- The comparison of weighted norms, with a multiplication. -/
theorem norm_W_mult_le {m : X → ℂ} {Q : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hQ : IsMult m Q) {θ θ' K : ℝ}
    {x x' : X} (h : ∀ y, ‖m y‖ * Real.exp (θ * rt d x y) ≤ K * Real.exp (θ' * rt d x' y))
    (f : Lp ℂ 2 ν) : ‖Tame.W ν d θ x (Q f)‖ ≤ K * ‖Tame.W ν d θ' x' f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Tame.W_spec ν d θ x (Q f), Tame.W_spec ν d θ' x' f, hQ f] with y h1 h2 h3
  rw [h1, h2, h3, norm_mul, norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg
    (Tame.hw_pos _ _ _ _).le, Real.norm_of_nonneg (Tame.hw_pos _ _ _ _).le, hw_eq, hw_eq]
  have := mul_le_mul_of_nonneg_right (h y) (norm_nonneg (f y))
  calc _ = ‖m y‖ * Real.exp (θ * rt d x y) * ‖f y‖ := by ring
    _ ≤ _ := this
    _ = _ := by ring

theorem isMult_one : IsMult (ν := ν) (fun _ => 1) (1 : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) := fun f =>
  Filter.Eventually.of_forall fun y => by simp

theorem norm_W_le {θ θ' K : ℝ} {x x' : X}
    (h : ∀ y, Real.exp (θ * rt d x y) ≤ K * Real.exp (θ' * rt d x' y)) (f : Lp ℂ 2 ν) :
    ‖Tame.W ν d θ x f‖ ≤ K * ‖Tame.W ν d θ' x' f‖ := by
  simpa using norm_W_mult_le (ν := ν) isMult_one (fun y => by simpa using h y) f

theorem norm_W_mono {θ θ' : ℝ} (h : θ ≤ θ') (x : X) (f : Lp ℂ 2 ν) :
    ‖Tame.W ν d θ x f‖ ≤ ‖Tame.W ν d θ' x f‖ := by
  simpa using norm_W_le (ν := ν) (d := d) (K := 1) (x := x) (x' := x) (fun y => by
    rw [one_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (by linarith [one_le_rt d x y]))) f

theorem W_zero (x : X) (f : Lp ℂ 2 ν) : Tame.W ν d 0 x f = f := by
  refine Lp.ext ?_
  filter_upwards [Tame.W_spec ν d 0 x f] with y h
  rw [h, hw_eq]; simp

theorem norm_le_W {θ : ℝ} (h : 0 ≤ θ) (x : X) (f : Lp ℂ 2 ν) : ‖f‖ ≤ ‖Tame.W ν d θ x f‖ := by
  have := norm_W_mono (ν := ν) (d := d) h x f
  rwa [W_zero] at this

/-- The change of the centre of a weight. -/
theorem norm_W_center {Θ θ : ℝ} (h : |θ| ≤ Θ) (x z : X) (f : Lp ℂ 2 ν) :
    ‖Tame.W ν d θ x f‖ ≤ Real.exp (θ * rt d x z) * ‖Tame.W ν d Θ z f‖ := by
  refine norm_W_le (fun y => ?_) f
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := rt_tri d x z y
  have h2 := rt_tri d x y z
  rw [rt_symm d y z] at h2
  have h3 := one_le_rt d z y
  rcases le_total 0 θ with h0 | h0
  · rw [abs_of_nonneg h0] at h
    nlinarith [mul_le_mul_of_nonneg_left h1 h0, mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ rt d z y)]
  · rw [abs_of_nonpos h0] at h
    nlinarith [mul_le_mul_of_nonneg_left h2 (neg_nonneg.2 h0),
      mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ rt d z y)]

/-- Vectors near the centre. -/
theorem norm_W_near {θ : ℝ} (hθ : 0 ≤ θ) {x : X} {f : Lp ℂ 2 ν} {ρ : ℝ}
    (hf : ∀ᵐ y ∂ν, ρ < d.r x y → f y = 0) :
    ‖Tame.W ν d θ x f‖ ≤ Real.exp (θ * (1 + ρ)) * ‖f‖ := by
  have h := Tame.wnorm_le_of_near hθ hf
  rw [Tame.wnorm_eq] at h
  exact le_of_sq_le_sq h (by positivity)

theorem inner_W_le (θ : ℝ) (x : X) (f g : Lp ℂ 2 ν) :
    ‖⟪f, g⟫_ℂ‖ ≤ ‖Tame.W ν d (-θ) x f‖ * ‖Tame.W ν d θ x g‖ := by
  have h : ⟪f, g⟫_ℂ = ⟪Tame.W ν d (-θ) x f, Tame.W ν d θ x g⟫_ℂ := by
    rw [Tame.inner_W, Tame.W_neg_W]
  rw [h]
  exact norm_inner_le_norm _ _

end weights

section sizes

variable {P : Type} {X : Type} [MeasurableSpace X] (ν : Measure X) (d : DistFun X)

/-- The strength of a direction `s` of the flux, seen from the point `x`. It changes at most by the
factor `exp (e₁ √(1 + r²))` over the distance `r`. -/
structure Strength (P : Type) (d : DistFun X) (e₁ : ℝ) where
  w : P → X → ℝ
  nonneg : ∀ s x, 0 ≤ w s x
  move : ∀ s x z, w s z * Real.exp (-(e₁ * rt d x z)) ≤ w s x

variable {ν d} {e₁ : ℝ} (w : Strength P d e₁)

theorem Strength.move' (s : P) (x z : X) : w.w s z ≤ Real.exp (e₁ * rt d x z) * w.w s x := by
  have h := w.move s x z
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)] at h
  linarith

variable (ν)

/-- The sizes of operators: bounds in all weighted norms with the rates `|θ| ≤ Θ`. -/
def opSize (Θ : ℝ) : Size P (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) where
  p K T := ∀ θ, |θ| ≤ Θ → ∀ x f, ‖Tame.W ν d θ x (T f)‖ ≤ K * ‖Tame.W ν d θ x f‖
  q s K T := ∀ θ, |θ| ≤ Θ → ∀ x f, ‖Tame.W ν d θ x (T f)‖ ≤ K * w.w s x * ‖Tame.W ν d (θ + e₁) x f‖
  p_add h h' θ hθ x f := by
    rw [add_apply, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h θ hθ x f) (h' θ hθ x f))
  q_add h h' θ hθ x f := by
    rw [add_apply, map_add, add_mul, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h θ hθ x f) (h' θ hθ x f))
  p_neg h θ hθ x f := by
    rw [neg_apply, map_neg, norm_neg]; exact h θ hθ x f
  q_neg h θ hθ x f := by
    rw [neg_apply, map_neg, norm_neg]; exact h θ hθ x f
  p_mono h h' θ hθ x f := (h' θ hθ x f).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  q_mono {s _ _ _} h h' θ hθ x f := (h' θ hθ x f).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (w.nonneg s x)) (norm_nonneg _))
  p_zero θ hθ x f := by simp
  q_zero s θ hθ x f := by simp

/-- The sizes of vectors near the point `z`. -/
def vcSize (Θ : ℝ) (z : X) : Size P (Lp ℂ 2 ν) where
  p K v := ‖Tame.W ν d Θ z v‖ ≤ K
  q s K v := ‖Tame.W ν d Θ z v‖ ≤ K * w.w s z
  p_add h h' := by rw [map_add]; exact (norm_add_le _ _).trans (add_le_add h h')
  q_add h h' := by rw [map_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add h h')
  p_neg h := by rwa [map_neg, norm_neg]
  q_neg h := by rwa [map_neg, norm_neg]
  p_mono h h' := h'.trans h
  q_mono {s _ _ _} h h' := h'.trans (mul_le_mul_of_nonneg_right h (w.nonneg s z))
  p_zero := by simp
  q_zero s := by simp

variable {ν w}

theorem opSize_p_nonneg_mul {Θ K : ℝ} (hK : 0 ≤ K) {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {S : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}
    {K' : ℝ} (hS : (opSize ν w Θ).p K S) (hT : (opSize ν w Θ).p K' T) :
    (opSize ν w Θ).p (K * K') (S ∘L T) := fun θ hθ x f => by
  rw [ContinuousLinearMap.comp_apply, mul_assoc]
  exact (hS θ hθ x (T f)).trans (mul_le_mul_of_nonneg_left (hT θ hθ x f) hK)

theorem opSize_mul_q {Θ K : ℝ} (hK : 0 ≤ K) {T S : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {s : P}
    {K' : ℝ} (hS : (opSize ν w Θ).p K S) (hT : (opSize ν w Θ).q s K' T) :
    (opSize ν w Θ).q s (K * K') (S ∘L T) := fun θ hθ x f => by
  rw [ContinuousLinearMap.comp_apply, mul_assoc K K', mul_assoc K]
  exact (hS θ hθ x (T f)).trans (mul_le_mul_of_nonneg_left (hT θ hθ x f) hK)

theorem abs_add_rate {θ Θ : ℝ} (he : 0 ≤ e₁) (h : |θ| ≤ Θ) : |θ + e₁| ≤ Θ + e₁ :=
  (abs_add_le _ _).trans (by rw [abs_of_nonneg he]; linarith)

theorem opSize_q_mul {Θ K : ℝ} (he : 0 ≤ e₁) (hK : 0 ≤ K) {T S : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {s : P}
    {K' : ℝ} (hS : (opSize ν w Θ).q s K S) (hT : (opSize ν w (Θ + e₁)).p K' T) :
    (opSize ν w Θ).q s (K * K') (S ∘L T) := fun θ hθ x f => by
  rw [ContinuousLinearMap.comp_apply]
  refine (hS θ hθ x (T f)).trans ?_
  have h := hT (θ + e₁) (abs_add_rate he hθ) x f
  calc K * w.w s x * ‖Tame.W ν d (θ + e₁) x (T f)‖
      ≤ K * w.w s x * (K' * ‖Tame.W ν d (θ + e₁) x f‖) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg hK (w.nonneg s x))
    _ = _ := by ring

theorem opSize_p_rate {Θ Θ' K : ℝ} (h : Θ ≤ Θ') {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}
    (hT : (opSize ν w Θ').p K T) : (opSize ν w Θ).p K T := fun θ hθ => hT θ (hθ.trans h)

theorem opSize_q_rate {Θ Θ' K : ℝ} (h : Θ ≤ Θ') {s : P} {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}
    (hT : (opSize ν w Θ').q s K T) : (opSize ν w Θ).q s K T := fun θ hθ => hT θ (hθ.trans h)

/-- Adjoints of operators with a source. -/
theorem opSize_q_adjoint {Θ K : ℝ} (he : 0 ≤ e₁) {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {s : P}
    (hT : (opSize ν w (Θ + e₁)).q s K T) :
    (opSize ν w Θ).q s K (ContinuousLinearMap.adjoint T) := fun θ hθ x f => by
  set g := Tame.W ν d θ x (ContinuousLinearMap.adjoint T f) with hg
  have h1 : ⟪g, g⟫_ℂ = ⟪T (Tame.W ν d θ x g), f⟫_ℂ := by
    calc ⟪g, g⟫_ℂ = ⟪g, Tame.W ν d θ x (ContinuousLinearMap.adjoint T f)⟫_ℂ := by rw [← hg]
      _ = ⟪Tame.W ν d θ x g, ContinuousLinearMap.adjoint T f⟫_ℂ := (Tame.inner_W _ _).symm
      _ = _ := ContinuousLinearMap.adjoint_inner_right _ _ _
  have h2 := inner_W_le (d := d) (θ + e₁) x (T (Tame.W ν d θ x g)) f
  have h3 := hT (-(θ + e₁)) (by rw [abs_neg]; exact abs_add_rate he hθ) x (Tame.W ν d θ x g)
  rw [show -(θ + e₁) + e₁ = -θ by ring, Tame.W_neg_W] at h3
  rw [← h1] at h2
  have h4 : ‖g‖ * ‖g‖ ≤ (K * w.w s x * ‖Tame.W ν d (θ + e₁) x f‖) * ‖g‖ := by
    calc ‖g‖ * ‖g‖ = ‖⟪g, g⟫_ℂ‖ := by
          rw [inner_self_eq_norm_sq_to_K]
          simp [sq]
      _ ≤ _ := h2
      _ ≤ (K * w.w s x * ‖g‖) * ‖Tame.W ν d (θ + e₁) x f‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ = _ := by ring
  rcases (norm_nonneg g).eq_or_lt with h0 | h0
  · rw [← h0]
    -- the bound is nonnegative, since it is one for a nonzero vector or both sides vanish
    by_cases hf : Tame.W ν d (θ + e₁) x f = 0
    · rw [hf, norm_zero, mul_zero]
    · have h5 := hT (-(θ + e₁)) (by rw [abs_neg]; exact abs_add_rate he hθ) x
        (Tame.W ν d θ x (Tame.W ν d (θ + e₁) x f))
      rw [show -(θ + e₁) + e₁ = -θ by ring, Tame.W_neg_W] at h5
      have h6 : 0 < ‖Tame.W ν d (θ + e₁) x f‖ := norm_pos_iff.2 hf
      exact (norm_nonneg _).trans h5
  · exact le_of_mul_le_mul_right h4 h0

theorem opSize_p_adjoint {Θ K : ℝ} {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hT : (opSize ν w Θ).p K T) :
    (opSize ν w Θ).p K (ContinuousLinearMap.adjoint T) := fun θ hθ _ f =>
  Tame.adjoint_bound (fun g => hT (-θ) (by rwa [abs_neg]) _ g) f

/-- An operator applied to a vector near `z`. -/
theorem opSize_apply_p {Θ K : ℝ} (hK : 0 ≤ K) (hΘ : 0 ≤ Θ) {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}
    (hT : (opSize ν w Θ).p K T) {z : X} {ℓ : Lp ℂ 2 ν} {ρ B : ℝ} (hρ : 0 ≤ ρ) (he : 0 ≤ e₁)
    (hℓ : ∀ᵐ y ∂ν, ρ < d.r z y → ℓ y = 0) (hB : ‖ℓ‖ ≤ B) :
    (vcSize ν w Θ z).p (Real.exp ((Θ + e₁) * (1 + ρ)) * B * K) (T ℓ) := by
  have h1 := norm_W_near (d := d) hΘ hℓ
  have h2 : Real.exp (Θ * (1 + ρ)) ≤ Real.exp ((Θ + e₁) * (1 + ρ)) :=
    Real.exp_le_exp.2 (by nlinarith)
  refine (hT Θ (abs_of_nonneg hΘ).le z ℓ).trans ?_
  calc K * ‖Tame.W ν d Θ z ℓ‖ ≤ K * (Real.exp ((Θ + e₁) * (1 + ρ)) * B) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hK
        exact mul_le_mul h2 hB (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

theorem opSize_apply_q {Θ K : ℝ} (hK : 0 ≤ K) (hΘ : 0 ≤ Θ) {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {s : P}
    (hT : (opSize ν w Θ).q s K T) {z : X} {ℓ : Lp ℂ 2 ν} {ρ B : ℝ} (he : 0 ≤ e₁)
    (hℓ : ∀ᵐ y ∂ν, ρ < d.r z y → ℓ y = 0) (hB : ‖ℓ‖ ≤ B) :
    (vcSize ν w Θ z).q s (Real.exp ((Θ + e₁) * (1 + ρ)) * B * K) (T ℓ) := by
  have h1 := norm_W_near (d := d) (add_nonneg hΘ he) hℓ
  refine (hT Θ (abs_of_nonneg hΘ).le z ℓ).trans ?_
  calc K * w.w s z * ‖Tame.W ν d (Θ + e₁) z ℓ‖
      ≤ K * w.w s z * (Real.exp ((Θ + e₁) * (1 + ρ)) * B) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (mul_nonneg hK (w.nonneg s z))
        exact mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le
    _ = _ := by ring

theorem vcSize_p_rate {Θ Θ' K : ℝ} (h : Θ ≤ Θ') {z : X} {v : Lp ℂ 2 ν}
    (hT : (vcSize ν w Θ' z).p K v) : (vcSize ν w Θ z).p K v := (norm_W_mono h z v).trans hT

theorem vcSize_q_rate {Θ Θ' K : ℝ} (h : Θ ≤ Θ') {z : X} {s : P} {v : Lp ℂ 2 ν}
    (hT : (vcSize ν w Θ' z).q s K v) : (vcSize ν w Θ z).q s K v := (norm_W_mono h z v).trans hT

end sizes

section bilinear

/-- A bounded real bilinear map. -/
def mkBil {V V' V'' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] [NormedAddCommGroup V''] [NormedSpace ℝ V''] (f : V → V' → V'')
    (h1 : ∀ u u' v, f (u + u') v = f u v + f u' v) (h2 : ∀ (c : ℝ) u v, f (c • u) v = c • f u v)
    (h3 : ∀ u v v', f u (v + v') = f u v + f u v') (h4 : ∀ (c : ℝ) u v, f u (c • v) = c • f u v)
    (hb : ∀ u v, ‖f u v‖ ≤ 1 * ‖u‖ * ‖v‖) : V →L[ℝ] V' →L[ℝ] V'' :=
  (LinearMap.mk₂ ℝ f h1 h2 h3 h4).mkContinuous₂ 1 hb

variable {X : Type} [MeasurableSpace X] (ν : Measure X)

theorem real_smul_eq (c : ℝ) (u : Lp ℂ 2 ν) : c • u = (c : ℂ) • u := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul c u, Lp.coeFn_smul (c : ℂ) u] with y h1 h2
  rw [h1, h2]; simp

/-- The product `f ↦ ⟪v, f⟫ u` as a real bilinear map. -/
def rankBil : Lp ℂ 2 ν →L[ℝ] Lp ℂ 2 ν →L[ℝ] (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :=
  mkBil (fun u v => InnerProductSpace.rankOne ℂ u v) (fun u u' v => by simp)
    (fun c u v => by
      ext1 f
      rw [real_smul_eq]
      simp [real_smul_eq])
    (fun u v v' => by simp) (fun c u v => by
      ext1 f
      change ⟪c • v, f⟫_ℂ • u = c • (⟪v, f⟫_ℂ • u)
      rw [real_smul_eq ν c v, real_smul_eq ν c _, inner_smul_left, conj_ofReal, mul_smul])
    (fun u v => by simp)

theorem rankBil_apply (u v f : Lp ℂ 2 ν) : rankBil ν u v f = ⟪v, f⟫_ℂ • u := by
  change InnerProductSpace.rankOne ℂ u v f = _
  simp

/-- The real part of the inner product. -/
def innerBil : Lp ℂ 2 ν →L[ℝ] Lp ℂ 2 ν →L[ℝ] ℝ :=
  mkBil (fun u v => (⟪u, v⟫_ℂ).re) (fun u u' v => by rw [inner_add_left, add_re])
    (fun c u v => by rw [real_smul_eq, inner_smul_left]; simp)
    (fun u v v' => by rw [inner_add_right, add_re])
    (fun c u v => by rw [real_smul_eq, inner_smul_right]; simp)
    (fun u v => by
      rw [one_mul, Real.norm_eq_abs]
      exact (abs_re_le_norm _).trans (norm_inner_le_norm u v))

theorem innerBil_apply (u v : Lp ℂ 2 ν) : innerBil ν u v = (⟪u, v⟫_ℂ).re := rfl

/-- Composition of operators. -/
def compBil : (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) →L[ℝ] (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) →L[ℝ]
    (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :=
  mkBil (fun S T => S ∘L T) (fun u u' v => by ext1 f; simp)
    (fun c u v => by ext1 f; simp)
    (fun u v v' => by ext1 f; simp) (fun c u v => by
      ext1 f
      simp [real_smul_eq])
    (fun u v => by rw [one_mul]; exact ContinuousLinearMap.opNorm_comp_le u v)

theorem compBil_apply (S T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) : compBil ν S T = S ∘L T := rfl

/-- The value of an operator at a vector. -/
def evalAt (ℓ : Lp ℂ 2 ν) : (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) →L[ℝ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous ⟨⟨fun T => T ℓ, fun S T => rfl⟩, fun c T => rfl⟩ ‖ℓ‖ fun T => by
    rw [mul_comm]; exact T.le_opNorm ℓ

theorem evalAt_apply (ℓ : Lp ℂ 2 ν) (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) : evalAt ν ℓ T = T ℓ := rfl

/-- The product with a real number. -/
def smulBil : ℝ →L[ℝ] Lp ℂ 2 ν →L[ℝ] Lp ℂ 2 ν := ContinuousLinearMap.lsmul ℝ ℝ

theorem smulBil_apply (c : ℝ) (u : Lp ℂ 2 ν) : smulBil ν c u = c • u := rfl

end bilinear

end LocalHam

end LaughlinBerry

/-! ## Locality in the Fock space as a size -/

namespace LaughlinBerry

namespace LocalHam

section locality

variable {κ : ℝ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem local_add {N : Net κ F} {C : ℕ → ℝ} {x : N.Λ} {b b' : ℝ} {S T : F →L[ℂ] F}
    (hS : N.Local C x b S) (hT : N.Local C x b' T) : N.Local C x (b + b') (S + T) := by
  obtain ⟨s, s1, s2, s3⟩ := hS
  obtain ⟨t, t1, t2, t3⟩ := hT
  refine ⟨fun r => s r + t r, fun r => add_mem (s1 r) (t1 r), fun r m => ?_, s3.add t3⟩
  rw [mul_add, add_div]
  exact (norm_add_le _ _).trans (add_le_add (s2 r m) (t2 r m))

theorem local_smul {N : Net κ F} {C : ℕ → ℝ} {x : N.Λ} {b : ℝ} {T : F →L[ℂ] F}
    (hT : N.Local C x b T) (c : ℂ) : N.Local C x (‖c‖ * b) (c • T) := by
  obtain ⟨t, t1, t2, t3⟩ := hT
  refine ⟨fun r => c • t r, fun r => SMulMemClass.smul_mem c (t1 r), fun r m => ?_, t3.const_smul c⟩
  rw [norm_smul]
  calc ‖c‖ * ‖t r‖ ≤ ‖c‖ * (C m * b / (1 + r) ^ m) := mul_le_mul_of_nonneg_left (t2 r m) (norm_nonneg c)
    _ = _ := by ring

theorem local_neg {N : Net κ F} {C : ℕ → ℝ} {x : N.Λ} {b : ℝ} {T : F →L[ℂ] F}
    (hT : N.Local C x b T) : N.Local C x b (-T) := by
  simpa using local_smul hT (-1)

theorem local_mono {N : Net κ F} {C : ℕ → ℝ} (hC : ∀ m, 0 ≤ C m) {x : N.Λ} {b b' : ℝ} (h : b ≤ b')
    {T : F →L[ℂ] F} (hT : N.Local C x b T) : N.Local C x b' T :=
  hT.weaken fun m => mul_le_mul_of_nonneg_left h (hC m)

theorem local_zero {N : Net κ F} (C : ℕ → ℝ) (x : N.Λ) : N.Local C x 0 0 :=
  ⟨fun _ => 0, fun _ => zero_mem _, fun r m => by simp, hasSum_zero⟩

variable {P : Type}

/-- The sizes of operators that are local at the cell `x`, with the constants `C`. -/
def loSize (N : Net κ F) (C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) (x : N.Λ) (w : P → ℝ) (hw : ∀ s, 0 ≤ w s) :
    Size P (F →L[ℂ] F) where
  p K T := N.Local C x K T
  q s K T := N.Local C x (K * w s) T
  p_add := local_add
  q_add h h' := by rw [add_mul]; exact local_add h h'
  p_neg := local_neg
  q_neg := local_neg
  p_mono h := local_mono hC h
  q_mono {s _ _ _} h := local_mono hC (mul_le_mul_of_nonneg_right h (hw s))
  p_zero := local_zero C x
  q_zero s := by rw [zero_mul]; exact local_zero C x

end locality

section quadratic

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep E F)

theorem cr_add (u v : E) : W.cr (u + v) = W.cr u + W.cr v := by
  unfold FockRep.cr
  rw [map_add, map_add]

theorem cr_smul (c : ℂ) (u : E) : W.cr (c • u) = c • W.cr u := by
  unfold FockRep.cr
  rw [map_smulₛₗ, map_smulₛₗ]
  simp

theorem a_smul (c : ℂ) (u : E) : W.a (c • u) = conj c • W.a u := by
  rw [map_smulₛₗ]

end quadratic

section quadBil

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep (Lp ℂ 2 ν) F)

theorem cr_real_smul (c : ℝ) (u : Lp ℂ 2 ν) : W.cr (c • u) = c • W.cr u := by
  rw [real_smul_eq, cr_smul, Complex.coe_smul]

theorem a_real_smul (c : ℝ) (u : Lp ℂ 2 ν) : W.a (c • u) = c • W.a u := by
  rw [real_smul_eq, a_smul, conj_ofReal, Complex.coe_smul]

/-- The operators `a(u)* a(v)` as a real bilinear map. -/
def quadBil : Lp ℂ 2 ν →L[ℝ] Lp ℂ 2 ν →L[ℝ] (F →L[ℂ] F) :=
  mkBil (fun u v => W.cr u * W.a v) (fun u u' v => by rw [cr_add, add_mul])
    (fun c u v => by rw [cr_real_smul, smul_mul_assoc])
    (fun u v v' => by rw [map_add, mul_add])
    (fun c u v => by rw [a_real_smul, mul_smul_comm])
    (fun u v => by
      rw [one_mul]
      refine (norm_mul_le _ _).trans ?_
      rw [(W.norm_a u).2, (W.norm_a v).1])

theorem quadBil_apply (u v : Lp ℂ 2 ν) : quadBil W u v = W.cr u * W.a v := rfl

end quadBil

section quartic

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep (Lp ℂ 2 ν) F)
  {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

/-- Bounded measurable vectors. -/
structure BddVec (τ : Y → Lp ℂ 2 ν) (B : ℝ) : Prop where
  meas : StronglyMeasurable τ
  bd : ∀ y, ‖τ y‖ ≤ B

variable {W μ} {τ₀ τ₁ : Y → Lp ℂ 2 ν} {B : ℝ}

theorem BddVec.apply (h : BddVec τ₀ B) (D : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
    BddVec (fun y => D (τ₀ y)) (‖D‖ * B) :=
  ⟨D.continuous.comp_stronglyMeasurable h.meas, fun y =>
    (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h.bd y) (norm_nonneg D))⟩

theorem norm_cr_le {u : Lp ℂ 2 ν} {b : ℝ} (h : ‖u‖ ≤ b) : ‖W.cr u‖ ≤ b := by rwa [(W.norm_a u).2]

theorem norm_a_le' {u : Lp ℂ 2 ν} {b : ℝ} (h : ‖u‖ ≤ b) : ‖W.a u‖ ≤ b := by rwa [(W.norm_a u).1]

theorem integrable_quad {u v : Y → Lp ℂ 2 ν} {b b' : ℝ} (hu : BddVec u b) (hv : BddVec v b') :
    Integrable (fun y => W.cr (u y) * W.a (v y)) μ := by
  refine Integrable.of_bound ((FockAlg.measurable_cr hu.meas).mul
    (FockAlg.measurable_a hv.meas)).aestronglyMeasurable (b * b') (Filter.Eventually.of_forall fun y => ?_)
  exact (norm_mul_le _ _).trans (mul_le_mul (norm_cr_le (hu.bd y)) (norm_a_le' (hv.bd y))
    (norm_nonneg _) ((norm_nonneg _).trans (hu.bd y)))

theorem norm_quartic_le {u₁ u₂ v₂ v₁ : Lp ℂ 2 ν} {b₁ b₂ b₃ b₄ : ℝ} (h1 : ‖u₁‖ ≤ b₁) (h2 : ‖u₂‖ ≤ b₂)
    (h3 : ‖v₂‖ ≤ b₃) (h4 : ‖v₁‖ ≤ b₄) :
    ‖W.cr u₁ * W.cr u₂ * W.a v₂ * W.a v₁‖ ≤ b₁ * b₂ * b₃ * b₄ := by
  have p1 := (norm_nonneg _).trans h1
  have p2 := (norm_nonneg _).trans h2
  have p3 := (norm_nonneg _).trans h3
  refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul (norm_cr_le h1) (norm_cr_le h2) (norm_nonneg _) p1))
    (norm_a_le' h3) (norm_nonneg _) (by positivity))) (norm_a_le' h4) (norm_nonneg _) (by positivity))

theorem integrable_quartic {u₁ u₂ v₂ v₁ : Y → Lp ℂ 2 ν} {b₁ b₂ b₃ b₄ : ℝ} (h1 : BddVec u₁ b₁)
    (h2 : BddVec u₂ b₂) (h3 : BddVec v₂ b₃) (h4 : BddVec v₁ b₄) :
    Integrable (fun y => W.cr (u₁ y) * W.cr (u₂ y) * W.a (v₂ y) * W.a (v₁ y)) μ :=
  Integrable.of_bound (((FockAlg.measurable_cr h1.meas).mul (FockAlg.measurable_cr h2.meas)).mul
    (FockAlg.measurable_a h3.meas) |>.mul (FockAlg.measurable_a h4.meas)).aestronglyMeasurable
    (b₁ * b₂ * b₃ * b₄) (Filter.Eventually.of_forall fun y =>
      norm_quartic_le (h1.bd y) (h2.bd y) (h3.bd y) (h4.bd y))

variable (W μ τ₀ τ₁)

/-- The quartic term `∫ a(D₁ τ₀)* a(D₂ τ₁)* a(D₃ τ₁) a(D₄ τ₀)`. -/
def quart (D₁ D₂ D₃ D₄ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) : F →L[ℂ] F :=
  ∫ y, W.cr (D₁ (τ₀ y)) * W.cr (D₂ (τ₁ y)) * W.a (D₃ (τ₁ y)) * W.a (D₄ (τ₀ y)) ∂μ

/-- The quadratic term `∫ a(D₁ τ₀)* a(D₂ τ₀)`. -/
def quadr (D₁ D₂ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) : F →L[ℂ] F :=
  ∫ y, W.cr (D₁ (τ₀ y)) * W.a (D₂ (τ₀ y)) ∂μ

variable {W μ τ₀ τ₁} (h₀ : BddVec τ₀ B) (h₁ : BddVec τ₁ B)

include h₀ in
theorem norm_quadr_le (D₁ D₂ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
    ‖quadr W μ τ₀ D₁ D₂‖ ≤ B * B * μ.real univ * ‖D₁‖ * ‖D₂‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun y => W.cr (D₁ (τ₀ y)) * W.a (D₂ (τ₀ y))) (C := ‖D₁‖ * B * (‖D₂‖ * B))
    (Filter.Eventually.of_forall fun y => (norm_mul_le _ _).trans
      (mul_le_mul (norm_cr_le ((h₀.apply D₁).bd y)) (norm_a_le' ((h₀.apply D₂).bd y))
        (norm_nonneg _) ((norm_nonneg _).trans ((h₀.apply D₁).bd y))))
  exact h.trans_eq (by ring)

include h₀ h₁ in
theorem norm_quart_le (D₁ D₂ D₃ D₄ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
    ‖quart W μ τ₀ τ₁ D₁ D₂ D₃ D₄‖ ≤ B ^ 4 * μ.real univ * (‖D₁‖ * ‖D₂‖ * ‖D₃‖ * ‖D₄‖) := by
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun y => W.cr (D₁ (τ₀ y)) * W.cr (D₂ (τ₁ y)) * W.a (D₃ (τ₁ y)) * W.a (D₄ (τ₀ y)))
    (C := ‖D₁‖ * B * (‖D₂‖ * B) * (‖D₃‖ * B) * (‖D₄‖ * B))
    (Filter.Eventually.of_forall fun y => norm_quartic_le ((h₀.apply D₁).bd y) ((h₁.apply D₂).bd y)
      ((h₁.apply D₃).bd y) ((h₀.apply D₄).bd y))
  exact h.trans_eq (by ring)

theorem cr_apply_add (D D' : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (u : Lp ℂ 2 ν) :
    W.cr ((D + D') u) = W.cr (D u) + W.cr (D' u) := cr_add W _ _

theorem a_apply_add (D D' : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (u : Lp ℂ 2 ν) :
    W.a ((D + D') u) = W.a (D u) + W.a (D' u) := map_add W.a _ _

theorem cr_apply_smul (c : ℝ) (D : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (u : Lp ℂ 2 ν) :
    W.cr ((c • D) u) = c • W.cr (D u) := cr_real_smul W c _

theorem a_apply_smul (c : ℝ) (D : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (u : Lp ℂ 2 ν) :
    W.a ((c • D) u) = c • W.a (D u) := a_real_smul W c _

/-- The quadratic term as a real bilinear map. -/
def quadrBil : (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) →L[ℝ] (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) →L[ℝ] (F →L[ℂ] F) :=
  (LinearMap.mk₂ ℝ (quadr W μ τ₀)
    (fun D D' D₂ => by
      simp only [quadr, cr_apply_add, add_mul]
      exact integral_add (integrable_quad (h₀.apply D) (h₀.apply D₂))
        (integrable_quad (h₀.apply D') (h₀.apply D₂)))
    (fun c D D₂ => by
      simp only [quadr, cr_apply_smul, smul_mul_assoc]
      exact integral_smul _ _)
    (fun D D₂ D₂' => by
      simp only [quadr, a_apply_add, mul_add]
      exact integral_add (integrable_quad (h₀.apply D) (h₀.apply D₂))
        (integrable_quad (h₀.apply D) (h₀.apply D₂')))
    (fun c D D₂ => by
      simp only [quadr, a_apply_smul, mul_smul_comm]
      exact integral_smul _ _)).mkContinuous₂ (B * B * μ.real univ) fun D D' => norm_quadr_le h₀ D D'

theorem quadrBil_apply (D D' : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
    quadrBil (W := W) (μ := μ) h₀ D D' = quadr W μ τ₀ D D' := rfl

end quartic

end LocalHam

end LaughlinBerry

/-! ## The quartic term as a multilinear map -/

namespace LaughlinBerry

namespace LocalHam

section quarticMul

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep (Lp ℂ 2 ν) F}
  {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
  {τ₀ τ₁ : Y → Lp ℂ 2 ν} {B : ℝ} (h₀ : BddVec τ₀ B) (h₁ : BddVec τ₁ B)

include h₀ h₁ in
theorem quart_add1 (D D' D₂ D₃ D₄ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
    quart W μ τ₀ τ₁ (D + D') D₂ D₃ D₄ =
      quart W μ τ₀ τ₁ D D₂ D₃ D₄ + quart W μ τ₀ τ₁ D' D₂ D₃ D₄ := by
  rw [quart, quart, quart, ← integral_add
    (integrable_quartic (h₀.apply D) (h₁.apply D₂) (h₁.apply D₃) (h₀.apply D₄))
    (integrable_quartic (h₀.apply D') (h₁.apply D₂) (h₁.apply D₃) (h₀.apply D₄))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [cr_apply_add, add_mul]

omit [IsFiniteMeasure μ] in
theorem quart_smul1 (c : ℝ) (D D₂ D₃ D₄ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
    quart W μ τ₀ τ₁ (c • D) D₂ D₃ D₄ = c • quart W μ τ₀ τ₁ D D₂ D₃ D₄ := by
  rw [quart, quart, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [cr_apply_smul, smul_mul_assoc]

include h₀ h₁ in
theorem quart_sub1 (D D' D₂ D₃ D₄ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
    quart W μ τ₀ τ₁ (D - D') D₂ D₃ D₄ =
      quart W μ τ₀ τ₁ D D₂ D₃ D₄ - quart W μ τ₀ τ₁ D' D₂ D₃ D₄ := by
  rw [eq_sub_iff_add_eq, ← quart_add1 h₀ h₁, sub_add_cancel]

include h₀ h₁ in
theorem quart_add2 (D D' D₁ D₃ D₄ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
    quart W μ τ₀ τ₁ D₁ (D + D') D₃ D₄ =
      quart W μ τ₀ τ₁ D₁ D D₃ D₄ + quart W μ τ₀ τ₁ D₁ D' D₃ D₄ := by
  rw [quart, quart, quart, ← integral_add
    (integrable_quartic (h₀.apply D₁) (h₁.apply D) (h₁.apply D₃) (h₀.apply D₄))
    (integrable_quartic (h₀.apply D₁) (h₁.apply D') (h₁.apply D₃) (h₀.apply D₄))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [cr_apply_add, mul_add, add_mul]

omit [IsFiniteMeasure μ] in
theorem quart_smul2 (c : ℝ) (D D₁ D₃ D₄ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
    quart W μ τ₀ τ₁ D₁ (c • D) D₃ D₄ = c • quart W μ τ₀ τ₁ D₁ D D₃ D₄ := by
  rw [quart, quart, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [cr_apply_smul, mul_smul_comm, smul_mul_assoc]

include h₀ h₁ in
theorem quart_sub2 (D D' D₁ D₃ D₄ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
    quart W μ τ₀ τ₁ D₁ (D - D') D₃ D₄ =
      quart W μ τ₀ τ₁ D₁ D D₃ D₄ - quart W μ τ₀ τ₁ D₁ D' D₃ D₄ := by
  rw [eq_sub_iff_add_eq, ← quart_add2 h₀ h₁, sub_add_cancel]

include h₀ h₁ in
theorem quart_add3 (D D' D₁ D₂ D₄ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
    quart W μ τ₀ τ₁ D₁ D₂ (D + D') D₄ =
      quart W μ τ₀ τ₁ D₁ D₂ D D₄ + quart W μ τ₀ τ₁ D₁ D₂ D' D₄ := by
  rw [quart, quart, quart, ← integral_add
    (integrable_quartic (h₀.apply D₁) (h₁.apply D₂) (h₁.apply D) (h₀.apply D₄))
    (integrable_quartic (h₀.apply D₁) (h₁.apply D₂) (h₁.apply D') (h₀.apply D₄))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [a_apply_add, mul_add, add_mul]

omit [IsFiniteMeasure μ] in
theorem quart_smul3 (c : ℝ) (D D₁ D₂ D₄ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
    quart W μ τ₀ τ₁ D₁ D₂ (c • D) D₄ = c • quart W μ τ₀ τ₁ D₁ D₂ D D₄ := by
  rw [quart, quart, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [a_apply_smul, mul_smul_comm, smul_mul_assoc]

include h₀ h₁ in
theorem quart_sub3 (D D' D₁ D₂ D₄ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
    quart W μ τ₀ τ₁ D₁ D₂ (D - D') D₄ =
      quart W μ τ₀ τ₁ D₁ D₂ D D₄ - quart W μ τ₀ τ₁ D₁ D₂ D' D₄ := by
  rw [eq_sub_iff_add_eq, ← quart_add3 h₀ h₁, sub_add_cancel]

include h₀ h₁ in
theorem quart_add4 (D D' D₁ D₂ D₃ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
    quart W μ τ₀ τ₁ D₁ D₂ D₃ (D + D') =
      quart W μ τ₀ τ₁ D₁ D₂ D₃ D + quart W μ τ₀ τ₁ D₁ D₂ D₃ D' := by
  rw [quart, quart, quart, ← integral_add
    (integrable_quartic (h₀.apply D₁) (h₁.apply D₂) (h₁.apply D₃) (h₀.apply D))
    (integrable_quartic (h₀.apply D₁) (h₁.apply D₂) (h₁.apply D₃) (h₀.apply D'))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [a_apply_add, mul_add]

omit [IsFiniteMeasure μ] in
theorem quart_smul4 (c : ℝ) (D D₁ D₂ D₃ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
    quart W μ τ₀ τ₁ D₁ D₂ D₃ (c • D) = c • quart W μ τ₀ τ₁ D₁ D₂ D₃ D := by
  rw [quart, quart, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [a_apply_smul, mul_smul_comm]

include h₀ h₁ in
theorem quart_sub4 (D D' D₁ D₂ D₃ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
    quart W μ τ₀ τ₁ D₁ D₂ D₃ (D - D') =
      quart W μ τ₀ τ₁ D₁ D₂ D₃ D - quart W μ τ₀ τ₁ D₁ D₂ D₃ D' := by
  rw [eq_sub_iff_add_eq, ← quart_add4 h₀ h₁, sub_add_cancel]

include h₀ h₁ in
/-- The difference of two quartic terms. -/
theorem quart_sub (A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
    quart W μ τ₀ τ₁ A₁ A₂ A₃ A₄ - quart W μ τ₀ τ₁ B₁ B₂ B₃ B₄ =
      quart W μ τ₀ τ₁ (A₁ - B₁) A₂ A₃ A₄ + quart W μ τ₀ τ₁ B₁ (A₂ - B₂) A₃ A₄ +
        quart W μ τ₀ τ₁ B₁ B₂ (A₃ - B₃) A₄ + quart W μ τ₀ τ₁ B₁ B₂ B₃ (A₄ - B₄) := by
  rw [quart_sub1 h₀ h₁, quart_sub2 h₀ h₁, quart_sub3 h₀ h₁, quart_sub4 h₀ h₁]
  abel

/-- The quartic term as a real multilinear map. -/
def quartMul : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (F →L[ℂ] F) :=
  MultilinearMap.mkContinuous
    { toFun := fun m => quart W μ τ₀ τ₁ (m 0) (m 1) (m 2) (m 3)
      map_update_add' := by
        intro _ m i D D'
        have e := Subsingleton.elim ‹DecidableEq (Fin 4)› (instDecidableEqFin 4)
        subst e
        fin_cases i
        · exact quart_add1 h₀ h₁ D D' (m 1) (m 2) (m 3)
        · exact quart_add2 h₀ h₁ D D' (m 0) (m 2) (m 3)
        · exact quart_add3 h₀ h₁ D D' (m 0) (m 1) (m 3)
        · exact quart_add4 h₀ h₁ D D' (m 0) (m 1) (m 2)
      map_update_smul' := by
        intro _ m i c D
        have e := Subsingleton.elim ‹DecidableEq (Fin 4)› (instDecidableEqFin 4)
        subst e
        fin_cases i
        · exact quart_smul1 c D (m 1) (m 2) (m 3)
        · exact quart_smul2 c D (m 0) (m 2) (m 3)
        · exact quart_smul3 c D (m 0) (m 1) (m 3)
        · exact quart_smul4 c D (m 0) (m 1) (m 2) }
    (B ^ 4 * μ.real univ) fun m => by
      rw [Fin.prod_univ_four]
      exact norm_quart_le h₀ h₁ _ _ _ _

theorem quartMul_apply (m : Fin 4 → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
    quartMul (W := W) (μ := μ) h₀ h₁ m = quart W μ τ₀ τ₁ (m 0) (m 1) (m 2) (m 3) := rfl

/-- The derivative of the quartic term on the diagonal. -/
theorem quartMul_deriv (D D' : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
    (quartMul (W := W) (μ := μ) h₀ h₁).linearDeriv (fun _ => D) (fun _ => D') =
      quart W μ τ₀ τ₁ D' D D D + quart W μ τ₀ τ₁ D D' D D + quart W μ τ₀ τ₁ D D D' D +
        quart W μ τ₀ τ₁ D D D D' := by
  rw [ContinuousMultilinearMap.linearDeriv_apply, Fin.sum_univ_four]
  rfl

end quarticMul

end LocalHam

end LaughlinBerry

/-! ## Primitives near a point that are linear in the form, and the strength of a form -/

namespace LaughlinBerry

variable {R : RefSurface} {A : ℝ}

namespace LocalHam

/-- Two primitives of the same form on a disc that agree at the centre are equal. -/
theorem prim_unique {ψ ψ' : ℂ → ℝ} {c : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (h0 : ψ z₀ = ψ' z₀)
    (h : ∀ z ∈ Metric.ball z₀ r, HasFDerivAt ψ (Twist.formCLM (c z)) z)
    (h' : ∀ z ∈ Metric.ball z₀ r, HasFDerivAt ψ' (Twist.formCLM (c z)) z) :
    EqOn ψ ψ' (Metric.ball z₀ r) := by
  refine Metric.isOpen_ball.eqOn_of_fderiv_eq (𝕜 := ℝ) (Metric.isPreconnected_ball)
    (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h' z hz).differentiableAt.differentiableWithinAt) (fun z hz => ?_)
    (Metric.mem_ball_self hr) h0
  rw [(h z hz).fderiv, (h' z hz).fderiv]

/-- A real function is differentiable with the derivative given by its form. -/
theorem hasFDerivAt_formCLM {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasFDerivAt f (Twist.formCLM (dbarC (fun ζ => (f ζ : ℂ)) z)) z := by
  convert hf.hasFDerivAt using 1
  ext v
  have h1 : HasFDerivAt (fun ζ => (f ζ : ℂ)) (ofRealCLM ∘L fderiv ℝ f z) z :=
    ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt
  rw [Twist.formCLM_apply, dbarC, h1.fderiv]
  have h2 : fderiv ℝ f z v = v.re * fderiv ℝ f z 1 + v.im * fderiv ℝ f z I := by
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • I by rw [real_smul, real_smul, mul_one, re_add_im]]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [h2]
  simp
  ring

/-- The size of a form in a chart, in terms of its physical size. -/
theorem form_le (M : MagLine R A) (c : closedForms R.X) {χ : OpenPartialHomeomorph R.X ℂ}
    (hχ : HolChart χ) {y : R.X} (hy : y ∈ χ.source) {T : ℝ} (hT : M.h.dens χ (χ y) ≤ T) :
    ‖c.1 χ (χ y)‖ ≤ √T * M.L * ‖M.formFun c y‖ := by
  have hd : 0 < M.h.dens χ (χ y) := M.h.pos χ hχ _ (χ.map_source hy)
  have hL := M.L_pos
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (hd.le.trans hT), Solve.formFun_norm_sq M c hχ hy]
  have h1 : T * M.L ^ 2 * (8 * Real.pi ^ 2 * ‖c.1 χ (χ y)‖ ^ 2 / (M.L ^ 2 * M.h.dens χ (χ y))) =
      8 * Real.pi ^ 2 * (T / M.h.dens χ (χ y)) * ‖c.1 χ (χ y)‖ ^ 2 := by
    field_simp
  rw [h1]
  have h2 : 1 ≤ T / M.h.dens χ (χ y) := (one_le_div hd).2 hT
  have h3 : 1 ≤ 8 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h4 : 1 ≤ 8 * Real.pi ^ 2 * (T / M.h.dens χ (χ y)) := one_le_mul_of_one_le_of_one_le h3 h2
  nlinarith [sq_nonneg ‖c.1 χ (χ y)‖]

theorem formCLM_norm_le (w : ℂ) : ‖Twist.formCLM w‖ ≤ 2 * ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [Twist.formCLM_apply, Real.norm_eq_abs]
  have h : w.re * v.re + w.im * v.im = (conj w * v).re := by simp
  rw [h, abs_mul, abs_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans ?_) (by norm_num)
  rw [norm_mul, norm_conj]

/-- **Primitives near a point, linear in the form.** At large `L` every closed form `a` has near every
point `y` a primitive `ψ a y` in the physical ball of radius `ρ`. In this ball it is linear in `a`, it is
`f - f y` for `a = df`, and it is bounded by the size of the form in a larger ball. -/
theorem exists_prim (R : RefSurface) (A ρ : ℝ) : ∃ C L₀ : ℝ, 0 < C ∧ 1 ≤ L₀ ∧
    ∀ M : MagLine R A, L₀ ≤ M.L → ∃ ψ : closedForms R.X → R.X → R.X → ℝ,
      (∀ a y, M.PrimNear a y ρ (ψ a y)) ∧
      (∀ a a' y x, M.dist.r y x ≤ ρ → ψ (a + a') y x = ψ a y x + ψ a' y x) ∧
      (∀ (t : ℝ) a y x, M.dist.r y x ≤ ρ → ψ (t • a) y x = t * ψ a y x) ∧
      (∀ a f y x, IsDiff a f → M.dist.r y x ≤ ρ → ψ a y x = f x - f y) ∧
      ∀ a y x B, M.dist.r y x ≤ ρ → (∀ q, M.dist.r y q ≤ C → ‖M.formFun a q‖ ≤ B) →
        |ψ a y x| ≤ C * B := by
  classical
  obtain ⟨K, _, ch, C₀, L₀, hh, hd, hC₀, hL₀, H⟩ := TestVec.exists_fixedCharts R A ρ
  -- the density in the charts
  have h1 (k : K) : ∃ T : ℝ, 0 ≤ T ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 3, R.h.dens (ch k) z ≤ T := by
    obtain ⟨T, hT⟩ := (isCompact_closedBall (0 : ℂ) 3).exists_bound_of_continuousOn
      (((R.h.smooth (ch k) (hh k)).continuousOn).mono (hd k))
    exact ⟨|T|, abs_nonneg T, fun z hz => (le_abs_self _).trans ((hT z hz).trans (le_abs_self T))⟩
  choose T hT0 hT using h1
  set T₁ : ℝ := |A| * ∑ k, T k with hT₁
  have hT₁0 : 0 ≤ T₁ := mul_nonneg (abs_nonneg A) (Finset.sum_nonneg fun k _ => hT0 k)
  set C : ℝ := √(4 * |A| * T₁) * C₀ + 2 * (√T₁ * C₀) + 1 with hC
  have hC0 : 0 < C := by positivity
  have hsum1 : √(4 * |A| * T₁) * C₀ ≤ C := by
    rw [hC]; have : 0 ≤ 2 * (√T₁ * C₀) := by positivity
    linarith
  have hsum2 : 2 * (√T₁ * C₀) ≤ C := by
    rw [hC]; have : 0 ≤ √(4 * |A| * T₁) * C₀ := by positivity
    linarith
  refine ⟨C, L₀, hC0, hL₀, fun M hM => ?_⟩
  have hL := M.L_pos
  have hA0 : 0 < A := one_pos.trans_le M.geom.A_one
  choose k hky hkb Hx using H M hM
  have hdens (y : R.X) (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 3) : M.h.dens (ch (k y)) z ≤ T₁ := by
    refine (M.cmp _ (hh _) z (hd _ hz)).2.trans ?_
    rw [hT₁, abs_of_pos hA0]
    refine mul_le_mul_of_nonneg_left ((hT _ z hz).trans ?_) hA0.le
    exact Finset.single_le_sum (f := T) (fun i _ => hT0 i) (Finset.mem_univ (k y))
  -- the disc
  let O (y : R.X) : Set ℂ := Metric.ball (ch (k y) y) 1
  have hO3 (y : R.X) : O y ⊆ Metric.closedBall (0 : ℂ) 3 := fun z hz => by
    rw [mem_closedBall_zero_iff]
    have h1 := mem_ball_zero_iff.1 (hkb y)
    have h2 := mem_ball_iff_norm.1 hz
    calc ‖z‖ = ‖(z - ch (k y) y) + ch (k y) y‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - ch (k y) y‖ + ‖ch (k y) y‖ := norm_add_le _ _
      _ ≤ 3 := by linarith
  have hOt (y : R.X) : O y ⊆ (ch (k y)).target := (hO3 y).trans (hd _)
  have hprim (a : closedForms R.X) (y : R.X) := Twist.exists_primitive_ball (z₀ := ch (k y) y) one_pos
    ((a.2.1 _ (hh (k y))).mono (hOt y)) fun z hz => a.2.2.2 _ (hh _) z (hOt y hz)
  choose ψ₀ h0 hs hψ using hprim
  let D (y : R.X) : Set R.X := (ch (k y)).source ∩ (ch (k y)) ⁻¹' O y
  have hDo (y : R.X) : IsOpen (D y) := (ch (k y)).isOpen_inter_preimage Metric.isOpen_ball
  let ψ (a : closedForms R.X) (y : R.X) : R.X → ℝ :=
    (D y).piecewise (fun x => ψ₀ a y (ch (k y) x)) fun _ => 0
  have hψD (a : closedForms R.X) (y x : R.X) (hx : x ∈ D y) : ψ a y x = ψ₀ a y (ch (k y) x) :=
    piecewise_eq_of_mem _ _ _ hx
  have hxD (y x : R.X) (hx : M.dist.r y x ≤ ρ) : x ∈ D y := by
    obtain ⟨h1, -, h3⟩ := Hx y x hx
    exact ⟨h1, mem_ball_iff_norm.2 h3⟩
  have hψO (a : closedForms R.X) (y : R.X) : ∀ z ∈ O y, ψ a y ((ch (k y)).symm z) = ψ₀ a y z :=
    fun z hz => by
      rw [hψD _ _ _ ⟨(ch (k y)).map_target (hOt y hz), by
        rw [mem_preimage, (ch (k y)).right_inv (hOt y hz)]; exact hz⟩, (ch (k y)).right_inv (hOt y hz)]
  have hcen (y : R.X) : ch (k y) y ∈ O y := Metric.mem_ball_self one_pos
  refine ⟨ψ, fun a y => ?_, fun a a' y x hx => ?_, fun t a y x hx => ?_, fun a f y x haf hx => ?_,
    fun a y x B hx hB => ?_⟩
  · refine ⟨?_, ch (k y), O y, hh _, Metric.isOpen_ball, convex_ball _ _, hOt y, hky y, hcen y, hxD y,
      (hs a y).congr (hψO a y), fun z hz => ?_⟩
    · refine ContinuousOn.measurable_piecewise ?_ continuousOn_const (hDo y).measurableSet
      exact (hs a y).continuousOn.comp ((ch (k y)).continuousOn.mono inter_subset_left) fun x hx => hx.2
    · rw [← Twist.dbarC_of_hasFDerivAt (hψ a y z hz)]
      refine dbarC_congr ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with q hq
      rw [hψO a y q hq]
  · have hxy := hxD y x hx
    rw [hψD _ _ _ hxy, hψD _ _ _ hxy, hψD _ _ _ hxy]
    refine prim_unique (ψ' := fun z => ψ₀ a y z + ψ₀ a' y z) (c := (a + a').1 (ch (k y))) one_pos
      (by simp [h0]) (hψ (a + a') y) (fun z hz => ?_) hxy.2
    have h2 : (a + a').1 (ch (k y)) z = a.1 (ch (k y)) z + a'.1 (ch (k y)) z := rfl
    rw [h2, map_add]
    exact (hψ a y z hz).add (hψ a' y z hz)
  · have hxy := hxD y x hx
    rw [hψD _ _ _ hxy, hψD _ _ _ hxy]
    refine prim_unique (ψ' := fun z => t * ψ₀ a y z) (c := (t • a).1 (ch (k y))) one_pos
      (by simp [h0]) (hψ (t • a) y) (fun z hz => ?_) hxy.2
    have h2 : (t • a).1 (ch (k y)) z = t • a.1 (ch (k y)) z := rfl
    rw [h2, map_smul]
    exact (hψ a y z hz).const_mul t
  · have hxy := hxD y x hx
    rw [hψD _ _ _ hxy]
    have h2 := prim_unique (ψ' := fun z => f ((ch (k y)).symm z) - f y) (c := a.1 (ch (k y))) one_pos
      (by simp [h0, (ch (k y)).left_inv (hky y)]) (hψ a y) (fun z hz => ?_) hxy.2
    · rw [h2]
      change f ((ch (k y)).symm (ch (k y) x)) - f y = _
      rw [(ch (k y)).left_inv hxy.1]
    · rw [haf.2 _ (hh _) z (hOt y hz)]
      exact (hasFDerivAt_formCLM (((haf.1 _ (hh _)).contDiffAt
        ((ch (k y)).open_target.mem_nhds (hOt y hz))).differentiableAt (by simp))).sub_const _
  · have hxy := hxD y x hx
    obtain ⟨-, hx1, -⟩ := Hx y x hx
    set χ := ch (k y) with hχ
    set z₀ := χ y with hz₀
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y (by rw [M.dist.self]; exact hC0.le))
    set S := O y ∩ Metric.closedBall z₀ ‖χ x - z₀‖ with hS
    have hSc : Convex ℝ S := (convex_ball _ _).inter (convex_closedBall _ _)
    have h2 (q : ℂ) (hq : q ∈ S) : ‖a.1 χ q‖ ≤ √T₁ * M.L * B := by
      have hqt := hOt y hq.1
      have h3 := form_le M a (hh (k y)) (χ.map_target hqt) (T := T₁)
        (by rw [χ.right_inv hqt]; exact hdens y q (hO3 y hq.1))
      rw [χ.right_inv hqt] at h3
      refine h3.trans (mul_le_mul_of_nonneg_left (hB _ ?_) (by positivity))
      have h4 := SurfNet.sqrt_D_le M.geom (hh (k y)) (convex_closedBall (0 : ℂ) 3) (hd _) hT₁0 (hdens y)
        (hO3 y (hcen y)) (hO3 y hq.1)
      rw [χ.left_inv (hky y)] at h4
      have h5 : M.dist.r y (χ.symm q) = M.L * √(M.geom.D y (χ.symm q)) := rfl
      have h6 : ‖z₀ - q‖ ≤ C₀ / M.L := by
        rw [norm_sub_rev]
        exact (mem_closedBall_iff_norm.1 hq.2).trans hx1
      rw [h5]
      calc M.L * √(M.geom.D y (χ.symm q)) ≤ M.L * (√(4 * A * T₁) * (C₀ / M.L)) := by
            refine mul_le_mul_of_nonneg_left (h4.trans ?_) hL.le
            exact mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg _)
        _ = √(4 * |A| * T₁) * C₀ := by rw [abs_of_pos hA0]; field_simp
        _ ≤ C := hsum1
    have h3 := hSc.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := ψ₀ a y)
      (f' := fun z => Twist.formCLM (a.1 χ z)) (C := 2 * (√T₁ * M.L * B)) (x := z₀) (y := χ x)
      (fun q hq => (hψ a y q hq.1).hasFDerivWithinAt)
      (fun q hq => (formCLM_norm_le _).trans (mul_le_mul_of_nonneg_left (h2 q hq) (by norm_num)))
      ⟨hcen y, Metric.mem_closedBall_self (norm_nonneg _)⟩ ⟨hxy.2, mem_closedBall_iff_norm.2 le_rfl⟩
    rw [h0, sub_zero, Real.norm_eq_abs] at h3
    rw [hψD _ _ _ hxy]
    refine h3.trans ?_
    calc 2 * (√T₁ * M.L * B) * ‖χ x - z₀‖ ≤ 2 * (√T₁ * M.L * B) * (C₀ / M.L) :=
          mul_le_mul_of_nonneg_left hx1 (by positivity)
      _ = 2 * (√T₁ * C₀) * B := by field_simp
      _ ≤ C * B := mul_le_mul_of_nonneg_right hsum2 hB0

theorem PrimNear.mono {M : MagLine R A} {a : closedForms R.X} {y y' : R.X} {ρ ρ' : ℝ} {ψ : R.X → ℝ}
    (h : M.PrimNear a y ρ ψ) (hy : M.dist.r y y' + ρ' ≤ ρ) (hρ' : 0 ≤ ρ') : M.PrimNear a y' ρ' ψ := by
  obtain ⟨h1, χ, O, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have h11 := h8 y' (by linarith)
  exact ⟨h1, χ, O, h2, h3, h4, h5, h11.1, h11.2,
    fun x hx => h8 x ((M.dist.tri y y' x).trans (by linarith)), h9, h10⟩

section strength

variable (M : MagLine R A) (e₁ : ℝ)

/-- The strength of the form `c` seen from `x`: the supremum of `|c(y)| exp (-e₁ √(1 + r(x, y)²))`. -/
def str (c : closedForms R.X) (x : R.X) : ℝ :=
  ⨆ y, ‖M.formFun c y‖ * Real.exp (-(e₁ * rt M.dist x y))

variable {M e₁}

theorem str_bdd (he : 0 ≤ e₁) (c : closedForms R.X) (x : R.X) :
    BddAbove (range fun y => ‖M.formFun c y‖ * Real.exp (-(e₁ * rt M.dist x y))) := by
  obtain ⟨C, hC, h⟩ := MagLine.formFun_le R A c
  refine ⟨C / M.L, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h1 : Real.exp (-(e₁ * rt M.dist x y)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg he (by linarith [one_le_rt M.dist x y])
  exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (h M y)

theorem le_str (he : 0 ≤ e₁) (c : closedForms R.X) (x y : R.X) :
    ‖M.formFun c y‖ * Real.exp (-(e₁ * rt M.dist x y)) ≤ str M e₁ c x :=
  le_ciSup (str_bdd he c x) y

theorem str_le [Nonempty R.X] {c : closedForms R.X} {x : R.X} {B : ℝ}
    (h : ∀ y, ‖M.formFun c y‖ * Real.exp (-(e₁ * rt M.dist x y)) ≤ B) : str M e₁ c x ≤ B :=
  ciSup_le h

theorem str_nonneg (c : closedForms R.X) (x : R.X) : 0 ≤ str M e₁ c x :=
  Real.iSup_nonneg fun y => by positivity

/-- The strength at two points. -/
theorem str_move [Nonempty R.X] (he : 0 ≤ e₁) (c : closedForms R.X) (x z : R.X) :
    str M e₁ c z * Real.exp (-(e₁ * rt M.dist x z)) ≤ str M e₁ c x := by
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  refine str_le fun y => ?_
  have h1 := le_str (M := M) he c x y
  have h2 := rt_tri M.dist x z y
  have h3 : Real.exp (-(e₁ * rt M.dist z y)) ≤
      Real.exp (-(e₁ * rt M.dist x y)) * Real.exp (e₁ * rt M.dist x z) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  calc _ ≤ ‖M.formFun c y‖ * (Real.exp (-(e₁ * rt M.dist x y)) * Real.exp (e₁ * rt M.dist x z)) :=
        mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = ‖M.formFun c y‖ * Real.exp (-(e₁ * rt M.dist x y)) * Real.exp (e₁ * rt M.dist x z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

end strength

end LocalHam

end LaughlinBerry

/-! ## The phases and the projections to the lowest level as families -/

namespace LaughlinBerry

namespace LocalHam

section mult

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {d : DistFun X}
  {m m' : X → ℂ} {S T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}

theorem isMult_unique (hS : IsMult m S) (hT : IsMult m T) : S = T := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [hS f, hT f] with x h1 h2
  rw [h1, h2]

theorem isMult_mul (hS : IsMult m S) (hT : IsMult m' T) : IsMult (fun x => m x * m' x) (S ∘L T) := by
  intro f
  filter_upwards [hS (T f), hT f] with x h1 h2
  rw [ContinuousLinearMap.comp_apply, h1, h2, mul_assoc]

theorem isMult_add (hS : IsMult m S) (hT : IsMult m' T) : IsMult (fun x => m x + m' x) (S + T) := by
  intro f
  filter_upwards [hS f, hT f, Lp.coeFn_add (S f) (T f)] with x h1 h2 h3
  rw [add_apply, h3, Pi.add_apply, h1, h2, add_mul]

theorem isMult_sub (hS : IsMult m S) (hT : IsMult m' T) : IsMult (fun x => m x - m' x) (S - T) := by
  intro f
  filter_upwards [hS f, hT f, Lp.coeFn_sub (S f) (T f)] with x h1 h2 h3
  rw [sub_apply, h3, Pi.sub_apply, h1, h2, sub_mul]

theorem isMult_smul (hS : IsMult m S) (c : ℂ) : IsMult (fun x => c * m x) (c • S) := by
  intro f
  filter_upwards [hS f, Lp.coeFn_smul c (S f)] with x h1 h2
  rw [smul_apply, h2, Pi.smul_apply, h1, smul_eq_mul, mul_assoc]

theorem isMult_real_smul (hS : IsMult m S) (c : ℝ) : IsMult (fun x => (c : ℂ) * m x) (c • S) := by
  have h : c • S = (c : ℂ) • S := by
    ext1 f
    rw [smul_apply, smul_apply, real_smul_eq]
  rw [h]
  exact isMult_smul hS c

theorem isMult_congr (hS : IsMult m S) (h : ∀ x, m x = m' x) : IsMult m' S := by
  rwa [show m' = m from funext fun x => (h x).symm]

theorem isMult_sum {ι : Type} (I : Finset ι) {m : ι → X → ℂ} {T : ι → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}
    (h : ∀ i ∈ I, IsMult (m i) (T i)) : IsMult (fun x => ∑ i ∈ I, m i x) (∑ i ∈ I, T i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro f
    filter_upwards [Lp.coeFn_zero ℂ 2 ν] with x h1
    simp only [Finset.sum_empty, zero_apply, zero_mul]
    exact h1
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact isMult_add (h i (Finset.mem_insert_self i I))
      (ih fun i' hi' => h i' (Finset.mem_insert_of_mem hi'))

theorem norm_isMult_le (hS : IsMult m S) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, ‖m x‖ ≤ B) : ‖S‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun f => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hS f] with y hy
  rw [hy, norm_mul]
  exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)

variable {P : Type} {e₁ : ℝ} {w : Strength P d e₁}

/-- Multiplications by bounded functions. -/
theorem opSize_mult_p (hS : IsMult m S) {B Θ : ℝ} (hB : ∀ x, ‖m x‖ ≤ B) : (opSize ν w Θ).p B S :=
  fun _ _ _ f => norm_W_mult_le hS (fun y => mul_le_mul_of_nonneg_right (hB y) (Real.exp_pos _).le) f

/-- Multiplications by functions that are bounded by the strength. -/
theorem opSize_mult_q (hS : IsMult m S) {K Θ : ℝ} (hK : 0 ≤ K) {s : P} (hB : ∀ y, ‖m y‖ ≤ K * w.w s y) :
    (opSize ν w Θ).q s K S := by
  intro θ _ x f
  refine norm_W_mult_le hS (fun y => ?_) f
  have h1 := w.move s x y
  have h2 : Real.exp (θ * rt d x y) =
      Real.exp (-(e₁ * rt d x y)) * Real.exp ((θ + e₁) * rt d x y) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc ‖m y‖ * Real.exp (-(e₁ * rt d x y)) ≤ K * w.w s y * Real.exp (-(e₁ * rt d x y)) :=
        mul_le_mul_of_nonneg_right (hB y) (Real.exp_pos _).le
    _ = K * (w.w s y * Real.exp (-(e₁ * rt d x y))) := by ring
    _ ≤ K * w.w s x := mul_le_mul_of_nonneg_left h1 hK

end mult

section phases

theorem contDiff_flip_comp {P' P V V' V'' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [NormedAddCommGroup V''] [NormedSpace ℝ V''] (m : V →L[ℝ] V' →L[ℝ] V'') (Φ : P →L[ℝ] V) {f : P' → V'}
    {N : WithTop ℕ∞} (hf : ContDiff ℝ N f) : ContDiff ℝ N fun t => m.flip (f t) ∘L Φ :=
  (m.flip.contDiff.comp hf).clm_comp contDiff_const

theorem norm_e_sub_one_le (t : ℝ) : ‖Twist.e t - 1‖ ≤ 2 * Real.pi * |t| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * t)
  rw [mul_comm I] at h
  refine h.trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]

theorem norm_e_remainder (t : ℝ) :
    ‖Twist.e t - 1 - 2 * Real.pi * I * t‖ ≤ 3 * (2 * Real.pi * |t|) ^ 2 := by
  have hx : ‖((2 * Real.pi * t : ℝ) : ℂ) * I‖ = 2 * Real.pi * |t| := by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
  have he : (2 * Real.pi * I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [he]
  by_cases h : 2 * Real.pi * |t| ≤ 1
  · have h1 := norm_exp_sub_one_sub_id_le (x := ((2 * Real.pi * t : ℝ) : ℂ) * I) (by rwa [hx])
    rw [hx] at h1
    refine h1.trans ?_
    nlinarith [sq_nonneg (2 * Real.pi * |t|)]
  · have h1 := norm_e_sub_one_le t
    refine (norm_sub_le _ _).trans ?_
    rw [hx]
    nlinarith [not_le.1 h]

variable {n : ℕ} {𝔞 : Type} [AddCommGroup 𝔞] (j : (Fin n → ℝ) →+ 𝔞)
  {X : Type} [MeasurableSpace X] (ν : Measure X) {d : DistFun X} {e₁ : ℝ}
  (w : Strength (Fin n → ℝ) d e₁)

/-- **The phases** `exp (2πi ψ a)` for functions `ψ a` that are linear in the directions of the flux. -/
theorem exists_phase_fam {ψ : 𝔞 → X → ℝ} (φ : Fin n → X → ℝ) (hm : ∀ a, Measurable (ψ a))
    (hφ : ∀ i, Measurable (φ i)) (hψ : ∀ a t x, ψ (a + j t) x = ψ a x + ∑ i, t i * φ i x) {K₁ K₂ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hb : ∀ i x, |φ i x| ≤ K₁)
    (hq : ∀ s x, |∑ i, s i * φ i x| ≤ K₂ * w.w s x) :
    ∃ (E : 𝔞 → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (dE : 𝔞 → (Fin n → ℝ) →L[ℝ] Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν),
      (∀ a, IsMult (fun x => Twist.e (ψ a x)) (E a)) ∧
      ∀ Θ, Fam j {t | ∀ i, |t i| ≤ 1} (opSize ν w Θ)
        (1 + 2 * Real.pi * (n * K₁) + 2 * Real.pi * K₂ + 2 * Real.pi * (n * K₁) * (2 * Real.pi * K₂))
        E dE := by
  have hpi := Real.pi_pos
  have h1 (a : 𝔞) : ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, IsMult (fun x => Twist.e (ψ a x)) T :=
    exists_isMult (Twist.contDiff_e.continuous.measurable.comp (hm a)) (B := 1)
      fun x => (Twist.norm_e _).le
  have h2 (i : Fin n) : ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, IsMult (fun x => 2 * Real.pi * I * φ i x) T := by
    refine exists_isMult ((Complex.measurable_ofReal.comp (hφ i)).const_mul _)
      (B := 2 * Real.pi * K₁) fun x => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_of_nonneg hpi.le,
      Real.norm_eq_abs, RCLike.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (hb i x) (by positivity)
  choose E hE using h1
  choose Q hQ using h2
  let Φ : (Fin n → ℝ) →L[ℝ] Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight (Q i)
  have hΦ (t : Fin n → ℝ) : IsMult (fun x => 2 * Real.pi * I * (∑ i, t i * φ i x : ℝ)) (Φ t) := by
    have e1 : Φ t = ∑ i, t i • Q i := by simp [Φ]
    rw [e1]
    refine isMult_congr (isMult_sum Finset.univ fun i _ => isMult_real_smul (hQ i) (t i)) fun x => ?_
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hn (t : Fin n → ℝ) (x : X) :
      ‖2 * Real.pi * I * ((∑ i, t i * φ i x : ℝ) : ℂ)‖ = 2 * Real.pi * |∑ i, t i * φ i x| := by
    rw [norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_of_nonneg hpi.le,
      Real.norm_eq_abs, RCLike.norm_ofNat]
  have hsum (t : Fin n → ℝ) (ht : ∀ i, |t i| ≤ 1) (x : X) : |∑ i, t i * φ i x| ≤ n * K₁ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |t i * φ i x| ≤ ∑ _i : Fin n, K₁ := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          calc |t i| * |φ i x| ≤ 1 * K₁ := mul_le_mul (ht i) (hb i x) (abs_nonneg _) zero_le_one
            _ = K₁ := one_mul _
      _ = n * K₁ := by simp
  have hsumn (t : Fin n → ℝ) (x : X) : |∑ i, t i * φ i x| ≤ n * K₁ * ‖t‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |t i * φ i x| ≤ ∑ _i : Fin n, ‖t‖ * K₁ := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (norm_le_pi_norm t i) (hb i x) (abs_nonneg _) (norm_nonneg _)
      _ = n * K₁ * ‖t‖ := by simp; ring
  have hadd (a : 𝔞) (t : Fin n → ℝ) (x : X) :
      Twist.e (ψ (a + j t) x) = Twist.e (∑ i, t i * φ i x) * Twist.e (ψ a x) := by
    rw [hψ, add_comm, Twist.e_add]
  let dE (a : 𝔞) : (Fin n → ℝ) →L[ℝ] Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := (compBil ν).flip (E a) ∘L Φ
  have hdE (a : 𝔞) (t : Fin n → ℝ) : dE a t = Φ t ∘L E a := rfl
  have hE1 (a : 𝔞) : ‖E a‖ ≤ 1 := norm_isMult_le (hE a) zero_le_one fun x => (Twist.norm_e _).le
  have hD (a : 𝔞) (t : Fin n → ℝ) : HasFDerivAt (fun t => E (a + j t)) (dE (a + j t)) t := by
    refine KernelFamily.Calculus.hasFDerivAt_of_quadratic
      (K := 3 * (2 * Real.pi * (n * K₁)) ^ 2) fun s => ?_
    have e1 : IsMult (fun x => (Twist.e (∑ i, s i * φ i x) - 1 -
        2 * Real.pi * I * (∑ i, s i * φ i x : ℝ)) * Twist.e (ψ (a + j t) x))
        (E (a + j (t + s)) - E (a + j t) - dE (a + j t) s) := by
      refine isMult_congr (isMult_sub (isMult_sub (hE _) (hE _)) (isMult_mul (hΦ s) (hE _))) fun x => ?_
      rw [map_add, ← add_assoc, hadd (a + j t) s]
      ring
    refine norm_isMult_le e1 (by positivity) fun x => ?_
    rw [norm_mul, Twist.norm_e, mul_one]
    refine (norm_e_remainder _).trans ?_
    calc 3 * (2 * Real.pi * |∑ i, s i * φ i x|) ^ 2 ≤ 3 * (2 * Real.pi * (n * K₁ * ‖s‖)) ^ 2 := by
          have := hsumn s x
          gcongr
      _ = _ := by ring
  have hsm (a : 𝔞) (N : ℕ) : ContDiff ℝ N fun t => E (a + j t) := by
    induction N with
    | zero =>
      exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hD a t).continuousAt)
    | succ N ih =>
      rw [show ((N + 1 : ℕ) : WithTop ℕ∞) = (N : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiff_succ_iff_fderiv]
      refine ⟨fun t => (hD a t).differentiableAt, fun h => by simp at h, ?_⟩
      have e1 : fderiv ℝ (fun t => E (a + j t)) = fun t => (compBil ν).flip (E (a + j t)) ∘L Φ :=
        funext fun t => (hD a t).fderiv
      rw [e1]
      exact contDiff_flip_comp (compBil ν) Φ ih
  have c1 : 0 ≤ 2 * Real.pi * (n * K₁) := by positivity
  have c2 : 0 ≤ 2 * Real.pi * K₂ := by positivity
  have c3 : 0 ≤ 2 * Real.pi * (n * K₁) * (2 * Real.pi * K₂) := mul_nonneg c1 c2
  have pE (Θ : ℝ) (a : 𝔞) : (opSize ν w Θ).p 1 (E a) := opSize_mult_p (hE a) fun x => (Twist.norm_e _).le
  have pΦ (Θ : ℝ) (t : Fin n → ℝ) (ht : ∀ i, |t i| ≤ 1) :
      (opSize ν w Θ).p (2 * Real.pi * (n * K₁)) (Φ t) :=
    opSize_mult_p (hΦ t) fun x => by
      rw [hn]
      exact mul_le_mul_of_nonneg_left (hsum t ht x) (by positivity)
  have hdiff (Θ : ℝ) (a : 𝔞) (s : Fin n → ℝ) :
      (opSize ν w Θ).q s (2 * Real.pi * K₂) (E (a + j s) - E a) := by
    refine opSize_mult_q (isMult_sub (hE _) (hE _)) c2 fun y => ?_
    have e1 : Twist.e (ψ (a + j s) y) - Twist.e (ψ a y) =
        (Twist.e (∑ i, s i * φ i y) - 1) * Twist.e (ψ a y) := by rw [hadd]; ring
    rw [e1, norm_mul, Twist.norm_e, mul_one]
    refine (norm_e_sub_one_le _).trans ?_
    rw [mul_assoc _ K₂]
    exact mul_le_mul_of_nonneg_left (hq s y) (by positivity)
  refine ⟨E, dE, hE, fun Θ => ⟨fun a => ?_, fun a => contDiff_infty.2 (hsm a), fun a => ?_,
    fun a t ht => ?_, fun a t ht => ?_, fun a s _ => ?_, fun a s _ t ht => ?_⟩⟩
  · exact (opSize ν w Θ).p_mono (by linarith) (pE Θ a)
  · simpa using hD a 0
  · refine (opSize ν w Θ).p_mono (by linarith) (opSize_p_nonneg_mul c1 (pΦ Θ t ht) (pE Θ a))
  · refine (opSize ν w Θ).q_mono (K := 2 * Real.pi * K₂) (by linarith) ?_
    refine opSize_mult_q (isMult_mul (hΦ t) (hE a)) c2 fun y => ?_
    rw [norm_mul, Twist.norm_e, mul_one, hn, mul_assoc _ K₂]
    exact mul_le_mul_of_nonneg_left (hq t y) (by positivity)
  · exact (opSize ν w Θ).q_mono (by linarith) (hdiff Θ a s)
  · have e1 : dE (a + j s) t - dE a t = Φ t ∘L (E (a + j s) - E a) := by
      rw [hdE, hdE, ContinuousLinearMap.comp_sub]
    rw [e1]
    exact (opSize ν w Θ).q_mono (by linarith) (opSize_mul_q c1 (pΦ Θ t ht) (hdiff Θ a s))

end phases

end LocalHam

end LaughlinBerry

/-! ## The projections to the lowest level as a family -/

namespace LaughlinBerry

namespace LocalHam

section projections

open KernelFamily

variable {n : ℕ} {𝔞 : Type} [AddCommGroup 𝔞] (j : (Fin n → ℝ) →+ 𝔞)
  {X : Type} [MeasurableSpace X] {ν : Measure X} {d : DistFun X} {e₁ : ℝ}
  {w : Strength (Fin n → ℝ) d e₁}

/-- The projections and solution operators have the rates `Θ + 3 e₁`; then the projections are a family
with the rate `Θ`. -/
theorem proj_fam {B S : 𝔞 → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}
    {β : (Fin n → ℝ) →L[ℝ] Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {C C' : ℝ}
    (h : ∀ a, KernelFamily (fun t => B (a + j t)) (fun t => S (a + j t)) β C') {Θ Kb Kq : ℝ} (he : 0 ≤ e₁)
    (hC : 0 ≤ C) (hKb : 0 ≤ Kb) (hKq : 0 ≤ Kq)
    (hB : ∀ a, (opSize ν w (Θ + e₁ + e₁ + e₁)).p C (B a))
    (hS : ∀ a, (opSize ν w (Θ + e₁ + e₁ + e₁)).p C (S a))
    (hβ : ∀ Θ, ∀ t : Fin n → ℝ, (∀ i, |t i| ≤ 1) → (opSize ν w Θ).p Kb (β t))
    (hβq : ∀ Θ, ∀ t : Fin n → ℝ, (opSize ν w Θ).q t Kq (β t)) :
    ∃ dB, Fam j {t | ∀ i, |t i| ≤ 1} (opSize ν w Θ)
      (C + 2 * (C * Kb * C) + 2 * (C * Kq * C) +
        2 * ((C * Kq * C + 2 * (C * Kq * C) * C) * (Kb * C) + C * Kb * (2 * (C * Kq * C)))) B dB := by
  have q0 : 0 ≤ C * Kq * C := by positivity
  have b0 : 0 ≤ C * Kb * C := by positivity
  let dB (a : 𝔞) : (Fin n → ℝ) →L[ℝ] Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
    Calculus.sandwich β (S a) (B a) + Calculus.adj _ ∘L Calculus.sandwich β (S a) (B a)
  have hdB (a : 𝔞) (t : Fin n → ℝ) : dB a t =
      S a ∘L β t ∘L B a + ContinuousLinearMap.adjoint (S a ∘L β t ∘L B a) := rfl
  have r1 : Θ ≤ Θ + e₁ := by linarith
  have r2 : Θ + e₁ ≤ Θ + e₁ + e₁ := by linarith
  have r3 : Θ + e₁ + e₁ ≤ Θ + e₁ + e₁ + e₁ := by linarith
  -- a source between two operators, at the rates up to `Θ + e₁`
  have hsrc (S' B' : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (hS' : (opSize ν w (Θ + e₁ + e₁ + e₁)).p C S')
      (hB' : (opSize ν w (Θ + e₁ + e₁ + e₁)).p C B') (t : Fin n → ℝ) :
      (opSize ν w (Θ + e₁ + e₁)).q t (C * Kq * C) (S' ∘L β t ∘L B') := by
    have h1 := opSize_mul_q hC (opSize_p_rate r3 hS') (hβq (Θ + e₁ + e₁) t)
    rw [← ContinuousLinearMap.comp_assoc]
    exact opSize_q_mul he (by positivity) h1 hB'
  have hdiffB (a : 𝔞) (s : Fin n → ℝ) :
      (opSize ν w (Θ + e₁)).q s (2 * (C * Kq * C)) (B (a + j s) - B a) := by
    have h1 := (h a).B_sub 0 s
    simp only [map_zero, add_zero, sub_zero] at h1
    rw [h1, two_mul]
    exact (opSize ν w (Θ + e₁)).q_add (opSize_q_rate r2 (hsrc _ _ (hS a) (hB _) s))
      (opSize_q_adjoint he (hsrc _ _ (hS _) (hB a) s))
  have hdiffS (a : 𝔞) (s : Fin n → ℝ) :
      (opSize ν w (Θ + e₁)).q s (C * Kq * C + 2 * (C * Kq * C) * C) (S (a + j s) - S a) := by
    have h1 := Calculus.R_sub (h a) 0 s
    simp only [map_zero, add_zero, sub_zero] at h1
    rw [h1, sub_eq_add_neg]
    exact (opSize ν w (Θ + e₁)).q_add (opSize_q_rate r2 (hsrc _ _ (hS a) (hS _) s))
      ((opSize ν w (Θ + e₁)).q_neg (opSize_q_mul he (by positivity) (hdiffB a s)
        (opSize_p_rate r3 (hS _))))
  have hp3 (a : 𝔞) (t : Fin n → ℝ) (ht : ∀ i, |t i| ≤ 1) :
      (opSize ν w Θ).p (C * Kb * C) (S a ∘L β t ∘L B a) := by
    have r4 : Θ ≤ Θ + e₁ + e₁ + e₁ := by linarith
    rw [← ContinuousLinearMap.comp_assoc]
    exact opSize_p_nonneg_mul (by positivity)
      (opSize_p_nonneg_mul hC (opSize_p_rate r4 (hS a)) (hβ Θ t ht)) (opSize_p_rate r4 (hB a))
  have hdd (a : 𝔞) (s t : Fin n → ℝ) (ht : ∀ i, |t i| ≤ 1) : (opSize ν w (Θ + e₁)).q s
      ((C * Kq * C + 2 * (C * Kq * C) * C) * (Kb * C) + C * Kb * (2 * (C * Kq * C)))
      (S (a + j s) ∘L β t ∘L B (a + j s) - S a ∘L β t ∘L B a) := by
    have e1 : S (a + j s) ∘L β t ∘L B (a + j s) - S a ∘L β t ∘L B a =
        (S (a + j s) - S a) ∘L (β t ∘L B (a + j s)) + (S a ∘L β t) ∘L (B (a + j s) - B a) := by
      ext1 f
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
      abel
    rw [e1]
    refine (opSize ν w (Θ + e₁)).q_add (opSize_q_mul he (by positivity) (hdiffS a s)
      (opSize_p_nonneg_mul hKb (hβ _ t ht) (opSize_p_rate r3 (hB _)))) ?_
    exact opSize_mul_q (by positivity)
      (opSize_p_nonneg_mul hC (opSize_p_rate (r2.trans r3) (hS a)) (hβ _ t ht)) (hdiffB a s)
  have t0 : 0 ≤ (C * Kq * C + 2 * (C * Kq * C) * C) * (Kb * C) + C * Kb * (2 * (C * Kq * C)) := by
    positivity
  refine ⟨dB, fun a => ?_, fun a => (h a).contDiff.1, fun a => ?_, fun a t ht => ?_, fun a t ht => ?_,
    fun a s _ => ?_, fun a s _ t ht => ?_⟩
  · refine (opSize ν w Θ).p_mono (by linarith) (opSize_p_rate (r1.trans (r2.trans r3)) (hB a))
  · refine (Calculus.hasFDerivAt_derivB (h a) 0).congr_fderiv ?_
    simp only [Calculus.derivB, map_zero, add_zero]
    rfl
  · rw [hdB]
    refine (opSize ν w Θ).p_mono ?_ ((opSize ν w Θ).p_add (hp3 a t ht) (opSize_p_adjoint (hp3 a t ht)))
    linarith
  · rw [hdB]
    refine (opSize ν w Θ).q_mono ?_ ((opSize ν w Θ).q_add
      (opSize_q_rate (r1.trans r2) (hsrc _ _ (hS a) (hB a) t))
      (opSize_q_adjoint he (opSize_q_rate r2 (hsrc _ _ (hS a) (hB a) t))))
    linarith
  · exact (opSize ν w Θ).q_mono (by linarith) (opSize_q_rate r1 (hdiffB a s))
  · have e1 : dB (a + j s) t - dB a t = (S (a + j s) ∘L β t ∘L B (a + j s) - S a ∘L β t ∘L B a) +
        ContinuousLinearMap.adjoint (S (a + j s) ∘L β t ∘L B (a + j s) - S a ∘L β t ∘L B a) := by
      rw [hdB, hdB, map_sub]
      abel
    rw [e1]
    refine (opSize ν w Θ).q_mono ?_ ((opSize ν w Θ).q_add (opSize_q_rate r1 (hdd a s t ht))
      (opSize_q_adjoint he (hdd a s t ht)))
    linarith

end projections

end LocalHam

end LaughlinBerry

/-! ## The moving pin, with the points near its centre -/

namespace LaughlinBerry

namespace LocalHam

/-- **The kernel of a moving pin**, with a linear bound for the coordinates of the points near the centre. -/
theorem exists_pinKernel (F2 : DbarL2Estimate) (A : ℝ) (k : ℕ) : ∃ C c ρ L₀ c₁ : ℝ, 0 < C ∧ 0 < c ∧
    1 ≤ ρ ∧ 1 ≤ L₀ ∧ 0 < c₁ ∧ ∀ (R : RefSurface) (M : MagLine R A), L₀ ≤ M.L → ∀ (Z : R.X →₀ ℕ),
    Z.degree = k → ∀ y₀ : R.X, ∃ (χ : OpenPartialHomeomorph R.X ℂ) (ℓ : ℂ → M.Space),
      HolChart χ ∧ y₀ ∈ χ.source ∧ M.L ^ 2 = M.L ^ 2 * M.h.dens χ (χ y₀) / 2 ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) 1, χ y₀ + ζ / M.L ∈ χ.target) ∧
      (∀ y, M.dist.r y₀ y ≤ c₁ → ∃ ζ ∈ Metric.ball (0 : ℂ) 1, ‖ζ‖ ≤ C * M.dist.r y₀ y ∧
        χ.symm (χ y₀ + ζ / M.L) = y) ∧
      ContDiffOn ℝ ∞ ℓ (Metric.ball 0 1) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖ℓ ζ‖ ≤ C ∧ ‖fderiv ℝ ℓ ζ‖ ≤ C ∧
        ∀ᵐ x ∂M.ν, ρ < M.dist.r y₀ x → ℓ ζ x = 0) ∧
      ∀ (a : closedForms R.X) (ψ : R.X → ℝ) (v : ℂ → M.Space) (B B' : M.Space →L[ℂ] M.Space),
        M.PrimNear a y₀ ρ ψ → (∀ ζ, IsPhase ψ (ℓ ζ) (v ζ)) → M.IsProjVan a Z B →
        ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
          M.IsProjVan a (Z + Finsupp.single (χ.symm (χ y₀ + ζ / M.L)) 1) B' →
          c ≤ ‖B (v ζ)‖ ∧ B' = B - lineProj (B (v ζ)) := by
  classical
  obtain ⟨C₁, hC₁, Hdist⟩ := dist_pt_le A
  obtain ⟨Cg, hCg, Hgrow⟩ := growth_geom A
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkap := PinVec.one_le_kap A
  have hkap0 : 0 < PinVec.kap A := by linarith
  set R₀ : ℝ := k + 4 with hR₀
  have hR₀0 : 0 < R₀ := by linarith
  set ρ : ℝ := max 1 (C₁ * R₀) with hρ
  have hρ1 : 1 ≤ ρ := le_max_left _ _
  set G : ℝ := Cg * (1 + ρ) ^ 2 with hG
  set b : ℝ := (1 / 4) ^ k with hb
  have hb0 : 0 < b := by positivity
  set Bq : ℝ := (2 * k + 6) ^ k with hBq
  have hBq0 : 0 < Bq := by positivity
  set Ck : ℝ := 28 * (PinVec.kerBound R₀ b * √G) with hCk
  set R' : ℝ := PinVec.kap A * (C₁ * R₀) with hR'
  have hR'0 : 0 < R' := by positivity
  set ρ' : ℝ := 1 / 16 / PinVec.kap A with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  obtain ⟨Lf, δf, hLf, hδf, Hf⟩ := PinVec.exists_frames A hR₀0 (δ := 1 / 4) (by norm_num)
  obtain ⟨Lp, c₀, hLp, hc₀, Hp⟩ := PinVec.exists_vanishing_peak F2 A k hR'0 hρ'0
  set K : ℝ := PinVec.cmpConst R' c₀ Bq with hK
  have hK0 : 0 < K := by
    rw [hK, PinVec.cmpConst]
    positivity
  set K' : ℝ := √(2 * Real.exp 1) * K with hK'
  have hK'0 : 0 < K' := by positivity
  set C : ℝ := max (PinVec.kap A) (max ρ Ck) with hC
  have hCk : PinVec.kap A ≤ C := le_max_left _ _
  have hC1 : 1 ≤ C := hkap.trans hCk
  have hCρ : ρ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCCk : Ck ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, K'⁻¹, ρ, max Lf Lp, 1 / (2 * PinVec.kap A), by linarith, inv_pos.2 hK'0, hρ1,
    hLf.trans (le_max_left _ _), by positivity, ?_⟩
  intro R M hML Z hZ y₀
  have hL0 := M.L_pos
  have hL1 : 1 ≤ M.L := hLf.trans ((le_max_left _ _).trans hML)
  have hcurv : M.w.CurvIn (M.h.scale (M.L ^ 2) (pow_pos M.L_pos 2)) (1 - δf) (1 + δf) :=
    Reduced.curvIn_wider (by linarith) (by linarith) M.curv
  have HF := Hf R M ((le_max_left _ _).trans hML) M.E M.w hcurv
  obtain ⟨P, HP⟩ := HF y₀
  obtain ⟨r₀, q, hr₀, hr₀k, hqd, hqb, hqo, haway⟩ := PinVec.exists_pins P hR₀ hZ
  have hr₀R : r₀ + 1 / 2 ≤ R₀ := by linarith
  have hdist {ζ : ℂ} (hζ : ‖ζ‖ < R₀) : M.dist.r y₀ (P.pt ζ) ≤ C₁ * ‖ζ‖ := by
    have h1 := Hdist R.X M.h M.area M.geom M.L hL0 M.E M.w 1 R₀ (1 / 4) y₀ P (by norm_num) 0 ζ
      (by rw [norm_zero]; exact hR₀0) hζ
    rw [PinVec.pt_zero P, zero_sub, norm_neg] at h1
    exact h1
  have hdistR {ζ : ℂ} (hζ : ‖ζ‖ < R₀) : M.dist.r y₀ (P.pt ζ) ≤ C₁ * R₀ :=
    (hdist hζ).trans (mul_le_mul_of_nonneg_left hζ.le hC₁.le)
  have hdistρ {ζ : ℂ} (hζ : ‖ζ‖ < R₀) : M.dist.r y₀ (P.pt ζ) ≤ ρ :=
    (hdistR hζ).trans (le_max_right _ _)
  have hdiscρ : ∀ x ∈ P.disc, M.dist.r y₀ x ≤ ρ := fun x hx => by
    have h1 := hdistρ (P.norm_phys hx)
    rwa [P.pt_phys hx] at h1
  have hvol : M.ν.real {x | M.dist.r y₀ x ≤ ρ} ≤ G := by
    have h1 := Hgrow R.X M.h M.area M.isArea M.geom M.L hL1 y₀ ρ (by linarith)
    rw [← M.ν_eq] at h1
    exact h1
  obtain ⟨ℓ, hℓs, hℓ⟩ := PinVec.exists_kernel P le_rfl hr₀ hqd.continuous hb0
    (fun ζ hζ => (hqb ζ hζ).1) hdiscρ hvol
  obtain ⟨χ, hχ, hχy, hχd, hχpt⟩ := PinVec.exists_scaledChart P hL0
  have hunit {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) : ‖ζ‖ < R₀ := by
    have := mem_ball_zero_iff.1 hζ
    linarith
  refine ⟨χ, ℓ, hχ, hχy, hχd, fun ζ hζ => (hχpt ζ (hunit hζ)).1, fun y hy => ?_, hℓs,
    fun ζ hζ => ?_, ?_⟩
  · by_cases h0 : y₀ = y
    · subst h0
      refine ⟨0, Metric.mem_ball_self one_pos, ?_, ?_⟩
      · rw [norm_zero]
        exact mul_nonneg (by linarith) (M.dist.nonneg _ _)
      · rw [zero_div, add_zero, χ.left_inv hχy]
    · have hd : 0 < M.dist.r y₀ y :=
        mul_pos hL0 (Real.sqrt_pos.2 (SurfNet.D_pos M.geom h0))
      have h1 : PinVec.kap A * M.dist.r y₀ y ≤ 1 / 2 := by
        have h2 := mul_le_mul_of_nonneg_left hy hkap0.le
        refine h2.trans (le_of_eq ?_)
        field_simp
      obtain ⟨ζ, hζ, hζy⟩ := HP (PinVec.kap A * M.dist.r y₀ y) (by positivity) (by linarith) y
        (by rw [mul_div_cancel_left₀ _ hkap0.ne'])
      have hζ1 : ζ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
      refine ⟨ζ, hζ1, hζ.le.trans (mul_le_mul_of_nonneg_right hCk hd.le), ?_⟩
      rw [(hχpt ζ (hunit hζ1)).2, hζy]
  · obtain ⟨h1, h2, h3⟩ := hℓ ζ hζ
    refine ⟨h1.trans hCCk, h2.trans hCCk, ?_⟩
    filter_upwards [h3] with x hx hxρ
    have h4 : PinVec.tent r₀ ‖PinVec.coord P x‖ = 0 := by
      by_contra h5
      exact absurd (hdiscρ x (PinVec.mem_of_tent hr₀ h5).1) (not_le.2 hxρ)
    rw [hx, PinVec.ker_zero h4, zero_mul, map_zero]
  · intro a ψ v B B' hψ hv hB ζ hζ hB'
    rw [(hχpt ζ (hunit hζ)).2] at hB'
    have hζ1 := mem_ball_zero_iff.1 hζ
    obtain ⟨-, V, hV, hVρ, hψV⟩ := PinVec.prim_of_primNear hψ
    have hrV (w : ℂ) (hw : ‖w‖ < r₀ + 1 / 2) : P.pt w ∈ V := hVρ _ (hdistρ (hw.trans_le hr₀R))
    have hq0 (w : ℂ) (hw : |‖w‖ - r₀| < 1 / 4) : q w ≠ 0 := by
      rw [← norm_pos_iff]
      exact hb0.trans_le (hqb w hw).1
    have hstep {f : M.Space} {s : M.E.ι → R.X → ℂ} (hf : M.Rep a f s)
        (hsZ : ∀ p, M.VanishTo s p (Z p)) :=
      PinVec.pin_step P le_rfl hr₀ hr₀R hqd hq0 hqo hV hψV hrV hζ1 (hℓ ζ hζ).2.2 (hv ζ) hf hsZ
    have hζr : ‖ζ‖ < r₀ + 1 / 2 := by linarith
    constructor
    · -- the lower bound
      obtain ⟨E', w', P', t, s, hP', hs, hord, hle, hlow, hpos, hint⟩ :=
        Hp R M ((le_max_right _ _).trans hML) a Z hZ y₀ (P.pt ζ)
      obtain ⟨f, hf, hfn⟩ := PinVec.exists_rep M.toLineData hs
      have hsZ (p : R.X) : M.VanishTo s p (Z p) := (hord p 0).2 (by simp)
      obtain ⟨N, hN, hNq, hNo, hNv⟩ := hstep hf hsZ
      have hdisc (w : ℂ) (hw : ‖w‖ < R₀) : P.pt w ∈ P'.disc := by
        have h1 : M.dist.r y₀ (P.pt w) ≤ R' / PinVec.kap A := by
          rw [hR', mul_div_cancel_left₀ _ hkap0.ne']
          exact hdistR hw
        obtain ⟨y, hy, hyw⟩ := hP' _ h1
        rw [← hyw]
        exact P'.pt_disc hy
      have hann (w : ℂ) (hw : |‖w‖ - r₀| < 1 / 4) :
          c₀ * w'.nsq t.val (P.pt w) ≤ M.w.nsq s (P.pt w) := by
        refine hlow _ fun p hp => ?_
        by_contra h1
        have hw2 := (abs_lt.1 hw).2
        obtain ⟨P'', hP''⟩ := HF (P.pt w)
        obtain ⟨y, hy, hyp⟩ := PinVec.near_of_dist M.geom (pow_pos hL0 2) P le_rfl
          (by linarith : ‖w‖ + 1 / 4 < R₀) P'' hP'' (p := p) (not_le.1 h1)
        have h2 := abs_norm_sub_norm_le y w
        have hyR : ‖y‖ < R₀ := by linarith [(abs_le.1 (h2.trans hy)).2]
        have h3 := haway y hyR (by rw [hyp]; exact hp)
        have h4 : |‖y‖ - r₀| ≤ |‖y‖ - ‖w‖| + |‖w‖ - r₀| := abs_sub_le _ _ _
        linarith
      have h1 := PinVec.quot_lower P le_rfl hr₀ hr₀R hBq0.le (fun w hw => (hqb w hw).2) hN hNq hNo P' t
        hdisc hord hc₀ hann hζ1
      have h2 : ‖f‖ ≤ K' * ‖N ζ‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        have h3 : ∫ x, M.w.nsq s x ∂M.ν ≤ ∫ x, w'.nsq t.val x ∂M.ν :=
          integral_mono (HolLine.integrable_nsq M.w M.ν hs.1) (HolLine.integrable_nsq w' M.ν t.hol.1) hle
        rw [hfn, hK', mul_assoc, mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      have hN0 : 0 < ‖N ζ‖ := by
        rw [norm_pos_iff]
        intro h0
        rw [h0, norm_zero, mul_zero] at h1
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h1
        linarith
      have hBf : B f = f := (hB.2 f).1 ((M.toLineData.mem_Uvan_iff a Z f).2 ⟨s, hf, hsZ⟩)
      have h3 : ‖N ζ‖ ≤ ‖B (v ζ)‖ * ‖f‖ := by
        rw [← hNv, ← hBf, ← PinVec.proj_symm hB.1, hBf]
        exact norm_inner_le_norm _ _
      have h4 : ‖N ζ‖ ≤ ‖B (v ζ)‖ * K' * ‖N ζ‖ := by
        rw [mul_assoc]
        exact h3.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      have h5 : 1 ≤ ‖B (v ζ)‖ * K' := by
        by_contra h6
        nlinarith [not_le.1 h6]
      rw [inv_le_iff_one_le_mul₀ hK'0]
      exact h5
    · -- the projection
      refine PinVec.proj_step hB hB' fun f s hf hsZ => ?_
      obtain ⟨N, hN, -, hNo, hNv⟩ := hstep hf hsZ
      rw [hNv, hNo ζ hζr 1, Nat.cast_one, Order.one_le_iff_ne_zero]
      exact (hN.analyticAt (Metric.isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 hζr))).analyticOrderAt_ne_zero.symm

end LocalHam

end LaughlinBerry

/-! ## The energy of a cell as a family -/

namespace LaughlinBerry

namespace LocalHam

section multilinear

variable {P V V' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']

theorem multi_smooth (m : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => V) V') {f : P → V}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun t => m fun _ => f t :=
  m.contDiff.comp (contDiff_pi.2 fun _ => hf)

theorem multi_deriv (m : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => V) V') {f : P → V} {v : V}
    {f' : P →L[ℝ] V} (hf : HasFDerivAt f f' 0) (hv : f 0 = v) :
    HasFDerivAt (fun t => m fun _ => f t) (m.linearDeriv (fun _ => v) ∘L
      ContinuousLinearMap.pi fun _ => f') 0 := by
  subst hv
  exact (m.hasFDerivAt (fun _ => f 0)).comp 0 (hasFDerivAt_pi.2 fun _ => hf)

end multilinear

section energy

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {𝔞 : Type} [AddCommGroup 𝔞]
  {j : P →+ 𝔞} {U : Set P}
  {X : Type} [MeasurableSpace X] {ν : Measure X} {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep (Lp ℂ 2 ν) F}
  {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
  {τ₀ τ₁ : Y → Lp ℂ 2 ν} {B : ℝ}

/-- **The quartic term as a family.** -/
theorem quart_fam {S : Size P (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)} {S' : Size P (F →L[ℂ] F)} {K : ℝ}
    {D : 𝔞 → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {dD : 𝔞 → P →L[ℝ] Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}
    (h : Fam j U S K D dD) (h₀ : BddVec τ₀ B) (h₁ : BddVec τ₁ B) {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ D₁ D₂ D₃ D₄, S.p K D₁ → S.p K D₂ → S.p K D₃ → S.p K D₄ →
      S'.p c (quart W μ τ₀ τ₁ D₁ D₂ D₃ D₄))
    (hq1 : ∀ s D₁ D₂ D₃ D₄, S.q s K D₁ → S.p K D₂ → S.p K D₃ → S.p K D₄ →
      S'.q s c (quart W μ τ₀ τ₁ D₁ D₂ D₃ D₄))
    (hq2 : ∀ s D₁ D₂ D₃ D₄, S.p K D₁ → S.q s K D₂ → S.p K D₃ → S.p K D₄ →
      S'.q s c (quart W μ τ₀ τ₁ D₁ D₂ D₃ D₄))
    (hq3 : ∀ s D₁ D₂ D₃ D₄, S.p K D₁ → S.p K D₂ → S.q s K D₃ → S.p K D₄ →
      S'.q s c (quart W μ τ₀ τ₁ D₁ D₂ D₃ D₄))
    (hq4 : ∀ s D₁ D₂ D₃ D₄, S.p K D₁ → S.p K D₂ → S.p K D₃ → S.q s K D₄ →
      S'.q s c (quart W μ τ₀ τ₁ D₁ D₂ D₃ D₄)) :
    ∃ dH, Fam j U S' (16 * c) (fun a => quart W μ τ₀ τ₁ (D a) (D a) (D a) (D a)) dH := by
  let dH (a : 𝔞) : P →L[ℝ] F →L[ℂ] F :=
    ((quartMul (W := W) (μ := μ) h₀ h₁).linearDeriv fun _ => D a) ∘L
      ContinuousLinearMap.pi fun _ => dD a
  have hdH (a : 𝔞) (t : P) : dH a t = quart W μ τ₀ τ₁ (dD a t) (D a) (D a) (D a) +
      quart W μ τ₀ τ₁ (D a) (dD a t) (D a) (D a) + quart W μ τ₀ τ₁ (D a) (D a) (dD a t) (D a) +
        quart W μ τ₀ τ₁ (D a) (D a) (D a) (dD a t) := quartMul_deriv h₀ h₁ (D a) (dD a t)
  -- the difference of two terms
  have hd (s : P) (A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (a1 : S.p K A₁) (a2 : S.p K A₂)
      (a3 : S.p K A₃) (a4 : S.p K A₄) (b1 : S.p K B₁) (b2 : S.p K B₂) (b3 : S.p K B₃)
      (d1 : S.q s K (A₁ - B₁)) (d2 : S.q s K (A₂ - B₂)) (d3 : S.q s K (A₃ - B₃))
      (d4 : S.q s K (A₄ - B₄)) :
      S'.q s (c + c + c + c) (quart W μ τ₀ τ₁ A₁ A₂ A₃ A₄ - quart W μ τ₀ τ₁ B₁ B₂ B₃ B₄) := by
    rw [quart_sub h₀ h₁]
    exact S'.q_add (S'.q_add (S'.q_add (hq1 s _ _ _ _ d1 a2 a3 a4) (hq2 s _ _ _ _ b1 d2 a3 a4))
      (hq3 s _ _ _ _ b1 b2 d3 a4)) (hq4 s _ _ _ _ b1 b2 b3 d4)
  refine ⟨dH, fun a => ?_, fun a => ?_, fun a => ?_, fun a t ht => ?_, fun a t ht => ?_,
    fun a s hs => ?_, fun a s hs t ht => ?_⟩
  · have b := h.bd a
    exact S'.p_mono (by linarith) (hp _ _ _ _ b b b b)
  · exact multi_smooth (quartMul (W := W) (μ := μ) h₀ h₁) (h.smooth a)
  · exact multi_deriv (quartMul (W := W) (μ := μ) h₀ h₁) (h.deriv a) (by rw [map_zero, add_zero])
  · rw [hdH]
    have b := h.bd a
    have b' := h.dp a t ht
    exact S'.p_mono (by linarith) (S'.p_add (S'.p_add (S'.p_add (hp _ _ _ _ b' b b b)
      (hp _ _ _ _ b b' b b)) (hp _ _ _ _ b b b' b)) (hp _ _ _ _ b b b b'))
  · rw [hdH]
    have b := h.bd a
    have b' := h.dq a t ht
    exact S'.q_mono (by linarith) (S'.q_add (S'.q_add (S'.q_add (hq1 _ _ _ _ _ b' b b b)
      (hq2 _ _ _ _ _ b b' b b)) (hq3 _ _ _ _ _ b b b' b)) (hq4 _ _ _ _ _ b b b b'))
  · have b := h.bd a
    have b2 := h.bd (a + j s)
    have e := h.diff a s hs
    exact S'.q_mono (by linarith) (hd s _ _ _ _ _ _ _ _ b2 b2 b2 b2 b b b e e e e)
  · have b := h.bd a
    have b2 := h.bd (a + j s)
    have e := h.diff a s hs
    have c1 := h.dp a t ht
    have c2 := h.dp (a + j s) t ht
    have e' := h.ddiff a s hs t ht
    rw [hdH, hdH, add_sub_add_comm, add_sub_add_comm, add_sub_add_comm]
    refine S'.q_mono (by linarith) (S'.q_add (S'.q_add (S'.q_add
      (hd s _ _ _ _ _ _ _ _ c2 b2 b2 b2 c1 b b e' e e e)
      (hd s _ _ _ _ _ _ _ _ b2 c2 b2 b2 b c1 b e e' e e))
      (hd s _ _ _ _ _ _ _ _ b2 b2 c2 b2 b b c1 e e e' e))
      (hd s _ _ _ _ _ _ _ _ b2 b2 b2 c2 b b b e e e e'))

/-- **The quadratic term as a family.** -/
theorem quadr_fam {S : Size P (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)} {S' : Size P (F →L[ℂ] F)} {K : ℝ}
    {D : 𝔞 → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {dD : 𝔞 → P →L[ℝ] Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}
    (h : Fam j U S K D dD) (hK : 0 ≤ K) (h₀ : BddVec τ₀ B) {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ D₁ D₂, S.p K D₁ → S.p K D₂ → S'.p (c * (K * K)) (quadr W μ τ₀ D₁ D₂))
    (hq1 : ∀ s D₁ D₂, S.q s K D₁ → S.p K D₂ → S'.q s (c * (K * K)) (quadr W μ τ₀ D₁ D₂))
    (hq2 : ∀ s D₁ D₂, S.p K D₁ → S.q s K D₂ → S'.q s (c * (K * K)) (quadr W μ τ₀ D₁ D₂)) :
    ∃ dH, Fam j U S' (4 * (c * (K * K))) (fun a => quadr W μ τ₀ (D a) (D a)) dH :=
  ⟨_, h.bil h hK hK (quadrBil (W := W) (μ := μ) h₀) hc hp hq1 hq2⟩

end energy

end LocalHam

end LaughlinBerry

/-! ## The vectors of the pins as families -/

namespace LaughlinBerry

namespace LocalHam

section pins

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {𝔞 : Type} [AddCommGroup 𝔞]
  {j : P →+ 𝔞} {U : Set P} {X : Type} [MeasurableSpace X] {ν : Measure X} {d : DistFun X} {e₁ : ℝ}
  {w : Strength P d e₁} {Θ : ℝ} {z : X}

/-- The sizes of numbers near `z`. -/
abbrev scz (w : Strength P d e₁) (z : X) : Size P ℝ := scSize (fun s => w.w s z) fun s => w.nonneg s z

theorem apply_fam {K : ℝ} {T : 𝔞 → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {dT : 𝔞 → P →L[ℝ] Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}
    (h : Fam j U (opSize ν w Θ) K T dT) (hK : 0 ≤ K) (hΘ : 0 ≤ Θ) (he : 0 ≤ e₁) {ℓ : Lp ℂ 2 ν}
    {ρ B : ℝ} (hρ : 0 ≤ ρ) (hℓ : ∀ᵐ y ∂ν, ρ < d.r z y → ℓ y = 0) (hB : ‖ℓ‖ ≤ B) :
    Fam j U (vcSize ν w Θ z) (Real.exp ((Θ + e₁) * (1 + ρ)) * B * K) (fun a => T a ℓ)
      fun a => evalAt ν ℓ ∘L dT a :=
  h.map (evalAt ν ℓ) (fun _ hv => opSize_apply_p hK hΘ hv hρ he hℓ hB)
    fun _ _ hv => opSize_apply_q hK hΘ hv he hℓ hB

theorem mul_le_one_mul {a b c d : ℝ} (h1 : a ≤ c) (h2 : b ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b ≤ 1 * (c * d) := by
  rw [one_mul]; exact mul_le_mul h1 h2 hb hc

theorem inner_fam {K K' : ℝ} {u v : 𝔞 → Lp ℂ 2 ν} {du dv : 𝔞 → P →L[ℝ] Lp ℂ 2 ν}
    (hu : Fam j U (vcSize ν w Θ z) K u du) (hv : Fam j U (vcSize ν w Θ z) K' v dv) (hK : 0 ≤ K)
    (hK' : 0 ≤ K') (hΘ : 0 ≤ Θ) :
    ∃ dq, Fam j U (scz w z) (4 * (1 * (K * K'))) (fun a => innerBil ν (u a) (v a)) dq := by
  have h1 (u v : Lp ℂ 2 ν) : |innerBil ν u v| ≤ ‖Tame.W ν d Θ z u‖ * ‖Tame.W ν d Θ z v‖ := by
    rw [innerBil_apply]
    exact (abs_re_le_norm _).trans ((norm_inner_le_norm u v).trans
      (mul_le_mul (norm_le_W hΘ z u) (norm_le_W hΘ z v) (norm_nonneg _) (norm_nonneg _)))
  refine ⟨_, hu.bil hv hK hK' (innerBil ν) zero_le_one (fun u v h h' => ?_) (fun s u v h h' => ?_)
    fun s u v h h' => ?_⟩
  · exact (h1 u v).trans (mul_le_one_mul h h' (norm_nonneg _) hK)
  · refine (h1 u v).trans ((mul_le_mul h h' (norm_nonneg _) (mul_nonneg hK (w.nonneg s z))).trans_eq ?_)
    ring
  · refine (h1 u v).trans ((mul_le_mul h h' (norm_nonneg _) hK).trans_eq ?_)
    ring

theorem norm_W_real_smul (c : ℝ) (u : Lp ℂ 2 ν) :
    ‖Tame.W ν d Θ z (c • u)‖ = |c| * ‖Tame.W ν d Θ z u‖ := by
  rw [real_smul_eq, map_smul, norm_smul, norm_real, Real.norm_eq_abs]

theorem smul_fam {K K' : ℝ} {f : 𝔞 → ℝ} {u : 𝔞 → Lp ℂ 2 ν} {df : 𝔞 → P →L[ℝ] ℝ}
    {du : 𝔞 → P →L[ℝ] Lp ℂ 2 ν} (hf : Fam j U (scz w z) K f df)
    (hu : Fam j U (vcSize ν w Θ z) K' u du) (hK : 0 ≤ K) (hK' : 0 ≤ K') :
    ∃ dq, Fam j U (vcSize ν w Θ z) (4 * (1 * (K * K'))) (fun a => f a • u a) dq := by
  refine ⟨_, hf.bil hu hK hK' (smulBil ν) zero_le_one (fun c v h h' => ?_) (fun s c v h h' => ?_)
    fun s c v h h' => ?_⟩
  · exact (norm_W_real_smul c v).trans_le (mul_le_one_mul h h' (norm_nonneg _) hK)
  · refine (norm_W_real_smul c v).trans_le
      ((mul_le_mul h h' (norm_nonneg _) (mul_nonneg hK (w.nonneg s z))).trans_eq ?_)
    ring
  · refine (norm_W_real_smul c v).trans_le ((mul_le_mul h h' (norm_nonneg _) hK).trans_eq ?_)
    ring

theorem mul_fam {K K' : ℝ} {f g : 𝔞 → ℝ} {df dg : 𝔞 → P →L[ℝ] ℝ} (hf : Fam j U (scz w z) K f df)
    (hg : Fam j U (scz w z) K' g dg) (hK : 0 ≤ K) (hK' : 0 ≤ K') :
    ∃ dq, Fam j U (scz w z) (4 * (1 * (K * K'))) (fun a => f a * g a) dq := by
  refine ⟨_, hf.bil hg hK hK' (ContinuousLinearMap.mul ℝ ℝ) zero_le_one (fun c v h h' => ?_)
    (fun s c v h h' => ?_) fun s c v h h' => ?_⟩
  · exact (abs_mul c v).trans_le (mul_le_one_mul h h' (abs_nonneg _) hK)
  · refine (abs_mul c v).trans_le
      ((mul_le_mul h h' (abs_nonneg _) (mul_nonneg hK (w.nonneg s z))).trans_eq ?_)
    ring
  · refine (abs_mul c v).trans_le ((mul_le_mul h h' (abs_nonneg _) hK).trans_eq ?_)
    ring

/-- The projection to a line, seen from another point. -/
theorem rank_aux {θ θ' : ℝ} (hθ : |θ| ≤ Θ) (hθ' : |θ'| ≤ Θ) (x : X) (u v f : Lp ℂ 2 ν) :
    ‖Tame.W ν d θ x (rankBil ν u v f)‖ ≤ ‖Tame.W ν d Θ z u‖ * ‖Tame.W ν d Θ z v‖ *
      Real.exp ((θ - θ') * rt d x z) * ‖Tame.W ν d θ' x f‖ := by
  rw [rankBil_apply, map_smul, norm_smul]
  have h1 := inner_W_le (d := d) θ' x v f
  have h2 := norm_W_center (ν := ν) (d := d) hθ x z u
  have h3 := norm_W_center (ν := ν) (d := d) (Θ := Θ) (θ := -θ') (by rwa [abs_neg]) x z v
  have h4 : Real.exp ((θ - θ') * rt d x z) = Real.exp (θ * rt d x z) * Real.exp (-θ' * rt d x z) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖⟪v, f⟫_ℂ‖ * ‖Tame.W ν d θ x u‖
      ≤ (Real.exp (-θ' * rt d x z) * ‖Tame.W ν d Θ z v‖ * ‖Tame.W ν d θ' x f‖) *
          (Real.exp (θ * rt d x z) * ‖Tame.W ν d Θ z u‖) :=
        mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))) h2 (norm_nonneg _)
          (by positivity)
    _ = _ := by rw [h4]; ring

theorem rank_fam {K K' : ℝ} {u v : 𝔞 → Lp ℂ 2 ν} {du dv : 𝔞 → P →L[ℝ] Lp ℂ 2 ν}
    (hu : Fam j U (vcSize ν w (Θ + e₁) z) K u du) (hv : Fam j U (vcSize ν w (Θ + e₁) z) K' v dv)
    (hK : 0 ≤ K) (hK' : 0 ≤ K') (he : 0 ≤ e₁) :
    ∃ dq, Fam j U (opSize ν w Θ) (4 * (1 * (K * K'))) (fun a => rankBil ν (u a) (v a)) dq := by
  have hq (s : P) (u v : Lp ℂ 2 ν)
      (h : ‖Tame.W ν d (Θ + e₁) z u‖ * ‖Tame.W ν d (Θ + e₁) z v‖ ≤ K * K' * w.w s z) :
      (opSize ν w Θ).q s (1 * (K * K')) (rankBil ν u v) := by
    intro θ hθ x f
    refine (rank_aux (z := z) (hθ.trans (by linarith)) (abs_add_rate he hθ) x u v f).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [show (θ - (θ + e₁)) * rt d x z = -(e₁ * rt d x z) by ring]
    have h1 := w.move s x z
    calc _ ≤ K * K' * w.w s z * Real.exp (-(e₁ * rt d x z)) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = 1 * (K * K') * (w.w s z * Real.exp (-(e₁ * rt d x z))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  refine ⟨_, hu.bil hv hK hK' (rankBil ν) zero_le_one (fun u v h h' => ?_) (fun s u v h h' => ?_)
    fun s u v h h' => ?_⟩
  · intro θ hθ x f
    have h1 : |θ| ≤ Θ + e₁ := hθ.trans (by linarith)
    refine (rank_aux (z := z) h1 h1 x u v f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [sub_self, zero_mul, Real.exp_zero, mul_one]
    exact mul_le_one_mul h h' (norm_nonneg _) hK
  · refine hq s u v ((mul_le_mul h h' (norm_nonneg _) (mul_nonneg hK (w.nonneg s z))).trans_eq ?_)
    ring
  · refine hq s u v ((mul_le_mul h h' (norm_nonneg _) hK).trans_eq ?_)
    ring

/-- The constant of the inverse in `Fam.inv`. -/
def invK (i K : ℝ) : ℝ := i + i ^ 2 * K + 2 * i ^ 3 * K ^ 2

/-- The normalized vector `u / ‖u‖²`. -/
def dual (u : Lp ℂ 2 ν) : Lp ℂ 2 ν := (innerBil ν u u)⁻¹ • u

theorem innerBil_self (u : Lp ℂ 2 ν) : innerBil ν u u = ‖u‖ ^ 2 := by
  rw [innerBil_apply, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem lineProj_eq (u : Lp ℂ 2 ν) : lineProj u = rankBil ν (dual u) u := by
  ext1 f
  rw [rankBil_apply, PinVec.lineProj_apply, dual, innerBil_self, real_smul_eq, smul_comm]
  push_cast
  rfl

/-- The constant of the numbers `‖u‖⁻²`. -/
def nrmK (K c : ℝ) : ℝ := invK ((c ^ 2)⁻¹) (4 * (1 * (K * K)))

theorem nrmK_nonneg {K c : ℝ} : 0 ≤ nrmK K c := by
  unfold nrmK invK
  have := mul_self_nonneg K
  positivity

theorem nrm_fam {K c : ℝ} {u : 𝔞 → Lp ℂ 2 ν} {du : 𝔞 → P →L[ℝ] Lp ℂ 2 ν}
    (hu : Fam j U (vcSize ν w Θ z) K u du) (hK : 0 ≤ K) (hΘ : 0 ≤ Θ) (hc : 0 < c)
    (h : ∀ a, c ≤ ‖u a‖) : ∃ dq, Fam j U (scz w z) (nrmK K c) (fun a => (innerBil ν (u a) (u a))⁻¹) dq := by
  obtain ⟨dq, hq⟩ := inner_fam hu hu hK hK hΘ
  exact ⟨_, hq.inv (by positivity) (i := (c ^ 2)⁻¹) (by positivity) fun a => by
    rw [inv_inv, innerBil_self]; exact pow_le_pow_left₀ hc.le (h a) 2⟩

theorem dual_fam {K c : ℝ} {u : 𝔞 → Lp ℂ 2 ν} {du : 𝔞 → P →L[ℝ] Lp ℂ 2 ν}
    (hu : Fam j U (vcSize ν w Θ z) K u du) (hK : 0 ≤ K) (hΘ : 0 ≤ Θ) (hc : 0 < c)
    (h : ∀ a, c ≤ ‖u a‖) :
    ∃ dq, Fam j U (vcSize ν w Θ z) (4 * (1 * (nrmK K c * K))) (fun a => dual (u a)) dq := by
  obtain ⟨dq, hq⟩ := nrm_fam hu hK hΘ hc h
  exact smul_fam hq hu nrmK_nonneg hK

/-- The constant for the difference of two normalized vectors. -/
def difK (K c : ℝ) : ℝ := 512 * K ^ 3 * nrmK K c ^ 2 + 4 * nrmK K c * K

/-- The difference of the normalized vectors of two families that are close to each other. -/
theorem dual_sub_fam {K c η : ℝ} {u u' : 𝔞 → Lp ℂ 2 ν} {du du' dδ : 𝔞 → P →L[ℝ] Lp ℂ 2 ν}
    (hu : Fam j U (vcSize ν w Θ z) K u du) (hu' : Fam j U (vcSize ν w Θ z) K u' du')
    (hδ : Fam j U (vcSize ν w Θ z) (K * η) (fun a => u' a - u a) dδ)
    (hK : 0 ≤ K) (hη : 0 ≤ η) (hΘ : 0 ≤ Θ) (hc : 0 < c) (h : ∀ a, c ≤ ‖u a‖) (h' : ∀ a, c ≤ ‖u' a‖) :
    ∃ dq, Fam j U (vcSize ν w Θ z) (difK K c * η) (fun a => dual (u' a) - dual (u a)) dq := by
  have hKη : 0 ≤ K * η := mul_nonneg hK hη
  have hN : 0 ≤ nrmK K c := nrmK_nonneg
  obtain ⟨d1, h1⟩ := nrm_fam hu hK hΘ hc h
  obtain ⟨d2, h2⟩ := nrm_fam hu' hK hΘ hc h'
  obtain ⟨d3, h3⟩ := inner_fam hδ hu' hKη hK hΘ
  obtain ⟨d4, h4⟩ := inner_fam hu hδ hK hKη hΘ
  obtain ⟨d5, h5⟩ := mul_fam (h3.add h4) h1 (by positivity) hN
  obtain ⟨d6, h6⟩ := mul_fam h5 h2 (by positivity) hN
  obtain ⟨d7, h7⟩ := smul_fam h6 hu (by positivity) hK
  obtain ⟨d8, h8⟩ := smul_fam h2 hδ hN hKη
  refine ⟨_, ((h8.sub h7).mono (le_of_eq ?_)).congr fun a => ?_⟩
  · unfold difK; ring
  · have p1 : innerBil ν (u a) (u a) ≠ 0 := by
      rw [innerBil_self]; exact pow_ne_zero 2 (hc.trans_le (h a)).ne'
    have p2 : innerBil ν (u' a) (u' a) ≠ 0 := by
      rw [innerBil_self]; exact pow_ne_zero 2 (hc.trans_le (h' a)).ne'
    have e1 : innerBil ν (u' a - u a) (u' a) + innerBil ν (u a) (u' a - u a) =
        innerBil ν (u' a) (u' a) - innerBil ν (u a) (u a) := by
      simp only [map_sub, sub_apply]; abel
    have e2 : (innerBil ν (u' a) (u' a) - innerBil ν (u a) (u a)) * (innerBil ν (u a) (u a))⁻¹ *
        (innerBil ν (u' a) (u' a))⁻¹ = (innerBil ν (u a) (u a))⁻¹ - (innerBil ν (u' a) (u' a))⁻¹ := by
      field_simp
    rw [e1, e2, dual, dual, smul_sub, sub_smul]
    abel

end pins

end LocalHam

end LaughlinBerry

/-! ## From weighted bounds to local operators -/

namespace LaughlinBerry

namespace LocalHam

section local_ops

theorem vec_of_weight {Θ : ℝ} (hΘ : 0 < Θ) : ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ (R : RefSurface) (A κ : ℝ)
    (M : MagLine R A) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F) (N : SurfNet M W κ) (y : R.X) (u : M.Space) (K : ℝ),
    ‖Tame.W M.ν M.dist Θ y u‖ ≤ K → N.toFockNet.Vec C (N.cell y) K u := by
  obtain ⟨C, hC⟩ := SurfNet.vec_of_tail hΘ
  refine ⟨fun m => |C m|, fun m => abs_nonneg _, fun R A κ M F _ _ _ W N y u K hu => ?_⟩
  have hK : 0 ≤ K := (norm_nonneg _).trans hu
  obtain ⟨h1, h2⟩ := hC R A κ M F W N y u K hK fun r _ => by
    refine (Tame.setIntegral_le hΘ.le u).trans ?_
    rw [Tame.wnorm_eq, mul_pow, ← Real.exp_nat_mul, mul_comm]
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 2) (le_of_eq ?_) (Real.exp_pos _).le
      (by positivity)
    congr 1; push_cast; ring
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hK), fun r m => (h2 r m).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hK) (by positivity))⟩

theorem vec_zero {κ : ℝ} {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep E F}
    (N : FockNet κ W) {C : ℕ → ℝ} (hC : ∀ m, 0 ≤ C m) (x : N.Λ) {b : ℝ} (hb : 0 ≤ b) : N.Vec C x b 0 := by
  refine ⟨?_, fun r m => ?_⟩
  · rw [norm_zero]; exact mul_nonneg (hC 0) hb
  · rw [map_zero, sub_zero, norm_zero]
    have := mul_nonneg (hC m) hb
    positivity

/-- Products `a(u)* a(v)` of vectors with exponential tails around the same point are local. -/
theorem quad_local (κ : ℝ) {Θ : ℝ} (hΘ : 0 < Θ) : ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ (R : RefSurface) (A : ℝ)
    (M : MagLine R A) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F) (N : SurfNet M W κ) (y : R.X) (u v : M.Space) (K K' : ℝ),
    ‖Tame.W M.ν M.dist Θ y u‖ ≤ K → ‖Tame.W M.ν M.dist Θ y v‖ ≤ K' →
      N.Local C (N.cell y) (K * K') (W.cr u * W.a v) := by
  obtain ⟨C, -, hC⟩ := vec_of_weight hΘ
  obtain ⟨C₁, hC₁⟩ := FockNet.quad κ C C
  refine ⟨fun m => |C₁ m|, fun m => abs_nonneg _, fun R A M F _ _ _ W N y u v K K' hu hv => ?_⟩
  have hK : 0 ≤ K := (norm_nonneg _).trans hu
  have hK' : 0 ≤ K' := (norm_nonneg _).trans hv
  exact (hC₁ _ F W N.toFockNet (N.cell y) K K' u v hK hK' (hC R A κ M F W N y u K hu)
    (hC R A κ M F W N y v K' hv)).weaken fun m =>
      mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hK hK')

variable {R : RefSurface} {A κ : ℝ} {M : MagLine R A} {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {𝔞 : Type} [AddCommGroup 𝔞] {j : P →+ 𝔞} {U : Set P}
  {e₁ : ℝ}

/-- The sizes of operators at the cell `x`, with the strengths seen from the point `z`. -/
abbrev loz (N : SurfNet M W κ) {C : ℕ → ℝ} (hC : ∀ m, 0 ≤ C m) (x : N.Λ) (w : Strength P M.dist e₁) (z : R.X) :
    Size P (F →L[ℂ] F) := loSize N.toNet C hC x (fun s => w.w s z) fun s => w.nonneg s z

/-- The products of two families of vectors at the point `z`. -/
theorem quad_fam (N : SurfNet M W κ) {C : ℕ → ℝ} (hC : ∀ m, 0 ≤ C m) {Θ : ℝ} {w : Strength P M.dist e₁} {z : R.X}
    (h : ∀ (u v : M.Space) (K K' : ℝ), ‖Tame.W M.ν M.dist Θ z u‖ ≤ K → ‖Tame.W M.ν M.dist Θ z v‖ ≤ K' →
      N.Local C (N.cell z) (K * K') (W.cr u * W.a v)) {K K' : ℝ} {u v : 𝔞 → M.Space}
    {du dv : 𝔞 → P →L[ℝ] M.Space} (hu : Fam j U (vcSize M.ν w Θ z) K u du)
    (hv : Fam j U (vcSize M.ν w Θ z) K' v dv) (hK : 0 ≤ K) (hK' : 0 ≤ K') :
    ∃ dq, Fam j U (loz N hC (N.cell z) w z) (4 * (1 * (K * K'))) (fun a => W.cr (u a) * W.a (v a)) dq := by
  refine ⟨_, hu.bil hv hK hK' (quadBil W) zero_le_one (fun u v h1 h2 => ?_) (fun s u v h1 h2 => ?_)
    fun s u v h1 h2 => ?_⟩
  · rw [one_mul]
    exact h u v K K' h1 h2
  · have h3 := h u v _ _ h1 h2
    rw [show K * w.w s z * K' = 1 * (K * K') * w.w s z by ring] at h3
    exact h3
  · have h3 := h u v _ _ h1 h2
    rw [show K * (K' * w.w s z) = 1 * (K * K') * w.w s z by ring] at h3
    exact h3

/-- The change of the point from which the strength is seen. -/
theorem Fam.move {N : SurfNet M W κ} {C : ℕ → ℝ} {hC : ∀ m, 0 ≤ C m} {x : N.Λ} {w : Strength P M.dist e₁}
    {z z' : R.X} {K : ℝ} {Φ : 𝔞 → F →L[ℂ] F} {dΦ : 𝔞 → P →L[ℝ] F →L[ℂ] F}
    (h : Fam j U (loz N hC x w z) K Φ dΦ) (hK : 0 ≤ K) (he : 0 ≤ e₁) (hz : M.dist.r z' z ≤ 1) :
    Fam j U (loz N hC x w z') (Real.exp (e₁ * 2) * K) Φ dΦ := by
  have h1 : 1 ≤ Real.exp (e₁ * 2) := Real.one_le_exp (by positivity)
  have h2 (s : P) : w.w s z ≤ Real.exp (e₁ * 2) * w.w s z' := by
    refine (w.move' s z' z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (w.nonneg s z'))
    exact mul_le_mul_of_nonneg_left ((rt_le _ _ _).trans (by linarith)) he
  have hp (T : F →L[ℂ] F) (hT : (loz N hC x w z).p K T) : (loz N hC x w z').p (Real.exp (e₁ * 2) * K) T :=
    local_mono hC (le_mul_of_one_le_left hK h1) hT
  have hq (s : P) (T : F →L[ℂ] F) (hT : (loz N hC x w z).q s K T) :
      (loz N hC x w z').q s (Real.exp (e₁ * 2) * K) T := by
    refine local_mono hC ?_ hT
    calc K * w.w s z ≤ K * (Real.exp (e₁ * 2) * w.w s z') := mul_le_mul_of_nonneg_left (h2 s) hK
      _ = _ := by ring
  exact ⟨fun a => hp _ (h.bd a), h.smooth, h.deriv, fun a t ht => hp _ (h.dp a t ht),
    fun a t ht => hq _ _ (h.dq a t ht), fun a s hs => hq _ _ (h.diff a s hs),
    fun a s hs t ht => hq _ _ (h.ddiff a s hs t ht)⟩

/-- The energy of the cell `x`, for the vectors `D (τ i y)`. -/
def cellEnergy (N : SurfNet M W κ) (τ : Fin 2 → R.X → M.Space) (x : N.Λ) (D : M.Space →L[ℂ] M.Space) :
    F →L[ℂ] F :=
  ∫ y in N.cell ⁻¹' {x}, energyAt W (D (τ 0 y)) (D (τ 1 y)) ∂M.ν

/-- The test vectors of the points in the cell `x`. -/
def cellVec (N : SurfNet M W κ) (τ : Fin 2 → R.X → M.Space) (x : N.Λ) (i : Fin 2) : R.X → M.Space :=
  (N.cell ⁻¹' {x}).indicator (τ i)

theorem cellVec_bdd (N : SurfNet M W κ) {τ : Fin 2 → R.X → M.Space} {B : ℝ} (hB : 0 ≤ B)
    (hτ : ∀ i, StronglyMeasurable (τ i)) (hτB : ∀ i y, ‖τ i y‖ ≤ B) (x : N.Λ) (i : Fin 2) :
    BddVec (cellVec N τ x i) B := by
  refine ⟨(hτ i).indicator (N.cell_meas x), fun y => ?_⟩
  by_cases h : y ∈ N.cell ⁻¹' {x}
  · rw [cellVec, indicator_of_mem h]; exact hτB i y
  · rw [cellVec, indicator_of_notMem h, norm_zero]; exact hB

theorem cellEnergy_eq (N : SurfNet M W κ) {τ : Fin 2 → R.X → M.Space} {B : ℝ} (hB : 0 ≤ B)
    (hτ : ∀ i, StronglyMeasurable (τ i)) (hτB : ∀ i y, ‖τ i y‖ ≤ B) (x : N.Λ)
    (D : M.Space →L[ℂ] M.Space) : cellEnergy N τ x D =
      quart W (M.ν.restrict (N.cell ⁻¹' {x})) (cellVec N τ x 0) (cellVec N τ x 1) D D D D +
        quart W (M.ν.restrict (N.cell ⁻¹' {x})) (cellVec N τ x 0) (cellVec N τ x 1) D D D D -
        quadr W (M.ν.restrict (N.cell ⁻¹' {x})) (cellVec N τ x 0) D D := by
  have hfin : IsFiniteMeasure M.ν := SurfNet.finite_ν M
  have b0 := cellVec_bdd N hB hτ hτB x 0
  have b1 := cellVec_bdd N hB hτ hτB x 1
  have i4 := integrable_quartic (W := W) (μ := M.ν.restrict (N.cell ⁻¹' {x})) (b0.apply D) (b1.apply D)
    (b1.apply D) (b0.apply D)
  have i2 := integrable_quad (W := W) (μ := M.ν.restrict (N.cell ⁻¹' {x})) (b0.apply D) (b0.apply D)
  rw [quart, quadr, ← integral_add i4 i4]
  refine Eq.trans ?_ (integral_sub (i4.add i4) i2)
  refine setIntegral_congr_fun (N.cell_meas x) fun y hy => ?_
  have e (i : Fin 2) : cellVec N τ x i y = τ i y := indicator_of_mem hy _
  simp only [e, energyAt, two_smul]

/-- **The energies of the cells are local**, and they form families with the flux. -/
theorem energy_fam (κ : ℝ) (hκ : 0 ≤ κ) {Θ : ℝ} (hΘ : 0 < Θ) {e₁ : ℝ} (he : 0 ≤ e₁) {B : ℝ} (hB : 0 ≤ B)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ (C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) (K₁ : ℝ), 0 ≤ K₁ ∧ ∀ (R : RefSurface) (A : ℝ) (M : MagLine R A)
      (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F)
      (N : SurfNet M W κ) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (𝔞 : Type) [AddCommGroup 𝔞]
      (j : P →+ 𝔞) (U : Set P) (w : Strength P M.dist e₁) (x : N.Λ) (τ : Fin 2 → R.X → M.Space),
      (∀ i, StronglyMeasurable (τ i)) → (∀ i y, ‖τ i y‖ ≤ B) →
      (∀ i y, ∀ᵐ x ∂M.ν, 1 < M.dist.r y x → τ i y x = 0) →
      ∀ (D : 𝔞 → M.Space →L[ℂ] M.Space) (dD : 𝔞 → P →L[ℝ] M.Space →L[ℂ] M.Space),
        Fam j U (opSize M.ν w Θ) K D dD →
        ∃ dH, Fam j U (loz N hC x w (N.pt x)) K₁ (fun a => cellEnergy N τ x (D a)) dH := by
  obtain ⟨C₀, hC₀, hvec⟩ := vec_of_weight hΘ
  obtain ⟨C₄, hC₄⟩ := FockNet.integral_quartic κ C₀
  obtain ⟨C₂, hC₂⟩ := FockNet.integral_quad κ C₀
  set c₀ : ℝ := Real.exp ((Θ + e₁) * (1 + 1)) * B with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  set g : ℝ := Real.exp (e₁ * 2) with hg
  have hg1 : 1 ≤ g := Real.one_le_exp (by positivity)
  set b : ℝ := c₀ * K with hb
  have hb0 : 0 ≤ b := by positivity
  set c₄ : ℝ := κ * (g * b ^ 4) with hc₄
  have hc₄0 : 0 ≤ c₄ := by positivity
  set c₂ : ℝ := κ * (g * c₀ ^ 2) with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  let C : ℕ → ℝ := fun m => |C₄ m| + |C₂ m|
  have hC (m : ℕ) : 0 ≤ C m := by positivity
  refine ⟨C, hC, 16 * c₄ + 16 * c₄ + 4 * (c₂ * (K * K)), by positivity, ?_⟩
  intro R A M F _ _ _ W N P _ _ 𝔞 _ j U w x τ hτ hτB hτ1 D dD hD
  have hfin : IsFiniteMeasure M.ν := SurfNet.finite_ν M
  have b0 := cellVec_bdd N hB hτ hτB x 0
  have b1 := cellVec_bdd N hB hτ hτB x 1
  set μ := M.ν.restrict (N.cell ⁻¹' {x}) with hμ
  have hμκ : μ.real univ ≤ κ := by
    rw [hμ, measureReal_restrict_apply_univ]; exact N.mass x
  -- the vectors at the points of the cell
  have hv {T : M.Space →L[ℂ] M.Space} (hT : (opSize M.ν w Θ).p K T) (i : Fin 2) (y : R.X) :
      N.toFockNet.Vec C₀ x b (T (cellVec N τ x i y)) := by
    by_cases h : y ∈ N.cell ⁻¹' {x}
    · have h1 : cellVec N τ x i y = τ i y := indicator_of_mem h _
      have h2 := opSize_apply_p hK hΘ.le hT (z := y) zero_le_one he (hτ1 i y) (hτB i y)
      have h3 := hvec R A κ M F W N y _ _ h2
      rw [h1]
      rwa [show N.cell y = x from h] at h3
    · have h1 : cellVec N τ x i y = 0 := indicator_of_notMem h _
      rw [h1, map_zero]
      exact vec_zero N.toFockNet hC₀ x hb0
  have hw (s : P) (y : R.X) (hy : N.cell y = x) : w.w s y ≤ g * w.w s (N.pt x) := by
    refine (w.move' s (N.pt x) y).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (w.nonneg _ _))
    have h1 := N.near y
    rw [hy] at h1
    exact mul_le_mul_of_nonneg_left ((rt_le _ _ _).trans (by linarith)) he
  have hbs (s : P) : 0 ≤ b * (g * w.w s (N.pt x)) :=
    mul_nonneg hb0 (mul_nonneg (by linarith) (w.nonneg _ _))
  have hvq {s : P} {T : M.Space →L[ℂ] M.Space} (hT : (opSize M.ν w Θ).q s K T) (i : Fin 2) (y : R.X) :
      N.toFockNet.Vec C₀ x (b * (g * w.w s (N.pt x))) (T (cellVec N τ x i y)) := by
    by_cases h : y ∈ N.cell ⁻¹' {x}
    · have h1 : cellVec N τ x i y = τ i y := indicator_of_mem h _
      have h2 := opSize_apply_q hK hΘ.le hT (z := y) he (hτ1 i y) (hτB i y)
      have h3 := hvec R A κ M F W N y _ (b * (g * w.w s (N.pt x)))
        (LE.le.trans h2 (mul_le_mul_of_nonneg_left (hw s y h) hb0))
      rw [h1]
      rwa [show N.cell y = x from h] at h3
    · have h1 : cellVec N τ x i y = 0 := indicator_of_notMem h _
      rw [h1, map_zero]
      exact vec_zero N.toFockNet hC₀ x (hbs s)
  have m0 (T : M.Space →L[ℂ] M.Space) := (b0.apply T).meas
  have m1 (T : M.Space →L[ℂ] M.Space) := (b1.apply T).meas
  -- the local bounds of the two integrals
  have h4 {D₁ D₂ D₃ D₄ : M.Space →L[ℂ] M.Space} {β₁ β₂ β₃ β₄ β : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
      (hβ₃ : 0 ≤ β₃) (hβ₄ : 0 ≤ β₄) (h1 : ∀ y, N.toFockNet.Vec C₀ x β₁ (D₁ (cellVec N τ x 0 y)))
      (h2 : ∀ y, N.toFockNet.Vec C₀ x β₂ (D₂ (cellVec N τ x 1 y)))
      (h3 : ∀ y, N.toFockNet.Vec C₀ x β₃ (D₃ (cellVec N τ x 1 y)))
      (h4 : ∀ y, N.toFockNet.Vec C₀ x β₄ (D₄ (cellVec N τ x 0 y))) (hβ : κ * (β₁ * β₂ * β₃ * β₄) ≤ β) :
      N.Local C x β (quart W μ (cellVec N τ x 0) (cellVec N τ x 1) D₁ D₂ D₃ D₄) := by
    have h5 := hC₄ _ F W N.toFockNet x β₁ β₂ β₃ β₄ R.X μ _ _ _ _ hβ₁ hβ₂ hβ₃ hβ₄ (m0 D₁) (m1 D₂) (m1 D₃)
      (m0 D₄) h1 h2 h3 h4
    have p0 : 0 ≤ β₁ * β₂ * β₃ * β₄ := by positivity
    refine h5.weaken fun m => ?_
    have h6 : μ.real univ * (β₁ * β₂ * β₃ * β₄) ≤ β := (mul_le_mul_of_nonneg_right hμκ p0).trans hβ
    have h7 : 0 ≤ μ.real univ * (β₁ * β₂ * β₃ * β₄) := mul_nonneg measureReal_nonneg p0
    calc C₄ m * (μ.real univ * (β₁ * β₂ * β₃ * β₄))
        ≤ C m * (μ.real univ * (β₁ * β₂ * β₃ * β₄)) := mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) h7
      _ ≤ C m * β := mul_le_mul_of_nonneg_left h6 (hC m)
  have h2 {D₁ D₂ : M.Space →L[ℂ] M.Space} {β₁ β₂ β : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
      (h1 : ∀ y, N.toFockNet.Vec C₀ x β₁ (D₁ (cellVec N τ x 0 y)))
      (h2 : ∀ y, N.toFockNet.Vec C₀ x β₂ (D₂ (cellVec N τ x 0 y))) (hβ : κ * (β₁ * β₂) ≤ β) :
      N.Local C x β (quadr W μ (cellVec N τ x 0) D₁ D₂) := by
    have h5 := hC₂ _ F W N.toFockNet x β₁ β₂ R.X μ _ _ hβ₁ hβ₂ (m0 D₁) (m0 D₂) h1 h2
    have p0 : 0 ≤ β₁ * β₂ := by positivity
    refine h5.weaken fun m => ?_
    have h6 : μ.real univ * (β₁ * β₂) ≤ β := (mul_le_mul_of_nonneg_right hμκ p0).trans hβ
    have h7 : 0 ≤ μ.real univ * (β₁ * β₂) := mul_nonneg measureReal_nonneg p0
    calc C₂ m * (μ.real univ * (β₁ * β₂)) ≤ C m * (μ.real univ * (β₁ * β₂)) :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) h7
      _ ≤ C m * β := mul_le_mul_of_nonneg_left h6 (hC m)
  have hbg : κ * (b * b * b * b) ≤ c₄ := by
    rw [hc₄]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    calc b * b * b * b = 1 * b ^ 4 := by ring
      _ ≤ g * b ^ 4 := mul_le_mul_of_nonneg_right hg1 (by positivity)
  have hbg2 : κ * (b * b) ≤ c₂ * (K * K) := by
    rw [hc₂, hb]
    calc κ * (c₀ * K * (c₀ * K)) = κ * (1 * c₀ ^ 2) * (K * K) := by ring
      _ ≤ κ * (g * c₀ ^ 2) * (K * K) := by gcongr
  obtain ⟨d4, f4⟩ := quart_fam (W := W) (μ := μ) (S' := loz N hC x w (N.pt x)) hD b0 b1 hc₄0
    (fun _ _ _ _ t1 t2 t3 t4 => h4 hb0 hb0 hb0 hb0 (hv t1 0) (hv t2 1) (hv t3 1) (hv t4 0) hbg)
    (fun s _ _ _ _ t1 t2 t3 t4 => h4 (hbs s) hb0 hb0 hb0 (hvq t1 0) (hv t2 1) (hv t3 1) (hv t4 0)
      (le_of_eq (by rw [hc₄]; ring)))
    (fun s _ _ _ _ t1 t2 t3 t4 => h4 hb0 (hbs s) hb0 hb0 (hv t1 0) (hvq t2 1) (hv t3 1) (hv t4 0)
      (le_of_eq (by rw [hc₄]; ring)))
    (fun s _ _ _ _ t1 t2 t3 t4 => h4 hb0 hb0 (hbs s) hb0 (hv t1 0) (hv t2 1) (hvq t3 1) (hv t4 0)
      (le_of_eq (by rw [hc₄]; ring)))
    (fun s _ _ _ _ t1 t2 t3 t4 => h4 hb0 hb0 hb0 (hbs s) (hv t1 0) (hv t2 1) (hv t3 1) (hvq t4 0)
      (le_of_eq (by rw [hc₄]; ring)))
  obtain ⟨d2, f2⟩ := quadr_fam (W := W) (μ := μ) (S' := loz N hC x w (N.pt x)) hD hK b0 hc₂0
    (fun _ _ t1 t2 => h2 hb0 hb0 (hv t1 0) (hv t2 0) hbg2)
    (fun s _ _ t1 t2 => h2 (hbs s) hb0 (hvq t1 0) (hv t2 0) (le_of_eq (by rw [hc₂, hb]; ring)))
    (fun s _ _ t1 t2 => h2 hb0 (hbs s) (hv t1 0) (hvq t2 0) (le_of_eq (by rw [hc₂, hb]; ring)))
  exact ⟨_, ((f4.add f4).sub f2).congr fun a => cellEnergy_eq N hB hτ hτB x (D a)⟩

end local_ops

end LocalHam

end LaughlinBerry

/-! ## The projections and the phases of a magnetic line -/

namespace LaughlinBerry

namespace LocalHam

section rates

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {𝔞 : Type} [AddCommGroup 𝔞]
  {j : P →+ 𝔞} {U : Set P} {X : Type} [MeasurableSpace X] {ν : Measure X} {d : DistFun X} {e₁ : ℝ}
  {w : Strength P d e₁} {Θ Θ' : ℝ}

theorem op_rate {K : ℝ} {T : 𝔞 → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {dT : 𝔞 → P →L[ℝ] Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}
    (h : Fam j U (opSize ν w Θ') K T dT) (hΘ : Θ ≤ Θ') : Fam j U (opSize ν w Θ) K T dT :=
  ⟨fun a => opSize_p_rate hΘ (h.bd a), h.smooth, h.deriv, fun a t ht => opSize_p_rate hΘ (h.dp a t ht),
    fun a t ht => opSize_q_rate hΘ (h.dq a t ht), fun a s hs => opSize_q_rate hΘ (h.diff a s hs),
    fun a s hs t ht => opSize_q_rate hΘ (h.ddiff a s hs t ht)⟩

theorem comp_fam {K K' : ℝ} {S T : 𝔞 → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}
    {dS dT : 𝔞 → P →L[ℝ] Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hS : Fam j U (opSize ν w Θ) K S dS)
    (hT : Fam j U (opSize ν w (Θ + e₁)) K' T dT) (hK : 0 ≤ K) (hK' : 0 ≤ K') (he : 0 ≤ e₁) :
    ∃ dq, Fam j U (opSize ν w Θ) (4 * (1 * (K * K'))) (fun a => S a ∘L T a) dq := by
  have r : Θ ≤ Θ + e₁ := by linarith
  refine ⟨_, hS.bil hT hK hK' (compBil ν) zero_le_one (fun u v h h' => ?_) (fun s u v h h' => ?_)
    fun s u v h h' => ?_⟩
  · rw [one_mul]; exact opSize_p_nonneg_mul hK h (opSize_p_rate r h')
  · rw [one_mul]; exact opSize_q_mul he hK h h'
  · rw [one_mul]; exact opSize_mul_q hK h (opSize_q_rate r h')

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem opSize_of_tame {ε C : ℝ} {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}
    (h : ∀ ε', 0 < ε' → ε' ≤ ε → Tame d ε' C T) (hΘ : Θ ≤ ε) (hε : 0 < ε) : (opSize ν w Θ).p C T := by
  intro θ hθ x f
  rcases lt_trichotomy θ 0 with h0 | h0 | h0
  · rw [abs_of_neg h0] at hθ
    have h1 := ((Tame.tame_iff.1 (h (-θ) (by linarith) (by linarith))).2.2 x f).2
    rwa [neg_neg] at h1
  · subst h0
    rw [W_zero, W_zero]
    exact (T.le_opNorm f).trans (mul_le_mul_of_nonneg_right
      (Tame.tame_iff.1 (h ε hε le_rfl)).2.1 (norm_nonneg f))
  · rw [abs_of_pos h0] at hθ
    exact ((Tame.tame_iff.1 (h θ h0 (by linarith))).2.2 x f).1

end rates

variable {R : RefSurface} {A : ℝ} {n : ℕ}

/-- The combination of the forms `b`, as an additive map of the coefficients. -/
def dir (b : Fin n → closedForms R.X) : (Fin n → ℝ) →+ closedForms R.X where
  toFun t := ∑ i, t i • b i
  map_zero' := by simp
  map_add' s t := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => add_smul (s i) (t i) (b i)

theorem dir_apply (b : Fin n → closedForms R.X) (t : Fin n → ℝ) : dir b t = ∑ i, t i • b i := rfl

/-- The strengths of the combinations of the forms `b`. -/
def strength (M : MagLine R A) (b : Fin n → closedForms R.X) {e₁ : ℝ} (he : 0 ≤ e₁) :
    Strength (Fin n → ℝ) M.dist e₁ :=
  ⟨fun s x => str M e₁ (dir b s) x, fun _ _ => str_nonneg _ _, fun s x z => str_move he (dir b s) x z⟩

/-- The directions with coefficients at most one. -/
abbrev box (n : ℕ) : Set (Fin n → ℝ) := {t | ∀ i, |t i| ≤ 1}

/-- The projections to the lowest level and the phases of local primitives, as families over the fluxes. -/
structure Data (M : MagLine R A) (b : Fin n → closedForms R.X) {e₁ : ℝ} (he : 0 ≤ e₁) (Θ K ρ : ℝ) where
  finU : ∀ a, Module.Finite ℂ (M.U a)
  B : closedForms R.X → M.Space →L[ℂ] M.Space
  dB : closedForms R.X → (Fin n → ℝ) →L[ℝ] M.Space →L[ℂ] M.Space
  proj : ∀ a, IsStarProjection (B a)
  mem : ∀ a f, f ∈ M.U a ↔ B a f = f
  famB : Fam (dir b) (box n) (opSize M.ν (strength M b he) Θ) K B dB
  ψ : closedForms R.X → R.X → R.X → ℝ
  prim : ∀ a y, M.PrimNear a y ρ (ψ a y)
  prim_diff : ∀ a c f y x, IsDiff c f → M.dist.r y x ≤ ρ → ψ (a + c) y x = ψ a y x + (f x - f y)
  E : closedForms R.X → R.X → M.Space →L[ℂ] M.Space
  dE : R.X → closedForms R.X → (Fin n → ℝ) →L[ℝ] M.Space →L[ℂ] M.Space
  phase : ∀ a y ℓ, (∀ᵐ x ∂M.ν, ρ < M.dist.r y x → ℓ x = 0) →
    E a y ℓ =ᵐ[M.ν] fun x => Twist.e (ψ a y x) * ℓ x
  famE : ∀ y, Fam (dir b) (box n) (opSize M.ν (strength M b he) Θ) K (fun a => E a y) (dE y)

theorem finite_U_of (M : MagLine R A) (hL1 : 1 ≤ M.L) (a : closedForms R.X) : Module.Finite ℂ (M.U a) := by
  obtain ⟨T⟩ := M.toLineData.exists_twist a
  obtain ⟨C, hC⟩ := exists_sup_le M.isArea M.geom (pow_pos M.L_pos 2) hL1 T.M'.w
    (T.curv _ 1 1 M.curv) (r := M.L ^ 2 / (2 * Real.pi))
    (div_pos (pow_pos M.L_pos 2) (by positivity))
  refine Solve.finite_U M.toLineData a T (OfLine.finite_of_bound T.M'.w M.ν (C := C) fun s x => ?_)
  rw [M.ν_eq]
  exact hC s x

theorem formFun_dir (M : MagLine R A) (b : Fin n → closedForms R.X) (t : Fin n → ℝ) (y : R.X) :
    M.formFun (dir b t) y = ∑ i, (t i : ℂ) * M.formFun (b i) y := Solve.formFun_sum M t b y

/-- **The data exist** at large `L`, with constants that depend only on the surface, on `A`, on the
directions `b`, on the radius `ρ` and on the number `m` of rates. -/
theorem exists_data (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (b : Fin n → closedForms R.X)
    (m : ℕ) (ρ : ℝ) : ∃ e₁ K L₀ : ℝ, 0 < e₁ ∧ 0 ≤ K ∧ 1 ≤ L₀ ∧
      ∀ (he : 0 ≤ e₁) (M : MagLine R A), L₀ ≤ M.L → Nonempty (Data M b he (m * e₁) K ρ) := by
  obtain ⟨ε, C, L₁, hε, hC, hL₁, H⟩ := MagLine.exists_solve F2 R A
  obtain ⟨Cp, L₂, hCp, hL₂, Hp⟩ := exists_prim R A ρ
  choose Cb hCb Hb using fun i => MagLine.formFun_le R A (b i)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set e₁ : ℝ := ε / (m + 3) with he₁
  have he0 : 0 < e₁ := by positivity
  have hrate : m * e₁ + e₁ + e₁ + e₁ = ε := by rw [he₁]; field_simp; ring
  set Kb : ℝ := ∑ i, Cb i with hKb
  have hKb0 : 0 ≤ Kb := Finset.sum_nonneg fun i _ => (hCb i).le
  set Kq : ℝ := Real.exp e₁ with hKq
  have hKq0 : 0 ≤ Kq := (Real.exp_pos _).le
  set K₁ : ℝ := Cp * Kb with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set K₂ : ℝ := Cp * (Real.exp (e₁ * (1 + Cp)) * Real.exp (e₁ * (1 + ρ))) with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  set KB : ℝ := C + 2 * (C * Kb * C) + 2 * (C * Kq * C) +
    2 * ((C * Kq * C + 2 * (C * Kq * C) * C) * (Kb * C) + C * Kb * (2 * (C * Kq * C))) with hKB
  have hKB0 : 0 ≤ KB := by positivity
  set KE : ℝ := 1 + 2 * Real.pi * (n * K₁) + 2 * Real.pi * K₂ +
    2 * Real.pi * (n * K₁) * (2 * Real.pi * K₂) with hKE
  have hKE0 : 0 ≤ KE := by
    have := Real.pi_pos
    positivity
  refine ⟨e₁, KB + KE, max L₁ L₂, he0, by positivity, hL₁.trans (le_max_left _ _), fun he M hM => ?_⟩
  have hM1 := (le_max_left _ _).trans hM
  have hM2 := (le_max_right _ _).trans hM
  have hL1 : 1 ≤ M.L := hL₁.trans hM1
  have hL0 := M.L_pos
  obtain ⟨B, S, hB, hT, h0, hBS⟩ := H M hM1
  obtain ⟨ψ, p1, p2, p3, p4, p5⟩ := Hp M hM2
  set w := strength M b he with hw
  have hform (i : Fin n) (y : R.X) : ‖M.formFun (b i) y‖ ≤ Cb i :=
    (Hb i M y).trans (div_le_self (hCb i).le hL1)
  have hform1 (i : Fin n) (y : R.X) : ‖M.formFun (b i) y‖ ≤ Kb :=
    (hform i y).trans (Finset.single_le_sum (f := Cb) (fun i _ => (hCb i).le) (Finset.mem_univ i))
  have hformw (s : Fin n → ℝ) (y : R.X) : ‖M.formFun (dir b s) y‖ ≤ Kq * w.w s y := by
    have h1 := le_str (M := M) he (dir b s) y y
    have h2 : rt M.dist y y = 1 := by rw [rt, M.dist.self]; simp
    rw [h2, mul_one, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)] at h1
    rw [mul_comm]; exact h1
  -- one map `β` for all fluxes
  have hfam (a : closedForms R.X) := MagLine.kernelFamily_of_solve (C := C) (fun a => (hB a).1)
    (fun a => (Tame.tame_iff.1 ((hT a ε hε le_rfl).2)).2.1) h0 hBS a b
  obtain ⟨β, hβ, -⟩ := hfam 0
  have hker (a : closedForms R.X) :
      KernelFamily (fun t => B (a + dir b t)) (fun t => S (a + dir b t)) β C := by
    obtain ⟨β', hβ', h1⟩ := hfam a
    have h2 : β' = β := ContinuousLinearMap.ext fun t => isMult_unique (hβ' t) (hβ t)
    rw [h2] at h1
    exact h1
  obtain ⟨dB, hdB⟩ := proj_fam (dir b) (w := w) (Θ := m * e₁) (Kb := Kb) (Kq := Kq) hker he hC.le hKb0 hKq0
    (fun a => opSize_of_tame (fun ε' h1 h2 => (hT a ε' h1 h2).1) hrate.le hε)
    (fun a => opSize_of_tame (fun ε' h1 h2 => (hT a ε' h1 h2).2) hrate.le hε)
    (fun Θ t ht => opSize_mult_p (hβ t) fun y => by
      have h1 := formFun_dir M b t y
      rw [dir_apply] at h1
      rw [h1]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      calc |t i| * ‖M.formFun (b i) y‖ ≤ 1 * Cb i :=
            mul_le_mul (ht i) (hform i y) (norm_nonneg _) zero_le_one
        _ = Cb i := one_mul _)
    (fun Θ t => opSize_mult_q (hβ t) hKq0 fun y => hformw t y)
  -- the phases
  have hball (y : R.X) : MeasurableSet {x | M.dist.r y x ≤ ρ} := measurableSet_le (M.dist.meas y) measurable_const
  let ψ' (y : R.X) (a : closedForms R.X) : R.X → ℝ := {x | M.dist.r y x ≤ ρ}.indicator (ψ a y)
  have hin {y x : R.X} (hx : M.dist.r y x ≤ ρ) (a : closedForms R.X) : ψ' y a x = ψ a y x :=
    indicator_of_mem (show x ∈ {x | M.dist.r y x ≤ ρ} from hx) _
  have hout {y x : R.X} (hx : ¬ M.dist.r y x ≤ ρ) (a : closedForms R.X) : ψ' y a x = 0 :=
    indicator_of_notMem (show x ∉ {x | M.dist.r y x ≤ ρ} from hx) _
  let Λ (y x : R.X) : closedForms R.X →ₗ[ℝ] ℝ :=
    { toFun := fun a => ψ' y a x
      map_add' := fun a a' => by
        by_cases hx : M.dist.r y x ≤ ρ
        · rw [hin hx, hin hx, hin hx, p2 a a' y x hx]
        · rw [hout hx, hout hx, hout hx, add_zero]
      map_smul' := fun t a => by
        by_cases hx : M.dist.r y x ≤ ρ
        · rw [hin hx, hin hx, p3 t a y x hx]; rfl
        · rw [hout hx, hout hx, smul_zero] }
  have hlin (y : R.X) (t : Fin n → ℝ) (x : R.X) : ψ' y (dir b t) x = ∑ i, t i * ψ' y (b i) x := by
    have h1 : Λ y x (dir b t) = ∑ i, t i • Λ y x (b i) := by
      rw [dir_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    exact h1
  have hE (y : R.X) := exists_phase_fam (dir b) M.ν w (ψ := ψ' y) (fun i => ψ' y (b i))
    (fun a => (p1 a y).1.indicator (hball y)) (fun i => (p1 (b i) y).1.indicator (hball y))
    (fun a t x => by
      have h1 : ψ' y (a + dir b t) x = ψ' y a x + ψ' y (dir b t) x := map_add (Λ y x) a (dir b t)
      rw [h1, hlin]) hK₁0 hK₂0
    (fun i x => by
      by_cases hx : M.dist.r y x ≤ ρ
      · rw [hin hx]
        exact p5 (b i) y x Kb hx fun q _ => hform1 i q
      · rw [hout hx, abs_zero]; exact hK₁0)
    (fun s x => by
      rw [← hlin]
      by_cases hx : M.dist.r y x ≤ ρ
      · rw [hin hx]
        have h1 := p5 (dir b s) y x (Real.exp (e₁ * (1 + Cp)) * w.w s y) hx fun q hq => by
          have h2 := le_str (M := M) he (dir b s) y q
          rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)] at h2
          refine h2.trans ?_
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (str_nonneg _ _)
          exact mul_le_mul_of_nonneg_left ((rt_le _ _ _).trans (by linarith)) he
        refine h1.trans ?_
        have h3 : w.w s y ≤ Real.exp (e₁ * (1 + ρ)) * w.w s x := by
          refine (w.move' s x y).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (w.nonneg _ _))
          refine mul_le_mul_of_nonneg_left ((rt_le _ _ _).trans ?_) he
          rw [M.dist.symm]; linarith
        calc Cp * (Real.exp (e₁ * (1 + Cp)) * w.w s y)
            ≤ Cp * (Real.exp (e₁ * (1 + Cp)) * (Real.exp (e₁ * (1 + ρ)) * w.w s x)) := by gcongr
          _ = K₂ * w.w s x := by rw [hK₂]; ring
      · rw [hout hx, abs_zero]; exact mul_nonneg hK₂0 (w.nonneg _ _))
  choose E dE hE1 hE2 using hE
  refine ⟨⟨finite_U_of M hL1, B, dB, fun a => (hB a).1, fun a => (hB a).2, hdB.mono (by linarith), ψ, p1,
    fun a c f y x hc hx => ?_, fun a y => E y a, dE, fun a y ℓ hℓ => ?_, fun y =>
      (hE2 y _).mono (by linarith)⟩⟩
  · rw [p2 a c y x hx, p4 c f y x hc hx]
  · filter_upwards [hE1 y a ℓ, hℓ] with x h1 h2
    rw [h1]
    by_cases hx : M.dist.r y x ≤ ρ
    · rw [hin hx]
    · rw [h2 (not_le.1 hx), mul_zero, mul_zero]

end LocalHam

end LaughlinBerry

/-! ## The projections to the sections that vanish on a divisor -/

namespace LaughlinBerry

namespace LocalHam

variable {R : RefSurface} {A : ℝ} {n : ℕ}

/-- The projection to the sections of the lowest level that vanish on the divisor `Z`. -/
def vanProj (M : MagLine R A) (a : closedForms R.X) (Z : R.X →₀ ℕ) : M.Space →L[ℂ] M.Space :=
  (M.Uvan a Z).topologicalClosure.starProjection

theorem Uvan_le (M : MagLine R A) (a : closedForms R.X) (Z : R.X →₀ ℕ) : M.Uvan a Z ≤ M.U a := by
  refine Submodule.span_mono ?_
  rintro f ⟨s, hs, -⟩
  exact ⟨s, hs, fun p => Solve.vanishTo_zero M.toLineData hs.1.1 p⟩

theorem vanProj_spec {M : MagLine R A} {a : closedForms R.X} (h : Module.Finite ℂ (M.U a)) (Z : R.X →₀ ℕ) :
    M.IsProjVan a Z (vanProj M a Z) := by
  have h1 : FiniteDimensional ℂ (M.Uvan a Z) := Submodule.finiteDimensional_of_le (Uvan_le M a Z)
  have h2 : (M.Uvan a Z).topologicalClosure = M.Uvan a Z :=
    (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq
  refine ⟨isStarProjection_starProjection, fun f => ?_⟩
  rw [vanProj, Submodule.starProjection_eq_self_iff, h2]

theorem vanProj_mem {M : MagLine R A} {a : closedForms R.X} (h : Module.Finite ℂ (M.U a)) (Z : R.X →₀ ℕ)
    (f : M.Space) : vanProj M a Z f ∈ M.U a := by
  have h1 := vanProj_spec h Z
  exact Uvan_le M a Z ((h1.2 _).2 (PinVec.proj_proj h1.1 f))

/-- The kernels of one moving pin near `y₀`, with the other pins at `Z`. -/
structure PinKer (M : MagLine R A) (C c ρ c₁ : ℝ) (Z : R.X →₀ ℕ) (y₀ : R.X) where
  χ : OpenPartialHomeomorph R.X ℂ
  ℓ : ℂ → M.Space
  hol : HolChart χ
  src : y₀ ∈ χ.source
  scale : M.L ^ 2 = M.L ^ 2 * M.h.dens χ (χ y₀) / 2
  tgt : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, χ y₀ + ζ / M.L ∈ χ.target
  reach : ∀ y, M.dist.r y₀ y ≤ c₁ → ∃ ζ ∈ Metric.ball (0 : ℂ) 1, ‖ζ‖ ≤ C * M.dist.r y₀ y ∧
    χ.symm (χ y₀ + ζ / M.L) = y
  smooth : ContDiffOn ℝ ∞ ℓ (Metric.ball 0 1)
  bd : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖ℓ ζ‖ ≤ C ∧ ‖fderiv ℝ ℓ ζ‖ ≤ C ∧
    ∀ᵐ x ∂M.ν, ρ < M.dist.r y₀ x → ℓ ζ x = 0
  spec : ∀ (a : closedForms R.X) (ψ : R.X → ℝ) (v : ℂ → M.Space) (B B' : M.Space →L[ℂ] M.Space),
    M.PrimNear a y₀ ρ ψ → (∀ ζ, IsPhase ψ (ℓ ζ) (v ζ)) → M.IsProjVan a Z B →
    ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      M.IsProjVan a (Z + Finsupp.single (χ.symm (χ y₀ + ζ / M.L)) 1) B' →
      c ≤ ‖B (v ζ)‖ ∧ B' = B - lineProj (B (v ζ))

/-- Weaker constants. -/
def PinKer.weaken {M : MagLine R A} {C c ρ c₁ C' c' ρ' c₁' : ℝ} {Z : R.X →₀ ℕ} {y₀ : R.X}
    (k : PinKer M C c ρ c₁ Z y₀) (hC : C ≤ C') (hc : c' ≤ c) (hρ : ρ ≤ ρ') (hρ0 : 0 ≤ ρ) (hc₁ : c₁' ≤ c₁) :
    PinKer M C' c' ρ' c₁' Z y₀ where
  χ := k.χ
  ℓ := k.ℓ
  hol := k.hol
  src := k.src
  scale := k.scale
  tgt := k.tgt
  reach y hy := by
    obtain ⟨ζ, h1, h2, h3⟩ := k.reach y (hy.trans hc₁)
    exact ⟨ζ, h1, h2.trans (mul_le_mul_of_nonneg_right hC (M.dist.nonneg _ _)), h3⟩
  smooth := k.smooth
  bd ζ hζ := by
    obtain ⟨h1, h2, h3⟩ := k.bd ζ hζ
    exact ⟨h1.trans hC, h2.trans hC, by filter_upwards [h3] with x hx hx' using hx (hρ.trans_lt hx')⟩
  spec a ψ v B B' h1 h2 h3 ζ hζ h4 := by
    obtain ⟨h5, h6⟩ := k.spec a ψ v B B' (PrimNear.mono h1 (by rw [M.dist.self]; linarith) hρ0) h2 h3 ζ hζ h4
    exact ⟨hc.trans h5, h6⟩

/-- The kernels exist, with the same constants for all numbers of pins up to `k`. -/
theorem exists_pinKer (F2 : DbarL2Estimate) (A : ℝ) (k : ℕ) : ∃ C c ρ L₀ c₁ : ℝ, 0 < C ∧ 0 < c ∧
    1 ≤ ρ ∧ 1 ≤ L₀ ∧ 0 < c₁ ∧ ∀ (R : RefSurface) (M : MagLine R A), L₀ ≤ M.L → ∀ (Z : R.X →₀ ℕ),
      Z.degree ≤ k → ∀ y₀ : R.X, Nonempty (PinKer M C c ρ c₁ Z y₀) := by
  have hstep (k : ℕ) : ∃ C c ρ L₀ c₁ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ ρ ∧ 1 ≤ L₀ ∧ 0 < c₁ ∧
      ∀ (R : RefSurface) (M : MagLine R A), L₀ ≤ M.L → ∀ (Z : R.X →₀ ℕ),
        Z.degree = k → ∀ y₀ : R.X, Nonempty (PinKer M C c ρ c₁ Z y₀) := by
    obtain ⟨C, c, ρ, L₀, c₁, h1, h2, h3, h4, h5, H⟩ := exists_pinKernel F2 A k
    refine ⟨C, c, ρ, L₀, c₁, h1, h2, h3, h4, h5, fun R M hM Z hZ y₀ => ?_⟩
    obtain ⟨χ, ℓ, a1, a2, a3, a4, a5, a6, a7, a8⟩ := H R M hM Z hZ y₀
    exact ⟨⟨χ, ℓ, a1, a2, a3, a4, a5, a6, a7, a8⟩⟩
  induction k with
  | zero =>
    obtain ⟨C, c, ρ, L₀, c₁, h1, h2, h3, h4, h5, H⟩ := hstep 0
    exact ⟨C, c, ρ, L₀, c₁, h1, h2, h3, h4, h5, fun R M hM Z hZ => H R M hM Z (Nat.le_zero.1 hZ)⟩
  | succ k ih =>
    obtain ⟨C, c, ρ, L₀, c₁, h1, h2, h3, h4, h5, H⟩ := ih
    obtain ⟨C', c', ρ', L₀', c₁', h1', h2', h3', h4', h5', H'⟩ := hstep (k + 1)
    refine ⟨max C C', min c c', max ρ ρ', max L₀ L₀', min c₁ c₁', lt_max_of_lt_left h1, lt_min h2 h2',
      le_max_of_le_left h3, le_max_of_le_left h4, lt_min h5 h5', fun R M hM Z hZ y₀ => ?_⟩
    rcases Nat.le_succ_iff.1 hZ with h | h
    · obtain ⟨q⟩ := H R M ((le_max_left _ _).trans hM) Z h y₀
      exact ⟨q.weaken (le_max_left _ _) (min_le_left _ _) (le_max_left _ _) (by linarith) (min_le_left _ _)⟩
    · obtain ⟨q⟩ := H' R M ((le_max_right _ _).trans hM) Z h y₀
      exact ⟨q.weaken (le_max_right _ _) (min_le_right _ _) (le_max_right _ _) (by linarith)
        (min_le_right _ _)⟩

section vectors

variable {M : MagLine R A} {b : Fin n → closedForms R.X} {e₁ : ℝ} {he : 0 ≤ e₁} {Θ K ρ C c c₁ : ℝ}
  (D : Data M b he Θ K ρ) {Z : R.X →₀ ℕ} {y₀ : R.X} (k : PinKer M C c ρ c₁ Z y₀)

/-- The projection to the sections that vanish on `Z`, after the phase of the primitive at `y`. -/
def Data.T (D : Data M b he Θ K ρ) (Z : R.X →₀ ℕ) (y : R.X) (a : closedForms R.X) : M.Space →L[ℂ] M.Space :=
  vanProj M a Z ∘L D.E a y

/-- The point with the coordinate `ζ`. -/
def PinKer.pt (ζ : ℂ) : R.X := k.χ.symm (k.χ y₀ + ζ / M.L)

/-- The vector of the moving pin at the coordinate `ζ`. -/
def Data.vec (ζ : ℂ) (a : closedForms R.X) : M.Space := D.T Z y₀ a (k.ℓ ζ)

theorem PinKer.pt_zero : k.pt 0 = y₀ := by
  rw [PinKer.pt, zero_div, add_zero, k.χ.left_inv k.src]

theorem e_eq (t : ℝ) : Twist.e t = exp (2 * Real.pi * I * t) := by
  rw [Twist.e]; congr 1; push_cast; ring

/-- **The step of one pin.** -/
theorem Data.vec_spec (a : closedForms R.X) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    c ≤ ‖D.vec k ζ a‖ ∧
      vanProj M a (Z + Finsupp.single (k.pt ζ) 1) = vanProj M a Z - lineProj (D.vec k ζ a) := by
  obtain ⟨G, hG⟩ := exists_isMult (ν := M.ν) (m := fun x => Twist.e (D.ψ a y₀ x))
    (Twist.contDiff_e.continuous.measurable.comp (D.prim a y₀).1) (B := 1) fun x => (Twist.norm_e _).le
  have h1 := k.spec a (D.ψ a y₀) (fun ζ => G (k.ℓ ζ)) _ _ (D.prim a y₀) (fun ζ => by
    filter_upwards [hG (k.ℓ ζ)] with x hx
    rw [hx, e_eq]) (vanProj_spec (D.finU a) Z) ζ hζ (vanProj_spec (D.finU a) _)
  have h2 : G (k.ℓ ζ) = D.E a y₀ (k.ℓ ζ) := by
    refine Lp.ext ?_
    filter_upwards [hG (k.ℓ ζ), D.phase a y₀ (k.ℓ ζ) (k.bd ζ hζ).2.2] with x h3 h4
    rw [h3, h4]
  simp only [h2] at h1
  exact h1

theorem Data.vec_mem (ζ : ℂ) (a : closedForms R.X) : D.vec k ζ a ∈ M.U a := vanProj_mem (D.finU a) Z _

end vectors

section divisors

/-- A divisor of positive degree contains a point. -/
theorem exists_split_divisor {X : Type} {Z : X →₀ ℕ} {k : ℕ} (h : Z.degree = k + 1) :
    ∃ (Z' : X →₀ ℕ) (x : X), Z = Z' + Finsupp.single x 1 ∧ Z'.degree = k := by
  classical
  have h0 : Z ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 h0
  have h1 : Finsupp.single x 1 ≤ Z := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.2 (by simpa using hx)
  refine ⟨Z - Finsupp.single x 1, x, (tsub_add_cancel_of_le h1).symm, ?_⟩
  have h2 := congrArg Finsupp.degree (tsub_add_cancel_of_le h1)
  rw [map_add, h, Finsupp.degree_single] at h2
  omega

end divisors

section families

/-- The constant of the vectors of a pin, in terms of the constant `K₁` of the projection. -/
def vecK (Θ e₁ ρ C K K₁ : ℝ) : ℝ := Real.exp ((Θ + e₁) * (1 + ρ)) * C * (4 * (1 * (K₁ * K)))

/-- The constants of the projections to the sections that vanish on a divisor, by the number of pins. -/
def vanK (Θ e₁ ρ C c K : ℝ) : ℕ → ℝ
  | 0 => K
  | k + 1 => vanK Θ e₁ ρ C c K k + 4 * (1 * (4 * (1 * (nrmK (vecK Θ e₁ ρ C K (vanK Θ e₁ ρ C c K k)) c *
      vecK Θ e₁ ρ C K (vanK Θ e₁ ρ C c K k))) * vecK Θ e₁ ρ C K (vanK Θ e₁ ρ C c K k)))

variable {M : MagLine R A} {b : Fin n → closedForms R.X} {e₁ : ℝ} {he : 0 ≤ e₁} {Θ K ρ C c c₁ : ℝ}
  (D : Data M b he Θ K ρ) (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 < c) (hρ : 0 ≤ ρ)

include hK hC in
theorem vecK_nonneg {K₁ : ℝ} (h : 0 ≤ K₁) : 0 ≤ vecK Θ e₁ ρ C K K₁ := by unfold vecK; positivity

include hK hC in
theorem vanK_nonneg (k : ℕ) : 0 ≤ vanK Θ e₁ ρ C c K k := by
  induction k with
  | zero => exact hK
  | succ k ih =>
    have h1 : 0 ≤ vecK Θ e₁ ρ C K (vanK Θ e₁ ρ C c K k) := vecK_nonneg hK hC ih
    have h2 : 0 ≤ nrmK (vecK Θ e₁ ρ C K (vanK Θ e₁ ρ C c K k)) c := nrmK_nonneg
    rw [vanK]
    positivity

include he hK hC hρ in
/-- A vector near `y` after the projection and the phase. -/
theorem Data.T_apply_fam {Z : R.X →₀ ℕ} {y : R.X} {Θ' K₁ : ℝ} (hK₁ : 0 ≤ K₁) (hΘ : 0 ≤ Θ') (hΘ' : Θ' + e₁ ≤ Θ)
    {dV : closedForms R.X → (Fin n → ℝ) →L[ℝ] M.Space →L[ℂ] M.Space}
    (hV : Fam (dir b) (box n) (opSize M.ν (strength M b he) Θ') K₁ (fun a => vanProj M a Z) dV) {ℓ : M.Space}
    (hℓ : ∀ᵐ x ∂M.ν, ρ < M.dist.r y x → ℓ x = 0) {η : ℝ} (hη : 0 ≤ η) (hB : ‖ℓ‖ ≤ C * η) :
    ∃ dw, Fam (dir b) (box n) (vcSize M.ν (strength M b he) Θ' y) (vecK Θ e₁ ρ C K K₁ * η)
      (fun a => D.T Z y a ℓ) dw := by
  obtain ⟨dT, hT⟩ := comp_fam hV (op_rate (D.famE y) hΘ') hK₁ hK he
  refine ⟨_, (apply_fam hT (by positivity) hΘ he hρ hℓ hB).mono ?_⟩
  unfold vecK
  have h1 : Real.exp ((Θ' + e₁) * (1 + ρ)) ≤ Real.exp ((Θ + e₁) * (1 + ρ)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  calc Real.exp ((Θ' + e₁) * (1 + ρ)) * (C * η) * (4 * (1 * (K₁ * K)))
      ≤ Real.exp ((Θ + e₁) * (1 + ρ)) * (C * η) * (4 * (1 * (K₁ * K))) := by gcongr
    _ = _ := by ring

include D hK hC hc hρ in
/-- **The projections to the sections that vanish on a divisor form a family**, with constants that depend
only on the number of the pins. -/
theorem van_fam {k₀ : ℕ} (hker : ∀ Z : R.X →₀ ℕ, Z.degree ≤ k₀ → ∀ y, Nonempty (PinKer M C c ρ c₁ Z y)) :
    ∀ (k : ℕ) (_ : k ≤ k₀ + 1) (_ : (k + 1) * e₁ ≤ Θ) (Z : R.X →₀ ℕ), Z.degree = k →
      ∃ dV, Fam (dir b) (box n) (opSize M.ν (strength M b he) (Θ - (k + 1) * e₁)) (vanK Θ e₁ ρ C c K k)
        (fun a => vanProj M a Z) dV := by
  intro k
  induction k with
  | zero =>
    intro _ _ Z hZ
    have h0 : Z = 0 := (Finsupp.degree_eq_zero_iff Z).1 hZ
    subst h0
    refine ⟨D.dB, (op_rate D.famB (by push_cast; linarith)).congr fun a => ?_⟩
    exact PinVec.eq_of_fixed (vanProj_spec (D.finU a) 0).1 (D.proj a) fun f => by
      rw [← (vanProj_spec (D.finU a) 0).2 f, ← D.mem a f]; rfl
  | succ k ih =>
    intro hk hΘ Z hZ
    push_cast at hΘ
    obtain ⟨Z', x, rfl, hZ'⟩ := exists_split_divisor hZ
    obtain ⟨dV, hV⟩ := ih (by omega) (by linarith) Z' hZ'
    obtain ⟨q⟩ := hker Z' (by omega) x
    have hK₁ : 0 ≤ vanK Θ e₁ ρ C c K k := vanK_nonneg hK hC k
    have hw0 : 0 ≤ vecK Θ e₁ ρ C K (vanK Θ e₁ ρ C c K k) := vecK_nonneg hK hC hK₁
    have hz : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
    have hr0 : 0 ≤ Θ - (k + 1) * e₁ := by linarith
    obtain ⟨dw, hw⟩ := D.T_apply_fam hK hC hρ hK₁ hr0 (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) he])
      hV (q.bd 0 hz).2.2 zero_le_one (by rw [mul_one]; exact (q.bd 0 hz).1)
    rw [mul_one] at hw
    obtain ⟨dd, hd⟩ := dual_fam hw hw0 hr0 hc fun a => (D.vec_spec q a hz).1
    have hr : Θ - ((k + 1 : ℕ) + 1) * e₁ + e₁ = Θ - (k + 1) * e₁ := by push_cast; ring
    have hN : 0 ≤ nrmK (vecK Θ e₁ ρ C K (vanK Θ e₁ ρ C c K k)) c := nrmK_nonneg
    rw [← hr] at hw hd
    obtain ⟨dr, hR⟩ := rank_fam hd hw (by positivity) hw0 he
    refine ⟨_, ((op_rate hV ?_).sub hR).congr fun a => ?_⟩
    · rw [← hr]; linarith
    · have h1 := (D.vec_spec q a hz).2
      rw [q.pt_zero] at h1
      rw [h1, lineProj_eq]
      rfl

end families

section secondQuantization

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The second quantization** of the operators on a finite dimensional subspace is linear. -/
theorem exists_secondQ (W : FockRep E F) (U : Submodule ℂ E) (hU : Module.Finite ℂ U) :
    ∃ G : (E →L[ℂ] E) →ₗ[ℂ] (F →L[ℂ] F), ∀ (T : E →L[ℂ] E) (u v : E), u ∈ U → v ∈ U →
      (∀ f, T f = ⟪v, f⟫_ℂ • u) → G T = W.cr u * W.a v := by
  let e := stdOrthonormalBasis ℂ U
  let G : (E →L[ℂ] E) →ₗ[ℂ] (F →L[ℂ] F) :=
    { toFun := fun T => ∑ i, ∑ j, ⟪(e i : E), T (e j)⟫_ℂ • (W.cr (e i) * W.a (e j))
      map_add' := fun S T => by
        simp only [add_apply, inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c T => by
        simp only [smul_apply, inner_smul_right, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  refine ⟨G, fun T u v hu hv hT => ?_⟩
  have h1 (x : E) (hx : x ∈ U) : ∑ i, ⟪(e i : E), x⟫_ℂ • (e i : E) = x := by
    have h2 := congrArg (Subtype.val) (e.sum_repr ⟨x, hx⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, e.repr_apply_apply] at h2
    exact h2
  have h2 : W.cr u = ∑ i, ⟪(e i : E), u⟫_ℂ • W.cr (e i) := by
    conv_lhs => rw [← h1 u hu]
    have h3 (s : Finset (Fin (Module.finrank ℂ U))) (c : Fin (Module.finrank ℂ U) → ℂ) :
        W.cr (∑ i ∈ s, c i • (e i : E)) = ∑ i ∈ s, c i • W.cr (e i) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp [FockRep.cr]
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, cr_add, cr_smul, ih]
    exact h3 _ _
  have h3 : W.a v = ∑ j, ⟪v, (e j : E)⟫_ℂ • W.a (e j) := by
    conv_lhs => rw [← h1 v hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [a_smul, inner_conj_symm]
  change ∑ i, ∑ j, ⟪(e i : E), T (e j)⟫_ℂ • (W.cr (e i) * W.a (e j)) = _
  rw [h2, h3, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hT, inner_smul_right, smul_mul_smul_comm, mul_comm]

end secondQuantization

end LocalHam

end LaughlinBerry

/-! ## The terms of the Hamiltonian -/

namespace LaughlinBerry

namespace LocalHam

section partial_divisors

variable {X : Type} {k : ℕ}

/-- The divisor of the first `m` points. -/
def part (z : Fin k → X) (m : ℕ) : X →₀ ℕ := ∑ i with i.val < m, Finsupp.single (z i) 1

theorem part_zero (z : Fin k → X) : part z 0 = 0 := by simp [part]

theorem part_last (z : Fin k → X) : part z k = divisor z := by
  rw [part, divisor, Finset.filter_true_of_mem fun i _ => i.2]

theorem part_succ (z : Fin k → X) (j : Fin k) : part z (j + 1) = part z j + Finsupp.single (z j) 1 := by
  have h : (Finset.univ.filter fun i : Fin k => i.val < j + 1) =
      insert j (Finset.univ.filter fun i : Fin k => i.val < j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [part, h, Finset.sum_insert (by simp), add_comm]
  rfl

theorem part_degree (z : Fin k → X) (m : ℕ) : (part z m).degree ≤ m := by
  rw [part, map_sum]
  simp only [Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one]
  have h : (Finset.univ.filter fun i : Fin k => i.val < m).card ≤ (Finset.range m).card :=
    Finset.card_le_card_of_injOn Fin.val (fun i hi => by simpa using hi)
      fun i _ i' _ hii => Fin.ext hii
  simpa using h

theorem divisor_degree (z : Fin k → X) : (divisor z).degree = k := by
  rw [divisor, map_sum]
  simp

end partial_divisors

section terms

variable {R : RefSurface} {A : ℝ} {n : ℕ} {M : MagLine R A} {b : Fin n → closedForms R.X} {e₁ : ℝ}
  {he : 0 ≤ e₁} {Θ K ρ C c c₁ : ℝ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {W : FockRep M.Space F} {κ : ℝ} (N : SurfNet M W κ) (D : Data M b he Θ K ρ) {k₀ : ℕ}
  (kr : ∀ Z : R.X →₀ ℕ, Z.degree ≤ k₀ → ∀ y, PinKer M C c ρ c₁ Z y) {k : ℕ}

variable (W) in
/-- The number operator of the vector `u`, normalized. -/
def pinOp (u : M.Space) : F →L[ℂ] F := W.cr (dual u) * W.a u

/-- The vector of the `j`-th pin. -/
def pinVec (hk : k ≤ k₀ + 1) (z : Fin k → R.X) (j : Fin k) (a : closedForms R.X) : M.Space :=
  D.vec (kr (part z j) ((part_degree z j).trans (by omega)) (z j)) 0 a

/-- The energies of the cells. -/
def enTerm (τ : Fin 2 → R.X → M.Space) (a : closedForms R.X) (x : N.Λ) : F →L[ℂ] F :=
  cellEnergy N τ x (D.T 0 (N.pt x) a)

/-- **The term of the Hamiltonian** at the cell `x`. -/
def term (τ : Fin 2 → R.X → M.Space) (hk : k ≤ k₀ + 1) (a : closedForms R.X) (z : Fin k → R.X) (x : N.Λ) :
    F →L[ℂ] F :=
  enTerm N D τ a x + ∑ j with N.cell (z j) = x, pinOp W (pinVec D kr hk z j a)

/-- The projections to the lines of the pins. -/
theorem pinVec_spec (hc : 0 < c) (hk : k ≤ k₀ + 1) (z : Fin k → R.X) (j : Fin k) (a : closedForms R.X) :
    pinVec D kr hk z j a ≠ 0 ∧ pinVec D kr hk z j a ∈ M.U a ∧
      vanProj M a (part z (j + 1)) = vanProj M a (part z j) - lineProj (pinVec D kr hk z j a) := by
  have h := D.vec_spec (kr (part z j) ((part_degree z j).trans (by omega)) (z j)) a
    (Metric.mem_ball_self (x := (0 : ℂ)) one_pos)
  rw [PinKer.pt_zero, ← part_succ] at h
  exact ⟨norm_pos_iff.1 (hc.trans_le h.1), D.vec_mem _ 0 a, h.2⟩

theorem dual_mem {U : Submodule ℂ M.Space} {u : M.Space} (h : u ∈ U) : dual u ∈ U := by
  rw [dual, real_smul_eq]; exact U.smul_mem _ h

variable (W) in
/-- The second quantization of the operators on the lowest level. -/
def secQ (a : closedForms R.X) : (M.Space →L[ℂ] M.Space) →ₗ[ℂ] (F →L[ℂ] F) :=
  (exists_secondQ W (M.U a) (D.finU a)).choose

theorem secQ_line {a : closedForms R.X} {u : M.Space} (hu : u ∈ M.U a) :
    secQ W D a (lineProj u) = pinOp W u :=
  (exists_secondQ W (M.U a) (D.finU a)).choose_spec _ _ _ (dual_mem hu) hu fun f => by
    rw [lineProj_eq, rankBil_apply]

/-- **The sum of the pin terms** depends only on the divisor. -/
theorem pin_sum (hc : 0 < c) (hk : k ≤ k₀ + 1) (z : Fin k → R.X) (a : closedForms R.X) :
    ∑ j, pinOp W (pinVec D kr hk z j a) = secQ W D a (vanProj M a 0 - vanProj M a (divisor z)) := by
  have h1 (j : Fin k) : pinOp W (pinVec D kr hk z j a) =
      secQ W D a (vanProj M a (part z j)) - secQ W D a (vanProj M a (part z (j + 1))) := by
    obtain ⟨-, h2, h3⟩ := pinVec_spec D kr hc hk z j a
    rw [← map_sub, h3, sub_sub_cancel, secQ_line D h2]
  rw [Finset.sum_congr rfl fun j _ => h1 j,
    Fin.sum_univ_eq_sum_range (fun j => secQ W D a (vanProj M a (part z j)) -
      secQ W D a (vanProj M a (part z (j + 1)))) k, Finset.sum_range_sub', ← map_sub, part_zero, part_last]

theorem term_sum (hc : 0 < c) (τ : Fin 2 → R.X → M.Space) (hk : k ≤ k₀ + 1) (a : closedForms R.X)
    (z : Fin k → R.X) : ∑ x, term N D kr τ hk a z x =
      ∑ x, enTerm N D τ a x + secQ W D a (vanProj M a 0 - vanProj M a (divisor z)) := by
  simp only [term]
  rw [Finset.sum_add_distrib, ← pin_sum D kr hc hk z a]
  congr 1
  exact Finset.sum_fiberwise Finset.univ (fun j => N.cell (z j)) fun j => pinOp W (pinVec D kr hk z j a)

/-! ### Self-adjointness -/

theorem star_cr (u : M.Space) : star (W.cr u) = W.a u := ContinuousLinearMap.adjoint_adjoint _

theorem star_a (u : M.Space) : star (W.a u) = W.cr u := rfl

theorem pinOp_sa (u : M.Space) : IsSelfAdjoint (pinOp W u) := by
  rw [pinOp, dual, cr_real_smul, smul_mul_assoc]
  refine IsSelfAdjoint.smul (IsSelfAdjoint.all _) ?_
  rw [IsSelfAdjoint, star_mul, star_a, star_cr]

theorem energyAt_sa (u v : M.Space) : IsSelfAdjoint (energyAt W u v) := by
  refine IsSelfAdjoint.sub ?_ ?_
  · rw [IsSelfAdjoint, star_smul, star_mul, star_mul, star_mul, star_a, star_a, star_cr, star_cr,
      mul_assoc, mul_assoc]
    simp
  · rw [IsSelfAdjoint, star_mul, star_a, star_cr]

theorem integral_sa {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {f : Y → F →L[ℂ] F}
    (h : ∀ y, IsSelfAdjoint (f y)) : IsSelfAdjoint (∫ y, f y ∂μ) := by
  have h1 := (starL' ℝ : (F →L[ℂ] F) ≃L[ℝ] (F →L[ℂ] F)).integral_comp_comm (μ := μ) f
  have h2 : (fun y => (starL' ℝ : (F →L[ℂ] F) ≃L[ℝ] (F →L[ℂ] F)) (f y)) = f :=
    funext fun y => (h y).star_eq
  rw [h2] at h1
  exact h1.symm

theorem term_sa (τ : Fin 2 → R.X → M.Space) (hk : k ≤ k₀ + 1) (a : closedForms R.X) (z : Fin k → R.X)
    (x : N.Λ) : IsSelfAdjoint (term N D kr τ hk a z x) := by
  refine IsSelfAdjoint.add (integral_sa fun y => energyAt_sa _ _) ?_
  exact isSelfAdjoint_sum _ fun j _ => pinOp_sa _

/-! ### The gap -/

theorem energy_integrable {τ : Fin 2 → R.X → M.Space} {B : ℝ} (hB : 0 ≤ B)
    (hτ : ∀ i, StronglyMeasurable (τ i)) (hτB : ∀ i y, ‖τ i y‖ ≤ B) (x : N.Λ)
    (T : M.Space →L[ℂ] M.Space) :
    IntegrableOn (fun y => energyAt W (T (τ 0 y)) (T (τ 1 y))) (N.cell ⁻¹' {x}) M.ν := by
  have hfin : IsFiniteMeasure M.ν := SurfNet.finite_ν M
  have b0 := cellVec_bdd N hB hτ hτB x 0
  have b1 := cellVec_bdd N hB hτ hτB x 1
  have i4 := integrable_quartic (W := W) (μ := M.ν.restrict (N.cell ⁻¹' {x})) (b0.apply T) (b1.apply T)
    (b1.apply T) (b0.apply T)
  have i2 := integrable_quad (W := W) (μ := M.ν.restrict (N.cell ⁻¹' {x})) (b0.apply T) (b0.apply T)
  refine IntegrableOn.congr_fun ((i4.smul (2 : ℂ)).sub i2) (fun y hy => ?_) (N.cell_meas x)
  have e (i : Fin 2) : cellVec N τ x i y = τ i y := indicator_of_mem hy _
  simp only [Pi.sub_apply, Pi.smul_apply, e, energyAt]

/-- The hypothesis on the test vectors: their projections are normalized jets. -/
def JetVec (M : MagLine R A) (τ : Fin 2 → R.X → M.Space) : Prop :=
  ∀ (a : closedForms R.X) (y : R.X) (ψ : R.X → ℝ) (v : Fin 2 → M.Space) (B : M.Space →L[ℂ] M.Space),
    M.PrimNear a y 1 ψ → (∀ i, IsPhase ψ (τ i y) (v i)) → IsStarProjection B →
    (∀ f, f ∈ M.U a ↔ B f = f) → M.NJet a y (B (v 0)) (B (v 1))

include kr in
/-- **The gap of the Hamiltonian.** -/
theorem term_gapped (hc : 0 < c) (hρ2 : 2 ≤ ρ) {τ : Fin 2 → R.X → M.Space} {B : ℝ} (hB : 0 ≤ B)
    (hτ : ∀ i, StronglyMeasurable (τ i)) (hτB : ∀ i y, ‖τ i y‖ ≤ B)
    (hτ1 : ∀ i y, ∀ᵐ x ∂M.ν, 1 < M.dist.r y x → τ i y x = 0) (hjet : JetVec M τ) (hk : k ≤ k₀ + 1)
    {δ : ℝ} (hgap : ∀ (a : closedForms R.X) (Y : R.X →₀ ℕ), Y.degree = k →
      ∀ (u : Fin 2 → R.X → M.Space), (∀ i, StronglyMeasurable (u i)) → (∃ C, ∀ i y, ‖u i y‖ ≤ C) →
      (∀ y, M.NJet a y (u 0 y) (u 1 y)) →
      ∀ e : Fin k → M.Space, Orthonormal ℂ e → (∀ j, e j ∈ M.U a) →
      (∀ f ∈ M.U a, f ∈ M.Uvan a Y ↔ ∀ j, ⟪e j, f⟫_ℂ = 0) →
      ∀ Nel : ℕ, Gapped (W.sector Nel)
        ((∫ y, energyAt W (u 0 y) (u 1 y) ∂M.ν) + ∑ j, W.cr (e j) * W.a (e j)) (M.P W a Y Nel) (-Nel) δ)
    (a : closedForms R.X) (z : Fin k → R.X) (Nel : ℕ) :
    Gapped (W.sector Nel) (∑ x, enTerm N D τ a x + secQ W D a (vanProj M a 0 - vanProj M a (divisor z)))
      (M.P W a (divisor z) Nel) (-Nel) δ := by
  let u (i : Fin 2) (y : R.X) : M.Space := D.T 0 (N.pt (N.cell y)) a (τ i y)
  have hum (i : Fin 2) : StronglyMeasurable (u i) :=
    TestVec.stronglyMeasurable_pieces (κ := N.cell) (fun x => N.cell_meas x)
      (fun x y => D.T 0 (N.pt x) a (τ i y))
      (fun x => (D.T 0 (N.pt x) a).continuous.comp_stronglyMeasurable (hτ i)) fun y => rfl
  have hub : ∃ C, ∀ i y, ‖u i y‖ ≤ C := by
    refine ⟨(∑ x, ‖D.T 0 (N.pt x) a‖) * B, fun i y => ?_⟩
    refine ((D.T 0 (N.pt (N.cell y)) a).le_opNorm _).trans ?_
    refine mul_le_mul ?_ (hτB i y) (norm_nonneg _) (Finset.sum_nonneg fun x _ => norm_nonneg _)
    exact Finset.single_le_sum (f := fun x => ‖D.T 0 (N.pt x) a‖) (fun x _ => norm_nonneg _)
      (Finset.mem_univ (N.cell y))
  have hun (y : R.X) : M.NJet a y (u 0 y) (u 1 y) := by
    have hy := N.near y
    refine hjet a y (D.ψ a (N.pt (N.cell y))) (fun i => D.E a (N.pt (N.cell y)) (τ i y)) (vanProj M a 0)
      (PrimNear.mono (D.prim a _) (by linarith) zero_le_one) (fun i => ?_)
      (vanProj_spec (D.finU a) 0).1 (vanProj_spec (D.finU a) 0).2
    have h1 : ∀ᵐ x ∂M.ν, ρ < M.dist.r (N.pt (N.cell y)) x → τ i y x = 0 := by
      filter_upwards [hτ1 i y] with x hx hx'
      refine hx ?_
      have := M.dist.tri (N.pt (N.cell y)) y x
      linarith
    filter_upwards [D.phase a _ _ h1] with x hx
    rw [hx, e_eq]
  -- the pins
  have hsp (j : Fin k) := pinVec_spec D kr hc hk z j a
  obtain ⟨h1, -, h3⟩ := lineProj_step (B := fun m => vanProj M a (part z m))
    (w := fun j => pinVec D kr hk z j a) (fun m _ => (vanProj_spec (D.finU a) _).1)
    (fun j => (hsp j).1) fun j => (hsp j).2.2
  have hop (j : Fin k) : W.cr (((‖pinVec D kr hk z j a‖⁻¹ : ℝ) : ℂ) • pinVec D kr hk z j a) *
      W.a (((‖pinVec D kr hk z j a‖⁻¹ : ℝ) : ℂ) • pinVec D kr hk z j a) =
        pinOp W (pinVec D kr hk z j a) := by
    rw [← real_smul_eq, cr_real_smul, a_real_smul, smul_mul_smul_comm, pinOp, dual, cr_real_smul,
      smul_mul_assoc, innerBil_self, sq, mul_inv]
  have hG := hgap a (divisor z) (divisor_degree z) u hum hub hun _ h1
    (fun j => (M.U a).smul_mem _ (hsp j).2.1) (fun f hf => by
      have h4 := h3 f (by
        simp only [part_zero]
        exact ((vanProj_spec (D.finU a) 0).2 f).1 hf)
      rw [part_last] at h4
      rw [← h4]
      exact (vanProj_spec (D.finU a) _).2 f) Nel
  rw [Finset.sum_congr rfl fun j _ => hop j, pin_sum D kr hc hk z a] at hG
  have hint : ∫ y, energyAt W (u 0 y) (u 1 y) ∂M.ν = ∑ x, enTerm N D τ a x := by
    have h5 : (⋃ x : N.Λ, N.cell ⁻¹' {x}) = univ := by
      ext y; simp
    have hi (x : N.Λ) : IntegrableOn (fun y => energyAt W (u 0 y) (u 1 y)) (N.cell ⁻¹' {x}) M.ν := by
      refine (energy_integrable N hB hτ hτB x (D.T 0 (N.pt x) a)).congr_fun (fun y hy => ?_) (N.cell_meas x)
      have : N.cell y = x := hy
      simp only [u, this]
    rw [← setIntegral_univ, ← h5, integral_iUnion_fintype (fun x => N.cell_meas x)
      (fun x x' hx => by
        refine Set.disjoint_left.2 fun y hy hy' => hx ?_
        exact (show N.cell y = x from hy).symm.trans hy') hi]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine setIntegral_congr_fun (N.cell_meas x) fun y hy => ?_
    have : N.cell y = x := hy
    simp only [u, this]
  rw [hint] at hG
  exact hG

end terms

end LocalHam

end LaughlinBerry

/-! ## Gauge covariance of the terms -/

namespace LaughlinBerry

namespace LocalHam

section sections

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] (M : LineData X)
  {a c : closedForms X} {f : X → ℝ}

/-- Multiplication by the phase of `f` changes the flux by `df`. -/
theorem twist_mul {s : M.E.ι → X → ℂ} (hs : M.IsTwisted a s) (hc : IsDiff c f) :
    M.IsTwisted (a + c) fun i x => Twist.e (f x) * s i x := by
  have hsm (i : M.E.ι) : ContDiffOn ℝ ∞ (fun z => Twist.e (f ((M.E.chart i).symm z))) (M.E.chart i).target :=
    Twist.contDiff_e.comp_contDiffOn (hc.1 _ (M.E.chart_hol i))
  refine ⟨⟨fun i => (hsm i).mul (hs.1.smooth i), fun i j x hx => ?_, fun i x hx => ?_⟩, fun i x hx => ?_⟩
  · simp only [hs.1.change i j x hx]; ring
  · simp only [hs.1.zero i x hx, mul_zero]
  · have hz := (M.E.chart i).map_source hx
    have hn := (M.E.chart i).open_target.mem_nhds hz
    have h1 := hs.2 i x hx
    rw [HolLine.dbar, ite_eq_left hx] at h1 ⊢
    have d1 : DifferentiableAt ℝ (fun z => f ((M.E.chart i).symm z)) (M.E.chart i x) :=
      ((hc.1 _ (M.E.chart_hol i)).contDiffAt hn).differentiableAt (by simp)
    have d2 : DifferentiableAt ℝ (fun z => Twist.e (f ((M.E.chart i).symm z))) (M.E.chart i x) :=
      ((hsm i).contDiffAt hn).differentiableAt (by simp)
    have d3 : DifferentiableAt ℝ (fun z => s i ((M.E.chart i).symm z)) (M.E.chart i x) :=
      ((hs.1.smooth i).contDiffAt hn).differentiableAt (by simp)
    rw [dbarC_mul d2 d3, h1, Twist.dbarC_e d1, ← hc.2 _ (M.E.chart_hol i) _ hz, (M.E.chart i).left_inv hx]
    have h2 : (a + c).1 (M.E.chart i) (M.E.chart i x) =
      a.1 (M.E.chart i) (M.E.chart i x) + c.1 (M.E.chart i) (M.E.chart i x) := rfl
    rw [h2]
    ring

variable {M} in
theorem van_mul {s : M.E.ι → X → ℂ} {p : X} {m : ℕ} (h : M.VanishTo s p m) :
    M.VanishTo (fun i x => Twist.e (f x) * s i x) p m := by
  refine Asymptotics.isBigO_norm_left.1 ?_
  simp only [norm_mul, Twist.norm_e, one_mul]
  exact Asymptotics.isBigO_norm_left.2 h

variable [IsManifold 𝓘(ℂ) ω X] {M}

theorem mem_van {V : M.Space ≃ₗᵢ[ℂ] M.Space} (hc : IsDiff c f)
    (hV : M.IsMul (fun x => exp (2 * Real.pi * I * f x)) V) {Z : X →₀ ℕ} {u : M.Space}
    (hu : u ∈ M.Uvan a Z) : V u ∈ M.Uvan (a + c) Z := by
  obtain ⟨s, ⟨hs, hus⟩, hsZ⟩ := (M.mem_Uvan_iff a Z u).1 hu
  refine (M.mem_Uvan_iff (a + c) Z (V u)).2 ⟨_, ⟨twist_mul M hs hc, ?_⟩, fun p => van_mul (hsZ p)⟩
  filter_upwards [hV u, hus] with x h1 h2
  rw [h1, h2, LineData.flat, LineData.flat, e_eq]
  ring

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) ω X] in
theorem isDiff_neg (hc : IsDiff c f) : IsDiff (-c) fun x => -f x := by
  refine ⟨fun χ hχ => (hc.1 χ hχ).neg, fun χ hχ z hz => ?_⟩
  have h1 : (-c).1 χ z = -c.1 χ z := rfl
  rw [h1, hc.2 χ hχ z hz, dbarC, dbarC]
  have h2 : (fun ζ => ((-f (χ.symm ζ) : ℝ) : ℂ)) = fun ζ => -(f (χ.symm ζ) : ℂ) := by
    funext ζ; push_cast; rfl
  rw [h2, fderiv_fun_neg, neg_apply, neg_apply]
  ring

omit [IsManifold 𝓘(ℂ) ω X] in
theorem isMul_symm {V : M.Space ≃ₗᵢ[ℂ] M.Space}
    (hV : M.IsMul (fun x => exp (2 * Real.pi * I * f x)) V) :
    M.IsMul (fun x => exp (2 * Real.pi * I * ((-f x : ℝ) : ℂ))) V.symm := by
  intro g
  have h1 := hV (V.symm g)
  rw [V.apply_symm_apply] at h1
  filter_upwards [h1] with x h2
  rw [h2, ← mul_assoc, ← Complex.exp_add]
  have h3 : 2 * Real.pi * I * ((-f x : ℝ) : ℂ) + 2 * Real.pi * I * f x = 0 := by push_cast; ring
  rw [h3, Complex.exp_zero, one_mul]

end sections

section covariance

variable {R : RefSurface} {A : ℝ} {n : ℕ} {M : MagLine R A} {b : Fin n → closedForms R.X} {e₁ : ℝ}
  {he : 0 ≤ e₁} {Θ K ρ C c₀ c₁ : ℝ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {W : FockRep M.Space F} {κ : ℝ} (N : SurfNet M W κ) (D : Data M b he Θ K ρ) {k₀ : ℕ}
  (kr : ∀ Z : R.X →₀ ℕ, Z.degree ≤ k₀ → ∀ y, PinKer M C c₀ ρ c₁ Z y) {k : ℕ}
  {a c : closedForms R.X} {f : R.X → ℝ} {V : M.Space ≃ₗᵢ[ℂ] M.Space} {Γ : F ≃ₗᵢ[ℂ] F}

include D in
/-- The projections are covariant. -/
theorem vanProj_gauge (hc : IsDiff c f) (hV : M.IsMul (fun x => exp (2 * Real.pi * I * f x)) V)
    (Z : R.X →₀ ℕ) (u : M.Space) : vanProj M (a + c) Z (V u) = V (vanProj M a Z u) := by
  obtain ⟨hB, hBm⟩ := vanProj_spec (D.finU a) Z
  obtain ⟨hB', hBm'⟩ := vanProj_spec (D.finU (a + c)) Z
  have h1 : vanProj M (a + c) Z (V (vanProj M a Z u)) = V (vanProj M a Z u) :=
    (hBm' _).1 (mem_van hc hV ((hBm _).2 (PinVec.proj_proj hB u)))
  have h2 : vanProj M (a + c) Z (V (u - vanProj M a Z u)) = 0 := by
    set y := vanProj M (a + c) Z (V (u - vanProj M a Z u)) with hy
    have hyf : vanProj M (a + c) Z y = y := PinVec.proj_proj hB' _
    have h3 : V.symm y ∈ M.Uvan a Z := by
      have h4 := mem_van (V := V.symm) (isDiff_neg hc) (isMul_symm hV) ((hBm' y).2 hyf)
      rwa [add_neg_cancel_right] at h4
    have h5 : ⟪y, y⟫_ℂ = 0 := by
      calc ⟪y, y⟫_ℂ = ⟪y, V (u - vanProj M a Z u)⟫_ℂ := by
            conv_lhs => rw [hy]
            rw [← hy, ← PinVec.proj_symm hB', hyf]
        _ = ⟪V.symm y, u - vanProj M a Z u⟫_ℂ := by
            rw [← V.inner_map_map (V.symm y), V.apply_symm_apply]
        _ = ⟪vanProj M a Z (V.symm y), u - vanProj M a Z u⟫_ℂ := by rw [(hBm _).1 h3]
        _ = 0 := by
            rw [PinVec.proj_symm hB, map_sub, PinVec.proj_proj hB, sub_self, inner_zero_right]
    exact inner_self_eq_zero.1 h5
  rw [map_sub, map_sub, h1, sub_eq_zero] at h2
  exact h2

/-- The vectors near a point are covariant, up to a phase. -/
theorem T_gauge (hc : IsDiff c f) (hV : M.IsMul (fun x => exp (2 * Real.pi * I * f x)) V)
    (Z : R.X →₀ ℕ) (y : R.X) {ℓ : M.Space} (hℓ : ∀ᵐ x ∂M.ν, ρ < M.dist.r y x → ℓ x = 0) :
    D.T Z y (a + c) ℓ = Twist.e (-f y) • V (D.T Z y a ℓ) := by
  have h1 : D.E (a + c) y ℓ = Twist.e (-f y) • V (D.E a y ℓ) := by
    refine Lp.ext ?_
    filter_upwards [D.phase (a + c) y ℓ hℓ, D.phase a y ℓ hℓ, hV (D.E a y ℓ),
      Lp.coeFn_smul (Twist.e (-f y)) (V (D.E a y ℓ)), hℓ] with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.smul_apply, h3, h2, smul_eq_mul]
    by_cases hx : M.dist.r y x ≤ ρ
    · rw [D.prim_diff a c f y x hc hx, sub_eq_add_neg, Twist.e_add, Twist.e_add, e_eq (f x)]
      ring
    · rw [h5 (not_le.1 hx)]; simp
  rw [Data.T, Data.T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, map_smul,
    vanProj_gauge D hc hV]

theorem lift_cr (h : W.IsLift V Γ) (u : M.Space) (ψ : F) : Γ (W.cr u ψ) = W.cr (V u) (Γ ψ) := by
  refine ext_inner_right ℂ fun φ => ?_
  calc ⟪Γ (W.cr u ψ), φ⟫_ℂ = ⟪W.cr u ψ, Γ.symm φ⟫_ℂ := by
        rw [← Γ.inner_map_map (W.cr u ψ), Γ.apply_symm_apply]
    _ = ⟪ψ, W.a u (Γ.symm φ)⟫_ℂ := FockAlg.inner_cr_left W _ _ _
    _ = ⟪Γ ψ, W.a (V u) φ⟫_ℂ := by rw [← Γ.inner_map_map ψ, h.2, Γ.apply_symm_apply]
    _ = _ := (FockAlg.inner_cr_left W _ _ _).symm

theorem phase_mul_conj {θ : ℂ} (hθ : ‖θ‖ = 1) : θ * conj θ = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, hθ]; simp

theorem quad_phase {θ : ℂ} (hθ : ‖θ‖ = 1) (u v : M.Space) :
    W.cr (θ • u) * W.a (θ • v) = W.cr u * W.a v := by
  rw [cr_smul, a_smul, smul_mul_smul_comm, phase_mul_conj hθ, one_smul]

theorem quart_phase {θ : ℂ} (hθ : ‖θ‖ = 1) (u v : M.Space) :
    W.cr (θ • u) * W.cr (θ • v) * W.a (θ • v) * W.a (θ • u) = W.cr u * W.cr v * W.a v * W.a u := by
  rw [mul_assoc (W.cr (θ • u)), quad_phase hθ, cr_smul, a_smul, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, smul_smul, mul_comm (conj θ), phase_mul_conj hθ, one_smul]
  simp only [mul_assoc]

theorem energy_phase {θ : ℂ} (hθ : ‖θ‖ = 1) (u v : M.Space) :
    energyAt W (θ • u) (θ • v) = energyAt W u v := by
  rw [energyAt, quart_phase hθ, quad_phase hθ, energyAt]

omit [CompleteSpace F] in
theorem op_mul_apply (S T : F →L[ℂ] F) (ψ : F) : (S * T) ψ = S (T ψ) := rfl

theorem energy_lift (h : W.IsLift V Γ) (u v : M.Space) (ψ : F) :
    energyAt W (V u) (V v) (Γ ψ) = Γ (energyAt W u v ψ) := by
  simp only [energyAt, sub_apply, smul_apply, op_mul_apply, map_sub, map_smul, lift_cr h, h.2]

theorem dual_gauge {θ : ℂ} (hθ : ‖θ‖ = 1) (u : M.Space) : dual (θ • V u) = θ • V (dual u) := by
  have h1 : ‖θ • V u‖ = ‖u‖ := by rw [norm_smul, hθ, one_mul, V.norm_map]
  rw [dual, dual, innerBil_self, innerBil_self, h1, real_smul_eq, real_smul_eq, map_smul, smul_comm]

theorem pinOp_gauge (h : W.IsLift V Γ) {θ : ℂ} (hθ : ‖θ‖ = 1) (u : M.Space) (ψ : F) :
    pinOp W (θ • V u) (Γ ψ) = Γ (pinOp W u ψ) := by
  rw [pinOp, dual_gauge hθ, quad_phase hθ, pinOp, op_mul_apply, op_mul_apply, lift_cr h, h.2]

theorem enTerm_gauge (hc : IsDiff c f) (hV : M.IsMul (fun x => exp (2 * Real.pi * I * f x)) V)
    (h : W.IsLift V Γ) (hρ2 : 2 ≤ ρ) {τ : Fin 2 → R.X → M.Space} {B : ℝ} (hB : 0 ≤ B)
    (hτ : ∀ i, StronglyMeasurable (τ i)) (hτB : ∀ i y, ‖τ i y‖ ≤ B)
    (hτ1 : ∀ i y, ∀ᵐ x ∂M.ν, 1 < M.dist.r y x → τ i y x = 0) (x : N.Λ) (ψ : F) :
    enTerm N D τ (a + c) x (Γ ψ) = Γ (enTerm N D τ a x ψ) := by
  rw [enTerm, cellEnergy, ContinuousLinearMap.integral_apply (energy_integrable N hB hτ hτB x _), enTerm,
    cellEnergy, ContinuousLinearMap.integral_apply (energy_integrable N hB hτ hτB x _)]
  refine Eq.trans ?_ (Γ.toContinuousLinearEquiv.integral_comp_comm _)
  refine setIntegral_congr_fun (N.cell_meas x) fun y hy => ?_
  have hyx : N.cell y = x := hy
  have h1 (i : Fin 2) : D.T 0 (N.pt x) (a + c) (τ i y) =
      Twist.e (-f (N.pt x)) • V (D.T 0 (N.pt x) a (τ i y)) := by
    refine T_gauge D hc hV 0 (N.pt x) ?_
    filter_upwards [hτ1 i y] with q hq hq'
    refine hq ?_
    have h2 := M.dist.tri (N.pt x) y q
    have h3 := N.near y
    rw [hyx] at h3
    linarith
  change energyAt W _ _ (Γ ψ) = Γ _
  rw [h1, h1, energy_phase (Twist.norm_e _), energy_lift h]

/-- **Gauge covariance of the terms.** -/
theorem term_gauge (hc : IsDiff c f) (hV : M.IsMul (fun x => exp (2 * Real.pi * I * f x)) V)
    (h : W.IsLift V Γ) (hρ2 : 2 ≤ ρ) {τ : Fin 2 → R.X → M.Space} {B : ℝ} (hB : 0 ≤ B)
    (hτ : ∀ i, StronglyMeasurable (τ i)) (hτB : ∀ i y, ‖τ i y‖ ≤ B)
    (hτ1 : ∀ i y, ∀ᵐ x ∂M.ν, 1 < M.dist.r y x → τ i y x = 0) (hk : k ≤ k₀ + 1) (z : Fin k → R.X)
    (x : N.Λ) (ψ : F) : term N D kr τ hk (a + c) z x (Γ ψ) = Γ (term N D kr τ hk a z x ψ) := by
  rw [term, term, add_apply, add_apply, map_add, enTerm_gauge N D hc hV h hρ2 hB hτ hτB hτ1, sum_apply,
    sum_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : pinVec D kr hk z j (a + c) = Twist.e (-f (z j)) • V (pinVec D kr hk z j a) :=
    T_gauge D hc hV _ _ ((kr _ _ _).bd 0 (Metric.mem_ball_self one_pos)).2.2
  rw [h1, pinOp_gauge h (Twist.norm_e _)]

end covariance

end LocalHam

end LaughlinBerry

/-! ## The terms as families, and the shift of the pins -/

namespace LaughlinBerry

namespace LocalHam

section rates

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {𝔞 : Type} [AddCommGroup 𝔞]
  {j : P →+ 𝔞} {U : Set P}

theorem vc_rate {X : Type} [MeasurableSpace X] {ν : Measure X} {d : DistFun X} {e₁ : ℝ} {w : Strength P d e₁}
    {Θ Θ' K : ℝ} {z : X} {u : 𝔞 → Lp ℂ 2 ν} {du : 𝔞 → P →L[ℝ] Lp ℂ 2 ν}
    (h : Fam j U (vcSize ν w Θ' z) K u du) (hΘ : Θ ≤ Θ') : Fam j U (vcSize ν w Θ z) K u du :=
  ⟨fun a => vcSize_p_rate hΘ (h.bd a), h.smooth, h.deriv, fun a t ht => vcSize_p_rate hΘ (h.dp a t ht),
    fun a t ht => vcSize_q_rate hΘ (h.dq a t ht), fun a s hs => vcSize_q_rate hΘ (h.diff a s hs),
    fun a s hs t ht => vcSize_q_rate hΘ (h.ddiff a s hs t ht)⟩

theorem lo_consts {κ : ℝ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {N : Net κ F} {C C' : ℕ → ℝ} {hC : ∀ m, 0 ≤ C m} {hC' : ∀ m, 0 ≤ C' m} (hCC : ∀ m, C m ≤ C' m) {x : N.Λ}
    {w : P → ℝ} {hw : ∀ s, 0 ≤ w s} {K : ℝ} (hK : 0 ≤ K) {Φ : 𝔞 → F →L[ℂ] F} {dΦ : 𝔞 → P →L[ℝ] F →L[ℂ] F}
    (h : Fam j U (loSize N C hC x w hw) K Φ dΦ) : Fam j U (loSize N C' hC' x w hw) K Φ dΦ := by
  have hp (T : F →L[ℂ] F) (hT : (loSize N C hC x w hw).p K T) : (loSize N C' hC' x w hw).p K T :=
    Net.Local.weaken hT fun m => mul_le_mul_of_nonneg_right (hCC m) hK
  have hq (s : P) (T : F →L[ℂ] F) (hT : (loSize N C hC x w hw).q s K T) : (loSize N C' hC' x w hw).q s K T :=
    Net.Local.weaken hT fun m => mul_le_mul_of_nonneg_right (hCC m) (mul_nonneg hK (hw s))
  exact ⟨fun a => hp _ (h.bd a), h.smooth, h.deriv, fun a t ht => hp _ (h.dp a t ht),
    fun a t ht => hq _ _ (h.dq a t ht), fun a s hs => hq _ _ (h.diff a s hs),
    fun a s hs t ht => hq _ _ (h.ddiff a s hs t ht)⟩

end rates

section pins

variable {R : RefSurface} {A : ℝ} {n : ℕ} {M : MagLine R A} {b : Fin n → closedForms R.X} {e₁ : ℝ}
  {he : 0 ≤ e₁} {Θ K ρ C c c₁ : ℝ} (D : Data M b he Θ K ρ) {k₀ : ℕ}

/-- One constant for the vectors of all pins. -/
def pinK (Θ e₁ ρ C c K : ℝ) (k₀ : ℕ) : ℝ := ∑ i ∈ Finset.range (k₀ + 1), vecK Θ e₁ ρ C K (vanK Θ e₁ ρ C c K i)

theorem pinK_nonneg (hK : 0 ≤ K) (hC : 0 ≤ C) : 0 ≤ pinK Θ e₁ ρ C c K k₀ :=
  Finset.sum_nonneg fun i _ => vecK_nonneg hK hC (vanK_nonneg hK hC i)

include D in
theorem near_fam (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 < c) (hρ : 0 ≤ ρ)
    (kr : ∀ Z : R.X →₀ ℕ, Z.degree ≤ k₀ → ∀ y, PinKer M C c ρ c₁ Z y) {r : ℝ} (hr : 0 ≤ r)
    (hrΘ : r + (k₀ + 1) * e₁ ≤ Θ) {Z : R.X →₀ ℕ} (hZ : Z.degree ≤ k₀) {y : R.X} {ℓ : M.Space}
    (hℓ : ∀ᵐ x ∂M.ν, ρ < M.dist.r y x → ℓ x = 0) {η : ℝ} (hη : 0 ≤ η) (hB : ‖ℓ‖ ≤ C * η) :
    ∃ dw, Fam (dir b) (box n) (vcSize M.ν (strength M b he) r y) (pinK Θ e₁ ρ C c K k₀ * η)
      (fun a => D.T Z y a ℓ) dw := by
  have h1 : ((Z.degree : ℝ) + 1) * e₁ ≤ (k₀ + 1) * e₁ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hZ) he
  have h2 : (0 : ℝ) ≤ Z.degree * e₁ := mul_nonneg (Nat.cast_nonneg _) he
  obtain ⟨dV, hV⟩ := van_fam D hK hC hc hρ (fun Z hZ y => ⟨kr Z hZ y⟩) Z.degree (by omega) (by linarith) Z rfl
  obtain ⟨dw, hw⟩ := D.T_apply_fam hK hC hρ (vanK_nonneg hK hC Z.degree) (by linarith) (by linarith) hV hℓ hη hB
  refine ⟨dw, (vc_rate hw (by linarith)).mono (mul_le_mul_of_nonneg_right ?_ hη)⟩
  exact Finset.single_le_sum (f := fun i => vecK Θ e₁ ρ C K (vanK Θ e₁ ρ C c K i))
    (fun i _ => vecK_nonneg hK hC (vanK_nonneg hK hC i)) (Finset.mem_range.2 (by omega))

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {W : FockRep M.Space F} {κ : ℝ} (N : SurfNet M W κ)

/-- The hypothesis on the products of two vectors near `y`: they are local. -/
def QuadLoc (N : SurfNet M W κ) (r : ℝ) (Cp : ℕ → ℝ) : Prop :=
  ∀ (y : R.X) (u v : M.Space) (K K' : ℝ), ‖Tame.W M.ν M.dist r y u‖ ≤ K → ‖Tame.W M.ν M.dist r y v‖ ≤ K' →
    N.Local Cp (N.cell y) (K * K') (W.cr u * W.a v)

/-- The constant of the normalized vector. -/
def duK (K c : ℝ) : ℝ := 4 * (1 * (nrmK K c * K))

theorem duK_nonneg {K c : ℝ} (hK : 0 ≤ K) : 0 ≤ duK K c := by
  unfold duK
  have : 0 ≤ nrmK K c := nrmK_nonneg
  positivity

/-- The constant of the shift of a pin. -/
def shK (K c : ℝ) : ℝ := 4 * (1 * (difK K c * K)) + 4 * (1 * (duK K c * K))

theorem difK_nonneg {K c : ℝ} (hK : 0 ≤ K) : 0 ≤ difK K c := by
  unfold difK
  have : 0 ≤ nrmK K c := nrmK_nonneg
  positivity

theorem shK_nonneg {K c : ℝ} (hK : 0 ≤ K) : 0 ≤ shK K c := by
  have h1 : 0 ≤ difK K c := difK_nonneg hK
  have h2 : 0 ≤ duK K c := duK_nonneg hK
  unfold shK
  positivity

/-- **The number operator of a pin** as a family. -/
theorem pinOp_fam (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 < c) (hρ : 0 ≤ ρ)
    (kr : ∀ Z : R.X →₀ ℕ, Z.degree ≤ k₀ → ∀ y, PinKer M C c ρ c₁ Z y) {r : ℝ} (hr : 0 ≤ r)
    (hrΘ : r + (k₀ + 1) * e₁ ≤ Θ) {Cp : ℕ → ℝ} (hCp : ∀ m, 0 ≤ Cp m) (hq : QuadLoc N r Cp) {Z : R.X →₀ ℕ}
    (hZ : Z.degree ≤ k₀) {y : R.X} (q : PinKer M C c ρ c₁ Z y) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    ∃ d, Fam (dir b) (box n) (loz N hCp (N.cell y) (strength M b he) y)
      (4 * (1 * (duK (pinK Θ e₁ ρ C c K k₀) c * pinK Θ e₁ ρ C c K k₀)))
      (fun a => pinOp W (D.vec q ζ a)) d := by
  have hP : 0 ≤ pinK Θ e₁ ρ C c K k₀ := pinK_nonneg hK hC
  obtain ⟨dw, hw⟩ := near_fam D hK hC hc hρ kr hr hrΘ hZ (q.bd ζ hζ).2.2 zero_le_one
    (by rw [mul_one]; exact (q.bd ζ hζ).1)
  rw [mul_one] at hw
  obtain ⟨dd, hd⟩ := dual_fam hw hP hr hc fun a => (D.vec_spec q a hζ).1
  exact quad_fam N hCp (hq y) hd hw (duK_nonneg hP) hP

theorem ell_sub_le {Z : R.X →₀ ℕ} {y : R.X} (q : PinKer M C c ρ c₁ Z y) {ζ : ℂ}
    (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) : ‖q.ℓ ζ - q.ℓ 0‖ ≤ C * ‖ζ‖ := by
  have h := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := q.ℓ) (C := C)
    (fun ξ hξ => (q.smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hξ)).differentiableAt (by simp))
    (fun ξ hξ => (q.bd ξ hξ).2.1) (Metric.mem_ball_self one_pos) hζ
  rwa [sub_zero] at h

/-- **A small displacement of one pin.** -/
theorem pinOp_sub_fam (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 < c) (hρ : 0 ≤ ρ)
    (kr : ∀ Z : R.X →₀ ℕ, Z.degree ≤ k₀ → ∀ y, PinKer M C c ρ c₁ Z y) {r : ℝ} (hr : 0 ≤ r)
    (hrΘ : r + (k₀ + 1) * e₁ ≤ Θ) {Cp : ℕ → ℝ} (hCp : ∀ m, 0 ≤ Cp m) (hq : QuadLoc N r Cp) {Z : R.X →₀ ℕ}
    (hZ : Z.degree ≤ k₀) {y : R.X} (q : PinKer M C c ρ c₁ Z y) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1)
    {η : ℝ} (hη : ‖ζ‖ ≤ η) :
    ∃ d, Fam (dir b) (box n) (loz N hCp (N.cell y) (strength M b he) y) (shK (pinK Θ e₁ ρ C c K k₀) c * η)
      (fun a => pinOp W (D.vec q ζ a) - pinOp W (D.vec q 0 a)) d := by
  have hP : 0 ≤ pinK Θ e₁ ρ C c K k₀ := pinK_nonneg hK hC
  have hη0 : 0 ≤ η := (norm_nonneg ζ).trans hη
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hv {ξ : ℂ} (hξ : ξ ∈ Metric.ball (0 : ℂ) 1) := near_fam D hK hC hc hρ kr hr hrΘ hZ (q.bd ξ hξ).2.2
    zero_le_one (by rw [mul_one]; exact (q.bd ξ hξ).1)
  simp only [mul_one] at hv
  obtain ⟨d0, f0⟩ := hv h0
  obtain ⟨d1, f1⟩ := hv hζ
  obtain ⟨d2, f2⟩ := near_fam D hK hC hc hρ kr hr hrΘ hZ (y := y) (ℓ := q.ℓ ζ - q.ℓ 0) (by
      filter_upwards [(q.bd ζ hζ).2.2, (q.bd 0 h0).2.2, Lp.coeFn_sub (q.ℓ ζ) (q.ℓ 0)] with x h1 h2 h3 hx
      rw [h3, Pi.sub_apply, h1 hx, h2 hx, sub_zero]) hη0
    ((ell_sub_le q hζ).trans (mul_le_mul_of_nonneg_left hη hC))
  have f2' : Fam (dir b) (box n) (vcSize M.ν (strength M b he) r y) (pinK Θ e₁ ρ C c K k₀ * η)
      (fun a => D.T Z y a (q.ℓ ζ) - D.T Z y a (q.ℓ 0)) d2 := f2.congr fun a => (map_sub _ _ _).symm
  obtain ⟨d3, f3⟩ := dual_fam f0 hP hr hc fun a => (D.vec_spec q a h0).1
  obtain ⟨d4, f4⟩ := dual_sub_fam f0 f1 f2' hP hη0 hr hc (fun a => (D.vec_spec q a h0).1)
    fun a => (D.vec_spec q a hζ).1
  obtain ⟨d5, f5⟩ := quad_fam N hCp (hq y) f4 f1 (mul_nonneg (difK_nonneg hP) hη0) hP
  obtain ⟨d6, f6⟩ := quad_fam N hCp (hq y) f3 f2' (duK_nonneg hP) (mul_nonneg hP hη0)
  refine ⟨_, ((f5.add f6).mono (le_of_eq ?_)).congr fun a => ?_⟩
  · unfold shK duK; ring
  · change W.cr (dual (D.T Z y a (q.ℓ ζ))) * W.a (D.T Z y a (q.ℓ ζ)) -
      W.cr (dual (D.T Z y a (q.ℓ 0))) * W.a (D.T Z y a (q.ℓ 0)) = _
    rw [FockAlg.cr_sub, FockAlg.a_sub, sub_mul, mul_sub]
    abel

/-! ### The terms -/

/-- **The terms form local families.** -/
theorem term_fam (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 < c) (hρ : 0 ≤ ρ)
    (kr : ∀ Z : R.X →₀ ℕ, Z.degree ≤ k₀ → ∀ y, PinKer M C c ρ c₁ Z y) {r : ℝ} (hr : 0 ≤ r)
    (hrΘ : r + (k₀ + 1) * e₁ ≤ Θ) {Cp : ℕ → ℝ} (hCp : ∀ m, 0 ≤ Cp m) (hq : QuadLoc N r Cp) {k : ℕ}
    (hk : k ≤ k₀ + 1) {τ : Fin 2 → R.X → M.Space} {K₁ : ℝ} {Ce : ℕ → ℝ} (hCe : ∀ m, 0 ≤ Ce m)
    (hK₁ : 0 ≤ K₁) (hen : ∀ (x : N.Λ) (T : closedForms R.X → M.Space →L[ℂ] M.Space)
      (dT : closedForms R.X → (Fin n → ℝ) →L[ℝ] M.Space →L[ℂ] M.Space),
      Fam (dir b) (box n) (opSize M.ν (strength M b he) r) (4 * (1 * (K * K))) T dT →
      ∃ dH, Fam (dir b) (box n) (loz N hCe x (strength M b he) (N.pt x)) K₁ (fun a => cellEnergy N τ x (T a)) dH)
    {C₀ : ℕ → ℝ} (hC₀ : ∀ m, 0 ≤ C₀ m) (h1 : ∀ m, Cp m ≤ C₀ m) (h2 : ∀ m, Ce m ≤ C₀ m) (z : Fin k → R.X)
    (x : N.Λ) : ∃ d, Fam (dir b) (box n) (loz N hC₀ x (strength M b he) (N.pt x))
      (K₁ + (k₀ + 1) * (Real.exp (e₁ * 2) *
        (4 * (1 * (duK (pinK Θ e₁ ρ C c K k₀) c * pinK Θ e₁ ρ C c K k₀)))))
      (fun a => term N D kr τ hk a z x) d := by
  have hP : 0 ≤ pinK Θ e₁ ρ C c K k₀ := pinK_nonneg hK hC
  have hd : 0 ≤ duK (pinK Θ e₁ ρ C c K k₀) c := duK_nonneg hP
  have hke : (0 : ℝ) ≤ k₀ * e₁ := mul_nonneg (Nat.cast_nonneg _) he
  -- the energies
  obtain ⟨dV, hV⟩ := van_fam D hK hC hc hρ (fun Z hZ y => ⟨kr Z hZ y⟩) 0 (by omega)
    (by push_cast; linarith) 0 (by simp)
  obtain ⟨dT, hT⟩ := comp_fam (op_rate (Θ := r) hV (by push_cast; linarith))
    (op_rate (Θ := r + e₁) (D.famE (N.pt x)) (by linarith)) hK hK he
  obtain ⟨d1, f1⟩ := hen x (fun a => D.T 0 (N.pt x) a) dT hT
  -- the pins
  have hpin (j : Fin k) : ∃ d, N.cell (z j) = x →
      Fam (dir b) (box n) (loz N hC₀ x (strength M b he) (N.pt x))
        (Real.exp (e₁ * 2) * (4 * (1 * (duK (pinK Θ e₁ ρ C c K k₀) c * pinK Θ e₁ ρ C c K k₀))))
        (fun a => pinOp W (pinVec D kr hk z j a)) d := by
    obtain ⟨d, f⟩ := pinOp_fam D N hK hC hc hρ kr hr hrΘ hCp hq
      (Z := part z j) ((part_degree z j).trans (by omega))
      (kr (part z j) ((part_degree z j).trans (by omega)) (z j)) (Metric.mem_ball_self one_pos)
    refine ⟨d, fun hx => ?_⟩
    subst hx
    have hn := N.near (z j)
    exact lo_consts h1 (by positivity) (Fam.move f (by positivity) he hn)
  choose d hd' using hpin
  have f2 := Fam.sum (Finset.univ.filter fun j => N.cell (z j) = x)
    (fun j hj => hd' j (Finset.mem_filter.1 hj).2)
  have hcard : ((Finset.univ.filter fun j => N.cell (z j) = x).card : ℝ) ≤ k₀ + 1 := by
    have h3 := Finset.card_le_univ (Finset.univ.filter fun j => N.cell (z j) = x)
    rw [Fintype.card_fin] at h3
    exact_mod_cast h3.trans hk
  exact ⟨_, (lo_consts h2 hK₁ f1).add (f2.mono (mul_le_mul_of_nonneg_right hcard (by positivity)))⟩

/-! ### The shift of all pins -/

/-- The first `m` pins are moved. -/
def mix {X : Type} {k : ℕ} (z z' : Fin k → X) (m : ℕ) (i : Fin k) : X := if i.val < m then z' i else z i

/-- All pins but the `j`-th one, when the first `j` pins are moved. -/
def others {X : Type} {k : ℕ} (z z' : Fin k → X) (j : Fin k) : X →₀ ℕ :=
  ∑ i ∈ Finset.univ.erase j, Finsupp.single (mix z z' j i) 1

theorem mix_left {X : Type} {k : ℕ} (z z' : Fin k → X) (j : Fin k) :
    divisor (mix z z' j) = others z z' j + Finsupp.single (z j) 1 := by
  rw [divisor, others, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  simp [mix]

theorem mix_right {X : Type} {k : ℕ} (z z' : Fin k → X) (j : Fin k) :
    divisor (mix z z' (j + 1)) = others z z' j + Finsupp.single (z' j) 1 := by
  rw [divisor, others, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : i.val ≠ j.val := fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)
    have h2 : i.val < j.val + 1 ↔ i.val < j.val := by omega
    simp only [mix, h2]
  · simp [mix]

theorem others_degree {X : Type} {k : ℕ} (z z' : Fin k → X) (j : Fin k) : (others z z' j).degree + 1 = k := by
  have h := divisor_degree (mix z z' j)
  rw [mix_left, map_add, Finsupp.degree_single] at h
  exact h

/-- **A small displacement of the pins** changes the pin terms by operators that are local at the pins. -/
theorem shift_fam (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 < c) (hρ : 0 ≤ ρ)
    (kr : ∀ Z : R.X →₀ ℕ, Z.degree ≤ k₀ → ∀ y, PinKer M C c ρ c₁ Z y) {r : ℝ} (hr : 0 ≤ r)
    (hrΘ : r + (k₀ + 1) * e₁ ≤ Θ) {Cp : ℕ → ℝ} (hCp : ∀ m, 0 ≤ Cp m) (hq : QuadLoc N r Cp) {k : ℕ}
    (hk : k ≤ k₀ + 1) {z z' : Fin k → R.X} {η : ℝ} (hη : η ≤ c₁) (hz : ∀ j, M.dist.r (z j) (z' j) ≤ η) :
    ∃ (v : Fin k → closedForms R.X → F →L[ℂ] F) (dv : Fin k → closedForms R.X → (Fin n → ℝ) →L[ℝ] F →L[ℂ] F),
      (∀ j, Fam (dir b) (box n) (loz N hCp (N.cell (z j)) (strength M b he) (z j))
        (shK (pinK Θ e₁ ρ C c K k₀) c * (C * η)) (v j) (dv j)) ∧ (∀ j a, IsSelfAdjoint (v j a)) ∧
      ∀ a, ∑ j, v j a = secQ W D a (vanProj M a (divisor z) - vanProj M a (divisor z')) := by
  have hone (j : Fin k) : ∃ (v : closedForms R.X → F →L[ℂ] F) (dv : closedForms R.X → (Fin n → ℝ) →L[ℝ] F →L[ℂ] F),
      Fam (dir b) (box n) (loz N hCp (N.cell (z j)) (strength M b he) (z j))
        (shK (pinK Θ e₁ ρ C c K k₀) c * (C * η)) v dv ∧ (∀ a, IsSelfAdjoint (v a)) ∧
      ∀ a, v a = secQ W D a (vanProj M a (divisor (mix z z' j))) -
        secQ W D a (vanProj M a (divisor (mix z z' (j + 1)))) := by
    have hY : (others z z' j).degree ≤ k₀ := by have := others_degree z z' j; omega
    let q := kr (others z z' j) hY (z j)
    obtain ⟨ζ, hζ, hζn, hζp⟩ := q.reach (z' j) ((hz j).trans hη)
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
    obtain ⟨d, f⟩ := pinOp_sub_fam D N hK hC hc hρ kr hr hrΘ hCp hq hY q hζ
      (hζn.trans (mul_le_mul_of_nonneg_left (hz j) hC))
    refine ⟨_, d, f, fun a => (pinOp_sa _).sub (pinOp_sa _), fun a => ?_⟩
    have h1 := (D.vec_spec q a hζ).2
    have h2 := (D.vec_spec q a h0).2
    rw [show q.pt ζ = z' j from hζp, ← mix_right] at h1
    rw [q.pt_zero, ← mix_left] at h2
    rw [← secQ_line D (D.vec_mem q ζ a), ← secQ_line D (D.vec_mem q 0 a), h1, h2, ← map_sub, ← map_sub]
    congr 1
    abel
  choose v dv h1 h2 h3 using hone
  refine ⟨v, dv, h1, h2, fun a => ?_⟩
  rw [Finset.sum_congr rfl fun j _ => h3 j a,
    Fin.sum_univ_eq_sum_range (fun j => secQ W D a (vanProj M a (divisor (mix z z' j))) -
      secQ W D a (vanProj M a (divisor (mix z z' (j + 1))))) k, Finset.sum_range_sub', ← map_sub]
  have e1 : mix z z' 0 = z := by funext i; simp [mix]
  have e2 : mix z z' k = z' := by funext i; simp [mix, i.2]
  rw [e1, e2]

end pins

end LocalHam

end LaughlinBerry

/-! ## The three regimes of the strength, the uniform setup, and limits of local operators -/

namespace LaughlinBerry

namespace LocalHam

section strengths

/-- An exponential is smaller than every power. -/
theorem exp_le_pow_real {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    Real.exp (-(ε * r)) ≤ Real.exp ε * (m.factorial / ε ^ m) / (1 + r) ^ m := by
  have h1 := Real.pow_div_factorial_le_exp (ε * (1 + r)) (by positivity) m
  have h2 : Real.exp (-(ε * r)) = Real.exp ε * (Real.exp (ε * (1 + r)))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have h3 : (0 : ℝ) < (ε * (1 + r)) ^ m / m.factorial := by positivity
  rw [h2]
  calc Real.exp ε * (Real.exp (ε * (1 + r)))⁻¹ ≤ Real.exp ε * ((ε * (1 + r)) ^ m / m.factorial)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ h3 h1) (Real.exp_pos _).le
    _ = _ := by rw [mul_pow, inv_div]; field_simp

/-- **The strength of a form**: `S / L` in general, `S / L²` if the form vanishes at the point, and rapidly
small if it vanishes in a ball. -/
theorem exists_strength (R : RefSurface) (A : ℝ) {n : ℕ} (b : Fin n → closedForms R.X) {e₁ : ℝ} (he : 0 < e₁) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (M : MagLine R A), 1 ≤ M.L → ∀ t ∈ box n, ∀ x : R.X,
      str M e₁ (dir b t) x ≤ S / M.L ∧
      (M.formFun (dir b t) x = 0 → str M e₁ (dir b t) x ≤ S / M.L ^ 2) ∧
      ∀ r, 0 ≤ r → (∀ y, M.dist.r x y < r → M.formFun (dir b t) y = 0) →
        str M e₁ (dir b t) x ≤ S * Real.exp (-(e₁ * r)) := by
  choose Cb hCb Hb using fun i => MagLine.formFun_le R A (b i)
  obtain ⟨Cd, hCd, Hd⟩ := MagLine.formFun_le_dist R A b
  set S₁ : ℝ := ∑ i, Cb i with hS₁
  have hS₁0 : 0 ≤ S₁ := Finset.sum_nonneg fun i _ => (hCb i).le
  refine ⟨S₁ + Cd / e₁, by positivity, fun M hM t ht x => ?_⟩
  have hL := M.L_pos
  have h2 : 0 ≤ Cd / e₁ := by positivity
  have hform (y : R.X) : ‖M.formFun (dir b t) y‖ ≤ S₁ / M.L := by
    rw [formFun_dir, hS₁, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    calc |t i| * ‖M.formFun (b i) y‖ ≤ 1 * (Cb i / M.L) :=
          mul_le_mul (ht i) (Hb i M y) (norm_nonneg _) zero_le_one
      _ = Cb i / M.L := one_mul _
  have hexp (y : R.X) : Real.exp (-(e₁ * rt M.dist x y)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg he.le (by linarith [one_le_rt M.dist x y])
  refine ⟨str_le fun y => ?_, fun h0 => str_le fun y => ?_, fun r hr h0 => str_le fun y => ?_⟩
  · calc _ ≤ S₁ / M.L * 1 := mul_le_mul (hform y) (hexp y) (Real.exp_pos _).le (by positivity)
      _ ≤ (S₁ + Cd / e₁) / M.L := by rw [mul_one]; gcongr; linarith
  · have h1 := Hd M hM t x ht (by rw [← dir_apply]; exact h0) y
    rw [← dir_apply] at h1
    have h3 : M.dist.r x y * Real.exp (-(e₁ * rt M.dist x y)) ≤ 1 / e₁ := by
      have h4 : M.dist.r x y ≤ rt M.dist x y := Tame.le_root M.dist x y
      have h5 := Real.add_one_le_exp (e₁ * rt M.dist x y)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) he]
      nlinarith
    calc _ ≤ Cd * M.dist.r x y / M.L ^ 2 * Real.exp (-(e₁ * rt M.dist x y)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Cd / M.L ^ 2 * (M.dist.r x y * Real.exp (-(e₁ * rt M.dist x y))) := by ring
      _ ≤ Cd / M.L ^ 2 * (1 / e₁) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = Cd / e₁ / M.L ^ 2 := by ring
      _ ≤ (S₁ + Cd / e₁) / M.L ^ 2 := by gcongr; linarith
  · by_cases hy : M.dist.r x y < r
    · rw [h0 y hy, norm_zero, zero_mul]; positivity
    · have h4 : M.dist.r x y ≤ rt M.dist x y := Tame.le_root M.dist x y
      have h5 : ‖M.formFun (dir b t) y‖ ≤ S₁ + Cd / e₁ :=
        ((hform y).trans (div_le_self hS₁0 hM)).trans (by linarith)
      refine mul_le_mul h5 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      have h6 := mul_le_mul_of_nonneg_left ((not_lt.1 hy).trans h4) he.le
      linarith

end strengths

section setup

/-- Everything that the construction needs for one magnetic line. -/
structure Setup {R : RefSurface} {A : ℝ} (M : MagLine R A) {n : ℕ} (b : Fin n → closedForms R.X) (k₀ : ℕ)
    {e₁ : ℝ} (he : 0 ≤ e₁) (K ρ C c c₁ B : ℝ) where
  D : Data M b he ((k₀ + 2 : ℕ) * e₁) K ρ
  kr : ∀ Z : R.X →₀ ℕ, Z.degree ≤ k₀ → ∀ y, PinKer M C c ρ c₁ Z y
  τ : Fin 2 → R.X → M.Space
  meas : ∀ i, StronglyMeasurable (τ i)
  bd : ∀ i y, ‖τ i y‖ ≤ B
  supp : ∀ i y, ∀ᵐ x ∂M.ν, 1 < M.dist.r y x → τ i y x = 0
  jet : JetVec M τ

/-- **The setup exists** at large `L`, with uniform constants. -/
theorem exists_setup (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) {n : ℕ} (b : Fin n → closedForms R.X)
    (k₀ : ℕ) : ∃ e₁ K ρ C c c₁ B L₀ : ℝ, 0 < e₁ ∧ 0 ≤ K ∧ 2 ≤ ρ ∧ 0 < C ∧ 0 < c ∧ 0 < c₁ ∧ 0 ≤ B ∧ 1 ≤ L₀ ∧
      ∀ (he : 0 ≤ e₁) (M : MagLine R A), L₀ ≤ M.L → Nonempty (Setup M b k₀ he K ρ C c c₁ B) := by
  obtain ⟨C, c, ρ₀, L₁, c₁, hC, hc, hρ₀, hL₁, hc₁, H₁⟩ := exists_pinKer F2 A k₀
  obtain ⟨B, L₂, hB, hL₂, H₂⟩ := MagLine.exists_testVec A
  obtain ⟨e₁, K, L₃, he₁, hK, hL₃, H₃⟩ := exists_data F2 R A b (k₀ + 2) (max ρ₀ 2)
  refine ⟨e₁, K, max ρ₀ 2, C, c, c₁, B, max L₁ (max L₂ L₃), he₁, hK, le_max_right _ _, hC, hc, hc₁, hB.le,
    hL₁.trans (le_max_left _ _), fun he M hM => ?_⟩
  obtain ⟨D⟩ := H₃ he M ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  obtain ⟨τ, h1, h2, h3, h4⟩ := H₂ R M ((le_max_left _ _).trans ((le_max_right _ _).trans hM))
  exact ⟨⟨D, fun Z hZ y => (Classical.choice (H₁ R M ((le_max_left _ _).trans hM) Z hZ y)).weaken le_rfl le_rfl
    (le_max_left _ _) (by linarith) le_rfl, τ, h1, h2, h3, h4⟩⟩

end setup

section limits

/-- The constants of a limit of local operators. -/
def limC (C : ℕ → ℝ) (m : ℕ) : ℝ :=
  (1 + 2 ^ m) * (Net.approxConst C m + Real.exp 1 * m.factorial) + (Net.approxConst C 0 + 1)

theorem limC_nonneg (C : ℕ → ℝ) (m : ℕ) : 0 ≤ limC C m := by
  have h1 := Net.approxConst_nonneg C m
  have h2 := Net.approxConst_nonneg C 0
  unfold limC
  positivity

/-- **A limit of local operators** with a common strength is local. -/
theorem local_limit {κ : ℝ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {N : Net κ F} {C : ℕ → ℝ} {x : N.Λ} {K : ℝ} (hK : 0 < K) {T : F →L[ℂ] F}
    (h : ∀ δ, 0 < δ → ∃ T', ‖T - T'‖ ≤ δ ∧ N.Local C x K T') : N.Local (limC C) x K T := by
  have h1 (r : ℕ) : ∃ S ∈ N.A (N.ball x r), ∀ m : ℕ,
      ‖T - S‖ ≤ (Net.approxConst C m + Real.exp 1 * m.factorial) * K / (1 + r) ^ m := by
    obtain ⟨T', h2, h3⟩ := h (K * Real.exp (-(1 * r))) (by positivity)
    obtain ⟨S, h4, h5⟩ := h3.exists_approx hK.le
    refine ⟨S r, h4 r, fun m => ?_⟩
    have h6 := exp_le_pow_real one_pos (Nat.cast_nonneg (α := ℝ) r) m
    rw [one_pow, div_one] at h6
    calc ‖T - S r‖ = ‖(T - T') + (T' - S r)‖ := by rw [sub_add_sub_cancel]
      _ ≤ K * Real.exp (-(1 * r)) + Net.approxConst C m * K / (1 + r) ^ m :=
          (norm_add_le _ _).trans (add_le_add h2 (h5 r m))
      _ ≤ K * (Real.exp 1 * m.factorial / (1 + r) ^ m) + Net.approxConst C m * K / (1 + r) ^ m := by gcongr
      _ = _ := by ring
  choose S h2 h3 using h1
  have h4 : ‖T‖ ≤ (Net.approxConst C 0 + 1) * K := by
    obtain ⟨T', h5, h6⟩ := h K hK
    calc ‖T‖ = ‖(T - T') + T'‖ := by rw [sub_add_cancel]
      _ ≤ K + Net.approxConst C 0 * K := (norm_add_le _ _).trans (add_le_add h5 (h6.norm_le' hK.le))
      _ = _ := by ring
  exact Net.Local.of_approx S h2 h3 h4

end limits

end LocalHam

end LaughlinBerry

/-! ## The motion of one pin -/

namespace LaughlinBerry

namespace LocalHam

section enumeration

theorem divisor_snoc {X : Type} {k : ℕ} (z : Fin k → X) (x : X) :
    divisor (Fin.snoc z x : Fin (k + 1) → X) = divisor z + Finsupp.single x 1 := by
  rw [divisor, Fin.sum_univ_castSucc, divisor]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Every divisor of degree `k` is the divisor of `k` points. -/
theorem exists_points {X : Type} {k : ℕ} : ∀ {Z : X →₀ ℕ}, Z.degree = k → ∃ z : Fin k → X, divisor z = Z := by
  induction k with
  | zero =>
    intro Z hZ
    exact ⟨fun i => i.elim0, by rw [(Finsupp.degree_eq_zero_iff Z).1 hZ]; simp [divisor]⟩
  | succ k ih =>
    intro Z hZ
    obtain ⟨Z', x, rfl, hZ'⟩ := exists_split_divisor hZ
    obtain ⟨z, rfl⟩ := ih hZ'
    exact ⟨Fin.snoc z x, divisor_snoc z x⟩

end enumeration

section smooth

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem dual_contDiffAt {u : P → Lp ℂ 2 ν} {p : P} (hu : ContDiffAt ℝ ∞ u p) (h : u p ≠ 0) :
    ContDiffAt ℝ ∞ (fun p => dual (u p)) p := by
  have h1 : ContDiffAt ℝ ∞ (fun p => innerBil ν (u p) (u p)) p :=
    ((innerBil ν).contDiff.contDiffAt.comp p hu).clm_apply hu
  have h2 : innerBil ν (u p) (u p) ≠ 0 := by
    rw [innerBil_self]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 h)
  exact (h1.inv h2).smul hu

theorem pinOp_contDiffAt (W : FockRep (Lp ℂ 2 ν) F) {u : P → Lp ℂ 2 ν} {p : P} (hu : ContDiffAt ℝ ∞ u p)
    (h : u p ≠ 0) : ContDiffAt ℝ ∞ (fun p => quadBil W (dual (u p)) (u p)) p :=
  ((quadBil W).contDiff.contDiffAt.comp p (dual_contDiffAt hu h)).clm_apply hu

end smooth

section motion

variable {R : RefSurface} {A : ℝ} {n : ℕ} {M : MagLine R A} {b : Fin n → closedForms R.X} {e₁ : ℝ}
  {he : 0 ≤ e₁} {Θ K ρ C c c₁ : ℝ} (D : Data M b he Θ K ρ)
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] (W : FockRep M.Space F) {κ : ℝ}

/-- The operator of the moving pin at `x`, with the other pins at `Z`. -/
def movOp (a : closedForms R.X) (Z : R.X →₀ ℕ) (x : R.X) : F →L[ℂ] F :=
  secQ W D a (vanProj M a Z - vanProj M a (Z + Finsupp.single x 1))

theorem movOp_eq {Z : R.X →₀ ℕ} {y : R.X} (q : PinKer M C c ρ c₁ Z y) (a : closedForms R.X) {ζ : ℂ}
    (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) : movOp D W a Z (q.pt ζ) = pinOp W (D.vec q ζ a) := by
  rw [movOp, (D.vec_spec q a hζ).2, sub_sub_cancel, secQ_line D (D.vec_mem q ζ a)]

/-- The coordinate of the kernel at `y`, as a function of the coordinate of the chart `χ`. -/
def crd (χ : OpenPartialHomeomorph R.X ℂ) {Z : R.X →₀ ℕ} {y : R.X} (q : PinKer M C c ρ c₁ Z y) (ζ : ℂ) : ℂ :=
  M.L * (q.χ (χ.symm ζ) - q.χ y)

variable {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {Z : R.X →₀ ℕ} {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ χ.target)
  (q : PinKer M C c ρ c₁ Z (χ.symm ζ₀))

include hχ hζ₀ in
/-- Near the centre the coordinate is analytic, with a derivative of size `L`. -/
theorem crd_spec : crd χ q ζ₀ = 0 ∧ AnalyticAt ℂ (crd χ q) ζ₀ ∧
    ‖deriv (crd χ q) ζ₀‖ ^ 2 = M.L ^ 2 * M.h.dens χ ζ₀ / 2 ∧
    ∀ᶠ ζ in 𝓝 ζ₀, crd χ q ζ ∈ Metric.ball (0 : ℂ) 1 ∧ q.pt (crd χ q ζ) = χ.symm ζ := by
  have hL := M.L_pos
  have hx : χ.symm ζ₀ ∈ χ.source := χ.map_target hζ₀
  have hr : χ (χ.symm ζ₀) = ζ₀ := χ.right_inv hζ₀
  have h1 := trans_analyticAt hχ q.hol hx q.src
  have h2 := ev_trans hx q.src
  rw [hr] at h1 h2
  have h3 : AnalyticAt ℂ (crd χ q) ζ₀ := analyticAt_const.mul (h1.sub analyticAt_const)
  have h0 : crd χ q ζ₀ = 0 := by rw [crd, sub_self, mul_zero]
  refine ⟨h0, h3, ?_, ?_⟩
  · have h4 : deriv (crd χ q) ζ₀ = M.L * deriv (fun z => q.χ (χ.symm z)) ζ₀ :=
      ((h1.differentiableAt.hasDerivAt.sub_const (q.χ (χ.symm ζ₀))).const_mul (M.L : ℂ)).deriv
    have h5 := M.h.change χ q.χ hχ q.hol (χ.symm ζ₀) ⟨hx, q.src⟩
    rw [hr] at h5
    have h6 : M.h.dens q.χ (q.χ (χ.symm ζ₀)) = 2 := by
      have h7 := q.scale
      have h8 : (0 : ℝ) < M.L ^ 2 := by positivity
      have h9 : M.L ^ 2 * (M.h.dens q.χ (q.χ (χ.symm ζ₀)) - 2) = 0 := by linarith
      rcases mul_eq_zero.1 h9 with h | h
      · exact absurd h h8.ne'
      · linarith
    rw [h4, norm_mul, norm_real, Real.norm_of_nonneg hL.le, mul_pow, h5, h6]
    ring
  · have h4 : ∀ᶠ ζ in 𝓝 ζ₀, crd χ q ζ ∈ Metric.ball (0 : ℂ) 1 :=
      h3.continuousAt.eventually_mem (by rw [h0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
    filter_upwards [h4, h2] with ζ h5 h6
    refine ⟨h5, ?_⟩
    have hLc : (M.L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL.ne'
    rw [PinKer.pt, crd, mul_div_cancel_left₀ _ hLc, add_sub_cancel, h6.2]

include hχ hζ₀ q in
/-- The operator of the moving pin is smooth. -/
theorem movOp_contDiffAt (hc : 0 < c) (a : closedForms R.X) :
    ContDiffAt ℝ ∞ (fun ζ => movOp D W a Z (χ.symm ζ)) ζ₀ := by
  obtain ⟨h0, h1, -, h2⟩ := crd_spec hχ hζ₀ q
  have hz : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have h3 : ContDiffAt ℝ ∞ (crd χ q) ζ₀ := (h1.contDiffAt (n := ∞)).restrict_scalars ℝ
  have h4 : ContDiffAt ℝ ∞ q.ℓ (crd χ q ζ₀) := by
    rw [h0]; exact q.smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
  have h5 : ContDiffAt ℝ ∞ (fun ζ => D.vec q (crd χ q ζ) a) ζ₀ :=
    ((D.T Z (χ.symm ζ₀) a).restrictScalars ℝ).contDiff.contDiffAt.comp ζ₀ (h4.comp ζ₀ h3)
  have h6 : D.vec q (crd χ q ζ₀) a ≠ 0 := by
    rw [h0]; exact norm_pos_iff.1 (hc.trans_le (D.vec_spec q a hz).1)
  refine (pinOp_contDiffAt W h5 h6).congr_of_eventuallyEq ?_
  filter_upwards [h2] with ζ h7
  rw [← h7.2, movOp_eq D W q a h7.1]
  rfl

include hχ hζ₀ q in
/-- **The derivative in the position of the pin** is local at the pin, with the strength `T L` for a bound
`T` of the speed of the pin. -/
theorem movOp_deriv (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 < c) (hρ : 0 ≤ ρ) {k₀ : ℕ} (N : SurfNet M W κ)
    (kr : ∀ Z : R.X →₀ ℕ, Z.degree ≤ k₀ → ∀ y, PinKer M C c ρ c₁ Z y) {r : ℝ} (hr : 0 ≤ r)
    (hrΘ : r + (k₀ + 1) * e₁ ≤ Θ) {Cp : ℕ → ℝ} (hCp : ∀ m, 0 ≤ Cp m) (hq : QuadLoc N r Cp)
    (hZ : Z.degree ≤ k₀) (hL : 1 ≤ M.L) (a : closedForms R.X) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : M.h.dens χ ζ₀ / 2 ≤ T ^ 2) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    N.Local (limC Cp) (N.cell (χ.symm ζ₀)) ((shK (pinK Θ e₁ ρ C c K k₀) c * (T + 1) + 1) * M.L)
      (fderiv ℝ (fun ζ => movOp D W a Z (χ.symm ζ)) ζ₀ v) := by
  obtain ⟨h0, h1, h2, h3⟩ := crd_spec hχ hζ₀ q
  have hL0 := M.L_pos
  set f : ℂ → F →L[ℂ] F := fun ζ => movOp D W a Z (χ.symm ζ) with hf
  set Ks : ℝ := shK (pinK Θ e₁ ρ C c K k₀) c with hKs
  have hKs0 : 0 ≤ Ks := shK_nonneg (pinK_nonneg hK hC)
  have hfd : DifferentiableAt ℝ f ζ₀ := (movOp_contDiffAt D W hχ hζ₀ q hc a).differentiableAt (by simp)
  -- the line through `ζ₀` in the direction `v`
  have hline : HasDerivAt (fun t : ℝ => ζ₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ζ₀
  have hline0 : (fun t : ℝ => ζ₀ + t • v) 0 = ζ₀ := by simp
  have hd1 : HasDerivAt (fun t : ℝ => f (ζ₀ + t • v)) (fderiv ℝ f ζ₀ v) 0 := by
    have := (hline0.symm ▸ hfd.hasFDerivAt : HasFDerivAt f (fderiv ℝ f ζ₀) ((fun t : ℝ => ζ₀ + t • v) 0))
    exact this.comp_hasDerivAt 0 hline
  have hd2 : HasDerivAt (fun t : ℝ => crd χ q (ζ₀ + t • v)) (deriv (crd χ q) ζ₀ * v) 0 := by
    have h4 : HasFDerivAt (crd χ q)
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (crd χ q) ζ₀)).restrictScalars ℝ)
        ((fun t : ℝ => ζ₀ + t • v) 0) := by
      rw [hline0]
      exact h1.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have h5 := h4.comp_hasDerivAt 0 hline
    refine h5.congr_deriv ?_
    simp [mul_comm]
  have hs1 := hasDerivAt_iff_tendsto_slope_zero.1 hd1
  have hs2 := (hasDerivAt_iff_tendsto_slope_zero.1 hd2).norm
  simp only [zero_add, zero_smul, add_zero, h0, sub_zero] at hs1 hs2
  -- the speed of the pin
  have hsp : ‖deriv (crd χ q) ζ₀ * v‖ < (T + 1) * M.L := by
    have h4 : ‖deriv (crd χ q) ζ₀‖ ≤ T * M.L := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [h2, mul_pow]
      calc M.L ^ 2 * M.h.dens χ ζ₀ / 2 = M.L ^ 2 * (M.h.dens χ ζ₀ / 2) := by ring
        _ ≤ M.L ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left hT (by positivity)
        _ = _ := by ring
    rw [norm_mul]
    calc ‖deriv (crd χ q) ζ₀‖ * ‖v‖ ≤ T * M.L * 1 := mul_le_mul h4 hv (norm_nonneg _) (by positivity)
      _ < (T + 1) * M.L := by nlinarith
  have hK' : 0 < (Ks * (T + 1) + 1) * M.L := by positivity
  refine local_limit hK' fun δ hδ => ?_
  have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, crd χ q (ζ₀ + t • v) ∈ Metric.ball (0 : ℂ) 1 ∧
      q.pt (crd χ q (ζ₀ + t • v)) = χ.symm (ζ₀ + t • v) := by
    have h4 : Filter.Tendsto (fun t : ℝ => ζ₀ + t • v) (𝓝[≠] 0) (𝓝 ζ₀) := by
      have h5 := hline.continuousAt.tendsto
      simp only [zero_smul, add_zero] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    exact h4.eventually h3
  have hclose := hs1.eventually (Metric.closedBall_mem_nhds _ hδ)
  have hspeed := hs2.eventually (gt_mem_nhds hsp)
  obtain ⟨t, ⟨⟨⟨h4, h4'⟩, h5⟩, h6⟩, h7⟩ :=
    (((hnear.and hclose).and hspeed).and self_mem_nhdsWithin).exists
  have ht : t ≠ 0 := h7
  have ht0 : 0 < |t| := abs_pos.2 ht
  have hz : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  refine ⟨t⁻¹ • (f (ζ₀ + t • v) - f ζ₀), ?_, ?_⟩
  · rw [norm_sub_rev, ← dist_eq_norm]; exact h5
  · have h8 : ‖crd χ q (ζ₀ + t • v)‖ ≤ (T + 1) * M.L * |t| := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_lt_iff₀ ht0] at h6
      linarith
    obtain ⟨d, g⟩ := pinOp_sub_fam D N hK hC hc hρ kr hr hrΘ hCp hq hZ q h4 h8
    have h9 : N.Local Cp (N.cell (χ.symm ζ₀)) (Ks * ((T + 1) * M.L * |t|))
        (pinOp W (D.vec q (crd χ q (ζ₀ + t • v)) a) - pinOp W (D.vec q 0 a)) := g.bd a
    rw [← movOp_eq D W q a h4, ← movOp_eq D W q a hz, h4', q.pt_zero] at h9
    have h10 := local_smul h9 ((t⁻¹ : ℝ) : ℂ)
    rw [Complex.coe_smul, norm_real, norm_inv, Real.norm_eq_abs] at h10
    refine local_mono hCp ?_ h10
    calc |t|⁻¹ * (Ks * ((T + 1) * M.L * |t|)) = Ks * (T + 1) * M.L := by field_simp
      _ ≤ (Ks * (T + 1) + 1) * M.L := by nlinarith

end motion

end LocalHam

end LaughlinBerry

/-! ## The theorems -/

namespace LaughlinBerry

variable {R : RefSurface} {A : ℝ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- A local Hamiltonian for the ground spaces of a magnetic line, for all fluxes and all positions of the
`k` ordered pins, with bounds for the finitely many flux directions `b`. -/
structure LocalHam {M : MagLine R A} {W : FockRep M.Space F} {κ : ℝ} (N : SurfNet M W κ) (k : ℕ) {n : ℕ}
    (b : Fin n → closedForms R.X) (δ : ℝ) (C : ℕ → ℝ) where
  h : closedForms R.X → (Fin k → R.X) → N.Λ → F →L[ℂ] F
  sa : ∀ a z x, IsSelfAdjoint (h a z x)
  loc : ∀ a z x, N.Local C x 1 (h a z x)
  gapped : ∀ a z Nel, Gapped (W.sector Nel) (∑ x, h a z x) (M.P W a (divisor z) Nel) (-Nel) δ
  smooth : ∀ a z x, ContDiff ℝ ∞ fun t : Fin n → ℝ => h (a + ∑ i, t i • b i) z x
  /-- the derivative in the flux -/
  dh : closedForms R.X → (Fin k → R.X) → N.Λ → (Fin n → ℝ) →L[ℝ] F →L[ℂ] F
  deriv : ∀ a z x, HasFDerivAt (fun t => h (a + ∑ i, t i • b i) z x) (dh a z x) 0
  dh_sa : ∀ a z x t, IsSelfAdjoint (dh a z x t)
  dh_loc : ∀ a z x t, (∀ i, |t i| ≤ 1) → N.Local C x (1 / M.L) (dh a z x t)
  dh_loc' : ∀ a z x t, (∀ i, |t i| ≤ 1) → M.formFun (∑ i, t i • b i) (N.pt x) = 0 →
    N.Local C x (1 / M.L ^ 2) (dh a z x t)
  /-- a change of the flux by a form that vanishes at distance less than `r` from the cell -/
  remote : ∀ a z x (s : Fin n → ℝ) (r : ℝ), (∀ i, |s i| ≤ 1) → 0 ≤ r →
    (∀ y, M.dist.r (N.pt x) y < r → M.formFun (∑ i, s i • b i) y = 0) → ∀ m : ℕ,
      ‖h (a + ∑ i, s i • b i) z x - h a z x‖ ≤ C m / (1 + r) ^ m ∧
      (∀ t : Fin n → ℝ, (∀ i, |t i| ≤ 1) →
        ‖dh (a + ∑ i, s i • b i) z x t - dh a z x t‖ ≤ C m / (1 + r) ^ m) ∧
      N.Local C x (C m / (1 + r) ^ m) (dh a z x s)
  /-- gauge covariance -/
  gauge : ∀ a c (f : R.X → ℝ) (V : M.Space ≃ₗᵢ[ℂ] M.Space) (Γ : F ≃ₗᵢ[ℂ] F), IsDiff c f →
    M.IsMul (fun x => exp (2 * Real.pi * I * f x)) V → W.IsLift V Γ → ∀ z x ψ,
      h (a + c) z x (Γ ψ) = Γ (h a z x ψ)
  /-- a small displacement of the pins changes the sum of the terms, and of their derivatives, by operators
  that are local at the pins -/
  shift : ∀ a (z z' : Fin k → R.X) (η : ℝ), 0 ≤ η → η * C 0 ≤ 1 → (∀ j, M.dist.r (z j) (z' j) ≤ η) →
    ∃ (v : Fin k → F →L[ℂ] F) (v' : Fin k → (Fin n → ℝ) →L[ℝ] F →L[ℂ] F),
      ∑ x, h a z' x = ∑ x, h a z x + ∑ j, v j ∧ (∀ t, ∑ x, dh a z' x t = ∑ x, dh a z x t + ∑ j, v' j t) ∧
      (∀ j, IsSelfAdjoint (v j) ∧ N.Local C (N.cell (z j)) η (v j)) ∧
      ∀ j t, (∀ i, |t i| ≤ 1) → N.Local C (N.cell (z j)) (η / M.L) (v' j t)

theorem LocalHam.kappa_nonneg {R : RefSurface} {A κ : ℝ} {M : MagLine R A} {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F} (N : SurfNet M W κ) : 0 ≤ κ := by
  obtain ⟨y⟩ : Nonempty R.X := inferInstance
  exact measureReal_nonneg.trans (N.mass (N.cell y))

set_option maxHeartbeats 1600000 in
open LocalHam in
/-- **The local Hamiltonian exists**, with constants that depend only on the surface, on `A`, on the number
of pins and on the directions `b`. -/
theorem exists_localHam (F2 : DbarL2Estimate) (R : RefSurface) (A κ : ℝ) (k n : ℕ)
    (b : Fin n → closedForms R.X) : ∃ (δ L₀ : ℝ) (C : ℕ → ℝ), 0 < δ ∧ 1 ≤ L₀ ∧
      ∀ M : MagLine R A, L₀ ≤ M.L → ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
        [CompleteSpace F] (W : FockRep M.Space F) (N : SurfNet M W κ), Nonempty (LocalHam N k b δ C) := by
  by_cases hκ : 0 ≤ κ
  swap
  · exact ⟨1, 1, fun _ => 0, one_pos, le_rfl, fun M _ F _ _ _ W N => absurd (kappa_nonneg N) hκ⟩
  obtain ⟨e₁, K, ρ, Cv, c, c₁, B, L₁, he₁, hK, hρ, hCv, hc, hc₁, hB, hL₁, Hs⟩ := exists_setup F2 R A b k
  obtain ⟨Cp, hCp, Hp⟩ := quad_local κ he₁
  obtain ⟨Ce, hCe, K₁, hK₁, He⟩ := energy_fam κ hκ he₁ he₁.le hB (K := 4 * (1 * (K * K))) (by positivity)
  obtain ⟨S, hS, HS⟩ := exists_strength R A b he₁
  obtain ⟨δ, L₂, hδ, hL₂, Hg⟩ := exists_gapped F2 A k
  -- the constants
  set Θ : ℝ := ((k + 2 : ℕ) : ℝ) * e₁ with hΘ
  have hrΘ : e₁ + (k + 1) * e₁ ≤ Θ := by rw [hΘ]; push_cast; linarith
  set Kp : ℝ := pinK Θ e₁ ρ Cv c K k with hKp
  have hKp0 : 0 ≤ Kp := pinK_nonneg hK hCv.le
  have hdu : 0 ≤ duK Kp c := duK_nonneg hKp0
  set Kh : ℝ := K₁ + (k + 1) * (Real.exp (e₁ * 2) * (4 * (1 * (duK Kp c * Kp)))) with hKh
  have hKh0 : 0 ≤ Kh := by positivity
  set Ks : ℝ := shK Kp c * Cv with hKs
  have hKs0 : 0 ≤ Ks := mul_nonneg (shK_nonneg hKp0) hCv.le
  let C₀ : ℕ → ℝ := fun m => Cp m + Ce m
  have hC₀ (m : ℕ) : 0 ≤ C₀ m := add_nonneg (hCp m) (hCe m)
  set ap : ℝ := Net.approxConst C₀ 0 with hap
  have hap0 : 0 ≤ ap := Net.approxConst_nonneg _ _
  let E : ℕ → ℝ := fun m => 1 + Real.exp e₁ * (m.factorial / e₁ ^ m)
  have hE1 (m : ℕ) : 1 ≤ E m := by
    have : 0 ≤ Real.exp e₁ * (m.factorial / e₁ ^ m) := by positivity
    simp only [E]; linarith
  set G : ℝ := 1 + Kh + Kh * S + Ks + Ks * S + 1 / c₁ with hG
  have h1c : 0 < 1 / c₁ := by positivity
  have hG1 : 1 ≤ G := by rw [hG]; nlinarith [mul_nonneg hKh0 hS, mul_nonneg hKs0 hS]
  have hGh : Kh ≤ G := by rw [hG]; nlinarith [mul_nonneg hKh0 hS, mul_nonneg hKs0 hS]
  have hGhS : Kh * S ≤ G := by rw [hG]; nlinarith [mul_nonneg hKh0 hS, mul_nonneg hKs0 hS]
  have hGs : Ks ≤ G := by rw [hG]; nlinarith [mul_nonneg hKh0 hS, mul_nonneg hKs0 hS]
  have hGsS : Ks * S ≤ G := by rw [hG]; nlinarith [mul_nonneg hKh0 hS, mul_nonneg hKs0 hS]
  have hGc : 1 / c₁ ≤ G := by rw [hG]; nlinarith [mul_nonneg hKh0 hS, mul_nonneg hKs0 hS]
  let C : ℕ → ℝ := fun m => (C₀ m + ap + 1) * (G * E m)
  have hQ (m : ℕ) : 1 ≤ C₀ m + ap + 1 := by linarith [hC₀ m]
  have hGE (m : ℕ) : G ≤ G * E m := le_mul_of_one_le_right (by linarith) (hE1 m)
  have hGC (m : ℕ) : G * E m ≤ C m := le_mul_of_one_le_left (by linarith [hGE m]) (hQ m)
  have hC0 (m : ℕ) : 0 ≤ C m := by linarith [hGE m, hGC m]
  have k1 {X : ℝ} (hX : X ≤ G) (m : ℕ) : C₀ m * X ≤ C m := by
    calc C₀ m * X ≤ C₀ m * (G * E m) := mul_le_mul_of_nonneg_left (hX.trans (hGE m)) (hC₀ m)
      _ ≤ C m := mul_le_mul_of_nonneg_right (by linarith) (by linarith [hGE m])
  have k2 {X : ℝ} (hX : X ≤ G) (m : ℕ) : X * E m ≤ C m :=
    (mul_le_mul_of_nonneg_right hX (by linarith [hE1 m])).trans (hGC m)
  have k3 {X : ℝ} (hX : X ≤ G) (m : ℕ) : ap * (X * E m) ≤ C m := by
    calc ap * (X * E m) ≤ ap * (G * E m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX (by linarith [hE1 m])) hap0
      _ ≤ C m := mul_le_mul_of_nonneg_right (by linarith [hC₀ m]) (by linarith [hGE m])
  refine ⟨δ, max L₁ L₂, C, hδ, hL₁.trans (le_max_left _ _), fun M hM F _ _ _ W N => ?_⟩
  have hL1 : 1 ≤ M.L := hL₁.trans ((le_max_left _ _).trans hM)
  have hL := M.L_pos
  obtain ⟨D, kr, τ, t1, t2, t3, t4⟩ := Hs he₁.le M ((le_max_left _ _).trans hM)
  have hql : QuadLoc N e₁ Cp := fun y u v K K' h h' => Hp R A M F W N y u v K K' h h'
  have hk : k ≤ k + 1 := Nat.le_succ k
  -- the strengths
  have s1 {t : Fin n → ℝ} (ht : ∀ i, |t i| ≤ 1) (x : R.X) : (strength M b he₁.le).w t x ≤ S / M.L :=
    (HS M hL1 t ht x).1
  have s2 {t : Fin n → ℝ} (ht : ∀ i, |t i| ≤ 1) (x : R.X) (h : M.formFun (∑ i, t i • b i) x = 0) :
      (strength M b he₁.le).w t x ≤ S / M.L ^ 2 := (HS M hL1 t ht x).2.1 h
  have s3 {t : Fin n → ℝ} (ht : ∀ i, |t i| ≤ 1) (x : R.X) {r : ℝ} (hr : 0 ≤ r)
      (h : ∀ y, M.dist.r x y < r → M.formFun (∑ i, t i • b i) y = 0) (m : ℕ) :
      (strength M b he₁.le).w t x ≤ S * (E m / (1 + r) ^ m) := by
    refine ((HS M hL1 t ht x).2.2 r hr h).trans (mul_le_mul_of_nonneg_left ?_ hS)
    refine (exp_le_pow_real he₁ hr m).trans ?_
    gcongr
    simp only [E]; linarith
  -- the terms
  have hterm (z : Fin k → R.X) (x : N.Λ) := term_fam D N hK hCv.le hc (by linarith) kr he₁.le hrΘ hCp hql
    hk hCe hK₁ (fun x T dT hT => He R A M F W N _ _ (dir b) (box n) (strength M b he₁.le) x τ t1 t2 t3 T dT hT)
    hC₀ (fun m => le_add_of_nonneg_right (hCe m)) (fun m => le_add_of_nonneg_left (hCp m)) z x
  choose dh hdh using hterm
  have w0 (t : Fin n → ℝ) (x : R.X) := (strength M b he₁.le).nonneg t x
  refine ⟨{
    h := fun a z x => term N D kr τ hk a z x
    sa := fun a z x => term_sa N D kr τ hk a z x
    loc := fun a z x => Net.Local.weaken ((hdh z x).bd a) fun m => by rw [mul_one]; exact k1 hGh m
    gapped := fun a z Nel => ?_
    smooth := fun a z x => (hdh z x).smooth a
    dh := fun a z x => dh z x a
    deriv := fun a z x => (hdh z x).deriv a
    dh_sa := fun a z x t => (hdh z x).deriv_sa (fun a => term_sa N D kr τ hk a z x) a t
    dh_loc := fun a z x t ht => Net.Local.weaken ((hdh z x).dq a t ht) fun m => ?_
    dh_loc' := fun a z x t ht h0 => Net.Local.weaken ((hdh z x).dq a t ht) fun m => ?_
    remote := fun a z x s r hs hr h0 m => ⟨?_, fun t ht => ?_, ?_⟩
    gauge := fun a cc f V Γ hcf hV hΓ z x ψ =>
      term_gauge N D kr hcf hV hΓ hρ hB t1 t2 t3 hk z x ψ
    shift := fun a z z' η hη hη1 hz => ?_ }⟩
  · rw [term_sum N D kr hc τ hk a z]
    exact term_gapped N D kr hc hρ hB t1 t2 t3 t4 hk
      (fun a Y hY u h1 h2 h3 e h4 h5 h6 Nel =>
        Hg R M ((le_max_right _ _).trans hM) F W a Y hY u h1 h2 h3 e h4 h5 h6 Nel) a z Nel
  · calc C₀ m * (Kh * _) ≤ C₀ m * (Kh * (S / M.L)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (s1 ht _) hKh0) (hC₀ m)
      _ = C₀ m * (Kh * S) * (1 / M.L) := by ring
      _ ≤ C m * (1 / M.L) := mul_le_mul_of_nonneg_right (k1 hGhS m) (by positivity)
  · calc C₀ m * (Kh * _) ≤ C₀ m * (Kh * (S / M.L ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (s2 ht _ h0) hKh0) (hC₀ m)
      _ = C₀ m * (Kh * S) * (1 / M.L ^ 2) := by ring
      _ ≤ C m * (1 / M.L ^ 2) := mul_le_mul_of_nonneg_right (k1 hGhS m) (by positivity)
  · refine (Net.Local.norm_le' ((hdh z x).diff a s hs) (mul_nonneg hKh0 (w0 _ _))).trans ?_
    calc ap * (Kh * _) ≤ ap * (Kh * (S * (E m / (1 + r) ^ m))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (s3 hs _ hr h0 m) hKh0) hap0
      _ = ap * (Kh * S * E m) / (1 + r) ^ m := by ring
      _ ≤ C m / (1 + r) ^ m := div_le_div_of_nonneg_right (k3 hGhS m) (by positivity)
  · refine (Net.Local.norm_le' ((hdh z x).ddiff a s hs t ht) (mul_nonneg hKh0 (w0 _ _))).trans ?_
    calc ap * (Kh * _) ≤ ap * (Kh * (S * (E m / (1 + r) ^ m))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (s3 hs _ hr h0 m) hKh0) hap0
      _ = ap * (Kh * S * E m) / (1 + r) ^ m := by ring
      _ ≤ C m / (1 + r) ^ m := div_le_div_of_nonneg_right (k3 hGhS m) (by positivity)
  · refine Net.Local.weaken ((hdh z x).dq a s hs) fun m' => ?_
    have h1 : Kh * (strength M b he₁.le).w s (N.pt x) ≤ C m / (1 + r) ^ m := by
      calc _ ≤ Kh * (S * (E m / (1 + r) ^ m)) := mul_le_mul_of_nonneg_left (s3 hs _ hr h0 m) hKh0
        _ = Kh * S * E m / (1 + r) ^ m := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (k2 hGhS m) (by positivity)
    have h2 := k1 hG1 m'
    rw [mul_one] at h2
    exact mul_le_mul h2 h1 (mul_nonneg hKh0 (w0 _ _)) (hC0 m')
  · -- the shift of the pins
    have hη2 : η ≤ c₁ := by
      have h1 : 1 / c₁ ≤ C 0 := hGc.trans ((hGE 0).trans (hGC 0))
      have h2 := (mul_le_mul_of_nonneg_left h1 hη).trans hη1
      rwa [mul_one_div, div_le_one hc₁] at h2
    obtain ⟨v, dv, v1, v2, v3⟩ := shift_fam D N hK hCv.le hc (by linarith) kr he₁.le hrΘ hCp hql hk hη2 hz
    have hsum (a : closedForms R.X) : ∑ x, term N D kr τ hk a z' x =
        ∑ x, term N D kr τ hk a z x + ∑ j, v j a := by
      rw [term_sum N D kr hc τ hk, term_sum N D kr hc τ hk, v3 a, map_sub, map_sub, map_sub]
      abel
    have hCpC (m : ℕ) : Cp m ≤ C₀ m := le_add_of_nonneg_right (hCe m)
    refine ⟨fun j => v j a, fun j => dv j a, hsum a, fun t => ?_, fun j => ⟨v2 j a, ?_⟩, fun j t ht => ?_⟩
    · have h1 := HasFDerivAt.fun_sum (u := Finset.univ) fun x _ => (hdh z' x).deriv a
      have h2 := (HasFDerivAt.fun_sum (u := Finset.univ) fun x _ => (hdh z x).deriv a).add
        (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (v1 j).deriv a)
      have h3 := h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hsum _))
      have h4 := DFunLike.congr_fun h3 t
      simpa only [add_apply, sum_apply] using h4
    · refine Net.Local.weaken ((v1 j).bd a) fun m => ?_
      have h1 : 0 ≤ Ks * η := mul_nonneg hKs0 hη
      calc Cp m * (shK Kp c * (Cv * η)) = Cp m * (Ks * η) := by rw [hKs]; ring
        _ ≤ C₀ m * (Ks * η) := mul_le_mul_of_nonneg_right (hCpC m) h1
        _ = C₀ m * Ks * η := by ring
        _ ≤ C m * η := mul_le_mul_of_nonneg_right (k1 hGs m) hη
    · refine Net.Local.weaken ((v1 j).dq a t ht) fun m => ?_
      have h1 : 0 ≤ Ks * η := mul_nonneg hKs0 hη
      calc Cp m * (shK Kp c * (Cv * η) * _) = Cp m * (Ks * η * (strength M b he₁.le).w t (z j)) := by
            rw [hKs]; ring
        _ ≤ C₀ m * (Ks * η * (S / M.L)) := mul_le_mul (hCpC m)
            (mul_le_mul_of_nonneg_left (s1 ht _) h1) (mul_nonneg h1 (w0 _ _)) (hC₀ m)
        _ = C₀ m * (Ks * S) * (η / M.L) := by ring
        _ ≤ C m * (η / M.L) := mul_le_mul_of_nonneg_right (k1 hGsS m) (by positivity)

set_option maxHeartbeats 1600000 in
open LocalHam in
/-- **The derivative in the position of a pin** is local at that pin, also when it meets other pins. The
operators are second quantizations of the projections to the complement of the sections that vanish on
the divisor; `ξ` is the velocity in the physical coordinate of `exists_movingPin`. -/
theorem pin_derivative (F2 : DbarL2Estimate) (R : RefSurface) (A κ : ℝ) (k : ℕ)
    (χ : OpenPartialHomeomorph R.X ℂ) (hχ : HolChart χ) (K : Set ℂ) (hK : IsCompact K)
    (hKχ : K ⊆ χ.target) : ∃ (δ L₀ : ℝ) (C : ℕ → ℝ), 0 < δ ∧ 1 ≤ L₀ ∧ ∀ M : MagLine R A, L₀ ≤ M.L →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (N : SurfNet M W κ) (a : closedForms R.X) (Z : R.X →₀ ℕ),
        Z.degree = k → ∃ (h : N.Λ → F →L[ℂ] F) (pin : ℂ → F →L[ℂ] F),
          (∀ x, IsSelfAdjoint (h x)) ∧ (∀ x, N.Local C x 1 (h x)) ∧ ContDiffOn ℝ ∞ pin χ.target ∧
          ∀ ζ ∈ K, IsSelfAdjoint (pin ζ) ∧ N.Local C (N.cell (χ.symm ζ)) 1 (pin ζ) ∧
            (∀ ξ : ℂ, ‖ξ‖ ≤ 1 → N.Local C (N.cell (χ.symm ζ)) M.L (fderiv ℝ pin ζ ξ)) ∧
            ∀ Nel, Gapped (W.sector Nel) (∑ x, h x + pin ζ)
              (M.P W a (Z + Finsupp.single (χ.symm ζ) 1) Nel) (-Nel) δ := by
  by_cases hκ : 0 ≤ κ
  swap
  · refine ⟨1, 1, fun _ => 0, one_pos, le_rfl, fun M _ F _ _ _ W N => absurd ?_ hκ⟩
    obtain ⟨y⟩ : Nonempty R.X := inferInstance
    exact measureReal_nonneg.trans (N.mass (N.cell y))
  let b : Fin 0 → closedForms R.X := fun i => i.elim0
  obtain ⟨e₁, K₀, ρ, Cv, c, c₁, B, L₁, he₁, hK₀, hρ, hCv, hc, hc₁, hB, hL₁, Hs⟩ := exists_setup F2 R A b k
  obtain ⟨Cp, hCp, Hp⟩ := quad_local κ he₁
  obtain ⟨Ce, hCe, K₁, hK₁, He⟩ := energy_fam κ hκ he₁ he₁.le hB (K := 4 * (1 * (K₀ * K₀))) (by positivity)
  obtain ⟨δ, L₂, hδ, hL₂, Hg⟩ := exists_gapped F2 A (k + 1)
  -- the bound of the speed
  obtain ⟨Td, hTd⟩ := hK.exists_bound_of_continuousOn (((R.h.smooth χ hχ).continuousOn).mono hKχ)
  set T : ℝ := √(|A| * |Td|) with hT
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  -- the constants
  set Θ : ℝ := ((k + 2 : ℕ) : ℝ) * e₁ with hΘ
  have hrΘ : e₁ + (k + 1) * e₁ ≤ Θ := by rw [hΘ]; push_cast; linarith
  set Kp : ℝ := pinK Θ e₁ ρ Cv c K₀ k with hKp
  have hKp0 : 0 ≤ Kp := pinK_nonneg hK₀ hCv.le
  have hdu : 0 ≤ duK Kp c := duK_nonneg hKp0
  have hsh : 0 ≤ shK Kp c := shK_nonneg hKp0
  set Kh : ℝ := K₁ + (k + 1) * (Real.exp (e₁ * 2) * (4 * (1 * (duK Kp c * Kp)))) with hKh
  have hKh0 : 0 ≤ Kh := by positivity
  let C₀ : ℕ → ℝ := fun m => Cp m + Ce m
  have hC₀ (m : ℕ) : 0 ≤ C₀ m := add_nonneg (hCp m) (hCe m)
  set K₂ : ℝ := 4 * (1 * (duK Kp c * Kp)) with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  set K₃ : ℝ := shK Kp c * (T + 1) + 1 with hK₃
  have hK₃0 : 0 ≤ K₃ := by positivity
  let C : ℕ → ℝ := fun m => C₀ m * Kh + Cp m * K₂ + limC Cp m * K₃
  have c1 (m : ℕ) : 0 ≤ C₀ m * Kh := mul_nonneg (hC₀ m) hKh0
  have c2 (m : ℕ) : 0 ≤ Cp m * K₂ := mul_nonneg (hCp m) hK₂0
  have c3 (m : ℕ) : 0 ≤ limC Cp m * K₃ := mul_nonneg (limC_nonneg Cp m) hK₃0
  refine ⟨δ, max L₁ L₂, C, hδ, hL₁.trans (le_max_left _ _), fun M hM F _ _ _ W N a Z hZ => ?_⟩
  have hL1 : 1 ≤ M.L := hL₁.trans ((le_max_left _ _).trans hM)
  have hL := M.L_pos
  obtain ⟨D, kr, τ, t1, t2, t3, t4⟩ := Hs he₁.le M ((le_max_left _ _).trans hM)
  have hql : QuadLoc N e₁ Cp := fun y u v K K' h h' => Hp R A M F W N y u v K K' h h'
  have hk : k ≤ k + 1 := Nat.le_succ k
  obtain ⟨z, hz⟩ := exists_points hZ
  have hterm (x : N.Λ) := term_fam D N hK₀ hCv.le hc (by linarith) kr he₁.le hrΘ hCp hql
    hk hCe hK₁ (fun x T dT hT => He R A M F W N _ _ (dir b) (box 0) (strength M b he₁.le) x τ t1 t2 t3 T dT hT)
    hC₀ (fun m => le_add_of_nonneg_right (hCe m)) (fun m => le_add_of_nonneg_left (hCp m)) z x
  have hz0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hrep {ζ : ℂ} (hζ : ζ ∈ χ.target) : movOp D W a Z (χ.symm ζ) =
      pinOp W (D.vec (kr Z hZ.le (χ.symm ζ)) 0 a) := by
    rw [← movOp_eq D W (kr Z hZ.le (χ.symm ζ)) a hz0, PinKer.pt_zero]
  refine ⟨fun x => term N D kr τ hk a z x, fun ζ => movOp D W a Z (χ.symm ζ),
    fun x => term_sa N D kr τ hk a z x, fun x => ?_, fun ζ hζ => ?_, fun ζ hζ => ⟨?_, ?_, fun ξ hξ => ?_,
      fun Nel => ?_⟩⟩
  · obtain ⟨d, hd⟩ := hterm x
    refine Net.Local.weaken (hd.bd a) fun m => ?_
    simp only [C, mul_one]
    linarith [c2 m, c3 m]
  · exact (movOp_contDiffAt D W hχ hζ (kr Z hZ.le _) hc a).contDiffWithinAt
  · change IsSelfAdjoint (movOp D W a Z (χ.symm ζ))
    rw [hrep (hKχ hζ)]; exact pinOp_sa _
  · change N.Local C (N.cell (χ.symm ζ)) 1 (movOp D W a Z (χ.symm ζ))
    rw [hrep (hKχ hζ)]
    obtain ⟨d, hd⟩ := pinOp_fam D N hK₀ hCv.le hc (by linarith) kr he₁.le hrΘ hCp hql hZ.le
      (kr Z hZ.le (χ.symm ζ)) hz0
    refine Net.Local.weaken (hd.bd a) fun m => ?_
    simp only [C, mul_one]
    linarith [c1 m, c3 m]
  · have hT2 : M.h.dens χ ζ / 2 ≤ T ^ 2 := by
      have h1 := (M.cmp χ hχ ζ (hKχ hζ)).2
      have h2 := hTd ζ hζ
      have h3 := M.h.pos χ hχ ζ (hKχ hζ)
      have hA := M.geom.A_one
      rw [hT, Real.sq_sqrt (by positivity)]
      have h4 : A * R.h.dens χ ζ ≤ |A| * |Td| := by
        rw [abs_of_pos (by linarith : 0 < A)]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h2.trans (le_abs_self Td))) (by linarith)
      linarith
    refine Net.Local.weaken (movOp_deriv D W hχ (hKχ hζ) (kr Z hZ.le (χ.symm ζ)) hK₀ hCv.le hc (by linarith) N kr
      he₁.le hrΘ hCp hql hZ.le hL1 a hT0 hT2 hξ) fun m => ?_
    calc limC Cp m * (K₃ * M.L) = limC Cp m * K₃ * M.L := by ring
      _ ≤ C m * M.L := by
          refine mul_le_mul_of_nonneg_right ?_ hL.le
          simp only [C]
          linarith [c1 m, c2 m]
  · have h1 := term_gapped N D kr hc hρ hB t1 t2 t3 t4 (k := k + 1) le_rfl
      (fun a Y hY u h1 h2 h3 e h4 h5 h6 Nel =>
        Hg R M ((le_max_right _ _).trans hM) F W a Y hY u h1 h2 h3 e h4 h5 h6 Nel) a
      (Fin.snoc z (χ.symm ζ)) Nel
    rw [divisor_snoc, hz] at h1
    have h2 : ∑ x, term N D kr τ hk a z x + movOp D W a Z (χ.symm ζ) = ∑ x, enTerm N D τ a x +
        secQ W D a (vanProj M a 0 - vanProj M a (Z + Finsupp.single (χ.symm ζ) 1)) := by
      rw [term_sum N D kr hc τ hk, hz, movOp, add_assoc, ← map_add, sub_add_sub_cancel]
    rw [h2]
    exact h1

end LaughlinBerry
