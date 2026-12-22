-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.CycleChern
public import LaughlinBerry.HigherGenus

@[expose] public section

/-!
# The degree over the positions of one pin

The Chern character on the product cycle on which one pin moves over the whole surface.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

variable {R : RefSurface} {A : ℝ}

namespace PinDegree

variable {k : ℕ}

/-- The product cycle on which only the pin `j` moves. -/
def cycle (R : RefSurface) {k : ℕ} (j : Fin k) (x : Fin k → R.X) : ProductCycle R k Empty where
  free l := l = j
  dec := fun l => inferInstanceAs (Decidable (l = j))
  c := fun _ => 0
  c_smooth := contDiff_const
  c_per i := i.elim
  x := fun l _ => x l
  x_smooth _ := contMDiff_const
  x_per _ _ _ := rfl

variable (j : Fin k) (x : Fin k → R.X)

theorem pins_eq (t : Empty → ℝ) (y : R.X) :
    (cycle R j x).pins t (fun _ => y) = Function.update x j y := by
  funext l
  by_cases h : l = j
  · subst h
    rw [Function.update_self]
    exact dif_pos rfl
  · rw [Function.update_of_ne h]
    exact dif_neg h

theorem integral_eq (f : (Empty → ℝ) → ({l // (cycle R j x).free l} → R.X) → ℂ) :
    (cycle R j x).integral f =
      ∫ y, f 0 (fun _ => y) / (R.h.dens (chartAt ℂ y) (chartAt ℂ y y) : ℂ) ∂R.area := by
  have : IsFiniteMeasure R.area := R.h.finite_area R.isArea
  have h1 : Icc (0 : Empty → ℝ) 1 = univ := eq_univ_of_forall fun t => ⟨fun i => i.elim, fun i => i.elim⟩
  let u : Unique {l // (cycle R j x).free l} := ⟨⟨⟨j, rfl⟩⟩, fun l => Subtype.ext l.2⟩
  rw [ProductCycle.integral, h1, Measure.restrict_univ, volume_pi, Measure.pi_of_empty, integral_dirac]
  have h2 := (measurePreserving_funUnique R.area {l // (cycle R j x).free l}).integral_comp
    (MeasurableEquiv.measurableEmbedding _)
    (fun y => f 0 (fun _ => y) / (R.h.dens (chartAt ℂ y) (chartAt ℂ y y) : ℂ))
  refine Eq.trans ?_ h2
  congr 1
  · congr!
  · funext y
    have h3 : y = fun _ => y default := funext fun l => by rw [Subsingleton.elim l default]
    have h4 : (isEmptyElim : Empty → ℝ) = 0 := Subsingleton.elim _ _
    have h5 : ∏ l, R.h.dens (chartAt ℂ (y l)) (chartAt ℂ (y l) (y l)) =
        R.h.dens (chartAt ℂ (y default)) (chartAt ℂ (y default) (y default)) :=
      Finset.prod_eq_single_of_mem default (Finset.mem_univ _) fun l _ h => absurd (Subsingleton.elim l _) h
    change f isEmptyElim y / _ = f 0 (fun _ => y default) /
      (R.h.dens (chartAt ℂ (y default)) (chartAt ℂ (y default) (y default)) : ℂ)
    rw [h5, h4, ← h3]

/-- The two tangent vectors of the cycle. -/
def idx : Fin 1 × Fin 2 ≃ Empty ⊕ ({l // (cycle R j x).free l} × Fin 2) :=
  let u : Unique {l // (cycle R j x).free l} := ⟨⟨⟨j, rfl⟩⟩, fun l => Subtype.ext l.2⟩
  ((Equiv.ofUnique (Fin 1) {l // (cycle R j x).free l}).prodCongr (Equiv.refl (Fin 2))).trans
    (Equiv.emptySum Empty _).symm

theorem tangent_zero (t : Empty → ℝ) (y : {l // (cycle R j x).free l} → R.X) :
    (cycle R j x).tangent t y (idx j x (0, 0)) = (0, Pi.single j 1) := rfl

theorem tangent_one (t : Empty → ℝ) (y : {l // (cycle R j x).free l} → R.X) :
    (cycle R j x).tangent t y (idx j x (0, 1)) = (0, Pi.single j I) := by
  change ((0 : Fin R.g ⊕ Fin R.g → ℝ),
    (Pi.single j (if (1 : Fin 2) = 0 then (1 : ℂ) else I) : Fin k → ℂ)) = _
  rw [if_neg (by decide)]

theorem chern_antisymm {F V : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (Φ : V → F →L[ℂ] F) (p u v : V) :
    chern Φ p v u = -chern Φ p u v := by
  rw [chern, chern, curvature, curvature, ← smul_neg, ← neg_mul, ← mul_neg, neg_sub]

theorem abelMap_inl (χ : Fin k → OpenPartialHomeomorph R.X ℂ) (z : Fin k → R.X) (ξ : ℂ) (i : Fin R.g) :
    abelMap R χ z (0, Pi.single j ξ) (.inl i) = -formAt (R.basis.e (.inr i)) (χ j) (z j) ξ := by
  change (0 : ℝ) - ∑ l, formAt (R.basis.e (.inr i)) (χ l) (z l) ((Pi.single j ξ : Fin k → ℂ) l) = _
  rw [Finset.sum_eq_single j (fun l _ h => by rw [Pi.single_eq_of_ne h]; simp [formAt])
    (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, zero_sub]

theorem abelMap_inr (χ : Fin k → OpenPartialHomeomorph R.X ℂ) (z : Fin k → R.X) (ξ : ℂ) (i : Fin R.g) :
    abelMap R χ z (0, Pi.single j ξ) (.inr i) = formAt (R.basis.e (.inl i)) (χ j) (z j) ξ := by
  change (0 : ℝ) + ∑ l, formAt (R.basis.e (.inl i)) (χ l) (z l) ((Pi.single j ξ : Fin k → ℂ) l) = _
  rw [Finset.sum_eq_single j (fun l _ h => by rw [Pi.single_eq_of_ne h]; simp [formAt])
    (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, zero_add]

theorem stateForm_antisymm (N : ℕ) (χ : Fin k → OpenPartialHomeomorph R.X ℂ) (z : Fin k → R.X)
    (v v' : (Fin R.g ⊕ Fin R.g → ℝ) × (Fin k → ℂ)) : stateForm R N χ z v' v = -stateForm R N χ z v v' := by
  have h1 : symp (abelMap R χ z v') (abelMap R χ z v) = -symp (abelMap R χ z v) (abelMap R χ z v') := by
    rw [symp, symp, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ l, R.h.dens (χ l) (χ l (z l)) * (conj (v'.2 l) * v.2 l).im / (2 * Real.pi) =
      -∑ l, R.h.dens (χ l) (χ l (z l)) * (conj (v.2 l) * v'.2 l).im / (2 * Real.pi) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [mul_im, conj_re, conj_im]
    ring
  rw [stateForm, stateForm, h1, h2]
  ring

/-- The form on the two tangent vectors at the moving pin, as a density. -/
theorem stateForm_eq (N : ℕ) (z : Fin k → R.X) :
    stateForm R N (fun l => chartAt ℂ (z l)) z (0, Pi.single j 1) (0, Pi.single j I) =
      R.h.dens (chartAt ℂ (z j)) (chartAt ℂ (z j) (z j)) *
        (-(N / (2 * Real.pi)) - 1 / 3 * ∑ i, wedge R.h (R.basis.e (.inl i)) (R.basis.e (.inr i)) (z j)) := by
  have hd : R.h.dens (chartAt ℂ (z j)) (chartAt ℂ (z j) (z j)) ≠ 0 :=
    (R.h.pos _ (holChart_chartAt _) _ ((chartAt ℂ (z j)).map_source (mem_chart_source ℂ (z j)))).ne'
  have h1 : ∑ l, R.h.dens (chartAt ℂ (z l)) (chartAt ℂ (z l) (z l)) *
      (conj ((Pi.single j 1 : Fin k → ℂ) l) * (Pi.single j I : Fin k → ℂ) l).im / (2 * Real.pi) =
      R.h.dens (chartAt ℂ (z j)) (chartAt ℂ (z j) (z j)) / (2 * Real.pi) := by
    rw [Finset.sum_eq_single j (fun l _ h => by rw [Pi.single_eq_of_ne h]; simp)
      (fun h => absurd (Finset.mem_univ j) h)]
    simp
  have h2 : symp (abelMap R (fun l => chartAt ℂ (z l)) z (0, Pi.single j 1))
      (abelMap R (fun l => chartAt ℂ (z l)) z (0, Pi.single j I)) =
      R.h.dens (chartAt ℂ (z j)) (chartAt ℂ (z j) (z j)) *
        ∑ i, wedge R.h (R.basis.e (.inl i)) (R.basis.e (.inr i)) (z j) := by
    rw [symp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abelMap_inl, abelMap_inl, abelMap_inr, abelMap_inr, wedge, mul_div_cancel₀ _ hd]
    simp only [formAt, mul_re, mul_im, conj_re, conj_im, one_re, one_im, I_re, I_im]
    ring
  rw [stateForm]
  change -(N * ∑ l, R.h.dens (chartAt ℂ (z l)) (chartAt ℂ (z l) (z l)) *
      (conj ((Pi.single j 1 : Fin k → ℂ) l) * (Pi.single j I : Fin k → ℂ) l).im / (2 * Real.pi)) - _ = _
  rw [h1, h2]
  ring

end PinDegree

open PinDegree in
/-- **The degree over the positions of one pin** (Proposition 6.1, part 5): the case of one free pin. -/
theorem pin_degree (KZ : KlevtsovZvonkine) (M : MagLine R A) (N k : ℕ) (hN : 2 * (R.g : ℤ) - 1 < N)
    (hQ : M.Filled N k) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F) (a : closedForms R.X) (j : Fin k) (x : Fin k → R.X) :
    ∫ y, M.tr W a (divisor (Function.update x j y)) N
      (chern (M.basisPlot W N a fun l => chartAt ℂ (Function.update x j y l))
        (0, fun l => chartAt ℂ (Function.update x j y l) (Function.update x j y l))
        (0, Pi.single j 1) (0, Pi.single j I)) / (3 ^ R.g * R.h.dens (chartAt ℂ y) (chartAt ℂ y y))
      ∂R.area = -(N : ℂ) - R.g / 3 := by
  have h := cycle_chern KZ M N k hN hQ W a Empty (cycle R j x) 1 (idx j x)
  rw [integral_eq, integral_eq] at h
  have hdens : ∀ y : R.X, R.h.dens (chartAt ℂ y) (chartAt ℂ y y) ≠ 0 := fun y =>
    (R.h.pos _ (holChart_chartAt _) _ ((chartAt ℂ y).map_source (mem_chart_source ℂ y))).ne'
  have h3 : (3 : ℂ) ^ R.g ≠ 0 := pow_ne_zero _ (by norm_num)
  -- the left side
  have hL : ∀ y : R.X, M.tr W a (divisor (Function.update x j y)) N
      (chern (M.basisPlot W N a fun l => chartAt ℂ (Function.update x j y l))
        (0, fun l => chartAt ℂ (Function.update x j y l) (Function.update x j y l))
        (0, Pi.single j 1) (0, Pi.single j I)) =
      (let x' := (cycle R j x).pins 0 fun _ => y
      let χ : Fin k → OpenPartialHomeomorph R.X ℂ := fun j => chartAt ℂ (x' j)
      chernChar (M.ground W (a + ∑ l, (cycle R j x).c 0 l • R.basis.e l) (divisor x') N).topologicalClosure 1
        fun i i' => chern (M.basisPlot W N a χ) ((cycle R j x).c 0, fun j => χ j (x' j))
          ((cycle R j x).tangent 0 (fun _ => y) (idx j x i))
          ((cycle R j x).tangent 0 (fun _ => y) (idx j x i'))) := by
    intro y
    dsimp only
    rw [HigherGenus.chernChar_one _ (by exact chern_antisymm _ _ _ _), tangent_zero, tangent_one, pins_eq]
    have ha : a + ∑ l, (cycle R j x).c 0 l • R.basis.e l = a := by
      change a + ∑ l, (0 : ℝ) • R.basis.e l = a
      simp
    simp only [ha]
    rfl
  have hR : ∀ y : R.X, (((let x' := (cycle R j x).pins 0 fun _ => y
      let χ : Fin k → OpenPartialHomeomorph R.X ℂ := fun j => chartAt ℂ (x' j)
      (expForm 1 fun i i' => stateForm R N χ x' ((cycle R j x).tangent 0 (fun _ => y) (idx j x i))
        ((cycle R j x).tangent 0 (fun _ => y) (idx j x i')) : ℝ)) : ℝ) : ℂ) /
          (R.h.dens (chartAt ℂ y) (chartAt ℂ y y) : ℂ) =
      ((-(N / (2 * Real.pi)) - 1 / 3 * ∑ i, wedge R.h (R.basis.e (.inl i)) (R.basis.e (.inr i)) y : ℝ) : ℂ) := by
    intro y
    dsimp only
    rw [HigherGenus.expForm_one (by exact stateForm_antisymm _ _ _ _ _), tangent_zero, tangent_one, pins_eq,
      stateForm_eq, Function.update_self, ← Complex.ofReal_div, mul_div_cancel_left₀ _ (hdens y)]
  have h4 : ∫ y, (-(N / (2 * Real.pi)) - 1 / 3 * ∑ i, wedge R.h (R.basis.e (.inl i)) (R.basis.e (.inr i)) y)
      ∂R.area = -(N : ℝ) - R.g / 3 := by
    have hfin : IsFiniteMeasure R.area := R.h.finite_area R.isArea
    have hw : ∀ i, Integrable (wedge R.h (R.basis.e (.inl i)) (R.basis.e (.inr i))) R.area := fun i =>
      (HigherGenus.wedge_continuous R.h _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (integrable_const _) ((integrable_finsetSum _ fun i _ => hw i).const_mul _),
      integral_const, integral_const_mul, integral_finsetSum _ fun i _ => hw i, R.area_eq]
    have h5 : ∀ i, ∫ y, wedge R.h (R.basis.e (.inl i)) (R.basis.e (.inr i)) y ∂R.area = 1 := fun i => by
      have := R.basis.ab i i
      rwa [if_pos rfl] at this
    simp only [h5, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
    field_simp
  have h6 : ∫ y, M.tr W a (divisor (Function.update x j y)) N
      (chern (M.basisPlot W N a fun l => chartAt ℂ (Function.update x j y l))
        (0, fun l => chartAt ℂ (Function.update x j y l) (Function.update x j y l))
        (0, Pi.single j 1) (0, Pi.single j I)) / (R.h.dens (chartAt ℂ y) (chartAt ℂ y y) : ℂ) ∂R.area =
      (3 : ℂ) ^ R.g * (-(N : ℂ) - R.g / 3) := by
    simp only [hL]
    refine h.trans ?_
    congr 1
    refine (integral_congr_ae (Filter.Eventually.of_forall hR)).trans ?_
    refine ((integral_ofReal (𝕜 := ℂ)).trans (congrArg _ h4)).trans ?_
    simp
  have h7 : ∀ (u : R.X → ℂ), ∫ y, u y / ((3 : ℂ) ^ R.g * (R.h.dens (chartAt ℂ y) (chartAt ℂ y y) : ℂ)) ∂R.area =
      ((3 : ℂ) ^ R.g)⁻¹ * ∫ y, u y / (R.h.dens (chartAt ℂ y) (chartAt ℂ y y) : ℂ) ∂R.area := fun u => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [div_mul_eq_div_div, div_eq_mul_inv (u y), mul_comm (u y), mul_div_assoc]
  rw [h7, h6, ← mul_assoc, inv_mul_cancel₀ h3, one_mul]

end LaughlinBerry
