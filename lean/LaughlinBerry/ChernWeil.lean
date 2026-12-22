-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Geometry
public import LaughlinBerry.Fock
public import LaughlinDefs
public import LaughlinBerry.TwoForm

@[expose] public section

/-!
# Chern-Weil theory on a product of a torus and copies of the surface

The parameters are `t` in the unit cube of `ℝ^ι`, with periodic boundary conditions, and points `y j` of the
surface. For a family of projections, and a connection on it that differs from the projected one by an
endomorphism-valued one-form `θ`, the integrals of the Chern character forms do not change along a smooth
path of such data. The same holds for scalar closed two-forms that differ by an exact form.

Plan of the proof, in the namespace `ChernWeil`.

* `transgression`: for the values `f` of a curvature on `2m` vectors, the derivative of `∑ σ, sign σ tr ∏ f` along
  a path of connections is an exterior derivative, by Bianchi's identity.
* `fderiv_trOn`: the derivative of the trace over the moving range of a projection.
* `cn`, `cw`: the connection `d + θ + [Φ, dΦ]` on the trivial bundle, for which `Φ` is parallel, and its curvature
  on the ranges of `Φ`; `bianchi_cw`, `evolution_cw`.
* `stokes_path`: Stokes' theorem on the product of the torus and the surfaces, with a partition of unity.
* `Datum.path`: the general theorem; `conn_datum` and `scalar_datum` are the two cases.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

section Defs

variable {R : RefSurface} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (ι κ) in
/-- The tangent vectors at the parameters, in charts at the points. -/
abbrev Tan : Type := (ι → ℝ) × (κ → ℂ)

/-- The coordinate vectors. -/
def tanBasis : ι ⊕ (κ × Fin 2) → Tan ι κ
  | .inl i => (Pi.single i 1, 0)
  | .inr (j, d) => (0, Pi.single j (if d = 0 then 1 else I))

/-- The change from the charts `χ` to the charts `chartAt` at the points `y`, on tangent vectors. -/
def tanMap (χ : κ → OpenPartialHomeomorph R.X ℂ) (y : κ → R.X) : Tan ι κ →L[ℝ] Tan ι κ :=
  (ContinuousLinearMap.id ℝ (ι → ℝ)).prodMap (ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.mul ℝ ℂ (deriv (fun z => chartAt ℂ (y j) ((χ j).symm z)) (χ j (y j)))).comp
      (ContinuousLinearMap.proj j))

/-- The integral of a top-dimensional form, given by its value on the coordinate vectors. -/
def cycleInt (R : RefSurface) {ι κ : Type} [Fintype ι] [Fintype κ] (f : (ι → ℝ) → (κ → R.X) → ℂ) : ℂ :=
  ∫ t in Icc (0 : ι → ℝ) 1, ∫ y, f t y / ∏ j, R.h.dens (chartAt ℂ (y j)) (chartAt ℂ (y j) (y j))
    ∂(Measure.pi fun _ : κ => R.area)

/-- A family of projections of finite rank over the parameters, with the connection `Φ d + θ`. -/
structure CycleConn (R : RefSurface) (ι κ F : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] where
  Φ : (ι → ℝ) → (κ → R.X) → F →L[ℂ] F
  θ : (ι → ℝ) → (κ → R.X) → Tan ι κ →L[ℝ] F →L[ℂ] F
  proj : ∀ t y, IsStarProjection (Φ t y)
  fin : ∀ t y, FiniteDimensional ℂ (LinearMap.range (Φ t y : F →ₗ[ℂ] F))
  comp : ∀ t y v, Φ t y * θ t y v * Φ t y = θ t y v
  Γ : ι → F ≃ₗᵢ[ℂ] F
  per : ∀ i t y ψ, Φ (t + Pi.single i 1) y (Γ i ψ) = Γ i (Φ t y ψ) ∧
    ∀ v, θ (t + Pi.single i 1) y v (Γ i ψ) = Γ i (θ t y v ψ)

namespace CycleConn

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (E : CycleConn R ι κ F)

/-- The projections in the charts `χ`. -/
def chartΦ (χ : κ → OpenPartialHomeomorph R.X ℂ) (p : Tan ι κ) : F →L[ℂ] F :=
  E.Φ p.1 fun j => (χ j).symm (p.2 j)

/-- The one-form in the charts `χ`. -/
def chartθ (χ : κ → OpenPartialHomeomorph R.X ℂ) (p : Tan ι κ) : Tan ι κ →L[ℝ] F →L[ℂ] F :=
  (E.θ p.1 fun j => (χ j).symm (p.2 j)).comp (tanMap χ fun j => (χ j).symm (p.2 j))

/-- `(i / 2π)` times the curvature of the connection `Φ d + θ`, on two tangent vectors. -/
def chernAt (t : ι → ℝ) (y : κ → R.X) (u v : Tan ι κ) : F →L[ℂ] F :=
  let χ : κ → OpenPartialHomeomorph R.X ℂ := fun j => chartAt ℂ (y j)
  let p : Tan ι κ := (t, fun j => chartAt ℂ (y j) (y j))
  (I / (2 * Real.pi)) • (curvature (E.chartΦ χ) p u v +
    E.Φ t y * (fderiv ℝ (E.chartθ χ) p u v - fderiv ℝ (E.chartθ χ) p v u) * E.Φ t y +
    (E.θ t y u * E.θ t y v - E.θ t y v * E.θ t y u))

/-- The integral of the degree `m` part of the Chern character form. -/
def chernInt (m : ℕ) (q : Fin m × Fin 2 ≃ ι ⊕ (κ × Fin 2)) : ℂ :=
  cycleInt R fun t y => chernChar (LinearMap.range (E.Φ t y : F →ₗ[ℂ] F)).topologicalClosure m fun i i' =>
    E.chernAt t y (tanBasis (q i)) (tanBasis (q i'))

end CycleConn

end Defs

namespace ChernWeil

/-! ### The algebra of the transgression -/

section Algebra

variable {B : Type*} [Ring B]

theorem ofFn_prod_succ {m : ℕ} (X : Fin (m + 1) → B) :
    (List.ofFn X).prod = X 0 * (List.ofFn fun i => X (Fin.succ i)).prod := by
  rw [List.ofFn_succ, List.prod_cons]

/-- The commutator with `b` is a derivation of products. -/
theorem sum_comm {m : ℕ} (b : B) (X : Fin m → B) :
    ∑ i, (List.ofFn (Function.update X i (b * X i - X i * b))).prod =
      b * (List.ofFn X).prod - (List.ofFn X).prod * b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have h1 : ∀ i : Fin m, (List.ofFn (Function.update X i.succ (b * X i.succ - X i.succ * b))).prod =
        X 0 * (List.ofFn (Function.update (fun j : Fin m => X j.succ) i
          (b * X i.succ - X i.succ * b))).prod := by
      intro i
      rw [ofFn_prod_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm]
      congr 3
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj, Function.update_of_ne (fun h => hj (Fin.succ_injective _ h))]
    have h2 : (List.ofFn (Function.update X 0 (b * X 0 - X 0 * b))).prod =
        (b * X 0 - X 0 * b) * (List.ofFn fun i => X (Fin.succ i)).prod := by
      rw [ofFn_prod_succ, Function.update_self]
      congr 3
    rw [h2, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, ih fun j => X j.succ, ofFn_prod_succ]
    noncomm_ring

theorem ofFn_update_add {m : ℕ} (X : Fin m → B) (k : Fin m) (x y : B) :
    (List.ofFn (Function.update X k (x + y))).prod =
      (List.ofFn (Function.update X k x)).prod + (List.ofFn (Function.update X k y)).prod := by
  have := (MultilinearMap.mkPiAlgebraFin ℤ m B).map_update_add X k x y
  simpa only [MultilinearMap.mkPiAlgebraFin_apply] using this

theorem ofFn_update_sub {m : ℕ} (X : Fin m → B) (k : Fin m) (x y : B) :
    (List.ofFn (Function.update X k (x - y))).prod =
      (List.ofFn (Function.update X k x)).prod - (List.ofFn (Function.update X k y)).prod := by
  have := (MultilinearMap.mkPiAlgebraFin ℤ m B).map_update_sub X k x y
  simpa only [MultilinearMap.mkPiAlgebraFin_apply] using this

theorem ofFn_update_zero {m : ℕ} (X : Fin m → B) (k : Fin m) :
    (List.ofFn (Function.update X k 0)).prod = 0 := by
  have := (MultilinearMap.mkPiAlgebraFin ℤ m B).map_update_zero X k
  simpa only [MultilinearMap.mkPiAlgebraFin_apply] using this

/-- The sign of a permutation as a complex number. -/
def sg {J : Type*} [Fintype J] [DecidableEq J] (σ : Equiv.Perm J) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ)

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem sg_mul (σ ρ : Equiv.Perm J) : sg (σ * ρ) = sg σ * sg ρ := by
  simp [sg, Equiv.Perm.sign_mul]

theorem sg_swap {i j : J} (h : i ≠ j) : sg (Equiv.swap i j) = -1 := by
  simp [sg, Equiv.Perm.sign_swap h]

/-- A sum over permutations that is alternating under a transposition. -/
theorem sum_swap (g : Equiv.Perm J → ℂ) {i j : J} (h : i ≠ j) :
    ∑ σ, sg σ * g (σ * Equiv.swap i j) = -∑ σ, sg σ * g σ := by
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) fun σ => sg σ * g σ, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.coe_mulRight, sg_mul, sg_swap h]
  ring

/-- A sum over permutations vanishes if the cyclic sums over three indices vanish. -/
theorem sum_cycle (g : Equiv.Perm J → ℂ) {a b d : J} (hab : a ≠ b) (hbd : b ≠ d)
    (h : ∀ σ : Equiv.Perm J, g σ + g (σ * (Equiv.swap a b * Equiv.swap b d)) +
      g (σ * (Equiv.swap a b * Equiv.swap b d) * (Equiv.swap a b * Equiv.swap b d)) = 0) :
    ∑ σ, sg σ * g σ = 0 := by
  set c := Equiv.swap a b * Equiv.swap b d with hc
  have hsc : sg c = 1 := by rw [hc, sg_mul, sg_swap hab, sg_swap hbd]; norm_num
  have h1 : ∀ g : Equiv.Perm J → ℂ, ∑ σ, sg σ * g (σ * c) = ∑ σ, sg σ * g σ := by
    intro g
    rw [← Equiv.sum_comp (Equiv.mulRight c) fun σ => sg σ * g σ]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.coe_mulRight, sg_mul, hsc, mul_one]
  have h2 := h1 fun σ => g (σ * c)
  have h3 : ∑ σ, sg σ * (g σ + g (σ * c) + g (σ * c * c)) = 0 :=
    Finset.sum_eq_zero fun σ _ => by rw [h σ, mul_zero]
  simp only [mul_add, Finset.sum_add_distrib] at h3
  rw [h2, h1 g] at h3
  linear_combination h3 / 3

variable {m : ℕ}

/-- The products of the values of a two-form on the pairs of a permutation. -/
abbrev prs (f : Fin m × Fin 2 → Fin m × Fin 2 → B) (σ : Equiv.Perm (Fin m × Fin 2)) (i : Fin m) : B :=
  f (σ (i, 0)) (σ (i, 1))

/-- **The transgression identity**: `f` are the values of a curvature, `e` those of the velocity of the
connection, `a` those of the connection; `fs`, `e'`, `f'` are derivatives. -/
theorem transgression (τ : B →+ ℂ) (f fs : Fin m × Fin 2 → Fin m × Fin 2 → B) (e a : Fin m × Fin 2 → B)
    (as : B) (e' : Fin m × Fin 2 → Fin m × Fin 2 → B)
    (f' : Fin m × Fin 2 → Fin m × Fin 2 → Fin m × Fin 2 → B)
    (h1 : ∀ i j, fs i j + (as * f i j - f i j * as) =
      (e' i j + (a i * e j - e j * a i)) - (e' j i + (a j * e i - e i * a j)))
    (h2 : ∀ l i j, (f' l i j + (a l * f i j - f i j * a l)) + (f' i j l + (a i * f j l - f j l * a i)) +
      (f' j l i + (a j * f l i - f l i * a j)) = 0)
    (t1 : ∀ σ, τ (as * (List.ofFn (prs f σ)).prod - (List.ofFn (prs f σ)).prod * as) = 0)
    (t2 : ∀ σ k, τ (a (σ (k, 0)) * (List.ofFn (Function.update (prs f σ) k (e (σ (k, 1))))).prod -
      (List.ofFn (Function.update (prs f σ) k (e (σ (k, 1))))).prod * a (σ (k, 0))) = 0) :
    ∑ σ, sg σ * ∑ k, τ (List.ofFn (Function.update (prs f σ) k (fs (σ (k, 0)) (σ (k, 1))))).prod =
      ∑ k, ∑ σ, sg σ * (2 * ∑ i, τ (List.ofFn (Function.update
        (Function.update (prs f σ) k (e (σ (k, 1)))) i
        (Function.update (fun i => f' (σ (k, 0)) (σ (i, 0)) (σ (i, 1))) k
          (e' (σ (k, 0)) (σ (k, 1))) i))).prod) := by
  classical
  set E : Fin m × Fin 2 → Fin m × Fin 2 → B := fun i j => e' i j + (a i * e j - e j * a i) with hE
  -- the left side with covariant derivatives
  have hL : ∀ σ : Equiv.Perm (Fin m × Fin 2),
      ∑ k, τ (List.ofFn (Function.update (prs f σ) k (fs (σ (k, 0)) (σ (k, 1))))).prod =
        ∑ k, (τ (List.ofFn (Function.update (prs f σ) k (E (σ (k, 0)) (σ (k, 1))))).prod -
          τ (List.ofFn (Function.update (prs f σ) k (E (σ (k, 1)) (σ (k, 0))))).prod) := by
    intro σ
    have h3 := t1 σ
    rw [← sum_comm, map_sum] at h3
    rw [← add_zero (∑ k, τ _), ← h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_add, ← ofFn_update_add, ← map_sub, ← ofFn_update_sub]
    congr 5
    exact h1 _ _
  -- the right side with covariant derivatives
  have hR : ∀ (k : Fin m), ∑ σ : Equiv.Perm (Fin m × Fin 2), sg σ * ∑ i, τ (List.ofFn (Function.update
        (Function.update (prs f σ) k (e (σ (k, 1)))) i
        (Function.update (fun i => f' (σ (k, 0)) (σ (i, 0)) (σ (i, 1))) k
          (e' (σ (k, 0)) (σ (k, 1))) i))).prod =
      ∑ σ, sg σ * τ (List.ofFn (Function.update (prs f σ) k (E (σ (k, 0)) (σ (k, 1))))).prod := by
    intro k
    set D : Fin m × Fin 2 → Fin m × Fin 2 → Fin m × Fin 2 → B :=
      fun l i j => f' l i j + (a l * f i j - f i j * a l) with hD
    have h3 : ∀ σ : Equiv.Perm (Fin m × Fin 2), ∑ i, τ (List.ofFn (Function.update
        (Function.update (prs f σ) k (e (σ (k, 1)))) i
        (Function.update (fun i => f' (σ (k, 0)) (σ (i, 0)) (σ (i, 1))) k
          (e' (σ (k, 0)) (σ (k, 1))) i))).prod =
        τ (List.ofFn (Function.update (prs f σ) k (E (σ (k, 0)) (σ (k, 1))))).prod +
          ∑ i ∈ Finset.univ.erase k, τ (List.ofFn (Function.update
            (Function.update (prs f σ) k (e (σ (k, 1)))) i (D (σ (k, 0)) (σ (i, 0)) (σ (i, 1))))).prod := by
      intro σ
      have h4 := t2 σ k
      rw [← sum_comm, map_sum] at h4
      rw [← add_zero (∑ i, τ _), ← h4, ← Finset.sum_add_distrib,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      congr 1
      · rw [← map_add, ← ofFn_update_add]
        simp only [Function.update_self, Function.update_idem, hE]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≠ k := Finset.ne_of_mem_erase hi
        rw [← map_add, ← ofFn_update_add]
        simp only [Function.update_of_ne hik, hD]
    simp only [h3, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [add_eq_left, Finset.sum_comm]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    have n1 : ((k, 0) : Fin m × Fin 2) ≠ (i, 0) := fun h => hik (Prod.ext_iff.1 h).1.symm
    have n2 : ((i, 0) : Fin m × Fin 2) ≠ (i, 1) := by simp
    have n3 : ((k, 0) : Fin m × Fin 2) ≠ (i, 1) := by simp
    refine sum_cycle _ n1 n2 fun σ => ?_
    set c : Equiv.Perm (Fin m × Fin 2) := Equiv.swap (k, 0) (i, 0) * Equiv.swap (i, 0) (i, 1) with hc
    have c1 : c (k, 0) = (i, 0) := by
      rw [hc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne n1 n3, Equiv.swap_apply_left]
    have c2 : c (i, 0) = (i, 1) := by
      rw [hc, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne n3.symm n2.symm]
    have c3 : c (i, 1) = (k, 0) := by
      rw [hc, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
    have c4 : ∀ p : Fin m × Fin 2, p ≠ (k, 0) → p.1 ≠ i → c p = p := by
      intro p hp hpi
      have q1 : p ≠ (i, 0) := fun h => hpi (by rw [h])
      have q2 : p ≠ (i, 1) := fun h => hpi (by rw [h])
      rw [hc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne q1 q2, Equiv.swap_apply_of_ne_of_ne hp q1]
    have h5 : ∀ (σ : Equiv.Perm (Fin m × Fin 2)) (x : B),
        Function.update (Function.update (prs f (σ * c)) k (e ((σ * c) (k, 1)))) i x =
        Function.update (Function.update (prs f σ) k (e (σ (k, 1)))) i x := by
      intro σ x
      funext l
      by_cases hl : l = i
      · subst hl; simp
      rw [Function.update_of_ne hl, Function.update_of_ne hl]
      by_cases hlk : l = k
      · subst hlk
        rw [Function.update_self, Function.update_self, Equiv.Perm.mul_apply, c4 (l, 1) (by simp) hl]
      · rw [Function.update_of_ne hlk, Function.update_of_ne hlk]
        simp only [prs, Equiv.Perm.mul_apply]
        rw [c4 (l, 0) (by simp [hlk]) hl, c4 (l, 1) (by simp) hl]
    rw [h5, h5, h5]
    simp only [Equiv.Perm.mul_apply, c1, c2, c3]
    rw [← map_add, ← map_add, ← ofFn_update_add, ← ofFn_update_add]
    have h6 := h2 (σ (k, 0)) (σ (i, 0)) (σ (i, 1))
    simp only [hD]
    rw [h6, ofFn_update_zero, map_zero]
  simp only [hL, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h7 := hR k
  simp only [Finset.mul_sum] at h7
  have h8 : ∑ σ : Equiv.Perm (Fin m × Fin 2), sg σ *
      τ (List.ofFn (Function.update (prs f σ) k (E (σ (k, 1)) (σ (k, 0))))).prod =
      -∑ σ : Equiv.Perm (Fin m × Fin 2), sg σ *
        τ (List.ofFn (Function.update (prs f σ) k (E (σ (k, 0)) (σ (k, 1))))).prod := by
    rw [← sum_swap _ (show ((k, 0) : Fin m × Fin 2) ≠ (k, 1) by simp)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h9 : Function.update (prs f (σ * Equiv.swap ((k, 0) : Fin m × Fin 2) (k, 1))) k
        (E ((σ * Equiv.swap ((k, 0) : Fin m × Fin 2) (k, 1)) (k, 0))
          ((σ * Equiv.swap ((k, 0) : Fin m × Fin 2) (k, 1)) (k, 1))) =
        Function.update (prs f σ) k (E (σ (k, 1)) (σ (k, 0))) := by
      funext l
      by_cases hlk : l = k
      · subst hlk
        simp [Equiv.Perm.mul_apply]
      · rw [Function.update_of_ne hlk, Function.update_of_ne hlk]
        simp only [prs, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (by simp [hlk]) (by simp [hlk]),
          Equiv.swap_apply_of_ne_of_ne (by simp [hlk]) (by simp [hlk])]
    rw [h9]
  simp only [mul_sub, Finset.sum_sub_distrib, h8, sub_neg_eq_add]
  rw [← h7, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Algebra

/-! ### The trace on the range of a projection -/

section Trace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The range of `Φ`, as a closed subspace. -/
abbrev rg (Φ : F →L[ℂ] F) : Submodule ℂ F := (LinearMap.range (Φ : F →ₗ[ℂ] F)).topologicalClosure

theorem rg_fixed {Φ : F →L[ℂ] F} (hΦ : IsStarProjection Φ) {x : F} (hx : x ∈ rg Φ) : Φ x = x := by
  have h1 : IsClosed {x : F | Φ x = x} := isClosed_eq Φ.continuous continuous_id
  have h2 : (LinearMap.range (Φ : F →ₗ[ℂ] F) : Set F) ⊆ {x : F | Φ x = x} := by
    rintro _ ⟨y, rfl⟩
    have := congrArg (fun T : F →L[ℂ] F => T y) hΦ.isIdempotentElem.eq
    simpa using this
  exact closure_minimal h2 h1 hx

theorem rg_mem (Φ : F →L[ℂ] F) (x : F) : Φ x ∈ rg Φ :=
  Submodule.le_topologicalClosure _ ⟨x, rfl⟩

theorem starProjection_rg {Φ : F →L[ℂ] F} (hΦ : IsStarProjection Φ) (x : F) :
    (rg Φ).starProjection x = Φ x := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (rg_mem Φ x) fun w hw => ?_
  rw [← rg_fixed hΦ hw]
  have h1 := hΦ.isSelfAdjoint
  have h2 : ContinuousLinearMap.adjoint Φ = Φ := h1
  rw [← ContinuousLinearMap.adjoint_inner_left, h2, map_sub]
  have := congrArg (fun T : F →L[ℂ] F => T x) hΦ.isIdempotentElem.eq
  simp only [ContinuousLinearMap.mul_apply] at this
  rw [this, sub_self, inner_zero_left]

/-- The trace of the compression as a linear map. -/
def trL (G : Submodule ℂ F) [G.HasOrthogonalProjection] : (F →L[ℂ] F) →ₗ[ℂ] ℂ where
  toFun := trOn G
  map_add' A B := by
    have : ((G.orthogonalProjectionOnto ∘L (A + B) ∘L G.subtypeL : G →L[ℂ] G) : G →ₗ[ℂ] G) =
        ((G.orthogonalProjectionOnto ∘L A ∘L G.subtypeL : G →L[ℂ] G) : G →ₗ[ℂ] G) +
        ((G.orthogonalProjectionOnto ∘L B ∘L G.subtypeL : G →L[ℂ] G) : G →ₗ[ℂ] G) := by
      ext x; simp
    change LinearMap.trace ℂ G _ = LinearMap.trace ℂ G _ + LinearMap.trace ℂ G _
    rw [← map_add]
    exact congrArg _ this
  map_smul' c A := by
    have : ((G.orthogonalProjectionOnto ∘L (c • A) ∘L G.subtypeL : G →L[ℂ] G) : G →ₗ[ℂ] G) =
        c • ((G.orthogonalProjectionOnto ∘L A ∘L G.subtypeL : G →L[ℂ] G) : G →ₗ[ℂ] G) := by
      ext x; simp
    change LinearMap.trace ℂ G _ = c • LinearMap.trace ℂ G _
    rw [← map_smul]
    exact congrArg _ this

theorem trL_apply (G : Submodule ℂ F) [G.HasOrthogonalProjection] (A : F →L[ℂ] F) :
    trL G A = trOn G A := rfl

section Frame

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- The trace in a frame `S` of the range, with the dual frame `S'`. -/
theorem trOn_frame {Φ : F →L[ℂ] F} (hΦ : IsStarProjection Φ) {S : K →L[ℂ] F} {S' : F →L[ℂ] K}
    (h1 : S' ∘L S = ContinuousLinearMap.id ℂ K) (h2 : S ∘L S' = Φ) (X : F →L[ℂ] F) :
    trOn (rg Φ) X = LinearMap.trace ℂ K ((S' ∘L X ∘L S : K →L[ℂ] K) : K →ₗ[ℂ] K) := by
  have h1' : ∀ x, S' (S x) = x := fun x => congrArg (fun T : K →L[ℂ] K => T x) h1
  have h2' : ∀ x, S (S' x) = Φ x := fun x => congrArg (fun T : F →L[ℂ] F => T x) h2
  have hS : ∀ x, S x ∈ rg Φ := fun x => by
    rw [← h1' x, h2']; exact rg_mem Φ _
  let e : K ≃ₗ[ℂ] rg Φ :=
    { toFun := fun x => ⟨S x, hS x⟩
      map_add' := fun x y => Subtype.ext (map_add S x y)
      map_smul' := fun c x => Subtype.ext (map_smul S c x)
      invFun := fun g => S' g
      left_inv := h1'
      right_inv := fun g => Subtype.ext (by
        change S (S' g) = g
        rw [h2', rg_fixed hΦ g.2]) }
  rw [← LinearMap.trace_conj' _ e]
  change LinearMap.trace ℂ (rg Φ) _ = _
  congr 1
  ext g
  change ((rg Φ).orthogonalProjectionOnto (X g) : F) = S (S' (X (S (S' g))))
  rw [← Submodule.starProjection_apply, starProjection_rg hΦ, h2', h2', rg_fixed hΦ g.2]

variable [FiniteDimensional ℂ K]

theorem trace_aux (s ds : K →L[ℂ] F) (s' ds' : F →L[ℂ] K) (x dx : F →L[ℂ] F)
    (h1 : s' ∘L s = ContinuousLinearMap.id ℂ K) (h3 : ds' ∘L s + s' ∘L ds = 0)
    (h4 : (s ∘L s') ∘L x = x ∘L (s ∘L s')) :
    LinearMap.trace ℂ K ((ds' ∘L x ∘L s + (s' ∘L dx ∘L s + s' ∘L x ∘L ds) : K →L[ℂ] K) : K →ₗ[ℂ] K) =
      LinearMap.trace ℂ K ((s' ∘L dx ∘L s : K →L[ℂ] K) : K →ₗ[ℂ] K) := by
  have h1' : ∀ v, s' (s v) = v := fun v => congrArg (fun T : K →L[ℂ] K => T v) h1
  have h4' : ∀ v, s (s' (x v)) = x (s (s' v)) := fun v => congrArg (fun T : F →L[ℂ] F => T v) h4
  have e1 : ((ds' ∘L x ∘L s : K →L[ℂ] K) : K →ₗ[ℂ] K) =
      ((ds' ∘L s : K →L[ℂ] K) : K →ₗ[ℂ] K) * ((s' ∘L x ∘L s : K →L[ℂ] K) : K →ₗ[ℂ] K) := by
    ext v
    change ds' (x (s v)) = ds' (s (s' (x (s v))))
    rw [h4', h1']
  have e2 : ((s' ∘L x ∘L ds : K →L[ℂ] K) : K →ₗ[ℂ] K) =
      ((s' ∘L x ∘L s : K →L[ℂ] K) : K →ₗ[ℂ] K) * ((s' ∘L ds : K →L[ℂ] K) : K →ₗ[ℂ] K) := by
    ext v
    change s' (x (ds v)) = s' (x (s (s' (ds v))))
    rw [← h4', h1']
  have e3 : ((ds' ∘L s : K →L[ℂ] K) : K →ₗ[ℂ] K) + ((s' ∘L ds : K →L[ℂ] K) : K →ₗ[ℂ] K) = 0 := by
    ext v
    exact congrArg (fun T : K →L[ℂ] K => T v) h3
  have e4 : ((ds' ∘L x ∘L s + (s' ∘L dx ∘L s + s' ∘L x ∘L ds) : K →L[ℂ] K) : K →ₗ[ℂ] K) =
      ((ds' ∘L x ∘L s : K →L[ℂ] K) : K →ₗ[ℂ] K) + (((s' ∘L dx ∘L s : K →L[ℂ] K) : K →ₗ[ℂ] K) +
        ((s' ∘L x ∘L ds : K →L[ℂ] K) : K →ₗ[ℂ] K)) := rfl
  rw [e4, map_add, map_add, e1, e2, LinearMap.trace_mul_comm ℂ ((s' ∘L x ∘L s : K →L[ℂ] K) : K →ₗ[ℂ] K),
    add_comm (LinearMap.trace ℂ K ((s' ∘L dx ∘L s : K →L[ℂ] K) : K →ₗ[ℂ] K)), ← add_assoc, ← map_add,
    ← add_mul, e3, zero_mul, map_zero, zero_add]

theorem trace_aux' (s : K →L[ℂ] F) (s' : F →L[ℂ] K) (b x : F →L[ℂ] F)
    (h1 : s' ∘L s = ContinuousLinearMap.id ℂ K) (h4 : (s ∘L s') ∘L x = x ∘L (s ∘L s')) :
    LinearMap.trace ℂ K ((s' ∘L (b * x) ∘L s : K →L[ℂ] K) : K →ₗ[ℂ] K) =
      LinearMap.trace ℂ K ((s' ∘L (x * b) ∘L s : K →L[ℂ] K) : K →ₗ[ℂ] K) := by
  have h1' : ∀ v, s' (s v) = v := fun v => congrArg (fun T : K →L[ℂ] K => T v) h1
  have h4' : ∀ v, s (s' (x v)) = x (s (s' v)) := fun v => congrArg (fun T : F →L[ℂ] F => T v) h4
  have e1 : ((s' ∘L (b * x) ∘L s : K →L[ℂ] K) : K →ₗ[ℂ] K) =
      ((s' ∘L b ∘L s : K →L[ℂ] K) : K →ₗ[ℂ] K) * ((s' ∘L x ∘L s : K →L[ℂ] K) : K →ₗ[ℂ] K) := by
    ext v
    change s' (b (x (s v))) = s' (b (s (s' (x (s v)))))
    rw [h4', h1']
  have e2 : ((s' ∘L (x * b) ∘L s : K →L[ℂ] K) : K →ₗ[ℂ] K) =
      ((s' ∘L x ∘L s : K →L[ℂ] K) : K →ₗ[ℂ] K) * ((s' ∘L b ∘L s : K →L[ℂ] K) : K →ₗ[ℂ] K) := by
    ext v
    change s' (x (b (s v))) = s' (x (s (s' (b (s v)))))
    rw [← h4', h1']
  rw [e1, e2, LinearMap.trace_mul_comm]

end Frame

theorem fin_rg {Φ : F →L[ℂ] F} (hf : FiniteDimensional ℂ (LinearMap.range (Φ : F →ₗ[ℂ] F))) :
    FiniteDimensional ℂ (rg Φ) := by
  have h : rg Φ = LinearMap.range (Φ : F →ₗ[ℂ] F) :=
    IsClosed.submodule_topologicalClosure_eq (Submodule.closed_of_finiteDimensional _)
  rw [h]; exact hf

theorem frame_one (Φ : F →L[ℂ] F) :
    (rg Φ).orthogonalProjectionOnto ∘L (rg Φ).subtypeL = ContinuousLinearMap.id ℂ (rg Φ) := by
  ext x
  simp

theorem frame_two {Φ : F →L[ℂ] F} (hΦ : IsStarProjection Φ) :
    (rg Φ).subtypeL ∘L (rg Φ).orthogonalProjectionOnto = Φ := by
  ext x
  exact starProjection_rg hΦ x

/-- The trace is cyclic on operators that commute with the projection. -/
theorem trOn_comm {Φ : F →L[ℂ] F} (hΦ : IsStarProjection Φ)
    (hf : FiniteDimensional ℂ (LinearMap.range (Φ : F →ₗ[ℂ] F))) (b x : F →L[ℂ] F) (hx : Φ * x = x * Φ) :
    trOn (rg Φ) (b * x) = trOn (rg Φ) (x * b) := by
  have := fin_rg hf
  rw [trOn_frame hΦ (frame_one Φ) (frame_two hΦ), trOn_frame hΦ (frame_one Φ) (frame_two hΦ)]
  exact trace_aux' _ _ b x (frame_one Φ) (by rw [frame_two hΦ]; exact hx)

/-- The trace does not change under conjugation. -/
theorem trOn_conj {Φ Φ' : F →L[ℂ] F} (hΦ : IsStarProjection Φ) (hΦ' : IsStarProjection Φ')
    (Γ : F ≃ₗᵢ[ℂ] F) (h : ∀ ψ, Φ' (Γ ψ) = Γ (Φ ψ)) (x x' : F →L[ℂ] F) (hx : ∀ ψ, x' (Γ ψ) = Γ (x ψ)) :
    trOn (rg Φ') x' = trOn (rg Φ) x := by
  let G : F →L[ℂ] F := (Γ.toContinuousLinearEquiv : F →L[ℂ] F)
  let G' : F →L[ℂ] F := (Γ.symm.toContinuousLinearEquiv : F →L[ℂ] F)
  have k1 : ∀ v : rg Φ, (rg Φ).orthogonalProjectionOnto (v : F) = v := by simp
  have k2 : ∀ v : F, (((rg Φ).orthogonalProjectionOnto v : rg Φ) : F) = Φ v := starProjection_rg hΦ
  rw [trOn_frame hΦ (frame_one Φ) (frame_two hΦ),
    trOn_frame hΦ' (S := G ∘L (rg Φ).subtypeL) (S' := (rg Φ).orthogonalProjectionOnto ∘L G')]
  · congr 1
    ext v
    change (((rg Φ).orthogonalProjectionOnto (Γ.symm (x' (Γ v))) : rg Φ) : F) =
      ((rg Φ).orthogonalProjectionOnto (x v) : rg Φ)
    rw [hx, Γ.symm_apply_apply]
  · ext v
    change (((rg Φ).orthogonalProjectionOnto (Γ.symm (Γ v)) : rg Φ) : F) = v
    rw [Γ.symm_apply_apply, k1]
  · ext v
    change Γ (((rg Φ).orthogonalProjectionOnto (Γ.symm v) : rg Φ) : F) = Φ' v
    rw [k2, ← h, Γ.apply_symm_apply]

section Family

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

section Comp

variable {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [NormedAddCommGroup V₂]
  [NormedSpace ℂ V₂] [NormedAddCommGroup V₃] [NormedSpace ℂ V₃]

theorem bilin_comp : IsBoundedBilinearMap ℝ
    (fun x : (V₂ →L[ℂ] V₃) × (V₁ →L[ℂ] V₂) => x.1 ∘L x.2) where
  add_left _ _ _ := ContinuousLinearMap.add_comp _ _ _
  smul_left _ _ _ := by ext; simp
  add_right _ _ _ := ContinuousLinearMap.comp_add _ _ _
  smul_right _ _ _ := by ext; simp
  bound := ⟨1, one_pos, fun x y => by rw [one_mul]; exact x.opNorm_comp_le y⟩

theorem contDiffAt_comp {g : W → V₂ →L[ℂ] V₃} {f : W → V₁ →L[ℂ] V₂} {p : W} {n : WithTop ℕ∞}
    (hg : ContDiffAt ℝ n g p) (hf : ContDiffAt ℝ n f p) : ContDiffAt ℝ n (fun q => g q ∘L f q) p :=
  (bilin_comp (V₁ := V₁) (V₂ := V₂) (V₃ := V₃)).contDiff.contDiffAt.comp p (hg.prodMk hf)

theorem hasFDerivAt_comp {g : W → V₂ →L[ℂ] V₃} {f : W → V₁ →L[ℂ] V₂} {p : W}
    (hg : DifferentiableAt ℝ g p) (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun q => g q ∘L f q) p ∧ ∀ u, fderiv ℝ (fun q => g q ∘L f q) p u =
      g p ∘L fderiv ℝ f p u + fderiv ℝ g p u ∘L f p := by
  have h := ((bilin_comp (V₁ := V₁) (V₂ := V₂) (V₃ := V₃)).hasFDerivAt (g p, f p)).comp p
    (hg.hasFDerivAt.prodMk hf.hasFDerivAt)
  refine ⟨h.differentiableAt, fun u => ?_⟩
  exact congrArg (fun L : W →L[ℝ] V₁ →L[ℂ] V₃ => L u) h.fderiv

end Comp

/-- A frame of the ranges near a point, as smooth as the projections. -/
theorem exists_frame {Φ : W → F →L[ℂ] F} {p : W} (hΦ : ∀ᶠ q in 𝓝 p, IsStarProjection (Φ q))
    (hf : FiniteDimensional ℂ (LinearMap.range (Φ p : F →ₗ[ℂ] F))) {n : WithTop ℕ∞}
    (hs : ContDiffAt ℝ n Φ p) :
    ∃ (S : W → rg (Φ p) →L[ℂ] F) (S' : W → F →L[ℂ] rg (Φ p)), ContDiffAt ℝ n S p ∧ ContDiffAt ℝ n S' p ∧
      ∀ᶠ q in 𝓝 p, S' q ∘L S q = ContinuousLinearMap.id ℂ (rg (Φ p)) ∧ S q ∘L S' q = Φ q := by
  have hfin := fin_rg hf
  have hΦp := hΦ.self_of_nhds
  have hcomp : CompleteSpace (rg (Φ p)) := FiniteDimensional.complete ℂ _
  set K := rg (Φ p) with hK
  set w : K →L[ℂ] F := K.subtypeL with hw
  set w' : F →L[ℂ] K := K.orthogonalProjectionOnto with hw'
  set N : W → K →L[ℂ] K := fun q => w' ∘L Φ q ∘L w with hN
  have hNs : ContDiffAt ℝ n N p := contDiffAt_comp contDiffAt_const (contDiffAt_comp hs contDiffAt_const)
  have k1 : ∀ v : K, w' (v : F) = v := by simp [hw']
  have k2 : ∀ v : F, ((w' v : K) : F) = Φ p v := starProjection_rg hΦp
  have hNp : N p = 1 := by
    ext v
    change ((w' (Φ p v) : K) : F) = v
    rw [rg_fixed hΦp v.2, k1]
  have hcN : ContinuousAt N p := hNs.continuousAt
  have hU : ∀ᶠ q in 𝓝 p, IsUnit (N q) := by
    have h1 := Units.isOpen (R := K →L[ℂ] K)
    refine hcN.eventually_mem (h1.mem_nhds ?_)
    rw [hNp]; exact isUnit_one
  have hinv : ContDiffAt ℝ n (fun q => Ring.inverse (N q)) p := by
    have h1 : ContDiffAt ℝ n (Ring.inverse : (K →L[ℂ] K) → K →L[ℂ] K) (N p) := by
      rw [hNp]; exact contDiffAt_ringInverse (R := K →L[ℂ] K) ℝ 1
    exact h1.comp p hNs
  have hd : ∀ᶠ q in 𝓝 p, ‖Φ q - Φ p‖ < 1 := by
    have h1 : ContinuousAt (fun q => ‖Φ q - Φ p‖) p := (hs.continuousAt.sub continuousAt_const).norm
    refine h1.eventually_lt continuousAt_const ?_
    simp
  refine ⟨fun q => Φ q ∘L w, fun q => Ring.inverse (N q) ∘L w' ∘L Φ q, contDiffAt_comp hs contDiffAt_const,
    contDiffAt_comp hinv (contDiffAt_comp contDiffAt_const hs), ?_⟩
  filter_upwards [hΦ, hU, hd] with q h1 h2 h3
  have hid : ∀ v, Φ q (Φ q v) = Φ q v := fun v =>
    congrArg (fun T : F →L[ℂ] F => T v) h1.isIdempotentElem.eq
  have hl : ∀ v, Ring.inverse (N q) (N q v) = v := fun v =>
    congrArg (fun T : K →L[ℂ] K => T v) (Ring.inverse_mul_cancel _ h2)
  have hr : ∀ v, N q (Ring.inverse (N q) v) = v := fun v =>
    congrArg (fun T : K →L[ℂ] K => T v) (Ring.mul_inverse_cancel _ h2)
  have e1 : ∀ v, Ring.inverse (N q) (w' (Φ q (Φ q (w v)))) = v := fun v => by
    rw [hid]; exact hl v
  refine ⟨?_, ?_⟩
  · ext v
    exact congrArg Subtype.val (e1 v)
  · ext v
    change Φ q (w (Ring.inverse (N q) (w' (Φ q v)))) = Φ q v
    set y := Φ q v - Φ q (w (Ring.inverse (N q) (w' (Φ q v)))) with hy
    have y1 : Φ q y = y := by rw [hy, map_sub, hid, hid]
    have y2 : w' y = 0 := by
      rw [hy, map_sub]
      have : w' (Φ q (w (Ring.inverse (N q) (w' (Φ q v))))) = N q (Ring.inverse (N q) (w' (Φ q v))) := rfl
      rw [this, hr, sub_self]
    have y3 : Φ p y = 0 := by rw [← k2, y2]; rfl
    have y4 : y = (Φ q - Φ p) y := by rw [ContinuousLinearMap.sub_apply, y1, y3, sub_zero]
    have y5 : y = 0 := by
      by_contra hne
      have h5 := (Φ q - Φ p).le_opNorm y
      rw [← y4] at h5
      have h6 : 0 < ‖y‖ := norm_pos_iff.2 hne
      nlinarith
    exact (sub_eq_zero.1 y5).symm

/-- The trace over the moving range is as smooth as the data. -/
theorem contDiffAt_trOn {Φ : W → F →L[ℂ] F} {p : W} (hΦ : ∀ᶠ q in 𝓝 p, IsStarProjection (Φ q))
    (hf : FiniteDimensional ℂ (LinearMap.range (Φ p : F →ₗ[ℂ] F))) {n : WithTop ℕ∞}
    (hs : ContDiffAt ℝ n Φ p) {X : W → F →L[ℂ] F} (hX : ContDiffAt ℝ n X p) :
    ContDiffAt ℝ n (fun q => trOn (rg (Φ q)) (X q)) p := by
  have hfin := fin_rg hf
  obtain ⟨S, S', h1, h2, h3⟩ := exists_frame hΦ hf hs
  let T : (rg (Φ p) →L[ℂ] rg (Φ p)) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℂ (rg (Φ p))) ∘ₗ ContinuousLinearMap.coeLM ℂ)
  have h4 : ContDiffAt ℝ n (fun q => T (S' q ∘L X q ∘L S q)) p := by
    have h5 : ContDiff ℝ n (T.restrictScalars ℝ) := ContinuousLinearMap.contDiff _
    exact h5.contDiffAt.comp p (contDiffAt_comp h2 (contDiffAt_comp hX h1))
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [hΦ, h3] with q k1 k2
  exact trOn_frame k1 k2.1 k2.2 (X q)

/-- The derivative of the trace over the moving range, for operators that commute with the projections. -/
theorem fderiv_trOn {Φ : W → F →L[ℂ] F} {p : W} (hΦ : ∀ᶠ q in 𝓝 p, IsStarProjection (Φ q))
    (hf : FiniteDimensional ℂ (LinearMap.range (Φ p : F →ₗ[ℂ] F)))
    (hs : ContDiffAt ℝ 1 Φ p) {X : W → F →L[ℂ] F} (hX : DifferentiableAt ℝ X p)
    (hc : Φ p * X p = X p * Φ p) (u : W) :
    fderiv ℝ (fun q => trOn (rg (Φ q)) (X q)) p u = trOn (rg (Φ p)) (fderiv ℝ X p u) := by
  have hfin := fin_rg hf
  have hΦp := hΦ.self_of_nhds
  obtain ⟨S, S', h1, h2, h3⟩ := exists_frame hΦ hf hs
  let T : (rg (Φ p) →L[ℂ] rg (Φ p)) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℂ (rg (Φ p))) ∘ₗ ContinuousLinearMap.coeLM ℂ)
  have hev : (fun q => trOn (rg (Φ q)) (X q)) =ᶠ[𝓝 p] fun q => T (S' q ∘L X q ∘L S q) := by
    filter_upwards [hΦ, h3] with q k1 k2
    exact trOn_frame k1 k2.1 k2.2 (X q)
  have d1 := h1.differentiableAt one_ne_zero
  have d2 := h2.differentiableAt one_ne_zero
  have d3 := hasFDerivAt_comp hX d1
  have d4 := hasFDerivAt_comp d2 d3.1
  have d5 : (fun q => S' q ∘L S q) =ᶠ[𝓝 p] fun _ => ContinuousLinearMap.id ℂ (rg (Φ p)) := by
    filter_upwards [h3] with q k; exact k.1
  have d7 : S' p ∘L fderiv ℝ S p u + fderiv ℝ S' p u ∘L S p = 0 := by
    rw [← (hasFDerivAt_comp d2 d1).2 u, d5.fderiv_eq, fderiv_fun_const]
    rfl
  have d8 : fderiv ℝ (fun q => T (S' q ∘L X q ∘L S q)) p u =
      T (fderiv ℝ (fun q => S' q ∘L X q ∘L S q) p u) := by
    have h5 : HasFDerivAt (fun x => T x) (T.restrictScalars ℝ) (S' p ∘L X p ∘L S p) :=
      (T.restrictScalars ℝ).hasFDerivAt
    exact congrArg (fun L : W →L[ℝ] ℂ => L u) (h5.comp p d4.1.hasFDerivAt).fderiv
  rw [hev.fderiv_eq, d8]
  obtain ⟨k1, k2⟩ := h3.self_of_nhds
  rw [trOn_frame hΦp k1 k2, ← trace_aux (S p) (fderiv ℝ S p u) (S' p) (fderiv ℝ S' p u) (X p) (fderiv ℝ X p u)
    k1 (by rw [add_comm]; exact d7) (by rw [k2]; exact hc), d4.2 u, d3.2 u]
  change LinearMap.trace ℂ (rg (Φ p)) _ = LinearMap.trace ℂ (rg (Φ p)) _
  congr 2
  rw [ContinuousLinearMap.comp_add, add_comm (fderiv ℝ S' p u ∘L _), add_comm (S' p ∘L X p ∘L _)]
  rfl

end Family

end Trace

/-! ### Connections and curvature in a chart -/

section Local

variable {B : Type*} [NormedRing B] [NormedSpace ℝ B]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (B) in
/-- The multiplication is a bounded real bilinear map. -/
abbrev Bil : Prop := IsBoundedBilinearMap ℝ fun x : B × B => x.1 * x.2

/-- The derivative of `f` in the direction `u`. -/
abbrev dd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : W → E) (u : W) (p : W) : E :=
  fderiv ℝ f p u

theorem smooth_dd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : W → E} {p : W}
    (hf : ContDiffAt ℝ ∞ f p) (u : W) : ContDiffAt ℝ ∞ (dd f u) p :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem dd_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : W → E} {p : W}
    (hf : ContDiffAt ℝ ∞ f p) (u v : W) : dd (dd f u) v p = dd (dd f v) u p := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h2 : ∀ u v, dd (dd f u) v p = fderiv ℝ (fderiv ℝ f) p v u := by
    intro u v
    change fderiv ℝ (fun q => fderiv ℝ f q u) p v = _
    rw [fderiv_clm_apply h1 (differentiableAt_const u)]
    simp
  rw [h2, h2]
  exact (hf.isSymmSndFDerivAt (by simp)) v u

section Mul

variable (hB : Bil B)
include hB

theorem smooth_mul {f g : W → B} {p : W} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f p) (hg : ContDiffAt ℝ n g p) :
    ContDiffAt ℝ n (fun q => f q * g q) p :=
  hB.contDiff.contDiffAt.comp p (hf.prodMk hg)

theorem dd_mul {f g : W → B} {p : W} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (u : W) :
    dd (fun q => f q * g q) u p = f p * dd g u p + dd f u p * g p := by
  have h := (hB.hasFDerivAt (f p, g p)).comp p (hf.hasFDerivAt.prodMk hg.hasFDerivAt)
  exact congrArg (fun L : W →L[ℝ] B => L u) h.fderiv

theorem diff_mul {f g : W → B} {p : W} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun q => f q * g q) p := by
  have h := (hB.hasFDerivAt (f p, g p)).comp p (hf.hasFDerivAt.prodMk hg.hasFDerivAt)
  exact h.differentiableAt

theorem smooth_prod {m : ℕ} {X : Fin m → W → B} {p : W} {n : WithTop ℕ∞} (hX : ∀ i, ContDiffAt ℝ n (X i) p) :
    ContDiffAt ℝ n (fun q => (List.ofFn fun i => X i q).prod) p := by
  induction m with
  | zero => simpa using contDiffAt_const
  | succ m ih =>
    simp only [ofFn_prod_succ]
    exact smooth_mul hB (hX 0) (ih fun i => hX i.succ)

/-- The product rule. -/
theorem dd_prod {m : ℕ} {X : Fin m → W → B} {p : W} (hX : ∀ i, DifferentiableAt ℝ (X i) p) (u : W) :
    DifferentiableAt ℝ (fun q => (List.ofFn fun i => X i q).prod) p ∧
    dd (fun q => (List.ofFn fun i => X i q).prod) u p =
      ∑ i, (List.ofFn (Function.update (fun i => X i p) i (dd (X i) u p))).prod := by
  induction m with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.sum_empty]
    refine ⟨differentiableAt_const _, ?_⟩
    simp [dd]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih fun i => hX i.succ
    simp only [ofFn_prod_succ (X := fun i => X i _)]
    refine ⟨diff_mul hB (hX 0) h1, ?_⟩
    rw [dd_mul hB (hX 0) h1, h2, Fin.sum_univ_succ, add_comm]
    congr 1
    · rw [ofFn_prod_succ, Function.update_self]
      congr 3
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ofFn_prod_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm]
      congr 3
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj, Function.update_of_ne fun h => hj (Fin.succ_injective _ h)]

end Mul

/-- The connection form on the trivial bundle that preserves the ranges of `Φ` and gives there the
connection `Φ d + θ`. -/
def cn (Φ : W → B) (θ : W → W → B) (q u : W) : B := θ q u + (Φ q * dd Φ u q - dd Φ u q * Φ q)

/-- The curvature `da + a ∧ a`. -/
def cv (a : W → W → B) (q u v : W) : B :=
  dd (fun q => a q v) u q - dd (fun q => a q u) v q + (a q u * a q v - a q v * a q u)

/-- Its compression to the ranges. -/
def cw (Φ : W → B) (θ : W → W → B) (q u v : W) : B := Φ q * cv (cn Φ θ) q u v * Φ q

theorem cv_anti (a : W → W → B) (q u v : W) : cv a q u v = -cv a q v u := by
  simp only [cv]; abel

theorem cw_anti (Φ : W → B) (θ : W → W → B) (q u v : W) : cw Φ θ q u v = -cw Φ θ q v u := by
  rw [cw, cv_anti, cw]; noncomm_ring

/-- The assumptions on the data near the point `p`. -/
structure Good (Φ : W → B) (θ : W → W → B) (p : W) : Prop where
  Φs : ContDiffAt ℝ ∞ Φ p
  θs : ∀ u, ContDiffAt ℝ ∞ (fun q => θ q u) p
  idem : ∀ᶠ q in 𝓝 p, Φ q * Φ q = Φ q
  comp : ∀ᶠ q in 𝓝 p, ∀ u, Φ q * θ q u * Φ q = θ q u

theorem smooth_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : W → E} {p : W}
    (hf : ContDiffAt ℝ ∞ f p) : DifferentiableAt ℝ f p := hf.differentiableAt (by simp)

section Curv

variable (hB : Bil B) {Φ : W → B} {θ : W → W → B} {p : W}
include hB

theorem smooth_cn (h : Good Φ θ p) (u : W) : ContDiffAt ℝ ∞ (fun q => cn Φ θ q u) p :=
  (h.θs u).add ((smooth_mul hB h.Φs (smooth_dd h.Φs u)).sub (smooth_mul hB (smooth_dd h.Φs u) h.Φs))

theorem smooth_cv {a : W → W → B} (ha : ∀ u, ContDiffAt ℝ ∞ (fun q => a q u) p) (u v : W) :
    ContDiffAt ℝ ∞ (fun q => cv a q u v) p :=
  ((smooth_dd (ha v) u).sub (smooth_dd (ha u) v)).add
    ((smooth_mul hB (ha u) (ha v)).sub (smooth_mul hB (ha v) (ha u)))

theorem smooth_cw (h : Good Φ θ p) (u v : W) : ContDiffAt ℝ ∞ (fun q => cw Φ θ q u v) p :=
  smooth_mul hB (smooth_mul hB h.Φs (smooth_cv hB (smooth_cn hB h) u v)) h.Φs

/-- **Bianchi's identity** for `da + a ∧ a`. -/
theorem bianchi {a : W → W → B} (ha : ∀ u, ContDiffAt ℝ ∞ (fun q => a q u) p) (u v w : W) :
    (dd (fun q => cv a q v w) u p + (a p u * cv a p v w - cv a p v w * a p u)) +
      (dd (fun q => cv a q w u) v p + (a p v * cv a p w u - cv a p w u * a p v)) +
      (dd (fun q => cv a q u v) w p + (a p w * cv a p u v - cv a p u v * a p w)) = 0 := by
  have hd := fun u => smooth_mem (ha u)
  have hdd := fun u v => smooth_mem (smooth_dd (ha u) v)
  have key : ∀ u v w, dd (fun q => cv a q v w) u p =
      dd (dd (fun q => a q w) v) u p - dd (dd (fun q => a q v) w) u p +
        ((a p v * dd (fun q => a q w) u p + dd (fun q => a q v) u p * a p w) -
          (a p w * dd (fun q => a q v) u p + dd (fun q => a q w) u p * a p v)) := by
    intro u v w
    rw [← dd_mul hB (hd v) (hd w), ← dd_mul hB (hd w) (hd v)]
    have e1 := (((hdd w v).hasFDerivAt.sub (hdd v w).hasFDerivAt).add
      ((diff_mul hB (hd v) (hd w)).hasFDerivAt.sub (diff_mul hB (hd w) (hd v)).hasFDerivAt)).fderiv
    exact congrArg (fun L : W →L[ℝ] B => L u) e1
  rw [key, key, key, dd_symm (ha w) v u, dd_symm (ha u) w v, dd_symm (ha v) w u]
  simp only [cv]
  noncomm_ring

/-- The derivative of an idempotent. -/
theorem dd_idem (h : Good Φ θ p) (u : W) : Φ p * dd Φ u p + dd Φ u p * Φ p = dd Φ u p := by
  have h1 := smooth_mem h.Φs
  rw [← dd_mul hB h1 h1]
  have h2 : (fun q => Φ q * Φ q) =ᶠ[𝓝 p] Φ := h.idem
  simp only [dd, h2.fderiv_eq]

omit [NormedSpace ℝ B] hB in
theorem alg_aux {P x s : B} (hP : P * P = P) (hx : P * x + x * P = x) (hs : P * s * P = s) :
    P * x * P = 0 ∧ P * s = s ∧ s * P = s := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : P * (P * x + x * P) = P * x := by rw [hx]
    rw [mul_add, ← mul_assoc, hP, ← mul_assoc] at h1
    simpa using h1
  · rw [← hs, ← mul_assoc, ← mul_assoc, hP]
  · rw [← hs, mul_assoc, hP]

/-- `Φ` is parallel for the connection. -/
theorem dd_par (h : Good Φ θ p) (u : W) : dd Φ u p = Φ p * cn Φ θ p u - cn Φ θ p u * Φ p := by
  have hP := h.idem.self_of_nhds
  have hx := dd_idem hB h u
  obtain ⟨h1, h2, h3⟩ := alg_aux hP hx (h.comp.self_of_nhds u)
  simp only [cn]
  set P := Φ p
  set x := dd Φ u p
  have e1 : P * (P * x) = P * x := by rw [← mul_assoc, hP]
  have e2 : P * (x * P) = 0 := by rw [← mul_assoc, h1]
  have e3 : x * P * P = x * P := by rw [mul_assoc, hP]
  rw [mul_add, mul_sub, add_mul, sub_mul, h2, h3, e1, e2, h1, e3]
  nth_rw 1 [← hx]
  abel

/-- The compressed curvature in terms of the projections and `θ`. -/
theorem cw_eq (h : Good Φ θ p) (u v : W) : cw Φ θ p u v =
    Φ p * (dd Φ u p * dd Φ v p - dd Φ v p * dd Φ u p) * Φ p +
      Φ p * (dd (fun q => θ q v) u p - dd (fun q => θ q u) v p) * Φ p +
      (θ p u * θ p v - θ p v * θ p u) := by
  have hP := h.idem.self_of_nhds
  obtain ⟨x1, s1, s2⟩ := alg_aux hP (dd_idem hB h u) (h.comp.self_of_nhds u)
  obtain ⟨y1, r1, r2⟩ := alg_aux hP (dd_idem hB h v) (h.comp.self_of_nhds v)
  have hd := smooth_mem h.Φs
  have hdd := fun u => smooth_mem (smooth_dd h.Φs u)
  have key : ∀ u v, dd (fun q => cn Φ θ q v) u p = dd (fun q => θ q v) u p +
      ((Φ p * dd (dd Φ v) u p + dd Φ u p * dd Φ v p) - (dd Φ v p * dd Φ u p + dd (dd Φ v) u p * Φ p)) := by
    intro u v
    rw [← dd_mul hB hd (hdd v), ← dd_mul hB (hdd v) hd]
    have e1 := ((smooth_mem (h.θs v)).hasFDerivAt.add ((diff_mul hB hd (hdd v)).hasFDerivAt.sub
      (diff_mul hB (hdd v) hd).hasFDerivAt)).fderiv
    exact congrArg (fun L : W →L[ℝ] B => L u) e1
  rw [cw, cv, key, key, dd_symm h.Φs u v]
  simp only [cn]
  set P := Φ p
  set x := dd Φ u p
  set y := dd Φ v p
  set s := θ p u
  set r := θ p v
  set z := dd (dd Φ v) u p
  set su := dd (fun q => θ q v) u p
  set rv := dd (fun q => θ q u) v p
  have q1 : ∀ {s x r y : B}, P * x * P = 0 → P * s = s → s * P = s → P * y * P = 0 → P * r = r → r * P = r →
      P * ((s + (P * x - x * P)) * (r + (P * y - y * P))) * P = s * r - P * (x * y) * P := by
    intro s x r y x1 s1 s2 y1 r1 r2
    have e1 : P * (s + (P * x - x * P)) = s + P * x := by
      rw [mul_add, mul_sub, s1, ← mul_assoc, hP, ← mul_assoc, x1, sub_zero]
    have e2 : (r + (P * y - y * P)) * P = r - y * P := by
      rw [add_mul, sub_mul, r2, y1, mul_assoc, hP]; abel
    have e3 : s * (y * P) = 0 := by
      rw [← s2, mul_assoc, ← mul_assoc P, y1, mul_zero]
    have e4 : P * x * r = 0 := by
      rw [← r1, ← mul_assoc, x1, zero_mul]
    calc P * ((s + (P * x - x * P)) * (r + (P * y - y * P))) * P
        = (P * (s + (P * x - x * P))) * ((r + (P * y - y * P)) * P) := by noncomm_ring
      _ = s * r - s * (y * P) + P * x * r - P * (x * y) * P := by rw [e1, e2]; noncomm_ring
      _ = _ := by rw [e3, e4]; abel
  have q2 := q1 x1 s1 s2 y1 r1 r2
  have q3 := q1 y1 r1 r2 x1 s1 s2
  calc _ = P * (2 * (x * y - y * x) + (su - rv)) * P +
        (P * ((s + (P * x - x * P)) * (r + (P * y - y * P))) * P -
          P * ((r + (P * y - y * P)) * (s + (P * x - x * P))) * P) := by noncomm_ring
    _ = _ := by rw [q2, q3]; noncomm_ring

theorem dd_cw (h : Good Φ θ p) (l u v : W) :
    dd (fun q => cw Φ θ q u v) l p + (cn Φ θ p l * cw Φ θ p u v - cw Φ θ p u v * cn Φ θ p l) =
      Φ p * (dd (fun q => cv (cn Φ θ) q u v) l p +
        (cn Φ θ p l * cv (cn Φ θ) p u v - cv (cn Φ θ) p u v * cn Φ θ p l)) * Φ p := by
  have hd := smooth_mem h.Φs
  have hR := smooth_mem (smooth_cv hB (smooth_cn hB h) u v)
  have e1 : dd (fun q => cw Φ θ q u v) l p =
      Φ p * cv (cn Φ θ) p u v * dd Φ l p +
        (Φ p * dd (fun q => cv (cn Φ θ) q u v) l p + dd Φ l p * cv (cn Φ θ) p u v) * Φ p := by
    rw [← dd_mul hB hd hR]
    exact dd_mul hB (diff_mul hB hd hR) hd l
  rw [e1, dd_par hB h l, cw]
  noncomm_ring

/-- **Bianchi's identity** for the compressed curvature. -/
theorem bianchi_cw (h : Good Φ θ p) (u v w : W) :
    (dd (fun q => cw Φ θ q v w) u p + (cn Φ θ p u * cw Φ θ p v w - cw Φ θ p v w * cn Φ θ p u)) +
      (dd (fun q => cw Φ θ q w u) v p + (cn Φ θ p v * cw Φ θ p w u - cw Φ θ p w u * cn Φ θ p v)) +
      (dd (fun q => cw Φ θ q u v) w p + (cn Φ θ p w * cw Φ θ p u v - cw Φ θ p u v * cn Φ θ p w)) = 0 := by
  rw [dd_cw hB h, dd_cw hB h, dd_cw hB h, ← add_mul, ← mul_add, ← add_mul, ← mul_add,
    bianchi hB (smooth_cn hB h) u v w, mul_zero, zero_mul]

/-- The evolution of the curvature in the direction `s`. -/
theorem evolution_cw (h : Good Φ θ p) (s u v : W) :
    dd (fun q => cw Φ θ q u v) s p + (cn Φ θ p s * cw Φ θ p u v - cw Φ θ p u v * cn Φ θ p s) =
      (dd (fun q => cw Φ θ q s v) u p + (cn Φ θ p u * cw Φ θ p s v - cw Φ θ p s v * cn Φ θ p u)) -
      (dd (fun q => cw Φ θ q s u) v p + (cn Φ θ p v * cw Φ θ p s u - cw Φ θ p s u * cn Φ θ p v)) := by
  have h1 := bianchi_cw hB h s u v
  have h2 : dd (fun q => cw Φ θ q v s) u p = -dd (fun q => cw Φ θ q s v) u p := by
    have : (fun q => cw Φ θ q v s) = fun q => -cw Φ θ q s v := funext fun q => cw_anti Φ θ q v s
    rw [this]
    simp [dd]
  rw [h2, cw_anti Φ θ p v s] at h1
  rw [← sub_eq_zero, ← h1]
  noncomm_ring

omit hB in
theorem cw_comm (h : Φ p * Φ p = Φ p) (u v : W) : Φ p * cw Φ θ p u v = cw Φ θ p u v * Φ p := by
  simp only [cw]
  rw [mul_assoc _ (Φ p) (Φ p), h, ← mul_assoc, ← mul_assoc, h]

end Curv

end Local

/-! ### Integrals of derivatives over the unit cube and the plane -/

section Integrals

/-- The integral of a derivative of a function with compact support vanishes. -/
theorem int_dz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure] {G : E → ℂ} (hG : ContDiff ℝ 1 G)
    (hc : HasCompactSupport G) (w : E) : ∫ z, fderiv ℝ G z w ∂μ = 0 := by
  have h1 : Continuous fun z => fderiv ℝ G z w :=
    (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h2 : HasCompactSupport fun z => fderiv ℝ G z w := hc.fderiv_apply (𝕜 := ℝ) w
  have h3 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := fun _ : E => (1 : ℂ)) (g := G)
    (v := w) (by simp) (by simpa using h1.integrable_of_hasCompactSupport h2)
    (by simpa using hG.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hG.differentiable one_ne_zero x)
  simpa using h3

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The integral of a derivative of a periodic function over the unit cube vanishes. -/
theorem int_dt {G : (ι → ℝ) → ℂ} (hG : ContDiff ℝ 1 G) (i : ι) (hp : ∀ t, G (t + Pi.single i 1) = G t) :
    ∫ t in Icc (0 : ι → ℝ) 1, fderiv ℝ G t (Pi.single i 1) = 0 := by
  have hne : Nonempty ι := ⟨i⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_pos.ne'
  let e : Fin (n + 1) ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  let eL : (ι → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) := (LinearEquiv.funCongrLeft ℝ ℝ e).toContinuousLinearEquiv
  have heL : ∀ x k, eL x k = x (e k) := fun x k => rfl
  have he1 : ∀ k, eL.symm (Pi.single k 1) = Pi.single (e k) 1 := by
    intro k
    rw [ContinuousLinearEquiv.symm_apply_eq]
    funext l
    rw [heL]
    by_cases h : l = k
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (e.injective h')]
  set k₀ := e.symm i with hk₀
  have hek : e k₀ = i := e.apply_symm_apply i
  have hvol : MeasurePreserving eL volume volume := by
    have h1 := (volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e).symm
    exact h1
  have hcd : Continuous fun t => fderiv ℝ G t (Pi.single i 1) :=
    (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := integral_divergence_of_hasFDerivAt_off_countable_of_equiv eL
    (fun x y => by
      constructor
      · intro h j
        have := h (e.symm j)
        rwa [heL, heL, e.apply_symm_apply] at this
      · intro h k
        exact h (e k))
    hvol (fun k => if k = k₀ then G else 0) (fun k => if k = k₀ then fderiv ℝ G else 0) ∅ countable_empty
    0 1 zero_le_one
    (fun k => by
      split_ifs
      · exact hG.continuous.continuousOn
      · exact continuousOn_const)
    (fun x _ k => by
      split_ifs
      · exact (hG.differentiable one_ne_zero x).hasFDerivAt
      · exact hasFDerivAt_const _ _)
    (fun t => fderiv ℝ G t (Pi.single i 1))
    (fun t => by
      rw [Finset.sum_eq_single k₀]
      · rw [if_pos rfl, he1, hek]
      · intro k _ hk
        rw [if_neg hk]; rfl
      · intro h; exact absurd (Finset.mem_univ _) h)
    (hcd.continuousOn.integrableOn_compact isCompact_Icc)
  rw [h]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = k₀
  · subst hk
    rw [sub_eq_zero]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [if_true]
    rw [← hp (eL.symm (Fin.insertNth (α := fun _ => ℝ) k₀ (eL 0 k₀) x))]
    congr 1
    rw [ContinuousLinearEquiv.symm_apply_eq, map_add, eL.apply_symm_apply]
    funext l
    refine Fin.succAboveCases k₀ ?_ (fun l => ?_) l
    · rw [Pi.add_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
      simp [heL, hek]
    · rw [Pi.add_apply, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, heL,
        Pi.single_eq_of_ne, add_zero]
      intro h'
      exact Fin.succAbove_ne k₀ l (e.injective (h'.trans hek.symm))
  · simp [hk]

variable (ι κ) in
/-- The measure on the unit cube and the coordinates of the points. -/
def cubeM : Measure (Tan ι κ) := (volume.restrict (Icc (0 : ι → ℝ) 1)).prod volume

instance : SFinite (cubeM ι κ) := by unfold cubeM; infer_instance

theorem cubeM_eq : cubeM ι κ = (volume : Measure (Tan ι κ)).restrict (Icc 0 1 ×ˢ univ) := by
  rw [cubeM, ← Measure.restrict_univ (μ := (volume : Measure (κ → ℂ))), Measure.prod_restrict]
  rfl

theorem integrable_cube {g : Tan ι κ → ℂ} (hg : Continuous g) {K : Set (κ → ℂ)} (hK : IsCompact K)
    (h0 : ∀ x, x.2 ∉ K → g x = 0) : Integrable g (cubeM ι κ) := by
  rw [cubeM_eq]
  have h1 : IntegrableOn g (Icc 0 1 ×ˢ K) :=
    hg.continuousOn.integrableOn_compact (isCompact_Icc.prod hK)
  refine h1.of_forall_sdiff_eq_zero (measurableSet_Icc.prod MeasurableSet.univ) fun x hx => h0 x fun hx' => ?_
  exact hx.2 ⟨hx.1.1, hx'⟩

theorem ae_cube : ∀ᵐ x ∂cubeM ι κ, x.1 ∈ Icc (0 : ι → ℝ) 1 := by
  rw [cubeM_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with x hx
  exact hx.1

theorem fderiv_zero_off {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : V → E} {C : Set V} (hC : IsClosed C) (h0 : ∀ x ∉ C, g x = 0) {x : V} (hx : x ∉ C) :
    fderiv ℝ g x = 0 := by
  have : g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy
    exact h0 y hy
  rw [this.fderiv_eq]; simp

theorem compact_of_zero {V : Type*} [TopologicalSpace V] [T2Space V] {g : V → ℂ} {K : Set V} (hK : IsCompact K)
    (h0 : ∀ x ∉ K, g x = 0) : HasCompactSupport g :=
  HasCompactSupport.intro hK h0

/-- **Stokes' theorem in the coordinates**: the integral of a derivative of a function that is periodic in
`t` and has a compact support in the coordinates of the points vanishes. -/
theorem int_dir {g : Tan ι κ → ℂ} (hg : ContDiff ℝ 1 g) {K : Set (κ → ℂ)} (hK : IsCompact K)
    (h0 : ∀ x, x.2 ∉ K → g x = 0) (hp : ∀ i t z, g (t + Pi.single i 1, z) = g (t, z)) (v : Tan ι κ) :
    ∫ x, fderiv ℝ g x v ∂cubeM ι κ = 0 := by
  have hC : IsClosed {x : Tan ι κ | x.2 ∈ K} := hK.isClosed.preimage continuous_snd
  have hd0 : ∀ x : Tan ι κ, x.2 ∉ K → fderiv ℝ g x = 0 := fun x hx => fderiv_zero_off hC h0 hx
  have hcd : ∀ w, Continuous fun x => fderiv ℝ g x w := fun w =>
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : ∀ w, Integrable (fun x => fderiv ℝ g x w) (cubeM ι κ) := fun w =>
    integrable_cube (hcd w) hK fun x hx => by rw [hd0 x hx]; rfl
  have hdiff := hg.differentiable one_ne_zero
  have hz : ∫ x, fderiv ℝ g x (0, v.2) ∂cubeM ι κ = 0 := by
    rw [cubeM, integral_prod _ (hi _)]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t => ?_)
    have h1 : ContDiff ℝ 1 fun z => g (t, z) := hg.comp (contDiff_const.prodMk contDiff_id)
    have h2 := int_dz (μ := (volume : Measure (κ → ℂ))) h1 (compact_of_zero hK fun z hz => h0 (t, z) hz) v.2
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)) h2
    have h3 : HasFDerivAt (fun z => (t, z)) (ContinuousLinearMap.inr ℝ (ι → ℝ) (κ → ℂ)) z :=
      hasFDerivAt_prodMk_right t z
    have h4 := ((hdiff (t, z)).hasFDerivAt.comp z h3).fderiv
    exact (congrArg (fun L : (κ → ℂ) →L[ℝ] ℂ => L v.2) h4).symm
  have ht : ∀ i, ∫ x, fderiv ℝ g x (Pi.single i 1, 0) ∂cubeM ι κ = 0 := by
    intro i
    rw [cubeM, integral_prod_symm _ (hi _)]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
    have h1 : ContDiff ℝ 1 fun t => g (t, z) := hg.comp (contDiff_id.prodMk contDiff_const)
    have h2 := int_dt h1 i fun t => hp i t z
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)) h2
    have h3 : HasFDerivAt (fun t => (t, z)) (ContinuousLinearMap.inl ℝ (ι → ℝ) (κ → ℂ)) t :=
      hasFDerivAt_prodMk_left t z
    have h4 := ((hdiff (t, z)).hasFDerivAt.comp t h3).fderiv
    exact (congrArg (fun L : (ι → ℝ) →L[ℝ] ℂ => L (Pi.single i 1)) h4).symm
  have hv : v = ∑ i, v.1 i • ((Pi.single i 1, 0) : Tan ι κ) + (0, v.2) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum]
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    · rw [Prod.snd_add, Prod.snd_sum]
      simp
  have hsum : ∀ x, fderiv ℝ g x v = ∑ i, v.1 i • fderiv ℝ g x (Pi.single i 1, 0) + fderiv ℝ g x (0, v.2) := by
    intro x
    conv_lhs => rw [hv]
    rw [map_add, map_sum]
    simp only [map_smul]
  simp only [hsum]
  have hi' : ∀ i, Integrable (fun x => v.1 i • fderiv ℝ g x (Pi.single i 1, 0)) (cubeM ι κ) := fun i =>
    (hi _).smul (v.1 i)
  rw [integral_add (integrable_finsetSum _ fun i _ => hi' i) (hi _), hz, add_zero,
    integral_finsetSum _ fun i _ => hi' i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_smul, ht, smul_zero]

/-- The derivative of the integral with respect to a parameter. -/
theorem int_ds {g : ℝ × Tan ι κ → ℂ} (hg : ContDiff ℝ 1 g) {K : Set (κ → ℂ)} (hK : IsCompact K)
    (h0 : ∀ s x, x.2 ∉ K → g (s, x) = 0) (s : ℝ) :
    HasDerivAt (fun s => ∫ x, g (s, x) ∂cubeM ι κ) (∫ x, fderiv ℝ g (s, x) (1, 0) ∂cubeM ι κ) s := by
  have hcd : Continuous fun x => fderiv ℝ g x (1, 0) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hC : IsClosed {x : ℝ × Tan ι κ | x.2.2 ∈ K} :=
    hK.isClosed.preimage (continuous_snd.comp continuous_snd)
  have hd0 : ∀ s, ∀ x : Tan ι κ, x.2 ∉ K → fderiv ℝ g (s, x) = 0 := fun s x hx =>
    fderiv_zero_off hC (fun y hy => h0 y.1 y.2 hy) (x := (s, x)) hx
  obtain ⟨C, hCb⟩ := ((isCompact_closedBall s 1).prod ((isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).prod
    hK)).exists_bound_of_continuousOn hcd.continuousOn
  have hfin : cubeM ι κ (univ ×ˢ K) ≠ ⊤ := by
    rw [cubeM, Measure.prod_prod]
    refine ENNReal.mul_ne_top ?_ hK.measure_lt_top.ne
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top.ne
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s x => g (s, x))
    (F' := fun s x => fderiv ℝ g (s, x) (1, 0)) (bound := (univ ×ˢ K : Set (Tan ι κ)).indicator fun _ => C)
    (Metric.closedBall_mem_nhds s one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall fun s =>
      (hg.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact integrable_cube (hg.continuous.comp (continuous_const.prodMk continuous_id)) hK fun x hx => h0 s x hx
  · exact (hcd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_cube] with x hx s' hs'
    by_cases hxK : x.2 ∈ K
    · rw [indicator_of_mem (show x ∈ (univ ×ˢ K : Set (Tan ι κ)) from ⟨mem_univ _, hxK⟩)]
      exact hCb (s', x) ⟨hs', hx, hxK⟩
    · rw [indicator_of_notMem fun h => hxK h.2, hd0 s' x hxK]
      simp
  · rw [integrable_indicator_iff (MeasurableSet.univ.prod hK.isClosed.measurableSet)]
    exact integrableOn_const hfin
  · refine Filter.Eventually.of_forall fun x s' _ => ?_
    have h3 : HasFDerivAt (fun s => (s, x)) (ContinuousLinearMap.inl ℝ ℝ (Tan ι κ)) s' :=
      hasFDerivAt_prodMk_left s' x
    have h4 : HasDerivAt (fun s => g (s, x)) _ s' :=
      ((hg.differentiable one_ne_zero (s', x)).hasFDerivAt.comp s' h3).hasDerivAt
    simpa using h4

end Integrals

/-! ### Integrals over products of the surface in charts -/

section Push

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A product of measures with densities. -/
theorem pi_dens {T : κ → Set ℂ} (hT : ∀ j, MeasurableSet (T j)) {d : κ → ℂ → ℝ}
    (hd : ∀ j, AEMeasurable (d j) (volume.restrict (T j))) (h0 : ∀ j, ∀ z ∈ T j, 0 ≤ d j z)
    (hf : ∀ j, IsFiniteMeasure ((volume.restrict (T j)).withDensity fun z => ENNReal.ofReal (d j z))) :
    Measure.pi (fun j => (volume.restrict (T j)).withDensity fun z => ENNReal.ofReal (d j z)) =
      (volume.restrict (univ.pi T)).withDensity fun z => ENNReal.ofReal (∏ j, d j (z j)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hint : ∀ j, Integrable (d j) (volume.restrict (T j)) := by
    intro j
    refine ⟨(hd j).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · have := (hf j).measure_univ_lt_top
      rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    · filter_upwards [ae_restrict_mem (hT j)] with z hz using h0 j z hz
  have hint' : ∀ j, Integrable (d j) ((volume.restrict (T j)).restrict (s j)) := fun j =>
    (hint j).restrict
  have hnn : ∀ j, 0 ≤ᵐ[(volume.restrict (T j)).restrict (s j)] d j := fun j => by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_restrict_mem (hT j)] with z hz using h0 j z hz
  have e1 : (volume.restrict (univ.pi T)).restrict (univ.pi s) =
      Measure.pi fun j => ((volume : Measure ℂ).restrict (T j)).restrict (s j) := by
    rw [← Measure.restrict_pi_pi, ← Measure.restrict_pi_pi]
    rfl
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← ofReal_integral_eq_lintegral_ofReal, e1,
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg fun j _ => integral_nonneg_of_ae (hnn j)]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [withDensity_apply _ (hs j), ofReal_integral_eq_lintegral_ofReal (hint' j) (hnn j)]
  · rw [e1]
    exact Integrable.fintype_prod_dep hint'
  · refine ae_restrict_of_ae ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi hT)] with z hz
    exact Finset.prod_nonneg fun j _ => h0 j _ (hz j (mem_univ j))

variable {R : RefSurface}

/-- The point with the coordinates `z` in the charts `χ`. -/
abbrev pt (χ : κ → OpenPartialHomeomorph R.X ℂ) (z : κ → ℂ) : κ → R.X := fun j => (χ j).symm (z j)

/-- The coordinates in the charts `χ`. -/
abbrev tg (χ : κ → OpenPartialHomeomorph R.X ℂ) : Set (κ → ℂ) := univ.pi fun j => (χ j).target

/-- The points in the domains of the charts `χ`. -/
abbrev src (χ : κ → OpenPartialHomeomorph R.X ℂ) : Set (κ → R.X) := univ.pi fun j => (χ j).source

theorem tg_open (χ : κ → OpenPartialHomeomorph R.X ℂ) : IsOpen (tg χ) :=
  isOpen_set_pi finite_univ fun j _ => (χ j).open_target

variable (R κ) in
/-- The product measure on the points. -/
abbrev areaM : Measure (κ → R.X) := Measure.pi fun _ : κ => R.area

instance : IsFiniteMeasure R.area := R.h.finite_area R.isArea

/-- Integrals over products of domains of charts. -/
theorem chart_integral {χ : κ → OpenPartialHomeomorph R.X ℂ} (hχ : ∀ j, HolChart (χ j))
    {f : (κ → R.X) → ℂ} {g : (κ → ℂ) → ℂ} (hg : ContinuousOn g (tg χ)) (hgi : IntegrableOn g (tg χ))
    (hfg : ∀ z ∈ tg χ, g z = ((∏ j, R.h.dens (χ j) (z j) : ℝ) : ℂ) * f (pt χ z))
    (hf0 : ∀ y ∉ src χ, f y = 0) :
    Integrable f (areaM κ R) ∧ ∫ y, f y ∂areaM κ R = ∫ z in tg χ, g z := by
  set Y : (κ → R.X) → κ → ℂ := fun y j => χ j (y j) with hY
  have hsm : ∀ j, MeasurableSet (χ j).source := fun j => (χ j).open_source.measurableSet
  have htm : ∀ j, MeasurableSet (χ j).target := fun j => (χ j).open_target.measurableSet
  have hTm : MeasurableSet (tg χ) := MeasurableSet.univ_pi htm
  have hSm : MeasurableSet (src χ) := MeasurableSet.univ_pi hsm
  have hrc : ∀ j, AEMeasurable (χ j) (R.area.restrict (χ j).source) := fun j =>
    (χ j).continuousOn.aemeasurable (hsm j)
  have hMr : (areaM κ R).restrict (src χ) = Measure.pi fun j => R.area.restrict (χ j).source :=
    Measure.restrict_pi_pi _ _
  have hdm : ∀ j, AEMeasurable (R.h.dens (χ j)) (volume.restrict (χ j).target) := fun j =>
    (R.h.smooth _ (hχ j)).continuousOn.aemeasurable (htm j)
  have hd0 : ∀ j, ∀ z ∈ (χ j).target, 0 < R.h.dens (χ j) z := fun j => R.h.pos _ (hχ j)
  have hfin : ∀ j, IsFiniteMeasure ((volume.restrict (χ j).target).withDensity fun z =>
      ENNReal.ofReal (R.h.dens (χ j) z)) := fun j => by
    rw [← R.isArea _ (hχ j)]; infer_instance
  have hYm : AEMeasurable Y ((areaM κ R).restrict (src χ)) := by
    rw [hMr]
    exact .of_eval fun j =>
      (hrc j).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ j)
  have hmap : ((areaM κ R).restrict (src χ)).map Y =
      (volume.restrict (tg χ)).withDensity fun z => ENNReal.ofReal (∏ j, R.h.dens (χ j) (z j)) := by
    have h1 : ∀ j, IsFiniteMeasure ((R.area.restrict (χ j).source).map (χ j)) := fun j => inferInstance
    rw [hMr, hY, Measure.pi_map_pi hrc, ← pi_dens htm hdm (fun j z hz => (hd0 j z hz).le) hfin]
    congr 1
    funext j
    exact R.isArea _ (hχ j)
  have hpos : ∀ z ∈ tg χ, 0 < ∏ j, R.h.dens (χ j) (z j) := fun z hz =>
    Finset.prod_pos fun j _ => hd0 j _ (hz j (mem_univ j))
  have hdc : ContinuousOn (fun z : κ → ℂ => ∏ j, R.h.dens (χ j) (z j)) (tg χ) := by
    refine continuousOn_finsetProd _ fun j _ => ?_
    exact (R.h.smooth _ (hχ j)).continuousOn.comp (continuous_apply j).continuousOn
      fun z hz => hz j (mem_univ j)
  have hFc : AEStronglyMeasurable (fun z => f (pt χ z)) (volume.restrict (tg χ)) := by
    have h1 : ContinuousOn (fun z => ((∏ j, R.h.dens (χ j) (z j) : ℝ) : ℂ)⁻¹ * g z) (tg χ) := by
      refine ContinuousOn.mul (ContinuousOn.inv₀ (continuous_ofReal.comp_continuousOn hdc) fun z hz => ?_) hg
      exact ofReal_ne_zero.2 (hpos z hz).ne'
    refine (h1.aestronglyMeasurable hTm).congr ?_
    filter_upwards [ae_restrict_mem hTm] with z hz
    rw [hfg z hz, inv_mul_cancel_left₀ (ofReal_ne_zero.2 (hpos z hz).ne')]
  have hDm : AEMeasurable (fun z : κ → ℂ => ENNReal.ofReal (∏ j, R.h.dens (χ j) (z j)))
      (volume.restrict (tg χ)) := (hdc.aemeasurable hTm).ennreal_ofReal
  have hFc' : AEStronglyMeasurable (fun z => f (pt χ z)) (((areaM κ R).restrict (src χ)).map Y) := by
    rw [hmap]
    exact hFc.mono_ac (withDensity_absolutelyContinuous _ _)
  have hlt : ∀ᵐ z ∂volume.restrict (tg χ), ENNReal.ofReal (∏ j, R.h.dens (χ j) (z j)) < ⊤ :=
    Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top
  have hsmul : (fun z => (ENNReal.ofReal (∏ j, R.h.dens (χ j) (z j))).toReal • f (pt χ z)) =ᵐ[volume.restrict
      (tg χ)] g := by
    filter_upwards [ae_restrict_mem hTm] with z hz
    rw [ENNReal.toReal_ofReal (hpos z hz).le, hfg z hz, real_smul]
  have hYf : (fun y => f (pt χ (Y y))) =ᵐ[(areaM κ R).restrict (src χ)] f := by
    filter_upwards [ae_restrict_mem hSm] with y hy
    congr 1
    funext j
    exact (χ j).left_inv (hy j (mem_univ j))
  have hI : IntegrableOn f (src χ) (areaM κ R) := by
    have h1 : Integrable (fun z => f (pt χ z)) (((areaM κ R).restrict (src χ)).map Y) := by
      rw [hmap, integrable_withDensity_iff_integrable_smul₀' hDm hlt]
      exact (integrable_congr hsmul).2 hgi
    exact (integrable_congr hYf).1 ((integrable_map_measure hFc' hYm).1 h1)
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ]
    exact hI.of_forall_sdiff_eq_zero MeasurableSet.univ fun y hy => hf0 y hy.2
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf0, ← integral_congr_ae hYf,
      ← integral_map hYm hFc', hmap, integral_withDensity_eq_integral_toReal_smul₀ hDm hlt,
      integral_congr_ae hsmul]

variable (ι) in
/-- The determinant of `tanMap`. -/
abbrev jac (χ : κ → OpenPartialHomeomorph R.X ℂ) (y : κ → R.X) : ℝ :=
  LinearMap.det ((tanMap χ y : Tan ι κ →L[ℝ] Tan ι κ) : Tan ι κ →ₗ[ℝ] Tan ι κ)

/-- The Jacobian determinant of a change of charts. -/
theorem det_tanMap (χ : κ → OpenPartialHomeomorph R.X ℂ) (y : κ → R.X) :
    jac ι χ y =
      ∏ j, ‖deriv (fun z => chartAt ℂ (y j) ((χ j).symm z)) (χ j (y j))‖ ^ 2 := by
  have h1 : ((tanMap χ y : Tan ι κ →L[ℝ] Tan ι κ) : Tan ι κ →ₗ[ℝ] Tan ι κ) = LinearMap.prodMap LinearMap.id
      (LinearMap.pi fun j => (LinearMap.mulLeft ℝ
        (deriv (fun z => chartAt ℂ (y j) ((χ j).symm z)) (χ j (y j)))) ∘ₗ LinearMap.proj j) := rfl
  rw [jac, h1, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_pi]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h2 := Algebra.norm_complex_apply (deriv (fun z => chartAt ℂ (y j) ((χ j).symm z)) (χ j (y j)))
  rw [Algebra.norm_apply] at h2
  rw [← Complex.normSq_eq_norm_sq, ← h2]
  rfl

/-- The density in `cycleInt`. -/
abbrev dn (y : κ → R.X) : ℝ := ∏ j, R.h.dens (chartAt ℂ (y j)) (chartAt ℂ (y j) (y j))

theorem dn_chart {χ : κ → OpenPartialHomeomorph R.X ℂ} (hχ : ∀ j, HolChart (χ j)) {z : κ → ℂ}
    (hz : z ∈ tg χ) : ∏ j, R.h.dens (χ j) (z j) =
      dn (pt χ z) * jac ι χ (pt χ z) := by
  rw [det_tanMap, dn, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 := hz j (mem_univ j)
  have h2 := R.h.change (χ j) (chartAt ℂ (pt χ z j)) (hχ j) (holChart_chartAt _) (pt χ z j)
    ⟨(χ j).map_target h1, mem_chart_source ℂ _⟩
  have h3 : χ j (pt χ z j) = z j := (χ j).right_inv h1
  rw [← h2, h3]

theorem dn_pos (y : κ → R.X) : 0 < dn y :=
  Finset.prod_pos fun _ _ => R.h.pos _ (holChart_chartAt _) _ ((chartAt ℂ _).map_source (mem_chart_source ℂ _))

/-- The iterated integrals in `cycleInt` exist. -/
def CI (f : (ι → ℝ) → (κ → R.X) → ℂ) : Prop :=
  (∀ t, Integrable (fun y => f t y / dn y) (areaM κ R)) ∧
    IntegrableOn (fun t => ∫ y, f t y / dn y ∂areaM κ R) (Icc 0 1)

theorem cycleInt_eq (f : (ι → ℝ) → (κ → R.X) → ℂ) :
    cycleInt R f = ∫ t in Icc (0 : ι → ℝ) 1, ∫ y, f t y / dn y ∂areaM κ R := by
  simp only [cycleInt, dn, ofReal_prod]

theorem cycleInt_sum {A : Type*} (s : Finset A) (f : A → (ι → ℝ) → (κ → R.X) → ℂ) (h : ∀ a ∈ s, CI (f a)) :
    cycleInt R (fun t y => ∑ a ∈ s, f a t y) = ∑ a ∈ s, cycleInt R (f a) := by
  simp only [cycleInt_eq]
  rw [← integral_finsetSum _ fun a ha => (h a ha).2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [Finset.sum_div]
  exact integral_finsetSum _ fun a ha => (h a ha).1 t

/-- `cycleInt` of a form with support in a product of charts. -/
theorem cycle_chart {χ : κ → OpenPartialHomeomorph R.X ℂ} (hχ : ∀ j, HolChart (χ j))
    {f : (ι → ℝ) → (κ → R.X) → ℂ} {g : Tan ι κ → ℂ} (hg : Continuous g) {K : Set (κ → ℂ)}
    (hK : IsCompact K) (hKT : K ⊆ tg χ) (h0 : ∀ x, x.2 ∉ K → g x = 0)
    (hfg : ∀ t, ∀ z ∈ tg χ, g (t, z) =
      (jac ι χ (pt χ z) : ℂ) * f t (pt χ z))
    (hf0 : ∀ t, ∀ y ∉ src χ, f t y = 0) :
    CI f ∧ cycleInt R f = ∫ x, g x ∂cubeM ι κ := by
  have hgt : ∀ t, Continuous fun z => g (t, z) := fun t => hg.comp (continuous_const.prodMk continuous_id)
  have h1 := fun t => chart_integral (f := fun y => f t y / dn y) hχ (hgt t).continuousOn
    (((hgt t).integrable_of_hasCompactSupport (compact_of_zero hK fun z hz => h0 (t, z) hz)).integrableOn)
    (fun z hz => by
      rw [hfg t z hz, dn_chart (ι := ι) hχ hz, ofReal_mul]
      have := ofReal_ne_zero.2 (dn_pos (pt χ z)).ne'
      field_simp)
    (fun y hy => by rw [hf0 t y hy, zero_div])
  have h2 : ∀ t, ∫ z in tg χ, g (t, z) = ∫ z, g (t, z) := fun t =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => h0 (t, z) fun h => hz (hKT h)
  have h3 := integrable_cube hg hK h0
  have h4 : (fun t => ∫ y, f t y / dn y ∂areaM κ R) = fun t => ∫ z, g (t, z) :=
    funext fun t => (h1 t).2.trans (h2 t)
  refine ⟨⟨fun t => (h1 t).1, ?_⟩, ?_⟩
  · rw [h4]
    exact h3.integral_prod_left
  · rw [cycleInt_eq, h4, cubeM, integral_prod _ h3]

end Push

/-! ### Alternating forms, changes of charts, and cut-offs -/

section Cut

variable {R : RefSurface} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (ι κ) in
/-- The coordinate vectors form a basis. -/
def tanB : Module.Basis (ι ⊕ (κ × Fin 2)) ℝ (Tan ι κ) :=
  ((Pi.basisFun ℝ ι).prod (Pi.basis fun _ : κ => Complex.basisOneI)).reindex
    (Equiv.sumCongr (Equiv.refl ι) (Equiv.sigmaEquivProd κ (Fin 2)))

theorem tanB_apply (l : ι ⊕ (κ × Fin 2)) : tanB ι κ l = tanBasis l := by
  rw [tanB, Module.Basis.reindex_apply, Module.Basis.prod_apply]
  rcases l with i | ⟨j, d⟩
  · simp [tanBasis]
  · simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr, Function.comp,
      Pi.basis_apply, tanBasis, LinearMap.inr_apply, Equiv.sigmaEquivProd_symm_apply,
      Complex.coe_basisOneI]
    fin_cases d <;> simp

/-- A form of the top degree is multiplied by the determinant. -/
theorem alt_scale {J : Type} [Fintype J] [DecidableEq J] (q : J ≃ ι ⊕ (κ × Fin 2))
    (A : Tan ι κ [⋀^J]→ₗ[ℝ] ℂ) (T : Tan ι κ →ₗ[ℝ] Tan ι κ) :
    A (fun i => T (tanBasis (q i))) = ((LinearMap.det T : ℝ) : ℂ) * A fun i => tanBasis (q i) := by
  set e : Module.Basis J ℝ (Tan ι κ) := (tanB ι κ).reindex q.symm with he
  have he1 : ∀ i, e i = tanBasis (q i) := fun i => by
    rw [he, Module.Basis.reindex_apply, tanB_apply]; rfl
  have key : ∀ f : Tan ι κ [⋀^J]→ₗ[ℝ] ℝ, f (fun i => T (tanBasis (q i))) =
      LinearMap.det T * f fun i => tanBasis (q i) := by
    intro f
    have h1 : (fun i => T (tanBasis (q i))) = T ∘ e := funext fun i => by simp [he1]
    have h2 : (fun i => tanBasis (q i)) = (e : J → Tan ι κ) := funext fun i => (he1 i).symm
    rw [h1, h2]
    conv_lhs => rw [f.eq_smul_basis_det e]
    rw [AlternatingMap.smul_apply, Module.Basis.det_comp, Module.Basis.det_self, smul_eq_mul, mul_one, mul_comm]
  have h3 := key (Complex.reLm.compAlternatingMap A)
  have h4 := key (Complex.imLm.compAlternatingMap A)
  simp only [LinearMap.compAlternatingMap_apply, Complex.reLm_coe, Complex.imLm_coe] at h3 h4
  apply Complex.ext
  · rw [h3, re_ofReal_mul]
  · rw [h4, im_ofReal_mul]

/-- The antisymmetrization of a multilinear map. -/
theorem exists_alt {J : Type} [Fintype J] [DecidableEq J]
    (M : MultilinearMap ℝ (fun _ : J => Tan ι κ) ℂ) :
    ∃ A : Tan ι κ [⋀^J]→ₗ[ℝ] ℂ, ∀ v, A v = ∑ σ, sg σ * M (fun i => v (σ i)) := by
  refine ⟨MultilinearMap.alternatization M, fun v => ?_⟩
  rw [MultilinearMap.alternatization_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MultilinearMap.domDomCongr_apply, sg, Units.smul_def, zsmul_eq_mul]

/-- The change of the charts near a point. -/
theorem hasFDerivAt_change {χ : κ → OpenPartialHomeomorph R.X ℂ} (hχ : ∀ j, HolChart (χ j)) {p : Tan ι κ}
    (hp : p.2 ∈ tg χ) : HasFDerivAt (fun q : Tan ι κ => ((q.1, fun j => chartAt ℂ (pt χ p.2 j)
      ((χ j).symm (q.2 j))) : Tan ι κ)) (tanMap χ (pt χ p.2)) p := by
  have h1 : ∀ j, HasFDerivAt (fun q : Tan ι κ => chartAt ℂ (pt χ p.2 j) ((χ j).symm (q.2 j)))
      ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℂ)).comp
        (tanMap χ (pt χ p.2)))) p := by
    intro j
    have hj := hp j (mem_univ j)
    have h2 := (trans_analyticAt (hχ j) (holChart_chartAt (pt χ p.2 j)) ((χ j).map_target hj)
      (mem_chart_source ℂ _)).differentiableAt.hasDerivAt
    have h3 : χ j (pt χ p.2 j) = p.2 j := (χ j).right_inv hj
    rw [h3] at h2
    have h4 : HasFDerivAt (fun q : Tan ι κ => q.2 j)
        ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℂ))) p :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℂ) j).comp
        (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℂ))).hasFDerivAt
    refine ((h2.hasFDerivAt.restrictScalars ℝ).comp p h4).congr_fderiv ?_
    ext v
    · simp [tanMap]
    · simp [tanMap, h3, mul_comm]
  have h5 := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk (hasFDerivAt_pi.2 h1)
  refine h5.congr_fderiv ?_
  ext v <;> simp [tanMap]

/-- **The chain rule** for a change of the charts. -/
theorem chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {χ : κ → OpenPartialHomeomorph R.X ℂ}
    (hχ : ∀ j, HolChart (χ j)) {U : (ι → ℝ) → (κ → R.X) → E} {p : Tan ι κ} (hp : p.2 ∈ tg χ)
    (hU : DifferentiableAt ℝ (fun q : Tan ι κ => U q.1 (pt (fun j => chartAt ℂ (pt χ p.2 j)) q.2))
      (p.1, fun j => chartAt ℂ (pt χ p.2 j) (pt χ p.2 j))) (v : Tan ι κ) :
    fderiv ℝ (fun q : Tan ι κ => U q.1 (pt χ q.2)) p v =
      fderiv ℝ (fun q : Tan ι κ => U q.1 (pt (fun j => chartAt ℂ (pt χ p.2 j)) q.2))
        (p.1, fun j => chartAt ℂ (pt χ p.2 j) (pt χ p.2 j)) (tanMap χ (pt χ p.2) v) := by
  have h1 := HasFDerivAt.comp (g := fun q : Tan ι κ => U q.1 (pt (fun j => chartAt ℂ (pt χ p.2 j)) q.2)) p
    hU.hasFDerivAt (hasFDerivAt_change hχ hp)
  have h2 : (fun q : Tan ι κ => U q.1 (pt χ q.2)) =ᶠ[𝓝 p]
      ((fun q : Tan ι κ => U q.1 (pt (fun j => chartAt ℂ (pt χ p.2 j)) q.2)) ∘
        fun q : Tan ι κ => ((q.1, fun j => chartAt ℂ (pt χ p.2 j) ((χ j).symm (q.2 j))) : Tan ι κ)) := by
    have h3 : ∀ᶠ q in 𝓝 p, ∀ j, (chartAt ℂ (pt χ p.2 j)).symm (chartAt ℂ (pt χ p.2 j) ((χ j).symm (q.2 j))) =
        (χ j).symm (q.2 j) := by
      refine Filter.eventually_all.2 fun j => ?_
      have hj := hp j (mem_univ j)
      have h4 := ev_trans (c := χ j) (c' := chartAt ℂ (pt χ p.2 j)) ((χ j).map_target hj)
        (mem_chart_source ℂ (pt χ p.2 j))
      have h5 : χ j ((χ j).symm (p.2 j)) = p.2 j := (χ j).right_inv hj
      rw [h5] at h4
      have h6 : Continuous fun q : Tan ι κ => q.2 j := (continuous_apply j).comp continuous_snd
      exact (h6.continuousAt.eventually h4).mono fun q hq => hq.2
    filter_upwards [h3] with q hq
    simp only [Function.comp]
    congr 1
    funext j
    exact (hq j).symm
  rw [h2.fderiv_eq]
  exact congrArg (fun L : Tan ι κ →L[ℝ] E => L v) h1.fderiv

/-- In the charts `chartAt` the map `tanMap` is the identity. -/
theorem tanMap_self (y : κ → R.X) (v : Tan ι κ) : tanMap (fun j => chartAt ℂ (y j)) y v = v := by
  have h1 : ∀ j, deriv (fun z => chartAt ℂ (y j) ((chartAt ℂ (y j)).symm z)) (chartAt ℂ (y j) (y j)) = 1 := by
    intro j
    have h2 : (fun z => chartAt ℂ (y j) ((chartAt ℂ (y j)).symm z)) =ᶠ[𝓝 (chartAt ℂ (y j) (y j))] id := by
      filter_upwards [(chartAt ℂ (y j)).open_target.mem_nhds ((chartAt ℂ (y j)).map_source
        (mem_chart_source ℂ (y j)))] with z hz
      exact (chartAt ℂ (y j)).right_inv hz
    rw [h2.deriv_eq, deriv_id]
  refine Prod.ext rfl (funext fun j => ?_)
  change deriv (fun z => chartAt ℂ (y j) ((chartAt ℂ (y j)).symm z)) (chartAt ℂ (y j) (y j)) * v.2 j = v.2 j
  rw [h1, one_mul]

/-- A finite partition of unity by functions with supports in charts. -/
theorem exists_pou (R : RefSurface) : ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
    (c : A → OpenPartialHomeomorph R.X ℂ) (φ : A → R.X → ℝ), (∀ a, HolChart (c a)) ∧ (∀ a, SmoothFun (φ a)) ∧
      (∀ a, tsupport (φ a) ⊆ (c a).source) ∧ ∀ x, ∑ a, φ a x = 1 := by
  classical
  choose ψ hψ hψs hψ0 hψ1 using fun p : R.X =>
    TwoForm.exists_bump p (chartAt ℂ p).open_source (mem_chart_source ℂ p)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun p => {x | 0 < ψ p x}) fun p =>
    (isOpen_lt continuous_const (hψ p).continuous).mem_nhds (by simp [hψ1 p])
  set S : R.X → ℝ := fun x => ∑ p ∈ t, ψ p x with hS
  have hSs : SmoothFun S := TwoForm.smooth_sum fun p _ => hψ p
  have hSpos : ∀ x, 0 < S x := by
    intro x
    have hx : x ∈ ⋃ p ∈ t, {x | 0 < ψ p x} := by rw [ht]; trivial
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hx
    obtain ⟨p, hp, hpx⟩ := hx
    exact Finset.sum_pos' (fun q _ => hψ0 q x) ⟨p, hp, hpx⟩
  have h1 : SmoothFun fun x => 1 / S x :=
    TwoForm.smooth_div (f := fun _ => 1) (fun c _ => contDiffOn_const) hSs fun x => (hSpos x).ne'
  refine ⟨{p // p ∈ t}, inferInstance, inferInstance, fun p => chartAt ℂ (p : R.X),
    fun p x => 1 / S x * ψ p x, fun p => holChart_chartAt _, fun p => TwoForm.smooth_mul h1 (hψ p),
    fun p => TwoForm.tsupport_mul_right'.trans (hψs p), fun x => ?_⟩
  rw [← Finset.mul_sum, Finset.sum_coe_sort t fun p => ψ p x, one_div, inv_mul_cancel₀ (hSpos x).ne']

/-- A cut-off in one chart, extended by zero. -/
theorem exists_cut {c : OpenPartialHomeomorph R.X ℂ} (hc : HolChart c) {φ : R.X → ℝ} (hφ : SmoothFun φ)
    (hs : tsupport φ ⊆ c.source) : ∃ (ρ : ℂ → ℝ) (K : Set ℂ), ContDiff ℝ ∞ ρ ∧ IsCompact K ∧ K ⊆ c.target ∧
      (∀ w ∉ K, ρ w = 0) ∧ ∀ w ∈ c.target, ρ w = φ (c.symm w) := by
  classical
  set K := c '' tsupport φ with hK
  have hKc : IsCompact K := (isClosed_tsupport φ).isCompact.image_of_continuousOn (c.continuousOn.mono hs)
  have hKt : K ⊆ c.target := by
    rintro _ ⟨x, hx, rfl⟩; exact c.map_source (hs hx)
  set ρ : ℂ → ℝ := fun w => if w ∈ c.target then φ (c.symm w) else 0 with hρ
  have h1 : ∀ w ∈ c.target, ρ w = φ (c.symm w) := fun w hw => if_pos hw
  have h0 : ∀ w ∉ K, ρ w = 0 := by
    intro w hw
    by_cases hwt : w ∈ c.target
    · rw [h1 w hwt]
      refine image_eq_zero_of_notMem_tsupport fun h => hw ⟨_, h, c.right_inv hwt⟩
    · exact if_neg hwt
  refine ⟨ρ, K, ?_, hKc, hKt, h0, h1⟩
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hwt : w ∈ c.target
  · refine (hφ.contDiffAt hc hwt).congr_of_eventuallyEq ?_
    filter_upwards [c.open_target.mem_nhds hwt] with z hz using h1 z hz
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun h => hwt (hKt h)] with z hz using h0 z hz

/-- A cut-off in a product of charts. -/
theorem exists_cut_pi {χ : κ → OpenPartialHomeomorph R.X ℂ} (hχ : ∀ j, HolChart (χ j)) {φ : κ → R.X → ℝ}
    (hφ : ∀ j, SmoothFun (φ j)) (hs : ∀ j, tsupport (φ j) ⊆ (χ j).source) :
    ∃ (ρ : (κ → ℂ) → ℝ) (K : Set (κ → ℂ)), ContDiff ℝ ∞ ρ ∧ IsCompact K ∧ K ⊆ tg χ ∧
      (∀ z ∉ K, ρ z = 0) ∧ ∀ z ∈ tg χ, ρ z = ∏ j, φ j (pt χ z j) := by
  choose ρ K h1 h2 h3 h4 h5 using fun j => exists_cut (hχ j) (hφ j) (hs j)
  refine ⟨fun z => ∏ j, ρ j (z j), univ.pi K, ?_, isCompact_univ_pi h2, pi_mono fun j _ => h3 j, ?_, ?_⟩
  · exact contDiff_prod fun j _ => (h1 j).comp (contDiff_pi.1 contDiff_id j)
  · intro z hz
    simp only [mem_pi, mem_univ, true_implies, not_forall] at hz
    obtain ⟨j, hj⟩ := hz
    exact Finset.prod_eq_zero (Finset.mem_univ j) (h4 j _ hj)
  · intro z hz
    exact Finset.prod_congr rfl fun j _ => h5 j _ (hz j (mem_univ j))

/-- Products with a cut-off extend smoothly by zero. -/
theorem glue {ρ : (κ → ℂ) → ℝ} {n : WithTop ℕ∞} (hρ : ContDiff ℝ n ρ) {K T : Set (κ → ℂ)} (hK : IsCompact K)
    (hKT : K ⊆ T) (hT : IsOpen T) (h0 : ∀ z ∉ K, ρ z = 0) {h : ℝ × Tan ι κ → ℂ}
    (hh : ContDiffOn ℝ n h (univ ×ˢ (univ ×ˢ T))) : ContDiff ℝ n fun x => (ρ x.2.2 : ℂ) * h x := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hρ' : ContDiff ℝ n fun x : ℝ × Tan ι κ => (ρ x.2.2 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hρ.comp (contDiff_snd.comp contDiff_snd))
  have hc : Continuous fun x : ℝ × Tan ι κ => x.2.2 := continuous_snd.comp continuous_snd
  by_cases hx : x.2.2 ∈ T
  · refine hρ'.contDiffAt.mul (hh.contDiffAt ?_)
    exact (isOpen_univ.prod (isOpen_univ.prod hT)).mem_nhds ⟨mem_univ _, mem_univ _, hx⟩
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(hK.isClosed.isOpen_compl.preimage hc).mem_nhds fun h => hx (hKT h)] with z hz
    rw [h0 _ hz, ofReal_zero, zero_mul]

end Cut

/-! ### Stokes' theorem on the product of a torus and copies of the surface -/

section Stokes

variable {R : RefSurface} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {J Q : Type} [Fintype J] [DecidableEq J] [Fintype Q]

/-- The value of a form in the charts `χ` on fixed vectors. -/
abbrev pb (χ : κ → OpenPartialHomeomorph R.X ℂ) (w : ℝ → (ι → ℝ) → (κ → R.X) → (J → Tan ι κ) → ℂ)
    (v : J → Tan ι κ) (x : ℝ × Tan ι κ) : ℂ :=
  w x.1 x.2.1 (pt χ x.2.2) fun i => tanMap χ (pt χ x.2.2) (v i)

/-- The parameters in the charts `χ`. -/
abbrev dom (χ : κ → OpenPartialHomeomorph R.X ℂ) : Set (ℝ × Tan ι κ) := univ ×ˢ (univ ×ˢ tg χ)

theorem dom_open (χ : κ → OpenPartialHomeomorph R.X ℂ) : IsOpen (dom (ι := ι) χ) :=
  isOpen_univ.prod (isOpen_univ.prod (tg_open χ))

/-- The derivative of a function of the points in the charts `chartAt`. -/
def dpt (ψ : (κ → R.X) → ℝ) (y : κ → R.X) : (κ → ℂ) →L[ℝ] ℝ :=
  fderiv ℝ (fun z => ψ (pt (fun j => chartAt ℂ (y j)) z)) fun j => chartAt ℂ (y j) (y j)

/-- Smooth functions of the points. -/
def Smo (ψ : (κ → R.X) → ℝ) : Prop :=
  ∀ y : κ → R.X, DifferentiableAt ℝ (fun z => ψ (pt (fun j => chartAt ℂ (y j)) z)) fun j => chartAt ℂ (y j) (y j)

theorem smo_prod {φ : κ → R.X → ℝ} (hφ : ∀ j, SmoothFun (φ j)) : Smo fun y => ∏ j, φ j (y j) := by
  intro y
  have h1 : ∀ j, ContDiffAt ℝ ∞ (fun z : κ → ℂ => φ j ((chartAt ℂ (y j)).symm (z j)))
      fun j => chartAt ℂ (y j) (y j) := fun j =>
    ((hφ j).contDiffAt (holChart_chartAt (y j)) ((chartAt ℂ (y j)).map_source
      (mem_chart_source ℂ (y j)))).comp (g := fun w : ℂ => φ j ((chartAt ℂ (y j)).symm w))
      (fun j => chartAt ℂ (y j) (y j)) (contDiff_pi.1 contDiff_id j).contDiffAt
  exact (contDiffAt_prod fun j _ => h1 j).differentiableAt (by simp)

theorem fderiv_snd {f : (κ → ℂ) → ℝ} {p : Tan ι κ} (hf : DifferentiableAt ℝ f p.2) (v : Tan ι κ) :
    fderiv ℝ (fun q : Tan ι κ => f q.2) p v = fderiv ℝ f p.2 v.2 := by
  have h1 : HasFDerivAt (fun q : Tan ι κ => q.2) (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℂ)) p :=
    (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℂ)).hasFDerivAt
  exact congrArg (fun L : Tan ι κ →L[ℝ] ℝ => L v) (hf.hasFDerivAt.comp p h1).fderiv

theorem dpt_chain {χ : κ → OpenPartialHomeomorph R.X ℂ} (hχ : ∀ j, HolChart (χ j)) {ψ : (κ → R.X) → ℝ}
    (hψ : Smo ψ) {z : κ → ℂ} (hz : z ∈ tg χ) {ρ : (κ → ℂ) → ℝ} (hρ : ∀ z ∈ tg χ, ρ z = ψ (pt χ z))
    (v : Tan ι κ) : fderiv ℝ ρ z v.2 = dpt ψ (pt χ z) (tanMap χ (pt χ z) v).2 := by
  have h1 := chain (U := fun _ y => ψ y) hχ (p := ((0 : ι → ℝ), z)) hz
    (DifferentiableAt.comp (g := fun z' => ψ (pt (fun j => chartAt ℂ (pt χ z j)) z')) _ (hψ (pt χ z))
      differentiableAt_snd) v
  have h2 : ρ =ᶠ[𝓝 z] fun z => ψ (pt χ z) := by
    filter_upwards [(tg_open χ).mem_nhds hz] with w hw using hρ w hw
  have hd : DifferentiableAt ℝ (fun z => ψ (pt χ z)) z := by
    have h3 := HasFDerivAt.comp (g := fun q : Tan (Fin 0) κ => ψ (pt (fun j => chartAt ℂ (pt χ z j)) q.2))
      (((0 : Fin 0 → ℝ), z) : Tan (Fin 0) κ)
      (DifferentiableAt.comp (g := fun z' => ψ (pt (fun j => chartAt ℂ (pt χ z j)) z')) _ (hψ (pt χ z))
        differentiableAt_snd).hasFDerivAt (hasFDerivAt_change hχ (p := ((0 : Fin 0 → ℝ), z)) hz)
    have h4 : DifferentiableAt ℝ (fun w : κ → ℂ => ((0 : Fin 0 → ℝ), w)) z :=
      (differentiableAt_const _).prodMk differentiableAt_id
    have h5 := h3.differentiableAt.comp z h4
    refine h5.congr_of_eventuallyEq ?_
    have h6 : ∀ᶠ w in 𝓝 z, ∀ j, (chartAt ℂ (pt χ z j)).symm (chartAt ℂ (pt χ z j) ((χ j).symm (w j))) =
        (χ j).symm (w j) := by
      refine Filter.eventually_all.2 fun j => ?_
      have hj := hz j (mem_univ j)
      have h4 := ev_trans (c := χ j) (c' := chartAt ℂ (pt χ z j)) ((χ j).map_target hj)
        (mem_chart_source ℂ (pt χ z j))
      have h5 : χ j ((χ j).symm (z j)) = z j := (χ j).right_inv hj
      rw [h5] at h4
      exact ((continuous_apply j).continuousAt.eventually h4).mono fun q hq => hq.2
    filter_upwards [h6] with w hw
    simp only [Function.comp]
    congr 1
    funext j
    exact (hw j).symm
  have e1 : fderiv ℝ (fun q : Tan ι κ => ψ (pt χ q.2)) ((0 : ι → ℝ), z) v = fderiv ℝ ρ z v.2 := by
    rw [h2.fderiv_eq]
    exact fderiv_snd (p := (((0 : ι → ℝ), z) : Tan ι κ)) hd v
  have e2 : fderiv ℝ (fun q : Tan ι κ => ψ (pt (fun j => chartAt ℂ (pt χ z j)) q.2))
      ((0 : ι → ℝ), fun j => chartAt ℂ (pt χ z j) (pt χ z j)) (tanMap χ (pt χ z) v) =
      dpt ψ (pt χ z) (tanMap χ (pt χ z) v).2 :=
    fderiv_snd (p := (((0 : ι → ℝ), fun j => chartAt ℂ (pt χ z j) (pt χ z j)) : Tan ι κ)) (hψ (pt χ z)) _
  rw [← e1, ← e2]
  exact h1

/-- The product rule for a cut-off. -/
theorem fderiv_cut {ρ : (κ → ℂ) → ℝ} {h : ℝ × Tan ι κ → ℂ} {x : ℝ × Tan ι κ} (hρ : DifferentiableAt ℝ ρ x.2.2)
    (hh : DifferentiableAt ℝ h x) (v : ℝ × Tan ι κ) :
    fderiv ℝ (fun x => (ρ x.2.2 : ℂ) * h x) x v =
      (ρ x.2.2 : ℂ) * fderiv ℝ h x v + (fderiv ℝ ρ x.2.2 v.2.2 : ℂ) * h x := by
  have h1 : HasFDerivAt (fun x : ℝ × Tan ι κ => x.2.2) ((ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℂ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Tan ι κ))) x :=
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℂ)).comp (ContinuousLinearMap.snd ℝ ℝ (Tan ι κ))).hasFDerivAt
  have h2 := (Complex.ofRealCLM.hasFDerivAt (x := ρ x.2.2)).comp x (hρ.hasFDerivAt.comp x h1)
  have h3 := (h2.mul hh.hasFDerivAt).fderiv
  refine (congrArg (fun L : ℝ × Tan ι κ →L[ℝ] ℂ => L v) h3).trans ?_
  simp [mul_comm]

/-- The derivatives of slices. -/
theorem fderiv_slice {h : ℝ × Tan ι κ → ℂ} {s : ℝ} {x : Tan ι κ} (hh : DifferentiableAt ℝ h (s, x))
    (v : Tan ι κ) : fderiv ℝ (fun x => h (s, x)) x v = fderiv ℝ h (s, x) (0, v) := by
  have h1 : HasFDerivAt (fun x => (s, x)) (ContinuousLinearMap.inr ℝ ℝ (Tan ι κ)) x :=
    hasFDerivAt_prodMk_right s x
  exact congrArg (fun L : Tan ι κ →L[ℝ] ℂ => L v) (hh.hasFDerivAt.comp x h1).fderiv

variable (q : J ≃ ι ⊕ (κ × Fin 2)) (j : Q → J) (Ω : ℝ → (ι → ℝ) → (κ → R.X) → (J → Tan ι κ) → ℂ)
  (η : Q → ℝ → (ι → ℝ) → (κ → R.X) → (J → Tan ι κ) → ℂ)

/-- The form `dψ ∧ η`, on the coordinate vectors. -/
def wed (ψ : (κ → R.X) → ℝ) (s : ℝ) (t : ι → ℝ) (y : κ → R.X) : ℂ :=
  ∑ k, ∑ σ : Equiv.Perm J, sg σ * ((dpt ψ y (tanBasis (ι := ι) (q (σ (j k)))).2 : ℂ) *
    η k s t y fun i => tanBasis (q (σ i)))

/-- **Stokes' theorem along a path**, one summand of the partition of unity. -/
theorem stokes_cut (hΩ : ∀ s t y, ∃ A : Tan ι κ [⋀^J]→ₗ[ℝ] ℂ, ∀ v, A v = Ω s t y v)
    (hη : ∀ k s t y (l : Tan ι κ →ₗ[ℝ] ℝ), ∃ M : MultilinearMap ℝ (fun _ : J => Tan ι κ) ℂ,
      ∀ v, M v = (l (v (j k)) : ℂ) * η k s t y v)
    (hper : ∀ k s i t y v, η k s (t + Pi.single i 1) y v = η k s t y v)
    {χ : κ → OpenPartialHomeomorph R.X ℂ} (hχ : ∀ j, HolChart (χ j))
    (hΩs : ∀ v, ContDiffOn ℝ 1 (pb χ Ω v) (dom χ))
    (hηs : ∀ k v, ContDiffOn ℝ 1 (pb χ (η k) v) (dom χ))
    (hd : ∀ v, ∀ x ∈ dom χ, fderiv ℝ (pb χ Ω v) x (1, 0) =
      ∑ k, ∑ σ : Equiv.Perm J, sg σ * fderiv ℝ (pb χ (η k) fun i => v (σ i)) x (0, v (σ (j k))))
    {φ : κ → R.X → ℝ} (hφ : ∀ j, SmoothFun (φ j)) (hs : ∀ j, tsupport (φ j) ⊆ (χ j).source) (s : ℝ) :
    CI (fun t y => ((∏ j, φ j (y j) : ℝ) : ℂ) * Ω s t y fun i => tanBasis (q i)) ∧
    CI (wed q j η (fun y => ∏ j, φ j (y j)) s) ∧
    HasDerivAt (fun s => cycleInt R fun t y => ((∏ j, φ j (y j) : ℝ) : ℂ) * Ω s t y fun i => tanBasis (q i))
      (-cycleInt R (wed q j η (fun y => ∏ j, φ j (y j)) s)) s := by
  obtain ⟨ρ, K, hρ, hK, hKT, h0, hρψ⟩ := exists_cut_pi hχ hφ hs
  set ψ : (κ → R.X) → ℝ := fun y => ∏ j, φ j (y j) with hψ
  set b : J → Tan ι κ := fun i => tanBasis (q i) with hb
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
  have hρd := hρ1.differentiable one_ne_zero
  have hTo := tg_open χ
  have hψ0 : ∀ y ∉ src χ, ∃ j, φ j =ᶠ[𝓝 (y j)] 0 := by
    intro y hy
    simp only [mem_pi, mem_univ, true_implies, not_forall] at hy
    obtain ⟨j, hj⟩ := hy
    refine ⟨j, ?_⟩
    filter_upwards [(isClosed_tsupport (φ j)).isOpen_compl.mem_nhds fun h => hj (hs j h)] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  -- the first integral
  set g : ℝ × Tan ι κ → ℂ := fun x => (ρ x.2.2 : ℂ) * pb χ Ω b x with hg
  have hgs : ContDiff ℝ 1 g := glue hρ1 hK hKT hTo h0 (hΩs b)
  have hg0 : ∀ s x, x.2 ∉ K → g (s, x) = 0 := fun s x hx => by
    simp only [hg]; rw [h0 _ hx, ofReal_zero, zero_mul]
  have e1 : ∀ s, CI (fun t y => ((ψ y : ℝ) : ℂ) * Ω s t y b) ∧
      cycleInt R (fun t y => ((ψ y : ℝ) : ℂ) * Ω s t y b) = ∫ x, g (s, x) ∂cubeM ι κ := by
    intro s
    refine cycle_chart (g := fun x => g (s, x)) hχ (hgs.continuous.comp (continuous_const.prodMk continuous_id))
      hK hKT (hg0 s) (fun t z hz => ?_) fun t y hy => ?_
    · obtain ⟨A, hA⟩ := hΩ s t (pt χ z)
      have h1 := alt_scale q A (tanMap χ (pt χ z) : Tan ι κ →L[ℝ] Tan ι κ)
      rw [hA, hA] at h1
      simp only [hg, pb]
      rw [hρψ z hz, mul_left_comm]
      congr 1
    · obtain ⟨j, hj⟩ := hψ0 y hy
      have : ψ y = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hj.self_of_nhds
      rw [this, ofReal_zero, zero_mul]
  -- the second integral
  set G : Q → Equiv.Perm J → ℝ × Tan ι κ → ℂ := fun k σ x => (ρ x.2.2 : ℂ) * pb χ (η k) (fun i => b (σ i)) x
    with hG
  have hGs : ∀ k σ, ContDiff ℝ 1 (G k σ) := fun k σ => glue hρ1 hK hKT hTo h0 (hηs k _)
  have hG0 : ∀ k σ s x, x.2 ∉ K → G k σ (s, x) = 0 := fun k σ s x hx => by
    simp only [hG]; rw [h0 _ hx, ofReal_zero, zero_mul]
  set g₂ : ℝ × Tan ι κ → ℂ := fun x => ∑ k, ∑ σ : Equiv.Perm J, sg σ *
    ((fderiv ℝ ρ x.2.2 (b (σ (j k))).2 : ℂ) * pb χ (η k) (fun i => b (σ i)) x) with hg₂
  have hdρ0 : ∀ z ∉ K, fderiv ℝ ρ z = 0 := fun z hz => fderiv_zero_off hK.isClosed h0 hz
  have hg₂c : Continuous g₂ := by
    refine continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
    have h1 : ContDiff ℝ 0 fun z => fderiv ℝ ρ z (b (σ (j k))).2 :=
      contDiff_zero.2 ((hρ1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    exact (glue h1 hK hKT hTo (fun z hz => by rw [hdρ0 z hz]; rfl)
      ((hηs k _).of_le zero_le_one)).continuous
  have hg₂0 : ∀ s x, x.2 ∉ K → g₂ (s, x) = 0 := fun s x hx => by
    simp only [hg₂]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun σ _ => ?_
    rw [hdρ0 _ hx]; simp
  have e2 : CI (wed q j η ψ s) ∧ cycleInt R (wed q j η ψ s) = ∫ x, g₂ (s, x) ∂cubeM ι κ := by
    refine cycle_chart (g := fun x => g₂ (s, x)) hχ (hg₂c.comp (continuous_const.prodMk continuous_id))
      hK hKT (hg₂0 s) (fun t z hz => ?_) fun t y hy => ?_
    · simp only [hg₂, wed, Finset.mul_sum (s := (Finset.univ : Finset Q))]
      refine Finset.sum_congr rfl fun k _ => ?_
      obtain ⟨M, hM⟩ := hη k s t (pt χ z)
        ((dpt ψ (pt χ z) : (κ → ℂ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.snd ℝ (ι → ℝ) (κ → ℂ))
      obtain ⟨A, hA⟩ := exists_alt M
      have h1 := alt_scale q A (tanMap χ (pt χ z) : Tan ι κ →L[ℝ] Tan ι κ)
      rw [hA, hA] at h1
      refine Eq.trans ?_ (h1.trans ?_)
      · refine Finset.sum_congr rfl fun σ _ => ?_
        rw [hM, dpt_chain hχ (smo_prod hφ) hz hρψ]
        rfl
      · congr 1
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [hM]
        rfl
    · obtain ⟨j', hj'⟩ := hψ0 y hy
      have h1 : dpt ψ y = 0 := by
        have h2 : (fun z => ψ (pt (fun j => chartAt ℂ (y j)) z)) =ᶠ[𝓝 fun j => chartAt ℂ (y j) (y j)]
            fun _ => 0 := by
          have h3 : ContinuousAt (fun z : κ → ℂ => (chartAt ℂ (y j')).symm (z j'))
              (fun j => chartAt ℂ (y j) (y j)) := by
            refine ContinuousAt.comp (g := (chartAt ℂ (y j')).symm) (f := fun z : κ → ℂ => z j') ?_
              (continuous_apply j').continuousAt
            exact (chartAt ℂ (y j')).continuousAt_symm ((chartAt ℂ (y j')).map_source (mem_chart_source ℂ _))
          have h4 : (chartAt ℂ (y j')).symm (chartAt ℂ (y j') (y j')) = y j' :=
            (chartAt ℂ (y j')).left_inv (mem_chart_source ℂ _)
          rw [ContinuousAt, h4] at h3
          filter_upwards [h3.eventually hj'] with z hz
          exact Finset.prod_eq_zero (Finset.mem_univ j') hz
        rw [dpt, h2.fderiv_eq]; simp
      simp only [wed]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun σ _ => ?_
      rw [h1]; simp
  refine ⟨(e1 s).1, e2.1, ?_⟩
  have e3 : (fun s => cycleInt R fun t y => ((ψ y : ℝ) : ℂ) * Ω s t y b) = fun s => ∫ x, g (s, x) ∂cubeM ι κ :=
    funext fun s => (e1 s).2
  rw [e3, e2.2]
  have e4 := int_ds hgs hK hg0 s
  refine e4.congr_deriv ?_
  have e5 : ∀ x : Tan ι κ, fderiv ℝ g (s, x) (1, 0) =
      ∑ k, ∑ σ : Equiv.Perm J, sg σ * fderiv ℝ (fun x => G k σ (s, x)) x (b (σ (j k))) - g₂ (s, x) := by
    intro x
    by_cases hx : x.2 ∈ tg χ
    · have hxd : (s, x) ∈ dom χ := ⟨mem_univ _, mem_univ _, hx⟩
      have k1 : ∀ v, DifferentiableAt ℝ (pb χ Ω v) (s, x) := fun v =>
        ((hΩs v).contDiffAt ((dom_open χ).mem_nhds hxd)).differentiableAt one_ne_zero
      have k2 : ∀ k v, DifferentiableAt ℝ (pb χ (η k) v) (s, x) := fun k v =>
        ((hηs k v).contDiffAt ((dom_open χ).mem_nhds hxd)).differentiableAt one_ne_zero
      simp only [hg, hG]
      rw [fderiv_cut (hρd _) (k1 b), hd b _ hxd]
      simp only [hg₂, ← Finset.sum_sub_distrib, Finset.mul_sum]
      simp only [Prod.snd_zero, map_zero, ofReal_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => ?_
      rw [fderiv_slice (h := fun x => (ρ x.2.2 : ℂ) * pb χ (η k) (fun i => b (σ i)) x)
        ((hGs k σ).differentiable one_ne_zero (s, x)), fderiv_cut (hρd _) (k2 k _)]
      ring
    · have hxK : x.2 ∉ K := fun h => hx (hKT h)
      have hC : IsClosed {x : ℝ × Tan ι κ | x.2.2 ∈ K} :=
        hK.isClosed.preimage (continuous_snd.comp continuous_snd)
      have hC' : IsClosed {x : Tan ι κ | x.2 ∈ K} := hK.isClosed.preimage continuous_snd
      rw [hg₂0 s x hxK, fderiv_zero_off hC (fun y hy => hg0 y.1 y.2 hy) (x := (s, x)) hxK, sub_zero]
      symm
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun σ _ => ?_
      rw [fderiv_zero_off hC' (fun y hy => hG0 k σ s y hy) hxK]
      simp
  have hslice : ∀ k σ, ContDiff ℝ 1 fun x => G k σ (s, x) := fun k σ =>
    (hGs k σ).comp (contDiff_const.prodMk contDiff_id)
  have e6 : ∀ k σ, ∫ x, fderiv ℝ (fun x => G k σ (s, x)) x (b (σ (j k))) ∂cubeM ι κ = 0 := fun k σ =>
    int_dir (hslice k σ) hK (hG0 k σ s) (fun i t z => by simp only [hG, pb]; rw [hper]) _
  have i1 : ∀ k σ, Integrable (fun x => sg σ * fderiv ℝ (fun x => G k σ (s, x)) x (b (σ (j k)))) (cubeM ι κ) := by
    intro k σ
    refine Integrable.const_mul (integrable_cube (((hslice k σ).continuous_fderiv one_ne_zero).clm_apply
      continuous_const) hK fun x hx => ?_) _
    rw [fderiv_zero_off (hK.isClosed.preimage continuous_snd) (fun y hy => hG0 k σ s y hy) hx]; rfl
  have i2 : Integrable (fun x => g₂ (s, x)) (cubeM ι κ) :=
    integrable_cube (hg₂c.comp (continuous_const.prodMk continuous_id)) hK (hg₂0 s)
  simp only [e5]
  rw [integral_sub (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun σ _ => i1 k σ) i2,
    integral_finsetSum _ fun k _ => integrable_finsetSum _ fun σ _ => i1 k σ]
  rw [Finset.sum_eq_zero, zero_sub]
  intro k _
  rw [integral_finsetSum _ fun σ _ => i1 k σ]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [integral_const_mul, e6, mul_zero]

/-- **Stokes' theorem along a path**: if the derivative of the form `Ω s` in `s` is locally the exterior
derivative of a global form, its integral does not depend on `s`. -/
theorem stokes_path (hΩ : ∀ s t y, ∃ A : Tan ι κ [⋀^J]→ₗ[ℝ] ℂ, ∀ v, A v = Ω s t y v)
    (hη : ∀ k s t y (l : Tan ι κ →ₗ[ℝ] ℝ), ∃ M : MultilinearMap ℝ (fun _ : J => Tan ι κ) ℂ,
      ∀ v, M v = (l (v (j k)) : ℂ) * η k s t y v)
    (hper : ∀ k s i t y v, η k s (t + Pi.single i 1) y v = η k s t y v)
    (hΩs : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ v,
      ContDiffOn ℝ 1 (pb χ Ω v) (dom χ))
    (hηs : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ k v,
      ContDiffOn ℝ 1 (pb χ (η k) v) (dom χ))
    (hd : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ v, ∀ x ∈ dom χ,
      fderiv ℝ (pb χ Ω v) x (1, 0) =
      ∑ k, ∑ σ : Equiv.Perm J, sg σ * fderiv ℝ (pb χ (η k) fun i => v (σ i)) x (0, v (σ (j k)))) (s s' : ℝ) :
    cycleInt R (fun t y => Ω s t y fun i => tanBasis (q i)) =
      cycleInt R (fun t y => Ω s' t y fun i => tanBasis (q i)) := by
  classical
  obtain ⟨A, _, _, c, φ, hc, hφ, hs, h1⟩ := exists_pou R
  have hmain := fun (α : κ → A) => stokes_cut q j Ω η hΩ hη hper (χ := fun j => c (α j)) (fun j => hc _)
    (hΩs _ fun j => hc _) (hηs _ fun j => hc _) (hd _ fun j => hc _) (φ := fun j => φ (α j)) (fun j => hφ _)
    (fun j => hs _)
  have hone : ∀ y : κ → R.X, ∑ α : κ → A, ∏ j, φ (α j) (y j) = 1 := by
    intro y
    have h2 := Finset.prod_univ_sum (fun _ : κ => (Finset.univ : Finset A)) fun j a => φ a (y j)
    rw [Fintype.piFinset_univ] at h2
    rw [← h2]
    exact Finset.prod_eq_one fun j _ => h1 _
  have hsplit : ∀ s, cycleInt R (fun t y => Ω s t y fun i => tanBasis (q i)) =
      ∑ α : κ → A, cycleInt R fun t y => ((∏ j, φ (α j) (y j) : ℝ) : ℂ) * Ω s t y fun i => tanBasis (q i) := by
    intro s
    rw [← cycleInt_sum _ _ fun α _ => (hmain α s).1]
    congr 1
    funext t y
    rw [← Finset.sum_mul, ← ofReal_sum, hone, ofReal_one, one_mul]
  have hzero : ∀ s, ∑ α : κ → A, -cycleInt R (wed q j η (fun y => ∏ j, φ (α j) (y j)) s) = 0 := by
    intro s
    rw [Finset.sum_neg_distrib, ← cycleInt_sum _ _ fun α _ => (hmain α s).2.1, neg_eq_zero]
    have h2 : (fun (t : ι → ℝ) (y : κ → R.X) => ∑ α : κ → A, wed q j η (fun y => ∏ j, φ (α j) (y j)) s t y) =
        fun _ _ => 0 := by
      funext t y
      have h3 : ∑ α : κ → A, dpt (fun y : κ → R.X => ∏ j, φ (α j) (y j)) y = 0 := by
        simp only [dpt]
        rw [← fderiv_fun_sum fun α _ => smo_prod (fun j => hφ (α j)) y]
        have h4 : (fun z : κ → ℂ => ∑ α : κ → A, ∏ j, φ (α j) (pt (fun j => chartAt ℂ (y j)) z j)) = fun _ => 1 :=
          funext fun z => hone _
        rw [h4]; simp
      simp only [wed]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← ofReal_sum]
      have h5 := congrArg (fun L : (κ → ℂ) →L[ℝ] ℝ => L (tanBasis (ι := ι) (q (σ (j k)))).2) h3
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.zero_apply] at h5
      rw [h5, ofReal_zero, zero_mul, mul_zero]
    rw [h2]
    simp [cycleInt]
  have hder : ∀ s, HasDerivAt (fun s => cycleInt R (fun t y => Ω s t y fun i => tanBasis (q i))) 0 s := by
    intro s
    have h2 := HasDerivAt.fun_sum fun α (_ : α ∈ (Finset.univ : Finset (κ → A))) => (hmain α s).2.2
    rw [hzero s] at h2
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall hsplit)
  exact is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt) (fun s => (hder s).deriv) s s'

end Stokes

/-! ### The Chern character form along a path of curvatures -/

section Datum

variable {B : Type*} [NormedRing B] [NormedSpace ℝ B]

theorem ofFn_update_smul (hB : Bil B) {m : ℕ} (X : Fin m → B) (k : Fin m) (c : ℝ) (x : B) :
    (List.ofFn (Function.update X k (c • x))).prod = c • (List.ofFn (Function.update X k x)).prod := by
  have hl : ∀ (c : ℝ) (x y : B), c • x * y = c • (x * y) := fun c x y => hB.smul_left c x y
  have hr : ∀ (c : ℝ) (x y : B), x * c • y = c • (x * y) := fun c x y => hB.smul_right c x y
  induction m with
  | zero => exact k.elim0
  | succ m ih =>
    rw [ofFn_prod_succ, ofFn_prod_succ]
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [Function.update_self, Function.update_self, hl]
      congr 4
    · have h1 : ∀ x : B, (fun i : Fin m => Function.update X k.succ x i.succ) =
          Function.update (fun i : Fin m => X i.succ) k x := by
        intro x
        funext j
        by_cases hj : j = k
        · subst hj; simp
        · rw [Function.update_of_ne hj, Function.update_of_ne fun h => hj (Fin.succ_injective _ h)]
      rw [h1, h1, ih, Function.update_of_ne (Fin.succ_ne_zero k).symm,
        Function.update_of_ne (Fin.succ_ne_zero k).symm, hr]

/-- The trace of a product of bilinear maps is multilinear. -/
theorem exists_mult (hB : Bil B) {T : Type*} [AddCommGroup T] [Module ℝ T] {m : ℕ}
    (G : Fin m → T →ₗ[ℝ] T →ₗ[ℝ] B) (τ : B →ₗ[ℝ] ℂ) :
    ∃ M : MultilinearMap ℝ (fun _ : Fin m × Fin 2 => T) ℂ, ∀ v, M v =
      τ (List.ofFn fun i => G i (v (i, 0)) (v (i, 1))).prod := by
  have h0 : ∀ (v : Fin m × Fin 2 → T) (i₀ : Fin m) (x : T),
      (fun i => G i (Function.update v (i₀, 0) x (i, 0)) (Function.update v (i₀, 0) x (i, 1))) =
        Function.update (fun i => G i (v (i, 0)) (v (i, 1))) i₀ (G i₀ x (v (i₀, 1))) := by
    intro v i₀ x
    funext i
    by_cases hi : i = i₀
    · subst hi; simp
    · rw [Function.update_of_ne hi, Function.update_of_ne (by simp [hi]), Function.update_of_ne (by simp)]
  have h1 : ∀ (v : Fin m × Fin 2 → T) (i₀ : Fin m) (x : T),
      (fun i => G i (Function.update v (i₀, 1) x (i, 0)) (Function.update v (i₀, 1) x (i, 1))) =
        Function.update (fun i => G i (v (i, 0)) (v (i, 1))) i₀ (G i₀ (v (i₀, 0)) x) := by
    intro v i₀ x
    funext i
    by_cases hi : i = i₀
    · subst hi; simp
    · rw [Function.update_of_ne hi, Function.update_of_ne (by simp), Function.update_of_ne (by simp [hi])]
  refine ⟨{ toFun := fun v => τ (List.ofFn fun i => G i (v (i, 0)) (v (i, 1))).prod
            map_update_add' := ?_
            map_update_smul' := ?_ }, fun v => rfl⟩
  · intro hdec v i x y
    obtain rfl : hdec = instDecidableEqProd := Subsingleton.elim _ _
    obtain ⟨i₀, d⟩ := i
    fin_cases d
    · simp only [Fin.zero_eta, h0, map_add, LinearMap.add_apply, ofFn_update_add]
    · simp only [Fin.mk_one, h1, map_add, ofFn_update_add]
  · intro hdec v i c x
    obtain rfl : hdec = instDecidableEqProd := Subsingleton.elim _ _
    obtain ⟨i₀, d⟩ := i
    fin_cases d
    · simp only [Fin.zero_eta, h0, map_smul, LinearMap.smul_apply, ofFn_update_smul hB]
    · simp only [Fin.mk_one, h1, map_smul, ofFn_update_smul hB]

omit [NormedSpace ℝ B] in
/-- Products of operators that commute with `Φ` commute with `Φ`. -/
theorem prod_comm {m : ℕ} {P : B} {X : Fin m → B} (h : ∀ i, P * X i = X i * P) :
    P * (List.ofFn X).prod = (List.ofFn X).prod * P := by
  rw [← sub_eq_zero, ← sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [h i, sub_self, ofFn_update_zero]

variable {R : RefSurface} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A path of curvatures `f` with velocities `e` of the connections, with values in `B`. The connection
itself, `a`, is only given in charts. `τ` is the trace, on the elements that commute with `Φ`. -/
structure Datum (R : RefSurface) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B : Type*) [NormedRing B] [NormedSpace ℝ B] where
  Φ : ℝ → (ι → ℝ) → (κ → R.X) → B
  τ : ℝ → (ι → ℝ) → (κ → R.X) → B →ₗ[ℝ] ℂ
  f : ℝ → (ι → ℝ) → (κ → R.X) → Tan ι κ →ₗ[ℝ] Tan ι κ →ₗ[ℝ] B
  e : ℝ → (ι → ℝ) → (κ → R.X) → Tan ι κ →ₗ[ℝ] B
  a : (κ → OpenPartialHomeomorph R.X ℂ) → ℝ × Tan ι κ → ℝ × Tan ι κ → B
  cf : ∀ s t y u v, Φ s t y * f s t y u v = f s t y u v * Φ s t y
  ce : ∀ s t y u, Φ s t y * e s t y u = e s t y u * Φ s t y
  tr : ∀ s t y b x, Φ s t y * x = x * Φ s t y → τ s t y (b * x) = τ s t y (x * b)
  per : ∀ i s t y, ∃ ρ : B →+* B, (∀ u v, f s (t + Pi.single i 1) y u v = ρ (f s t y u v)) ∧
    (∀ u, e s (t + Pi.single i 1) y u = ρ (e s t y u)) ∧ ∀ x, τ s (t + Pi.single i 1) y (ρ x) = τ s t y x
  fs : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ x ∈ dom χ, ∀ u v,
    ContDiffAt ℝ 1 (fun x : ℝ × Tan ι κ => f x.1 x.2.1 (pt χ x.2.2) (tanMap χ (pt χ x.2.2) u)
      (tanMap χ (pt χ x.2.2) v)) x
  es : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ x ∈ dom χ, ∀ u,
    ContDiffAt ℝ 1 (fun x : ℝ × Tan ι κ => e x.1 x.2.1 (pt χ x.2.2) (tanMap χ (pt χ x.2.2) u)) x
  τs : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ x ∈ dom χ,
    ∀ X : ℝ × Tan ι κ → B, ContDiffAt ℝ 1 X x →
      ContDiffAt ℝ 1 (fun x : ℝ × Tan ι κ => τ x.1 x.2.1 (pt χ x.2.2) (X x)) x
  τd : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ x ∈ dom χ,
    ∀ X : ℝ × Tan ι κ → B, DifferentiableAt ℝ X x →
      Φ x.1 x.2.1 (pt χ x.2.2) * X x = X x * Φ x.1 x.2.1 (pt χ x.2.2) → ∀ u,
      fderiv ℝ (fun x : ℝ × Tan ι κ => τ x.1 x.2.1 (pt χ x.2.2) (X x)) x u =
        τ x.1 x.2.1 (pt χ x.2.2) (fderiv ℝ X x u)
  ev : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ x ∈ dom χ, ∀ u v,
    let F := fun u v (x : ℝ × Tan ι κ) => f x.1 x.2.1 (pt χ x.2.2) (tanMap χ (pt χ x.2.2) u)
      (tanMap χ (pt χ x.2.2) v)
    let E := fun u (x : ℝ × Tan ι κ) => e x.1 x.2.1 (pt χ x.2.2) (tanMap χ (pt χ x.2.2) u)
    fderiv ℝ (F u v) x (1, 0) + (a χ x (1, 0) * F u v x - F u v x * a χ x (1, 0)) =
      (fderiv ℝ (E v) x (0, u) + (a χ x (0, u) * E v x - E v x * a χ x (0, u))) -
      (fderiv ℝ (E u) x (0, v) + (a χ x (0, v) * E u x - E u x * a χ x (0, v)))
  bi : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ x ∈ dom χ, ∀ u v w,
    let F := fun u v (x : ℝ × Tan ι κ) => f x.1 x.2.1 (pt χ x.2.2) (tanMap χ (pt χ x.2.2) u)
      (tanMap χ (pt χ x.2.2) v)
    (fderiv ℝ (F v w) x (0, u) + (a χ x (0, u) * F v w x - F v w x * a χ x (0, u))) +
      (fderiv ℝ (F w u) x (0, v) + (a χ x (0, v) * F w u x - F w u x * a χ x (0, v))) +
      (fderiv ℝ (F u v) x (0, w) + (a χ x (0, w) * F u v x - F u v x * a χ x (0, w))) = 0

namespace Datum

variable (D : Datum R ι κ B) {m : ℕ}

/-- The form `tr fᵐ`, without the factor. -/
def form (s : ℝ) (t : ι → ℝ) (y : κ → R.X) (v : Fin m × Fin 2 → Tan ι κ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin m × Fin 2), sg σ * D.τ s t y (List.ofFn (prs (fun i j => D.f s t y (v i) (v j)) σ)).prod

/-- The transgression forms. -/
def trans (k : Fin m) (s : ℝ) (t : ι → ℝ) (y : κ → R.X) (v : Fin m × Fin 2 → Tan ι κ) : ℂ :=
  2 * D.τ s t y (List.ofFn (Function.update (fun i => D.f s t y (v (i, 0)) (v (i, 1))) k
    (D.e s t y (v (k, 1))))).prod

theorem form_alt (hB : Bil B) (s : ℝ) (t : ι → ℝ) (y : κ → R.X) :
    ∃ A : Tan ι κ [⋀^Fin m × Fin 2]→ₗ[ℝ] ℂ, ∀ v, A v = D.form s t y v := by
  obtain ⟨M, hM⟩ := exists_mult hB (fun _ : Fin m => D.f s t y) (D.τ s t y)
  obtain ⟨A, hA⟩ := exists_alt M
  refine ⟨A, fun v => ?_⟩
  rw [hA, form]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hM]

theorem trans_mult (hB : Bil B) (k : Fin m) (s : ℝ) (t : ι → ℝ) (y : κ → R.X) (l : Tan ι κ →ₗ[ℝ] ℝ) :
    ∃ M : MultilinearMap ℝ (fun _ : Fin m × Fin 2 => Tan ι κ) ℂ, ∀ v, M v =
      (l (v (k, 0)) : ℂ) * D.trans k s t y v := by
  let L : Tan ι κ →ₗ[ℝ] Tan ι κ →ₗ[ℝ] B := LinearMap.smulRight ((2 : ℝ) • l) (D.e s t y)
  obtain ⟨M, hM⟩ := exists_mult hB (Function.update (fun _ : Fin m => D.f s t y) k L) (D.τ s t y)
  refine ⟨M, fun v => ?_⟩
  have h1 : (fun i => Function.update (fun _ : Fin m => D.f s t y) k L i (v (i, 0)) (v (i, 1))) =
      Function.update (fun i => D.f s t y (v (i, 0)) (v (i, 1))) k
        ((2 * l (v (k, 0))) • D.e s t y (v (k, 1))) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp [L]
    · simp only [Function.update_of_ne hi]
  rw [hM, h1, ofFn_update_smul hB, map_smul, trans, real_smul]
  push_cast
  ring

theorem trans_per (k : Fin m) (s : ℝ) (i : ι) (t : ι → ℝ) (y : κ → R.X) (v : Fin m × Fin 2 → Tan ι κ) :
    D.trans k s (t + Pi.single i 1) y v = D.trans k s t y v := by
  obtain ⟨ρ, h1, h2, h3⟩ := D.per i s t y
  rw [trans, trans]
  simp only [h1, h2]
  have h4 : (Function.update (fun i => ρ (D.f s t y (v (i, 0)) (v (i, 1)))) k (ρ (D.e s t y (v (k, 1))))) =
      fun i => ρ (Function.update (fun i => D.f s t y (v (i, 0)) (v (i, 1))) k (D.e s t y (v (k, 1))) i) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp
    · simp only [Function.update_of_ne hi]
  have h5 : ∀ X : Fin m → B, (List.ofFn fun i => ρ (X i)).prod = ρ (List.ofFn X).prod := by
    intro X
    rw [map_list_prod, List.map_ofFn]
    rfl
  rw [h4, h5, h3]

section Chart

variable {χ : κ → OpenPartialHomeomorph R.X ℂ} (hχ : ∀ j, HolChart (χ j)) {x : ℝ × Tan ι κ} (hx : x ∈ dom χ)

/-- The curvature in the charts `χ`. -/
def F (χ : κ → OpenPartialHomeomorph R.X ℂ) (u v : Tan ι κ) (x : ℝ × Tan ι κ) : B :=
  D.f x.1 x.2.1 (pt χ x.2.2) (tanMap χ (pt χ x.2.2) u) (tanMap χ (pt χ x.2.2) v)

/-- The velocity of the connection in the charts `χ`. -/
def E (χ : κ → OpenPartialHomeomorph R.X ℂ) (u : Tan ι κ) (x : ℝ × Tan ι κ) : B :=
  D.e x.1 x.2.1 (pt χ x.2.2) (tanMap χ (pt χ x.2.2) u)

include hχ hx

theorem trace_prod (hB : Bil B) (X : Fin m → ℝ × Tan ι κ → B) (hX : ∀ i, ContDiffAt ℝ 1 (X i) x)
    (hc : ∀ i, D.Φ x.1 x.2.1 (pt χ x.2.2) * X i x = X i x * D.Φ x.1 x.2.1 (pt χ x.2.2)) :
    ContDiffAt ℝ 1 (fun x => D.τ x.1 x.2.1 (pt χ x.2.2) (List.ofFn fun i => X i x).prod) x ∧
    ∀ u, fderiv ℝ (fun x => D.τ x.1 x.2.1 (pt χ x.2.2) (List.ofFn fun i => X i x).prod) x u =
      ∑ i, D.τ x.1 x.2.1 (pt χ x.2.2) (List.ofFn (Function.update (fun i => X i x) i
        (fderiv ℝ (X i) x u))).prod := by
  refine ⟨D.τs χ hχ x hx _ (smooth_prod hB hX), fun u => ?_⟩
  obtain ⟨h1, h2⟩ := dd_prod hB (fun i => (hX i).differentiableAt one_ne_zero) u
  rw [D.τd χ hχ x hx _ h1 (prod_comm hc)]
  have h3 : fderiv ℝ (fun q => (List.ofFn fun i => X i q).prod) x u = _ := h2
  rw [h3, map_sum]

/-- The derivatives of the forms in charts. -/
theorem form_chart (hB : Bil B) (v : Fin m × Fin 2 → Tan ι κ) :
    ContDiffAt ℝ 1 (pb χ D.form v) x ∧ fderiv ℝ (pb χ D.form v) x (1, 0) =
      ∑ σ : Equiv.Perm (Fin m × Fin 2), sg σ * ∑ k, D.τ x.1 x.2.1 (pt χ x.2.2) (List.ofFn (Function.update
        (prs (fun i j => D.F χ (v i) (v j) x) σ) k
        (fderiv ℝ (D.F χ (v (σ (k, 0))) (v (σ (k, 1)))) x (1, 0)))).prod := by
  have h1 := fun σ : Equiv.Perm (Fin m × Fin 2) => D.trace_prod hχ hx hB
    (fun i => D.F χ (v (σ (i, 0))) (v (σ (i, 1)))) (fun i => D.fs χ hχ x hx _ _) (fun i => D.cf _ _ _ _ _)
  have h2 : pb χ D.form v = fun x => ∑ σ : Equiv.Perm (Fin m × Fin 2), sg σ *
      D.τ x.1 x.2.1 (pt χ x.2.2) (List.ofFn fun i => D.F χ (v (σ (i, 0))) (v (σ (i, 1))) x).prod := rfl
  rw [h2]
  refine ⟨ContDiffAt.sum fun σ _ => contDiffAt_const.mul (h1 σ).1, ?_⟩
  have h3 : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m × Fin 2))), DifferentiableAt ℝ (fun x => sg σ *
      D.τ x.1 x.2.1 (pt χ x.2.2) (List.ofFn fun i => D.F χ (v (σ (i, 0))) (v (σ (i, 1))) x).prod) x :=
    fun σ _ => (contDiffAt_const.mul (h1 σ).1).differentiableAt one_ne_zero
  rw [fderiv_fun_sum h3, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [fderiv_const_mul ((h1 σ).1.differentiableAt one_ne_zero), ContinuousLinearMap.smul_apply, (h1 σ).2,
    smul_eq_mul]

theorem trans_chart (hB : Bil B) (k : Fin m) (w : Fin m × Fin 2 → Tan ι κ) (u : ℝ × Tan ι κ) :
    ContDiffAt ℝ 1 (pb χ (D.trans k) w) x ∧ fderiv ℝ (pb χ (D.trans k) w) x u =
      2 * ∑ i, D.τ x.1 x.2.1 (pt χ x.2.2) (List.ofFn (Function.update
        (Function.update (fun i => D.F χ (w (i, 0)) (w (i, 1)) x) k (D.E χ (w (k, 1)) x)) i
        (Function.update (fun i => fderiv ℝ (D.F χ (w (i, 0)) (w (i, 1))) x u) k
          (fderiv ℝ (D.E χ (w (k, 1))) x u) i))).prod := by
  set Y : Fin m → ℝ × Tan ι κ → B := Function.update (fun i => D.F χ (w (i, 0)) (w (i, 1))) k
    (D.E χ (w (k, 1))) with hY
  have hYx : ∀ x, (fun i => Y i x) = Function.update (fun i => D.F χ (w (i, 0)) (w (i, 1)) x) k
      (D.E χ (w (k, 1)) x) := by
    intro x
    funext i
    by_cases hi : i = k
    · subst hi; simp [hY]
    · simp only [hY, Function.update_of_ne hi]
  have hYd : ∀ i, fderiv ℝ (Y i) x u = Function.update (fun i => fderiv ℝ (D.F χ (w (i, 0)) (w (i, 1))) x u) k
      (fderiv ℝ (D.E χ (w (k, 1))) x u) i := by
    intro i
    by_cases hi : i = k
    · subst hi; simp [hY]
    · simp only [hY, Function.update_of_ne hi]
  have h1 := D.trace_prod hχ hx hB Y
    (fun i => by
      by_cases hi : i = k
      · subst hi; simp only [hY, Function.update_self]; exact D.es χ hχ x hx _
      · simp only [hY, Function.update_of_ne hi]; exact D.fs χ hχ x hx _ _)
    (fun i => by
      by_cases hi : i = k
      · subst hi; simp only [hY, Function.update_self]; exact D.ce _ _ _ _
      · simp only [hY, Function.update_of_ne hi]; exact D.cf _ _ _ _ _)
  have h2 : pb χ (D.trans k) w = fun x => 2 * D.τ x.1 x.2.1 (pt χ x.2.2) (List.ofFn fun i => Y i x).prod := by
    funext x
    rw [hYx x]
    rfl
  rw [h2]
  refine ⟨contDiffAt_const.mul h1.1, ?_⟩
  rw [fderiv_const_mul (h1.1.differentiableAt one_ne_zero), ContinuousLinearMap.smul_apply, h1.2, smul_eq_mul]
  simp only [hYx, hYd]

theorem form_deriv (hB : Bil B) (v : Fin m × Fin 2 → Tan ι κ) : fderiv ℝ (pb χ D.form v) x (1, 0) =
    ∑ k, ∑ σ : Equiv.Perm (Fin m × Fin 2), sg σ *
      fderiv ℝ (pb χ (D.trans k) fun i => v (σ i)) x (0, v (σ (k, 0))) := by
  rw [(D.form_chart hχ hx hB v).2]
  have key := transgression (m := m) (D.τ x.1 x.2.1 (pt χ x.2.2)).toAddMonoidHom
    (fun i j => D.F χ (v i) (v j) x) (fun i j => fderiv ℝ (D.F χ (v i) (v j)) x (1, 0))
    (fun i => D.E χ (v i) x) (fun i => D.a χ x (0, v i)) (D.a χ x (1, 0))
    (fun i j => fderiv ℝ (D.E χ (v j)) x (0, v i)) (fun l i j => fderiv ℝ (D.F χ (v i) (v j)) x (0, v l))
    (fun i j => D.ev χ hχ x hx (v i) (v j)) (fun l i j => D.bi χ hχ x hx (v l) (v i) (v j))
    (fun σ => by
      change D.τ x.1 x.2.1 (pt χ x.2.2) _ = 0
      have h : D.Φ x.1 x.2.1 (pt χ x.2.2) * (List.ofFn (prs (fun i j => D.F χ (v i) (v j) x) σ)).prod = _ :=
        prod_comm fun i => D.cf _ _ _ _ _
      rw [map_sub, D.tr _ _ _ _ _ h, sub_self])
    (fun σ k => by
      change D.τ x.1 x.2.1 (pt χ x.2.2) _ = 0
      have h : D.Φ x.1 x.2.1 (pt χ x.2.2) * (List.ofFn (Function.update
          (prs (fun i j => D.F χ (v i) (v j) x) σ) k (D.E χ (v (σ (k, 1))) x))).prod = _ :=
        prod_comm fun i => by
          by_cases hi : i = k
          · subst hi; simp only [Function.update_self]; exact D.ce _ _ _ _
          · simp only [Function.update_of_ne hi]; exact D.cf _ _ _ _ _
      rw [map_sub, D.tr _ _ _ _ _ h, sub_self])
  refine key.trans ?_
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [(D.trans_chart hχ hx hB k (fun i => v (σ i)) (0, v (σ (k, 0)))).2]
  rfl

end Chart

/-- **The integral of the Chern character form does not change along the path.** -/
theorem path (hB : Bil B) (q : Fin m × Fin 2 ≃ ι ⊕ (κ × Fin 2)) (s s' : ℝ) :
    cycleInt R (fun t y => D.form s t y fun i => tanBasis (q i)) =
      cycleInt R (fun t y => D.form s' t y fun i => tanBasis (q i)) := by
  refine stokes_path q (fun k : Fin m => (k, 0)) D.form D.trans (D.form_alt hB) (D.trans_mult hB)
    (fun k s i t y v => D.trans_per k s i t y v) (fun χ hχ v x hx => ?_) (fun χ hχ k v x hx => ?_)
    (fun χ hχ v x hx => D.form_deriv hχ hx hB v) s s'
  · exact (D.form_chart hχ hx hB v).1.contDiffWithinAt
  · exact (D.trans_chart hχ hx hB k v 0).1.contDiffWithinAt

end Datum

end Datum

/-! ### Scalar forms -/

section Scalar

variable {R : RefSurface} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem cycleInt_const_mul (c : ℂ) (f : (ι → ℝ) → (κ → R.X) → ℂ) :
    cycleInt R (fun t y => c * f t y) = c * cycleInt R f := by
  simp only [cycleInt, mul_div_assoc, integral_const_mul]

theorem bil_complex : Bil ℂ := (ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap

/-- Derivatives of functions that are affine in the parameter of the path. -/
theorem fd_lin {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g h : V → ℝ} {x : ℝ × V}
    (hg : DifferentiableAt ℝ g x.2) (hh : DifferentiableAt ℝ h x.2) (w : ℝ × V) :
    fderiv ℝ (fun x : ℝ × V => ((g x.2 + x.1 * h x.2 : ℝ) : ℂ)) x w =
      ((fderiv ℝ g x.2 w.2 + (x.1 * fderiv ℝ h x.2 w.2 + w.1 * h x.2) : ℝ) : ℂ) := by
  have h1 : HasFDerivAt (fun x : ℝ × V => x.2) (ContinuousLinearMap.snd ℝ ℝ V) x :=
    (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt
  have h2 : HasFDerivAt (fun x : ℝ × V => x.1) (ContinuousLinearMap.fst ℝ ℝ V) x :=
    (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt
  have h3 := (hg.hasFDerivAt.comp x h1).add (h2.mul (hh.hasFDerivAt.comp x h1))
  have h4 := ((Complex.ofRealCLM.hasFDerivAt (x := g x.2 + x.1 * h x.2)).comp x h3).fderiv
  refine (congrArg (fun L : ℝ × V →L[ℝ] ℂ => L w) h4).trans ?_
  simp [mul_comm]

variable (Θ Θ' : (ι → ℝ) → (κ → R.X) → Tan ι κ →L[ℝ] Tan ι κ →L[ℝ] ℝ)
  (l : (ι → ℝ) → (κ → R.X) → Tan ι κ →L[ℝ] ℝ)

/-- The form `Θ` in charts. -/
abbrev Tc (χ : κ → OpenPartialHomeomorph R.X ℂ) (p : Tan ι κ) : Tan ι κ →L[ℝ] Tan ι κ →L[ℝ] ℝ :=
  (Θ p.1 fun j => (χ j).symm (p.2 j)).bilinearComp (tanMap χ fun j => (χ j).symm (p.2 j))
    (tanMap χ fun j => (χ j).symm (p.2 j))

/-- The form `l` in charts. -/
abbrev lc (χ : κ → OpenPartialHomeomorph R.X ℂ) (p : Tan ι κ) : Tan ι κ →L[ℝ] ℝ :=
  (l p.1 fun j => (χ j).symm (p.2 j)).comp (tanMap χ fun j => (χ j).symm (p.2 j))

/-- The path of scalar forms from `Θ` to `Θ'`. -/
theorem scalar_datum (hp : ∀ i t y, Θ (t + Pi.single i 1) y = Θ t y ∧ l (t + Pi.single i 1) y = l t y)
    (hs : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) →
      ContDiffOn ℝ ∞ (Tc Θ χ) (univ ×ˢ tg χ) ∧ ContDiffOn ℝ ∞ (lc l χ) (univ ×ˢ tg χ) ∧
      ∀ p ∈ (univ : Set (ι → ℝ)) ×ˢ tg χ, ∀ u v w,
        fderiv ℝ (Tc Θ χ) p u v w + fderiv ℝ (Tc Θ χ) p v w u + fderiv ℝ (Tc Θ χ) p w u v = 0 ∧
        Θ' p.1 (pt χ p.2) (tanMap χ (pt χ p.2) u) (tanMap χ (pt χ p.2) v) =
          Tc Θ χ p u v + fderiv ℝ (lc l χ) p u v - fderiv ℝ (lc l χ) p v u) :
    ∃ D : Datum R ι κ ℂ, (∀ s t y, D.τ s t y = LinearMap.id) ∧
      ∀ s t y u v, D.f s t y u v = ((Θ t y u v + s * (Θ' t y u v - Θ t y u v) : ℝ) : ℂ) := by
  have hO : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, IsOpen ((univ : Set (ι → ℝ)) ×ˢ tg χ) := fun χ =>
    isOpen_univ.prod (tg_open χ)
  -- the coefficients are smooth
  have sT : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) →
      ∀ p ∈ (univ : Set (ι → ℝ)) ×ˢ tg χ, ∀ u v, ContDiffAt ℝ ∞ (fun p => Tc Θ χ p u v) p := fun χ hχ p hp u v =>
    (((hs χ hχ).1.contDiffAt ((hO χ).mem_nhds hp)).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have sl : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) →
      ∀ p ∈ (univ : Set (ι → ℝ)) ×ˢ tg χ, ∀ u, ContDiffAt ℝ ∞ (fun p => lc l χ p u) p := fun χ hχ p hp u =>
    ((hs χ hχ).2.1.contDiffAt ((hO χ).mem_nhds hp)).clm_apply contDiffAt_const
  have dT : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) →
      ∀ p ∈ (univ : Set (ι → ℝ)) ×ˢ tg χ, ∀ u v w, fderiv ℝ (Tc Θ χ) p u v w =
        dd (fun p => Tc Θ χ p v w) u p := by
    intro χ hχ p hp u v w
    have h1 : DifferentiableAt ℝ (Tc Θ χ) p := smooth_mem ((hs χ hχ).1.contDiffAt ((hO χ).mem_nhds hp))
    have h2 : DifferentiableAt ℝ (fun p => Tc Θ χ p v) p := h1.clm_apply (differentiableAt_const v)
    simp only [dd]
    rw [fderiv_clm_apply h2 (differentiableAt_const w), fderiv_clm_apply h1 (differentiableAt_const v)]
    simp
  have dl : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) →
      ∀ p ∈ (univ : Set (ι → ℝ)) ×ˢ tg χ, ∀ u v, fderiv ℝ (lc l χ) p u v = dd (fun p => lc l χ p v) u p := by
    intro χ hχ p hp u v
    have h1 : DifferentiableAt ℝ (lc l χ) p := smooth_mem ((hs χ hχ).2.1.contDiffAt ((hO χ).mem_nhds hp))
    simp only [dd]
    rw [fderiv_clm_apply h1 (differentiableAt_const v)]
    simp
  -- the difference in charts
  have hdiff : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) →
      ∀ p ∈ (univ : Set (ι → ℝ)) ×ˢ tg χ, ∀ u v,
      Θ' p.1 (pt χ p.2) (tanMap χ (pt χ p.2) u) (tanMap χ (pt χ p.2) v) -
        Θ p.1 (pt χ p.2) (tanMap χ (pt χ p.2) u) (tanMap χ (pt χ p.2) v) =
      dd (fun p => lc l χ p v) u p - dd (fun p => lc l χ p u) v p := by
    intro χ hχ p hp u v
    rw [((hs χ hχ).2.2 p hp u v v).2, dl χ hχ p hp, dl χ hχ p hp]
    change Tc Θ χ p u v + _ - _ - Tc Θ χ p u v = _
    ring
  have hself : ∀ y : κ → R.X, pt (fun j => chartAt ℂ (y j)) (fun j => chartAt ℂ (y j) (y j)) = y := fun y =>
    funext fun j => (chartAt ℂ (y j)).left_inv (mem_chart_source ℂ _)
  have hmem : ∀ (t : ι → ℝ) (y : κ → R.X), ((t, fun j => chartAt ℂ (y j) (y j)) : Tan ι κ) ∈
      (univ : Set (ι → ℝ)) ×ˢ tg fun j => chartAt ℂ (y j) := fun t y =>
    ⟨mem_univ _, fun j _ => (chartAt ℂ (y j)).map_source (mem_chart_source ℂ _)⟩
  -- the second form is periodic
  have hp' : ∀ i t y, Θ' (t + Pi.single i 1) y = Θ' t y := by
    intro i t y
    set χ : κ → OpenPartialHomeomorph R.X ℂ := fun j => chartAt ℂ (y j) with hχd
    have hχ : ∀ j, HolChart (χ j) := fun j => holChart_chartAt _
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    have h1 : ∀ t, Θ' t y u v - Θ t y u v =
        dd (fun p => lc l χ p v) u (t, fun j => χ j (y j)) - dd (fun p => lc l χ p u) v (t, fun j => χ j (y j)) := by
      intro t
      have h2 := hdiff χ hχ _ (hmem t y) u v
      rw [hself y, tanMap_self, tanMap_self] at h2
      exact h2
    have h3 : ∀ u v, dd (fun p => lc l χ p v) u (t + Pi.single i 1, fun j => χ j (y j)) =
        dd (fun p => lc l χ p v) u (t, fun j => χ j (y j)) := by
      intro u v
      have h4 : (fun p : Tan ι κ => lc l χ (p + (Pi.single i 1, 0)) v) = fun p => lc l χ p v := by
        funext p
        simp only [lc, Prod.fst_add, Prod.snd_add, add_zero, (hp i _ _).2]
      have h5 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun p => lc l χ p v)
        (x := ((t, fun j => χ j (y j)) : Tan ι κ)) (Pi.single i 1, 0)
      rw [h4] at h5
      simp only [dd]
      rw [h5]
      simp
    have h6 := h1 (t + Pi.single i 1)
    rw [h3, h3, ← h1 t, (hp i t y).1] at h6
    linarith
  -- the curvature in charts
  have hF : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ x ∈ dom χ, ∀ u v,
      (fun x : ℝ × Tan ι κ => ((Θ x.2.1 (pt χ x.2.2) (tanMap χ (pt χ x.2.2) u) (tanMap χ (pt χ x.2.2) v) +
        x.1 * (Θ' x.2.1 (pt χ x.2.2) (tanMap χ (pt χ x.2.2) u) (tanMap χ (pt χ x.2.2) v) -
          Θ x.2.1 (pt χ x.2.2) (tanMap χ (pt χ x.2.2) u) (tanMap χ (pt χ x.2.2) v)) : ℝ) : ℂ)) =ᶠ[𝓝 x]
      fun x => ((Tc Θ χ x.2 u v + x.1 * (dd (fun p => lc l χ p v) u x.2 - dd (fun p => lc l χ p u) v x.2) : ℝ) : ℂ) := by
    intro χ hχ x hx u v
    filter_upwards [(dom_open χ).mem_nhds hx] with x' hx'
    rw [hdiff χ hχ x'.2 hx'.2 u v]
    rfl
  have hdd : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ x ∈ dom (ι := ι) χ, ∀ u v,
      ContDiffAt ℝ ∞ (fun p => dd (fun p => lc l χ p v) u p - dd (fun p => lc l χ p u) v p) x.2 :=
    fun χ hχ x hx u v => (smooth_dd (sl χ hχ x.2 hx.2 v) u).sub (smooth_dd (sl χ hχ x.2 hx.2 u) v)
  have hE : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ x ∈ dom (ι := ι) χ, ∀ u,
      ∀ w : ℝ × Tan ι κ, fderiv ℝ (fun x : ℝ × Tan ι κ => ((l x.2.1 (pt χ x.2.2) (tanMap χ (pt χ x.2.2) u) : ℝ) : ℂ))
        x w = ((dd (fun p => lc l χ p u) w.2 x.2 : ℝ) : ℂ) := by
    intro χ hχ x hx u w
    have h1 := fd_lin (x := x) (smooth_mem (sl χ hχ x.2 hx.2 u)) (h := fun _ => 0) (differentiableAt_const _) w
    simpa using h1
  refine ⟨{
    Φ := fun _ _ _ => 1
    τ := fun _ _ _ => LinearMap.id
    f := fun s t y => LinearMap.mk₂ ℝ (fun u v => ((Θ t y u v + s * (Θ' t y u v - Θ t y u v) : ℝ) : ℂ))
      (fun u u' v => by simp only [map_add, ContinuousLinearMap.add_apply]; push_cast; ring)
      (fun c u v => by simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, real_smul]; push_cast; ring)
      (fun u v v' => by simp only [map_add]; push_cast; ring)
      (fun c u v => by simp only [map_smul, smul_eq_mul, real_smul]; push_cast; ring)
    e := fun s t y => (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ (l t y : Tan ι κ →ₗ[ℝ] ℝ)
    a := fun _ _ _ => 0
    cf := fun _ _ _ _ _ => mul_comm _ _
    ce := fun _ _ _ _ => mul_comm _ _
    tr := fun _ _ _ b x _ => by rw [mul_comm]
    per := fun i s t y => ⟨RingHom.id ℂ, fun u v => ?_, fun u => ?_, fun x => rfl⟩
    fs := ?_
    es := ?_
    τs := fun χ hχ x hx X hX => hX
    τd := fun χ hχ x hx X hX _ u => rfl
    ev := ?_
    bi := ?_ }, fun s t y => rfl, fun s t y u v => rfl⟩
  · simp only [LinearMap.mk₂_apply, RingHom.id_apply, (hp i t y).1, hp']
  · simp only [LinearMap.comp_apply, RingHom.id_apply, (hp i t y).2]
  · intro χ hχ x hx u v
    refine ContDiffAt.congr_of_eventuallyEq ?_ (hF χ hχ x hx u v)
    refine Complex.ofRealCLM.contDiff.contDiffAt.comp x (ContDiffAt.add ?_ (contDiffAt_fst.mul ?_))
    · exact ((sT χ hχ x.2 hx.2 u v).of_le (by simp)).comp x contDiffAt_snd
    · exact ((hdd χ hχ x hx u v).of_le (by simp)).comp x contDiffAt_snd
  · intro χ hχ x hx u
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (((sl χ hχ x.2 hx.2 u).of_le (by simp)).comp x contDiffAt_snd)
  · intro χ hχ x hx u v
    simp only [zero_mul, mul_zero, sub_zero, add_zero]
    refine Eq.trans (congrArg (fun L : ℝ × Tan ι κ →L[ℝ] ℂ => L (1, 0)) (hF χ hχ x hx u v).fderiv_eq) ?_
    refine Eq.trans (fd_lin (smooth_mem (sT χ hχ x.2 hx.2 u v)) (smooth_mem (hdd χ hχ x hx u v)) (1, 0)) ?_
    refine Eq.trans ?_ (congrArg₂ (· - ·) (hE χ hχ x hx v (0, u)) (hE χ hχ x hx u (0, v))).symm
    simp
  · intro χ hχ x hx u v w
    simp only [zero_mul, mul_zero, sub_zero, add_zero]
    have key : ∀ u v w, fderiv ℝ (fun x : ℝ × Tan ι κ => ((Θ x.2.1 (pt χ x.2.2) (tanMap χ (pt χ x.2.2) v)
        (tanMap χ (pt χ x.2.2) w) + x.1 * (Θ' x.2.1 (pt χ x.2.2) (tanMap χ (pt χ x.2.2) v)
          (tanMap χ (pt χ x.2.2) w) - Θ x.2.1 (pt χ x.2.2) (tanMap χ (pt χ x.2.2) v)
          (tanMap χ (pt χ x.2.2) w)) : ℝ) : ℂ)) x (0, u) =
        ((fderiv ℝ (Tc Θ χ) x.2 u v w + x.1 * (dd (dd (fun p => lc l χ p w) v) u x.2 -
          dd (dd (fun p => lc l χ p v) w) u x.2) : ℝ) : ℂ) := by
      intro u v w
      refine Eq.trans (congrArg (fun L : ℝ × Tan ι κ →L[ℝ] ℂ => L (0, u)) (hF χ hχ x hx v w).fderiv_eq) ?_
      refine Eq.trans (fd_lin (smooth_mem (sT χ hχ x.2 hx.2 v w)) (smooth_mem (hdd χ hχ x hx v w)) (0, u)) ?_
      have h1 := fderiv_fun_sub (smooth_mem (smooth_dd (sl χ hχ x.2 hx.2 w) v))
        (smooth_mem (smooth_dd (sl χ hχ x.2 hx.2 v) w))
      rw [h1, dT χ hχ x.2 hx.2]
      simp [dd]
    refine Eq.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) (key u v w) (key v w u)) (key w u v)) ?_
    have h2 := ((hs χ hχ).2.2 x.2 hx.2 u v w).1
    rw [← ofReal_add, ← ofReal_add, ofReal_eq_zero, dd_symm (sl χ hχ x.2 hx.2 w) v u,
      dd_symm (sl χ hχ x.2 hx.2 u) w v, dd_symm (sl χ hχ x.2 hx.2 v) u w]
    linear_combination h2

theorem expForm_eq (m : ℕ) (G : Fin m × Fin 2 → Fin m × Fin 2 → ℝ) : ((expForm m G : ℝ) : ℂ) =
    (1 / (2 ^ m * m.factorial : ℂ)) * ∑ σ : Equiv.Perm (Fin m × Fin 2), sg σ *
      (List.ofFn (prs (fun i j => ((G i j : ℝ) : ℂ)) σ)).prod := by
  rw [expForm]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [List.prod_ofFn]
  simp [sg, prs]

end Scalar

/-! ### The curvature under changes of coordinates -/

section Nat

variable {B : Type*} [NormedRing B] [NormedSpace ℝ B]
  {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- The compressed curvature in terms of the values and the first derivatives. -/
def cwf (P : B) (P' : W →L[ℝ] B) (s : W →L[ℝ] B) (s' : W →L[ℝ] W →L[ℝ] B) (u v : W) : B :=
  P * (P' u * P' v - P' v * P' u) * P + P * (s' u v - s' v u) * P + (s u * s v - s v * s u)

/-- The same as a bilinear map. -/
def cwB (hB : Bil B) (P : B) (P' : W →L[ℝ] B) (s : W →L[ℝ] B) (s' : W →L[ℝ] W →L[ℝ] B) :
    W →ₗ[ℝ] W →ₗ[ℝ] B :=
  have hl : ∀ (c : ℝ) (x y : B), c • x * y = c • (x * y) := fun c x y => hB.smul_left c x y
  have hr : ∀ (c : ℝ) (x y : B), x * c • y = c • (x * y) := fun c x y => hB.smul_right c x y
  LinearMap.mk₂ ℝ (cwf P P' s s')
    (fun u u' v => by simp only [cwf, map_add, ContinuousLinearMap.add_apply]; noncomm_ring)
    (fun c u v => by
      simp only [cwf, map_smul, ContinuousLinearMap.smul_apply, hl, hr, ← smul_sub, ← smul_add])
    (fun u v v' => by simp only [cwf, map_add, ContinuousLinearMap.add_apply]; noncomm_ring)
    (fun c u v => by
      simp only [cwf, map_smul, ContinuousLinearMap.smul_apply, hl, hr, ← smul_sub, ← smul_add])

theorem cwB_apply (hB : Bil B) (P : B) (P' : W →L[ℝ] B) (s : W →L[ℝ] B) (s' : W →L[ℝ] W →L[ℝ] B) (u v : W) :
    cwB hB P P' s s' u v = cwf P P' s s' u v := rfl

omit [NormedSpace ℝ B] in
theorem comm_aux {P x s : B} (hP : P * P = P) (hs : P * s * P = s) : P * (P * x * P + s) = (P * x * P + s) * P := by
  have h1 : P * s = s := by
    rw [← hs, ← mul_assoc, ← mul_assoc, hP]
  have h2 : s * P = s := by
    rw [← hs, mul_assoc, hP]
  rw [mul_add, add_mul, h1, h2, mul_assoc _ P P, hP, ← mul_assoc, ← mul_assoc, hP]

theorem cwf_comm {P : B} {P' : W →L[ℝ] B} {s : W →L[ℝ] B} {s' : W →L[ℝ] W →L[ℝ] B} (hP : P * P = P)
    (hs : ∀ u, P * s u * P = s u) (u v : W) : P * cwf P P' s s' u v = cwf P P' s s' u v * P := by
  have h1 : ∀ u, P * s u = s u := fun u => by rw [← hs u, ← mul_assoc, ← mul_assoc, hP]
  have h2 : ∀ u, s u * P = s u := fun u => by rw [← hs u, mul_assoc, hP]
  have h3 : P * (s u * s v - s v * s u) * P = s u * s v - s v * s u := by
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, h1, h1, mul_assoc, mul_assoc, h2, h2]
  have h4 := comm_aux (x := (P' u * P' v - P' v * P' u) + (s' u v - s' v u)) hP h3
  rw [mul_add P (P' u * P' v - P' v * P' u), add_mul] at h4
  exact h4

theorem cwf_conj {P : B} {P' : W →L[ℝ] B} {s : W →L[ℝ] B} {s' : W →L[ℝ] W →L[ℝ] B} {Q : B} {Q' : W →L[ℝ] B}
    {r : W →L[ℝ] B} {r' : W →L[ℝ] W →L[ℝ] B} (ρ : B →+* B) (h1 : Q = ρ P) (h2 : ∀ u, Q' u = ρ (P' u))
    (h3 : ∀ u, r u = ρ (s u)) (h4 : ∀ u v, r' u v = ρ (s' u v)) (u v : W) :
    cwf Q Q' r r' u v = ρ (cwf P P' s s' u v) := by
  simp only [cwf, h1, h2, h3, h4, map_add, map_sub, map_mul]

/-- The curvature of a connection given by a continuous one-form. -/
theorem cw_clm (hB : Bil B) {Φ : W → B} {θ : W → W →L[ℝ] B} {p : W} (h : Good Φ (fun q w => θ q w) p)
    (hθ : DifferentiableAt ℝ θ p) (u v : W) :
    cw Φ (fun q w => θ q w) p u v = cwf (Φ p) (fderiv ℝ Φ p) (θ p) (fderiv ℝ θ p) u v := by
  have h1 : ∀ u v, dd (fun q => θ q v) u p = fderiv ℝ θ p u v := by
    intro u v
    simp only [dd]
    rw [fderiv_clm_apply hθ (differentiableAt_const v)]
    simp
  rw [cw_eq hB h, h1, h1]
  rfl

/-- **Naturality of the curvature.** -/
theorem cwf_nat {Φ : W' → B} {θ : W' → W' →L[ℝ] B} {Φ₁ : W → B} {θ₁ : W → W →L[ℝ] B} {φ : W → W'} {x : W}
    (hφ : ContDiffAt ℝ ∞ φ x) (hΦ : DifferentiableAt ℝ Φ (φ x)) (hθ : DifferentiableAt ℝ θ (φ x))
    (h1 : Φ₁ =ᶠ[𝓝 x] fun q => Φ (φ q)) (h2 : θ₁ =ᶠ[𝓝 x] fun q => (θ (φ q)).comp (fderiv ℝ φ q)) (u v : W) :
    cwf (Φ₁ x) (fderiv ℝ Φ₁ x) (θ₁ x) (fderiv ℝ θ₁ x) u v =
      cwf (Φ (φ x)) (fderiv ℝ Φ (φ x)) (θ (φ x)) (fderiv ℝ θ (φ x)) (fderiv ℝ φ x u) (fderiv ℝ φ x v) := by
  have hφd := smooth_mem hφ
  have hφ2 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have e1 : ∀ u, fderiv ℝ Φ₁ x u = fderiv ℝ Φ (φ x) (fderiv ℝ φ x u) := by
    intro u
    rw [h1.fderiv_eq]
    exact congrArg (fun L : W →L[ℝ] B => L u) (hΦ.hasFDerivAt.comp x hφd.hasFDerivAt).fderiv
  have e2 : ∀ u v, fderiv ℝ θ₁ x u v = fderiv ℝ θ (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v) +
      θ (φ x) (fderiv ℝ (fderiv ℝ φ) x u v) := by
    intro u v
    rw [h2.fderiv_eq]
    have h3 := ((hθ.hasFDerivAt.comp x hφd.hasFDerivAt).clm_comp hφ2.hasFDerivAt).fderiv
    refine (congrArg (fun L : W →L[ℝ] W →L[ℝ] B => L u v) h3).trans ?_
    simp [add_comm]
  have e3 : fderiv ℝ (fderiv ℝ φ) x u v = fderiv ℝ (fderiv ℝ φ) x v u :=
    (hφ.isSymmSndFDerivAt (by simp)) u v
  simp only [cwf, e1, e2, h1.self_of_nhds, h2.self_of_nhds, e3, ContinuousLinearMap.comp_apply,
    add_sub_add_right_eq_sub]

variable {R : RefSurface} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The change from the charts `χ` to the charts `χ'`, with the parameter of the path. -/
def chg (χ χ' : κ → OpenPartialHomeomorph R.X ℂ) (x : ℝ × Tan ι κ) : ℝ × Tan ι κ :=
  (x.1, x.2.1, fun j => χ' j ((χ j).symm (x.2.2 j)))

theorem chg_fderiv {χ χ' : κ → OpenPartialHomeomorph R.X ℂ} (hχ : ∀ j, HolChart (χ j)) (hχ' : ∀ j, HolChart (χ' j))
    {x : ℝ × Tan ι κ} (hx : x.2.2 ∈ tg χ) (hx' : pt χ x.2.2 ∈ src χ') : ContDiffAt ℝ ∞ (chg χ χ') x ∧
    ∀ v, fderiv ℝ (chg χ χ') x v = (v.1, v.2.1, fun j => deriv (fun z => χ' j ((χ j).symm z)) (x.2.2 j) * v.2.2 j) := by
  have h0 : ∀ j, AnalyticAt ℂ (fun z => χ' j ((χ j).symm z)) (x.2.2 j) := by
    intro j
    have hj := hx j (mem_univ j)
    have h1 := trans_analyticAt (hχ j) (hχ' j) ((χ j).map_target hj) (hx' j (mem_univ j))
    have h2 : χ j ((χ j).symm (x.2.2 j)) = x.2.2 j := (χ j).right_inv hj
    rwa [h2] at h1
  let P : κ → ℝ × Tan ι κ →L[ℝ] ℂ := fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℂ) j).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℂ)).comp (ContinuousLinearMap.snd ℝ ℝ (Tan ι κ)))
  let P₁ : ℝ × Tan ι κ →L[ℝ] (ι → ℝ) :=
    (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℂ)).comp (ContinuousLinearMap.snd ℝ ℝ (Tan ι κ))
  have h1 : ∀ j, HasFDerivAt (fun x : ℝ × Tan ι κ => χ' j ((χ j).symm (x.2.2 j)))
      (((ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun z => χ' j ((χ j).symm z)) (x.2.2 j))).restrictScalars
        ℝ).comp (P j)) x := fun j =>
    HasFDerivAt.comp (g := fun z => χ' j ((χ j).symm z)) (f := fun x : ℝ × Tan ι κ => x.2.2 j) x
      ((h0 j).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ) (P j).hasFDerivAt
  have h2 : HasFDerivAt (chg χ χ') ((ContinuousLinearMap.fst ℝ ℝ (Tan ι κ)).prod (P₁.prod
      (ContinuousLinearMap.pi fun j => ((ContinuousLinearMap.toSpanSingleton ℂ
        (deriv (fun z => χ' j ((χ j).symm z)) (x.2.2 j))).restrictScalars ℝ).comp (P j)))) x :=
    (ContinuousLinearMap.fst ℝ ℝ (Tan ι κ)).hasFDerivAt.prodMk (P₁.hasFDerivAt.prodMk (hasFDerivAt_pi.2 h1))
  refine ⟨?_, fun v => ?_⟩
  · refine ContDiffAt.prodMk contDiffAt_fst (ContDiffAt.prodMk P₁.contDiff.contDiffAt (contDiffAt_pi.2 fun j => ?_))
    exact ContDiffAt.comp (g := fun z => χ' j ((χ j).symm z)) (f := fun x : ℝ × Tan ι κ => x.2.2 j) x
      (((h0 j).contDiffAt (n := ∞)).restrict_scalars ℝ) (P j).contDiff.contDiffAt
  · rw [h2.fderiv]
    refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
    change v.2.2 j • deriv (fun z => χ' j ((χ j).symm z)) (x.2.2 j) = _
    rw [smul_eq_mul, mul_comm]

/-- The chain rule for changes of charts. -/
theorem deriv_charts {c c' c'' : OpenPartialHomeomorph R.X ℂ} (hc : HolChart c) (hc' : HolChart c')
    (hc'' : HolChart c'') {x : R.X} (hx : x ∈ c.source) (hx' : x ∈ c'.source) (hx'' : x ∈ c''.source) :
    deriv (fun z => c'' (c.symm z)) (c x) =
      deriv (fun z => c'' (c'.symm z)) (c' x) * deriv (fun z => c' (c.symm z)) (c x) := by
  have h1 := (trans_analyticAt hc hc' hx hx').differentiableAt.hasDerivAt
  have h2 := (trans_analyticAt hc' hc'' hx' hx'').differentiableAt.hasDerivAt
  have h3 : c' (c.symm (c x)) = c' x := by rw [c.left_inv hx]
  have h4 : (fun z => c'' (c.symm z)) =ᶠ[𝓝 (c x)] (fun z => c'' (c'.symm z)) ∘ fun z => c' (c.symm z) := by
    filter_upwards [ev_trans hx hx'] with z hz
    simp only [Function.comp, hz.2]
  rw [h4.deriv_eq]
  rw [← h3] at h2
  rw [(h2.comp (c x) h1).deriv, h3]

theorem tanMap_comp {χ χ' : κ → OpenPartialHomeomorph R.X ℂ} (hχ : ∀ j, HolChart (χ j)) (hχ' : ∀ j, HolChart (χ' j))
    {y : κ → R.X} (hy : y ∈ src χ) (hy' : y ∈ src χ') (v : Tan ι κ) :
    tanMap χ y v = tanMap χ' y (v.1, fun j => deriv (fun z => χ' j ((χ j).symm z)) (χ j (y j)) * v.2 j) := by
  refine Prod.ext rfl (funext fun j => ?_)
  change deriv (fun z => chartAt ℂ (y j) ((χ j).symm z)) (χ j (y j)) * v.2 j =
    deriv (fun z => chartAt ℂ (y j) ((χ' j).symm z)) (χ' j (y j)) *
      (deriv (fun z => χ' j ((χ j).symm z)) (χ j (y j)) * v.2 j)
  rw [deriv_charts (hχ j) (hχ' j) (holChart_chartAt (y j)) (hy j (mem_univ j)) (hy' j (mem_univ j))
    (mem_chart_source ℂ _), mul_assoc]

/-- Points near `x` stay in the domains of the charts, and the change of charts keeps them. -/
theorem ev_chg {χ χ' : κ → OpenPartialHomeomorph R.X ℂ} {x : ℝ × Tan ι κ} (hx : x.2.2 ∈ tg χ)
    (hx' : pt χ x.2.2 ∈ src χ') : ∀ᶠ q : ℝ × Tan ι κ in 𝓝 x, q.2.2 ∈ tg χ ∧ pt χ q.2.2 ∈ src χ' ∧
      pt χ' (chg χ χ' q).2.2 = pt χ q.2.2 := by
  have hc : Continuous fun q : ℝ × Tan ι κ => q.2.2 := continuous_snd.comp continuous_snd
  have h1 : ∀ᶠ q : ℝ × Tan ι κ in 𝓝 x, q.2.2 ∈ tg χ :=
    hc.continuousAt.eventually ((tg_open χ).mem_nhds hx)
  have h2 : ∀ᶠ q : ℝ × Tan ι κ in 𝓝 x, ∀ j, (χ j).symm (q.2.2 j) ∈ (χ' j).source := by
    refine Filter.eventually_all.2 fun j => ?_
    have h3 : ContinuousAt (fun q : ℝ × Tan ι κ => (χ j).symm (q.2.2 j)) x :=
      ContinuousAt.comp (g := (χ j).symm) (f := fun q : ℝ × Tan ι κ => q.2.2 j)
        ((χ j).continuousAt_symm (hx j (mem_univ j))) ((continuous_apply j).comp hc).continuousAt
    exact h3.eventually ((χ' j).open_source.mem_nhds (hx' j (mem_univ j)))
  filter_upwards [h1, h2] with q k1 k2
  exact ⟨k1, fun j _ => k2 j, funext fun j => (χ' j).left_inv (k2 j)⟩

end Nat

/-! ### Families of projections with connections -/

section Main

variable {R : RefSurface} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem bil_op : Bil (F →L[ℂ] F) := bilin_comp (V₁ := F) (V₂ := F) (V₃ := F)

/-- The projections in charts, with the parameter of the path. -/
def Φc (E : ℝ → CycleConn R ι κ F) (χ : κ → OpenPartialHomeomorph R.X ℂ) (x : ℝ × Tan ι κ) : F →L[ℂ] F :=
  (E x.1).chartΦ χ x.2

/-- The one-forms in charts, with the parameter of the path. -/
def θc (E : ℝ → CycleConn R ι κ F) (χ : κ → OpenPartialHomeomorph R.X ℂ) (x : ℝ × Tan ι κ) :
    ℝ × Tan ι κ →L[ℝ] F →L[ℂ] F :=
  ((E x.1).chartθ χ x.2).comp (ContinuousLinearMap.snd ℝ ℝ (Tan ι κ))

/-- The charts `chartAt` at the points `y`. -/
abbrev ch (y : κ → R.X) : κ → OpenPartialHomeomorph R.X ℂ := fun j => chartAt ℂ (y j)

/-- The parameters of the point in the charts `chartAt`. -/
abbrev p₀ (s : ℝ) (t : ι → ℝ) (y : κ → R.X) : ℝ × Tan ι κ := (s, t, fun j => chartAt ℂ (y j) (y j))

theorem ch_hol (y : κ → R.X) : ∀ j, HolChart (ch y j) := fun _ => holChart_chartAt _

theorem pt_ch (y : κ → R.X) : pt (ch y) (fun j => chartAt ℂ (y j) (y j)) = y :=
  funext fun j => (chartAt ℂ (y j)).left_inv (mem_chart_source ℂ _)

theorem p₀_mem (s : ℝ) (t : ι → ℝ) (y : κ → R.X) : p₀ s t y ∈ dom (ch y) :=
  ⟨mem_univ _, mem_univ _, fun j _ => (chartAt ℂ (y j)).map_source (mem_chart_source ℂ _)⟩

theorem idem_all (E : CycleConn R ι κ F) (t : ι → ℝ) (y : κ → R.X) : E.Φ t y * E.Φ t y = E.Φ t y :=
  (E.proj t y).isIdempotentElem.eq

variable (E : ℝ → CycleConn R ι κ F)

/-- The curvature with the parameter of the path, in the charts `chartAt`. -/
def G (s : ℝ) (t : ι → ℝ) (y : κ → R.X) : (ℝ × Tan ι κ) →ₗ[ℝ] (ℝ × Tan ι κ) →ₗ[ℝ] F →L[ℂ] F :=
  cwB bil_op (Φc E (ch y) (p₀ s t y)) (fderiv ℝ (Φc E (ch y)) (p₀ s t y)) (θc E (ch y) (p₀ s t y))
    (fderiv ℝ (θc E (ch y)) (p₀ s t y))

theorem Φc_p₀ (s : ℝ) (t : ι → ℝ) (y : κ → R.X) : Φc E (ch y) (p₀ s t y) = (E s).Φ t y := by
  change (E s).Φ t (pt (ch y) (fun j => chartAt ℂ (y j) (y j))) = _
  rw [pt_ch]

theorem θc_p₀ (s : ℝ) (t : ι → ℝ) (y : κ → R.X) (v : ℝ × Tan ι κ) :
    θc E (ch y) (p₀ s t y) v = (E s).θ t y v.2 := by
  change (E s).θ t (pt (ch y) (fun j => chartAt ℂ (y j) (y j)))
    (tanMap (ch y) (pt (ch y) (fun j => chartAt ℂ (y j) (y j))) v.2) = _
  rw [pt_ch, tanMap_self]

variable (hs : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) →
      ContDiffOn ℝ ∞ (fun q : ℝ × Tan ι κ => (E q.1).chartΦ χ q.2)
        (univ ×ˢ (univ ×ˢ univ.pi fun j => (χ j).target)) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × Tan ι κ => (E q.1).chartθ χ q.2)
        (univ ×ˢ (univ ×ˢ univ.pi fun j => (χ j).target)))

section Smooth

include hs

variable {χ : κ → OpenPartialHomeomorph R.X ℂ} (hχ : ∀ j, HolChart (χ j)) {x : ℝ × Tan ι κ} (hx : x ∈ dom χ)
include hχ hx

theorem Φc_smooth : ContDiffAt ℝ ∞ (Φc E χ) x := (hs χ hχ).1.contDiffAt ((dom_open χ).mem_nhds hx)

theorem θc_smooth : ContDiffAt ℝ ∞ (θc E χ) x := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × Tan ι κ => (E q.1).chartθ χ q.2) x :=
    (hs χ hχ).2.contDiffAt ((dom_open χ).mem_nhds hx)
  exact h1.clm_comp contDiffAt_const

theorem good : Good (Φc E χ) (fun q w => θc E χ q w) x where
  Φs := Φc_smooth E hs hχ hx
  θs _ := (θc_smooth E hs hχ hx).clm_apply contDiffAt_const
  idem := Filter.Eventually.of_forall fun _ => idem_all _ _ _
  comp := Filter.Eventually.of_forall fun q _ => (E q.1).comp _ _ _

/-- The curvature in charts is the global one. -/
theorem cw_chart (v w : ℝ × Tan ι κ) : cw (Φc E χ) (fun q w => θc E χ q w) x v w =
    G E x.1 x.2.1 (pt χ x.2.2) (v.1, tanMap χ (pt χ x.2.2) v.2) (w.1, tanMap χ (pt χ x.2.2) w.2) := by
  set y := pt χ x.2.2 with hy
  have hxT : x.2.2 ∈ tg χ := hx.2.2
  have hyS : pt χ x.2.2 ∈ src (ch y) := fun j _ => mem_chart_source ℂ _
  have hφ := chg_fderiv hχ (ch_hol y) hxT hyS
  have hφx : chg χ (ch y) x = p₀ x.1 x.2.1 y := rfl
  have hD := p₀_mem x.1 x.2.1 y
  have hev := ev_chg hxT hyS
  rw [cw_clm bil_op (good E hs hχ hx) (smooth_mem (θc_smooth E hs hχ hx)),
    cwf_nat (Φ := Φc E (ch y)) (θ := θc E (ch y)) hφ.1 (by
      rw [hφx]; exact smooth_mem (Φc_smooth E hs (ch_hol y) hD)) (by
      rw [hφx]; exact smooth_mem (θc_smooth E hs (ch_hol y) hD)) ?_ ?_, hφx]
  · have h1 : ∀ v, fderiv ℝ (chg χ (ch y)) x v = (v.1, tanMap χ y v.2) := by
      intro v
      rw [hφ.2]
      refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
      have h2 : χ j (y j) = x.2.2 j := (χ j).right_inv (hxT j (mem_univ j))
      change _ = deriv (fun z => chartAt ℂ (y j) ((χ j).symm z)) (χ j (y j)) * v.2.2 j
      rw [h2]
    rw [h1, h1]
    rfl
  · filter_upwards [hev] with q hq
    change (E q.1).Φ q.2.1 (pt χ q.2.2) = (E q.1).Φ q.2.1 (pt (ch y) (chg χ (ch y) q).2.2)
    rw [hq.2.2]
  · filter_upwards [hev] with q hq
    refine ContinuousLinearMap.ext fun v => ?_
    rw [ContinuousLinearMap.comp_apply, (chg_fderiv hχ (ch_hol y) hq.1 hq.2.1).2]
    change (E q.1).θ q.2.1 (pt χ q.2.2) (tanMap χ (pt χ q.2.2) v.2) =
      (E q.1).θ q.2.1 (pt (ch y) (chg χ (ch y) q).2.2) (tanMap (ch y) (pt (ch y) (chg χ (ch y) q).2.2) _)
    rw [hq.2.2, tanMap_comp hχ (ch_hol y) (fun j _ => (χ j).map_target (hq.1 j (mem_univ j))) hq.2.1]
    congr 3
    funext j
    rw [(χ j).right_inv (hq.1 j (mem_univ j))]

end Smooth

/-- The conjugation by a unitary, as a ring homomorphism. -/
def conjR (Γ : F ≃ₗᵢ[ℂ] F) : (F →L[ℂ] F) →+* (F →L[ℂ] F) where
  toFun X := (Γ.toContinuousLinearEquiv : F →L[ℂ] F) ∘L X ∘L (Γ.symm.toContinuousLinearEquiv : F →L[ℂ] F)
  map_one' := by ext ψ; exact Γ.apply_symm_apply ψ
  map_mul' X Y := by
    ext ψ
    change Γ (X (Y (Γ.symm ψ))) = Γ (X (Γ.symm (Γ (Y (Γ.symm ψ)))))
    rw [Γ.symm_apply_apply]
  map_zero' := by ext ψ; simp
  map_add' X Y := by ext ψ; simp

theorem conjR_apply (Γ : F ≃ₗᵢ[ℂ] F) (X : F →L[ℂ] F) (ψ : F) : conjR Γ X ψ = Γ (X (Γ.symm ψ)) := rfl

theorem conjR_smul (Γ : F ≃ₗᵢ[ℂ] F) (c : ℂ) (X : F →L[ℂ] F) : conjR Γ (c • X) = c • conjR Γ X := by
  ext ψ
  simp [conjR_apply]

/-- The conjugation as a continuous linear map. -/
def conjL (Γ : F ≃ₗᵢ[ℂ] F) : (F →L[ℂ] F) →L[ℝ] (F →L[ℂ] F) :=
  ((ContinuousLinearMap.compL ℂ F F F (Γ.toContinuousLinearEquiv : F →L[ℂ] F)) ∘L
    ((ContinuousLinearMap.compL ℂ F F F).flip (Γ.symm.toContinuousLinearEquiv : F →L[ℂ] F))).restrictScalars ℝ

theorem conjL_apply (Γ : F ≃ₗᵢ[ℂ] F) (X : F →L[ℂ] F) : conjL Γ X = conjR Γ X := rfl

/-- Derivatives of functions that are periodic up to a linear map. -/
theorem fderiv_shift {V E₁ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] {f : V → E₁} (A : E₁ →L[ℝ] E₁) (d : V) (h : ∀ x, f (x + d) = A (f x)) {x : V}
    (hf : DifferentiableAt ℝ f x) (u : V) : fderiv ℝ f (x + d) u = A (fderiv ℝ f x u) := by
  have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) d
  rw [← h1]
  have h2 : (fun x => f (x + d)) = fun x => A (f x) := funext h
  rw [h2]
  exact congrArg (fun L : V →L[ℝ] E₁ => L u) (A.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

variable (hΓ : ∀ s, (E s).Γ = (E 0).Γ)

include hs hΓ in
theorem G_per (i : ι) (s : ℝ) (t : ι → ℝ) (y : κ → R.X) (v w : ℝ × Tan ι κ) :
    G E s (t + Pi.single i 1) y v w = conjR ((E 0).Γ i) (G E s t y v w) := by
  set Γ := (E 0).Γ i with hΓd
  have k1 : ∀ s t y, (E s).Φ (t + Pi.single i 1) y = conjR Γ ((E s).Φ t y) := by
    intro s t y
    ext ψ
    have h1 := ((E s).per i t y (Γ.symm ψ)).1
    rw [hΓ s, ← hΓd, Γ.apply_symm_apply] at h1
    rw [conjR_apply, h1]
  have k2 : ∀ s t y v, (E s).θ (t + Pi.single i 1) y v = conjR Γ ((E s).θ t y v) := by
    intro s t y v
    ext ψ
    have h1 := ((E s).per i t y (Γ.symm ψ)).2 v
    rw [hΓ s, ← hΓd, Γ.apply_symm_apply] at h1
    rw [conjR_apply, h1]
  set d : ℝ × Tan ι κ := (0, Pi.single i 1, 0) with hd
  have hD := p₀_mem s t y
  have hpd : p₀ s (t + Pi.single i 1) y = p₀ s t y + d := by
    simp only [p₀, hd, Prod.mk_add_mk, add_zero]
  have hΦ : ∀ x, Φc E (ch y) (x + d) = conjL Γ (Φc E (ch y) x) := by
    intro x
    rw [conjL_apply]
    change (E (x.1 + 0)).Φ (x.2.1 + Pi.single i 1) (pt (ch y) (x.2.2 + 0)) = _
    rw [add_zero, add_zero, k1]
    rfl
  have hθ : ∀ x, θc E (ch y) (x + d) = ContinuousLinearMap.compL ℝ (ℝ × Tan ι κ) (F →L[ℂ] F) (F →L[ℂ] F)
      (conjL Γ) (θc E (ch y) x) := by
    intro x
    refine ContinuousLinearMap.ext fun v => ?_
    change (E (x.1 + 0)).θ (x.2.1 + Pi.single i 1) (pt (ch y) (x.2.2 + 0))
      (tanMap (ch y) (pt (ch y) (x.2.2 + 0)) v.2) = conjL Γ _
    rw [add_zero, add_zero, k2, conjL_apply]
    rfl
  rw [G, G, cwB_apply, cwB_apply, hpd]
  refine cwf_conj (conjR Γ) ?_ (fun u => ?_) (fun u => ?_) (fun u v => ?_) v w
  · rw [hΦ, conjL_apply]
  · rw [fderiv_shift (conjL Γ) d hΦ (smooth_mem (Φc_smooth E hs (ch_hol y) hD)), conjL_apply]
  · rw [hθ]; rfl
  · rw [fderiv_shift (ContinuousLinearMap.compL ℝ (ℝ × Tan ι κ) (F →L[ℂ] F) (F →L[ℂ] F) (conjL Γ)) d hθ
      (smooth_mem (θc_smooth E hs (ch_hol y) hD))]
    rfl

theorem G_comm (s : ℝ) (t : ι → ℝ) (y : κ → R.X) (v w : ℝ × Tan ι κ) :
    (E s).Φ t y * G E s t y v w = G E s t y v w * (E s).Φ t y := by
  rw [G, cwB_apply, Φc_p₀]
  refine cwf_comm (idem_all _ _ _) (fun u => ?_) v w
  rw [θc_p₀]
  exact (E s).comp _ _ _

include hs in
/-- The curvature of the connection, in the definition of `chernAt`. -/
theorem chernAt_eq (s : ℝ) (t : ι → ℝ) (y : κ → R.X) (u v : Tan ι κ) :
    (E s).chernAt t y u v = (I / (2 * Real.pi)) • G E s t y (0, u) (0, v) := by
  have hD := p₀_mem s t y
  have h1 := smooth_mem (Φc_smooth E hs (ch_hol y) hD)
  have h2 := smooth_mem (θc_smooth E hs (ch_hol y) hD)
  have hr : HasFDerivAt (fun p : Tan ι κ => (s, p)) (ContinuousLinearMap.inr ℝ ℝ (Tan ι κ))
      (t, fun j => chartAt ℂ (y j) (y j)) := hasFDerivAt_prodMk_right _ _
  have e1 : ∀ u, fderiv ℝ ((E s).chartΦ (ch y)) (t, fun j => chartAt ℂ (y j) (y j)) u =
      fderiv ℝ (Φc E (ch y)) (p₀ s t y) (0, u) := fun u =>
    congrArg (fun L : Tan ι κ →L[ℝ] F →L[ℂ] F => L u) (HasFDerivAt.comp (g := Φc E (ch y))
      (f := fun p : Tan ι κ => (s, p)) (t, fun j => chartAt ℂ (y j) (y j)) h1.hasFDerivAt hr).fderiv
  have e2 : ∀ u v, fderiv ℝ ((E s).chartθ (ch y)) (t, fun j => chartAt ℂ (y j) (y j)) u v =
      fderiv ℝ (θc E (ch y)) (p₀ s t y) (0, u) (0, v) := by
    intro u v
    have h3 := ((HasFDerivAt.comp (g := θc E (ch y)) (f := fun p : Tan ι κ => (s, p))
      (t, fun j => chartAt ℂ (y j) (y j)) h2.hasFDerivAt hr).clm_comp
      (hasFDerivAt_const (ContinuousLinearMap.inr ℝ ℝ (Tan ι κ)) _)).fderiv
    have h4 := congrArg (fun L : Tan ι κ →L[ℝ] Tan ι κ →L[ℝ] F →L[ℂ] F => L u v) h3
    refine Eq.trans ?_ (h4.trans ?_)
    · rfl
    · simp
  rw [G, cwB_apply, cwf, Φc_p₀, θc_p₀, θc_p₀, ← e1, ← e1, ← e2, ← e2]
  have e3 : curvature ((E s).chartΦ (ch y)) (t, fun j => chartAt ℂ (y j) (y j)) u v =
      (E s).Φ t y * (fderiv ℝ ((E s).chartΦ (ch y)) (t, fun j => chartAt ℂ (y j) (y j)) u *
        fderiv ℝ ((E s).chartΦ (ch y)) (t, fun j => chartAt ℂ (y j) (y j)) v -
        fderiv ℝ ((E s).chartΦ (ch y)) (t, fun j => chartAt ℂ (y j) (y j)) v *
        fderiv ℝ ((E s).chartΦ (ch y)) (t, fun j => chartAt ℂ (y j) (y j)) u) * (E s).Φ t y := by
    rw [curvature, ← Φc_p₀ E s t y]
    rfl
  rw [← e3]
  rfl

include hs hΓ in
/-- The path of curvatures of a path of connections. -/
theorem conn_datum : ∃ D : Datum R ι κ (F →L[ℂ] F),
    (∀ s t y X, D.τ s t y X = trOn (rg ((E s).Φ t y)) X) ∧ ∀ s t y u v, D.f s t y u v = (E s).chernAt t y u v := by
  set c : ℂ := I / (2 * Real.pi) with hc
  let j₂ : Tan ι κ →ₗ[ℝ] ℝ × Tan ι κ := LinearMap.inr ℝ ℝ (Tan ι κ)
  let mc : (F →L[ℂ] F) →ₗ[ℝ] (F →L[ℂ] F) := (LinearMap.lsmul ℂ (F →L[ℂ] F) c).restrictScalars ℝ
  -- the curvature in charts
  have hF : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ x ∈ dom χ, ∀ u v : Tan ι κ,
      (fun x : ℝ × Tan ι κ => c • G E x.1 x.2.1 (pt χ x.2.2) (0, tanMap χ (pt χ x.2.2) u)
        (0, tanMap χ (pt χ x.2.2) v)) =ᶠ[𝓝 x]
      fun x => c • cw (Φc E χ) (fun q w => θc E χ q w) x (0, u) (0, v) := by
    intro χ hχ x hx u v
    filter_upwards [(dom_open χ).mem_nhds hx] with x' hx'
    rw [cw_chart E hs hχ hx']
  have hE : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ x ∈ dom χ, ∀ u : Tan ι κ,
      (fun x : ℝ × Tan ι κ => c • G E x.1 x.2.1 (pt χ x.2.2) (1, 0) (0, tanMap χ (pt χ x.2.2) u)) =ᶠ[𝓝 x]
      fun x => c • cw (Φc E χ) (fun q w => θc E χ q w) x (1, 0) (0, u) := by
    intro χ hχ x hx u
    filter_upwards [(dom_open χ).mem_nhds hx] with x' hx'
    rw [cw_chart E hs hχ hx']
    simp only [map_zero]
  have hsm : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ x ∈ dom χ, ∀ v w : ℝ × Tan ι κ,
      ContDiffAt ℝ ∞ (fun x => c • cw (Φc E χ) (fun q w => θc E χ q w) x v w) x := fun χ hχ x hx v w =>
    (smooth_cw bil_op (good E hs hχ hx) v w).const_smul c
  have hdc : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ x ∈ dom χ, ∀ v w z : ℝ × Tan ι κ,
      fderiv ℝ (fun x => c • cw (Φc E χ) (fun q w => θc E χ q w) x v w) x z =
        c • dd (fun x => cw (Φc E χ) (fun q w => θc E χ q w) x v w) z x := by
    intro χ hχ x hx v w z
    rw [fderiv_fun_const_smul (smooth_mem (smooth_cw bil_op (good E hs hχ hx) v w))]
    rfl
  refine ⟨{
    Φ := fun s t y => (E s).Φ t y
    τ := fun s t y => (trL (rg ((E s).Φ t y))).restrictScalars ℝ
    f := fun s t y => ((G E s t y).compl₁₂ j₂ j₂).compr₂ mc
    e := fun s t y => mc ∘ₗ (G E s t y (1, 0)) ∘ₗ j₂
    a := fun χ x w => cn (Φc E χ) (fun q w => θc E χ q w) x w
    cf := fun s t y u v => ?_
    ce := fun s t y u => ?_
    tr := fun s t y b x hx => trOn_comm ((E s).proj t y) ((E s).fin t y) b x hx
    per := fun i s t y => ⟨conjR ((E 0).Γ i), fun u v => ?_, fun u => ?_, fun X => ?_⟩
    fs := fun χ hχ x hx u v =>
      ((hsm χ hχ x hx (0, u) (0, v)).of_le (by simp)).congr_of_eventuallyEq (hF χ hχ x hx u v)
    es := fun χ hχ x hx u =>
      ((hsm χ hχ x hx (1, 0) (0, u)).of_le (by simp)).congr_of_eventuallyEq (hE χ hχ x hx u)
    τs := fun χ hχ x hx X hX => ?_
    τd := fun χ hχ x hx X hX hXc u => ?_
    ev := fun χ hχ x hx u v => ?_
    bi := fun χ hχ x hx u v w => ?_ }, fun s t y X => rfl, fun s t y u v => ?_⟩
  · change (E s).Φ t y * (c • G E s t y (0, u) (0, v)) = (c • G E s t y (0, u) (0, v)) * (E s).Φ t y
    rw [mul_smul_comm, smul_mul_assoc, G_comm]
  · change (E s).Φ t y * (c • G E s t y (1, 0) (0, u)) = (c • G E s t y (1, 0) (0, u)) * (E s).Φ t y
    rw [mul_smul_comm, smul_mul_assoc, G_comm]
  · change c • G E s (t + Pi.single i 1) y (0, u) (0, v) = conjR _ (c • G E s t y (0, u) (0, v))
    rw [conjR_smul, G_per E hs hΓ]
  · change c • G E s (t + Pi.single i 1) y (1, 0) (0, u) = conjR _ (c • G E s t y (1, 0) (0, u))
    rw [conjR_smul, G_per E hs hΓ]
  · refine trOn_conj ((E s).proj t y) ((E s).proj _ y) ((E 0).Γ i) (fun ψ => ?_) X _ fun ψ => ?_
    · have h1 := ((E s).per i t y ψ).1
      rwa [hΓ s] at h1
    · rw [conjR_apply, LinearIsometryEquiv.symm_apply_apply]
  · exact contDiffAt_trOn (Φ := Φc E χ) (Filter.Eventually.of_forall fun q => (E q.1).proj _ _)
      ((E x.1).fin _ _) ((Φc_smooth E hs hχ hx).of_le (by simp)) hX
  · exact fderiv_trOn (Φ := Φc E χ) (Filter.Eventually.of_forall fun q => (E q.1).proj _ _)
      ((E x.1).fin _ _) ((Φc_smooth E hs hχ hx).of_le (by simp)) hX hXc u
  · have h1 := evolution_cw bil_op (good E hs hχ hx) (1, 0) (0, u) (0, v)
    have e1 := (congrArg (fun L : ℝ × Tan ι κ →L[ℝ] F →L[ℂ] F => L (1, 0)) (hF χ hχ x hx u v).fderiv_eq).trans
      (hdc χ hχ x hx (0, u) (0, v) (1, 0))
    have e2 := (congrArg (fun L : ℝ × Tan ι κ →L[ℝ] F →L[ℂ] F => L (0, u)) (hE χ hχ x hx v).fderiv_eq).trans
      (hdc χ hχ x hx (1, 0) (0, v) (0, u))
    have e3 := (congrArg (fun L : ℝ × Tan ι κ →L[ℝ] F →L[ℂ] F => L (0, v)) (hE χ hχ x hx u).fderiv_eq).trans
      (hdc χ hχ x hx (1, 0) (0, u) (0, v))
    have f1 := (hF χ hχ x hx u v).self_of_nhds
    have f2 := (hE χ hχ x hx v).self_of_nhds
    have f3 := (hE χ hχ x hx u).self_of_nhds
    refine Eq.trans (congrArg₂ (· + ·) e1 (congrArg₂ (· - ·) (congrArg (_ * ·) f1) (congrArg (· * _) f1)))
      (Eq.trans ?_ (congrArg₂ (· - ·)
        (congrArg₂ (· + ·) e2 (congrArg₂ (· - ·) (congrArg (_ * ·) f2) (congrArg (· * _) f2)))
        (congrArg₂ (· + ·) e3 (congrArg₂ (· - ·) (congrArg (_ * ·) f3) (congrArg (· * _) f3)))).symm)
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_add]
    rw [h1]
  · have h1 := bianchi_cw bil_op (good E hs hχ hx) (0, u) (0, v) (0, w)
    have e1 : ∀ u v w, _ := fun u v w =>
      (congrArg (fun L : ℝ × Tan ι κ →L[ℝ] F →L[ℂ] F => L (0, u)) (hF χ hχ x hx v w).fderiv_eq).trans
        (hdc χ hχ x hx (0, v) (0, w) (0, u))
    have f1 := fun u v => (hF χ hχ x hx u v).self_of_nhds
    refine Eq.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (e1 u v w) (congrArg₂ (· - ·) (congrArg (_ * ·) (f1 v w)) (congrArg (· * _) (f1 v w))))
      (congrArg₂ (· + ·) (e1 v w u) (congrArg₂ (· - ·) (congrArg (_ * ·) (f1 w u)) (congrArg (· * _) (f1 w u)))))
      (congrArg₂ (· + ·) (e1 w u v) (congrArg₂ (· - ·) (congrArg (_ * ·) (f1 u v)) (congrArg (· * _) (f1 u v))))) ?_
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_add]
    rw [h1, smul_zero]
  · rw [chernAt_eq E hs]
    rfl

end Main

end ChernWeil

variable {R : RefSurface} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Invariance of the Chern character** along a smooth path of projections and connections. -/
theorem chernWeil {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (E : ℝ → CycleConn R ι κ F) (hΓ : ∀ s, (E s).Γ = (E 0).Γ)
    (hs : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) →
      ContDiffOn ℝ ∞ (fun q : ℝ × Tan ι κ => (E q.1).chartΦ χ q.2)
        (univ ×ˢ (univ ×ˢ univ.pi fun j => (χ j).target)) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × Tan ι κ => (E q.1).chartθ χ q.2)
        (univ ×ˢ (univ ×ˢ univ.pi fun j => (χ j).target)))
    (m : ℕ) (q : Fin m × Fin 2 ≃ ι ⊕ (κ × Fin 2)) : (E 0).chernInt m q = (E 1).chernInt m q := by
  obtain ⟨D, hD, hf⟩ := ChernWeil.conn_datum E hs hΓ
  have h1 : ∀ s, (E s).chernInt m q =
      (1 / (2 ^ m * m.factorial : ℂ)) * cycleInt R fun t y => D.form s t y fun i => tanBasis (q i) := by
    intro s
    rw [← ChernWeil.cycleInt_const_mul]
    simp only [CycleConn.chernInt, chernChar, ChernWeil.Datum.form, hD, hf]
    rfl
  rw [h1, h1, D.path ChernWeil.bil_op q 0 1]

/-- **Scalar forms.** Two periodic closed two-forms `Θ`, `Θ'` that differ by the exterior derivative of a
periodic one-form have the same integrals of all powers. -/
theorem scalar_stokes (Θ Θ' : (ι → ℝ) → (κ → R.X) → Tan ι κ →L[ℝ] Tan ι κ →L[ℝ] ℝ)
    (l : (ι → ℝ) → (κ → R.X) → Tan ι κ →L[ℝ] ℝ)
    (hp : ∀ i t y, Θ (t + Pi.single i 1) y = Θ t y ∧ l (t + Pi.single i 1) y = l t y)
    (ha : ∀ t y u v, Θ t y u v = -Θ t y v u)
    (hs : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) →
      let Θχ : Tan ι κ → Tan ι κ →L[ℝ] Tan ι κ →L[ℝ] ℝ := fun p =>
        (Θ p.1 fun j => (χ j).symm (p.2 j)).bilinearComp (tanMap χ fun j => (χ j).symm (p.2 j))
          (tanMap χ fun j => (χ j).symm (p.2 j))
      let lχ : Tan ι κ → Tan ι κ →L[ℝ] ℝ := fun p =>
        (l p.1 fun j => (χ j).symm (p.2 j)).comp (tanMap χ fun j => (χ j).symm (p.2 j))
      ContDiffOn ℝ ∞ Θχ (univ ×ˢ univ.pi fun j => (χ j).target) ∧
      ContDiffOn ℝ ∞ lχ (univ ×ˢ univ.pi fun j => (χ j).target) ∧
      ∀ p ∈ (univ : Set (ι → ℝ)) ×ˢ (univ.pi fun j => (χ j).target), ∀ u v w,
        fderiv ℝ Θχ p u v w + fderiv ℝ Θχ p v w u + fderiv ℝ Θχ p w u v = 0 ∧
        Θ' p.1 (fun j => (χ j).symm (p.2 j)) (tanMap χ (fun j => (χ j).symm (p.2 j)) u)
          (tanMap χ (fun j => (χ j).symm (p.2 j)) v) = Θχ p u v + fderiv ℝ lχ p u v - fderiv ℝ lχ p v u)
    (m : ℕ) (q : Fin m × Fin 2 ≃ ι ⊕ (κ × Fin 2)) :
    cycleInt R (fun t y => ((expForm m fun i i' => Θ' t y (tanBasis (q i)) (tanBasis (q i')) : ℝ) : ℂ)) =
      cycleInt R (fun t y => ((expForm m fun i i' => Θ t y (tanBasis (q i)) (tanBasis (q i')) : ℝ) : ℂ)) := by
  obtain ⟨D, hD, hf⟩ := ChernWeil.scalar_datum Θ Θ' l hp hs
  have h1 : ∀ s, cycleInt R (fun t y => D.form s t y fun i => tanBasis (q i)) =
      cycleInt R fun t y => ∑ σ : Equiv.Perm (Fin m × Fin 2), ChernWeil.sg σ * (List.ofFn (ChernWeil.prs (fun i j =>
        ((Θ t y (tanBasis (q i)) (tanBasis (q j)) + s * (Θ' t y (tanBasis (q i)) (tanBasis (q j)) -
          Θ t y (tanBasis (q i)) (tanBasis (q j))) : ℝ) : ℂ)) σ)).prod := by
    intro s
    simp only [ChernWeil.Datum.form, hD, hf, LinearMap.id_apply]
  have h2 := D.path ChernWeil.bil_complex q 1 0
  rw [h1, h1] at h2
  simp only [ChernWeil.expForm_eq, ChernWeil.cycleInt_const_mul]
  congr 1
  simpa using h2

end LaughlinBerry
