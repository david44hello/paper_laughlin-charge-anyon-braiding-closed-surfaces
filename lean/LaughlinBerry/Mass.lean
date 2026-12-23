-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Response

@[expose] public section

/-!
# The mass of a collision

`pinCurv Z ζ` is the normalized trace curvature `(i / 2πr) tr F` for one pin that moves in a chart, with the
other pins at `Z`.

* `singlePin`: it does not depend on `Z` as long as `Z` is remote.
* `contraction`: the removal of one electron at a remote point `c`, which adds three pins at `c`, changes
  the integral over a disc by a rapidly small amount.
* `exact_count`: over the whole surface the change is exactly one.
* `collision_mass`: a second pin in the disc adds `1/3`.
* `exists_occupied`: a place for the removed electron outside of a set of small physical area.

The lemmas are in the namespace `Mass`, in this order:

1. *Projections.* A smooth family of projections `Φ ζ` with `Φ ∂̄Φ = ∂̄Φ` has a holomorphic frame, given by the
   oblique projections along the kernel of `Φ ζ₀` (`HolFam.exists_frame`). So its derivative is Lipschitz
   (`HolFam.lipschitz`). If `T` maps the ranges of `Φ` isomorphically to those of `Ψ`, the difference of the two
   curvatures is the Laplacian of `log det (T* T)` (`curv_diff`); at a simple zero of `T` the logarithm of the
   determinant is `2 r log |ζ - ζ₀|` up to a smooth function (`HolFam.singular`).
2. *Test functions.* The trace form is closed (`cur_closed`). So a motion changes the integral of the
   curvature against a test function only through the mixed components (`stokes_change`). With the Lipschitz
   bounds this gives bounds at every point (`exists_spectator`, `exists_laplacian_small`).
3. *The ground spaces.* One more pin is one more linear condition on the states (`ground_add_one`,
   `ground_add_two`), so the ground projections form a holomorphic family in the position of a pin, also
   through collisions (`fam_hol`).
4. *Rapidly small quantities* (`Small`). Remote pins do not change the curvature (`pins_remote`); a pin that
   moves inside of a disc does not change its integral (`inside_small`); the removal of an electron at an
   occupied remote point does not change it (`contraction_small`), and neither does the exchange of one electron
   for any three remote pins (`three_remote`).
5. *The count* (`count_local`, `count_global`, `count_disc`), and *the mass* (`collision_small`). Three pins at
   one point have the mass one, and the masses of pins add up, because the second difference of the curvature
   in the positions of two separated pins is rapidly small at every point.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace Laplacian
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

/-- The normalized trace curvature for one moving pin, as a density in the chart `χ`. -/
def LineData.pinCurv {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    (M : LineData X) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F) (N : ℕ) (a : closedForms X) (r : ℕ) (χ : OpenPartialHomeomorph X ℂ)
    (Z : X →₀ ℕ) (ζ : ℂ) : ℝ :=
  (M.tr W a (Finsupp.single (χ.symm ζ) 1 + Z) N
    (chern (fun ζ => M.P W a (Finsupp.single (χ.symm ζ) 1 + Z) N) ζ 1 I)).re / r

/-- A property of the sectors `(N, k)` and `(N - 1, k + 3)` for all large `L`; the parameter `N` is the
number of electrons in the second one. -/
def EventuallyPair (R : RefSurface) (A : ℝ) (k : ℕ)
    (p : ∀ (M : MagLine R A) (N : ℕ) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (_ : FockRep M.Space F) (_ : closedForms R.X), Prop) : Prop :=
  ∃ L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled (N + 1) k →
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      (W : FockRep M.Space F) (a : closedForms R.X), p M N F W a

namespace Mass

/-! ### The logarithm of the determinant -/

section Det

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The trace as a continuous linear functional. -/
def tr (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :
    (E →L[ℂ] E) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℂ E) ∘ₗ (ContinuousLinearMap.coeLM ℂ : (E →L[ℂ] E) →ₗ[ℂ] (E →ₗ[ℂ] E)))

theorem tr_apply (X : E →L[ℂ] E) : tr E X = LinearMap.trace ℂ E (X : E →ₗ[ℂ] E) := rfl

theorem tr_comm (X Y : E →L[ℂ] E) : tr E (X * Y) = tr E (Y * X) := by
  rw [tr_apply, tr_apply]
  exact LinearMap.trace_mul_comm ℂ (X : E →ₗ[ℂ] E) (Y : E →ₗ[ℂ] E)

theorem tr_onb {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E) (X : E →L[ℂ] E) :
    tr E X = ∑ i, ⟪b i, X (b i)⟫_ℂ := by
  rw [tr_apply, LinearMap.trace_eq_sum_inner _ b]
  rfl

/-- The determinant. -/
def dt (X : E →L[ℂ] E) : ℂ := LinearMap.det (X : E →ₗ[ℂ] E)

theorem dt_mul (X Y : E →L[ℂ] E) : dt (X * Y) = dt X * dt Y :=
  LinearMap.det_comp (X : E →ₗ[ℂ] E) (Y : E →ₗ[ℂ] E)

theorem dt_one : dt (1 : E →L[ℂ] E) = 1 := LinearMap.det_id

theorem dt_ne_zero {X : E →L[ℂ] E} (h : IsUnit X) : dt X ≠ 0 := by
  obtain ⟨u, rfl⟩ := h
  intro h0
  have h1 := dt_mul (u : E →L[ℂ] E) (↑u⁻¹)
  rw [Units.mul_inv, dt_one, h0, zero_mul] at h1
  exact one_ne_zero h1

theorem isUnit_of_injective {X : E →L[ℂ] E} (h : ∀ x, X x = 0 → x = 0) : IsUnit X := by
  have h1 : Function.Injective (X : E →ₗ[ℂ] E) := (injective_iff_map_eq_zero _).2 h
  have h2 : LinearMap.ker (X : E →ₗ[ℂ] E) = ⊥ := LinearMap.ker_eq_bot.2 h1
  let e := LinearEquiv.ofInjectiveEndo (X : E →ₗ[ℂ] E) h1
  let e' := e.toContinuousLinearEquiv
  have h3 : (e' : E →L[ℂ] E) = X := by
    ext x
    rfl
  exact ⟨ContinuousLinearEquiv.toUnit e', h3⟩

theorem dt_contDiff : ContDiff ℝ ∞ (dt : (E →L[ℂ] E) → ℂ) := by
  let b := (stdOrthonormalBasis ℂ E).toBasis
  have h1 : (dt : (E →L[ℂ] E) → ℂ) = fun X => ∑ σ : Equiv.Perm (Fin (Module.finrank ℂ E)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, b.repr (X (b i)) (σ i) := by
    funext X
    rw [dt, ← LinearMap.det_toMatrix b, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [LinearMap.toMatrix_apply]
    rfl
  rw [h1]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  have h2 : (fun X : E →L[ℂ] E => b.repr (X (b i)) (σ i)) =
      fun X => ⟪(stdOrthonormalBasis ℂ E) (σ i), X (b i)⟫_ℂ := by
    funext X
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  rw [h2]
  exact contDiff_const.inner ℂ ((ContinuousLinearMap.apply ℂ E (b i)).restrictScalars ℝ).contDiff

theorem dt_deriv_one (Y : E →L[ℂ] E) : fderiv ℝ (dt : (E →L[ℂ] E) → ℂ) 1 Y = tr E Y := by
  have h1 : HasFDerivAt (dt : (E →L[ℂ] E) → ℂ) (fderiv ℝ dt 1) (1 : E →L[ℂ] E) :=
    (dt_contDiff.differentiable (by simp) 1).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (1 : E →L[ℂ] E) + t • Y) Y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add (1 : E →L[ℂ] E)
  have h3 : HasDerivAt (fun t : ℝ => dt ((1 : E →L[ℂ] E) + t • Y)) (fderiv ℝ dt 1 Y) 0 := by
    have h1' : HasFDerivAt (dt : (E →L[ℂ] E) → ℂ) (fderiv ℝ dt 1) ((1 : E →L[ℂ] E) + (0 : ℝ) • Y) := by
      simpa using h1
    exact h1'.comp_hasDerivAt (0 : ℝ) h2
  let b := (stdOrthonormalBasis ℂ E).toBasis
  let Q := LinearMap.toMatrix b b (Y : E →ₗ[ℂ] E)
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℂ, ∀ t : ℂ, dt ((1 : E →L[ℂ] E) + t • Y) = 1 + tr E Y * t + p.eval t * t ^ 2 := by
    refine ⟨(Matrix.det (1 + (Polynomial.X : Polynomial ℂ) • Q.map Polynomial.C)).divX.divX, fun t => ?_⟩
    have h4 := Matrix.det_one_add_smul t Q
    have h5 : dt ((1 : E →L[ℂ] E) + t • Y) = Matrix.det (1 + t • Q) := by
      rw [dt, ← LinearMap.det_toMatrix b]
      congr 1
      have h6 : (((1 : E →L[ℂ] E) + t • Y : E →L[ℂ] E) : E →ₗ[ℂ] E) = LinearMap.id + t • (Y : E →ₗ[ℂ] E) := rfl
      rw [h6, map_add, map_smul, LinearMap.toMatrix_id]
    rw [h5, h4, tr_apply, LinearMap.trace_eq_matrix_trace ℂ b]
  have h4 : HasDerivAt (fun t : ℝ => dt ((1 : E →L[ℂ] E) + t • Y)) (tr E Y) 0 := by
    have h5 : HasDerivAt (fun t : ℂ => 1 + tr E Y * t + p.eval t * t ^ 2) (tr E Y) 0 := by
      have h6 := (((hasDerivAt_id (0 : ℂ)).const_mul (tr E Y)).const_add 1).add
        ((p.hasDerivAt 0).mul ((hasDerivAt_id (0 : ℂ)).pow 2))
      exact HasDerivAt.congr_deriv (f := fun t : ℂ => 1 + tr E Y * t + p.eval t * t ^ 2) h6 (by simp)
    have h7 := h5.comp_ofReal
    refine h7.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    have h8 := hp t
    simpa using h8
  exact h3.unique h4

/-- The logarithm of the modulus of the determinant. -/
def ld (X : E →L[ℂ] E) : ℝ := Real.log ‖dt X‖

theorem ld_mul {X Y : E →L[ℂ] E} (hX : IsUnit X) (hY : IsUnit Y) : ld (X * Y) = ld X + ld Y := by
  rw [ld, dt_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (dt_ne_zero hX)) (norm_ne_zero_iff.2 (dt_ne_zero hY))]
  rfl

theorem ld_one : ld (1 : E →L[ℂ] E) = 0 := by simp [ld, dt_one]

theorem ld_contDiffAt {X : E →L[ℂ] E} (hX : IsUnit X) : ContDiffAt ℝ ∞ (ld : (E →L[ℂ] E) → ℝ) X :=
  (dt_contDiff.contDiffAt.norm ℝ (dt_ne_zero hX)).log (norm_ne_zero_iff.2 (dt_ne_zero hX))

/-- **Jacobi's formula.** -/
theorem ld_deriv {X : E →L[ℂ] E} (hX : IsUnit X) (Y : E →L[ℂ] E) :
    fderiv ℝ (ld : (E →L[ℂ] E) → ℝ) X Y = (tr E (Ring.inverse X * Y)).re := by
  have h1 : ∀ Y : E →L[ℂ] E, fderiv ℝ (ld : (E →L[ℂ] E) → ℝ) 1 Y = (tr E Y).re := by
    intro Y
    have ha : HasFDerivAt (dt : (E →L[ℂ] E) → ℂ) (fderiv ℝ dt 1) (1 : E →L[ℂ] E) :=
      (dt_contDiff.differentiable (by simp) 1).hasFDerivAt
    have hb : HasDerivAt (fun t : ℝ => dt ((1 : E →L[ℂ] E) + t • Y)) (tr E Y) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => (1 : E →L[ℂ] E) + t • Y) Y 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add (1 : E →L[ℂ] E)
      have h1' : HasFDerivAt (dt : (E →L[ℂ] E) → ℂ) (fderiv ℝ dt 1) ((1 : E →L[ℂ] E) + (0 : ℝ) • Y) := by
        simpa using ha
      have h3 := h1'.comp_hasDerivAt (0 : ℝ) h2
      rwa [dt_deriv_one] at h3
    have hc : HasDerivAt (fun t : ℝ => ld ((1 : E →L[ℂ] E) + t • Y)) (fderiv ℝ ld 1 Y) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => (1 : E →L[ℂ] E) + t • Y) Y 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add (1 : E →L[ℂ] E)
      have h1' : HasFDerivAt (ld : (E →L[ℂ] E) → ℝ) (fderiv ℝ ld 1) ((1 : E →L[ℂ] E) + (0 : ℝ) • Y) := by
        simpa using ((ld_contDiffAt isUnit_one).differentiableAt (by simp)).hasFDerivAt
      exact h1'.comp_hasDerivAt (0 : ℝ) h2
    have hd : HasDerivAt (fun t : ℝ => ld ((1 : E →L[ℂ] E) + t • Y)) (tr E Y).re 0 := by
      have h0 : dt ((1 : E →L[ℂ] E) + (0 : ℝ) • Y) = 1 := by simp [dt_one]
      have h2 : HasDerivAt (fun t : ℝ => ‖dt ((1 : E →L[ℂ] E) + t • Y)‖ ^ 2) (2 * (tr E Y).re) 0 := by
        have h3 := hb.norm_sq
        rw [h0] at h3
        convert h3 using 1
        simp [Complex.inner]
      have h4 := (h2.log (by rw [h0]; simp)).const_mul (1 / 2)
      rw [h0] at h4
      have h5 : (fun t : ℝ => ld ((1 : E →L[ℂ] E) + t • Y)) =
          fun t : ℝ => (1 / 2) * Real.log (‖dt ((1 : E →L[ℂ] E) + t • Y)‖ ^ 2) := by
        funext t
        rw [ld, Real.log_pow]
        push_cast
        ring
      rw [h5]
      convert h4 using 1
      simp
    exact hc.unique hd
  obtain ⟨u, rfl⟩ := hX
  rw [Ring.inverse_unit]
  have h2 : (ld : (E →L[ℂ] E) → ℝ) =ᶠ[𝓝 (u : E →L[ℂ] E)] fun Z => ld (u : E →L[ℂ] E) + ld ((↑u⁻¹ : E →L[ℂ] E) * Z) := by
    have h3 : ∀ᶠ Z in 𝓝 (u : E →L[ℂ] E), IsUnit Z := Units.nhds u
    filter_upwards [h3] with Z hZ
    rw [← ld_mul u.isUnit (u⁻¹.isUnit.mul hZ), ← mul_assoc, Units.mul_inv, one_mul]
  rw [h2.fderiv_eq]
  have h4 : HasFDerivAt (fun Z : E →L[ℂ] E => (↑u⁻¹ : E →L[ℂ] E) * Z)
      (ContinuousLinearMap.mul ℝ (E →L[ℂ] E) ↑u⁻¹) (u : E →L[ℂ] E) :=
    (ContinuousLinearMap.mul ℝ (E →L[ℂ] E) ↑u⁻¹).hasFDerivAt
  have h5 : HasFDerivAt (ld : (E →L[ℂ] E) → ℝ) (fderiv ℝ ld 1) ((↑u⁻¹ : E →L[ℂ] E) * u) := by
    rw [Units.inv_mul]
    exact ((ld_contDiffAt isUnit_one).differentiableAt (by simp)).hasFDerivAt
  have h6 := (h5.comp (u : E →L[ℂ] E) h4).const_add (ld (u : E →L[ℂ] E))
  have h7 : fderiv ℝ (fun Z => ld (u : E →L[ℂ] E) + ld ((↑u⁻¹ : E →L[ℂ] E) * Z)) (u : E →L[ℂ] E) = _ := h6.fderiv
  rw [h7]
  change fderiv ℝ ld 1 ((↑u⁻¹ : E →L[ℂ] E) * Y) = _
  exact h1 _

end Det

end Mass

namespace Mass

/-! ### Holomorphic families of projections -/

section Proj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `2 ∂̄ Φ`. -/
def dbarOp (Φ : ℂ → E →L[ℂ] E) (ζ : ℂ) : E →L[ℂ] E := fderiv ℝ Φ ζ 1 + I • fderiv ℝ Φ ζ I

/-- A smooth family of orthogonal projections whose ranges form a holomorphic family: the derivative `∂̄`
of a section of the ranges is again a section. -/
structure HolFam (Φ : ℂ → E →L[ℂ] E) (Ω : Set ℂ) : Prop where
  isOpen : IsOpen Ω
  smooth : ContDiffOn ℝ ∞ Φ Ω
  proj : ∀ ζ ∈ Ω, IsStarProjection (Φ ζ)
  hol : ∀ ζ ∈ Ω, Φ ζ * dbarOp Φ ζ = dbarOp Φ ζ

theorem HolFam.mono {Φ : ℂ → E →L[ℂ] E} {Ω Ω' : Set ℂ} (h : HolFam Φ Ω) (h' : IsOpen Ω') (hs : Ω' ⊆ Ω) :
    HolFam Φ Ω' :=
  ⟨h', h.smooth.mono hs, fun ζ hζ => h.proj ζ (hs hζ), fun ζ hζ => h.hol ζ (hs hζ)⟩

theorem HolFam.contDiffAt {Φ : ℂ → E →L[ℂ] E} {Ω : Set ℂ} (h : HolFam Φ Ω) {ζ : ℂ} (hζ : ζ ∈ Ω) :
    ContDiffAt ℝ ∞ Φ ζ := h.smooth.contDiffAt (h.isOpen.mem_nhds hζ)

theorem HolFam.diffAt {Φ : ℂ → E →L[ℂ] E} {Ω : Set ℂ} (h : HolFam Φ Ω) {ζ : ℂ} (hζ : ζ ∈ Ω) :
    DifferentiableAt ℝ Φ ζ := (h.contDiffAt hζ).differentiableAt (by simp)

theorem fderiv_mul_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {S T : V → E →L[ℂ] E} {x : V}
    (hS : DifferentiableAt ℝ S x) (hT : DifferentiableAt ℝ T x) (v : V) :
    fderiv ℝ (fun y => S y * T y) x v = S x * fderiv ℝ T x v + fderiv ℝ S x v * T x := by
  have h := (ContinuousLinearMap.mul ℝ (E →L[ℂ] E)).hasFDerivAt_of_bilinear hS.hasFDerivAt hT.hasFDerivAt
  have h' : fderiv ℝ (fun y => S y * T y) x = _ := h.fderiv
  rw [h']
  rfl

/-- The derivative of a family of projections. -/
theorem proj_deriv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : V → E →L[ℂ] E} {x : V}
    (hd : DifferentiableAt ℝ Φ x) (hp : ∀ᶠ y in 𝓝 x, IsStarProjection (Φ y)) (v : V) :
    fderiv ℝ Φ x v = Φ x * fderiv ℝ Φ x v + fderiv ℝ Φ x v * Φ x ∧ star (fderiv ℝ Φ x v) = fderiv ℝ Φ x v ∧
      Φ x * fderiv ℝ Φ x v * Φ x = 0 := by
  have h1 : fderiv ℝ Φ x v = Φ x * fderiv ℝ Φ x v + fderiv ℝ Φ x v * Φ x := by
    rw [← fderiv_mul_apply hd hd]
    have : Φ =ᶠ[𝓝 x] fun y => Φ y * Φ y := by
      filter_upwards [hp] with y hy
      exact hy.isIdempotentElem.eq.symm
    rw [← this.fderiv_eq]
  have h2 : star (fderiv ℝ Φ x v) = fderiv ℝ Φ x v := by
    have h3 : Φ =ᶠ[𝓝 x] fun y => star (Φ y) := by
      filter_upwards [hp] with y hy
      exact hy.isSelfAdjoint.star_eq.symm
    have h4 : HasFDerivAt (fun y => star (Φ y)) (((starL' ℝ : (E →L[ℂ] E) ≃L[ℝ] (E →L[ℂ] E)) :
        (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E)).comp (fderiv ℝ Φ x)) x := hd.hasFDerivAt.star
    conv_rhs => rw [h3.fderiv_eq, h4.fderiv]
    rfl
  refine ⟨h1, h2, ?_⟩
  have h5 := hp.self_of_nhds.isIdempotentElem.eq
  have h6 : Φ x * fderiv ℝ Φ x v * Φ x = Φ x * (Φ x * fderiv ℝ Φ x v + fderiv ℝ Φ x v * Φ x) * Φ x := by
    rw [← h1]
  have h7 : Φ x * (Φ x * fderiv ℝ Φ x v + fderiv ℝ Φ x v * Φ x) * Φ x =
      (Φ x * Φ x) * fderiv ℝ Φ x v * Φ x + Φ x * fderiv ℝ Φ x v * (Φ x * Φ x) := by noncomm_ring
  rw [h7, h5] at h6
  exact left_eq_add.1 h6

theorem hasDerivAt_of_real {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] {s : ℂ → G} {ζ : ℂ}
    (h : DifferentiableAt ℝ s ζ) (h' : fderiv ℝ s ζ 1 + I • fderiv ℝ s ζ I = 0) :
    HasDerivAt s (fderiv ℝ s ζ 1) ζ := by
  have h1 : fderiv ℝ s ζ I = I • fderiv ℝ s ζ 1 := by
    have h2 : I • (fderiv ℝ s ζ 1 + I • fderiv ℝ s ζ I) = 0 := by rw [h', smul_zero]
    rw [smul_add, smul_smul, I_mul_I, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h2
    exact h2.symm
  have h3 : ∀ v : ℂ, fderiv ℝ s ζ v = v • fderiv ℝ s ζ 1 := by
    intro v
    have h4 : v = v.re • (1 : ℂ) + v.im • I := by
      simp [Complex.re_add_im]
    conv_lhs => rw [h4, map_add, map_smul, map_smul, h1]
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  rw [hasDerivAt_iff_isLittleO]
  have h5 := h.hasFDerivAt.isLittleO
  refine h5.congr_left fun y => ?_
  rw [h3]

/-- **The oblique projections**: near `ζ₀` the projection to the range of `Φ ζ` along the kernel of `Φ ζ₀` is
holomorphic in `ζ`. -/
theorem HolFam.exists_frame {Φ : ℂ → E →L[ℂ] E} {Ω U : Set ℂ} (h : HolFam Φ Ω) (hU : IsOpen U)
    (hUΩ : U ⊆ Ω) {ζ₀ : ℂ} (h0 : ζ₀ ∈ U) (hn : ∀ ζ ∈ U, ‖Φ ζ - Φ ζ₀‖ ≤ 1 / 4) :
    ∃ s : ℂ → E →L[ℂ] E, DifferentiableOn ℂ s U ∧ s ζ₀ = Φ ζ₀ ∧ ∀ ζ ∈ U, Φ ζ₀ * s ζ = Φ ζ₀ ∧
      s ζ * Φ ζ₀ = s ζ ∧ Φ ζ * s ζ = s ζ ∧ s ζ * Φ ζ = Φ ζ ∧ ‖s ζ‖ ≤ 2 := by
  have p0 := h.proj ζ₀ (hUΩ h0)
  have i0 : Φ ζ₀ * Φ ζ₀ = Φ ζ₀ := p0.isIdempotentElem.eq
  have n0 : ‖Φ ζ₀‖ ≤ 1 := p0.norm_le
  set K : ℂ → E →L[ℂ] E := fun ζ => Φ ζ₀ * Φ ζ * Φ ζ₀ + (1 - Φ ζ₀) with hK
  have hKu : ∀ ζ ∈ U, IsUnit (K ζ) := by
    intro ζ hζ
    have h1 : K ζ = 1 - Φ ζ₀ * (Φ ζ₀ - Φ ζ) * Φ ζ₀ := by
      have : Φ ζ₀ * (Φ ζ₀ - Φ ζ) * Φ ζ₀ = Φ ζ₀ * Φ ζ₀ * Φ ζ₀ - Φ ζ₀ * Φ ζ * Φ ζ₀ := by noncomm_ring
      rw [this, i0, i0]
      simp only [hK]
      abel
    rw [h1]
    refine isUnit_one_sub_of_norm_lt_one ?_
    calc ‖Φ ζ₀ * (Φ ζ₀ - Φ ζ) * Φ ζ₀‖ ≤ ‖Φ ζ₀‖ * ‖Φ ζ₀ - Φ ζ‖ * ‖Φ ζ₀‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * (1 / 4) * 1 := by
          have := hn ζ hζ
          rw [norm_sub_rev] at this
          gcongr
      _ < 1 := by norm_num
  set s : ℂ → E →L[ℂ] E := fun ζ => Φ ζ * Ring.inverse (K ζ) * Φ ζ₀ with hs
  have hinj : ∀ ζ ∈ U, ∀ T : E →L[ℂ] E, Φ ζ * T = T → Φ ζ₀ * T = 0 → T = 0 := by
    intro ζ hζ T h1 h2
    have h3 : T = (Φ ζ - Φ ζ₀) * T := by rw [sub_mul, h1, h2, sub_zero]
    have h4 : ‖T‖ ≤ 1 / 4 * ‖T‖ := by
      calc ‖T‖ = ‖(Φ ζ - Φ ζ₀) * T‖ := by rw [← h3]
        _ ≤ ‖Φ ζ - Φ ζ₀‖ * ‖T‖ := norm_mul_le _ _
        _ ≤ 1 / 4 * ‖T‖ := by gcongr; exact hn ζ hζ
    have h5 : ‖T‖ = 0 := by nlinarith [norm_nonneg T]
    exact norm_eq_zero.1 h5
  have r1 : ∀ ζ ∈ U, Φ ζ₀ * s ζ = Φ ζ₀ := by
    intro ζ hζ
    have c1 : Commute (Φ ζ₀) (K ζ) := by
      change Φ ζ₀ * K ζ = K ζ * Φ ζ₀
      have a1 : Φ ζ₀ * K ζ = (Φ ζ₀ * Φ ζ₀) * Φ ζ * Φ ζ₀ + (Φ ζ₀ - Φ ζ₀ * Φ ζ₀) := by rw [hK]; noncomm_ring
      have a2 : K ζ * Φ ζ₀ = Φ ζ₀ * Φ ζ * (Φ ζ₀ * Φ ζ₀) + (Φ ζ₀ - Φ ζ₀ * Φ ζ₀) := by rw [hK]; noncomm_ring
      rw [a1, a2, i0]
    have c2 : Φ ζ₀ * Ring.inverse (K ζ) = Ring.inverse (K ζ) * Φ ζ₀ := by
      obtain ⟨u, hu⟩ := hKu ζ hζ
      rw [← hu, Ring.inverse_unit]
      rw [← hu] at c1
      exact (c1.units_inv_right).eq
    have a3 : K ζ * Φ ζ₀ = Φ ζ₀ * Φ ζ * Φ ζ₀ := by
      have a2 : K ζ * Φ ζ₀ = Φ ζ₀ * Φ ζ * (Φ ζ₀ * Φ ζ₀) + (Φ ζ₀ - Φ ζ₀ * Φ ζ₀) := by rw [hK]; noncomm_ring
      rw [a2, i0, sub_self, add_zero]
    calc Φ ζ₀ * s ζ = Φ ζ₀ * Φ ζ * (Ring.inverse (K ζ) * Φ ζ₀) := by rw [hs]; noncomm_ring
      _ = Φ ζ₀ * Φ ζ * (Ring.inverse (K ζ) * (Φ ζ₀ * Φ ζ₀)) := by rw [i0]
      _ = Φ ζ₀ * Φ ζ * ((Ring.inverse (K ζ) * Φ ζ₀) * Φ ζ₀) := by noncomm_ring
      _ = Φ ζ₀ * Φ ζ * ((Φ ζ₀ * Ring.inverse (K ζ)) * Φ ζ₀) := by rw [c2]
      _ = (Φ ζ₀ * Φ ζ * Φ ζ₀) * (Ring.inverse (K ζ) * Φ ζ₀) := by noncomm_ring
      _ = K ζ * Φ ζ₀ * (Ring.inverse (K ζ) * Φ ζ₀) := by rw [a3]
      _ = K ζ * (Φ ζ₀ * Ring.inverse (K ζ)) * Φ ζ₀ := by noncomm_ring
      _ = (K ζ * Ring.inverse (K ζ)) * (Φ ζ₀ * Φ ζ₀) := by rw [c2]; noncomm_ring
      _ = Φ ζ₀ := by rw [Ring.mul_inverse_cancel _ (hKu ζ hζ), one_mul, i0]
  have r2 : ∀ ζ, s ζ * Φ ζ₀ = s ζ := fun ζ => by rw [hs]; simp only [mul_assoc, i0]
  have r3 : ∀ ζ ∈ U, Φ ζ * s ζ = s ζ := fun ζ hζ => by
    have := (h.proj ζ (hUΩ hζ)).isIdempotentElem.eq
    rw [hs]
    simp only [← mul_assoc, this]
  have r4 : ∀ ζ ∈ U, s ζ * Φ ζ = Φ ζ := fun ζ hζ => by
    refine sub_eq_zero.1 (hinj ζ hζ _ ?_ ?_)
    · rw [mul_sub, ← mul_assoc, r3 ζ hζ, (h.proj ζ (hUΩ hζ)).isIdempotentElem.eq]
    · rw [mul_sub, ← mul_assoc, r1 ζ hζ, sub_self]
  have hKd : ∀ ζ ∈ U, DifferentiableAt ℝ K ζ := fun ζ hζ =>
    (((differentiableAt_const _).mul (h.diffAt (hUΩ hζ))).mul (differentiableAt_const _)).add
      (differentiableAt_const _)
  have hsd : ∀ ζ ∈ U, DifferentiableAt ℝ s ζ := fun ζ hζ => by
    have h1 : DifferentiableAt ℝ (fun ζ => Ring.inverse (K ζ)) ζ := by
      obtain ⟨u, hu⟩ := hKu ζ hζ
      have h2 : DifferentiableAt ℝ (Ring.inverse : (E →L[ℂ] E) → (E →L[ℂ] E)) (K ζ) :=
        hu ▸ (hasFDerivAt_ringInverse (𝕜 := ℝ) u).differentiableAt
      exact h2.comp ζ (hKd ζ hζ)
    exact ((h.diffAt (hUΩ hζ)).mul h1).mul (differentiableAt_const _)
  refine ⟨s, fun ζ hζ => ?_, ?_, fun ζ hζ => ⟨r1 ζ hζ, r2 ζ, r3 ζ hζ, r4 ζ hζ, ?_⟩⟩
  · refine (hasDerivAt_of_real (hsd ζ hζ) (hinj ζ hζ _ ?_ ?_)).differentiableAt.differentiableWithinAt
    · set y := fderiv ℝ s ζ 1 + I • fderiv ℝ s ζ I with hy
      have e1 : ∀ v, fderiv ℝ s ζ v = Φ ζ * fderiv ℝ s ζ v + fderiv ℝ Φ ζ v * s ζ := fun v => by
        rw [← fderiv_mul_apply (h.diffAt (hUΩ hζ)) (hsd ζ hζ)]
        have : s =ᶠ[𝓝 ζ] fun y => Φ y * s y := by
          filter_upwards [hU.mem_nhds hζ] with y hy
          exact (r3 y hy).symm
        rw [← this.fderiv_eq]
      have e2 : y = Φ ζ * y + dbarOp Φ ζ * s ζ := by
        have : Φ ζ * y + dbarOp Φ ζ * s ζ = (Φ ζ * fderiv ℝ s ζ 1 + fderiv ℝ Φ ζ 1 * s ζ) +
            I • (Φ ζ * fderiv ℝ s ζ I + fderiv ℝ Φ ζ I * s ζ) := by
          rw [hy, dbarOp, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]
          abel
        rw [this, ← e1, ← e1]
      have e3 : Φ ζ * (dbarOp Φ ζ * s ζ) = dbarOp Φ ζ * s ζ := by
        rw [← mul_assoc, h.hol ζ (hUΩ hζ)]
      have e4 : Φ ζ * y = Φ ζ * y + dbarOp Φ ζ * s ζ := by
        conv_lhs => rw [e2, mul_add, e3, ← mul_assoc, (h.proj ζ (hUΩ hζ)).isIdempotentElem.eq]
      rw [e4, ← e2]
    · have e1 : ∀ v, Φ ζ₀ * fderiv ℝ s ζ v = 0 := fun v => by
        have h1 := fderiv_mul_apply (differentiableAt_const (Φ ζ₀)) (hsd ζ hζ) v
        have h2 : (fun y => Φ ζ₀ * s y) =ᶠ[𝓝 ζ] fun _ => Φ ζ₀ := by
          filter_upwards [hU.mem_nhds hζ] with y hy
          exact r1 y hy
        rw [h2.fderiv_eq] at h1
        simpa using h1.symm
      rw [mul_add, mul_smul_comm, e1, e1, smul_zero, add_zero]
  · rw [← r2 ζ₀, r4 ζ₀ h0]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    have h1 : Φ ζ₀ (s ζ x) = Φ ζ₀ x := congrArg (fun T : E →L[ℂ] E => T x) (r1 ζ hζ)
    have h2 : Φ ζ (s ζ x) = s ζ x := congrArg (fun T : E →L[ℂ] E => T x) (r3 ζ hζ)
    have h3 : s ζ x = Φ ζ₀ x + (Φ ζ - Φ ζ₀) (s ζ x) := by
      rw [sub_apply, h1, h2]; abel
    have h4 : ‖s ζ x‖ ≤ ‖x‖ + 1 / 4 * ‖s ζ x‖ := by
      calc ‖s ζ x‖ = ‖Φ ζ₀ x + (Φ ζ - Φ ζ₀) (s ζ x)‖ := by rw [← h3]
        _ ≤ ‖Φ ζ₀ x‖ + ‖(Φ ζ - Φ ζ₀) (s ζ x)‖ := norm_add_le _ _
        _ ≤ 1 * ‖x‖ + 1 / 4 * ‖s ζ x‖ := by
            gcongr
            · exact (Φ ζ₀).le_of_opNorm_le n0 x
            · exact ContinuousLinearMap.le_of_opNorm_le _ (hn ζ hζ) _
        _ = _ := by rw [one_mul]
    nlinarith [norm_nonneg (s ζ x), norm_nonneg x]

/-- The derivative of the family in terms of the oblique projections. -/
theorem HolFam.deriv_eq {Φ s : ℂ → E →L[ℂ] E} {Ω U : Set ℂ} (h : HolFam Φ Ω) (hU : IsOpen U)
    (hUΩ : U ⊆ Ω) (hs : DifferentiableOn ℂ s U) (h1 : ∀ ζ ∈ U, Φ ζ * s ζ = s ζ)
    (h2 : ∀ ζ ∈ U, s ζ * Φ ζ = Φ ζ) {ζ : ℂ} (hζ : ζ ∈ U) (v : ℂ) :
    fderiv ℝ Φ ζ v = (1 - Φ ζ) * (v • deriv s ζ) * Φ ζ + star ((1 - Φ ζ) * (v • deriv s ζ) * Φ ζ) := by
  have hd := h.diffAt (hUΩ hζ)
  have hp : ∀ᶠ y in 𝓝 ζ, IsStarProjection (Φ y) := by
    filter_upwards [hU.mem_nhds hζ] with y hy
    exact h.proj y (hUΩ hy)
  obtain ⟨e1, e2, -⟩ := proj_deriv hd hp v
  have hsa : DifferentiableAt ℂ s ζ := hs.differentiableAt (hU.mem_nhds hζ)
  have hds : fderiv ℝ s ζ v = v • deriv s ζ := by
    rw [(hsa.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have e3 : fderiv ℝ Φ ζ v = s ζ * fderiv ℝ Φ ζ v + (v • deriv s ζ) * Φ ζ := by
    rw [← hds, ← fderiv_mul_apply (hsa.restrictScalars ℝ) hd]
    have : Φ =ᶠ[𝓝 ζ] fun y => s y * Φ y := by
      filter_upwards [hU.mem_nhds hζ] with y hy
      exact (h2 y hy).symm
    rw [← this.fderiv_eq]
  have e4 : (1 - Φ ζ) * fderiv ℝ Φ ζ v = (1 - Φ ζ) * (v • deriv s ζ) * Φ ζ := by
    conv_lhs => rw [e3, mul_add, ← mul_assoc, sub_mul, one_mul, h1 ζ hζ, sub_self, zero_mul, zero_add]
    rw [mul_assoc]
  have e5 : (1 - Φ ζ) * fderiv ℝ Φ ζ v = fderiv ℝ Φ ζ v * Φ ζ := by
    rw [sub_mul, one_mul, sub_eq_iff_eq_add']
    exact e1
  have e6 : star (fderiv ℝ Φ ζ v * Φ ζ) = Φ ζ * fderiv ℝ Φ ζ v := by
    rw [star_mul, e2, hp.self_of_nhds.isSelfAdjoint.star_eq]
  rw [← e4, e5, e6, add_comm]
  exact e1

end Proj

end Mass

namespace Mass

section Lip

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem norm_one_sub_proj {P : E →L[ℂ] E} (h : IsStarProjection P) : ‖1 - P‖ ≤ 1 := h.one_sub.norm_le

/-- **The derivative of a holomorphic family of projections is Lipschitz**, by Cauchy's estimates. -/
theorem HolFam.lipschitz {Φ : ℂ → E →L[ℂ] E} {Ω : Set ℂ} (h : HolFam Φ Ω) {ζ₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hb : Metric.ball ζ₀ ρ ⊆ Ω) (hn : ∀ ζ ∈ Metric.ball ζ₀ ρ, ‖Φ ζ - Φ ζ₀‖ ≤ 1 / 4) {ζ : ℂ}
    (hζ : ζ ∈ Metric.ball ζ₀ (ρ / 4)) (v : ℂ) : ‖fderiv ℝ Φ ζ v - fderiv ℝ Φ ζ₀ v‖ ≤
      (16 / ρ * ‖Φ ζ - Φ ζ₀‖ + 32 / ρ ^ 2 * ‖ζ - ζ₀‖) * ‖v‖ := by
  have h0 : ζ₀ ∈ Metric.ball ζ₀ ρ := Metric.mem_ball_self hρ
  obtain ⟨s, hs, -, hr⟩ := h.exists_frame Metric.isOpen_ball hb h0 hn
  have hsub {a b : ℝ} (hab : a ≤ b) : Metric.ball ζ₀ a ⊆ Metric.ball ζ₀ b := Metric.ball_subset_ball hab
  have b1 : ∀ z ∈ Metric.ball ζ₀ (ρ / 2), ‖deriv s z‖ ≤ 4 / ρ := by
    intro z hz
    have hz' : dist z ζ₀ < ρ / 2 := hz
    have hcl : Metric.closedBall z (ρ / 2) ⊆ Metric.ball ζ₀ ρ := fun w hw => by
      have hw' : dist w z ≤ ρ / 2 := hw
      have := dist_triangle w z ζ₀
      exact Metric.mem_ball.2 (by linarith)
    have hd : DiffContOnCl ℂ s (Metric.ball z (ρ / 2)) := by
      refine DifferentiableOn.diffContOnCl (hs.mono ?_)
      rw [closure_ball z (by positivity)]
      exact hcl
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : (0 : ℝ) < ρ / 2) hd
      (fun w hw => (hr w (hcl (Metric.sphere_subset_closedBall hw))).2.2.2.2)
    calc ‖deriv s z‖ ≤ 2 / (ρ / 2) := this
      _ = 4 / ρ := by field_simp; norm_num
  have hs' : DifferentiableOn ℂ (deriv s) (Metric.ball ζ₀ ρ) := hs.deriv Metric.isOpen_ball
  have b2 : ∀ z ∈ Metric.ball ζ₀ (ρ / 4), ‖deriv (deriv s) z‖ ≤ 16 / ρ ^ 2 := by
    intro z hz
    have hz' : dist z ζ₀ < ρ / 4 := hz
    have hcl : Metric.closedBall z (ρ / 4) ⊆ Metric.ball ζ₀ (ρ / 2) := fun w hw => by
      have hw' : dist w z ≤ ρ / 4 := hw
      have := dist_triangle w z ζ₀
      exact Metric.mem_ball.2 (by linarith)
    have hd : DiffContOnCl ℂ (deriv s) (Metric.ball z (ρ / 4)) := by
      refine DifferentiableOn.diffContOnCl (hs'.mono ?_)
      rw [closure_ball z (by positivity)]
      exact hcl.trans (hsub (by linarith))
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : (0 : ℝ) < ρ / 4) hd
      (fun w hw => b1 w (hcl (Metric.sphere_subset_closedBall hw)))
    calc ‖deriv (deriv s) z‖ ≤ 4 / ρ / (ρ / 4) := this
      _ = 16 / ρ ^ 2 := by field_simp; norm_num
  have h4 : ζ₀ ∈ Metric.ball ζ₀ (ρ / 4) := Metric.mem_ball_self (by positivity)
  have b3 : ‖deriv s ζ - deriv s ζ₀‖ ≤ 16 / ρ ^ 2 * ‖ζ - ζ₀‖ :=
    (convex_ball ζ₀ (ρ / 4)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hs'.differentiableAt (Metric.isOpen_ball.mem_nhds (hsub (by linarith) hz)))) b2 h4 hζ
  have hζ1 : ζ ∈ Metric.ball ζ₀ ρ := hsub (by linarith) hζ
  have hζ2 : ζ ∈ Metric.ball ζ₀ (ρ / 2) := hsub (by linarith) hζ
  have h2 : ζ₀ ∈ Metric.ball ζ₀ (ρ / 2) := hsub (by linarith) h4
  have f1 := h.deriv_eq Metric.isOpen_ball hb hs (fun z hz => (hr z hz).2.2.1)
    (fun z hz => (hr z hz).2.2.2.1) hζ1 v
  have f0 := h.deriv_eq Metric.isOpen_ball hb hs (fun z hz => (hr z hz).2.2.1)
    (fun z hz => (hr z hz).2.2.2.1) h0 v
  rw [f1, f0]
  set P := Φ ζ
  set P₀ := Φ ζ₀
  set S := deriv s ζ
  set S₀ := deriv s ζ₀
  have p := h.proj ζ (hb hζ1)
  have p0 := h.proj ζ₀ (hb h0)
  have e1 : (1 - P) * (v • S) * P - (1 - P₀) * (v • S₀) * P₀ =
      v • (-((P - P₀) * S * P) + (1 - P₀) * (S - S₀) * P + (1 - P₀) * S₀ * (P - P₀)) := by
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    congr 1
    noncomm_ring
  have e2 : ‖(1 - P) * (v • S) * P - (1 - P₀) * (v • S₀) * P₀‖ ≤
      ‖v‖ * (‖P - P₀‖ * (4 / ρ) * 1 + 1 * (16 / ρ ^ 2 * ‖ζ - ζ₀‖) * 1 + 1 * (4 / ρ) * ‖P - P₀‖) := by
    rw [e1, norm_smul]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ?_ ?_)) ?_)) (norm_nonneg _)
    · rw [norm_neg]
      refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ?_) p.norm_le (norm_nonneg _)
        (by positivity))
      exact mul_le_mul_of_nonneg_left (b1 ζ hζ2) (norm_nonneg _)
    · refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ?_) p.norm_le (norm_nonneg _)
        (by positivity))
      exact mul_le_mul (norm_one_sub_proj p0) b3 (norm_nonneg _) (by norm_num)
    · refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_)
        (norm_nonneg _))
      exact mul_le_mul (norm_one_sub_proj p0) (b1 ζ₀ h2) (norm_nonneg _) (by norm_num)
  have e3 : ∀ X Y : E →L[ℂ] E, ‖X + star X - (Y + star Y)‖ ≤ 2 * ‖X - Y‖ := fun X Y => by
    have : X + star X - (Y + star Y) = (X - Y) + star (X - Y) := by rw [star_sub]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_star]
    linarith
  refine (e3 _ _).trans ((mul_le_mul_of_nonneg_left e2 (by norm_num)).trans (le_of_eq ?_))
  field_simp
  ring

end Lip

end Mass

namespace Mass

section Curv

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := by
  have : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  exact this

theorem tr_star (X : E →L[ℂ] E) : tr E (star X) = conj (tr E X) := by
  rw [tr_onb (stdOrthonormalBasis ℂ E), tr_onb (stdOrthonormalBasis ℂ E), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_conj_symm, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem dC_of_fderiv {f : ℂ → ℂ} {ζ a b : ℂ} (h : ∀ v : ℂ, fderiv ℝ f ζ v = v * a + conj v * b) :
    dC f ζ = a := by
  rw [dC, h, h]
  simp only [map_one, conj_I]
  linear_combination (-1 / 2 * a + 1 / 2 * b) * I_mul_I

/-- The derivative of `ζ ↦ s(ζ)* N s(ζ) + C` for a holomorphic `s`. -/
theorem gram_deriv {s : ℂ → E →L[ℂ] E} {ζ : ℂ} (hs : DifferentiableAt ℂ s ζ) (N C : E →L[ℂ] E) :
    ∃ T : ℂ →L[ℝ] (E →L[ℂ] E), HasFDerivAt (fun z => star (s z) * N * s z + C) T ζ ∧
      ∀ v, T v = conj v • (star (deriv s ζ) * N * s ζ) + v • (star (s ζ) * N * deriv s ζ) := by
  have h1 : DifferentiableAt ℝ s ζ := hs.restrictScalars ℝ
  have h2 : ∀ v, fderiv ℝ s ζ v = v • deriv s ζ := fun v => by
    rw [(hs.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have h3 : HasFDerivAt (fun y => star (s y)) (((starL' ℝ : (E →L[ℂ] E) ≃L[ℝ] (E →L[ℂ] E)) :
      (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E)).comp (fderiv ℝ s ζ)) ζ := h1.hasFDerivAt.star
  have h4 : ∀ v, fderiv ℝ (fun y => star (s y)) ζ v = conj v • star (deriv s ζ) := fun v => by
    rw [h3.fderiv]
    change star (fderiv ℝ s ζ v) = _
    rw [h2, star_smul]
    rfl
  have h5 : DifferentiableAt ℝ (fun y => star (s y) * N) ζ :=
    h3.differentiableAt.mul (differentiableAt_const _)
  have h6 : DifferentiableAt ℝ (fun y => star (s y) * N * s y) ζ := h5.mul h1
  refine ⟨_, h6.hasFDerivAt.add_const C, fun v => ?_⟩
  rw [fderiv_mul_apply h5 h1, fderiv_mul_apply h3.differentiableAt (differentiableAt_const N), h4, h2]
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, mul_zero, zero_add, mul_smul_comm,
    smul_mul_assoc]
  abel

/-- The derivative of the inverse. -/
theorem inverse_deriv {H : ℂ → E →L[ℂ] E} {ζ : ℂ} {T : ℂ →L[ℝ] (E →L[ℂ] E)} (hH : HasFDerivAt H T ζ)
    (hu : IsUnit (H ζ)) : ∃ T' : ℂ →L[ℝ] (E →L[ℂ] E), HasFDerivAt (fun z => Ring.inverse (H z)) T' ζ ∧
      ∀ v, T' v = -(Ring.inverse (H ζ) * T v * Ring.inverse (H ζ)) := by
  obtain ⟨u, hu⟩ := hu
  have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at h1
  refine ⟨_, h1.comp ζ hH, fun v => ?_⟩
  rw [← hu, Ring.inverse_unit]
  rfl

theorem star_inverse (X : E →L[ℂ] E) (h : star X = X) (hu : IsUnit X) :
    star (Ring.inverse X) = Ring.inverse X := by
  obtain ⟨u, rfl⟩ := hu
  rw [Ring.inverse_unit]
  have h1 : star (↑u⁻¹ : E →L[ℂ] E) * u = 1 := by
    conv_lhs => rw [← h, ← star_mul, Units.mul_inv, star_one]
  calc star (↑u⁻¹ : E →L[ℂ] E) = star (↑u⁻¹ : E →L[ℂ] E) * (u * ↑u⁻¹) := by rw [Units.mul_inv, mul_one]
    _ = _ := by rw [← mul_assoc, h1, one_mul]

/-- **The Laplacian of the logarithm of a Gram determinant.** -/
theorem laplacian_gram {s : ℂ → E →L[ℂ] E} {U : Set ℂ} (hU : IsOpen U) (hs : DifferentiableOn ℂ s U)
    {N C : E →L[ℂ] E} (hN : star N = N) (hC : star C = C)
    (hu : ∀ ζ ∈ U, IsUnit (star (s ζ) * N * s ζ + C)) {ζ : ℂ} (hζ : ζ ∈ U) :
    ContDiffAt ℝ ∞ (fun z => ld (star (s z) * N * s z + C)) ζ ∧
    let H := star (s ζ) * N * s ζ + C
    Δ (fun z => ld (star (s z) * N * s z + C)) ζ =
      4 * (tr E (Ring.inverse H * (star (deriv s ζ) * N * deriv s ζ)) -
        tr E (Ring.inverse H * (star (s ζ) * N * deriv s ζ) * Ring.inverse H *
          (star (deriv s ζ) * N * s ζ))).re := by
  set H : ℂ → E →L[ℂ] E := fun z => star (s z) * N * s z + C with hH
  have hsm : ∀ z ∈ U, ContDiffAt ℝ ∞ s z := fun z hz =>
    ((hs.contDiffOn hU).contDiffAt (hU.mem_nhds hz)).restrict_scalars ℝ
  have hHs : ∀ z ∈ U, ContDiffAt ℝ ∞ H z := fun z hz =>
    ((((((starL' ℝ : (E →L[ℂ] E) ≃L[ℝ] (E →L[ℂ] E)) : (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E)).contDiff.contDiffAt).comp
      z (hsm z hz)).mul contDiffAt_const).mul (hsm z hz)).add contDiffAt_const
  have hg : ∀ z ∈ U, ContDiffAt ℝ ∞ (fun z => ld (H z)) z := fun z hz =>
    ContDiffAt.comp (g := ld) z (ld_contDiffAt (hu z hz)) (hHs z hz)
  refine ⟨hg ζ hζ, ?_⟩
  have hsa : ∀ z ∈ U, DifferentiableAt ℂ s z := fun z hz => hs.differentiableAt (hU.mem_nhds hz)
  have hs' : DifferentiableOn ℂ (deriv s) U := hs.deriv hU
  have hstar : ∀ z, star (H z) = H z := fun z => by
    simp only [hH, star_add, star_mul, star_star, hN, hC, mul_assoc]
  -- the first derivative
  have h1 : ∀ z ∈ U, dbarC (fun z => (ld (H z) : ℂ)) z =
      tr E (Ring.inverse (H z) * (star (deriv s z) * N * s z)) := by
    intro z hz
    obtain ⟨T, hT, hTv⟩ := gram_deriv (hsa z hz) N C
    have h2 : HasFDerivAt (fun z => ld (H z)) ((fderiv ℝ ld (H z)).comp T) z :=
      HasFDerivAt.comp (g := ld) z ((ld_contDiffAt (hu z hz)).differentiableAt (by simp)).hasFDerivAt hT
    have h3 : HasFDerivAt (fun z => (ld (H z) : ℂ)) (ofRealCLM.comp ((fderiv ℝ ld (H z)).comp T)) z :=
      ofRealCLM.hasFDerivAt.comp z h2
    set α := tr E (Ring.inverse (H z) * (star (deriv s z) * N * s z)) with hα
    have h4 : tr E (Ring.inverse (H z) * (star (s z) * N * deriv s z)) = conj α := by
      rw [hα, ← tr_star, star_mul, star_inverse _ (hstar z) (hu z hz), tr_comm]
      simp only [star_mul, star_star, hN, mul_assoc]
    have h5 : ∀ v : ℂ, fderiv ℝ (fun z => (ld (H z) : ℂ)) z v = ((conj v * α + v * conj α).re : ℝ) := by
      intro v
      rw [h3.fderiv]
      change ((fderiv ℝ ld (H z) (T v) : ℝ) : ℂ) = _
      rw [ld_deriv (hu z hz), hTv, mul_add, mul_smul_comm, mul_smul_comm, map_add, map_smul, map_smul, h4]
      rfl
    rw [dbarC, h5, h5]
    apply Complex.ext <;> simp <;> ring
  have h2 : ∀ᶠ z in 𝓝 ζ, dbarC (fun z => (ld (H z) : ℂ)) z =
      tr E (Ring.inverse (H z) * (star (deriv s z) * N * s z)) := by
    filter_upwards [hU.mem_nhds hζ] with z hz using h1 z hz
  -- the second derivative
  obtain ⟨T, hT, hTv⟩ := gram_deriv (hsa ζ hζ) N C
  obtain ⟨T', hT', hTv'⟩ := inverse_deriv hT (hu ζ hζ)
  have d1 : DifferentiableAt ℂ (deriv s) ζ := hs'.differentiableAt (hU.mem_nhds hζ)
  have d2 : ∀ v, fderiv ℝ (deriv s) ζ v = v • deriv (deriv s) ζ := fun v => by
    rw [(d1.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have d3 : HasFDerivAt (fun y => star (deriv s y)) (((starL' ℝ : (E →L[ℂ] E) ≃L[ℝ] (E →L[ℂ] E)) :
      (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E)).comp (fderiv ℝ (deriv s) ζ)) ζ :=
    (d1.restrictScalars ℝ).hasFDerivAt.star
  have d4 : ∀ v, fderiv ℝ (fun y => star (deriv s y)) ζ v = conj v • star (deriv (deriv s) ζ) := fun v => by
    rw [d3.fderiv]
    change star (fderiv ℝ (deriv s) ζ v) = _
    rw [d2, star_smul]
    rfl
  have d5 : ∀ v, fderiv ℝ s ζ v = v • deriv s ζ := fun v => by
    rw [((hsa ζ hζ).hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have e1 : DifferentiableAt ℝ (fun y => star (deriv s y) * N) ζ :=
    d3.differentiableAt.mul (differentiableAt_const _)
  have e2 : DifferentiableAt ℝ (fun y => star (deriv s y) * N * s y) ζ :=
    e1.mul ((hsa ζ hζ).restrictScalars ℝ)
  have e3 : DifferentiableAt ℝ (fun z => Ring.inverse (H z) * (star (deriv s z) * N * s z)) ζ :=
    hT'.differentiableAt.mul e2
  have e4 : ∀ v : ℂ, fderiv ℝ (fun z => tr E (Ring.inverse (H z) * (star (deriv s z) * N * s z))) ζ v =
      v * (tr E (Ring.inverse (H ζ) * (star (deriv s ζ) * N * deriv s ζ)) -
        tr E (Ring.inverse (H ζ) * (star (s ζ) * N * deriv s ζ) * Ring.inverse (H ζ) *
          (star (deriv s ζ) * N * s ζ))) +
      conj v * (tr E (Ring.inverse (H ζ) * (star (deriv (deriv s) ζ) * N * s ζ)) -
        tr E (Ring.inverse (H ζ) * (star (deriv s ζ) * N * s ζ) * Ring.inverse (H ζ) *
          (star (deriv s ζ) * N * s ζ))) := by
    intro v
    have f1 : HasFDerivAt (fun z => tr E (Ring.inverse (H z) * (star (deriv s z) * N * s z)))
        (((tr E).restrictScalars ℝ).comp (fderiv ℝ (fun z => Ring.inverse (H z) *
          (star (deriv s z) * N * s z)) ζ)) ζ :=
      ((tr E).restrictScalars ℝ).hasFDerivAt.comp ζ e3.hasFDerivAt
    rw [f1.fderiv]
    change tr E (fderiv ℝ (fun z => Ring.inverse (H z) * (star (deriv s z) * N * s z)) ζ v) = _
    rw [fderiv_mul_apply hT'.differentiableAt e2, fderiv_mul_apply e1 ((hsa ζ hζ).restrictScalars ℝ),
      fderiv_mul_apply d3.differentiableAt (differentiableAt_const N), d4, d5, hT'.fderiv, hTv', hTv]
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, mul_zero, zero_add, mul_smul_comm,
      smul_mul_assoc, mul_add, add_mul, neg_mul, neg_add, map_add, map_neg, map_smul, smul_eq_mul]
    ring
  apply Complex.ofReal_injective
  have hc2 : ContDiffAt ℝ 2 (fun z => ld (H z)) ζ := (hg ζ hζ).of_le two_le_infty
  have hc3 : ContDiffAt ℝ 2 (fun z => (ld (H z) : ℂ)) ζ := ofRealCLM.contDiff.contDiffAt.comp _ hc2
  have key : ((Δ (fun z => ld (H z)) ζ : ℝ) : ℂ) =
      4 * (tr E (Ring.inverse (H ζ) * (star (deriv s ζ) * N * deriv s ζ)) -
        tr E (Ring.inverse (H ζ) * (star (s ζ) * N * deriv s ζ) * Ring.inverse (H ζ) *
          (star (deriv s ζ) * N * s ζ))) := by
    rw [laplacian_ofReal hc2, laplacian_eq_dC_dbarC hc3, dC_congr h2, dC_of_fderiv e4]
  have key2 := congrArg Complex.re key
  rw [ofReal_re] at key2
  rw [key2]
  have h4 : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
  rw [h4, re_ofReal_mul]

/-- The trace of the curvature in terms of the oblique projections. -/
theorem HolFam.chern_eq {Φ s : ℂ → E →L[ℂ] E} {Ω U : Set ℂ} (h : HolFam Φ Ω) (hU : IsOpen U)
    (hUΩ : U ⊆ Ω) {ζ₀ : ℂ} (h0 : ζ₀ ∈ U) (hs : DifferentiableOn ℂ s U)
    (hr : ∀ ζ ∈ U, Φ ζ₀ * s ζ = Φ ζ₀ ∧ s ζ * Φ ζ₀ = s ζ ∧ Φ ζ * s ζ = s ζ ∧ s ζ * Φ ζ = Φ ζ ∧ ‖s ζ‖ ≤ 2) :
    Φ ζ₀ * deriv s ζ₀ = 0 ∧ deriv s ζ₀ * Φ ζ₀ = deriv s ζ₀ ∧
      chern Φ ζ₀ 1 I = (-(1 / Real.pi) : ℂ) • (star (deriv s ζ₀) * deriv s ζ₀) := by
  have hsa : DifferentiableAt ℂ s ζ₀ := hs.differentiableAt (hU.mem_nhds h0)
  have e1 : Φ ζ₀ * deriv s ζ₀ = 0 := by
    have h1 : HasDerivAt (fun z => Φ ζ₀ * s z) (Φ ζ₀ * deriv s ζ₀) ζ₀ := hsa.hasDerivAt.const_mul _
    have h2 : (fun z => Φ ζ₀ * s z) =ᶠ[𝓝 ζ₀] fun _ => Φ ζ₀ := by
      filter_upwards [hU.mem_nhds h0] with y hy using (hr y hy).1
    exact h1.unique ((hasDerivAt_const ζ₀ (Φ ζ₀)).congr_of_eventuallyEq h2)
  have e2 : deriv s ζ₀ * Φ ζ₀ = deriv s ζ₀ := by
    have h1 : HasDerivAt (fun z => s z * Φ ζ₀) (deriv s ζ₀ * Φ ζ₀) ζ₀ := hsa.hasDerivAt.mul_const _
    have h2 : (fun z => s z * Φ ζ₀) =ᶠ[𝓝 ζ₀] s := by
      filter_upwards [hU.mem_nhds h0] with y hy using (hr y hy).2.1
    exact h1.unique (hsa.hasDerivAt.congr_of_eventuallyEq h2)
  refine ⟨e1, e2, ?_⟩
  have p0 := h.proj ζ₀ (hUΩ h0)
  have e3 : ∀ v : ℂ, fderiv ℝ Φ ζ₀ v = v • deriv s ζ₀ + conj v • star (deriv s ζ₀) := fun v => by
    rw [h.deriv_eq hU hUΩ hs (fun z hz => (hr z hz).2.2.1) (fun z hz => (hr z hz).2.2.2.1) h0 v]
    have : (1 - Φ ζ₀) * (v • deriv s ζ₀) * Φ ζ₀ = v • deriv s ζ₀ := by
      rw [mul_smul_comm, smul_mul_assoc, sub_mul, one_mul, e1, sub_zero, e2]
    rw [this, star_smul]
    rfl
  have e4 : star (deriv s ζ₀) * Φ ζ₀ = 0 := by
    have := congrArg star e1
    rwa [star_mul, star_zero, p0.isSelfAdjoint.star_eq] at this
  have e5 : Φ ζ₀ * star (deriv s ζ₀) = star (deriv s ζ₀) := by
    have := congrArg star e2
    rwa [star_mul, p0.isSelfAdjoint.star_eq] at this
  rw [chern, curvature, e3, e3]
  set D := deriv s ζ₀
  set D' := star (deriv s ζ₀)
  simp only [map_one, one_smul, conj_I, neg_smul]
  have e6 : (D + D') * (I • D + -(I • D')) - (I • D + -(I • D')) * (D + D') = (2 * I) • (D' * D - D * D') := by
    simp only [mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
    module
  have e7 : Φ ζ₀ * ((2 * I) • (D' * D - D * D')) * Φ ζ₀ = (2 * I) • (D' * D) := by
    have : Φ ζ₀ * (D' * D - D * D') * Φ ζ₀ = (Φ ζ₀ * D') * (D * Φ ζ₀) - (Φ ζ₀ * D) * D' * Φ ζ₀ := by
      noncomm_ring
    rw [mul_smul_comm, smul_mul_assoc, this, e1, e2, e5]
    simp
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e8 : I / (2 * Real.pi) * (2 * I) = -(1 / Real.pi : ℂ) := by
    field_simp
    linear_combination I_mul_I
  rw [e6, e7, smul_smul, e8, neg_smul]

end Curv

end Mass

namespace Mass

section Ratio

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The compression of `N` to the range of the projection `P`, and the identity on the complement. -/
def cmp (P N : E →L[ℂ] E) : E →L[ℂ] E := P * N * P + (1 - P)

/-- The change of the frame, algebra. -/
theorem cmp_conj {P P₀ s N : E →L[ℂ] E} (hP : IsStarProjection P) (hP₀ : IsStarProjection P₀)
    (h1 : P * s = s) (h2 : s * P₀ = s) :
    star (s + (1 - P) * (1 - P₀)) * cmp P N * (s + (1 - P) * (1 - P₀)) =
      (star s * N * s + (1 - P₀)) * (P₀ + (1 - P₀) * (1 - P) * (1 - P₀)) := by
  have p1 : P * P = P := hP.isIdempotentElem.eq
  have p2 : P₀ * P₀ = P₀ := hP₀.isIdempotentElem.eq
  have h3 : star s * P = star s := by
    have := congrArg star h1
    rwa [star_mul, hP.isSelfAdjoint.star_eq] at this
  have e1 : cmp P N * (s + (1 - P) * (1 - P₀)) = P * N * s + (1 - P) * (1 - P₀) := by
    have a1 : cmp P N * (s + (1 - P) * (1 - P₀)) = P * N * (P * s) + (s - P * s) +
        P * N * (P - P * P) * (1 - P₀) + (1 - P - (P - P * P)) * (1 - P₀) := by
      rw [cmp]; noncomm_ring
    rw [a1, h1, p1]
    simp
  have e2 : star (s + (1 - P) * (1 - P₀)) = star s + (1 - P₀) * (1 - P) := by
    rw [star_add, star_mul, star_sub, star_sub, star_one, hP.isSelfAdjoint.star_eq,
      hP₀.isSelfAdjoint.star_eq]
  have e3 : star (s + (1 - P) * (1 - P₀)) * (P * N * s + (1 - P) * (1 - P₀)) =
      star s * N * s + (1 - P₀) * (1 - P) * (1 - P₀) := by
    have a1 : (star s + (1 - P₀) * (1 - P)) * (P * N * s + (1 - P) * (1 - P₀)) =
        (star s * P) * N * s + (star s - star s * P) * (1 - P₀) + (1 - P₀) * (P - P * P) * N * s +
          (1 - P₀) * (1 - P - (P - P * P)) * (1 - P₀) := by noncomm_ring
    rw [e2, a1, h3, p1]
    simp
  have e4 : (star s * N * s + (1 - P₀)) * (P₀ + (1 - P₀) * (1 - P) * (1 - P₀)) =
      star s * N * s + (1 - P₀) * (1 - P) * (1 - P₀) := by
    have a1 : (star s * N * s + (1 - P₀)) * (P₀ + (1 - P₀) * (1 - P) * (1 - P₀)) =
        star s * N * (s * P₀) + (P₀ - P₀ * P₀) + star s * N * (s - s * P₀) * (1 - P) * (1 - P₀) +
          (1 - P₀ - (P₀ - P₀ * P₀)) * (1 - P) * (1 - P₀) := by noncomm_ring
    rw [a1, h2, p2]
    simp
  rw [mul_assoc, e1, e3, e4]

theorem isUnit_eventually {H : ℂ → E →L[ℂ] E} {ζ₀ : ℂ} (hc : ContinuousAt H ζ₀) (hu : IsUnit (H ζ₀)) :
    ∀ᶠ ζ in 𝓝 ζ₀, IsUnit (H ζ) := by
  obtain ⟨u, hu⟩ := hu
  have h1 : {x : E →L[ℂ] E | IsUnit x} ∈ 𝓝 (H ζ₀) := hu ▸ Units.nhds u
  exact hc h1

theorem isUnit_of_mul {X Y : E →L[ℂ] E} (h : IsUnit (X * Y)) (hY : IsUnit Y) : IsUnit X := by
  obtain ⟨u, rfl⟩ := hY
  have : X = (X * u) * (↑u⁻¹ : E →L[ℂ] E) := by rw [mul_assoc, Units.mul_inv, mul_one]
  rw [this]
  exact h.mul u⁻¹.isUnit

theorem isUnit_of_mul' {X Y : E →L[ℂ] E} (h : IsUnit (X * Y)) (hX : IsUnit X) : IsUnit Y := by
  obtain ⟨u, rfl⟩ := hX
  have : Y = (↑u⁻¹ : E →L[ℂ] E) * (u * Y) := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [this]
  exact u⁻¹.isUnit.mul h

variable [FiniteDimensional ℂ E]

/-- **The determinant of a compression is a quotient of Gram determinants.** -/
theorem ld_cmp_eventually {Φ s : ℂ → E →L[ℂ] E} {U : Set ℂ} (hU : IsOpen U) {ζ₀ : ℂ} (h0 : ζ₀ ∈ U)
    (hp : ∀ ζ ∈ U, IsStarProjection (Φ ζ)) (hΦ : ContinuousAt Φ ζ₀) (hs : ContinuousAt s ζ₀)
    (hs0 : s ζ₀ = Φ ζ₀) (h1 : ∀ ζ ∈ U, Φ ζ * s ζ = s ζ) (h2 : ∀ ζ ∈ U, s ζ * Φ ζ₀ = s ζ) :
    ∀ᶠ ζ in 𝓝 ζ₀, IsUnit (star (s ζ) * 1 * s ζ + (1 - Φ ζ₀)) ∧ ∀ N : E →L[ℂ] E,
      IsUnit (star (s ζ) * N * s ζ + (1 - Φ ζ₀)) → IsUnit (cmp (Φ ζ) N) ∧
        ld (cmp (Φ ζ) N) = ld (star (s ζ) * N * s ζ + (1 - Φ ζ₀)) -
          ld (star (s ζ) * 1 * s ζ + (1 - Φ ζ₀)) := by
  have p0 := hp ζ₀ h0
  have i0 : Φ ζ₀ * Φ ζ₀ = Φ ζ₀ := p0.isIdempotentElem.eq
  have i1 : (1 - Φ ζ₀) * (1 - Φ ζ₀) = 1 - Φ ζ₀ := p0.one_sub.isIdempotentElem.eq
  have u1 : ∀ᶠ ζ in 𝓝 ζ₀, IsUnit (s ζ + (1 - Φ ζ) * (1 - Φ ζ₀)) := by
    refine isUnit_eventually (hs.add ((continuousAt_const.sub hΦ).mul continuousAt_const)) ?_
    rw [hs0, i1, add_sub_cancel]
    exact isUnit_one
  have u2 : ∀ᶠ ζ in 𝓝 ζ₀, IsUnit (Φ ζ₀ + (1 - Φ ζ₀) * (1 - Φ ζ) * (1 - Φ ζ₀)) := by
    refine isUnit_eventually (continuousAt_const.add ((continuousAt_const.mul
      (continuousAt_const.sub hΦ)).mul continuousAt_const)) ?_
    rw [i1, i1, add_sub_cancel]
    exact isUnit_one
  filter_upwards [u1, u2, hU.mem_nhds h0] with ζ hj hb hζ
  have e : ∀ N, _ := fun N => cmp_conj (N := N) (hp ζ hζ) p0 (h1 ζ hζ) (h2 ζ hζ)
  have c1 : cmp (Φ ζ) 1 = 1 := by
    rw [cmp, mul_one, (hp ζ hζ).isIdempotentElem.eq, add_sub_cancel]
  have hj' : IsUnit (star (s ζ + (1 - Φ ζ) * (1 - Φ ζ₀))) := hj.star
  have g1 : IsUnit (star (s ζ) * 1 * s ζ + (1 - Φ ζ₀)) := by
    refine isUnit_of_mul ?_ hb
    rw [← e 1, c1, mul_one]
    exact hj'.mul hj
  refine ⟨g1, fun N hN => ?_⟩
  have g2 : IsUnit (star (s ζ + (1 - Φ ζ) * (1 - Φ ζ₀)) * cmp (Φ ζ) N) := by
    refine isUnit_of_mul ?_ hj
    rw [e N]
    exact hN.mul hb
  have g3 : IsUnit (cmp (Φ ζ) N) := isUnit_of_mul' g2 hj'
  refine ⟨g3, ?_⟩
  have k1 := congrArg ld (e N)
  have k2 := congrArg ld (e 1)
  rw [ld_mul g2 hj, ld_mul hj' g3, ld_mul hN hb] at k1
  rw [c1, mul_one, ld_mul hj' hj, ld_mul g1 hb] at k2
  linarith

theorem cmp_contDiffAt {Φ : ℂ → E →L[ℂ] E} {ζ : ℂ} (h : ContDiffAt ℝ ∞ Φ ζ) (N : E →L[ℂ] E) :
    ContDiffAt ℝ ∞ (fun z => cmp (Φ z) N) ζ :=
  ((h.mul contDiffAt_const).mul h).add (contDiffAt_const.sub h)

theorem ld_cmp_contDiffAt {Φ : ℂ → E →L[ℂ] E} {ζ : ℂ} (h : ContDiffAt ℝ ∞ Φ ζ) {N : E →L[ℂ] E}
    (hu : IsUnit (cmp (Φ ζ) N)) : ContDiffAt ℝ ∞ (fun z => ld (cmp (Φ z) N)) ζ :=
  ContDiffAt.comp (g := ld) ζ (ld_contDiffAt hu) (cmp_contDiffAt h N)

/-- Algebra for the comparison of two curvatures. -/
theorem trace_identity {P Q T S V G : E →L[ℂ] E} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hT : Q * (T * P) = T * P) (ht : tr E P = tr E Q)
    (hG : G * cmp P (star T * T) = 1) (hG' : cmp P (star T * T) * G = 1) (hGs : star G = G)
    (h1 : V * Q = V) (h2 : T * S = V * (T * P) + Q * (T * S)) :
    tr E (star V * V) = tr E (G * (star S * (star T * T) * S)) -
      tr E (G * (P * (star T * T) * S) * G * (star S * (star T * T) * P)) := by
  have p1 : P * P = P := hP.isIdempotentElem.eq
  have q1 : Q * Q = Q := hQ.isIdempotentElem.eq
  have ps : star P = P := hP.isSelfAdjoint.star_eq
  have qs : star Q = Q := hQ.isSelfAdjoint.star_eq
  set H := cmp P (star T * T) with hH
  have k1 : H * (1 - P) = 1 - P := by
    have : H * (1 - P) = P * (star T * T) * (P - P * P) + (1 - P - (P - P * P)) := by
      rw [hH, cmp]; noncomm_ring
    rw [this, p1]
    simp
  have k2 : G * (1 - P) = 1 - P := by
    calc G * (1 - P) = G * (H * (1 - P)) := by rw [k1]
      _ = _ := by rw [← mul_assoc, hG, one_mul]
  set A := T * P with hA
  have a1 : star A * A = H - (1 - P) := by
    rw [hA, hH, cmp, star_mul, ps]
    noncomm_ring
  have a2 : A * (1 - P) = 0 := by rw [hA, mul_assoc, mul_sub, p1, mul_one, sub_self, mul_zero]
  have a3 : star A * Q = star A := by
    have := congrArg star hT
    rwa [star_mul, qs] at this
  set R := A * G * star A with hR
  have r1 : R * A = A := by
    calc R * A = A * G * (star A * A) := by rw [hR]; noncomm_ring
      _ = A * (G * H) - A * (G * (1 - P)) := by rw [a1]; noncomm_ring
      _ = A := by rw [hG, k2, a2, mul_one, sub_zero]
  have r2 : Q * R = R := by rw [hR, ← mul_assoc, ← mul_assoc, hT]
  have r3 : R * Q = R := by rw [hR, mul_assoc, a3]
  have r4 : R * R = R := by
    calc R * R = R * A * G * star A := by rw [hR]; noncomm_ring
      _ = R := by rw [r1]
  have r5 : tr E R = tr E P := by
    calc tr E R = tr E (G * (star A * A)) := by rw [hR, mul_assoc, tr_comm, mul_assoc]
      _ = tr E (G * H - G * (1 - P)) := by rw [a1, mul_sub]
      _ = tr E P := by rw [hG, k2, sub_sub_cancel]
  have r6 : R = Q := by
    have i1 : IsIdempotentElem ((Q - R : E →L[ℂ] E) : E →ₗ[ℂ] E) := by
      have : (Q - R) * (Q - R) = Q - R := by
        have : (Q - R) * (Q - R) = Q * Q - Q * R - R * Q + R * R := by noncomm_ring
        rw [this, q1, r2, r3, r4]
        abel
      change ((Q - R : E →L[ℂ] E) : E →ₗ[ℂ] E) * ((Q - R : E →L[ℂ] E) : E →ₗ[ℂ] E) = _
      exact congrArg (fun X : E →L[ℂ] E => (X : E →ₗ[ℂ] E)) this
    have i2 : LinearMap.trace ℂ E ((Q - R : E →L[ℂ] E) : E →ₗ[ℂ] E) = 0 := by
      have : tr E (Q - R) = 0 := by rw [map_sub, r5, ht, sub_self]
      exact this
    have i3 := (LinearMap.IsIdempotentElem.trace_eq_zero_iff i1).1 i2
    have i4 : Q - R = 0 := by
      ext x
      exact congrArg (fun X : E →ₗ[ℂ] E => X x) i3
    exact (sub_eq_zero.1 i4).symm
  have s1 : V * A = T * S - Q * (T * S) := by rw [eq_sub_iff_add_eq]; exact h2.symm
  have s2 : star (V * A) * (V * A) = star S * (star T * T) * S - star S * star T * Q * (T * S) := by
    rw [s1]
    have : star (T * S - Q * (T * S)) * (T * S - Q * (T * S)) = star S * star T * (T * S) -
        star S * star T * Q * (T * S) - star S * star T * Q * (T * S) +
          star S * star T * (Q * Q) * (T * S) := by
      rw [star_sub, star_mul, star_mul, star_mul, qs]; noncomm_ring
    rw [this, q1]
    noncomm_ring
  calc tr E (star V * V) = tr E (star V * (V * R)) := by rw [r6, h1]
    _ = tr E ((star V * V * A * G) * star A) := congrArg (tr E) (by rw [hR]; noncomm_ring)
    _ = tr E (star A * (star V * V * A * G)) := tr_comm _ _
    _ = tr E ((star A * (star V * V * A)) * G) := congrArg (tr E) (by noncomm_ring)
    _ = tr E (G * (star A * (star V * V * A))) := tr_comm _ _
    _ = tr E (G * (star (V * A) * (V * A))) := congrArg (tr E) (by rw [star_mul V A]; simp only [mul_assoc])
    _ = tr E (G * (star S * (star T * T) * S)) - tr E (G * (star S * star T * Q * (T * S))) := by
        rw [s2, mul_sub, map_sub]
    _ = _ := by
        congr 1
        have : G * (star S * star T * Q * (T * S)) =
            (G * (star S * (star T * T) * P)) * (G * (P * (star T * T) * S)) := by
          rw [← r6, hR, hA, star_mul, ps]; noncomm_ring
        rw [this, tr_comm]
        exact congrArg (tr E) (by noncomm_ring)

end Ratio

end Mass

namespace Mass

section Diff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

theorem HolFam.exists_ball {Φ : ℂ → E →L[ℂ] E} {Ω : Set ℂ} (h : HolFam Φ Ω) {ζ₀ : ℂ} (h0 : ζ₀ ∈ Ω) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball ζ₀ ρ ⊆ Ω ∧ ∀ ζ ∈ Metric.ball ζ₀ ρ, ‖Φ ζ - Φ ζ₀‖ ≤ 1 / 4 := by
  obtain ⟨ρ₁, h1, h1'⟩ := Metric.isOpen_iff.1 h.isOpen ζ₀ h0
  obtain ⟨ρ₂, h2, h2'⟩ := Metric.continuousAt_iff.1 (h.diffAt h0).continuousAt (1 / 4) (by norm_num)
  refine ⟨min ρ₁ ρ₂, lt_min h1 h2, (Metric.ball_subset_ball (min_le_left _ _)).trans h1', fun ζ hζ => ?_⟩
  have h3 := h2' (lt_of_lt_of_le (Metric.mem_ball.1 hζ) (min_le_right _ _))
  rw [dist_eq_norm] at h3
  exact h3.le

theorem units_open {s : ℂ → E →L[ℂ] E} {U : Set ℂ} (hU : IsOpen U) (hs : ContinuousOn s U) :
    IsOpen (U ∩ {ζ | IsUnit (s ζ)}) := by
  have h1 : IsOpen {x : E →L[ℂ] E | IsUnit x} := Units.isOpen
  exact hs.isOpen_inter_preimage hU h1

theorem gram_continuousOn {s : ℂ → E →L[ℂ] E} {U : Set ℂ} (hs : DifferentiableOn ℂ s U) (N C : E →L[ℂ] E) :
    ContinuousOn (fun ζ => star (s ζ) * N * s ζ + C) U :=
  (((continuous_star.comp_continuousOn hs.continuousOn).mul continuousOn_const).mul
    hs.continuousOn).add continuousOn_const

theorem star_star_mul (T : E →L[ℂ] E) : star (star T * T) = star T * T := by
  rw [star_mul, star_star]

theorem star_cmp {P N : E →L[ℂ] E} (hP : IsStarProjection P) (hN : star N = N) :
    star (cmp P N) = cmp P N := by
  rw [cmp, star_add, star_sub, star_one, star_mul, star_mul, hP.isSelfAdjoint.star_eq, hN, mul_assoc]

/-- **The difference of two curvatures.** If `T` maps the ranges of `Φ ζ` isomorphically to those of `Ψ ζ`,
the difference of the traces of the curvatures is the Laplacian of the logarithm of the determinant of
the compression of `T* T`. -/
theorem curv_diff {Φ Ψ : ℂ → E →L[ℂ] E} {Ω : Set ℂ} (hΦ : HolFam Φ Ω) (hΨ : HolFam Ψ Ω) {T : E →L[ℂ] E}
    (hT : ∀ ζ ∈ Ω, Ψ ζ * (T * Φ ζ) = T * Φ ζ) {ζ₀ : ℂ} (h0 : ζ₀ ∈ Ω)
    (hu : IsUnit (cmp (Φ ζ₀) (star T * T))) (ht : tr E (Φ ζ₀) = tr E (Ψ ζ₀)) :
    (tr E (chern Ψ ζ₀ 1 I)).re - (tr E (chern Φ ζ₀ 1 I)).re =
      -(1 / (4 * Real.pi)) * Δ (fun z => ld (cmp (Φ z) (star T * T))) ζ₀ := by
  obtain ⟨ρ₁, r1, b1, n1⟩ := hΦ.exists_ball h0
  obtain ⟨ρ₂, r2, b2, n2⟩ := hΨ.exists_ball h0
  set U := Metric.ball ζ₀ (min ρ₁ ρ₂) with hUdef
  have hU : IsOpen U := Metric.isOpen_ball
  have h0U : ζ₀ ∈ U := Metric.mem_ball_self (lt_min r1 r2)
  have hU1 : U ⊆ Metric.ball ζ₀ ρ₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hU2 : U ⊆ Metric.ball ζ₀ ρ₂ := Metric.ball_subset_ball (min_le_right _ _)
  have hUΩ : U ⊆ Ω := hU1.trans b1
  obtain ⟨s, hs, hs0, hr⟩ := hΦ.exists_frame hU hUΩ h0U fun ζ hζ => n1 ζ (hU1 hζ)
  obtain ⟨σ, hσ, hσ0, hq⟩ := hΨ.exists_frame hU hUΩ h0U fun ζ hζ => n2 ζ (hU2 hζ)
  set N := star T * T with hNdef
  have hN : star N = N := star_star_mul T
  have p0 := hΦ.proj ζ₀ h0
  have hC : star (1 - Φ ζ₀) = 1 - Φ ζ₀ := p0.one_sub.isSelfAdjoint.star_eq
  have e1 : ∀ N : E →L[ℂ] E, star (s ζ₀) * N * s ζ₀ + (1 - Φ ζ₀) = cmp (Φ ζ₀) N := fun N => by
    rw [hs0, p0.isSelfAdjoint.star_eq, cmp]
  have e2 : cmp (Φ ζ₀) 1 = 1 := by rw [cmp, mul_one, p0.isIdempotentElem.eq, add_sub_cancel]
  have hsc : ContinuousAt s ζ₀ := (hs.differentiableAt (hU.mem_nhds h0U)).continuousAt
  -- the neighborhoods on which the Gram matrices are invertible
  have o1 := units_open hU (gram_continuousOn hs N (1 - Φ ζ₀))
  have o2 := units_open hU (gram_continuousOn hs 1 (1 - Φ ζ₀))
  have m1 : ζ₀ ∈ U ∩ {ζ | IsUnit (star (s ζ) * N * s ζ + (1 - Φ ζ₀))} := ⟨h0U, by
    change IsUnit _; rw [e1]; exact hu⟩
  have m2 : ζ₀ ∈ U ∩ {ζ | IsUnit (star (s ζ) * 1 * s ζ + (1 - Φ ζ₀))} := ⟨h0U, by
    change IsUnit _; rw [e1, e2]; exact isUnit_one⟩
  obtain ⟨c1, l1⟩ := laplacian_gram o1 (hs.mono inter_subset_left) hN hC (fun ζ hζ => hζ.2) m1
  obtain ⟨c2, l2⟩ := laplacian_gram o2 (hs.mono inter_subset_left) (star_one _) hC (fun ζ hζ => hζ.2) m2
  simp only at l1 l2
  have ev : (fun z => ld (cmp (Φ z) N)) =ᶠ[𝓝 ζ₀] (fun z => ld (star (s z) * N * s z + (1 - Φ ζ₀))) -
      fun z => ld (star (s z) * 1 * s z + (1 - Φ ζ₀)) := by
    filter_upwards [ld_cmp_eventually hU h0U (fun ζ hζ => hΦ.proj ζ (hUΩ hζ)) (hΦ.diffAt h0).continuousAt
      hsc hs0 (fun ζ hζ => (hr ζ hζ).2.2.1) (fun ζ hζ => (hr ζ hζ).2.1), o1.mem_nhds m1] with ζ h1 h2
    exact ((h1.2 N h2.2).2)
  rw [InnerProductSpace.laplacian_congr_nhds ev |>.eq_of_nhds,
    (c1.of_le two_le_infty).laplacian_sub (c2.of_le two_le_infty), l1, l2]
  obtain ⟨f1, f2, f3⟩ := hΦ.chern_eq hU hUΩ h0U hs hr
  obtain ⟨g1, g2, g3⟩ := hΨ.chern_eq hU hUΩ h0U hσ hq
  rw [f3, g3, e1, e1, e2, hs0, p0.isSelfAdjoint.star_eq]
  set S := deriv s ζ₀
  set V := deriv σ ζ₀
  have rel : T * S = V * (T * Φ ζ₀) + Ψ ζ₀ * (T * S) := by
    have a1 : HasDerivAt (fun z => T * s z) (T * S) ζ₀ :=
      (hs.differentiableAt (hU.mem_nhds h0U)).hasDerivAt.const_mul T
    have a2 : HasDerivAt (fun z => σ z * (T * s z)) (V * (T * s ζ₀) + σ ζ₀ * (T * S)) ζ₀ :=
      (hσ.differentiableAt (hU.mem_nhds h0U)).hasDerivAt.mul a1
    have a3 : (fun z => σ z * (T * s z)) =ᶠ[𝓝 ζ₀] fun z => T * s z := by
      filter_upwards [hU.mem_nhds h0U] with ζ hζ
      have b1 : T * s ζ = T * Φ ζ * s ζ := by rw [mul_assoc, (hr ζ hζ).2.2.1]
      calc σ ζ * (T * s ζ) = σ ζ * (Ψ ζ * (T * Φ ζ)) * s ζ := by
            rw [hT ζ (hUΩ hζ), mul_assoc, ← b1]
        _ = Ψ ζ * (T * Φ ζ) * s ζ := by rw [← mul_assoc, (hq ζ hζ).2.2.2.1]
        _ = T * s ζ := by rw [hT ζ (hUΩ hζ), ← b1]
    rw [hs0, hσ0] at a2
    exact a1.unique (a2.congr_of_eventuallyEq a3.symm)
  have key := trace_identity (S := S) (V := V) (G := Ring.inverse (cmp (Φ ζ₀) N)) p0 (hΨ.proj ζ₀ h0)
    (hT ζ₀ h0) ht (Ring.inverse_mul_cancel _ hu) (Ring.mul_inverse_cancel _ hu)
    (star_inverse _ (star_cmp p0 hN) hu) g2 rel
  have z1 : (1 : E →L[ℂ] E) * (Φ ζ₀ * 1 * S) * 1 * (star S * 1 * Φ ζ₀) = 0 := by
    simp only [one_mul, mul_one, f1, zero_mul]
  rw [Ring.inverse_one, z1, map_zero, sub_zero, ← key]
  have c3 : ∀ z : ℂ, ((-(1 / Real.pi) : ℂ) • z).re = -(1 / Real.pi) * z.re := fun z => by
    have : (-(1 / Real.pi) : ℂ) = ((-(1 / Real.pi) : ℝ) : ℂ) := by push_cast; ring
    rw [this, smul_eq_mul, re_ofReal_mul]
  rw [map_smul, map_smul, c3, c3]
  simp only [one_mul, mul_one]
  field_simp
  ring

theorem curv_diff_contDiffAt {Φ : ℂ → E →L[ℂ] E} {Ω : Set ℂ} (hΦ : HolFam Φ Ω) {N : E →L[ℂ] E} {ζ₀ : ℂ}
    (h0 : ζ₀ ∈ Ω) (hu : IsUnit (cmp (Φ ζ₀) N)) : ContDiffAt ℝ ∞ (fun z => ld (cmp (Φ z) N)) ζ₀ :=
  ld_cmp_contDiffAt (hΦ.contDiffAt h0) hu

end Diff

end Mass

namespace Mass

section Aux

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

/-! ### Traces of compressions -/

theorem tr_proj_mul {P : E →L[ℂ] E} (hP : IsStarProjection P) (X : E →L[ℂ] E) :
    ∃ g : Fin (Module.finrank ℂ (LinearMap.range (P : E →ₗ[ℂ] E))) → E, Orthonormal ℂ g ∧
      tr E (P * X) = ∑ i, ⟪g i, X (g i)⟫_ℂ := by
  set G := LinearMap.range (P : E →ₗ[ℂ] E)
  let b := stdOrthonormalBasis ℂ G
  have hPx : ∀ x : E, P x ∈ G := fun x => ⟨x, rfl⟩
  have hPg : ∀ x ∈ G, P x = x := by
    rintro x ⟨y, rfl⟩
    exact congrArg (fun T : E →L[ℂ] E => T y) hP.isIdempotentElem.eq
  let π : E →ₗ[ℂ] G := (P : E →ₗ[ℂ] E).codRestrict G hPx
  refine ⟨fun i => (b i : E), b.orthonormal.comp_linearIsometry G.subtypeₗᵢ, ?_⟩
  have h1 : ((P * X : E →L[ℂ] E) : E →ₗ[ℂ] E) = G.subtype ∘ₗ (π ∘ₗ (X : E →ₗ[ℂ] E)) := by
    ext x
    rfl
  rw [tr_apply, h1, LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪(b i : E), P (X (b i))⟫_ℂ = _
  have h2 : ⟪(b i : E), P (X (b i))⟫_ℂ = ⟪star P (b i : E), X (b i)⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [h2, hP.isSelfAdjoint.star_eq, hPg _ (b i).2]

theorem tr_proj {P : E →L[ℂ] E} (hP : IsStarProjection P) :
    tr E P = Module.finrank ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) := by
  obtain ⟨g, hg, h⟩ := tr_proj_mul hP 1
  rw [mul_one] at h
  rw [h]
  have : ∀ i, ⟪g i, (1 : E →L[ℂ] E) (g i)⟫_ℂ = 1 := fun i => by
    change ⟪g i, g i⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, hg.1 i]
    simp
  rw [Finset.sum_congr rfl fun i _ => this i]
  simp

theorem norm_tr_proj_mul_le {P : E →L[ℂ] E} (hP : IsStarProjection P) (X : E →L[ℂ] E) :
    ‖tr E (P * X)‖ ≤ Module.finrank ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) * ‖X‖ := by
  obtain ⟨g, hg, h⟩ := tr_proj_mul hP X
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖⟪g i, X (g i)⟫_ℂ‖ ≤ ∑ _i : Fin (Module.finrank ℂ (LinearMap.range (P : E →ₗ[ℂ] E))), ‖X‖ := by
        refine Finset.sum_le_sum fun i _ => (norm_inner_le_norm _ _).trans ?_
        rw [hg.1 i, one_mul]
        simpa [hg.1 i] using X.le_opNorm (g i)
    _ = _ := by simp

/-! ### The determinant of a compression that is close to a scalar -/

theorem ld_scalar {P : E →L[ℂ] E} (hP : IsStarProjection P) {m : ℝ} (hm : 0 < m) :
    IsUnit ((m : ℂ) • P + (1 - P)) ∧ ld ((m : ℂ) • P + (1 - P)) = (tr E P).re * Real.log m := by
  have p1 : P * P = P := hP.isIdempotentElem.eq
  have hinv : ∀ a : ℂ, a ≠ 0 → (a • P + (1 - P)) * (a⁻¹ • P + (1 - P)) = 1 := fun a ha => by
    have : (a • P + (1 - P)) * (a⁻¹ • P + (1 - P)) = (a * a⁻¹) • (P * P) + a • (P - P * P) +
        a⁻¹ • (P - P * P) + (1 - P - (P - P * P)) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, one_mul, mul_one]
      module
    rw [this, p1, mul_inv_cancel₀ ha]
    simp
  have hU : ∀ a : ℂ, a ≠ 0 → IsUnit (a • P + (1 - P)) := fun a ha => by
    have h2 := hinv a⁻¹ (inv_ne_zero ha)
    rw [inv_inv] at h2
    exact ⟨⟨_, _, hinv a ha, h2⟩, rfl⟩
  have hI : ∀ a : ℂ, a ≠ 0 → Ring.inverse (a • P + (1 - P)) = a⁻¹ • P + (1 - P) := fun a ha => by
    calc Ring.inverse (a • P + (1 - P)) = Ring.inverse (a • P + (1 - P)) *
          ((a • P + (1 - P)) * (a⁻¹ • P + (1 - P))) := by rw [hinv a ha, mul_one]
      _ = _ := by rw [← mul_assoc, Ring.inverse_mul_cancel _ (hU a ha), one_mul]
  refine ⟨hU m (by exact_mod_cast hm.ne'), ?_⟩
  set g : ℝ → ℝ := fun x => ld (((Real.exp x : ℝ) : ℂ) • P + (1 - P)) - (tr E P).re * x with hg
  have hne : ∀ x : ℝ, ((Real.exp x : ℝ) : ℂ) ≠ 0 := fun x => by exact_mod_cast (Real.exp_pos x).ne'
  have hd : ∀ x, HasDerivAt g 0 x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => ((Real.exp x : ℝ) : ℂ) • P + (1 - P)) (((Real.exp x : ℝ) : ℂ) • P) x :=
      ((Real.hasDerivAt_exp x).ofReal_comp.smul_const P).add_const _
    have h2 := HasFDerivAt.comp_hasDerivAt (l := ld) x
      ((ld_contDiffAt (hU _ (hne x))).differentiableAt (by simp)).hasFDerivAt h1
    have h3 : fderiv ℝ ld (((Real.exp x : ℝ) : ℂ) • P + (1 - P)) (((Real.exp x : ℝ) : ℂ) • P) = (tr E P).re := by
      rw [ld_deriv (hU _ (hne x)), hI _ (hne x)]
      congr 2
      have : ((((Real.exp x : ℝ) : ℂ))⁻¹ • P + (1 - P)) * (((Real.exp x : ℝ) : ℂ) • P) =
          ((((Real.exp x : ℝ) : ℂ))⁻¹ * ((Real.exp x : ℝ) : ℂ)) • (P * P) +
            ((Real.exp x : ℝ) : ℂ) • (P - P * P) := by
        simp only [add_mul, smul_mul_assoc, mul_smul_comm, sub_mul, one_mul]
        module
      rw [this, p1, inv_mul_cancel₀ (hne x)]
      simp
    rw [h3] at h2
    have h4 := h2.sub ((hasDerivAt_id x).const_mul (tr E P).re)
    simp only [mul_one, sub_self] at h4
    exact h4
  have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv)
    (Real.log m) 0
  have h0 : g 0 = 0 := by simp [hg, ld_one]
  have h1 : g (Real.log m) = ld ((m : ℂ) • P + (1 - P)) - (tr E P).re * Real.log m := by
    simp only [hg, Real.exp_log hm]
  rw [h0, h1] at hc
  linarith

theorem ld_one_add_le {P Y : E →L[ℂ] E} (hP : IsStarProjection P) (hY : Y * P = Y) (hn : ‖Y‖ ≤ 1 / 2) :
    IsUnit (1 + Y) ∧ |ld (1 + Y)| ≤ 2 * Module.finrank ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) * ‖Y‖ := by
  set r : ℝ := (Module.finrank ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) : ℝ) with hr
  have hlow : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖x‖ ≤ 2 * ‖((1 : E →L[ℂ] E) + t • Y) x‖ := fun t ht x => by
    have h1 : x = ((1 : E →L[ℂ] E) + t • Y) x - t • Y x := by
      simp
    have h2 : ‖t • Y x‖ ≤ 1 / 2 * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      calc t * ‖Y x‖ ≤ 1 * (‖Y‖ * ‖x‖) := mul_le_mul ht.2 (Y.le_opNorm x) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 / 2 * ‖x‖) := by gcongr
        _ = _ := one_mul _
    have h3 : ‖x‖ ≤ ‖((1 : E →L[ℂ] E) + t • Y) x‖ + ‖t • Y x‖ := by
      conv_lhs => rw [h1]
      exact norm_sub_le _ _
    linarith
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, IsUnit ((1 : E →L[ℂ] E) + t • Y) := fun t ht => by
    refine isUnit_of_injective fun x hx => ?_
    have := hlow t ht x
    rw [hx, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  have hinv : ∀ t ∈ Icc (0 : ℝ) 1, ‖Ring.inverse ((1 : E →L[ℂ] E) + t • Y)‖ ≤ 2 := fun t ht => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    refine (hlow t ht _).trans (le_of_eq ?_)
    congr 2
    exact congrArg (fun T : E →L[ℂ] E => T x) (Ring.mul_inverse_cancel _ (hu t ht))
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => ld ((1 : E →L[ℂ] E) + t • Y))
      (tr E (Ring.inverse ((1 : E →L[ℂ] E) + t • Y) * Y)).re (Icc 0 1) t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => (1 : E →L[ℂ] E) + t • Y) Y t := by
      simpa using ((hasDerivAt_id t).smul_const Y).const_add (1 : E →L[ℂ] E)
    have h2 := HasFDerivAt.comp_hasDerivAt (l := ld) t
      ((ld_contDiffAt (hu t ht)).differentiableAt (by simp)).hasFDerivAt h1
    rw [ld_deriv (hu t ht)] at h2
    exact h2.hasDerivWithinAt
  have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖(tr E (Ring.inverse ((1 : E →L[ℂ] E) + t • Y) * Y)).re‖ ≤ 2 * r * ‖Y‖ := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have h1 : tr E (Ring.inverse ((1 : E →L[ℂ] E) + t • Y) * Y) =
        tr E (P * (Ring.inverse ((1 : E →L[ℂ] E) + t • Y) * Y)) := by
      rw [tr_comm P, mul_assoc, hY]
    rw [h1, Real.norm_eq_abs]
    refine (abs_re_le_norm _).trans ((norm_tr_proj_mul_le hP _).trans ?_)
    calc r * ‖Ring.inverse ((1 : E →L[ℂ] E) + t • Y) * Y‖ ≤ r * (2 * ‖Y‖) := by
          refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right (hinv t ht') (norm_nonneg _)
      _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  refine ⟨by simpa using hu 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
  simpa [ld_one, Real.norm_eq_abs] using h

/-- **A compression close to a scalar.** -/
theorem ld_cmp_close {P N : E →L[ℂ] E} (hP : IsStarProjection P) {m ε : ℝ} (hm : 0 < m)
    (h : ‖P * N * P - (m : ℂ) • P‖ ≤ ε) (hε : ε ≤ m / 2) : IsUnit (cmp P N) ∧
      |ld (cmp P N) - Module.finrank ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) * Real.log m| ≤
        2 * Module.finrank ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) * (ε / m) := by
  have p1 : P * P = P := hP.isIdempotentElem.eq
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  set Y : E →L[ℂ] E := (m : ℂ)⁻¹ • (P * N * P - (m : ℂ) • P) with hYdef
  have hYn : ‖Y‖ ≤ ε / m := by
    rw [hYdef, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hm.le, inv_mul_eq_div]
    gcongr
  have hY1 : Y * P = Y := by
    rw [hYdef, smul_mul_assoc, sub_mul, smul_mul_assoc, p1, mul_assoc (P * N), p1]
  have hY2 : P * Y = Y := by
    rw [hYdef, mul_smul_comm, mul_sub, mul_smul_comm, p1, ← mul_assoc, ← mul_assoc, p1]
  have hY3 : ‖Y‖ ≤ 1 / 2 := hYn.trans (by rw [div_le_iff₀ hm]; linarith)
  obtain ⟨u1, l1⟩ := ld_scalar hP hm
  obtain ⟨u2, l2⟩ := ld_one_add_le hP hY1 hY3
  have e1 : cmp P N = ((m : ℂ) • P + (1 - P)) * (1 + Y) := by
    have : ((m : ℂ) • P + (1 - P)) * (1 + Y) = (m : ℂ) • P + (1 - P) + (m : ℂ) • (P * Y) + (Y - P * Y) := by
      simp only [add_mul, mul_add, mul_one, one_mul, smul_mul_assoc, sub_mul]
      abel
    rw [this, hY2, sub_self, add_zero, hYdef, smul_smul, mul_inv_cancel₀ hm', one_smul, cmp]
    abel
  refine ⟨e1 ▸ u1.mul u2, ?_⟩
  rw [e1, ld_mul u1 u2, l1, tr_proj hP, natCast_re, add_sub_cancel_left]
  refine l2.trans ?_
  gcongr

/-! ### The determinant near a zero of the map -/

/-- **The singular point.** At `ζ₀` the operator `T` vanishes on the range of `Φ ζ₀`, but the derivatives of
the sections do not vanish. Then the logarithm of the determinant is `2 r log |ζ - ζ₀|` up to a smooth
function. -/
theorem HolFam.singular {Φ : ℂ → E →L[ℂ] E} {Ω U : Set ℂ} (h : HolFam Φ Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    {ζ₀ : ℂ} (h0 : ζ₀ ∈ U) (hn : ∀ ζ ∈ U, ‖Φ ζ - Φ ζ₀‖ ≤ 1 / 4) {T : E →L[ℂ] E} (hT : T * Φ ζ₀ = 0)
    (hinj : ∀ ψ : ℂ → E, DifferentiableAt ℂ ψ ζ₀ → (∀ᶠ ζ in 𝓝 ζ₀, Φ ζ (ψ ζ) = ψ ζ) →
      T (deriv ψ ζ₀) = 0 → ψ ζ₀ = 0) :
    ∃ v : ℂ → ℝ, ContDiffAt ℝ ∞ v ζ₀ ∧ ∀ᶠ ζ in 𝓝 ζ₀, ζ ≠ ζ₀ → IsUnit (cmp (Φ ζ) (star T * T)) ∧
      ld (cmp (Φ ζ) (star T * T)) = 2 * (tr E (Φ ζ₀)).re * Real.log ‖ζ - ζ₀‖ + v ζ := by
  obtain ⟨s, hs, hs0, hr⟩ := h.exists_frame hU hUΩ h0 hn
  have p0 := h.proj ζ₀ (hUΩ h0)
  have hUn : U ∈ 𝓝 ζ₀ := hU.mem_nhds h0
  have hTs : DifferentiableOn ℂ (fun ζ => T * s ζ) U := (differentiableOn_const T).mul hs
  set q : ℂ → E →L[ℂ] E := dslope (fun ζ => T * s ζ) ζ₀ with hq
  have hqd : DifferentiableOn ℂ q U := (Complex.differentiableOn_dslope hUn).2 hTs
  have hq0 : q ζ₀ = T * deriv s ζ₀ := by
    rw [hq, dslope_same]
    exact ((hs.differentiableAt hUn).hasDerivAt.const_mul T).deriv
  have hqs : ∀ ζ, T * s ζ = (ζ - ζ₀) • q ζ := fun ζ => by
    rw [hq, sub_smul_dslope, hs0, hT, sub_zero]
  have hdP : deriv s ζ₀ * Φ ζ₀ = deriv s ζ₀ := by
    have h1 : HasDerivAt (fun z => s z * Φ ζ₀) (deriv s ζ₀ * Φ ζ₀) ζ₀ :=
      (hs.differentiableAt hUn).hasDerivAt.mul_const _
    have h2 : (fun z => s z * Φ ζ₀) =ᶠ[𝓝 ζ₀] s := by
      filter_upwards [hUn] with y hy using (hr y hy).2.1
    exact h1.unique ((hs.differentiableAt hUn).hasDerivAt.congr_of_eventuallyEq h2)
  have hqP : ∀ ζ ∈ U, q ζ * Φ ζ₀ = q ζ := fun ζ hζ => by
    rcases eq_or_ne ζ ζ₀ with rfl | hne
    · rw [hq0, mul_assoc, hdP]
    · have h1 : ζ - ζ₀ ≠ 0 := sub_ne_zero.2 hne
      have h2 : q ζ = (ζ - ζ₀)⁻¹ • (T * s ζ) := by rw [hqs, smul_smul, inv_mul_cancel₀ h1, one_smul]
      rw [h2, smul_mul_assoc, mul_assoc, (hr ζ hζ).2.1]
  have i0 : Φ ζ₀ * Φ ζ₀ = Φ ζ₀ := p0.isIdempotentElem.eq
  have hC : star (1 - Φ ζ₀) = 1 - Φ ζ₀ := p0.one_sub.isSelfAdjoint.star_eq
  -- the Gram matrix of the quotient is invertible at `ζ₀`
  have uq : IsUnit (star (q ζ₀) * 1 * q ζ₀ + (1 - Φ ζ₀)) := by
    refine isUnit_of_injective fun x hx => ?_
    have h1 : ‖q ζ₀ x‖ ^ 2 + ‖(1 - Φ ζ₀) x‖ ^ 2 = 0 := by
      have h2 : ⟪x, (star (q ζ₀) * 1 * q ζ₀ + (1 - Φ ζ₀)) x⟫_ℂ = 0 := by rw [hx, inner_zero_right]
      have h3 : ⟪x, (star (q ζ₀) * 1 * q ζ₀) x⟫_ℂ = ((‖q ζ₀ x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_one]
        change ⟪x, star (q ζ₀) (q ζ₀ x)⟫_ℂ = _
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      have h4 : ⟪x, (1 - Φ ζ₀) x⟫_ℂ = ((‖(1 - Φ ζ₀) x‖ ^ 2 : ℝ) : ℂ) := by
        have h5 : (1 - Φ ζ₀) x = star (1 - Φ ζ₀) ((1 - Φ ζ₀) x) := by
          rw [hC]
          exact congrArg (fun T : E →L[ℂ] E => T x) p0.one_sub.isIdempotentElem.eq.symm
        conv_lhs => rw [h5, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      rw [add_apply, inner_add_right, h3, h4] at h2
      exact_mod_cast h2
    have h2 : q ζ₀ x = 0 := by
      have : ‖q ζ₀ x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖q ζ₀ x‖, sq_nonneg ‖(1 - Φ ζ₀) x‖]
      exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 this)
    have h3 : Φ ζ₀ x = x := by
      have h4 : ‖(1 - Φ ζ₀) x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖q ζ₀ x‖, sq_nonneg ‖(1 - Φ ζ₀) x‖]
      have h5 : (1 - Φ ζ₀) x = 0 := norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h4)
      have h6 : x - Φ ζ₀ x = 0 := h5
      exact (sub_eq_zero.1 h6).symm
    have hψ : HasDerivAt (fun ζ => s ζ x) (deriv s ζ₀ x) ζ₀ := by
      have := (hs.differentiableAt hUn).hasDerivAt.clm_apply (hasDerivAt_const ζ₀ x)
      simpa using this
    have h4 := hinj (fun ζ => s ζ x) hψ.differentiableAt (by
      filter_upwards [hUn] with ζ hζ
      exact congrArg (fun T : E →L[ℂ] E => T x) (hr ζ hζ).2.2.1) (by
        rw [hψ.deriv]
        rw [hq0] at h2
        exact h2)
    simp only [hs0] at h4
    rw [← h3, h4]
  have o1 := units_open hU (gram_continuousOn hqd 1 (1 - Φ ζ₀))
  have o2 := units_open hU (gram_continuousOn hs 1 (1 - Φ ζ₀))
  have m1 : ζ₀ ∈ U ∩ {ζ | IsUnit (star (q ζ) * 1 * q ζ + (1 - Φ ζ₀))} := ⟨h0, uq⟩
  have m2 : ζ₀ ∈ U ∩ {ζ | IsUnit (star (s ζ) * 1 * s ζ + (1 - Φ ζ₀))} := ⟨h0, by
    change IsUnit _
    rw [hs0, p0.isSelfAdjoint.star_eq, mul_one, i0, add_sub_cancel]
    exact isUnit_one⟩
  have c1 := (laplacian_gram o1 (hqd.mono inter_subset_left) (star_one _) hC (fun ζ hζ => hζ.2) m1).1
  have c2 := (laplacian_gram o2 (hs.mono inter_subset_left) (star_one _) hC (fun ζ hζ => hζ.2) m2).1
  refine ⟨fun ζ => ld (star (q ζ) * 1 * q ζ + (1 - Φ ζ₀)) - ld (star (s ζ) * 1 * s ζ + (1 - Φ ζ₀)),
    c1.sub c2, ?_⟩
  have hsc : ContinuousAt s ζ₀ := (hs.differentiableAt hUn).continuousAt
  filter_upwards [ld_cmp_eventually hU h0 (fun ζ hζ => h.proj ζ (hUΩ hζ)) (h.diffAt (hUΩ h0)).continuousAt
    hsc hs0 (fun ζ hζ => (hr ζ hζ).2.2.1) (fun ζ hζ => (hr ζ hζ).2.1), o1.mem_nhds m1] with ζ e1 e2 hne
  have hz : 0 < ‖ζ - ζ₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨u3, l3⟩ := ld_scalar p0 (by positivity : 0 < ‖ζ - ζ₀‖ ^ 2)
  have fac : star (s ζ) * (star T * T) * s ζ + (1 - Φ ζ₀) =
      (star (q ζ) * 1 * q ζ + (1 - Φ ζ₀)) * (((‖ζ - ζ₀‖ ^ 2 : ℝ) : ℂ) • Φ ζ₀ + (1 - Φ ζ₀)) := by
    have a1 : star (s ζ) * (star T * T) * s ζ = ((‖ζ - ζ₀‖ ^ 2 : ℝ) : ℂ) • (star (q ζ) * q ζ) := by
      have : star (s ζ) * (star T * T) * s ζ = star (T * s ζ) * (T * s ζ) := by
        rw [star_mul]; noncomm_ring
      rw [this, hqs, star_smul, smul_mul_smul_comm]
      congr 1
      change conj (ζ - ζ₀) * (ζ - ζ₀) = _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have a2 : (star (q ζ) * 1 * q ζ + (1 - Φ ζ₀)) * (((‖ζ - ζ₀‖ ^ 2 : ℝ) : ℂ) • Φ ζ₀ + (1 - Φ ζ₀)) =
        ((‖ζ - ζ₀‖ ^ 2 : ℝ) : ℂ) • (star (q ζ) * (q ζ * Φ ζ₀)) + star (q ζ) * (q ζ - q ζ * Φ ζ₀) +
          ((‖ζ - ζ₀‖ ^ 2 : ℝ) : ℂ) • (Φ ζ₀ - Φ ζ₀ * Φ ζ₀) + (1 - Φ ζ₀ - (Φ ζ₀ - Φ ζ₀ * Φ ζ₀)) := by
      simp only [mul_add, add_mul, mul_smul_comm, mul_one, sub_mul, mul_sub, one_mul, mul_assoc]
      module
    rw [a1, a2, hqP ζ e2.1, i0]
    simp
  obtain ⟨g1, g2⟩ := e1.2 (star T * T) (by rw [fac]; exact e2.2.mul u3)
  refine ⟨g1, ?_⟩
  rw [g2, fac, ld_mul e2.2 u3, l3, Real.log_pow]
  push_cast
  ring

end Aux

end Mass

namespace Mass

/-! ### Integration by parts for compactly supported functions -/

section Parts

theorem continuous_mul_tsupport {η h : ℂ → ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hη : Continuous η)
    (hs : tsupport η ⊆ Ω) (hh : ContinuousOn h Ω) : Continuous fun x => η x * h x := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport η
  · exact hη.continuousAt.mul (hh.continuousAt (hΩ.mem_nhds (hs hx)))
  · have h1 : (fun x => η x * h x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact h1.continuousAt

theorem integrable_mul_tsupport {η h : ℂ → ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hη : Continuous η)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) (hh : ContinuousOn h Ω) :
    Integrable fun x => η x * h x :=
  (continuous_mul_tsupport hΩ hη hs hh).integrable_of_hasCompactSupport hc.mul_right

theorem fderiv_tsupport (η : ℂ → ℝ) (v : ℂ) : tsupport (fun x => fderiv ℝ η x v) ⊆ tsupport η :=
  tsupport_fderiv_apply_subset ℝ v

theorem parts {η h : ℂ → ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ Ω) (hh : ContDiffOn ℝ ∞ h Ω) (v : ℂ) :
    ∫ x, η x * fderiv ℝ h x v = -∫ x, fderiv ℝ η x v * h x := by
  have h1 : Continuous fun x => fderiv ℝ η x v := (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
  · exact integrable_mul_tsupport hΩ h1 (hc.fderiv_apply ℝ v) ((fderiv_tsupport η v).trans hs) hh.continuousOn
  · exact integrable_mul_tsupport hΩ hη.continuous hc hs
      ((hh.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const)
  · exact integrable_mul_tsupport hΩ hη.continuous hc hs hh.continuousOn
  · exact fun x _ => (hη.differentiable (by simp)) x
  · exact fun x hx => (hh.contDiffAt (hΩ.mem_nhds (hs hx))).differentiableAt (by simp)

/-- **Green's formula** for a function with compact support. -/
theorem green {η h : ℂ → ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ Ω) (hh : ContDiffOn ℝ ∞ h Ω) : ∫ x, η x * Δ h x = ∫ x, h x * Δ η x := by
  have hlap : ∀ (f : ℂ → ℝ) (U : Set ℂ), IsOpen U → ContDiffOn ℝ ∞ f U → ∀ x ∈ U,
      Δ f x = fderiv ℝ (fun y => fderiv ℝ f y 1) x 1 + fderiv ℝ (fun y => fderiv ℝ f y I) x I := by
    intro f U hU hf x hx
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      ((hf.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have hdh : ∀ v : ℂ, ContDiffOn ℝ ∞ (fun y => fderiv ℝ h y v) Ω := fun v =>
    (hh.fderiv_of_isOpen hΩ (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hdη : ∀ v : ℂ, ContDiff ℝ ∞ (fun y => fderiv ℝ η y v) := fun v =>
    (hη.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hsv : ∀ v : ℂ, tsupport (fun x => fderiv ℝ η x v) ⊆ Ω := fun v => (fderiv_tsupport η v).trans hs
  have hcv : ∀ v : ℂ, HasCompactSupport (fun x => fderiv ℝ η x v) := fun v => hc.fderiv_apply ℝ v
  have i1 : ∀ v : ℂ, Integrable fun x => η x * fderiv ℝ (fun y => fderiv ℝ h y v) x v := fun v =>
    integrable_mul_tsupport hΩ hη.continuous hc hs
      (((hdh v).continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const)
  have i2 : ∀ v : ℂ, Integrable fun x => fderiv ℝ (fun y => fderiv ℝ η y v) x v * h x := fun v =>
    integrable_mul_tsupport hΩ (((hdη v).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hcv v).fderiv_apply ℝ v) ((fderiv_tsupport _ v).trans (hsv v)) hh.continuousOn
  have e1 : ∫ x, η x * Δ h x = ∫ x, (η x * fderiv ℝ (fun y => fderiv ℝ h y 1) x 1 +
      η x * fderiv ℝ (fun y => fderiv ℝ h y I) x I) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport η
    · simp only [hlap h Ω hΩ hh x (hs hx), mul_add]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul, add_zero]
  have e2 : ∫ x, h x * Δ η x = ∫ x, (fderiv ℝ (fun y => fderiv ℝ η y 1) x 1 * h x +
      fderiv ℝ (fun y => fderiv ℝ η y I) x I * h x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hlap η univ isOpen_univ hη.contDiffOn x (mem_univ x)]
    ring
  have e3 : ∀ v : ℂ, ∫ x, η x * fderiv ℝ (fun y => fderiv ℝ h y v) x v =
      ∫ x, fderiv ℝ (fun y => fderiv ℝ η y v) x v * h x := fun v => by
    have p1 := parts hΩ hη hc hs (hdh v) v
    have p2 := parts hΩ (hdη v) (hcv v) (hsv v) hh v
    rw [p1, p2, neg_neg]
  rw [e1, e2, integral_add (i1 1) (i1 I), integral_add (i2 1) (i2 I), e3, e3]

end Parts

/-! ### The trace form is closed -/

section Closed

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The trace of the curvature. -/
def cur (Φ : V → E →L[ℂ] E) (z u v : V) : ℝ := (tr E (chern Φ z u v)).re

theorem tr_three {P A B C : E →L[ℂ] E} (hP : P * P = P) (hA : A = P * A + A * P) (hB : B = P * B + B * P)
    (hC : C = P * C + C * P) : tr E (A * B * C) = 0 := by
  have a1 : P * A = A * (1 - P) := by rw [mul_sub, mul_one, eq_sub_iff_add_eq]; exact hA.symm
  have b1 : (1 - P) * B = B * P := by
    rw [sub_mul, one_mul, sub_eq_iff_eq_add']; exact hB
  have c1 : P * C = C * (1 - P) := by rw [mul_sub, mul_one, eq_sub_iff_add_eq]; exact hC.symm
  have h1 : P * (A * B * C) = A * B * C * (1 - P) := by
    calc P * (A * B * C) = (P * A) * B * C := by noncomm_ring
      _ = A * ((1 - P) * B) * C := by rw [a1]; noncomm_ring
      _ = A * B * (P * C) := by rw [b1]; noncomm_ring
      _ = _ := by rw [c1]; noncomm_ring
  have h2 : P * (A * B * C) = P * (A * B * C) * (1 - P) := by
    calc P * (A * B * C) = (P * P) * (A * B * C) := by rw [hP]
      _ = P * (P * (A * B * C)) := by noncomm_ring
      _ = P * (A * B * C * (1 - P)) := by rw [h1]
      _ = _ := by noncomm_ring
  have h3 : tr E (P * (A * B * C)) = 0 := by
    have h4 : tr E (P * (A * B * C) * (1 - P)) = 0 := by
      rw [tr_comm, ← mul_assoc, sub_mul, one_mul, hP, sub_self, zero_mul, map_zero]
    rw [h2, h4]
  have h4 : tr E (A * B * C) = tr E (A * B * C * (1 - P)) + tr E (A * B * C * P) := by
    rw [← map_add]
    congr 1
    noncomm_ring
  rw [h4, ← h1, h3, tr_comm, h3, add_zero]

theorem cur_eq {Φ : V → E →L[ℂ] E} {z : V} (hP : IsStarProjection (Φ z)) (u v : V) :
    cur Φ z u v = ((I / (2 * Real.pi)) * tr E (Φ z * (fderiv ℝ Φ z u * fderiv ℝ Φ z v -
      fderiv ℝ Φ z v * fderiv ℝ Φ z u))).re := by
  rw [cur, chern, curvature, map_smul, smul_eq_mul, tr_comm, ← mul_assoc, hP.isIdempotentElem.eq]

theorem cur_antisymm (Φ : V → E →L[ℂ] E) (z u v : V) : cur Φ z u v = -cur Φ z v u := by
  have : chern Φ z u v = -chern Φ z v u := by
    rw [chern, chern, curvature, curvature, ← smul_neg]
    congr 1
    noncomm_ring
  rw [cur, cur, this, map_neg, neg_re]

theorem cur_contDiffOn {Φ : V → E →L[ℂ] E} {W : Set V} (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W) (u v : V) :
    ContDiffOn ℝ ∞ (fun z => cur Φ z u v) W := by
  have h1 : ∀ w : V, ContDiffOn ℝ ∞ (fun z => fderiv ℝ Φ z w) W := fun w =>
    (hΦ.fderiv_of_isOpen hW (m := ∞) (by simp)).clm_apply contDiffOn_const
  have h2 : ContDiffOn ℝ ∞ (fun z => chern Φ z u v) W := by
    unfold chern curvature
    exact ((hΦ.mul (((h1 u).mul (h1 v)).sub ((h1 v).mul (h1 u)))).mul hΦ).const_smul (I / (2 * Real.pi) : ℂ)
  exact (reCLM.contDiff.comp_contDiffOn (((tr E).restrictScalars ℝ).contDiff.comp_contDiffOn h2))

/-- **The trace form is closed.** -/
theorem cur_closed {Φ : V → E →L[ℂ] E} {W : Set V} (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (hP : ∀ z ∈ W, IsStarProjection (Φ z)) {z : V} (hz : z ∈ W) (u v w : V) :
    fderiv ℝ (fun z => cur Φ z u v) z w + fderiv ℝ (fun z => cur Φ z v w) z u +
      fderiv ℝ (fun z => cur Φ z w u) z v = 0 := by
  have hΦz : ContDiffAt ℝ ∞ Φ z := hΦ.contDiffAt (hW.mem_nhds hz)
  have hd : DifferentiableAt ℝ Φ z := hΦz.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ Φ) z :=
    ((hΦ.fderiv_of_isOpen hW (m := ∞) (by simp)).contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
  have hsym : ∀ a b, fderiv ℝ (fderiv ℝ Φ) z a b = fderiv ℝ (fderiv ℝ Φ) z b a :=
    fun a b => (hΦz.isSymmSndFDerivAt (by simp)) a b
  have hda : ∀ a, DifferentiableAt ℝ (fun y => fderiv ℝ Φ y a) z := fun a =>
    hd2.clm_apply (differentiableAt_const _)
  have hdab : ∀ a b, fderiv ℝ (fun y => fderiv ℝ Φ y a) z b = fderiv ℝ (fderiv ℝ Φ) z b a := fun a b => by
    rw [fderiv_clm_apply hd2 (differentiableAt_const _)]
    simp
  have hPz : ∀ᶠ y in 𝓝 z, IsStarProjection (Φ y) := by
    filter_upwards [hW.mem_nhds hz] with y hy using hP y hy
  have hoff : ∀ a, fderiv ℝ Φ z a = Φ z * fderiv ℝ Φ z a + fderiv ℝ Φ z a * Φ z := fun a =>
    (proj_deriv hd hPz a).1
  have pp := (hP z hz).isIdempotentElem.eq
  have key : ∀ a b c, fderiv ℝ (fun z => cur Φ z a b) z c = ((I / (2 * Real.pi)) *
      tr E (Φ z * (fderiv ℝ Φ z a * fderiv ℝ (fderiv ℝ Φ) z c b + fderiv ℝ (fderiv ℝ Φ) z c a * fderiv ℝ Φ z b -
        (fderiv ℝ Φ z b * fderiv ℝ (fderiv ℝ Φ) z c a + fderiv ℝ (fderiv ℝ Φ) z c b * fderiv ℝ Φ z a)))).re := by
    intro a b c
    have h1 : (fun z => cur Φ z a b) =ᶠ[𝓝 z] fun y => ((I / (2 * Real.pi)) * tr E (Φ y *
        (fderiv ℝ Φ y a * fderiv ℝ Φ y b - fderiv ℝ Φ y b * fderiv ℝ Φ y a))).re := by
      filter_upwards [hPz] with y hy using cur_eq hy a b
    have d1 : DifferentiableAt ℝ (fun y => fderiv ℝ Φ y a * fderiv ℝ Φ y b) z := (hda a).mul (hda b)
    have d2 : DifferentiableAt ℝ (fun y => fderiv ℝ Φ y b * fderiv ℝ Φ y a) z := (hda b).mul (hda a)
    have d3 : DifferentiableAt ℝ (fun y => fderiv ℝ Φ y a * fderiv ℝ Φ y b - fderiv ℝ Φ y b * fderiv ℝ Φ y a) z :=
      d1.sub d2
    have d4 := hd.mul d3
    let l : (E →L[ℂ] E) →L[ℝ] ℝ := reCLM.comp ((((I / (2 * Real.pi) : ℂ)) • tr E).restrictScalars ℝ)
    have h2 : HasFDerivAt (fun y => ((I / (2 * Real.pi)) * tr E (Φ y *
        (fderiv ℝ Φ y a * fderiv ℝ Φ y b - fderiv ℝ Φ y b * fderiv ℝ Φ y a))).re)
        (l.comp (fderiv ℝ (fun y => Φ y * (fderiv ℝ Φ y a * fderiv ℝ Φ y b - fderiv ℝ Φ y b * fderiv ℝ Φ y a)) z)) z :=
      l.hasFDerivAt.comp z d4.hasFDerivAt
    rw [h1.fderiv_eq, h2.fderiv]
    change ((I / (2 * Real.pi)) * tr E (fderiv ℝ (fun y => Φ y * (fderiv ℝ Φ y a * fderiv ℝ Φ y b -
      fderiv ℝ Φ y b * fderiv ℝ Φ y a)) z c)).re = _
    rw [fderiv_mul_apply hd d3, map_add]
    have h3 : tr E (fderiv ℝ Φ z c * (fderiv ℝ Φ z a * fderiv ℝ Φ z b - fderiv ℝ Φ z b * fderiv ℝ Φ z a)) = 0 := by
      rw [mul_sub, map_sub, ← mul_assoc, ← mul_assoc, tr_three pp (hoff c) (hoff a) (hoff b),
        tr_three pp (hoff c) (hoff b) (hoff a), sub_zero]
    have h4 : fderiv ℝ (fun y => fderiv ℝ Φ y a * fderiv ℝ Φ y b - fderiv ℝ Φ y b * fderiv ℝ Φ y a) z c =
        fderiv ℝ Φ z a * fderiv ℝ (fderiv ℝ Φ) z c b + fderiv ℝ (fderiv ℝ Φ) z c a * fderiv ℝ Φ z b -
          (fderiv ℝ Φ z b * fderiv ℝ (fderiv ℝ Φ) z c a + fderiv ℝ (fderiv ℝ Φ) z c b * fderiv ℝ Φ z a) := by
      have h5 : fderiv ℝ (fun y => fderiv ℝ Φ y a * fderiv ℝ Φ y b - fderiv ℝ Φ y b * fderiv ℝ Φ y a) z = _ :=
        fderiv_fun_sub d1 d2
      rw [h5, sub_apply, fderiv_mul_apply (hda a) (hda b), fderiv_mul_apply (hda b) (hda a), hdab, hdab]
    rw [h3, add_zero, h4]
  rw [key, key, key, ← add_re, ← add_re, ← mul_add, ← mul_add, ← map_add, ← map_add, hsym w v, hsym w u,
    hsym v u]
  have : ∀ X Y Z : E →L[ℂ] E, X + Y + Z = 0 → ((I / (2 * Real.pi)) * tr E (X + Y + Z)).re = 0 :=
    fun X Y Z h => by rw [h, map_zero, mul_zero, zero_re]
  refine this _ _ _ ?_
  noncomm_ring

end Closed

end Mass

namespace Mass

/-! ### The change of a smoothed curvature under a motion -/

section Change

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

/-- **Stokes' theorem for a motion**: the integral of the curvature against a test function changes only
through the mixed components on the support of the derivative of the test function. -/
theorem stokes_change {Φ : ℂ × ℝ → E →L[ℂ] E} {Ω : Set ℂ} {J : Set ℝ} (hΩ : IsOpen Ω) (hJ : IsOpen J)
    (hJ1 : Icc 0 1 ⊆ J) (hΦ : ContDiffOn ℝ ∞ Φ (Ω ×ˢ J)) (hP : ∀ z ∈ Ω ×ˢ J, IsStarProjection (Φ z))
    {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) {δ : ℝ}
    (hδ : ∀ x ∈ tsupport η, fderiv ℝ η x ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ ξ : ℂ,
      |cur Φ (x, t) (ξ, 0) (0, 1)| ≤ δ * ‖ξ‖) :
    |∫ x, η x * (cur Φ (x, 1) (1, 0) (I, 0) - cur Φ (x, 0) (1, 0) (I, 0))| ≤
      δ * ∫ x, (|fderiv ℝ η x 1| + |fderiv ℝ η x I|) := by
  have hW : IsOpen (Ω ×ˢ J) := hΩ.prod hJ
  set w : ℂ × ℝ → ℝ := fun z => cur Φ z (1, 0) (I, 0) with hw
  have hws : ContDiffOn ℝ ∞ w (Ω ×ˢ J) := cur_contDiffOn hW hΦ _ _
  have hκ : ∀ ξ : ℂ, ContDiffOn ℝ ∞ (fun z => cur Φ z (ξ, 0) (0, 1)) (Ω ×ˢ J) := fun ξ =>
    cur_contDiffOn hW hΦ _ _
  have hslice : ∀ (f : ℂ × ℝ → ℝ), ContDiffOn ℝ ∞ f (Ω ×ˢ J) → ∀ t ∈ J, ContDiffOn ℝ ∞ (fun x => f (x, t)) Ω :=
    fun f hf t ht => hf.comp (contDiff_prodMk_left t).contDiffOn fun x hx => ⟨hx, ht⟩
  -- the derivative in the time
  have hdt : ContDiffOn ℝ ∞ (fun z => fderiv ℝ w z (0, 1)) (Ω ×ˢ J) :=
    (hws.fderiv_of_isOpen hW (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hder : ∀ x ∈ Ω, ∀ t ∈ J, HasDerivAt (fun t => w (x, t)) (fderiv ℝ w (x, t) (0, 1)) t := by
    intro x hx t ht
    have h1 : HasFDerivAt w (fderiv ℝ w (x, t)) (x, t) :=
      ((hws.contDiffAt (hW.mem_nhds ⟨hx, ht⟩)).differentiableAt (by simp)).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (l := w) (f := fun t : ℝ => (x, t)) t h1
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hJd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => ∫ x, η x * w (x, t))
      (∫ x, η x * fderiv ℝ w (x, t) (0, 1)) t := by
    intro t ht
    obtain ⟨ε, hε, hεJ⟩ := Metric.isOpen_iff.1 hJ t (hJ1 ht)
    have hcb : Metric.closedBall t (ε / 2) ⊆ J :=
      (Metric.closedBall_subset_ball (by linarith)).trans hεJ
    have hcomp : IsCompact (tsupport η ×ˢ Metric.closedBall t (ε / 2)) := hc.prod (isCompact_closedBall _ _)
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
      (hdt.continuousOn.mono (prod_mono hs hcb))
    have hb : Metric.ball t (ε / 2) ∈ 𝓝 t := Metric.ball_mem_nhds _ (by positivity)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume)
      (F := fun t x => η x * w (x, t)) (F' := fun t x => η x * fderiv ℝ w (x, t) (0, 1))
      (bound := fun x => |η x| * C) hb ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [hb] with t' ht'
      exact (continuous_mul_tsupport hΩ hη.continuous hs
        (hslice w hws t' (hcb (Metric.ball_subset_closedBall ht'))).continuousOn).aestronglyMeasurable
    · exact integrable_mul_tsupport hΩ hη.continuous hc hs (hslice w hws t (hJ1 ht)).continuousOn
    · exact (continuous_mul_tsupport hΩ hη.continuous hs
        (hslice _ hdt t (hJ1 ht)).continuousOn).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x t' ht' => ?_
      rw [norm_mul, Real.norm_eq_abs]
      by_cases hx : x ∈ tsupport η
      · exact mul_le_mul_of_nonneg_left (hC (x, t') ⟨hx, Metric.ball_subset_closedBall ht'⟩) (abs_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hx]; simp
    · exact ((hη.continuous.integrable_of_hasCompactSupport hc).abs).mul_const C
    · refine Filter.Eventually.of_forall fun x t' ht' => ?_
      by_cases hx : x ∈ tsupport η
      · exact (hder x (hs hx) t' (hcb (Metric.ball_subset_closedBall ht'))).const_mul (η x)
      · rw [image_eq_zero_of_notMem_tsupport hx]
        simpa using hasDerivAt_const t' (0 : ℝ)
  -- the closed form
  have hcl : ∀ x ∈ Ω, ∀ t ∈ J, fderiv ℝ w (x, t) (0, 1) =
      fderiv ℝ (fun x => cur Φ (x, t) (1, 0) (0, 1)) x I - fderiv ℝ (fun x => cur Φ (x, t) (I, 0) (0, 1)) x 1 := by
    intro x hx t ht
    have h1 := cur_closed hW hΦ hP (z := (x, t)) ⟨hx, ht⟩ (1, 0) (I, 0) (0, 1)
    have h2 : (fun z => cur Φ z (0, 1) (1, 0)) = fun z => -cur Φ z (1, 0) (0, 1) := by
      funext z
      exact cur_antisymm Φ z _ _
    have h3 : ∀ ξ v : ℂ, fderiv ℝ (fun x => cur Φ (x, t) (ξ, 0) (0, 1)) x v =
        fderiv ℝ (fun z => cur Φ z (ξ, 0) (0, 1)) (x, t) (v, 0) := by
      intro ξ v
      have a1 : HasFDerivAt (fun z => cur Φ z (ξ, 0) (0, 1))
          (fderiv ℝ (fun z => cur Φ z (ξ, 0) (0, 1)) (x, t)) (x, t) :=
        (((hκ ξ).contDiffAt (hW.mem_nhds ⟨hx, ht⟩)).differentiableAt (by simp)).hasFDerivAt
      have a2 : HasFDerivAt (fun x : ℂ => (x, t)) (ContinuousLinearMap.inl ℝ ℂ ℝ) x :=
        hasFDerivAt_prodMk_left x t
      have a3 : HasFDerivAt (fun x => cur Φ (x, t) (ξ, 0) (0, 1)) _ x :=
        HasFDerivAt.comp (g := fun z => cur Φ z (ξ, 0) (0, 1)) (f := fun x : ℂ => (x, t)) x a1 a2
      rw [a3.fderiv]
      rfl
    rw [h2] at h1
    have h4 : fderiv ℝ (fun z => -cur Φ z (1, 0) (0, 1)) (x, t) (I, 0) =
        -fderiv ℝ (fun z => cur Φ z (1, 0) (0, 1)) (x, t) (I, 0) := by
      rw [fderiv_fun_neg]; rfl
    rw [h4] at h1
    rw [h3, h3]
    change fderiv ℝ (fun z => cur Φ z (1, 0) (I, 0)) (x, t) (0, 1) = _
    linarith
  have hint : Integrable fun x => |fderiv ℝ η x 1| + |fderiv ℝ η x I| := by
    have : ∀ v : ℂ, Integrable fun x => fderiv ℝ η x v := fun v =>
      ((hη.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hc.fderiv_apply ℝ v)
    exact (this 1).abs.add (this I).abs
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖∫ x, η x * fderiv ℝ w (x, t) (0, 1)‖ ≤
      δ * ∫ x, (|fderiv ℝ η x 1| + |fderiv ℝ η x I|) := by
    intro t ht
    have ht' := hJ1 ht
    have k := fun ξ => hslice _ (hκ ξ) t ht'
    have dk : ∀ ξ v : ℂ, ContinuousOn (fun x => fderiv ℝ (fun x => cur Φ (x, t) (ξ, 0) (0, 1)) x v) Ω :=
      fun ξ v => ((k ξ).continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const
    have e1 : ∫ x, η x * fderiv ℝ w (x, t) (0, 1) =
        ∫ x, (fderiv ℝ η x 1 * cur Φ (x, t) (I, 0) (0, 1) - fderiv ℝ η x I * cur Φ (x, t) (1, 0) (0, 1)) := by
      have e2 : ∫ x, η x * fderiv ℝ w (x, t) (0, 1) =
          ∫ x, (η x * fderiv ℝ (fun x => cur Φ (x, t) (1, 0) (0, 1)) x I -
            η x * fderiv ℝ (fun x => cur Φ (x, t) (I, 0) (0, 1)) x 1) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ tsupport η
        · simp only [hcl x (hs hx) t ht', mul_sub]
        · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul, sub_zero]
      have hv : ∀ v : ℂ, Continuous fun x => fderiv ℝ η x v := fun v =>
        (hη.continuous_fderiv (by simp)).clm_apply continuous_const
      rw [e2, integral_sub (integrable_mul_tsupport hΩ hη.continuous hc hs (dk 1 I))
        (integrable_mul_tsupport hΩ hη.continuous hc hs (dk I 1)), parts hΩ hη hc hs (k 1) I,
        parts hΩ hη hc hs (k I) 1,
        integral_sub (integrable_mul_tsupport hΩ (hv 1) (hc.fderiv_apply ℝ 1) ((fderiv_tsupport η 1).trans hs)
          (k I).continuousOn) (integrable_mul_tsupport hΩ (hv I) (hc.fderiv_apply ℝ I)
          ((fderiv_tsupport η I).trans hs) (k 1).continuousOn)]
      ring
    rw [e1, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hint.const_mul δ) (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport η ∧ fderiv ℝ η x ≠ 0
    · have b1 := hδ x hx.1 hx.2 t ht I
      have b2 := hδ x hx.1 hx.2 t ht 1
      rw [norm_I, mul_one] at b1
      rw [norm_one, mul_one] at b2
      calc ‖fderiv ℝ η x 1 * cur Φ (x, t) (I, 0) (0, 1) - fderiv ℝ η x I * cur Φ (x, t) (1, 0) (0, 1)‖
          ≤ ‖fderiv ℝ η x 1 * cur Φ (x, t) (I, 0) (0, 1)‖ + ‖fderiv ℝ η x I * cur Φ (x, t) (1, 0) (0, 1)‖ :=
            norm_sub_le _ _
        _ ≤ |fderiv ℝ η x 1| * δ + |fderiv ℝ η x I| * δ := by
            rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
            gcongr
        _ = _ := by ring
    · have hz : fderiv ℝ η x = 0 := by
        by_contra hne
        refine hx ⟨?_, hne⟩
        by_contra hx'
        have : η =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx'] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        exact hne (by rw [this.fderiv_eq]; simp)
      rw [hz]
      simp
  have hfin := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hJd t ht).hasDerivWithinAt) (fun t ht => hbound t ⟨ht.1, ht.2.le⟩)
  have e3 : ∫ x, η x * (cur Φ (x, 1) (1, 0) (I, 0) - cur Φ (x, 0) (1, 0) (I, 0)) =
      (∫ x, η x * w (x, 1)) - ∫ x, η x * w (x, 0) := by
    rw [← integral_sub (integrable_mul_tsupport hΩ hη.continuous hc hs
      (hslice w hws 1 (hJ1 (by simp))).continuousOn) (integrable_mul_tsupport hΩ hη.continuous hc hs
      (hslice w hws 0 (hJ1 (by simp))).continuousOn)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hw]
    ring
  rw [e3, ← Real.norm_eq_abs]
  exact hfin

end Change

end Mass

namespace Mass

/-! ### From smoothed to pointwise bounds -/

section Bump

/-- A fixed test function in the unit disc. -/
theorem exists_bump : ∃ η : ℂ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
    tsupport η ⊆ Metric.closedBall 0 1 ∧ (∀ x, 0 ≤ η x) ∧ 0 < ∫ x, η x := by
  let b : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, fun x => b.nonneg, b.integral_pos⟩
  rw [b.tsupport_eq]

/-- The test function on the disc with center `ζ₀` and radius `s`. -/
def scaled (η : ℂ → ℝ) (ζ₀ : ℂ) (s : ℝ) (x : ℂ) : ℝ := η (s⁻¹ • (x - ζ₀))

variable {η : ℂ → ℝ} {ζ₀ : ℂ} {s : ℝ}

theorem scaled_contDiff (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (scaled η ζ₀ s) :=
  hη.comp ((contDiff_id.sub contDiff_const).const_smul s⁻¹)

theorem scaled_tsupport (hs : 0 < s) (hη : tsupport η ⊆ Metric.closedBall 0 1) :
    tsupport (scaled η ζ₀ s) ⊆ Metric.closedBall ζ₀ s := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  have h1 : s⁻¹ • (x - ζ₀) ∈ Metric.closedBall (0 : ℂ) 1 := hη (subset_tsupport η hx)
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs,
    mul_one] at h1
  rwa [Metric.mem_closedBall, dist_eq_norm]

theorem scaled_compact (hs : 0 < s) (hη : tsupport η ⊆ Metric.closedBall 0 1) :
    HasCompactSupport (scaled η ζ₀ s) :=
  (isCompact_closedBall ζ₀ s).of_isClosed_subset (isClosed_tsupport _) (scaled_tsupport hs hη)

theorem integral_scaled (hs : 0 < s) (g : ℂ → ℝ) (ζ₀ : ℂ) :
    ∫ x, g (s⁻¹ • (x - ζ₀)) = s ^ 2 * ∫ x, g x := by
  rw [integral_sub_right_eq_self (fun x => g (s⁻¹ • x)) ζ₀, Measure.integral_comp_inv_smul_of_nonneg _ _ hs.le,
    Complex.finrank_real_complex, smul_eq_mul]

theorem scaled_fderiv (hη : ContDiff ℝ ∞ η) (x v : ℂ) :
    fderiv ℝ (scaled η ζ₀ s) x v = s⁻¹ * fderiv ℝ η (s⁻¹ • (x - ζ₀)) v := by
  have h1 : HasFDerivAt (fun x : ℂ => s⁻¹ • (x - ζ₀)) (s⁻¹ • ContinuousLinearMap.id ℝ ℂ) x :=
    ((hasFDerivAt_id x).sub_const ζ₀).const_smul s⁻¹
  have h2 : HasFDerivAt η (fderiv ℝ η (s⁻¹ • (x - ζ₀))) (s⁻¹ • (x - ζ₀)) :=
    (hη.differentiable (by simp) _).hasFDerivAt
  have h3 : HasFDerivAt (scaled η ζ₀ s) _ x := HasFDerivAt.comp (g := η) x h2 h1
  rw [h3.fderiv]
  simp

theorem integral_scaled_fderiv (hη : ContDiff ℝ ∞ η) (hs : 0 < s) :
    ∫ x, (|fderiv ℝ (scaled η ζ₀ s) x 1| + |fderiv ℝ (scaled η ζ₀ s) x I|) =
      s * ∫ x, (|fderiv ℝ η x 1| + |fderiv ℝ η x I|) := by
  have h1 : (fun x => |fderiv ℝ (scaled η ζ₀ s) x 1| + |fderiv ℝ (scaled η ζ₀ s) x I|) =
      fun x => (fun y => s⁻¹ * (|fderiv ℝ η y 1| + |fderiv ℝ η y I|)) (s⁻¹ • (x - ζ₀)) := by
    funext x
    simp only [scaled_fderiv hη, abs_mul, abs_of_pos (inv_pos.2 hs)]
    ring
  rw [h1]
  refine (integral_scaled hs (fun y => s⁻¹ * (|fderiv ℝ η y 1| + |fderiv ℝ η y I|)) ζ₀).trans ?_
  rw [integral_const_mul]
  field_simp

theorem laplacian_scaled (hη : ContDiff ℝ ∞ η) (x : ℂ) :
    Δ (scaled η ζ₀ s) x = Δ η (s⁻¹ • (x - ζ₀)) * (s⁻¹) ^ 2 := by
  have h1 : scaled η ζ₀ s = fun x => η ((fun y : ℂ => ((s⁻¹ : ℝ) : ℂ) * (y - ζ₀)) x) := by
    funext y
    simp only [scaled, Complex.real_smul]
  have h2 : AnalyticAt ℂ (fun y : ℂ => ((s⁻¹ : ℝ) : ℂ) * (y - ζ₀)) x := by fun_prop
  rw [h1, laplacian_comp_hol (hη.contDiffAt.of_le (by
    have : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
    exact this)) h2]
  have h3 : deriv (fun y : ℂ => ((s⁻¹ : ℝ) : ℂ) * (y - ζ₀)) x = ((s⁻¹ : ℝ) : ℂ) := by
    simp
  rw [h3, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.real_smul]

theorem integral_scaled_laplacian (hη : ContDiff ℝ ∞ η) (hs : 0 < s) :
    ∫ x, |Δ (scaled η ζ₀ s) x| = ∫ x, |Δ η x| := by
  have h1 : (fun x => |Δ (scaled η ζ₀ s) x|) = fun x => (fun y => |Δ η y| * (s⁻¹) ^ 2) (s⁻¹ • (x - ζ₀)) := by
    funext x
    simp only [laplacian_scaled hη, abs_mul, abs_of_pos (pow_pos (inv_pos.2 hs) 2)]
  rw [h1]
  refine (integral_scaled hs (fun y => |Δ η y| * (s⁻¹) ^ 2) ζ₀).trans ?_
  rw [integral_mul_const]
  field_simp

/-- **From a smoothed bound to a pointwise one.** -/
theorem pointwise_of_smoothed {Ω : Set ℂ} (hΩ : IsOpen Ω) (hη : ContDiff ℝ ∞ η)
    (hsupp : tsupport η ⊆ Metric.closedBall 0 1) (h0 : ∀ x, 0 ≤ η x) (hpos : 0 < ∫ x, η x) (hs : 0 < s)
    (hb : Metric.closedBall ζ₀ s ⊆ Ω) {f : ℂ → ℝ} (hf : ContinuousOn f Ω) {Λ B : ℝ}
    (hL : ∀ ζ ∈ Metric.closedBall ζ₀ s, |f ζ - f ζ₀| ≤ Λ) (hB : |∫ x, scaled η ζ₀ s x * f x| ≤ B) :
    |f ζ₀| ≤ Λ + B / (s ^ 2 * ∫ x, η x) := by
  have hts := (scaled_tsupport (ζ₀ := ζ₀) hs hsupp).trans hb
  have hcs := scaled_compact (ζ₀ := ζ₀) hs hsupp
  have hsm : ContDiff ℝ ∞ (scaled η ζ₀ s) := scaled_contDiff hη
  have i1 := integrable_mul_tsupport hΩ hsm.continuous hcs hts hf
  have i2 : Integrable (scaled η ζ₀ s) := hsm.continuous.integrable_of_hasCompactSupport hcs
  have hI : ∫ x, scaled η ζ₀ s x = s ^ 2 * ∫ x, η x := integral_scaled hs η ζ₀
  set m := s ^ 2 * ∫ x, η x with hm
  have hmpos : 0 < m := by positivity
  have h1 : |(∫ x, scaled η ζ₀ s x * f x) - m * f ζ₀| ≤ Λ * m := by
    have e1 : (∫ x, scaled η ζ₀ s x * f x) - m * f ζ₀ = ∫ x, scaled η ζ₀ s x * (f x - f ζ₀) := by
      rw [← hI, ← integral_mul_const, ← integral_sub i1 (i2.mul_const _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only
      ring
    rw [e1, ← hI, ← integral_const_mul]
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (i2.const_mul Λ) (Filter.Eventually.of_forall fun x => ?_)
    have hx0 : 0 ≤ scaled η ζ₀ s x := h0 _
    rw [norm_mul, Real.norm_of_nonneg hx0, Real.norm_eq_abs]
    by_cases hx : x ∈ tsupport (scaled η ζ₀ s)
    · have := hL x (scaled_tsupport hs hsupp hx)
      nlinarith
    · rw [image_eq_zero_of_notMem_tsupport hx]; simp
  have h2 : m * |f ζ₀| ≤ Λ * m + B := by
    have h3 : |m * f ζ₀| ≤ |(∫ x, scaled η ζ₀ s x * f x) - m * f ζ₀| + |∫ x, scaled η ζ₀ s x * f x| := by
      have : m * f ζ₀ = (∫ x, scaled η ζ₀ s x * f x) - ((∫ x, scaled η ζ₀ s x * f x) - m * f ζ₀) := by ring
      conv_lhs => rw [this]
      rw [add_comm]
      exact abs_sub _ _
    rw [abs_mul, abs_of_pos hmpos] at h3
    linarith
  have h4 : |f ζ₀| = (m * |f ζ₀|) / m := by field_simp
  rw [h4]
  calc m * |f ζ₀| / m ≤ (Λ * m + B) / m := by gcongr
    _ = Λ + B / m := by field_simp

/-- The integral of a test function times the Laplacian of an almost constant function. -/
theorem smoothed_laplacian_le {Ω : Set ℂ} (hΩ : IsOpen Ω) {θ u : ℂ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ Ω) (hu : ContDiffOn ℝ ∞ u Ω) {u₁ ε : ℝ}
    (h : ∀ x ∈ tsupport θ, Δ θ x ≠ 0 → |u x - u₁| ≤ ε) :
    |∫ x, θ x * Δ u x| ≤ ε * ∫ x, |Δ θ x| := by
  have g1 := green hΩ hθ hc hs hu
  have g2 := green hΩ hθ hc hs (contDiffOn_const (c := u₁) : ContDiffOn ℝ ∞ (fun _ => u₁) Ω)
  have hsup : ∀ x ∉ tsupport θ, Δ θ x = 0 := fun x hx => by
    have h1 : θ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [(InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds]
    simp
  have hlc : Continuous (Δ θ) := by
    have : ∀ x, Δ θ x = iteratedFDeriv ℝ 2 θ x ![1, 1] + iteratedFDeriv ℝ 2 θ x ![I, I] := fun x => by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    have h2 : Continuous (iteratedFDeriv ℝ 2 θ) := hθ.continuous_iteratedFDeriv (by
      have : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
      exact this)
    have h3 : Δ θ = fun x => iteratedFDeriv ℝ 2 θ x ![1, 1] + iteratedFDeriv ℝ 2 θ x ![I, I] := funext this
    rw [h3]
    exact (h2.eval_const _).add (h2.eval_const _)
  have hsub : tsupport (Δ θ) ⊆ tsupport θ :=
    closure_minimal (fun x (hx : Δ θ x ≠ 0) => by_contra fun h' => hx (hsup x h')) (isClosed_tsupport θ)
  have hls : HasCompactSupport (Δ θ) := hc.of_isClosed_subset (isClosed_tsupport _) hsub
  have hlt : tsupport (Δ θ) ⊆ Ω := hsub.trans hs
  have i1 : Integrable fun x => u x * Δ θ x := by
    have := integrable_mul_tsupport hΩ hlc hls hlt hu.continuousOn
    simpa only [mul_comm] using this
  have i2 : Integrable fun x => u₁ * Δ θ x := (hlc.integrable_of_hasCompactSupport hls).const_mul _
  have g3 : ∫ x, u₁ * Δ θ x = 0 := by
    rw [← g2]
    simp
  have e1 : ∫ x, θ x * Δ u x = ∫ x, (u x - u₁) * Δ θ x := by
    have : (fun x => (u x - u₁) * Δ θ x) = fun x => u x * Δ θ x - u₁ * Δ θ x := by
      funext x; ring
    rw [this, integral_sub i1 i2, g3, sub_zero, g1]
  rw [e1, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hlc.integrable_of_hasCompactSupport hls).abs.const_mul ε)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hx : x ∈ tsupport θ ∧ Δ θ x ≠ 0
  · exact mul_le_mul_of_nonneg_right (h x hx.1 hx.2) (abs_nonneg _)
  · have : Δ θ x = 0 := by
      by_contra h'
      exact hx ⟨by_contra fun h'' => h' (hsup x h''), h'⟩
    rw [this]
    simp

end Bump

end Mass

namespace Mass

section Local

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

/-- The rank of a projection. -/
def rk (P : E →L[ℂ] E) : ℕ := Module.finrank ℂ (LinearMap.range (P : E →ₗ[ℂ] E))

theorem norm_tr_sub_le {P P₀ : E →L[ℂ] E} (hP : IsStarProjection P) (hP₀ : IsStarProjection P₀) {r : ℕ}
    (hr : rk P = r) (hr₀ : rk P₀ = r) (X : E →L[ℂ] E) :
    ‖tr E (P * X) - tr E (P₀ * X)‖ ≤ 2 * r * (‖P - P₀‖ * ‖X‖) := by
  have h1 : P * X - P₀ * X = P * ((P - P₀) * X) + (P - P₀) * (P₀ * X) := by
    have : P * ((P - P₀) * X) + (P - P₀) * (P₀ * X) = (P * P) * X - (P₀ * P₀) * X := by noncomm_ring
    rw [this, hP.isIdempotentElem.eq, hP₀.isIdempotentElem.eq]
  have h2 : tr E ((P - P₀) * (P₀ * X)) = tr E (P₀ * (X * (P - P₀))) := by
    rw [tr_comm, mul_assoc]
  rw [← map_sub, h1, map_add, h2]
  have a1 := norm_tr_proj_mul_le hP ((P - P₀) * X)
  have a2 := norm_tr_proj_mul_le hP₀ (X * (P - P₀))
  have e1 : (Module.finrank ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) : ℝ) = r := by exact_mod_cast hr
  have e2 : (Module.finrank ℂ (LinearMap.range (P₀ : E →ₗ[ℂ] E)) : ℝ) = r := by exact_mod_cast hr₀
  rw [e1] at a1
  rw [e2] at a2
  have b1 : ‖(P - P₀) * X‖ ≤ ‖P - P₀‖ * ‖X‖ := norm_mul_le _ _
  have b2 : ‖X * (P - P₀)‖ ≤ ‖P - P₀‖ * ‖X‖ := by rw [mul_comm ‖P - P₀‖]; exact norm_mul_le _ _
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  refine (norm_add_le _ _).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left b1 r0, mul_le_mul_of_nonneg_left b2 r0]

/-- **The trace of the curvature is Lipschitz**, with a constant that depends only on a bound for the first
derivative of the family. -/
theorem cur_lipschitz {Φ : ℂ → E →L[ℂ] E} {Ω : Set ℂ} (h : HolFam Φ Ω) {r : ℕ} {B : ℝ} (hB : 0 < B) {ζ₀ : ℂ}
    (hb : Metric.ball ζ₀ (1 / (4 * B)) ⊆ Ω)
    (hD : ∀ ζ ∈ Metric.ball ζ₀ (1 / (4 * B)), ∀ v, ‖fderiv ℝ Φ ζ v‖ ≤ B * ‖v‖)
    (hr : ∀ ζ ∈ Metric.ball ζ₀ (1 / (4 * B)), rk (Φ ζ) = r) {ζ : ℂ}
    (hζ : ζ ∈ Metric.ball ζ₀ (1 / (16 * B))) :
    |cur Φ ζ 1 I - cur Φ ζ₀ 1 I| ≤ 1000 * r * B ^ 3 * ‖ζ - ζ₀‖ := by
  set ρ := 1 / (4 * B) with hρ
  have hρ0 : 0 < ρ := by positivity
  have h0 : ζ₀ ∈ Metric.ball ζ₀ ρ := Metric.mem_ball_self hρ0
  have hsub : ρ / 4 = 1 / (16 * B) := by rw [hρ]; field_simp; norm_num
  rw [← hsub] at hζ
  have hζ' : ζ ∈ Metric.ball ζ₀ ρ := Metric.ball_subset_ball (by linarith) hζ
  have hmv : ∀ z ∈ Metric.ball ζ₀ ρ, ‖Φ z - Φ ζ₀‖ ≤ B * ‖z - ζ₀‖ := fun z hz =>
    (convex_ball ζ₀ ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun w hw => h.diffAt (hb hw))
      (fun w hw => ContinuousLinearMap.opNorm_le_bound _ hB.le (hD w hw)) h0 hz
  have hn : ∀ z ∈ Metric.ball ζ₀ ρ, ‖Φ z - Φ ζ₀‖ ≤ 1 / 4 := fun z hz => by
    refine (hmv z hz).trans ?_
    have : ‖z - ζ₀‖ ≤ ρ := by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hz).le
    calc B * ‖z - ζ₀‖ ≤ B * ρ := by gcongr
      _ = 1 / 4 := by rw [hρ]; field_simp
  set d := ‖ζ - ζ₀‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have lip : ∀ v, ‖fderiv ℝ Φ ζ v - fderiv ℝ Φ ζ₀ v‖ ≤ 576 * B ^ 2 * d * ‖v‖ := fun v => by
    refine (h.lipschitz hρ0 hb hn hζ v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have e1 : 16 / ρ = 64 * B := by rw [hρ]; field_simp; norm_num
    have e2 : 32 / ρ ^ 2 = 512 * B ^ 2 := by rw [hρ]; field_simp; norm_num
    rw [e1, e2]
    have := hmv ζ hζ'
    nlinarith
  set A := fderiv ℝ Φ ζ 1
  set A' := fderiv ℝ Φ ζ I
  set A₀ := fderiv ℝ Φ ζ₀ 1
  set A₀' := fderiv ℝ Φ ζ₀ I
  have nA : ‖A‖ ≤ B := by simpa using hD ζ hζ' 1
  have nA' : ‖A'‖ ≤ B := by simpa using hD ζ hζ' I
  have nA₀ : ‖A₀‖ ≤ B := by simpa using hD ζ₀ h0 1
  have nA₀' : ‖A₀'‖ ≤ B := by simpa using hD ζ₀ h0 I
  have lA : ‖A - A₀‖ ≤ 576 * B ^ 2 * d := by simpa using lip 1
  have lA' : ‖A' - A₀'‖ ≤ 576 * B ^ 2 * d := by simpa using lip I
  set X := A * A' - A' * A with hX
  set X₀ := A₀ * A₀' - A₀' * A₀ with hX₀
  have nX₀ : ‖X₀‖ ≤ 2 * B ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have b1 : ‖A₀ * A₀'‖ ≤ B * B := (norm_mul_le _ _).trans (mul_le_mul nA₀ nA₀' (norm_nonneg _) hB.le)
    have b2 : ‖A₀' * A₀‖ ≤ B * B := (norm_mul_le _ _).trans (mul_le_mul nA₀' nA₀ (norm_nonneg _) hB.le)
    nlinarith
  have nX : ‖X - X₀‖ ≤ 4 * B * (576 * B ^ 2 * d) := by
    have e1 : X - X₀ = (A - A₀) * A' + A₀ * (A' - A₀') - ((A' - A₀') * A + A₀' * (A - A₀)) := by
      rw [hX, hX₀]; noncomm_ring
    have hL : 0 ≤ 576 * B ^ 2 * d := by positivity
    have b1 : ‖(A - A₀) * A'‖ ≤ 576 * B ^ 2 * d * B :=
      (norm_mul_le _ _).trans (mul_le_mul lA nA' (norm_nonneg _) hL)
    have b2 : ‖A₀ * (A' - A₀')‖ ≤ B * (576 * B ^ 2 * d) :=
      (norm_mul_le _ _).trans (mul_le_mul nA₀ lA' (norm_nonneg _) hB.le)
    have b3 : ‖(A' - A₀') * A‖ ≤ 576 * B ^ 2 * d * B :=
      (norm_mul_le _ _).trans (mul_le_mul lA' nA (norm_nonneg _) hL)
    have b4 : ‖A₀' * (A - A₀)‖ ≤ B * (576 * B ^ 2 * d) :=
      (norm_mul_le _ _).trans (mul_le_mul nA₀' lA (norm_nonneg _) hB.le)
    rw [e1]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    linarith
  have p := h.proj ζ (hb hζ')
  have p0 := h.proj ζ₀ (hb h0)
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have t1 : ‖tr E (Φ ζ * X) - tr E (Φ ζ₀ * X₀)‖ ≤ r * (4 * B * (576 * B ^ 2 * d)) + 2 * r * (B * d * (2 * B ^ 2)) := by
    have e1 : tr E (Φ ζ * X) - tr E (Φ ζ₀ * X₀) = tr E (Φ ζ * (X - X₀)) + (tr E (Φ ζ * X₀) - tr E (Φ ζ₀ * X₀)) := by
      rw [mul_sub (Φ ζ) X X₀, map_sub]; ring
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have := norm_tr_proj_mul_le p (X - X₀)
      have e2 : (Module.finrank ℂ (LinearMap.range (Φ ζ : E →ₗ[ℂ] E)) : ℝ) = r := by exact_mod_cast hr ζ hζ'
      rw [e2] at this
      exact this.trans (mul_le_mul_of_nonneg_left nX r0)
    · refine (norm_tr_sub_le p p0 (hr ζ hζ') (hr ζ₀ h0) X₀).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul (hmv ζ hζ') nX₀ (norm_nonneg _) (by positivity)
  rw [cur_eq p, cur_eq p0, ← sub_re, ← mul_sub]
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul]
  have hc : ‖(I / (2 * Real.pi) : ℂ)‖ ≤ 1 / 6 := by
    have h1 : ‖(I / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_I, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      norm_num
    rw [h1]
    have := Real.pi_gt_three
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine (mul_le_mul hc t1 (norm_nonneg _) (by norm_num)).trans ?_
  have : 0 ≤ r * B ^ 3 * d := by positivity
  nlinarith

/-- **The curvature does not see a remote motion**, pointwise. -/
theorem exists_spectator : ∃ C : ℝ, 0 < C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] (Φ : ℂ × ℝ → E →L[ℂ] E) (Ω : Set ℂ) (J : Set ℝ), IsOpen Ω →
    IsOpen J → Icc 0 1 ⊆ J → ContDiffOn ℝ ∞ Φ (Ω ×ˢ J) → (∀ z ∈ Ω ×ˢ J, IsStarProjection (Φ z)) →
    ∀ (ζ₀ : ℂ) (s δ Λ : ℝ), 0 < s → Metric.closedBall ζ₀ s ⊆ Ω →
    (∀ x ∈ Metric.closedBall ζ₀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∀ ξ : ℂ, |cur Φ (x, t) (ξ, 0) (0, 1)| ≤ δ * ‖ξ‖) →
    (∀ x ∈ Metric.closedBall ζ₀ s, |cur Φ (x, 0) (1, 0) (I, 0) - cur Φ (ζ₀, 0) (1, 0) (I, 0)| ≤ Λ) →
    (∀ x ∈ Metric.closedBall ζ₀ s, |cur Φ (x, 1) (1, 0) (I, 0) - cur Φ (ζ₀, 1) (1, 0) (I, 0)| ≤ Λ) →
      |cur Φ (ζ₀, 1) (1, 0) (I, 0) - cur Φ (ζ₀, 0) (1, 0) (I, 0)| ≤ 2 * Λ + C * δ / s := by
  obtain ⟨η, hη, hc, hsupp, h0, hpos⟩ := exists_bump
  set c := ∫ x, (|fderiv ℝ η x 1| + |fderiv ℝ η x I|) with hcdef
  have hc0 : 0 ≤ c := integral_nonneg fun x => by positivity
  refine ⟨(c + 1) / ∫ x, η x, by positivity, ?_⟩
  intro E _ _ _ _ Φ Ω J hΩ hJ hJ1 hΦ hP ζ₀ s δ Λ hs hb hδ hL0 hL1
  have hδ0 : 0 ≤ δ := by
    have := (abs_nonneg _).trans (hδ ζ₀ (Metric.mem_closedBall_self hs.le) 0 (by simp) 1)
    simpa using this
  have h1 := stokes_change hΩ hJ hJ1 hΦ hP (scaled_contDiff (ζ₀ := ζ₀) (s := s) hη) (scaled_compact hs hsupp)
    ((scaled_tsupport hs hsupp).trans hb) (δ := δ)
    (fun x hx _ t ht ξ => hδ x (scaled_tsupport hs hsupp hx) t ht ξ)
  rw [integral_scaled_fderiv hη hs, ← hcdef] at h1
  have hW : IsOpen (Ω ×ˢ J) := hΩ.prod hJ
  have hsl : ∀ t ∈ J, ContinuousOn (fun x => cur Φ (x, t) (1, 0) (I, 0)) Ω := fun t ht =>
    (cur_contDiffOn hW hΦ _ _).continuousOn.comp (by fun_prop) fun x hx => ⟨hx, ht⟩
  have h2 := pointwise_of_smoothed (ζ₀ := ζ₀) hΩ hη hsupp h0 hpos hs hb
    (f := fun x => cur Φ (x, 1) (1, 0) (I, 0) - cur Φ (x, 0) (1, 0) (I, 0)) (Λ := 2 * Λ)
    ((hsl 1 (hJ1 (by simp))).sub (hsl 0 (hJ1 (by simp)))) (fun x hx => by
      have a1 := hL0 x hx
      have a2 := hL1 x hx
      rw [abs_le] at a1 a2 ⊢
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]) h1
  refine h2.trans ?_
  have : δ * (s * c) / (s ^ 2 * ∫ x, η x) ≤ (c + 1) / (∫ x, η x) * δ / s := by
    have e1 : δ * (s * c) / (s ^ 2 * ∫ x, η x) = c * (δ / ((∫ x, η x) * s)) := by field_simp
    have e2 : (c + 1) / (∫ x, η x) * δ / s = (c + 1) * (δ / ((∫ x, η x) * s)) := by field_simp
    rw [e1, e2]
    have : 0 ≤ δ / ((∫ x, η x) * s) := by positivity
    nlinarith
  linarith

/-- **An almost constant function has a small Laplacian**, if the Laplacian varies slowly. -/
theorem exists_laplacian_small : ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set ℂ) (u : ℂ → ℝ), IsOpen Ω → ContDiffOn ℝ ∞ u Ω →
    ∀ (ζ₀ : ℂ) (s ε Λ u₁ : ℝ), 0 < s → Metric.closedBall ζ₀ s ⊆ Ω →
    (∀ x ∈ Metric.closedBall ζ₀ s, |u x - u₁| ≤ ε) → (∀ x ∈ Metric.closedBall ζ₀ s, |Δ u x - Δ u ζ₀| ≤ Λ) →
      |Δ u ζ₀| ≤ Λ + C * ε / s ^ 2 := by
  obtain ⟨η, hη, hc, hsupp, h0, hpos⟩ := exists_bump
  set c := ∫ x, |Δ η x| with hcdef
  have hc0 : 0 ≤ c := integral_nonneg fun x => by positivity
  refine ⟨(c + 1) / ∫ x, η x, by positivity, ?_⟩
  intro Ω u hΩ hu ζ₀ s ε Λ u₁ hs hb hε hL
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε ζ₀ (Metric.mem_closedBall_self hs.le))
  have h1 := smoothed_laplacian_le hΩ (scaled_contDiff (ζ₀ := ζ₀) (s := s) hη) (scaled_compact hs hsupp)
    ((scaled_tsupport hs hsupp).trans hb) hu (u₁ := u₁) (ε := ε)
    (fun x hx _ => hε x (scaled_tsupport hs hsupp hx))
  rw [integral_scaled_laplacian hη hs, ← hcdef] at h1
  have hcont : ContinuousOn (Δ u) Ω := by
    have e : ∀ x ∈ Ω, Δ u x = iteratedFDerivWithin ℝ 2 u Ω x ![1, 1] + iteratedFDerivWithin ℝ 2 u Ω x ![I, I] := by
      intro x hx
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
        iteratedFDerivWithin_of_isOpen 2 hΩ hx]
    have h2 : ContinuousOn (iteratedFDerivWithin ℝ 2 u Ω) Ω :=
      hu.continuousOn_iteratedFDerivWithin two_le_infty hΩ.uniqueDiffOn
    refine ContinuousOn.congr ?_ e
    exact (h2.eval_const _).add (h2.eval_const _)
  have h2 := pointwise_of_smoothed (ζ₀ := ζ₀) hΩ hη hsupp h0 hpos hs hb hcont hL h1
  refine h2.trans ?_
  have : ε * c / (s ^ 2 * ∫ x, η x) ≤ (c + 1) / (∫ x, η x) * ε / s ^ 2 := by
    have e1 : ε * c / (s ^ 2 * ∫ x, η x) = c * (ε / ((∫ x, η x) * s ^ 2)) := by field_simp
    have e2 : (c + 1) / (∫ x, η x) * ε / s ^ 2 = (c + 1) * (ε / ((∫ x, η x) * s ^ 2)) := by field_simp
    rw [e1, e2]
    have : 0 ≤ ε / ((∫ x, η x) * s ^ 2) := by positivity
    nlinarith
  linarith

end Local

end Mass

namespace Mass

/-! ### Evaluation vectors and orders of zeros -/

section One

variable {R : RefSurface} {A : ℝ} (M : MagLine R A)

/-- The lowest level is finite dimensional. -/
theorem finite_U (a : closedForms R.X) : FiniteDimensional ℂ (M.U a) := by
  obtain ⟨T⟩ := M.toLineData.exists_twist a
  obtain ⟨e⟩ := exists_embedding (X := R.X)
  have hs : 0 < M.L ^ 2 / (2 * Real.pi) := div_pos (pow_pos M.L_pos 2) (by positivity)
  have hν : (M.h.scale (M.L ^ 2 / (2 * Real.pi)) hs).IsArea M.ν := by
    rw [M.ν_eq]
    exact M.isArea.scale hs
  obtain ⟨C, hC0, hC⟩ := local_bound (M.h.scale (M.L ^ 2 / (2 * Real.pi)) hs) hν e (Λ := 2 * Real.pi)
    (by positivity)
  refine Solve.finite_U M.toLineData a T (OfLine.finite_of_bound T.M'.w M.ν (C := C) fun s x => ?_)
  have h1 := hC 1 le_rfl T.M'.E T.M'.w (fun i z hz => ?_) s.val s.hol.1 x
    fun q _ i => by rw [s.hol.2]; rfl
  · refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
    rw [one_pow, one_mul]
    exact setIntegral_le_integral (HolLine.integrable_nsq T.M'.w M.ν s.hol.1)
      (Filter.Eventually.of_forall fun q => T.M'.w.nsq_nonneg s.val q)
  · refine ((T.curv _ 1 1 M.curv i z hz).2).trans (le_of_eq ?_)
    simp only [SurfMetric.scale]
    field_simp

variable {M}

/-- An orthonormal basis of the lowest level, with its sections. -/
structure Bas (M : MagLine R A) (a : closedForms R.X) where
  n : ℕ
  e : Fin n → M.Space
  S : Fin n → M.E.ι → R.X → ℂ
  on : Orthonormal ℂ e
  mem : ∀ l, e l ∈ M.U a
  rep : ∀ l, M.Rep a (e l) (S l)
  span : ∀ f ∈ M.U a, f = ∑ l, ⟪e l, f⟫_ℂ • e l

variable (M) in
theorem exists_bas (a : closedForms R.X) : Nonempty (Bas M a) := by
  have := finite_U M a
  set b := stdOrthonormalBasis ℂ (M.U a)
  have h1 (l) := (Solve.mem_U_iff M.toLineData a (b l : M.Space)).1 (b l).2
  choose S hS using h1
  refine ⟨⟨_, fun l => (b l : M.Space), S, b.orthonormal.comp_linearIsometry (M.U a).subtypeₗᵢ,
    fun l => (b l).2, hS, fun f hf => ?_⟩⟩
  have h2 := congrArg (Submodule.subtype _) (b.sum_repr ⟨f, hf⟩)
  rw [map_sum] at h2
  simp only [map_smul, Submodule.subtype_apply] at h2
  refine h2.symm.trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [b.repr_apply_apply]
  rfl

theorem rep_sum {n : ℕ} {a : closedForms R.X} {e : Fin n → M.Space} {S : Fin n → M.E.ι → R.X → ℂ}
    (h : ∀ l, M.Rep a (e l) (S l)) (c : Fin n → ℂ) :
    M.Rep a (∑ l, c l • e l) fun i y => ∑ l, c l * S l i y := by
  have h0 : M.E.IsSection fun i y => ∑ l, c l * S l i y :=
    { smooth := fun i => ContDiffOn.sum fun l _ => contDiffOn_const.mul ((h l).1.1.smooth i)
      change := fun i j x hx => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [(h l).1.1.change i j x hx]
        ring
      zero := fun i x hx => Finset.sum_eq_zero fun l _ => by rw [(h l).1.1.zero i x hx, mul_zero] }
  refine ⟨⟨h0, fun i x hx => ?_⟩, ?_⟩
  · have h2 (l : Fin n) := (h l).1.1.differentiableAt i hx
    have h3 : HasFDerivAt (fun z => ∑ l, c l * S l i ((M.E.chart i).symm z))
        (∑ l, c l • fderiv ℝ (fun z => S l i ((M.E.chart i).symm z)) (M.E.chart i x)) (M.E.chart i x) :=
      HasFDerivAt.fun_sum fun l _ => (h2 l).hasFDerivAt.const_mul (c l)
    have h4 : M.E.dbar (fun i y => ∑ l, c l * S l i y) i x = ∑ l, c l * M.E.dbar (S l) i x := by
      simp only [HolLine.dbar_of_mem _ hx]
      simp only [dbarC, h3.fderiv, sum_apply, smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [h4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(h l).1.2 i x hx]
    ring
  · have h1 : ∀ᵐ x ∂M.ν, ∀ l, (c l • e l : M.Space) x = c l * M.flat (S l) x := by
      refine ae_all_iff.2 fun l => ?_
      filter_upwards [(h l).2, Lp.coeFn_smul (c l) (e l)] with x h1 h2
      rw [h2, Pi.smul_apply, h1, smul_eq_mul]
    filter_upwards [Solve.lp_sum_coe fun l => c l • e l, h1] with x h2 h3
    rw [h2]
    simp only [LineData.flat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h3 l, LineData.flat]
    ring

variable {a : closedForms R.X}

theorem Bas.section_eq (B : Bas M a) {f : M.Space} {s : M.E.ι → R.X → ℂ} (hs : M.Rep a f s) :
    s = fun i y => ∑ l, ⟪B.e l, f⟫_ℂ * B.S l i y := by
  have hf : f ∈ M.U a := (Solve.mem_U_iff M.toLineData a f).2 ⟨s, hs⟩
  have h1 := rep_sum B.rep fun l => ⟪B.e l, f⟫_ℂ
  rw [← B.span f hf] at h1
  exact LineData.Rep.unique M.toLineData hs h1

/-- The vector that represents a linear functional of the sections. -/
def Bas.vec (B : Bas M a) (c : Fin B.n → ℂ) : M.Space := ∑ l, conj (c l) • B.e l

theorem Bas.vec_mem (B : Bas M a) (c : Fin B.n → ℂ) : B.vec c ∈ M.U a :=
  Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (B.mem l)

theorem Bas.inner_vec (B : Bas M a) (c : Fin B.n → ℂ) (f : M.Space) :
    ⟪B.vec c, f⟫_ℂ = ∑ l, ⟪B.e l, f⟫_ℂ * c l := by
  rw [Bas.vec, sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_left, conj_conj, mul_comm]

/-- The evaluation at `x`, in the trivialization `i`. -/
def Bas.ev (B : Bas M a) (i : M.E.ι) (x : R.X) : M.Space := B.vec fun l => B.S l i x

/-- The derivative at `x`, in the trivialization `i`. -/
def Bas.dv (B : Bas M a) (i : M.E.ι) (x : R.X) : M.Space :=
  B.vec fun l => dC (fun z => B.S l i ((M.E.chart i).symm z)) (M.E.chart i x)

theorem Bas.inner_ev (B : Bas M a) {f : M.Space} {s : M.E.ι → R.X → ℂ} (hs : M.Rep a f s) (i : M.E.ι)
    (x : R.X) : ⟪B.ev i x, f⟫_ℂ = s i x := by
  rw [Bas.ev, B.inner_vec, B.section_eq hs]

theorem Bas.inner_dv (B : Bas M a) {f : M.Space} {s : M.E.ι → R.X → ℂ} (hs : M.Rep a f s) {i : M.E.ι}
    {x : R.X} (hx : x ∈ (M.E.chart i).source) :
    ⟪B.dv i x, f⟫_ℂ = dC (fun z => s i ((M.E.chart i).symm z)) (M.E.chart i x) := by
  rw [Bas.dv, B.inner_vec, B.section_eq hs]
  have h2 (l : Fin B.n) := (B.rep l).1.1.differentiableAt i hx
  have h3 : HasFDerivAt (fun z => ∑ l, ⟪B.e l, f⟫_ℂ * B.S l i ((M.E.chart i).symm z))
      (∑ l, ⟪B.e l, f⟫_ℂ • fderiv ℝ (fun z => B.S l i ((M.E.chart i).symm z)) (M.E.chart i x))
      (M.E.chart i x) :=
    HasFDerivAt.fun_sum fun l _ => (h2 l).hasFDerivAt.const_mul _
  simp only [dC, h3.fderiv, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The value of the trivialization `i` in the measurable unit frame. -/
def frm (M : MagLine R A) (i : M.E.ι) (x : R.X) : ℂ := (√(M.w.w (M.j x) x) : ℂ) * M.E.g (M.j x) i x

theorem frm_ne {i : M.E.ι} {x : R.X} (hx : x ∈ (M.E.chart i).source) : frm M i x ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (M.w.pos _ x (M.j_mem x))).ne')
    (M.E.g_ne _ _ x ⟨M.j_mem x, hx⟩)

theorem flat_frm {s : M.E.ι → R.X → ℂ} (hs : M.E.IsSection s) {i : M.E.ι} {x : R.X}
    (hx : x ∈ (M.E.chart i).source) : M.flat s x = frm M i x * s i x := by
  rw [LineData.flat, hs.change (M.j x) i x ⟨M.j_mem x, hx⟩, frm, mul_assoc]

/-- Two vectors of the lowest level with the same inner products agree. -/
theorem eq_of_inner {u v : M.Space} (hu : u ∈ M.U a) (hv : v ∈ M.U a)
    (h : ∀ f s, M.Rep a f s → ⟪u, f⟫_ℂ = ⟪v, f⟫_ℂ) : u = v := by
  have h1 : u - v ∈ M.U a := Submodule.sub_mem _ hu hv
  obtain ⟨s, hs⟩ := (Solve.mem_U_iff M.toLineData a _).1 h1
  have h2 := h _ s hs
  have h3 : ⟪u - v, u - v⟫_ℂ = 0 := by rw [inner_sub_left, h2, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h3)

/-- The evaluation vector in the unit frame is a multiple of the one in a trivialization. -/
theorem Bas.eval_eq (B : Bas M a) {i : M.E.ι} {x : R.X} (hx : x ∈ (M.E.chart i).source) {e : M.Space}
    (he : M.IsEval a x e) : e = conj (frm M i x) • B.ev i x := by
  refine eq_of_inner he.1 (Submodule.smul_mem _ _ (B.vec_mem _)) fun f s hs => ?_
  rw [he.2 f s hs, inner_smul_left, conj_conj, B.inner_ev hs, flat_frm hs.1.1 hx]

theorem Bas.isEval (B : Bas M a) {i : M.E.ι} {x : R.X} (hx : x ∈ (M.E.chart i).source) :
    M.IsEval a x (conj (frm M i x) • B.ev i x) :=
  ⟨Submodule.smul_mem _ _ (B.vec_mem _), fun f s hs => by
    rw [inner_smul_left, conj_conj, B.inner_ev hs, flat_frm hs.1.1 hx]⟩

variable (M a) in
theorem exists_eval (x : R.X) : ∃ e : M.Space, M.IsEval a x e := by
  obtain ⟨B⟩ := exists_bas M a
  exact ⟨_, B.isEval (M.E.idx_mem x)⟩

theorem eval_unique {x : R.X} {e e' : M.Space} (h : M.IsEval a x e) (h' : M.IsEval a x e') : e = e' :=
  eq_of_inner h.1 h'.1 fun f s hs => by rw [h.2 f s hs, h'.2 f s hs]

/-! ### Zeros of the first and second order -/

theorem vanish_one {s : M.E.ι → R.X → ℂ} (hs : M.E.IsSection s) {i : M.E.ι} {x : R.X}
    (hx : x ∈ (M.E.chart i).source) : M.VanishTo s x 1 ↔ s i x = 0 := by
  rw [Twist.vanishTo_iff M.toLineData hs hx]
  constructor
  · intro h
    obtain ⟨C, hC⟩ := h.bound
    have := hC.self_of_nhds
    simpa using this
  · intro h
    have h1 := (hs.differentiableAt i hx).isBigO_sub
    have h2 : ContinuousAt (M.E.chart i) x := (M.E.chart i).continuousAt hx
    have h3 := h1.comp_tendsto h2
    refine (h3.congr' ?_ ?_)
    · filter_upwards [(M.E.chart i).open_source.mem_nhds hx] with y hy
      simp only [Function.comp_apply, (M.E.chart i).left_inv hy, (M.E.chart i).left_inv hx, h, sub_zero]
    · exact Filter.Eventually.of_forall fun y => by simp

theorem bigO_two {g : ℂ → ℂ} {z₀ : ℂ} (hg : ContDiffAt ℝ 2 g z₀) (h0 : g z₀ = 0) (h1 : fderiv ℝ g z₀ = 0) :
    g =O[𝓝 z₀] fun z => (z - z₀) ^ 2 := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ g) z₀ := hg.fderiv_right (by norm_num)
  have h2 := (hd.differentiableAt (by norm_num)).isBigO_sub
  obtain ⟨C, hC⟩ := h2.bound
  have h3 : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ g z := by
    filter_upwards [hg.eventually (by simp)] with z hz using hz.differentiableAt (by norm_num)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hC.and h3)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds z₀ hε] with z hz
  have hsub : Metric.closedBall z₀ ‖z - z₀‖ ⊆ Metric.ball z₀ ε :=
    Metric.closedBall_subset_ball (by rw [← dist_eq_norm]; exact hz)
  have hC0 : ∀ w ∈ Metric.closedBall z₀ ‖z - z₀‖, ‖fderiv ℝ g w‖ ≤ max C 0 * ‖z - z₀‖ := fun w hw => by
    have h4 := (hb w (hsub hw)).1
    rw [h1, sub_zero] at h4
    have h5 : ‖w - z₀‖ ≤ ‖z - z₀‖ := mem_closedBall_iff_norm.1 hw
    calc ‖fderiv ℝ g w‖ ≤ C * ‖w - z₀‖ := h4
      _ ≤ max C 0 * ‖w - z₀‖ := by gcongr; exact le_max_left _ _
      _ ≤ _ := by gcongr
  have h6 := (convex_closedBall z₀ ‖z - z₀‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun w hw => (hb w (hsub hw)).2) hC0 (Metric.mem_closedBall_self (norm_nonneg _))
    (mem_closedBall_iff_norm.2 le_rfl)
  rw [h0, sub_zero] at h6
  rcases le_total 0 C with hC1 | hC1
  · rw [max_eq_left hC1] at h6
    refine h6.trans (le_of_eq ?_)
    rw [norm_pow]; ring
  · -- then all derivatives vanish near `z₀`
    rw [max_eq_right hC1, zero_mul, zero_mul] at h6
    have h7 : g z = 0 := norm_le_zero_iff.1 h6
    have h8 := (hb z hz).1
    have h9 : 0 ≤ C * ‖z - z₀‖ := (norm_nonneg _).trans h8
    rw [h7, norm_zero, norm_pow]
    nlinarith [norm_nonneg (z - z₀)]

theorem vanish_two {s : M.E.ι → R.X → ℂ} (hs : M.IsTwisted a s) {i : M.E.ι} {x : R.X}
    (hx : x ∈ (M.E.chart i).source) : M.VanishTo s x 2 ↔
      s i x = 0 ∧ dC (fun z => s i ((M.E.chart i).symm z)) (M.E.chart i x) = 0 := by
  rw [Twist.vanishTo_iff M.toLineData hs.1 hx]
  have hcs : ContinuousAt (M.E.chart i).symm (M.E.chart i x) :=
    (M.E.chart i).continuousAt_symm ((M.E.chart i).map_source hx)
  have hli : (M.E.chart i).symm (M.E.chart i x) = x := (M.E.chart i).left_inv hx
  constructor
  · intro h
    have h0 : s i x = 0 := by
      obtain ⟨C, hC⟩ := h.bound
      have := hC.self_of_nhds
      simpa using this
    refine ⟨h0, ?_⟩
    have h1 : (fun z => s i ((M.E.chart i).symm z)) =O[𝓝 (M.E.chart i x)]
        fun z => ‖z - M.E.chart i x‖ ^ 2 := by
      have h2 : Filter.Tendsto (M.E.chart i).symm (𝓝 (M.E.chart i x)) (𝓝 x) := by
        have := hcs.tendsto
        rwa [hli] at this
      have h5 : (fun z => s i ((M.E.chart i).symm z)) =O[𝓝 (M.E.chart i x)]
          fun z => (z - M.E.chart i x) ^ 2 := by
        refine (h.comp_tendsto h2).congr' (Filter.Eventually.of_forall fun z => rfl) ?_
        filter_upwards [(M.E.chart i).open_target.mem_nhds ((M.E.chart i).map_source hx)] with z hz
        simp only [Function.comp_apply, (M.E.chart i).right_inv hz]
      refine h5.norm_right.congr_right fun z => ?_
      rw [norm_pow]
    have h3 := (Asymptotics.IsBigO.hasFDerivAt (𝕜 := ℝ) h1 (by norm_num)).fderiv
    rw [dC, h3]
    simp
  · rintro ⟨h0, h1⟩
    set g := fun z => s i ((M.E.chart i).symm z) with hg
    have h2 : g (M.E.chart i x) = 0 := by simp only [hg, hli, h0]
    have h3 : dbarC g (M.E.chart i x) = 0 := by
      have := hs.2 i x hx
      rw [HolLine.dbar_of_mem s hx, h0, mul_zero] at this
      exact this
    have h4 : fderiv ℝ g (M.E.chart i x) = 0 := by
      rw [dC] at h1
      rw [dbarC] at h3
      have e1 : fderiv ℝ g (M.E.chart i x) 1 = 0 := by linear_combination h1 + h3
      have e2 : fderiv ℝ g (M.E.chart i x) I = 0 := by
        linear_combination I * h1 - I * h3 + (fderiv ℝ g (M.E.chart i x) I) * I_mul_I
      ext v
      rw [real_lin, e1, e2]
      simp
    have h5 := bigO_two ((hs.1.contDiffAt i hx).of_le (by
      have : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
      exact this)) h2 h4
    refine (h5.comp_tendsto ((M.E.chart i).continuousAt hx)).congr' ?_ (Filter.Eventually.of_forall fun y => rfl)
    filter_upwards [(M.E.chart i).open_source.mem_nhds hx] with y hy
    simp only [hg, Function.comp_apply, (M.E.chart i).left_inv hy]

/-! ### One more pin is one more condition -/

theorem Uvan_add_one (B : Bas M a) {Z : R.X →₀ ℕ} {i : M.E.ι} {x : R.X} (hx : x ∈ (M.E.chart i).source)
    (hZ : Z x = 0) (f : M.Space) :
    f ∈ M.Uvan a (Finsupp.single x 1 + Z) ↔ f ∈ M.Uvan a Z ∧ ⟪B.ev i x, f⟫_ℂ = 0 := by
  classical
  rw [LineData.mem_Uvan_iff, LineData.mem_Uvan_iff]
  constructor
  · rintro ⟨s, hs, hv⟩
    refine ⟨⟨s, hs, fun p => ?_⟩, ?_⟩
    · rcases eq_or_ne p x with rfl | hp
      · rw [hZ]
        exact Solve.vanishTo_zero M.toLineData hs.1.1 p
      · have := hv p
        rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hp, zero_add] at this
    · have := hv x
      rw [Finsupp.add_apply, Finsupp.single_eq_same, hZ, add_zero, vanish_one hs.1.1 hx] at this
      rw [B.inner_ev hs, this]
  · rintro ⟨⟨s, hs, hv⟩, h0⟩
    rw [B.inner_ev hs] at h0
    refine ⟨s, hs, fun p => ?_⟩
    rcases eq_or_ne p x with rfl | hp
    · rw [Finsupp.add_apply, Finsupp.single_eq_same, hZ, add_zero, vanish_one hs.1.1 hx, h0]
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hp, zero_add]
      exact hv p

theorem Uvan_add_two (B : Bas M a) {Z : R.X →₀ ℕ} {i : M.E.ι} {x : R.X} (hx : x ∈ (M.E.chart i).source)
    (hZ : Z x = 0) (f : M.Space) : f ∈ M.Uvan a (Finsupp.single x 2 + Z) ↔
      f ∈ M.Uvan a (Finsupp.single x 1 + Z) ∧ ⟪B.dv i x, f⟫_ℂ = 0 := by
  classical
  rw [LineData.mem_Uvan_iff, LineData.mem_Uvan_iff]
  constructor
  · rintro ⟨s, hs, hv⟩
    have h2 := hv x
    rw [Finsupp.add_apply, Finsupp.single_eq_same, hZ, add_zero, vanish_two hs.1 hx] at h2
    refine ⟨⟨s, hs, fun p => ?_⟩, by rw [B.inner_dv hs hx, h2.2]⟩
    rcases eq_or_ne p x with rfl | hp
    · rw [Finsupp.add_apply, Finsupp.single_eq_same, hZ, add_zero, vanish_one hs.1.1 hx, h2.1]
    · have := hv p
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hp] at this ⊢
      exact this
  · rintro ⟨⟨s, hs, hv⟩, h0⟩
    rw [B.inner_dv hs hx] at h0
    refine ⟨s, hs, fun p => ?_⟩
    rcases eq_or_ne p x with rfl | hp
    · have h2 := hv p
      rw [Finsupp.add_apply, Finsupp.single_eq_same, hZ, add_zero, vanish_one hs.1.1 hx] at h2
      rw [Finsupp.add_apply, Finsupp.single_eq_same, hZ, add_zero, vanish_two hs.1 hx]
      exact ⟨h2, h0⟩
    · have := hv p
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hp] at this ⊢
      exact this

theorem Uvan_le {Z Z' : R.X →₀ ℕ} (h : Z ≤ Z') : M.Uvan a Z' ≤ M.Uvan a Z := by
  intro f hf
  rw [LineData.mem_Uvan_iff] at hf ⊢
  obtain ⟨s, hs, hv⟩ := hf
  refine ⟨s, hs, fun p => (hv p).trans ?_⟩
  refine Asymptotics.IsBigO.trans ?_ (Asymptotics.isBigO_refl _ _)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (h p)
  have hc : ContinuousAt (fun x => (M.E.chart (M.E.idx p) x - M.E.chart (M.E.idx p) p) ^ m) p :=
    (((M.E.chart (M.E.idx p)).continuousAt (M.E.idx_mem p)).sub continuousAt_const).pow m
  have h1 := (Asymptotics.isBigO_refl (fun x => (M.E.chart (M.E.idx p) x - M.E.chart (M.E.idx p) p) ^ Z p)
    (𝓝 p)).mul (hc.tendsto.isBigO_one ℂ)
  simpa only [hm, pow_add, mul_one] using h1

theorem Uvan_le_U (Z : R.X →₀ ℕ) : M.Uvan a Z ≤ M.U a := Uvan_le zero_le

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (W : FockRep M.Space F)

/-- The vectors whose annihilator kills a state form a closed subspace. -/
def killer (ψ : F) : Submodule ℂ M.Space where
  carrier := {f | W.a f ψ = 0}
  zero_mem' := by simp
  add_mem' := fun {f g} (hf : W.a f ψ = 0) (hg : W.a g ψ = 0) => by
    change W.a (f + g) ψ = 0
    rw [map_add, add_apply, hf, hg, add_zero]
  smul_mem' := fun c f (hf : W.a f ψ = 0) => by
    change W.a (c • f) ψ = 0
    rw [LinearMap.map_smulₛₗ, smul_apply, hf, smul_zero]

theorem killer_closed (ψ : F) : IsClosed (killer W ψ : Set M.Space) := by
  have h1 : Continuous fun f : M.Space => W.a f ψ :=
    (ContinuousLinearMap.apply ℂ F ψ).continuous.comp (FockAlg.continuous_a W)
  exact isClosed_eq h1 continuous_const

/-- One linear condition on the sections is one condition on the states. -/
theorem kill_iff {U₁ U₂ : Submodule ℂ M.Space} [FiniteDimensional ℂ U₁] {u : M.Space}
    (h : ∀ f, f ∈ U₂ ↔ f ∈ U₁ ∧ ⟪u, f⟫_ℂ = 0) (ψ : F) :
    (∀ f ∈ U₂ᗮ, W.a f ψ = 0) ↔ (∀ f ∈ U₁ᗮ, W.a f ψ = 0) ∧ W.a u ψ = 0 := by
  constructor
  · intro H
    refine ⟨fun f hf => H f (Submodule.orthogonal_le (fun g hg => ((h g).1 hg).1) hf), H u ?_⟩
    rw [Submodule.mem_orthogonal']
    exact fun g hg => ((h g).1 hg).2
  · rintro ⟨H, hu⟩ f hf
    have hc : IsClosed (U₁ : Set M.Space) := U₁.closed_of_finiteDimensional
    have e1 : U₂ = (U₁ᗮ ⊔ ℂ ∙ u)ᗮ := by
      have : CompleteSpace U₁ := FiniteDimensional.complete ℂ _
      rw [← Submodule.inf_orthogonal, Submodule.orthogonal_orthogonal]
      ext g
      rw [h g, Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [e1, Submodule.orthogonal_orthogonal_eq_closure] at hf
    have h2 : U₁ᗮ ⊔ ℂ ∙ u ≤ killer W ψ := by
      refine sup_le (fun g hg => H g hg) ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact hu
    exact Submodule.topologicalClosure_minimal _ h2 (killer_closed W ψ) hf

theorem ground_add_one (B : Bas M a) {Z : R.X →₀ ℕ} {i : M.E.ι} {x : R.X} (hx : x ∈ (M.E.chart i).source)
    (hZ : Z x = 0) (N : ℕ) (ψ : F) : ψ ∈ M.ground W a (Finsupp.single x 1 + Z) N ↔
      ψ ∈ M.ground W a Z N ∧ W.a (B.ev i x) ψ = 0 := by
  have := finite_U M a
  have : FiniteDimensional ℂ (M.Uvan a Z) := Submodule.finiteDimensional_of_le (Uvan_le_U Z)
  have h1 := kill_iff W (Uvan_add_one B hx hZ) ψ
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _) ∧ _
  rw [h1]
  tauto

theorem ground_add_two (B : Bas M a) {Z : R.X →₀ ℕ} {i : M.E.ι} {x : R.X} (hx : x ∈ (M.E.chart i).source)
    (hZ : Z x = 0) (N : ℕ) (ψ : F) : ψ ∈ M.ground W a (Finsupp.single x 2 + Z) N ↔
      ψ ∈ M.ground W a (Finsupp.single x 1 + Z) N ∧ W.a (B.dv i x) ψ = 0 := by
  have := finite_U M a
  have : FiniteDimensional ℂ (M.Uvan a (Finsupp.single x 1 + Z)) :=
    Submodule.finiteDimensional_of_le (Uvan_le_U _)
  have h1 := kill_iff W (Uvan_add_two B hx hZ) ψ
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _) ∧ _
  rw [h1]
  tauto

theorem ground_mono {Z Z' : R.X →₀ ℕ} (h : Z ≤ Z') (N : ℕ) : M.ground W a Z' N ≤ M.ground W a Z N :=
  fun _ hψ => ⟨hψ.1, fun f hf => hψ.2.1 f (Submodule.orthogonal_le (Uvan_le h) hf), hψ.2.2⟩

/-! ### Removing one electron -/

theorem anti_apply (f g : M.Space) (ψ : F) : W.a f (W.a g ψ) = -W.a g (W.a f ψ) := by
  have h1 := congrArg (fun T : F →L[ℂ] F => T ψ) (W.anti f g)
  exact eq_neg_of_add_eq_zero_left h1

/-- The third order condition in the definition of the Laughlin states holds for all vectors of the span. -/
theorem laughlin_third {N : ℕ} {ψ : F} (hψ : ψ ∈ M.laughlin W a N) {x : R.X} {k : M.Space}
    (hk : M.IsEval a x k) (η : F) (φ : M.Space) (s : M.E.ι → R.X → ℂ) (hs : M.Rep a φ s)
    (h : ∀ f ∈ M.U a, ⟪f, φ⟫_ℂ = ⟪η, W.a f (W.a k ψ)⟫_ℂ) : M.VanishTo s x 3 := by
  obtain ⟨B⟩ := exists_bas M a
  -- the section of the remaining electron depends linearly on the state
  set S : F → M.E.ι → R.X → ℂ := fun ψ i y => ∑ l, ⟪η, W.a (B.e l) (W.a k ψ)⟫_ℂ * B.S l i y with hS
  have hSrep : ∀ ψ, M.Rep a (∑ l, ⟪η, W.a (B.e l) (W.a k ψ)⟫_ℂ • B.e l) (S ψ) := fun ψ => rep_sum B.rep _
  have hin : ∀ ψ, ∀ f ∈ M.U a, ⟪f, ∑ l, ⟪η, W.a (B.e l) (W.a k ψ)⟫_ℂ • B.e l⟫_ℂ = ⟪η, W.a f (W.a k ψ)⟫_ℂ := by
    intro ψ f hf
    rw [inner_sum]
    have e1 : W.a f = ∑ l, conj ⟪B.e l, f⟫_ℂ • W.a (B.e l) := by
      conv_lhs => rw [B.span f hf, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [LinearMap.map_smulₛₗ]
    rw [e1, sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [inner_smul_right, smul_apply, inner_smul_right, inner_conj_symm]
    ring
  have key : M.VanishTo (S ψ) x 3 := by
    refine Submodule.span_induction (p := fun ψ _ => M.VanishTo (S ψ) x 3) ?_ ?_ ?_ ?_ hψ
    · rintro ψ ⟨-, -, h3⟩
      exact h3 x k hk η _ _ (hSrep ψ) (hin ψ)
    · have : S 0 = 0 := by
        funext i y
        simp [hS]
      rw [this]
      exact Asymptotics.isBigO_zero _ _
    · intro ψ₁ ψ₂ _ _ h1 h2
      have : S (ψ₁ + ψ₂) = S ψ₁ + S ψ₂ := by
        funext i y
        simp only [hS, map_add, inner_add_right, add_mul, Finset.sum_add_distrib, Pi.add_apply]
      rw [this]
      exact Asymptotics.IsBigO.add h1 h2
    · intro c ψ₁ _ h1
      have : S (c • ψ₁) = c • S ψ₁ := by
        funext i y
        simp only [hS, map_smul, inner_smul_right, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
      rw [this]
      exact Asymptotics.IsBigO.const_smul_left h1 c
  have e2 : φ = ∑ l, ⟪η, W.a (B.e l) (W.a k ψ)⟫_ℂ • B.e l := by
    refine eq_of_inner ((Solve.mem_U_iff M.toLineData a φ).2 ⟨s, hs⟩)
      ((Solve.mem_U_iff M.toLineData a _).2 ⟨_, hSrep ψ⟩) fun f t ht => ?_
    have hf : f ∈ M.U a := (Solve.mem_U_iff M.toLineData a f).2 ⟨t, ht⟩
    rw [← inner_conj_symm, h f hf, ← hin ψ f hf, inner_conj_symm]
  rw [e2] at hs
  rw [LineData.Rep.unique M.toLineData hs (hSrep ψ)]
  exact key

end One

end Mass

/-- **Removing one electron**, algebra: the annihilator of the evaluation vector at `c` maps the ground
space with the pins `D` into the one with the pins `D + 3c` and one electron less. -/
theorem contraction_mem (R : RefSurface) (A : ℝ) (M : MagLine R A) {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F) (a : closedForms R.X)
    (D : R.X →₀ ℕ) (N : ℕ) (c : R.X) (e : M.Space) (he : M.IsEval a c e) (ψ : F)
    (hψ : ψ ∈ M.ground W a D (N + 1)) : W.a e ψ ∈ M.ground W a (D + Finsupp.single c 3) N := by
  classical
  refine ⟨FockRep.a_mem_sector W e N ψ hψ.1, fun f hf => ?_, fun i x hx u₀ u₁ hu => ?_⟩
  · by_cases hD : D c = 0
    · -- the wave function of one of the remaining electrons
      refine ext_inner_left ℂ fun η => ?_
      rw [inner_zero_right]
      have := Mass.finite_U M a
      have hU : ∀ g ∈ (M.Uvan a D)ᗮ, W.a g (W.a e ψ) = 0 := fun g hg => by
        rw [Mass.anti_apply, hψ.2.1 g hg, map_zero, neg_zero]
      -- the vector that represents it
      let L : M.Space →ₗ⋆[ℂ] ℂ :=
        { toFun := fun g => ⟪η, W.a g (W.a e ψ)⟫_ℂ
          map_add' := fun g g' => by simp only [map_add, add_apply, inner_add_right]
          map_smul' := fun z g => by
            simp only [LinearMap.map_smulₛₗ, smul_apply, inner_smul_right, smul_eq_mul] }
      obtain ⟨B⟩ := Mass.exists_bas M a
      set φ : M.Space := ∑ l, ⟪η, W.a (B.e l) (W.a e ψ)⟫_ℂ • B.e l with hφ
      have hrep := Mass.rep_sum B.rep fun l => ⟪η, W.a (B.e l) (W.a e ψ)⟫_ℂ
      have hin : ∀ g, ⟪g, φ⟫_ℂ = ⟪η, W.a g (W.a e ψ)⟫_ℂ := by
        intro g
        have e0 : W.a g (W.a e ψ) = W.a (∑ l, ⟪B.e l, g⟫_ℂ • B.e l) (W.a e ψ) := by
          have h1 : g - ∑ l, ⟪B.e l, g⟫_ℂ • B.e l ∈ (M.U a)ᗮ := by
            rw [Submodule.mem_orthogonal]
            intro f hf
            rw [B.span f hf, sum_inner]
            refine Finset.sum_eq_zero fun l _ => ?_
            rw [inner_smul_left, inner_sub_right, B.on.inner_right_fintype (fun l => ⟪B.e l, g⟫_ℂ) l,
              sub_self, mul_zero]
          have h2 := hU _ (Submodule.orthogonal_le (Mass.Uvan_le_U D) h1)
          rw [map_sub, sub_apply] at h2
          exact sub_eq_zero.1 h2
        rw [e0, hφ, inner_sum, map_sum, sum_apply, inner_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [inner_smul_right, LinearMap.map_smulₛₗ, smul_apply, inner_smul_right]
        change _ = conj ⟪B.e l, g⟫_ℂ * _
        rw [inner_conj_symm]
        ring
      have hφD : φ ∈ M.Uvan a D := by
        have : FiniteDimensional ℂ (M.Uvan a D) := Submodule.finiteDimensional_of_le (Mass.Uvan_le_U D)
        have : CompleteSpace (M.Uvan a D) := FiniteDimensional.complete ℂ _
        rw [← Submodule.orthogonal_orthogonal (M.Uvan a D), Submodule.mem_orthogonal]
        intro g hg
        rw [hin, hU g hg, inner_zero_right]
      obtain ⟨s, hs, hv⟩ := (LineData.mem_Uvan_iff M.toLineData a D φ).1 hφD
      have hL : ψ ∈ M.laughlin W a (N + 1) := by
        rw [← ground_eq_laughlin R A M W a (N + 1)]
        exact Mass.ground_mono W zero_le (N + 1) hψ
      have h3 : M.VanishTo s c 3 := Mass.laughlin_third W hL he η φ s hs fun g _ => hin g
      have hφ3 : φ ∈ M.Uvan a (D + Finsupp.single c 3) := by
        rw [LineData.mem_Uvan_iff]
        refine ⟨s, hs, fun p => ?_⟩
        rcases eq_or_ne p c with rfl | hp
        · rw [Finsupp.add_apply, hD, zero_add, Finsupp.single_eq_same]
          exact h3
        · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hp, add_zero]
          exact hv p
      rw [← hin]
      exact Submodule.inner_left_of_mem_orthogonal hφ3 hf
    · -- the electron cannot be at a pin
      have h1 : W.a e ψ = 0 := by
        refine hψ.2.1 e ?_
        rw [Submodule.mem_orthogonal']
        intro g hg
        obtain ⟨s, hs, hv⟩ := (LineData.mem_Uvan_iff M.toLineData a D g).1 hg
        have h2 : M.VanishTo s c 1 := by
          have h3 : g ∈ M.Uvan a (Finsupp.single c 1) := by
            refine Mass.Uvan_le ?_ hg
            rw [Finsupp.single_le_iff]
            exact Nat.one_le_iff_ne_zero.2 hD
          obtain ⟨s', hs', hv'⟩ := (LineData.mem_Uvan_iff M.toLineData a _ g).1 h3
          have := hv' c
          rwa [Finsupp.single_eq_same, LineData.Rep.unique M.toLineData hs' hs] at this
        rw [he.2 g s hs, Mass.flat_frm hs.1.1 (M.j_mem c), (Mass.vanish_one hs.1.1 (M.j_mem c)).1 h2, mul_zero]
      rw [h1, map_zero]
  · rw [Mass.anti_apply W u₀ e, map_neg, Mass.anti_apply W u₁ e, hψ.2.2 i x hx u₀ u₁ hu, map_zero, neg_zero,
      neg_zero]

namespace Mass

/-! ### Compression to a finite-dimensional subspace -/

section Comp

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (j : E →ₗᵢ[ℂ] F)

/-- The adjoint of the inclusion. -/
def jad : F →L[ℂ] E := ContinuousLinearMap.adjoint j.toContinuousLinearMap

theorem inner_jad (x : E) (y : F) : ⟪x, jad j y⟫_ℂ = ⟪j x, y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem jad_inner (x : E) (y : F) : ⟪jad j y, x⟫_ℂ = ⟪y, j x⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem jad_j (x : E) : jad j (j x) = x := by
  refine ext_inner_left ℂ fun y => ?_
  rw [inner_jad, j.inner_map_map]

/-- The projection to the range of the inclusion. -/
def pj : F →L[ℂ] F := j.toContinuousLinearMap ∘L jad j

theorem pj_apply (y : F) : pj j y = j (jad j y) := rfl

theorem pj_of_mem {y : F} (h : y ∈ LinearMap.range j.toLinearMap) : pj j y = y := by
  obtain ⟨x, rfl⟩ := h
  change j (jad j (j x)) = j x
  rw [jad_j]

theorem star_pj : star (pj j) = pj j := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, pj_apply, pj_apply,
    ← jad_inner, ← inner_jad]

theorem norm_jad_le (y : F) : ‖jad j y‖ ≤ ‖y‖ := by
  have h1 : ‖jad j y‖ * ‖jad j y‖ ≤ ‖jad j y‖ * ‖y‖ := by
    have h2 : ‖⟪jad j y, jad j y⟫_ℂ‖ = ‖jad j y‖ * ‖jad j y‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow]
      simp [sq]
    rw [← h2, inner_jad]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [j.norm_map]
  rcases (norm_nonneg (jad j y)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left h1 h

/-- The compression of an operator to the space `E`. -/
def cV : (F →L[ℂ] F) →L[ℂ] (E →L[ℂ] E) :=
  (ContinuousLinearMap.compL ℂ E F E (jad j)).comp
    ((ContinuousLinearMap.compL ℂ E F F).flip j.toContinuousLinearMap)

theorem cV_apply (X : F →L[ℂ] F) (x : E) : cV j X x = jad j (X (j x)) := rfl

theorem cV_mul {X Y : F →L[ℂ] F} (h : X * pj j = X ∨ pj j * Y = Y) :
    cV j (X * Y) = cV j X * cV j Y := by
  ext x
  change jad j (X (Y (j x))) = jad j (X (pj j (Y (j x))))
  rcases h with h | h
  · have := congrArg (fun T : F →L[ℂ] F => T (Y (j x))) h
    change X (pj j (Y (j x))) = X (Y (j x)) at this
    rw [this]
  · have := congrArg (fun T : F →L[ℂ] F => T (j x)) h
    change pj j (Y (j x)) = Y (j x) at this
    rw [this]

theorem cV_star (X : F →L[ℂ] F) : cV j (star X) = star (cV j X) := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
  change ⟪cV j (star X) x, y⟫_ℂ = ⟪ContinuousLinearMap.adjoint (cV j X) x, y⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left, cV_apply, cV_apply, jad_inner, inner_jad,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem norm_cV_le (X : F →L[ℂ] F) : ‖cV j X‖ ≤ ‖X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [cV_apply]
  refine (norm_jad_le j _).trans ((X.le_opNorm _).trans ?_)
  rw [j.norm_map]

variable {j}

theorem star_le {G : Submodule ℂ F} [G.HasOrthogonalProjection] (h : G ≤ LinearMap.range j.toLinearMap) :
    pj j * G.starProjection = G.starProjection ∧ G.starProjection * pj j = G.starProjection := by
  have h1 : pj j * G.starProjection = G.starProjection := by
    ext x
    exact pj_of_mem j (h (G.starProjection_apply_mem x))
  refine ⟨h1, ?_⟩
  have h2 := congrArg star h1
  rwa [star_mul, (isStarProjection_starProjection (U := G)).isSelfAdjoint.star_eq, star_pj] at h2

theorem cV_proj {G : Submodule ℂ F} [G.HasOrthogonalProjection] (h : G ≤ LinearMap.range j.toLinearMap) :
    IsStarProjection (cV j G.starProjection) := by
  have hG := isStarProjection_starProjection (U := G)
  refine ⟨?_, ?_⟩
  · change _ * _ = _
    rw [← cV_mul j (Or.inl (star_le h).2), hG.isIdempotentElem.eq]
  · change star _ = _
    rw [← cV_star, hG.isSelfAdjoint.star_eq]

theorem cV_rk {G : Submodule ℂ F} [G.HasOrthogonalProjection] (h : G ≤ LinearMap.range j.toLinearMap) :
    rk (cV j G.starProjection) = Module.finrank ℂ G := by
  have h1 : LinearMap.range (cV j G.starProjection : E →ₗ[ℂ] E) = G.comap j.toLinearMap := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change j (jad j (G.starProjection (j y))) ∈ G
      rw [← pj_apply, pj_of_mem j (h (G.starProjection_apply_mem _))]
      exact G.starProjection_apply_mem _
    · intro hx
      refine ⟨x, ?_⟩
      change jad j (G.starProjection (j x)) = x
      have h2 : G.starProjection (j x) = j x := G.starProjection_eq_self_iff.2 hx
      rw [h2, jad_j]
  have h2 : (G.comap j.toLinearMap).map j.toLinearMap = G := by
    rw [Submodule.map_comap_eq, inf_eq_right]
    exact h
  rw [rk, h1, (Submodule.equivMapOfInjective j.toLinearMap j.injective _).finrank_eq, h2]

/-- The trace on a subspace is a trace on `E`. -/
theorem trOn_eq [FiniteDimensional ℂ E] {G : Submodule ℂ F} [G.HasOrthogonalProjection]
    (h : G ≤ LinearMap.range j.toLinearMap) (X : F →L[ℂ] F) :
    trOn G X = tr E (cV j G.starProjection * cV j X) := by
  have hf : FiniteDimensional ℂ G := Submodule.finiteDimensional_of_le h
  rw [← cV_mul j (Or.inl (star_le h).2), tr_apply, trOn]
  let i : G →ₗ[ℂ] E := (jad j ∘L G.subtypeL : G →L[ℂ] E)
  let q : E →ₗ[ℂ] G := (G.orthogonalProjectionOnto ∘L X ∘L j.toContinuousLinearMap : E →L[ℂ] G)
  have h1 : ((cV j (G.starProjection * X) : E →L[ℂ] E) : E →ₗ[ℂ] E) = i ∘ₗ q := by
    ext x
    rfl
  have h2 : ((G.orthogonalProjectionOnto ∘L X ∘L G.subtypeL : G →L[ℂ] G) : G →ₗ[ℂ] G) = q ∘ₗ i := by
    ext x
    change _ = ((G.orthogonalProjectionOnto (X (pj j x)) : G) : F)
    rw [pj_of_mem j (h x.2)]
    rfl
  rw [h1, h2, LinearMap.trace_comp_comm']

/-! ### Families of projections in `E` -/

section fam

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {Φ : T → F →L[ℂ] F} {t : T}

variable (j) in
/-- The family compressed to `E`. -/
def red (Φ : T → F →L[ℂ] F) (t : T) : E →L[ℂ] E := cV j (Φ t)

theorem red_fderiv (h : DifferentiableAt ℝ Φ t) (v : T) :
    fderiv ℝ (red j Φ) t v = cV j (fderiv ℝ Φ t v) := by
  have h1 : HasFDerivAt (red j Φ) (((cV j).restrictScalars ℝ).comp (fderiv ℝ Φ t)) t :=
    ((cV j).hasFDerivAt.restrictScalars ℝ).comp t h.hasFDerivAt
  rw [h1.fderiv]
  rfl

theorem red_contDiffOn {O : Set T} (h : ContDiffOn ℝ ∞ Φ O) : ContDiffOn ℝ ∞ (red j Φ) O :=
  ((cV j).contDiff.restrict_scalars ℝ).comp_contDiffOn h

/-- The family takes its values in the operators on `E`. -/
theorem fderiv_absorb (h : DifferentiableAt ℝ Φ t)
    (hV : ∀ᶠ s in 𝓝 t, pj j * Φ s = Φ s ∧ Φ s * pj j = Φ s) (v : T) :
    pj j * fderiv ℝ Φ t v = fderiv ℝ Φ t v ∧
      fderiv ℝ Φ t v * pj j = fderiv ℝ Φ t v := by
  constructor
  · have h1 := fderiv_mul_apply (differentiableAt_const (pj j)) h v
    have h2 : (fun y => pj j * Φ y) =ᶠ[𝓝 t] Φ := by
      filter_upwards [hV] with y hy using hy.1
    rw [h2.fderiv_eq] at h1
    simpa using h1.symm
  · have h1 := fderiv_mul_apply h (differentiableAt_const (pj j)) v
    have h2 : (fun y => Φ y * pj j) =ᶠ[𝓝 t] Φ := by
      filter_upwards [hV] with y hy using hy.2
    rw [h2.fderiv_eq] at h1
    simpa using h1.symm

theorem red_chern (h : DifferentiableAt ℝ Φ t)
    (hV : ∀ᶠ s in 𝓝 t, pj j * Φ s = Φ s ∧ Φ s * pj j = Φ s) (u v : T) :
    chern (red j Φ) t u v = cV j (chern Φ t u v) := by
  have h0 := hV.self_of_nhds
  have hu := fderiv_absorb h hV u
  have hv := fderiv_absorb h hV v
  rw [chern, chern, curvature, curvature, map_smul, red_fderiv h, red_fderiv h]
  congr 1
  have a1 : cV j (Φ t * (fderiv ℝ Φ t u * fderiv ℝ Φ t v - fderiv ℝ Φ t v * fderiv ℝ Φ t u) * Φ t) =
      cV j (Φ t * (fderiv ℝ Φ t u * fderiv ℝ Φ t v - fderiv ℝ Φ t v * fderiv ℝ Φ t u)) * cV j (Φ t) :=
    cV_mul j (Or.inr h0.1)
  rw [a1, cV_mul j (Or.inl h0.2), map_sub, cV_mul j (Or.inl hu.2), cV_mul j (Or.inl hv.2)]
  rfl

theorem red_dbar {Φ : ℂ → F →L[ℂ] F} {ζ : ℂ} (h : DifferentiableAt ℝ Φ ζ) :
    dbarOp (red j Φ) ζ = cV j (dbarOp Φ ζ) := by
  rw [dbarOp, dbarOp, red_fderiv h, red_fderiv h, map_add, map_smul]

/-- The compressed family is holomorphic. -/
theorem HolFam.red {Φ : ℂ → F →L[ℂ] F} {Ω : Set ℂ} (h : HolFam Φ Ω) {G : ℂ → Submodule ℂ F}
    [∀ ζ, (G ζ).HasOrthogonalProjection] (hG : ∀ ζ ∈ Ω, Φ ζ = (G ζ).starProjection) (hV : ∀ ζ ∈ Ω, G ζ ≤ LinearMap.range j.toLinearMap) :
    HolFam (Mass.red j Φ) Ω where
  isOpen := h.isOpen
  smooth := red_contDiffOn h.smooth
  proj ζ hζ := by
    rw [Mass.red, hG ζ hζ]
    exact cV_proj (hV ζ hζ)
  hol ζ hζ := by
    rw [red_dbar (h.diffAt hζ), Mass.red]
    have h1 : Φ ζ * pj j = Φ ζ := by rw [hG ζ hζ]; exact (star_le (hV ζ hζ)).2
    rw [← cV_mul j (Or.inl h1), h.hol ζ hζ]

/-- The trace of the curvature on the ranges. -/
theorem trOn_chern [FiniteDimensional ℂ E] {G : T → Submodule ℂ F} [∀ s, (G s).HasOrthogonalProjection]
    (h : DifferentiableAt ℝ Φ t) (hG : ∀ᶠ s in 𝓝 t, Φ s = (G s).starProjection ∧ G s ≤ LinearMap.range j.toLinearMap) (u v : T) :
    trOn (G t) (chern Φ t u v) = tr E (chern (red j Φ) t u v) := by
  obtain ⟨h1, h2⟩ := hG.self_of_nhds
  have hV : ∀ᶠ s in 𝓝 t, pj j * Φ s = Φ s ∧ Φ s * pj j = Φ s := by
    filter_upwards [hG] with s hs
    rw [hs.1]
    exact star_le hs.2
  rw [trOn_eq h2, red_chern h hV, ← cV_mul j (Or.inl (star_le h2).2), ← h1]
  congr 2
  rw [chern, curvature, mul_smul_comm]
  congr 1
  have hi : Φ t * Φ t = Φ t := by
    rw [h1]
    exact (isStarProjection_starProjection (U := G t)).isIdempotentElem.eq
  simp only [← mul_assoc, hi]

end fam

end Comp

/-! ### The curvature in other coordinates -/

section change

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {T T' : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup T'] [NormedSpace ℝ T']

theorem curvature_change {Φ : T → F →L[ℂ] F} {f : T' → T} {f' : T' →L[ℝ] T} {p : T'}
    (hΦ : DifferentiableAt ℝ Φ (f p)) (hf : HasFDerivAt f f' p) (u v : T') :
    curvature (fun q => Φ (f q)) p u v = curvature Φ (f p) (f' u) (f' v) := by
  have h : HasFDerivAt (fun q => Φ (f q)) ((fderiv ℝ Φ (f p)).comp f') p := hΦ.hasFDerivAt.comp p hf
  simp only [curvature, h.fderiv, ContinuousLinearMap.comp_apply]

theorem chern_change {Φ : T → F →L[ℂ] F} {f : T' → T} {f' : T' →L[ℝ] T} {p : T'}
    (hΦ : DifferentiableAt ℝ Φ (f p)) (hf : HasFDerivAt f f' p) (u v : T') :
    chern (fun q => Φ (f q)) p u v = chern Φ (f p) (f' u) (f' v) := by
  rw [chern, chern, curvature_change hΦ hf]

theorem curvature_congr {Φ Ψ : T → F →L[ℂ] F} {p : T} (h : Φ =ᶠ[𝓝 p] Ψ) (u v : T) :
    curvature Φ p u v = curvature Ψ p u v := by
  rw [curvature, curvature, h.fderiv_eq, h.eq_of_nhds]

theorem chern_congr {Φ Ψ : T → F →L[ℂ] F} {p : T} (h : Φ =ᶠ[𝓝 p] Ψ) (u v : T) :
    chern Φ p u v = chern Ψ p u v := by rw [chern, chern, curvature_congr h]

/-- The curvature is a two-form: a complex linear change of the variable multiplies it by the square of
the modulus. -/
theorem chern_rotate (Φ : ℂ → F →L[ℂ] F) (p c : ℂ) :
    chern Φ p c (c * I) = ((‖c‖ ^ 2 : ℝ) : ℂ) • chern Φ p 1 I := by
  have h1 : ∀ v : ℂ, fderiv ℝ Φ p v = (v.re : ℂ) • fderiv ℝ Φ p 1 + (v.im : ℂ) • fderiv ℝ Φ p I := fun v => by
    have h4 : v = v.re • (1 : ℂ) + v.im • I := by simp [Complex.re_add_im]
    conv_lhs => rw [h4, map_add, map_smul, map_smul]
    rfl
  rw [chern, chern, curvature, curvature, smul_comm, h1 c, h1 (c * I)]
  congr 1
  set A := fderiv ℝ Φ p 1
  set B := fderiv ℝ Φ p I
  have h2 : (c * I).re = -c.im := by simp
  have h3 : (c * I).im = c.re := by simp
  rw [h2, h3]
  have h4 : ((‖c‖ ^ 2 : ℝ) : ℂ) = (c.re : ℂ) * c.re + (c.im : ℂ) * c.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    push_cast
    ring
  have h5 : ((c.re : ℂ) • A + (c.im : ℂ) • B) * (((-c.im : ℝ) : ℂ) • A + (c.re : ℂ) • B) -
      (((-c.im : ℝ) : ℂ) • A + (c.re : ℂ) • B) * ((c.re : ℂ) • A + (c.im : ℂ) • B) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) • (A * B - B * A) := by
    rw [h4]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ofReal_neg]
    module
  rw [h5, mul_smul_comm, smul_mul_assoc]

end change

end Mass

namespace Mass

section Fam

variable {R : RefSurface} {A : ℝ} {M : MagLine R A} {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F) (a : closedForms R.X)

/-! ### The states with all particles in the lowest level -/

/-- The states of `N` particles in the lowest level. -/
def full (N : ℕ) : Submodule ℂ F where
  carrier := {ψ | ψ ∈ W.sector N ∧ ∀ f ∈ (M.U a)ᗮ, W.a f ψ = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun f _ => map_zero _⟩
  add_mem' := by
    rintro ψ φ ⟨h1, h2⟩ ⟨h1', h2'⟩
    exact ⟨Submodule.add_mem _ h1 h1', fun f hf => by rw [map_add, h2 f hf, h2' f hf, add_zero]⟩
  smul_mem' := by
    rintro c ψ ⟨h1, h2⟩
    exact ⟨Submodule.smul_mem _ c h1, fun f hf => by rw [map_smul, h2 f hf, smul_zero]⟩

theorem ground_le_full (D : R.X →₀ ℕ) (N : ℕ) : M.ground W a D N ≤ full W a N := fun _ hψ =>
  ⟨hψ.1, fun f hf => hψ.2.1 f (Submodule.orthogonal_le (Uvan_le_U D) hf)⟩

/-- The number operator of the lowest level. -/
theorem num_full (B : Bas M a) {N : ℕ} {ψ : F} (hψ : ψ ∈ full W a N) :
    ∑ l, W.cr (B.e l) (W.a (B.e l) ψ) = (N : ℂ) • ψ := by
  rw [← Transfer.num_of_kill B.on hψ.1 fun g hg => hψ.2 g ?_, Transfer.num_apply]
  rw [Submodule.mem_orthogonal]
  intro f hf
  rw [B.span f hf, sum_inner]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [inner_smul_left, hg l, mul_zero]

theorem a_mem_full (f : M.Space) {N : ℕ} {ψ : F} (hψ : ψ ∈ full W a (N + 1)) : W.a f ψ ∈ full W a N :=
  ⟨FockRep.a_mem_sector W f N ψ hψ.1, fun g hg => by rw [anti_apply, hψ.2 g hg, map_zero, neg_zero]⟩

theorem full_finite : ∀ N : ℕ, FiniteDimensional ℂ (full W a N)
  | 0 => by
      have h1 : full W a 0 ≤ ℂ ∙ W.vac := by
        intro ψ hψ
        have h2 : W.sector 0 ≤ (ℂ ∙ W.vac).topologicalClosure := by
          refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
          rintro _ ⟨l, hl, rfl⟩
          rw [List.length_eq_zero_iff.1 hl]
          exact mem_singleton _
        have h3 := h2 hψ.1
        rwa [(Submodule.closed_of_finiteDimensional (ℂ ∙ W.vac)).submodule_topologicalClosure_eq] at h3
      exact Submodule.finiteDimensional_of_le h1
  | N + 1 => by
      have := full_finite N
      obtain ⟨B⟩ := exists_bas M a
      let T : full W a (N + 1) →ₗ[ℂ] (Fin B.n → full W a N) :=
        { toFun := fun ψ l => ⟨W.a (B.e l) ψ, a_mem_full W a _ ψ.2⟩
          map_add' := fun ψ φ => by
            funext l
            exact Subtype.ext (map_add (W.a (B.e l)) (ψ : F) (φ : F))
          map_smul' := fun c ψ => by
            funext l
            exact Subtype.ext (map_smul (W.a (B.e l)) c (ψ : F)) }
      refine FiniteDimensional.of_injective T ((injective_iff_map_eq_zero T).2 fun ψ hψ => ?_)
      have h1 := num_full W a B ψ.2
      have h2 : ∀ l, W.a (B.e l) (ψ : F) = 0 := fun l =>
        congrArg (fun x : Fin B.n → full W a N => ((x l : full W a N) : F)) hψ
      simp only [h2, map_zero, Finset.sum_const_zero] at h1
      have h3 : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
      exact Subtype.ext ((smul_eq_zero.1 h1.symm).resolve_left h3)

theorem ground_finite (D : R.X →₀ ℕ) (N : ℕ) : FiniteDimensional ℂ (M.ground W a D N) := by
  have := full_finite W a N
  exact Submodule.finiteDimensional_of_le (ground_le_full W a D N)

theorem ground_closure (D : R.X →₀ ℕ) (N : ℕ) :
    (M.ground W a D N).topologicalClosure = M.ground W a D N := by
  have := ground_finite W a D N
  exact (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq

theorem P_mem (D : R.X →₀ ℕ) (N : ℕ) (ψ : F) : M.P W a D N ψ ∈ M.ground W a D N := by
  have h := (M.ground W a D N).topologicalClosure.starProjection_apply_mem ψ
  have h1 : ∀ x, x ∈ (M.ground W a D N).topologicalClosure → x ∈ M.ground W a D N := fun x hx => by
    rwa [ground_closure] at hx
  exact h1 _ h

theorem P_eq_self {D : R.X →₀ ℕ} {N : ℕ} {ψ : F} (h : ψ ∈ M.ground W a D N) : M.P W a D N ψ = ψ :=
  (M.ground W a D N).topologicalClosure.starProjection_eq_self_iff.2 (by rwa [ground_closure])

theorem P_proj (D : R.X →₀ ℕ) (N : ℕ) : IsStarProjection (M.P W a D N) := isStarProjection_starProjection

/-! ### One moving pin -/

/-- The ground projections for one moving pin in the chart `χ`. -/
def fam (N : ℕ) (χ : OpenPartialHomeomorph R.X ℂ) (Z : R.X →₀ ℕ) (ζ : ℂ) : F →L[ℂ] F :=
  M.P W a (Finsupp.single (χ.symm ζ) 1 + Z) N

/-- The ground projections for two moving pins. -/
def fam₂ (N : ℕ) (χ χ' : OpenPartialHomeomorph R.X ℂ) (Y : R.X →₀ ℕ) (p : ℂ × ℂ) : F →L[ℂ] F :=
  M.P W a (Finsupp.single (χ.symm p.1) 1 + (Finsupp.single (χ'.symm p.2) 1 + Y)) N

theorem fam₂_eq (N : ℕ) (χ χ' : OpenPartialHomeomorph R.X ℂ) (Y : R.X →₀ ℕ) (p : ℂ × ℂ) :
    fam₂ W a N χ χ' Y p = fam W a N χ (Finsupp.single (χ'.symm p.2) 1 + Y) p.1 := rfl

end Fam

/-- Smooth dependence on one and on two pins. -/
theorem fam_smooth (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ) : ∃ L₀ : ℝ,
    ∀ M : MagLine R A, L₀ ≤ M.L → ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (W : FockRep M.Space F) (N : ℕ) (a : closedForms R.X)
      (χ χ' : OpenPartialHomeomorph R.X ℂ), HolChart χ → HolChart χ' →
      (∀ Z : R.X →₀ ℕ, 1 + Z.degree = k → ContDiffOn ℝ ∞ (fam W a N χ Z) χ.target) ∧
      ∀ Y : R.X →₀ ℕ, 2 + Y.degree = k → ContDiffOn ℝ ∞ (fam₂ W a N χ χ' Y) (χ.target ×ˢ χ'.target) := by
  obtain ⟨L₀, h⟩ := plot_smooth F2 R A k
  refine ⟨L₀, fun M hM F _ _ _ W N a χ χ' hχ hχ' => ⟨fun Z hZ => ?_, fun Y hY => ?_⟩⟩
  · have h1 := h M hM F W N a 0 1 (fun i => i.elim0) (fun _ => χ) (fun _ => hχ) Z hZ
    have h2 : fam W a N χ Z = M.plot W N a (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => χ) Z ∘
        fun ζ => (0, fun _ => ζ) := by
      funext ζ
      simp [fam, LineData.plot, divisor]
    rw [h2]
    refine h1.comp (contDiff_const.prodMk (contDiff_pi.2 fun _ => contDiff_id)).contDiffOn fun ζ hζ => ?_
    exact ⟨mem_univ _, fun _ _ => hζ⟩
  · have h1 := h M hM F W N a 0 2 (fun i => i.elim0) ![χ, χ'] (fun i => by fin_cases i <;> assumption) Y hY
    have h2 : fam₂ W a N χ χ' Y = M.plot W N a (fun i : Fin 0 => i.elim0) ![χ, χ'] Y ∘
        fun p : ℂ × ℂ => (0, ![p.1, p.2]) := by
      funext p
      simp [fam₂, LineData.plot, divisor, Fin.sum_univ_two, add_assoc]
    rw [h2]
    refine h1.comp (contDiff_const.prodMk (contDiff_pi.2 fun i => ?_)).contDiffOn fun p hp => ?_
    · fin_cases i
      · exact contDiff_fst
      · exact contDiff_snd
    · refine ⟨mem_univ _, fun i _ => ?_⟩
      fin_cases i
      · exact hp.1
      · exact hp.2

section Hol

variable {R : RefSurface} {A : ℝ} {M : MagLine R A} {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F) (a : closedForms R.X)

/-- The components of a twisted section in any chart. -/
theorem twisted_chart {s : M.E.ι → R.X → ℂ} (hs : M.IsTwisted a s) {χ : OpenPartialHomeomorph R.X ℂ}
    (hχ : HolChart χ) {i : M.E.ι} {x : R.X} (hx : x ∈ χ.source) (hi : x ∈ (M.E.chart i).source) :
    ContDiffAt ℝ ∞ (fun z => s i (χ.symm z)) (χ x) ∧
      dbarC (fun z => s i (χ.symm z)) (χ x) = 2 * Real.pi * I * a.1 χ (χ x) * s i x := by
  set c := M.E.chart i with hc
  have hcc : HolChart c := M.E.chart_hol i
  have han := trans_analyticAt hχ hcc hx hi
  have e : c (χ.symm (χ x)) = c x := by rw [χ.left_inv hx]
  have hf : ContDiffAt ℝ ∞ (fun z => s i (c.symm z)) (c (χ.symm (χ x))) := by
    rw [e]; exact hs.1.contDiffAt i hi
  have hev : (fun z => s i (χ.symm z)) =ᶠ[𝓝 (χ x)] fun z => (fun w => s i (c.symm w)) (c (χ.symm z)) := by
    have h1 : ContinuousAt χ.symm (χ x) := χ.continuousAt_symm (χ.map_source hx)
    have h2 : c.source ∈ 𝓝 (χ.symm (χ x)) := by rw [χ.left_inv hx]; exact c.open_source.mem_nhds hi
    filter_upwards [h1 h2] with z hz
    simp only [c.left_inv hz]
  constructor
  · refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact ContDiffAt.comp (g := fun w => s i (c.symm w)) (f := fun z => c (χ.symm z)) (χ x) hf
      ((han.contDiffAt (n := ∞)).restrict_scalars ℝ)
  · rw [dbarC_congr hev, dbarC_comp_hol (F := fun w => s i (c.symm w)) (φ := fun z => c (χ.symm z))
      (hf.differentiableAt (by simp)) han.differentiableAt, e]
    have h1 := hs.2 i x hi
    rw [HolLine.dbar_of_mem s hi] at h1
    rw [h1, a.2.2.1 χ c hχ hcc x ⟨hx, hi⟩]
    ring

theorem a_vec (B : Bas M a) (c : Fin B.n → ℂ) : W.a (B.vec c) = ∑ l, c l • W.a (B.e l) := by
  rw [Bas.vec, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LinearMap.map_smulₛₗ, conj_conj]

/-- **The ranges are holomorphic** at a position of the pin that is not occupied by another pin. -/
theorem fam_hol_generic {N : ℕ} {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {Z : R.X →₀ ℕ}
    (hs : ContDiffOn ℝ ∞ (fam W a N χ Z) χ.target) {ζ₀ : ℂ} (h0 : ζ₀ ∈ χ.target) (hZ : Z (χ.symm ζ₀) = 0) :
    fam W a N χ Z ζ₀ * dbarOp (fam W a N χ Z) ζ₀ = dbarOp (fam W a N χ Z) ζ₀ := by
  obtain ⟨B⟩ := exists_bas M a
  set x₀ := χ.symm ζ₀ with hx₀
  have hx : x₀ ∈ χ.source := χ.map_target h0
  have hxz : χ x₀ = ζ₀ := χ.right_inv h0
  set i := M.E.idx x₀ with hi
  have hxi : x₀ ∈ (M.E.chart i).source := M.E.idx_mem x₀
  set Φ := fam W a N χ Z with hΦ
  have hd : DifferentiableAt ℝ Φ ζ₀ := (hs.contDiffAt (χ.open_target.mem_nhds h0)).differentiableAt (by simp)
  have hcs : ContinuousAt χ.symm ζ₀ := χ.continuousAt_symm h0
  -- the evaluation at the moving point
  set T : ℂ → F →L[ℂ] F := fun ζ => W.a (B.ev i (χ.symm ζ)) with hT
  have hTe : T = fun ζ => ∑ l, B.S l i (χ.symm ζ) • W.a (B.e l) := by
    funext ζ
    rw [hT]
    exact a_vec W a B _
  have hTl : ∀ l, DifferentiableAt ℝ (fun z => B.S l i (χ.symm z)) ζ₀ ∧
      dbarC (fun z => B.S l i (χ.symm z)) ζ₀ = 2 * Real.pi * I * a.1 χ ζ₀ * B.S l i x₀ := fun l => by
    obtain ⟨h1, h2⟩ := twisted_chart a (B.rep l).1 hχ hx hxi
    rw [hxz] at h1 h2
    exact ⟨h1.differentiableAt (by simp), h2⟩
  have hTd : HasFDerivAt T (∑ l, (fderiv ℝ (fun z => B.S l i (χ.symm z)) ζ₀).smulRight (W.a (B.e l))) ζ₀ := by
    rw [hTe]
    exact HasFDerivAt.fun_sum fun l _ => (hTl l).1.hasFDerivAt.smul_const _
  have hTbar : fderiv ℝ T ζ₀ 1 + I • fderiv ℝ T ζ₀ I = (2 * (2 * Real.pi * I * a.1 χ ζ₀)) • T ζ₀ := by
    rw [hTd.fderiv, hTe]
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 := (hTl l).2
    rw [dbarC] at h1
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    linear_combination 2 * h1
  -- the family stays in the kernel and in the larger ground space
  have hev : ∀ᶠ ζ in 𝓝 ζ₀, χ.symm ζ ∈ (M.E.chart i).source ∧ Z (χ.symm ζ) = 0 := by
    have h1 : (M.E.chart i).source ∈ 𝓝 (χ.symm ζ₀) := (M.E.chart i).open_source.mem_nhds hxi
    have h2 : ((Z.support : Set R.X))ᶜ ∈ 𝓝 (χ.symm ζ₀) := by
      refine Z.support.finite_toSet.isClosed.isOpen_compl.mem_nhds ?_
      simpa using hZ
    filter_upwards [hcs h1, hcs h2] with ζ e1 e2
    exact ⟨e1, by simpa using e2⟩
  have hker : ∀ᶠ ζ in 𝓝 ζ₀, T ζ * Φ ζ = 0 := by
    filter_upwards [hev] with ζ hζ
    ext ψ
    exact ((ground_add_one W B hζ.1 hζ.2 N _).1 (P_mem W a _ N ψ)).2
  set Q := M.P W a Z N with hQ
  have hQΦ : ∀ ζ, Q * Φ ζ = Φ ζ := fun ζ => by
    ext ψ
    refine P_eq_self W a ?_
    exact ground_mono W (le_add_of_nonneg_left zero_le) N (P_mem W a _ N ψ)
  have hQD : ∀ v, Q * fderiv ℝ Φ ζ₀ v = fderiv ℝ Φ ζ₀ v := fun v => by
    have h1 := fderiv_mul_apply (differentiableAt_const Q) hd v
    have h2 : (fun y => Q * Φ y) = Φ := funext hQΦ
    rw [h2] at h1
    simpa using h1.symm
  have hTD : ∀ v, T ζ₀ * fderiv ℝ Φ ζ₀ v = -(fderiv ℝ T ζ₀ v * Φ ζ₀) := fun v => by
    have h1 := fderiv_mul_apply hTd.differentiableAt hd v
    have h2 : (fun y => T y * Φ y) =ᶠ[𝓝 ζ₀] fun _ => 0 := hker
    rw [h2.fderiv_eq] at h1
    have h3 : (0 : F →L[ℂ] F) = T ζ₀ * fderiv ℝ Φ ζ₀ v + fderiv ℝ T ζ₀ v * Φ ζ₀ := by simpa using h1
    exact eq_neg_of_add_eq_zero_left h3.symm
  have hTb : T ζ₀ * dbarOp Φ ζ₀ = 0 := by
    have h1 : T ζ₀ * dbarOp Φ ζ₀ = -((fderiv ℝ T ζ₀ 1 + I • fderiv ℝ T ζ₀ I) * Φ ζ₀) := by
      rw [dbarOp, mul_add, mul_smul_comm, hTD, hTD, add_mul, smul_mul_assoc, smul_neg, neg_add]
    rw [h1, hTbar, smul_mul_assoc, hker.self_of_nhds, smul_zero, neg_zero]
  have hQb : Q * dbarOp Φ ζ₀ = dbarOp Φ ζ₀ := by
    rw [dbarOp, mul_add, mul_smul_comm, hQD, hQD]
  ext ψ
  refine P_eq_self W a ((ground_add_one W B hxi hZ N _).2 ⟨?_, ?_⟩)
  · have h1 : Q (dbarOp Φ ζ₀ ψ) = dbarOp Φ ζ₀ ψ := congrArg (fun X : F →L[ℂ] F => X ψ) hQb
    change dbarOp Φ ζ₀ ψ ∈ _
    rw [← h1]
    exact P_mem W a Z N _
  · exact congrArg (fun X : F →L[ℂ] F => X ψ) hTb

/-- **The ground projections form a holomorphic family** in the position of one pin. -/
theorem fam_hol {N : ℕ} {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {Z : R.X →₀ ℕ}
    (hs : ContDiffOn ℝ ∞ (fam W a N χ Z) χ.target) : HolFam (fam W a N χ Z) χ.target := by
  refine ⟨χ.open_target, hs, fun ζ _ => P_proj W a _ N, fun ζ₀ h0 => ?_⟩
  set Φ := fam W a N χ Z with hΦ
  have hc1 : ContinuousAt Φ ζ₀ := (hs.contDiffAt (χ.open_target.mem_nhds h0)).continuousAt
  have hdc : ∀ v : ℂ, ContinuousAt (fun ζ => fderiv ℝ Φ ζ v) ζ₀ := fun v =>
    (((hs.continuousOn_fderiv_of_isOpen χ.open_target (by simp)).continuousAt
      (χ.open_target.mem_nhds h0))).clm_apply continuousAt_const
  have hc2 : ContinuousAt (dbarOp Φ) ζ₀ := (hdc 1).add ((hdc I).const_smul I)
  have h1 : Filter.Tendsto (fun ζ => Φ ζ * dbarOp Φ ζ) (𝓝[≠] ζ₀) (𝓝 (Φ ζ₀ * dbarOp Φ ζ₀)) :=
    (hc1.mul hc2).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (dbarOp Φ) (𝓝[≠] ζ₀) (𝓝 (dbarOp Φ ζ₀)) := hc2.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
  have hfin : (((Z.support : Set R.X)).image χ \ {ζ₀}).Finite := (Z.support.finite_toSet.image χ).sdiff
  have hopen : ((((Z.support : Set R.X)).image χ \ {ζ₀}))ᶜ ∈ 𝓝 ζ₀ :=
    hfin.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds hopen, nhdsWithin_le_nhds (χ.open_target.mem_nhds h0),
    self_mem_nhdsWithin] with ζ h3 h4 h5
  refine fam_hol_generic W a hχ hs h4 ?_
  by_contra h6
  exact h3 ⟨⟨χ.symm ζ, by simpa using h6, χ.right_inv h4⟩, h5⟩

end Hol

end Mass

namespace Mass

/-! ### Rapidly small quantities -/

/-- A magnetic line with a Fock representation and a flux. -/
structure Sys (R : RefSurface) (A : ℝ) : Type 1 where
  M : MagLine R A
  F : Type
  [i1 : NormedAddCommGroup F]
  [i2 : InnerProductSpace ℂ F]
  [i3 : CompleteSpace F]
  W : FockRep M.Space F
  a : closedForms R.X

attribute [instance] Sys.i1 Sys.i2 Sys.i3

variable {R : RefSurface} {A : ℝ}

/-- The quantity `q` is rapidly small, uniformly on the sets `I`, for the systems at the filling with `k`
pins. -/
def Small (R : RefSurface) (A : ℝ) (k : ℕ) {ι : Type} (I : Sys R A → ℕ → Set ι) (q : Sys R A → ℕ → ι → ℝ) :
    Prop :=
  ∀ m : ℕ, ∃ C L₀ : ℝ, ∀ S : Sys R A, L₀ ≤ S.M.L → ∀ N, S.M.Filled N k → ∀ i ∈ I S N, |q S N i| ≤ C / S.M.L ^ m

namespace Small

variable {k : ℕ} {ι ι' : Type} {I J : Sys R A → ℕ → Set ι} {q q' : Sys R A → ℕ → ι → ℝ}

/-- One can always assume that `L` is large and that the constant is positive. -/
theorem pos (h : Small R A k I q) (B : ℝ) (m : ℕ) : ∃ C L₀ : ℝ, 0 < C ∧ 1 ≤ L₀ ∧ B ≤ L₀ ∧
    ∀ S : Sys R A, L₀ ≤ S.M.L → ∀ N, S.M.Filled N k → ∀ i ∈ I S N, |q S N i| ≤ C / S.M.L ^ m := by
  obtain ⟨C, L₀, h⟩ := h m
  refine ⟨max C 1, max L₀ (max 1 B), by positivity, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), fun S hS N hN i hi => ?_⟩
  refine (h S ((le_max_left _ _).trans hS) N hN i hi).trans ?_
  have := S.M.L_pos
  gcongr
  exact le_max_left _ _

theorem mono (h : Small R A k I q) (hJ : ∀ S N, J S N ⊆ I S N) : Small R A k J q := fun m => by
  obtain ⟨C, L₀, h⟩ := h m
  exact ⟨C, L₀, fun S hS N hN i hi => h S hS N hN i (hJ S N hi)⟩

/-- A bound by another small quantity, at large `L`. -/
theorem of_le {J : Sys R A → ℕ → Set ι'} {q' : Sys R A → ℕ → ι' → ℝ} (h : Small R A k I q)
    (f : Sys R A → ℕ → ι' → ι) (B : ℝ) (hf : ∀ S : Sys R A, B ≤ S.M.L → ∀ N, S.M.Filled N k → ∀ i ∈ J S N,
      f S N i ∈ I S N ∧ |q' S N i| ≤ |q S N (f S N i)|) : Small R A k J q' := fun m => by
  obtain ⟨C, L₀, -, -, hB, h⟩ := h.pos B m
  exact ⟨C, L₀, fun S hS N hN i hi => (hf S (hB.trans hS) N hN i hi).2.trans
    (h S hS N hN _ (hf S (hB.trans hS) N hN i hi).1)⟩

theorem congr (h : Small R A k I q) (hq : ∀ S N, ∀ i ∈ I S N, q' S N i = q S N i) : Small R A k I q' :=
  h.of_le (fun _ _ i => i) 0 fun S _ N _ i hi => ⟨hi, by rw [hq S N i hi]⟩

theorem add (h : Small R A k I q) (h' : Small R A k I q') : Small R A k I fun S N i => q S N i + q' S N i :=
  fun m => by
  obtain ⟨C, L₀, -, -, -, h⟩ := h.pos 0 m
  obtain ⟨C', L₀', -, -, hB, h'⟩ := h'.pos L₀ m
  refine ⟨C + C', L₀', fun S hS N hN i hi => ?_⟩
  rw [add_div]
  exact (abs_add_le _ _).trans (add_le_add (h S (hB.trans hS) N hN i hi) (h' S hS N hN i hi))

/-- A bound that loses a power of `L`. -/
theorem poly {J : Sys R A → ℕ → Set ι'} {q' : Sys R A → ℕ → ι' → ℝ} (h : Small R A k I q)
    (f : Sys R A → ℕ → ι' → ι) (B K : ℝ) (b : ℕ) (hK : 0 ≤ K) (hf : ∀ S : Sys R A, B ≤ S.M.L → ∀ N,
      S.M.Filled N k → ∀ i ∈ J S N, f S N i ∈ I S N ∧ |q' S N i| ≤ K * S.M.L ^ b * |q S N (f S N i)|) :
    Small R A k J q' := fun m => by
  obtain ⟨C, L₀, hC, -, hB, h⟩ := h.pos B (m + b)
  refine ⟨K * C, L₀, fun S hS N hN i hi => ?_⟩
  obtain ⟨h1, h2⟩ := hf S (hB.trans hS) N hN i hi
  have hL := S.M.L_pos
  calc |q' S N i| ≤ K * S.M.L ^ b * |q S N (f S N i)| := h2
    _ ≤ K * S.M.L ^ b * (C / S.M.L ^ (m + b)) := by gcongr; exact h S hS N hN _ h1
    _ = K * C / S.M.L ^ m := by rw [pow_add]; field_simp

theorem const_mul (h : Small R A k I q) (c : ℝ) : Small R A k I fun S N i => c * q S N i :=
  h.poly (fun _ _ i => i) 0 |c| 0 (abs_nonneg c) fun S _ N _ i hi => ⟨hi, by rw [abs_mul, pow_zero, mul_one]⟩

theorem neg (h : Small R A k I q) : Small R A k I fun S N i => -q S N i :=
  (h.const_mul (-1)).congr fun S N i _ => by ring

theorem sub (h : Small R A k I q) (h' : Small R A k I q') : Small R A k I fun S N i => q S N i - q' S N i :=
  (h.add h'.neg).congr fun S N i _ => by ring

theorem comp (h : Small R A k I q) (f : Sys R A → ℕ → ι' → ι) :
    Small R A k (fun S N => {i | f S N i ∈ I S N}) fun S N i => q S N (f S N i) :=
  h.of_le f 0 fun S _ N _ i hi => ⟨hi, le_rfl⟩

theorem empty : Small R A k (fun _ _ => (∅ : Set ι)) q := fun _ => ⟨0, 0, fun _ _ _ _ i hi => absurd hi (by simp)⟩

theorem zero : Small R A k I fun _ _ _ => 0 := fun m => ⟨0, 0, fun S _ N _ i _ => by simp⟩

theorem union (h : Small R A k I q) (h' : Small R A k J q) : Small R A k (fun S N => I S N ∪ J S N) q :=
  fun m => by
  obtain ⟨C, L₀, hC, -, -, h⟩ := h.pos 0 m
  obtain ⟨C', L₀', hC', -, hB, h'⟩ := h'.pos L₀ m
  refine ⟨C + C', L₀', fun S hS N hN i hi => ?_⟩
  have hL := S.M.L_pos
  rcases hi with hi | hi
  · exact (h S (hB.trans hS) N hN i hi).trans (by gcongr; linarith)
  · exact (h' S hS N hN i hi).trans (by gcongr; linarith)

theorem iUnion {κ : Type} [Finite κ] {I : κ → Sys R A → ℕ → Set ι} (h : ∀ c, Small R A k (I c) q) :
    Small R A k (fun S N => ⋃ c, I c S N) q := by
  have := Fintype.ofFinite κ
  intro m
  choose C L₀ hC h1 hB H using fun c => (h c).pos 0 m
  refine ⟨∑ c, C c, ∑ c, L₀ c, fun S hS N hN i hi => ?_⟩
  obtain ⟨c, hc⟩ := mem_iUnion.1 hi
  have hL := S.M.L_pos
  have e1 : L₀ c ≤ ∑ c, L₀ c := Finset.single_le_sum (fun c _ => hB c) (Finset.mem_univ c)
  refine (H c S (e1.trans hS) N hN i hc).trans ?_
  gcongr
  exact Finset.single_le_sum (fun c _ => (hC c).le) (Finset.mem_univ c)

/-- From neighborhoods to compact sets. -/
theorem compact {Y : Type} [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K) {q : Sys R A → ℕ → Y × ι → ℝ}
    (h : ∀ y ∈ K, ∃ O ∈ 𝓝 y, Small R A k (fun S N => {i | i.1 ∈ O ∧ i.2 ∈ I S N}) q) :
    Small R A k (fun S N => {i | i.1 ∈ K ∧ i.2 ∈ I S N}) q := by
  refine hK.induction_on (p := fun K => Small R A k (fun S N => {i | i.1 ∈ K ∧ i.2 ∈ I S N}) q) ?_ ?_ ?_ ?_
  · exact Small.empty.mono fun S N i hi => by simp at hi
  · exact fun s t hst ht => ht.mono fun S N i hi => ⟨hst hi.1, hi.2⟩
  · intro s t hs ht
    refine (hs.union ht).mono fun S N i hi => ?_
    rcases hi.1 with h1 | h1
    · exact Or.inl ⟨h1, hi.2⟩
    · exact Or.inr ⟨h1, hi.2⟩
  · intro y hy
    obtain ⟨O, hO, h1⟩ := h y hy
    exact ⟨O, nhdsWithin_le_nhds hO, h1⟩

/-- **A quantity that varies slowly near every point of a connected open set varies slowly on compact
subsets.** -/
theorem chain {X : Type} [TopologicalSpace X] {U : Set X} (hU : IsPreconnected U) (hUo : IsOpen U)
    {q : Sys R A → ℕ → X → ι → ℝ}
    (h : ∀ p ∈ U, ∃ O ∈ 𝓝 p, Small R A k (fun S N => {i : (X × X) × ι | (i.1.1 ∈ O ∧ i.1.2 ∈ O) ∧ i.2 ∈ I S N})
      fun S N i => q S N i.1.1 i.2 - q S N i.1.2 i.2) {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U) :
    Small R A k (fun S N => {i : (X × X) × ι | (i.1.1 ∈ K ∧ i.1.2 ∈ K) ∧ i.2 ∈ I S N})
      fun S N i => q S N i.1.1 i.2 - q S N i.1.2 i.2 := by
  -- the relation of two points
  let rel : X → X → Prop := fun p p' => ∃ O ∈ 𝓝 p, ∃ O' ∈ 𝓝 p',
    Small R A k (fun S N => {i : (X × X) × ι | (i.1.1 ∈ O ∧ i.1.2 ∈ O') ∧ i.2 ∈ I S N})
      fun S N i => q S N i.1.1 i.2 - q S N i.1.2 i.2
  have hrefl : ∀ p ∈ U, rel p p := fun p hp => by
    obtain ⟨O, hO, h1⟩ := h p hp
    exact ⟨O, hO, O, hO, h1⟩
  have htrans : ∀ p p' p'', rel p p' → rel p' p'' → rel p p'' := by
    rintro p p' p'' ⟨O, hO, O', hO', h1⟩ ⟨O₁, hO₁, O₂, hO₂, h2⟩
    refine ⟨O, hO, O₂, hO₂, ?_⟩
    have hp' : p' ∈ O' ∩ O₁ := ⟨mem_of_mem_nhds hO', mem_of_mem_nhds hO₁⟩
    have a1 := h1.of_le (ι' := (X × X) × ι) (J := fun S N => {i | (i.1.1 ∈ O ∧ i.1.2 ∈ O₂) ∧ i.2 ∈ I S N})
      (q' := fun S N i => q S N i.1.1 i.2 - q S N p' i.2) (fun S N i => ((i.1.1, p'), i.2)) 0
      fun S _ N _ i hi => ⟨⟨⟨hi.1.1, hp'.1⟩, hi.2⟩, le_rfl⟩
    have a2 := h2.of_le (ι' := (X × X) × ι) (J := fun S N => {i | (i.1.1 ∈ O ∧ i.1.2 ∈ O₂) ∧ i.2 ∈ I S N})
      (q' := fun S N i => q S N p' i.2 - q S N i.1.2 i.2) (fun S N i => ((p', i.1.2), i.2)) 0
      fun S _ N _ i hi => ⟨⟨⟨hp'.2, hi.1.2⟩, hi.2⟩, le_rfl⟩
    exact (a1.add a2).congr fun S N i _ => by ring
  have hsymm : ∀ p p', rel p p' → rel p' p := by
    rintro p p' ⟨O, hO, O', hO', h1⟩
    refine ⟨O', hO', O, hO, ?_⟩
    exact h1.of_le (fun S N i => ((i.1.2, i.1.1), i.2)) 0
      fun S _ N _ i hi => ⟨⟨⟨hi.1.2, hi.1.1⟩, hi.2⟩, by rw [abs_sub_comm]⟩
  have hopen : ∀ p, IsOpen {p' | rel p p'} := fun p => by
    rw [isOpen_iff_mem_nhds]
    rintro p' ⟨O, hO, O', hO', h1⟩
    filter_upwards [eventually_mem_nhds_iff.2 hO'] with p'' hp''
    exact ⟨O, hO, O', hp'', h1⟩
  have hall : ∀ p ∈ U, ∀ p' ∈ U, rel p p' := by
    intro p hp
    by_contra hne
    push Not at hne
    obtain ⟨p₁, hp₁, hn⟩ := hne
    -- the points that are related to `p`, and the others
    set V₁ := {p' | rel p p'}
    set V₂ := ⋃ p' ∈ U \ V₁, {p'' | rel p' p''}
    have o1 : IsOpen V₁ := hopen p
    have o2 : IsOpen V₂ := isOpen_biUnion fun p' _ => hopen p'
    have hcov : U ⊆ V₁ ∪ V₂ := fun p' hp' => by
      by_cases h1 : p' ∈ V₁
      · exact Or.inl h1
      · exact Or.inr (mem_biUnion ⟨hp', h1⟩ (hrefl p' hp'))
    obtain ⟨z, hz, hz1, hz2⟩ := hU V₁ V₂ o1 o2 hcov ⟨p, hp, hrefl p hp⟩
      ⟨p₁, hp₁, mem_biUnion ⟨hp₁, hn⟩ (hrefl p₁ hp₁)⟩
    obtain ⟨p', hp', hz3⟩ := mem_iUnion₂.1 hz2
    exact hp'.2 (htrans _ _ _ hz1 (hsymm _ _ hz3))
  have h2 := Small.compact (I := I) (hK.prod hK) (q := fun S N i => q S N i.1.1 i.2 - q S N i.1.2 i.2)
    (k := k) fun y hy => by
      obtain ⟨O, hO, O', hO', h1⟩ := hall y.1 (hKU hy.1) y.2 (hKU hy.2)
      exact ⟨O ×ˢ O', prod_mem_nhds hO hO', h1.mono fun S N i hi => ⟨⟨hi.1.1, hi.1.2⟩, hi.2⟩⟩
  exact h2.mono fun S N i hi => ⟨⟨hi.1.1, hi.1.2⟩, hi.2⟩

end Small

/-! ### The complement of a closed disc is connected -/

theorem compl_disc_preconnected {χ : OpenPartialHomeomorph R.X ℂ} {z₀ : ℂ} {ε ε' : ℝ} (hε : 0 < ε)
    (hεε : ε < ε') (hb : Metric.closedBall z₀ ε' ⊆ χ.target) :
    IsPreconnected (χ.symm '' Metric.closedBall z₀ ε)ᶜ := by
  have hsub : Metric.closedBall z₀ ε ⊆ χ.target := (Metric.closedBall_subset_closedBall hεε.le).trans hb
  have hDc : IsCompact (χ.symm '' Metric.closedBall z₀ ε) :=
    (isCompact_closedBall z₀ ε).image_of_continuousOn (χ.continuousOn_symm.mono hsub)
  set U := (χ.symm '' Metric.closedBall z₀ ε)ᶜ with hU
  have hUo : IsOpen U := hDc.isClosed.isOpen_compl
  -- the annulus
  set An := χ.symm '' (Metric.ball z₀ ε' \ Metric.closedBall z₀ ε) with hAn
  have hinj : ∀ z ∈ χ.target, ∀ w ∈ χ.target, χ.symm z = χ.symm w → z = w := fun z hz w hw h => by
    rw [← χ.right_inv hz, h, χ.right_inv hw]
  have hbt : Metric.ball z₀ ε' ⊆ χ.target := Metric.ball_subset_closedBall.trans hb
  have hAnU : An ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    exact hz.2 (hinj w (hsub hw) z (hbt hz.1) h ▸ hw)
  have hAnc : IsPreconnected An := by
    refine IsPreconnected.image ?_ _ (χ.continuousOn_symm.mono (sdiff_subset.trans hbt))
    have h1 : Metric.ball z₀ ε' \ Metric.closedBall z₀ ε =
        (fun p : ℝ × ℂ => z₀ + p.1 • p.2) '' (Ioo ε ε' ×ˢ Metric.sphere (0 : ℂ) 1) := by
      ext z
      constructor
      · rintro ⟨h1, h2⟩
        rw [Metric.mem_ball, dist_eq_norm] at h1
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h2
        have h3 : ‖z - z₀‖ ≠ 0 := (hε.trans h2).ne'
        refine ⟨(‖z - z₀‖, (‖z - z₀‖)⁻¹ • (z - z₀)), ⟨⟨h2, h1⟩, ?_⟩, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h3]
        · simp only [smul_smul, mul_inv_cancel₀ h3, one_smul]
          ring
      · rintro ⟨⟨t, w⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
        rw [mem_sphere_zero_iff_norm] at h3
        have h4 : ‖z₀ + t • w - z₀‖ = t := by
          rw [add_sub_cancel_left, norm_smul, h3, mul_one, Real.norm_of_nonneg (hε.trans h1).le]
        exact ⟨by rw [Metric.mem_ball, dist_eq_norm, h4]; exact h2,
          by rw [Metric.mem_closedBall, dist_eq_norm, h4, not_le]; exact h1⟩
    rw [h1]
    refine IsPreconnected.image ?_ _ (by fun_prop)
    refine isPreconnected_Ioo.prod ?_
    exact (isConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0 zero_le_one).isPreconnected
  have hAnne : An.Nonempty := by
    refine ⟨_, z₀ + ((ε + ε') / 2 : ℝ), ⟨?_, ?_⟩, rfl⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), not_le]
      linarith
  have hBo : IsOpen (χ.symm '' Metric.ball z₀ ε') := χ.symm.isOpen_image_of_subset_source Metric.isOpen_ball hbt
  -- a separation of the complement extends to the whole surface
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hUuv huv
  have key : ∀ u v : Set R.X, IsOpen u → IsOpen v → U ⊆ u ∪ v → U ∩ (u ∩ v) = ∅ → An ⊆ u → U ⊆ u := by
    intro u v hu hv hUuv huv hA
    set u' := (u ∩ U) ∪ χ.symm '' Metric.ball z₀ ε' with hu'
    set v' := v ∩ U with hv'
    have o1 : IsOpen u' := (hu.inter hUo).union hBo
    have o2 : IsOpen v' := hv.inter hUo
    have hcov : (univ : Set R.X) ⊆ u' ∪ v' := by
      intro x _
      by_cases hx : x ∈ U
      · rcases hUuv hx with h | h
        · exact Or.inl (Or.inl ⟨h, hx⟩)
        · exact Or.inr ⟨h, hx⟩
      · obtain ⟨z, hz, rfl⟩ := not_not.1 hx
        exact Or.inl (Or.inr ⟨z, Metric.closedBall_subset_ball hεε hz, rfl⟩)
    have hdis : (univ : Set R.X) ∩ (u' ∩ v') = ∅ := by
      rw [univ_inter]
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro (⟨h1, h2⟩ | ⟨z, hz, rfl⟩) ⟨h3, h4⟩
      · have : x ∈ U ∩ (u ∩ v) := ⟨h2, h1, h3⟩
        rw [huv] at this
        exact this
      · have h5 : z ∉ Metric.closedBall z₀ ε := fun h => h4 ⟨z, h, rfl⟩
        have : χ.symm z ∈ U ∩ (u ∩ v) := ⟨h4, hA ⟨z, ⟨hz, h5⟩, rfl⟩, h3⟩
        rw [huv] at this
        exact this
    rcases (isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_univ (α := R.X))) u' v' o1 o2 hcov hdis with h | h
    · intro x hx
      rcases h (mem_univ x) with h1 | ⟨z, hz, rfl⟩
      · exact h1.1
      · exact hA ⟨z, ⟨hz, fun h => hx ⟨z, h, rfl⟩⟩, rfl⟩
    · exfalso
      obtain ⟨x, z, hz, rfl⟩ := hAnne
      have h1 := h (mem_univ (χ.symm z₀))
      exact h1.2 ⟨z₀, Metric.mem_closedBall_self hε.le, rfl⟩
  rcases (isPreconnected_iff_subset_of_disjoint.1 hAnc) u v hu hv (hAnU.trans hUuv)
    (subset_empty_iff.1 (huv ▸ inter_subset_inter_left _ hAnU)) with h | h
  · exact Or.inl (key u v hu hv hUuv huv h)
  · exact Or.inr (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h)

end Mass

namespace Mass

variable {R : RefSurface} {A : ℝ}

/-- The curvature for one moving pin. -/
def pc (S : Sys R A) (N : ℕ) (χ : OpenPartialHomeomorph R.X ℂ) (Z : R.X →₀ ℕ) (ζ : ℂ) : ℝ :=
  S.M.pinCurv S.W N S.a (3 ^ R.g) χ Z ζ

section link

variable {M : MagLine R A} {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F) (a : closedForms R.X)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
  {j : E →ₗᵢ[ℂ] F}

omit [FiniteDimensional ℂ E] in
theorem closure_le {N : ℕ} (hj : full W a N ≤ LinearMap.range j.toLinearMap) (D : R.X →₀ ℕ) :
    (M.ground W a D N).topologicalClosure ≤ LinearMap.range j.toLinearMap := by
  rw [ground_closure]
  exact (ground_le_full W a D N).trans hj

omit [FiniteDimensional ℂ E] in
theorem fam_red_proj {N : ℕ} (hj : full W a N ≤ LinearMap.range j.toLinearMap) (D : R.X →₀ ℕ) :
    IsStarProjection (cV j (M.P W a D N)) := cV_proj (closure_le W a hj D)

omit [FiniteDimensional ℂ E] in
theorem fam_red_rk {N : ℕ} (hj : full W a N ≤ LinearMap.range j.toLinearMap) (D : R.X →₀ ℕ) :
    rk (cV j (M.P W a D N)) = Module.finrank ℂ (M.ground W a D N) := by
  have h1 := cV_rk (closure_le W a hj D)
  have h2 : Module.finrank ℂ (M.ground W a D N).topologicalClosure = Module.finrank ℂ (M.ground W a D N) := by
    rw [ground_closure]
  rw [← h2, ← h1]
  rfl

/-- The curvature of the moving pin is the trace of the curvature of the compressed family. -/
theorem pinCurv_eq {N : ℕ} (hj : full W a N ≤ LinearMap.range j.toLinearMap) (r : ℕ)
    {χ : OpenPartialHomeomorph R.X ℂ} {Z : R.X →₀ ℕ} {ζ : ℂ} (hd : DifferentiableAt ℝ (fam W a N χ Z) ζ) :
    M.pinCurv W N a r χ Z ζ = cur (red j (fam W a N χ Z)) ζ 1 I / r := by
  have h := trOn_chern (j := j) (Φ := fam W a N χ Z) (t := ζ)
    (G := fun ζ => (M.ground W a (Finsupp.single (χ.symm ζ) 1 + Z) N).topologicalClosure) hd
    (Filter.Eventually.of_forall fun s => ⟨rfl, closure_le W a hj _⟩) 1 I
  rw [cur, ← h]
  rfl

omit [FiniteDimensional ℂ E] in
theorem fam_red_hol {N : ℕ} (hj : full W a N ≤ LinearMap.range j.toLinearMap)
    {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {Z : R.X →₀ ℕ}
    (hs : ContDiffOn ℝ ∞ (fam W a N χ Z) χ.target) : HolFam (red j (fam W a N χ Z)) χ.target :=
  (fam_hol W a hχ hs).red (G := fun ζ => (M.ground W a (Finsupp.single (χ.symm ζ) 1 + Z) N).topologicalClosure)
    (fun _ _ => rfl) fun _ _ => closure_le W a hj _

end link

/-! ### The derivative in the position of a pin -/

theorem exists_deriv_bound (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (n : ℕ)
    {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {K : Set ℂ} (hK : IsCompact K) (hKχ : K ⊆ χ.target) :
    ∃ B L₀ : ℝ, 0 < B ∧ 1 ≤ L₀ ∧ ∀ S : Sys R A, L₀ ≤ S.M.L → ∀ (N : ℕ) (Z : R.X →₀ ℕ), Z.degree = n →
      ∀ ζ ∈ K, ∀ v : ℂ, ‖fderiv ℝ (fam S.W S.a N χ Z) ζ v‖ ≤ B * S.M.L * ‖v‖ := by
  obtain ⟨κ, -, hnet⟩ := exists_surfNet A
  obtain ⟨L₀, C, hL₀, H⟩ := exists_pinGen F2 R A κ n χ hχ K hK hKχ
  refine ⟨4 * |C 2| + 1, L₀, by positivity, hL₀, fun S hS N Z hZ ζ hζ v => ?_⟩
  obtain ⟨Λ⟩ := hnet R S.M (hL₀.trans hS) S.F S.W
  obtain ⟨T, hT⟩ := H S.M hS S.F S.W Λ S.a Z hZ ζ hζ
  have hL := S.M.L_pos
  have hP : ‖fam S.W S.a N χ Z ζ‖ ≤ 1 := (P_proj S.W S.a _ N).norm_le
  have key : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → ‖fderiv ℝ (fam S.W S.a N χ Z) ζ ξ‖ ≤ (4 * |C 2| + 1) * S.M.L := fun ξ hξ => by
    obtain ⟨-, h2, h3⟩ := hT ξ hξ
    have h4 := (h3 N).2
    have h5 : ‖T ξ‖ ≤ 2 * |C 2| * S.M.L := (h2.norm_le hL.le).trans (by
      have := le_abs_self (C 2)
      gcongr)
    change fderiv ℝ (fam S.W S.a N χ Z) ζ ξ = I • (T ξ * fam S.W S.a N χ Z ζ - fam S.W S.a N χ Z ζ * T ξ) at h4
    rw [h4, norm_smul, norm_I, one_mul]
    have h6 : ‖T ξ * fam S.W S.a N χ Z ζ‖ ≤ 2 * |C 2| * S.M.L * 1 :=
      (norm_mul_le _ _).trans (mul_le_mul h5 hP (norm_nonneg _) (by positivity))
    have h7 : ‖fam S.W S.a N χ Z ζ * T ξ‖ ≤ 1 * (2 * |C 2| * S.M.L) :=
      (norm_mul_le _ _).trans (mul_le_mul hP h5 (norm_nonneg _) (by norm_num))
    refine (norm_sub_le _ _).trans ((add_le_add h6 h7).trans ?_)
    nlinarith
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h1 : v = ‖v‖ • ((‖v‖)⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hv'.ne', one_smul]
    have h2 : ‖(‖v‖)⁻¹ • v‖ ≤ 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne']
    conv_lhs => rw [h1, map_smul, norm_smul, norm_norm]
    calc ‖v‖ * ‖fderiv ℝ (fam S.W S.a N χ Z) ζ ((‖v‖)⁻¹ • v)‖ ≤ ‖v‖ * ((4 * |C 2| + 1) * S.M.L) := by
          gcongr; exact key _ h2
      _ = _ := by ring

/-- **The curvature varies slowly**, with a constant that is polynomial in `L`. -/
theorem exists_pc_lipschitz (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (n : ℕ)
    {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {K : Set ℂ} (hK : IsCompact K) (hKχ : K ⊆ χ.target) :
    ∃ B L₀ : ℝ, 0 < B ∧ 1 ≤ L₀ ∧ ∀ S : Sys R A, L₀ ≤ S.M.L → ∀ N, S.M.Filled N (n + 1) →
      ∀ Z : R.X →₀ ℕ, Z.degree = n → ∀ ζ₀ ∈ K, ∀ ζ : ℂ, ‖ζ - ζ₀‖ < 1 / (16 * (B * S.M.L)) →
        |pc S N χ Z ζ - pc S N χ Z ζ₀| ≤ 1000 * (B * S.M.L) ^ 3 * ‖ζ - ζ₀‖ := by
  obtain ⟨δ, hδ, hδχ⟩ := hK.exists_cthickening_subset_open χ.open_target hKχ
  obtain ⟨B, L₁, hB, hL₁, H⟩ := exists_deriv_bound F2 R A n hχ (hK.cthickening (r := δ)) hδχ
  obtain ⟨L₂, hsm⟩ := fam_smooth F2 R A (1 + n)
  obtain ⟨L₃, hr⟩ := rankStatement KZ R A (n + 1)
  refine ⟨B, max (max L₁ L₂) (max L₃ (1 / (4 * B * δ))), hB,
    hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun S hS N hN Z hZ ζ₀ hζ₀ ζ hζ => ?_⟩
  have hS1 : L₁ ≤ S.M.L := ((le_max_left _ _).trans (le_max_left _ _)).trans hS
  have hS2 : L₂ ≤ S.M.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hS
  have hS3 : L₃ ≤ S.M.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hS
  have hS4 : 1 / (4 * B * δ) ≤ S.M.L := ((le_max_right _ _).trans (le_max_right _ _)).trans hS
  have hL := S.M.L_pos
  have hBL : 0 < B * S.M.L := by positivity
  set Φ := fam S.W S.a N χ Z with hΦ
  have hs : ContDiffOn ℝ ∞ Φ χ.target := (hsm S.M hS2 S.F S.W N S.a χ χ hχ hχ).1 Z (by omega)
  have := full_finite S.W S.a N
  let j : full S.W S.a N →ₗᵢ[ℂ] S.F := (full S.W S.a N).subtypeₗᵢ
  have hj : full S.W S.a N ≤ LinearMap.range j.toLinearMap := fun x hx => ⟨⟨x, hx⟩, rfl⟩
  have hfin : CompleteSpace (full S.W S.a N) := FiniteDimensional.complete ℂ _
  have hball : Metric.ball ζ₀ (1 / (4 * (B * S.M.L))) ⊆ Metric.cthickening δ K := by
    intro z hz
    refine Metric.mem_cthickening_of_dist_le z ζ₀ δ K hζ₀ ((Metric.mem_ball.1 hz).le.trans ?_)
    rw [div_le_iff₀ (by positivity)] at hS4 ⊢
    nlinarith
  have hh := fam_red_hol S.W S.a hj hχ hs
  have key := cur_lipschitz hh (r := 3 ^ R.g) hBL (hball.trans hδχ) (fun z hz v => by
      rw [red_fderiv ((hs.contDiffAt (χ.open_target.mem_nhds (hδχ (hball hz)))).differentiableAt (by simp))]
      exact (norm_cV_le j _).trans (H S hS1 N Z hZ z (hball hz) v)) (fun z hz => by
      change rk (cV j (S.M.P S.W S.a _ N)) = _
      rw [fam_red_rk S.W S.a hj]
      exact hr S.M hS3 N hN S.F S.W S.a _ (by
        rw [map_add, Finsupp.degree_single, hZ, add_comm])) (ζ := ζ)
    (by rw [Metric.mem_ball, dist_eq_norm]; exact hζ)
  have hd : ∀ z ∈ Metric.ball ζ₀ (1 / (4 * (B * S.M.L))), DifferentiableAt ℝ Φ z := fun z hz =>
    (hs.contDiffAt (χ.open_target.mem_nhds (hδχ (hball hz)))).differentiableAt (by simp)
  have hz0 : ζ₀ ∈ Metric.ball ζ₀ (1 / (4 * (B * S.M.L))) := Metric.mem_ball_self (by positivity)
  have hz1 : ζ ∈ Metric.ball ζ₀ (1 / (4 * (B * S.M.L))) := by
    rw [Metric.mem_ball, dist_eq_norm]
    refine hζ.trans_le (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [pc, pc, pinCurv_eq S.W S.a hj _ (hd _ hz1), pinCurv_eq S.W S.a hj _ (hd _ hz0), ← sub_div, abs_div]
  have h3 : (0 : ℝ) < ((3 ^ R.g : ℕ) : ℝ) := by positivity
  rw [abs_of_pos h3, div_le_iff₀ h3]
  refine key.trans (le_of_eq ?_)
  ring

/-! ### The mixed curvature of two pins -/

/-- Finitely many compact pieces in charts cover the surface. -/
theorem exists_pieces (R : RefSurface) : ∃ (κ : Type) (_ : Finite κ) (ch : κ → OpenPartialHomeomorph R.X ℂ)
    (P : κ → Set ℂ), (∀ c, HolChart (ch c)) ∧ (∀ c, IsCompact (P c)) ∧ (∀ c, P c ⊆ (ch c).target) ∧
      ∀ x : R.X, ∃ c, ∃ z ∈ P c, (ch c).symm z = x := by
  have h : ∀ x : R.X, ∃ ε > 0, Metric.closedBall (chartAt ℂ x x) ε ⊆ (chartAt ℂ x).target := fun x =>
    Metric.nhds_basis_closedBall.mem_iff.1 ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))
  choose ε hε hb using h
  let U : R.X → Set R.X := fun x => (chartAt ℂ x).source ∩ (chartAt ℂ x) ⁻¹' Metric.ball (chartAt ℂ x x) (ε x)
  have hU : ∀ x, U x ∈ 𝓝 x := fun x =>
    ((chartAt ℂ x).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨mem_chart_source ℂ x, Metric.mem_ball_self (hε x)⟩
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  refine ⟨t, inferInstance, fun c => chartAt ℂ (c : R.X), fun c => Metric.closedBall (chartAt ℂ (c : R.X) c) (ε c),
    fun c => holChart_chartAt _, fun c => isCompact_closedBall _ _, fun c => hb c, fun x => ?_⟩
  have h1 : x ∈ ⋃ y ∈ t, U y := ht ▸ mem_univ x
  obtain ⟨c, hc, h2⟩ := mem_iUnion₂.1 h1
  exact ⟨⟨c, hc⟩, chartAt ℂ c x, Metric.ball_subset_closedBall h2.2, (chartAt ℂ c).left_inv h2.1⟩

/-- Every divisor is the divisor of a tuple of points. -/
theorem exists_points {X : Type} : ∀ (n : ℕ) (Y : X →₀ ℕ), Y.degree = n → ∃ y : Fin n → X, divisor y = Y := by
  classical
  intro n
  induction n with
  | zero =>
    intro Y hY
    refine ⟨fun i => i.elim0, ?_⟩
    rw [Finsupp.degree_eq_zero_iff] at hY
    simp [divisor, hY]
  | succ n ih =>
    intro Y hY
    have hne : Y ≠ 0 := by
      rintro rfl
      simp at hY
    obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 hne
    have hp' : 1 ≤ Y p := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hp)
    have h1 : Finsupp.single p 1 + (Y - Finsupp.single p 1) = Y :=
      add_tsub_cancel_of_le (Finsupp.single_le_iff.2 hp')
    have h2 : (Y - Finsupp.single p 1).degree = n := by
      have := congrArg Finsupp.degree h1
      rw [map_add, Finsupp.degree_single, hY] at this
      omega
    obtain ⟨y, hy⟩ := ih _ h2
    refine ⟨Fin.cons p y, ?_⟩
    rw [divisor, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← h1, ← hy, divisor]

/-- **The mixed curvature of two pins far from each other is rapidly small**, wherever the other pins are. -/
theorem mixed_small (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (n : ℕ)
    (h : Protected R A (n + 2)) {χ χ' : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) (hχ' : HolChart χ')
    {K K' : Set ℂ} (hK : IsCompact K) (hK' : IsCompact K') (hKχ : K ⊆ χ.target) (hKχ' : K' ⊆ χ'.target)
    (hd : Disjoint (χ.symm '' K) (χ'.symm '' K')) :
    Small R A (n + 2) (fun _ _ => {i : (ℂ × ℂ) × (ℂ × ℂ) × (R.X →₀ ℕ) | i.1 ∈ K ×ˢ K' ∧ ‖i.2.1.1‖ ≤ 1 ∧
      ‖i.2.1.2‖ ≤ 1 ∧ i.2.2.degree = n}) fun S N i =>
        ‖curvature (fam₂ S.W S.a N χ χ' i.2.2) i.1 (i.2.1.1, 0) (0, i.2.1.2)‖ := by
  obtain ⟨κ, _, ch, P, hch, hPc, hPt, hP⟩ := exists_pieces R
  -- one choice of the pieces for the other pins
  have key : ∀ c : Fin n → κ, Small R A (n + 2) (fun _ _ => {i : (ℂ × ℂ) × (ℂ × ℂ) × (R.X →₀ ℕ) |
      i.1 ∈ K ×ˢ K' ∧ ‖i.2.1.1‖ ≤ 1 ∧ ‖i.2.1.2‖ ≤ 1 ∧ ∃ η : Fin n → ℂ, (∀ l, η l ∈ P (c l)) ∧
        divisor (fun l => (ch (c l)).symm (η l)) = i.2.2}) fun S N i =>
        ‖curvature (fam₂ S.W S.a N χ χ' i.2.2) i.1 (i.2.1.1, 0) (0, i.2.1.2)‖ := by
    intro c m
    let X' : Fin (n + 2) → OpenPartialHomeomorph R.X ℂ := Fin.cons χ (Fin.cons χ' fun l => ch (c l))
    let Q : Fin (n + 2) → Set ℂ := Fin.cons K (Fin.cons K' fun l => P (c l))
    have hX : ∀ l, HolChart (X' l) := by
      refine Fin.cases hχ (Fin.cases hχ' fun l => ?_)
      exact hch (c l)
    have hQ : ∀ l, IsCompact (Q l) := by
      refine Fin.cases hK (Fin.cases hK' fun l => ?_)
      exact hPc (c l)
    have hQX : ∀ l, Q l ⊆ (X' l).target := by
      refine Fin.cases hKχ (Fin.cases hKχ' fun l => ?_)
      exact hPt (c l)
    obtain ⟨C, L₀, H⟩ := response_pins F2 KZ R A (n + 2) 0 h (fun i => i.elim0) X' hX Q hQ hQX m
    obtain ⟨L₁, hs⟩ := plot_smooth F2 R A (n + 2)
    refine ⟨C, max L₀ L₁, fun S hS N hN i hi => ?_⟩
    obtain ⟨⟨hi1, hi2⟩, hu, hv, η, hη, hY⟩ := hi
    let ζ : Fin (n + 2) → ℂ := Fin.cons i.1.1 (Fin.cons i.1.2 η)
    have hζ : ∀ l, ζ l ∈ Q l := by
      refine Fin.cases hi1 (Fin.cases hi2 fun l => ?_)
      exact hη l
    have h1 := (H S.M ((le_max_left _ _).trans hS) N hN S.F S.W S.a ζ hζ).2 0 1 hd i.2.1.1 i.2.1.2 hu hv
    set Φ := S.M.plot S.W N S.a (fun i : Fin 0 => i.elim0) X' 0 with hΦ
    have hsm := hs S.M ((le_max_right _ _).trans hS) S.F S.W N S.a 0 (n + 2) (fun i => i.elim0) X' hX 0 (by simp)
    -- the two pins as coordinates of the plot
    let f' : ℂ × ℂ →L[ℝ] (Fin 0 → ℝ) × (Fin (n + 2) → ℂ) :=
      (ContinuousLinearMap.inr ℝ (Fin 0 → ℝ) (Fin (n + 2) → ℂ)).comp
        ((ContinuousLinearMap.single ℝ (fun _ : Fin (n + 2) => ℂ) 0).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
          (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 2) => ℂ) 1).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
    let ζ₀ : Fin (n + 2) → ℂ := Fin.cons 0 (Fin.cons 0 η)
    let f : ℂ × ℂ → (Fin 0 → ℝ) × (Fin (n + 2) → ℂ) := fun p => (0, ζ₀) + f' p
    have hf2 : ∀ p : ℂ × ℂ, (f p).2 = Fin.cons p.1 (Fin.cons p.2 η) := by
      intro p
      funext l
      refine Fin.cases ?_ (Fin.cases ?_ fun l => ?_) l
      · simp [f, f', ζ₀]
      · simp [f, f', ζ₀]
      · have e1 : (Fin.succ (Fin.succ l)) ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
        have e2 : (Fin.succ (Fin.succ l)) ≠ (1 : Fin (n + 2)) := by
          rw [← Fin.succ_zero_eq_one]
          exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
        simp [f, f', ζ₀, Pi.single_eq_of_ne e1, Pi.single_eq_of_ne e2]
    have hfζ : f i.1 = (0, ζ) := Prod.ext (Subsingleton.elim _ _) (hf2 i.1)
    have hΦf : fam₂ S.W S.a N χ χ' i.2.2 = fun p => Φ (f p) := by
      funext p
      rw [hΦ, LineData.plot, hf2 p, fam₂]
      congr 1
      · simp
      · rw [add_zero, divisor, Fin.sum_univ_succ, Fin.sum_univ_succ, ← hY]
        rfl
    have hdΦ : DifferentiableAt ℝ Φ (f i.1) := by
      rw [hfζ]
      refine (hsm.contDiffAt ?_).differentiableAt (by simp)
      refine (isOpen_univ.prod (isOpen_set_pi finite_univ fun l _ => (X' l).open_target)).mem_nhds ?_
      exact ⟨mem_univ _, fun l _ => hQX l (hζ l)⟩
    have hf : HasFDerivAt f f' i.1 := f'.hasFDerivAt.const_add _
    have h2 := curvature_change hdΦ hf (i.2.1.1, 0) (0, i.2.1.2)
    have e1 : f' (i.2.1.1, 0) = (0, Pi.single 0 i.2.1.1) := by simp [f']
    have e2 : f' (0, i.2.1.2) = (0, Pi.single 1 i.2.1.2) := by simp [f']
    rw [abs_of_nonneg (norm_nonneg _), hΦf, h2, e1, e2, hfζ]
    exact h1
  refine (Small.iUnion key).mono fun S N i hi => ?_
  obtain ⟨h1, hu, hv, hdeg⟩ := hi
  obtain ⟨y, hy⟩ := exists_points n i.2.2 hdeg
  choose c η hη hyη using fun l => hP (y l)
  refine mem_iUnion.2 ⟨c, h1, hu, hv, η, hη, ?_⟩
  rw [← hy]
  congr 1
  funext l
  exact hyη l

end Mass

namespace Mass

variable {R : RefSurface} {A : ℝ}

section aux

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

theorem curvature_smul (Φ : T → F →L[ℂ] F) (p u v : T) (s t : ℝ) :
    curvature Φ p (s • u) (t • v) = (s * t) • curvature Φ p u v := by
  simp only [curvature, map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul, mul_comm t s]

theorem abs_cur_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] {Φ : T → E →L[ℂ] E} {p : T} (hP : IsStarProjection (Φ p)) {r : ℕ}
    (hr : rk (Φ p) = r) (u v : T) : |cur Φ p u v| ≤ r * ‖curvature Φ p u v‖ := by
  have h1 : Φ p * curvature Φ p u v = curvature Φ p u v := by
    rw [curvature, ← mul_assoc, ← mul_assoc, hP.isIdempotentElem.eq]
  have h2 := norm_tr_proj_mul_le hP (curvature Φ p u v)
  rw [h1] at h2
  have e2 : (Module.finrank ℂ (LinearMap.range (Φ p : E →ₗ[ℂ] E)) : ℝ) = r := by exact_mod_cast hr
  rw [e2] at h2
  rw [cur, chern, map_smul, smul_eq_mul]
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul]
  have hc : ‖(I / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
    have h1 : ‖(I / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_I, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      norm_num
    rw [h1, div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  calc ‖(I / (2 * Real.pi) : ℂ)‖ * ‖tr E (curvature Φ p u v)‖ ≤ 1 * ‖tr E (curvature Φ p u v)‖ := by gcongr
    _ ≤ _ := by rw [one_mul]; exact h2

end aux

/-- The family of two pins, where the second one moves along a segment. -/
def seg (S : Sys R A) (N : ℕ) (χ χ' : OpenPartialHomeomorph R.X ℂ) (Y : R.X →₀ ℕ) (p₀ p₁ : ℂ) (z : ℂ × ℝ) :
    S.F →L[ℂ] S.F := fam₂ S.W S.a N χ χ' Y (z.1, p₀ + z.2 • (p₁ - p₀))

theorem seg_deriv (p₀ p₁ : ℂ) (z : ℂ × ℝ) : HasFDerivAt (fun z : ℂ × ℝ => (z.1, p₀ + z.2 • (p₁ - p₀)))
    ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod ((ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight (p₁ - p₀))) z :=
  hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.smul_const (p₁ - p₀)).const_add p₀)

section seg

variable {S : Sys R A} {N : ℕ} {χ χ' : OpenPartialHomeomorph R.X ℂ} {Y : R.X →₀ ℕ} {p₀ p₁ : ℂ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {j : E →ₗᵢ[ℂ] S.F}

theorem red_diffAt {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {j : E →ₗᵢ[ℂ] F} {Φ : T → F →L[ℂ] F} {t : T}
    (h : DifferentiableAt ℝ Φ t) : DifferentiableAt ℝ (red j Φ) t :=
  DifferentiableAt.comp (g := cV j) t ((cV j).hasFDerivAt.restrictScalars ℝ).differentiableAt h

theorem slice_eq (t : ℝ) : (fun x : ℂ => red j (seg S N χ χ' Y p₀ p₁) (x, t)) =
    red j (fam S.W S.a N χ (Finsupp.single (χ'.symm (p₀ + t • (p₁ - p₀))) 1 + Y)) := rfl

theorem seg_diffAt {x : ℂ} {t : ℝ} (h : DifferentiableAt ℝ (fam₂ S.W S.a N χ χ' Y) (x, p₀ + t • (p₁ - p₀))) :
    DifferentiableAt ℝ (seg S N χ χ' Y p₀ p₁) (x, t) :=
  DifferentiableAt.comp (g := fam₂ S.W S.a N χ χ' Y) (x, t) h (seg_deriv p₀ p₁ (x, t)).differentiableAt

theorem seg_cur [FiniteDimensional ℂ E] (hj : full S.W S.a N ≤ LinearMap.range j.toLinearMap) {x : ℂ} {t : ℝ}
    (h : DifferentiableAt ℝ (fam₂ S.W S.a N χ χ' Y) (x, p₀ + t • (p₁ - p₀))) :
    cur (red j (seg S N χ χ' Y p₀ p₁)) (x, t) (1, 0) (I, 0) =
      3 ^ R.g * pc S N χ (Finsupp.single (χ'.symm (p₀ + t • (p₁ - p₀))) 1 + Y) x := by
  have h1 : HasFDerivAt (fun x : ℂ => (x, t)) (ContinuousLinearMap.inl ℝ ℂ ℝ) x := hasFDerivAt_prodMk_left x t
  have h2 := chern_change (Φ := red j (seg S N χ χ' Y p₀ p₁)) (f := fun x : ℂ => (x, t)) (p := x)
    (red_diffAt (seg_diffAt h)) h1 1 I
  have h3 : DifferentiableAt ℝ (fam S.W S.a N χ (Finsupp.single (χ'.symm (p₀ + t • (p₁ - p₀))) 1 + Y)) x := by
    have h4 : HasFDerivAt (fun x : ℂ => (x, p₀ + t • (p₁ - p₀))) (ContinuousLinearMap.inl ℝ ℂ ℂ) x :=
      hasFDerivAt_prodMk_left x _
    have h5 : DifferentiableAt ℝ (fun x : ℂ => fam₂ S.W S.a N χ χ' Y (x, p₀ + t • (p₁ - p₀))) x :=
      DifferentiableAt.comp (g := fam₂ S.W S.a N χ χ' Y) x h h4.differentiableAt
    simp only [fam₂_eq] at h5
    exact h5
  have h5 := pinCurv_eq S.W S.a hj (3 ^ R.g) h3
  rw [slice_eq] at h2
  have e1 : (ContinuousLinearMap.inl ℝ ℂ ℝ) (1 : ℂ) = (1, 0) := rfl
  have e2 : (ContinuousLinearMap.inl ℝ ℂ ℝ) I = (I, 0) := rfl
  rw [e1, e2] at h2
  have h6 : cur (red j (fam S.W S.a N χ (Finsupp.single (χ'.symm (p₀ + t • (p₁ - p₀))) 1 + Y))) x 1 I =
      cur (red j (seg S N χ χ' Y p₀ p₁)) (x, t) (1, 0) (I, 0) := congrArg (fun X => (tr E X).re) h2
  rw [← h6, pc, h5]
  have h7 : ((3 ^ R.g : ℕ) : ℝ) = 3 ^ R.g := by push_cast; rfl
  rw [h7, mul_div_cancel₀ _ (by positivity)]

theorem seg_curv (hj : full S.W S.a N ≤ LinearMap.range j.toLinearMap) {x : ℂ} {t : ℝ}
    (h : DifferentiableAt ℝ (fam₂ S.W S.a N χ χ' Y) (x, p₀ + t • (p₁ - p₀))) (ξ : ℂ) :
    ‖curvature (red j (seg S N χ χ' Y p₀ p₁)) (x, t) (ξ, 0) (0, 1)‖ ≤
      ‖curvature (fam₂ S.W S.a N χ χ' Y) (x, p₀ + t • (p₁ - p₀)) (ξ, 0) (0, p₁ - p₀)‖ := by
  have habs : ∀ z, pj j * seg S N χ χ' Y p₀ p₁ z = seg S N χ χ' Y p₀ p₁ z ∧
      seg S N χ χ' Y p₀ p₁ z * pj j = seg S N χ χ' Y p₀ p₁ z := fun z => star_le (closure_le S.W S.a hj _)
  have h1 := red_chern (j := j) (seg_diffAt h) (Filter.Eventually.of_forall habs) (ξ, 0) (0, 1)
  have h2 : curvature (red j (seg S N χ χ' Y p₀ p₁)) (x, t) (ξ, 0) (0, 1) =
      cV j (curvature (seg S N χ χ' Y p₀ p₁) (x, t) (ξ, 0) (0, 1)) := by
    have hc : (I / (2 * Real.pi) : ℂ) ≠ 0 :=
      div_ne_zero I_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
    rw [chern, chern, map_smul] at h1
    exact smul_right_injective _ hc h1
  have h3 := curvature_change (Φ := fam₂ S.W S.a N χ χ' Y)
    (f := fun z : ℂ × ℝ => (z.1, p₀ + z.2 • (p₁ - p₀))) h (seg_deriv p₀ p₁ (x, t)) (ξ, 0) (0, 1)
  have e1 : ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod ((ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight (p₁ - p₀)))
      ((ξ, 0) : ℂ × ℝ) = (ξ, 0) := by simp
  have e2 : ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod ((ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight (p₁ - p₀)))
      ((0, 1) : ℂ × ℝ) = (0, p₁ - p₀) := by simp
  rw [e1, e2] at h3
  have h4 : curvature (seg S N χ χ' Y p₀ p₁) (x, t) (ξ, 0) (0, 1) =
      curvature (fam₂ S.W S.a N χ χ' Y) (x, p₀ + t • (p₁ - p₀)) (ξ, 0) (0, p₁ - p₀) := h3
  rw [h2, h4]
  exact norm_cV_le j _

theorem seg_smooth (hs : ContDiffOn ℝ ∞ (fam₂ S.W S.a N χ χ' Y) (χ.target ×ˢ χ'.target)) {J : Set ℝ}
    (hJ : ∀ t ∈ J, p₀ + t • (p₁ - p₀) ∈ χ'.target) :
    ContDiffOn ℝ ∞ (red j (seg S N χ χ' Y p₀ p₁)) (χ.target ×ˢ J) := by
  refine red_contDiffOn (hs.comp (ContDiff.contDiffOn ?_) fun z hz => ⟨hz.1, hJ _ hz.2⟩)
  exact contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.smul contDiff_const))

/-- What is known about the family along a segment, for one system. -/
theorem seg_props [FiniteDimensional ℂ E]
    (hs : ContDiffOn ℝ ∞ (fam₂ S.W S.a N χ χ' Y) (χ.target ×ˢ χ'.target)) {J : Set ℝ}
    (hJ : ∀ t ∈ J, p₀ + t • (p₁ - p₀) ∈ χ'.target) (hj : full S.W S.a N ≤ LinearMap.range j.toLinearMap) :
    ContDiffOn ℝ ∞ (red j (seg S N χ χ' Y p₀ p₁)) (χ.target ×ˢ J) ∧
    (∀ z, IsStarProjection (red j (seg S N χ χ' Y p₀ p₁) z)) ∧
    (∀ x ∈ χ.target, ∀ t ∈ J, cur (red j (seg S N χ χ' Y p₀ p₁)) (x, t) (1, 0) (I, 0) =
      3 ^ R.g * pc S N χ (Finsupp.single (χ'.symm (p₀ + t • (p₁ - p₀))) 1 + Y) x) ∧
    ∀ x ∈ χ.target, ∀ t ∈ J, ∀ ξ : ℂ, ‖curvature (red j (seg S N χ χ' Y p₀ p₁)) (x, t) (ξ, 0) (0, 1)‖ ≤
      ‖curvature (fam₂ S.W S.a N χ χ' Y) (x, p₀ + t • (p₁ - p₀)) (ξ, 0) (0, p₁ - p₀)‖ := by
  have hO : IsOpen (χ.target ×ˢ χ'.target) := χ.open_target.prod χ'.open_target
  have hf₂ : ∀ x ∈ χ.target, ∀ t ∈ J, DifferentiableAt ℝ (fam₂ S.W S.a N χ χ' Y) (x, p₀ + t • (p₁ - p₀)) :=
    fun x hx t ht => (hs.contDiffAt (hO.mem_nhds ⟨hx, hJ t ht⟩)).differentiableAt (by simp)
  exact ⟨seg_smooth hs hJ, fun z => fam_red_proj S.W S.a hj _, fun x hx t ht => seg_cur hj (hf₂ x hx t ht),
    fun x hx t ht ξ => seg_curv hj (hf₂ x hx t ht) ξ⟩

end seg

/-- The set of the parameters `(ζ, Y)`. -/
def IY (K : Set ℂ) (n : ℕ) : Set (ℂ × (R.X →₀ ℕ)) := {i | i.1 ∈ K ∧ i.2.degree = n}

/-- **A small motion of one remote pin.** -/
theorem pin_local (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (n : ℕ) (h : Protected R A (n + 2))
    {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {K : Set ℂ} (hK : IsCompact K) (hKχ : K ⊆ χ.target)
    {p₀ : R.X} (hp₀ : p₀ ∉ χ.symm '' K) : ∃ O ∈ 𝓝 p₀, Small R A (n + 2)
      (fun _ _ => {i : (R.X × R.X) × (ℂ × (R.X →₀ ℕ)) | (i.1.1 ∈ O ∧ i.1.2 ∈ O) ∧ i.2 ∈ IY K n})
      fun S N i => pc S N χ (Finsupp.single i.1.1 1 + i.2.2) i.2.1 -
        pc S N χ (Finsupp.single i.1.2 1 + i.2.2) i.2.1 := by
  -- the geometry
  have hΩ₀ : IsOpen (χ.target ∩ χ.symm ⁻¹' {p₀}ᶜ) := χ.symm.isOpen_inter_preimage isOpen_compl_singleton
  obtain ⟨δ, hδ, hδχ⟩ := hK.exists_cthickening_subset_open hΩ₀ fun z hz =>
    ⟨hKχ hz, fun h => hp₀ ⟨z, hz, h⟩⟩
  set K₁ := Metric.cthickening δ K with hK₁
  have hK₁c : IsCompact K₁ := hK.cthickening
  have hK₁χ : K₁ ⊆ χ.target := hδχ.trans inter_subset_left
  have hDc : IsCompact (χ.symm '' K₁) := hK₁c.image_of_continuousOn (χ.continuousOn_symm.mono hK₁χ)
  set χ' := chartAt ℂ p₀ with hχ'def
  have hχ' : HolChart χ' := holChart_chartAt p₀
  have hO₁ : IsOpen (χ'.target ∩ χ'.symm ⁻¹' (χ.symm '' K₁)ᶜ) :=
    χ'.symm.isOpen_inter_preimage hDc.isClosed.isOpen_compl
  have hc₀ : χ' p₀ ∈ χ'.target ∩ χ'.symm ⁻¹' (χ.symm '' K₁)ᶜ := by
    refine ⟨mem_chart_target ℂ p₀, ?_⟩
    rw [mem_preimage, χ'.left_inv (mem_chart_source ℂ p₀)]
    rintro ⟨z, hz, h⟩
    exact (hδχ hz).2 h
  obtain ⟨ε, hε, hεχ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO₁.mem_nhds hc₀)
  set K' := Metric.closedBall (χ' p₀) ε with hK'
  have hdis : Disjoint (χ.symm '' K₁) (χ'.symm '' K') := by
    rw [Set.disjoint_right]
    rintro _ ⟨z, hz, rfl⟩ h
    exact (hεχ hz).2 h
  have hmix := mixed_small F2 KZ R A n h hχ hχ' hK₁c (isCompact_closedBall _ _) hK₁χ
    (hεχ.trans inter_subset_left) hdis
  obtain ⟨B, L₁, hB, hL₁, hLip⟩ := exists_pc_lipschitz F2 KZ R A (n + 1) hχ hK hKχ
  obtain ⟨L₂, hsm⟩ := fam_smooth F2 R A (n + 2)
  obtain ⟨L₃, hr⟩ := rankStatement KZ R A (n + 2)
  obtain ⟨C₁, hC₁, hspec⟩ := exists_spectator
  refine ⟨χ'.source ∩ χ' ⁻¹' Metric.ball (χ' p₀) ε,
    (χ'.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds ⟨mem_chart_source ℂ p₀, Metric.mem_ball_self hε⟩, ?_⟩
  intro m
  obtain ⟨C, L₄, hC, -, hB₄, H⟩ := hmix.pos (max (max L₁ L₂) L₃) (2 * m + 3)
  set c := min δ (min 1 (1 / (17 * B))) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨2 * (3 ^ R.g * (1000 * B ^ 3 * c)) + C₁ * (3 ^ R.g * (2 * ε * C)) / c, L₄, fun S hS N hN i hi => ?_⟩
  obtain ⟨⟨⟨hq1, hq1'⟩, ⟨hq2, hq2'⟩⟩, hζ₀, hYdeg⟩ := hi
  set Y := i.2.2 with hY
  set ζ₀ := i.2.1 with hζ₀def
  have hS1 : L₁ ≤ S.M.L := ((le_max_left _ _).trans (le_max_left _ _)).trans (hB₄.trans hS)
  have hS2 : L₂ ≤ S.M.L := ((le_max_right _ _).trans (le_max_left _ _)).trans (hB₄.trans hS)
  have hS3 : L₃ ≤ S.M.L := (le_max_right _ _).trans (hB₄.trans hS)
  have hL := S.M.L_pos
  have hL1 : 1 ≤ S.M.L := hL₁.trans hS1
  set s := c / S.M.L ^ (m + 3) with hs
  have hpw : (1 : ℝ) ≤ S.M.L ^ (m + 3) := one_le_pow₀ hL1
  have hs0 : 0 < s := by positivity
  have hsc : s ≤ c := div_le_self hc0.le hpw
  have hsδ : s ≤ δ := hsc.trans (min_le_left _ _)
  have hsB : s < 1 / (16 * (B * S.M.L)) := by
    have h1 : c ≤ 1 / (17 * B) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : S.M.L ≤ S.M.L ^ (m + 3) := by
      calc S.M.L = S.M.L ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hL1 (by omega)
    calc s ≤ 1 / (17 * B) / S.M.L := by rw [hs]; gcongr
      _ = 1 / (17 * (B * S.M.L)) := by rw [div_div, mul_assoc]
      _ < _ := one_div_lt_one_div_of_lt (by positivity) (by nlinarith [mul_pos hB hL])
  have hball : Metric.closedBall ζ₀ s ⊆ K₁ := fun z hz =>
    Metric.mem_cthickening_of_dist_le z ζ₀ δ K hζ₀ ((Metric.mem_closedBall.1 hz).trans hsδ)
  -- the segment from the second point to the first one
  set P₀ := χ' i.1.2 with hP₀
  set P₁ := χ' i.1.1 with hP₁
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, P₀ + t • (P₁ - P₀) ∈ K' := fun t ht => by
    have h1 := (convex_closedBall (χ' p₀) ε).add_smul_sub_mem (Metric.ball_subset_closedBall hq2')
      (Metric.ball_subset_closedBall hq1') ht
    exact h1
  set J : Set ℝ := (fun t : ℝ => P₀ + t • (P₁ - P₀)) ⁻¹' χ'.target with hJ
  have hJo : IsOpen J := χ'.open_target.preimage (by fun_prop)
  have hJ1 : Icc 0 1 ⊆ J := fun t ht => (hεχ (hseg t ht)).1
  have := full_finite S.W S.a N
  let j : full S.W S.a N →ₗᵢ[ℂ] S.F := (full S.W S.a N).subtypeₗᵢ
  have hj : full S.W S.a N ≤ LinearMap.range j.toLinearMap := fun x hx => ⟨⟨x, hx⟩, rfl⟩
  have hfin : CompleteSpace (full S.W S.a N) := FiniteDimensional.complete ℂ _
  have hs2 := (hsm S.M hS2 S.F S.W N S.a χ χ' hχ hχ').2 Y (by omega)
  obtain ⟨g1, g2, g3, g4⟩ := seg_props (p₀ := P₀) (p₁ := P₁) hs2 (J := J) (fun t ht => ht) hj
  have hdegZ : ∀ p : R.X, (Finsupp.single p 1 + Y).degree = n + 1 := fun p => by
    rw [map_add, Finsupp.degree_single, hYdeg, add_comm]
  have hlen : ‖P₁ - P₀‖ ≤ 2 * ε := by
    have h1 := Metric.mem_ball.1 hq1'
    have h2 := Metric.mem_ball.1 hq2'
    rw [← dist_eq_norm]
    have := dist_triangle P₁ (χ' p₀) P₀
    rw [dist_comm (χ' p₀) P₀] at this
    linarith
  -- the Lipschitz bound
  have hΛ : ∀ t ∈ J, ∀ x ∈ Metric.closedBall ζ₀ s,
      |cur (red j (seg S N χ χ' Y P₀ P₁)) (x, t) (1, 0) (I, 0) -
        cur (red j (seg S N χ χ' Y P₀ P₁)) (ζ₀, t) (1, 0) (I, 0)| ≤ 3 ^ R.g * (1000 * (B * S.M.L) ^ 3 * s) := by
    intro t ht x hx
    rw [g3 x (hK₁χ (hball hx)) t ht, g3 ζ₀ (hKχ hζ₀) t ht, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have h1 : ‖x - ζ₀‖ ≤ s := by rw [← dist_eq_norm]; exact hx
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (hLip S hS1 N hN _ (hdegZ _) ζ₀ hζ₀ x (h1.trans_lt hsB)).trans ?_
    gcongr
  -- the mixed bound
  have hδ₀ : ∀ x ∈ Metric.closedBall ζ₀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∀ ξ : ℂ,
      |cur (red j (seg S N χ χ' Y P₀ P₁)) (x, t) (ξ, 0) (0, 1)| ≤
        3 ^ R.g * (2 * ε * (C / S.M.L ^ (2 * m + 3))) * ‖ξ‖ := by
    intro x hx t ht ξ
    have hrk : rk (red j (seg S N χ χ' Y P₀ P₁) (x, t)) = 3 ^ R.g := by
      change rk (cV j (S.M.P S.W S.a _ N)) = _
      rw [fam_red_rk S.W S.a hj]
      refine hr S.M hS3 N hN S.F S.W S.a _ ?_
      rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single, hYdeg]
      omega
    refine (abs_cur_le (g2 (x, t)) hrk _ _).trans ?_
    push_cast
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((g4 x (hK₁χ (hball hx)) t (hJ1 ht) ξ).trans ?_) (by positivity)
    -- scale to unit vectors
    have hunit : ∀ v : ℂ, ∃ v₁ : ℂ, ‖v₁‖ ≤ 1 ∧ v = ‖v‖ • v₁ := fun v => by
      rcases eq_or_ne v 0 with rfl | hv
      · exact ⟨0, by simp, by simp⟩
      · have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
        exact ⟨(‖v‖)⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne'],
          by rw [smul_smul, mul_inv_cancel₀ hv'.ne', one_smul]⟩
    obtain ⟨ξ₁, hξ₁, e1⟩ := hunit ξ
    obtain ⟨v₁, hv₁, e2⟩ := hunit (P₁ - P₀)
    have h1 := H S hS N hN ((x, P₀ + t • (P₁ - P₀)), (ξ₁, v₁), Y) ⟨⟨hball hx, hseg t ht⟩, hξ₁, hv₁, hYdeg⟩
    simp only [abs_of_nonneg (norm_nonneg _)] at h1
    have e3 : ((ξ, 0) : ℂ × ℂ) = ‖ξ‖ • (ξ₁, 0) := by rw [Prod.smul_mk, ← e1, smul_zero]
    have e4 : ((0, P₁ - P₀) : ℂ × ℂ) = ‖P₁ - P₀‖ • (0, v₁) := by rw [Prod.smul_mk, ← e2, smul_zero]
    rw [e3, e4, curvature_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ‖ξ‖ * ‖P₁ - P₀‖ * _ ≤ ‖ξ‖ * (2 * ε) * (C / S.M.L ^ (2 * m + 3)) := by gcongr
      _ = _ := by ring
  have key := hspec (full S.W S.a N) (red j (seg S N χ χ' Y P₀ P₁)) χ.target J χ.open_target hJo hJ1 g1
    (fun z _ => g2 z) ζ₀ s _ _ hs0 (hball.trans hK₁χ) hδ₀ (hΛ 0 (hJ1 (by simp))) (hΛ 1 (hJ1 (by simp)))
  rw [g3 ζ₀ (hKχ hζ₀) 1 (hJ1 (by simp)), g3 ζ₀ (hKχ hζ₀) 0 (hJ1 (by simp)), ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 3 ^ R.g)] at key
  have e1 : χ'.symm (P₀ + (1 : ℝ) • (P₁ - P₀)) = i.1.1 := by
    rw [one_smul, add_sub_cancel, hP₁, χ'.left_inv hq1]
  have e0 : χ'.symm (P₀ + (0 : ℝ) • (P₁ - P₀)) = i.1.2 := by
    rw [zero_smul, add_zero, hP₀, χ'.left_inv hq2]
  rw [e1, e0] at key
  have h3 : (1 : ℝ) ≤ 3 ^ R.g := one_le_pow₀ (by norm_num)
  refine (le_mul_of_one_le_left (abs_nonneg _) h3).trans (key.trans (le_of_eq ?_))
  have hsplit : S.M.L ^ (2 * m + 3) = S.M.L ^ m * S.M.L ^ (m + 3) := by rw [← pow_add]; congr 1; omega
  have hsplit' : S.M.L ^ (m + 3) = S.M.L ^ m * S.M.L ^ 3 := pow_add _ _ _
  rw [hs, hsplit, add_div]
  congr 1
  · rw [hsplit']; field_simp
  · field_simp

/-- **One remote pin**: the curvature at a point of a disc does not depend on the position of one other pin
that stays outside of a larger disc. The remaining pins can be anywhere. -/
theorem pin_remote (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (n : ℕ) (h : Protected R A (n + 2))
    {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {z₀ : ℂ} {ε ε' : ℝ} (hε : 0 < ε) (hεε : ε < ε')
    (hb : Metric.closedBall z₀ ε' ⊆ χ.target) : Small R A (n + 2)
      (fun _ _ => {i : (R.X × R.X) × (ℂ × (R.X →₀ ℕ)) | (i.1.1 ∈ (χ.symm '' Metric.ball z₀ ε')ᶜ ∧
        i.1.2 ∈ (χ.symm '' Metric.ball z₀ ε')ᶜ) ∧ i.2 ∈ IY (Metric.closedBall z₀ ε) n})
      fun S N i => pc S N χ (Finsupp.single i.1.1 1 + i.2.2) i.2.1 -
        pc S N χ (Finsupp.single i.1.2 1 + i.2.2) i.2.1 := by
  have hsub : Metric.closedBall z₀ ε ⊆ χ.target := (Metric.closedBall_subset_closedBall hεε.le).trans hb
  have hDc : IsCompact (χ.symm '' Metric.closedBall z₀ ε) :=
    (isCompact_closedBall z₀ ε).image_of_continuousOn (χ.continuousOn_symm.mono hsub)
  have hBo : IsOpen (χ.symm '' Metric.ball z₀ ε') :=
    χ.symm.isOpen_image_of_subset_source Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hb)
  refine Small.chain (compl_disc_preconnected hε hεε hb) hDc.isClosed.isOpen_compl
    (q := fun S N p (i : ℂ × (R.X →₀ ℕ)) => pc S N χ (Finsupp.single p 1 + i.2) i.1)
    (I := fun _ _ => IY (Metric.closedBall z₀ ε) n) (fun p hp => ?_) hBo.isClosed_compl.isCompact ?_
  · exact pin_local F2 KZ n h hχ (isCompact_closedBall z₀ ε) hsub hp
  · exact compl_subset_compl.2 (image_mono (Metric.closedBall_subset_ball hεε))

/-- **All remote pins together.** -/
theorem pins_remote (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (n : ℕ) (h : Protected R A (n + 1))
    {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {z₀ : ℂ} {ε ε' : ℝ} (hε : 0 < ε) (hεε : ε < ε')
    (hb : Metric.closedBall z₀ ε' ⊆ χ.target) : ∀ l : ℕ, Small R A (n + 1)
      (fun _ _ => {i : ((R.X →₀ ℕ) × (R.X →₀ ℕ)) × (ℂ × (R.X →₀ ℕ)) | i.1.1.degree = l ∧ i.1.2.degree = l ∧
        (∀ q ∈ i.1.1.support, q ∉ χ.symm '' Metric.ball z₀ ε') ∧
        (∀ q ∈ i.1.2.support, q ∉ χ.symm '' Metric.ball z₀ ε') ∧ i.2.1 ∈ Metric.closedBall z₀ ε ∧
        l + i.2.2.degree = n})
      fun S N i => pc S N χ (i.1.1 + i.2.2) i.2.1 - pc S N χ (i.1.2 + i.2.2) i.2.1 := by
  classical
  intro l
  induction l with
  | zero =>
    refine Small.zero.congr fun S N i hi => ?_
    have h1 : i.1.1 = 0 := by rw [← Finsupp.degree_eq_zero_iff]; exact hi.1
    have h2 : i.1.2 = 0 := by rw [← Finsupp.degree_eq_zero_iff]; exact hi.2.1
    rw [h1, h2, sub_self]
  | succ l ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine Small.empty.mono fun S N i hi => ?_
      have := hi.2.2.2.2.2
      omega
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have h1 := pin_remote F2 KZ n' h hχ hε hεε hb
      -- take one point out of each divisor
      have hpick : ∀ D : R.X →₀ ℕ, D.degree = l + 1 → ∃ p, p ∈ D.support ∧
          Finsupp.single p 1 + (D - Finsupp.single p 1) = D ∧ (D - Finsupp.single p 1).degree = l := by
        intro D hD
        have hne : D ≠ 0 := by rintro rfl; simp at hD
        obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 hne
        have hp' : 1 ≤ D p := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hp)
        have e1 : Finsupp.single p 1 + (D - Finsupp.single p 1) = D :=
          add_tsub_cancel_of_le (Finsupp.single_le_iff.2 hp')
        refine ⟨p, hp, e1, ?_⟩
        have := congrArg Finsupp.degree e1
        rw [map_add, Finsupp.degree_single, hD] at this
        omega
      let pk : (R.X →₀ ℕ) → R.X := fun D => if h : D.degree = l + 1 then (hpick D h).choose else
        (Classical.arbitrary R.X)
      have hpk : ∀ D : R.X →₀ ℕ, D.degree = l + 1 → pk D ∈ D.support ∧
          Finsupp.single (pk D) 1 + (D - Finsupp.single (pk D) 1) = D ∧
          (D - Finsupp.single (pk D) 1).degree = l := fun D hD => by
        have : pk D = (hpick D hD).choose := dite_eq_left hD
        rw [this]
        exact (hpick D hD).choose_spec
      have hsupp : ∀ (D : R.X →₀ ℕ) (p : R.X), (D - Finsupp.single p 1).support ⊆ D.support := fun D p =>
        Finsupp.support_mono tsub_le_self
      -- first move the point, then the rest
      have a1 := h1.of_le (ι' := ((R.X →₀ ℕ) × (R.X →₀ ℕ)) × (ℂ × (R.X →₀ ℕ)))
        (J := fun _ _ => {i | i.1.1.degree = l + 1 ∧ i.1.2.degree = l + 1 ∧
          (∀ q ∈ i.1.1.support, q ∉ χ.symm '' Metric.ball z₀ ε') ∧
          (∀ q ∈ i.1.2.support, q ∉ χ.symm '' Metric.ball z₀ ε') ∧ i.2.1 ∈ Metric.closedBall z₀ ε ∧
          l + 1 + i.2.2.degree = n' + 1})
        (q' := fun S N i => pc S N χ (i.1.1 + i.2.2) i.2.1 -
          pc S N χ (Finsupp.single (pk i.1.2) 1 + ((i.1.1 - Finsupp.single (pk i.1.1) 1) + i.2.2)) i.2.1)
        (fun S N i => ((pk i.1.1, pk i.1.2), (i.2.1, (i.1.1 - Finsupp.single (pk i.1.1) 1) + i.2.2))) 0
        fun S _ N _ i hi => by
          obtain ⟨d1, d2, s1, s2, hz, hd⟩ := hi
          obtain ⟨p1, p2, p3⟩ := hpk _ d1
          obtain ⟨q1, q2, q3⟩ := hpk _ d2
          refine ⟨⟨⟨s1 _ p1, s2 _ q1⟩, hz, ?_⟩, le_of_eq ?_⟩
          · rw [map_add, p3]; omega
          · simp only
            rw [← add_assoc (Finsupp.single (pk i.1.1) 1), p2]
      have a2 := ih.of_le (ι' := ((R.X →₀ ℕ) × (R.X →₀ ℕ)) × (ℂ × (R.X →₀ ℕ)))
        (J := fun _ _ => {i | i.1.1.degree = l + 1 ∧ i.1.2.degree = l + 1 ∧
          (∀ q ∈ i.1.1.support, q ∉ χ.symm '' Metric.ball z₀ ε') ∧
          (∀ q ∈ i.1.2.support, q ∉ χ.symm '' Metric.ball z₀ ε') ∧ i.2.1 ∈ Metric.closedBall z₀ ε ∧
          l + 1 + i.2.2.degree = n' + 1})
        (q' := fun S N i => pc S N χ (Finsupp.single (pk i.1.2) 1 +
          ((i.1.1 - Finsupp.single (pk i.1.1) 1) + i.2.2)) i.2.1 - pc S N χ (i.1.2 + i.2.2) i.2.1)
        (fun S N i => ((i.1.1 - Finsupp.single (pk i.1.1) 1, i.1.2 - Finsupp.single (pk i.1.2) 1),
          (i.2.1, Finsupp.single (pk i.1.2) 1 + i.2.2))) 0
        fun S _ N _ i hi => by
          obtain ⟨d1, d2, s1, s2, hz, hd⟩ := hi
          obtain ⟨p1, p2, p3⟩ := hpk _ d1
          obtain ⟨q1, q2, q3⟩ := hpk _ d2
          refine ⟨⟨p3, q3, fun q hq => s1 q (hsupp _ _ hq), fun q hq => s2 q (hsupp _ _ hq), hz, ?_⟩,
            le_of_eq ?_⟩
          · rw [map_add, Finsupp.degree_single]; omega
          · simp only
            have e1 : i.1.1 - Finsupp.single (pk i.1.1) 1 + (Finsupp.single (pk i.1.2) 1 + i.2.2) =
                Finsupp.single (pk i.1.2) 1 + (i.1.1 - Finsupp.single (pk i.1.1) 1 + i.2.2) := add_left_comm _ _ _
            have e2 : i.1.2 - Finsupp.single (pk i.1.2) 1 + (Finsupp.single (pk i.1.2) 1 + i.2.2) =
                i.1.2 + i.2.2 := by
              rw [← add_assoc, add_comm (i.1.2 - Finsupp.single (pk i.1.2) 1), q2]
            rw [e1, e2]
      exact (a1.add a2).congr fun S N i _ => by ring

end Mass

namespace Mass

variable {R : RefSurface} {A : ℝ}

theorem exists_unit (v : ℂ) : ∃ v₁ : ℂ, ‖v₁‖ ≤ 1 ∧ v = ‖v‖ • v₁ := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨0, by simp, by simp⟩
  · have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    exact ⟨(‖v‖)⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne'],
      by rw [smul_smul, mul_inv_cancel₀ hv'.ne', one_smul]⟩

theorem rk_of {S : Sys R A} {N : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {j : E →ₗᵢ[ℂ] S.F} (hj : full S.W S.a N ≤ LinearMap.range j.toLinearMap) {D : R.X →₀ ℕ} {r : ℕ}
    (hr : Module.finrank ℂ (S.M.ground S.W S.a D N) = r) : rk (cV j (S.M.P S.W S.a D N)) = r :=
  (fam_red_rk S.W S.a hj D).trans hr

theorem seg_mixed_le {S : Sys R A} {N : ℕ} {χ χ' : OpenPartialHomeomorph R.X ℂ} {Y : R.X →₀ ℕ} {p₀ p₁ : ℂ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    {j : E →ₗᵢ[ℂ] S.F} (hj : full S.W S.a N ≤ LinearMap.range j.toLinearMap) {x : ℂ} {t : ℝ}
    (h : DifferentiableAt ℝ (fam₂ S.W S.a N χ χ' Y) (x, p₀ + t • (p₁ - p₀)))
    (hr : Module.finrank ℂ (S.M.ground S.W S.a
      (Finsupp.single (χ.symm x) 1 + (Finsupp.single (χ'.symm (p₀ + t • (p₁ - p₀))) 1 + Y)) N) = 3 ^ R.g)
    {c : ℝ} (hc : ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ‖curvature (fam₂ S.W S.a N χ χ' Y) (x, p₀ + t • (p₁ - p₀)) (u, 0) (0, v)‖ ≤ c) (ξ : ℂ) :
    |cur (red j (seg S N χ χ' Y p₀ p₁)) (x, t) (ξ, 0) (0, 1)| ≤ 3 ^ R.g * (‖p₁ - p₀‖ * c) * ‖ξ‖ := by
  have h2 : red j (seg S N χ χ' Y p₀ p₁) (x, t) = cV j (S.M.P S.W S.a
      (Finsupp.single (χ.symm x) 1 + (Finsupp.single (χ'.symm (p₀ + t • (p₁ - p₀))) 1 + Y)) N) := by
    unfold red seg fam₂
    dsimp only
  have hrk : rk (red j (seg S N χ χ' Y p₀ p₁) (x, t)) = 3 ^ R.g := by
    rw [h2]
    exact rk_of hj hr
  have hpr : IsStarProjection (red j (seg S N χ χ' Y p₀ p₁) (x, t)) := by
    rw [h2]
    exact fam_red_proj S.W S.a hj _
  refine (abs_cur_le hpr hrk _ _).trans ?_
  push_cast
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((seg_curv hj h ξ).trans ?_) (by positivity)
  obtain ⟨ξ₁, hξ₁, e1⟩ := exists_unit ξ
  obtain ⟨v₁, hv₁, e2⟩ := exists_unit (p₁ - p₀)
  have h1 := hc ξ₁ v₁ hξ₁ hv₁
  have e3 : ((ξ, 0) : ℂ × ℂ) = ‖ξ‖ • (ξ₁, 0) := by rw [Prod.smul_mk, ← e1, smul_zero]
  have e4 : ((0, p₁ - p₀) : ℂ × ℂ) = ‖p₁ - p₀‖ • (0, v₁) := by rw [Prod.smul_mk, ← e2, smul_zero]
  rw [e3, e4, curvature_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc ‖ξ‖ * ‖p₁ - p₀‖ * _ ≤ ‖ξ‖ * ‖p₁ - p₀‖ * c := by gcongr
    _ = _ := by ring

/-- **A pin that moves inside of a disc** does not change the integral of the curvature against a test
function, as long as it stays away from the support of the derivative of the test function. -/
theorem inside_small (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (n : ℕ) (h : Protected R A (n + 2))
    {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ χ.target) {p₀ : ℂ} {ε : ℝ}
    (hb : Metric.closedBall p₀ ε ⊆ χ.target)
    (hd : Disjoint (tsupport (fderiv ℝ η)) (Metric.closedBall p₀ ε)) : Small R A (n + 2)
      (fun _ _ => {i : (ℂ × ℂ) × (R.X →₀ ℕ) | (i.1.1 ∈ Metric.closedBall p₀ ε ∧
        i.1.2 ∈ Metric.closedBall p₀ ε) ∧ i.2.degree = n})
      fun S N i => ∫ x, η x * (pc S N χ (Finsupp.single (χ.symm i.1.1) 1 + i.2) x -
        pc S N χ (Finsupp.single (χ.symm i.1.2) 1 + i.2) x) := by
  set K := tsupport (fderiv ℝ η) with hK
  have hKs : K ⊆ tsupport η := tsupport_fderiv_subset ℝ
  have hKc : IsCompact K := hc.of_isClosed_subset (isClosed_tsupport _) hKs
  have hKχ : K ⊆ χ.target := hKs.trans hs
  have hdis : Disjoint (χ.symm '' K) (χ.symm '' Metric.closedBall p₀ ε) := by
    rw [Set.disjoint_right]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    have h1 : w = z := by rw [← χ.right_inv (hKχ hw), h, χ.right_inv (hb hz)]
    exact Set.disjoint_right.1 hd hz (h1 ▸ hw)
  have hmix := mixed_small F2 KZ R A n h hχ hχ hKc (isCompact_closedBall _ _) hKχ hb hdis
  obtain ⟨L₂, hsm⟩ := fam_smooth F2 R A (n + 2)
  obtain ⟨L₃, hr⟩ := rankStatement KZ R A (n + 2)
  set c₁ := ∫ x, (|fderiv ℝ η x 1| + |fderiv ℝ η x I|) with hc₁
  have hc₁0 : 0 ≤ c₁ := integral_nonneg fun x => by positivity
  intro m
  obtain ⟨C, L₄, hC, -, hB₄, H⟩ := hmix.pos (max L₂ L₃) m
  refine ⟨2 * |ε| * C * c₁, L₄, fun S hS N hN i hi => ?_⟩
  obtain ⟨⟨hq1, hq2⟩, hYdeg⟩ := hi
  have hS2 : L₂ ≤ S.M.L := (le_max_left _ _).trans (hB₄.trans hS)
  have hS3 : L₃ ≤ S.M.L := (le_max_right _ _).trans (hB₄.trans hS)
  have hL := S.M.L_pos
  set P₀ := i.1.2 with hP₀
  set P₁ := i.1.1 with hP₁
  set Y := i.2 with hY
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, P₀ + t • (P₁ - P₀) ∈ Metric.closedBall p₀ ε := fun t ht =>
    (convex_closedBall p₀ ε).add_smul_sub_mem hq2 hq1 ht
  set J : Set ℝ := (fun t : ℝ => P₀ + t • (P₁ - P₀)) ⁻¹' χ.target with hJ
  have hJo : IsOpen J := χ.open_target.preimage (by fun_prop)
  have hJ1 : Icc 0 1 ⊆ J := fun t ht => hb (hseg t ht)
  have := full_finite S.W S.a N
  let j : full S.W S.a N →ₗᵢ[ℂ] S.F := (full S.W S.a N).subtypeₗᵢ
  have hj : full S.W S.a N ≤ LinearMap.range j.toLinearMap := fun x hx => ⟨⟨x, hx⟩, rfl⟩
  have hfin : CompleteSpace (full S.W S.a N) := FiniteDimensional.complete ℂ _
  have hs2 := (hsm S.M hS2 S.F S.W N S.a χ χ hχ hχ).2 Y (by omega)
  obtain ⟨g1, g2, g3, -⟩ := seg_props (p₀ := P₀) (p₁ := P₁) hs2 (J := J) (fun t ht => ht) hj
  have hlen : ‖P₁ - P₀‖ ≤ 2 * |ε| := by
    have h1 := Metric.mem_closedBall.1 hq1
    have h2 := Metric.mem_closedBall.1 hq2
    rw [← dist_eq_norm]
    have h3 := dist_triangle P₁ p₀ P₀
    rw [dist_comm p₀ P₀] at h3
    linarith [le_abs_self ε]
  have hO : IsOpen (χ.target ×ˢ χ.target) := χ.open_target.prod χ.open_target
  have key := stokes_change χ.open_target hJo hJ1 g1 (fun z _ => g2 z) hη hc hs
    (δ := 3 ^ R.g * (2 * |ε| * (C / S.M.L ^ m))) (fun x hx hne t ht ξ => by
      have hxK : x ∈ K := subset_tsupport _ hne
      have hmem : (x, P₀ + t • (P₁ - P₀)) ∈ χ.target ×ˢ χ.target := ⟨hs hx, hJ1 ht⟩
      refine (seg_mixed_le hj ((hs2.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp))
        (hr S.M hS3 N hN S.F S.W S.a _ (by
          rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single, hYdeg]; omega))
        (c := C / S.M.L ^ m) (fun u v hu hv => ?_) ξ).trans ?_
      · have h1 := H S hS N hN ((x, P₀ + t • (P₁ - P₀)), (u, v), Y) ⟨⟨hxK, hseg t ht⟩, hu, hv, hYdeg⟩
        simpa only [abs_of_nonneg (norm_nonneg _)] using h1
      · gcongr)
  have e1 : P₀ + (1 : ℝ) • (P₁ - P₀) = P₁ := by rw [one_smul, add_sub_cancel]
  have e0 : P₀ + (0 : ℝ) • (P₁ - P₀) = P₀ := by rw [zero_smul, add_zero]
  have e2 : ∫ x, η x * (cur (red j (seg S N χ χ Y P₀ P₁)) (x, 1) (1, 0) (I, 0) -
      cur (red j (seg S N χ χ Y P₀ P₁)) (x, 0) (1, 0) (I, 0)) =
      3 ^ R.g * ∫ x, η x * (pc S N χ (Finsupp.single (χ.symm P₁) 1 + Y) x -
        pc S N χ (Finsupp.single (χ.symm P₀) 1 + Y) x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport η
    · simp only
      rw [g3 x (hs hx) 1 (hJ1 (by simp)), g3 x (hs hx) 0 (hJ1 (by simp)), e1, e0]
      ring
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul, mul_zero]
  rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ R.g), ← hc₁, mul_assoc] at key
  have h3 := le_of_mul_le_mul_left key (by positivity : (0 : ℝ) < 3 ^ R.g)
  refine h3.trans (le_of_eq ?_)
  ring

end Mass

/-- A property that holds for all large `L` in all systems at the filling, from the bundled form. -/
theorem Mass.Small.eventually {R : RefSurface} {A : ℝ} {k : ℕ} {ι : Type} {I : Mass.Sys R A → ℕ → Set ι}
    {q : Mass.Sys R A → ℕ → ι → ℝ} (h : Mass.Small R A k I q) (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X), ∀ i ∈ I ⟨M, F, W, a⟩ N,
          |q ⟨M, F, W, a⟩ N i| ≤ C / M.L ^ m := by
  obtain ⟨C, L₀, H⟩ := h m
  exact ⟨C, L₀, fun M hM N hN F _ _ _ W a i hi => H ⟨M, F, W, a⟩ hM N hN i hi⟩

namespace Mass

variable {R : RefSurface} {A : ℝ}

/-! ### The evaluation vectors are localized -/

/-- Every flux has a primitive in the unit ball around every point, at large `L` that does not depend on the
flux. -/
theorem exists_prim (R : RefSurface) (A : ℝ) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ M : MagLine R A, L₀ ≤ M.L →
    ∀ (a : closedForms R.X) (y : R.X), ∃ ψ, M.PrimNear a y 1 ψ := by
  classical
  obtain ⟨K, _, ch, C, L₀, hh, hd, hC, hL₀, H⟩ := TestVec.exists_fixedCharts R A 1
  refine ⟨L₀, hL₀, fun M hM a y => ?_⟩
  obtain ⟨k, hky, hkb, Hx⟩ := H M hM y
  set χ := ch k with hχ
  set z₀ := χ y with hz₀
  set O := Metric.ball z₀ 1 with hO
  have hO3 : O ⊆ Metric.closedBall (0 : ℂ) 3 := fun z hz => by
    rw [mem_closedBall_zero_iff]
    have h1 := mem_ball_zero_iff.1 hkb
    have h2 := mem_ball_iff_norm.1 hz
    calc ‖z‖ = ‖(z - z₀) + z₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ 3 := by linarith
  have hOt : O ⊆ χ.target := hO3.trans (hd k)
  have hz₀O : z₀ ∈ O := Metric.mem_ball_self one_pos
  obtain ⟨ψ₀, h0, hs, hp⟩ := LineData.exists_primitive a (hh k) one_pos hOt
  set D : Set R.X := χ.source ∩ χ ⁻¹' O with hD
  have hDo : IsOpen D := χ.isOpen_inter_preimage Metric.isOpen_ball
  set ψ : R.X → ℝ := D.piecewise (fun x => ψ₀ (χ x)) fun _ => 0 with hψ
  have hψD (x : R.X) (hx : x ∈ D) : ψ x = ψ₀ (χ x) := piecewise_eq_of_mem _ _ _ hx
  have hψO : ∀ z ∈ O, ψ (χ.symm z) = ψ₀ z := fun z hz => by
    rw [hψD _ ⟨χ.map_target (hOt hz), by rw [mem_preimage, χ.right_inv (hOt hz)]; exact hz⟩,
      χ.right_inv (hOt hz)]
  have hxD (x : R.X) (hx : M.dist.r y x ≤ 1) : x ∈ D := by
    obtain ⟨h1, -, h3⟩ := Hx x hx
    exact ⟨h1, mem_ball_iff_norm.2 h3⟩
  refine ⟨ψ, ?_, χ, O, hh k, Metric.isOpen_ball, convex_ball _ _, hOt, hky, hz₀O, hxD, ?_, ?_⟩
  · refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hDo.measurableSet
    exact hs.continuousOn.comp (χ.continuousOn.mono inter_subset_left) fun x hx => hx.2
  · exact hs.congr hψO
  · intro z hz
    rw [hp z hz]
    refine dbarC_congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with q hq
    rw [hψO q hq]

/-- **The evaluation vector is concentrated at its point.** -/
theorem exists_eval_tail (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) : ∃ ε B L₀ : ℝ, 0 < ε ∧ 0 < B ∧ 1 ≤ L₀ ∧
    ∀ M : MagLine R A, L₀ ≤ M.L → ∀ (a : closedForms R.X) (c : R.X) (e : M.Space), M.IsEval a c e →
      ∀ r, 0 ≤ r → ∫ z in {z | r ≤ M.dist.r c z}, ‖e z‖ ^ 2 ∂M.ν ≤ (B * Real.exp (-(ε * r))) ^ 2 := by
  obtain ⟨ε, C, L₁, hε, hC, hL₁, Hs⟩ := MagLine.exists_solve F2 R A
  obtain ⟨C', L₂, hC', hL₂, Ht⟩ := MagLine.exists_testVec A
  obtain ⟨L₃, -, Hp⟩ := exists_prim R A
  refine ⟨ε, C * Real.exp (ε * (1 + 1)) * C', max L₁ (max L₂ L₃), hε, by positivity,
    hL₁.trans (le_max_left _ _), fun M hM a c e he r hr => ?_⟩
  have hM1 : L₁ ≤ M.L := (le_max_left _ _).trans hM
  have hM2 : L₂ ≤ M.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM3 : L₃ ≤ M.L := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  obtain ⟨B, S', hB, hT, -, -⟩ := Hs M hM1
  obtain ⟨τ, -, hτ, hτ0, hτN⟩ := Ht R M hM2
  obtain ⟨ψ, hψ⟩ := Hp M hM3 a c
  -- the test vectors with the phase of the primitive
  have hm : Measurable fun x => exp (2 * Real.pi * I * ψ x) := by
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hψ.1).const_mul _)
  have hmn : ∀ x, ‖exp (2 * Real.pi * I * ψ x)‖ = 1 := fun x => by
    have : (2 * Real.pi * I * ψ x : ℂ) = ((2 * Real.pi * ψ x : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, norm_exp_ofReal_mul_I]
  obtain ⟨T, hTm⟩ := Tame.exists_mul (ν := M.ν) hm (B := 1) fun x => (hmn x).le
  have hN := hτN a c ψ (fun i => T (τ i c)) (B a) hψ (fun i => hTm (τ i c)) (hB a).1 (hB a).2
  obtain ⟨hu, -, i, θ₀, θ₁, d, hy, hθ, -, hrep⟩ := hN
  -- the evaluation vector is a phase times the projected test vector
  obtain ⟨q, hq0, hq, hqs⟩ := Transfer.flat_eq M.toLineData hy
  have hw := M.w.pos i c hy
  set z : ℂ := conj (q / (θ₀ * (√(M.w.w i c) : ℂ))) with hz
  have hθ0 : θ₀ ≠ 0 := by rintro rfl; simp at hθ
  have hw0 : (√(M.w.w i c) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hw).ne'
  have hzn : ‖z‖ = 1 := by
    have h1 : ‖q‖ = √(M.w.w i c) := by rw [← hq, Real.sqrt_sq (norm_nonneg _)]
    rw [hz, RCLike.norm_conj, norm_div, norm_mul, hθ, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), h1, div_self (Real.sqrt_pos.2 hw).ne']
  have hez : e = z • B a (T (τ 0 c)) := by
    refine eq_of_inner he.1 (Submodule.smul_mem _ _ hu) fun f s hs => ?_
    rw [he.2 f s hs, inner_smul_left, (hrep f s hs).1, hqs s hs.1.1, hz, conj_conj]
    field_simp
  -- the tail of the projected test vector
  have hT0 : ∀ᵐ x ∂M.ν, 1 < M.dist.r c x → T (τ 0 c) x = 0 := by
    filter_upwards [hTm (τ 0 c), hτ0 0 c] with x h1 h2 h3
    rw [h1, h2 h3, mul_zero]
  have hTn : ‖T (τ 0 c)‖ ≤ C' := by
    refine le_trans (le_of_eq ?_) (hτ 0 c)
    have h1 : ‖T (τ 0 c)‖ ^ 2 = ‖τ 0 c‖ ^ 2 := by
      rw [Tame.norm_sq_eq, Tame.norm_sq_eq]
      refine integral_congr_ae ?_
      filter_upwards [hTm (τ 0 c)] with x h1
      rw [h1, norm_mul, hmn, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  have h1 := Tame.tail hε (hT a ε hε le_rfl).1 (x := c) zero_le_one hr hT0
  have h2 : ∫ x in {x | r ≤ M.dist.r c x}, ‖e x‖ ^ 2 ∂M.ν =
      ∫ x in {x | r ≤ M.dist.r c x}, ‖B a (T (τ 0 c)) x‖ ^ 2 ∂M.ν := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    rw [hez]
    filter_upwards [Lp.coeFn_smul z (B a (T (τ 0 c)))] with x h3
    rw [h3, Pi.smul_apply, norm_smul, hzn, one_mul]
  rw [h2]
  refine h1.trans ?_
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  calc C * Real.exp (ε * (1 + 1)) * Real.exp (-(ε * r)) * ‖T (τ 0 c)‖
      ≤ C * Real.exp (ε * (1 + 1)) * Real.exp (-(ε * r)) * C' := by gcongr
    _ = _ := by ring

/-! ### The occupation of a point -/

/-- The evaluation vector at a point, in the unit frame. -/
def ee (S : Sys R A) (c : R.X) : S.M.Space := (exists_eval S.M S.a c).choose

theorem ee_spec (S : Sys R A) (c : R.X) : S.M.IsEval S.a c (ee S c) := (exists_eval S.M S.a c).choose_spec

theorem eq_ee (S : Sys R A) {c : R.X} {e : S.M.Space} (he : S.M.IsEval S.a c e) : e = ee S c :=
  eval_unique he (ee_spec S c)

/-- The occupation operator at a point. -/
def nn (S : Sys R A) (c : R.X) : S.F →L[ℂ] S.F := S.W.cr (ee S c) * S.W.a (ee S c)

/-- The mean occupation of a point in the ground space. -/
def occ (S : Sys R A) (N : ℕ) (D : R.X →₀ ℕ) (c : R.X) : ℝ := (S.M.tr S.W S.a D N (nn S c)).re / 3 ^ R.g

theorem inner_nn (S : Sys R A) (c : R.X) (ψ φ : S.F) :
    ⟪ψ, nn S c φ⟫_ℂ = ⟪S.W.a (ee S c) ψ, S.W.a (ee S c) φ⟫_ℂ := FockAlg.inner_cr_right S.W _ _ _

theorem inner_nn_self (S : Sys R A) (c : R.X) (ψ : S.F) :
    ⟪ψ, nn S c ψ⟫_ℂ = ((‖S.W.a (ee S c) ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_nn, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- The trace over the ground space, in an orthonormal basis. -/
theorem exists_ground_basis (S : Sys R A) (N : ℕ) (D : R.X →₀ ℕ) :
    ∃ g : Fin (Module.finrank ℂ (S.M.ground S.W S.a D N)) → S.F, Orthonormal ℂ g ∧
      (∀ i, g i ∈ S.M.ground S.W S.a D N) ∧ ∀ X, S.M.tr S.W S.a D N X = ∑ i, ⟪g i, X (g i)⟫_ℂ := by
  have h1 := ground_closure S.W S.a D N
  have h2 : Module.finrank ℂ (S.M.ground S.W S.a D N).topologicalClosure =
      Module.finrank ℂ (S.M.ground S.W S.a D N) := by rw [h1]
  have hf : FiniteDimensional ℂ (S.M.ground S.W S.a D N).topologicalClosure := by
    have := ground_finite S.W S.a D N
    rw [h1]
    exact this
  set G := (S.M.ground S.W S.a D N).topologicalClosure with hG
  let b := (stdOrthonormalBasis ℂ G).reindex (finCongr h2)
  refine ⟨fun i => (b i : S.F), b.orthonormal.comp_linearIsometry G.subtypeₗᵢ, fun i => ?_, fun X => ?_⟩
  · have h5 : ∀ x ∈ G, x ∈ S.M.ground S.W S.a D N := fun x hx => by rwa [h1] at hx
    exact h5 _ (b i).2
  · rw [LineData.tr, trOn, LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪(b i : S.F), G.starProjection (X (b i))⟫_ℂ = _
    rw [← G.inner_starProjection_left_eq_right, G.starProjection_eq_self_iff.2 (b i).2]

theorem occ_eq (S : Sys R A) (N : ℕ) (D : R.X →₀ ℕ) : ∃ g : Fin (Module.finrank ℂ (S.M.ground S.W S.a D N)) → S.F,
    Orthonormal ℂ g ∧ (∀ i, g i ∈ S.M.ground S.W S.a D N) ∧ ∀ c,
      S.M.tr S.W S.a D N (nn S c) = ((∑ i, ‖S.W.a (ee S c) (g i)‖ ^ 2 : ℝ) : ℂ) ∧
      occ S N D c = (∑ i, ‖S.W.a (ee S c) (g i)‖ ^ 2) / 3 ^ R.g := by
  obtain ⟨g, h1, h2, h3⟩ := exists_ground_basis S N D
  have h4 : ∀ c, S.M.tr S.W S.a D N (nn S c) = ((∑ i, ‖S.W.a (ee S c) (g i)‖ ^ 2 : ℝ) : ℂ) := fun c => by
    rw [h3, ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => inner_nn_self S c _
  exact ⟨g, h1, h2, fun c => ⟨h4 c, by rw [occ, h4 c, ofReal_re]⟩⟩

/-- **The occupation is a scalar on the ground space**, up to rapidly small errors. -/
theorem occ_scalar (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (k : ℕ) (h : Protected R A k) :
    Small R A k (fun _ _ => {i : (R.X →₀ ℕ) × R.X | i.1.degree = k}) fun S N i =>
      ‖S.M.P S.W S.a i.1 N * nn S i.2 * S.M.P S.W S.a i.1 N - ((occ S N i.1 i.2 : ℝ) : ℂ) • S.M.P S.W S.a i.1 N‖ := by
  intro m
  obtain ⟨κ, -, hnet⟩ := exists_surfNet A
  obtain ⟨ε, B, L₁, hε, hB, hL₁, H1⟩ := exists_eval_tail F2 R A
  obtain ⟨C₂, H2⟩ := SurfNet.vec_of_tail hε
  obtain ⟨C₃, H3⟩ := FockNet.quad κ C₂ C₂
  obtain ⟨C₄, L₄, H4⟩ := local_scalar R A κ k h (rankStatement KZ R A k) C₃ m
  refine ⟨C₄ * (B * B), max L₁ L₄, fun S hS N hN i hi => ?_⟩
  have hS1 : L₁ ≤ S.M.L := (le_max_left _ _).trans hS
  have hS4 : L₄ ≤ S.M.L := (le_max_right _ _).trans hS
  obtain ⟨Λ⟩ := hnet R S.M (hL₁.trans hS1) S.F S.W
  have h1 := H2 R A κ S.M S.F S.W Λ i.2 (ee S i.2) B hB.le (H1 S.M hS1 S.a i.2 _ (ee_spec S i.2))
  have h2 := H3 _ _ S.W Λ.toFockNet (Λ.cell i.2) B B _ _ hB.le hB.le h1 h1
  have h3 := H4 S.M hS4 N hN S.F S.W Λ S.a i.1 hi (Λ.cell i.2) (nn S i.2) (B * B) (by positivity) h2
  rw [abs_of_nonneg (norm_nonneg _)]
  obtain ⟨g, -, -, h4⟩ := occ_eq S N i.1
  have h5 : S.M.tr S.W S.a i.1 N (nn S i.2) / 3 ^ R.g = ((occ S N i.1 i.2 : ℝ) : ℂ) := by
    rw [(h4 i.2).1, (h4 i.2).2]
    push_cast
    rfl
  rw [h5] at h3
  exact h3

/-- **The evaluation vectors** have norms between `1/2` and `2`. -/
theorem ee_norm (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧
    ∀ S : Sys R A, L₀ ≤ S.M.L → ∀ N, S.M.Filled N k → 1 ≤ N ∧ ∀ c : R.X, 1 / 2 ≤ ‖ee S c‖ ∧ ‖ee S c‖ ≤ 2 := by
  -- two disjoint discs in one chart
  set x₀ : R.X := Classical.arbitrary R.X
  set χ := chartAt ℂ x₀ with hχdef
  have hχ : HolChart χ := holChart_chartAt x₀
  obtain ⟨ε, hε, hεχ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (χ.open_target.mem_nhds (mem_chart_target ℂ x₀))
  set z₀ := χ x₀ with hz₀
  set z₁ := z₀ + ((ε : ℝ) : ℂ) with hz₁
  have hz1n : ‖z₁ - z₀‖ = ε := by
    rw [hz₁, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have hz₀t : z₀ ∈ χ.target := hεχ (Metric.mem_closedBall_self hε.le)
  have hz₁t : z₁ ∈ χ.target := hεχ (by rw [mem_closedBall_iff_norm, hz1n])
  have hne : χ.symm z₀ ≠ χ.symm z₁ := fun h => by
    have h1 : z₀ = z₁ := by rw [← χ.right_inv hz₀t, h, χ.right_inv hz₁t]
    rw [h1, sub_self, norm_zero] at hz1n
    exact hε.ne hz1n
  -- the bounds away from one point
  obtain ⟨U₀, U₁, hU₀, hU₁, hx₀, hx₁, hdis⟩ := t2_separation hne
  have key : ∀ (z : ℂ) (U : Set R.X), z ∈ χ.target → IsOpen U → χ.symm z ∈ U → ∃ L₀ : ℝ,
      ∀ S : Sys R A, L₀ ≤ S.M.L → ∀ N, S.M.Filled N (k + 3) → ∀ c ∈ Uᶜ, ‖ee S c‖⁻¹ ≤ 2 ∧ ‖ee S c‖ ≤ 2 := by
    intro z U hz hU hzU
    obtain ⟨C, L₀, H⟩ := response_remote F2 KZ R A (k + 2) χ hχ {z} isCompact_singleton
      (singleton_subset_iff.2 hz) Uᶜ hU.isClosed_compl.isCompact (by
        rw [image_singleton, disjoint_singleton_left]
        exact fun h => h hzU) 0
    refine ⟨L₀, fun S hS N hN c hc => ?_⟩
    have h1 := H S.M hS N hN S.F S.W S.a (Finsupp.single x₀ (k + 2)) (by simp) z (mem_singleton z) c hc
      (ee S c) (ee_spec S c) 0 0 (by simp) (by simp)
    exact ⟨h1.1, h1.2.1⟩
  obtain ⟨L₀, H0⟩ := key z₀ U₀ hz₀t hU₀ hx₀
  obtain ⟨L₁, H1⟩ := key z₁ U₁ hz₁t hU₁ hx₁
  set Lb : ℝ := 3 * (3 * R.g + 3) + k + 1 with hLb
  refine ⟨max 1 (max (max L₀ L₁) Lb), le_max_left _ _, fun S hS N hN => ?_⟩
  have hS1 : 1 ≤ S.M.L := (le_max_left _ _).trans hS
  have hS0 : L₀ ≤ S.M.L := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hS
  have hS2 : L₁ ≤ S.M.L := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hS
  have hS3 : Lb ≤ S.M.L := ((le_max_right _ _).trans (le_max_right _ _)).trans hS
  -- the number of particles is large
  have hNl : (2 * R.g + 4 : ℝ) < N := by
    have h1 : Lb ≤ S.M.L ^ 2 := hS3.trans (by nlinarith)
    have h2 : S.M.L ^ 2 = 3 * ((N : ℝ) + R.g - 1) + k := hN
    rw [hLb] at h1
    linarith
  have hNl' : 2 * R.g + 4 < N := by exact_mod_cast hNl
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hN' : S.M.Filled N' (k + 3) := by
    have h2 : S.M.L ^ 2 = 3 * (((N' + 1 : ℕ) : ℝ) + R.g - 1) + k := hN
    change S.M.L ^ 2 = 3 * ((N' : ℝ) + R.g - 1) + ((k + 3 : ℕ) : ℝ)
    rw [h2]
    push_cast
    ring
  refine ⟨Nat.succ_le_succ (Nat.zero_le _), fun c => ?_⟩
  have hb : ‖ee S c‖⁻¹ ≤ 2 ∧ ‖ee S c‖ ≤ 2 := by
    by_cases hc : c ∈ U₀
    · exact H1 S hS2 N' hN' c (fun h => Set.disjoint_left.1 hdis hc h)
    · exact H0 S hS0 N' hN' c hc
  refine ⟨?_, hb.2⟩
  -- the evaluation vector does not vanish: one more pin would not change the ground space
  have hne0 : ee S c ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ : ∃ q : R.X, q ≠ c := by
      by_cases h : χ.symm z₀ = c
      · exact ⟨χ.symm z₁, fun h' => hne (h.trans h'.symm)⟩
      · exact ⟨_, h⟩
    set Z := Finsupp.single q k with hZ
    have hZc : Z c = 0 := by rw [hZ, Finsupp.single_eq_of_ne hq.symm]
    have hZd : Z.degree = k := by rw [hZ, Finsupp.degree_single]
    have r1 := ground_rank KZ R A S.M (N' + 1) k (by push_cast; omega) hN S.W S.a Z hZd
    have r2 := ground_none KZ R A S.M (N' + 1) k (by push_cast; omega) (by omega) hN S.W S.a
      (Finsupp.single c 1 + Z) (by rw [map_add, Finsupp.degree_single, hZd, add_comm])
    obtain ⟨Ba⟩ := exists_bas S.M S.a
    have hcs := S.M.E.idx_mem c
    have h1 := Ba.eval_eq hcs (ee_spec S c)
    rw [h0] at h1
    have h2 : Ba.ev (S.M.E.idx c) c = 0 :=
      (smul_eq_zero.1 h1.symm).resolve_left (by simpa using frm_ne hcs)
    have h3 : S.M.ground S.W S.a Z (N' + 1) = ⊥ := by
      rw [eq_bot_iff, ← r2]
      intro ψ hψ
      refine (ground_add_one S.W Ba hcs hZc (N' + 1) ψ).2 ⟨hψ, ?_⟩
      rw [h2, map_zero, zero_apply]
    rw [h3, finrank_bot] at r1
    exact absurd r1 (by positivity)
  have hpos : 0 < ‖ee S c‖ := norm_pos_iff.2 hne0
  rw [one_div, inv_le_comm₀ (by norm_num) hpos]
  exact hb.1

/-! ### The occupation varies slowly -/

theorem tr_compr_deriv {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] {Φ : ℂ → E →L[ℂ] E} {ζ : ℂ} (hd : DifferentiableAt ℝ Φ ζ)
    (hp : ∀ᶠ y in 𝓝 ζ, IsStarProjection (Φ y)) (X : E →L[ℂ] E) (v : ℂ) :
    tr E (fderiv ℝ (fun z => Φ z * X * Φ z) ζ v) =
      tr E (Φ ζ * (Φ ζ * fderiv ℝ (fun z => Φ z * X * Φ z) ζ v * Φ ζ)) := by
  have h0 := hp.self_of_nhds.isIdempotentElem.eq
  obtain ⟨-, -, h2⟩ := proj_deriv hd hp v
  have h1 := hd.mul_const X
  have e1 : fderiv ℝ (fun z => Φ z * X * Φ z) ζ v =
      Φ ζ * X * fderiv ℝ Φ ζ v + fderiv ℝ Φ ζ v * X * Φ ζ := by
    rw [fderiv_mul_apply h1 hd, fderiv_mul_apply hd (differentiableAt_const X)]
    simp
  rw [e1]
  set P := Φ ζ
  set D := fderiv ℝ Φ ζ v
  have t1 : tr E (P * X * D) = tr E (P * (P * (P * X * D) * P)) := by
    have : P * (P * (P * X * D) * P) = (P * P) * P * X * D * P := by noncomm_ring
    rw [this, h0, h0, tr_comm (P * X * D) P]
    have : P * (P * X * D) = (P * P) * X * D := by noncomm_ring
    rw [this, h0]
  have t2 : tr E (D * X * P) = tr E (P * (P * (D * X * P) * P)) := by
    have : P * (P * (D * X * P) * P) = (P * P) * (D * X * P) * P := by noncomm_ring
    rw [this, h0, tr_comm (P * (D * X * P)) P]
    have : P * (P * (D * X * P)) = (P * P) * D * X * P := by noncomm_ring
    rw [this, h0, tr_comm (P * D * X) P]
    have : P * (P * D * X) = (P * P) * D * X := by noncomm_ring
    rw [this, h0, tr_comm (D * X) P, mul_assoc]
  rw [map_add, t1, t2, ← map_add]
  congr 1
  noncomm_ring

/-- **The occupation of a remote point** varies slowly in the position of a pin. -/
theorem occ_remote (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (n : ℕ) {χ : OpenPartialHomeomorph R.X ℂ}
    (hχ : HolChart χ) {K : Set ℂ} (hK : IsCompact K) (hKc : Convex ℝ K) (hKχ : K ⊆ χ.target) {K' : Set R.X}
    (hK' : IsCompact K') (hd : Disjoint (χ.symm '' K) K') : Small R A (n + 1)
      (fun _ _ => {i : (ℂ × ℂ) × (R.X →₀ ℕ) × R.X | (i.1.1 ∈ K ∧ i.1.2 ∈ K) ∧ i.2.1.degree = n ∧ i.2.2 ∈ K'})
      fun S N i => occ S N (Finsupp.single (χ.symm i.1.1) 1 + i.2.1) i.2.2 -
        occ S N (Finsupp.single (χ.symm i.1.2) 1 + i.2.1) i.2.2 := by
  intro m
  obtain ⟨C, L₀, H⟩ := response_remote F2 KZ R A n χ hχ K hK hKχ K' hK' hd m
  obtain ⟨L₂, hsm⟩ := fam_smooth F2 R A (1 + n)
  obtain ⟨L₃, hr⟩ := rankStatement KZ R A (n + 1)
  obtain ⟨D₀, hD₀⟩ := hK.isBounded.exists_norm_le
  have hDK : ∀ z ∈ K, ∀ w ∈ K, ‖z - w‖ ≤ 2 * |D₀| := fun z hz w hw => by
    have h1 := (hD₀ z hz).trans (le_abs_self D₀)
    have h2 := (hD₀ w hw).trans (le_abs_self D₀)
    exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨|C| * (2 * |D₀|), max L₀ (max L₂ L₃), fun S hS N hN i hi => ?_⟩
  obtain ⟨⟨h1, h2⟩, hdeg, hc⟩ := hi
  have hS0 : L₀ ≤ S.M.L := (le_max_left _ _).trans hS
  have hS2 : L₂ ≤ S.M.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hS
  have hS3 : L₃ ≤ S.M.L := ((le_max_right _ _).trans (le_max_right _ _)).trans hS
  have hL := S.M.L_pos
  set Z := i.2.1 with hZ
  set c := i.2.2 with hcdef
  set Φ := fam S.W S.a N χ Z with hΦ
  have hs : ContDiffOn ℝ ∞ Φ χ.target := (hsm S.M hS2 S.F S.W N S.a χ χ hχ hχ).1 Z (by omega)
  have := full_finite S.W S.a N
  let j : full S.W S.a N →ₗᵢ[ℂ] S.F := (full S.W S.a N).subtypeₗᵢ
  have hj : full S.W S.a N ≤ LinearMap.range j.toLinearMap := fun x hx => ⟨⟨x, hx⟩, rfl⟩
  have hfin : CompleteSpace (full S.W S.a N) := FiniteDimensional.complete ℂ _
  -- the occupation as a trace
  have hocc : ∀ ζ, occ S N (Finsupp.single (χ.symm ζ) 1 + Z) c =
      (tr (full S.W S.a N) (cV j (Φ ζ * nn S c * Φ ζ))).re / 3 ^ R.g := fun ζ => by
    have hle := closure_le S.W S.a hj (Finsupp.single (χ.symm ζ) 1 + Z)
    rw [occ, LineData.tr, trOn_eq hle, ← cV_mul j (Or.inl (star_le hle).2)]
    have e1 : (S.M.ground S.W S.a (Finsupp.single (χ.symm ζ) 1 + Z) N).topologicalClosure.starProjection = Φ ζ := rfl
    have hP : Φ ζ * Φ ζ = Φ ζ := (P_proj S.W S.a _ N).isIdempotentElem.eq
    have e2 : Φ ζ * pj j = Φ ζ := (star_le hle).2
    have e3 : pj j * Φ ζ = Φ ζ := (star_le hle).1
    rw [e1, cV_mul j (X := Φ ζ * nn S c) (Or.inr e3), tr_comm, ← cV_mul j (Or.inl e2), ← mul_assoc, hP]
  -- the derivative of the trace
  set f : ℂ → ℝ := fun ζ => (tr (full S.W S.a N) (cV j (Φ ζ * nn S c * Φ ζ))).re with hf
  have hd1 : ∀ ζ ∈ χ.target, DifferentiableAt ℝ Φ ζ := fun ζ hζ =>
    (hs.contDiffAt (χ.open_target.mem_nhds hζ)).differentiableAt (by simp)
  have hd2 : ∀ ζ ∈ χ.target, DifferentiableAt ℝ (fun z => Φ z * nn S c * Φ z) ζ := fun ζ hζ =>
    ((hd1 ζ hζ).mul_const _).mul (hd1 ζ hζ)
  let l : (S.F →L[ℂ] S.F) →L[ℝ] ℝ := reCLM.comp (((tr (full S.W S.a N)).comp (cV j)).restrictScalars ℝ)
  have hdf : ∀ ζ ∈ χ.target, HasFDerivAt f (l.comp (fderiv ℝ (fun z => Φ z * nn S c * Φ z) ζ)) ζ := fun ζ hζ =>
    l.hasFDerivAt.comp ζ (hd2 ζ hζ).hasFDerivAt
  have hbd : ∀ ζ ∈ K, ‖fderiv ℝ f ζ‖ ≤ 3 ^ R.g * (|C| / S.M.L ^ m) := by
    intro ζ hζ
    have hζt := hKχ hζ
    rw [(hdf ζ hζt).fderiv]
    -- unit vectors
    have hunit : ∀ v : ℂ, ‖v‖ ≤ 1 → ‖l (fderiv ℝ (fun z => Φ z * nn S c * Φ z) ζ v)‖ ≤ 3 ^ R.g * (|C| / S.M.L ^ m) := by
      intro v hv
      have h3 := (H S.M hS0 N hN S.F S.W S.a Z hdeg ζ hζ c hc (ee S c) (ee_spec S c) 1 v (by simp) hv).2.2
      simp only [one_smul] at h3
      change ‖Φ ζ * fderiv ℝ (fun p => Φ p * nn S c * Φ p) ζ v * Φ ζ‖ ≤ _ at h3
      set Y := fderiv ℝ (fun p => Φ p * nn S c * Φ p) ζ v with hY
      -- the same trace for the compressed family
      have hle := closure_le S.W S.a hj (Finsupp.single (χ.symm ζ) 1 + Z)
      have e2 : ∀ z, Φ z * pj j = Φ z := fun z => (star_le (closure_le S.W S.a hj _)).2
      have e3 : ∀ z, pj j * Φ z = Φ z := fun z => (star_le (closure_le S.W S.a hj _)).1
      have hred : (fun z => cV j (Φ z * nn S c * Φ z)) = fun z => red j Φ z * cV j (nn S c) * red j Φ z := by
        funext z
        rw [cV_mul j (Or.inr (e3 z)), cV_mul j (Or.inl (e2 z))]
        rfl
      have e4 : cV j Y = fderiv ℝ (fun z => red j Φ z * cV j (nn S c) * red j Φ z) ζ v := by
        have h4 := red_fderiv (j := j) (hd2 ζ hζt) v
        rw [← hY] at h4
        rw [← h4, ← hred]
        rfl
      have h5 := tr_compr_deriv (Φ := red j Φ) (ζ := ζ) (red_diffAt (hd1 ζ hζt))
        (Filter.Eventually.of_forall fun z => fam_red_proj S.W S.a hj _) (cV j (nn S c)) v
      rw [← e4] at h5
      have e5 : red j Φ ζ * cV j Y * red j Φ ζ = cV j (Φ ζ * Y * Φ ζ) := by
        rw [cV_mul j (Or.inr (e3 ζ)), cV_mul j (Or.inl (e2 ζ))]
        rfl
      rw [e5] at h5
      change ‖(tr (full S.W S.a N) (cV j Y)).re‖ ≤ _
      rw [h5, Real.norm_eq_abs]
      refine (abs_re_le_norm _).trans ((norm_tr_proj_mul_le (fam_red_proj S.W S.a hj _) _).trans ?_)
      have e6 : (Module.finrank ℂ (LinearMap.range (red j Φ ζ : full S.W S.a N →ₗ[ℂ] full S.W S.a N)) : ℝ) = 3 ^ R.g := by
        have h6 : rk (red j Φ ζ) = 3 ^ R.g := (fam_red_rk S.W S.a hj _).trans (hr S.M hS3 N hN S.F S.W S.a _ (by
          rw [map_add, Finsupp.degree_single, hdeg, add_comm]))
        exact_mod_cast h6
      have e7 : ‖cV j (Φ ζ * Y * Φ ζ)‖ ≤ |C| / S.M.L ^ m := (norm_cV_le j _).trans (h3.trans (by
        gcongr; exact le_abs_self C))
      calc _ = 3 ^ R.g * ‖cV j (Φ ζ * Y * Φ ζ)‖ := by rw [← e6]; rfl
        _ ≤ _ := by gcongr
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
      have h4 : v = ‖v‖ • ((‖v‖)⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hv'.ne', one_smul]
      have h5 : ‖(‖v‖)⁻¹ • v‖ ≤ 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne']
      conv_lhs => rw [h4, map_smul, norm_smul, norm_norm]
      rw [mul_comm]
      gcongr
      exact hunit _ h5
  have h6 := hKc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun ζ hζ => (hdf ζ (hKχ hζ)).differentiableAt)
    hbd h2 h1
  change |occ S N (Finsupp.single (χ.symm i.1.1) 1 + Z) c - occ S N (Finsupp.single (χ.symm i.1.2) 1 + Z) c| ≤ _
  rw [hocc, hocc, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ R.g), div_le_iff₀ (by positivity)]
  rw [Real.norm_eq_abs] at h6
  refine h6.trans ?_
  calc 3 ^ R.g * (|C| / S.M.L ^ m) * ‖i.1.1 - i.1.2‖ ≤ 3 ^ R.g * (|C| / S.M.L ^ m) * (2 * |D₀|) := by
        gcongr; exact hDK _ h1 _ h2
    _ = _ := by ring

end Mass

namespace Mass

variable {R : RefSurface} {A : ℝ}

/-! ### Removing one electron, for one system -/

/-- The states with `N + 1` or `N` particles in the lowest level. -/
def VV (S : Sys R A) (N : ℕ) : Submodule ℂ S.F := full S.W S.a (N + 1) ⊔ full S.W S.a N

instance VV_fin (S : Sys R A) (N : ℕ) : FiniteDimensional ℂ (VV S N) := by
  have := full_finite S.W S.a (N + 1)
  have := full_finite S.W S.a N
  exact Submodule.finiteDimensional_sup _ _

instance VV_complete (S : Sys R A) (N : ℕ) : CompleteSpace (VV S N) := FiniteDimensional.complete ℂ _

/-- The inclusion. -/
def jj (S : Sys R A) (N : ℕ) : VV S N →ₗᵢ[ℂ] S.F := (VV S N).subtypeₗᵢ

theorem jj_le₁ (S : Sys R A) (N : ℕ) : full S.W S.a (N + 1) ≤ LinearMap.range (jj S N).toLinearMap := fun x hx =>
  ⟨⟨x, (le_sup_left : full S.W S.a (N + 1) ≤ VV S N) hx⟩, rfl⟩

theorem jj_le₂ (S : Sys R A) (N : ℕ) : full S.W S.a N ≤ LinearMap.range (jj S N).toLinearMap := fun x hx =>
  ⟨⟨x, (le_sup_right : full S.W S.a N ≤ VV S N) hx⟩, rfl⟩

/-- The compressed annihilator of the evaluation at `c`. -/
def TT (S : Sys R A) (N : ℕ) (c : R.X) : VV S N →L[ℂ] VV S N := cV (jj S N) (S.W.a (ee S c))

/-- The compressed ground projection with `N + 1` electrons. -/
def PP (S : Sys R A) (N : ℕ) (D : R.X →₀ ℕ) : VV S N →L[ℂ] VV S N := cV (jj S N) (S.M.P S.W S.a D (N + 1))

/-- The logarithm of the determinant of the occupation at `c` on the ground space with a pin at `x`. -/
def gU (S : Sys R A) (N : ℕ) (Z : R.X →₀ ℕ) (c x : R.X) : ℝ :=
  ld (cmp (PP S N (Finsupp.single x 1 + Z)) (star (TT S N c) * TT S N c))

theorem PP_proj (S : Sys R A) (N : ℕ) (D : R.X →₀ ℕ) : IsStarProjection (PP S N D) :=
  fam_red_proj S.W S.a (jj_le₁ S N) D

theorem PP_rk (S : Sys R A) (N : ℕ) (D : R.X →₀ ℕ) :
    rk (PP S N D) = Module.finrank ℂ (S.M.ground S.W S.a D (N + 1)) := fam_red_rk S.W S.a (jj_le₁ S N) D

/-- The annihilator maps the ground space into the one with three more pins at `c`. -/
theorem P_contr (S : Sys R A) (N : ℕ) (D : R.X →₀ ℕ) (c : R.X) :
    S.M.P S.W S.a (D + Finsupp.single c 3) N * (S.W.a (ee S c) * S.M.P S.W S.a D (N + 1)) =
      S.W.a (ee S c) * S.M.P S.W S.a D (N + 1) := by
  ext ψ
  exact P_eq_self S.W S.a (contraction_mem R A S.M S.W S.a D N c _ (ee_spec S c) _ (P_mem S.W S.a D (N + 1) ψ))

theorem absorb₁ (S : Sys R A) (N : ℕ) (D : R.X →₀ ℕ) :
    pj (jj S N) * S.M.P S.W S.a D (N + 1) = S.M.P S.W S.a D (N + 1) ∧
      S.M.P S.W S.a D (N + 1) * pj (jj S N) = S.M.P S.W S.a D (N + 1) :=
  star_le (closure_le S.W S.a (jj_le₁ S N) D)

theorem absorb₂ (S : Sys R A) (N : ℕ) (D : R.X →₀ ℕ) :
    pj (jj S N) * S.M.P S.W S.a D N = S.M.P S.W S.a D N ∧
      S.M.P S.W S.a D N * pj (jj S N) = S.M.P S.W S.a D N :=
  star_le (closure_le S.W S.a (jj_le₂ S N) D)

theorem TT_PP (S : Sys R A) (N : ℕ) (D : R.X →₀ ℕ) (c : R.X) :
    TT S N c * PP S N D = cV (jj S N) (S.W.a (ee S c) * S.M.P S.W S.a D (N + 1)) :=
  (cV_mul _ (Or.inr (absorb₁ S N D).1)).symm

theorem absorb_T (S : Sys R A) (N : ℕ) (D : R.X →₀ ℕ) (c : R.X) :
    pj (jj S N) * (S.W.a (ee S c) * S.M.P S.W S.a D (N + 1)) = S.W.a (ee S c) * S.M.P S.W S.a D (N + 1) := by
  rw [← P_contr S N D c, ← mul_assoc, (absorb₂ S N _).1]

theorem star_sandwich {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) {P : E →L[ℂ] E} (hP : IsStarProjection P) :
    P * (star T * T) * P = star (T * P) * (T * P) := by
  rw [star_mul, hP.isSelfAdjoint.star_eq]
  noncomm_ring

/-- The compression of the occupation. -/
theorem PP_occ (S : Sys R A) (N : ℕ) (D : R.X →₀ ℕ) (c : R.X) :
    PP S N D * (star (TT S N c) * TT S N c) * PP S N D =
      cV (jj S N) (S.M.P S.W S.a D (N + 1) * nn S c * S.M.P S.W S.a D (N + 1)) := by
  have h1 : PP S N D * (star (TT S N c) * TT S N c) * PP S N D =
      star (TT S N c * PP S N D) * (TT S N c * PP S N D) := star_sandwich _ (PP_proj S N D)
  rw [h1, TT_PP, ← cV_star, ← cV_mul _ (Or.inr (absorb_T S N D c)), star_mul,
    (P_proj S.W S.a D (N + 1)).isSelfAdjoint.star_eq, nn, FockRep.cr, ← ContinuousLinearMap.star_eq_adjoint]
  congr 1

/-- The compressed families. -/
theorem contr_families {S : Sys R A} {N : ℕ} {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ)
    {Z : R.X →₀ ℕ} {c : R.X} (hs : ContDiffOn ℝ ∞ (fam S.W S.a (N + 1) χ Z) χ.target)
    (hs' : ContDiffOn ℝ ∞ (fam S.W S.a N χ (Z + Finsupp.single c 3)) χ.target) :
    HolFam (red (jj S N) (fam S.W S.a (N + 1) χ Z)) χ.target ∧
      HolFam (red (jj S N) (fam S.W S.a N χ (Z + Finsupp.single c 3))) χ.target ∧
      ∀ ζ, red (jj S N) (fam S.W S.a N χ (Z + Finsupp.single c 3)) ζ *
        (TT S N c * red (jj S N) (fam S.W S.a (N + 1) χ Z) ζ) = TT S N c * red (jj S N) (fam S.W S.a (N + 1) χ Z) ζ := by
  refine ⟨fam_red_hol S.W S.a (jj_le₁ S N) hχ hs, fam_red_hol S.W S.a (jj_le₂ S N) hχ hs', fun ζ => ?_⟩
  have h1 := TT_PP S N (Finsupp.single (χ.symm ζ) 1 + Z) c
  have h2 := P_contr S N (Finsupp.single (χ.symm ζ) 1 + Z) c
  have h3 : TT S N c * red (jj S N) (fam S.W S.a (N + 1) χ Z) ζ =
      cV (jj S N) (S.W.a (ee S c) * S.M.P S.W S.a (Finsupp.single (χ.symm ζ) 1 + Z) (N + 1)) := h1
  have h4 : red (jj S N) (fam S.W S.a N χ (Z + Finsupp.single c 3)) ζ =
      cV (jj S N) (S.M.P S.W S.a (Finsupp.single (χ.symm ζ) 1 + Z + Finsupp.single c 3) N) := by
    unfold red fam
    rw [add_assoc]
  rw [h3, h4, ← cV_mul _ (Or.inl (absorb₂ S N _).2), h2]

/-- **The change of the curvature** is the Laplacian of `gU`. -/
theorem contr_eq {S : Sys R A} {N : ℕ} {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ)
    {Z : R.X →₀ ℕ} {c : R.X} (hs : ContDiffOn ℝ ∞ (fam S.W S.a (N + 1) χ Z) χ.target)
    (hs' : ContDiffOn ℝ ∞ (fam S.W S.a N χ (Z + Finsupp.single c 3)) χ.target)
    (hr : ∀ x : R.X, Module.finrank ℂ (S.M.ground S.W S.a (Finsupp.single x 1 + Z) (N + 1)) = 3 ^ R.g)
    (hr' : ∀ x : R.X, Module.finrank ℂ
      (S.M.ground S.W S.a (Finsupp.single x 1 + (Z + Finsupp.single c 3)) N) = 3 ^ R.g) {ζ : ℂ} (hζ : ζ ∈ χ.target)
    (hu : IsUnit (cmp (PP S N (Finsupp.single (χ.symm ζ) 1 + Z)) (star (TT S N c) * TT S N c))) :
    ContDiffAt ℝ ∞ (fun z => gU S N Z c (χ.symm z)) ζ ∧
      pc S N χ (Z + Finsupp.single c 3) ζ - pc S (N + 1) χ Z ζ =
        -(1 / (4 * Real.pi * 3 ^ R.g)) * Δ (fun z => gU S N Z c (χ.symm z)) ζ := by
  obtain ⟨h1, h2, h3⟩ := contr_families (c := c) hχ hs hs'
  set Φ := red (jj S N) (fam S.W S.a (N + 1) χ Z) with hΦ
  set Ψ := red (jj S N) (fam S.W S.a N χ (Z + Finsupp.single c 3)) with hΨ
  have hu' : IsUnit (cmp (Φ ζ) (star (TT S N c) * TT S N c)) := hu
  have hg : (fun z => gU S N Z c (χ.symm z)) = fun z => ld (cmp (Φ z) (star (TT S N c) * TT S N c)) := rfl
  have e1 : tr (VV S N) (Φ ζ) = 3 ^ R.g := by
    have a1 := tr_proj (h1.proj ζ hζ)
    have a2 : rk (Φ ζ) = 3 ^ R.g := (PP_rk S N _).trans (hr _)
    rw [rk] at a2
    rw [a1, a2]
    push_cast
    rfl
  have e2 : tr (VV S N) (Ψ ζ) = 3 ^ R.g := by
    have a1 := tr_proj (h2.proj ζ hζ)
    have a2 : rk (Ψ ζ) = 3 ^ R.g := (fam_red_rk S.W S.a (jj_le₂ S N) _).trans (hr' _)
    rw [rk] at a2
    rw [a1, a2]
    push_cast
    rfl
  have key := curv_diff h1 h2 (T := TT S N c) (fun ζ _ => h3 ζ) hζ hu' (e1.trans e2.symm)
  refine ⟨hg ▸ curv_diff_contDiffAt h1 hζ hu', ?_⟩
  have d1 : DifferentiableAt ℝ (fam S.W S.a (N + 1) χ Z) ζ :=
    (hs.contDiffAt (χ.open_target.mem_nhds hζ)).differentiableAt (by simp)
  have d2 : DifferentiableAt ℝ (fam S.W S.a N χ (Z + Finsupp.single c 3)) ζ :=
    (hs'.contDiffAt (χ.open_target.mem_nhds hζ)).differentiableAt (by simp)
  have p1 := pinCurv_eq S.W S.a (jj_le₁ S N) (3 ^ R.g) d1
  have p2 := pinCurv_eq S.W S.a (jj_le₂ S N) (3 ^ R.g) d2
  have h7 : ((3 ^ R.g : ℕ) : ℝ) = 3 ^ R.g := by push_cast; rfl
  rw [pc, pc, p1, p2, hg, h7, ← sub_div]
  change (cur Ψ ζ 1 I - cur Φ ζ 1 I) / 3 ^ R.g = _
  have h8 : cur Ψ ζ 1 I - cur Φ ζ 1 I = -(1 / (4 * Real.pi)) *
      Δ (fun z => ld (cmp (Φ z) (star (TT S N c) * TT S N c))) ζ := key
  rw [h8]
  have hpi := Real.pi_pos
  field_simp

/-- A compression close to a scalar. -/
theorem gU_close {S : Sys R A} {N : ℕ} {Z : R.X →₀ ℕ} {c x : R.X}
    (hr : Module.finrank ℂ (S.M.ground S.W S.a (Finsupp.single x 1 + Z) (N + 1)) = 3 ^ R.g) {m ε : ℝ} (hm : 0 < m)
    (h : ‖S.M.P S.W S.a (Finsupp.single x 1 + Z) (N + 1) * nn S c * S.M.P S.W S.a (Finsupp.single x 1 + Z) (N + 1) -
      (m : ℂ) • S.M.P S.W S.a (Finsupp.single x 1 + Z) (N + 1)‖ ≤ ε) (hε : ε ≤ m / 2) :
    IsUnit (cmp (PP S N (Finsupp.single x 1 + Z)) (star (TT S N c) * TT S N c)) ∧
      |gU S N Z c x - 3 ^ R.g * Real.log m| ≤ 2 * 3 ^ R.g * (ε / m) := by
  have h1 : ‖PP S N (Finsupp.single x 1 + Z) * (star (TT S N c) * TT S N c) * PP S N (Finsupp.single x 1 + Z) -
      (m : ℂ) • PP S N (Finsupp.single x 1 + Z)‖ ≤ ε := by
    rw [PP_occ, PP, ← map_smul, ← map_sub]
    exact (norm_cV_le _ _).trans h
  obtain ⟨u, l⟩ := ld_cmp_close (PP_proj S N _) hm h1 hε
  have hrk : (Module.finrank ℂ (LinearMap.range (PP S N (Finsupp.single x 1 + Z) : VV S N →ₗ[ℂ] VV S N)) : ℝ) =
      3 ^ R.g := by
    have a2 : rk (PP S N (Finsupp.single x 1 + Z)) = 3 ^ R.g := (PP_rk S N _).trans hr
    rw [rk] at a2
    rw [a2]
    push_cast
    rfl
  rw [hrk] at l
  exact ⟨u, l⟩

/-- The parameters of the contraction: `(ζ, Z, c)`, where the occupation of `c` is at least `1/16` in all
ground states with a pin at some point of the disc. -/
def IC (S : Sys R A) (N : ℕ) (χ : OpenPartialHomeomorph R.X ℂ) (z₀ : ℂ) (ε ε' : ℝ) (n : ℕ) :
    Set (ℂ × (R.X →₀ ℕ) × R.X) := {i | i.1 ∈ Metric.closedBall z₀ ε ∧ i.2.1.degree = n ∧
  i.2.2 ∉ χ.symm '' Metric.ball z₀ ε' ∧ ∃ ζ₀ ∈ Metric.closedBall z₀ ε,
    ∀ ψ ∈ S.M.ground S.W S.a (Finsupp.single (χ.symm ζ₀) 1 + i.2.1) N,
      (1 / 16) * ‖ee S i.2.2‖ ^ 2 * ‖ψ‖ ^ 2 ≤ ‖S.W.a (ee S i.2.2) ψ‖ ^ 2}

/-- A lower bound in all ground states is a lower bound for the mean occupation. -/
theorem occ_ge {S : Sys R A} {N : ℕ} {D : R.X →₀ ℕ} {c : R.X}
    (hr : Module.finrank ℂ (S.M.ground S.W S.a D N) = 3 ^ R.g) {t : ℝ}
    (h : ∀ ψ ∈ S.M.ground S.W S.a D N, t * ‖ψ‖ ^ 2 ≤ ‖S.W.a (ee S c) ψ‖ ^ 2) : t ≤ occ S N D c := by
  obtain ⟨g, h1, h2, h3⟩ := occ_eq S N D
  rw [(h3 c).2, le_div_iff₀ (by positivity)]
  calc t * 3 ^ R.g = ∑ _i : Fin (Module.finrank ℂ (S.M.ground S.W S.a D N)), t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hr, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
        have := h (g i) (h2 i)
        rwa [h1.1 i, one_pow, mul_one] at this

set_option maxHeartbeats 1600000 in
/-- **Removing one electron at a remote point** does not change the curvature, up to rapidly small errors.
The other pins can be anywhere. -/
theorem contraction_small (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (n : ℕ) (h : Protected R A (n + 1))
    {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {z₀ : ℂ} {ε ε' : ℝ} (hε : 0 < ε) (hεε : ε < ε')
    (hb : Metric.closedBall z₀ ε' ⊆ χ.target) : Small R A (n + 1) (fun S N => IC S N χ z₀ ε ε' n)
      fun S N i => pc S (N - 1) χ (i.2.1 + Finsupp.single i.2.2 3) i.1 - pc S N χ i.2.1 i.1 := by
  set ε₁ := (ε + ε') / 2 with hε₁
  have h1 : ε < ε₁ := by rw [hε₁]; linarith
  have h2 : ε₁ < ε' := by rw [hε₁]; linarith
  have hb₁ : Metric.closedBall z₀ ε₁ ⊆ χ.target := (Metric.closedBall_subset_closedBall h2.le).trans hb
  have hb₀ : Metric.closedBall z₀ ε ⊆ Metric.closedBall z₀ ε₁ := Metric.closedBall_subset_closedBall h1.le
  have hBo : IsOpen (χ.symm '' Metric.ball z₀ ε') :=
    χ.symm.isOpen_image_of_subset_source Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hb)
  have hdis : Disjoint (χ.symm '' Metric.closedBall z₀ ε₁) (χ.symm '' Metric.ball z₀ ε')ᶜ := by
    rw [disjoint_compl_right_iff_subset]
    exact image_mono (Metric.closedBall_subset_ball h2)
  have hrem := occ_remote (A := A) F2 KZ n hχ (isCompact_closedBall z₀ ε₁) (convex_closedBall z₀ ε₁) hb₁
    hBo.isClosed_compl.isCompact hdis
  have hsc := occ_scalar F2 KZ (n + 1) h
  obtain ⟨L₁, hL₁, hnorm⟩ := ee_norm F2 KZ R A (n + 1)
  obtain ⟨L₂, hsm⟩ := fam_smooth F2 R A (1 + n)
  obtain ⟨L₃, hsm'⟩ := fam_smooth F2 R A (1 + (n + 3))
  obtain ⟨L₄, hr⟩ := rankStatement KZ R A (n + 1)
  obtain ⟨L₅, hr'⟩ := rankStatement KZ R A (n + 4)
  obtain ⟨B, L₆, hB, hL₆, hLip⟩ := exists_pc_lipschitz F2 KZ R A n hχ (isCompact_closedBall z₀ ε)
    (hb₀.trans hb₁)
  obtain ⟨B', L₇, hB', hL₇, hLip'⟩ := exists_pc_lipschitz F2 KZ R A (n + 3) hχ (isCompact_closedBall z₀ ε)
    (hb₀.trans hb₁)
  obtain ⟨C₁, hC₁, hlap⟩ := exists_laplacian_small
  intro m
  set M' := 3 * m + 6 with hM'
  obtain ⟨Cr, Lr, hCr, -, -, Hr⟩ := hrem.pos 0 M'
  obtain ⟨Cs, Ls, hCs, -, -, Hs⟩ := hsc.pos 0 M'
  set G : ℝ := 3 ^ R.g with hG
  have hG1 : 1 ≤ G := one_le_pow₀ (by norm_num)
  set B₀ := max B B' with hB₀
  have hB₀p : 0 < B₀ := lt_of_lt_of_le hB (le_max_left _ _)
  set s₁ := min ((ε₁ - ε) / 2) (min 1 (1 / (17 * B₀))) with hs₁
  have hs₁0 : 0 < s₁ := lt_min (by linarith) (lt_min one_pos (by positivity))
  set Ce := Cr + Cs with hCe
  have hCe0 : 0 < Ce := by positivity
  refine ⟨2 * (1000 * B₀ ^ 3 * s₁) + C₁ * (128 * Ce) / s₁ ^ 2,
    max (max (max L₁ L₂) (max L₃ L₄)) (max (max L₅ L₆) (max (max L₇ Lr) (max Ls (128 * Ce)))),
    fun S hS N hN i hi => ?_⟩
  have hS1 : L₁ ≤ S.M.L :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hS
  have hS2 : L₂ ≤ S.M.L :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hS
  have hS3 : L₃ ≤ S.M.L :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hS
  have hS4 : L₄ ≤ S.M.L :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hS
  have hS5 : L₅ ≤ S.M.L :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hS
  have hS6 : L₆ ≤ S.M.L :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hS
  have hS7 : L₇ ≤ S.M.L := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hS
  have hSr : Lr ≤ S.M.L := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hS
  have hSs : Ls ≤ S.M.L := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hS
  have hSe : 128 * Ce ≤ S.M.L := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hS
  have hL := S.M.L_pos
  have hL1 : 1 ≤ S.M.L := hL₁.trans hS1
  obtain ⟨hN1, hnc⟩ := hnorm S hS1 N hN
  obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN1
  have hN' : S.M.Filled N' (n + 4) := by
    have e2 : S.M.L ^ 2 = 3 * (((N' + 1 : ℕ) : ℝ) + R.g - 1) + ((n + 1 : ℕ) : ℝ) := hN
    change S.M.L ^ 2 = 3 * ((N' : ℝ) + R.g - 1) + ((n + 4 : ℕ) : ℝ)
    rw [e2]
    push_cast
    ring
  obtain ⟨hζ, hZ, hc, ζ₀, hζ₀, hψ⟩ := hi
  set ζ := i.1 with hζdef
  set Z := i.2.1 with hZdef
  set c := i.2.2 with hcdef
  have hdZ : ∀ x : R.X, (Finsupp.single x 1 + Z).degree = n + 1 := fun x => by
    rw [map_add, Finsupp.degree_single, hZ, add_comm]
  have hZ' : (Z + Finsupp.single c 3).degree = n + 3 := by rw [map_add, Finsupp.degree_single, hZ]
  have hdZ' : ∀ x : R.X, (Finsupp.single x 1 + (Z + Finsupp.single c 3)).degree = n + 4 := fun x => by
    rw [map_add, Finsupp.degree_single, hZ']; omega
  have hrk : ∀ x : R.X, Module.finrank ℂ (S.M.ground S.W S.a (Finsupp.single x 1 + Z) (N' + 1)) = 3 ^ R.g :=
    fun x => hr S.M hS4 _ hN S.F S.W S.a _ (hdZ x)
  have hrk' : ∀ x : R.X, Module.finrank ℂ (S.M.ground S.W S.a (Finsupp.single x 1 + (Z + Finsupp.single c 3)) N') =
      3 ^ R.g := fun x => hr' S.M hS5 _ hN' S.F S.W S.a _ (hdZ' x)
  have hs := (hsm S.M hS2 S.F S.W (N' + 1) S.a χ χ hχ hχ).1 Z (by omega)
  have hs' := (hsm' S.M hS3 S.F S.W N' S.a χ χ hχ hχ).1 (Z + Finsupp.single c 3) (by omega)
  -- the occupation is almost constant on the larger disc
  set μ := occ S (N' + 1) (Finsupp.single (χ.symm ζ₀) 1 + Z) c with hμ
  have hμ0 : 1 / 64 ≤ μ := by
    have a1 := occ_ge (hrk (χ.symm ζ₀)) hψ
    refine le_trans ?_ a1
    have a2 := (hnc c).1
    nlinarith
  have hμp : 0 < μ := by linarith
  have hpw : (1 : ℝ) ≤ S.M.L ^ M' := one_le_pow₀ hL1
  have hLM : S.M.L ≤ S.M.L ^ M' := by
    calc S.M.L = S.M.L ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hL1 (by omega)
  have hclose : ∀ w ∈ Metric.closedBall z₀ ε₁,
      ‖S.M.P S.W S.a (Finsupp.single (χ.symm w) 1 + Z) (N' + 1) * nn S c *
        S.M.P S.W S.a (Finsupp.single (χ.symm w) 1 + Z) (N' + 1) -
        (μ : ℂ) • S.M.P S.W S.a (Finsupp.single (χ.symm w) 1 + Z) (N' + 1)‖ ≤ Ce / S.M.L ^ M' := by
    intro w hw
    have a1 := Hs S hSs _ hN (Finsupp.single (χ.symm w) 1 + Z, c) (hdZ _)
    rw [abs_of_nonneg (norm_nonneg _)] at a1
    have a2 := Hr S hSr _ hN ((w, ζ₀), (Z, c)) ⟨⟨hw, hb₀ hζ₀⟩, hZ, hc⟩
    set P := S.M.P S.W S.a (Finsupp.single (χ.symm w) 1 + Z) (N' + 1) with hP
    set o := occ S (N' + 1) (Finsupp.single (χ.symm w) 1 + Z) c with ho
    have a3 : P * nn S c * P - (μ : ℂ) • P = (P * nn S c * P - (o : ℂ) • P) + ((o - μ : ℝ) : ℂ) • P := by
      push_cast
      rw [sub_smul]
      abel
    rw [a3, hCe, add_div, add_comm (Cr / _)]
    refine (norm_add_le _ _).trans (add_le_add a1 ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have a4 : ‖P‖ ≤ 1 := (P_proj S.W S.a _ _).norm_le
    calc |o - μ| * ‖P‖ ≤ |o - μ| * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact a2
  have hsmall : Ce / S.M.L ^ M' ≤ μ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hU := fun w (hw : w ∈ Metric.closedBall z₀ ε₁) => gU_close (hrk (χ.symm w)) hμp (hclose w hw) hsmall
  -- the function whose Laplacian is the change of the curvature
  set u : ℂ → ℝ := fun z => gU S N' Z c (χ.symm z) with hu
  have heq := fun w (hw : w ∈ Metric.closedBall z₀ ε₁) => contr_eq hχ hs hs' hrk hrk' (hb₁ hw) (hU w hw).1
  have hpi := Real.pi_pos
  set K₀ : ℝ := 4 * Real.pi * G with hK₀
  have hK₀p : 0 < K₀ := by positivity
  have hΔ : ∀ w ∈ Metric.closedBall z₀ ε₁, Δ u w = -K₀ * (pc S N' χ (Z + Finsupp.single c 3) w - pc S (N' + 1) χ Z w) := by
    intro w hw
    have e1 : K₀ * (1 / (4 * Real.pi * 3 ^ R.g)) = 1 := by
      rw [hK₀, hG]
      field_simp
    rw [(heq w hw).2]
    linear_combination (-(Δ u w)) * e1
  -- the scale
  set s := s₁ / S.M.L ^ (m + 3) with hsdef
  have hpw3 : (1 : ℝ) ≤ S.M.L ^ (m + 3) := one_le_pow₀ hL1
  have hs0 : 0 < s := by positivity
  have hss : s ≤ s₁ := div_le_self hs₁0.le hpw3
  have hball : Metric.closedBall ζ s ⊆ Metric.ball z₀ ε₁ := by
    intro w hw
    have a1 : dist w ζ ≤ s := hw
    have a2 : dist ζ z₀ ≤ ε := hζ
    have a3 := dist_triangle w ζ z₀
    have a4 : s₁ ≤ (ε₁ - ε) / 2 := min_le_left _ _
    rw [Metric.mem_ball]
    linarith
  have hsB : ∀ B₁ : ℝ, 0 < B₁ → B₁ ≤ B₀ → s < 1 / (16 * (B₁ * S.M.L)) := by
    intro B₁ hB₁ hB₁'
    have a1 : s₁ ≤ 1 / (17 * B₀) := (min_le_right _ _).trans (min_le_right _ _)
    have a2 : S.M.L ≤ S.M.L ^ (m + 3) := by
      calc S.M.L = S.M.L ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hL1 (by omega)
    calc s ≤ 1 / (17 * B₀) / S.M.L := by rw [hsdef]; gcongr
      _ = 1 / (17 * (B₀ * S.M.L)) := by rw [div_div, mul_assoc]
      _ ≤ 1 / (17 * (B₁ * S.M.L)) := by gcongr
      _ < _ := one_div_lt_one_div_of_lt (by positivity) (by nlinarith [mul_pos hB₁ hL])
  have hlipΔ : ∀ w ∈ Metric.closedBall ζ s, |Δ u w - Δ u ζ| ≤ K₀ * (2 * (1000 * (B₀ * S.M.L) ^ 3 * s)) := by
    intro w hw
    have hw1 : ‖w - ζ‖ ≤ s := by rw [← dist_eq_norm]; exact hw
    rw [hΔ w (Metric.ball_subset_closedBall (hball hw)), hΔ ζ (hb₀ hζ)]
    have a1 := hLip S hS6 _ hN Z hZ ζ hζ w (hw1.trans_lt (hsB B hB (le_max_left _ _)))
    have a2 := hLip' S hS7 _ hN' _ hZ' ζ hζ w (hw1.trans_lt (hsB B' hB' (le_max_right _ _)))
    have b1 : 1000 * (B * S.M.L) ^ 3 * ‖w - ζ‖ ≤ 1000 * (B₀ * S.M.L) ^ 3 * s := by
      gcongr; exact le_max_left _ _
    have b2 : 1000 * (B' * S.M.L) ^ 3 * ‖w - ζ‖ ≤ 1000 * (B₀ * S.M.L) ^ 3 * s := by
      gcongr; exact le_max_right _ _
    have e1 : -K₀ * (pc S N' χ (Z + Finsupp.single c 3) w - pc S (N' + 1) χ Z w) -
        -K₀ * (pc S N' χ (Z + Finsupp.single c 3) ζ - pc S (N' + 1) χ Z ζ) =
        K₀ * ((pc S (N' + 1) χ Z w - pc S (N' + 1) χ Z ζ) -
          (pc S N' χ (Z + Finsupp.single c 3) w - pc S N' χ (Z + Finsupp.single c 3) ζ)) := by ring
    rw [e1, abs_mul, abs_of_pos hK₀p]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hK₀p.le
    linarith [a1.trans b1, a2.trans b2]
  have hosc : ∀ w ∈ Metric.closedBall ζ s, |u w - G * Real.log μ| ≤ G * (128 * Ce / S.M.L ^ M') := by
    intro w hw
    refine (hU w (Metric.ball_subset_closedBall (hball hw))).2.trans ?_
    have a1 : Ce / S.M.L ^ M' / μ ≤ 64 * (Ce / S.M.L ^ M') := by
      rw [div_le_iff₀ hμp]
      have : 0 < Ce / S.M.L ^ M' := by positivity
      nlinarith
    calc 2 * 3 ^ R.g * (Ce / S.M.L ^ M' / μ) ≤ 2 * 3 ^ R.g * (64 * (Ce / S.M.L ^ M')) := by gcongr
      _ = _ := by rw [hG]; ring
  have hucd : ContDiffOn ℝ ∞ u (Metric.ball z₀ ε₁) := fun w hw =>
    (heq w (Metric.ball_subset_closedBall hw)).1.contDiffWithinAt
  have key := hlap (Metric.ball z₀ ε₁) u Metric.isOpen_ball hucd ζ s _ _ _ hs0 hball hosc hlipΔ
  rw [hΔ ζ (hb₀ hζ), abs_mul, abs_neg, abs_of_pos hK₀p] at key
  change |pc S N' χ (Z + Finsupp.single c 3) ζ - pc S (N' + 1) χ Z ζ| ≤ _
  set q := |pc S N' χ (Z + Finsupp.single c 3) ζ - pc S (N' + 1) χ Z ζ| with hq
  have hGK : G ≤ K₀ := by rw [hK₀]; nlinarith [Real.pi_gt_three]
  have k1 : C₁ * (G * (128 * Ce / S.M.L ^ M')) / s ^ 2 ≤ K₀ * (C₁ * (128 * Ce / S.M.L ^ M') / s ^ 2) := by
    have : 0 ≤ C₁ * (128 * Ce / S.M.L ^ M') / s ^ 2 := by positivity
    calc _ = G * (C₁ * (128 * Ce / S.M.L ^ M') / s ^ 2) := by ring
      _ ≤ _ := by gcongr
  have k2 : K₀ * q ≤ K₀ * (2 * (1000 * (B₀ * S.M.L) ^ 3 * s) + C₁ * (128 * Ce / S.M.L ^ M') / s ^ 2) := by
    rw [mul_add]
    exact key.trans (add_le_add_right k1 _)
  refine (le_of_mul_le_mul_left k2 hK₀p).trans (le_of_eq ?_)
  have hsplit : S.M.L ^ M' = S.M.L ^ m * (S.M.L ^ (m + 3)) ^ 2 := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hsplit' : S.M.L ^ (m + 3) = S.M.L ^ m * S.M.L ^ 3 := pow_add _ _ _
  rw [hsdef, hsplit, add_div]
  congr 1
  · rw [hsplit']; field_simp
  · field_simp

end Mass

namespace Mass

variable {R : RefSurface} {A : ℝ}

/-! ### The areas of the two metrics -/

theorem area_chart {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] [BorelSpace X]
    {h : SurfMetric X} {μ : Measure X} (hμ : h.IsArea μ) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ)
    {s : Set X} (hs : MeasurableSet s) (hsχ : s ⊆ χ.source) :
    μ s = ∫⁻ z in χ.target, ENNReal.ofReal (h.dens χ z) * s.indicator 1 (χ.symm z) := by
  have h1 := ChartGeom.setLIntegral_eq hμ hχ χ.open_target Subset.rfl (f := s.indicator 1)
    (measurable_one.indicator hs)
  rw [χ.symm_image_target_eq_source, lintegral_indicator_one hs, Measure.restrict_apply hs,
    inter_eq_left.2 hsχ] at h1
  exact h1

/-- The physical area is at most `A` times the reference area. -/
theorem area_le (M : MagLine R A) {s : Set R.X} (hs : MeasurableSet s) :
    M.area s ≤ ENNReal.ofReal A * R.area s := by
  have key : ∀ (x : R.X) (s : Set R.X), MeasurableSet s → s ⊆ (chartAt ℂ x).source →
      M.area s ≤ ENNReal.ofReal A * R.area s := by
    intro x s hs hsx
    have hχ := holChart_chartAt x
    rw [area_chart M.isArea hχ hs hsx, area_chart R.isArea hχ hs hsx,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (chartAt ℂ x).open_target.measurableSet fun z hz => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul' (R.h.pos _ hχ z hz).le]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (M.cmp _ hχ z hz).2) _
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x : R.X => (chartAt ℂ x).source)
    fun x => (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)
  have ind : ∀ (t : Finset R.X) (s : Set R.X), MeasurableSet s → s ⊆ ⋃ x ∈ t, (chartAt ℂ x).source →
      M.area s ≤ ENNReal.ofReal A * R.area s := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro s _ h
      have : s = ∅ := by simpa using h
      simp [this]
    | insert x t _ ih =>
      intro s hs h
      have hU := (chartAt ℂ x).open_source.measurableSet
      rw [← measure_inter_add_diff s hU, ← measure_inter_add_diff (μ := R.area) s hU, mul_add]
      refine add_le_add (key x _ (hs.inter hU) inter_subset_right) (ih _ (hs.diff hU) fun y hy => ?_)
      have h1 := h hy.1
      rw [Finset.set_biUnion_insert] at h1
      exact h1.resolve_left hy.2
  exact ind t s hs (ht ▸ subset_univ s)

/-! ### The number of particles -/

/-- The evaluation vector in a basis. -/
theorem ee_eq (S : Sys R A) (B : Bas S.M S.a) (c : R.X) :
    ee S c = B.vec fun l => S.M.flat (B.S l) c := by
  refine eq_of_inner (ee_spec S c).1 (B.vec_mem _) fun f s hs => ?_
  rw [(ee_spec S c).2 f s hs, B.inner_vec, B.section_eq hs, LineData.flat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LineData.flat]
  ring

/-- **The number of particles** is the integral of the occupations. -/
theorem integral_occ (S : Sys R A) {N : ℕ} {ψ : S.F} (hψ : ψ ∈ full S.W S.a N) :
    Integrable (fun c => ‖S.W.a (ee S c) ψ‖ ^ 2) S.M.ν ∧
      ∫ c, ‖S.W.a (ee S c) ψ‖ ^ 2 ∂S.M.ν = N * ‖ψ‖ ^ 2 := by
  obtain ⟨B⟩ := exists_bas S.M S.a
  set φ : Fin B.n → S.F := fun l => S.W.a (B.e l) ψ with hφ
  have hfm : ∀ l, Measurable (S.M.flat (B.S l)) := fun l => Transfer.flat_meas S.M.toLineData (B.rep l).1.1
  have hint : ∀ l l', Integrable (fun c => conj (S.M.flat (B.S l) c) * S.M.flat (B.S l') c) S.M.ν := by
    intro l l'
    obtain ⟨C, hC⟩ := Transfer.flat_bdd S.M.toLineData (B.rep l).1.1
    obtain ⟨C', hC'⟩ := Transfer.flat_bdd S.M.toLineData (B.rep l').1.1
    refine Integrable.of_bound ((continuous_conj.measurable.comp (hfm l)).mul (hfm l')).aestronglyMeasurable
      (C * C') (Filter.Eventually.of_forall fun c => ?_)
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hC c) (hC' c) (norm_nonneg _) ((norm_nonneg _).trans (hC c))
  have hval : ∀ l l', ∫ c, conj (S.M.flat (B.S l) c) * S.M.flat (B.S l') c ∂S.M.ν = if l = l' then 1 else 0 := by
    intro l l'
    have h1 := (orthonormal_iff_ite.1 B.on) l l'
    rw [← h1, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(B.rep l).2, (B.rep l').2] with c e1 e2
    rw [e1, e2, RCLike.inner_apply, mul_comm]
  have hexp : ∀ c, ((‖S.W.a (ee S c) ψ‖ ^ 2 : ℝ) : ℂ) =
      ∑ l, ∑ l', conj (S.M.flat (B.S l) c) * S.M.flat (B.S l') c * ⟪φ l, φ l'⟫_ℂ := by
    intro c
    have h1 : S.W.a (ee S c) ψ = ∑ l, S.M.flat (B.S l) c • φ l := by
      rw [ee_eq S B, a_vec, sum_apply]
      rfl
    have h2 : ((‖S.W.a (ee S c) ψ‖ ^ 2 : ℝ) : ℂ) = ⟪S.W.a (ee S c) ψ, S.W.a (ee S c) ψ⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [h2, h1, sum_inner]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [inner_smul_left, inner_smul_right]
    ring
  have hi2 : ∀ l l', Integrable (fun c => conj (S.M.flat (B.S l) c) * S.M.flat (B.S l') c * ⟪φ l, φ l'⟫_ℂ) S.M.ν :=
    fun l l' => (hint l l').mul_const _
  have hIc : Integrable (fun c => ((‖S.W.a (ee S c) ψ‖ ^ 2 : ℝ) : ℂ)) S.M.ν := by
    simp_rw [hexp]
    exact integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ => hi2 l l'
  have hIr := hIc.re
  simp only [RCLike.re_to_complex, ofReal_re] at hIr
  refine ⟨hIr, ?_⟩
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ => hi2 l l']
  have h3 : ∀ l, ∫ c, ∑ l', conj (S.M.flat (B.S l) c) * S.M.flat (B.S l') c * ⟪φ l, φ l'⟫_ℂ ∂S.M.ν = ⟪φ l, φ l⟫_ℂ := by
    intro l
    rw [integral_finsetSum _ fun l' _ => hi2 l l']
    simp_rw [integral_mul_const, hval]
    simp
  simp_rw [h3]
  -- the number operator
  have h4 := num_full S.W S.a B hψ
  have h5 : ∑ l, ⟪φ l, φ l⟫_ℂ = ⟪ψ, ∑ l, S.W.cr (B.e l) (S.W.a (B.e l) ψ)⟫_ℂ := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [FockAlg.inner_cr_right]
  rw [h5, h4, inner_smul_right, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-! ### An occupied point -/

/-- **A place for the removed electron**: outside of a set of small area there is a point where the
occupation is at least `1/16` in all ground states. -/
theorem exists_occ (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (h : Protected R A k) (O : Set R.X) (hO : IsOpen O) (hO' : A * R.area.real Oᶜ ≤ 1 / 8) :
    ∃ L₀ : ℝ, ∀ S : Sys R A, L₀ ≤ S.M.L → ∀ N, S.M.Filled N k → ∀ D : R.X →₀ ℕ, D.degree = k → ∃ c ∈ O,
      ∀ ψ ∈ S.M.ground S.W S.a D N, (1 / 16) * ‖ee S c‖ ^ 2 * ‖ψ‖ ^ 2 ≤ ‖S.W.a (ee S c) ψ‖ ^ 2 := by
  obtain ⟨L₁, hL₁, hnorm⟩ := ee_norm F2 KZ R A k
  obtain ⟨L₂, hr⟩ := rankStatement KZ R A k
  obtain ⟨C, L₃, hC, -, -, Hs⟩ := (occ_scalar F2 KZ k h).pos 0 1
  set Lb : ℝ := 1000 * ((R.g : ℝ) + k + 1) with hLb
  have hLb1 : 1 ≤ Lb := by
    rw [hLb]
    have : (0 : ℝ) ≤ R.g := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  refine ⟨max (max L₁ L₂) (max L₃ (max Lb (8000 * C))), fun S hS N hN D hD => ?_⟩
  have hS1 : L₁ ≤ S.M.L := ((le_max_left _ _).trans (le_max_left _ _)).trans hS
  have hS2 : L₂ ≤ S.M.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hS
  have hS3 : L₃ ≤ S.M.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hS
  have hS4 : Lb ≤ S.M.L := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hS
  have hS5 : 8000 * C ≤ S.M.L := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hS
  have hL := S.M.L_pos
  have hrk := hr S.M hS2 N hN S.F S.W S.a D hD
  obtain ⟨-, hnc⟩ := hnorm S hS1 N hN
  obtain ⟨g, g1, g2, g3⟩ := occ_eq S N D
  have hG : (0 : ℝ) < 3 ^ R.g := by positivity
  -- the integral of the mean occupation
  have hI : ∀ i, Integrable (fun c => ‖S.W.a (ee S c) (g i)‖ ^ 2) S.M.ν ∧
      ∫ c, ‖S.W.a (ee S c) (g i)‖ ^ 2 ∂S.M.ν = N := fun i => by
    have h1 := integral_occ S (ground_le_full S.W S.a D N (g2 i))
    rwa [g1.1 i, one_pow, mul_one] at h1
  have hoccI : Integrable (fun c => occ S N D c) S.M.ν := by
    simp_rw [(g3 _).2]
    exact (integrable_finsetSum _ fun i _ => (hI i).1).div_const _
  have hoccV : ∫ c, occ S N D c ∂S.M.ν = N := by
    simp_rw [(g3 _).2]
    rw [integral_div, integral_finsetSum _ fun i _ => (hI i).1]
    simp_rw [(hI _).2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hrk, nsmul_eq_mul]
    push_cast
    field_simp
  have hocc4 : ∀ c, occ S N D c ≤ 4 := fun c => by
    rw [(g3 c).2, div_le_iff₀ hG]
    have h1 : ∀ i, ‖S.W.a (ee S c) (g i)‖ ^ 2 ≤ 4 := fun i => by
      have h2 : ‖S.W.a (ee S c) (g i)‖ ≤ 2 := by
        refine ((S.W.a (ee S c)).le_opNorm _).trans ?_
        rw [g1.1 i, mul_one]
        exact (FockAlg.norm_a_le S.W _).trans (hnc c).2
      nlinarith [norm_nonneg (S.W.a (ee S c) (g i))]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hrk, nsmul_eq_mul]
    push_cast
    ring
  -- a point of large mean occupation
  obtain ⟨c, hcO, hc⟩ : ∃ c ∈ O, 63 / 1000 * ‖ee S c‖ ^ 2 < occ S N D c := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ c, occ S N D c ≤ 252 / 1000 + 4 * Oᶜ.indicator 1 c := fun c => by
      by_cases hc : c ∈ O
      · have h2 := hcon c hc
        have h3 := (hnc c).2
        have h4 : ‖ee S c‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (ee S c)]
        rw [indicator_of_notMem (by simpa using hc)]
        linarith
      · rw [indicator_of_mem (show c ∈ Oᶜ from hc)]
        have := hocc4 c
        simp only [Pi.one_apply]
        linarith
    have hOm : MeasurableSet Oᶜ := hO.measurableSet.compl
    have hii : Integrable (fun c => (4 : ℝ) * Oᶜ.indicator (1 : R.X → ℝ) c) S.M.ν :=
      ((integrable_const (1 : ℝ)).indicator hOm).const_mul 4
    have h2 := integral_mono hoccI ((integrable_const (252 / 1000 : ℝ)).add hii) h1
    rw [hoccV] at h2
    have h3 : ∫ c, ((fun _ : R.X => (252 / 1000 : ℝ)) + fun c => (4 : ℝ) * Oᶜ.indicator (1 : R.X → ℝ) c) c ∂S.M.ν =
        252 / 1000 * S.M.L ^ 2 + 4 * S.M.ν.real Oᶜ := by
      simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) hii, integral_const, SurfNet.mass_univ, integral_const_mul,
        integral_indicator_one hOm, smul_eq_mul]
      ring
    rw [h3] at h2
    have hAn : 0 ≤ A := by
      by_contra hA
      have hχ := holChart_chartAt (Classical.arbitrary R.X)
      have hz := mem_chart_target ℂ (Classical.arbitrary R.X)
      have h5 := (S.M.cmp _ hχ _ hz).1
      have h6 := R.h.pos _ hχ _ hz
      have h7 := S.M.h.pos _ hχ _ hz
      nlinarith
    have hfinR : R.area Oᶜ ≠ ⊤ := by
      have := R.h.finite_area R.isArea
      exact measure_ne_top _ _
    have h4 : S.M.ν.real Oᶜ ≤ S.M.L ^ 2 / (2 * Real.pi) * (1 / 8) := by
      have h5 : S.M.area.real Oᶜ ≤ A * R.area.real Oᶜ := by
        have h6 := area_le S.M hOm
        have h7 : (ENNReal.ofReal A * R.area Oᶜ).toReal = A * (R.area Oᶜ).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hAn]
        rw [Measure.real, Measure.real, ← h7]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinR) h6
      have h6 : S.M.ν.real Oᶜ = S.M.L ^ 2 / (2 * Real.pi) * S.M.area.real Oᶜ := by
        rw [Measure.real, S.M.ν_eq, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity), Measure.real]
      rw [h6]
      exact mul_le_mul_of_nonneg_left (h5.trans hO') (by positivity)
    have h5 : S.M.L ^ 2 / (2 * Real.pi) * (1 / 8) ≤ S.M.L ^ 2 * (1 / 50.24) := by
      have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : 0 < S.M.L ^ 2 := by positivity
      nlinarith
    have h6 : S.M.L ^ 2 = 3 * ((N : ℝ) + R.g - 1) + k := hN
    have h7 : Lb ≤ S.M.L ^ 2 := hS4.trans (by nlinarith)
    rw [hLb] at h7
    norm_num at h2 h5
    nlinarith
  refine ⟨c, hcO, fun ψ hψ => ?_⟩
  have h1 := Hs S hS3 N hN (D, c) hD
  rw [abs_of_nonneg (norm_nonneg _), pow_one] at h1
  set P := S.M.P S.W S.a D N with hP
  set o := occ S N D c with ho
  have hPψ : P ψ = ψ := P_eq_self S.W S.a hψ
  have h2 : ((‖S.W.a (ee S c) ψ‖ ^ 2 : ℝ) : ℂ) = ((o * ‖ψ‖ ^ 2 : ℝ) : ℂ) +
      ⟪ψ, (P * nn S c * P - (o : ℂ) • P) ψ⟫_ℂ := by
    have e1 : (P * nn S c * P - (o : ℂ) • P) ψ = P (nn S c ψ) - (o : ℂ) • ψ := by
      change P (nn S c (P ψ)) - (o : ℂ) • P ψ = _
      rw [hPψ]
    have e2 : ⟪ψ, P (nn S c ψ)⟫_ℂ = ⟪ψ, nn S c ψ⟫_ℂ := by
      have h3 : star P = P := (P_proj S.W S.a D N).isSelfAdjoint.star_eq
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, h3, hPψ]
    rw [e1, inner_sub_right, e2, inner_nn_self, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    simp only [coe_algebraMap]
    ring
  have h3 : ‖⟪ψ, (P * nn S c * P - (o : ℂ) • P) ψ⟫_ℂ‖ ≤ C / S.M.L * ‖ψ‖ ^ 2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖ψ‖ * ‖(P * nn S c * P - (o : ℂ) • P) ψ‖ ≤ ‖ψ‖ * (C / S.M.L * ‖ψ‖) := by
          gcongr
          exact ContinuousLinearMap.le_of_opNorm_le _ h1 ψ
      _ = _ := by ring
  have h4 := congrArg Complex.re h2
  rw [add_re, ofReal_re, ofReal_re] at h4
  have h5 := (abs_le.1 ((abs_re_le_norm _).trans h3)).1
  have h6 : C / S.M.L ≤ 1 / 8000 := by
    rw [div_le_iff₀ hL]; linarith
  have h7 : 1 / 4 ≤ ‖ee S c‖ ^ 2 := by nlinarith [(hnc c).1]
  have h8 : 0 ≤ ‖ψ‖ ^ 2 := by positivity
  have h9 : 1 / 16 * ‖ee S c‖ ^ 2 ≤ o - C / S.M.L := by linarith
  calc 1 / 16 * ‖ee S c‖ ^ 2 * ‖ψ‖ ^ 2 ≤ (o - C / S.M.L) * ‖ψ‖ ^ 2 := by gcongr
    _ ≤ _ := by rw [h4]; linarith

/-! ### Adding three remote pins -/

/-- From the sector with one electron less. -/
theorem Small.shift {k : ℕ} {ι : Type} {I : Sys R A → ℕ → Set ι} {q : Sys R A → ℕ → ι → ℝ}
    (h : Small R A (k + 3) I q) : Small R A k (fun S N => I S (N - 1)) fun S N i => q S (N - 1) i := by
  intro m
  obtain ⟨C, L₀, -, hL₀, hB, H⟩ := h.pos (3 * R.g + k) m
  refine ⟨C, L₀, fun S hS N hN i hi => ?_⟩
  have hN1 : 1 ≤ N := by
    by_contra h0
    have h1 : N = 0 := by omega
    have h2 : S.M.L ^ 2 = 3 * ((N : ℝ) + R.g - 1) + k := hN
    rw [h1] at h2
    have h3 : S.M.L ≤ S.M.L ^ 2 := by nlinarith [hL₀.trans hS]
    push_cast at h2
    linarith [hB.trans hS]
  obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN1
  refine H S hS N' ?_ i hi
  have e2 : S.M.L ^ 2 = 3 * (((N' + 1 : ℕ) : ℝ) + R.g - 1) + k := hN
  change S.M.L ^ 2 = 3 * ((N' : ℝ) + R.g - 1) + ((k + 3 : ℕ) : ℝ)
  rw [e2]
  push_cast
  ring

/-- Small discs have a small area. -/
theorem exists_small_disc {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {z₀ : ℂ} (hz₀ : z₀ ∈ χ.target)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (A : ℝ) : ∃ ε, 0 < ε ∧ ε ≤ ρ ∧ Metric.closedBall z₀ ε ⊆ χ.target ∧
      A * R.area.real (χ.symm '' Metric.closedBall z₀ ε) ≤ δ := by
  obtain ⟨ε₀, hε₀, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (χ.open_target.mem_nhds hz₀)
  have := R.h.finite_area R.isArea
  obtain ⟨D, hD⟩ := (isCompact_closedBall z₀ ε₀).exists_bound_of_continuousOn
    ((R.h.smooth χ hχ).continuousOn.mono hb)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD z₀ (Metric.mem_closedBall_self hε₀.le))
  -- the area of a disc
  have harea : ∀ ε, 0 < ε → ε ≤ ε₀ → R.area.real (χ.symm '' Metric.closedBall z₀ ε) ≤ D * (Real.pi * ε ^ 2) := by
    intro ε hε hεε
    have hsub : Metric.closedBall z₀ ε ⊆ χ.target := (Metric.closedBall_subset_closedBall hεε).trans hb
    have hcomp : IsCompact (χ.symm '' Metric.closedBall z₀ ε) :=
      (isCompact_closedBall z₀ ε).image_of_continuousOn (χ.continuousOn_symm.mono hsub)
    have hsrc : χ.symm '' Metric.closedBall z₀ ε ⊆ χ.source := by
      rintro _ ⟨z, hz, rfl⟩; exact χ.map_target (hsub hz)
    have h1 := area_chart R.isArea hχ hcomp.measurableSet hsrc
    have h2 : R.area (χ.symm '' Metric.closedBall z₀ ε) ≤ ENNReal.ofReal D * volume (Metric.closedBall z₀ ε) := by
      rw [h1]
      calc ∫⁻ z in χ.target, ENNReal.ofReal (R.h.dens χ z) *
            (χ.symm '' Metric.closedBall z₀ ε).indicator 1 (χ.symm z)
          ≤ ∫⁻ z in χ.target, (Metric.closedBall z₀ ε).indicator (fun _ => ENNReal.ofReal D) z := by
            refine setLIntegral_mono' χ.open_target.measurableSet fun z hz => ?_
            by_cases h3 : z ∈ Metric.closedBall z₀ ε
            · rw [indicator_of_mem h3, indicator_of_mem (show χ.symm z ∈ χ.symm '' Metric.closedBall z₀ ε from ⟨z, h3, rfl⟩),
                Pi.one_apply, mul_one]
              refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)
              exact hD z (Metric.closedBall_subset_closedBall hεε h3)
            · have h4 : χ.symm z ∉ χ.symm '' Metric.closedBall z₀ ε := by
                rintro ⟨w, hw, h5⟩
                have : w = z := by rw [← χ.right_inv (hsub hw), h5, χ.right_inv hz]
                exact h3 (this ▸ hw)
              rw [indicator_of_notMem h4, mul_zero]
              exact zero_le
        _ ≤ ∫⁻ z, (Metric.closedBall z₀ ε).indicator (fun _ => ENNReal.ofReal D) z :=
            setLIntegral_le_lintegral _ _
        _ = _ := by rw [lintegral_indicator_const measurableSet_closedBall]
    have h3 : volume (Metric.closedBall z₀ ε) = ENNReal.ofReal (Real.pi * ε ^ 2) := by
      rw [Complex.volume_closedBall, ENNReal.ofReal_mul Real.pi_pos.le, mul_comm, ENNReal.ofReal_pow hε.le]
      congr 1
      rw [ENNReal.ofReal, Real.toNNReal_of_nonneg Real.pi_pos.le]
      rfl
    rw [h3, ← ENNReal.ofReal_mul hD0] at h2
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  -- a small radius
  set ε := min (min ρ ε₀) (min 1 (δ / (|A| * D * Real.pi + 1))) with hεdef
  have hK : 0 < |A| * D * Real.pi + 1 := by positivity
  have hε : 0 < ε := lt_min (lt_min hρ hε₀) (lt_min one_pos (by positivity))
  have h1 : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_right _ _)
  have h2 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ε ≤ δ / (|A| * D * Real.pi + 1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, (min_le_left _ _).trans (min_le_left _ _), (Metric.closedBall_subset_closedBall h1).trans hb, ?_⟩
  have h4 := harea ε hε h1
  have h5 : 0 ≤ R.area.real (χ.symm '' Metric.closedBall z₀ ε) := measureReal_nonneg
  rw [le_div_iff₀ hK] at h3
  calc A * R.area.real (χ.symm '' Metric.closedBall z₀ ε) ≤ |A| * (D * (Real.pi * ε ^ 2)) :=
        mul_le_mul (le_abs_self A) h4 h5 (abs_nonneg A)
    _ ≤ |A| * D * Real.pi * ε := by
        have : ε ^ 2 ≤ ε := by nlinarith
        calc |A| * (D * (Real.pi * ε ^ 2)) = |A| * D * Real.pi * ε ^ 2 := by ring
          _ ≤ _ := by gcongr
    _ ≤ δ := by nlinarith

/-- **Three remote pins against one electron**, near one point. -/
theorem three_local (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (n : ℕ) (h : Protected R A (n + 1))
    (h' : Protected R A (n + 4)) {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {z₀ : ℂ}
    (hz₀ : z₀ ∈ χ.target) {ρ : ℝ} (hρ : 0 < ρ) : ∃ ε, 0 < ε ∧ Small R A (n + 1)
      (fun _ _ => {i : ℂ × (R.X →₀ ℕ) × (R.X →₀ ℕ) | i.1 ∈ Metric.closedBall z₀ ε ∧ i.2.1.degree = n ∧
        i.2.2.degree = 3 ∧ ∀ q ∈ i.2.2.support, q ∉ χ.symm '' Metric.ball z₀ ρ})
      fun S N i => pc S (N - 1) χ (i.2.1 + i.2.2) i.1 - pc S N χ i.2.1 i.1 := by
  obtain ⟨ε', hε', hε'ρ, hb, harea⟩ := exists_small_disc hχ hz₀ hρ (by norm_num : (0 : ℝ) < 1 / 8) A
  have hε : 0 < ε' / 2 := by positivity
  have hεε : ε' / 2 < ε' := by linarith
  refine ⟨ε' / 2, hε, ?_⟩
  have hcomp : IsCompact (χ.symm '' Metric.closedBall z₀ ε') :=
    (isCompact_closedBall z₀ ε').image_of_continuousOn (χ.continuousOn_symm.mono hb)
  obtain ⟨L₁, H1⟩ := exists_occ F2 KZ R A (n + 1) h (χ.symm '' Metric.closedBall z₀ ε')ᶜ hcomp.isClosed.isOpen_compl
    (by rwa [compl_compl])
  have H2 := contraction_small F2 KZ n h hχ hε hεε hb
  have H3 := (pins_remote F2 KZ (n + 3) h' hχ hε hεε hb 3).shift (k := n + 1)
  intro m
  obtain ⟨C₂, L₂, -, -, hB₂, H2⟩ := H2.pos L₁ m
  obtain ⟨C₃, L₃, -, -, hB₃, H3⟩ := H3.pos L₂ m
  refine ⟨C₃ + C₂, L₃, fun S hS N hN i hi => ?_⟩
  obtain ⟨hζ, hB, hP, hsupp⟩ := hi
  have hbb : χ.symm '' Metric.ball z₀ ε' ⊆ χ.symm '' Metric.ball z₀ ρ := image_mono (Metric.ball_subset_ball hε'ρ)
  obtain ⟨c, hcO, hc⟩ := H1 S (hB₂.trans (hB₃.trans hS)) N hN (Finsupp.single (χ.symm z₀) 1 + i.2.1) (by
    rw [map_add, Finsupp.degree_single, hB, add_comm])
  have hcb : c ∉ χ.symm '' Metric.ball z₀ ε' := fun h => hcO (image_mono Metric.ball_subset_closedBall h)
  have a2 := H2 S (hB₃.trans hS) N hN (i.1, i.2.1, c)
    ⟨hζ, hB, hcb, z₀, Metric.mem_closedBall_self hε.le, hc⟩
  have a3 := H3 S hS N hN ((i.2.2, Finsupp.single c 3), (i.1, i.2.1)) ⟨hP, by simp, fun q hq h => hsupp q hq (hbb h),
    fun q hq h => by
      have : q = c := by simpa using Finsupp.support_single_subset hq
      exact hcb (this ▸ h), hζ, by
      change 3 + i.2.1.degree = n + 3
      omega⟩
  simp only [add_comm i.2.2 i.2.1, add_comm (Finsupp.single c 3) i.2.1] at a3
  have e1 : pc S (N - 1) χ (i.2.1 + i.2.2) i.1 - pc S N χ i.2.1 i.1 =
      (pc S (N - 1) χ (i.2.1 + i.2.2) i.1 - pc S (N - 1) χ (i.2.1 + Finsupp.single c 3) i.1) +
        (pc S (N - 1) χ (i.2.1 + Finsupp.single c 3) i.1 - pc S N χ i.2.1 i.1) := by ring
  change |pc S (N - 1) χ (i.2.1 + i.2.2) i.1 - pc S N χ i.2.1 i.1| ≤ _
  rw [e1, add_div]
  exact (abs_add_le _ _).trans (add_le_add a3 a2)

/-- **Three remote pins against one electron.** -/
theorem three_remote (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (n : ℕ) (h : Protected R A (n + 1))
    (h' : Protected R A (n + 4)) {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {K : Set ℂ}
    (hK : IsCompact K) (hKχ : K ⊆ χ.target) {T : Set R.X} (hT : IsClosed T) (hd : Disjoint (χ.symm '' K) T) :
    Small R A (n + 1) (fun _ _ => {i : ℂ × (R.X →₀ ℕ) × (R.X →₀ ℕ) | i.1 ∈ K ∧ i.2.1.degree = n ∧
        i.2.2.degree = 3 ∧ ∀ q ∈ i.2.2.support, q ∈ T})
      fun S N i => pc S (N - 1) χ (i.2.1 + i.2.2) i.1 - pc S N χ i.2.1 i.1 := by
  refine Small.compact (I := fun _ _ => {i : (R.X →₀ ℕ) × (R.X →₀ ℕ) | i.1.degree = n ∧ i.2.degree = 3 ∧
    ∀ q ∈ i.2.support, q ∈ T}) hK fun z₀ hz₀ => ?_
  have hO : IsOpen (χ.target ∩ χ.symm ⁻¹' Tᶜ) := χ.symm.isOpen_inter_preimage hT.isOpen_compl
  obtain ⟨ρ, hρ, hρb⟩ := Metric.isOpen_iff.1 hO z₀ ⟨hKχ hz₀, fun h => Set.disjoint_left.1 hd ⟨z₀, hz₀, rfl⟩ h⟩
  obtain ⟨ε, hε, H⟩ := three_local F2 KZ n h h' hχ (hKχ hz₀) hρ
  refine ⟨Metric.closedBall z₀ ε, Metric.closedBall_mem_nhds z₀ hε, H.mono fun S N i hi => ?_⟩
  refine ⟨hi.1, hi.2.1, hi.2.2.1, ?_⟩
  rintro q hq ⟨z, hz, rfl⟩
  exact (hρb hz).2 (hi.2.2.2 _ hq)

/-- **Remote pins**, for a compact set of a chart. -/
theorem pins_remote' (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (n : ℕ) (h : Protected R A (n + 1))
    {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {K : Set ℂ}
    (hK : IsCompact K) (hKχ : K ⊆ χ.target) {T : Set R.X} (hT : IsClosed T) (hd : Disjoint (χ.symm '' K) T) (l : ℕ) :
    Small R A (n + 1) (fun _ _ => {i : ℂ × ((R.X →₀ ℕ) × (R.X →₀ ℕ)) × (R.X →₀ ℕ) | i.1 ∈ K ∧
        i.2.1.1.degree = l ∧ i.2.1.2.degree = l ∧ (∀ q ∈ i.2.1.1.support, q ∈ T) ∧
        (∀ q ∈ i.2.1.2.support, q ∈ T) ∧ l + i.2.2.degree = n})
      fun S N i => pc S N χ (i.2.1.1 + i.2.2) i.1 - pc S N χ (i.2.1.2 + i.2.2) i.1 := by
  refine Small.compact (I := fun _ _ => {i : ((R.X →₀ ℕ) × (R.X →₀ ℕ)) × (R.X →₀ ℕ) | i.1.1.degree = l ∧
    i.1.2.degree = l ∧ (∀ q ∈ i.1.1.support, q ∈ T) ∧ (∀ q ∈ i.1.2.support, q ∈ T) ∧ l + i.2.degree = n}) hK
    fun z₀ hz₀ => ?_
  have hO : IsOpen (χ.target ∩ χ.symm ⁻¹' Tᶜ) := χ.symm.isOpen_inter_preimage hT.isOpen_compl
  obtain ⟨ρ, hρ, hρb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds
    ⟨hKχ hz₀, fun h => Set.disjoint_left.1 hd ⟨z₀, hz₀, rfl⟩ h⟩)
  have H := pins_remote F2 KZ n h hχ (z₀ := z₀) (by positivity : 0 < ρ / 2) (by linarith : ρ / 2 < ρ)
    (hρb.trans inter_subset_left) l
  refine ⟨Metric.closedBall z₀ (ρ / 2), Metric.closedBall_mem_nhds z₀ (by positivity), ?_⟩
  refine H.of_le (fun S N i => (i.2.1, (i.1, i.2.2))) 0 fun S _ N _ i hi => ⟨?_, le_rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hi
  refine ⟨h2, h3, ?_, ?_, h1, h6⟩
  · rintro q hq ⟨z, hz, rfl⟩
    exact (hρb (Metric.ball_subset_closedBall hz)).2 (h4 _ hq)
  · rintro q hq ⟨z, hz, rfl⟩
    exact (hρb (Metric.ball_subset_closedBall hz)).2 (h5 _ hq)

end Mass

namespace Mass

/-! ### Integrals over the surface in charts -/

section integrals

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] [BorelSpace X]
  {h : SurfMetric X} {μ : Measure X}

/-- An integral over the surface of a function that is supported in the domain of a chart. -/
theorem integral_chart (hμ : h.IsArea μ) {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) {g : X → ℝ}
    (hg : ∀ x ∉ χ.source, g x = 0) {G : ℂ → ℝ} (hG : Integrable G)
    (hG0 : ∀ z ∉ χ.target, G z = 0) (hgG : ∀ z ∈ χ.target, G z = h.dens χ z * g (χ.symm z)) :
    Integrable g μ ∧ ∫ x, g x ∂μ = ∫ z, G z := by
  have hs : MeasurableSet χ.source := χ.open_source.measurableSet
  have ht : MeasurableSet χ.target := χ.open_target.measurableSet
  have hcm : AEMeasurable χ (μ.restrict χ.source) := χ.continuousOn.aemeasurable hs
  have hd : AEMeasurable (fun z => ENNReal.ofReal (h.dens χ z)) (volume.restrict χ.target) :=
    ((h.smooth χ hχ).continuousOn.aemeasurable ht).ennreal_ofReal
  have hlt : ∀ᵐ z ∂(volume.restrict χ.target), ENNReal.ofReal (h.dens χ z) < ⊤ :=
    Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top
  have hmap := hμ χ hχ
  set k : ℂ → ℝ := fun z => g (χ.symm z) with hk
  have e1 : ∀ z ∈ χ.target, (ENNReal.ofReal (h.dens χ z)).toReal • k z = G z := fun z hz => by
    rw [ENNReal.toReal_ofReal (h.pos χ hχ z hz).le, smul_eq_mul, hgG z hz]
  have i1 : Integrable (fun z => (ENNReal.ofReal (h.dens χ z)).toReal • k z) (volume.restrict χ.target) :=
    (hG.restrict (s := χ.target)).congr ((ae_restrict_iff' ht).2 (Filter.Eventually.of_forall fun z hz => (e1 z hz).symm))
  have i2 : Integrable k ((volume.restrict χ.target).withDensity fun z => ENNReal.ofReal (h.dens χ z)) :=
    (integrable_withDensity_iff_integrable_smul₀' hd hlt).2 i1
  rw [← hmap] at i2
  have i3 : Integrable (k ∘ χ) (μ.restrict χ.source) := (integrable_map_measure i2.aestronglyMeasurable hcm).1 i2
  have e2 : ∀ x ∈ χ.source, (k ∘ χ) x = g x := fun x hx => by simp only [hk, Function.comp_apply, χ.left_inv hx]
  have i4 : IntegrableOn g χ.source μ :=
    i3.congr ((ae_restrict_iff' hs).2 (Filter.Eventually.of_forall fun x hx => e2 x hx))
  have hsupp : Function.support g ⊆ χ.source := fun x hx => by
    by_contra hx'
    exact hx (hg x hx')
  refine ⟨(integrableOn_iff_integrable_of_support_subset hsupp).1 i4, ?_⟩
  calc ∫ x, g x ∂μ = ∫ x in χ.source, g x ∂μ := (setIntegral_eq_integral_of_forall_compl_eq_zero hg).symm
    _ = ∫ x in χ.source, k (χ x) ∂μ := setIntegral_congr_fun hs fun x hx => (e2 x hx).symm
    _ = ∫ z, k z ∂((μ.restrict χ.source).map χ) := (integral_map hcm i2.aestronglyMeasurable).symm
    _ = ∫ z in χ.target, (ENNReal.ofReal (h.dens χ z)).toReal • k z := by
        rw [hmap, integral_withDensity_eq_integral_toReal_smul₀ hd hlt]
    _ = ∫ z in χ.target, G z := setIntegral_congr_fun ht fun z hz => e1 z hz
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hG0

end integrals

/-! ### A partition of unity -/

section partition

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X]

/-- Finitely many functions with the sum one, each with a compact support in the image of a chart. -/
theorem exists_partition : ∃ (t : Finset X) (ch : X → OpenPartialHomeomorph X ℂ) (η : X → ℂ → ℝ),
    (∀ p, HolChart (ch p)) ∧ (∀ p, ContDiff ℝ ∞ (η p)) ∧ (∀ p, HasCompactSupport (η p)) ∧
    (∀ p, tsupport (η p) ⊆ (ch p).target) ∧ ∀ x, ∑ p ∈ t, ext (ch p) (η p) x = 1 := by
  classical
  have hr : ∀ p : X, ∃ r > 0, Metric.closedBall (chartAt ℂ p p) r ⊆ (chartAt ℂ p).target := fun p =>
    Metric.nhds_basis_closedBall.mem_iff.1 ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))
  choose r hr0 hrt using hr
  let b : ∀ p : X, ContDiffBump (chartAt ℂ p p) := fun p => ⟨r p / 2, r p, by have := hr0 p; positivity, by
    have := hr0 p; linarith⟩
  have hbs : ∀ p, tsupport (b p) ⊆ (chartAt ℂ p).target := fun p => by
    rw [(b p).tsupport_eq]; exact hrt p
  have hb0 : ∀ p, ∀ z ∉ Metric.closedBall (chartAt ℂ p p) (r p), b p z = 0 := fun p z hz => by
    refine image_eq_zero_of_notMem_tsupport ?_
    rw [(b p).tsupport_eq]; exact hz
  have hsm : ∀ p, SmoothFun (ext (chartAt ℂ p) (b p)) := fun p =>
    ext_smooth (holChart_chartAt p) (b p).contDiff (isCompact_closedBall _ _) (hrt p) (hb0 p)
  have hnn : ∀ p x, 0 ≤ ext (chartAt ℂ p) (b p) x := fun p x => by
    unfold LaughlinSurface.ext; split_ifs
    · exact (b p).nonneg
    · exact le_rfl
  let U : X → Set X := fun p => (chartAt ℂ p).source ∩ (chartAt ℂ p) ⁻¹' Metric.ball (chartAt ℂ p p) (r p)
  have hU : ∀ p, U p ∈ 𝓝 p := fun p => ((chartAt ℂ p).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
    ⟨mem_chart_source ℂ p, Metric.mem_ball_self (hr0 p)⟩
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  set s : X → ℝ := fun x => ∑ p ∈ t, ext (chartAt ℂ p) (b p) x with hs
  have hspos : ∀ x, 0 < s x := fun x => by
    have h1 : x ∈ ⋃ p ∈ t, U p := ht ▸ mem_univ x
    obtain ⟨p, hp, h2⟩ := mem_iUnion₂.1 h1
    have h3 : 0 < ext (chartAt ℂ p) (b p) x := by
      rw [ext_of_mem _ h2.1]
      exact (b p).pos_of_mem_ball h2.2
    exact h3.trans_le (Finset.single_le_sum (f := fun p => ext (chartAt ℂ p) (b p) x) (fun p _ => hnn p x) hp)
  have hssm : SmoothFun s := fun c hc => by
    have : (fun z => s (c.symm z)) = fun z => ∑ p ∈ t, ext (chartAt ℂ p) (b p) (c.symm z) := rfl
    rw [this]
    exact ContDiffOn.sum fun p _ => hsm p c hc
  -- the quotients
  let η : X → ℂ → ℝ := fun p z => b p z * (s ((chartAt ℂ p).symm z))⁻¹
  have hηs : ∀ p, tsupport (η p) ⊆ tsupport (b p) := fun p => closure_mono fun z hz => by
    intro h0
    exact hz (by simp only [η, h0, zero_mul])
  refine ⟨t, fun p => chartAt ℂ p, η, fun p => holChart_chartAt p, fun p => ?_, fun p => ?_, fun p => ?_, fun x => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport (η p)
    swap
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport (η p)).isOpen_compl.mem_nhds hz] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hzt := hbs p (hηs p hz)
    exact (b p).contDiff.contDiffAt.mul ((hssm.contDiffAt (holChart_chartAt p) hzt).inv (hspos _).ne')
  · exact (b p).hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (hηs p)
  · exact (hηs p).trans (hbs p)
  · have h1 : ∀ p, ext (chartAt ℂ p) (η p) x = ext (chartAt ℂ p) (b p) x * (s x)⁻¹ := fun p => by
      by_cases hx : x ∈ (chartAt ℂ p).source
      · rw [ext_of_mem _ hx, ext_of_mem _ hx]
        simp only [η, (chartAt ℂ p).left_inv hx]
      · unfold LaughlinSurface.ext
        rw [ite_eq_right hx, ite_eq_right hx, zero_mul]
    simp only [h1]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ (hspos x).ne'

end partition

/-! ### The curvature in two charts -/

section change

variable {R : RefSurface} {A : ℝ}

/-- The curvature is a two-form on the surface. -/
theorem pc_change {S : Sys R A} {N : ℕ} {χ χ' : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ)
    (hχ' : HolChart χ') {Z : R.X →₀ ℕ} (hs : ContDiffOn ℝ ∞ (fam S.W S.a N χ' Z) χ'.target) {x : R.X}
    (hx : x ∈ χ.source) (hx' : x ∈ χ'.source) :
    pc S N χ Z (χ x) = pc S N χ' Z (χ' x) * ‖deriv (fun z => χ' (χ.symm z)) (χ x)‖ ^ 2 := by
  have han := trans_analyticAt hχ hχ' hx hx'
  set φ : ℂ → ℂ := fun z => χ' (χ.symm z) with hφ
  have hφx : φ (χ x) = χ' x := by simp only [hφ, χ.left_inv hx]
  set d := deriv φ (χ x) with hd
  have hdφ : HasFDerivAt φ ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ) (χ x) :=
    han.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hev : fam S.W S.a N χ Z =ᶠ[𝓝 (χ x)] fun z => fam S.W S.a N χ' Z (φ z) := by
    have h1 : ContinuousAt χ.symm (χ x) := χ.continuousAt_symm (χ.map_source hx)
    have h2 : χ'.source ∈ 𝓝 (χ.symm (χ x)) := by rw [χ.left_inv hx]; exact χ'.open_source.mem_nhds hx'
    filter_upwards [h1 h2] with z hz
    have h3 : χ'.symm (φ z) = χ.symm z := χ'.left_inv hz
    unfold fam
    rw [h3]
  have hd' : DifferentiableAt ℝ (fam S.W S.a N χ' Z) (φ (χ x)) := by
    rw [hφx]
    exact (hs.contDiffAt (χ'.open_target.mem_nhds (χ'.map_source hx'))).differentiableAt (by simp)
  have h1 := chern_change hd' hdφ 1 I
  have e1 : ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ) (1 : ℂ) = d := by simp
  have e2 : ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ) I = d * I := by simp [mul_comm]
  rw [e1, e2, chern_rotate, hφx, ← chern_congr hev] at h1
  have h2 : S.M.pinCurv S.W N S.a (3 ^ R.g) χ Z (χ x) =
      (S.M.tr S.W S.a (Finsupp.single (χ.symm (χ x)) 1 + Z) N (chern (fam S.W S.a N χ Z) (χ x) 1 I)).re /
        ((3 ^ R.g : ℕ) : ℝ) := rfl
  have h3 : S.M.pinCurv S.W N S.a (3 ^ R.g) χ' Z (χ' x) =
      (S.M.tr S.W S.a (Finsupp.single (χ'.symm (χ' x)) 1 + Z) N (chern (fam S.W S.a N χ' Z) (χ' x) 1 I)).re /
        ((3 ^ R.g : ℕ) : ℝ) := rfl
  obtain ⟨g, -, -, ht⟩ := exists_ground_basis S N (Finsupp.single x 1 + Z)
  rw [pc, pc, h2, h3, h1, χ.left_inv hx, χ'.left_inv hx', ht, ht]
  simp only [smul_apply, inner_smul_right, ← Finset.mul_sum]
  rw [re_ofReal_mul]
  ring

end change

end Mass

namespace Mass

variable {R : RefSurface} {A : ℝ}

/-! ### The occupation is invertible away from the removed electron -/

theorem cmp_isUnit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] {P T : E →L[ℂ] E} (hP : IsStarProjection P)
    (h : ∀ y, P y = y → T y = 0 → y = 0) : IsUnit (cmp P (star T * T)) := by
  refine isUnit_of_injective fun x hx => ?_
  have pp : P * P = P := hP.isIdempotentElem.eq
  have ps : star P = P := hP.isSelfAdjoint.star_eq
  have qs : star (1 - P) = 1 - P := hP.one_sub.isSelfAdjoint.star_eq
  have qq : (1 - P) * (1 - P) = 1 - P := hP.one_sub.isIdempotentElem.eq
  have key : ∀ (X : E →L[ℂ] E), ⟪x, (star X * X) x⟫_ℂ = ((‖X x‖ ^ 2 : ℝ) : ℂ) := fun X => by
    change ⟪x, star X (X x)⟫_ℂ = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have e1 : cmp P (star T * T) = star (T * P) * (T * P) + star (1 - P) * (1 - P) := by
    rw [cmp, star_sandwich T hP, qs, qq]
  have h2 : ⟪x, cmp P (star T * T) x⟫_ℂ = 0 := by rw [hx, inner_zero_right]
  rw [e1, add_apply, inner_add_right, key, key] at h2
  have h3 : ‖(T * P) x‖ ^ 2 + ‖(1 - P) x‖ ^ 2 = 0 := by exact_mod_cast h2
  have h4 : (T * P) x = 0 := by
    have : ‖(T * P) x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖(T * P) x‖, sq_nonneg ‖(1 - P) x‖]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have h5 : P x = x := by
    have h6 : ‖(1 - P) x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖(T * P) x‖, sq_nonneg ‖(1 - P) x‖]
    have h7 : (1 - P) x = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6)
    have h8 : x - P x = 0 := h7
    exact (sub_eq_zero.1 h8).symm
  refine h x h5 ?_
  have h9 : T (P x) = 0 := h4
  rwa [h5] at h9

section fixed

variable {S : Sys R A} {N : ℕ}

theorem PP_fix {D : R.X →₀ ℕ} {y : VV S N} (h : PP S N D y = y) : jj S N y ∈ S.M.ground S.W S.a D (N + 1) := by
  have h1 : pj (jj S N) (S.M.P S.W S.a D (N + 1) (jj S N y)) = jj S N y := congrArg (jj S N) h
  have h2 : pj (jj S N) (S.M.P S.W S.a D (N + 1) (jj S N y)) = S.M.P S.W S.a D (N + 1) (jj S N y) :=
    congrArg (fun X : S.F →L[ℂ] S.F => X (jj S N y)) (absorb₁ S N D).1
  rw [← h1, h2]
  exact P_mem S.W S.a D (N + 1) _

theorem TT_zero {c : R.X} {y : VV S N} (hy : jj S N y ∈ full S.W S.a (N + 1)) (h : TT S N c y = 0) :
    S.W.a (ee S c) (jj S N y) = 0 := by
  have h1 : pj (jj S N) (S.W.a (ee S c) (jj S N y)) = 0 := by
    have : jj S N (TT S N c y) = 0 := by rw [h, map_zero]
    exact this
  rwa [pj_of_mem (jj S N) (jj_le₂ S N (a_mem_full S.W S.a (ee S c) hy))] at h1

/-- One annihilator at a point, in a trivialization. -/
theorem a_ee_zero_iff (B : Bas S.M S.a) {i : S.M.E.ι} {c : R.X} (hc : c ∈ (S.M.E.chart i).source) (ψ : S.F) :
    S.W.a (ee S c) ψ = 0 ↔ S.W.a (B.ev i c) ψ = 0 := by
  have h1 : S.W.a (ee S c) = frm S.M i c • S.W.a (B.ev i c) := by
    rw [B.eval_eq hc (ee_spec S c), LinearMap.map_smulₛₗ, conj_conj]
  rw [h1, smul_apply, smul_eq_zero]
  exact ⟨fun h => h.resolve_left (frm_ne hc), Or.inr⟩

/-- The occupation at `c` is invertible on the ground space with a pin at another point. -/
theorem occ_isUnit {k : ℕ} (hnone : ∀ D : R.X →₀ ℕ, D.degree = k + 2 → S.M.ground S.W S.a D (N + 1) = ⊥)
    {Z : R.X →₀ ℕ} (hZ : Z.degree = k) {c x : R.X} (hZc : Z c = 0) (hxc : x ≠ c) :
    IsUnit (cmp (PP S N (Finsupp.single x 1 + Z)) (star (TT S N c) * TT S N c)) := by
  obtain ⟨B⟩ := exists_bas S.M S.a
  have hci := S.M.E.idx_mem c
  refine cmp_isUnit (PP_proj S N _) fun y h1 h2 => ?_
  have h3 := PP_fix h1
  have h4 := (a_ee_zero_iff B hci _).1 (TT_zero (ground_le_full S.W S.a _ _ h3) h2)
  have h5 : (Finsupp.single x 1 + Z : R.X →₀ ℕ) c = 0 := by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hxc.symm, hZc]
  have h6 := (ground_add_one S.W B hci h5 (N + 1) _).2 ⟨h3, h4⟩
  rw [hnone _ (by rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single, hZ]; omega),
    Submodule.mem_bot] at h6
  exact (jj S N).injective (h6.trans (map_zero _).symm)

/-- **The simple zero**: at the point `c` itself the annihilator vanishes on the ground space, and the
derivatives of the sections are not annihilated. -/
theorem simple_zero {k : ℕ} (hnone : ∀ D : R.X →₀ ℕ, D.degree = k + 2 → S.M.ground S.W S.a D (N + 1) = ⊥)
    {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {Z : R.X →₀ ℕ} (hZ : Z.degree = k) {c : R.X}
    (hZc : Z c = 0) (hc : c ∈ χ.source) :
    TT S N c * red (jj S N) (fam S.W S.a (N + 1) χ Z) (χ c) = 0 ∧
    ∀ ψ : ℂ → VV S N, DifferentiableAt ℂ ψ (χ c) →
      (∀ᶠ ζ in 𝓝 (χ c), red (jj S N) (fam S.W S.a (N + 1) χ Z) ζ (ψ ζ) = ψ ζ) →
      TT S N c (deriv ψ (χ c)) = 0 → ψ (χ c) = 0 := by
  obtain ⟨B⟩ := exists_bas S.M S.a
  set i := S.M.E.idx c with hi
  have hci : c ∈ (S.M.E.chart i).source := S.M.E.idx_mem c
  have hcc : χ.symm (χ c) = c := χ.left_inv hc
  constructor
  · have h1 : TT S N c * red (jj S N) (fam S.W S.a (N + 1) χ Z) (χ c) =
        cV (jj S N) (S.W.a (ee S c) * S.M.P S.W S.a (Finsupp.single (χ.symm (χ c)) 1 + Z) (N + 1)) :=
      TT_PP S N _ c
    have h2 : S.W.a (ee S c) * S.M.P S.W S.a (Finsupp.single (χ.symm (χ c)) 1 + Z) (N + 1) = 0 := by
      ext ψ
      have h3 := P_mem S.W S.a (Finsupp.single (χ.symm (χ c)) 1 + Z) (N + 1) ψ
      rw [hcc] at h3
      have h4 := ((ground_add_one S.W B hci hZc (N + 1) _).1 h3).2
      have h5 := (a_ee_zero_iff B hci _).2 h4
      rw [hcc]
      exact h5
    rw [h1, h2, map_zero]
  · intro ψ hψ hev hT
    set J : VV S N →L[ℂ] S.F := (jj S N).toContinuousLinearMap with hJ
    set f : ℂ → S.F := fun ζ => J (ψ ζ) with hf
    set f' : S.F := J (deriv ψ (χ c)) with hf'
    have hfd : HasDerivAt f f' (χ c) := J.hasFDerivAt.comp_hasDerivAt (χ c) hψ.hasDerivAt
    -- the values of the section
    have hcs : ContinuousAt χ.symm (χ c) := χ.continuousAt_symm (χ.map_source hc)
    have hnear : ∀ᶠ ζ in 𝓝 (χ c), χ.symm ζ ∈ (S.M.E.chart i).source ∧ Z (χ.symm ζ) = 0 := by
      have h1 : (S.M.E.chart i).source ∈ 𝓝 (χ.symm (χ c)) := by
        rw [hcc]; exact (S.M.E.chart i).open_source.mem_nhds hci
      have h2 : ((Z.support : Set R.X))ᶜ ∈ 𝓝 (χ.symm (χ c)) := by
        rw [hcc]
        refine Z.support.finite_toSet.isClosed.isOpen_compl.mem_nhds ?_
        simpa using hZc
      filter_upwards [hcs h1, hcs h2] with ζ e1 e2
      exact ⟨e1, by simpa using e2⟩
    have hmem : ∀ᶠ ζ in 𝓝 (χ c), f ζ ∈ S.M.ground S.W S.a (Finsupp.single (χ.symm ζ) 1 + Z) (N + 1) := by
      filter_upwards [hev] with ζ hζ using PP_fix hζ
    have hzero : ∀ᶠ ζ in 𝓝 (χ c), f ζ ∈ S.M.ground S.W S.a Z (N + 1) ∧ S.W.a (B.ev i (χ.symm ζ)) (f ζ) = 0 := by
      filter_upwards [hmem, hnear] with ζ h1 h2
      exact (ground_add_one S.W B h2.1 h2.2 (N + 1) _).1 h1
    -- the derivative stays in the larger ground space
    have hf'Z : f' ∈ S.M.ground S.W S.a Z (N + 1) := by
      set Q := S.M.P S.W S.a Z (N + 1) with hQ
      have h1 : HasDerivAt (fun ζ => Q (f ζ)) (Q f') (χ c) := Q.hasFDerivAt.comp_hasDerivAt (χ c) hfd
      have h2 : (fun ζ => Q (f ζ)) =ᶠ[𝓝 (χ c)] f := by
        filter_upwards [hzero] with ζ hζ using P_eq_self S.W S.a hζ.1
      have h3 : Q f' = f' := h1.unique (hfd.congr_of_eventuallyEq h2)
      rw [← h3]
      exact P_mem S.W S.a Z (N + 1) _
    have hf'0 : S.W.a (B.ev i c) f' = 0 :=
      (a_ee_zero_iff B hci _).1 (TT_zero (ground_le_full S.W S.a Z (N + 1) hf'Z) hT)
    -- the product rule
    set g : Fin B.n → S.F := fun l => S.W.a (B.e l) (f (χ c)) with hg
    set s : Fin B.n → ℂ → ℂ := fun l z => B.S l i (χ.symm z) with hs
    have hsd : ∀ l, DifferentiableAt ℝ (s l) (χ c) := fun l =>
      (twisted_chart S.a (B.rep l).1 hχ hc hci).1.differentiableAt (by simp)
    have hprod : ∀ v : ℂ, ∑ l, fderiv ℝ (s l) (χ c) v • g l = 0 := by
      intro v
      have hfr : HasFDerivAt f ((ContinuousLinearMap.toSpanSingleton ℂ f').restrictScalars ℝ) (χ c) :=
        hfd.hasFDerivAt.restrictScalars ℝ
      have h1 : ∀ l, HasFDerivAt (fun ζ => s l ζ • S.W.a (B.e l) (f ζ))
          (s l (χ c) • (((S.W.a (B.e l)).restrictScalars ℝ).comp
            ((ContinuousLinearMap.toSpanSingleton ℂ f').restrictScalars ℝ)) +
            (fderiv ℝ (s l) (χ c)).smulRight (S.W.a (B.e l) (f (χ c)))) (χ c) := fun l =>
        (hsd l).hasFDerivAt.smul (((S.W.a (B.e l)).restrictScalars ℝ).hasFDerivAt.comp (χ c) hfr)
      have h2 := HasFDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) => h1 l
      have h3 : (fun ζ => ∑ l, s l ζ • S.W.a (B.e l) (f ζ)) =ᶠ[𝓝 (χ c)] fun _ => 0 := by
        filter_upwards [hzero] with ζ hζ
        have h4 := hζ.2
        rw [Bas.ev, a_vec, sum_apply] at h4
        exact h4
      have h5 := (h2.congr_of_eventuallyEq h3.symm).unique (hasFDerivAt_const (0 : S.F) (χ c))
      have h6 := congrArg (fun X : ℂ →L[ℝ] S.F => X v) h5
      simp only [sum_apply, add_apply, zero_apply, Finset.sum_add_distrib] at h6
      have h7 : ∑ l, (s l (χ c) • (((S.W.a (B.e l)).restrictScalars ℝ).comp
          ((ContinuousLinearMap.toSpanSingleton ℂ f').restrictScalars ℝ))) v = v • S.W.a (B.ev i c) f' := by
        rw [Bas.ev, a_vec, sum_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        change s l (χ c) • S.W.a (B.e l) (v • f') = v • (B.S l i c • S.W.a (B.e l) f')
        rw [map_smul, smul_comm]
        simp only [hs, hcc]
      rw [h7, hf'0, smul_zero, zero_add] at h6
      exact h6
    -- the derivative of the evaluation vanishes
    have hdc : ∑ l, dC (s l) (χ c) • g l = 0 := by
      have h1 : ∀ l, dC (s l) (χ c) • g l = (1 / 2 : ℂ) • (fderiv ℝ (s l) (χ c) 1 • g l) -
          (1 / 2 * I : ℂ) • (fderiv ℝ (s l) (χ c) I • g l) := fun l => by
        rw [dC, smul_smul, smul_smul, ← sub_smul]
        congr 1
        ring
      simp only [h1, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rw [hprod, hprod, smul_zero, smul_zero, sub_zero]
    set c' := S.M.E.chart i with hc'
    have hcc' : HolChart c' := S.M.E.chart_hol i
    have han := trans_analyticAt hχ hcc' hc hci
    have hne := deriv_trans_ne R.h hχ hcc' hc hci
    have hdl : ∀ l, dC (s l) (χ c) = deriv (fun z => c' (χ.symm z)) (χ c) *
        dC (fun z => B.S l i (c'.symm z)) (c' c) := fun l => by
      have e : c' (χ.symm (χ c)) = c' c := by rw [hcc]
      have hF : DifferentiableAt ℝ (fun w => B.S l i (c'.symm w)) (c' (χ.symm (χ c))) := by
        rw [e]; exact (B.rep l).1.1.differentiableAt i hci
      have hev' : s l =ᶠ[𝓝 (χ c)] fun z => (fun w => B.S l i (c'.symm w)) (c' (χ.symm z)) := by
        filter_upwards [hnear] with z hz
        simp only [hs, c'.left_inv hz.1]
      rw [dC_congr hev', dC_comp_hol (F := fun w => B.S l i (c'.symm w)) (φ := fun z => c' (χ.symm z)) hF
        han.differentiableAt, e]
    have hdv : S.W.a (B.dv i c) (f (χ c)) = 0 := by
      rw [Bas.dv, a_vec, sum_apply]
      have h1 : deriv (fun z => c' (χ.symm z)) (χ c) •
          ∑ l, (dC (fun z => B.S l i (c'.symm z)) (c' c) • S.W.a (B.e l)) (f (χ c)) = 0 := by
        rw [← hdc, Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hdl l, smul_apply, smul_smul]
      exact (smul_eq_zero.1 h1).resolve_left hne
    have h1 : f (χ c) ∈ S.M.ground S.W S.a (Finsupp.single c 1 + Z) (N + 1) := by
      have := hmem.self_of_nhds
      rwa [hcc] at this
    have h2 := (ground_add_two S.W B hci hZc (N + 1) _).2 ⟨h1, hdv⟩
    rw [hnone _ (by rw [map_add, Finsupp.degree_single, hZ, add_comm]), Submodule.mem_bot] at h2
    exact (jj S N).injective (h2.trans (map_zero _).symm)

/-! ### The local count -/

/-- What is needed of one system. -/
structure Good (S : Sys R A) (N k : ℕ) (Z : R.X →₀ ℕ) (c : R.X) : Prop where
  hZ : Z.degree = k
  hZc : Z c = 0
  hs : ∀ χ, HolChart χ → ContDiffOn ℝ ∞ (fam S.W S.a (N + 1) χ Z) χ.target
  hs' : ∀ χ, HolChart χ → ContDiffOn ℝ ∞ (fam S.W S.a N χ (Z + Finsupp.single c 3)) χ.target
  hr : ∀ x : R.X, Module.finrank ℂ (S.M.ground S.W S.a (Finsupp.single x 1 + Z) (N + 1)) = 3 ^ R.g
  hr' : ∀ x : R.X, Module.finrank ℂ
    (S.M.ground S.W S.a (Finsupp.single x 1 + (Z + Finsupp.single c 3)) N) = 3 ^ R.g
  hnone : ∀ D : R.X →₀ ℕ, D.degree = k + 2 → S.M.ground S.W S.a D (N + 1) = ⊥

/-- The change of the curvature. -/
def dpc (S : Sys R A) (N : ℕ) (χ : OpenPartialHomeomorph R.X ℂ) (Z : R.X →₀ ℕ) (c : R.X) (z : ℂ) : ℝ :=
  pc S N χ (Z + Finsupp.single c 3) z - pc S (N + 1) χ Z z

theorem pc_continuousOn {N : ℕ} {χ : OpenPartialHomeomorph R.X ℂ} {Z : R.X →₀ ℕ}
    (hs : ContDiffOn ℝ ∞ (fam S.W S.a N χ Z) χ.target) : ContinuousOn (pc S N χ Z) χ.target := by
  have := full_finite S.W S.a N
  let j : full S.W S.a N →ₗᵢ[ℂ] S.F := (full S.W S.a N).subtypeₗᵢ
  have hj : full S.W S.a N ≤ LinearMap.range j.toLinearMap := fun x hx => ⟨⟨x, hx⟩, rfl⟩
  have hfin : CompleteSpace (full S.W S.a N) := FiniteDimensional.complete ℂ _
  have h1 := (cur_contDiffOn χ.open_target (red_contDiffOn (j := j) hs) (1 : ℂ) I).continuousOn
  refine (h1.div_const (((3 ^ R.g : ℕ) : ℝ))).congr fun z hz => ?_
  exact pinCurv_eq S.W S.a hj _ ((hs.contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp))

open Classical in
/-- **The local count**: the integral of the change of the curvature against a test function. -/
theorem count_local {k : ℕ} {Z : R.X →₀ ℕ} {c : R.X} (G : Good S N k Z c) {χ : OpenPartialHomeomorph R.X ℂ}
    (hχ : HolChart χ) {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (hcs : HasCompactSupport η) (hts : tsupport η ⊆ χ.target) :
    Integrable (fun z => gU S N Z c (χ.symm z) * Δ η z) ∧
    ∫ z, η z * dpc S N χ Z c z = (if c ∈ χ.source then η (χ c) else 0) -
      (1 / (4 * Real.pi * 3 ^ R.g)) * ∫ z, gU S N Z c (χ.symm z) * Δ η z := by
  set u : ℂ → ℝ := fun z => gU S N Z c (χ.symm z) with hu
  set K₀ : ℝ := 1 / (4 * Real.pi * 3 ^ R.g) with hK₀
  have hpi := Real.pi_pos
  have heq : ∀ z ∈ χ.target, χ.symm z ≠ c → ContDiffAt ℝ ∞ u z ∧ dpc S N χ Z c z = -K₀ * Δ u z := fun z hz hne =>
    contr_eq hχ (G.hs χ hχ) (G.hs' χ hχ) G.hr G.hr' hz (occ_isUnit G.hnone G.hZ G.hZc hne)
  -- the Laplacian of the test function
  have hlc : Continuous (Δ η) := by
    have h2 : Continuous (iteratedFDeriv ℝ 2 η) := hη.continuous_iteratedFDeriv two_le_infty
    have h3 : Δ η = fun x => iteratedFDeriv ℝ 2 η x ![1, 1] + iteratedFDeriv ℝ 2 η x ![I, I] := by
      funext x
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    rw [h3]
    exact (h2.eval_const _).add (h2.eval_const _)
  have hsub : tsupport (Δ η) ⊆ tsupport η := by
    refine closure_minimal (fun x (hx : Δ η x ≠ 0) => by_contra fun h' => hx ?_) (isClosed_tsupport η)
    have h1 : η =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds h'] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [(InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds]
    simp
  have hlcs : HasCompactSupport (Δ η) := hcs.of_isClosed_subset (isClosed_tsupport _) hsub
  by_cases hc : c ∈ χ.source
  swap
  · -- no singular point in this chart
    have hne : ∀ z ∈ χ.target, χ.symm z ≠ c := fun z hz h => hc (h ▸ χ.map_target hz)
    have husm : ContDiffOn ℝ ∞ u χ.target := fun z hz => (heq z hz (hne z hz)).1.contDiffWithinAt
    have g1 := green χ.open_target hη hcs hts husm
    have i1 : Integrable fun z => u z * Δ η z := by
      have := integrable_mul_tsupport χ.open_target hlc hlcs (hsub.trans hts) husm.continuousOn
      simpa only [mul_comm] using this
    refine ⟨i1, ?_⟩
    rw [ite_eq_right hc, zero_sub, ← g1, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport η
    · simp only [(heq z (hts hz) (hne z (hts hz))).2]
      ring
    · simp only [image_eq_zero_of_notMem_tsupport hz]
      ring
  · -- the singular point
    set ζ₀ := χ c with hζ₀
    have h0 : ζ₀ ∈ χ.target := χ.map_source hc
    have hne : ∀ z ∈ χ.target, z ≠ ζ₀ → χ.symm z ≠ c := fun z hz hz' h => hz' (by rw [hζ₀, ← h, χ.right_inv hz])
    obtain ⟨h1, -, -⟩ := contr_families (N := N) (c := c) hχ (G.hs χ hχ) (G.hs' χ hχ)
    obtain ⟨ρ, hρ, hρb, hρn⟩ := h1.exists_ball h0
    obtain ⟨hz1, hz2⟩ := simple_zero G.hnone hχ G.hZ G.hZc hc
    obtain ⟨v, hv, hvu⟩ := h1.singular Metric.isOpen_ball hρb (Metric.mem_ball_self hρ) hρn hz1 hz2
    set r : ℝ := 3 ^ R.g with hr
    have htr : (tr (VV S N) (red (jj S N) (fam S.W S.a (N + 1) χ Z) ζ₀)).re = r := by
      have a1 := tr_proj (h1.proj ζ₀ h0)
      have a2 : rk (red (jj S N) (fam S.W S.a (N + 1) χ Z) ζ₀) = 3 ^ R.g := (PP_rk S N _).trans (G.hr _)
      rw [rk] at a2
      rw [a1, a2, natCast_re]
      push_cast
      rfl
    rw [htr] at hvu
    set lg : ℂ → ℝ := fun z => Real.log ‖z - ζ₀‖ with hlg
    set w : ℂ → ℝ := fun z => if z = ζ₀ then v ζ₀ else u z - 2 * r * lg z with hw
    have hwne : ∀ z, z ≠ ζ₀ → w =ᶠ[𝓝 z] u - (2 * r) • lg := fun z hz => by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy
      simp only [hw, ite_eq_right (show y ≠ ζ₀ from hy), Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hlgh : ∀ z, z ≠ ζ₀ → InnerProductSpace.HarmonicAt lg z := fun z hz => by
      refine AnalyticAt.harmonicAt_log_norm (f := fun z => z - ζ₀) (by fun_prop) (sub_ne_zero.2 hz)
    have hlgs : ∀ z, z ≠ ζ₀ → ContDiffAt ℝ ∞ lg z := fun z hz =>
      ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hz)).log (norm_ne_zero_iff.2 (sub_ne_zero.2 hz))
    have hwsm : ContDiffOn ℝ ∞ w χ.target := fun z hz => by
      refine ContDiffAt.contDiffWithinAt ?_
      by_cases hzz : z = ζ₀
      · rw [hzz]
        refine hv.congr_of_eventuallyEq ?_
        filter_upwards [hvu] with y hy
        by_cases hyy : y = ζ₀
        · simp only [hw, hyy, ite_true]
        · simp only [hw, ite_eq_right hyy]
          have h2 : u y = 2 * r * Real.log ‖y - ζ₀‖ + v y := (hy hyy).2
          rw [h2]
          ring
      · exact ((heq z hz (hne z hz hzz)).1.sub ((hlgs z hzz).const_smul (2 * r))).congr_of_eventuallyEq (hwne z hzz)
    have hlap : ∀ z ∈ χ.target, z ≠ ζ₀ → Δ w z = Δ u z := fun z hz hzz => by
      have h2 : ContDiffAt ℝ 2 lg z := (hlgh z hzz).1
      have h2' : ContDiffAt ℝ 2 ((2 * r) • lg) z := h2.const_smul (2 * r)
      rw [(InnerProductSpace.laplacian_congr_nhds (hwne z hzz)).eq_of_nhds,
        ((heq z hz (hne z hz hzz)).1.of_le two_le_infty).laplacian_sub h2',
        InnerProductSpace.laplacian_smul _ h2, (hlgh z hzz).2.self_of_nhds]
      simp
    have hnull : ∀ᵐ z : ℂ, z ≠ ζ₀ := by
      rw [ae_iff]
      simp
    -- the integral of the logarithm
    set H : ℂ → ℝ := fun z => η (z + ζ₀) with hH
    have hHs : ContDiff ℝ ∞ H := hη.comp (contDiff_id.add contDiff_const)
    have hHc : HasCompactSupport H := hcs.comp_homeomorph (Homeomorph.addRight ζ₀)
    have hHl : ∀ z, Δ H z = Δ η (z + ζ₀) := fun z => by
      have h2 : AnalyticAt ℂ (fun y : ℂ => y + ζ₀) z := by fun_prop
      have h3 := laplacian_comp_hol (f := η) (φ := fun y => y + ζ₀) (z := z)
        (hη.contDiffAt.of_le two_le_infty) h2
      have h4 : deriv (fun y : ℂ => y + ζ₀) z = 1 := by simp
      rw [h4, norm_one, one_pow, mul_one] at h3
      exact h3
    have hlogI := integral_log_mul_laplacian hHs hHc
    have hHlc : Continuous (Δ H) := by
      have : Δ H = fun z => Δ η (z + ζ₀) := funext hHl
      rw [this]
      exact hlc.comp (continuous_id.add continuous_const)
    have hHlcs : HasCompactSupport (Δ H) := by
      have : Δ H = (Δ η) ∘ (Homeomorph.addRight ζ₀) := funext hHl
      rw [this]
      exact hlcs.comp_homeomorph _
    have i2 : Integrable fun z : ℂ => Real.log ‖z‖ * Δ H z := by
      have := locallyIntegrable_log_norm.integrable_smul_left_of_hasCompactSupport hHlc hHlcs
      simpa only [smul_eq_mul, mul_comm] using this
    have e1 : (fun z => lg z * Δ η z) = fun z => (fun y : ℂ => Real.log ‖y‖ * Δ H y) (z - ζ₀) := by
      funext z
      simp only [hlg, hHl, sub_add_cancel]
    have i3 : Integrable fun z => lg z * Δ η z := by
      rw [e1]
      exact i2.comp_sub_right ζ₀
    have e2 : ∫ z, lg z * Δ η z = 2 * Real.pi * η ζ₀ := by
      rw [e1, integral_sub_right_eq_self (fun y : ℂ => Real.log ‖y‖ * Δ H y) ζ₀, hlogI]
      simp only [hH, zero_add]
    -- the smooth part
    have i4 : Integrable fun z => w z * Δ η z := by
      have := integrable_mul_tsupport χ.open_target hlc hlcs (hsub.trans hts) hwsm.continuousOn
      simpa only [mul_comm] using this
    have e3 : (fun z => u z * Δ η z) =ᵐ[volume] fun z => w z * Δ η z + 2 * r * (lg z * Δ η z) := by
      filter_upwards [hnull] with z hz
      simp only [hw, ite_eq_right hz]
      ring
    have i5 : Integrable fun z => u z * Δ η z := (i4.add (i3.const_mul (2 * r))).congr e3.symm
    refine ⟨i5, ?_⟩
    have g1 := green χ.open_target hη hcs hts hwsm
    have e4 : ∫ z, u z * Δ η z = (∫ z, w z * Δ η z) + 2 * r * (2 * Real.pi * η ζ₀) := by
      rw [integral_congr_ae e3, integral_add i4 (i3.const_mul _), integral_const_mul, e2]
    have e5 : ∫ z, η z * dpc S N χ Z c z = -K₀ * ∫ z, η z * Δ w z := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hnull] with z hz
      by_cases hzt : z ∈ tsupport η
      · rw [(heq z (hts hzt) (hne z (hts hzt) hz)).2, hlap z (hts hzt) hz]
        ring
      · simp only [image_eq_zero_of_notMem_tsupport hzt]
        ring
    have e6 : K₀ * (2 * r * (2 * Real.pi * η ζ₀)) = η ζ₀ := by
      rw [hK₀, hr]
      field_simp
      ring
    rw [e5, g1, ite_eq_left hc, e4, mul_add, e6]
    ring

/-- **The count over the surface.** -/
theorem count_global {k : ℕ} {Z : R.X →₀ ℕ} {c : R.X} (G : Good S N k Z c) :
    Integrable (fun x => dpc S N (chartAt ℂ x) Z c (chartAt ℂ x x) / R.h.dens (chartAt ℂ x) (chartAt ℂ x x)) R.area ∧
    ∫ x, dpc S N (chartAt ℂ x) Z c (chartAt ℂ x x) / R.h.dens (chartAt ℂ x) (chartAt ℂ x x) ∂R.area = 1 := by
  classical
  obtain ⟨t, ch, η, hch, hηs, hηc, hηt, hsum⟩ := exists_partition (X := R.X)
  set q : R.X → ℝ := fun x => dpc S N (chartAt ℂ x) Z c (chartAt ℂ x x) / R.h.dens (chartAt ℂ x) (chartAt ℂ x x)
    with hq
  -- the density in any chart
  have hqc : ∀ χ, HolChart χ → ∀ z ∈ χ.target, dpc S N χ Z c z = R.h.dens χ z * q (χ.symm z) := by
    intro χ hχ z hz
    set x := χ.symm z with hx
    have hxs : x ∈ χ.source := χ.map_target hz
    have hxz : χ x = z := χ.right_inv hz
    have hχ' := holChart_chartAt x
    have hx' := mem_chart_source ℂ x
    have p1 := pc_change (S := S) hχ hχ' (G.hs' _ hχ') hxs hx'
    have p2 := pc_change (S := S) hχ hχ' (G.hs _ hχ') hxs hx'
    have p3 := R.h.change χ (chartAt ℂ x) hχ hχ' x ⟨hxs, hx'⟩
    have p4 := R.h.pos _ hχ' _ (mem_chart_target ℂ x)
    rw [hxz] at p1 p2 p3
    simp only [hq, dpc]
    rw [p1, p2, p3]
    field_simp
  -- one piece of the partition
  have hpiece : ∀ p, Integrable (fun x => ext (ch p) (η p) x * q x) R.area ∧
      ∫ x, ext (ch p) (η p) x * q x ∂R.area = ∫ z, η p z * dpc S N (ch p) Z c z := by
    intro p
    refine integral_chart R.isArea (hch p) (fun x hx => ?_) ?_ (fun z hz => ?_) (fun z hz => ?_)
    · unfold LaughlinSurface.ext
      rw [ite_eq_right hx, zero_mul]
    · exact integrable_mul_tsupport (ch p).open_target (hηs p).continuous (hηc p) (hηt p)
        ((pc_continuousOn (G.hs' _ (hch p))).sub (pc_continuousOn (G.hs _ (hch p))))
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hηt p h), zero_mul]
    · rw [ext_of_mem _ ((ch p).map_target hz), (ch p).right_inv hz, hqc _ (hch p) z hz]
      ring
  -- the Laplacians of the partition
  have hsm : ∀ p, SmoothFun (ext (ch p) (η p)) := fun p =>
    ext_smooth (hch p) (hηs p) (hηc p) (hηt p) fun z hz => image_eq_zero_of_notMem_tsupport hz
  set lp : R.X → R.X → ℝ := fun p x => Δ (fun z => ext (ch p) (η p) ((chartAt ℂ x).symm z)) (chartAt ℂ x x) /
    R.h.dens (chartAt ℂ x) (chartAt ℂ x x) with hlp
  have hlpc : ∀ p, ∀ z ∈ (ch p).target, Δ (η p) z = R.h.dens (ch p) z * lp p ((ch p).symm z) := by
    intro p z hz
    set x := (ch p).symm z with hx
    have hxs : x ∈ (ch p).source := (ch p).map_target hz
    have hxz : ch p x = z := (ch p).right_inv hz
    have hχ' := holChart_chartAt x
    have hx' := mem_chart_source ℂ x
    have p1 := laplacian_change (hsm p) (hch p) hχ' hxs hx'
    have p3 := R.h.change (ch p) (chartAt ℂ x) (hch p) hχ' x ⟨hxs, hx'⟩
    have p4 := R.h.pos _ hχ' _ (mem_chart_target ℂ x)
    rw [hxz] at p1 p3
    have h2 : (fun z => ext (ch p) (η p) ((ch p).symm z)) =ᶠ[𝓝 z] η p := by
      filter_upwards [(ch p).open_target.mem_nhds hz] with y hy
      rw [ext_of_mem _ ((ch p).map_target hy), (ch p).right_inv hy]
    rw [(InnerProductSpace.laplacian_congr_nhds h2).eq_of_nhds] at p1
    simp only [hlp]
    rw [p1, p3]
    field_simp
  have hlpz : ∀ p, ∀ x ∉ (ch p).source, lp p x = 0 := by
    intro p x hx
    have hK : IsCompact ((ch p).symm '' tsupport (η p)) :=
      (hηc p).isCompact.image_of_continuousOn ((ch p).continuousOn_symm.mono (hηt p))
    have hxK : x ∉ (ch p).symm '' tsupport (η p) := by
      rintro ⟨z, hz, rfl⟩
      exact hx ((ch p).map_target (hηt p hz))
    have hcs : ContinuousAt (chartAt ℂ x).symm (chartAt ℂ x x) :=
      (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
    have h1 : (fun z => ext (ch p) (η p) ((chartAt ℂ x).symm z)) =ᶠ[𝓝 (chartAt ℂ x x)] fun _ => 0 := by
      have h2 : ((ch p).symm '' tsupport (η p))ᶜ ∈ 𝓝 ((chartAt ℂ x).symm (chartAt ℂ x x)) := by
        rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
        exact hK.isClosed.isOpen_compl.mem_nhds hxK
      filter_upwards [hcs h2] with z hz
      by_cases hs : (chartAt ℂ x).symm z ∈ (ch p).source
      · rw [ext_of_mem _ hs]
        refine image_eq_zero_of_notMem_tsupport fun h => hz ⟨_, h, (ch p).left_inv hs⟩
      · unfold LaughlinSurface.ext
        rw [ite_eq_right hs]
    simp only [hlp]
    rw [(InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds]
    simp
  have hlsum : ∀ x, ∑ p ∈ t, lp p x = 0 := by
    intro x
    have h1 : ∀ p, ContDiffAt ℝ 2 (fun z => ext (ch p) (η p) ((chartAt ℂ x).symm z)) (chartAt ℂ x x) := fun p =>
      ((hsm p).contDiffAt (holChart_chartAt x) (mem_chart_target ℂ x)).of_le two_le_infty
    have h2 : Δ (fun z => ∑ p ∈ t, ext (ch p) (η p) ((chartAt ℂ x).symm z)) (chartAt ℂ x x) =
        ∑ p ∈ t, Δ (fun z => ext (ch p) (η p) ((chartAt ℂ x).symm z)) (chartAt ℂ x x) := by
      have h3 : ∀ s : Finset R.X, ContDiffAt ℝ 2 (fun z => ∑ p ∈ s, ext (ch p) (η p) ((chartAt ℂ x).symm z))
          (chartAt ℂ x x) ∧ Δ (fun z => ∑ p ∈ s, ext (ch p) (η p) ((chartAt ℂ x).symm z)) (chartAt ℂ x x) =
          ∑ p ∈ s, Δ (fun z => ext (ch p) (η p) ((chartAt ℂ x).symm z)) (chartAt ℂ x x) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [contDiffAt_const]
        | insert p s hp ih =>
          simp only [Finset.sum_insert hp]
          refine ⟨(h1 p).add ih.1, ?_⟩
          have h4 := (h1 p).laplacian_add ih.1
          rw [← ih.2]
          exact h4
      exact (h3 t).2
    have h5 : (fun z => ∑ p ∈ t, ext (ch p) (η p) ((chartAt ℂ x).symm z)) = fun _ => 1 := funext fun z => hsum _
    rw [h5] at h2
    simp only [hlp]
    rw [← Finset.sum_div, ← h2]
    simp
  have hpiece2 : ∀ p, Integrable (fun x => gU S N Z c x * lp p x) R.area ∧
      ∫ x, gU S N Z c x * lp p x ∂R.area = ∫ z, gU S N Z c ((ch p).symm z) * Δ (η p) z := by
    intro p
    refine integral_chart R.isArea (hch p) (fun x hx => by rw [hlpz p x hx, mul_zero])
      (count_local G (hch p) (hηs p) (hηc p) (hηt p)).1 (fun z hz => ?_) (fun z hz => ?_)
    · have h1 : η p =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport (η p)).isOpen_compl.mem_nhds fun h => hz (hηt p h)] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      rw [(InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds]
      simp
    · rw [hlpc p z hz]
      ring
  -- the sum over the partition
  have hqs : q = fun x => ∑ p ∈ t, ext (ch p) (η p) x * q x := by
    funext x
    rw [← Finset.sum_mul, hsum, one_mul]
  have hqi : Integrable q R.area := by
    rw [hqs]
    exact integrable_finsetSum _ fun p _ => (hpiece p).1
  refine ⟨hqi, ?_⟩
  change ∫ x, q x ∂R.area = 1
  rw [hqs, integral_finsetSum _ fun p _ => (hpiece p).1]
  have h1 : ∀ p, ∫ x, ext (ch p) (η p) x * q x ∂R.area = ext (ch p) (η p) c -
      (1 / (4 * Real.pi * 3 ^ R.g)) * ∫ x, gU S N Z c x * lp p x ∂R.area := fun p => by
    rw [(hpiece p).2, (hpiece2 p).2, (count_local G (hch p) (hηs p) (hηc p) (hηt p)).2]
    rfl
  simp only [h1]
  rw [Finset.sum_sub_distrib, hsum, ← Finset.mul_sum, ← integral_finsetSum _ fun p _ => (hpiece2 p).1]
  have h2 : (fun x => ∑ p ∈ t, gU S N Z c x * lp p x) = fun _ => 0 := by
    funext x
    rw [← Finset.mul_sum, hlsum, mul_zero]
  rw [h2]
  simp

end fixed

/-- All systems at the filling are good, for large `L`. -/
theorem exists_good (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ) : ∃ L₀ : ℝ,
    ∀ S : Sys R A, L₀ ≤ S.M.L → ∀ N, S.M.Filled (N + 1) (k + 1) → ∀ (Z : R.X →₀ ℕ) (c : R.X), Z.degree = k →
      Z c = 0 → Good S N k Z c := by
  obtain ⟨L₁, H1⟩ := fam_smooth F2 R A (1 + k)
  obtain ⟨L₂, H2⟩ := fam_smooth F2 R A (1 + (k + 3))
  obtain ⟨L₃, H3⟩ := rankStatement KZ R A (k + 1)
  obtain ⟨L₄, H4⟩ := rankStatement KZ R A (k + 4)
  set Lb : ℝ := 3 * (3 * R.g + 3) + k + 2 with hLb
  have hLb1 : 1 ≤ Lb := by
    have h1 : (0 : ℝ) ≤ R.g := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    rw [hLb]
    linarith
  refine ⟨max (max (max L₁ L₂) (max L₃ L₄)) Lb, fun S hS N hN Z c hZ hZc => ?_⟩
  have hS1 : L₁ ≤ S.M.L :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hS
  have hS2 : L₂ ≤ S.M.L :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hS
  have hS3 : L₃ ≤ S.M.L :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hS
  have hS4 : L₄ ≤ S.M.L :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hS
  have hS5 : Lb ≤ S.M.L := (le_max_right _ _).trans hS
  have e2 : S.M.L ^ 2 = 3 * (((N + 1 : ℕ) : ℝ) + R.g - 1) + ((k + 1 : ℕ) : ℝ) := hN
  have hN' : S.M.Filled N (k + 4) := by
    change S.M.L ^ 2 = 3 * ((N : ℝ) + R.g - 1) + ((k + 4 : ℕ) : ℝ)
    rw [e2]
    push_cast
    ring
  have hNl : (2 * R.g + 2 : ℝ) < ((N + 1 : ℕ) : ℝ) := by
    have h1 : Lb ≤ S.M.L ^ 2 := hS5.trans (by nlinarith)
    rw [hLb, e2] at h1
    push_cast at h1 ⊢
    linarith
  have hNl' : 2 * R.g + 2 < N + 1 := by exact_mod_cast hNl
  have hZ' : (Z + Finsupp.single c 3).degree = k + 3 := by rw [map_add, Finsupp.degree_single, hZ]
  refine ⟨hZ, hZc, fun χ hχ => (H1 S.M hS1 S.F S.W (N + 1) S.a χ χ hχ hχ).1 Z (by omega),
    fun χ hχ => (H2 S.M hS2 S.F S.W N S.a χ χ hχ hχ).1 _ (by omega),
    fun x => H3 S.M hS3 _ hN S.F S.W S.a _ (by rw [map_add, Finsupp.degree_single, hZ, add_comm]),
    fun x => H4 S.M hS4 _ hN' S.F S.W S.a _ (by rw [map_add, Finsupp.degree_single, hZ']; omega),
    fun D hD => ground_none KZ R A S.M (N + 1) (k + 1) (by push_cast; omega) (by omega) hN S.W S.a D hD⟩

end Mass

namespace Mass

variable {R : RefSurface} {A : ℝ}

/-! ### Integrals against a test function -/

/-- Integrals of rapidly small functions. -/
theorem Small.integral {k : ℕ} {ι : Type} {I : Sys R A → ℕ → Set ι} {q : Sys R A → ℕ → ℂ × ι → ℝ} {K : Set ℂ}
    {η : ℂ → ℝ} (hη : Continuous η) (hc : HasCompactSupport η) (hK : ∀ z ∉ K, η z = 0)
    (h : Small R A k (fun S N => {i | i.1 ∈ K ∧ i.2 ∈ I S N}) q) :
    Small R A k I fun S N i => ∫ z, η z * q S N (z, i) := by
  intro m
  obtain ⟨C, L₀, hC, -, -, H⟩ := h.pos 0 m
  refine ⟨C * ∫ z, |η z|, L₀, fun S hS N hN i hi => ?_⟩
  have hL := S.M.L_pos
  have hint : Integrable fun z => |η z| := (hη.integrable_of_hasCompactSupport hc).abs
  have h1 : ‖∫ z, η z * q S N (z, i)‖ ≤ ∫ z, |η z| * (C / S.M.L ^ m) := by
    refine norm_integral_le_of_norm_le (hint.mul_const _) (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hz : z ∈ K
    · exact mul_le_mul_of_nonneg_left (H S hS N hN (z, i) ⟨hz, hi⟩) (abs_nonneg _)
    · rw [hK z hz]; simp
  rw [integral_mul_const, Real.norm_eq_abs] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-- The integral of the curvature against a test function. -/
def AA (η : ℂ → ℝ) (χ : OpenPartialHomeomorph R.X ℂ) (S : Sys R A) (N : ℕ) (D : R.X →₀ ℕ) : ℝ :=
  ∫ z, η z * pc S N χ D z

/-- Differences of the integrals. -/
theorem AA_sub (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (n n' : ℕ) {χ : OpenPartialHomeomorph R.X ℂ}
    (hχ : HolChart χ) {η : ℂ → ℝ} (hη : Continuous η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ χ.target) :
    ∃ L₀ : ℝ, ∀ S : Sys R A, L₀ ≤ S.M.L → ∀ (N N' : ℕ) (D D' : R.X →₀ ℕ), D.degree = n → D'.degree = n' →
      ∫ z, η z * (pc S N χ D z - pc S N' χ D' z) = AA η χ S N D - AA η χ S N' D' := by
  obtain ⟨L₁, H1⟩ := fam_smooth F2 R A (1 + n)
  obtain ⟨L₂, H2⟩ := fam_smooth F2 R A (1 + n')
  refine ⟨max L₁ L₂, fun S hS N N' D D' hD hD' => ?_⟩
  have h1 := (H1 S.M ((le_max_left _ _).trans hS) S.F S.W N S.a χ χ hχ hχ).1 D (by omega)
  have h2 := (H2 S.M ((le_max_right _ _).trans hS) S.F S.W N' S.a χ χ hχ hχ).1 D' (by omega)
  rw [AA, AA, ← integral_sub (integrable_mul_tsupport χ.open_target hη hc hs (pc_continuousOn h1))
    (integrable_mul_tsupport χ.open_target hη hc hs (pc_continuousOn h2))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  ring

/-- Two small quantities that agree at large `L`. -/
theorem Small.congr' {k : ℕ} {ι : Type} {I : Sys R A → ℕ → Set ι} {q q' : Sys R A → ℕ → ι → ℝ}
    (h : Small R A k I q) (B : ℝ) (hq : ∀ S : Sys R A, B ≤ S.M.L → ∀ N, S.M.Filled N k → ∀ i ∈ I S N,
      q' S N i = q S N i) : Small R A k I q' :=
  h.of_le (fun _ _ i => i) B fun S hS N hN i hi => ⟨hi, by rw [hq S hS N hN i hi]⟩

/-! ### The exact count in a disc -/

/-- The quantity in the exact count, on the surface. -/
def dq (S : Sys R A) (N : ℕ) (Z : R.X →₀ ℕ) (c x : R.X) : ℝ :=
  dpc S N (chartAt ℂ x) Z c (chartAt ℂ x x) / R.h.dens (chartAt ℂ x) (chartAt ℂ x x)

theorem dq_chart {S : Sys R A} {N k : ℕ} {Z : R.X →₀ ℕ} {c : R.X} (G : Good S N k Z c)
    {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {z : ℂ} (hz : z ∈ χ.target) :
    dpc S N χ Z c z = R.h.dens χ z * dq S N Z c (χ.symm z) := by
  set x := χ.symm z with hx
  have hxs : x ∈ χ.source := χ.map_target hz
  have hxz : χ x = z := χ.right_inv hz
  have hχ' := holChart_chartAt x
  have hx' := mem_chart_source ℂ x
  have p1 := pc_change (S := S) hχ hχ' (G.hs' _ hχ') hxs hx'
  have p2 := pc_change (S := S) hχ hχ' (G.hs _ hχ') hxs hx'
  have p3 := R.h.change χ (chartAt ℂ x) hχ hχ' x ⟨hxs, hx'⟩
  have p4 := R.h.pos _ hχ' _ (mem_chart_target ℂ x)
  rw [hxz] at p1 p2 p3
  simp only [dq, dpc]
  rw [p1, p2, p3]
  field_simp

/-- **The count in a disc**: the change of the curvature by the removal of an electron at `p` is
concentrated at `p`, with the integral one. -/
theorem count_disc (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (k : ℕ) (h : Protected R A (k + 1))
    (h' : Protected R A (k + 4)) {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {η : ℂ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ χ.target) (h01 : ∀ z, η z ∈ Icc (0 : ℝ) 1)
    {T : Set ℂ} (hT : IsCompact T) (hTχ : T ⊆ χ.target) {V : Set ℂ} (hV : IsOpen V) (hTV : T ⊆ V)
    (hVχ : V ⊆ χ.target) (h1 : ∀ z ∈ V, η z = 1) (B₀ : R.X →₀ ℕ) (hB₀ : B₀.degree = k)
    (hB₀T : ∀ y ∈ T, B₀ (χ.symm y) = 0) : Small R A (k + 1) (fun _ _ => T)
      fun S N y => (∫ z, η z * dpc S (N - 1) χ B₀ (χ.symm y) z) - 1 := by
  have hTc : IsCompact (χ.symm '' T) := hT.image_of_continuousOn (χ.continuousOn_symm.mono hTχ)
  have hVo : IsOpen (χ.symm '' V) := χ.symm.isOpen_image_of_subset_source hV hVχ
  -- the density away from the point is rapidly small
  have hsmall : Small R A (k + 1) (fun _ _ => {i : R.X × ℂ | i.1 ∈ (χ.symm '' V)ᶜ ∧ i.2 ∈ T})
      fun S N i => dq S (N - 1) B₀ (χ.symm i.2) i.1 := by
    refine Small.compact (I := fun _ _ => T) hVo.isClosed_compl.isCompact fun x hx => ?_
    have hxT : x ∉ χ.symm '' T := fun h => hx (image_mono hTV h)
    set c := chartAt ℂ x with hcdef
    have hcc := holChart_chartAt x
    have hO : IsOpen (c.target ∩ c.symm ⁻¹' (χ.symm '' T)ᶜ) := c.symm.isOpen_inter_preimage hTc.isClosed.isOpen_compl
    have hxO : c x ∈ c.target ∩ c.symm ⁻¹' (χ.symm '' T)ᶜ := by
      refine ⟨mem_chart_target ℂ x, ?_⟩
      rw [mem_preimage, c.left_inv (mem_chart_source ℂ x)]
      exact hxT
    obtain ⟨ε, hε, hεO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hxO)
    have hεt : Metric.closedBall (c x) ε ⊆ c.target := hεO.trans inter_subset_left
    have hdis : Disjoint (c.symm '' Metric.closedBall (c x) ε) (χ.symm '' T) := by
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ h
      exact (hεO hz).2 h
    have h3 := three_remote F2 KZ k h h' hcc (isCompact_closedBall (c x) ε) hεt hTc.isClosed hdis
    -- a lower bound for the density of the metric
    obtain ⟨δ, hδ, hδb⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.closedBall (c x) ε, δ ≤ R.h.dens c z := by
      obtain ⟨z₁, hz₁, hmin⟩ := (isCompact_closedBall (c x) ε).exists_isMinOn
        ⟨c x, Metric.mem_closedBall_self hε.le⟩ ((R.h.smooth c hcc).continuousOn.mono hεt)
      exact ⟨_, R.h.pos c hcc z₁ (hεt hz₁), fun z hz => hmin hz⟩
    obtain ⟨L₁, hgood⟩ := exists_good F2 KZ R A k
    obtain ⟨L₂, hL₂, hN⟩ := ee_norm F2 KZ R A (k + 1)
    refine ⟨c.source ∩ c ⁻¹' Metric.ball (c x) ε,
      (c.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds ⟨mem_chart_source ℂ x, Metric.mem_ball_self hε⟩, ?_⟩
    refine h3.poly (fun S N i => (c i.1, (B₀, Finsupp.single (χ.symm i.2) 3))) (max L₁ L₂) δ⁻¹ 0 (by positivity)
      fun S hS N hNf i hi => ?_
    obtain ⟨⟨hi1, hi2⟩, hy⟩ := hi
    have hN1 := (hN S ((le_max_right _ _).trans hS) N hNf).1
    obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN1
    have hzt : c i.1 ∈ Metric.closedBall (c x) ε := Metric.ball_subset_closedBall hi2
    refine ⟨⟨hzt, hB₀, by simp, fun q hq => ?_⟩, ?_⟩
    · have : q = χ.symm i.2 := by simpa using Finsupp.support_single_subset hq
      exact ⟨i.2, hy, this.symm⟩
    · have hG := hgood S ((le_max_left _ _).trans hS) N' hNf B₀ (χ.symm i.2) hB₀ (hB₀T _ hy)
      have h4 := dq_chart hG hcc (hεt hzt)
      rw [c.left_inv hi1] at h4
      have h5 := hδb _ hzt
      have h6 : dq S N' B₀ (χ.symm i.2) i.1 = (R.h.dens c (c i.1))⁻¹ * dpc S N' c B₀ (χ.symm i.2) (c i.1) := by
        rw [h4, ← mul_assoc, inv_mul_cancel₀ (hδ.trans_le h5).ne', one_mul]
      change |dq S N' B₀ (χ.symm i.2) i.1| ≤ δ⁻¹ * S.M.L ^ 0 * |dpc S N' c B₀ (χ.symm i.2) (c i.1)|
      rw [h6, abs_mul, abs_of_pos (inv_pos.2 (hδ.trans_le h5)), pow_zero, mul_one]
      gcongr
  obtain ⟨L₁, hgood⟩ := exists_good F2 KZ R A k
  obtain ⟨L₂, hL₂, hN⟩ := ee_norm F2 KZ R A (k + 1)
  have hfin := R.h.finite_area R.isArea
  intro m
  obtain ⟨C, L₃, hC, -, hB₃, H⟩ := hsmall.pos (max L₁ L₂) m
  refine ⟨C * R.area.real univ, L₃, fun S hS N hNf y hy => ?_⟩
  have hS' := hB₃.trans hS
  have hN1 := (hN S ((le_max_right _ _).trans hS') N hNf).1
  obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN1
  have hG := hgood S ((le_max_left _ _).trans hS') N' hNf B₀ (χ.symm y) hB₀ (hB₀T y hy)
  obtain ⟨i1, e1⟩ := count_global hG
  have hL := S.M.L_pos
  set q : R.X → ℝ := fun x => dq S N' B₀ (χ.symm y) x with hq
  change Integrable q R.area at i1
  change ∫ x, q x ∂R.area = 1 at e1
  -- the part in the disc
  obtain ⟨i2, e2⟩ := integral_chart R.isArea hχ (g := fun x => ext χ η x * q x)
    (G := fun z => η z * dpc S N' χ B₀ (χ.symm y) z) (fun x hx => by
      unfold LaughlinSurface.ext
      rw [ite_eq_right hx, zero_mul])
    (integrable_mul_tsupport χ.open_target hη.continuous hc hs
      ((pc_continuousOn (hG.hs' _ hχ)).sub (pc_continuousOn (hG.hs _ hχ))))
    (fun z hz => by rw [image_eq_zero_of_notMem_tsupport fun h => hz (hs h), zero_mul])
    (fun z hz => by
      rw [ext_of_mem _ (χ.map_target hz), χ.right_inv hz, dq_chart hG hχ hz]
      ring)
  change |(∫ z, η z * dpc S N' χ B₀ (χ.symm y) z) - 1| ≤ _
  rw [← e2, ← e1, ← integral_sub i2 i1, ← Real.norm_eq_abs]
  have h3 : ‖∫ x, (ext χ η x * q x - q x) ∂R.area‖ ≤ (C / S.M.L ^ m) * R.area.real univ := by
    refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x => ?_)
    have h4 : ext χ η x * q x - q x = -((1 - ext χ η x) * q x) := by ring
    have h5 : ext χ η x ∈ Icc (0 : ℝ) 1 := by
      unfold LaughlinSurface.ext
      split_ifs
      · exact h01 _
      · exact ⟨le_rfl, zero_le_one⟩
    rw [h4, norm_neg, norm_mul, Real.norm_of_nonneg (by linarith [h5.2]), Real.norm_eq_abs]
    by_cases hx : x ∈ χ.symm '' V
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [ext_of_mem _ (χ.map_target (hVχ hz)), χ.right_inv (hVχ hz), h1 z hz, sub_self, zero_mul]
      positivity
    · have h6 := H S hS _ hNf (x, y) ⟨hx, hy⟩
      calc (1 - ext χ η x) * |q x| ≤ 1 * |q x| := by gcongr; linarith [h5.1]
        _ ≤ _ := by rw [one_mul]; exact h6
  refine h3.trans (le_of_eq ?_)
  ring

/-! ### The mass of a collision -/

/-- The parameters of the collision: the position of the resting pin and the two sets of remote pins. -/
def JJ (χ : OpenPartialHomeomorph R.X ℂ) (T : Set ℂ) (k : ℕ) : Set (ℂ × (R.X →₀ ℕ) × (R.X →₀ ℕ)) :=
  {i | i.1 ∈ T ∧ i.2.1.degree = k ∧ i.2.2.degree = k + 1 ∧ (∀ q ∈ i.2.1.support, q ∉ χ.source) ∧
    ∀ q ∈ i.2.2.support, q ∉ χ.source}

set_option maxHeartbeats 1600000 in
/-- **The mass of a collision**, for a resting pin near a given point. -/
theorem collision_local (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (k : ℕ) (h : ∀ k', Protected R A k')
    {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {r : ℝ} (hrχ : Metric.closedBall (0 : ℂ) r ⊆ χ.target)
    {y₀ : ℂ} (hy₀ : y₀ ∈ Metric.ball (0 : ℂ) r) : ∃ ε, 0 < ε ∧ Small R A (k + 2)
      (fun _ _ => JJ χ (Metric.closedBall y₀ ε) k) fun S N i =>
        (∫ ζ in Metric.ball (0 : ℂ) r, (pc S N χ (Finsupp.single (χ.symm i.1) 1 + i.2.1) ζ -
          pc S N χ i.2.2 ζ)) - 1 / 3 := by
  classical
  -- the discs
  obtain ⟨ρ₀, hρ₀, hρ₀b⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Metric.isOpen_ball.mem_nhds hy₀)
  set ρ := ρ₀ / 3 with hρdef
  have hρ : 0 < ρ := by positivity
  have hb3 : Metric.closedBall y₀ (3 * ρ) ⊆ Metric.ball 0 r := by
    have : 3 * ρ = ρ₀ := by rw [hρdef]; ring
    rw [this]; exact hρ₀b
  have hb3t : Metric.closedBall y₀ (3 * ρ) ⊆ χ.target := (hb3.trans Metric.ball_subset_closedBall).trans hrχ
  have hcb : ∀ {s t : ℝ}, s ≤ t → Metric.closedBall y₀ s ⊆ Metric.closedBall y₀ t := fun hst =>
    Metric.closedBall_subset_closedBall hst
  have hinj : ∀ z ∈ χ.target, ∀ w ∈ χ.target, χ.symm z = χ.symm w → z = w := fun z hz w hw h => by
    rw [← χ.right_inv hz, h, χ.right_inv hw]
  -- the test function
  let b : ContDiffBump y₀ := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  set η : ℂ → ℝ := fun z => b z with hη
  have hηs : ContDiff ℝ ∞ η := b.contDiff
  have hηc : HasCompactSupport η := b.hasCompactSupport
  have hηt : tsupport η = Metric.closedBall y₀ (2 * ρ) := b.tsupport_eq
  have hηsub : tsupport η ⊆ χ.target := by rw [hηt]; exact (hcb (by linarith)).trans hb3t
  have hη1 : ∀ z ∈ Metric.ball y₀ ρ, η z = 1 := fun z hz => b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  have hη01 : ∀ z, η z ∈ Icc (0 : ℝ) 1 := fun z => ⟨b.nonneg, b.le_one⟩
  have hη0 : ∀ z ∉ Metric.closedBall y₀ (2 * ρ), η z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport (by rwa [hηt])
  have hηd : Disjoint (tsupport (fderiv ℝ η)) (Metric.closedBall y₀ (ρ / 2)) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    have h1 : z ∈ Metric.ball y₀ ρ := Metric.closedBall_subset_ball (by linarith) hz'
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hz
    filter_upwards [Metric.isOpen_ball.mem_nhds h1] with w hw
    have h2 : η =ᶠ[𝓝 w] fun _ => 1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with v hv using hη1 v hv
    rw [h2.fderiv_eq]
    simp
  -- a remote point, and the closed set of the remote pins
  set T : Set R.X := (χ.symm '' Metric.ball y₀ (3 * ρ))ᶜ with hT
  have hTc : IsClosed T := (χ.symm.isOpen_image_of_subset_source Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans hb3t)).isClosed_compl
  set zq : ℂ := y₀ + ((3 * ρ : ℝ) : ℂ) with hzq
  have hzqn : ‖zq - y₀‖ = 3 * ρ := by
    rw [hzq, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hzqb : zq ∈ Metric.closedBall y₀ (3 * ρ) := by rw [mem_closedBall_iff_norm, hzqn]
  set q : R.X := χ.symm zq with hq
  have hqT : q ∈ T := by
    rintro ⟨z, hz, hzz⟩
    have h1 := hinj z (hb3t (Metric.ball_subset_closedBall hz)) zq (hb3t hzqb) hzz
    rw [h1, mem_ball_iff_norm, hzqn] at hz
    exact lt_irrefl _ hz
  have hd2 : Disjoint (χ.symm '' Metric.closedBall y₀ (2 * ρ)) T := by
    rw [hT, disjoint_compl_right_iff_subset]
    exact image_mono (Metric.closedBall_subset_ball (by linarith))
  have hsrcT : ∀ p : R.X, p ∉ χ.source → p ∈ T := by
    rintro p hp ⟨z, hz, rfl⟩
    exact hp (χ.map_target (hb3t (Metric.ball_subset_closedBall hz)))
  have hK2 := isCompact_closedBall y₀ (2 * ρ)
  have hK2t : Metric.closedBall y₀ (2 * ρ) ⊆ χ.target := (hcb (by linarith)).trans hb3t
  have hhalf : Metric.closedBall y₀ (ρ / 2) ⊆ χ.target := (hcb (by linarith)).trans hb3t
  -- the integrals in the sector with one electron less
  set a : Sys R A → ℕ → (R.X →₀ ℕ) → ℝ := fun S N D => AA η χ S (N - 1) D with ha
  set e : Sys R A → ℕ → (R.X →₀ ℕ) → ℝ := fun S N D => AA η χ S N D with he
  let s1 : R.X → R.X →₀ ℕ := fun p => Finsupp.single p 1
  have s1d : ∀ p, (s1 p).degree = 1 := fun p => Finsupp.degree_single _ _
  have s1s : ∀ p, ∀ x ∈ (s1 p).support, x = p := fun p x hx => by simpa using Finsupp.support_single_subset hx
  have s3 : ∀ p : R.X, Finsupp.single p 3 = s1 p + (s1 p + s1 p) := fun p => by
    change Finsupp.single p 3 = Finsupp.single p 1 + (Finsupp.single p 1 + Finsupp.single p 1)
    have h3 : (3 : ℕ) = 1 + (1 + 1) := rfl
    rw [h3, Finsupp.single_add, Finsupp.single_add]
  -- (1) three remote pins against one electron
  have f1 : Small R A (k + 2) (fun _ _ => {i : (R.X →₀ ℕ) × (R.X →₀ ℕ) | i.1.degree = k + 1 ∧ i.2.degree = 3 ∧
      ∀ p ∈ i.2.support, p ∈ T}) fun S N i => a S N (i.1 + i.2) - e S N i.1 := by
    have h1 := (three_remote F2 KZ (k + 1) (h _) (h _) hχ hK2 hK2t hTc hd2).integral hηs.continuous hηc hη0
      (I := fun _ _ => {i : (R.X →₀ ℕ) × (R.X →₀ ℕ) | i.1.degree = k + 1 ∧ i.2.degree = 3 ∧ ∀ p ∈ i.2.support, p ∈ T})
    obtain ⟨L₀, H⟩ := AA_sub F2 R A (k + 1 + 3) (k + 1) hχ hηs.continuous hηc hηsub
    refine h1.congr' L₀ fun S hS N _ i hi => ?_
    exact (H S hS (N - 1) N (i.1 + i.2) i.1 (by rw [map_add, hi.1, hi.2.1]) hi.1).symm
  -- (2) remote pins do not matter
  have f2 : ∀ l : ℕ, Small R A (k + 2) (fun _ _ => {i : ((R.X →₀ ℕ) × (R.X →₀ ℕ)) × (R.X →₀ ℕ) |
      i.1.1.degree = l ∧ i.1.2.degree = l ∧ (∀ p ∈ i.1.1.support, p ∈ T) ∧ (∀ p ∈ i.1.2.support, p ∈ T) ∧
        l + i.2.degree = k + 4}) fun S N i => a S N (i.1.1 + i.2) - a S N (i.1.2 + i.2) := by
    intro l
    have h1 := ((pins_remote' F2 KZ (k + 4) (h _) hχ hK2 hK2t hTc hd2 l).integral hηs.continuous hηc hη0
      (I := fun _ _ => {i : ((R.X →₀ ℕ) × (R.X →₀ ℕ)) × (R.X →₀ ℕ) |
        i.1.1.degree = l ∧ i.1.2.degree = l ∧ (∀ p ∈ i.1.1.support, p ∈ T) ∧ (∀ p ∈ i.1.2.support, p ∈ T) ∧
          l + i.2.degree = k + 4})).shift (k := k + 2)
    obtain ⟨L₀, H⟩ := AA_sub F2 R A (k + 4) (k + 4) hχ hηs.continuous hηc hηsub
    refine h1.congr' L₀ fun S hS N _ i hi => ?_
    exact (H S hS (N - 1) (N - 1) (i.1.1 + i.2) (i.1.2 + i.2) (by rw [map_add, hi.1, hi.2.2.2.2])
      (by rw [map_add, hi.2.1, hi.2.2.2.2])).symm
  -- (3) motions inside of the disc
  have f3 : Small R A (k + 2) (fun _ _ => {i : (ℂ × ℂ) × (R.X →₀ ℕ) | (i.1.1 ∈ Metric.closedBall y₀ (ρ / 2) ∧
      i.1.2 ∈ Metric.closedBall y₀ (ρ / 2)) ∧ i.2.degree = k + 3}) fun S N i =>
        a S N (s1 (χ.symm i.1.1) + i.2) - a S N (s1 (χ.symm i.1.2) + i.2) := by
    have h1 := (inside_small F2 KZ (k + 3) (h _) hχ hηs hηc hηsub hhalf hηd).shift (k := k + 2)
    obtain ⟨L₀, H⟩ := AA_sub F2 R A (k + 4) (k + 4) hχ hηs.continuous hηc hηsub
    refine h1.congr' L₀ fun S hS N _ i hi => ?_
    exact (H S hS (N - 1) (N - 1) _ _ (by rw [map_add, s1d, hi.2]; omega) (by rw [map_add, s1d, hi.2]; omega)).symm
  -- (4) two separated pins
  set y₂ : ℂ := y₀ + ((ρ / 4 : ℝ) : ℂ) with hy₂
  have hy₂n : ‖y₂ - y₀‖ = ρ / 4 := by
    rw [hy₂, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hy₀h : y₀ ∈ Metric.closedBall y₀ (ρ / 2) := Metric.mem_closedBall_self (by positivity)
  have hy₂h : y₂ ∈ Metric.closedBall y₀ (ρ / 2) := by rw [mem_closedBall_iff_norm, hy₂n]; linarith
  set p₁ := χ.symm y₀ with hp₁
  set p₂ := χ.symm y₂ with hp₂
  have f4 : Small R A (k + 2) (fun _ _ => {W : R.X →₀ ℕ | W.degree = k + 2}) fun S N W =>
      (a S N (s1 p₁ + (s1 p₂ + W)) - a S N (s1 q + (s1 p₂ + W))) -
        (a S N (s1 p₁ + (s1 q + W)) - a S N (s1 q + (s1 q + W))) := by
    -- the second difference of the curvature is small at every point
    set g : Sys R A → ℕ → ℂ × (R.X →₀ ℕ) → ℝ := fun S N i =>
      (pc S N χ (s1 p₁ + (s1 p₂ + i.2)) i.1 - pc S N χ (s1 q + (s1 p₂ + i.2)) i.1) -
        (pc S N χ (s1 p₁ + (s1 q + i.2)) i.1 - pc S N χ (s1 q + (s1 q + i.2)) i.1) with hg
    -- away from the first pin
    have g1 : Small R A (k + 5) (fun _ _ => {i : ℂ × (R.X →₀ ℕ) |
        i.1 ∈ Metric.closedBall y₀ (2 * ρ) \ Metric.ball y₀ (ρ / 8) ∧ i.2.degree = k + 2}) g := by
      have hKa : IsCompact (Metric.closedBall y₀ (2 * ρ) \ Metric.ball y₀ (ρ / 8)) := hK2.diff Metric.isOpen_ball
      have hda : Disjoint (χ.symm '' (Metric.closedBall y₀ (2 * ρ) \ Metric.ball y₀ (ρ / 8))) {p₁, q} := by
        rw [Set.disjoint_left]
        rintro _ ⟨z, hz, rfl⟩ hzz
        rcases hzz with hzz | hzz
        · have := hinj z (hK2t hz.1) y₀ (hhalf hy₀h) hzz
          exact hz.2 (this ▸ Metric.mem_ball_self (by positivity))
        · exact Set.disjoint_left.1 hd2 ⟨z, hz.1, rfl⟩ ((mem_singleton_iff.1 hzz) ▸ hqT)
      have hr1 := pins_remote' F2 KZ (k + 4) (h _) hχ hKa (sdiff_subset.trans hK2t)
        (T := {p₁, q}) (Set.toFinite _).isClosed hda 1
      have k1 := hr1.of_le (J := fun _ _ => {i : ℂ × (R.X →₀ ℕ) |
          i.1 ∈ Metric.closedBall y₀ (2 * ρ) \ Metric.ball y₀ (ρ / 8) ∧ i.2.degree = k + 2})
        (q' := fun S N i => pc S N χ (s1 p₁ + (s1 p₂ + i.2)) i.1 - pc S N χ (s1 q + (s1 p₂ + i.2)) i.1)
        (fun S N i => (i.1, ((s1 p₁, s1 q), s1 p₂ + i.2))) 0 fun S _ N _ i hi =>
          ⟨⟨hi.1, s1d _, s1d _, fun x hx => Or.inl (s1s _ x hx), fun x hx => Or.inr (s1s _ x hx), by
            change 1 + (s1 p₂ + i.2).degree = k + 4
            rw [map_add, s1d, hi.2]; omega⟩, le_rfl⟩
      have k2 := hr1.of_le (J := fun _ _ => {i : ℂ × (R.X →₀ ℕ) |
          i.1 ∈ Metric.closedBall y₀ (2 * ρ) \ Metric.ball y₀ (ρ / 8) ∧ i.2.degree = k + 2})
        (q' := fun S N i => pc S N χ (s1 p₁ + (s1 q + i.2)) i.1 - pc S N χ (s1 q + (s1 q + i.2)) i.1)
        (fun S N i => (i.1, ((s1 p₁, s1 q), s1 q + i.2))) 0 fun S _ N _ i hi =>
          ⟨⟨hi.1, s1d _, s1d _, fun x hx => Or.inl (s1s _ x hx), fun x hx => Or.inr (s1s _ x hx), by
            change 1 + (s1 q + i.2).degree = k + 4
            rw [map_add, s1d, hi.2]; omega⟩, le_rfl⟩
      exact k1.sub k2
    -- away from the second pin
    have g2 : Small R A (k + 5) (fun _ _ => {i : ℂ × (R.X →₀ ℕ) |
        i.1 ∈ Metric.closedBall y₀ (ρ / 8) ∧ i.2.degree = k + 2}) g := by
      have hKbt : Metric.closedBall y₀ (ρ / 8) ⊆ χ.target := (hcb (by linarith)).trans hb3t
      have hdb : Disjoint (χ.symm '' Metric.closedBall y₀ (ρ / 8)) {p₂, q} := by
        rw [Set.disjoint_left]
        rintro _ ⟨z, hz, rfl⟩ hzz
        rcases hzz with hzz | hzz
        · have := hinj z (hKbt hz) y₂ (hhalf hy₂h) hzz
          rw [this, mem_closedBall_iff_norm, hy₂n] at hz
          linarith
        · exact Set.disjoint_left.1 hd2 ⟨z, hcb (by linarith) hz, rfl⟩ ((mem_singleton_iff.1 hzz) ▸ hqT)
      have hr1 := pins_remote' F2 KZ (k + 4) (h _) hχ (isCompact_closedBall y₀ (ρ / 8)) hKbt
        (T := {p₂, q}) (Set.toFinite _).isClosed hdb 1
      have k1 := hr1.of_le (J := fun _ _ => {i : ℂ × (R.X →₀ ℕ) |
          i.1 ∈ Metric.closedBall y₀ (ρ / 8) ∧ i.2.degree = k + 2})
        (q' := fun S N i => pc S N χ (s1 p₂ + (s1 p₁ + i.2)) i.1 - pc S N χ (s1 q + (s1 p₁ + i.2)) i.1)
        (fun S N i => (i.1, ((s1 p₂, s1 q), s1 p₁ + i.2))) 0 fun S _ N _ i hi =>
          ⟨⟨hi.1, s1d _, s1d _, fun x hx => Or.inl (s1s _ x hx), fun x hx => Or.inr (s1s _ x hx), by
            change 1 + (s1 p₁ + i.2).degree = k + 4
            rw [map_add, s1d, hi.2]; omega⟩, le_rfl⟩
      have k2 := hr1.of_le (J := fun _ _ => {i : ℂ × (R.X →₀ ℕ) |
          i.1 ∈ Metric.closedBall y₀ (ρ / 8) ∧ i.2.degree = k + 2})
        (q' := fun S N i => pc S N χ (s1 p₂ + (s1 q + i.2)) i.1 - pc S N χ (s1 q + (s1 q + i.2)) i.1)
        (fun S N i => (i.1, ((s1 p₂, s1 q), s1 q + i.2))) 0 fun S _ N _ i hi =>
          ⟨⟨hi.1, s1d _, s1d _, fun x hx => Or.inl (s1s _ x hx), fun x hx => Or.inr (s1s _ x hx), by
            change 1 + (s1 q + i.2).degree = k + 4
            rw [map_add, s1d, hi.2]; omega⟩, le_rfl⟩
      refine (k1.sub k2).congr fun S N i _ => ?_
      simp only [hg]
      rw [add_left_comm (s1 p₁) (s1 p₂) i.2, add_left_comm (s1 q) (s1 p₂) i.2,
        add_left_comm (s1 p₁) (s1 q) i.2]
      ring
    have g3 : Small R A (k + 5) (fun _ _ => {i : ℂ × (R.X →₀ ℕ) |
        i.1 ∈ Metric.closedBall y₀ (2 * ρ) ∧ i.2 ∈ {W : R.X →₀ ℕ | W.degree = k + 2}}) g := by
      refine (g1.union g2).mono fun S N i hi => ?_
      by_cases hz : i.1 ∈ Metric.ball y₀ (ρ / 8)
      · exact Or.inr ⟨Metric.ball_subset_closedBall hz, hi.2⟩
      · exact Or.inl ⟨⟨hi.1, hz⟩, hi.2⟩
    have g4 := (g3.integral hηs.continuous hηc hη0 (I := fun _ _ => {W : R.X →₀ ℕ | W.degree = k + 2})).shift
      (k := k + 2)
    obtain ⟨L₀, H⟩ := fam_smooth F2 R A (1 + (k + 4))
    refine g4.congr' L₀ fun S hS N _ W hW => ?_
    have hW' : W.degree = k + 2 := hW
    have hi : ∀ p p' : R.X, Integrable fun z => η z * pc S (N - 1) χ (s1 p + (s1 p' + W)) z := fun p p' =>
      integrable_mul_tsupport χ.open_target hηs.continuous hηc hηsub (pc_continuousOn
        ((H S.M hS S.F S.W (N - 1) S.a χ χ hχ hχ).1 _ (by rw [map_add, map_add, s1d, s1d, hW']; omega)))
    have hi' : ∀ p p' p'' : R.X, Integrable fun z => η z * pc S (N - 1) χ (s1 p + (s1 p'' + W)) z -
        η z * pc S (N - 1) χ (s1 p' + (s1 p'' + W)) z := fun p p' p'' => (hi p p'').sub (hi p' p'')
    simp only [ha, AA]
    rw [← integral_sub (hi _ _) (hi _ _), ← integral_sub (hi _ _) (hi _ _),
      ← integral_sub (hi' _ _ _) (hi' _ _ _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hg]
    ring
  -- (5) the exact count, with all pins but the three at the remote point
  set B₀ : R.X →₀ ℕ := Finsupp.single q (k + 1) with hB₀
  have hB₀d : B₀.degree = k + 1 := Finsupp.degree_single _ _
  have hB₀s : ∀ p ∈ B₀.support, p ∈ T := fun p hp => by
    have : p = q := by simpa using Finsupp.support_single_subset hp
    exact this ▸ hqT
  have hB₀0 : ∀ y ∈ Metric.closedBall y₀ (ρ / 2), B₀ (χ.symm y) = 0 := fun y hy => by
    rw [hB₀, Finsupp.single_eq_of_ne]
    intro hyq
    exact Set.disjoint_left.1 hd2 ⟨y, hcb (by linarith) hy, rfl⟩ (hyq ▸ hqT)
  have f5 : Small R A (k + 2) (fun _ _ => Metric.closedBall y₀ (ρ / 2)) fun S N y =>
      a S N (B₀ + Finsupp.single (χ.symm y) 3) - e S N B₀ - 1 := by
    have h1 := count_disc F2 KZ (k + 1) (h _) (h _) hχ hηs hηc hηsub hη01 (isCompact_closedBall y₀ (ρ / 2)) hhalf
      Metric.isOpen_ball (Metric.closedBall_subset_ball (by linarith : ρ / 2 < ρ))
      ((Metric.ball_subset_closedBall.trans (hcb (by linarith))).trans hb3t) hη1 B₀ hB₀d hB₀0
    obtain ⟨L₀, hL₀, hN⟩ := ee_norm F2 KZ R A (k + 2)
    obtain ⟨L₁, H⟩ := AA_sub F2 R A (k + 1 + 3) (k + 1) hχ hηs.continuous hηc hηsub
    refine h1.congr' (max L₀ L₁) fun S hS N hNf y hy => ?_
    have hN1 := (hN S ((le_max_left _ _).trans hS) N hNf).1
    obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN1
    have h2 := H S ((le_max_right _ _).trans hS) N' (N' + 1) (B₀ + Finsupp.single (χ.symm y) 3) B₀
      (by rw [map_add, hB₀d, Finsupp.degree_single]) hB₀d
    exact congrArg (fun x => x - 1) h2.symm
  -- (6) from the disc of radius `r` to the test function
  have f6 : Small R A (k + 2) (fun _ _ => JJ χ (Metric.closedBall y₀ (ρ / 2)) k) fun S N i =>
      (∫ ζ in Metric.ball (0 : ℂ) r, (pc S N χ (s1 (χ.symm i.1) + i.2.1) ζ - pc S N χ i.2.2 ζ)) -
        (e S N (s1 (χ.symm i.1) + i.2.1) - e S N i.2.2) := by
    set Kc : Set ℂ := Metric.closedBall 0 r \ Metric.ball y₀ ρ with hKc
    have hKcc : IsCompact Kc := (isCompact_closedBall 0 r).diff Metric.isOpen_ball
    have hKct : Kc ⊆ χ.target := sdiff_subset.trans hrχ
    set Tc : Set R.X := χ.symm '' Metric.closedBall y₀ (ρ / 2) ∪ χ.sourceᶜ with hTcd
    have hTcc : IsClosed Tc := by
      refine IsClosed.union ?_ χ.open_source.isClosed_compl
      exact ((isCompact_closedBall y₀ (ρ / 2)).image_of_continuousOn (χ.continuousOn_symm.mono hhalf)).isClosed
    have hdc : Disjoint (χ.symm '' Kc) Tc := by
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hzz
      rcases hzz with ⟨w, hw, hww⟩ | hzz
      · have := hinj w (hhalf hw) z (hKct hz) hww
        exact hz.2 (this ▸ Metric.closedBall_subset_ball (by linarith) hw)
      · exact hzz (χ.map_target (hKct hz))
    have h1 := pins_remote' F2 KZ (k + 1) (h _) hχ hKcc hKct hTcc hdc (k + 1)
    obtain ⟨L₀, H⟩ := fam_smooth F2 R A (1 + (k + 1))
    intro m
    obtain ⟨C, L₁, hC, -, hB₁, H1⟩ := h1.pos L₀ m
    refine ⟨C * volume.real (Metric.ball (0 : ℂ) r), L₁, fun S hS N hN i hi => ?_⟩
    obtain ⟨hy, hZ, hZ₀, hZs, hZ₀s⟩ := hi
    have hL := S.M.L_pos
    have hd1 : (s1 (χ.symm i.1) + i.2.1).degree = k + 1 := by rw [map_add, s1d, hZ, add_comm]
    have c1 := pc_continuousOn ((H S.M (hB₁.trans hS) S.F S.W N S.a χ χ hχ hχ).1 _
      (by rw [hd1] : 1 + (s1 (χ.symm i.1) + i.2.1).degree = 1 + (k + 1)))
    have c2 := pc_continuousOn ((H S.M (hB₁.trans hS) S.F S.W N S.a χ χ hχ hχ).1 i.2.2 (by rw [hZ₀]))
    set f : ℂ → ℝ := fun ζ => pc S N χ (s1 (χ.symm i.1) + i.2.1) ζ - pc S N χ i.2.2 ζ with hf
    have cf : ContinuousOn f χ.target := c1.sub c2
    have if1 : IntegrableOn f (Metric.ball (0 : ℂ) r) :=
      ((cf.mono hrχ).integrableOn_compact (isCompact_closedBall 0 r)).mono_set Metric.ball_subset_closedBall
    have if2 : Integrable fun z => η z * f z := integrable_mul_tsupport χ.open_target hηs.continuous hηc hηsub cf
    have e1 : e S N (s1 (χ.symm i.1) + i.2.1) - e S N i.2.2 = ∫ z in Metric.ball (0 : ℂ) r, η z * f z := by
      have h2 : ∫ z in Metric.ball (0 : ℂ) r, η z * f z = ∫ z, η z * f z :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
          rw [hη0 z fun h => hz (hb3 (hcb (by linarith) h)), zero_mul]
      rw [h2]
      simp only [he, AA]
      rw [← integral_sub (integrable_mul_tsupport χ.open_target hηs.continuous hηc hηsub c1)
        (integrable_mul_tsupport χ.open_target hηs.continuous hηc hηsub c2)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [hf]
      ring
    change |(∫ ζ in Metric.ball (0 : ℂ) r, f ζ) - (e S N (s1 (χ.symm i.1) + i.2.1) - e S N i.2.2)| ≤ _
    rw [e1, ← integral_sub if1 if2.integrableOn, ← Real.norm_eq_abs]
    have h3 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Metric.ball (0 : ℂ) r)
      (f := fun z => f z - η z * f z) (C := C / S.M.L ^ m) measure_ball_lt_top fun z hz => ?_
    · refine h3.trans (le_of_eq ?_)
      ring
    · have h4 : f z - η z * f z = (1 - η z) * f z := by ring
      rw [h4, norm_mul, Real.norm_of_nonneg (by linarith [(hη01 z).2]), Real.norm_eq_abs]
      by_cases hzb : z ∈ Metric.ball y₀ ρ
      · rw [hη1 z hzb, sub_self, zero_mul]; positivity
      · have h5 := H1 S hS N hN (z, ((s1 (χ.symm i.1) + i.2.1, i.2.2), 0)) ⟨⟨Metric.ball_subset_closedBall hz, hzb⟩,
          hd1, hZ₀, fun x hx => ?_, fun x hx => Or.inr (hZ₀s x hx), by simp⟩
        · simp only [add_zero] at h5
          calc (1 - η z) * |f z| ≤ 1 * |f z| := by gcongr; linarith [(hη01 z).1]
            _ ≤ _ := by rw [one_mul]; exact h5
        · rcases Finset.mem_union.1 (Finsupp.support_add hx) with hx | hx
          · exact Or.inl ⟨i.1, hy, (s1s _ x hx).symm⟩
          · exact Or.inr (hZs x hx)
  -- the algebra of the integrals
  have hq3 : ∀ p ∈ (s1 q + (s1 q + s1 q)).support, p ∈ T := fun p hp => by
    rw [← s3] at hp
    have : p = q := by simpa using Finsupp.support_single_subset hp
    exact this ▸ hqT
  have hq3d : (s1 q + (s1 q + s1 q)).degree = 3 := by rw [map_add, map_add, s1d]
  refine ⟨ρ / 2, by positivity, ?_⟩
  set I := fun (_ : Sys R A) (_ : ℕ) => JJ χ (Metric.closedBall y₀ (ρ / 2)) k with hI
  let pp : ℂ × (R.X →₀ ℕ) × (R.X →₀ ℕ) → R.X := fun i => χ.symm i.1
  -- the second differences vanish
  have g : ∀ (W : ℂ × (R.X →₀ ℕ) × (R.X →₀ ℕ) → R.X →₀ ℕ), (∀ S N, ∀ i ∈ I S N, (W i).degree = k + 2) →
      Small R A (k + 2) I fun S N i => a S N (s1 (pp i) + (s1 (pp i) + W i)) - 2 * a S N (s1 (pp i) + (s1 q + W i)) +
        a S N (s1 q + (s1 q + W i)) := by
    intro W hW
    have m1 := f3.of_le (J := I) (q' := fun S N i => a S N (s1 (pp i) + (s1 (pp i) + W i)) -
      a S N (s1 p₁ + (s1 (pp i) + W i))) (fun S N i => ((i.1, y₀), s1 (pp i) + W i)) 0 fun S _ N _ i hi =>
        ⟨⟨⟨hi.1, hy₀h⟩, by change (s1 (pp i) + W i).degree = k + 3; rw [map_add, s1d, hW S N i hi]; omega⟩, le_rfl⟩
    have m2 := f3.of_le (J := I) (q' := fun S N i => a S N (s1 (pp i) + (s1 p₁ + W i)) -
      a S N (s1 p₂ + (s1 p₁ + W i))) (fun S N i => ((i.1, y₂), s1 p₁ + W i)) 0 fun S _ N _ i hi =>
        ⟨⟨⟨hi.1, hy₂h⟩, by change (s1 p₁ + W i).degree = k + 3; rw [map_add, s1d, hW S N i hi]; omega⟩, le_rfl⟩
    have m3 := f3.of_le (J := I) (q' := fun S N i => a S N (s1 (pp i) + (s1 q + W i)) -
      a S N (s1 p₁ + (s1 q + W i))) (fun S N i => ((i.1, y₀), s1 q + W i)) 0 fun S _ N _ i hi =>
        ⟨⟨⟨hi.1, hy₀h⟩, by change (s1 q + W i).degree = k + 3; rw [map_add, s1d, hW S N i hi]; omega⟩, le_rfl⟩
    have m4 := f3.of_le (J := I) (q' := fun S N i => a S N (s1 (pp i) + (s1 q + W i)) -
      a S N (s1 p₂ + (s1 q + W i))) (fun S N i => ((i.1, y₂), s1 q + W i)) 0 fun S _ N _ i hi =>
        ⟨⟨⟨hi.1, hy₂h⟩, by change (s1 q + W i).degree = k + 3; rw [map_add, s1d, hW S N i hi]; omega⟩, le_rfl⟩
    have m5 := f4.of_le (J := I) (q' := fun S N i => (a S N (s1 p₁ + (s1 p₂ + W i)) - a S N (s1 q + (s1 p₂ + W i))) -
      (a S N (s1 p₁ + (s1 q + W i)) - a S N (s1 q + (s1 q + W i)))) (fun S N i => W i) 0 fun S _ N _ i hi =>
        ⟨hW S N i hi, le_rfl⟩
    refine ((((m1.add m2).sub m3).sub m4).add m5).congr fun S N i _ => ?_
    rw [add_left_comm (s1 (pp i)) (s1 p₁) (W i), add_left_comm (s1 p₂) (s1 p₁) (W i),
      add_left_comm (s1 q) (s1 p₂) (W i)]
    ring
  have g1 := g (fun _ => s1 q + B₀) fun S N i _ => by rw [map_add, s1d, hB₀d]; omega
  have g2 := g (fun i => s1 (pp i) + B₀) fun S N i _ => by rw [map_add, s1d, hB₀d]; omega
  -- the count
  have g3 := f5.of_le (J := I) (q' := fun S N i => a S N (B₀ + Finsupp.single (pp i) 3) - e S N B₀ - 1)
    (fun S N i => i.1) 0 fun S _ N _ i hi => ⟨hi.1, le_rfl⟩
  have g4 := f1.of_le (J := I) (q' := fun S N i => a S N (B₀ + (s1 q + (s1 q + s1 q))) - e S N B₀)
    (fun S N i => (B₀, s1 q + (s1 q + s1 q))) 0 fun S _ N _ i _ => ⟨⟨hB₀d, hq3d, hq3⟩, le_rfl⟩
  -- the two terms of the statement
  have g5 := f1.of_le (J := I) (q' := fun S N i => a S N ((s1 (pp i) + i.2.1) + (s1 q + (s1 q + s1 q))) -
    e S N (s1 (pp i) + i.2.1)) (fun S N i => (s1 (pp i) + i.2.1, s1 q + (s1 q + s1 q))) 0 fun S _ N _ i hi =>
      ⟨⟨by change (s1 (pp i) + i.2.1).degree = k + 1; rw [map_add, s1d, hi.2.1, add_comm], hq3d, hq3⟩, le_rfl⟩
  have g6 := f1.of_le (J := I) (q' := fun S N i => a S N (i.2.2 + (s1 q + (s1 q + s1 q))) - e S N i.2.2)
    (fun S N i => (i.2.2, s1 q + (s1 q + s1 q))) 0 fun S _ N _ i hi => ⟨⟨hi.2.2.1, hq3d, hq3⟩, le_rfl⟩
  have g7 := (f2 (k + 1)).of_le (J := I) (q' := fun S N i => a S N ((i.2.1 + s1 q) + (s1 (pp i) + (s1 q + s1 q))) -
    a S N (B₀ + (s1 (pp i) + (s1 q + s1 q)))) (fun S N i => ((i.2.1 + s1 q, B₀), s1 (pp i) + (s1 q + s1 q))) 0
      fun S _ N _ i hi => ⟨⟨by change (i.2.1 + s1 q).degree = k + 1; rw [map_add, s1d, hi.2.1], hB₀d, fun x hx => by
        rcases Finset.mem_union.1 (Finsupp.support_add hx) with hx | hx
        · exact hsrcT x (hi.2.2.2.1 x hx)
        · exact (s1s _ x hx) ▸ hqT, hB₀s, by
        change k + 1 + (s1 (pp i) + (s1 q + s1 q)).degree = k + 4
        rw [map_add, map_add, s1d, s1d]⟩, le_rfl⟩
  have g8 := (f2 (k + 1)).of_le (J := I) (q' := fun S N i => a S N (i.2.2 + (s1 q + (s1 q + s1 q))) -
    a S N (B₀ + (s1 q + (s1 q + s1 q)))) (fun S N i => ((i.2.2, B₀), s1 q + (s1 q + s1 q))) 0
      fun S _ N _ i hi => ⟨⟨hi.2.2.1, hB₀d, fun x hx => hsrcT x (hi.2.2.2.2 x hx), hB₀s, by
        change k + 1 + (s1 q + (s1 q + s1 q)).degree = k + 4
        rw [hq3d]⟩, le_rfl⟩
  -- the sum
  have total := (((((f6.sub g5).add g6).add g7).sub g8).add
    (((g3.sub g4).sub (g2.add (g1.const_mul 2))).const_mul (1 / 3)))
  refine total.congr fun S N i _ => ?_
  have x1 : (s1 (pp i) + i.2.1) + (s1 q + (s1 q + s1 q)) = (i.2.1 + s1 q) + (s1 (pp i) + (s1 q + s1 q)) := by abel
  have x2 : B₀ + Finsupp.single (pp i) 3 = s1 (pp i) + (s1 (pp i) + (s1 (pp i) + B₀)) := by rw [s3]; abel
  have x3 : s1 (pp i) + (s1 q + (s1 (pp i) + B₀)) = s1 (pp i) + (s1 (pp i) + (s1 q + B₀)) := by abel
  have x4 : s1 q + (s1 q + (s1 (pp i) + B₀)) = B₀ + (s1 (pp i) + (s1 q + s1 q)) := by abel
  have x5 : s1 (pp i) + (s1 q + (s1 q + B₀)) = B₀ + (s1 (pp i) + (s1 q + s1 q)) := by abel
  have x6 : s1 q + (s1 q + (s1 q + B₀)) = B₀ + (s1 q + (s1 q + s1 q)) := by abel
  rw [x1, x2, x3, x4, x5, x6]
  change (∫ ζ in Metric.ball (0 : ℂ) r, (pc S N χ (s1 (pp i) + i.2.1) ζ - pc S N χ i.2.2 ζ)) - 1 / 3 = _
  ring

/-- **The mass of a collision**, uniformly for a resting pin in a compact set. -/
theorem collision_small (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (k : ℕ) (h : ∀ k', Protected R A k')
    {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {r : ℝ} (hrχ : Metric.closedBall (0 : ℂ) r ⊆ χ.target)
    {K : Set ℂ} (hK : IsCompact K) (hKr : K ⊆ Metric.ball 0 r) : Small R A (k + 2)
      (fun _ _ => JJ χ K k) fun S N i =>
        (∫ ζ in Metric.ball (0 : ℂ) r, (pc S N χ (Finsupp.single (χ.symm i.1) 1 + i.2.1) ζ -
          pc S N χ i.2.2 ζ)) - 1 / 3 := by
  refine Small.compact (I := fun _ _ => {i : (R.X →₀ ℕ) × (R.X →₀ ℕ) | i.1.degree = k ∧ i.2.degree = k + 1 ∧
    (∀ q ∈ i.1.support, q ∉ χ.source) ∧ ∀ q ∈ i.2.support, q ∉ χ.source}) hK fun y₀ hy₀ => ?_
  obtain ⟨ε, hε, H⟩ := collision_local F2 KZ k h hχ hrχ (hKr hy₀)
  exact ⟨Metric.closedBall y₀ ε, Metric.closedBall_mem_nhds y₀ hε, H⟩

end Mass

/-- **The single pin** (Lemma 9.1): the curvature at a point of the closed disc of radius `r` does not depend
on the other pins, up to a rapidly small error, as long as they are outside of the disc of radius `r'`. -/
theorem singlePin (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (h : Protected R A (k + 1)) (χ : OpenPartialHomeomorph R.X ℂ) (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) {r r' : ℝ} (hr : 0 < r) (hrr : r < r') (hr' : r' < 1) (m : ℕ) :
    ∃ C : ℝ, Eventually R A (k + 1) fun M N F _ _ _ W a _ => ∀ Z Z' : R.X →₀ ℕ, Z.degree = k →
      Z'.degree = k → (∀ q ∈ Z.support, q ∉ χ.symm '' Metric.ball 0 r') →
      (∀ q ∈ Z'.support, q ∉ χ.symm '' Metric.ball 0 r') → ∀ ζ ∈ Metric.closedBall (0 : ℂ) r,
        |M.pinCurv W N a (3 ^ R.g) χ Z ζ - M.pinCurv W N a (3 ^ R.g) χ Z' ζ| ≤ C / M.L ^ m := by
  have hb : Metric.closedBall (0 : ℂ) r' ⊆ χ.target := by
    rw [hdisc]; exact Metric.closedBall_subset_ball hr'
  obtain ⟨C, L₀, H⟩ := (Mass.pins_remote F2 KZ k h hχ hr hrr hb k).eventually m
  refine ⟨C, L₀, fun M hM N hN F _ _ _ W a D _ Z Z' hZ hZ' hs hs' ζ hζ => ?_⟩
  have h1 := H M hM N hN F W a ((Z, Z'), (ζ, 0)) ⟨hZ, hZ', hs, hs', hζ, by simp⟩
  simp only [add_zero] at h1
  exact h1

/-- **A place for the removed electron**: outside of a set whose physical area is small there is a point `c`
where the occupation is at least `1/16` in all ground states. The physical area is at most `A` times the
reference area, so the hypothesis contains the factor `A`. -/
theorem exists_occupied (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (h : Protected R A k) (O : Set R.X) (hO : IsOpen O) (hO' : A * R.area.real Oᶜ ≤ 1 / 8) :
    Eventually R A k fun M N F _ _ _ W a D => ∃ c ∈ O, ∃ e : M.Space, M.IsEval a c e ∧ e ≠ 0 ∧
      ∀ ψ ∈ M.ground W a D N, (1 / 16) * ‖e‖ ^ 2 * ‖ψ‖ ^ 2 ≤ ‖W.a e ψ‖ ^ 2 := by
  obtain ⟨L₀, H⟩ := Mass.exists_occ F2 KZ R A k h O hO hO'
  obtain ⟨L₁, -, H1⟩ := Mass.ee_norm F2 KZ R A k
  refine ⟨max L₀ L₁, fun M hM N hN F _ _ _ W a D hD => ?_⟩
  obtain ⟨c, hc, h1⟩ := H ⟨M, F, W, a⟩ ((le_max_left _ _).trans hM) N hN D hD
  have h2 := ((H1 ⟨M, F, W, a⟩ ((le_max_right _ _).trans hM) N hN).2 c).1
  refine ⟨c, hc, Mass.ee ⟨M, F, W, a⟩ c, Mass.ee_spec ⟨M, F, W, a⟩ c, fun h0 => ?_, h1⟩
  rw [h0, norm_zero] at h2
  norm_num at h2

/-- **Removing one electron, on a disc** (Lemma 9.2). The disc has the radius `r` in the chart, and `c`
is outside; the pins `Z` can be anywhere. If the occupation at `c` is bounded below at one point of
the disc, the integrals of the curvatures in the two sectors agree, up to a rapidly small error. -/
theorem contraction_disc (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (h : Protected R A (k + 1)) (h' : Protected R A (k + 4)) (χ : OpenPartialHomeomorph R.X ℂ)
    (hχ : HolChart χ) (hdisc : χ.target = Metric.ball 0 1) {r r' : ℝ} (hr : 0 < r) (hrr : r < r')
    (hr' : r' < 1) (m : ℕ) : ∃ C : ℝ, EventuallyPair R A (k + 1) fun M N F _ _ _ W a =>
      ∀ (Z : R.X →₀ ℕ) (c : R.X) (e : M.Space) (ζ₀ : ℂ), Z.degree = k → c ∉ χ.symm '' Metric.ball 0 r' →
        M.IsEval a c e → ζ₀ ∈ Metric.ball (0 : ℂ) r →
        (∀ ψ ∈ M.ground W a (Finsupp.single (χ.symm ζ₀) 1 + Z) (N + 1),
          (1 / 16) * ‖e‖ ^ 2 * ‖ψ‖ ^ 2 ≤ ‖W.a e ψ‖ ^ 2) →
        |∫ ζ in Metric.ball (0 : ℂ) r, (M.pinCurv W N a (3 ^ R.g) χ (Z + Finsupp.single c 3) ζ -
          M.pinCurv W (N + 1) a (3 ^ R.g) χ Z ζ)| ≤ C / M.L ^ m := by
  have hb : Metric.closedBall (0 : ℂ) r' ⊆ χ.target := by
    rw [hdisc]; exact Metric.closedBall_subset_ball hr'
  obtain ⟨C, L₀, H⟩ := (Mass.contraction_small F2 KZ k h hχ hr hrr hb).eventually m
  refine ⟨C * volume.real (Metric.ball (0 : ℂ) r), L₀, fun M hM N hN F _ _ _ W a Z c e ζ₀ hZ hc he hζ₀ hψ => ?_⟩
  have hee : e = Mass.ee ⟨M, F, W, a⟩ c := Mass.eq_ee ⟨M, F, W, a⟩ he
  rw [← Real.norm_eq_abs]
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Metric.ball (0 : ℂ) r)
    (f := fun ζ => M.pinCurv W N a (3 ^ R.g) χ (Z + Finsupp.single c 3) ζ -
      M.pinCurv W (N + 1) a (3 ^ R.g) χ Z ζ) (C := C / M.L ^ m) measure_ball_lt_top fun ζ hζ => ?_
  · refine h1.trans (le_of_eq ?_)
    ring
  · refine H M hM (N + 1) hN F W a (ζ, Z, c) ⟨Metric.ball_subset_closedBall hζ, hZ, hc, ζ₀,
      Metric.ball_subset_closedBall hζ₀, fun ψ hψ' => ?_⟩
    have h2 := hψ ψ hψ'
    rw [hee] at h2
    exact h2

/-- **The exact count**: over the whole surface the removal of an electron changes the integral of the
curvature by one, for every divisor `Z` and every point `c` off `Z`. -/
theorem exact_count (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ) :
    EventuallyPair R A (k + 1) fun M N F _ _ _ W a => ∀ (Z : R.X →₀ ℕ) (c : R.X), Z.degree = k → c ∉ Z.support →
      ∫ x, (M.pinCurv W N a (3 ^ R.g) (chartAt ℂ x) (Z + Finsupp.single c 3) (chartAt ℂ x x) -
        M.pinCurv W (N + 1) a (3 ^ R.g) (chartAt ℂ x) Z (chartAt ℂ x x)) /
          R.h.dens (chartAt ℂ x) (chartAt ℂ x x) ∂R.area = 1 := by
  obtain ⟨L₀, H⟩ := Mass.exists_good F2 KZ R A k
  refine ⟨L₀, fun M hM N hN F _ _ _ W a Z c hZ hc => ?_⟩
  exact (Mass.count_global (H ⟨M, F, W, a⟩ hM N hN Z c hZ (Finsupp.notMem_support_iff.1 hc))).2

/-- **The mass of a collision is one third.** One pin moves in the disc of radius `r`, a second one rests at
a point of the compact set `K` inside, and the others are outside of the chart. The integral of the
curvature exceeds the one without the second pin by `1/3`. The number `1/3` is subtracted from the
integral. -/
theorem collision_mass (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (h : ∀ k', Protected R A k') (χ : OpenPartialHomeomorph R.X ℂ) (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) {r : ℝ} (_hr : 0 < r) (hr' : r < 1) (K : Set ℂ) (hK : IsCompact K)
    (hKr : K ⊆ Metric.ball 0 r) (m : ℕ) : ∃ C : ℝ, Eventually R A (k + 2) fun M N F _ _ _ W a _ =>
      ∀ y ∈ K, ∀ Z Z₀ : R.X →₀ ℕ, Z.degree = k → Z₀.degree = k + 1 → (∀ q ∈ Z.support, q ∉ χ.source) →
        (∀ q ∈ Z₀.support, q ∉ χ.source) →
        |(∫ ζ in Metric.ball (0 : ℂ) r, (M.pinCurv W N a (3 ^ R.g) χ (Finsupp.single (χ.symm y) 1 + Z) ζ -
          M.pinCurv W N a (3 ^ R.g) χ Z₀ ζ)) - 1 / 3| ≤ C / M.L ^ m := by
  have hrχ : Metric.closedBall (0 : ℂ) r ⊆ χ.target := by
    rw [hdisc]; exact Metric.closedBall_subset_ball hr'
  obtain ⟨C, L₀, H⟩ := (Mass.collision_small F2 KZ k h hχ hrχ hK hKr).eventually m
  exact ⟨C, L₀, fun M hM N hN F _ _ _ W a _ _ y hy Z Z₀ hZ hZ₀ hs hs₀ =>
    H M hM N hN F W a (y, Z, Z₀) ⟨hy, hZ, hZ₀, hs, hs₀⟩⟩

end LaughlinBerry
